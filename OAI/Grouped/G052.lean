module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Grouped.G031
public import OAI.Grouped.G041
public import OAI.Grouped.G049
public import OAI.Grouped.G039
public import OAI.Grouped.G047
public import OAI.Grouped.G048
public import OAI.Grouped.G029
public import OAI.Grouped.G046
public import OAI.Fused.B0312
public import OAI.Grouped.G040
public import OAI.Grouped.G001
public import OAI.Grouped.G033
public import OAI.Grouped.G008
public import OAI.Grouped.G044
public import OAI.Grouped.G012
public import OAI.Grouped.G032
public import OAI.Grouped.G043
public import OAI.Grouped.G042
public import OAI.Grouped.G038
public import OAI.Fused.B0364
public import OAI.Fused.B0321x0

@[expose] public section

-- CLEAN MODULE OAI.Compact.P121
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedHistorySewnTagModels
section


/-! # Tagged observation fibers after exterior sewing

At a retained vertex each old incidence lane has a physical source in the
new edge and port directories, or is clamped to zero. Appending these checks
to its lineage retains the same birth work and complete tagged entry for
every local assignment of the sewn network.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Crossing Inherited Diagonal.ExternalSew Diagonal.CellEntries
open scoped Classical

variable {D ae ap be bp : ℕ} {A P U Free Cable : Type}
    [Fintype A] [Fintype P] [Fintype U] [Fintype Cable]
    {width : A → ℕ} (N : Network D A width) (lane : P ↪ Σ a, Fin (width a))
    {cw : Cable → ℕ} (B : Bundle (FineView.layout N lane) Free Cable cw)
    (gw : U → ℕ) (freeLane : Free ↪ Σ u, Fin (gw u)) (owner : U → N.Site)
    (aligned : ∀ f, owner (freeLane f).1 = B.layout.attach f)
    (oldEdge : N.Edge ↪ Fin ae) (oldPort : A ↪ Fin ap)
    (edge : (N.Edge ⊕ Cable) ↪ Fin be) (port : U ↪ Fin bp) (progs : Site.Programs N)

local notation "out" => Network.packExternal (Bundle.layout B) gw owner
local notation "read₀" => sewnRead N lane B gw freeLane owner aligned oldEdge oldPort edge port

/-- The same vertex and birth program, with the physical sewn incidence
bank appended by the zero and copy interval records. -/
noncomputable def sewnPrograms : Site.Programs out := fun v =>
  let s := progs v
  let read := read₀ v ∘ Fin.cast s.size
  ⟨s.birth,stage s.program (incoming out v) (intervals read),.forced s.retention read,rfl⟩

/-- The complete tag at every sewn input has the predecessor's ordered
observations and scalar-ID multiplicities under the same birth predicate. -/
theorem sewnTagModels {Param Gadget : Type*} (tags : N.Tables (Entry Param Gadget))
    (number : Gadget ↪ ℕ) (pred : N.Site → (ℕ → Bool) → Prop)
    (model : Site.Programs.TagModels N oldEdge oldPort progs tags number pred) :
    Site.Programs.TagModels out edge port
      (sewnPrograms N lane B gw freeLane owner aligned oldEdge oldPort edge port progs)
      (B.layout.externalTables gw freeLane owner aligned (B.tables (FineView.tables N lane tags))) number pred := by
  intro v z x
  obtain ⟨physical,table⟩ := sewnRead_table N lane B gw freeLane owner aligned oldEdge oldPort edge port tags v z x
  let s := progs v
  let read := read₀ v ∘ Fin.cast s.size
  let input := inputWords out edge port v z x
  change Nonempty (Site.TagRead s.birth (s.retention.readInput (oldInput s.program read input))
    (fun g => pred v (Site.Programs.extendWork g)) _ number)
  rw [table]
  exact (congrArg (fun w => Nonempty (Site.TagRead s.birth (s.retention.readInput w)
    (fun g => pred v (Site.Programs.extendWork g)) _ number))
    (funext fun k => physical (Fin.cast s.size k))).mpr (model v _ _)

end Packing.SewnField

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedSewnTileImage
section


/-! # Exact positive fragment list of each old physical port directory

The emitted tile frame reindexes real row-major team and tile slots into
the attached original ports at the requested site. Each copy retains all
its genuine affine ranges and omits its unused reservations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open Fragment.Tile CellAddressCircuit VPVNP.VerifierNetwork
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
set_option quotPrecheck false

variable {D R r t pins link inner n V groups copies old : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies = R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)
local notation "g" => blockWidth (r*n) V
local notation "w₀" => G.program.length+t

local notation "room" => tile_room G hV
local notation "tm" => teamBlocks groups copies count
local notation "params" => (⟨R,r,w₀,link,g,V⟩ : FieldExport.Params)
variable (oldEdge : N.Edge ↪ Fin old) (oldPort : (Fin groups × Fin V) ↪ Fin (groups*V))
local notation "edge" => FieldExport.mergedEdges params (⟨hg,small,room⟩ : (params).Valid) oldEdge
local notation "port" => (finProdFinEquiv : FreeBlock R V ≃ Fin ((R+1)*V)).toEmbedding

local notation "out" => Network.packExternal (Bundle.layout (BlockHosts.bundle h))
  (fun _ : FreeBlock R V => g) (BlockHosts.groupOwner
    (N := FineView.layout N (groupedLane G V hV groups copies count)) (V := V) h)

variable {σ : Type*} [Fintype σ] {w : ℕ} (f : Inputs σ (groups*V) (old+4*(R+1)*V) ((R+1)*V) w)
    (x : σ → Bool) (owner : N.Site ↪ ℕ)
local notation "copiesAt" => copyRoster G hV count N h hg oldEdge oldPort edge port
local notation "y" => (frame f (slot count old hg small room)).eval x

/-- On the real endpoint columns, the active rows at each physical site
are precisely its old grouped-port intervals after both ordinal shifts. -/
theorem tileFrame_siteRuns (cols : TileColumns G hV count N h hg small oldEdge oldPort f x owner)
    (oldRoom : ∀ v, incoming N v < 2^w) (newRoom : ∀ v, incoming out v < 2^w) (v : N.Site) :
    (Fragment.siteRuns (owner v) (Fragment.list y)).Perm
      ((Finset.univ.toList.flatMap (fun a : Attached N v =>
        (copyIntervals copies g (copiesAt v small a)).map (atOffset (portStart N oldEdge oldPort v a)))).filter
          (fun z => decide (0<z.width))) := by
  let emit (a : Attached N v) (i : Fin copies) :=
    (((copiesAt v small a i).map (atOffset (i.val*g))).map (atOffset (portStart N oldEdge oldPort v a))).filter
      (fun z => decide (0<z.width))
  rw [siteRuns_eq_pick]
  have same (a : Attached N v) (i : Fin copies) :
      (List.finRange 6).filterMap (fun j =>
        pick y (owner v) (ordinal R V ((tm).symm (a.val.1,i),a.val.2,j))) = emit a i := by
    have fits q pos := tileItem_fits G hV count N h hg small oldEdge oldPort f x owner v a i cols q pos
      (oldRoom v) (newRoom v)
    have got := tile_picks G hV count N h hg small oldEdge oldPort f x owner cols v a i fits (owner v)
    simpa only [ite_true,emit,copyRoster,List.map_map,Function.comp_def] using got
  have each (p : Fin groups × Fin V) (i : Fin copies) :
      (List.finRange 6).filterMap (fun j =>
        pick y (owner v) (ordinal R V ((tm).symm (p.1,i),p.2,j))) =
        if hh : N.attach p=v then emit ⟨p,hh⟩ i else [] := by
    split
    next eq => exact same ⟨p,eq⟩ i
    next diff =>
      let a : Attached N (N.attach p) := ⟨p,rfl⟩
      have fits q pos := tileItem_fits G hV count N h hg small oldEdge oldPort f x owner _ a i cols q pos
        (oldRoom _) (newRoom _)
      have got := tile_picks G hV count N h hg small oldEdge oldPort f x owner cols _ a i fits (owner v)
      have ne : owner (N.attach p)≠owner v := fun eq => diff (owner.injective eq)
      simpa only [ite_eq_right ne] using got
  have rows := selected_slot_image count N v (pick y (owner v)) emit each
  simpa only [emit,copyIntervals,List.map_flatMap,List.filter_flatMap] using rows

variable {γ τ : Type*} [Fintype γ] [Fintype τ] {s C C' d d' k k' : ℕ}
    (F : Fields s old (groups*V) C d k w σ)
    (B : Fields s (old+4*(R+1)*V) ((R+1)*V) C' d' k' w τ)
    (oldPin : σ → γ) (newPin : τ → γ) (hd : d ≤ w) (zero : γ) (word : γ → Bool)
    (oldName : N.Site ↪ Fin s) (newName : N.Site ↪ Fin s)

/-- The actual combined Boolean frame returns the mathematical positive port
roster at every original site, including ports with coincident endpoints. -/
theorem physicalTile_siteRuns (hz : word zero=false)
    (rowMajor : ∀ p, oldPort p=finProdFinEquiv p)
    (before : Views.EndpointData N F oldName oldEdge oldPort (word ∘ oldPin))
    (after : Views.EndpointData out B newName edge port (word ∘ newPin))
    (oldRoom : ∀ v, incoming N v < 2^w) (newRoom : ∀ v, incoming out v < 2^w) (v : N.Site) :
    (Fragment.siteRuns (F.sites (oldName v)).val
      (Fragment.list ((physicalFrame F B oldPin newPin hd zero (slot count old hg small room)).eval word))).Perm
      ((Finset.univ.toList.flatMap (fun a : Attached N v =>
        (copyIntervals copies g (copiesAt v small a)).map (atOffset (portStart N oldEdge oldPort v a)))).filter
          (fun z => decide (0<z.width))) := by
  let name : N.Site ↪ ℕ := (oldName.trans F.sites).trans Fin.valEmbedding
  have col := TileColumns.of_physical G hV count N h hg small oldEdge oldPort F B oldPin newPin hd zero word
    oldName newName hz rowMajor before after oldRoom newRoom
  rw [physicalFrame_eval]
  exact tileFrame_siteRuns G hV count N h hg small oldEdge oldPort _ _ name col oldRoom newRoom v

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedSubdivisionBoxRoster
section


/-! # Box descriptors at reserved initial subdivision rows

Every original site keeps the same row number and stored box list. The
extra relay rectangle contributes empty box lists at both occupied and
vacant hop slots.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.BoxRoster

open Crossing Shortening.PublicCapacity CellSparse
open scoped Classical

/-- Extend the static padded site array to the new relay rectangle. -/
def subdivided {s : Shape} {α : Type*} (extra : ℕ) (known : Fin s.sites → List α)
    (i : Fin (s.subdivide extra).sites) :=
  if h : i.val < s.sites then known ⟨i.val,h⟩ else []

variable {D np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {s : Shape} (rows : Rows s N) (route : N.WireRoutes) (extra : ℕ) (fits : ∀ e, route.interior e ≤ extra)
    (ports : P ↪ Fin np) (prior : Site.Programs N) (known : Fin s.sites → List (List Factor))

/-- The genuine initial private program bank realizes the fixed extended roster. -/
theorem subdividePrivatePrograms_roster (old : Realizes rows.site (fun v => (prior v).program.boxes) known) :
    let dir := rows.subdivide route extra fits
    let prog := Subdivision.subdividePrivatePrograms N route rows.edge dir.edge ports prior
    Realizes dir.site (fun v => (prog v).program.boxes) (subdivided extra known) := by
  intro dir prog
  constructor
  · rintro (v|⟨e,j⟩)
    · have id : (dir.site (.inl v)).val = (rows.site v).val := rfl
      rw [subdivided,dite_eq_left (id.trans_lt (rows.site v).isLt)]
      exact old.live v
    · have large : ¬(dir.site (.inr ⟨e,j⟩)).val < s.sites := by
        dsimp only [dir]
        rw [Rows.subdivide_inner]
        omega
      rw [subdivided,dite_eq_right large]
      rfl
  · intro i hi
    unfold subdivided
    split
    · next h =>
      apply old.hole
      rintro ⟨v,hv⟩
      have eqn : (rows.site v).val = i.val := congrArg Fin.val hv
      exact hi ⟨.inl v,Fin.ext eqn⟩
    · rfl

end Packing.Inherited.BoxRoster

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedSewnPhysicalOperands
section


/-! # The full physical source frame of the exterior-sewn verifier -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Crossing Inherited Diagonal.ExternalSew

/-- Identical named old-port rows induce the same complete pulled-back source map after
changing the presentation of their finite capacity. -/
theorem sewnRead_ports {D : ℕ} {A P U Free Cable : Type} [Fintype A] [Fintype P] [Fintype U] [Fintype Cable]
    {bits : A → ℕ} (N : Network D A bits) (lane : P ↪ Σ a, Fin (bits a))
    {cw : Cable → ℕ} (B : Bundle (FineView.layout N lane) Free Cable cw)
    (gw : U → ℕ) (free : Free ↪ Σ u, Fin (gw u)) (owner : U → N.Site)
    (aligned : ∀ f, owner (free f).1 = B.layout.attach f)
    {ae ap aq be bp : ℕ} (oldEdge : N.Edge ↪ Fin ae) (before : A ↪ Fin ap) (other : A ↪ Fin aq)
    (edge : (N.Edge ⊕ Cable) ↪ Fin be) (port : U ↪ Fin bp) (capacity : ap=aq)
    (same : ∀ z, (before z).val=(other z).val) (v : N.Site) :
    sewnRead N lane B gw free owner aligned oldEdge before edge port v =
      sewnRead N lane B gw free owner aligned oldEdge other edge port v := by
  subst aq
  obtain rfl : before=other := DFunLike.ext _ _ fun z => Fin.ext (same z)
  rfl

end Packing.SewnField

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open Fragment.Tile CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
set_option quotPrecheck false

variable {D R r t pins link inner n V groups copies old : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies = R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)
local notation "g" => blockWidth (r*n) V
local notation "w₀" => G.program.length+t
local notation "lane" => groupedLane G V hV groups copies count

local notation "room" => tile_room G hV
local notation "out" => Network.packExternal (Bundle.layout (BlockHosts.bundle h)) (fun _ : FreeBlock R V => g) (BlockHosts.groupOwner (N := FineView.layout N lane) (V := V) h)
local notation "tm" => teamBlocks groups copies count
local notation "params" => (⟨R,r,w₀,link,g,V⟩ : FieldExport.Params)
variable (oldEdge : N.Edge ↪ Fin old) (oldPort : (Fin groups × Fin V) ↪ Fin (groups*V))
local notation "edge" => FieldExport.mergedEdges params (⟨hg,small,room⟩ : (params).Valid) oldEdge
local notation "port" => (finProdFinEquiv : FreeBlock R V ≃ Fin ((R+1)*V)).toEmbedding

variable {σ : Type} [Fintype σ] {s C k w : ℕ} (F : Fields s old (groups*V) C w k w σ)
    (name : ℕ → ℕ → ℕ) (present : Fin old → σ)
local notation "B" => FieldExport.fields F params name
local notation "tileRows" => Fragment.Tile.slot count old hg small room
local notation "cables" => WireFragments.sewnFrame F params name present
local notation "tiles" => Fragment.Tile.physicalFrame F B Sum.inl id le_rfl (Sum.inr false) tileRows

/-- The actual two-pass raw operand source on the common old and sewn field pins. Its
shape depends on the public geometry and copy counts, before any slot valuation. -/
noncomputable def physicalOperands : Frame (σ ⊕ Bool) (Fragment.Pin (2*old + 6*(R+1)*V) w) :=
  Fragment.joinFrame cables tiles

local notation "raw" => physicalOperands G hV count hg small F name present
variable (siteID : N.Site ↪ Fin s) (x : σ ⊕ Bool → Bool)
local notation "key" => fun v => (F.sites (siteID v)).val
local notation "read₀" => sewnRead N lane h.bundle (fun _ : FreeBlock R V => g) (freeLane hg room)
    h.groupOwner (h.groupAligned hg room) oldEdge oldPort edge port

/-- The literal joined operand frame covers the true sewn partial map at every old host.
Every original lane has exactly one row occurrence, and every emitted row has a real
host. Both source passes read the same actual old and post-sew directory fields. -/
theorem physicalOperands_image (zero : x (.inr false) = false)
    (rowMajor : ∀ p, oldPort p=finProdFinEquiv p)
    (before : Views.EndpointData N F siteID oldEdge oldPort (x ∘ Sum.inl))
    (after : Views.EndpointData out B siteID edge port x)
    (occupied : ∀ i, x (.inl (present i)) = true ↔ i ∈ Set.range oldEdge)
    (oldFit : ∀ v, incoming N v < 2^w) (newFit : ∀ v, incoming out v < 2^w) :
    let xs := Fragment.list ((raw).eval x)
    (∀ p ∈ xs, ∃ v, p.site=(key) v) ∧ ∀ v, Covers (Fragment.siteRuns ((key) v) xs) (read₀ v) ∧
      Fragment.UniqueCover (incoming N v) (Fragment.siteRuns ((key) v) xs) := by
  intro xs
  let valid : (params).Valid := ⟨hg,small,room⟩
  have fields := TileColumns.of_physical G hV count N h hg small oldEdge oldPort F B Sum.inl id le_rfl (.inr false)
    x siteID siteID zero rowMajor before after oldFit newFit
  constructor
  · apply Fragment.joinFrame_owners cables tiles x key
    · exact WireFragments.owners_of_sewn N siteID oldEdge F params name present valid lane h x after
    · rw [physicalFrame_eval F B Sum.inl id le_rfl (.inr false) tileRows x]
      exact tile_owners G hV count N h hg small oldEdge oldPort _ _ key fields oldFit newFit
  · intro v
    apply joined_source_image G hV count N h hg oldEdge oldPort edge port v small cables tiles x ((key) v)
    · have wires := WireFragments.sewn_siteRuns N siteID oldEdge oldPort F params name present valid lane h x before after
        oldFit newFit occupied v Finset.univ.toList Finset.univ.nodup_toList (by simp)
      rw [List.filter_map]
      exact wires
    · exact physicalTile_siteRuns G hV count N h hg small oldEdge oldPort F B Sum.inl id le_rfl (.inr false)
        x siteID siteID zero rowMajor before after oldFit newFit v

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.W0067a
section


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockNativeInput
section
/-! # Registering physical source rows for the three native argument writers

The typed memory is obtained by executing the genuine sparse writer after
the supplemental stores. Its directory, span bits, and report tail therefore
have the same physical origin as the subsequent packed private calls.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellDispatch CompactMachine CellSparse CellPacket CellPacketEncode
open CellPacket.Supplement.Batch

/-- Construct the complete private preparation input using the native word
image at the end of compression. The old geometric descriptors and original
chunks are the source fields that survive the sparse publications. -/
noncomputable def SparseCallInput.ofNative {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (controls : ℕ) (merge : ℕ → Cell) (l : SparseExterior.Layout)
    (owned : ℕ → SparseExterior.Owned) (original : ℕ → TypedBatch.Task) (D : ℕ → Directory) (priv : ℕ → ℕ)
    (external : ℕ → SparseExterior.Field) (fp : (pub 0).val=l.frame) (frame : l.frame+92 < 2^w)
    (pointer : readings m (l.frame+92)+11 < 2^w) (len : readings m (l.frame+90)=l.count)
    (base : readings m (l.frame+89)=l.tasks) (ctrl : readings m (readings m (l.frame+92)+11)=controls)
    (space : l.tasks+7*l.count ≤ 2^w) (controlSpace : controls+4*l.count ≤ 2^w)
    (source : ∀ i < l.count, Stored (merge i) l.tasks controls i m ∧ Room (merge i) w)
    (apart : ∀ i < l.count, ∀ j < i, ∀ a ∈ (merge i).sources l.tasks controls i, (merge j).Outside a)
    (header : l.control+36 < 2^w) :
    let patched := written m merge l.count
    let tasks := fun i => (owned i).typed l (original i)
    let f := Frame.ofMemory pub patched
    l.Loaded (readings patched) → (∀ i < l.count, (owned i).Initial l i patched) →
    (∀ i < l.count, ∀ j < i, ∀ a, (owned i).Source l i a → (owned j).Outside l j a) →
    SparseExterior.Protected l owned original → readings patched (l.frame+30)=w →
    (∀ i < l.count, (original i).Stored patched l.tasks i ∧
      WordsAt (readings patched) (original i).cell.descriptorBase (descriptors (original i).cell.chunks) ∧
      ∀ c ∈ (original i).cell.chunks, c.Stored (readings patched)) →
    (∀ i < l.count, ∀ k ∈ [0,14,15,30,89,90], (owned i).Outside l i (l.frame+k)) →
    (∀ i < l.count, ∀ j < f.count, (owned i).Outside l i (f.address j)) →
    TypedBatch.Allocated w l.tasks l.count tasks →
    (∀ j < l.count, (tasks j).callRow+2 < 2^w ∧ (tasks j).cell.Room w) → TypedBatch.ControlLayout pub patched tasks l.count →
    (∀ i < f.count, readings patched (f.address i)=f.team → ∃ j < l.count, (original j).callRow=f.address i ∧
      (original j).cell.packet=Packet.bits (D i) (priv i) ∧ (owned j).field=external i) →
    (∀ j < l.count, ((tasks j).cell.burst w).length ≤ TeamScales.width n (1/2)) → SparseCallInput pub m := by
  intro patched tasks f loaded initial independent protect width prior registers owners allocation room control ordinals cap
  have produced : ∃ mt : Memory w, readings mt=SparseExterior.written l owned (readings patched) l.count := by
    obtain ⟨_,_,mt,_,_,post,_⟩ := SparseExterior.prepare_run (pub:=pub) (mac:=mac) s patched l owned fp loaded frame
      header initial independent
    exact ⟨mt,post⟩
  let compressed := produced.choose
  have image : readings compressed=SparseExterior.written l owned (readings patched) l.count := produced.choose_spec
  have typed := (typedDirectory_of_sparseImage pub patched compressed l owned original D priv external fp loaded frame
    image protect width prior registers owners space allocation room control ordinals cap).1
  exact ⟨l.tasks,controls,l.count,n,merge,fp ▸ frame,fp ▸ pointer,fp ▸ len,fp ▸ base,fp ▸ ctrl,space,controlSpace,
    source,apart,l,owned,fp,header,loaded,initial,independent,compressed,image,tasks,_,typed⟩

private theorem codeWord_injective : Function.Injective RationalHitting.StackLanguage.codeWord := by
  intro a b
  induction a generalizing b with
  | nil => cases b <;> simp [RationalHitting.StackLanguage.codeWord]
  | cons x xs ih =>
    cases b with
    | nil => simp [RationalHitting.StackLanguage.codeWord]
    | cons y ys =>
      simp only [RationalHitting.StackLanguage.codeWord,List.cons.injEq,true_and]
      rintro ⟨rfl,h⟩
      exact ⟨rfl,ih h⟩

/-- The geometric and private sidecar fields determine the original packet
prefix, independently of the representation used for the exterior suffix. -/
theorem supplemented_packet {Site : Type} (l : CellPacket.Supplement.Layout) (p : Placed Site) (base : ℕ)
    (extra : List Record) :
    (CellPacket.Supplement.task l p base extra).packet =
      Packet.bits {p.directory with records:=p.rows++extra} p.privateWires := by
  have both := CellPacket.Supplement.payload_eq l p base extra
  apply codeWord_injective
  exact List.append_cancel_right both

/-- Each actual owned call word selects its unique compact task ordinal,
whose geometric prefix and sparse field correspond to that original cell. -/
theorem produced_ordinals {w : ℕ} {Site : Type} (pub : Arg → Word w) (patched : Memory w)
    (l : CellControlRows.Layout) (raw : ℕ → ℕ) (cells : ℕ → SparseExterior.Owned)
    (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record)
    (roster : OwnerTable pub patched ⟨l.team,l.calls,l.cells⟩ (l.owner raw)) :
    let original := fun i => (produced l raw p geom extra i).typed
    let owned := fun i => cells (TypedTaskBuilder.globalCell l.toLayout raw i)
    let f := Frame.ofMemory pub patched
    ∀ i < f.count, readings patched (f.address i)=f.team →
      ∃ j < l.before raw l.cells, (original j).callRow=f.address i ∧
        (original j).cell.packet=Packet.bits (TypedTaskBuilder.augmentedInput l.toLayout raw p extra i).directory
          (TypedTaskBuilder.augmentedInput l.toLayout raw p extra i).privateWires ∧ (owned j).field=(cells i).field := by
  intro original owned f i hi assigned
  have hf : f=⟨l.team,l.calls,l.cells⟩ := roster.frame
  rw [hf] at hi assigned ⊢
  have own : l.owner raw i=l.team := (roster.atRow i hi).symm.trans assigned
  refine ⟨l.before raw i,l.before_strict raw hi own,?_⟩
  have ordinal := TypedTaskBuilder.global_at l.toLayout raw hi own
  simp only [original,owned,produced,ordinal,Owned.typed,TypedTaskBuilder.augmentedInput]
  exact ⟨by simp [TypedTaskBuilder.Layout.call,Frame.address,Nat.add_comm,Nat.mul_comm],supplemented_packet ..,True.intro⟩

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockProducedHeader
section
/-! # Control and width words retained by the actual supplemental writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellPacket CellSparse CellPacket.Supplement.Batch TypedTaskBuilder

variable {w : ℕ} {Site : Type} (l : CellControlRows.Layout) (raw : ℕ → ℕ) (p : ℕ → Placed Site)
    (geom : ℕ → ℕ) (extra : ℕ → List Record) (m : Memory w) (room : l.toLayout.Room raw w)
    (span : ∀ c < l.cells, raw (l.sorted+l.padded+(l.stops+c))-raw (l.sorted+l.padded+c)-1=3*((p c).parts.length+3))

include room span

set_option quotPrecheck false

local notation "count" => l.before raw l.cells
local notation "owned" => produced l raw p geom extra
local notation "patched" => written m (fun j => (owned j).cell) count

/-- The native prepass and exterior encoder both load their actual public
controls and the published owned count. The occupied-count word written by
the earlier fragment emitter is outside this list of scalar inputs. -/
theorem produced_headers (a : SignedTaskArena.Layout) (fields : l.toLayout.Fields raw)
    (image : readings m=l.toLayout.published raw) (width : raw (l.frame+30)=w)
    (table : l.tasks=(a.tasks 0 0 0 0).tasks) (four : l.four=a.before.four)
    (controller : ∀ k ∈ [11,17,31,32,34,35,36], raw (l.control+k)=a.controls k)
    (frameLow : l.frame+112 ≤ l.sorted ∧ l.frame+112 ≤ l.merged)
    (controlLo : l.frame+112 ≤ l.control) (controlHi : l.control+37 ≤ l.calls ∧ l.control+37 ≤ l.tasks)
    (ctrlSorted : l.control+37 ≤ l.sorted ∨ l.sorted+l.padded ≤ l.control)
    (ctrlMerged : l.control+37 ≤ l.merged ∨ l.merged+l.cells ≤ l.control) :
    let sl := SparseExterior.batchLayout a l.frame l.control count
    readings m (l.frame+92)=l.control ∧ readings m (l.frame+89)=sl.tasks ∧ readings m (l.frame+90)=count ∧
    readings m (l.control+11)=l.four ∧ sl.Loaded (readings patched) ∧ readings patched (l.frame+30)=w := by
  intro sl
  let patch : SignedTaskArena.SparsePatch (w:=w) Site l raw := ⟨m,p,geom,extra,room,image,span⟩
  have frameRead (j : ℕ) (hj : j<112) (ne : j≠90) : readings m (l.frame+j)=raw (l.frame+j) := by
    rw [image]; exact l.toLayout.published_field raw room ne hj
  have frameSame (j : ℕ) (hj : j<112) : readings patched (l.frame+j)=readings m (l.frame+j) :=
    patch.preserved (l.frame+j) (.inl (by omega)) (.inl (by omega))
  have ctrlRead (j : ℕ) (hj : j<37) : readings m (l.control+j)=raw (l.control+j) := by
    rw [image,TypedTaskBuilder.Layout.published,Function.update_of_ne (by omega : l.control+j≠l.frame+90)]
    apply l.toLayout.image_outside raw _ le_rfl
    rintro (ha|⟨c,_,ha⟩|ha)
    · change l.tasks ≤ l.control+j ∧ _ at ha; omega
    · change l.control+j=l.calls+3*c at ha; omega
    · change l.control+j=l.frame+90 at ha; omega
  have ctrlSame (j : ℕ) (hj : j<37) : readings patched (l.control+j)=readings m (l.control+j) :=
    patch.preserved (l.control+j)
      (ctrlSorted.elim (fun _ => Or.inl (by omega)) (fun _ => Or.inr (by omega)))
      (ctrlMerged.elim (fun _ => Or.inl (by omega)) (fun _ => Or.inr (by omega)))
  have get (j : ℕ) (hj : j ∈ [11,17,31,32,34,35,36]) : readings patched (l.control+j)=a.controls j := by
    have lt : j<37 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hj; omega
    exact (ctrlSame j lt).trans ((ctrlRead j lt).trans (controller j hj))
  obtain ⟨_,_,_,_,_,_,taskBase,pointer⟩ := fields.outer
  have ptr := (frameRead 92 (by decide) (by decide)).trans pointer
  have tab : readings m (l.frame+89)=sl.tasks := (frameRead 89 (by decide) (by decide)).trans (taskBase.trans table)
  have num : readings m (l.frame+90)=count := by rw [image]; exact Function.update_self ..
  refine ⟨ptr,tab,num,(ctrlRead 11 (by decide)).trans ((controller 11 (by decide)).trans four.symm),?_,
    (frameSame 30 (by decide)).trans ((frameRead 30 (by decide) (by decide)).trans width)⟩
  exact ⟨(frameSame 90 (by decide)).trans num,(frameSame 89 (by decide)).trans tab,(frameSame 92 (by decide)).trans ptr,
    get 17 (by decide),get 31 (by decide),get 32 (by decide),get 34 (by decide),get 35 (by decide),get 36 (by decide)⟩

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockProducedInput
section
/-! # The private preparation source of the native owned-row producer

Each compact row indexes the original host cell chosen by the native owner
scan. The real report and sidecar sections give the supplemental input,
the occupied span and tail arrays give the encoder input, and the actual
fixed arenas give the later typed and call allocations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellDispatch CompactMachine CellSparse CellPacket TypedTaskBuilder
open CellPacket.Supplement.Batch

variable {w n : ℕ} {Site : Type} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (a : SignedTaskArena.Layout) (l : CellControlRows.Layout) (raw : ℕ → ℕ)
    (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record) (cells : ℕ → SparseExterior.Owned)

set_option quotPrecheck false
local notation "count" => l.before raw l.cells
local notation "src" => produced l raw p geom extra
local notation "merge" => (fun i => (src i).cell)
local notation "patched" => written m merge count
local notation "old" => (fun i => (src i).typed)
local notation "os" => (fun i => cells (globalCell l.toLayout raw i))
local notation "sl" => SparseExterior.batchLayout a l.frame l.control count
local notation "tasks" => (fun i => (os i).typed sl (old i))

/-- Register the actual native builder output on the owning team as the source for the three
argument passes. The packed extent and word inequalities concern real arrays
and live intervals. The sparse memory itself is obtained by execution. -/
noncomputable def SparseCallInput.ofOwned (fp : (pub 0).val=l.frame) (fields : l.toLayout.Fields raw)
    (room : l.toLayout.Room raw w) (image : readings m=l.toLayout.published raw)
    (word : raw (l.frame+30)=w) (header : l.control+36<2^w) (fourRoom : l.four+4*l.cells≤2^w)
    (table : l.tasks=(a.tasks 0 0 0 0).tasks) (four : l.four=a.before.four)
    (callBase : l.calls=a.before.limit) (cellCount : l.cells=a.cube.cells) (reportCount : l.cells≤a.p.report.cells)
    (controller : ∀ k ∈ [11,17,31,32,34,35,36], raw (l.control+k)=a.controls k)
    (span : ∀ c < l.cells, raw (l.sorted+l.padded+(l.stops+c))-raw (l.sorted+l.padded+c)-1=3*((p c).parts.length+3))
    (frameLow : l.frame+112≤l.sorted ∧ l.frame+112≤l.merged)
    (callsHigh : l.sorted+l.padded≤l.calls ∧ l.merged+l.cells≤l.calls)
    (controlLo : l.frame+112≤l.control) (controlHi : l.control+37≤l.calls ∧ l.control+37≤l.tasks)
    (ctrlSorted : l.control+37≤l.sorted ∨ l.sorted+l.padded≤l.control)
    (ctrlMerged : l.control+37≤l.merged ∨ l.merged+l.cells≤l.control)
    (early : l.frame+112≤a.fragments.external)
    (mergeFields : ∀ i < count, MergeFields (src i) l.tasks l.four i m)
    (ranges : MergeRanges src count l.tasks l.four)
    (global : ∀ c < l.cells, l.owner raw c=l.team → (cells c).global=c)
    (extent : ∀ c < l.cells, l.owner raw c=l.team → (cells c).field.bytes.length ≤ a.fragments.stride)
    (spans : ∀ c < l.cells, l.owner raw c=l.team → (cells c).first+(cells c).field.spans.length≤a.fragments.capacity)
    (tails : ∀ c < l.cells, l.owner raw c=l.team → (cells c).dense+(cells c).field.width+(cells c).field.tail.length≤a.fragments.start)
    (inputs : ∀ c < l.cells, l.owner raw c=l.team → ∀ r ∈ (cells c).field.spans, r.source+r.bits.length≤a.fragments.start)
    (intervals : ∀ i < count, (os i).Initial sl i patched)
    (chunkRegion : ∀ i < count, ∀ x, SparseExterior.TypedSources (old i) x → SparseExterior.inputRegion a count x)
    (arenas : l.toLayout.Arenas raw w tasks)
    (cap : ∀ i < count, ((tasks i).cell.burst w).length≤TeamScales.width n (1/2)) : SparseCallInput pub m := by
  have loaded := produced_headers l raw p geom extra m room span a fields image word table four controller frameLow
    controlLo controlHi ctrlSorted ctrlMerged
  have ptr := loaded.1
  have base := loaded.2.1
  have len := loaded.2.2.1
  have control := loaded.2.2.2.1
  have load := loaded.2.2.2.2.1
  have width := loaded.2.2.2.2.2
  have tableEq : (sl).tasks=l.tasks := table.symm
  have countFit : count≤l.cells := l.before_le raw l.cells
  have bounds := room.frame
  change l.frame+112 < 2^w at bounds
  have tbl := room.tasks
  change l.tasks+7*l.cells < 2^w at tbl
  have taskRoom : (sl).tasks+7*(sl).count ≤ 2^w := by change _+7*count≤_; rw [tableEq]; omega
  have selected (i : ℕ) (hi : i<count) : globalCell l.toLayout raw i<l.cells := (global_spec l.toLayout raw hi).1
  have mine (i : ℕ) (hi : i<count) : l.owner raw (globalCell l.toLayout raw i)=l.team := (global_spec l.toLayout raw hi).2.1
  have numbers (i : ℕ) (hi : i<count) : (os i).global=globalCell l.toLayout raw i := global _ (selected i hi) (mine i hi)
  have ids (i : ℕ) (hi : i<count) : (os i).global<a.fragments.cells := by
    rw [numbers i hi]; change _<a.cube.cells; exact cellCount ▸ selected i hi
  have lengths (i : ℕ) (hi : i<count) := extent _ (selected i hi) (mine i hi)
  have independent := SparseExterior.batch_independent a l.frame l.control count os (countFit.trans reportCount) ids
    (fun i hi => spans _ (selected i hi) (mine i hi)) lengths (fun i hi => tails _ (selected i hi) (mine i hi)) (fun i hi => inputs _ (selected i hi) (mine i hi))
  have distinct : Function.Injective (fun i : Fin count => (os i.val).global) := by
    apply StrictMono.injective
    intro i j lt
    change (os i.val).global<(os j.val).global
    rw [numbers _ i.isLt,numbers _ j.isLt]
    exact global_strict l.toLayout raw lt j.isLt
  have protect := SparseExterior.protected_from_arena a l.frame l.control count os old ids lengths distinct chunkRegion
  have roster := ownerTable_supplemented l raw p geom extra fp fields room image span
    (show l.frame+16≤l.sorted ∧ l.frame+16≤l.merged by omega) callsHigh
  have callPtr : (Frame.ofMemory pub patched).base=a.before.limit := (congrArg Frame.base roster.frame).trans callBase
  have total : (Frame.ofMemory pub patched).count≤a.cube.cells := (congrArg Frame.count roster.frame).le.trans cellCount.le
  have held := SparseExterior.frame_owners_outside a l.frame l.control count os
    (Frame.ofMemory pub patched) ids lengths early callPtr total
  have frameKept := held.1
  have ownerKept := held.2
  have allocation := TypedTaskBuilder.allocated l.toLayout raw room arenas
  have fits (i : ℕ) (hi : i<count) : (tasks i).callRow+2<2^w ∧ (tasks i).cell.Room w := by
    have addr := (arenas.starts i hi).1
    have hc := selected i hi
    have high := room.calls
    change l.calls+3*l.cells<2^w at high
    exact ⟨by rw [addr]; change l.calls+3*(globalCell l.toLayout raw i)+2<_; omega,
      TypedTaskBuilder.task_room l.toLayout raw room arenas hi⟩
  have controls := TypedTaskBuilder.control l.toLayout raw room arenas fp roster.frame
  let logical := TypedTaskBuilder.augmentedInput l.toLayout raw p extra
  apply SparseCallInput.ofNative (n:=n) pub mac s m l.four merge sl os old (fun i => (logical i).directory)
    (fun i => (logical i).privateWires) (fun i => (cells i).field) fp (by change l.frame+92<_; omega)
    (by change readings m (l.frame+92)+11<_; rw [ptr]; omega) len base
    (by change readings m (readings m (l.frame+92)+11)=_; rw [ptr]; exact control) taskRoom
    (by change l.four+4*count≤_; omega)
  · rw [tableEq]; exact fun i hi => ⟨(mergeFields i hi).scalar,(mergeFields i hi).room⟩
  · rw [tableEq]; exact ranges.scanReads
  · exact header
  · exact load
  · exact intervals
  · exact independent
  · exact protect
  · exact width
  · rw [tableEq]; exact ranges.sources m mergeFields
  · intro i hi k hk
    have small : k<112 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; omega
    exact frameKept i hi k small
  · exact ownerKept
  · rw [tableEq]; exact allocation
  · exact fits
  · exact controls
  · exact produced_ordinals pub patched l raw cells p geom extra roster
  · exact cap

/-- A full array of bounded sparse sources can also be used by the owned scan. -/
noncomputable def SparseCallInput.ofProduced (fp : (pub 0).val=l.frame) (fields : l.toLayout.Fields raw)
    (room : l.toLayout.Room raw w) (image : readings m=l.toLayout.published raw)
    (word : raw (l.frame+30)=w) (header : l.control+36<2^w) (fourRoom : l.four+4*l.cells≤2^w)
    (table : l.tasks=(a.tasks 0 0 0 0).tasks) (four : l.four=a.before.four)
    (callBase : l.calls=a.before.limit) (cellCount : l.cells=a.cube.cells) (reportCount : l.cells≤a.p.report.cells)
    (controller : ∀ k ∈ [11,17,31,32,34,35,36], raw (l.control+k)=a.controls k)
    (span : ∀ c < l.cells, raw (l.sorted+l.padded+(l.stops+c))-raw (l.sorted+l.padded+c)-1=3*((p c).parts.length+3))
    (frameLow : l.frame+112≤l.sorted ∧ l.frame+112≤l.merged)
    (callsHigh : l.sorted+l.padded≤l.calls ∧ l.merged+l.cells≤l.calls)
    (controlLo : l.frame+112≤l.control) (controlHi : l.control+37≤l.calls ∧ l.control+37≤l.tasks)
    (ctrlSorted : l.control+37≤l.sorted ∨ l.sorted+l.padded≤l.control)
    (ctrlMerged : l.control+37≤l.merged ∨ l.merged+l.cells≤l.control)
    (early : l.frame+112≤a.fragments.external)
    (mergeFields : ∀ i < count, MergeFields (src i) l.tasks l.four i m)
    (ranges : MergeRanges src count l.tasks l.four)
    (global : ∀ c < l.cells, (cells c).global=c)
    (extent : ∀ c < l.cells, (cells c).field.bytes.length ≤ a.fragments.stride)
    (spans : ∀ c < l.cells, (cells c).first+(cells c).field.spans.length≤a.fragments.capacity)
    (tails : ∀ c < l.cells, (cells c).dense+(cells c).field.width+(cells c).field.tail.length≤a.fragments.start)
    (inputs : ∀ c < l.cells, ∀ r ∈ (cells c).field.spans, r.source+r.bits.length≤a.fragments.start)
    (intervals : ∀ i < count, (os i).Initial sl i patched)
    (chunkRegion : ∀ i < count, ∀ x, SparseExterior.TypedSources (old i) x → SparseExterior.inputRegion a count x)
    (arenas : l.toLayout.Arenas raw w tasks)
    (cap : ∀ i < count, ((tasks i).cell.burst w).length≤TeamScales.width n (1/2)) : SparseCallInput pub m :=
  SparseCallInput.ofOwned pub mac s m a l raw p geom extra cells fp fields room image word header fourRoom table four
    callBase cellCount reportCount controller span frameLow callsHigh controlLo controlHi ctrlSorted ctrlMerged early
    mergeFields ranges (fun c hc _ => global c hc) (fun c hc _ => extent c hc) (fun c hc _ => spans c hc)
    (fun c hc _ => tails c hc) (fun c hc _ => inputs c hc) intervals chunkRegion arenas cap

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalProducedRoster
section
/-! # Occupied task rows on the physical signed sparse argument source -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellDispatch CellPacket CellPacket.Supplement.Batch TypedTaskBuilder

variable {w n : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    {Site : Type}

/-- The occupied rows and disjoint memory intervals of a native task source.
All equalities specify physical data produced by the builder and sparse writer. -/
structure ProducedRoster (a : SignedTaskArena.Layout) (l : CellControlRows.Layout) (raw : ℕ → ℕ)
    (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record) (src : SparseCallInput pub m) : Prop where
  fields : l.toLayout.Fields raw
  room : l.toLayout.Room raw w
  span : ∀ c < l.cells, raw (l.sorted+l.padded+(l.stops+c))-raw (l.sorted+l.padded+c)-1=3*((p c).parts.length+3)
  frameLow : l.frame+16≤l.sorted ∧ l.frame+16≤l.merged
  callsHigh : l.sorted+l.padded≤l.calls ∧ l.merged+l.cells≤l.calls
  merge : src.merge=(fun i => (produced l raw p geom extra i).cell)
  count : src.count=l.before raw l.cells
  layout : src.layout=SparseExterior.batchLayout a l.frame l.control src.count
  globals : ∀ i < src.count, (src.owned i).global<a.fragments.cells
  widths : ∀ i < src.count, (src.owned i).field.bytes.length≤a.fragments.stride
  early : l.frame+112≤a.fragments.external
  /-- Physical starts of the compressed tasks' call, scratch and burst arrays. -/
  taskArena : l.toLayout.Arenas raw w src.tasks

/-- Every source obtained by the native supplemental and compressed-row constructor
has the roster it actually encoded. Compact ordinals are decoded in the original
global order by the task producer. -/
theorem SparseCallInput.ofOwned_roster (a : SignedTaskArena.Layout) (l : CellControlRows.Layout) (raw : ℕ → ℕ)
    (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record) (cells : ℕ → SparseExterior.Owned)
    {fp fields room image word hdr fourRoom table four callBase cellCount reportCount controller span frameLow callsHigh
      controlLo controlHi ctrlSorted ctrlMerged early mergeFields ranges global extent spans tails inputs intervals region arenas cap} :
    ProducedRoster a l raw p geom extra (SparseCallInput.ofOwned (n:=n) pub mac s m a l raw p geom extra cells fp fields
      room image word hdr fourRoom table four callBase cellCount reportCount controller span frameLow callsHigh controlLo
      controlHi ctrlSorted ctrlMerged early mergeFields ranges global extent spans tails inputs intervals region arenas cap) := by
  refine ⟨fields,room,span,⟨by omega,by omega⟩,callsHigh,rfl,rfl,rfl,?_,?_,early,arenas⟩
  · intro i hi
    have h := (global_spec l.toLayout raw hi).1
    change (cells (globalCell l.toLayout raw i)).global<a.cube.cells
    rw [global _ h (global_spec l.toLayout raw hi).2.1,←cellCount]
    exact h
  · intro i hi
    exact extent _ (global_spec l.toLayout raw hi).1 (global_spec l.toLayout raw hi).2.1

/-- The same compact global ordinals for a fully populated source array. -/
theorem SparseCallInput.ofProduced_roster (a : SignedTaskArena.Layout) (l : CellControlRows.Layout) (raw : ℕ → ℕ)
    (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record) (cells : ℕ → SparseExterior.Owned)
    {fp fields room image word hdr fourRoom table four callBase cellCount reportCount controller span frameLow callsHigh
      controlLo controlHi ctrlSorted ctrlMerged early mergeFields ranges global extent spans tails inputs intervals region arenas cap} :
    ProducedRoster a l raw p geom extra (SparseCallInput.ofProduced (n:=n) pub mac s m a l raw p geom extra cells fp fields
      room image word hdr fourRoom table four callBase cellCount reportCount controller span frameLow callsHigh controlLo
      controlHi ctrlSorted ctrlMerged early mergeFields ranges global extent spans tails inputs intervals region arenas cap) :=
  SparseCallInput.ofOwned_roster a l raw p geom extra cells

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryScheduleBudget
section
/-! # Sparse arrays throughout the calibrated history of the actual bottom grid -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Packing Shortening PublicCapacity Diagonal TeamScales Filter VPVNP.VerifierNetwork
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The actual reserved rectangle at the boundary below outer level t. -/
noncomputable def boundary (start t : ℕ) : Shape :=
  epochRows e S.fanIn S.rounds (interiors S) (seedCount S start) (bottom (D := D) start) t

/-- Both boundaries and every input subdivision fit the processor address range. -/
theorem eventually_boundaries {a x : ℕ} (s : EpochScales S a x) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      let start := CoverScale.initialDepth (Cube D) r n
      let V := CoverScale.sites (Cube D) start
      let T := epochs s.τ n
      (∀ t ≤ T, (boundary S start t).volume V ≤ r*n) ∧
      ∀ t < T, ((boundary S start t).subdivide (interiors S)).volume V ≤ r*n := by
  let dirs := Fintype.card (DeckGrid.Direction (Fintype.card (Cube D)))
  let g := PublicCapacity.epochFactor e S.fanIn S.rounds (interiors S) (bins S)
  have hg : 1 ≤ g := epochFactor_pos e S.positiveFanIn _ _ _
  have hτ : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have gr : (s.τ:ℝ)*Real.logb 2 g ≤ (s.α:ℝ)/10 := s.rate hg (epochGrowth_bounds S x).2.2.2.2.1
  have all := eventually_rectangle_range s.alpha_small hτ.le hg gr (dirs+3)
  filter_upwards [all, eventually_grid_volume (Cube D) dirs, eventually_ranges S s (fun _ => 0) (fun _ => 0)]
    with n hmax hbottom hrange
  intro r hr start V T
  have hs := (hrange r hr).1
  have cap : g^T*(bottom (D := D) start).volume V ≤ r*n := hmax r _ (hbottom r hr)
  constructor
  · intro t ht
    exact (epochRows_le e S.positiveFanIn _ _ V _ _ hs (bottom (D := D) start) t).trans
      ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hg ht)).trans cap)
  · intro t ht
    let sub := (boundary S start t).subdivide (interiors S)
    have bound : (sub.parallel S.fanIn).volume V ≤ g^T*(bottom (D:=D) start).volume V :=
      joinedRows_le e S.positiveFanIn _ _ V _ _ hs _ ht S.rounds_pos
    have hsite := Nat.le_mul_of_pos_left sub.sites S.positiveFanIn
    have hedge := Nat.le_mul_of_pos_left sub.edges S.positiveFanIn
    have mono : sub.volume V ≤ (sub.parallel S.fanIn).volume V := by
      dsimp only [Shape.volume,Shape.parallel]
      omega
    exact mono.trans (bound.trans cap)

/-- On the fixed site schedule the actual calibrated copy and rectangular
growth rates pay for the entire accepted-word circuit and all of its count
pins, including every boundary pass and every repeated bottom input. -/
theorem eventually_schedule_history {a x : ℕ} (s : EpochScales S a x) (C exponent Q : ℕ) :
    ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ) ≤ 2^((n:ℝ)^ω) →
      let T := epochs s.τ n
      let start := CoverScale.initialDepth (Cube D) r n
      let V := CoverScale.sites (Cube D) start
      ∀ (σ : Type) [Fintype σ] (O : ℕ → Type) (W G : ℕ → ℕ → Type)
        [∀ t, Fintype (O t)] [∀ t j, Fintype (W t j)] [∀ t j, Fintype (G t j)]
        (f : Frame σ (O 0)) (inner : ∀ t, t<T → Steps S.fanIn S.rounds (W t) (G t))
        (pre : ∀ t, t<T → Frame (Fin (S.fanIn^S.rounds) × O t) (Fin (S.fanIn^S.rounds) × W t 0))
        (post : ∀ t, t<T → Frame ((Fin (S.fanIn^S.rounds) × O t) ⊕ W t S.rounds) (O (t+1))),
        RectangleWork e (interiors S) V (logWidth r n) C exponent (seedCount S start) (bottom (D:=D) start) f inner pre post →
        ((Q*(compile (nestedSteps inner pre post) T le_rfl (repeatLeaf (S.fanIn^S.rounds) f T)).size +
          Fintype.card (Slot (S.fanIn^S.rounds) (fun t => Slot S.fanIn (G t) S.rounds) T) : ℕ) : ℝ) <
          r*(n:ℝ)^(92/100:ℝ) := by
  have hτ : 0<(s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have copies := s.rate (epochCopies_pos S) (epochGrowth_bounds S x).2.1
  have growth := s.rate (epochFactor_pos e S.positiveFanIn S.rounds (interiors S) (bins S))
    (epochGrowth_bounds S x).2.2.2.2.1
  have ht : (s.τ:ℝ)*Real.logb 2 (S.fanIn^S.rounds : ℕ) ≤ (s.α:ℝ) :=
    copies.trans (by linarith [show 0 < (s.α:ℝ) by exact_mod_cast s.alpha_pos])
  obtain ⟨ω,hω,work⟩ := eventually_rectangular_history_92 e (interiors S) (bins S) C exponent Q
    s.alpha_small hτ s.tau_small S.positiveFanIn ht growth
  let dirs := Fintype.card (DeckGrid.Direction (Fintype.card (Cube D)))
  refine ⟨ω,hω,?_⟩
  filter_upwards [work (dirs+3) (by positivity),eventually_grid_volume (Cube D) dirs,
    eventually_ranges S s (fun _ => 0) (fun _ => 0)] with n bound bottomBound ranges
  intro r hr hr' T start V
  exact bound r hr hr' V (seedCount S start) (bottom (D:=D) start) (ranges r hr).1 (bottomBound r hr)

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedTerminalRoutingCapacity
section


/-! # Size of the final cable, placement and cell address directories

The rectangular terminal history and the four exterior cable slots per
team and original tile are both charged. The original bottom descriptions
are counted once per bundle, and the final cell catalog is bounded by the
initial deck cover. These are bounds on the actual padded field arrays.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch Packing Shortening PublicCapacity Diagonal TeamScales Filter
open scoped Classical

/-- All rows charged by the routing output compiler, including the padded
exterior intervals, original bundles and receiving group slots. -/
def routingRows (s : Shape) (cells original live : ℕ) : ℕ :=
  1+CellAddressCircuit.count s.sites (s.edges+4*live) live cells+original+live

/-- The three occurrences of an old edge come from the cable table and
its two ends. Four slots per team/tile bound the grouped exterior widths. -/
theorem routingRows_le (s : Shape) {C tiles original live : ℕ}
    (cells : C ≤ tiles) (bundles : original ≤ live) :
    routingRows s C original live ≤ 3*s.volume tiles+15*live := by
  unfold routingRows CellAddressCircuit.count Shape.volume; omega

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- Uniform bound on the actual final arrays of the selected geometric schedule.
It includes empty cells, old cable holes, exterior holes, and the one-copy
private description rows behind the final receiving blocks. -/
theorem eventually_routing_rows {a x : ℕ} (scale : EpochScales S a x) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let tiles := CoverScale.sites (Cube D) start
      let T := epochs scale.τ n
      let fan := S.fanIn^S.rounds
      let live := teams scale.α scale.τ fan n*tiles
      ∀ C ≤ tiles, (routingRows (boundary S start T) C (fan^T*tiles) live : ℝ) ≤ r*(n:ℝ)^(91/100:ℝ) := by
  let dirs := Fintype.card (DeckGrid.Direction (Fintype.card (Cube D)))
  let A : ℝ := dirs+3
  let g := PublicCapacity.epochFactor e S.fanIn S.rounds (interiors S) (bins S)
  have hg : 1 ≤ g := epochFactor_pos e S.positiveFanIn _ _ _
  have ht : 0 ≤ (scale.τ:ℝ) := by exact_mod_cast scale.tau_pos.le
  have hα : 0 ≤ (scale.α:ℝ) := by exact_mod_cast scale.alpha_pos.le
  have rate := scale.rate hg (epochGrowth_bounds S x).2.2.2.2.1
  have fan := epochCopies_pos S
  have copies := scale.rate fan (epochGrowth_bounds S x).2.1
  have gap := eventually_rpow_gap (show 2*(scale.α:ℝ)+(9/10:ℝ)<91/100 by linarith [scale.alpha_small]) (18*A)
  filter_upwards [eventually_grid_volume (Cube D) dirs,eventually_ranges S scale (fun _ => 0) (fun _ => 0),
    gap,eventually_ge_atTop 1] with n initial range absorb hn
  intro r hr start tiles T f live C hC
  let bot := bottom (D:=D) start
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have pos := zero_lt_one.trans_le hn'
  have low : (bot.volume tiles : ℝ) ≤ A*(r*(n:ℝ)^(9/10:ℝ)) := initial r hr
  have tileCap : (tiles:ℝ) ≤ A*(r*(n:ℝ)^(9/10:ℝ)) := by
    apply le_trans _ low; exact_mod_cast (show tiles ≤ bot.volume tiles by unfold Shape.volume; omega)
  have hrow := epochRows_le e S.positiveFanIn S.rounds (interiors S) tiles (bins S)
    (seedCount S start) (range r hr).1 bot T
  have grow : ((g^T:ℕ):ℝ) ≤ (n:ℝ)^(2*(scale.α:ℝ)) := by
    push_cast
    apply (epoch_growth_le (by exact_mod_cast hg : 1 ≤ (g:ℝ)) hn ht rate).trans
    exact Real.rpow_le_rpow_of_exponent_le hn' (by linarith)
  have ts : (teams scale.α scale.τ f n:ℝ) ≤ (n:ℝ)^(2*(scale.α:ℝ)) :=
    teams_le fan hn ht (copies.trans (by linarith))
  have atLeast : 1 ≤ width n scale.α := Nat.le_floor (by simpa using Real.one_le_rpow hn' hα)
  have count : f^T*tiles ≤ live := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ atLeast)
  have raw := routingRows_le (boundary S start T) hC count
  have bc : ((boundary S start T).volume tiles:ℝ) ≤ ((g^T:ℕ):ℝ)*bot.volume tiles := by exact_mod_cast hrow
  calc
    _ ≤ 3*((boundary S start T).volume tiles:ℝ)+15*(live:ℝ) := by exact_mod_cast raw
    _ ≤ 3*((n:ℝ)^(2*(scale.α:ℝ))*(A*(r*(n:ℝ)^(9/10:ℝ))))+
        15*((n:ℝ)^(2*(scale.α:ℝ))*(A*(r*(n:ℝ)^(9/10:ℝ)))) := by
      apply add_le_add (mul_le_mul_of_nonneg_left (bc.trans (mul_le_mul grow low (by positivity) (by positivity))) (by norm_num))
      dsimp only [live]; push_cast
      exact mul_le_mul_of_nonneg_left (mul_le_mul ts tileCap (by positivity) (by positivity)) (by norm_num)
    _ = r*(18*A*(n:ℝ)^(2*(scale.α:ℝ)+(9/10:ℝ))) := by rw [Real.rpow_add pos]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left absorb (by positivity)

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedTerminalProgramRate
section


/-! # Native clock for the emitted terminal rows of the actual grid history

The selected circuit uses a linear number of row operations up to fixed
powers of the machine word. The full original grid rectangle, exterior
four-slot cable table, original and live placements, and all output bits
are charged before applying the native advice clock.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch Packing Shortening Diagonal TeamScales Filter
open VPVNP.VerifierNetwork GeometryAdviceRate
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {a x : ℕ} (scale : EpochScales S a x)

/-- The physical geometry interpreter and its serialized advice take strictly
less than the paper's 0.93 bound. The true terminal rectangle controls the
row-dependent part, including scalar outputs and their actual bit widths.
The separately charged shared work permits a cumulative staging-width pass
through the interior history. -/
theorem eventually_terminal_program (D₁ D₂ : ℕ) :
    ∃ ω : ℝ, 0<ω ∧ ∀ H A B : ℝ, 0≤H → 0≤A → 0≤B →
      ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
      let start := CoverScale.initialDepth (Cube D) r n
      let tiles := CoverScale.sites (Cube D) start
      let T := epochs scale.τ n
      let fan := S.fanIn^S.rounds
      let live := teams scale.α scale.τ fan n*tiles
      ∀ C ≤ tiles, let R := routingRows (boundary S start T) C (fan^T*tiles) live
      ∀ {X Y V : Type} [Fintype X] [Fintype Y] [Fintype V] {active reserve o b : ℕ}
        (W shared : ℕ) (history : Frame (X ⊕ Y) (V ⊕ Unit)) (order : Y ≃ Fin active) (fit : active ≤ reserve)
        (emit : Frame ((X ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (input : X → Bool),
        1≤b → (W:ℝ) ≤ B*(logWidth r n:ℝ)^D₂ →
        ((history.size+3*(reserve-active)+3+reserve+shared:ℕ):ℝ) ≤ H*r*(n:ℝ)^(92/100:ℝ) →
        ((emit.size+o*b:ℕ):ℝ) ≤ shared+A*R*(logWidth r n:ℝ)^D₁ →
        let table := geometryTable history order fit emit input
        ((GeometryAdviceRate.ticks table.size reserve o b W+packetWords table.size reserve o b*W:ℕ):ℝ) <
          r*(n:ℝ)^(93/100:ℝ) := by
  have hα : (93/100:ℝ)<1-(scale.α:ℝ)/3 := by linarith [scale.alpha_small]
  obtain ⟨ω,positive,clock⟩ := eventually_paper_clock D₁ D₂ hα
  refine ⟨ω,positive,fun H A B hH hA hB => ?_⟩
  filter_upwards [eventually_routing_rows S scale,clock (H+A) B (add_nonneg hH hA) hB,eventually_ge_atTop 1]
    with n rowN time hn
  intro r hr hrω start tiles T fan live C cfits R X Y V _ _ _ active reserve o b W shared history order fit emit input hb hw his rows table
  have lo := rowN r hr C cfits
  change (R:ℝ) ≤ r*(n:ℝ)^(91/100:ℝ) at lo
  have hi := lo.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ)≤n) (by norm_num : (91/100:ℝ)≤92/100)) (Nat.cast_nonneg r))
  have hL : (1:ℝ) ≤ logWidth r n := by exact_mod_cast (GeometryAdviceRate.indexWidths hr hn).1
  have one : (1:ℝ) ≤ (logWidth r n:ℝ)^D₁ := one_le_pow₀ hL
  have size : ((history.size+emit.size+3*(reserve-active)+3+reserve+o*b:ℕ):ℝ) ≤
      (H+A)*r*(n:ℝ)^(92/100:ℝ)*(logWidth r n:ℝ)^D₁ := by
    rw [show history.size+emit.size+3*(reserve-active)+3+reserve+o*b =
      (history.size+3*(reserve-active)+3+reserve)+(emit.size+o*b) by omega,Nat.cast_add]
    have hsum : ((history.size+3*(reserve-active)+3+reserve:ℕ):ℝ)+((emit.size+o*b:ℕ):ℝ) ≤
        H*r*(n:ℝ)^(92/100:ℝ)+A*R*(logWidth r n:ℝ)^D₁ := by
      push_cast only [Nat.cast_add] at his rows ⊢
      linarith only [his,rows]
    calc
      _ ≤ H*r*(n:ℝ)^(92/100:ℝ)+A*R*(logWidth r n:ℝ)^D₁ := hsum
      _ ≤ H*r*(n:ℝ)^(92/100:ℝ)*(logWidth r n:ℝ)^D₁ +
        A*((r:ℝ)*(n:ℝ)^(92/100:ℝ))*(logWidth r n:ℝ)^D₁ := add_le_add
          (le_mul_of_one_le_right (by positivity) one)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi hA) (by positivity))
      _ = _ := by ring
  exact time r (history.size+emit.size+3*(reserve-active)+3) table.size reserve o b W hr hrω hb
    (exportRows_size history order fit emit input) size hw

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end
end

-- CLEAN MODULE OAI.Compact.P108
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedCompleteRoutes
section


/-! # Accounting for every cable that crosses a physical cell boundary -/

namespace OAI
namespace Computability
namespace BorderVNP

open Cover Crossing Epoch Shortening
open scoped Classical BigOperators

variable {D d : ℕ} {P I : Type} [Fintype I] {K : Type*} {bits : P → ℕ} {L : ℝ}

/-- Every cable with different reduced endpoint addresses is active on this route. -/
def Cover.SiteRoutes.CoversCrossings {p : Pack D P bits K} (s : SiteRoutes p I d L) : Prop :=
  ∀ c, reduceMove d (s.origin (p.layout.src c)) ≠ reduceMove d (s.origin (p.layout.dst c)) → s.active c

/-- The active mask is precisely the set of cables between different reduced endpoint addresses. -/
def Cover.SiteRoutes.ExactCrossings {p : Pack D P bits K} (s : SiteRoutes p I d L) : Prop :=
  ∀ c, s.active c ↔ reduceMove d (s.origin (p.layout.src c)) ≠ reduceMove d (s.origin (p.layout.dst c))

/-- All cables with distinct surface endpoints belong to the physical charge mask. -/
def Shortening.PlacedPack.CoversCrossings (p : PlacedPack D P bits K I d) : Prop :=
  ∀ c, p.site (p.pack.layout.src c) ≠ p.site (p.pack.layout.dst c) → p.charged c

/-- For an exact boundary the sum of all crossing cable widths is precisely the measured nonlocal width. -/
theorem Cover.SiteRoutes.intercellWidth_eq {p : Pack D P bits K} (s : SiteRoutes p I d L)
    (mask : s.ExactCrossings) :
    (Diagonal.ExternalSew.intercellWidth p.layout (fun v => reduceMove d (s.origin v)) : ℝ) = s.nonlocalWidth := by
  unfold Diagonal.ExternalSew.intercellWidth testedWidth SiteRoutes.nonlocalWidth
  push_cast
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : s.active c
  · simp [h,(mask c).mp h]
  · simp [h,mt (mask c).mpr h]

/-- On a complete route the measured active width pays for all actual cables that cross its cells. -/
theorem Cover.SiteRoutes.intercellWidth_le {p : Pack D P bits K} (s : SiteRoutes p I d L)
    (complete : s.CoversCrossings) :
    (Diagonal.ExternalSew.intercellWidth p.layout (fun v => reduceMove d (s.origin v)) : ℝ) ≤ s.nonlocalWidth := by
  unfold Diagonal.ExternalSew.intercellWidth testedWidth SiteRoutes.nonlocalWidth
  push_cast
  apply Finset.sum_le_sum
  intro c _
  by_cases h : reduceMove d (s.origin (p.layout.src c)) ≠ reduceMove d (s.origin (p.layout.dst c))
  · simp [h,complete c h]
  · simp only [h,ite_false]
    split_ifs <;> positivity

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedCompleteRouteSubdivision
section


/-! # Complete charge masks through physical site subdivision and level reindexing -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open Crossing Shortening Shortening.Adaptive
open scoped Classical

variable {D d : ℕ} {P I : Type} [Fintype I] {K : Type*} {bits : P → ℕ} {L h : ℝ}
    {p : Pack D P bits K} (s : SiteRoutes p I d L)

/-- Equal reduced site coordinates give the same quotient point in every factor. -/
private theorem site_eq_of_reduction (u v : p.layout.Site)
    (hv : reduceMove d (s.origin u) = reduceMove d (s.origin v)) : s.site u = s.site v := by
  apply PiLp.ext
  intro i
  exact congrArg (deckSite d) (congrFun hv i)

/-- A physically uncharged input cable has no equality vertices, and both original
endpoints have the same surface position. Every hop of an active cable is charged. -/
theorem initialPlaced_coversCrossings [CommSemiring K] (hh : 0 < h) (complete : s.CoversCrossings) :
    (s.initialPlacedPack hh).CoversCrossings := by
  rintro ⟨c,j⟩ hne
  change s.active c = true
  by_contra hn
  have hzero : (s.routes h).interior c = 0 := by simp [routes,hn]
  have j0 : j = 0 := Fin.ext (by have := j.isLt; omega)
  have jlast : j = Fin.last ((s.routes h).interior c) := Fin.ext (by simp [hzero,j0])
  apply hne
  change s.physical h ((p.layout.subdivide (s.routes h)).src ⟨c,j⟩) =
    s.physical h ((p.layout.subdivide (s.routes h)).dst ⟨c,j⟩)
  conv_lhs => rw [j0]
  conv_rhs => rw [jlast]
  simp only [Network.subdivide,Fin.cases_zero,Fin.lastCases_last,physical,Sum.elim_inl]
  exact s.site_eq_of_reduction _ _ (not_ne_iff.mp fun h => hn (complete c h))

/-- Relabeling a depth carries the completeness of the original route. -/
theorem CoversCrossings.reindex {d' : ℕ} (complete : s.CoversCrossings) (eqn : d = d') :
    (reindexRoutes eqn s).CoversCrossings := by subst d'; exact complete

/-- A complete input remains complete under identification of its stored dependent pack and route. -/
theorem CoversCrossings.of_heq {d' : ℕ} {p' : Pack D P bits K} (s' : SiteRoutes p' I d' L) (hd : d' = d)
    (hp : p' = p) (hs : HEq s' s) (complete : s.CoversCrossings) : s'.CoversCrossings := by
  subst d'
  subst p'
  cases eq_of_heq hs
  exact complete

end Cover.SiteRoutes

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.W0062
section


-- SOURCE OAI.Computability.BorderVNP.CubeRouteCompletedPreparation
section
/-! # Joint route preparation from completed native schedules -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open BorderVNP.Cube BorderVNP.Cube.Physical PackedHistoryCircuit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)}
variable {frame : ℕ} {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
variable {startReg endReg : Fin (R+1) → Bank w} {initial final : Fin (R+1) → Memory w}
variable {log : Fin (R+1) → List (TeamRAM.Event w)} {dst ib hb sb : Fin (R+1) → ℕ}
variable {guess : Fin (R+1) → ℕ → Bool}
local notation "entries" => List.length (D.directory pp lp)
local notation "sharedLayout" => ar.sharedRows frame (Fin.val (Prod.fst decl)) (List.length (D.directory pp lp))
local notation "tab" => ar.table frame (List.length (D.directory pp lp)+ar.header.d.choose 2)
local notation "row" => RouteRecords.combinedRow (D.directory pp lp) owner ar.header.blocks ar.K ar.h decl group
local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)
local notation "PF" => fun u => G.processorFields u pin ext (ib u) (hb u) (sb u)
local notation "BF" => fun u => G.transferFrame u wire.header (dst u)

/-- The native pre-scheduler certificate and the actual source words required by both
directions of the transmission theorem. All writer-entry fields come from the recovered histories. -/
theorem SharedRoutePrepared.of_complete_schedules
    (H : ∀ u, WriterHistory ar.n (Tally.selectorWidth ar.n ar.K ar.h) (pub u) (mac u)
      (startReg u) (initial u) (log u) (endReg u) (final u))
    (done : ∀ u, ReturnedWriters ar D pp lp owner decl group ((PL) u) (H u))
    (teamCount : R+1 = ar.teams) (enough : 2 < ar.teams) (widths : wire.width = tableWidth tab row teamCount)
    (space : entries+ar.header.d.choose 2 ≤ ar.maxRows) (arenaFit : ar.stop < 2^w) (rowFit : (tab).RowsFit w row)
    (capacity : ∀ u x y, wire.header+legLoad enough ((tab).widthMatrix row) x y+
      legLoad enough ((tab).widthMatrix row) y x ≤ ((BF) u).capacity)
    (low : frame+112 ≤ ar.header.header) (base : ∀ u, (pub u 0).val = frame)
    (pointers : ∀ u, TablePointers tab (readings (initial u)))
    (sources : ∀ u, ProfileRouteInputs ((PF) u) ((BF) u) (pub u) (guess u) (initial u))
    (inputRoom : ∀ u, ((PF) u).header.length ≤ frame)
    (subRoom : ∀ u, frame+13 < ib u ∧ ib u+((PL) u).count ≤ ar.header.header)
    (frameFit : ∀ u, ((BF) u).Fits w (pub u 0).val)
    {I : Type*} [Fintype I] (cell : I → Fin ar.cells) (id : I ↪ ℕ) (width : I → ℕ)
    (placement : Packing.Directory.BankPlacement D pp lp I cell id width) (bounds : D.DestinationBounds)
    (slabs : ∀ c, Packing.Directory.DataSlabs.size cell width c ≤ ar.cellStride)
    (processors : D.processors = r) (literal : D.literal = G.program.length+t) :
    SharedRoutePrepared G pin ext wire D pp lp owner ar.cellBank ar.cellStride tab row pub final dst ib hb sb guess ∧
      ∀ u, Runs (pub u) (mac u) (scheduleGroups ar.n (Tally.selectorWidth ar.n ar.K ar.h))
        (startReg u) (initial u) (log u) (endReg u) (final u) ∧
        (sharedLayout).Emitted (readings (H u).sharedInput) (readings (final u)) ∧
        (sharedLayout).Fits w (readings (H u).sharedInput) ∧
        SymbolFrame sharedLayout (readings (H u).sharedInput) ar.header.blocks ar.K ar.h decl group := by
  have atWriter (u : Fin (R+1)) :
      (sharedLayout).Fields (readings (H u).sharedInput) ∧ (sharedLayout).Fits w (readings (H u).sharedInput) ∧
      SymbolFrame sharedLayout (readings (H u).sharedInput) ar.header.blocks ar.K ar.h decl group := by
    have eqn := (H u).dataImage (done u).emission.demand.ready
    rw [eqn,← base u]
    exact ⟨(done u).emission.sharedFields,(done u).emission.sharedFit,(done u).emission.symbols⟩
  obtain ⟨ready,rs⟩ := SharedRoutePrepared.of_scheduled_writers H (fun u => (done u).emission.demand)
    teamCount enough widths space arenaFit rowFit capacity low base (fun u => (done u).low) pointers sources inputRoom subRoom
    frameFit (fun u => (atWriter u).1) (fun u => (atWriter u).2.1) (fun u => (atWriter u).2.2)
    (fun u => (done u).emission.pinLayout) cell id width placement bounds slabs processors literal
  exact ⟨ready,fun u => ⟨(rs u).1,(rs u).2,(atWriter u).2⟩⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteCalibratedTable
section
/-! # Physical table widths and link capacity from the native group-prefix return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RouteRecords

open Physical VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator

variable {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig : ℕ → ℕ}
variable {a blocks b K h w : ℕ} {decl : LengthDeclaration a l.groups}
variable {A : Type*} [Fintype A] {label : Fin l.cells → Label (a+1) l.groups} {recv : A → Fin l.cells} {width : A → ℕ}
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {r t : Bank w}
variable {m mt : Memory w} {events : List (TeamRAM.Event w)}

/-- The actual group guard in the native prefix bounds the total width of the physical records
and both directions of every routed link. No second execution of the guard is required. -/
theorem groupPrefix_table_room {α ξ : ℝ} {scale bits : ℕ} (calibrated : FitsLinksAt α ξ scale)
    (f : BroadcastFrame) (base : (pub 0).val = l.frame)
    (setup : GroupWeights.CheckedFrame l teams orig w (TeamScales.exterior ξ f.processors scale))
    (prefixRun : Runs pub mac (LocalRow.groupPrefix a bits) r m events t mt)
    (sched : GroupWeights.ScheduleResult l teams orig (readings mt))
    (image : GroupWeights.PhysicalImage l orig blocks b K h decl label recv width)
    (dir : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (order : Fin (dir.directory pp lp).length ≃ A)
    (sizes : ∀ i : Fin (dir.directory pp lp).length, (dir.directory pp lp)[i.val].width = width (order i))
    (owner : ℕ → Fin (teams.r+1)) (group : Fin l.groups → Fin (teams.r+1))
    (cells : ∀ i : Fin (dir.directory pp lp).length, owner (dir.directory pp lp)[i.val].cell = group (label (recv (order i)) decl.1))
    (owners : ∀ x : Fin l.groups, readings mt (teams.owners+x.val) = (group x).val)
    (tab : TableLayout) (total : tab.count = (dir.directory pp lp).length+l.groups.choose 2)
    (teamCount : teams.r+1 = tab.teams) (hR : 2 < tab.teams) (senders : dir.teams = teams.r+1)
    (storage : dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2))
    (procs : 0 < dir.processors) (fields : 0 < dir.fields) (fields_le : dir.fields ≤ 2) (block : 0 < dir.block)
    (procEq : dir.processors = f.processors) (literal : dir.literal ≤ TeamScales.literal α scale)
    (teamRoom : (tab.teams : ℝ) ≤ (scale:ℝ)^(2*α)) (headerRoom : (f.header : ℝ) ≤ f.processors*(scale:ℝ)^(24/25:ℝ))
    (link : f.link = TeamScales.link ξ tab.teams scale) :
    let rows := combinedRow (dir.directory pp lp) owner blocks K h decl group
    tab.RowsFit w rows ∧ ∀ u v, f.header+Routing.legLoad hR (tab.widthMatrix rows) u v+
      Routing.legLoad hR (tab.widthMatrix rows) v u ≤ f.capacity := by
  intro rows
  obtain ⟨_,_,reg,_,guard⟩ := groupPrefix_budget_return prefixRun
  obtain ⟨inputs,fits⟩ := scheduled_budget_frame setup sched base
  let budget : TeamBudget.Layout := ⟨teams.r+1,TeamScales.exterior ξ f.processors scale,teams.totals⟩
  have passed := ((TeamBudget.check_test pub mac budget reg mt inputs fits).sound guard).1
  have volume : (∑ i : Fin (dir.directory pp lp).length, (dir.directory pp lp)[i.val].width) = ∑ x, width x := by
    simp_rw [sizes]
    exact order.sum_comp width
  have good := rowsFit_of_schedule dir pp lp procs fields storage owner group image sched passed (budgetLimit_fit fits)
    volume tab total teamCount senders
  exact ⟨good,capacity_of_budget_return calibrated pub mac reg mt sched image dir pp lp order sizes owner group cells owners
    tab total teamCount hR f procs fields fields_le block procEq literal teamRoom headerRoom link good inputs fits guard⟩

end Cube.RouteRecords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteCalibratedPreparation
section
/-! # The physical wire layout obtained from the genuine guarded schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open BorderVNP.Cube BorderVNP.Cube.Physical PackedHistoryCircuit

/-- The common native table fixes both routed directions of every physical block.
The header length is chosen before scheduling and is independent of its payload. -/
def scheduledWire {N r link : ℕ} (tab : TableLayout) (row : ℕ → TableRow) (header : ℕ)
    (teams : N = tab.teams) (enough : 2 < tab.teams)
    (fits : ∀ x y, header+legLoad enough (tab.widthMatrix row) x y+legLoad enough (tab.widthMatrix row) y x ≤ r*link) :
    WireLayout N r link := by
  subst N
  exact ⟨enough,tab.widthMatrix row,header,fun b => fits b.val.1 b.val.2⟩

theorem scheduledWire_fields {N r link : ℕ} (tab : TableLayout) (row : ℕ → TableRow) (header : ℕ)
    (teams : N = tab.teams) (enough : 2 < tab.teams)
    (fits : ∀ x y, header+legLoad enough (tab.widthMatrix row) x y+legLoad enough (tab.widthMatrix row) y x ≤ r*link) :
    let L := scheduledWire tab row header teams enough fits
    L.header = header ∧ L.width = tableWidth tab row teams := by
  subst N
  exact ⟨rfl,rfl⟩

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {header : ℕ}
variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)}
variable {frame : ℕ} {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
variable {startReg endReg : Fin (R+1) → Bank w} {initial final : Fin (R+1) → Memory w}
variable {log : Fin (R+1) → List (TeamRAM.Event w)} {dst ib hb sb : Fin (R+1) → ℕ}
variable {guess : Fin (R+1) → ℕ → Bool}
local notation "entries" => List.length (D.directory pp lp)
local notation "sharedLayout" => ar.sharedRows frame (Fin.val (Prod.fst decl)) (List.length (D.directory pp lp))
local notation "tab" => ar.table frame (List.length (D.directory pp lp)+ar.header.d.choose 2)
local notation "row" => RouteRecords.combinedRow (D.directory pp lp) owner ar.header.blocks ar.K ar.h decl group
local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)
local notation "PF" => fun u => G.processorFields u pin ext (ib u) (hb u) (sb u)
local notation "BF" => fun u => G.transferFrame u header (dst u)
local notation "weights" => LocalRow.weightLayout ar frame (Fin.val (Prod.fst decl))
local notation "teamLayout" => LocalRow.teamLayout ar R

/-- Recover the true wire allocation and a joint pre-route certificate from the physical public
schedules. The actual budget guard supplies its capacity. -/
theorem calibrated_sharedRoutePrepared {α ξ : ℝ} {scale : ℕ} (calibrated : RouteRecords.FitsLinksAt α ξ scale)
    (H : ∀ u, WriterHistory ar.n (Tally.selectorWidth ar.n ar.K ar.h) (pub u) (mac u)
      (startReg u) (initial u) (log u) (endReg u) (final u))
    (done : ∀ u, ReturnedWriters ar D pp lp owner decl group ((PL) u) (H u))
    (teamCount : R+1 = ar.teams) (enough : 2 < ar.teams)
    (space : entries+ar.header.d.choose 2 ≤ ar.maxRows) (arenaFit : ar.stop < 2^w)
    (low : frame+112 ≤ ar.header.header) (base : ∀ u, (pub u 0).val = frame)
    (pointers : ∀ u, TablePointers tab (readings (initial u)))
    (sources : ∀ u, ProfileRouteInputs ((PF) u) ((BF) u) (pub u) (guess u) (initial u))
    (inputRoom : ∀ u, ((PF) u).header.length ≤ frame)
    (subRoom : ∀ u, frame+13 < ib u ∧ ib u+((PL) u).count ≤ ar.header.header)
    (frameFit : ∀ u, ((BF) u).Fits w (pub u 0).val)
    {I : Type*} [Fintype I] (cell : I → Fin ar.cells) (id : I ↪ ℕ) (width : I → ℕ)
    (placement : Packing.Directory.BankPlacement D pp lp I cell id width) (bounds : D.DestinationBounds)
    (slabs : ∀ c, Packing.Directory.DataSlabs.size cell width c ≤ ar.cellStride)
    (processors : D.processors = r) (literal : D.literal = G.program.length+t)
    (orig : ℕ → ℕ) {A : Type*} [Fintype A]
    (label : Fin ar.cells → Label (ar.n+1) ar.header.d) (recv : A → Fin ar.cells) (size : A → ℕ)
    (image : GroupWeights.PhysicalImage weights orig ar.header.blocks ar.b ar.K ar.h decl label recv size)
    (setup : GroupWeights.CheckedFrame weights teamLayout orig w (TeamScales.exterior ξ r scale))
    (order : Fin entries ≃ A) (sizes : ∀ i : Fin entries, (D.directory pp lp)[i.val].width = size (order i))
    (cells : ∀ i : Fin entries, owner (D.directory pp lp)[i.val].cell = group (label (recv (order i)) decl.1))
    (sourceTeams : D.teams = R+1) (storage : D.entries*D.description ≤ D.teams*D.processors*(D.literal/2))
    (procs : 0 < D.processors) (fields : 0 < D.fields) (fieldBound : D.fields ≤ 2) (block : 0 < D.block)
    (literalRoom : D.literal ≤ TeamScales.literal α scale)
    (teamRoom : (ar.teams : ℝ) ≤ (scale:ℝ)^(2*α)) (headerRoom : (header : ℝ) ≤ r*(scale:ℝ)^(24/25:ℝ))
    (linkRoom : link = TeamScales.link ξ ar.teams scale)
    (accepted : ∀ {v mv fs}, Runs (pub 0) (mac 0) (LocalRow.groupPrefix ar.n (Tally.selectorWidth ar.n ar.K ar.h))
      (startReg 0) (initial 0) fs v mv →
      GroupWeights.ScheduleResult weights teamLayout orig (readings mv) ∧
      ∀ x : Fin ar.header.d, readings mv (ar.ownerBase+x.val) = (group x).val) :
    ∃ L : WireLayout (R+1) r link, L.header = header ∧ L.width = tableWidth tab row teamCount ∧
      SharedRoutePrepared G pin ext L D pp lp owner ar.cellBank ar.cellStride tab row pub final dst ib hb sb guess ∧
      ∀ u, (sharedLayout).Emitted (readings (H u).sharedInput) (readings (final u)) ∧
        (sharedLayout).Fits w (readings (H u).sharedInput) ∧
        SymbolFrame sharedLayout (readings (H u).sharedInput) ar.header.blocks ar.K ar.h decl group := by
  obtain ⟨v,mv,fs,_,_,_,_,_,run,_,_,_⟩ := (H 0).groupBudget
  obtain ⟨sched,owners⟩ := accepted run
  obtain ⟨rowFit,capacity⟩ := RouteRecords.groupPrefix_table_room calibrated ((BF) 0) (base 0) setup run sched image
    D pp lp order sizes owner group cells owners tab rfl teamCount enough sourceTeams storage procs fields fieldBound
    block processors literalRoom teamRoom headerRoom linkRoom
  have cap : ∀ x y, header+legLoad enough ((tab).widthMatrix row) x y+legLoad enough ((tab).widthMatrix row) y x ≤ r*link := by
    intro x y
    rw [Nat.mul_comm r link]
    exact capacity x y
  let L := scheduledWire tab row header teamCount enough cap
  obtain ⟨length,wid⟩ := scheduledWire_fields tab row header teamCount enough cap
  have rooms (u : Fin (R+1)) (x y : Fin ar.teams) :
      L.header+legLoad enough ((tab).widthMatrix row) x y+legLoad enough ((tab).widthMatrix row) y x ≤
        (G.transferFrame u L.header (dst u)).capacity := by
    rw [length]
    change _ ≤ link*r
    rw [Nat.mul_comm link r]
    exact cap x y
  have physical (u : Fin (R+1)) : ProfileRouteInputs ((PF) u) (G.transferFrame u L.header (dst u))
      (pub u) (guess u) (initial u) := length.symm ▸ sources u
  have fit (u : Fin (R+1)) : (G.transferFrame u L.header (dst u)).Fits w (pub u 0).val := length.symm ▸ frameFit u
  obtain ⟨prepared,actual⟩ := SharedRoutePrepared.of_complete_schedules (wire := L) H done teamCount enough wid space
    arenaFit rowFit rooms low base pointers physical inputRoom subRoom fit cell id width placement bounds slabs processors literal
  exact ⟨L,length,wid,prepared,fun u => (actual u).2⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteCanonicalSchedule
section
/-! # The actual schedule return on the canonical declaration of a packet assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open LocalRow CubeArena CubeHeaderInstall TeamContraction.JointHeader Transmission


variable {w R : ℕ} {a : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {pins : Pins.Layout} {pub : Arg → Word w} {slotted : Memory w} {base : ℕ}
variable {I : Type*} [Fintype I] {cell : I → Fin a.cells} {id : I ↪ ℕ} {widths : I → ℕ}
local notation "initialRAM" => Packing.Directory.ISA.publish slotted (Fin.val (pub 0)) base (D.directory pp lp)
local notation "num" => List.length (D.directory pp lp)

theorem actualMinimum {n d blocks b h K s cap : ℕ} (sel : Packet n d blocks → Selector n K h)
    (raw : Broadcast n d cap) (size : cap = declarationCap n d blocks b h s)
    (spells : (size ▸ raw) = broadcast b s sel) : declarationInRange raw ∧ declaredMinimum raw := by
  subst cap
  change raw = broadcast b s sel at spells
  subst raw
  exact broadcast_passes_minimum b s sel

/-- For the true packet declaration the reached histogram passes every capacity guard.
The returned prefix records both physical directory images, and the full eleven native passes
yield the two writer receipts and their exact clock. -/
theorem SlottedWriter.canonical_schedule (P : SlottedWriter a D pp lp pins pub slotted base cell id widths)
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w) (G : List Bool) (claims : List (List Bool)) (pad : ℕ)
    (select : Packet a.n a.header.d a.header.blocks → Selector a.n a.K a.h) (rawDecl : Broadcast a.n a.header.d a.header.cap)
    (R X : ℕ) :
    let frame := (pub 0).val
    let raw := padded (spelling (G++DeclarationBits.spelling rawDecl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w a.header.d a.n a.header.blocks a.b a.h a.s
    let ext := jointFields (a.extension old) fresh G.length gates outputs width off ell a.header.d a.n a.header.blocks a.b a.h a.s
    let i := chosen a.b a.s select
    let decl : LengthDeclaration a.n a.header.d := (i,subtotals itemRow (crossCount a.b a.s select) i)
    let wl := weightLayout a frame i.val
    let tl := teamLayout a R
    let labelTicks := labelPrefixCost frame (readings initialRAM)
    let ticks := ((labelTicks+publicBootCost a f.dst)+(minimumCost a.n+
      (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+
        (TeamBudget.setup.slots+(R+1)*(TeamBudget.row.slots+1)+1))))+directoryTicks a frame
    CanonicalInput pub mac f a ext raw R X i.val reg initialRAM → ∀ shape : a.header = physical,
      (show a.header.cap = declarationCap a.n a.header.d a.header.blocks a.b a.h a.s by rw [shape]; rfl) ▸ rawDecl = broadcast a.b a.s select →
      frame+112 ≤ a.header.header → f.dst+raw.length ≤ a.header.header → 2 ≤ a.header.d → 0 < a.header.blocks →
      0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w → f.teams=R+1 → a.teams=R+1 → (old 0).val=X →
      1000000 < 2^w → 1000000*X*(R+1) < 2^w → controls+10 < a.header.header →
      readings initialRAM (frame+92)=controls ∧ readings initialRAM (controls+9)=a.cellBank ∧
        readings initialRAM (controls+10)=a.cellStride → num+a.header.d.choose 2 ≤ a.maxRows →
      ∃ tr mid selected, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg initialRAM tr mid selected ∧
        traceCost tr ≤ labelTicks ∧ (∀ x < a.publicBase, readings selected x=readings initialRAM x) ∧
        let input := powerHeaderImage a f.dst (readings selected)
        let group := fun j : Fin a.header.d => TeamNative.owner R (wl.weight input) j.val
        let owner := a.receivingOwner frame i R input
        TestRun pub mac (.block (beforeWriters a.n (selectorWidth a.n a.K a.h))) reg initialRAM ticks True
          (fun z => WriterSources a frame controls f.team R decl group (readings pub) input (readings initialRAM) z.mem w) ∧
        PublicSchedule a D pp lp owner decl group pins pub mac reg initialRAM (ticks+writerTicks num a.header.d) True := by
  intro frame raw physical ext i decl wl tl labelTicks ticks canonical shape spells low copied two blocks bank fit teams reserved
    budget million scaled control pointers rows
  have size : a.header.cap = declarationCap a.n a.header.d a.header.blocks a.b a.h a.s := by rw [shape]; rfl
  obtain ⟨ix,vals⟩ := canonicalRead select rawDecl size spells
  have actual := actualMinimum select rawDecl size spells
  obtain ⟨tr,mid,selected,run,cost,kept,full⟩ := P.pinned_schedule_with_sources f old fresh gates outputs width off ell controls
    mac reg G claims pad rawDecl R X canonical.boot shape low copied two blocks bank fit canonical.fit canonical.cells
    teams reserved budget million scaled control pointers rows
  have eqFin : Fin.ofNat (a.n+1) i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  change readCode (a.n+1) rawDecl.1 = i.val at ix
  simp only [ix,eqFin,vals] at full
  have valid := canonical.guard run
  obtain ⟨before,complete⟩ := full (fun _ => valid.1)
  have admitted := And.intro actual.1 (And.intro actual.2 valid.2)
  refine ⟨tr,mid,selected,run,cost,kept,before.mono le_rfl ⟨fun _ => trivial,fun _ => admitted⟩ (fun _ h => h),
    fun _ => complete.1 admitted,?_⟩
  intro es t mt ret
  exact ⟨trivial,(complete.2 ret).2⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeHostPointers
section
/-! # The host scatter's original and returned public operands

The static host table pointers and packet strides are words of the selected
signed reference packet. The packet base and number of blocks are loaded
indirectly through the installed secondary header. The native directory,
transmission, and owned-group returns preserve these particular reads.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeAllocation

open VPVNP.BurstRAM BorderVNP.Cube RoutingISA RoutingISA.Transmission LocalRow PackedHistoryCircuit

/-- Primary-frame positions of the fixed host addresses and packet shape. -/
def hostPointerFields : List ℕ := [48,56,58,72,88,91,93,94]

/-- All eight length-only operands have their allocated values in this actual memory. -/
def HostPointers (a : CubeArena.Layout) (frame : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ k ∈ hostPointerFields, ∀ value, a.operand k = some value → mem (frame+k) = value

theorem pointer_fit {w : ℕ} (a : CubeArena.Layout)
    (room : a.stop < 2^w) (fixed : templateLimit a.n a.b a.h a.K a.s < 2^w)
    {k v : ℕ} (field : k ∈ hostPointerFields) (operand : a.operand k = some v) : v < 2^w := by
  obtain ⟨_,labels,group,pair,host,records,reserved,endRoom⟩ := a.writer_order
  have ordPower : a.ordinalBase+a.cables=a.powerBase := rfl
  have powerGroup : a.powerBase+(a.n+1)≤a.groupWeights := a.group_order.2.2.2.2.2.2.2.1
  have alpha : a.dataMean+a.alphabet=a.widthBase := rfl
  have widthOrd : a.widthBase≤a.ordinalBase := Nat.le_add_right ..
  have single := a.separated.2.1
  have vertex : a.vertexBase ≤ a.publicBase := Nat.le_add_right ..
  have selector := selector_room a.n a.b a.h a.K a.s
  unfold templateLimit at fixed
  simp only [hostPointerFields,List.mem_cons,List.not_mem_nil,or_false] at field
  rcases field with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [CubeArena.Layout.operand,Option.some.injEq] at operand <;> subst v <;> omega

variable {w : ℕ} (task : SignedTaskArena.Layout) (old : Fin 81 → Word w) (D : Packing.Directory.Layout)
variable (origin edges cells raw team subtotalWidth fresh profile gates outputs width off ell : ℕ)

local notation "selected" => signedProfileExtension task old D origin edges cells raw team subtotalWidth fresh profile gates outputs width off ell

/-- Each of the host words keeps its exact unsigned spelling through the signed
report, geometry, directory and header overlays of the one physical literal. -/
theorem signed_host_pointer (i : Fin 81) (field : 31+i.val ∈ hostPointerFields) (v : ℕ)
    (operand : task.cube.operand (31+i.val)=some v)
    (room : task.cube.stop < 2^w) (fixed : templateLimit task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s < 2^w) :
    (selected i).val = v := by
  have range := pointer_fit task.cube room fixed field operand
  rw [signedProfileExtension_taskWord,task.extension_cube,CubeArena.Layout.extension,operand,Option.elim_some]
  · exact Nat.mod_eq_of_lt range
  all_goals
    simp only [hostPointerFields,List.mem_cons,List.not_mem_nil,or_false,not_or] at field ⊢
    omega

/-- Any genuine boot of this selected reference packet has all the static host
words. Only those eight addresses will be transported to the physical scatter. -/
theorem host_pointers_boot {pub : Arg → Word w} {f : BroadcastFrame} {bits : List Bool} {m : Memory w}
    (pins : BootPins pub f selected bits m) (room : task.cube.stop < 2^w)
    (fixed : templateLimit task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s < 2^w) :
    HostPointers task.cube (pub 0).val (readings m) := by
  intro k field v operand
  have limits : 31 ≤ k ∧ k ≤ 111 := by
    simp only [hostPointerFields,List.mem_cons,List.not_mem_nil,or_false] at field
    omega
  let i : Fin 81 := ⟨k-31,by omega⟩
  have index : 31+i.val=k := by dsimp [i]; omega
  have ext := pins.extension i
  rw [Nat.add_assoc,index] at ext
  exact (congrArg Fin.val ext).trans (signed_host_pointer task old D origin edges cells raw team subtotalWidth
    fresh profile gates outputs width off ell i (index ▸ field) v (index ▸ operand) room fixed)

variable {a : CubeArena.Layout} {frame : ℕ} {before after : ℕ → ℕ}

/-- The eight host operands survive any memory pass preserving their actual addresses. -/
theorem HostPointers.transfer (p : HostPointers a frame before)
    (keep : ∀ k ∈ hostPointerFields, after (frame+k) = before (frame+k)) : HostPointers a frame after :=
  fun k hk v operand => (keep k hk).trans (p k hk v operand)

/-- The original signed pointers survive both actual public directory writers. -/
theorem HostPointers.after_directory (p : HostPointers a frame before)
    {controls R : ℕ} {axis : Fin (a.n+1)} {input : ℕ → ℕ}
    (entry : Evaluator.NativeEntry a frame controls axis R input before after)
    (low : frame+112 ≤ a.header.header) : HostPointers a frame after := by
  apply p.transfer
  intro k field
  simp only [hostPointerFields,List.mem_cons,List.not_mem_nil,or_false] at field
  exact entry.low _ (by omega)

/-- The native data writer changes the record count and output rows. Its real
shared-writer entry still contains the original signed host words. -/
theorem HostPointers.after_data {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {width R controls : ℕ} {axis : Fin (a.n+1)} {rr rt : Bank w} {initial last : Memory w}
    {es : List (TeamRAM.Event w)} {input : ℕ → ℕ}
    (p : HostPointers a (pub 0).val (readings initial))
    (W : Evaluator.WriterHistory a.n width pub mac rr initial es rt last)
    (entry : Evaluator.NativeEntry a (pub 0).val controls axis R input (readings initial) (readings W.dataInput))
    (ready : Evaluator.DataReady pub W.dataInput)
    (records : (DataWriter.layout (readings pub) (readings W.dataInput)).output = a.records)
    (low : (pub 0).val+112 ≤ a.header.header) : HostPointers a (pub 0).val (readings W.sharedInput) := by
  apply (p.after_directory entry low).transfer
  intro k field
  simp only [hostPointerFields,List.mem_cons,List.not_mem_nil,or_false] at field
  have before : (pub 0).val+k < a.records := by have := Evaluator.secondary_le_records a; omega
  apply congrArg Fin.val
  rw [W.dataImage ready,DataWriter.publish,Function.update_of_ne (by omega : (pub 0).val+k ≠ (pub 0).val+13),
    Packing.Directory.ISA.putWords_outside _ _ _ _ (.inl (records ▸ before))]

/-- The stored primary header pointer supplies both indirect operands at the native
host scatter, including the packet address at offset eight. -/
theorem host_header_reads {src final : ℕ → ℕ} {team axis : ℕ} {owner : Fin a.header.d → ℕ}
    {pub : Arg → ℕ} {rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ}
    (scanner : a.ScannerWords frame team axis owner pub src rows)
    (primary : ∀ k ∈ [61,63], final (frame+k)=src (frame+k))
    (secondary : ∀ k ∈ [7,8], final (a.header.header+k)=src (a.header.header+k)) :
    let l := HostScatter.Layout.fromFrame frame final
    l.packets = a.header.packetBase ∧ l.blocks = a.header.blocks ∧ l.bc = a.h*a.b := by
  have header := scanner.setup.header
  change src (pub 0+63)=a.header.header at header
  rw [scanner.frameBase] at header
  have width := scanner.setup.bc
  change src (pub 0+61)=a.h*a.b at width
  rw [scanner.frameBase] at width
  change final (final (frame+63)+8)=_ ∧ final (final (frame+63)+7)=_ ∧ final (frame+61)=_
  rw [primary 63 (by decide),header,secondary 8 (by decide),secondary 7 (by decide),primary 61 (by decide)]
  exact ⟨scanner.setup.bank,scanner.setup.blocks,width⟩

/-- The complete host metadata and both source bases, assembled from actual
static pointer words and indirect secondary-header readback. -/
theorem HostPointers.host_words (p : HostPointers a frame after)
    (dynamic : let l := HostScatter.Layout.fromFrame frame after
      l.packets = a.header.packetBase ∧ l.blocks = a.header.blocks ∧ l.bc = a.h*a.b) :
    HostWords a frame after ∧ (HostScatter.Layout.fromFrame frame after).packets = a.header.packetBase ∧
      (HostScatter.Layout.fromFrame frame after).singles = a.singleBank ∧
      (HostScatter.Layout.fromFrame frame after).selectorWidth = Tally.selectorWidth a.n a.K a.h :=
  ⟨⟨p 48 (by decide) _ rfl,p 56 (by decide) _ rfl,p 58 (by decide) _ rfl,p 72 (by decide) _ rfl,
      p 91 (by decide) _ rfl,dynamic.2.1,dynamic.2.2,p 93 (by decide) _ rfl⟩,
    dynamic.1,p 88 (by decide) _ rfl,p 94 (by decide) _ rfl⟩

end FiniteEvaluator.CubeAllocation

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator.CubeAllocation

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

/-- The actual returned owned-group memory has every static and indirect host
scatter operand. The native writes to the event and vertex counters lie outside
each required primary or secondary frame word. -/
theorem SharedWriters.owned_host_words (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q)
    (u : Fin (R+1)) (static : HostPointers ar g.frame (src u)) :
    let frame := readings (F.pub u) 0
    let mem := readings (F.output u)
    let l := HostScatter.Layout.fromFrame frame mem
    HostWords ar frame mem ∧ l.packets = ar.header.packetBase ∧ l.singles = ar.singleBank ∧
      l.selectorWidth = Tally.selectorWidth ar.n ar.K ar.h := by
  intro frame mem l
  have actual : frame = readings (H u).pub 0 := by dsimp only [frame]; rw [handoff.pub u]
  have base : g.frame = frame := (handoff.frame u).trans actual.symm
  have low := (handoff.room u).primary
  rw [←actual] at low
  have bounds := ar.writer_order
  have below : ar.header.header+13 ≤ ar.records := by omega
  have primary (k : ℕ) (endFrame : k < 112) (emit : k ≠ 13) (vertex : k ≠ 46) :
      mem (frame+k) = src u (frame+k) :=
    writer.owned_output_static symbols handoff receipt u _ (by omega) (.inl (by omega))
      (by rw [base]; omega) (by change frame+k ≠ frame+46; omega)
  rw [base] at static
  apply HostPointers.host_words
  · apply static.transfer
    intro k field
    simp only [hostPointerFields,List.mem_cons,List.not_mem_nil,or_false] at field
    exact primary k (by omega) (by omega) (by omega)
  · have scanner := handoff.source u
    rw [←actual] at scanner
    apply host_header_reads scanner
    · intro k field
      simp only [List.mem_cons,List.not_mem_nil,or_false] at field
      exact primary k (by omega) (by omega) (by omega)
    · intro k field
      simp only [List.mem_cons,List.not_mem_nil,or_false] at field
      exact writer.owned_output_static symbols handoff receipt u _ (by omega) (.inl (by omega))
        (by rw [base]; omega) (by change ar.header.header+k ≠ frame+46; omega)

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterOwnedPaddingFrame
section
/-! # Primary and secondary padding fields on the recovered native memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator Evaluator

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

open FiniteEvaluator.CubeAllocation

/-- On the actual owned return the primary pointers, chosen power and indirect
bank words decode to the allocated padding layout. The numerical header bounds
and every symbol owner follow from the same handoff. -/
theorem SharedWriters.owned_padding_frame (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q) (u : Fin (R+1))
    (pointers : HostPointers ar g.frame (src u))
    (width : readings (F.output u) (readings (F.pub u) 0+57) = ar.widthBase) :
    let frame := readings (F.pub u) 0
    let mem := readings (F.output u)
    Padding.Layout.fromFrame frame mem = (Padding.arenaPointers ar).layout frame u.val ar.header.packetBase
      decl.1 ar.header.d ar.header.blocks ar.b ar.h ar.K ar.s ∧
    Padding.HeaderFits w frame mem ∧ ∀ j : Fin ar.header.d, mem (ar.ownerBase+j.val) = (group j).val := by
  intro frame mem
  have actual : frame = readings (H u).pub 0 := congrFun (congrArg readings (handoff.pub u)) 0
  have base : g.frame = frame := (handoff.frame u).trans actual.symm
  have room := handoff.room u
  have scanner := handoff.source u
  rw [←actual] at room scanner
  have primary := room.primary
  obtain ⟨header,labels,groupLo,ownerEnd,pairEnd,hostEnd,recordsEnd,stop⟩ := ar.writer_order
  obtain ⟨_,_,_,_,_,_,powerLo,powerHi,groupHi,teamHi,_,_,_⟩ := ar.group_order
  have bound := room.stopFit
  have scalar (j : ℕ) (hj : j < 112) (h13 : j ≠ 13) (h46 : j ≠ 46) : mem (frame+j) = src u (frame+j) :=
    writer.owned_output_static symbols handoff receipt u _ (by omega) (.inl (by omega))
      (by rw [base]; omega) (by change frame+j ≠ frame+46; omega)
  have secondary (j : ℕ) (hj : j < 13) : mem (ar.header.header+j) = src u (ar.header.header+j) :=
    writer.owned_output_static symbols handoff receipt u _ (by omega) (.inl (by omega))
      (by rw [base]; omega) (by change ar.header.header+j ≠ frame+46; omega)
  have upper (x : ℕ) (lo : ar.publicBase ≤ x) (hi : x < ar.records) : mem x = src u x :=
    writer.owned_output_static symbols handoff receipt u x hi (.inr lo)
      (by rw [base]; omega) (by change x ≠ frame+46; omega)
  obtain ⟨host,packet,single,selector⟩ := writer.owned_host_words symbols handoff receipt u pointers
  have groupWord : mem (frame+59) = ar.header.d :=
    (scalar 59 (by decide) (by decide) (by decide)).trans (actual ▸ scanner.setup.d)
  have powWord : mem (frame+62) = ar.powerBase :=
    (scalar 62 (by decide) (by decide) (by decide)).trans (actual ▸ scanner.setup.power)
  have hdr : mem (frame+63) = ar.header.header :=
    (scalar 63 (by decide) (by decide) (by decide)).trans (actual ▸ scanner.setup.header)
  have ax := (secondary 5 (by decide)).trans scanner.chosen
  have idx := decl.1.isLt
  have pow := (upper (ar.powerBase+decl.1.val) (by omega) (by omega)).trans (scanner.setup.powers decl.1.val (by omega))
  have own := (scalar 77 (by decide) (by decide) (by decide)).trans scanner.ownersBase
  have site : mem frame = u.val := by simpa using (scalar 0 (by decide) (by decide) (by decide)).trans (by simpa using scanner.teamID)
  have alpha : mem (frame+56) = ar.alphabet := host.alphabet
  have pairs : mem (frame+91) = ar.pairDirectory := host.pairs
  have singleWord : mem (frame+88) = ar.singleBank := single
  have packetWord := (secondary 8 (by decide)).trans scanner.setup.bank
  have blocks := (secondary 7 (by decide)).trans scanner.setup.blocks
  have bc : mem (frame+61) = ar.h*ar.b := host.width
  have bw : mem (frame+93) = Tally.bankWidth ar.n ar.b ar.h ar.K ar.s := host.packetWidth
  have sw : mem (frame+94) = Tally.selectorWidth ar.n ar.K ar.h := selector
  have physical := Padding.physicalRoom_of_arena ar frame u.val decl.1 room.alphabet bound
  refine ⟨?_,⟨by omega,by rw [hdr]; omega,by rw [powWord,hdr,ax]; omega,by rw [alpha]; exact physical.pairs⟩,?_⟩
  · change mem (frame+57) = ar.widthBase at width
    dsimp only [Padding.Layout.fromFrame]
    rw [groupWord,alpha,powWord,hdr,ax,pow,own,width,pairs,singleWord,packetWord,blocks,bc,bw,sw,site]
    rfl
  · intro j
    have hj := j.isLt
    exact (upper _ (by omega) (by omega)).trans (scanner.owners j)

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeRouteInverse
section
/-! # The shared native exterior reconstructed by the signed prefix decoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    (S : SourceReports ar owners) (F : PreparationFrame G L ar decl header pin pub mac reg mem)
    (B : F.Builders fixed id owners)

/-- Before the private reports are interpreted, the inverse route fixes every
physical input wire. This includes the common header and both legs of the
relayed payload, with the unused physical positions filled by zero. -/
theorem PreparationFrame.replay_exterior (raw : SharedWords ar decl) :
    (F.replay fixed raw).1.val = cubeExterior G L F.tab F.row F.dataDir F.privatePlacement F.livePlacement
      F.guess F.rows raw.val header F.length := rfl

/-- Replaying the source reports through the entire pre-call prefix restores
the exact shared wires of their routed assignment, independently of the
report guesses. -/
theorem PreparationFrame.sourceEquiv_exterior (agree : F.SourceAgreement fixed S B)
    (q : {v : Declared ar owners decl // S.pins v.val}) (reports : S.actual q.val.val) :
    ((F.sourceEquiv fixed S B agree).symm ⟨q,reports⟩).1.val =
      cubeExterior G L F.tab F.row F.dataDir F.privatePlacement F.livePlacement F.guess F.rows
        (Scatter.Assignment.Routed.encode owners q.val.val).shared header F.length := by
  change (F.replay fixed (declaredWords ar owners decl q.val)).1.val = _
  exact F.replay_exterior fixed (declaredWords ar owners decl q.val)

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalAllBroadcastReadback
section
/-! # Physical exterior and raw cube prefix of each reconstructed positive preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge) (ar : CubeArena.Layout)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (S : SourceReports ar owners)
    (L : RawBroadcast ar → WireLayout (R+1) r link) (fixed : Block (R+1)) (header : RawBroadcast ar → List Bool)
    (pin : Fin d → Bool)

variable (pub : ∀ c : RawBroadcast ar, HeaderExterior (L c) (header c) → Fin (R+1) → Arg → Word w)
    (mac : ∀ c : RawBroadcast ar, HeaderExterior (L c) (header c) → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : ∀ c : RawBroadcast ar, HeaderExterior (L c) (header c) → Fin (R+1) → Bank w) (mem : ∀ c : RawBroadcast ar, HeaderExterior (L c) (header c) → Fin (R+1) → Memory w)

variable (allowed : RawBroadcast ar → Prop)
    (checked : ∀ c : RawBroadcast ar, BroadcastPreparations ar id L header pub mac reg mem c → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners,
      allowed (routeBroadcast ar owners q).val)
    (frames : ∀ c : CheckedBroadcast ar, allowed c.val → PreparationFrame G (L c.val) ar (decodedBroadcast ar c.val)
      (header c.val) pin (pub c.val) (mac c.val) (reg c.val) (mem c.val))
    (builders : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frames c a).Builders fixed id owners)
    (source : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frames c a).SourceAgreement fixed S (builders c a))

local notation3 (prettyPrint := false) "joint" => allBroadcastPreparedEquiv G ar owners id S L fixed header pin
  pub mac reg mem allowed checked honest frames builders source

/-- Reconstructing a complete native preparation uses exactly the true
least-coordinate declaration of its routed cube assignment. -/
theorem allBroadcastPreparedEquiv_cube
    (q : {v : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners // S.pins v}) (reports : S.actual q.val) :
    ((joint).symm ⟨q,reports⟩).1 = (routeBroadcast ar owners q.val).val := rfl

set_option maxHeartbeats 60000 in
/-- Reconstructing a complete native preparation fills its whole physical
exterior with the original pin-induced data and the route assignment's
own shared words. The report values cannot change any of those wires. -/
theorem allBroadcastPreparedEquiv_exterior
    (q : {v : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners // S.pins v}) (reports : S.actual q.val) :
    let c := routeBroadcast ar owners q.val
    let f := frames c (honest q.val)
    ((joint).symm ⟨q,reports⟩).2.1.val = cubeExterior G (L c.val) f.tab f.row f.dataDir f.privatePlacement
      f.livePlacement f.guess f.rows (Scatter.Assignment.Routed.encode owners q.val).shared (header c.val) f.length := by
  intro c f
  exact PreparationFrame.sourceEquiv_exterior (G := G) (L := L c.val) (ar := ar)
    (decl := decodedBroadcast ar c.val) (header := header c.val) (pin := pin) (pub := pub c.val)
    (mac := mac c.val) (reg := reg c.val) (mem := mem c.val) (id := id) (owners := owners)
    fixed S f (builders c (honest q.val)) (source c (honest q.val))
    ⟨⟨q.val,(decoded_routeBroadcast ar owners q.val).symm⟩,q.property⟩ reports

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalBroadcastPreparationRestore
section
/-! # Recovering the complete preparation at the physical admissible broadcast -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge) (ar : CubeArena.Layout)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (S : SourceReports ar owners)
    (L : RawBroadcast ar → WireLayout (R+1) r link) (fixed : Block (R+1)) (header : RawBroadcast ar → List Bool)
    (pin : Fin d → Bool)

variable (pub : ∀ c : RawBroadcast ar, HeaderExterior (L c) (header c) → Fin (R+1) → Arg → Word w)
    (mac : ∀ c : RawBroadcast ar, HeaderExterior (L c) (header c) → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : ∀ c : RawBroadcast ar, HeaderExterior (L c) (header c) → Fin (R+1) → Bank w) (mem : ∀ c : RawBroadcast ar, HeaderExterior (L c) (header c) → Fin (R+1) → Memory w)

variable (allowed : RawBroadcast ar → Prop)
    (checked : ∀ c : RawBroadcast ar, BroadcastPreparations ar id L header pub mac reg mem c → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners,
      allowed (routeBroadcast ar owners q).val)
    (frames : ∀ c : CheckedBroadcast ar, allowed c.val → PreparationFrame G (L c.val) ar (decodedBroadcast ar c.val)
      (header c.val) pin (pub c.val) (mac c.val) (reg c.val) (mem c.val))
    (builders : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frames c a).Builders fixed id owners)
    (source : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frames c a).SourceAgreement fixed S (builders c a))

local notation3 (prettyPrint := false) "joint" => allBroadcastPreparedEquiv G ar owners id S L fixed header pin
  pub mac reg mem allowed checked honest frames builders source

/-- Restoring the cube, routing, and report fields returns the entire actual
per-team preparation from their single admissible broadcast. This preserves
its chronological tuple as well as the original exterior. -/
theorem allBroadcastPreparedEquiv_restored
    (q : {v : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners // S.pins v}) (reports : S.actual q.val) :
    let c := routeBroadcast ar owners q.val
    let f := frames c (honest q.val)
    let restored := (PreparationFrame.sourceEquiv (G := G) (L := L c.val) (ar := ar)
      (decl := decodedBroadcast ar c.val) (header := header c.val) (pin := pin) (pub := pub c.val)
      (mac := mac c.val) (reg := reg c.val) (mem := mem c.val) (id := id) (owners := owners)
      fixed S f (builders c (honest q.val)) (source c (honest q.val))).symm
      ⟨⟨⟨q.val,(decoded_routeBroadcast ar owners q.val).symm⟩,q.property⟩,reports⟩
    (joint).symm ⟨q,reports⟩ = ⟨c.val,restored⟩  := by
  dsimp only
  unfold allBroadcastPreparedEquiv
  dsimp only [Equiv.trans, Equiv.sigmaCongrRight, Equiv.symm, Equiv.coe_fn_mk]
  dsimp only [Function.comp]

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEnrichedNamedPath
section
/-!
# The assigned state and physical kernel family of a finite prepared path

Every level stores its actual occupied table, sparse directory and local
geometric invariant. The histogram pins of the normalized history are
identified with the concrete seed, term and bit triple of each physical node.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath

open Crossing Cover Cover.Frame Epoch Epoch.Round Shortening Shortening.Adaptive Packing Physical
open Shortening.PublicRelative Shortening.PreparedBins NamedKernel
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u v
variable {D m b k : ℕ} [NeZero D] {K : Type u} [Field K] {P : Type} {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} (p : SourcePath b e h H ν) (last high : ℕ) (V E : ℕ → ℕ) (w : ℕ)

/-- Actual occupied public rows at each path level, with one shared word width. -/
noncomputable abbrev StatePins (j : ℕ) := Pins (p.catalog j) (p.asPath.depth last high j+1) (V j) (E j) w

/-- A named physical pack carrying its whole assigned state and any retained local payload. -/
noncomputable abbrev NamedAt (P : Type) (bits : P → ℕ) (k : ℕ) (Extra : ℕ → Type v) (j : ℕ) :=
  NamedState.At (D := D) (K := K) (lev := p.asPath.depth last high) (V := V) (E := E)
    (W := p.StatePins last high V E w) (Extra := Extra) (k := k) (bits := bits) j

variable [Fintype P] {Extra : ℕ → Type v} (cap : ℕ → ℕ)

/-- Admissibility of the literal named input, with expanded records for the
next count bound. The parameter allows further invariants on the actual
payload and full assigned pin vector. -/
structure NamedGood
    (keep : ∀ j, p.NamedAt last high V E w P bits k Extra j → Prop)
    (j : ℕ) (x : p.NamedAt last high V E w P bits k Extra j) : Prop where
  /-- The selected physical node's sites, charged segments and true midpoints. -/
  placed : Catalog.PlacedAt (p.catalog j) h x.placed
  /-- The stored bits encode the named directory, including cable occupancy. -/
  reads : x.names.Reads (p.catalog j) (segmentField (factorEnum D) (p.catalog j) rfl) x.words
  /-- The current layer's per-tile bound pays for all cable widths. -/
  expanded : ∃ r, RecordsWithin x.placed r true (cap j)
  /-- Further facts retained about this particular assigned state. -/
  retained : keep j x

/-- A native frame using ordinary seed/term/bit triples before reindexing
to the normalized program's histogram pins. -/
noncomputable abbrev Node (k : ℕ) (i : Fin b) :=
  Frame ((Fin k × p.StatePins last high V E w i.val) ⊕
    Shortening.PublicDenseReceipt.Words (Shortening.PublicDenseReceipt.Seed (p.pattern i).bins (p.asPath.depth last high (i.val+1))) e.count w)
    (p.StatePins last high V E w (i.val+1) ⊕ Unit)

/-- The single physical node family assembled using the canonical history pins. -/
noncomputable def namedKernels (nodes : ∀ i : Fin b, p.Node last high V E w k i) :
    Steps k b (p.StatePins last high V E w)
      (Pin (Cube D) (fun i => (p.pattern i).bins.Bin) (p.asPath.depth last high) e.count (fun _ => w)) :=
  fun j hj => scheduled (nodes ⟨j,hj⟩) (pinEquiv (I := Cube D) (B := fun i => (p.pattern i).bins.Bin) (depth := p.asPath.depth last high) (e := e) (fun _ => w) ⟨j,hj⟩) id

omit [Fintype P] in
/-- Reindexing a physical node to the public history preserves its entire gate count. -/
theorem namedKernels_size (nodes : ∀ i : Fin b, p.Node last high V E w k i) (i : Fin b) :
    (p.namedKernels last high V E w nodes i.val i.isLt).size = (nodes i).size := scheduled_size ..

end PackedHistoryCircuit.Normalized.SourcePath

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEnrichedNamedProgram
section
/-!
# A normalized program of the literal named physical node circuits

The motion and stage of each admissible child tuple are taken from its own
physical node execution. Guessing any valid histogram saves the actual
output pins and sparse rows, and the resulting state is admissible at the
next source level. The guard accepts exactly the normalized history codec.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath

open Crossing Cover Cover.Frame Epoch Epoch.Round Shortening Shortening.Adaptive Packing Physical
open Shortening.PublicRelative Shortening.PreparedBins Shortening.PublicParallel Shortening.StaticRows NamedKernel
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u v
variable {D m b k : ℕ} [NeZero D] {K : Type u} [Field K] {P : Type} [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} (p : SourcePath b e h H ν) (last high : ℕ)
    (V E : ℕ → ℕ) (w : ℕ) (cap : ℕ → ℕ) {Extra : ℕ → Type v}
    (keep : ∀ j, p.NamedAt last high V E w P bits k Extra j → Prop) (hk : 0<k)

/-- Actual geometric projection of the admissible named state. -/
noncomputable abbrev namedView (j : ℕ) (x : (NamedState.Admissible (p.NamedGood last high V E w cap keep) j)) := x.val.placed

/-- Every input cable uses its actual sparse name within its child rectangle. -/
noncomputable abbrev childSlots (i : Fin b) (c : Fin k → (NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val)) : CableSlots (raw fun j => (c j).val.placed) :=
  ⟨k*E i.val,parallelName fun j => (c j).val.names.cables⟩


set_option genInjectivity false in
/-- The complete named program and its selected, measured, circuit-correct
stages. The original sparse input and destination rows remain explicit. -/
structure NamedRun (nodes : ∀ i : Fin b, p.Node last high V E w k i) where
  /-- The normalized physical history on its actual admissible named arrays. -/
  program : Normalized.Program (A := NamedState.Admissible (p.NamedGood last high V E w cap keep))
    (depth := p.asPath.depth last high) (B := fun i => (p.pattern i).bins.Bin) e (p.namedView last high V E w cap keep)
  /-- Every attained count fits the public histogram width. -/
  fits : program.Fits (fun _ => w)
  /-- The real shared node circuit enforces the exact histogram encoder. -/
  correct : LocalCorrect (program.codec fits) (NamedState.represents (good := p.NamedGood last high V E w cap keep)) (p.namedKernels last high V E w nodes)
  /-- The selected labels and motions from the actual child words. -/
  selected : ∀ (i : Fin b) (c : Fin k → (NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val)),
    (p.pattern i).SelectionAt (p.stepDepth last high i) (fun j => (c j).val.placed) hk
  /-- The physical stage is the one installed on these words and input names. -/
  installed : ∀ (i : Fin b) (c : Fin k → NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val), p.InstalledStage last high (p.namedView last high V E w cap keep) hk i c (selected i c) (p.childSlots last high V E w cap keep i c) (program.stage i c)
  /-- Actual sparse destination rows used on each history. -/
  directory : ∀ (i : Fin b) (c : Fin k → NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val) (q : (program.stage i c).Index e),
    Directory ((program.stage i c).result e q) (V (i.val+1)) (E (i.val+1))
  /-- The seed rectangle of the actual public compiler. -/
  seedCount : Fin b → ℕ
  /-- Static seed numbering shared by the population pass, output site names and output cables. -/
  seedCode : ∀ i : Fin b, Shortening.PublicDenseReceipt.Seed (p.pattern i).bins
    (p.asPath.depth last high (i.val+1)) ≃ Fin (seedCount i)
  /-- The old-only intermediate frame of the very same selected node. -/
  operands : ∀ i : Fin b, Shortening.PublicDenseReceipt.Operands (Fin k × p.StatePins last high V E w i.val)
    (Shortening.PublicDenseReceipt.Seed (p.pattern i).bins (p.asPath.depth last high (i.val+1))) D (k*E i.val) w
  /-- The actual bin key is a deck address followed by the fixed relative bin tag. -/
  keyBits : ∀ i, (operands i).keyBits = Shortening.PublicDenseReceipt.operandBits D (p.pattern i).bins.Bin
    (p.asPath.depth last high (i.val+1))
  /-- All gates of the old-only operand table are covered by this actual geometry pass. -/
  operand_size : ∀ i, (operands i).frame.size ≤ (nodes i).size
  /-- The complete table computed from the assigned child words describes this chosen stage. -/
  operand_read : ∀ (i : Fin b) (c : Fin k → NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val),
    (operands i).OnStage e (program.stage i c) (parallelName fun j => (c j).val.names.sites)
      (parallelName fun j => (c j).val.names.cables) (seedCode i) (fun z => (c z.1).val.words z.2)
  /-- Both site and cable numbers use the source table's own fixed seed ordering. -/
  numbered : ∀ (i : Fin b) (c : Fin k → NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val) hist,
    (∀ v, ((directory i c hist).sites v).val = (siteRows e (program.stage i c).input
      (parallelName fun j => (c j).val.names.sites) (seedCode i).toEmbedding v).val) ∧
    ∀ z, ((directory i c hist).cables z).val = (program.stage i c).cableNumber e (seedCode i).toEmbedding hist z
  /-- The stored network is the exact dense reindexing at its assigned rows. -/
  stored : ∀ (i : Fin b) (c : Fin k → NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val) (q : (program.stage i c).Index e), (program.advance i c q).val.placed = ((program.stage i c).result e q).dense (directory i c q).cables

  /-- The actual saved state carries the very same sparse site and cable directory. -/
  saved_names : ∀ (i : Fin b) (c : Fin k → NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val) (q : (program.stage i c).Index e),
    HEq (program.advance i c q).val.names (directory i c q).dense

variable {p last high V E w cap keep hk} in
/-- The actual source order numbers both output rectangles throughout all accepted branches. -/
theorem NamedRun.fixed_directory_numbers {nodes : ∀ i : Fin b, p.Node last high V E w k i}
    (r : p.NamedRun last high V E w cap keep hk nodes) (i : Fin b) :
    ∃ seeds : ℕ, ∃ seed : Shortening.PublicDenseReceipt.Seed (p.pattern i).bins (p.asPath.depth last high (i.val+1)) ≃ Fin seeds,
      ∀ (c : Fin k → NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val) hist,
        (∀ v, ((r.directory i c hist).sites v).val = (siteRows e (r.program.stage i c).input
          (parallelName fun j => (c j).val.names.sites) seed.toEmbedding v).val) ∧
        ∀ z, ((r.directory i c hist).cables z).val = (r.program.stage i c).cableNumber e seed.toEmbedding hist z :=
  ⟨r.seedCount i,r.seedCode i,r.numbered i⟩

variable {p last high V E w cap keep hk} in
/-- The fixed site ordering of all physical branch successors. -/
theorem NamedRun.fixed_site_numbers {nodes : ∀ i : Fin b, p.Node last high V E w k i}
    (r : p.NamedRun last high V E w cap keep hk nodes) (i : Fin b) :
    ∃ seeds : ℕ, ∃ seed : Shortening.PublicDenseReceipt.Seed (p.pattern i).bins (p.asPath.depth last high (i.val+1)) ≃ Fin seeds,
      ∀ (c : Fin k → NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val) hist v,
        ((r.directory i c hist).sites v).val = (siteRows e (r.program.stage i c).input
          (parallelName fun j => (c j).val.names.sites) seed.toEmbedding v).val := by
  obtain ⟨n,seed,names⟩ := r.fixed_directory_numbers i
  exact ⟨n,seed,fun c hist => (names c hist).1⟩

variable {p last high V E w cap keep hk} in
/-- Specialize the one fixed stage-wide seed ordering to the chosen child words. -/
theorem NamedRun.site_numbers {nodes : ∀ i : Fin b, p.Node last high V E w k i}
    (r : p.NamedRun last high V E w cap keep hk nodes) (i : Fin b)
    (c : Fin k → NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val) :
    ∃ seeds : ℕ, ∃ seed : Shortening.PublicDenseReceipt.Seed (p.pattern i).bins (p.asPath.depth last high (i.val+1)) ≃ Fin seeds,
      ∀ hist v, ((r.directory i c hist).sites v).val = (siteRows e (r.program.stage i c).input
        (parallelName fun j => (c j).val.names.sites) seed.toEmbedding v).val := by
  obtain ⟨seeds,seed,hs⟩ := r.fixed_site_numbers i
  exact ⟨seeds,seed,hs c⟩

/-- Each retained old site occupies its original within-copy sparse row. -/
theorem NamedRun.retained_sites {nodes : ∀ i : Fin b, p.Node last high V E w k i}
    (r : p.NamedRun last high V E w cap keep hk nodes) (i : Fin b)
    (c : Fin k → NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val)
    (q : (r.program.stage i c).Index e) (v : (raw fun j => (c j).val.placed).layout.Site) :
    ((r.directory i c q).sites (.inl v)).val = ((parallelName fun j => (c j).val.names.sites) v).val := by
  obtain ⟨_,_,names⟩ := r.site_numbers i c
  exact names q (.inl v)

/-- The exact destination names consumed by quantitative geometry and record replay. -/
noncomputable def NamedRun.saveNames {nodes : ∀ i : Fin b, p.Node last high V E w k i}
    (r : p.NamedRun last high V E w cap keep hk nodes) : r.program.SaveNames where
  capacity := fun i _ _ => E (i.val+1)
  number := fun i c q => (r.directory i c q).cables
  stored := r.stored

/-- Any extra payload invariant can be extended on the exact serialized bits
of an attained node. The common geometric, record and directory invariants
are discharged by the physical kernel itself. -/
def RetainsNamed : Prop :=
  ∀ (i : Fin b) (c : Fin k → (NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val))
    (sel : (p.pattern i).SelectionAt (p.stepDepth last high i) (fun j => (c j).val.placed) hk)
    (s : Stage m (p.pattern i).bins.Bin (p.asPath.depth last high (i.val+1)) (fun j => (c j).val.placed)),
    p.InstalledStage last high (p.namedView last high V E w cap keep) hk i c sel (p.childSlots last high V E w cap keep i c) s →
    ∀ (q : s.Index e) (dir : Directory (s.result e q) (V (i.val+1)) (E (i.val+1)))
      (z : p.StatePins last high V E w (i.val+1) → Bool),
      dir.dense.Reads (p.catalog (i.val+1)) (segmentField (factorEnum D) (p.catalog (i.val+1)) rfl) z →
      ∃ x : Extra (i.val+1), keep (i.val+1) ⟨(s.result e q).dense dir.cables,dir.dense,z,x⟩

/-- No further payload invariant is required for the physical geometric
state and its actual words. -/
theorem retains_unit : p.RetainsNamed (P := P) (bits := bits) (Extra := fun _ => Unit) last high V E w cap
    (fun _ _ => True) hk := fun _ _ _ _ _ _ _ _ _ => ⟨(),trivial⟩

set_option maxHeartbeats 800000 in
/-- Assemble the very node frames selected by the source path into an actual
named adaptive program. Choices can depend on all child bits, and the
stage, guard, saved directory and geometry continue to share one witness. -/
theorem namedRun_of_nodes (nodes : ∀ i : Fin b, p.Node last high V E w k i) (widthCap : Fin b → ℕ)
    (run : ∀ i : Fin b, SourceTemplate.NodeRun.{u,v} (P := Port k P i.val) (bits := width bits k i.val)
      (p.pattern i) (p.stepDepth last high i) hk (p.catalog (i.val+1)) (widthCap i) (nodes i))
    (widths : ∀ i : Fin b, Fintype.card (Cube D → Deck (p.asPath.depth last high i.val+1))*cap i.val ≤ widthCap i)
    (growth : ∀ i : Fin b, (p.pattern i).record*k*cap i.val ≤ cap (i.val+1))
    (retain : p.RetainsNamed last high V E w cap keep hk) :
    Nonempty (p.NamedRun last high V E w cap keep hk nodes) := by
  let inputs := fun (i : Fin b) (c : Fin k → (NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val)) => fun j => (c j).val
  choose seedCounts seedCodes operand keySize operandCost applyNode using run
  have execute (i : Fin b) (c : Fin k → (NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val)) := applyNode i (inputs i c)
    (fun j => (c j).property.placed) (fun j => (c j).property.reads) (fun j => by
      obtain ⟨data,within⟩ := (c j).property.expanded
      exact (widths_of_recordsWithin _ data within).trans (widths i))
  choose select stage names receipt siteIDs cableIDs operandRead room guard output using execute
  let kernel := p.namedKernels last high V E w nodes
  let oldWords (i : Fin b) (c : Fin k → (NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val)) :=
    fun z : Fin k × p.StatePins last high V E w i.val => (c z.1).val.words z.2
  let savedWords (i : Fin b) (c : Fin k → (NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val)) (q : (stage i c).Index e) :=
    (kernel i.val i.isLt).eval (Sum.elim (oldWords i c) (NamedState.guess (w := fun _ => w) e stage room i c q)) ∘ Sum.inl
  have installed (i : Fin b) (c : Fin k → (NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val)) :=
    p.installed_of_receipt last high (p.namedView last high V E w cap keep) hk i c (select i c) (p.childSlots last high V E w cap keep i c) (stage i c) (receipt i c)
  have readback (i : Fin b) (c : Fin k → (NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val)) (q : (stage i c).Index e) :
      (names i c q).dense.Reads (p.catalog (i.val+1)) (segmentField (factorEnum D) (p.catalog (i.val+1)) rfl)
        (savedWords i c q) := by
    let g := NamedState.guess (w := fun _ => w) e stage room i c q
    let pin := pinEquiv (I := Cube D) (B := fun i => (p.pattern i).bins.Bin)
      (depth := p.asPath.depth last high) (e := e) (fun _ => w) i
    have hword : g ∘ pin = NamedReceipt.word (stage i c) (room i c) q := word_at_pin (B := fun i => (p.pattern i).bins.Bin) (lev := p.asPath.depth last high) (w := fun _ => w) i (stage i c) (room i c) q
    have heval := scheduled_eval (nodes i) pin id (oldWords i c) g
    rw [hword] at heval
    have hbits : savedWords i c q = (nodes i).eval (Sum.elim (oldWords i c) (NamedReceipt.word (stage i c) (room i c) q)) ∘ Sum.inl :=
      funext fun j => congrFun heval (.inl j)
    rw [hbits]
    exact output i c q
  have payloadChoice (i : Fin b) (c : Fin k → (NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val)) (q : (stage i c).Index e) := retain i c (select i c) (stage i c)
    (installed i c) q (names i c q) (savedWords i c q) (readback i c q)
  choose extra metadata using payloadChoice
  have closed (i : Fin b) (c : Fin k → (NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val)) (q : (stage i c).Index e) :
      p.NamedGood last high V E w cap keep (i.val+1) (NamedState.save e stage room kernel names extra i c q) := by
    obtain ⟨data,hr⟩ := (stage i c).namedSave_records e q (names i c q) (installed i c).records true (cap i.val)
      (fun j => (c j).property.expanded)
    refine ⟨(installed i c).saved q _ (names i c q).cables,readback i c q,⟨data,?_⟩,metadata i c q⟩
    intro t
    have hi : portFintype (k := k) (P := P) (b := i.val+1) = instFintypeProd (Fin k) (Port k P i.val) :=
      Subsingleton.elim _ _
    change 1 + @localRecords D _ portFintype _ _ _ _ _ _ ≤ _
    rw [hi]
    exact (hr t).trans (growth i)
  let F := NamedState.program e stage room kernel names extra closed
  have guards (i : Fin b) (c : Fin k → (NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val))
      (g : Pin (Cube D) (fun i => (p.pattern i).bins.Bin) (p.asPath.depth last high) e.count (fun _ => w) i.val → Bool) :
      (kernel i.val i.isLt).eval (Sum.elim (oldWords i c) g) (.inr ()) = true ↔
        BankCircuit.Accepted e (stage i c).matched (fields (e := e) (fun _ => w) i g) := by
    let pin := pinEquiv (I := Cube D) (B := fun i => (p.pattern i).bins.Bin)
      (depth := p.asPath.depth last high) (e := e) (fun _ => w) i
    have hflag := congrFun (scheduled_eval (nodes i) pin id (oldWords i c) g) (.inr ())
    change (scheduled (nodes i) pin id).eval (Sum.elim (oldWords i c) g) (.inr ()) = true ↔ _
    rw [hflag]
    exact guard i c (g ∘ pin)
  exact ⟨⟨F,NamedState.fits e stage room kernel names extra closed,
    NamedState.correct e stage room kernel names extra closed guards,select,installed,names,seedCounts,seedCodes,operand,keySize,operandCost,operandRead,(fun i c q => ⟨siteIDs i c q,cableIDs i c q⟩),fun _ _ _ => rfl,fun _ _ _ => HEq.rfl⟩⟩

end PackedHistoryCircuit.Normalized.SourcePath

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedCompleteStageCharges
section


/-! # Complete physical charge masks in a measured stable-order stage -/

namespace OAI
namespace Computability
namespace BorderVNP

open Cover Crossing Epoch Epoch.Round Shortening Packing Shortening.PreparedBins
open Shortening.Framed PackedHistoryCircuit.Normalized Shortening.Adaptive
open scoped Classical BorderVNP.Epoch.Cube

variable {D m k d old : ℕ} [NeZero D] {P : Type} {bits : P → ℕ} {K : Type*} [Field K]
    {e : PaidIdentity K D m} {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ}

omit [NeZero D] [Field K] in
/-- Sorting occupied cable names preserves the charge and both physical endpoint sites. -/
theorem Shortening.PlacedPack.CoversCrossings.dense {I : Type} [Fintype I] {rows : ℕ}
    {p : PlacedPack D P bits K I d} (complete : p.CoversCrossings) (slot : p.pack.layout.Edge ↪ Fin rows) :
    (p.dense slot).CoversCrossings := by
  intro c
  obtain ⟨a,rfl⟩ := (Names.denseSlot p.pack.layout slot).surjective c
  rw [(p.dense_endpoints slot a).1,(p.dense_endpoints slot a).2,(p.dense_marks slot a).1]
  exact complete a

/-- Hooks and inserted cables are charged. Each retained band uses the bin of its own
original sorted cable, whose moved endpoints coincide whenever that bin is absent. -/
theorem PackedHistoryCircuit.Normalized.Stage.coversCrossings_result {I B : Type} [Fintype I] [Fintype B]
    {child : Fin k → PlacedPack D P bits K I old} (s : Stage m B d child)
    (labeled : ∀ c, s.placed.old (s.input.layout.src c) ≠ s.placed.old (s.input.layout.dst c) → (s.label c).isSome)
    (q : s.Index e) : (s.result e q).CoversCrossings := by
  intro c hn
  rcases c with c | (c | c)
  · rfl
  · exact labeled c.val.1 hn
  · rfl

/-- The physical receipt covers each crossing in the installed sorted input. If two old
endpoints coincide, applying their child's single sampled motion keeps them together. -/
theorem PackedHistoryCircuit.Normalized.SourceTemplate.receiptAt_coversCrossings (src : SourceTemplate e h H ν S)
    {he : old = d+2*src.word} {child : Fin k → PlacedPack D P bits K (Cube D) old} {hk : 0 < k}
    {sel : src.SelectionAt he child hk} {dir : CableSlots (raw child)} {s : Stage m src.bins.Bin d child}
    (receipt : src.ReceiptAt he child hk sel dir s) (complete : ∀ i, (child i).CoversCrossings)
    (q : s.Index e) : (s.result e q).CoversCrossings := by
  subst old
  obtain ⟨r⟩ := receipt
  apply s.coversCrossings_result
  intro c
  obtain ⟨z,rfl⟩ := (Names.denseSlot (raw child).layout s.slot).surjective c
  have hs : s.input.layout.src (Names.denseSlot (raw child).layout s.slot z) = (raw child).layout.src z :=
    Names.src_slot _ _ _ z
  have hd : s.input.layout.dst (Names.denseSlot (raw child).layout s.slot z) = (raw child).layout.dst z :=
    Names.dst_slot _ _ _ z
  rw [hs,hd]
  have label : s.label (Names.denseSlot (raw child).layout s.slot z) = s.bin z :=
    congrArg s.bin ((Names.denseSlot (raw child).layout s.slot).symm_apply_apply z)
  rw [label]
  obtain ⟨i,a⟩ := z
  let pick : src.Selection child hk := sel
  have moved : s.placed.old = movedOld (fun i => (child i).pack) pick.sample (childSites child) := by
    rw [r.trace.realizes]
    exact r.trace.moved
  have bin : s.bin = src.bins.publicBin child pick.labels pick.sample := by rw [r.trace.realizes]; rfl
  rw [moved,bin]
  intro ne
  have distinct : (child i).site ((child i).pack.layout.src a) ≠ (child i).site ((child i).pack.layout.dst a) := by
    intro eq
    exact ne (congrArg (fun z => sampleMove (pick.sample i) (levelCast (Nat.add_right_comm d (2*src.word) 1) z)) eq)
  have ha := ((child i).active_iff a).mpr ⟨complete i a distinct,distinct⟩
  change (if ht : (child i).active a then some _ else none).isSome = true
  rw [dite_eq_left ha]
  rfl

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedCompleteInnerHistory
section


/-! # All crossing cables in a named program's attained physical histories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Cover Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Packing Adaptive
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ}

namespace SourcePath

variable [Fintype P] {p : SourcePath b e h H ν} {last high : ℕ}
    {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type*}
    {keep : ∀ j, p.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0 < k}
    {nodes : ∀ i : Fin b, p.Node last high V E w k i}
    (r : p.NamedRun last high V E w cap keep hk nodes)

local notation "A" => NamedState.Admissible (p.NamedGood last high V E w cap keep)

/-- On every selected inner histogram, the original site's complete charge mask survives
the prescribed per-child motions, interval replacement, and all dense directory saves. -/
theorem NamedRun.terminal_coversCrossings (flat : Fin (k^b) → A 0)
    (base : ∀ i, (flat i).val.placed.CoversCrossings) (q : r.program.Hist flat) :
    (r.program.terminal flat q).CoversCrossings := by
  let F := r.program
  let ok := fun z : A 0 => z.val.placed.CoversCrossings
  have cover (j : ℕ) (z : (F.system.layer j).Name) (hz : F.system.fromInputs ok j z) :
      ((F.system.layer j).state z).val.placed.CoversCrossings := by
    induction j with
    | zero => exact hz
    | succ j ih =>
      let i : Fin b := ⟨j,z.2.1.down⟩
      let c := fun a => (F.system.layer j).state (z.1 a)
      change (F.advance i c z.2.2).val.placed.CoversCrossings
      rw [r.stored i c z.2.2]
      exact ((p.pattern i).receiptAt_coversCrossings (r.installed i c).receipt
        (fun a => ih (z.1 a) (hz a)) z.2.2).dense _
  exact cover b _ (F.system.fromInputs_histories ok b le_rfl _ (allLeaves_of_flat ok b flat base) q)

end SourcePath

namespace SiteSchedule

variable [Fintype P] {S : SiteSchedule e} {d : ℕ} {A : ℕ → Type*} {view : S.GeometricView d P bits A}
    {F : S.EnrichedProgram d view} {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
    {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}
    (run : EnrichedExecution F input route)

/-- On a complete physical terminal, the public rounding mask is exactly the test
that its endpoints land in different cells after the selected motion. -/
theorem EnrichedExecution.active_iff_crossing (q : F.Hist run.flat)
    (complete : (F.terminal run.flat q).CoversCrossings) (c : (F.terminal run.flat q).pack.layout.Edge) :
    let p := F.terminal run.flat q
    let s := (run.output.out q).routes
    s.active c ↔ reduceMove (d+1) (s.origin (p.pack.layout.src c)) ≠
      reduceMove (d+1) (s.origin (p.pack.layout.dst c)) := by
  let p := F.terminal run.flat q
  dsimp only
  rw [run.output.charges q c,run.output.origins,run.output.origins]
  refine ⟨And.right,fun hc => ⟨?_,hc⟩⟩
  have hs : p.site (p.pack.layout.src c) ≠ p.site (p.pack.layout.dst c) := by
    intro h
    exact hc (congrArg (fun x => productAddress (d+1)
      (productMotion (d+2) (Equiv.refl _) (fun i => S.clears (run.selected q i))
        (levelCast (S.finish_level d) x))) h)
  exact (p.active_iff c).mpr ⟨complete c hs,hs⟩

end SiteSchedule
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedFinalCellClock
section


/-! # Native signed execution on the actual owner-sorted geometry packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Filter Crossing Shortening CellSparse CellAddresses InheritedBank TeamScales DiagonalTallyCellReports
open RoutingISA RoutingISA.CompactMachine RoutingISA.TypedBatch VPVNP.BurstRAM
open scoped Classical



set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

/-- True sparse private input at a final cell, with the original one-copy
tables and a fixed-width subtotal field for every gadget. -/
noncomputable def cellInput {D s m p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m)
    (portID : P ↪ Fin p) (owner : Fin s → ℕ) (state : N.Site → Site) (c gadgets digits : ℕ)
    (external : List Bool) : CellInput :=
  ⟨directory owner N cell siteID edgeID portID state c (countFields (countBase N cell state c) gadgets digits),
   privateBits N cell state c, external⟩

/-- Additional source-weight equalities and padding tests follow the sorted
site records. Both input pieces share the same private and external bit bank. -/
def withWiring (input : CellInput) (extra : List Record) : CellInput :=
  {input with directory := BottomReports.appendRows input.directory extra}

/-- Format and resource bounds of the actual sorted directory, independent of the
physical representation chosen for the exterior bits. -/
structure ClockFormat (input : CellInput) (M E high order r T H B j R k : ℕ) : Prop where
  static : input.directory.StaticBounds 3076 M
  compact : input.directory.CompactFields input.privateWires (4*(M+E+1)^3)
  records : input.directory.records.length ≤ 4*(M+E+1)^3
  reports : input.directory.reportedCounts.length ≤ 4*(M+E+1)^3
  mass : Packet.storedMass input.directory ≤ 3076*(M+1)^2
  raw : Packet.RawFields input.directory input.privateWires (max (4*(M+E+1)^3) high)
  rawDigits : (max (4*(M+E+1)^3) high).size+1 ≤ (B+10)*(logWidth r order+1)^(j+1)
  format : ∀ rec ∈ input.directory.records, (Packet.record rec).length ≤ H
  tables : ∀ fs ∈ input.directory.boxes, ∀ f ∈ fs, f.TableBound T
  digits : ∀ bs ∈ input.directory.reportedCounts, bs.length ≤ R*(logWidth r order+1)^k
  widths : input.directory.ProfileWidths

/-- The real inherited sites and the appended source-weight tests meet the
private compiler's format and scalar-width bounds. -/
theorem wiring_clock_format {order r M E Z high T H B j R k : ℕ} (hn : 1 ≤ order) (hr : 1 ≤ r)
    (hH : 9 ≤ H) (hM : M ≤ TeamScales.width order (1/5)) (hE : E ≤ TeamScales.width order (1/4))
    (hhigh : high.size+1 ≤ B*(logWidth r order+1)^j) (hz : 3*M+Z ≤ 4*(M+E+1)^3)
    {D s m p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m)
    (portID : P ↪ Fin p) (owner : Fin s → ℕ) (state : N.Site → Site) (c gadgets digits : ℕ) (external : List Bool)
    (howner : ∀ v, owner (siteID v) = cell v) (hin : ∀ v, (state v).incoming = incoming N v)
    (hschema : ∀ v, (state v).Schema) (hpub : load N cell state c false ≤ M) (hexp : load N cell state c true ≤ M)
    (hg : gadgets ≤ M+1) (hd : digits ≤ M+1) (hdigits : digits ≤ R*(logWidth r order+1)^k)
    (hscalar : ∀ v ∈ sites siteID owner c, (state v).ScalarBound Z)
    (hrows : ∀ v ∈ sites siteID owner c, (state v).RowBound H) (htables : ∀ v, (state v).TableBound T)
    (hfactors : ∀ v, (state v).SplitFields (4*(M+E+1)^3) high)
    (extra : List Record) (hlen : extra.length ≤ 2*(M+1))
    (hextra : ∀ rec ∈ extra, BottomReports.Wiring rec)
    (hfields : ∀ rec ∈ extra, Packet.RecordFields rec (4*(M+E+1)^3)) :
    ClockFormat (withWiring (cellInput N cell siteID edgeID portID owner state c gadgets digits external) extra)
      M E high order r T H B j R k := by
  let base := countBase N cell state c
  let rs := countFields base gadgets digits
  let initial := cellInput N cell siteID edgeID portID owner state c gadgets digits external
  let input := withWiring initial extra
  let V := 4*(M+E+1)^3
  let L := logWidth r order+1
  have hL : 1 ≤ L := Nat.succ_pos _
  have hV : V.size+1 ≤ 10*L := compact_digits hr (hM.trans (small_width hn _ (by norm_num)))
    (hE.trans (small_width hn _ (by norm_num)))
  have raw : (max V high).size+1 ≤ (B+10)*L^(j+1) := by
    rcases max_choice V high with hv|hh
    · rw [hv]
      have h1 : L ≤ L^(j+1) := Nat.le_self_pow (Nat.succ_ne_zero _) _
      exact hV.trans (Nat.mul_le_mul (by omega) h1)
    · rw [hh]
      exact hhigh.trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hL (Nat.le_succ _)))
  obtain ⟨static,store,_,reps,_⟩ := compiler_static N cell siteID edgeID portID owner state c base gadgets digits M E
    howner hschema hpub hexp hg hd
  obtain ⟨compact,fields⟩ := compiler_fields N cell siteID edgeID portID owner state c gadgets digits M E Z high
    howner hin hschema hpub hexp hg hd hz hscalar (fun v _ => hfactors v)
  have rows := record_count_le N cell siteID edgeID portID owner state c rs howner
  have rowCount : initial.directory.records.length + extra.length ≤ V := by
    have h₁ := rows.trans (Nat.mul_le_mul_left 2 hpub)
    have h₂ : M+1 ≤ (M+E+1)^3 := (show M+1 ≤ M+E+1 by omega).trans (Nat.le_self_pow (by decide) _)
    change (directory owner N cell siteID edgeID portID state c rs).records.length+extra.length ≤ 4*(M+E+1)^3
    omega
  have rowLength : input.directory.records.length ≤ V := by
    simpa only [input,withWiring,BottomReports.appendRows,List.length_append] using rowCount
  obtain ⟨localFields,rawFields⟩ := BottomReports.append_fields compact fields (le_max_left ..) extra hextra hfields
    (rowCount.trans (le_max_left ..))
  refine ⟨BottomReports.append_static static extra hextra hlen,localFields,rowLength,reps,
    store.trans (Nat.mul_le_mul_right _ (by decide)),rawFields,raw,?_,?_,?_,?_⟩
  · exact BottomReports.append_format hH (directory_rowBound owner N cell siteID edgeID portID state c rs hH hrows) extra hextra
  · exact sortedDirectory_tableBound N cell siteID edgeID portID owner state c rs htables
  · intro bs h
    rw [countField_length base gadgets digits h]
    exact hdigits
  · exact BottomReports.append_profile (directory_profileWidths owner N cell siteID edgeID portID state c rs
      (fun v _ => hschema v)) extra hextra

/-- The stretching exponent and order threshold precede every geometry,
program, external bit vector and local site. The fixed native call on that
actual sorted packet respects both paper limits and realizes its exact signed
cell contraction. -/
theorem eventually_cell_with_wiring (T H B j R k : ℕ) (hH : 9 ≤ H) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ order : ℕ in atTop, ∀ r M E w Z high : ℕ,
      1 ≤ r → (r:ℝ) ≤ 2^((order:ℝ)^ω) → M ≤ TeamScales.width order (1/5) → E ≤ TeamScales.width order (1/4) →
      0 < w → w ≤ order → high.size+1 ≤ B*(logWidth r order+1)^j → 3*M+Z ≤ 4*(M+E+1)^3 →
      ∀ {D s m p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
        (N : Network D P bits) (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m)
        (portID : P ↪ Fin p) (owner : Fin s → ℕ) (state : N.Site → Site) (c gadgets digits : ℕ) (external : List Bool),
      (∀ v, owner (siteID v) = cell v) → (∀ v, (state v).incoming = incoming N v) →
      (∀ v, (state v).Schema) → load N cell state c false ≤ M → load N cell state c true ≤ M →
      gadgets ≤ M+1 → digits ≤ M+1 → digits ≤ R*(logWidth r order+1)^k → external.length ≤ E →
      (∀ v ∈ sites siteID owner c, (state v).ScalarBound Z) →
      (∀ v ∈ sites siteID owner c, (state v).RowBound H) →
      (∀ v, (state v).TableBound T) → (∀ v, (state v).SplitFields (4*(M+E+1)^3) high) →
      ∀ extra : List Record, extra.length ≤ 2*(M+1) →
      (∀ rec ∈ extra, BottomReports.Wiring rec) → (∀ rec ∈ extra, Packet.RecordFields rec (4*(M+E+1)^3)) →
      let input := withWiring (cellInput N cell siteID edgeID portID owner state c gadgets digits external) extra
      let words := CompactFrame.pack w (Packet.input input.directory input.privateWires input.external)
      words.length ≤ TeamScales.width order (1/2) ∧ cellClock w input ≤ order^25 ∧
        ∑ o ∈ choices cellDriver order words, o.2.value = input.weight := by
  obtain ⟨ω,hω,hw⟩ := eventually_private_cell 3076 T (B+10) (j+1) H R k
  refine ⟨ω,hω,?_⟩
  filter_upwards [hw,eventually_ge_atTop 1] with order hclock hn
  intro r M E w Z high hr hrω hM hE hw hwn hhigh hz D s m p P inst bits N cell siteID edgeID portID owner state
    c gadgets digits external howner hin hschema hpub hexp hg hd hdigits hext hscalar hrows htables hfactors extra hlen hextra hfields
  let input := withWiring (cellInput N cell siteID edgeID portID owner state c gadgets digits external) extra
  have format := wiring_clock_format hn hr hH hM hE hhigh hz N cell siteID edgeID portID owner state c gadgets
    digits external howner hin hschema hpub hexp hg hd hdigits hscalar hrows htables hfactors extra hlen hextra hfields
  exact hclock r M E w _ hr hrω hM hE hw hwn input hext format.static format.compact format.records format.reports
    format.mass format.raw format.rawDigits format.format format.tables format.digits format.widths

/-- Native signed evaluation on the sorted cell before optional source-weight checks. -/
theorem eventually_sorted_cell (T H B j R k : ℕ) (hH : 9 ≤ H) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ order : ℕ in atTop, ∀ r M E w Z high : ℕ,
      1 ≤ r → (r:ℝ) ≤ 2^((order:ℝ)^ω) → M ≤ TeamScales.width order (1/5) → E ≤ TeamScales.width order (1/4) →
      0 < w → w ≤ order → high.size+1 ≤ B*(logWidth r order+1)^j → 3*M+Z ≤ 4*(M+E+1)^3 →
      ∀ {D s m p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
        (N : Network D P bits) (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m)
        (portID : P ↪ Fin p) (owner : Fin s → ℕ) (state : N.Site → Site) (c gadgets digits : ℕ) (external : List Bool),
      (∀ v, owner (siteID v) = cell v) → (∀ v, (state v).incoming = incoming N v) →
      (∀ v, (state v).Schema) → load N cell state c false ≤ M → load N cell state c true ≤ M →
      gadgets ≤ M+1 → digits ≤ M+1 → digits ≤ R*(logWidth r order+1)^k → external.length ≤ E →
      (∀ v ∈ sites siteID owner c, (state v).ScalarBound Z) →
      (∀ v ∈ sites siteID owner c, (state v).RowBound H) →
      (∀ v, (state v).TableBound T) → (∀ v, (state v).SplitFields (4*(M+E+1)^3) high) →
      let input := cellInput N cell siteID edgeID portID owner state c gadgets digits external
      let words := CompactFrame.pack w (Packet.input input.directory input.privateWires input.external)
      words.length ≤ TeamScales.width order (1/2) ∧ cellClock w input ≤ order^25 ∧
        ∑ o ∈ choices cellDriver order words, o.2.value = input.weight := by
  obtain ⟨ω,hω,hw⟩ := eventually_cell_with_wiring T H B j R k hH
  refine ⟨ω,hω,?_⟩
  filter_upwards [hw] with order h
  intro r M E w Z high hr hrω hM hE hw hwn hhigh hz D s m p P inst bits N cell siteID edgeID portID owner state
    c gadgets digits external howner hin hschema hpub hexp hg hd hdigits hext hscalar hrows htables hfactors
  have res := h r M E w Z high hr hrω hM hE hw hwn hhigh hz N cell siteID edgeID portID owner state
    c gadgets digits external howner hin hschema hpub hexp hg hd hdigits hext hscalar hrows htables hfactors
    [] (Nat.zero_le _) (by simp) (by simp)
  simpa only [withWiring,BottomReports.appendRows,List.append_nil] using res

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedFinalCellSupplement
section


/-! # The true supplemented private call on the owner-sorted final cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Filter Crossing Shortening CellSparse CellAddresses InheritedBank TeamScales BottomReports
open RoutingISA RoutingISA.CompactMachine RoutingISA.TypedBatch VPVNP.BurstRAM
open scoped Classical


set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

/-- The real supplemental source cursor stays in the cubic compact-field range.
The number and format of the added rows come directly from the original factors. -/
theorem supplement_resources {D M E c gadgets digits : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (state : N.Site → Site) (cell : N.Site → ℕ)
    (hin : ∀ v, (state v).incoming = incoming N v) (hexp : load N cell state c true ≤ M)
    (bundles : List Bundle) (hsum : (bundles.map (fun x => count x.factors)).sum+bundles.length ≤ 2*(M+1))
    (htail : suppliedSize N cell c+gadgets*digits+(bundles.map Bundle.useBits).sum ≤ E)
    (hboxes : ∀ x ∈ bundles, count x.factors ≤ x.header.cap ∧ x.header.copies ≤ 4*(M+E+1)^3 ∧
      x.header.boxBase+x.header.orig+x.header.cap ≤ 4*(M+E+1)^3) :
    let extra := supplements (countBase N cell state c+gadgets*digits) bundles
    extra.length ≤ 2*(M+1) ∧ (∀ rec ∈ extra, Wiring rec) ∧ (∀ rec ∈ extra, Packet.RecordFields rec (4*(M+E+1)^3)) := by
  intro extra
  let start := countBase N cell state c + gadgets*digits
  let V := 4*(M+E+1)^3
  have hbank := (merged_bank_capacity N state cell c hin).trans (Nat.mul_le_mul_left 3 hexp)
  have hp : privateBits N cell state c ≤ 3*M := (Nat.le_add_right _ _).trans hbank
  have hc : M+E+1 ≤ (M+E+1)^3 := Nat.le_self_pow (by decide) _
  have hend : nextCursor start bundles ≤ V := by
    change privateBits N cell state c + suppliedSize N cell c + gadgets*digits + (bundles.map Bundle.useBits).sum ≤
      4*(M+E+1)^3
    omega
  exact ⟨(supplements_length start bundles).trans_le hsum,supplements_wiring start bundles,
    supplements_recordFields start bundles V (by dsimp only [V]; omega) hend hboxes⟩

/-- The actual copied original factors determine the number of supplemental
records, the cursor increments, and the final typed packet. Its fixed native
clock and signed value follow from the genuine bundle bounds. -/
theorem eventually_supplemented_cell (T H B j R k : ℕ) (hH : 9 ≤ H) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ order : ℕ in atTop, ∀ r M E w Z high : ℕ,
      1 ≤ r → (r:ℝ) ≤ 2^((order:ℝ)^ω) → M ≤ TeamScales.width order (1/5) → E ≤ TeamScales.width order (1/4) →
      0 < w → w ≤ order → high.size+1 ≤ B*(logWidth r order+1)^j → 3*M+Z ≤ 4*(M+E+1)^3 →
      ∀ {D s m p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
        (N : Network D P bits) (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m)
        (portID : P ↪ Fin p) (owner : Fin s → ℕ) (state : N.Site → Site) (c gadgets digits : ℕ) (external : List Bool),
      (∀ v, owner (siteID v) = cell v) → (∀ v, (state v).incoming = incoming N v) →
      (∀ v, (state v).Schema) → load N cell state c false ≤ M → load N cell state c true ≤ M →
      gadgets ≤ M+1 → digits ≤ M+1 → digits ≤ R*(logWidth r order+1)^k → external.length ≤ E →
      (∀ v ∈ sites siteID owner c, (state v).ScalarBound Z) →
      (∀ v ∈ sites siteID owner c, (state v).RowBound H) →
      (∀ v, (state v).TableBound T) → (∀ v, (state v).SplitFields (4*(M+E+1)^3) high) →
      ∀ bundles : List Bundle, (bundles.map (fun x => count x.factors)).sum + bundles.length ≤ 2*(M+1) →
      suppliedSize N cell c + gadgets*digits + (bundles.map Bundle.useBits).sum ≤ E →
      (∀ x ∈ bundles, count x.factors ≤ x.header.cap ∧ x.header.copies ≤ 4*(M+E+1)^3 ∧
        x.header.boxBase+x.header.orig+x.header.cap ≤ 4*(M+E+1)^3) →
      let start := countBase N cell state c + gadgets*digits
      let input := withWiring (cellInput N cell siteID edgeID portID owner state c gadgets digits external)
        (supplements start bundles)
      let words := CompactFrame.pack w (Packet.input input.directory input.privateWires input.external)
      words.length ≤ TeamScales.width order (1/2) ∧ cellClock w input ≤ order^25 ∧
        ∑ o ∈ choices cellDriver order words, o.2.value = input.weight := by
  obtain ⟨ω,hω,hw⟩ := eventually_cell_with_wiring T H B j R k hH
  refine ⟨ω,hω,?_⟩
  filter_upwards [hw] with order bound
  intro r M E w Z high hr hrω hM hE hw hwn hhigh hz D s m p P inst bits N cell siteID edgeID portID owner state
    c gadgets digits external howner hin hschema hpub hexp hg hd hdigits hext hscalar hrows htables hfactors
    bundles hsum htail hboxes
  let start := countBase N cell state c + gadgets*digits
  have checks := supplement_resources N state cell hin hexp bundles hsum htail hboxes
  apply bound r M E w Z high hr hrω hM hE hw hwn hhigh hz N cell siteID edgeID portID owner state
    c gadgets digits external howner hin hschema hpub hexp hg hd hdigits hext hscalar hrows htables hfactors
    (supplements start bundles)
  · exact checks.1
  · exact checks.2.1
  · exact checks.2.2

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI
end
end
