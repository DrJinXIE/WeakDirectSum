module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Grouped.G021
public import OAI.Compact.P044
public import OAI.Grouped.G016
public import OAI.Grouped.G009
public import OAI.Grouped.G020
public import OAI.Grouped.G027
public import OAI.Grouped.G037
public import OAI.Grouped.G039
public import OAI.Grouped.G035
public import OAI.Grouped.G014
public import OAI.Grouped.G036
public import OAI.Grouped.G025
public import OAI.Grouped.G030
public import OAI.Grouped.G019
public import OAI.Grouped.G028
public import OAI.Grouped.G034
public import OAI.Grouped.G026
public import OAI.Fused.B0358
public import OAI.Grouped.G033
public import OAI.Grouped.G032
public import OAI.Fused.B0364
public import OAI.Grouped.G023
public import OAI.Grouped.G011
public import OAI.Grouped.G024
public import OAI.Fused.B0342x0

@[expose] public section

-- CLEAN MODULE OAI.Compact.P076
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.TransmissionHeaderPreserved
section


/-! # Preserving the copied common header through the native evaluation stages -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader

open VPVNP.BurstRAM RoutingISA RoutingISA.Transmission

variable {w : ℕ} {dst : ℕ} {bits : List Bool} {m m' : Memory w}

/-- A physical operation preserves the common bits by leaving their addresses untouched. -/
theorem FlatAt.congr (h : FlatAt m dst bits)
    (eq : ∀ i : Fin bits.length, m' (dst+i.val) = m (dst+i.val)) : FlatAt m' dst bits :=
  fun i => (eq i).trans (h i)

/-- Pin preparation writes only the two pin arrays. -/
theorem FlatAt.prepare (h : FlatAt m dst bits) (L : Pins.Layout) (guess : ℕ → Bool) (k : ℕ)
    (index : DiagonalTallyRAM.separated dst bits.length L.ibase k)
    (pin : DiagonalTallyRAM.separated dst bits.length L.hbase L.width) :
    FlatAt (Pins.preparedMemory L guess m k) dst bits := by
  apply h.congr
  intro i
  have bound := i.isLt
  apply Pins.preparedMemory_other
  · intro j hj
    rcases index with left | right <;> omega
  · intro j _ active
    have small : j < L.width := active.2
    rcases pin with left | right <;> omega

/-- Building the actual routing schedule leaves the broadcast copy outside its four
writable arrays. -/
theorem FlatAt.schedule (h : FlatAt m dst bits) (l : TableLayout) (rows : ℕ → TableRow)
    (image : l.Image rows (readings m) (readings m'))
    (apart : ∀ i : Fin bits.length, ∀ a ∈ [TableArray.widths,.ordinals,.offsets,.used],
      ¬ l.contains a (dst+i.val)) : FlatAt m' dst bits := by
  apply h.congr
  intro i
  exact Fin.ext (image.outside _ (apart i _ (by simp)) (apart i _ (by simp))
    (apart i _ (by simp)) (apart i _ (by simp)))

/-- No selected transmission role writes a protected header address at any prefix. -/
theorem FlatAt.transmit (h : FlatAt m dst bits) (rows : ℕ → Range w) (self : Word w)
    (pub : Arg → Word w) (choices : ℕ → ℕ → Bool) (k : ℕ)
    (apart : ∀ j < k, ∀ i : Fin bits.length, (rows j).protectsCell self (dst+i.val)) :
    FlatAt (tableMemory rows self pub m choices k) dst bits :=
  h.congr fun i => tableMemory_protected rows self pub m choices k _ (fun j hj => apart j hj i)

/-- The cell argument preparer writes its scratch and output intervals and two call
fields for each task. All common-header words survive the actual chronology. -/
theorem FlatAt.cells (h : FlatAt m dst bits) (tasks : ℕ → TypedBatch.Task) (k : ℕ)
    (apart : ∀ j < k, ∀ i : Fin bits.length, (tasks j).Outside w (dst+i.val)) :
    FlatAt (TypedBatch.written m tasks k) dst bits :=
  h.congr fun i => TypedBatch.preserve m tasks (Nat.zero_le k) _ (fun j _ hj => apart j hj i)

/-- On the actual sparse table fold followed by the team's concrete cell-call batch,
the native tally decoder reads the same field words that were copied from the exterior. -/
theorem fields_after_ranges_cells {aux : List Bool} {xs : List (List Bool)} {extra : ℕ}
    (hw : 0 < w) (copy : FlatAt m dst (padded (spelling aux xs) extra))
    (rows : ℕ → Range w) (self : Word w) (pub : Arg → Word w) (choices : ℕ → ℕ → Bool)
    (ranges calls : ℕ) (tasks : ℕ → TypedBatch.Task)
    (away : ∀ j < ranges, ∀ i : Fin (padded (spelling aux xs) extra).length,
      (rows j).protectsCell self (dst+i.val))
    (cell : ∀ j < calls, ∀ i : Fin (padded (spelling aux xs) extra).length,
      (tasks j).Outside w (dst+i.val)) :
    DiagonalTallyBits.WordsAt (TypedBatch.written (tableMemory rows self pub m choices ranges) tasks calls)
      (dst+1+aux.length) xs :=
  fieldsAt_padded hw dst aux xs extra ((copy.transmit rows self pub choices ranges away).cells tasks calls cell)

end TeamContraction.JointHeader

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0381x2
section


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeTripleSound
section
/-! # Inverting an arbitrary successful native triple-directory role

The actual private choices determine a scattered assignment with the same
routed exterior. The selector is read back from those scattered words and the
actual checker certifies its coordinate row. No passing global declaration is
required to invert a single role.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.Owned BorderVNP.Cube.Tally
open BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows VPVNP.BurstRAM
open RoutingISA RoutingISA.Owned RoutingISA.OwnedStages
open scoped Classical

variable {w n d blocks b h K s : ℕ} (D : PacketRowData n d blocks b h K s) (A : SideData n d blocks b h)
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {src : Set ℕ} {r t : Bank w} {m mt : Memory w}

/-- Any normal return of the complete strict role, including the declaration
verifier, determines an actual physical private assignment, its memory image
and the verified declaration row for its original packet selector. -/
theorem strict_return_sound (ready : SideReady D A pub src r m) (actual claimed : ℕ) (rows : Sym2 (Fin d) → Fin (n+1) → ℕ)
    (input : CheckImage (layout D A.power A.header) src n actual claimed rows m)
    (space : LocalRow.Space (layout D A.power A.header) w n b h K s (readings pub 0) actual claimed)
    (labelsFit : d^(n+1) ≤ 2^w) (packetFit : packetTrials n d blocks*(h*s) < 2^w)
    (capFit : declarationCap n d blocks b h s < 2^w)
    (directorySep : ∀ a ∈ src, a < A.out ∨ A.out+(2*blocks*(d.choose 2)^n)*(3*2^n) ≤ a)
    (checkSep : ∀ a ∈ src, LocalRow.Protected n h actual (LocalRow.head (layout D A.power A.header) n b h K s) a)
    {es} (run : Runs pub mac (strictRole n b h K s) r m es t mt) :
    ∃ x z, D.KeepsExterior x z ∧ SideReady (D.withWords x z) A pub src r m ∧
      StrictReturn (D.withWords x z) A src actual r m t mt ∧
      ∀ j, subtotals itemRow (crossCount b s D.select) D.axis (Sym2.mk D.pair.val.1 D.pair.val.2) j =
        rows (Sym2.mk D.pair.val.1 D.pair.val.2) j := by
  obtain ⟨_,u,mu,_,_,scatter,checked⟩ := RoutingISA.CellDispatch.seq_split run
  obtain ⟨x,z,ext,_,_,_,side⟩ := strictSide_recover D A pub mac src r m ready scatter
  let E := D.withWords x z
  have prepared : SideReady E A pub src r m := {ready with crosses := crossing_exterior D A x z ext ▸ ready.crosses}
  let L := layout D A.power A.header
  have keep (a : ℕ) (ha : a ∈ src) : mu a=m a := by
    rcases directorySep a ha with lo | hi
    · exact side.source a ha lo
    · exact side.above a ha hi
  have im := input.transfer keep
  have loaded := ready.protect.loaded ready.loaded keep
  have kept (j : Reg) (hj : Control j) (hne : j ≠ 7) : readings u j=readings r j :=
    congrArg Fin.val (side.keep j hj hne)
  have stored (p : {p : Packet n d blocks // p.1.1 D.axis = D.pair}) :
      SelectorRead.Stored (readings mu) (L.bank+packetIndex p.val*bankWidth n b h K s) (D.select p.val) := by
    simpa only [L,layout,OwnedVertex.bankAt,E,PacketRowData.withWords,ready.stride] using stored_after_strictSide prepared side p.val p.property
  have result := ((LocalRow.strictChecked_run pub mac u mu L D.axis D.pair b h K s actual claimed D.select rows
    loaded im.actualAt im.claimedAt im.table space rfl labelsFit packetFit capFit stored
    ((kept 0 (by decide) (by decide)).trans ready.entry.zero) ((kept 1 (by decide) (by decide)).trans ready.entry.one)
    ((kept 4 (by decide) (by decide)).trans ready.entry.axis) ((kept 14 (by decide) (by decide)).trans ready.entry.left)
    ((kept 15 (by decide) (by decide)).trans ready.entry.right)).sound checked)
  refine ⟨x,z,ext,prepared,?_,result.1⟩
  exact ⟨⟨result.2.cursor.trans (kept 22 (by decide) (by decide)),result.2.bound.trans (kept 23 (by decide) (by decide))⟩,
    result.2.vertex.trans side.output,fun a ha => (Fin.ext (result.2.outside a (checkSep a ha))).trans (keep a ha),
    u,mu,side,result.2⟩

/-- At every compact rank the public triple of any normal return names the
actual routed selector and owned vertex, even when private packet values vary. -/
theorem strict_sound (ready : SideReady D A pub src r m) (actual claimed : ℕ) (rows : Sym2 (Fin d) → Fin (n+1) → ℕ)
    (input : CheckImage (layout D A.power A.header) src n actual claimed rows m)
    (space : LocalRow.Space (layout D A.power A.header) w n b h K s (readings pub 0) actual claimed)
    (labelsFit : d^(n+1) ≤ 2^w) (packetFit : packetTrials n d blocks*(h*s) < 2^w)
    (capFit : declarationCap n d blocks b h s < 2^w)
    (directorySep : ∀ a ∈ src, a < A.out ∨ A.out+(2*blocks*(d.choose 2)^n)*(3*2^n) ≤ a)
    (checkSep : ∀ a ∈ src, LocalRow.Protected n h actual (LocalRow.head (layout D A.power A.header) n b h K s) a)
    (subtotal : actual+(n+1) ≤ A.out) (scratch : LocalRow.head (layout D A.power A.header) n b h K s+8+h ≤ A.out)
    {es} (run : Runs pub mac (strictRole n b h K s) r m es t mt) :
    Stored (readings mt) A.out ((CubeVisits.row D.axis D.pair D.high blocks).map (visit D.base D.stride D.select D.demand D.supply)) := by
  obtain ⟨x,z,_,pre,ret,_⟩ := strict_return_sound D A ready actual claimed rows input space labelsFit packetFit capFit
    directorySep checkSep run
  have done := strict_stored (D.withWords x z) A pre ret subtotal scratch
  intro i
  let xs := CubeVisits.row D.axis D.pair D.high blocks
  let j : Fin (xs.map (visit D.base D.stride D.select x z)).length := ⟨i.val,by simpa only [List.length_map] using i.isLt⟩
  have hit := done j
  simp only [List.getElem_map] at hit ⊢
  exact hit

end FiniteEvaluator.CubeTriple

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeTripleStrictInverse
section
/-! # Chronological directory and memory effects of every returning strict role -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.Owned
open BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows BorderVNP.Cube.Padding.Banks
open BorderVNP.Cube.TeamRowSources BorderVNP.Cube.Tally VPVNP.BurstRAM RoutingISA RoutingISA.OwnedStages
open scoped Classical

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout} {A : Data n l.d blocks b h K s}
variable {owner : Fin l.d → ℕ} {power base stop actual claimed : ℕ} {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ}
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {original m mt : Memory w} {r t : Bank w}
variable (P : PhysicalSetup A owner power base stop actual claimed rows pub original)

/-- The actual per-row postcondition needed to invert the complete program's
native loop. Its ordinal, limit, and triple cursor are all true register words. -/
structure StepReturn (A : Data n l.d blocks b h K s) (owner : Fin l.d → ℕ) (power base stop : ℕ)
    (v : Fin l.d × Fin l.d) (r : Bank w) (m : Memory w) (t : Bank w) (mt : Memory w) : Prop where
  next : Past (l := l) A owner base (key v+1) mt
  sourceWords : ∀ a ∈ source l power n, mt a=m a
  above : ∀ a, stop ≤ a → mt a=m a
  vertex : readings t 7=readings r 7+(if v.1=v.2 then 0 else 3*strictVertices n l.d blocks)
  cursor : readings t 22=key v
  bound : readings t 23=l.d*l.d

include P in
/-- Any successful strict role reads the public selector of the input packet
and appends precisely its owned vertices. The field deck and all previous
triple records survive arbitrary successful private choices. -/
theorem strict_step_sound (p : Symbols l.d) (high : Bool) (own : owner (oriented p high).1=l.teamID)
    (same : ∀ a ∈ source l power n, m a=original a)
    (old : Past (l := l) A owner base (key (oriented p high)) m)
    (cursor : readings r 7=base+3*vertexPrefix l (wordOwner owner) n blocks (key (oriented p high)))
    (prep : TeamRowPrepare.ReadyRow l (readings m) (key (oriented p high)) (.ofWords r m))
    {es} (run : Runs pub mac (strictRole n b h K s) r m es t mt) :
    StepReturn A owner power base stop (oriented p high) r m t mt := by
  let q := finProdFinEquiv (oriented p high)
  let out := base+3*vertexPrefix l (wordOwner owner) n blocks q.val
  let D := A.packet p high (l.view q.val) (l.crossing q.val)
  let S := A.side power l.header out
  have before : base ≤ out := Nat.le_add_right ..
  have room := P.strictRoom p high own
  have ready := strict_ready P.seed P.allocation p high r out cursor before room same prep (P.selectorWords p high own) (P.crossingWords p high own)
  have singleEnd := P.allocation.orderSingles
  have singles : A.singleBase ≤ base := (Nat.le_add_right ..).trans singleEnd
  have packets : A.packetBase ≤ A.singleBase := (Nat.le_add_right ..).trans P.allocation.orderPackets
  have subtotal : actual+(n+1) ≤ base := P.checker.beforeClaim.trans
    ((Nat.le_add_right ..).trans (P.checker.beforeBank.trans (packets.trans singles)))
  have scratch := P.afterScratch.trans singles
  have separated (a : ℕ) (ha : a ∈ source l power n) : a < out ∨ out+(2*blocks*(l.d.choose 2)^n)*(3*2^n) ≤ a := by
    exact (P.allocation.outside ha).elim (fun lo => .inl (lo.trans_le (packets.trans (singles.trans before))))
      (fun hi => .inr (room.trans hi))
  obtain ⟨x,z,_,entered,ret,_⟩ := strict_return_sound D S ready actual claimed rows (P.image.transfer same)
    P.checker P.labelsFit P.packetFit P.capFit separated P.checkSafe run
  let E := D.withWords x z
  have atRole : pairAt l.d q=oriented p high := finProdFinEquiv.symm_apply_apply _
  have records := strict_stored E S entered ret (subtotal.trans before) (scratch.trans before)
  have more : Past (l := l) A owner base (q.val+1) mt := by
    apply old.strict q p high atRole (atRole ▸ own)
    · intro a lo hi
      exact ret.directory_word entered a (singleEnd.trans lo) hi (subtotal.trans lo) (scratch.trans lo)
    · intro j
      have hit := records ⟨j.val,by simpa only [List.length_map,E,PacketRowData.withWords,D,Data.packet] using j.isLt⟩
      simp only [List.getElem_map] at hit ⊢
      exact hit
  have diff : (oriented p high).1≠(oriented p high).2 := by cases high <;> first | exact p.property.ne | exact p.property.ne'
  refine ⟨more,ret.source,?_,?_,ret.cursors.1.trans prep.cursor,ret.cursors.2.trans prep.bound⟩
  · intro a top
    have baseLe : base≤a := (before.trans ((Nat.le_add_right ..).trans room)).trans top
    obtain ⟨u,mu,side,check⟩ := ret.stages
    have upper := OwnedVertex.rowImage_above (blocks := blocks) A.axis p high A.packetBase
      (bankWidth n b h K s) (selectorWidth n K h) out (readings (scattered E S m)) (packetTrials n l.d blocks)
    dsimp only at upper
    rw [OwnedVertex.rowImage_cursor,OwnedVertex.selectedPrefix_end] at upper
    have scatter := scattered_after_singletons E S m a entered.stride.ge entered.packetsBeforeSingletons (singleEnd.trans baseLe)
    exact Fin.ext ((check.outside a ⟨.inr (subtotal.trans baseLe),.inr (scratch.trans baseLe)⟩).trans
      ((congrFun side.image a).trans ((upper a (room.trans top)).trans (congrArg Fin.val scatter))))
  · rw [ite_eq_right diff,cursor,ret.vertex]
    change out+(2*blocks*(l.d.choose 2)^n)*(3*2^n)=out+3*strictVertices n l.d blocks
    unfold strictVertices
    ring

end FiniteEvaluator.CubeTriple

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.CellPacketGeometryStoredCost
section


/-! # Public gate and word costs of the frozen row decoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket.Stored

open Inherited CellSparse Word




variable {I : Type*}

private theorem shape_words_length (s : Shape) (f : ℕ → WidthExpr I) :
    (s.code f).words.length = s.tags.length := by
  cases s with
  | zero | equal | box => rfl
  | profile h r =>
    simp [Shape.code,RecordCode.words,Shape.tags,routeTags,portWords,routeWords,portAt,routeAt,
      List.length_flatMap,Function.comp_def]

/-- The original frozen scalar stream emits exactly one public word per legal
relocation tag, including both address words of every compact profile route. -/
theorem fromTags_length_legal (s : Shape) (pin : Fin s.tags.length → I) :
    (fromTags s.tags pin).words.length = s.tags.length := by
  rw [fromTags,decode_tags,shape_words_length]

/-- Even an inactive or malformed slot has a linear decoded word reservation.
The inferred route count is bounded by the number of supplied address tags. -/
theorem fromTags_length_le (ts : List Kind) (pin : Fin ts.length → I) :
    (fromTags ts pin).words.length ≤ 9*(ts.length+1) := by
  rw [fromTags,shape_words_length]
  unfold decodeShape
  split
  · change 5 ≤ _; omega
  · split
    · have hc := List.count_le_length (a := Kind.bitAddress) (l := ts)
      simp [Shape.tags,routeTags,Nat.mul_comm]
      omega
    · split <;> first | change 6 ≤ _; omega | change 9 ≤ _; omega

private theorem field_nodes (ts : List Kind) (pin : Fin ts.length → I) (j : ℕ) :
    (fieldOf ts pin j).nodes = 1 := by
  unfold fieldOf
  split <;> rfl

private theorem shape_nodes (s : Shape) (f : ℕ → WidthExpr I) (nodes : ∀ i, (f i).nodes=1) :
    ∀ e ∈ (s.code f).words, e.nodes=1 := by
  cases s <;>
    simp [Shape.code,RecordCode.words,portWords,routeWords,portAt,routeAt,WidthExpr.nodes,nodes]
  intro e he
  rcases he with ⟨i,rfl⟩ | rfl | ⟨i,hi⟩
  · exact nodes _
  · rfl
  · rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact nodes _

/-- Every original immutable scalar compiles to a single field or constant leaf. -/
theorem fromTags_nodes (ts : List Kind) (pin : Fin ts.length → I) :
    ∀ e ∈ (fromTags ts pin).words, e.nodes=1 :=
  shape_nodes _ _ (field_nodes ts pin)

/-- Placing the final bit and box offsets preserves the serialized row length. -/
theorem placed_words_length (r : RecordCode I) (off box : WidthExpr I) :
    (r.placed off box).words.length = r.words.length := by
  rw [RecordCode.placed_words,←markedCode_words r]
  simp only [List.length_map]

/-- Final placement uses at most one binary addition with a shared offset leaf
for each frozen scalar. This includes private-box identifiers and route ends. -/
theorem placed_fromTags_nodes (ts : List Kind) (pin : Fin ts.length → I) (off box : I) :
    ∀ e ∈ ((fromTags ts pin).placed (.field off) (.field box)).words, e.nodes≤3 := by
  rw [RecordCode.placed_words]
  rintro e he
  obtain ⟨⟨k,v⟩,hm,rfl⟩ := List.mem_map.mp he
  have mem : v ∈ (fromTags ts pin).words := by
    rw [←markedCode_words]
    exact List.mem_map_of_mem hm
  simpa only [fromTags_nodes ts pin v mem] using moved_nodes off box k v

end Packing.BankPacket.Stored

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.FiniteEvaluatorCubeTripleInverse
section


/-! # Public vertex lookup column on every passing native team history

Every complete native return, with any admitted private choices, recovers
exactly the publicly selected packet, vertex and bank address at each
chronological row. Its attached private data can depend on those choices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.TeamRows BorderVNP.Cube.Padding.Banks
open BorderVNP.Cube.TeamRowSources BorderVNP.Cube.Tally VPVNP.BurstRAM RoutingISA
open scoped Classical

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout} {A : Data n l.d blocks b h K s}
variable {owner : Fin l.d → ℕ} {power base stop actual claimed : ℕ} {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ}
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {original m mt : Memory w} {r t : Bank w} {es : List (TeamRAM.Event w)}
variable (P : PhysicalSetup A owner power base stop actual claimed rows pub original)

include P in
private theorem role_return (v : Fin l.d × Fin l.d) (own : owner v.1=l.teamID) (same : ∀ a ∈ source l power n, m a=original a)
    (old : Past (l := l) A owner base (key v) m) (cur : readings r 7=base+3*vertexPrefix l (wordOwner owner) n blocks (key v))
    (prep : TeamRowPrepare.ReadyRow l (readings m) (key v) (.ofWords r m))
    (run : Runs pub mac (if v.1=v.2 then diagonalRole n b h K s else strictRole n b h K s) r m es t mt) :
    StepReturn A owner power base stop v r m t mt := by
  rcases v with ⟨x,y⟩
  change Runs pub mac (if x=y then _ else _) _ _ _ _ _ at run
  rcases lt_trichotomy x y with less | rfl | greater
  · rw [ite_eq_right less.ne] at run
    exact strict_step_sound P ⟨(x,y),less⟩ false own same old cur prep run
  · rw [ite_eq_left rfl] at run
    obtain ⟨_,vert,idx,lim,_,_,src,keep⟩ := P.diagonal_role_sound x same prep run
    let q := finProdFinEquiv (x,x)
    have pair : pairAt l.d q=(x,x) := finProdFinEquiv.symm_apply_apply _
    have baseLe : base ≤ stop := (Nat.le_add_right ..).trans P.capacity
    exact ⟨old.diagonal q (by rw [pair]) (fun a lo _ => keep a lo),src,fun a top => keep a (baseLe.trans top),
      by simpa only [ite_true,Nat.add_zero] using vert,idx,lim⟩
  · rw [ite_eq_right greater.ne'] at run
    exact strict_step_sound P ⟨(y,x),greater⟩ true own same old cur prep run

/-- Public directory and immutable data at the output of an arbitrary successful
native traversal. Each position names a concrete entry of the assigned team list. -/
structure PublicColumn (A : Data n l.d blocks b h K s) (owner : Fin l.d → ℕ) (power base stop : ℕ)
    (original mem : Memory w) : Prop where
  count : readings mem (l.frame+46)=(CubeVisits.teamList A.axis blocks owner l.teamID).length
  pointer : readings mem (l.frame+78)=base
  triples : ∀ i, (visits (l := l) A owner i).tripleAt (readings mem) (base+3*i.val)
  sourceWords : ∀ a ∈ source l power n, a ≠ l.frame+46 → mem a=original a
  above : ∀ a, stop ≤ a → mem a=original a

include P in
/-- Invert the complete native program, carrying an additional RAM invariant
through each physically owned role up to the last count publication. -/
theorem native_return_induction (J : Memory w → Prop) (initial : J original)
    (advance : ∀ (v : Fin l.d × Fin l.d) (u : Bank w) (mu : Memory w) (fs : List (TeamRAM.Event w)) (z : Bank w) (mz : Memory w),
      owner v.1=l.teamID → (∀ a ∈ source l power n, mu a=original a) →
      readings u 7=base+3*vertexPrefix l (wordOwner owner) n blocks (key v) →
      TeamRowPrepare.ReadyRow l (readings mu) (key v) (.ofWords u mu) →
      Runs pub mac (if v.1=v.2 then diagonalRole n b h K s else strictRole n b h K s) u mu fs z mz → J mu → J mz)
    (run : Runs pub mac (ownedGroups n b h K s) r original es t mt) :
    ∃ H : OwnedReturnTrace pub mac l n b h K s r original es t mt,
      DiagonalResidueRAM.TraceOK es (H.rows.flatMap (List.flatMap TeamRAM.Event.choices)) es.length ∧
        PublicColumn (l := l) A owner power base stop original mt ∧ J H.pre ∧
        mt=publishVertexCount H.pre l.frame (vertexPrefix l (wordOwner owner) n blocks (l.d*l.d)) := by
  let I (q : ℕ) (mu : Memory w) :=
    (∀ a ∈ source l power n, mu a=original a) ∧ Past (l := l) A owner base q mu ∧
      (∀ a, stop ≤ a → mu a=original a) ∧ J mu
  have start : I 0 original := ⟨fun _ _ => rfl,past_zero A owner base original,fun _ _ => rfl,initial⟩
  have digits (q : Fin (l.d*l.d)) : wordOwner owner (q.val/l.d)=owner (pairAt l.d q).1 := by
    have lower : q.val/l.d < l.d := (pairAt l.d q).1.isLt
    simp only [wordOwner,dite_eq_left lower]; rfl
  have skip (q : ℕ) (hq : q<l.d*l.d) (miss : wordOwner owner (q/l.d)≠l.teamID)
      (mu : Memory w) (old : I q mu) : I (q+1) mu := by
    let pos : Fin (l.d*l.d) := ⟨q,hq⟩
    exact ⟨old.1,old.2.1.skip pos ((digits pos) ▸ miss),old.2.2⟩
  have step (q : ℕ) (hq : q<l.d*l.d) (own : wordOwner owner (q/l.d)=l.teamID)
      (u : Bank w) (mu : Memory w) (old : I q mu) (cur : readings u 7=base+3*vertexPrefix l (wordOwner owner) n blocks q)
      (prep : TeamRowPrepare.ReadyRow l (readings mu) q (.ofWords u mu)) (fs : List (TeamRAM.Event w)) (z : Bank w) (mz : Memory w)
      (row : Runs pub mac (if q/l.d=q%l.d then diagonalRole n b h K s else strictRole n b h K s) u mu fs z mz) :
      I (q+1) mz ∧ readings z 7=readings u 7+(if q/l.d=q%l.d then 0 else 3*strictVertices n l.d blocks) ∧
        readings z 22=q ∧ readings z 23=l.d*l.d := by
    let pos : Fin (l.d*l.d) := ⟨q,hq⟩
    let v := pairAt l.d pos
    have vk : key v=q := congrArg Fin.val (finProdFinEquiv.apply_symm_apply pos)
    have same : (q/l.d=q%l.d)=(v.1=v.2) := propext (show v.1.val=v.2.val ↔ _ from Fin.val_inj)
    have rr : Runs pub mac (if v.1=v.2 then diagonalRole n b h K s else strictRole n b h K s) u mu fs z mz := by
      by_cases hit : v.1=v.2
      · simpa only [ite_eq_left hit,ite_eq_left (same.mpr hit)] using row
      · simpa only [ite_eq_right hit,ite_eq_right (fun h => hit (same.mp h))] using row
    have ret := role_return P v ((digits pos) ▸ own) old.1 (vk.symm ▸ old.2.1) (vk.symm ▸ cur) (vk.symm ▸ prep) rr
    exact ⟨⟨fun a inSrc => (ret.sourceWords a inSrc).trans (old.1 a inSrc),vk ▸ ret.next,
      fun a top => (ret.above a top).trans (old.2.2.1 a top),
      advance v u mu fs z mz ((digits pos) ▸ own) old.1 (vk.symm ▸ cur) (vk.symm ▸ prep) rr old.2.2.2⟩,by simpa only [same] using ret.vertex,ret.cursor.trans vk,ret.bound⟩
  obtain ⟨H,_,⟨src,past,above,invariant⟩,cur,pubEq,_⟩ := ownedGroups_return_induction n blocks b h K s l (wordOwner owner) I base
    P.fits P.seed.frame start (fun _ _ hi => P.inventory hi.1) skip step run
  have ptr := (P.inventory src).2.1
  obtain ⟨count,here,triples⟩ := published A owner base H.pre t past ptr (frame_before P) cur
  refine ⟨H,H.traceOK,?_,invariant,pubEq⟩
  rw [pubEq]
  refine ⟨count,here,triples,fun a inSrc ne => (publishVertexCount_other _ _ _ _ ne).trans (src a inSrc),?_⟩
  intro a top
  have before := frame_before P
  have room : base ≤ stop := (Nat.le_add_right ..).trans P.capacity
  exact (publishVertexCount_other _ _ _ _ (by omega)).trans (above a top)

include P in
/-- Every native traversal recovers its field-46 and field-78 readback,
selector and vertex column, and exact chronological private word. -/
theorem native_return (run : Runs pub mac (ownedGroups n b h K s) r original es t mt) :
    ∃ H : OwnedReturnTrace pub mac l n b h K s r original es t mt,
      DiagonalResidueRAM.TraceOK es (H.rows.flatMap (List.flatMap TeamRAM.Event.choices)) es.length ∧
        PublicColumn (l := l) A owner power base stop original mt := by
  obtain ⟨H,ok,col,_,_⟩ := native_return_induction P (fun _ => True) trivial (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) run
  exact ⟨H,ok,col⟩

end FiniteEvaluator.CubeTriple

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0390x0
section


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryHistoryTemplate
section
/-! # Fixed geometry slots for the complete frozen history and final binding rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse CellSparse.Packet Packing.Inherited Packing.BankPacket Packing.Word
open FrozenTape LiveWords

variable {a C cap d t : ℕ} {R B U V E Orig : Type}

/-- One anchor for every physical site ID, one spare anchor for all inactive
source slots, then the complete frozen history and the final incidence bindings. -/
abbrev Slot (a : ℕ) (R U : Type) := Fin a ⊕ Option (R ⊕ U)

/-- Public scalar field roles at a physical row piece: final bit and box
offsets followed by the immutable numerically encoded record columns. -/
abbrev Field (cap : ℕ) := Bool ⊕ Fin cap

/-- The global chronological order of public rows, with a separate anchor
slot for every physical private/public box table. -/
def roster (a : ℕ) (S : Schema R B) (L : Schema U V) : List (Slot a R U) :=
  (List.finRange a).map Sum.inl ++ [.inr none] ++ S.rows.map (fun r => .inr (some (.inl r))) ++
    L.rows.map (fun r => .inr (some (.inr r)))

/-- Global ordinal of the real site anchor. -/
def anchorSlot (S : Schema R B) (L : Schema U V) (j : Fin a) : Fin (roster a S L).length :=
  ⟨j.val,by simp [roster]; omega⟩

/-- Real records are grouped ahead of the inactive anchor, which is distinct
from every old or newly introduced network site. -/
def holeSlot (a : ℕ) (S : Schema R B) (L : Schema U V) : Fin (roster a S L).length :=
  ⟨a,by simp [roster]⟩

theorem anchorSlot_get (S : Schema R B) (L : Schema U V) (j : Fin a) :
    (roster a S L).get (anchorSlot S L j) = Sum.inl j := by
  simp [anchorSlot,roster,List.get_eq_getElem,List.append_assoc,List.getElem_append_left]

theorem holeSlot_get (a : ℕ) (S : Schema R B) (L : Schema U V) :
    (roster a S L).get (holeSlot a S L) = Sum.inr none := by
  simp [holeSlot,roster,List.get_eq_getElem,List.append_assoc,List.getElem_append_right]

/-- Active-owner interpretation of the native enable and sparse public owner words. -/
def name (a : ℕ) (x : Pins R B d → Bool) (r : R) : Option (Fin a) :=
  if h : x (.inl (r,.inl ())) ∧ owner x r < a then some ⟨owner x r,h.2⟩ else none

/-- A real index is selected exactly when both native source columns select it. -/
theorem name_eq (x : Pins R B d → Bool) (r : R) (j : Fin a) :
    name a x r = some j ↔ x (.inl (r,.inl ())) = true ∧ owner x r=j.val := by
  unfold name
  split <;> rename_i h
  · simp [h.1,Fin.ext_iff]
  · simp only [reduceCtorEq,false_iff]
    rintro ⟨yes,key⟩
    exact h ⟨yes,key ▸ j.isLt⟩

/-- Destination site of every real history piece; the spare slot carries padding. -/
def siteOf (x : Pins R B d → Bool) (y : Pins U V t → Bool) : Slot a R U → Option (Fin a)
  | .inl i => some i
  | .inr none => none
  | .inr (some (.inl r)) => name a x r
  | .inr (some (.inr u)) => name a y u

/-- Actual final site anchor of a complete public source piece. -/
def anchor (S : Schema R B) (L : Schema U V) (x : Pins R B d → Bool) (y : Pins U V t → Bool)
    (i : Fin (roster a S L).length) : Fin (roster a S L).length :=
  (siteOf x y ((roster a S L).get i)).elim (holeSlot a S L) (anchorSlot S L)

/-- Final cell of a public piece, with the one extra skipped cell for holes. -/
def cellOf (S : Schema R B) (L : Schema U V) (x : Pins R B d → Bool) (y : Pins U V t → Bool)
    (cells : Fin a → Fin C) (i : Fin (roster a S L).length) : Fin (C+1) :=
  (siteOf x y ((roster a S L).get i)).elim (Fin.last C) (fun j => (cells j).castSucc)

/-- The actual global cell key agrees with that of its regrouping anchor for
both live and inactive rows. -/
theorem anchored (S : Schema R B) (L : Schema U V) (x : Pins R B d → Bool) (y : Pins U V t → Bool)
    (cells : Fin a → Fin C) (i : Fin (roster a S L).length) :
    cellOf S L x y cells (anchor S L x y i) = cellOf S L x y cells i := by
  unfold anchor cellOf
  cases h : siteOf x y ((roster a S L).get i) with
  | none => simp only [Option.elim_none,holeSlot_get,siteOf]
  | some j => simp only [Option.elim_some,anchorSlot_get,siteOf]

/-- Positional scalar operands of an immutable physical row, inside the
fixed common scalar alphabet of the private initializer. -/
def pin (ts : List Kind) (room : ts.length≤cap) (i : Fin ts.length) : Field cap := .inr (i.castLE room)

/-- Frozen historical records receive both final prefixes. Absolute final wire
bindings read the same finite tagged ABI with their original absolute operands. -/
def format (S : Schema R B) (L : Schema U V) (sh : ∀ r, (S.tags r).length≤cap)
    (lh : ∀ r, (L.tags r).length≤cap) : Slot a R U → List (RecordCode (Field cap))
  | .inl _ | .inr none => []
  | .inr (some (.inl r)) => [(Stored.fromTags (S.tags r) (pin _ (sh r))).placed
      (.field (.inl false)) (.field (.inl true))]
  | .inr (some (.inr u)) => [Stored.fromTags (L.tags u) (pin _ (lh u))]

/-- Actual static template for the joined public geometry stage. Each original
opaque table is placed once, at its site anchor, independently of all row copies. -/
def template (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
    (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
    (privateWires : Fin (C+1) → E) (reports : Fin (C+1) → List (List E)) :
    Template E (Field cap) Orig (roster a S L).length (C+1) where
  boxes i := ((roster a S L).get i).elim boxes (fun _ => [])
  format i := format S L sh lh ((roster a S L).get i)
  privateWires := privateWires
  reports := reports

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryHistoryFields
section
/-! # Numerical source operands for the cumulative history and final bindings -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse CellSparse.Packet Packing.Inherited Packing.BankPacket Packing.Word
open FrozenTape LiveWords


variable {a C cap d t : ℕ} {R B U V E Orig I J : Type}

private theorem code_congr (s : Stored.Shape) (f : ℕ → WidthExpr I) (g : ℕ → WidthExpr J) (x : I → ℕ) (y : J → ℕ)
    (eqn : ∀ n, (f n).eval x = (g n).eval y) :
    (s.code f).read x = (s.code g).read y := by
  cases s <;> simp [Stored.Shape.code,RecordCode.read,OAI.Computability.BorderVNP.Packing.BankPacket.Stored.portAt,OAI.Computability.BorderVNP.Packing.BankPacket.Stored.routeAt,PortCode.read,RouteCode.read,eqn,
    List.map_ofFn,Function.comp_def]

def readScalar (S : Schema R B) (x : Pins R B d → Bool) (r : R) (j : ℕ) :=
  if h : j<(S.tags r).length then S.scalar x r ⟨j,h⟩ else 0

/-- The stored scalar field, or the shared final anchor offset. Final absolute
binding rows ignore the offset inputs. Inactive anchor operands can be zero. -/
def scalarArgs (S : Schema R B) (L : Schema U V) (x : Pins R B d → Bool) (y : Pins U V t → Bool)
    (off box : Fin a → ℕ) (row : Slot a R U) : Field cap → ℕ
  | .inl b => (siteOf x y row).elim 0 (if b then box else off)
  | .inr j => match row with
    | .inr (some (.inl r)) => readScalar S x r j.val
    | .inr (some (.inr u)) => readScalar L y u j.val
    | _ => 0

private theorem decoded (S : Schema R B) (x : Pins R B d → Bool) (r : R) (sh : (S.tags r).length≤cap)
    (v : Field cap → ℕ) (vals : ∀ i : Fin (S.tags r).length, v (pin _ sh i) = S.scalar x r i) :
    (Stored.fromTags (S.tags r) (pin _ sh)).read v = S.typed x r := by
  apply code_congr
  intro j
  by_cases h : j<(S.tags r).length <;> simp [Stored.fieldOf,h,WidthExpr.eval,vals]

/-- Direct numeric interpretation of every static slot in the true history
template. It is defined for inactive slots as well as live ones. -/
def rowRecords (S : Schema R B) (L : Schema U V) (x : Pins R B d → Bool) (y : Pins U V t → Bool)
    (off box : Fin a → ℕ) : Slot a R U → List Record
  | .inl _ | .inr none => []
  | .inr (some (.inl r)) => [((S.typed x r).shift ((name a x r).elim 0 off)).rebaseBox ((name a x r).elim 0 box)]
  | .inr (some (.inr u)) => [L.typed y u]

/-- Every native piece's geometry format has exactly its actual stored values.
All the old arithmetic intermediate operands were eliminated by freezing the row. -/
theorem format_read (S : Schema R B) (L : Schema U V) (sh : ∀ r, (S.tags r).length≤cap)
    (lh : ∀ u, (L.tags u).length≤cap) (x : Pins R B d → Bool) (y : Pins U V t → Bool)
    (off box : Fin a → ℕ) (r : Slot a R U) :
    (format S L sh lh r).map (RecordCode.read (scalarArgs S L x y off box r)) = rowRecords S L x y off box r := by
  rcases r with j | _ | r | u
  · rfl
  · rfl
  · have hr : (Stored.fromTags (S.tags r) (pin _ (sh r))).read
        (scalarArgs S L x y off box (.inr (some (.inl r)))) = S.typed x r :=
      decoded S x r _ _ (fun i => by simp [scalarArgs,pin,readScalar,i.isLt])
    simp only [format,List.map_cons,List.map_nil,RecordCode.placed_read,hr,rowRecords,WidthExpr.eval,scalarArgs,siteOf,
      Bool.false_eq_true,ite_false,ite_true]
  · have hu : (Stored.fromTags (L.tags u) (pin _ (lh u))).read
        (scalarArgs S L x y off box (.inr (some (.inr u)))) = L.typed y u :=
      decoded L y u _ _ (fun i => by simp [scalarArgs,pin,readScalar,i.isLt])
    simp only [format,List.map_cons,List.map_nil,hu,rowRecords]

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryHistoryGateCost
section
/-! # Charging the complete chronological source and the final bindings

Anchor boxes, frozen rows, final binding rows, and reports are charged at their
actual static counts. Private factor bytes do not enter the gate volume.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse Packet Packing.Inherited FrozenTape Packing.BankPacket Packing.Word LiveWords SiteWords

variable {a C cap : ℕ} {R B U V E Orig : Type}

theorem roster_sum (S : Schema R B) (L : Schema U V) (f : Slot a R U → ℕ) :
    (∑ i : Fin (roster a S L).length, f ((roster a S L).get i)) =
      (∑ j : Fin a, f (.inl j)) + f (.inr none) +
      (S.rows.map fun r => f (.inr (some (.inl r)))).sum +
      (L.rows.map fun u => f (.inr (some (.inr u)))).sum := by
  rw [←List.sum_ofFn]
  change (List.ofFn (fun i : Fin (roster a S L).length => f (roster a S L)[i.val])).sum = _
  rw [List.ofFn_getElem_eq_map]
  simp [roster,List.map_map,Function.comp_def,←List.ofFn_eq_map,List.sum_ofFn,Nat.add_assoc]

private theorem format_nodes (S : Schema R B) (L : Schema U V) (sh : ∀ r, (S.tags r).length≤cap)
    (lh : ∀ u, (L.tags u).length≤cap) (v : Slot a R U) :
    ∀ e ∈ tape (format S L sh lh v), e.nodes ≤ 3 := by
  rcases v with j | _ | r | u
  · simp [format,tape,WidthExpr.nodes]
  · simp [format,tape,WidthExpr.nodes]
  · intro e he
    simp only [format,tape,List.mem_cons,List.flatMap_singleton] at he
    rcases he with rfl | he
    · exact (by decide : 1 ≤ 3)
    · exact Stored.placed_fromTags_nodes _ _ _ _ _ he
  · intro e he
    simp only [format,tape,List.mem_cons,List.flatMap_singleton] at he
    rcases he with rfl | he
    · exact (by decide : 1 ≤ 3)
    · exact (Stored.fromTags_nodes _ _ _ he).le.trans (by decide)

/-- Number of immutable tag words of all declared row pieces, in chronological
order. Inactive rows are included because they still occupy source columns. -/
def tagWords (S : Schema R B) := (S.rows.map fun r => (S.tags r).length).sum

private theorem sum_bound {A : Type} (rows : List A) (f g : A → ℕ) (bound : ∀ r, f r ≤ 9*(g r+1)) :
    (rows.map f).sum ≤ 9*((rows.map g).sum+rows.length) := by
  induction rows with
  | nil => simp
  | cons r rows ih => simp only [List.map_cons,List.sum_cons,List.length_cons]; have := bound r; omega

variable (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ u, (L.tags u).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E))

local notation3 "T" => template S L boxes sh lh priv rep

/-- Number of body scalar columns in the complete history/final roster. A
malformed reserved slot uses at most nine words per input tag plus one tag. -/
theorem recordSlots_bound :
    (T).recordSlots.length ≤ 9*(tagWords S + S.rows.length + tagWords L + L.rows.length) := by
  let cost := fun v : Slot a R U => (tape (format S L sh lh v)).length-1
  have costS (r : R) : cost (.inr (some (.inl r))) ≤ 9*((S.tags r).length+1) := by
    simpa [cost,format,tape,Stored.placed_words_length] using Stored.fromTags_length_le (S.tags r) (pin _ (sh r))
  have costL (u : U) : cost (.inr (some (.inr u))) ≤ 9*((L.tags u).length+1) := by
    simpa [cost,format,tape] using Stored.fromTags_length_le (L.tags u) (pin _ (lh u))
  have hist := sum_bound S.rows (fun r => cost (.inr (some (.inl r)))) _ costS
  have final := sum_bound L.rows (fun u => cost (.inr (some (.inr u)))) _ costL
  have zero (j : Fin a) : cost (.inl j)=0 := rfl
  rw [Template.recordSlots_sum]
  change (∑ i, cost ((roster a S L).get i)) ≤ _
  rw [roster_sum S L cost]
  simp only [zero,Finset.sum_const_zero,show cost (.inr none)=0 from rfl,Nat.zero_add]
  unfold tagWords
  omega

/-- Public source volume in physical input units: original site anchors, both
chronological row tapes, cell report words, and the one-copy box directories. -/
def sourceVolume [Fintype E] :=
  1+a+C+S.rows.length+tagWords S+L.rows.length+tagWords L+Fintype.card E+
    (∑ i, (boxes i).length)+(∑ i, (boxWords (boxes i)).length)+
      ∑ c, (1+((rep c).map fun row => 1+row.length).sum)

theorem box_sum (m : List (Source.Box Orig) → ℕ) (zero : m []=0) :
    (∑ i, m ((T).boxes i)) = ∑ j, m (boxes j) := by
  let f : Slot a R U → ℕ := fun v => m (v.elim boxes (fun _ => []))
  change (∑ i, f ((roster a S L).get i)) = _
  rw [roster_sum S L f]
  simp [f,zero]

/-- The actual sparse public volume of the template is linear in the source
records, independently of multiplicity values and original opaque factor tables. -/
theorem publicVolume_le_source [Fintype E] :
    (T).publicVolume ≤ 64 * sourceVolume S L boxes rep := by
  let base := fun _ : Fin (roster a S L).length => Fin.last C
  have nodes (z : (T).RowPin) : (tape ((T).format z.1))[z.2].nodes ≤ 3 :=
    format_nodes S L sh lh ((roster a S L).get z.1) _ (List.getElem_mem _)
  have bound := (T).publicVolume_le base 3 nodes
  have boxn := box_sum S L boxes sh lh priv rep List.length rfl
  have boxw := box_sum S L boxes sh lh priv rep (fun xs => (boxWords xs).length) rfl
  rw [boxn,boxw] at bound
  have r := recordSlots_bound S L boxes sh lh priv rep
  have slots : (roster a S L).length = a+1+S.rows.length+L.rows.length := by simp [roster]; omega
  have report (c : Fin (C+1)) : (T).reportWordCount c = 1+((rep c).map fun row => 1+row.length).sum := rfl
  simp only [report] at bound
  unfold sourceVolume
  omega

private theorem public_box_cap (xs : List (Source.Box Orig)) (cap : ℕ)
    (h : ∀ fs, Sum.inl fs ∈ xs → (fieldList factor fs).length ≤ cap) :
    (boxWords xs).length ≤ cap*(xs.filterMap Sum.getLeft?).length := by
  induction xs with
  | nil => simp [boxWords]
  | cons x xs ih =>
    have rest := ih (fun fs hm => h fs (List.mem_cons_of_mem _ hm))
    cases x with
    | inr a =>
      rw [show (Sum.inr a :: xs).filterMap Sum.getLeft? = xs.filterMap Sum.getLeft? from rfl]
      simpa only [boxWords,List.map_cons,List.flatMap_cons,Source.boxPart,Source.Part.publicBuffer,
        List.nil_append] using rest
    | inl fs =>
      have width := h fs List.mem_cons_self
      simpa only [boxWords,List.map_cons,List.flatMap_cons,Source.boxPart,Source.Part.publicBuffer,
        List.length_append,List.filterMap_cons,Sum.getLeft?,List.length_cons,Nat.mul_succ,Nat.add_comm _ cap] using
        Nat.add_le_add width rest

/-- When public one-copy boxes have at most the indicated serialization width,
their volume is bounded by that width times the count of public boxes. Original
opaque sites are absent from this count regardless of their delivered body size. -/
theorem publicBoxes_le (boxes : Fin a → List (Source.Box Orig)) (width : ℕ)
    (h : ∀ j fs, Sum.inl fs ∈ boxes j → (fieldList factor fs).length ≤ width) :
    (∑ j, (boxWords (boxes j)).length) ≤ width*(∑ j, ((boxes j).filterMap Sum.getLeft?).length) := by
  simpa only [Finset.mul_sum] using
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => public_box_cap (boxes j) width (h j))

variable {σ : Type} [Fintype σ] [Fintype E] {k w q : ℕ}

/-- Gate count of the actual ordered assembler with its canonical least padded
sort widths, charged against the physical chronological history volume. -/
theorem frame_size_le_source (up : VPVNP.VerifierNetwork.Frame σ (Base (roster a S L).length k w E (Field cap)))
    (anchors : VPVNP.VerifierNetwork.Frame σ (Fin (roster a S L).length × Fin q))
    (base : Fin (roster a S L).length → Fin (C+1)) (pointer : Orig → (T).Fields)
    (pad : (roster a S L).length < 2^q) (dest H W : ℕ)
    (wk : k≤W) (ww : w≤W) (wq : q≤W) (wp : (T).publicDepth≤W) (wd : (T).chunkDepth≤W)
    (wb : (T).recordDepth≤W) (wh : Nat.clog 2 ((roster a S L).length+(C+1)) ≤ W) :
    ((T).orderedFrame up anchors base pointer pad dest H).size ≤
      up.size+anchors.size+16000000*sourceVolume S L boxes rep*(W+1)^3 := by
  have h := (T).orderedFrame_cubic up anchors base pointer pad dest H W wk ww wq wp wd wb wh
  have cost := Nat.mul_le_mul_right ((W+1)^3) (Nat.mul_le_mul_left 250000 (publicVolume_le_source S L boxes sh lh priv rep))
  rw [← Nat.mul_assoc] at cost
  exact h.trans (Nat.add_le_add_left cost _)

/-- The physical compiled gate table has the same chronological charge, with
the factor of four of the Boolean frame serializer included. -/
theorem table_size_le_source {u : ℕ}
    (up : VPVNP.VerifierNetwork.Frame σ (Base (roster a S L).length k w E (Field cap)))
    (anchors : VPVNP.VerifierNetwork.Frame σ (Fin (roster a S L).length × Fin q))
    (base : Fin (roster a S L).length → Fin (C+1)) (pointer : Orig → (T).Fields)
    (pad : (roster a S L).length < 2^q) (dest H : ℕ) (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) (W : ℕ)
    (wk : k≤W) (ww : w≤W) (wq : q≤W) (wp : (T).publicDepth≤W) (wd : (T).chunkDepth≤W)
    (wb : (T).recordDepth≤W) (wh : Nat.clog 2 ((roster a S L).length+(C+1)) ≤ W) :
    ((T).orderedGeometry up anchors base pointer (T).sort_rooms.2.2 pad (T).chunkDepth (T).sort_rooms.1
      dest H pins).size ≤ 4*(up.size+anchors.size)+64000000*sourceVolume S L boxes rep*(W+1)^3 := by
  have h := (T).orderedGeometry_cubic up anchors base pointer pad dest H pins W wk ww wq wp wd wb wh
  have cost := Nat.mul_le_mul_right ((W+1)^3)
    (Nat.mul_le_mul_left 1000000 (publicVolume_le_source S L boxes sh lh priv rep))
  rw [← Nat.mul_assoc] at cost
  exact h.trans (Nat.add_le_add_left cost _)

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryHistoryAnchors
section
/-! # Site-major order of every genuine historical and final row in the native template -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse Packet Packing.Inherited Packing.BankPacket Packing.Word FrozenTape LiveWords SiteWords

variable {a C cap d t : ℕ} {R B U V E Orig : Type}

theorem filter_flat {X A : Type*} (xs : List X) (test : X → Bool) (f : X → List A) :
    (xs.filter test).flatMap f = xs.flatMap (fun z => if test z then f z else []) := by
  induction xs with
  | nil => rfl
  | cons z xs ih => cases h : test z <;> simp [h,ih]

private theorem filter_single {X A : Type*} (xs : List X) (test : X → Bool) (f : X → A) :
    xs.flatMap (fun z => if test z then [f z] else []) = (xs.filter test).map f := by
  induction xs with
  | nil => rfl
  | cons z xs ih => cases h : test z <;> simp [h,ih]

private theorem addr_eq (S : Schema R B) (L : Schema U V) (z : Option (Fin a)) (j : Fin a) :
    z.elim (holeSlot a S L) (anchorSlot S L) = anchorSlot S L j ↔ z=some j := by
  cases z with
  | none =>
    simp only [Option.elim_none,reduceCtorEq,iff_false,Fin.ext_iff,holeSlot,anchorSlot]
    omega
  | some i =>
    simp [anchorSlot,Fin.ext_iff]

variable (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
variable (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)

/-- The branch directory fed by the actual public numeric source columns,
then stably regrouped at the physical site anchors by the native geometry. -/
def directory : SiteWords.Directory (Fin (roster a S L).length) Orig (C+1) :=
  let T := template S L boxes sh lh priv rep
  let words := fun i => scalarArgs S L x y off box ((roster a S L).get i)
  (T.directory (cellOf S L x y cells) args words).regroup (anchor S L x y)

local notation3 "G₀" => directory S L boxes sh lh priv rep args x y cells off box

/-- A real site's true historical rows precede all of its final absolute
cable/port bindings, regardless of their physical input rectangle positions. -/
theorem rows_at_anchor (j : Fin a) :
    (G₀).rows (anchorSlot S L j) =
      (S.selected x j.val).map (fun r => ((S.typed x r).shift (off j)).rebaseBox (box j)) ++
        (L.selected y j.val).map (L.typed y) := by
  let feed := fun z : Slot a R U => if siteOf x y z=some j then rowRecords S L x y off box z else []
  have slot (i : Fin (roster a S L).length) :
      (if decide (anchor S L x y i=anchorSlot S L j) then
        (format S L sh lh ((roster a S L).get i)).map
          (RecordCode.read (scalarArgs S L x y off box ((roster a S L).get i))) else []) =
        feed ((roster a S L).get i) := by
    simp [anchor,addr_eq,format_read,feed]
  change ((List.finRange _).filter _).flatMap _ = _
  rw [filter_flat]
  change (List.finRange _).flatMap (fun i => if decide (anchor S L x y i=anchorSlot S L j) then _ else []) = _
  refine (List.flatMap_congr (l := List.finRange (roster a S L).length) (fun i _ => slot i)).trans ?_
  have eqn := congrArg (List.flatMap feed) (List.map_get_finRange (roster a S L))
  simp only [List.flatMap_map] at eqn
  rw [eqn]
  have aRows : ((List.finRange a).map Sum.inl).flatMap feed = [] :=
    List.flatMap_eq_nil_iff.mpr (fun z hz => by obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz; simp [feed,rowRecords])
  have hole : feed (.inr none) = [] := by simp [feed,rowRecords]
  have hist (r : R) : feed (.inr (some (.inl r))) =
      if x (.inl (r,.inl ())) && decide (owner x r=j.val) then
        [((S.typed x r).shift (off j)).rebaseBox (box j)] else [] := by
    by_cases h : name a x r=some j
    · obtain ⟨live,atJ⟩ := (name_eq x r j).mp h
      simp [feed,siteOf,h,rowRecords,live,atJ]
    · have skip := (name_eq x r j).not.mp h
      simp [feed,siteOf,h,skip]
  have bind (u : U) : feed (.inr (some (.inr u))) =
      if y (.inl (u,.inl ())) && decide (owner y u=j.val) then [L.typed y u] else [] := by
    simp [feed,siteOf,rowRecords,name_eq]
  simp only [roster,List.flatMap_append,aRows,List.nil_append,List.flatMap_singleton,hole,List.flatMap_map,
     hist,bind,filter_single,Schema.selected]

/-- All true records at a live physical site coincide with the installed
network state and its genuine emitted final incidence bindings. -/
theorem rows_at_image {A : Type} (siteID : A ↪ Fin a) (states : A → Site) (binding : A → List Record)
    (historical : S.Image x (siteID.trans Fin.valEmbedding) states)
    (final : ∀ v, L.atSite y (siteID v).val = (binding v).map marked) (v : A) :
    (G₀).rows (anchorSlot S L (siteID v)) =
      (states v).placedRows (off (siteID v)) (box (siteID v)) ++ binding v := by
  rw [rows_at_anchor]
  have first := S.placed_atSite x (siteID.trans Fin.valEmbedding) states historical v (off (siteID v)) (box (siteID v))
  exact congrArg₂ List.append first (L.typed_section y (siteID v).val _ (final v))

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0390x1
section


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryHistoryCells
section
/-! # Removing inactive and non-anchor slots from a real cell's grouped source rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse Packet Packing.Inherited Packing.BankPacket Packing.Word FrozenTape LiveWords SiteWords


variable {a C cap d t : ℕ} {R B U V E Orig : Type}

private theorem truncate {A : Type*} {n : ℕ} (room : a≤n) (f : Fin n → List A) (g : Fin a → List A)
    (small : ∀ i : Fin a, f (i.castLE room)=g i) (large : ∀ i : Fin n, (a ≤ i.val) → f i=[]) :
    (List.finRange n).flatMap f = (List.finRange a).flatMap g := by
  obtain ⟨tail,rfl⟩ := Nat.exists_eq_add_of_le room
  rw [List.flatMap_def,List.flatMap_def,← List.ofFn_eq_map,← List.ofFn_eq_map,List.ofFn_add,List.flatten_append]
  have head : (fun i : Fin a => f (i.castLE room)) = g := funext small
  have rest : (fun i : Fin tail => f (Fin.natAdd a i)) = fun _ => [] := by
    funext i
    apply large
    simp
  rw [head,rest]
  simp

variable (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
variable (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)
local notation3 "G₀" => directory S L boxes sh lh priv rep args x y cells off box

private theorem anchor_owner (j : Fin a) : (G₀).owner (anchorSlot S L j) = (cells j).castSucc := by
  change (siteOf x y ((roster a S L).get (anchorSlot S L j))).elim _ _ = _
  rw [anchorSlot_get]
  rfl

private theorem hole_owner : (G₀).owner (holeSlot a S L) = Fin.last C := by
  change (siteOf x y ((roster a S L).get (holeSlot a S L))).elim _ _ = _
  rw [holeSlot_get]
  rfl

private theorem rows_beyond (i : Fin (roster a S L).length) (hi : a < i.val) : (G₀).rows i=[] := by
  change ((List.finRange _).filter _).flatMap _ = _
  have empty : ((List.finRange (roster a S L).length).filter fun z => decide (anchor S L x y z=i))=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro z _ eqn
    have h := congrArg Fin.val (of_decide_eq_true eqn)
    unfold anchor at h
    cases key : siteOf x y ((roster a S L).get z) with
    | none => simp only [key,Option.elim_none,holeSlot] at h; omega
    | some j => simp only [key,Option.elim_some,anchorSlot] at h; omega
  rw [empty,List.flatMap_nil]

/-- At a real cell only anchor rows contribute, in exactly the original
physical site-ID order. All dynamically assigned chronological piece slots
have been emptied by regrouping. -/
theorem cell_rows (c : Fin C) :
    (G₀).cellRecords c.castSucc =
      (owned c cells (List.finRange a)).flatMap (fun j => (G₀).rows (anchorSlot S L j)) := by
  let G := G₀
  change ((List.finRange (roster a S L).length).filter (fun i => decide (G.owner i=c.castSucc))).flatMap G.rows =
    ((List.finRange a).filter (fun i => decide (cells i=c))).flatMap _
  rw [filter_flat,filter_flat]
  have room : a ≤ (roster a S L).length := by simp [roster]
  apply truncate room
  · intro j
    change (if decide (G.owner (anchorSlot S L j)=c.castSucc) then _ else []) = _
    rw [anchor_owner]
    simp only [Fin.castSucc_inj,decide_eq_true_eq]
    rfl
  · intro i hi
    by_cases hole : i.val=a
    · have eqn : i=holeSlot a S L := Fin.ext hole
      rw [eqn,hole_owner]
      have ne : Fin.last C ≠ c.castSucc := by intro h; have h' := congrArg Fin.val h; simp at h'; omega
      simp [ne]
    · have past : a < i.val := by omega
      rw [rows_beyond S L boxes sh lh priv rep args x y cells off box i past]
      simp

/-- Real cells retain exactly the anchor box tables. Opaque original keys and
known paid factors therefore use the same ordinal prefix as the final network. -/
theorem cell_boxes (c : Fin C) :
    (G₀).cellBoxes c.castSucc = (owned c cells (List.finRange a)).flatMap boxes := by
  let G := G₀
  change ((List.finRange (roster a S L).length).filter (fun i => decide (G.owner i=c.castSucc))).flatMap G.boxes = _
  rw [filter_flat]
  let feed (z : Slot a R U) : List (Source.Box Orig) :=
    if (siteOf x y z).elim (Fin.last C) (fun j => (cells j).castSucc) = c.castSucc
    then z.elim boxes (fun _ => []) else []
  change (List.finRange (roster a S L).length).flatMap (fun i => if decide _ then _ else []) = _
  have same (i : Fin (roster a S L).length) :
      (if decide (G.owner i=c.castSucc) then G.boxes i else []) = feed ((roster a S L).get i) := by
    change (if decide _ then _ else []) = if _ then _ else []
    simp only [decide_eq_true_eq]
    rfl
  refine (List.flatMap_congr (fun i _ => same i)).trans ?_
  have he := congrArg (List.flatMap feed) (List.map_get_finRange (roster a S L))
  simp only [List.flatMap_map] at he
  rw [he]
  have skip (z : Option (R ⊕ U)) : feed (.inr z) = [] := by simp [feed]
  have take (j : Fin a) : feed (.inl j) = if cells j=c then boxes j else [] := by simp [feed,siteOf]
  simp [roster,List.flatMap_map,skip,take,owned,filter_flat]

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryHistoryLiteralFits
section
/-! # Width of the true history counts and hardwired public scalar literals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open CellSparse CellSparse.Packet Packing.Inherited FrozenTape LiveWords SiteWords




variable {a C cap w d t : ℕ} {R B U V E Orig : Type}

private def scalarBound {A : Type} (w : ℕ) : Atom A C → Prop
  | .literal n => n<2^w
  | _ => True

private theorem group_bound {A K X : Type} (xs : List X) (own : X → K) (f : X → List (Atom A C))
    (ok : ∀ i ∈ xs, ∀ z ∈ f i, scalarBound w z) :
    ∀ z ∈ group xs own f, scalarBound w z.2 := by
  intro z hz
  obtain ⟨i,hi,hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
  exact ok i hi v hv

/-- Only the known-box natural words and the report-list arities enter the fixed
scalar literals. Dynamic site, count, and record pins require no literal width premise. -/
theorem LiveWords.Template.literal_fits {s : ℕ} {I : Type} (T : Template E I Orig s C)
    (boxes : ∀ i n, n ∈ boxWords (T.boxes i) → n<2^w)
    (rep : ∀ c, (T.reports c).length<2^w) (vector : ∀ c r, r∈T.reports c → r.length<2^w) :
    ∀ i : Fin T.atoms.length, ∀ n, T.atoms[i.val].2=.literal n → n<2^w := by
  have ok : ∀ z ∈ T.atoms, scalarBound w z.2 := by
    simp only [Template.atoms,List.forall_mem_append]
    refine ⟨⟨⟨⟨group_bound _ _ _ ?_,group_bound _ _ _ ?_⟩,group_bound _ _ _ ?_⟩,group_bound _ _ _ ?_⟩,
      group_bound _ _ _ ?_⟩
    · simp [scalarBound]
    · intro i _ v hv
      obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hv
      exact boxes i n hn
    · simp [scalarBound]
    · intro i _ v hv
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
      trivial
    · intro c _ z hz
      rcases List.mem_cons.mp hz with rfl | rest
      · exact rep c
      · obtain ⟨r,hr,hz⟩ := List.mem_flatMap.mp rest
        rcases List.mem_cons.mp hz with rfl | h
        · exact vector c r hr
        · obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
          trivial
  intro i n hn
  have hb := ok _ (List.getElem_mem i.isLt)
  rwa [hn] at hb

/-- Literal widths of public box words follow from the factor fields and the
one-copy factor count. The proof has no premise on the opaque delivered data. -/
theorem known_words_fit (xs : List (Source.Box Orig)) {bound : ℕ}
    (small : bound<2^w) (three : 3<2^w)
    (known : ∀ fs, Sum.inl fs∈xs → fs.length ≤ bound ∧ ∀ f∈fs, FactorFields f bound) :
    ∀ n ∈ boxWords xs, n<2^w := by
  intro n hn
  obtain ⟨part,hm,member⟩ := List.mem_flatMap.mp hn
  obtain ⟨b,hb,part_eq⟩ := List.mem_map.mp hm
  subst part
  cases b with
  | inr i => cases member
  | inl fs =>
    obtain ⟨hlen,hfields⟩ := known fs hb
    exact (small_list factor fs hlen (fun f hf => factor_fields f (hfields f hf)) n member).trans_lt
      (max_lt three small)

namespace History

variable (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
variable (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)

local notation3 "T₀" => template S L boxes sh lh priv rep
local notation3 "G₀" => directory S L boxes sh lh priv rep args x y cells off box

private theorem total_le {n C : ℕ} (own : Fin n → Fin C) (weights : Fin n → ℕ) (c : Fin C) :
    total own weights c ≤ ∑ i, weights i :=
  Finset.sum_le_sum (fun i _ => by split <;> simp)

/-- Every real and skipped cell fits both list-count words once the global
physical box count and the total frozen and final row-slot count fit. -/
theorem cell_counts_fit (boxRoom : (∑ i, (boxes i).length) < 2^w)
    (rowRoom : S.rows.length+L.rows.length < 2^w) (c : Fin (C+1)) :
    ((G₀).cellBoxes c).length<2^w ∧ ((G₀).cellRecords c).length<2^w := by
  let owner := cellOf S L x y cells
  let vals := fun i : Fin (roster a S L).length => scalarArgs (cap := cap) S L x y off box ((roster a S L).get i)
  let D := (T₀).directory owner args vals
  change (D.cellBoxes c).length < _ ∧ ((D.regroup (anchor S L x y)).cellRecords c).length < _
  rw [D.regroup_counts _ rfl (anchored S L x y cells) c]
  constructor
  · change ((owned c owner (List.finRange _)).flatMap (T₀).boxes).length < _
    rw [←merged_length]
    apply (total_le owner _ c).trans_lt
    rwa [box_sum S L boxes sh lh priv rep List.length rfl]
  · change ((owned c owner (List.finRange _)).flatMap D.rows).length < _
    rw [←merged_length]
    apply (total_le owner _ c).trans_lt
    have len (i) : (D.rows i).length = (format (a := a) S L sh lh ((roster a S L).get i)).length := List.length_map ..
    simp only [len]
    rw [roster_sum S L (fun v => (format S L sh lh v).length)]
    simpa [format,List.map_const'] using rowRoom

/-- Literal-fit specialization at the actual chronological site roster; padded row
slots emit no box literals of their own. -/
theorem literal_fits (known : ∀ i n, n ∈ boxWords (boxes i) → n<2^w)
    (reports : ∀ c, (rep c).length<2^w) (vectors : ∀ c r, r∈rep c → r.length<2^w) :
    ∀ i : Fin (T₀).atoms.length, ∀ n, (T₀).atoms[i.val].2=.literal n → n<2^w := by
  apply (T₀).literal_fits _ reports vectors
  intro i n hn
  change n ∈ boxWords (((roster a S L).get i).elim boxes (fun _ => [])) at hn
  cases e : (roster a S L).get i with
  | inl v => rw [e] at hn; exact known v n hn
  | inr v => rw [e] at hn; simp [boxWords] at hn

end History
end CellPacketGeometry

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryStoredFits
section
/-! # Arithmetic width of the positional frozen-row decoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket.Stored

open Inherited CellSparse Word



variable {I : Type*} {w : ℕ}

private theorem nodes_pos (e : WidthExpr I) : 0<e.nodes := by cases e <;> simp [WidthExpr.nodes]

private theorem leaf_fits (e : WidthExpr I) (x : I → ℕ) (leaf : e.nodes=1) :
    e.Fits w x ↔ e.eval x < 2^w := by
  cases e with
  | const | field => rfl
  | binary op l r =>
    have := nodes_pos l
    simp only [WidthExpr.nodes] at leaf
    omega

private theorem shape_bounded (s : Shape) (f : ℕ → WidthExpr I) (x : I → ℕ)
    (operands : ∀ i, (f i).eval x < 2^w) (three : 3<2^w)
    (arities : ∀ h r, s=.profile h r → h<2^w ∧ r<2^w) :
    ∀ e ∈ (s.code f).words, e.eval x < 2^w := by
  have h₀ : 0 < 2^w := by omega
  have h₁ : 1 < 2^w := by omega
  have h₂ : 2 < 2^w := by omega
  cases s with
  | zero | equal | box =>
    simp [Shape.code,RecordCode.words,portAt,portWords,WidthExpr.eval,operands,h₁,h₂]
  | profile h r =>
    obtain ⟨hh,hr⟩ := arities h r rfl
    simp [Shape.code,RecordCode.words,portAt,portWords,routeAt,routeWords,WidthExpr.eval,three,operands,hh]
    intro e he
    rcases he with ⟨j,rfl⟩ | rfl | ⟨j,hj⟩
    · exact operands _
    · exact hr
    · rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact operands _

private theorem decoded_arities (ts : List Kind) (h r : ℕ) (eqn : decodeShape ts = .profile h r) :
    h ≤ ts.length ∧ r ≤ ts.length := by
  unfold decodeShape at eqn
  split at eqn
  · cases eqn
  · split at eqn
    · cases eqn
      have := List.count_le_length (a := Kind.bitAddress) (l := ts)
      omega
    · split at eqn <;> cases eqn

/-- Decoding any tag stream reads bounded input fields and bounded constructor
constants. The fallback for malformed tags has the same width bound. -/
theorem fromTags_bounded (ts : List Kind) (pin : Fin ts.length → I) (x : I → ℕ)
    (inputs : ∀ j, x (pin j) < 2^w) (three : 3<2^w) (len : ts.length < 2^w) :
    ∀ e ∈ (fromTags ts pin).words, e.eval x < 2^w := by
  apply shape_bounded
  · intro i
    unfold fieldOf
    split
    · exact inputs _
    · exact Nat.two_pow_pos _
  · exact three
  · intro h r eqn
    obtain ⟨hh,hr⟩ := decoded_arities ts h r eqn
    exact ⟨hh.trans_lt len,hr.trans_lt len⟩

/-- An unplaced row consists of leaves, so its bounded evaluated words fit at
every intermediate arithmetic node. -/
theorem fromTags_word_fits (ts : List Kind) (pin : Fin ts.length → I) (x : I → ℕ)
    (inputs : ∀ j, x (pin j) < 2^w) (three : 3<2^w) (len : ts.length < 2^w) :
    ∀ e ∈ (fromTags ts pin).words, e.Fits w x := fun e he =>
  (leaf_fits e x (fromTags_nodes ts pin e he)).mpr (fromTags_bounded ts pin x inputs three len e he)

/-- Each relocated word is a leaf or one addition of two nonnegative leaves.
A bound on its actual serialized value therefore bounds all of its intermediates. -/
theorem placed_word_fits (ts : List Kind) (pin : Fin ts.length → I) (off box : I) (x : I → ℕ)
    (e : WidthExpr I) (he : e ∈ ((fromTags ts pin).placed (.field off) (.field box)).words)
    (output : e.eval x < 2^w) : e.Fits w x := by
  rw [RecordCode.placed_words] at he
  obtain ⟨⟨k,v⟩,hm,rfl⟩ := List.mem_map.mp he
  have hv : v ∈ (fromTags ts pin).words := by rw [←markedCode_words]; exact List.mem_map_of_mem hm
  have leaf := leaf_fits (w := w) v x (fromTags_nodes ts pin v hv)
  cases k <;> simp only [movedWordExpr,WidthExpr.eval,WidthExpr.Fits,Op.apply,leaf] at output ⊢ <;> omega

/-- Zero offsets leave every evaluated scalar at its unplaced value. Inactive
slots thus need only the original raw word and immutable schema widths. -/
theorem placed_zero_fits (ts : List Kind) (pin : Fin ts.length → I) (off box : I) (x : I → ℕ)
    (hz : x off=0) (hb : x box=0) (inputs : ∀ j, x (pin j)<2^w) (three : 3<2^w) (len : ts.length<2^w) :
    ∀ e ∈ ((fromTags ts pin).placed (.field off) (.field box)).words, e.Fits w x := by
  intro e he
  apply placed_word_fits _ _ _ _ _ e he
  rw [RecordCode.placed_words] at he
  obtain ⟨⟨k,v⟩,hm,rfl⟩ := List.mem_map.mp he
  have hv : v ∈ (fromTags ts pin).words := by rw [←markedCode_words]; exact List.mem_map_of_mem hm
  cases k <;> simpa only [movedWordExpr,WidthExpr.eval,Op.apply,hz,hb,Nat.zero_add] using
    fromTags_bounded ts pin x inputs three len v hv

end Packing.BankPacket.Stored

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalCubeRawTapes
section
/-! # Actual selector-dependent routed payloads and flat private cell work bits

The flat private vector of each cell starts with its internal cables and
then carries all inherited work slabs. These slabs include every underlying
bottom choice and every value tested by the stored sparse directory. Reading
them at their numbered site intervals is inverse to constructing the raw
private vector, before any field value or sign has been discarded.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldSiteDirectory

open Crossing Packing.CellAddresses BorderVNP.Cube BorderVNP.Cube.Physical Physical.NativeAssignments
open scoped BigOperators Classical

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

variable {D m teams : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] {T : N.Tables F} (S : FieldSiteDirectory N T) (L : FieldPacketPlan N F)
  (siteID : N.Site ↪ Fin m)
  (owners : (Packet L.dimension L.alphabet L.blocks → Selector L.dimension L.alternatives L.copies) →
    Fin L.alphabet → Fin teams)

/-- The true size of each inherited work slab. -/
abbrev workWidth (v : N.Site) := (S.site v).work

/-- Every bit of the actual flat private region of each cell. -/
abbrev FlatWork := ∀ c : L.Cell, Fin (externalBase N L.cell c S.workWidth) → Bool

/-- Read the unique inherited work word at its real local site interval. -/
noncomputable def workOfFlat (raw : S.FlatWork L) : S.Work := fun v =>
  siteWords N L.cell (L.cell v) siteID S.workWidth
    (privateStaging N L.cell S.workWidth (L.cell v) (raw (L.cell v))) ⟨v,rfl⟩

/-- In each cell the private suffix of the real tape recovers all its
sites' private work vectors at their physical slab offsets. -/
theorem workOfFlat_cell (raw : S.FlatWork L) (c : L.Cell) (v : {v : N.Site // L.cell v = c}) :
    S.workOfFlat L siteID raw v.val =
    siteWords N L.cell c siteID S.workWidth (privateStaging N L.cell S.workWidth c (raw c)) v := by
  rcases v with ⟨v,hv⟩
  subst c
  rfl

/-- One assignment of the actual shared and co-located payload lanes and
one independent physical work vector per cell. -/
abbrev RoutedRaw :=
  Routed (b := L.bitWidth) (s := L.supply) owners × S.FlatWork L

/-- The entire raw field evaluator choice space is the product of the
original site work vectors and all independently assigned post-cube bits. -/
noncomputable def routedRawEquiv : S.RoutedRaw L owners ≃ (S.Work × L.Path) := by
  let expected (work : S.Work) (_ : Routed (b := L.bitWidth) (s := L.supply) owners) :
      Expected N L.cell S.workWidth := fun _ _ v => work v.val
  let extract (_ : Routed (b := L.bitWidth) (s := L.supply) owners) (raw : S.FlatWork L) :=
    S.workOfFlat L siteID raw
  let checked : S.RoutedRaw L owners ≃ CheckedCells N L.cell siteID S.workWidth owners expected extract :=
    { toFun := fun ⟨q,raw⟩ => ⟨q,raw,fun c => funext (fun v => (S.workOfFlat_cell L siteID raw c v).symm)⟩
      invFun := fun ⟨q,raw⟩ => ⟨q,raw.val⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  apply checked.trans
  apply NativeAssignments.checkedPathEquiv N L.cell S.edgeID siteID S.workWidth owners expected extract
  intro q work raw
  funext v
  exact congrFun (raw.property (L.cell v)) ⟨v,rfl⟩

private theorem sum_prod_explicit {A B K : Type*} [AddCommMonoid K]
    (a : Fintype A) (b : Fintype B) (c : Fintype (A × B)) (f : A × B → K) :
    (∑ i ∈ @Finset.univ A a, ∑ j ∈ @Finset.univ B b, f (i,j)) =
      ∑ v ∈ @Finset.univ (A × B) c, f v := by
  let := a
  let := b
  refine (Fintype.sum_prod_type f).symm.trans ?_
  exact congrArg (fun inst : Fintype (A × B) => ∑ v ∈ @Finset.univ _ inst, f v)
    (Subsingleton.elim _ c)

/-- The sum over actual flat local private vectors and selector-dependent
payloads equals the field tensor on all independently supplied port values. -/
theorem value_eq_raw_sum (x : Ports bits) :
    N.value T x = ∑ raw : S.RoutedRaw L owners,
      let a := S.routedRawEquiv L siteID owners raw
      S.pathValue L x a.2 a.1 := by
  rw [L.value_eq_sum T x]
  calc
    (∑ a : L.Path, L.weight T x a) =
        ∑ a : L.Path, ∑ work : S.Work, S.pathValue L x a work :=
      Finset.sum_congr rfl (fun a _ => S.weight_eq_sum L x a)
    _ = ∑ work : S.Work, ∑ a : L.Path, S.pathValue L x a work := Finset.sum_comm
    _ = ∑ p : S.Work × L.Path, S.pathValue L x p.2 p.1 := sum_prod_explicit _ _ _ (fun p : S.Work × L.Path => S.pathValue L x p.2 p.1)
    _ = _ := ((S.routedRawEquiv L siteID owners).sum_comp (fun p => S.pathValue L x p.2 p.1)).symm

end FiniteDiagonal.FieldSiteDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalCubeRawGrid
section
/-! # The field diagonal sum on the physical evaluator's complete raw choices

The owner schedule for a profile depends on the minimum cut of its selected
packets, the actual incoming data, and their public product labels. Each
term retains its own routed payloads and all bits of each cell's flat private
vector, before filtering any checks or combining any signs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] {T : N.Tables F}

/-- The public numbered site rows and the incoming deliveries used by the
actual greedy assignment of groups to teams. -/
structure FieldRawLayout (L : FieldPacketPlan N F) (S : FieldSiteDirectory N T) where
  /-- Number of site slots in the public frame. -/
  sites : ℕ
  /-- Real public ordering of the inherited work regions. -/
  siteID : N.Site ↪ Fin sites
  /-- The operands delivered to cells after the incoming index checks. -/
  Operand : Type
  finiteOperand : Fintype Operand
  /-- The cell receiving each operand. -/
  recv : Operand → L.Cell
  /-- Number of incoming bits for each delivered operand. -/
  dataWidth : Operand → ℕ

attribute [instance] FieldRawLayout.finiteOperand

namespace FieldRawLayout

variable {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T} (V : FieldRawLayout L S)

/-- Team owner computed by the real first-minimum-cut and greedy group schedule. -/
def owners (R : ℕ) (select : Packet L.dimension L.alphabet L.blocks → Selector L.dimension L.alternatives L.copies) :
    Fin L.alphabet → Fin (R+1) :=
  greedyOwner R L.bitWidth L.supply L.label V.recv V.dataWidth select

/-- Raw routed payload choices and the complete private wire and work bits. -/
abbrev Raw (R : ℕ) := S.RoutedRaw L (V.owners R)

/-- Each full raw choice array reconstructs its work bits and physical cube assignment. -/
noncomputable def read (R : ℕ) : V.Raw R ≃ (S.Work × L.Path) :=
  S.routedRawEquiv L V.siteID (V.owners R)

end FieldRawLayout
end FiniteDiagonal

namespace FinitePrewire

open Crossing Packing ParseBatch.Prewire TeamContraction FieldTeam FiniteDiagonal
open scoped BigOperators Classical

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {D R r t d link inner n b K h : ℕ} {Edge : Type} [Fintype Edge]
  {F : Type*} [Field F] [Fintype F]
  (G : Wiring R r t d link inner n Edge)
  (teams : PackPorts Unit b K h ≃ Fin (R+1))
  (H : ProfileSum (ValuedPack F D (packWidth (fun _ : Fin r × Fin (publicWidth G) => 1) b K h)))
  (plans : ∀ i : H.Index, FieldPacketPlan (H.term i).1 F)
  (dirs : ∀ i : H.Index, FieldSiteDirectory (H.term i).1 (H.term i).2)
  (frames : ∀ i : H.Index, FieldRawLayout (plans i) (dirs i))

/-- Each complete raw term has one exterior assignment, one adaptive history
and the data choices of that history's real cell and cube layout. -/
abbrev GridRawTerm (R r link : ℕ) {P : Type} [Fintype P] {bits : P → ℕ}
    (H : ProfileSum (ValuedPack F D bits)) (plans : ∀ i : H.Index, FieldPacketPlan (H.term i).1 F)
    (dirs : ∀ i : H.Index, FieldSiteDirectory (H.term i).1 (H.term i).2)
    (frames : ∀ i : H.Index, FieldRawLayout (plans i) (dirs i)) :=
  (Exterior R r link → Bool) × (i : H.Index) × (frames i).Raw R

/-- Product of every scalar/sign observation and every selected cube vertex on these literal bits. -/
noncomputable def rawValue (pin : Fin d → Bool) (raw : GridRawTerm R r link H plans dirs frames) : F :=
  let i := raw.2.1
  let a := (frames i).read R raw.2.2
  (dirs i).pathValue (plans i) (historyPorts G teams pin raw.1) a.2 a.1

omit [Fintype Edge] [Fintype F] in
/-- Summing all raw private bits contracts the real sparse tables at the
independently opened host ends, then sums the ordinary cube expansion. -/
theorem sum_rawValue (pin : Fin d → Bool) :
    (∑ raw : GridRawTerm R r link H plans dirs frames, rawValue G teams H plans dirs frames pin raw) =
      ∑ a : GridAssignedTerm R r link H, gridAssignedWeight G teams H pin a := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine Finset.sum_congr (Finset.ext fun _ => by simp) fun ext _ => ?_
  rw [Fintype.sum_sigma,Fintype.sum_sigma]
  refine Finset.sum_congr (Finset.ext fun _ => by simp) fun i _ => ?_
  exact ((dirs i).value_eq_raw_sum (plans i) (frames i).siteID ((frames i).owners R)
    (historyPorts G teams pin ext)).symm

/-- The substituted tensor is the field sum on the actual layout's raw
assignments, including the complete, possibly nondeterministic private tapes. -/
theorem field_contraction_eq_raw_values
    (B : ValuedPack F D (fun _ : Fin r × Fin (publicWidth G) => 1)) (pin : Fin d → Bool)
    (computes : ∀ ext team, B.tensor (fun p _ => publicBits G team pin ext p) = fieldValue G F pin ext team)
    (expand : ∀ ports, (unshortened B b K h).tensor ports = ∑ i, (H.term i).tensor ports) :
    fieldContraction G F pin = ∑ raw : GridRawTerm R r link H plans dirs frames,
      rawValue G teams H plans dirs frames pin raw :=
  (field_contraction_eq_grid_assignments G teams H B pin computes expand).trans
    (sum_rawValue G teams H plans dirs frames pin).symm

end FinitePrewire

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalCubeMeanOwner
section
/-! # Ownership of the finite-field terms on the true public mean-label placement -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldPacketPlan

open Crossing _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical Diagonal
open scoped Classical

variable {D m d sites : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {F : Type*} [Field F]
  {Cell A : Type} [Fintype Cell] [DecidableEq Cell] [Fintype A]
  (N : Network D P bits) (cell : N.Site → Cell)
  (recv : A → Cell) (width : A → ℕ) (ord : N.CrossingEdge cell ≃ Fin m)
  (cs : List Cell) (distinct : cs.Nodup) (cover : cs.toFinset = Finset.univ)
  (cube : FixedCube F) (hd : 0 < d) {W : ℝ} {M : ℕ}
  (budget : PackedLabelBudget N cell recv width W M (d^(cube.pred+1)))
  {T : N.Tables F} (directory : FieldSiteDirectory N T) (siteID : N.Site ↪ Fin sites)

local notation "blocks" => blocksFor W (cube.h*cube.b) (d^(cube.pred+1))
local notation "label" => meanPackedLabel N cell recv width cs cube.pred d hd
local notation "plan" => meanPlan N cell recv width ord cs distinct cover cube hd budget

/-- The site's real tape enumeration and the native incoming data rows form
the public field frame of the very same mean-labelled cube placement. -/
noncomputable def meanFrame : FieldRawLayout plan directory where
  sites := sites
  siteID := siteID
  Operand := A
  finiteOperand := inferInstance
  recv := recv
  dataWidth := width

/-- The actual selected cube's owner in a field term equals the deterministic
group allocator computed from the selector and its own compact data rows. -/
theorem meanFrame_owners (R : ℕ) (select : Packet cube.pred d blocks → Selector cube.pred cube.copies cube.h) :
    (meanFrame N cell recv width ord cs distinct cover cube hd budget directory siteID).owners R select =
      greedyOwner R cube.b cube.width label recv width select := rfl

/-- The words in the native owner bank name the teams used by the public
finite-field path sum, even when the physical cell numbers are permuted. -/
theorem meanFrame_owner_stored {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
    (cells : Cell ≃ Fin l.cells) (hg : 0 < l.groups)
    (initial : PackedLabelBudget N cell recv width W M (l.groups^(cube.pred+1)))
    (schedule : GroupWeights.ScheduleResult l teams orig mem)
    (select : Packet cube.pred l.groups (blocksFor W (cube.h*cube.b) (l.groups^(cube.pred+1))) →
      Selector cube.pred cube.copies cube.h)
    {decl : LengthDeclaration cube.pred l.groups} (pass : passesLengths cube.b cube.width select decl)
    (physical : GroupWeights.PhysicalImage l orig (blocksFor W (cube.h*cube.b) (l.groups^(cube.pred+1)))
      cube.b cube.copies cube.h decl (meanPackedLabel N cell recv width cs cube.pred l.groups hg ∘ cells.symm)
      (cells ∘ recv) width) (g : Fin l.groups) :
    mem (teams.owners+g.val) = ((meanFrame N cell recv width ord cs distinct cover cube hg initial directory siteID).owners teams.r select g).val := by
  have stored := greedyOwner_stored schedule select pass _ _ _ physical g
  rwa [CellEntries.PacketPlacement.greedyOwner_reindex cells] at stored

end FiniteDiagonal.FieldPacketPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeBanks
section
/-! # Routed finite-field paths in the native packet banks

A chronological team tape, a common strict-row word, and an owned table
lookup all use the same distributed assignment. The selector and incident
wires of the lookup are read from the path reconstructed by the finite-field
diagonal bijection. A single vertex is indexed by its packet and cube corner.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.Tally Padding.Banks
open RoutingISA VPVNP.BurstRAM VPVNP.MotifBase DiagonalTallyPacketEmit
open scoped Classical

variable {D R w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R)

local notation "Packets" => Packet L.dimension L.alphabet L.blocks
local notation "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "path" => Prod.snd (V.read R raw)

/-- The true physical scatter data obtained by reading the routed raw choices. -/
noncomputable def bankData (packetBase singleBase : ℕ) :
    Padding.Banks.Data L.dimension L.alphabet L.blocks L.bitWidth L.copies L.alternatives L.supply :=
  Assignment.bankData raw.1.2 packetBase singleBase

/-- The table lookup for this actual packet and cube corner, using the very
selector, antipodal end words and edge words in the reconstructed field path. -/
noncomputable def visit (packetBase : ℕ) (p : Packets) (v : Vertex (L.dimension+1)) :
    Visit L.dimension L.bitWidth L.copies L.alternatives L.supply :=
  ⟨OwnedVertex.bankAt packetBase (bankWidth L.dimension L.bitWidth L.copies L.alternatives L.supply) p,
    path.2.2.2.1 p,v,path.2.2.1 p,path.2.2.2.2 p⟩

/-- Redistributing the reconstructed physical path returns exactly the original
selector tuple and all of its routed bits, including the co-located rows. -/
theorem read_routed :
    ((Assignment.adaptivePathEquiv N L.cell L.dimension L.alphabet L.blocks L.bitWidth
      L.copies L.alternatives L.supply (V.owners R)) path).2 = raw.1 := by
  let E := Assignment.adaptivePathEquiv N L.cell L.dimension L.alphabet L.blocks L.bitWidth
    L.copies L.alternatives L.supply (V.owners R)
  change (E (E.symm (_,raw.1))).2=raw.1
  rw [E.apply_symm_apply]

/-- Actual singleton contents are the independently assigned singleton lanes in the
same reconstructed path used for the inherited cell and packet weights. -/
theorem bank_single (packetBase singleBase : ℕ) (z : SingleSlot L.dimension L.alphabet L.blocks (L.copies*L.bitWidth)) :
    (V.bankData R raw packetBase singleBase).value z.1.val z.2 = path.2.1 z :=
  SingleRowData.extendSlots_apply (fun q => Assignment.lookup raw.1.2 (.inl q)) z

/-- A successful native scatter of this vertex is the physical bank read by
the exact diagonal table visit, at all locally attached ends and incident edges. -/
theorem visit_bank (packetBase singleBase : ℕ) (m : Memory w) (p : Packets) (v : Vertex (L.dimension+1)) :
    (V.bankData R raw packetBase singleBase).Holds m (.vertex p v) ↔
    let z := V.visit R raw packetBase p v
    VertexAt m z.base z.selector z.vertex z.ends z.supply := Iff.rfl

/-- The finite-field lookup at this physical address returns the actual factor
of the selected packet network at the indexed corner. -/
theorem visit_value (packetBase : ℕ) (p : Packets) (v : Vertex (L.dimension+1)) :
    L.table p ((V.visit R raw packetBase p v).entry D) =
      (packetNetwork D L.bitWidth L.supply (path.2.2.2.1 p)).read (packetTables (L.table p) D (path.2.2.2.1 p))
        (path.2.2.2.2 p) (path.2.2.1 p) v := rfl

/-- Exact assignment of each returned vertex word to the symbol's greedy owner. -/
theorem visit_of_owned (packetBase singleBase : ℕ) (m : Memory w) (team : Fin (R+1))
    (views : ∀ x, V.owners R raw.1.1 (x.row axis).1=team → (V.bankData R raw packetBase singleBase).Holds m x)
    (p : Packets) (v : Vertex (L.dimension+1)) (owned : V.owners R raw.1.1 (vertexLabel p v axis)=team) :
    let z := V.visit R raw packetBase p v
    VertexAt m z.base z.selector z.vertex z.ends z.supply :=
  (V.visit_bank R raw packetBase singleBase m p v).mp (views (.vertex p v) ((View.vertex_row_owner axis p v).symm ▸ owned))

/-- The actual native selector-dependent shared and private words of the entire
field path agree with encoding its original routed choices. -/
theorem read_tapes :
    ((pathWordsEquiv N L.cell L.dimension L.alphabet L.blocks L.bitWidth L.copies L.alternatives L.supply (V.owners R)) path).2 =
      ⟨raw.1.1,nativeWordsEquiv L.bitWidth L.supply raw.1.1 axis (V.owners R raw.1.1) raw.1.2⟩ := by
  let enc := Equiv.sigmaCongrRight (fun u => nativeWordsEquiv L.bitWidth L.supply u
    (chosen L.bitWidth L.supply u) (V.owners R u))
  exact congrArg enc (V.read_routed R raw)

/-- The word on each shared row contains its selected crossing wires once. -/
theorem shared_tape (pair : Symbols L.alphabet) :
    (((nativeWordsEquiv L.bitWidth L.supply raw.1.1 axis (V.owners R raw.1.1)) raw.1.2).1 pair).val =
      commonCrossings L.bitWidth axis pair raw.1.1 path.2.2.2.2 path.2.1 :=
  nativeWordsEquiv_shared raw.1.2 pair

/-- The actual native dispatcher consumes the chronological team word supplied by
the same shared/private equivalence, even if both sides are on this team. -/
theorem team_tape (team : Fin (R+1)) (l : TeamRowPrepare.Layout) (dim : l.d=L.alphabet)
    (id : l.teamID=team.val) (packetBase singleBase : ℕ) :
    (((nativeWordsEquiv L.bitWidth L.supply raw.1.1 axis (V.owners R raw.1.1)) raw.1.2).2 team).val =
      TeamRows.choices l (TeamRows.wordOwner (Fin.val ∘ V.owners R raw.1.1))
        ((V.bankData R raw packetBase singleBase).privateTapeAt l) :=
  nativeWordsEquiv_teamRows ⟨Fin.val,Fin.val_injective⟩ raw.1.2 team l dim id packetBase singleBase

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterTransmissionRoutedValue
section
/-! # Field contraction over the full selector-bearing transmission and private tapes

The native row words replace the routed component of each actual cell layout.
The internal cable choices, private work slabs, exterior assignment and
profile index retain their original multiplicity. The bijection is applied
separately at each profile's true greedy team assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

set_option synthInstance.maxSize 2048

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter.Assignment
open scoped Classical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S)

/-- Checked common transmissions and chronological team words paired with the
original complete private vectors of all cells. -/
abbrev Transmitted (R : ℕ) :=
  {z : Routed.Words L.dimension L.alphabet (Fin (R+1)) // Routed.Accepts L.bitWidth L.supply (V.owners R) z} ×
    S.FlatWork L

/-- Exact replacement of the first component of the actual routed raw cube evaluator. -/
noncomputable def transmissionEquiv (R : ℕ) : V.Raw R ≃ V.Transmitted R :=
  (Routed.wordsEquiv (V.owners R) L.bitWidth L.supply).prodCongr (Equiv.refl _)


/-- One host, at arbitrary supplied port values, contracts to the sum over
its full received words and flat cell choices. This applies directly to an
already-sewn exterior host before summing over its profile. -/
theorem value_eq_transmitted (R : ℕ) (bank : Ports bits) :
    let e := V.transmissionEquiv R
    letI := Fintype.ofEquiv _ e
    N.value T bank = ∑ z : V.Transmitted R,
      let a := V.read R (e.symm z)
      S.pathValue L bank a.2 a.1 := by
  intro e
  let : Fintype (V.Transmitted R) := Fintype.ofEquiv _ e
  rw [S.value_eq_raw_sum L V.siteID (V.owners R) bank]
  exact (e.symm.sum_comp (fun q => let a := V.read R q; S.pathValue L bank a.2 a.1)).symm

end FiniteDiagonal.FieldRawLayout

namespace FinitePrewire

open Crossing Packing ParseBatch.Prewire TeamContraction FieldTeam FiniteDiagonal
open scoped BigOperators Classical

set_option synthInstance.maxSize 2048

variable {D R r t d link inner n b K h : ℕ} {Edge : Type} [Fintype Edge] {F : Type*} [Field F] [Fintype F]
variable (G : Wiring R r t d link inner n Edge) (teams : PackPorts Unit b K h ≃ Fin (R+1))
variable (H : ProfileSum (ValuedPack F D (packWidth (fun _ : Fin r × Fin (publicWidth G) => 1) b K h)))
variable (plans : ∀ i : H.Index, FieldPacketPlan (H.term i).1 F)
variable (dirs : ∀ i : H.Index, FieldSiteDirectory (H.term i).1 (H.term i).2)
variable (frames : ∀ i : H.Index, FieldRawLayout (plans i) (dirs i))

/-- Complete transmitted words on each profile of the physical exterior sum. -/
abbrev TransmittedTerm (R r link : ℕ) {P : Type} [Fintype P] {bits : P → ℕ}
    (H : ProfileSum (ValuedPack F D bits)) (plans : ∀ i : H.Index, FieldPacketPlan (H.term i).1 F)
    (dirs : ∀ i : H.Index, FieldSiteDirectory (H.term i).1 (H.term i).2)
    (frames : ∀ i : H.Index, FieldRawLayout (plans i) (dirs i)) :=
  (Exterior R r link → Bool) × (i : H.Index) × (frames i).Transmitted R

/-- The original raw grid term and every transmitted field remain in bijection, retaining exterior and profile. -/
noncomputable def transmittedTermEquiv :
    GridRawTerm R r link H plans dirs frames ≃ TransmittedTerm R r link H plans dirs frames :=
  (Equiv.refl _).prodCongr (Equiv.sigmaCongrRight fun i => (frames i).transmissionEquiv R)

/-- The original field contraction equals the sum over actual full shared
lists and independent native private tapes of the profile's greedy owners. -/
theorem field_contraction_eq_transmitted_words
    (B : ValuedPack F D (fun _ : Fin r × Fin (publicWidth G) => 1)) (pin : Fin d → Bool)
    (computes : ∀ ext team, B.tensor (fun p _ => publicBits G team pin ext p) = fieldValue G F pin ext team)
    (expand : ∀ ports, (unshortened B b K h).tensor ports = ∑ i, (H.term i).tensor ports) :
    let e := transmittedTermEquiv G H plans dirs frames
    letI := Fintype.ofEquiv _ e
    fieldContraction G F pin = ∑ z : TransmittedTerm R r link H plans dirs frames,
      rawValue G teams H plans dirs frames pin (e.symm z) := by
  intro e
  let : Fintype (TransmittedTerm R r link H plans dirs frames) := Fintype.ofEquiv _ e
  rw [field_contraction_eq_raw_values G teams H plans dirs frames B pin computes expand]
  exact (e.symm.sum_comp (rawValue G teams H plans dirs frames pin)).symm

end FinitePrewire

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeBanksTeams
section
/-! # All native vertex reads on one complete routed field assignment

Each directory rank is the corresponding entry of the actual team traversal.
Its visit uses the physical packet-bank address and the assignment recovered
from the routed words. Multiplying these addressed entries recovers exactly
the cube factor in the fully opened field path.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally Padding.Banks
open FiniteEvaluator RoutingISA VPVNP.BurstRAM DiagonalTallyPacketEmit
open scoped Classical BigOperators

variable {D R w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R)

local notation "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "path" => Prod.snd (V.read R raw)

/-- Packets and vertices in the exact order of this team's native triple directory. -/
noncomputable def teamPairs (team : Fin (R+1)) :=
  CubeVisits.teamList axis L.blocks (V.owners R raw.1.1) team

/-- Physical lookup on the actual local directory ordinal. -/
noncomputable def teamVisit (packetBase : ℕ) (team : Fin (R+1)) (j : Fin (V.teamPairs R raw team).length) :
    Visit L.dimension L.bitWidth L.copies L.alternatives L.supply :=
  let pv := (V.teamPairs R raw team).get j
  V.visit R raw packetBase pv.1 pv.2

/-- Every lookup in the emitted directory has its true selector and incident
wire words in the team's memory after a successful owned-group traversal. -/
theorem team_banks (packetBase singleBase : ℕ) (m : Memory w) (team : Fin (R+1))
    (views : ∀ x, V.owners R raw.1.1 (x.row axis).1=team → (V.bankData R raw packetBase singleBase).Holds m x)
    (j : Fin (V.teamPairs R raw team).length) :
    let z := V.teamVisit R raw packetBase team j
    VertexAt m z.base z.selector z.vertex z.ends z.supply :=
  V.visit_of_owned R raw packetBase singleBase m team views _ _
    ((CubeVisits.mem_teamList ..).mp (List.get_mem (V.teamPairs R raw team) j))

/-- The actual assigned scalar of a local directory position. -/
noncomputable def teamEntry (packetBase : ℕ) (team : Fin (R+1)) (j : Fin (V.teamPairs R raw team).length) : F :=
  L.table ((V.teamPairs R raw team).get j).1 ((V.teamVisit R raw packetBase team j).entry D)

/-- The product of all true local directory reads over all teams is precisely
the assigned cube product, permitting packet-dependent scalar tables. -/
theorem team_entries (packetBase : Fin (R+1) → ℕ) :
    (∏ t : Fin (R+1), ∏ j : Fin (V.teamPairs R raw t).length, V.teamEntry R raw (packetBase t) t j) =
      cubeTermWeight L.table (fun _ _ => 1) path.2 := by
  let factor (pv : Packet L.dimension L.alphabet L.blocks × Vertex (L.dimension+1)) :=
    (packetNetwork D L.bitWidth L.supply (path.2.2.2.1 pv.1)).read (packetTables (L.table pv.1) D (path.2.2.2.1 pv.1))
      (path.2.2.2.2 pv.1) (path.2.2.1 pv.1) pv.2
  calc
    _ = ∏ t : Fin (R+1), ∏ j : Fin (V.teamPairs R raw t).length, factor ((V.teamPairs R raw t).get j) :=
      Finset.prod_congr rfl fun t _ => Finset.prod_congr rfl fun j _ =>
        V.visit_value R raw (packetBase t) _ _
    _ = ∏ pv, factor pv := CubeVisits.team_product axis L.blocks (V.owners R raw.1.1) factor
    _ = _ := by rw [Fintype.prod_prod_type,cubeTermWeight,one_mul]; rfl

/-- Each complete raw path carries the sparse host value times precisely the
entries of the addressed team vertex directories. -/
theorem pathValue_team_entries (x : Ports bits) (packetBase : Fin (R+1) → ℕ) :
    S.pathValue L x path (V.read R raw).1 =
      S.hostValue L x path (V.read R raw).1 *
        ∏ t : Fin (R+1), ∏ j : Fin (V.teamPairs R raw t).length, V.teamEntry R raw (packetBase t) t j := by
  rw [V.team_entries R raw packetBase,FieldSiteDirectory.pathValue]

end FiniteDiagonal.FieldRawLayout

namespace FiniteDiagonal.FieldPacketPlan

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical Diagonal
open scoped Classical

variable {D m d : ℕ} {P : Type*} {bits : P → ℕ} {F : Type*} [Field F]
  {Cell A : Type} [Fintype Cell] [DecidableEq Cell] [Fintype A]
  (N : Network D P bits) [DecidableEq N.Edge] (cell : N.Site → Cell)
  (recv : A → Cell) (dataWidth : A → ℕ) (ord : N.CrossingEdge cell ≃ Fin m)
  (cs : List Cell) (hcs : cs.toFinset = Finset.univ) (cube : FixedCube F) (hd : 0 < d)
  {W : ℝ} {M : ℕ} (budget : PackedLabelBudget N cell recv dataWidth W M (d^(cube.pred+1)))

/-- Every local read in the deterministically balanced public plan uses the scalar
table of the selected finite cube identity. The same installed deck serves all packets. -/
theorem publicPlan_table (p : Packet cube.pred d (blocksFor W (cube.h*cube.b) (d^(cube.pred+1)))) :
    (publicPlan N cell recv dataWidth ord cs hcs cube hd budget).table p = cube.table := rfl

end FiniteDiagonal.FieldPacketPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeBanksInputs
section
/-! # Native cube inputs at the published vertex count

The count in frame word 46 indexes the true owned directory. Its native
word-sized owner numbers give exactly the same order as the finite greedy
owners. Each table lookup uses the three emitted words and the corresponding
routed selector and incident payloads, after the cell stage's actual writes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally Padding.Banks
open FiniteEvaluator RoutingISA VPVNP.BurstRAM DiagonalTallyPacketEmit
open scoped Classical BigOperators

variable {D R w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R) (t : Fin (R+1))

local notation "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "width" => bankWidth L.dimension L.bitWidth L.copies L.alternatives L.supply
local notation "argument" => argumentWidth L.dimension L.bitWidth L.copies L.alternatives L.supply
local notation "number" => Fin.val ∘ V.owners R (Sigma.fst (Prod.fst raw))

omit [Fintype F] in
/-- The native word comparison against the published numeric team identifier
keeps precisely the same ordered roles as the physical finite owner map. -/
theorem numbered_pairs : CubeVisits.teamList axis L.blocks number t.val = V.teamPairs R raw t := by
  unfold teamPairs CubeVisits.teamList
  apply List.flatMap_congr
  intro q _
  simp only [CubeVisits.teamRow,Function.comp_apply,Fin.val_inj]

omit [Fintype F] in
/-- The native emitted triples at the original word addresses are exactly the
three words of the actual semantic field visits, in their original order. -/
theorem team_triples (packetBase singleBase base : ℕ) (mem : Memory w)
    (emitted : let A := V.bankData R raw packetBase singleBase
      let xs := CubeVisits.teamList A.axis L.blocks number t.val
      ∀ j : Fin xs.length, (CubeTriple.visit A.packetBase width A.select A.demand A.supply (xs.get j)).tripleAt
        (readings mem) (base+3*j.val)) :
    ∀ j : Fin (V.teamPairs R raw t).length, (V.teamVisit R raw packetBase t j).tripleAt (readings mem) (base+3*j.val) := by
  let read := fun (pv : Packet L.dimension L.alphabet L.blocks × Vertex (L.dimension+1)) => V.visit R raw packetBase pv.1 pv.2
  let atRows (xs : List (Packet L.dimension L.alphabet L.blocks × Vertex (L.dimension+1))) :=
    ∀ j : Fin xs.length, (read (xs.get j)).tripleAt (readings mem) (base+3*j.val)
  change atRows (CubeVisits.teamList axis L.blocks number t.val) at emitted
  change atRows (V.teamPairs R raw t)
  exact V.numbered_pairs R raw t ▸ emitted

variable (packetBase : ℕ) (f : Frame) (count : f.count=(V.teamPairs R raw t).length)
variable (table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F) (fresh dst : ℕ)

local notation "stop" => CubeConstants.arenaEnd fresh (CubeDeck.entry table)
local notation "ptr" => CubeConstants.idBase fresh L.dimension L.bitWidth L.copies L.alternatives L.supply
local notation "frame" => CubeConstants.inArena f fresh L.dimension L.bitWidth L.copies L.alternatives L.supply

/-- Concrete input of the installed evaluator, using the real published count. -/
noncomputable def cubeInputs : CubePacket.Inputs L.dimension L.bitWidth L.copies L.alternatives L.supply F :=
  CubeDeck.inputs table f fresh (fun i => V.teamVisit R raw packetBase t (Fin.cast count i)) dst D

local notation "Y" => cubeInputs V R raw t packetBase f count table fresh dst

omit [Fintype F] in
/-- The field product computed over the published count equals the product
over actual owned packet/vertex ranks, including an empty directory. -/
theorem cubeInputs_product (fixed : ∀ p, L.table p=table) :
    (∏ i, (Y).scalar i) = ∏ j : Fin (V.teamPairs R raw t).length, V.teamEntry R raw packetBase t j := by
  refine (Fintype.prod_equiv (finCongr count) _ _ fun i => ?_)
  change table ((V.teamVisit R raw packetBase t (Fin.cast count i)).entry D) = L.table _ _
  rw [fixed]
  congr 3

/-- The original shared image physically supplies the lookup, before any cell writes. -/
theorem cubeInputs_original {pub : Arg → Word w} {mem : Memory w} (singleBase : ℕ)
    (actual : CubeDeck.At table f fresh (readings mem)) (loaded : Frame.resident frame (readings pub) (readings mem))
    (emitted : ∀ j : Fin (V.teamPairs R raw t).length,
      (V.teamVisit R raw packetBase t j).tripleAt (readings mem) (f.triples+3*j.val))
    (views : ∀ x, V.owners R raw.1.1 (x.row axis).1=t → (V.bankData R raw packetBase singleBase).Holds mem x)
    (tableWord : (mem ((pub 0).val+47)).val=ptr) (dstWord : (mem ((pub 0).val+71)).val=dst)
    (frameRoom : (pub 0).val+112 ≤ fresh) (tableRoom : stop ≤ f.descriptors)
    (tripleRoom : f.triples+3*f.count ≤ f.descriptors)
    (banksRoom : ∀ j, (V.teamVisit R raw packetBase t j).base+width ≤ f.descriptors)
    (outputs : f.descriptors+2*f.count ≤ f.refs) (separate : f.refs+f.count*argument ≤ dst)
    (room : dst+f.count < 2^w) :
    CubePacket.Prepared Y pub mem := by
  let visits (i : Fin f.count) := V.teamVisit R raw packetBase t (Fin.cast count i)
  exact CubeDeck.prepared table f fresh visits dst D pub mem actual loaded (fun i => emitted (Fin.cast count i))
    (fun i => V.team_banks R raw packetBase singleBase mem t views (Fin.cast count i)) tableWord dstWord
    frameRoom tableRoom tripleRoom (fun i => banksRoom (Fin.cast count i)) outputs separate room

/-- A single allocated deck protects its two literal words, its entire fixed
recipe column and the complete scalar table. The ordered triples and packet
banks occupy their own allocated source regions. -/
theorem cubeInputs_sources (l : TypedTaskBuilder.Layout) (deckRange : l.SourceRange fresh (stop-fresh))
    (tripleRange : l.SourceRange f.triples (3*f.count))
    (bankRange : ∀ j, l.SourceRange (V.teamVisit R raw packetBase t j).base width) : CubePacket.Sources Y l := by
  have ends : stop = fresh+2+(CubeConstants.recipes L.dimension L.bitWidth L.copies L.alternatives L.supply).length +
      2^argument := by simp only [CubeConstants.arenaEnd,CubeConstants.idBase,CubeConstants.ids,List.length_ofFn]
  have countPositive := Nat.two_pow_pos argument
  have piece (a k : ℕ) (lo : fresh ≤ a) (hi : a+k ≤ stop) : l.SourceRange a k := by
    have top := deckRange.end_le
    exact ⟨by omega,by rcases deckRange.calls with left|right <;> omega⟩
  refine ⟨piece fresh 1 le_rfl (by omega),piece (fresh+1) 1 (by omega) (by omega),
    piece (fresh+2) _ (by omega) (by omega),piece ptr _ (by unfold CubeConstants.idBase; omega) ?_,
    tripleRange,fun i => bankRange (Fin.cast count i)⟩
  unfold CubeConstants.idBase
  omega

/-- All lookup inputs are genuinely prepared in the final cell memory. The
source regions account for the common fixed deck, the emitted triples and the
addressable banks of the owned vertices. -/
theorem cubeInputs_prepared {pub : Arg → Word w} {mem : Memory w} {n : ℕ}
    (X : Cells.Inputs F) (cells : Cells.Prepared X pub mem n) (singleBase : ℕ)
    (actual : CubeDeck.At table f fresh (readings mem)) (loaded : Frame.resident frame (readings pub) (readings mem))
    (emitted : ∀ j : Fin (V.teamPairs R raw t).length,
      (V.teamVisit R raw packetBase t j).tripleAt (readings mem) (f.triples+3*j.val))
    (views : ∀ x, V.owners R raw.1.1 (x.row axis).1=t → (V.bankData R raw packetBase singleBase).Holds mem x)
    (tableWord : (mem ((pub 0).val+47)).val=ptr) (dstWord : (mem ((pub 0).val+71)).val=dst)
    (frameRoom : (pub 0).val+112 ≤ fresh) (tableRoom : stop ≤ f.descriptors)
    (tripleRoom : f.triples+3*f.count ≤ f.descriptors)
    (banksRoom : ∀ j, (V.teamVisit R raw packetBase t j).base+width ≤ f.descriptors)
    (outputs : f.descriptors+2*f.count ≤ f.refs) (separate : f.refs+f.count*argument ≤ dst)
    (room : dst+f.count < 2^w)
    (deckRange : X.layout.SourceRange fresh (stop-fresh))
    (tripleRange : X.layout.SourceRange f.triples (3*f.count))
    (bankRange : ∀ j, X.layout.SourceRange (V.teamVisit R raw packetBase t j).base width) :
    CubePacket.Prepared Y pub (X.post mem) := by
  exact (V.cubeInputs_original R raw t packetBase f count table fresh dst singleBase actual loaded emitted
    views tableWord dstWord frameRoom tableRoom tripleRoom banksRoom outputs separate room).post X cells Y
    (V.cubeInputs_sources R raw t packetBase f count table fresh dst X.layout deckRange tripleRange bankRange)

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeBanksNative
section
/-! # Preparing every routed field visit with the actual owned-group program

The physical traversal reads its delivered row inputs, makes the exact private
choices of the finite path, publishes the number of genuine vertices and
retains the static deck. Its returned memory and the length-only allocation
supply all lookup hypotheses needed before the field cell evaluator.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Physical Padding.Banks TeamRowSources
open VPVNP.BurstRAM RoutingISA DiagonalTallyPacketEmit

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout} {A : Data n l.d blocks b h K s}
variable {owner : Fin l.d → ℕ} {power base stop : ℕ} {initial final : Memory w}

/-- Any allocated frame word except the owned count is unchanged after the physical traversal. -/
theorem Readback.field (h : Readback (l:=l) A owner power base stop initial final) (j : ℕ) (hj : j<112) (other : j≠46) :
    readings final (l.frame+j)=readings initial (l.frame+j) :=
  congrArg Fin.val (h.sourceWords _ (primary hj) (by omega))

/-- The primary frame becomes the genuine cube lookup frame when the count is published.
The original arbitrary count word is immaterial. -/
theorem Readback.resident (h : Readback (l:=l) A owner power base stop initial final) (f : Frame)
    {pub : Arg → Word w} (ptr : readings pub 0=l.frame)
    (count : f.count=(CubeVisits.teamList A.axis blocks owner l.teamID).length)
    (initialFrame : Frame.resident {f with count:=readings initial (l.frame+46)} (readings pub) (readings initial)) :
    f.resident (readings pub) (readings final) := by
  dsimp only [Frame.resident] at initialFrame ⊢
  rw [ptr] at initialFrame ⊢
  obtain ⟨_,tr,rec,ref,ds,z,o,wd,vt⟩ := initialFrame
  exact ⟨h.count.trans count.symm,(h.field 78 (by decide) (by decide)).trans tr,(h.field 79 (by decide) (by decide)).trans rec,
    (h.field 80 (by decide) (by decide)).trans ref,(h.field 45 (by decide) (by decide)).trans ds,
    (h.field 81 (by decide) (by decide)).trans z,(h.field 82 (by decide) (by decide)).trans o,
    (h.field 83 (by decide) (by decide)).trans wd,(h.field 84 (by decide) (by decide)).trans vt⟩

end FiniteEvaluator.CubeTriple

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally Padding.Banks
open FiniteEvaluator RoutingISA VPVNP.BurstRAM DiagonalTallyPacketEmit
open scoped Classical

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R) (t : Fin (R+1))

/-- Place the paper's finite packet plan in the native length-only routing arena.
The secondary header starts immediately after the supplied geometry allocation. -/
def planArena (L : FieldPacketPlan N F) (R header profile cells cables maxRows stride : ℕ) : CubeArena.Layout :=
  ⟨⟨header,L.alphabet,L.dimension+1,L.blocks,profile,declarationCap L.dimension L.alphabet L.blocks L.bitWidth L.copies L.supply⟩,
    L.dimension,L.bitWidth,L.copies,L.alternatives,L.supply,cells,cables,maxRows,R+1,stride⟩

variable (header profile cells cables maxRows stride : ℕ)
variable (table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
variable (B : DiagonalTallyAllocation.Bounds) (l : TypedTaskBuilder.Layout) (sw bw : ℕ)
variable (pub : Arg → Word w)

local notation "arena" => planArena L R header profile cells cables maxRows stride
local notation "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "number" => Fin.val ∘ V.owners R (Sigma.fst (Prod.fst raw))
local notation "packetBase" => CubeHeaderInstall.Inputs.packetBase (CubeArena.Layout.header arena)
local notation "singleBase" => CubeArena.Layout.singleBank arena
local notation "A" => bankData V R raw packetBase singleBase
local notation "scan" => CubeArena.Layout.scanner arena (Fin.val (pub 0)) (Fin.val t) (Fin.val axis) (CubeArena.Layout.rowSelectorBits arena)
local notation "vBase" => CubeArena.Layout.vertexBase arena
local notation "publicBase" => CubeArena.Layout.publicBase arena
local notation "power" => CubeArena.Layout.powerBase arena
local notation "fresh" => CubeArena.Layout.stop arena
local notation "f" => CubeAllocation.frame arena table B l sw bw (List.length (teamPairs V R raw t))
local notation "dst" => DiagonalTallyAllocation.AfterTasks.ids (CubeAllocation.after arena table B l sw bw)
local notation "ptr" => CubeConstants.idBase fresh L.dimension L.bitWidth L.copies L.alternatives L.supply
local notation "Y" => cubeInputs V R raw t packetBase f rfl table fresh dst

/-- Original cube precondition and allocated sources at any genuine readback,
also for an inverse-reconstructed physical history. -/
theorem cube_ready_of_readback (initial mem : Memory w)
    (h : CubeTriple.Readback (l:=scan) A number power vBase publicBase initial mem)
    (boot : CubeDeck.At table f fresh (readings initial))
    (initialFrame : Frame.resident {f with count:=readings initial ((pub 0).val+46)} (readings pub) (readings initial))
    (tableWord : readings initial ((pub 0).val+47)=ptr) (dstWord : readings initial ((pub 0).val+71)=dst)
    (first : (pub 0).val+112 ≤ header) (word : (CubeAllocation.after arena table B l sw bw).packed ≤ 2^w) :
    CubePacket.Prepared Y pub mem ∧ CubePacket.Sources Y (CubeAllocation.tasks arena table B l sw bw) := by
  have ordered := V.numbered_pairs R raw t
  have cap := CubeAllocation.team_count arena axis number t.val
  have length := congrArg List.length ordered
  have bounded : (V.teamPairs R raw t).length ≤ (arena).vertexCap := length.symm ▸ cap
  have place : publicBase ≤ fresh := by
    have ss := (arena).separated
    have pair : (arena).pairBase ≤ (arena).cellBank := Nat.le_add_right ..
    exact ss.2.2.2.1.trans (pair.trans ss.2.2.2.2.2)
  have triple := V.team_triples R raw t packetBase singleBase vBase mem h.triples
  have views x (who : V.owners R raw.1.1 (x.row axis).1=t) := h.views x (congrArg Fin.val who)
  have deck := h.deck table f f fresh place boot
  have frame := h.resident f (pub:=pub) rfl length.symm initialFrame
  have room := CubeAllocation.rooms arena table B l sw bw A rfl bounded first word
  obtain ⟨frameRoom,deckRoom,tripleRoom,bankRoom,descs,refs,endWord⟩ := room
  have regions := CubeAllocation.sources arena table B l sw bw A rfl bounded
  exact ⟨V.cubeInputs_original R raw t packetBase f rfl table fresh dst singleBase deck frame triple views
    ((h.field 47 (by decide) (by decide)).trans tableWord) ((h.field 71 (by decide) (by decide)).trans dstWord)
    frameRoom deckRoom tripleRoom (fun j => bankRoom ((V.teamPairs R raw t).get j).1) descs refs endWord,
    V.cubeInputs_sources R raw t packetBase f rfl table fresh dst _ regions.1 regions.2.1
      (fun j => regions.2.2 ((V.teamPairs R raw t).get j).1)⟩

/-- The native outer loop consumes the original private routed word and returns
with the actual cube inputs ready for evaluation in shared memory. Both the
pre-cell lookup precondition and all regions protected during the cell stage
come from this run and the jointly allocated address space. -/
theorem owned_cube_ready (mac : TeamOpcode.Macros w 8) (r : Bank w) (initial : Memory w)
    (actual claimed : ℕ) (rows : Sym2 (Fin L.alphabet) → Fin (L.dimension+1) → ℕ)
    (setup : TeamRows.PhysicalSetup (l:=scan) A number power vBase publicBase actual claimed rows pub initial)
    (boot : CubeDeck.At table f fresh (readings initial))
    (initialFrame : Frame.resident {f with count:=readings initial ((pub 0).val+46)} (readings pub) (readings initial))
    (tableWord : readings initial ((pub 0).val+47)=ptr) (dstWord : readings initial ((pub 0).val+71)=dst)
    (first : (pub 0).val+112 ≤ header) (word : (CubeAllocation.after arena table B l sw bw).packed ≤ 2^w) :
    let tape := (((Scatter.nativeWordsEquiv L.bitWidth L.supply raw.1.1 axis (V.owners R raw.1.1)) raw.1.2).2 t).val
    Owned.TraceRun pub mac (TeamRows.ownedGroups L.dimension L.bitWidth L.copies L.alternatives L.supply)
      r initial tape (4+(TeamRows.ticks scan (TeamRows.wordOwner number)
        (TeamRows.physicalCostAt scan L.blocks L.bitWidth L.copies L.alternatives L.supply axis)+11))
      (fun _ mem => CubePacket.Prepared Y pub mem ∧ CubePacket.Sources Y (CubeAllocation.tasks arena table B l sw bw)) := by
  intro tape
  have run := CubeTriple.native_run setup mac r
  have script := V.team_tape R raw t scan rfl rfl packetBase singleBase
  rw [show tape = _ from script]
  apply run.mono le_rfl
  intro _ mem h
  exact V.cube_ready_of_readback R raw t header profile cells cables maxRows stride table B l sw bw pub
    initial mem h boot initialFrame tableWord dstWord first word

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteBottomGridTables
section
/-! # Reindexing an actual finite grid cell's supplied inputs

The compact supplied word reads each crossing cable at its packed lane and
each exterior bit at the slot owned by its group. Summing the private fine
guesses at these inputs evaluates the original cell contraction with the
physical channel padding test.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.FiniteBottom

open Crossing CellAddresses Inherited BottomGridBank
open scoped Classical BigOperators

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ne np qe qa : ℕ} (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable {F : Type*} [CommSemiring F]

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "grid" => Network.uniformGrid (Network.cellNetwork N cell position) src dst H
local notation "fineIndex" => publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID v
local notation "pad" => publicPad N cell position pack width owner channelID groupID v

/-- One copy of the packed, grouped physical table is exactly the sum of the
private original-wire choices when all its public cable padding tests pass. -/
theorem oneCopy_entry (T : N.Tables F)
    (z : ∀ e : Incident G v, Fin ((G).width e.val) → Bool)
    (x : ∀ p : Attached G v, Fin (width p.val) → Bool) :
    (if pad (inputWords G channelID groupID v z x) then
      ∑ g, factor N cell v edgeID portID T g (fun k => inputWords G channelID groupID v z x (fineIndex k))
     else 0) =
      (grid).externalTables width lane owner aligned (pack.tables (N.cellTables cell position T)) v z x := by
  let w (e : Boundary N cell v) (k : Fin (N.width e.val.val)) := z
    ⟨pack.channel e.val,e.property.imp ((pack.src_eq e.val).trans) ((pack.dst_eq e.val).trans)⟩
    (pack.address ⟨e.val,k⟩).2
  let args (p : {p : P // cell (N.attach p) = v}) (_ : Fin 1) :=
    x ⟨(lane p.val).1,(aligned p.val).trans p.property⟩ (lane p.val).2
  let values : ∀ u : Supplied N cell v, Fin (suppliedWidth N cell v u) → Bool := fun u =>
    match u with | .inl e => w e | .inr p => args p
  have pull : (fun k => inputWords G channelID groupID v z x (fineIndex k)) =
      (suppliedWords N cell v edgeID portID).symm values := by
    apply (suppliedWords N cell v edgeID portID).injective
    rw [Equiv.apply_symm_apply]
    funext u k
    change inputWords G channelID groupID v z x (fineIndex (suppliedOrdinal N cell v edgeID portID u k)) = _
    rw [publicIndex_supplied]
    cases u with
    | inl e => exact inputWords_wire G channelID groupID v z x _ _
    | inr p => exact inputWords_port G channelID groupID v z x _ _
  have guard : pad (inputWords G channelID groupID v z x) ↔
      ∀ q : {q : Q // src q = v ∨ dst q = v}, pack.ZeroPad q.val (z q) := by
    simp only [publicPad,inputWords_wire]
  rw [pull,Network.externalTables,Network.ChannelPacking.tables,propext guard]
  split
  · convert! sum_factor N cell v edgeID portID position T w args using 2
    congr 2
    funext u
    cases u <;> rfl
  · rfl

omit [Fintype P] [Fintype A] in
/-- Grouping the physical repeated external port words commutes with reading
each copy's own channel and external subwords in the original grouped grid. -/
theorem repeated_entry (copies : ℕ) (T : N.Tables F)
    (z : Incident (BottomRepeat.wide G copies) v → Fin (copies*H) → Bool)
    (x : ∀ p : Attached (BottomRepeat.wide G copies) v, Fin (copies*width p.val) → Bool) :
    (∏ i : Fin copies, (grid).externalTables width lane owner aligned (pack.tables (N.cellTables cell position T))
      v (fun e k => z e (finProdFinEquiv (i,k))) (fun p k => x p (finProdFinEquiv (i,k)))) =
    ((grid).repeatGrid copies).externalTables _ (Network.repeatLane width lane copies) owner
      (fun p => aligned p.2) ((grid).repeatTables copies (pack.tables (N.cellTables cell position T))) v z x := rfl

end Packing.FiniteBottom

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.W0010
section


-- SOURCE OAI.Computability.BorderVNP.FiniteProfileContinuation
section
/-! # Field-valued continuations after the accepted physical profile

The finite positive branch first prepares pins and reconstructs geometry, then executes
private placement and the rest of the actual program. Every charged native path has one
such chronological decomposition. Its field weight is the continuation's field product.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction PackedHistoryCircuit GeometryAdvice
open FiniteEvaluator (weight weight_seq positive_weightedBodyEquiv)


/-- The first two commands of the finite positive body in the order actually assembled. -/
def placedBody (placement rest : Code) : Code := .seq preparePins (.seq (.seq reconstruct placement) rest)

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

theorem placedBody_split (placement rest : Code) {s m es z mz} :
    Runs pub mac (placedBody placement rest) s m es z mz ↔
      Runs pub mac (.seq pinGeometry (.seq placement rest)) s m es z mz := by
  have shift {t mt fs} : Runs pub mac (.seq (.seq reconstruct placement) rest) t mt fs z mz ↔
      Runs pub mac (.seq reconstruct (.seq placement rest)) t mt fs z mz := seq_assoc.symm
  change Runs _ _ (.seq preparePins (.seq (.seq reconstruct placement) rest)) _ _ _ _ _ ↔
    Runs _ _ (.seq (.seq preparePins reconstruct) (.seq placement rest)) _ _ _ _ _
  rw [← seq_assoc]
  simp only [Runs.seq_iff (a := preparePins),shift]

variable {Q Γ : Type} {F : Type*} [Field F] {m g : ℕ}
variable (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : FieldProcessor.Returns Q Γ F m 8) (fuel : ℕ)
local notation "macros" => TeamSiteEvents.macros lib fuel

/-- The physical fresh guess and all gates have field weight one. Reassociation of the
opcode fragments preserves every private return identifier of the remaining computation. -/
theorem placedBody_weight (placement rest : Code) {s mem gs t mt fs z mz}
    (front : Runs pub macros pinGeometry s mem gs t mt) (tail : Runs pub macros (.seq placement rest) t mt fs z mz) :
    weight pub lib ret fuel (placedBody placement rest) s (gs++fs) = weight pub lib ret fuel (.seq placement rest) t fs := by
  obtain ⟨a,ma,p,h,hg,pins,geometry⟩ := Runs.seq_iff.mp front
  obtain ⟨b,mb,c,r,hf,place,remaining⟩ := Runs.seq_iff.mp tail
  have neutral := pinGeometry_pathProduct lib ret fuel front
  change weight pub lib ret fuel (.seq preparePins reconstruct) s gs = 1 at neutral
  rw [hg,weight_seq pub lib ret fuel pins geometry] at neutral
  rw [hg,hf,show (p++h)++(c++r) = p++((h++c)++r) by simp [List.append_assoc],placedBody,
    weight_seq pub lib ret fuel pins ((geometry.seq place).seq remaining),weight_seq pub lib ret fuel (geometry.seq place) remaining,
    weight_seq pub lib ret fuel geometry place,weight_seq pub lib ret fuel place remaining]
  rw [mul_assoc,← mul_assoc,neutral,one_mul]

variable {k o : ℕ} {bank : Bank w} {orig : Memory w}

/-- Dependent local histories after one actual substituted pin choice. -/
abbrev TailChoices (body tail : Code) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) (mem : Memory w)
    (E : (Fin k → Bool) ≃ Returns body pub mac bank mem) :=
  Σ q : Fin k → Bool, Returns tail pub mac (E q).val.2.1 (E q).val.2.2

/-- After the true wide boot and positive broadcast copy, accepted physical paths are
indexed by the checked profile's exact fresh choices and by genuine remaining field
histories on its returned memory. A malformed profile has no such path. All cutoffs
refer to the chronological events, including every private callback's actual tape. -/
theorem positive_profile_fibers {L : RoutingISA.Pins.Layout} (fields : RoutingISA.Pins.ProcessorFields L)
    (f : BroadcastFrame) (placement rest : Code) {start post after hs ready saved} (bank : Bank w)
    (boot : Runs pub macros wideStartup bank (processorMemory fields w) start post after)
    (copy : Runs pub macros readBroadcast post after hs ready saved) (stable : f.Stable (readings ready))
    (mode : (saved f.dst).val ≠ 0) (falls : (placedBody placement rest).withoutAccept = true)
    (ticks burst clock : ℕ) (fits : start.length+hs.length+2 ≤ ticks)
    (ok : Prop) (pinTicks dest : ℕ) (words : Fin o → ℕ) {resident : (Fin k → Bool) → Memory w → Prop}
    (checked : ProfilePaths pinGeometry k pub macros (Function.update ready 10 (saved f.dst)) saved ok pinTicks dest words resident) :
    let whole := placedBody placement rest
    let tail := Code.seq placement rest
    let inBank := Function.update ready 10 (saved f.dst)
    let M := processorMachine (dispatchTable wideStartup whole) pub macros bank fields
    let remaining := ticks-(start.length+hs.length+2)
    (Nonempty (NativePath M ticks burst clock) → ok) ∧
    (ok → ∃ E : (Fin k → Bool) ≃ Returns pinGeometry pub macros inBank saved,
      (∀ q, (E q).val.1.flatMap TeamRAM.Event.choices = List.ofFn q ∧ Within pinTicks 0 1 (E q).val.1 ∧
        resident q (E q).val.2.2 ∧ ∀ i, readings (E q).val.2.2 (dest+i.val) = words i) ∧
      ∃ R : {z : TailChoices pinGeometry tail pub macros inBank saved E //
          Within remaining burst clock ((E z.1).val.1++z.2.val.1)} ≃ NativePath M ticks burst clock,
      ∀ z, (R z).val = dispatchPrefix f saved start hs ++ ((E z.val.1).val.1++z.val.2.val.1) ∧
        weight pub lib ret fuel (dispatchTable wideStartup whole) bank (R z).val =
          weight pub lib ret fuel tail (E z.val.1).val.2.1 z.val.2.val.1) := by
  intro whole tail inBank M remaining
  obtain ⟨wrap,wrapped⟩ := positive_weightedBodyEquiv pub lib ret fuel whole fields f bank boot copy stable mode falls ticks burst clock fits
  let asBody : Returns (.seq pinGeometry tail) pub macros inBank saved ≃ Returns whole pub macros inBank saved :=
    Equiv.subtypeEquivRight (fun _ => (placedBody_split placement rest).symm)
  let join := seqReturnEquiv pinGeometry tail pub macros inBank saved
  constructor
  · rintro ⟨y⟩
    exact checked.passes.mp ⟨(join.symm (asBody.symm (wrap.symm y).val)).1⟩
  · intro valid
    obtain ⟨E,effects⟩ := checked.outputs valid
    let choice := Equiv.sigmaCongrLeft (β := fun v : Returns pinGeometry pub macros inBank saved =>
      Returns tail pub macros v.val.2.1 v.val.2.2) E
    let run := (choice.trans join).trans asBody
    let limited := run.subtypeEquiv (p := fun z => Within remaining burst clock ((E z.1).val.1++z.2.val.1))
      (q := fun z => Within remaining burst clock z.val.1) (fun _ => Iff.rfl)
    refine ⟨E,fun q => ⟨(effects q).1,pinGeometry_within (E q).property (effects q).2.1,
      checked.memory (E q) q (effects q).1,(effects q).2.2.2⟩,limited.trans wrap,fun z => ?_⟩
    have hw := wrapped (limited z)
    exact ⟨hw.1,hw.2.trans (placedBody_weight lib ret fuel placement rest (E z.val.1).property z.val.2.property)⟩

end FiniteDiagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteProfileTeamFront
section
/-! # The unique physical history prefix at a finite field team

The zero matrix-pin width in §3.4 leaves a single returning history for a valid
profile. Its exact register and memory pair carries the copied header, substituted
processor inputs, and emitted geometry words into the remaining field evaluator.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM TeamContraction RoutingISA RoutingISA.Evaluator PackedHistoryCircuit
open FiniteEvaluator (weight weight_seq)





/-- The actual wide startup, selector and positive geometry prefix, linked in that order. -/
abbrev profileFront := dispatchTable wideStartup pinGeometry

variable {R r lit link inner n w o tapes states : ℕ} {Edge : Type} {Q Γ : Type} {K : Type*} [Field K]
variable (G : Wiring R r lit 0 link inner n Edge) (u : Fin (R+1)) (ext : Exterior R r link → Bool)
variable (ib hb sb header dst : ℕ) (pub : Arg → Word w) (bank : Bank w)
variable (lib : Fin 8 → TeamSite.Macro Q Γ tapes states) (ret : FieldProcessor.Returns Q Γ K tapes 8) (fuel : ℕ)
local notation "mac" => TeamSiteEvents.macros lib fuel
local notation "fields" => Wiring.processorFields G u (Fin.elim0 : Fin 0 → Bool) ext ib hb sb
local notation "loc" => Wiring.pinLayout G u ib hb sb
local notation "transfer" => Wiring.transferFrame G u header dst
local notation "orig" => processorMemory fields w
local notation "Front" => Returns profileFront pub mac bank orig

/-- The finite pin chooser uses no fresh word on any team, including team zero. -/
theorem finite_guessWidth : (loc).guessWidth = 0 := by simp [Pins.Layout.guessWidth,Wiring.pinLayout]

/-- The only guess available at this physical field site. -/
def noPin : Fin (loc).guessWidth → Bool := fun i => False.elim (by have hi := i.isLt; have zero := finite_guessWidth G u ib hb sb; omega)

/-- A receipt for the actual returned prefix, with its native field scalar, paid time,
common copied header, complete low-memory semantics and physically written row words. -/
structure FrontReceipt (z : Front) (count : ℕ) (extension : Fin 81 → Word w) (bits : List Bool)
    (clock fresh origin : ℕ) (words : Fin o → ℕ) : Prop where
  unique (y : Front) : y = z
  bound : Within (wideStartupBudget w count+(transfer).readTicks+2+clock) 0 0 z.val.1
  weight : weight pub lib ret fuel profileFront bank z.val.1 = 1
  headerAt : JointHeader.FlatAt z.val.2.2 dst bits
  rows (i : Fin o) : readings z.val.2.2 (origin+i.val) = words i
  source : ∃ (snap : BootSnapshot G u Fin.elim0 ext ib hb sb header dst wideStartup pub mac bank)
      (hs : List (TeamRAM.Event w)) (ready : Bank w) (saved : Memory w)
      (step : Returns pinGeometry pub mac (Function.update ready 10 (saved dst)) saved),
    Runs pub mac readBroadcast snap.registers snap.mem hs ready saved ∧
    (transfer).Stable (readings ready) ∧ (saved dst).val = 1 ∧ JointHeader.FlatAt saved dst bits ∧
    (∀ i : Fin 31, saved ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1))) ∧
    (∀ i : Fin 81, saved ((pub 0).val+31+i.val) = extension i) ∧
    z.val = (dispatchPrefix transfer saved snap.events hs ++ step.val.1,step.val.2) ∧
    (∀ i < fresh, z.val.2.2 i = Pins.preparedMemory loc (Pins.extendGuess (noPin G u ib hb sb)) saved (loc).count i)

set_option maxRecDepth 3500 in
/-- For a given canonical exterior, this real processor prefix returns exactly when
its guard passes. On acceptance it has one chronology, with zero private choices. -/
theorem checked_front (count : ℕ) (extension : Fin 81 → Word w) (bits : List Bool) (ok : Prop)
    (clock fresh origin : ℕ) (words : Fin o → ℕ)
    (installed : CheckedProfileBoot G u Fin.elim0 ext ib hb sb header dst pub mac bank count extension bits ok
      clock fresh origin words) (before : dst+bits.length ≤ fresh) (clear : PinClear loc dst bits.length) :
    (Nonempty Front ↔ ok) ∧ (ok → ∃ z : Front,
      FrontReceipt G u ext ib hb sb header dst pub bank lib ret fuel z count extension bits clock fresh origin words) := by
  obtain ⟨snap,hs,ready,saved,bootTime,read,readTime,stable,mode,core,extended,flat,paths⟩ := installed
  have positive : (saved (transfer).dst).val ≠ 0 := by change (saved dst).val ≠ 0; omega
  let wrap := bodyReturnsEquiv (eval := pinGeometry) transfer snap.run (by decide) read stable positive
  have wrap_val (x : Returns pinGeometry pub mac (Function.update ready 10 (saved dst)) saved) :
      (wrap x).val = (dispatchPrefix transfer saved snap.events hs ++ x.val.1,x.val.2) := by
    change (snap.events++(hs++dispatchEvents transfer saved x.val.1),x.val.2) = _
    simp [dispatchPrefix,dispatchEvents,List.append_assoc]
  refine ⟨wrap.nonempty_congr.symm.trans paths.passes,?_⟩
  intro pass
  obtain ⟨E,effects⟩ := paths.outputs pass
  let empty := noPin G u ib hb sb
  let step := E empty
  let z := wrap step
  have guess := (effects empty).1
  have emptyList : List.ofFn empty = [] := by apply List.eq_nil_of_length_eq_zero; simpa using finite_guessWidth G u ib hb sb
  have noChoices : step.val.1.flatMap TeamRAM.Event.choices = [] := guess.trans emptyList
  have oneGuess (v : Fin (loc).guessWidth → Bool) : v=empty := by
    funext i; have hi := i.isLt; have zero := finite_guessWidth G u ib hb sb; omega
  have paid := (effects empty).2.1
  have pin := pinGeometry_within step.property paid
  have geometry : Within clock 0 0 step.val.1 := ⟨pin.cost,pin.length,fun e he => by
    rw [(List.flatMap_eq_nil_iff.mp noChoices) e he]; decide⟩
  obtain ⟨bc,ct⟩ := prefixBounds transfer snap.run (by decide) (by decide) read
  have loaded : snap.events.length+hs.length+2 ≤ wideStartupBudget w count+(transfer).readTicks+2 := by
    rw [snap.run.deterministic_cost (by decide)] at bootTime
    rw [read.deterministic_cost (by decide)] at readTime
    omega
  have full : Within (wideStartupBudget w count+(transfer).readTicks+2+clock) 0 0 z.val.1 := by
    rw [wrap_val,OAI.Computability.BorderVNP.FiniteEvaluator.within_seq]
    exact ⟨⟨bc.cost.trans (by omega),bc.length,bc.choices⟩,
      ⟨geometry.cost.trans (by rw [ct]; omega),geometry.length,geometry.choices⟩⟩
  have phase : Runs pub mac (select pinGeometry) ready saved (dispatchEvents transfer saved step.val.1) step.val.2.1 step.val.2.2 :=
    (select_iff transfer pinGeometry ready saved stable).mpr ⟨_,rfl,by simp only [positive,ite_false]; exact step.property⟩
  have value : weight pub lib ret fuel profileFront bank z.val.1 = 1 := by
    change weight pub lib ret fuel (dispatchTable wideStartup pinGeometry) bank (snap.events++(hs++dispatchEvents transfer saved step.val.1)) = 1
    rw [dispatchTable,weight_seq pub lib ret fuel snap.run (read.seq phase),weight_seq pub lib ret fuel read phase,
      OAI.Computability.BorderVNP.FiniteEvaluator.weight_one pub lib ret fuel snap.run (by decide) (by decide),OAI.Computability.BorderVNP.FiniteEvaluator.weight_one pub lib ret fuel read (by decide) (by decide),
      one_mul,one_mul,OAI.Computability.BorderVNP.FiniteEvaluator.selector_weight pub lib ret fuel transfer stable positive step.property]
    exact pinGeometry_pathProduct lib ret fuel step.property
  have low := paths.memory step empty guess
  refine ⟨z,fun y => ?_,full,value,?_,(effects empty).2.2.2,?_⟩
  · let chosen := E.trans wrap
    exact (chosen.apply_symm_apply y).symm.trans (congrArg chosen (oneGuess (chosen.symm y)))
  · apply flat.congr
    intro i
    exact (low _ (by have := i.isLt; omega)).trans (PinClear.read clear (Pins.extendGuess empty) saved i.val i.isLt)
  · exact ⟨snap,hs,ready,saved,step,read,stable,mode,flat,core,extended,wrap_val step,low⟩

end FiniteDiagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeReadLocation
section
/-! # Every live cube operand in the length-only allocation

A later host or task write can affect the cube only at an actual lookup frame
word, an address in the packet/triple region, or a word in the installed
fixed field deck. The physical receiving-cell bank lies between the last
two intervals.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeAllocation

open VPVNP.BurstRAM RoutingISA DiagonalTallyAllocation DiagonalTallyPacketEmit
open BorderVNP.Cube BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks


variable {F : Type*} [Fintype F] {w : ℕ} (a : CubeArena.Layout)
variable (table : TableEntry a.n a.b a.h a.K a.s → F) (B : Bounds) (l : TypedTaskBuilder.Layout) (sw bw : ℕ)

local notation "deckEnd" => CubeConstants.arenaEnd a.stop (CubeDeck.entry table)
local notation "width" => bankWidth a.n a.b a.h a.K a.s

omit [Fintype F] in
/-- Lookup addresses depend only on the physical vertex triples and the shape of the
fixed deck. The stored words may encode arbitrary scalar positions. -/
theorem read_location_numbered (ids : TableEntry a.n a.b a.h a.K a.s → ℕ) (f : Frame) (dst : ℕ) (tripleBase : f.triples=a.vertexBase)
    (A : Data a.n a.header.d a.header.blocks a.b a.h a.K a.s)
    (placed : A.packetBase=a.header.packetBase) (cap : f.count ≤ a.vertexCap)
    (visits : Fin f.count → Visit a.n a.b a.h a.K a.s) (banks : ∀ i, ∃ p, (visits i).base=A.packetAddr p)
    (demand : ℕ) (pub : Arg → Word w) {addr : ℕ}
    (read : CubePacket.ReadAt
      (CubeDeck.inputs table f a.stop visits dst demand) pub addr) :
    (∃ j ∈ CubePacket.frameWords, addr=(pub 0).val+j) ∨
      (a.header.packetBase ≤ addr ∧ addr<a.cellBank) ∨ (a.stop ≤ addr ∧ addr<CubeConstants.arenaEnd a.stop ids) := by
  have deck : (CubeConstants.arenaEnd a.stop ids) = a.stop+2+(CubeConstants.recipes a.n a.b a.h a.K a.s).length + 2^argumentWidth a.n a.b a.h a.K a.s := by
    simp only [CubeConstants.arenaEnd,CubeConstants.idBase,CubeConstants.ids,List.length_ofFn]
  have positive := Nat.two_pow_pos (argumentWidth a.n a.b a.h a.K a.s)
  have sep := a.separated
  have pack : a.header.packetBase ≤ a.packetEnd := Nat.le_add_right ..
  have packets : a.packetEnd ≤ a.singleBank := by unfold CubeArena.Layout.singleBank; omega
  have publicBelow : a.publicBase ≤ a.cellBank := sep.2.2.2.1.trans (Nat.le_add_right ..)
  have tops : a.vertexBase+3*f.count ≤ a.publicBase := Nat.add_le_add_left (Nat.mul_le_mul_left _ cap) _
  cases read with
  | frame j hj => exact .inl ⟨j,hj,rfl⟩
  | zero =>
    apply Or.inr ∘ Or.inr
    change a.stop ≤ a.stop ∧ a.stop < (CubeConstants.arenaEnd a.stop ids)
    omega
  | one =>
    apply Or.inr ∘ Or.inr
    change a.stop ≤ a.stop+1 ∧ a.stop+1 < (CubeConstants.arenaEnd a.stop ids)
    omega
  | recipe j bound =>
    apply Or.inr ∘ Or.inr
    change a.stop ≤ a.stop+2+j ∧ a.stop+2+j<(CubeConstants.arenaEnd a.stop ids)
    omega
  | value j bound =>
    apply Or.inr ∘ Or.inr
    change a.stop ≤ CubeConstants.idBase a.stop a.n a.b a.h a.K a.s+j ∧
      CubeConstants.idBase a.stop a.n a.b a.h a.K a.s+j < (CubeConstants.arenaEnd a.stop ids)
    unfold CubeConstants.idBase
    omega
  | triple j bound =>
    apply Or.inr ∘ Or.inl
    change a.header.packetBase ≤ f.triples+j ∧ f.triples+j<a.cellBank
    rw [tripleBase]
    change j < 3*f.count at bound
    omega
  | bank i j bound =>
    apply Or.inr ∘ Or.inl
    change a.header.packetBase ≤ (visits i).base+j ∧ (visits i).base+j<a.cellBank
    obtain ⟨p,hp⟩ := banks i
    rw [hp]
    have upper := packet_end_le A p
    rw [placed] at upper
    change A.packetAddr p+width ≤ a.packetEnd at upper
    have lo : A.packetBase ≤ A.packetAddr p := Nat.le_add_right ..
    rw [placed] at lo
    omega

/-- The only three regions reached by the actual allocated finite-field cube lookup. -/
theorem read_location_frame (f : Frame) (dst : ℕ) (tripleBase : f.triples=a.vertexBase)
    (A : Data a.n a.header.d a.header.blocks a.b a.h a.K a.s)
    (placed : A.packetBase=a.header.packetBase) (cap : f.count ≤ a.vertexCap)
    (visits : Fin f.count → Visit a.n a.b a.h a.K a.s) (banks : ∀ i, ∃ p, (visits i).base=A.packetAddr p)
    (demand : ℕ) (pub : Arg → Word w) {addr : ℕ}
    (read : CubePacket.ReadAt
      (CubeDeck.inputs table f a.stop visits dst demand) pub addr) :
    (∃ j ∈ CubePacket.frameWords, addr=(pub 0).val+j) ∨
      (a.header.packetBase ≤ addr ∧ addr<a.cellBank) ∨ (a.stop ≤ addr ∧ addr<deckEnd) :=
  read_location_numbered a table (CubeDeck.entry table) f dst tripleBase A placed cap visits banks demand pub read

/-- The original contiguous task reservation is a specialization of the same lookup read geometry. -/
theorem read_location (A : Data a.n a.header.d a.header.blocks a.b a.h a.K a.s)
    (placed : A.packetBase=a.header.packetBase) {count : ℕ} (cap : count ≤ a.vertexCap)
    (visits : Fin count → Visit a.n a.b a.h a.K a.s) (banks : ∀ i, ∃ p, (visits i).base=A.packetAddr p)
    (demand : ℕ) (pub : Arg → Word w) {addr : ℕ}
    (read : CubePacket.ReadAt
      (CubeDeck.inputs table (frame a table B l sw bw count) a.stop visits (after a table B l sw bw).ids demand) pub addr) :
    (∃ j ∈ CubePacket.frameWords, addr=(pub 0).val+j) ∨
      (a.header.packetBase ≤ addr ∧ addr<a.cellBank) ∨ (a.stop ≤ addr ∧ addr<deckEnd) :=
  read_location_frame a table (frame a table B l sw bw count) (after a table B l sw bw).ids rfl A placed cap visits banks demand pub read

end FiniteEvaluator.CubeAllocation

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical FiniteEvaluator RoutingISA VPVNP.BurstRAM
open scoped Classical

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R) (t : Fin (R+1))
variable (header profile cells cables maxRows stride : ℕ)
variable (table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
variable (B : DiagonalTallyAllocation.Bounds) (l : TypedTaskBuilder.Layout) (sw bw : ℕ) (pub : Arg → Word w)

local notation "arena" => planArena L R header profile cells cables maxRows stride
local notation "packetBase" => CubeHeaderInstall.Inputs.packetBase (CubeArena.Layout.header arena)
local notation "fresh" => CubeArena.Layout.stop arena
local notation "f" => CubeAllocation.frame arena table B l sw bw (List.length (teamPairs V R raw t))
local notation "dst" => DiagonalTallyAllocation.AfterTasks.ids (CubeAllocation.after arena table B l sw bw)
local notation "Y" => cubeInputs V R raw t packetBase f rfl table fresh dst

/-- This three-way classification holds at every authentic raw word assignment,
using the native team count and true packet addresses. -/
theorem cubeRead_location {addr : ℕ} (read : CubePacket.ReadAt Y pub addr) :
    (∃ j ∈ CubePacket.frameWords, addr=(pub 0).val+j) ∨
      (packetBase ≤ addr ∧ addr < (arena).cellBank) ∨ (fresh ≤ addr ∧ addr < CubeConstants.arenaEnd fresh (CubeDeck.entry table)) := by
  let A := V.bankData R raw packetBase (arena).singleBank
  have count := CubeAllocation.team_count arena (chosen L.bitWidth L.supply raw.1.1) (Fin.val ∘ V.owners R raw.1.1) t.val
  have bounded : (V.teamPairs R raw t).length ≤ (arena).vertexCap :=
    (congrArg List.length (V.numbered_pairs R raw t)).symm ▸ count
  exact CubeAllocation.read_location arena table B l sw bw A rfl bounded (V.teamVisit R raw packetBase t)
    (fun i => ⟨((V.teamPairs R raw t).get i).1,rfl⟩) D pub read

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeOpenSuffix
section
/-! # Physical cube operands across the four instructions following ownership

The padding test reads memory without changing it. The host scatter writes
only its owned cable intervals. The stable bundle directory writes ranges and
bundle rows. The control producer writes the four- and six-word owned tables
and frame word 90. These actual images leave the cube operands available
before the subsequent private report preparation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.OpenSuffix

open VPVNP.BurstRAM RoutingISA BorderVNP.Cube Packing

/-- The four fixed instructions following the completed native vertex scan. -/
def code : Code := .block [Padding.verify,HostScatter.program,BundleDirectory.program,CellControlRows.program]

/-- Actual marker-sorted bundle groups and the true tables addressed by the suffix. -/
structure Inputs where
  /-- The stable producer's input and output addresses. -/
  bundles : BundleDirectory.Layout
  /-- Original six-word headers in each cell's sorted order. -/
  groups : ℕ → List BottomReports.BundleHeader
  /-- Width of the physical sorted array. -/
  sortWidth : ℕ
  /-- Addresses of the six-word and four-word per-owned-cell control rows. -/
  control : CellControlRows.Layout

variable {w : ℕ} (H : Inputs) (base : ℕ) (initial : ℕ → ℕ)

/-- The real cable copy into the endpoint cells, after the read-only padding test. -/
def hostImage :=
  let host := HostScatter.Layout.fromFrame base initial
  host.prefix initial host.count

/-- The marker-free bundle table and range stores occur after the cable copies. -/
def Inputs.bundleImage := H.bundles.image H.groups (hostImage base initial) H.bundles.cells

/-- Final image includes the common owned-cell count published in frame word 90. -/
def Inputs.image := H.control.published (H.bundleImage base initial)

/-- Numerical and physical input premises of the four native subroutines, using
the actual preceding writer's image at each boundary. -/
structure Ready (w : ℕ) : Prop where
  paddingHeader : Padding.HeaderFits w base initial
  padding : (Padding.Layout.fromFrame base initial).Fits w initial
  host : (HostScatter.Layout.fromFrame base initial).Fits w initial
  frameRoom : base+94 < 2^w
  headerRoom : initial (base+63)+8 < 2^w
  bundleLoaded : H.bundles.loaded base (hostImage base initial)
  bundleFit : H.bundles.Fits w H.sortWidth
  sections : H.bundles.Sections H.groups H.sortWidth (hostImage base initial)
  total : BundleDirectory.«prefix» H.groups H.bundles.cells=H.bundles.bundles
  controlBase : H.control.frame=base
  fields : H.control.Fields (H.bundleImage base initial)
  controls : H.control.Room w

/-- Chronological bound on this suffix, charging the true local widths and group counts. -/
def Inputs.cost :=
  let p := Padding.Layout.fromFrame base initial
  let h := HostScatter.Layout.fromFrame base initial
  p.budget initial + (68+82*h.count+22*h.incident initial +
    (BundleDirectory.setup.slots+16*H.bundles.cells+30*H.bundles.bundles+1 +
      (CellControlRows.setup.slots+H.control.cells*(CellControlRows.body.slots+1)+1+CellControlRows.finish.slots)))

variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {mem : Memory w}

/-- The four actual programs return exactly when the checked padding is valid,
and every successful chronology produces the same computed word image. -/
theorem run (ready : Ready H (pub 0).val (readings mem) w) :
    TestRun pub mac code s mem (H.cost (pub 0).val (readings mem))
      ((Padding.Layout.fromFrame (pub 0).val (readings mem)).Valid (readings mem))
      (fun z => z.mem=H.image (pub 0).val (readings mem)) := by
  let init := readings mem
  let pos := (pub 0).val
  let host := HostScatter.Layout.fromFrame pos init
  let bound := 68+82*host.count+22*host.incident init
  let bundleCost := BundleDirectory.setup.slots+16*H.bundles.cells+30*H.bundles.bundles+1
  let ctlCost := CellControlRows.setup.slots+H.control.cells*(CellControlRows.body.slots+1)+1+CellControlRows.finish.slots
  let write (t : Bank w) (mt : Memory w) (eq : readings mt=H.bundleImage pos init) :
      BoundedRun pub mac CellControlRows.program t mt ctlCost (fun z => z.mem=H.image pos init) := by
    have r := CellControlRows.program_run pub mac t mt H.control ready.controlBase.symm (eq ▸ ready.fields) ready.controls
    exact r.mono le_rfl (fun _ hz => hz.trans (congrArg H.control.published eq))
  have next (t : Bank w) (mt : Memory w) (eq : readings mt=hostImage pos init) :
      BoundedRun pub mac (.seq BundleDirectory.program CellControlRows.program) t mt (bundleCost+ctlCost)
        (fun z => z.mem=H.image pos init) := by
    have r := BundleDirectory.program_runs pub mac t mt H.bundles H.groups (eq ▸ ready.bundleLoaded)
      ready.bundleFit (eq ▸ ready.sections) ready.total
    exact r.seq (fun u mu he => write u mu (he.trans (congrArg (fun x => H.bundles.image H.groups x H.bundles.cells) eq)))
  have cable (t : Bank w) (mt : Memory w) (eq : readings mt=init) :
      BoundedRun pub mac (.seq HostScatter.program (.seq BundleDirectory.program CellControlRows.program)) t mt
        (bound+(bundleCost+ctlCost)) (fun z => z.mem=H.image pos init) := by
    have r := HostScatter.run_fromFrame pub mac t mt (eq ▸ ready.host) ready.frameRoom (eq ▸ ready.headerRoom)
    rw [eq] at r
    exact r.seq (fun u mu he => next u mu he.2.2)
  have pad := Padding.test_verify pub mac s mem pos rfl ready.paddingHeader ready.padding
  apply (pad.seq (fun t mt h => (cable t mt h).asTest (by decide))).mono le_rfl (by simp only [and_true,pos]) (fun _ h => h)

/-- An address outside the actual host-cable intervals, both bundle tables and
both control tables plus the published count survives the entire suffix. -/
theorem image_outside (a : ℕ)
    (cables : let h := HostScatter.Layout.fromFrame base initial
      ∀ i < h.count, ∀ side, h.Owned initial i side → a < h.dest initial i side ∨ h.dest initial i side+h.width initial i ≤ a)
    (ranges : a < H.bundles.ranges ∨ H.bundles.ranges+2*H.bundles.cells ≤ a)
    (rows : a < H.bundles.output ∨ H.bundles.output+6*BundleDirectory.«prefix» H.groups H.bundles.cells ≤ a)
    (ctrl : ¬H.control.outputs a) : H.image base initial a=initial a := by
  have count : a≠H.control.frame+90 := fun eq => ctrl (.inr (.inr eq))
  rw [Inputs.image,CellControlRows.Layout.published,Function.update_of_ne count,CellControlRows.image_outside H.control _ le_rfl ctrl,
    Inputs.bundleImage,H.bundles.image_outside H.groups _ H.bundles.cells a ranges rows]
  exact HostScatter.Layout.prefix_outside _ _ _ _ cables

/-- The four actual output arrays of the bundle and control producers begin
at or above the end of the immutable cube deck. -/
structure AfterDeck (deckEnd : ℕ) : Prop where
  ranges : deckEnd ≤ H.bundles.ranges
  bundles : deckEnd ≤ H.bundles.output
  four : deckEnd ≤ H.control.four
  six : deckEnd ≤ H.control.six

/-- The length-only report and task allocation places these four arrays after
the installed cube deck, for all possible reached local lengths. -/
theorem afterDeck_of_allocation {deckEnd : ℕ} (a : DiagonalTallyAllocation.BeforeTasks)
    (allocated : deckEnd ≤ a.start) (range : H.bundles.ranges=a.ranges) (bundle : H.bundles.output=a.bundleTable)
    (four : H.control.four=a.four) (six : H.control.six=a.six) : AfterDeck H deckEnd := by
  constructor
  all_goals
    simp only [range,bundle,four,six,DiagonalTallyAllocation.BeforeTasks.bundleTable,
    DiagonalTallyAllocation.BeforeTasks.ranges,DiagonalTallyAllocation.BeforeTasks.six,
    DiagonalTallyAllocation.BeforeTasks.four,DiagonalTallyAllocation.BeforeTasks.merged,
    DiagonalTallyAllocation.BeforeTasks.counters,DiagonalTallyAllocation.BeforeTasks.supplement,
    DiagonalTallyAllocation.BeforeTasks.tailWidths]
    omega

variable {F : Type*} [Fintype F] {n b h K d : ℕ}
variable (P : CubePacket.Inputs n b h K d F) (a : CubeArena.Layout) (deckEnd : ℕ)

omit [Fintype F] in
/-- Every genuine returning path of the four-stage suffix preserves the cube's
actual addressed words. The host writes only inside its assigned receiving cells.
The two row producers write above the deck and publish only frame word 90. -/
theorem cube_words (ready : Ready H (pub 0).val (readings mem) w)
    {es t mt} (returned : Runs pub mac code s mem es t mt)
    (low : (pub 0).val+112 ≤ a.header.packetBase) (past : a.stop ≤ deckEnd)
    (location : ∀ x, CubePacket.ReadAt P pub x →
      (∃ j ∈ CubePacket.frameWords, x=(pub 0).val+j) ∨
        (a.header.packetBase ≤ x ∧ x<a.cellBank) ∨ (a.stop ≤ x ∧ x<deckEnd))
    (hostDest : let host := HostScatter.Layout.fromFrame (pub 0).val (readings mem)
      ∀ i < host.count, ∀ side, host.Owned (readings mem) i side →
        a.cellBank ≤ host.dest (readings mem) i side ∧ host.dest (readings mem) i side+host.width (readings mem) i ≤ a.stop)
    (allocated : AfterDeck H deckEnd) : ∀ x, CubePacket.ReadAt P pub x → mt x=mem x := by
  have image : readings mt = H.image (pub 0).val (readings mem) := ((run H ready).sound returned).2
  have first : a.header.packetBase ≤ a.cellBank := by
    have p : a.header.packetBase ≤ a.packetEnd := Nat.le_add_right ..
    have row := a.separated
    have last : a.pairBase ≤ a.cellBank := Nat.le_add_right ..
    omega
  have cellsEnd : a.cellBank ≤ a.stop := Nat.le_add_right ..
  intro x hx
  have marked := location x hx
  have whereAt : (x<a.cellBank ∨ a.stop ≤ x) ∧ x<deckEnd ∧ x ≠ (pub 0).val+90 := by
    rcases marked with ⟨j,hj,rfl⟩ | ⟨lo,hi⟩ | ⟨lo,hi⟩
    · simp [CubePacket.frameWords] at hj; omega
    · omega
    · omega
  apply Fin.ext
  change readings mt x = readings mem x
  rw [image]
  apply image_outside H (pub 0).val (readings mem) x
  · dsimp only
    intro i hi side own
    obtain ⟨start,endAt⟩ := hostDest i hi side own
    rcases whereAt.1 with lt|le
    · exact .inl (lt.trans_le start)
    · exact .inr (endAt.trans le)
  · exact .inl (whereAt.2.1.trans_le allocated.ranges)
  · exact .inl (whereAt.2.1.trans_le allocated.bundles)
  · have four := allocated.four
    have six := allocated.six
    have eq := ready.controlBase
    simp only [CellControlRows.Layout.outputs,eq]
    omega

/-- The lookup precondition produced by the genuine owned-group return still
holds after padding, cable scatter, stable bundle compaction and cell controls. -/
theorem preserve (original : CubePacket.Prepared P pub mem) (ready : Ready H (pub 0).val (readings mem) w)
    {es t mt} (returned : Runs pub mac code s mem es t mt)
    (low : (pub 0).val+112 ≤ a.header.packetBase) (past : a.stop ≤ deckEnd)
    (location : ∀ x, CubePacket.ReadAt P pub x →
      (∃ j ∈ CubePacket.frameWords, x=(pub 0).val+j) ∨
        (a.header.packetBase ≤ x ∧ x<a.cellBank) ∨ (a.stop ≤ x ∧ x<deckEnd))
    (hostDest : let host := HostScatter.Layout.fromFrame (pub 0).val (readings mem)
      ∀ i < host.count, ∀ side, host.Owned (readings mem) i side →
        a.cellBank ≤ host.dest (readings mem) i side ∧ host.dest (readings mem) i side+host.width (readings mem) i ≤ a.stop)
    (allocated : AfterDeck H deckEnd) : CubePacket.Prepared P pub mt :=
  original.transfer P (cube_words H P a deckEnd ready returned low past location hostDest allocated)

end FiniteEvaluator.OpenSuffix

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeHostScatterPhysicalReadback
section
/-! # Genuine crossing words after the four native control producers

The endpoint owner's scatter starts from its recovered physical banks.
The subsequent compact directory and control-row writes preserve this
absolute destination inside the cell's supplied block.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open Physical NativeIntervals HostAddress Crossing Tally VPVNP.MotifBase
open RoutingISA VPVNP.BurstRAM FiniteEvaluator.OpenSuffix

variable {D m n d blocks b h K s : ℕ} {P : Type*} {bits : P → ℕ} {Cell Team : Type}
variable {N : Network D P bits} {cell : N.Site → Cell} {il : NativeIntervals.Layout}
variable {ord : N.CrossingEdge cell ≃ Fin m} {row : Fin m ↪o Fin il.count}
variable {cells : Cell ↪ ℕ} {label : Cell → Label (n+1) d} {hz : d^(n+1)=il.alphabet}
variable {i : Fin (n+1)} {team : Fin d → Team} {number : Team ↪ ℕ}
variable {w : ℕ} {pub : Team → Arg → Word w} {mac : Team → TeamOpcode.Macros w 8}
variable {before dir : Team → ℕ → ℕ} {initial : Team → Memory w}
variable {single : SingleSlot n d blocks (h*b) → Bool} {ends : Packet n d blocks → Ends n → Fin (h*b) → Bool}
variable (cap : ∀ u, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
  (crossWidth N cell ∘ ord.symm) u ≤ blocks*(h*b))

/-- Host layout decoded from each original team's public frame and returned ownership memory. -/
abbrev hostLayout (pub : Team → Arg → Word w) (mem : Team → Memory w) (t : Team) :=
  Layout.fromFrame (pub t 0).val (readings (mem t))

/-- The sparse row is visited at the exact owner of the chosen endpoint. Its
word after the host copy is the routed assignment's physical endpoint bit. -/
theorem crossing_after_host (e : N.CrossingEdge cell) (j : Fin (N.width e.val)) (side : Bool)
    (data : ∀ t, ResidentRows (hostLayout pub initial t) il (before t) (dir t) (readings (initial t)) n d blocks b h K s)
    (rows : ∀ t, PhysicalRows N cell il (before t) ord row cells label (productCode n d il.alphabet hz))
    (img : ∀ t, il.Image (before t) il.count (dir t))
    (teamID : ∀ t, (hostLayout pub initial t).team = number t)
    (cellOwner : ∀ t c, readings (initial t) ((hostLayout pub initial t).cells+2*cells c) = number (team (label c i)))
    (separate : ∀ t, (hostLayout pub initial t).SeparateDestinations (readings (initial t)))
    (banks : EndBanks i team (fun t => (hostLayout pub initial t).packets) (fun t => (hostLayout pub initial t).singles)
      (fun t => readings (initial t)) single ends K s) :
    let q := packedSlotEmbedding N cell ord label blocks (h*b) cap ⟨e,j⟩
    let t := endOwner i team side q.1
    let l := hostLayout pub initial t
    let mem := readings (initial t)
    l.prefix mem l.count (l.dest mem (row (ord e)).val side+j.val)=(readEnd single ends side q).toNat := by
  intro q t l mem
  let k := row (ord e)
  have col := (data t).crossing (rows t) e j
  change l.cell mem k.val false = cells (crossSrc N cell e) ∧ l.cell mem k.val true = cells (crossDst N cell e) ∧
    l.width mem k.val = N.width e.val at col
  have labelEq := (packedSlot_address N cell ord label blocks (h*b) cap e j).1
  have own : l.Owned mem k.val side := by
    refine ⟨fun eq => (Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt)) (col.2.2.symm.trans eq),?_,?_⟩
    · intro eq
      exact e.property (cells.injective (col.1.symm.trans (eq.trans col.2.1)))
    · change mem (l.cells+2*l.cell mem k.val side) = l.team
      rw [teamID t]
      cases side with
      | false =>
        rw [col.1]
        exact (cellOwner t _).trans (congrArg number (congrArg (fun p => endOwner i team false p) labelEq).symm)
      | true =>
        rw [col.2.1]
        exact (cellOwner t _).trans (congrArg number (congrArg (fun p => endOwner i team true p) labelEq).symm)
  have inRange : k.val < l.count := (data t).count.symm ▸ k.isLt
  have within : j.val < l.width mem k.val := by rw [col.2.2]; exact j.isLt
  rw [l.prefix_owned_bit (separate t) inRange le_rfl own within]
  rw [(data t).source_eq (rows t) (img t) cap e j side]
  exact banks.read q.1.1 q.1.2 q.2 side

/-- The actual successful control run preserves each word copied into the supplied
block wherever the two directory outputs and both per-owned-cell tables are disjoint. -/
theorem read_host_after_controls {p : Arg → Word w} {mac : TeamOpcode.Macros w 8} {r z : Bank w}
    {mem mz : Memory w} {es : List (TeamRAM.Event w)} (H : Inputs)
    (ready : Ready H (p 0).val (readings mem) w) (run : Runs p mac code r mem es z mz)
    (addr : ℕ) (ranges : addr < H.bundles.ranges ∨ H.bundles.ranges+2*H.bundles.cells ≤ addr)
    (bundle : addr < H.bundles.output ∨ H.bundles.output+6*Packing.BundleDirectory.«prefix» H.groups H.bundles.cells ≤ addr)
    (ctrl : ¬ H.control.outputs addr) : readings mz addr = hostImage (p 0).val (readings mem) addr := by
  have im := ((FiniteEvaluator.OpenSuffix.run H ready).sound run).2
  change readings mz = H.image (p 0).val (readings mem) at im
  rw [im,Inputs.image,CellControlRows.Layout.published,Function.update_of_ne (fun eq => ctrl (.inr (.inr eq))),
    CellControlRows.image_outside H.control _ le_rfl ctrl,Inputs.bundleImage,H.bundles.image_outside _ _ _ _ ranges bundle]

end Cube.HostScatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeTripleBoot
section
/-! # Installed finite-field cube deck followed by the genuine owned-group scan

The code first installs the entire fixed finite table beyond the true inputs
and output reservations. It then runs the native team traversal on exactly
that memory. Both directions preserve the actual lookup deck and the published
column, without a preloaded table or an assumed inter-stage transfer.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.TeamRows BorderVNP.Cube.Padding.Banks
open BorderVNP.Cube.TeamRowSources BorderVNP.Cube.Tally BorderVNP.Cube.Scatter
open VPVNP.BurstRAM RoutingISA RoutingISA.Owned
open DiagonalTallyPacketEmit (Frame)
open scoped Classical

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout} {A : Data n l.d blocks b h K s}
variable {owner : Fin l.d → ℕ} {power base stop actual claimed : ℕ} {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ}
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {original mem : Memory w}
variable (P : PhysicalSetup A owner power base stop actual claimed rows pub original)

/-- First word following every routed input, immutable source and vertex
reservation, even if an owner, powers or view array follows the vertex column. -/
def deckStart (l : TeamRowPrepare.Layout) (power n stop : ℕ) :=
  max stop (max (l.ownerBase+l.d) (max (power+n+1) (l.viewBase+l.stride*(l.d*l.d))))

private theorem stop_before : stop ≤ deckStart l power n stop := le_max_left ..

include P in
private theorem source_before (a : ℕ) (ha : a ∈ source l power n) : a < deckStart l power n stop := by
  have before : A.packetBase ≤ stop := (Nat.le_add_right ..).trans (P.allocation.orderPackets.trans
    ((Nat.le_add_right ..).trans (P.allocation.orderSingles.trans ((Nat.le_add_right ..).trans P.capacity))))
  have hi := stop_before (l:=l) (power:=power) (n:=n) (stop:=stop)
  unfold deckStart
  rcases ha with (decl|owners)|(((frame|header)|powers)|views)
  · exact (decl.2.trans_le P.allocation.declaration).trans_le (before.trans hi)
  · exact owners.2.trans_le ((le_max_left ..).trans (le_max_right ..))
  · exact (frame.2.trans_le P.allocation.frame).trans_le (before.trans hi)
  · exact (header.2.trans_le P.allocation.header).trans_le (before.trans hi)
  · exact powers.2.trans_le ((le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..)))
  · exact views.2.trans_le ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..)))

include P in
theorem setup_transfer (keep : ∀ a ∈ source l power n, mem a=original a) :
    PhysicalSetup A owner power base stop actual claimed rows pub mem := by
  obtain ⟨frame,dir,owners⟩ := P.inventory keep
  have views (a : ℕ) (ha : a ∈ Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) : mem a=original a :=
    keep a (Or.inr (Or.inr ha))
  have own (g : Fin l.d) : readings mem (l.ownerBase+g.val)=owner g := by
    simpa only [wordOwner,dite_eq_left g.isLt] using owners g.val g.isLt
  exact { P with
    seed := P.seed.transfer keep
    fields := frame
    directory := dir
    owners := own
    image := P.image.transfer keep
    selectorWords := fun p h here => (P.selectorWords p h here).congr views
    crossingWords := fun p h here => (P.crossingWords p h here).congr views }

variable {F : Type*} [Fintype F] (table : TableEntry n b h K s → F) (f : Frame)
variable (fresh : ℕ)
local notation "ptr" => CubeConstants.idBase fresh n b h K s

/-- The actual two consecutive source fragments in the finite-field branch. -/
noncomputable def installGroups : Code := .seq (CubeDeck.install table) (ownedGroups n b h K s)

include P in
/-- Every physical lookup operand of the native installer is provided by the
pointer words. Its return transfers the entire routed input setup. -/
theorem install_groups_run (r : Bank w) (mac : TeamOpcode.Macros w 8)
    (place : deckStart l power n stop ≤ fresh)
    (address : CubeConstants.arenaEnd fresh (CubeDeck.entry table)<2^w)
    (wide : CubeDeck.minimumWidth F n b h K s ≤ w)
    (fields : CubeConstants.Fields (CubeConstants.inArena f fresh n b h K s) (pub 0).val ptr (readings original)) :
    TraceRun pub mac (installGroups table) r original (choices l (wordOwner owner) (A.privateTapeAt l))
      ((CubeDeck.install table).slots+(4+(ticks l (wordOwner owner) (physicalCostAt l blocks b h K s A.axis)+11)))
      (fun _ mt => CubeDeck.At table f fresh (readings mt) ∧
        (∃ start, Readback (l := l) A owner power base stop start mt ∧ ∀ a ∈ source l power n, start a=original a)) := by
  have start := (stop_before (l := l) (power := power) (n := n) (stop := stop)).trans place
  have before : (pub 0).val+112 ≤ fresh := by
    have frame : (pub 0).val=l.frame := P.seed.frame
    have fa := P.allocation.frame
    have pack := P.allocation.orderPackets
    have single := P.allocation.orderSingles
    have vc := P.capacity
    omega
  let ready (m : Memory w) := CubeDeck.At table f fresh (readings m) ∧ ∀ a ∈ source l power n, m a=original a
  have boot : TraceRun pub mac (CubeDeck.install table) r original [] (CubeDeck.install table).slots (fun _ m => ready m) := by
    obtain ⟨xs,t,mt,run,cost,atDeck,unchanged,clean⟩ := CubeDeck.install_run table f fresh pub mac r original before address wide fields
    exact ⟨xs,t,mt,run,⟨rfl,List.flatMap_eq_nil_iff.mpr fun e he => (clean e he).1,fun e he => (clean e he).2⟩,
      cost,atDeck,fun a ha => unchanged a ((source_before P a ha).trans_le place)⟩
  change TraceRun pub mac (.seq _ _) _ _ ([]++_) _ _
  apply boot.seq
  intro t mt loaded
  have actual := setup_transfer P loaded.2
  exact (native_run actual mac t).mono le_rfl fun _ after ret =>
    ⟨ret.deck table f f fresh start loaded.1,mt,ret,loaded.2⟩

include P in
/-- The same fixed table and selected vertex list are present on every native
return of the linked two-stage program, with its genuinely recovered group
history and the real intermediate input memory. -/
theorem install_groups_sound {r t : Bank w} {es mt}
    (place : deckStart l power n stop ≤ fresh)
    (address : CubeConstants.arenaEnd fresh (CubeDeck.entry table)<2^w)
    (wide : CubeDeck.minimumWidth F n b h K s ≤ w)
    (fields : CubeConstants.Fields (CubeConstants.inArena f fresh n b h K s) (pub 0).val ptr (readings original))
    (run : Runs pub mac (installGroups table) r original es t mt) :
    CubeDeck.At table f fresh (readings mt) ∧ ∃ xs u start ys,
      es=xs++ys ∧ Runs pub mac (CubeDeck.install table) r original xs u start ∧
        Nonempty (OwnedReturnTrace pub mac l n b h K s u start ys t mt) ∧
        PublicColumn (l := l) A owner power base stop start mt ∧ ∀ a ∈ source l power n, start a=original a := by
  have startRoom := (stop_before (l := l) (power := power) (n := n) (stop := stop)).trans place
  have before : (pub 0).val+112 ≤ fresh := by
    have frame : (pub 0).val=l.frame := P.seed.frame
    have fa := P.allocation.frame
    have pack := P.allocation.orderPackets
    have single := P.allocation.orderSingles
    have vc := P.capacity
    omega
  obtain ⟨xs,u,start,ys,rfl,installed,groups⟩ := RoutingISA.CellDispatch.seq_split run
  obtain ⟨xs',u',m',boot,_,atDeck,keep,_⟩ := CubeDeck.install_run table f fresh pub mac r original before address wide fields
  have det (c : Code) (yes : c.unsigned=true) : c.deterministic=true := by induction c <;> simp_all [Code.unsigned,Code.deterministic]
  obtain ⟨rfl,rfl,rfl⟩ := installed.unique_of_deterministic (det _ (CubeConstants.install_unsigned _).1) boot
  have same (a : ℕ) (ha : a ∈ source l power n) : start a=original a := keep a ((source_before P a ha).trans_le place)
  obtain ⟨H,_,observed⟩ := native_return (setup_transfer P same) groups
  refine ⟨CubeDeck.At.preserve table f fresh atDeck f (fun a lo _ => congrArg Fin.val (observed.above a (startRoom.trans lo))),xs,u,start,ys,rfl,installed,⟨H⟩,observed,same⟩

end FiniteEvaluator.CubeTriple

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteBottomGridModel
section
/-! # Concrete finite-field bottom cells model the grouped physical grid

The initial immutable scalar directory represents the contraction of the
actual fine tables, including every original hidden wire and every field
element. Copies use independent hidden wire choices. Channel padding and
the selected external group lanes are taken from the public wide network.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.FiniteBottom

open Crossing CellAddresses Inherited BottomGridBank
open scoped BigOperators Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable {F : Type*} [Field F] [Fintype F]

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "grid" => Network.uniformGrid (Network.cellNetwork N cell position) src dst H
local notation "fineIndex" => publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID v
local notation "pad" => publicPad N cell position pack width owner channelID groupID v
local notation "slab₀" => scalarSlab (src := src) (dst := dst) (H := H) N cell position width owner v
local notation "slice₀" => scalarSlice (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v
local notation "fine₀" => scalarFine N cell position pack width owner lane aligned edgeID portID channelID groupID v
local notation "fs" => scalarFactors N cell v siteID edgeID portID
local notation "W" => wiring N cell position pack width owner lane aligned edgeID portID channelID groupID v

/-- The actual immutable bottom site with one scalar gadget factor per fine
site, followed by its fine ties and both physical padding checks. -/
noncomputable def finiteBorn (T : N.Tables F) (copies capFine : ℕ) (fit : GridBoxes.stride N cell v ≤ capFine) :
    Site :=
  BottomRepeat.bornWith G channelID groupID v copies capFine (slab₀ capFine fit).stride (fs T ++ W capFine)

local notation "birth" => finiteBorn N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v

omit [Fintype P] in
theorem slice_words (copies : ℕ) (z : Incident (BottomRepeat.wide G copies) v → Fin (copies*H) → Bool)
    (x : ∀ p : Attached (BottomRepeat.wide G copies) v, Fin (copies*width p.val) → Bool) (i : Fin copies) :
    slice₀ copies (inputWords (BottomRepeat.wide G copies) channelID groupID v z x) i =
      inputWords G channelID groupID v (fun e k => z e (finProdFinEquiv (i,k))) (fun p k => x p (finProdFinEquiv (i,k))) := by
  funext k
  obtain ⟨u,rfl⟩ := (sourceOrder G channelID groupID v).surjective k
  rcases u with ⟨e,k⟩ | ⟨p,k⟩ <;>
    simp only [scalarSlice,Equiv.symm_apply_apply,BottomRepeat.repeatInput,inputWords_wire,inputWords_port]

/-- The true repeated packed grid table, with the copies sharing each
physical incidence word and the original fine bits occupying their named group slots. -/
noncomputable abbrev repeatedTable (T : N.Tables F) (copies : ℕ) : (BottomRepeat.wide G copies).Tables F :=
  ((grid).repeatGrid copies).externalTables _ (Network.repeatLane width lane copies) owner
    (fun p => aligned p.2) ((grid).repeatTables copies (pack.tables (N.cellTables cell position T)))

local notation "table₀" => repeatedTable N cell position pack width owner lane aligned

/-- A field dictionary can contain other gadget values as long as its
allocated fine scalar codes denote the original elements. -/
theorem finiteBorn_models_of_dictionary (T : N.Tables F) (copies capFine : ℕ)
    (fit : GridBoxes.stride N cell v ≤ capFine) (values : ℕ → F)
    (lookup : ∀ a : F, values (Fintype.equivFin F a).val = a) :
    (birth T copies capFine fit).Models (BottomRepeat.wide G copies) channelID groupID v rfl
      (fieldWeight values) (table₀ T copies) := by
  intro z x
  let input := inputWords (BottomRepeat.wide G copies) channelID groupID v z x
  let t (i : Fin copies) := (grid).externalTables width lane owner aligned (pack.tables (N.cellTables cell position T))
    v (fun e k => z e (finProdFinEquiv (i,k))) (fun p k => x p (finProdFinEquiv (i,k)))
  let s := slab₀ capFine fit
  let u := fine₀ copies input
  let b (g : Fin copies → Fin (guessedSize N cell v) → Bool) := bits
    (scalarWork N cell position pack width owner lane aligned edgeID portID channelID groupID v copies capFine fit input g) input
  have hw : fieldWeight values = fun os => (os.map (fieldEntry values)).prod := funext (fieldWeight_eq_prod values)
  have hs := scalarBox_value N cell position pack width owner lane aligned edgeID portID channelID groupID v
    copies capFine fit (fs T) (fieldEntry values) (by simp [fieldEntry]) input
  have factor_eq (g : Fin copies → Fin (guessedSize N cell v) → Bool) (i : Fin copies) :
      BottomRepeat.boxProduct (fieldEntry values) (fs T) (b g) s.stride i.val =
        factor N cell v edgeID portID T (g i) (u i) :=
    scalarFactors_product N cell v siteID edgeID portID T (b g) (i.val*s.stride) i.val (g i) (u i)
      (scalarWork_fine N cell position pack width owner lane aligned edgeID portID channelID groupID v copies capFine fit input g i)
      values lookup
  have hc (i : Fin copies) : (if pad (slice₀ copies input i) then
      ∑ g, factor N cell v edgeID portID T g (u i) else 0) = t i := by
    change (if pad (slice₀ copies input i) then ∑ g, factor N cell v edgeID portID T g
      (fun k => slice₀ copies input i (fineIndex k)) else 0) = t i
    simp only [input,slice_words,t]
    exact oneCopy_entry N cell position pack width owner lane aligned edgeID portID channelID groupID v T _ _
  change (birth T copies capFine fit).value (fieldWeight values) input = _
  rw [hw]
  refine hs.trans (Eq.trans ?_ (repeated_entry N cell position pack width owner lane aligned v copies T z x))
  change (if ∀ i, pad (slice₀ copies input i) then
    ∑ g, ∏ c : Fin copies, BottomRepeat.boxProduct (fieldEntry values) (fs T) (b g) s.stride c.val else 0) = ∏ i, t i
  simp only [factor_eq]
  by_cases hp : ∀ i, pad (slice₀ copies input i)
  · rw [ite_eq_left hp,← Fintype.prod_sum (fun (i : Fin copies) g => factor N cell v edgeID portID T g (u i))]
    exact Finset.prod_congr rfl fun i _ => (ite_eq_left (hp i)).symm.trans (hc i)
  · rw [ite_eq_right hp]
    obtain ⟨i,hi⟩ := not_forall.mp hp
    exact (Finset.prod_eq_zero (Finset.mem_univ i) ((hc i).symm.trans (ite_eq_right hi))).symm

/-- Every concrete finite-field bottom site realizes its actual grid table
under the canonical finite scalar dictionary. -/
theorem finiteBorn_models (T : N.Tables F) (copies capFine : ℕ) (fit : GridBoxes.stride N cell v ≤ capFine) :
    (birth T copies capFine fit).Models (BottomRepeat.wide G copies) channelID groupID v rfl
      (fieldWeight (scalarValue F)) (table₀ T copies) :=
  finiteBorn_models_of_dictionary N cell position pack width owner lane aligned siteID edgeID portID channelID groupID
    v T copies capFine fit (scalarValue F) scalarValue_code

end Packing.FiniteBottom

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteBottomGridLocality
section
/-! # Physical locality and size of the original finite-field boxes

Each fine site is stored once in its immutable box. Its relative lanes fit
the allocated fine slab, its rows lie in the finite scalar alphabet, and its
copied observations depend only on its own site's bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.FiniteBottom

open Crossing CellAddresses Inherited BottomGridBank
open scoped BigOperators Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable {F : Type*} [Field F] [Fintype F]

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner

omit [Fintype C] [Field F] in
/-- Every retained fine site contributes exactly one stored scalar factor,
independently of the number of copies in the public bundle. -/
theorem scalarFactors_length (T : N.Tables F) :
    (scalarFactors N cell v siteID edgeID portID T).length = Fintype.card {z : N.Site // cell z = v} := by
  simp [scalarFactors]

omit [Fintype C] [Field F] in
/-- A fine site of degree at most three stores at most three physical lane
addresses and eight genuine scalar codes, each inside the field alphabet. -/
theorem scalarFactor_size (T : N.Tables F) (z : {i : N.Site // cell i = v})
    (h : Fintype.card (FieldDirectory.Lane N z.val) ≤ 3) :
    (scalarAddresses N cell v edgeID portID z).length ≤ 3 ∧
      (FieldDirectory.rowIds N T z.val).length ≤ 8 ∧
      ∀ j ∈ FieldDirectory.rowIds N T z.val, j < Fintype.card F := by
  refine ⟨by simpa [scalarAddresses] using h,(FieldDirectory.literal_size N T z.val h).2,?_⟩
  intro j hj
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hj
  exact (Fintype.equivFin F (FieldDirectory.row N T z.val k.val)).isLt

omit [Fintype C] [Field F] in
/-- Each scalar gadget reads only an allocated lane of its own fine site. -/
theorem scalarFactors_within (T : N.Tables F) (stride : ℕ) (h : GridBoxes.stride N cell v ≤ stride) :
    ∀ f ∈ scalarFactors N cell v siteID edgeID portID T, BottomRepeat.FactorWithin stride f := by
  intro f hf
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hf
  intro k hk
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hk
  exact (GridBoxes.lane N cell v edgeID portID z ((Fintype.equivFin _).symm i)).isLt.trans_le h

omit [Field F] in
/-- The initial concrete finite-field site is local for every copy count and
every fine capacity fitting the original hidden and supplied wires. -/
theorem finiteBorn_local (T : N.Tables F) (copies capFine : ℕ) (fit : GridBoxes.stride N cell v ≤ capFine) :
    (finiteBorn N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v
      T copies capFine fit).Local := by
  apply BottomRepeat.bornWith_local
  · exact le_rfl
  · rw [List.forall_mem_append]
    exact ⟨scalarFactors_within N cell siteID edgeID portID v T _ (fit.trans (Nat.le_add_right _ _)),
      wiring_within N cell position pack width owner lane aligned edgeID portID channelID groupID v capFine fit⟩

end Packing.FiniteBottom

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomWeightedValue
section
/-! # Ordinary guard value of the weighted original site

Before a final cell checks externally named uses, each private report is
already forced by its selected fine wire. Reindexing the private work sum
therefore counts each passing fine assignment once. All observations in
this immutable box have the positive sign and carry no gadget position.
-/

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
variable (rules : ∀ w : {u : N.Site // cell u = v}, Rule N w.val)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "fs" => GridBoxes.factors N cell v siteID edgeID portID rules
local notation "W" => wiring N cell position pack width owner lane aligned edgeID portID channelID groupID v
local notation "s₀" => slab (H := H) (src := src) (dst := dst) N cell position width owner siteID edgeID portID v rules
local notation "birth" => born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
local notation "box₀" => stored N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
local notation "idx" => publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID v
local notation "slice₀" => scalarSlice (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v
local notation "fine₀" => scalarFine N cell position pack width owner lane aligned edgeID portID channelID groupID v
local notation "pad" => publicPad N cell position pack width owner channelID groupID v

private def HeadChecks (s : Slab) (read : ℕ → Bool) (u : Fin s.supplied → Bool) (x : Fin s.incoming → Bool) : Prop :=
  (∀ j : Fin s.supplied, read (s.guessed+j.val) = u j) ∧
  (∀ j < s.capFine-(s.guessed+s.supplied), read (s.guessed+s.supplied+j) = false) ∧
  ∀ j : Fin s.incoming, read (s.capFine+j.val) = x j

private theorem heads (copies capFine capReport : ℕ)
    (hf : GridBoxes.stride N cell v ≤ capFine) (hc : Fintype.card {u : N.Site // cell u = v} ≤ capReport)
    (input : Fin (incoming (BottomRepeat.wide G copies) v) → Bool) (work : Fin (copies*(s₀ capFine capReport hf hc).stride) → Bool)
    (boxes : List (List Factor)) :
    let s := s₀ capFine capReport hf hc
    let bank := bits work input
    ((∀ r ∈ BottomRepeat.ties G channelID groupID v copies capFine s.stride, r.Valid boxes bank) ∧
      ∀ i : Fin copies, ∀ f ∈ W capFine, (f.observe bank (i.val*s.stride) i.val).isSome = true) ↔
    (∀ i : Fin copies, HeadChecks s (fun j => bank (i.val*s.stride+j)) (fine₀ copies input i) (slice₀ copies input i)) ∧
      ∀ i, pad (slice₀ copies input i) := by
  intro s bank
  have sc : s.capFine = capFine := rfl
  let x := slice₀ copies input
  let qAddr := channelAddress (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v capFine
  have hx : copyInput (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v
      copies s.stride bank = x := by funext i k; apply bits_right
  rw [public_ties_iff (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v, hx]
  let bound (i : Fin copies) := ∀ j : Fin (incoming G v), bank (i.val*s.stride+capFine+j.val) = x i j
  have row (i : Fin copies) (t : bound i) :
      (∀ f ∈ W capFine, (f.observe bank (i.val*s.stride) i.val).isSome = true) ↔
      HeadChecks s (fun j => bank (i.val*s.stride+j)) (fine₀ copies input i) (x i) ∧ pad (x i) := by
    simp only [wiring,List.forall_mem_append]
    rw [← List.all_eq_true, fineTies_pass,← List.all_eq_true, fineZeros_pass,← List.all_eq_true]
    have p := GridPadding.factors_pass pack v qAddr
      (fun q k => x i (sourceOrder G channelID groupID v (.inl ⟨q,k⟩))) bank (i.val*s.stride) i.val
      (fun l => by simpa only [qAddr,channelAddress,Nat.add_assoc] using t (sourceOrder G channelID groupID v (.inl ⟨l.1,l.2⟩)))
    rw [p]
    constructor
    · rintro ⟨⟨ft,fz⟩,pd⟩
      refine ⟨⟨fun j => (ft j).trans ?_,fz,fun j => ?_⟩,pd⟩
      · simpa only [scalarFine,Nat.add_assoc] using t (idx j)
      · simpa only [sc,Nat.add_assoc] using t j
    · rintro ⟨⟨ft,fz,_⟩,pd⟩
      refine ⟨⟨fun j => (ft j).trans ?_,fz⟩,pd⟩
      simpa only [scalarFine,Nat.add_assoc] using (t (idx j)).symm
  constructor
  · rintro ⟨hp,hw⟩
    exact ⟨fun i => ((row i (hp i)).mp (hw i)).1,fun i => ((row i (hp i)).mp (hw i)).2⟩
  · rintro ⟨hs,hp⟩
    have hb (i : Fin copies) : bound i := by
      intro j
      simpa only [sc,Nat.add_assoc] using (hs i).2.2 j
    exact ⟨hb,fun i => (row i (hb i)).mpr ⟨hs i,hp i⟩⟩

/-- Ordinary gate checks in a single copy on its original fine wire bank.
The weighted unary locations have already determined their private report. -/
noncomputable def finePass (g : Fin (guessedSize N cell v) → Bool) (u : Fin (suppliedSize N cell v) → Bool) : Prop :=
  ∀ w, (rules w).base (fun l => copyBits N cell v g u (GridBoxes.lane N cell v edgeID portID w l)) = true


/-- Each weighted vertex's actual selected bit, read on the same fine hidden
wire assignment used by every ordinary Boolean guard. -/
noncomputable def selectedUses (g : Fin (guessedSize N cell v) → Bool) (u : Fin (suppliedSize N cell v) → Bool)
    (j : Fin (count fs)) : Bool :=
  copyBits N cell v g u (selectedWire N cell v siteID edgeID portID rules j)

local notation "select₀" => selectedUses N cell siteID edgeID portID v rules
local notation "pass₀" => finePass N cell edgeID portID v rules

/-- The unsupplemented native birth site already forces every real report bit
and every padding bit. Its only independent choices are the original fine
wire guesses passing the ordinary Boolean guards. -/
theorem weighted_acceptance (copies capFine capReport : ℕ)
    (hf : GridBoxes.stride N cell v ≤ capFine) (hc : Fintype.card {u : N.Site // cell u = v} ≤ capReport)
    (input : Fin (incoming (BottomRepeat.wide G copies) v) → Bool)
    (work : Fin (copies*(s₀ capFine capReport hf hc).stride) → Bool) :
    let s := s₀ capFine capReport hf hc
    let u := fine₀ copies input
    let x := slice₀ copies input
    let uses := fun (g : Fin copies → Fin s.guessed → Bool) (i : Fin copies) => select₀ (g i) (u i)
    ((birth copies capFine capReport).observe (bits work input)).isSome = true ↔
      s.DynamicChecks copies u x uses work ∧ (∀ i, pad (x i)) ∧
        ∀ i, pass₀ (s.decodeWork copies work i) (u i) := by
  intro s u x uses
  let bank := bits work input
  let g := s.decodeWork copies work
  let box := box₀ capFine capReport
  let row (f : Factor) (i : Fin copies) := (f.observe bank (i.val*s.stride) i.val).isSome = true
  let ties := ∀ r ∈ BottomRepeat.ties G channelID groupID v copies capFine s.stride, r.Valid [box] bank
  let wire := ∀ (i : Fin copies) f, f ∈ W capFine → row f i
  let staged (i : Fin copies) := ∀ f ∈ stage s.orig fs, row f i
  let zero (i : Fin copies) := ∀ f ∈ reportZeros s.orig s.used capReport, row f i
  have actual : ((birth copies capFine capReport).observe bank).isSome = true ↔
      (ties ∧ wire) ∧ ∀ i, staged i ∧ zero i := by
    have h := BottomRepeat.bornWith_accepts G channelID groupID v copies capFine s.stride box bank
    apply h.trans
    have hmem (i : Fin copies) : (∀ f ∈ box, row f i) ↔
        (staged i ∧ ∀ f ∈ W capFine, row f i) ∧ zero i := by
      simp only [box,stored,List.forall_mem_append]
      rfl
    constructor
    · rintro ⟨ht,hb⟩
      have h₁ (i : Fin copies) := (hmem i).mp (hb i i.isLt)
      exact ⟨⟨ht,fun i => (h₁ i).1.2⟩,fun i => ⟨(h₁ i).1.1,(h₁ i).2⟩⟩
    · rintro ⟨⟨ht,hw⟩,hrest⟩
      exact ⟨ht,fun i hi => (hmem ⟨i,hi⟩).mpr ⟨⟨(hrest ⟨i,hi⟩).1,hw ⟨i,hi⟩⟩,(hrest ⟨i,hi⟩).2⟩⟩
  have hh := heads N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
    copies capFine capReport hf hc input work [box]
  have selected (i : Fin copies) (head : HeadChecks s (fun j => bank (i.val*s.stride+j)) (u i) (x i)) :
      staged i ↔ pass₀ (g i) (u i) ∧
        ∀ j : Fin s.used, bank (i.val*s.stride+(s.orig+j.val)) = uses g i j := by
    have fineRead (k : Fin (GridBoxes.stride N cell v)) :
        bank (i.val*s.stride+k.val) = copyBits N cell v (g i) (u i) k :=
      s.readFine copies work input i (u i) head.1 k
    have h := stage_pass bank (i.val*s.stride) i.val s.orig fs
    refine h.trans (and_congr ?_ ?_)
    · refine (ordinary_grid N cell v siteID edgeID portID rules bank (i.val*s.stride) i.val).trans ?_
      simp only [finePass,fineRead]
    · apply forall_congr'
      intro j
      have w := fineRead (selectedWire N cell v siteID edgeID portID rules j)
      change (bank (i.val*s.stride+s.orig+j.val) = bank (i.val*s.stride+(selectedWire N cell v siteID edgeID portID rules j).val)) ↔ _
      rw [Nat.add_assoc,w]
      rfl
  have ziff (i : Fin copies) : zero i ↔ ∀ j < s.capReport-s.used,
      bank (i.val*s.stride+(s.orig+s.used+j)) = false := by
    change (∀ f ∈ reportZeros s.orig s.used s.capReport, (f.observe bank (i.val*s.stride) i.val).isSome = true) ↔ _
    rw [← List.all_eq_true,reportZeros_pass]
  have chk := s.workChecks_bits copies u x work input (uses g)
  constructor
  · intro ha
    obtain ⟨wiring,hrows⟩ := actual.mp ha
    obtain ⟨head,hpad⟩ := hh.mp wiring
    have sel (i : Fin copies) := (selected i (head i)).mp (hrows i).1
    refine ⟨chk.mpr ?_,hpad,fun i => (sel i).1⟩
    intro i
    exact ⟨(head i).1,(head i).2.1,(head i).2.2,(sel i).2,(ziff i).mp (hrows i).2⟩
  · rintro ⟨good,hpad,passing⟩
    have ok := chk.mp good
    have head (i : Fin copies) : HeadChecks s (fun j => bank (i.val*s.stride+j)) (u i) (x i) :=
      ⟨(ok i).1,(ok i).2.1,(ok i).2.2.1⟩
    exact actual.mpr ⟨hh.mpr ⟨head,hpad⟩,fun i =>
      ⟨(selected i (head i)).mpr ⟨passing i,(ok i).2.2.2.1⟩,(ziff i).mpr (ok i).2.2.2.2⟩⟩


private theorem mapM_constant {α β : Type*} (xs : List α) (f : α → Option β) (b : β)
    (h : ∀ x ∈ xs, f x = some b) : xs.mapM f = some (List.replicate xs.length b) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨ha,ht⟩ := List.forall_mem_cons.mp h
    simp only [List.mapM_cons,ha,ih ht,Option.pure_def,Option.bind_eq_bind,Option.bind_some,
      List.length_cons,List.replicate_succ]

/-- All observations of a passing original box are the same positive untagged
read, one for each of its real private factor occurrences. -/
theorem weighted_observations (copies capFine capReport : ℕ) (bank : ℕ → Bool)
    (passing : ((birth copies capFine capReport).observe bank).isSome = true) :
    (birth copies capFine capReport).observe bank =
      some (List.replicate (copies*(box₀ capFine capReport).length) (false,none)) := by
  let sz := bottomStride (capFine+incoming G v) capReport
  let box := box₀ capFine capReport
  let state := BottomRepeat.bornWith G channelID groupID v copies capFine sz box
  change state.observe bank = _
  obtain ⟨ht,hf⟩ := (BottomRepeat.bornWith_accepts G channelID groupID v copies capFine sz box bank).mp passing
  rw [Site.observe,ite_eq_left ((BottomRepeat.bornWith_rows_valid G channelID groupID v copies capFine sz box bank).mpr ht),
    Directory.observations,BottomRepeat.bornWith_occurrences]
  rw [mapM_constant _ _ (false,none)]
  · simp [List.length_flatMap,box]
  · intro o ho
    obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp ho
    obtain ⟨f,hmem,rfl⟩ := List.mem_map.mp hm
    have ok := hf i (List.mem_range.mp hi) f hmem
    obtain ⟨ws,rs,rfl⟩ := stored_truth N cell position pack width owner lane aligned siteID edgeID portID
      channelID groupID v rules capFine capReport f hmem
    change (Factor.truth ws rs).observe bank (i*sz) i = some (false,none)
    unfold Factor.observe at ok ⊢
    split <;> simp_all

/-- The field-valued local table of the unlinked weighted source site sums each
passing tuple of original fine wires once. The report bits are included in the
physical sum and eliminated by their checked bijection. -/
theorem weighted_value {K : Type*} [Field K] (values : ℕ → K) (copies capFine capReport : ℕ)
    (hf : GridBoxes.stride N cell v ≤ capFine) (hc : Fintype.card {u : N.Site // cell u = v} ≤ capReport)
    (input : Fin (incoming (BottomRepeat.wide G copies) v) → Bool) :
    (birth copies capFine capReport).value (fieldWeight values) input =
      if ∀ i, pad (slice₀ copies input i) then ∑ g : Fin copies → Fin (guessedSize N cell v) → Bool,
        ∏ i : Fin copies, if pass₀ (g i) (fine₀ copies input i) then (1:K) else 0 else 0 := by
  let s := s₀ capFine capReport hf hc
  let u := fine₀ copies input
  let x := slice₀ copies input
  let uses (g : Fin copies → Fin s.guessed → Bool) (i : Fin copies) := select₀ (g i) (u i)
  let valid := s.DynamicChecks copies u x uses
  let pass (g : Fin copies → Fin s.guessed → Bool) := ∀ i, pass₀ (g i) (u i)
  let state := birth copies capFine capReport
  have point (work : Fin (copies*s.stride) → Bool) :
      (state.observe (bits work input)).elim 0 (fieldWeight values) =
        if valid work ∧ (∀ i, pad (x i)) ∧ pass (s.decodeWork copies work) then 1 else 0 := by
    have h := weighted_acceptance N cell position pack width owner lane aligned siteID edgeID portID
      channelID groupID v rules copies capFine capReport hf hc input work
    by_cases p : (state.observe (bits work input)).isSome = true
    · rw [ite_eq_left (h.mp p),weighted_observations N cell position pack width owner lane aligned siteID edgeID portID
        channelID groupID v rules copies capFine capReport (bits work input) p]
      simp [fieldWeight_eq_prod,fieldEntry]
    · rw [ite_eq_right (fun q => p (h.mpr q))]
      cases e : state.observe (bits work input) with
      | none => rfl
      | some => simp [e] at p
  change (∑ work : Fin (copies*s.stride) → Bool, (state.observe (bits work input)).elim 0 (fieldWeight values)) = _
  simp_rw [point]
  by_cases hp : ∀ i, pad (x i)
  · rw [ite_eq_left hp]
    let read (work : Fin (copies*s.stride) → Bool) : K := if pass (s.decodeWork copies work) then 1 else 0
    have sep (work : Fin (copies*s.stride) → Bool) :
        (if valid work ∧ (∀ i, pad (x i)) ∧ pass (s.decodeWork copies work) then (1:K) else 0) =
        if valid work then read work else 0 := by by_cases hh : valid work <;> simp [hh,hp,read]
    simp_rw [sep]
    rw [← Finset.sum_filter,Finset.sum_subtype (p := valid) _ (fun _ => by simp) read]
    rw [← (s.dynamicGuessEquiv copies u x uses).sum_comp (fun w => read w.val)]
    apply Finset.sum_congr rfl
    intro g _
    change (if pass (s.decodeWork copies ((s.checkedGuessEquiv copies u x (uses g) g).val)) then (1:K) else 0) = _
    refine (congrArg (fun y => if pass y then (1:K) else 0) (s.decode_checked copies u x (uses g) g)).trans ?_
    rw [Fintype.prod_boole]
    by_cases hg : pass g <;> simp only [pass,u] at hg ⊢ <;> simp [hg]
  · rw [ite_eq_right hp]
    simp [hp]

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.W0017
section


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorPublicPhase
section
/-! # Shared geometry and scalar packet preparation of the finite-field evaluator

The positive branch resolves the original pins and public adaptive profile,
chooses the packet grouping, and performs real two-hop transmission. Each
team then installs the finite scalar words, checks its own selected packet
and singleton rows, and scatters the delivered ends into the owned host cells.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA BorderVNP.Cube BorderVNP.Cube.Tally


variable {n b h K s : ℕ} {F : Type*} [Fintype F]

/-- Resolve the checked profile and pins, schedule the selected groups, and
perform actual shared, padded, and relayed bit transfers. -/
def publicPhase (n K h : ℕ) : Code := .block [
  preparePins, Evaluator.epochPlacement, Packing.Directory.ISA.program,
  Evaluator.scheduleGroups n (selectorWidth n K h), Evaluator.route]

/-- Real instructions from the completed transfers to the physical task
directory, with one fixed scalar lookup word per cube table position. -/
noncomputable def openCells (table : TableEntry n b h K s → F) : Code := .block [
  CubeConstants.install (fun e => CubeWord.encode (table e)), TeamRows.ownedGroups n b h K s,
  Padding.verify, HostScatter.program, Packing.BundleDirectory.program, CellControlRows.program]

/-- The public stages return to the next instruction in the enclosing finite evaluator. -/
theorem publicPhase_returns (n K h : ℕ) : (publicPhase n K h).withoutAccept = true := by
  simp only [publicPhase,Evaluator.epochPlacement,Evaluator.scheduleGroups,Evaluator.route,Code.block,Code.withoutAccept,
    OAI.Computability.BorderVNP.RoutingISA.Evaluator.header_returns,
    show preparePins.withoutAccept=true by decide,show GeometryAdvice.reconstruct.withoutAccept=true by decide,
    show PrivatePlacement.program.withoutAccept=true by decide,show Packing.Directory.ISA.program.withoutAccept=true by decide,
    show LabelIndex.directoryProgram.withoutAccept=true by decide,show NativeIntervals.prepare.withoutAccept=true by decide,
    show CubePowers.install.withoutAccept=true by decide,show HeaderDecode.program.withoutAccept=true by decide,
    show CubeLengths.minimum.withoutAccept=true by decide,show GroupWeights.checkedSchedule.withoutAccept=true by decide,
    show CellBanks.install.withoutAccept=true by decide,show PairDirectory.directory.withoutAccept=true by decide,
    show Transmission.DataWriter.program.withoutAccept=true by decide,show SharedRows.program.withoutAccept=true by decide,
    show scheduleTable.withoutAccept=true by decide,show checkPadding.withoutAccept=true by decide,
    show checkRelays.withoutAccept=true by decide,show transmitRanges.withoutAccept=true by decide,Bool.and_self]

/-- The cell-input producer reaches its continuation even for a zero-valued
scalar at an otherwise valid cube table position. -/
theorem openCells_returns (table : TableEntry n b h K s → F) : (openCells table).withoutAccept = true := by
  simp only [openCells,Code.block,Code.withoutAccept,(CubeConstants.install_unsigned _).2,TeamRows.ownedGroups_returns,
    show Padding.verify.withoutAccept=true by decide,show HostScatter.program.withoutAccept=true by decide,
    show Packing.BundleDirectory.program.withoutAccept=true by decide,show CellControlRows.program.withoutAccept=true by decide,
    Bool.and_self]

end FiniteEvaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeJointChoices
section
/-! # Unique physical assignment recovered from actual owned-group returns

With the shared selector and crossing streams fixed, all teams' genuine
chronological private words determine one assignment. Re-executing that
assignment gives precisely the observed histories, final register banks and
memories, hence the physical lookup inputs for its private demand and supply
bits. A team owning both ends of a cut still executes both directed rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.TeamRows BorderVNP.Cube.TeamRowSources
open BorderVNP.Cube.Padding.Banks BorderVNP.Cube.Scatter
open VPVNP.BurstRAM RoutingISA RoutingISA.Owned DiagonalResidueRAM

open scoped Classical

variable {w n d blocks b h K s : ℕ} {Team : Type*} [DecidableEq Team]
variable {axis : Fin (n+1)} {select : Packet n d blocks → Selector n K h} {owner : Fin d → Team}

/-- Changing private words keeps the returned public setup valid, including all
routed crossing suffixes and both incident views, provided the common rows agree. -/
theorem setup_assignment {l : TeamRowPrepare.Layout} {select : Packet n l.d blocks → Selector n K h}
    {owner : Fin l.d → Team} {f₀ f : Assignment.Choices b s select axis owner} (code : Team ↪ ℕ)
    (packet single power base stop actual claimed : ℕ) (rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ)
    (pub : Arg → Word w) (initial : Memory w)
    (P : PhysicalSetup (l := l) (Assignment.bankData f₀ packet single) (code ∘ owner) power base stop actual claimed rows pub initial)
    (shared : ((nativeWordsEquiv b s select axis owner) f).1 = ((nativeWordsEquiv b s select axis owner) f₀).1) :
    PhysicalSetup (l := l) (Assignment.bankData f packet single) (code ∘ owner) power base stop actual claimed rows pub initial := by
  let A := Assignment.bankData f packet single
  have cross (a : Assignment.Choices b s select axis owner) (p : Symbols l.d) :
      (((nativeWordsEquiv b s select axis owner) a).1 p).val =
        commonCrossings b axis p select (Assignment.supplies a) (fun z => (Assignment.bankData a packet single).value z.1.val z.2) := by
    rw [nativeWordsEquiv_shared a p]
    exact congrArg (commonCrossings b axis p select (Assignment.supplies a))
      (funext (fun z => (SingleRowData.extendSlots_apply (fun k => Assignment.lookup a (.inl k)) z).symm))
  have seed : Seed A l power pub initial := ⟨P.seed.frame,P.seed.alphabet,P.seed.axis,P.seed.selectorCount,P.seed.loaded,P.seed.labels,P.seed.singles⟩
  have alloc : Allocation A l power base stop w := ⟨P.allocation.packets,P.allocation.singles,P.allocation.orderPackets,
    P.allocation.orderSingles,P.allocation.endFit,P.allocation.frame,P.allocation.header,P.allocation.declaration,
    P.allocation.owners,P.allocation.powers,P.allocation.views⟩
  refine ⟨seed,alloc,P.fits,P.fields,P.directory,P.owners,P.capacity,P.image,P.authentic,P.checker,P.labelsFit,
    P.packetFit,P.capFit,P.afterScratch,P.checkSafe,P.selectorWords,?_⟩
  intro p high own
  have equal := (cross f p).symm.trans ((congrArg (fun words : StrictCrossWords b s select axis => (words p).val) shared).trans (cross f₀ p))
  exact equal.symm ▸ P.crossingWords p high own

/-- Use all other public layout fields supplied by the team while fixing the
two shared dimensions required by its ownership enumeration. -/
def teamLayout (layout : Team → TeamRowPrepare.Layout) (code : Team ↪ ℕ) (d : ℕ) (t : Team) :=
  {layout t with d := d, teamID := code t}

variable (code : Team ↪ ℕ) (layout : Team → TeamRowPrepare.Layout)
variable (packet single power base stop actual claimed : Team → ℕ)
variable (rows : Sym2 (Fin d) → Fin (n+1) → ℕ) (pub : Team → Arg → Word w)
variable (mac : Team → TeamOpcode.Macros w 8) (initialRegs : Team → Bank w) (initial : Team → Memory w)
variable (events : Team → List (TeamRAM.Event w)) (lastRegs : Team → Bank w) (lastMem : Team → Memory w)

/-- For fixed observed shared words, every tuple of actual returning owned-group
histories realizes exactly one distributed private assignment. All of its lookup
operands and private endpoint words occur in the actually returned memories. -/
theorem unique_assignment (observed : Assignment.Choices b s select axis owner)
    (setup : ∀ t, PhysicalSetup (l := teamLayout layout code d t) (Assignment.bankData observed (packet t) (single t))
      (code ∘ owner) (power t) (base t) (stop t) (actual t) (claimed t) rows (pub t) (initial t))
    (runs : ∀ t, Runs (pub t) (mac t) (ownedGroups n b h K s) (initialRegs t) (initial t) (events t) (lastRegs t) (lastMem t)) :
    ∃! f : Assignment.Choices b s select axis owner,
      ((nativeWordsEquiv b s select axis owner) f).1 = ((nativeWordsEquiv b s select axis owner) observed).1 ∧
        ∀ t, ((((nativeWordsEquiv b s select axis owner) f).2 t).val = (events t).flatMap TeamRAM.Event.choices) ∧
          Readback (l := teamLayout layout code d t) (Assignment.bankData f (packet t) (single t))
            (code ∘ owner) (power t) (base t) (stop t) (initial t) (lastMem t) := by
  let e := nativeWordsEquiv b s select axis owner
  let script (t : Team) := (events t).flatMap TeamRAM.Event.choices
  let length (t : Team) := (teamPrivateKeys b s select axis owner t).length
  let choices : TeamPrivateWords b s select axis owner := fun t =>
    ⟨ChoiceTape.segment (ChoiceTape.extend (script t)) 0 (length t),by simp [ChoiceTape.segment,length]⟩
  let f := e.symm ((e observed).1,choices)
  have ef : e f=((e observed).1,choices) := e.apply_symm_apply _
  have common := congrArg Prod.fst ef
  have each (t : Team) : ((e f).2 t).val=script t ∧
      Readback (l := teamLayout layout code d t) (Assignment.bankData f (packet t) (single t)) (code ∘ owner)
        (power t) (base t) (stop t) (initial t) (lastMem t) := by
    let L := teamLayout layout code d t
    let A := Assignment.bankData f (packet t) (single t)
    have geometry := setup_assignment (l := L) code (packet t) (single t) (power t) (base t) (stop t) (actual t) (claimed t)
      rows (pub t) (initial t) (setup t) common
    obtain ⟨xs,u,mu,canon,bits,_,read⟩ := native_run geometry (mac t) (initialRegs t)
    have tape := nativeWordsEquiv_teamRows code f t L rfl rfl (packet t) (single t)
    have hit := congrArg (fun z : StrictCrossWords b s select axis × TeamPrivateWords b s select axis owner => (z.2 t).val) ef
    have spelled : xs.flatMap TeamRAM.Event.choices = (choices t).val := bits.2.1.trans (tape.symm.trans hit)
    obtain ⟨rest,extra,agree⟩ := ChoiceTape.compatible (script t) (length t)
    have same := (congrArg (· ++ rest) spelled).trans agree
    obtain ⟨equal,_,terminal⟩ := unique_returns ((ownedGroups n b h K s).program_tag_native (OAI.Computability.BorderVNP.RoutingISA.Evaluator.owned_native ..)) canon (runs t) same
    exact ⟨tape.trans (bits.2.1.symm.trans (congrArg (List.flatMap TeamRAM.Event.choices) equal)),terminal ▸ read⟩
  refine ⟨f,⟨common,each⟩,?_⟩
  intro other yes
  exact e.injective (Prod.ext (yes.1.trans common.symm) (funext fun t => Subtype.ext ((yes.2 t).1.trans (each t).1.symm)))

end FiniteEvaluator.CubeTriple

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeJointDictionary
section
/-! # Equivalence between complete owned-group return tuples and private assignments

The shared row words are fixed first. The actual choices of every physical
team then determine exactly one routed assignment, and each assignment is
executed by precisely one tuple of returning native histories within the real
per-team tick bounds.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.TeamRows BorderVNP.Cube.Scatter
open VPVNP.BurstRAM RoutingISA RoutingISA.Owned DiagonalResidueRAM

open scoped Classical

variable {w n d blocks b h K s : ℕ} {Team : Type*} [DecidableEq Team]
variable {axis : Fin (n+1)} {select : Packet n d blocks → Selector n K h} {owner : Fin d → Team}

variable (code : Team ↪ ℕ) (layout : Team → TeamRowPrepare.Layout)
variable (packet single power base stop actual claimed : Team → ℕ)
variable (rows : Sym2 (Fin d) → Fin (n+1) → ℕ) (pub : Team → Arg → Word w)
variable (mac : Team → TeamOpcode.Macros w 8) (initialRegs : Team → Bank w) (initial : Team → Memory w)
variable (observed : Assignment.Choices b s select axis owner)

local notation "encoding" => nativeWordsEquiv b s select axis owner

/-- Assignment fiber for the observed common crossing suffixes. -/
abbrev Fiber := {f : Assignment.Choices b s select axis owner // (encoding f).1=(encoding observed).1}

/-- A complete tuple of actual native returns, retaining each team's
chronology, final bank and final memory. -/
abbrev Histories (n b h K s : ℕ) := (t : Team) →
  Evaluator.Returns (ownedGroups n b h K s) (pub t) (mac t) (initialRegs t) (initial t)

/-- The authenticated length-only setup and the actual common rows give the
full field-diagonal branch dictionary at the owned-group stage. Each private
assignment has its exact native tape, final lookup data and measured clock. -/
theorem assignment_dictionary
    (setup : ∀ t, PhysicalSetup (l := teamLayout layout code d t) (Assignment.bankData observed (packet t) (single t))
      (code ∘ owner) (power t) (base t) (stop t) (actual t) (claimed t) rows (pub t) (initial t)) :
    ∃ E : Fiber observed ≃ Histories pub mac initialRegs initial n b h K s, ∀ f t,
      let L := teamLayout layout code d t
      let a := Assignment.bankData f.val (packet t) (single t)
      let out := E f t
      TraceOK out.val.1 (((encoding f.val).2 t).val) out.val.1.length ∧
        traceCost out.val.1 ≤ 4+(ticks L (wordOwner (code ∘ owner)) (physicalCostAt L blocks b h K s axis)+11) ∧
        Readback (l := L) a (code ∘ owner) (power t) (base t) (stop t) (initial t) out.val.2.2 := by
  let Y := Histories pub mac initialRegs initial n b h K s
  have one (f : Fiber observed) (t : Team) :
      ∃ y : Evaluator.Returns (ownedGroups n b h K s) (pub t) (mac t) (initialRegs t) (initial t),
        let L := teamLayout layout code d t
        TraceOK y.val.1 (((encoding f.val).2 t).val) y.val.1.length ∧
          traceCost y.val.1 ≤ 4+(ticks L (wordOwner (code ∘ owner)) (physicalCostAt L blocks b h K s axis)+11) ∧
          Readback (l := L) (Assignment.bankData f.val (packet t) (single t)) (code ∘ owner) (power t) (base t) (stop t) (initial t) y.val.2.2 := by
    let L := teamLayout layout code d t
    have P := setup_assignment (l := L) code (packet t) (single t) (power t) (base t) (stop t) (actual t)
      (claimed t) rows (pub t) (initial t) (setup t) f.property
    obtain ⟨es,u,mu,run,ok,cost,read⟩ := native_run P (mac t) (initialRegs t)
    have tape := nativeWordsEquiv_teamRows code f.val t L rfl rfl (packet t) (single t)
    exact ⟨⟨(es,u,mu),run⟩,tape.symm ▸ ok,cost,read⟩
  choose send property using one
  have inj : Function.Injective send := by
    intro f g e
    apply Subtype.ext
    apply (encoding).injective
    apply Prod.ext (f.property.trans g.property.symm)
    funext t
    apply Subtype.ext
    have same := congrArg (fun z : Y => (z t).val.1.flatMap TeamRAM.Event.choices) e
    exact (property f t).1.2.1.symm.trans (same.trans (property g t).1.2.1)
  have onto : Function.Surjective send := by
    intro y
    obtain ⟨f,⟨common,scripts⟩,_⟩ := unique_assignment code layout packet single power base stop actual claimed rows pub mac
      initialRegs initial (fun t => (y t).val.1) (fun t => (y t).val.2.1) (fun t => (y t).val.2.2) observed setup (fun t => (y t).property)
    let a : Fiber observed := ⟨f,common⟩
    refine ⟨a,funext fun t => ?_⟩
    have word := (property a t).1.2.1.trans (scripts t).1
    obtain ⟨es,reg,mem⟩ := unique_returns ((ownedGroups n b h K s).program_tag_native (OAI.Computability.BorderVNP.RoutingISA.Evaluator.owned_native ..))
      (send a t).property (y t).property (congrArg (· ++ []) word)
    exact Subtype.ext (Prod.ext es (Prod.ext reg mem))
  exact ⟨Equiv.ofBijective send ⟨inj,onto⟩,property⟩

end FiniteEvaluator.CubeTriple

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeRawDictionary
section
/-! # Routed finite-field cube terms and complete native return tuples

The flat cell work, selectors and common crossing suffixes are fixed. Varying
the private packet/singleton assignment runs through exactly the true team
histories. Their addressed cube entries multiply to the factor in the opened
field path, including for zero-valued entries and empty local directories.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.Tally
open Padding.Banks FiniteEvaluator RoutingISA VPVNP.BurstRAM
open scoped Classical BigOperators

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R)

/-- Replace the distributed private fiber in the concrete raw path while
retaining the original selected tuple, observed common words and flat cell work. -/
def withPrivate (f : CubeTriple.Fiber raw.1.2) : V.Raw R := (⟨raw.1.1,f.val⟩,raw.2)

variable (layout : Fin (R+1) → TeamRowPrepare.Layout)
variable (packet single power base stop actual claimed : Fin (R+1) → ℕ)
variable (rows : Sym2 (Fin L.alphabet) → Fin (L.dimension+1) → ℕ) (pub : Fin (R+1) → Arg → Word w)
variable (mac : Fin (R+1) → TeamOpcode.Macros w 8) (initialRegs : Fin (R+1) → Bank w) (initial : Fin (R+1) → Memory w)

local notation "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "teamOwner" => V.owners R (Sigma.fst (Prod.fst raw))
local notation "number" => Fin.val ∘ teamOwner
local notation "scan" => CubeTriple.teamLayout layout (Fin.valEmbedding : Fin (R+1) ↪ ℕ) L.alphabet
local notation "enc" => nativeWordsEquiv L.bitWidth L.supply (Sigma.fst (Prod.fst raw)) axis teamOwner

/-- On the actual observed public setup the field path's private payload fiber
is in bijection with all returning owned-group histories, retaining each
physical address, incident bank word, selected cube factor, and measured bound. -/
theorem native_owned_dictionary
    (setup : ∀ t, TeamRows.PhysicalSetup (l := scan t) (V.bankData R raw (packet t) (single t)) number
      (power t) (base t) (stop t) (actual t) (claimed t) rows (pub t) (initial t)) :
    ∃ E : CubeTriple.Fiber raw.1.2 ≃ CubeTriple.Histories pub mac initialRegs initial L.dimension L.bitWidth L.copies L.alternatives L.supply,
      ∀ f, let next := V.withPrivate R raw f
        ((∀ t, let out := E f t
          let A := V.bankData R next (packet t) (single t)
          DiagonalResidueRAM.TraceOK out.val.1 (((enc f.val).2 t).val) out.val.1.length ∧
          traceCost out.val.1 ≤ 4+(TeamRows.ticks (scan t) (TeamRows.wordOwner number)
            (TeamRows.physicalCostAt (scan t) L.blocks L.bitWidth L.copies L.alternatives L.supply axis)+11) ∧
          CubeTriple.Readback (l := scan t) A number (power t) (base t) (stop t) (initial t) out.val.2.2 ∧
          ∀ j : Fin (V.teamPairs R next t).length, let z := V.teamVisit R next (packet t) t j
            z.tripleAt (readings out.val.2.2) (base t+3*j.val) ∧ VertexAt out.val.2.2 z.base z.selector z.vertex z.ends z.supply) ∧
          ∏ t : Fin (R+1), ∏ j : Fin (V.teamPairs R next t).length, V.teamEntry R next (packet t) t j =
            cubeTermWeight L.table (fun _ _ => 1) (V.read R next).2.2) := by
  obtain ⟨E,works⟩ := CubeTriple.assignment_dictionary ⟨Fin.val,Fin.val_injective⟩ layout packet single power base stop actual claimed
    rows pub mac initialRegs initial raw.1.2 setup
  refine ⟨E,fun f => ?_⟩
  let next := V.withPrivate R raw f
  refine ⟨fun t => ?_,V.team_entries R next packet⟩
  obtain ⟨trace,cost,read⟩ := works f t
  refine ⟨trace,cost,read,fun j => ?_⟩
  have tri := V.team_triples R next t (packet t) (single t) (base t) _ read.triples
  have views (x : View L.dimension L.alphabet L.blocks (L.copies*L.bitWidth)) (own : V.owners R next.1.1 (x.row axis).1=t) :
      (V.bankData R next (packet t) (single t)).Holds (E f t).val.2.2 x := by
    apply read.views x
    exact congrArg Fin.val own
  exact ⟨tri j,V.team_banks R next (packet t) (single t) _ t views j⟩

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicSelectedOperands
section
/-! # Physical old-cable operands of the same selected geometric successor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicDenseReceipt

open Cover Cover.Frame Cover.AddressCircuit Hecke Crossing Epoch Catalog StaticRows CombiningStep
open PreparedBins Framed PublicSegments PublicRelative PublicPopulation PublicParallel
open Packing DirectoryCircuit PublicDirectory BankCircuit VPVNP.VerifierNetwork ParseBatchSort
open BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m}
    {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ} (src : SourceTemplate e h H ν S)

/-- The common stage is chosen using only the physical child tables. It
works for every word tuple on those same tables. -/
def OperandNodeReads {lev d copies V E seeds w : ℕ} {Data P : Type} [Fintype Data] {bits : P → ℕ}
    (O : Operands (Fin copies × (Fin E ⊕ Raw Data V E w w)) (Seed src.bins lev) D (copies*E) w)
    (level : lev+1=d+2*src.word) (hk : 0<copies)
    (seed : ((Cube D → Deck (d+2*src.word)) × src.bins.Bin) ≃ Fin seeds)
    (child : Fin copies → PlacedPack D P bits K (Cube D) (lev+2*src.word))
    (site : ∀ i, (child i).pack.layout.Site ↪ Fin V) (row : ∀ i, (child i).pack.layout.Edge ↪ Fin E)
    (dummy : ∀ i, Fin E → (child i).pack.layout.Site)
    (x : Fin copies × (Fin E ⊕ Raw Data V E w w) → Bool)
    (f : Frame ((Fin copies × (Fin E ⊕ Raw Data V E w w)) ⊕ Words (Seed src.bins lev) e.count w)
      (Result src.bins e d src.word copies V E seeds w)) : Prop :=
  let old := parallelName site
  let slot := parallelName row
  let physSeed := (seedLevel level).trans seed
  let hole := nextDummy e (raw child) slot (parallelDummy dummy) physSeed
  ∃ (L : Labels src.bins (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) (lev+1) src.word)
    (g : src.bins.DensePlacement child L ω slot m),
    let s := src.bins.densePlacedStep child L ω slot g
    src.bins.SampleDeviation child L ω hk src.motion ∧
    Nonempty (src.bins.DenseReceipt e child L ω slot s hk H ν src.mean src.motion src.record) ∧
    O.OnStage e s old slot physSeed x ∧
    ∀ z : Words (Seed src.bins lev) e.count w → Bool,
      let y := f.eval (Sum.elim x z)
      (y (.inr ()) = true ↔ Accepted e s.matched (fun a t j => z (a,t,j))) ∧
      ∀ hist : s.Index e, (∀ a t, (hist a).val t = value (fun j => z (a,t,j))) →
        (s.directory e old physSeed.toEmbedding hole hist).dense.Reads (src.bins.successorSites src.word e)
          (segmentField (factorEnum D) (src.bins.successorSites src.word e) level) (y ∘ Sum.inl)

omit [NeZero D] [Field K] in
private theorem parallel_width {copies prior W : ℕ} {P : Type} {bits : P → ℕ}
    (child : Fin copies → PlacedPack D P bits K (Cube D) prior) (cap : ∀ i, (∑ c, (child i).pack.layout.width c) ≤ W) :
    (∑ c, (raw child).layout.width c) ≤ copies*W := by
  change (∑ c : Σ i, (child i).pack.layout.Edge, (child c.1).pack.layout.width c.2) ≤ _
  rw [Fintype.sum_sigma]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => cap i)

set_option maxHeartbeats 2100000 in
/-- Compile a complete measured combining node. All constants precede its
level, fan-in, name capacities, port type and count width. The same selected
dense receipt covers every accepted profile from this input. -/
theorem selectedOperands_frames (hm : 0 < m) :
    ∃ P₀ cut : ℕ, ∃ front : FrontCosts, ∃ C p F s : ℕ, 0<P₀ ∧
      ∀ {P : Type} {bits : P → ℕ} (lev d copies : ℕ) (_ : src.floor ≤ lev) (_ : 1 ≤ d)
        (level : lev+1=d+2*src.word) (hk : 0<copies) (_ : cut ≤ lev+1+2*src.word)
        {Data : Type} [Fintype Data] (V E seeds W w : ℕ)
        (field : FieldBit (↥S) (Cube D) (lev+2*src.word+1) → Data)
        (seed : ((Cube D → Deck (d+2*src.word)) × src.bins.Bin) ≃ Fin seeds),
        let vol := Fintype.card (Cube D → Deck (lev+1))
        let q := Fintype.card (Cube D)
        P₀ < 2^w → W < 2^w → packRunWidth vol P₀ copies W ≤ w →
        copies*V ≤ 2^w → seeds ≤ 2^w → siteCapacity e (copies*V) seeds ≤ 2^w → edgeCapacity e (copies*E) seeds ≤ 2^w →
        Nat.clog 2 (widthMultiplier e*(copies*W)+1) ≤ w →
        ∃ O : Operands (Fin copies × (Fin E ⊕ Raw Data V E w w)) (Seed src.bins lev) D (copies*E) w,
        ∃ f : Frame ((Fin copies × (Fin E ⊕ Raw Data V E w w)) ⊕ Words (Seed src.bins lev) e.count w)
          (Result src.bins e d src.word copies V E seeds w),
          O.keyBits = operandBits D src.bins.Bin lev ∧ O.frame.size ≤ f.size ∧
          (∀ T l, copies*E ≤ T → w ≤ Nat.clog 2 (T+1) → d+1 ≤ l →
            Nat.clog 2 (seeds+copies*E)+(Nat.clog 2 (Fintype.card src.bins.Bin)+keyWidth q (d+2*src.word))+w+1 ≤ l →
            w+Nat.clog 2 (e.count+1)+1 ≤ l →
            f.size ≤ front.bound copies V E w (Fintype.card Data) (Fintype.card src.bins.types) q
              (lev+1) src.word vol T +
              ((1+copies*E*(C*(d+1)^p)+copies*E*Nat.clog 2 (Fintype.card src.bins.Bin)*(2*Fintype.card src.bins.Bin+1)+1) +
                seeds*((sitePattern (n := src.word) src.bins).bins+90*q*(d+2*src.word+1)) +
                (copies*V+copies*E+seeds+1)*F*l^s)) ∧
          ∀ (child : Fin copies → PlacedPack D P bits K (Cube D) (lev+2*src.word))
            (site : ∀ i, (child i).pack.layout.Site ↪ Fin V) (row : ∀ i, (child i).pack.layout.Edge ↪ Fin E)
            (dummy : ∀ i, Fin E → (child i).pack.layout.Site)
            (x : Fin copies × (Fin E ⊕ Raw Data V E w w) → Bool),
            (∀ i, Catalog.PlacedAt S h (child i)) →
            (∀ i j, x (i,.inl j) = true ↔ j ∈ Set.range (row i)) →
            (∀ i, SegmentReady S (child i).pack.layout (site i) (row i) (dummy i) (child i).site field
              (child i).charged (fun j => x (i,.inr j))) →
            (∀ i, (∑ c, (child i).pack.layout.width c) ≤ W) →
            OperandNodeReads src O level hk seed child site row dummy x f := by
  obtain ⟨P₀,cut,cost,hP,select⟩ := selectedFront_frames src.bins src.compiled
  obtain ⟨C,p,F,s,build⟩ := backend_table_frames src.bins e hm src.word
  refine ⟨P₀,cut,cost,C,p,F,s,hP,?_⟩
  intro P bits lev d copies hd hr level hk hc Data instData V E seeds W w field seed vol q den fit run fitV hn hs he wfits
  obtain ⟨front,fs,fr⟩ := select lev d copies (src.floor_pos.trans_le hd) hr level hk hc V E W w field den fit run fitV
  obtain ⟨pf,back,pfs,exposes,bs,br⟩ := build (P := P) (bits := bits) d lev copies V E seeds w hr level Data field seed hn hs he
  let O : Operands (Fin copies × (Fin E ⊕ Raw Data V E w w)) (Seed src.bins lev) D (copies*E) w :=
    ⟨NumericTable src.bins Data d src.word copies V E w,inferInstance,numericWidth src.bins d src.word,
      pf.subst front,numericPins src.bins d src.word copies V E w level field,numericColumns src.bins Data d src.word copies V E w,
      numericCode src.bins level,CanonicalPlacement.perm (fun t : src.bins.types => t.val.radius) src.bins.chart⟩
  let node := (back.subst (withWords front)).select Sum.inr
  refine ⟨O,node,?_,?_,?_,?_⟩
  · change numericWidth src.bins d src.word = operandBits D src.bins.Bin lev
    unfold numericWidth operandBits
    rw [level]
  · change (pf.subst front).size ≤ node.size
    simpa only [node,Frame.select_size,Frame.subst_size,withWords_size] using Nat.add_le_add_left pfs front.size
  · intro T l hE hW hD hL hG
    rw [show node.size=front.size+back.size by simp [node,withWords_size]]
    exact Nat.add_le_add (fs T hE hW) (bs l hD hL hG)
  intro child site row dummy x good present ready cap
  obtain ⟨occ,old,cls,L,ω,occTrue,saved,labels,dev,sampled⟩ :=
    fr child site row dummy x present ready (fun i => (good i).short) (fun i => (good i).midpoint) cap
  obtain ⟨stage,⟨receipt⟩⟩ := src.run_selected lev hd hk child good L ω (parallelName row) dev
  let trace := receipt.trace
  have certified (z : Words (Seed src.bins lev) e.count w → Bool) := br child site row dummy occ old cls L ω occTrue saved labels (copies*W) (parallel_width child cap)
    wfits trace.geometry trace.moved trace.chart trace.project z
  refine ⟨L,ω,trace.geometry,dev,⟨trace.realizes ▸ receipt⟩,⟨rfl,nextDummy e (raw child) (parallelName row) (parallelDummy dummy) ((seedLevel level).trans seed),?_⟩,?_⟩
  · have z0 := fun _ : Words (Seed src.bins lev) e.count w => false
    have old := (certified z0).1
    rw [exposes] at old
    change Ready e _ _ _ _ _ _ _ _ _ _ ((pf.subst front).eval x)
    have join : (pf.subst front).eval x = pf.eval (front.eval x) := funext fun j => Frame.subst_eval pf front x j
    rw [join,sampled]
    exact old
  · intro z
    have hx : node.eval (Sum.elim x z) = back.eval (Sum.elim (front.eval x) z) ∘ Sum.inr := by
      funext j
      simp only [node,Frame.select_eval,Frame.subst_eval,withWords_eval,Function.comp_apply]
    rw [hx,sampled]
    exact (certified z).2

end Shortening.PublicDenseReceipt

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorProgram
section
/-! # The closed word-RAM evaluator for the finite-field diagonal

The positive branch reconstructs the packed field network and checks the
physical cube declaration, routed bits and host work. Its owned-cell calls
return the signed validator factors and finite-field count products. Each
owned cube vertex contributes the scalar encoded by its selected entry.
The unit branch and the finite 81-word initialization use the same program.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA BorderVNP.Cube BorderVNP.Cube.Tally

variable {n b h K s : ℕ} {F : Type*} [Fintype F]

/-- The real task builder and supplemental typed-geometry writer follow
the finite bit-major report guesser. Empty supplement rows carry the
original stored field-ID count operands. -/
def prepareTasks : Code := .block [
  prepareReports, TypedTaskBuilder.program, CellPacket.Supplement.Batch.entry]

/-- The chronological private field output phase at the supplied prepared memory. -/
def privateReturns : Code := .seq Cells.code CubePacket.code

/-- The continuation at the end of the decoded profile and private-site placement. -/
noncomputable def afterPlacement (table : TableEntry n b h K s → F) : Code := .seq
  (.block [Packing.Directory.ISA.program,Evaluator.scheduleGroups n (selectorWidth n K h),Evaluator.route])
  (.seq (openCells table) (.seq prepareTasks privateReturns))

/-- The positive field branch with its real pin, epoch, route, owned table
and cube calls. The true cube table is the only input to this fixed code. -/
noncomputable def positive (table : TableEntry n b h K s → F) : Code :=
  .seq preparePins (.seq Evaluator.epochPlacement (afterPlacement table))

/-- Install the finite literal and extended frame, check the copied
physical broadcast, then dispatch to the actual unit or field evaluator. -/
noncomputable def program (table : TableEntry n b h K s → F) : Code :=
  FiniteDiagonal.dispatchTable FiniteDiagonal.wideStartup (positive table)

/-- The wide-startup profile correspondence applies at the true assembled
positive branch, with exactly its physical suffix. -/
theorem positive_eq_placed (table : TableEntry n b h K s → F) :
    positive table = FiniteDiagonal.placedBody PrivatePlacement.program (afterPlacement table) := rfl

private theorem routing_returns (n K h : ℕ) :
    (Code.block [Packing.Directory.ISA.program,Evaluator.scheduleGroups n (selectorWidth n K h),Evaluator.route]).withoutAccept = true := by
  have ok := publicPhase_returns n K h
  simpa only [publicPhase,Code.block,Code.withoutAccept,show preparePins.withoutAccept=true by decide,
    show Evaluator.epochPlacement.withoutAccept=true by decide,Bool.true_and] using ok

/-- All positive instructions fall through to the unique final accept. -/
theorem positive_returns (table : TableEntry n b h K s → F) : (positive table).withoutAccept = true := by
  have rt := routing_returns n K h
  simp only [positive,afterPlacement,Code.withoutAccept,rt,openCells_returns,
    show preparePins.withoutAccept=true by decide,show Evaluator.epochPlacement.withoutAccept=true by decide,
    show prepareTasks.withoutAccept=true by decide,show privateReturns.withoutAccept=true by decide,Bool.and_self]

/-- At the fetched native table, acceptance is exactly a genuine execution
of the complete concrete evaluator with its precise consumed choice tape. -/
theorem program_execute_iff (table : TableEntry n b h K s → F) {w : ℕ}
    {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {bank : Bank w} {m bits es} :
    TeamRAM.execute ((program table).program.fetch pub macros) ⟨0,bank⟩ m bits = some es ↔
      (∃ t mt, Runs pub macros (program table) bank m es t mt) ∧ es.map TeamRAM.Event.choices = bits :=
  Code.execute_iff_runs (FiniteDiagonal.dispatchTable_withoutAccept
    (by decide : FiniteDiagonal.wideStartup.withoutAccept = true) (positive_returns table))

end FiniteEvaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorTaskCubeRun
section
/-! # Native task preparation retains the owned cube lookup

The finite report choices write their real bit banks. The ordinary task builder
reads that output, and the supplemental prepass uses the resulting descriptors.
Their joined trace consumes precisely the report choices and retains the field
cube data needed by the final private-return phase.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.TaskReadback

open VPVNP.BurstRAM RoutingISA CellPacket.Supplement DiagonalResidueRAM

variable {w n b h K s : ℕ} {F : Type*} [Fintype F]
variable (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
variable (Y : CubePacket.Inputs n b h K s F) (reports : Reports.Layout) (rows : List Reports.Row)
variable (tasks : TypedTaskBuilder.Layout) (supp : ℕ → Batch.Cell)
variable (count controls : ℕ)

/-- Real pointers, typed descriptor words and patch separations at the last
stage of task preparation. -/
structure Launch (pub : Arg → Word w) (tasks : TypedTaskBuilder.Layout) (supp : ℕ → Batch.Cell)
    (count controls : ℕ) (m : Memory w) : Prop where
  pointer : readings m ((pub 0).val+92)+11 < 2^w
  len : readings m ((pub 0).val+90)=count
  base : readings m ((pub 0).val+89)=tasks.tasks
  control : readings m (readings m ((pub 0).val+92)+11)=controls
  taskRoom : tasks.tasks+7*count ≤ 2^w
  controlRoom : controls+4*count ≤ 2^w
  stored : ∀ i<count, Batch.Stored (supp i) tasks.tasks controls i m ∧ Batch.Room (supp i) w
  apart : ∀ j<count, ∀ k<j, ∀ a ∈ (supp j).sources tasks.tasks controls j, (supp k).Outside a

/-- Starting with actual report headers and true sorted task operands, the three
stages have a unique run for the supplied guess string. Its actual splice
input contains the published tasks on the original report image. The final RAM retains
the full cube operands at the original addresses. -/
theorem run_image {packet cell deck stop : ℕ} (placed : Placement pub Y reports rows tasks supp count packet cell deck stop)
    (bank : Bank w) (m : Memory w) (original : CubePacket.Prepared Y pub m)
    (ptr : (pub 0).val=reports.frame) (seed : reports.Seed rows.length (readings m))
    (frame : reports.frame+92 < 2^w) (control : reports.control+27 < 2^w) (headers : reports.headers+6*rows.length < 2^w)
    (inputs : Reports.Inputs reports w rows reports.headers (readings m))
    (fields : tasks.Fields (Reports.image reports rows (readings m)))
    (room : tasks.Room (Reports.image reports rows (readings m)) w)
    (launch : ∀ mt : Memory w, readings mt=tasks.published (Reports.image reports rows (readings m)) →
      Launch pub tasks supp count controls mt) :
    ∃ es t mt, Runs pub mac prepareTasks bank m es t mt ∧
      es.flatMap TeamRAM.Event.choices=rows.flatMap Reports.Row.bits ∧
      traceCost es ≤ Reports.setup.slots+Reports.ticks rows+TypedTaskBuilder.setup.slots+
        tasks.cells*(TypedTaskBuilder.body.slots+1)+19+62*count ∧
      CubePacket.Prepared Y pub mt ∧
      (∃ two : Memory w, readings two=tasks.published (Reports.image reports rows (readings m)) ∧
        mt=Batch.written two supp count) ∧
      ∀ fs u mu, Runs pub mac prepareTasks bank m fs u mu → fs.flatMap TeamRAM.Event.choices=rows.flatMap Reports.Row.bits →
        fs=es ∧ u=t ∧ mu=mt := by
  obtain ⟨as,z,one,first,trace,cost₁,writes⟩ := Reports.prepare_run pub mac bank m reports rows ptr seed frame control headers inputs
  obtain ⟨bs,v,two,second,published,cost₂,clean₂,_⟩ := TypedTaskBuilder.native_program pub mac z one tasks placed.frame.symm
    (writes ▸ fields) (writes ▸ room)
  obtain ⟨hp,hn,hb,hc,ht,hr,stored,apart⟩ := launch two (published.trans (congrArg tasks.published writes))
  obtain ⟨cs,t,third,cost₃,clean₃,_⟩ := Batch.entry_run (pub := pub) (mac := mac) v two supp (ptr ▸ frame)
    hp hn hb hc ht hr stored apart
  have native : Runs pub mac prepareTasks bank m (as++(bs++cs)) t (Batch.written two supp count) := first.seq (second.seq third)
  have choices : (as++(bs++cs)).flatMap TeamRAM.Event.choices=rows.flatMap Reports.Row.bits := by
    rw [List.flatMap_append,List.flatMap_append,trace.2.1,
      List.flatMap_eq_nil_iff.mpr (fun e h => (clean₂ e h).1),List.flatMap_eq_nil_iff.mpr (fun e h => (clean₃ e h).1)]
    simp
  refine ⟨_,_,_,native,choices,?_,prepared pub Y placed original writes published,⟨two,published.trans (congrArg tasks.published writes),rfl⟩,?_⟩
  · rw [show traceCost (as++(bs++cs))=traceCost as+traceCost (bs++cs) from VPVNP.RAMBuckets.cost_append ..,
      show traceCost (bs++cs)=traceCost bs+traceCost cs from VPVNP.RAMBuckets.cost_append ..]
    omega
  · intro fs u mu other same
    exact unique_returns (c:=prepareTasks) (prepareTasks.program_tag_native (by decide)) other native (tail:=[]) (tail':=[]) (by simpa using same.trans choices.symm)

/-- Starting with actual report headers and true sorted task operands, the three
stages have a unique run for the supplied guess string. The final RAM retains
the full cube operands at the original addresses. -/
theorem run {packet cell deck stop : ℕ} (placed : Placement pub Y reports rows tasks supp count packet cell deck stop)
    (bank : Bank w) (m : Memory w) (original : CubePacket.Prepared Y pub m)
    (ptr : (pub 0).val=reports.frame) (seed : reports.Seed rows.length (readings m))
    (frame : reports.frame+92 < 2^w) (control : reports.control+27 < 2^w) (headers : reports.headers+6*rows.length < 2^w)
    (inputs : Reports.Inputs reports w rows reports.headers (readings m))
    (fields : tasks.Fields (Reports.image reports rows (readings m)))
    (room : tasks.Room (Reports.image reports rows (readings m)) w)
    (launch : ∀ mt : Memory w, readings mt=tasks.published (Reports.image reports rows (readings m)) →
      Launch pub tasks supp count controls mt) :
    ∃ es t mt, Runs pub mac prepareTasks bank m es t mt ∧
      es.flatMap TeamRAM.Event.choices=rows.flatMap Reports.Row.bits ∧
      traceCost es ≤ Reports.setup.slots+Reports.ticks rows+TypedTaskBuilder.setup.slots+
        tasks.cells*(TypedTaskBuilder.body.slots+1)+19+62*count ∧
      CubePacket.Prepared Y pub mt ∧
      ∀ fs u mu, Runs pub mac prepareTasks bank m fs u mu → fs.flatMap TeamRAM.Event.choices=rows.flatMap Reports.Row.bits →
        fs=es ∧ u=t ∧ mu=mt := by
  obtain ⟨es,t,mt,run,choices,cost,held,_,unique⟩ := run_image pub mac Y reports rows tasks supp count controls
    placed bank m original ptr seed frame control headers inputs fields room launch
  exact ⟨es,t,mt,run,choices,cost,held,unique⟩

end FiniteEvaluator.TaskReadback

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorProgramNative
section
/-! # Bounded native paths of the closed positive field evaluator

The preparatory paths run the actual pin, profile, layout, transmission, host
and report code. After each of those paths, the signed validator, scalar
readback and cube calls use the resulting shared memory and remaining clock.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA RoutingISA.Pins TeamContraction FiniteDiagonal
open BorderVNP.Cube BorderVNP.Cube.Tally
open scoped BigOperators Classical

variable {dim b h K d w : ℕ} {F : Type*} [Field F] [Fintype F]
variable (table : TableEntry dim b h K d → F)

/-- Source stages before the final typed task builder in the actual positive table. -/
noncomputable def preparationStages : List Code :=
  [preparePins, Evaluator.epochPlacement,
    .block [Packing.Directory.ISA.program,Evaluator.scheduleGroups dim (selectorWidth dim K h),Evaluator.route], openCells table]

/-- The exact preparatory source instructions up to the first cell call. -/
noncomputable def preparation : Code := (preparationStages table).foldr Code.seq prepareTasks

variable (pub : Arg → Word w) {L : Pins.Layout} (fields : ProcessorFields L) (f : BroadcastFrame)
variable (N : ℕ) (bank : Bank w) {pre hs : List (TeamRAM.Event w)} {post loaded : Bank w} {after mb : Memory w}
local notation "cfuel" => CompactMachine.nativeClock N
local notation "clib" => Cells.library F
local notation "cret" => Cells.terminals F
local notation "mac" => TeamSiteEvents.macros (w := w) clib cfuel

variable (startup : Runs pub (TeamSiteEvents.macros (Cells.library F) (CompactMachine.nativeClock N)) wideStartup bank (Evaluator.processorMemory fields w) pre post after)
variable (header : Runs pub (TeamSiteEvents.macros (Cells.library F) (CompactMachine.nativeClock N)) readBroadcast post after hs loaded mb)
variable (stable : f.Stable (readings loaded)) (high : (mb f.dst).val ≠ 0)
variable (ticks burst clock : ℕ) (fit : pre.length+hs.length+2 ≤ ticks)
local notation "startBank" => Function.update loaded 10 (mb f.dst)
local notation "remaining" => ticks-(pre.length+hs.length+2)
local notation "M" => Evaluator.processorMachine (program table) pub mac bank fields
local notation "Prefix" => Evaluator.BoundedReturns (preparation table) pub mac startBank mb remaining burst clock

include startup header stable high fit

/-- Each genuine bounded path of the closed positive-tag program corresponds to
one original preparation path and one original return of its field routines.
The emitted path retains the exact chronological tape and the product of the
two real field weights, including signed and field zero. -/
theorem program_positiveEquiv :
    ∃ E : (Σ x : Prefix, Evaluator.BoundedReturns privateReturns pub mac x.val.val.2.1 x.val.val.2.2
        (remaining-traceCost x.val.val.1) burst clock) ≃ NativePath M ticks burst clock, ∀ p,
      (E p).val = Evaluator.dispatchPrefix f mb pre hs ++ (p.1.val.val.1++p.2.val.val.1) ∧
      weight pub clib cret cfuel (program table) bank (E p).val =
        weight pub clib cret cfuel (preparation table) startBank p.1.val.val.1 *
          weight pub clib cret cfuel privateReturns p.1.val.val.2.1 p.2.val.val.1 := by
  obtain ⟨whole,hw⟩ := positive_weightedBodyEquiv pub clib cret cfuel (positive table) fields f bank
    startup header stable high (positive_returns table) ticks burst clock fit
  let join := chargedSeqEquiv pub (preparation table) privateReturns startBank mb remaining burst clock mac
  let bracket := reassociateEquiv pub mac (preparationStages table) prepareTasks privateReturns startBank mb remaining burst clock
  let internal := join.trans bracket.symm
  refine ⟨internal.trans whole,?_⟩
  rintro ⟨x,y⟩
  let path := internal ⟨x,y⟩
  have both := hw path
  refine ⟨both.1,both.2.trans ?_⟩
  exact (reassociate_weight pub clib cret cfuel (preparationStages table) prepareTasks privateReturns path.val.property).trans
    (weight_seq pub clib cret cfuel x.val.property y.val.property)

/-- The actual closed program on its positive physical tag. For every original
preparation path the cube operands reside in protected ranges at its exit,
and the evaluator preserves them across the sparse validator and report calls.
The final factor uses the very same cube table embedded in the code. -/
theorem program_positive_prepared (wide : 2*Fintype.card F<w) (privateFit : 2*Fintype.card F<cfuel)
    (oneWord : 1≤TeamScales.width N (1/2)) (words : TeamScales.width N (1/2) ≤ burst) (choices : N^25 ≤ clock) :
    letI := Fintype.ofFinite Prefix
    letI := Fintype.ofFinite (NativePath M ticks burst clock)
    ∀ (X : Prefix → Cells.Inputs F) (Y : Prefix → CubePacket.Inputs dim b h K d F),
      (∀ x : Prefix, let mem := x.val.val.2.2
        Cells.Prepared (X x) pub mem N ∧ CubePacket.Prepared (Y x) pub mem ∧
          CubePacket.Sources (Y x) (X x).layout ∧ (Y x).entry = table ∧
          (X x).validatorCost pub mem+(X x).scalarCost+(Y x).cost ≤ remaining-traceCost x.val.val.1) →
      (∑ p : NativePath M ticks burst clock, weight pub clib cret cfuel (program table) bank p.val) =
        ∑ x : Prefix, let mem := x.val.val.2.2
          let localFrame := CellDispatch.Frame.ofMemory pub mem
          weight pub clib cret cfuel (preparation table) startBank x.val.val.1 *
            (((((localFrame.ownedRows mem 0 localFrame.count).map (fun i => ((X x).cells i).weight)).prod : ℤ) : F) *
              (X x).outputs.prod * ∏ i, table (((Y x).visits i).entry (Y x).demand)) := by
  intro X Y prepared
  apply (positive_native_sum pub clib cret cfuel (positive table) fields f bank startup header stable high
    (positive_returns table) ticks burst clock fit).trans
  apply (reassociate_boundedWeight pub clib cret cfuel (preparationStages table) prepareTasks privateReturns startBank mb remaining burst clock).trans
  apply (boundedWeight_seq pub clib (preparation table) privateReturns startBank mb remaining burst clock cret cfuel).trans
  apply Finset.sum_congr rfl
  intro x _
  obtain ⟨cells,cube,ranges,deck,time⟩ := prepared x
  have afterCalls := CubePacket.Prepared.post (X x) cells (Y x) cube ranges
  have suffix := CellsCube.bounded_prepared (X x) (Y x) pub x.val.val.2.1 x.val.val.2.2 N _ _ _ cells afterCalls
    wide privateFit oneWord time words choices
  apply congrArg (weight pub clib cret cfuel (preparation table) startBank x.val.val.1 * ·)
  simpa only [privateReturns,CellsCube.code,CubePacket.Inputs.scalar,deck] using suffix

end FiniteEvaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorTaskCubeChoices
section
/-! # Exact report tapes of the complete physical task preparation

Every report bit string of the public length yields one complete preparatory
history. Every actual returning history yields its own unique bit string and
the same protected cube operands, including at an empty report directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.TaskReadback

open VPVNP.BurstRAM RoutingISA CellPacket.Supplement DiagonalResidueRAM


variable {w n b h K s : ℕ} {F : Type*} [Fintype F]
variable (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
variable (Y : CubePacket.Inputs n b h K s F) (reports : Reports.Layout) (rows : List Reports.Row)
variable (tasks : TypedTaskBuilder.Layout) (supp : ℕ → Batch.Cell) (count controls : ℕ)

/-- The complete true guess stream for one native owned-report directory. -/
abbrev ReportTape (rows : List Reports.Row) := {bs : List Bool // bs.length=Reports.capacity rows}

omit [Fintype F] in
/-- Replacing report values by any stream of the genuine public length preserves
the addresses, stored lengths, and all patch separations. -/
theorem Placement.rebit {packet cell deck stop : ℕ}
    (placed : Placement pub Y reports rows tasks supp count packet cell deck stop) (t : ReportTape rows) :
    Placement pub Y reports (Reports.rebit rows t.val) tasks supp count packet cell deck stop := by
  refine ⟨placed.frame,placed.ordered,placed.operands,placed.reportCounts,?_,placed.outputs,placed.patch⟩
  intro r hr
  obtain ⟨j,eq⟩ := List.get_of_mem hr
  let k : Fin rows.length := Fin.cast (Reports.rebit_length rows t.val) j
  obtain ⟨_,base,can,len⟩ := Reports.shape rows t.val t.property.symm.le k
  have old := placed.reportBits (rows.get k) (List.get_mem rows k)
  rw [← eq]
  change cell ≤ (Reports.rebit rows t.val)[k.val].base+(Reports.rebit rows t.val)[k.val].canonical ∧
    (Reports.rebit rows t.val)[k.val].base+(Reports.rebit rows t.val)[k.val].canonical+(Reports.rebit rows t.val)[k.val].bits.length ≤ deck
  simpa only [← base,← can,← len,Reports.Row.start,List.get_eq_getElem,Fin.getElem_fin] using old

variable (bank : Bank w) (m : Memory w)

/-- Source headers, arithmetic bounds and true supplemental sources before
executing any particular report choices. -/
structure Setup (pub : Arg → Word w) (m : Memory w) (reports : Reports.Layout) (rows : List Reports.Row)
    (tasks : TypedTaskBuilder.Layout) (supp : ℕ → Batch.Cell) (count controls : ℕ) : Prop where
  ptr : (pub 0).val=reports.frame
  seed : reports.Seed rows.length (readings m)
  frame : reports.frame+92 < 2^w
  control : reports.control+27 < 2^w
  endHeaders : reports.headers+6*rows.length < 2^w
  headers : ∀ i : Fin rows.length, rows[i].Stored (reports.headers+6*i.val) (readings m)
  rooms : ∀ i : Fin rows.length, rows[i].Fits reports w (reports.headers+6*i.val)
  apart : ∀ i j : Fin rows.length, i<j → ∀ k : Fin 3, rows[i].Outside reports (reports.headers+6*j.val+k.val)
  typed : ∀ t : ReportTape rows, let first := Reports.image reports (Reports.rebit rows t.val) (readings m)
    tasks.Fields first ∧ tasks.Room first w ∧ ∀ mt : Memory w, readings mt=tasks.published first → Launch pub tasks supp count controls mt

variable (start : Setup pub m reports rows tasks supp count controls)
local notation "Hist" => Evaluator.Returns prepareTasks pub mac bank m

include start in
/-- Every returning task program has the declared number of guesses, regardless
of their values or the recorded register and memory endpoint. -/
theorem choices_length (x : Hist) : (x.val.1.flatMap TeamRAM.Event.choices).length=Reports.capacity rows := by
  obtain ⟨u,mu,as,bs,eq,first,tail⟩ := Runs.seq_iff.mp x.property
  have read := Reports.prepare_cover pub mac bank m reports rows start.ptr start.seed start.frame start.control start.endHeaders
    start.headers start.rooms start.apart first
  have clean := tail.unsigned_events (by decide : (Code.seq TypedTaskBuilder.program Batch.entry).unsigned=true)
  rw [eq,List.flatMap_append,List.flatMap_eq_nil_iff.mpr (fun e he => (clean e he).1),List.append_nil]
  exact read.1

variable {packet cell deck stop : ℕ} (placed : Placement pub Y reports rows tasks supp count packet cell deck stop)
variable (original : CubePacket.Prepared Y pub m)

local notation "ticks" => Reports.setup.slots+Reports.ticks rows+TypedTaskBuilder.setup.slots+
  tasks.cells*(TypedTaskBuilder.body.slots+1)+19+62*count

include start placed original in
/-- The observed flattened report tape is a bijection, and every actual
preparation endpoint satisfies the cube lookup and the native clock. -/
theorem return_equiv :
    ∃ E : Hist ≃ ReportTape rows, ∀ x : Hist, (E x).val=x.val.1.flatMap TeamRAM.Event.choices ∧
      CubePacket.Prepared Y pub x.val.2.2 ∧ traceCost x.val.1 ≤ ticks := by
  let read (x : Hist) : ReportTape rows := ⟨_,choices_length pub mac reports rows tasks supp count controls bank m start x⟩
  have inject : Function.Injective read := by
    intro x y eq
    have tapes : x.val.1.flatMap TeamRAM.Event.choices=y.val.1.flatMap TeamRAM.Event.choices := congrArg Subtype.val eq
    obtain ⟨h1,h2,h3⟩ := unique_returns (c:=prepareTasks) (prepareTasks.program_tag_native (by decide)) x.property y.property
      (tail:=[]) (tail':=[]) (by simpa using tapes)
    exact Subtype.ext (Prod.ext h1 (Prod.ext h2 h3))
  have existsRun (t : ReportTape rows) : ∃ x : Hist, read x=t ∧ CubePacket.Prepared Y pub x.val.2.2 ∧ traceCost x.val.1 ≤ ticks := by
    obtain ⟨fields,room,launch⟩ := start.typed t
    have data := OAI.Computability.BorderVNP.FiniteEvaluator.Reports.rebit_inputs reports reports.headers rows (readings m) t.val t.property.symm.le start.headers start.rooms start.apart
    obtain ⟨es,z,mz,r,bs,hc,cube,_⟩ := run pub mac Y reports (Reports.rebit rows t.val) tasks supp count controls
      (placed.rebit pub Y reports rows tasks supp count t) bank m original start.ptr
      ((Reports.rebit_length rows t.val) ▸ start.seed) start.frame start.control
      ((Reports.rebit_length rows t.val) ▸ start.endHeaders) data fields room launch
    refine ⟨⟨⟨es,z,mz⟩,r⟩,Subtype.ext ?_,cube,?_⟩
    · change es.flatMap TeamRAM.Event.choices=t.val
      rw [bs,OAI.Computability.BorderVNP.FiniteEvaluator.Reports.bits_rebit,List.take_of_length_le t.property.le]
    · simpa only [OAI.Computability.BorderVNP.FiniteEvaluator.Reports.shape_ticks t.property.symm.le] using hc
  refine ⟨Equiv.ofBijective read ⟨inject,fun t => (existsRun t).imp (fun _ h => h.1)⟩,fun x => ⟨rfl,?_⟩⟩
  obtain ⟨y,same,done⟩ := existsRun (read x)
  exact inject same ▸ done

end FiniteEvaluator.TaskReadback

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorTaskMatrices
section
/-! # Real preparatory report tapes indexed by finite scalar matrices

Every owned cell supplies all field-label digits in the bit-major order
read by the actual scalar routine. Splitting at the stored cell lengths
identifies this family of matrices with the full native report tape.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.TaskReadback

open FiniteScalarRounds


variable (F : Type*) [Fintype F] (d : ℕ)

/-- A bit for every owned row, field label and binary place. -/
abbrev Matrices (rows : List Reports.Row) := Fin rows.length → Index F → Fin d → Bool

def encodeRows (rows : List Reports.Row) (c : Matrices F d rows) : List Bool :=
  (List.ofFn fun i => stream F (c i)).flatten

theorem fields_read (rows : List Reports.Row) (sized : ∀ i : Fin rows.length, rows[i].bits.length=d*Fintype.card F)
    (c : Matrices F d rows) : ∀ i : Fin rows.length,
      ((Reports.rebit rows (encodeRows F d rows c))[i.val]'(by simp)).bits = stream F (c i) := by
  induction rows with
  | nil => exact fun i => Fin.elim0 i
  | cons r rs ih =>
    let rest : Matrices F d rs := fun j => c j.succ
    have head : r.bits.length=(stream F (c 0)).length := (sized 0).trans (stream_length F (c 0)).symm
    have code : encodeRows F d (r::rs) c=stream F (c 0) ++ encodeRows F d rs rest := by
      unfold encodeRows
      rw [List.ofFn_succ,List.flatten_cons]
    have tail := ih (fun i => sized i.succ) rest
    intro i
    refine (congrArg (fun t : List Bool =>
      ((Reports.rebit (r::rs) t)[i.val]'(by rw [Reports.rebit_length]; exact i.isLt)).bits) code).trans ?_
    simp only [Reports.rebit,head,List.take_left,List.drop_left]
    exact Fin.cases rfl (fun j => tail j) i

theorem encode_length (rows : List Reports.Row) (sized : ∀ i : Fin rows.length, rows[i].bits.length=d*Fintype.card F)
    (c : Matrices F d rows) : (encodeRows F d rows c).length=Reports.capacity rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    have head := sized 0
    have rest := ih (fun i => sized i.succ) (fun j => c j.succ)
    change r.bits.length = d*Fintype.card F at head
    rw [OAI.Computability.BorderVNP.FiniteEvaluator.Reports.capacity_cons]
    unfold encodeRows
    rw [List.ofFn_succ,List.flatten_cons,List.length_append,stream_length,head]
    exact congrArg (d*Fintype.card F+·) rest

/-- Every tuple of field report matrices has one chronological tape and every
legal tape comes from exactly one such tuple. -/
noncomputable def matrixEquiv (rows : List Reports.Row)
    (sized : ∀ i : Fin rows.length, rows[i].bits.length=d*Fintype.card F) :
    Matrices F d rows ≃ ReportTape rows := by
  let pack (c : Matrices F d rows) : ReportTape rows := ⟨encodeRows F d rows c,encode_length F d rows sized c⟩
  apply Equiv.ofBijective pack
  constructor
  · intro a b same
    have bits : encodeRows F d rows a=encodeRows F d rows b := congrArg Subtype.val same
    funext i
    have readEq := congrArg (fun t : List Bool =>
      ((Reports.rebit rows t)[i.val]'(by simp)).bits) bits
    have w : stream F (b i) = stream F (a i) :=
      (fields_read F d rows sized b i).symm.trans
        (readEq.symm.trans (fields_read F d rows sized a i))
    obtain ⟨c,_,unique⟩ := Reports.decode_unique F d (stream F (a i)) (stream_length ..)
    exact (unique _ rfl).trans (unique _ w).symm
  · intro bs
    let source := Reports.rebit rows bs.val
    have len : source.length=rows.length := Reports.rebit_length ..
    let values (i : Fin rows.length) := (source[i.val]'(by rw [len]; exact i.isLt)).bits
    have right (i : Fin rows.length) : (values i).length=d*Fintype.card F :=
      (Reports.shape rows bs.val bs.property.symm.le i).2.2.2.symm.trans (sized i)
    let c : Matrices F d rows := fun i => (Reports.decode_unique F d (values i) (right i)).exists.choose
    have live (i : Fin rows.length) : stream F (c i)=values i := (Reports.decode_unique F d (values i) (right i)).exists.choose_spec
    refine ⟨c,Subtype.ext ?_⟩
    change (List.ofFn fun i => stream F (c i)).flatten=bs.val
    have maps : (List.ofFn values)=source.map Reports.Row.bits := by
      apply List.ext_getElem (by simp [len])
      intro j hj hk
      simp only [List.getElem_ofFn,List.getElem_map,values]
    simp_rw [live]
    rw [maps,← List.flatMap_def,show source=Reports.rebit rows bs.val from rfl,OAI.Computability.BorderVNP.FiniteEvaluator.Reports.bits_rebit,List.take_of_length_le bs.property.le]

/-- Reading the corresponding row in the physical tape recovers the supplied
matrix in the exact order seen by the scalar routine. -/
theorem matrixEquiv_read (rows : List Reports.Row)
    (sized : ∀ i : Fin rows.length, rows[i].bits.length=d*Fintype.card F) (c : Matrices F d rows) (i : Fin rows.length) :
    ((Reports.rebit rows (matrixEquiv F d rows sized c).val)[i.val]'(by simp)).bits=stream F (c i) :=
  fields_read F d rows sized c i

end FiniteEvaluator.TaskReadback

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorTaskOutput
section
/-! # The exact intermediate RAM of every returned finite report history

Each actual task return came from a published seven-word task table on its
own observed scalar-report bits. The supplemental splice writes the final
RAM from that specific table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.TaskReadback

open VPVNP.BurstRAM RoutingISA CellPacket.Supplement
open scoped Classical


variable {w n b h K s : ℕ} {F : Type*} [Fintype F]
  (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (Y : CubePacket.Inputs n b h K s F)
  (report : Reports.Layout) (rows : List Reports.Row) (tasks : TypedTaskBuilder.Layout)
  (supp : ℕ → Batch.Cell) (count controls : ℕ) (bank : Bank w) (mem : Memory w)
  (start : Setup pub mem report rows tasks supp count controls)
  {packet cell deck stop : ℕ} (placed : Placement pub Y report rows tasks supp count packet cell deck stop)
  (original : CubePacket.Prepared Y pub mem)

include start placed original in
/-- Reconstruction from any native return of the report, task writer and splice.
The recovered prefix and its published data are at the real cutoff immediately
before that splice. -/
theorem return_image (x : Evaluator.Returns prepareTasks pub mac bank mem) :
    let stream := x.val.1.flatMap TeamRAM.Event.choices
    ∃ middle : Memory w, readings middle=tasks.published (Reports.image report (Reports.rebit rows stream) (readings mem)) ∧
      x.val.2.2=Batch.written middle supp count := by
  let tape : ReportTape rows := ⟨_,choices_length pub mac report rows tasks supp count controls bank mem start x⟩
  obtain ⟨fields,room,launch⟩ := start.typed tape
  have inputs := OAI.Computability.BorderVNP.FiniteEvaluator.Reports.rebit_inputs report report.headers rows (readings mem) tape.val tape.property.symm.le start.headers start.rooms start.apart
  obtain ⟨_,_,_,_,_,_,_,⟨middle,image,writes⟩,unique⟩ := run_image pub mac Y report (Reports.rebit rows tape.val)
    tasks supp count controls (placed.rebit pub Y report rows tasks supp count tape) bank mem original start.ptr
    ((Reports.rebit_length rows tape.val) ▸ start.seed) start.frame start.control
    ((Reports.rebit_length rows tape.val) ▸ start.endHeaders) inputs fields room launch
  have same : x.val.1.flatMap TeamRAM.Event.choices=(Reports.rebit rows tape.val).flatMap Reports.Row.bits := by
    rw [OAI.Computability.BorderVNP.FiniteEvaluator.Reports.bits_rebit,List.take_of_length_le tape.property.le]
  exact ⟨middle,image,(unique _ _ _ x.property same).2.2.trans writes⟩

end FiniteEvaluator.TaskReadback

end BorderVNP
end Computability
end OAI
end
end
end

-- CLEAN MODULE OAI.Compact.P098
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.FiniteEvaluatorCubeGroupLow
section


/-! # Survival of the original packed geometry in each native owner callback

The genuine packet and singleton scatter starts above the geometry. The
vertex append follows both banks, and the local checker touches its subtotal
and descriptor arrays. Consequently any returning row preserves every word
below the subtotal base even for private choices different from a supplied witness.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.Owned
open BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows BorderVNP.Cube.Padding.Banks
open BorderVNP.Cube.TeamRowSources BorderVNP.Cube.Tally VPVNP.BurstRAM RoutingISA RoutingISA.OwnedStages
open scoped Classical

private theorem scattered_low {n d blocks b h K s w : ℕ} (D : PacketRowData n d blocks b h K s) (S : SideData n d blocks b h)
    (m : Memory w) (x : ℕ) (packet : x < D.base) (single : x < S.bank) : scattered D S m x = m x := by
  let st := D.before m (packetTrials n d blocks)
  let lo := D.singletonRow D.pair.val.1 D.pair.val.2 S.bank st.sel st.cross S.value
  let next := lo.before st.mem (singlePairTrials n d)
  let hi := D.singletonRow D.pair.val.2 D.pair.val.1 S.bank st.sel next.1 S.value
  change (hi.before next.2 _).2 x = _
  rw [hi.final_outside _ _ x (.inl single)]
  change (lo.before st.mem _).2 x = _
  rw [lo.final_outside _ _ x (.inl single)]
  exact D.before_invariant m (fun u => u x=m x) rfl (fun p _ z old =>
    (D.visit_outside p z x (.inl (packet.trans_le (Nat.le_add_right ..)))).trans old) _ le_rfl

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout} {A : Data n l.d blocks b h K s}
variable {owner : Fin l.d → ℕ} {power base stop actual claimed : ℕ} {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ}
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {original m mt : Memory w} {r t : Bank w}
variable (P : PhysicalSetup A owner power base stop actual claimed rows pub original)

include P in
theorem low_banks : actual ≤ A.packetBase ∧ A.packetBase ≤ A.singleBase ∧ A.singleBase ≤ base := by
  exact ⟨(Nat.le_add_right ..).trans (P.checker.beforeClaim.trans ((Nat.le_add_right ..).trans P.checker.beforeBank)),
    (Nat.le_add_right ..).trans P.allocation.orderPackets,(Nat.le_add_right ..).trans P.allocation.orderSingles⟩

include P in
private theorem strict_low (p : Symbols l.d) (high : Bool) (own : owner (oriented p high).1=l.teamID)
    (same : ∀ a ∈ source l power n, m a=original a)
    (cursor : readings r 7=base+3*vertexPrefix l (wordOwner owner) n blocks (key (oriented p high)))
    (prep : TeamRowPrepare.ReadyRow l (readings m) (key (oriented p high)) (.ofWords r m))
    {es} (run : Runs pub mac (strictRole n b h K s) r m es t mt) : ∀ x < actual, mt x=m x := by
  let q := key (oriented p high)
  let out := base+3*vertexPrefix l (wordOwner owner) n blocks q
  let D := A.packet p high (l.view q) (l.crossing q)
  let S := A.side power l.header out
  obtain ⟨subtotal,packet,single⟩ := low_banks P
  have before : base ≤ out := Nat.le_add_right ..
  have room := P.strictRoom p high own
  have ready := strict_ready P.seed P.allocation p high r out cursor before room same prep (P.selectorWords p high own) (P.crossingWords p high own)
  have sep (a : ℕ) (ha : a ∈ source l power n) : a < out ∨ out+(2*blocks*(l.d.choose 2)^n)*(3*2^n) ≤ a :=
    (P.allocation.outside ha).elim (fun lo => .inl (lo.trans_le (packet.trans (single.trans before)))) (fun hi => .inr (room.trans hi))
  obtain ⟨dem,sup,_,_,ret,_⟩ := strict_return_sound D S ready actual claimed rows (P.image.transfer same) P.checker
    P.labelsFit P.packetFit P.capFit sep P.checkSafe run
  let E := D.withWords dem sup
  obtain ⟨u,mu,side,check⟩ := ret.stages
  intro x lower
  have lo := lower.trans_le subtotal
  have head : A.packetBase ≤ LocalRow.head (layout E S.power S.header) n b h K s := LocalRow.bank_le_head (layout E S.power S.header) n b h K s
  have vertex := (OwnedVertex.rowImage_frame (blocks := blocks) E.axis E.pair E.high E.base E.stride (selectorWidth n K h)
    S.out (readings (scattered E S m)) (packetTrials n l.d blocks)).2 x (lo.trans_le (packet.trans (single.trans before)))
  exact Fin.ext ((check.outside x ⟨.inl lower,.inl (lo.trans_le head)⟩).trans
    ((congrFun side.image x).trans (vertex.trans (congrArg Fin.val (scattered_low E S m x lo (lo.trans_le packet))))))

include P in
private theorem diagonal_low (g : Fin l.d) (same : ∀ a ∈ source l power n, m a=original a)
    (prep : TeamRowPrepare.ReadyRow l (readings m) (key (g,g)) (.ofWords r m))
    {es} (run : Runs pub mac (diagonalRole n b h K s) r m es t mt) : ∀ x < actual, mt x=m x := by
  let L := rowLayout A l power
  let q := key (g,g)
  let D := A.single g g (l.view q) (l.crossing q)
  have ready := diagonal_ready P.seed P.allocation g r ((Nat.le_add_right ..).trans P.capacity) same prep
  have protect : OwnedStages.Protected L n (pub 0).val (source l power n) := by
    change OwnedStages.Protected _ _ (readings pub 0) _
    rw [P.seed.frame]
    exact frame_protected
  obtain ⟨gs,u,mu,hs,rfl,stage,checker⟩ := CellDispatch.seq_split run
  let E := D.withTape (ChoiceTape.extend (gs.flatMap TeamRAM.Event.choices))
  obtain ⟨_,_,held,_,_,image⟩ := singleStage_recover pub mac L D (source l power n) r m ready.entry
    ready.selector ready.crossing ready.loaded ready.fit ready.prepared ready.fields.1 ready.fields.2 ready.labels
    ready.bank ready.room.frameFit ready.room.keys ready.room.allocation stage
  change mu = (E.before m (singlePairTrials n l.d)).2 at image
  have keep x (hx : x ∈ source l power n) : mu x=m x :=
    (congrFun image x).trans (E.before_source m (D.prepared_withTape _ m ready.prepared) _ x hx)
  have input := (P.image.transfer same).transfer keep
  have en := ready.entry.keep held
  have checked := (LocalRow.diagonalChecked_run pub mac u mu L A.axis g b h K s actual claimed A.select rows
    (protect.loaded ready.loaded keep) input.actualAt input.claimedAt input.table P.checker rfl P.labelsFit P.capFit
    en.zero en.one en.axis en.left en.right).sound checker
  obtain ⟨subtotal,packet,_⟩ := low_banks P
  have head : A.packetBase ≤ LocalRow.head L n b h K s := LocalRow.bank_le_head L n b h K s
  intro x lower
  exact (Fin.ext (checked.2.outside x ⟨.inl lower,.inl (lower.trans_le (subtotal.trans head))⟩)).trans
    ((congrFun image x).trans (E.final_outside _ _ x (.inl (lower.trans_le (subtotal.trans packet)))))

include P in
/-- The complete strict or diagonal callback preserves the packed geometry below
the local subtotal, on every actual return with the publicly assigned owner. -/
theorem role_low (v : Fin l.d × Fin l.d) (own : owner v.1=l.teamID)
    (same : ∀ a ∈ source l power n, m a=original a)
    (cursor : readings r 7=base+3*vertexPrefix l (wordOwner owner) n blocks (key v))
    (prep : TeamRowPrepare.ReadyRow l (readings m) (key v) (.ofWords r m))
    {es} (run : Runs pub mac (if v.1=v.2 then diagonalRole n b h K s else strictRole n b h K s) r m es t mt) :
    ∀ x < actual, mt x=m x := by
  rcases v with ⟨u,z⟩
  change Runs pub mac (if u=z then _ else _) _ _ _ _ _ at run
  rcases lt_trichotomy u z with less|rfl|greater
  · rw [ite_eq_right less.ne] at run
    exact strict_low P ⟨(u,z),less⟩ false own same cursor prep run
  · rw [ite_eq_left rfl] at run
    exact diagonal_low P u same prep run
  · rw [ite_eq_right greater.ne'] at run
    exact strict_low P ⟨(z,u),greater⟩ true own same cursor prep run

end FiniteEvaluator.CubeTriple

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedHistoryNamedState
section


/-! # Canonical physical state of the shared shortening traversal

At a given node the program can examine only the bits stored by its child
frames. The semantic state therefore retains all of those assigned bits, the
actual sparse row names of its pack, and the accompanying local records.
This makes a motion tie depend on the same concrete arrays in the circuit
and in the tensor history, including values in unused payload positions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Packing Shortening Shortening.Adaptive Epoch Physical VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

/-- A placed pack, the actual sparse names used to read it, all assigned public
pins, and the per-node metadata needed for its local site computations. -/
structure NamedState (D : ℕ) (P : Type) (bits : P → ℕ) (K : Type*) (lev V E : ℕ)
    (Pins : Type) (Payload : Type*) where
  /-- Actual layout and field tables at this node. -/
  placed : PlacedPack D P bits K (Cube D) lev
  /-- The stable rows, including the site of each padded cable slot. -/
  names : Directory placed V E
  /-- The entire bit assignment emitted by the shared program. -/
  words : Pins → Bool
  /-- Retained local computation and any further site data. -/
  payload : Payload

namespace NamedState

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
    {lev V E : ℕ → ℕ} {W : ℕ → Type} {Extra : ℕ → Type*}
    {B : Fin b → Type} [∀ i, Fintype (B i)] [∀ j, Fintype (W j)]
    {w : ℕ → ℕ} (e : PaidIdentity K D m)

/-- An arbitrary level of the named public history. -/
abbrev At (j : ℕ) := NamedState D (Port k P j) (width bits k j) K (lev j) (V j) (E j) (W j) (Extra j)

variable {good : ∀ j, At (D := D) (K := K) (lev := lev) (V := V) (E := E)
    (W := W) (Extra := Extra) (k := k) (bits := bits) j → Prop}

/-- Admissible stored rows. An invariant is imposed only on states used in the physical traversal. -/
abbrev Admissible (good : ∀ j, At (D := D) (K := K) (lev := lev) (V := V) (E := E)
    (W := W) (Extra := Extra) (k := k) (bits := bits) j → Prop) (j : ℕ) := {x // good j x}

variable (stage : ∀ (i : Fin b) (c : Fin k → Admissible good i.val),
    Stage m (B i) (lev (i.val+1)) (fun j => (c j).val.placed))
    (room : ∀ i c a, (stage i c).matched a < 2^w i.val)
    (kernel : Steps k b W (Pin (Cube D) B lev e.count w))
    (names : ∀ i c (hist : (stage i c).Index e),
      Directory ((stage i c).result e hist) (V (i.val+1)) (E (i.val+1)))
    (extra : ∀ i c, (stage i c).Index e → Extra (i.val+1))

/-- Exact input guess assignment of one selected physical histogram. -/
noncomputable def guess (i : Fin b) (c : Fin k → Admissible good i.val) (hist : (stage i c).Index e) :
    Pin (Cube D) B lev e.count w i.val → Bool :=
  (fields (I := Cube D) (B := B) (depth := lev) (e := e) w i).symm
    ((BankCircuit.branches e (stage i c).matched (room i c)).symm hist).val

/-- Evaluate the actual kernel on the child pin assignments, and save the resulting
array together with the physical network and sparse names on that histogram. -/
noncomputable def save (i : Fin b) (c : Fin k → Admissible good i.val) (hist : (stage i c).Index e) :
    At (D := D) (K := K) (lev := lev) (V := V) (E := E) (W := W) (Extra := Extra)
      (k := k) (bits := bits) (i.val+1) :=
  let d := names i c hist
  let x := Sum.elim (fun p : Fin k × W i.val => (c p.1).val.words p.2) (guess e stage room i c hist)
  ⟨((stage i c).result e hist).dense d.cables,d.dense,(kernel i.val i.isLt).eval x ∘ Sum.inl,extra i c hist⟩

/-- The saved pin array is the actual output of this kernel evaluation at the child
arrays and histogram bits. A consumer may read any of its indices, including padding. -/
theorem save_words (i : Fin b) (c : Fin k → Admissible good i.val) (hist : (stage i c).Index e) :
    (save e stage room kernel names extra i c hist).words =
      (kernel i.val i.isLt).eval (Sum.elim (fun p : Fin k × W i.val => (c p.1).val.words p.2)
        (guess e stage room i c hist)) ∘ Sum.inl := rfl

/-- The saved site injection is exactly the site injection computed on this branch. -/
theorem save_sites (i : Fin b) (c : Fin k → Admissible good i.val) (hist : (stage i c).Index e) :
    (save e stage room kernel names extra i c hist).names.sites = (names i c hist).sites := rfl

variable (closed : ∀ i c q, good (i.val+1) (save e stage room kernel names extra i c q))

/-- The admissible normalized program that advances the same assigned words as the circuit.
Its sole closure requirement concerns the exact output just computed at this histogram. -/
noncomputable def program : Normalized.Program (B := B) e
    (fun n (x : Admissible good n) => x.val.placed) where
  stage := stage
  advance i c q := ⟨save e stage room kernel names extra i c q,closed i c q⟩
  sound i c q :=
    let s := (stage i c).result e q
    let d := names i c q
    ⟨s.dense_tensor d.cables,s.dense_length d.cables,s.dense_concentration d.cables⟩

/-- Every actual physical histogram of the named program fits the supplied word widths. -/
theorem fits : (program e stage room kernel names extra closed).Fits w := room

/-- Equality to the actual stored pin vector enforces every payload bit,
including the unspecified entries of the sparse mathematical row relation. -/
def represents : Represents (Admissible good) W := fun _ y x => y = x.val.words

/-- Once the actual occupied reconstruction kernel checks the profile counts on these
named admissible inputs, its successor semantics on the full assigned state is exact by
construction. In particular this does not require deterministic motion selection on any
other representative of the same physical pack. -/
theorem correct (guards : ∀ (i : Fin b) (c : Fin k → Admissible good i.val)
    (g : Pin (Cube D) B lev e.count w i.val → Bool),
    ((kernel i.val i.isLt).eval (Sum.elim (fun p : Fin k × W i.val => (c p.1).val.words p.2) g) (.inr ()) = true
      ↔ BankCircuit.Accepted e (stage i c).matched (fields (e := e) w i g))) :
    let F := program e stage room kernel names extra closed
    LocalCorrect (F.codec (fits e stage room kernel names extra closed)) (represents (good := good)) kernel := by
  let F := program e stage room kernel names extra closed
  let hF : F.Fits w := room
  constructor
  · intro j hj c y g hy
    have he : y = fun a => (c a).val.words := funext hy
    subst y
    exact (guards ⟨j,hj⟩ c g).trans (F.word_image hF ⟨j,hj⟩ c g).symm
  · intro j hj c y g q hy hq
    have he : y = fun a => (c a).val.words := funext hy
    subst y
    subst g
    rfl

end NamedState
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.W0028
section


-- SOURCE OAI.Computability.BorderVNP.ShortenEnrichedStages
section
/-!
# Installing selected physical stages on enriched public states

An admissible state may retain its full public words and sparse directories.
The geometric view of those states suffices to install the prescribed
selection. A receipt from a particular Boolean kernel supplies the same
properties for that kernel's own stage, without selecting the placement again.
Every attained histogram remains in the next source catalog after dense saving.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Cover.Frame Epoch Hecke Shortening Shortening.Adaptive Shortening.Framed Packing Catalog Physical
open scoped Classical BorderVNP.Epoch.Cube

variable {D m b k d old : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ}

namespace SourceTemplate

/-- Quantitative and geometric consequences of the very receipt returned by
the node. Eliminating the scheduled depth equality preserves the input rows,
the particular stage and all of its successor histograms. -/
theorem receiptAt_spec (src : SourceTemplate e h H ν S) {he : old = d+2*src.word}
    {child : Fin k → PlacedPack D P bits K (Cube D) old} {hk : 0 < k}
    {sel : src.SelectionAt he child hk} {dir : CableSlots (raw child)} {s : Stage m src.bins.Bin d child}
    (receipt : src.ReceiptAt he child hk sel dir s) :
    s.rowCount = dir.rows ∧ (∀ x, (s.slot x).val = (dir.number x).val) ∧
    Nonempty (Stage.Measurements s hk H ν src.mean src.motion) ∧ s.RecordFactor e src.record ∧
    ∀ q : s.Index e, PlacedAt (src.bins.successorSites src.word e) h (s.result e q) := by
  subst old
  obtain ⟨r⟩ := receipt
  exact ⟨by rw [r.trace.realizes]; rfl,fun x => by rw [r.trace.realizes]; rfl,
    ⟨r.measure⟩,r.records,r.closure⟩

end SourceTemplate

namespace SourcePath

variable (p : SourcePath b e h H ν) (last high : ℕ) {A : ℕ → Type*}
    (view : ∀ j, A j → PlacedPack D (Port k P j) (width bits k j) K (Cube D) (p.asPath.depth last high j))
    (hk : 0 < k)

/-- Consequences for the same stage computed on an enriched child tuple.
The destination names may be those chosen by the serializer on each branch. -/
structure InstalledStage (i : Fin b) (c : Fin k → A i.val)
    (sel : (p.pattern i).SelectionAt (p.stepDepth last high i) (fun j => view i.val (c j)) hk)
    (dir : CableSlots (raw fun j => view i.val (c j)))
    (s : Stage m (p.pattern i).bins.Bin (p.asPath.depth last high (i.val+1)) (fun j => view i.val (c j))) : Prop where
  /-- Literal selection, input cable names, placement and estimates. -/
  receipt : (p.pattern i).ReceiptAt (p.stepDepth last high i) (fun j => view i.val (c j)) hk sel dir s
  /-- The public input rectangle has the prescribed size. -/
  capacity : s.rowCount = dir.rows
  /-- The input row of every occupied cable is preserved. -/
  slots : ∀ x, (s.slot x).val = (dir.number x).val
  /-- Measured shortening on the actual selected step. -/
  measure : Nonempty (Stage.Measurements s hk H ν (p.pattern i).mean (p.pattern i).motion)
  /-- Local record growth on each attainable histogram. -/
  records : s.RecordFactor e (p.pattern i).record
  /-- The actual dense cable order stays in the successor catalog. -/
  saved : ∀ (q : s.Index e) (rows : ℕ) (slot : (s.result e q).pack.layout.Edge ↪ Fin rows),
    PlacedAt (p.catalog (i.val+1)) h ((s.result e q).dense slot)

/-- Recover every geometric stage property directly from a supplied physical
receipt. The stage can be the particular one produced by the named kernel. -/
theorem installed_of_receipt (i : Fin b) (c : Fin k → A i.val)
    (sel : (p.pattern i).SelectionAt (p.stepDepth last high i) (fun j => view i.val (c j)) hk)
    (dir : CableSlots (raw fun j => view i.val (c j)))
    (s : Stage m (p.pattern i).bins.Bin (p.asPath.depth last high (i.val+1)) (fun j => view i.val (c j)))
    (r : (p.pattern i).ReceiptAt (p.stepDepth last high i) (fun j => view i.val (c j)) hk sel dir s) :
    p.InstalledStage last high view hk i c sel dir s := by
  obtain ⟨capacity,slots,measure,records,closed⟩ := (p.pattern i).receiptAt_spec r
  refine ⟨r,capacity,slots,measure,records,?_⟩
  intro q rows slot
  rw [p.next i]
  exact placedAt_dense _ (closed q) slot

/-- Install prescribed circuit selections and original cable slots for every
tuple of enriched admissible states of the finite source schedule. -/
theorem enrichedStages
    (floors : ∀ i : Fin b, (p.pattern i).floor ≤ p.asPath.depth last high (i.val+1))
    (ready : ∀ (i : Fin b) (c : A i.val), PlacedAt (p.catalog i.val) h (view i.val c))
    (sel : ∀ (i : Fin b) (c : Fin k → A i.val),
      (p.pattern i).SelectionAt (p.stepDepth last high i) (fun j => view i.val (c j)) hk)
    (dir : ∀ (i : Fin b) (c : Fin k → A i.val), CableSlots (raw fun j => view i.val (c j))) :
    ∃ stage : ∀ (i : Fin b) (c : Fin k → A i.val),
        Stage m (p.pattern i).bins.Bin (p.asPath.depth last high (i.val+1)) (fun j => view i.val (c j)),
      ∀ i c, p.InstalledStage last high view hk i c (sel i c) (dir i c) (stage i c) := by
  have run (i : Fin b) (c : Fin k → A i.val) : ∃ s, p.InstalledStage last high view hk i c (sel i c) (dir i c) s := by
    obtain ⟨s,_,_,_,⟨r,_⟩,_⟩ := (p.pattern i).installAt (p.stepDepth last high i) (floors i) hk
      (fun j => view i.val (c j)) (fun j => ready i (c j)) (sel i c) (dir i c)
    exact ⟨s,p.installed_of_receipt last high view hk i c (sel i c) (dir i c) s r⟩
  choose stage receipt using run
  exact ⟨stage,receipt⟩

end SourcePath

namespace NamedState

variable {lev V E w : ℕ → ℕ} {W : ℕ → Type} [∀ j, Fintype (W j)] {Extra : ℕ → Type*}
    {B : Fin b → Type} [∀ i, Fintype (B i)]
    {good : ∀ j, At (D := D) (K := K) (lev := lev) (V := V) (E := E) (W := W)
      (Extra := Extra) (k := k) (bits := bits) j → Prop}
    (stage : ∀ (i : Fin b) (c : Fin k → Admissible good i.val), Stage m (B i) (lev (i.val+1))
      (fun j => (c j).val.placed))
    (room : ∀ i c a, (stage i c).matched a < 2^w i.val)
    (kernel : Steps k b W (Pin (Cube D) B lev e.count w))
    (names : ∀ i c (q : (stage i c).Index e), Directory ((stage i c).result e q) (V (i.val+1)) (E (i.val+1)))
    (extra : ∀ i c, (stage i c).Index e → Extra (i.val+1))
    (closed : ∀ i c q, good (i.val+1) (save e stage room kernel names extra i c q))

/-- The sparse destination cables used by the actual named save satisfy the
full directory contract for enriched execution and physical record replay. -/
noncomputable def savedDirectory : (program e stage room kernel names extra closed).SaveNames where
  capacity := fun i _ _ => E (i.val+1)
  number := fun i c q => (names i c q).cables
  stored := fun _ _ _ => rfl

end NamedState
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEnrichedRecordClosure
section
/-!
# Per-tile record bounds for named dense saves

The installed histogram determines the prior and payload fields of its
successor before any program-wide traversal is chosen. Sorting the result
under the actual destination cable names preserves these fields and their
charges on each tile.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Epoch Epoch.Round Shortening Packing
open scoped Classical BorderVNP.Epoch.Cube

namespace Stage

variable {D m k d d' V E C : ℕ} [NeZero D] {K : Type*} [Field K]
    {B P : Type} [Fintype B] [Fintype P] {bits : P → ℕ}
    {child : Fin k → PlacedPack D P bits K (Cube D) d} (s : Stage m B d' child)
    (e : PaidIdentity K D m) (hist : s.Index e) (dir : Directory (s.result e hist) V E)

/-- The record fields actually sewn from the children and saved under the
selected destination cable directory. -/
noncomputable def namedSaveFields (data : ∀ i, RecordData (child i).pack.layout) :
    RecordData ((s.result e hist).dense dir.cables).pack.layout where
  prior := s.resultPrior e hist (fun i => (data i).prior)
  payload := s.resultPayload e hist (fun i => (data i).payload)

/-- Both record modes preserve the stage's factor under its named dense save.
The bound holds for the specific sewn fields, including every retained prior
record and private payload charged by the selected histogram. -/
theorem namedSaveFields_within (cert : s.RecordFactor e C) (ex : Bool) (T : ℕ)
    (data : ∀ i, RecordData (child i).pack.layout) (old : ∀ i, RecordsWithin (child i) (data i) ex T) :
    RecordsWithin ((s.result e hist).dense dir.cables) (s.namedSaveFields e hist dir data) ex (C*k*T) := by
  let out := s.result e hist
  let prior := s.resultPrior e hist (fun i => (data i).prior)
  let payload := s.resultPayload e hist (fun i => (data i).payload)
  have bounded := cert hist ex (fun i => (data i).prior) (fun i => (data i).payload) (T-1) (fun i t => by
    have ht := old i t
    change localRecords (child i).pack.layout ex _ _ (fun v => productAddress d ((child i).site v) = t) ≤ T-1
    omega)
  have hc : C*k*(1+(T-1)) = C*k*T := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · simp [hk]
    · have ht := old ⟨0,hk⟩ 1
      have : 1+(T-1) = T := by omega
      rw [this]
  intro t
  let test (v : out.pack.layout.Site) := productAddress d' (out.site v) = t
  have he := Names.localRecords_denseLayout out.pack.layout dir.cables ex prior payload test
  exact (congrArg (1+·) he).le.trans ((bounded t).trans_eq hc)

/-- Existence form of the local record invariant for arbitrary admissible
children and the literal destination directory selected at this histogram. -/
theorem namedSave_records (cert : s.RecordFactor e C) (ex : Bool) (T : ℕ)
    (old : ∀ i, ∃ data, RecordsWithin (child i) data ex T) :
    ∃ data, RecordsWithin ((s.result e hist).dense dir.cables) data ex (C*k*T) := by
  choose data within using old
  exact ⟨_,s.namedSaveFields_within e hist dir cert ex T data within⟩

end Stage

/-- Expanded records over the true product tiles pay for every occupied cable
bit. This bound applies also to uncharged and zero-width cables. -/
theorem widths_of_recordsWithin {D lev cap : ℕ} {P I : Type} [Fintype P] [Fintype I]
    {bits : P → ℕ} {K : Type*} (p : PlacedPack D P bits K I lev) (data : RecordData p.pack.layout)
    (within : RecordsWithin p data true cap) :
    (∑ c, p.pack.layout.width c) ≤ Fintype.card (I → Deck (lev+1))*cap :=
  PublicCapacity.totalWidth_le_records p.pack.layout (fun v => productAddress lev (p.site v))
    data.prior data.payload cap fun t => (Nat.le_add_left _ 1).trans (within t)

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeTraversalLow
section
/-! # Original geometry through the complete native field traversal

Every actual private role trace preserves the packed words below its subtotal.
The complete owned-group program writes the physical vertex count at frame
slot 46. The preceding fixed deck installer writes above the entire input.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.TeamRows BorderVNP.Cube.Padding.Banks
open BorderVNP.Cube.TeamRowSources BorderVNP.Cube.Tally VPVNP.BurstRAM RoutingISA
open DiagonalTallyPacketEmit (Frame)




variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout} {A : Data n l.d blocks b h K s}
variable {owner : Fin l.d → ℕ} {power base stop actual claimed : ℕ} {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ}
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {original mt : Memory w} {r t : Bank w} {es : List (TeamRAM.Event w)}
variable (P : PhysicalSetup A owner power base stop actual claimed rows pub original)

include P in
/-- Every returning traversal retains all original geometry below its local
subtotal, except the genuine final store of the vertex count. -/
theorem native_return_low (run : Runs pub mac (ownedGroups n b h K s) r original es t mt) :
    ∀ a < actual, a ≠ l.frame+46 → mt a=original a := by
  let J (mem : Memory w) := ∀ a < actual, mem a=original a
  obtain ⟨H,_,_,before,finish⟩ := native_return_induction P J (fun _ _ => rfl)
    (fun v _ _ _ _ _ own same cur prep role old a low => (role_low P v own same cur prep role a low).trans (old a low)) run
  intro a low distinct
  rw [finish]
  exact (publishVertexCount_other _ _ _ _ distinct).trans (before a low)

variable {F : Type*} [Fintype F] (table : TableEntry n b h K s → F) (f : Frame) (fresh : ℕ)
local notation "ptr" => CubeConstants.idBase fresh n b h K s

include P in
/-- The original geometric word is unchanged through both the fixed table
initializer and the entire variable-length private traversal on every return. -/
theorem install_groups_low
    (place : deckStart l power n stop ≤ fresh)
    (address : CubeConstants.arenaEnd fresh (CubeDeck.entry table)<2^w)
    (wide : CubeDeck.minimumWidth F n b h K s ≤ w)
    (fields : CubeConstants.Fields (CubeConstants.inArena f fresh n b h K s) (pub 0).val ptr (readings original))
    (run : Runs pub mac (installGroups table) r original es t mt) :
    ∀ a < actual, a ≠ l.frame+46 → mt a=original a := by
  obtain ⟨_,_,u,start,_,_,installed,⟨groups⟩,_,same⟩ := install_groups_sound P table f fresh place address wide fields run
  have across := native_return_low (setup_transfer P same) groups.runs
  obtain ⟨low,pack,single⟩ := low_banks P
  have stopLe : stop ≤ fresh := (le_max_left ..).trans place
  have baseLe : base ≤ stop := (Nat.le_add_right ..).trans P.capacity
  have room : (pub 0).val+112 ≤ fresh := by
    change readings pub 0+112 ≤ fresh
    rw [P.seed.frame]
    exact P.allocation.frame.trans (pack.trans (single.trans (baseLe.trans stopLe)))
  obtain ⟨_,_,_,boot,_,_,keep,_⟩ := CubeDeck.install_run table f fresh pub mac r original room address wide fields
  obtain ⟨_,_,rfl⟩ := installed.unique_of_deterministic (OAI.Computability.BorderVNP.RoutingISA.LocalRow.detOfUnsigned _ (CubeConstants.install_unsigned _).1) boot
  intro a ha ne
  exact (across a ha ne).trans (keep a (ha.trans_le (low.trans (pack.trans (single.trans (baseLe.trans stopLe))))))

end FiniteEvaluator.CubeTriple

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomSupplementRows
section
/-! # Charging the actual supplemental list to distinct retained birth boxes

Every marked source in the final cell's stable list was an immutable one-copy
factor in an original birth site. Its equality costs one sparse row, regardless
of multiplicity. A second contribution of one row per original description
pins its unused suffix. Both fit in the actual public record load of the cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open Crossing Shortening CellSparse Inherited
open scoped Classical

private theorem factor_pos (f : Factor) : 0 < (Packet.factor f).length := by
  cases f <;> simp [Packet.factor]

private theorem payload_length (fs : List Factor) : fs.length ≤ (fs.flatMap Packet.factor).length := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.length_cons,List.flatMap_cons,List.length_append]
    have hh := factor_pos f
    omega

/-- Retention changes neither the ordering nor the bytes of any immutable private
one-copy table. -/
theorem retention_boxes {a s : Site} (p : a.Retention s) : s.boxes = a.boxes := by
  induction p with
  | refl => rfl
  | layer prev cuts read cover ih => exact ih
  | forced prev read ih => exact ih

/-- One body containing the staged factors pays for all of its weighted source
rows and its private suffix record. -/
theorem source_count_le_static {s : Site} (body original : List Factor)
    (one : s.boxes = [body]) (stored : original.length ≤ body.length) :
    count original+1 ≤ s.staticNodes := by
  have hc := BottomGridBank.count_le_length original
  have hp := payload_length body
  have hh : body.length+1 ≤ (Packet.fieldList (Packet.fieldList Packet.factor) s.boxes).length := by
    rw [one]
    simp [Packet.fieldList] at *
    omega
  unfold Site.staticNodes
  omega

variable {D : ℕ} {P J : Type} [Fintype P] [Fintype J] {bits : P → ℕ}
variable (N : Network D P bits) (cell : N.Site → ℕ) (program : N.Site → Site)
variable (host : J ↪ N.Site) (bundle : J → Bundle) (c : ℕ)

omit [Fintype J] in
/-- The actual supplemental row count of any stable owner sublist is bounded by the
installed local history budget. Every participating fine host occurs once. -/
theorem supplemental_rows_le (origins : List J) (nd : origins.Nodup) (owned : ∀ j ∈ origins, cell (host j) = c)
    (source : ∀ j ∈ origins, ∃ (birth : Site) (body : List Factor), Nonempty (birth.Retention (program (host j))) ∧
      birth.boxes = [body] ∧ (bundle j).factors.length ≤ body.length) :
    ((origins.map bundle).map (fun b => count b.factors)).sum + (origins.map bundle).length ≤
      localRecords N false (fun v => (program v).staticNodes) (fun v => (program v).expandedLoad)
        (fun v => cell v = c) := by
  let f := fun j => count (bundle j).factors+1
  have countRows : ((origins.map bundle).map (fun b => count b.factors)).sum + (origins.map bundle).length =
      (origins.map f).sum := by
    have eq (xs : List J) : ((xs.map bundle).map (fun b => count b.factors)).sum + (xs.map bundle).length =
        (xs.map f).sum := by
      induction xs with
      | nil => rfl
      | cons j js ih =>
        simp only [List.map_cons,List.sum_cons,List.length_cons] at *
        dsimp only [f] at *
        omega
    exact eq origins
  rw [countRows,← List.sum_toFinset f nd]
  let weight := fun v => if cell v = c then boxCost false (program v).staticNodes (program v).expandedLoad else 0
  have each (j) (hj : j ∈ origins.toFinset) : f j ≤ weight (host j) := by
    have hm := List.mem_toFinset.mp hj
    obtain ⟨birth,body,⟨r⟩,hb,hs⟩ := source j hm
    have h := source_count_le_static body (bundle j).factors ((retention_boxes r).trans hb) hs
    simp only [weight,owned j hm,ite_true,boxCost,recordCost,Bool.false_eq_true,ite_false,Nat.add_zero]
    exact h.trans (Nat.le_add_right _ _)
  have sub := Finset.sum_le_sum each
  rw [← Finset.sum_map origins.toFinset host weight] at sub
  have full := sub.trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
  apply full.trans
  unfold localRecords
  have first : (∑ v, weight v) = testedWidth (fun v => boxCost false (program v).staticNodes (program v).expandedLoad)
      (fun v => cell v = c) := by
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : cell v = c <;> simp [weight,h]
  rw [first]
  exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

omit [Fintype P] in
/-- The sparse use bits of the actual sorted cell list, with no density
requirement on that sublist, fit inside its local expanded site storage. -/
theorem supplemental_uses_le {s : ℕ} (siteID : N.Site ↪ Fin s)
    (operands : RetainedOperands N cell program siteID host bundle)
    (cap : ∀ j, count (bundle j).factors ≤ (bundle j).header.cap)
    (stride : ∀ j, (bundle j).header.stride = bottomStride (bundle j).header.orig (bundle j).header.cap)
    (origins : List J) (nd : origins.Nodup) (owned : ∀ j ∈ origins, cell (host j) = c) :
    ((origins.map bundle).map Bundle.useBits).sum ≤ CellAddresses.siteSize N cell c (fun v => (program v).size) := by
  let f := fun j => (bundle j).useBits
  have h := owned_report_le N cell program siteID host bundle operands c cap stride
  simp only [List.map_map]
  change (origins.map f).sum ≤ _
  rw [← List.sum_toFinset f nd]
  let p := fun j => cell (host j) = c
  have member : ∀ j ∈ origins.toFinset, p j := fun j h => owned j (List.mem_toFinset.mp h)
  rw [← Finset.sum_subtype_of_mem f member]
  exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans (h.1.trans h.2)

end Packing.BottomReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteProfileRouteSources
section
/-! # Routing sources at the end of the finite processor's actual profile prefix

The copied positive header and the public geometry do not alter the original processor
inputs or broadcast fields. The finite pin initializer writes the prescribed substituted
bank. All 112 ordinary and extended frame fields are read back on this same return.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction PackedHistoryCircuit


variable {R r lit link inner n w o nt ng : ℕ} {Edge : Type} {Q Γ : Type} {K : Type*} [Field K]
variable (G : Wiring R r lit 0 link inner n Edge) (u : Fin (R+1)) (ext : Exterior R r link → Bool)
variable (ib hb sb header dst : ℕ) (pub : Arg → Word w) (bank : Bank w)
variable (lib : Fin 8 → TeamSite.Macro Q Γ nt ng) (ret : FieldProcessor.Returns Q Γ K nt 8) (fuel : ℕ)
local notation "mac" => TeamSiteEvents.macros lib fuel
local notation "loc" => Wiring.pinLayout G u ib hb sb
local notation "f" => Wiring.transferFrame G u header dst
local notation "fields" => Wiring.processorFields G u (Fin.elim0 : Fin 0 → Bool) ext ib hb sb
local notation "guess" => Pins.extendGuess (noPin G u ib hb sb)

set_option maxRecDepth 4000 in
/-- Obtain the public input tape, actual substitution, broadcast pointer tuple and all
112 scalar fields from the real wide-copy execution and its returning geometry memory. -/
theorem FrontReceipt.route_sources {count pinClock fresh origin : ℕ} {extension : Fin 81 → Word w}
    {bits : List Bool} {words : Fin o → ℕ} {z : Returns profileFront pub mac bank (processorMemory fields w)}
    (receipt : FrontReceipt G u ext ib hb sb header dst pub bank lib ret fuel z count extension bits pinClock fresh origin words)
    (frameEnd : (pub 0).val+112 ≤ dst) (indexStart : dst ≤ ib) (liveStart : dst ≤ hb)
    (endBank : ib+(loc).count ≤ fresh) :
    ProfileRouteInputs fields f pub guess z.val.2.2 ∧
    (∀ i : Fin 31, z.val.2.2 ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1))) ∧
    (∀ i : Fin 81, z.val.2.2 ((pub 0).val+31+i.val) = extension i) := by
  obtain ⟨snap,hs,ready,saved,step,read,_,_,_,core,extended,_,low⟩ := receipt.source
  have binary := (G.broadcast_input u Fin.elim0 ext ib hb sb header dst snap.mem snap.input snap.fit).1
  have copy := ((readBroadcast_test f pub mac _ _ snap.frame snap.fit binary).sound read).2.2
  change readings saved = (f).copied (readings snap.mem) (f).header at copy
  have start : (fields).header.length ≤ (pub 0).val := by
    rw [Pins.ProcessorFields.header_length]
    have stride : (loc).stride = (f).stride := by
      dsimp [Pins.Layout.stride,Pins.Layout.offset,BroadcastFrame.stride,Wiring.pinLayout,Wiring.transferFrame]; omega
    rw [stride]; exact snap.fit.input
  have physical : (fields).ContainsInput saved := by
    intro i hi
    have before : i < (f).dst := by change i < dst; omega
    exact (Fin.ext ((congrFun copy i).trans ((f).copied_before _ _ i before))).trans (snap.input i hi)
  have frame : (f).At (readings pub) (readings saved) := copy.symm ▸ (f).copied_image snap.fit snap.frame _
  have separated : Pins.Separated loc := by
    constructor <;> intro x hx y hy <;> simp_all [Pins.Layout.active,Wiring.pinLayout]
  have inClear : PinClear loc 0 (fields).header.length := ⟨Or.inl (by change 0+_ ≤ ib; omega),Or.inl (by change 0+_ ≤ hb; omega)⟩
  have clear : PinClear loc (pub 0).val 112 := ⟨Or.inl (frameEnd.trans indexStart),Or.inl (frameEnd.trans liveStart)⟩
  have endAddr : (pub 0).val+112 ≤ fresh := frameEnd.trans (indexStart.trans ((Nat.le_add_right ..).trans endBank))
  have input := profileRouteInputs_of_prepared physical frame separated inClear clear
    (start.trans ((Nat.le_add_right ..).trans endAddr)) endAddr endBank low
  have keep (i : ℕ) (hi : i<112) : z.val.2.2 ((pub 0).val+i) = saved ((pub 0).val+i) :=
    (low _ ((Nat.add_lt_add_left hi _).trans_le endAddr)).trans (PinClear.read clear guess saved i hi)
  exact ⟨input,fun i => (keep i.val (by have := i.isLt; omega)).trans (core i),fun i => by
    simpa only [Nat.add_assoc] using (keep (31+i.val) (by have := i.isLt; omega)).trans
      (by simpa only [Nat.add_assoc] using extended i)⟩

end FiniteDiagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridCompactRead
section
/-! # Native repeated bottom-bank addresses read the actual conditioned seed factors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse CellAddresses Diagonal.CellEntries Inherited BottomGridBank
open scoped Classical
variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
    (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
    (pack : (N.cellNetwork cell position).ChannelPacking src dst H) (hidden : ∀ i, N.InsideAssignment cell i)
    (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
    (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
    {ne np qe qa : ℕ} (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (c : C)
local notation "G" => grouped (H := H) (src := src) (dst := dst) N cell position width owner

omit [Fintype Q] in
/-- The guarded one-copy test in the native compact fine bank checks precisely
the Boolean base factors on the chosen hidden and exposed grid words. -/
theorem finePass_cellRead (rules : ∀ v, Rule N v) (a x) :
    finePass N cell edgeID portID c (fun v => rules v.val)
      ((guessedWords N cell c edgeID).symm (hidden c))
      ((suppliedWords N cell c edgeID portID).symm (publicWords cell position pack c a x)) ↔
      ∀ v, cellRead cell position hidden pack (baseTable rules) c v a x = true := by
  let bits := physicalBits cell position hidden pack edgeID portID c a x
  let bank (j : ℕ) := if h : j < stride N cell c then bits ⟨j,h⟩ else false
  have hb (i : Fin (stride N cell c)) : bank (0+i.val) = bits i := by simp [bank,i.isLt]
  apply forall_congr'
  intro v
  let baseRules (v : N.Site) : Rule N v := .truth (rules v).base
  have hr := accepts_cellRead cell position hidden pack edgeID portID baseRules c v a x bank 0 0 hb
  change (rules v.val).base (fun l => bits (GridBoxes.lane N cell c edgeID portID v l)) = true ↔ _
  change (rules v.val).base (fun l => bank (0+(GridBoxes.lane N cell c edgeID portID v l).val)) =
    cellRead cell position hidden pack (baseTable rules) c v a x at hr
  simp only [hb] at hr
  exact (congrArg (· = true) hr).to_iff

/-- The grouped word's true argument lane is read at each exposed fine input. -/
abbrev argumentWords (x : ∀ p : {p : A // owner p = c}, Fin (width p.val) → Bool)
    (p : {p : P // cell (N.attach p) = c}) (_ : Fin 1) : Bool :=
  x ⟨(lane p.val).1,(aligned p.val).trans p.property⟩ (lane p.val).2

/-- On an actual one-copy grouped input, the fine address lookup is exactly
the inverse of the compact supplied-word encoding. -/
theorem supplied_pull (a : Incident G c → Fin H → Bool) (x : ∀ p : Attached G c, Fin (width p.val) → Bool) :
    (fun k => inputWords G channelID groupID c a x
      (publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID c k)) =
    (suppliedWords N cell c edgeID portID).symm
      (publicWords cell position pack c a (argumentWords N cell width owner lane aligned c x)) := by
  apply (suppliedWords N cell c edgeID portID).injective
  rw [Equiv.apply_symm_apply]
  funext u k
  change inputWords G channelID groupID c a x
    (publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID c
      (suppliedOrdinal N cell c edgeID portID u k)) = _
  rw [publicIndex_supplied]
  cases u with
  | inl e => exact inputWords_wire G channelID groupID c a x _ _
  | inr p => exact inputWords_port G channelID groupID c a x _ _



/-- Each copy of the real wide grouped input reads the true compact boundary
vector of its own seed-grid term. -/
theorem copy_supplied_pull (copies : ℕ) (i : Fin copies)
    (a : Incident (BottomRepeat.wide G copies) c → Fin (copies*H) → Bool)
    (x : ∀ p : Attached (BottomRepeat.wide G copies) c, Fin (copies*width p.val) → Bool) :
    scalarFine N cell position pack width owner lane aligned edgeID portID channelID groupID c copies
      (inputWords (BottomRepeat.wide G copies) channelID groupID c a x) i =
    (suppliedWords N cell c edgeID portID).symm (publicWords cell position pack c
      (fun e k => a e (finProdFinEquiv (i,k))) (argumentWords N cell width owner lane aligned c
        (fun p k => x p (finProdFinEquiv (i,k))))) := by
  unfold scalarFine
  rw [OAI.Computability.BorderVNP.Packing.FiniteBottom.slice_words]
  exact supplied_pull N cell position pack width owner lane aligned edgeID portID channelID groupID c _ _

omit [Fintype P] in
/-- The public grouped padding check sees the original unused directed cable
lanes of the copy and tests each at its true address. -/
theorem copy_publicPad (copies : ℕ) (i : Fin copies)
    (a : Incident (BottomRepeat.wide G copies) c → Fin (copies*H) → Bool)
    (x : ∀ p : Attached (BottomRepeat.wide G copies) c, Fin (copies*width p.val) → Bool) :
    publicPad N cell position pack width owner channelID groupID c
      (scalarSlice (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID c copies
        (inputWords (BottomRepeat.wide G copies) channelID groupID c a x) i) ↔
      padOK pack c (fun e k => a e (finProdFinEquiv (i,k))) (argumentWords N cell width owner lane aligned c
        (fun p k => x p (finProdFinEquiv (i,k)))) := by
  rw [OAI.Computability.BorderVNP.Packing.FiniteBottom.slice_words]
  simp only [publicPad,padOK,inputWords_wire]

end Packing.GridBoxes

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomWeightedFiber
section
/-! # Observation fibers of unlinked weighted original boxes

The positive native observation sequence has one physical work assignment for
each passing fine-wire tuple. The equivalence exposes the exact canonical
completion and its prescribed selected bits at all physical copy offsets.
-/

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
variable (rules : ∀ w : {u : N.Site // cell u = v}, Rule N w.val)
variable (copies capFine capReport : ℕ) (hf : GridBoxes.stride N cell v ≤ capFine)
    (hc : Fintype.card {u : N.Site // cell u = v} ≤ capReport)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "s" => slab (H := H) (src := src) (dst := dst) N cell position width owner siteID edgeID portID v rules capFine capReport hf hc
local notation "state" => born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules copies capFine capReport
local notation "box" => stored N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules capFine capReport
local notation "slice₀" => scalarSlice (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v copies
local notation "fine₀" => scalarFine N cell position pack width owner lane aligned edgeID portID channelID groupID v copies
local notation "select₀" => selectedUses N cell siteID edgeID portID v rules
local notation "pass₀" => finePass N cell edgeID portID v rules
local notation "pad" => publicPad N cell position pack width owner channelID groupID v

variable (input : Fin (incoming (BottomRepeat.wide
  (grouped (src := src) (dst := dst) (H := H) N cell position width owner) copies) v) → Bool)

set_option maxHeartbeats 450000 in
/-- Passing original guesses are precisely the inputs yielding the actual positive
native observation sequence. The inverse decodes just the fine-wire prefix of
each original copy. -/
noncomputable def weightedFiberEquiv :
    {g : Fin copies → Fin (guessedSize N cell v) → Bool //
      (∀ i, pad (slice₀ input i)) ∧ ∀ i, pass₀ (g i) (fine₀ input i)} ≃
      (state).Fiber input (List.replicate (copies*(box).length) (false,none)) := by
  let uses (g : Fin copies → Fin (s).guessed → Bool) (i : Fin copies) := select₀ (g i) (fine₀ input i)
  let E := (s).dynamicGuessEquiv copies (fine₀ input) (slice₀ input) uses
  let ok := weighted_acceptance N cell position pack width owner lane aligned siteID edgeID portID channelID groupID
    v rules copies capFine capReport hf hc input
  have decode (g : Fin copies → Fin (s).guessed → Bool) :
      (s).decodeWork copies (E g).val = g :=
    (s).decode_checked copies (fine₀ input) (slice₀ input) (uses g) g
  have passing (w : (state).Fiber input (List.replicate (copies*(box).length) (false,none))) :
      (s).DynamicChecks copies (fine₀ input) (slice₀ input) uses w.val ∧
      (∀ i, pad (slice₀ input i)) ∧ ∀ i, pass₀ ((s).decodeWork copies w.val i) (fine₀ input i) := by
    apply (ok w.val).mp
    exact congrArg Option.isSome w.property
  refine ⟨fun g => ⟨(E g.val).val,?_⟩,fun w => ⟨(s).decodeWork copies w.val,(passing w).2⟩,
    fun g => Subtype.ext (decode g.val),?_⟩
  · apply weighted_observations N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
    apply (ok (E g.val).val).mpr
    exact ⟨(E g.val).property,g.property.1,fun i =>
      (congrArg (fun h => pass₀ (h i) (fine₀ input i)) (decode g.val)).mpr (g.property.2 i)⟩
  · intro w
    apply Subtype.ext
    let good := (s).DynamicChecks copies (fine₀ input) (slice₀ input) uses
    let w' : {work // good work} := ⟨w.val,(passing w).1⟩
    exact congrArg (fun q : {work // good work} => q.val) (E.apply_symm_apply w')

set_option maxHeartbeats 450000 in
/-- Every represented private work bit belongs to the actual one-copy completion
of its fine guesses, the packed input and the selected report values. -/
theorem weightedFiber_lane (g : {g : Fin copies → Fin (guessedSize N cell v) → Bool //
      (∀ i, pad (slice₀ input i)) ∧ ∀ i, pass₀ (g i) (fine₀ input i)})
    (i : Fin copies) (k : Fin (s).stride) :
    ((weightedFiberEquiv N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v
      rules copies capFine capReport hf hc input g).val) (finProdFinEquiv (i,k)) =
      (s).complete (g.val i) (fine₀ input i) (slice₀ input i) (select₀ (g.val i) (fine₀ input i)) k :=
  checked_lane (s) copies (fine₀ input) (slice₀ input) (fun i => select₀ (g.val i) (fine₀ input i)) g.val i k

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI
end
end
end
