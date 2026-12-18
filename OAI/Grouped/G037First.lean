module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Grouped.G033
public import OAI.Grouped.G011
public import OAI.Fused.B0104
public import OAI.Grouped.G026
public import OAI.Grouped.G024
public import OAI.Grouped.G016
public import OAI.Grouped.G010
public import OAI.Grouped.G006
public import OAI.Grouped.G032
public import OAI.Fused.B0324
public import OAI.Grouped.G001
public import OAI.Fused.B0357
public import OAI.Fused.B0364
public import OAI.Grouped.G034
public import OAI.Fused.B0293x0
public import OAI.Fused.B0312
public import OAI.Grouped.G020
public import OAI.Grouped.G029
public import OAI.Grouped.G008
public import OAI.Grouped.G028
public import OAI.Grouped.G027
public import OAI.Grouped.G012
public import OAI.Grouped.G009
public import OAI.Fused.B0021
public import OAI.Grouped.G036
public import OAI.Grouped.G017
public import OAI.Grouped.G004
public import OAI.Fused.B0376x0
public import OAI.Compact.P064
public import OAI.Compact.P031

@[expose] public section

-- CLEAN MODULE OAI.Compact.P083
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.FiniteEvaluatorHistories
section


/-! # Native histories after a deterministic field-valued continuation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA TeamRAM TeamContraction FieldProcessor
open scoped BigOperators Classical

variable {w m g : ℕ} {Q Γ : Type} {F : Type*} [Field F]
variable (pub : Arg → Word w) (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : Returns Q Γ F m 8) (fuel : ℕ)

private theorem within_join {ct cs len clock : ℕ} {es fs : List (TeamRAM.Event w)}
    (left : Within ct len clock es) (right : Within cs len clock fs) : Within (ct+cs) len clock (es++fs) :=
  ⟨(VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add left.cost right.cost),
    fun e he => (List.mem_append.mp he).elim (left.length e) (right.length e),
    fun e he => (List.mem_append.mp he).elim (left.choices e) (right.choices e)⟩

/-- A source-level validator can have many different private paths, including no
successful path at all. Its common real post-state allows one native scalar continuation
for every path. The full charged histories and the entire field-valued sum are preserved. -/
theorem continue_histories (a b : Code) (s : Bank w) (mem : Memory w)
    (old : Finset (List (TeamRAM.Event w))) (ct cs len clock : ℕ) (factor : F)
    (admit : ∀ es, es ∈ old ↔ ∃ t mt, Runs pub (TeamSiteEvents.macros lib fuel) a s mem es t mt)
    (budget : ∀ es ∈ old, Within ct len clock es)
    (same : ∀ {es t mt fs z mz}, Runs pub (TeamSiteEvents.macros lib fuel) a s mem es t mt →
      Runs pub (TeamSiteEvents.macros lib fuel) a s mem fs z mz → t=z ∧ mt=mz)
    (suffix : ∀ {es t mt}, Runs pub (TeamSiteEvents.macros lib fuel) a s mem es t mt →
      ∃ fs z mz, Runs pub (TeamSiteEvents.macros lib fuel) b t mt fs z mz ∧ Within cs len clock fs ∧
        weight pub lib ret fuel b t fs = factor ∧
        ∀ gs v mv, Runs pub (TeamSiteEvents.macros lib fuel) b t mt gs v mv → gs=fs) :
    ∃ paths : Finset (List (TeamRAM.Event w)),
      (∀ es, es ∈ paths ↔ ∃ t mt, Runs pub (TeamSiteEvents.macros lib fuel) (.seq a b) s mem es t mt) ∧
      (∀ es ∈ paths, Within (ct+cs) len clock es) ∧
      (∑ es ∈ paths, weight pub lib ret fuel (.seq a b) s es) = (∑ es ∈ old, weight pub lib ret fuel a s es) * factor := by
  by_cases nonempty : old.Nonempty
  · obtain ⟨es,he⟩ := nonempty
    obtain ⟨t,mt,first⟩ := (admit es).mp he
    obtain ⟨fs,z,mz,last,bound,value,only⟩ := suffix first
    let append : List (TeamRAM.Event w) ↪ List (TeamRAM.Event w) := ⟨(· ++ fs),fun _ _ h => List.append_cancel_right h⟩
    refine ⟨old.map append,?_,?_,?_⟩
    · intro ys
      constructor
      · intro hy
        obtain ⟨xs,hx,rfl⟩ := Finset.mem_map.mp hy
        obtain ⟨u,mu,prior⟩ := (admit xs).mp hx
        obtain ⟨rfl,rfl⟩ := same first prior
        exact ⟨_,_,prior.seq last⟩
      · rintro ⟨v,mv,path⟩
        obtain ⟨u,mu,xs,gs,rfl,prior,tail⟩ := Runs.seq_iff.mp path
        obtain ⟨rfl,rfl⟩ := same first prior
        obtain rfl := only gs v mv tail
        exact Finset.mem_map.mpr ⟨xs,(admit xs).mpr ⟨_,_,prior⟩,rfl⟩
    · intro ys hy
      obtain ⟨xs,hx,rfl⟩ := Finset.mem_map.mp hy
      exact within_join (budget xs hx) bound
    · rw [Finset.sum_map,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro xs hx
      obtain ⟨u,mu,prior⟩ := (admit xs).mp hx
      obtain ⟨rfl,rfl⟩ := same first prior
      exact (weight_seq pub lib ret fuel prior last).trans (congrArg (weight pub lib ret fuel a s xs * ·) value)
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp nonempty
    refine ⟨∅,?_,by simp,by simp⟩
    intro es
    simp only [Finset.notMem_empty, false_iff,not_exists]
    intro t mt run
    obtain ⟨u,mu,xs,_,_,prior,_⟩ := Runs.seq_iff.mp run
    exact Finset.notMem_empty xs ((admit xs).mpr ⟨u,mu,prior⟩)

end FiniteEvaluator

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0356
section


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeWord
section
/-! # One fixed deck word for each selected cube field element

A deck entry encodes one binary count digit for every field element. Exactly one
digit is set. A sufficiently wide physical word is the complete compact packet,
including its terminator, so the same scalar routine used at cells can multiply
one actual selected cube entry in a single word read.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeWord

open VPVNP BurstRAM RoutingISA FiniteScalarRounds FiniteScalarLibrary FieldProcessor
open scoped BigOperators Classical


variable {F : Type*} [Field F] [Fintype F]

/-- The single count digit of the selected field element. -/
noncomputable def indicator (v : F) : Index F → Fin 1 → Bool := fun i _ => decide (i = Fintype.equivFin F v)

/-- Integer stored in the common fixed cube table. It is independent of the
runtime RAM word width, number of packets, and batch size. -/
noncomputable def encode (v : F) : ℕ := TapeWord.value (CompactFrame.frameBits (stream F (indicator v)))

omit [Field F] in
/-- The fixed deck word uses no more than the framed single row of field IDs. -/
theorem encode_lt (v : F) : encode v < 2^(2*Fintype.card F+1) := by
  simpa only [encode,OAI.Computability.BorderVNP.RoutingISA.CompactFrame.frame_length,stream_length,one_mul] using TapeWord.value_lt (CompactFrame.frameBits (stream F (indicator v)))

/-- The scalar product represented by the one count digit is the actual field value. -/
theorem indicator_value (v : F) :
    (∏ i, (Fintype.equivFin F).symm i ^ FieldPowers.digits (List.ofFn (indicator v i))) = v := by
  rw [Finset.prod_eq_single (Fintype.equivFin F v)]
  · simp [indicator,List.ofFn_succ,FieldPowers.digits]
  · intro j _ ne
    simp [indicator,ne,List.ofFn_succ,FieldPowers.digits]
  · simp

omit [Field F] in
/-- A word fetched from the actual field deck is exactly the complete physical
packed argument expected by the private scalar routine. -/
theorem pack_eq {w : ℕ} (v : F) (word : Word w) (wide : 2*Fintype.card F<w) (read : word.val = encode v) :
    CompactFrame.pack w (stream F (indicator v)) = [word] := by
  let xs := stream F (indicator v)
  have hlen : xs.length=Fintype.card F := by simp only [xs,stream_length,one_mul]
  have hw : 0<w := by omega
  have len : (CompactFrame.pack w xs).length=1 := by
    rw [CompactFrame.length_pack,← CompactFrame.wordCount,CompactFrame.wordCount_terminator hw,hlen,Nat.div_eq_of_lt wide]
  obtain ⟨u,hu⟩ := List.length_eq_one_iff.mp len
  have hb := CompactFrame.inputBits_pack hw xs
  rw [hu] at hb
  have actual : TeamPrivateCall.inputBits [u] = wordBits u := by
    simp [TeamPrivateCall.inputBits,wordBits,LiveHeader.testBit_wordBits]
  rw [actual] at hb
  have vEq := congrArg TapeWord.value hb
  simp only [TapeWord.value_wordBits,TapeWord.value_append,TapeWord.value_zeros,Nat.mul_zero,Nat.add_zero] at vEq
  have eq : u=word := Fin.ext (vEq.trans read.symm)
  change CompactFrame.pack w xs = [word]
  rw [hu,eq]

variable {w m : ℕ} {Q : Type}

/-- At this physical one-word call the only admitted private script is empty.
The true terminal contributes exactly the field scalar, including zero. -/
theorem returned (lib : Fin 8 → TeamSite.Macro Q (Option Bool) m AlphabetWidth)
    (old : FieldProcessor.Returns Q (Option Bool) F m 8) (v : F) (word : Word w) (event : TeamRAM.Event w)
    (wide : 2*Fintype.card F<w) (read : word.val = encode v) (words : event.old=[word]) (fuel : ℕ)
    (clock : 2*Fintype.card F<fuel) :
    (∀ bs, TeamSiteEvents.macros (combine F lib) fuel 1 [word] bs = if bs.isEmpty then some .plus else none) ∧
    FieldProcessor.returned (combine F lib 1) (returns F lib old 1) fuel event =
      if event.choices.isEmpty then some v else none := by
  have packet := pack_eq v word wide read
  have hw : 0<w := by omega
  have bound : 2*1*Fintype.card F < fuel := by simpa using clock
  constructor
  · intro bs
    rw [← packet]
    exact macro_one F lib (indicator v) hw fuel bound bs
  · rw [scalar_return F lib old (indicator v) hw event fuel (words.trans packet.symm) bound,indicator_value]

end FiniteEvaluator.CubeWord

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubePacket
section
/-! # Native cube table lookup and field multiplication

The real packet reference emitter and gather inspect the assigned incident
bits. The common finite deck contains a one-word encoding of each field value,
so a second pass consumes exactly the selected words with one private call
per owned vertex, retaining a successful zero-valued entry.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubePacket

open VPVNP.BurstRAM RoutingISA TeamRAM TeamContraction FieldProcessor
open DiagonalTallyPacketEmit BorderVNP.Cube BorderVNP.Cube.Tally FiniteScalarLibrary
open scoped BigOperators Classical


variable {n b h K s w m : ℕ} {Q : Type} {F : Type*} [Field F] [Fintype F]

/-- The fixed packet table lookup followed immediately by the actual scalar calls. -/
def code : Code := .seq producePacketIDs CubeScan.code

/-- Physical source of the selected cube entries owned by one team. -/
structure Inputs (n b h K s : ℕ) (F : Type*) where
  /-- Header addresses and owned vertex count. -/
  frame : DiagonalTallyPacketEmit.Frame
  /-- Native visit triples with their actual selectors, vertices and attached bit inputs. -/
  visits : Fin frame.count → Visit n b h K s
  /-- The fixed finite scalar of each cube table row. -/
  entry : TableEntry n b h K s → F
  /-- Start of the scalar table words in shared memory. -/
  table : ℕ
  /-- Start of the owned selected-word column. -/
  dst : ℕ
  /-- Antipodal demand offset. -/
  demand : ℕ

variable (X : Inputs n b h K s F)

/-- Actual frame, incident bits, recipes and fixed lookup words before the native
selection scan. Each entry maps to its own ordinary natural word. -/
structure WordPrepared (id : TableEntry n b h K s → ℕ) (pub : Arg → Word w) (mem : Memory w) : Prop where
  frame : X.frame.resident (readings pub) (readings mem)
  fits : X.frame.Fits (readings mem) w (pub 0).val
  recipe : X.frame.recipeAt (readings mem) n b h K s
  triples : ∀ i, (X.visits i).tripleAt (readings mem) (X.frame.triples+3*i.val)
  banks : ∀ i, VertexAt mem (X.visits i).base (X.visits i).selector (X.visits i).vertex (X.visits i).ends (X.visits i).supply
  zero : (mem X.frame.zeroAddr).val=0
  one : (mem X.frame.oneAddr).val=1
  below : ∀ i, ∀ r ∈ Cube.Tally.recipe (X.visits i).selector (X.visits i).vertex b s,
    r.address (X.visits i).base X.frame.zeroAddr X.frame.oneAddr<X.frame.descriptors
  tableWord : (mem ((pub 0).val+47)).val=X.table
  dstWord : (mem ((pub 0).val+71)).val=X.dst
  deck : ∀ k < 2^argumentWidth n b h K s, (mem (X.table+k)).val =
    idTable (selectorOrder n K h) (vertexOrder _) id k
  tableFit : X.table+2^argumentWidth n b h K s ≤ X.frame.descriptors
  separate : X.frame.refs+X.frame.count*X.frame.width ≤ X.dst
  room : X.dst+X.frame.count < 2^w

/-- The finite scalar program consumes the one-hot framing of each selected field value. -/
abbrev Prepared (pub : Arg → Word w) (mem : Memory w) :=
  WordPrepared X (fun e => CubeWord.encode (X.entry e)) pub mem

/-- Total actual work of the reference generation, lookup and scalar scan. -/
def Inputs.cost :=
  DiagonalTallyPacketEmit.setup.slots+DiagonalTallyPacket.setup.slots+4+
    X.frame.count*(2*(descStep.slots+1)+11)+(X.frame.count*X.frame.width)*(refStep.slots+1+8) +
    (CubeScan.setup.slots+5*X.frame.count+1)

/-- Native value of one visit read from its real selector and vertex arguments. -/
def Inputs.scalar (i : Fin X.frame.count) : F := X.entry ((X.visits i).entry X.demand)

/-- One genuine chronological native return on the true lookup deck, with the
exact field product of the assigned vertex entries. It consumes no private
choices, makes only one-word private calls, and is the only successful trace. -/
theorem run (pub : Arg → Word w) (lib : Fin 8 → TeamSite.Macro Q (Option Bool) m AlphabetWidth)
    (old : Returns Q (Option Bool) F m 8) (fuel : ℕ) (bank : Bank w) (mem : Memory w)
    (prepared : Prepared X pub mem) (wide : 2*Fintype.card F<w) (clock : 2*Fintype.card F<fuel) :
    let mac := TeamSiteEvents.macros (combine F lib) fuel
    ∃ es z mz, Runs pub mac code bank mem es z mz ∧ Within X.cost 1 0 es ∧
      weight pub (combine F lib) (returns F lib old) fuel code bank es = ∏ i, X.scalar i ∧
      (∀ a < X.frame.descriptors, mz a = mem a) ∧
      ∀ fs t mt, Runs pub mac code bank mem fs t mt → fs=es ∧ t=z ∧ mt=mz := by
  intro mac
  obtain ⟨pre,t,mt,look,cost,atWord,keep,ordinary⟩ := producePacketIDs_runs pub mac bank mem X.frame X.visits
    (fun e => CubeWord.encode (X.entry e)) X.table X.dst X.demand prepared.frame prepared.fits prepared.recipe prepared.triples
    prepared.banks prepared.zero prepared.one prepared.below prepared.tableWord prepared.dstWord prepared.deck prepared.tableFit prepared.separate prepared.room
  have bounds := prepared.fits.frameBefore
  have finish := prepared.fits.room
  have outputs := prepared.fits.outputs
  have froom : (pub 0).val+71<2^w := by omega
  have num : (mt ((pub 0).val+46)).val = X.frame.count := (congrArg Fin.val (keep _ (by omega))).trans prepared.frame.1
  have ptr : (mt ((pub 0).val+71)).val = X.dst := (congrArg Fin.val (keep _ (by omega))).trans prepared.dstWord
  have read (i : Fin X.frame.count) := CubeWord.returned lib old (X.scalar i) (mt (X.dst+i.val))
    (CubeScan.event mt (X.dst+i.val)) wide (atWord i) rfl fuel clock
  obtain ⟨post,z,scan,scost,events,clean,unique⟩ := CubeScan.run pub mac t mt froom num ptr prepared.room.le
    (fun i hi => (read ⟨i,hi⟩).1)
  have fields : weight pub (combine F lib) (returns F lib old) fuel CubeScan.code t post = ∏ i, X.scalar i := by
    rw [positive_weight 1 pub _ _ fuel scan (by decide) (fun e he => (clean e he).2)]
    have flags : (burst (w := w)) = FiniteScalarBatch.isBurst := by
      funext e; rcases e with ⟨a,bs,ys,sg⟩; cases a <;> rfl
    rw [flags]
    change ((FiniteScalarBatch.bursts post).map _).prod = _
    rw [events,List.map_map]
    let out (i : ℕ) := (FieldProcessor.returned (combine F lib 1) (returns F lib old 1) fuel (CubeScan.event mt (X.dst+i))).getD 0
    have col : (List.range X.frame.count).map out = List.ofFn X.scalar := by
      apply List.ext_getElem
      · simp
      · intro i hi hj
        have bi : i < X.frame.count := by simpa using hi
        simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
        have v := (read ⟨i,bi⟩).2
        change FieldProcessor.returned _ _ _ _ = some (X.scalar ⟨i,bi⟩) at v
        simp [out,v]
    change ((List.range X.frame.count).map out).prod = _
    rw [col,List.prod_ofFn]
  have neutral : weight pub (combine F lib) (returns F lib old) fuel producePacketIDs bank pre = 1 := by
    rw [positive_weight 1 pub _ _ fuel look (by decide) (fun e he => (ordinary e he).2.1)]
    have empty := OAI.Computability.BorderVNP.RoutingISA.FiniteScalarBatch.noBursts look (by decide)
    have flags : (burst (w := w)) = FiniteScalarBatch.isBurst := by
      funext e; rcases e with ⟨a,bs,ys,sg⟩; cases a <;> rfl
    rw [flags]
    change ((FiniteScalarBatch.bursts pre).map _).prod = _
    rw [empty]; rfl
  refine ⟨pre++post,z,mt,look.seq scan,⟨?_,?_,?_⟩,?_,keep,?_⟩
  · exact (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add cost scost)
  · intro e he
    exact (List.mem_append.mp he).elim (fun h => (ordinary e h).2.2 ▸ Nat.zero_le 1) (CubeScan.burst_bound events e)
  · intro e he
    rcases List.mem_append.mp he with h | h
    · rw [(ordinary e h).1]; rfl
    · rw [(clean e h).1]; rfl
  · rw [code,weight_seq pub _ _ fuel look scan,neutral,one_mul,fields]
  · intro fs u mu other
    obtain ⟨v,mv,gs,ss,rfl,first,last⟩ := Runs.seq_iff.mp other
    obtain ⟨rfl,rfl,rfl⟩ := look.unique_of_deterministic (by decide : producePacketIDs.deterministic=true) first
    obtain ⟨rfl,rfl,rfl⟩ := unique ss u mu last
    exact ⟨rfl,rfl,rfl⟩

end FiniteEvaluator.CubePacket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeDeck
section
/-! # Native construction and lookup of the finite-field cube deck

The compiled initializer synthesizes each fixed field word from ordinary binary
instructions. A team then reads the word at the selector, vertex and incident
digits actually supplied by its packet assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeDeck

open VPVNP.BurstRAM RoutingISA BorderVNP.Cube BorderVNP.Cube.Tally DiagonalTallyPacketEmit
open scoped Classical

variable {F : Type*} [Fintype F] {n b h K s w : ℕ}
variable (table : TableEntry n b h K s → F)

/-- Word stored at the Boolean argument of one physical cube table. -/
noncomputable def entry (e : TableEntry n b h K s) : ℕ := CubeWord.encode (table e)

/-- The common initializer depends on the chosen finite cube identity and table. -/
noncomputable def install : Code := CubeConstants.install (entry table)

variable (f : Frame) (fresh : ℕ)

local notation "frame" => CubeConstants.inArena f fresh n b h K s
local notation "ptr" => CubeConstants.idBase fresh n b h K s
local notation "stop" => CubeConstants.arenaEnd fresh (entry table)

/-- The four physical cube operands at their allocated addresses. -/
structure WordsAt (id : TableEntry n b h K s → ℕ) (mem : ℕ → ℕ) : Prop where
  recipe : Frame.recipeAt frame mem n b h K s
  words : ∀ k < 2^argumentWidth n b h K s, mem (ptr+k) =
    idTable (selectorOrder n K h) (vertexOrder _) id k
  zero : mem fresh = 0
  one : mem (fresh+1) = 1

/-- The finite deck stores the framed one-hot scalar words for its given field. -/
abbrev At (mem : ℕ → ℕ) := WordsAt f fresh (entry table) mem

private theorem word_end (id : TableEntry n b h K s → ℕ) : CubeConstants.arenaEnd fresh id = ptr+2^argumentWidth n b h K s := by
  simp only [CubeConstants.arenaEnd,CubeConstants.ids,List.length_ofFn]

private theorem recipe_addr (u : Selector n K h) (v : Vertex (n+1))
    (j : ℕ) (hj : j < (recipe u v b s).length) :
    fresh+2+((selectorOrder n K h u).val * Fintype.card (Vertex (n+1))+
      (vertexOrder _ v).val)*argumentWidth n b h K s+j < ptr := by
  let i : Fin (argumentWidth n b h K s) := ⟨j,(recipe_length u v b s) ▸ hj⟩
  have index := CubeConstants.recipeIndex_val u v i
  have room := (CubeConstants.recipeIndex u v i).isLt
  change _ = _+j at index
  simp only [CubeConstants.idBase,CubeConstants.recipes,List.length_ofFn]
  omega

/-- The deck survives any intervening computation that preserves its physical
interval. The dynamic frame may change its owned-vertex count and triple bank. -/
theorem WordsAt.preserve (id : TableEntry n b h K s → ℕ) {mem mem' : ℕ → ℕ}
    (actual : WordsAt f fresh id mem) (f' : Frame)
    (keep : ∀ a, fresh ≤ a → a < CubeConstants.arenaEnd fresh id → mem' a = mem a) : WordsAt f' fresh id mem' := by
  have ends := word_end fresh id
  have starts : fresh+2 ≤ ptr := Nat.le_add_right ..
  have leEnd : ptr ≤ CubeConstants.arenaEnd fresh id := ends.symm ▸ Nat.le_add_right _ _
  refine ⟨⟨rfl,rfl,?_⟩,?_,?_,?_⟩
  · intro u v j hj
    have bound := recipe_addr fresh u v j hj
    dsimp only [CubeConstants.inArena]
    exact (keep _ (by omega) (bound.trans_le leEnd)).trans (actual.recipe.2.2 u v j hj)
  · intro k hk
    exact (keep _ (by omega) (by omega)).trans (actual.words k hk)
  · exact (keep _ le_rfl (by omega)).trans actual.zero
  · exact (keep _ (by omega) (by omega)).trans actual.one

/-- Transport the framed finite-scalar deck over its real immutable words. -/
theorem At.preserve {mem mem' : ℕ → ℕ} (actual : At table f fresh mem) (f' : Frame)
    (keep : ∀ a, fresh ≤ a → a < stop → mem' a = mem a) : At table f' fresh mem' :=
  WordsAt.preserve f fresh (entry table) actual f' keep

/-- Four pointers and the two static recipe dimensions in the length-advice
frame. The other frame entries remain available to the other native stages. -/
noncomputable def pointers (old : Fin 81 → Word w) (fresh n b h K s : ℕ) : Fin 81 → Word w :=
  let words := Function.update (Function.update (Function.update (Function.update old 50 (Fin.ofNat _ fresh))
    51 (Fin.ofNat _ (fresh+1))) 48 (Fin.ofNat _ (fresh+2))) 16 (Fin.ofNat _ (CubeConstants.idBase fresh n b h K s))
  Function.update (Function.update words 52 (Fin.ofNat _ (argumentWidth n b h K s))) 53
    (Fin.ofNat _ (Fintype.card (Vertex (n+1))))

/-- The actual 81-word boot image supplies all four initializer pointers. -/
theorem fields_boot (old : Fin 81 → Word w) (base : ℕ) (mem : Memory w)
    (room : ptr < 2^w) :
    CubeConstants.Fields frame base ptr (readings (ExtendedFrame.installed mem base (pointers old fresh n b h K s))) := by
  have starts : fresh+2 ≤ ptr := Nat.le_add_right ..
  have atIndex (j : Fin 81) := congrArg Fin.val (ExtendedFrame.installed_at mem base (pointers old fresh n b h K s) j)
  unfold CubeConstants.Fields
  dsimp only [CubeConstants.inArena,readings]
  refine ⟨?_,?_,?_,?_⟩
  all_goals first | apply (atIndex 50).trans | apply (atIndex 51).trans | apply (atIndex 48).trans | apply (atIndex 16).trans
  all_goals simp (config := {decide := true}) [pointers,Nat.mod_eq_of_lt (show fresh<2^w by omega),
    Nat.mod_eq_of_lt (show fresh+1<2^w by omega),Nat.mod_eq_of_lt (show fresh+2<2^w by omega),Nat.mod_eq_of_lt room]

/-- The recipe dimensions supplied in the boot image agree with the actual cube. -/
theorem dimensions_boot (old : Fin 81 → Word w) (base : ℕ) (mem : Memory w)
    (room : ptr+2^argumentWidth n b h K s < 2^w) :
    let loaded := readings (ExtendedFrame.installed mem base (pointers old fresh n b h K s))
    loaded (base+83)=argumentWidth n b h K s ∧ loaded (base+84)=Fintype.card (Vertex (n+1)) := by
  intro loaded
  have length : argumentWidth n b h K s < 2^w := Nat.lt_two_pow_self.trans
    ((Nat.le_add_left _ _).trans_lt room)
  have vertex : Fintype.card (Vertex (n+1)) < 2^w :=
    (Nat.le_pow_clog (by decide) _).trans_lt ((Nat.pow_le_pow_right (by decide : 0<2)
      (show Nat.clog 2 (Fintype.card (Vertex (n+1))) ≤ argumentWidth n b h K s by unfold argumentWidth; omega)).trans_lt
      ((Nat.le_add_left _ _).trans_lt room))
  have word (j : Fin 81) := congrArg Fin.val (ExtendedFrame.installed_at mem base (pointers old fresh n b h K s) j)
  exact ⟨(word 52).trans (by simp [pointers,Nat.mod_eq_of_lt length]),
    (word 53).trans (by simpa only [pointers,Function.update_self,Fin.val_ofNat] using Nat.mod_eq_of_lt vertex)⟩

/-- A fixed width works for every assignment of field values to this cube
identity. The bound depends only on the recipe shape and the field size. -/
noncomputable def minimumWidth (F : Type*) [Fintype F] (n b h K s : ℕ) : ℕ :=
  max (CubeConstants.recipes n b h K s).sum.size (2*Fintype.card F+1)

/-- All the installer operands fit from the common width threshold and the
one-past address of the fixed deck. This includes unused Boolean table rows. -/
theorem fits (base : ℕ) (frameRoom : base+112 ≤ fresh) (address : stop < 2^w)
    (wide : minimumWidth F n b h K s ≤ w) : CubeConstants.Fits frame w base ptr (entry table) := by
  have values := max_le_iff.mp wide
  refine ⟨frameRoom,by simp [CubeConstants.inArena],by simp [CubeConstants.inArena],le_rfl,address,?_,?_⟩
  · intro x hx
    exact (List.le_sum_of_mem hx).trans_lt ((Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) values.1))
  · intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    unfold idTable
    split
    · exact (CubeWord.encode_lt _).trans_le (Nat.pow_le_pow_right (by decide) values.2)
    · exact Nat.two_pow_pos _

/-- Native deterministic boot from the four delivered addresses. It constructs
the entire fixed deck in a constant tick budget and preserves the routed input
below the arena. The scalar table contents are never assumed resident. -/
theorem install_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) (mem : Memory w)
    (frameRoom : (pub 0).val+112 ≤ fresh) (address : stop < 2^w)
    (wide : minimumWidth F n b h K s ≤ w)
    (fields : CubeConstants.Fields frame (pub 0).val ptr (readings mem)) :
    ∃ es t mt, Runs pub mac (install table) bank mem es t mt ∧ traceCost es ≤ (install table).slots ∧
      At table f fresh (readings mt) ∧ (∀ a < fresh, mt a = mem a) ∧
      (∀ e ∈ es, e.choices = [] ∧ e.sign = .plus) := by
  have fit := fits table f fresh (pub 0).val frameRoom address wide
  obtain ⟨es,t,mt,run,cost,image⟩ := CubeConstants.install_run pub mac bank mem frame ptr (entry table) fit fields
  change readings mt = CubeConstants.image frame ptr (entry table) (readings mem) at image
  obtain ⟨rec,deck,zero,one⟩ := CubeConstants.image_values frame (entry table) (readings mem) fit rfl rfl
  refine ⟨es,t,mt,run,cost,?_,?_,run.unsigned_events (CubeConstants.install_unsigned _).1⟩
  · rw [image]; exact ⟨rec,deck,zero,one⟩
  · intro a ha
    apply Fin.ext
    change readings mt a = readings mem a
    rw [image,CubeConstants.image_before frame ptr (entry table) _ fit a ha]

/-- Every actual initializer run has only ordinary, positive events and has a
unique trace, bank and memory endpoint. Its contribution to any field path is one. -/
theorem install_effect [Field F] {Q Γ : Type} {m g : ℕ} (pub : Arg → Word w)
    (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : FieldProcessor.Returns Q Γ F m 8) (fuel : ℕ)
    {bank mem es t mt} (run : Runs pub (TeamSiteEvents.macros lib fuel) (install table) bank mem es t mt)
    (cost : traceCost es ≤ (install table).slots) :
    TeamContraction.Within (install table).slots 0 0 es ∧
      weight pub lib ret fuel (install table) bank es = 1 ∧
      ∀ fs u mu, Runs pub (TeamSiteEvents.macros lib fuel) (install table) bank mem fs u mu → fs=es ∧ u=t ∧ mu=mt := by
  have unsigned := (CubeConstants.install_unsigned (entry table)).1
  have det (c : Code) (yes : c.unsigned = true) : c.deterministic = true := by
    induction c <;> simp_all [Code.unsigned,Code.deterministic]
  have deterministic := det (install table) unsigned
  have clean := run.unsigned_events unsigned
  refine ⟨⟨cost,fun e he => (run.deterministic_extra deterministic e he).le,?_⟩,?_,?_⟩
  · intro e he; rw [(clean e he).1]; rfl
  · exact FiniteDiagonal.pathProduct_ordinary_positive _ _ _ _ _ _ _ (TeamRAM.execute_spec run.execute).1
      (FiniteDiagonal.ordinary_of_deterministic run deterministic) (fun e he => (clean e he).2)
  · intro fs u mu other
    exact other.unique_of_deterministic deterministic run

private theorem relative_lt (u : Selector n K h) (v : Vertex (n+1)) {j : ℕ}
    (atDigit : Reference.packet j ∈ Tally.recipe u v b s) : j < bankWidth n b h K s := by
  simp only [Tally.recipe,List.mem_append,List.mem_reverse,List.mem_ofFn] at atDigit
  rcases atDigit with ((⟨i,hi⟩ | lit) | pad) | ⟨i,hi⟩
  · have eq := Reference.packet.inj hi
    have room : selectorWidth n K h ≤ bankWidth n b h K s := by
      unfold bankWidth supplyBase; omega
    exact eq ▸ i.isLt.trans_le room
  · obtain ⟨digit,_,bad⟩ := List.mem_map.mp lit
    cases bad
  · have bad := List.eq_of_mem_replicate pad
    cases bad
  · exact (Reference.packet.inj hi) ▸ rowOffset_lt u v _

private theorem references_below (id : TableEntry n b h K s → ℕ) (visit : Visit n b h K s)
    (endDeck : CubeConstants.arenaEnd fresh id ≤ f.descriptors)
    (bank : visit.base + bankWidth n b h K s ≤ f.descriptors) :
    ∀ r ∈ Tally.recipe visit.selector visit.vertex b s,
      r.address visit.base fresh (fresh+1) < f.descriptors := by
  have p : fresh+2 ≤ ptr := Nat.le_add_right ..
  have bounds : ptr ≤ CubeConstants.arenaEnd fresh id := (word_end fresh id).symm ▸ Nat.le_add_right _ _
  intro r hr
  cases r with
  | literal digit => cases digit <;> dsimp only [Reference.address] <;> omega
  | packet j =>
    have := relative_lt visit.selector visit.vertex hr
    change visit.base+j < _; omega

/-- Actual finite evaluator inputs with the common contiguous deck and runtime
owned-vertex columns. -/
noncomputable def inputs (visits : Fin f.count → Visit n b h K s) (dst demand : ℕ) : CubePacket.Inputs n b h K s F :=
  ⟨frame,visits,table,ptr,dst,demand⟩

omit [Fintype F] in
/-- Assemble the full native cube lookup precondition from the installed deck,
the actual routed packet visits, and ordinary address bounds. All data-dependent
recipe offsets and selected slice bounds are derived from the triples. -/
theorem wordPrepared (id : TableEntry n b h K s → ℕ) (visits : Fin f.count → Visit n b h K s) (dst demand : ℕ)
    (pub : Arg → Word w) (mem : Memory w) (deck : WordsAt f fresh id (readings mem))
    (loaded : Frame.resident frame (readings pub) (readings mem))
    (triples : ∀ i, (visits i).tripleAt (readings mem) (f.triples+3*i.val))
    (banks : ∀ i, VertexAt mem (visits i).base (visits i).selector (visits i).vertex (visits i).ends (visits i).supply)
    (tableWord : (mem ((pub 0).val+47)).val=ptr) (dstWord : (mem ((pub 0).val+71)).val=dst)
    (frameRoom : (pub 0).val+112 ≤ fresh) (tableRoom : CubeConstants.arenaEnd fresh id ≤ f.descriptors)
    (tripleRoom : f.triples+3*f.count ≤ f.descriptors) (banksRoom : ∀ i, (visits i).base+bankWidth n b h K s ≤ f.descriptors)
    (outputs : f.descriptors+2*f.count ≤ f.refs) (separate : f.refs+f.count*argumentWidth n b h K s ≤ dst)
    (room : dst+f.count < 2^w) : CubePacket.WordPrepared (inputs table f fresh visits dst demand) id pub mem := by
  let width := argumentWidth n b h K s
  change f.refs+f.count*width ≤ dst at separate
  let vertices := Fintype.card (Vertex (n+1))
  let total := Fintype.card (Selector n K h)*vertices
  have lePtr : fresh+2 ≤ ptr := Nat.le_add_right ..
  have leEnd : ptr ≤ CubeConstants.arenaEnd fresh id := (word_end fresh id).symm ▸ Nat.le_add_right _ _
  have dataRoom : ptr+2^width ≤ f.descriptors := (word_end fresh id).symm ▸ tableRoom
  have refsRoom : f.refs+f.count*width < 2^w := by omega
  have arenaRoom : f.descriptors < 2^w := by omega
  have below (i : Fin f.count) := references_below f fresh id (visits i) tableRoom (banksRoom i)
  have slice (i : Fin f.count) : (selectorOrder n K h (visits i).selector).val * vertices +
      (vertexOrder _ (visits i).vertex).val < 2^w := by
    have hi := Nat.mul_le_mul_right vertices (selectorOrder n K h (visits i).selector).isLt
    rw [Nat.succ_mul] at hi
    have hv : (vertexOrder _ (visits i).vertex).val < vertices := (vertexOrder _ _).isLt
    have bound : total ≤ 2^width := by
      dsimp only [total,vertices,width,argumentWidth,selectorWidth]
      rw [pow_add,pow_add]
      exact (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)).trans
        (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    change Fintype.card (Selector n K h)*vertices ≤ _ at bound
    omega
  have fits : Frame.Fits frame (readings mem) w (pub 0).val := by
    refine ⟨by dsimp [CubeConstants.inArena]; omega,tripleRoom,?_,outputs,refsRoom,?_,?_⟩
    · intro k hk j hj
      let i : Fin f.count := ⟨k,hk⟩
      obtain ⟨_,sel,vertex⟩ := triples i
      have addr := recipe_addr fresh (visits i).selector (visits i).vertex j
        (by rw [recipe_length]; exact hj)
      unfold Frame.recipeAddr
      dsimp only [CubeConstants.inArena]
      rw [sel,vertex]
      exact addr.trans_le (leEnd.trans tableRoom)
    · intro k hk
      change k < f.count*width at hk
      have pos : 0<width := by by_contra! hz; rw [show width=0 by omega,Nat.mul_zero] at hk; omega
      let i : Fin f.count := ⟨k/width,(Nat.div_lt_iff_lt_mul pos).mpr hk⟩
      let j := k%width
      have hj : j < width := Nat.mod_lt _ pos
      have eq : i.val*width+j=k := Nat.div_add_mod' ..
      have out := (visits i).generatedRef frame (readings mem) i.val deck.recipe (triples i) hj
      change Frame.refValue frame (readings mem) (i.val*width+j) = _ at out
      rw [← eq,out]
      exact (below i _ (List.getElem_mem _)).trans arenaRoom
    · intro k hk
      let i : Fin f.count := ⟨k,hk⟩
      obtain ⟨_,sel,vertex⟩ := triples i
      dsimp only [CubeConstants.inArena]
      rw [sel,vertex]
      exact slice i
  exact ⟨loaded,fits,deck.recipe,triples,banks,deck.zero,deck.one,below,tableWord,dstWord,deck.words,dataRoom,separate,room⟩

/-- The installed scalar framing is the finite evaluator specialization of the native word reader. -/
theorem prepared (visits : Fin f.count → Visit n b h K s) (dst demand : ℕ)
    (pub : Arg → Word w) (mem : Memory w) (deck : At table f fresh (readings mem))
    (loaded : Frame.resident frame (readings pub) (readings mem))
    (triples : ∀ i, (visits i).tripleAt (readings mem) (f.triples+3*i.val))
    (banks : ∀ i, VertexAt mem (visits i).base (visits i).selector (visits i).vertex (visits i).ends (visits i).supply)
    (tableWord : (mem ((pub 0).val+47)).val=ptr) (dstWord : (mem ((pub 0).val+71)).val=dst)
    (frameRoom : (pub 0).val+112 ≤ fresh) (tableRoom : stop ≤ f.descriptors)
    (tripleRoom : f.triples+3*f.count ≤ f.descriptors) (banksRoom : ∀ i, (visits i).base+bankWidth n b h K s ≤ f.descriptors)
    (outputs : f.descriptors+2*f.count ≤ f.refs) (separate : f.refs+f.count*argumentWidth n b h K s ≤ dst)
    (room : dst+f.count < 2^w) : CubePacket.Prepared (inputs table f fresh visits dst demand) pub mem :=
  wordPrepared table f fresh (entry table) visits dst demand pub mem deck loaded triples banks tableWord dstWord
    frameRoom tableRoom tripleRoom banksRoom outputs separate room

end FiniteEvaluator.CubeDeck

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeReadSet
section
/-! # Physical memory words needed by the field cube lookup

The dynamic reference addresses and limits are reconstructed from the live
triples and fixed recipes. The frame entries used by this lookup exclude
the count word written by the owned-cell task builder.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubePacket

open VPVNP.BurstRAM RoutingISA BorderVNP.Cube BorderVNP.Cube.Tally DiagonalTallyPacketEmit

variable {F : Type*} [Fintype F] {n b h K s w : ℕ}
variable (P : Inputs n b h K s F) {pub : Arg → Word w} {mem mt : Memory w}

/-- Indices of the primary words read by the reference and scalar programs. -/
def frameWords : List ℕ := [45,46,47,71,78,79,80,81,82,83,84]

/-- All address intervals needed by the complete cube lookup. -/
inductive ReadAt (P : Inputs n b h K s F) (pub : Arg → Word w) : ℕ → Prop
  | frame (j : ℕ) (needed : j ∈ frameWords) : ReadAt P pub ((pub 0).val+j)
  | zero : ReadAt P pub P.frame.zeroAddr
  | one : ReadAt P pub P.frame.oneAddr
  | recipe (j : ℕ) (bound : j < (CubeConstants.recipes n b h K s).length) : ReadAt P pub (P.frame.recipes+j)
  | value (j : ℕ) (bound : j < 2^argumentWidth n b h K s) : ReadAt P pub (P.table+j)
  | triple (j : ℕ) (bound : j < 3*P.frame.count) : ReadAt P pub (P.frame.triples+j)
  | bank (i : Fin P.frame.count) (j : ℕ) (bound : j < bankWidth n b h K s) : ReadAt P pub ((P.visits i).base+j)

omit [Fintype F] in
/-- Transport the dynamic lookups using the actual immutable frame, triple
words and packet banks, together with the fixed recipe and scalar tables. -/
theorem word_transfer_of_tables {id : TableEntry n b h K s → ℕ} (original : WordPrepared P id pub mem)
    (fields : ∀ j ∈ frameWords, mt ((pub 0).val+j)=mem ((pub 0).val+j))
    (records : ∀ j < 3*P.frame.count, mt (P.frame.triples+j)=mem (P.frame.triples+j))
    (bank : ∀ i, ∀ j < bankWidth n b h K s, mt ((P.visits i).base+j)=mem ((P.visits i).base+j))
    (recipes : P.frame.recipeAt (readings mt) n b h K s)
    (zero : (mt P.frame.zeroAddr).val=0) (one : (mt P.frame.oneAddr).val=1)
    (deck : ∀ k < 2^argumentWidth n b h K s, (mt (P.table+k)).val =
      idTable (selectorOrder n K h) (vertexOrder _) id k) : WordPrepared P id pub mt := by
  have field (j : ℕ) (hj : j ∈ frameWords) := congrArg Fin.val (fields j hj)
  have orig := original.frame
  dsimp only [Frame.resident,readings] at orig
  obtain ⟨ct,tr,rec,refs,desc,lit0,lit1,wd,vs⟩ := orig
  have frame' : P.frame.resident (readings pub) (readings mt) :=
    ⟨(field 46 (by decide)).trans ct,(field 78 (by decide)).trans tr,(field 79 (by decide)).trans rec,
      (field 80 (by decide)).trans refs,(field 45 (by decide)).trans desc,(field 81 (by decide)).trans lit0,
      (field 82 (by decide)).trans lit1,(field 83 (by decide)).trans wd,(field 84 (by decide)).trans vs⟩
  have triple (i : Fin P.frame.count) (j : ℕ) (hj : j<3) :
      readings mt (P.frame.triples+3*i.val+j)=readings mem (P.frame.triples+3*i.val+j) := by
    rw [Nat.add_assoc]
    exact congrArg Fin.val (records _ (by have := i.isLt; omega))
  have triples (i : Fin P.frame.count) : (P.visits i).tripleAt (readings mt) (P.frame.triples+3*i.val) := by
    obtain ⟨a,b,c⟩ := original.triples i
    exact ⟨(triple i 0 (by decide)).trans a,(triple i 1 (by decide)).trans b,(triple i 2 (by decide)).trans c⟩
  have banks (i : Fin P.frame.count) :
      VertexAt mt (P.visits i).base (P.visits i).selector (P.visits i).vertex (P.visits i).ends (P.visits i).supply := by
    have keep (j : ℕ) (hj : j < bankWidth n b h K s) :=
      congrArg Fin.val (bank i j hj)
    have lower : selectorWidth n K h ≤ bankWidth n b h K s := by unfold bankWidth supplyBase; omega
    refine ⟨fun j => (keep j.val (j.isLt.trans_le lower)).trans ((original.banks i).selector j),
      fun e attached j => (keep _ ((demandOffset_range e j).2.trans_le (Nat.le_add_right _ _))).trans ((original.banks i).demand e attached j),
      fun e incident j => (keep _ (supplyOffset_range (P.visits i).selector e j).2).trans ((original.banks i).supply e incident j)⟩
  have fit := original.fits
  have fit' : Frame.Fits P.frame (readings mt) w (pub 0).val := by
    refine ⟨fit.frameBefore,fit.triplesBefore,?_,fit.outputs,fit.room,?_,?_⟩
    · intro i hi j hj
      have a := triple ⟨i,hi⟩ 1 (by decide)
      have b := triple ⟨i,hi⟩ 2 (by decide)
      simpa only [Frame.recipeAddr,a,b] using fit.recipesBefore i hi j hj
    · intro k hk
      have positive : 0<P.frame.width := by by_contra! h; have := Nat.eq_zero_of_le_zero h; simp_all
      have i : k/P.frame.width < P.frame.count := (Nat.div_lt_iff_lt_mul positive).mpr hk
      have j := Nat.mod_lt k positive
      have split : k/P.frame.width * P.frame.width + k%P.frame.width=k := by rw [Nat.mul_comm]; exact Nat.div_add_mod ..
      let t : Fin P.frame.count := ⟨k/P.frame.width,i⟩
      have old := (P.visits t).generatedRef P.frame (readings mem) t.val original.recipe (original.triples t) j
      have new := (P.visits t).generatedRef P.frame (readings mt) t.val recipes (triples t) j
      have eq := new.trans old.symm
      change P.frame.refValue (readings mt) (k/P.frame.width*P.frame.width+k%P.frame.width) =
        P.frame.refValue (readings mem) (k/P.frame.width*P.frame.width+k%P.frame.width) at eq
      rw [split] at eq
      exact eq ▸ fit.digit k hk
    · intro i hi
      have a := triple ⟨i,hi⟩ 1 (by decide)
      have b := triple ⟨i,hi⟩ 2 (by decide)
      simpa only [a,b] using fit.slice i hi
  exact ⟨frame',fit',recipes,triples,banks,zero,one,original.below,
    (field 47 (by decide)).trans original.tableWord,(field 71 (by decide)).trans original.dstWord,
    deck,original.tableFit,original.separate,original.room⟩

/-- The same physical relocation with the finite scalar deck's framed one-hot entries. -/
theorem transfer_of_tables (original : Prepared P pub mem)
    (fields : ∀ j ∈ frameWords, mt ((pub 0).val+j)=mem ((pub 0).val+j))
    (records : ∀ j < 3*P.frame.count, mt (P.frame.triples+j)=mem (P.frame.triples+j))
    (bank : ∀ i, ∀ j < bankWidth n b h K s, mt ((P.visits i).base+j)=mem ((P.visits i).base+j))
    (recipes : P.frame.recipeAt (readings mt) n b h K s)
    (zero : (mt P.frame.zeroAddr).val=0) (one : (mt P.frame.oneAddr).val=1)
    (deck : ∀ k < 2^argumentWidth n b h K s, (mt (P.table+k)).val =
      idTable (selectorOrder n K h) (vertexOrder _) (fun e => CubeWord.encode (P.entry e)) k) : Prepared P pub mt :=
  word_transfer_of_tables P original fields records bank recipes zero one deck

omit [Fintype F] in
/-- Complete cube operands transfer across any native stage preserving their actual words. -/
theorem WordPrepared.transfer {id : TableEntry n b h K s → ℕ} (original : WordPrepared P id pub mem)
    (same : ∀ a, ReadAt P pub a → mt a=mem a) : WordPrepared P id pub mt := by
  apply word_transfer_of_tables P original (fun j h => same _ (.frame j h)) (fun j h => same _ (.triple j h))
    (fun i j h => same _ (.bank i j h))
  · obtain ⟨width,vertices,read⟩ := original.recipe
    refine ⟨width,vertices,fun u v j hj => ?_⟩
    let i : Fin (argumentWidth n b h K s) := ⟨j,(recipe_length u v b s) ▸ hj⟩
    have small : (CubeConstants.recipeIndex u v i).val < (CubeConstants.recipes n b h K s).length := by
      simpa only [CubeConstants.recipes,List.length_ofFn] using (CubeConstants.recipeIndex u v i).isLt
    have keep := congrArg Fin.val (same _ (.recipe _ small))
    have atWord := read u v j hj
    rw [vertices,width,Nat.add_assoc P.frame.recipes _ j] at atWord ⊢
    rw [CubeConstants.recipeIndex_val] at keep
    exact keep.trans atWord
  · exact (congrArg Fin.val (same _ .zero)).trans original.zero
  · exact (congrArg Fin.val (same _ .one)).trans original.one
  · exact fun k hk => (congrArg Fin.val (same _ (.value _ hk))).trans (original.deck k hk)


/-- Complete framed finite-field operands survive stages preserving their live words. -/
theorem Prepared.transfer (original : Prepared P pub mem) (same : ∀ a, ReadAt P pub a → mt a=mem a) :
    Prepared P pub mt := WordPrepared.transfer P original same

end FiniteEvaluator.CubePacket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyCallReadback
section
/-! # Post-private-call readback of the cube and sparse tally words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem row_memory {s m es t mt} (run : Runs pub mac body s m es t mt) : mt=m := by
  obtain ⟨u,mu,_,_,_,owner,rest⟩ := Runs.seq_iff.mp run
  obtain ⟨v,mv,_,_,_,test,advance⟩ := Runs.seq_iff.mp rest
  have beginning := owner.memory_eq_of_storeFree (by decide)
  have end_ := advance.memory_eq_of_storeFree (by decide)
  obtain ⟨_,_,branch⟩ := eq_split test
  by_cases own : u 3=u 8
  · rw [ite_eq_left own] at branch
    obtain ⟨_,_,_,_,_,args,privateCall⟩ := Runs.seq_iff.mp branch
    exact end_.trans ((private_iff.mp privateCall).2.2.1.trans ((args.memory_eq_of_storeFree (by decide)).trans beginning))
  · rw [ite_eq_right own] at branch
    exact end_.trans ((branch.memory_eq_of_storeFree (by decide)).trans beginning)

/-- The private routine reads its burst interval. No successful cell dispatch path
writes the shared memory, including when a machine-word cursor happens to wrap. -/
theorem memory_after_owned_calls {s m es t mt} (run : Runs pub mac callOwnedCells s m es t mt) : mt=m := by
  obtain ⟨_,mu,_,_,_,prepare,loop⟩ := Runs.seq_iff.mp run
  have start : mu=m := prepare.memory_eq_of_storeFree (by decide)
  exact (loop.while_invariant 6 5 body (fun _ mm => mm=m)
    (fun held _ row => (row_memory row).trans held) rfl start).1

end RoutingISA.CellDispatch

namespace FiniteEvaluator.CubePacket

open VPVNP.BurstRAM RoutingISA

variable {n b h K s w : ℕ} {F : Type*} {P : Inputs n b h K s F}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {bank t : Bank w} {mem mt : Memory w} {es : List (TeamRAM.Event w)}

/-- The prepared real lookup frame, deck, owned vertex triples and local packet
banks survive all possible private choices and signs of the owned cell calls. -/
theorem Prepared.after_owned_calls [Fintype F] (prepared : Prepared P pub mem)
    (calls : Runs pub mac callOwnedCells bank mem es t mt) : Prepared P pub mt :=
  (CellDispatch.memory_after_owned_calls calls) ▸ prepared

/-- Each read word after the calls retains the value proved by the actual pre-call
prefix, independently of which cell paths returned. -/
theorem readAt_after_owned_calls {orig : Memory w} (reads : ∀ a,ReadAt P pub a → mem a=orig a)
    (calls : Runs pub mac callOwnedCells bank mem es t mt) : ∀ a,ReadAt P pub a → mt a=orig a :=
  (CellDispatch.memory_after_owned_calls calls) ▸ reads

end FiniteEvaluator.CubePacket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCells
section
/-! # Chronological field contraction of a team's prepared sparse cells

The team prepares its real compact packets, validates the owned rows at opcode
zero, and reads the surviving bit-major reports at opcode one. The complete
signed-path sum of the first stage and the physical scalar product of the second
stage use the same native program, memory and clock.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Cells

open VPVNP.BurstRAM RoutingISA FieldProcessor TeamContraction TeamRAM
open TypedTaskBuilder FiniteScalarRounds FiniteScalarLibrary
open scoped BigOperators Classical

variable {w n : ℕ} {F : Type*} [Field F] [Fintype F]

/-- The two consecutive fixed code fragments of a finite team's cell evaluator. -/
def code := Code.seq TypedBatch.runCells FiniteScalarBatch.code

/-- The true shared scalar library and signed translator installed at this team. -/
noncomputable def library (F : Type*) [Field F] [Fintype F] (codec : Codec := .dense) :=
  combine F (CompactMachine.siteLibrary codec.driver)

/-- The signed routine carries its terminal sign and the scalar routine carries its
actual field result read from the report words. -/
noncomputable def terminals (F : Type*) [Field F] [Fintype F] (codec : Codec := .dense) :=
  returns F (CompactMachine.siteLibrary codec.driver) (fun _ => signedReturn)

/-- All data words and local field reports consumed at the stage boundary. -/
structure Inputs (F : Type*) [Fintype F] where
  /-- Shared frame, table and arena addresses. -/
  layout : Layout
  /-- Numerical public image used to enumerate owned cells. -/
  publicMem : ℕ → ℕ
  /-- Owned packet tasks with their bit-major scalar reports. -/
  rows : ℕ → FiniteScalarBatch.Row
  /-- Sparse validator inputs indexed by the global call row. -/
  cells : ℕ → CompactMachine.CellInput
  /-- Binary digit width of the count word for each owned row. -/
  digits : ℕ → ℕ
  /-- Bits actually supplied for each local field-element count. -/
  claim : (i : ℕ) → Index F → Fin (digits i) → Bool

variable (X : Inputs F)

/-- Number of owned rows. -/
def Inputs.count := X.layout.before X.publicMem X.layout.cells
/-- The physically supplied signed validator task at one row. -/
def Inputs.tasks (i : ℕ) := (X.rows i).task

/-- The physical assertions on a prepared shared-memory image, covering actual
sparse source intervals, reported field bits, ownership, word cap and private clock. -/
structure Prepared (pub : Arg → Word w) (mem : Memory w) (n : ℕ) (codec : Codec := .dense) : Prop where
  pointer : (pub 0).val=X.layout.frame
  fields : X.layout.Fields (readings mem)
  width : (mem (X.layout.frame+30)).val=w
  countWord : (mem (X.layout.frame+90)).val=X.count
  room : X.layout.Room X.publicMem w
  arenas : X.layout.Arenas X.publicMem w X.tasks
  control : X.layout.SourceRange X.layout.control 8
  tails : X.layout.SourceRange X.layout.tails X.layout.cells
  ids : ∀ i < X.count, (X.rows i).cell=globalCell X.layout X.publicMem i
  stored : ∀ i < X.count, (X.tasks i).Stored mem X.layout.tasks i
  data : ∀ i < X.count, (X.tasks i).cell.Stored mem
  bank : ∀ i < X.count, (X.tasks i).cell.external=(X.rows i).supplied++(X.rows i).claims
  tail : ∀ i < X.count, (mem (X.layout.tails+(X.rows i).cell)).val=(X.rows i).claims.length
  stream : ∀ i < X.count, (X.rows i).claims=FiniteScalarRounds.stream F (X.claim i)
  scalarClock : ∀ i < X.count, 2*X.digits i*Fintype.card F < CompactMachine.nativeClock n
  placed : TypedBatch.PlacedRows pub mem X.tasks X.count n (codec.physical X.cells)
  privateClock : ∀ i < (CellDispatch.Frame.ofMemory pub mem).count,
    (mem ((CellDispatch.Frame.ofMemory pub mem).address i)).val=(CellDispatch.Frame.ofMemory pub mem).team →
      codec.Valid w n (X.cells i) i

/-- Native upper bound for packet preparation and all actual signed cell calls. -/
def Inputs.validatorCost (pub : Arg → Word w) (mem : Memory w) :=
  let f := CellDispatch.Frame.ofMemory pub mem
  let after := TypedBatch.written mem X.tasks X.count
  (TypedBatch.loadDirectory.slots+TypedBatch.setup.slots+
    (∑ i ∈ Finset.range X.count, TypedBatch.rowCharge (fun j => (X.tasks j).cell.cost w) i)+1)+
    (17+7*f.count+4*(f.ownedRows after 0 f.count).length+∑ i ∈ Finset.range X.count, ((X.tasks i).cell.burst w).length)

/-- Native upper bound for physically packing and reading just the report tails. -/
def Inputs.scalarCost :=
  FiniteScalarBatch.setup.slots+1+(FiniteScalarBatch.locate.slots+CompactWrite.setup.slots+FiniteScalarCall.count.slots+6)*X.count +
    (CompactWrite.step.slots+3)*(∑ j ∈ Finset.range X.count, (X.rows j).claims.length)

/-- The complete true field-return list, in physical owned-cell order. -/
noncomputable def Inputs.outputs : List F :=
  (List.range X.count).map fun j => ∏ i, (Fintype.equivFin F).symm i ^ FieldPowers.digits (List.ofFn (X.claim j i))

/-- The fixed team code on the actual allocated field/cell data yields a finite
dictionary of *all* native histories, with exactly the product of the real sparse
validator weights and the finite-field reports, including zero-weight paths. -/
theorem prepared_value_for (codec : Codec) (pub : Arg → Word w) (s : Bank w) (mem : Memory w) (n : ℕ) (h : Prepared X pub mem n codec) :
    let fuel := CompactMachine.nativeClock n
    let mac := TeamSiteEvents.macros (library F codec) fuel
    let f := CellDispatch.Frame.ofMemory pub mem
    ∃ paths : Finset (List (TeamRAM.Event w)),
      (∀ bits es, execute (code.program.fetch pub mac) ⟨0,s⟩ mem bits = some es ↔ es∈paths ∧ es.map TeamRAM.Event.choices=bits) ∧
      (∀ es ∈ paths, Within (X.validatorCost pub mem+X.scalarCost) (TeamScales.width n (1/2)) (n^25) es) ∧
      (∑ es ∈ paths, weight pub (library F codec) (terminals F codec) fuel code s es) =
        ((((f.ownedRows mem 0 f.count).map (fun i => (X.cells i).weight)).prod : ℤ) : F) * X.outputs.prod := by
  intro fuel mac f
  let after := TypedBatch.written mem X.tasks X.count
  have ff : f = ⟨X.layout.team,X.layout.calls,X.layout.cells⟩ := by
    have fo := h.fields.outer
    change readings mem X.layout.frame = _ ∧ _ at fo
    change CellDispatch.Frame.mk _ _ _ = _
    rw [h.pointer]
    exact (congrArg (fun t => CellDispatch.Frame.mk t _ _) fo.1).trans (congrArg₂ (CellDispatch.Frame.mk _) fo.2.2.1 fo.2.2.2.1)
  have froom : f.base+3*f.count ≤ 2^w := by rw [ff]; exact h.room.calls.le
  have fits : (pub 0).val+90 < 2^w := by rw [h.pointer]; have := h.room.frame; omega
  have table : (mem ((pub 0).val+89)).val = X.layout.tasks := h.pointer ▸ h.fields.outer.2.2.2.2.2.2.1
  have width : (mem ((pub 0).val+30)).val = w := h.pointer ▸ h.width
  have len : (mem ((pub 0).val+90)).val = X.count := h.pointer ▸ h.countWord
  have space : X.layout.tasks+7*X.count ≤ 2^w :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (X.layout.before_le X.publicMem X.layout.cells)) _).trans h.room.tasks.le
  have alloc := allocated X.layout X.publicMem h.room h.arenas
  have ctrl := control X.layout X.publicMem h.room h.arenas h.pointer ff
  have rooms (i : ℕ) (hi : i<X.count) : (X.tasks i).callRow+2 < 2^w ∧ (X.tasks i).cell.Room w := by
    constructor
    · rw [(h.arenas.starts i hi).1,Layout.call]
      have one := (global_spec X.layout X.publicMem hi).1
      have total := h.room.calls
      omega
    · exact task_room X.layout X.publicMem h.room h.arenas hi
  obtain ⟨pre,t,prep,cost,accept,bound,ival⟩ := codec.team_value pub s mem X.tasks X.cells mac
    fits width table len space alloc (fun i hi => ⟨h.stored i hi,h.data i hi⟩) rooms ctrl h.placed froom h.privateClock
  have install : CompactMachine.install codec.driver n mac = mac := install_combined F codec.driver n
  rw [install] at prep accept
  let old := CompactBatch.preparedHistories pre f pub after (CompactMachine.choices codec.driver n)
  have admitsRun (es) : es∈old ↔ ∃ z mz, Runs pub mac TypedBatch.runCells s mem es z mz := by
    constructor
    · intro yes
      have run := (accept (es.map TeamRAM.Event.choices) es).mpr ⟨yes,rfl⟩
      exact ((Code.execute_iff_runs (by decide : TypedBatch.runCells.withoutAccept=true)).mp run).1
    · rintro ⟨z,mz,r⟩
      exact ((accept _ es).mp r.execute).1
  have budget (es) (yes : es ∈ old) : Within (X.validatorCost pub mem) (TeamScales.width n (1/2)) (n^25) es := by
    have small := bound es yes
    exact ⟨small.cost.trans (Nat.add_le_add_right cost _),small.length,small.choices⟩
  have decompose {es z mz} (r : Runs pub mac TypedBatch.runCells s mem es z mz) :
      ∃ fs, Runs pub mac callOwnedCells t after fs z mz := by
    obtain ⟨v,mv,xs,ys,_,first,second⟩ := Runs.seq_iff.mp r
    obtain ⟨rfl,rfl,rfl⟩ := prep.unique_of_deterministic (by decide : TypedBatch.entry.deterministic=true) first
    exact ⟨ys,second⟩
  have same {es z mz gs v mv} (r : Runs pub mac TypedBatch.runCells s mem es z mz) (q : Runs pub mac TypedBatch.runCells s mem gs v mv) : z=v ∧ mz=mv := by
    obtain ⟨_,first⟩ := decompose r
    obtain ⟨_,second⟩ := decompose q
    exact CellDispatch.same_post first second
  have suffix {es z mz} (r : Runs pub mac TypedBatch.runCells s mem es z mz) :
      ∃ gs v mv, Runs pub mac FiniteScalarBatch.code z mz gs v mv ∧ Within X.scalarCost (TeamScales.width n (1/2)) (n^25) gs ∧
        weight pub (library F codec) (terminals F codec) fuel FiniteScalarBatch.code z gs = X.outputs.prod ∧
        ∀ fs u mu, Runs pub mac FiniteScalarBatch.code z mz fs u mu → fs=gs := by
    obtain ⟨_,dispatch⟩ := decompose r
    have preserved : CellDispatch.Frame.ofMemory pub after = f := ctrl.survives.1
    have sp : (CellDispatch.Frame.ofMemory pub after).base+3*(CellDispatch.Frame.ofMemory pub after).count ≤ 2^w := by rw [preserved]; exact froom
    obtain ⟨_,_,_,_,_,rfl⟩ := CellDispatch.directory_decode (by omega) sp dispatch
    obtain ⟨gs,v,run,small,_,reads,clean,unique⟩ := FiniteScalarBatch.prepared_field F (CompactMachine.siteLibrary codec.driver)
      (fun _ => signedReturn) pub z mem X.layout X.publicMem X.rows X.digits X.claim h.pointer h.fields h.width h.countWord h.room
      h.arenas h.control h.tails h.ids h.stored h.data h.bank h.tail h.stream h.scalarClock h.placed.cap
    refine ⟨gs,v,_,run,small,?_,fun fs u mu q => (unique fs u mu q).1⟩
    apply scalar_weight pub _ _ _ run X.outputs _ (fun e he => (clean e he).2)
    simpa only [Inputs.outputs,Inputs.count,List.map_map,Function.comp_def] using reads
  obtain ⟨paths,passes,limits,val⟩ := continue_histories pub (library F codec) (terminals F codec) fuel TypedBatch.runCells FiniteScalarBatch.code s mem old
    (X.validatorCost pub mem) X.scalarCost (TeamScales.width n (1/2)) (n^25) X.outputs.prod admitsRun budget same suffix
  refine ⟨paths,?_,limits,?_⟩
  · intro bits es
    exact (Code.execute_iff_runs (by decide : code.withoutAccept=true)).trans (and_congr_left fun _ => (passes es).symm)
  · unfold code
    rw [val]
    apply congrArg (· * X.outputs.prod)
    calc
      _ = ∑ es ∈ old, ((pathWeight es : ℤ) : F) := by
        apply Finset.sum_congr rfl
        intro es he
        obtain ⟨_,_,r⟩ := (admitsRun es).mp he
        exact old_weight pub (CompactMachine.siteLibrary codec.driver) fuel r (by decide)
      _ = ((∑ es ∈ old, pathWeight es : ℤ) : F) := by simp only [Int.cast_sum]
      _ = _ := congrArg (fun z : ℤ => (z:F)) ival

/-- The contiguous-format specialization of the complete chronological field stage. -/
theorem prepared_value (pub : Arg → Word w) (s : Bank w) (mem : Memory w) (n : ℕ) (h : Prepared X pub mem n) :
    let fuel := CompactMachine.nativeClock n
    let mac := TeamSiteEvents.macros (library F) fuel
    let f := CellDispatch.Frame.ofMemory pub mem
    ∃ paths : Finset (List (TeamRAM.Event w)),
      (∀ bits es, execute (code.program.fetch pub mac) ⟨0,s⟩ mem bits = some es ↔ es∈paths ∧ es.map TeamRAM.Event.choices=bits) ∧
      (∀ es ∈ paths, Within (X.validatorCost pub mem+X.scalarCost) (TeamScales.width n (1/2)) (n^25) es) ∧
      (∑ es ∈ paths, weight pub (library F) (terminals F) fuel code s es) =
        ((((f.ownedRows mem 0 f.count).map (fun i => (X.cells i).weight)).prod : ℤ) : F) * X.outputs.prod :=
  prepared_value_for X .dense pub s mem n h

end FiniteEvaluator.Cells

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCellsPost
section
/-! # Shared state after the finite-field cell stage

The signed validator may admit several private branch strings. Every
returning cell stage leaves the same register bank and the same pair of
chronologically written memory images, so its continuation can read the
original scalar column and frame in their allocated regions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Cells

open VPVNP.BurstRAM RoutingISA TypedTaskBuilder

variable {w n : ℕ} {F : Type*} [Fintype F]
variable (X : Inputs F) {pub : Arg → Word w} {m : Memory w}

/-- Exact memory image of the signed packet stores followed by the scalar stores. -/
def Inputs.post (mem : Memory w) : Memory w :=
  FiniteScalarBatch.written (TypedBatch.written mem X.tasks X.count) X.rows X.count

/-- Both writes preserve all words below the scratch arena and outside the published call table. -/
theorem post_outside {codec : Codec} (h : Prepared X pub m n codec) {a : ℕ} (below : a<X.layout.scratch)
    (apart : a<X.layout.calls ∨ X.layout.calls+3*X.layout.cells≤a) : X.post m a=m a := by
  unfold Inputs.post
  rw [FiniteScalarBatch.written_below _ _ _ _ (fun j hj => by
    have start := (h.arenas.starts j hj).2.1
    change (X.rows j).task.cell.scratchBase = _ at start
    omega)]
  exact TypedBatch.preserve m X.tasks (i:=0) (Nat.zero_le _) a
    (fun j _ hj => TypedTaskBuilder.below X.layout X.publicMem h.arenas hj below apart)

/-- Any word in a protected source column survives the entire stage. -/
theorem post_source {codec : Codec} (h : Prepared X pub m n codec) {base len i : ℕ}
    (range : X.layout.SourceRange base len) (hi : i<len) : X.post m (base+i)=m (base+i) :=
  post_outside X h (by have := range.end_le; omega) (by rcases range.calls with hl|hr <;> omega)

/-- Every word of the 112-word frame survives the entire stage. -/
theorem post_frame {codec : Codec} (h : Prepared X pub m n codec) {i : ℕ} (hi : i<112) :
    X.post m ((pub 0).val+i)=m ((pub 0).val+i) := by
  rw [h.pointer]
  exact post_outside X h (by have := h.arenas.calls; have := h.room.outputs.1; omega)
    (.inl (by have := h.room.outputs.1; omega))

/-- Erasing only the private events exposes the common terminal registers and memory
of any two actual returning runs, even with different private signs and tapes. -/
theorem same_post {mac : TeamOpcode.Macros w 8} {s es t mt fs z mz}
    (left : Runs pub mac code s m es t mt) (right : Runs pub mac code s m fs z mz) : t=z ∧ mt=mz := by
  obtain ⟨_,a⟩ := left.eraseCalls
  obtain ⟨_,b⟩ := right.eraseCalls
  exact (a.unique_of_deterministic (by decide) b).2

/-- On every returning branch, the literal validator and scalar opcodes perform
exactly the specified chronological writes to the live shared memory. -/
theorem post_memory_for [Field F] (codec : Codec) (h : Prepared X pub m n codec) {s es z mz}
    (r : Runs pub (TeamSiteEvents.macros (library F codec) (CompactMachine.nativeClock n)) code s m es z mz) :
    mz=X.post m := by
  let mac := TeamSiteEvents.macros (w:=w) (library F codec) (CompactMachine.nativeClock n)
  let after := TypedBatch.written m X.tasks X.count
  have frameFit : (pub 0).val+90 < 2^w := by rw [h.pointer]; have := h.room.frame; omega
  have source : (m ((pub 0).val+89)).val = X.layout.tasks := h.pointer ▸ h.fields.outer.2.2.2.2.2.2.1
  have space : X.layout.tasks+7*X.count ≤ 2^w := by
    have count := X.layout.before_le X.publicMem X.layout.cells
    have bound := h.room.tasks
    unfold Inputs.count
    omega
  have rooms (i : ℕ) (hi : i<X.count) : (X.tasks i).callRow+2 < 2^w ∧ (X.tasks i).cell.Room w := by
    refine ⟨?_,task_room X.layout X.publicMem h.room h.arenas hi⟩
    rw [(h.arenas.starts i hi).1,Layout.call]
    have one := (global_spec X.layout X.publicMem hi).1
    have bound := h.room.calls
    omega
  obtain ⟨_,t,entry,_,_⟩ := TypedBatch.entry_run pub mac s m X.tasks frameFit (h.pointer ▸ h.width)
    source (h.pointer ▸ h.countWord) space (allocated X.layout X.publicMem h.room h.arenas)
    (fun i hi => ⟨h.stored i hi,h.data i hi⟩) rooms
  obtain ⟨v,mv,_,_,_,first,last⟩ := Runs.seq_iff.mp r
  obtain ⟨u,mu,_,_,_,head,dispatch⟩ := Runs.seq_iff.mp first
  obtain ⟨_,rfl,rfl⟩ := entry.unique_of_deterministic (by decide) head
  have frame : CellDispatch.Frame.ofMemory pub m = ⟨X.layout.team,X.layout.calls,X.layout.cells⟩ := by
    have f := h.fields.outer
    change CellDispatch.Frame.mk _ _ _ = _
    rw [h.pointer]
    exact (congrArg (fun t => CellDispatch.Frame.mk t _ _) f.1).trans
      (congrArg₂ (CellDispatch.Frame.mk _) f.2.2.1 f.2.2.2.1)
  have saved := (control X.layout X.publicMem h.room h.arenas h.pointer frame).survives.1
  have capacity : (CellDispatch.Frame.ofMemory pub after).base+3*(CellDispatch.Frame.ofMemory pub after).count ≤ 2^w := by
    rw [show CellDispatch.Frame.ofMemory pub after = _ from saved,frame]
    exact h.room.calls.le
  obtain ⟨_,_,_,_,_,rfl⟩ := CellDispatch.directory_decode (by omega) capacity dispatch
  obtain ⟨_,_,_,_,_,_,_,only⟩ := FiniteScalarBatch.prepared_field F (CompactMachine.siteLibrary codec.driver)
    (fun _ => signedReturn) pub v m X.layout X.publicMem X.rows X.digits X.claim h.pointer
    h.fields h.width h.countWord h.room h.arenas h.control h.tails h.ids h.stored h.data h.bank h.tail h.stream
    h.scalarClock h.placed.cap
  exact (only _ _ _ last).2.2

/-- The dense private input returns the same chronological packet and scalar stores. -/
theorem post_memory [Field F] (h : Prepared X pub m n) {s es z mz}
    (r : Runs pub (TeamSiteEvents.macros (library F) (CompactMachine.nativeClock n)) code s m es z mz) :
    mz=X.post m :=
  post_memory_for X .dense h r

end FiniteEvaluator.Cells

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCellsNative
section
/-! # The bounded field path sum of a prepared cell evaluator

The continuation starts in its real post-broadcast memory. Its clock excludes
the wide startup, broadcast, and the two selector instructions. The finite
dictionary counts every returning path of the code, including zero field weights.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA RoutingISA.Pins TeamContraction FiniteDiagonal
open scoped BigOperators Classical


variable {w m g : ℕ} {Q Γ : Type} {F : Type*} [Field F]
variable (pub : Arg → Word w) (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : FieldProcessor.Returns Q Γ F m 8) (fuel : ℕ)

/-- The field path sum on an arbitrary incoming RAM image, at its actual three
resource limits. Every field return is read from the fetched private opcode. -/
noncomputable def boundedWeight (c : Code) (s : Bank w) (mem : Memory w) (ticks burst clock : ℕ) : F :=
  letI := Fintype.ofFinite (Evaluator.BoundedReturns c pub (TeamSiteEvents.macros lib fuel) s mem ticks burst clock)
  ∑ z : Evaluator.BoundedReturns c pub (TeamSiteEvents.macros lib fuel) s mem ticks burst clock, weight pub lib ret fuel c s z.val.val.1

/-- An exact finite history dictionary reindexes the true bounded path sum when
every one of its histories fits all three charged cutoffs. -/
theorem boundedWeight_eq_history_sum {c : Code} {s : Bank w} {mem : Memory w} {ticks burst clock : ℕ}
    (paths : Finset (List (TeamRAM.Event w))) (falls : c.withoutAccept = true)
    (accept : ∀ bs es, TeamRAM.execute (c.program.fetch pub (TeamSiteEvents.macros lib fuel)) ⟨0,s⟩ mem bs = some es ↔
      es ∈ paths ∧ es.map TeamRAM.Event.choices = bs)
    (limits : ∀ es ∈ paths, Within ticks burst clock es) :
    boundedWeight pub lib ret fuel c s mem ticks burst clock = ∑ es ∈ paths, weight pub lib ret fuel c s es := by
  let mac : TeamOpcode.Macros w 8 := TeamSiteEvents.macros lib fuel
  let Z := Evaluator.BoundedReturns c pub mac s mem ticks burst clock
  let := Fintype.ofFinite Z
  let events (z : Z) : ↥paths := ⟨z.val.val.1,((accept _ _).mp z.val.property.execute).1⟩
  have bij : Function.Bijective events := by
    constructor
    · intro x y e
      have eq := congrArg Subtype.val e
      obtain ⟨es,t,mt⟩ := x.val.property.eq_of_shared_events y.val.property (congrArg (· ++ []) eq)
      exact Subtype.ext (Subtype.ext (Prod.ext es (Prod.ext t mt)))
    · intro es
      obtain ⟨⟨t,mt,run⟩,_⟩ := (Code.execute_iff_runs falls).mp ((accept _ _).mpr ⟨es.property,rfl⟩)
      exact ⟨⟨⟨(es.val,t,mt),run⟩,limits _ es.property⟩,rfl⟩
  let E := Equiv.ofBijective events bij
  exact (E.sum_comp fun es => weight pub lib ret fuel c s es.val).trans (Finset.sum_coe_sort ..)

theorem weight_one {c s mem es z mz} (run : Runs pub (TeamSiteEvents.macros lib fuel) c s mem es z mz)
    (det : c.deterministic = true) (unsigned : c.unsigned = true) : weight pub lib ret fuel c s es = 1 :=
  pathProduct_ordinary_positive _ _ _ _ _ _ _ (TeamRAM.execute_spec run.execute).1
    (ordinary_of_deterministic run det) (fun e he => (run.unsigned_events unsigned e he).2)

private theorem weight_right {yes no : Code} {x y : Reg} {s mem es z mz}
    (h : s x ≠ s y) (run : Runs pub (TeamSiteEvents.macros lib fuel) no s mem es z mz) :
    weight pub lib ret fuel (.ifEq x y yes no) s (tick w::es) = weight pub lib ret fuel no s es := by
  let c := Code.ifEq x y yes no
  obtain ⟨xs,hx⟩ := spelling run
  have cond : Fork.bit s (Fork.eq x y) = false := by simp [Fork.bit,h]
  have branch := forkSpelling (Fork.eq x y) yes no (s := s) (by simpa only [cond, Bool.false_eq_true,ite_false] using hx)
  have marked := branch.linked c (label c) 0 c.slots (selfContains c)
  have body := hx.linked no (label no) 0 no.slots (selfContains no)
  have first (a : Code) : label a 0 = 0 := by ext; simp [label]
  rw [first] at marked body
  simp only [Fork.event] at marked
  have full : Runs pub (TeamSiteEvents.macros lib fuel) c s mem (tick w::es) z mz := Runs.ifEq (by simpa only [h,ite_false] using run)
  change FieldProcessor.pathProduct c.program _ _ _ _ _ _ = FieldProcessor.pathProduct no.program _ _ _ _ _ _
  rw [trace_value lib ret fuel (DiagonalResidueRAM.at_last full),trace_value lib ret fuel (DiagonalResidueRAM.at_last run),marked,body]
  simp [value,tick,TeamRAM.Sign.value]

theorem selector_weight (f : BroadcastFrame) {c s mem es z mz} (stable : f.Stable (readings s))
    (positive : (mem f.dst).val ≠ 0)
    (body : Runs pub (TeamSiteEvents.macros lib fuel) c (Function.update s 10 (mem f.dst)) mem es z mz) :
    weight pub lib ret fuel (Evaluator.select c) s (Evaluator.dispatchEvents f mem es) =
      weight pub lib ret fuel c (Function.update s 10 (mem f.dst)) es := by
  let b := Function.update s 10 (mem f.dst)
  have guard : b 10 ≠ b 0 := by
    intro e
    have h := congrArg Fin.val e
    simp only [b,Function.update_self,Function.update_of_ne (by decide : (0 : Reg) ≠ 10)] at h
    exact positive (h.trans stable.1)
  have load := Runs.load pub (TeamSiteEvents.macros lib fuel) 10 9 s mem
  rw [show (s 9).val = f.dst from stable.2.2.2.2.2.2.2.2.2.1] at load
  have branch : Runs pub (TeamSiteEvents.macros lib fuel) (.ifEq 10 0 Evaluator.unit c) b mem (tick w::es) z mz :=
    Runs.ifEq (by simpa only [guard,ite_false] using body)
  exact (weight_seq pub lib ret fuel load branch).trans (by
    rw [weight_one pub lib ret fuel load rfl rfl,one_mul,weight_right pub lib ret fuel guard body])

/-- Bijection between the true field-weighted wide-boot paths and the bounded
body returns on the positive branch. It preserves the chronological tape after
the fixed prefix, and reads every field return at its relocated opcode. -/
theorem positive_weightedBodyEquiv (c : Code) {L : Pins.Layout} (fields : ProcessorFields L) (f : BroadcastFrame)
    (s : Bank w) {pre post after hs b mb} (startup : Runs pub (TeamSiteEvents.macros lib fuel) wideStartup s
      (Evaluator.processorMemory fields w) pre post after)
    (header : Runs pub (TeamSiteEvents.macros lib fuel) readBroadcast post after hs b mb)
    (stable : f.Stable (readings b)) (positive : (mb f.dst).val ≠ 0) (falls : c.withoutAccept = true)
    (ticks burst clock : ℕ) (fit : pre.length+hs.length+2 ≤ ticks) :
    let M := Evaluator.processorMachine (dispatchTable wideStartup c) pub (TeamSiteEvents.macros lib fuel) s fields
    ∃ E : Evaluator.BoundedReturns c pub (TeamSiteEvents.macros lib fuel) (Function.update b 10 (mb f.dst)) mb
        (ticks-(pre.length+hs.length+2)) burst clock ≃ NativePath M ticks burst clock,
      ∀ x, (E x).val = Evaluator.dispatchPrefix f mb pre hs ++ x.val.val.1 ∧
        weight pub lib ret fuel (dispatchTable wideStartup c) s (E x).val =
          weight pub lib ret fuel c (Function.update b 10 (mb f.dst)) x.val.val.1 := by
  intro M
  obtain ⟨E,events⟩ := charged_positiveBodyEquiv fields f startup header stable positive falls ticks burst clock fit
  refine ⟨E,fun x => ⟨events x,?_⟩⟩
  have body := x.val.property
  have branch : Runs pub (TeamSiteEvents.macros lib fuel) (Evaluator.select c) b mb
      (Evaluator.dispatchEvents f mb x.val.val.1) x.val.val.2.1 x.val.val.2.2 :=
    (Evaluator.select_iff f c b mb stable).mpr ⟨_,rfl,by simpa only [positive,ite_false] using body⟩
  have path := events x
  rw [path]
  have rearrange : Evaluator.dispatchPrefix f mb pre hs ++ x.val.val.1 = pre ++ (hs ++ Evaluator.dispatchEvents f mb x.val.val.1) := by
    simp [Evaluator.dispatchPrefix,Evaluator.dispatchEvents,List.append_assoc]
  rw [rearrange,dispatchTable,weight_seq pub lib ret fuel startup (header.seq branch),weight_seq pub lib ret fuel header branch,
    weight_one pub lib ret fuel startup (by decide) (by decide),weight_one pub lib ret fuel header (by decide) (by decide),one_mul,one_mul]
  exact selector_weight pub lib ret fuel f stable positive body

/-- On the positive tag, the actual wide-boot table and its bounded continuation
have identical field sums. The remaining clock subtracts precisely the two
real prefix lengths and two dispatch instructions. -/
theorem positive_native_sum (c : Code) {L : Pins.Layout} (fields : ProcessorFields L) (f : BroadcastFrame)
    (s : Bank w) {pre post after hs b mb} (startup : Runs pub (TeamSiteEvents.macros lib fuel) wideStartup s
      (Evaluator.processorMemory fields w) pre post after)
    (header : Runs pub (TeamSiteEvents.macros lib fuel) readBroadcast post after hs b mb)
    (stable : f.Stable (readings b)) (positive : (mb f.dst).val ≠ 0) (falls : c.withoutAccept = true)
    (ticks burst clock : ℕ) (fit : pre.length+hs.length+2 ≤ ticks) :
    let M := Evaluator.processorMachine (dispatchTable wideStartup c) pub (TeamSiteEvents.macros lib fuel) s fields
    letI := Fintype.ofFinite (NativePath M ticks burst clock)
    (∑ p : NativePath M ticks burst clock, weight pub lib ret fuel (dispatchTable wideStartup c) s p.val) =
      boundedWeight pub lib ret fuel c (Function.update b 10 (mb f.dst)) mb (ticks-(pre.length+hs.length+2)) burst clock := by
  intro M
  let := Fintype.ofFinite (NativePath M ticks burst clock)
  let := Fintype.ofFinite (Evaluator.BoundedReturns c pub (TeamSiteEvents.macros lib fuel) (Function.update b 10 (mb f.dst))
    mb (ticks-(pre.length+hs.length+2)) burst clock)
  obtain ⟨E,events⟩ := positive_weightedBodyEquiv pub lib ret fuel c fields f s startup header stable positive falls ticks burst clock fit
  unfold boundedWeight
  rw [← E.sum_comp (fun z => weight pub lib ret fuel (dispatchTable wideStartup c) s z.val)]
  apply Finset.sum_congr rfl
  intro x _
  exact (events x).2

namespace Cells

variable [Fintype F] (X : Inputs F)

/-- A prepared field-cell image evaluates its actual sparse validators and reports
in the bounded-return model on that memory. No initialized-header assumption is
needed for this continuation. -/
theorem bounded_prepared (s : Bank w) (mem : Memory w) (n ticks burst clock : ℕ)
    (h : Prepared X pub mem n) (time : X.validatorCost pub mem + X.scalarCost ≤ ticks)
    (words : TeamScales.width n (1/2) ≤ burst) (choices : n^25 ≤ clock) :
    let f := CellDispatch.Frame.ofMemory pub mem
    boundedWeight pub (library F) (terminals F) (CompactMachine.nativeClock n) code s mem ticks burst clock =
      ((((f.ownedRows mem 0 f.count).map (fun i => (X.cells i).weight)).prod : ℤ) : F) * X.outputs.prod := by
  obtain ⟨paths,accept,limits,val⟩ := prepared_value X pub s mem n h
  apply Eq.trans (boundedWeight_eq_history_sum pub _ _ _ paths (by decide) accept _) val
  intro es he
  have q := limits es he
  exact ⟨q.cost.trans time,fun e hh => (q.length e hh).trans words,fun e hh => (q.choices e hh).trans choices⟩

/-- The full bounded field sum of wide startup, positive-tag dispatch and the
prepared cell evaluator. Both scalar and signed opcodes execute in the physical
program after loading the broadcast word. -/
theorem wide_prepared (n : ℕ) {L : Pins.Layout} (fields : ProcessorFields L) (f : BroadcastFrame)
    (s : Bank w) {pre post after hs b mb}
    (startup : Runs pub (TeamSiteEvents.macros (library F) (CompactMachine.nativeClock n)) wideStartup s
      (Evaluator.processorMemory fields w) pre post after)
    (header : Runs pub (TeamSiteEvents.macros (library F) (CompactMachine.nativeClock n)) readBroadcast post after hs b mb)
    (stable : f.Stable (readings b)) (positive : (mb f.dst).val ≠ 0)
    (ticks burst clock : ℕ) (h : Prepared X pub mb n)
    (time : pre.length+hs.length+2 + (X.validatorCost pub mb+X.scalarCost) ≤ ticks)
    (words : TeamScales.width n (1/2) ≤ burst) (choices : n^25 ≤ clock) :
    let M := Evaluator.processorMachine (dispatchTable wideStartup code) pub
      (TeamSiteEvents.macros (library F) (CompactMachine.nativeClock n)) s fields
    letI := Fintype.ofFinite (NativePath M ticks burst clock)
    let d := CellDispatch.Frame.ofMemory pub mb
    (∑ p : NativePath M ticks burst clock,
      weight pub (library F) (terminals F) (CompactMachine.nativeClock n) (dispatchTable wideStartup code) s p.val) =
      ((((d.ownedRows mb 0 d.count).map (fun i => (X.cells i).weight)).prod : ℤ) : F) * X.outputs.prod :=
  (positive_native_sum pub _ _ _ code fields f s startup header stable positive (by decide) _ _ _ (by omega)).trans
    (bounded_prepared pub X _ mb n _ _ _ h (by omega) words choices)

end Cells
end FiniteEvaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubePost
section
/-! # The cube evaluator on the actual memory left by the cell routines

The cell argument writer, signed validators, and finite scalar packer preserve
the allocated input regions of the cube lookup. In particular, the bounds for
dynamic recipe addresses and resolved input references hold in the final
memory, where the next native instructions execute.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA TypedTaskBuilder BorderVNP.Cube BorderVNP.Cube.Tally DiagonalTallyPacketEmit

variable {F : Type*} [Fintype F] {n b h K s w N : ℕ}
variable {pub : Arg → Word w} {mem : Memory w}
variable (X : Cells.Inputs F) {codec : Cells.Codec} (hc : Cells.Prepared X pub mem N codec)

namespace CubePacket

variable (P : Inputs n b h K s F)

include hc in
/-- Transport the protected live frame, triple stream and owned packet banks once
the scalar/recipe deck has been located in the actual post-cell memory. -/
private theorem post_of_tables (original : Prepared P pub mem)
    (tripleRange : X.layout.SourceRange P.frame.triples (3*P.frame.count))
    (bankRange : ∀ i, X.layout.SourceRange (P.visits i).base (bankWidth n b h K s))
    (recipes : P.frame.recipeAt (readings (X.post mem)) n b h K s)
    (zero : ((X.post mem) P.frame.zeroAddr).val=0) (one : ((X.post mem) P.frame.oneAddr).val=1)
    (deck : ∀ k < 2^argumentWidth n b h K s, ((X.post mem) (P.table+k)).val =
      idTable (selectorOrder n K h) (vertexOrder _) (fun e => CubeWord.encode (P.entry e)) k) :
    Prepared P pub (X.post mem) := by
  apply transfer_of_tables P original _ (fun j hj => Cells.post_source X hc tripleRange hj)
    (fun i j hj => Cells.post_source X hc (bankRange i) hj) recipes zero one deck
  intro j hj
  apply Cells.post_frame X hc
  simp [frameWords] at hj
  omega

/-- A scalar deck may use separate allocated intervals for its two literals,
fixed recipe table and finite-field value table. -/
structure Sources (l : Layout) : Prop where
  /-- Memory word containing literal zero. -/
  zero : l.SourceRange P.frame.zeroAddr 1
  /-- Memory word containing literal one. -/
  one : l.SourceRange P.frame.oneAddr 1
  /-- Row-major fixed address recipes. -/
  recipes : l.SourceRange P.frame.recipes (CubeConstants.recipes n b h K s).length
  /-- Scalar table indexed by the generated bits. -/
  values : l.SourceRange P.table (2^argumentWidth n b h K s)
  /-- The runtime triples of all owned vertices. -/
  triples : l.SourceRange P.frame.triples (3*P.frame.count)
  /-- Physical selector, demand and incident supply words for each owned visit. -/
  banks : ∀ i, l.SourceRange (P.visits i).base (bankWidth n b h K s)

include hc in
/-- The original cube inputs survive the entire cell stage on their allocated
intervals, including every computed address read by the native lookup. -/
theorem Prepared.post (original : Prepared P pub mem) (sources : Sources P X.layout) :
    Prepared P pub (X.post mem) := by
  apply original.transfer P
  intro a h
  cases h with
  | frame j needed =>
    apply Cells.post_frame X hc
    simp [frameWords] at needed
    omega
  | zero => exact Cells.post_source X hc sources.zero (i:=0) (by decide)
  | one => exact Cells.post_source X hc sources.one (i:=0) (by decide)
  | recipe j bound => exact Cells.post_source X hc sources.recipes bound
  | value j bound => exact Cells.post_source X hc sources.values bound
  | triple j bound => exact Cells.post_source X hc sources.triples bound
  | bank i j bound => exact Cells.post_source X hc (sources.banks i) bound

end CubePacket

namespace CubeDeck

variable (table : TableEntry n b h K s → F) (f : Frame) (fresh : ℕ)
variable (visits : Fin f.count → Visit n b h K s) (dst demand : ℕ)

local notation "packet" => inputs table f fresh visits dst demand
local notation "stop" => CubeConstants.arenaEnd fresh (entry table)

include hc in
/-- For the assembled native initializer there is just one common protected deck.
The runtime triples and the routed packet bits each remain in their original
source regions when the succeeding evaluator reads them. -/
theorem prepared_post (original : CubePacket.Prepared packet pub mem)
    (deckRange : X.layout.SourceRange fresh (stop-fresh))
    (tripleRange : X.layout.SourceRange f.triples (3*f.count))
    (bankRange : ∀ i, X.layout.SourceRange (visits i).base (bankWidth n b h K s)) :
    CubePacket.Prepared packet pub (X.post mem) := by
  have deck : At table f fresh (readings mem) := ⟨original.recipe,original.deck,original.zero,original.one⟩
  have retained := At.preserve table f fresh deck f (mem':=readings (X.post mem)) (fun a lo hi => by
    have eq : fresh+(a-fresh)=a := by omega
    have word := Cells.post_source X hc deckRange (i:=a-fresh) (by omega)
    rw [eq] at word
    exact congrArg Fin.val word)
  exact CubePacket.post_of_tables X hc packet original tripleRange bankRange retained.recipe retained.zero retained.one retained.words

end CubeDeck
end FiniteEvaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCellsCube
section
/-! # The complete local field multiplier of the positive diagonal branch

The actual finite sparse validator, its scalar readback, and the cube vertex
lookup share one native program and one chronological memory. The packet
lookup consumes the independently supplied cube vertex inputs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CellsCube

open VPVNP.BurstRAM RoutingISA FieldProcessor TeamContraction TeamRAM
open scoped BigOperators Classical

variable {w dim b h K s : ℕ} {F : Type*} [Field F] [Fintype F]

/-- Actual local positive-branch multiplication after routing and field report preparation. -/
def code : Code := .seq Cells.code CubePacket.code

/-- The additional single-word scalar input and its private clock fit uniformly
at large lengths, also at one processor. The field deck is fixed before the length. -/
theorem eventually_cube_width (F : Type*) [Fintype F] :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ r w : ℕ, 1≤r → TeamScales.logWidth r n ≤ w →
      2*Fintype.card F < w ∧ 2*Fintype.card F < CompactMachine.nativeClock n ∧ 1 ≤ TeamScales.width n (1/2) := by
  filter_upwards [Filter.eventually_ge_atTop (2^(2*Fintype.card F):ℕ),Filter.eventually_ge_atTop (2*Fintype.card F+1:ℕ),Filter.eventually_ge_atTop (1:ℕ)] with n hp hn npos
  intro r w hr hw
  have log : Nat.clog 2 (n+1) ≤ TeamScales.logWidth r n := (GeometryAdviceRate.indexWidths hr npos).2.1
  have enough : 2*Fintype.card F < Nat.clog 2 (n+1) := (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by omega)
  have pow : n ≤ n^25 := Nat.le_self_pow (by decide : 25≠0) n
  have rn : 1 ≤ (n:ℝ) := by exact_mod_cast npos
  refine ⟨enough.trans_le (log.trans hw),?_,?_⟩
  · unfold CompactMachine.nativeClock; omega
  · exact (Nat.le_floor_iff (by positivity : 0 ≤ (n:ℝ)^(1/2:ℝ))).mpr (by simpa using Real.one_le_rpow rn (by norm_num : (0:ℝ) ≤ 1/2))

variable (X : Cells.Inputs F) (Y : CubePacket.Inputs dim b h K s F)

/-- All native path weights of the linked field team, summed on their real
incoming memory and within the measured local time and burst bounds. The cube
reads its actual visit arrays from the memory left by the signed validators and
field report packs. -/
theorem prepared_value_for (codec : Cells.Codec) (pub : Arg → Word w) (bank : Bank w) (mem : Memory w) (n : ℕ)
    (cells : Cells.Prepared X pub mem n codec) (cube : CubePacket.Prepared Y pub (X.post mem))
    (wide : 2*Fintype.card F<w) (clock : 2*Fintype.card F<CompactMachine.nativeClock n)
    (oneWord : 1≤TeamScales.width n (1/2)) :
    let fuel := CompactMachine.nativeClock n
    let lib := Cells.library F codec
    let mac := TeamSiteEvents.macros lib fuel
    let f := CellDispatch.Frame.ofMemory pub mem
    ∃ paths : Finset (List (TeamRAM.Event w)),
      (∀ bs es, execute (code.program.fetch pub mac) ⟨0,bank⟩ mem bs = some es ↔ es∈paths ∧ es.map TeamRAM.Event.choices=bs) ∧
      (∀ es ∈ paths, Within (X.validatorCost pub mem+X.scalarCost+Y.cost) (TeamScales.width n (1/2)) (n^25) es) ∧
      (∑ es ∈ paths, weight pub lib (Cells.terminals F codec) fuel code bank es) =
        ((((f.ownedRows mem 0 f.count).map (fun i => (X.cells i).weight)).prod : ℤ) : F) * X.outputs.prod * ∏ i, Y.scalar i := by
  intro fuel lib mac f
  obtain ⟨initial,accept,cost,val⟩ := Cells.prepared_value_for X codec pub bank mem n cells
  have admitsRun (es) : es∈initial ↔ ∃ z mz, Runs pub mac Cells.code bank mem es z mz := by
    constructor
    · intro hi
      exact ((Code.execute_iff_runs (by decide : Cells.code.withoutAccept=true)).mp
        ((accept (es.map TeamRAM.Event.choices) es).mpr ⟨hi,rfl⟩)).1
    · rintro ⟨_,_,r⟩; exact ((accept _ es).mp r.execute).1
  have later {es z mz} (r : Runs pub mac Cells.code bank mem es z mz) :
      ∃ gs t mt, Runs pub mac CubePacket.code z mz gs t mt ∧ Within Y.cost (TeamScales.width n (1/2)) (n^25) gs ∧
        weight pub lib (Cells.terminals F codec) fuel CubePacket.code z gs = ∏ i, Y.scalar i ∧
        ∀ fs v mv, Runs pub mac CubePacket.code z mz fs v mv → fs=gs := by
    obtain rfl := Cells.post_memory_for X codec cells r
    obtain ⟨gs,t,mt,path,limit,v,_,only⟩ := CubePacket.run Y pub (CompactMachine.siteLibrary codec.driver)
      (fun _ => signedReturn) fuel z (X.post mem) cube wide clock
    exact ⟨gs,t,mt,path,⟨limit.cost,fun e he => (limit.length e he).trans oneWord,
      fun e he => (limit.choices e he).trans (Nat.zero_le _)⟩,v,fun fs u mu rr => (only fs u mu rr).1⟩
  obtain ⟨paths,steps,limits,weighted⟩ := continue_histories pub lib (Cells.terminals F codec) fuel Cells.code CubePacket.code bank mem initial
    (X.validatorCost pub mem+X.scalarCost) Y.cost (TeamScales.width n (1/2)) (n^25) (∏ i, Y.scalar i)
    admitsRun cost (fun a b => Cells.same_post a b) later
  refine ⟨paths,?_,limits,?_⟩
  · intro bs es
    exact (Code.execute_iff_runs (by decide : code.withoutAccept=true)).trans (and_congr_left fun _ => (steps es).symm)
  · exact weighted.trans (congrArg (· * ∏ i, Y.scalar i) val)

/-- Dense cell packets followed by the cube vertex lookups give the local product
of the validator weights, field reports, and cube entries. -/
theorem prepared_value (pub : Arg → Word w) (bank : Bank w) (mem : Memory w) (n : ℕ)
    (cells : Cells.Prepared X pub mem n) (cube : CubePacket.Prepared Y pub (X.post mem))
    (wide : 2*Fintype.card F<w) (clock : 2*Fintype.card F<CompactMachine.nativeClock n)
    (oneWord : 1≤TeamScales.width n (1/2)) :
    let fuel := CompactMachine.nativeClock n
    let lib := Cells.library F
    let mac := TeamSiteEvents.macros lib fuel
    let f := CellDispatch.Frame.ofMemory pub mem
    ∃ paths : Finset (List (TeamRAM.Event w)),
      (∀ bs es, execute (code.program.fetch pub mac) ⟨0,bank⟩ mem bs = some es ↔ es∈paths ∧ es.map TeamRAM.Event.choices=bs) ∧
      (∀ es ∈ paths, Within (X.validatorCost pub mem+X.scalarCost+Y.cost) (TeamScales.width n (1/2)) (n^25) es) ∧
      (∑ es ∈ paths, weight pub lib (Cells.terminals F) fuel code bank es) =
        ((((f.ownedRows mem 0 f.count).map (fun i => (X.cells i).weight)).prod : ℤ) : F) * X.outputs.prod * ∏ i, Y.scalar i :=
  prepared_value_for X Y .dense pub bank mem n cells cube wide clock oneWord

end FiniteEvaluator.CellsCube

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCellsCubeNative
section
/-! # Charged field path sum of the sparse-cell and cube evaluator

The cube continuation consumes the true post-cell RAM image. The full wide
startup and positive dispatch retain their native cost and read both private
routines at the program counters of the assembled table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CellsCube

open VPVNP.BurstRAM RoutingISA RoutingISA.Pins TeamContraction FiniteDiagonal
open scoped BigOperators Classical

variable {w dim b h K d : ℕ} {F : Type*} [Field F] [Fintype F]
variable (X : Cells.Inputs F) (Y : CubePacket.Inputs dim b h K d F) (pub : Arg → Word w)

/-- All real charged returns of the consecutive validator, report and cube stages
have total field value equal to the three corresponding products. -/
theorem bounded_prepared_for (codec : Cells.Codec) (bank : Bank w) (mem : Memory w) (n ticks burst clock : ℕ)
    (cells : Cells.Prepared X pub mem n codec) (cube : CubePacket.Prepared Y pub (X.post mem))
    (wide : 2*Fintype.card F<w) (fuel : 2*Fintype.card F<CompactMachine.nativeClock n)
    (oneWord : 1≤TeamScales.width n (1/2))
    (time : X.validatorCost pub mem+X.scalarCost+Y.cost ≤ ticks)
    (words : TeamScales.width n (1/2) ≤ burst) (choices : n^25 ≤ clock) :
    let f := CellDispatch.Frame.ofMemory pub mem
    boundedWeight pub (Cells.library F codec) (Cells.terminals F codec) (CompactMachine.nativeClock n) code bank mem ticks burst clock =
      ((((f.ownedRows mem 0 f.count).map (fun i => (X.cells i).weight)).prod : ℤ) : F) * X.outputs.prod * ∏ i, Y.scalar i := by
  obtain ⟨paths,accept,limits,val⟩ := prepared_value_for X Y codec pub bank mem n cells cube wide fuel oneWord
  apply Eq.trans (boundedWeight_eq_history_sum pub _ _ _ paths (by decide) accept _) val
  intro es he
  have q := limits es he
  exact ⟨q.cost.trans time,fun e hh => (q.length e hh).trans words,fun e hh => (q.choices e hh).trans choices⟩

/-- All real charged returns of the consecutive validator, report and cube stages
have total field value equal to the three corresponding products. -/
theorem bounded_prepared (bank : Bank w) (mem : Memory w) (n ticks burst clock : ℕ)
    (cells : Cells.Prepared X pub mem n) (cube : CubePacket.Prepared Y pub (X.post mem))
    (wide : 2*Fintype.card F<w) (fuel : 2*Fintype.card F<CompactMachine.nativeClock n)
    (oneWord : 1≤TeamScales.width n (1/2))
    (time : X.validatorCost pub mem+X.scalarCost+Y.cost ≤ ticks)
    (words : TeamScales.width n (1/2) ≤ burst) (choices : n^25 ≤ clock) :
    let f := CellDispatch.Frame.ofMemory pub mem
    boundedWeight pub (Cells.library F) (Cells.terminals F) (CompactMachine.nativeClock n) code bank mem ticks burst clock =
      ((((f.ownedRows mem 0 f.count).map (fun i => (X.cells i).weight)).prod : ℤ) : F) * X.outputs.prod * ∏ i, Y.scalar i :=
  bounded_prepared_for X Y pub .dense bank mem n ticks burst clock cells cube wide fuel oneWord time words choices

/-- Execute wide startup and the positive tag before the combined local evaluator.
The total tick limit charges the actual startup, broadcast, selector, sparse
validation, scalar readback and cube lookup. -/
theorem wide_prepared (n : ℕ) {L : Pins.Layout} (fields : ProcessorFields L) (f : BroadcastFrame)
    (bank : Bank w) {pre post after hs loaded mb}
    (startup : Runs pub (TeamSiteEvents.macros (Cells.library F) (CompactMachine.nativeClock n)) wideStartup bank
      (Evaluator.processorMemory fields w) pre post after)
    (header : Runs pub (TeamSiteEvents.macros (Cells.library F) (CompactMachine.nativeClock n)) readBroadcast post after hs loaded mb)
    (stable : f.Stable (readings loaded)) (positive : (mb f.dst).val ≠ 0)
    (ticks burst clock : ℕ) (cells : Cells.Prepared X pub mb n) (cube : CubePacket.Prepared Y pub (X.post mb))
    (wide : 2*Fintype.card F<w) (fuel : 2*Fintype.card F<CompactMachine.nativeClock n)
    (oneWord : 1≤TeamScales.width n (1/2))
    (time : pre.length+hs.length+2 + (X.validatorCost pub mb+X.scalarCost+Y.cost) ≤ ticks)
    (words : TeamScales.width n (1/2) ≤ burst) (choices : n^25 ≤ clock) :
    let M := Evaluator.processorMachine (dispatchTable wideStartup code) pub
      (TeamSiteEvents.macros (Cells.library F) (CompactMachine.nativeClock n)) bank fields
    letI := Fintype.ofFinite (NativePath M ticks burst clock)
    let localFrame := CellDispatch.Frame.ofMemory pub mb
    (∑ p : NativePath M ticks burst clock,
      weight pub (Cells.library F) (Cells.terminals F) (CompactMachine.nativeClock n) (dispatchTable wideStartup code) bank p.val) =
      ((((localFrame.ownedRows mb 0 localFrame.count).map (fun i => (X.cells i).weight)).prod : ℤ) : F) * X.outputs.prod * ∏ i, Y.scalar i :=
  (positive_native_sum pub _ _ _ code fields f bank startup header stable positive (by decide) _ _ _ (by omega)).trans
    (bounded_prepared X Y pub _ mb n _ _ _ cells cube wide fuel oneWord (by omega) words choices)

end FiniteEvaluator.CellsCube

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorBoundedSequence
section
/-! # Chronological field sums across a charged evaluator sequence

A returning prefix can spend different amounts of time on different private
choices. Each continuation uses the exact remaining tick budget and the bank
and shared memory returned by that particular prefix.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA TeamContraction
open scoped BigOperators Classical

variable {w m g : ℕ} {Q Γ : Type} {F : Type*} [Field F]

theorem within_seq {es fs : List (TeamRAM.Event w)} {ticks burst clock : ℕ} :
    Within ticks burst clock (es++fs) ↔ Within ticks burst clock es ∧
      Within (ticks-traceCost es) burst clock fs := by
  have eq : traceCost (es++fs) = traceCost es+traceCost fs := VPVNP.RAMBuckets.cost_append ..
  constructor
  · intro h
    have ct : traceCost (es++fs) ≤ ticks := h.cost
    rw [eq] at ct
    exact ⟨⟨(Nat.le_add_right ..).trans ct,fun e he => h.length e (List.mem_append_left _ he),
      fun e he => h.choices e (List.mem_append_left _ he)⟩,
      ⟨by change traceCost fs ≤ _; omega,fun e he => h.length e (List.mem_append_right _ he),
        fun e he => h.choices e (List.mem_append_right _ he)⟩⟩
  · rintro ⟨a,b⟩
    have ac : traceCost es ≤ ticks := a.cost
    have bc : traceCost fs ≤ ticks-traceCost es := b.cost
    exact ⟨eq.trans_le (by omega),fun e he => (List.mem_append.mp he).elim (a.length e) (b.length e),
      fun e he => (List.mem_append.mp he).elim (a.choices e) (b.choices e)⟩

variable (pub : Arg → Word w) (lib : Fin 8 → TeamSite.Macro Q Γ m g)
variable (a b : Code) (s : Bank w) (mem : Memory w) (ticks burst clock : ℕ)

/-- Split a genuine bounded execution exactly at its native sequence boundary.
Both stages retain their true event choices and the same word and private caps. -/
noncomputable def chargedSeqEquiv (mac : TeamOpcode.Macros w 8) :
    (Σ x : Evaluator.BoundedReturns a pub mac s mem ticks burst clock,
      Evaluator.BoundedReturns b pub mac x.val.val.2.1 x.val.val.2.2 (ticks-traceCost x.val.val.1) burst clock) ≃
      Evaluator.BoundedReturns (.seq a b) pub mac s mem ticks burst clock := by
  let Raw := Σ x : Evaluator.Returns a pub mac s mem, Evaluator.Returns b pub mac x.val.2.1 x.val.2.2
  let both (z : Raw) := Within ticks burst clock z.1.val.1 ∧ Within (ticks-traceCost z.1.val.1) burst clock z.2.val.1
  let combine := Evaluator.seqReturnEquiv a b pub mac s mem
  let check := combine.subtypeEquiv (p := both) (q := fun z => Within ticks burst clock z.val.1) fun z =>
    (within_seq (es := z.1.val.1) (fs := z.2.val.1)).symm
  refine Equiv.trans ?_ check
  exact ⟨fun ⟨x,y⟩ => ⟨⟨x.val,y.val⟩,x.property,y.property⟩,
    fun z => ⟨⟨z.val.1,z.property.1⟩,⟨z.val.2,z.property.2⟩⟩,fun _ => rfl,fun _ => rfl⟩

/-- Native events of the full charged sequence are exactly those of the prefix
followed by the events from its true post-state. -/
theorem chargedSeqEquiv_events (mac : TeamOpcode.Macros w 8)
    (x : Evaluator.BoundedReturns a pub mac s mem ticks burst clock)
    (y : Evaluator.BoundedReturns b pub mac x.val.val.2.1 x.val.val.2.2 (ticks-traceCost x.val.val.1) burst clock) :
    (chargedSeqEquiv pub a b s mem ticks burst clock mac ⟨x,y⟩).val.val.1 = x.val.val.1++y.val.val.1 := rfl

/-- The exact bounded field sum for consecutive linked stages, including
arbitrary guessed prefixes and any resource cutoff that truncates a continuation. -/
theorem boundedWeight_seq (ret : FieldProcessor.Returns Q Γ F m 8) (fuel : ℕ) :
    let mac := TeamSiteEvents.macros (w := w) lib fuel
    letI := Fintype.ofFinite (Evaluator.BoundedReturns a pub mac s mem ticks burst clock)
    boundedWeight pub lib ret fuel (.seq a b) s mem ticks burst clock =
      ∑ x : Evaluator.BoundedReturns a pub mac s mem ticks burst clock,
        weight pub lib ret fuel a s x.val.val.1 *
          boundedWeight pub lib ret fuel b x.val.val.2.1 x.val.val.2.2 (ticks-traceCost x.val.val.1) burst clock := by
  intro mac
  let A := Evaluator.BoundedReturns a pub mac s mem ticks burst clock
  let B (x : A) := Evaluator.BoundedReturns b pub mac x.val.val.2.1 x.val.val.2.2 (ticks-traceCost x.val.val.1) burst clock
  let := Fintype.ofFinite A
  let (x : A) := Fintype.ofFinite (B x)
  let := Fintype.ofFinite (Evaluator.BoundedReturns (.seq a b) pub mac s mem ticks burst clock)
  let E := chargedSeqEquiv pub a b s mem ticks burst clock mac
  unfold boundedWeight
  rw [← E.sum_comp (fun z => weight pub lib ret fuel (.seq a b) s z.val.val.1),Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  exact weight_seq pub lib ret fuel x.val.property y.val.property

end FiniteEvaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorBoundedReassociation
section
/-! # Moving a sequence boundary in a compiled field evaluator

Rebracketing a list of stages preserves each real event history, both returned
states, the three charged limits and every field scalar. Each side fetches
private calls from its own emitted program counter table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA TeamContraction
open scoped BigOperators Classical

variable {w m g : ℕ} {Q Γ : Type} {F : Type*} [Field F]
variable (pub : Arg → Word w) (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : FieldProcessor.Returns Q Γ F m 8) (fuel : ℕ)

theorem reassociate_run (mac : TeamOpcode.Macros w 8) (stages : List Code) (a b : Code) {s mem es t mt} :
    Runs pub mac (stages.foldr Code.seq (.seq a b)) s mem es t mt ↔
      Runs pub mac (.seq (stages.foldr Code.seq a) b) s mem es t mt := by
  induction stages generalizing s mem es t mt with
  | nil => rfl
  | cons c cs ih =>
    constructor
    · intro r
      obtain ⟨u,mu,fs,gs,rfl,first,rest⟩ := Runs.seq_iff.mp r
      obtain ⟨v,mv,hs,ys,rfl,mid,last⟩ := Runs.seq_iff.mp (ih.mp rest)
      exact List.append_assoc .. ▸ (first.seq mid).seq last
    · intro r
      obtain ⟨v,mv,xs,ys,rfl,left,last⟩ := Runs.seq_iff.mp r
      obtain ⟨u,mu,fs,hs,rfl,first,mid⟩ := Runs.seq_iff.mp left
      exact (List.append_assoc ..).symm ▸ first.seq (ih.mpr (mid.seq last))

/-- On each physical returning run, moving the final sequence boundary retains
the fetched field product, including the individual private routine identifiers. -/
theorem reassociate_weight (stages : List Code) (a b : Code) {s mem es t mt}
    (run : Runs pub (TeamSiteEvents.macros lib fuel) (stages.foldr Code.seq (.seq a b)) s mem es t mt) :
    weight pub lib ret fuel (stages.foldr Code.seq (.seq a b)) s es =
      weight pub lib ret fuel (.seq (stages.foldr Code.seq a) b) s es := by
  induction stages generalizing s mem es t mt with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨u,mu,fs,gs,rfl,first,rest⟩ := Runs.seq_iff.mp run
    obtain ⟨v,mv,hs,ys,rfl,mid,last⟩ := Runs.seq_iff.mp ((reassociate_run pub (TeamSiteEvents.macros lib fuel) cs a b).mp rest)
    simp only [List.foldr_cons]
    rw [weight_seq pub lib ret fuel first rest,ih rest,weight_seq pub lib ret fuel mid last,
      ← List.append_assoc,weight_seq pub lib ret fuel (first.seq mid) last,weight_seq pub lib ret fuel first mid,mul_assoc]

/-- Changing a bracket in the physical stage sequence preserves each returning
history and its complete final state, also with the exact three cutoffs. -/
noncomputable def reassociateEquiv (mac : TeamOpcode.Macros w 8) (stages : List Code) (a b : Code) (s : Bank w) (mem : Memory w)
    (ticks burst clock : ℕ) :
    Evaluator.BoundedReturns (stages.foldr Code.seq (.seq a b)) pub mac s mem ticks burst clock ≃
      Evaluator.BoundedReturns (.seq (stages.foldr Code.seq a) b) pub mac s mem ticks burst clock := by
  let E : Evaluator.Returns (stages.foldr Code.seq (.seq a b)) pub mac s mem ≃
      Evaluator.Returns (.seq (stages.foldr Code.seq a) b) pub mac s mem :=
    Equiv.subtypeEquivRight fun _ => reassociate_run pub mac stages a b
  exact E.subtypeEquiv fun _ => Iff.rfl

/-- Every charged history retains all original events, registers and shared
memory under the sequence reassociation. -/
theorem reassociateEquiv_val (mac : TeamOpcode.Macros w 8) (stages : List Code) (a b : Code) (s : Bank w) (mem : Memory w)
    (ticks burst clock : ℕ) (x : Evaluator.BoundedReturns (stages.foldr Code.seq (.seq a b)) pub mac s mem ticks burst clock) :
    (reassociateEquiv pub mac stages a b s mem ticks burst clock x).val.val = x.val.val := rfl

/-- Exact bounded sum equality for a finite list of linked source fragments, with
identical post-state and trace costs on both sides of the regrouping. -/
theorem reassociate_boundedWeight (stages : List Code) (a b : Code) (s : Bank w) (mem : Memory w)
    (ticks burst clock : ℕ) :
    boundedWeight pub lib ret fuel (stages.foldr Code.seq (.seq a b)) s mem ticks burst clock =
      boundedWeight pub lib ret fuel (.seq (stages.foldr Code.seq a) b) s mem ticks burst clock := by

  let left := stages.foldr Code.seq (.seq a b)
  let right := Code.seq (stages.foldr Code.seq a) b
  let mac := TeamSiteEvents.macros (w := w) lib fuel
  let charged := reassociateEquiv pub mac stages a b s mem ticks burst clock
  let := Fintype.ofFinite (Evaluator.BoundedReturns left pub mac s mem ticks burst clock)
  let := Fintype.ofFinite (Evaluator.BoundedReturns right pub mac s mem ticks burst clock)
  unfold boundedWeight
  apply Finset.sum_equiv charged (by simp)
  exact fun x _ => reassociate_weight pub lib ret fuel stages a b x.val.property

end FiniteEvaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCodecWitness
section
/-! # Report-dependent field descriptions for a single fixed physical decoder

The private report choices change the bytes described at the source. Every
sparse description nevertheless drives the same physical table and field
return. This permits one fixed machine before any report choices are made.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA

/-- Use the attained logical sparse fields in the proof of a fixed decoder. -/
def Cells.Codec.withFields (codec : Cells.Codec) (fields : ℕ → SparseExterior.Field) : Cells.Codec :=
  match codec with
  | .dense => .dense
  | .sparse _ => .sparse fields

/-- For every trace budget the proof's fields yield exactly the same native
field weighted sum on the actual instruction table. -/
theorem Cells.Codec.bounded_withFields {F : Type*} [Field F] [Fintype F] {w : ℕ}
    (codec : Cells.Codec) (fields : ℕ → SparseExterior.Field) (pub : Arg → Word w)
    (fuel : ℕ) (c : Code) (s : Bank w) (m : Memory w) (ticks burst clock : ℕ) :
    boundedWeight pub (Cells.library F (codec.withFields fields)) (Cells.terminals F (codec.withFields fields))
      fuel c s m ticks burst clock =
    boundedWeight pub (Cells.library F codec) (Cells.terminals F codec) fuel c s m ticks burst clock := by
  cases codec <;> rfl

end FiniteEvaluator

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0378x0
section


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeOpenCensus
section
/-! # The physical width of the private description prefix in each receiving cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA
open Directory Directory.PrivateBank
open scoped Classical

variable {D s m n C e k w J A : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {σ : Type*} [Fintype σ]
variable (N : Network D P bits) (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n) (F : Fields s m n C e k w σ) {x : σ → Bool}
variable (net : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val=c.val)
variable (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
variable (original : Fin J → N.Site) (live : Fin A → P) (frame origin desc gap : ℕ)
variable {mem : ℕ → ℕ} (image : Image F (siteID ∘ original) (portID ∘ live) x origin mem)
local notation "l" => privateLayout frame origin m C J desc gap

/-- The original supplied inputs, the one reserved gap and exactly the
descriptions assigned to this cell occupy the complete compact receiving slab. -/
theorem cell_bank_size (c : Fin C) :
    let slots := fun v : SuppliedWord N cell => v.1
    let getCell := Sum.elim (Sum.elim slots id) (cell ∘ original)
    let widths := Sum.elim (Sum.elim (supplyWidth N cell) (fun _ : Fin C => gap)) (fun _ : Fin J => desc)
    DataSlabs.size getCell widths c =
      suppliedSize N cell c+gap+DataSlabs.size (cell ∘ original) (fun _ => desc) c := by
  intro slots getCell widths
  change (∑ i, if getCell i=c then widths i else 0)=_
  rw [Fintype.sum_sum_type]
  change DataSlabs.size (Sum.elim slots id) (Sum.elim (supplyWidth N cell) (fun _ : Fin C => gap)) c + _=_
  rw [reservedSize,dataSlabs_size]
  rfl

include net codes fit image

/-- The RAM census of every final cell equals the semantic supplied widths
and the original descriptions whose retained hosts lie in this cell. -/
theorem Image.private_census (c : Fin C) :
    mem ((l).supplied+c.val)+gap+PrivatePlacement.prefixCounts ((l).owner mem) desc J c.val =
      suppliedSize N cell c+gap+DataSlabs.size (cell ∘ original) (fun _ => desc) c := by
  have facts := image.placed N cell aux siteID edgeID portID F net codes fit original live origin mem
  have owners (i : Fin J) : (l).owner mem i.val = (cell (original i)).val := by
    simpa only [privateLayout,PrivatePlacement.Layout.owner,Directory.ISA.placement,Nat.mul_comm 2 i.val]
      using congrArg Prod.fst (facts.1 i)
  have supplied : mem ((l).supplied+c.val)=suppliedSize N cell c := by
    simpa only [privateLayout,PrivatePlacement.Layout.supplied,bases,Nat.mul_comm 2 m] using facts.2.1 c
  rw [supplied]
  apply congrArg (suppliedSize N cell c + gap + ·)
  have loc (i : Fin J) : (cell ∘ original) i=c ↔ (l).owner mem i.val=c.val :=
    Fin.ext_iff.trans (by simp only [owners,Function.comp_apply])
  simp only [DataSlabs.size,loc,PrivatePlacement.prefixCounts]
  exact (Fin.sum_univ_eq_sum_range (fun i => if (l).owner mem i=c.val then desc else 0) J).symm

/-- Actual cell-wise capacity proves all native prefix pointers fit. This only
charges descriptions belonging to the currently addressed cell. -/
theorem Image.privateFit_of_census {stride : ℕ} (fr : frame+92 < 2^w)
    (ctl : mem (frame+92)+8 < 2^w) (arr : (bases origin m C J).livePairs < 2^w)
    (strideFit : stride < 2^w) (room : ∀ c, suppliedSize N cell c+gap+
      DataSlabs.size (cell ∘ original) (fun _ => desc) c ≤ stride) : (l).Fits w mem := by
  have facts := image.placed N cell aux siteID edgeID portID F net codes fit original live origin mem
  have owners (i : Fin J) : (l).owner mem i.val = (cell (original i)).val := by
    simpa only [privateLayout,PrivatePlacement.Layout.owner,Directory.ISA.placement,Nat.mul_comm 2 i.val]
      using congrArg Prod.fst (facts.1 i)
  constructor
  case frame => exact fr
  case control => exact ctl
  case owners => intro i hi; exact (owners ⟨i,hi⟩).trans_lt (cell (original ⟨i,hi⟩)).isLt
  case values =>
    intro i hi
    let c := cell (original ⟨i,hi⟩)
    have key : (l).owner mem i=c.val := owners ⟨i,hi⟩
    have full := (image.private_census N cell aux siteID edgeID portID F net codes fit original live
      frame origin desc gap c).trans_le (room c)
    have mono : PrivatePlacement.prefixCounts ((l).owner mem) desc (i+1) c.val ≤
        PrivatePlacement.prefixCounts ((l).owner mem) desc J c.val :=
      Finset.sum_le_sum_of_subset (Finset.range_mono hi)
    simp only [PrivatePlacement.prefixCounts,Finset.sum_range_succ,key,ite_true] at mono
    change mem ((l).supplied+(l).owner mem i)+gap+PrivatePlacement.prefixCounts ((l).owner mem) desc i ((l).owner mem i) < _ ∧
      PrivatePlacement.prefixCounts ((l).owner mem) desc i ((l).owner mem i)+desc < _
    rw [key]
    unfold PrivatePlacement.prefixCounts at full ⊢
    omega
  all_goals dsimp only [privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied] at arr ⊢
  all_goals omega

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorPrepareReportsBatch
section
/-! # Complete traversal and exact tape replay of native finite report preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM TeamRAM
open TeamContraction

/-- All memory updates, in true owned-row order. -/
def image (l : Layout) (rows : List Row) (m : ℕ → ℕ) := rows.foldl (fun mem row => row.image l mem) m

/-- The public three header reads and address bounds at their actual
chronological locations. The recursively computed memory is the preceding
row's explicit counter and bit image. -/
def Inputs (l : Layout) (w : ℕ) : List Row → ℕ → (ℕ → ℕ) → Prop
  | [],_,_ => True
  | r::rs,p,m => r.Stored p m ∧ r.Fits l w p ∧ Inputs l w rs (p+6) (r.image l m)

/-- All report guesses, and all deterministic work for exactly those rows. -/
def ticks : List Row → ℕ
  | [] => 1
  | r::rs => 1+(beginCell.slots+publish.slots+6*r.bits.length+6)+ticks rs

private theorem loop_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : Layout) (rows : List Row) (s : Bank w) (m : Memory w) (p : ℕ)
    (loaded : l.Loaded (readings s)) (ptr : (s 0).val=p) (stop : (s 1).val=p+6*rows.length)
    (inputs : Inputs l w rows p (readings m)) :
    ∃ es t mt, Runs pub mac (.whileLt 0 1 cell) s m es t mt ∧
      TraceOK es (rows.flatMap Row.bits) (ticks rows) ∧ traceCost es=ticks rows ∧ readings mt=image l rows (readings m) := by
  induction rows generalizing s m p with
  | nil =>
    have endLoop : ¬s 0<s 1 := by change ¬(s 0).val<(s 1).val; simp [ptr,stop]
    exact ⟨_,s,m,.whileDone endLoop,by simp [TraceOK,tick,ticks],
      by simp [traceCost,tick,ticks,VPVNP.RAMBuckets.cost,TeamTranscript.Action.extra],rfl⟩
  | cons r rs ih =>
    have advance : p+6*(r::rs).length=p+6+6*rs.length := by simp; omega
    have runLoop : s 0<s 1 := by change (s 0).val<(s 1).val; rw [ptr,stop,advance]; omega
    obtain ⟨es,u,mu,one,trace,cost,mem,pos,limit,keep⟩ :=
      cell_run pub mac s m l r p ptr loaded inputs.1 inputs.2.1
    obtain ⟨fs,t,mt,rest,tail,bound,final⟩ := ih u mu (p+6) keep pos (limit.trans (stop.trans advance)) (mem ▸ inputs.2.2)
    refine ⟨_,_,_,.whileStep runLoop one rest,?_,?_,?_⟩
    · rw [ticks,show 1+(beginCell.slots+publish.slots+6*r.bits.length+6)+ticks rs =
        (beginCell.slots+publish.slots+6*r.bits.length+6+ticks rs)+1 by omega]
      exact (trace.append tail).cons_tick
    · change 1+traceCost (es++fs)=_
      rw [show traceCost (es++fs)=traceCost es+traceCost fs from VPVNP.RAMBuckets.cost_append ..,cost,bound,ticks]
      omega
    · rw [final,mem]; rfl

/-- A complete native preparation for any chosen chronological field report
bits. The final image covers all report tails and all supplement counters,
and every prefix bit is consumed at its real owned-cell address. -/
theorem prepare_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (rows : List Row) (ptr : (pub 0).val=l.frame) (seed : l.Seed rows.length (readings m))
    (frame : l.frame+92 < 2^w) (control : l.control+27 < 2^w) (room : l.headers+6*rows.length < 2^w)
    (inputs : Inputs l w rows l.headers (readings m)) :
    ∃ es t mt, Runs pub mac prepareReports s m es t mt ∧ TraceOK es (rows.flatMap Row.bits) es.length ∧
      traceCost es ≤ setup.slots+ticks rows ∧ readings mt=image l rows (readings m) := by
  obtain ⟨as,u,init,head,hcost,loaded,pos,stop⟩ := setup_run pub mac s m l rows.length ptr seed frame control room
  obtain ⟨bs,t,mt,run,body,bcost,mem⟩ := loop_run pub mac l rows u m l.headers loaded pos stop inputs
  refine ⟨_,_,_,init.seq run,?_,?_,mem⟩
  · simpa only [List.nil_append,List.length_append,← body.1] using head.append body
  · rw [show traceCost (as++bs)=traceCost as+traceCost bs from VPVNP.RAMBuckets.cost_append ..,bcost]
    omega

/-- A second native run using the same supplied choices must have the same
return, memory and chronological execution. This rules out surplus private
branch traces in the report preparer. -/
theorem prepare_unique {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    {es fs t u mt mu} (first : Runs pub mac prepareReports s m es t mt)
    (second : Runs pub mac prepareReports s m fs u mu)
    (bits : es.flatMap Event.choices=fs.flatMap Event.choices) : es=fs ∧ t=u ∧ mt=mu :=
  unique_returns (c := prepareReports) (by decide) first second (tail := []) (tail' := []) (by simpa using bits)

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorPrepareReportsMemory
section
/-! # Readback of real owned-cell scalar tails and zero supplement counters

The six-word producer fixes the physical supplied base and canonical prefix of
each globally owned cell. Distinct output words and intervals preserve every
earlier report, supplement counter, and subsequent public header read.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM TeamRAM Packing.BottomReports

/-- An address outside all three public counters and the fresh bit region of this cell. -/
def Row.Outside (r : Row) (l : Layout) (a : ℕ) : Prop :=
  a ≠ l.tails+r.number ∧ a ≠ l.counters+2*r.number ∧ a ≠ l.counters+2*r.number+1 ∧
  (a < r.start ∨ r.start+r.bits.length ≤ a)

/-- The three bookkeeping cells are distinct from each other and from the guessed tail. -/
def Row.Separated (r : Row) (l : Layout) : Prop :=
  (l.tails+r.number ≠ l.counters+2*r.number ∧ l.tails+r.number ≠ l.counters+2*r.number+1) ∧
  ∀ a ∈ [l.tails+r.number,l.counters+2*r.number,l.counters+2*r.number+1],
    a < r.start ∨ r.start+r.bits.length ≤ a

/-- Every address outside the actual local writes keeps its incoming word. -/
theorem Row.image_outside (r : Row) (l : Layout) (m : ℕ → ℕ) {a : ℕ} (h : r.Outside l a) :
    r.image l m a=m a := by
  obtain ⟨ht,hc,hc',hb⟩ := h
  rw [Row.image,Writer.write_outside _ _ _ _ (by simpa using hb)]
  simp [Row.counters,Function.update,ht,hc,hc']

/-- The two zero counters, exact bit length, and every physical scalar bit
can be read back from the native row output. -/
theorem Row.readback (r : Row) (l : Layout) (m : ℕ → ℕ) (sep : r.Separated l) :
    let mt := r.image l m
    mt (l.tails+r.number)=r.bits.length ∧ mt (l.counters+2*r.number)=0 ∧
      mt (l.counters+2*r.number+1)=0 ∧ ∀ j : Fin r.bits.length, mt (r.start+j.val)=r.bits[j].toNat := by
  intro mt
  have atCounter (a : ℕ) (h : a ∈ [l.tails+r.number,l.counters+2*r.number,l.counters+2*r.number+1]) :
      mt a=r.counters l m a := Writer.write_outside _ _ _ _ (by simpa using sep.2 a h)
  refine ⟨?_,?_,?_,?_⟩
  · rw [atCounter _ (by simp)]
    simp [Row.counters,Function.update,sep.1.1,sep.1.2]
  · rw [atCounter _ (by simp)]
    simp [Row.counters,Function.update]
  · rw [atCounter _ (by simp)]
    simp [Row.counters]
  · intro j
    let k : Fin (r.bits.map Bool.toNat).length := ⟨j.val,by simp⟩
    have get := Writer.write_read (r.counters l m) r.start (r.bits.map Bool.toNat) k
    change Writer.write (r.counters l m) r.start (r.bits.map Bool.toNat) (r.start+j.val)=r.bits[j.val].toNat
    change Writer.write (r.counters l m) r.start (r.bits.map Bool.toNat) (r.start+j.val)=(r.bits.map Bool.toNat)[j.val] at get
    simpa only [List.getElem_map] using get

/-- Later disjoint writes preserve an earlier observed word through the full
chronological list. -/
theorem image_outside (l : Layout) (rows : List Row) (m : ℕ → ℕ) {a : ℕ} (h : ∀ r ∈ rows, r.Outside l a) :
    image l rows m a=m a := by
  induction rows generalizing m with
  | nil => rfl
  | cons r rs ih =>
    change image l rs (r.image l m) a=_
    rw [ih _ (fun s hs => h s (List.mem_cons_of_mem _ hs)),r.image_outside _ _ (h r List.mem_cons_self)]

/-- Final readback for any selected row in the real native traversal. -/
theorem final_readback (l : Layout) (early late : List Row) (r : Row) (m : ℕ → ℕ) (sep : r.Separated l)
    (apart : ∀ z ∈ late, ∀ a, ¬r.Outside l a → z.Outside l a) :
    let mt := image l (early++r::late) m
    mt (l.tails+r.number)=r.bits.length ∧ mt (l.counters+2*r.number)=0 ∧
      mt (l.counters+2*r.number+1)=0 ∧ ∀ j : Fin r.bits.length, mt (r.start+j.val)=r.bits[j].toNat := by
  let old := image l early m
  let mid := r.image l old
  intro mt
  have eq (a : ℕ) (h : ¬r.Outside l a) : mt a=mid a := by
    change List.foldl (fun mem row => row.image l mem) m (early++r::late) a=_
    rw [List.foldl_append]
    exact image_outside l late mid (fun z hz => apart z hz a h)
  have result := r.readback l old sep
  refine ⟨(eq _ (by simp [Row.Outside])).trans result.1,(eq _ (by simp [Row.Outside])).trans result.2.1,
    (eq _ (by simp [Row.Outside])).trans result.2.2.1,fun j => ?_⟩
  exact (eq _ (by have := j.isLt; unfold Row.Outside; omega)).trans (result.2.2.2 j)

/-- Native chronological input conditions follow from actual initial headers,
individual address bounds, and separation of earlier writes from later header words. -/
theorem inputs_from_stored (l : Layout) (w p : ℕ) (rows : List Row) (m : ℕ → ℕ)
    (headers : ∀ i : Fin rows.length, rows[i].Stored (p+6*i.val) m)
    (room : ∀ i : Fin rows.length, rows[i].Fits l w (p+6*i.val))
    (apart : ∀ i j : Fin rows.length, i < j → ∀ k : Fin 3, rows[i].Outside l (p+6*j.val+k.val)) :
    Inputs l w rows p m := by
  induction rows generalizing p m with
  | nil => trivial
  | cons r rs ih =>
    have h0 := headers 0
    have f0 := room 0
    refine ⟨by simpa using h0,by simpa using f0,ih (p+6) (r.image l m) ?_ ?_ ?_⟩
    · intro i
      have pos : p+6*i.succ.val=p+6+6*i.val := by simp; omega
      have h := headers i.succ
      change rs[i].Stored (p+6*i.succ.val) m at h
      rw [pos] at h
      have a (k : Fin 3) : r.image l m (p+6+6*i.val+k.val)=m (p+6+6*i.val+k.val) :=
        r.image_outside l m (by
          have hsep := apart 0 i.succ (Fin.succ_pos i) k
          change r.Outside l (p+6*i.succ.val+k.val) at hsep
          rwa [pos] at hsep)
      exact ⟨(a 0).trans h.1,(a 1).trans h.2.1,(a 2).trans h.2.2⟩
    · intro i
      simpa [Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using room i.succ
    · intro i j h k
      simpa [Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using apart i.succ j.succ (Fin.succ_lt_succ_iff.mpr h) k

/-- Field preparation reads the actual six-word controller's owned global cell
number, supplied base and canonical count. -/
theorem controller_header (l : CellControlRows.Layout) (mem : ℕ → ℕ) {w j : ℕ}
    (fit : l.Room w) (owned : j < l.before mem l.cells) (bs : List Bool) :
    let c := TypedTaskBuilder.globalCell l.toLayout mem j
    let row : Row := ⟨c,mem (l.banks+2*c+1),mem (l.offsets+2*l.cables+c),bs⟩
    row.Stored (l.six+6*j) (l.published mem) := by
  intro c r
  have get := (CellControlRows.published_rows l mem fit owned).1
  exact ⟨get ⟨0,by change 0 < 6; decide⟩,get ⟨1,by change 1 < 6; decide⟩,get ⟨2,by change 2 < 6; decide⟩⟩

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorPrepareReportsReady
section
/-! # Constructing the finite-cell evaluator input after the real supplemental splice

The physical seven-word task rows and four-word controls select the owned
packets. The splice rewrites their descriptor intervals. Its counter inputs
are zero on finite-only cells. The proof obtains source storage and ownership
from these physical rows and uses the same chronological supplied scalar bits
for the validator and scalar stages.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA RoutingISA.CompactMachine RoutingISA.TypedTaskBuilder
open RoutingISA.CellPacket RoutingISA.CellPacket.Supplement TeamRAM
open scoped Classical

variable {Site : Type} {F : Type*} [Fintype F]

/-- The concrete evaluator inputs obtained from the owned packet table and
the actual scalar report matrices. A global cell selects its packet by its
true local rank in the ownership scan. -/
noncomputable def inputs (l : TypedTaskBuilder.Layout) (raw : ℕ → ℕ) (owned : ℕ → Supplement.Batch.Owned Site)
    (supplied : ℕ → List Bool) (digits : ℕ → ℕ) (claims : ∀ i, FiniteScalarRounds.Index F → Fin (digits i) → Bool) :
    Cells.Inputs F where
  layout := l
  publicMem := raw
  rows i := ⟨(owned i).typed,globalCell l raw i,supplied i,FiniteScalarRounds.stream F (claims i)⟩
  cells i := TypedBatch.cellInput (owned (l.before raw i)).placed
  digits := digits
  claim := claims

/-- The sparse splice only touches its own merged-count and descriptor words.
These public frame, control, tail and call addresses must survive it. -/
def MetaOutside (l : TypedTaskBuilder.Layout) (count : ℕ) (owned : ℕ → Supplement.Batch.Owned Site) : Prop :=
  ∀ j < count,
    (∀ k < 112, (owned j).cell.Outside (l.frame+k)) ∧
    (∀ k < 8, (owned j).cell.Outside (l.control+k)) ∧
    (∀ k < l.cells, (owned j).cell.Outside (l.tails+k) ∧ (owned j).cell.Outside (l.call k))

/-- All conditions of the actual two-call finite cell program after the
supplemental initializer. The true task and source storage conditions follow
from its proved physical readback, and each globally owned call is matched to
its task through the ownership scan. -/
theorem prepared_after_splice {w n controls : ℕ} (pub : Arg → Word w) (m : Memory w)
    (l : TypedTaskBuilder.Layout) (raw : ℕ → ℕ) (owned : ℕ → Supplement.Batch.Owned Site)
    (supplied : ℕ → List Bool) (digits : ℕ → ℕ) (claims : ∀ i, FiniteScalarRounds.Index F → Fin (digits i) → Bool)
    (ptr : (pub 0).val=l.frame) (fields : l.Fields (readings m))
    (width : (m (l.frame+30)).val=w) (num : (m (l.frame+90)).val=l.before raw l.cells)
    (room : l.Room raw w) (arena : l.Arenas raw w (fun i => (owned i).typed))
    (control : l.SourceRange l.control 8) (tails : l.SourceRange l.tails l.cells)
    (initial : ∀ i < l.before raw l.cells, Supplement.Batch.Initial (owned i) l.tasks controls i m)
    (alloc : Supplement.Batch.Allocation l.frame l.tasks controls (l.before raw l.cells) w owned)
    (apart : MetaOutside l (l.before raw l.cells) owned)
    (owner : ∀ c < l.cells, (m (l.call c)).val=l.owner raw c)
    (call : ∀ i < l.before raw l.cells, (owned i).callRow=l.call (globalCell l raw i))
    (zero : ∀ i < l.before raw l.cells, (owned i).extra=[])
    (bank : ∀ i < l.before raw l.cells, (owned i).placed.external=supplied i++FiniteScalarRounds.stream F (claims i))
    (tail : ∀ i < l.before raw l.cells, (m (l.tails+globalCell l raw i)).val=(FiniteScalarRounds.stream F (claims i)).length)
    (scalar : ∀ i < l.before raw l.cells, 2*digits i*Fintype.card F < nativeClock n)
    (cap : ∀ i < l.before raw l.cells, ((owned i).typed.cell.burst w).length ≤ TeamScales.width n (1/2))
    (legal : ∀ i < l.before raw l.cells, (owned i).placed.directory.ProfileWidths ∧
      TypedBatch.cellClock w (TypedBatch.cellInput (owned i).placed) ≤ n^25) :
    Cells.Prepared (inputs l raw owned supplied digits claims) pub
      (Supplement.Batch.written m (fun i => (owned i).cell) (l.before raw l.cells)) n := by
  let count := l.before raw l.cells
  let cs := fun i => (owned i).cell
  let mt := Supplement.Batch.written m cs count
  have keep (a : ℕ) (h : ∀ j < count, (owned j).cell.Outside a) : (mt a).val=(m a).val :=
    congrArg Fin.val (Supplement.Batch.preserve m cs (i:=0) (Nat.zero_le _) a (fun j _ hj => h j hj))
  have outer (j : ℕ) (h : j < 112) := keep (l.frame+j) (fun i hi => (apart i hi).1 j h)
  have inner (j : ℕ) (h : j < 8) := keep (l.control+j) (fun i hi => (apart i hi).2.1 j h)
  have frame : l.Fields (readings mt) := by
    constructor
    · obtain ⟨a,b,c,d,e,f,g,h⟩ := fields.outer
      exact ⟨(outer 0 (by decide)).trans a,(outer 7 (by decide)).trans b,(outer 14 (by decide)).trans c,
        (outer 15 (by decide)).trans d,(outer 72 (by decide)).trans e,(outer 87 (by decide)).trans f,
        (outer 89 (by decide)).trans g,(outer 92 (by decide)).trans h⟩
    · obtain ⟨a,b,c,d,e,f,g,h⟩ := fields.header
      exact ⟨(inner 0 (by decide)).trans a,(inner 1 (by decide)).trans b,(inner 2 (by decide)).trans c,
        (inner 3 (by decide)).trans d,(inner 4 (by decide)).trans e,(inner 5 (by decide)).trans f,
        (inner 6 (by decide)).trans g,(inner 7 (by decide)).trans h⟩
  have dispatch : CellDispatch.Frame.ofMemory pub mt=⟨l.team,l.calls,l.cells⟩ := by
    unfold CellDispatch.Frame.ofMemory
    rw [ptr]
    congr 1
    · exact frame.outer.1
    · exact frame.outer.2.2.1
    · exact frame.outer.2.2.2.1
  have cellAddr (i : ℕ) : (CellDispatch.Frame.ofMemory pub mt).address i=l.call i := by
    rw [dispatch]
    simp [CellDispatch.Frame.address,TypedTaskBuilder.Layout.call,Nat.mul_comm,Nat.add_comm]
  have owns (i : ℕ) (hi : i < l.cells) (hm : (mt (l.call i)).val=l.team) : l.owner raw i=l.team :=
    (owner i hi).symm.trans ((keep (l.call i) (fun j hj => ((apart j hj).2.2 i hi).2)).symm.trans hm)
  change Cells.Prepared (inputs l raw owned supplied digits claims) pub mt n
  refine ⟨ptr,frame,(outer 30 (by decide)).trans width,(outer 90 (by decide)).trans num,
    room,arena,control,tails,fun _ _ => rfl,?_,?_,bank,?_,fun _ _ => rfl,scalar,?_,?_⟩
  · intro i hi
    exact Supplement.Batch.task_row m cs (owned i).typed (initial i hi).taskRow (fun k hk j hj => alloc.taskRows i hi k hk j hj)
  · intro i hi
    have init := initial i hi
    apply Supplement.Batch.typed_stored m cs hi (owned i).placed (owned i).geometry (owned i).callRow
      (owned i).extra rfl init.report init.prefixEnd init.stored init.mergeRoom init.original init.separateCount
    · exact alloc.originals i hi
    · exact alloc.patched i hi
  · intro i hi
    have bound := (global_spec l raw hi).1
    exact (keep _ (fun j hj => ((apart j hj).2.2 _ bound).1)).trans (tail i hi)
  · refine ⟨?_,cap⟩
    intro i hi hm
    rw [cellAddr] at hm ⊢
    rw [dispatch] at hi hm
    have own := owns i hi hm
    let rank := l.before raw i
    have rk : rank < count := l.before_strict raw hi own
    refine ⟨rank,rk,(call rank rk).trans (congrArg l.call (global_at l raw hi own)),?_⟩
    change (Supplement.task (owned rank).layout (owned rank).placed (owned rank).geometry (owned rank).extra).payload =
      CellSparse.Packet.input (owned rank).placed.directory (owned rank).placed.privateWires (owned rank).placed.external
    rw [Supplement.payload_eq,zero rank rk,List.append_nil]
    rfl
  · intro i hi hm
    rw [cellAddr] at hm
    rw [dispatch] at hi hm
    exact legal (l.before raw i) (l.before_strict raw hi (owns i hi hm))

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorPrepareReportsInverse
section
/-! # Recovering every actual finite report-preparation branch

Replay an arbitrary observed tape with trailing padding. The deterministic
clocked traversal consumes exactly the declared scalar positions and ends at
the same memory and bank. The physical bit-major matrix is uniquely readable
from those bits, including the empty case.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM TeamRAM

/-- Required number of fresh bits in all the owned rows. -/
def capacity (rows : List Row) := (rows.flatMap Row.bits).length

/-- Split a chronological choice stream at the actual row boundaries. -/
def rebit : List Row → List Bool → List Row
  | [],_ => []
  | r::rs,t => {r with bits := t.take r.bits.length} :: rebit rs (t.drop r.bits.length)

@[simp] theorem rebit_length (rows : List Row) (t : List Bool) : (rebit rows t).length=rows.length := by
  induction rows generalizing t <;> simp [rebit, *]

/-- Shapes and addresses of two row records coincide. -/
def Row.SameShape (a b : Row) :=
  a.number=b.number ∧ a.base=b.base ∧ a.canonical=b.canonical ∧ a.bits.length=b.bits.length

theorem capacity_cons (r : Row) (rs : List Row) : capacity (r::rs)=r.bits.length+capacity rs := by
  simp [capacity]

/-- All physical report cost is constant per row plus six ticks per supplied bit. -/
theorem ticks_eq (rows : List Row) :
    ticks rows=1+rows.length*(beginCell.slots+publish.slots+7)+6*capacity rows := by
  induction rows with
  | nil => simp [ticks,capacity]
  | cons r rs ih => rw [ticks,ih,capacity_cons,List.length_cons]; ring

theorem shape (rs : List Row) (t : List Bool) (room : capacity rs ≤ t.length)
    (i : Fin rs.length) : rs[i].SameShape ((rebit rs t)[i.val]'(by simp)) := by
  induction rs generalizing t with
  | nil => exact Fin.elim0 i
  | cons r rs ih =>
    rw [capacity_cons] at room
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [rebit,Row.SameShape,List.length_take_of_le (by omega : r.bits.length ≤ t.length)]
    · exact ih (t.drop r.bits.length) (by simp [List.length_drop]; omega) j

theorem bits_rebit (rs : List Row) (t : List Bool) :
    (rebit rs t).flatMap Row.bits = t.take (capacity rs) := by
  induction rs generalizing t with
  | nil => simp [rebit,capacity]
  | cons r rs ih => simp only [rebit,List.flatMap_cons,capacity_cons,ih,List.take_add]

theorem shape_ticks {rs : List Row} {t : List Bool} (room : capacity rs ≤ t.length) :
    ticks (rebit rs t)=ticks rs := by
  induction rs generalizing t with
  | nil => rfl
  | cons r rs ih =>
    rw [capacity_cons] at room
    simp only [rebit,ticks,List.length_take_of_le (by omega : r.bits.length ≤ t.length)]
    rw [ih (by simp [List.length_drop]; omega)]

private theorem rebit_exact (rs : List Row) (t : List Bool) (room : capacity rs ≤ t.length) :
    rebit rs ((rebit rs t).flatMap Row.bits) = rebit rs t := by
  induction rs generalizing t with
  | nil => rfl
  | cons r rs ih =>
    rw [capacity_cons] at room
    let first := t.take r.bits.length
    let rest := t.drop r.bits.length
    let bs := (rebit rs rest).flatMap Row.bits
    have len : first.length=r.bits.length := List.length_take_of_le (by omega)
    have tk : (first++bs).take r.bits.length=first := by simpa only [len] using (List.take_left (l₁:=first) (l₂:=bs))
    have dr : (first++bs).drop r.bits.length=bs := by simpa only [len] using (List.drop_left (l₁:=first) (l₂:=bs))
    change {r with bits := (first++bs).take r.bits.length}::rebit rs ((first++bs).drop r.bits.length) = _
    rw [tk,dr,ih (t:=rest) (by simp [rest,List.length_drop]; omega)]
    rfl

theorem rebit_inputs {w : ℕ} (l : Layout) (p : ℕ) (rows : List Row) (m : ℕ → ℕ) (t : List Bool)
    (long : capacity rows ≤ t.length) (headers : ∀ i : Fin rows.length, rows[i].Stored (p+6*i.val) m)
    (room : ∀ i : Fin rows.length, rows[i].Fits l w (p+6*i.val))
    (apart : ∀ i j : Fin rows.length, i<j → ∀ k : Fin 3, rows[i].Outside l (p+6*j.val+k.val)) :
    Inputs l w (rebit rows t) p m := by
  apply inputs_from_stored
  · intro i
    let j : Fin rows.length := Fin.cast (rebit_length rows t) i
    obtain ⟨hn,hb,hc,_⟩ := shape rows t long j
    have hr := headers j
    exact ⟨hr.1.trans hn,hr.2.1.trans hb,hr.2.2.trans hc⟩
  · intro i
    let j : Fin rows.length := Fin.cast (rebit_length rows t) i
    obtain ⟨hn,hb,hc,hl⟩ := shape rows t long j
    have hr := room j
    change (rebit rows t)[j.val].Fits l w (p+6*j.val)
    simpa only [Row.Fits,Row.start,← hn,← hb,← hc,← hl] using hr
  · intro i j lt k
    let a := Fin.cast (rebit_length rows t) i
    let b := Fin.cast (rebit_length rows t) j
    obtain ⟨hn,hb,hc,hl⟩ := shape rows t long a
    have old := apart a b lt k
    change (rebit rows t)[a.val].Outside l (p+6*b.val+k.val)
    simpa only [Row.Outside,Row.start,← hn,← hb,← hc,← hl] using old

/-- Exhaustive inverse for any real report-preparation run. Both the physical
memory image and native trace cost are forced by its exact observed choice
string. Only initial headers, numerical bounds and actual write separation
are needed. -/
theorem prepare_cover {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (rows : List Row) (ptr : (pub 0).val=l.frame) (seed : l.Seed rows.length (readings m))
    (frame : l.frame+92 < 2^w) (control : l.control+27 < 2^w) (space : l.headers+6*rows.length < 2^w)
    (headers : ∀ i : Fin rows.length, rows[i].Stored (l.headers+6*i.val) (readings m))
    (room : ∀ i : Fin rows.length, rows[i].Fits l w (l.headers+6*i.val))
    (apart : ∀ i j : Fin rows.length, i<j → ∀ k : Fin 3, rows[i].Outside l (l.headers+6*j.val+k.val))
    {es u mu} (run : Runs pub mac prepareReports s m es u mu) :
    let choices := es.flatMap Event.choices
    choices.length=capacity rows ∧ TraceOK es choices es.length ∧ traceCost es ≤ setup.slots+ticks rows ∧
      readings mu=image l (rebit rows choices) (readings m) := by
  intro choices
  let t := choices++List.replicate (capacity rows) false
  have long : capacity rows ≤ t.length := by simp [t]
  let fresh := rebit rows t
  have length : fresh.length=rows.length := rebit_length ..
  have input := rebit_inputs l l.headers rows (readings m) t long headers room apart
  obtain ⟨fs,v,mv,rr,tr,cost,mem⟩ := prepare_run pub mac s m l fresh ptr (length ▸ seed) frame control (length ▸ space) input
  have tape : choices++List.replicate (capacity rows) false=(fs.flatMap Event.choices)++t.drop (capacity rows) := by
    rw [tr.2.1,bits_rebit]
    exact (List.take_append_drop _ t).symm
  obtain ⟨rfl,rfl,rfl⟩ := unique_returns (c:=prepareReports) (by decide) run rr tape
  have chosen : choices=fresh.flatMap Row.bits := tr.2.1
  refine ⟨?_,?_,?_,?_⟩
  · rw [chosen,bits_rebit,List.length_take_of_le long]
  · exact ⟨rfl,rfl,tr.2.2⟩
  · exact cost.trans_eq (congrArg (setup.slots+·) (shape_ticks long))
  · rw [chosen,rebit_exact rows t long]
    exact mem



/-- Every physical bit stream of the prescribed length is the bit-major encoding
of exactly one field report matrix, even at zero width. -/
theorem decode_unique (F : Type*) [Fintype F] (digits : ℕ) (bs : List Bool) (hlen : bs.length=digits*Fintype.card F) :
    ∃! c : Fin (Fintype.card F) → Fin digits → Bool, FiniteScalarRounds.stream F c=bs := by
  let get := fun j : Fin (digits*Fintype.card F) => bs[j.val]'(by rw [hlen]; exact j.isLt)
  let c := fun (v : Fin (Fintype.card F)) (i : Fin digits) => get (finProdFinEquiv (i,v))
  have formula (r : Fin (Fintype.card F) → Fin digits → Bool) :
      FiniteScalarRounds.stream F r = List.ofFn fun j : Fin (digits*Fintype.card F) =>
        r (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).1 := OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.reportBits_eq r
  have read (r : Fin (Fintype.card F) → Fin digits → Bool) (h : FiniteScalarRounds.stream F r=bs) :
      ∀ i v, r v i=c v i := by
    rw [formula] at h
    intro i v
    let j := finProdFinEquiv (i,v)
    have hj := congrArg (fun l : List Bool => l[j.val]?) h
    rw [List.getElem?_ofFn,dite_eq_left j.isLt,List.getElem?_eq_getElem (by rw [hlen]; exact j.isLt)] at hj
    exact (congrArg (fun p : Fin digits × Fin (Fintype.card F) => r p.2 p.1) (finProdFinEquiv.symm_apply_apply (i,v))).symm.trans
      (Option.some.inj hj)
  refine ⟨c,?_,fun r h => funext fun v => funext fun i => read r h i v⟩
  change FiniteScalarRounds.stream F c=bs
  rw [formula]
  have eq : (fun j : Fin (digits*Fintype.card F) => c (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).1)=get := by
    funext j
    exact congrArg get (finProdFinEquiv.apply_symm_apply j)
  rw [eq]
  apply List.ext_getElem (by simp [hlen])
  intro i h₁ h₂
  rw [List.getElem_ofFn]

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorTaskReadback
section
/-! # Finite cube words across the three physical task writers

The report counters follow the immutable cube deck. Report guesses occupy
the cell input banks, and supplemental descriptor patches occupy the earlier
sorted geometry. The typed task table follows the deck and publishes its
count at primary word 90. These addresses give exact readback of the earlier
cube operands after all three writes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.TaskReadback

open VPVNP.BurstRAM RoutingISA
open CellPacket.Supplement

variable {w n b h K s : ℕ} {F : Type*} [Fintype F]
variable (pub : Arg → Word w) (Y : CubePacket.Inputs n b h K s F)

/-- The three possible address regions of a lookup input in the actual allocation. -/
def located (frame packet cell deck stop addr : ℕ) : Prop :=
  (∃ j ∈ CubePacket.frameWords, addr=frame+j) ∨
  (packet ≤ addr ∧ addr < cell) ∨ (deck ≤ addr ∧ addr < stop)

/-- The task writers occupy the sorted geometry, received cell suffixes, and
post-deck work space at their actual source and output addresses. -/
structure Placement (pub : Arg → Word w) (Y : CubePacket.Inputs n b h K s F)
    (reports : Reports.Layout) (rows : List Reports.Row) (tasks : TypedTaskBuilder.Layout)
    (supp : ℕ → Batch.Cell) (count packet cell deck stop : ℕ) : Prop where
  frame : tasks.frame=(pub 0).val
  ordered : (pub 0).val+112 ≤ packet ∧ packet ≤ cell ∧ cell ≤ deck ∧ deck ≤ stop
  operands : ∀ a, CubePacket.ReadAt Y pub a → located (pub 0).val packet cell deck stop a
  reportCounts : stop ≤ reports.tails ∧ stop ≤ reports.counters
  reportBits : ∀ row∈rows, cell ≤ row.start ∧ row.start+row.bits.length ≤ deck
  outputs : stop ≤ tasks.calls ∧ stop ≤ tasks.tasks
  patch : ∀ i < count, (pub 0).val+112 ≤ (supp i).layout.tail ∧ (supp i).layout.tail+12 ≤ packet ∧ stop ≤ (supp i).layout.merged

variable {reports : Reports.Layout} {rows : List Reports.Row} {tasks : TypedTaskBuilder.Layout}
variable {supp : ℕ → Batch.Cell} {count packet cell deck stop : ℕ}
variable (placed : Placement pub Y reports rows tasks supp count packet cell deck stop)

omit [Fintype F] in
include placed in
/-- Every actual input word avoids the three report counters, the guessed tail,
the task writer, and all supplemental patches. -/
theorem outside (a : ℕ) (read : CubePacket.ReadAt Y pub a) :
    (∀ row∈rows, row.Outside reports a) ∧ ¬tasks.outputAt a ∧ (∀ i < count, (supp i).Outside a) := by
  obtain ⟨frameBefore,packetBefore,cellBefore,deckBefore⟩ := placed.ordered
  obtain ⟨tails,counters⟩ := placed.reportCounts
  obtain ⟨calls,taskStart⟩ := placed.outputs
  have address := placed.operands a read
  have facts : a < stop ∧ a≠tasks.frame+90 ∧ (a < cell ∨ deck ≤ a) ∧
      (a < (pub 0).val+112 ∨ packet ≤ a) := by
    rw [placed.frame]
    rcases address with ⟨j,hj,rfl⟩|⟨lo,hi⟩|⟨lo,hi⟩
    · simp only [CubePacket.frameWords,List.mem_cons,List.not_mem_nil,or_false] at hj
      omega
    · omega
    · omega
  refine ⟨?_,?_,?_⟩
  · intro row inRows
    obtain ⟨lo,hi⟩ := placed.reportBits row inRows
    unfold Reports.Row.Outside
    omega
  · rintro (⟨lo,_⟩|⟨i,hi,ha⟩|ha)
    · omega
    · dsimp only [TypedTaskBuilder.Layout.call] at ha
      omega
    · exact facts.2.1 ha
  · intro i hi
    obtain ⟨lo,upper,merged⟩ := placed.patch i hi
    unfold Batch.Cell.Outside Outside
    omega

include placed in
/-- The three actual output memories preserve every dynamic lookup precondition,
including selector-indexed recipes, after the native task preparations. -/
theorem prepared {m first second : Memory w} (original : CubePacket.Prepared Y pub m)
    (bits : readings first=Reports.image reports rows (readings m))
    (built : readings second=tasks.published (readings first)) :
    CubePacket.Prepared Y pub (Batch.written second supp count) := by
  apply CubePacket.Prepared.transfer Y original
  intro a read
  obtain ⟨re,ta,su⟩ := outside pub Y placed a read
  rw [Batch.preserve second supp (i:=0) (Nat.zero_le _) a (fun i _ hi => su i hi)]
  apply Fin.ext
  change readings second a=readings m a
  rw [built,TypedTaskBuilder.Layout.published,Function.update_of_ne (fun eq => ta (Or.inr (Or.inr eq))),
    tasks.image_outside _ _ le_rfl _ ta,bits,Reports.image_outside _ _ _ re]

end FiniteEvaluator.TaskReadback

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorReportStart
section
/-! # Public input of the finite field report program

The input records the six-word owned-cell headers, the locations and sizes of
the output arrays, and the separation needed to read all headers in order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA

/-- The initial words and address bounds read by the scalar report preparer. -/
structure Start {w : ℕ} (pub : Arg → Word w) (m : Memory w) (l : Layout) (rows : List Row) : Prop where
  ptr : (pub 0).val = l.frame
  seed : l.Seed rows.length (readings m)
  frame : l.frame+92 < 2^w
  control : l.control+27 < 2^w
  endHeaders : l.headers+6*rows.length < 2^w
  headers : ∀ i : Fin rows.length, rows[i].Stored (l.headers+6*i.val) (readings m)
  rooms : ∀ i : Fin rows.length, rows[i].Fits l w (l.headers+6*i.val)
  apart : ∀ i j : Fin rows.length, i < j → ∀ k : Fin 3, rows[i].Outside l (l.headers+6*j.val+k.val)

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenBottomRows
section
/-! # Immutable public row frames at the leaves of the pack history

At a bottom site the repeat record and its grouped incidence ties depend only
on the public grid, its numbering and the copy count. Two shared constant
gates emit their exact tagged words. Extra reserved row slots are disabled
and contribute no scalar payload. The stored order agrees with the original
site program at every genuine owner.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Bottom

open CellSparse ParseBatchCounts ParseBatchSort VPVNP.VerifierNetwork

open scoped Classical

variable {V : Type} [Fintype V] (rows : V → List Record) (holes width : ℕ)

/-- Genuine record slots, indexed in their site's original order, plus unused reservations. -/
abbrev Row := (Σ v, Fin (rows v).length) ⊕ Fin holes

/-- The exact scalar tags and values of a live row; no fields are stored for a hole. -/
def fields : Row rows holes → List (Kind × ℕ)
  | .inl ⟨v,i⟩ => marked (rows v)[i.val]
  | .inr _ => []

/-- A scalar bit of an actual frozen row. -/
abbrev Payload := Σ r : Row rows holes, Fin (fields rows holes r).length × Fin width

noncomputable def siteList := List.ofFn ((Fintype.equivFin V).symm)

def siteRows (v : V) : List (Row rows holes) :=
  (List.finRange (rows v).length).map (fun i => .inl ⟨v,i⟩)

/-- Static relocation roles and bit locations of the original public record block. -/
noncomputable def schema : Schema (Row rows holes) (Payload rows holes width) where
  rows := (siteList (V := V)).flatMap (siteRows rows holes) ++ (List.finRange holes).map Sum.inr
  tags r := (fields rows holes r).map Prod.fst
  width _ := width
  pin r i j := ⟨r,⟨i.val,by simpa only [List.length_map] using i.isLt⟩,j⟩

variable {d : ℕ} (id : V ↪ Fin (2^d))

/-- Output assignment for the public schema. Unused row keys are encoded as zero. -/
noncomputable def assignment : Pins (Row rows holes) (Payload rows holes width) d → Bool
  | .inl (.inl _,.inl _) => true
  | .inl (.inr _,.inl _) => false
  | .inl (.inl ⟨v,_⟩,.inr j) => (numberWords d).symm (id v) j
  | .inl (.inr _,.inr _) => false
  | .inr ⟨r,i,j⟩ => (numberWords width).symm (Fin.ofNat (2^width) (fields rows holes r)[i.val].2) j

/-- The real two-gate nonuniform leaf frame with public output wiring. -/
noncomputable def frame {σ : Type*} [Fintype σ] :
    Frame σ (Pins (Row rows holes) (Payload rows holes width) d) :=
  ((Frame.initial (_root_.id : σ → σ)).step (fun b : Bool => .const b)).select (assignment rows holes width id)

/-- Gate count stays two; all published addresses are charged separately as pins. -/
theorem frame_size {σ : Type*} [Fintype σ] : (frame (σ := σ) rows holes width id).size ≤ 2 := by
  have h := Frame.step_size_le (Frame.initial (_root_.id : σ → σ)) (fun b : Bool => .const b) 1
    (fun _ => le_rfl)
  simpa only [frame,Frame.select_size,Frame.initial_size,Fintype.card_bool,Nat.zero_add,Nat.mul_one] using h

/-- Every physical pin has exactly its frozen value on every input to this leaf frame. -/
theorem frame_eval {σ : Type*} [Fintype σ] (x : σ → Bool) :
    (frame rows holes width id).eval x = assignment rows holes width id := by
  funext z
  simp only [frame,Frame.select_eval,Frame.step_eval]
  rfl

/-- Fit of the actual published words in the producer's chosen width. -/
def Fits := ∀ v (r : Record), r ∈ rows v → ∀ z ∈ marked r, z.2 < 2^width

private theorem read_fields (fit : Fits rows width) (r : Row rows holes) :
    (schema rows holes width).read (assignment rows holes width id) r = fields rows holes r := by
  have room (z) (hz : z ∈ fields rows holes r) : z.2 < 2^width := by
    rcases r with ⟨v,i⟩ | h
    · exact fit v _ (List.getElem_mem _) z hz
    · simp [fields] at hz
  apply List.ext_getElem
  · simp [Schema.read,schema]
  · intro j hj hk
    simp only [Schema.read,schema,List.getElem_ofFn,assignment]
    change (((fields rows holes r).map Prod.fst)[j]'(by simpa using hk),value ((numberWords width).symm
      (Fin.ofNat (2^width) (fields rows holes r)[j].2))) = _
    rw [List.getElem_map,value_encode,Fin.val_ofNat,Nat.mod_eq_of_lt (room _ (List.getElem_mem hk))]

omit [Fintype V] in
private theorem live_owner (v : V) (i : Fin (rows v).length) :
    owner (assignment rows holes width id) (.inl ⟨v,i⟩) = (id v).val :=
  value_encode (id v)

private theorem at_siteRows (fit : Fits rows width) (u v : V) :
    (siteRows rows holes u).filterMap (fun r => if assignment rows holes width id (.inl (r,.inl ())) ∧
      owner (assignment rows holes width id) r = (id v).val then some ((schema rows holes width).read
      (assignment rows holes width id) r) else none) =
    if u=v then (rows v).map marked else [] := by
  by_cases he : u=v
  · subst u
    simp only [siteRows,List.filterMap_map,Function.comp_def,assignment,live_owner,read_fields rows holes width id fit,
      fields,and_self,ite_true]
    rw [List.filterMap_eq_map_iff_forall_eq_some.mpr (fun _ _ => rfl)]
    simp only [← List.ofFn_eq_map,List.ofFn_getElem_eq_map]
  · have hn : (id u).val ≠ (id v).val := fun e => he (id.injective (Fin.ext e))
    simp [siteRows,List.filterMap_map,assignment,live_owner,hn,he]

/-- Reading the live rows by owner recovers the original public site-local list,
including exact numeric words, tag positions, empty sites and unused reservations. -/
theorem atSite (fit : Fits rows width) (v : V) :
    (schema rows holes width).atSite (assignment rows holes width id) (id v).val = (rows v).map marked := by
  let pick := fun r => if assignment rows holes width id (.inl (r,.inl ())) ∧
      owner (assignment rows holes width id) r = (id v).val then some ((schema rows holes width).read
      (assignment rows holes width id) r) else none
  have skip : ((List.finRange holes).map Sum.inr).filterMap pick = [] := by
    simp [pick,List.filterMap_map,assignment]
  have hflat (vs : List V) :
      (vs.flatMap (siteRows rows holes)).filterMap pick =
        vs.flatMap (fun u => if u=v then (rows v).map marked else []) := by
    induction vs with
    | nil => rfl
    | cons u vs ih => simp only [List.flatMap_cons,List.filterMap_append,at_siteRows rows holes width id fit u v,ih,pick]
  change (((siteList (V := V)).flatMap (siteRows rows holes) ++ (List.finRange holes).map Sum.inr).filterMap pick) = _
  rw [List.filterMap_append,skip,List.append_nil,hflat]
  have nd : (siteList (V := V)).Nodup := List.nodup_ofFn.mpr (Fintype.equivFin V).symm.injective
  have mem : v ∈ siteList (V := V) := List.mem_ofFn.mpr ⟨(Fintype.equivFin V) v,Equiv.symm_apply_apply ..⟩
  exact (flat_single _ v (fun _ => (rows v).map marked) nd).trans (ite_eq_left mem)

/-- The actual frame satisfies the frozen-tape interface at birth, before any
adaptive parallel placement or shortening step. -/
theorem image {σ : Type*} [Fintype σ] (fit : Fits rows width) (x : σ → Bool)
    (states : V → Site) (same : ∀ v, (states v).rows = rows v) :
    (schema rows holes width).Image ((frame rows holes width id).eval x) (id.trans Fin.valEmbedding) states := by
  rw [frame_eval]
  constructor
  · intro r _ active
    rcases r with ⟨v,i⟩ | h
    · exact ⟨v,live_owner rows holes width id v i⟩
    · cases active
  · intro v
    rw [same]
    exact atSite rows holes width id fit v

/-- Number of frozen slots in the padded static representation. -/
theorem card_rows : Fintype.card (Row rows holes) = (∑ v, (rows v).length)+holes := by
  simp [Row]

/-- Each real scalar has the chosen bit width. Disabled reservations have no payload. -/
theorem card_payload :
    Fintype.card (Payload rows holes width) = (∑ r : Row rows holes, (fields rows holes r).length)*width := by
  simp only [Payload,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,Finset.sum_mul]

end Packing.Inherited.FrozenTape.Bottom

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenTapeRekey
section
/-! # Translation of the frozen rows to a successor site directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {R B V T : Type*} {d d' n : ℕ} (S : Schema R B)

/-- An immutable block contributes an ordered sequence of marked records at each real site.
Its row order and relocation fields remain visible before the block is appended. -/
structure Schema.Block (x : Pins R B d → Bool) (key : V → ℕ) (records : V → List (List (Kind × ℕ))) : Prop where
  /-- Every enabled physical row is owned by a real site. -/
  owners : ∀ r ∈ S.rows, x (.inl (r,.inl ())) = true → ∃ v, owner x r = key v
  /-- A stable scan gives every individual record, in the order of its marked fields. -/
  atSite : ∀ v, S.atSite x (key v) = records v

variable {x : Pins R B d → Bool} {key : V → ℕ} {records : V → List (List (Kind × ℕ))}

/-- Keys outside the true site's image have no record, including keys in unused rectangle slots. -/
theorem Schema.Block.fresh (h : S.Block x key records) (a : ℕ) (outside : ∀ v, key v ≠ a) :
    S.atSite x a = [] := by
  rw [Schema.atSite,List.filterMap_eq_nil_iff]
  intro r hr
  by_cases enabled : x (.inl (r,.inl ())) = true
  · obtain ⟨v,hv⟩ := h.owners r hr enabled
    simp [enabled,hv,outside]
  · simp [enabled]

variable [Fintype R] [Fintype B] (old : Fin n ↪ Fin (2^d)) (new : Fin n ↪ Fin (2^d'))

noncomputable def keys : Frame (Pins R B d) (R × Fin d') :=
  PackedLookup.lookup (layout (Fin n) R) old (fun v => fixed (new v)) (fun r j => .input (.inl (r,.inr j)))

def rekeyPin : Pins R B d' → Pins R B d ⊕ (R × Fin d')
  | .inl (r,.inl ()) => .inl (.inl (r,.inl ()))
  | .inl (r,.inr j) => .inr (r,j)
  | .inr b => .inl (.inr b)

/-- Translate all physical owner words in one batch. Presence bits and the immutable payload
are forwarded directly, including fields whose stored width differs from the new key width. -/
noncomputable def rekey : Frame (Pins R B d) (Pins R B d') :=
  (keys (R := R) (B := B) old new).withInput.select rekeyPin

/-- Size of the stable site-key translation for a single inherited rectangle. -/
theorem rekey_size : (rekey (R := R) (B := B) old new).size ≤ lookupCost n (Fintype.card R) d d' := by
  have h := queries_size (layout (Fin n) R) (fun u => fixed (σ := Pins R B d) (old u))
    (fun u => fixed (new u)) (fun r j => .input (.inl (r,.inr j)))
    1 le_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  simpa only [rekey,Frame.select_size,Frame.withInput_size,keys,PackedLookup.lookup,lookupCost,Fintype.card_fin,
    Nat.mul_one] using h

private theorem owner_rekey (z : Pins R B d → Bool) (r : R) (v : Fin n) (hv : owner z r = (old v).val) :
    owner ((rekey old new).eval z) r = (new v).val := by
  simp only [owner,rekey,Frame.select_eval,rekeyPin,Frame.withInput_eval_inr,keys]
  let request := fun (a : R) (j : Fin d) =>
    (BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.input
      (Sum.inl (a,Sum.inr j)) : VPVNP.VerifierNetwork.Expr (Pins R B d))
  have h := PackedLookup.lookup_value (layout (Fin n) R) old (fun u => fixed (new u)) request z r v hv
  exact h.trans (fixed_value z _)

/-- Translating the owner keys preserves every per-site list and all its record boundaries.
Only true owners are required to have valid old keys. -/
theorem Schema.Block.rekey {sites : V ↪ Fin n} (h : S.Block x (fun v => (old (sites v)).val) records) :
    S.Block ((FrozenTape.rekey old new).eval x) (fun v => (new (sites v)).val) records := by
  constructor
  · intro r hr active
    obtain ⟨v,hv⟩ := h.owners r hr (by simpa [FrozenTape.rekey,rekeyPin] using active)
    exact ⟨v,owner_rekey old new _ r _ hv⟩
  · intro v
    rw [← h.atSite v,Schema.atSite,Schema.atSite]
    apply List.filterMap_congr
    intro r hr
    have active : (FrozenTape.rekey old new).eval x (.inl (r,.inl ())) = x (.inl (r,.inl ())) := by
      simp [FrozenTape.rekey,rekeyPin]
    have read : S.read ((FrozenTape.rekey old new).eval x) r = S.read x r := by
      simp [Schema.read,FrozenTape.rekey,rekeyPin]
    by_cases en : x (.inl (r,.inl ())) = true
    · obtain ⟨u,hu⟩ := h.owners r hr en
      simp only [active,en,true_and,owner_rekey old new _ r _ hu,hu,Fin.val_inj,new.injective.eq_iff,
        old.injective.eq_iff,read]
    · simp [active,en]

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenTapeSections
section
/-! # Composing complete public record sections of the saved node -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open CellSparse ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {R B R' B' σ V : Type*} {d : ℕ} (S : Schema R B) (T : Schema R' B')

/-- A publicly addressed portion of a physical site's row list. Empty sections
are allowed; enabled records always name actual sites. -/
abbrev Schema.Section (x : Pins R B d → Bool) (id : V ↪ ℕ) (rows : V → List Record) : Prop :=
  S.Block x id fun v => (rows v).map marked

/-- A complete initial or retained public site tape is already a physical section. -/
theorem Schema.Image.toSection {x : Pins R B d → Bool} {id : V ↪ ℕ} {sites : V → Site}
    (h : S.Image x id sites) : S.Section x id (fun v => (sites v).rows) := ⟨h.owners,h.records⟩

/-- When the section's row list is the actual installed private program's directory,
the same public pins certify the complete tape at this node. -/
theorem Schema.Section.image {x : Pins R B d → Bool} {id : V ↪ ℕ} {rows : V → List Record}
    (h : S.Section x id rows) (sites : V → Site) (records : ∀ v, rows v = (sites v).rows) :
    S.Image x id sites := ⟨h.owners,fun v => (h.atSite v).trans (congrArg (List.map marked) (records v))⟩

/-- Chronological appends preserve both exact row lists and absence of active phantom owners. -/
theorem Schema.Section.append {x : Pins R B d → Bool} {y : Pins R' B' d → Bool} {id : V ↪ ℕ}
    {rows cols : V → List Record} (hx : S.Section x id rows) (hy : T.Section y id cols) :
    (S.append T).Section (Sum.elim x y ∘ appendPin) id (fun v => rows v ++ cols v) := by
  constructor
  · rintro (r|r) hr ha
    · have present : r ∈ S.rows := by simpa [Schema.append] using hr
      exact hx.owners r present ha
    · have present : r ∈ T.rows := by simpa [Schema.append] using hr
      exact hy.owners r present ha
  · intro v
    rw [S.append_at,hx.atSite,hy.atSite,List.map_append]

variable [Fintype R] [Fintype B] [Fintype R'] [Fintype B'] [Fintype σ]

/-- The actual Boolean append instruction realizes the concatenation of its two
verified source sections on exactly the same input assignment. -/
theorem appendFrame_section (f : Frame σ (Pins R B d)) (g : Frame σ (Pins R' B' d)) (x : σ → Bool)
    (id : V ↪ ℕ) (rows cols : V → List Record) (hf : S.Section (f.eval x) id rows) (hg : T.Section (g.eval x) id cols) :
    (S.append T).Section ((appendFrame f g).eval x) id (fun v => rows v ++ cols v) := by
  have eval : (appendFrame f g).eval x = Sum.elim (f.eval x) (g.eval x) ∘ appendPin := by
    funext z
    rcases z with ⟨(r|r),j⟩ | (b|b) <;> simp [appendFrame,appendPin]
  rw [eval]
  exact hf.append _ _ hg

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnRecordEmitter
section
/-! # Immutable numeric records of the exterior sewing stage

Each positive maximal interval enables exactly one six-word clamp or nine-word
equality. Both possibilities read the same scalar bank. Old input positions
are relative to the work prefix and successor inputs follow the whole old site.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Sewn

open SewnField ParseBatchSort VPVNP.VerifierNetwork CellSparse

open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

/-- An interval ordinal and a choice of the clamp or equality record. -/
abbrev Row (n : ℕ) := Fin n × Bool
/-- A bit in one of the nine record words reserved at an interval ordinal. -/
abbrev Payload (n w : ℕ) := Fin n × Fin 9 × Fin w
/-- The fragment pins and the work and total-size words supplied for each interval. -/
abbrev Input (n w : ℕ) := Fragment.Pin n w ⊕ (Fin n × Bool × Fin w)

def count (sourced : Bool) := if sourced then 9 else 6

theorem count_le (b : Bool) : count b ≤ 9 := by cases b <;> decide

def tags (b : Bool) := List.ofFn fun k : Fin (count b) => Layer.kind (k.castLE (count_le b))

/-- The two fixed row shapes at each interval ordinal share their physical nine-word bank. -/
def schema (n w : ℕ) : Schema (Row n) (Payload n w) where
  rows := (List.finRange n).flatMap fun i => [(i,false),(i,true)]
  tags r := tags r.2
  width _ := w
  pin r i j := (r.1,⟨i.val,by have h : i.val < (tags r.2).length := i.isLt; simp only [tags,List.length_ofFn] at h; exact h.trans_le (count_le _)⟩,j)

variable {n w : ℕ}

def lit (a : ℕ) (j : Fin w) : Expr (Input n w) := .const (a.testBit (w-1-j.val))

def raw (i : Fin n) (k : Fin 4) (j : Fin w) : Expr (Input n w) := .input (.inl (i,.inr (k,j)))

def plus (i : Fin n) (b : Bool) (k : Fin 4) :=
  addWord (fun j : Fin w => (.input (.inr (i,b,j)) : Expr (Input n w))) (raw i k)

def scalar (i : Fin n) (k : Fin 9) (j : Fin w) : Expr (Input n w) :=
  ![.and (.input (.inl (i,.inl true))) (lit 1 j),lit 1 j,raw i 2 j,plus i false 1 j,
    lit 0 j,lit 1 j,plus i true 3 j,lit 0 j,lit 1 j] k

def expr : Pins (Row n) (Payload n w) w → Expr (Input n w)
  | .inl ((i,b),.inl ()) => .and (.input (.inl (i,.inl false))) (if b then .input (.inl (i,.inl true))
      else .not (.input (.inl (i,.inl true))))
  | .inl ((i,_),.inr j) => raw i 0 j
  | .inr (i,k,j) => scalar i k j

/-- The actual Boolean field emitter on the interval frame and the two looked-up prefix words. -/
noncomputable def frame (n w : ℕ) := (Frame.initial (id : Input n w → _)).step (expr (n:=n) (w:=w))

private theorem eval_expr (x : Input n w → Bool) (r) : (frame n w).eval x r = (expr r).eval x := by
  have hid : (Frame.initial (id : Input n w → _)).eval x = x := funext (Frame.initial_eval id x)
  simp only [frame,Frame.step_eval,hid]

private theorem plus_size (i : Fin n) (b : Bool) (k : Fin 4) (j : Fin w) :
    (plus i b k j).size ≤ 16*w+22 := sumWord_size_le false _ _ 1 (fun _ => le_rfl) (fun _ => le_rfl) _

/-- Every output has a direct bounded formula. Neither widths nor site capacities index gates. -/
theorem frame_size : (frame n w).size ≤ (2*n*(1+w)+9*n*w)*(16*w+22) := by
  have hb (r) : (expr (n:=n) (w:=w) r).size ≤ 16*w+22 := by
    rcases r with ⟨⟨i,b⟩,u | j⟩ | ⟨i,k,j⟩
    · cases u; cases b <;> simp [expr,StatementCircuit.Expr.size]
    · change 1 ≤ _; omega
    · fin_cases k <;> first | exact plus_size .. | (change 1 ≤ _; omega) | (change 3 ≤ _; omega)
  have h := Frame.step_size_le (Frame.initial (id : Input n w → _)) expr _ hb
  simpa only [frame,Frame.initial_size,zero_add,Pins,Row,Payload,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool,Fintype.card_unit,Nat.mul_comm 2 n,Nat.mul_comm 9 n,Nat.mul_assoc] using h

/-- The active slot has exactly the observed opcode. -/
theorem flag (x : Input n w → Bool) (i : Fin n) (b : Bool) :
    (frame n w).eval x (.inl ((i,b),.inl ())) = true ↔
      Fragment.active (x ∘ Sum.inl) i = true ∧ x (.inl (i,.inl true)) = b := by
  cases b <;> simp [eval_expr,expr,Fragment.active,StatementCircuit.Expr.eval]

/-- Both fixed opcode candidates carry the same actual physical site number. -/
theorem owner_eq (x : Input n w → Bool) (i : Fin n) (b : Bool) :
    owner ((frame n w).eval x) (i,b) = (Fragment.parse (x ∘ Sum.inl) i).site := by
  simp [owner,eval_expr,expr,raw,Fragment.parse,Fragment.parseRow,Fragment.word,StatementCircuit.Expr.eval]

private theorem raw_value (x : Input n w → Bool) (i : Fin n) (k : Fin 4) :
    wordValue x (raw i k) = Fragment.word (fun j => x (.inl (i,j))) k := rfl

private theorem lit_value (x : Input n w → Bool) (a : ℕ) (h : a < 2^w) : wordValue x (lit a) = a :=
  (ParseRecords.bigValue_testBit w a).trans (Nat.mod_eq_of_lt h)

private def baseWord (x : Input n w → Bool) (i : Fin n) (b : Bool) := value fun j => x (.inr (i,b,j))

private theorem plus_value (x : Input n w → Bool) (i : Fin n) (b : Bool) (k : Fin 4)
    (fit : baseWord x i b + Fragment.word (fun j => x (.inl (i,j))) k < 2^w) :
    wordValue x (plus i b k) = baseWord x i b + Fragment.word (fun j => x (.inl (i,j))) k :=
  addWord_value _ _ _ fit

private theorem scalar_values (x : Input n w → Bool) (i : Fin n) (s : Site)
    (hw : baseWord x i false = s.work) (he : baseWord x i true = s.size)
    (one : 1 < 2^w) (oldFit : s.work + Fragment.word (fun j => x (.inl (i,j))) 1 < 2^w)
    (newFit : x (.inl (i,.inl true)) = true → s.size + Fragment.word (fun j => x (.inl (i,j))) 3 < 2^w)
    (c : Fin 9) (valid : c.val < count (x (.inl (i,.inl true)))) :
    let z := Fragment.word fun j => x (.inl (i,j))
    value (fun j => (frame n w).eval x (.inr (i,c,j))) =
      ![Bool.toNat (x (.inl (i,.inl true))),1,z 2,s.work+z 1,0,1,s.size+z 3,0,1] c := by
  intro z
  simp only [eval_expr,expr]
  have old := plus_value x i false 1 (by rwa [hw])
  rw [hw] at old
  have h0 := lit_value x 0 (Nat.two_pow_pos _)
  have h1 := lit_value x 1 one
  have op : wordValue x (fun j => scalar i 0 j) = (x (.inl (i,.inl true))).toNat := by
    cases h : x (.inl (i,.inl true)) with
    | false => simpa only [wordValue,scalar,Matrix.cons_val_zero,StatementCircuit.Expr.eval,h,
        Bool.false_and,Bool.toNat_false] using (Packing.CellAddressCircuit.zero_value w)
    | true => simpa only [wordValue,scalar,Matrix.cons_val_zero,StatementCircuit.Expr.eval,h,
        Bool.true_and,Bool.toNat_true] using h1
  cases hs : x (.inl (i,.inl true)) with
  | false =>
    have hk : c.val < 6 := by simpa [hs,count] using valid
    fin_cases c <;> first | exact op.trans (congrArg Bool.toNat hs) | exact h0 | exact h1 | exact old | rfl | (exfalso; exact (by decide : ¬ (6:ℕ) < 6) hk)
  | true =>
    have new := plus_value x i true 3 (by rw [he]; exact newFit hs)
    rw [he] at new
    fin_cases c <;> first | exact op.trans (congrArg Bool.toNat hs) | exact h0 | exact h1 | exact old | exact new | rfl

theorem canonical (b : Bool) (s : Site) (start wid new : ℕ) :
    List.ofFn (fun k : Fin (count b) =>
      (Layer.kind (k.castLE (count_le b)),![b.toNat,1,wid,s.work+start,0,1,s.size+new,0,1] (k.castLE (count_le b)))) =
      marked (Interval.record s ⟨start,wid,if b then some new else none⟩) := by cases b <;> rfl

/-- The immutable six or nine words and both address relocation positions describe the
actual selected interval of the retained site's input. Only a live source needs a fitting target. -/
theorem read (x : Input n w → Bool) (i : Fin n) (s : Site) (one : 1 < 2^w)
    (hw : value (fun j => x (.inr (i,false,j))) = s.work)
    (he : value (fun j => x (.inr (i,true,j))) = s.size)
    (oldFit : s.work + (Fragment.parse (x ∘ Sum.inl) i).run.oldStart < 2^w)
    (newFit : ∀ j ∈ (Fragment.parse (x ∘ Sum.inl) i).run.source, s.size+j < 2^w) :
    (schema n w).read ((frame n w).eval x) (i,x (.inl (i,.inl true))) =
      marked ((Fragment.parse (x ∘ Sum.inl) i).run.record s) := by
  let b := x (.inl (i,.inl true))
  let z := Fragment.word (fun j => x (.inl (i,j)))
  have target : b = true → s.size + z 3 < 2^w := by
    intro h
    apply newFit
    change z 3 ∈ (if b then some (z 3) else none)
    simp [h]
  change _ = marked (Interval.record s ⟨z 1,z 2,if b then some (z 3) else none⟩)
  rw [← canonical b s,Schema.read]
  apply List.ext_getElem
  · simp [schema,tags,b]
  · intro j hj hj'
    simp only [schema,List.getElem_ofFn,tags] at *
    have hlt : j < count b := by simpa using hj'
    let c : Fin 9 := ⟨j,hlt.trans_le (count_le b)⟩
    apply Prod.ext
    · change (List.ofFn _)[j]' _ = _
      rw [List.getElem_ofFn]
    · exact scalar_values x i s hw he one oldFit target c hlt

end Packing.Inherited.FrozenTape.Sewn

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnRecordSection
section
/-! # The exterior sewing records at each physical site

A site-keyed scan of the immutable output visits exactly the enabled opcode of
each interval. Appending this section to the predecessor tape produces the
full directory of the retained, sewn private site.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Sewn

open SewnField ParseBatchSort VPVNP.VerifierNetwork CellSparse
open scoped Classical

variable {n w : ℕ} {V : Type*}

/-- Stable interval list at one sparse physical site number. -/
def runsAt (xs : List Fragment.Parsed) (key : ℕ) :=
  xs.filterMap fun p => if p.site=key then some p.run else none

private def decode {n w : ℕ} (x : Input n w → Bool) (i : Fin n) :=
  if Fragment.active (x ∘ Sum.inl) i then some (Fragment.parse (x ∘ Sum.inl) i) else none

private theorem mem_run (x : Input n w → Bool) (key : ℕ) (i : Fin n)
    (live : Fragment.active (x ∘ Sum.inl) i = true) (same : (Fragment.parse (x ∘ Sum.inl) i).site = key) :
    (Fragment.parse (x ∘ Sum.inl) i).run ∈ runsAt (Fragment.list (x ∘ Sum.inl)) key := by
  refine List.mem_filterMap.mpr ⟨Fragment.parse (x ∘ Sum.inl) i,List.mem_filterMap.mpr ⟨i,List.mem_finRange _,?_⟩,?_⟩
  · simp [live]
  · simp [same]

private theorem atKey (x : Input n w → Bool) (key : ℕ) (s : Site)
    (correct : ∀ i, Fragment.active (x ∘ Sum.inl) i = true → (Fragment.parse (x ∘ Sum.inl) i).site=key →
      (schema n w).read ((frame n w).eval x) (i,x (.inl (i,.inl true))) = marked ((Fragment.parse (x ∘ Sum.inl) i).run.record s)) :
    (schema n w).atSite ((frame n w).eval x) key =
      (runsAt (Fragment.list (x ∘ Sum.inl)) key).map (fun p => marked (p.record s)) := by
  let get (r : Row n) := if (frame n w).eval x (.inl (r,.inl ())) ∧ owner ((frame n w).eval x) r = key
    then some ((schema n w).read ((frame n w).eval x) r) else none
  have loop (xs : List (Fin n)) : (xs.flatMap (fun i => [(i,false),(i,true)])).filterMap get =
      (runsAt (xs.filterMap (decode x)) key).map (fun p => marked (p.record s)) := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [List.flatMap_cons,List.filterMap_append,ih]
      by_cases live : Fragment.active (x ∘ Sum.inl) i = true
      · by_cases same : (Fragment.parse (x ∘ Sum.inl) i).site = key
        · have word := correct i live same
          cases h : x (.inl (i,.inl true)) <;>
            simp [get,flag,owner_eq,live,same,h,decode,runsAt] at word ⊢ <;> exact word
        · simp [get,flag,owner_eq,live,same,decode,runsAt]
      · simp [get,flag,owner_eq,live,decode,runsAt]
  exact loop (List.finRange n)

/-- On a genuine ordered interval frame, all scalar words, row boundaries and attained
site owners of the physical section agree with the actual maximal reconstruction runs. -/
theorem frame_section (x : Input n w → Bool) (id : V ↪ ℕ) (prior : V → Site) (size : V → ℕ)
    (source : ∀ v, Fin (prior v).incoming → Option (Fin (size v)))
    (owners : ∀ i, Fragment.active (x ∘ Sum.inl) i = true → ∃ v, (Fragment.parse (x ∘ Sum.inl) i).site = id v)
    (rows : ∀ v, runsAt (Fragment.list (x ∘ Sum.inl)) (id v) = intervals (source v))
    (bases : ∀ i v, (Fragment.parse (x ∘ Sum.inl) i).site = id v → ∀ b,
      value (fun j => x (.inr (i,b,j))) = if b then (prior v).size else (prior v).work)
    (fit : ∀ v, (prior v).size + size v < 2^w) (one : 1 < 2^w) :
    (schema n w).Section ((frame n w).eval x) id (fun v => (intervals (source v)).map (Interval.record (prior v))) := by
  constructor
  · rintro ⟨i,b⟩ _ en
    rw [owner_eq]
    exact owners i ((flag x i b).mp en).1
  · intro v
    have correct (i : Fin n) (live : Fragment.active (x ∘ Sum.inl) i = true) (same : (Fragment.parse (x ∘ Sum.inl) i).site = id v) :
        (schema n w).read ((frame n w).eval x) (i,x (.inl (i,.inl true))) =
          marked ((Fragment.parse (x ∘ Sum.inl) i).run.record (prior v)) := by
      let p := (Fragment.parse (x ∘ Sum.inl) i).run
      have hp : p ∈ intervals (source v) := rows v ▸ mem_run x (id v) i live same
      have bounds := intervals_cover (source v)
      have h₁ := bounds.oldFit p hp
      have h₂ := fit v
      apply read x i (prior v) one (bases i v same false) (bases i v same true)
      · change (prior v).work + p.oldStart < 2^w
        change (prior v).work+(prior v).incoming+size v < 2^w at h₂
        omega
      · intro j hj
        have h₃ := bounds.newFit p hp j (by simpa only [Option.mem_def] using hj)
        omega
    rw [atKey x (id v) (prior v) correct,rows,List.map_map]
    rfl

variable {R B σ : Type*} [Fintype R] [Fintype B] [Fintype σ]

/-- Appending the actual site-local interval payload gives exactly the new private
site history, including both older observations and every sewn stage descriptor. -/
theorem append_image (S : Schema R B) (hist : Frame σ (Pins R B w)) (src : Frame σ (Input n w))
    (x : σ → Bool) (id : V ↪ ℕ) (prior : V → Site) (size : V → ℕ)
    (source : ∀ v, Fin (prior v).incoming → Option (Fin (size v)))
    (old : S.Image (hist.eval x) id prior)
    (owners : ∀ i, Fragment.active (src.eval x ∘ Sum.inl) i = true → ∃ v, (Fragment.parse (src.eval x ∘ Sum.inl) i).site=id v)
    (rows : ∀ v, runsAt (Fragment.list (src.eval x ∘ Sum.inl)) (id v) = intervals (source v))
    (bases : ∀ i v, (Fragment.parse (src.eval x ∘ Sum.inl) i).site=id v → ∀ b,
      value (fun j => src.eval x (.inr (i,b,j))) = if b then (prior v).size else (prior v).work)
    (fit : ∀ v, (prior v).size + size v < 2^w) (one : 1 < 2^w) :
    (S.append (schema n w)).Image ((appendFrame hist ((frame n w).subst src)).eval x) id
      (fun v => stage (prior v) (size v) (intervals (source v))) := by
  have h := frame_section (src.eval x) id prior size source owners rows bases fit one
  have ev : ((frame n w).subst src).eval x = (frame n w).eval (src.eval x) := funext fun z => Frame.subst_eval _ _ _ _
  rw [←ev] at h
  have full := appendFrame_section S (schema n w) hist ((frame n w).subst src) x id _ _ (old.toSection S) h
  exact full.image _ _ (fun v => (stage_rows ..).symm)

end Packing.Inherited.FrozenTape.Sewn

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryRecordTags
section
/-! # Recovering the immutable public row format from its relocation tags -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket.Stored

open Inherited CellSparse Word


/-- Public constructor and fixed arities of the canonical compact record. -/
inductive Shape where
  | zero | equal | box
  | profile (hist routes : ℕ)
  deriving DecidableEq

/-- Shape of the actual mathematical row, with histogram and route arities. -/
def shape : Record → Shape
  | .zero .. => .zero
  | .equal .. => .equal
  | .box .. => .box
  | .profile _ _ _ h rs => .profile h.length rs.length

def routeTags : List Kind := [.plain,.plain,.bitAddress,.plain,.plain,.bitAddress,.plain,.plain]

/-- There is one address at the selector and two per route in a profile.
All other public scalar roles, including histogram entries, are immutable. -/
def Shape.tags : Shape → List Kind
  | .zero => [.plain,.plain,.plain,.bitAddress,.plain,.plain]
  | .equal => [.plain,.plain,.plain,.bitAddress,.plain,.plain,.bitAddress,.plain,.plain]
  | .box => [.plain,.boxID,.bitAddress,.plain,.plain]
  | .profile h r => [.plain,.plain,.bitAddress,.plain,.plain,.plain,.plain] ++
      List.replicate h .plain ++ [.plain] ++ (List.replicate r routeTags).flatten

private theorem route_tags (r : Route) : (route r).map Prod.fst = routeTags := rfl

/-- The previously verified frozen-site scalar annotation is exactly this fixed format. -/
theorem marked_tags (r : Record) : (marked r).map Prod.fst = (shape r).tags := by
  cases r with
  | zero | equal | box => rfl
  | profile n p w h rs =>
    have routes : (rs.flatMap route).map Prod.fst = (List.replicate rs.length routeTags).flatten := by
      simp only [List.map_flatMap,route_tags]
      rw [List.flatMap_def]
      simp
    simp [marked,shape,Shape.tags,List.map_append,plain,port,List.map_map,Function.comp_def,routes]

private theorem route_count (n : ℕ) :
    (List.replicate n routeTags).flatten.count Kind.bitAddress = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,List.count_append,ih]
    change 2+2*n = 2*(n+1)
    omega

private theorem plain_count (n : ℕ) : (List.replicate n Kind.plain).count Kind.bitAddress = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.count_cons]
    exact ih

/-- One public format decoder, evaluated only on the immutable relocation
tags. It does not inspect any numerical operands, including private strings. -/
def decodeShape (tags : List Kind) : Shape :=
  if tags[1]? = some .boxID then .box
  else if tags[2]? = some .bitAddress then
    let r := (tags.count .bitAddress-1)/2
    .profile (tags.length-8-8*r) r
  else if tags.length=6 then .zero else .equal

/-- Every legal canonical sparse format is decoded correctly, including empty
histograms and empty route lists. -/
theorem decode_tags (s : Shape) : decodeShape s.tags = s := by
  cases s with
  | zero | equal | box => rfl
  | profile h r =>
    let ts := (Shape.profile h r).tags
    have len : ts.length = 8+h+8*r := by simp [ts,Shape.tags,routeTags,Nat.mul_comm]; omega
    have count : ts.count .bitAddress = 1+2*r := by
      simp only [ts,Shape.tags,List.count_append,plain_count,route_count]
      rfl
    have first : ts[1]? = some .plain := rfl
    have third : ts[2]? = some .bitAddress := rfl
    change decodeShape ts = _
    rw [decodeShape]
    simp only [first,third,reduceCtorEq,Option.some.injEq,ite_false,ite_true,count,len]
    congr 1 <;> omega

end Packing.BankPacket.Stored

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryRecordPositions
section
/-! # Positional public operands for every frozen sparse row constructor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket.Stored

open CellSparse Word Inherited
variable {I : Type*}

def portAt (f : ℕ → WidthExpr I) (i : ℕ) : PortCode I := ⟨f i,f (i+1),f (i+2)⟩

def routeAt (f : Fin 8 → WidthExpr I) : RouteCode I :=
  ⟨f 0,f 1,⟨f 2,f 3,f 4⟩,⟨f 5,f 6,f 7⟩⟩

/-- Each stored scalar is connected at its literal packet ordinal. In a
profile the histogram starts at seven and each complete route has eight fields. -/
def Shape.code (s : Shape) (f : ℕ → WidthExpr I) : RecordCode I :=
  match s with
  | .zero => .zero (f 1) (f 2) (portAt f 3)
  | .equal => .equal (f 1) (f 2) (portAt f 3) (portAt f 6)
  | .box => .box (f 1) (f 2) (f 3) (f 4)
  | .profile h n => .profile (f 1) (portAt f 2) (f 5) (List.ofFn fun j : Fin h => f (7+j.val))
      (List.ofFn fun i : Fin n => routeAt (fun j => f (8+h+i.val*8+j.val)))

private theorem routeAt_read (f : Fin 8 → WidthExpr I) (x : I → ℕ) (r : Route)
    (h : ∀ j, (f j).eval x = (Packet.route r)[j.val]?.getD 0) : (routeAt f).read x = r := by
  simp only [routeAt,RouteCode.read,PortCode.read,h]
  cases r with
  | mk t l a b => cases a; cases b; rfl

private theorem block_field {A B : Type*} (xs : List A) (block : A → List B) (n : ℕ)
    (size : ∀ a, (block a).length=n) (i : Fin xs.length) (j : Fin n) :
    (xs.flatMap block)[i.val*n+j.val]? = (block xs[i.val])[j.val]? := by
  induction xs with
  | nil => exact i.elim0
  | cons a xs ih =>
    refine Fin.cases ?_ (fun b => ?_) i
    · simp only [Fin.val_zero,Nat.zero_mul,Nat.zero_add,List.flatMap_cons,List.getElem_cons_zero]
      rw [List.getElem?_append_left (by rw [size]; exact j.isLt)]
    · simp only [Fin.val_succ,List.flatMap_cons,List.getElem_cons_succ,Nat.succ_mul]
      rw [List.getElem?_append_right (by rw [size]; omega),size]
      convert ih b using 2; omega

/-- The positional wire template reconstructs the complete true row from its
canonical scalar fields, in particular every histogram and both ports of each route. -/
theorem code_read (r : Record) (f : ℕ → WidthExpr I) (x : I → ℕ)
    (fields : ∀ j, (f j).eval x = (Packet.record r)[j]?.getD 0) :
    ((shape r).code f).read x = r := by
  cases r with
  | zero n w p => simp only [shape,Shape.code,portAt,RecordCode.read,PortCode.read,fields]; cases p; rfl
  | equal n w a b => simp only [shape,Shape.code,portAt,RecordCode.read,PortCode.read,fields]; cases a; cases b; rfl
  | box i b n d => simp only [shape,Shape.code,RecordCode.read,fields]; rfl
  | profile n p w hist rs =>
    let r := Record.profile n p w hist rs
    let lead := [3,n,p.base,p.copyStride,p.laneStride,w,hist.length]
    have data : Packet.record r = lead++hist++([rs.length]++rs.flatMap Packet.route) := by
      simp [r,lead,Packet.record,Packet.port,Packet.vector,Packet.fieldList]
    have hHist (i : Fin hist.length) : (f (7+i.val)).eval x = hist[i.val] := by
      rw [fields]
      change ((Packet.record r)[7+i.val]?).getD 0 = _
      rw [data,List.append_assoc,List.getElem?_append_right (by simp [lead]),show 7+i.val-lead.length=i.val by simp [lead],
        List.getElem?_append_left i.isLt,List.getElem?_eq_getElem i.isLt,Option.getD_some]
    have histogram : (List.ofFn fun j : Fin hist.length => f (7+j.val)).map (WidthExpr.eval x) = hist := by
      apply List.ext_getElem
      · simp
      · intro j hj h; simp only [List.getElem_map,List.getElem_ofFn]; exact hHist ⟨j,h⟩
    have hRoute (i : Fin rs.length) (j : Fin 8) :
        (f (8+hist.length+i.val*8+j.val)).eval x = (Packet.route rs[i.val])[j.val]?.getD 0 := by
      rw [fields]
      change ((Packet.record r)[8+hist.length+i.val*8+j.val]?).getD 0 = _
      rw [data,List.getElem?_append_right (by simp [lead]; omega)]
      have ix : 8+hist.length+i.val*8+j.val-(lead++hist).length = 1+(i.val*8+j.val) := by simp [lead]; omega
      rw [ix,List.getElem?_append_right (by simp),show 1+(i.val*8+j.val)-[rs.length].length=i.val*8+j.val by simp,
        block_field rs Packet.route 8 (fun _ => rfl) i j]
    have routes : (List.ofFn fun i : Fin rs.length => routeAt (fun j => f (8+hist.length+i.val*8+j.val))).map
        (RouteCode.read x) = rs := by
      apply List.ext_getElem
      · simp
      · intro j hj h; simp only [List.getElem_map,List.getElem_ofFn]; exact routeAt_read _ x rs[j] (hRoute ⟨j,h⟩)
    simp only [shape,Shape.code,RecordCode.read,portAt,PortCode.read,fields,histogram,routes]
    cases p
    rfl

/-- A fixed physical scalar pin of the immutable tagged row, with zero outside
its public extent. -/
def fieldOf (ts : List Kind) (pin : Fin ts.length → I) (n : ℕ) : WidthExpr I :=
  if h : n<ts.length then .field (pin ⟨n,h⟩) else .const 0

/-- A complete schema for a row coming from the chronological native history
tape. It depends only on immutable relocation tags and the actual stored pins. -/
def fromTags (ts : List Kind) (pin : Fin ts.length → I) : RecordCode I :=
  (decodeShape ts).code (fieldOf ts pin)

/-- Any stored array with the real tagged scalar sequence of a mathematical
row yields exactly that row, including when different roles have equal values. -/
theorem fromTags_read (ts : List Kind) (pin : Fin ts.length → I) (x : I → ℕ) (r : Record)
    (trueRow : List.ofFn (fun i : Fin ts.length => (ts[i.val],x (pin i))) = marked r) :
    (fromTags ts pin).read x = r := by
  have tagged := congrArg (List.map Prod.fst) trueRow
  simp only [List.map_ofFn,Function.comp_def,marked_tags,List.ofFn_getElem] at tagged
  have hwords : (marked r).map Prod.snd = Packet.record r := by
    have h := marked_move 0 0 r
    have move (a : Kind × ℕ) : a.1.move 0 0 a.2 = a.2 := by cases a with | mk t v => cases t <;> simp [Kind.move]
    rw [show (fun a : Kind × ℕ => a.1.move 0 0 a.2) = Prod.snd from funext move] at h
    have zero : (r.shift 0).rebaseBox 0=r := by
      cases r with
      | zero n w p => cases p; simp [Record.shift,Port.shift,Record.rebaseBox]
      | equal n w p q => cases p; cases q; simp [Record.shift,Port.shift,Record.rebaseBox]
      | box => simp [Record.shift,Record.rebaseBox]
      | profile n p w h rs =>
        cases p
        have rt (u : Route) : u.shift 0 = u := by cases u; simp [Route.shift,Port.shift]
        simp [Record.shift,Record.rebaseBox,Port.shift,rt]
    simpa only [zero] using h
  have vals := congrArg (List.map Prod.snd) trueRow
  simp only [List.map_ofFn,Function.comp_def,hwords] at vals
  unfold fromTags
  rw [(congrArg decodeShape tagged).trans (decode_tags (shape r))]
  apply code_read
  intro j
  have hv := congrArg (fun xs : List ℕ => xs[j]?.getD 0) vals
  by_cases h : j<ts.length <;> simpa [fieldOf,h,WidthExpr.eval,List.getElem?_ofFn] using hv

end Packing.BankPacket.Stored

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryHistoryRead
section
/-! # Recovering complete typed site programs from the actual frozen history image -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open CellSparse BankPacket Word ParseBatchSort
variable {R B V I : Type*} {d : ℕ}

/-- Native record slots selected by their actual enable and owner, in the
same chronological order as the immutable source rectangle. -/
def Schema.selected (S : Schema R B) (x : Pins R B d → Bool) (k : ℕ) : List R :=
  S.rows.filter fun r => x (.inl (r,.inl ())) && decide (owner x r=k)

/-- The selected real records are precisely the stored image of this site. -/
theorem Schema.selected_read (S : Schema R B) (x : Pins R B d → Bool) (k : ℕ) :
    (S.selected x k).map (S.read x) = S.atSite x k := by
  unfold Schema.selected Schema.atSite
  generalize S.rows = xs
  induction xs with
  | nil => rfl
  | cons r xs ih =>
    cases h : x (.inl (r,.inl ())) <;> by_cases live : owner x r=k <;> simp [h,live,ih]

/-- One physical source scalar of the history's stored numerical tape. -/
def Schema.scalar (S : Schema R B) (x : Pins R B d → Bool) (r : R) (i : Fin (S.tags r).length) :=
  value fun j => x (.inr (S.pin r i j))

/-- The actual fixed typed record decoded on these numerical source operands. -/
def Schema.typed (S : Schema R B) (x : Pins R B d → Bool) (r : R) : Record :=
  (Stored.fromTags (S.tags r) id).read (S.scalar x r)

private theorem map_pair {A Q U : Type*} (f : R → A) (g : Q → A) (p : R → U) (q : Q → U)
    (h : ∀ a b, f a=g b → p a=q b) (xs : List R) (ys : List Q)
    (equal : xs.map f=ys.map g) : xs.map p=ys.map q := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons a xs ih =>
    cases ys with
    | nil => simp at equal
    | cons b ys =>
      simp only [List.map_cons,List.cons.injEq] at equal ⊢
      exact ⟨h a b equal.1,ih ys equal.2⟩

/-- A true selected tagged row section determines its entire typed record list. -/
theorem Schema.typed_section (S : Schema R B) (x : Pins R B d → Bool) (key : ℕ) (rows : List Record)
    (physical : S.atSite x key = rows.map marked) : (S.selected x key).map (S.typed x) = rows := by
  have reads := (S.selected_read x key).trans physical
  simpa only [List.map_id] using
    map_pair (S.read x) marked (S.typed x) id
      (fun r a h => Stored.fromTags_read (S.tags r) id (S.scalar x r) a h) _ _ reads

/-- The complete program of every live site is read from the literal history
output, including all prior birth, terminal-hook, retained and subdivision rows.
The image assumption is the one proved inductively by the shared tape producer. -/
theorem Schema.typed_atSite (S : Schema R B) (x : Pins R B d → Bool) (names : V ↪ ℕ)
    (states : V → Site) (image : S.Image x names states) (v : V) :
    (S.selected x (names v)).map (S.typed x) = (states v).rows := by
  exact S.typed_section x (names v) _ (image.records v)

/-- The actual typed row section after final physical bit and merged-box prefixes
are applied to every historical row of this site. -/
theorem Schema.placed_atSite (S : Schema R B) (x : Pins R B d → Bool) (names : V ↪ ℕ)
    (states : V → Site) (image : S.Image x names states) (v : V) (off idx : ℕ) :
    (S.selected x (names v)).map (fun r => ((S.typed x r).shift off).rebaseBox idx) =
      (states v).placedRows off idx := by
  rw [Site.placedRows,←S.typed_atSite x names states image v]
  simp only [List.map_map,Function.comp_def]

/-- The per-row typed geometry formula may use any finite shared scalar alphabet.
Only true immutable numerical fields and the two final prefixes enter this computation. -/
theorem Schema.placed_code (S : Schema R B) (x : Pins R B d → Bool) (r : R) (pin : Fin (S.tags r).length → I)
    (args : I → ℕ) (off idx : WidthExpr I) (scalar : ∀ j, args (pin j)=S.scalar x r j)
    (a : Record) (trueRow : S.read x r = marked a) :
    ((Stored.fromTags (S.tags r) pin).placed off idx).read args = (a.shift (off.eval args)).rebaseBox (idx.eval args) := by
  rw [RecordCode.placed_read]
  have data : List.ofFn (fun j : Fin (S.tags r).length => ((S.tags r)[j.val],args (pin j))) = marked a := by
    simp only [scalar]
    exact trueRow
  rw [Stored.fromTags_read (S.tags r) pin args a data]

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI
end
end
end

-- CLEAN MODULE OAI.Compact.P086
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.ShortenPublicParallelStage
section


/-!
# Feeding independently compiled successor packs into the next stage

All child outputs are constructed once on the shared input. The merge adds
the rectangle offsets to their endpoint words. Its joined table supplies the
actual fields required by the next round's catalog reader. The stable names
also remain valid for the densely ranked layout used by the interval allocator.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicParallel

open PublicSegments PublicEndpoints PublicRelative Crossing Packing Packing.Names Epoch Catalog Cover
open PreparedBins PackMotions
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

universe u
variable {B X : Type*} [Fintype B] [Fintype X] {copies V E w : ℕ}

/-- Compile the parallel child frames and the pointer-offset circuit with one
copy of each child gate list. The semantics preserve every input bit of the
merge, including opaque site data outside the geometric field selection. -/
theorem children_frames (child : Fin copies → Frame X (Raw B V E w w)) :
    ∃ (merge : Frame (Fin copies × Raw B V E w w) (Raw B (copies*V) (copies*E) w w))
      (out : Frame X (Raw B (copies*V) (copies*E) w w)),
      MergeRows merge ∧ out.size ≤ 2 + (∑ i, (child i).size) + copies*E*600*(w+1)^2 ∧
      ∀ x, out.eval x = merge.eval (fun z => (child z.1).eval x z.2) := by
  obtain ⟨merge,hsize,hread⟩ := merge_frames B copies V E w
  obtain ⟨f,hs,he⟩ := exists_parallelFrames child
  let bank := f.select (fun j : Fin copies × Raw B V E w w => ⟨j.1,j.2⟩)
  refine ⟨merge,merge.subst bank,hread,?_,?_⟩
  · simp only [bank,Frame.subst_size,Frame.select_size]
    omega
  · intro x
    have hbank : bank.eval x = fun z => (child z.1).eval x z.2 := by
      funext j; simp only [bank,Frame.select_eval,he]
    funext j
    rw [Frame.subst_eval,hbank]

variable {D q lev : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} {P : Type} {bits : P → ℕ} {R : Type u}

/-- The next catalog's reader now applies to the actual parallel pack,
without any new assumption on the combined stable pointer or site arrays. -/
theorem reconstruct_children (catalog : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
    (input : Fin copies → Pack D P bits R) (sites : ∀ i, (input i).layout.Site ↪ Fin V)
    (rows : ∀ i, (input i).layout.Edge ↪ Fin E) (dummy : ∀ i, Fin E → (input i).layout.Site)
    (pos : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (lev+1))
    (field : FieldBit (↥S) (Cube D) (lev+1) → B) (mask : ∀ i, (input i).layout.Edge → Bool)
    (x : Fin copies → Raw B V E w w → Bool)
    (child : ∀ i, SegmentReady S (input i).layout (sites i) (rows i) (dummy i) (pos i) field (mask i) (x i))
    (fit : copies*V ≤ 2^w) {merge : Frame (Fin copies × Raw B V E w w) (Raw B (copies*V) (copies*E) w w)}
    (ready : MergeRows merge) {reader : Frame (Raw B (copies*V) (copies*E) w w)
      (Classified B (↥catalog.types) (copies*V) (copies*E) w w)}
    (recovers : Reconstructs.{_,u} catalog enum (Nat.zero_lt_succ lev) field reader)
    (short : ∀ i e, mask i e = true → dist (pos i ((input i).layout.src e)) (pos i ((input i).layout.dst e)) ≤ 2*h) :
    let y := merge.eval (fun z => x z.1 z.2)
    ∃ L : Labels catalog input (positiveMask input pos mask) pos,
      PhysicalReads catalog enum (Nat.zero_lt_succ lev) field input (positiveMask input pos mask)
        pos L (parallelName rows) (reader.eval y) := by
  intro y
  have g := merge_ready input sites rows dummy pos field mask x child fit ready
  exact recovers input pos (fun i => (child i).valid) mask (parallelName sites) (parallelName rows)
    (parallelDummy dummy) y g.names g.payload g.charge short

variable {N : Network D P bits} {sites : N.Site ↪ Fin V} {rows : N.Edge ↪ Fin E} {dummy : Fin E → N.Site}
variable {pos : N.Site → SurfaceHost (Cube D) (lev+1)} {field : FieldBit (↥S) (Cube D) (lev+1) → B}
variable {mask : N.Edge → Bool} {x : Raw B V E w w → Bool}

omit [Fintype B] in
/-- Dense allocator order keeps the same public source bits, widths, geometry
and charge bits. A physically occupied edge is still read at its sparse ID. -/
theorem dense_ready (g : SegmentReady S N sites rows dummy pos field mask x) :
    SegmentReady S (denseLayout N rows) sites (densePublicRows N rows) dummy pos field
      (fun i => mask ((denseSlot N rows).symm i)) x := by
  refine ⟨g.valid,represents_denseLayout N sites rows dummy g.names,g.payload,?_,?_⟩
  · intro e
    exact g.charge ((denseSlot N rows).symm e)
  · intro i hi
    exact g.hole i ((densePublicRows_range N rows) ▸ hi)

end Shortening.PublicParallel

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0379
section


-- SOURCE OAI.Computability.BorderVNP.PackedBankSitePhysicalHooks
section
/-! # Terminal hook tests on the canonical sewn assignment

The terminal-side equality descriptors use the true hook cable starts in the
owning cell. Their destination staging area is the terminal bank's original
input row. Thus the tested word is the concatenation in the sewn table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankSite

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Crossing.Profile.Cell CellSparse BankCircuit BankJoint
open scoped Classical

private theorem stage_direct (d : CutDescriptor) (off base stride wire : ℕ) (boxes : List (List Factor))
    (bank : ℕ → Bool) :
    (d.hookRow false 1 ⟨off+base,0,1⟩ ⟨wire,0,1⟩).Valid boxes bank ↔
      (directHook d ⟨wire,0,1⟩ ((⟨base,stride,1⟩ : Port).shift off)).Valid boxes bank := by
  constructor <;> intro h i hi k hk <;> obtain rfl : i = 0 := by omega
  all_goals
    simpa [Port.atBit,CutDescriptor.terminalPort,CutDescriptor.slice,Port.shift] using (h 0 Nat.zero_lt_one k hk).symm

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
variable (a : S)
variable {C : Type} (cell : (G e p bin perm positive first q).Site → C)
variable (aux : (G e p bin perm positive first q).Site → ℕ)
variable {ns ne np : ℕ} (siteID : (G e p bin perm positive first q).Site ↪ Fin ns)
variable (edgeID : (G e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (boxID : TemplateSite e → ℕ)
variable (W : CellBanks (G e p bin perm positive first q) cell aux)

variable (binName : S → ℕ) (siteName : p.layout.Site → ℕ)
abbrev Old (d : Fin D) := {z : p.layout.Edge // bin z = some (perm d a)}
noncomputable abbrev tSite (t : Fin D × Bool) := seedSite e p bin perm positive first q a (.inr (.inl t))
noncomputable abbrev loc := (terminalLayout (J p bin perm (m := m) a) m (q a).val).port (.inr (.inl ()))

/-- The actual incident equality row of the physical hook at its terminal end. -/
noncomputable def terminalHook (d : Fin D) (z : Old p bin perm a d) (src : Bool) : Record :=
  let G := G e p bin perm positive first q
  let u := seedHook e p bin perm a d z src
  let v := incidentSite G u false
  let row := descriptor p.layout bin perm m binName z (some (d,true))
  stagedHookRecord G cell (cell v) edgeID portID siteID aux ⟨v,rfl⟩ (incidentWire G u false) row false
    (loc e p bin perm q a).base

/-- A terminal's own physical hook equalities fill every gathered lane from its
actual network assignment, for arbitrary internal, staged, and supplied bits. -/
theorem terminal_hook_reads (t : Fin D × Bool) (boxes : List (List Factor)) :
    let v := tSite e p bin perm positive first q a t
    let y := W.wires edgeID portID v
    let x := raw e p bin perm positive first q a cell aux siteID edgeID portID boxID
    (∀ d z src, let r := endpointRecord p.layout bin perm m binName siteName positive a d z src
      (d,r.side) = t → (terminalHook e p bin perm positive first q a cell aux siteID edgeID portID binName d z src).Valid
        boxes (W.read v)) ↔
      ∀ k, W.read v ((gatheredPort e x (J p bin perm (m := m) a) (q a).val t).atBit 0 k.val) =
        (bundle p.layout bin perm m positive a).gather (cuts e p bin perm positive first q a y) t k := by
  intro v y x
  let G := G e p bin perm positive first q
  let h (d : Fin D) (z : Old p bin perm a d) (src : Bool) : Port :=
    ⟨cableBase G cell aux edgeID portID (seedHook e p bin perm a d z src) false,0,1⟩
  let atTerm := gatheredPort e x (J p bin perm (m := m) a) (q a).val
  let b := cuts e p bin perm positive first q a y
  have owner (d : Fin D) (z : Old p bin perm a d) (src : Bool) :
      let r := endpointRecord p.layout bin perm m binName siteName positive a d z src
      (d,r.side) = t → incidentSite G (seedHook e p bin perm a d z src) false = v := by
    intro r ht
    exact (hook_fields e p bin perm positive first q binName a d z src).2.1.trans
      (congrArg (tSite e p bin perm positive first q a) ht)
  have hr (d : Fin D) (z : Old p bin perm a d) (src : Bool) :
      let r := endpointRecord p.layout bin perm m binName siteName positive a d z src
      (d,r.side) = t → ∀ k, W.read v ((h d z src).atBit 0 k.val) = hookBit p.layout bin perm m a b d z src k := by
    intro r ht k
    let u := seedHook e p bin perm a d z src
    have hw : G.width u = (layout p.layout bin perm m).width (z.val,some (d,true)) := by cases src <;> rfl
    have read := cable_read G cell aux W edgeID portID u false (Fin.cast hw.symm k)
    rw [owner d z src ht] at read
    change W.read v ((⟨cableBase G cell aux edgeID portID u false,0,1⟩ : Port).atBit 0 k.val) = _
    simp only [Port.atBit,zero_mul,add_zero,mul_one]
    apply read.trans
    cases src <;> rfl
  rw [← directHooksOne_iff p.layout bin perm m binName siteName positive a b h atTerm t boxes (W.read v) hr]
  apply forall_congr'
  intro d
  apply forall_congr'
  intro z
  apply forall_congr'
  intro src
  apply imp_congr_right
  intro ht
  let u := seedHook e p bin perm a d z src
  let r := descriptor p.layout bin perm m binName z (some (d,true))
  let slot := (loc e p bin perm q a).base
  let w := cableBase G cell aux edgeID portID u false
  let pos (s : G.Site) := CellAddresses.siteBase G cell (cell s) siteID aux ⟨s,rfl⟩
  change (r.hookRow false 1 ⟨pos (incidentSite G u false)+slot,0,1⟩ ⟨w,0,1⟩).Valid boxes (W.read v) ↔
    (directHook r ⟨w,0,1⟩ ((⟨slot,m,1⟩ : Port).shift (pos v))).Valid boxes (W.read v)
  rw [owner d z src ht]
  exact stage_direct r (pos v) slot m w boxes (W.read v)

end Packing.BankSite

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedRoundSource
section
/-! # Checked cable fields for the geometric successor

This is the public round after the motion and old endpoint lookups. A single table supplies
the clipped intervals, inverse seed IDs, actual block counts and public profile multiplicities.
The final bit checks every seed's histogram. Each accepting guess tuple corresponds to the
same physical branch used by the next placement and tensor sum.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DirectoryCircuit

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Shortening.PublicEndpoints.Successor Shortening.PublicRelative
open VPVNP.VerifierNetwork ParseBatchSort ParseBatchVerifier BankCircuit
open BinPackingGames.Foundations.Complexity.CookLevin
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {A : Type} [Fintype A] {σ : Type*} [Fintype σ]
variable {M nSites nSeeds k w : ℕ} (p : PublicPopulation.Pins (Fin M) σ k w)
variable (col : Columns σ M D w) (code : A ↪ Fin (2^k)) (seed : A ≃ Fin nSeeds)
variable {P : Type*} {bits : P → ℕ} (pack : Pack D P bits K)
variable (bin : pack.layout.Edge → Option A) (positive : pack.layout.Edge → Bool)
variable (oldSite : pack.layout.Site ↪ Fin nSites) (slot : pack.layout.Edge ↪ Fin M)
variable (dummy : Fin (edgeCapacity e M nSeeds) → SiteShape e (densePack pack slot) A)

omit [Fintype σ] in
/-- Meaning of the old endpoint pins and moved bin rows. These data precede the cut pass.
The capacity is for the actual populations, uniformly across every possible next profile. -/
structure Ready (x : σ → Bool) : Prop where
  /-- Live charged rows and their decoded bin addresses. -/
  population : PublicPopulation.Represents p pack.layout bin slot code x
  /-- Fixed-multiplier population bound, covering the largest paid template cable. -/
  room : ∀ a, widthMultiplier e * count pack.layout bin a < 2^w
  /-- Old widths are available on uncharged cables too. -/
  widths : ∀ c, value (x ∘ p.width (slot c)) = pack.layout.width c
  /-- Stable occupied flags from the prior directory. -/
  occupied : ∀ u, x (col.occupied u) = true ↔ u ∈ Set.range slot
  /-- The same orientation as the chosen geometric labeling. -/
  orientation : ∀ c, x (col.positive (slot c)) = positive c
  /-- Both old endpoint pointers. -/
  endpoints : ∀ c, value (x ∘ col.endpoint (slot c) true) = (oldSite (pack.layout.src c)).val ∧
    value (x ∘ col.endpoint (slot c) false) = (oldSite (pack.layout.dst c)).val
  /-- Padding pointers are only read for unused virtual output slots. -/
  padding : ∀ r, value (x ∘ col.padding r) = (siteRows e (densePack pack slot) oldSite seed.toEmbedding
    (dummy (Names.rowSlot (bandCandidate e nSeeds r.2.2 r.1 r.2.1)))).val

private noncomputable def allChecks (A : Type*) [Fintype A] : Frame A Unit :=
  (Frame.initial id).step (fun _ => every (fun i => .input ((Fintype.equivFin A).symm i)))

private theorem allChecks_eval (x : A → Bool) : (allChecks A).eval x () = true ↔ ∀ a, x a = true := by
  have h : (Frame.initial (id : A → A)).eval x = x := funext (Frame.initial_eval id x)
  rw [allChecks,Frame.step_eval,h,every_eval]
  constructor
  · intro hx a
    exact ((Fintype.equivFin A).symm_apply_apply a) ▸ hx ((Fintype.equivFin A) a)
  · intro hx i
    exact hx _

private theorem allChecks_size (A : Type*) [Fintype A] : (allChecks A).size ≤ 2*Fintype.card A+1 := by
  have h := every_size (fun i => (StatementCircuit.Expr.input ((Fintype.equivFin A).symm i) : Expr A)) 1 (fun _ => le_rfl)
  simpa [allChecks] using Frame.step_size_le (Frame.initial (id : A → A))
    (fun _ : Unit => every (fun i => .input ((Fintype.equivFin A).symm i))) _ (fun _ => h)

/-- Gate bound of the old directory, the independently computed matched size and the profile
tests, all charged by sparse rows and legal seed bins. -/
def roundSourceCost (A D M k w C E C' E' terms offsetCost countCost : ℕ) : ℕ :=
  offsetCost + PoolCircuit.scatterCost A M D C E k w + M*Fintype.card (Band D)*(48*w) +
    1 + M*Fintype.card (Band D)*(3300*(w+1)^2) +
    (1+D*(2*(A+M+1)*PublicPopulation.laneCost (Nat.clog 2 (A+M)) k w)) +
    (countCost+2+A*(C'*(w+1)^E')) + (1+A*guardBudget terms w) + (2*A+1)

/-- The complete cable-field source required by the geometric successor, with one validity
bit. All profiles are guessed as ordinary fixed-width words; every valid geometric summand
has exactly one such bit tuple by `BankCircuit.branches`. -/
theorem checked_fields (hm : 0 < m) :
    ∃ C E C' E' : ℕ, ∀ (nSites M nSeeds k w : ℕ) {A : Type} {σ : Type*} [Fintype A] [Fintype σ]
      (p : PublicPopulation.Pins (Fin M) σ k w) (col : Columns σ M D w) (code : A ↪ Fin (2^k))
      (seed : A ≃ Fin nSeeds) (perm : Fin D → Equiv.Perm A) (guess : A → Fin e.count → Fin w → σ),
      nSeeds ≤ 2^w → ∃ f : Frame σ (CableFields e A M w ⊕ Unit),
        f.size ≤ roundSourceCost (Fintype.card A) D M k w C E C' E' e.count
          (PublicPopulation.offsets p).size (PublicPopulation.frame p code).size ∧
        ∀ {P : Type*} {bits : P → ℕ} (pack : Pack D P bits K) (bin : pack.layout.Edge → Option A)
          (positive : pack.layout.Edge → Bool) (oldSite : pack.layout.Site ↪ Fin nSites)
          (slot : pack.layout.Edge ↪ Fin M) (x : σ → Bool)
          (dummy : Fin (edgeCapacity e M nSeeds) → SiteShape e (densePack pack slot) A),
          Ready e p col code seed pack bin positive oldSite slot dummy x →
          let L := densePack pack slot
          let label := CutCircuit.denseBin pack.layout slot bin
          let j := blocks L.layout label perm m
          let words := fun a t i => x (guess a t i)
          let orient := positive ∘ (Names.denseSlot pack.layout slot).symm
          (f.eval x (.inr ()) = true ↔ Accepted e j words) ∧
          ∀ (first : Fin D × Bool) (q : Counts e L label perm),
            (∀ a t, (q a).val t = value (words a t)) → ∀ {B : Type*}
              (sites : Fin (siteCapacity e nSites nSeeds) × B → Bool),
            SourceData e L label perm orient oldSite (CutCircuit.denseRows pack.layout slot)
              seed dummy first q (Sum.elim sites (f.eval x ∘ Sum.inl)) := by
  obtain ⟨C,E,old⟩ := old_directory_frames e hm
  obtain ⟨C',E',hist⟩ := histogram_frames e hm
  refine ⟨C,E,C',E',fun nSites M nSeeds k w A σ _ _ p col code seed perm guess hn => ?_⟩
  obtain ⟨d,hd,ed⟩ := old nSites M nSeeds k w p col code seed perm hn
  obtain ⟨h,hh,eh⟩ := hist M k w p code perm guess
  let rows := parallelFrame d h
  let fields : Frame (CableFields e A M w) (A × Option (Fin e.count) × Fin w) := Frame.initial Sum.inr
  obtain ⟨test,ht,et⟩ := exists_checks e w fields
  let flag := (allChecks A).subst test
  let result := flag.withInput.subst rows
  refine ⟨result,?_,?_⟩
  · simp only [result,Frame.subst_size,Frame.withInput_size,rows,parallelFrame_size,flag]
    have hflag := allChecks_size A
    simp only [fields,Frame.initial_size,zero_add] at ht
    dsimp only [roundSourceCost]
    omega
  · intro P bits pack bin positive oldSite slot x dummy hx L label j words orient
    have hpos : 1 ≤ widthMultiplier e := Nat.le_add_right _ _
    have fit (a : A) : count pack.layout bin a < 2^w :=
      (Nat.le_mul_of_pos_left _ hpos).trans_lt (hx.room a)
    have hdir := ed pack bin positive oldSite slot x dummy hx.population fit hx.widths
      hx.occupied hx.orientation hx.endpoints hx.padding
    obtain ⟨hj,hg⟩ := eh pack.layout bin slot x hx.population fit
    have hsource (i : CableFields e A M w) : result.eval x (.inl i) = rows.eval x i := by
      simp only [result,Frame.subst_eval,Frame.withInput_eval_inl]
    have hcheck : result.eval x (.inr ()) = true ↔ ∀ a, test.eval (rows.eval x) a = true := by
      rw [show result.eval x (.inr ()) = (allChecks A).eval (test.eval (rows.eval x)) () by
        simp [result,flag,Frame.subst_eval],allChecks_eval]
    have hraw : fields.eval (rows.eval x) = h.eval x := by
      funext i
      simp [fields,rows]
    constructor
    · rw [hcheck,et,hraw]
      simp only [hj,hg,j,L,label,words,densePack]
    · intro first q hq B sites
      constructor
      · intro r
        have hleft : (fun t => Sum.elim sites (result.eval x ∘ Sum.inl) (.inr (.inl (r,.inl t)))) =
            fun t => d.eval x (r,.inl t) := by
          funext t
          simp only [Sum.elim_inr,Function.comp_apply,hsource,rows,parallelFrame_eval_inl]
        have hright : (fun t => value (fun z => Sum.elim sites (result.eval x ∘ Sum.inl)
            (.inr (.inl (r,.inr (t,z)))))) = fun t => value (fun z => d.eval x (r,.inr (t,z))) := by
          funext t
          simp only [Sum.elim_inr,Function.comp_apply,hsource,rows,parallelFrame_eval_inl]
        rw [hleft,hright]
        exact hdir r
      · intro a t
        simp only [Sum.elim_inr,Function.comp_apply,hsource,rows,parallelFrame_eval_inr]
        cases t with
        | none => exact hj a
        | some t => simpa only [hg,words,Option.elim_some] using (hq a t).symm
      · apply physical_width_fits e L label perm orient first q oldSite _ seed.toEmbedding
        intro a
        exact (Nat.mul_le_mul_left _ (CutCircuit.dense_count pack.layout slot bin a).le).trans_lt (hx.room a)

end Packing.DirectoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedCheckedGeometry
section
/-! # One public profile round, through the physically sewn successor

The placement bank and the sparse cable fields share the previous public gates. On every
valid histogram word the output is the complete charged site/cable table of its physical
summand, with the old pointers, new bank sites, actual widths and frozen mask available
for the next stage.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DirectoryCircuit

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Shortening.PublicEndpoints.Successor Shortening.PublicRelative Shortening.PublicSegments
open VPVNP.VerifierNetwork ParseBatchSort BankCircuit Epoch Catalog Cover Cover.AddressCircuit
open scoped Classical

/-- Share a checked cable/record computation across the physical successor and the final flag. -/
noncomputable def physicalPass {σ Geo Fields Out : Type*} [Fintype σ] [Fintype Geo] [Fintype Fields] [Fintype Out]
    (geo : Frame σ Geo) (fields : Frame σ (Fields ⊕ Unit)) (succ : Frame (Geo ⊕ Fields) Out) :
    Frame σ (Out ⊕ Unit) :=
  let raw := parallelFrame geo fields
  let next := succ.subst (Frame.initial (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl) :
    Geo ⊕ Fields → Geo ⊕ (Fields ⊕ Unit)))
  (parallelFrame next (Frame.initial (Sum.inr ∘ Sum.inr))).subst raw

private theorem pass_state {σ Geo Fields Out : Type*} [Fintype σ] [Fintype Geo] [Fintype Fields] [Fintype Out]
    (geo : Frame σ Geo) (fields : Frame σ (Fields ⊕ Unit)) (succ : Frame (Geo ⊕ Fields) Out) (x : σ → Bool) :
    (physicalPass geo fields succ).eval x ∘ Sum.inl =
      succ.eval (Sum.elim (geo.eval x) (fields.eval x ∘ Sum.inl)) := by
  funext i
  simp only [physicalPass,Function.comp_apply,Frame.subst_eval,parallelFrame_eval_inl]
  congr 1
  funext t
  cases t <;> simp

private theorem pass_guard {σ Geo Fields Out : Type*} [Fintype σ] [Fintype Geo] [Fintype Fields] [Fintype Out]
    (geo : Frame σ Geo) (fields : Frame σ (Fields ⊕ Unit)) (succ : Frame (Geo ⊕ Fields) Out) (x : σ → Bool) :
    (physicalPass geo fields succ).eval x (.inr ()) = fields.eval x (.inr ()) := by simp [physicalPass]

private theorem pass_size {σ Geo Fields Out : Type*} [Fintype σ] [Fintype Geo] [Fintype Fields] [Fintype Out]
    (geo : Frame σ Geo) (fields : Frame σ (Fields ⊕ Unit)) (succ : Frame (Geo ⊕ Fields) Out) :
    (physicalPass geo fields succ).size = geo.size + fields.size + succ.size := by simp [physicalPass]

variable {D m q : ℕ} [NeZero D] {K : Type*} [Field K]
variable (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D) (e : PaidIdentity K D m)
variable (S : Finset (HyperbolicHost (Cube D)))

set_option maxHeartbeats 1800000 in
/-- The concrete public stage is chosen before the old layout, profile and placement. A true
guard decodes precisely the complete attained histogram. The other output pins are the actual
next geometric table in the factor and bin order expected by the next reconstruction. -/
theorem checked_geometry_frames (hm : 0 < m) :
    ∃ C E C' E' G H : ℕ, ∀ {A : Type} [Fintype A] {P : Type*} {bits : P → ℕ} (d : ℕ), 1 ≤ d → ∀ (copies nSites M nSeeds k w : ℕ)
      {σ : Type*} [Fintype σ] (p : PublicPopulation.Pins (Fin M) σ k w) (col : Columns σ M D w)
      (code : A ↪ Fin (2^k)) (seed : A ≃ Fin nSeeds) (perm : Fin D → Equiv.Perm A)
      (guess : A → Fin e.count → Fin w → σ) (home : Fin nSites → Fin copies)
      (geo : Frame σ (BatchPorts q pat S d copies nSites nSeeds)),
      nSeeds ≤ 2^w → siteCapacity e nSites nSeeds ≤ 2^w → edgeCapacity e M nSeeds ≤ 2^w →
      let B := ProductSlots q (d+2*pat.depth) ⊕ ↥(pat.nextSites e S)
      ∃ f : Frame σ ((Fin (edgeCapacity e M nSeeds) ⊕ Raw B (siteCapacity e nSites nSeeds)
          (edgeCapacity e M nSeeds) w w) ⊕ Unit),
        f.size ≤ geo.size + roundSourceCost (Fintype.card A) D M k w C E C' E' e.count
          (PublicPopulation.offsets p).size (PublicPopulation.frame p code).size +
          ((1+siteCapacity e nSites nSeeds)*G*(d+1)^H + (cost e M nSeeds w + 3*edgeCapacity e M nSeeds)) ∧
        ∀ (pack : Pack D P bits K) (bin : pack.layout.Edge → Option A) (positive : pack.layout.Edge → Bool)
          (oldSite : pack.layout.Site ↪ Fin nSites) (slot : pack.layout.Edge ↪ Fin M) (x : σ → Bool)
          (dummy : Fin (edgeCapacity e M nSeeds) → SiteShape e (densePack pack slot) A),
          Ready e p col code seed pack bin positive oldSite slot dummy x →
          let N := densePack pack slot
          let label := CutCircuit.denseBin pack.layout slot bin
          let rows := CutCircuit.denseRows pack.layout slot
          let pos := positive ∘ (Names.denseSlot pack.layout slot).symm
          let j := blocks N.layout label perm m
          let words := fun a t i => x (guess a t i)
          (f.eval x (.inr ()) = true ↔ Accepted e j words) ∧
          ∀ (lev : ℕ) (hl : lev+1 = d+2*pat.depth)
            (g : Placement (m := m) N label perm (Cube D) (SurfaceHost (Cube D) (lev+1)))
            (placement : PublicPlacement pat S N label perm lev g),
            PlacementReads N label perm enum pat S home g placement oldSite seed.toEmbedding (geo.eval x) →
            ∀ (first : Fin D × Bool) (hist : Counts e N label perm),
            (∀ a t, (hist a).val t = value (words a t)) →
            SegmentReady (pat.nextSites e S) (output e N label perm pos first hist).layout
              (siteRows e N oldSite seed.toEmbedding) (outputRows e N label perm pos first hist rows seed.toEmbedding)
              dummy (g.postSites N label perm e pos hist) (segmentField enum (pat.nextSites e S) hl)
              (postMask N label perm e pos hist) ((f.eval x ∘ Sum.inl) ∘ Sum.inr) ∧
            ∀ i, (f.eval x ∘ Sum.inl) (.inl i) = true ↔
              i ∈ Set.range (outputRows e N label perm pos first hist rows seed.toEmbedding) := by
  obtain ⟨C,E,C',E',prepare⟩ := checked_fields e hm
  obtain ⟨G,H,placed⟩ := uniformOccupiedGeometry_frames enum pat e S
  refine ⟨C,E,C',E',G,H,?_⟩
  intro A _ P bits d hd copies nSites M nSeeds k w σ _ p col code seed perm guess home geo hn hs hc B
  obtain ⟨fields,hf,ef⟩ := prepare nSites M nSeeds k w p col code seed perm guess hn
  obtain ⟨sites,realize,_,hr,er⟩ := placed (A := A) (P := P) (bits := bits) d hd copies nSites M nSeeds w home seed hs hc
  refine ⟨physicalPass geo fields realize,?_,?_⟩
  · rw [pass_size]
    exact Nat.add_le_add (Nat.add_le_add_left hf _) hr
  · intro pack bin positive oldSite slot x dummy ready N label rows pos j words
    obtain ⟨hvalid,hfields⟩ := ef pack bin positive oldSite slot x dummy ready
    constructor
    · rw [pass_guard]
      exact hvalid
    · intro lev hl g pl hgeo first hist hh
      rw [pass_state]
      exact er N label perm lev hl g pl oldSite rows dummy (geo.eval x) hgeo pos first hist
        (fields.eval x ∘ Sum.inl) (hfields first hist hh (sites.eval (geo.eval x)))

end Packing.DirectoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicDirectoryPadding
section
/-! # Concrete virtual sites for the old-band serializer

Each unused successor band row attaches to the source site of its old padded
cable. This is an existing physical site, including when the old row itself
is a hole. Its address is already present in the source-pointer column. A
seed-bank row uses its actual template source.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicDirectory

open Crossing SeedIntervals StaticRows PublicEndpoints PublicEndpoints.Successor Packing DirectoryCircuit
open scoped Classical

variable {D m V E nSeeds : ℕ} {K : Type*} [Field K] [NeZero D] (e : PaidIdentity K D m)
    {P : Type*} {bits : P → ℕ} (pack : Pack D P bits K) (rows : pack.layout.Edge ↪ Fin E)
    (oldDummy : Fin E → pack.layout.Site) {A : Type} [Fintype A] (seed : A ≃ Fin nSeeds)

noncomputable def publicOrdinal (n : ℕ) : Fin n ≃ Fin n :=
  (Fintype.equivFin (Fin n)).trans (finCongr (Fintype.card_fin n))

private theorem publicOrdinal_slot {n : ℕ} (i : Fin n) : publicOrdinal n (Names.rowSlot i) = i :=
  (publicOrdinal n).apply_symm_apply _

/-- Chosen physical dummy site for every reserved successor cable slot. -/
noncomputable def nextDummy (i : Fin (edgeCapacity e E nSeeds)) : SiteShape e (densePack pack rows) A :=
  match (candidateEquiv e E seed).symm (publicOrdinal _ i) with
  | .inl r => .inl ((Names.layout pack.layout rows oldDummy).src (Names.rowSlot r.1))
  | .inr (a,u) => .inr ⟨a,templateSrc e u⟩

omit [NeZero D] [Fintype A] in
/-- The required padding pointer equals the genuine old source-pointer field, without any
test of occupancy or lookup in the expanded successor table. -/
theorem nextDummy_band (oldSite : pack.layout.Site ↪ Fin V) (r : Serializer.Row E D) :
    (siteRows e (densePack pack rows) oldSite seed.toEmbedding (nextDummy e pack rows oldDummy seed
      (Names.rowSlot (bandCandidate e nSeeds r.2.2 r.1 r.2.1)))).val =
      (storedSite pack.layout oldSite rows oldDummy r.1 true).val := by
  rw [← candidateEquiv_old e E seed r]
  simp only [nextDummy,publicOrdinal_slot,Equiv.symm_apply_apply]
  rfl

omit [NeZero D] [Fintype A] in
/-- A word large enough for the multiplied total old width works for every moved
bin and every next profile, including characteristic-dependent paid templates. -/
theorem bin_room {w S : ℕ} (bin : pack.layout.Edge → Option A)
    (total : (∑ c, pack.layout.width c) ≤ S)
    (word : Nat.clog 2 (widthMultiplier e*S+1) ≤ w) (a : A) :
    widthMultiplier e * count pack.layout bin a < 2^w := by
  have bound : count pack.layout bin a ≤ S := by
    rw [count_eq_sum]
    exact (Finset.sum_le_sum fun _ _ => by split <;> omega).trans total
  exact (Nat.lt_succ_of_le (Nat.mul_le_mul_left _ bound)).trans_le
    ((Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide) word))

end Shortening.PublicDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicDirectoryColumns
section
/-! # All fields required by the checked old-cable directory

The width and endpoints of an occupied edge are read from the original raw
array, even for inactive or width-zero cables. Occupancy is its independent
saved flag. Every successor padding pointer reads an existing old source
pointer. The single orientation literal is shared by all rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicDirectory

open Crossing SeedIntervals StaticRows PublicEndpoints PublicPopulation Packing DirectoryCircuit
open ParseBatchSort
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {σ Data : Type*} {E V k w D : ℕ}

/-- Saved wires, numeric bin bits and the shared positive-orientation literal. -/
abbrev Table (σ : Type*) (E k : ℕ) := (σ ⊕ Fin E × Fin k) ⊕ Unit

/-- Attach the true orientation bit after the stable key table. -/
noncomputable def withOrientation [Fintype σ] (keys : Frame σ (σ ⊕ Fin E × Fin k)) : Frame σ (Table σ E k) :=
  (((Frame.initial (id : σ ⊕ Fin E × Fin k → σ ⊕ Fin E × Fin k)).step fun _ : Unit => .const true).withInput).subst keys

/-- All old operands and keys are forwarded and the orientation is a single additional gate. -/
theorem withOrientation_size [Fintype σ] (keys : Frame σ (σ ⊕ Fin E × Fin k)) :
    (withOrientation keys).size ≤ keys.size+1 := by
  have h := Frame.step_size_le (Frame.initial (id : σ ⊕ Fin E × Fin k → σ ⊕ Fin E × Fin k))
    (fun _ : Unit => .const true) 1 (fun _ => le_rfl)
  simpa [withOrientation] using Nat.add_le_add_left h keys.size

/-- Operand wires of the public population contract, using the old raw width column. -/
def populationPins (live : Fin E → σ) (raw : PublicEndpoints.Inputs Data V E w w → σ) :
    Pins (Fin E) (Table σ E k) k w where
  active u := .inl (.inl (live u))
  key u j := .inl (.inr (u,j))
  width u j := .inl (.inl (raw (.inr (u,.inl j))))

/-- Occupancy, signed orientation, source, destination, and padding operands
for the exact old interval directory. -/
def columns (occ : Fin E → σ) (raw : PublicEndpoints.Inputs Data V E w w → σ) : Columns (Table σ E k) E D w where
  occupied u := .inl (.inl (occ u))
  positive _ := .inr ()
  endpoint u s j := .inl (.inl (raw (.inr (u,.inr (s,j)))))
  padding r j := .inl (.inl (raw (.inr (r.1,.inr (true,j)))))

variable {m nSeeds : ℕ} {K : Type*} [Field K] [NeZero D] (e : PaidIdentity K D m)
    {P : Type*} {bits : P → ℕ} (pack : Pack D P bits K) (oldSite : pack.layout.Site ↪ Fin V)
    (rows : pack.layout.Edge ↪ Fin E) (oldDummy : Fin E → pack.layout.Site)
    {A : Type} [Fintype A] (bin : pack.layout.Edge → Option A)
    (seed : A ≃ Fin nSeeds) (code : A ↪ Fin (2^k))

omit [NeZero D] [Fintype A] in
/-- A real raw pointer table and the true numeric-key stage satisfy every
field of the serializer's `Ready` contract. No valid-row assumption is
required on the raw inputs outside their sparse, padded representation. -/
theorem ready_of_keys [Fintype σ] (keys : Frame σ (σ ⊕ Fin E × Fin k)) (live : Fin E → σ)
    (oldWidth : Fin E → Fin w → σ) (occ : Fin E → σ) (raw : PublicEndpoints.Inputs Data V E w w → σ)
    (x : σ → Bool) (saved : ∀ s, keys.eval x (.inl s) = x s)
    (present : ∀ u, x (occ u) = true ↔ u ∈ Set.range rows)
    (pointers : PublicEndpoints.Represents pack.layout oldSite rows oldDummy (x ∘ raw))
    (hist : PublicPopulation.Represents (addressedPins live oldWidth) pack.layout bin rows code (keys.eval x))
    {S : ℕ} (total : (∑ c, pack.layout.width c) ≤ S) (word : Nat.clog 2 (widthMultiplier e*S+1) ≤ w) :
    Ready e (populationPins live raw) (columns occ raw) code seed pack bin (fun _ => true)
      oldSite rows (nextDummy e pack rows oldDummy seed) ((withOrientation keys).eval x) := by
  have left (j : σ ⊕ Fin E × Fin k) : (withOrientation keys).eval x (.inl j) = keys.eval x j := by simp [withOrientation]
  have pass (i : σ) : (withOrientation keys).eval x (.inl (.inl i)) = x i := (left (.inl i)).trans (saved i)
  have hw (c : pack.layout.Edge) : value (fun j => x (raw (.inr (rows c,.inl j)))) = pack.layout.width c :=
    (pointers.widths (rows c)).trans (Names.width_slot pack.layout rows oldDummy c)
  have haddr (u : Fin E) (s : Bool) : value (fun j => x (raw (.inr (u,.inr (s,j))))) =
      (storedSite pack.layout oldSite rows oldDummy u s).val := pointers.addresses u s
  refine ⟨⟨?_,?_,?_,?_⟩,bin_room e pack bin total word,?_,?_,?_,?_,?_⟩
  · intro c
    exact (left _).trans (hist.active c)
  · intro u hu
    exact (left _).trans (hist.absent u hu)
  · intro c a ha
    simpa only [populationPins,addressedPins,Function.comp_def,left] using hist.address c a ha
  · intro c _ _
    simpa only [populationPins,Function.comp_def,pass] using hw c
  · intro c
    simpa only [populationPins,Function.comp_def,pass] using hw c
  · intro u
    simpa only [columns,pass] using present u
  · intro c
    simp [columns,withOrientation,BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval]
  · intro c
    have hs := (haddr (rows c) true).trans
      (congrArg (fun v => (oldSite v).val) (Names.src_slot pack.layout rows oldDummy c))
    have hd := (haddr (rows c) false).trans
      (congrArg (fun v => (oldSite v).val) (Names.dst_slot pack.layout rows oldDummy c))
    simpa only [columns,Function.comp_def,pass] using And.intro hs hd
  · intro r
    simpa only [columns,Function.comp_def,pass,nextDummy_band] using haddr r.1 true

end Shortening.PublicDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicDirectoryStage
section
/-! # Physical pre-cable stage before the checked round serializer

The physical segment labels are selected once by the old endpoint join. Every
selected pack motion uses those same labels. The pre-cable stage retains the
ordinary old table and its independent occupied bits for the interval serializer.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicDirectory

open Cover Cover.Frame Cover.AddressCircuit Epoch Crossing Packing PackMotions Hecke PublicPopulation
open PublicSegments PublicEndpoints DirectoryCircuit StaticRows SeedIntervals
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

/-- Independent old occupancy plus its full raw table, alongside the motion and classified cable fields. -/
abbrev Source (Data T M : Type*) (q l copies V E w : ℕ) :=
  (Fin E ⊕ Raw Data V E w w) ⊕ (Motion M q l copies ⊕ Classified Data T V E w w)

variable {Data T M : Type*} {q l copies V E w : ℕ}

/-- Saved occupancy wire from the prior cable directory, independent of width and charge. -/
def occupied (i : Fin E) : Source Data T M q l copies V E w := .inl (.inl i)

/-- Saved input array supplying all endpoint pointers, widths and hole sites. -/
def oldField (i : PublicEndpoints.Inputs Data V E w w) : Source Data T M q l copies V E w :=
  .inl (.inr (.inr i))

private noncomputable def liftKeys {L R : Type*} [Fintype L] [Fintype R] {rows k : ℕ}
    (keys : Frame R (R ⊕ Fin rows × Fin k)) : Frame (L ⊕ R) ((L ⊕ R) ⊕ Fin rows × Fin k) :=
  ((keys.select Sum.inr).subst (Frame.initial Sum.inr)).withInput

private theorem liftKeys_value {L R : Type*} [Fintype L] [Fintype R] {rows k : ℕ}
    (keys : Frame R (R ⊕ Fin rows × Fin k)) (saved : L → Bool) (y : R → Bool) (u : Fin rows × Fin k) :
    (liftKeys keys).eval (Sum.elim saved y) (.inr u) = keys.eval y (.inr u) := by
  have hr : (Frame.initial (Sum.inr : R → L ⊕ R)).eval (Sum.elim saved y) = y := funext fun _ => by simp
  simp [liftKeys,hr]

variable {D m n : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
    (enum : Fin q ≃ Cube D) [Fintype M] [DecidableEq M]
    (perm : M → Equiv.Perm (Cube D)) (word : M → ProductSample (lattice 1) elliptic (Cube D) n)

omit [NeZero D] in
/-- The stage emits an actual `DirectoryCircuit.Ready` input for the disjoint union.
The original occupied flags are used at all rows, even when their widths are zero.
The room bound is global and independent of the motion, seed, and histogram choices. -/
theorem preCable_frames :
    ∃ C p : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d) (w copies V E : ℕ) {Data : Type*} [Fintype Data]
      (home : Fin E → Fin copies) (field : FieldBit (↥S) (Cube D) (d+2*n+2*n) → Data),
      let Src := Source Data (↥B.types) M q (d+2*n) copies V E w
      let pins := jointPins (V := V) (k := w) (w := w) B enum home field (M := M)
      let r := Nat.clog 2 (Fintype.card B.Bin)
      let k := r+keyWidth q (d+2*n)
      ∃ f : Frame Src (Table Src E k),
        f.size ≤ 1+E*(C*(d+1)^p) + E*r*(2*Fintype.card B.Bin+1)+1 ∧
        (∀ x j, f.eval x (.inl (.inl j)) = x j) ∧
        ∀ {P : Type} {bits : P → ℕ} (input : Fin copies → Pack D P bits K)
          (active : ∀ i, (input i).layout.Edge → Bool)
          (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
          (L : PreparedBins.Labels B input active sites)
          (oldSite : (parallelPacks input).layout.Site ↪ Fin V) (slot : (parallelPacks input).layout.Edge ↪ Fin E)
          (oldDummy : Fin E → (parallelPacks input).layout.Site) {nSeeds : ℕ}
          (seed : ((Cube D → Deck (d+2*n)) × B.Bin) ≃ Fin nSeeds)
          (pick : Fin copies → M) (shift : Fin copies → Cube D → Deck (d+2*n)),
          (∀ c, home (slot c) = c.1) → ∀ (occ : Fin E → Bool) (raw : Raw Data V E w w → Bool)
            (y : Classified Data (↥B.types) V E w w → Bool),
          (∀ u, occ u = true ↔ u ∈ Set.range slot) →
          PublicEndpoints.Represents (parallelPacks input).layout oldSite slot oldDummy (raw ∘ Sum.inr) →
          PhysicalReads B enum (by omega) field input active sites L slot y →
          ∀ sizeBound, (∑ c, (parallelPacks input).layout.width c) ≤ sizeBound →
          Nat.clog 2 (widthMultiplier e*sizeBound+1) ≤ w →
          let run := f.eval (Sum.elim (Sum.elim occ raw) (Sum.elim (motionWires enum pick shift) y))
          Ready e (populationPins (Sum.inr ∘ pins.live) oldField) (columns occupied oldField)
            (addressCode enum (binCode B.Bin)) seed (parallelPacks input)
            (jointTags B perm word input active sites L pick shift) (fun _ => true) oldSite slot
            (nextDummy e (parallelPacks input) slot oldDummy seed) run := by
  obtain ⟨C,p,make⟩ := jointAddress_frames B enum perm word
  refine ⟨C,p,?_⟩
  intro d hd w copies V E Data instData home field Src pins r k
  obtain ⟨keys,hs,saved,rep⟩ := make d hd w copies pins
  let full : Frame Src (Src ⊕ Fin E × Fin k) := liftKeys keys
  refine ⟨withOrientation full,?_,?_,?_⟩
  · apply (withOrientation_size full).trans
    simpa only [full,liftKeys,Frame.withInput_size,Frame.subst_size,Frame.select_size,
      Frame.initial_size,zero_add,Fintype.card_fin] using Nat.add_le_add_right hs 1
  · intro x j
    simp [withOrientation,full,liftKeys]
  · intro P bits input active sites L oldSite slot oldDummy nSeeds seed pick shift owner occ raw y present names phys S₀ total wordFit run
    let z := Sum.elim (motionWires enum pick shift) y
    let left := Sum.elim occ raw
    let x : Src → Bool := Sum.elim left z
    let bin := jointTags B perm word input active sites L pick shift
    have reads := jointReads_of_physical B enum home field input active sites L slot owner y hd phys pick shift
    have hx := rep input active sites L slot pick shift z reads
    have pass (j : Src) : full.eval x (.inl j) = x j := Frame.withInput_eval_inl _ _ _
    have lift (u) : full.eval x (.inr u) = keys.eval z (.inr u) := liftKeys_value keys left z u
    have read (j) : full.eval x (.inl (.inr j)) = keys.eval z (.inl j) := (pass _).trans (saved z j).symm
    have pop : PublicPopulation.Represents (addressedPins (Sum.inr ∘ pins.live) (fun u => Sum.inr ∘ pins.width u))
        (parallelPacks input).layout bin slot (addressCode enum (binCode B.Bin)) (full.eval x) := by
      refine ⟨?_,?_,?_,?_⟩
      · intro c
        exact (read _).trans (hx.active c)
      · intro u hu
        exact (read _).trans (hx.absent u hu)
      · intro c b hb
        simpa only [addressedPins,Function.comp_def,lift] using hx.address c b hb
      · intro c b hb
        simpa only [addressedPins,Function.comp_def,read] using hx.width c b hb
    exact ready_of_keys e (parallelPacks input) oldSite slot oldDummy bin seed (addressCode enum (binCode B.Bin))
      full (Sum.inr ∘ pins.live) (fun u => Sum.inr ∘ pins.width u) occupied oldField x pass present names pop total wordFit

end Shortening.PublicDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicRoundInput
section
/-!
# Shared physical input of the cut directory and the moved site table

The circuit reconstructs the geometric cable labels from the preceding raw
site table. The same per-copy selection drives the numeric cable bins and the
site-placement wires. Only the input occupancy flags are carried separately,
so zero-width live edges remain distinguishable from reserved holes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRoundInput

open Cover Cover.Frame Cover.AddressCircuit Epoch Crossing Hecke Packing PackMotions PreparedBins
open PublicSegments PublicPopulation PublicRelative Framed PublicDirectory
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

/-- Raw pack input, with its saved occupation flags and selected motion bank. -/
abbrev Inputs (Data M : Type*) (q l copies V E w : ℕ) :=
  (Fin E ⊕ Raw Data V E w w) ⊕ Motion M q l copies

variable {Data M T : Type*} [Fintype Data] [Fintype M] [Fintype T] {q l copies V E w : ℕ}

private noncomputable def cableInput (g : Frame (Raw Data V E w w) (Classified Data T V E w w)) :
    Frame (Inputs Data M q l copies V E w) (Source Data T M q l copies V E w) :=
  let old := Frame.initial (Sum.inl ∘ Sum.inr)
  parallelFrame (Frame.initial Sum.inl) (parallelFrame (Frame.initial Sum.inr) (g.subst old))

private theorem cableInput_eval (g : Frame (Raw Data V E w w) (Classified Data T V E w w))
    (occ : Fin E → Bool) (raw : Raw Data V E w w → Bool) (motion : Motion M q l copies → Bool) :
    (cableInput g).eval (Sum.elim (Sum.elim occ raw) motion) = Sum.elim (Sum.elim occ raw) (Sum.elim motion (g.eval raw)) := by
  have read : (Frame.initial (Sum.inl ∘ Sum.inr : Raw Data V E w w → Inputs Data M q l copies V E w)).eval
      (Sum.elim (Sum.elim occ raw) motion) = raw := funext fun _ => by simp
  funext j
  rcases j with j | (j | j) <;> simp [cableInput,Frame.subst_eval,read]

variable {D n m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
variable (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
variable {Candidates : Type} [Fintype Candidates] [DecidableEq Candidates]
variable (index : Candidates ≃ PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)

/-- Read the two site-table operands directly from a shared classified source.
The numeric directory, the candidate bank, and the site mover can all consume
the same set of geometric labels. -/
private def sharedSitePin : PreInput M Data q l copies V E w w → Source Data T M q l copies V E w :=
  Sum.elim (Sum.inr ∘ Sum.inl) (Sum.inl ∘ Sum.inr)

set_option maxHeartbeats 1800000 in
/-- Assemble the numeric cut inputs and site-mover inputs for any already
reconstructed set of geometric labels. In particular, the selector can reuse
the very same labels that were used to score all candidate motions. -/
theorem ready_from_classified_frames :
    ∃ C c : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d) (Data : Type*) [Fintype Data] (V E w copies seeds : ℕ)
      (home : Fin E → Fin copies) (field : FieldBit (↥S) (Cube D) (d+2*n+2*n) → Data)
      (seed : ((Cube D → Deck (d+2*n)) × B.Bin) ≃ Fin seeds),
      let pat := sitePattern (n := n) B
      let Src := Source Data (↥B.types) Candidates q (d+2*n) copies V E w
      let pins := jointPins (V := V) (k := w) (w := w) B enum home field (M := Candidates)
      let r := Nat.clog 2 (Fintype.card B.Bin)
      let k := r+keyWidth q (d+2*n)
      let code := Framed.seedCode (fun t : B.types => t.val.radius) B.chart n
      ∃ f : Frame Src (Table Src E k ⊕ BatchPorts q pat S d copies V seeds),
        f.size ≤ (1+E*(C*(d+1)^c)+E*r*(2*Fintype.card B.Bin+1)+1) +
          seeds*(pat.bins+90*q*(d+2*n+1)) ∧
        ∀ {P : Type} {bits : P → ℕ} (input : Fin copies → Pack D P bits K)
          (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
          (active : ∀ i, (input i).layout.Edge → Bool) (L : Labels B input active sites)
          (oldSite : (parallelPacks input).layout.Site ↪ Fin V) (slot : (parallelPacks input).layout.Edge ↪ Fin E)
          (dummy : Fin E → (parallelPacks input).layout.Site) (occ : Fin E → Bool) (raw : Raw Data V E w w → Bool)
          (y : Classified Data (↥B.types) V E w w → Bool),
          (∀ z, home (slot z) = z.1) → (∀ i, occ i = true ↔ i ∈ Set.range slot) →
          PublicEndpoints.Represents (parallelPacks input).layout oldSite slot dummy (raw ∘ Sum.inr) →
          PhysicalReads B enum (by omega) field input active sites L slot y →
          ∀ (pick : Fin copies → Candidates) (shift : Fin copies → Cube D → Deck (d+2*n)) (sizeBound : ℕ),
            (∑ z, (parallelPacks input).layout.width z) ≤ sizeBound →
            Nat.clog 2 (DirectoryCircuit.widthMultiplier e*sizeBound+1) ≤ w →
            let motion := motionWires enum pick shift
            let run := f.eval (Sum.elim (Sum.elim occ raw) (Sum.elim motion y))
            let bin := jointTags B (fun j => (index j).1) (fun j => (index j).2) input active sites L pick shift
            DirectoryCircuit.Ready e (populationPins (Sum.inr ∘ pins.live) oldField)
              (columns occupied oldField) (addressCode enum (binCode B.Bin)) seed (parallelPacks input)
              bin (fun _ => true) oldSite slot (nextDummy e (parallelPacks input) slot dummy seed) (run ∘ Sum.inl) ∧
            run ∘ Sum.inr = preFields enum pat (candidateIndex B index) field seed code Prod.fst (Sum.elim motion raw) := by
  obtain ⟨C,c,make⟩ := preCable_frames e B enum (fun j => (index j).1) (fun j => (index j).2)
  refine ⟨C,c,?_⟩
  intro d hd Data inst V E w copies seeds home field seed pat Src pins r k code
  obtain ⟨num,ns,_,nr⟩ := make d hd w copies V E home field
  obtain ⟨geo,gs,geoRead⟩ := preBatchPorts_frames enum pat d copies V E w w (candidateIndex B index) field seed code Prod.fst
  let tap : Frame Src (PreInput Candidates Data q (d+2*pat.depth) copies V E w w) := Frame.initial sharedSitePin
  let out := parallelFrame num (geo.subst tap)
  refine ⟨out,?_,?_⟩
  · have size := (Frame.subst_size geo tap).trans (Nat.zero_add geo.size)
    exact (parallelFrame_size num (geo.subst tap)).le.trans (Nat.add_le_add ns (size.le.trans gs))
  · intro P bits input sites active L oldSite slot dummy occ raw y owner present names read pick shift bound total room motion run bin
    let x : Src → Bool := Sum.elim (Sum.elim occ raw) (Sum.elim motion y)
    have left : run ∘ Sum.inl = num.eval x := funext fun j => parallelFrame_eval_inl _ _ _ j
    have ports : tap.eval x = Sum.elim motion raw := by
      funext j
      exact (Frame.initial_eval sharedSitePin x j).trans (by cases j <;> rfl)
    refine ⟨left.symm ▸ nr input active sites L oldSite slot dummy seed pick shift owner occ raw y present
      names read bound total room,?_⟩
    funext j
    exact (parallelFrame_eval_inr num (geo.subst tap) x j).trans ((Frame.subst_eval geo tap x j).trans
      ((congrFun (congrArg geo.eval ports) j).trans (congrFun (geoRead _) j)))

set_option maxHeartbeats 1800000 in
/-- A single producer for `DirectoryCircuit.checked_fields` and
`PublicRelative.chargedGeometry_frames_of_reads`. The labels shared between the
cable and site outputs are recovered before any whole-pack motion is chosen. -/
theorem ready_frames :
    ∃ cut A a C c : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d), cut ≤ d+2*n+2*n →
    ∀ (Data : Type*) [Fintype Data] (V E w copies seeds : ℕ), V ≤ 2^w →
      ∀ (home : Fin E → Fin copies) (field : FieldBit (↥S) (Cube D) (d+2*n+2*n) → Data)
        (seed : ((Cube D → Deck (d+2*n)) × B.Bin) ≃ Fin seeds),
      let pat := sitePattern (n := n) B
      let Src := Source Data (↥B.types) Candidates q (d+2*n) copies V E w
      let pins := jointPins (V := V) (k := w) (w := w) B enum home field (M := Candidates)
      let r := Nat.clog 2 (Fintype.card B.Bin)
      let k := r+keyWidth q (d+2*n)
      let code := Framed.seedCode (fun t : B.types => t.val.radius) B.chart n
      ∃ f : Frame (Inputs Data Candidates q (d+2*n) copies V E w)
        (Table Src E k ⊕ BatchPorts q pat S d copies V seeds),
        f.size ≤ (300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+w+Fintype.card Data+1)^3 +
          (1+E*(A*(d+2*n+2*n+1)^a+2*Fintype.card B.types+3))) +
          (1+E*(C*(d+1)^c)+E*r*(2*Fintype.card B.Bin+1)+1) +
          seeds*(pat.bins+90*q*(d+2*n+1)) ∧
        ∀ {P : Type} {bits : P → ℕ} (input : Fin copies → Pack D P bits K)
          (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
          (valid : ∀ i v, relativeAt _ (by omega) (sites i v) ∈ S)
          (charged : ∀ i, (input i).layout.Edge → Bool)
          (oldSite : (parallelPacks input).layout.Site ↪ Fin V) (slot : (parallelPacks input).layout.Edge ↪ Fin E)
          (dummy : Fin E → (parallelPacks input).layout.Site) (occ : Fin E → Bool) (raw : Raw Data V E w w → Bool),
          (∀ z, home (slot z) = z.1) → (∀ i, occ i = true ↔ i ∈ Set.range slot) →
          PublicEndpoints.Represents (parallelPacks input).layout oldSite slot dummy (raw ∘ Sum.inr) →
          (∀ (v : (parallelPacks input).layout.Site) j, raw (.inr (.inl (oldSite v,field j))) =
            siteAtBits (by omega) (sites v.1 v.2) (valid _ _) j) →
          (∀ z : (parallelPacks input).layout.Edge, raw (.inl (slot z)) = charged z.1 z.2) →
          (∀ i z, charged i z = true → dist (sites i ((input i).layout.src z)) (sites i ((input i).layout.dst z)) ≤ 2*h) →
          let active := positiveMask input sites charged
          ∃ L : Labels B input active sites, ∀ (pick : Fin copies → Candidates)
            (shift : Fin copies → Cube D → Deck (d+2*n)) (sizeBound : ℕ),
            (∑ z, (parallelPacks input).layout.width z) ≤ sizeBound →
            Nat.clog 2 (DirectoryCircuit.widthMultiplier e*sizeBound+1) ≤ w →
            let motion := motionWires enum pick shift
            let run := f.eval (Sum.elim (Sum.elim occ raw) motion)
            let bin := jointTags B (fun j => (index j).1) (fun j => (index j).2) input active sites L pick shift
            DirectoryCircuit.Ready e (populationPins (Sum.inr ∘ pins.live) oldField)
              (columns occupied oldField) (addressCode enum (binCode B.Bin)) seed (parallelPacks input)
              bin (fun _ => true) oldSite slot (nextDummy e (parallelPacks input) slot dummy seed) (run ∘ Sum.inl) ∧
            run ∘ Sum.inr = preFields enum pat (candidateIndex B index) field seed code Prod.fst (Sum.elim motion raw) := by
  obtain ⟨cut,A,a,reader⟩ := reconstruct_frames B enum
  obtain ⟨C,c,make⟩ := ready_from_classified_frames e B enum index
  refine ⟨cut,A,a,C,c,?_⟩
  intro d hd hcut Data inst V E w copies seeds fit home field seed pat Src pins r k code
  obtain ⟨g,gs,gr⟩ := reader _ (by omega) hcut Data V E w w fit field
  obtain ⟨both,bs,ready⟩ := make d hd Data V E w copies seeds home field seed
  let out := both.subst (cableInput g)
  refine ⟨out,?_,?_⟩
  · rw [show out = both.subst (cableInput g) from rfl,Frame.subst_size]
    simp only [cableInput,parallelFrame_size,Frame.subst_size,Frame.initial_size,zero_add]
    simpa only [Nat.add_assoc] using Nat.add_le_add gs bs
  · intro P bits input sites valid charged oldSite slot dummy occ raw owner present names payload mask short active
    obtain ⟨L,read⟩ := gr input sites valid charged oldSite slot dummy raw names payload mask short
    refine ⟨L,?_⟩
    intro pick shift bound total room motion run bin
    have ok := ready input sites active L oldSite slot dummy occ raw (g.eval raw) owner present names read
      pick shift bound total room
    have eq : run = both.eval (Sum.elim (Sum.elim occ raw) (Sum.elim motion (g.eval raw))) := by
      funext j
      simp [run,out,Frame.subst_eval,cableInput_eval]
    exact eq.symm ▸ ok

end Shortening.PublicRoundInput

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedRoundCost
section
/-! # Uniform sparse cost of the complete checked successor

The population, exclusive offsets and all inverse-seed reads run sorting networks on
rectangles of real rows and bins. Their gate bounds and the fixed paid template costs
are linear in the site, cable and seed counts together, up to a polynomial in the
address and count widths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DirectoryCircuit

open Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.PublicEndpoints.Successor
open Crossing BankCircuit

private theorem power_le {x l p j : ℕ} (hx : x ≤ l) (hl : 1 ≤ l) (hj : j ≤ p) :
    x^j ≤ l^p := (Nat.pow_le_pow_left hx _).trans (Nat.pow_le_pow_right hl hj)

private theorem offset_lanes (b k w : ℕ) :
    (k+w)*3 + ((w+b)+1+k) + b^2*(24*((w+b)+1+k)+1) + w*(60*k+40*w+63) +
      b^2*(24*(w+b)+1) ≤ 200*(b+k+w+1)^3 := by ring_nf; omega

theorem padding (m : ℕ) : 2^(Nat.clog 2 m) ≤ 2*(m+1) := by
  by_cases hm : m = 0
  · simp [hm]
  · exact (TeamSorting.padding_lt_twice (Nat.pos_of_ne_zero hm)).le.trans (by omega)

private theorem counts_costs {σ : Type*} {A : Type} [Fintype σ] [Fintype A] {M k w l s : ℕ}
    (p : PublicPopulation.Pins (Fin M) σ k w) (code : A ↪ Fin (2^k))
    (hl : 1 ≤ l) (hs : 3 ≤ s) (words : Nat.clog 2 (Fintype.card A+M)+k+w+1 ≤ l) :
    let Q := Fintype.card A+M+1
    (PublicPopulation.offsets p).size ≤ 1+400*Q*l^s ∧
      (PublicPopulation.frame p code).size ≤ 400*Q*l^s ∧
      2*Q*PublicPopulation.laneCost (Nat.clog 2 (Fintype.card A+M)) k w ≤ 400*Q*l^s := by
  intro Q
  let b := Nat.clog 2 M
  have hb : b ≤ Nat.clog 2 (Fintype.card A+M) := Nat.clog_mono_right _ (Nat.le_add_left _ _)
  have h3 := power_le (show b+k+w+1 ≤ l by omega) hl hs
  have hq : 2^b ≤ 2*Q := (padding M).trans (by dsimp [Q]; omega)
  have h : (PublicPopulation.offsets p).size ≤ 1 + 2*Q*(200*l^s) :=
    (PublicPopulation.offsets_size p).trans (Nat.add_le_add_left
      (Nat.mul_le_mul hq ((offset_lanes _ _ _).trans (Nat.mul_le_mul_left 200 h3))) 1)
  have hc := (PublicPopulation.laneCost_le (Nat.clog 2 (Fintype.card A+M)) k w).trans
    (Nat.mul_le_mul_left 200 (power_le words hl hs))
  have sort : 2*Q*PublicPopulation.laneCost (Nat.clog 2 (Fintype.card A+M)) k w ≤ 400*Q*l^s :=
    (Nat.mul_le_mul_left _ hc).trans_eq (by ring)
  have hp := PublicPopulation.frame_size p code
  simp only [Fintype.card_fin,Nat.add_comm M (Fintype.card A)] at hp
  exact ⟨h.trans_eq (by ring), hp.trans sort, sort⟩

private theorem guard_cost (t w l p : ℕ) (hl : 1 ≤ l) (hw : w+Nat.clog 2 (t+1)+1 ≤ l) (hp : 2 ≤ p) :
    guardBudget t w ≤ ((t+1)+(2*t+1)*100+33)*l^p := by
  let W := w+Nat.clog 2 (t+1)
  have h1 : W ≤ l^p := by simpa only [pow_one] using power_le (j := 1) (show W ≤ l from by omega) hl (show 1 ≤ p from by omega)
  have h2 := power_le (show W+1 ≤ l from hw) hl hp
  have hpos := Nat.one_le_pow p l hl
  change (t+1)*W + (2*t+1)*(100*(W+1)^2) + (30*W+3) ≤ _
  nlinarith only [Nat.mul_le_mul_left (t+1) h1, Nat.mul_le_mul_left ((2*t+1)*100) h2,
    h1,hpos]

/-- Concrete single-round estimate, with constants before the variable level, seed and port
types. The incoming site batch is charged separately and can be shared across all outputs. -/
theorem round_cost_polylog {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
    (C E C' E' G H : ℕ) :
    ∃ F s : ℕ, ∀ {A : Type} {σ : Type*} [Fintype A] [Fintype σ] (M V k w d l : ℕ)
      (p : PublicPopulation.Pins (Fin M) σ k w) (code : A ↪ Fin (2^k)), 1 ≤ l → d+1 ≤ l →
      Nat.clog 2 (Fintype.card A+M)+k+w+1 ≤ l → w+Nat.clog 2 (e.count+1)+1 ≤ l →
      let a := Fintype.card A
      roundSourceCost a D M k w C E C' E' e.count (PublicPopulation.offsets p).size (PublicPopulation.frame p code).size +
        ((1+siteCapacity e V a)*G*(d+1)^H + (cost e M a w + 3*edgeCapacity e M a)) ≤ (V+M+a+1)*F*l^s := by
  let s := max (max E E') (max H 3)
  let b := Fintype.card (Band D)
  let f := Fintype.card (Band D × Bool)
  let v := Fintype.card (TemplateSite e)
  let z := Fintype.card (TemplateEdge e)
  let ops := ∑ u : TemplateEdge e, BankCircuit.nodeBudget e u
  let guard := (e.count+1)+(2*e.count+1)*100+33
  let scatter := 400+2+C+1+PoolCircuit.endpointNodes D*100+1+f*400
  let src := 401+scatter+b*48+1+b*3300+(1+D*400)+(400+2+C')+(1+guard)+3
  let geom := (2+v)*G + (3+(2*D+1)*3*(2*StaticTerminalCircuit.nodeBudget e*100+256)+4*ops*100) +
    3*(3*(2*D+1)+z)
  refine ⟨src+geom,s,?_⟩
  intro A σ _ _ M V k w d l pins code hl hd hw hg a
  let N := V+M+a+1
  let L := l^s
  have hN : 1 ≤ N := by dsimp [N]; omega
  have hL : 1 ≤ L := Nat.one_le_pow s l hl
  have ha : a ≤ N := by dsimp [N]; omega
  have hM : M ≤ N := by dsimp [N]; omega
  have hV : V ≤ N := by dsimp [N]; omega
  have hab : a+M+1 ≤ N := by dsimp [N]; omega
  have h3 : 3 ≤ s := by dsimp [s]; omega
  have hw' : w+1 ≤ l := by omega
  have h₁ : w ≤ L := by simpa only [pow_one] using power_le (j := 1) (show w ≤ l from by omega) hl (show 1 ≤ s from by omega)
  have h₂ : (w+1)^2 ≤ L := power_le hw' hl (by omega)
  have hE : (w+1)^E ≤ L := power_le hw' hl (by dsimp [s]; omega)
  have hE' : (w+1)^E' ≤ L := power_le hw' hl (by dsimp [s]; omega)
  have hH : (d+1)^H ≤ L := power_le hd hl (by dsimp [s]; omega)
  obtain ⟨offset,pop,sort⟩ := counts_costs pins code hl h3 hw
  have hq : 400*(a+M+1)*L ≤ 400*N*L := Nat.mul_le_mul_right L (Nat.mul_le_mul_left 400 hab)
  have ho : (PublicPopulation.offsets pins).size ≤ 401*N*L :=
    (offset.trans (Nat.add_le_add_left hq 1)).trans (by nlinarith only [Nat.mul_pos hN hL])
  have hpop := pop.trans hq
  have hsort := sort.trans hq
  have one : 1 ≤ N*L := Nat.mul_pos hN hL
  have Aprod (t : ℕ) {x : ℕ} (hx : x ≤ L) : a*(t*x) ≤ N*(t*L) :=
    Nat.mul_le_mul ha (Nat.mul_le_mul_left t hx)
  have Mprod (t : ℕ) {x : ℕ} (hx : x ≤ L) : M*t*x ≤ N*t*L :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ hM) hx
  have hsc : PoolCircuit.scatterCost a M D C E k w ≤ scatter*N*L := by
    unfold PoolCircuit.scatterCost
    dsimp only [scatter,f]
    nlinarith only [hsort, one, Aprod C hE, Aprod (PoolCircuit.endpointNodes D*100) h₂,
      Nat.mul_le_mul_left (Fintype.card (Band D × Bool)) hsort]
  have hg' := guard_cost e.count w l s hl hg (by omega)
  have hguard : a*guardBudget e.count w ≤ N*(guard*L) := Nat.mul_le_mul ha hg'
  have haL : a ≤ N*L := ha.trans (Nat.le_mul_of_pos_right _ hL)
  have hs : roundSourceCost a D M k w C E C' E' e.count (PublicPopulation.offsets pins).size
      (PublicPopulation.frame pins code).size ≤ src*N*L := by
    unfold roundSourceCost
    dsimp only [src,b]
    nlinarith only [ho,hsc,Mprod (Fintype.card (Band D)*48) h₁,one,
      Mprod (Fintype.card (Band D)*3300) h₂,Nat.mul_le_mul_left D hsort,hpop,Aprod C' hE',hguard,haL]
  have hsite : 1+siteCapacity e V a ≤ (2+v)*N := by
    change 1+(V+a*v) ≤ _
    nlinarith only [hN,hV,Nat.mul_le_mul_right v ha]
  have hgeo := Nat.mul_le_mul (Nat.mul_le_mul_right G hsite) hH
  have hterm : 1+3*w ≤ 4*L := by omega
  have hnodes : 2*StaticTerminalCircuit.nodeBudget e*(100*(w+1)^2)+64*(1+3*w) ≤
      (2*StaticTerminalCircuit.nodeBudget e*100+256)*L := by
    nlinarith only [Nat.mul_le_mul_left (2*StaticTerminalCircuit.nodeBudget e*100) h₂,hterm]
  have htcost := Nat.mul_le_mul (Nat.mul_le_mul_right 3 (Nat.mul_le_mul_right (2*D+1) hM)) hnodes
  have hcost : cost e M a w ≤ (3+(2*D+1)*3*(2*StaticTerminalCircuit.nodeBudget e*100+256)+4*ops*100)*N*L := by
    change 3 + M*(2*D+1)*3*(2*StaticTerminalCircuit.nodeBudget e*(100*(w+1)^2)+64*(1+3*w)) +
      a*(4*ops*(100*(w+1)^2)) ≤ _
    nlinarith only [one,htcost,Aprod (4*ops*100) h₂]
  have hedge : edgeCapacity e M a ≤ (3*(2*D+1)+z)*N := by
    rw [edgeCapacity_eq]
    change 3*(2*D+1)*M+z*a ≤ _
    nlinarith only [Nat.mul_le_mul_left (3*(2*D+1)) hM,Nat.mul_le_mul_left z ha]
  have heL := hedge.trans (Nat.le_mul_of_pos_right _ hL)
  change _ ≤ N*(src+geom)*L
  dsimp only [geom]
  nlinarith only [hs,hgeo,hcost,heL]

end Packing.DirectoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicDenseSiteReads
section
/-!
# The site preparation reads for the actual stable-order allocator

Sorting cable numbers changes neither a child site's pack, nor its point.
The same canonical motion and seed table therefore give its full physical
placement contract at the input of the checked dense-order successor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Cover Cover.Frame Cover.AddressCircuit Hecke Epoch Catalog Framed Crossing CombiningStep Packing PackMotions
open PreparedBins PublicSegments BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

/-- Select a stored field at an equal circuit depth. This transports just its
wire name, so the same field is read for every branch of the physical stage. -/
def fieldAtLevel {Site I Data : Type*} {a b : ℕ} (h : a=b) (f : FieldBit Site I a → Data) :
    FieldBit Site I b → Data := h ▸ f

/-- The serialized predecessor table supplies the two raw-site obligations
of both the dense site mover and the classifier, even when the physical
depth and the circuit depth are expressed differently. -/
theorem SegmentReady.fields_atLevel {D V E w lev z : ℕ} {S : Finset (HyperbolicHost (Cube D))}
    {Data P : Type*} {bits : P → ℕ} {N : Network D P bits} {site : N.Site ↪ Fin V} {row : N.Edge ↪ Fin E}
    {dummy : Fin E → N.Site} {pos : N.Site → SurfaceHost (Cube D) (lev+1)}
    {field : FieldBit (↥S) (Cube D) (lev+1) → Data} {mask : N.Edge → Bool} {x : Raw Data V E w w → Bool}
    (ready : SegmentReady S N site row dummy pos field mask x) (level : lev+1=z) :
    ∃ valid : ∀ v, relativeAt z (by omega) (levelCast level (pos v)) ∈ S,
      ∀ v j, x (.inr (.inl (site v,fieldAtLevel level field j))) =
        siteAtBits (by omega) (levelCast level (pos v)) (valid v) j := by
  cases level
  exact ⟨ready.valid,ready.payload⟩

variable {D n t m q copies d lev V E k w seeds : ℕ} [NeZero D]
    {P : Type} {bits : P → ℕ} {K : Type*}
    {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
    (child : Fin copies → PlacedPack D P bits K (Cube D) (lev+2*n)) (s : Stage t B.Bin lev child)
    (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) (lev+1) n)
    (sitesMem : ∀ i v, relative (lev+2*n) ((child i).site v) ∈ S)
    (hold : s.placed.old = movedOld (fun i => (child i).pack) ω (childSites child))
    (hchart : s.placed.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart)
    (hproject : s.placed.project = fun a => tileProject a.1)

private theorem dense_lift (v : s.input.layout.Site) :
    productProjection (lev+2*n+1) ((B.densePublicPlacement child s ω sitesMem hold hchart hproject).oldLift v) =
      (child v.1).site v.2 :=
  (Classical.choose_spec (exists_catalog_site_lifts (lev+2*n) S ((child v.1).site) (sitesMem v.1))).1 v.2

private theorem projLevel {I : Type} {a b : ℕ} (h : a=b) (x : HyperbolicHost I) :
    productProjection b x = levelCast h (productProjection a x) := by cases h; rfl

/-- Identify the physical seed table with the circuit seed table, whose
level expression may be written differently. -/
def seedLevel {D a b : ℕ} {A : Type} (level : a=b) :
    ((Cube D → Deck a) × A) ≃ ((Cube D → Deck b) × A) := level ▸ Equiv.refl _

private theorem seedLevel_tile {D a b : ℕ} {A : Type} (level : a=b) (s : (Cube D → Deck a) × A) (i : Cube D) :
    (seedLevel level s).1 i = deckCast level (s.1 i) := by cases level; rfl

private theorem seedLevel_bin {D a b : ℕ} {A : Type} (level : a=b) (s : (Cube D → Deck a) × A) :
    (seedLevel level s).2 = s.2 := by cases level; rfl

private theorem deckCast_rep {a b : ℕ} (h : a=b) (x : Deck a) : deckCast h x = (x.out : Deck b) := by
  cases h
  exact (QuotientGroup.out_eq' x).symm

set_option maxHeartbeats 1800000 in
/-- The raw site fields of the actual children and their shared selected
motions realize the stable-order placement, including every empty seed and
without constraining the payload of unused site IDs. -/
theorem dense_preFields_reads (enum : Fin q ≃ Cube D)
    (index : Fin m ≃ PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)
    (hd : 1 ≤ d) (level : lev+1 = d+2*n) (home : Fin V → Fin copies) (old : s.input.layout.Site ↪ Fin V)
    (owner : ∀ v, home (old v) = v.1) (seed : ((Cube D → Deck (d+2*n)) × B.Bin) ≃ Fin seeds)
    {Data : Type*} (field : FieldBit (↥S) (Cube D) (d+2*n+2*n) → Data) (raw : Raw Data V E k w → Bool)
    (valid : ∀ v : s.input.layout.Site, relativeAt (d+2*n+2*n) (by omega)
      (levelCast (by omega) ((child v.1).site v.2)) ∈ S)
    (payload : ∀ (v : s.input.layout.Site) j, raw (.inr (.inl (old v,field j))) =
      siteAtBits (by omega) (levelCast (by omega) ((child v.1).site v.2)) (valid v) j) :
    let pat := sitePattern (n := n) B
    let physicalSeed := (seedLevel level).trans seed
    let radius := fun t : B.types => t.val.radius
    let pub := B.densePublicPlacement child s ω sitesMem hold hchart hproject
    let x := Sum.elim (motionWires enum (fun i => sampledChoice index (ω i))
      (fun i j => deckCast level ((ω i).2.2 j))) raw
    PlacementReads s.input s.label s.perm enum pat S home s.placed pub old physicalSeed.toEmbedding
      (preFields enum pat (candidateIndex B index) field seed (seedCode radius B.chart n) Prod.fst x) := by
  intro pat physicalSeed radius pub x
  let castSeed := seedLevel (D := D) (A := B.Bin) level
  let oldLevel : lev+2*n+1 = d+2*n+2*n := by omega
  have proj (v : s.input.layout.Site) : productProjection (d+2*n+2*n) (pub.oldLift v) =
      levelCast oldLevel ((child v.1).site v.2) := by
    rw [projLevel oldLevel,dense_lift B child s ω sitesMem hold hchart hproject]
  let code := fun a : (Cube D → Deck (lev+1)) × B.Bin => seedCode radius B.chart n (castSeed a)
  let tile := fun a : (Cube D → Deck (lev+1)) × B.Bin => (castSeed a).1
  have site := preFields_reads enum pat s.input s.label s.perm home s.placed pub old physicalSeed
    (candidateIndex B index) field (fun i => sampledChoice index (ω i)) (fun i j => deckCast level ((ω i).2.2 j))
    code tile raw (by change 0 < d+2*n+2*n; omega)
    (fun v => levelCast oldLevel ((child v.1).site v.2)) valid proj payload
    (fun v => by rw [owner]; exact congrArg (publicMoveCode radius B.chart n) (index.apply_symm_apply _))
    (fun v i => by rw [owner]; exact deckCast_rep level ((ω v.1).2.2 i))
    (fun a => congrArg (Fintype.equivFin _) (seedLevel_bin level a))
    (fun a i => (seedLevel_tile level a i).trans (deckCast_rep level (a.1 i)))
  have eq : preFields enum pat (candidateIndex B index) field physicalSeed code tile x =
      preFields enum pat (candidateIndex B index) field seed (seedCode radius B.chart n) Prod.fst x := by
    funext j
    rcases j with ⟨a,b|b⟩ | ⟨a,b|⟨c,b⟩⟩ | ⟨i,j⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · change seedBits enum pat physicalSeed code tile i j = seedBits enum pat seed (seedCode radius B.chart n) Prod.fst i j
      have selected : castSeed (physicalSeed.symm i) = seed.symm i := castSeed.apply_symm_apply _
      rcases j with b | ⟨i,j⟩
      · change decide (b=seedCode radius B.chart n (castSeed (physicalSeed.symm _))) = _
        rw [selected]; rfl
      · change deckWires _ ((castSeed (physicalSeed.symm _)).1 (enum i)) j = _
        rw [selected]; rfl
  exact eq ▸ site

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicPackFrontWires
section
/-!
# Shared data wires for the physical pack selector

The original occupied directory, merged endpoint table and classified rows
are saved at their production gates. Motion decoding consumes the same
classification outputs and each component is built once.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open PublicSegments PublicParallel Cover Cover.AddressCircuit Epoch PreparedBins Crossing Packing
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

variable {X S R Y Z : Type*} [Fintype X] [Fintype S] [Fintype R] [Fintype Y] [Fintype Z]

/-- Combine a saved/raw source, its classification, and the motion decoded
from that classification. The saved and classified outputs are direct taps. -/
noncomputable def frontWires (merge : Frame X (S ⊕ R)) (classify : Frame R Y) (motion : Frame Y Z) :
    Frame X ((S ⊕ R) ⊕ (Z ⊕ Y)) :=
  let read := (classify.subst (Frame.initial Sum.inr)).withInput
  let move := (motion.subst (Frame.initial Sum.inr)).withInput
  let pins : (S ⊕ R) ⊕ (Z ⊕ Y) → ((S ⊕ R) ⊕ Y) ⊕ Z :=
    Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr))
  ((move.select pins).subst read).subst merge

/-- The front-end gate list contains exactly one copy of each stage. -/
theorem frontWires_size (merge : Frame X (S ⊕ R)) (classify : Frame R Y) (motion : Frame Y Z) :
    (frontWires merge classify motion).size = merge.size + (classify.size+motion.size) := by
  simp [frontWires]

/-- Saving rows and the independent occupied bits preserves every merged
field and feeds the literal classification to the literal motion selector. -/
theorem frontWires_eval (merge : Frame X (S ⊕ R)) (classify : Frame R Y) (motion : Frame Y Z)
    (x : X → Bool) :
    let saved := merge.eval x
    let y := classify.eval (saved ∘ Sum.inr)
    (frontWires merge classify motion).eval x = Sum.elim saved (Sum.elim (motion.eval y) y) := by
  intro saved y
  let classRead := (classify.subst (Frame.initial (Sum.inr : R → S ⊕ R))).withInput
  have hread : (Frame.initial (Sum.inr : R → S ⊕ R)).eval saved = saved ∘ Sum.inr := funext fun _ => by simp
  have cls : classRead.eval saved = Sum.elim saved y := by
    funext v
    cases v <;> simp [classRead,y,hread]
  let moved := (motion.subst (Frame.initial (Sum.inr : Y → (S ⊕ R) ⊕ Y))).withInput
  have hin : (Frame.initial (Sum.inr : Y → (S ⊕ R) ⊕ Y)).eval (Sum.elim saved y) = y := funext fun _ => by simp
  have mo : moved.eval (Sum.elim saved y) = Sum.elim (Sum.elim saved y) (motion.eval y) := by
    funext v
    cases v <;> simp [moved,hin]
  funext v
  simp only [frontWires,Frame.subst_eval,Frame.select_eval]
  change moved.eval (classRead.eval saved)
    ((Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr))) v) = _
  rw [cls,mo]
  rcases v with v | (v|v) <;> rfl

variable {D n d k : ℕ} {Port : Type} {bits : Port → ℕ} {K : Type*}

private theorem cast_ne {I : Type} {a b : ℕ} (h : a=b) (x y : SurfaceHost I a) :
    levelCast h x ≠ levelCast h y ↔ x ≠ y := by cases h; rfl

/-- Classifying the positive part after reindexing the depth selects exactly
the positive-length charged cables of the physical child. -/
theorem positiveMask_childSites (child : Fin k → PlacedPack D Port bits K (Cube D) (d+2*n)) :
    positiveMask (fun i => (child i).pack) (childSites child) (fun i => (child i).charged) =
      fun i => (child i).active := by
  funext i a
  simp only [positiveMask,childSites,PlacedPack.active,cast_ne]

/-- Ownership of each occupied row is read from the corresponding physical
rectangle of the merged directory. -/
theorem parallelName_owner {k E : ℕ} {Edge : Fin k → Type*} (rows : ∀ i, Edge i ↪ Fin E)
    (a : Σ i, Edge i) : (finProdFinEquiv.symm (parallelName rows a)).1 = a.1 := by
  exact congrArg Prod.fst (unflat_flat a.1 (rows a.1 a.2))

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenDenseFitted
section
/-!
# Canonical crossings on the publicly sorted disjoint input

The public allocator sorts the merged input cables by occupied stable rows.
Only the endpoint data and bin tags are transported from the original
cables. The physical placement is rebuilt on the resulting interval
partition, so its hooks refer to precisely the slots selected in that order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Epoch Cover Cover.Frame Framed Adaptive Hecke Packing CombiningStep PackMotions
open BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

namespace CanonicalPlacement

variable {D : ℕ} [NeZero D] {S T P : Type} [Fintype S] [Fintype T]
    {bits : P → ℕ} {K Q : Type*} [PseudoMetricSpace Q] {window : Set (HyperbolicHost (Cube D))}
    {rows : ℕ} (r : S → ℝ) (p : Pack D P bits K) (slot : p.layout.Edge ↪ Fin rows)
    (data : p.layout.Edge → Option (Segment T S window)) (old : p.layout.Site → Q)
    (project : T → HyperbolicHost (Cube D) → Q)

omit [NeZero D] [Fintype S] [Fintype T] in
/-- Relabeling every physical cable transports its two exact endpoint
realizations and true length, before selecting any sorted interval. -/
theorem Realizes.dense (realized : Realizes r p data old project) :
    Realizes r (DirectoryCircuit.densePack p slot) (data ∘ (Names.denseSlot p.layout slot).symm) old project := by
  let ep := Names.denseSlot p.layout slot
  have src (x : p.layout.Edge) : (Names.denseLayout p.layout slot).src (ep x) = p.layout.src x :=
    Names.src_slot p.layout _ _ x
  have dst (x : p.layout.Edge) : (Names.denseLayout p.layout slot).dst (ep x) = p.layout.dst x :=
    Names.dst_slot p.layout _ _ x
  constructor
  · intro c y hc
    obtain ⟨x,rfl⟩ := ep.surjective c
    rw [show (DirectoryCircuit.densePack p slot).layout.src (ep x) = p.layout.src x from src x]
    exact realized.src x y (by change data (ep.symm (ep x)) = some y at hc; rwa [ep.symm_apply_apply] at hc)
  · intro c y hc
    obtain ⟨x,rfl⟩ := ep.surjective c
    rw [show (DirectoryCircuit.densePack p slot).layout.dst (ep x) = p.layout.dst x from dst x]
    exact realized.dst x y (by change data (ep.symm (ep x)) = some y at hc; rwa [ep.symm_apply_apply] at hc)
  · intro c y hc
    obtain ⟨x,rfl⟩ := ep.surjective c
    rw [show (DirectoryCircuit.densePack p slot).layout.src (ep x) = p.layout.src x from src x,
      show (DirectoryCircuit.densePack p slot).layout.dst (ep x) = p.layout.dst x from dst x]
    exact realized.length x y (by change data (ep.symm (ep x)) = some y at hc; rwa [ep.symm_apply_apply] at hc)

end CanonicalPlacement

namespace PreparedBins

variable {D m d n k rows : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
    {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
    (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n))
    (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n)
    (slot : (raw child).layout.Edge ↪ Fin rows)

/-- Carried tags from the actual sampled children, before stable row sorting. -/
noncomputable abbrev publicBin :=
  jointBin (fun i => (child i).pack)
    (B.tag (d := d+1) (n := n) (fun i => (child i).pack) (fun i => (child i).active) L.kind L.lift) ω

/-- Exact type of the installation on the publicly reordered merged pack. -/
abbrev DensePlacement (m : ℕ) := Placement (m := m) (DirectoryCircuit.densePack (raw child) slot)
  (CutCircuit.denseBin (raw child).layout slot (B.publicBin child L ω))
  (CanonicalPlacement.perm (fun t : B.types => t.val.radius) B.chart) (Cube D) (SurfaceHost (Cube D) (d+1))

/-- The physical stage selected by the public motion and the actual stable
input row injection. The permutation ranks the entire merged pack. -/
noncomputable def densePlacedStep (g : B.DensePlacement child L ω slot m) :
    Stage m B.Bin d child where
  rowCount := rows
  slot := slot
  bin := B.publicBin child L ω
  perm := CanonicalPlacement.perm (fun t : B.types => t.val.radius) B.chart
  positive := fun _ => true
  placed := g

omit [Field K] in
set_option maxHeartbeats 1000000 in
/-- At every sufficiently deep quotient and every sampled motion, the
actually sorted interval allocator has a fitted physical placement. Its
endpoint lifts are constructed from its own selected edges. -/
theorem dense_fitted {θ : ℝ} (hh : 0 ≤ h) (hη : η ≤ θ/4) :
    ∃ floor : ℕ, ∀ d ≥ floor, ∀ {n m k rows : ℕ} {P : Type} {bits : P → ℕ}
    (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n))
    (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n)
    (slot : (raw child).layout.Edge ↪ Fin rows), ∃ g : B.DensePlacement child L ω slot m,
      g.old = movedOld (fun i => (child i).pack) ω (childSites child) ∧
      g.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart ∧
      g.project = (fun a => tileProject a.1) ∧
      let s := B.densePlacedStep child L ω slot g
      g.fits s.input s.label s.perm s.orient h θ := by
  obtain ⟨floor,realizes⟩ := parallel_realizes (D := D) (K := K) (S := B.types) (2*h) (by linarith)
  refine ⟨floor,?_⟩
  intro d hd n m k rows P bits child L ω slot
  let input := fun i => (child i).pack
  let active := fun i => (child i).active
  let shape := fun w : Active input active => (L.kind w).val
  let r := fun t : B.types => t.val.radius
  let old := movedOld input ω (childSites child)
  let data := parallelData input active L.kind shape L.lift ω
  let p := raw child
  let ep := Names.denseSlot p.layout slot
  have re := realizes (d+1) (by omega) n k input active L.kind shape L.lift ω r (childSites child)
    (fun _ => rfl) (fun w => mul_le_mul_of_nonneg_left (B.short _ (L.kind w).property) (by norm_num))
    L.src L.dst
  have rd := re.dense r p slot data old tileProject
  have hbin : CanonicalPlacement.bin r B.chart (DirectoryCircuit.densePack p slot) (data ∘ ep.symm) =
      CutCircuit.denseBin p.layout slot (B.publicBin child L ω) :=
    congrArg (fun tag => tag ∘ ep.symm) (parallel_bin input active L.kind shape L.lift ω r B.chart)
  have fitted := CanonicalPlacement.exists_placement (m := m) r B.chart (DirectoryCircuit.densePack p slot)
    (data ∘ ep.symm) old tileProject tileProject_nonexpanding rd
    (fun t => ⟨t.val.positive.le,B.short _ t.property⟩) hη
  rw [hbin] at fitted
  obtain ⟨g,hg,hc,hp,hfit⟩ := fitted
  exact ⟨g,hg,hc,hp,hfit⟩

end PreparedBins
end Shortening

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicStageTrace
section
/-!
# A publicly selected sample produces its own measured stable-order crossing

The labels and sample choices are inputs, as are the public sparse row
IDs. The witness returns the physical geometry for this very tuple. The
joint bin counts, means and old vertex motions are evaluated before
reordering; its output and hooks are the ones selected after reordering.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Crossing Epoch Cover Cover.Frame Hecke Framed Packing PackMotions CombiningStep Filter
open BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical Topology BorderVNP.Epoch.Cube

variable {D : ℕ} [NeZero D] {K : Type*} [Field K] {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η)
variable {k m d n rows : ℕ} {P : Type} {bits : P → ℕ}
    (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n))
    (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n)

/-- The physical (6.2) test for the decoded endpoint labels and the selected
motions, in the exact true finite sample law used by the child count banks. -/
def SampleDeviation (hk : 0 < k) (v : ℝ) : Prop :=
  let input := fun i => (child i).pack
  let active := fun i => (child i).active
  Real.sqrt (Fintype.card (Cube D → Deck (d+1))) * Real.sqrt (binEnergy fun a =>
    SeedIntervals.count (raw child).layout (B.publicBin child L ω) a / k -
    binMean input (B.tag (d := d+1) (n := n) input active L.kind L.lift) (sampleProb (d+1) n) a) ≤
    v * PlacedStep.childMaximum child hk / Real.sqrt k

variable (slot : (raw child).layout.Edge ↪ Fin rows)

/-- The traced actual step for prescribed labels, samples and public cable
rows. Its bin function and all new slot attachments are those of the
canonical installation on the publicly sorted merged network. -/
structure DenseTrace (s : Stage m B.Bin d child) where
  /-- Canonical placement with endpoint lifts for this sorted interval allocation. -/
  geometry : B.DensePlacement child L ω slot m
  /-- The chosen physical network step is exactly the installation from these data. -/
  realizes : s = B.densePlacedStep child L ω slot geometry
  /-- The old sites are the actual selected whole-pack motions. -/
  moved : geometry.old = movedOld (fun i => (child i).pack) ω (childSites child)
  /-- The fixed chart lookup uses the selected relative bins. -/
  chart : geometry.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart
  /-- Every inserted site uses the canonical tile deck projection. -/
  project : geometry.project = fun a => tileProject a.1

omit [Field K] in
set_option maxHeartbeats 1200000 in
/-- Fixed-sample geometry and measured (6.3) inputs for any actual public
row order. Only the measured deviation of the prescribed samples is
required. The shape, wire-width selection and moves never depend on local
field entries. -/
theorem eventually_dense_samples {θ : ℝ} (hh : 0 ≤ h) (hη : η ≤ θ/4) :
    ∀ᶠ n in atTop, ∃ floor : ℕ, ∃ u : ℝ, 0 ≤ u ∧ ∀ d ≥ floor, ∀ {k m rows : ℕ} (hk : 0 < k)
      {P : Type} {bits : P → ℕ} (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n))
      (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
      (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n)
      (slot : (raw child).layout.Edge ↪ Fin rows) (v : ℝ), B.SampleDeviation child L ω hk v →
      ∃ s : Stage m B.Bin d child, Nonempty (B.DenseTrace child L ω slot s) ∧
        Nonempty (Stage.Measurements s hk h θ u v) := by
  obtain ⟨l₂,dense⟩ := B.dense_fitted (K := K) hh hη
  filter_upwards [B.eventually_measured_samples (K := K) hh hη] with n run
  obtain ⟨l₁,u,hu,measured⟩ := run
  refine ⟨max l₁ l₂,u,hu,?_⟩
  intro d hd k m rows hk P bits child L ω slot v dev
  obtain ⟨rawG,old₁,chart₁,proj₁,⟨M⟩⟩ := measured d ((le_max_left ..).trans hd) (m := m) hk child L ω v dev
  obtain ⟨g,old₂,chart₂,proj₂,fit⟩ := dense d ((le_max_right ..).trans hd) (m := m) child L ω slot
  let s := B.densePlacedStep child L ω slot g
  let r := B.placedStep child L ω rawG
  refine ⟨s,⟨⟨g,rfl,old₂,chart₂,proj₂⟩⟩,?_⟩
  exact Stage.measurements_dense s r M rfl rfl (old₂.trans old₁.symm) (chart₂.trans chart₁.symm)
    (proj₂.trans proj₁.symm) fit

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochRoundDenseRecords
section
/-!
# Per-tile records of the publicly sorted dense physical step

The stable sorting of the merged real cable list preserves every moved
vertex record and both incident endpoint records. The dense midpoint
measurements feed the quotient sewing estimate on the selected dense
partition. The output records below are consequently those installed
on that same sorted histogram.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Stage

open BorderVNP.Cover BorderVNP.Crossing BorderVNP.Shortening BorderVNP.Epoch BorderVNP.Shortening.SeedIntervals
open BorderVNP.Shortening.CombiningStep BorderVNP.Packing
open scoped Classical

variable {D m k d d' : ℕ} [NeZero D] {K : Type*} [Field K] {I B P : Type}
    [Fintype I] [Fintype B] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    (s : Stage m B d' child) (e : PaidIdentity K D m) (q : s.Index e)

/-- Prior record counts installed on the dense histogram's retained and new boxes. -/
noncomputable def resultPrior (prior : ∀ i, (child i).pack.layout.Site → ℕ) :
    (s.result e q).pack.layout.Site → ℕ :=
  sewnPrior e s.matched (p := pieces (m := m) s.input s.label s.perm)
    (partition s.input.layout s.label s.perm m) (bundle s.input.layout s.label s.perm m s.orient) q
    (fun v => prior v.1 v.2)

/-- Retained private data and term-table uses for the actual selected dense histogram. -/
noncomputable def resultPayload (payload : ∀ i, (child i).pack.layout.Site → ℕ) :
    (s.result e q).pack.layout.Site → ℕ :=
  sewnPayload e s.matched (p := pieces (m := m) s.input s.label s.perm)
    (partition s.input.layout s.label s.perm m) (bundle s.input.layout s.label s.perm m s.orient) q
    (fun v => payload v.1 v.2)

/-- The dense physical output's actual public or expanded records at a product tile. -/
noncomputable def resultLocalRecords [Fintype P] (expanded : Bool)
    (prior payload : ∀ i, (child i).pack.layout.Site → ℕ) (o : I → Deck (d'+1)) :=
  localRecords (s.result e q).pack.layout expanded (s.resultPrior e q prior) (s.resultPayload e q payload)
    (fun v => productTileName d' ((s.result e q).site v) = o)

/-- The uniform record-factor contract for the public-order normalized physical step. -/
def RecordFactor (C : ℕ) : Prop :=
  ∀ [Fintype P] (q : s.Index e) (ex : Bool) (prior payload : ∀ i, (child i).pack.layout.Site → ℕ) (M : ℕ),
    (∀ i t, localRecords (child i).pack.layout ex (prior i) (payload i)
      (fun v => productTileName d ((child i).site v) = t) ≤ M) →
    ∀ o, 1+s.resultLocalRecords e q ex prior payload o ≤ C*k*(1+M)

end PackedHistoryCircuit.Normalized.Stage

namespace Shortening.PreparedBins

open BorderVNP.Cover BorderVNP.Cover.Frame BorderVNP.Crossing BorderVNP.Epoch BorderVNP.Hecke
open BorderVNP.Packing Framed PackMotions CombiningStep BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (e : PaidIdentity K D m)

/-- For all sufficiently deep outputs, any physically measured stable-order step with the
chosen whole-pack motion satisfies the record certificate on its own installed histograms.
One factor works for all child layouts, row injections, fan-ins and original bit widths. -/
theorem dense_result_localRecords (n : ℕ) (hm : 0 < m) {ν : ℝ} (hh : 0 ≤ h) (hν : 0 ≤ ν) :
    ∃ C : ℕ, ∀ (d : ℕ), 0 < d → ∀ {k : ℕ} (hk : 0 < k) {P : Type} {bits : P → ℕ}
      (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n))
      (s : Stage m B.Bin d child)
      (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n),
      s.placed.old = movedOld (fun i => (child i).pack) ω (childSites child) →
      ∀ {u v : ℝ}, Stage.Measurements s hk h ν u v → s.RecordFactor e C := by
  obtain ⟨C,cap⟩ := physical_quotient_record_cap (I := Cube D) (B := B.Bin) e hm h ν hh hν
  obtain ⟨N,move⟩ := moved_children_localRecords D n
  refine ⟨C*(1+N),?_⟩
  intro d hd k hk P bits child s ω hold u v measured
  cases d with
  | zero => omega
  | succ d =>
    intro _ q ex prior payload M oldCap o
    have moved := move d child ω prior payload ex M oldCap
    have dense (t : Cube D → Deck (d+2)) : localRecords s.input.layout ex
        (fun v => prior v.1 v.2) (fun v => payload v.1 v.2)
        (fun v => productTileName (d+1) (s.placed.old v) = t) ≤ N*k*M := by
      apply (Names.localRecords_denseLayout (raw child).layout s.slot ex (fun v => prior v.1 v.2)
        (fun v => payload v.1 v.2) (fun v => productTileName (d+1) (s.placed.old v) = t)).le.trans
      rw [hold]
      exact moved t
    have out := cap (d+1) s.input s.label s.perm s.orient s.placed measured.fits measured.oldMid
      (fun c a hc => (measured.midpoint c a hc).2) measured.center q ex
      (fun v => prior v.1 v.2) (fun v => payload v.1 v.2) (N*k*M) dense o
    have hbase : 1 ≤ (1+N)*k := by simpa using Nat.mul_le_mul (show 1 ≤ 1+N by omega) hk
    have hinc : N*k ≤ (1+N)*k := Nat.mul_le_mul_right k (by omega)
    calc
      _ ≤ C*(1+N*k*M) := out
      _ ≤ C*((1+N)*k+(1+N)*k*M) := Nat.mul_le_mul_left C (Nat.add_le_add hbase (Nat.mul_le_mul_right M hinc))
      _ = _ := by ring

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenDenseSourceReceipts
section
/-!
# Joint receipt for the actual public sorting and motion selection

For any decoded endpoint labels and any samples certified by the public
deviation test, the same installed sorted network carries the geometric
trace, quantitative row inputs, per-tile record bound and next catalog.
This holds uniformly before its fan-in, wire widths and quotient level
are supplied.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Crossing Epoch Cover Cover.Frame Hecke Framed Packing PackMotions CombiningStep Filter
open BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical Topology BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (e : PaidIdentity K D m)
variable {k d n rows : ℕ} {P : Type} {bits : P → ℕ}
    (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n))
    (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n)
    (slot : (raw child).layout.Edge ↪ Fin rows)

/-- Evidence on one installed network for the exact source labels, Hecke
samples, and stable row names that produced it. -/
structure DenseReceipt (s : Stage m B.Bin d child) (hk : 0 < k) (H ν u v : ℝ) (C : ℕ) where
  /-- Public motion, old positions and canonical chart of this actual step. -/
  trace : B.DenseTrace child L ω slot s
  /-- Its physical row measurements at the common saving scale. -/
  measure : Stage.Measurements s hk H ν u v
  /-- One bound for all predecessor site payloads and all attained profiles. -/
  records : s.RecordFactor e C
  /-- Every actual output, including its midpoint positions, meets the successor catalog. -/
  closure : ∀ q : s.Index e, Catalog.PlacedAt (B.successorSites n e) h (s.result e q)

set_option maxHeartbeats 1400000 in
/-- After the catalog fixes the word cutoff, choose the depth, record and
mean constants once. Every computed sample satisfying (6.2) gives a joint
receipt on the sorted network, without choosing new labels or a new motion. -/
theorem eventually_dense_receipts {H ν θ : ℝ} (hm : 0 < m) (hh : 0 ≤ h) (hH : h ≤ H)
    (ht : 0 ≤ θ) (hθ : θ ≤ ν) (hsafe : θ ≤ 4) (hη : η ≤ θ/4) :
    ∀ᶠ n in atTop, ∃ floor C : ℕ, ∃ u : ℝ, 0 ≤ u ∧ 0 < floor ∧ ∀ d ≥ floor,
      ∀ {k rows : ℕ} (hk : 0 < k) {P : Type} {bits : P → ℕ}
      (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n)),
      (∀ i, Catalog.PlacedAt S h (child i)) →
      ∀ (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
      (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n)
      (slot : (raw child).layout.Edge ↪ Fin rows) (v : ℝ), B.SampleDeviation child L ω hk v →
      ∃ s : Stage m B.Bin d child, Nonempty (B.DenseReceipt e child L ω slot s hk H ν u v C) := by
  filter_upwards [B.eventually_dense_samples (K := K) hh hη] with n install
  obtain ⟨l,u,hu,run⟩ := install
  obtain ⟨C,records⟩ := B.dense_result_localRecords e n hm hh ht
  refine ⟨max 1 l,C,u,hu,(by omega),?_⟩
  intro d hd k rows hk P bits child hchild L ω slot v dev
  obtain ⟨s,⟨trace⟩,⟨small⟩⟩ := run d ((le_max_right ..).trans hd) (m := m) hk child L ω slot v dev
  have moved : s.placed.old = movedOld (fun i => (child i).pack) ω (childSites child) := by
    rw [trace.realizes]; exact trace.moved
  have chart : s.placed.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart := by
    rw [trace.realizes]; exact trace.chart
  have project : s.placed.project = fun a => tileProject a.1 := by
    rw [trace.realizes]; exact trace.project
  let wide : Stage.Measurements s hk H ν u v :=
    {small with fits := s.placed.fits_mono s.input s.label s.perm s.orient hH hθ small.fits}
  exact ⟨s,⟨⟨trace,wide,records d (by omega) hk child s ω moved small,fun q =>
    B.dense_result_catalog child s ω e (fun i => (hchild i).sites) moved chart project hsafe small.fits q⟩⟩⟩

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenCompiledAt
section
/-!
# Calibrating the compiled pack choices before the cover depth

The deviation coefficient belongs to the count-bank selector itself. The
same coefficient, denominator and gate-size constants work at every positive
cover depth. Encoding the actual candidate populations supplies the selector
with a concrete table and gives physical samples read from its trace wires.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Cover Cover.Frame Cover.AddressCircuit Hecke Epoch PackMotions Packing Framed Crossing
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

universe u

variable {D : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)

/-- Canonical order of the sign-vector coordinates used by the selector's address wires. -/
noncomputable abbrev factorEnum (D : ℕ) := (Fintype.equivFin (Cube D)).symm

/-- Canonical order of all permutation and Hecke-word tuples at the given cutoff. -/
noncomputable abbrev candidateEnum (D n : ℕ) :=
  (Fintype.equivFin (PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)).symm

/-- The selector's candidate-count input wires. -/
abbrev SelectionTables (n l w k : ℕ) :=
  PackTables B.Bin (Fintype.card (Cube D)) l (Fintype.card (PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)) w k

/-- The final count bank and the selected flags and keys for all children. -/
abbrev SelectionPins (n l w k : ℕ) :=
  PackTracePins B.Bin (Fintype.card (Cube D)) l (Fintype.card (PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)) w k

/-- A physical sample trace for one actual table and one literal selector circuit. -/
def PhysicalTrace {n d w k : ℕ} {Port : Type} {bits : Port → ℕ} {K : Type u}
    (child : Fin k → PlacedPack D Port bits K (Cube D) (d+2*n))
    (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (f : Frame (B.SelectionTables n (d+1) w k) (B.SelectionPins n (d+1) w k))
    (z : B.SelectionTables n (d+1) w k → Bool) (hk : 0 < k) (N : ℕ) : Prop :=
  let input := fun i => (child i).pack
  let tags := B.tag (d := d+1) (n := n) input (fun i => (child i).active) L.kind L.lift
  ∃ (choice : Fin k → Fin (Fintype.card (PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)))
    (deck : Fin k → Fin (Fintype.card (Cube D)) → Deck (d+1)),
    let ω := fun i => deckSample (factorEnum D) (candidateEnum D n) (choice i,deck i)
    (∀ i j, f.eval z (.inr (i,.inl j)) = true ↔ j = choice i) ∧
    (∀ i b, f.eval z (.inr (i,.inr b)) = keyWord _ (d+1) (deck i) b) ∧
    (∀ b g, ParseBatchSort.value (fun s => f.eval z (.inl (.inl (b,g,s)))) =
      SeedIntervals.count (parallelPacks input).layout (jointBin input tags ω) (g ∘ (factorEnum D).symm,b)) ∧
    B.SampleDeviation child L ω hk N

/-- The common positive denominator, gate-size constants and selector specification for
the deviation coefficient fixed at preparation time. -/
def CompiledAt (n N : ℕ) : Prop :=
  ∃ P C e : ℕ, 0 < P ∧ ∀ d k w : ℕ, 0 < d → ∀ hk : 0 < k, P < 2^w →
    ∃ f : Frame (B.SelectionTables n (d+1) w k) (B.SelectionPins n (d+1) w k),
      f.size ≤ 1+k*(Fintype.card (Cube D → Deck (d+1))*C*(d+1+w+1)^e) ∧
      ∀ {Port : Type} {bits : Port → ℕ} {K : Type u} (child : Fin k → PlacedPack D Port bits K (Cube D) (d+2*n))
        (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child)),
        (∀ i c, (child i).active c = true → dist ((child i).midpoint c) ((child i).site ((child i).pack.layout.src c)) ≤
          dist ((child i).site ((child i).pack.layout.src c)) ((child i).site ((child i).pack.layout.dst c))/2) →
        ∀ (z : B.SelectionTables n (d+1) w k → Bool) (H : ℕ),
          let counts := B.deckCounts (d := d+1) (fun i => (child i).pack) (fun i => (child i).active)
            L.kind L.lift (factorEnum D) (candidateEnum D n)
          tableCount z = counts → (∀ i j b g, counts i j b g ≤ H) →
          packRunWidth (Fintype.card (Cube D → Deck (d+1))) P k H ≤ w →
          B.PhysicalTrace child L f z hk N

/-- A single deviation coefficient is realized by the compiled physical selector on all depths. -/
theorem exists_compiledAt (n : ℕ) : ∃ N : ℕ, CompiledAt.{u} B n N := by
  obtain ⟨N,P,C,e,hP,h⟩ := B.compiledChildSample_frames (factorEnum D) (candidateEnum D n)
  refine ⟨N,P,C,e,hP,?_⟩
  intro d k w hd hk hw
  obtain ⟨f,hsize,run⟩ := h d k w hd hk hw
  exact ⟨f,hsize,fun child L hm z H hz hb hf => run child L hm z H hz hb hf⟩

/-- Read the actual physical samples and count bank from a sufficiently wide encoded
table. The width is positive and the frame is the one supplied by the calibrated selector. -/
theorem physical_trace {n N d k : ℕ} (compiled : CompiledAt.{u} B n N) (hd : 0 < d) (hk : 0 < k)
    {Port : Type} {bits : Port → ℕ} {K : Type u} (child : Fin k → PlacedPack D Port bits K (Cube D) (d+2*n))
    (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (hm : ∀ i c, (child i).active c = true → dist ((child i).midpoint c) ((child i).site ((child i).pack.layout.src c)) ≤
      dist ((child i).site ((child i).pack.layout.src c)) ((child i).site ((child i).pack.layout.dst c))/2) :
    ∃ w > 0, ∃ f : Frame (B.SelectionTables n (d+1) w k) (B.SelectionPins n (d+1) w k),
      ∃ z : B.SelectionTables n (d+1) w k → Bool,
        tableCount z = B.deckCounts (d := d+1) (fun i => (child i).pack) (fun i => (child i).active)
          L.kind L.lift (factorEnum D) (candidateEnum D n) ∧ B.PhysicalTrace child L f z hk N := by
  obtain ⟨P,C,e,hP,make⟩ := compiled
  let counts := B.deckCounts (d := d+1) (fun i => (child i).pack) (fun i => (child i).active)
    L.kind L.lift (factorEnum D) (candidateEnum D n)
  let cell := fun x : Fin k × _ × B.Bin × _ => counts x.1 x.2.1 x.2.2.1 x.2.2.2
  let H := Finset.univ.sup cell
  have cap i j b g : counts i j b g ≤ H := Finset.le_sup (f := cell) (Finset.mem_univ (i,j,b,g))
  let V := Fintype.card (Cube D → Deck (d+1))
  let w := Cover.AddressCircuit.packWidth V P k H
  obtain ⟨den,room,fits⟩ := packWidth_fits V P k H
  have wp : 0 < w := by
    by_contra! he
    have h0 : w = 0 := Nat.eq_zero_of_le_zero he
    change P < 2^w at den
    rw [h0,pow_zero] at den
    omega
  obtain ⟨f,_,run⟩ := make d k w hd hk den
  let word (i j b g) := (ParseBatchCounts.numberWords w).symm ⟨counts i j b g,(cap i j b g).trans_lt room⟩
  let z : B.SelectionTables n (d+1) w k → Bool := fun x => word x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
  have hz : tableCount z = counts := by
    funext i j b g
    exact ParseBatchCounts.value_encode (w := w) ⟨counts i j b g,(cap i j b g).trans_lt room⟩
  exact ⟨w,wp,f,z,hz,run child L hm z H hz cap fits⟩

/-- Existence of physical samples at the calibrated coefficient, obtained by decoding
the literal selection circuit on the actual population table. -/
theorem physical_choice {n N d k : ℕ} (compiled : CompiledAt.{u} B n N) (hd : 0 < d) (hk : 0 < k)
    {Port : Type} {bits : Port → ℕ} {K : Type u} (child : Fin k → PlacedPack D Port bits K (Cube D) (d+2*n))
    (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (hm : ∀ i c, (child i).active c = true → dist ((child i).midpoint c) ((child i).site ((child i).pack.layout.src c)) ≤
      dist ((child i).site ((child i).pack.layout.src c)) ((child i).site ((child i).pack.layout.dst c))/2) :
    ∃ ω, B.SampleDeviation child L ω hk N := by
  obtain ⟨_,_,_,_,_,j,g,_,_,_,dev⟩ := B.physical_trace compiled hd hk child L hm
  exact ⟨fun i => deckSample (factorEnum D) (candidateEnum D n) (j i,g i),dev⟩

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0374x0
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportAllocatedWrites
section
/-! # Persistent report writes in the actual global-cell and post-task allocations -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open DiagonalTallyAllocation RoutingISA

/-- The actual source and output bank assignments and the physical volume ceilings.
The finite global ordinal is shared by the receive bank, counters, width and supplement. -/
structure ReportAllocation (pre : BeforeTasks) (post : AfterTasks) (banks : CellBanks.Layout)
    (l : ReportLayout) (cs : List (ReportCell l)) (q : ReportCursor) : Prop where
  /-- The receiving banks have one index per physical cell. The later report tables can reserve more rows. -/
  bankCells : banks.cells ≤ pre.bound.cells
  postCells : post.bound.cells=pre.bound.cells
  /-- Public frame, receive banks and earlier source data precede the pre-task scratch. -/
  frameBefore : l.frame+96 ≤ banks.bankStart
  bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start
  /-- Typed call windows fit between the two named partitions. -/
  preBefore : pre.limit ≤ post.start
  /-- Actual pre-task pointers. -/
  headers : l.headers=pre.six
  table : l.bundleTable=pre.bundleTable
  widths : l.tailWidths=pre.tailWidths
  supplement : l.supplement=pre.supplement
  stride : l.supplementStride=pre.bound.supplementStride
  counters : l.counters=pre.counters
  /-- Fixed dimensional controls and actual initial global cursors. -/
  gadgets : l.gadgets=post.bound.gadgets
  countWidth : l.countWidth=post.bound.countWidth
  initial : q=⟨post.packed,post.descriptors,post.refs,0⟩
  /-- One distinct global cell number per genuine owned row. -/
  owned : ∃ ix : Fin cs.length ↪ Fin banks.cells, ∀ i, cs[i].number=(ix i).val
  /-- Receiving-bank base and true original-plus-guessed width of each row. -/
  receiving : ∀ c∈cs, c.external=banks.bank c.number ∧ c.supplied+c.tailWidth ≤ banks.stride
  /-- Actual supplemental record words of each owned cell. -/
  supplements : ∀ c∈cs, supplementWords c.bundles ≤ pre.bound.supplementStride
  /-- Total genuine original bundle count, maximum one-copy marks, and expanded weighted copies. -/
  bundleCount : (cs.map fun c => c.bundles.length).sum ≤ post.bound.bundles
  marked : ∀ c∈cs, ∀ b∈c.bundles, b.positions.length ≤ post.bound.marked
  uses : teamWeighted cs ≤ post.bound.uses

/-- Restrict the actual finite global cell order to the team's owned subset. -/
theorem ownedIndex_of_equiv {l : ReportLayout} {cs : List (ReportCell l)} {C : ℕ} {Team : Type*}
    (team : Fin C → Team) (t : Team) (cells : Fin cs.length ≃ {c : Fin C // team c=t})
    (num : ∀ i, cs[i].number=(cells i).val.val) :
    ∃ ix : Fin cs.length ↪ Fin C, ∀ i, cs[i].number=(ix i).val :=
  ⟨cells.toEmbedding.trans (Function.Embedding.subtype _),num⟩

private theorem bundle_packed_le (bs : List ReportBundle) (W : ℕ)
    (h : ∀ b∈bs, b.positions.length ≤ W) : packedWords bs ≤ bs.length*(1+3*W) := by
  induction bs with
  | nil => simp [packedWords]
  | cons b bs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp h
    have hb := ih tail
    unfold packedWords at hb ⊢
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    rw [Nat.succ_mul bs.length]
    omega

theorem teamPacked_le {l : ReportLayout} (cs : List (ReportCell l)) (W : ℕ)
    (h : ∀ c∈cs, ∀ b∈c.bundles, b.positions.length ≤ W) :
    teamPacked cs ≤ (cs.map fun c => c.bundles.length).sum*(1+3*W) := by
  induction cs with
  | nil => simp [teamPacked]
  | cons c cs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp h
    have hc := bundle_packed_le c.bundles W head
    have ht := ih tail
    unfold teamPacked at ht ⊢
    simp only [List.map_cons,List.sum_cons,Nat.add_mul]
    omega

variable {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}

theorem ReportAllocation.owned_le (h : ReportAllocation pre post banks l cs q) :
    cs.length ≤ pre.bound.cells := by
  obtain ⟨ix,_⟩ := h.owned
  apply le_trans _ h.bankCells
  simpa using Fintype.card_le_of_injective ix ix.injective

/-- Each actual owned cell has a bank in the physical receive arena. -/
theorem ReportAllocation.bankNumber (h : ReportAllocation pre post banks l cs q)
    (c : ReportCell l) (hc : c∈cs) : c.number < banks.cells := by
  obtain ⟨ix,num⟩ := h.owned
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hc
  exact (num ⟨i,hi⟩) ▸ (ix ⟨i,hi⟩).isLt

theorem ReportAllocation.number_lt (h : ReportAllocation pre post banks l cs q)
    (c : ReportCell l) (hc : c∈cs) : c.number < pre.bound.cells := (h.bankNumber c hc).trans_le h.bankCells

/-- Exact terminal packed, reference and descriptor cursors stay in the three real
reservations, including the separating one-word gaps. -/
theorem ReportAllocation.ends (h : ReportAllocation pre post banks l cs q) :
    let e := cs.foldl (fun a c => c.after a) q
    e.packed<post.refs ∧ e.refs<post.descriptors ∧ e.descriptors<post.fresh := by
  have length : cs.length ≤ post.bound.cells := h.postCells ▸ h.owned_le
  have p := (teamPacked_le cs post.bound.marked h.marked).trans (Nat.mul_le_mul_right _ h.bundleCount)
  have g := Nat.mul_le_mul_right post.bound.gadgets length
  have r := Nat.mul_le_mul_right post.bound.countWidth g
  have u := h.uses
  obtain ⟨ep,er,ed⟩ := cells_fold_fields cs q
  rw [h.gadgets,h.countWidth,← Nat.mul_assoc] at er
  rw [h.gadgets] at ed
  simp only [h.initial] at ep er ed ⊢
  have rp : post.refs=post.packed+post.bound.bundles*(1+3*post.bound.marked)+1 := rfl
  have dr : post.descriptors=post.refs+(post.bound.cells*post.bound.gadgets*post.bound.countWidth+post.bound.uses)+1 := rfl
  have fd : post.fresh=post.descriptors+5*(post.bound.cells*post.bound.gadgets+post.bound.uses+post.bound.vertices)+1 := rfl
  omega

/-- Every indexed destination is below the next global physical bank. -/
theorem ReportAllocation.banksOrdered (h : ReportAllocation pre post banks l cs q)
    (c : ReportCell l) (hc : c∈cs) : c.banksOrdered q.packed := by
  have n := h.number_lt c hc
  have sb := h.supplements c hc
  obtain ⟨base,room⟩ := h.receiving c hc
  have ext := Nat.mul_le_mul_right banks.stride (h.bankNumber c hc)
  have su := Nat.mul_le_mul_right pre.bound.supplementStride n
  rw [Nat.succ_mul] at ext su
  have before := h.bankBefore
  have last : pre.counters+2*pre.bound.cells ≤ pre.limit := by
    simp only [BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges,BeforeTasks.six,BeforeTasks.four,
      BeforeTasks.merged]
    omega
  have after : post.start ≤ post.packed := by
    simp only [AfterTasks.packed,AfterTasks.ids,AfterTasks.lookupRefs,AfterTasks.lookupRows]
    omega
  have middle := h.preBefore
  simp only [ReportCell.banksOrdered,base,CellBanks.Layout.bank,h.initial,h.widths,h.supplement,h.stride,h.counters]
  change banks.bankStart+c.number*banks.stride+c.supplied+c.tailWidth ≤ pre.start ∧
    pre.start+c.number+1 ≤ pre.start+pre.bound.cells ∧
    pre.supplement+c.number*pre.bound.supplementStride+supplementWords c.bundles ≤
      pre.supplement+pre.bound.cells*pre.bound.supplementStride ∧ pre.counters+2*c.number+2 ≤ post.packed
  omega

private theorem ReportAllocation.separateRows (h : ReportAllocation pre post banks l cs q)
    (c d : ReportCell l) (hc : c∈cs) (hd : d∈cs) (ne : c.number ≠ d.number) : c.banksApart d := by
  obtain ⟨cbase,cr⟩ := h.receiving c hc
  obtain ⟨dbase,dr⟩ := h.receiving d hd
  have csup := h.supplements c hc
  have dsup := h.supplements d hd
  simp only [ReportCell.banksApart,cbase,dbase,CellBanks.Layout.bank,h.stride]
  rcases lt_or_gt_of_ne ne with hn|hn
  all_goals
    have hr := Nat.mul_le_mul_right banks.stride hn
    have hs := Nat.mul_le_mul_right pre.bound.supplementStride hn
    rw [Nat.succ_mul] at hr hs
    omega

/-- Physical stores for every true owned cell start at or above the receiving arena. -/
theorem ReportAllocation.aboveBankStart (h : ReportAllocation pre post banks l cs q)
    (s : ReportWrite) (hs : s∈cellWrites cs q) : banks.bankStart ≤ s.address := by
  have bb := h.bankBefore
  have ab := h.preBefore
  have ps : pre.start ≤ pre.limit := by rw [pre.footprint]; omega
  have preS : pre.start ≤ pre.supplement := Nat.le_add_right ..
  have preC : pre.supplement ≤ pre.counters := Nat.le_add_right ..
  have lower : post.start ≤ post.packed := by
    simp only [AfterTasks.packed,AfterTasks.ids,AfterTasks.lookupRefs,AfterTasks.lookupRows]
    omega
  have r : post.packed ≤ post.refs := by unfold AfterTasks.refs; omega
  have d : post.refs ≤ post.descriptors := by unfold AfterTasks.descriptors; omega
  rcases cellWrites_range cs q s hs with stream|⟨c,hc,cell⟩
  · simp only [cursorRange,ReportWrite.within,h.initial] at stream
    omega
  · have base := (h.receiving c hc).1
    simp only [cellRange,ReportWrite.within,base,CellBanks.Layout.bank,h.widths,BeforeTasks.tailWidths,
      h.supplement,h.counters] at cell
    omega

/-- Every cell store preserves the earlier shared frame. -/
theorem ReportAllocation.afterFrame (h : ReportAllocation pre post banks l cs q)
    (s : ReportWrite) (hs : s∈cellWrites cs q) : l.frame+96 ≤ s.address :=
  h.frameBefore.trans (h.aboveBankStart s hs)

/-- The low writes stop before the merged counters. High writes stay inside the
actual packed-to-descriptor stream, even when the reserved maxima are larger. -/
theorem ReportAllocation.write_bank_interval (h : ReportAllocation pre post banks l cs q)
    (s : ReportWrite) (hs : s∈cellWrites cs q) :
    s.address+s.data.length ≤ pre.merged ∨
      s.within post.packed (cs.foldl (fun a c => c.after a) q).descriptors := by
  rcases cellWrites_range cs q s hs with streams|⟨c,hc,cell⟩
  · right
    obtain ⟨ep,er,_⟩ := h.ends
    obtain ⟨_,_,ed⟩ := cells_fold_fields cs q
    have r : post.packed ≤ post.refs := by unfold AfterTasks.refs; omega
    have d : post.refs ≤ post.descriptors := by unfold AfterTasks.descriptors; omega
    simp only [cursorRange,ReportWrite.within,h.initial] at streams ep er ed ⊢
    omega
  · left
    obtain ⟨ext,width,supp,_⟩ := h.banksOrdered c hc
    have n := h.number_lt c hc
    have wc : pre.tailWidths ≤ pre.supplement := Nat.le_add_right ..
    have sc : pre.supplement ≤ pre.counters := Nat.le_add_right ..
    simp only [cellRange,ReportWrite.within,h.widths,h.supplement,h.counters] at cell ext width supp
    change s.address+s.data.length ≤ pre.counters+2*pre.bound.cells
    omega

/-- Cell writes leave untouched the task windows and cube lookup banks. -/
theorem ReportAllocation.outsideMiddle (h : ReportAllocation pre post banks l cs q)
    (s : ReportWrite) (hs : s∈cellWrites cs q) : s.address+s.data.length ≤ pre.merged ∨ post.packed ≤ s.address :=
  (h.write_bank_interval s hs).imp_right And.left

/-- Every report store ends before the typed call windows or lies between the
post-task packed base and the true terminal five-word descriptor cursor. -/
theorem ReportAllocation.write_zone (h : ReportAllocation pre post banks l cs q)
    (s : ReportWrite) (hs : s∈cellWrites cs q) :
    s.address+s.data.length ≤ pre.limit ∨
      post.packed ≤ s.address ∧ s.address+s.data.length ≤ (cs.foldl (fun a c => c.after a) q).descriptors := by
  apply (h.write_bank_interval s hs).imp_left
  intro low
  simp only [BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges,BeforeTasks.six,BeforeTasks.four]
  omega

/-- All native store blocks, including the final frame-35 count, are pairwise
disjoint in the allocated receiving, pre-task and post-task banks. -/
theorem ReportAllocation.prepareWrites_pairwise (h : ReportAllocation pre post banks l cs q) :
    (prepareWrites cs q).Pairwise ReportWrite.apart := by
  have distinct : cs.Pairwise ReportCell.banksApart := by
    obtain ⟨ix,num⟩ := h.owned
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    apply h.separateRows _ _ (List.getElem_mem ..) (List.getElem_mem ..)
    change cs[(⟨i,hi⟩ : Fin cs.length)].number ≠ cs[(⟨j,hj⟩ : Fin cs.length)].number
    rw [num,num]
    intro eq
    have x := ix.injective (Fin.ext eq)
    exact (Nat.ne_of_lt lt) (congrArg Fin.val x)
  obtain ⟨p,r,_⟩ := h.ends
  rw [prepareWrites,List.pairwise_append]
  refine ⟨cellWrites_pairwise cs q h.banksOrdered distinct ?_,by simp,?_⟩
  · have qr : q.refs=post.refs := h.initial ▸ rfl
    have qd : q.descriptors=post.descriptors := h.initial ▸ rfl
    exact ⟨p.le.trans qr.ge,r.le.trans qd.ge⟩
  · intro s hs t ht
    obtain rfl := List.mem_singleton.mp ht
    right
    have a := h.afterFrame s hs
    simp
    omega

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyAllocatedInputs
section
/-! # The native owned-cell scanner on its allocated physical inputs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open DiagonalTallyAllocation RoutingISA

variable {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}

/-- Opaque site strings live after the supplied and report words in their own
fixed-stride receive bank, at the address named by their genuine six-word row. -/
def SiteIntervals {l : ReportLayout} (cs : List (ReportCell l)) (description stride : ℕ) :=
  ∀ c ∈ cs, ∀ b ∈ c.bundles, c.external+c.supplied+c.tailWidth ≤ b.header.siteSlot ∧
    b.header.siteSlot+description ≤ c.external+stride

private theorem number_inj (h : ReportAllocation pre post banks l cs q)
    {c d : ReportCell l} (hc : c∈cs) (hd : d∈cs) (eqn : c.number=d.number) : c=d := by
  obtain ⟨ix,num⟩ := h.owned
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hc
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hd
  have e := ix.injective (Fin.ext ((num ⟨i,hi⟩).symm.trans (eqn.trans (num ⟨j,hj⟩))))
  have ij : i=j := congrArg Fin.val e
  subst j
  rfl

theorem bank_past_le (h : ReportAllocation pre post banks l cs q) {c : ReportCell l}
    (hc : c∈cs) : c.external+banks.stride ≤ pre.start := by
  have n : c.number < banks.cells := h.bankNumber c hc
  have upper := Nat.mul_le_mul_right banks.stride n
  rw [Nat.succ_mul] at upper
  have before := h.bankBefore
  rw [(h.receiving c hc).1,CellBanks.Layout.bank]
  omega

private theorem guess_apart_site (h : ReportAllocation pre post banks l cs q) {description : ℕ}
    (site : SiteIntervals cs description banks.stride)
    {c d : ReportCell l} (hc : c∈cs) (hd : d∈cs) {b : ReportBundle} (hb : b∈c.bundles) :
    d.external+d.supplied+d.tailWidth ≤ b.header.siteSlot ∨
    b.header.siteSlot+description ≤ d.external+d.supplied := by
  obtain ⟨afterTail,within⟩ := site c hc b hb
  obtain ⟨dcap,droom⟩ := h.receiving d hd
  have cbase := (h.receiving c hc).1
  rcases lt_trichotomy c.number d.number with lt|same|gt
  · have bound := Nat.mul_le_mul_right banks.stride lt
    rw [Nat.succ_mul] at bound
    simp only [cbase,dcap,CellBanks.Layout.bank] at *
    omega
  · exact (number_inj h hc hd same) ▸ Or.inl afterTail
  · have bound := Nat.mul_le_mul_right banks.stride gt
    rw [Nat.succ_mul] at bound
    simp only [cbase,dcap,CellBanks.Layout.bank] at *
    omega

private def inputAddresses {l : ReportLayout} (cs : List (ReportCell l)) (banks : CellBanks.Layout)
    (pre : BeforeTasks) (description a : ℕ) : Prop :=
  a < banks.bankStart ∨ (pre.six ≤ a ∧ a < pre.limit) ∨
    ∃ c∈cs, ∃ b∈c.bundles, b.header.siteSlot ≤ a ∧ a < b.header.siteSlot+description

theorem partitions (h : ReportAllocation pre post banks l cs q) :
    banks.bankStart ≤ pre.start ∧ pre.start ≤ pre.supplement ∧ pre.supplement ≤ pre.counters ∧
      pre.counters+2*pre.bound.cells ≤ pre.six ∧ pre.six+6*pre.bound.cells ≤ pre.bundleTable ∧
      pre.bundleTable+6*pre.bound.bundles ≤ pre.limit ∧ pre.limit ≤ post.start ∧
      post.start ≤ post.packed ∧ post.packed < post.refs ∧ post.refs < post.descriptors ∧ post.descriptors < post.fresh := by
  have bb := h.bankBefore
  have ab := h.preBefore
  simp only [BeforeTasks.supplement,BeforeTasks.tailWidths,BeforeTasks.counters,BeforeTasks.six,BeforeTasks.four,
    BeforeTasks.merged,BeforeTasks.bundleTable,BeforeTasks.ranges,BeforeTasks.limit,AfterTasks.packed,AfterTasks.ids,
    AfterTasks.lookupRefs,AfterTasks.lookupRows,AfterTasks.refs,AfterTasks.descriptors,AfterTasks.fresh] at ab ⊢
  omega

/-- Every original control, owned and grouped header, and delivered site remains readable
through every prefix of the chronological writes, including writes to another cell's bank. -/
private theorem readsClear (h : ReportAllocation pre post banks l cs q) {description : ℕ}
    (site : SiteIntervals cs description banks.stride) :
    ReportReadsClear (inputAddresses cs banks pre description) (cellWrites cs q) := by
  intro a ha s hs
  have parts := partitions h
  have aBound : a<pre.limit := by
    rcases ha with small|interval|⟨c,hc,b,hb,_,hi⟩
    · omega
    · exact interval.2
    · have within := (site c hc b hb).2
      have bound := bank_past_le h hc
      omega
  rcases cellWrites_range cs q s hs with stream|⟨d,hd,cell⟩
  · simp only [cursorRange,ReportWrite.within,h.initial] at stream
    omega
  · have db := h.banksOrdered d hd
    have dn := h.number_lt d hd
    have dx := (h.receiving d hd).1
    simp only [ReportCell.banksOrdered,h.widths,BeforeTasks.tailWidths,h.supplement,h.stride,h.counters] at db
    simp only [cellRange,ReportWrite.within,h.widths,BeforeTasks.tailWidths,h.supplement,h.stride,h.counters] at cell
    have dxLow : banks.bankStart ≤ d.external := by rw [dx,CellBanks.Layout.bank]; omega
    rcases ha with small|interval|⟨c,hc,b,hb,lo,hi⟩
    · omega
    · omega
    · have bEnd := (site c hc b hb).2.trans (bank_past_le h hc)
      have apart := guess_apart_site h site hc hd hb
      omega

private theorem prior_le_descriptor {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor)
    (hq : 5*q.prior ≤ q.descriptors) :
    let e := cs.foldl (fun a c => c.after a) q
    5*e.prior ≤ e.descriptors := by
  induction cs generalizing q with
  | nil => exact hq
  | cons c cs ih =>
    apply ih (c.after q)
    rw [c.after_prior,(cell_after_fields c q).2.2]
    simp only [ReportCell.operands,List.length_append,List.length_ofFn,bundleOperands_length,ReportCell.countFrame]
    omega

/-- Physical preconditions for every native iteration, starting with the actual initial
cursors of the pre- and post-task allocations. All memory hypotheses are on the original
memory, before the first scanner instruction. -/
theorem ReportAllocation.cellInputs (h : ReportAllocation pre post banks l cs q) (w description : ℕ)
    (m : ℕ → ℕ) (controls : l.ScannerControls m)
    (headers : CellPacket.WordsAt m l.headers (cs.flatMap ReportCell.headerWords))
    (received : ∀ c ∈ cs, c.Received w description m)
    (site : SiteIntervals cs description banks.stride) (controlBefore : l.control+28 ≤ banks.bankStart)
    (range : ∀ c ∈ cs, c.first+c.bundles.length ≤ pre.bound.bundles)
    (privateEnd : ∀ c ∈ cs, c.privateWires+c.supplied+c.tailWidth<2^w)
    (width : l.fieldWidth ≤ w) (coords : l.parameters+l.gadgets<2^w) (room : post.fresh<2^w) :
    cellInputs w description cs q l.headers m := by
  have parts := partitions h
  have n := h.owned_le
  have heads : l.headers+6*cs.length ≤ pre.limit := by rw [h.headers]; omega
  have ep := h.ends
  have prior := prior_le_descriptor cs q (by simp [h.initial])
  refine cellInputs_of_received cs q w description l.headers m m (inputAddresses cs banks pre description)
      (fun _ _ => rfl) (readsClear h site) headers ?_ received ?_ controls ?_
      (by omega) (by rw [h.counters]; omega) width coords (by omega) ?_ ?_
  · intro i hi
    exact Or.inr (.inl ⟨by rw [h.headers]; omega,by omega⟩)
  · intro c hc
    constructor
    · intro i hi
      have bound := range c hc
      rw [h.table]
      exact Or.inr (.inl ⟨by omega,by omega⟩)
    · intro b hb j
      exact Or.inr (.inr ⟨c,hc,b,hb,by omega,by have := j.isLt; omega⟩)
  · intro j hj
    exact Or.inl (by omega)
  · intro c hc
    have g := h.banksOrdered c hc
    simp only [ReportCell.banksOrdered] at g
    have lim := range c hc
    have raw (b : ReportBundle) (hb : b∈c.bundles) :=
      (site c hc b hb).2.trans (bank_past_le h hc)
    have pq : q.packed=post.packed := h.initial ▸ rfl
    have w0 : l.tailWidths=pre.start := h.widths
    refine ⟨by rw [h.table]; omega,by omega,privateEnd c hc,by omega,by omega,?_,fun b hb => ?_⟩
    · rw [h.widths]
      have num := h.number_lt c hc
      change pre.start+c.number < 2^w
      have same : pre.supplement=pre.start+pre.bound.cells := rfl
      omega
    · exact (raw b hb).trans (by omega)
  · obtain ⟨p,r,d⟩ := ep
    refine ⟨?_,?_,d.trans room,?_⟩
    · exact h.initial ▸ p
    · exact h.initial ▸ r
    · omega

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyAllocatedInputsDirectory
section
/-! # Recovering the scanner input from the actual grouped directory and owned-row producers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports.ReportDirectory

open RoutingISA Packing.BundleDirectory DiagonalTallyAllocation
open TypedTaskBuilder

variable (d : Packing.BundleDirectory.Layout) (rows : CellControlRows.Layout) (l : ReportLayout)
    (owner : Fin d.bundles → Fin d.cells) (source : Fin d.bundles → ReportBundle)

/-- The marker-free public directory physically produced by stable grouping. -/
def grouped (m : ℕ → ℕ) :=
  d.image (groups owner fun j => (source j).header) m d.cells

/-- True private-assignment and receiving-bank bases are the same operands consumed
by the six-word native row producer, with the original sites in stable source order. -/
def directoryCell (mem : ℕ → ℕ) (counts : ℕ → Fin l.gadgets → Fin l.countWidth → Bool) (c : ℕ) : ReportCell l :=
  ⟨c,mem (rows.banks+2*c+1),mem (rows.offsets+2*rows.cables+c),mem (rows.live+2*rows.ports+c),
    «prefix» (groups owner fun j => (source j).header) c,(sourceRows owner c).map source,counts c⟩

/-- Compact traversal in the exact owned ordinal order published to frame slot 90. -/
noncomputable def directoryCells (mem : ℕ → ℕ) (counts : ℕ → Fin l.gadgets → Fin l.countWidth → Bool) :=
  List.ofFn fun i : Fin (rows.before mem rows.cells) =>
    directoryCell d rows l owner source mem counts (globalCell rows.toLayout mem i.val)

private theorem sixRows {α : Type*} (mem : ℕ → ℕ) (field : α → List ℕ) (fixed : ∀ a, (field a).length=6)
    (xs : List α) (base : ℕ) (atRow : ∀ i : Fin xs.length, CellPacket.WordsAt mem (base+6*i.val) (field xs[i.val])) :
    CellPacket.WordsAt mem base (xs.flatMap field) := by
  induction xs generalizing base with
  | nil => intro i; exact i.elim0
  | cons x xs ih =>
    have hx : CellPacket.WordsAt mem base (field x) := by simpa using atRow ⟨0,by simp⟩
    have tail := ih (base+6) (fun i => by
      have hh := atRow ⟨i.val+1,by simp⟩
      simpa [Nat.mul_add,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hh)
    simp only [List.flatMap_cons]
    intro i
    by_cases before : i.val < (field x).length
    · rw [List.getElem_append_left before]
      exact hx ⟨i.val,before⟩
    · rw [List.getElem_append_right (Nat.le_of_not_gt before)]
      have hi := i.isLt
      simp only [List.length_append] at hi
      let j : Fin (xs.flatMap field).length := ⟨i.val-(field x).length,by omega⟩
      have addr : base+i.val=base+6+j.val := by dsimp [j]; have := fixed x; omega
      rw [addr]
      exact tail j

/-- The ABI and both independently produced tables use the allocated addresses. -/
structure Bindings (pre : BeforeTasks) (d : Packing.BundleDirectory.Layout) (rows : CellControlRows.Layout)
    (l : ReportLayout) : Prop where
  cells : rows.cells=d.cells
  cellLimit : d.cells ≤ pre.bound.cells
  bundleLimit : d.bundles ≤ pre.bound.bundles
  ranges : d.ranges=pre.ranges
  output : d.output=pre.bundleTable
  scannerRanges : rows.ranges=d.ranges
  frame : rows.frame=l.frame
  four : rows.four=pre.four
  six : rows.six=pre.six

theorem published_read (r : CellControlRows.Layout) (m : ℕ → ℕ) (a : ℕ)
    (h : ¬r.outputs a) : r.published m a=m a := by
  have ne : a≠r.frame+90 := fun he => h (.inr (.inr he))
  rw [CellControlRows.Layout.published,Function.update_of_ne ne,CellControlRows.image_outside _ _ le_rfl h]

private theorem imageRows {pre : BeforeTasks} (bind : Bindings pre d rows l) {w : ℕ} (room : rows.Room w)
    (m : ℕ → ℕ) (counts : ℕ → Fin l.gadgets → Fin l.countWidth → Bool) (head : l.headers=pre.six) :
    let mem := grouped d owner source m
    CellPacket.WordsAt (rows.published mem) l.headers ((directoryCells d rows l owner source mem counts).flatMap
      ReportCell.headerWords) := by
  intro mem
  apply sixRows _ _ (fun _ => rfl)
  intro j
  have hj : j.val < rows.before mem rows.cells := by simpa [directoryCells] using j.isLt
  let n := globalCell rows.toLayout mem j.val
  have hn : n < d.cells := bind.cells ▸ (global_spec rows.toLayout mem hj).1
  let g := groups owner fun i => (source i).header
  have sep : apart d.ranges (2*d.cells) d.output (6*d.bundles) := Or.inl (by
    rw [bind.ranges,bind.output,BeforeTasks.bundleTable]; have := bind.cellLimit; omega)
  have ⟨range,_⟩ := d.image_cell g m (prefix_groups ..) sep d.cells le_rfl n hn
  have first : mem (d.ranges+2*n)=«prefix» g n := by simpa [mem,grouped,g] using range ⟨0,by simp⟩
  have past : mem (d.ranges+2*n+1)=«prefix» g (n+1) := by simpa [mem,grouped,g] using range ⟨1,by simp⟩
  have header := (CellControlRows.published_rows rows mem room hj).1
  change CellPacket.WordsAt (rows.published mem) (rows.six+6*j.val) (rows.rowSix mem n) at header
  rw [bind.six,←head] at header
  simp only [directoryCells,List.getElem_ofFn]
  change CellPacket.WordsAt (rows.published mem) (l.headers+6*j.val) (directoryCell d rows l owner source mem counts n).headerWords
  simpa only [CellControlRows.Layout.rowSix,bind.scannerRanges,first,past,prefix_succ,g,groups,
    List.length_map,ReportCell.headerWords,directoryCell] using header

theorem data_banks {pre : BeforeTasks} (bind : Bindings pre d rows l) :
    rows.four+4*rows.cells ≤ d.output ∧ rows.six+6*rows.cells ≤ d.output ∧
      pre.start ≤ rows.four ∧ pre.start ≤ rows.six ∧ pre.start ≤ d.ranges ∧ pre.start ≤ d.output := by
  have n := bind.cellLimit
  simp only [bind.four,bind.six,bind.cells,bind.output,bind.ranges,BeforeTasks.bundleTable,BeforeTasks.ranges,
    BeforeTasks.six,BeforeTasks.four,BeforeTasks.merged,BeforeTasks.counters,BeforeTasks.supplement,BeforeTasks.tailWidths]
  omega

/-- The original physical input obtained by composing the two directory producers. -/
structure InputData {l : ReportLayout} (cs : List (ReportCell l)) (w description bundleLimit : ℕ)
    (m : ℕ → ℕ) : Prop where
  controls : l.ScannerControls m
  headers : CellPacket.WordsAt m l.headers (cs.flatMap ReportCell.headerWords)
  received : ∀ c ∈ cs, c.Received w description m
  ranges : ∀ c ∈ cs, c.first+c.bundles.length ≤ bundleLimit

/-- The chronological pre-task scanner inputs follow from the actual marker-free sort output,
independent owned-row publisher, and the one-copy private strings in the incoming banks.
The two producers can execute before the scanner without invalidating the opaque payload. -/
theorem physicalInput_owned {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout} {q : ReportCursor}
    (bind : Bindings pre d rows l) (w description : ℕ) (m : ℕ → ℕ) (counts : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)
    (rowRoom : rows.Room w) (ctl : l.ScannerControls m) (controlBefore : l.control+28 ≤ banks.bankStart)
    (ctlFrame : l.control+28 ≤ l.frame ∨ l.frame+96 ≤ l.control)
    (receipt : ∀ j, (∃ c∈directoryCells d rows l owner source (grouped d owner source m) counts, (owner j).val=c.number) →
      (source j).delivered l description m ∧ (source j).SiteRoom l w description) :
    let mem := grouped d owner source m
    let cs := directoryCells d rows l owner source mem counts
    ReportAllocation pre post banks l cs q → SiteIntervals cs description banks.stride →
      InputData cs w description pre.bound.bundles (rows.published mem) := by
  intro mem cs alloc slots
  let g := groups owner fun j => (source j).header
  have cuts := data_banks d rows l bind
  have before := alloc.bankBefore
  have frame := alloc.frameBefore
  have unchanged (a : ℕ) (lo : a<pre.start) (ne : a≠l.frame+90) : rows.published mem a=m a := by
    rw [published_read _ _ _ (by simp only [CellControlRows.Layout.outputs,bind.frame]; omega)]
    exact d.image_outside g m d.cells a (.inl (by omega)) (.inl (by omega))
  have cword (j : ℕ) (hj : j<28) := unchanged (l.control+j) (by omega) (by omega)
  have controls : l.ScannerControls (rows.published mem) :=
    ⟨(cword 12 (by decide)).trans ctl.supplement,(cword 13 (by decide)).trans ctl.stride,
      (cword 14 (by decide)).trans ctl.counters,(cword 7 (by decide)).trans ctl.widths⟩
  have canonical (c : ReportCell l) (hc : c∈cs) :
      c=directoryCell d rows l owner source mem counts c.number ∧ c.number<d.cells := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
    exact ⟨rfl,bind.cells ▸ (global_spec rows.toLayout mem i.isLt).1⟩
  refine ⟨controls,imageRows d rows l owner source bind rowRoom m counts alloc.headers,?_,?_⟩
  · intro c hc
    obtain ⟨real,hn⟩ := canonical c hc
    have first : c.first=«prefix» g c.number := congrArg ReportCell.first real
    have bundles : c.bundles=(sourceRows owner c.number).map source := congrArg ReportCell.bundles real
    have sep : apart d.ranges (2*d.cells) d.output (6*d.bundles) := Or.inl (by
      rw [bind.ranges,bind.output,BeforeTasks.bundleTable]; have := bind.cellLimit; omega)
    obtain ⟨_,row⟩ := d.image_cell g m (prefix_groups ..) sep d.cells le_rfl c.number hn
    constructor
    · rw [first,bundles,alloc.table,←bind.output]
      have same : ((sourceRows owner c.number).map source).flatMap (fun b => b.header.words)=cellWords g c.number := by
        simp [cellWords,g,groups,List.flatMap_map]
      rw [same]
      intro j
      rw [published_read _ _ _ (by
        have fr := rowRoom.outputApart.2.1
        simp only [CellControlRows.Layout.outputs]; omega)]
      exact row j
    · intro b hb
      have bounds := slots c hc b hb
      have cb := (alloc.receiving c hc).1
      have num : c.number < banks.cells := alloc.bankNumber c hc
      have stop := Nat.mul_le_mul_right banks.stride num
      rw [Nat.succ_mul] at stop
      rw [bundles,List.mem_map] at hb
      obtain ⟨i,hit,rfl⟩ := hb
      obtain ⟨raw,fit⟩ := receipt i ⟨c,hc,mem_sourceRows.mp hit⟩
      refine ⟨?_,fit⟩
      intro j
      rw [unchanged _ ?_ ?_]
      · exact raw j
      all_goals simp only [cb,CellBanks.Layout.bank] at bounds
      all_goals have := j.isLt
      all_goals omega
  · intro c hc
    obtain ⟨real,hn⟩ := canonical c hc
    have first : c.first=«prefix» g c.number := congrArg ReportCell.first real
    have bundles : c.bundles=(sourceRows owner c.number).map source := congrArg ReportCell.bundles real
    rw [first,bundles,List.length_map]
    have len : (sourceRows owner c.number).length=(g c.number).length := by simp [g,groups]
    rw [len,←prefix_succ]
    exact (prefix_mono g hn).trans ((prefix_groups ..).le.trans bind.bundleLimit)

/-- The same report inputs are available when all original bundle words are resident. -/
theorem physicalInput {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout} {q : ReportCursor}
    (bind : Bindings pre d rows l) (w description : ℕ) (m : ℕ → ℕ) (counts : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)
    (rowRoom : rows.Room w) (ctl : l.ScannerControls m) (controlBefore : l.control+28 ≤ banks.bankStart)
    (ctlFrame : l.control+28 ≤ l.frame ∨ l.frame+96 ≤ l.control)
    (receipt : ∀ j, (source j).delivered l description m ∧ (source j).SiteRoom l w description) :
    let mem := grouped d owner source m
    let cs := directoryCells d rows l owner source mem counts
    ReportAllocation pre post banks l cs q → SiteIntervals cs description banks.stride →
      InputData cs w description pre.bound.bundles (rows.published mem) :=
  physicalInput_owned d rows l owner source bind w description m counts rowRoom ctl controlBefore ctlFrame (fun j _ => receipt j)

/-- The chronological pre-task scanner inputs follow from the actual marker-free sort output,
independent owned-row publisher, and the one-copy private strings in the incoming banks.
The two producers can execute before the scanner without invalidating the opaque payload. -/
theorem cellInputs {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout} {q : ReportCursor}
    (bind : Bindings pre d rows l) (w description : ℕ) (m : ℕ → ℕ) (counts : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)
    (rowRoom : rows.Room w) (ctl : l.ScannerControls m) (controlBefore : l.control+28 ≤ banks.bankStart)
    (ctlFrame : l.control+28 ≤ l.frame ∨ l.frame+96 ≤ l.control)
    (receipt : ∀ j, (source j).delivered l description m ∧ (source j).SiteRoom l w description)
    (width : l.fieldWidth ≤ w) (coords : l.parameters+l.gadgets < 2^w) (space : post.fresh < 2^w) :
    let mem := grouped d owner source m
    let cs := directoryCells d rows l owner source mem counts
    ReportAllocation pre post banks l cs q → SiteIntervals cs description banks.stride →
      (∀ c ∈ cs, c.privateWires+c.supplied+c.tailWidth < 2^w) →
      DiagonalTallyCellReports.cellInputs w description cs q l.headers (rows.published mem) := by
  intro mem cs alloc slots privateEnd
  have data := physicalInput d rows l owner source bind w description m counts rowRoom ctl controlBefore
    ctlFrame receipt alloc slots
  exact alloc.cellInputs w description (rows.published mem) data.controls data.headers data.received
    slots controlBefore data.ranges privateEnd width coords space

end DiagonalTallyCellReports.ReportDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCanonicalReportDirectory
section
/-! # Original report cells from the mathematical owner and width arrays -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports.ReportDirectory

open Packing.BundleDirectory RoutingISA TypedTaskBuilder

variable {J C : ℕ} (l : ReportLayout) (home : Fin J → Fin C) (payload : Fin J → ReportBundle)

/-- A cell's unfilled report holds its original sidecars, at the same offset
as in the native stable bundle grouping. -/
def sourceCell (bank supply privateWidth : ℕ → ℕ) (digits : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)
    (c : ℕ) : ReportCell l :=
  ⟨c,bank c,supply c,privateWidth c,«prefix» (groups home fun j => (payload j).header) c,
    (sourceRows home c).map payload,digits c⟩

/-- The source's per-team row list is determined even before a native
execution has been selected. It contains the actual owned cells in increasing
global order and uses the source bundle ordinal to break ties. -/
def sourceCells (team : ℕ) (who bank supply privateWidth : ℕ → ℕ)
    (digits : ℕ → Fin l.gadgets → Fin l.countWidth → Bool) : List (ReportCell l) :=
  ((List.range C).filter fun c => decide (who c=team)).map (sourceCell l home payload bank supply privateWidth digits)

variable (d : Packing.BundleDirectory.Layout) (rows : CellControlRows.Layout)
    (host : Fin d.bundles → Fin d.cells) (source : Fin d.bundles → ReportBundle)

/-- Reading the four physical columns suffices to identify every file of
actual native candidates with this independently indexed mathematical source. -/
theorem directoryCells_sourceCells (m : ℕ → ℕ) (size : rows.cells=d.cells)
    (who bank supply privateWidth : ℕ → ℕ) (digits : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)
    (read : ∀ c<d.cells, rows.owner m c=who c ∧ m (rows.banks+2*c+1)=bank c ∧
      m (rows.offsets+2*rows.cables+c)=supply c ∧ m (rows.live+2*rows.ports+c)=privateWidth c) :
    directoryCells d rows l host source m digits=sourceCells l host source rows.team who bank supply privateWidth digits := by
  let ids := List.ofFn fun i : Fin (rows.before m rows.cells) => globalCell rows.toLayout m i.val
  have enumerated : ids=(List.range d.cells).filter (fun c => decide (who c=rows.team)) := by
    refine (globalCell_prefix rows.toLayout m _ le_rfl).trans ?_
    rw [size]
    apply List.filter_congr
    intro c hc
    rw [(read c (List.mem_range.mp hc)).1]
  change (List.ofFn _) = _
  rw [show (List.ofFn fun i : Fin (rows.before m rows.cells) =>
        directoryCell d rows l host source m digits (globalCell rows.toLayout m i.val)) =
      ids.map (directoryCell d rows l host source m digits) by simp [ids, List.map_ofFn,Function.comp_def]]
  rw [enumerated]
  apply List.map_congr_left
  intro c hc
  obtain ⟨_,b,s,p⟩ := read c (List.mem_range.mp (List.mem_filter.mp hc).1)
  simp only [directoryCell,sourceCell,b,s,p]

end DiagonalTallyCellReports.ReportDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyControlWordRoom
section
/-! # Word bounds for the native report controls -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace DiagonalTallyAllocation

/-- The reference and operand reservations for one cell contain the gadget
bits and the gadget-coordinate words counted by control 16. -/
theorem AfterTasks.stride_le_localBase (a : AfterTasks) (cells : 0 < a.bound.cells) :
    1 + a.bound.gadgets*(1+a.bound.countWidth) ≤ a.localBase := by
  have one := Nat.le_mul_of_pos_left a.bound.gadgets cells
  have bits := Nat.mul_le_mul_right a.bound.countWidth one
  rw [localBase, a.footprint]
  simp only [Bounds.operands, Nat.mul_add, Nat.mul_one]
  omega

/-- The before-task control addresses fit below the physical limit.
Control 16 takes its count stride from the same layout as the post-task bank. -/
theorem BeforeTasks.controls_fit {w : ℕ} (a : BeforeTasks) (post : AfterTasks)
    (bounds : post.bound = a.bound) (cells : 0 < a.bound.cells)
    (beforeFits : a.limit < 2^w) (postFits : post.localBase < 2^w)
    (previous : ℕ → ℕ) (prevFits : ∀ i < 37, previous i < 2^w) :
    ∀ i < 37, a.controls previous i < 2^w := by
  have supplement := Nat.le_mul_of_pos_left a.bound.supplementStride cells
  have stride : a.bound.supplementStride < 2^w := by
    rw [a.footprint] at beforeFits
    omega
  have digit := post.stride_le_localBase (bounds.symm ▸ cells)
  rw [bounds] at digit
  unfold BeforeTasks.limit BeforeTasks.bundleTable BeforeTasks.ranges BeforeTasks.six BeforeTasks.four
    BeforeTasks.merged BeforeTasks.counters BeforeTasks.supplement at beforeFits
  intro i hi
  unfold BeforeTasks.controls
  split <;> first
    | exact prevFits _ hi
    | exact stride
    | exact digit.trans_lt postFits
    | omega
    | (simp only [BeforeTasks.bundleTable,BeforeTasks.ranges,BeforeTasks.six,BeforeTasks.four,
        BeforeTasks.merged,BeforeTasks.counters,BeforeTasks.supplement]; omega)

/-- The post-task pointer fields and gadget count fit the allocated post-task
bank, while the two scanner format words and count bit width fit their types. -/
theorem AfterTasks.controls_fit {w : ℕ} (a : AfterTasks)
    (cells : 0 < a.bound.cells) (count : a.bound.countWidth ≤ w) {fieldWidth bodyCap : ℕ}
    (fieldFits : fieldWidth < 2^w) (bodyFits : bodyCap < 2^w) (postFits : a.localBase < 2^w)
    (previous : ℕ → ℕ) (prevFits : ∀ i < 37, previous i < 2^w) :
    ∀ i < 37, a.controls fieldWidth bodyCap previous i < 2^w := by
  have countFits : a.bound.countWidth < 2^w := count.trans_lt Nat.lt_two_pow_self
  have gadgetsFit : a.bound.gadgets < 2^w := by
    have stride := a.stride_le_localBase cells
    have gadget := Nat.le_mul_of_pos_right a.bound.gadgets (by omega : 0 < 1+a.bound.countWidth)
    omega
  unfold AfterTasks.localBase AfterTasks.fresh AfterTasks.descriptors AfterTasks.refs at postFits
  intro i hi
  unfold AfterTasks.controls
  split <;> first
    | exact prevFits _ hi
    | exact fieldFits
    | exact bodyFits
    | exact countFits
    | exact gadgetsFit
    | omega
    | (simp only [AfterTasks.refs]; omega)

end DiagonalTallyAllocation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportChoiceCover
section
/-! # Exhausting every native path of the sparse cell report preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- Every terminating native path has exactly the prescribed shape of choices, writes
the count and use bits from that very tape, and pays the sparse stage clock. The
arithmetic input condition is evaluated for each possible report tape. -/
theorem prepareCellReports_cover {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : ReportLayout) (cs : List (ReportCell l)) (q : ReportCursor)
    (description : ℕ) (fp : (pub 0).val=l.frame) (zero : q.prior=0)
    (seed : l.seed q cs.length (readings m)) (frame : l.frame+95<2^w) (ctl : l.control+27<2^w)
    (headerRoom : l.headers+6*cs.length<2^w) (raw : l.fieldWidth+l.bodyCap<2^w)
    (input : ∀ a : ℕ → Bool, cellInputs w description (tapeCells a 0 cs) q l.headers (readings m))
    {es t mt} (run : Runs pub mac prepareCellReports s m es t mt) :
    ∃ a : ℕ → Bool, let rows := tapeCells a 0 cs
      TraceOK es (reportBits rows) es.length ∧
      traceCost es ≤ prepareSetup.slots+cellTicks rows q+(writeFrame 32 60 61 35).slots ∧
      readings mt=Function.update (cellImages rows q (readings m)) (l.frame+35) (cellOperands rows q).length := by
  let n := (reportBits cs).length
  let stream := es.flatMap TeamRAM.Event.choices++List.replicate n false
  let a : ℕ → Bool := fun i => stream[i]?.getD false
  have long : n ≤ stream.length := by simp [stream]
  have exactBits : reportBits (tapeCells a 0 cs)=stream.take n := by
    rw [tapeCells_bits]
    apply List.ext_getElem
    · simp [reportSlice,n,long]
    · intro i hi hj
      have fit : i<stream.length := by simp [reportSlice] at hi; omega
      simp [reportSlice,a,fit]
  obtain ⟨fs,u,mu,r,tr,cost,mem⟩ := prepareCellReports_runs pub mac s m l (tapeCells a 0 cs) q description
    fp zero (by simpa using seed) frame ctl (by simpa using headerRoom) raw (input a)
  have same : es.flatMap TeamRAM.Event.choices++List.replicate n false=fs.flatMap TeamRAM.Event.choices++stream.drop n := by
    rw [tr.2.1,exactBits,List.take_append_drop]
  obtain ⟨rfl,_,rfl⟩ := unique_returns (c := prepareCellReports) (by decide) run r same
  exact ⟨a,tr,cost,mem⟩

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyAllocatedInputsTape
section
/-! # The original received and allocated inputs support every possible report tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open DiagonalTallyAllocation RoutingISA

theorem tape_map {l : ReportLayout} {α : Type*} (a : ℕ → Bool) (f : ReportCell l → α)
    (same : ∀ c j, f (c.withTape a j)=f c) (cs : List (ReportCell l)) (j : ℕ) :
    (tapeCells a j cs).map f=cs.map f := by
  induction cs generalizing j <;> simp [tapeCells, *]

theorem from_cells {l : ReportLayout} (a : ℕ → Bool) (cs : List (ReportCell l)) (p : ℕ)
    {d : ReportCell l} (h : d ∈ tapeCells a p cs) : ∃ c∈cs, ∃ j, d=c.withTape a j := by
  induction cs generalizing p with
  | nil => simp [tapeCells] at h
  | cons c cs ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨c,List.mem_cons_self,p,rfl⟩
    · obtain ⟨b,hb,j,rfl⟩ := ih _ h
      exact ⟨b,.tail _ hb,j,rfl⟩

theorem from_bundles (a : ℕ → Bool) (bs : List ReportBundle) (p : ℕ) {s : ReportBundle}
    (h : s ∈ tapeBundles a p bs) : ∃ b∈bs, ∃ j, s=b.withTape a j := by
  induction bs generalizing p with
  | nil => simp [tapeBundles] at h
  | cons b bs ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨b,List.mem_cons_self,p,rfl⟩
    · obtain ⟨d,hd,j,rfl⟩ := ih _ h
      exact ⟨d,.tail _ hd,j,rfl⟩

private theorem tape_supplement (a : ℕ → Bool) (bs : List ReportBundle) (p : ℕ) :
    supplementWords (tapeBundles a p bs)=supplementWords bs := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih =>
    simp only [tapeBundles,supplementWords,List.map_cons,List.sum_cons]
    exact congrArg (fun n => 9*b.positions.length+6+n) (ih _)

private theorem tape_headers (a : ℕ → Bool) (bs : List ReportBundle) (p : ℕ) :
    (tapeBundles a p bs).flatMap (fun b => b.header.words)=bs.flatMap (fun b => b.header.words) := by
  induction bs generalizing p <;> simp [tapeBundles,ReportBundle.withTape, *]

theorem tape_Received {l : ReportLayout} {c : ReportCell l} {w description : ℕ} {m : ℕ → ℕ}
    (h : c.Received w description m) (a : ℕ → Bool) (p : ℕ) : (c.withTape a p).Received w description m := by
  refine ⟨?_,?_⟩
  · simpa only [ReportCell.withTape,tape_headers] using h.headers
  · intro b hb
    obtain ⟨d,hd,j,rfl⟩ := from_bundles a c.bundles _ hb
    obtain ⟨del,room⟩ := h.sites d hd
    exact ⟨del,⟨room.body,room.descriptionRoom,room.values,room.marked,room.padding,room.translated⟩⟩

variable {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}

/-- Replacing guessed bits changes none of the finite-index assignments, actual bank
volumes or original placement fields used by the physical allocation. -/
theorem ReportAllocation.tape (h : ReportAllocation pre post banks l cs q) (a : ℕ → Bool) (p : ℕ) :
    ReportAllocation pre post banks l (tapeCells a p cs) q := by
  refine ⟨h.bankCells,h.postCells,h.frameBefore,h.bankBefore,h.preBefore,h.headers,h.table,h.widths,
    h.supplement,h.stride,h.counters,h.gadgets,h.countWidth,h.initial,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨ix,number⟩ := h.owned
    let eqLen := tapeCells_length a p cs
    let ord := finCongr eqLen
    refine ⟨ord.toEmbedding.trans ix,?_⟩
    intro i
    have same := tape_map a ReportCell.number (fun _ _ => rfl) cs p
    have hn := congrArg (fun xs : List ℕ => xs[i.val]?) same
    have left : i.val < (tapeCells a p cs).length := i.isLt
    have right : i.val < cs.length := (ord i).isLt
    simp only [List.getElem?_map,List.getElem?_eq_getElem left,List.getElem?_eq_getElem right,
      Option.map_some,Option.some.injEq] at hn
    exact hn.trans (number (ord i))
  · intro d hd
    obtain ⟨c,hc,j,rfl⟩ := from_cells a cs p hd
    change c.external=banks.bank c.number ∧ c.supplied+(c.withTape a j).tailWidth ≤ banks.stride
    rw [ReportCell.withTape_tailWidth]
    exact h.receiving c hc
  · intro d hd
    obtain ⟨c,hc,j,rfl⟩ := from_cells a cs p hd
    simpa only [ReportCell.withTape,tape_supplement] using h.supplements c hc
  · rw [tape_map a _ (by intro c j; simp [ReportCell.withTape])]
    exact h.bundleCount
  · intro d hd b hb
    obtain ⟨c,hc,j,rfl⟩ := from_cells a cs p hd
    obtain ⟨s,hs,k,rfl⟩ := from_bundles a c.bundles _ hb
    exact h.marked c hc s hs
  · unfold teamWeighted
    rw [tape_map a _ (by intro c j; simp [ReportCell.withTape,weightedCopies])]
    exact h.uses

/-- The native traversal's original-memory precondition is valid for every report tape,
with precisely the same control words, private receipts and reserved capacities. -/
theorem ReportAllocation.cellInputs_tape (h : ReportAllocation pre post banks l cs q) (w description : ℕ)
    (m : ℕ → ℕ) (data : ReportDirectory.InputData cs w description pre.bound.bundles m)
    (site : SiteIntervals cs description banks.stride) (controlBefore : l.control+28 ≤ banks.bankStart)
    (privateEnd : ∀ c ∈ cs, c.privateWires+c.supplied+c.tailWidth<2^w)
    (width : l.fieldWidth ≤ w) (coords : l.parameters+l.gadgets<2^w) (room : post.fresh<2^w)
    (a : ℕ → Bool) (p : ℕ) : DiagonalTallyCellReports.cellInputs w description (tapeCells a p cs) q l.headers m := by
  refine (h.tape a p).cellInputs w description m data.controls ?_ ?_ ?_ controlBefore ?_ ?_ width coords room
  · have eqn := congrArg List.flatten (tape_map a ReportCell.headerWords (fun c j => c.withTape_headerWords a j) cs p)
    change (tapeCells a p cs).flatMap ReportCell.headerWords=cs.flatMap ReportCell.headerWords at eqn
    rw [eqn]
    exact data.headers
  · intro d hd
    obtain ⟨c,hc,j,rfl⟩ := from_cells a cs p hd
    exact tape_Received (data.received c hc) a j
  · intro d hd b hb
    obtain ⟨c,hc,j,rfl⟩ := from_cells a cs p hd
    obtain ⟨s,hs,k,rfl⟩ := from_bundles a c.bundles _ hb
    rw [ReportCell.withTape_tailWidth]
    exact site c hc s hs
  · intro d hd
    obtain ⟨c,hc,j,rfl⟩ := from_cells a cs p hd
    simpa only [ReportCell.withTape,tapeBundles_length] using data.ranges c hc
  · intro d hd
    obtain ⟨c,hc,j,rfl⟩ := from_cells a cs p hd
    rw [ReportCell.withTape_tailWidth]
    exact privateEnd c hc

namespace ReportDirectory

/-- Every choice tape is executable against the true published memory and the same
fixed allocation of the stable original bundle directory. -/
theorem cellInputs_tape (d : Packing.BundleDirectory.Layout) (rows : CellControlRows.Layout) (l : ReportLayout)
    (owner : Fin d.bundles → Fin d.cells) (source : Fin d.bundles → ReportBundle)
    {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout} {q : ReportCursor}
    (bind : Bindings pre d rows l) (w description : ℕ) (m : ℕ → ℕ) (counts : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)
    (rowRoom : rows.Room w) (ctl : l.ScannerControls m) (controlBefore : l.control+28 ≤ banks.bankStart)
    (ctlFrame : l.control+28 ≤ l.frame ∨ l.frame+96 ≤ l.control)
    (receipt : ∀ j, (source j).delivered l description m ∧ (source j).SiteRoom l w description)
    (width : l.fieldWidth ≤ w) (coords : l.parameters+l.gadgets < 2^w) (space : post.fresh < 2^w) :
    let mem := grouped d owner source m
    let cs := directoryCells d rows l owner source mem counts
    ReportAllocation pre post banks l cs q → SiteIntervals cs description banks.stride →
      (∀ c ∈ cs, c.privateWires+c.supplied+c.tailWidth < 2^w) →
      ∀ a : ℕ → Bool, DiagonalTallyCellReports.cellInputs w description (tapeCells a 0 cs) q l.headers
        (rows.published mem) := by
  intro mem cs alloc slots privateEnd a
  have data := physicalInput d rows l owner source bind w description m counts rowRoom ctl controlBefore
    ctlFrame receipt alloc slots
  exact alloc.cellInputs_tape w description (rows.published mem) data slots controlBefore privateEnd width coords space a 0

end ReportDirectory

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPrepReports
section
/-! # The finite report tape of a native owned-cell traversal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalResidueRAM

variable {w : ℕ} {l : ReportLayout} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Chronological gadget count digits and expanded use flags on the actual owned cells. -/
abbrev ReportTape (cs : List (ReportCell l)) := Fin (reportBits cs).length → Bool

/-- Decode only the finite stream consumed by the stage into the physically ordered cells. -/
def cellsOfTape (cs : List (ReportCell l)) (tape : ReportTape cs) :=
  tapeCells (fun i => if h : i < (reportBits cs).length then tape ⟨i,h⟩ else false) 0 cs

@[simp] theorem cellsOfTape_bits (cs : List (ReportCell l)) (tape : ReportTape cs) :
    reportBits (cellsOfTape cs tape)=List.ofFn tape := by
  rw [cellsOfTape,tapeCells_bits]
  simp [reportSlice]

/-- Physical conditions at the entry of the compiled stage. The recursive input
condition concerns only actual addresses, stored literals and numerical room. -/
structure PreparedReportInput (pub : Arg → Word w) (m : Memory w) (cs : List (ReportCell l))
    (q : ReportCursor) (description : ℕ) : Prop where
  framePointer : (pub 0).val=l.frame
  first : q.prior=0
  seeded : l.seed q cs.length (readings m)
  frameRoom : l.frame+95<2^w
  controlRoom : l.control+27<2^w
  headerRoom : l.headers+6*cs.length<2^w
  rawRoom : l.fieldWidth+l.bodyCap<2^w
  inputs : ∀ a : ℕ → Bool, cellInputs w description (tapeCells a 0 cs) q l.headers (readings m)

variable {m : Memory w} {cs : List (ReportCell l)} {q : ReportCursor} {description : ℕ}
    (seed : PreparedReportInput pub m cs q description) (mac : TeamOpcode.Macros w 8) (s : Bank w)

/-- Given a tape, the report stage has a native return whose post-memory contains
the exact guess words, sidecar bindings, physical operand arrays and their count. -/
theorem exists_reportReturn (seed : PreparedReportInput pub m cs q description) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (tape : ReportTape cs) :
    ∃ x : Returns prepareCellReports pub mac s m, let rows := cellsOfTape cs tape
      TraceOK x.val.1 (List.ofFn tape) x.val.1.length ∧
      traceCost x.val.1 ≤ prepareSetup.slots+cellTicks rows q+(writeFrame 32 60 61 35).slots ∧
      readings x.val.2.2=Function.update (cellImages rows q (readings m)) (l.frame+35) (cellOperands rows q).length := by
  obtain ⟨es,t,mt,r,tr,cost,image⟩ := prepareCellReports_runs pub mac s m l (cellsOfTape cs tape) q description
    seed.framePointer seed.first (by simpa [cellsOfTape] using seed.seeded) seed.frameRoom seed.controlRoom
    (by simpa [cellsOfTape] using seed.headerRoom) seed.rawRoom (seed.inputs _)
  exact ⟨⟨(es,t,mt),r⟩,by simpa only [cellsOfTape_bits] using tr,cost,image⟩

/-- The equivalence includes every native return, with its own chronological event
sequence, final register bank and shared memory. It works for an empty owner too. -/
noncomputable def reportReturnEquiv (seed : PreparedReportInput pub m cs q description) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) : ReportTape cs ≃ Returns prepareCellReports pub mac s m := by
  apply Equiv.ofBijective (fun tape => (exists_reportReturn seed mac s tape).choose)
  constructor
  · intro a b same
    have ha := (exists_reportReturn seed mac s a).choose_spec.1.2.1
    have hb := (exists_reportReturn seed mac s b).choose_spec.1.2.1
    dsimp only at same
    rw [same] at ha
    exact List.ofFn_injective (ha.symm.trans hb)
  · intro x
    obtain ⟨a,tr,_,_⟩ := prepareCellReports_cover pub mac s m l cs q description
      seed.framePointer seed.first seed.seeded seed.frameRoom seed.controlRoom seed.headerRoom seed.rawRoom
      seed.inputs x.property
    let tape : ReportTape cs := fun i => a i.val
    have bits : reportBits (tapeCells a 0 cs)=List.ofFn tape := by simp [tape,tapeCells_bits,reportSlice]
    let y := (exists_reportReturn seed mac s tape).choose
    have same := prepareCellReports_unique y.property x.property
      ((exists_reportReturn seed mac s tape).choose_spec.1.2.1.trans (tr.2.1.trans bits).symm)
    exact ⟨tape,Subtype.ext (Prod.ext same.1 (Prod.ext same.2.1 same.2.2))⟩

/-- Exact choice stream, charged native work and post-memory of the forward bijection. -/
theorem reportReturnEquiv_spec (tape : ReportTape cs) :
    let x := reportReturnEquiv seed mac s tape
    let rows := cellsOfTape cs tape
    TraceOK x.val.1 (List.ofFn tape) x.val.1.length ∧
      traceCost x.val.1 ≤ prepareSetup.slots+cellTicks rows q+(writeFrame 32 60 61 35).slots ∧
      readings x.val.2.2=Function.update (cellImages rows q (readings m)) (l.frame+35) (cellOperands rows q).length :=
  (exists_reportReturn seed mac s tape).choose_spec

/-- Every finite report path has positive weight, with sparse work charged to its
owned cells, original site metadata, and actual expanded weighted occurrences. -/
theorem reportReturnEquiv_weight_cost (tape : ReportTape cs) :
    let x := reportReturnEquiv seed mac s tape
    let rows := cellsOfTape cs tape
    TeamContraction.pathWeight x.val.1 = 1 ∧
      traceCost x.val.1 ≤ 54+(79+105*l.gadgets+16*(l.gadgets*l.countWidth))*rows.length+
        129*teamOriginal rows*(l.fieldWidth+1)+131*teamWeighted rows := by
  obtain ⟨tr,cost,_⟩ := reportReturnEquiv_spec seed mac s tape
  refine ⟨?_,cost.trans (prepare_sparse_charge ..)⟩
  apply List.prod_eq_one
  intro v hv
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hv
  simp [(tr.2.2 e he),TeamRAM.Sign.value]

/-- Recover the unique finite tape directly from the chronological choices of
any native return, including one obtained by cutting a longer evaluator trace. -/
theorem reportReturnEquiv_recover (x : Returns prepareCellReports pub mac s m) :
    x.val.1.flatMap TeamRAM.Event.choices=List.ofFn ((reportReturnEquiv seed mac s).symm x) := by
  have result := (reportReturnEquiv_spec seed mac s ((reportReturnEquiv seed mac s).symm x)).1.2.1
  simpa only [Equiv.apply_symm_apply] using result

/-- Finiteness of actual report paths follows from their prescribed finite choice count. -/
noncomputable abbrev reportReturnsFintype (seed : PreparedReportInput pub m cs q description)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) : Fintype (Returns prepareCellReports pub mac s m) :=
  Fintype.ofEquiv _ (reportReturnEquiv seed mac s)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPrepReportRows
section
/-! # Reindexing report returns by the actual cell count and use fields -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

private theorem redecodeBundles (a b : ℕ → Bool) (bs : List ReportBundle) (p r : ℕ) :
    tapeBundles a p (tapeBundles b r bs)=tapeBundles a p bs := by
  induction bs generalizing p r with
  | nil => rfl
  | cons c cs ih => simp [tapeBundles,ReportBundle.withTape,ReportBundle.useCount,ih]

theorem redecodeCell {l : ReportLayout} (a b : ℕ → Bool) (c : ReportCell l) (p r : ℕ) :
    (c.withTape b r).withTape a p=c.withTape a p := by simp [ReportCell.withTape,redecodeBundles]

theorem redecode {l : ReportLayout} (a b : ℕ → Bool) (cs : List (ReportCell l)) (p r : ℕ) :
    tapeCells a p (tapeCells b r cs)=tapeCells a p cs := by
  induction cs generalizing p r with
  | nil => rfl
  | cons c cs ih => simp [tapeCells,redecodeCell,ih]

private theorem recoverBundles (a : ℕ → Bool) (bs : List ReportBundle) (p : ℕ)
    (eqBits : (tapeBundles a p bs).flatMap (fun b => List.ofFn b.uses)=bs.flatMap (fun b => List.ofFn b.uses)) :
    tapeBundles a p bs=bs := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih =>
    simp only [tapeBundles,List.flatMap_cons] at eqBits ⊢
    have split := List.append_inj eqBits (by simp [ReportBundle.withTape])
    have uses := List.ofFn_injective split.1
    have same : b.withTape a p=b := by
      cases b
      simp only [ReportBundle.withTape,ReportBundle.mk.injEq,true_and]
      exact heq_of_eq uses
    rw [same,ih _ split.2]

private theorem countFields_injective {n d : ℕ} :
    Function.Injective (fun f : Fin n → Fin d → Bool => (List.ofFn fun i => List.ofFn (f i)).flatten) := by
  induction n with
  | zero => intro f g _; funext i; exact i.elim0
  | succ n ih =>
    intro f g h
    simp only [List.ofFn_succ,List.flatten_cons] at h
    obtain ⟨head,tail⟩ := List.append_inj h (by simp)
    have same := ih tail
    funext i
    exact Fin.cases (List.ofFn_injective head) (fun j => congrFun same j) i

private theorem recoverCell {l : ReportLayout} (a : ℕ → Bool) (c : ReportCell l) (p : ℕ)
    (eqBits : (c.withTape a p).bits=c.bits) : c.withTape a p=c := by
  unfold ReportCell.bits at eqBits
  have split := List.append_inj eqBits (by simp [List.length_flatten,List.map_ofFn,Function.comp_def])
  have counts := countFields_injective split.1
  have bundles := recoverBundles a c.bundles _ split.2
  cases c
  simp only [ReportCell.withTape,ReportCell.mk.injEq,true_and] at counts ⊢
  exact ⟨bundles,counts⟩

theorem recover {l : ReportLayout} (a : ℕ → Bool) (cs : List (ReportCell l)) (p : ℕ)
    (eqBits : reportBits (tapeCells a p cs)=reportBits cs) : tapeCells a p cs=cs := by
  induction cs generalizing p with
  | nil => rfl
  | cons c cs ih =>
    change (c.withTape a p).bits ++ reportBits (tapeCells a (p+c.tailWidth) cs)=c.bits ++ reportBits cs at eqBits
    obtain ⟨head,tail⟩ := List.append_inj eqBits (by simp only [ReportCell.bits_length,ReportCell.withTape_tailWidth])
    exact congrArg₂ List.cons (recoverCell a c p head) (ih _ tail)

/-- Clear the sampled gadget digits and use flags while retaining the ordered physical
cell headers, bundle geometry, original private factor strings and marked positions. -/
def eraseReportBits {l : ReportLayout} (cs : List (ReportCell l)) := tapeCells (fun _ => false) 0 cs

/-- Exactly the count and use assignments to this list of actual received cells. -/
abbrev ReportAssignments {l : ReportLayout} (cs : List (ReportCell l)) :=
  {rows : List (ReportCell l) // eraseReportBits rows=eraseReportBits cs}

/-- The native stream is bijective with all count-digit and expanded use fields on the
given immutable cells. There is one assignment per bit sequence even for zero-width
counts, unmarked bundles, empty site lists and an owner with no cells. -/
noncomputable def reportAssignmentEquiv {l : ReportLayout} (cs : List (ReportCell l)) :
    ReportTape cs ≃ ReportAssignments cs := by
  apply Equiv.ofBijective (fun tape => ⟨cellsOfTape cs tape,redecode ..⟩)
  constructor
  · intro a b eq
    have bits := congrArg (fun r : ReportAssignments cs => reportBits r.val) eq
    exact List.ofFn_injective (by simpa only [cellsOfTape_bits] using bits)
  · intro rows
    have len := congrArg (fun xs => (reportBits xs).length) rows.property
    simp only [eraseReportBits,tapeCells_bits,reportSlice,List.length_ofFn] at len
    let tape : ReportTape cs := fun i => (reportBits rows.val)[i.val]'(i.isLt.trans_eq len.symm)
    have bits : List.ofFn tape=reportBits rows.val := by
      apply List.ext_getElem
      · simpa using len.symm
      · intro i hi hj; simp [tape]
    let a : ℕ → Bool := fun i => if h : i<(reportBits cs).length then tape ⟨i,h⟩ else false
    have aligned : cellsOfTape cs tape=tapeCells a 0 rows.val := by
      change tapeCells a 0 cs=_
      rw [← redecode a (fun _ => false) cs 0 0]
      change tapeCells a 0 (eraseReportBits cs)=_
      exact (congrArg (tapeCells a 0) rows.property.symm).trans (redecode ..)
    have restored := recover a rows.val 0 (by rw [←aligned,cellsOfTape_bits,bits])
    exact ⟨tape,Subtype.ext (aligned.trans restored)⟩

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalResidueRAM

variable {w description : ℕ} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {pub : Arg → Word w} {m : Memory w}

/-- Reindex the actual program return by its chronological, physically addressed report
cells. This keeps the supplied fields in the same representation used by tallying. -/
noncomputable def assignedReportReturnEquiv (seed : PreparedReportInput pub m cs q description)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) :
    ReportAssignments cs ≃ Returns prepareCellReports pub mac s m :=
  (reportAssignmentEquiv cs).symm.trans (reportReturnEquiv seed mac s)

/-- The post-memory and chronological choice stream for an assignment use its own
gadget bits and marked-copy flags on the original rows. -/
theorem assignedReportReturnEquiv_spec (seed : PreparedReportInput pub m cs q description)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (rows : ReportAssignments cs) :
    let x := assignedReportReturnEquiv seed mac s rows
    TraceOK x.val.1 (reportBits rows.val) x.val.1.length ∧
      readings x.val.2.2=Function.update (cellImages rows.val q (readings m))
        (l.frame+35) (cellOperands rows.val q).length := by
  let tape := (reportAssignmentEquiv cs).symm rows
  have same : cellsOfTape cs tape=rows.val := congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply rows)
  have bits := (cellsOfTape_bits cs tape).symm
  obtain ⟨tr,_,image⟩ := reportReturnEquiv_spec seed mac s tape
  rw [bits,same] at tr
  rw [same] at image
  exact ⟨tr,image⟩

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0374x1
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalScheduledReportAllocation
section
/-! # One physical scanner allocation for all sampled source rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open RoutingISA DiagonalTallyAllocation


/-- A new sample of the same actual cell headers uses the same receiving
banks and the same owned-task output reservations, including for false counts. -/
theorem ReportAllocation.of_same {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {layout : ReportLayout} {cs ds : List (ReportCell layout)} {q : ReportCursor}
    (room : ReportAllocation pre post banks layout cs q) (same : eraseReportBits cs=eraseReportBits ds) :
    ReportAllocation pre post banks layout ds q := by
  let rows : ReportAssignments cs := ⟨ds,same.symm⟩
  let tape := (reportAssignmentEquiv cs).symm rows
  have eq : cellsOfTape cs tape=ds := congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply rows)
  rw [←eq]
  exact room.tape _ _

/-- Every power address read from a resampled report belongs to the original
source bundle. In particular its parameter ordinal and digit place are fixed. -/
theorem report_positions_of_same {layout : ReportLayout} {cs ds : List (ReportCell layout)}
    (same : eraseReportBits cs=eraseReportBits ds) {coordinate wordWidth : ℕ}
    (source : ∀ c∈cs, ∀ b∈c.bundles, ∀ p∈b.positions, p.parameter<coordinate ∧ p.place<wordWidth) :
    ∀ c∈ds, ∀ b∈c.bundles, ∀ p∈b.positions, p.parameter<coordinate ∧ p.place<wordWidth := by
  let rows : ReportAssignments cs := ⟨ds,same.symm⟩
  let tape := (reportAssignmentEquiv cs).symm rows
  have eq : cellsOfTape cs tape=ds := congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply rows)
  rw [←eq]
  intro c hc b hb p hp
  obtain ⟨origin,original,pos,rfl⟩ := from_cells _ cs 0 hc
  obtain ⟨bundle,member,offset,rfl⟩ := from_bundles _ origin.bundles _ hb
  exact source origin original bundle member p hp

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSpecializedDenseStep
section
/-! # Specialized profile expansion in the serializer's actual row order

The native stage sorts all incoming cables by stable row ID before choosing
interval endpoints. Apply the crossing on that very layout, then reindex
the successor by its physical output storage. All layouts and history
indices belong to the reference field, whereas the scalar entries used by
the private tables can lie in the finite field of the chosen branch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.DenseReplay

open Crossing Shortening Adaptive Packing PackedHistoryCircuit.Normalized
open scoped BigOperators Classical

set_option maxHeartbeats 2000000

variable {D m k d next exp : ℕ} [NeZero D] {I P B : Type} [Fintype I] [Fintype B]
    {bits : P → ℕ} {Team Param Gadget K E : Type} [Fintype Team] [Fintype Param]
    [Field K] [Field E] {child : Fin k → PlacedPack D P bits K I d}

variable (s : Stage m B next child) (input : ∀ i, Tracked Team Param Gadget exp (child i).pack.layout)

/-- Merge the child tags with the child index retained on every power position. -/
noncomputable def merged : Tracked (Fin k × Team) Param Gadget exp (raw child).layout :=
  ⟨Network.parallelTables (fun i => (child i).pack.layout) (fun i => (input i).tags),
    PowerWords.parallel (fun i => (input i).tags) (fun i => (input i).words)⟩

/-- The tagged input at the slots where the public interval allocator reads it. -/
noncomputable def ordered : Tracked (Fin k × Team) Param Gadget exp s.input.layout :=
  (Storage.dense (raw child).layout s.slot).tracked (merged input)

variable (e : PaidIdentity K D m) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget)

/-- The tags and full power words on the sorted-stage output at this public profile. -/
noncomputable def stageOutput (q : s.Index e) :
    Tracked (Fin k × Team) Param Gadget exp (s.result e q).pack.layout := by
  let tags := ordered s input
  let src : Pack D (Fin k × P) (fun z => bits z.2) (Entry Param Gadget) := ⟨s.input.layout,tags.tags⟩
  exact ⟨(roundTags src s.label s.perm (e.specialize y hy) pos s.orient (0,false) q).table,
    roundWords src s.label s.perm (e.specialize y hy) pos s.orient (0,false) tags.words q⟩

/-- Sum of the actual sorted-profile outputs over the specialized field. -/
theorem stage_sum (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (x : Ports fun z : Fin k × P => bits z.2) :
    (∏ i, ((input i).valued values).tensor (fun p => x (i,p))) =
      ∑ q : s.Index e, ((stageOutput s input e y hy pos q).valued values).tensor x := by
  let tags := ordered s input
  let src : Pack D (Fin k × P) (fun z => bits z.2) (Entry Param Gadget) := ⟨s.input.layout,tags.tags⟩
  refine (Network.parallel_value (fun i => (child i).pack.layout)
    (fun i v z p => interpret values ((input i).tags v z p)) x).symm.trans ?_
  refine ((Storage.dense (raw child).layout s.slot).tracked_tensor (merged input) values x).symm.trans ?_
  refine (roundTags_sum src s.label s.perm (e.specialize y hy) pos s.orient (0,false) values lookup x).trans ?_
  apply Finset.sum_congr _ (fun _ _ => rfl)
  exact congrArg (@Fintype.elems (s.Index e)) (Subsingleton.elim _ _)

end Diagonal.CellEntries.DenseReplay

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryDenseReady
section
/-! # Reading the complete saved cable directory at a normalized physical node

The physical table carries both the segment fields and a separate presence
column. Dense saving preserves the sparse public queries at their exact row
numbers, including the queries for zero-width occupied cables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Packing Shortening Epoch Catalog StaticRows PublicRelative PublicSegments
open scoped Classical BorderVNP.Epoch.Cube

variable {D lev V E w : ℕ} {K : Type*} {P Data : Type} {bits : P → ℕ}

/-- The public site and cable addresses and the site reserved for each virtual row. -/
structure Directory (p : PlacedPack D P bits K (Cube D) lev) (V E : ℕ) where
  /-- Injective site names in the prepared rectangle. -/
  sites : p.pack.layout.Site ↪ Fin V
  /-- Injective cable names in the prepared rectangle. -/
  cables : p.pack.layout.Edge ↪ Fin E
  /-- Site used by the dummy loop at each vacant cable slot. -/
  dummy : Fin E → p.pack.layout.Site

namespace Directory

variable {p : PlacedPack D P bits K (Cube D) lev} (a : Directory p V E)
    (S : Finset (HyperbolicHost (Cube D)))
    (field : PublicSegments.FieldBit (↥S) (Cube D) (lev+1) → Data)

/-- The charged geometry and the independently readable presence column of a stored pack. -/
structure Reads (x : Fin E ⊕ Raw Data V E w w → Bool) : Prop where
  /-- Catalog membership, exact site payload, pointers, widths and charge for the next classifier. -/
  geometry : SegmentReady S p.pack.layout a.sites a.cables a.dummy p.site field p.charged (x ∘ Sum.inr)
  /-- Presence is read independently of charge and width. -/
  present : ∀ j, x (.inl j) = true ↔ j ∈ Set.range a.cables

/-- The same physical rows after saving the pack in dense cable order. -/
noncomputable def dense : Directory (p.dense a.cables) V E :=
  ⟨a.sites,PublicEndpoints.densePublicRows p.pack.layout a.cables,a.dummy⟩

/-- Saving the cable order preserves every actual site name. -/
theorem dense_sites : a.dense.sites = a.sites := rfl

/-- The densely saved cable retains precisely its original stable sparse row. -/
theorem dense_cable (z : p.pack.layout.Edge) :
    a.dense.cables (Names.denseSlot p.pack.layout a.cables z) = a.cables z :=
  PublicEndpoints.densePublicRows_slot p.pack.layout a.cables z

/-- On every assignment the ready table continues to describe the densely stored successor. -/
theorem reads_dense {x : Fin E ⊕ Raw Data V E w w → Bool} (h : a.Reads S field x) :
    a.dense.Reads S field x := by
  refine ⟨PublicParallel.dense_ready h.geometry,?_⟩
  intro j
  exact (h.present j).trans (by
    change j ∈ Set.range a.cables ↔ j ∈ Set.range (PublicEndpoints.densePublicRows p.pack.layout a.cables)
    rw [PublicEndpoints.densePublicRows_range])

end Directory

noncomputable def sewnRows {D m nEdges nSeeds : ℕ} [NeZero D] {K : Type*} [Field K]
    {P A : Type} [Fintype A] {bits : P → ℕ} (e : PaidIdentity K D m) (N : Pack D P bits K)
    (label : N.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (orient : N.layout.Edge → Bool)
    (hist : CombiningStep.Counts e N label perm) (old : N.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds) :
    (CombiningStep.output e N label perm orient (0,false) hist).layout.Edge ↪ Fin (edgeCapacity e nEdges nSeeds) :=
  outputRows e N label perm orient (0,false) hist old seed

namespace Stage

variable {m copies d d' nSeeds nSites : ℕ} [NeZero D] [Field K] {B : Type} [Fintype B]
    {child : Fin copies → PlacedPack D P bits K (Cube D) d} (s : Stage m B d' child)
    (e : PaidIdentity K D m)

set_option maxHeartbeats 1600000 in
/-- Exact saved directory at a histogram of the densely sorted physical stage.
Its cable rows are the actual old-band, hook, residual and bank candidates of
the successor serializer. -/
noncomputable def directory (old : (raw child).layout.Site ↪ Fin nSites)
    (seed : ((Cube D → Deck (d'+1)) × B) ↪ Fin nSeeds)
    (dummy : Fin (edgeCapacity e s.rowCount nSeeds) →
      SiteShape e s.input ((Cube D → Deck (d'+1)) × B))
    (hist : s.Index e) :
    Directory (s.result e hist) (siteCapacity e nSites nSeeds) (edgeCapacity e s.rowCount nSeeds) :=
  by
    let N := s.input
    let out := CombiningStep.output e N s.label s.perm s.orient (0,false) hist
    let cols : N.layout.Edge ↪ Fin s.rowCount := CutCircuit.denseRows (raw child).layout s.slot
    refine ⟨?_,?_,?_⟩
    · change SiteShape e N _ ↪ Fin _
      exact siteRows e N old seed
    · change out.layout.Edge ↪ Fin _
      exact sewnRows e N s.label s.perm s.orient hist cols seed
    · exact dummy

/-- The old vertices and new bank sites are stored at exactly the row numbers
computed by the public site directory. These names are unaffected by the
subsequent dense cable save. -/
theorem directory_sites (old : (raw child).layout.Site ↪ Fin nSites)
    (seed : ((Cube D → Deck (d'+1)) × B) ↪ Fin nSeeds)
    (dummy : Fin (edgeCapacity e s.rowCount nSeeds) → SiteShape e s.input ((Cube D → Deck (d'+1)) × B))
    (hist : s.Index e) : (s.directory e old seed dummy hist).sites = siteRows e s.input old seed := rfl

/-- Stable numeric cable row, with the actual sorted old cable, cut band,
or seed-template cable used by the native serializer. -/
noncomputable def cableNumber (seed : ((Cube D → Deck (d'+1)) × B) ↪ Fin nSeeds)
    (hist : s.Index e) (z : (s.result e hist).pack.layout.Edge) : ℕ :=
  (outputRows e s.input s.label s.perm s.orient (0,false) hist
    (CutCircuit.denseRows (raw child).layout s.slot) seed z).val

/-- The actual saved directory uses the serializer's numeric cable rows. -/
theorem directory_cableNumber (old : (raw child).layout.Site ↪ Fin nSites)
    (seed : ((Cube D → Deck (d'+1)) × B) ↪ Fin nSeeds)
    (dummy : Fin (edgeCapacity e s.rowCount nSeeds) → SiteShape e s.input ((Cube D → Deck (d'+1)) × B))
    (hist : s.Index e) (z : (s.result e hist).pack.layout.Edge) :
    ((s.directory e old seed dummy hist).cables z).val = s.cableNumber e seed hist z := rfl

end Stage
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedNamedEndpointTransport
section
/-! # Recovering the pre-save endpoints from the real node output

The stable sparse cable name travels with each cable through the second
dense sort. The saved pointer and width words therefore describe the
original combining step as well as its stored presentation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddressCircuit

/-- Select the endpoint and metadata pins of a physical field table from a
common source that also exposes the old operands and histogram. -/
def Fields.mapPins {s e p c d k w : ℕ} {σ τ : Type*} (F : Fields s e p c d k w σ) (select : σ → τ) :
    Fields s e p c d k w τ where
  sites := F.sites
  cells := F.cells
  owner i := select ∘ F.owner i
  ptr i := select ∘ F.ptr i
  edgeWidth i := select ∘ F.edgeWidth i
  auxWidth i := select ∘ F.auxWidth i
  portWidth i := select ∘ F.portWidth i

/-- Change only the types of the scheduled site and cable rectangles. -/
def Fields.castRect {V E np C d k w V' E' : ℕ} {σ : Type*}
    (f : Fields V E np C d k w σ) (hv : V = V') (he : E = E') : Fields V' E' np C d k w σ := by
  subst V'; subst E'
  exact f

/-- Scheduled rectangle transport preserves the numeric site key at every
row, including the unused site rows. -/
theorem Fields.castRect_site {V E np C d k w V' E' : ℕ} {σ : Type*}
    (f : Fields V E np C d k w σ) (hv : V = V') (he : E = E') (i : Fin V') :
    ((f.castRect hv he).sites i).val = (f.sites (Fin.cast hv.symm i)).val := by
  subst V'; subst E'; rfl

end Packing.CellAddressCircuit

namespace Packing.Inherited.Views

open Crossing Shortening Shortening.PublicEndpoints Cover Epoch PackedHistoryCircuit.Normalized CellAddressCircuit ParseBatchSort
open scoped Classical BorderVNP.Epoch.Cube

variable {D V E np C d k w lev : ℕ} {P K σ : Type} {bits : P → ℕ}
variable (p saved : PlacedPack D P bits K (Cube D) lev) (dir : Directory p V E) (names : Directory saved V E)
variable (F : Fields V E np C d k w σ) (port : P ↪ Fin np)

/-- Reading the selected public operands in a combined frame gives the same
endpoint receipt on the combined input assignment. -/
theorem EndpointData.mapPins {N : Network D P bits} {v : N.Site ↪ Fin V} {a : N.Edge ↪ Fin E}
    {τ : Type*} {x : σ → Bool} (select : σ → τ) (y : τ → Bool) (same : y ∘ select = x)
    (h : EndpointData N F v a port x) : EndpointData N (F.mapPins select) v a port y := by
  subst x
  exact ⟨h.src,h.dst,h.attach,h.edge,h.port,h.edgeHole,h.portHole⟩

/-- Undo the actual dense save, preserving every cable's sparse name,
endpoints and width, all attached ports, and every unoccupied row. -/
theorem EndpointData.of_named_save {x : σ → Bool} (stored : saved = p.dense dir.cables) (hs : HEq names dir.dense)
    (h : EndpointData saved.pack.layout F names.sites names.cables port x) :
    EndpointData p.pack.layout F dir.sites dir.cables port x := by
  subst saved
  cases eq_of_heq hs
  let N := p.pack.layout
  let old (z : N.Edge) := Names.denseSlot N dir.cables z
  have same (z : N.Edge) : dir.dense.cables (old z) = dir.cables z := dir.dense_cable z
  constructor
  · intro z
    have src : (p.dense dir.cables).pack.layout.src (old z) = N.src z := Names.src_slot N _ _ z
    exact (congrArg (fun a => value (x ∘ F.ptr (.inl (.inl a)))) (same z).symm).trans
      ((h.src (old z)).trans (congrArg (fun a => (F.sites (dir.sites a)).val) src))
  · intro z
    have dst : (p.dense dir.cables).pack.layout.dst (old z) = N.dst z := Names.dst_slot N _ _ z
    exact (congrArg (fun a => value (x ∘ F.ptr (.inl (.inr a)))) (same z).symm).trans
      ((h.dst (old z)).trans (congrArg (fun a => (F.sites (dir.sites a)).val) dst))
  · exact h.attach
  · intro z
    have width : (p.dense dir.cables).pack.layout.width (old z) = N.width z := Names.width_slot N _ _ z
    exact (congrArg (fun a => value (x ∘ F.edgeWidth a)) (same z).symm).trans ((h.edge (old z)).trans width)
  · exact h.port
  · intro i hi
    apply h.edgeHole i
    rintro ⟨a,rfl⟩
    obtain ⟨z,rfl⟩ := (Names.denseSlot N dir.cables).surjective a
    exact hi ⟨z,(same z).symm⟩
  · exact h.portHole

/-- Numeric agreement of the two row assignments transports every physical
endpoint to the original emitter's static rectangles. -/
theorem EndpointData.castRect {N : Network D P bits} {V' E' : ℕ} {v : N.Site ↪ Fin V} {a : N.Edge ↪ Fin E}
    {v' : N.Site ↪ Fin V'} {a' : N.Edge ↪ Fin E'} {x : σ → Bool} (hv : V = V') (he : E = E')
    (hnv : ∀ i, (v i).val = (v' i).val) (hne : ∀ i, (a i).val = (a' i).val)
    (h : EndpointData N F v a port x) : EndpointData N (F.castRect hv he) v' a' port x := by
  subst V'; subst E'
  have eqv : v = v' := DFunLike.ext _ _ fun i => Fin.ext (hnv i)
  have eqa : a = a' := DFunLike.ext _ _ fun i => Fin.ext (hne i)
  subst v'; subst a'; exact h

end Packing.Inherited.Views

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedReportCableTransport
section
/-! # Reindexing the issued report fields to the native cable rectangle

The geometry export counts the sewn cables in its own sparse array.  The signed
arena reserves that same number of cable rows.  Transport along this equality
preserves the branch representation and the absolute addresses of its output.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Crossing CellAddressCircuit CellAddressPhysical VPVNP.VerifierNetwork

variable {s m m' n C d k w : ℕ} {σ : Type*} {F : Fields s m n C d k w σ}

/-- Transport of the cable rectangle preserves the entire embedding of cell codes. -/
@[simp] theorem CellAddressCircuit.Fields.castRect_cells (he : m = m') :
    (F.castRect rfl he).cells = F.cells := by
  subst m'
  rfl

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
    {cell : N.Site → Fin C} {aux : N.Site → ℕ} {sites : N.Site ↪ Fin s}
    {edges : N.Edge ↪ Fin m} {ports : P ↪ Fin n} {x : σ → Bool}

/-- Every actual cable keeps its ordinal and the transported fields represent
the same sites, endpoints, widths and holes. -/
theorem CellAddressPhysical.Represents.castCables (he : m = m')
    (h : Represents N cell aux sites edges ports F x) :
    Represents N cell aux sites (edges.trans (finCongr he).toEmbedding) ports (F.castRect rfl he) x := by
  subst m'
  exact h

namespace RoutingOutputs

open VPVNP.BurstRAM GeometryFrameEncoding ParseBatchSort DiagonalResidueRAM

variable [Fintype σ] {J A o W : ℕ} {old : Fin J → Fin s} {live : Fin A → Fin n} {origin : ℕ}

/-- The issued word-addressed RAM image is also the image of the reindexed fields. -/
theorem Image.castCables (he : m = m') {mem : ℕ → ℕ} (h : Image F old live x origin mem) :
    Image (F.castRect rfl he) old live x origin mem := by
  subst m'
  exact h

/-- The report's private staging and internal-wire views form exactly the
same output frame after the cable rectangle is reindexed. -/
theorem castCables_withPrivateViews (he : m = m') (rest : Frame σ (Outputs o w)) :
    withPrivateViews (F.castRect rfl he) old rest = withPrivateViews F old rest := by
  subst m'
  rfl

/-- Reuse the word receipt of the geometry program at every appended output,
including the absolute offset past the original triples and routing arrays. -/
theorem castCables_privateWords (he : m = m') {mem : ℕ → Word W} {rest : Frame σ (Outputs o w)}
    (h : ∀ i : Fin ((C+(J+C))+o),
      mem (origin+m*3+count m C J A+i.val) =
        word W (value fun j => (withPrivateViews F old rest).eval x (.inl (i,j)))) :
    ∀ i : Fin ((C+(J+C))+o), mem (origin+m'*3+count m' C J A+i.val) =
      word W (value fun j => (withPrivateViews (F.castRect rfl he) old rest).eval x (.inl (i,j))) := by
  subst m'
  exact h

end RoutingOutputs

end Packing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedReportPrivateWords
section
/-! # Word readback of the private views on a report with no trailing outputs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddressCircuit GeometryFrameEncoding VPVNP.BurstRAM VPVNP.VerifierNetwork
open RoutingISA DiagonalResidueRAM ParseBatchSort

variable {s m n C d k w J A W : ℕ} {σ : Type*} [Fintype σ] {F : Fields s m n C d k w σ}
    {old : Fin J → Fin s} {x : σ → Bool} {origin : ℕ} {mem : Memory W}

/-- When all the appended words are private fields, the original native
readback gives the full word array used by the report continuation. -/
theorem privateWords_without_tail (rest : Frame σ (Outputs 0 w))
    (saved : ∀ i : Fin (C+(J+C)), readings mem (origin+m*3+count m C J A+i.val) =
      value (fun j => (privateViews F old).eval x (i,j))) :
    ∀ i : Fin ((C+(J+C))+0), mem (origin+m*3+count m C J A+i.val) =
      word W (value fun j => (withPrivateViews F old rest).eval x (.inl (i,j))) := by
  intro i
  let j : Fin (C+(J+C)) := i
  change mem (origin+m*3+count m C J A+(j.castAdd 0).val) =
    word W (value fun z => (withPrivateViews F old rest).eval x (.inl (j.castAdd 0,z)))
  simp only [withPrivateViews,GeometryOutput.prepend_first,Fin.val_castAdd]
  rw [←saved j]
  apply Fin.ext
  exact (Nat.mod_eq_of_lt (mem _).isLt).symm

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalHostReportRectangles
section
/-! # Reading original host geometry through the planner's cable rectangle -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Crossing CellAddressCircuit CellAddressPhysical VPVNP.VerifierNetwork

variable {s m m' n C d k w : ℕ} {σ : Type*} {F : Fields s m n C d k w σ}
    {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits} {cell : N.Site → Fin C}
    {aux : N.Site → ℕ} {sites : N.Site ↪ Fin s} {edges : N.Edge ↪ Fin m} {ports : P ↪ Fin n}
    {x : σ → Bool}

/-- A native table represented after the checked cable reindexing still
represents the same original sparse identifiers. -/
theorem CellAddressPhysical.Represents.of_castCables (same : m=m')
    (h : Represents N cell aux sites (edges.trans (finCongr same).toEmbedding) ports (F.castRect rfl same) x) :
    Represents N cell aux sites edges ports F x := by
  subst m'
  exact h

namespace RoutingOutputs

open VPVNP.BurstRAM GeometryFrameEncoding ParseBatchSort DiagonalResidueRAM

/-- The complete physical geometry image before the canonical placement is
also the image of the original network rectangle. -/
theorem Image.of_castCables [Fintype σ] (same : m=m') {J A : ℕ} {old : Fin J → Fin s}
    {live : Fin A → Fin n} {origin : ℕ} {mem : ℕ → ℕ}
    (h : Image (F.castRect rfl same) old live x origin mem) : Image F old live x origin mem := by
  subst m'
  exact h

end RoutingOutputs
end Packing

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.W0003a
section


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryDenseReconstruction
section
/-! # Reconstructing the actual sorted physical successor and its saved state

The compiled pass is chosen at the public capacities before the input packs,
moved cable labels, placement, or histogram. Its single flag tests the actual
count tuple. For that tuple its output is a ready occupied segment table of
the physically produced and densely saved successor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Cover Cover.AddressCircuit Crossing Epoch Packing Shortening Catalog StaticRows CombiningStep
open BankCircuit PublicRelative PublicSegments VPVNP.VerifierNetwork ParseBatchSort DirectoryCircuit
open scoped Classical BorderVNP.Epoch.Cube

variable {D m q : ℕ} [NeZero D] {K : Type*} [Field K]
    (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost (Cube D)))

set_option maxHeartbeats 2000000 in
/-- One Boolean frame on the genuinely occupied rows, uniformly over the disjoint
child inputs and the selection of each public profile at those inputs. -/
theorem reconstruct_saved (hm : 0 < m) :
    ∃ C E C' E' G H : ℕ, ∀ {B P : Type} [Fintype B] {bits : P → ℕ}
      (d lev prior copies nSites M nSeeds k w : ℕ), 1 ≤ d → (hl : lev+1 = d+2*pat.depth) →
      let Seed := (Cube D → Deck (lev+1)) × B
      ∀ {σ : Type} [Fintype σ] (pins : PublicPopulation.Pins (Fin M) σ k w) (col : Columns σ M D w)
      (code : Seed ↪ Fin (2^k)) (seed : Seed ≃ Fin nSeeds) (perm : Fin D → Equiv.Perm Seed)
      (guess : Seed → Fin e.count → Fin w → σ) (home : Fin nSites → Fin copies)
      (geo : Frame σ (BatchPorts q pat S d copies nSites nSeeds)),
      nSeeds ≤ 2^w → siteCapacity e nSites nSeeds ≤ 2^w → edgeCapacity e M nSeeds ≤ 2^w →
      let Data := ProductSlots q (d+2*pat.depth) ⊕ ↥(pat.nextSites e S)
      ∃ f : Frame σ ((Fin (edgeCapacity e M nSeeds) ⊕
          Raw Data (siteCapacity e nSites nSeeds) (edgeCapacity e M nSeeds) w w) ⊕ Unit),
        f.size ≤ geo.size + roundSourceCost (Fintype.card Seed) D M k w C E C' E' e.count
          (PublicPopulation.offsets pins).size (PublicPopulation.frame pins code).size +
          ((1+siteCapacity e nSites nSeeds)*G*(d+1)^H +
            (PublicEndpoints.Successor.cost e M nSeeds w + 3*edgeCapacity e M nSeeds)) ∧
      ∀ (child : Fin copies → PlacedPack D P bits K (Cube D) prior)
        (slot : (raw child).layout.Edge ↪ Fin M) (bin : (raw child).layout.Edge → Option Seed)
        (positive : (raw child).layout.Edge → Bool)
        (g : Placement (m := m) (densePack (raw child) slot) (CutCircuit.denseBin (raw child).layout slot bin)
          perm (Cube D) (SurfaceHost (Cube D) (lev+1))),
        let s : Stage m B lev child := ⟨M,slot,bin,perm,positive,g⟩
        ∀ (old : (raw child).layout.Site ↪ Fin nSites)
          (dummy : Fin (edgeCapacity e M nSeeds) → SiteShape e s.input Seed) (x : σ → Bool),
          Ready e pins col code seed (raw child) bin positive old slot dummy x →
          (f.eval x (.inr ()) = true ↔ Accepted e s.matched (fun a t l => x (guess a t l))) ∧
          ∀ (p : PublicPlacement pat S s.input s.label s.perm lev s.placed),
            PlacementReads s.input s.label s.perm enum pat S home s.placed p old seed.toEmbedding (geo.eval x) →
            ∀ (hist : s.Index e), (∀ a t, (hist a).val t = value (fun j => x (guess a t j))) →
              (s.directory e old seed.toEmbedding dummy hist).dense.Reads (pat.nextSites e S)
                (segmentField enum (pat.nextSites e S) hl) (f.eval x ∘ Sum.inl) := by
  obtain ⟨C,E,C',E',G,H,make⟩ := checked_geometry_frames enum pat e S hm
  refine ⟨C,E,C',E',G,H,?_⟩
  intro B P _ bits d lev prior copies nSites M nSeeds k w hd hl Seed σ _ pins col code seed perm guess home geo hn hs hc Data
  obtain ⟨f,hf,check⟩ := make (A := Seed) (P := Fin copies × P) (bits := fun i => bits i.2) d hd
    copies nSites M nSeeds k w pins col code seed perm guess home geo hn hs hc
  refine ⟨f,hf,?_⟩
  intro child slot bin positive g s old dummy x hx
  obtain ⟨flag,next⟩ := check (raw child) bin positive old slot x dummy hx
  refine ⟨flag,?_⟩
  intro pub reads hist histValue
  have h := next lev hl g pub reads (0,false) hist histValue
  exact Directory.reads_dense _ _ _ ⟨h.1,h.2⟩

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicDenseReceiptKernel
section
/-! # One physical cut, guarded by the guessed count words

The actual computed numeric directory and site mover share a single prefix.
The separate input block contains exactly the profile count bits. All
successor fields, the presence column and the validity bit are produced on
the saved physical ordering of the selected dense crossing.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicDenseReceipt

open Cover Cover.Frame Cover.AddressCircuit Crossing Epoch Catalog StaticRows CombiningStep
open PreparedBins PublicSegments PublicRelative Packing DirectoryCircuit PublicDirectory
open BankCircuit VPVNP.VerifierNetwork ParseBatchSort BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

/-- Reindex the physical numeric directory operand wires. -/
def mapPins {U σ τ : Type*} {k w : ℕ} (f : σ → τ) (p : PublicPopulation.Pins U σ k w) :
    PublicPopulation.Pins U τ k w where
  active := f ∘ p.active
  key u := f ∘ p.key u
  width u := f ∘ p.width u

/-- Reindex the old cable directory operand wires. -/
def mapColumns {σ τ : Type*} {M D w : ℕ} (f : σ → τ) (c : Columns σ M D w) : Columns τ M D w where
  occupied := f ∘ c.occupied
  positive := f ∘ c.positive
  endpoint u s := f ∘ c.endpoint u s
  padding r := f ∘ c.padding r

/-- Reindexing the physical operands along a wire inclusion preserves every
numeric, presence and padding assertion. -/
theorem ready_map {D m M V seeds k w : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
    {σ τ : Type*} {A : Type} {P : Type*} {bits : P → ℕ}
    (f : σ → τ) (p : PublicPopulation.Pins (Fin M) σ k w) (c : Columns σ M D w)
    (code : A ↪ Fin (2^k)) (seed : A ≃ Fin seeds) (N : Pack D P bits K)
    (bin : N.layout.Edge → Option A) (orient : N.layout.Edge → Bool)
    (old : N.layout.Site ↪ Fin V) (slot : N.layout.Edge ↪ Fin M)
    (dummy : Fin (edgeCapacity e M seeds) → SiteShape e (densePack N slot) A)
    (x : τ → Bool) (h : Ready e p c code seed N bin orient old slot dummy (x ∘ f)) :
    Ready e (mapPins f p) (mapColumns f c) code seed N bin orient old slot dummy x :=
  ⟨⟨h.population.active,h.population.absent,h.population.address,h.population.width⟩,
    h.room,h.widths,h.occupied,h.orientation,h.endpoints,h.padding⟩

/-- Source-independent tuple of guessed profile words. -/
abbrev Words (A : Type*) (terms w : ℕ) := A × Fin terms × Fin w

/-- Pair the common computed directory with the raw guess wires. Each
computed prefix gate appears just once. -/
noncomputable def withWords {X Table Geo W : Type*} [Fintype X] [Fintype Table] [Fintype Geo] [Fintype W]
    (f : Frame X (Table ⊕ Geo)) : Frame (X ⊕ W) ((Table ⊕ Geo) ⊕ W) :=
  parallelFrame (f.subst (Frame.initial Sum.inl)) (Frame.initial Sum.inr)

/-- Appending the guesses uses the very same gates. -/
theorem withWords_size {X Table Geo W : Type*} [Fintype X] [Fintype Table] [Fintype Geo] [Fintype W]
    (f : Frame X (Table ⊕ Geo)) : (withWords (W := W) f).size = f.size := by simp [withWords]

/-- Exact input interpretation of the checked dense successor. -/
theorem withWords_eval {X Table Geo W : Type*} [Fintype X] [Fintype Table] [Fintype Geo] [Fintype W]
    (f : Frame X (Table ⊕ Geo)) (x : X → Bool) (word : W → Bool) :
    (withWords f).eval (Sum.elim x word) = Sum.elim (f.eval x) word := by
  funext j
  rcases j with j | j
  · simp only [withWords,parallelFrame_eval_inl,Frame.subst_eval,Sum.elim_inl]
    congr 1
    funext i
    simp
  · simp [withWords]

variable {D m q : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D) (S : Finset (HyperbolicHost (Cube D)))

set_option maxHeartbeats 2000000 in
/-- The shared numeric and geometric preparation is used exactly once before
checking the count guesses and saving the occupied successor rows. -/
theorem prepared_frames (hm : 0 < m) :
    ∃ C E C' E' G H : ℕ, ∀ {B P : Type} [Fintype B] {bits : P → ℕ}
      (d lev prior copies V M seeds k w : ℕ), 1 ≤ d → (hl : lev+1=d+2*pat.depth) →
      let A := (Cube D → Deck (lev+1)) × B
      let Geo := BatchPorts q pat S d copies V seeds
      let Data := ProductSlots q (d+2*pat.depth) ⊕ ↥(pat.nextSites e S)
      ∀ {X Table : Type} [Fintype X] [Fintype Table] (pre : Frame X (Table ⊕ Geo))
        (p : PublicPopulation.Pins (Fin M) Table k w) (col : Columns Table M D w)
        (code : A ↪ Fin (2^k)) (seed : A ≃ Fin seeds) (perm : Fin D → Equiv.Perm A)
        (home : Fin V → Fin copies),
        seeds ≤ 2^w → siteCapacity e V seeds ≤ 2^w → edgeCapacity e M seeds ≤ 2^w →
        let route : Table → (Table ⊕ Geo) ⊕ Words A e.count w := Sum.inl ∘ Sum.inl
        ∃ f : Frame (X ⊕ Words A e.count w) ((Fin (edgeCapacity e M seeds) ⊕
            Raw Data (siteCapacity e V seeds) (edgeCapacity e M seeds) w w) ⊕ Unit),
          f.size ≤ pre.size + roundSourceCost (Fintype.card A) D M k w C E C' E' e.count
            (PublicPopulation.offsets (mapPins route p)).size (PublicPopulation.frame (mapPins route p) code).size +
            ((1+siteCapacity e V seeds)*G*(d+1)^H + (PublicEndpoints.Successor.cost e M seeds w+3*edgeCapacity e M seeds)) ∧
          ∀ (child : Fin copies → PlacedPack D P bits K (Cube D) prior)
            (slot : (raw child).layout.Edge ↪ Fin M) (bin : (raw child).layout.Edge → Option A)
            (pos : (raw child).layout.Edge → Bool)
            (g : Placement (m := m) (densePack (raw child) slot) (CutCircuit.denseBin (raw child).layout slot bin)
              perm (Cube D) (SurfaceHost (Cube D) (lev+1))),
            let s : Stage m B lev child := ⟨M,slot,bin,perm,pos,g⟩
            ∀ (old : (raw child).layout.Site ↪ Fin V) (dummy : Fin (edgeCapacity e M seeds) → SiteShape e s.input A)
              (x : X → Bool) (z : Words A e.count w → Bool),
              Ready e p col code seed (raw child) bin pos old slot dummy (pre.eval x ∘ Sum.inl) →
              let y := f.eval (Sum.elim x z)
              (y (.inr ()) = true ↔ Accepted e s.matched (fun a t j => z (a,t,j))) ∧
              ∀ (pub : PublicPlacement pat S s.input s.label s.perm lev s.placed),
                PlacementReads s.input s.label s.perm enum pat S home s.placed pub old seed.toEmbedding (pre.eval x ∘ Sum.inr) →
                ∀ (hist : s.Index e), (∀ a t, (hist a).val t = value (fun j => z (a,t,j))) →
                  (s.directory e old seed.toEmbedding dummy hist).dense.Reads (pat.nextSites e S)
                    (segmentField enum (pat.nextSites e S) hl) (y ∘ Sum.inl) := by
  obtain ⟨C,E,C',E',G,H,make⟩ := reconstruct_saved enum pat e S hm
  refine ⟨C,E,C',E',G,H,?_⟩
  intro B P instB bits d lev prior copies V M seeds k w hd hl A Geo Data X Table instX instTable pre
    p col code seed perm home hn hv he route
  let full := (Table ⊕ Geo) ⊕ Words A e.count w
  let geo : Frame full Geo := Frame.initial (Sum.inl ∘ Sum.inr)
  let word := fun (a : A) (t : Fin e.count) (j : Fin w) => (Sum.inr (a,t,j) : full)
  obtain ⟨check,hs,out⟩ := make d lev prior copies V M seeds k w hd hl (mapPins route p) (mapColumns route col)
    code seed perm word home geo hn hv he
  let f := check.subst (withWords pre)
  refine ⟨f,?_,?_⟩
  · simp only [f,Frame.subst_size,withWords_size]
    simp only [geo,Frame.initial_size,zero_add] at hs
    simpa only [Nat.add_assoc] using Nat.add_le_add_left hs pre.size
  intro child slot bin pos g s old dummy x z ready y
  let b : full → Bool := Sum.elim (pre.eval x) z
  have right : geo.eval b = pre.eval x ∘ Sum.inr := by funext j; simp [geo,b]
  have yread : y = check.eval b := by funext j; rw [show y j=f.eval (Sum.elim x z) j from rfl,Frame.subst_eval,withWords_eval]
  have rr := ready_map e route p col code seed (raw child) bin pos old slot dummy b ready
  obtain ⟨flag,next⟩ := out child slot bin pos g old dummy b rr
  rw [yread]
  refine ⟨flag,?_⟩
  intro pub hgeo hist vals
  rw [← right] at hgeo
  exact next pub hgeo hist vals

end Shortening.PublicDenseReceipt

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicDenseReceiptTransport
section
/-! # Passing the same physical labels and raw wires to the circuit depth -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicDenseReceipt

open Cover Cover.Frame Cover.AddressCircuit Crossing Epoch Catalog PreparedBins
open PublicSegments PublicRelative PackMotions Packing Hecke PublicPopulation PublicDirectory DirectoryCircuit StaticRows
open scoped Classical BorderVNP.Epoch.Cube

/-- Reading a classified table at an equal depth preserves its chosen lifts and kinds. -/
theorem physical_atLevel {D q copies V E k w a b : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D) {Data P : Type} {bits : P → ℕ} {K : Type*}
    (field : FieldBit (↥S) (Cube D) a → Data) (input : Fin copies → Pack D P bits K)
    (active : ∀ i, (input i).layout.Edge → Bool)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) a) (L : Labels B input active sites)
    (slot : (parallelPacks input).layout.Edge ↪ Fin E) (x : Classified Data (↥B.types) V E k w → Bool)
    (ha : 0<a) (level : a=b) (read : PhysicalReads B enum ha field input active sites L slot x) :
    PhysicalReads B enum (by omega) (fieldAtLevel level field) input active (fun i v => levelCast level (sites i v))
      (Labels.transport B L level) slot x := by
  cases level
  exact read

/-- Two rewritings of the integer depth compose to one direct rewiring. -/
theorem fieldAtLevel_trans {Site I Data : Type*} {a b c : ℕ} (ab : a=b) (bc : b=c)
    (field : FieldBit Site I a → Data) : fieldAtLevel bc (fieldAtLevel ab field) = fieldAtLevel (ab.trans bc) field := by
  cases ab; cases bc; rfl

/-- Cast the classified data of the actual child packs into the stage's input
level expression without changing any semantic cable tag or stable row. -/
theorem child_reads_atLevel {D q n lev d copies V E w : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D) {Data P : Type} {bits : P → ℕ} {K : Type*}
    (field : FieldBit (↥S) (Cube D) (lev+2*n+1) → Data) (child : Fin copies → PlacedPack D P bits K (Cube D) (lev+2*n))
    (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (slot : (parallelPacks fun i => (child i).pack).layout.Edge ↪ Fin E)
    (y : Classified Data (↥B.types) V E w w → Bool)
    (hd : 1 ≤ d) (level : lev+1=d+2*n)
    (read : PhysicalReads B enum (by omega) (fieldAtLevel (Nat.add_right_comm lev (2*n) 1) field)
      (fun i => (child i).pack) (fun i => (child i).active) (childSites child) L slot y) :
    let hl := congrArg (·+2*n) level
    PhysicalReads B enum (by omega) (fieldAtLevel (show lev+2*n+1=d+2*n+2*n by omega) field)
      (fun i => (child i).pack) (fun i => (child i).active) (fun i v => levelCast hl (childSites child i v))
      (Labels.transport B L hl) slot y := by
  intro hl
  have h := physical_atLevel B enum _ _ _ _ L slot y (by omega) hl read
  rw [fieldAtLevel_trans] at h
  exact h

/-- Reindexing every absolute seed by its equal quotient depth preserves the
numeric population, the physical code, and the padding source pointer. -/
theorem ready_atLevel {D m V E seeds k w a b : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
    {σ T P : Type} {bits : P → ℕ} (level : a=b) (p : Pins (Fin E) σ k w) (col : Columns σ E D w)
    (code : ((Cube D → Deck b) × T) ↪ Fin (2^k)) (seed : ((Cube D → Deck b) × T) ≃ Fin seeds)
    (N : Pack D P bits K) (bin : N.layout.Edge → Option ((Cube D → Deck a) × T))
    (old : N.layout.Site ↪ Fin V) (slot : N.layout.Edge ↪ Fin E) (dummy : Fin E → N.layout.Site)
    (x : σ → Bool) (r : Ready e p col code seed N (fun z => (bin z).map (seedLevel level))
      (fun _ => true) old slot (nextDummy e N slot dummy seed) x) :
    Ready e p col ((seedLevel level).toEmbedding.trans code) ((seedLevel level).trans seed) N bin
      (fun _ => true) old slot (nextDummy e N slot dummy ((seedLevel level).trans seed)) x := by
  cases level
  simpa [seedLevel] using r

/-- The moved-bin computation at the numerical level sends every genuine
physical tag through the same finite seed equivalence. -/
theorem tags_atLevel {D copies a b n m : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η)
    (index : Fin m ≃ PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)
    (level : a=b) {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
    (active : ∀ i, (input i).layout.Edge → Bool) (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (a+2*n))
    (L : Labels B input active sites) (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) a n) :
    let L' := Labels.transport B L (congrArg (·+2*n) level)
    let pick := fun i => sampledChoice index (ω i)
    jointBin input (B.tag (d := b) input active L'.kind L'.lift)
      (fun i => ((index (pick i)).1,(index (pick i)).2,fun j => deckCast level ((ω i).2.2 j))) =
      fun z => ((jointBin input (B.tag (d := a) input active L.kind L.lift) ω) z).map (seedLevel level) := by
  cases level
  intro L' pick
  have h : (fun i => ((index (pick i)).1,(index (pick i)).2,fun j => deckCast rfl ((ω i).2.2 j))) = ω := by
    funext i
    rw [show index (pick i) = ((ω i).1,(ω i).2.1) from index.apply_symm_apply _]
    rfl
  rw [h]
  funext z
  change (jointBin input (B.tag input active L.kind L.lift) ω z) =
    (jointBin input (B.tag input active L.kind L.lift) ω z).map _
  cases jointBin input (B.tag input active L.kind L.lift) ω z <;> rfl

end Shortening.PublicDenseReceipt

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicDenseReceiptBackend
section
/-! # Checked dense successor on the selected joint geometric and numeric input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicDenseReceipt

open Cover Cover.Frame Cover.AddressCircuit Hecke Crossing Epoch Catalog StaticRows CombiningStep
open PreparedBins Framed PublicSegments PublicRelative PublicPopulation PublicRoundInput PublicParallel
open Packing DirectoryCircuit PublicDirectory BankCircuit VPVNP.VerifierNetwork ParseBatchSort
open BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

variable {D n m lev d copies V E w seeds : ℕ} [NeZero D]
variable {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
variable {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Copy number in an evenly padded public table. -/
def copyOf {k v : ℕ} (i : Fin (k*v)) : Fin k := (finProdFinEquiv.symm i).1

/-- The table of a physical site or cable reports the correct owning copy. -/
theorem copyOf_parallelName {k v : ℕ} {T : Fin k → Type*} (id : ∀ i, T i ↪ Fin v) (z : Σ i, T i) :
    copyOf (parallelName id z) = z.1 := congrArg Prod.fst (unflat_flat z.1 _)

/-- Count inputs are indexed by actual cover tile, relative bin and paid
term. The program reads a full binary multiplicity at each of these names. -/
abbrev Seed (lev : ℕ) := (Cube D → Deck (lev+1)) × B.Bin

/-- Shared classifier, selected motion, and the saved sparse fields. -/
noncomputable abbrev Shared (Data : Type) (d n copies V E w : ℕ) :=
  Source Data (↥B.types) (Fin (Fintype.card (PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)))
    (Fintype.card (Cube D)) (d+2*n) copies (copies*V) (copies*E) w

/-- The site's finite catalog and exact target address on the next step. -/
noncomputable abbrev Payload (d n : ℕ) :=
  ProductSlots (Fintype.card (Cube D)) (d+2*n) ⊕ ↥((sitePattern (n := n) B).nextSites e S)

/-- All sparse successor wires and the profile check. -/
noncomputable abbrev Result (d n copies V E seeds w : ℕ) :=
  (Fin (edgeCapacity e (copies*E) seeds) ⊕
    Raw (Payload B e d n) (siteCapacity e (copies*V) seeds) (edgeCapacity e (copies*E) seeds) w w) ⊕ Unit

/-- Address width of a numeric seed name in the selected physical row table. -/
noncomputable abbrev numericWidth (d n : ℕ) :=
  Nat.clog 2 (Fintype.card B.Bin) + keyWidth (Fintype.card (Cube D)) (d+2*n)

/-- The complete classified cable table consumed by the checked dense cut. -/
noncomputable abbrev NumericTable (Data : Type) (d n copies V E w : ℕ) :=
  Table (Shared B Data d n copies V E w) (copies*E) (numericWidth B d n)

/-- Active bits, stable moved bin keys, and true widths of the attained physical cables. -/
noncomputable def numericPins {Data : Type} (d n copies V E w : ℕ) {lev : ℕ} (level : lev+1=d+2*n)
    (field : FieldBit (↥S) (Cube D) (lev+2*n+1) → Data) :
    PublicPopulation.Pins (Fin (copies*E)) (NumericTable B Data d n copies V E w) (numericWidth B d n) w :=
  let deep := fieldAtLevel (show lev+2*n+1=d+2*n+2*n by omega) field
  let pins := jointPins (V := copies*V) (k := w) (w := w) B (factorEnum D) (copyOf (k := copies) (v := E))
    deep (M := Fin (Fintype.card (PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)))
  populationPins (Sum.inr ∘ pins.live) oldField

/-- The old occupancy, orientation, endpoints and padding columns beside the numeric keys. -/
noncomputable def numericColumns (Data : Type) (d n copies V E w : ℕ) :
    Columns (NumericTable B Data d n copies V E w) (copies*E) D w := columns occupied oldField

/-- Numeric code of the absolute tile and relative bin at the actual geometric level. -/
noncomputable def numericCode {lev d n : ℕ} (level : lev+1=d+2*n) :
    Seed B lev ↪ Fin (2^numericWidth B d n) :=
  (seedLevel level).toEmbedding.trans (addressCode (factorEnum D) (binCode B.Bin))

private noncomputable def retainedTable {X Table Geo Word Out : Type} [Fintype X] [Fintype Table] [Fintype Geo]
    [Fintype Word] [Fintype Out] (pre : Frame X (Table ⊕ Geo)) (check : Frame ((Table ⊕ Geo) ⊕ Word) Out) :
    Frame (X ⊕ Word) (Table ⊕ Out) :=
  (check.withInput.select (Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl) Sum.inr)).subst (withWords pre)

private theorem retainedTable_size {X Table Geo Word Out : Type} [Fintype X] [Fintype Table] [Fintype Geo]
    [Fintype Word] [Fintype Out] (pre : Frame X (Table ⊕ Geo)) (check : Frame ((Table ⊕ Geo) ⊕ Word) Out) :
    (retainedTable pre check).size = pre.size+check.size := by
  simp only [retainedTable,Frame.subst_size,withWords_size,Frame.select_size,Frame.withInput_size]

private theorem retainedTable_eval {X Table Geo Word Out : Type} [Fintype X] [Fintype Table] [Fintype Geo]
    [Fintype Word] [Fintype Out] (pre : Frame X (Table ⊕ Geo)) (check : Frame ((Table ⊕ Geo) ⊕ Word) Out)
    (x : X → Bool) (z : Word → Bool) :
    (retainedTable pre check).eval (Sum.elim x z) =
      Sum.elim (pre.eval x ∘ Sum.inl) (check.eval (Sum.elim (pre.eval x) z)) := by
  funext i; cases i <;> simp [retainedTable,withWords_eval]

variable {Data : Type} [Fintype Data]

set_option maxHeartbeats 1800000 in
/-- For any geometric installation returned for the selected labels and
samples, one common circuit checks the words and saves its actual dense
successor. The old site's payload is only read at genuinely occupied IDs. -/
def BackendReads (P : Type) (bits : P → ℕ) (level : lev+1=d+2*n)
    (field : FieldBit (↥S) (Cube D) (lev+2*n+1) → Data)
    (seed : ((Cube D → Deck (d+2*n)) × B.Bin) ≃ Fin seeds)
    (f : Frame (Shared B Data d n copies V E w ⊕ Words (Seed B lev) e.count w) (Result B e d n copies V E seeds w)) : Prop :=
  ∀ (child : Fin copies → PlacedPack D P bits K (Cube D) (lev+2*n))
    (site : ∀ i, (child i).pack.layout.Site ↪ Fin V) (row : ∀ i, (child i).pack.layout.Edge ↪ Fin E)
    (dummy : ∀ i, Fin E → (child i).pack.layout.Site)
    (occ : Fin (copies*E) → Bool) (oldRaw : Raw Data (copies*V) (copies*E) w w → Bool)
    (cls : Classified Data (↥B.types) (copies*V) (copies*E) w w → Bool)
    (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) (lev+1) n),
    let old := parallelName site
    let slot := parallelName row
    let hole := parallelDummy dummy
    let physSeed := (seedLevel level).trans seed
    let nextHole := nextDummy e (raw child) slot hole physSeed
    let enum := factorEnum D
    let pick := fun i => sampledChoice (candidateEnum D n) (ω i)
    let shift := fun i j => deckCast level ((ω i).2.2 j)
    let x := Sum.elim (Sum.elim occ oldRaw) (Sum.elim (motionWires enum pick shift) cls)
    (∀ j, occ j = true ↔ j ∈ Set.range slot) →
    SegmentReady S (raw child).layout old slot hole (fun v => (child v.1).site v.2) field
      (fun c => (child c.1).charged c.2) oldRaw →
    PhysicalReads B enum (by omega) (fieldAtLevel (Nat.add_right_comm lev (2*n) 1) field) (fun i => (child i).pack)
      (fun i => (child i).active) (childSites child) L slot cls →
    ∀ (maxWidth : ℕ), (∑ c, (raw child).layout.width c) ≤ maxWidth →
      Nat.clog 2 (widthMultiplier e*maxWidth+1) ≤ w →
    ∀ (g : B.DensePlacement child L ω slot m),
      g.old = movedOld (fun i => (child i).pack) ω (childSites child) →
      g.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart →
      g.project = (fun a => tileProject a.1) →
      let s := B.densePlacedStep child L ω slot g
      ∀ z : Words (Seed B lev) e.count w → Bool, let y := f.eval (Sum.elim x z)
        (y (.inr ()) = true ↔ Accepted e s.matched (fun a t j => z (a,t,j))) ∧
        ∀ hist : s.Index e, (∀ a t, (hist a).val t = value (fun j => z (a,t,j))) →
          (s.directory e old physSeed.toEmbedding nextHole hist).dense.Reads ((sitePattern (n := n) B).nextSites e S)
            (segmentField enum ((sitePattern (n := n) B).nextSites e S) level) (y ∘ Sum.inl)

set_option maxHeartbeats 1800000 in
/-- The numeric table and the dense successor are certified together on the selected
labels, motions, placed stage, and exact same guess word. -/
def BackendTableReads (P : Type) (bits : P → ℕ) (level : lev+1=d+2*n)
    (field : FieldBit (↥S) (Cube D) (lev+2*n+1) → Data)
    (seed : ((Cube D → Deck (d+2*n)) × B.Bin) ≃ Fin seeds)
    (f : Frame (Shared B Data d n copies V E w ⊕ Words (Seed B lev) e.count w) (NumericTable B Data d n copies V E w ⊕ Result B e d n copies V E seeds w)) : Prop :=
  ∀ (child : Fin copies → PlacedPack D P bits K (Cube D) (lev+2*n))
    (site : ∀ i, (child i).pack.layout.Site ↪ Fin V) (row : ∀ i, (child i).pack.layout.Edge ↪ Fin E)
    (dummy : ∀ i, Fin E → (child i).pack.layout.Site)
    (occ : Fin (copies*E) → Bool) (oldRaw : Raw Data (copies*V) (copies*E) w w → Bool)
    (cls : Classified Data (↥B.types) (copies*V) (copies*E) w w → Bool)
    (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) (lev+1) n),
    let old := parallelName site
    let slot := parallelName row
    let hole := parallelDummy dummy
    let physSeed := (seedLevel level).trans seed
    let nextHole := nextDummy e (raw child) slot hole physSeed
    let enum := factorEnum D
    let pick := fun i => sampledChoice (candidateEnum D n) (ω i)
    let shift := fun i j => deckCast level ((ω i).2.2 j)
    let x := Sum.elim (Sum.elim occ oldRaw) (Sum.elim (motionWires enum pick shift) cls)
    (∀ j, occ j = true ↔ j ∈ Set.range slot) →
    SegmentReady S (raw child).layout old slot hole (fun v => (child v.1).site v.2) field
      (fun c => (child c.1).charged c.2) oldRaw →
    PhysicalReads B enum (by omega) (fieldAtLevel (Nat.add_right_comm lev (2*n) 1) field) (fun i => (child i).pack)
      (fun i => (child i).active) (childSites child) L slot cls →
    ∀ (maxWidth : ℕ), (∑ c, (raw child).layout.width c) ≤ maxWidth →
      Nat.clog 2 (widthMultiplier e*maxWidth+1) ≤ w →
    ∀ (g : B.DensePlacement child L ω slot m),
      g.old = movedOld (fun i => (child i).pack) ω (childSites child) →
      g.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart →
      g.project = (fun a => tileProject a.1) →
      let s := B.densePlacedStep child L ω slot g
      ∀ z : Words (Seed B lev) e.count w → Bool, let output := f.eval (Sum.elim x z)
        let y := output ∘ Sum.inr
        Ready e (numericPins B d n copies V E w level field) (numericColumns B Data d n copies V E w)
          (numericCode B level) physSeed (raw child) (B.publicBin child L ω) (fun _ => true) old slot nextHole
          (output ∘ Sum.inl) ∧
        ((y (.inr ()) = true ↔ Accepted e s.matched (fun a t j => z (a,t,j))) ∧
        ∀ hist : s.Index e, (∀ a t, (hist a).val t = value (fun j => z (a,t,j))) →
          (s.directory e old physSeed.toEmbedding nextHole hist).dense.Reads ((sitePattern (n := n) B).nextSites e S)
            (segmentField enum ((sitePattern (n := n) B).nextSites e S) level) (y ∘ Sum.inl))

omit [Fintype Data] in
set_option maxHeartbeats 2500000 in
/-- Compile the sparse numeric input, moved site rows and checked dense
successor at a single fixed fan-in. The fixed gate constants precede all
tile levels, row counts, widths, and local port alphabets. -/
theorem backend_table_frames (hm : 0 < m) (n : ℕ) :
    ∃ C p F s : ℕ, ∀ {P : Type} {bits : P → ℕ} (d lev copies V E seeds w : ℕ), 1 ≤ d → (level : lev+1=d+2*n) →
      ∀ (Data : Type) [Fintype Data] (field : FieldBit (↥S) (Cube D) (lev+2*n+1) → Data)
        (seed : ((Cube D → Deck (d+2*n)) × B.Bin) ≃ Fin seeds),
        seeds ≤ 2^w → siteCapacity e (copies*V) seeds ≤ 2^w → edgeCapacity e (copies*E) seeds ≤ 2^w →
        ∃ pf : Frame (Shared B Data d n copies V E w) (NumericTable B Data d n copies V E w),
        ∃ f : Frame (Shared B Data d n copies V E w ⊕ Words (Seed B lev) e.count w) (NumericTable B Data d n copies V E w ⊕ Result B e d n copies V E seeds w),
          pf.size ≤ f.size ∧ (∀ x z, f.eval (Sum.elim x z) ∘ Sum.inl = pf.eval x) ∧ (∀ l, d+1 ≤ l → Nat.clog 2 (seeds+copies*E) + (Nat.clog 2 (Fintype.card B.Bin)+keyWidth (Fintype.card (Cube D)) (d+2*n)) + w+1 ≤ l →
            w+Nat.clog 2 (e.count+1)+1 ≤ l →
            f.size ≤ (1+copies*E*(C*(d+1)^p)+copies*E*Nat.clog 2 (Fintype.card B.Bin)*(2*Fintype.card B.Bin+1)+1) +
              seeds*((sitePattern (n := n) B).bins+90*Fintype.card (Cube D)*(d+2*n+1)) +
              (copies*V+copies*E+seeds+1)*F*l^s) ∧ BackendTableReads B e P bits level field seed f := by
  let enum := factorEnum D
  let index := candidateEnum D n
  let pat := sitePattern (n := n) B
  obtain ⟨C,p,prepare⟩ := ready_from_classified_frames e B enum index
  obtain ⟨U,a,U',a',G,b,compile⟩ := prepared_frames e enum pat S hm
  obtain ⟨F,s,budget⟩ := round_cost_polylog e U a U' a' G b
  refine ⟨C,p,F,s,?_⟩
  intro P bits d lev copies V E seeds w hd level Data instData field seed hn hs he
  let deep := fieldAtLevel (show lev+2*n+1=d+2*n+2*n by omega) field
  let physSeed := (seedLevel level).trans seed
  let code := (seedLevel level).toEmbedding.trans (addressCode enum (binCode B.Bin))
  let radius := fun t : B.types => t.val.radius
  let perm := CanonicalPlacement.perm (T := Cube D → Deck (lev+1)) radius B.chart
  let k := Nat.clog 2 (Fintype.card B.Bin)+keyWidth (Fintype.card (Cube D)) (d+2*n)
  let pins := jointPins (V := copies*V) (k := w) (w := w) B enum (copyOf (k := copies) (v := E)) deep (M := Fin (Fintype.card (PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)))
  let src := Shared B Data d n copies V E w
  let table := Table src (copies*E) k
  let num : Pins (Fin (copies*E)) table k w := populationPins (Sum.inr ∘ pins.live) oldField
  let col : Columns table (copies*E) D w := columns occupied oldField
  obtain ⟨pre,preSize,preOut⟩ := prepare d hd Data (copies*V) (copies*E) w copies seeds copyOf deep seed
  let geo := BatchPorts (Fintype.card (Cube D)) pat S d copies (copies*V) seeds
  let identity := Frame.initial (id : table ⊕ geo → table ⊕ geo)
  obtain ⟨check,size,correct⟩ := compile (B := B.Bin) (P := P) (bits := bits) d lev (lev+2*n) copies
    (copies*V) (copies*E) seeds k w hd level identity num col code physSeed perm copyOf hn hs he
  let f := retainedTable pre check
  let pf := pre.select Sum.inl
  refine ⟨pf,f,?_,?_,?_,?_⟩
  · exact (Frame.select_size pre Sum.inl).le.trans ((Nat.le_add_right _ _).trans_eq (retainedTable_size pre check).symm)
  · intro x z
    funext j
    exact (congrFun (retainedTable_eval pre check x z) (.inl j)).trans (Frame.select_eval pre Sum.inl x j).symm
  · intro l hdl words guesses
    have card : Fintype.card (Seed B lev) = seeds := (Fintype.card_congr physSeed).trans (Fintype.card_fin seeds)
    let route : table → (table ⊕ BatchPorts (Fintype.card (Cube D)) pat S d copies (copies*V) seeds) ⊕
        Words (Seed B lev) e.count w := Sum.inl ∘ Sum.inl
    have part := budget (copies*E) (copies*V) k w d l (mapPins route num) code (by omega) hdl (by rwa [card]) guesses
    rw [card] at part
    have ca : Fintype.card ((Cube D → Deck (lev+1)) × B.Bin) = seeds := card
    rw [ca] at size
    simp only [identity,Frame.initial_size,zero_add] at size
    have hsize := Nat.add_le_add preSize (size.trans (by simpa only [Nat.add_assoc] using part))
    exact (retainedTable_size pre check).le.trans (by simpa only [Nat.add_assoc] using hsize)
  intro child site row dummy occ oldRaw cls L ω old slot hole physical nextHole en pick shift x present ready read bound total room g hold hchart hproj stage z output y
  let L' := Labels.transport B L (congrArg (·+2*n) level)
  obtain ⟨numeric,geo⟩ := preOut (fun i => (child i).pack) (fun i v => levelCast (congrArg (·+2*n) level) (childSites child i v))
    (fun i => (child i).active) L' old slot hole occ oldRaw cls (copyOf_parallelName row) present ready.names
    (child_reads_atLevel B enum field child L slot cls hd level read) pick shift bound total room
  have tags := tags_atLevel B index level (fun i => (child i).pack) (fun i => (child i).active) (childSites child) L ω
  change Ready e num col (addressCode enum (binCode B.Bin)) seed (raw child) _ _ old slot _ (pre.eval x ∘ Sum.inl) at numeric
  have hh : jointTags B (fun j => (index j).1) (fun j => (index j).2) (fun i => (child i).pack) (fun i => (child i).active)
      (fun i v => levelCast (congrArg (·+2*n) level) (childSites child i v)) L' pick shift =
      fun c => (B.publicBin child L ω c).map (seedLevel level) := tags
  rw (config := {transparency := .all}) [hh] at numeric
  have phys := ready_atLevel e level num col (addressCode enum (binCode B.Bin)) seed (raw child)
    (B.publicBin child L ω) old slot hole (pre.eval x ∘ Sum.inl) numeric
  let mem := fun i v => ready.valid ⟨i,v⟩
  let pub := B.densePublicPlacement child stage ω mem hold hchart hproj
  obtain ⟨valid,payload⟩ := ready.fields_atLevel (show lev+2*n+1=d+2*n+2*n by omega)
  have siteRead := dense_preFields_reads B child stage ω mem hold hchart hproj enum index hd level copyOf old
    (copyOf_parallelName site) seed deep oldRaw valid payload
  have gread : PlacementReads stage.input stage.label stage.perm enum pat S copyOf stage.placed pub old
      physical.toEmbedding (pre.eval x ∘ Sum.inr) := geo ▸ siteRead
  have pass : identity.eval (pre.eval x) = pre.eval x := funext (Frame.initial_eval id _)
  have checked := correct child slot (B.publicBin child L ω) (fun _ => true) g old nextHole (pre.eval x) z
  rw [pass] at checked
  have ⟨flag,next⟩ := checked phys
  have actual := retainedTable_eval pre check x z
  have left : output ∘ Sum.inl = pre.eval x ∘ Sum.inl := congrArg (· ∘ Sum.inl) actual
  have right : y = check.eval (Sum.elim (pre.eval x) z) := congrArg (· ∘ Sum.inr) actual
  rw [left,right]
  exact ⟨phys,flag,next pub gread⟩

omit [Fintype Data] in
set_option maxHeartbeats 2500000 in
/-- Compile the sparse numeric input, moved site rows and checked dense
successor at a single fixed fan-in. The fixed gate constants precede all
tile levels, row counts, widths, and local port alphabets. -/
theorem backend_frames (hm : 0 < m) (n : ℕ) :
    ∃ C p F s : ℕ, ∀ {P : Type} {bits : P → ℕ} (d lev copies V E seeds w : ℕ), 1 ≤ d → (level : lev+1=d+2*n) →
      ∀ (Data : Type) [Fintype Data] (field : FieldBit (↥S) (Cube D) (lev+2*n+1) → Data)
        (seed : ((Cube D → Deck (d+2*n)) × B.Bin) ≃ Fin seeds),
        seeds ≤ 2^w → siteCapacity e (copies*V) seeds ≤ 2^w → edgeCapacity e (copies*E) seeds ≤ 2^w →
        ∃ f : Frame (Shared B Data d n copies V E w ⊕ Words (Seed B lev) e.count w) (Result B e d n copies V E seeds w),
          (∀ l, d+1 ≤ l → Nat.clog 2 (seeds+copies*E) + (Nat.clog 2 (Fintype.card B.Bin)+keyWidth (Fintype.card (Cube D)) (d+2*n)) + w+1 ≤ l →
            w+Nat.clog 2 (e.count+1)+1 ≤ l →
            f.size ≤ (1+copies*E*(C*(d+1)^p)+copies*E*Nat.clog 2 (Fintype.card B.Bin)*(2*Fintype.card B.Bin+1)+1) +
              seeds*((sitePattern (n := n) B).bins+90*Fintype.card (Cube D)*(d+2*n+1)) +
              (copies*V+copies*E+seeds+1)*F*l^s) ∧ BackendReads B e P bits level field seed f := by
  obtain ⟨C,p,F,s,build⟩ := backend_table_frames B e hm n
  refine ⟨C,p,F,s,?_⟩
  intro P bits d lev copies V E seeds w hd level Data instData field seed hn hs he
  obtain ⟨_,f,_,_,cost,reads⟩ := build (P := P) (bits := bits) d lev copies V E seeds w hd level Data field seed hn hs he
  refine ⟨f.select Sum.inr,by simpa only [Frame.select_size] using cost,?_⟩
  intro child site row dummy occ oldRaw cls L ω old slot hole physical nextHole en pick shift x present ready read
    bound total room g hold hchart hproj stage z y
  have projected : y = f.eval (Sum.elim x z) ∘ Sum.inr := funext fun j => Frame.select_eval ..
  rw [projected]
  exact (reads child site row dummy occ oldRaw cls L ω present ready read bound total room g hold hchart hproj z).2

end Shortening.PublicDenseReceipt

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.ShortenPublicDenseOperands
section


/-! # The selected numeric source operands on the previous physical child rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicDenseReceipt

open Crossing Cover Epoch Packing DirectoryCircuit PublicPopulation StaticRows PublicParallel
open BorderVNP.PackedHistoryCircuit.Normalized VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

/-- Fixed bin code width on the actual congruence level, prior to any choice of
field table, geometric motion or histogram. -/
noncomputable def operandBits (D : ℕ) (B : Type) [Fintype B] (lev : ℕ) : ℕ :=
  Nat.clog 2 (Fintype.card B) + Cover.AddressCircuit.keyWidth (Fintype.card (Cube D)) (lev+1)

/-- The old-only numeric table of the actual selector. The public bin alphabet,
permutation and every live wire position are fixed before evaluating it. -/
structure Operands (Input A : Type) [Fintype Input] (D rows w : ℕ) where
  /-- Physical pins of the intermediate shared table. -/
  Pin : Type
  /-- Enumeration of the intermediate wires in the finite circuit. -/
  finite : Fintype Pin
  /-- Number of bits in each moved seed address. -/
  keyBits : ℕ
  /-- Compiled numeric stage on the old child words, before guessing a profile. -/
  frame : @Frame Input Pin _ finite
  /-- Active bit, moved seed key and full width at every physical cable row. -/
  pop : PublicPopulation.Pins (Fin rows) Pin keyBits w
  /-- Original occupancy, signed direction and both old endpoint pointers. -/
  col : Columns Pin rows D w
  /-- The encoded address of each absolute tile and relative bin. -/
  code : A ↪ Fin (2^keyBits)
  /-- The public permutation that pairs bins across each geometric direction. -/
  perm : Fin D → Equiv.Perm A

attribute [instance] Operands.finite

variable {Input B : Type} [Fintype Input] [Fintype B]
    {D m lev prior copies V rows seeds w : ℕ} [NeZero D] {K : Type*} [Field K]
    {P : Type} {bits : P → ℕ} {child : Fin copies → PlacedPack D P bits K (Cube D) prior}

local notation "A" => (Cube D → Deck (lev+1)) × B

/-- The observed population, width, row occupancy, endpoint pointers and
orientation of exactly the installed stage, with its own fixed seed numbering.
Vacant rows carry the certified padding pointers for the same output directory. -/
def Operands.OnStage (O : Operands Input A D rows w) (e : PaidIdentity K D m) (s : Stage m B lev child)
    (old : (raw child).layout.Site ↪ Fin V) (slot : (raw child).layout.Edge ↪ Fin rows)
    (seed : A ≃ Fin seeds) (x : Input → Bool) : Prop :=
  s.perm = O.perm ∧ ∃ dummy : Fin (edgeCapacity e rows seeds) → SiteShape e (densePack (raw child) slot) A,
    Ready e O.pop O.col O.code seed (raw child) s.bin s.positive old slot dummy (O.frame.eval x)

end Shortening.PublicDenseReceipt

end BorderVNP
end Computability
end OAI
end
end

