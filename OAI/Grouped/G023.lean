module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Compact.P031
public import OAI.Grouped.G022
public import OAI.Grouped.G013
public import OAI.Grouped.G020
public import OAI.Grouped.G006
public import Mathlib.Algebra.BigOperators.Intervals
public import OAI.Grouped.G021
public import OAI.Grouped.G009
public import OAI.Fused.B0293x0
public import OAI.Compact.P064
public import OAI.Grouped.G014
public import OAI.Fused.B0022
public import OAI.Compact.P051

@[expose] public section

-- CLEAN MODULE OAI.Computability.BorderVNP.DiagonalTallyPacketDigits
section


/-!
# Digit order in the fixed cube table

For a selected cube term and vertex the row bits are exactly the two kinds of demand
half-edges followed by the two kinds of incident supply half-edges. A fixed enumeration
of this finite digit type works for every packet using the cube identity.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Tally

open Crossing VPVNP.MotifBase VPVNP.RAMSerialization

/-- A single bit at an outgoing or incoming half-edge. -/
abbrev HalfBit {I V : Type} (src dst : I → V) (width : I → ℕ) (v : V) :=
  (Σ e : {e : I // src e = v}, Fin (width e.val)) ⊕
    (Σ e : {e : I // dst e = v}, Fin (width e.val))

/-- All local integer words at a vertex are encoded by their actual incidence digits. -/
def halfBits {I V : Type} (src dst : I → V) (width : I → ℕ) (v : V) :
    PortWords src dst width v ≃ (HalfBit src dst width v → Bool) where
  toFun z := Sum.elim
    (fun i => wordBits _ (z.1 i.1.val i.1.property.symm) i.2)
    (fun i => wordBits _ (z.2 i.1.val i.1.property.symm) i.2)
  invFun bits := (fun e he => (wordBits _).symm fun j => bits (.inl ⟨⟨e,he.symm⟩,j⟩),
    fun e he => (wordBits _).symm fun j => bits (.inr ⟨⟨e,he.symm⟩,j⟩))
  left_inv z := by
    apply Prod.ext <;> funext e he
    · exact (wordBits (width e)).symm_apply_apply (z.1 e he)
    · exact (wordBits (width e)).symm_apply_apply (z.2 e he)
  right_inv x := by
    funext i
    cases i with
    | inl i | inr i => simp

variable {n b h K s D : ℕ}

/-- The demand and supply data in one cube table row. -/
abbrev Row (u : Selector n K h) (v : Vertex (n+1)) :=
  DemandBasis n b h v × SupplyBasis s u v

/-- Individual bit positions in one row of the fixed table, including both ends
of any incident edge and every available digit of that end's word. -/
abbrev RowBit (u : Selector n K h) (v : Vertex (n+1)) (b s : ℕ) :=
  HalfBit (@start n) (@stop n) (fun _ => h*b) v ⊕
    HalfBit Prod.fst head (payload (onEdge s) u.2) v

/-- The old demands and selected supplies determine and are determined by the native bits. -/
def rowBits (u : Selector n K h) (v : Vertex (n+1)) (b s : ℕ) :
    Row (b := b) (s := s) u v ≃ (RowBit u v b s → Bool) :=
  ((halfBits (@start n) (@stop n) (fun _ => h*b) v).prodCongr
    (halfBits Prod.fst head (payload (onEdge s) u.2) v)).trans
      (Equiv.sumArrowEquivProdArrow _ _ _).symm

/-- The particular row supplied by the external words and shared incident edge assignments
of an individual packet. -/
def packetRow (D b s : ℕ) (u : Selector n K h) (v : Vertex (n+1))
    (y : (i : {e : (packetNetwork D b s u).Edge //
      (packetNetwork D b s u).src e = v ∨ (packetNetwork D b s u).dst e = v}) →
        Fin ((packetNetwork D b s u).width i.val) → Bool)
    (x : {p : Ends n // (packetNetwork D b s u).attach p = v} → Fin (h*b) → Bool) :
    Row (b := b) (s := s) u v :=
  (⟨fun e hv => (wordBits _).symm (x ⟨(e,false),hv.symm⟩),
    fun e hv => (wordBits _).symm (x ⟨(e,true),hv.symm⟩)⟩,
   ⟨fun e hv => (wordBits _).symm (y ⟨e,Or.inl hv.symm⟩),
    fun e hv => (wordBits _).symm (y ⟨e,Or.inr hv.symm⟩)⟩)

/-- Physical packet lookup identifies the full tagged table address, not just the value
of that row. Distinct positions can hold equal or zero field constants. -/
theorem packetTables_row {A : Type*} (ids : TableEntry n b h K s → A) (D : ℕ)
    (u : Selector n K h) (v : Vertex (n+1)) (y x) :
    packetTables ids D u v y x = ids ⟨u,v,packetRow D b s u v y x⟩ := rfl

/-- The Boolean digits of a selected row can be read directly from the physical ends
and incident edges. This reindexing introduces no fresh per-vertex cable assignments. -/
theorem packetRow_bits (u : Selector n K h) (v : Vertex (n+1)) (y x)
    (k : RowBit u v b s) :
    rowBits u v b s (packetRow D b s u v y x) k =
      match k with
      | .inl (.inl ⟨e,j⟩) => x ⟨(e.val,false),e.property⟩ j
      | .inl (.inr ⟨e,j⟩) => x ⟨(e.val,true),e.property⟩ j
      | .inr (.inl ⟨e,j⟩) => y ⟨e.val,Or.inl e.property⟩ j
      | .inr (.inr ⟨e,j⟩) => y ⟨e.val,Or.inr e.property⟩ j := by
  cases k with
  | inl k | inr k =>
    cases k with
    | inl k | inr k =>
      first
      | exact congrFun ((wordBits _).apply_symm_apply (x ⟨(_,false),k.1.property⟩)) k.2
      | exact congrFun ((wordBits _).apply_symm_apply (x ⟨(_,true),k.1.property⟩)) k.2
      | exact congrFun ((wordBits _).apply_symm_apply (y ⟨k.1.val,Or.inl k.1.property⟩)) k.2
      | exact congrFun ((wordBits _).apply_symm_apply (y ⟨k.1.val,Or.inr k.1.property⟩)) k.2

/-- Fixed number of physical digits for the given selector and vertex. -/
noncomputable def rowWidth (u : Selector n K h) (v : Vertex (n+1)) (b s : ℕ) : ℕ :=
  Fintype.card (RowBit u v b s)

/-- The finite directory orders local digit positions once for all input lengths. -/
noncomputable def bitOrder (u : Selector n K h) (v : Vertex (n+1)) (b s : ℕ) :
    RowBit u v b s ≃ Fin (rowWidth u v b s) := Fintype.equivFin _

/-- Row-number correspondence used in the native table. -/
noncomputable def rowIndex (u : Selector n K h) (v : Vertex (n+1)) (b s : ℕ) :
    Row (b := b) (s := s) u v ≃ Fin (2^(rowWidth u v b s)) :=
  ((rowBits u v b s).trans ((bitOrder u v b s).arrowCongr (Equiv.refl _))).trans
    (wordBits _).symm

/-- List of actual incident bits for the most-significant-first indirect gather. -/
noncomputable def physicalDigits (u : Selector n K h) (v : Vertex (n+1))
    (r : Row (b := b) (s := s) u v) : List Bool :=
  (List.ofFn fun k => rowBits u v b s r ((bitOrder u v b s).symm k)).reverse

/-- Native accumulation of the physical digit list produces the exact finite table row. -/
theorem physicalDigits_index (u : Selector n K h) (v : Vertex (n+1))
    (r : Row (b := b) (s := s) u v) :
    DiagonalTallyGather.readDigits 0 (physicalDigits u v r) = (rowIndex u v b s r).val := by
  rw [physicalDigits,DiagonalTallyGather.readDigits_reverse]
  convert VPVNP.TapeWord.value_wordBits (rowIndex u v b s r) using 2
  unfold rowIndex VPVNP.BurstRAM.wordBits
  simp [Equiv.arrowCongr,Function.comp_def]

end Cube.Tally

end BorderVNP
end Computability
end OAI
end

-- CLEAN MODULE OAI.Computability.BorderVNP.DiagonalTallyPacketTable
section


/-! # The fixed directory of all cube table positions

The input to the lookup has a fixed-width selector, a fixed-width vertex and the
padded digits of the selected local row. Padding uses literal zero. Consequently
one finite integer table suffices for all packets and every input length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Tally

open DiagonalTallyGather VPVNP.BurstRAM VPVNP.TapeWord

variable {n b h K s : ℕ}

theorem exists_width_bound {α : Type*} [Fintype α] (f : α → ℕ) : ∃ M, ∀ x, f x ≤ M :=
  ⟨Finset.univ.sup f,fun x => Finset.le_sup (f := f) (Finset.mem_univ x)⟩

noncomputable def rowBound (n b h K s : ℕ) :
    {M : ℕ // ∀ (u : Selector n K h) (v : Vertex (n+1)), rowWidth u v b s ≤ M} :=
  let ex := exists_width_bound (fun z : Selector n K h × Vertex (n+1) => rowWidth z.1 z.2 b s)
  ⟨ex.choose,fun u v => ex.choose_spec (u,v)⟩

/-- Fixed width for any selected local row in this cube identity. -/
noncomputable def maximumWidth (n b h K s : ℕ) : ℕ := (rowBound n b h K s).val

theorem rowWidth_le (u : Selector n K h) (v : Vertex (n+1)) (b s : ℕ) :
    rowWidth u v b s ≤ maximumWidth n b h K s := (rowBound n b h K s).property u v

/-- Literal code bits in decreasing significance order, for a fixed finite set. -/
noncomputable def prefixDigits {α : Type*} [Fintype α] (order : α ≃ Fin (Fintype.card α))
    (a : α) : List Bool :=
  (wordBits (⟨(order a).val,(order a).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩ :
    Word (Nat.clog 2 (Fintype.card α)))).reverse

/-- The bit count of every selector prefix is exactly the manuscript's §8 selector cost. -/
theorem selector_prefix_width (n K h : ℕ) :
    Nat.clog 2 (Fintype.card (Selector n K h)) =
      VPVNP.MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h := by
  simp [Selector,VPVNP.MotifWidths.selectorBits]

/-- All raw bits named by the native selected-ID lookup at this vertex. -/
noncomputable def lookupDigits
    (sel : Selector n K h ≃ Fin (Fintype.card (Selector n K h)))
    (vertex : Vertex (n+1) ≃ Fin (Fintype.card (Vertex (n+1)))) (e : TableEntry n b h K s) : List Bool :=
  prefixDigits sel e.1 ++ prefixDigits vertex e.2.1 ++
    List.replicate (maximumWidth n b h K s - rowWidth e.1 e.2.1 b s) false ++
      physicalDigits e.1 e.2.1 e.2.2

private theorem readDigits_shift (a : ℕ) (bs : List Bool) :
    readDigits a bs = a*2^bs.length+readDigits 0 bs := by
  induction bs generalizing a with
  | nil => simp [readDigits]
  | cons b bs ih =>
    change readDigits (a+a+b.toNat) bs = a*2^(bs.length+1)+readDigits (0+0+b.toNat) bs
    rw [ih,ih (0+0+b.toNat),pow_succ]; ring

private theorem readDigits_append (a : ℕ) (xs ys : List Bool) :
    readDigits a (xs++ys) = readDigits a xs*2^ys.length+readDigits 0 ys := by
  rw [readDigits,List.foldl_append]
  exact readDigits_shift _ _

private theorem readDigits_zeros (len : ℕ) : readDigits 0 (List.replicate len false) = 0 := by
  induction len with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ,readDigits] using ih

private theorem readDigits_prefix {α : Type*} [Fintype α] (order : α ≃ Fin (Fintype.card α)) (a : α) :
    readDigits 0 (prefixDigits order a) = (order a).val := by
  rw [prefixDigits,readDigits_reverse,value_wordBits]

/-- Position in the finite directory indexed by selector, vertex and local row. -/
noncomputable def lookupIndex
    (sel : Selector n K h ≃ Fin (Fintype.card (Selector n K h)))
    (vertex : Vertex (n+1) ≃ Fin (Fintype.card (Vertex (n+1)))) (e : TableEntry n b h K s) : ℕ :=
  ((sel e.1).val*2^Nat.clog 2 (Fintype.card (Vertex (n+1))) + (vertex e.2.1).val) *
    2^maximumWidth n b h K s + (rowIndex e.1 e.2.1 b s e.2.2).val

/-- Native high-to-low accumulation of the actual argument bits gives the precise table address. -/
theorem lookupDigits_index
    (sel : Selector n K h ≃ Fin (Fintype.card (Selector n K h)))
    (vertex : Vertex (n+1) ≃ Fin (Fintype.card (Vertex (n+1)))) (e : TableEntry n b h K s) :
    readDigits 0 (lookupDigits sel vertex e) = lookupIndex sel vertex e := by
  have h := rowWidth_le e.1 e.2.1 b s
  have hl : (physicalDigits e.1 e.2.1 e.2.2).length = rowWidth e.1 e.2.1 b s := by
    simp [physicalDigits]
  rw [lookupDigits,readDigits_append,readDigits_append,readDigits_append,
    readDigits_prefix,readDigits_prefix,readDigits_zeros,physicalDigits_index,
    Nat.add_zero,List.length_replicate,hl,lookupIndex]
  rw [Nat.mul_assoc,← pow_add,Nat.sub_add_cancel h]
  simp [prefixDigits]

private theorem split_digits {x y i j cap : ℕ} (hi : i < cap) (hj : j < cap)
    (he : x*cap+i = y*cap+j) : x = y ∧ i = j := by
  have hc : 0 < cap := Nat.zero_lt_of_lt hi
  have rem := congrArg (· % cap) he
  simp [Nat.add_mod,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at rem
  exact ⟨Nat.eq_of_mul_eq_mul_right hc (Nat.add_right_cancel (rem ▸ he)),rem⟩

/-- Two distinct table positions never alias, even if the table assigns them equal
scalars or the supplied edge has width zero. -/
theorem lookupIndex_injective
    (sel : Selector n K h ≃ Fin (Fintype.card (Selector n K h)))
    (vertex : Vertex (n+1) ≃ Fin (Fintype.card (Vertex (n+1)))) :
    Function.Injective (lookupIndex (b := b) (s := s) sel vertex) := by
  rintro ⟨u,v,x⟩ ⟨t,z,y⟩ he
  have width (u : Selector n K h) (v : Vertex (n+1)) (x : Row (b := b) (s := s) u v) :
      (rowIndex u v b s x).val < 2^maximumWidth n b h K s :=
    (rowIndex u v b s x).isLt.trans_le (Nat.pow_le_pow_right (by decide) (rowWidth_le u v b s))
  obtain ⟨hp,hr⟩ := split_digits (width u v x) (width t z y) he
  have vertexBound (v : Vertex (n+1)) :=
    (vertex v).isLt.trans_le (Nat.le_pow_clog (by decide : 1 < 2) _)
  obtain ⟨hu,hv⟩ := split_digits (vertexBound v) (vertexBound z) hp
  have eu : u = t := sel.injective (Fin.ext hu)
  have ev : v = z := vertex.injective (Fin.ext hv)
  subst t; subst z
  have er := (rowIndex u v b s).injective (Fin.ext hr)
  subst y; rfl

/-- A fixed table of small natural IDs for the physical cube identity. It depends on the
identity and the two finite orders, and can be shared by all dynamic packet instances. -/
noncomputable def idTable
    (sel : Selector n K h ≃ Fin (Fintype.card (Selector n K h)))
    (vertex : Vertex (n+1) ≃ Fin (Fintype.card (Vertex (n+1))))
    (id : TableEntry n b h K s → ℕ) (k : ℕ) : ℕ := by
  classical
  exact if he : ∃ e, lookupIndex sel vertex e = k then id he.choose else 0

/-- Reading that table with the exact incident arguments retrieves their designated ID. -/
theorem idTable_lookup
    (sel : Selector n K h ≃ Fin (Fintype.card (Selector n K h)))
    (vertex : Vertex (n+1) ≃ Fin (Fintype.card (Vertex (n+1))))
    (id : TableEntry n b h K s → ℕ) (e : TableEntry n b h K s) :
    idTable sel vertex id (readDigits 0 (lookupDigits sel vertex e)) = id e := by
  classical
  let ex : ∃ q : TableEntry n b h K s, lookupIndex sel vertex q = lookupIndex sel vertex e := ⟨e,rfl⟩
  rw [lookupDigits_index,idTable,dite_eq_left ex]
  exact congrArg id (lookupIndex_injective sel vertex ex.choose_spec)

end Cube.Tally

end BorderVNP
end Computability
end OAI
end

-- CLEAN MODULE OAI.Computability.BorderVNP.DiagonalTallyPacketLookup
section


/-! # Fixed native lookup of the selected cube gadget IDs

Each owned cube vertex has one descriptor giving the first and ending word of a vector
of bit addresses. The native gather reads the actual selector and vertex bits and the
actual incident arguments. Its resulting word is an index in the fixed cube ID table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyPacket

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM DiagonalTallyGather


/-- Public two-word descriptor and the reached bit values for a selected packet vertex. -/
structure Request where
  /-- First address of the vector of bit references. -/
  start : ℕ
  /-- Actual addresses and bits in most-significant-first order. -/
  digits : List (ℕ × Bool)

/-- The complete raw argument code for one native lookup. -/
def Request.index (r : Request) : ℕ := readDigits 0 (r.digits.map Prod.snd)

/-- Load the bit address vector and initialize its accumulator. -/
def startLookup : Code := .block [.load 50 40, .binary .add 40 40 63, .load 52 40,
  .binary .add 40 40 63, .constant 55 0]

/-- Compute the physical table address and fetch its selected gadget ID. -/
def lookupWord : Code := .block [.binary .add 56 43 55,.load 55 56]

/-- Keep the read ID in the output bank for the subsequent sparse tally record. -/
def keepWord : Code := .block [.store 42 55,.binary .add 42 42 63]

/-- One selected table-position lookup for one vertex. -/
def body : Code := .block [startLookup,DiagonalTallyGather.gather,lookupWord,keepWord]

/-- Scan every public packet-vertex descriptor for this team. -/
def loop : Code := .whileLt 40 41 body

/-- Slots 45 through 47 give the descriptor base, vertex count and shared fixed table.
Slot 71 is a fresh bank for the selected ID words. -/
def setup : Code := .block [readFrame 40 60 61 45,readFrame 41 60 61 46,
  readFrame 43 60 61 47,readFrame 42 60 61 71,.binary .add 41 41 41,
  .binary .add 41 40 41,.constant 63 1]

/-- Entry before materializing the corresponding cube tally increments. -/
def packetLookup : Code := .seq setup loop

variable {w : ℕ}

/-- Values of the descriptor fields and the input addresses they reference. -/
def Request.resident (r : Request) (m : Memory w) (p : ℕ) : Prop :=
  (m p).val = r.start ∧ (m (p+1)).val = r.start+r.digits.length ∧
    DiagonalTallyMaterialize.digitRefsAt m r.start r.digits

/-- Loop registers for the input row interval, next output ID and shared fixed table. -/
def ready (s : Bank w) (p stop dst table : ℕ) : Prop :=
  (s 40).val = p ∧ (s 41).val = stop ∧ (s 42).val = dst ∧ (s 43).val = table ∧ (s 63).val = 1

/-- Each native row fetches a genuine value at the index computed from its reached
bits, at a cost of at most eight ticks per bit plus ten ticks for the row. -/
theorem body_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (r : Request) (p stop dst table : ℕ) (hs : ready s p stop dst table) (hr : r.resident m p)
    (hptr : p+2 < 2^w) (hout : dst+1 < 2^w) (haddr : table+r.index < 2^w) :
    ∃ es t, Runs pub mac body s m es t (Function.update m dst (m (table+r.index))) ∧
      traceCost es ≤ 10+8*r.digits.length ∧ ready t (p+2) stop (dst+1) table := by
  obtain ⟨h40,h41,h42,h43,h63⟩ := hs
  obtain ⟨head,stopDigits,hrefs⟩ := hr
  have ha : startLookup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp [startLookup,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,addressOpFits,addressOp,
      readings,h40,h63]; omega
  obtain ⟨a,t,ra,ca,ta⟩ := Code.runReadOnly startLookup pub mac m s ha
  have ht : ready t (p+2) stop dst table ∧ readings t 50 = r.start ∧
      readings t 52 = r.start+r.digits.length ∧ readings t 55 = 0 := by
    change (readings t 40 = _ ∧ readings t 41 = _ ∧ readings t 42 = _ ∧ readings t 43 = _ ∧
      readings t 63 = _) ∧ _
    rw [ta]
    simp [startLookup,Code.block,Code.evalNat,Function.update,addressOp,readings,
      h40,h41,h42,h43,h63,head,stopDigits]
  obtain ⟨b,u,rb,cb,_,u55,keep⟩ := DiagonalTallyGather.gather_runs pub mac t m (r.digits.map Prod.snd)
    r.start 0 (r.start+r.digits.length) ht.2.1 ht.2.2.2 ht.2.2.1 ht.1.2.2.2.2 (by simp)
    (DiagonalTallyMaterialize.digitsAt_of_refsAt m _ _ hrefs) (show r.index < 2^w by omega)
  have hu : ready u (p+2) stop dst table := by
    simpa only [ready,keep 40 (by decide) (by decide) (by decide),
      keep 41 (by decide) (by decide) (by decide),keep 42 (by decide) (by decide) (by decide),
      keep 43 (by decide) (by decide) (by decide),keep 63 (by decide) (by decide) (by decide)] using ht.1
  obtain ⟨u40,u41,u42,u43,u63⟩ := hu
  change (u 55).val = r.index at u55
  have hlookup : lookupWord.safeReadOnly w (readings pub) (readings m) (readings u) := by
    simp [lookupWord,Code.block,Code.safeReadOnly,readings,addressOpFits,u43,u55,haddr]
  obtain ⟨c,y,rc,cc,tc⟩ := Code.runReadOnly lookupWord pub mac m u hlookup
  have hy : ready y (p+2) stop dst table ∧ readings y 55 = (m (table+r.index)).val := by
    change (readings y 40 = _ ∧ readings y 41 = _ ∧ readings y 42 = _ ∧ readings y 43 = _ ∧
      readings y 63 = _) ∧ _
    rw [tc]
    simp [lookupWord,Code.block,Code.evalNat,readings,addressOp,Function.update,u40,u41,u42,u43,u55,u63]
  obtain ⟨⟨y40,y41,y42,y43,y63⟩,y55⟩ := hy
  have ys : y 55 = m (table+r.index) := Fin.ext y55
  let e := effect false y m keepWord
  have rd := effect_runs pub mac false y m keepWord (by decide)
  change Runs pub mac keepWord y m e.trace e.bank e.mem at rd
  have me : e.mem = Function.update m dst (m (table+r.index)) := by
    change Function.update m (y 42).val (y 55) = _
    rw [y42,ys]
  rw [me] at rd
  have y42' : (y 42+y 63).val = dst+1 := by rw [Fin.val_add,y42,y63,Nat.mod_eq_of_lt hout]
  have endState : ready e.bank (p+2) stop (dst+1) table := by
    simp [ready,e,keepWord,Code.block,effect,Function.update,BinaryOp.eval,y40,y41,y42',y43,y63]
  refine ⟨_,_,ra.seq (rb.seq (rc.seq rd)),?_,endState⟩
  unfold traceCost
  simp only [VPVNP.RAMBuckets.cost_append]
  change traceCost a+(traceCost b+(traceCost c+traceCost e.trace)) ≤ _
  have c₁ : startLookup.slots = 5 := by decide
  have c₂ : lookupWord.slots = 2 := by decide
  have c₃ : traceCost e.trace = 2 := (DiagonalTallyRAM.ordinary_cost (by decide) rd).trans rfl
  simp only [List.length_map] at cb
  omega

end DiagonalTallyPacket

end BorderVNP
end Computability
end OAI
end

-- CLEAN MODULE OAI.Computability.BorderVNP.DiagonalTallyRAMArena
section


/-!
# Physical allocation for the generated sparse pairs and the subtotal buffers

Starting immediately after the existing source data, the program writes the pairs,
clears the local counters, decodes the common rows, computes the global totals and
writes the machine-word bits. One spare word separates the totals and their bit output.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyScatter
open DiagonalTallyMaterialize (Operand storeAll storeAll_before)




/-- Runtime sizes and the fresh starting address for the tally workspace. -/
structure Arena where
  /-- First word after existing source buffers, including selected cube IDs. -/
  fresh : ℕ
  /-- Start of the subtotal fields in the common prefix. -/
  raw : ℕ
  /-- Number of parameters and gadget coordinates combined. -/
  dim : ℕ
  /-- Number of local weighted-use and checked scalar-count operands. -/
  count : ℕ
  /-- Number of teams sharing the common prefix. -/
  teams : ℕ
  /-- This team's position in the common prefix. -/
  team : ℕ
  /-- Fixed bit width of each common subtotal. -/
  width : ℕ

/-- A packed allocation of the four word arrays used by the tally table. -/
def Arena.frame (a : Arena) : Frame :=
  let localBase := a.fresh+2*a.count
  let claims := localBase+a.dim
  let totals := claims+a.teams*a.dim+a.dim
  {dim := a.dim, teams := a.teams,claims := claims,totals := totals,localBase := localBase,
   records := a.fresh,count := a.count,rawBits := a.raw,team := a.team,width := a.width}

/-- Address range for the Fourier query's little-endian bits. -/
def Arena.bitFrame (a : Arena) (w : ℕ) : DiagonalTallyUnpack.Frame :=
  {src := a.frame.totals, width := w, dst := a.frame.totals+a.dim+1,total := a.dim*w}

/-- The only initial bounds on the new memory and the common prefix. -/
structure Arena.Fits (a : Arena) (w directory : ℕ) : Prop where
  /-- Initial directory precedes the first writable output. -/
  dir : directory+45 ≤ a.fresh
  /-- Raw subtotal bits are already in the common header. -/
  raw : a.raw+(a.teams*a.dim)*a.width ≤ a.fresh
  /-- The end sentinel of the last allocated array fits. -/
  room : (a.bitFrame w).dst+a.dim*w < 2^w
  /-- This team's rectangular row exists. -/
  team : a.team<a.teams
  /-- The broadcast loop counter fits even for a zero-dimensional table. -/
  teams : a.teams<2^w
  /-- Common fields fit in a physical word. -/
  width : a.width≤w
  /-- Physical serialization has a positive digit width. -/
  positive : 0<w

theorem Arena.Fits.frameFit {a : Arena} {w directory : ℕ} (h : a.Fits w directory) :
    a.frame.addressesFit w directory := by
  obtain ⟨dir,raw,room,team,teams,width,_⟩ := h
  simp only [Arena.bitFrame,Arena.frame] at room ⊢
  unfold Frame.addressesFit
  dsimp only
  omega

theorem Arena.Fits.bitFit {a : Arena} {w directory : ℕ} (h : a.Fits w directory) :
    (a.bitFrame w).fits w := by
  obtain ⟨_,_,room,_,_,_,hw⟩ := h
  simp [Arena.bitFrame,DiagonalTallyUnpack.Frame.fits,Nat.mul_div_cancel _ hw,hw] at room ⊢
  omega

variable {w : ℕ}

/-- Source memory following record generation and explicit zero initialization. -/
def Arena.initialized (a : Arena) (m : Memory w) (os : List Operand) : Memory w :=
  cleared (storeAll m a.fresh os) a.frame.localBase a.dim

theorem Arena.initialized_before (a : Arena) (m : Memory w) (os : List Operand)
    (p : ℕ) (hp : p<a.fresh) : a.initialized m os p=m p := by
  have h : p<a.frame.localBase := by change p<a.fresh+2*a.count; omega
  simp [Arena.initialized,cleared,Nat.not_le_of_lt h,storeAll_before m a.fresh p os hp]

private theorem increment_outside (base dim p : ℕ) (rs : List (ℕ × ℕ)) (hc : ∀ r∈rs,r.1<dim)
    (hp : p<base ∨ base+dim≤p) : incrementAt base p rs=0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have hd := hc r List.mem_cons_self
    have he : base+r.1≠p := by omega
    simp [incrementAt,he,ih (fun x hx => hc x (.tail _ hx))]

/-- Derive all native-input conditions from the source memory, raw fields, and ordinary
word bounds. Local counters may contain arbitrary values on entry. -/
theorem Arena.input (a : Arena) (pub : Arg → Word w) (m : Memory w) (os : List Operand)
    (xs : List (List Bool)) (p : ℕ) (hfit : a.Fits w (pub 0).val) (hr : a.frame.resident pub m)
    (hops : DiagonalTallyMaterialize.supplied m a.fresh p os)
    (hcount : os.length=a.count) (coords : ∀ o∈os,o.pair.1<a.dim)
    (sums : ∀ j<a.dim,incrementAt a.frame.localBase (a.frame.localBase+j) (os.map Operand.pair)<2^w)
    (bits : DiagonalTallyBits.WordsAt m a.raw xs) (num : xs.length=a.teams*a.dim)
    (lengths : ∀ x∈xs,x.length=a.width) :
    Input a.frame pub (a.initialized m os) (os.map Operand.pair) xs := by
  let f := a.frame
  let m' := a.initialized m os
  have hdr := hfit.dir
  have hraw := hfit.raw
  have hc (r : ℕ × ℕ) (hr : r ∈ os.map Operand.pair) : r.1 < a.dim := by
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hr
    exact coords o ho
  have resident := resident_congr f pub m m' hr (fun j _ hj => a.initialized_before m os j (by omega))
  have generated := DiagonalTallyMaterialize.storeAll_recordsAt m a.fresh os (DiagonalTallyMaterialize.supplied_fits m _ p os hops)
  have recAt := recordsAt_congr _ m' _ _ generated (by
    intro j _ hj
    simp only [List.length_map,hcount] at hj
    have ht : j<f.localBase := hj
    simp [m',Arena.initialized,cleared,show ¬a.frame.localBase≤j from Nat.not_le_of_lt ht])
  refine Input.of_disjoint f pub m' _ xs hfit.frameFit resident recAt
    (by simpa only [f,Arena.frame,List.length_map] using hcount) hc ?_ ?_ num lengths ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro q
    by_cases hq : f.localBase≤q ∧ q<f.localBase+a.dim
    · change a.frame.localBase≤q ∧ q<a.frame.localBase+a.dim at hq
      have zeroWord : m' q=0 := by simp [m',Arena.initialized,cleared,hq.1,hq.2]
      rw [zeroWord,Fin.val_zero,zero_add]
      have he := sums (q-a.frame.localBase) (by omega)
      change incrementAt a.frame.localBase q (os.map Operand.pair) < 2^w
      simpa only [Nat.add_sub_of_le hq.1] using he
    · have hz := increment_outside f.localBase a.dim q _ hc (by omega)
      rw [hz,Nat.add_zero]; exact (m' q).isLt
  · apply DiagonalTallyBits.words_congr m m' a.raw a.width xs bits lengths
    intro j _ hj
    rw [num] at hj
    exact a.initialized_before m os j (by omega)
  all_goals dsimp only [f,Arena.frame,separated]; first | omega | rw [Nat.mul_comm a.dim a.teams]; omega

/-- The output-bit frame is readable after the generated counters and decoded broadcast
have been written. -/
theorem Arena.finalFrame (a : Arena) (pub : Arg → Word w) (m : Memory w) (os : List Operand)
    (xs : List (List Bool)) (hfit : a.Fits w (pub 0).val)
    (hframe : serializeFrame pub m (a.bitFrame w) a.dim)
    (hi : Input a.frame pub (a.initialized m os) (os.map Operand.pair) xs) :
    serializeFrame pub (resultBank a.frame (os.map Operand.pair) xs (a.initialized m os)) (a.bitFrame w) a.dim := by
  have hdr := hfit.dir
  apply resultBank_serializeFrame a.frame (a.bitFrame w) pub _ _ xs hi
  · dsimp only [serializeFrame] at hframe ⊢
    repeat' rw [a.initialized_before m os _ (by omega)]
    exact hframe
  all_goals dsimp only [Arena.frame,separated]; omega

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI
end

-- CLEAN MODULE OAI.Fused.B0282x1b
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyRAMEvaluation
section
/-! # The complete native tally evaluator on its physical allocation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyScatter
open DiagonalTallyMaterialize (Operand storeAll storeAll_before)


/-- Materialize the sparse records and initialize this team's local counter array. -/
def prepareTallies : Code := .seq DiagonalTallyMaterialize.materialize clear

/-- Compute the local increments, check the common row, aggregate and serialize every
parameter exponent and scalar multiplicity for the residue reader. -/
def evaluateTallies : Code := .seq prepareTallies complete

variable {w : ℕ}

/-- The initial data at the entry following the private cell and cube lookup calls.
Every condition concerns the input memory or natural sizes of the source records. -/
structure Arena.Source (a : Arena) (pub : Arg → Word w) (m : Memory w)
    (os : List Operand) (xs : List (List Bool)) (p : ℕ) : Prop where
  /-- Address space for this team's arena. -/
  fits : a.Fits w (pub 0).val
  /-- Scalar directory at entry. -/
  directory : a.frame.resident pub m
  /-- Output encoder directory at entry. -/
  bitsDirectory : serializeFrame pub m (a.bitFrame w) a.dim
  /-- First physical input descriptor, passed from cell and packet evaluation. -/
  inputPtr : (m ((pub 0).val+44)).val=p
  /-- Native inputs, including the actual returned values reached by the five-word descriptors. -/
  operands : DiagonalTallyMaterialize.supplied m a.fresh p os
  /-- Number of source operands. -/
  count : os.length=a.count
  /-- Every parameter and gadget ID belongs to this common coordinate bank. -/
  coords : ∀ o∈os,o.pair.1<a.dim
  /-- The sums of nonnegative local increments fit into a word. -/
  sums : ∀ j<a.dim,incrementAt a.frame.localBase (a.frame.localBase+j) (os.map Operand.pair)<2^w
  /-- The common prefix provides the actual raw bit words in memory. -/
  raw : DiagonalTallyBits.WordsAt m a.raw xs
  /-- Rectangular field count. -/
  number : xs.length=a.teams*a.dim
  /-- Fixed field width. -/
  lengths : ∀ x∈xs,x.length=a.width

/-- The natural increment at one true coordinate before the common claim is read. -/
def Arena.localRow (a : Arena) (os : List Operand) (c : ℕ) : ℕ :=
  incrementAt a.frame.localBase (a.frame.localBase+c) (os.map Operand.pair)

/-- Complete step bound with sparse input work and the explicit rectangular decode,
aggregation and serialization work. -/
def Arena.work (a : Arena) (w : ℕ) (os : List Operand) : ℕ :=
  DiagonalTallyMaterialize.setup.slots+21*os.length+8*(os.map fun o => o.digits.length).sum+1+
    (clearSetup.slots+4*a.dim+1)+costBound a.frame+serializeSetup.slots+10*(a.dim*w)+1

theorem supplied_ptr_bound (m : Memory w) (limit p : ℕ) (os : List Operand)
    (h : DiagonalTallyMaterialize.supplied m limit p os) (pfit : p<2^w) (room : limit<2^w) :
    p+5*os.length < 2^w := by
  induction os generalizing p with
  | nil => simpa using pfit
  | cons o os ih =>
    obtain ⟨hp,_,_,_,tail⟩ := h
    have h := ih (p+5) tail (by omega)
    simp only [List.length_cons,Nat.mul_succ]; omega

theorem Arena.prepare_runs (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (os : List Operand) (xs : List (List Bool)) (p : ℕ)
    (h : a.Source pub m os xs p) :
    ∃ es t, Runs pub mac prepareTallies s m es t (a.initialized m os) ∧
      traceCost es ≤ DiagonalTallyMaterialize.setup.slots+21*os.length+
        8*(os.map fun o => o.digits.length).sum+1+(clearSetup.slots+4*a.dim+1) := by
  have hf := h.fits.frameFit
  have hroom : a.fresh+2*a.count<2^w := hf.2.2.1
  have dir := h.fits.dir
  have hdir : (pub 0).val+44<2^w := by omega
  have hptr : p<2^w := h.inputPtr ▸ (m ((pub 0).val+44)).isLt
  have frame : DiagonalTallyMaterialize.frameAt pub m p a.fresh os.length :=
    ⟨h.inputPtr,h.directory.2.2.1,h.directory.2.2.2.1.trans h.count.symm⟩
  obtain ⟨x,t,rx,hx,_,_⟩ := DiagonalTallyMaterialize.materialize_runs pub mac s m os p a.fresh a.fresh
    frame h.operands le_rfl hdir (supplied_ptr_bound m _ _ os h.operands hptr (by omega)) (h.count ▸ hroom)
  have resident := resident_congr a.frame pub m (storeAll m a.fresh os) h.directory
    (fun j _ hj => storeAll_before m a.fresh j os (by omega))
  obtain ⟨y,u,ry,hy⟩ := clear_runs pub mac t (storeAll m a.fresh os) a.frame resident hf
  refine ⟨_,_,rx.seq ry,?_⟩
  rw [show traceCost (x++y) = traceCost x+traceCost y from VPVNP.RAMBuckets.cost_append ..]
  exact Nat.add_le_add hx hy

private theorem Arena.initialized_count (a : Arena) (m : Memory w) (os : List Operand) (c : ℕ) (hc : c<a.dim) :
    DiagonalTallyScatter.after a.frame.localBase (os.map Operand.pair) (a.initialized m os) (a.frame.localBase+c) =
      word w (a.localRow os c) := by
  simp [DiagonalTallyScatter.after,Arena.initialized,cleared,Arena.localRow,hc]

/-- Genuine execution from the source memory for every matching local row. Every output
bit is the corresponding low-to-high bit of the global sum read from the common prefix. -/
theorem evaluateTallies_runs (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (os : List Operand) (xs : List (List Bool)) (p : ℕ)
    (h : a.Source pub m os xs p)
    (matchRow : ∀ c<a.dim,word w (a.localRow os c)=claimWord a.frame xs a.team c) :
    ∃ es t m', Runs pub mac evaluateTallies s m es t m' ∧ traceCost es ≤ a.work w os ∧
      (∀ e ∈ es, e.choices=[] ∧ e.sign=.plus ∧ e.action.extra=0) ∧
      ∀ c<a.dim, ∀ j<w, m' ((a.bitFrame w).dst+(c*w+j)) =
        word w (((∑ i : Fin a.teams,claimWord (w := w) a.frame xs i.val c).val.testBit j).toNat) := by
  obtain ⟨x,t,rx,hx⟩ := a.prepare_runs pub mac s m os xs p h
  have hi := a.input pub m os xs p h.fits h.directory h.operands h.count h.coords h.sums h.raw h.number h.lengths
  have hdir : (pub 0).val+43<2^w := by
    have hd := h.fits.dir
    have hroom : a.fresh+2*a.count<2^w := h.fits.frameFit.2.2.1
    omega
  obtain ⟨y,u,mu,ry,hy,_,bits⟩ := complete_runs pub mac t (a.initialized m os) a.frame (a.bitFrame w)
    (os.map Operand.pair) xs hi (fun c hc => (a.initialized_count m os c hc).trans (matchRow c hc))
    h.fits.bitFit hdir rfl (a.finalFrame pub m os xs h.fits h.bitsDirectory hi)
  have run := rx.seq ry
  refine ⟨_,_,_,run,?_,ordinary_run (show ordinary evaluateTallies = true by decide) run,bits⟩
  rw [show traceCost (x++y) = traceCost x+traceCost y from VPVNP.RAMBuckets.cost_append ..]
  change traceCost y ≤ costBound a.frame+serializeSetup.slots+10*(a.dim*w)+1 at hy
  unfold Arena.work; omega

/-- Conversely, every returning execution forces the numerical claim of this team. -/
theorem evaluateTallies_sound (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (os : List Operand) (xs : List (List Bool)) (p : ℕ)
    (h : a.Source pub m os xs p) {es t mt} (run : Runs pub mac evaluateTallies s m es t mt) :
    ∀ c<a.dim,word w (a.localRow os c)=claimWord a.frame xs a.team c := by
  obtain ⟨_,u,rx,_⟩ := a.prepare_runs pub mac s m os xs p h
  have hi := a.input pub m os xs p h.fits h.directory h.operands h.count h.coords h.sums h.raw h.number h.lengths
  cases run with
  | atom h _ _ => cases h
  | seq prep rest =>
    obtain ⟨_,rfl,rfl⟩ := rx.unique_of_deterministic (by decide) prep
    intro c hc
    exact (a.initialized_count m os c hc).symm.trans
      (complete_sound pub mac u (a.initialized m os) a.frame (os.map Operand.pair) xs hi rest c hc)

/-- When the actual natural rows are supplied in the common prefix, the physical
output bank carries the bits of their ordinary integer sums. This includes all carries
between little-endian digits and uses one instruction history for each fixed assignment. -/
theorem evaluateTallies_natural_runs (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (os : List Operand) (p : ℕ) (rows : Fin a.teams → Fin a.dim → ℕ)
    (h : a.Source pub m os (broadcast a.width rows) p) (rowFit : ∀ i c, rows i c<2^a.width)
    (localCounts : ∀ c, a.localRow os c.val = rows ⟨a.team,h.fits.team⟩ c)
    (sumFit : ∀ c, ∑ i, rows i c < 2^w) :
    ∃ es t m', Runs pub mac evaluateTallies s m es t m' ∧ traceCost es ≤ a.work w os ∧
      (∀ e ∈ es, e.choices=[] ∧ e.sign=.plus ∧ e.action.extra=0) ∧
      ∀ c : Fin a.dim, ∀ j<w, m' ((a.bitFrame w).dst+(c.val*w+j)) =
        word w (((∑ i,rows i c).testBit j).toNat) := by
  have each (i : Fin a.teams) (c : Fin a.dim) :
      claimWord (w := w) a.frame (broadcast a.width rows) i.val c.val=word w (rows i c) := by
    exact (claimWord_fieldWord a.frame rfl _ i c).trans (fieldWord_broadcast rows rowFit i c)
  obtain ⟨es,t,mt,run,work,trace,bits⟩ := evaluateTallies_runs a pub mac s m os _ p h (fun c hc =>
    (congrArg (word w) (localCounts ⟨c,hc⟩)).trans (each ⟨a.team,h.fits.team⟩ ⟨c,hc⟩).symm)
  refine ⟨es,t,mt,run,work,trace,fun c j hj => ?_⟩
  exact (bits c.val c.isLt j hj).trans (congrArg (fun q : ℕ => word w (q.testBit j).toNat)
    (claimSum_val (w := w) a.frame _ c.val (fun i => rows i c) (fun i => each i c) (sumFit c)))

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyRAMAllocate
section
/-! # Installing count-dependent tally pointers by native word arithmetic -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

/-- The runtime count in slot 35 comes from the current operand schedule. All five
derived pointer and width fields are calculated and stored after that count is available. -/
def allocateTallies : Code := .block [
  readFrame 48 60 61 34,readFrame 49 60 61 35,readFrame 50 60 61 33,
  readFrame 51 60 61 38,readFrame 52 60 61 101,.constant 53 1,
  .binary .add 54 49 49,.binary .add 54 48 54,.binary .add 55 54 50,
  .binary .mul 56 51 50,.binary .add 56 55 56,.binary .add 56 56 50,
  .binary .add 57 56 50,.binary .add 57 57 53,
  writeFrame 54 60 61 32,writeFrame 55 60 61 37,writeFrame 56 60 61 41,
  writeFrame 57 60 61 42,writeFrame 52 60 61 43]

/-- Initial scalar words supplied by the earlier packet, cell, and broadcast phases. -/
def Arena.seed {w : ℕ} (a : Arena) (pub : Arg → Word w) (m : Memory w) (p : ℕ) : Prop :=
  let d := (pub 0).val
  (m (d+33)).val=a.dim ∧ (m (d+34)).val=a.fresh ∧ (m (d+35)).val=a.count ∧
    (m (d+36)).val=a.raw ∧ (m (d+38)).val=a.teams ∧ (m (d+39)).val=a.team ∧
    (m (d+40)).val=a.width ∧ (m (d+44)).val=p ∧ (m (d+101)).val=w

/-- The five shared-memory updates performed by the allocator. -/
def Arena.installed (a : Arena) (w d : ℕ) (m : ℕ → ℕ) : ℕ → ℕ :=
  let m₁ := Function.update m (d+32) a.frame.localBase
  let m₂ := Function.update m₁ (d+37) a.frame.claims
  let m₃ := Function.update m₂ (d+41) a.frame.totals
  let m₄ := Function.update m₃ (d+42) (a.bitFrame w).dst
  Function.update m₄ (d+43) w

/-- Every source outside the tally pointer slots survives installation. -/
theorem Arena.installed_outside (a : Arena) (w d : ℕ) (m : ℕ → ℕ) (q : ℕ)
    (hq : q≠d+32 ∧ q≠d+37 ∧ q≠d+41 ∧ q≠d+42 ∧ q≠d+43) :
    a.installed w d m q=m q := by
  simp [Arena.installed,Function.update_of_ne,hq]

variable {w : ℕ}

set_option maxRecDepth 6000 in
/-- Genuine fixed table execution writes the current count-dependent arena allocation,
including the final Fourier bit-buffer address and the actual machine word width. -/
theorem allocateTallies_runs (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (p : ℕ) (hseed : a.seed pub m p)
    (fit : a.Fits w (pub 0).val) (hdir : (pub 0).val+101<2^w) :
    ∃ es t m', Runs pub mac allocateTallies s m es t m' ∧ traceCost es ≤ allocateTallies.slots ∧
      readings m' = a.installed w (pub 0).val (readings m) ∧
      a.frame.resident pub m' ∧ serializeFrame pub m' (a.bitFrame w) a.dim ∧
      (m' ((pub 0).val+44)).val=p := by
  obtain ⟨hd,hfresh,he,hraw,hR,hi,hb,hp,hw⟩ := hseed
  let z := NatState.ofWords s m
  have room := fit.room
  simp only [Arena.bitFrame,Arena.frame] at room
  have hw' : w ≠ 0 := by rintro rfl; simp at hdir
  have safe : allocateTallies.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [allocateTallies,readFrame,writeFrame,Code.block,Code.fixedSafe,
      Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,Function.update,
      z,NatState.ofWords,readings,hd,hfresh,he,hR,hw']
    omega
  obtain ⟨es,t,mt,r,hc,eq⟩ := allocateTallies.runFixed pub mac s m safe
  have heq := congrArg NatState.mem eq
  have himage : readings mt = a.installed w (pub 0).val (readings m) := by
    simpa (config := {decide := true}) [Arena.installed,Arena.bitFrame,Arena.frame,
      allocateTallies,readFrame,writeFrame,Code.block,Code.fixedEval,Code.evalNat,addressOp,Function.update,
      NatState.ofWords,readings,hd,hfresh,he,hR,hw,two_mul] using heq
  have lookup (k : ℕ) : (mt ((pub 0).val+k)).val = a.installed w (pub 0).val (readings m) ((pub 0).val+k) :=
    congrFun himage _
  refine ⟨es,t,mt,r,hc,himage,?_,?_,?_⟩
  all_goals
    simp (config := {decide := true}) [Frame.resident,serializeFrame,lookup,Arena.installed,
      Arena.bitFrame,Arena.frame,Function.update,readings,hd,hfresh,he,hraw,hR,hi,hb,hp]

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyRAMAllocatedRun
section
/-! # The complete tally instruction path with its runtime allocator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyScatter
open DiagonalTallyMaterialize (Operand digitRefsAt supplied)

/-- Allocate from the delivered count, generate the records, clear the scratch bank,
verify the team's row and serialize the sums of the entire common table. -/
def allocateAndEvaluate : Code := .seq allocateTallies evaluateTallies

/-- Exact read footprint of the delivered sparse operand descriptors. -/
def operandReads (p : ℕ) (os : List Operand) (q : ℕ) : Prop :=
  match os with
  | [] => False
  | o::tail => (p≤q ∧ q<p+5) ∨ q=o.offsetAddr ∨ q=o.placeAddr ∨
    (o.digitsAddr≤q ∧ q<o.digitsAddr+o.digits.length) ∨ (∃ r∈o.digits,r.1=q) ∨ operandReads (p+5) tail q

/-- These are precisely the physical words updated by the allocator. -/
def outsidePointers (d q : ℕ) : Prop := q≠d+32 ∧ q≠d+37 ∧ q≠d+41 ∧ q≠d+42 ∧ q≠d+43

variable {w : ℕ}

private theorem refs_unchanged (m m' : Memory w) (p : ℕ) (ds : List (ℕ × Bool))
    (h : digitRefsAt m p ds) (he : ∀ q, (p≤q ∧ q<p+ds.length) ∨ (∃ r∈ds,r.1=q) → m' q=m q) :
    digitRefsAt m' p ds := by
  induction ds generalizing p with
  | nil => trivial
  | cons d ds ih =>
    obtain ⟨q,b⟩ := d
    refine ⟨(congrArg Fin.val (he p (.inl ⟨le_rfl,by simp⟩))).trans h.1,
      (congrArg Fin.val (he q (.inr ⟨(q,b),List.mem_cons_self,rfl⟩))).trans h.2.1,
      ih _ h.2.2 ?_⟩
    intro i hi
    rcases hi with hi | ⟨r,hr,rr⟩
    · apply he _ (.inl ⟨by omega,?_⟩); simp; omega
    · exact he _ (.inr ⟨r,.tail _ hr,rr⟩)

theorem supplied_unchanged (m m' : Memory w) (p limit : ℕ) (os : List Operand)
    (hs : supplied m limit p os) (he : ∀ q, operandReads p os q → m' q=m q) :
    supplied m' limit p os := by
  induction os generalizing p with
  | nil => trivial
  | cons o os ih =>
    obtain ⟨hptr,before,⟨a,b,c,d,e,f,g,r⟩,fit,tail⟩ := hs
    have hq (j : ℕ) (hj : j<5) : (m' (p+j)).val=(m (p+j)).val :=
      congrArg Fin.val (he _ (.inl ⟨by omega,by omega⟩))
    have hOff := congrArg Fin.val (he _ (.inr (.inl rfl)))
    have hPlace := congrArg Fin.val (he _ (.inr (.inr (.inl rfl))))
    refine ⟨hptr,before,⟨?_,(hq 1 (by decide)).trans b,hOff.trans c,
      (hq 2 (by decide)).trans d,(hq 3 (by decide)).trans e,(hq 4 (by decide)).trans f,hPlace.trans g,
      refs_unchanged m m' o.digitsAddr o.digits r ?_⟩,fit,ih (p+5) tail ?_⟩
    · simpa using (hq 0 (by decide)).trans a
    · intro q h
      apply he _ (.inr (.inr (.inr ?_)))
      exact h.elim Or.inl (fun z => .inr (.inl z))
    · intro q h
      exact he _ (.inr (.inr (.inr (.inr (.inr h)))))

/-- Recover the full source-frame condition from the original memory after the allocator
writes its five pointer slots. The operand and raw-broadcast conditions require only the
physical words actually reached by the later probes. -/
theorem Arena.source_after_allocation (a : Arena) (pub : Arg → Word w) (m mt : Memory w)
    (os : List Operand) (xs : List (List Bool)) (p : ℕ) (fit : a.Fits w (pub 0).val)
    (image : readings mt=a.installed w (pub 0).val (readings m))
    (dir : a.frame.resident pub mt) (outFrame : serializeFrame pub mt (a.bitFrame w) a.dim)
    (ptr : (mt ((pub 0).val+44)).val=p) (ops : supplied m a.fresh p os)
    (opSep : ∀ q, operandReads p os q → outsidePointers (pub 0).val q)
    (rawSep : ∀ q, a.raw≤q → q<a.raw+(a.teams*a.dim)*a.width → outsidePointers (pub 0).val q)
    (count : os.length=a.count) (coords : ∀ o∈os,o.pair.1<a.dim)
    (sums : ∀ c<a.dim,a.localRow os c<2^w)
    (raw : DiagonalTallyBits.WordsAt m a.raw xs) (num : xs.length=a.teams*a.dim)
    (lengths : ∀ b∈xs,b.length=a.width) :
    a.Source pub mt os xs p := by
  have keep (q : ℕ) (h : outsidePointers (pub 0).val q) : mt q=m q := by
    apply Fin.ext
    change readings mt q = readings m q
    rw [image,a.installed_outside _ _ _ _ h]
  refine ⟨fit,dir,outFrame,ptr,supplied_unchanged m mt p a.fresh os ops (fun q hq => keep q (opSep q hq)),
    count,coords,sums,?_,num,lengths⟩
  apply DiagonalTallyBits.words_congr m mt a.raw a.width xs raw lengths
  intro q hq hi
  rw [num] at hi
  exact keep q (rawSep q hq hi)

/-- A single fixed instruction table computes the natural global sums directly from
the actual pre-allocation state and the canonical common bit prefix. -/
theorem allocateAndEvaluate_natural_runs (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (os : List Operand) (p : ℕ) (rows : Fin a.teams → Fin a.dim → ℕ)
    (seed : a.seed pub m p) (fit : a.Fits w (pub 0).val) (hdir : (pub 0).val+101 < 2^w)
    (ops : supplied m a.fresh p os) (opSep : ∀ q, operandReads p os q → outsidePointers (pub 0).val q)
    (rawSep : ∀ q, a.raw≤q → q<a.raw+(a.teams*a.dim)*a.width → outsidePointers (pub 0).val q)
    (count : os.length=a.count) (coords : ∀ o∈os,o.pair.1<a.dim)
    (bits : DiagonalTallyBits.WordsAt m a.raw (broadcast a.width rows))
    (localCounts : ∀ c, a.localRow os c.val=rows ⟨a.team,fit.team⟩ c)
    (rowFit : ∀ i c,rows i c<2^a.width) (sumFit : ∀ c, ∑ i, rows i c<2^w) :
    ∃ es t m', Runs pub mac allocateAndEvaluate s m es t m' ∧
      traceCost es ≤ allocateTallies.slots+a.work w os ∧
      (∀ e∈es,e.choices=[] ∧ e.sign=.plus ∧ e.action.extra=0) ∧
      ∀ c : Fin a.dim, ∀ j<w, m' ((a.bitFrame w).dst+(c.val*w+j)) =
        word w (((∑ i,rows i c).testBit j).toNat) := by
  obtain ⟨x,t,mt,rx,hx,image,dir,output,ptr⟩ := allocateTallies_runs a pub mac s m p seed fit hdir
  have source := a.source_after_allocation pub m mt os (broadcast a.width rows) p fit image dir output ptr
    ops opSep rawSep count coords (fun j hj => by
      have he := localCounts ⟨j,hj⟩
      exact he ▸ (rowFit ⟨a.team,fit.team⟩ ⟨j,hj⟩).trans_le (Nat.pow_le_pow_right (by decide) fit.width))
    bits (by simp [broadcast]) (by
      intro b hb
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
      exact length_wordBits _)
  obtain ⟨y,u,mu,ry,hy,_,out⟩ := evaluateTallies_natural_runs a pub mac t mt os p rows source rowFit localCounts sumFit
  have run := rx.seq ry
  refine ⟨_,u,mu,run,?_,ordinary_run (show ordinary allocateAndEvaluate = true by decide) run,out⟩
  rw [show traceCost (x++y)=traceCost x+traceCost y from VPVNP.RAMBuckets.cost_append ..]
  exact Nat.add_le_add hx hy

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyPacketBank
section
/-! # Addressing the actual selector, antipodal ends and directed cube edges

Every packet has a fixed slot for its selector, a rectangle for the two kinds of
demand endpoints, and a rectangle for directed edges. Unused slots in the latter
are skipped by the lookup. Their contents are immaterial to the result.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Tally

open VPVNP.MotifBase VPVNP.RAMSerialization

/-- Little-endian integer code of a cube corner's binary coordinate tuple. -/
def vertexOrder (a : ℕ) : Vertex a ≃ Fin (Fintype.card (Vertex a)) :=
  (finFunctionFinEquiv : (Fin a → Fin 2) ≃ Fin (2^a)).trans (finCongr (by simp [Vertex]))

/-- Consecutive directed edges at one corner, ordered by their direction. -/
def edgeOrder (a : ℕ) : Edge a ≃ Fin (Fintype.card (Edge a)) :=
  ((vertexOrder a).prodCongr (Equiv.refl _)).trans
    (finProdFinEquiv.trans (finCongr (by simp [Edge])))

/-- Consecutive source and destination endpoint slots at each antipodal pair. -/
def endOrder (n : ℕ) : Ends n ≃ Fin (Fintype.card (Ends n)) :=
  ((vertexOrder n).prodCongr finTwoEquiv.symm).trans
    (finProdFinEquiv.trans (finCongr (by simp [Ends])))

/-- Copy number followed by the radix edge code of the ordered sequence in the selector. -/
def selectorOrder (n K h : ℕ) : Selector n K h ≃ Fin (Fintype.card (Selector n K h)) :=
  let tuple := (Equiv.piCongrRight fun _ : Fin h => edgeOrder (n+1)).trans finFunctionFinEquiv
  ((Equiv.refl (Fin K)).prodCongr tuple).trans
    (finProdFinEquiv.trans (finCongr (by simp [Selector])))

theorem edgeOrder_val (a : ℕ) (e : Edge a) :
    (edgeOrder a e).val = e.2.val+a*(vertexOrder a e.1).val := rfl

theorem endOrder_val (n : ℕ) (e : Ends n) :
    (endOrder n e).val = e.2.toNat+2*(vertexOrder n e.1).val := by
  cases e with
  | mk v b => cases b <;> rfl

variable {n b h K s D : ℕ}

/-- Per-edge public reservation for every possible selected term. -/
theorem supplyWidth_le (u : Selector n K h) (e : Edge (n+1)) (s : ℕ) :
    payload (onEdge s) u.2 e ≤ h*s := by
  unfold payload
  calc
    _ ≤ ∑ _ : Fin h, s := Finset.sum_le_sum fun _ _ => by unfold onEdge; split <;> omega
    _ = _ := by simp

/-- Width of the single physical selector field. -/
def selectorWidth (n K h : ℕ) : ℕ := Nat.clog 2 (Fintype.card (Selector n K h))

/-- Relative word address of one bit in a local demand endpoint. -/
def demandOffset (n b h K : ℕ) (e : Ends n) (j : Fin (h*b)) : ℕ :=
  selectorWidth n K h+(endOrder n e).val*(h*b)+j.val

/-- First supply word after the entire demand rectangle. -/
def supplyBase (n b h K : ℕ) : ℕ := selectorWidth n K h+Fintype.card (Ends n)*(h*b)

/-- Relative word address of one actual supply digit. The reservation uses the
uniform bound, so another term's narrower edge does not change this base. -/
def supplyOffset (n b h K s : ℕ) (e : Edge (n+1)) (j : ℕ) : ℕ :=
  supplyBase n b h K+(edgeOrder (n+1) e).val*(h*s)+j

/-- Total fixed reservation for one whole packet's publicly addressable bits. -/
def bankWidth (n b h K s : ℕ) : ℕ := supplyBase n b h K+Fintype.card (Edge (n+1))*(h*s)

private theorem rectangle_lt {m k : ℕ} (i : Fin m) {j : ℕ} (hj : j < k) :
    i.val*k+j < m*k := by
  have ht := Nat.mul_le_mul_right k (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at ht
  omega

/-- Endpoint words occupy the half-open interval between selector and supplies. -/
theorem demandOffset_range (e : Ends n) (j : Fin (h*b)) :
    selectorWidth n K h ≤ demandOffset n b h K e j ∧ demandOffset n b h K e j < supplyBase n b h K := by
  have hi := rectangle_lt (endOrder n e) j.isLt
  unfold demandOffset supplyBase; omega

/-- Every true supply edge bit lies inside the reserved packet region. -/
theorem supplyOffset_range (u : Selector n K h) (e : Edge (n+1)) (j : Fin (payload (onEdge s) u.2 e)) :
    supplyBase n b h K ≤ supplyOffset n b h K s e j.val ∧
      supplyOffset n b h K s e j.val < bankWidth n b h K s := by
  have hi := rectangle_lt (edgeOrder (n+1) e) (j.isLt.trans_le (supplyWidth_le u e s))
  unfold supplyOffset bankWidth; omega

private theorem rect_inj {m k : ℕ} {i i' : Fin m} {j j' : ℕ} (hj : j < k) (hj' : j' < k)
    (he : i.val*k+j = i'.val*k+j') : i = i' ∧ j = j' := by
  have h := congrArg (· % k) he
  simp [Nat.add_mod,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hj'] at h
  exact ⟨Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt hj) (Nat.add_right_cancel (h ▸ he))),h⟩

/-- The physical endpoint ordinal is recoverable uniquely from its bit address. -/
theorem demandOffset_injective {e e' : Ends n} {j j' : Fin (h*b)}
    (he : demandOffset n b h K e j = demandOffset n b h K e' j') : e = e' ∧ j = j' := by
  unfold demandOffset at he
  have hx : (endOrder n e).val*(h*b)+j.val = (endOrder n e').val*(h*b)+j'.val := by omega
  obtain ⟨a,z⟩ := rect_inj j.isLt j'.isLt hx
  exact ⟨(endOrder n).injective a, Fin.ext z⟩

/-- The shared supply edge and its digit are recoverable from the reserved address. -/
theorem supplyOffset_injective {e e' : Edge (n+1)} {j j' : ℕ} (hj : j<h*s) (hj' : j'<h*s)
    (he : supplyOffset n b h K s e j = supplyOffset n b h K s e' j') : e=e' ∧ j=j' := by
  unfold supplyOffset at he
  have hx : (edgeOrder (n+1) e).val*(h*s)+j = (edgeOrder (n+1) e').val*(h*s)+j' := by omega
  obtain ⟨a,z⟩ := rect_inj hj hj' hx
  exact ⟨(edgeOrder _).injective a,z⟩

/-- A relative packet address for each row digit. Incident half-edges at the two
vertices of a supply read the same edge-bit location. -/
def rowOffset (u : Selector n K h) (v : Vertex (n+1)) (k : RowBit u v b s) : ℕ :=
  match k with
  | .inl (.inl ⟨e,j⟩) => demandOffset n b h K (e.val,false) j
  | .inl (.inr ⟨e,j⟩) => demandOffset n b h K (e.val,true) j
  | .inr (.inl ⟨e,j⟩) => supplyOffset n b h K s e.val j.val
  | .inr (.inr ⟨e,j⟩) => supplyOffset n b h K s e.val j.val

/-- All locally referenced row digits belong to the packet. -/
theorem rowOffset_lt (u : Selector n K h) (v : Vertex (n+1)) (k : RowBit u v b s) :
    rowOffset u v k < bankWidth n b h K s := by
  cases k with
  | inl x =>
    cases x with
    | inl x | inr x =>
      exact (demandOffset_range ..).2.trans_le (Nat.le_add_right _ _)
  | inr x =>
    cases x with
    | inl x | inr x => exact (supplyOffset_range u _ _).2

end Cube.Tally

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyPacketRecipe
section
/-! # Fixed per-selector and per-vertex packet address recipes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Tally

open VPVNP.BurstRAM VPVNP.RAMSerialization VPVNP.MotifBase
open DiagonalResidueRAM DiagonalTallyGather

/-- One source for a lookup digit, given before the packet placement is known. -/
inductive Reference
  | literal (b : Bool)
  | packet (offset : ℕ)
  deriving DecidableEq

/-- A literal uses one of the two shared constant words. A packet offset is relative to
the actual packet bank selected by the current team's ownership record. -/
def Reference.address (base zeroAddr oneAddr : ℕ) : Reference → ℕ
  | .literal false => zeroAddr
  | .literal true => oneAddr
  | .packet k => base+k

/-- Compact native encoding in one public word. -/
def Reference.code : Reference → ℕ
  | .literal b => b.toNat
  | .packet k => k+2

variable {n b h K s D w : ℕ}

/-- The fixed numeric argument length of every lookup for this identity. -/
noncomputable def argumentWidth (n b h K s : ℕ) : ℕ :=
  selectorWidth n K h+Nat.clog 2 (Fintype.card (Vertex (n+1)))+maximumWidth n b h K s

/-- Static relative addresses, padding and vertex digits for one finite lookup template. -/
noncomputable def recipe (u : Selector n K h) (v : Vertex (n+1)) (b s : ℕ) : List Reference :=
  (List.ofFn fun j : Fin (selectorWidth n K h) => Reference.packet j.val).reverse ++
  (prefixDigits (vertexOrder _) v).map Reference.literal ++
  List.replicate (maximumWidth n b h K s-rowWidth u v b s) (.literal false) ++
  (List.ofFn fun k => Reference.packet (rowOffset u v ((bitOrder u v b s).symm k))).reverse

theorem recipe_length (u : Selector n K h) (v : Vertex (n+1)) (b s : ℕ) :
    (recipe u v b s).length = argumentWidth n b h K s := by
  have h := rowWidth_le u v b s
  simp [recipe,argumentWidth,prefixDigits]; omega

/-- Field values actually resident at the indicated physical packet base. Every
selector word has the finite radix encoding, and the reads of all supply endpoints
agree because they use the shared address for the edge. -/
structure BankAt (m : Memory w) (base : ℕ) (u : Selector n K h)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) : Prop where
  /-- The common packet selector in the fixed prefix. -/
  selector : ∀ j : Fin (selectorWidth n K h), (m (base+j.val)).val =
    ((VPVNP.RAMSerialization.wordBits _ ⟨(selectorOrder n K h u).val,
      (selectorOrder n K h u).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩) j).toNat
  /-- Both demand endpoint banks. -/
  demand : ∀ e j, (m (base+demandOffset n b h K e j)).val = (x e j).toNat
  /-- One supply word per directed edge. -/
  supply : ∀ e j, (m (base+supplyOffset n b h K s e j.val)).val = (z e j).toNat

/-- Local condition on the words a single owned cube vertex can actually read. Remote
ends and nonincident supply cables may occupy no initialized words on this team. -/
structure VertexAt (m : Memory w) (base : ℕ) (u : Selector n K h) (v : Vertex (n+1))
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) : Prop where
  /-- The common selector is available at the owner. -/
  selector : ∀ j : Fin (selectorWidth n K h), (m (base+j.val)).val =
    ((VPVNP.RAMSerialization.wordBits _ ⟨(selectorOrder n K h u).val,
      (selectorOrder n K h u).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩) j).toNat
  /-- The attached demand ends are local to the vertex. -/
  demand : ∀ e : Ends n, (if e.2 then stop e.1 else start e.1) = v → ∀ j,
    (m (base+demandOffset n b h K e j)).val = (x e j).toNat
  /-- Incident supply bits come either from the same group or the shared cut. -/
  supply : ∀ e : Edge (n+1), e.1=v ∨ head e=v → ∀ j,
    (m (base+supplyOffset n b h K s e j.val)).val = (z e j).toNat

/-- A complete physical packet bank induces every one of its local views. -/
theorem BankAt.atVertex {m : Memory w} {base : ℕ} {u : Selector n K h}
    {x : Ends n → Fin (h*b) → Bool} {z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool}
    (h : BankAt m base u x z) (v : Vertex (n+1)) : VertexAt m base u v x z :=
  ⟨h.selector,fun e _ => h.demand e,fun e _ => h.supply e⟩

/-- Concrete arguments to the table at a vertex of this physical packet. -/
def packetEntry (D b s : ℕ) (u : Selector n K h) (v : Vertex (n+1))
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) :
    TableEntry n b h K s := ⟨u,v,packetRow D b s u v (fun i => z i.val) (fun i => x i.val)⟩

/-- Native reference words read exactly the bits of the actual packet table position. -/
theorem recipe_reads_at (m : Memory w) (base zeroAddr oneAddr : ℕ) (u : Selector n K h)
    (v : Vertex (n+1)) (x : Ends n → Fin (h*b) → Bool)
    (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool)
    (hb : VertexAt m base u v x z) (hzero : (m zeroAddr).val = 0) (hone : (m oneAddr).val = 1) :
    ((recipe u v b s).map fun r => (m (r.address base zeroAddr oneAddr)).val) =
      (lookupDigits (selectorOrder n K h) (vertexOrder _) (packetEntry D b s u v x z)).map Bool.toNat := by
  have lit (b : Bool) : (m ((Reference.literal b).address base zeroAddr oneAddr)).val = b.toNat := by
    cases b <;> assumption
  have selectorEq :
      (List.ofFn fun j : Fin (selectorWidth n K h) => (m (base+j.val)).val) =
        List.ofFn (fun j : Fin (selectorWidth n K h) => ((VPVNP.RAMSerialization.wordBits _
          ⟨(selectorOrder n K h u).val,(selectorOrder n K h u).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩) j).toNat) :=
    congrArg List.ofFn (funext hb.selector)
  have rowEq (k : RowBit u v b s) :
      (m (base+rowOffset u v k)).val = (rowBits u v b s (packetEntry D b s u v x z).2.2 k).toNat := by
    change _ = (rowBits u v b s (packetRow D b s u v (fun i => z i.val) (fun i => x i.val)) k).toNat
    rw [packetRow_bits (D := D) (s := s) (b := b) u v (fun i => z i.val) (fun i => x i.val) k]
    cases k with
    | inl j =>
      cases j with
      | inl j => exact hb.demand (j.1.val,false) j.1.property j.2
      | inr j => exact hb.demand (j.1.val,true) j.1.property j.2
    | inr j =>
      cases j with
      | inl j => exact hb.supply _ (.inl j.1.property) j.2
      | inr j => exact hb.supply _ (.inr j.1.property) j.2
  have atPacket (i : ℕ) : (Reference.packet i).address base zeroAddr oneAddr = base+i := rfl
  simp only [recipe,lookupDigits,packetEntry,List.map_append,List.map_reverse,List.map_ofFn,
    Function.comp_def,atPacket,List.map_replicate,lit,prefixDigits,
    VPVNP.BurstRAM.wordBits,physicalDigits,selectorEq]
  simp only [rowEq,packetEntry]
  rfl

/-- A complete bank also realizes every vertex's recipe. -/
theorem recipe_reads (m : Memory w) (base zeroAddr oneAddr : ℕ) (u : Selector n K h)
    (v : Vertex (n+1)) (x : Ends n → Fin (h*b) → Bool)
    (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool)
    (hb : BankAt m base u x z) (hzero : (m zeroAddr).val = 0) (hone : (m oneAddr).val = 1) :
    ((recipe u v b s).map fun r => (m (r.address base zeroAddr oneAddr)).val) =
      (lookupDigits (selectorOrder n K h) (vertexOrder _) (packetEntry D b s u v x z)).map Bool.toNat :=
  recipe_reads_at m base zeroAddr oneAddr u v x z (hb.atVertex v) hzero hone

/-- Fixed size of the row-ID directory: no lookup index exceeds this many slots. -/
theorem lookupIndex_lt (e : TableEntry n b h K s) :
    lookupIndex (selectorOrder n K h) (vertexOrder _) e < 2^argumentWidth n b h K s := by
  rw [← lookupDigits_index]
  let bs := lookupDigits (selectorOrder n K h) (vertexOrder _) e
  have hv := VPVNP.TapeWord.value_lt bs.reverse
  have hr := readDigits_reverse bs.reverse
  simp only [List.reverse_reverse,List.length_reverse] at hv hr
  have len : bs.length = argumentWidth n b h K s := by
    have h := rowWidth_le e.1 e.2.1 b s
    simp [bs,lookupDigits,prefixDigits,physicalDigits,argumentWidth,selectorWidth]; omega
  rw [← hr,len] at hv
  exact hv

end Cube.Tally

end BorderVNP
end Computability
end OAI
end
end

-- CLEAN MODULE OAI.Compact.P065
section


-- ORIGINAL MODULE OAI.Fused.B0283x1
section


-- SOURCE OAI.Computability.BorderVNP.RoutingISAExternalSeed
section
/-! # Native seed-prefix execution and memory image -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.ExternalSeed

open VPVNP.BurstRAM DiagonalResidueRAM Packing.Directory.ISA CompactMachine

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- The physical prefix invariant, measured in processed boundary words. -/
structure At (initial : Bank w) (original : Memory w) (xs : List Bool) (src dst i : ℕ) (z : NatState) : Prop
    extends Frame initial src xs.length z where
  /-- Number of source bits already processed. -/
  index : z.reg 6 = i
  /-- Next free destination address. -/
  cursor : z.reg 20 = dst+12*i
  /-- Exact completed records, with the original memory everywhere else. -/
  memory : z.mem = readings (putWords original dst (recordPrefix w xs i))

/-- The next reverse source read is still the original word, even after the prefix stores. -/
theorem source_unchanged {initial s : Bank w} {m original : Memory w} {src dst i : ℕ}
    {xs : List Bool} (h : At initial original xs src dst i (.ofWords s m)) (hi : i < xs.length)
    (separate : CompactWrite.Disjoint src xs.length dst (12*xs.length)) :
    m (src+(xs.length-i-1)) = original (src+(xs.length-i-1)) := by
  apply Fin.ext
  have e := congrFun h.memory (src+(xs.length-i-1))
  change _ = (putWords original dst (recordPrefix w xs i) _).val at e
  rw [putWords_outside] at e
  · exact e
  · rw [length_prefix xs hi.le]
    rcases separate with left | right <;> omega

/-- One successful native iteration consumes one reverse input bit and appends its actual record. -/
theorem step_run {initial s : Bank w} {m original : Memory w} {src dst i : ℕ} {xs : List Bool}
    (h : At initial original xs src dst i (.ofWords s m)) (hi : i < xs.length)
    (separate : CompactWrite.Disjoint src xs.length dst (12*xs.length))
    (srcFit : src+xs.length ≤ 2^w) (dstFit : dst+12*xs.length < 2^w)
    (value : (original (src+(xs.length-i-1))).val = xs[xs.length-i-1].toNat) :
    BoundedRun pub macros step s m step.slots (At initial original xs src dst (i+1)) := by
  let bit := xs[xs.length-i-1]
  let a := dst+12*i
  have live : (m (src+(xs.length-i-1))).val = bit.toNat := (source_unchanged h hi separate) ▸ value
  obtain ⟨es,t,readRun,cost,f,index,digit,cursor⟩ :=
    read_run (pub := pub) (macros := macros) bit h.toFrame hi h.index srcFit live
  have hw : 1 < 2^w := f.one.symm.trans_lt (t 1).isLt
  have regOne : t 1 = word w 1 := Fin.ext (f.one.trans (word_val w 1 hw).symm)
  have regZero : t 0 = word w 0 := Fin.ext (f.zero.trans (word_val w 0 (by omega)).symm)
  have address : t 20 = word w a := by
    rw [cursor]
    exact Fin.ext (h.cursor.trans (word_val w a (by dsimp [a]; omega)).symm)
  have fit : a+recordRegs.length < 2^w := by change dst+12*i+12 < 2^w; omega
  obtain ⟨fs,push,cost'⟩ := pushWords_runs pub macros recordRegs t m a address regOne fit (by decide)
  rw [recordRegs_map t bit regZero regOne digit] at push
  have mem : m = putWords original dst (recordPrefix w xs i) := funext fun j => Fin.ext (congrFun h.memory j)
  have updated : putWords m a ((literalRecord bit).map (fun b => word w b.toNat)) =
      putWords original dst (recordPrefix w xs (i+1)) := by
    rw [prefix_succ xs hi, putWords_append, length_prefix xs hi.le, ← mem]
  rw [updated] at push
  refine ⟨_,_,_,readRun.seq push,?_,?_⟩
  · rw [show traceCost (es++fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append .., cost']
    change traceCost es + 25 ≤ read.slots + 25
    omega
  · have keep (j : Reg) (hj : j ≠ 20) : (Function.update t 20 (word w (a+recordRegs.length)) j).val =
        (t j).val := congrArg Fin.val (Function.update_of_ne hj ..)
    refine ⟨⟨(keep 0 (by decide)).trans f.zero, (keep 1 (by decide)).trans f.one,
      (keep 3 (by decide)).trans f.source, (keep 4 (by decide)).trans f.length,
      (keep 7 (by decide)).trans f.saved, fun j hj hn => (keep j hn).trans (f.keep j hj hn)⟩,
      (keep 6 (by decide)).trans index,?_,rfl⟩
    change (Function.update t 20 (word w (a+recordRegs.length)) 20).val = dst+12*(i+1)
    rw [Function.update_self, word_val _ _ fit]
    change dst+12*i+12 = dst+12*(i+1)
    omega

/-- The fixed entry routine initializes the scan from the caller's three argument registers. -/
theorem setup_run (s : Bank w) (m : Memory w) (xs : List Bool) {src dst : ℕ}
    (hw : 0 < w) (base : (s 3).val = src) (count : (s 4).val = xs.length)
    (dest : (s 5).val = dst) :
    BoundedRun pub macros setup s m setup.slots (At s m xs src dst 0) := by
  have one := Nat.one_lt_two_pow hw.ne'
  have safe : setup.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [setup, Code.block, Code.fixedSafe, Code.safeReadOnly, one]
  apply (setup.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  constructor
  · constructor
    all_goals simp (config := {decide := true}) [setup, Code.block, Code.fixedEval, Code.evalNat,
      NatState.ofWords, readings, base, count]
    intro r hr hn
    have ne (j : Reg) (hj : ¬ Preserved j) : r ≠ j := fun e => hj (e ▸ hr)
    simp [readings, Function.update_of_ne, hn, ne 0 (by unfold Preserved; decide), ne 1 (by unfold Preserved; decide),
      ne 6 (by unfold Preserved; decide), ne 7 (by unfold Preserved; decide)]
  · simp (config := {decide := true}) [setup, Code.block, Code.fixedEval, Code.evalNat]
  · simpa (config := {decide := true}) [setup, Code.block, Code.fixedEval, Code.evalNat, NatState.ofWords,
      readings] using dest
  · rfl

/-- The native writer emits the reverse-chronological external records and restores all
caller registers outside the six documented scratch registers. -/
theorem writer_runs (s : Bank w) (m : Memory w) (xs : List Bool) {src dst : ℕ}
    (hw : 0 < w) (base : (s 3).val = src) (count : (s 4).val = xs.length)
    (dest : (s 5).val = dst) (source : CompactWrite.Source m src xs)
    (separate : CompactWrite.Disjoint src xs.length dst (12*xs.length))
    (srcFit : src+xs.length ≤ 2^w) (dstFit : dst+12*xs.length < 2^w) :
    ∃ es t, Runs pub macros writer s m es t
      (putWords m dst ((externalRecords xs).map (fun b => word w b.toNat))) ∧
      traceCost es ≤ setup.slots + (step.slots+1)*xs.length + 2 ∧
      ∀ r, Preserved r → t r = s r := by
  obtain ⟨es,u,mu,r,ct,h⟩ := setup_run (pub := pub) (macros := macros) s m xs hw base count dest
  let I := At s m xs src dst
  have loop := run_counted_loop pub macros 6 4 step xs.length step.slots I
    (fun _ _ f => ⟨f.index, f.length⟩)
    (fun i hi _ _ f => step_run f hi separate srcFit dstFit (source _ (by omega)))
    0 (Nat.zero_le _) u mu h
  obtain ⟨fs,t,mt,loop,cost,final⟩ := loop
  let result := Function.update t 20 (t 7)
  have last : Runs pub macros (.copy 20 7) t mt [tick w] result mt := Runs.localStep _ rfl rfl
  have image : mt = putWords m dst ((externalRecords xs).map (fun b => word w b.toNat)) := by
    have all : recordPrefix w xs xs.length = (externalRecords xs).map (fun b => word w b.toNat) := by
      simp [recordPrefix, externalRecords, List.take_of_length_le (show xs.reverse.length ≤ xs.length by simp)]
    apply funext; intro j; apply Fin.ext
    change (NatState.ofWords t mt).mem j = readings (putWords m dst _) j
    rw [← all]
    exact congrFun final.memory j
  rw [← image]
  refine ⟨_,result,r.seq (loop.seq last),?_,?_⟩
  · simp only [VPVNP.RAMBuckets.cost_append]
    change traceCost es + (traceCost fs + 1) ≤ _
    rw [Nat.sub_zero, Nat.mul_comm xs.length] at cost
    omega
  · intro j hj
    by_cases he : j = 20
    · subst j
      exact (Function.update_self ..).trans (Fin.ext final.saved)
    · exact (Function.update_of_ne he ..).trans (Fin.ext (final.keep j hj he))

end RoutingISA.ExternalSeed

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACompactBatchRow
section
/-! # Reading and executing one packed cell-preparation task -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactBatch

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM Packing.Directory.ISA

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Actual seed writes establish all payload bits in scratch memory and retain the suffix. -/
theorem Task.source_after_seed (t : Task) (m : Memory w) (hw : 0 < w) (input : t.Input m) :
    CompactWrite.Source (t.seed m) t.scratch t.payload := by
  intro j hj
  let bs := CompactMachine.externalRecords t.external
  let digits := bs.map (fun b => DiagonalResidueRAM.word w b.toNat)
  have len : digits.length = bs.length := List.length_map ..
  change j < (bs ++ t.suffix).length at hj
  change (putWords m t.scratch digits (t.scratch+j)).val = (bs++t.suffix)[j].toNat
  by_cases left : j < bs.length
  · let p : Fin digits.length := ⟨j,len ▸ left⟩
    have h := putWords_read m t.scratch digits p
    change putWords m t.scratch digits (t.scratch+j) = digits[j] at h
    rw [h, List.getElem_append_left left]
    simp only [digits, List.getElem_map]
    apply DiagonalResidueRAM.word_val
    have hh := Nat.one_lt_two_pow hw.ne'
    have hbit := (bs[j]).toNat_le
    omega
  · have le : bs.length ≤ j := by omega
    have pos : j-bs.length < t.suffix.length := by simp only [List.length_append] at hj; omega
    rw [putWords_outside m t.scratch (t.scratch+j) digits (Or.inr (by omega)), List.getElem_append_right le]
    have h := input.2 _ pos
    have hlen : bs.length = 12*t.external.length := CompactMachine.length_externalRecords _
    rwa [show t.scratch+12*t.external.length+(j-bs.length) = t.scratch+j by omega] at h

private theorem kept {table count i : ℕ} {s m es t mt} {c : Code} (r : Runs pub macros c s m es t mt)
    (h : Ready table count i s)
    (h39 : c.keeps 39 = true) (h2 : c.keeps 2 = true) (h32 : c.keeps 32 = true)
    (h33 : c.keeps 33 = true) (h34 : c.keeps 34 = true) (h35 : c.keeps 35 = true) :
    Ready table count i t := by
  simpa only [Ready,r.keepsReg h39,r.keepsReg h2,r.keepsReg h32,r.keepsReg h33,
    r.keepsReg h34,r.keepsReg h35] using h

private theorem fetch_run {table count i : ℕ} (a : Task) (s : Bank w) (m : Memory w)
    (ready : Ready table count i s) (row : a.Stored m table i)
    (fits : table+5*count ≤ 2^w) (hi : i < count) :
    ∃ es t, Runs pub macros fetch s m es t m ∧ traceCost es ≤ fetch.slots ∧ Ready table count i t ∧
      (t 3).val = a.extBase ∧ (t 4).val = a.external.length ∧ (t 5).val = a.scratch ∧
      (t 37).val = a.payload.length ∧ (t 38).val = a.dest := by
  have control := ready
  obtain ⟨one,_,base,_,ix,stride⟩ := control
  change readings s 39 = 1 at one
  change readings s 32 = table at base
  change readings s 34 = i at ix
  change readings s 35 = 5 at stride
  have safe : fetch.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [fetch, Code.block, Code.safeReadOnly, Code.evalNat,
      addressOpFits,addressOp,base,ix,stride,one]
    omega
  obtain ⟨es,t,r,c,eq⟩ := fetch.runReadOnly pub macros m s safe
  obtain ⟨h0,h1,h2,h3,h4⟩ := row
  refine ⟨es,t,r,c,kept r ready (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),?_⟩
  change readings t 3 = _ ∧ readings t 4 = _ ∧ readings t 5 = _ ∧ readings t 37 = _ ∧ readings t 38 = _
  rw [eq]
  simp (config := {decide := true}) [fetch, Code.block, Code.evalNat, addressOp,base,ix,stride,one]
  exact ⟨h0,h1,h2,h3,h4⟩

private theorem move_run (s : Bank w) (m : Memory w) :
    ∃ t, Runs pub macros move s m [tick w,tick w,tick w] t m ∧ t 3=s 5 ∧ t 4=s 37 ∧ t 5=s 38 := by
  let a := Function.update s 3 (s 5)
  let b := Function.update a 4 (a 37)
  let c := Function.update b 5 (b 38)
  have h : Runs pub macros (.copy 3 5) s m [tick w] a m := .localStep m rfl rfl
  have j : Runs pub macros (.copy 4 37) a m [tick w] b m := .localStep m rfl rfl
  have k : Runs pub macros (.copy 5 38) b m [tick w] c m := .localStep m rfl rfl
  exact ⟨_,h.seq (j.seq k),by simp (config := {decide := true}) [c,b,a]⟩

/-- The actual table read and two writers complete one task, preserve the high control
registers, and advance the loop cursor. The bound charges the seed and payload lengths separately. -/
theorem body_run {table count i : ℕ} (a : Task) (s : Bank w) (m : Memory w) (hw : 0 < w)
    (ready : Ready table count i s) (hi : i < count) (room : table+5*count ≤ 2^w)
    (row : a.Stored m table i) (input : a.Input m) (fit : a.Fits w) :
    ∃ es u, Runs pub macros body s m es u (a.write m) ∧ traceCost es ≤ a.cost ∧ Ready table count (i+1) u := by
  obtain ⟨xs,x,fr,fc,hx,x3,x4,x5,x37,x38⟩ := fetch_run (pub := pub) (macros := macros) a s m ready row room hi
  obtain ⟨ys,y,seed,sc,_⟩ := ExternalSeed.writer_runs (pub := pub) (macros := macros)
    x m a.external hw x3 x4 x5 input.1 fit.extSeparate fit.ext fit.prefixFit
  have hy : Ready table count i y :=
    kept seed hx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨z,mv,z3,z4,z5⟩ := move_run (pub := pub) (macros := macros) y (a.seed m)
  have hz := kept mv hy (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have k (j : Reg) (hj : ExternalSeed.writer.keeps j = true) : y j = x j := seed.keepsReg hj
  have bs : (z 3).val = a.scratch := (congrArg Fin.val (z3.trans (k 5 (by decide)))).trans x5
  have bl : (z 4).val = a.payload.length := (congrArg Fin.val (z4.trans (k 37 (by decide)))).trans x37
  have bd : (z 5).val = a.dest := (congrArg Fin.val (z5.trans (k 38 (by decide)))).trans x38
  obtain ⟨zs,v,pack,pc⟩ := CompactWrite.writer_runs (pub := pub) (macros := macros) z (a.seed m)
    a.payload hw hz.2.1 bs bl bd (a.source_after_seed m hw input) fit.packSeparate fit.scratch fit.dest
  have hv := kept pack hz (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let u := Function.update v 34 (BinaryOp.add.eval (v 34) (v 39))
  have inc : Runs pub macros (.binary .add 34 34 39) v (a.write m) [tick w] u (a.write m) := .localStep _ rfl rfl
  refine ⟨_,u,fr.seq (seed.seq (mv.seq (pack.seq inc))),?_,?_⟩
  · simp only [traceCost, VPVNP.RAMBuckets.cost_append] at *
    change _ + (_ + (3+(_+1))) ≤ a.cost
    unfold Task.cost
    change _ ≤ _ + 3 + _ + _ + 2 + 1
    omega
  · obtain ⟨one,width,base,size,index,stride⟩ := hv
    have bound := size.symm.trans_lt (v 33).isLt
    simp (config := {decide := true}) [Ready,u,BinaryOp.eval,Fin.val_add,one,width,base,size,index,
      stride,Nat.mod_eq_of_lt (by omega : i+1 < 2^w)]

end RoutingISA.CompactBatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACompactBatchScan
section
/-! # Native batch scan over all compact cell inputs

The scan executes one physical seed writer and one physical packer per cell. Its tick
allowance sums the actual per-row payload and external lengths, including the loop guard.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactBatch

open VPVNP.BurstRAM Finset

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {table count : ℕ}

private theorem setup_run (s : Bank w) (m : Memory w) (five : 5 < 2^w)
    (width : (s 2).val = w) (base : (s 32).val = table) (len : (s 33).val = count) :
    ∃ es t, Runs pub macros setup s m es t m ∧ traceCost es ≤ setup.slots ∧ Ready table count 0 t := by
  have safe : setup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    change 1 < 2^w ∧ 0 < 2^w ∧ 5 < 2^w
    exact ⟨by omega, Nat.two_pow_pos _, five⟩
  obtain ⟨es,t,r,c,he⟩ := setup.runReadOnly pub macros m s safe
  refine ⟨es,t,r,c,?_⟩
  change readings t 39 = 1 ∧ readings t 2 = w ∧ readings t 32 = table ∧
    readings t 33 = count ∧ readings t 34 = 0 ∧ readings t 35 = 5
  rw [he]
  simp (config := {decide := true}) [setup,Code.block,Code.evalNat,readings,width,base,len]

private theorem loop_run (m : Memory w) (tasks : ℕ → Task) (hw : 0 < w)
    (space : table+5*count ≤ 2^w) (rows : ∀ i < count,
      (tasks i).Stored (written m tasks i) table i ∧ (tasks i).Input (written m tasks i) ∧ (tasks i).Fits w)
    (i : ℕ) (le : i ≤ count) (s : Bank w) (h : Ready table count i s) :
    ∃ es t, Runs pub macros (.whileLt 34 33 body) s (written m tasks i) es t (written m tasks count) ∧
      traceCost es ≤ (∑ j ∈ Ico i count, ((tasks j).cost+1))+1 ∧ Ready table count count t := by
  by_cases last : i = count
  · subst i
    have guard : ¬ s 34 < s 33 := show ¬ (s 34).val < (s 33).val by rw [h.2.2.2.1,h.2.2.2.2.1]; omega
    exact ⟨_,s,Runs.whileDone guard,by change 1 ≤ _; omega,h⟩
  · have lt : i < count := by omega
    have guard : s 34 < s 33 := show (s 34).val < (s 33).val by rw [h.2.2.2.1,h.2.2.2.2.1]; exact lt
    obtain ⟨stored,input,fit⟩ := rows i lt
    obtain ⟨xs,u,first,c₁,ready⟩ := body_run (pub := pub) (macros := macros)
      (tasks i) s (written m tasks i) hw h lt space stored input fit
    obtain ⟨ys,t,rest,c₂,done⟩ := loop_run m tasks hw space rows (i+1) lt u ready
    refine ⟨_,t,Runs.whileStep guard first rest,?_,done⟩
    change 1+traceCost (xs++ys) ≤ _
    rw [show traceCost (xs++ys) = traceCost xs + traceCost ys from VPVNP.RAMBuckets.cost_append ..,
      Finset.sum_eq_sum_Ico_succ_bot lt]
    omega
termination_by count-i

/-- Execute all public descriptor rows, producing the exact accumulated word memory and
paying the sum of the actual task lengths. The team index and public frame are not needed
by this preparation phase. -/
theorem scan_run (s : Bank w) (m : Memory w) (tasks : ℕ → Task) (five : 5 < 2^w)
    (width : (s 2).val = w) (base : (s 32).val = table) (len : (s 33).val = count)
    (space : table+5*count ≤ 2^w)
    (rows : ∀ i < count, (tasks i).Stored (written m tasks i) table i ∧
      (tasks i).Input (written m tasks i) ∧ (tasks i).Fits w) :
    ∃ es t, Runs pub macros scan s m es t (written m tasks count) ∧
      traceCost es ≤ setup.slots+(∑ i ∈ range count, ((tasks i).cost+1))+1 ∧ Ready table count count t := by
  have hw : 0 < w := by
    cases w with
    | zero => contradiction
    | succ w => exact Nat.succ_pos _
  obtain ⟨xs,u,first,c₁,ready⟩ := setup_run (pub := pub) (macros := macros) s m five width base len
  obtain ⟨ys,t,rest,c₂,done⟩ := loop_run m tasks hw space rows 0 (Nat.zero_le _) u ready
  refine ⟨_,t,first.seq rest,?_,done⟩
  rw [show traceCost (xs++ys) = traceCost xs + traceCost ys from VPVNP.RAMBuckets.cost_append ..]
  simp only [Nat.Ico_zero_eq_range] at c₂
  omega

end RoutingISA.CompactBatch

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0295x0
section


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalBranches
section
/-! # The two branches of the finite-field team count

A unit path passes on precisely the all-zero exterior assignment. Every fully
assigned expansion term has its own unique exterior assignment, proved by the
native routing checks. This counts terms independently even if different terms
have the same field weight, and permits rejecting zero-weight assignments.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open TeamContraction Routing
open scoped BigOperators Classical

variable {F ι : Type*} [Field F] {R r t d link inner n w : ℕ} {Edge : Type}
  {G : Wiring R r t d link inner n Edge} {pin : Fin d → Bool}

/-- The branch value of one completely assigned term. The separate unit choice
contributes the multiplicative unit of the actual finite output field. -/
def branchWeight (value : ι → F) : Option ι → F := Option.elim' 1 value

/-- All physical guards for one branch. The finite obstruction fixes its pin
throughout, so the unit path only checks the zero exterior words. -/
def branchPasses (layout : ι → WireLayout (R+1) r link)
    (S : ∀ i ext, WireSnapshots G pin ext (layout i) w)
    (b : ι → Block (R+1)) (header : ∀ i, Fin (layout i).header → Bool)
    (high payload : ι → Fin (R+1) → Fin (R+1) → ℕ → Bool) (ext : Exterior R r link → Bool) :
    Option ι → Prop :=
  Option.elim' (∀ team, LocalUnit team pin pin ext)
    (fun i => (S i ext).Passes (b i) (header i) (high i) (payload i))

/-- The native routing guards contribute one unit branch and one copy of every
weighted expansion term in the finite field. -/
theorem sum_branches [Fintype ι] (hw : 0 < w) (layout : ι → WireLayout (R+1) r link)
    (S : ∀ i ext, WireSnapshots G pin ext (layout i) w)
    (b : ι → Block (R+1)) (header : ∀ i, Fin (layout i).header → Bool)
    (high payload : ι → Fin (R+1) → Fin (R+1) → ℕ → Bool) (value : ι → F) :
    (∑ ext : Exterior R r link → Bool, ∑ tag : Option ι,
      if branchPasses layout S b header high payload ext tag then branchWeight value tag else 0) = 1 + ∑ i, value i := by
  let zero : Exterior R r link → Bool := fun _ => false
  have unit (ext : Exterior R r link → Bool) :
      (if branchPasses layout S b header high payload ext none then branchWeight value none else 0) =
      if ext = zero then 1 else 0 := by
    have he : branchPasses layout S b header high payload ext none ↔ ext = zero := by
      change (∀ team, LocalUnit team pin pin ext) ↔ _
      rw [forall_localUnit]
      simp [zero]
    by_cases hz : ext = zero
    · rw [ite_eq_left (he.mpr hz),ite_eq_left hz]
      rfl
    · rw [ite_eq_right (fun h => hz (he.mp h)),ite_eq_right hz]
  have term (ext : Exterior R r link → Bool) (i : ι) :
      (if branchPasses layout S b header high payload ext (some i) then branchWeight value (some i) else 0) =
      if (S i ext).Passes (b i) (header i) (high i) (payload i) then value i else 0 := rfl
  simp only [Fintype.sum_option,unit,term,Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (Fintype.sum_ite_eq' zero (fun _ => (1 : F)))
    (sum_expansion_snapshots hw layout S b header high payload value)

/-- A weight-preserving bijection on the nonzero trace and accepted branch tuples
identifies their sums. Arbitrarily many rejecting or zero-weight paths are allowed. -/
theorem sum_of_branch_decode {P T : Type*} [Fintype P] [Fintype T]
    (output : P → F) (pass : T → Prop) (value : T → F)
    (decode : {p : P // output p ≠ 0} ≃ {tag : T // pass tag ∧ value tag ≠ 0})
    (exactValue : ∀ p, output p.val = value (decode p).val) :
    ∑ p, output p = ∑ tag, if pass tag then value tag else 0 := by
  have nonzero : ∑ p, output p = ∑ p : {p : P // output p ≠ 0}, output p.val := by
    have h := Fintype.sum_subtype_add_sum_subtype (fun p => output p ≠ 0) output
    have hz (p : {p : P // ¬ output p ≠ 0}) : output p.val = 0 := not_not.mp p.property
    simpa only [hz, Finset.sum_const_zero, add_zero] using h.symm
  let read (tag : T) := if pass tag then value tag else 0
  have reduce : ∑ tag : T, read tag = ∑ tag : {tag : T // pass tag ∧ value tag ≠ 0}, value tag.val := by
    have h := Fintype.sum_subtype_add_sum_subtype (fun tag => pass tag ∧ value tag ≠ 0) read
    have yes (tag : {t : T // pass t ∧ value t ≠ 0}) : read tag.val = value tag.val :=
      ite_eq_left tag.property.1
    have no (tag : {t : T // ¬ (pass t ∧ value t ≠ 0)}) : read tag.val = 0 := by
      by_cases hpass : pass tag.val
      · exact (ite_eq_left hpass).trans (not_not.mp (fun hn => tag.property ⟨hpass,hn⟩))
      · exact ite_eq_right hpass
    simpa only [yes,no,Finset.sum_const_zero,add_zero] using h.symm
  exact nonzero.trans ((Fintype.sum_equiv decode _ _ exactValue).trans reduce.symm)

end FiniteDiagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalNativeBranches
section
/-! # Counting the complete tuple of native team traces

Each team contributes one accepting RAM trace on its true mutable memory.
The decoder acts on individual tuples of such traces. It preserves the actual
products of field outputs and counts the unit separately from the weighted
expansion terms, without comparing aggregate values as an input hypothesis.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP TeamContraction Routing FieldTeam Diagonal
open scoped BigOperators Classical

variable {F : Type*} [Field F] {R r w : ℕ} {S : Type*}

/-- One accepted chronological native RAM path per physical team. -/
abbrev NativeTuple (M : Fin (R+1) → MachineInput w S) (b : ∀ u, Bounds r (M u).inputSize) :=
  ∀ u, NativePath (M u) (b u).ticks (b u).burst (b u).privateClock

/-- Multiply the field outputs of the actual team traces. A team's output may
depend on its entire chronological run, including the private routine selected at each step. -/
noncomputable def tuplePathWeight {M : Fin (R+1) → MachineInput w S} {b : ∀ u, Bounds r (M u).inputSize}
    (weight : ∀ u, NativePath (M u) (b u).ticks (b u).burst (b u).privateClock → F)
    (p : NativeTuple M b) : F := ∏ u : Fin (R+1), weight u (p u)

/-- Specialization to field outputs obtained by multiplying weights attached to
individual events. -/
noncomputable def tupleWeight {M : Fin (R+1) → MachineInput w S} {b : ∀ u, Bounds r (M u).inputSize}
    (weight : Fin (R+1) → TeamRAM.Event w → F) (p : NativeTuple M b) : F :=
  tuplePathWeight (M := M) (b := b) (fun u trace => (trace.val.map (weight u)).prod) p

/-- The finite native trace enumeration used in the individual team sum. -/
noncomputable scoped instance nativeTraceFintype (M : MachineInput w S) (ticks burst privateClock : ℕ) :
    Fintype (NativePath M ticks burst privateClock) := Fintype.ofFinite _

/-- The independently summed native teams enumerate one tuple of accepting runs. -/
theorem prod_nativeValue (M : Fin (R+1) → MachineInput w S) (b : ∀ u, Bounds r (M u).inputSize)
    (weight : Fin (R+1) → TeamRAM.Event w → F) :
    (∏ u, FieldTeam.nativeValue (M u) (b u) (weight u)) = ∑ p, tupleWeight (M := M) (b := b) weight p := by
  exact Fintype.prod_sum (fun u (p : NativePath (M u) (b u).ticks (b u).burst (b u).privateClock) =>
    (p.val.map (weight u)).prod)

variable [Fintype F] {t d link inner n : ℕ} {Edge : Type} [Fintype Edge]
  (G : Wiring R r t d link inner n Edge) (pin : Fin d → Bool)

/-- Weight-preserving decoding of individual accepted native tuples evaluates the
whole live contraction. The decoder ignores zero-output runs, can depend on the
exterior assignment, and must distinguish all contributing expansion terms. -/
theorem field_contraction_eq_one_add_paths {ι : Type*} [Fintype ι]
    (M : (Exterior R r link → Bool) → Fin (R+1) → MachineInput w S)
    (bnd : ∀ ext u, Bounds r (M ext u).inputSize)
    (weight : ∀ ext u, NativePath (M ext u) (bnd ext u).ticks (bnd ext u).burst (bnd ext u).privateClock → F)
    (localNative : ∀ ext u, fieldValue G F pin ext u = ∑ trace, weight ext u trace)
    (hw : 0 < w) (layout : ι → WireLayout (R+1) r link)
    (banks : ∀ i ext, WireSnapshots G pin ext (layout i) w)
    (fixed : ι → Block (R+1)) (header : ∀ i, Fin (layout i).header → Bool)
    (high payload : ι → Fin (R+1) → Fin (R+1) → ℕ → Bool) (value : ι → F)
    (decode : ∀ ext, {p : NativeTuple (M ext) (bnd ext) // tuplePathWeight (M := M ext) (b := bnd ext) (weight ext) p ≠ 0} ≃
      {tag : Option ι // branchPasses layout banks fixed header high payload ext tag ∧ branchWeight value tag ≠ 0})
    (output : ∀ ext p, tuplePathWeight (M := M ext) (b := bnd ext) (weight ext) p.val =
      branchWeight value (decode ext p).val) :
    fieldContraction G F pin = 1 + ∑ i, value i := by
  rw [fieldContraction_eq]
  refine (Finset.sum_congr rfl ?_).trans (sum_branches hw layout banks fixed header high payload value)
  intro ext _
  have expanded : (∏ u, fieldValue G F pin ext u) = ∑ p, tuplePathWeight (M := M ext) (b := bnd ext) (weight ext) p :=
    (Finset.prod_congr rfl fun u _ => localNative ext u).trans (Fintype.prod_sum (weight ext))
  exact expanded.trans (sum_of_branch_decode _ _ _ (decode ext) (output ext))

/-- The event-product and checked-history version of the native branch count. -/
theorem field_contraction_eq_one_add {ι : Type*} [Fintype ι]
    (M : (Exterior R r link → Bool) → Fin (R+1) → MachineInput w S)
    (bnd : ∀ ext u, Bounds r (M ext u).inputSize) (place : ∀ ext u, Placement (bnd ext u) w)
    (weight : (Exterior R r link → Bool) → Fin (R+1) → TeamRAM.Event w → F)
    (localHistories : ∀ ext u, fieldValue G F pin ext u =
      FieldTeam.historyValue (M ext u) (bnd ext u) (place ext u) (weight ext u))
    (hw : 0 < w) (layout : ι → WireLayout (R+1) r link)
    (banks : ∀ i ext, WireSnapshots G pin ext (layout i) w)
    (fixed : ι → Block (R+1)) (header : ∀ i, Fin (layout i).header → Bool)
    (high payload : ι → Fin (R+1) → Fin (R+1) → ℕ → Bool) (value : ι → F)
    (decode : ∀ ext, {p : NativeTuple (M ext) (bnd ext) // tupleWeight (M := M ext) (b := bnd ext) (weight ext) p ≠ 0} ≃
      {tag : Option ι // branchPasses layout banks fixed header high payload ext tag ∧ branchWeight value tag ≠ 0})
    (output : ∀ ext p, tupleWeight (M := M ext) (b := bnd ext) (weight ext) p.val =
      branchWeight value (decode ext p).val) :
    fieldContraction G F pin = 1 + ∑ i, value i := by
  apply field_contraction_eq_one_add_paths G pin M bnd
    (fun ext u p => (p.val.map (weight ext u)).prod) _ hw layout banks fixed header high payload value decode output
  intro ext u
  exact (localHistories ext u).trans (FieldTeam.historyValue_eq_native ..)

end FiniteDiagonal

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0293x1
section


-- SOURCE OAI.Computability.BorderVNP.RoutingISACellControlSetup
section
/-! # Load the length-only cell control allocation header -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellControlRows

open VPVNP.BurstRAM


private theorem indirectEval (d : Reg) (f : Word 8) (pub : Arg → ℕ) (z : NatState) :
    (indirect d f).fixedEval pub z = ⟨Function.update
      (Function.update (Function.update z.reg 63 f.val) 62 (z.reg 61+f.val)) d
      (z.mem (z.reg 61+f.val)),z.mem⟩ := by
  simp (config := {decide:=true}) [indirect,Code.block,Code.fixedEval,Code.evalNat,addressOp]

set_option maxHeartbeats 2200000 in
/-- The fixed setup recovers all registers directly from the extended shared frame. -/
theorem setup_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (hp : (pub 0).val=l.frame) (f : l.Fields (readings m)) (fit : l.Room w) :
    BoundedRun pub mac setup s m setup.slots (fun z => l.Ready 0 0 z ∧ z.mem=readings m) := by
  have hf : readings pub 0=l.frame := hp
  obtain ⟨⟨t,c,b,o,eb,lp,mul,ctl⟩,⟨o4,ss,sd,cnt,mg,rp,o6,rg⟩⟩ := f
  have fs (d : Reg) (a : Word 8) (z : NatState) (ha : a.val ≤ 92) :
      (readFrame d 62 63 a).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe _ _ _ _ _ (by rw [hf]; have := fit.frame.1; omega)
  have safe : setup.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide:=true}) [setup,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,
      readFrame_fixedEval,indirect,addressOpFits,addressOp,NatState.ofWords,hf,o,eb,lp,mul,ctl,
      fs _ _ _ (by decide : (0 : Word 8).val ≤ 92),fs _ _ _ (by decide : (15 : Word 8).val ≤ 92),
      fs _ _ _ (by decide : (72 : Word 8).val ≤ 92),fs _ _ _ (by decide : (87 : Word 8).val ≤ 92),
      fs _ _ _ (by decide : (7 : Word 8).val ≤ 92),fs _ _ _ (by decide : (65 : Word 8).val ≤ 92),
      fs _ _ _ (by decide : (1 : Word 8).val ≤ 92),fs _ _ _ (by decide : (67 : Word 8).val ≤ 92),
      fs _ _ _ (by decide : (92 : Word 8).val ≤ 92)]
    have := fit.frame; have := fit.input
    have hw : 0 < w := by by_contra! h; have := Nat.eq_zero_of_le_zero h; subst w; norm_num at *
    have := Nat.one_lt_pow (by omega : w ≠ 0) (by decide : 1 < 2)
    omega
  apply (setup.runFixed pub mac s m safe).mono le_rfl
  rintro z rfl
  constructor
  · intro r h
    rcases r with ⟨r,hr⟩; change r < 20 at h
    interval_cases r <;> simp (config := {decide:=true}) [setup,Code.block,Code.fixedEval,Code.evalNat,
      readFrame_fixedEval,indirectEval,NatState.ofWords,addressOp,Layout.regValue,hf,t,c,b,o,eb,lp,mul,ctl,o4,ss,sd,cnt,mg,rp,o6,rg]
  · simp [setup,Code.block,Code.fixedEval,readFrame_fixedEval,indirectEval,NatState.ofWords]

end RoutingISA.CellControlRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACellControlEmit
section
/-! # Emitting both sparse control tables in one ownership branch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellControlRows

open VPVNP.BurstRAM Packing.Directory.ISA TypedTaskBuilder


private def written (z : NatState) (a : ℕ) (rs : List Reg) : NatState :=
  ⟨Function.update z.reg 20 (a+rs.length),putNat z.mem a (rs.map z.reg)⟩

private theorem pushAt_run (pub : Arg → ℕ) (z : NatState) (w : ℕ) (stride base : Reg) (rs : List Reg)
    (one : z.reg 1=1) (hb : base ≠ 20) (hr : ∀ r ∈ rs, r ≠ 20)
    (fit : z.reg base+z.reg stride*z.reg 19+rs.length < 2^w) :
    let a := z.reg base+z.reg stride*z.reg 19
    (pushAt stride base rs).fixedSafe w pub z ∧ (pushAt stride base rs).fixedEval pub z=written z a rs := by
  intro a
  let g : Code := .block [.binary .mul 20 stride 19,.binary .add 20 base 20]
  let u : NatState := ⟨Function.update z.reg 20 a,z.mem⟩
  have first : g.fixedEval pub z=u := by
    simp (config := {decide:=true}) [g,Code.block,Code.fixedEval,Code.evalNat,addressOp,hb,u,a]
  have safe : g.fixedSafe w pub z := by
    simp (config := {decide:=true}) [g,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,hb]
    omega
  change (g.fixedSafe w pub z ∧ (pushWords rs).fixedSafe w pub (g.fixedEval pub z)) ∧
    (pushWords rs).fixedEval pub (g.fixedEval pub z)=_
  rw [first]
  have h1 : u.reg 1=1 := by simp [u,one]
  have ptr : u.reg 20=a := by simp [u]
  have map : rs.map u.reg=rs.map z.reg := by apply List.map_congr_left; intro r h; exact Function.update_of_ne (hr r h) ..
  refine ⟨⟨safe,pushSafe rs pub u w h1 (by rwa [ptr])⟩,?_⟩
  rw [pushEval rs pub u a h1 ptr hr,map]
  simp only [written,u,Function.update_idem]

private abbrev rs6 : List Reg := [22,23,24,25,26,27]
private abbrev rs4 : List Reg := [28,29,30,31]

def both (l : Layout) (mem : ℕ → ℕ) (i j : ℕ) (z : NatState) : NatState :=
  let a := l.six+6*j
  let b := l.four+4*j
  ⟨Function.update (Function.update z.reg 20 (b+4)) 19 (j+1),
    putNat (putNat z.mem a (l.rowSix mem i)) b (l.rowFour i)⟩

/-- The native branch writes exactly the six and four public fields in their designated spans. -/
theorem emit_exact (l : Layout) (mem : ℕ → ℕ) (pub : Arg → ℕ) (w i j : ℕ)
    (z : NatState) (h : l.Gathered mem i j z) (hj : j < l.cells) (fit : l.Room w) :
    emit.fixedSafe w pub z ∧ emit.fixedEval pub z=both l mem i j z := by
  let u := written z (l.six+6*j) rs6
  have one : z.reg 1=1 := h.ready 1 (by decide)
  have jj : z.reg 19=j := h.ready 19 (by decide)
  have six : z.reg 17=l.six := h.ready 17 (by decide)
  have k6 : z.reg 4=6 := h.ready 4 (by decide)
  have x := pushAt_run pub z w 4 17 rs6 one (by decide) (by decide) (by
    rw [six,k6,jj]; change l.six+6*j+6 < 2^w; have := fit.result.2; omega)
  rw [six,k6,jj] at x
  have y4 : u.reg 3=4 := by simpa (config := {decide:=true}) [u,written,Layout.regValue] using h.ready 3 (by decide)
  have yb : u.reg 11=l.four := by simpa (config := {decide:=true}) [u,written,Layout.regValue] using h.ready 11 (by decide)
  have yj : u.reg 19=j := by simpa [u,written] using jj
  have y1 : u.reg 1=1 := by simpa [u,written] using one
  have y := pushAt_run pub u w 3 11 rs4 y1 (by decide) (by decide) (by
    rw [yb,y4,yj]; change l.four+4*j+4 < 2^w; have := fit.result.1; omega)
  rw [yb,y4,yj] at y
  let v := written u (l.four+4*j) rs4
  have finalJ : v.reg 19=j := by simpa [v,written] using yj
  have final1 : v.reg 1=1 := by simpa [v,written] using y1
  have map4 : rs4.map u.reg=l.rowFour i := by simpa (config := {decide:=true}) [rs4,u,written] using h.four
  let a := pushAt 4 17 rs6
  let b := pushAt 3 11 rs4
  change (a.fixedSafe w pub z ∧ b.fixedSafe w pub (a.fixedEval pub z) ∧
    (Code.binary .add 19 19 1).fixedSafe w pub (b.fixedEval pub (a.fixedEval pub z))) ∧
    (Code.binary .add 19 19 1).fixedEval pub (b.fixedEval pub (a.fixedEval pub z))=_
  have ax : a.fixedEval pub z=u := x.2
  have by' : b.fixedEval pub u=v := y.2
  rw [ax,by']
  refine ⟨⟨x.1,y.1,?_⟩,?_⟩
  · change v.reg 19+v.reg 1 < 2^w
    rw [finalJ,final1]; have := fit.result.1; omega
  · simp only [Code.fixedEval,Code.evalNat,addressOp,finalJ,final1]
    change NatState.mk (Function.update (Function.update u.reg 20 (l.four+4*j+rs4.length)) 19 (j+1))
      (putNat u.mem (l.four+4*j) (rs4.map u.reg)) = _
    rw [map4]
    simp only [both,u,written,h.six,Function.update_idem,rs4,List.length_cons,List.length_nil]

end RoutingISA.CellControlRows

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0293x2
section


-- SOURCE OAI.Computability.BorderVNP.RoutingISACellControlProgram
section
/-! # Verified native pre-sidecar owned-cell header production -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellControlRows

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM TypedTaskBuilder


private theorem updated (l : Layout) (i j k : ℕ) (z t : NatState) (old : l.Ready i j z)
    (keep : ∀ r : Reg, r.val < 20 → r ≠ 18 → r ≠ 19 → t.reg r=z.reg r)
    (ci : t.reg 18=i+1) (cj : t.reg 19=k) : l.Ready (i+1) k t := by
  intro r hr
  by_cases h : r=18
  · subst r; exact ci
  by_cases h' : r=19
  · subst r; exact cj
  rw [keep _ hr h h',old r hr]
  rcases r with ⟨r,rr⟩; change r < 20 at hr
  interval_cases r <;> first | rfl | contradiction

private theorem commit_effect (l : Layout) (mem : ℕ → ℕ) (pub : Arg → ℕ) (i w : ℕ)
    (z : NatState) (fit : l.Room w) (hi : i < l.cells) (h : l.Gathered mem i (l.before mem i) z)
    (hm : z.mem=l.image mem i) :
    commit.fixedSafe w pub z ∧ l.Ready (i+1) (l.before mem (i+1)) (commit.fixedEval pub z) ∧
      (commit.fixedEval pub z).mem=l.image mem (i+1) := by
  let j := l.before mem i
  have ji : j < l.cells := (l.before_le mem i).trans_lt hi
  have he := emit_exact l mem pub w i j z h ji fit
  let b : Code := .ifEq 21 5 emit .nop
  let v := b.fixedEval pub z
  have team : z.reg 5=l.team := h.ready 5 (by decide)
  have one : z.reg 1=1 := h.ready 1 (by decide)
  have idx : z.reg 18=i := h.ready 18 (by decide)
  have cur : z.reg 19=j := h.ready 19 (by decide)
  have ev : v=if l.owner mem i=l.team then both l mem i j z else z := by
    change (if z.reg 21=z.reg 5 then emit.fixedEval pub z else Code.nop.fixedEval pub z) = _
    rw [h.owner,team,he.2]
    rfl
  have sb : b.fixedSafe w pub z := by
    change (if z.reg 21=z.reg 5 then emit.fixedSafe w pub z else Code.nop.fixedSafe w pub z)
    split
    · exact he.1
    · trivial
  have same (r : Reg) (h19 : r ≠ 19) (h20 : r ≠ 20) : v.reg r=z.reg r := by
    rw [ev]; split <;> simp [both,h19,h20]
  have vx := (same 18 (by decide) (by decide)).trans idx
  have v1 := (same 1 (by decide) (by decide)).trans one
  have vj : v.reg 19=l.before mem (i+1) := by rw [ev,TypedTaskBuilder.Layout.before]; split <;> simp [both,cur,j]
  have vm : v.mem=l.image mem (i+1) := by rw [ev,Layout.image]; split <;> simp [both,hm,j]
  have s : commit.fixedSafe w pub z := by
    change b.fixedSafe w pub z ∧ v.reg 18 + v.reg 1 < 2^w
    refine ⟨sb,?_⟩; rw [vx,v1]; have := fit.result.1; omega
  have end' : commit.fixedEval pub z = ⟨Function.update v.reg 18 (i+1),v.mem⟩ := by
    change (Code.binary .add 18 18 1).fixedEval pub v=_
    simp only [Code.fixedEval,Code.evalNat,addressOp,vx,v1]
  rw [end']
  refine ⟨s,updated l i j _ z _ h.ready ?_ ?_ ?_,vm⟩
  · intro r hr h18 h19
    have h20 : r ≠ 20 := fun eq => by subst r; exact (by decide : ¬(20 : Reg).val < 20) hr
    exact (Function.update_of_ne h18 ..).trans (same r h19 h20)
  · change Function.update v.reg (18 : Reg) (i+1) 18=i+1
    simp
  · change Function.update v.reg (18 : Reg) (i+1) 19=l.before mem (i+1)
    rw [Function.update_of_ne (by decide : (19 : Reg) ≠ 18)]
    exact vj

private theorem body_run {w : ℕ} (l : Layout) (orig : ℕ → ℕ) (fit : l.Room w)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (i : ℕ) (hi : i < l.cells) (s : Bank w) (m : Memory w)
    (hr : l.Ready i (l.before orig i) (.ofWords s m)) (hm : readings m=l.image orig i) :
    BoundedRun pub mac body s m body.slots (fun z => l.Ready (i+1) (l.before orig (i+1)) z ∧ z.mem=l.image orig (i+1)) := by
  have read (a : ℕ) (ha : l.inputs i a) : readings m a=orig a := by
    rw [hm]
    exact image_outside l orig hi.le (fit.inputApart i hi a ha)
  apply (gather_run pub mac s m l orig fit i _ hi hr read).seq
  rintro u mu ⟨h,memory⟩
  have hh := commit_effect l orig (readings pub) i w (.ofWords u mu) fit hi h (memory.trans hm)
  exact (commit.runFixed pub mac u mu hh.1).mono le_rfl (fun out eq => eq ▸ hh.2)

private theorem finish_run {w : ℕ} (l : Layout) (orig : ℕ → ℕ) (fit : l.Room w)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (hp : (pub 0).val=l.frame) (s : Bank w) (m : Memory w)
    (r : l.Ready l.cells (l.before orig l.cells) (.ofWords s m)) (mem : readings m=l.image orig l.cells) :
    BoundedRun pub mac finish s m finish.slots (fun z => z.mem=l.published orig) := by
  have f : readings pub 0=l.frame := hp
  have n : readings s 19=l.before orig l.cells := r 19 (by decide)
  have hs : finish.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide:=true}) [finish,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOpFits,f]
    have := fit.frame.1; omega
  apply (finish.runFixed pub mac s m hs).mono le_rfl
  rintro z rfl
  simp (config := {decide:=true}) [finish,Code.block,Code.fixedEval,Code.evalNat,addressOp,NatState.ofWords,f,n,mem,Layout.published]

/-- Real unsigned word-RAM execution producing both compact owned-cell tables and
their shared true count, before any private sidecar is parsed. -/
theorem program_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (hp : (pub 0).val=l.frame) (fields : l.Fields (readings m)) (fit : l.Room w) :
    BoundedRun pub mac program s m (setup.slots+l.cells*(body.slots+1)+1+finish.slots)
      (fun z => z.mem=l.published (readings m)) := by
  let orig := readings m
  let P := fun i (z : NatState) => l.Ready i (l.before orig i) z ∧ z.mem=l.image orig i
  have first := (setup_run pub mac s m l hp fields fit).mono le_rfl (Q := P 0) (fun _ h => h)
  have loop (u : Bank w) (mu : Memory w) (start : P 0 (.ofWords u mu)) :
      BoundedRun pub mac (.whileLt 18 6 body) u mu (l.cells*(body.slots+1)+1) (P l.cells) := by
    apply run_counted_loop pub mac 18 6 body l.cells body.slots P _ _ 0 (Nat.zero_le _) u mu start
    · intro i z h; exact ⟨h.1 18 (by decide),h.1 6 (by decide)⟩
    · intro i hi z mz h; exact body_run l orig fit pub mac i hi z mz h.1 h.2
  have tail (u : Bank w) (mu : Memory w) (start : P 0 (.ofWords u mu)) :
      BoundedRun pub mac (.seq (.whileLt 18 6 body) finish) u mu (l.cells*(body.slots+1)+1+finish.slots)
        (fun z => z.mem=l.published orig) :=
    (loop u mu start).seq (fun v mv h => finish_run l orig fit pub mac hp v mv h.1 h.2)
  exact (first.seq tail).mono (by omega) (fun _ h => h)

/-- The native pre-sidecar producer has one positive execution and consumes no private
choice bits. Both compact output tables are determined by the live shared memory. -/
theorem native_program {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (hp : (pub 0).val=l.frame) (fields : l.Fields (readings m)) (fit : l.Room w) :
    ∃ es t mt, Runs pub mac program s m es t mt ∧ readings mt=l.published (readings m) ∧
      traceCost es ≤ setup.slots+l.cells*(body.slots+1)+1+finish.slots ∧
      (∀ e ∈ es, e.choices=[] ∧ e.sign=.plus) ∧
      (∀ bits fs, TeamRAM.execute (program.program.fetch pub mac) ⟨0,s⟩ m bits = some fs ↔
        fs=es ∧ bits=es.map TeamRAM.Event.choices) := by
  obtain ⟨es,t,mt,run,cost,output⟩ := program_run pub mac s m l hp fields fit
  refine ⟨es,t,mt,run,output,cost,run.unsigned_events (by decide),?_⟩
  intro bits fs
  rw [Code.execute_iff_runs (by decide : program.withoutAccept=true)]
  constructor
  · rintro ⟨⟨u,mu,r⟩,hbits⟩
    obtain ⟨rfl,_,_⟩ := r.unique_of_deterministic (by decide) run
    exact ⟨rfl,hbits.symm⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨t,mt,run⟩,rfl⟩

end RoutingISA.CellControlRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATypedTaskProgram
section
/-! # End-to-end native execution of the typed cell-task producer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The fixed word-RAM table publishes the true compact local task count and every
global owner. Its work is bounded by a fixed number of ordinary ticks per public cell. -/
theorem program_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (hp : (pub 0).val=l.frame)
    (fields : l.Fields (readings m)) (room : l.Room (readings m) w) :
    BoundedRun pub mac program s m (setup.slots+l.cells*(body.slots+1)+2)
      (fun z => z.mem=l.published (readings m)) := by
  let original := readings m
  let P := fun i (z : NatState) => l.Ready i (l.before original i) z ∧ z.mem=l.image original i
  have runSetup := (setup_run pub mac s m l hp fields room).mono le_rfl (Q := P 0) (fun _ h => h)
  have loop (u : Bank w) (mu : Memory w) (start : P 0 (.ofWords u mu)) :
      BoundedRun pub mac (.whileLt 18 5 body) u mu (l.cells*(body.slots+1)+1) (P l.cells) := by
    apply run_counted_loop pub mac 18 5 body l.cells body.slots P _ _ 0 (Nat.zero_le _) u mu start
    · intro i z h
      exact ⟨h.1 18 (by decide),h.1 5 (by decide)⟩
    · intro i hi z mz h
      exact body_step l original room pub mac i hi z mz h.1 h.2
  have tail (u : Bank w) (mu : Memory w) (start : P 0 (.ofWords u mu)) :
      BoundedRun pub mac (.seq (.whileLt 18 5 body) (.store 17 19)) u mu (l.cells*(body.slots+1)+1+1)
        (fun z => z.mem=l.published original) := by
    apply (loop u mu start).seq
    rintro v mv ⟨ready,eqmem⟩
    have addr : (.ofWords v mv : NatState).reg 17=l.frame+90 := ready 17 (by decide)
    have len : (.ofWords v mv : NatState).reg 19=l.before original l.cells := ready 19 (by decide)
    apply ((Code.store 17 19).runFixed pub mac v mv trivial).mono le_rfl
    rintro out rfl
    simp only [Code.fixedEval,addr,len,eqmem,Layout.published]
  exact (runSetup.seq tail).mono (by omega) (fun _ h => h)

/-- The machine produces a unique positive, deterministic trace with no private choices
while building the task table. -/
theorem native_program {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (hp : (pub 0).val=l.frame)
    (fields : l.Fields (readings m)) (room : l.Room (readings m) w) :
    ∃ es t mt, Runs pub mac program s m es t mt ∧ readings mt=l.published (readings m) ∧
      traceCost es ≤ setup.slots+l.cells*(body.slots+1)+2 ∧
      (∀ e ∈ es, e.choices=[] ∧ e.sign=.plus) ∧
      (∀ bits fs, TeamRAM.execute (program.program.fetch pub mac) ⟨0,s⟩ m bits = some fs ↔
        fs=es ∧ bits=es.map TeamRAM.Event.choices) := by
  obtain ⟨es,t,mt,run,cost,output⟩ := program_run pub mac s m l hp fields room
  refine ⟨es,t,mt,run,output,cost,run.unsigned_events (by decide),?_⟩
  intro bits fs
  rw [Code.execute_iff_runs (by decide : program.withoutAccept=true)]
  constructor
  · rintro ⟨⟨u,mu,r⟩,hbits⟩
    obtain ⟨rfl,_,_⟩ := r.unique_of_deterministic (by decide) run
    exact ⟨rfl,hbits.symm⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨t,mt,run⟩,rfl⟩

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACompactPrepared
section
/-! # Chronological histories of the combined sparse-command preparation and dispatch

The preparation prefix is a genuine execution of the fixed word-level batch scan. It is
deterministic and has positive sign at every instruction. Each subsequent private call
uses its assigned burst in the memory produced by the scan.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactBatch

open VPVNP.BurstRAM CellDispatch CompactMachine CellMacro.Generator

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Native preparation of the physical bursts followed by signed execution of the cell rows. -/
def prepareDispatch : Code := .seq scan callOwnedCells

def appendPrefix (pre : List (TeamRAM.Event w)) :
    List (TeamRAM.Event w) ↪ List (TeamRAM.Event w) :=
  ⟨(pre ++ ·), fun _ _ h => List.append_cancel_left h⟩

/-- All complete chronological histories, including the actual deterministic preparation. -/
noncomputable def preparedHistories (pre : List (TeamRAM.Event w)) (f : Frame)
    (pub : Arg → Word w) (mt : Memory w) (choices : List (Word w) → Finset Outcome) :
    Finset (List (TeamRAM.Event w)) :=
  (f.histories pub mt choices).map (appendPrefix pre)

/-- Membership in the finite set is exact acceptance by the combined assembled program,
with its full choice tape and the true memory after preparation. -/
theorem mem_prepared_iff_of {c : Code} (det : c.deterministic = true) (normal : c.withoutAccept = true) {s t : Bank w} {m mt : Memory w} {pre : List (TeamRAM.Event w)}
    (prep : Runs pub macros c s m pre t mt)
    {choices : List (Word w) → Finset Outcome} (spec : ∀ v o, o ∈ choices v ↔ macros 0 v o.1 = some o.2)
    (frameFit : (pub 0).val+15 < 2^w)
    (room : (Frame.ofMemory pub mt).base+3*(Frame.ofMemory pub mt).count ≤ 2^w)
    {es : List (TeamRAM.Event w)} {bits : List (List Bool)} :
    TeamRAM.execute ((c.seq callOwnedCells).program.fetch pub macros) ⟨0,s⟩ m bits = some es ↔
      es ∈ preparedHistories pre (Frame.ofMemory pub mt) pub mt choices ∧ es.map TeamRAM.Event.choices = bits := by
  rw [Code.execute_iff_runs (by simp only [Code.withoutAccept,normal,show callOwnedCells.withoutAccept = true by decide,Bool.and_self] : (c.seq callOwnedCells).withoutAccept = true)]
  apply and_congr_left
  intro _
  unfold preparedHistories
  rw [Finset.mem_map]
  constructor
  · rintro ⟨z,mz,r⟩
    obtain ⟨u,mu,xs,ys,rfl,first,rest⟩ := Runs.seq_iff.mp r
    obtain ⟨rfl,rfl,rfl⟩ := prep.unique_of_deterministic det first
    exact ⟨ys,(Frame.mem_histories spec frameFit room ys).2 rest.execute,rfl⟩
  · rintro ⟨ys,mem,rfl⟩
    have e := (Frame.mem_histories (s := t) spec frameFit room ys).1 mem
    obtain ⟨⟨u,mu,rest⟩,_⟩ := (Code.execute_iff_runs (by decide : callOwnedCells.withoutAccept = true)).1 e
    exact ⟨u,mu,prep.seq rest⟩

/-- Membership in the finite set is exact acceptance by the combined assembled program,
with its full choice tape and the true memory after preparation. -/
theorem mem_prepared_iff {s t : Bank w} {m mt : Memory w} {pre : List (TeamRAM.Event w)}
    (prep : Runs pub macros scan s m pre t mt)
    {choices : List (Word w) → Finset Outcome} (spec : ∀ v o, o ∈ choices v ↔ macros 0 v o.1 = some o.2)
    (frameFit : (pub 0).val+15 < 2^w)
    (room : (Frame.ofMemory pub mt).base+3*(Frame.ofMemory pub mt).count ≤ 2^w)
    {es : List (TeamRAM.Event w)} {bits : List (List Bool)} :
    TeamRAM.execute (prepareDispatch.program.fetch pub macros) ⟨0,s⟩ m bits = some es ↔
      es ∈ preparedHistories pre (Frame.ofMemory pub mt) pub mt choices ∧ es.map TeamRAM.Event.choices = bits :=
  mem_prepared_iff_of (by decide) (by decide) prep spec frameFit room

/-- Including the physical preparation in every history preserves the sum of its signed weights. -/
theorem sum_prepared_of {c : Code} (unsigned : c.unsigned = true) {s t : Bank w} {m mt : Memory w} {pre : List (TeamRAM.Event w)}
    (prep : Runs pub macros c s m pre t mt) (f : Frame) (choices : List (Word w) → Finset Outcome) :
    ∑ es ∈ preparedHistories pre f pub mt choices, (es.map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod =
      ∑ es ∈ f.histories pub mt choices, (es.map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod := by
  have pos : (pre.map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod = 1 := by
    apply List.prod_eq_one
    intro n hn
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hn
    simp [(prep.unsigned_events unsigned e he).2, TeamRAM.Sign.value]
  rw [preparedHistories, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro es _
  change ((pre ++ es).map _).prod = _
  rw [List.map_append, List.prod_append, pos, one_mul]

/-- Including the physical preparation in every history preserves the sum of its signed weights. -/
theorem sum_prepared {s t : Bank w} {m mt : Memory w} {pre : List (TeamRAM.Event w)}
    (prep : Runs pub macros scan s m pre t mt) (f : Frame) (choices : List (Word w) → Finset Outcome) :
    ∑ es ∈ preparedHistories pre f pub mt choices, (es.map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod =
      ∑ es ∈ f.histories pub mt choices, (es.map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod :=
  sum_prepared_of (by decide) prep f choices

/-- Per-owned-row relation between the physical batch task and the sparse-command generator
input. The suffix carries the serialized sparse statement, whose body is already placed. -/
structure SparseRows (f : Frame) (m : Memory w) (tasks : ℕ → Task) (count d h n : ℕ)
    (cells : ℕ → CellInput) : Prop where
  /-- A live row points to the output of a task that contains its true boundary bits and
  its serialized sparse-command suffix. -/
  task : ∀ i < f.count, (m (f.address i)).val = f.team → ∃ j < count,
    (m (f.address i+1)).val = (tasks j).dest ∧
    (m (f.address i+2)).val = (CompactFrame.pack w (tasks j).payload).length ∧
    (tasks j).external = (cells i).external ∧
    (tasks j).suffix = serialized d ((cells i).directory.program (cells i).privateWires)
  /-- Every owned row fits the native square-root burst allowance. -/
  cap : ∀ i < f.count, (m (f.address i)).val = f.team → (m (f.address i+2)).val ≤ TeamScales.width n (1/2)
  /-- Every serialized body fits the fixed finite generator. -/
  depth : ∀ i < f.count, (m (f.address i)).val = f.team →
    ((cells i).directory.program (cells i).privateWires).FitsDepth d h
  /-- All native private executions fit the paper's clock. -/
  clock : ∀ i < f.count, (m (f.address i)).val = f.team → 2*(cells i).allowance w d ≤ n^25

/-- The combined native program computes the product of the sparse signed cell values.
The word arguments are produced by the real preparation run and remain live at each call. -/
theorem native_sparse_sum {table count d h n : ℕ} (s : Bank w) (m : Memory w) (tasks : ℕ → Task)
    (five : 5 < 2^w) (width : (s 2).val = w) (base : (s 32).val = table) (len : (s 33).val = count)
    (space : table+5*count ≤ 2^w) (alloc : Allocation w table count tasks)
    (init : ∀ j < count, (tasks j).Stored m table j ∧ (tasks j).Input m ∧ (tasks j).Fits w)
    (frame : ∀ j < count, (tasks j).Apart w (pub 0).val 16)
    (rows : ∀ j < count, (tasks j).Apart w (Frame.ofMemory pub m).base (3*(Frame.ofMemory pub m).count))
    (frameFit : (pub 0).val+15 < 2^w) (room : (Frame.ofMemory pub m).base+3*(Frame.ofMemory pub m).count ≤ 2^w)
    (cells : ℕ → CellInput) (layout : SparseRows (Frame.ofMemory pub m) m tasks count d h n cells)
    (routines : TeamOpcode.Macros w 8) :
    let mt := written m tasks count
    let f := Frame.ofMemory pub m
    let mac := install (generate d h) n routines
    let cs := choices (generate d h) n
    ∃ pre t, Runs pub mac scan s m pre t mt ∧
      traceCost pre ≤ setup.slots+(∑ j ∈ Finset.range count, ((tasks j).cost+1))+1 ∧
      (∀ bits es, TeamRAM.execute (prepareDispatch.program.fetch pub mac) ⟨0,s⟩ m bits = some es ↔
        es ∈ preparedHistories pre f pub mt cs ∧ es.map TeamRAM.Event.choices = bits) ∧
      ∑ es ∈ preparedHistories pre f pub mt cs, (es.map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod =
        ((f.ownedRows m 0 f.count).map (fun i => (cells i).weight)).prod := by
  intro mt f mac cs
  obtain ⟨pre,t,prep,cost,_⟩ := scan_run (pub := pub) (macros := mac) s m tasks five width base len space
    (alloc.ready m init)
  obtain ⟨ff,fields⟩ := preserve_directory m pub frame rows
  have owner (i : ℕ) (hi : i < f.count) : mt (f.address i) = m (f.address i) :=
    fields i hi 0 (by decide)
  have hw : 0 < w := by cases w with | zero => contradiction | succ w => exact Nat.succ_pos _
  have words (i : ℕ) (hi : i < f.count) (own : (mt (f.address i)).val = f.team) :
      TeamRAM.previous mt (f.burst mt i) = CompactFrame.pack w (serialized d (cells i).stmt) := by
    obtain ⟨j,hj,ptr,size,ext,suff⟩ := layout.task i hi ((owner i hi) ▸ own)
    have h := alloc.row_result m pub frame rows hi hj ptr size
    rw [ff, Task.payload, ext, suff] at h
    simpa only [CellInput.stmt, serialized_withExternal] using h
  have span (i : ℕ) (hi : i < f.count) (own : (mt (f.address i)).val = f.team) :
      (mt (f.address i+1)).val+(mt (f.address i+2)).val ≤ 2^w := by
    obtain ⟨j,hj,ptr,size,_,_⟩ := layout.task i hi ((owner i hi) ▸ own)
    rw [show mt (f.address i+1) = m (f.address i+1) from fields i hi 1 (by decide),
      show mt (f.address i+2) = m (f.address i+2) from fields i hi 2 (by decide),ptr,size]
    exact (init j hj).2.2.dest
  refine ⟨pre,t,prep,cost,?_,?_⟩
  · intro bits es
    have finalRoom : (Frame.ofMemory pub mt).base+3*(Frame.ofMemory pub mt).count ≤ 2^w := ff ▸ room
    simpa only [ff] using (mem_prepared_iff prep (mem_choices (generate d h) n routines) frameFit finalRoom
      (es := es) (bits := bits))
  · have bound (i : ℕ) (hi : i < f.count) (own : (mt (f.address i)).val = f.team) :
        (mt (f.address i+2)).val ≤ TeamScales.width n (1/2) := by
      rw [show mt (f.address i+2) = m (f.address i+2) from fields i hi 2 (by decide)]
      exact layout.cap i hi ((owner i hi) ▸ own)
    rw [sum_prepared prep, sparse_directory_sum pub cells hw span bound words
      (fun i hi own => layout.depth i hi ((owner i hi) ▸ own))
      (fun i hi own => layout.clock i hi ((owner i hi) ▸ own))]
    have same : f.ownedRows mt 0 f.count = f.ownedRows m 0 f.count := by
      apply List.filter_congr
      intro i hi
      have lt : i < f.count := by simpa using hi
      rw [owner i lt]
    rw [same]

end RoutingISA.CompactBatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellDirectoryObservationLedger
section
/-! # The observation ledger of the merged cell directory

The actual private box sweeps concatenate the ordered observations of every site
in the cell. Relocating a site's box ordinals preserves these observations. Once the
merged checker passes, each externally supplied gadget count is therefore exactly
the sum of the individual site ID frequencies.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open DiagonalTallyMaterialize

variable {ι : Type*}

/-- The occurrences of the merged private directory, in their actual sweep order.
Each site's rows are interpreted against the same final box table. -/
theorem Directory.mergeSites_occurrences (sites : List ι) (tables : ι → List (List Factor))
    (rows : ι → List Record) (reports : List (List ℕ)) :
    (Directory.mergeSites sites tables rows reports).occurrences =
      sites.flatMap (fun i => (⟨sites.flatMap tables,rows i,[]⟩ : Directory).occurrences) := by
  unfold mergeSites occurrences
  simp only [List.flatMap_assoc]

/-- Rebased records retain their site-local observation sequence on the actual
physical bank, including the choice of a zero-valued gadget ID. -/
theorem Directory.observations_rebased (D : Directory) (merged : List (List Factor)) (offset : ℕ)
    (bank : ℕ → Bool) (fit : ∀ r ∈ D.records, r.BoxRefFits D.boxes.length)
    (get : ∀ i < D.boxes.length, merged.getD (offset+i) [] = D.boxes.getD i []) :
    (D.rebaseBoxes merged offset).observations bank = D.observations bank := by
  unfold observations
  rw [← Directory.blocks_visits,← D.blocks_visits,D.blocks_rebaseBoxes_of_getD merged offset fit get]

private theorem observe_flatMap (sites : List ι) (localDir : ι → Directory) (bank : ℕ → Bool)
    (obs : ι → List (Bool × Option ℕ))
    (read : ∀ i ∈ sites, (localDir i).observations bank = some (obs i)) :
    (sites.flatMap (fun i => (localDir i).occurrences)).mapM
        (fun o => o.factor.observe bank o.offset o.copy) = some (sites.flatMap obs) := by
  induction sites with
  | nil => rfl
  | cons i xs ih =>
    have head := read i (by simp)
    have tail := ih (fun j hj => read j (by simp [hj]))
    change (localDir i).occurrences.mapM _ = some (obs i) at head
    simp [List.flatMap_cons,List.mapM_append,head,tail]

/-- The merged checker reads the original site observations once each, in the
stable site ordering used to place its box references. -/
theorem Directory.mergeSites_observations (sites : List ι) (source : ι → Directory) (offset : ι → ℕ)
    (reports : List (List ℕ)) (bank : ℕ → Bool) (obs : ι → List (Bool × Option ℕ))
    (fit : ∀ i ∈ sites, ∀ r ∈ (source i).records, r.BoxRefFits (source i).boxes.length)
    (get : ∀ i ∈ sites, ∀ k < (source i).boxes.length,
      (sites.flatMap fun j => (source j).boxes).getD (offset i+k) [] = (source i).boxes.getD k [])
    (read : ∀ i ∈ sites, (source i).observations bank = some (obs i)) :
    let tables := fun i => (source i).boxes
    let rows := fun i => (source i).records.map (Record.rebaseBox (offset i))
    (mergeSites sites tables rows reports).observations bank = some (sites.flatMap obs) := by
  intro tables rows
  unfold observations
  rw [mergeSites_occurrences]
  apply observe_flatMap
  intro i hi
  exact ((source i).observations_rebased _ (offset i) bank (fit i hi) (get i hi)).trans (read i hi)

/-- Count one fixed gadget ID in the concatenated observations of a complete cell. -/
theorem count_site_ids (sites : List ι) (obs : ι → List (Bool × Option ℕ)) (g : ℕ) :
    ((sites.flatMap obs).filterMap Prod.snd).count g =
      (sites.map fun i => ((obs i).filterMap Prod.snd).count g).sum := by
  induction sites with
  | nil => rfl
  | cons i xs ih => simp [List.flatMap_cons,List.filterMap_append,ih]

/-- Every physical count operand for a passing merged private call contains the
total ID frequency of its original sites. The statement reads actual reported bits. -/
theorem merged_countOperand_pair (D : Directory) (bank : ℕ → Bool) (sites : List ι)
    (obs : ι → List (Bool × Option ℕ)) (read : D.observations bank = some (sites.flatMap obs))
    (pass : D.weight bank ≠ 0) (h zeroAddr refAddr : ℕ) (g : Fin D.reportedCounts.length) :
    (countOperand h zeroAddr refAddr D bank g).pair =
      (h+g.val,(sites.map fun i => ((obs i).filterMap Prod.snd).count g.val).sum) := by
  obtain ⟨seen,es,eq⟩ := countOperands_of_passing h zeroAddr refAddr D bank pass
  obtain rfl := Option.some.inj (es.symm.trans read)
  rw [eq,count_site_ids]

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellGuardedObservations
section
/-! # Ordered signed observation lists after the public wiring checks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open scoped Classical

/-- Complete observed list for a private assignment whose public rows pass.
Subtotal words are checked separately against this list. -/
noncomputable def Directory.guardedObservations (D : Directory) (bank : ℕ → Bool) :
    Option (List (Bool × Option ℕ)) :=
  if ∀ r ∈ D.records, r.Valid D.boxes bank then D.observations bank else none

theorem Directory.guarded_some {D : Directory} {bank : ℕ → Bool} {os : List (Bool × Option ℕ)} :
    D.guardedObservations bank = some os ↔ (∀ r ∈ D.records, r.Valid D.boxes bank) ∧ D.observations bank=some os := by
  classical
  unfold guardedObservations
  split_ifs <;> simp_all

def combine {α : Type*} (x y : Option (List α)) : Option (List α) := do
  return (← x)++(← y)

/-- Two row groups on a common box table concatenate their checked observations
exactly when both groups succeed. -/
theorem append_groups (tables : List (List Factor)) (xs ys : List Record) (bank : ℕ → Bool) :
    (⟨tables,xs++ys,[]⟩ : Directory).guardedObservations bank =
      combine ((⟨tables,xs,[]⟩ : Directory).guardedObservations bank)
        ((⟨tables,ys,[]⟩ : Directory).guardedObservations bank) := by
  classical
  have splitRead : (⟨tables,xs++ys,[]⟩ : Directory).observations bank =
      combine ((⟨tables,xs,[]⟩ : Directory).observations bank)
        ((⟨tables,ys,[]⟩ : Directory).observations bank) := by
    simp only [Directory.observations,Directory.occurrences,List.flatMap_append,List.mapM_append,combine]
  have right (v : Option (List (Bool × Option ℕ))) : combine v none = none := by cases v <;> rfl
  simp only [Directory.guardedObservations,List.forall_mem_append,splitRead]
  split_ifs <;> first | rfl | exact (right _).symm | tauto

/-- Replacing each row group's bank by one with the same complete checked
observations preserves the exact merged list, in row order. -/
theorem Directory.flatMap_guarded_congr {ι : Type*} (sites : List ι) (tables : List (List Factor))
    (rows : ι → List Record) (a b : ℕ → Bool) (h : ∀ v ∈ sites,
      (⟨tables,rows v,[]⟩ : Directory).guardedObservations a =
        (⟨tables,rows v,[]⟩ : Directory).guardedObservations b) :
    (⟨tables,sites.flatMap rows,[]⟩ : Directory).guardedObservations a =
      (⟨tables,sites.flatMap rows,[]⟩ : Directory).guardedObservations b := by
  induction sites with
  | nil => simp [Directory.guardedObservations,Directory.observations,Directory.occurrences]
  | cons v vs ih =>
    rw [List.flatMap_cons,append_groups,append_groups,h v List.mem_cons_self,ih (fun j hj => h j (.tail _ hj))]

theorem Directory.SignFree.weight_guarded {D : Directory} (h : D.SignFree) (bank : ℕ → Bool) :
    D.weight bank = if ∃ os, D.guardedObservations bank = some os ∧ countsValid bank D.reportedCounts os then 1 else 0 := by
  rw [h.weight_eq]
  congr 1
  apply propext
  simp only [Directory.guarded_some]
  constructor <;> rintro ⟨os,hs⟩
  · exact ⟨os,⟨hs.2.1,hs.1⟩,hs.2.2⟩
  · exact ⟨os,hs.1.2,hs.1.1,hs.2⟩

end CellSparse

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0299x0
section


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalRoutedTallies
section
/-! # Parameter rows by current physical owner and cube lookup rows by actual table ID

The binary use slots of the substituted polynomial are indexed by their original
batch. The same slots are processed in RAM by the present owner of their current
host cell. Summing the physical natural-number rows reindexes every slot once.
The scalar rows are already indexed by physical ownership in the mathematical tally.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal Diagonal.CellEntries
open scoped BigOperators Classical

set_option synthInstance.maxSize 768

variable {n d blocks b h K s D B T H U : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable {N : Network D P bits} {cell : N.Site → Cell}
variable (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
variable (tags : N.Tables (Entry (Fin H) (Fin U))) (x : Ports bits)
variable (pos : Packet n d blocks → TableEntry n b h K s → Fin U)
variable (words : PowerWords (Fin T) (Fin H) (Fin U) B N tags)
variable (label : Cell → Label (n+1) d) (team : Fin d → Fin T)
variable (a : Path N cell n d blocks b h K s)

/-- Current processor team that reads the use bit of one weighted unary occurrence. -/
def routedPowerOwner (i : PowerSlot (Fin T) (Fin H) B) : Fin T :=
  pathOwner label team a (.inl (words.site i))

/-- Increment of a natural parameter subtotal from this actual original power slot. -/
noncomputable def routedPower (i : PowerSlot (Fin T) (Fin H) B) (p : Fin H) : ℕ :=
  slotPower i (words.localUse (pathEdges slot a) (fun _ j => x j.val) i.1 i.2.1 i.2.2) p

/-- The owner's parameter subtotal is a natural sum over the occurrences in its
current host cells, including repeated powers with the same parameter and place. -/
noncomputable def routedParameterRow (t : Fin T) (p : Fin H) : ℕ :=
  ∑ i : {i : PowerSlot (Fin T) (Fin H) B // routedPowerOwner tags words label team a i = t},
    routedPower slot tags x words a i.val p

omit [Fintype Cell] in
/-- All parameter rows together recover the exponent of the original batch-indexed
tally. Several batches' powers at a given place can have the same physical owner. -/
theorem sum_routedParameterRow (p : Fin H) :
    (∑ t, routedParameterRow slot tags x words label team a t p) =
      (pathTally slot tags x pos words label team a).exponents p := by
  unfold routedParameterRow
  rw [Fintype.sum_fiberwise (routedPowerOwner tags words label team a) (fun i => routedPower slot tags x words a i p)]
  simp only [PowerSlot,Fintype.sum_prod_type,routedPower,slotPower,Finsupp.single_apply,
    pathTally,PowerWords.localTally,Diagonal.Tally.exponents,Diagonal.batchExponent,Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro q _
  by_cases hq : q = p
  · subst q; simp
  · simp [hq]

/-- ID of the selected scalar entry computed by the physical packet lookup, using
the actual selector, vertex, demand-end words and supply-edge assignment. -/
def pathPacketID (pv : Packet n d blocks × Vertex (n+1)) : Fin U :=
  pos pv.1 (Cube.Tally.packetEntry D b s (a.2.2.2.1 pv.1) pv.2 (a.2.2.1 pv.1) (a.2.2.2.2 pv.1))

omit [Fintype Cell] [DecidableEq Cell] in
/-- The packet contribution in a mathematical physical path uses exactly the ID
read by the native packet lookup, even when its field value is zero. -/
theorem pathExtra_eq_lookup (pv : Packet n d blocks × Vertex (n+1)) :
    pathExtra (Param := Fin H) pos a pv = gadget (pathPacketID pos a pv) := rfl

/-- Rewriting a sum over a routed owner fiber as a masked sum on the full
finite population preserves each occurrence, including ties in the owner map. -/
theorem sum_owner_fiber {A I : Type*} [Fintype A] [DecidableEq I]
    (owner : A → I) (t : I) (f : A → ℕ) :
    (∑ i : {i : A // owner i = t}, f i.val) = ∑ i, if owner i = t then f i else 0 := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter (fun i => owner i = t)) (by simp) f,
    Finset.sum_filter]

/-- The owner of all original site factors placed in this actual host cell. -/
def pathCellOwner (c : Cell) : Fin T :=
  team (label c (chosen b s a.2.2.2.1))

/-- The original site-tag multiplicities in a single host cell, without the additional
cube factors. This is the count the cell macro verifies before the outer tally reads it. -/
noncomputable def pathCellCounts (c : Cell) (g : Fin U) : ℕ :=
  ∑ v : {v : N.Site // cell v = c},
    (counters (tags v.val (pathEdges slot a v.val) (fun p => x p.val))).2 g

/-- The mathematical gadget row is the sum of the routed host-cell counts and one
actual lookup ID from each routed cube vertex. This formula includes field-zero entries. -/
theorem pathTally_counts_eq_cells_packets (t : Fin T) (g : Fin U) :
    (pathTally slot tags x pos words label team a).counts t g =
      (∑ c : {c : Cell // pathCellOwner label team a c = t}, pathCellCounts slot tags x a c.val g) +
      ∑ pv : {pv : Packet n d blocks × Vertex (n+1) // pathOwner label team a (.inr pv) = t},
        if pathPacketID pos a pv.val = g then 1 else 0 := by
  let siteCount (v : N.Site) := (counters (tags v (pathEdges slot a v) (fun p => x p.val))).2 g
  have sites : (∑ c : {c : Cell // pathCellOwner label team a c = t}, pathCellCounts slot tags x a c.val g) =
      ∑ v : N.Site, if pathCellOwner label team a (cell v) = t then siteCount v else 0 := by
    rw [sum_owner_fiber (pathCellOwner label team a) t (fun c => pathCellCounts slot tags x a c g),
      ←Fintype.sum_fiberwise cell (fun v => if pathCellOwner label team a (cell v) = t then siteCount v else 0)]
    apply Finset.sum_congr rfl
    intro c _
    have same (v : {v : N.Site // cell v = c}) : cell v.val = c := v.property
    by_cases hc : pathCellOwner label team a c = t
    · simp only [hc,ite_true,pathCellCounts,same,siteCount]
    · simp [hc,same]
  rw [sites,sum_owner_fiber (fun pv => pathOwner label team a (.inr pv)) t
    (fun pv => if pathPacketID pos a pv = g then 1 else 0)]
  simp only [pathTally,PowerWords.localTally]
  let W (v : N.Site ⊕ (Packet n d blocks × Vertex (n+1))) :=
    (counters (v.elim (fun z => tags z (pathEdges slot a z) (fun p => x p.val)) (pathExtra pos a))).2 g
  have forget (enum : Fintype {v // pathOwner label team a v = t}) :
      (∑ v ∈ @Finset.univ _ enum, W v.val) = ∑ v, if pathOwner label team a v = t then W v else 0 := by
    have eq := sum_owner_fiber (pathOwner label team a) t W
    exact (Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim enum _)) (fun _ _ => rfl)).trans eq
  refine (forget _).trans ?_
  rw [Fintype.sum_sum_type]
  apply congrArg₂ (·+·) rfl
  apply Finset.sum_congr rfl
  intro pv _
  simp [W,pathExtra_eq_lookup,gadget,Finsupp.single_apply]

/-- Natural rows used by the RAM subtotal broadcast: the original unary choices
grouped by their current owners, followed by all host and cube gadget counts. -/
noncomputable def physicalRow (t : Fin T) : Fin (H+U) → ℕ :=
  Fin.append (routedParameterRow slot tags x words label team a t)
    ((pathTally slot tags x pos words label team a).counts t)

omit [Fintype Cell] in
/-- The summed natural subtotal words from all physical teams are the parameter
exponents and scalar counts used by the residue entry computation. -/
theorem sum_physicalRow (j : Fin (H+U)) :
    (∑ t, physicalRow slot tags x pos words label team a t j) =
      ∑ t, DiagonalTallyRAM.tallyRow (pathTally slot tags x pos words label team a) t j := by
  refine Fin.addCases ?_ ?_ j
  · intro p
    simp only [physicalRow,Fin.append_left]
    exact (sum_routedParameterRow slot tags x pos words label team a p).trans
      (DiagonalTallyRAM.tallyRow_parameter _ _).symm
  · intro g
    simp only [physicalRow,Fin.append_right,DiagonalTallyRAM.tallyRow]

end Cube.Physical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeNumbering
section
/-! # Transport of the actual selected unary slots and scalar lookup positions -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing
open scoped BigOperators Classical

variable {Team Param Gadget Team' Param' Gadget' : Type*}

/-- Number a passing pair of counter vectors. Failed local assignments keep
their rejection tag, even if the passing pair of counters would be zero. -/
noncomputable def numberEntry (param : Param ≃ Param') (scalar : Gadget ≃ Gadget') :
    Entry Param Gadget → Entry Param' Gadget' :=
  WithZero.recZeroCoe 0 fun z => passed (z.toAdd.1.mapDomain param) (z.toAdd.2.mapDomain scalar)

theorem counters_numberEntry (param : Param ≃ Param') (scalar : Gadget ≃ Gadget') (z : Entry Param Gadget) :
    counters (numberEntry param scalar z) =
      ((counters z).1.mapDomain param,(counters z).2.mapDomain scalar) := by
  induction z using WithZero.recZeroCoe with
  | zero => simp [numberEntry,counters]; rfl
  | coe z => rfl

theorem numberEntry_gadget (param : Param ≃ Param') (scalar : Gadget ≃ Gadget') (g : Gadget) :
    numberEntry param scalar (gadget g) = gadget (scalar g) := by
  change passed (Finsupp.mapDomain param 0) (Finsupp.mapDomain scalar (Finsupp.single g 1)) = _
  rw [Finsupp.mapDomain_zero,Finsupp.mapDomain_single]
  rfl

variable {D b : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}

/-- Original batch, grammar-label and binary-place numbering for the true
power occurrence. Its binary place is the one used by the native reader. -/
def numberSlot (team : Team ≃ Team') (param : Param ≃ Param') :
    PowerSlot Team Param b ≃ PowerSlot Team' Param' b :=
  team.prodCongr (param.prodCongr (Equiv.refl (Fin b)))

/-- Apply the grammar and scalar numberings independently to each stored site entry. -/
noncomputable def numberTables (param : Param ≃ Param') (scalar : Gadget ≃ Gadget')
    (tags : N.Tables (Entry Param Gadget)) : N.Tables (Entry Param' Gadget') :=
  fun v e x => numberEntry param scalar (tags v e x)

namespace PowerWords

variable [Fintype Team] [Fintype Team'] [Fintype Param] [Fintype Param']
    {tags : N.Tables (Entry Param Gadget)}
    (words : PowerWords Team Param Gadget b N tags)
    (team : Team ≃ Team') (param : Param ≃ Param') (scalar : Gadget ≃ Gadget')

/-- Read exactly the same original bits and hosting sites after replacing
their external names by the finite integers used by the team RAM. -/
noncomputable def number : PowerWords Team' Param' Gadget' b N (numberTables param scalar tags) where
  site j := words.site ((numberSlot team param).symm j)
  selected v e x j := words.selected v e x ((numberSlot team param).symm j)
  located v e x j := words.located v e x _
  exact v e x := by
    change (counters (numberEntry param scalar (tags v e x))).1 = _
    rw [counters_numberEntry,words.exact,Finsupp.mapDomain_finsetSum]
    apply Fintype.sum_equiv (numberSlot team param)
    intro j
    rw [Equiv.symm_apply_apply]
    simp [slotPower,numberSlot]

theorem number_localUse (e : PowerSites.LocalEdges N) (x : PowerSites.LocalPorts N)
    (t : Team') (p : Param') (j : Fin b) :
    (words.number team param scalar).localUse e x t p j =
      words.localUse e x (team.symm t) (param.symm p) j := rfl

end PowerWords
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalNumberedRows
section
/-! # Physical subtotal arrays in the native batch, grammar and scalar coordinates -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.Tally

variable {Team Param Gadget Gadget' : Type*} {B : ℕ}

/-- Scalar positions occupy the dense table directory in their fixed order. -/
def numberScalars (t : Tally Team Param Gadget B) (scalar : Gadget ≃ Gadget') : Tally Team Param Gadget' B :=
  ⟨t.powers,fun j g => t.counts j (scalar.symm g)⟩

private theorem ext_arrays (a b : Tally Team Param Gadget B) (p : a.powers=b.powers) (c : a.counts=b.counts) : a=b := by
  cases a; cases b; simp_all

end Diagonal.Tally

namespace Cube.Physical

open Crossing Diagonal Diagonal.CellEntries
open scoped Classical BigOperators
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1600

variable {n d blocks b h K s D B T H U : ℕ} {P : Type*} {bits : P → ℕ}
    {Cell : Type} {Team Param Gadget : Type*} [Fintype Cell] [DecidableEq Cell]
    [Fintype Team] [Fintype Param]
    {N : Network D P bits} {cell : N.Site → Cell}
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (tags : N.Tables (Entry Param Gadget)) (x : Ports bits)
    (pos : Packet n d blocks → TableEntry n b h K s → Gadget)
    (words : PowerWords Team Param Gadget B N tags)
    (label : Cell → Label (n+1) d) (owner : Fin d → Team)
    (a : Path N cell n d blocks b h K s) (team : Team ≃ Fin T) (param : Param ≃ Fin H) (scalar : Gadget ≃ Fin U)

omit [Fintype Cell] in
/-- The numbered path tally reads identical local power bits and identical
scalar entries. Each lookup is recorded at its actual routed owner. -/
theorem pathTally_number :
    pathTally slot (numberTables param scalar tags) x (fun p => scalar ∘ pos p) (words.number team param scalar)
      label (team ∘ owner) a =
    ((pathTally slot tags x pos words label owner a).renumber team param).numberScalars scalar := by
  apply Tally.ext_arrays
  · rfl
  · funext t g
    let e := Equiv.subtypeEquivRight (fun v : N.Site ⊕ (Packet n d blocks × Vertex (n+1)) =>
      show pathOwner label (team ∘ owner) a v = t ↔ pathOwner label owner a v = team.symm t from by
        cases v <;> exact team.eq_symm_apply.symm)
    simp only [pathTally,PowerWords.localTally,Tally.renumber,Tally.numberScalars]
    refine @Fintype.sum_equiv _ _ ℕ ?_ ?_ _ e _ _ ?_
    intro v
    have vals (w : N.Site ⊕ (Packet n d blocks × Vertex (n+1))) :
        w.elim (fun z => numberTables param scalar tags z (pathEdges slot a z) (fun p => x p.val))
          (pathExtra (fun p => scalar ∘ pos p) a) =
        numberEntry param scalar (w.elim (fun z => tags z (pathEdges slot a z) (fun p => x p.val)) (pathExtra pos a)) := by
      cases w with
      | inl v => rfl
      | inr pv => exact (numberEntry_gadget param scalar _).symm
    change (counters _).2 g = (counters ((e v).val.elim _ _)).2 (scalar.symm g)
    rw [vals,counters_numberEntry,Finsupp.mapDomain_equiv_apply]
    rfl

omit [Fintype Cell] in
/-- The original slot numbering and the present team assignment can differ
inside a row. Summation over all current processors recovers each numbered
exponent and each scalar multiplicity of this very same passing path. -/
theorem sum_numbered_physicalRow (j : Fin (H+U)) :
    (∑ t, physicalRow slot (numberTables param scalar tags) x (fun p => scalar ∘ pos p)
      (words.number team param scalar) label (team ∘ owner) a t j) =
    ∑ t, DiagonalTallyRAM.tallyRow
      (((pathTally slot tags x pos words label owner a).renumber team param).numberScalars scalar) t j := by
  rw [sum_physicalRow,pathTally_number]

end Cube.Physical

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.CubePhysicalOperandLedger
section


/-! # Native sparse operand subtotals on one fully assigned physical path

The unary operands read the reported use bits. A merged private cell checks its externally
supplied count words against its observed table IDs. Every routed cube vertex contributes
one ID from the actual cube table. Finite orderings retain the physical row order while
counting every routed source once.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open Crossing Diagonal Diagonal.CellEntries DiagonalTallyMaterialize DiagonalTallyScatter
open scoped BigOperators Classical

/-- One reported unary bit and its three native address sources. -/
structure UseRead where
  /-- Address of the parameter coordinate. -/
  parameterAddr : ℕ
  /-- Address of the binary place. -/
  placeAddr : ℕ
  /-- Pointer to the bit-address list. -/
  referenceAddr : ℕ
  /-- Address of the delivered and checked use bit. -/
  bitAddr : ℕ
  /-- Value read at the checked use-bit address. -/
  bit : Bool

/-- Runtime addresses for the one-unit operand of a routed packet vertex. -/
structure PacketRead where
  /-- Address filled by the packet table lookup. -/
  idAddr : ℕ
  /-- Address of the constant zero word. -/
  zeroAddr : ℕ
  /-- Address of the reference to the constant-one bit. -/
  referenceAddr : ℕ
  /-- Address of the constant-one bit. -/
  oneAddr : ℕ

/-- A passing sparse cell and its ordered original-site observations. The bank, directory,
reported word addresses and per-site observation lists refer to this one private assignment. -/
structure CellRead (Site : Type*) (U : ℕ) where
  /-- Number of original sites in this physical cell. -/
  count : ℕ
  /-- Ordered site list from the public geometry. -/
  order : Fin count ≃ Site
  /-- Merged directory of boxes, physical wiring and reported count addresses. -/
  directory : CellSparse.Directory
  /-- Fully assigned private and incoming bit bank. -/
  bank : ℕ → Bool
  /-- A count is supplied for every genuine gadget ID. -/
  reportLength : directory.reportedCounts.length = U
  /-- One site's observations of signs and selected table IDs. -/
  observed : Site → List (Bool × Option ℕ)
  /-- The actual checker reads the ordered concatenation of the site observations. -/
  reads : directory.observations bank = some ((List.ofFn order).flatMap observed)
  /-- The actual signed assignment passes the cell checker. -/
  pass : directory.weight bank ≠ 0
  /-- Address of the zero word used by the count descriptors. -/
  zeroAddr : ℕ
  /-- Beginning of the address list for a gadget's count word. -/
  references : Fin U → ℕ

/-- The actual operand for the specified gadget's reported count. -/
def CellRead.operand {Site : Type*} {U : ℕ} (c : CellRead Site U) (H : ℕ) (g : Fin U) : Operand :=
  countOperand H c.zeroAddr (c.references g) c.directory c.bank (g.cast c.reportLength.symm)

/-- A passing private call makes the public operand equal the sum of its actual original
site ID frequencies, without consulting any of the associated field scalar values. -/
theorem CellRead.operand_pair {Site : Type*} [Fintype Site] {U : ℕ} (c : CellRead Site U)
    (H : ℕ) (g : Fin U) :
    (c.operand H g).pair = (H+g.val,∑ v : Site, ((c.observed v).filterMap Prod.snd).count g.val) := by
  have eq := CellSparse.merged_countOperand_pair c.directory c.bank (List.ofFn c.order) c.observed
    c.reads c.pass H c.zeroAddr (c.references g) (g.cast c.reportLength.symm)
  change _ = (H+g.val,_) at eq
  unfold operand
  rw [eq,List.map_ofFn,List.sum_ofFn]
  exact congrArg (Prod.mk (H+g.val)) (c.order.sum_comp (fun v => ((c.observed v).filterMap Prod.snd).count g.val))

variable {n d blocks b h K s D B T H U : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable {N : Network D P bits} {cell : N.Site → Cell}
variable (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
variable (tags : N.Tables (Entry (Fin H) (Fin U))) (x : Ports bits)
variable (pos : Packet n d blocks → TableEntry n b h K s → Fin U)
variable (words : PowerWords (Fin T) (Fin H) (Fin U) B N tags)
variable (label : Cell → Label (n+1) d) (team : Fin d → Fin T)
variable (a : Path N cell n d blocks b h K s) (t : Fin T)

/-- The actual three chronological lists of owned sources on the currently chosen
minimizing coordinate. Any public ordering of the same rows is permitted. -/
structure Orders where
  /-- Number of owned unary occurrences. -/
  nUse : ℕ
  /-- Number of owned cells. -/
  nCell : ℕ
  /-- Number of owned packet vertices. -/
  nVertex : ℕ
  /-- Every original power slot processed by this team, once. -/
  uses : Fin nUse ≃ {i // routedPowerOwner tags words label team a i = t}
  /-- Every host cell processed by this team, once. -/
  cells : Fin nCell ≃ {c // pathCellOwner label team a c = t}
  /-- Every physical cube vertex processed by this team, once. -/
  vertices : Fin nVertex ≃ {v // pathOwner label team a (.inr v) = t}

variable (o : Orders tags words label team a t) (uses : PowerSlot (Fin T) (Fin H) B → UseRead)
    (cells : ∀ c : Cell, CellRead {v : N.Site // cell v = c} U)
    (packets : Packet n d blocks × Vertex (n+1) → PacketRead)

/-- Native operand list for this team's three actual source tables. Cell count fields
come directly from the private checker and packet offsets use their exact lookup IDs. -/
noncomputable def operands : List Operand :=
  (List.ofFn fun j => let i := (o.uses j).val
    let z := uses i
    unaryOperand z.parameterAddr z.placeAddr z.referenceAddr z.bitAddr i.2.1.val i.2.2.val z.bit) ++
  (List.ofFn fun j => List.ofFn fun g : Fin U => (cells (o.cells j).val).operand H g).flatten ++
  (List.ofFn fun j => let pv := (o.vertices j).val
    let z := packets pv
    packetOperand H z.idAddr z.zeroAddr z.referenceAddr z.oneAddr (pathPacketID pos a pv).val)

private theorem inc_sum (base coord : ℕ) (xs : List Operand) :
    incrementAt base (base+coord) (xs.map Operand.pair) =
      (xs.map (fun z => if z.pair.1 = coord then z.pair.2 else 0)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [incrementAt,ih]

omit [Fintype Cell] [DecidableEq Cell] in
/-- One physical descriptor is consumed per unary slot, per cell and gadget ID,
and per routed cube vertex. -/
theorem operands_length :
    (operands tags pos words label team a t o uses cells packets).length = o.nUse + o.nCell*U + o.nVertex := by
  simp [operands,List.length_flatten,List.map_ofFn,Function.comp_def,Nat.add_assoc]

omit [Fintype Cell] in
/-- Every generated operand addresses one of the H parameter or U scalar coordinates. -/
theorem operands_coordinates (op : Operand)
    (hm : op ∈ operands tags pos words label team a t o uses cells packets) : op.pair.1 < H+U := by
  unfold operands at hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hm
      rw [unaryOperand_pair]
      exact ((o.uses i).val.2.1.isLt).trans_le (Nat.le_add_right ..)
    · obtain ⟨xs,hx,hy⟩ := List.mem_flatten.mp hm
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      obtain ⟨g,rfl⟩ := List.mem_ofFn.mp hy
      rw [CellRead.operand_pair]
      exact Nat.add_lt_add_left g.isLt H
  · obtain ⟨v,rfl⟩ := List.mem_ofFn.mp hm
    rw [packetOperand_pair]
    exact Nat.add_lt_add_left (pathPacketID pos a (o.vertices v).val).isLt H

/-- Actual descriptors may relocate bit addresses and order cell rows differently.
The resulting subtotal depends only on the permutation of their computed coordinate
and increment pairs, while the native execution uses the real descriptor order. -/
theorem increment_pair_perm {xs ys : List Operand} (perm : (xs.map Operand.pair).Perm (ys.map Operand.pair))
    (base c : ℕ) :
    incrementAt base (base+c) (xs.map Operand.pair) = incrementAt base (base+c) (ys.map Operand.pair) := by
  rw [inc_sum,inc_sum]
  simpa only [List.map_map,Function.comp_def] using
    (perm.map (fun z : ℕ × ℕ => if z.1 = c then z.2 else 0)).sum_eq

/-- Exact native subtotal of a physical team at every parameter or gadget coordinate.
The only value identifications concern original site observations and individually
checked use bits. -/
theorem increment_eq_row (base : ℕ) (j : Fin (H+U))
    (useBit : ∀ i, (uses i).bit = words.localUse (pathEdges slot a) (fun _ p => x p.val) i.1 i.2.1 i.2.2)
    (siteID : ∀ c (v : {v : N.Site // cell v = c}) g,
      (((cells c).observed v).filterMap Prod.snd).count g.val =
        (counters (tags v.val (pathEdges slot a v.val) (fun p => x p.val))).2 g) :
    incrementAt base (base+j.val) ((operands tags pos words label team a t o uses cells packets).map Operand.pair) =
      physicalRow slot tags x pos words label team a t j := by
  rw [inc_sum]
  simp only [operands,List.map_append,List.sum_append,List.map_flatten,List.sum_flatten,List.map_ofFn,
    List.sum_ofFn,Function.comp_def,unaryOperand_pair,packetOperand_pair,CellRead.operand_pair,siteID]
  refine Fin.addCases ?_ ?_ j
  · intro p
    simp only [Fin.val_castAdd,physicalRow,Fin.append_left]
    have beyond (g : Fin U) : H+g.val ≠ p.val := by omega
    simp only [ite_eq_right (beyond _),Finset.sum_const_zero,add_zero]
    rw [routedParameterRow,← o.uses.sum_comp (fun i => routedPower slot tags x words a i.val p)]
    apply Finset.sum_congr rfl
    intro i _
    simp [routedPower,slotPower,Finsupp.single_apply,Fin.ext_iff,useBit]
  · intro g
    simp only [Fin.val_natAdd,physicalRow,Fin.append_right]
    have earlier (p : Fin H) : p.val ≠ H+g.val := by omega
    simp only [ite_eq_right (earlier _),Finset.sum_const_zero,zero_add,Nat.add_right_inj,←Fin.ext_iff,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rw [pathTally_counts_eq_cells_packets,← o.cells.sum_comp (fun c => pathCellCounts slot tags x a c.val g),
      ← o.vertices.sum_comp (fun v => if pathPacketID pos a v.val = g then 1 else 0)]
    rfl

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.CubePhysicalNativeTally
section


/-! # The native allocated subtotal program serializes the physical path's monomial data

The native common prefix is expressed using current physical owners. After each local
row is checked, its column totals supply the original mathematical parameter powers and
gadget multiplicities at the exact little-endian addresses used by the residue reader.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open VPVNP.BurstRAM Crossing Diagonal Diagonal.CellEntries DiagonalTallyRAM
open DiagonalTallyMaterialize RoutingISA
open DiagonalResidueRAM (word)
open scoped BigOperators Classical

variable {n d blocks b h K s D B T H U w : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable {N : Network D P bits} {cell : N.Site → Cell}
variable (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (tags : N.Tables (Entry (Fin H) (Fin U)))
    (x : Ports bits) (pos : Packet n d blocks → TableEntry n b h K s → Fin U)
    (words : PowerWords (Fin T) (Fin H) (Fin U) B N tags)
    (label : Cell → Label (n+1) d) (team : Fin d → Fin T)
    (a : Path N cell n d blocks b h K s) (t : Fin T)
    (o : Orders tags words label team a t) (uses : PowerSlot (Fin T) (Fin H) B → UseRead)
    (cells : ∀ c : Cell, CellRead {v : N.Site // cell v = c} U)
    (packets : Packet n d blocks × Vertex (n+1) → PacketRead)

/-- Actual RAM execution from the operand directory and physical broadcast. The low-to-high
word bits at the end are the totals of the physical path tally for this same assignment.
This remains valid when the selected gadget scalar is zero in the ambient field. -/
theorem allocate_path_tallies (arena : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (state : Bank w) (mem : Memory w) (ptr : ℕ) (hT : arena.teams = T) (dim : arena.dim = H+U)
    (own : arena.team = t.val)
    (useBit : ∀ i, (uses i).bit = words.localUse (pathEdges slot a) (fun _ p => x p.val) i.1 i.2.1 i.2.2)
    (siteID : ∀ c (v : {v : N.Site // cell v = c}) g,
      (((cells c).observed v).filterMap Prod.snd).count g.val =
        (counters (tags v.val (pathEdges slot a v.val) (fun p => x p.val))).2 g) :
    ∀ os : List Operand, (os.map Operand.pair).Perm
      ((operands tags pos words label team a t o uses cells packets).map Operand.pair) →
    let rows := fun (i : Fin arena.teams) (j : Fin arena.dim) =>
      physicalRow slot tags x pos words label team a (Fin.cast hT i) (Fin.cast dim j)
    arena.seed pub mem ptr → arena.Fits w (pub 0).val → (pub 0).val+101 < 2^w →
    supplied mem arena.fresh ptr os →
    (∀ q, operandReads ptr os q → outsidePointers (pub 0).val q) →
    (∀ q, arena.raw≤q → q<arena.raw+(arena.teams*arena.dim)*arena.width → outsidePointers (pub 0).val q) →
    arena.count = o.nUse + o.nCell*U + o.nVertex →
    DiagonalTallyBits.WordsAt mem arena.raw (DiagonalTallyRAM.broadcast arena.width rows) →
    (∀ i c, rows i c < 2^arena.width) → (∀ c, ∑ i, rows i c < 2^w) →
    ∃ es z mz, Runs pub mac allocateAndEvaluate state mem es z mz ∧
      traceCost es ≤ allocateTallies.slots + arena.work w os ∧
      (∀ e ∈ es, e.choices = [] ∧ e.sign = .plus ∧ e.action.extra = 0) ∧
      ∀ c : Fin (H+U), ∀ j<w, mz ((arena.bitFrame w).dst+(c.val*w+j)) =
        word w (((∑ i : Fin T, tallyRow (pathTally slot tags x pos words label team a) i c).testBit j).toNat) := by
  intro os perm rows seed fit dir ops sep raw count bits rowFit sumFit
  have localCounts (c : Fin arena.dim) : arena.localRow os c.val = rows ⟨arena.team,fit.team⟩ c := by
    have castTeam : Fin.cast hT ⟨arena.team,fit.team⟩ = t := Fin.ext own
    unfold rows
    rw [castTeam]
    exact (increment_pair_perm perm arena.frame.localBase c.val).trans
      (increment_eq_row slot tags x pos words label team a t o uses cells packets arena.frame.localBase
        (Fin.cast dim c) useBit siteID)
  obtain ⟨es,z,mz,run,cost,good,result⟩ := allocateAndEvaluate_natural_runs arena pub mac state mem os ptr rows
    seed fit dir ops sep raw ((by simpa only [List.length_map] using perm.length_eq : os.length =
      (operands tags pos words label team a t o uses cells packets).length).trans
      ((operands_length tags pos words label team a t o uses cells packets).trans count.symm))
    (fun op hm => by
      obtain ⟨other,ho,eq⟩ := List.mem_map.mp (perm.mem_iff.mp (List.mem_map.mpr ⟨op,hm,rfl⟩))
      rw [←eq,dim]
      exact operands_coordinates tags pos words label team a t o uses cells packets other ho)
    bits localCounts rowFit sumFit
  refine ⟨es,z,mz,run,cost,good,fun c j hj => ?_⟩
  have value := result (Fin.cast dim.symm c) j hj
  have eq : (∑ i, rows i (Fin.cast dim.symm c)) =
      ∑ i : Fin T, tallyRow (pathTally slot tags x pos words label team a) i c := by
    change (∑ i, physicalRow slot tags x pos words label team a ((finCongr hT) i) (Fin.cast dim (Fin.cast dim.symm c))) = _
    rw [Fin.cast_cast,Fin.cast_eq_self,(finCongr hT).sum_comp (fun i => physicalRow slot tags x pos words label team a i c),
      sum_physicalRow]
  exact value.trans (congrArg (fun z : ℕ => word w (z.testBit j).toNat) eq)

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI
end
end
