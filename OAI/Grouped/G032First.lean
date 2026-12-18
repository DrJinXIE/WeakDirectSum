module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Compact.P044
public import OAI.Grouped.G016
public import OAI.Grouped.G006
public import OAI.Grouped.G009
public import OAI.Grouped.G030
public import OAI.Compact.P051
public import OAI.Grouped.G021
public import OAI.Grouped.G026
public import OAI.Compact.P031
public import OAI.Grouped.G011
public import OAI.Compact.P015
public import OAI.Compact.P027
public import OAI.Fused.B0324
public import OAI.Fused.B0325
public import OAI.Grouped.G024
public import OAI.Grouped.G001
public import OAI.Grouped.G014
public import OAI.Fused.B0321x0
public import OAI.Grouped.G020
public import OAI.Fused.B0312
public import OAI.Grouped.G017
public import OAI.Grouped.G025
public import OAI.Grouped.G002
public import OAI.Fused.B0320x1

@[expose] public section

-- CLEAN MODULE OAI.Compact.P052
section


-- ORIGINAL MODULE OAI.Fused.B0261x0
section


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedPacketFrame
section
/-! # Routed cursors survive local packet address preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Owned

open VPVNP.BurstRAM DiagonalResidueRAM

/-- The native filter is unsigned and never assigns either routed source cursor. -/
theorem packetFilter_frame (n : ℕ) :
    (packetFilter n).unsigned = true ∧ (packetFilter n).keeps 36 = true ∧ (packetFilter n).keeps 37 = true := by
  induction n with
  | zero => decide
  | succ n ih =>
    change (true && ((packetFilter n).unsigned && true)) = true ∧
      (true && ((packetFilter n).keeps 36 && true)) = true ∧ (true && ((packetFilter n).keeps 37 && true)) = true
    simpa only [Bool.true_and,Bool.and_true] using ih

/-- A complete packet candidate contributes no private bits or signs and
retains the two shared stream cursors. -/
theorem packetCandidate_frame (n : ℕ) :
    (packetCandidate n).unsigned = true ∧ (packetCandidate n).keeps 36 = true ∧
      (packetCandidate n).keeps 37 = true := by
  change (true && (packetFilter n).unsigned) = true ∧
    (true && (packetFilter n).keeps 36) = true ∧ (true && (packetFilter n).keeps 37) = true
  simpa only [Bool.true_and] using packetFilter_frame n

/-- Refine the bounded physical candidate with its exact trace bits and the
two routed cursors, including on invalid digit trials. -/
theorem packetCandidate_traced {w n : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {r : Bank w} {m : Memory w} {cost : ℕ} {post : NatState → Prop}
    (run : BoundedRun pub mac (packetCandidate n) r m cost post) :
    TraceRun pub mac (packetCandidate n) r m [] cost
      (fun t mt => post (.ofWords t mt) ∧ t 36 = r 36 ∧ t 37 = r 37) := by
  obtain ⟨unsigned,k36,k37⟩ := packetCandidate_frame n
  obtain ⟨es,t,mt,path,tr,cap,hp⟩ := traceRun_unsigned run unsigned
  exact ⟨es,t,mt,path,tr,cap,hp,path.keepsReg k36,path.keepsReg k37⟩

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterChoiceTape
section
/-! # Slicing one chronological guess tape into the private fields of an owned row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.ChoiceTape

open RoutingISA RoutingISA.Owned VPVNP.BurstRAM

/-- Consecutive bits of a tape, in execution order. -/
def segment (tape : ℕ → Bool) (start len : ℕ) := (List.range' start len).map tape

/-- Two consecutive slices of the same tape concatenate to the combined slice. -/
theorem segment_append (tape : ℕ → Bool) (start l k : ℕ) :
    segment tape start l ++ segment tape (start+l) k = segment tape start (l+k) := by
  simp only [segment,← List.map_append,List.range'_append_1]

/-- Zero-extended bits of an actual finite choice word. -/
def extend (xs : List Bool) (i : ℕ) := xs[i]?.getD false

/-- The extended tape and any finite slice starting at zero have a common continuation. -/
theorem compatible (xs : List Bool) (len : ℕ) :
    ∃ a b : List Bool, segment (extend xs) 0 len ++ a = xs ++ b := by
  have same : segment (extend xs) 0 xs.length = xs := by
    apply List.ext_getElem (by simp [segment])
    intro j _ hj
    simp [segment,extend,List.getElem?_eq_getElem hj]
  let last := max len xs.length
  refine ⟨segment (extend xs) (0+len) (last-len),segment (extend xs) (0+xs.length) (last-xs.length),?_⟩
  apply Eq.trans _ (congrArg (· ++ segment (extend xs) (0+xs.length) (last-xs.length)) same)
  rw [segment_append,segment_append]
  have h1 : len + (last-len) = last := Nat.add_sub_of_le (le_max_left ..)
  have h2 : xs.length + (last-xs.length) = last := Nat.add_sub_of_le (le_max_right ..)
  rw [h1,h2]

/-- Number of private choices consumed by a fixed digit table. -/
def privateCount : List Mode → ℕ
  | [] => 0
  | m::ms => (if m = .privateBit then 1 else 0) + privateCount ms

/-- Realize a digit table using successive tape bits only at its private positions. -/
def fill (tape : ℕ → Bool) : ℕ → List Mode → List Digit
  | _,[] => []
  | k,.selector::ms => .selector :: fill tape k ms
  | k,.crossing::ms => .crossing :: fill tape k ms
  | k,.unused::ms => .unused :: fill tape k ms
  | k,.privateBit::ms => .privateBit (tape k) :: fill tape (k+1) ms

/-- Filling a tape preserves every opcode and consumes exactly its predicted segment. -/
theorem fill_spec (tape : ℕ → Bool) (k : ℕ) (ms : List Mode) :
    (fill tape k ms).map Digit.mode = ms ∧ (fill tape k ms).flatMap Digit.choices = segment tape k (privateCount ms) := by
  induction ms generalizing k with
  | nil => simp [fill,privateCount,segment]
  | cons m ms ih =>
    cases m <;> simp [fill,privateCount,Digit.choices,Digit.mode,ih,segment,Nat.add_comm 1]
    rfl

/-- The starting tape offset for a trial. Unused finite indices contribute zero. -/
def offset {N : ℕ} (width : Fin N → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => offset width k + (if hk : k < N then width ⟨k,hk⟩ else 0)

/-- Concatenating all accepted trial slices produces precisely the initial tape word of their
total length. This includes all rejected trials as empty slices. -/
theorem row_segment {N : ℕ} (select : Fin N → Prop) [DecidablePred select] (bits : Fin N → List Bool)
    (width : Fin N → ℕ) (tape : ℕ → Bool)
    (h : ∀ t : Fin N, (if select t then bits t else []) = segment tape (offset width t.val) (width t)) :
    rowChoices select bits = segment tape 0 (offset width N) := by
  let chunk (j : ℕ) := if hj : j < N then (if select ⟨j,hj⟩ then bits ⟨j,hj⟩ else []) else []
  have loop (k : ℕ) (hk : k ≤ N) : (List.range k).flatMap chunk = segment tape 0 (offset width k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hl : k < N := hk
      rw [List.range_succ,List.flatMap_append,ih hl.le]
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,chunk,hl,dite_true,h,offset]
      simpa only [Nat.zero_add] using segment_append tape 0 (offset width k) (width ⟨k,hl⟩)
  rw [← loop N le_rfl]
  unfold rowChoices
  rw [List.flatMap_def]
  apply congrArg List.flatten
  apply List.ext_getElem (by simp)
  intro j hj _
  have hl : j < N := by simpa using hj
  simp [chunk,hl]

end Cube.Scatter.ChoiceTape

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0309x0
section


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPacket
section
/-! # Native scatter of an actual selected cube packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM Tally

variable {n b h K s w : ℕ}

/-- Initialize the packet-bank cursor and the constant needed by both scatter calls. -/
def startPacket : Code := .block [.copy 38 24,.constant 59 1]

/-- The first call copies the complete common selector into its reserved prefix. -/
def copySelectors (n K h : ℕ) : Code :=
  .seq startPacket (program (List.replicate (selectorWidth n K h) .selector))

private theorem selectorModes (u : Selector n K h) :
    (selectorPositions u).map (fun p => p.digit.mode) = List.replicate (selectorWidth n K h) .selector := by
  simp only [selectorPositions,List.map_ofFn,Function.comp_def,Position.digit,Digit.mode,List.ofFn_const]

/-- The reserved selector prefix has one position per selector digit. -/
theorem selectors_advance (u : Selector n K h) (c : Cursor) :
    advance (selectorPositions u) c = ⟨c.selector+selectorWidth n K h,c.crossing,c.dest+selectorWidth n K h⟩ := by
  rw [advance_counts]
  let bs := List.ofFn fun j : Fin (selectorWidth n K h) =>
    VPVNP.RAMSerialization.wordBits _ ⟨(selectorOrder n K h u).val,
      (selectorOrder n K h u).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩ j
  have eq : selectorPositions u = bs.map Position.selector := by simp [selectorPositions,bs,Function.comp_def]
  have fields (l : List Bool) : (l.map Position.selector).filterMap Position.selectorBit = l ∧
      (l.map Position.selector).filterMap Position.crossBit = [] := by
    induction l with
    | nil => exact ⟨rfl,rfl⟩
    | cons b l ih => simp [List.filterMap_cons,Position.selectorBit,Position.crossBit,ih]
  rw [eq,(fields bs).1,(fields bs).2]
  simp [bs]

/-- Copy the selector from routed source words before the ordinary selector reader decodes its radix index. -/
theorem copySelectors_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (src : Set ℕ)
    (u : Selector n K h) (c : Cursor) (r : Bank w) (m : Memory w)
    (sel : r 36 = word w c.selector) (cross : r 37 = word w c.crossing) (base : r 24 = word w c.dest)
    (input : Prepared src (selectorPositions u) c m) :
    ∃ t es, Runs pub mac (copySelectors n K h) r m es t (image (selectorPositions u) c.dest m) ∧
      TraceOK es [] es.length ∧ traceCost es ≤ 4*selectorWidth n K h+3 ∧
      (advance (selectorPositions u) c).loaded t ∧
      ∀ j : Reg, j ∉ ([36,37,38,59,60] : List Reg) → t j = r j := by
  let pre := effect false r m startPacket
  have runs := effect_runs pub mac false r m startPacket (by decide)
  have hm : pre.mem = m := rfl
  have hc : c.loaded pre.bank := by
    simp (config := {decide := true}) [pre,startPacket,Code.block,effect,Cursor.loaded,Function.update,sel,cross,base]
    rfl
  let ps := selectorPositions u
  let ds := ps.map Position.digit
  let tail := result ds pre.bank m
  have rt := program_run pub mac ds pre.bank m
  have modes : ds.map Digit.mode = List.replicate (selectorWidth n K h) .selector := by
    simpa [ds,ps,List.map_map,Function.comp_def] using selectorModes u
  rw [modes] at rt
  obtain ⟨ready,mem,keep⟩ := result_image src ps c pre.bank m hc input
  have trace := result_trace ds pre.bank m
  have empty : ds.flatMap Digit.choices = [] := by simp [ds,ps,selectorPositions,Position.digit,Digit.choices]
  have len : ds.length = selectorWidth n K h := by simp [ds,ps,selectorPositions]
  have head : TraceOK pre.trace [] pre.trace.length := by simp [pre,startPacket,Code.block,effect,TraceOK,tick]
  have cost : traceCost pre.trace = 2 := rfl
  refine ⟨tail.bank,pre.trace++tail.trace,?_,?_,?_,ready,?_⟩
  · exact mem ▸ runs.seq (hm ▸ rt)
  · simpa [tail,empty] using head.append trace.1
  · change VPVNP.RAMBuckets.cost _ _ ≤ _
    rw [VPVNP.RAMBuckets.cost_append]
    change traceCost pre.trace + traceCost tail.trace ≤ _
    dsimp only [tail]
    rw [cost]
    have bound := trace.2
    rw [len] at bound
    omega
  · intro j hj
    simp at hj
    have eq := keep j (by simp [hj])
    exact eq.trans (by simp [pre,startPacket,Code.block,effect,Function.update,hj])

/-- A fixed table of opcode sequences for every finite selector, axis and owned bit. -/
def scatterPacket (n b h K s : ℕ) : Code :=
  dispatch (fun k i owner => program (bodyModes b s ((selectorOrder n K h).symm k) i owner))

/-- Running the actual finite dispatcher, followed by its selected opcode list, realizes
the prescribed owned packet with exactly the local private bits and the indicated word budget. -/
theorem scatterPacket_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (src : Set ℕ)
    (u : Selector n K h) (i : Fin (n+1)) (owner : Bool) (r : Bank w) (m : Memory w)
    (c : Cursor) (hc : c.loaded r) (key : r 43 = word w (selectorOrder n K h u).val)
    (place : r 44 = word w (2^i.val)) (side : r 45 = wordBit w owner)
    (fit : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool)
    (input : Prepared src (bodyPositions u i owner x z) c m) :
    let ps := bodyPositions u i owner x z
    ∃ t es, Runs pub mac (scatterPacket n b h K s) r m es t (image ps c.dest m) ∧
      TraceOK es ((ps.map Position.digit).flatMap Digit.choices) es.length ∧
      traceCost es ≤ 2*(Fintype.card (Selector n K h)+(n+1))+4*bodyWidth n b h s+4 ∧
      (advance ps c).loaded t ∧ ∀ j : Reg, j ∉ ([36,37,38,58,60] : List Reg) → t j = r j := by
  intro ps
  let u' := Function.update r (58 : Reg) 0
  have reg : c.loaded u' := by simpa (config := {decide := true}) [u',Cursor.loaded,Function.update] using hc
  let ds := ps.map Position.digit
  let tail := result ds u' m
  have rt := program_run pub mac ds u' m
  have modes : ds.map Digit.mode = bodyModes b s u i owner := by
    simpa [ds,ps,List.map_map,Function.comp_def] using bodyModes_eq u i owner x z
  rw [modes] at rt
  obtain ⟨ready,mem,keep⟩ := result_image src ps c u' m reg input
  obtain ⟨trace,cost⟩ := result_trace ds u' m
  let k := selectorOrder n K h u
  let pre := List.replicate (dispatchTicks k i owner) (tick w)
  have head : TraceOK pre [] pre.length := by simp [pre,TraceOK,tick]
  have repCost (j : ℕ) : traceCost (List.replicate j (tick w)) = j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change 1+traceCost (List.replicate j (tick w)) = j+1
      omega
  have headcost : traceCost pre = dispatchTicks k i owner := repCost _
  have len : ds.length = bodyWidth n b h s := by simp [ds,ps,bodyPositions]
  refine ⟨tail.bank,pre++tail.trace,?_,?_,?_,ready,?_⟩
  · apply (dispatch_iff _ _ _ hc.2.2.2 fit).mpr
    refine ⟨k,i,owner,key,place,side,tail.trace,rfl,?_⟩
    have ht : tail.mem = image ps c.dest m := mem
    rw [← ht]
    simpa only [k,Equiv.symm_apply_apply] using rt
  · simpa [tail] using head.append trace
  · change VPVNP.RAMBuckets.cost _ _ ≤ _
    rw [VPVNP.RAMBuckets.cost_append]
    change traceCost pre + traceCost tail.trace ≤ _
    have h := dispatchTicks_le k i owner
    rw [headcost]
    dsimp only [tail]
    rw [len] at cost
    omega
  · intro j hj
    simp at hj
    simpa [u',Function.update,hj] using keep j (by simp [hj])

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPacketInverse
section
/-! # Recovering owned private choices from an actual packet return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM DiagonalResidueRAM Tally

variable {w n b h K s : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- At fixed, valid decoded keys the returning native traces are exactly the realizations of
the physical packet's fixed source modes. All operand loads and branches before the realization
are forced. -/
theorem scatterPacket_iff (u : Selector n K h) (i : Fin (n+1)) (owner : Bool)
    (r : Bank w) (m : Memory w) (one : r 59 = 1) (key : r 43 = word w (selectorOrder n K h u).val)
    (place : r 44 = word w (2^i.val)) (side : r 45 = wordBit w owner)
    (fit : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w)
    {es t mt} :
    Runs pub mac (scatterPacket n b h K s) r m es t mt ↔
      ∃ ds : List Digit, ds.map Digit.mode = bodyModes b s u i owner ∧
        let e := result ds (Function.update r (58 : Reg) 0) m
        es = List.replicate (dispatchTicks (selectorOrder n K h u) i owner) (tick w) ++ e.trace ∧
          t = e.bank ∧ mt = e.mem := by
  rw [scatterPacket,dispatch_iff _ _ _ one fit]
  let k := selectorOrder n K h u
  have keyfit (k' : Fin (Fintype.card (Selector n K h))) : k'.val < 2^w :=
    k'.isLt.trans ((le_max_left ..).trans_lt fit)
  have ifit (i' : Fin (n+1)) : 2^i'.val < 2^w :=
    (Nat.pow_le_pow_right (by decide : 1 ≤ 2) i'.isLt.le).trans_lt ((le_max_right ..).trans_lt fit)
  have ofit (bit : Bool) : bit.toNat < 2^w :=
    bit.toNat_le.trans_lt ((Nat.one_le_pow (n+1) 2 (by decide)).trans_lt ((le_max_right ..).trans_lt fit))
  constructor
  · rintro ⟨k',i',bit,hk,hi,hbit,fs,rfl,hr⟩
    have ek : k' = k := by
      apply Fin.ext
      simpa only [word_val _ _ (keyfit k'),word_val _ _ (keyfit k)] using congrArg Fin.val (hk.symm.trans (show r 43 = word w k.val from key))
    have ei : i' = i := by
      apply Fin.ext
      apply (Nat.pow_right_injective (by decide : 2 ≤ 2))
      simpa only [word_val _ _ (ifit i'),word_val _ _ (ifit i)] using congrArg Fin.val (hi.symm.trans place)
    have eo : bit = owner := by
      have val := congrArg Fin.val (hbit.symm.trans side)
      change (word w bit.toNat).val = (word w owner.toNat).val at val
      rw [word_val _ _ (ofit bit),word_val _ _ (ofit owner)] at val
      cases bit <;> cases owner <;> simp_all
    subst k'
    subst i'
    subst bit
    rw [show (selectorOrder n K h).symm k = u from Equiv.symm_apply_apply ..] at hr
    obtain ⟨ds,hm,htr,ht,hm'⟩ := program_run_inv _ hr
    exact ⟨ds,hm,congrArg (_++·) htr,ht,hm'⟩
  · rintro ⟨ds,hm,rfl,rfl,rfl⟩
    refine ⟨k,i,owner,key,place,side,_,rfl,?_⟩
    simpa only [k,Equiv.symm_apply_apply,hm] using
      program_run pub mac ds (Function.update r (58 : Reg) 0) m

/-- The entire native realization, including every chronological probe and local guess,
is unique for a prescribed stream of private bits. -/
theorem scatterPacket_unique {u : Selector n K h} {i : Fin (n+1)} {owner : Bool} {r : Bank w} {m : Memory w}
    (one : r 59 = 1) (key : r 43 = word w (selectorOrder n K h u).val)
    (place : r 44 = word w (2^i.val)) (side : r 45 = wordBit w owner)
    (fit : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w) {es fs t t' mt mt'}
    (run : Runs pub mac (scatterPacket n b h K s) r m es t mt)
    (run' : Runs pub mac (scatterPacket n b h K s) r m fs t' mt')
    (eq : es.flatMap TeamRAM.Event.choices = fs.flatMap TeamRAM.Event.choices) :
    es = fs ∧ t = t' ∧ mt = mt' := by
  obtain ⟨ds,hm,rfl,rfl,rfl⟩ := (scatterPacket_iff u i owner r m one key place side fit).mp run
  obtain ⟨xs,hx,rfl,rfl,rfl⟩ := (scatterPacket_iff u i owner r m one key place side fit).mp run'
  have hds := (result_trace ds (Function.update r (58 : Reg) 0) m).1.2.1
  have hxs := (result_trace xs (Function.update r (58 : Reg) 0) m).1.2.1
  simp only [List.flatMap_append,List.append_cancel_left_eq,hds,hxs] at eq
  obtain rfl := choices_injective (hm.trans hx.symm) eq
  exact ⟨rfl,rfl,rfl⟩

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPadding
section
/-! # Exact native check of all padding owned by the executing team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA VPVNP.BurstRAM HostScatter Finset

/-- A single owned endpoint stages the actual metadata and verifies its unused interval. -/
def endpoint (side : Bool) : Code :=
  .seq (ownerStep side) (.ifEq 33 29 (.seq (cacheStep side) bits) .nop)

/-- Complete finite instruction fragment from the published frame. -/
def verify : Code := .seq setup (forPairs endpoint)

/-- This fixed constant covers the two metadata stages, owner branch and bit-loop initialization. -/
def overhead := 64

/-- The physical time is linear in the number of candidate pairs plus actual assigned slots. -/
def Layout.budget (l : Layout) (m : ℕ → ℕ) :=
  setup.slots+2+l.count*(2*overhead+2)+bitCost*∑ i ∈ range l.count, (l.assigned m i false+l.assigned m i true)

private theorem keptReady {l : Layout} {a b : NatState} (h : l.Ready a) (keep : Kept a.reg b.reg) : l.Ready b := by
  unfold Layout.Ready at *
  repeat' apply And.intro
  all_goals exact (keep _ (by decide) (by decide)).trans (by tauto)

theorem branch {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {x y : Reg} {s : Bank w} {m : Memory w} {a b : Code} {cost ok post}
    (test : TestRun pub mac (if s x=s y then a else b) s m cost ok post) :
    TestRun pub mac (.ifEq x y a b) s m (1+cost) ok post := by
  constructor
  · intro good
    obtain ⟨es,t,mt,run,bound,after⟩ := test.complete good
    exact ⟨_,t,mt,Runs.ifEq run,Nat.add_le_add_left bound _,after⟩
  · intro es t mt run
    obtain ⟨_,_,ht⟩ := CellDispatch.eq_split run
    exact test.sound ht

def good (l : Layout) (before : ℕ → ℕ) (i : ℕ) (side : Bool) :=
  l.owner before i side = l.team → ∀ j < (l.fields before i side).width, before ((l.fields before i side).source j)=0

/-- Nonowned endpoints pay only the owner lookup. Owned endpoints read precisely
their own unused physical slots. All original RAM words survive each test. -/
theorem test_endpoint {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : Layout) {i : ℕ} (hi : i<l.count) (side : Bool) (s : Bank w) (m : Memory w)
    (fit : l.Fits w (readings m)) (ready : l.Ready (.ofWords s m)) (idx : (s 13).val=i) :
    TestRun pub mac (endpoint side) s m (overhead+bitCost*l.assigned (readings m) i side)
      (good l (readings m) i side) (fun z => l.Ready z ∧ z.reg 13=i ∧ z.mem=readings m) := by
  let owned := l.owner (readings m) i side = l.team
  let f := l.fields (readings m) i side
  let charge := if owned then (cacheStep side).slots+(2+f.width*bitCost) else 1
  have read := (run_ownerStep pub mac l hi side s m fit ready idx).asTest (by cases side <;> decide)
  apply (read.seq (cb := 1+charge) (ob := good l (readings m) i side) ?_).mono ?_ (by simp) (fun _ => id)
  · intro t mt h
    obtain ⟨rd,ix,who,mem⟩ := h
    have team : (t 29).val=l.team := by unfold Layout.Ready at rd; tauto
    change (t 33).val = l.owner (readings m) i side at who
    change readings mt = readings m at mem
    have actual : t 33=t 29 ↔ owned := by change _ ↔ _ = _; rw [Fin.ext_iff,who,team]
    apply branch
    by_cases yes : owned
    · rw [ite_eq_left (actual.mpr yes)]
      change TestRun _ _ _ _ _ (if owned then _ else _) _ _
      rw [ite_eq_left yes]
      have fit' : l.Fits w (readings mt) := mem.symm ▸ fit
      have load := (run_cacheStep pub mac l hi side t mt fit' rd ix).asTest (by cases side <;> decide)
      apply (load.seq (cb := 2+f.width*bitCost) (ob := ∀ j < f.width, readings m (f.source j)=0) ?_).mono le_rfl ?_ (fun _ => id)
      · intro u mu h
        obtain ⟨rd',ix',cached,same⟩ := h
        have fm : readings mu=readings m := same.trans mem
        rw [mem] at cached
        have cached' : f.Ready (.ofWords u mu) := cached
        have checked := run_bits pub mac f (fit.bits _ hi _ yes) u mu cached'
        refine checked.mono le_rfl (by rw [fm]) ?_
        rintro z ⟨keep,hmem⟩
        exact ⟨keptReady rd' keep,(keep 13 (by decide) (by decide)).trans ix',hmem.trans fm⟩
      · simp [good,f,show l.owner (readings m) i side = l.team from yes]
    · rw [ite_eq_right (fun h => yes (actual.mp h))]
      change TestRun _ _ _ _ _ (if owned then _ else _) _ _
      rw [ite_eq_right yes]
      have pass := ((Code.nop.runFixed pub mac t mt trivial).asTest (by decide))
      refine pass.mono le_rfl (by simp [good,show l.owner (readings m) i side ≠ l.team from yes]) ?_
      rintro z rfl
      exact ⟨rd,ix,mem⟩
  · by_cases yes : owned
    · simp only [charge,yes,ite_true,Layout.assigned,show l.owner (readings m) i side = l.team from yes,f]
      rw [Nat.mul_comm bitCost]
      cases side <;> change _ ≤ 64+_ <;> norm_num [ownerStep,cacheStep,Code.block,Code.slots] <;> omega
    · simp [charge,yes,Layout.assigned,show l.owner (readings m) i side ≠ l.team from yes]
      cases side <;> decide

/-- The complete instruction table accepts exactly when both ends of every owned
padding slot are zero, within the explicit candidate-and-assigned-slot time. -/
theorem test_verify {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (frame : ℕ) (atFrame : readings pub 0=frame)
    (header : HeaderFits w frame (readings m))
    (fit : (Layout.fromFrame frame (readings m)).Fits w (readings m)) :
    let l := Layout.fromFrame frame (readings m)
    TestRun pub mac verify s m (l.budget (readings m)) (l.Valid (readings m)) (fun z => z.mem=readings m) := by
  intro l
  let stable (z : NatState) := l.Ready z ∧ z.mem=readings m
  let costs i side := overhead+bitCost*l.assigned (readings m) i side
  have init := (run_setup pub mac s m frame atFrame header).asTest (by decide)
  apply (init.seq (cb := pairBudget l.count costs) (ob := l.Valid (readings m)) (Q := fun z => z.mem=readings m) ?_).mono ?_ (by simp) (fun _ => id)
  · intro t mt h
    refine (test_forPairs pub mac endpoint l.count costs (good l (readings m)) stable ?_ ?_ ?_ t mt h).mono le_rfl Iff.rfl (fun _ hz => hz.1.2)
    · intro z hz; exact ⟨hz.1.1,hz.1.2.1,hz.1.2.2.2.2.2.1⟩
    · intro z v hz; refine ⟨?_,hz.2⟩
      simpa (config := {decide := true}) [Layout.Ready] using hz.1
    · intro i hi side u mu h ix
      have mem := h.2
      change readings mu = readings m at mem
      have pass := test_endpoint pub mac l hi side u mu (mem.symm ▸ fit) h.1 ix
      rw [mem] at pass
      exact pass.mono le_rfl Iff.rfl (fun _ z => ⟨⟨z.1,z.2.2⟩,z.2.1⟩)
  · exact (Nat.add_le_add_left (pairBudget_le l.count overhead bitCost costs (l.assigned (readings m)) (fun _ _ _ => le_rfl)) _).trans_eq (by simp [Layout.budget,Nat.add_assoc])

/-- The verifier has no branching instructions that introduce choices or signed factors. -/
theorem verify_unsigned : verify.unsigned = true := by decide

/-- Its native rows have at most one complete return trace, including all guard events. -/
theorem verify_deterministic : verify.deterministic = true := by decide

/-- A complete successful physical scan has a unique positive trace. Every event
consumes the empty choice string. The returned memory is exactly its original image. -/
theorem verify_iff_unique {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (frame : ℕ) (atFrame : readings pub 0=frame)
    (header : HeaderFits w frame (readings m))
    (fit : (Layout.fromFrame frame (readings m)).Fits w (readings m)) :
    let l := Layout.fromFrame frame (readings m)
    l.Valid (readings m) ↔ ∃! es, ∃ t mt, Runs pub mac verify s m es t mt ∧
      traceCost es ≤ l.budget (readings m) ∧ readings mt = readings m ∧
      ∀ v ∈ es, v.choices = [] ∧ v.sign = .plus := by
  intro l
  have test := test_verify pub mac s m frame atFrame header fit
  constructor
  · intro good
    obtain ⟨es,t,mt,run,time,mem⟩ := test.complete good
    refine ⟨es,⟨t,mt,run,time,mem,?_⟩,?_⟩
    · exact run.unsigned_events verify_unsigned
    · rintro other ⟨u,mu,h,_,_,_⟩
      exact (h.unique_of_deterministic verify_deterministic run).1
  · rintro ⟨es,⟨t,mt,run,_,_,_⟩,_⟩
    exact (test.sound run).1

end Cube.Padding

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPaddingCost
section
/-! # Charging the actual native padding tests to the owned groups

Each checked suffix is contained in its bin's fixed capacity. At most two
endpoint traversals can charge the same padded slot to the same coordinate group.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open HostAddress Finset RoutingISA

variable {Team : Type*} {n d blocks b h K s : ℕ} {i : Fin (n+1)} {group : Fin d → Team}
  {number : Team ↪ ℕ} {t : Team} {l : Layout} {mem used : ℕ → ℕ}

/-- For a real team the sum of all native bit-loop lengths is bounded by twice
the raw group load assigned to that team, including pairs with colocated ends. -/
theorem TailHeader.assigned_le_raw (header : TailHeader i group number t l mem used blocks b h K s) :
    (∑ k ∈ range l.count, (l.assigned mem k false + l.assigned mem k true)) ≤
      2 * ∑ g : Fin d, if number (group g) = l.team then groupRaw (blocks*(h*b)) i g else 0 := by
  let P := Label (n+1) d × Label (n+1) d
  let key (p : P) := code p.1 * d^(n+1) + code p.2
  let S := blocks*(h*b)
  let charge (p : P) (g : Fin d) := if number (group g) = l.team ∧ (p.1 i = g ∨ p.2 i = g) then S else 0
  let eqv : P ≃ Fin l.count := ((finFunctionFinEquiv.prodCongr finFunctionFinEquiv).trans finProdFinEquiv).trans
    (finCongr (by simp [Layout.count,header.alphabet.1]))
  have value (p : P) : (eqv p).val = key p := by
    change code p.2 + d^(n+1)*code p.1 = code p.1*d^(n+1)+code p.2
    ac_rfl
  have endpoint_le (p : P) (side : Bool) : l.assigned mem (key p) side ≤ ∑ g, charge p g := by
    by_cases own : l.owner mem (key p) side = l.team
    · have cap : (l.fields mem (key p) side).width ≤ S := by
        simp [Layout.fields,Layout.stride,header.banks.1,header.banks.2.1,S]
      let g := if side then p.2 i else p.1 i
      have hs : number (group g) = l.team := (header.owner_eq p.1 p.2 side).symm.trans own
      have hit : p.1 i = g ∨ p.2 i = g := by cases side <;> simp [g]
      rw [Layout.assigned,ite_eq_left own]
      have one := Finset.single_le_sum (f := charge p) (fun g _ => Nat.zero_le _) (mem_univ g)
      exact cap.trans (by simpa only [charge,hs,hit,and_self,ite_true] using one)
    · simp [Layout.assigned,own]
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ p : P, (l.assigned mem (key p) false + l.assigned mem (key p) true) :=
      (Fintype.sum_equiv eqv _ _ (fun p => by rw [value])).symm
    _ ≤ ∑ p : P, 2 * ∑ g, charge p g := by
      apply sum_le_sum
      intro p _
      exact (Nat.add_le_add (endpoint_le p false) (endpoint_le p true)).trans_eq (two_mul _).symm
    _ = _ := by
      rw [← mul_sum,sum_comm]
      congr 1
      apply sum_congr rfl
      intro g _
      by_cases own : number (group g) = l.team
      · simp only [own,ite_true]
        rw [Fintype.sum_prod_type]
        simp [charge,own,groupRaw,S]
      · simp [charge,own]

/-- The complete native verification budget is linear in candidate pairs and the
physical raw load on this team. -/
theorem TailHeader.budget_le_raw (header : TailHeader i group number t l mem used blocks b h K s) :
    l.budget mem ≤ setup.slots+2+l.count*(2*overhead+2)+
      bitCost * (2 * ∑ g : Fin d, if number (group g) = l.team then groupRaw (blocks*(h*b)) i g else 0) :=
  Nat.add_le_add_left (Nat.mul_le_mul_left bitCost header.assigned_le_raw) _

end Cube.Padding

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPaddingFit
section
/-! # Word bounds for the true physical padding scan

The used-width cap and the two actual reserved bank extents bound every
executed address calculation. Packet divisors are needed only inside a
nonempty suffix.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open Physical Physical.Owned HostAddress HostScatter Tally VPVNP.MotifBase


variable {Team : Type*} {n d blocks b h K s w : ℕ} {i : Fin (n+1)} {group : Fin d → Team}
  {number : Team ↪ ℕ} {t : Team} {l : Layout} {mem used : ℕ → ℕ}

/-- Extents of the actual allocated arrays at word width w. -/
structure PhysicalRoom (l : Layout) (w n d blocks b h K s : ℕ) : Prop where
  /-- Unsigned terminal pair counter. -/
  pairs : l.count < 2^w
  /-- The entire common stride fits as one computed word. -/
  stride : blocks*(h*b) < 2^w
  /-- One owner word per alphabet symbol. -/
  owners : l.owners+d ≤ 2^w
  /-- One occupied width per product pair. -/
  widths : l.widths+l.count ≤ 2^w
  /-- Three packet-address fields per product pair. -/
  triples : l.triples+3*l.count ≤ 2^w
  /-- Full uniform singleton reservation. -/
  singles : l.singles+d^(n+1)*d^(n+1)*(blocks*(h*b)) ≤ 2^w
  /-- Full globally indexed packet reservation. -/
  packets : l.packets+(d*d)^(n+1)*2*blocks*bankWidth n b h K s ≤ 2^w

private theorem physical_address_lt (room : PhysicalRoom l w n d blocks b h K s)
    (u v : Label (n+1) d) (j : Fin (blocks*(h*b))) (side : Bool) :
    address d (n+1) blocks (h*b) l.packets (bankWidth n b h K s) (selectorWidth n K h)
      l.singles (code u) (code v) j.val side < 2^w := by
  rw [address_eq_split]
  cases e : splitSlot n d blocks (h*b) ((u,v),j) with
  | inr z =>
    have lim := Nat.mul_le_mul_right (blocks*(h*b)) (key_lt z.1.val.1 z.1.val.2)
    rw [Nat.succ_mul] at lim
    have jj := z.2.isLt
    have fit := room.singles
    simp only
    omega
  | inl z =>
    obtain ⟨p,x,k⟩ := z
    let sym := p.1.1 (0 : Fin (n+1))
    let trial := (packetRowEquiv 0 sym).symm ⟨p,rfl⟩
    have he : (packetRowEquiv 0 sym trial).val = p := congrArg Subtype.val (Equiv.apply_symm_apply ..)
    have hi := trialPacketIndex_lt 0 sym trial.val
    rw [trialPacketIndex_eq 0 sym trial,he] at hi
    have lim := Nat.mul_le_mul_right (bankWidth n b h K s) hi
    rw [Nat.succ_mul] at lim
    have slot := (demandOffset_range (K := K) (x,side) k).2
    have bound : demandOffset n b h K (x,side) k < bankWidth n b h K s := by unfold bankWidth; omega
    have fit := room.packets
    simp only
    omega

/-- Every actual native word and bit-source address fits, derived from the true
pair-directory readout, the occupied-width cap and the physical bank allocation. -/
theorem TailHeader.fits_of_room (header : TailHeader i group number t l mem used blocks b h K s)
    (hd : 0 < d) (room : PhysicalRoom l w n d blocks b h K s)
    (occupied : ∀ k < l.count, used k ≤ blocks*(h*b)) : l.Fits w mem := by
  have stride : l.stride = blocks*(h*b) := by simp [Layout.stride,header.banks.1,header.banks.2.1]
  have widths (k : ℕ) (hk : k < l.count) : mem (l.widths+k) ≤ l.stride := by
    rw [header.widths k hk,stride]
    exact occupied k hk
  refine ⟨header.alphabet.2.1 ▸ hd,header.alphabet.2.2 ▸ pow_pos hd _,header.alphabet.1 ▸ pow_pos hd _,
    room.pairs,stride ▸ room.stride,?_,?_,?_,widths,?_⟩
  · intro k _ side
    have modlt := Nat.mod_lt (l.label k side / l.place) (header.alphabet.2.1 ▸ hd : 0 < l.groups)
    exact (Nat.add_lt_add_left modlt _).trans_le (header.alphabet.2.1 ▸ room.owners)
  · intro k hk; exact (Nat.add_lt_add_left hk _).trans_le room.widths
  · intro k hk; have := room.triples; omega
  · intro k hk side _
    obtain ⟨u,v,rfl⟩ := key_surj (show k < d^(n+1)*d^(n+1) by simpa [Layout.count,header.alphabet.1] using hk)
    let key := code u*d^(n+1)+code v
    let f := l.fields mem key side
    have start : f.start = used key := header.widths key hk
    have width : f.width = blocks*(h*b)-used key := by
      simp [f,Layout.fields,header.widths key hk,stride]
    have cap := occupied key hk
    have src (j : ℕ) (hj : j < f.width) : f.source j < 2^w := by
      rw [width] at hj
      let ord : Fin (blocks*(h*b)) := ⟨used key+j,by omega⟩
      exact (header.source_eq u v side j).trans_lt (physical_address_lt room u v ord side)
    have bc : f.bc = h*b := header.banks.2.1
    have positive (hw : 0 < f.width) : 0 < f.bc := by
      rw [width] at hw; rw [bc]; by_contra! zero; simp [Nat.eq_zero_of_le_zero zero] at hw
    change f.Fits w
    refine ⟨?_,?_,fun _ => ?_,fun _ hw => positive hw,?_,?_,src⟩
    · rw [start,width]; have := room.stride; omega
    · change 0+f.width ≤ 2^w; rw [width]; have := room.stride; omega
    · change l.stride < 2^w; rw [stride]; exact room.stride
    · intro j hj packet
      have bound := src j hj
      rw [BitFields.source,ite_eq_right packet] at bound
      have pos : 0 < bankWidth n b h K s := by
        have q := (demandOffset_range (K := K) ((0 : Vertex n),false) (⟨0,bc ▸ positive (Nat.zero_lt_of_lt hj)⟩ : Fin (h*b))).2
        unfold bankWidth; omega
      have bw : f.bankWidth = bankWidth n b h K s := header.banks.2.2.1
      have le := Nat.le_mul_of_pos_right (f.first+(f.start+j)/f.bc) (bw ▸ pos : 0 < f.bankWidth)
      omega
    · intro packet hw
      have bound := src 0 hw
      rw [BitFields.source,ite_eq_right packet] at bound
      have le := Nat.le_mul_of_pos_right (2*f.vertex+f.side) (positive hw)
      omega

end Cube.Padding

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0310
section


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedSingleRowModel
section
/-! # Exact source cursors and memory of a physical singleton row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA Physical Physical.Owned VPVNP.BurstRAM DiagonalResidueRAM

/-- A row of singleton trials fixes one ordered symbol pair and visits all remaining label digits.
Each pair that shares a coordinate has its own interval of singleton bits. -/
structure SingleRowData (n d len : ℕ) where
  /-- Coordinate at which the two symbols are fixed. -/
  axis : Fin (n+1)
  /-- Source symbol at the grouping coordinate. -/
  left : Fin d
  /-- Destination symbol at the grouping coordinate. -/
  right : Fin d
  /-- Absolute start of the global singleton reservation. -/
  bank : ℕ
  /-- Next selector address at entry. Singleton visits leave this cursor in place. -/
  selector : ℕ
  /-- Next address in the shared crossing stream at entry. -/
  crossing : ℕ
  /-- Prescribed bits at actual ordered endpoint labels. -/
  value : Label (n+1) d × Label (n+1) d → Fin len → Bool

namespace SingleRowData

variable {n d len w : ℕ} (D : SingleRowData n d len)

/-- A candidate is active precisely when the reconstructed endpoint labels share a coordinate. -/
abbrev selected (t : Fin (singlePairTrials n d)) := singleTrialValid D.axis D.left D.right t

/-- Actual endpoint labels of a candidate. -/
def pair (t : Fin (singlePairTrials n d)) : Label (n+1) d × Label (n+1) d :=
  (singleOrderedPairs D.axis D.left D.right t).val

/-- Consecutive bits at one endpoint pair, in the native ordinal order. -/
def bits (t : Fin (singlePairTrials n d)) := List.ofFn (D.value (D.pair t))

/-- Source mode of each singleton slot is determined by group equality. -/
def positions (t : Fin (singlePairTrials n d)) :=
  singlePositions (decide (D.left = D.right)) (D.bits t)

/-- Label codes returned by the physical candidate preparation. -/
def codes (t : Fin (singlePairTrials n d)) : ℕ × ℕ :=
  ((finFunctionFinEquiv (D.pair t).1).val,(finFunctionFinEquiv (D.pair t).2).val)

/-- Address of this candidate's interval in the complete ordered label-pair reservation. -/
def address (t : Fin (singlePairTrials n d)) :=
  singleBase D.bank (d^(n+1)) len (D.codes t).1 (D.codes t).2

/-- Number of shared crossing words consumed at a selected pair. -/
def crossWords := if D.left = D.right then 0 else len

/-- Crossing cursor and full memory after the first `k` trials of this ordered symbol row. -/
def before (m : Memory w) : ℕ → ℕ × Memory w
  | 0 => (D.crossing,m)
  | k+1 =>
    let prev := before m k
    if ht : k < singlePairTrials n d then
      let t := (⟨k,ht⟩ : Fin (singlePairTrials n d))
      if D.selected t then (prev.1+D.crossWords,image (D.positions t) (D.address t) prev.2)
      else prev
    else prev

/-- The step at a selected row index advances the shared stream by its width and performs
the actual local or copied stores. -/
theorem before_visit (m : Memory w) (t : Fin (singlePairTrials n d)) (h : D.selected t) :
    D.before m (t.val+1) = ((D.before m t.val).1+D.crossWords,
      image (D.positions t) (D.address t) (D.before m t.val).2) := by
  simp only [before,t.isLt,dite_true,Fin.eta,h,ite_true]

/-- A rejected candidate performs no stores and consumes no crossing word. -/
theorem before_skip (m : Memory w) (t : Fin (singlePairTrials n d)) (h : ¬D.selected t) :
    D.before m (t.val+1) = D.before m t.val := by
  simp only [before,t.isLt,dite_true,Fin.eta,h,ite_false]

/-- Initial routed input and address separation for all selected families. -/
def PreparedRow (src : Set ℕ) (m : Memory w) : Prop :=
  ∀ t, D.selected t → Prepared src (D.positions t)
    ⟨D.selector,(D.before m t.val).1,D.address t⟩ m

/-- Every prefix of the native stores preserves the routed input and the frame data in
the source region, including prefixes ending at rejected digit trials. -/
theorem before_source {src : Set ℕ} (m : Memory w) (prepared : D.PreparedRow src m) (k : ℕ) :
    ∀ j ∈ src, (D.before m k).2 j = m j := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    intro j hj
    by_cases hk : k < singlePairTrials n d
    · let t : Fin (singlePairTrials n d) := ⟨k,hk⟩
      by_cases yes : D.selected t
      · rw [D.before_visit m t yes]
        have ready := prepared_congr _ _ _ _ ih (prepared t yes)
        exact (ready.image_source hj).trans (ih j hj)
      · rw [D.before_skip m t yes]
        exact ih j hj
    · simpa only [before,hk,dite_false] using ih j hj

/-- The two label codes, their paired key and the exclusive end of their interval fit in the
full label-square allocation. This covers zero-length singleton intervals too. -/
theorem fits {limit : ℕ} (t : Fin (singlePairTrials n d))
    (keys : d^(n+1)*d^(n+1) ≤ limit) (allocation : D.bank+d^(n+1)*d^(n+1)*len < limit) :
    (D.codes t).1 < limit ∧ (D.codes t).2 < limit ∧
      (D.codes t).1*d^(n+1)+(D.codes t).2 < limit ∧ D.address t+len < limit := by
  let A := d^(n+1)
  let a := finFunctionFinEquiv (D.pair t).1
  let b := finFunctionFinEquiv (D.pair t).2
  have pos : 0 < A := pow_pos (Nat.zero_lt_of_lt D.left.isLt) _
  have key : a.val*A+b.val < A*A := by
    have hh := (finProdFinEquiv (a,b)).isLt
    change b.val+A*a.val < A*A at hh
    simpa only [Nat.add_comm,Nat.mul_comm] using hh
  have scale : A ≤ A*A := Nat.le_mul_of_pos_right A pos
  have last : (a.val*A+b.val+1)*len ≤ A*A*len := Nat.mul_le_mul_right len key
  change a.val < limit ∧ b.val < limit ∧ a.val*A+b.val < limit ∧ D.bank+(a.val*A+b.val)*len+len < limit
  change D.bank + A*A*len < limit at allocation
  rw [Nat.add_mul,Nat.one_mul] at last
  exact ⟨a.isLt.trans_le (scale.trans keys),b.isLt.trans_le (scale.trans keys),key.trans_le keys,by omega⟩

end SingleRowData

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedScatterSingleRow
section
/-! # Actual native scatter through the full singleton-candidate row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.SingleRowData

open RoutingISA RoutingISA.Owned Physical Physical.Owned VPVNP.BurstRAM DiagonalResidueRAM Finset

variable {w n d len : ℕ} (D : SingleRowData n d len)

/-- Fixed ABI of the singleton-row loop on entry. -/
structure Entry (s : Bank w) : Prop where
  /-- Constant zero. -/
  zero : readings s 0 = 0
  /-- Unit word used by the trial counter. -/
  one : readings s 1 = 1
  /-- Symbol alphabet. -/
  radix : readings s 10 = d
  /-- Number of complete tails after fixing one coordinate. -/
  tails : readings s 11 = d^n
  /-- Place value of the grouping symbol. -/
  place : readings s 12 = d^D.axis.val
  /-- Ordered source symbol. -/
  left : readings s 14 = D.left.val
  /-- Ordered destination symbol. -/
  right : readings s 15 = D.right.val
  /-- Starting trial index. -/
  start : readings s 18 = 0
  /-- Number of ordered pair trials. -/
  bound : readings s 19 = singlePairTrials n d
  /-- Width of one singleton interval. -/
  width : readings s 21 = len
  /-- Routed selector cursor at row entry. -/
  selector : s 36 = word w D.selector
  /-- Routed crossing cursor at row entry. -/
  crossing : s 37 = word w D.crossing

/-- Physical state reached after the first `k` ordered label candidates. -/
structure At (initial : Bank w) (mem : Memory w) (k : ℕ) (s : Bank w) (m : Memory w) : Prop where
  /-- All persistent low registers survive except the actual trial counter. -/
  low : ∀ j : Reg, j.val < 24 → j ≠ 18 → s j = initial j
  /-- Word-sized trial cursor. -/
  trial : readings s 18 = k
  /-- The singleton scan consumes no selector words. -/
  selector : s 36 = word w D.selector
  /-- Crossing consumption of exactly the preceding selected off-diagonal intervals. -/
  crossing : s 37 = word w (D.before mem k).1
  /-- Exact sequence of writes from all prior accepted families. -/
  memory : m = (D.before mem k).2

private theorem bump {initial s : Bank w} {mem m : Memory w} {k : ℕ} (one : readings s 1 = 1)
    (trial : readings s 18 = k) (cap : k+1 < 2^w) (low : ∀ j : Reg, j.val < 24 → j ≠ 18 → s j = initial j)
    (sel : s 36 = word w D.selector) (cross : s 37 = word w (D.before mem (k+1)).1)
    (hm : m = (D.before mem (k+1)).2) : D.At initial mem (k+1) (bumpBank s 18) m := by
  have fits : (s 18).val + (s 1).val < 2^w := by
    change readings s 18 + readings s 1 < _
    rwa [trial,one]
  refine ⟨fun j hj hn => (Function.update_of_ne hn ..).trans (low j hj hn),?_,sel,cross,hm⟩
  change ((Function.update s 18 (s 18 + s 1)) 18).val = k+1
  rw [Function.update_self,Fin.val_add_eq_of_add_lt fits]
  exact congrArg₂ Nat.add trial one

/-- Private bits consumed by one family: all its singleton bits on the diagonal, none across
distinct groups. -/
def localBits (t : Fin (singlePairTrials n d)) :=
  ((D.positions t).map Position.digit).flatMap Digit.choices

/-- Whole native singleton-row scan. Rejected candidates consume no private bit. Every selected
pair scatters the prescribed bits at its real mixed-radix address, advancing the shared stream
only for distinct groups. The complete bound charges the bit loop only at selected pairs. -/
theorem scatterRow_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (src : Set ℕ)
    (initial : Bank w) (m₀ : Memory w) (entry : D.Entry initial)
    (prepared : D.PreparedRow src m₀) (frameZ : (pub 0).val+56 ∈ src) (frameBank : (pub 0).val+88 ∈ src)
    (zAt : readings m₀ ((pub 0).val+56) = d^(n+1)) (bankAt : readings m₀ ((pub 0).val+88) = D.bank)
    (frameFit : (pub 0).val+88 < 2^w) (keys : d^(n+1)*d^(n+1) ≤ 2^w)
    (allocation : D.bank+d^(n+1)*d^(n+1)*len < 2^w) :
    TraceRun pub mac (rowLoop (singleCandidate n) scatterSingle) initial m₀
      (rowChoices D.selected D.localBits)
      ((∑ t : Fin (singlePairTrials n d), (6*n+17+3 + if D.selected t then startSingle.slots+5*len+2 else 1))+1)
      (D.At initial m₀ (singlePairTrials n d)) := by
  let N := singlePairTrials n d
  let I := D.At initial m₀
  let P (t : Fin N) (r : Bank w) (m : Memory w) := I t.val r m ∧
    readings r 24 = (D.codes t).1 ∧ readings r 25 = (D.codes t).2 ∧
    readings r 40 = if D.selected t then 1 else 0
  have cap : N < 2^w := by
    change singlePairTrials n d < _
    rw [← entry.bound]
    exact (initial 19).isLt
  have regs k r m (hi : I k r m) : readings r 18 = k ∧ readings r 19 = N :=
    ⟨hi.trial,(congrArg Fin.val (hi.low 19 (by decide) (by decide))).trans entry.bound⟩
  have prepare (t : Fin N) r m (hi : I t.val r m) :
      TraceRun pub mac (singleCandidate n) r m [] (6*n+17) (P t) := by
    have low (j : Reg) (hj : j.val < 24) (hn : j ≠ 18) := congrArg Fin.val (hi.low j hj hn)
    obtain ⟨fitL,fitR,_,_⟩ := D.fits t keys allocation
    obtain ⟨es,y,my,run,cost,addrL,addrR,flag,keep,unchanged⟩ := singleCandidate_run pub mac r m D.axis D.left D.right t
      ((low 0 (by decide) (by decide)).trans entry.zero) ((low 1 (by decide) (by decide)).trans entry.one)
      ((low 10 (by decide) (by decide)).trans entry.radix) ((low 11 (by decide) (by decide)).trans entry.tails)
      ((low 12 (by decide) (by decide)).trans entry.place) ((low 14 (by decide) (by decide)).trans entry.left)
      ((low 15 (by decide) (by decide)).trans entry.right) hi.trial fitL fitR
    have frame := singleCandidate_frame n
    have events := run.unsigned_events frame.1
    refine ⟨es,y,my,run,⟨rfl,List.flatMap_eq_nil_iff.mpr (fun e he => (events e he).1),
      fun e he => (events e he).2⟩,cost,?_,addrL,addrR,flag⟩
    exact ⟨fun j hj hn => (Fin.ext (keep j hj)).trans (hi.low j hj hn),(keep 18 (by decide)).trans hi.trial,
      (run.keepsReg frame.2.1).trans hi.selector,(run.keepsReg frame.2.2).trans hi.crossing,
      (funext fun j => Fin.ext (congrFun unchanged j)).trans hi.memory⟩
  have flag t r m (hp : P t r m) : r 40 = r 1 ↔ D.selected t := by
    obtain ⟨hi,_,_,flag⟩ := hp
    have unit : readings r 1 = 1 := (congrArg Fin.val (hi.low 1 (by decide) (by decide))).trans entry.one
    rw [Fin.ext_iff]
    change readings r 40 = readings r 1 ↔ _
    by_cases h : D.selected t <;> simp [flag,unit,h]
  have visit (t : Fin N) (yes : D.selected t) r m (hp : P t r m) :
      TraceRun pub mac scatterSingle r m (D.localBits t) (startSingle.slots+5*len+2)
        (fun y my => I (t.val+1) (bumpBank y 18) my) := by
    obtain ⟨hi,left,right,_⟩ := hp
    have low (j : Reg) (hj : j.val < 24) (hn : j ≠ 18) := congrArg Fin.val (hi.low j hj hn)
    have same : decide (r 14 = r 15) = decide (D.left = D.right) := by
      rw [decide_eq_decide,Fin.ext_iff,Fin.ext_iff]
      change readings r 14 = readings r 15 ↔ _
      rw [show readings r 14 = D.left.val from (low 14 (by decide) (by decide)).trans entry.left,
        show readings r 15 = D.right.val from (low 15 (by decide) (by decide)).trans entry.right]
    have width : (D.bits t).length = len := List.length_ofFn
    have source (j : ℕ) (hj : j ∈ src) : m j = m₀ j :=
      (congrFun hi.memory j).trans (D.before_source m₀ prepared t.val j hj)
    have ready := prepared_congr _ _ _ _ source (prepared t yes)
    obtain ⟨_,_,keyFit,allocFit⟩ := D.fits t keys allocation
    have destFit : singleBase D.bank (d^(n+1)) (D.bits t).length (D.codes t).1 (D.codes t).2+(D.bits t).length < 2^w := by
      simpa only [width,address] using allocFit
    have input : Prepared src (singlePositions (decide (r 14 = r 15)) (D.bits t))
        ⟨D.selector,(D.before m₀ t.val).1,singleBase D.bank (d^(n+1)) (D.bits t).length (D.codes t).1 (D.codes t).2⟩ m := by
      simpa only [same,width,positions,address] using ready
    obtain ⟨y,es,run,trace,cost,cursor,stable⟩ := scatterSingle_run pub mac src (D.bits t) D.bank (d^(n+1))
      (D.codes t).1 (D.codes t).2 D.selector (D.before m₀ t.val).1 r m left right
      ((low 21 (by decide) (by decide)).trans (entry.width.trans width.symm)) hi.selector hi.crossing
      ((congrArg Fin.val (source _ frameZ)).trans zAt) ((congrArg Fin.val (source _ frameBank)).trans bankAt)
      frameFit keyFit destFit input
    have keep (j : Reg) (hj : j.val < 24) : y j = r j :=
      stable j ((by decide : ∀ j : Reg, j.val < 24 → j ∉ ([36,37,38,55,56,57,59,60,62,63] : List Reg)) j hj)
    rw [single_advance,same,width] at cursor
    refine ⟨es,y,_,run,by simpa only [localBits,positions,same] using trace,by simpa only [width] using cost,?_⟩
    apply D.bump ((congrArg Fin.val (keep 1 (by decide))).trans ((low 1 (by decide) (by decide)).trans entry.one))
      ((congrArg Fin.val (keep 18 (by decide))).trans hi.trial) (Nat.succ_le_of_lt t.isLt |>.trans_lt cap)
      (fun j hj hn => (keep j hj).trans (hi.low j hj hn)) cursor.1
    · rw [D.before_visit m₀ t yes]
      simpa only [crossWords,decide_eq_true_eq] using cursor.2.1
    · rw [D.before_visit m₀ t yes]
      simp only [same,width,positions,address,hi.memory]
  have skip (t : Fin N) (no : ¬D.selected t) r m (hp : P t r m) : I (t.val+1) (bumpBank r 18) m := by
    have hi := hp.1
    apply D.bump ((congrArg Fin.val (hi.low 1 (by decide) (by decide))).trans entry.one) hi.trial
      (Nat.succ_le_of_lt t.isLt |>.trans_lt cap) hi.low hi.selector
    · simpa only [D.before_skip m₀ t no] using hi.crossing
    · simpa only [D.before_skip m₀ t no] using hi.memory
  exact traceRow_run (singleCandidate n) scatterSingle (6*n+17) D.selected D.localBits
    (fun _ => startSingle.slots+5*len+2) I P regs prepare flag visit skip initial m₀
    ⟨fun _ _ _ => rfl,entry.start,entry.selector,entry.crossing,rfl⟩

end Cube.Scatter.SingleRowData

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterSingletonReadback
section
/-! # Reading back the singleton banks after an owned row scatter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.SingleRowData

open Physical Physical.Owned RoutingISA VPVNP.BurstRAM DiagonalResidueRAM

open scoped Classical

variable {n d len w : ℕ} (D : SingleRowData n d len)

private abbrev Pair (n d : ℕ) := Label (n+1) d × Label (n+1) d

private def key {n d : ℕ} (p : Pair n d) :=
  (finFunctionFinEquiv p.1).val*d^(n+1)+(finFunctionFinEquiv p.2).val

private theorem key_val {n d : ℕ} (p : Pair n d) :
    key p = (finProdFinEquiv (finFunctionFinEquiv p.1,finFunctionFinEquiv p.2)).val := by
  dsimp [key,finProdFinEquiv]
  ac_rfl

private theorem key_inj {n d : ℕ} : Function.Injective (key (n := n) (d := d)) := by
  intro p q he
  rw [key_val,key_val] at he
  have h := finProdFinEquiv.injective (Fin.ext he)
  exact Prod.ext (finFunctionFinEquiv.injective (congrArg Prod.fst h))
    (finFunctionFinEquiv.injective (congrArg Prod.snd h))

/-- Native word address of a particular bit in the singleton bank of an ordered pair of labels. -/
def slotAddress (p : Label (n+1) d × Label (n+1) d) (j : Fin len) : ℕ :=
  singleBase D.bank (d^(n+1)) len (finFunctionFinEquiv p.1).val (finFunctionFinEquiv p.2).val+j.val

private theorem positions_len (t : Fin (singlePairTrials n d)) : (D.positions t).length = len := by
  simp [positions,singlePositions,bits]

private theorem one_slot (m : Memory w) (t : Fin (singlePairTrials n d)) (j : Fin len) :
    image (D.positions t) (D.address t) m (D.slotAddress (D.pair t) j) =
      wordBit w (D.value (D.pair t) j) := by
  let k : Fin (D.positions t).length := ⟨j.val,(D.positions_len t).symm ▸ j.isLt⟩
  apply image_at _ _ _ k
  by_cases same : D.left = D.right <;>
    simp [k,positions,singlePositions,bits,same,Position.value]

private theorem other_slot (t : Fin (singlePairTrials n d)) (p : Pair n d) (j : Fin len)
    (ne : D.pair t ≠ p) :
    D.slotAddress p j < D.address t ∨ D.address t+(D.positions t).length ≤ D.slotAddress p j := by
  rw [D.positions_len]
  change D.bank+key p*len+j.val < D.bank+key (D.pair t)*len ∨
    D.bank+key (D.pair t)*len+len ≤ D.bank+key p*len+j.val
  rcases lt_or_gt_of_ne (key_inj.ne ne) with h | h
  · have le := Nat.mul_le_mul_right len h
    rw [Nat.succ_mul] at le
    omega
  · have le := Nat.mul_le_mul_right len h
    rw [Nat.succ_mul] at le
    have := j.isLt
    omega

private def visited (k : ℕ) (p : Pair n d) : Prop :=
  ∃ t : Fin (singlePairTrials n d), t.val < k ∧ D.selected t ∧ D.pair t = p

private theorem visited_next (t : Fin (singlePairTrials n d)) (p : Pair n d) :
    D.visited (t.val+1) p ↔ D.visited t.val p ∨ (D.selected t ∧ D.pair t = p) := by
  constructor
  · rintro ⟨u,hu,hs,he⟩
    by_cases eq : u = t
    · subst u; exact Or.inr ⟨hs,he⟩
    · exact Or.inl ⟨u,by have := Fin.val_ne_of_ne eq; omega,hs,he⟩
  · rintro (⟨u,hu,hs,he⟩|⟨hs,he⟩)
    · exact ⟨u,by omega,hs,he⟩
    · exact ⟨t,Nat.lt_succ_self _,hs,he⟩

private theorem prefix_slot (m : Memory w) (k : ℕ) (hk : k ≤ singlePairTrials n d)
    (p : Pair n d) (j : Fin len) :
    (D.before m k).2 (D.slotAddress p j) = if D.visited k p then wordBit w (D.value p j)
      else m (D.slotAddress p j) := by
  classical
  induction k with
  | zero => simp [before,visited]
  | succ k ih =>
    let t : Fin (singlePairTrials n d) := ⟨k,hk⟩
    change (D.before m (t.val+1)).2 _ = if D.visited (t.val+1) p then _ else _
    rw [D.visited_next]
    by_cases selected : D.selected t
    · rw [D.before_visit m t selected]
      by_cases same : D.pair t = p
      · subst p
        simpa only [selected,and_self,eq_self,true_and,or_true,ite_true] using D.one_slot (D.before m k).2 t j
      · dsimp only
        rw [image_outside _ _ _ (D.other_slot t p j same)]
        simpa only [same,and_false,or_false] using ih (by omega)
    · rw [D.before_skip m t selected]
      simpa only [selected,false_and,or_false] using ih (by omega)

/-- Every actual singleton whose two grouping symbols agree with this ordered row
has its prescribed word in the final bank, whether routed or locally guessed. -/
theorem final_slot {blocks width : ℕ} (D : SingleRowData n d (blocks*width)) (m : Memory w)
    (z : SingleSlot n d blocks width) (left : z.1.val.1 D.axis = D.left) (right : z.1.val.2 D.axis = D.right) :
    (D.before m (singlePairTrials n d)).2 (D.slotAddress z.1.val z.2) = wordBit w (D.value z.1.val z.2) := by
  let e := singleOrderedPairs D.axis D.left D.right
  let p : {p : Pair n d // p.1 D.axis = D.left ∧ p.2 D.axis = D.right} := ⟨z.1.val,left,right⟩
  let t := e.symm p
  have he : D.pair t = z.1.val := congrArg Subtype.val (e.apply_symm_apply p)
  have yes : D.selected t := by
    change ¬∀ i, (D.pair t).1 i ≠ (D.pair t).2 i
    rw [he]
    exact z.1.property
  rw [D.prefix_slot m _ le_rfl,ite_eq_left ⟨t,t.isLt,yes,he⟩]

/-- Another oriented grouping row leaves this singleton word exactly as it was. -/
theorem final_unrelated (m : Memory w) (p : Label (n+1) d × Label (n+1) d) (j : Fin len)
    (other : ¬(p.1 D.axis = D.left ∧ p.2 D.axis = D.right)) :
    (D.before m (singlePairTrials n d)).2 (D.slotAddress p j) = m (D.slotAddress p j) := by
  rw [D.prefix_slot m _ le_rfl,ite_eq_right]
  rintro ⟨t,_,_,rfl⟩
  exact other ((singleOrderedPairs D.axis D.left D.right t).property)

/-- Any already correct word survives another row scan, including a rescan of the same row. -/
theorem final_preserves_correct (m : Memory w) (p : Label (n+1) d × Label (n+1) d) (j : Fin len)
    (correct : m (D.slotAddress p j) = wordBit w (D.value p j)) :
    (D.before m (singlePairTrials n d)).2 (D.slotAddress p j) = wordBit w (D.value p j) := by
  rw [D.prefix_slot m _ le_rfl,correct]
  simp

/-- Every address outside the global ordered-pair singleton reservation retains
its original word, throughout the row and at the final memory. -/
theorem final_outside (m : Memory w) (k a : ℕ)
    (outside : a < D.bank ∨ D.bank+d^(n+1)*d^(n+1)*len ≤ a) : (D.before m k).2 a = m a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hk : k < singlePairTrials n d
    · let t : Fin (singlePairTrials n d) := ⟨k,hk⟩
      by_cases yes : D.selected t
      · rw [D.before_visit m t yes]
        apply (image_outside _ _ _ ?_).trans ih
        rw [D.positions_len]
        change a < D.bank + key (D.pair t)*len ∨ D.bank + key (D.pair t)*len + len ≤ a
        have hk' : key (D.pair t) < d^(n+1)*d^(n+1) := by
          rw [key_val]
          exact Fin.isLt _
        have lim := Nat.mul_le_mul_right len hk'
        rw [Nat.succ_mul] at lim
        omega
      · rw [D.before_skip m t yes]; exact ih
    · simpa only [before,hk,dite_false] using ih

end Cube.Scatter.SingleRowData

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedStageFrame
section
/-! # Transfer of the outer pair-loop state across an addressed scatter stage -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open VPVNP.BurstRAM DiagonalResidueRAM Owned

/-- Fixed control registers retained by every complete side of a pair, including
the two outer-loop registers and the growing vertex directory cursor. -/
abbrev Control (j : Reg) : Prop := j ∈ ([0,1,3,4,7,14,15,22,23] : List Reg)

/-- Word equality of all outer control registers. -/
def Keeps {w : ℕ} (u v : Bank w) : Prop := ∀ j, Control j → v j = u j

/-- Inputs whose actual addresses must remain resident between row stages. -/
structure Protected (l : OwnedRowSetup.Layout) (n frame : ℕ) (src : Set ℕ) : Prop where
  /-- Only the five primary scalar words actually loaded by the adapter. -/
  fields : ∀ j ∈ [59,60,61,62,63], frame+j ∈ src
  /-- The block count and packet-bank pointer of the secondary header. -/
  secondary : l.header+7 ∈ src ∧ l.header+8 ∈ src
  /-- Power entries for all possible chosen axes. -/
  powers : ∀ j ≤ n, l.power+j ∈ src

/-- The frame addresses remain loaded after any scatter retaining the protected words. -/
theorem Protected.loaded {w n : ℕ} {l : OwnedRowSetup.Layout} {pub : Arg → Word w} {src : Set ℕ}
    (protect : Protected l n (pub 0).val src) {m mu : Memory w}
    (h : l.Loaded n (readings pub) (readings m)) (keep : ∀ j ∈ src, mu j = m j) :
    l.Loaded n (readings pub) (readings mu) := by
  have field (j : ℕ) (hj : j ∈ [59,60,61,62,63]) :
      frameField (readings pub) (readings mu) j = frameField (readings pub) (readings m) j :=
    congrArg Fin.val (keep _ (protect.fields j hj))
  exact ⟨(field 59 (by decide)).trans h.d,(field 60 (by decide)).trans h.axes,
    (field 61 (by decide)).trans h.bc,(field 62 (by decide)).trans h.power,
    (field 63 (by decide)).trans h.header,(congrArg Fin.val (keep _ protect.secondary.1)).trans h.blocks,
    (congrArg Fin.val (keep _ protect.secondary.2)).trans h.bank,fun j hj =>
      (congrArg Fin.val (keep _ (protect.powers j hj))).trans (h.powers j hj)⟩

/-- Symbol and grouping inputs left by the outer pair scan. -/
structure Entry {w n d : ℕ} (i : Fin (n+1)) (a b : Fin d) (r : Bank w) : Prop where
  /-- Zero word. -/
  zero : readings r 0 = 0
  /-- Unit word. -/
  one : readings r 1 = 1
  /-- Selected grouping coordinate. -/
  axis : readings r 4 = i.val
  /-- First symbol in this pass. -/
  left : readings r 14 = a.val
  /-- Second symbol in this pass. -/
  right : readings r 15 = b.val

/-- Restore the entry state from the actual persistent control words. -/
theorem Entry.keep {w n d : ℕ} {i : Fin (n+1)} {a b : Fin d} {r t : Bank w}
    (h : Entry i a b r) (keep : Keeps r t) : Entry i a b t :=
  ⟨(congrArg Fin.val (keep 0 (by decide))).trans h.zero,(congrArg Fin.val (keep 1 (by decide))).trans h.one,
    (congrArg Fin.val (keep 4 (by decide))).trans h.axis,(congrArg Fin.val (keep 14 (by decide))).trans h.left,
    (congrArg Fin.val (keep 15 (by decide))).trans h.right⟩

/-- Preserve the external control words through both a setup and a full native scatter loop. -/
theorem keeps_setup_loop {w : ℕ} {r u t : Bank w}
    (first : ∀ j, OwnedRowSetup.Held j → readings u j = readings r j)
    (second : ∀ j : Reg, j.val < 24 → j ≠ 18 → t j = u j) : Keeps r t := by
  intro j hj
  have props := (by decide : ∀ j : Reg, Control j → j.val < 24 ∧ j ≠ 18 ∧ OwnedRowSetup.Held j) j hj
  exact (second j props.1 props.2.1).trans (Fin.ext (first j props.2.2))

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedSingleStage
section
/-! # One complete oriented singleton stage with its actual frame setup -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open VPVNP.BurstRAM DiagonalResidueRAM Cube.Scatter Owned Cube.Physical.Owned

/-- Addressed setup followed by the entire owned singleton pass. -/
def singleStage (n : ℕ) : Code := .seq OwnedRowSetup.single (rowLoop (singleCandidate n) scatterSingle)

/-- All private choices, memory and routed cursors of one oriented pass, as
returned from its actual scalar frame and current outer-loop control registers. -/
theorem singleStage_run {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : OwnedRowSetup.Layout) (D : SingleRowData n l.d (l.blocks*l.bc)) (src : Set ℕ)
    (r : Bank w) (m : Memory w) (entry : Entry D.axis D.left D.right r)
    (sel : r 36 = word w D.selector) (cross : r 37 = word w D.crossing)
    (loaded : l.Loaded n (readings pub) (readings m)) (fit : l.Fits w n (readings pub 0))
    (prepared : D.PreparedRow src m) (frameZ : (pub 0).val+56 ∈ src) (frameBank : (pub 0).val+88 ∈ src)
    (zAt : readings m ((pub 0).val+56) = l.d^(n+1)) (bankAt : readings m ((pub 0).val+88) = D.bank)
    (frameFit : (pub 0).val+88 < 2^w) (keys : l.d^(n+1)*l.d^(n+1) ≤ 2^w)
    (allocation : D.bank+l.d^(n+1)*l.d^(n+1)*(l.blocks*l.bc) < 2^w) :
    TraceRun pub mac (singleStage n) r m (rowChoices D.selected D.localBits)
      (OwnedRowSetup.single.slots +
        ((∑ t : Fin (singlePairTrials n l.d), (6*n+20+if D.selected t then startSingle.slots+5*(l.blocks*l.bc)+2 else 1))+1))
      (fun t mt => Keeps r t ∧ t 36 = word w D.selector ∧ t 37 = word w (D.before m (singlePairTrials n l.d)).1 ∧
        mt = (D.before m (singlePairTrials n l.d)).2) := by
  have first := traceRun_unsigned (OwnedRowSetup.single_run pub mac r m l D.axis D.left D.right
    loaded fit entry.zero entry.one entry.axis entry.left entry.right) (by decide)
  let post (t : Bank w) (mt : Memory w) := Keeps r t ∧ t 36 = word w D.selector ∧
    t 37 = word w (D.before m (singlePairTrials n l.d)).1 ∧ mt = (D.before m (singlePairTrials n l.d)).2
  have run := first.seq (Q := post) (fun u mu h => by
    obtain ⟨⟨r0,r1,r10,r11,r12,r14,r15,r18,r19⟩,_,r21,hold,hm⟩ := h
    have eqmem : mu = m := funext fun j => Fin.ext (congrFun hm j)
    subst mu
    have en : D.Entry u := ⟨r0,r1,r10,r11,r12,r14,r15,r18,r19,r21,
      (Fin.ext (hold 36 (by decide))).trans sel,(Fin.ext (hold 37 (by decide))).trans cross⟩
    apply (D.scatterRow_run pub mac src u m en prepared frameZ frameBank zAt bankAt frameFit keys allocation).mono le_rfl
    intro t mt h
    exact ⟨keeps_setup_loop hold h.low,h.selector,h.crossing,h.memory⟩)
  simpa only [singleStage,post,List.nil_append,show 6*n+17+3 = 6*n+20 by omega] using run

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedDoubleStage
section
/-! # Both oriented singleton scatters on an unordered group row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open VPVNP.BurstRAM DiagonalResidueRAM Cube.Scatter Owned Cube.Physical.Owned

/-- Reverse the symbol registers for the second pass and restore them before returning to the
outer pair loop. -/
def doubleStage (n : ℕ) : Code := .seq (singleStage n) (.seq OwnedRowSetup.swap (.seq (singleStage n) OwnedRowSetup.swap))

/-- Tick allowance of one fully addressed singleton scatter stage. -/
def singleStageCost {n d len : ℕ} (D : SingleRowData n d len) :=
  OwnedRowSetup.single.slots +
    ((∑ t : Fin (singlePairTrials n d), (6*n+20+if D.selected t then startSingle.slots+5*len+2 else 1))+1)

structure Reversed {w : ℕ} (r t : Bank w) : Prop where
  left : t 14 = r 15
  right : t 15 = r 14
  keep : ∀ j : Reg, j ≠ 14 → j ≠ 15 → j ≠ 54 → t j = r j

theorem swapTrace {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (r : Bank w) (m : Memory w) :
    TraceRun pub mac OwnedRowSetup.swap r m [] 3 (fun t mt => Reversed r t ∧ mt = m) := by
  apply (traceRun_unsigned (OwnedRowSetup.swap_run pub mac r m) (by decide)).mono le_rfl
  rintro t mt ⟨a,b,kept,mem⟩
  exact ⟨⟨Fin.ext a,Fin.ext b,fun j h1 h2 h3 => Fin.ext (kept j h1 h2 h3)⟩,
    funext fun j => Fin.ext (congrFun mem j)⟩

theorem reverseEntry {w n d : ℕ} {i : Fin (n+1)} {a b : Fin d} {r t : Bank w}
    (entry : Entry i a b r) (rev : Reversed r t) : Entry i b a t :=
  ⟨(congrArg Fin.val (rev.keep 0 (by decide) (by decide) (by decide))).trans entry.zero,
    (congrArg Fin.val (rev.keep 1 (by decide) (by decide) (by decide))).trans entry.one,
    (congrArg Fin.val (rev.keep 4 (by decide) (by decide) (by decide))).trans entry.axis,
    (congrArg Fin.val rev.left).trans entry.right,(congrArg Fin.val rev.right).trans entry.left⟩

theorem reverse_twice {w : ℕ} {r a b c t : Bank w}
    (first : Keeps r a) (swapA : Reversed a b) (second : Keeps b c) (swapB : Reversed c t) : Keeps r t := by
  intro j hj
  by_cases left : j = 14
  · subst j
    exact swapB.left.trans ((second 15 (by decide)).trans (swapA.right.trans (first 14 (by decide))))
  by_cases right : j = 15
  · subst j
    exact swapB.right.trans ((second 14 (by decide)).trans (swapA.left.trans (first 15 (by decide))))
  have scratch : j ≠ 54 := (by decide : ∀ j : Reg, Control j → j ≠ 54) j hj
  exact (swapB.keep j left right scratch).trans
    ((second j hj).trans ((swapA.keep j left right scratch).trans (first j hj)))

/-- Both orientations of one group-pair row, starting from its real frame and current physical
memory. The shared cursors pass directly from one stage to the next, all caller control words
are restored, and the ending memory is the two successive native scatter images. -/
theorem doubleStage_run {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : OwnedRowSetup.Layout) (first second : SingleRowData n l.d (l.blocks*l.bc)) (src : Set ℕ)
    (r : Bank w) (m : Memory w) (entry : Entry first.axis first.left first.right r)
    (axis : second.axis = first.axis) (left : second.left = first.right) (right : second.right = first.left)
    (sameBank : second.bank = first.bank) (sameSel : second.selector = first.selector)
    (nextCross : second.crossing = (first.before m (singlePairTrials n l.d)).1)
    (sel : r 36 = word w first.selector) (cross : r 37 = word w first.crossing)
    (loaded : l.Loaded n (readings pub) (readings m)) (fit : l.Fits w n (readings pub 0))
    (protect : Protected l n (pub 0).val src)
    (preparedA : first.PreparedRow src m) (preparedB : second.PreparedRow src (first.before m (singlePairTrials n l.d)).2)
    (frameZ : (pub 0).val+56 ∈ src) (frameBank : (pub 0).val+88 ∈ src)
    (zAt : readings m ((pub 0).val+56) = l.d^(n+1)) (bankAt : readings m ((pub 0).val+88) = first.bank)
    (frameFit : (pub 0).val+88 < 2^w) (keys : l.d^(n+1)*l.d^(n+1) ≤ 2^w)
    (allocation : first.bank+l.d^(n+1)*l.d^(n+1)*(l.blocks*l.bc) < 2^w) :
    let endA := first.before m (singlePairTrials n l.d)
    let endB := second.before endA.2 (singlePairTrials n l.d)
    TraceRun pub mac (doubleStage n) r m
      (rowChoices first.selected first.localBits ++ rowChoices second.selected second.localBits)
      (singleStageCost first + (3 + (singleStageCost second + 3)))
      (fun t mt => Keeps r t ∧ t 36 = word w first.selector ∧ t 37 = word w endB.1 ∧ mt = endB.2) := by
  intro endA endB
  let Q (t : Bank w) (mt : Memory w) := Keeps r t ∧ t 36 = word w first.selector ∧ t 37 = word w endB.1 ∧ mt = endB.2
  have source (j : ℕ) (hj : j ∈ src) : endA.2 j = m j := first.before_source m preparedA _ j hj
  have loadB := protect.loaded loaded source
  have zB := (congrArg Fin.val (source _ frameZ)).trans zAt
  have bankB := (congrArg Fin.val (source _ frameBank)).trans (bankAt.trans sameBank.symm)
  have allocB : second.bank+l.d^(n+1)*l.d^(n+1)*(l.blocks*l.bc) < 2^w := sameBank ▸ allocation
  have initial := singleStage_run pub mac l first src r m entry sel cross loaded fit preparedA frameZ frameBank
    zAt bankAt frameFit keys allocation
  have all := initial.seq (Q := Q) (cs := rowChoices second.selected second.localBits)
    (k := 3+(singleStageCost second+3)) (fun a ma ha => by
      obtain ⟨keepA,asel,across,memA⟩ := ha
      subst ma
      apply (swapTrace pub mac a endA.2).seq (cs := rowChoices second.selected second.localBits)
        (k := singleStageCost second+3)
      rintro b mb ⟨swA,rfl⟩
      have en : Entry second.axis second.left second.right b := by
        rw [axis,left,right]
        exact reverseEntry (entry.keep keepA) swA
      have bsel := (swA.keep 36 (by decide) (by decide) (by decide)).trans (asel.trans (congrArg (word w) sameSel.symm))
      have bcross := (swA.keep 37 (by decide) (by decide) (by decide)).trans (across.trans (congrArg (word w) nextCross.symm))
      have visitB := singleStage_run pub mac l second src b endA.2 en bsel bcross loadB fit preparedB frameZ frameBank
        zB bankB frameFit keys allocB
      have finish := visitB.seq (Q := Q) (cs := []) (k := 3) (fun c mc hc => by
        obtain ⟨keepB,csel,ccross,memB⟩ := hc
        apply (swapTrace pub mac c mc).mono le_rfl
        rintro t mt ⟨swB,rfl⟩
        exact ⟨reverse_twice keepA swA keepB swB,
          (swB.keep 36 (by decide) (by decide) (by decide)).trans (csel.trans (congrArg (word w) sameSel)),
          (swB.keep 37 (by decide) (by decide) (by decide)).trans ccross,memB⟩)
      simpa only [singleStageCost,List.append_nil] using finish)
  exact all

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAPacketTally
section
/-! # Native packet callback for the owned symbol-row scan

The stable register 8 points at eight metadata words. They specify the selector
bit width and number of terms, edge radix, row base, dimension, digit-scratch
base, slot count and edge width. The packet base in register 24 comes from the
owned candidate iterator. Only the row and the digit scratch can change in memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.PacketTally

open RoutingISA VPVNP.BurstRAM Cube.Physical Cube.Tally
open scoped Classical

/-- The declared metadata agrees with the chosen physical cube instance. -/
structure Header (mem : ℕ → ℕ) (addr n K h row scratch s : ℕ) : Prop where
  /-- Bits per selector prefix. -/
  bits : mem (addr+0) = selectorWidth n K h
  /-- Number of valid mixed-radix selector ordinals. -/
  terms : mem (addr+1) = Fintype.card (Selector n K h)
  /-- Radix of the ordered edge tuple. -/
  radix : mem (addr+2) = Fintype.card (Edge (n+1))
  /-- Beginning of the current physical pair row. -/
  rowBase : mem (addr+3) = row
  /-- Number of candidate cut directions. -/
  dimension : mem (addr+4) = n+1
  /-- Temporary array for the decoded edge ordinals. -/
  digits : mem (addr+5) = scratch
  /-- Number of edge slots in the selector. -/
  count : mem (addr+6) = h
  /-- Width assigned to each selected edge. -/
  edgeWidth : mem (addr+7) = s

/-- Read an offset of the metadata relative to register 8. -/
def loadField (dst : Reg) (offset : Word 8) : RoutingISA.Code := .block [
  .constant 62 offset, .binary .add 62 8 62, .load dst 62]

/-- Install the selector reader and the accumulator's actual input registers. -/
def setup : RoutingISA.Code := .block [loadField 41 0,loadField 42 1,loadField 44 2,loadField 45 3,
  loadField 46 4,loadField 47 5,loadField 48 6,loadField 49 7]

/-- Read and validate a packet's genuine selector and add its edge contributions. -/
def callback : RoutingISA.Code := .seq setup (.seq SelectorRead.reader RowAccum.packetFromSelector)

/-- Slot and loop allowance for one accepted packet callback. -/
def cost (n K h : ℕ) := setup.slots + (SelectorRead.init.slots+
  selectorWidth n K h*(SelectorRead.step.slots+1)+1+(requireLt 43 42).slots + (15*h+7))

private theorem fieldSafe {w : ℕ} (dst : Reg) (f : Word 8) (p : Arg → ℕ) (m : ℕ → ℕ)
    (reg : Reg → ℕ) (addr : reg 8+f.val < 2^w) :
    (loadField dst f).safeReadOnly w p m reg := by
  simp (config := {decide := true}) [loadField,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits,addr]
  omega

private theorem fieldValue (dst : Reg) (f : Word 8) (p : Arg → ℕ) (m : ℕ → ℕ) (reg : Reg → ℕ) :
    (loadField dst f).evalNat p m reg =
      Function.update (Function.update reg 62 (reg 8+f.val)) dst (m (reg 8+f.val)) := by
  simp (config := {decide := true}) [loadField,Code.block,Code.evalNat,addressOp]

structure Inputs (r : Reg → ℕ) (n K h row scratch s : ℕ) : Prop where
  width : r 41 = selectorWidth n K h
  terms : r 42 = Fintype.card (Selector n K h)
  radix : r 44 = Fintype.card (Edge (n+1))
  rowBase : r 45 = row
  dimension : r 46 = n+1
  digits : r 47 = scratch
  count : r 48 = h
  edgeWidth : r 49 = s

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem setup_run (r : Bank w) (m : Memory w) (n K h row scratch s : ℕ)
    (head : Header (readings m) (readings r 8) n K h row scratch s)
    (addr : readings r 8+7 < 2^w) :
    BoundedRun pub mac setup r m setup.slots (fun z => z.mem = readings m ∧
      (∀ j : Reg, j.val < 41 → z.reg j = readings r j) ∧ Inputs z.reg n K h row scratch s) := by
  let reg := readings r
  let p := readings pub
  let mem := readings m
  have sa (dst : Reg) (f : Word 8) (hf : f.val ≤ 7) (z : Reg → ℕ) (keep : z 8 = reg 8) :
      (loadField dst f).safeReadOnly w p mem z := fieldSafe _ _ _ _ _ (by rw [keep]; change readings r 8+_ < _; omega)
  have safe : setup.safeReadOnly w p mem reg := by
    simp only [setup,Code.block,Code.safeReadOnly]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals apply sa _ _ (by decide); simp (config := {decide := true}) [fieldValue]
  obtain ⟨es,t,run,cap,eq⟩ := setup.runReadOnly pub mac m r safe
  refine ⟨es,t,m,run,cap,rfl,fun j hj => (congrFun eq j).trans (setup.evalNat_protected _ _ _ (by decide) j hj),?_⟩
  change Inputs (readings t) _ _ _ _ _ _
  rw [eq]
  obtain ⟨a,b,c,d,e,f,g,q⟩ := head
  simp only [Nat.add_zero] at a
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp (config := {decide := true}) [setup,Code.block,Code.evalNat,fieldValue,a,b,c,d,e,f,g,q]

/-- The unique decoded selector, with an empty result for malformed inputs. -/
noncomputable def selection (n K h : ℕ) (mem : ℕ → ℕ) (base : ℕ) : Option (Selector n K h) :=
  if good : SelectorRead.Valid mem base (selectorWidth n K h) (Fintype.card (Selector n K h))
    then some ((selectorOrder n K h).symm ⟨_,good.2⟩) else none

/-- A stored legal selector is precisely the one decoded by the callback. -/
theorem selection_of_stored {n K h : ℕ} {mem : ℕ → ℕ} {base : ℕ} {u : Selector n K h}
    (stored : SelectorRead.Stored mem base u) : selection n K h mem base = some u := by
  have valid : SelectorRead.Valid mem base (selectorWidth n K h) (Fintype.card (Selector n K h)) := by
    refine ⟨fun j hj => ?_,stored.rank ▸ (selectorOrder n K h u).isLt⟩
    rw [stored ⟨j,hj⟩]
    exact Nat.lt_succ_of_le (Bool.toNat_le _)
  simp only [selection,dite_eq_left valid,Option.some.injEq]
  apply (selectorOrder n K h).injective
  exact (Equiv.apply_symm_apply ..).trans (Fin.ext stored.rank)

/-- The actual contribution inferred from the packet bits. Its value on a rejected
prefix is zero, so a prefix sum can be defined on every input bank. -/
noncomputable def contribution {n d blocks : ℕ} (K h b s : ℕ) (mem : ℕ → ℕ) (base : ℕ)
    (p : Packet n d blocks) (j : Fin (n+1)) : ℕ :=
  match selection n K h mem base with
  | none => 0
  | some u => crossCount b s (fun _ => u) (.inl p) j

/-- State produced at the end of the concrete native packet callback. -/
def Added {n d blocks : ℕ} (K h b s : ℕ) (mem : ℕ → ℕ) (packet row scratch : ℕ)
    (p : Packet n d blocks) (z : NatState) : Prop :=
  (∀ j : Fin (n+1), z.mem (row+j.val) = mem (row+j.val) + contribution K h b s mem packet p j) ∧
  ∀ a, (a < row ∨ row+(n+1) ≤ a) → (a < scratch ∨ scratch+h ≤ a) → z.mem a = mem a

/-- Native execution accepts exactly the well-formed selector, adds its physical cut
widths, and preserves every word outside the two bounded work arrays. -/
theorem callback_test {n d blocks K h : ℕ} (r : Bank w) (m : Memory w) (p : Packet n d blocks)
    (b s row scratch packet : ℕ) (rp : readings r 24 = packet)
    (head : Header (readings m) (readings r 8) n K h row scratch s)
    (headerRoom : readings r 8+7 < 2^w) (packetRoom : packet+selectorWidth n K h ≤ 2^w)
    (rowRoom : row+(n+1) ≤ 2^w) (digitRoom : scratch+h ≤ 2^w)
    (separate : scratch+h ≤ row ∨ row+(n+1) ≤ scratch)
    (sumRoom : ∀ j < n+1, readings m (row+j)+h*s < 2^w) :
    TestRun pub mac callback r m (cost n K h)
      (SelectorRead.Valid (readings m) packet (selectorWidth n K h) (Fintype.card (Selector n K h)))
      (fun z => Added K h b s (readings m) packet row scratch p z ∧
        ∀ j : Reg, j.val < 41 → z.reg j = readings r j) := by
  let mem := readings m
  let ok := SelectorRead.Valid mem packet (selectorWidth n K h) (Fintype.card (Selector n K h))
  let P (z : NatState) := Added K h b s mem packet row scratch p z ∧
    ∀ j : Reg, j.val < 41 → z.reg j = readings r j
  have first := setup_run (pub := pub) (mac := mac) r m n K h row scratch s head headerRoom
  have second (t : Bank w) (mt : Memory w) (hz : readings mt = mem)
      (low : ∀ j : Reg, j.val < 41 → readings t j = readings r j)
      (input : Inputs (readings t) n K h row scratch s) := by
    have cap : selectorWidth n K h ≤ w := Nat.clog_le_of_le_pow (input.terms ▸ (t 42).isLt.le)
    exact SelectorRead.reader_run (pub := pub) (mac := mac) t mt packet _ _ ((low 24 (by decide)).trans rp)
      input.width input.terms (by omega) cap packetRoom
  have complete (good : ok) : BoundedRun pub mac callback r m (cost n K h) P := by
    obtain ⟨u,stored,_⟩ := (SelectorRead.valid_iff_existsUnique mem packet).mp good
    apply first.seq
    rintro t mt ⟨hm,low,input⟩
    have hm' : readings mt = mem := hm
    have read := (second t mt hm' low input).complete (hm' ▸ good)
    apply read.seq
    rintro v mv ⟨hmv,rank,keep⟩
    have keepReg (j : Reg) (h : ¬SelectorRead.Scratch j) : readings v j = readings t j := keep j h
    have back : readings mv = mem := hmv.trans hm'
    have rk : readings v 43 = (selectorOrder n K h u).val :=
      rank.trans (hm' ▸ stored.rank)
    have run := RowAccum.packetFromSelector_run pub mac v mv row scratch b s (fun _ => u) p
      rk ((keepReg 44 (by simp [SelectorRead.Scratch])).trans input.radix) ((keepReg 45 (by simp [SelectorRead.Scratch])).trans input.rowBase)
      ((keepReg 46 (by simp [SelectorRead.Scratch])).trans input.dimension) ((keepReg 47 (by simp [SelectorRead.Scratch])).trans input.digits)
      ((keepReg 48 (by simp [SelectorRead.Scratch])).trans input.count) ((keepReg 49 (by simp [SelectorRead.Scratch])).trans input.edgeWidth)
      rowRoom digitRoom separate (back ▸ sumRoom)
    obtain ⟨es,z,mz,rr,charge,post⟩ := run
    refine ⟨es,z,mz,rr,charge,⟨⟨fun j => ?_,fun a ha hd => (post.2.2 a ha hd).trans (congrFun back a)⟩,?_⟩⟩
    · simpa only [contribution,selection_of_stored stored,back] using post.1 j
    · intro j hj
      have stable : ∀ j : Reg, j.val < 41 → RowAccum.packetFromSelector.keeps j = true := by decide
      have untouched := stable j hj
      have outside : ¬SelectorRead.Scratch j := by
        rintro (rfl|rfl|rfl|rfl|rfl|rfl) <;> norm_num at hj
      exact (congrArg Fin.val (rr.keepsReg untouched)).trans ((keepReg j outside).trans (low j hj))
  refine ⟨complete,?_⟩
  intro es t mt rr
  obtain ⟨_,_,_,_,_,su,rest⟩ := Runs.seq_iff.mp rr
  obtain ⟨_,_,_,_,_,sr,_⟩ := Runs.seq_iff.mp rest
  obtain ⟨_,hm,low,input⟩ := (first.asTest (by decide)).sound su
  have good := ((second _ _ hm low input).sound sr).1
  change SelectorRead.Valid (readings _) _ _ _ at good
  change readings _ = mem at hm
  rw [hm] at good
  have pass : ok := good
  exact ⟨pass,((complete pass).asTest (by decide)).sound rr |>.2⟩

end Cube.PacketTally

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAPacketTallyPrefix
section
/-! # Actual crossing contributions over prefixes of the owned packet scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.PacketTally

open Physical Physical.Owned Finset

variable {n d blocks : ℕ}

/-- One contribution at a mixed-radix counter. Skipped counters contribute zero. -/
def atTrial (i : Fin (n+1)) (sym : Symbols d) (f : Packet n d blocks → Fin (n+1) → ℕ)
    (k : ℕ) (j : Fin (n+1)) : ℕ :=
  if hk : k < packetTrials n d blocks then
    ((packetTrial i sym ⟨k,hk⟩).map (fun p => f p j)).getD 0
  else 0

/-- Sum at one direction after scanning a prefix of the local candidates. -/
def rowPrefix (i : Fin (n+1)) (sym : Symbols d) (f : Packet n d blocks → Fin (n+1) → ℕ)
    (k : ℕ) (j : Fin (n+1)) : ℕ := ∑ t ∈ range k, atTrial i sym f t j

/-- At a valid counter the new summand is precisely the associated physical packet. -/
theorem prefix_valid (i : Fin (n+1)) (sym : Symbols d) (f : Packet n d blocks → Fin (n+1) → ℕ)
    (t : Fin (packetTrials n d blocks)) (good : packetTrialValid t) (j : Fin (n+1)) :
    rowPrefix i sym f (t.val+1) j = rowPrefix i sym f t.val j + f (packetRowEquiv i sym ⟨t,good⟩).val j := by
  simp [rowPrefix,sum_range_succ,atTrial,t.isLt,packetTrial,good]

/-- The row receives no update at a rejected mixed-radix candidate. -/
theorem prefix_skip (i : Fin (n+1)) (sym : Symbols d) (f : Packet n d blocks → Fin (n+1) → ℕ)
    (t : Fin (packetTrials n d blocks)) (bad : ¬packetTrialValid t) (j : Fin (n+1)) :
    rowPrefix i sym f (t.val+1) j = rowPrefix i sym f t.val j := by
  simp [rowPrefix,sum_range_succ,atTrial,t.isLt,packetTrial,bad]

/-- All visited packets together give the physical sum over the one owned unordered row. -/
theorem prefix_full (i : Fin (n+1)) (sym : Symbols d) (f : Packet n d blocks → Fin (n+1) → ℕ)
    (j : Fin (n+1)) :
    rowPrefix i sym f (packetTrials n d blocks) j = ∑ p : {p : Packet n d blocks // p.1.1 i = sym}, f p.val j := by
  let val (t : Fin (packetTrials n d blocks)) := atTrial i sym f t.val j
  calc
    _ = ∑ t : Fin (packetTrials n d blocks), val t := (Fin.sum_univ_eq_sum_range ..).symm
    _ = ∑ t, if packetTrialValid t then val t else 0 := sum_congr rfl fun t _ => by
      by_cases ht : packetTrialValid t <;> simp [ht,val,atTrial,packetTrial]
    _ = ∑ t : {t : Fin (packetTrials n d blocks) // packetTrialValid t}, val t.val := by
      rw [← sum_filter, sum_subtype (p := packetTrialValid) (univ.filter packetTrialValid) (fun _ => by simp) val]
    _ = _ := Fintype.sum_equiv (packetRowEquiv i sym) _ _ fun t => by
      simp [val,atTrial,packetTrial,t.property]

/-- The true physical crossing width from a valid selector, in any coordinate,
is at most the number of edge slots times the edge width. -/
theorem contribution_le (K h b s : ℕ) (mem : ℕ → ℕ) (base : ℕ) (p : Packet n d blocks) (j : Fin (n+1)) :
    contribution K h b s mem base p j ≤ h*s := by
  unfold contribution
  split
  · omega
  · rw [RowAccum.packet_direction_sum]
    simpa using (sum_le_sum (s := (univ : Finset (Fin h))) (g := fun _ => s) (fun k _ =>
      show (if _ then s else 0) ≤ s by split <;> omega))

/-- A public per-packet width bound limits every intermediate row count. -/
theorem prefix_le (i : Fin (n+1)) (sym : Symbols d) (f : Packet n d blocks → Fin (n+1) → ℕ)
    (B : ℕ) (bound : ∀ p j, f p j ≤ B) (k : ℕ) (j : Fin (n+1)) :
    rowPrefix i sym f k j ≤ k*B := by
  have point (t : ℕ) : atTrial i sym f t j ≤ B := by
    unfold atTrial
    split
    · cases packetTrial i sym _ with
      | none => simp
      | some p => exact bound p j
    · omega
  simpa [rowPrefix] using (sum_le_sum (s := range k) (g := fun _ => B) (fun t _ => point t))

end Cube.PacketTally

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAPacketTallyRow
section
/-! # Native execution of every selected packet in one physical declaration row

The invariant tracks the subtotal in every cut direction and preserves the
header, packet banks and all memory outside the local row and digit scratch.
Validity is tested on the actual selector words stored at each packet address.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.PacketTally

open RoutingISA Physical Physical.Owned VPVNP.BurstRAM Tally
open scoped Classical

/-- An address outside both mutable work arrays. -/
def Outside (n h row scratch a : ℕ) : Prop :=
  (a < row ∨ row+(n+1) ≤ a) ∧ (a < scratch ∨ scratch+h ≤ a)

/-- Natural fit and separation facts for the fixed owned-row allocation. -/
structure Rooms (w n d blocks K h row scratch head bank stride : ℕ) : Prop where
  /-- The header fits eight words. -/
  metadata : head+7 < 2^w
  /-- Candidate enumeration fits one counter. -/
  counter : packetTrials n d blocks < 2^w
  /-- Packet stride is positive. -/
  positive : 0 < stride
  /-- The selector prefix fits in one packet. -/
  width : selectorWidth n K h ≤ stride
  /-- The complete padded packet bank fits. -/
  packets : bank+(d*d)^(n+1)*2*blocks*stride ≤ 2^w
  /-- The mutable pair row fits. -/
  rowWords : row+(n+1) ≤ 2^w
  /-- The temporary decoded edge sequence fits. -/
  digitWords : scratch+h ≤ 2^w
  /-- Row and scratch do not overlap. -/
  work : scratch+h ≤ row ∨ row+(n+1) ≤ scratch
  /-- Metadata survives the writes. -/
  metadataOutside : ∀ k < 8, Outside n h row scratch (head+k)
  /-- Every allocated packet word survives the writes. -/
  packetOutside : ∀ a, bank ≤ a → a < bank+(d*d)^(n+1)*2*blocks*stride → Outside n h row scratch a

private theorem header_transfer {mem old : ℕ → ℕ} {a n K h row scratch s : ℕ}
    (head : Header old a n K h row scratch s) (keep : ∀ k < 8, mem (a+k) = old (a+k)) :
    Header mem a n K h row scratch s :=
  ⟨(keep 0 (by decide)).trans head.bits,(keep 1 (by decide)).trans head.terms,
    (keep 2 (by decide)).trans head.radix,(keep 3 (by decide)).trans head.rowBase,
    (keep 4 (by decide)).trans head.dimension,(keep 5 (by decide)).trans head.digits,
    (keep 6 (by decide)).trans head.count,(keep 7 (by decide)).trans head.edgeWidth⟩

private theorem words_transfer (n K h : ℕ) {mem old : ℕ → ℕ} {a : ℕ}
    (same : ∀ k < selectorWidth n K h, mem (a+k) = old (a+k)) :
    (SelectorRead.Valid mem a (selectorWidth n K h) (Fintype.card (Selector n K h)) ↔
      SelectorRead.Valid old a (selectorWidth n K h) (Fintype.card (Selector n K h))) ∧
      selection n K h mem a = selection n K h old a := by
  have decoded : SelectorRead.decoded mem a (selectorWidth n K h) =
      SelectorRead.decoded old a (selectorWidth n K h) := by
    apply congrArg (VPVNP.RAMSerialization.wordBits _).symm
    exact funext fun j => by rw [same j.val j.isLt]
  have valid : SelectorRead.Valid mem a (selectorWidth n K h) (Fintype.card (Selector n K h)) ↔
      SelectorRead.Valid old a (selectorWidth n K h) (Fintype.card (Selector n K h)) := by
    unfold SelectorRead.Valid
    rw [decoded]
    exact and_congr_left' (forall_congr' fun j => forall_congr' fun hj => by rw [same j hj])
  refine ⟨valid,?_⟩
  by_cases hv : SelectorRead.Valid old a (selectorWidth n K h) (Fintype.card (Selector n K h))
  · simp only [selection,dite_eq_left hv,dite_eq_left (valid.mpr hv),Option.some.injEq]
    congr 2
    exact congrArg Fin.val decoded
  · simp only [selection,dite_eq_right hv,dite_eq_right (valid.not.mpr hv)]

private structure RowState {n d blocks : ℕ} (i : Fin (n+1)) (sym : Symbols d)
    (f : Packet n d blocks → Fin (n+1) → ℕ) (old : ℕ → ℕ) (h row scratch : ℕ)
    (reg : Reg → ℕ) (k : ℕ) (z : NatState) : Prop where
  low : ∀ r : Reg, r.val < 24 → r ≠ 18 → z.reg r = reg r
  cursor : z.reg 18 = k
  subtotal : ∀ j : Fin (n+1), z.mem (row+j.val) = old (row+j.val) + rowPrefix i sym f k j
  outside : ∀ a, Outside n h row scratch a → z.mem a = old a

private theorem ready_transfer {n d blocks : ℕ} (i : Fin (n+1)) (sym : Symbols d)
    (stride bank k : ℕ) (x y : NatState)
    (head : RoutingISA.Owned.packetReady (blocks := blocks) i sym stride bank 0 x)
    (low : ∀ r : Reg, r.val < 24 → r ≠ 18 → y.reg r = x.reg r) (cursor : y.reg 18 = k) :
    RoutingISA.Owned.packetReady (blocks := blocks) i sym stride bank k y := by
  simp only [RoutingISA.Owned.packetReady] at head ⊢
  simp only [low 0 (by decide) (by decide),low 1 (by decide) (by decide),
    low 2 (by decide) (by decide),low 10 (by decide) (by decide),low 11 (by decide) (by decide),
    low 12 (by decide) (by decide),low 13 (by decide) (by decide),low 14 (by decide) (by decide),
    low 15 (by decide) (by decide),low 16 (by decide) (by decide),low 17 (by decide) (by decide),
    low 19 (by decide) (by decide),cursor,true_and]
  tauto

/-- Complete concrete scan of a strict physical row, including skipped trials and
the native selector and accumulator callback at every valid trial. The success
condition involves only the original addressed packet words. -/
theorem row_run {w n d blocks K h : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (i : Fin (n+1)) (sym : Symbols d)
    (b s row scratch bank stride : ℕ)
    (ready : RoutingISA.Owned.packetReady (blocks := blocks) i sym stride bank 0 (.ofWords r m))
    (head : Header (readings m) (readings r 8) n K h row scratch s)
    (room : Rooms w n d blocks K h row scratch (readings r 8) bank stride)
    (sums : ∀ j : Fin (n+1), readings m (row+j.val)+packetTrials n d blocks*(h*s) < 2^w) :
    let addr := fun p : Packet n d blocks => bank+packetIndex p*stride
    let f := fun (p : Packet n d blocks) => contribution K h b s (readings m) (addr p) p
    TestRun pub mac (RoutingISA.Owned.rowLoop (RoutingISA.Owned.packetCandidate n) callback) r m
      ((∑ t : Fin (packetTrials n d blocks),
        (6*n+22 + if packetTrialValid t then cost n K h else 1))+1)
      (∀ p : {p : Packet n d blocks // p.1.1 i = sym}, SelectorRead.Valid (readings m) (addr p.val)
        (selectorWidth n K h) (Fintype.card (Selector n K h)))
      (fun z => (∀ j : Fin (n+1), z.mem (row+j.val) = readings m (row+j.val)+∑ p : {p : Packet n d blocks // p.1.1 i = sym}, f p.val j) ∧
        (∀ a, Outside n h row scratch a → z.mem a = readings m a) ∧
        (∀ q : Reg, q.val < 24 → q ≠ 18 → z.reg q = readings r q) ∧ z.reg 18 = packetTrials n d blocks) := by
  let old := readings m
  let reg := readings r
  let addr (p : Packet n d blocks) := bank+packetIndex p*stride
  let f (p : Packet n d blocks) := contribution K h b s old (addr p) p
  let I := RowState i sym f old h row scratch reg
  let good (t : Fin (packetTrials n d blocks)) := ∀ ht : packetTrialValid t,
    SelectorRead.Valid old (addr (packetRowEquiv i sym ⟨t,ht⟩).val) (selectorWidth n K h)
      (Fintype.card (Selector n K h))
  have init : I 0 (.ofWords r m) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,cur,_⟩ := ready
    exact ⟨fun _ _ _ => rfl,cur,fun j => by simp [rowPrefix,old,NatState.ofWords],fun _ _ => rfl⟩
  have stable : RoutingISA.Owned.stableLow I := fun k z y hs keep hm =>
    ⟨fun j hj ne => (keep j hj).trans (hs.low j hj ne),(keep 18 (by decide)).trans hs.cursor,
      fun j => (congrFun hm _).trans (hs.subtotal j),fun a ha => (congrFun hm a).trans (hs.outside a ha)⟩
  have regs k z (hs : I k z) := ready_transfer i sym stride bank k _ z ready hs.low hs.cursor
  have skip (t : Fin (packetTrials n d blocks)) (ht : ¬packetTrialValid t) (z : NatState) (hs : I t.val z) :
      I (t.val+1) (RoutingISA.Owned.increment 18 z) := by
    refine ⟨fun j hj ne => (Function.update_of_ne ne ..).trans (hs.low j hj ne),
      by simp [RoutingISA.Owned.increment,hs.cursor],
      fun j => ?_,hs.outside⟩
    simpa only [RoutingISA.Owned.increment,prefix_skip i sym f t ht] using hs.subtotal j
  have visit (t : Fin (packetTrials n d blocks)) (ht : packetTrialValid t) (u : Bank w) (mu : Memory w)
      (hs : I t.val (.ofWords u mu)) (atPacket : RoutingISA.Owned.packetAt i sym stride bank t (.ofWords u mu)) :
      TestRun pub mac callback u mu (cost n K h) (good t) (RoutingISA.Owned.nextAt I 18 t.val) := by
    let p := (packetRowEquiv i sym ⟨t,ht⟩).val
    have rank := trialPacketIndex_eq i sym ⟨t,ht⟩
    have pk : readings u 24 = addr p := by simpa only [NatState.ofWords,addr,p,← rank] using atPacket.1
    have pkIndex : packetIndex p < (d*d)^(n+1)*2*blocks := rank ▸ trialPacketIndex_lt i sym t
    have bound : addr p+stride ≤ bank+(d*d)^(n+1)*2*blocks*stride := by
      have v := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt pkIndex)
      rw [Nat.succ_mul] at v
      dsimp [addr]; omega
    have width := room.width
    have packetSpace := room.packets
    have packetRoom : addr p+selectorWidth n K h ≤ 2^w := by omega
    have h8 : readings u 8 = reg 8 := hs.low 8 (by decide) (by decide)
    have live : Header (readings mu) (readings u 8) n K h row scratch s := by
      rw [h8]
      exact header_transfer head fun k hk => hs.outside _ (room.metadataOutside k hk)
    have liveBits (k : ℕ) (hk : k < selectorWidth n K h) :
        readings mu (addr p+k) = old (addr p+k) := by
      apply hs.outside _ (room.packetOutside _ ?_ ?_)
      · dsimp [addr]; omega
      · omega
    have ⟨valid,sel⟩ := words_transfer n K h liveBits
    have fit (j : ℕ) (hj : j < n+1) : readings mu (row+j)+h*s < 2^w := by
      let v : Fin (n+1) := ⟨j,hj⟩
      have start := hs.subtotal v
      change readings mu (row+j) = old (row+j)+rowPrefix i sym f t.val v at start
      have sum := sums v
      have pre := prefix_le i sym f (h*s) (fun p j => contribution_le ..) t.val v
      have mx := Nat.mul_le_mul_right (h*s) (Nat.succ_le_of_lt t.isLt)
      rw [Nat.succ_mul] at mx
      change old (row+j)+packetTrials n d blocks*(h*s) < _ at sum
      omega
    have run := callback_test (pub := pub) (mac := mac) u mu p b s row scratch (addr p) pk live
      (h8 ▸ room.metadata) packetRoom room.rowWords room.digitWords room.work fit
    apply run.mono le_rfl (valid.trans ⟨fun good _ => good,fun good => good ht⟩)
    rintro z ⟨⟨rows,out⟩,low⟩
    have cur := (low 18 (by decide)).trans hs.cursor
    have one : reg 1 = 1 := ready.2.1
    refine ⟨(low 1 (by decide)).trans ((hs.low 1 (by decide) (by decide)).trans one),cur,
      ⟨fun j hj ne => (Function.update_of_ne ne ..).trans ((low j (by omega)).trans (hs.low j hj ne)),
      by simp [RoutingISA.Owned.increment,cur],fun j => ?_,
      fun a ha => (out a ha.1 ha.2).trans (hs.outside a ha)⟩⟩
    have cg : contribution K h b s (readings mu) (addr p) p j = f p j := by
      simp only [f,contribution,sel]
    change z.mem (row+j.val) = old (row+j.val) + rowPrefix i sym f (t.val+1) j
    rw [rows j,cg,show readings mu (row+j.val) = _ from hs.subtotal j,prefix_valid i sym f t ht]
    exact Nat.add_assoc ..
  have run := RoutingISA.Owned.packetRow_run pub mac i sym stride bank callback (fun _ => cost n K h)
    good I stable regs room.counter room.positive (fun t => trialPacketBase_lt i sym t room.positive room.packets)
    visit skip r m init
  apply run.mono le_rfl ?_ ?_
  · constructor
    · intro all p
      let t := (packetRowEquiv i sym).symm p
      have same : packetRowEquiv i sym t = p := Equiv.apply_symm_apply ..
      exact same ▸ all t.val t.property t.property
    · intro all t ht _
      exact all (packetRowEquiv i sym ⟨t,ht⟩)
  · intro z hs
    exact ⟨fun j => (hs.subtotal j).trans (congrArg (old (row+j.val)+·) (prefix_full i sym f j)),
      hs.outside,hs.low,hs.cursor⟩

/-- Constant setup, linear selector read and one quotient and row update per slot. -/
theorem cost_eq (n K h : ℕ) : cost n K h = 39 + 12*selectorWidth n K h + 15*h := by
  change 24+(4+selectorWidth n K h*12+1+3+(15*h+7)) = _
  omega

/-- On the selector assignment stored in the owned packet banks, the entire packet
pass adds exactly the first sum in the strict physical row formula. -/
theorem physical_row_run {w n d blocks K h : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (i : Fin (n+1)) (sym : Symbols d)
    (b s row scratch bank stride : ℕ) (select : Packet n d blocks → Selector n K h)
    (ready : RoutingISA.Owned.packetReady (blocks := blocks) i sym stride bank 0 (.ofWords r m))
    (head : Header (readings m) (readings r 8) n K h row scratch s)
    (room : Rooms w n d blocks K h row scratch (readings r 8) bank stride)
    (sums : ∀ j : Fin (n+1), readings m (row+j.val)+packetTrials n d blocks*(h*s) < 2^w)
    (stored : ∀ p : {p : Packet n d blocks // p.1.1 i = sym},
      SelectorRead.Stored (readings m) (bank+packetIndex p.val*stride) (select p.val)) :
    BoundedRun pub mac (RoutingISA.Owned.rowLoop (RoutingISA.Owned.packetCandidate n) callback) r m
      ((∑ t : Fin (packetTrials n d blocks),
        (6*n+22 + if packetTrialValid t then cost n K h else 1))+1)
      (fun z => (∀ j : Fin (n+1), z.mem (row+j.val) = readings m (row+j.val) +
        ∑ t : {t : Fin (packetTrials n d blocks) // packetTrialValid t},
          crossCount b s select (.inl (packetRowEquiv i sym t).val) j) ∧
        (∀ a, Outside n h row scratch a → z.mem a = readings m a) ∧
        (∀ q : Reg, q.val < 24 → q ≠ 18 → z.reg q = readings r q) ∧ z.reg 18 = packetTrials n d blocks) := by
  have run := row_run pub mac r m i sym b s row scratch bank stride ready head room sums
  have valid (p : {p : Packet n d blocks // p.1.1 i = sym}) :
      SelectorRead.Valid (readings m) (bank+packetIndex p.val*stride) (selectorWidth n K h)
        (Fintype.card (Selector n K h)) := by
    refine ⟨fun j hj => ?_,(stored p).rank ▸ (selectorOrder n K h (select p.val)).isLt⟩
    rw [stored p ⟨j,hj⟩]
    exact Nat.lt_succ_of_le (Bool.toNat_le _)
  apply (run.complete valid).mono le_rfl
  rintro z ⟨rowAt,remaining⟩
  refine ⟨fun j => (rowAt j).trans (congrArg (readings m (row+j.val)+·) ?_),remaining⟩
  apply Fintype.sum_equiv (packetRowEquiv i sym).symm
  intro p
  rw [Equiv.apply_symm_apply]
  simp only [contribution,selection_of_stored (stored p)]
  rfl

end Cube.PacketTally

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISADeclaredRowTally
section
/-! # Native recomputation of the actual physical declaration row

A strict symbol pair runs its own packet loop and both disjoint singleton
orientations. A diagonal pair needs only its one singleton loop. Starting
with zero row words gives precisely the row of the physical declaration
tested by the two groups, with no reliance on a supplied subtotal.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.DeclaredRow

open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.Physical.Owned VPVNP.BurstRAM

variable {n d blocks K h : ℕ}

/-- The sum of selected packet contributions in one strict row. -/
def packetCount (B s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (sym : Symbols d) (j : Fin (n+1)) : ℕ :=
  ∑ t : {t : Fin (packetTrials n d blocks) // packetTrialValid t},
    crossCount B s select (.inl (packetRowEquiv i sym t).val) j

/-- The three local loops partition the strict row, including all singleton offsets. -/
theorem strict_partition (B s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i j : Fin (n+1)) (sym : Symbols d) :
    packetCount B s select i sym j +
      SingleTally.countAt B s select i sym.val.1 sym.val.2 j +
      SingleTally.countAt B s select i sym.val.2 sym.val.1 j =
    subtotals itemRow (crossCount B s select) i (Sym2.mk sym.val.1 sym.val.2) j := by
  have hsum := RowAccum.strictRow_subtotal B s select i j sym
  rw [Fintype.sum_sum_type, ← Nat.add_assoc] at hsum
  exact hsum

/-- Strict-row code executes the packet tally and both ordered singleton passes. -/
def strict (n : ℕ) : Code :=
  .seq (Owned.rowLoop (Owned.packetCandidate n) PacketTally.callback)
    (.seq (SingleTally.oriented n) (.seq SingleTally.swap (SingleTally.oriented n)))

/-- Exact trace allowance of the sparse strict-row traversal. -/
def strictCost (i : Fin (n+1)) (sym : Symbols d) (blocks B K h : ℕ) : ℕ :=
  ((∑ t : Fin (packetTrials n d blocks), (6*n+22 + if packetTrialValid t then
    PacketTally.cost n K h else 1))+1) +
    ((4+SingleTally.rowCost i sym.val.1 sym.val.2 (blocks*(h*B))) +
    (3+(4+SingleTally.rowCost i sym.val.2 sym.val.1 (blocks*(h*B)))))

variable {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)

/-- A real selector tuple stored at its packet bank addresses yields its
full physical subtotal. No memory outside the local row and decoder scratch
is modified. The starting subtotal may be nonzero. -/
theorem strict_run (r : Bank w) (m : Memory w) (i : Fin (n+1)) (sym : Symbols d)
    (B s base scratch bank stride : ℕ) (select : Packet n d blocks → Selector n K h)
    (ready : Owned.packetReady (blocks := blocks) i sym stride bank 0 (.ofWords r m))
    (cfg : SingleTally.Config i sym.val.1 sym.val.2 base (blocks*(h*B)) (.ofWords r m))
    (header : PacketTally.Header (readings m) (readings r 8) n K h base scratch s)
    (room : PacketTally.Rooms w n d blocks K h base scratch (readings r 8) bank stride)
    (ctr : singlePairTrials n d < 2^w) (labelFit : d^(n+1) ≤ 2^w) (dim : n+1 < 2^w)
    (packetFit : ∀ j : Fin (n+1), readings m (base+j.val)+packetTrials n d blocks*(h*s) < 2^w)
    (stored : ∀ p : {p : Packet n d blocks // p.1.1 i = sym},
      SelectorRead.Stored (readings m) (bank+packetIndex p.val*stride) (select p.val))
    (fit : ∀ j : Fin (n+1), readings m (base+j.val) +
      subtotals itemRow (crossCount B s select) i (Sym2.mk sym.val.1 sym.val.2) j < 2^w) :
    BoundedRun pub mac (strict n) r m (strictCost i sym blocks B K h) fun z =>
      (∀ j : Fin (n+1), z.mem (base+j.val) = readings m (base+j.val) +
        subtotals itemRow (crossCount B s select) i (Sym2.mk sym.val.1 sym.val.2) j) ∧
      ∀ x, PacketTally.Outside n h base scratch x → z.mem x = readings m x := by
  let PC := packetCount B s select i sym
  let S := SingleTally.countAt B s select i sym.val.1 sym.val.2
  let T := SingleTally.countAt B s select i sym.val.2 sym.val.1
  have total (j : Fin (n+1)) : PC j + S j + T j =
      subtotals itemRow (crossCount B s select) i (Sym2.mk sym.val.1 sym.val.2) j :=
    strict_partition B s select i j sym
  apply (PacketTally.physical_row_run pub mac r m i sym B s base scratch bank stride select
    ready header room packetFit stored).seq
  intro u mu hp
  have pu (j : Fin (n+1)) : readings mu (base+j.val) = readings m (base+j.val) + PC j := hp.1 j
  have conf := cfg.transfer fun q hq h18 _ => hp.2.2.1 q hq h18
  have headroom (j : Fin (n+1)) : readings mu (base+j.val) + S j < 2^w := by
    have hh := fit j
    rw [← total j] at hh
    rw [pu]
    omega
  apply (SingleTally.oriented_run pub mac i sym.val.1 sym.val.2 base B s select u mu conf ctr labelFit
    dim room.rowWords headroom).seq
  intro v mv hv
  have vv (j : Fin (n+1)) : readings mv (base+j.val) = readings m (base+j.val) + PC j + S j :=
    (hv.2.1 j).trans (congrArg (·+S j) (pu j))
  apply (SingleTally.swap_run pub mac i sym.val.1 sym.val.2 base (blocks*(h*B)) v mv hv.1).seq
  intro y my hy
  have yv : readings my = readings mv := hy.2
  have lastroom (j : Fin (n+1)) : readings my (base+j.val) + T j < 2^w := by
    rw [yv,vv]
    have hh := fit j
    rw [← total j] at hh
    omega
  apply (SingleTally.oriented_run pub mac i sym.val.2 sym.val.1 base B s select y my hy.1 ctr labelFit
    dim room.rowWords lastroom).mono le_rfl
  intro z hz
  constructor
  · intro j
    rw [hz.2.1 j,yv,vv,← total j]
    simp only [T, Nat.add_assoc]
  · intro x hx
    rw [hz.2.2 x hx.1,yv]
    exact (hv.2.2 x hx.1).trans (hp.2.1 x hx)

/-- A diagonal row is exactly the physical ordered singleton pass. -/
theorem diagonal_run (r : Bank w) (m : Memory w) (i : Fin (n+1)) (a : Fin d)
    (B s base : ℕ) (select : Packet n d blocks → Selector n K h)
    (cfg : SingleTally.Config i a a base (blocks*(h*B)) (.ofWords r m))
    (ctr : singlePairTrials n d < 2^w) (labelFit : d^(n+1) ≤ 2^w)
    (dim : n+1 < 2^w) (room : base+(n+1) ≤ 2^w)
    (fit : ∀ j : Fin (n+1), readings m (base+j.val) +
      subtotals itemRow (crossCount B s select) i (Sym2.mk a a) j < 2^w) :
    BoundedRun pub mac (SingleTally.oriented n) r m (4+SingleTally.rowCost i a a (blocks*(h*B))) fun z =>
      (∀ j : Fin (n+1), z.mem (base+j.val) = readings m (base+j.val) +
        subtotals itemRow (crossCount B s select) i (Sym2.mk a a) j) ∧
      ∀ x, x < base ∨ base+(n+1) ≤ x → z.mem x = readings m x := by
  have he (j : Fin (n+1)) : SingleTally.countAt B s select i a a j =
      subtotals itemRow (crossCount B s select) i (Sym2.mk a a) j :=
    RowAccum.diagonalRow_subtotal B s select i j a
  exact (SingleTally.oriented_run pub mac i a a base B s select r m cfg ctr labelFit dim room
    (fun j => (he j).symm ▸ fit j)).mono le_rfl fun _ hz =>
      ⟨fun j => (hz.2.1 j).trans (congrArg (readings m (base+j.val)+·) (he j)), hz.2.2⟩

end RoutingISA.DeclaredRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISADeclaredRowFrame
section
/-! # Keeping the outer unordered-pair cursor across a row tally

Registers 22 and 23 carry the current unordered-pair trial and its bound.
Neither the packet candidate filter nor the scalar row updates overwrite
these registers on either conditional branch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.DeclaredRow

private theorem candidates_keep (n : ℕ) :
    (Owned.packetCandidate n).keeps 22 = true ∧ (Owned.packetCandidate n).keeps 23 = true ∧
    (Owned.singleCandidate n).keeps 22 = true ∧ (Owned.singleCandidate n).keeps 23 = true := by
  induction n with
  | zero => decide
  | succ n ih =>
    change ((Owned.packetCandidate n).keeps 22 && true) = true ∧
      ((Owned.packetCandidate n).keeps 23 && true) = true ∧
      (Owned.singleCandidate n).keeps 22 = true ∧ (Owned.singleCandidate n).keeps 23 = true
    simpa only [Bool.and_true] using ih

/-- The sole diagonal row scan preserves each reserved outer cursor word. -/
theorem diagonal_keeps (n : ℕ) (k : Reg) (hk : k = 22 ∨ k = 23) :
    (SingleTally.oriented n).keeps k = true := by
  obtain ⟨_,_,h22,h23⟩ := candidates_keep n
  rcases hk with rfl | rfl
  · change ((Owned.singleCandidate n).keeps 22 && true) = true
    simp [h22]
  · change ((Owned.singleCandidate n).keeps 23 && true) = true
    simp [h23]

/-- The packet and two singleton orientations of a strict row preserve the
outer unordered-pair cursor and its bound on all executed paths. -/
theorem strict_keeps (n : ℕ) (k : Reg) (hk : k = 22 ∨ k = 23) :
    (strict n).keeps k = true := by
  obtain ⟨h22,h23,_,_⟩ := candidates_keep n
  have hs := diagonal_keeps n k hk
  rcases hk with rfl | rfl
  · change (((Owned.packetCandidate n).keeps 22 && true) &&
      ((SingleTally.oriented n).keeps 22 && (SingleTally.oriented n).keeps 22)) = true
    simp [h22,hs]
  · change (((Owned.packetCandidate n).keeps 23 && true) &&
      ((SingleTally.oriented n).keeps 23 && (SingleTally.oriented n).keeps 23)) = true
    simp [h23,hs]

end RoutingISA.DeclaredRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowCode
section
/-! # Native per-role verification of the cube declaration

The row is addressed by its two sorted symbols, while its raw subtotal is
recomputed from zero for each owner role. Eight native words after the entire
packet bank describe the tallier and the next words hold its decoded digits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open BorderVNP.Cube BorderVNP.Cube.Tally Constants

/-- Keep the outgoing vertex cursor and the two actual singleton radix powers
before converting those powers to the strict packet-loop dimensions. -/
def snapshot : Code := .block [.copy 61 7,.copy 6 11,.copy 7 12]

/-- Store one metadata field and advance the descriptor cursor. -/
def push (src : Reg) : Code := .block [.store 51 src,.binary .add 51 51 1]

/-- Append a fixed-template natural to the actual descriptor. -/
def pushLiteral (value : ℕ) : Code := .seq (literal (digits value)) (push 58)

/-- Derive the descriptor address from the sparse packet-trial allocation and
write the first two fields from the fixed selector parameters. -/
def beginHeader : Code := .block [.binary .mul 50 19 11,.binary .mul 50 50 16,.binary .add 50 17 50,
  .copy 51 50,push 8,push 9]

/-- Materialize the complete packet descriptor and the digit scratch pointer.
The raw row always occupies the first dimension words at H[0]. -/
def metadata (n h s : ℕ) : Code := .block [beginHeader,pushLiteral (Fintype.card (Edge (n+1))),
  CubeLengths.field 9 0,push 9,.binary .add 53 5 1,push 53,
  .constant 53 8,.binary .add 53 50 53,push 53,pushLiteral h,pushLiteral s,.copy 8 50]

/-- Read H[1] and derive its actual row-major address. Install the coordinate
count and the raw row for clearing before the selected-role subtotal traversal. -/
def rowAddress : Code := .block [CubeLengths.field 59 1,.binary .mul 53 14 10,.binary .add 53 53 15,
  .binary .add 57 5 1,.binary .mul 53 53 57,.binary .add 59 59 53,.copy 56 0,.copy 58 9]

/-- Read the scalar shape, retain its native radix powers and install packet parameters. -/
def prime (n b h K s : ℕ) : Code := .block [OwnedRowSetup.single,snapshot,OwnedRowSetup.packetRadices,
  OwnedRowSetup.parameters n b h K s]

/-- Install all shape, packet, scalar, metadata and row address registers. -/
def setup (n b h K s : ℕ) : Code := .seq (prime n b h K s) (.seq (metadata n h s) rowAddress)

/-- Prepare the direct guarded comparison and restore the caller's vertex cursor. -/
def finish : Code := .block [.copy 7 61,.copy 56 0,.binary .add 57 5 1,.copy 58 9,.copy 60 1]

/-- Strict row verifier for an already assembled incident packet bank. The two
singleton orientations are followed by restoring the ordered symbol registers. -/
def strictChecked (n b h K s : ℕ) : Code :=
  .seq (setup n b h K s) (.seq clear (.seq (DeclaredRow.strict n)
    (.seq SingleTally.swap (.seq finish compare))))

/-- Diagonal row verifier for one scalar orientation of an incident symbol. -/
def diagonalChecked (n b h K s : ℕ) : Code :=
  .seq (setup n b h K s) (.seq clear (.seq (SingleTally.oriented n) (.seq finish compare)))

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowMetadata
section
/-! # Writing the physical packet-tally descriptor for a local declaration row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open _root_.OAI.Computability.BorderVNP.Cube Cube.Tally VPVNP.BurstRAM Constants

/-- First descriptor address immediately after the sparse packet-trial reservation. -/
def metadataHead (base trials radix stride : ℕ) := base+trials*radix*stride

/-- Complete eight-word physical metadata in consecutive write order. -/
def metadataWords (n K h row head s : ℕ) : List ℕ := [
  selectorWidth n K h,Fintype.card (Selector n K h),Fintype.card (Edge (n+1)),
  row,n+1,head+8,h,s]

private theorem push_eval (src : Reg) (p : Arg → ℕ) (z : NatState) (one : z.reg 1 = 1) :
    (push src).fixedEval p z =
      ⟨Function.update z.reg 51 (z.reg 51+1),Function.update z.mem (z.reg 51) (z.reg src)⟩ := by
  simp [push,Code.block,Code.fixedEval,Code.evalNat,addressOp,one]

private theorem push_safe (src : Reg) (p : Arg → ℕ) (z : NatState) {w : ℕ}
    (one : z.reg 1 = 1) (room : z.reg 51+1 < 2^w) : (push src).fixedSafe w p z := by
  simp [push,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,addressOpFits,one,room]

private theorem lit_eval (x w : ℕ) (p : Arg → ℕ) (z : NatState)
    (one : z.reg 1 = 1) (unit : z.reg 57 = 1) (fits : x < 2^w) :
    (pushLiteral x).fixedEval p z = ⟨Function.update (Function.update z.reg 58 x) 51 (z.reg 51+1),
      Function.update z.mem (z.reg 51) x⟩ := by
  simp (config := {decide:=true}) [pushLiteral,Code.fixedEval,(literal_word_effect x w p z unit fits).2,push_eval,one]

private theorem lit_safe (x w : ℕ) (p : Arg → ℕ) (z : NatState)
    (one : z.reg 1 = 1) (unit : z.reg 57 = 1) (fits : x < 2^w) (room : z.reg 51+1 < 2^w) :
    (pushLiteral x).fixedSafe w p z := by
  obtain ⟨safe,value⟩ := literal_word_effect x w p z unit fits
  simp (config := {decide:=true}) [pushLiteral,Code.fixedSafe,value,safe,push_safe,one,room]

private theorem secondary_eval (p : Arg → ℕ) (z : NatState) :
    (CubeLengths.field 9 0).fixedEval p z =
      ⟨Function.update (Function.update (Function.update z.reg 63 0) 62 (z.mem (p 0+63)))
        9 (z.mem (z.mem (p 0+63))),z.mem⟩ := by
  simp (config := {decide:=true}) [CubeLengths.field,Code.block,Code.fixedEval,Code.evalNat,addressOp,readFrame_fixedEval]
  funext j
  by_cases h9 : j = 9 <;> by_cases h62 : j = 62 <;> by_cases h63 : j = 63 <;> simp_all

private theorem secondary_safe (p : Arg → ℕ) (z : NatState) (w : ℕ)
    (hf : p 0+63 < 2^w) (hh : z.mem (p 0+63) < 2^w) : (CubeLengths.field 9 0).fixedSafe w p z := by
  simp (config := {decide:=true}) [CubeLengths.field,Code.block,readFrame,Code.fixedSafe,Code.safeReadOnly,Code.fixedEval,
    Code.evalNat,addressOpFits,addressOp,hf,hh]
  omega

/-- The eight table entries give exactly the packet tally's checked header. -/
theorem metadataWords_header (n K h row head s : ℕ) (m : ℕ → ℕ) :
    PacketTally.Header (Constants.image head (metadataWords n K h row head s) m) head n K h row (head+8) s := by
  have field (k : Fin 8) := Constants.image_at head (metadataWords n K h row head s) m
    (⟨k.val,k.isLt⟩ : Fin (metadataWords n K h row head s).length)
  exact ⟨field 0,field 1,field 2,field 3,field 4,field 5,field 6,field 7⟩

/-- The local row's descriptor writer fetches the true H[0], issues all eight consecutive
stores, restores the descriptor and subtotal pointers, and leaves all other addresses alone.
The two actual frame reads are below the descriptor reservation. -/
theorem metadata_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (r : Bank w) (m : Memory w)
    (n K h s base trials radix stride header row : ℕ)
    (one : readings r 1 = 1) (dim : readings r 5 = n) (bits : readings r 8 = selectorWidth n K h)
    (count : readings r 9 = Fintype.card (Selector n K h)) (rad : readings r 11 = radix)
    (span : readings r 16 = stride) (bank : readings r 17 = base) (steps : readings r 19 = trials)
    (unit : readings r 57 = 1)
    (primary : readings m ((pub 0).val+63) = header) (secondary : readings m header = row)
    (primaryBefore : (pub 0).val+63 < metadataHead base trials radix stride)
    (headerBefore : header < metadataHead base trials radix stride)
    (productFit : trials*radix < 2^w)
    (room : metadataHead base trials radix stride + 8 + h < 2^w)
    (edgesFit : Fintype.card (Edge (n+1)) < 2^w) (axesFit : n+1 < 2^w) (sFit : s < 2^w) :
    let head := metadataHead base trials radix stride
    BoundedRun pub mac (metadata n h s) r m (metadata n h s).slots (fun z =>
      z.reg 8 = head ∧ z.reg 9 = row ∧ PacketTally.Header z.mem head n K h row (head+8) s ∧
      (∀ a, a < head ∨ head+8 ≤ a → z.mem a = readings m a) ∧
      (∀ j : Reg, j ∉ ([8,9,50,51,53,58,62,63] : List Reg) → z.reg j = readings r j)) := by
  intro head
  let p := readings pub
  let st := NatState.ofWords r m
  have r8 : st.reg 8 = selectorWidth n K h := bits
  have r9 : st.reg 9 = Fintype.card (Selector n K h) := count
  have r11 : st.reg 11 = radix := rad
  have r16 : st.reg 16 = stride := span
  have r17 : st.reg 17 = base := bank
  have r19 : st.reg 19 = trials := steps
  have r1 : st.reg 1 = 1 := one
  have r57 : st.reg 57 = 1 := unit
  have r5 : st.reg 5 = n := dim
  let A := p 0+63
  have hA : A < head := primaryBefore
  have hH : header < head := headerBefore
  have atA : st.mem A = header := primary
  have atH : st.mem header = row := secondary
  have hRoom : head+8+h < 2^w := room
  have space (k : ℕ) (hk : k ≤ 8) : head+k < 2^w := by omega
  have noA (k : ℕ) : A ≠ head+k := by omega
  have noH (k : ℕ) : header ≠ head+k := by omega
  have termEq : base+trials*radix*stride = head := rfl
  have mulFit : trials*radix*stride < 2^w := by omega
  have fitH : h < 2^w := by omega
  have fitA : A < 2^w := by omega
  have fitHeader : header < 2^w := by omega
  have rd (z : NatState) := secondary_eval p z
  have lv (x : ℕ) (z : NatState) := lit_eval x w p z
  have ls (x : ℕ) (z : NatState) := lit_safe x w p z
  simp at edgesFit
  have hv : 8 < 2^w := by omega
  have headFit : head < 2^w := by omega
  have belowA : A ≠ head := Nat.ne_of_lt hA
  have belowH : header ≠ head := Nat.ne_of_lt hH
  have aeq : p 0+63 = A := rfl
  have safe : (metadata n h s).fixedSafe w p st := by
    simp (config := {decide:=true,maxDischargeDepth:=20}) [metadata,beginHeader,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,addressOpFits,addressOp,push_eval,push_safe,lv,ls,rd,secondary_safe,r1,r5,r8,r9,r11,r16,r17,r19,r57,Nat.add_assoc,
      termEq,aeq,atA,atH,belowA,belowH,noA,noH,space,headFit,productFit,mulFit,hv,fitH,fitA,fitHeader,edgesFit,axesFit,sFit]
  obtain ⟨es,t,mt,run,cost,out⟩ := (metadata n h s).runFixed pub mac r m safe
  have eval : NatState.ofWords t mt = (metadata n h s).fixedEval p st := out
  let ws := metadataWords n K h row head s
  have results : (NatState.ofWords t mt).reg 8 = head ∧ (NatState.ofWords t mt).reg 9 = row ∧
      (NatState.ofWords t mt).mem = Constants.image head ws st.mem := by
    rw [eval]
    simp (config := {decide:=true,maxDischargeDepth:=20}) [metadata,beginHeader,Code.block,Code.fixedEval,Code.evalNat,addressOp,push_eval,
      lv,rd,r1,r5,r8,r9,r11,r16,r17,r19,r57,Nat.add_assoc,termEq,aeq,atA,atH,belowA,belowH,noA,noH,fitH,edgesFit,sFit,
      ws,metadataWords,Constants.image]
  obtain ⟨out8,out9,image⟩ := results
  refine ⟨es,t,mt,run,cost,out8,out9,image ▸ metadataWords_header n K h row head s st.mem,?_,?_⟩
  · intro a ha
    rw [image]
    exact Constants.image_outside head ws _ _ ha
  · intro j hj
    have keepsLit (bs : List Bool) (hn : j ≠ 58) : (literal bs).keeps j = true := by
      induction bs with
      | nil => simpa only [literal,Code.keeps,decide_eq_true_eq] using hn
      | cons b bs ih => cases b <;> simp [literal,Code.keeps,ih,hn]
    have ne := hj
    simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at ne
    obtain ⟨h8,h9,h50,h51,h53,h58,h62,h63⟩ := ne
    apply congrArg Fin.val (run.keepsReg ?_)
    simp [metadata,beginHeader,Code.block,push,pushLiteral,CubeLengths.field,readFrame,Code.keeps,
      h8,h9,h50,h51,h53,h62,h63,keepsLit _ h58]

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowPrime
section
/-! # Installing both scalar and packet trial parameters for a local declaration row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally BorderVNP.Cube.Physical.Owned
open OwnedRowSetup

/-- Native setup keeps both radix systems, their common endpoints, the
caller vertex cursor and the selector metadata used in the eight-word header. -/
structure Primed (l : Layout) (n b h K s i lo hi vertex : ℕ) (r : Reg → ℕ) : Prop where
  zero : r 0 = 0
  one : r 1 = 1
  two : r 2 = 2
  dim : r 5 = n
  tail : r 6 = l.d^n
  place : r 7 = l.d^i
  width : r 8 = selectorWidth n K h
  count : r 9 = Fintype.card (Selector n K h)
  radix : r 10 = l.d
  square : r 11 = l.d*l.d
  squarePlace : r 12 = (l.d*l.d)^i
  blocks : r 13 = l.blocks
  left : r 14 = lo
  right : r 15 = hi
  stride : r 16 = bankWidth n b h K s
  bank : r 17 = l.bank
  cursor : r 18 = 0
  trials : r 19 = packetTrials n l.d l.blocks
  bits : r 21 = l.blocks*l.bc
  literalOne : r 57 = 1
  saved : r 61 = vertex

private theorem parametersOne {w n b h K s : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {v y : Bank w} {mv my : Memory w} {es : List (TeamRAM.Event w)}
    (run : Runs pub mac (parameters n b h K s) v mv es y my) (hw : 1 < 2^w) : readings y 57 = 1 := by
  let tail := Code.block [Constants.literal (Constants.digits (selectorWidth n K h)),.copy 8 58,
    Constants.literal (Constants.digits (Fintype.card (Selector n K h))),.copy 9 58,
    Constants.literal (Constants.digits (bankWidth n b h K s)),.copy 16 58]
  have keep (ds : List Bool) : (Constants.literal ds).keeps 57 = true := by
    induction ds with
    | nil => rfl
    | cons b bs ih => cases b <;> simp [Constants.literal,Code.keeps,ih]
  have kt : tail.keeps 57 = true := by simp (config := {decide := true}) [tail,Code.block,Code.keeps,keep]
  change Runs pub mac (.seq (.constant 57 1) tail) _ _ _ _ _ at run
  cases run with
  | atom ha _ _ => cases ha
  | seq f t =>
    have fixed := ((Code.constant 57 1).runFixed pub mac v mv hw).asTest (by decide)
    have e := (fixed.sound f).2
    exact (congrArg Fin.val (t.keepsReg kt)).trans (by simpa [Code.fixedEval,Code.evalNat,NatState.ofWords,readings] using
      (congrArg (fun z : NatState => z.reg 57) e))

/-- Native execution of the common prefix for strict and diagonal rows. -/
theorem prime_run {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (l : Layout) (i : Fin (n+1)) (lo hi : Fin l.d) (b h K s : ℕ)
    (loaded : l.Loaded n (readings pub) (readings m)) (fit : l.Fits w n (readings pub 0))
    (trials : packetTrials n l.d l.blocks < 2^w) (widthFit : selectorWidth n K h < 2^w)
    (countFit : Fintype.card (Selector n K h) < 2^w) (strideFit : bankWidth n b h K s < 2^w)
    (h0 : readings r 0 = 0) (h1 : readings r 1 = 1) (axis : readings r 4 = i.val)
    (left : readings r 14 = lo.val) (right : readings r 15 = hi.val) :
    BoundedRun pub mac (prime n b h K s) r m (prime n b h K s).slots
      (fun z => Primed l n b h K s i.val lo.val hi.val (readings r 7) z.reg ∧ z.mem = readings m) := by
  apply (prepare_run pub mac r m l i loaded fit h0 h1 axis).seq
  rintro t mt ⟨hp,hold,hm⟩
  apply (snapshot.runFixed pub mac t mt (by simp [snapshot,Code.block,Code.fixedSafe,Code.safeReadOnly])).seq
  rintro u mu hu
  have moved : readings u = (snapshot.fixedEval (readings pub) (.ofWords t mt)).reg := congrArg NatState.reg hu
  have mm : readings mu = readings mt := congrArg NatState.mem hu
  have keep (j : Reg) (h61 : j ≠ 61) (h6 : j ≠ 6) (h7 : j ≠ 7) : readings u j = readings t j := by
    simp [moved,snapshot,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,h61,h6,h7]
  have u6 : readings u 6 = l.d^n := by simpa (config := {decide := true})
    [moved,snapshot,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords] using hp.labels
  have u7 : readings u 7 = l.d^i.val := by simpa (config := {decide := true})
    [moved,snapshot,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords] using hp.place
  have u61 : readings u 61 = readings r 7 := by simpa (config := {decide := true})
    [moved,snapshot,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords] using hold 7 (by decide)
  have hiPow := Nat.pow_le_pow_right (Nat.zero_lt_of_lt lo.isLt) (by omega : i.val ≤ n)
  have place : l.d^i.val*l.d^i.val < 2^w := (Nat.mul_le_mul hiPow hiPow).trans_lt fit.endpoints
  have bound : singlePairTrials n l.d*l.blocks*2 = packetTrials n l.d l.blocks := by
    simp only [singlePairTrials,packetTrials,mul_pow]; ac_rfl
  have cnt : singlePairTrials n l.d*l.blocks*2 < 2^w := bound ▸ trials
  have h10 := (keep 10 (by decide) (by decide) (by decide)).trans hp.radix
  have h12 := (keep 12 (by decide) (by decide) (by decide)).trans hp.place
  have h13 := (keep 13 (by decide) (by decide) (by decide)).trans hp.blocks
  have h19 := (keep 19 (by decide) (by decide) (by decide)).trans hp.trials
  have h2 := (keep 2 (by decide) (by decide) (by decide)).trans hp.two
  have safe : packetRadices.fixedSafe w (readings pub) (.ofWords u mu) := by
    simp (config := {decide := true}) [packetRadices,Code.block,Code.fixedSafe,Code.fixedEval,Code.evalNat,
      Code.safeReadOnly,addressOp,addressOpFits,NatState.ofWords,h10,h12,h13,h19,h2,place,fit.square,cnt]
    omega
  apply (packetRadices.runFixed pub mac u mu safe).seq
  rintro v mv hv
  have regs : readings v = (packetRadices.fixedEval (readings pub) (.ofWords u mu)).reg :=
    congrArg NatState.reg hv
  have vm : readings mv = readings mu := congrArg NatState.mem hv
  have kv (j : Reg) (j11 : j ≠ 11) (j12 : j ≠ 12) (j19 : j ≠ 19) : readings v j = readings u j := by
    simp [regs,packetRadices,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,j11,j12,j19]
  have v11 : readings v 11 = l.d*l.d := by
    simp (config := {decide := true}) [regs,packetRadices,Code.block,Code.fixedEval,Code.evalNat,addressOp,NatState.ofWords,h10]
  have v12 : readings v 12 = (l.d*l.d)^i.val := by
    simp (config := {decide := true}) [regs,packetRadices,Code.block,Code.fixedEval,Code.evalNat,addressOp,NatState.ofWords,h12,mul_pow]
  have v19 : readings v 19 = packetTrials n l.d l.blocks := by
    simp (config := {decide := true}) [regs,packetRadices,Code.block,Code.fixedEval,Code.evalNat,addressOp,NatState.ofWords,h19,h13,h2,bound]
  have hw : 1 < 2^w := by have := fit.primary; omega
  obtain ⟨es,y,my,run,cap,res⟩ := parameters_run pub mac v mv n b h K s widthFit countFit strideFit hw
  obtain ⟨width,count,stride,ky,ym⟩ := res
  have litOne : readings y 57 = 1 := by
    exact parametersOne run hw
  refine ⟨es,y,my,run,cap,?_,ym.trans (vm.trans (mm.trans hm))⟩
  constructor
  all_goals try first | exact width | exact count | exact stride | exact litOne
  all_goals rw [ky _ (by decide) (by decide) (by decide) (by decide) (by decide)]
  all_goals try first | exact v11 | exact v12 | exact v19
  all_goals rw [kv _ (by decide) (by decide) (by decide)]
  all_goals try first | exact u6 | exact u7 | exact u61
  all_goals rw [keep _ (by decide) (by decide) (by decide)]
  all_goals first
    | exact hp.two | exact hp.dim | exact hp.radix | exact hp.blocks | exact hp.bank
    | exact hp.cursor | exact hp.bits | exact (hold _ (by decide)).trans h0 | exact (hold _ (by decide)).trans h1
    | exact (hold _ (by decide)).trans left | exact (hold _ (by decide)).trans right

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0309x2
section


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedVertexEmit
section
/-! # Validating and emitting one team-owned packet's vertex references

The callback reads the selected term from the packet bank, inserts the
group bit in every local vertex rank, writes three-word references, and
advances the output cursor by the exact number of words written.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedVertex

open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.Physical.VertexIndex VPVNP.BurstRAM

/-- Copy the persistent group, coordinate, dimension and output cursor to
the scratch inputs of the half-cube writer. -/
def moveShape : Code := .block [.copy 39 3,.copy 40 4,.copy 48 5,.copy 47 7]

/-- Advance the directory cursor by three words for each vertex just written. -/
def advanceDirectory : Code := .block [
  .constant 50 3, .binary .mul 50 50 46, .binary .add 7 7 50]

/-- Prepare and write the half-cube once its selector has passed validation. -/
def emitDecoded : Code := .seq moveShape (.seq prepareShape (.seq pass advanceDirectory))

/-- Full native callback for an owned packet, beginning with its actual bit prefix. -/
def emitPacket : Code := .seq SelectorRead.reader emitDecoded

/-- Tick allowance including selector validation, shape, all three stores per
vertex, and the final cursor advance. -/
def emitPacketCost (n width : ℕ) : ℕ :=
  SelectorRead.init.slots+width*(SelectorRead.step.slots+1)+1+(requireLt 43 42).slots +
    (4+(shapeSetup.slots+n*(shapeBody.slots+1)+1+(15*2^n+5+3)))

variable {w n d blocks : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

private theorem advance_run (s : Bank w) (m : Memory w) {out count : ℕ}
    (cursor : readings s 7 = out) (len : readings s 46 = count) (small : 3 < 2^w)
    (fit : out+3*count < 2^w) :
    BoundedRun pub macros advanceDirectory s m 3 (fun z => z.reg 7 = out+3*count ∧ z.mem = readings m) := by
  have prod : 3*count < 2^w := by omega
  have safe : advanceDirectory.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [advanceDirectory,Code.block,Code.fixedSafe,Code.safeReadOnly,
      Code.fixedEval,Code.evalNat,addressOp,addressOpFits,NatState.ofWords,small,len,cursor,prod,fit]
  apply (advanceDirectory.runFixed pub macros s m safe).mono (by decide)
  intro z hz
  subst z
  simp (config := {decide := true}) [advanceDirectory,Code.block,Code.fixedEval,Code.evalNat,addressOp,
    NatState.ofWords,len,cursor]

private theorem decoded_run (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool)
    (s : Bank w) (m : Memory w) {bank out sel : ℕ}
    (upper : readings s 15 = (p.1.1 i).val.2.val) (ori : readings s 25 = p.1.2.toNat)
    (group : readings s 3 = (groupSymbol p i high).val) (coord : readings s 4 = i.val)
    (dim : readings s 5 = n) (base : readings s 24 = bank) (cursor : readings s 7 = out)
    (term : readings s 43 = sel) (fit : out+3*2^n < 2^w)
    (indices : 2^(n+1) ≤ 2^w) (small : 3 < 2^w) :
    BoundedRun pub macros emitDecoded s m
      (4+(shapeSetup.slots+n*(shapeBody.slots+1)+1+(15*2^n+5+3))) fun z =>
      z.reg 7 = out+3*2^n ∧
      z.mem = image out bank sel (2^i.val) (ownerBit i p.1.2 high).toNat (readings m) (2^n) := by
  have safe : moveShape.fixedSafe w (readings pub) (.ofWords s m) := by simp [moveShape,Code.block,Code.fixedSafe,Code.safeReadOnly]
  apply (moveShape.runFixed pub macros s m safe).seq
  intro u mu hu
  have hl (r : Reg) (hr : r.val < 39) : readings u r = readings s r := by
    exact (congrArg (fun z : NatState => z.reg r) hu).trans
      (moveShape.fixedEval_protected _ _ (by decide) _ hr)
  have data : readings u 39 = readings s 3 ∧ readings u 40 = readings s 4 ∧
      readings u 48 = readings s 5 ∧ readings u 47 = readings s 7 ∧
      readings u 43 = readings s 43 ∧ readings mu = readings m := by
    change (NatState.ofWords u mu).reg 39 = _ ∧ (NatState.ofWords u mu).reg 40 = _ ∧
      (NatState.ofWords u mu).reg 48 = _ ∧ (NatState.ofWords u mu).reg 47 = _ ∧
      (NatState.ofWords u mu).reg 43 = _ ∧ (NatState.ofWords u mu).mem = _
    rw [hu]
    simp (config := {decide := true}) [moveShape,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords]
  obtain ⟨g,c,e,o,tr,mem⟩ := data
  have cap : 2^n < 2^w := by omega
  have shape := prepareShape_run pub macros p i high u mu ((hl 15 (by decide)).trans upper)
    ((hl 25 (by decide)).trans ori) (g.trans group) (c.trans coord) (e.trans dim) cap (by omega)
  apply shape.seq
  rintro v mv ⟨scale,digit,count,hm,keep,output⟩
  have bank' : (v 24).val = bank := (keep 24 (by decide)).trans ((hl 24 (by decide)).trans base)
  have sel' : (v 43).val = sel := (keep 43 (by decide)).trans (tr.trans term)
  have out' : (v 47).val = out := output.trans (o.trans cursor)
  change readings mv = readings mu at hm
  have run := pass_run pub macros i (ownerBit i p.1.2 high) v mv scale digit count
    (by rw [out']; exact fit.le) indices small
  apply run.seq
  rintro t mt ⟨img,low⟩
  have pointer := (low 7 (by decide)).trans ((keep 7 (by decide)).trans ((hl 7 (by decide)).trans cursor))
  have length := (low 46 (by decide)).trans count
  apply (advance_run t mt pointer length small fit).mono le_rfl
  intro z hz
  rw [bank',sel',out',hm,mem] at img
  exact ⟨hz.1,hz.2.trans img⟩

/-- A genuine returning packet callback exists precisely for a valid selector
prefix. Its memory image records that exact selected term and every vertex
of the incident group, and its output cursor advances by `3 * 2^n`. -/
theorem emitPacket_run (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool)
    (s : Bank w) (m : Memory w) {bank out width count : ℕ}
    (upper : readings s 15 = (p.1.1 i).val.2.val) (ori : readings s 25 = p.1.2.toNat)
    (group : readings s 3 = (groupSymbol p i high).val) (coord : readings s 4 = i.val)
    (dim : readings s 5 = n) (base : readings s 24 = bank) (cursor : readings s 7 = out)
    (bits : readings s 41 = width) (choices : readings s 42 = count)
    (word : width ≤ w) (input : bank+width ≤ 2^w) (fit : out+3*2^n < 2^w)
    (indices : 2^(n+1) ≤ 2^w) (small : 3 < 2^w) :
    TestRun pub macros emitPacket s m (emitPacketCost n width)
      (SelectorRead.Valid (readings m) bank width count) fun z =>
        z.reg 7 = out+3*2^n ∧
        z.mem = image out bank (SelectorRead.decoded (readings m) bank width).val
          (2^i.val) (ownerBit i p.1.2 high).toNat (readings m) (2^n) ∧
        (∀ j : Reg, j.val < 24 → j ≠ 7 → z.reg j = readings s j) ∧
        z.reg 41 = width ∧ z.reg 42 = count := by
  let sel := (SelectorRead.decoded (readings m) bank width).val
  let Q (z : NatState) := z.reg 7 = out+3*2^n ∧ z.mem =
    image out bank sel (2^i.val) (ownerBit i p.1.2 high).toNat (readings m) (2^n)
  have r := SelectorRead.reader_run (pub := pub) (mac := macros) s m bank width count base bits choices
    (by omega) word input
  have tail u mu (h : (NatState.ofWords u mu).mem = readings m ∧ readings u 43 = sel ∧
      ∀ j, ¬ SelectorRead.Scratch j → readings u j = readings s j) :
      TestRun pub macros emitDecoded u mu
        (4+(shapeSetup.slots+n*(shapeBody.slots+1)+1+(15*2^n+5+3))) True Q := by
    obtain ⟨mem,rank,keep⟩ := h
    apply ((decoded_run p i high u mu ((keep 15 (by unfold SelectorRead.Scratch; decide)).trans upper)
      ((keep 25 (by unfold SelectorRead.Scratch; decide)).trans ori) ((keep 3 (by unfold SelectorRead.Scratch; decide)).trans group)
      ((keep 4 (by unfold SelectorRead.Scratch; decide)).trans coord) ((keep 5 (by unfold SelectorRead.Scratch; decide)).trans dim)
      ((keep 24 (by unfold SelectorRead.Scratch; decide)).trans base) ((keep 7 (by unfold SelectorRead.Scratch; decide)).trans cursor)
      rank fit indices small).mono le_rfl ?_).asTest (by decide)
    rintro z ⟨hz,himg⟩
    exact ⟨hz,himg.trans (congrArg (fun mm => image out bank sel (2^i.val)
      (ownerBit i p.1.2 high).toNat mm (2^n)) mem)⟩
  have checked := (r.seq tail).mono (Nat.le_refl _)
    (show SelectorRead.Valid (readings m) bank width count ∧ True ↔ SelectorRead.Valid (readings m) bank width count by simp)
    (fun _ (hq : Q _) => hq)
  have preserved : ∀ j : Reg, (j.val < 24 ∧ j ≠ 7 ∨ j = 41 ∨ j = 42) →
      emitPacket.keeps j = true := by decide
  have post {es t mt} (run : Runs pub macros emitPacket s m es t mt) (hq : Q (.ofWords t mt)) :=
    And.intro hq.1 (And.intro hq.2 (And.intro (fun j hj hne =>
      congrArg Fin.val (run.keepsReg (preserved j (.inl ⟨hj,hne⟩)))) (And.intro
      ((congrArg Fin.val (run.keepsReg (preserved 41 (.inr (.inl rfl))))).trans bits)
      ((congrArg Fin.val (run.keepsReg (preserved 42 (.inr (.inr rfl))))).trans choices))))
  constructor
  · intro valid
    obtain ⟨es,t,mt,run,cap,hq⟩ := checked.complete valid
    exact ⟨es,t,mt,run,cap,post run hq⟩
  · intro es t mt run
    obtain ⟨valid,hq⟩ := checked.sound run
    exact ⟨valid,post run hq⟩

end RoutingISA.OwnedVertex

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedVertexCallback
section
/-! # Restoring static selector widths inside the owned packet scan

The persistent loop bank carries the selector width and range in registers
8 and 9. Two copies install them for the checked reader before the callback.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedVertex

open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.Physical.VertexIndex VPVNP.BurstRAM

/-- Copy the preserved selector dimensions to the selector reader's registers. -/
def selectorShape : Code := .seq (.copy 41 8) (.copy 42 9)

/-- Full owned-row callback with the static width and count restored. -/
def vertexCallback : Code := .seq selectorShape emitPacket

/-- Reading, validating and emitting the selected vertices costs two width
copies in addition to the selector-and-writer cost. The output bank starts at
the old cursor, and all persistent words other than the new cursor survive. -/
theorem vertexCallback_run {w n d blocks : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool) (s : Bank w) (m : Memory w)
    {bank out width count : ℕ}
    (upper : readings s 15 = (p.1.1 i).val.2.val) (ori : readings s 25 = p.1.2.toNat)
    (group : readings s 3 = (groupSymbol p i high).val) (coord : readings s 4 = i.val)
    (dim : readings s 5 = n) (base : readings s 24 = bank) (cursor : readings s 7 = out)
    (bits : readings s 8 = width) (choices : readings s 9 = count)
    (word : width ≤ w) (input : bank+width ≤ 2^w) (fit : out+3*2^n < 2^w)
    (indices : 2^(n+1) ≤ 2^w) (small : 3 < 2^w) :
    TestRun pub macros vertexCallback s m (2+emitPacketCost n width)
      (SelectorRead.Valid (readings m) bank width count) fun z =>
        z.reg 7 = out+3*2^n ∧
        z.mem = image out bank (SelectorRead.decoded (readings m) bank width).val
          (2^i.val) (ownerBit i p.1.2 high).toNat (readings m) (2^n) ∧
        ∀ j : Reg, j.val < 24 → j ≠ 7 → z.reg j = readings s j := by
  have init := (selectorShape.runFixed pub macros s m ⟨trivial,trivial⟩).asTest (by decide)
  have tail u mu (h : NatState.ofWords u mu = selectorShape.fixedEval (readings pub) (.ofWords s m)) :
      TestRun pub macros emitPacket u mu (emitPacketCost n width)
        (SelectorRead.Valid (readings m) bank width count) fun z =>
        z.reg 7 = out+3*2^n ∧
        z.mem = image out bank (SelectorRead.decoded (readings m) bank width).val
          (2^i.val) (ownerBit i p.1.2 high).toNat (readings m) (2^n) ∧
        ∀ j : Reg, j.val < 24 → j ≠ 7 → z.reg j = readings s j := by
    have keep j (hj : j.val < 41) : readings u j = readings s j :=
      (congrArg (fun z : NatState => z.reg j) h).trans (selectorShape.fixedEval_protected _ _ (by decide) j hj)
    have data : (NatState.ofWords u mu).reg 41 = width ∧ (NatState.ofWords u mu).reg 42 = count ∧
        (NatState.ofWords u mu).mem = readings m := by
      rw [h]
      simp (config := {decide := true}) [selectorShape,Code.fixedEval,Code.evalNat,NatState.ofWords,bits,choices]
    have hm : readings mu = readings m := data.2.2
    have run := emitPacket_run (pub := pub) (macros := macros) p i high u mu ((keep 15 (by decide)).trans upper)
      ((keep 25 (by decide)).trans ori) ((keep 3 (by decide)).trans group)
      ((keep 4 (by decide)).trans coord) ((keep 5 (by decide)).trans dim)
      ((keep 24 (by decide)).trans base) ((keep 7 (by decide)).trans cursor)
      data.1 data.2.1 word input fit indices small
    apply run.mono le_rfl (by rw [hm])
    rintro z ⟨hz,img,stable,_,_⟩
    exact ⟨hz,hm ▸ img,fun j hj hne => (stable j hj hne).trans (keep j (by omega))⟩
  exact (init.seq tail).mono le_rfl (by simp) (fun _ h => h)

end RoutingISA.OwnedVertex

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedVertexFold
section
/-! # The packed directory after each owned packet trial

A successful row trial appends exactly one half-cube at the current cursor.
Failed digit trials leave both the cursor and the directory alone. The
resulting initial segment preserves every word below the output bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedVertex

open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.Physical.Owned Cube.Physical.VertexIndex

variable {n d blocks : ℕ}

/-- Bank address of the actual packet at its globally stable ordinal. -/
def bankAt (base stride : ℕ) (p : Packet n d blocks) := base + packetIndex p * stride

/-- Optional local trial, also defined past the end of the finite counter for
the natural prefix recursion. -/
def packetAtNat (i : Fin (n+1)) (pair : Symbols d) (k : ℕ) : Option (Packet n d blocks) :=
  if hk : k < packetTrials n d blocks then packetTrial i pair ⟨k,hk⟩ else none

/-- Append one packet using the original selector bank and the directory
memory accumulated from earlier packets. -/
def appendPacket (i : Fin (n+1)) (high : Bool) (base stride width : ℕ) (initial : ℕ → ℕ)
    (p : Packet n d blocks) (z : ℕ × (ℕ → ℕ)) : ℕ × (ℕ → ℕ) :=
  let bank := bankAt base stride p
  let selector := (SelectorRead.decoded initial bank width).val
  (z.1+3*2^n, image z.1 bank selector (2^i.val) (ownerBit i p.1.2 high).toNat z.2 (2^n))

/-- Cursor and physical shared memory after the first `k` local row trials. -/
def rowImage (i : Fin (n+1)) (pair : Symbols d) (high : Bool) (base stride width out : ℕ)
    (initial : ℕ → ℕ) : ℕ → ℕ × (ℕ → ℕ)
  | 0 => (out,initial)
  | k+1 =>
    let z := rowImage i pair high base stride width out initial k
    match packetAtNat (blocks := blocks) i pair k with
    | some p => appendPacket i high base stride width initial p z
    | none => z

/-- An owned row's cursor advances monotonically, and the input bank below
the output interval retains all its words. -/
theorem rowImage_frame (i : Fin (n+1)) (pair : Symbols d) (high : Bool) (base stride width out : ℕ)
    (initial : ℕ → ℕ) (k : ℕ) :
    let z := rowImage (blocks := blocks) i pair high base stride width out initial k
    out ≤ z.1 ∧ ∀ addr < out, z.2 addr = initial addr := by
  induction k with
  | zero => exact ⟨le_rfl,fun _ _ => rfl⟩
  | succ k ih =>
    dsimp only at ih ⊢
    rw [rowImage]
    cases h : packetAtNat (blocks := blocks) i pair k with
    | none => exact ih
    | some p =>
      refine ⟨Nat.le_add_right_of_le ih.1, fun a ha => ?_⟩
      exact (image_outside _ _ _ _ _ _ _ a (.inl (ha.trans_le ih.1))).trans (ih.2 a ha)

/-- Addresses past the current append cursor retain the original word. -/
theorem rowImage_above (i : Fin (n+1)) (pair : Symbols d) (high : Bool) (base stride width out : ℕ)
    (initial : ℕ → ℕ) (k : ℕ) :
    let z := rowImage (blocks := blocks) i pair high base stride width out initial k
    ∀ addr, z.1 ≤ addr → z.2 addr = initial addr := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    dsimp only at ih ⊢
    rw [rowImage]
    cases h : packetAtNat (blocks := blocks) i pair k with
    | none => exact ih
    | some p =>
      intro a ha
      exact (image_outside _ _ _ _ _ _ _ a (.inr ha)).trans (ih a ((Nat.le_add_right ..).trans ha))

/-- Once a packet is selected its row order, orientation and global bank address
agree with the arithmetic callback inputs at that counter. -/
theorem selected_fields (i : Fin (n+1)) (pair : Symbols d)
    (t : Fin (packetTrials n d blocks)) (h : packetTrialValid t) :
    let p := (packetRowEquiv i pair ⟨t,h⟩).val
    packetAtNat i pair t.val = some p ∧ p.1.1 i = pair ∧
    p.1.2.toNat = t.val/blocks%2 ∧
    trialPacketIndex d ((d*d)^i.val) blocks pair.val.1.val pair.val.2.val t.val = packetIndex p := by
  refine ⟨by simp [packetAtNat,packetTrial,t.isLt,h],(packetRowEquiv i pair ⟨t,h⟩).property,?_,
    trialPacketIndex_eq i pair ⟨t,h⟩⟩
  change (packetDigits n d blocks t).1.2.toNat = _
  rw [(packetDigits_values t).2.1]
  have hr := Nat.mod_lt (t.val / blocks) (by decide : 0 < 2)
  by_cases he : t.val/blocks%2 = 1
  · simp [he]
  · simp [he]; omega

/-- Selectors in any unchanged prefix have the same validity test and decoded rank. -/
theorem selector_read_congr {x y : ℕ → ℕ} {base width count : ℕ}
    (agree : ∀ j < width, x (base+j) = y (base+j)) :
    SelectorRead.decoded x base width = SelectorRead.decoded y base width ∧
    (SelectorRead.Valid x base width count ↔ SelectorRead.Valid y base width count) := by
  have val : SelectorRead.decoded x base width = SelectorRead.decoded y base width := by
    unfold SelectorRead.decoded
    apply congrArg
    funext j
    rw [agree j.val j.isLt]
  refine ⟨val,?_⟩
  unfold SelectorRead.Valid
  rw [val]
  exact and_congr_left' (forall_congr' fun j => imp_congr_right fun hj => by rw [agree j hj])

end RoutingISA.OwnedVertex

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedScatterShape
section
/-! # Reading the selected cube packet and its owner before scattering -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA RoutingISA.OwnedVertex Physical Physical.VertexIndex
open VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM Tally

/-- Install the grouping symbol, its coordinate and the half-cube dimension. -/
def loadOwner : Code := .block [.copy 39 3, .copy 40 4, .copy 48 5]

/-- Decode the copied selector and compute the axis and owner keys of the body dispatcher. -/
def decodeOwner : Code := .seq OwnedVertex.selectorShape
  (.seq SelectorRead.reader (.seq loadOwner OwnedVertex.prepareShape))

/-- Cost of reading the selector and preparing the two group keys. -/
def decodeOwnerCost (n width : ℕ) : ℕ :=
  2 + (SelectorRead.init.slots + width * (SelectorRead.step.slots + 1) + 1 + (requireLt 43 42).slots) +
  3 + (shapeSetup.slots + n * (shapeBody.slots + 1) + 1)

/-- Entry words retained by the enclosing owned-row traversal. -/
structure OwnerInput {w n d blocks K h : ℕ} (p : Packet n d blocks) (i : Fin (n+1))
    (high : Bool) (r : Bank w) : Prop where
  /-- Upper endpoint symbol of this strict pair. -/
  upper : readings r 15 = (p.1.1 i).val.2.val
  /-- Orientation of this packet. -/
  orientation : readings r 25 = p.1.2.toNat
  /-- Grouping symbol of the local team. -/
  group : readings r 3 = (groupSymbol p i high).val
  /-- Grouping coordinate. -/
  axis : readings r 4 = i.val
  /-- Number of coordinates other than the grouping coordinate. -/
  dim : readings r 5 = n
  /-- Width in bits of the common selector. -/
  bits : readings r 8 = selectorWidth n K h
  /-- Number of valid common selectors. -/
  count : readings r 9 = Fintype.card (Selector n K h)

/-- The registers written by the key-decoding prefix. -/
def decodeScratch : List Reg := [39,40,41,42,43,44,45,46,48,50,51,52,53,54]

variable {w n d blocks K h : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- The selector reader and the owner calculation run without altering memory or input cursors.
The three keys are the exact ordinal, coordinate place, and local ownership bit. -/
theorem decodeOwner_run (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool)
    (u : Selector n K h) (r : Bank w) (m : Memory w) (base : ℕ)
    (entry : OwnerInput (K := K) (h := h) p i high r) (addr : readings r 24 = base)
    (stored : SelectorRead.Stored (readings m) base u)
    (fit : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w)
    (room : base + selectorWidth n K h ≤ 2^w) :
    ∃ t es, Runs pub mac decodeOwner r m es t m ∧ TraceOK es [] es.length ∧
      traceCost es ≤ decodeOwnerCost n (selectorWidth n K h) ∧
      t 43 = word w (selectorOrder n K h u).val ∧ t 44 = word w (2^i.val) ∧
      t 45 = wordBit w (ownerBit i p.1.2 high) ∧
      ∀ j : Reg, j ∉ decodeScratch → t j = r j := by
  have cube : 2^(n+1) < 2^w := (le_max_right ..).trans_lt fit
  have two : 2 < 2^w := (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ n+1)).trans_lt cube
  have half : 2^n < 2^w := (Nat.pow_le_pow_right (by decide) (Nat.le_succ n)).trans_lt cube
  let first := effect false r m OwnedVertex.selectorShape
  have start := effect_runs pub mac false r m OwnedVertex.selectorShape (by decide)
  have hbase : readings first.bank 24 = base := addr
  have hwidth : readings first.bank 41 = selectorWidth n K h := entry.bits
  have hcount : readings first.bank 42 = Fintype.card (Selector n K h) := entry.count
  obtain ⟨es,a,ma,read,costRead,mem,rank,_⟩ := SelectorRead.physical_run
    (pub := pub) (mac := mac) first.bank m base u stored hbase hwidth hcount two room
  have eqMem : ma = m := funext fun j => Fin.ext (congrFun mem j)
  subst ma
  have firstKeep (j : Reg) (hj : j.val < 39) : a j = r j := by
    have k : ∀ j : Reg, j.val < 39 → SelectorRead.reader.keeps j = true ∧
        OwnedVertex.selectorShape.keeps j = true := by decide
    exact (read.keepsReg (k j hj).1).trans (start.keepsReg (k j hj).2)
  let move := effect false a m loadOwner
  have setup := effect_runs pub mac false a m loadOwner (by decide)
  have mu : readings move.bank 15 = (p.1.1 i).val.2.val :=
    (congrArg Fin.val (firstKeep 15 (by decide))).trans entry.upper
  have mo : readings move.bank 25 = p.1.2.toNat :=
    (congrArg Fin.val (firstKeep 25 (by decide))).trans entry.orientation
  have mg : readings move.bank 39 = (groupSymbol p i high).val :=
    (congrArg Fin.val (firstKeep 3 (by decide))).trans entry.group
  have mc : readings move.bank 40 = i.val :=
    (congrArg Fin.val (firstKeep 4 (by decide))).trans entry.axis
  have md : readings move.bank 48 = n :=
    (congrArg Fin.val (firstKeep 5 (by decide))).trans entry.dim
  obtain ⟨fs,t,mt,shape,costShape,place,side,_,mem',_,_⟩ :=
    OwnedVertex.prepareShape_run pub mac p i high move.bank m mu mo mg mc md half two
  have eqMem' : mt = m := funext fun j => Fin.ext (congrFun mem' j)
  subst mt
  let tr := first.trace ++ (es ++ (move.trace ++ fs))
  have run : Runs pub mac decodeOwner r m tr t m := start.seq (read.seq (setup.seq shape))
  have all := run.unsigned_events (by decide)
  have fitWord {v : Word w} {k : ℕ} (eqn : v.val = k) : v = word w k :=
    Fin.ext (eqn.trans (word_val w k (eqn ▸ v.isLt)).symm)
  have rank' : (t 43).val = (selectorOrder n K h u).val :=
    (congrArg Fin.val ((shape.keepsReg (k := 43) (by decide)).trans
      (setup.keepsReg (k := 43) (by decide)))).trans rank
  refine ⟨t,tr,run,⟨rfl,List.flatMap_eq_nil_iff.mpr (fun e he => (all e he).1),fun e he => (all e he).2⟩,
    ?_,fitWord rank',fitWord place,fitWord side,?_⟩
  · have hc₁ : traceCost first.trace = 2 := rfl
    have hc₂ : traceCost move.trace = 3 := rfl
    simp only [tr,traceCost,VPVNP.RAMBuckets.cost_append] at *
    unfold decodeOwnerCost
    omega
  · intro j hj
    exact run.keepsReg ((by decide : ∀ j : Reg, j ∉ decodeScratch → decodeOwner.keeps j = true) j hj)

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedScatterPacket
section
/-! # Native callback scattering one selected packet in the owned-row traversal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA Physical Physical.VertexIndex VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM Tally

variable {w n d blocks b h K s : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Common, choice-free part of every path through an owned packet. -/
def ownedPrefix (n K h : ℕ) : Code := .seq (copySelectors n K h) decodeOwner

/-- Full native callback at a valid packet trial. -/
def ownedPacket (n b h K s : ℕ) : Code := .seq (ownedPrefix n K h) (scatterPacket n b h K s)

/-- Tick allowance for a packet callback with its actual radix table and reserved rectangle. -/
def ownedPacketCost (n b h K s : ℕ) : ℕ :=
  4 * selectorWidth n K h + 3 + decodeOwnerCost n (selectorWidth n K h) +
  (2 * (Fintype.card (Selector n K h) + (n+1)) + 4 * bodyWidth n b h s + 4)

/-- The physical copy of a selector stores the bits expected by the ordinary reader. -/
theorem selectorImage_stored (m : Memory w) (base : ℕ) (u : Selector n K h) (one : 1 < 2^w) :
    SelectorRead.Stored (readings (image (selectorPositions u) base m)) base u := by
  intro j
  let bit := VPVNP.RAMSerialization.wordBits _ ⟨(selectorOrder n K h u).val,
    (selectorOrder n K h u).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩ j
  have hit := image_at (selectorPositions u) base m
    ⟨j.val, by simpa only [selectorPositions,List.length_ofFn] using j.isLt⟩ (b := bit)
    (by simp [bit,selectorPositions,Position.value])
  exact (congrArg Fin.val hit).trans (word_val _ _ (bit.toNat_le.trans_lt one))

/-- The prefix contains neither nondeterministic bits nor private calls. -/
theorem ownedPrefix_deterministic : (ownedPrefix n K h).deterministic = true := by
  have prog (k : ℕ) : (program (List.replicate k .selector)).deterministic = true := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [List.replicate_succ,program,Code.deterministic,ih,Bool.and_true]
      decide
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide,prog _⟩,by decide⟩

/-- Every valid prefix returns the real selector and owner keys, leaving the two routed
cursors at the end of the selector copy and the beginning of the crossing stream. -/
theorem ownedPrefix_run (src : Set ℕ) (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool)
    (u : Selector n K h) (c : Cursor) (r : Bank w) (m : Memory w)
    (entry : OwnerInput (K := K) (h := h) p i high r) (sel : r 36 = word w c.selector)
    (cross : r 37 = word w c.crossing) (addr : readings r 24 = c.dest)
    (fit : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w)
    (room : c.dest + selectorWidth n K h ≤ 2^w)
    (input : Prepared src (selectorPositions u) c m) :
    ∃ t es, Runs pub mac (ownedPrefix n K h) r m es t (image (selectorPositions u) c.dest m) ∧
      TraceOK es [] es.length ∧ traceCost es ≤ 4*selectorWidth n K h+3+decodeOwnerCost n (selectorWidth n K h) ∧
      (advance (selectorPositions u) c).loaded t ∧ t 43 = word w (selectorOrder n K h u).val ∧
      t 44 = word w (2^i.val) ∧ t 45 = wordBit w (ownerBit i p.1.2 high) ∧
      ∀ j : Reg, j.val < 36 → t j = r j := by
  have base : r 24 = word w c.dest :=
    Fin.ext (addr.trans (word_val _ _ (addr ▸ (r 24).isLt)).symm)
  obtain ⟨a,es,copy,copied,cost,loaded,keep⟩ := copySelectors_run pub mac src u c r m sel cross base input
  let bank := image (selectorPositions u) c.dest m
  have one : 1 < 2^w := (Nat.one_le_pow (n+1) 2 (by decide)).trans_lt ((le_max_right ..).trans_lt fit)
  have safe (j : Reg) (hj : j.val < 36) : a j = r j :=
    keep j ((by decide : ∀ j : Reg, j.val < 36 → j ∉ ([36,37,38,59,60] : List Reg)) j hj)
  have owner : OwnerInput (K := K) (h := h) p i high a := by
    rcases entry with ⟨hu,ho,hg,ha,hn,hw,hk⟩
    exact ⟨(congrArg Fin.val (safe 15 (by decide))).trans hu,(congrArg Fin.val (safe 25 (by decide))).trans ho,
      (congrArg Fin.val (safe 3 (by decide))).trans hg,(congrArg Fin.val (safe 4 (by decide))).trans ha,
      (congrArg Fin.val (safe 5 (by decide))).trans hn,(congrArg Fin.val (safe 8 (by decide))).trans hw,
      (congrArg Fin.val (safe 9 (by decide))).trans hk⟩
  obtain ⟨t,fs,decode,clear,budget,key,place,side,frame⟩ := decodeOwner_run
    (pub := pub) (mac := mac) p i high u a bank c.dest owner
    ((congrArg Fin.val (safe 24 (by decide))).trans addr) (selectorImage_stored m c.dest u one) fit room
  have untouched (j : Reg) (hj : j.val < 39 ∨ j = 59) : t j = a j :=
    frame j ((by decide : ∀ j : Reg, j.val < 39 ∨ j = 59 → j ∉ decodeScratch) j hj)
  refine ⟨t,es++fs,copy.seq decode,by simpa using copied.append clear,
    (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add cost budget),?_,key,place,side,
    fun j hj => (untouched j (.inl (by omega))).trans (safe j hj)⟩
  exact ⟨(untouched 36 (by decide)).trans loaded.1,(untouched 37 (by decide)).trans loaded.2.1,
    (untouched 38 (by decide)).trans loaded.2.2.1,(untouched 59 (by decide)).trans loaded.2.2.2⟩

/-- A complete selected-packet execution produces the prescribed two-stage bank image.
Only locally owned positions consume choices; every other event has positive sign as well.
All low registers survive for the enclosing trial and symbol-row loops. -/
theorem ownedPacket_run (src : Set ℕ) (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool)
    (u : Selector n K h) (c : Cursor) (r : Bank w) (m : Memory w)
    (entry : OwnerInput (K := K) (h := h) p i high r) (sel : r 36 = word w c.selector)
    (cross : r 37 = word w c.crossing) (addr : readings r 24 = c.dest)
    (fit : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w)
    (room : c.dest + selectorWidth n K h ≤ 2^w)
    (input : Prepared src (selectorPositions u) c m)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool)
    (body : Prepared src (bodyPositions u i (ownerBit i p.1.2 high) x z) (advance (selectorPositions u) c)
      (image (selectorPositions u) c.dest m)) :
    let ps := bodyPositions u i (ownerBit i p.1.2 high) x z
    let mid := advance (selectorPositions u) c
    ∃ t es, Runs pub mac (ownedPacket n b h K s) r m es t (image ps mid.dest (image (selectorPositions u) c.dest m)) ∧
      TraceOK es ((ps.map Position.digit).flatMap Digit.choices) es.length ∧
      traceCost es ≤ ownedPacketCost n b h K s ∧ (advance ps mid).loaded t ∧
      ∀ j : Reg, j.val < 36 → t j = r j := by
  intro ps mid
  obtain ⟨a,es,pre,clear,hcost,loaded,key,place,side,keep⟩ :=
    ownedPrefix_run (pub := pub) (mac := mac) src p i high u c r m entry sel cross addr fit room input
  obtain ⟨t,fs,run,trace,budget,hfinal,frame⟩ := scatterPacket_run pub mac src u i (ownerBit i p.1.2 high) a
    (image (selectorPositions u) c.dest m) mid loaded key place side fit x z body
  refine ⟨t,es++fs,pre.seq run,by simpa using clear.append trace,
    (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add hcost budget),hfinal,?_⟩
  intro j hj
  exact (frame j ((by decide : ∀ j : Reg, j.val < 36 → j ∉ ([36,37,38,58,60] : List Reg)) j hj)).trans (keep j hj)

/-- Given its deterministic prefix, every native return has precisely the digit realization
of the dispatched owner, including the exact chronology of the prefix and the digit actions. -/
theorem ownedPacket_iff {u : Selector n K h} {i : Fin (n+1)} {owner : Bool} {r a : Bank w}
    {m ma : Memory w} {pre} (preRun : Runs pub mac (ownedPrefix n K h) r m pre a ma)
    (one : a 59 = 1) (key : a 43 = word w (selectorOrder n K h u).val)
    (place : a 44 = word w (2^i.val)) (side : a 45 = wordBit w owner)
    (fit : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w) {es t mt} :
    Runs pub mac (ownedPacket n b h K s) r m es t mt ↔
      ∃ ds : List Digit, ds.map Digit.mode = bodyModes b s u i owner ∧
        let e := result ds (Function.update a (58 : Reg) 0) ma
        es = pre ++ (List.replicate (dispatchTicks (selectorOrder n K h u) i owner) (tick w) ++ e.trace) ∧
          t = e.bank ∧ mt = e.mem := by
  constructor
  · intro whole
    obtain ⟨ls,fs,y,my,htr,head,tail⟩ := Runs.seq_iff.mp whole
    obtain ⟨rfl,rfl,rfl⟩ := head.unique_of_deterministic ownedPrefix_deterministic preRun
    obtain ⟨ds,modes,ht,bank,mem⟩ := (scatterPacket_iff u i owner _ _ one key place side fit).mp tail
    exact ⟨ds,modes,htr.trans (congrArg (_ ++ ·) ht),bank,mem⟩
  · rintro ⟨ds,modes,rfl,rfl,rfl⟩
    exact preRun.seq ((scatterPacket_iff u i owner _ _ one key place side fit).mpr ⟨ds,modes,rfl,rfl,rfl⟩)

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedScatterRealization
section
/-! # Recovering demand and supply words from a native scatter realization -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA Physical Physical.VertexIndex VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM Tally

variable {w n d blocks b h K s : ℕ}

/-- The body contains only private bits, crossing bits and unused reservations. -/
theorem body_selector_nil (u : Selector n K h) (i : Fin (n+1)) (owner : Bool)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) :
    (bodyPositions u i owner x z).filterMap Position.selectorBit = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro p hp
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hp
  cases (bodyOrder n b h s).symm k with
  | inl e => simp only [ownedPosition]; split_ifs <;> rfl
  | inr e => simp only [ownedPosition]; split_ifs <;> rfl

/-- The packet consumes its fixed selector prefix and exactly the declared crossing payload.
The destination reaches the end of its full reservation. -/
theorem ownedPacket_advance (u : Selector n K h) (i : Fin (n+1)) (owner : Bool) (c : Cursor)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) :
    advance (bodyPositions u i owner x z) (advance (selectorPositions u) c) =
      ⟨c.selector + selectorWidth n K h,c.crossing + ∑ v : Vertex (n+1), payload (onEdge s) u.2 (v,i),
        c.dest + bankWidth n b h K s⟩ := by
  rw [selectors_advance,advance_counts,body_selector_nil,body_cross_length]
  simp [bodyPositions,bankWidth,supplyBase,bodyWidth,Nat.add_assoc]

/-- Erase the value of a locally chosen bit, retaining precisely the routed source requirements. -/
def Position.routed : Position → Position
  | .localBit _ => .unused
  | p => p

private theorem ready_routed {src : Set ℕ} {p q : Position} {c : Cursor} {m : Memory w}
    (eqn : p.routed = q.routed) : p.ready src c m ↔ q.ready src c m := by
  cases p <;> cases q <;> simp_all [Position.routed,Position.ready]

private theorem next_routed {p q : Position} {c : Cursor}
    (eqn : p.routed = q.routed) : c.next p = c.next q := by
  cases p <;> cases q <;> simp_all [Position.routed,Cursor.next]

/-- Altering the private choices does not change any routed input or destination address check. -/
theorem Prepared.of_routed {src : Set ℕ} {ps qs : List Position} {c : Cursor} {m : Memory w}
    (hp : Prepared src ps c m) (eqn : ps.map Position.routed = qs.map Position.routed) : Prepared src qs c m := by
  induction ps generalizing qs c with
  | nil =>
    obtain rfl : qs = [] := by simpa using eqn.symm
    trivial
  | cons p ps ih =>
    cases qs with
    | nil => simp at eqn
    | cons q qs =>
      obtain ⟨head,tail⟩ := List.cons.inj eqn
      exact ⟨(ready_routed head).mp hp.1,next_routed (c := c) head ▸ ih hp.2 tail⟩

/-- Recover a private bit when present, using the prior field value at routed or unused slots. -/
def Digit.merge (prior : Bool) : Digit → Bool
  | .privateBit bit => bit
  | _ => prior

private theorem localDigit {d : Digit} (prior : Bool) (hm : d.mode = .privateBit) :
    Position.digit (.localBit (d.merge prior)) = d := by
  cases d <;> simp_all [Digit.mode,Digit.merge,Position.digit]

private theorem merge_keep {d : Digit} (prior : Bool) (hm : d.mode ≠ .privateBit) :
    d.merge prior = prior := by cases d <;> simp_all [Digit.mode,Digit.merge]

private theorem same_digit {p : Position} {d : Digit} (hm : d.mode = p.digit.mode) (hn : d.mode ≠ .privateBit) :
    p.digit = d := by cases p <;> cases d <;> simp_all [Digit.mode,Position.digit]

/-- Every realizable digit list specifies actual demand and supply functions, extending prior
values on all non-owned demands, crossing supplies and non-owned internal supplies. -/
theorem bodyDigits_recover (u : Selector n K h) (i : Fin (n+1)) (owner : Bool) (ds : List Digit)
    (modes : ds.map Digit.mode = bodyModes b s u i owner)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) :
    ∃ x' z', (bodyPositions u i owner x' z').map Position.digit = ds ∧
      (∀ e j, finTwoEquiv ((if e.2 then stop e.1 else start e.1) i) ≠ owner → x' e j = x e j) ∧
      (∀ e j, e.2 = i ∨ finTwoEquiv (e.1 i) ≠ owner → z' e j = z e j) ∧
      (bodyPositions u i owner x z).map Position.routed = (bodyPositions u i owner x' z').map Position.routed := by
  have known := bodyModes_eq u i owner x z
  have md := modes.trans known.symm
  have len : ds.length = bodyWidth n b h s := by simpa [bodyPositions] using congrArg List.length md
  let field (q : BodySlot n b h s) := ds[(bodyOrder n b h s q).val]'(by rw [len]; exact (bodyOrder n b h s q).isLt)
  have mode (q : BodySlot n b h s) : (field q).mode = (ownedPosition u i owner x z q).digit.mode := by
    have hit := List.ext_getElem_iff.mp md
    let k := bodyOrder n b h s q
    have h1 : k.val < (ds.map Digit.mode).length := by simpa only [List.length_map,len] using k.isLt
    have h2 : k.val < ((bodyPositions u i owner x z).map (fun p => p.digit.mode)).length := by
      simpa only [bodyPositions,List.length_map,List.length_ofFn] using k.isLt
    simpa [field,k,bodyPositions] using hit.2 k.val h1 h2
  let x' (e : Ends n) (j : Fin (h*b)) := (field (.inl (e,j))).merge (x e j)
  let pos (e : Edge (n+1)) (j : Fin (payload (onEdge s) u.2 e)) : Fin (h*s) :=
    ⟨j.val,j.isLt.trans_le (supplyWidth_le u e s)⟩
  let z' (e : Edge (n+1)) (j : Fin (payload (onEdge s) u.2 e)) := (field (.inr (e,pos e j))).merge (z e j)
  have xd (e : Ends n) (j : Fin (h*b)) (hn : finTwoEquiv ((if e.2 then stop e.1 else start e.1) i) ≠ owner) :
      x' e j = x e j := by
    apply merge_keep
    rw [mode]
    simp [ownedPosition,hn,Position.digit,Digit.mode]
  have zd (e : Edge (n+1)) (j : Fin (payload (onEdge s) u.2 e))
      (hn : e.2 = i ∨ finTwoEquiv (e.1 i) ≠ owner) : z' e j = z e j := by
    apply merge_keep
    rw [mode]
    rcases hn with h | h
    · simp [ownedPosition,pos,j.isLt,h,Position.digit,Digit.mode]
    · by_cases eqn : e.2 = i <;> simp [ownedPosition,pos,j.isLt,eqn,h,Position.digit,Digit.mode]
  have digit (q : BodySlot n b h s) : (ownedPosition u i owner x' z' q).digit = field q := by
    have hm := mode q
    cases q with
    | inl a =>
      rcases a with ⟨e,j⟩
      by_cases side : finTwoEquiv ((if e.2 then stop e.1 else start e.1) i) = owner
      · simp only [ownedPosition,side,ite_true,Position.digit,Digit.mode] at hm
        simpa only [ownedPosition,side,ite_true,x'] using localDigit (x e j) hm
      · simp only [ownedPosition,side,ite_false] at hm ⊢
        exact same_digit hm (by rw [hm]; decide)
    | inr a =>
      rcases a with ⟨e,j⟩
      by_cases hj : j.val < payload (onEdge s) u.2 e
      · simp only [ownedPosition,hj,dite_true] at hm ⊢
        by_cases hi : e.2 = i
        · simp only [hi,ite_true,zd e ⟨j.val,hj⟩ (Or.inl hi)] at hm ⊢
          exact same_digit hm (by rw [hm]; simp [Position.digit,Digit.mode])
        · simp only [hi,ite_false] at hm ⊢
          by_cases side : finTwoEquiv (e.1 i) = owner
          · simp only [side,ite_true,Position.digit,Digit.mode] at hm
            simpa only [side,ite_true,z',pos] using localDigit (z e ⟨j.val,hj⟩) hm
          · simp only [side,ite_false] at hm ⊢
            exact same_digit hm (by rw [hm]; decide)
      · simp only [ownedPosition,hj,dite_false] at hm ⊢
        exact same_digit hm (by rw [hm]; decide)
  refine ⟨x',z',?_,xd,zd,?_⟩
  · apply List.ext_getElem (by simp [bodyPositions,len])
    intro j hj _
    let k : Fin (bodyWidth n b h s) := ⟨j,by simpa [bodyPositions] using hj⟩
    simpa only [field,Equiv.apply_symm_apply,bodyPositions,List.getElem_map,List.getElem_ofFn] using
      digit ((bodyOrder n b h s).symm k)
  · simp only [bodyPositions,List.map_ofFn,Function.comp_def]
    congr 1
    funext k
    cases (bodyOrder n b h s).symm k with
    | inl q => simp only [ownedPosition]; split_ifs <;> rfl
    | inr q =>
      rcases q with ⟨e,j⟩
      by_cases hj : j.val < payload (onEdge s) u.2 e
      · by_cases hi : e.2 = i
        · simp [ownedPosition,hj,hi,zd e ⟨j.val,hj⟩ (.inl hi)]
        · simp only [ownedPosition,hj,dite_true,hi,ite_false]; split_ifs <;> rfl
      · simp [ownedPosition,hj]


variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- All returning packet traces from the same entry bank with the same local choices are identical. -/
theorem ownedPacket_unique {u : Selector n K h} {i : Fin (n+1)} {owner : Bool} {r a : Bank w}
    {m ma : Memory w} {pre} (preRun : Runs pub mac (ownedPrefix n K h) r m pre a ma)
    (one : a 59 = 1) (key : a 43 = word w (selectorOrder n K h u).val)
    (place : a 44 = word w (2^i.val)) (side : a 45 = wordBit w owner)
    (fit : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w) {es fs t t' mt mt'}
    (run : Runs pub mac (ownedPacket n b h K s) r m es t mt)
    (run' : Runs pub mac (ownedPacket n b h K s) r m fs t' mt')
    (eqn : es.flatMap TeamRAM.Event.choices = fs.flatMap TeamRAM.Event.choices) :
    es = fs ∧ t = t' ∧ mt = mt' := by
  obtain ⟨d₁,m₁,rfl,rfl,rfl⟩ := (ownedPacket_iff preRun one key place side fit).mp run
  obtain ⟨d₂,m₂,rfl,rfl,rfl⟩ := (ownedPacket_iff preRun one key place side fit).mp run'
  have h₁ := (result_trace d₁ (Function.update a (58 : Reg) 0) ma).1.2.1
  have h₂ := (result_trace d₂ (Function.update a (58 : Reg) 0) ma).1.2.1
  simp only [List.flatMap_append,List.append_cancel_left_eq,h₁,h₂] at eqn
  obtain rfl := choices_injective (m₁.trans m₂.symm) eqn
  exact ⟨rfl,rfl,rfl⟩

/-- Invert an arbitrary returning native packet into concrete physical demands and supplies.
The exact trace, memory, cursors, cost, positive signs and non-owned values are all retained. -/
theorem ownedPacket_recover (src : Set ℕ) (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool)
    (u : Selector n K h) (c : Cursor) (r : Bank w) (m : Memory w)
    (entry : OwnerInput (K := K) (h := h) p i high r) (sel : r 36 = word w c.selector)
    (cross : r 37 = word w c.crossing) (addr : readings r 24 = c.dest)
    (fit : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w)
    (room : c.dest + selectorWidth n K h ≤ 2^w)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool)
    (input : Prepared src (selectorPositions u ++ bodyPositions u i (ownerBit i p.1.2 high) x z) c m)
    {es t mt} (run : Runs pub mac (ownedPacket n b h K s) r m es t mt) :
    ∃ x' z', let owner := ownerBit i p.1.2 high
             let ps := bodyPositions u i owner x' z'
             let mid := advance (selectorPositions u) c
             (∀ e j, finTwoEquiv ((if e.2 then stop e.1 else start e.1) i) ≠ owner → x' e j = x e j) ∧
             (∀ e j, e.2 = i ∨ finTwoEquiv (e.1 i) ≠ owner → z' e j = z e j) ∧
             TraceOK es ((ps.map Position.digit).flatMap Digit.choices) es.length ∧
             traceCost es ≤ ownedPacketCost n b h K s ∧ mt = image ps mid.dest (image (selectorPositions u) c.dest m) ∧
             (advance ps mid).loaded t ∧ ∀ j : Reg, j.val < 36 → t j = r j := by
  let owner := ownerBit i p.1.2 high
  obtain ⟨preIn,bodyIn⟩ := input.split
  obtain ⟨a,pre,preRun,preOK,_,loaded,key,place,side,_⟩ :=
    ownedPrefix_run (pub := pub) (mac := mac) src p i high u c r m entry sel cross addr fit room preIn
  obtain ⟨ds,modes,real,_,_⟩ := (ownedPacket_iff preRun loaded.2.2.2 key place side fit).mp run
  obtain ⟨x',z',digits,hx,hz,routed⟩ := bodyDigits_recover u i owner ds modes x z
  have bits : es.flatMap TeamRAM.Event.choices = ds.flatMap Digit.choices := by
    rw [real]
    simp only [List.flatMap_append,preOK.2.1,List.nil_append,(result_trace ds _ _).1.2.1]
    simp [tick]
  obtain ⟨t',fs,path,tr,cost,final,keep⟩ :=
    ownedPacket_run (pub := pub) (mac := mac) src p i high u c r m entry sel cross addr fit room preIn x' z'
      (bodyIn.of_routed routed)
  have eqn := ownedPacket_unique preRun loaded.2.2.2 key place side fit run path
    (bits.trans ((congrArg (List.flatMap Digit.choices) digits).symm.trans tr.2.1.symm))
  exact ⟨x',z',hx,hz,eqn.1 ▸ tr,eqn.1 ▸ cost,eqn.2.2,eqn.2.1 ▸ final,eqn.2.1 ▸ keep⟩

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedPacketRowModel
section
/-! # Exact images and routed streams of an owned cube-packet row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA Physical Physical.Owned Physical.VertexIndex VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM Tally

/-- Inputs of the native callback along one strict symbol row. All per-packet fields refer to
the globally indexed physical packet. -/
structure PacketRowData (n d blocks b h K s : ℕ) where
  /-- Grouping coordinate. -/
  axis : Fin (n+1)
  /-- Increasing symbol pair of this row. -/
  pair : Symbols d
  /-- Whether this team is at the upper group. -/
  high : Bool
  /-- Absolute packet-bank base. -/
  base : ℕ
  /-- Packet-bank stride. -/
  stride : ℕ
  /-- Next incoming selector bit address at row entry. -/
  selector : ℕ
  /-- Next incoming crossing bit address at row entry. -/
  crossing : ℕ
  /-- Common selection encoded in the public routed prefix. -/
  select : Packet n d blocks → Selector n K h
  /-- Assigned physical demand words. -/
  demand : Packet n d blocks → Ends n → Fin (h*b) → Bool
  /-- Assigned physical supply words at the selected edge widths. -/
  supply : (p : Packet n d blocks) → (e : Edge (n+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool

namespace PacketRowData

variable {n d blocks b h K s w : ℕ} (D : PacketRowData n d blocks b h K s)

/-- The physical packet produced at a selected finite trial. -/
abbrev packet (t : Fin (packetTrials n d blocks)) (ok : packetTrialValid t) :=
  (packetRowEquiv D.axis D.pair ⟨t,ok⟩).val

/-- The two source cursors and complete memory after any scan prefix. -/
structure State (w : ℕ) where
  /-- Next selector word. -/
  sel : ℕ
  /-- Next crossing word. -/
  cross : ℕ
  /-- Memory including all preceding packet writes. -/
  mem : Memory w

/-- The body rectangle prepared for the actual owned side of this packet. -/
def body (p : Packet n d blocks) :=
  bodyPositions (D.select p) D.axis (ownerBit D.axis p.1.2 D.high) (D.demand p) (D.supply p)

/-- Routed cursors and destination of the native callback at a selected packet. -/
def cursor (p : Packet n d blocks) (z : State w) : Cursor :=
  ⟨z.sel,z.cross,RoutingISA.OwnedVertex.bankAt D.base D.stride p⟩

/-- The actual crossing length of this selected packet in the chosen cut. -/
def crossLength (p : Packet n d blocks) :=
  ∑ v : Vertex (n+1), payload (onEdge s) (D.select p).2 (v,D.axis)

/-- Scatter both the selector prefix and its selected data rectangle, in their native order. -/
def visit (p : Packet n d blocks) (z : State w) : State w :=
  let c := D.cursor p z
  let prefixImage := image (selectorPositions (D.select p)) c.dest z.mem
  ⟨z.sel+selectorWidth n K h,z.cross+D.crossLength p,image (D.body p) (c.dest+selectorWidth n K h) prefixImage⟩

/-- The exact chronological packet image up to local trial index `k`. -/
def before (m : Memory w) : ℕ → State w
  | 0 => ⟨D.selector,D.crossing,m⟩
  | k+1 =>
    let z := before m k
    match RoutingISA.OwnedVertex.packetAtNat D.axis D.pair k with
    | none => z
    | some p => D.visit p z

/-- A valid trial applies the physical update of its unique packet. -/
theorem before_visit (m : Memory w) (t : Fin (packetTrials n d blocks)) (ok : packetTrialValid t) :
    D.before m (t.val+1) = D.visit (D.packet t ok) (D.before m t.val) := by
  rw [before,(RoutingISA.OwnedVertex.selected_fields D.axis D.pair t ok).1]

/-- Invalid other-coordinate digits change neither routed cursor nor memory. -/
theorem before_skip (m : Memory w) (t : Fin (packetTrials n d blocks)) (no : ¬packetTrialValid t) :
    D.before m (t.val+1) = D.before m t.val := by
  rw [before]
  simp only [RoutingISA.OwnedVertex.packetAtNat,t.isLt,dite_true,Fin.eta,packetTrial,no,dite_false]

/-- Prepared source bits and separated destinations at every selected trial, as a condition on the
original row memory. -/
def PreparedRow (src : Set ℕ) (m : Memory w) : Prop :=
  ∀ (t : Fin (packetTrials n d blocks)) (ok : packetTrialValid t),
    let p := D.packet t ok
    Prepared src (selectorPositions (D.select p) ++ D.body p) (D.cursor p (D.before m t.val)) m

/-- Initial routed input stays resident through every finite prefix. -/
theorem before_source {src : Set ℕ} (m : Memory w) (ready : D.PreparedRow src m) (k : ℕ) :
    ∀ j ∈ src, (D.before m k).mem j = m j := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    intro j hj
    by_cases hk : k < packetTrials n d blocks
    · let t : Fin (packetTrials n d blocks) := ⟨k,hk⟩
      by_cases ok : packetTrialValid t
      · let p := D.packet t ok
        rw [D.before_visit m t ok]
        obtain ⟨pre,suffix⟩ := (prepared_congr _ _ _ _ ih (ready t ok)).split
        rw [selectors_advance] at suffix
        exact (suffix.image_source hj).trans ((pre.image_source hj).trans (ih j hj))
      · rw [D.before_skip m t ok]
        exact ih j hj
    · rw [before]
      simpa only [RoutingISA.OwnedVertex.packetAtNat,hk,dite_false] using ih j hj

/-- Private choices at a candidate: the body word at a selected physical packet and the empty
sequence on an invalid trial. -/
def choices (t : Fin (packetTrials n d blocks)) :=
  if ok : packetTrialValid t then ((D.body (D.packet t ok)).map Position.digit).flatMap Digit.choices else []

end PacketRowData

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0323x1
section


-- SOURCE OAI.Computability.BorderVNP.CubeTeamPrivateKeysRows
section
/-! # Ordered private keys of each actual grouping-symbol view -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Physical

variable {n d blocks b h K s : ℕ} (select : Packet n d blocks → Selector n K h) (i : Fin (n+1))

/-- The local private part of a strict row follows the mixed-radix packet
counter and the native body order within each selected packet. -/
def strictPrivateKeys (b s : ℕ) (pair : Symbols d) (high : Bool) : List (Assignment.BitIndex b s select) :=
  (packetVisits blocks i pair).flatMap fun p => packetPrivateKeys b s select i p high

/-- The endpoint's packet scan contains exactly its own physical private bits. -/
theorem strictPrivateKeys_mem (b s : ℕ) (pair : Symbols d) (high : Bool) (k : Assignment.BitIndex b s select) :
    k ∈ strictPrivateKeys select i b s pair high ↔ privateView i k = some (symbolView pair high) := by
  simp only [strictPrivateKeys,List.mem_flatMap,mem_packetVisits,packetPrivateKeys_mem,privateView_strict]

/-- No two packets in a directed row share a private bit identity. -/
theorem strictPrivateKeys_nodup (b s : ℕ) (pair : Symbols d) (high : Bool) :
    (strictPrivateKeys select i b s pair high).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun p _ => packetPrivateKeys_nodup b s select i p high,(packetVisits_nodup blocks i pair).imp ?_⟩
  intro p q ne
  exact List.disjoint_left.mpr fun k hp hq => ne (congrArg Prod.fst (Option.some.inj
    (((packetPrivateKeys_mem ..).mp hp).symm.trans ((packetPrivateKeys_mem ..).mp hq))))

/-- On the diagonal the private loop emits one guess for each selected
singleton slot. In a strict row only the packet body has private positions. -/
def rowPrivateKeys (b s : ℕ) (v : Fin d × Fin d) : List (Assignment.BitIndex b s select) :=
  if lo : v.1 < v.2 then strictPrivateKeys select i b s ⟨v,lo⟩ false
  else if hi : v.2 < v.1 then strictPrivateKeys select i b s ⟨v.swap,hi⟩ true
  else (singleVisits blocks (h*b) i v.1 v.2).map Sum.inl

/-- A private physical bit appears in precisely its directed row. -/
theorem rowPrivateKeys_mem (b s : ℕ) (v : Fin d × Fin d) (k : Assignment.BitIndex b s select) :
    k ∈ rowPrivateKeys select i b s v ↔ privateView i k = some v := by
  obtain ⟨a,c⟩ := v
  rcases lt_trichotomy a c with lo | rfl | hi
  · exact (show rowPrivateKeys select i b s (a,c) = strictPrivateKeys select i b s ⟨(a,c),lo⟩ false by
      simp [rowPrivateKeys,lo]) ▸ strictPrivateKeys_mem select i b s ⟨(a,c),lo⟩ false k
  · rw [privateView_diagonal]
    simp only [rowPrivateKeys,lt_self_iff_false,dite_false,List.mem_map,mem_singleVisits]
    constructor
    · rintro ⟨z,⟨hs,ht⟩,rfl⟩
      exact ⟨z,rfl,hs,ht⟩
    · rintro ⟨z,rfl,hs,ht⟩
      exact ⟨z,⟨hs,ht⟩,rfl⟩
  · have eq : rowPrivateKeys select i b s (a,c) = strictPrivateKeys select i b s ⟨(c,a),hi⟩ true := by
      simp [rowPrivateKeys,hi,hi.not_gt]
    rw [eq]
    exact strictPrivateKeys_mem select i b s ⟨(c,a),hi⟩ true k

/-- Native trials visit each private position of a directed row at most once. -/
theorem rowPrivateKeys_nodup (b s : ℕ) (v : Fin d × Fin d) : (rowPrivateKeys select i b s v).Nodup := by
  unfold rowPrivateKeys
  split
  · exact strictPrivateKeys_nodup ..
  · split
    · exact strictPrivateKeys_nodup ..
    · exact (singleVisits_nodup ..).map Sum.inl_injective

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowFrame
section
/-! # Control and register preservation of the native per-role declaration checks

The inner tallies retain the outer loop cursors, both saved addresses, and the
fixed data used by the following comparison. The full row verifiers include
the header installation and restore the caller's vertex cursor before returning.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open Constants

/-- Fixed arithmetic literals only write register 58. -/
private theorem literalKeeps (bits : List Bool) (k : Reg) (ne : k ≠ 58) : (literal bits).keeps k = true := by
  induction bits with
  | nil => simp [literal,Code.keeps,ne]
  | cons b bs ih => cases b <;> simp [literal,Code.keeps,ne,ih]

theorem detOfUnsigned (c : Code) (h : c.unsigned = true) : c.deterministic = true := by
  induction c <;> simp_all [Code.unsigned,Code.deterministic]

private theorem candidatesKeep (n : ℕ) (k : Reg) (hk : k ∈ ([0,1,5,9,22,23,59,61] : List Reg)) :
    (Owned.packetCandidate n).keeps k = true ∧ (Owned.singleCandidate n).keeps k = true := by
  induction n with
  | zero =>
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  | succ n ih =>
    have unfoldCandidate :
        (Owned.packetCandidate (n+1)).keeps k = ((Owned.packetCandidate n).keeps k && true) ∧
        (Owned.singleCandidate (n+1)).keeps k = (Owned.singleCandidate n).keeps k := by
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hk
      rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩
    simp only [unfoldCandidate.1,unfoldCandidate.2,Bool.and_true,ih,and_self]

/-- Each scalar orientation preserves the row verifier's persistent word registers. -/
theorem diagonalTally_keeps (n : ℕ) (k : Reg) (hk : k ∈ ([0,1,5,9,22,23,59,61] : List Reg)) :
    (SingleTally.oriented n).keeps k = true := by
  have h := (candidatesKeep n k hk).2
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals change ((Owned.singleCandidate n).keeps _ && true) = true
  all_goals simpa only [Bool.and_true] using h

/-- The packet loop and both scalar orientations preserve all the words needed
at the final comparison, including the saved claim address and vertex cursor. -/
theorem strictTally_keeps (n : ℕ) (k : Reg) (hk : k ∈ ([0,1,5,9,22,23,59,61] : List Reg)) :
    (DeclaredRow.strict n).keeps k = true := by
  have p := (candidatesKeep n k hk).1
  have s := diagonalTally_keeps n k hk
  have expand : (DeclaredRow.strict n).keeps k =
      (((Owned.packetCandidate n).keeps k && true) &&
        ((SingleTally.oriented n).keeps k && (SingleTally.oriented n).keeps k)) := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  simp only [expand,p,s,Bool.and_true]

private theorem setupKeeps (n b h K s : ℕ) (k : Reg) (hk : k = 22 ∨ k = 23) :
    (setup n b h K s).keeps k = true := by
  rcases hk with rfl|rfl
  all_goals
    simp (config := {decide := true}) [setup,prime,metadata,OwnedRowSetup.parameters,pushLiteral,
      Code.block,Code.keeps,literalKeeps]

/-- The complete strict-row verifier never assigns either outer unordered-pair loop register. -/
theorem strictChecked_keeps (n b h K s : ℕ) (k : Reg) (hk : k = 22 ∨ k = 23) :
    (strictChecked n b h K s).keeps k = true := by
  have su := setupKeeps n b h K s k hk
  have t := DeclaredRow.strict_keeps n k hk
  rcases hk with rfl|rfl
  all_goals change ((setup n b h K s).keeps _ && (true && ((DeclaredRow.strict n).keeps _ && true))) = true
  all_goals simp only [su,t,Bool.and_true]

/-- The complete diagonal-row verifier preserves the same outer cursor and bound. -/
theorem diagonalChecked_keeps (n b h K s : ℕ) (k : Reg) (hk : k = 22 ∨ k = 23) :
    (diagonalChecked n b h K s).keeps k = true := by
  have su := setupKeeps n b h K s k hk
  have t := DeclaredRow.diagonal_keeps n k hk
  rcases hk with rfl|rfl
  all_goals change ((setup n b h K s).keeps _ && (true && ((SingleTally.oriented n).keeps _ && true))) = true
  all_goals simp only [su,t,Bool.and_true]

private theorem candidates (n : ℕ) :
    (Owned.packetCandidate n).unsigned = true ∧ (Owned.singleCandidate n).unsigned = true ∧
    (Owned.packetCandidate n).withoutAccept = true ∧ (Owned.singleCandidate n).withoutAccept = true := by
  induction n with
  | zero => decide
  | succ n ih =>
    change ((Owned.packetCandidate n).unsigned && true) = true ∧ (Owned.singleCandidate n).unsigned = true ∧
      ((Owned.packetCandidate n).withoutAccept && true) = true ∧ (Owned.singleCandidate n).withoutAccept = true
    simpa only [Bool.and_true] using ih

/-- The singleton tally uses positive, choice-free instructions. -/
theorem diagonalTally_unsigned (n : ℕ) : (SingleTally.oriented n).unsigned = true := by
  change ((Owned.singleCandidate n).unsigned && true) = true
  simp [(candidates n).2.1]

/-- The complete strict tally uses positive, choice-free instructions. -/
theorem strictTally_unsigned (n : ℕ) : (DeclaredRow.strict n).unsigned = true := by
  change (((Owned.packetCandidate n).unsigned && true) &&
    ((SingleTally.oriented n).unsigned && (SingleTally.oriented n).unsigned)) = true
  simp [(candidates n).1,diagonalTally_unsigned]

/-- Every returning execution of the singleton tally is deterministic. -/
theorem diagonalTally_deterministic (n : ℕ) : (SingleTally.oriented n).deterministic = true :=
  detOfUnsigned _ (diagonalTally_unsigned n)

/-- Every returning execution of the strict tally is deterministic. -/
theorem strictTally_deterministic (n : ℕ) : (DeclaredRow.strict n).deterministic = true :=
  detOfUnsigned _ (strictTally_unsigned n)

private theorem diagonalTallyReturns (n : ℕ) : (SingleTally.oriented n).withoutAccept = true := by
  change ((Owned.singleCandidate n).withoutAccept && true) = true
  simp [(candidates n).2.2.2]

private theorem strictTallyReturns (n : ℕ) : (DeclaredRow.strict n).withoutAccept = true := by
  change (((Owned.packetCandidate n).withoutAccept && true) &&
    ((SingleTally.oriented n).withoutAccept && (SingleTally.oriented n).withoutAccept)) = true
  simp [(candidates n).2.2.1,diagonalTallyReturns]

private theorem setupUnsigned (n b h K s : ℕ) : (setup n b h K s).unsigned = true := by
  simp (config := {decide := true}) [setup,prime,metadata,pushLiteral,OwnedRowSetup.parameters_unsigned,
    Code.block,Code.unsigned,(literal_unsigned _).1]

private theorem setupReturns (n b h K s : ℕ) : (setup n b h K s).withoutAccept = true := by
  simp (config := {decide := true}) [setup,prime,metadata,pushLiteral,OwnedRowSetup.parameters,
    Code.block,Code.withoutAccept,(literal_unsigned _).2]

/-- The complete strict-row verifier emits only unsigned, choice-free events. -/
theorem strictChecked_unsigned (n b h K s : ℕ) : (strictChecked n b h K s).unsigned = true := by
  change ((setup n b h K s).unsigned && (true && ((DeclaredRow.strict n).unsigned && true))) = true
  simp [setupUnsigned,strictTally_unsigned]

/-- The complete diagonal-row verifier emits only unsigned, choice-free events. -/
theorem diagonalChecked_unsigned (n b h K s : ℕ) : (diagonalChecked n b h K s).unsigned = true := by
  change ((setup n b h K s).unsigned && (true && ((SingleTally.oriented n).unsigned && true))) = true
  simp [setupUnsigned,diagonalTally_unsigned]

/-- The whole strict role returns to its continuation on a successful execution. -/
theorem strictChecked_withoutAccept (n b h K s : ℕ) : (strictChecked n b h K s).withoutAccept = true := by
  change ((setup n b h K s).withoutAccept && (true && ((DeclaredRow.strict n).withoutAccept && true))) = true
  simp [setupReturns,strictTallyReturns]

/-- The whole diagonal role returns to its continuation on a successful execution. -/
theorem diagonalChecked_withoutAccept (n b h K s : ℕ) : (diagonalChecked n b h K s).withoutAccept = true := by
  change ((setup n b h K s).withoutAccept && (true && ((SingleTally.oriented n).withoutAccept && true))) = true
  simp [setupReturns,diagonalTallyReturns]

/-- The complete strict-row verifier has at most one returning execution. -/
theorem strictChecked_deterministic (n b h K s : ℕ) : (strictChecked n b h K s).deterministic = true :=
  detOfUnsigned _ (strictChecked_unsigned n b h K s)

/-- The complete diagonal-row verifier has at most one returning execution. -/
theorem diagonalChecked_deterministic (n b h K s : ℕ) : (diagonalChecked n b h K s).deterministic = true :=
  detOfUnsigned _ (diagonalChecked_unsigned n b h K s)

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowAddress
section
/-! # Addressing the declared coordinate row and bounding the actual workspaces -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally BorderVNP.Cube.Physical.Owned
open OwnedRowSetup

/-- Beginning of the temporary descriptor immediately after the global packet bank. -/
def head (l : Layout) (n b h K s : ℕ) : ℕ :=
  metadataHead l.bank (packetTrials n l.d l.blocks) (l.d*l.d) (bankWidth n b h K s)

/-- Native row-major address of one ordered group pair. -/
def atPair (base d n lo hi : ℕ) := base + (lo*d+hi)*(n+1)

/-- Address and arithmetic constraints on the actual primary and secondary arrays,
physical packet reservation, and fixed local template. -/
structure Space (l : Layout) (w n b h K s frame actual claimed : ℕ) : Prop where
  frameFit : l.Fits w n frame
  beforeHeader : frame+63 < l.header
  beforeActual : l.header+8 < actual
  beforeClaim : actual+(n+1) ≤ claimed
  beforeBank : claimed+l.d*l.d*(n+1) ≤ l.bank
  endRoom : head l n b h K s+8+h < 2^w
  trials : packetTrials n l.d l.blocks < 2^w
  width : selectorWidth n K h < 2^w
  count : Fintype.card (Selector n K h) < 2^w
  stride : bankWidth n b h K s < 2^w
  positive : 0 < bankWidth n b h K s
  edges : Fintype.card (Edge (n+1)) < 2^w
  dimension : n+1 < 2^w
  edgeWidth : s < 2^w

theorem bank_le_head (l : Layout) (n b h K s : ℕ) : l.bank ≤ head l n b h K s := by
  simp [head,metadataHead]

/-- Every addressed coordinate of the given group pair is before the packet reservation. -/
theorem row_before_bank {l : Layout} {w n b h K s frame actual claimed : ℕ}
    (space : Space l w n b h K s frame actual claimed) (lo hi : Fin l.d) :
    atPair claimed l.d n lo.val hi.val + (n+1) ≤ l.bank := by
  have key : lo.val*l.d+hi.val+1 ≤ l.d*l.d := by
    calc
      _ ≤ (lo.val+1)*l.d := by have := hi.isLt; rw [Nat.add_mul,one_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ lo.isLt
  have hle := Nat.mul_le_mul_right (n+1) key
  rw [Nat.add_mul,one_mul] at hle
  have bound := space.beforeBank
  unfold atPair
  omega

/-- Any register kept syntactically by a native fragment is unchanged on its
actual bounded return, alongside the full stated return predicate. -/
theorem withKeptRegs {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c : Code} {r : Bank w} {m : Memory w} {cost : ℕ} {P : NatState → Prop}
    (ret : BoundedRun pub mac c r m cost P) :
    BoundedRun pub mac c r m cost (fun z => P z ∧ ∀ k, c.keeps k = true → z.reg k = readings r k) := by
  obtain ⟨es,t,mt,run,hcost,ok⟩ := ret
  exact ⟨es,t,mt,run,hcost,ok,fun k hk => congrArg Fin.val (run.keepsReg hk)⟩

/-- The local address setup reads the physical H[1] word and calculates exactly
the row declared for the two sorted group symbols. -/
theorem rowAddress_run {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (d actual claimed header : ℕ) (lo hi : Fin d)
    (h0 : readings r 0 = 0) (h1 : readings r 1 = 1) (h5 : readings r 5 = n)
    (h9 : readings r 9 = actual) (h10 : readings r 10 = d)
    (h14 : readings r 14 = lo.val) (h15 : readings r 15 = hi.val)
    (pH : frameField (readings pub) (readings m) 63 = header) (hD : readings m (header+1) = claimed)
    (primary : readings pub 0+63 < 2^w) (secondary : header+1 < 2^w) (dim : n+1 < 2^w)
    (room : atPair claimed d n lo.val hi.val+(n+1) ≤ 2^w) :
    BoundedRun pub mac rowAddress r m rowAddress.slots (fun z =>
      z.reg 56 = 0 ∧ z.reg 57 = n+1 ∧ z.reg 58 = actual ∧ z.reg 59 = atPair claimed d n lo.val hi.val ∧
      z.mem = readings m ∧ ∀ k : Reg, rowAddress.keeps k = true → z.reg k = readings r k) := by
  have sa := CubeLengths.fieldSafe (w := w) 59 1 (readings pub) (readings m) (readings r) primary
    (by rw [pH,show (1 : Word 8).val = 1 by decide]; exact secondary)
  have num : lo.val*d+hi.val ≤ (lo.val*d+hi.val)*(n+1) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (lo.val*d+hi.val) (by omega : 1 ≤ n+1)
  have safe : rowAddress.safeReadOnly w (readings pub) (readings m) (readings r) := by
    simp (config := {decide := true}) [rowAddress,Code.block,Code.safeReadOnly,Code.evalNat,
      CubeLengths.fieldValue,addressOpFits,addressOp,sa,pH,hD,h1,h5,h10,h14,h15]
    unfold atPair at room
    omega
  obtain ⟨es,t,run,cap,e⟩ := rowAddress.runReadOnly pub mac m r safe
  refine ⟨es,t,m,run,cap,?_,?_,?_,?_,rfl,fun k hk => congrArg Fin.val (run.keepsReg hk)⟩ <;>
    change readings t _ = _ <;>
    simp (config := {decide := true}) [e,rowAddress,Code.block,Code.evalNat,CubeLengths.fieldValue,
      atPair,addressOp,pH,hD,h0,h1,h5,h9,h10,h14,h15]

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowSetup
section
/-! # Complete physical setup for verifying one owned cube declaration row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical.Owned BorderVNP.Cube.Tally OwnedRowSetup

/-- Shape registers, real temporary descriptor and addressed declaration produced
by local setup. The strict iterator is available precisely for distinct endpoints. -/
structure Ready (l : Layout) {n : ℕ} (b h K s actual claim vertex : ℕ) (i : Fin (n+1))
    (lo hi : Fin l.d) (z : NatState) : Prop where
  cfg : SingleTally.Config i lo hi actual (l.blocks*l.bc) z
  packet : ∀ eqn : lo < hi, Owned.packetReady (blocks := l.blocks) i ⟨(lo,hi),eqn⟩ (bankWidth n b h K s) l.bank 0 z
  descriptor : z.reg 8 = head l n b h K s
  header : PacketTally.Header z.mem (head l n b h K s) n K h actual (head l n b h K s+8) s
  zero : z.reg 56 = 0
  dim : z.reg 57 = n+1
  base : z.reg 58 = actual
  declared : z.reg 59 = claim
  saved : z.reg 61 = vertex

/-- The native setup produces the full addressed input for tallying and leaves
every other memory word, including all claims and packet bits, unchanged. -/
theorem setup_run {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (l : Layout) (i : Fin (n+1)) (lo hi : Fin l.d)
    (b h K s actual claimed : ℕ)
    (loaded : l.Loaded n (readings pub) (readings m)) (A : readings m l.header = actual)
    (D : readings m (l.header+1) = claimed) (space : Space l w n b h K s (readings pub 0) actual claimed)
    (h0 : readings r 0 = 0) (h1 : readings r 1 = 1) (axis : readings r 4 = i.val)
    (left : readings r 14 = lo.val) (right : readings r 15 = hi.val) :
    let hd := head l n b h K s
    let claim := atPair claimed l.d n lo.val hi.val
    BoundedRun pub mac (setup n b h K s) r m (setup n b h K s).slots (fun z =>
      Ready l b h K s actual claim (readings r 7) i lo hi z ∧
      ∀ x, x < hd ∨ hd+8 ≤ x → z.mem x = readings m x) := by
  intro hd claim
  have bank := bank_le_head l n b h K s
  have fr := space.beforeHeader
  have hA := space.beforeActual
  have hD := space.beforeClaim
  have hB := space.beforeBank
  have small := space.endRoom
  have H : l.header+8 < hd := by dsimp only [hd]; omega
  have F : (pub 0).val+63 < hd := by change readings pub 0+63 < hd; omega
  have lim := row_before_bank space lo hi
  have stride := space.positive
  have prod : packetTrials n l.d l.blocks*(l.d*l.d) < 2^w := by
    let k := packetTrials n l.d l.blocks*(l.d*l.d)
    have hk : k ≤ k * bankWidth n b h K s := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left k stride
    change l.bank + k*bankWidth n b h K s + 8 + h < 2^w at small
    change k < 2^w
    omega
  apply (prime_run pub mac r m l i lo hi b h K s loaded space.frameFit space.trials space.width
    space.count space.stride h0 h1 axis left right).seq
  rintro u mu ⟨pr,pm⟩
  change readings mu = readings m at pm
  have pH : readings mu ((pub 0).val+63) = l.header := by rw [pm]; exact loaded.header
  have aH : readings mu l.header = actual := by rw [pm,A]
  apply (metadata_run pub mac u mu n K h s l.bank (packetTrials n l.d l.blocks) (l.d*l.d)
    (bankWidth n b h K s) l.header actual pr.one pr.dim pr.width pr.count pr.square pr.stride
    pr.bank pr.trials pr.literalOne pH aH F (by omega : l.header < hd) prod space.endRoom
    space.edges space.dimension space.edgeWidth).seq
  rintro v mv ⟨vr8,vr9,desc,mem,regs⟩
  have pH' : frameField (readings pub) (readings mv) 63 = l.header :=
    (mem ((pub 0).val+63) (.inl F)).trans pH
  have dH' : readings mv (l.header+1) = claimed :=
    (mem _ (.inl (by omega : l.header+1 < hd))).trans ((congrFun pm _).trans D)
  have value (j : Reg) (hj : j ∉ ([8,9,50,51,53,58,62,63] : List Reg)) : readings v j = readings u j :=
    regs j hj
  apply (rowAddress_run pub mac v mv l.d actual claimed l.header lo hi
    ((value 0 (by decide)).trans pr.zero) ((value 1 (by decide)).trans pr.one) ((value 5 (by decide)).trans pr.dim)
    vr9 ((value 10 (by decide)).trans pr.radix) ((value 14 (by decide)).trans pr.left)
    ((value 15 (by decide)).trans pr.right) pH' dH' space.frameFit.primary (by have := space.frameFit.header; omega)
    space.dimension (by omega)).mono le_rfl
  rintro z ⟨start,dim,base,declared,zm,keep⟩
  have preserved (j : Reg) (hj : rowAddress.keeps j = true)
      (j' : j ∉ ([8,9,50,51,53,58,62,63] : List Reg)) : z.reg j = readings u j := (keep j hj).trans (value j j')
  refine ⟨⟨?_,?_,(keep 8 (by decide)).trans vr8,zm ▸ desc,start,dim,base,declared,
    (preserved 61 (by decide) (by decide)).trans pr.saved⟩,fun x hx => (congrFun zm x).trans
    ((mem x hx).trans (congrFun pm x))⟩
  · constructor
    all_goals first | exact (keep 9 (by decide)).trans vr9 | apply (preserved _ (by decide) (by decide)).trans
    all_goals first | exact pr.zero | exact pr.one | exact pr.dim | exact pr.tail | exact pr.place | exact pr.radix
                    | exact pr.left | exact pr.right | exact pr.bits
  · intro good
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals apply (preserved _ (by decide) (by decide)).trans
    all_goals first | exact pr.zero | exact pr.one | exact pr.two | exact pr.radix | exact pr.square
                    | exact pr.squarePlace | exact pr.blocks | exact pr.left | exact pr.right
                    | exact pr.stride | exact pr.bank | exact pr.cursor | exact pr.trials

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowSpace
section
/-! # Address separation and arithmetic bounds for the physical per-role tally -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.Owned
open BorderVNP.Cube.Tally OwnedRowSetup

variable {l : Layout} {w n b h K s frame actual claimed : ℕ}

/-- The descriptor starts at the exclusive end of the global packet allocation. -/
theorem head_eq (l : Layout) (n b h K s : ℕ) : head l n b h K s =
    l.bank + (l.d*l.d)^(n+1)*2*l.blocks*bankWidth n b h K s := by
  unfold head metadataHead packetTrials
  rw [pow_succ]
  ring

/-- A legal selector prefix fits its physical packet's reservation. -/
theorem selector_room (n b h K s : ℕ) : selectorWidth n K h ≤ bankWidth n b h K s := by
  unfold bankWidth supplyBase
  omega

/-- Every packet ordinal occupies a position in the reserved oriented rectangular bank. -/
theorem index_lt {d blocks : ℕ} (p : Packet n d blocks) : packetIndex p < (d*d)^(n+1)*2*blocks := by
  let x := finFunctionFinEquiv (fun j => finProdFinEquiv (p.1.1 j).val)
  have hx : x.val < (d*d)^(n+1) := x.isLt
  have hb := Bool.toNat_le p.1.2
  have up : x.val*2+p.1.2.toNat+1 ≤ (d*d)^(n+1)*2 := by omega
  have mul := Nat.mul_le_mul_right blocks up
  rw [Nat.add_mul,one_mul] at mul
  change (x.val*2+p.1.2.toNat)*blocks+p.2.val < _
  have := p.2.isLt
  omega

/-- Every actual selector bit lies after the shared declaration array and before
the temporary native descriptor. -/
theorem packetWord_between (p : Packet n l.d l.blocks) (j : Fin (selectorWidth n K h)) :
    let x := l.bank+packetIndex p*bankWidth n b h K s+j.val
    l.bank ≤ x ∧ x < head l n b h K s := by
  intro x
  have hp := Nat.mul_le_mul_right (bankWidth n b h K s) (index_lt p)
  rw [Nat.succ_mul] at hp
  have hj := j.isLt.trans_le (selector_room n b h K s)
  dsimp only [x]
  rw [head_eq]
  omega

/-- Actual nonoverlapping reservations furnish all packet-tallier room and
preservation facts, including its full metadata and rectangular bank. -/
theorem packetRooms (space : Space l w n b h K s frame actual claimed) :
    PacketTally.Rooms w n l.d l.blocks K h actual (head l n b h K s+8) (head l n b h K s)
      l.bank (bankWidth n b h K s) := by
  have bound := space.endRoom
  have bank := bank_le_head l n b h K s
  have ac := space.beforeClaim
  have cl := space.beforeBank
  refine ⟨by omega,space.trials,space.positive,selector_room ..,(head_eq l n b h K s) ▸ (by omega),
    by omega,by omega,.inr (by omega),?_,?_⟩
  · intro k hk
    exact ⟨.inr (by omega),.inl (by omega)⟩
  · intro a left right
    rw [← head_eq] at right
    exact ⟨.inr (by omega),.inl (by omega)⟩

/-- Claims are protected from the local subtotal and the packet decoder's digit writes. -/
theorem claimOutside (space : Space l w n b h K s frame actual claimed) (lo hi : Fin l.d)
    (j : Fin (n+1)) :
    PacketTally.Outside n h actual (head l n b h K s+8) (atPair claimed l.d n lo.val hi.val+j.val) := by
  have bank := row_before_bank space lo hi
  have bankEnd := bank_le_head l n b h K s
  have ac := space.beforeClaim
  have start : claimed ≤ atPair claimed l.d n lo.val hi.val := by simp [atPair]
  have hi := j.isLt
  exact ⟨.inr (by omega),.inl (by omega)⟩

/-- The numerical declaration cap bounds every recomputed incident subtotal at
every grouping coordinate, even before the least-coordinate check. -/
theorem subtotal_le_cap {d blocks : ℕ} (select : Packet n d blocks → Selector n K h)
    (i j : Fin (n+1)) (pair : Sym2 (Fin d)) :
    subtotals itemRow (crossCount b s select) i pair j ≤ declarationCap n d blocks b h s := by
  apply le_trans _ (cutWidth_le_cap b s select j)
  rw [← sum_pair_lengths b s select i j]
  exact Finset.single_le_sum (f := fun row => subtotals itemRow (crossCount b s select) i row j)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ pair)

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowCleared
section
/-! # Preserving the actual descriptor while clearing a local declaration row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical.Owned BorderVNP.Cube.Tally OwnedRowSetup

/-- Register and memory facts supplied to the full local tally after its zero fill. -/
structure Cleared (l : Layout) {n : ℕ} (b h K s actual claim vertex : ℕ) (i : Fin (n+1))
    (lo hi : Fin l.d) (z : NatState) : Prop where
  cfg : SingleTally.Config i lo hi actual (l.blocks*l.bc) z
  packet : ∀ eqn : lo < hi, Owned.packetReady (blocks := l.blocks) i ⟨(lo,hi),eqn⟩ (bankWidth n b h K s) l.bank 0 z
  descriptor : z.reg 8 = head l n b h K s
  header : PacketTally.Header z.mem (head l n b h K s) n K h actual (head l n b h K s+8) s
  declared : z.reg 59 = claim
  saved : z.reg 61 = vertex
  zeros : ∀ j : Fin (n+1), z.mem (actual+j.val) = 0

/-- Clearing from the addressed setup zeros this role's own subtotal and leaves
the eight-word descriptor, all packet selectors and the true declaration intact. -/
theorem clearReady_run {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (l : Layout) (i : Fin (n+1)) (lo hi : Fin l.d)
    (b h K s actual claim vertex : ℕ)
    (ready : Ready l b h K s actual claim vertex i lo hi (.ofWords r m))
    (before : actual+(n+1) ≤ head l n b h K s) (endRoom : actual+(n+1) ≤ 2^w) :
    BoundedRun pub mac clear r m (4*(n+1)+1) (fun z =>
      Cleared l b h K s actual claim vertex i lo hi z ∧
      ∀ x, x < actual ∨ actual+(n+1) ≤ x → z.mem x = readings m x) := by
  apply (withKeptRegs (clear_run pub mac r m actual (n+1) ready.cfg.zero ready.cfg.one ready.zero
    ready.dim ready.base endRoom)).mono le_rfl
  rintro z ⟨mem,reg⟩
  have old (x : ℕ) (hx : x < actual ∨ actual+(n+1) ≤ x) : z.mem x = readings m x := by
    rw [mem]
    simp [zeroPrefix,show ¬(actual ≤ x ∧ x < actual+(n+1)) by omega]
  have retain (k : ℕ) : z.mem (head l n b h K s+k) = readings m (head l n b h K s+k) := old _ (.inr (by omega))
  refine ⟨⟨?_,?_,(reg 8 (by decide)).trans ready.descriptor,?_,
    (reg 59 (by decide)).trans ready.declared,(reg 61 (by decide)).trans ready.saved,?_⟩,old⟩
  · apply ready.cfg.transfer
    intro k hk _ _
    exact reg k ((by decide : ∀ k : Reg, k.val < 24 → clear.keeps k = true) k hk)
  · intro good
    obtain ⟨e0,e1,e2,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19⟩ := ready.packet good
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals apply (reg _ (by decide)).trans
    all_goals assumption
  · obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7⟩ := ready.header
    exact ⟨(retain 0).trans e0,(retain 1).trans e1,(retain 2).trans e2,(retain 3).trans e3,
      (retain 4).trans e4,(retain 5).trans e5,(retain 6).trans e6,(retain 7).trans e7⟩
  · intro j
    rw [mem]
    simp [zeroPrefix,j.isLt]

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowRole
section
/-! # Combining the genuine local initialization with the guarded role traversal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube OwnedRowSetup

/-- Words unaffected by a complete role tally. Its only mutable intervals
are the temporary subtotal and the consecutive descriptor and digit scratch. -/
def Protected (n h actual descriptor x : ℕ) : Prop :=
  (x < actual ∨ actual+(n+1) ≤ x) ∧ (x < descriptor ∨ descriptor+8+h ≤ x)

/-- A complete verified row restores all three caller cursors and the physically
recomputed row. All data outside its two temporary reservations survives. -/
structure Return {n : ℕ} (h actual descriptor : ℕ) (r : Reg → ℕ) (m : ℕ → ℕ)
    (values : Fin (n+1) → ℕ) (z : NatState) : Prop where
  vertex : z.reg 7 = r 7
  cursor : z.reg 22 = r 22
  bound : z.reg 23 = r 23
  row : ∀ j : Fin (n+1), z.mem (actual+j.val) = values j
  outside : ∀ x, Protected n h actual descriptor x → z.mem x = m x

private theorem keptTest {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {c : Code}
    {r : Bank w} {m : Memory w} {cost : ℕ} {ok : Prop} {P : NatState → Prop}
    (ret : TestRun pub mac c r m cost ok P) :
    TestRun pub mac c r m cost ok (fun z => P z ∧ ∀ k, c.keeps k = true → z.reg k = readings r k) :=
  ⟨fun good => withKeptRegs (ret.complete good), fun run => ⟨(ret.sound run).1,(ret.sound run).2,
    fun _ hk => congrArg Fin.val (run.keepsReg hk)⟩⟩

/-- A row-major stored public table supplies the exact addressed vector for a
sorted pair, including the diagonal case. -/
theorem atPair_stored {d n base : ℕ} {m : ℕ → ℕ} {rows : Sym2 (Fin d) → Fin (n+1) → ℕ}
    (stored : CubeLengths.StoredRows m base rows) (lo hi : Fin d) (sort : lo ≤ hi)
    (j : Fin (n+1)) : m (atPair base d n lo.val hi.val+j.val) = rows (Sym2.mk lo hi) j := by
  simpa only [CubeLengths.entryOrder_val,ite_eq_left sort,atPair,Nat.add_assoc] using stored lo hi j

/-- Generic concrete sequence for a strict or diagonal role. The only dependent
callback below is the already-implemented native tally body, supplied at its
true cleared physical state. -/
theorem role_run {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (l : Layout) (i : Fin (n+1)) (lo hi : Fin l.d)
    (b h K s actual claimed : ℕ) (body : Code) (bodyCost : ℕ) (ok : Prop) (values : Fin (n+1) → ℕ)
    (loaded : l.Loaded n (readings pub) (readings m)) (A : readings m l.header = actual)
    (D : readings m (l.header+1) = claimed) (space : Space l w n b h K s (readings pub 0) actual claimed)
    (h0 : readings r 0 = 0) (h1 : readings r 1 = 1) (axis : readings r 4 = i.val)
    (left : readings r 14 = lo.val) (right : readings r 15 = hi.val)
    (keep : ∀ k : Reg, k = 22 ∨ k = 23 → (Code.seq (setup n b h K s) (.seq clear body)).keeps k = true)
    (pass : ∀ t mt, Cleared l b h K s actual (atPair claimed l.d n lo.val hi.val) (readings r 7)
      i lo hi (.ofWords t mt) →
      (∀ x, Protected n h actual (head l n b h K s) x → readings mt x = readings m x) →
      TestRun pub mac body t mt bodyCost ok (fun z => z.reg 7 = readings r 7 ∧
        (∀ j, z.mem (actual+j.val) = values j) ∧
        ∀ x, Protected n h actual (head l n b h K s) x → z.mem x = readings mt x)) :
    TestRun pub mac (.seq (setup n b h K s) (.seq clear body)) r m
      ((setup n b h K s).slots+(4*(n+1)+1+bodyCost)) ok
      (Return h actual (head l n b h K s) (readings r) (readings m) values) := by
  let hd := head l n b h K s
  let claim := atPair claimed l.d n lo.val hi.val
  have bound := bank_le_head l n b h K s
  have hA := space.beforeClaim
  have hB := space.beforeBank
  have endRoom := space.endRoom
  have setupDet : (setup n b h K s).deterministic = true := by
    have hc := strictChecked_deterministic n b h K s
    change ((setup n b h K s).deterministic && _) = true at hc
    exact (Bool.and_eq_true_iff.mp hc).1
  let P := fun z : NatState => z.reg 7 = readings r 7 ∧ (∀ j : Fin (n+1), z.mem (actual+j.val) = values j) ∧
    ∀ x, Protected n h actual hd x → z.mem x = readings m x
  have test : TestRun pub mac (.seq (setup n b h K s) (.seq clear body)) r m
      ((setup n b h K s).slots+(4*(n+1)+1+bodyCost)) (True ∧ True ∧ ok) P := by
    apply ((setup_run pub mac r m l i lo hi b h K s actual claimed loaded A D space h0 h1 axis left right).asTest setupDet).seq
    rintro u mu ⟨ready,keepM⟩
    apply ((clearReady_run pub mac u mu l i lo hi b h K s actual claim (readings r 7) ready
      (by omega) (by omega)).asTest (by decide)).seq
    rintro v mv ⟨clearState,unchanged⟩
    have same (x : ℕ) (hx : Protected n h actual hd x) : readings mv x = readings m x := by
      rcases hx with ⟨out,area⟩
      exact (unchanged x out).trans (keepM x (area.imp_right (fun _ => by omega)))
    apply (pass v mv clearState same).mono le_rfl Iff.rfl
    rintro z ⟨vertex,rows,rest⟩
    exact ⟨vertex,rows,fun x hx => (rest x hx).trans (same x hx)⟩
  apply (keptTest test).mono le_rfl (by simp)
  rintro z ⟨⟨vertex,rows,rest⟩,ret⟩
  exact ⟨vertex,ret 22 (keep 22 (.inl rfl)),ret 23 (keep 23 (.inr rfl)),rows,rest⟩

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedSingleTape
section
/-! # Encoding a singleton row's local bit fields from a chronological tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.SingleRowData

open RoutingISA RoutingISA.Owned Physical Physical.Owned VPVNP.BurstRAM DiagonalResidueRAM

variable {n d len w : ℕ} (D : SingleRowData n d len)

/-- The diagonal singleton loop consumes one private bit at each used slot, while the
off-diagonal loop has only shared loads. -/
theorem localBits_eq (t : Fin (singlePairTrials n d)) :
    D.localBits t = if D.left = D.right then D.bits t else [] := by
  unfold localBits positions
  generalize D.bits t = bs
  by_cases eqn : D.left = D.right <;> simp only [eqn,decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false,singlePositions]
  all_goals induction bs <;> simp_all only [List.map_nil,List.map_cons,List.flatMap_nil,List.flatMap_cons,
    Position.digit,Digit.choices,List.singleton_append,List.nil_append]

/-- Predicted number of private bits at this trial. -/
def privateWidth (t : Fin (singlePairTrials n d)) :=
  if D.selected t ∧ D.left = D.right then len else 0

/-- Replace only the singleton values at a diagonal grouping pair, by the successive tape bits
of the corresponding label trial. Every off-diagonal source bit is left in place. -/
def withTape (tape : ℕ → Bool) : SingleRowData n d len :=
  let draw (p : Label (n+1) d × Label (n+1) d) (j : Fin len) :=
    if h : D.left = D.right ∧ p.1 D.axis = D.left ∧ p.2 D.axis = D.right then
      let t := (singleOrderedPairs D.axis D.left D.right).symm ⟨p,h.2⟩
      tape (ChoiceTape.offset D.privateWidth t.val + j.val)
    else D.value p j
  {D with value := draw}

/-- Original values are retained on every crossing singleton and every label pair outside
the visited diagonal row. -/
theorem withTape_exterior (tape : ℕ → Bool) (p : Label (n+1) d × Label (n+1) d)
    (outside : ¬(D.left = D.right ∧ p.1 D.axis = D.left ∧ p.2 D.axis = D.right)) :
    (D.withTape tape).value p = D.value p := by
  funext j
  simp only [withTape,outside,dite_false]

/-- The recovered fields give the specified consecutive bit slice at a selected diagonal trial. -/
theorem withTape_diagonal (tape : ℕ → Bool) (same : D.left = D.right) (t : Fin (singlePairTrials n d)) :
    (D.withTape tape).bits t = ChoiceTape.segment tape (ChoiceTape.offset D.privateWidth t.val) len := by
  let p := (singleOrderedPairs D.axis D.left D.right) t
  have yes : D.left = D.right ∧ p.val.1 D.axis = D.left ∧ p.val.2 D.axis = D.right := ⟨same,p.property⟩
  have back : (singleOrderedPairs D.axis D.left D.right).symm ⟨p.val,yes.2⟩ = t := Equiv.symm_apply_apply ..
  apply List.ext_getElem (by simp [bits,ChoiceTape.segment])
  intro j hj _
  simp only [bits,List.getElem_ofFn]
  change (D.withTape tape).value p.val _ = _
  simp only [withTape,dite_eq_left yes,back,ChoiceTape.segment,List.getElem_map,List.getElem_range',Nat.one_mul]

/-- The starting crossing address does not depend on private diagonal singleton values. -/
theorem withTape_cursor (tape : ℕ → Bool) (m : Memory w) (k : ℕ) :
    ((D.withTape tape).before m k).1 = (D.before m k).1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hk : k < singlePairTrials n d
    · let t : Fin (singlePairTrials n d) := ⟨k,hk⟩
      by_cases yes : D.selected t
      · rw [(D.withTape tape).before_visit m t yes,D.before_visit m t yes]
        exact congrArg (· + D.crossWords) ih
      · rw [(D.withTape tape).before_skip m t yes,D.before_skip m t yes]
        exact ih
    · simpa only [before,hk,dite_false] using ih

/-- The guessed singleton values can be replaced while retaining every routed-source requirement. -/
theorem prepared_withTape {src : Set ℕ} (tape : ℕ → Bool) (m : Memory w) (ready : D.PreparedRow src m) :
    (D.withTape tape).PreparedRow src m := by
  intro t ok
  rw [D.withTape_cursor]
  apply (ready t ok).of_routed
  change (singlePositions (decide (D.left=D.right)) (D.bits t)).map Position.routed =
    (singlePositions (decide (D.left=D.right)) ((D.withTape tape).bits t)).map Position.routed
  by_cases same : D.left = D.right
  · simp [same,singlePositions,bits,Function.comp_def,Position.routed]
  · have keep := D.withTape_exterior tape (D.pair t) (by simp [same])
    change _ = (singlePositions _ (List.ofFn ((D.withTape tape).value (D.pair t)))).map _
    rw [keep]
    rfl

/-- The full native row consumes exactly the initial slice predicted by its fixed trial widths. -/
theorem withTape_choices (tape : ℕ → Bool) :
    rowChoices (D.withTape tape).selected (D.withTape tape).localBits =
      ChoiceTape.segment tape 0 (ChoiceTape.offset D.privateWidth (singlePairTrials n d)) := by
  apply ChoiceTape.row_segment
  intro t
  change (if D.selected t then (D.withTape tape).localBits t else []) = _
  by_cases valid : D.selected t <;> by_cases same : D.left = D.right
  · rw [ite_eq_left valid,localBits_eq,ite_eq_left (show (D.withTape tape).left = (D.withTape tape).right from same),D.withTape_diagonal tape same t]
    simp [privateWidth,same,valid]
  · rw [ite_eq_left valid,localBits_eq,ite_eq_right (show (D.withTape tape).left ≠ (D.withTape tape).right from same)]
    simp [privateWidth,same,ChoiceTape.segment]
  all_goals simp [valid,privateWidth,ChoiceTape.segment]

end Cube.Scatter.SingleRowData

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedSingleRowInverse
section
/-! # Recovering every singleton-row return from its actual private bit tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.SingleRowData

open RoutingISA RoutingISA.Owned Physical Physical.Owned VPVNP.BurstRAM DiagonalResidueRAM

variable {w n d len : ℕ} (D : SingleRowData n d len)

/-- All fetched singleton-row instructions, including the symbolic candidate guard, have
the ordinary native opcode tag. -/
theorem native_tags (n : ℕ) : ∀ pc, (rowLoop (singleCandidate n) scatterSingle).program.tag pc = .native := by
  apply Code.program_tag_native
  have cand := (singleCandidate n).nativeOnly_of_unsigned (singleCandidate_frame n).1
  have body : scatterSingle.nativeOnly = true := by decide
  simp only [rowLoop,Code.nativeOnly,cand,body,Bool.and_self]

/-- On every returning singleton row, zero-extension of its actual chronological choice word
reconstructs the selected diagonal bits. This yields the exact memory, cursors, private-choice
sequence, event signs and tick bound, retaining all original crossing and off-row values. -/
theorem recover (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (src : Set ℕ)
    (initial : Bank w) (m₀ : Memory w) (entry : D.Entry initial)
    (prepared : D.PreparedRow src m₀) (frameZ : (pub 0).val+56 ∈ src) (frameBank : (pub 0).val+88 ∈ src)
    (zAt : readings m₀ ((pub 0).val+56) = d^(n+1)) (bankAt : readings m₀ ((pub 0).val+88) = D.bank)
    (frameFit : (pub 0).val+88 < 2^w) (keys : d^(n+1)*d^(n+1) ≤ 2^w)
    (allocation : D.bank+d^(n+1)*d^(n+1)*len < 2^w)
    {es t mt} (run : Runs pub mac (rowLoop (singleCandidate n) scatterSingle) initial m₀ es t mt) :
    let E := D.withTape (ChoiceTape.extend (es.flatMap TeamRAM.Event.choices))
    TraceOK es (rowChoices E.selected E.localBits) es.length ∧
      traceCost es ≤ (∑ t : Fin (singlePairTrials n d), (6*n+17+3 + if D.selected t then startSingle.slots+5*len+2 else 1))+1 ∧
      E.At initial m₀ (singlePairTrials n d) t mt := by
  intro E
  let bs := es.flatMap TeamRAM.Event.choices
  let tape := ChoiceTape.extend bs
  have start : E.Entry initial := ⟨entry.zero,entry.one,entry.radix,entry.tails,entry.place,entry.left,
    entry.right,entry.start,entry.bound,entry.width,entry.selector,entry.crossing⟩
  obtain ⟨fs,y,my,canon,tr,cost,state⟩ := E.scatterRow_run pub mac src initial m₀ start
    (D.prepared_withTape tape m₀ prepared) frameZ frameBank zAt bankAt frameFit keys allocation
  obtain ⟨a,a',compat⟩ := ChoiceTape.compatible bs (ChoiceTape.offset D.privateWidth (singlePairTrials n d))
  have agree := (congrArg (· ++ a) (tr.2.1.trans (D.withTape_choices tape))).trans compat
  obtain ⟨rfl,rfl,rfl⟩ := unique_returns (native_tags n) canon run agree
  exact ⟨tr,cost,state⟩

/-- Equal actual private bits determine a unique chronological singleton-row return. -/
theorem unique {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {r m es t mt fs y my}
    (first : Runs pub mac (rowLoop (singleCandidate n) scatterSingle) r m es t mt)
    (second : Runs pub mac (rowLoop (singleCandidate n) scatterSingle) r m fs y my)
    (eqn : es.flatMap TeamRAM.Event.choices = fs.flatMap TeamRAM.Event.choices) :
    es = fs ∧ t = y ∧ mt = my :=
  unique_returns (native_tags n) first second (tail := []) (tail' := []) (by simpa using eqn)

end Cube.Scatter.SingleRowData

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedStageInverse
section
/-! # Converse and trace uniqueness for the complete oriented singleton stages -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open VPVNP.BurstRAM DiagonalResidueRAM Cube.Scatter Owned Cube.Physical.Owned

/-- The entire addressed setup and singleton row have native tags. -/
theorem singleStage_nativeOnly (n : ℕ) : (singleStage n).nativeOnly = true := by
  have setup : OwnedRowSetup.single.nativeOnly = true := by decide
  have candidate := (singleCandidate n).nativeOnly_of_unsigned (singleCandidate_frame n).1
  have body : scatterSingle.nativeOnly = true := by decide
  simp only [singleStage,rowLoop,Code.nativeOnly,setup,candidate,body,Bool.and_self]

/-- All PCs of the two successive setup and scatter stages, including both label swaps, are native. -/
theorem doubleStage_native (n : ℕ) : ∀ pc, (doubleStage n).program.tag pc = .native := by
  apply Code.program_tag_native
  have swap : OwnedRowSetup.swap.nativeOnly = true := by decide
  simp only [doubleStage,Code.nativeOnly,singleStage_nativeOnly,swap,Bool.and_self]

/-- Every return from the complete addressed singleton stage, including its frame reads, is
the physical scatter of the reconstructed diagonal values on that exact chronological tape. -/
theorem singleStage_recover {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : OwnedRowSetup.Layout) (D : SingleRowData n l.d (l.blocks*l.bc)) (src : Set ℕ)
    (r : Bank w) (m : Memory w) (entry : Entry D.axis D.left D.right r)
    (sel : r 36 = word w D.selector) (cross : r 37 = word w D.crossing)
    (loaded : l.Loaded n (readings pub) (readings m)) (fit : l.Fits w n (readings pub 0))
    (prepared : D.PreparedRow src m) (frameZ : (pub 0).val+56 ∈ src) (frameBank : (pub 0).val+88 ∈ src)
    (zAt : readings m ((pub 0).val+56) = l.d^(n+1)) (bankAt : readings m ((pub 0).val+88) = D.bank)
    (frameFit : (pub 0).val+88 < 2^w) (keys : l.d^(n+1)*l.d^(n+1) ≤ 2^w)
    (allocation : D.bank+l.d^(n+1)*l.d^(n+1)*(l.blocks*l.bc) < 2^w)
    {es t mt} (run : Runs pub mac (singleStage n) r m es t mt) :
    let E := D.withTape (ChoiceTape.extend (es.flatMap TeamRAM.Event.choices))
    let out := E.before m (singlePairTrials n l.d)
    TraceOK es (rowChoices E.selected E.localBits) es.length ∧ traceCost es ≤ singleStageCost D ∧
      Keeps r t ∧ t 36 = word w D.selector ∧ t 37 = word w out.1 ∧ mt = out.2 := by
  intro E out
  let bs := es.flatMap TeamRAM.Event.choices
  let tape := ChoiceTape.extend bs
  obtain ⟨fs,y,my,canon,tr,cost,state⟩ := singleStage_run pub mac l E src r m entry sel cross loaded fit
    (D.prepared_withTape tape m prepared) frameZ frameBank zAt bankAt frameFit keys allocation
  obtain ⟨a,a',compat⟩ := ChoiceTape.compatible bs (ChoiceTape.offset D.privateWidth (singlePairTrials n l.d))
  have agree := (congrArg (· ++ a) (tr.2.1.trans (D.withTape_choices tape))).trans compat
  obtain ⟨rfl,rfl,rfl⟩ := unique_returns ((singleStage n).program_tag_native (singleStage_nativeOnly n)) canon run agree
  exact ⟨tr,cost,state⟩

/-- Between distinct groups all singleton words are loaded from the shared crossing list. -/
theorem strictChoices {n d len : ℕ} (D : SingleRowData n d len) (strict : D.left ≠ D.right) :
    rowChoices D.selected D.localBits = [] := by
  have empty (t) : D.localBits t = [] := by rw [D.localBits_eq,ite_eq_right strict]
  simp [rowChoices,empty]

/-- If the two addressed passes run at opposite orientations of a strict row, the forward
image also characterizes every returning path. All loads, stores, old words and the restored
control bank agree with the prescribed, choice-free execution. -/
theorem strict_double_return {w n : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {r : Bank w} {m : Memory w} {l : OwnedRowSetup.Layout}
    (first second : SingleRowData n l.d (l.blocks*l.bc))
    (strictA : first.left ≠ first.right) (strictB : second.left ≠ second.right)
    {cost : ℕ} {Q : Bank w → Memory w → Prop}
    (forward : TraceRun pub mac (doubleStage n) r m
      (rowChoices first.selected first.localBits ++ rowChoices second.selected second.localBits) cost Q)
    {es t mt} (run : Runs pub mac (doubleStage n) r m es t mt) :
    TraceOK es [] es.length ∧ traceCost es ≤ cost ∧ Q t mt := by
  rw [strictChoices first strictA,strictChoices second strictB] at forward
  obtain ⟨fs,y,my,canon,tr,budget,post⟩ := forward
  have empty : fs.flatMap TeamRAM.Event.choices = [] := tr.2.1
  have agree : fs.flatMap TeamRAM.Event.choices ++ es.flatMap TeamRAM.Event.choices =
      es.flatMap TeamRAM.Event.choices ++ [] := by rw [empty]; simp
  obtain ⟨rfl,rfl,rfl⟩ := unique_returns (doubleStage_native n) canon run agree
  exact ⟨tr,budget,post⟩

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI
end
end
end

