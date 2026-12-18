module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Fused.B0357
public import OAI.Compact.P027
public import OAI.Grouped.G002
public import OAI.Grouped.G027
public import OAI.Grouped.G032
public import OAI.Grouped.G034
public import Mathlib.Data.Nat.Choose.Bounds
public import OAI.Fused.B0022
public import OAI.Grouped.G033
public import OAI.Fused.B0076x4
public import OAI.Grouped.G001
public import OAI.Fused.B0320x1
public import OAI.Grouped.G030
public import OAI.Grouped.G026
public import OAI.Compact.P044
public import OAI.Grouped.G021
public import OAI.Compact.P051
public import OAI.Grouped.G016
public import OAI.Grouped.G013
public import OAI.Grouped.G008
public import OAI.Fused.B0324
public import OAI.Fused.B0364
public import OAI.Fused.B0285x1
public import OAI.Grouped.G036
public import OAI.Grouped.G020

@[expose] public section

-- CLEAN MODULE OAI.Computability.BorderVNP.DiagonalExternalFragmentCover
section


/-! # Exact coverage of the live literal and secondary-pin fragment pass

The compact delivery scan visits every genuinely used free lane. Its surviving
rows cover only these lanes: reserved private metadata, exterior-field gaps,
and the unused suffix of the last site block supply no fragment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.Directory Packing.CellAddresses BorderVNP.Cube RoutingISA RoutingISA.SparseExterior
open scoped Classical

/-- Logical bit position in the final cell's supplied interval. -/
def Quad.atBit (q : Quad) (i : Fin q.width) : ℕ × ℕ := (q.cell,q.start+i.val)

variable {R r w link V g entries desc : ℕ}
local notation "D" => freeDirectory R r w link V g entries desc

/-- The third pass of the physical stream, after removing private descriptions. -/
def liveQuads (d : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (supplied base : ℕ → ℕ) :=
  (d.directory pp lp).filterMap (live supplied base)

private theorem cover_field (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)
    (pp lp : ℕ → ℕ × ℕ) (supplied base : ℕ → ℕ)
    (fit : ∀ a : FreeBlock R V, let dest := lp (a.1.val*V+a.2.val); dest.2+g ≤ supplied dest.1)
    (t : Fin (R+1)) (p : Fin r) (f : Fin 2) (j : Fin w) :
    ∃ q ∈ liveQuads D pp lp supplied base, ∃ i : Fin q.width,
      q.atBit i = laneAddress lp (freeLane hg room (fromField t p f j)) := by
  let a := freeLane hg room (fromField t p f j)
  let dest := lp (a.1.1.val*V+a.1.2.val)
  obtain ⟨row,member,e,he,_,_,_,_,hc,hs⟩ := freeLane_delivered hg room entries desc pp lp t p f j
  change row.cell = dest.1 at hc
  change row.slot+e = dest.2+a.2.val at hs
  have fits : dest.2+g ≤ supplied dest.1 := fit a.1
  have hslot : row.slot < supplied row.cell := by
    rw [hc]
    have := a.2.isLt
    omega
  let q : Quad := ⟨row.cell,row.slot,base row.cell+row.slot,row.width⟩
  have accepted : live supplied base row = some q := ite_eq_left ⟨hslot,Nat.zero_lt_of_lt he⟩
  exact ⟨q,List.mem_filterMap.mpr ⟨row,member,accepted⟩,⟨e,he⟩,Prod.ext hc hs⟩

/-- The compact scan contains a fragment for every original surviving argument. -/
theorem cover_free (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)
    (pp lp : ℕ → ℕ × ℕ) (supplied base : ℕ → ℕ)
    (fit : ∀ a : FreeBlock R V, let dest := lp (a.1.val*V+a.2.val); dest.2+g ≤ supplied dest.1)
    (z : FreePort R r w) :
    ∃ q ∈ liveQuads D pp lp supplied base, ∃ i : Fin q.width,
      q.atBit i = laneAddress lp (freeLane hg room z) := by
  rcases z with ⟨t,p,j|j⟩
  · exact cover_field hg room pp lp supplied base fit t p 0 j
  · exact cover_field hg room pp lp supplied base fit t p 1 j

/-- An address is emitted by the populated delivery pass exactly when it is
the address of a surviving literal or pin bit. -/
theorem liveQuads_atBit_iff (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)
    (pp lp : ℕ → ℕ × ℕ) (supplied base : ℕ → ℕ)
    (privateAfter : ∀ j : Fin entries, supplied (pp j.val).1 ≤ (pp j.val).2)
    (fit : ∀ a : FreeBlock R V, let dest := lp (a.1.val*V+a.2.val); dest.2+g ≤ supplied dest.1)
    (y : ℕ × ℕ) :
    (∃ q ∈ liveQuads D pp lp supplied base, ∃ i : Fin q.width, q.atBit i = y) ↔
      ∃ z : FreePort R r w, laneAddress lp (freeLane hg room z) = y := by
  constructor
  · rintro ⟨q,hq,i,rfl⟩
    obtain ⟨row,member,accepted⟩ := List.mem_filterMap.mp hq
    obtain ⟨index,hi,hrow,_⟩ := ((D).mem_directory_iff pp lp row).mp member
    let n : Fin (D).candidates := ⟨index,hi⟩
    have eq : (D).row pp lp n = row := hrow
    have h := retained_live_candidate D pp lp supplied base privateAfter n (eq ▸ accepted)
    obtain ⟨t,p,f,k,_,source⟩ := h
    obtain rfl := (eq.symm.trans source)
    unfold live at accepted
    split at accepted
    · obtain rfl := Option.some.inj accepted
      obtain ⟨j,_,pos⟩ := live_row_lane (entries := entries) (desc := desc) hg room lp t p f k i
      exact ⟨fromField t p f j,pos.symm⟩
    · cases accepted
  · rintro ⟨z,rfl⟩
    exact cover_free hg room pp lp supplied base fit z

variable {dim C m n : ℕ} (N : Network dim (FreeBlock R V) (fun _ => g)) (cell : N.Site → Fin C)
    (edgeID : N.Edge ↪ Fin m) (portID : FreeBlock R V ↪ Fin n)

/-- At the true live placement even a padded grouped word that shares a cell
with many other words has fragments precisely on the lanes in the free-port
embedding. -/
theorem liveQuads_lane_iff (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)
    (pp lp : ℕ → ℕ × ℕ) (supplied base : ℕ → ℕ)
    (privateAfter : ∀ j : Fin entries, supplied (pp j.val).1 ≤ (pp j.val).2)
    (place : LivePlacement N cell edgeID portID lp)
    (counts : ∀ c : Fin C, supplied c.val = suppliedSize N cell c) (a : Σ _ : FreeBlock R V, Fin g) :
    (∃ q ∈ liveQuads D pp lp supplied base, ∃ i : Fin q.width, q.atBit i = laneAddress lp a) ↔
      ∃ z : FreePort R r w, freeLane hg room z = a := by
  rw [liveQuads_atBit_iff hg room pp lp supplied base privateAfter
    (live_base_fits N cell edgeID portID place supplied counts)]
  exact exists_congr fun z => (laneAddress_injective N cell edgeID portID place).eq_iff

/-- Specialization to the actual native private-table image. Its owner and slot words
supply the separation required by the filter. -/
theorem liveQuads_native_lane_iff {W : ℕ} (l : PrivatePlacement.Layout) (before after : ℕ → ℕ)
    (image : l.Image before l.entries after) (valid : l.Fits W before)
    (oldCell : Fin l.entries → Fin C)
    (owners : ∀ j : Fin l.entries, l.owner before j.val = (oldCell j).val)
    (stored : ∀ c : Fin C, before (l.supplied+c.val) = suppliedSize N cell c)
    (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g) (lp : ℕ → ℕ × ℕ) (supplied base : ℕ → ℕ)
    (place : LivePlacement N cell edgeID portID lp)
    (counts : ∀ c : Fin C, supplied c.val = suppliedSize N cell c) (a : Σ _ : FreeBlock R V, Fin g) :
    (∃ q ∈ liveQuads (freeDirectory R r w link V g l.entries l.desc) (ISA.placement after l.raw) lp supplied base,
      ∃ i : Fin q.width, q.atBit i = laneAddress lp a) ↔ ∃ z : FreePort R r w, freeLane hg room z = a := by
  exact liveQuads_lane_iff N cell edgeID portID hg room _ lp supplied base
    (private_after_of_image l before after supplied image valid (fun j => by rw [owners j,stored,counts]))
    place counts a

/-- Every used free lane occurs in the stable per-cell span list extracted from
the full three-pass stream. Its fragment reads the addressed bit of the dense
received data at the cell's actual absolute bank pointer. -/
theorem spans_free_lane (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)
    (pp lp : ℕ → ℕ × ℕ) (supplied : ℕ → ℕ)
    (fit : ∀ a : FreeBlock R V, let dest := lp (a.1.val*V+a.2.val); dest.2+g ≤ supplied dest.1)
    (l : HostScatter.Layout) (m : ℕ → ℕ) (data : ℕ → ℕ → Bool) (z : FreePort R r w) :
    let pos := laneAddress lp (freeLane hg room z)
    ∃ s ∈ spans (stream l m supplied ((D).directory pp lp)) data pos.1, ∃ i : Fin s.bits.length,
      s.start+i.val = pos.2 ∧ s.source+i.val = m (l.cells+2*pos.1+1)+pos.2 ∧
      s.bits[i.val] = data pos.1 pos.2 := by
  intro pos
  let base := fun c => m (l.cells+2*c+1)
  obtain ⟨q,hq,i,he⟩ := cover_free (entries := entries) (desc := desc) hg room pp lp supplied base fit z
  change q.atBit i = pos at he
  have mem : q ∈ stream l m supplied ((D).directory pp lp) := List.mem_append_right _ hq
  have located := (stream_located l m supplied _ q mem).2
  have hc : q.cell = pos.1 := congrArg Prod.fst he
  have hs : q.start+i.val = pos.2 := congrArg Prod.snd he
  have len : (q.span data).bits.length = q.width := by simp [Quad.span]
  refine ⟨q.span data,List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨mem,by simp [hc]⟩,rfl⟩,
    ⟨i.val,i.isLt.trans_eq len.symm⟩,hs,?_,?_⟩
  · change q.source+i.val = _
    rw [located,hc,Nat.add_assoc,hs]
  · simp [Quad.span,hc,hs]

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI
end

-- CLEAN MODULE OAI.Compact.P091
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedGridWidthBudget
section


/-! # Total width of the public neighbor grid

The paper routes one fixed width along every directed channel. Multiplying
the two rounded endpoint capacities by the number of sites recovers the
total leaf and vertex budgets, up to one additional site count each. The
cubic diameter of the deck contributes three binary address logarithms.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPlacement

open CoverScale TeamScales
open scoped Classical

private theorem block_product_le (n V : ℕ) :
    V * blockWidth n V ≤ n + V := by
  unfold blockWidth
  rw [Nat.ceilDiv_eq_add_pred_div]
  exact (Nat.mul_div_le _ _).trans (by omega)

/-- The depth of a stable product deck with at most the physical slot
budget is bounded by the actual machine address width. -/
theorem depth_le_logWidth (I : Type) [Fintype I] [Nonempty I] {d r n : ℕ}
    (hv : sites I (d+1) ≤ r*n) : d ≤ logWidth r n := by
  have hpow : 2^d ≤ sites I (d+1) := by
    rw [sites_stable]
    have hv1 : 0 < sites I 1 := Fintype.card_pos
    exact (Nat.pow_le_pow_left (one_lt_factor I) _).trans (Nat.le_mul_of_pos_right _ hv1)
  rw [Shortening.PublicCapacity.public_logWidth]
  exact (Nat.le_log_of_pow_le (by decide) hpow).trans ((Nat.log_le_clog 2 _).trans
    (Nat.clog_mono_right _ (hv.trans (by nlinarith))))

/-- Every site and uniform Cayley channel, with the rounded block widths and
the actual integral congestion bound used by the public routing. The bound
is independent of the private routing choices and of the team size. -/
theorem grid_width_budget_with_factor (I : Type) [Fintype I] [Nonempty I] {q d r n s : ℕ} {τ C : ℝ} (hC : 1 ≤ C)
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hτ : 0 ≤ τ)
    (hsite : (sites I (d+1) : ℝ) ≤ r * (n : ℝ) ^ (9/10 : ℝ)) (hs : (s : ℝ) ≤ C * volume τ r n) :
    let V := sites I (d+1)
    let H := cableWidth (I → Cover.Deck (d+2)) (endpointBudget (r*n) s V) (q*(1+3*d^3))
    (V : ℝ) * H ≤ (96 * (4*q+1) + 1 : ℝ) * (C * volume τ r n) * (logWidth r n : ℝ)^3 := by
  let V := sites I (d+1)
  let L := logWidth r n
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hL : 1 ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from Shortening.PublicCapacity.public_logWidth ..]
    have h := Nat.clog_mono_right 2 (show 2 ≤ 2*n*r by nlinarith)
    exact (show 1 = Nat.clog 2 2 by decide).le.trans h
  have hV : V ≤ r*n := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul]
    apply hsite.trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    simpa using (Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (9/10:ℝ) ≤ 1))
  have hslots : ((r*n : ℕ) : ℝ) ≤ volume τ r n := by
    rw [Nat.cast_mul]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    simpa using (Real.rpow_le_rpow_of_exponent_le hn' (by linarith : 1 ≤ 1+τ/20))
  have hbudget : volume τ r n ≤ C * volume τ r n :=
    le_mul_of_one_le_left ((Nat.cast_nonneg (r*n)).trans hslots) hC
  have hd : d ≤ L := depth_le_logWidth I hV
  have hc : Nat.clog 2 V ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from Shortening.PublicCapacity.public_logWidth ..]
    exact Nat.clog_mono_right 2 (hV.trans (by nlinarith))
  have hh : q*(1+3*d^3)+1 ≤ (4*q+1)*L^3 := by
    have hp := Nat.pow_le_pow_left hd 3
    have hp' : 1 ≤ L^3 := Nat.one_le_pow _ _ hL
    nlinarith [Nat.mul_le_mul_left q hp,Nat.mul_le_mul_left q hp']
  have endp : V * endpointBudget (r*n) s V ≤ 3*(r*n+s+2*V) := by
    unfold endpointBudget
    have h1 := block_product_le (r*n) V
    have h2 := block_product_le s V
    nlinarith
  have hlog : L ≤ L^3 := by nlinarith [Nat.one_le_pow 2 L hL,Nat.mul_le_mul_left L (Nat.one_le_pow 2 L hL)]
  have hcount : Fintype.card (I → Cover.Deck (d+2)) = V := by
    unfold V sites
    simp only [← Nat.card_eq_fintype_card]
  let H := cableWidth (I → Cover.Deck (d+2)) (endpointBudget (r*n) s V) (q*(1+3*d^3))
  have hraw : V*H ≤ (24*(r*n+s+2*V)*(4*q+1)+V)*L^3 := by
    unfold H cableWidth
    rw [hcount]
    calc
      _ = 8*(V*endpointBudget (r*n) s V)*(q*(1+3*d^3)+1) + V*Nat.clog 2 V := by ring
      _ ≤ 8*(3*(r*n+s+2*V))*((4*q+1)*L^3) + V*L^3 := by
        gcongr; exact hc.trans hlog
      _ = _ := by ring
  have hv' : (V : ℝ) ≤ volume τ r n := (Nat.cast_le.mpr hV).trans hslots
  have hraw' : (V : ℝ)*H ≤ (24*((r*n : ℕ)+s+2*(V : ℝ))*(4*q+1)+V)*(L : ℝ)^3 := by
    exact_mod_cast hraw
  let B := C * volume τ r n
  have hvB : (V : ℝ) ≤ B := hv'.trans hbudget
  apply hraw'.trans
  calc
    _ ≤ (24*(B+B+2*B)*(4*q+1)+B)*(L : ℝ)^3 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply add_le_add _ hvB
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact add_le_add (add_le_add (hslots.trans hbudget) hs) (mul_le_mul_of_nonneg_left hvB (by norm_num))
    _ = _ := by dsimp only [B]; ring

/-- The unit-volume specialization of the uniform grid bound. -/
theorem grid_width_budget (I : Type) [Fintype I] [Nonempty I] {q d r n s : ℕ} {τ : ℝ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hτ : 0 ≤ τ)
    (hsite : (sites I (d+1) : ℝ) ≤ r * (n : ℝ) ^ (9/10 : ℝ)) (hs : (s : ℝ) ≤ volume τ r n) :
    let V := sites I (d+1)
    let H := cableWidth (I → Cover.Deck (d+2)) (endpointBudget (r*n) s V) (q*(1+3*d^3))
    (V : ℝ) * H ≤ (96 * (4*q+1) + 1 : ℝ) * volume τ r n * (logWidth r n : ℝ)^3 := by
  simpa only [one_mul] using
    (grid_width_budget_with_factor I (q := q) (s := s) (C := 1) le_rfl hn hr hτ hsite (by simpa only [one_mul] using hs))

end Packing.GridPlacement

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.CellPacketGeometryDescriptorInverse
section


/-! # Exact readback of the inverse descriptor permutation from the joint output -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open ParseBatchSort Packing.Word VPVNP.VerifierNetwork


variable {σ E : Type*} [Fintype σ] [Fintype E] {p d k w : ℕ}

/-- The actual inverse descriptor array is the inverse of the second
permutation in the joint geometry output. Its ordinal bound holds
independently of the descriptor payload values. -/
theorem descriptorInverse_of_output (source : Frame σ (Columns p d k w E))
    (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p))) (x : σ → Bool) (dest : ℕ)
    (mem : ℕ → ℕ) (wide : 2^d ≤ 2^w)
    (output : ∀ i : Fin (Total p d), mem (dest+i.val) =
      value (fun j => (joint source expr).eval x (.inl (i,j)))) :
    ∃ π : Equiv.Perm (Fin (2^d)), ∀ i, mem (descriptorBank dest p+2^d+i.val) = (π.symm i).val := by
  let rows := (descRows (k := k) (w := w) expr).eval ((pre source).eval x)
  obtain ⟨π,_,_,inverse⟩ := sortedFrame_values rows wide
  refine ⟨π,fun i => ?_⟩
  have atWord := output (outputIndex (.inr (.inr i)))
  have bits := funext (joint_second source expr x (.inr i))
  simpa only [descriptorBank,Nat.add_assoc,outputIndex,Sum.map_inr,finSumFinEquiv_apply_right,Fin.val_natAdd] using
    (atWord.trans ((congrArg value bits).trans (inverse i)))

end CellPacketGeometry

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.CubeScatterArenaAllocation
section


/-! # Concrete packet, singleton, team-row source, and checker allocations -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks BorderVNP.Cube.TeamRowSources
open CubeHeaderInstall

/-- Team-row ABI with the actual native owner, powers, and directed-view arrays in this arena. -/
def Layout.scanner (a : Layout) (frame team axis selectors : ℕ) : TeamRowPrepare.Layout :=
  ⟨frame,a.header.header,a.header.d,axis,selectors,a.ownerBase,a.pairBase,a.pairStride,team⟩

/-- Order of the immutable arrays installed after the directory of owned vertices. -/
theorem Layout.source_order (a : Layout) : a.publicBase ≤ a.powerBase ∧
    a.powerBase+(a.n+1) ≤ a.ownerBase ∧ a.ownerBase+a.header.d ≤ a.pairBase := by
  simp only [powerBase,ordinalBase,widthBase,dataMean,cableMean,demands,nodes,heads,groupWeights,teamTotals,
    ownerBase,pairBase,TableLayout.reserveEnd,records,hostDirectory,pairDirectory]
  omega

/-- Genuine primary and secondary pointers produce the allocation premises of every
native owned row. The immutable arrays after the vertex directory use the high side
of the preservation bounds. -/
theorem Layout.scanner_allocation (a : Layout) (frame team axis selectors w : ℕ)
    (A : Data a.n a.header.d a.header.blocks a.b a.h a.K a.s)
    (packet : A.packetBase = a.header.packetBase) (single : A.singleBase = a.singleBank)
    (frameLow : frame+112 ≤ a.header.header) (axes : a.header.a = a.n+1)
    (alphabet : 0 < a.header.d) (payload : 0 < a.header.blocks*(a.h*a.b))
    (width : 0 < bankWidth a.n a.b a.h a.K a.s) (fit : a.stop < 2^w)
    (finiteCube : max (Fintype.card (Selector a.n a.K a.h)) (2^(a.n+1)) < 2^w) :
    Allocation A (a.scanner frame team axis selectors) a.powerBase a.vertexBase a.publicBase w := by
  let l := a.scanner frame team axis selectors
  let row := rowLayout A l a.powerBase
  have d : l.d = a.header.d := rfl
  have packetEnd : A.packetBase+(a.header.d*a.header.d)^(a.n+1)*2*a.header.blocks*bankWidth a.n a.b a.h a.K a.s ≤ A.singleBase := by
    rw [packet,single]; unfold Layout.singleBank Layout.packetEnd bankStop; omega
  have singleEnd : A.singleBase+a.header.d^(a.n+1)*a.header.d^(a.n+1)*(a.header.blocks*(a.h*a.b)) = a.vertexBase := by
    simp [single,vertexBase,Layout.alphabet,pow_two]
  have declaration : a.header.header+13+2*(a.header.d*a.header.d*(a.n+1))+(a.n+1) = A.packetBase := by
    simp [packet,Inputs.packetBase,Inputs.entries,axes]
  obtain ⟨_,sv,_,vp,pb,cs⟩ := a.separated
  obtain ⟨powerLow,powerOwner,ownerLow⟩ := a.source_order
  have pv : a.vertexBase ≤ a.publicBase := Nat.le_add_right _ _
  have pstop : a.pairBase ≤ a.stop := (Nat.le_add_right _ _).trans (pb ▸ cs)
  obtain ⟨pr,sr⟩ := bankRooms row w a.n a.b a.h a.K a.s frame A.singleBase a.stop alphabet payload width
    (show frame+112 ≤ A.packetBase by omega) (show a.header.header+13 ≤ A.packetBase by omega)
    (powerOwner.trans ((Nat.le_add_right _ _).trans (ownerLow.trans pstop))) packetEnd
    (singleEnd.le.trans (pv.trans (vp.trans pstop))) fit finiteCube
  exact ⟨pr,sr,packetEnd,singleEnd.le,(vp.trans pstop).trans_lt fit,by change frame+112 ≤ _; omega,
    by change a.header.header+13 ≤ _; omega,declaration.le,Or.inr (powerLow.trans ((Nat.le_add_right _ _).trans powerOwner)),
    Or.inr powerLow,Or.inr vp⟩

/-- Every immutable word of the scanner is outside the exact scratch intervals of
the checker. The source includes the declaration and total rows, group owners,
primary and secondary headers, alphabet powers and every directed view. -/
theorem Layout.scanner_checker_protected (a : Layout) (frame team axis selectors : ℕ)
    (frameLow : frame+112 ≤ a.header.header) (axes : a.header.a = a.n+1) (alphabet : 0 < a.header.d)
    {j : ℕ} (hj : j ∈ source (a.scanner frame team axis selectors) a.powerBase a.n) :
    LocalRow.Protected a.n a.h (a.header.header+13) a.packetEnd j := by
  have declaration : a.header.header+13+2*(a.header.d*a.header.d*(a.n+1))+(a.n+1) = a.header.packetBase := by
    simp [Inputs.packetBase,Inputs.entries,axes]
  have actualLen : a.n+1 ≤ a.header.d*a.header.d*(a.n+1) :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos alphabet alphabet)
  have packetHigh : a.header.packetBase ≤ a.packetEnd := Nat.le_add_right _ _
  obtain ⟨sg,sv,_,vp,_,_⟩ := a.separated
  have pv : a.vertexBase ≤ a.publicBase := Nat.le_add_right _ _
  obtain ⟨powerLow,powerOwner,ownerLow⟩ := a.source_order
  simp only [source,scanner,Set.mem_union,Set.mem_Ico] at hj
  rcases hj with ((decl|own)|(((prim|head)|power)|view)) <;>
    rcases ‹_ ∧ _› with ⟨lo,hi⟩ <;> unfold LocalRow.Protected <;> omega

/-- The entire protected input inventory is below the next fresh arena,
where the signed evaluator installs the fixed cube recipes and table identifiers. -/
theorem Layout.scanner_source_lt (a : Layout) (frame team axis selectors : ℕ)
    (frameLow : frame+112 ≤ a.header.header) (axes : a.header.a = a.n+1)
    {j : ℕ} (hj : j ∈ source (a.scanner frame team axis selectors) a.powerBase a.n) : j < a.stop := by
  have declaration : a.header.header+13+2*(a.header.d*a.header.d*(a.n+1))+(a.n+1) = a.header.packetBase := by
    simp [Inputs.packetBase,Inputs.entries,axes]
  have packetHigh : a.header.packetBase ≤ a.packetEnd := Nat.le_add_right _ _
  have vertexPublic : a.vertexBase ≤ a.publicBase := Nat.le_add_right _ _
  obtain ⟨sg,sv,_,vp,pb,cs⟩ := a.separated
  obtain ⟨powerLow,powerOwner,ownerLow⟩ := a.source_order
  rw [pow_two,Nat.mul_comm (a.header.d*a.header.d) a.pairStride] at pb
  simp only [source,scanner,Set.mem_union,Set.mem_Ico] at hj
  rcases hj with ((decl|own)|(((prim|head)|power)|view)) <;> rcases ‹_ ∧ _› with ⟨lo,hi⟩ <;> omega

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.CubeTeamOwnedArenaFacts
section


/-! # Row directory, table, and pointer bounds for an actual evaluation arena -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.Owned BorderVNP.Cube.TeamRows
open BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks BorderVNP.Cube.TeamRowSources VPVNP.BurstRAM

/-- Native fixed-length selector spelling for every distinct symbol row of the arena. -/
def Layout.rowSelectorBits (a : Layout) := a.header.volume a.n (selectorWidth a.n a.K a.h)

/-- The true selector-prefix field equals the number of raw selector bits used
by the side iterator. -/
theorem Layout.rowSelectorBits_eq (a : Layout) : a.rowSelectorBits =
    2*a.header.blocks*(a.header.d.choose 2)^a.n*
      VPVNP.MotifWidths.selectorBits a.K (Fintype.card (Edge (a.n+1))) a.h := by
  simp [rowSelectorBits,CubeHeaderInstall.Inputs.volume,selectorWidth,VPVNP.MotifWidths.selectorBits,Selector]

/-- The real native row inputs and the geometric local-check inputs have the
same layout when the packet base is placed at its arena address. -/
theorem Layout.rowLayout_eq (a : Layout) (frame team axis sels : ℕ)
    (A : Data a.n a.header.d a.header.blocks a.b a.h a.K a.s) (packet : A.packetBase = a.header.packetBase) :
    TeamRowSources.rowLayout A (a.scanner frame team axis sels) a.powerBase =
      LocalRow.rowLayout a.header a.b a.h a.powerBase := by
  simp [TeamRowSources.rowLayout,LocalRow.rowLayout,scanner,packet]

/-- The allocated directory covers all triples emitted by a team, including a
team that owns both roles of every strict row. -/
theorem Layout.scanner_capacity (a : Layout) (frame team axis sels : ℕ) (owner : ℕ → ℕ) :
    let l := a.scanner frame team axis sels
    a.vertexBase+3*vertexPrefix l owner a.n a.header.blocks (l.d*l.d) ≤ a.publicBase := by
  intro l
  have each : strictVertices a.n a.header.d a.header.blocks ≤
      packetTrials a.n a.header.d a.header.blocks*2^(a.n+1) := by
    have ch : a.header.d.choose 2 ≤ a.header.d*a.header.d := by
      simpa only [pow_two] using Nat.choose_le_pow a.header.d 2
    have pow := Nat.pow_le_pow_left ch a.n
    have slots := Nat.mul_le_mul_left (2*a.header.blocks) pow
    have corners : 2^a.n ≤ 2^(a.n+1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    have bounds := Nat.mul_le_mul slots corners
    simpa only [strictVertices,packetTrials,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using bounds
  have num : vertexPrefix l owner a.n a.header.blocks (l.d*l.d) ≤ a.vertexCap := by
    unfold vertexPrefix
    calc
      _ ≤ ∑ _k ∈ Finset.range (l.d*l.d), packetTrials a.n a.header.d a.header.blocks*2^(a.n+1) := by
        apply Finset.sum_le_sum
        intro k _
        split
        · exact each
        · exact Nat.zero_le _
      _ = a.vertexCap := by simp [vertexCap,l,scanner,pow_two,Nat.mul_assoc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 3 num) _

/-- All native outer row cursor calculations fit in the shared arena. -/
theorem Layout.scanner_fits (a : Layout) (w frame team axis : ℕ)
    (low : frame+112 ≤ a.header.header) (high : a.stop < 2^w) (square : a.header.d*a.header.d < 2^w) :
    (a.scanner frame team axis a.rowSelectorBits).Fits w := by
  let l := a.scanner frame team axis a.rowSelectorBits
  have bank := a.separated
  have pr := a.source_order
  have pairStop : a.pairBase ≤ a.stop := (Nat.le_add_right _ _).trans (bank.2.2.2.2.1 ▸ bank.2.2.2.2.2)
  have header : a.header.header+13 ≤ a.packetEnd := by
    unfold packetEnd CubeHeaderInstall.bankStop CubeHeaderInstall.Inputs.packetBase
    omega
  have endTo : a.packetEnd < a.publicBase := by
    have before := bank.2.1
    unfold singleBank at before
    unfold publicBase
    omega
  refine ⟨by dsimp only [scanner]; omega,by dsimp only [scanner]; omega,square,pr.2.2.trans (pairStop.trans high.le),?_⟩
  intro q hq
  change q < a.header.d*a.header.d at hq
  have iq := Nat.mul_le_mul_left a.pairStride hq
  rw [Nat.mul_succ] at iq
  have endView : a.pairBase+a.pairStride*(a.header.d*a.header.d) ≤ a.stop := by
    rw [← pow_two,Nat.mul_comm]
    exact bank.2.2.2.2.1 ▸ bank.2.2.2.2.2
  have sz : a.rowSelectorBits < a.pairStride := by unfold rowSelectorBits pairStride; omega
  change a.pairBase+a.pairStride*q+(if q/a.header.d=q%a.header.d then 0 else a.rowSelectorBits) < 2^w
  split <;> omega

/-- The actual declared table and H[0], H[1] reside in the protected sources of
the outer scan, so future row writes cannot invalidate their word addresses. -/
theorem Layout.checkImage (a : Layout) {w : ℕ} (frame team axis sels : ℕ)
    (A : Data a.n a.header.d a.header.blocks a.b a.h a.K a.s)
    (m : Memory w) (rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ) (axes : a.header.a = a.n+1)
    (actual : readings m a.header.header = a.header.header+13)
    (claimed : readings m (a.header.header+1) = a.header.header+13+a.header.entries)
    (table : CubeLengths.StoredRows (readings m) (a.header.header+13+a.header.entries) rows) :
    let l := a.scanner frame team axis sels
    CheckImage (TeamRowSources.rowLayout A l a.powerBase) (source l a.powerBase a.n) a.n
      (a.header.header+13) (a.header.header+13+a.header.entries) rows m := by
  intro l
  refine ⟨actual,claimed,table,?_,?_⟩
  · have he (k : ℕ) (hk : k < 13) : a.header.header+k ∈ source l a.powerBase a.n :=
      Or.inr (Or.inl (Or.inl (Or.inr ⟨Nat.le_add_right ..,Nat.add_lt_add_left hk _⟩)))
    exact ⟨he 0 (by decide),he 1 (by decide)⟩
  · intro u v j
    have hv := (CubeLengths.entryOrder a.header.d (a.n+1) ((u,v),j)).isLt
    apply Or.inl
    apply Or.inl
    change _ ≤ _ ∧ _ < _
    simp only [l,scanner,TeamRowSources.rowLayout,CubeHeaderInstall.Inputs.entries,axes] at *
    omega

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0355x1
section


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryBoundaries
section
/-! # The exclusive end address and static report width of each sparse cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.Schema

open CellSparse CellSparse.Packet


variable {C p d H dest : ℕ} {S Orig E : Type} {D : SiteWords.Directory S Orig C}
variable {pin : Orig → E} {arg : E → ℕ} {mem : ℕ → ℕ}
variable {fit : C+D.words.length+C ≤ 2^p} {space : C+(coords (D.referenceRows pin).length).length+C ≤ 2^d}
variable {π : Equiv.Perm (Fin (2^p))}

/-- The actual stop marker is strictly after the start, and it is the exclusive
end of the native three-word descriptor interval, even for a cell with no sites. -/
theorem Buffers.descriptor_end
    (h : Buffers D fit space dest H (fun i => ((D.referenceRows pin).get i).2)
      (fun i => ((D.referenceRows pin).get i).1) arg mem π) (c : Fin C) :
    let bank := descriptorBank dest p
    let lo := Markers.start space c
    let hi := Markers.stop space c
    let r := sectionRange mem bank lo hi
    mem (bank+(2^d+lo.val)) < mem (bank+(2^d+hi.val)) ∧
      r.1+r.2 = bank+mem (bank+(2^d+hi.val)) := by
  intro bank lo hi r
  have len := (h.chunks c).1
  rw [selected_eq] at len
  change mem (bank+(2^d+hi.val))-mem (bank+(2^d+lo.val))-1 = _ at len
  simp only [List.length_append,List.length_cons,List.length_nil] at len
  change _ ∧ bank+mem (bank+(2^d+lo.val))+1+(mem (bank+(2^d+hi.val))-mem (bank+(2^d+lo.val))-1) = _
  omega

end CellPacketGeometry.Schema

namespace CellPacketGeometry.LiveWords

open CellSparse CellSparse.Packet

variable {E I Orig : Type} {s C : ℕ}

/-- The numeric report addresses come from the branch. The local prepass reads
their width from a public length-only table generated from the template. -/
def Template.reportWordCount (T : Template E I Orig s C) (c : Fin C) : ℕ :=
  1+((T.reports c).map fun row => 1+row.length).sum

/-- The length-only control gives the exact word count of the real report section. -/
theorem Template.reportWordCount_eq (T : Template E I Orig s C) (owner : Fin s → Fin C)
    (args : E → ℕ) (fields : Fin s → I → ℕ) (c : Fin C) :
    T.reportWordCount c = (fieldList vector ((T.directory owner args fields).reports c)).length := by
  simp [Template.reportWordCount,Template.directory,fieldList,vector,List.length_flatMap,List.map_map,
    Function.comp_def,Nat.add_comm]

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryFixed
section
/-! # Executing a fixed geometry gate table against the branch's sparse directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.Schema

open PackedHistogram ParseBatchSort Packing.Word VPVNP.VerifierNetwork GeometryFrameEncoding
open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open GeometryAdvice RoutingISA.CellPacket

variable {σ E S Orig : Type} [Fintype σ] [Fintype E] {C N M p d k w u : ℕ}

/-- A fixed gate table can be validated directly against the typed directory on
each input. Only the static reference operands must agree between branches.
Owner labels and numeric operands are evaluated by the shared source circuit. -/
theorem execute_fixed (fit : C+N+C ≤ 2^p) (space : C+(coords M).length+C ≤ 2^d)
    (H : ℕ) (refs : Fin M → Reference N E) (up : Frame σ (Pins N M k w E))
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : RoutingISA.Bank w) (m : Memory w)
    (f : BroadcastFrame) (a : Stripe) (L : RoutingISA.Pins.Layout) (P : RoutingISA.Pins.ProcessorFields L)
    (l : GeometryOutput.Layout) (base start : ℕ) (src : Fin u → ℕ)
    (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) (x : Fin u → Bool)
    (frameFits : f.Fits w (pub 0).val) (stripeFits : a.Fits f w (pub 0).val)
    (keysFit : C < 2^k) (sourceFit : l.dest+2^p < 2^w) (hd : 2^d ≤ 2^w)
    (header : H < 2^w) (one : 1 < 2^w)
    (D : SiteWords.Directory S Orig C) (pin : Orig → E)
    (nEq : N = D.words.length) (mEq : M = (D.referenceRows pin).length)
    (same : ∀ i, (cast (congrArg (fun n => Reference n E) nEq) (refs i)) =
      ((D.referenceRows pin).get (i.cast mEq)).2) :
    let input := fun i => (pins i).elim (Sum.elim x Fin.elim0) id
    let t := compile (joint (source C p d up) (expression C d fit l.dest H refs)) pins
    GeometryOutput.Placement pub l base start a.dense src t →
    PhysicalInput pub m f a L P l base start src t x →
    up.eval input (.inr (.inr (.inr ()))) = true →
    (∀ i : Fin N, (D.words[i.val]?).map (fun z => (z.1.val,z.2)) =
      some (value (fun j => up.eval input (.inl (i,.inl j))),value (fun j => up.eval input (.inl (i,.inr j))))) →
    (∀ i : Fin M, value (fun j => up.eval input (.inr (.inl (i,j)))) =
      ((D.referenceRows pin).get (i.cast mEq)).1.val) →
    ∃ es z mz, ∃ π : Equiv.Perm (Fin (2^p)),
      Runs pub mac reconstruct s m es z mz ∧ traceCost es ≤ GeometryAdviceRate.ticks t.size u (Total p d) w w ∧
      Buffers D (nEq ▸ fit) (mEq ▸ space) l.dest H (fun i => ((D.referenceRows pin).get i).2)
        (fun i => ((D.referenceRows pin).get i).1)
        (fun e => value fun j => up.eval input (.inr (.inr (.inl (e,j))))) (readings mz) π ∧
      ∀ bits fs, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,s⟩ m bits = some fs ↔
        fs = es ∧ bits = es.map TeamRAM.Event.choices := by
  subst N
  subst M
  have refs_eq : refs = fun i => ((D.referenceRows pin).get i).2 := funext same
  subst refs
  intro input t layout physical valid words owners
  have both i := words i
  simp only [List.getElem?_eq_getElem (Fin.isLt _),Option.map_some,Option.some.injEq,Prod.mk.injEq] at both
  exact execute_buffers D fit space H _ _ up pub mac s m f a L P l base start src pins x frameFits
    stripeFits keysFit sourceFit hd header one layout physical valid (fun i => (both i).1.symm)
    (fun i => (both i).2.symm) owners

end CellPacketGeometry.Schema

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometrySpanShape
section
/-! # Static geometry ordinal formulas

The actual absolute indices used as the public descriptor operands depend only on
the lengths of the local public encodings in their original order. A change of cell
labels or of scalar payloads at fixed lengths leaves these indices fixed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open CellSparse CellSparse.Packet
open CellSparse.Packet.Source (Box boxPart)

variable {C : ℕ} {S Orig : Type}

/-- Length of a source block in raw order ignores all current cell labels. -/
theorem siteRows_length (owner : S → Fin C) (emit : S → List ℕ) (sites : List S) :
    (siteRows owner emit sites).length = (sites.map fun s => (emit s).length).sum := by
  simp [siteRows,List.length_flatMap,tag]

private theorem constant_length (owner : S → Fin C) (emit : S → List ℕ) (sites : List S) (n : ℕ)
    (shape : ∀ s, (emit s).length = n) : (siteRows owner emit sites).length = sites.length*n := by
  rw [siteRows_length]
  simp only [shape]
  rw [show (fun _ : S => n) = Function.const S n from rfl,List.map_const,List.sum_replicate_nat]

private theorem pos_cast {raw : List (Fin C × ℕ)} {c : Fin C} {a b : ℕ} (ab : a=b)
    (x : Position raw c a) (t : Position raw c a = Position raw c b) :
    (t.mp x).ordinal = x.ordinal := by subst b; rfl

private theorem pos_rec {raw : List (Fin C × ℕ)} {c : Fin C} {a b : ℕ} (h : a=b)
    (x : Position raw c a) : (h ▸ x : Position raw c b).ordinal = x.ordinal := by subst b; rfl

private theorem span_rec {raw : List (Fin C × ℕ)} {c : Fin C} {a b n : ℕ} (h : a=b)
    (x : Span raw c a n) :
    (h ▸ x : Span raw c b n).first.ordinal = x.first.ordinal ∧
    (h ▸ x : Span raw c b n).last.ordinal = x.last.ordinal := by subst b; exact ⟨rfl,rfl⟩

private theorem position_val {raw : List (Fin C × ℕ)} (c : Fin C) (pre : List (Fin C × ℕ))
    (xs : List ℕ) (post : List (Fin C × ℕ)) (split : raw = pre++tag c xs++post) (i : Fin xs.length) :
    (position c pre xs post split i).ordinal.val = pre.length+i.val := by subst raw; rfl

private theorem span_first {raw : List (Fin C × ℕ)} (c : Fin C) (pre : List (Fin C × ℕ))
    (xs : List ℕ) (post : List (Fin C × ℕ)) (split : raw = pre++tag c xs++post) (ne : 0<xs.length) :
    (span c pre xs post split ne).first.ordinal.val = pre.length := by
  exact position_val c pre xs post split ⟨0,ne⟩

private theorem span_last {raw : List (Fin C × ℕ)} (c : Fin C) (pre : List (Fin C × ℕ))
    (xs : List ℕ) (post : List (Fin C × ℕ)) (split : raw = pre++tag c xs++post) (ne : 0<xs.length) :
    (span c pre xs post split ne).last.ordinal.val = pre.length+(xs.length-1) := by
  unfold span
  simp only
  rw [pos_cast (by dsimp only; omega)]
  exact position_val c pre xs post split ⟨xs.length-1,by omega⟩

/-- Each cell header occupies exactly two raw words at its hardwired cell offset. -/
theorem Directory.header_ordinals (D : Directory S Orig C) (c : Fin C) :
    (D.headerSpan c).first.ordinal.val = c.val*2 ∧ (D.headerSpan c).last.ordinal.val = c.val*2+1 := by
  unfold Directory.headerSpan
  simp only
  rw [(span_rec _ _).1,(span_rec _ _).2,span_first,span_last]
  rw [constant_length _ _ _ 2 (fun _ => rfl)]
  simp

/-- Sum of public word lengths of all preceding sites and the preceding boxes at
this site. It counts the global source columns after the two-word cell headers. -/
def Directory.boxOffset (D : Directory S Orig C) (i : Fin D.sites.length)
    (j : Fin (D.boxes D.sites[i.val]).length) :=
  C*2 + ((D.sites.take i.val).map fun s => (boxWords (D.boxes s)).length).sum +
    (boxWords ((D.boxes D.sites[i.val]).take j.val)).length

theorem headers_length (D : Directory S Orig C) : D.headers.length = C*2 := by
  unfold Directory.headers cellRows
  rw [constant_length _ _ _ 2 (fun _ => rfl),List.length_finRange]

theorem counts_length (D : Directory S Orig C) : D.counts.length = C := by
  unfold Directory.counts cellRows
  rw [constant_length _ _ _ 1 (fun _ => rfl),List.length_finRange,Nat.mul_one]

/-- A known box always occupies its static public range regardless of its cell. -/
theorem Directory.box_ordinals (D : Directory S Orig C) (i : Fin D.sites.length)
    (j : Fin (D.boxes D.sites[i.val]).length) (fs : List Factor)
    (known : (D.boxes D.sites[i.val])[j.val] = Sum.inl fs) :
    (D.boxSpan i j fs known).first.ordinal.val = D.boxOffset i j ∧
    (D.boxSpan i j fs known).last.ordinal.val = D.boxOffset i j + ((fieldList factor fs).length-1) := by
  unfold Directory.boxSpan
  simp only [span_first,span_last,List.length_append,siteRows_length,headers_length,tag,List.length_map,
    Directory.boxOffset,true_and]

/-- Index of the record-list count in the global unsorted public word stream. -/
def Directory.countOffset (D : Directory S Orig C) (c : Fin C) :=
  C*2 + (D.sites.map fun s => (boxWords (D.boxes s)).length).sum + c.val

/-- First raw word of the report for the specified cell. -/
def Directory.reportOffset (D : Directory S Orig C) (c : Fin C) :=
  C*2 + (D.sites.map fun s => (boxWords (D.boxes s)).length).sum + C +
    (D.sites.map fun s => ((D.rows s).flatMap record).length).sum +
    (((List.finRange C).take c.val).map fun a => (fieldList vector (D.reports a)).length).sum

/-- The final reference joins raw ordinals in the static count and report sections. -/
theorem Directory.tail_ordinals (D : Directory S Orig C) (c : Fin C) :
    (D.tailSpan c).first.ordinal.val = D.countOffset c ∧
    (D.tailSpan c).last.ordinal.val = D.reportOffset c + ((fieldList vector (D.reports c)).length-1) := by
  unfold Directory.tailSpan
  simp only
  rw [pos_rec,pos_rec,span_first,span_last]
  simp only [List.length_append]
  rw [constant_length id (fun a => [(D.cellRecords a).length]) _ 1 (fun _ => rfl)]
  simp [Directory.countOffset,Directory.reportOffset,headers_length,counts_length,Directory.boxRows,
    Directory.recordRows,siteRows_length]

end CellPacketGeometry.SiteWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryBufferedOutput
section
/-! # Reading the sparse cell buffers out of the joint Boolean geometry output

A larger native emitter may publish the cell-packet output as one of its banks.
The two sorting permutations and every section address then follow directly from
the words actually written by that emitter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.Schema

open PackedHistogram ParseBatchSort Packing.Word VPVNP.VerifierNetwork GeometryFrameEncoding RoutingISA.CellPacket


variable {σ E S Orig : Type} [Fintype σ] [Fintype E] {C p d k w M N : ℕ}

/-- Decode the two sorted banks in RAM solely from the word-by-word output of
the true joint geometry frame. The header and descriptor positions are taken
from their inverse-permutation banks. -/
theorem buffers_of_output (D : SiteWords.Directory S Orig C) (fit : C+D.words.length+C ≤ 2^p)
    (space : C+(coords M).length+C ≤ 2^d) (dest H : ℕ) (refs : Fin M → Reference D.words.length E)
    (own : Fin M → Fin C) (upstream : Frame σ (Pins D.words.length M k w E)) (input : σ → Bool)
    (keysFit : C < 2^k) (sourceFit : dest+2^p < 2^w) (hd : 2^d ≤ 2^w) (header : H<2^w) (one : 1<2^w)
    (pw : ∀ i : Fin D.words.length, value (fun j => upstream.eval input (.inl (i,.inl j))) = D.words[i.val].1.val)
    (words : ∀ i : Fin D.words.length, value (fun j => upstream.eval input (.inl (i,.inr j))) = D.words[i.val].2)
    (pr : ∀ i : Fin M, value (fun j => upstream.eval input (.inr (.inl (i,j)))) = (own i).val)
    (mem : ℕ → ℕ)
    (output : ∀ i : Fin (Total p d), mem (dest+i.val) =
      value (fun j => (joint (source C p d upstream) (expression C d fit dest H refs)).eval input (.inl (i,j)))) :
    ∃ π : Equiv.Perm (Fin (2^p)), Buffers D fit space dest H refs own
      (fun e => value fun j => upstream.eval input (.inr (.inr (.inl (e,j))))) mem π := by
  let sourceFrame := source C p d upstream
  let expr := expression C d fit dest H refs
  let up := sourceFrame.eval input
  let raw := fun i => up (.inl i)
  let owner := fun i : Fin D.words.length => D.words[i.val].1
  let down := fun i : Fin (coords M).length => own ((coords M)[i.val]).1
  let arg := fun e => value fun j => upstream.eval input (.inr (.inr (.inl (e,j))))
  obtain ⟨pk,pv,dk,rest⟩ := source_values (p := p) (d := d) upstream input owner own keysFit pw pr
  have hp : 2^p ≤ 2^w := by omega
  obtain ⟨π,rank,wp,rp,second⟩ := joint_values sourceFrame expr input hp hd
  obtain ⟨τ,order,wd,rt⟩ := second (fun i => expression_fits fit dest H refs up π i sourceFit header one)
  let K := fun i : Fin (2^d) => value fun j => up (.inr (.inl (i,j)))
  have pkey : Stable.key raw = fun i => Markers.key owner (Markers.row C D.words.length i.val) := funext pk
  have pword : Stable.weight raw = fun i => Markers.word (fun j : Fin D.words.length => D.words[j.val].2)
      (Markers.row C D.words.length i.val) := funext fun i => (pv i).trans
        (congrArg (fun g => Markers.word g (Markers.row C D.words.length i.val)) (funext words))
  have dkey : K = fun i => Markers.key down (Markers.row C (coords M).length i.val) := funext dk
  have op : operands up π = Sum.elim arg (fun j => (π.symm j).val) := by
    funext e
    cases e with
    | inl v => exact congrArg value (funext fun j => rest (.inl (v,j)))
    | inr j => rfl
  have pos (i : Fin (2^p)) : mem (dest+(2^p+i.val)) = (π.symm i).val :=
    (output (outputIndex (.inl (.inr i)))).trans (rp i)
  change Monotone (fun i => 2*Stable.key raw (π i)*2^p+(π i).val) at rank
  refine ⟨π,⟨by simpa only [pkey] using rank,pos,?_,?_⟩⟩
  · intro c
    have same : Stable.key raw (Markers.start fit c) = Stable.key raw (Markers.stop fit c) := by rw [pkey]; simp [Markers.key]
    obtain ⟨size,stored⟩ := range_read (Stable.key raw) (Stable.weight raw) mem dest π rank
      (fun i => (output (outputIndex (.inl (.inl i)))).trans (wp i)) pos _ _ same
    rw [pkey,pword,publicArray] at stored
    rw [pkey] at size
    have len := congrArg List.length (publicArray D fit c)
    simp only [List.length_map] at len
    exact ⟨size.trans len,stored⟩
  · intro c
    have vals (i : Fin (2^d)) : mem (descriptorBank dest p+i.val) = (expr (τ i)).eval (operands up π) := by
      simpa only [descriptorBank,Nat.add_assoc,outputIndex,Sum.map_inr,Sum.map_inl,
        finSumFinEquiv_apply_right,finSumFinEquiv_apply_left,Fin.val_natAdd,Fin.val_castAdd] using
        (output (outputIndex (.inr (.inl i)))).trans (wd i)
    have positions (i : Fin (2^d)) : mem (descriptorBank dest p+(2^d+i.val)) = (τ.symm i).val := by
      simpa only [descriptorBank,Nat.add_assoc,outputIndex,Sum.map_inr,finSumFinEquiv_apply_right,Fin.val_natAdd] using
        (output (outputIndex (.inr (.inr i)))).trans (rt i)
    have same : K (Markers.start space c) = K (Markers.stop space c) := by rw [dkey]; simp [Markers.key]
    obtain ⟨size,stored⟩ := range_read K (fun i => (expr i).eval (operands up π)) mem (descriptorBank dest p)
      τ order vals positions _ _ same
    rw [dkey,op] at stored
    have selected := descriptorSection fit space dest H own refs c (Sum.elim arg (fun j => (π.symm j).val))
    rw [selected] at stored
    rw [dkey] at size
    have len := congrArg List.length selected
    simp only [List.length_map,values_length] at len
    exact ⟨by simpa only [List.length_map] using size.trans len,stored⟩

/-- Instantiate a fixed geometry frame on the branch whose source ordinals and
true descriptor operands it represents. The RAM evidence is only the frame's
public output words in their canonical bank order. -/
theorem fixed_buffers_of_output (fit : C+N+C ≤ 2^p) (space : C+(coords M).length+C ≤ 2^d)
    (dest H : ℕ) (refs : Fin M → Reference N E) (up : Frame σ (Pins N M k w E)) (x : σ → Bool)
    (keysFit : C<2^k) (sourceFit : dest+2^p<2^w) (hd : 2^d≤2^w) (header : H<2^w) (one : 1<2^w)
    (D : SiteWords.Directory S Orig C) (pin : Orig → E)
    (nEq : N = D.words.length) (mEq : M = (D.referenceRows pin).length)
    (same : ∀ i, cast (congrArg (fun n => Reference n E) nEq) (refs i) = ((D.referenceRows pin).get (i.cast mEq)).2)
    (words : ∀ i : Fin N, (D.words[i.val]?).map (fun z => (z.1.val,z.2)) =
      some (value (fun j => up.eval x (.inl (i,.inl j))),value (fun j => up.eval x (.inl (i,.inr j)))))
    (owners : ∀ i, value (fun j => up.eval x (.inr (.inl (i,j)))) = ((D.referenceRows pin).get (i.cast mEq)).1.val)
    (mem : ℕ → ℕ) (output : ∀ i : Fin (Total p d), mem (dest+i.val) =
      value (fun j => (joint (source C p d up) (expression C d fit dest H refs)).eval x (.inl (i,j)))) :
    ∃ π : Equiv.Perm (Fin (2^p)), Buffers D (nEq ▸ fit) (mEq ▸ space) dest H (fun i => ((D.referenceRows pin).get i).2)
      (fun i => ((D.referenceRows pin).get i).1) (fun e => value fun j => up.eval x (.inr (.inr (.inl (e,j))))) mem π := by
  subst N
  subst M
  have href : refs = fun i => ((D.referenceRows pin).get i).2 := funext same
  subst refs
  have both i := words i
  simp only [List.getElem?_eq_getElem (Fin.isLt _),Option.map_some,Option.some.injEq,Prod.mk.injEq] at both
  exact buffers_of_output D fit space dest H _ _ up x keysFit sourceFit hd header one
    (fun i => (both i).1.symm) (fun i => (both i).2.symm) owners mem output

end CellPacketGeometry.Schema

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryTotals
section
/-! # Charging disjoint real cell packet sections to their global source arrays -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open CellSparse CellSparse.Packet
variable {C : ℕ} {S Orig : Type} {A : Type*}

/-- Every word of the true geometry source has a unique cell label. -/
theorem select_sum (rows : List (Fin C × ℕ)) : ∑ c : Fin C, (select c rows).length = rows.length := by
  induction rows with
  | nil => simp [select]
  | cons a rows ih =>
    have step (c : Fin C) : (select c (a::rows)).length = (if c=a.1 then 1 else 0) + (select c rows).length := by
      by_cases h : c=a.1 <;> simp [select,h,Eq.comm (a:=a.1),Nat.add_comm]
    simp only [step,Finset.sum_add_distrib,ih,List.length_cons]
    simp [Nat.add_comm]

/-- Sum of the genuine packet public buffers equals the length of the actual
global sparse word array, even when some cells have no owned sites. -/
theorem Directory.public_sum (D : Directory S Orig C) :
    (∑ c : Fin C, ((Source.plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c) (D.reports c)).flatMap
      Source.Part.publicBuffer).length) = D.words.length := by
  simpa only [← D.select_words] using select_sum D.words

/-- Each owned site table contributes its real entries once across all cells.
One may filter for private entries before taking this sum. -/
theorem owned_sum (sites : List S) (owner : S → Fin C) (values : S → List A) :
    (∑ c : Fin C, ((owned c owner sites).flatMap values).length) = (sites.flatMap values).length := by
  induction sites with
  | nil => simp [owned]
  | cons a sites ih =>
    have step (c : Fin C) : ((owned c owner (a::sites)).flatMap values).length =
        (if c=owner a then (values a).length else 0) + ((owned c owner sites).flatMap values).length := by
      by_cases h : c=owner a <;> simp [owned,h,Eq.comm (a:=owner a)]
    simp only [step,Finset.sum_add_distrib,ih,List.flatMap_cons,List.length_append]
    simp

/-- All merged one-copy box counts sum to the number of actual static boxes. -/
theorem Directory.box_sum (D : Directory S Orig C) :
    (∑ c : Fin C, (D.cellBoxes c).length) = (D.sites.flatMap D.boxes).length :=
  owned_sum ..

/-- Sum of just the opaque source boxes, for the one-copy original transmission charge. -/
theorem Directory.private_sum (D : Directory S Orig C) :
    (∑ c : Fin C, ((D.cellBoxes c).filterMap Sum.getRight?).length) =
      (D.sites.flatMap fun s => (D.boxes s).filterMap Sum.getRight?).length := by
  simpa only [Directory.cellBoxes,List.filterMap_flatMap] using
    owned_sum D.sites D.owner (fun s => (D.boxes s).filterMap Sum.getRight?)

end CellPacketGeometry.SiteWords

namespace CellPacketGeometry.LiveWords

open CellSparse CellSparse.Packet
variable {s C p d : ℕ} {E I Orig : Type}

/-- The sum of the true per-cell public word counts is bounded by the actual first
sort capacity; restricting to any one team's cells only reduces the sum. -/
theorem Template.public_sum_le (T : Template E I Orig s C) (owner : Fin s → Fin C) (args : E → ℕ)
    (fields : Fin s → I → ℕ) (fit : C+T.atoms.length+C ≤ 2^p) (cells : Finset (Fin C)) :
    let D := T.directory owner args fields
    (∑ c ∈ cells, ((Source.plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c) (D.reports c)).flatMap
      Source.Part.publicBuffer).length) ≤ 2^p := by
  intro D
  have all := D.public_sum
  have shape : D.words.length = T.atoms.length := by
    simpa only [List.length_map] using (congrArg List.length (T.atoms_eval owner args fields)).symm
  exact (Finset.sum_le_sum_of_subset (Finset.subset_univ cells)).trans (all.le.trans (shape.le.trans (by omega)))

/-- The number of emitted header, box, and reserved tail descriptors, before grouping. -/
theorem Template.chunkLabels_length (T : Template E I Orig s C) :
    T.chunkLabels.length = 5*C+((List.finRange s).flatMap T.boxes).length := by
  simp [Template.chunkLabels,List.length_flatMap,Nat.mul_comm]
  omega

/-- The subset of cells owned by one team pays at most the true global directory
size, including the three spare triples for its supplemental record prepass. -/
theorem Template.descriptors_sum_le (T : Template E I Orig s C) (owner : Fin s → Fin C) (args : E → ℕ)
    (fields : Fin s → I → ℕ) (fit : C+(Schema.coords T.chunkLabels.length).length+C ≤ 2^d)
    (cells : Finset (Fin C)) :
    let D := T.directory owner args fields
    (∑ c ∈ cells, 3*((Source.plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c) (D.reports c)).length+3)) ≤ 2^d := by
  intro D
  have n (c : Fin C) : (Source.plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c) (D.reports c)).length+3 =
      5+(D.cellBoxes c).length := by simp [Source.plan]; omega
  have sum : (∑ c : Fin C, 3*(5+(D.cellBoxes c).length)) = 3*T.chunkLabels.length := by
    rw [← Finset.mul_sum,Finset.sum_add_distrib,D.box_sum,T.chunkLabels_length]
    simp [D,Template.directory,Nat.mul_comm]
  simp only [n]
  apply (Finset.sum_le_sum_of_subset (Finset.subset_univ cells)).trans
  rw [sum]
  have len : (Schema.coords T.chunkLabels.length).length = 3*T.chunkLabels.length := by
    simp [Schema.coords,List.length_flatMap,Nat.mul_comm]
  omega

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0369x0
section


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryFixedReferences
section
/-! # Branch-independent descriptor operands of the live geometry frame

The row labels depend on the current site placement. The first/last word indices,
private operand pins, and blank reservations are the same for every placement and
every scalar input to a fixed record-code template.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

variable {N M : ℕ} {Q : Type}

/-- Transport the fixed public ordinals of a reference across an equality of
word-bank capacities; the private slot operands are retained verbatim. -/
def Reference.reindex (h : N=M) : Reference N Q → Reference M Q
  | .words a b => .words (a.cast h) (b.cast h)
  | .site q => .site q
  | .blank => .blank

/-- The public-index transport is the ordinary type cast along the size equality. -/
theorem Reference.reindex_eq_cast (h : N=M) (r : Reference N Q) :
    r.reindex h = cast (congrArg (fun n => Reference n Q) h) r := by
  subst M
  cases r <;> rfl

namespace LiveWords

open CellSparse CellSparse.Packet Packing.BankPacket SiteWords

variable {E I Orig : Type} {s C : ℕ}

/-- The public bank capacity equals the same number of source pins on every branch. -/
theorem Template.wordCapacity (T : Template E I Orig s C) (owner : Fin s → Fin C) (args : E → ℕ)
    (fields : Fin s → I → ℕ) : (T.directory owner args fields).words.length = T.atoms.length := by
  simpa only [List.length_map] using (congrArg List.length (T.atoms_eval owner args fields)).symm

theorem reindex_span {raw raw' : List (Fin C × ℕ)} {pos pos' n n' K : ℕ} {a b : Fin C}
    (sp : Span raw a pos n) (sp' : Span raw' b pos' n')
    (h : raw.length=K) (h' : raw'.length=K) (first : sp.first.ordinal.val=sp'.first.ordinal.val)
    (last : sp.last.ordinal.val=sp'.last.ordinal.val) :
    (sp.reference (E := Q)).reindex h = sp'.reference.reindex h' :=
  congrArg₂ Reference.words (Fin.ext first) (Fin.ext last)

theorem original_ref (D : Directory (Fin s) Orig C) (pin : Orig → Q)
    (i : Fin D.sites.length) (j : Fin (D.boxes D.sites[i.val]).length) (q : Orig)
    (eqn : (D.boxes D.sites[i.val])[j.val] = Sum.inr q) : D.boxReference pin i j = .site (pin q) := by
  unfold Directory.boxReference
  split <;> rename_i e <;> rw [eqn] at e <;> cases e
  rfl

theorem known_ref (D : Directory (Fin s) Orig C) (pin : Orig → Q)
    (i : Fin D.sites.length) (j : Fin (D.boxes D.sites[i.val]).length) (fs : List Factor)
    (eqn : (D.boxes D.sites[i.val])[j.val] = Sum.inl fs) :
    D.boxReference pin i j = (D.boxSpan i j fs eqn).reference := by
  unfold Directory.boxReference
  split <;> rename_i e <;> rw [eqn] at e <;> cases e
  rfl

private theorem report_length (T : Template E I Orig s C) (args : E → ℕ) (c : Fin C) :
    (fieldList vector ((T.reports c).map (List.map args))).length =
      1+((T.reports c).map (fun v => v.length+1)).sum := by
  simp [fieldList,vector,List.length_flatMap,List.map_map,Function.comp_def,Nat.add_comm]

theorem row_length (T : Template E I Orig s C) (fields : Fin s → I → ℕ) (i : Fin s) :
    (((T.format i).map (RecordCode.read (fields i))).flatMap record).length = (tape (T.format i)).length-1 := by
  have h := congrArg List.length (tape_eval (fields i) (T.format i))
  simp only [fieldList,List.length_map,List.length_cons] at h
  omega

theorem reference_payloads (D : Directory (Fin s) Orig C) (pin : Orig → Q)
    {K : ℕ} (h : D.words.length=K) :
    (D.referenceRows pin).map (fun x => x.2.reindex h) =
      List.ofFn (fun c => (D.headerSpan c).reference.reindex h) ++
      (List.ofFn (fun i : Fin D.sites.length => List.ofFn (fun j =>
        (D.boxReference pin i j).reindex h))).flatten ++
      (List.ofFn fun c => [(D.tailSpan c).reference.reindex h,.blank,.blank,.blank]).flatten := by
  simp only [Directory.referenceRows,List.map_append,List.map_flatten,List.map_ofFn,Function.comp_def,
    Directory.siteReferences,List.map_cons,List.map_nil,Reference.reindex,Span.reference]

/-- All public chunk intervals and private operand pins agree across every two
evaluations of the same template. The proof computes their raw source offsets. -/
theorem Template.reference_payloads_eq (T : Template E I Orig s C) (pin : Orig → Q)
    (o o' : Fin s → Fin C) (a a' : E → ℕ) (f f' : Fin s → I → ℕ) :
    ((T.directory o a f).referenceRows pin).map
      (fun x => x.2.reindex (T.wordCapacity o a f)) =
    ((T.directory o' a' f').referenceRows pin).map
      (fun x => x.2.reindex (T.wordCapacity o' a' f')) := by
  let D := T.directory o a f
  let G := T.directory o' a' f'
  let h := T.wordCapacity o a f
  let h' := T.wordCapacity o' a' f'
  have heads (c : Fin C) : (D.headerSpan c).reference.reindex h =
      ((G.headerSpan c).reference (E := Q)).reindex h' :=
    reindex_span _ _ _ _ ((D.header_ordinals c).1.trans (G.header_ordinals c).1.symm)
      ((D.header_ordinals c).2.trans (G.header_ordinals c).2.symm)
  have boxes (i : Fin D.sites.length) (j : Fin (D.boxes D.sites[i.val]).length) :
      (D.boxReference pin i j).reindex h = (G.boxReference pin i j).reindex h' := by
    cases eqn : (D.boxes D.sites[i.val])[j.val] with
    | inr q => rw [original_ref D pin i j q eqn,original_ref G pin i j q eqn]; rfl
    | inl fs =>
      rw [known_ref D pin i j fs eqn,known_ref G pin i j fs eqn]
      apply reindex_span
      · exact (D.box_ordinals i j fs eqn).1.trans (G.box_ordinals i j fs eqn).1.symm
      · exact (D.box_ordinals i j fs eqn).2.trans (G.box_ordinals i j fs eqn).2.symm
  have tails (c : Fin C) : (D.tailSpan c).reference.reindex h =
      ((G.tailSpan c).reference (E := Q)).reindex h' := by
    apply reindex_span
    · exact (D.tail_ordinals c).1.trans (G.tail_ordinals c).1.symm
    · rw [(D.tail_ordinals c).2,(G.tail_ordinals c).2]
      simp only [D,G,Directory.reportOffset,Template.directory,row_length,report_length]
  rw [reference_payloads,reference_payloads]
  change (List.ofFn (fun c => (D.headerSpan c).reference.reindex h) ++
    (List.ofFn (fun i => List.ofFn (fun j => (D.boxReference pin i j).reindex h))).flatten ++
    (List.ofFn (fun c => [(D.tailSpan c).reference.reindex h,.blank,.blank,.blank])).flatten) = _
  simp only [heads,boxes,tails]
  rfl

/-- Descriptor operand table chosen once, before site labels or word values are
known. Any fixed initial placement gives the same list. -/
def Template.fixedReferences (T : Template E I Orig s C) (baseOwner : Fin s → Fin C) (pin : Orig → Q) :
    List (Reference T.atoms.length Q) :=
  ((T.directory baseOwner (fun _ => 0) (fun _ _ => 0)).referenceRows pin).map fun x =>
    x.2.reindex (T.wordCapacity baseOwner (fun _ => 0) (fun _ _ => 0))

/-- The fixed operands denote the true linked public intervals of every input. -/
theorem Template.fixedReferences_eq (T : Template E I Orig s C) (baseOwner owner : Fin s → Fin C)
    (pin : Orig → Q) (args : E → ℕ) (fields : Fin s → I → ℕ) :
    T.fixedReferences baseOwner pin = ((T.directory owner args fields).referenceRows pin).map fun x =>
      x.2.reindex (T.wordCapacity owner args fields) :=
  T.reference_payloads_eq pin baseOwner owner _ _ _ _

/-- The two static descriptor columns have the same length. -/
theorem Template.fixedReferences_length (T : Template E I Orig s C) (baseOwner : Fin s → Fin C)
    (pin : Orig → Q) : (T.fixedReferences baseOwner pin).length = T.chunkLabels.length := by
  have eqn := congrArg List.length (T.chunkLabels_eval baseOwner (fun _ => 0) (fun _ _ => 0) pin)
  simpa only [Template.fixedReferences,List.length_map] using eqn.symm

/-- Raw row count on any branch equals the static descriptor-label count. -/
theorem Template.referenceCapacity (T : Template E I Orig s C) (owner : Fin s → Fin C)
    (pin : Orig → Q) (args : E → ℕ) (fields : Fin s → I → ℕ) :
    T.chunkLabels.length = ((T.directory owner args fields).referenceRows pin).length := by
  simpa only [List.length_map] using congrArg List.length (T.chunkLabels_eval owner args fields pin)

/-- Pointwise identification of the hardwired descriptor operand used in the physical
gate table with the reference proved linked on the actual runtime branch. -/
theorem Template.fixedReference_get (T : Template E I Orig s C) (baseOwner owner : Fin s → Fin C)
    (pin : Orig → Q) (args : E → ℕ) (fields : Fin s → I → ℕ) (i : Fin T.chunkLabels.length) :
    let D := T.directory owner args fields
    let nEq := (T.wordCapacity owner args fields).symm
    let mEq := T.referenceCapacity owner pin args fields
    cast (congrArg (fun n => Reference n Q) nEq)
      ((T.fixedReferences baseOwner pin).get (i.cast (T.fixedReferences_length baseOwner pin).symm)) =
      ((D.referenceRows pin).get (i.cast mEq)).2 := by
  intro D nEq mEq
  have e := List.getElem_of_eq (T.fixedReferences_eq baseOwner owner pin args fields)
    (i.cast (T.fixedReferences_length baseOwner pin).symm).isLt
  simp only [List.getElem_map,Reference.reindex_eq_cast,Fin.val_cast] at e
  simp only [List.get_eq_getElem,Fin.val_cast,e,cast_cast]
  rfl

end LiveWords
end CellPacketGeometry

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryLiveRun
section
/-! # One fixed native geometry table for all branches of the sparse initializer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open PackedHistogram ParseBatchSort Packing.Word Packing.BankPacket VPVNP.VerifierNetwork GeometryFrameEncoding
open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open GeometryAdvice RoutingISA.CellPacket

variable {σ E I Orig : Type} [Fintype σ] [Fintype E] [Fintype I] {s C p d k w u : ℕ}

/-- The source stage consists of the single site-word arithmetic frame and the
two histogram frames. Its output labeling depends only on the template. -/
noncomputable def Template.sourcePins (T : Template E I Orig s C) (up : Frame σ (Base s k w E I)) :
    Frame σ (Schema.Pins T.atoms.length T.chunkLabels.length k w T.Fields) :=
  (T.exists_liveFrame up T.chunkLabels.get).choose

/-- Hardwired reference selected by the static global chunk ordinal. -/
def Template.reference (T : Template E I Orig s C) (baseOwner : Fin s → Fin C)
    (pin : Orig → T.Fields) (i : Fin T.chunkLabels.length) : Reference T.atoms.length T.Fields :=
  (T.fixedReferences baseOwner pin).get (i.cast (T.fixedReferences_length baseOwner pin).symm)

/-- One table for all choices of input, owner cells, and private one-copy bodies. -/
noncomputable def Template.geometry (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields) (d : ℕ) (fit : C+T.atoms.length+C ≤ 2^p)
    (dest H : ℕ) (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) :=
  compile (joint (Schema.source C p d (T.sourcePins up))
    (Schema.expression C d fit dest H (T.reference baseOwner pin))) pins

/-- A bound on the compiled literal gate table. The two sort budgets are shared
across all sections; each fixed record operand contributes its own expression size. -/
theorem Template.geometry_size (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields) (d : ℕ) (fit : C+T.atoms.length+C ≤ 2^p)
    (dest H : ℕ) (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) :
    (T.geometry up baseOwner pin d fit dest H pins).size ≤
      4*(up.size + 1 + (∑ z : T.RowPin, (tape (T.format z.1))[z.2].nodes)*(100*(w+1)^2) +
      2*histogramBudget s C k w + T.atoms.length*(k+w) + T.chunkLabels.length*k + Fintype.card T.Fields*w + 1 +
      2^p*(k+w) + 2^d*k + Fintype.card T.Fields*w + 1 +
      (sortedFrame p k w).size + (sortedFrame d k w).size + 1 + 5*2^d*(100*(w+1)^2)) := by
  have a := (T.exists_liveFrame up T.chunkLabels.get).choose_spec.1
  change (T.sourcePins up).size ≤ _ at a
  have b := Schema.joint_budget (d := d) (T.sourcePins up) fit dest H (T.reference baseOwner pin)
  exact (GeometryFrameEncoding.size_le _ pins).trans (Nat.mul_le_mul_left 4 (b.trans (by omega)))

/-- Running the literal fixed table on an accepted input constructs the actual
compact public source buffer and native chunk directory in RAM for every cell.
The table's source is individual site labels and fixed record operands. Both
the private factors and their repetition counts remain outside the public table. -/
theorem Template.execute_geometry (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields) (fit : C+T.atoms.length+C ≤ 2^p)
    (space : C+(Schema.coords T.chunkLabels.length).length+C ≤ 2^d) (H : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : RoutingISA.Bank w) (mem : Memory w)
    (f : BroadcastFrame) (a : Stripe) (L : RoutingISA.Pins.Layout) (P : RoutingISA.Pins.ProcessorFields L)
    (l : GeometryOutput.Layout) (base start : ℕ) (src : Fin u → ℕ)
    (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) (x : Fin u → Bool)
    (frameFits : f.Fits w (pub 0).val) (stripeFits : a.Fits f w (pub 0).val)
    (keysFit : C < 2^k) (sourceFit : l.dest+2^p < 2^w) (hd : 2^d ≤ 2^w)
    (header : H < 2^w) (one : 1 < 2^w) (owner : Fin s → Fin C) :
    let t := T.geometry up baseOwner pin d fit l.dest H pins
    let input := fun i => (pins i).elim (Sum.elim x Fin.elim0) id
    let g := up.eval input
    let args := fun e => value fun j => g (.inl (.inr (.inl (e,j))))
    let fields := fun i e => value fun j => g (.inr (i,e,j))
    let D := T.directory owner args fields
    let nEq := (T.wordCapacity owner args fields).symm
    let mEq := T.referenceCapacity owner pin args fields
    GeometryOutput.Placement pub l base start a.dense src t →
    PhysicalInput pub mem f a L P l base start src t x → g (.inl (.inr (.inr ()))) = true →
    (∀ i, value (fun j => g (.inl (.inl (i,j)))) = (owner i).val) →
    (∀ c, (D.cellBoxes c).length < 2^w) → (∀ c, (D.cellRecords c).length < 2^w) →
    (∀ z : T.RowPin, ((tape (T.format z.1))[z.2.val]).Fits w (fields z.1)) →
    (∀ i : Fin T.atoms.length, ∀ n, T.atoms[i.val].2 = .literal n → n < 2^w) →
    ∃ es z mz, ∃ π : Equiv.Perm (Fin (2^p)), Runs pub mac reconstruct bank mem es z mz ∧
      traceCost es ≤ GeometryAdviceRate.ticks t.size u (Total p d) w w ∧
      Schema.Buffers D (nEq ▸ fit) (mEq ▸ space) l.dest H (fun i => ((D.referenceRows pin).get i).2)
        (fun i => ((D.referenceRows pin).get i).1) (T.arguments args fields) (readings mz) π ∧
      ∀ bits fs, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,bank⟩ mem bits = some fs ↔
        fs = es ∧ bits = es.map TeamRAM.Event.choices := by
  intro t input g args fields D nEq mEq layout physical valid keys boxFit rowFit fits literals
  obtain ⟨words,owners,arg,accept⟩ := (T.exists_liveFrame up T.chunkLabels.get).choose_spec.2
    input owner keys keysFit boxFit rowFit fits literals
  have own (i : Fin T.chunkLabels.length) : value (fun j => (T.sourcePins up).eval input (.inr (.inl (i,j)))) =
      ((D.referenceRows pin).get (i.cast mEq)).1.val := by
    have eqn := congrArg (fun a : List (Fin C) => a[i.val]?) (T.chunkLabels_eval owner args fields pin)
    have hi : i.val < (D.referenceRows pin).length := (i.cast mEq).isLt
    simp only [List.getElem?_map,List.getElem?_eq_getElem i.isLt,Option.map_some] at eqn
    change some _ = Option.map Prod.fst (D.referenceRows pin)[i.val]? at eqn
    rw [List.getElem?_eq_getElem hi,Option.map_some,Option.some.injEq] at eqn
    exact (owners i).trans (congrArg Fin.val eqn)
  obtain ⟨es,z,mz,π,run,time,buf,unique⟩ := Schema.execute_fixed fit space H (T.reference baseOwner pin)
    (T.sourcePins up) pub mac bank mem f a L P l base start src pins x frameFits stripeFits keysFit sourceFit hd
    header one D pin nEq mEq (T.fixedReference_get baseOwner owner pin args fields) layout physical
    (accept.trans valid) words own
  have he : (fun e => value fun j => (T.sourcePins up).eval input (.inr (.inr (.inl (e,j))))) =
      T.arguments args fields := funext arg
  exact ⟨es,z,mz,π,run,time,he ▸ buf,unique⟩

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryRegroup
section
/-! # The true site-major directory after stable sorting the record section -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open CellSparse CellSparse.Packet
variable {s C : ℕ} {Orig : Type} {A : Type*}

/-- Gather each chronological row piece at its real final site. Anchors occur
in increasing final site order and all other public sections retain their slots. -/
def Directory.regroup (D : Directory (Fin s) Orig C) (anchor : Fin s → Fin s) : Directory (Fin s) Orig C :=
  {D with rows := fun a => (owned a anchor D.sites).flatMap D.rows}

private theorem cell_group_counts (owner : Fin s → Fin C) (atSite : Fin s → Fin s)
    (vals : Fin s → List A) (xs : List (Fin s)) (c : Fin C) :
    (∑ a : Fin s, if owner a=c then ((owned a atSite xs).flatMap vals).length else 0) =
      ((owned c (owner ∘ atSite) xs).flatMap vals).length := by
  induction xs with
  | nil => simp [owned]
  | cons z xs ih =>
    have eqn (a : Fin s) : (if owner a=c then ((owned a atSite (z::xs)).flatMap vals).length else 0) =
        (if a=atSite z then (if owner (atSite z)=c then (vals z).length else 0) else 0) +
        (if owner a=c then ((owned a atSite xs).flatMap vals).length else 0) := by
      by_cases same : a=atSite z
      · subst a; by_cases h : owner (atSite z)=c <;> simp [owned,h]
      · simp [owned,same,Ne.symm same]
    simp only [eqn,Finset.sum_add_distrib,ih]
    by_cases h : owner (atSite z)=c <;> simp [owned,h]

/-- The regrouped directory has exactly the actual original merged number of rows
per cell. The key lookup binds each piece to the cell of its true site anchor. -/
theorem Directory.regroup_counts (D : Directory (Fin s) Orig C) (anchor : Fin s → Fin s)
    (sites : D.sites = List.finRange s) (owner : ∀ i, D.owner (anchor i) = D.owner i) (c : Fin C) :
    ((D.regroup anchor).cellRecords c).length = (D.cellRecords c).length := by
  have ow : D.owner ∘ anchor = D.owner := funext owner
  change ((owned c D.owner D.sites).flatMap (fun a => (owned a anchor D.sites).flatMap D.rows)).length = _
  rw [sites,← LiveWords.merged_length]
  unfold LiveWords.total
  rw [cell_group_counts,ow,←sites]
  rfl

/-- The source suffix and all box/header/count sections are literally preserved. -/
theorem Directory.regroup_sections (D : Directory (Fin s) Orig C) (anchor : Fin s → Fin s)
    (sites : D.sites = List.finRange s) (owner : ∀ i, D.owner (anchor i) = D.owner i) :
    (D.regroup anchor).headers = D.headers ∧ (D.regroup anchor).boxRows = D.boxRows ∧
      (D.regroup anchor).counts = D.counts ∧ (D.regroup anchor).reportRows = D.reportRows := by
  refine ⟨rfl,rfl,?_,rfl⟩
  simp only [Directory.counts,D.regroup_counts anchor sites owner]

/-- Record fields of each individual source piece in source order, labeled
with the final site that owns it and its actual final cell. -/
def Directory.recordPieces (D : Directory (Fin s) Orig C) (anchor : Fin s → Fin s) :
    List (Fin s × (Fin C × ℕ)) :=
  D.sites.flatMap fun i => (tag (D.owner i) ((D.rows i).flatMap record)).map (Prod.mk (anchor i))

/-- Erasing the site key gives exactly the original chronological word stream. -/
theorem Directory.recordPieces_words (D : Directory (Fin s) Orig C) (anchor : Fin s → Fin s) :
    (D.recordPieces anchor).map Prod.snd = D.recordRows := by
  simp [Directory.recordPieces,Directory.recordRows,siteRows,List.map_flatMap,List.map_map,Function.comp_def]

private theorem select_piece (D : Directory (Fin s) Orig C) (anchor : Fin s → Fin s) (a : Fin s)
    (owner : ∀ i, D.owner (anchor i)=D.owner i) :
    ((D.recordPieces anchor).filterMap fun z => if z.1=a then some z.2 else none) =
      tag (D.owner a) (((D.regroup anchor).rows a).flatMap record) := by
  unfold Directory.recordPieces Directory.regroup
  generalize D.sites = xs
  induction xs with
  | nil => simp [owned,tag]
  | cons i xs ih =>
    by_cases h : anchor i=a
    · have ow : D.owner i = D.owner a := (owner i).symm.trans (congrArg D.owner h)
      simp [List.filterMap_map,Function.comp_def,h,owned,tag,ow,List.flatMap_append]
      simpa [tag,owned,Function.comp_def] using ih
    · simp [List.filterMap_map,h,owned,ih]

/-- The exact site-major target of the Batcher pass, with chronological scalar
order within every site and its actual merged cell key. -/
theorem Directory.recordPieces_sorted (D : Directory (Fin s) Orig C) (anchor : Fin s → Fin s)
    (sites : D.sites = List.finRange s) (owner : ∀ i, D.owner (anchor i)=D.owner i) :
    (List.finRange s).flatMap (fun a => (D.recordPieces anchor).filterMap fun z => if z.1=a then some z.2 else none) =
      (D.regroup anchor).recordRows := by
  simp only [select_piece D anchor _ owner,Directory.recordRows,siteRows]
  change _ = D.sites.flatMap _
  rw [sites]
  rfl

/-- Both streams have the same number of scalar row words. -/
theorem Directory.regroup_record_length (D : Directory (Fin s) Orig C) (anchor : Fin s → Fin s)
    (sites : D.sites = List.finRange s) : (D.regroup anchor).recordRows.length = D.recordRows.length := by
  let vals := fun i => (D.rows i).flatMap record
  have groups := owned_sum D.sites anchor vals
  have all : ((List.finRange s).flatMap (fun a => (owned a anchor D.sites).flatMap vals)).length =
      ∑ a : Fin s, ((owned a anchor D.sites).flatMap vals).length := by
    simp [List.length_flatMap,List.sum_ofFn,←List.ofFn_eq_map]
  simp only [Directory.recordRows,siteRows_length,Directory.regroup,List.flatMap_assoc]
  change (D.sites.map (fun a => ((owned a anchor D.sites).flatMap vals).length)).sum = _
  rw [show (D.sites.map (fun a => ((owned a anchor D.sites).flatMap vals).length)).sum =
      ((List.finRange s).flatMap fun a => (owned a anchor D.sites).flatMap vals).length by simp only [List.length_flatMap]; rw [sites]]
  rw [all,groups,List.length_flatMap]

end CellPacketGeometry.SiteWords

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0369x1
section


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryRegroupRefs
section
/-! # Invariance of public descriptor references under stable site-major grouping -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open CellSparse CellSparse.Packet LiveWords



variable {s C : ℕ} {Orig E : Type}
variable (D : Directory (Fin s) Orig C) (anchor : Fin s → Fin s)
variable (allSites : D.sites = List.finRange s) (owns : ∀ i, D.owner (anchor i)=D.owner i)

include allSites owns in
/-- Sorting only the record block preserves the actual source capacity. -/
theorem Directory.regroup_wordCapacity : (D.regroup anchor).words.length = D.words.length := by
  obtain ⟨h,b,c,r⟩ := D.regroup_sections anchor allSites owns
  simp only [Directory.words,List.length_append,h,b,c,r,D.regroup_record_length anchor allSites]

/-- Every native descriptor belongs to the same real cell after the record sort,
including opaque private boxes and the three supplemental reservations. -/
theorem Directory.regroup_owners (pin : Orig → E) :
    ((D.regroup anchor).referenceRows pin).map Prod.fst = (D.referenceRows pin).map Prod.fst := by
  rw [referenceOwners,referenceOwners]
  rfl

include allSites in
/-- Stable reordering preserves every hardwired reference ordinal, the private
slot operand, the owner labels, and the numerical descriptor array capacity. -/
theorem Directory.regroup_refPayloads (pin : Orig → E) {K : ℕ} (h : D.words.length=K)
    (g : (D.regroup anchor).words.length=K) :
    (D.referenceRows pin).map (fun a => a.2.reindex h) =
      ((D.regroup anchor).referenceRows pin).map (fun a => a.2.reindex g) := by
  let G := D.regroup anchor
  have heads (c : Fin C) : (D.headerSpan c).reference.reindex h = ((G.headerSpan c).reference (E := E)).reindex g :=
    reindex_span _ _ _ _ ((D.header_ordinals c).1.trans (G.header_ordinals c).1.symm)
      ((D.header_ordinals c).2.trans (G.header_ordinals c).2.symm)
  have boxes (i : Fin D.sites.length) (j : Fin (D.boxes D.sites[i.val]).length) :
      (D.boxReference pin i j).reindex h = (G.boxReference pin i j).reindex g := by
    cases eqn : (D.boxes D.sites[i.val])[j.val] with
    | inr a =>
      rw [original_ref D pin i j a eqn,original_ref G pin i j a eqn]
      rfl
    | inl fs =>
      rw [known_ref D pin i j fs eqn,known_ref G pin i j fs eqn]
      exact reindex_span _ _ _ _ ((D.box_ordinals i j fs eqn).1.trans (G.box_ordinals i j fs eqn).1.symm)
        ((D.box_ordinals i j fs eqn).2.trans (G.box_ordinals i j fs eqn).2.symm)
  have lengths : (G.sites.map (fun i => ((G.rows i).flatMap record).length)).sum =
      (D.sites.map (fun i => ((D.rows i).flatMap record).length)).sum := by
    simpa only [Directory.recordRows,siteRows_length] using D.regroup_record_length anchor allSites
  have tails (c : Fin C) : (D.tailSpan c).reference.reindex h = ((G.tailSpan c).reference (E := E)).reindex g := by
    apply reindex_span
    · exact (D.tail_ordinals c).1.trans (G.tail_ordinals c).1.symm
    · rw [(D.tail_ordinals c).2,(G.tail_ordinals c).2]
      simp only [Directory.reportOffset,lengths]
      rfl
  rw [reference_payloads,reference_payloads]
  change (List.ofFn (fun c => (D.headerSpan c).reference.reindex h) ++
    (List.ofFn (fun i => List.ofFn (fun j => (D.boxReference pin i j).reindex h))).flatten ++
    (List.ofFn (fun c => [(D.tailSpan c).reference.reindex h,.blank,.blank,.blank])).flatten) = _
  simp only [heads,boxes,tails]
  rfl

end CellPacketGeometry.SiteWords

namespace CellPacketGeometry.LiveWords

open SiteWords
variable {s C : ℕ} {E I Orig Q : Type}

/-- The physical descriptor and private-slot gate table from the original fixed
template therefore also agrees exactly with the final site-major physical directory. -/
theorem Template.fixedReference_regroup (T : Template E I Orig s C) (baseOwner owner : Fin s → Fin C)
    (pin : Orig → Q) (args : E → ℕ) (fields : Fin s → I → ℕ) (anchor : Fin s → Fin s)
    (cell : ∀ i, owner (anchor i) = owner i) (i : Fin T.chunkLabels.length) :
    let D := T.directory owner args fields
    let G := D.regroup anchor
    let nEq := ((D.regroup_wordCapacity anchor rfl cell).trans (T.wordCapacity owner args fields)).symm
    let mEq : T.chunkLabels.length = (G.referenceRows pin).length := by
      simpa only [List.length_map] using congrArg List.length
        ((T.chunkLabels_eval owner args fields pin).trans (D.regroup_owners anchor pin).symm)
    cast (congrArg (fun n => Reference n Q) nEq)
      ((T.fixedReferences baseOwner pin).get (i.cast (T.fixedReferences_length baseOwner pin).symm)) =
        ((G.referenceRows pin).get (i.cast mEq)).2 := by
  intro D G nEq mEq
  have eqn := (T.fixedReferences_eq baseOwner owner pin args fields).trans
    (D.regroup_refPayloads anchor rfl pin (T.wordCapacity owner args fields) nEq.symm)
  have word := List.getElem_of_eq eqn (i.cast (T.fixedReferences_length baseOwner pin).symm).isLt
  simp only [List.getElem_map,Reference.reindex_eq_cast,Fin.val_cast] at word
  simp only [List.get_eq_getElem,Fin.val_cast,word,cast_cast]
  rfl

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometrySiteSort
section
/-! # One additional stable sort of public record fields by final owning site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteSort

open PackedHistogram ParseBatchLookup ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {N M R p q k w start : ℕ} {E : Type*} [Fintype E]

/-- Actual public pins and the final site ID of each original scalar in the
record-word block. The two cell-header and factor sections do not use these IDs. -/
abbrev Input (N M R q k w : ℕ) (E : Type*) := Schema.Pins N M k w E ⊕ (Fin R × Fin q)

/-- Word column of the unsorted public record section. -/
def pos (room : start+R ≤ N) (i : Fin R) : Fin N := ⟨start+i.val,by omega⟩

def combined (room : start+R ≤ N) (i : Fin R) : Fin (w+k) → Input N M R q k w E :=
  prepend (fun j => .inl (.inl (pos room i,.inl j))) (fun j => .inl (.inl (pos room i,.inr j)))

noncomputable def load (room : start+R ≤ N) (pad : Fin (2^q)) :
    Stable.Input p q (w+k) → Expr (Input N M R q k w E)
  | (i,j) => if h : i.val < R then
      .input (j.elim (fun a => .inr (⟨i.val,h⟩,a)) (combined room ⟨i.val,h⟩))
    else j.elim (fun a => .const ((numberWords q).symm pad a)) (fun _ => .const false)

noncomputable def packed (room : start+R ≤ N) (pad : Fin (2^q)) :
    Frame (Input N M R q k w E) (Stable.Input p q (w+k)) :=
  (Frame.initial id).step (load room pad)

def output (fit : R ≤ 2^p) :
    Schema.Pins N M k w E → (Input N M R q k w E) ⊕ (Bank p × Fin (w+k))
  | .inl (i,j) => if h : start ≤ i.val ∧ i.val-start < R then
      .inr (.inl ⟨i.val-start,by omega⟩,j.elim (highPin w) (lowPin k))
    else .inl (.inl (.inl (i,j)))
  | .inr z => .inl (.inl (.inr z))

/-- The extra Batcher pass operates only on actual scalar row fields. It
retains all other pins by wires, including the private pointers and report bank. -/
noncomputable def frame (room : start+R ≤ N) (fit : R ≤ 2^p) (pad : Fin (2^q)) :
    Frame (Input N M R q k w E) (Schema.Pins N M k w E) :=
  let sort := (sortedFrame p q (w+k)).subst (packed room pad)
  sort.withInput.select (output (start := start) fit)

/-- Exact finite gate cost of the extra sort up to the packed scalar input pins. -/
theorem frame_size (room : start+R ≤ N) (fit : R ≤ 2^p) (pad : Fin (2^q)) :
    (frame (M := M) (k := k) (w := w) (E := E) room fit pad).size ≤
      2^p*(q+(w+k))+(sortedFrame p q (w+k)).size := by
  have each (v : Stable.Input p q (w+k)) : (load (M := M) (E := E) room pad v).size ≤ 1 := by
    rcases v with ⟨i,j⟩
    by_cases h : i.val<R
    · simp [load,h,StatementCircuit.Expr.size]
    · cases j <;> simp [load,h,StatementCircuit.Expr.size]
  have h := Frame.step_size_le (Frame.initial (id : Input N M R q k w E → _)) (load room pad) 1 each
  simpa only [frame,Frame.select_size,Frame.withInput_size,Frame.subst_size,packed,Frame.initial_size,
    Stable.Input,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,mul_one,zero_add] using
    Nat.add_le_add_right h (sortedFrame p q (w+k)).size

/-- Unsorted key of a true field or of padding after all real site ordinals. -/
def key (sites : ℕ) (atSite : Fin R → ℕ) (i : Fin (2^p)) :=
  if h : i.val < R then atSite ⟨i.val,h⟩ else sites

private theorem packed_key (room : start+R ≤ N) (pad : Fin (2^q)) (x : Input N M R q k w E → Bool)
    (i : Fin (2^p)) : Stable.key ((packed room pad).eval x) i =
      key pad.val (fun a => value fun j => x (.inr (a,j))) i := by
  by_cases h : i.val<R
  · simp [Stable.key,packed,Frame.step_eval,load,h,key,StatementCircuit.Expr.eval]
  · simp [Stable.key,packed,Frame.step_eval,load,h,key,StatementCircuit.Expr.eval,value_encode]

private theorem packed_payload (room : start+R ≤ N) (pad : Fin (2^q)) (x : Input N M R q k w E → Bool)
    (i : Fin (2^p)) (hi : i.val < R) (j : Fin (w+k)) :
    (packed room pad).eval x (i,.inr j) =
      prepend (fun b => x (.inl (.inl (pos room ⟨i.val,hi⟩,.inl b))))
        (fun b => x (.inl (.inl (pos room ⟨i.val,hi⟩,.inr b)))) j := by
  simp only [packed,Frame.step_eval,load,hi,dite_eq_left,Sum.elim_inr,StatementCircuit.Expr.eval,Frame.initial_eval,id_eq,combined]
  exact congrFun (prepend_map x _ _) j

/-- A single actual sorting permutation controls both the final-cell label and
the numerical word of every real record. Other source and descriptor pins retain
their original values. -/
theorem frame_values (room : start+R ≤ N) (fit : R ≤ 2^p) (pad : Fin (2^q))
    (x : Input N M R q k w E → Bool) (width : 2^p ≤ 2^(w+k)) :
    let out := (frame room fit pad).eval x
    let sites := fun i : Fin R => value fun j => x (.inr (i,j))
    ∃ π : Equiv.Perm (Fin (2^p)),
      Monotone (fun i => 2*key pad.val sites (π i)*2^p+(π i).val) ∧
      (∀ i : Fin R, ∀ h : (π (i.castLE fit)).val < R, ∀ j : Fin k ⊕ Fin w,
        out (.inl (pos room i,j)) = x (.inl (.inl (pos room ⟨(π (i.castLE fit)).val,h⟩,j)))) ∧
      (∀ i : Fin N, (i.val < start ∨ start + R ≤ i.val) → ∀ j : Fin k ⊕ Fin w,
        out (.inl (i,j)) = x (.inl (.inl (i,j)))) ∧
      ∀ z, out (.inr z) = x (.inl (.inr z)) := by
  intro out sites
  let y := (packed (p := p) room pad).eval x
  obtain ⟨π,hπ,word,_⟩ := sortedFrame_values y width
  have keys (i : Fin (2^p)) : Stable.key y i = key pad.val sites i := packed_key room pad x i
  refine ⟨π,?_,?_,?_,?_⟩
  · simpa only [keys] using hπ
  · intro i hi j
    let target := i.castLE fit
    have bits := congrFun (value_injective (w+k) (word target))
    have range : start ≤ (pos room i).val ∧ (pos room i).val-start<R := by simp [pos]
    have back : (⟨(pos room i).val-start,by omega⟩ : Fin (2^p)) = target := Fin.ext (by simp [pos,target])
    have op : output (q := q) (M := M) (E := E) (start := start) fit (.inl (pos room i,j)) =
        .inr (.inl target,j.elim (highPin w) (lowPin k)) := by simp [output,range,back]
    simp only [out,frame,Frame.select_eval,op,Frame.withInput_eval_inr,Frame.subst_eval]
    change (sortedFrame p q (w+k)).eval y (.inl target,_) = _
    rw [bits]
    dsimp only [y]
    rw [packed_payload room pad x (π target) hi]
    cases j <;> simp [target]
  · intro i outside j
    have skip : ¬(start ≤ i.val ∧ i.val-start<R) := by omega
    simp [out,frame,output,skip]
  · intro z; simp [out,frame,output]

end CellPacketGeometry.SiteSort

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryRecordPins
section
/-! # Fixed positions of the scalar row block and its true site-owner source pins -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open CellSparse CellSparse.Packet Packing.BankPacket SiteWords



variable {s C : ℕ} {E I Orig : Type}

/-- Start of the sole word block requiring a site-major stable sort. -/
def Template.recordStart (T : Template E I Orig s C) :=
  C*2+((List.finRange s).map fun i => (boxWords (T.boxes i)).length).sum+C

/-- One chronological piece-slot reference for each emitted scalar record word,
excluding the redundant count word of each piece. -/
def Template.recordSlots (T : Template E I Orig s C) : List (Fin s) :=
  (List.finRange s).flatMap fun i => List.replicate ((tape (T.format i)).length-1) i

/-- Numerical input and dynamic site labels never alter the block's first position. -/
theorem Template.recordStart_eq (T : Template E I Orig s C) (owner : Fin s → Fin C)
    (args : E → ℕ) (fields : Fin s → I → ℕ) :
    let D := T.directory owner args fields
    (D.headers++D.boxRows++D.counts).length = T.recordStart := by
  intro D
  simp only [List.length_append,headers_length,counts_length,Directory.boxRows,siteRows_length]
  rfl

/-- Reading the actual site owner of each fixed input reference recovers all
keys in the chronological physical scalar stream. -/
theorem Template.recordSlots_keys (T : Template E I Orig s C) (anchor : Fin s → Fin s)
    {cells : Fin s → Fin C} (args : E → ℕ) (fields : Fin s → I → ℕ) :
    T.recordSlots.map anchor = ((T.directory cells args fields).recordPieces anchor).map Prod.fst := by
  simp only [Template.recordSlots,Directory.recordPieces,List.map_flatMap,List.map_map,Function.comp_def]
  apply List.flatMap_congr
  intro i _
  simp only [tag,Template.directory,List.map_replicate,List.map_map,Function.comp_def,List.map_const',row_length]

/-- Total input field count of the site sort, including the fields of every
live origin, terminal, retained layer and physical padding row. -/
theorem Template.recordSlots_length (T : Template E I Orig s C) (anchor : Fin s → Fin s)
    {owner : Fin s → Fin C} (args : E → ℕ) (fields : Fin s → I → ℕ) :
    ((T.directory owner args fields).recordPieces anchor).length = T.recordSlots.length := by
  simpa only [List.length_map] using (congrArg List.length (T.recordSlots_keys (cells := owner) anchor args fields)).symm

/-- The hardwired word block fits inside the global sparse public source bank. -/
theorem Template.recordRoom (T : Template E I Orig s C) (baseOwner : Fin s → Fin C) :
    T.recordStart+T.recordSlots.length ≤ T.atoms.length := by
  let D := T.directory baseOwner (fun _ => 0) (fun _ _ => 0)
  have hp : (D.headers++D.boxRows++D.counts).length = T.recordStart := T.recordStart_eq ..
  have hs : (D.recordPieces id).length = T.recordSlots.length := T.recordSlots_length id _ _
  have hr := congrArg List.length (D.recordPieces_words id)
  simp only [List.length_map] at hr
  have hw : D.words.length = T.atoms.length := T.wordCapacity ..
  simp only [Directory.words,List.length_append] at hp hw
  omega

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometrySiteSplice
section
/-! # Physical correctness of the stable site-sort inside the public word stream -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteSort

open ParseBatchSort VPVNP.VerifierNetwork
variable {s C N M R p q k w start : ℕ} {E : Type*} [Fintype E]

/-- The numerical final cell label and row word at one physical public source slot. -/
def pair (pins : Schema.Pins N M k w E → Bool) (i : Fin N) : ℕ × ℕ :=
  (value (fun j => pins (.inl (i,.inl j))),value (fun j => pins (.inl (i,.inr j))))

private theorem middle {A : Type*} (pre body post : List A) (j : ℕ) (hj : j<body.length) :
    (pre++body++post)[pre.length+j]? = body[j]? := by
  rw [List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left hj]

private theorem outer {A : Type*} (pre old new post : List A) (same : old.length=new.length) (i : ℕ)
    (outside : i < pre.length ∨ pre.length + old.length ≤ i) :
    (pre++old++post)[i]? = (pre++new++post)[i]? := by
  rcases outside with early | late
  · rw [List.append_assoc,List.append_assoc,List.getElem?_append_left early,List.getElem?_append_left early]
  · rw [List.getElem?_append_right (by simp only [List.length_append]; omega),
      List.getElem?_append_right (by simp only [List.length_append]; omega)]
    simp [same]

/-- Reconstruct the whole actual source column after the site sort, including
the unchanged source prefix and suffix. Only site IDs and the original physical
scalar words enter the table. The stable permutation is computed by its gates. -/
theorem splice_values (pre post : List (Fin C × ℕ)) (raw : List (Fin s × (Fin C × ℕ)))
    (nPre : pre.length=start) (nRaw : raw.length=R) (room : start+R ≤ N) (fit : R ≤ 2^p)
    (pad : s < 2^q) (x : Input N M R q k w E → Bool) (width : 2^p ≤ 2^(w+k))
    (fields : ∀ i : Fin N, (pre++raw.map Prod.snd++post)[i.val]?.map (fun z => (z.1.val,z.2)) =
      some (pair (fun z => x (.inl z)) i))
    (sites : ∀ i : Fin R, (raw[i.val]?).map (fun z => z.1.val) = some (value fun j => x (.inr (i,j)))) :
    let result := (frame room fit ⟨s,pad⟩).eval x
    let sorted := (List.finRange s).flatMap fun a => raw.filterMap fun z => if z.1=a then some z.2 else none
    (∀ i : Fin N, (pre++sorted++post)[i.val]?.map (fun z => (z.1.val,z.2)) = some (pair result i)) ∧
      ∀ z, result (.inr z) = x (.inl (.inr z)) := by
  subst start R
  intro result sorted
  obtain ⟨π,order,moved,kept,rest⟩ := frame_values room fit ⟨s,pad⟩ x width
  have row (i : Fin raw.length) : value (fun j => x (.inr (i,j))) = raw[i.val].1.val := by
    simpa only [List.getElem?_eq_getElem i.isLt,Option.map_some,Option.some.injEq] using (sites i).symm
  have keys (i : Fin (2^p)) : key s (fun a => value fun j => x (.inr (a,j))) i = SiteOrder.rowKey raw i.val := by
    simp only [key,SiteOrder.rowKey,row]
  simp only [keys] at order
  have len : sorted.length = raw.length := SiteOrder.sorted_prefix_length raw fit π order
  refine ⟨fun i => ?_,rest⟩
  by_cases h : pre.length ≤ i.val ∧ i.val-pre.length < raw.length
  · let j : Fin raw.length := ⟨i.val-pre.length,h.2⟩
    have dest : pos room j = i := Fin.ext (by simp [pos,j]; omega)
    obtain ⟨hi,selected⟩ := SiteOrder.sorted_prefix_get raw fit π order j
    let src : Fin raw.length := ⟨(π (j.castLE fit)).val,hi⟩
    have source := fields (pos room src)
    change (pre++raw.map Prod.snd++post)[pre.length+src.val]?.map _ = _ at source
    rw [middle _ _ _ _ (by simp),List.getElem?_map,List.getElem?_eq_getElem src.isLt,
      Option.map_some,Option.map_some,Option.some.injEq] at source
    rw [← dest]
    change (pre++sorted++post)[pre.length+j.val]?.map _ = _
    rw [middle _ _ _ _ (j.isLt.trans_le len.ge),selected,Option.map_some,Option.some.injEq]
    have eqn : pair result (pos room j) = pair (fun z => x (.inl z)) (pos room src) :=
      Prod.ext (congrArg value (funext fun a => moved j hi (.inl a)))
        (congrArg value (funext fun a => moved j hi (.inr a)))
    exact source.trans eqn.symm
  · have outside : i.val < pre.length ∨ pre.length+raw.length ≤ i.val := by omega
    have old := fields i
    rw [outer pre (raw.map Prod.snd) sorted post (by simpa using len.symm) i.val (by simpa using outside)] at old
    have eqn : pair result i = pair (fun z => x (.inl z)) i :=
      Prod.ext (congrArg value (funext fun a => kept i outside (.inl a)))
        (congrArg value (funext fun a => kept i outside (.inr a)))
    exact old.trans (congrArg some eqn.symm)

end CellPacketGeometry.SiteSort

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryOrderedPins
section
/-! # Complete site-major sparse source frame for the final geometry pass -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open ParseBatchSort Packing.BankPacket Packing.Word VPVNP.VerifierNetwork SiteWords
variable {s C k w q b : ℕ} {σ E I Orig : Type} [Fintype σ] [Fintype E] [Fintype I]

noncomputable def withAnchors (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) :
    Frame σ (SiteSort.Input T.atoms.length T.chunkLabels.length T.recordSlots.length q k w T.Fields) :=
  (Crossing.parallelFrame (T.sourcePins up) anchors).select (Sum.map id (fun z => (T.recordSlots.get z.1,z.2)))

/-- The static source frame now includes the additional stable sort by real final
site ID. The source layout, capacity and selection pins are fixed once. -/
noncomputable def Template.orderedPins (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) (baseOwner : Fin s → Fin C)
    (fit : T.recordSlots.length ≤ 2^b) (pad : s < 2^q) :
    Frame σ (Schema.Pins T.atoms.length T.chunkLabels.length k w T.Fields) :=
  (SiteSort.frame (T.recordRoom baseOwner) fit ⟨s,pad⟩).subst (withAnchors T up anchors)

/-- Incremental cost beyond the live source pins and the actual site-anchor frame. -/
theorem Template.orderedPins_size (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) (baseOwner : Fin s → Fin C)
    (fit : T.recordSlots.length ≤ 2^b) (pad : s < 2^q) :
    (T.orderedPins up anchors baseOwner fit pad).size ≤ (T.sourcePins up).size+anchors.size+
      2^b*(q+(w+k))+(sortedFrame b q (w+k)).size := by
  have h := SiteSort.frame_size (M := T.chunkLabels.length) (k := k) (w := w) (E := T.Fields)
    (T.recordRoom baseOwner) fit ⟨s,pad⟩
  simp only [Template.orderedPins,Frame.subst_size,withAnchors,Frame.select_size,Crossing.parallelFrame_size]
  omega

/-- Each physical word is now the word of the true final site-major directory.
Only the original public numerical fields, real site ID pins and live cell
labels are needed. The record block may contain repeated equal words. -/
theorem Template.orderedPins_values (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) (baseOwner : Fin s → Fin C)
    (fit : T.recordSlots.length ≤ 2^b) (pad : s < 2^q) (wide : 2^b ≤ 2^(w+k))
    (x : σ → Bool) (owner : Fin s → Fin C) (anchor : Fin s → Fin s)
    (linked : ∀ i, owner (anchor i) = owner i)
    (real : ∀ i, value (fun j => anchors.eval x (i,j)) = (anchor i).val) :
    let g := up.eval x
    let args := fun e => value fun j => g (.inl (.inr (.inl (e,j))))
    let fields := fun i e => value fun j => g (.inr (i,e,j))
    let D := T.directory owner args fields
    let G := D.regroup anchor
    let f := (T.orderedPins up anchors baseOwner fit pad).eval x
    (∀ i, value (fun j => g (.inl (.inl (i,j)))) = (owner i).val) → C < 2^k →
    (∀ c, (D.cellBoxes c).length < 2^w) → (∀ c, (D.cellRecords c).length < 2^w) →
    (∀ z : T.RowPin, ((tape (T.format z.1))[z.2.val]).Fits w (fields z.1)) →
    (∀ i : Fin T.atoms.length, ∀ n, T.atoms[i.val].2 = .literal n → n < 2^w) →
    (∀ i : Fin T.atoms.length, (G.words[i.val]?).map (fun z => (z.1.val,z.2)) = some (SiteSort.pair f i)) ∧
      ∀ z, f (.inr z) = (T.sourcePins up).eval x (.inr z) := by
  intro g args fields D G f keys keysFit boxes rows fits literals
  let data := (withAnchors T up anchors).eval x
  let pre := D.headers++D.boxRows++D.counts
  let raw := D.recordPieces anchor
  have left (z) : data (.inl z) = (T.sourcePins up).eval x z := by simp [data,withAnchors]
  have right (i : Fin T.recordSlots.length) (j) :
      data (.inr (i,j)) = anchors.eval x (T.recordSlots.get i,j) := by simp [data,withAnchors]
  have trueWord := (T.exists_liveFrame up T.chunkLabels.get).choose_spec.2 x owner keys keysFit boxes rows fits literals
  have nums (i : Fin T.atoms.length) :
      (pre++raw.map Prod.snd++D.reportRows)[i.val]?.map (fun z => (z.1.val,z.2)) =
        some (SiteSort.pair (fun z => data (.inl z)) i) := by
    simp only [raw,D.recordPieces_words,pre,SiteSort.pair,left]
    exact trueWord.1 i
  have ids (i : Fin T.recordSlots.length) : (raw[i.val]?).map (fun z => z.1.val) =
      some (value fun j => data (.inr (i,j))) := by
    have key := congrArg (fun ys : List (Fin s) => ys[i.val]?) (T.recordSlots_keys (cells := owner) anchor args fields)
    have bound : i.val < raw.length := (T.recordSlots_length (owner := owner) anchor args fields).symm ▸ i.isLt
    change (raw[i.val]?).map _ = _
    change (T.recordSlots.map anchor)[i.val]? = (raw.map Prod.fst)[i.val]? at key
    simp only [List.getElem?_map,List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem bound,Option.map_some,
      Option.some.injEq] at key
    simp only [List.getElem?_eq_getElem bound,Option.map_some,right,real,List.get_eq_getElem,key]
  obtain ⟨ordered,rest⟩ := SiteSort.splice_values pre D.reportRows raw (T.recordStart_eq owner args fields)
    (T.recordSlots_length anchor args fields) (T.recordRoom baseOwner) fit pad data wide nums ids
  obtain ⟨headers,boxRows,counts,report⟩ := D.regroup_sections anchor rfl linked
  have words : pre++((List.finRange s).flatMap (fun a => raw.filterMap (fun z => if z.1=a then some z.2 else none)))++
      D.reportRows = G.words := by
    rw [D.recordPieces_sorted anchor rfl linked]
    simp only [G,Directory.words,headers,boxRows,counts,report,pre]
  have ef : f = (SiteSort.frame (T.recordRoom baseOwner) fit ⟨s,pad⟩).eval data := by
    funext z
    exact Frame.subst_eval _ _ _ _
  rw [ef]
  refine ⟨?_,fun z => (rest z).trans (left (.inr z))⟩
  intro i
  have read := ordered i
  rw [words] at read
  exact read

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryOrderedRun
section
/-! # Native execution with exact physical site-major record order -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open PackedHistogram ParseBatchSort Packing.Word Packing.BankPacket VPVNP.VerifierNetwork GeometryFrameEncoding
open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open GeometryAdvice RoutingISA.CellPacket

variable {σ E I Orig : Type} [Fintype σ] [Fintype E] [Fintype I] {s C p d b q k w u : ℕ}

/-- Literal gate table with the site sort, the cell sort, and the three-word
descriptor sort. It depends only on the public shape and static source frames. -/
noncomputable def Template.orderedGeometry (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields)
    (cap : T.recordSlots.length ≤ 2^b) (pad : s < 2^q) (d : ℕ) (fit : C+T.atoms.length+C ≤ 2^p)
    (dest H : ℕ) (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) :=
  compile (joint (Schema.source C p d (T.orderedPins up anchors baseOwner cap pad))
    (Schema.expression C d fit dest H (T.reference baseOwner pin))) pins

/-- The total charged geometry, including both true source frames and the
extra sort of the compact chronological record stream. -/
theorem Template.orderedGeometry_size (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields)
    (cap : T.recordSlots.length ≤ 2^b) (pad : s < 2^q) (d : ℕ) (fit : C+T.atoms.length+C ≤ 2^p)
    (dest H : ℕ) (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) :
    (T.orderedGeometry up anchors baseOwner pin cap pad d fit dest H pins).size ≤
      4*((T.sourcePins up).size+anchors.size+2^b*(q+(w+k))+(sortedFrame b q (w+k)).size+
        2^p*(k+w)+2^d*k+Fintype.card T.Fields*w+1+(sortedFrame p k w).size+(sortedFrame d k w).size+
        1+5*2^d*(100*(w+1)^2)) := by
  have first := T.orderedPins_size up anchors baseOwner cap pad
  have second := Schema.joint_budget (d := d) (T.orderedPins up anchors baseOwner cap pad) fit dest H
    (T.reference baseOwner pin)
  exact (GeometryFrameEncoding.size_le _ pins).trans (Nat.mul_le_mul_left 4 (second.trans (by omega)))

/-- On every genuine input branch, the same native gate table reconstructs the
true site-major records and the ordered physical descriptor buffer of each cell.
All stable tie ordinals, header addresses and reserved supplemental words agree
with the subsequent sparse cell initializer. -/
theorem Template.execute_orderedGeometry (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields)
    (cap : T.recordSlots.length ≤ 2^b) (pad : s < 2^q) (wide : 2^b ≤ 2^(w+k))
    (fit : C+T.atoms.length+C ≤ 2^p) (space : C+(Schema.coords T.chunkLabels.length).length+C ≤ 2^d) (H : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : RoutingISA.Bank w) (mem : Memory w)
    (f : BroadcastFrame) (a : Stripe) (L : RoutingISA.Pins.Layout) (P : RoutingISA.Pins.ProcessorFields L)
    (l : GeometryOutput.Layout) (base start : ℕ) (src : Fin u → ℕ)
    (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) (x : Fin u → Bool)
    (frameFits : f.Fits w (pub 0).val) (stripeFits : a.Fits f w (pub 0).val)
    (keysFit : C < 2^k) (sourceFit : l.dest+2^p < 2^w) (hd : 2^d ≤ 2^w)
    (header : H < 2^w) (one : 1 < 2^w) (owner : Fin s → Fin C) (anchor : Fin s → Fin s)
    (linked : ∀ i, owner (anchor i) = owner i) :
    let t := T.orderedGeometry up anchors baseOwner pin cap pad d fit l.dest H pins
    let input := fun i => (pins i).elim (Sum.elim x Fin.elim0) id
    let g := up.eval input
    let args := fun e => value fun j => g (.inl (.inr (.inl (e,j))))
    let fields := fun i e => value fun j => g (.inr (i,e,j))
    let D := T.directory owner args fields
    let G := D.regroup anchor
    let nEq := ((D.regroup_wordCapacity anchor rfl linked).trans (T.wordCapacity owner args fields)).symm
    let mEq : T.chunkLabels.length = (G.referenceRows pin).length := by
      simpa only [List.length_map] using congrArg List.length
        ((T.chunkLabels_eval owner args fields pin).trans (D.regroup_owners anchor pin).symm)
    GeometryOutput.Placement pub l base start a.dense src t →
    PhysicalInput pub mem f a L P l base start src t x → g (.inl (.inr (.inr ()))) = true →
    (∀ i, value (fun j => anchors.eval input (i,j)) = (anchor i).val) →
    (∀ i, value (fun j => g (.inl (.inl (i,j)))) = (owner i).val) →
    (∀ c, (G.cellBoxes c).length < 2^w) → (∀ c, (G.cellRecords c).length < 2^w) →
    (∀ z : T.RowPin, ((tape (T.format z.1))[z.2.val]).Fits w (fields z.1)) →
    (∀ i : Fin T.atoms.length, ∀ n, T.atoms[i.val].2 = .literal n → n < 2^w) →
    ∃ es z mz, ∃ π : Equiv.Perm (Fin (2^p)), Runs pub mac reconstruct bank mem es z mz ∧
      traceCost es ≤ GeometryAdviceRate.ticks t.size u (Total p d) w w ∧
      Schema.Buffers G (nEq ▸ fit) (mEq ▸ space) l.dest H (fun i => ((G.referenceRows pin).get i).2)
        (fun i => ((G.referenceRows pin).get i).1) (T.arguments args fields) (readings mz) π ∧
      ∀ bits fs, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,bank⟩ mem bits = some fs ↔
        fs = es ∧ bits = es.map TeamRAM.Event.choices := by
  intro t input g args fields D G nEq mEq layout physical valid actual keys boxFit rowFit fits lit
  have rows (c : Fin C) : (D.cellRecords c).length < 2^w := (D.regroup_counts anchor rfl linked c).symm.trans_lt (rowFit c)
  obtain ⟨_,labels,argsOk,ok⟩ := (T.exists_liveFrame up T.chunkLabels.get).choose_spec.2
    input owner keys keysFit boxFit rows fits lit
  obtain ⟨words,rest⟩ := T.orderedPins_values up anchors baseOwner cap pad wide input owner anchor linked actual
    keys keysFit boxFit rows fits lit
  let sorted := T.orderedPins up anchors baseOwner cap pad
  have ids (i : Fin T.chunkLabels.length) : value (fun j => sorted.eval input (.inr (.inl (i,j)))) =
      ((G.referenceRows pin).get (i.cast mEq)).1.val := by
    have eqn := congrArg (fun ys : List (Fin C) => ys[i.val]?)
      ((T.chunkLabels_eval owner args fields pin).trans (D.regroup_owners anchor pin).symm)
    have bound : i.val < (G.referenceRows pin).length := (i.cast mEq).isLt
    change (T.chunkLabels.map (Sum.elim owner id))[i.val]? = ((G.referenceRows pin).map Prod.fst)[i.val]? at eqn
    simp only [List.getElem?_map,List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem bound,
      Option.map_some,Option.some.injEq] at eqn
    exact (congrArg value (funext fun j => rest (.inl (i,j)))).trans ((labels i).trans (congrArg Fin.val eqn))
  obtain ⟨es,z,mz,π,run,time,buf,unique⟩ := Schema.execute_fixed fit space H (T.reference baseOwner pin)
    sorted pub mac bank mem f a L P l base start src pins x frameFits stripeFits keysFit sourceFit hd
    header one G pin nEq mEq (T.fixedReference_regroup baseOwner owner pin args fields anchor linked) layout physical
    ((rest _).trans (ok.trans valid)) words ids
  have he : (fun e => value fun j => sorted.eval input (.inr (.inr (.inl (e,j))))) = T.arguments args fields :=
    funext fun e => (congrArg value (funext fun j => rest (.inr (.inl (e,j))))).trans (argsOk e)
  exact ⟨es,z,mz,π,run,time,he ▸ buf,unique⟩

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryRate
section
/-! # Public volume and cubic logarithmic factor of the true native geometry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open ParseBatchSort Packing.BankPacket Packing.Word VPVNP.VerifierNetwork

/-- Least power-of-two padding of a possibly empty physical table. -/
theorem pow_clog_le (n : ℕ) : 2^(Nat.clog 2 n) ≤ 2*(n+1) := by
  cases h : Nat.clog 2 n with
  | zero => simp; omega
  | succ j =>
    have smaller : 2^j < n := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (by omega)
    rw [pow_succ]
    omega

/-- The sorter costs a cubic factor in a common index and operand width, per
actual padded row. A combined payload may contain two width-sized fields. -/
theorem sort_cubic {a k w W : ℕ} (ha : a≤W) (hk : k≤W) (hw : w≤2*W) :
    (sortedFrame a k w).size ≤ 1+2^a*(500*(W+1)^3) := by
  apply (sortedFrame_size a k w).trans
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  calc
    _ ≤ (((2*W+W)+1+W)+W^2*(24*((2*W+W)+1+W)+1)+(2*W+W)+W^2*(24*(2*W+W)+1)) := by gcongr
    _ ≤ _ := by nlinarith [Nat.zero_le (W^2),Nat.zero_le (W^3)]

/-- Same cubic factor for the two stable cell-count histograms. -/
theorem histogram_cubic {s C k w W : ℕ} (hb : Nat.clog 2 (s+C) ≤ W) (hk : k≤W) (hw : w≤W) :
    histogramBudget s C k w ≤ 2^(Nat.clog 2 (s+C))*(500*(W+1)^3) := by
  unfold histogramBudget
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ((W+1+W)+((W+W)+1+W)+W^2*(24*((W+W)+1+W)+1)+W*(60*W+16*W+33)+W^2*(24*(W+W)+1)) := by gcongr
    _ ≤ _ := by nlinarith [Nat.zero_le (W^2),Nat.zero_le (W^3)]

variable {σ E I Orig : Type} [Fintype σ] [Fintype E] [Fintype I] {s C k w q u : ℕ}

/-- Total public scalar volume before power-of-two padding. Private one-copy
body bits, multiplicities, and expanded repeated wire occurrences are excluded. -/
def Template.publicVolume (T : Template E I Orig s C) : ℕ :=
  1+s+C+T.atoms.length+T.recordSlots.length+T.chunkLabels.length+Fintype.card T.Fields+
    ∑ z : T.RowPin, (tape (T.format z.1))[z.2].nodes

/-- Canonical dimensions of the three native sorts. -/
def Template.publicDepth (T : Template E I Orig s C) := Nat.clog 2 (C+T.atoms.length+C)
/-- Power-of-two row width of the descriptor sort (three words per chunk). -/
def Template.chunkDepth (T : Template E I Orig s C) := Nat.clog 2 (C+3*T.chunkLabels.length+C)
/-- Power-of-two width of the chronological record-field source. -/
def Template.recordDepth (T : Template E I Orig s C) := Nat.clog 2 T.recordSlots.length

omit [Fintype I] in
/-- The exact geometry output arity is linear in the genuine public volume. -/
theorem Template.output_linear (T : Template E I Orig s C) :
    Total T.publicDepth T.chunkDepth ≤ 20*T.publicVolume := by
  have a := pow_clog_le (C+T.atoms.length+C)
  have b := pow_clog_le (C+3*T.chunkLabels.length+C)
  simp only [Total,Template.publicDepth,Template.chunkDepth,Template.publicVolume]
  omega

omit [Fintype E] [Fintype I] in
/-- The least padding dimensions always fit their three genuine public arrays. -/
theorem Template.sort_rooms (T : Template E I Orig s C) :
    C+T.atoms.length+C ≤ 2^T.publicDepth ∧ C+(Schema.coords T.chunkLabels.length).length+C ≤ 2^T.chunkDepth ∧
      T.recordSlots.length ≤ 2^T.recordDepth := by
  refine ⟨Nat.le_pow_clog (by decide) _,?_,Nat.le_pow_clog (by decide) _⟩
  simpa [Schema.coords,List.length_flatMap,Template.chunkDepth,Nat.mul_comm] using
    Nat.le_pow_clog (by decide : 1 < 2) (C+3*T.chunkLabels.length+C)

/-- The site-ordered packet frame before it is joined to the terminal routing
outputs. Keeping its shared Boolean gates here allows the combined geometry to
be lowered into a single native table. -/
noncomputable def Template.orderedFrame (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields)
    (pad : s < 2^q) (dest H : ℕ) : Frame σ (GeometryFrameEncoding.Outputs (Total T.publicDepth T.chunkDepth) w) :=
  joint (Schema.source C T.publicDepth T.chunkDepth (T.orderedPins up anchors baseOwner T.sort_rooms.2.2 pad))
    (Schema.expression C T.chunkDepth T.sort_rooms.1 dest H (T.reference baseOwner pin))

/-- Shared cubic bound for the actual frame, including the site, descriptor
and cell sorts and both histograms. -/
theorem Template.orderedFrame_cubic (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields)
    (pad : s < 2^q) (dest H W : ℕ)
    (wk : k≤W) (ww : w≤W) (wq : q≤W) (wp : T.publicDepth≤W) (wd : T.chunkDepth≤W) (wb : T.recordDepth≤W)
    (wh : Nat.clog 2 (s+C) ≤ W) :
    (T.orderedFrame up anchors baseOwner pin pad dest H).size ≤
      up.size+anchors.size+250000*T.publicVolume*(W+1)^3 := by
  let V := T.publicVolume
  let B := 500*(W+1)^3
  have hv : 1 ≤ V := by dsimp [V,Template.publicVolume]; omega
  have hN : T.atoms.length ≤ V := by dsimp [V,Template.publicVolume]; omega
  have hM : T.chunkLabels.length ≤ V := by dsimp [V,Template.publicVolume]; omega
  have hE : Fintype.card T.Fields ≤ V := by dsimp [V,Template.publicVolume]; omega
  have hnodes : (∑ z : T.RowPin, (tape (T.format z.1))[z.2].nodes) ≤ V := by dsimp [V,Template.publicVolume]; omega
  have capP : 2^T.publicDepth ≤ 10*V := (pow_clog_le _).trans (by dsimp [V,Template.publicVolume]; omega)
  have capD : 2^T.chunkDepth ≤ 10*V := (pow_clog_le _).trans (by dsimp [V,Template.publicVolume]; omega)
  have capB : 2^T.recordDepth ≤ 10*V := (pow_clog_le _).trans (by dsimp [V,Template.publicVolume]; omega)
  have capH : 2^(Nat.clog 2 (s+C)) ≤ 10*V := (pow_clog_le _).trans (by dsimp [V,Template.publicVolume]; omega)
  have sP := (sort_cubic wp wk (by omega : w≤2*W)).trans (Nat.add_le_add_left (Nat.mul_le_mul_right B capP) 1)
  have sD := (sort_cubic wd wk (by omega : w≤2*W)).trans (Nat.add_le_add_left (Nat.mul_le_mul_right B capD) 1)
  have sB := (sort_cubic wb wq (by omega : w+k≤2*W)).trans (Nat.add_le_add_left (Nat.mul_le_mul_right B capB) 1)
  have sH := (histogram_cubic wh wk ww).trans (Nat.mul_le_mul_right B capH)
  have cubic : 100*(w+1)^2 ≤ B := by dsimp [B]; nlinarith [Nat.mul_le_mul ww ww,Nat.zero_le (W^3)]
  have width : q+(w+k) ≤ B := by dsimp [B]; nlinarith [Nat.zero_le (W^2),Nat.zero_le (W^3)]
  have kw : k+w≤B := by omega
  have kc : k≤B := by omega
  have wc : w≤B := by omega
  have hb : 1 ≤ B := by dsimp [B]; nlinarith [Nat.zero_le (W^3),Nat.zero_le (W^2)]
  have mass : 1 ≤ V*B := Nat.mul_le_mul hv hb
  have live := (T.exists_liveFrame up T.chunkLabels.get).choose_spec.1
  change (T.sourcePins up).size ≤ _ at live
  have hn := Nat.mul_le_mul hnodes cubic
  have nh := Nat.mul_le_mul hN kw
  have md := Nat.mul_le_mul hM kc
  have eh := Nat.mul_le_mul hE wc
  have pb := Nat.mul_le_mul capB width
  have pn := Nat.mul_le_mul capP kw
  have dm := Nat.mul_le_mul capD kc
  have dcost := Nat.mul_le_mul (Nat.mul_le_mul_left 5 capD) cubic
  have dc : 5*2^T.chunkDepth*(100*(w+1)^2) ≤ 50*(V*B) := dcost.trans_eq (by ring)
  have first := T.orderedPins_size up anchors baseOwner T.sort_rooms.2.2 pad
  have second := Schema.joint_budget (d := T.chunkDepth) (T.orderedPins up anchors baseOwner T.sort_rooms.2.2 pad)
    T.sort_rooms.1 dest H (T.reference baseOwner pin)
  have all : (T.orderedFrame up anchors baseOwner pin pad dest H).size ≤ up.size+anchors.size+500*(V*B) := by
    change (joint _ _).size ≤ _
    simp only [Nat.mul_assoc] at sP sD sB sH pb pn dm
    omega
  exact all.trans_eq (by dsimp [V,B]; ring)

/-- The true native table with least possible sort padding costs the two input
frames plus public scalar volume times a cubic logarithmic factor. -/
theorem Template.orderedGeometry_cubic (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields)
    (pad : s < 2^q) (dest H : ℕ) (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) (W : ℕ)
    (wk : k≤W) (ww : w≤W) (wq : q≤W) (wp : T.publicDepth≤W) (wd : T.chunkDepth≤W) (wb : T.recordDepth≤W)
    (wh : Nat.clog 2 (s+C) ≤ W) :
    (T.orderedGeometry up anchors baseOwner pin T.sort_rooms.2.2 pad T.chunkDepth T.sort_rooms.1 dest H pins).size ≤
      4*(up.size+anchors.size)+1000000*T.publicVolume*(W+1)^3 := by
  have h := T.orderedFrame_cubic up anchors baseOwner pin pad dest H W wk ww wq wp wd wb wh
  have compiled := GeometryFrameEncoding.size_le (T.orderedFrame up anchors baseOwner pin pad dest H) pins
  exact compiled.trans ((Nat.mul_le_mul_left 4 h).trans_eq (by ring))

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryVolume
section
/-! # Charging the true padded public geometry by its declared sparse row formats -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open CellSparse CellSparse.Packet Packing.BankPacket SiteWords


variable {s C : ℕ} {E I Orig : Type} [Fintype E]

omit [Fintype E] in
/-- The chronological word count is the sum of the fixed body lengths after
removing each source site's own record count. -/
theorem Template.recordSlots_sum (T : Template E I Orig s C) :
    T.recordSlots.length = ∑ i, ((tape (T.format i)).length-1) := by
  simp [Template.recordSlots,List.length_flatMap,←List.ofFn_eq_map,List.sum_ofFn]

/-- Site-tape and raw scalar source columns occur once in the source frame. -/
theorem Template.fields_count (T : Template E I Orig s C) :
    Fintype.card T.Fields = Fintype.card E+s+T.recordSlots.length := by
  have each (i : Fin s) : (tape (T.format i)).length = 1+((tape (T.format i)).length-1) := by simp [tape,Nat.add_comm]
  have summed := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => each i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,
    mul_one,←Template.recordSlots_sum] at summed
  simp only [Template.Fields,Template.RowPin,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,summed]
  omega

omit [Fintype E] in
/-- Raw source stream arity counts public boxes, fixed record fields and actual
report address vectors. Opaque factor payloads contribute no words. -/
theorem Template.atoms_count (T : Template E I Orig s C) (baseOwner : Fin s → Fin C) :
    T.atoms.length = 3*C+(∑ i, (boxWords (T.boxes i)).length)+T.recordSlots.length+
      ∑ c, T.reportWordCount c := by
  let args : E → ℕ := fun _ => 0
  let fields : Fin s → I → ℕ := fun _ _ => 0
  let D := T.directory baseOwner args fields
  have raw := D.recordPieces_words id
  have records : D.recordRows.length = T.recordSlots.length := by
    rw [← raw,List.length_map]
    exact T.recordSlots_length id args fields
  have boxes : D.boxRows.length = ∑ i, (boxWords (T.boxes i)).length := by
    simp only [Directory.boxRows,siteRows_length,D,Template.directory,←List.ofFn_eq_map,List.sum_ofFn]
  have reports : D.reportRows.length = ∑ c, T.reportWordCount c := by
    simp only [Directory.reportRows,cellRows,siteRows_length,←List.ofFn_eq_map,List.sum_ofFn]
    exact Finset.sum_congr rfl fun c _ => (T.reportWordCount_eq baseOwner args fields c).symm
  have eqn : D.words.length = T.atoms.length := T.wordCapacity baseOwner args fields
  simp only [Directory.words,List.length_append,headers_length,counts_length,boxes,records,reports] at eqn
  omega

/-- Expanded public volume in the exact true input shapes. The formula can be
applied before site assignments are known, including inactive sparse row slots. -/
theorem Template.publicVolume_fields (T : Template E I Orig s C) (baseOwner : Fin s → Fin C) :
    T.publicVolume = 1+2*s+9*C+3*T.recordSlots.length+Fintype.card E+
      (∑ i, (T.boxes i).length)+(∑ i, (boxWords (T.boxes i)).length)+(∑ c, T.reportWordCount c)+
      ∑ z : T.RowPin, (tape (T.format z.1))[z.2].nodes := by
  rw [Template.publicVolume,T.atoms_count baseOwner,T.chunkLabels_length,T.fields_count]
  simp only [List.length_flatMap,←List.ofFn_eq_map,List.sum_ofFn]
  omega

/-- A bounded number of expression nodes per scalar gives a pure sparse
shape estimate suitable for the physical time envelope. -/
theorem Template.publicVolume_le (T : Template E I Orig s C) (baseOwner : Fin s → Fin C) (nodes : ℕ)
    (fields : ∀ z : T.RowPin, (tape (T.format z.1))[z.2].nodes ≤ nodes) :
    T.publicVolume ≤ 1+2*s+9*C+3*T.recordSlots.length+Fintype.card E+
      (∑ i, (T.boxes i).length)+(∑ i, (boxWords (T.boxes i)).length)+(∑ c, T.reportWordCount c)+
      (s+T.recordSlots.length)*nodes := by
  rw [T.publicVolume_fields baseOwner]
  apply Nat.add_le_add_left
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => fields i)
  have card : Fintype.card T.RowPin = s+T.recordSlots.length := by
    have eqn := T.fields_count
    simp only [Template.Fields,Fintype.card_sum] at eqn
    omega
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,card] using h

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryTaskMarkers
section
/-! # The actual two physical task-marker indices in a site-major packet sort -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open ParseBatchSort VPVNP.VerifierNetwork

variable {σ E I Orig : Type} [Fintype σ] [Fintype E] [Fintype I] {s C q k w : ℕ}

/-- The ordered template's second sort contains one start and one stop
marker for every cell, separated by the three physical words per chunk.
Both original indices and their returned positions fit the descriptor bank. -/
theorem Template.descriptorMarkerRanks (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields)
    (pad : s < 2^q) (dest H : ℕ) (x : σ → Bool) (wide : 2^T.chunkDepth ≤ 2^w) (mem : ℕ → ℕ)
    (output : ∀ i : Fin (Total T.publicDepth T.chunkDepth), mem (dest+i.val) =
      value (fun j => (T.orderedFrame up anchors baseOwner pin pad dest H).eval x (.inl (i,j)))) :
    let padded := 2^T.chunkDepth
    let rank := descriptorBank dest T.publicDepth+padded
    let stops := C+3*T.chunkLabels.length
    (C ≤ stops ∧ stops+C ≤ padded) ∧
      ∀ c < C, mem (rank+c) < padded ∧ mem (rank+(stops+c)) < padded := by
  intro padded rank stops
  obtain ⟨π,inverse⟩ := descriptorInverse_of_output _ _ x dest mem wide output
  have cap := T.sort_rooms.2.1
  rw [Schema.coords_length] at cap
  refine ⟨⟨Nat.le_add_right ..,cap⟩,fun i hi => ?_⟩
  let c : Fin C := ⟨i,hi⟩
  let start := Markers.start T.sort_rooms.2.1 c
  let stop := Markers.stop T.sort_rooms.2.1 c
  have atStart := (inverse start).trans_lt (π.symm start).isLt
  have atStop := (inverse stop).trans_lt (π.symm stop).isLt
  exact ⟨atStart,by simpa only [stop,Markers.stop,Schema.coords_length] using atStop⟩

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockMergeRanks
section
/-! # Separation of consecutive descriptor sections in the actual sorted bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.Schema

open PackedHistogram ParseBatchSort Packing.Word VPVNP.VerifierNetwork GeometryFrameEncoding

/-- A stable sort places the stop marker of a smaller cell before the start
marker of a larger cell, regardless of their original input ordinals. -/
theorem marker_rank_lt {C N d : ℕ} (space : C+N+C ≤ 2^d) (owner : Fin N → Fin C)
    (π : Equiv.Perm (Fin (2^d)))
    (sorted : Monotone fun i => 2*Markers.key owner (Markers.row C N (π i).val)*2^d+(π i).val)
    {c c' : Fin C} (h : c<c') : (π.symm (Markers.stop space c)).val < (π.symm (Markers.start space c')).val := by
  by_contra! rev
  have rank := sorted (show π.symm (Markers.start space c') ≤ π.symm (Markers.stop space c) from rev)
  simp only [Equiv.apply_symm_apply,Markers.row_start,Markers.row_stop,Markers.key] at rank
  have gap := Nat.mul_le_mul_right (2^d) (show 2*c.val+1 ≤ 2*c'.val by change c.val<c'.val at h; omega)
  rw [Nat.add_mul,one_mul] at gap
  have stop := (Markers.stop space c).isLt
  omega

/-- The descriptor sort writes its actual inverse permutation into the second
half of the descriptor bank. Reading those two words gives disjoint sections
for any two different cells in their native order. -/
theorem descriptor_ranks_of_output {σ E : Type} [Fintype σ] [Fintype E] {C N M p d k w : ℕ}
    (fit : C+N+C ≤ 2^p) (space : C+(coords M).length+C ≤ 2^d)
    (dest H : ℕ) (refs : Fin M → Reference N E) (upstream : Frame σ (Pins N M k w E)) (x : σ → Bool)
    (wordOwner : Fin N → Fin C) (partOwner : Fin M → Fin C)
    (keysFit : C<2^k) (sourceFit : dest+2^p<2^w) (hd : 2^d≤2^w) (header : H<2^w) (one : 1<2^w)
    (pw : ∀ i, value (fun j => upstream.eval x (.inl (i,.inl j)))=(wordOwner i).val)
    (pr : ∀ i, value (fun j => upstream.eval x (.inr (.inl (i,j))))=(partOwner i).val)
    (mem : ℕ → ℕ) (output : ∀ i : Fin (Total p d), mem (dest+i.val)=
      value (fun j => (joint (source C p d upstream) (expression C d fit dest H refs)).eval x (.inl (i,j)))) :
    ∀ c c' : Fin C, c<c' →
      mem (descriptorBank dest p+2^d+(C+(coords M).length+c.val)) <
      mem (descriptorBank dest p+2^d+c'.val) := by
  let sf := source C p d upstream
  let expr := expression C d fit dest H refs
  let up := sf.eval x
  let down := fun i : Fin (coords M).length => partOwner ((coords M)[i.val]).1
  have dk := (source_values (p:=p) (d:=d) upstream x wordOwner partOwner keysFit pw pr).2.2.1
  obtain ⟨π,_,_,_,second⟩ := joint_values sf expr x (by omega) hd
  obtain ⟨τ,order,_,ranks⟩ := second (fun i => expression_fits fit dest H refs up π i sourceFit header one)
  have sorted : Monotone fun i => 2*Markers.key down (Markers.row C (coords M).length (τ i).val)*2^d+(τ i).val := by
    simpa only [sf,dk] using order
  have pos (i : Fin (2^d)) : mem (descriptorBank dest p+2^d+i.val)=(τ.symm i).val := by
    simpa only [descriptorBank,Nat.add_assoc,outputIndex,Sum.map_inr,finSumFinEquiv_apply_right,Fin.val_natAdd] using
      (output (outputIndex (.inr (.inr i)))).trans (ranks i)
  intro c c' h
  change mem (descriptorBank dest p+2^d+(Markers.stop space c).val) < mem (descriptorBank dest p+2^d+(Markers.start space c').val)
  rw [pos,pos]
  exact marker_rank_lt space down τ sorted h

end CellPacketGeometry.Schema

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSeedResourceRate
section
/-!
# Actual one-copy resource scales for a private verifier grid

The common congestion width covers each input interval and bounds the fine
site capacity. On the rounded initial cover, its magnitude is the per-site
verifier volume times the cubic word-length routing cost.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover GridPlacement CoverScale TeamScales Filter Diagonal.ExternalSew
open scoped Classical

/-- The width installed on every directed neighbor channel of the wired grid. -/
noncomputable def seedChannelWidth (n r q depth : ℕ) :=
  cableWidth (Fin q → Deck (depth+2)) (endpointBudget (r*n) (batchVolume n r) (GridHosts.tileCount q depth))
    (q*(1+3*depth^3))

/-- Both fine-site occupancy terms and the true grouped input width fit in
the actual common channel budget. -/
theorem seed_capacity_le (n r q depth : ℕ) :
    GridHosts.inputBlockWidth r n q depth ≤ seedChannelWidth n r q depth ∧
    seedSiteCapacity n r q depth ≤ 2*seedChannelWidth n r q depth := by
  let V := GridHosts.tileCount q depth
  let g := blockWidth (r*n) V
  let s := blockWidth (batchVolume n r) V
  let h := q*(1+3*depth^3)
  have hs : g+s ≤ 8*(3*(g+s))*(h+1) := by nlinarith
  change g ≤ 8*(3*(g+s))*(h+1)+Nat.clog 2 V ∧
    g+s+(8*(3*(g+s))*(h+1)+Nat.clog 2 V) ≤ 2*(8*(3*(g+s))*(h+1)+Nat.clog 2 V)
  omega

/-- The explicit ParseBatch verifier volume obeys the paper's input budget
uniformly over processor counts in the stated subexponential range. -/
theorem eventually_batch_volume {τ : ℝ} (ht : 0 < τ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n : ℝ)^ω) →
      (batchVolume n r : ℝ) ≤ volume τ r n := by
  obtain ⟨ω,hω,hpoly⟩ := exists_polylog_budget 3 (show 0 < τ/40 by positivity)
  refine ⟨ω,hω,?_⟩
  filter_upwards [hpoly,eventually_rpow_gap (show τ/40 < τ/20 by linarith) (180000000*64),
    eventually_ge_atTop 1] with n hp hc hn
  intro r hr hmax
  let L := logWidth r n
  have hlen : L = Nat.clog 2 (2*n*r) := Shortening.PublicCapacity.public_logWidth n r
  have hL : 1 ≤ L := hlen ▸ ((by decide : 1 ≤ Nat.clog 2 2).trans (Nat.clog_mono_right 2 (by nlinarith : 2 ≤ 2*n*r)))
  have hlog : Nat.clog 2 (2*n*r)+3 ≤ 4*L := by omega
  have hcube : (((Nat.clog 2 (2*n*r)+3)^3 : ℕ) : ℝ) ≤ 64*(L:ℝ)^3 := by
    have h := Nat.pow_le_pow_left hlog 3
    rw [mul_pow] at h
    exact_mod_cast h
  have hterm : 180000000*((Nat.clog 2 (2*n*r)+3)^3 : ℕ) ≤ (n:ℝ)^(τ/20) := by
    calc
      _ ≤ (180000000*64:ℝ)*(L:ℝ)^3 := by linarith
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hp r hr hmax) (by positivity)).trans hc
  unfold batchVolume volume
  push_cast
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  rw [Real.rpow_add hn',Real.rpow_one]
  convert! mul_le_mul_of_nonneg_left hterm (show 0 ≤ (r:ℝ)*n by positivity) using 1 <;> push_cast <;> ring

private theorem site_count (q depth : ℕ) : sites (Fin q) (depth+1) = GridHosts.tileCount q depth := by
  unfold sites GridHosts.tileCount
  simp only [← Nat.card_eq_fintype_card]

set_option maxHeartbeats 1500000 in
/-- The actual fixed channel width on the chosen initial cover. The level and
both rounding operations are preserved. The constant is uniform in n and r. -/
theorem seedChannelWidth_le {q n r depth : ℕ} [NeZero q] {τ : ℝ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) (ht : 0 ≤ τ)
    (small : (GridHosts.tileCount q depth : ℝ) ≤ r*(n : ℝ)^(9/10:ℝ))
    (large : (r : ℝ)*(n : ℝ)^(9/10:ℝ)/factor (Fin q) < GridHosts.tileCount q depth)
    (volumeBound : (batchVolume n r : ℝ) ≤ volume τ r n) :
    (seedChannelWidth n r q depth : ℝ) ≤
      ((96*(4*q+1)+1 : ℝ)*factor (Fin q)) * (n:ℝ)^(1/10+τ/20) * (logWidth r n : ℝ)^3 := by
  let V := GridHosts.tileCount q depth
  let H := seedChannelWidth n r q depth
  let L := (logWidth r n : ℝ)
  let A := (96*(4*q+1)+1 : ℝ)
  let B := (factor (Fin q) : ℝ)
  have hV : (sites (Fin q) (depth+1) : ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) := by rw [site_count]; exact small
  have hraw := grid_width_budget (Fin q) (q := q) (d := depth) hn hr ht hV volumeBound
  dsimp only at hraw
  rw [site_count] at hraw
  have hraw' : (V:ℝ)*H ≤ A*volume τ r n*L^3 := by
    simpa only [V,H,A,L,seedChannelWidth,GridPlacement.cableWidth,← Nat.card_eq_fintype_card] using hraw
  have hB : 0 < B := by
    change 0 < (factor (Fin q) : ℝ)
    exact_mod_cast (Nat.zero_lt_of_lt (one_lt_factor (Fin q)))
  have hv : (r:ℝ)*(n:ℝ)^(9/10:ℝ) ≤ V*B := (div_lt_iff₀ hB).mp large |>.le
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0<r by omega)
  have hp : 0 < (r:ℝ)*(n:ℝ)^(9/10:ℝ) := mul_pos hr' (Real.rpow_pos_of_pos hn' _)
  apply (le_of_mul_le_mul_left _ hp)
  calc
    (r:ℝ)*(n:ℝ)^(9/10:ℝ)*H ≤ (V*B)*H := mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg _)
    _ = B*((V:ℝ)*H) := by ring
    _ ≤ B*(A*volume τ r n*L^3) := mul_le_mul_of_nonneg_left hraw' hB.le
    _ = (r:ℝ)*(n:ℝ)^(9/10:ℝ)*(A*B*(n:ℝ)^(1/10+τ/20)*L^3) := by
      rw [volume,show (1:ℝ)+τ/20 = 9/10+(1/10+τ/20) by ring,Real.rpow_add hn']; ring

/-- Eventual one-copy capacities for the level actually selected from the
initial scale, with no choices depending on the private witness. -/
theorem eventually_seed_capacity (q : ℕ) [NeZero q] {τ : ℝ} (ht : 0 < τ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n : ℝ)^ω) →
      ∀ depth : ℕ, depth+1 = initialDepth (Fin q) r n →
      (seedChannelWidth n r q depth : ℝ) ≤
        ((96*(4*q+1)+1:ℝ)*factor (Fin q))*(n:ℝ)^(1/10+τ/20)*(logWidth r n : ℝ)^3 ∧
      GridHosts.inputBlockWidth r n q depth ≤ seedChannelWidth n r q depth ∧
      seedSiteCapacity n r q depth ≤ 2*seedChannelWidth n r q depth := by
  obtain ⟨ω,hω,hbatch⟩ := eventually_batch_volume ht
  refine ⟨ω,hω,?_⟩
  filter_upwards [hbatch,eventually_rpow_gap (show (0:ℝ)<9/10 by norm_num) (sites (Fin q) 1),
    eventually_ge_atTop 1] with n hB hcover hn
  intro r hr hmax depth hd
  have hR : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hcover' : (sites (Fin q) 1 : ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) :=
    (by simpa only [Real.rpow_zero,mul_one] using hcover : (sites (Fin q) 1 : ℝ) ≤ (n:ℝ)^(9/10:ℝ)).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) hR)
  have h := initial_sites (Fin q) hcover'
  rw [← hd,site_count] at h
  exact ⟨seedChannelWidth_le hn hr ht.le h.2 h.1 (hB r hr hmax),seed_capacity_le ..⟩

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSeedTapeRate
section
/-! # Literal space for the full original private site tape

One string carries the length header, the padded one-copy box body, and one three-word
sidecar record per possible weighted occurrence. The zero-count sidecar still carries
its own header. All bottom copies at the same site share this string.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover CoverScale TeamScales Filter Diagonal.ExternalSew

/-- Common one-copy tape width, independent of the verifier and its private routes. -/
noncomputable def seedDescriptionWidth (n r q depth H bodyCap : ℕ) :=
  H + bodyCap + H*(1 + 3*seedSiteCapacity n r q depth)

/-- Every actual sidecar fits the published site tape. -/
theorem sidecar_room {n r q depth : ℕ} (H bodyCap : ℕ) (ps : List TallySidecar.Position)
    (fits : ps.length ≤ seedSiteCapacity n r q depth) :
    H+bodyCap+(TallySidecar.bits H ps).length ≤ seedDescriptionWidth n r q depth H bodyCap := by
  rw [TallySidecar.bits_length]
  unfold seedDescriptionWidth
  gcongr

theorem seedTape_le (n r q depth H bodyCap A L D : ℕ) (head : H ≤ A*L^D)
    (body : bodyCap ≤ A*(seedChannelWidth n r q depth+1)*L^D) :
    seedDescriptionWidth n r q depth H bodyCap ≤ 9*A*(seedChannelWidth n r q depth+1)*L^D := by
  let C := seedChannelWidth n r q depth
  have cap := (seed_capacity_le n r q depth).2
  change seedSiteCapacity n r q depth ≤ 2*C at cap
  change bodyCap ≤ A*(C+1)*L^D at body
  change H+bodyCap+H*(1+3*seedSiteCapacity n r q depth) ≤ 9*A*(C+1)*L^D
  nlinarith only [head,body,Nat.mul_le_mul_left H (Nat.mul_le_mul_left 3 cap),
    Nat.mul_le_mul_right (6*C) head,Nat.zero_le (A*L^D),Nat.zero_le (A*L^D*C)]

theorem batch_mono {r n : ℕ} (hn : 1 ≤ n) {v w : ℝ} (small : v ≤ w)
    (rmax : (r:ℝ) ≤ 2^((n:ℝ)^v)) : (r:ℝ) ≤ 2^((n:ℝ)^w) :=
  rmax.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hn) small))

/-- At the actual selected cover level a padded box with a bounded number of word fields
per incident fine factor fits in one processor half-literal. All original bundles'
full strings, including their sidecars, simultaneously fit in the reserved tails.
The same bound supplies the per-site payload used by the expanded record accounting. -/
theorem eventually_seed_tapes {α τ : ℝ} (hα : 0 < α) (hα' : α < 1/1000) (hτ : 0 < τ)
    (hτ' : τ < α/100) (q D : ℕ) [NeZero q] :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
      ∀ r : ℕ, 1 ≤ r → (r:ℝ) ≤ 2^((n:ℝ)^ω) → ∀ depth : ℕ, depth+1 = initialDepth (Fin q) r n →
      ∀ H bodyCap K : ℕ, H ≤ A*(logWidth r n)^D →
        bodyCap ≤ A*(seedChannelWidth n r q depth+1)*(logWidth r n)^D →
        let V := GridHosts.tileCount q depth
        let dB := seedDescriptionWidth n r q depth H bodyCap
        (dB:ℝ) ≤ B*(n:ℝ)^(1/10+τ/20)*(logWidth r n:ℝ)^(D+3) ∧
        ((V*dB : ℕ):ℝ) ≤ B*volume τ r n*(logWidth r n:ℝ)^(D+3) ∧
        dB ≤ literal α n/2 ∧ K^epochs τ n * V * dB ≤ teams α τ K n*r*(literal α n/2) := by
  obtain ⟨u,hu,seed⟩ := eventually_seed_capacity q hτ
  obtain ⟨v,hv,tails⟩ := eventually_private_directory_fits hα hα' hτ hτ' (D+3)
  obtain ⟨w,hw,poly⟩ := exists_polylog_budget (D+3) (show 0 < τ/2000 by positivity)
  let ω := min (min u v) w
  refine ⟨ω,lt_min (lt_min hu hv) hw,fun A => ?_⟩
  let C : ℝ := (96*(4*q+1)+1:ℝ)*factor (Fin q)
  let B := (9*A:ℝ)*(C+1)
  have hB : 0 ≤ B := by dsimp [B,C]; positivity
  refine ⟨B,hB,?_⟩
  have short := eventually_le_rounded_width
    (show 1/10+τ/20+τ/2000 < 1-α/3 by linarith) (show 0 < 1-α/3 by linarith)
    (show (0:ℝ) < 1/2 by norm_num) B
  filter_upwards [seed,tails B hB,poly,short,eventually_ge_atTop 1,
    eventually_rpow_gap (show (0:ℝ) < 9/10 by norm_num) (sites (Fin q) 1)] with n seedN tailN polyN shortN hn coverN
  intro r hr rmax depth hd H bodyCap K head body V dB
  let L := logWidth r n
  let θ := (1/10+τ/20:ℝ)
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn1
  have hr1 : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hLN : 1 ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from Shortening.PublicCapacity.public_logWidth ..]
    exact (show 1 = Nat.clog 2 2 by decide).le.trans (Nat.clog_mono_right 2 (by nlinarith))
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast hLN
  have hθ : 1 ≤ (n:ℝ)^θ := Real.one_le_rpow hn1 (by dsimp [θ]; positivity)
  have hc := (seedN r hr (batch_mono hn ((min_le_left _ _).trans (min_le_left _ _)) rmax) depth hd).1
  have hc1 : (seedChannelWidth n r q depth:ℝ)+1 ≤ (C+1)*(n:ℝ)^θ*L^3 := by
    have one := one_le_mul_of_one_le_of_one_le hθ (one_le_pow₀ hl (n:=3))
    change (seedChannelWidth n r q depth:ℝ) ≤ C*(n:ℝ)^θ*L^3 at hc
    linarith
  have raw := seedTape_le n r q depth H bodyCap A L D head body
  have sized : (dB:ℝ) ≤ B*(n:ℝ)^θ*L^(D+3) := calc
    _ ≤ (9*A:ℝ)*((seedChannelWidth n r q depth:ℝ)+1)*L^D := by exact_mod_cast raw
    _ ≤ (9*A:ℝ)*((C+1)*(n:ℝ)^θ*L^3)*L^D := by gcongr
    _ = _ := by rw [pow_add]; dsimp [B]; ring
  have cover : (sites (Fin q) 1:ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) :=
    (by simpa only [Real.rpow_zero,mul_one] using coverN : (sites (Fin q) 1:ℝ) ≤ (n:ℝ)^(9/10:ℝ)).trans
      (le_mul_of_one_le_left (by positivity) hr1)
  have hV := (initial_sites (Fin q) cover).2
  rw [←hd] at hV
  have siteEq : sites (Fin q) (depth+1) = V := by
    dsimp only [V,sites,GridHosts.tileCount]
    simp only [← Nat.card_eq_fintype_card]
  rw [siteEq] at hV
  have total : ((V*dB:ℕ):ℝ) ≤ B*volume τ r n*(L:ℝ)^(D+3) := calc
    _ ≤ (r*(n:ℝ)^(9/10:ℝ))*(B*(n:ℝ)^θ*L^(D+3)) := by push_cast; gcongr
    _ = _ := by
      rw [volume, show (1+τ/20:ℝ) = 9/10+θ by dsimp [θ]; ring,Real.rpow_add hn0 (9/10) θ]; ring
  have small := polyN r hr (batch_mono hn (min_le_right _ _) rmax)
  have smallTape : (dB:ℝ) ≤ (1/2:ℝ)*literal α n := calc
    _ ≤ B*(n:ℝ)^θ*(n:ℝ)^(τ/2000) := sized.trans (mul_le_mul_of_nonneg_left small (by positivity))
    _ = B*(n:ℝ)^(θ+τ/2000) := by rw [Real.rpow_add hn0 θ (τ/2000)]; ring
    _ ≤ _ := shortN
  have fit : dB ≤ literal α n/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
    exact_mod_cast (show (dB:ℝ)*2 ≤ literal α n by linarith)
  exact ⟨sized,total,fit,tailN r K V dB hr (batch_mono hn ((min_le_left _ _).trans (min_le_right _ _)) rmax) total⟩

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedRoutingTraffic
section
/-! # Traffic of the native geometry, private-prefix, and demand-table stages

The private pass touches only its counters and slots. The directory pass then
publishes the exact positive rows. The sparse chooser on this memory therefore
uses the loads of the genuine crossed cables and grouped literal/pin deliveries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA VPVNP.BurstRAM
open BorderVNP.Cube Cube.LabelIndex Cube.Physical DiagonalResidueRAM ParseBatchSort
open scoped Classical

variable {D s m n C d k w J A : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ) {x : σ → Bool}

/-- Every cable word emitted by geometry survives the native private prefix pass. -/
theorem Image.cable_after_private {W : ℕ} (hk : k ≤ w) (wFit : w ≤ W) (old : Fin J → Fin s)
    (ports : Fin A → Fin n) (head origin desc gap : ℕ) (before : ℕ → ℕ) (mz : Memory W)
    (h : Image F old ports x origin before)
    (run : (privateLayout head origin m C J desc gap).Image before J (readings mz))
    (a : Fin (m*3)) : mz (origin+a.val) = word W (value fun j => (CableTriples.frame F hk le_rfl).eval x (a,j)) := by
  let u := finProdFinEquiv.symm a
  have ord : CableTriples.index u.1 u.2 = a := finProdFinEquiv.apply_symm_apply a
  have addr : a.val = u.1.val*3+u.2.val := (congrArg Fin.val ord).symm.trans (CableTriples.index_val ..)
  have preserve : readings mz (origin+a.val) = before (origin+a.val) := by
    apply run.outside
    · intro i hi
      dsimp [privateLayout,bases]
      have := a.isLt
      omega
    · left
      dsimp [privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied]
      have := a.isLt
      omega
  apply Fin.ext
  rw [word_val _ _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide : 0<2) wFit))]
  calc
    _ = before (origin+a.val) := preserve
    _ = CableTriples.get (CableTriples.row F x u.1) u.2 := by simpa only [addr,Nat.add_assoc] using h.cable u.1 u.2
    _ = _ := by rw [←ord,CableTriples.frame_value]

/-- The real prefix and demand writers preserve the cable array and produce precisely
the incoming rows at their actual physical cells. -/
theorem after_private_placement {W : ℕ} (l : LabelIndex.Layout) (N : Network D P bits)
    (cell : N.Site → Fin l.cells) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
    (edgeID : N.Edge ↪ Fin l.cableCount) (portID : P ↪ Fin n)
    (F : Fields s l.cableCount n l.cells d k w σ) (x : σ → Bool)
    (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (hk : k ≤ w) (wFit : w ≤ W) (cells : 0 < l.cells)
    (dir : Directory.Layout) (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (width : ∀ k, bits (live k) = dir.block) (bound : dir.DestinationBounds)
    (head gap : ℕ) (before : ℕ → ℕ) (mz : Memory W) :
    let q := privateLayout head l.cables l.cableCount l.cells dir.entries dir.description gap
    let pairs := bases l.cables l.cableCount l.cells dir.entries
    let pp := Directory.ISA.placement (readings mz) q.raw
    let lp := Directory.ISA.placement (readings mz) pairs.livePairs
    let rows := dir.directory pp lp
    let mem := readings (Directory.ISA.publish mz head l.deliveries rows)
    Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x l.cables before →
    q.Image before dir.entries (readings mz) → q.Fits W before →
    rows.length = l.deliveryCount → head+9 < l.cables → head+9 < l.deliveries →
    (l.cables+l.cableCount*3 ≤ l.deliveries ∨ l.deliveries+7*l.deliveryCount ≤ l.cables) →
    (∀ i : Fin rows.length, ∀ a ∈ rows[i.val].words, a < 2^W) →
    ∃ recv : Fin rows.length → Fin l.cells, (∀ i, (recv i).val = rows[i.val].cell) ∧
      ∃ ep : Endpoints l mem, ∃ dataOrd : Fin rows.length ≃ Fin l.deliveryCount,
        MeanChoice.RowPlacement (networkRows N cell recv (fun i => rows[i.val].width)) (fromTables l mem ep)
          (Equiv.refl _) ((CableTriples.wireOrd N cell edgeID).sumMap dataOrd.toEmbedding) := by
  intro q pairs pp lp rows mem h run room count headC headD sep rawFit
  let place := h.networkPlacement N cell aux siteID edgeID portID F net code fit dir original live width
    head l.cables gap before (readings mz) run room
  have legal (key : dir.DestinationKey) : (dir.keyPlacement pp lp key).1 < l.cells := by
    have eq := congrArg Prod.fst (place.entry key)
    exact eq ▸ Fin.isLt _
  have cable := h.cable_after_private F hk wFit _ _ head l.cables dir.description gap before mz run
  obtain ⟨ep,chosen⟩ := CableTriples.published_placement N l cell aux siteID edgeID portID F hk le_rfl wFit
    net code cells mz head cable dir pp lp bound legal count headC headD sep rawFit
  exact ⟨_,fun _ => rfl,ep,finCongr count,chosen⟩

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI
end
end
end

-- CLEAN MODULE OAI.Compact.P088
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.CubeScatterTransmissionViews
section


/-! # Shared selector and crossing words in the returned transmission RAM

The pair word is read directly from the forward ordered buffer. The original
shared writer and scheduler identify its width and owners. For co-located
owners its bits are the single chronological guesses. For distinct owners
they are the specified exterior hops, including their relay and ordinal.
The reverse view contains the same word. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open DiagonalResidueRAM BorderVNP.Cube BorderVNP.Cube.Scatter



variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
local notation "Delivery" => ReturnedDelivery G pin ext L D pp lp owner origin stride H pins

/-- Read the bit digits at the given addresses of an actual team history. -/
def receivedWord (m : Memory w) (base width : ℕ) : List Bool :=
  List.ofFn fun j : Fin width => decide ((m (base+j.val)).val = 1)

@[simp] theorem receivedWord_length (m : Memory w) (base width : ℕ) :
    (receivedWord m base width).length = width := List.length_ofFn

private theorem receivedDigit {m : Memory w} {a : ℕ} {b : Bool} (word : 0 < w)
    (readAt : m a = wordBit w b) : decide ((m a).val = 1) = b := by
  rw [readAt,wordBit_val (Nat.one_lt_pow word.ne' (by decide))]
  cases b <;> rfl

/-- Actual per-team images of the emitted shared records immediately before the
common scheduler, together with the scheduler's record base and count. -/
structure SharedWriters (f : Delivery) (g : SharedRows.Layout) (src : Fin (R+1) → ℕ → ℕ) : Prop where
  emitted : ∀ u, g.Emitted (src u) (f.before u)
  fitted : ∀ u, g.Fits w (src u)
  records : f.table.records = g.records
  count : f.table.count = g.dataCount+g.groups.choose 2
  room : g.banks+g.stride*g.groups^2 ≤ 2^w

/-- All ordered pair buffers lie in this protected memory interval. -/
def pairRegion (g : SharedRows.Layout) : Set ℕ :=
  Set.Ico g.banks (g.banks+g.stride*g.groups^2)

private theorem view_inside (g : SharedRows.Layout) {a b j width : ℕ}
    (ha : a < g.groups) (hb : b < g.groups) (fits : width ≤ g.stride) (hj : j < width) :
    g.view a b+j ∈ pairRegion g := by
  have key := SharedRows.square_key ha hb
  have enough := Nat.mul_le_mul_left g.stride key
  rw [Nat.mul_succ] at enough
  change g.banks ≤ g.banks+g.stride*(a*g.groups+b)+j ∧
    g.banks+g.stride*(a*g.groups+b)+j < g.banks+g.stride*g.groups^2
  omega

/-- The three scheduled record words used by the receiver are precisely the
two actual symbol-owner entries and the emitted selector-plus-cut width. -/
theorem SharedWriters.fields {f : Delivery} {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ}
    (writer : SharedWriters f g src) (u : Fin (R+1)) {a b : ℕ} (ab : a < b) (bg : b < g.groups) :
    let row := f.row (g.rowIndex a b)
    row.first = src u (g.owners+a) ∧ row.second = src u (g.owners+b) ∧
    row.width = g.selectors+g.crossWidth (src u) a b := by
  let actual := g.shared_range_fields (f.image u) f.allocated writer.records writer.count
    (writer.emitted u).rows ab bg
  let scheduled := tableRange_fields (f.image u) f.allocated (f.records u) (writer.count ▸ g.index_lt ab bg)
  exact ⟨scheduled.2.1.symm.trans actual.2.1,scheduled.2.2.1.symm.trans actual.2.2.1,
    scheduled.2.2.2.1.symm.trans actual.2.2.2.1⟩

/-- Every bit of a co-located pair's forward raw word is the unique chronological
guess for that row and position. -/
theorem SharedWriters.local_digit {f : Delivery} {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ}
    (writer : SharedWriters f g src) (u : Fin (R+1)) {a b j : ℕ} (ab : a < b) (bg : b < g.groups)
    (first : (f.row (g.rowIndex a b)).first = u.val) (second : (f.row (g.rowIndex a b)).second = u.val)
    (inside : j < (f.row (g.rowIndex a b)).width) :
    decide (((H u).history.val.2.2 (g.view a b+j)).val = 1) = (H u).bits (g.rowIndex a b) j := by
  have read := f.local_pair g u (writer.emitted u) (writer.fitted u) writer.records writer.count writer.room
    ab bg first second inside
  apply receivedDigit f.word
  exact read.1.trans (by cases (H u).bits (g.rowIndex a b) j <;> rfl)

/-- Every bit of a remotely transmitted pair's raw word is the exterior bit at
the true scheduled relay and hop ordinal. -/
theorem SharedWriters.remote_digit {f : Delivery} {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ}
    (writer : SharedWriters f g src) (u z : Fin (R+1)) (diff : u ≠ z) {a b j : ℕ}
    (ab : a < b) (bg : b < g.groups) (first : (f.row (g.rowIndex a b)).first = u.val)
    (second : (f.row (g.rowIndex a b)).second = z.val) (inside : j < (f.row (g.rowIndex a b)).width) :
    let k := f.table.ordinal f.row (g.rowIndex a b)+j
    let v := Routing.relay L.three diff k
    ∃ p : Hop L.three L.width u v, p.1 = z ∧ p.2.val = k ∧
      decide (((H u).history.val.2.2 (g.view a b+j)).val = 1) = (L.exteriorEquiv ext).hop u v p := by
  obtain ⟨p,hz,hk,read,_⟩ := f.remote_pair g u z diff src writer.emitted writer.fitted writer.records
    writer.count writer.room ab bg first second inside
  exact ⟨p,hz,hk,receivedDigit f.word read⟩

/-- Both distinct ordered views contain the entire physical word, including
when the two symbols belong to one team. Every input read lies inside the
reserved source banks and fits the machine word width. -/
theorem SharedWriters.pair_resident {f : Delivery} {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ}
    (writer : SharedWriters f g src) (u z : Fin (R+1)) {a b : ℕ} (ab : a < b) (bg : b < g.groups)
    (first : (f.row (g.rowIndex a b)).first = u.val) (second : (f.row (g.rowIndex a b)).second = z.val) :
    let width := (f.row (g.rowIndex a b)).width
    let raw := receivedWord (H u).history.val.2.2 (g.view a b) width
    Resident (pairRegion g) (H u).history.val.2.2 (g.view a b) raw ∧
      Resident (pairRegion g) (H z).history.val.2.2 (g.view b a) raw := by
  intro width raw
  have widthFit : width ≤ g.stride := by
    dsimp only [width]
    rw [(writer.fields u ab bg).2.2]
    exact (writer.fitted u).widthFit b bg a ab
  have words (j : ℕ) (hj : j < width) : ∃ bit : Bool,
      (H u).history.val.2.2 (g.view a b+j) = wordBit w bit ∧
      (H z).history.val.2.2 (g.view b a+j) = wordBit w bit := by
    by_cases h : u = z
    · subst z
      let bit := (H u).bits (g.rowIndex a b) j
      have eq : (if bit then (1 : Word w) else 0) = wordBit w bit := by cases bit <;> rfl
      have read := f.local_pair g u (writer.emitted u) (writer.fitted u) writer.records writer.count writer.room
        ab bg first second hj
      exact ⟨bit,read.1.trans eq,read.2.trans eq⟩
    · obtain ⟨p,_,_,x,y⟩ := f.remote_pair g u z h src writer.emitted writer.fitted writer.records writer.count
        writer.room ab bg first second hj
      exact ⟨_,x,y⟩
  have len : raw.length = width := receivedWord_length ..
  have read (j : Fin raw.length) :
      (H u).history.val.2.2 (g.view a b+j.val) = wordBit w raw[j] ∧
      (H z).history.val.2.2 (g.view b a+j.val) = wordBit w raw[j] := by
    obtain ⟨bit,hx,hy⟩ := words j.val (len ▸ j.isLt)
    have digit : raw[j] = bit := by
      change (List.ofFn fun k : Fin width => decide (((H u).history.val.2.2 (g.view a b+k.val)).val=1))[j.val] = bit
      rw [List.getElem_ofFn]
      exact receivedDigit f.word hx
    rw [digit]; exact ⟨hx,hy⟩
  have bounds {x y : ℕ} (hx : x < g.groups) (hy : y < g.groups) (j : ℕ) (hj : j < raw.length) :
      g.view x y+j ∈ pairRegion g ∧ g.view x y+j < 2^w := by
    have inside := view_inside g hx hy widthFit (len ▸ hj)
    exact ⟨inside,inside.2.trans_le writer.room⟩
  exact ⟨⟨fun j => (read j).1,bounds (ab.trans bg) bg⟩,⟨fun j => (read j).2,bounds bg (ab.trans bg)⟩⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0368x1
section


-- SOURCE OAI.Computability.BorderVNP.CubeScatterTransmissionPayload
section
/-! # Decoding the actual transmitted words of the cube declaration -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
local notation "Delivery" => ReturnedDelivery G pin ext L D pp lp owner origin stride H pins
variable {a q blocks K h b s : ℕ}

/-- The physical declaration and owner words in the actual shared writer's
input memory. One team suffices because the common scheduler agrees on rows. -/
structure SymbolFrame (g : SharedRows.Layout) (mem : ℕ → ℕ) (blocks K h : ℕ)
    (decl : LengthDeclaration a q) (group : Fin q → Fin (R+1)) : Prop
    extends SharedRows.DeclarationFields g mem blocks K h decl where
  /-- The owner word for every group is the one read by the emitter. -/
  owners : ∀ x : Fin q, mem (g.owners+x.val) = (group x).val

/-- Before validating a selector, the owners are already the exact greedy
assignment on the advertised weights read by the native group schedule. -/
theorem SymbolFrame.of_schedule {g : SharedRows.Layout} {l : GroupWeights.Layout} {teams : TeamNative.Layout}
    {before mem : ℕ → ℕ} {decl : LengthDeclaration a l.groups}
    (result : GroupWeights.ScheduleResult l teams before mem)
    (declared : SharedRows.DeclarationFields g mem blocks K h decl) (aligned : g.owners = teams.owners) :
    SymbolFrame g mem blocks K h decl (fun x => TeamNative.owner teams.r (l.weight before) x.val) :=
  ⟨declared,fun x => aligned ▸ result.owners x.val x.isLt⟩

/-- The actual native group-weight and least-load schedule supplies the owners
of the specific passing packet selector tuple. -/
theorem SymbolFrame.of_greedy {g : SharedRows.Layout} {l : GroupWeights.Layout} {teams : TeamNative.Layout}
    {before mem : ℕ → ℕ} {decl : LengthDeclaration a l.groups} {A : Type*} [Fintype A]
    (result : GroupWeights.ScheduleResult l teams before mem)
    (select : Packet a l.groups blocks → Selector a K h) (pass : passesLengths b s select decl)
    (label : Fin l.cells → Label (a+1) l.groups) (recv : A → Fin l.cells) (dataWidth : A → ℕ)
    (image : GroupWeights.PhysicalImage l before blocks b K h decl label recv dataWidth)
    (declared : SharedRows.DeclarationFields g mem blocks K h decl) (aligned : g.owners = teams.owners) :
    SymbolFrame g mem blocks K h decl (greedyOwner teams.r b s label recv dataWidth select) :=
  ⟨declared, fun x => aligned ▸ greedyOwner_stored result select pass label recv dataWidth image x⟩

/-- One raw word per strict unordered pair, read from its lower group's actual
returned memory using the physical scheduler's original width and address. -/
def ReturnedDelivery.receivedRows (f : Delivery) (g : SharedRows.Layout)
    (group : Fin q → Fin (R+1)) (p : Symbols q) : List Bool :=
  receivedWord (H (group p.val.1)).history.val.2.2 (g.view p.val.1 p.val.2)
    (f.row (g.rowIndex p.val.1 p.val.2)).width

variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ}
variable {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)} {anchor : Fin (R+1)}

/-- The actual original table row has the declaration's two owners and exact
selector-plus-cut width, and both ordered banks contain its complete raw word. -/
theorem SharedWriters.declaredRows (writer : SharedWriters f g src)
    (frame : SymbolFrame g (src anchor) blocks K h decl group) (p : Symbols q) :
    let x := p.val.1
    let y := p.val.2
    let row := f.row (g.rowIndex x y)
    let raw := f.receivedRows g group p
    row.first = (group x).val ∧ row.second = (group y).val ∧
    raw.length = SharedRows.reserved blocks K h decl p ∧
    Resident (pairRegion g) (H (group x)).history.val.2.2 (g.view x y) raw ∧
    Resident (pairRegion g) (H (group y)).history.val.2.2 (g.view y x) raw := by
  intro x y row raw
  have ylt : y.val < g.groups := frame.groups ▸ y.isLt
  obtain ⟨first,second,width⟩ := writer.fields anchor p.property ylt
  have fx := first.trans (frame.owners x)
  have fy := second.trans (frame.owners y)
  exact ⟨fx,fy,(receivedWord_length ..).trans (width.trans (frame.toDeclarationFields.width p)),
    writer.pair_resident (group x) (group y) p.property ylt fx fy⟩

/-- The checked selector prefixes and pair declarations force a unique physical
payload for all received RAM words simultaneously. No choice is made per
ordered endpoint. -/
theorem SharedWriters.decode_received (writer : SharedWriters f g src)
    (frame : SymbolFrame g (src anchor) blocks K h decl group)
    (selectors : ∀ p : Symbols q, (decodeSelectors a K h (packetVisits blocks decl.1 p).length
      ((f.receivedRows g group p).take (rowSelectorBits a q blocks K h decl.1 (Sym2.mk p.val.1 p.val.2)))).isSome)
    (declaration : ∀ select : Packet a q blocks → Selector a K h,
      (∀ p : Symbols q, (f.receivedRows g group p).take
        (rowSelectorBits a q blocks K h decl.1 (Sym2.mk p.val.1 p.val.2)) = commonSelectors select decl.1 p) →
      passesLengths b s select decl) :
    ∃! x : DeclaredShared blocks b h K s decl, sharedWords decl x = f.receivedRows g group := by
  apply (sharedWords_iff decl _).mp
  exact ⟨fun p => (writer.declaredRows frame p).2.2.1,selectors,declaration⟩

/-- The two successive inputs to an owned strict-row packet and singleton
scatter are resident at their actual ordered pair address in its team's RAM.
The supplied and singleton words may contain arbitrary private values. -/
theorem SharedWriters.physical_streams (writer : SharedWriters f g src)
    (frame : SymbolFrame g (src anchor) blocks K h decl group)
    (select : Packet a q blocks → Selector a K h) (pass : passesLengths b s select decl)
    (supply : (p : Packet a q blocks) → (e : Cube.Edge (a+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool)
    (single : SingleSlot a q blocks (h*b) → Bool)
    (emits : sharedWords decl ⟨⟨select,pass⟩,fun _ => rowCrossValue supply single⟩ = f.receivedRows g group)
    (p : Symbols q) (high : Bool) :
    let x := p.val.1
    let y := p.val.2
    let u := if high then group y else group x
    let base := if high then g.view y x else g.view x y
    let sel := commonSelectors select decl.1 p
    Resident (pairRegion g) (H u).history.val.2.2 base sel ∧
      Resident (pairRegion g) (H u).history.val.2.2 (base+sel.length)
        (commonCrossings b decl.1 p select supply single) := by
  intro x y u base sel
  let cross := commonCrossings b decl.1 p select supply single
  have resident : Resident (pairRegion g) (H u).history.val.2.2 base (f.receivedRows g group p) := by
    have pair := (writer.declaredRows frame p).2.2.2
    cases high
    · exact pair.1
    · exact pair.2
  have raw : sel++cross = f.receivedRows g group p := by
    rw [show cross = (rowCrossKeys b s select decl.1 p).map (rowCrossValue supply single) from commonCrossings_eq_keys ..]
    exact congrFun emits p
  rw [← raw] at resident
  constructor
  · simpa only [List.length_nil,Nat.add_zero] using
      Resident.slice [] sel cross (by simpa only [List.nil_append] using resident :
        Resident (pairRegion g) (H u).history.val.2.2 base ([]++sel++cross))
  · exact Resident.slice sel cross [] (by simpa only [List.append_nil] using resident)

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterTransmissionAssigned
section
/-! # Reading an assigned cube payload back from the physical transmission

A prescribed strict-row word is scattered into the compact triangular
descriptor table. The chronological local guesses and the assigned exterior
supply complementary positions. Consequently the native pair-bank reads
recover that prescribed word on every row. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter


variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins}
variable {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ}
variable {a q blocks K h : ℕ} {decl : LengthDeclaration a q}
variable {group : Fin q → Fin (R+1)} {anchor : Fin (R+1)}

/-- Compact native table index of a strict physical symbol pair. -/
def sharedIndex (g : SharedRows.Layout) (p : Symbols q) := g.rowIndex p.val.1 p.val.2

private theorem sharedIndex_injective (g : SharedRows.Layout) : Function.Injective (sharedIndex (q := q) g) := by
  intro p v eq
  have h := g.rowIndex_inj p.property v.property eq
  exact Subtype.ext (Prod.ext (Fin.ext h.1) (Fin.ext h.2))

/-- The bit assignment for the compact shared records, extended by zero off the
actual rows and beyond the length of the provided word. -/
noncomputable def assignedShared (g : SharedRows.Layout) (raw : Symbols q → List Bool) : ℕ → ℕ → Bool :=
  Function.extend (sharedIndex g) (fun p j => ((raw p)[j]?).getD false) (fun _ _ => false)

/-- Each prescribed digit belongs to exactly one shared row of the native table. -/
theorem assignedShared_at (g : SharedRows.Layout) (raw : Symbols q → List Bool)
    (p : Symbols q) (j : ℕ) (inside : j < (raw p).length) :
    assignedShared g raw (sharedIndex g p) j = (raw p)[j] := by
  rw [assignedShared,(sharedIndex_injective g).extend_apply,List.getElem?_eq_getElem inside]
  rfl

theorem receivedWord_at (m : Memory w) (base width j : ℕ) (hj : j < (receivedWord m base width).length) :
    (receivedWord m base width)[j] = decide ((m (base+j)).val = 1) := by
  simp only [receivedWord,List.getElem_ofFn]

/-- Replaying a prescribed complete chronological stream determines each
co-located bit at its actual table position. -/
private theorem TeamHistory.local_bit_of_choices (h : TeamHistory w) (bit : ℕ → ℕ → Bool)
    (stream : h.history.val.1.flatMap TeamRAM.Event.choices = tableChoiceBits h.rows h.team bit h.count)
    {i j : ℕ} (hi : i < h.count) (mode : (h.rows i).selected h.team = some (some .sharedHere))
    (hj : j < (h.rows i).width.val) : h.bits i j = bit i j := by
  have round : tableChoiceBits h.rows h.team h.bits h.count = List.ofFn h.word.val :=
    tableChoiceBits_decodeChoices h.rows h.team (List.ofFn h.word.val) (by simp)
  exact (tableChoiceBits_eq_iff_slot_eq h.rows h.team h.bits bit h.count).mp
    (round.trans (h.stream.symm.trans stream)) i hi mode j hj

/-- On the exterior assigned to these very data and shared words, the actual
forward pair-bank readback recovers all prescribed words. Co-located pairs use
the true native event stream, and remote pairs use the routed physical hop.
The criterion applies before any private scatter reads these buffers. -/
theorem SharedWriters.received_assigned (writer : SharedWriters f g src)
    (frame : SymbolFrame g (src anchor) blocks K h decl group)
    (raw : Symbols q → List Bool) (lengths : ∀ p, (raw p).length = SharedRows.reserved blocks K h decl p)
    (dataCount : (D.directory pp lp).length = g.dataCount)
    (guess : Fin (R+1) → ℕ → Bool) {fixed : Block (R+1)} {header : Fin L.header → Bool}
    {high : Fin (R+1) → Fin (R+1) → ℕ → Bool}
    (checks : Checks L.three L.width fixed header high (f.table.recordPayload f.row
      (G.assignedRows guess D pp lp (fun i => assignedShared g raw i.val))) (L.exteriorEquiv ext))
    (streams : ∀ u, (H u).history.val.1.flatMap TeamRAM.Event.choices =
      tableChoiceBits (H u).rows (H u).team (assignedShared g raw) (H u).count) :
    f.receivedRows g group = raw := by
  funext p
  let u := group p.val.1
  let z := group p.val.2
  let a := p.val.1.val
  let b := p.val.2.val
  let i := sharedIndex g p
  have ab : a < b := p.property
  have bg : b < g.groups := frame.groups ▸ p.val.2.isLt
  have idx : i < f.table.count := writer.count ▸ g.index_lt ab bg
  obtain ⟨first,second,len,_,_⟩ := writer.declaredRows frame p
  apply List.ext_getElem (len.trans (lengths p).symm)
  intro j hj hraw
  have inside : j < (f.row i).width := by simpa only [ReturnedDelivery.receivedRows,receivedWord_length,i,sharedIndex] using hj
  apply (receivedWord_at (H u).history.val.2.2 (g.view a b) (f.row i).width j hj).trans
  have chosen := assignedShared_at g raw p j hraw
  by_cases eq : u = z
  · have ends : (f.row i).second = u.val := second.trans (congrArg Fin.val eq.symm)
    have digit := writer.local_digit u ab bg first ends inside
    obtain ⟨tag,ha,hb,hw,_,_⟩ := shared_info f g u (writer.emitted u) (writer.fitted u) writer.records writer.count ab bg
    let row := (H u).rows i
    have team : (H u).team = row.teamA := Fin.ext ((f.bank u).team.trans (ha.trans first).symm)
    have same : row.teamA = row.teamB := Fin.ext ((ha.trans first).trans (hb.trans ends).symm)
    have mode : row.selected (H u).team = some (some .sharedHere) := by
      change row.kind = 0 at tag
      rw [team]
      simp [Range.selected,Range.bank,decision,Decision.role,tag,same]
    exact digit.trans ((TeamHistory.local_bit_of_choices (H u) _ (streams u) ((f.fullCount u).symm ▸ idx) mode
      (hw.symm ▸ inside)).trans chosen)
  · obtain ⟨p',other,ordinal,digit⟩ := writer.remote_digit u z eq ab bg first second inside
    let pay := f.table.recordPayload (N := R+1) f.row
      (G.assignedRows guess D pp lp (fun k => assignedShared g raw k.val))
    have rowVal := (congrArg (fun k => pay (min u p'.1) (max u p'.1) k) ordinal).trans
      ((congrArg (fun peer => pay (min u peer) (max u peer) (f.table.ordinal f.row i+j)) other).trans
        (f.table.recordPayload_eq f.row _ u z eq ⟨i,idx⟩ first second j inside))
    have assigned := (checks.hop_payload u _ p').trans rowVal
    have shared : ¬i < (D.directory pp lp).length := by
      rw [dataCount]
      dsimp only [i,sharedIndex,SharedRows.Layout.rowIndex]
      omega
    change _ = G.assignedRows guess D pp lp (fun k => assignedShared g raw k.val) ⟨i,idx⟩ j at assigned
    rw [Wiring.assignedRows,dite_eq_right shared] at assigned
    exact digit.trans (assigned.trans chosen)

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterDeliveredStart
section
/-! # Carrying the returned transmission words through the actual cube installation

The signed input stage installs the fixed cube tables before scanning its owned
groups. Both directed endpoint views survive those writes when the table arena
starts after the last pair buffer. The conclusion holds for the memory of every
returning native execution, so it can be used when reading a passing history.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter DiagonalTallyPacketEmit



variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {a q blocks K h b s : ℕ}

/-- The actual return of the table installer leaves the input words below the
fresh pointer unchanged, including every ordered pair buffer and the extended frame. -/
theorem TeamHistory.install_before (hist : TeamHistory w) (frame : Frame)
    (idBase : ℕ) (id : TableEntry a b h K s → ℕ)
    (fit : CubeConstants.Fits frame w (readings hist.pub 0) idBase id)
    (fields : CubeConstants.Fields frame (readings hist.pub 0) idBase (readings hist.history.val.2.2))
    {es out mem} (run : Runs hist.pub hist.macros (CubeConstants.install id)
      hist.history.val.2.1 hist.history.val.2.2 es out mem) (j : ℕ) (below : j < frame.zeroAddr) :
    mem j = hist.history.val.2.2 j := by
  have ht := CubeConstants.install_run hist.pub hist.macros hist.history.val.2.1 hist.history.val.2.2 frame idBase id fit fields
  have hit := (ht.asTest (OAI.Computability.BorderVNP.RoutingISA.LocalRow.detOfUnsigned _ (CubeConstants.install_unsigned id).1)).sound run
  have eq := congrFun hit.2 j
  exact Fin.ext (eq.trans (CubeConstants.image_before frame idBase id _ fit j below))

/-- The actual signed input installer returns, for the same registers and RAM as
the completed transmission. Its exact slot bound carries through to all protected reads. -/
theorem TeamHistory.install_for_scan (hist : TeamHistory w) (frame : Frame) (idBase : ℕ)
    (id : TableEntry a b h K s → ℕ)
    (fit : CubeConstants.Fits frame w (readings hist.pub 0) idBase id)
    (fields : CubeConstants.Fields frame (readings hist.pub 0) idBase (readings hist.history.val.2.2)) :
    BoundedRun hist.pub hist.macros (CubeConstants.install id) hist.history.val.2.1 hist.history.val.2.2
      (CubeConstants.install id).slots (fun z => z.mem = CubeConstants.image frame idBase id (readings hist.history.val.2.2) ∧
        ∀ j < frame.zeroAddr, z.mem j = readings hist.history.val.2.2 j) :=
  (CubeConstants.install_run hist.pub hist.macros hist.history.val.2.1 hist.history.val.2.2 frame idBase id fit fields).mono
    le_rfl (fun _ eq => ⟨eq,fun j hj => (congrFun eq j).trans (CubeConstants.image_before frame idBase id _ fit j hj)⟩)

variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
  {src : Fin (R+1) → ℕ → ℕ} {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)} {anchor : Fin (R+1)}

/-- For any owned strict row, the scanner starts with the real decoded selector and
crossing words at the two correct pointers in the returned memory of the fixed-table installer. -/
theorem SharedWriters.scanner_streams (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) blocks K h decl group)
    (select : Packet a q blocks → Selector a K h) (pass : passesLengths b s select decl)
    (supply : (p : Packet a q blocks) → (e : Cube.Edge (a+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool)
    (single : SingleSlot a q blocks (h*b) → Bool)
    (emits : sharedWords decl ⟨⟨select,pass⟩,fun _ => rowCrossValue supply single⟩ = f.receivedRows g group)
    (p : Symbols q) (high : Bool) (frame : Frame) (idBase : ℕ) (id : TableEntry a b h K s → ℕ)
    (arena : g.banks+g.stride*g.groups^2 ≤ frame.zeroAddr) :
    let team := if high then group p.val.2 else group p.val.1
    let base := if high then g.view p.val.2 p.val.1 else g.view p.val.1 p.val.2
    let hist := H team
    let sel := commonSelectors select decl.1 p
    CubeConstants.Fits frame w (readings hist.pub 0) idBase id →
      CubeConstants.Fields frame (readings hist.pub 0) idBase (readings hist.history.val.2.2) →
      ∀ {es out mem}, Runs hist.pub hist.macros (CubeConstants.install id)
        hist.history.val.2.1 hist.history.val.2.2 es out mem →
        Resident (pairRegion g) mem base sel ∧
        Resident (pairRegion g) mem (base+sel.length) (commonCrossings b decl.1 p select supply single) := by
  intro team base hist sel fit fields es out mem run
  obtain ⟨prefixWords,suffixWords⟩ := writer.physical_streams symbols select pass supply single emits p high
  have preserved (j : ℕ) (hj : j ∈ pairRegion g) : mem j = hist.history.val.2.2 j :=
    TeamHistory.install_before hist frame idBase id fit fields run j (hj.2.trans_le arena)
  exact ⟨prefixWords.congr preserved,suffixWords.congr preserved⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterScheduledDeclaration
section
/-! # Reading the physical shared writer's declaration after the native owner schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase RoutingISA RoutingISA.CubeLengths BorderVNP.Cube BorderVNP.Cube.Physical

variable {n blocks b h K s : ℕ} {g : SharedRows.Layout} {l : GroupWeights.Layout} {teams : TeamNative.Layout}
variable {before mem : ℕ → ℕ} {decl : LengthDeclaration n l.groups}

/-- The native weight/owner schedule preserves every word of the earlier declared
row table. Its stored group-owner words and the physical selector width give the
input frame read by the common shared-interval writer. -/
theorem SymbolFrame.of_nativeDeclaration (result : GroupWeights.ScheduleResult l teams before mem)
    (rows : StoredRows before g.lengths decl.2) (groups : g.groups = l.groups)
    (axes : g.axes = n+1) (axis : g.axis = decl.1.val)
    (selectors : g.selectors = 2*blocks*(l.groups.choose 2)^n *
      VPVNP.MotifWidths.selectorBits K (Fintype.card (Cube.Edge (n+1))) h)
    (aligned : g.owners = teams.owners)
    (room : g.lengths+l.groups*l.groups*(n+1) ≤ min l.weights (min teams.totals teams.owners)) :
    SymbolFrame g mem blocks K h decl (fun x => TeamNative.owner teams.r (l.weight before) x.val) := by
  apply SymbolFrame.of_schedule result _ aligned
  refine ⟨groups,axes,axis,?_,selectors⟩
  intro x y j
  let k := (entryOrder l.groups (n+1) ((x,y),j)).val
  have bound : k < l.groups*l.groups*(n+1) := (entryOrder l.groups (n+1) ((x,y),j)).isLt
  have fresh : g.lengths+k < min l.weights (min teams.totals teams.owners) := (Nat.add_lt_add_left bound _).trans_le room
  have ht : g.lengths+k < min teams.totals teams.owners := fresh.trans_le (min_le_right ..)
  have lw := fresh.trans_le (min_le_left ..)
  have tw := ht.trans_le (min_le_left ..)
  have ow := ht.trans_le (min_le_right ..)
  exact (result.other (g.lengths+k) (fun _ _ => by omega) (fun _ => by omega) (fun _ _ => by omega)).trans (rows x y j)

/-- On a genuine passing declaration the frame for these same physical shared
writers uses the tuple-dependent greedy owners of the manuscript's weighted groups. -/
theorem SymbolFrame.of_nativeGroupImage {A : Type*} [Fintype A]
    (result : GroupWeights.ScheduleResult l teams before mem)
    (select : Packet n l.groups blocks → Selector n K h) (pass : passesLengths b s select decl)
    (label : Fin l.cells → Label (n+1) l.groups) (recv : A → Fin l.cells) (dataWidth : A → ℕ)
    (image : GroupWeights.PhysicalImage l before blocks b K h decl label recv dataWidth)
    (groups : g.groups = l.groups) (axes : g.axes = l.axes) (axis : g.axis = l.axis)
    (selectors : g.selectors = l.selectors) (lengths : g.lengths = l.rows) (aligned : g.owners = teams.owners)
    (room : g.lengths+l.groups*l.groups*(n+1) ≤ min l.weights (min teams.totals teams.owners)) :
    SymbolFrame g mem blocks K h decl (greedyOwner teams.r b s label recv dataWidth select) := by
  have fields := SymbolFrame.of_nativeDeclaration result (lengths ▸ image.rows) groups
    (axes.trans image.axes) (axis.trans image.axis) (selectors.trans image.selectors) aligned room
  exact SymbolFrame.of_greedy result select pass label recv dataWidth image fields.toDeclarationFields aligned

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteWrittenRecords
section
/-! # The common routing table produced by the data and shared-row writers

The prefix consists of the populated delivery demands in directory order. The
suffix consists of the strictly increasing pairs of grouping symbols, in the
same triangular order as the native writer. The four scheduling columns are
independent of a team's local source and destination addresses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RouteRecords

open Physical RoutingISA RoutingISA.Transmission TeamContraction VPVNP.BurstRAM
open Packing.Directory (Row)

variable {q a R : ℕ}

/-- Rank by increasing upper endpoint and then lower endpoint, as in the physical suffix. -/
def rank (p : Symbols q) : Fin (q.choose 2) :=
  ⟨p.val.2.val.choose 2+p.val.1.val,by
    have next := Nat.choose_le_choose 2 p.val.2.isLt
    rw [SharedRows.choose_succ_two] at next
    have lt : p.val.1.val < p.val.2.val := p.property
    omega⟩

theorem rank_injective : Function.Injective (rank (q := q)) := by
  intro p r h
  have eqn : p.val.2.val.choose 2+p.val.1.val = r.val.2.val.choose 2+r.val.1.val := congrArg Fin.val h
  have hp : p.val.1.val < p.val.2.val := p.property
  have hr : r.val.1.val < r.val.2.val := r.property
  have right : p.val.2.val = r.val.2.val := by
    rcases lt_trichotomy p.val.2.val r.val.2.val with hl|he|hg
    · have next := Nat.choose_le_choose 2 hl
      rw [SharedRows.choose_succ_two] at next
      omega
    · exact he
    · have next := Nat.choose_le_choose 2 hg
      rw [SharedRows.choose_succ_two] at next
      omega
  rw [right] at eqn
  exact Subtype.ext (Prod.ext (Fin.ext (Nat.add_left_cancel eqn)) (Fin.ext right))

/-- Public ordinals of the two consecutive types of records. -/
noncomputable def ordinal (dataCount q : ℕ) :
    Fin dataCount ⊕ Symbols q ≃ Fin (dataCount+q.choose 2) :=
  let pairs := Equiv.ofBijective (rank (q := q)) ((Fintype.bijective_iff_injective_and_card _).2
    ⟨rank_injective,(Owned.card_symbols q).trans (Fintype.card_fin _).symm⟩)
  ((Equiv.refl _).sumCongr pairs).trans finSumFinEquiv

/-- Genuine data records retain the compact directory order. -/
theorem ordinal_data (count : ℕ) (i : Fin count) : (ordinal count q (.inl i)).val = i.val := rfl

/-- The shared ordinal is exactly the addressable triangular rank after the data prefix. -/
theorem ordinal_shared (count : ℕ) (p : Symbols q) :
    (ordinal count q (.inr p)).val = count+p.val.2.val.choose 2+p.val.1.val := by
  change count+(p.val.2.val.choose 2+p.val.1.val) = _
  omega

/-- The four common scheduling columns of one populated data row. -/
def dataRow (owner : ℕ → Fin (R+1)) (r : Row) : TableRow := ⟨1,r.team,(owner r.cell).val,r.width⟩

/-- A real shared row has the two greedy group owners and the full reserved length. -/
def sharedRow (blocks K h : ℕ) (D : LengthDeclaration a q) (group : Fin q → Fin (R+1)) (p : Symbols q) :
    TableRow := ⟨0,(group p.val.1).val,(group p.val.2).val,SharedRows.reserved blocks K h D p⟩

/-- Common semantic table at every physical team; ordinals beyond the published count are unused. -/
noncomputable def combinedRow (data : List Row) (owner : ℕ → Fin (R+1)) (blocks K h : ℕ)
    (D : LengthDeclaration a q) (group : Fin q → Fin (R+1)) (i : ℕ) : TableRow :=
  if hi : i < data.length+q.choose 2 then
    ((ordinal data.length q).symm ⟨i,hi⟩).elim (fun k => dataRow owner data[k.val]) (sharedRow blocks K h D group)
  else ⟨0,0,0,0⟩

variable (data : List Row) (owner : ℕ → Fin (R+1)) (blocks K h : ℕ)
variable (D : LengthDeclaration a q) (group : Fin q → Fin (R+1))

theorem atOrdinal (e : Fin data.length ⊕ Symbols q) :
    combinedRow data owner blocks K h D group (ordinal data.length q e).val =
      e.elim (fun i => dataRow owner data[i.val]) (sharedRow blocks K h D group) := by
  simp only [combinedRow,dite_eq_left (ordinal data.length q e).isLt,Fin.eta,Equiv.symm_apply_apply]

/-- At a populated prefix position the semantic table reads its actual data row. -/
theorem data_at (i : Fin data.length) :
    combinedRow data owner blocks K h D group i.val = dataRow owner data[i.val] :=
  atOrdinal data owner blocks K h D group (.inl i)

/-- At a native shared suffix position the semantic table reads exactly that symbol pair. -/
theorem shared_at (g : SharedRows.Layout) (count : g.dataCount = data.length) (p : Symbols q) :
    combinedRow data owner blocks K h D group (g.rowIndex p.val.1 p.val.2) = sharedRow blocks K h D group p := by
  rw [SharedRows.Layout.rowIndex,count,← ordinal_shared data.length p]
  exact atOrdinal data owner blocks K h D group (.inr p)

/-- The native scheduler's total width consists exactly of the populated data
widths and one reserved list per strict symbol pair, including co-owned rows. -/
theorem sum_width :
    (∑ i ∈ Finset.range (data.length+q.choose 2), (combinedRow data owner blocks K h D group i).width) =
      (∑ i : Fin data.length, data[i.val].width) + ∑ p : Symbols q, SharedRows.reserved blocks K h D p := by
  let f (e : Fin data.length ⊕ Symbols q) :=
    (e.elim (fun i => dataRow owner data[i.val]) (sharedRow blocks K h D group)).width
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ e, f e := ((ordinal data.length q).sum_comp _).symm.trans
      (Finset.sum_congr rfl fun e _ => congrArg TableRow.width (atOrdinal data owner blocks K h D group e))
    _ = _ := Fintype.sum_sum_type f

/-- The complete post-state of the data writer and appended shared writer has all
four common scheduler columns, including their exact physical widths. -/
theorem recordsMatch_of_writers {w : ℕ} (tab : TableLayout) (g : SharedRows.Layout) (emit : DataWriter.Layout)
    (pub : Arg → Word w) (m : Memory w) (before : ℕ → ℕ)
    (shared : g.Emitted (readings (DataWriter.publish emit pub m)) before)
    (frame : SymbolFrame g (readings (DataWriter.publish emit pub m)) blocks K h D group)
    (frameBase : g.frame = (pub 0).val) (output : g.records = emit.output) (sched : tab.records = emit.output)
    (count : g.dataCount = emit.count) (dataCount : data.length = emit.count)
    (total : tab.count = g.dataCount+g.groups.choose 2)
    (sep : (pub 0).val+13 < emit.output ∨ emit.output+emit.count*7 ≤ (pub 0).val+13)
    (raw : ∀ i : Fin data.length, DataWriter.demandAt (readings m) (emit.input+i.val*7) = data[i.val])
    (fitted : ∀ i : Fin data.length, ∀ x ∈ DataWriter.record emit (readings m) data[i.val], x < 2^w)
    (owners : ∀ i : Fin data.length, readings m (emit.owners+data[i.val].cell*2) = (owner data[i.val].cell).val) :
    tab.recordsMatch (combinedRow data owner blocks K h D group) before := by
  have gCount := count.trans dataCount.symm
  have size : tab.count = data.length+q.choose 2 := by rw [total,gCount,frame.groups]
  intro k hk
  let ord : Fin (data.length+q.choose 2) := ⟨k,size ▸ hk⟩
  obtain ⟨key,keyEq⟩ := (ordinal data.length q).surjective ord
  have ind : (ordinal data.length q key).val = k := congrArg Fin.val keyEq
  cases key with
  | inl i =>
    change i.val = k at ind
    subst k
    rw [data_at]
    have field (j : Fin 7) := DataWriter.retained_record emit pub m shared frameBase output count sep
      (dataCount ▸ i.isLt) (raw i) (fitted i) j
    simp only [sched,Nat.mul_comm 7 i.val,Nat.add_comm (i.val*7) emit.output]
    refine ⟨?_,?_,?_,?_⟩
    · simpa [DataWriter.record,dataRow] using field 0
    · exact field 1
    · exact (field 2).trans (owners i)
    · exact field 3
  | inr p =>
    have ki : g.rowIndex p.val.1 p.val.2 = k := by rw [SharedRows.Layout.rowIndex,gCount,← ordinal_shared]; exact ind
    rw [← ki]
    rw [shared_at data owner blocks K h D group g gCount p]
    have field (j : Fin 7) := shared.rows p.val.2.val (frame.groups ▸ p.val.2.isLt) p.val.1.val p.property j
    have addr : 7*g.rowIndex p.val.1 p.val.2+tab.records = g.address (g.rowIndex p.val.1 p.val.2) := by
      rw [SharedRows.Layout.address,sched,output,Nat.add_comm]
    simp only [addr]
    refine ⟨?_,?_,?_,?_⟩
    · simpa [SharedRows.Layout.row,sharedRow] using field 0
    · exact (field 1).trans (frame.owners p.val.1)
    · exact (field 2).trans (frame.owners p.val.2)
    · exact (field 3).trans (frame.toDeclarationFields.width p)

/-- Valid source teams and the bound on the two physical volume sums furnish the
native scheduler's full `RowsFit` property. -/
theorem rowsFit {w : ℕ} (tab : TableLayout) (total : tab.count = data.length+q.choose 2)
    (teams : R+1 = tab.teams) (senders : ∀ i : Fin data.length, data[i.val].team < R+1)
    (room : (∑ i : Fin data.length, data[i.val].width) + (∑ p : Symbols q, SharedRows.reserved blocks K h D p) < 2^w) :
    tab.RowsFit w (combinedRow data owner blocks K h D group) := by
  constructor
  · intro k hk
    obtain ⟨key,keyEq⟩ := (ordinal data.length q).surjective (⟨k,total ▸ hk⟩ : Fin (data.length+q.choose 2))
    have hv : (ordinal data.length q key).val = k := congrArg Fin.val keyEq
    rw [← hv,atOrdinal]
    cases key with
    | inl i => exact ⟨by change 1 < 2; decide,teams ▸ senders i,teams ▸ (owner data[i.val].cell).isLt⟩
    | inr p => exact ⟨by change 0 < 2; decide,teams ▸ (group p.val.1).isLt,teams ▸ (group p.val.2).isLt⟩
  · rwa [total,sum_width]

end Cube.RouteRecords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteWrittenVolume
section
/-! # Bounds for the physical routing table

Every populated demand originates on one of the actual teams. The budget check
bounds the sum of the physical widths of those demands and of the strict shared
lists because the histogram counts each demand once and each shared list twice.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RouteRecords

open Physical GroupWeights RoutingISA RoutingISA.Transmission TeamContraction Packing.Directory

/-- A populated private row comes from an occupied block of the reserved processor tails.
A live row comes from the enumerated team in its candidate index. -/
theorem populated_sender (d : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (processors : 0 < d.processors) (fields : 0 < d.fields)
    (storage : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2))
    (r : Row) (populated : r ∈ d.directory pp lp) : r.team < d.teams := by
  obtain ⟨i,hi,rfl,pos⟩ := (d.mem_directory_iff pp lp r).mp populated
  by_cases branch : i < 2*d.entries
  · simp only [Packing.Directory.Layout.row,ite_eq_left branch] at pos ⊢
    let start := (i/2)*d.description
    let proc := start/(d.literal/2)+i%2
    let part := slice start d.description (d.literal/2) (i%2)
    change 0 < part.2 at pos
    have bit := (mem_slice_iff start d.description (d.literal/2) (i%2) part.1).mp
      (show part.1 ≤ part.1 ∧ part.1 < part.1+part.2 by omega)
    have entry : i/2 < d.entries := (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr (by omega)
    have high : start+d.description ≤ d.entries*d.description := by
      rw [show start+d.description = (i/2+1)*d.description by simp [start,Nat.add_mul]]
      exact Nat.mul_le_mul_right _ entry
    have lt : proc*(d.literal/2) < d.teams*d.processors*(d.literal/2) :=
      lt_of_le_of_lt bit.2.2.1 (lt_of_lt_of_le bit.2.1 (high.trans storage))
    exact (Nat.div_lt_iff_lt_mul processors).mpr (Nat.lt_of_mul_lt_mul_right lt)
  · simp only [Packing.Directory.Layout.row,ite_eq_right branch,Packing.Directory.Layout.liveRow] at ⊢
    apply (Nat.div_lt_iff_lt_mul processors).mpr
    apply (Nat.div_lt_iff_lt_mul fields).mpr
    apply (Nat.div_lt_iff_lt_mul (Nat.zero_lt_succ (d.literal/d.block+1))).mpr
    change i < 2*d.entries + d.teams*d.processors*d.fields*(d.literal/d.block+2) at hi
    change i-2*d.entries < d.teams*d.processors*d.fields*(d.literal/d.block+2)
    omega

/-- The aggregate group histogram dominates the scheduler's unscaled sum of widths.
This remains true for shared lists whose two symbol owners are the same team. -/
theorem widths_le_weights {A : Type*} [Fintype A] {l : GroupWeights.Layout} {mem : ℕ → ℕ}
    {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups} {label : Fin l.cells → Label (n+1) l.groups}
    {recv : A → Fin l.cells} {width : A → ℕ} (image : PhysicalImage l mem blocks b K h D label recv width) :
    (∑ i, width i) + (∑ p, SharedRows.reserved blocks K h D p) ≤
      ∑ i ∈ Finset.range l.groups, l.weight mem i := by
  rw [← Fin.sum_univ_eq_sum_range]
  have hist := Finset.sum_le_sum (s := Finset.univ) (f := fun s : Fin l.groups =>
    SharedRows.incident blocks K h D s + SharedRows.dataAt (label ∘ recv) width D.1 s)
    (g := fun s => l.weight mem s.val) (fun s _ => by
      rw [image.weight_eq_groupWords s,SharedRows.groupWords,dite_eq_left s.isLt,TeamNative.scaledWeight]
      simp only [Fin.eta]
      omega)
  rw [Finset.sum_add_distrib,SharedRows.sum_incident,SharedRows.sum_dataAt] at hist
  omega

/-- The native aggregate guard provides word room for the scheduler's exact
width sum at the returned team schedule. -/
theorem widths_fit_of_guard {A : Type*} [Fintype A] {l : GroupWeights.Layout} {t : TeamNative.Layout}
    {orig mem : ℕ → ℕ} {n blocks b K h w X : ℕ} {D : LengthDeclaration n l.groups}
    {label : Fin l.cells → Label (n+1) l.groups} {recv : A → Fin l.cells} {width : A → ℕ}
    (image : PhysicalImage l orig blocks b K h D label recv width)
    (schedule : ScheduleResult l t orig mem) (guard : (TeamBudget.Layout.mk (t.r+1) X t.totals).Passes mem)
    (room : (TeamBudget.Layout.mk (t.r+1) X t.totals).totalLimit < 2^w) :
    (∑ i, width i) + (∑ p, SharedRows.reserved blocks K h D p) < 2^w :=
  lt_of_le_of_lt ((widths_le_weights image).trans ((schedule.passes_iff X).mp guard).2) room

/-- The allocated word envelope for the native budget test includes its aggregate cap. -/
theorem budgetLimit_fit {budget : TeamBudget.Layout} {frame w : ℕ} (fit : budget.Fits frame w) :
    budget.totalLimit < 2^w :=
  lt_of_le_of_lt (Nat.div_le_self _ _) fit.allScaled

/-- Match the width sum of the semantic prefix to the physical group inventory,
at the actual published seven-word demand directory. -/
theorem published_width_sum {w : ℕ} (dir : LabelIndex.Layout) (m : VPVNP.BurstRAM.Memory w)
    (data : List Row) (head : ℕ) (count : dir.deliveryCount = data.length)
    (before : head+9 < dir.deliveries)
    (fits : ∀ i : Fin data.length, ∀ a ∈ data[i.val].words, a < 2^w) :
    (∑ i : Fin data.length, data[i.val].width) = ∑ j : Fin dir.deliveryCount,
      (LabelIndex.deliveryAt dir (readings (ISA.publish m head dir.deliveries data)) j.val).2 := by
  rw [Packing.CableTriples.published_deliveryWidth_eq dir m data head count before fits]
  conv_rhs => rw [← List.ofFn_get data,List.map_ofFn,List.sum_ofFn]
  rfl

/-- A genuine populated directory and checked physical group histogram furnish all
label and aggregate bounds consumed by the native router. -/
theorem rowsFit_of_schedule {l : GroupWeights.Layout} {t : TeamNative.Layout} {orig mem : ℕ → ℕ}
    {n blocks b K h w X : ℕ} {D : LengthDeclaration n l.groups}
    (d : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (processors : 0 < d.processors) (fields : 0 < d.fields)
    (storage : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2))
    (owners : ℕ → Fin (t.r+1)) (group : Fin l.groups → Fin (t.r+1))
    {A : Type*} [Fintype A] {label : Fin l.cells → Label (n+1) l.groups}
    {recv : A → Fin l.cells} {width : A → ℕ}
    (image : PhysicalImage l orig blocks b K h D label recv width)
    (schedule : ScheduleResult l t orig mem) (guard : (TeamBudget.Layout.mk (t.r+1) X t.totals).Passes mem)
    (room : (TeamBudget.Layout.mk (t.r+1) X t.totals).totalLimit < 2^w)
    (volume : (∑ i : Fin (d.directory pp lp).length, (d.directory pp lp)[i.val].width) = ∑ a, width a)
    (tab : TableLayout) (count : tab.count = (d.directory pp lp).length+l.groups.choose 2)
    (teams : t.r+1 = tab.teams) (sources : d.teams = t.r+1) :
    tab.RowsFit w (combinedRow (d.directory pp lp) owners blocks K h D group) := by
  apply rowsFit _ _ _ _ _ _ _ tab count teams
  · intro i
    rw [← sources]
    exact populated_sender d pp lp processors fields storage _ (List.getElem_mem i.isLt)
  · rw [volume]
    exact widths_fit_of_guard image schedule guard room

end Cube.RouteRecords

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0368x2
section


-- SOURCE OAI.Computability.BorderVNP.CubeRouteIncidentSum
section
/-! # The exterior width charged to one native team by the compact routing table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RouteRecords

open Physical RoutingISA Finset
open Packing.Directory (Row)


variable {q a R : ℕ}

set_option maxHeartbeats 900000 in
/-- The actual compact ordinal charges each remote row to this team only if it
sends or receives that row. The outgoing data charge is taken in physical
directory order; shared and incoming charges are collected over its owned groups. -/
theorem incident_le (data : List Row) (owner : ℕ → Fin (R+1)) (blocks K h : ℕ)
    (D : LengthDeclaration a q) (group : Fin q → Fin (R+1)) (recvGroup : Fin data.length → Fin q)
    (matchOwner : ∀ i : Fin data.length, owner data[i.val].cell = group (recvGroup i))
    (team : Fin (R+1)) :
    (∑ i : Fin (data.length+q.choose 2), (combinedRow data owner blocks K h D group i.val).exteriorWidth team.val) ≤
      (data.map (fun r => if r.team = team.val then r.width else 0)).sum +
        ∑ x : Fin q, if group x = team then SharedRows.incident blocks K h D x +
          (∑ i : Fin data.length, if recvGroup i = x then data[i.val].width else 0) else 0 := by
  let sent (i : Fin data.length) := if data[i.val].team = team.val then data[i.val].width else 0
  let recv (x : Fin q) (i : Fin data.length) := if group x = team then
    if recvGroup i = x then data[i.val].width else 0 else 0
  let shared (x : Fin q) (p : Symbols q) := if group x = team then
    if x = p.val.1 ∨ x = p.val.2 then SharedRows.reserved blocks K h D p else 0 else 0
  have sends : (data.map (fun r => if r.team = team.val then r.width else 0)).sum = ∑ i, sent i := by
    conv_lhs => rw [← List.ofFn_get data,List.map_ofFn,List.sum_ofFn]
    rfl
  have chargeData (i : Fin data.length) : (dataRow owner data[i.val]).exteriorWidth team.val ≤ sent i+∑ x, recv x i := by
    have credit : (∑ x : Fin q, recv x i) = if group (recvGroup i) = team then data[i.val].width else 0 := by
      rw [sum_eq_single (recvGroup i)]
      · simp [recv]
      · intro x _ ne
        simp [recv,Ne.symm ne]
      · simp
    rw [credit]
    by_cases sender : data[i.val].team = team.val <;> by_cases receiver : group (recvGroup i) = team
    all_goals simp [dataRow,TableRow.exteriorWidth,sent,matchOwner,sender,receiver,Fin.val_inj]
    split_ifs <;> omega
  have chargeShared (p : Symbols q) : (sharedRow blocks K h D group p).exteriorWidth team.val ≤ ∑ x, shared x p := by
    unfold TableRow.exteriorWidth
    split
    next test =>
      have hit : group p.val.1 = team ∨ group p.val.2 = team := by simpa [sharedRow,Fin.val_inj] using test.2
      rcases hit with left | right
      · calc
          _ = shared p.val.1 p := by simp [sharedRow,shared,left]
          _ ≤ ∑ x, shared x p := single_le_sum (f := fun x => shared x p) (fun _ _ => Nat.zero_le _) (mem_univ _)
      · calc
          _ = shared p.val.2 p := by simp [sharedRow,shared,right]
          _ ≤ ∑ x, shared x p := single_le_sum (f := fun x => shared x p) (fun _ _ => Nat.zero_le _) (mem_univ _)
    · exact Nat.zero_le _
  let f (e : Fin data.length ⊕ Symbols q) :=
    (e.elim (fun i => dataRow owner data[i.val]) (sharedRow blocks K h D group)).exteriorWidth team.val
  calc
    _ = ∑ e, f e := ((ordinal data.length q).sum_comp _).symm.trans
      (sum_congr rfl fun e _ => congrArg (fun r : TableRow => r.exteriorWidth team.val) (atOrdinal ..))
    _ = (∑ i, (dataRow owner data[i.val]).exteriorWidth team.val) +
        ∑ p, (sharedRow blocks K h D group p).exteriorWidth team.val := Fintype.sum_sum_type f
    _ ≤ (∑ i, (sent i+(∑ x, recv x i))) + ∑ p, ∑ x, shared x p :=
      Nat.add_le_add (sum_le_sum fun i _ => chargeData i) (sum_le_sum fun p _ => chargeShared p)
    _ = (∑ i, sent i) + ∑ x, ((∑ p, shared x p) + ∑ i, recv x i) := by
      rw [sum_add_distrib,sum_comm (f := fun i x => recv x i),sum_comm (f := fun p x => shared x p),sum_add_distrib]
      omega
    _ = _ := by
      rw [sends]
      congr 1
      apply sum_congr rfl
      intro x _
      by_cases hit : group x = team <;> simp [shared,recv,SharedRows.incident,hit]

end Cube.RouteRecords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteIncidentCapacity
section
/-! # The physical two-hop link capacity at the signed evaluator's routing seam -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RouteRecords

open Physical RoutingISA Finset Filter VPVNP.BurstRAM

variable {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig assigned : ℕ → ℕ}
variable {a blocks b K h : ℕ} {decl : LengthDeclaration a l.groups}
variable {A : Type*} [Fintype A] {label : Fin l.cells → Label (a+1) l.groups} {recv : A → Fin l.cells} {width : A → ℕ}

/-- At any team the real data and shared table has at most its outgoing literal
allocation plus one checked load of incident shared and incoming bits. -/
theorem table_exterior_le (sched : GroupWeights.ScheduleResult l teams orig assigned)
    (image : GroupWeights.PhysicalImage l orig blocks b K h decl label recv width)
    (dir : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (order : Fin (dir.directory pp lp).length ≃ A)
    (sizes : ∀ j : Fin (dir.directory pp lp).length, (dir.directory pp lp)[j.val].width = width (order j))
    (owner : ℕ → Fin (teams.r+1)) (group : Fin l.groups → Fin (teams.r+1))
    (cells : ∀ j : Fin (dir.directory pp lp).length, owner (dir.directory pp lp)[j.val].cell = group (label (recv (order j)) decl.1))
    (owners : ∀ x : Fin l.groups, assigned (teams.owners+x.val) = (group x).val)
    (procs : 0 < dir.processors) (fields : 0 < dir.fields) (block : 0 < dir.block)
    (X : ℕ) (team : Fin (teams.r+1)) (cap : TeamNative.unscale (assigned (teams.totals+team.val)) ≤ (X:ℚ)/256) :
    let data := dir.directory pp lp
    (∑ i ∈ range (data.length+l.groups.choose 2),
      (combinedRow data owner blocks K h decl group i).exteriorWidth team.val) ≤
      (dir.fields+1)*(dir.processors*dir.literal)+X/256 := by
  intro data
  rw [← Fin.sum_univ_eq_sum_range]
  have bound := incident_le data owner blocks K h decl group (fun j => label (recv (order j)) decl.1) cells team
  apply bound.trans
  apply Nat.add_le_add (dir.populated_outgoing pp lp team.val procs fields block)
  simp_rw [incoming_compact data order label recv width sizes decl.1]
  exact charge_le_teamLimit sched image group owners team X cap

/-- The successful native budget check, the literal source layout and the
rounded link scale furnish the capacity required by every physical scheduler
pair, using the actual published data and strict-row table. -/
theorem capacity_of_budget_return {α ξ : ℝ} {n w : ℕ}
    (calibrated : FitsLinksAt α ξ n) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (regs : Bank w) (m : Memory w) (sched : GroupWeights.ScheduleResult l teams orig (readings m))
    (image : GroupWeights.PhysicalImage l orig blocks b K h decl label recv width)
    (dir : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (order : Fin (dir.directory pp lp).length ≃ A)
    (sizes : ∀ j : Fin (dir.directory pp lp).length, (dir.directory pp lp)[j.val].width = width (order j))
    (owner : ℕ → Fin (teams.r+1)) (group : Fin l.groups → Fin (teams.r+1))
    (cells : ∀ j : Fin (dir.directory pp lp).length, owner (dir.directory pp lp)[j.val].cell = group (label (recv (order j)) decl.1))
    (owners : ∀ x : Fin l.groups, readings m (teams.owners+x.val) = (group x).val)
    (tab : TableLayout) (total : tab.count = (dir.directory pp lp).length+l.groups.choose 2)
    (teamCount : teams.r+1 = tab.teams) (hR : 2 < tab.teams) (f : BroadcastFrame)
    (procs : 0 < dir.processors) (fields : 0 < dir.fields) (fields_le : dir.fields ≤ 2) (block : 0 < dir.block)
    (proc_eq : dir.processors = f.processors) (literal : dir.literal ≤ TeamScales.literal α n)
    (teamRoom : (tab.teams : ℝ) ≤ (n:ℝ)^(2*α)) (headerRoom : (f.header : ℝ) ≤ f.processors*(n:ℝ)^(24/25:ℝ))
    (link : f.link = TeamScales.link ξ tab.teams n) :
    let X := TeamScales.exterior ξ f.processors n
    let budget : TeamBudget.Layout := ⟨teams.r+1,X,teams.totals⟩
    let rows := combinedRow (dir.directory pp lp) owner blocks K h decl group
    tab.RowsFit w rows → budget.Fields (readings pub 0) (readings m) → budget.Fits (readings pub 0) w →
    ∀ {es t mt}, Runs pub mac TeamBudget.check regs m es t mt →
      ∀ u v, f.header + Routing.legLoad hR (tab.widthMatrix rows) u v +
        Routing.legLoad hR (tab.widthMatrix rows) v u ≤ f.capacity := by
  intro X budget rows fitted guardFields guardFit es t mt run
  apply calibrated tab rows (fun i hi => (fitted.labels i hi).2) hR f (proc_eq ▸ procs) teamRoom headerRoom link
  intro u
  let j : Fin (teams.r+1) := Fin.cast teamCount.symm u
  have cap := HostScatter.teamCap_of_budget_run pub mac budget regs m guardFields guardFit run j
  have amount := table_exterior_le sched image dir pp lp order sizes owner group cells owners procs fields block X j cap
  have source : (dir.fields+1)*(dir.processors*dir.literal) ≤ 3*(f.processors*TeamScales.literal α n) :=
    Nat.mul_le_mul (by omega) (proc_eq ▸ Nat.mul_le_mul_left dir.processors literal)
  rw [total]
  exact amount.trans (Nat.add_le_add_right source _)

end Cube.RouteRecords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterTransmissionRealization
section
/-! # Complete native route histories realizing prescribed cube row words

The starting state is the populated pre-scheduler RAM. Each team runs the
actual scheduler, relay checks, padding checks and transmission traversal. The
prescribed row payload selects exactly one chronological return on that
team. Both views of every strict pair read the assigned row word, and the
complete positive physical cost is retained. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {tab : TableLayout} {row : ℕ → TableRow} {pub : Fin (R+1) → Arg → Word w}
variable {before : Fin (R+1) → Memory w} {dst ib hb sb : Fin (R+1) → ℕ}
variable {guess : Fin (R+1) → ℕ → Bool}

/-- Genuine inputs to the route, including both descriptor writers' placement,
the actual physical processor words and the already made pin substitutions. -/
structure SharedRoutePrepared (G : Wiring R r t d link inner n Edge) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (L : WireLayout (R+1) r link) (D : Packing.Directory.Layout)
    (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1)) (origin stride : ℕ) (tab : TableLayout)
    (row : ℕ → TableRow) (pub : Fin (R+1) → Arg → Word w) (before : Fin (R+1) → Memory w)
    (dst ib hb sb : Fin (R+1) → ℕ) (guess : Fin (R+1) → ℕ → Bool) : Prop where
  teams : R+1 = tab.teams
  widths : L.width = tableWidth tab row teams
  allocated : tab.Allocated w
  ordered : tab.Ordered
  rowFit : tab.RowsFit w row
  base : ∀ u, (pub u 0).val = tab.frame
  fields : ∀ u, tab.frameFields (readings (before u))
  records : ∀ u, tab.recordsMatch row (readings (before u))
  frame : ∀ u, (G.transferFrame u L.header (dst u)).At (readings (pub u)) (readings (before u))
  fit : ∀ u, (G.transferFrame u L.header (dst u)).Fits w (pub u 0).val
  capacity : ∀ u x y, L.header+legLoad allocated.teamCount (tab.widthMatrix row) x y+
    legLoad allocated.teamCount (tab.widthMatrix row) y x ≤ (G.transferFrame u L.header (dst u)).capacity
  physical : ∀ u, (G.processorFields u pin ext (ib u) (hb u) (sb u)).ContainsInput (before u)
  inputBefore : ∀ u, (G.processorFields u pin ext (ib u) (hb u) (sb u)).header.length ≤ tab.records
  written : ∀ u, WrittenPlacement tab row (before u) (pub u) D pp lp (fun c => (owner c).val)
    origin stride (G.pinLayout u (ib u) (hb u) (sb u))
  substituted : ∀ u, Pins.SubstitutionAt (G.pinLayout u (ib u) (hb u) (sb u)) (guess u) (before u)
  subBefore : ∀ u, ib u+(G.pinLayout u (ib u) (hb u) (sb u)).count ≤ tab.records

/-- Chronological subword of an assigned table containing exactly the
co-located slots selected by this team's traversal. -/
def assignedLocalSlots (rows : ℕ → Range w) (p : Arg → Word w) (m : Memory w) (bit : ℕ → ℕ → Bool) :
    LocalSlots rows p m :=
  let bs := tableChoiceBits rows (directoryFrame p m 0) bit (directoryFrame p m 13).val
  fun j => bs[j.val]'(j.isLt.trans_eq (tableChoiceBits_length ..).symm)

private theorem listOfDigits (xs : List Bool) (k : ℕ) (len : xs.length = k) :
    List.ofFn (fun j : Fin k => xs[j.val]'(j.isLt.trans_eq len.symm)) = xs := by
  subst k
  exact List.ofFn_getElem

/-- Enumerating the local slot function reproduces the event stream. -/
theorem assignedLocalSlots_word (rows : ℕ → Range w) (p : Arg → Word w) (m : Memory w) (bit : ℕ → ℕ → Bool) :
    List.ofFn (assignedLocalSlots rows p m bit) = tableChoiceBits rows (directoryFrame p m 0) bit (directoryFrame p m 13).val := by
  exact listOfDigits _ _ (tableChoiceBits_length ..)

variable {a q blocks K h : ℕ} {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)}
variable {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}

/-- Run all teams on the prescribed shared payload and its physically assigned
exterior. Every local guess appears at its genuine chronological offset, each
positive return is unique for that tape, and the exact same raw word is read
back from the completed joint delivery. -/
theorem SharedRoutePrepared.realize
    (input : SharedRoutePrepared G pin ext L D pp lp owner origin stride tab row pub before dst ib hb sb guess)
    (mac : Fin (R+1) → TeamOpcode.Macros w 8) (regs : Fin (R+1) → Bank w)
    (emitted : ∀ u, g.Emitted (src u) (readings (before u))) (fitted : ∀ u, g.Fits w (src u))
    (records : tab.records = g.records) (count : tab.count = g.dataCount+g.groups.choose 2)
    (dataCount : (D.directory pp lp).length = g.dataCount) (room : g.banks+g.stride*g.groups^2 ≤ 2^w)
    (frame : SymbolFrame g (src anchor) blocks K h decl group)
    (raw : Symbols q → List Bool) (lengths : ∀ p, (raw p).length = SharedRows.reserved blocks K h decl p)
    {fixed : Block (R+1)} {header : Fin L.header → Bool} {high : Fin (R+1) → Fin (R+1) → ℕ → Bool}
    (checks : Checks L.three L.width fixed header high
      (tab.recordPayload row (G.assignedRows guess D pp lp fun i => assignedShared g raw i.val)) (L.exteriorEquiv ext)) :
    ∃ (z : ∀ u, Returns route (pub u) (mac u) (regs u) (before u)) (H : Fin (R+1) → TeamHistory w)
      (f : ReturnedDelivery G pin ext L D pp lp owner origin stride H (fun u => G.pinLayout u (ib u) (hb u) (sb u))),
      f.table = tab ∧ f.row = row ∧ SharedWriters f g src ∧ f.receivedRows g group = raw ∧
      ∀ u, (H u).history.val.2 = (z u).val.2 ∧
        (z u).val.1.flatMap TeamRAM.Event.choices = tableChoiceBits (H u).rows (H u).team (assignedShared g raw) (H u).count ∧
        (∀ alt : Returns route (pub u) (mac u) (regs u) (before u),
          alt.val.1.flatMap TeamRAM.Event.choices = (z u).val.1.flatMap TeamRAM.Event.choices → alt = z u) ∧
        traceCost (z u).val.1 ≤ routeSetupBudget tab row (G.transferFrame u L.header (dst u)) +
          256*(1+tab.count+∑ i ∈ Finset.range tab.count, ((H u).rows i).incident (H u).team) ∧
        ∀ e ∈ (z u).val.1, e.sign = .plus := by
  choose m sched _image E effects using fun u => assigned_route_from_input u (ib u) (hb u) (sb u) (dst u)
    (pub u) (mac u) (regs u) (before u) tab row input.teams input.widths input.allocated input.ordered input.rowFit
    (input.base u) (input.fields u) (input.records u) (input.frame u) (input.fit u) (input.capacity u)
    (input.physical u) (input.inputBefore u) (input.written u) guess (fun i => assignedShared g raw i.val)
    (input.substituted u) (input.subBefore u) checks
  let slots u := assignedLocalSlots (tableRange tab (m u)) (pub u) (m u) (assignedShared g raw)
  let z u := E u (slots u)
  obtain ⟨H,f,ft,fr,fb,real⟩ := exists_delivery_of_routes tab row pub mac regs before _ z input.allocated input.ordered
    input.rowFit input.teams input.widths input.base input.fields input.records dst ib hb sb input.frame input.fit
    input.capacity input.physical input.inputBefore input.written
  let writer : SharedWriters f g src :=
    ⟨fun u => fb ▸ emitted u,fitted,ft ▸ records,ft ▸ count,room⟩
  have initial (u : Fin (R+1)) : (H u).initial = m u := by
    obtain ⟨log,t',run⟩ := (real u).2.2.2.2.2.2.1
    obtain ⟨log',t'',run'⟩ := sched u
    exact (run.unique_of_deterministic (by decide) run').2.2
  have rows (u : Fin (R+1)) : (H u).rows = tableRange tab (m u) := (real u).2.2.2.1.trans (congrArg _ (initial u))
  have p (u : Fin (R+1)) := (real u).2.2.2.2.1
  have word (u : Fin (R+1)) : (z u).val.1.flatMap TeamRAM.Event.choices =
      tableChoiceBits (H u).rows (H u).team (assignedShared g raw) (H u).count := by
    rw [TeamHistory.team,TeamHistory.count,rows,p,initial]
    exact (effects u (slots u)).1.trans (assignedLocalSlots_word ..)
  have checked : Checks L.three L.width fixed header high
      (f.table.recordPayload f.row (G.assignedRows guess D pp lp fun i => assignedShared g raw i.val)) (L.exteriorEquiv ext) := by
    let ok (table : TableLayout) (rs : ℕ → TableRow) := Checks L.three L.width fixed header high
      (table.recordPayload rs (G.assignedRows guess D pp lp fun i => assignedShared g raw i.val)) (L.exteriorEquiv ext)
    change ok f.table f.row
    rw [ft,fr]
    exact checks
  have recovered := writer.received_assigned frame raw lengths dataCount guess checked
    (fun u => (real u).2.1.trans (word u))
  refine ⟨z,H,f,ft,fr,writer,recovered,fun u => ⟨(real u).1,word u,?_,?_,(effects u _).2.2.2⟩⟩
  · intro alt tape
    obtain ⟨v,rfl⟩ := (E u).surjective alt
    exact congrArg (E u) (List.ofFn_injective ((effects u v).1.symm.trans (tape.trans (effects u (slots u)).1)))
  · rw [TeamHistory.team,rows,p,initial]
    exact (effects u (slots u)).2.2.1

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterTransmissionReverse
section
/-! # The prescribed value of every shared or data hop on a returning route -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter




variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins}
variable {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {a q blocks K h : ℕ}
variable {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)} {anchor : Fin (R+1)}

private theorem hop_ext {N : ℕ} {three : 2 < N} {width : Fin N → Fin N → ℕ}
    {u v : Fin N} {p p' : Hop three width u v} (peer : p.1 = p'.1) (ordinal : p.2.val = p'.2.val) :
    p = p' := by
  obtain ⟨z,k,hk⟩ := p
  obtain ⟨z',k',hk'⟩ := p'
  change z = z' at peer
  change k = k' at ordinal
  subst z'; subst k'; rfl

/-- The outgoing hop of any strict row contains the digit of that same row's
reconstructed ordered bank. No agreement with a preassigned expansion is assumed. -/
theorem SharedWriters.remote_shared_hop (writer : SharedWriters f g src)
    (frame : SymbolFrame g (src anchor) blocks K h decl group) (sym : Symbols q)
    {u v : Fin (R+1)} (p : Hop L.three L.width u v) (j : ℕ) (inside : j < (f.row (sharedIndex g sym)).width)
    (first : (f.row (sharedIndex g sym)).first = u.val) (second : (f.row (sharedIndex g sym)).second = p.1.val)
    (ord : p.2.val = f.table.ordinal f.row (sharedIndex g sym)+j) :
    (L.exteriorEquiv ext).hop u v p = assignedShared g (f.receivedRows g group) (sharedIndex g sym) j := by
  obtain ⟨z,k,hk⟩ := p
  let hop : Hop L.three L.width u v := ⟨z,⟨k,hk⟩⟩
  obtain ⟨diff,hv⟩ := hop_relay hop
  change u ≠ z at diff
  change Routing.relay L.three diff k = v at hv
  clear hop
  subst v
  change k = f.table.ordinal f.row (sharedIndex g sym)+j at ord
  subst k
  let y := sym.val.2
  have bg : y.val < g.groups := frame.groups ▸ y.isLt
  obtain ⟨p',peer,ordinal,digit⟩ := writer.remote_digit u z diff sym.property bg first second inside
  have he : p' = ⟨z,⟨f.table.ordinal f.row (sharedIndex g sym)+j,hk⟩⟩ := hop_ext peer ordinal
  rw [he] at digit
  have ueq : group sym.val.1 = u := Fin.ext ((writer.declaredRows frame sym).1.symm.trans first)
  have len : j < (f.receivedRows g group sym).length := by
    simpa only [ReturnedDelivery.receivedRows,receivedWord_length,sharedIndex] using inside
  rw [assignedShared_at _ _ _ _ len]
  have read := receivedWord_at (H (group sym.val.1)).history.val.2.2 (g.view sym.val.1 y)
    (f.row (sharedIndex g sym)).width j len
  exact digit.symm.trans ((congrArg (fun t => decide (((H t).history.val.2.2 (g.view sym.val.1 y+j)).val=1)) ueq.symm).trans read.symm)

/-- The same reconstructed digit occurs on either leg of an arbitrary shared
table bit, including every position of the compact triangular suffix. -/
theorem SharedWriters.shared_pair_value (writer : SharedWriters f g src)
    (frame : SymbolFrame g (src anchor) blocks K h decl group) {u v : Fin (R+1)} (p : Hop L.three L.width u v)
    (i : Fin f.table.count) (shared : g.dataCount ≤ i.val) (j : ℕ) (inside : j < (f.row i).width)
    (ends : (f.row i).first = u.val ∧ (f.row i).second = p.1.val ∨
      (f.row i).first = p.1.val ∧ (f.row i).second = u.val)
    (ord : p.2.val = f.table.ordinal f.row i+j) :
    (L.exteriorEquiv ext).hop u v p = assignedShared g (f.receivedRows g group) i j := by
  obtain ⟨y,hy,x,hxy,index⟩ := OAI.Computability.BorderVNP.Cube.SharedRows.index_covered g shared (writer.count ▸ i.isLt)
  let sym : Symbols q := ⟨(⟨x,frame.groups ▸ hxy.trans hy⟩,⟨y,frame.groups ▸ hy⟩),hxy⟩
  have idx : i.val = sharedIndex g sym := index
  rw [idx] at inside ends ord ⊢
  rcases ends with ⟨first,second⟩ | ⟨first,second⟩
  · exact writer.remote_shared_hop frame sym p j inside first second ord
  · exact (((f.relay v).relay_hop_iff f.word p).mp (f.checked u v p)).trans
      (writer.remote_shared_hop frame sym (otherHop L.three L.width p) j inside first second ord)

variable {ib hb sb : Fin (R+1) → ℕ}
local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)

/-- For every actually scheduled nonlocal bit, the returned exterior gives
exactly the recovered shared bit or the literal/substitution forced by its data
record. The value is the one used by the forward transmission constructor. -/
theorem SharedWriters.returned_record_value {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H PL}
    (writer : SharedWriters f g src) (frame : SymbolFrame g (src anchor) blocks K h decl group)
    (dataCount : (D.directory pp lp).length = g.dataCount) (guess : Fin (R+1) → ℕ → Bool)
    (sub : ∀ u, Pins.SubstitutionAt (PL u) (guess u) (H u).initial)
    {u v : Fin (R+1)} (p : Hop L.three L.width u v) (i : Fin f.table.count) (j : ℕ) (inside : j < (f.row i).width)
    (ends : (f.row i).first = u.val ∧ (f.row i).second = p.1.val ∨
      (f.row i).first = p.1.val ∧ (f.row i).second = u.val)
    (ord : p.2.val = f.table.ordinal f.row i+j) :
    (L.exteriorEquiv ext).hop u v p =
      G.assignedRows guess D pp lp (fun k => assignedShared g (f.receivedRows g group) k.val) i j := by
  by_cases data : i.val < (D.directory pp lp).length
  · let k : Fin (D.directory pp lp).length := ⟨i.val,data⟩
    obtain ⟨_,_,_,width,_⟩ := tableRange_fields (f.image u) f.allocated (f.records u) i.isLt
    rw [← f.ranges u] at width
    have fit : j < (D.directory pp lp)[k.val].width :=
      inside.trans_eq (width.symm.trans ((f.placed u).columns.width k))
    rw [Wiring.assignedRows,dite_eq_left data]
    exact f.data_pair_value guess sub p k ⟨j,fit⟩ ends ord
  · rw [Wiring.assignedRows,dite_eq_right data]
    exact writer.shared_pair_value frame p i (dataCount ▸ Nat.le_of_not_gt data) j inside ends ord

end TeamContraction

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0382x0
section


-- SOURCE OAI.Computability.BorderVNP.CubeScatterArenaDelivered
section
/-! # The delivered declaration and row streams at the actual owned scanner's ABI -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube CubeHeaderInstall

/-- The decoded secondary declaration array precedes all three arrays written by
the weight and group-owner passes. This gives the concrete separation for
reading the declared widths from the shared writer's source RAM. -/
theorem Layout.declaration_before_schedule (a : Layout) (axes : a.header.a = a.n+1) :
    a.header.header+13+a.header.entries+a.header.d*a.header.d*(a.n+1) ≤
      min a.groupWeights (min a.teamTotals a.ownerBase) := by
  have stat : a.header.header+13+a.header.entries+a.header.d*a.header.d*(a.n+1) ≤ a.header.packetBase := by
    simp only [Inputs.packetBase,Inputs.entries,axes]; omega
  have bp : a.header.packetBase ≤ a.packetEnd := Nat.le_add_right _ _
  obtain ⟨scratch,single,_,_,_,_⟩ := a.separated
  obtain ⟨power,_,_⟩ := a.source_order
  have vert : a.vertexBase ≤ a.publicBase := Nat.le_add_right _ _
  unfold Layout.groupWeights Layout.teamTotals Layout.ownerBase
  simp only [Layout.teamTotals,Layout.groupWeights]
  omega

/-- A length-only cube lookup arena installed at the first fresh address cannot
overwrite any of the actual directed symbol pair views. -/
theorem Layout.orderedViews_before_tables (a : Layout) :
    a.pairBase+a.pairStride*a.header.d^2 ≤ a.stop := by
  rw [Nat.mul_comm a.pairStride]
  exact a.separated.2.2.2.2.1.le.trans a.separated.2.2.2.2.2

end RoutingISA.CubeArena

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter DiagonalTallyPacketEmit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {a q blocks K h b s : ℕ}

/-- Every word needed by the row invariant survives the real signed installer,
using the same arena as the row's packet, singleton, and vertex directories. -/
theorem TeamHistory.install_scanner_source (hist : TeamHistory w) (ar : CubeArena.Layout)
    (team axis selectors : ℕ) (template : Frame) (id : TableEntry a b h K s → ℕ)
    (frameLow : readings hist.pub 0+112 ≤ ar.header.header) (axes : ar.header.a = ar.n+1) :
    let frame := CubeConstants.inArena template ar.stop a b h K s
    let idBase := CubeConstants.idBase ar.stop a b h K s
    let scan := ar.scanner (readings hist.pub 0) team axis selectors
    CubeConstants.Fits frame w (readings hist.pub 0) idBase id →
      CubeConstants.Fields frame (readings hist.pub 0) idBase (readings hist.history.val.2.2) →
      ∀ {es out mem}, Runs hist.pub hist.macros (CubeConstants.install id)
        hist.history.val.2.1 hist.history.val.2.2 es out mem →
      ∀ j ∈ TeamRowSources.source scan ar.powerBase ar.n, mem j = hist.history.val.2.2 j := by
  intro frame idBase scan fit fields es out mem run j hj
  exact TeamHistory.install_before hist frame idBase id fit fields run j
    (ar.scanner_source_lt _ team axis selectors frameLow axes hj)

variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
  {src : Fin (R+1) → ℕ → ℕ} {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)} {anchor : Fin (R+1)}

/-- Exact initial selector and crossing residency in the full protected source set
used by the physical strict-side program. This applies to either oriented view
of a co-located or remotely delivered symbol pair. -/
theorem SharedWriters.owned_sources (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) blocks K h decl group)
    (select : Packet a q blocks → Selector a K h) (pass : passesLengths b s select decl)
    (supply : (p : Packet a q blocks) → (e : Cube.Edge (a+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool)
    (single : SingleSlot a q blocks (h*b) → Bool)
    (emits : sharedWords decl ⟨⟨select,pass⟩,fun _ => rowCrossValue supply single⟩ = f.receivedRows g group)
    (p : Symbols q) (high : Bool) (ar : CubeArena.Layout) (template : Frame) (id : TableEntry a b h K s → ℕ)
    (banks : g.banks = ar.pairBase) (spacing : g.stride = ar.pairStride) (groups : g.groups = ar.header.d) :
    let team := if high then group p.val.2 else group p.val.1
    let base := if high then g.view p.val.2 p.val.1 else g.view p.val.1 p.val.2
    let hist := H team
    let sel := commonSelectors select decl.1 p
    let frame := CubeConstants.inArena template ar.stop a b h K s
    let idBase := CubeConstants.idBase ar.stop a b h K s
    let protectedWords := TeamRowSources.source (TeamRowPrepare.Layout.ofShared g team.val) ar.powerBase a
    CubeConstants.Fits frame w (readings hist.pub 0) idBase id →
      CubeConstants.Fields frame (readings hist.pub 0) idBase (readings hist.history.val.2.2) →
      ∀ {es out mem}, Runs hist.pub hist.macros (CubeConstants.install id)
        hist.history.val.2.1 hist.history.val.2.2 es out mem →
        Resident protectedWords mem base sel ∧
        Resident protectedWords mem (base+sel.length) (commonCrossings b decl.1 p select supply single) := by
  intro team base hist sel frame idBase protectedWords fit fields es out mem run
  have arena : g.banks+g.stride*g.groups^2 ≤ frame.zeroAddr := by
    simpa only [banks,spacing,groups,frame,CubeConstants.inArena] using ar.orderedViews_before_tables
  obtain ⟨sels,cross⟩ := writer.scanner_streams symbols select pass supply single emits p high frame idBase id
    arena fit fields run
  have lift {ptr : ℕ} {bs : List Bool} (read : Resident (pairRegion g) mem ptr bs) : Resident protectedWords mem ptr bs := by
    apply TeamRowSources.resident_views
    simpa only [pairRegion,TeamRowPrepare.Layout.ofShared,pow_two] using read
  exact ⟨lift sels,lift cross⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterTransmissionInventory
section
/-! # Static scanner inputs survive the actual shared writer, scheduler, and transmission

The immutable frame, declaration, powers and owner words lie before the
transmission records. The public scheduler writes beyond the records, and
the actual delivery histories preserve every low address up to the read extent.
The shared emitter changes one low word, publishing the count at frame 13.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube BorderVNP.Cube.TeamRowSources

/-- Every static word of the row scanner outside the directed pair buffers precedes
the public routing records. This includes all claims, header fields, owner words and powers. -/
theorem Layout.scanner_before_pair_directory (ar : Layout) (frame team axis selectors : ℕ)
    (frameLow : frame+112 ≤ ar.header.header) (axes : ar.header.a = ar.n+1)
    {j : ℕ} (hj : j ∈ source (ar.scanner frame team axis selectors) ar.powerBase ar.n)
    (staticWord : j ∉ Set.Ico ar.pairBase (ar.pairBase+ar.pairStride*(ar.header.d*ar.header.d))) :
    j < ar.pairDirectory := by
  have decl : ar.header.header+13+2*(ar.header.d*ar.header.d*(ar.n+1))+(ar.n+1) = ar.header.packetBase := by
    simp [CubeHeaderInstall.Inputs.packetBase,CubeHeaderInstall.Inputs.entries,axes]
  have high : ar.header.packetBase ≤ ar.packetEnd := Nat.le_add_right _ _
  have vert : ar.vertexBase ≤ ar.publicBase := Nat.le_add_right _ _
  obtain ⟨scratch,single,_,_,_,_⟩ := ar.separated
  obtain ⟨powers,owners,_⟩ := ar.source_order
  have recordsHigh : ar.ownerBase+ar.header.d = ar.pairDirectory := rfl
  simp only [source,scanner,Set.mem_union,Set.mem_Ico] at hj
  rcases hj with ((claim|owner)|(((prim|head)|power)|view))
  all_goals first | exact False.elim (staticWord view) | rcases ‹_ ∧ _› with ⟨lo,hi⟩; omega

/-- In particular all static scanner words precede the seven-word routing table. -/
theorem Layout.scanner_before_records (ar : Layout) (frame team axis selectors : ℕ)
    (frameLow : frame+112 ≤ ar.header.header) (axes : ar.header.a = ar.n+1)
    {j : ℕ} (hj : j ∈ source (ar.scanner frame team axis selectors) ar.powerBase ar.n)
    (staticWord : j ∉ Set.Ico ar.pairBase (ar.pairBase+ar.pairStride*(ar.header.d*ar.header.d))) :
    j < ar.records := (ar.scanner_before_pair_directory frame team axis selectors frameLow axes hj staticWord).trans_le
      ((show ar.pairDirectory ≤ ar.hostDirectory from Nat.le_add_right ..).trans (Nat.le_add_right ..))

end RoutingISA.CubeArena

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins}
  {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ}

/-- The shared writer's poststate is preserved at each address below the routing
records all the way through the real per-team return. The region includes the
published row count and every immutable scanner input other than the delivered views. -/
theorem ReturnedDelivery.returned_before_records (f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins)
    (ar : CubeArena.Layout) (frame count : ℕ) (table : f.table = ar.table frame count)
    (u : Fin (R+1)) (x : ℕ) (low : x < ar.records) :
    readings (H u).history.val.2.2 x = f.before u x := by
  have before (a : TableArray) (kind : a = .widths ∨ a = .ordinals ∨ a = .offsets ∨ a = .used) :
      x < f.table.base a := by
    rcases kind with rfl | rfl | rfl | rfl <;> rw [table] <;>
      simp only [CubeArena.Layout.table,TableLayout.reserve,TableLayout.base] <;> omega
  have outside (a : TableArray) (kind : a = .widths ∨ a = .ordinals ∨ a = .offsets ∨ a = .used) :
      ¬ f.table.contains a x := fun inside => (Nat.not_le_of_gt (before a kind)) inside.1
  have init := (f.image u).outside x (outside _ (Or.inl rfl)) (outside _ (Or.inr (Or.inl rfl)))
    (outside _ (Or.inr (Or.inr (Or.inl rfl)))) (outside _ (Or.inr (Or.inr (Or.inr rfl))))
  have xo : x < f.table.ordinals := before .ordinals (Or.inr (Or.inl rfl))
  have extent : x < f.table.readExtent (pins u) :=
    xo.trans_le ((Nat.le_add_right _ _).trans (f.table.readExtent_bounds _).1)
  have kept := (f.placed u).before_low (i := (H u).count) le_rfl extent
  rw [(H u).output]
  exact (congrArg Fin.val kept).trans init

/-- Every low field except the emitter's count is preserved from immediately
before the shared writer to the actual returned team memory. -/
theorem SharedWriters.returned_static (writer : SharedWriters f g src)
    (ar : CubeArena.Layout) (frame count : ℕ) (table : f.table = ar.table frame count)
    (u : Fin (R+1)) (x : ℕ) (low : x < ar.records) (other : x ≠ g.frame+13) :
    readings (H u).history.val.2.2 x = src u x := by
  have records : g.records = ar.records := writer.records.symm.trans (congrArg TableLayout.records table)
  have below : x < g.address g.dataCount := by unfold SharedRows.Layout.address; rw [records]; omega
  exact (f.returned_before_records ar frame count table u x low).trans
    ((writer.emitted u).outside x other (Or.inl below))

/-- The low field changed by the shared emitter contains its actual full row count
at the end of transmission. -/
theorem SharedWriters.returned_count (writer : SharedWriters f g src)
    (ar : CubeArena.Layout) (frame count : ℕ) (table : f.table = ar.table frame count)
    (u : Fin (R+1)) (low : g.frame+13 < ar.records) :
    readings (H u).history.val.2.2 (g.frame+13) = g.dataCount+g.groups.choose 2 :=
  (f.returned_before_records ar frame count table u _ low).trans (writer.emitted u).count

/-- The complete value of every immutable scanner input at transmission return:
the count is the actual emitted count, and every other static operand is exactly
the shared writer's input word. -/
theorem SharedWriters.returned_scanner_static (writer : SharedWriters f g src)
    (ar : CubeArena.Layout) (count team axis selectors : ℕ) (table : f.table = ar.table g.frame count)
    (u : Fin (R+1)) (frameLow : g.frame+112 ≤ ar.header.header) (axes : ar.header.a = ar.n+1)
    {j : ℕ} (hj : j ∈ TeamRowSources.source (ar.scanner g.frame team axis selectors) ar.powerBase ar.n)
    (staticWord : j ∉ Set.Ico ar.pairBase (ar.pairBase+ar.pairStride*(ar.header.d*ar.header.d))) :
    readings (H u).history.val.2.2 j = if j = g.frame+13 then g.dataCount+g.groups.choose 2 else src u j := by
  have before := ar.scanner_before_records _ team axis selectors frameLow axes hj staticWord
  by_cases eq : j = g.frame+13
  · subst j
    exact (writer.returned_count ar _ _ table u before).trans (ite_eq_left rfl).symm
  · rw [ite_eq_right eq]
    exact writer.returned_static ar _ _ table u _ before eq

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterWriterSources
section
/-! # The shared row writer reads the declaration and owners of the actual group schedule

Between the native weight schedule and the shared writer, the signed evaluator
fills cell-bank records, the label-pair classification directory and data
delivery rows. Those writes leave the earlier owner words and the complete
dense declared table intact. The data writer additionally publishes its row
count in the primary frame.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM RoutingISA RoutingISA.CubeLengths RoutingISA.Transmission BorderVNP.Cube
open BorderVNP.Cube.Physical

variable {n blocks K h w R : ℕ}

theorem public_image_word (ar : CubeArena.Layout) (original : ℕ → ℕ) (pub : Arg → Word w)
    (cells : CellBanks.Layout) (pairs : PairDirectory.Layout) (data : DataWriter.Layout) (afterCells afterPairs : Memory w)
    (storedCells : readings afterCells = cells.written original cells.cells)
    (storedPairs : PairDirectory.Image pairs (readings afterCells) pairs.count (readings afterPairs))
    (cellDir : cells.dest = ar.hostDirectory) (pairDir : pairs.table = ar.pairDirectory) (rows : data.output = ar.records)
    (j : ℕ) (low : j < ar.pairDirectory) (other : j ≠ (pub 0).val+13) :
    readings (DataWriter.publish data pub afterPairs) j = original j := by
  have hostAfter : ar.pairDirectory ≤ ar.hostDirectory := Nat.le_add_right _ _
  have rowsAfter : ar.hostDirectory ≤ ar.records := Nat.le_add_right _ _
  have cc := cells.written_outside original cells.cells j (Or.inl (cellDir ▸ low.trans_le hostAfter))
  have pp := storedPairs.outside j (Or.inl (pairDir ▸ low))
  have dd : DataWriter.publish data pub afterPairs j = afterPairs j := by
    unfold DataWriter.publish
    rw [Function.update_of_ne other]
    exact Packing.Directory.ISA.putWords_outside _ _ _ _ (Or.inl (rows ▸ (low.trans_le hostAfter).trans_le rowsAfter))
  exact (congrArg Fin.val dd).trans (pp.trans ((congrFun storedCells j).trans cc))

/-- The post-schedule source table and owner words actually survive the three public
writer stages preceding the shared writer. The finite storage bounds come from
the same concrete arena as the native scanner. -/
theorem SymbolFrame.after_public_writers (ar : CubeArena.Layout) (g : SharedRows.Layout)
    (decl : LengthDeclaration n ar.header.d) (owners : Fin ar.header.d → Fin (R+1))
    (original : ℕ → ℕ) (symbols : SymbolFrame g original blocks K h decl owners)
    (pub : Arg → Word w) (cells : CellBanks.Layout) (pairs : PairDirectory.Layout)
    (data : DataWriter.Layout) (afterCells afterPairs : Memory w)
    (storedCells : readings afterCells = cells.written original cells.cells)
    (storedPairs : PairDirectory.Image pairs (readings afterCells) pairs.count (readings afterPairs))
    (dimensions : ar.header.a = n+1)
    (claim : g.lengths = ar.header.header+13+ar.header.entries) (ownerDir : g.owners = ar.ownerBase)
    (frame : readings pub 0+112 ≤ ar.header.header)
    (cellDir : cells.dest = ar.hostDirectory) (pairDir : pairs.table = ar.pairDirectory)
    (rows : data.output = ar.records) :
    SymbolFrame g (readings (DataWriter.publish data pub afterPairs)) blocks K h decl owners := by
  have claimEnd : g.lengths+ar.header.d*ar.header.d*(n+1) ≤ ar.header.packetBase := by
    simp only [claim,CubeHeaderInstall.Inputs.packetBase,CubeHeaderInstall.Inputs.entries,dimensions]
    omega
  have headerBefore : ar.header.header+13 ≤ ar.header.packetBase := by
    unfold CubeHeaderInstall.Inputs.packetBase; omega
  have packetHigh : ar.header.packetBase ≤ ar.packetEnd := Nat.le_add_right _ _
  have vertexHigh : ar.vertexBase ≤ ar.publicBase := Nat.le_add_right _ _
  obtain ⟨scratch,single,_,_,_,_⟩ := ar.separated
  obtain ⟨powers,ownersHigh,_⟩ := ar.source_order
  have pairAfter : ar.ownerBase+ar.header.d = ar.pairDirectory := rfl
  have preserve (j : ℕ) (hj : (g.lengths ≤ j ∧ j < g.lengths+ar.header.d*ar.header.d*(n+1)) ∨
      (g.owners ≤ j ∧ j < g.owners+ar.header.d)) :
      readings (DataWriter.publish data pub afterPairs) j = original j := by
    have safeWord : (pub 0).val+13 < j ∧ j < ar.pairDirectory := by
      change (pub 0).val+112 ≤ _ at frame
      rcases hj with ⟨lo,hi⟩ | ⟨lo,hi⟩
      · rw [claim] at lo; omega
      · rw [ownerDir] at lo hi; omega
    exact public_image_word ar original pub cells pairs data afterCells afterPairs storedCells storedPairs
      cellDir pairDir rows j safeWord.2 (Ne.symm safeWord.1.ne)
  refine ⟨⟨symbols.groups,symbols.axes,symbols.axis,?_,symbols.selectors⟩,?_⟩
  · intro x y i
    let k := entryOrder ar.header.d (n+1) ((x,y),i)
    have cap : k.val < ar.header.d*ar.header.d*(n+1) := k.isLt
    exact (preserve _ (Or.inl ⟨Nat.le_add_right _ k.val,Nat.add_lt_add_left cap _⟩)).trans (symbols.stored x y i)
  · intro x
    exact (preserve _ (Or.inr ⟨Nat.le_add_right _ x.val,Nat.add_lt_add_left x.isLt _⟩)).trans (symbols.owners x)

/-- Read the symbol frame directly from the return of the data writer in any actual
execution of all three public stages. The proof obtains their memory images from
native runs and determinism, without assuming a formula for an intermediate RAM. -/
theorem SymbolFrame.at_shared_writer (ar : CubeArena.Layout) (g : SharedRows.Layout)
    (decl : LengthDeclaration n ar.header.d) (owners : Fin ar.header.d → Fin (R+1))
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (cells : CellBanks.Layout)
    (pairs : PairDirectory.Layout) {r₀ r₁ r₂ r₃ : Bank w} {m₀ m₁ m₂ m₃ : Memory w} {e₁ e₂ e₃}
    (symbols : SymbolFrame g (readings m₀) blocks K h decl owners)
    (cellRun : Runs pub mac CellBanks.install r₀ m₀ e₁ r₁ m₁)
    (pairRun : Runs pub mac PairDirectory.directory r₁ m₁ e₂ r₂ m₂)
    (dataRun : Runs pub mac DataWriter.program r₂ m₂ e₃ r₃ m₃)
    (cellFrame : readings pub 0 = cells.frame) (cellFields : cells.Fields (readings m₀)) (cellFit : cells.Fits w)
    (pairFrame : (pub 0).val = pairs.frame) (pairFields : pairs.Fields (readings m₁)) (pairFit : pairs.Fits w)
    (dimensions : ar.header.a = n+1)
    (claim : g.lengths = ar.header.header+13+ar.header.entries) (ownerDir : g.owners = ar.ownerBase)
    (frame : readings pub 0+112 ≤ ar.header.header)
    (cellDir : cells.dest = ar.hostDirectory) (pairDir : pairs.table = ar.pairDirectory) :
    let data := DataWriter.layout (readings pub) (readings m₂)
    (pub 0).val+72 < 2^w → 0 < data.pins.teams → data.pins.stride < 2^w →
      data.output+data.count*7 < 2^w → DataWriter.Separate data (readings m₂) →
      (∀ i < data.count, DataWriter.RowFits w data (readings m₂) i) → data.output = ar.records →
      SymbolFrame g (readings m₃) blocks K h decl owners := by
  intro data field72 teams stride room separate fits rows
  have c := ((CellBanks.install_run pub mac cells r₀ m₀ cellFrame cellFields cellFit).asTest (by decide)).sound cellRun
  have p := ((PairDirectory.run_directory pub mac pairs r₁ m₁ pairFit pairFrame pairFields).asTest (by decide)).sound pairRun
  obtain ⟨_,_,rd,_⟩ := DataWriter.program_runs pub mac r₂ m₂ field72 teams stride room separate fits
  have last := (dataRun.unique_of_deterministic (by decide) rd).2.2
  rw [last]
  exact symbols.after_public_writers ar g decl owners _ pub cells pairs data m₁ m₂ c.2 p.2.image dimensions
    claim ownerDir frame cellDir pairDir rows

/-- All three actual public writer returns preserve every earlier word other than the
frame count. This includes the cube installer pointers and all native scanner operands,
independently of the declaration or selectors they encode. -/
theorem public_writer_word (ar : CubeArena.Layout) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (cells : CellBanks.Layout) (pairs : PairDirectory.Layout) {r₀ r₁ r₂ r₃ : Bank w}
    {m₀ m₁ m₂ m₃ : Memory w} {e₁ e₂ e₃}
    (cellRun : Runs pub mac CellBanks.install r₀ m₀ e₁ r₁ m₁)
    (pairRun : Runs pub mac PairDirectory.directory r₁ m₁ e₂ r₂ m₂)
    (dataRun : Runs pub mac DataWriter.program r₂ m₂ e₃ r₃ m₃)
    (cellFrame : readings pub 0 = cells.frame) (cellFields : cells.Fields (readings m₀)) (cellFit : cells.Fits w)
    (pairFrame : (pub 0).val = pairs.frame) (pairFields : pairs.Fields (readings m₁)) (pairFit : pairs.Fits w)
    (cellDir : cells.dest = ar.hostDirectory) (pairDir : pairs.table = ar.pairDirectory) :
    let data := DataWriter.layout (readings pub) (readings m₂)
    (pub 0).val+72 < 2^w → 0 < data.pins.teams → data.pins.stride < 2^w →
      data.output+data.count*7 < 2^w → DataWriter.Separate data (readings m₂) →
      (∀ i < data.count, DataWriter.RowFits w data (readings m₂) i) → data.output = ar.records →
      ∀ j < ar.pairDirectory, j ≠ (pub 0).val+13 → m₃ j = m₀ j := by
  intro data field72 teams stride room separate fits rows j low other
  have c := ((CellBanks.install_run pub mac cells r₀ m₀ cellFrame cellFields cellFit).asTest (by decide)).sound cellRun
  have p := ((PairDirectory.run_directory pub mac pairs r₁ m₁ pairFit pairFrame pairFields).asTest (by decide)).sound pairRun
  obtain ⟨_,_,rd,_⟩ := DataWriter.program_runs pub mac r₂ m₂ field72 teams stride room separate fits
  rw [(dataRun.unique_of_deterministic (by decide) rd).2.2]
  exact Fin.ext (public_image_word ar _ pub cells pairs data m₁ m₂ c.2 p.2.image cellDir pairDir rows j low other)

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterTransmissionLocalTape
section
/-! # Reconstructing the entire actual local transmission tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter



variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins}
variable {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {a q blocks K h : ℕ}
variable {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)} {anchor : Fin (R+1)}

theorem sharedHere_fields {r : Range w} {self : Word w} (mode : r.selected self = some (some .sharedHere)) :
    r.kind = 0 ∧ self = r.teamA ∧ r.teamA = r.teamB := by
  by_cases tag : r.kind = 0 <;> by_cases data : r.kind = 1 <;>
    by_cases left : self = r.teamA <;> by_cases same : r.teamA = r.teamB <;> by_cases right : self = r.teamB <;>
    simp_all [Range.selected,Range.bank,decision,Decision.role]

/-- All actual local transmission choices are exactly the co-owned slots of
the returned row words. Neither a remote bit nor any literal or substituted
data bit can insert an additional chronological guess. -/
theorem SharedWriters.recovered_local_tape (writer : SharedWriters f g src)
    (frame : SymbolFrame g (src anchor) blocks K h decl group) (dataCount : (D.directory pp lp).length = g.dataCount)
    (u : Fin (R+1)) :
    (H u).history.val.1.flatMap TeamRAM.Event.choices =
      tableChoiceBits (H u).rows (H u).team (assignedShared g (f.receivedRows g group)) (H u).count := by
  have round : tableChoiceBits (H u).rows (H u).team (H u).bits (H u).count = List.ofFn (H u).word.val :=
    tableChoiceBits_decodeChoices (H u).rows (H u).team (List.ofFn (H u).word.val) (by simp)
  apply ((H u).stream.trans round.symm).trans
  apply (tableChoiceBits_eq_iff_slot_eq ..).mpr
  intro i hi mode j hj
  obtain ⟨tag,self,same⟩ := sharedHere_fields mode
  have shared : g.dataCount ≤ i := by
    by_contra! data
    have one := (f.placed u).columns.kind ⟨i,dataCount.symm ▸ data⟩
    have eq := congrArg Fin.val (one.symm.trans tag)
    simp only [Fin.val_one',Fin.val_zero,Nat.mod_eq_of_lt (Nat.one_lt_pow f.word.ne' (by decide : 1<2))] at eq
    omega
  have reach : i < f.table.count := (f.fullCount u) ▸ hi
  obtain ⟨y,hy,x,hxy,index⟩ := OAI.Computability.BorderVNP.Cube.SharedRows.index_covered g shared (writer.count ▸ reach)
  let sym : Symbols q := ⟨(⟨x,frame.groups ▸ hxy.trans hy⟩,⟨y,frame.groups ▸ hy⟩),hxy⟩
  obtain ⟨_,ha,hb,width,_⟩ := tableRange_fields (f.image u) f.allocated (f.records u) reach
  rw [← f.ranges u] at ha hb width
  have first : (f.row i).first = u.val := ha.symm.trans ((congrArg Fin.val self).symm.trans (f.bank u).team)
  have second : (f.row i).second = u.val := hb.symm.trans ((congrArg Fin.val same).symm.trans (ha.trans first))
  have inside : j < (f.row i).width := hj.trans_eq width
  have idx : i = sharedIndex g sym := index
  rw [idx] at first second inside ⊢
  have digit := writer.local_digit u hxy hy first second inside
  have ueq : group sym.val.1 = u := Fin.ext ((writer.declaredRows frame sym).1.symm.trans first)
  have len : j < (f.receivedRows g group sym).length := by
    simpa only [ReturnedDelivery.receivedRows,receivedWord_length,sharedIndex] using inside
  rw [assignedShared_at _ _ _ _ len]
  have read := receivedWord_at (H (group sym.val.1)).history.val.2.2 (g.view x y) (f.row (sharedIndex g sym)).width j len
  exact digit.symm.trans ((congrArg (fun t => decide (((H t).history.val.2.2 (g.view x y+j)).val=1)) ueq.symm).trans read.symm)

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterTransmissionRecovery
section
/-! # Recovering the whole exterior and every local route tape

The returned data and shared words identify every physical hop, including
the opposite leg through its native relay. The startup header copies and
routing padding checks account for every other bit of every exterior block.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {dst ib hb sb : Fin (R+1) → ℕ}
local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)
variable {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {a q blocks K h : ℕ}
variable {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)} {anchor : Fin (R+1)}

/-- Every exterior hop, with arbitrary block, orientation and ordinal, is the
bit of the appropriate recovered shared row or its genuine data source. -/
theorem SharedWriters.returned_hops {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H PL}
    (writer : SharedWriters f g src) (frame : SymbolFrame g (src anchor) blocks K h decl group)
    (dataCount : (D.directory pp lp).length = g.dataCount) (guess : Fin (R+1) → ℕ → Bool)
    (sub : ∀ u, Pins.SubstitutionAt (PL u) (guess u) (H u).initial)
    (u v : Fin (R+1)) (p : Hop L.three L.width u v) :
    let value := G.assignedRows guess D pp lp (fun k : Fin f.table.count => assignedShared g (f.receivedRows g group) k.val)
    (L.exteriorEquiv ext).hop u v p = f.table.recordPayload f.row value (min u p.1) (max u p.1) p.2.val := by
  intro value
  obtain ⟨i,j,inside,ord,ends,code⟩ := f.table.hop_record f.row f.rowsFit f.teams f.widths value p
  exact (writer.returned_record_value frame dataCount guess sub p i j inside ends ord.symm).trans code.symm

/-- The genuine state at the start of the common header copies, and the actual
copy returns. This stage executes before the scheduler is populated. -/
structure ReturnedHeaders (G : Wiring R r t d link inner n Edge) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (L : WireLayout (R+1) r link) (w : ℕ) where
  /-- Base of the prepared substitution array at startup. -/
  ibase : Fin (R+1) → ℕ
  /-- Base of the installed signed header fields. -/
  hbase : Fin (R+1) → ℕ
  /-- Base of the packed reference input. -/
  starbase : Fin (R+1) → ℕ
  /-- Destination of the physical common-header copy. -/
  dest : Fin (R+1) → ℕ
  /-- Actual argument bank passed to each native header reader. -/
  args : Fin (R+1) → Arg → Word w
  /-- Team opcode macros available to the executing machine. -/
  macros : Fin (R+1) → TeamOpcode.Macros w 8
  /-- Registers on entry to the native header-copy routine. -/
  regs : Fin (R+1) → Bank w
  /-- RAM immediately before the native copy. -/
  input : Fin (R+1) → Memory w
  physical : ∀ u, (G.processorFields u pin ext (ibase u) (hbase u) (starbase u)).ContainsInput (input u)
  resident : ∀ u, (G.transferFrame u L.header (dest u)).At (readings (args u)) (readings (input u))
  room : ∀ u, (G.transferFrame u L.header (dest u)).Fits w (args u 0).val
  /-- The actual returning event trace and final registers and RAM. -/
  returned : ∀ u, Returns readBroadcast (args u) (macros u) (regs u) (input u)

variable {tab : TableLayout} {row : ℕ → TableRow} {pub : Fin (R+1) → Arg → Word w}
variable {before : Fin (R+1) → Memory w} {guess : Fin (R+1) → ℕ → Bool}

/-- From any actual family of returning native routes and header checks,
recover the unique exterior assigned to its shared words and forced deliveries.
The statement also recovers every full chronological local transmission tape
and the actual common header in every startup destination bank. -/
theorem SharedRoutePrepared.recover
    (input : SharedRoutePrepared G pin ext L D pp lp owner origin stride tab row pub before dst ib hb sb guess)
    (header : ReturnedHeaders G pin ext L w) (fixed : Block (R+1))
    (mac : Fin (R+1) → TeamOpcode.Macros w 8) (regs : Fin (R+1) → Bank w)
    (z : ∀ u, Returns route (pub u) (mac u) (regs u) (before u))
    (emitted : ∀ u, g.Emitted (src u) (readings (before u))) (fitted : ∀ u, g.Fits w (src u))
    (records : tab.records = g.records) (count : tab.count = g.dataCount+g.groups.choose 2)
    (dataCount : (D.directory pp lp).length = g.dataCount) (room : g.banks+g.stride*g.groups^2 ≤ 2^w)
    (frame : SymbolFrame g (src anchor) blocks K h decl group) :
    ∃ (H : Fin (R+1) → TeamHistory w) (f : ReturnedDelivery G pin ext L D pp lp owner origin stride H PL),
      f.table = tab ∧ f.row = row ∧ SharedWriters f g src ∧
      ext = JointHeader.exterior L (JointHeader.observed L ext fixed) (JointHeader.observed_length ..)
        (f.table.recordPayload f.row (G.assignedRows guess D pp lp
          (fun k => assignedShared g (f.receivedRows g group) k.val))) ∧
      ∀ u, (H u).history.val.2 = (z u).val.2 ∧
        JointHeader.FlatAt (header.returned u).val.2.2 (header.dest u) (JointHeader.observed L ext fixed) ∧
        (z u).val.1.flatMap TeamRAM.Event.choices =
          tableChoiceBits (H u).rows (H u).team (assignedShared g (f.receivedRows g group)) (H u).count := by
  obtain ⟨H,f,ft,fr,fb,real⟩ := exists_delivery_of_routes tab row pub mac regs before _ z input.allocated input.ordered
    input.rowFit input.teams input.widths input.base input.fields input.records dst ib hb sb input.frame input.fit
    input.capacity input.physical input.inputBefore input.written
  let writer : SharedWriters f g src := ⟨fun u => fb ▸ emitted u,fitted,ft ▸ records,ft ▸ count,room⟩
  have sub (u : Fin (R+1)) : Pins.SubstitutionAt (PL u) (guess u) (H u).initial := by
    intro j hj
    have image := (real u).2.2.1
    change j < (G.pinLayout u (ib u) (hb u) (sb u)).count at hj
    have bound := input.subBefore u
    have eq := image.before_records input.ordered (by omega : ib u+j < tab.records)
    exact (Fin.ext eq).trans (input.substituted u j hj)
  let A u := TransferBank.ofScheduled (pub u) u (ib u) (hb u) (sb u) (dst u) input.teams input.widths
    (real u).2.2.1 input.allocated input.ordered (input.base u) (input.fields u) (input.frame u) (input.fit u)
    (input.capacity u) (input.physical u) (input.inputBefore u)
  have padding : ∀ k, (L.exteriorEquiv ext).padding k = false := by
    apply (transfer_padding_iff f.word A).mp
    intro u v diff
    have zero := (real u).2.2.2.2.2.2.2.1 v (fun eq => diff (Fin.ext eq.symm))
    change (G.transferFrame u L.header (dst u)).ZeroFrom (readings (H u).initial)
      ((G.transferFrame u L.header (dst u)).usedPrefix (input.fit u) L.width v) v
    rw [input.widths]
    exact zero
  obtain ⟨common,copied⟩ := JointHeader.observed_of_returns fixed header.ibase header.hbase header.starbase header.dest
    header.args header.macros header.regs header.input f.word header.physical header.resident header.room header.returned
  let pay := f.table.recordPayload (N := R+1) f.row (G.assignedRows guess D pp lp (fun k => assignedShared g (f.receivedRows g group) k.val))
  have check : Checks L.three L.width fixed (JointHeader.headerBits (JointHeader.observed L ext fixed)
      (JointHeader.observed_length ..)) (fun _ _ _ => false) pay (L.exteriorEquiv ext) :=
    ⟨common,(JointHeader.observed_bits ..).symm,fun u v p _ => writer.returned_hops frame dataCount guess sub u v p,
      fun u v p => ((f.relay v).relay_hop_iff f.word p).mp (f.checked u v p),padding⟩
  refine ⟨H,f,ft,fr,writer,(JointHeader.exterior_unique L fixed _ _ _ pay ext).mp check,?_⟩
  intro u
  exact ⟨(real u).1,copied u,(real u).2.1.symm.trans (writer.recovered_local_tape frame dataCount u)⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end
end
end

-- CLEAN MODULE OAI.Compact.P090
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedTerminalCellOrdinals
section


/-! # Numbering the actual final cells from the returned integral site routes

A fixed public table numbers the finite product cover. Each site submits its
returned quaternion residue as a sparse lookup key. There is one table row per
actual product tile, including tiles with no final sites. No rectangular table
over the much larger binary quaternion key space is allocated.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Crossing Cover Cover.AddressCircuit Shortening Shortening.PublicCapacity
open PackedHistogram ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped Classical

variable {D q d V E w C b : ℕ} {I : Type} [Fintype I] (enum : Fin q ≃ I)
    (number : (I → Deck (d+1)) ≃ Fin C) (fit : C ≤ 2^b)

def query {Move : Type*} (v : Fin V) (j : Fin (keyWidth q (d+1))) :
    Expr (RouteRows.Pins Move q (d+1) V E w) :=
  .input (.inr (.inr (.inl (v,(keySlots q (d+1)).symm j))))

/-- The public owner table is indexed by the encoded residue, with its real
finite cell ordinal as payload. -/
noncomputable def frame (Move : Type*) [Fintype Move] :
    Frame (RouteRows.Pins Move q (d+1) V E w) (Fin V × Fin b) :=
  PackedLookup.lookup (layout (Fin q → Deck (d+1)) (Fin V)) (productKey q (d+1))
    (fun a => fixed ((number (a ∘ enum.symm)).castLE fit)) query

variable {P K : Type*} {bits : P → ℕ} (N : Pack D P bits K) {L : ℝ} (r : SiteRoutes N I d L)
    {S : Shape} (rows : Rows S N.layout) (dummy : Fin S.edges → N.layout.Site)
    (x : RouteRows.Pins (allowedMoves I L) q (d+1) S.sites S.edges w → Bool)
    (ready : RouteRows.Ready enum N r rows dummy x)

include ready in
/-- Site ownership is the public ordinal of the original terminal integral route
reduced modulo its actual final cover level. -/
theorem owner_value (v : N.layout.Site) :
    value (fun j => (frame enum number fit (allowedMoves I L)).eval x (rows.site v,j)) =
      (number (reduceMove d (r.origin v))).val := by
  let tile : Fin q → Deck (d+1) := fun i => r.origin v (enum i)
  have key : wordValue x (query (rows.site v)) = (productKey q (d+1) tile).val := by
    change value (fun j => x (.inr (.inr (.inl (rows.site v,(keySlots q (d+1)).symm j))))) = _
    have encoded : (fun j => x (.inr (.inr (.inl (rows.site v,(keySlots q (d+1)).symm j))))) =
        keyWord q (d+1) tile := funext fun j => ready.origins v _
    rw [encoded]
    rfl
  have chosen := PackedLookup.lookup_value (layout (Fin q → Deck (d+1)) (Fin S.sites))
    (productKey q (d+1)) (fun a => fixed ((number (a ∘ enum.symm)).castLE fit)) query x
    (rows.site v) tile key
  have canonical : tile ∘ enum.symm = reduceMove d (r.origin v) := by
    funext i
    simp [tile,reduceMove]
  simpa only [frame,fixed_value,canonical,Fin.val_castLE] using chosen

omit [Fintype I] in
/-- The lookup cost depends on the cell and site counts, plus their binary sort
and encoding widths. -/
theorem frame_size (Move : Type*) [Fintype Move] :
    let h := Nat.clog 2 (C+V)
    let k := keyWidth q (d+1)
    (frame (V:=V) (E:=E) (w:=w) enum number fit Move).size ≤
      2^h*((k+1+b)+((b+h)+1+k)+h^2*(24*((b+h)+1+k)+1)+b*(60*k+16*b+33)+h^2*(24*(b+h)+1)) := by
  have equivalent : (Fin q → Deck (d+1)) ≃ Fin C := (Equiv.arrowCongr enum (Equiv.refl _)).trans number
  have card := Fintype.card_congr equivalent
  rw [Fintype.card_fin] at card
  have bounds := queries_size (layout (Fin q → Deck (d+1)) (Fin V)) (fun z => fixed (productKey q (d+1) z))
    (fun z => fixed ((number (z ∘ enum.symm)).castLE fit)) (query (Move:=Move) (E:=E) (w:=w)) 1
    (by decide) (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  simpa only [frame,PackedLookup.lookup,Nat.mul_one,card,Fintype.card_fin] using bounds

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedTerminalRoutingFields
section


/-! # Final site, edge, and port fields read from the retained history

The current edge pointers and widths are the actual sparse wires of the
returned route table. The owner is obtained by the product-deck ordinal
lookup. Grouped external ports refer to retained original site IDs. The
additional site-width wires can be produced by the retained computation
alongside the site route.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Crossing Cover Cover.AddressCircuit Shortening Shortening.PublicCapacity
open Shortening.PublicEndpoints Packing.CellAddressCircuit Packing.CellAddressPhysical
open Diagonal.ExternalSew.FieldExport ParseBatchSort VPVNP.VerifierNetwork

open scoped Classical

/-- One original site number per bottom bundle and tile, in row-major order. -/
def groupRow {groups tiles : ℕ} (offset : Fin groups → ℕ) (j : Fin (groups*tiles)) : ℕ :=
  let z : Fin groups × Fin tiles := finProdFinEquiv.symm j
  offset z.1+z.2.val

theorem groupRow_pair {groups tiles : ℕ} (offset : Fin groups → ℕ) (z : Fin groups × Fin tiles) :
    groupRow offset (finProdFinEquiv z) = offset z.1+z.2.val := by simp [groupRow]

/-- The static selector for an original private description. The clipping
case makes the table total on arbitrary schedules. True bundle/tile pairs
are always within the terminal rectangle by retained-row ancestry. -/
def originalPins {groups tiles V : ℕ} (pos : 0<V) (offset : Fin groups → ℕ) (i : Fin (groups*tiles)) : Fin V :=
  if h : groupRow offset i < V then ⟨groupRow offset i,h⟩ else ⟨0,pos⟩

/-- A genuine original description selects the physical row of its surviving
site on every branch, independently of the intermediate motions. -/
theorem originalPin_value {groups tiles V : ℕ} (pos : 0<V) (offset : Fin groups → ℕ)
    (z : Fin groups × Fin tiles) (row : Fin V) (name : offset z.1+z.2.val = row.val) :
    originalPins pos offset (finProdFinEquiv z) = row := by
  have within : groupRow offset (finProdFinEquiv z) < V := (groupRow_pair offset z).trans name ▸ row.isLt
  exact Fin.ext (by rw [originalPins,dite_eq_left within]; exact (groupRow_pair offset z).trans name)

variable {D q d V E n C w b : ℕ} {I : Type} {Move σ : Type*} [Fintype I] [Fintype Move] [Fintype σ]
    (enum : Fin q ≃ I) (number : (I → Deck (d+1)) ≃ Fin C)

/-- Routed input, retained site widths, decoded cell ordinals, and the two constant references. -/
abbrev Wires (Move : Type*) (q d V E w b : ℕ) :=
  ((RouteRows.Pins Move q (d+1) V E w ⊕ (Fin V × Fin w)) ⊕ (Fin V × Fin b)) ⊕ Bool

/-- One pass through the history output and the cell catalog, retaining every sparse row. -/
noncomputable def boundFrame (cf : C ≤ 2^b) (route : Frame σ (RouteRows.Pins Move q (d+1) V E w))
    (aux : Frame σ (Fin V × Fin w)) : Frame σ (Wires Move q d V E w b) :=
  let raw := parallelFrame route aux
  let pick := Frame.initial (Sum.inl : RouteRows.Pins Move q (d+1) V E w → _ ⊕ (Fin V × Fin w))
  let compute := ((frame enum number cf Move).subst pick).withInput.subst raw
  (constants _).subst compute

def routed (i : RouteRows.Pins Move q (d+1) V E w) : Wires Move q d V E w b := .inl (.inl (.inl i))

/-- Fixed port pointers and lengths read through the two constant wires. All cable
and site values read the shared history computation. -/
def fields (vf : V ≤ 2^w) (cf : C ≤ 2^b) (portHost : Fin n → ℕ) (portBits : Fin n → ℕ) :
    Fields V E n C w b w (Wires Move q d V E w b) where
  sites := Fin.castLEEmb vf
  cells := Fin.castLEEmb cf
  owner i j := .inl (.inr (i,j))
  ptr
    | .inl (.inl i),j => routed (.inr (.inr (.inr (i,.inr (true,j)))))
    | .inl (.inr i),j => routed (.inr (.inr (.inr (i,.inr (false,j)))))
    | .inr i,j => .inr ((portHost i).testBit (w-1-j.val))
  edgeWidth i j := routed (.inr (.inr (.inr (i,.inl j))))
  auxWidth i j := .inl (.inl (.inr (i,j)))
  portWidth i j := .inr ((portBits i).testBit (w-1-j.val))

/-- The named old cable pointers, widths, holes, and dynamic final cell are obtained
from the returned route table; the auxiliary frame runs on the same assignment. -/
theorem route_represents {P K : Type*} {bits : P → ℕ} (N : Pack D P bits K) {L : ℝ} (r : SiteRoutes N I d L)
    {S : Shape} (rows : Rows S N.layout) (dummy : Fin S.edges → N.layout.Site) (portID : P ↪ Fin n)
    (vf : S.sites ≤ 2^w) (cf : C ≤ 2^b) (portHost : Fin n → ℕ) (portBits : Fin n → ℕ)
    (portAddr : ∀ p, portHost (portID p) = (rows.site (N.layout.attach p)).val)
    (portWidth : ∀ p, portBits (portID p) = bits p) (portRoom : ∀ p, portBits p < 2^w)
    (portHole : ∀ i ∉ Set.range portID, portBits i = 0)
    (route : Frame σ (RouteRows.Pins (allowedMoves I L) q (d+1) S.sites S.edges w))
    (aux : Frame σ (Fin S.sites × Fin w)) (x : σ → Bool)
    (ready : RouteRows.Ready enum N r rows dummy (route.eval x)) (size : N.layout.Site → ℕ)
    (atSite : ∀ v, value (fun j => aux.eval x (rows.site v,j)) = size v)
    (empty : ∀ i ∉ Set.range rows.site, value (fun j => aux.eval x (i,j)) = 0) :
    Packing.CellAddressPhysical.Represents N.layout (fun v => number (reduceMove d (r.origin v))) size
      rows.site rows.edge portID (fields vf cf portHost portBits)
      ((boundFrame enum number cf route aux).eval x) := by
  let Y := (boundFrame enum number cf route aux).eval x
  have raw (a : RouteRows.Pins (allowedMoves I L) q (d+1) S.sites S.edges w) :
      Y (routed a) = route.eval x a := by simp [Y,boundFrame,routed,constants_eval]
  have stage (i : Fin S.sites) (j : Fin w) : Y (.inl (.inl (.inr (i,j)))) = aux.eval x (i,j) := by
    simp [Y,boundFrame,constants_eval]
  have con (a : Bool) : Y (.inr a) = a := by simp [Y,boundFrame,constants_eval]
  have owners (i : Fin S.sites) (j : Fin b) :
      Y (.inl (.inr (i,j))) = (frame enum number cf (allowedMoves I L)).eval (route.eval x) (i,j) := by
    have selected : (Frame.initial (Sum.inl : RouteRows.Pins (allowedMoves I L) q (d+1) S.sites S.edges w →
        _ ⊕ (Fin S.sites × Fin w))).eval ((parallelFrame route aux).eval x) = route.eval x := by
      funext a; simp
    simp [Y,boundFrame,constants_eval,selected]
  change Packing.CellAddressPhysical.Represents N.layout _ size rows.site rows.edge portID _ Y
  have loc (e : N.layout.Edge) (side : Bool) :
      value (fun j => route.eval x (.inr (.inr (.inr (rows.edge e,.inr (side,j)))))) =
        (rows.site (if side then N.layout.src e else N.layout.dst e)).val :=
    (ready.names.addresses _ _).trans (congrArg Fin.val (storedSite_occupied ..))
  have edge (e : N.layout.Edge) :
      value (fun j => route.eval x (.inr (.inr (.inr (rows.edge e,.inl j))))) = N.layout.width e :=
    (ready.names.widths _).trans (Packing.Names.width_slot ..)
  constructor
  · intro v
    simpa only [fields,Function.comp_def,owners,Fin.castLEEmb_apply,Fin.val_castLE] using owner_value enum number cf N r rows dummy (route.eval x) ready v
  · intro e; simpa [fields,Function.comp_def,raw] using loc e true
  · intro e; simpa [fields,Function.comp_def,raw] using loc e false
  · intro p
    simp only [fields,Function.comp_def,con,ParseRecords.bigValue_testBit,Fin.castLEEmb_apply,Fin.val_castLE]
    rw [portAddr,Nat.mod_eq_of_lt ((rows.site (N.layout.attach p)).isLt.trans_le vf)]
  · intro e; simpa only [fields,Function.comp_def,raw] using edge e
  · intro v; simpa only [fields,Function.comp_def,stage] using atSite v
  · intro p
    simp only [fields,Function.comp_def,con,ParseRecords.bigValue_testBit]
    rw [Nat.mod_eq_of_lt (portRoom (portID p)),portWidth]
  · intro i hi
    have val := (ready.names.widths i).trans (Packing.Names.unused_row N.layout rows.edge dummy i hi).2.2
    simpa only [fields,Function.comp_def,raw] using val
  · intro i hi; simpa only [fields,Function.comp_def,stage] using empty i hi
  · intro i hi
    simp only [fields,Function.comp_def,con,ParseRecords.bigValue_testBit]
    rw [Nat.mod_eq_of_lt (portRoom i),portHole i hi]

omit [Fintype I] in
/-- The sparse cell lookup is shared across all current endpoints. -/
theorem boundFrame_size (cf : C ≤ 2^b) (route : Frame σ (RouteRows.Pins Move q (d+1) V E w))
    (aux : Frame σ (Fin V × Fin w)) :
    (boundFrame enum number cf route aux).size ≤ route.size+aux.size+(frame (V:=V) (E:=E) (w:=w) enum number cf Move).size+2 := by
  simp only [boundFrame,Frame.subst_size,Frame.withInput_size,parallelFrame_size,Frame.initial_size,Nat.zero_add]
  exact Nat.add_le_add_left (constants_size _) _

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedRoutingOccupiedOffsets
section


/-! # Receiving offsets from the physical private-placement return

The private table stores the checked original cell owner and its prefix of earlier
descriptions. The live table stores the exact offset in the cell's supplied bank. The
same public bound therefore controls every meaningful operand of the native directory
pass, including when multiple old sites move to one cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA
open scoped Classical


variable {D s m n C d k w J A : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable {σ : Type*} [Fintype σ]

set_option maxHeartbeats 1200000 in
/-- All native occupied slot words satisfy the actual cell-bank capacity. No bound
is imposed on values of unrelated RAM words outside these two arrays. -/
theorem Image.occupied_offsets (N : Network D P bits) (cell : N.Site → Fin C) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (F : Fields s m n C d k w σ) {x : σ → Bool}
    (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (original : Fin J → N.Site) (live : Fin A → P)
    (head origin desc gap extent : ℕ) (before after : ℕ → ℕ)
    (h : Image F (siteID ∘ original) (portID ∘ live) x origin before)
    (run : (privateLayout head origin m C J desc gap).Image before J after)
    (cap : ∀ c, suppliedSize N cell c+gap+J*desc ≤ extent) :
    let b := bases origin m C J
    (∀ j < J, (Directory.ISA.placement after b.privatePairs j).2 ≤ extent) ∧
      ∀ a < A, (Directory.ISA.placement after b.livePairs a).2 ≤ extent := by
  intro b
  let q := privateLayout head origin m C J desc gap
  have facts := h.placed N cell aux siteID edgeID portID F net code fit original live origin before
  constructor
  · intro j hj
    let i : Fin J := ⟨j,hj⟩
    let c := cell (original i)
    have owner : q.owner before j = c.val := by
      simpa only [q,privateLayout,PrivatePlacement.Layout.owner,Directory.ISA.placement,Nat.mul_comm 2 j]
        using congrArg Prod.fst (facts.1 i)
    have counts := facts.2.1 c
    have sup : q.supplied = b.supplied := by dsimp [b,q,privateLayout,bases,PrivatePlacement.Layout.supplied]; omega
    have val := run.slots j hj
    change after (q.raw+2*j+1) = before (q.supplied+q.owner before j)+gap+
      PrivatePlacement.prefixCounts (q.owner before) desc j (q.owner before j) at val
    rw [owner,sup,counts] at val
    have earlier := (prefix_le (q.owner before) desc j c.val).trans (Nat.mul_le_mul_right desc hj.le)
    change after (q.raw+j*2+1) ≤ extent
    rw [Nat.mul_comm j 2,val]
    exact (Nat.add_le_add_left earlier _).trans (cap c)
  · intro a ha
    let i : Fin A := ⟨a,ha⟩
    let p := live i
    let c := cell (N.attach p)
    have beforeSlot := congrArg Prod.snd (facts.2.2.2 i)
    have same := run.outside (b.livePairs+a*2+1)
      (fun j hj => by dsimp [b,privateLayout,bases]; omega)
      (Or.inr (by dsimp [b,privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied]; omega))
    have bound := CellSlabs.end_le_capacity (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c)
      (Sum.inr ⟨p,rfl⟩)
    let port : Supplied N cell c := .inr ⟨p,rfl⟩
    let pos := CellSlabs.start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) port
    have bound' : pos + suppliedWidth N cell c port ≤ suppliedSize N cell c := by
      unfold suppliedSize
      convert! bound using 1
      congr 2
      exact Subsingleton.elim _ _
    change after (b.livePairs+a*2+1) ≤ extent
    change before (b.livePairs+a*2+1) = pos at beforeSlot
    rw [same,beforeSlot]
    exact (Nat.le_add_right ..).trans (bound'.trans (by have := cap c; omega))

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0370x0
section


-- SOURCE OAI.Computability.BorderVNP.PackedRoutingCost
section
/-! # Sparse public cost of all routing, placement, and owned-cell output wires

The three batched table operations and their sorts use the sparse physical row
capacities. The extra cost is linear in that capacity, times a cubic polynomial
in the pointer and word lengths. No bit-expanded cable directory is scanned.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open CellAddressCircuit CellAddressViews GeometryFrameEncoding VPVNP.VerifierNetwork
open scoped Classical

variable {s m n C d k w J A o L R : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

theorem lookup_poly {x y z : ℕ} (hx : x ≤ L) (hy : y ≤ L) (hz : z ≤ L) :
    ((x+1+y)+((y+z)+1+x)+z^2*(24*((y+z)+1+x)+1)+y*(60*x+16*y+33)+z^2*(24*(y+z)+1)) ≤
      500*(L+1)^3 := by
  calc
    _ ≤ ((L+1+L)+((L+L)+1+L)+L^2*(24*((L+L)+1+L)+1)+L*(60*L+16*L+33)+L^2*(24*(L+L)+1)) := by gcongr
    _ ≤ _ := by nlinarith only [Nat.zero_le (L^3),Nat.zero_le (L^2),Nat.zero_le L]

theorem sort_poly {x y z : ℕ} (hx : x ≤ L) (hy : y ≤ L) (hz : z ≤ L) :
    ((x+y)*(30*x+8)+((y+z)+1+x)+z^2*(24*((y+z)+1+x)+1)+y*(60*x+40*y+63)+z^2*(24*(y+z)+1)) ≤
      500*(L+1)^3 := by
  calc
    _ ≤ ((L+L)*(30*L+8)+((L+L)+1+L)+L^2*(24*((L+L)+1+L)+1)+L*(60*L+40*L+63)+L^2*(24*(L+L)+1)) := by gcongr
    _ ≤ _ := by nlinarith only [Nat.zero_le (L^3),Nat.zero_le (L^2),Nat.zero_le L]

theorem padded {x : ℕ} (h : x ≤ R) (pos : 0 < R) : 2^(Nat.clog 2 x) ≤ 2*R := by
  by_cases hx : x=0
  · subst x; simp; omega
  · exact (TeamSorting.padding_lt_twice (Nat.pos_of_ne_zero hx)).le.trans (by omega)

set_option maxHeartbeats 500000 in
/-- Explicit joint bound for the real output frame, including extra original-box
and cell marker rows. R bounds the sum of static site, edge, cell, port and original
row capacities; L bounds the largest word width and the binary sorting logarithm. -/
theorem full_size_le (hk : k ≤ w) (old : Fin J → Fin s) (ports : Fin A → Fin n)
    (rest : Frame σ (Outputs o w)) (rows : 1+CellAddressCircuit.count s m n C+J+A ≤ R)
    (widths : d ≤ L ∧ k ≤ L ∧ w ≤ L ∧ Nat.clog 2 R ≤ L) :
    (full F hk old ports (withPrivateViews F old rest)).size ≤ rest.size + 15000*R*(L+1)^3 := by
  obtain ⟨hd,hk',hw,log⟩ := widths
  let unit := R*(L+1)^3
  have baseRows : 1+(((m+C)+(s+C))+(((m+m)+n)+C))+J+A ≤ R := rows
  have p : 0 < R := by omega
  have lrows : s+(m+m+n) ≤ R := by omega
  have arows : CellAddressCircuit.count s m n C ≤ R := by omega
  have qrows : C+(m+m+n) ≤ R := by omega
  have logBound (x : ℕ) (hx : x ≤ R) := (Nat.clog_mono_right 2 hx).trans log
  have label : labelBound s m n d k ≤ 1000*unit := by
    unfold labelBound
    exact (Nat.mul_le_mul (padded lrows p) (lookup_poly hd hk' (logBound _ lrows))).trans (by dsimp [unit]; ring_nf; rfl)
  have address : gateBound s m n C d k w ≤ 2001*unit := by
    have part := Nat.mul_le_mul (padded arows p) (sort_poly hk' hw (logBound _ arows))
    have part' : 2*R*(500*(L+1)^3) = 1000*unit := by unfold unit; ring
    have up : 1 ≤ unit := Nat.mul_pos p (by positivity : 0 < (L+1)^3)
    dsimp only [gateBound]
    rw [part'] at part
    omega
  have source := CellAddressViews.frame_size F
  simp only [View,End,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at source
  have viewRows : m+m+n+(s+3*C) ≤ R := by omega
  have poly₁ : w*(60*k+16) ≤ 100*(L+1)^3 :=
    (Nat.mul_le_mul hw (by omega : 60*k+16 ≤ 60*L+16)).trans (by nlinarith only [Nat.zero_le (L^3),Nat.zero_le (L^2),Nat.zero_le L])
  have viewCost := Nat.mul_le_mul viewRows poly₁
  have scale (c : ℕ) : R*(c*(L+1)^3) = c*unit := by unfold unit; ring
  rw [scale] at viewCost
  have src : (CellAddressViews.frame F).size ≤ 3101*unit := by
    rw [Nat.mul_assoc (m+m+n+(s+3*C))] at source
    omega
  have lab := (labels_size F).trans label
  have off := SuppliedOffsets.frame_size F
  have qt := Nat.mul_le_mul (padded qrows p) (lookup_poly hk' hw (logBound _ qrows))
  have qr : 2*R*(500*(L+1)^3) = 1000*unit := by unfold unit; ring
  rw [qr] at qt
  have sub : w*(100*(w+1)) ≤ 100*(L+1)^3 :=
    (Nat.mul_le_mul hw (by omega : 100*(w+1) ≤ 100*(L+1))).trans (by nlinarith only [Nat.zero_le (L^3),Nat.zero_le (L^2),Nat.zero_le L])
  have qc := Nat.mul_le_mul (show m+m+n+C ≤ R by omega) sub
  rw [scale] at qc
  have offsets : (SuppliedOffsets.frame F).size ≤ 5201*unit := by
    dsimp only at off
    rw [Nat.mul_assoc (m+m+n+C)] at off
    omega
  have ft := tail_size F hk old ports
  have tw : count m C J A ≤ 2*R := by unfold count; omega
  have oneWord : w ≤ (L+1)^3 := by nlinarith only [hw,Nat.zero_le (L^2),Nat.zero_le (L^3)]
  have bits := Nat.mul_le_mul tw oneWord
  have two : 2*R*(L+1)^3 = 2*unit := by unfold unit; ring
  rw [two] at bits
  have cb := CableTriples.frame_size F hk (le_refl w)
  have cm : m*3 ≤ R := by omega
  have per : w*(30*k+30*w+11) ≤ 100*(L+1)^3 :=
    (Nat.mul_le_mul hw (by omega : 30*k+30*w+11 ≤ 60*L+11)).trans (by nlinarith only [Nat.zero_le (L^3),Nat.zero_le (L^2),Nat.zero_le L])
  have cc := Nat.mul_le_mul cm per
  rw [scale] at cc
  rw [Nat.mul_assoc (m*3)] at cb
  simp only [full,withPrivateViews,GeometryOutput.prepend_size,privateViews_size]
  rw [show 15000*R*(L+1)^3 = 15000*unit by unfold unit; ring]
  omega

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedRoutingCompiled
section
/-! # Native routing export on the output of the actual compressed history

The public geometry history runs once, followed by the two hardwired sewing
constants and the full routing/placement frame. Only the underlying profile
pins of the history are inputs to the native advice interpreter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open VPVNP VPVNP.VerifierNetwork VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open RoutingISA GeometryAdvice GeometryFrameEncoding DiagonalResidueRAM ParseBatchSort CellAddressCircuit

variable {s m n C d k w J A o u W : ℕ} {σ γ : Type*} [Fintype σ] [Fintype γ]
    (F : Fields s m n C d k w σ)

/-- Select the precise compiled image from all native result words. -/
theorem of_packed_words (hk : k ≤ w) (width : w ≤ W) (old : Fin J → Fin s) (ports : Fin A → Fin n)
    (rest : Frame σ (Outputs o w)) (y : σ → Bool) (origin : ℕ) (mz : Memory W)
    (raw : ∀ i : Fin (m*3+(count m C J A+o)), mz (origin+i.val) =
      word W (value fun j => (full F hk old ports rest).eval y (.inl (i,j)))) :
    Image F old ports y origin (readings mz) ∧
      ∀ i : Fin o, mz (origin+m*3+count m C J A+i.val) = word W (value fun j => rest.eval y (.inl (i,j))) := by
  have convert (v : Fin w → Bool) : (word W (value v)).val = value v :=
    word_val _ _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) width))
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i c
    have a := raw ((CableTriples.index i c).castAdd _)
    simp only [full,GeometryOutput.prepend_first,Fin.val_castAdd,CableTriples.index_val] at a
    simpa only [readings,Nat.add_assoc] using ((congrArg Fin.val a).trans (convert _)).trans
      (CableTriples.frame_value F hk le_rfl y i c)
  · intro col
    have a := raw (Fin.natAdd (m*3) ((order col).castAdd o))
    simp only [full,GeometryOutput.prepend_rest,GeometryOutput.prepend_first,Fin.val_castAdd,Fin.val_natAdd] at a
    simpa only [readings,bases,Nat.add_assoc] using ((congrArg Fin.val a).trans (convert _)).trans
      (tail_value F hk old ports y col)
  · intro i
    simpa only [full,GeometryOutput.prepend_rest,Fin.val_natAdd,Nat.add_assoc] using
      raw (Fin.natAdd (m*3) (Fin.natAdd (count m C J A) i))

/-- Run the selected sparse history and every downstream routing word in the same
native gate program. The history's output fields are derived from its profile bits. -/
theorem history_export_runs (hk : k ≤ w) (width : w ≤ W) (old : Fin J → Fin s) (ports : Fin A → Fin n)
    (rest : Frame σ (Outputs o w)) (history : Frame γ σ) (pins : γ → (Fin u ⊕ Fin 0) ⊕ Bool) (x : Fin u → Bool)
    (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8) (s0 : Bank W) (m0 : Memory W)
    (f : BroadcastFrame) (st : Stripe) (L : Pins.Layout) (P : Pins.ProcessorFields L)
    (l : GeometryOutput.Layout) (base start : ℕ) (src : Fin u → ℕ)
    (fit : f.Fits W (pub 0).val) (space : st.Fits f W (pub 0).val) :
    let program := (full F hk old ports rest).subst history
    let t := compile program pins
    let input := fun i => (pins i).elim (Sum.elim x Fin.elim0) id
    let y := history.eval input
    GeometryOutput.Placement pub l base start st.dense src t → PhysicalInput pub m0 f st L P l base start src t x →
    rest.eval y (.inr ()) = true →
    ∃ es z mz, Runs pub mac reconstruct s0 m0 es z mz ∧
      traceCost es ≤ GeometryAdvice.cost W u t.size (m*3+(count m C J A+o)) w ∧
      Image F old ports y l.dest (readings mz) ∧
      (∀ i : Fin o, mz (l.dest+m*3+count m C J A+i.val) = word W (value fun j => rest.eval y (.inl (i,j)))) ∧
      ∀ addr, addr < base → addr < start → addr < l.temp → addr < l.dest → addr < st.dense → mz addr = m0 addr := by
  intro program t input y place phys valid
  have good : GeometryOutput.validBit t (Sum.elim x Fin.elim0) = true := by
    rw [GeometryOutput.compiled_valid]
    simpa only [program,Frame.subst_eval,full,GeometryOutput.prepend_valid] using valid
  obtain ⟨es,z,mz,run,ct,_,out⟩ := reconstruct_runs pub mac s0 m0 f st L P l base start src t x fit space place phys good
  have raw (i : Fin (m*3+(count m C J A+o))) : mz (l.dest+i.val) =
      word W (value fun j => (full F hk old ports rest).eval y (.inl (i,j))) := by
    apply (out.words i).trans
    apply congrArg (word W)
    apply congrArg value
    funext j
    exact (bit_eval program pins i j _).trans (Frame.subst_eval ..)
  obtain ⟨image,remaining⟩ := of_packed_words F hk width old ports rest y l.dest mz raw
  exact ⟨es,z,mz,run,ct,image,remaining,fun addr ha hb hc hd he =>
    (out.outside addr (Or.inl ha) (Or.inl hb) (Or.inl hc) (Or.inl hd)).trans (st.image_outside m0 (Or.inl he))⟩

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedRoutingSewn
section
/-! # Export of the genuine final sewn network from its measured public history

The static exterior rectangle supplies exactly four possible interval rows per
original grid block. Only occupied pieces have positive width. The original site
pins are fixed across histories, while their present owners come from the shared
history's output. No new guesses are introduced by the routing export.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddressCircuit CellAddressPhysical Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport
open VPVNP VPVNP.VerifierNetwork VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open RoutingISA GeometryAdvice GeometryFrameEncoding DiagonalResidueRAM

variable {D s old n C d k w J o u W : ℕ} {σ γ : Type*} [Fintype σ] [Fintype γ]

/-- The native output represents the physical grouped and sewn network, with both
interior and exterior cables in the checked ordinal order and every free port in
team-major order. Only the previous (pre-sewing) sparse history is required. -/
theorem sewn_export_runs (p : Params) (hp : p.Valid) {A P₀ : Type} {bits : A → ℕ}
    (N : Network D A bits) (lane : P₀ ↪ Σ a, Fin (bits a))
    {phys : PublicPort p.R p.processors p.literal p.link ≃ P₀} (hosts : BlockHosts (FineView.layout N lane) phys p.g)
    (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
    (edgeID : N.Edge ↪ Fin old) (portID : A ↪ Fin n)
    (F : Fields s old n C d k w σ) (source : Frame γ σ) (name : ℕ → ℕ → ℕ)
    (hostNames : ∀ (t : Fin (p.R+1)) i, i < p.sites → name t.val i = (F.sites (siteID (hosts.host (t,i)))).val)
    (groupFits : p.g < 2^w) (hk : k ≤ w) (width : w ≤ W) (oldPins : Fin J → Fin s)
    (rest : Frame (σ ⊕ Bool) (Outputs o w)) (pins : γ → (Fin u ⊕ Fin 0) ⊕ Bool) (x : Fin u → Bool)
    (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8) (s0 : Bank W) (m0 : Memory W)
    (f : BroadcastFrame) (st : Stripe) (L : Pins.Layout) (P : Pins.ProcessorFields L)
    (l : GeometryOutput.Layout) (base start : ℕ) (src : Fin u → ℕ)
    (fit : f.Fits W (pub 0).val) (space : st.Fits f W (pub 0).val) :
    let M := finalLayout p hosts
    let B := fields F p name
    let hist := withSewnFields source
    let t := compile ((full B hk oldPins id rest).subst hist) pins
    let input := fun i => (pins i).elim (Sum.elim x Fin.elim0) id
    let y := hist.eval input
    Represents N cell aux siteID edgeID portID F (source.eval input) →
    GeometryOutput.Placement pub l base start st.dense src t → PhysicalInput pub m0 f st L P l base start src t x →
    rest.eval y (.inr ()) = true →
      Represents M cell aux siteID (mergedEdges p hp edgeID) finProdFinEquiv.toEmbedding B y ∧
      ∃ es z mz, Runs pub mac reconstruct s0 m0 es z mz ∧
        traceCost es ≤ GeometryAdvice.cost W u t.size ((old+p.slots)*3+(count (old+p.slots) C J ((p.R+1)*p.sites)+o)) w ∧
        Image B oldPins id y l.dest (readings mz) ∧
        (∀ i : Fin o, mz (l.dest+(old+p.slots)*3+count (old+p.slots) C J ((p.R+1)*p.sites)+i.val) =
          word W (ParseBatchSort.value fun j => rest.eval y (.inl (i,j)))) ∧
        ∀ addr, addr < base → addr < start → addr < l.temp → addr < l.dest → addr < st.dense → mz addr = m0 addr := by
  intro M B hist t input y before place actual valid
  exact ⟨frame_represents p hp N lane hosts cell aux siteID edgeID portID F source input before name hostNames groupFits,
    history_export_runs B hk width oldPins id rest hist pins x pub mac s0 m0 f st L P l base start src fit space
      place actual valid⟩

/-- The same history is charged once when appended to the actual full export, with
all private-marker and original staging outputs. -/
theorem sewn_export_size {s old n C d k w J o L R : ℕ} (p : Params)
    (F : Fields s old n C d k w σ) (source : Frame γ σ) (name : ℕ → ℕ → ℕ) (hk : k ≤ w)
    (oldPins : Fin J → Fin s) (rest : Frame (σ ⊕ Bool) (Outputs o w))
    (rows : 1+CellAddressCircuit.count s (old+p.slots) ((p.R+1)*p.sites) C+J+((p.R+1)*p.sites) ≤ R)
    (widths : d ≤ L ∧ k ≤ L ∧ w ≤ L ∧ Nat.clog 2 R ≤ L) :
    let B := fields F p name
    ((full B hk oldPins id (withPrivateViews B oldPins rest)).subst (withSewnFields source)).size ≤
      source.size+2+rest.size+15000*R*(L+1)^3 := by
  intro B
  rw [Frame.subst_size]
  exact (Nat.add_le_add (withSewnFields_size source) (full_size_le B hk oldPins id rest rows widths)).trans (by omega)

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalRoutingReturn
section
/-! # Routing and delivery arrays at the end of a native history evaluation

The table interpreter reads the reserved profile, computes the history
state once and runs the routing fields on those same wires. Its actual
output words therefore give the physical image at the allocated base.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA GeometryFrameEncoding VerifierNetwork Packing
open DiagonalResidueRAM RoutingOutputs CellAddressCircuit ParseBatchSort

variable {X Y Z V : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype V]
    {active reserve s m n C d k w J A o W : ℕ}

/-- Shared field and row computations appended once to the final history state. -/
noncomputable def terminalEmitter (F : Fields s m n C d k w Z) (hk : k ≤ w)
    (old : Fin J → Fin s) (ports : Fin A → Fin n) (rest : VerifierNetwork.Frame Z (Outputs o w))
    (source : VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ V) Z) :=
  ((full F hk old ports rest).select Sum.inl).subst source

/-- A returning concrete geometry evaluation produces all physically addressed
routing outputs and preserves the ordinary frame and lower live inputs. -/
theorem GeometryReturn.routing_image
    (history : VerifierNetwork.Frame (X ⊕ Y) (V ⊕ Unit)) (order : Y ≃ Fin active) (fit : active ≤ reserve)
    (F : Fields s m n C d k w Z) (hk : k ≤ w) (hw : w ≤ W)
    (old : Fin J → Fin s) (ports : Fin A → Fin n) (rest : VerifierNetwork.Frame Z (Outputs o w))
    (source : VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ V) Z)
    (x : X → Bool) (word : Fin reserve → Bool)
    {pub : Arg → Word W} {mac : TeamOpcode.Macros W 8} {bank after : Bank W} {mem result : Memory W}
    {fresh dest clock : ℕ} {es : List (TeamRAM.Event W)} :
    let emit := terminalEmitter F hk old ports rest source
    let v := fun j => history.eval (Sum.elim x (readProfile order fit word)) (.inl j)
    let y := source.eval (Sum.elim (Sum.elim x word) v)
    GeometryReturn pub mac bank mem fresh dest clock (emittedWords history order fit emit x word) es after result →
      Runs pub mac GeometryAdvice.reconstruct bank mem es after result ∧ traceCost es ≤ clock ∧
      Image F old ports y dest (readings result) ∧
      (∀ i : Fin o, result (dest+m*3+RoutingOutputs.count m C J A+i.val) =
        DiagonalResidueRAM.word W (value fun j => rest.eval y (.inl (i,j)))) ∧
      ∀ a < fresh, result a = mem a := by
  intro emit v y run
  have raw (i : Fin (m*3+(RoutingOutputs.count m C J A+o))) : result (dest+i.val) =
      DiagonalResidueRAM.word W (value fun j => (full F hk old ports rest).eval y (.inl (i,j))) := by
    apply Fin.ext
    rw [word_val _ _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide : 0<2) hw))]
    simpa only [emit,emittedWords,terminalEmitter,VerifierNetwork.Frame.subst_eval,VerifierNetwork.Frame.select_eval,
      v,y,readings] using run.words i
  obtain ⟨image,other⟩ := of_packed_words F hk hw old ports rest y dest result raw
  exact ⟨run.run,run.time,image,other,run.preserved⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryRoutingImage
section
/-! # The routed sparse memory image for each accepted original history

The terminal emitter writes cable triples, source and destination offsets, private and
live pairs, and the remaining public output words. The physical prefix produces those
arrays on the very same path that reads the chosen original pack history.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM VerifierNetwork RoutingISA RoutingISA.Evaluator GeometryFrameEncoding
open Shortening.Adaptive Packing Packing.RoutingOutputs DiagonalResidueRAM ParseBatchSort

variable {s m n c d k b j a o : ℕ} {Z : Type*} [Fintype Z]

/-- The full routing word emitter, sharing the single guard already computed by the public
history circuit. Selecting its word wires costs zero gates. -/
noncomputable def routingEmitter (F : CellAddressCircuit.Fields s m n c d k b Z) (hk : k ≤ b)
    (old : Fin j → Fin s) (ports : Fin a → Fin n) (rest : VerifierNetwork.Frame Z (Outputs o b)) :
    VerifierNetwork.Frame Z (Fin (m*3+(RoutingOutputs.count m c j a+o)) × Fin b) := (full F hk old ports rest).select Sum.inl

variable {K T reserve W : ℕ} {A : ℕ → Type*} {V G : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (G i)]
variable {X : Type*} [Fintype X]

set_option maxHeartbeats 950000 in
/-- The row image, exact array of remaining public words, and surviving low-memory data
of every complete native prefix agree with the terminal state of the unique original pack
history. Each true private substitution is counted exactly once at the physical reader. -/
theorem bounded_routing_images (epoch : ∀ i, (Fin K → A i) → ProfileSum (A (i+1)))
    (good : ∀ i, A i → Prop) (closed : Capacity.Closed (outerSystem T epoch) good)
    (leaf : {v // good 0 v}) (C : Codec (Capacity.restrict (outerSystem T epoch) good closed) G)
    (rep : Represents A V) (steps : Steps K T V G) (correct : LocalCorrect C (fun i z v => rep i z v.val) steps)
    (bottom : VerifierNetwork.Frame X (V 0)) (x : X → Bool) (base : rep 0 (bottom.eval x) leaf.val)
    (widths : ℕ → ℕ) (order : ∀ i, G i ≃ Fin (widths i)) (fit : broadcastWidth K widths T ≤ reserve)
    (F : CellAddressCircuit.Fields s m n c d k b ((X ⊕ Fin reserve) ⊕ V T)) (hk : k ≤ b) (hb : b ≤ W)
    (old : Fin j → Fin s) (ports : Fin a → Fin n) (rest : VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ V T) (Outputs o b))
    (body : Code) (guesses : ℕ) (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8) (bank : Bank W) (mem : Memory W)
    (time dest : ℕ) (word : Fin reserve → Bool) {resident : (Fin guesses → Bool) → Memory W → Prop} :
    let hist := compile steps T le_rfl (repeatLeaf K bottom T)
    let ord := broadcastOrder K widths order T
    let ok := validProfile ord fit (fun g => hist.eval (Sum.elim x g) (.inr ()) = true) word
    let emit := routingEmitter F hk old ports rest
    let accepted := acceptedOuterBounded epoch good closed leaf C rep steps correct bottom x base
    let E := acceptedBroadcastOfEquiv ord fit _ accepted
    ProfilePaths body guesses pub mac bank mem ok time dest (emittedWords hist ord fit emit x word) resident →
    (Nonempty (Returns body pub mac bank mem) ↔ ∃! q, (E q).val = word) ∧
    ∀ q, (E q).val = word → ∃ z : V T → Bool, rep T z ((packHistory leaf.val epoch T).term q) ∧
      ∃ R : (Fin guesses → Bool) ≃ Returns body pub mac bank mem, ∀ g,
        let v := R g
        let y := Sum.elim (Sum.elim x word) z
        v.val.1.flatMap TeamRAM.Event.choices = List.ofFn g ∧ traceCost v.val.1 ≤ time ∧ signedWeight v.val.1 = 1 ∧
        Image F old ports y dest (readings v.val.2.2) ∧
        (∀ i : Fin o, v.val.2.2 (dest+m*3+RoutingOutputs.count m c j a+i.val) = DiagonalResidueRAM.word W
          (value fun t => rest.eval y (.inl (i,t)))) ∧ resident g v.val.2.2 := by
  intro hist ord ok emit accepted E paths
  obtain ⟨exactly,hs⟩ := bounded_history_paths epoch good closed leaf C rep steps correct bottom x base widths order fit
    emit body guesses pub mac bank mem time dest word paths
  refine ⟨exactly,fun q eq => ?_⟩
  obtain ⟨z,represented,R,eff⟩ := hs q eq
  refine ⟨z,represented,R,fun g => ?_⟩
  let y := Sum.elim (Sum.elim x word) z
  have raw (i : Fin (m*3+(RoutingOutputs.count m c j a+o))) : (R g).val.2.2 (dest+i.val) = DiagonalResidueRAM.word W
      (value fun t => (full F hk old ports rest).eval y (.inl (i,t))) := by
    apply Fin.ext
    rw [word_val _ _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide : 0<2) hb))]
    simpa only [emit,routingEmitter,Frame.select_eval,y,readings] using (eff g).2.2.2 i
  have img := of_packed_words F hk hb old ports rest y dest (R g).val.2.2 raw
  exact ⟨(eff g).1,(eff g).2.1,(eff g).2.2.1,img.1,img.2,paths.memory (R g) g (eff g).1⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedRoutingOwnedArrays
section
/-! # Native original-box and owned-cell operands following the live placement rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddressCircuit CellAddressPhysical CellAddresses GeometryFrameEncoding
open VPVNP.BurstRAM VPVNP.VerifierNetwork RoutingISA DiagonalResidueRAM ParseBatchSort

variable {D s m n C d k w J A o W : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ) {x : σ → Bool}
variable (net : Represents N cell aux siteID edgeID portID F x)
variable (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)

include net fit

/-- Every appended field occupies the address read by the original-box and owned-cell
native row producers. The output hypothesis is the remaining word array from export_runs. -/
theorem owned_words (old : Fin J → N.Site) (rest : Frame σ (Outputs o w)) (origin : ℕ) (mz : Memory W)
    (width : w ≤ W) (out : ∀ i : Fin ((C+(J+C))+o), mz (origin+m*3+count m C J A+i.val) =
      word W (value fun j => (withPrivateViews F (siteID ∘ old) rest).eval x (.inl (i,j)))) :
    let first := (bases origin m C J).livePairs+2*A
    (∀ c : Fin C, readings mz (first+c.val) = guessedSize N cell c+siteSize N cell c aux) ∧
    (∀ i : Fin J, readings mz (first+C+i.val) = siteBase N cell (cell (old i)) siteID aux ⟨old i,rfl⟩) ∧
      ∀ c : Fin C, readings mz (first+C+J+c.val) = guessedSize N cell c := by
  intro first
  have val (i : Fin (C+(J+C))) : readings mz (first+i.val) =
      value (fun j => (privateViews F (siteID ∘ old)).eval x (i,j)) := by
    have raw := out (i.castAdd o)
    simp only [withPrivateViews,GeometryOutput.prepend_first,Fin.val_castAdd] at raw
    have exactWord := (congrArg Fin.val raw).trans
      (word_val _ _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide : 0<2) width)))
    change (mz (first+i.val)).val = _
    have start : first = origin+m*3+count m C J A := by dsimp [first,bases,count]; omega
    rwa [start]
  refine ⟨fun c => ?_,fun i => ?_,fun c => ?_⟩
  · exact (val (c.castAdd (J+C))).trans (privateViews_wires F N cell aux siteID edgeID portID net fit _ c)
  · simpa only [Fin.val_natAdd,Fin.val_castAdd,Nat.add_assoc] using
      (val (Fin.natAdd C (i.castAdd C))).trans (privateViews_site F N cell aux siteID edgeID portID net fit old i)
  · simpa only [Fin.val_natAdd,Nat.add_assoc] using
      (val (Fin.natAdd C (Fin.natAdd J c))).trans (privateViews_internal F N cell aux siteID edgeID portID net fit _ c)

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedRoutingControls
section
/-! # Publishing the secondary task controls from the geometry advice

Each bit of a length-dependent control word references one of the same two
constant wires already present in the public sewing stage. Thus the allocation
addresses in the controls do not influence the length of the compiled gate
program. The fixed RAM interpreter places the vector immediately after the
owned-cell and original-site views.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open VPVNP VPVNP.VerifierNetwork VPVNP.BurstRAM GeometryFrameEncoding ParseBatchSort
open ParseBatchCounts (numberWords value_encode)
open CellAddressCircuit Diagonal.ExternalSew.FieldExport RoutingISA DiagonalResidueRAM

variable {σ γ : Type*} [Fintype σ] [Fintype γ] {s m n C d k w J A v o W u : ℕ}

/-- Only constant output references depend on the control-word values. -/
noncomputable def controlWords (controls : Fin v → Fin (2^w)) : Frame (σ ⊕ Bool) (Fin v × Fin w) :=
  Frame.initial fun ij => .inr ((numberWords w).symm (controls ij.1) ij.2)

/-- Prefix the caller's remaining results with the control words without adding gates. -/
noncomputable def withControls (controls : Fin v → Fin (2^w)) (rest : Frame (σ ⊕ Bool) (Outputs o w)) :
    Frame (σ ⊕ Bool) (Outputs (v+o) w) :=
  rest.withInput.select (Sum.elim
    (fun p => Fin.addCases (fun i => Sum.inl (.inr ((numberWords w).symm (controls i) p.2)))
      (fun i => Sum.inr (.inl (i,p.2))) p.1) (fun j => Sum.inr (.inr j)))

@[simp] theorem withControls_first (controls : Fin v → Fin (2^w)) (rest : Frame (σ ⊕ Bool) (Outputs o w))
    (y : σ ⊕ Bool → Bool) (i : Fin v) (j : Fin w) :
    (withControls controls rest).eval y (.inl (i.castAdd o,j)) = (controlWords controls).eval y (i,j) := by
  simp [withControls,controlWords]

@[simp] theorem withControls_rest (controls : Fin v → Fin (2^w)) (rest : Frame (σ ⊕ Bool) (Outputs o w))
    (y : σ ⊕ Bool → Bool) (i : Fin o) (j : Fin w) :
    (withControls controls rest).eval y (.inl (Fin.natAdd v i,j)) = rest.eval y (.inl (i,j)) := by simp [withControls]

@[simp] theorem withControls_valid (controls : Fin v → Fin (2^w)) (rest : Frame (σ ⊕ Bool) (Outputs o w))
    (y : σ ⊕ Bool → Bool) : (withControls controls rest).eval y (.inr ()) = rest.eval y (.inr ()) := by
  simp [withControls]

@[simp] theorem withControls_size (controls : Fin v → Fin (2^w)) (rest : Frame (σ ⊕ Bool) (Outputs o w)) :
    (withControls controls rest).size = rest.size := rfl

/-- The wired reference is interpreted as the exact unsigned length-dependent word. -/
theorem control_value (source : Frame γ σ) (y : γ → Bool) (controls : Fin v → Fin (2^w)) (i : Fin v) :
    value (fun j => (controlWords controls).eval ((withSewnFields source).eval y) (i,j)) = (controls i).val := by
  simp only [controlWords,Frame.initial_eval,withSewnFields,Frame.subst_eval,constants_eval,Sum.elim_inr,id_eq]
  exact value_encode _

/-- Canonical address for frame 92, after the live placement and the three marker arrays. -/
def controlsBase (origin m C J A : ℕ) := (bases origin m C J).livePairs+2*A+C+J+C

/-- All addressed control words, including the tail capacity, sort directories,
arena starts and field widths, come from the actual geometry output. -/
theorem controls_at (F : Fields s m n C d k w (σ ⊕ Bool)) (source : Frame γ σ) (y : γ → Bool)
    (old : Fin J → Fin s) (controls : Fin v → Fin (2^w)) (rest : Frame (σ ⊕ Bool) (Outputs o w))
    (origin : ℕ) (mz : Memory W) (width : w ≤ W)
    (out : ∀ i : Fin ((C+(J+C))+(v+o)), mz (origin+m*3+count m C J A+i.val) =
      word W (value fun j => (withPrivateViews F old (withControls controls rest)).eval
        ((withSewnFields source).eval y) (.inl (i,j)))) (i : Fin v) :
    readings mz (controlsBase origin m C J A+i.val) = (controls i).val := by
  have raw := out (Fin.natAdd (C+(J+C)) (i.castAdd o))
  simp only [withPrivateViews,GeometryOutput.prepend_rest,withControls_first,
    Fin.val_natAdd,Fin.val_castAdd,control_value] at raw
  have addr : controlsBase origin m C J A+i.val =
      origin+m*3+count m C J A+(C+(J+C)+i.val) := by dsimp [controlsBase,bases,count]; omega
  rw [addr]
  exact (congrArg Fin.val raw).trans (word_val _ _ ((controls i).isLt.trans_le
    (Nat.pow_le_pow_right (by decide : 0<2) width)))

open BinPackingGames.Foundations.Complexity.CookLevin


theorem subst_gates {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (a b : Frame Y Z) (source : Frame X Y) (h : a.core.fragment.gates = b.core.fragment.gates) :
    (a.subst source).core.fragment.gates = (b.subst source).core.fragment.gates := by
  simp only [Frame.subst,spliceCore,CircuitBatch.Fragment.append,h]

theorem prepend_gates {X : Type*} [Fintype X] {p q w : ℕ} (first : Frame X (Fin p × Fin w))
    (a b : Frame X (Outputs q w)) (h : a.core.fragment.gates = b.core.fragment.gates) :
    (GeometryOutput.prepend first a).core.fragment.gates = (GeometryOutput.prepend first b).core.fragment.gates := by
  simp only [GeometryOutput.prepend,Crossing.parallelFrame,JointScalar.parallel,Frame.select,Frame.withInput,
    Frame.subst,spliceCore,CircuitBatch.Fragment.append,h]

theorem compile_gates {X T : Type*} [Fintype X] {o w : ℕ} (a b : Frame X (Outputs o w))
    (pins : X → T ⊕ Bool) (h : a.core.fragment.gates = b.core.fragment.gates) :
    (compile a pins).size = (compile b pins).size := by
  simp only [compile,Frame.circuitSize,CookCircuit.transcriptSize,CircuitBatch.Frame.toCircuit,
    CircuitBatch.Fragment.toCircuit,h]

/-- Allocators may calculate the program size on a dummy control vector, then
publish addresses derived from that size. The actual gate count is identical. -/
theorem compiled_size_controls (F : Fields s m n C d k w (σ ⊕ Bool)) (hk : k ≤ w) (old : Fin J → Fin s)
    (ports : Fin A → Fin n) (rest : Frame (σ ⊕ Bool) (Outputs o w)) (source : Frame γ σ)
    (pins : γ → (Fin u ⊕ Fin 0) ⊕ Bool) (a b : Fin v → Fin (2^w)) :
    (compile ((full F hk old ports (withPrivateViews F old (withControls a rest))).subst (withSewnFields source)) pins).size =
    (compile ((full F hk old ports (withPrivateViews F old (withControls b rest))).subst (withSewnFields source)) pins).size := by
  apply compile_gates
  apply subst_gates
  apply prepend_gates
  apply prepend_gates
  apply prepend_gates
  rfl

/-- The extended length-only packet points field 92 at the addressed control vector.
The other routing fields are supplied by the ordinary routing extension. -/
def controlsExtension (other : Fin 81 → Word W) (origin m C J A : ℕ) (i : Fin 81) : Word W :=
  if i.val+31 = 92 then word W (controlsBase origin m C J A) else extension other origin m C J i

/-- Every other field retains its previous routing or stage-specific value. -/
theorem controlsExtension_other (other : Fin 81 → Word W) (origin m C J A : ℕ) (i : Fin 81)
    (ne : i.val+31 ≠ 92) : controlsExtension other origin m C J A i = extension other origin m C J i :=
  ite_eq_right ne

/-- The fixed extended-frame installer places the true control pointer at frame 92. -/
theorem installed_control_pointer (other : Fin 81 → Word W) (origin m C J A head : ℕ) (m0 : Memory W)
    (room : controlsBase origin m C J A < 2^W) :
    readings (ExtendedFrame.installed m0 head (controlsExtension other origin m C J A)) (head+92) =
      controlsBase origin m C J A := by
  have h := ExtendedFrame.installed_at m0 head (controlsExtension other origin m C J A) (61 : Fin 81)
  have val := (congrArg Fin.val h).trans (word_val _ _ room)
  simpa only [readings,Nat.add_assoc,show 31+(61 : Fin 81).val = 92 by decide] using val

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryRoutingFrame
section
/-! # Routing and delivery operands after the native signed pack-history prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction TeamContraction.ProcessorSlots GeometryAdvice
open Packing RoutingOutputs DiagonalResidueRAM


variable {w d : ℕ} (arena : StartupArena) (team : Fin arena.teams) (slot : ℕ) (p : ReferencePacket w d)
local notation "B" => arena.operands team slot p
variable {f : BroadcastFrame} {A : AdviceLayout}
variable {bits : List Bool} {bank : Bank w} {saved after : Memory w}

/-- The actual ordinary and extended frame words survive every returning guessed pin
and profile evaluation. The needed address separation follows from the allocated arena. -/
theorem resident_frames {F : Pins.ProcessorFields (arena.operands team slot p).layout} {pub : Arg → Word w} (guess : ℕ → Bool) (base : (pub 0).val = arena.frame)
    (boot : JointHeader.BootHeaderState F f A p pub bits bank saved)
    (resident : ∀ j < arena.next, after j = Pins.preparedMemory (B).layout guess saved (B).layout.count j) :
    (∀ i : Fin 31, after ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1))) ∧
      (∀ i : Fin 81, after ((pub 0).val+31+i.val) = p.extension i) := by
  have clear := (arena_pin_clear arena team slot p).2.1
  have past : arena.frame+112 ≤ arena.next := by
    unfold StartupArena.next StartupArena.hbase StartupArena.ibase StartupArena.broadcastBase StartupArena.dense
    omega
  have keep (i : ℕ) (hi : i < 112) : after ((pub 0).val+i) = saved ((pub 0).val+i) := by
    rw [base]
    exact (resident _ ((Nat.add_lt_add_left hi _).trans_le past)).trans (PinClear.read clear guess saved i hi)
  refine ⟨fun i => (keep i.val (by have := i.isLt; omega)).trans (boot.core i),fun i => ?_⟩
  simpa only [Nat.add_assoc] using (keep (31+i.val) (by have := i.isLt; omega)).trans
    (by simpa only [Nat.add_assoc] using boot.extension i)

/-- Install the actual delivery directory parameters in the five unclaimed extension
fields read by the directory setup. The code uses one plus the last of these fields. -/
def directoryFields (old : Fin 81 → Word w) (D : Directory.Layout) (i : Fin 81) : Word w :=
  match i.val+31 with
  | 66 => word w D.entries
  | 67 => word w D.sites
  | 68 => word w D.block
  | 69 => word w D.description
  | 70 => word w (D.fields-1)
  | _ => old i

/-- Exact routing operands and all unrelated extension values after the signed prefix. -/
structure RoutingFrame (head origin edges cells entries live : ℕ) (old : Fin 81 → Word w) (mem : Memory w) : Prop where
  header : Header head origin edges cells entries (readings mem)
  control : readings mem (head+92) = controlsBase origin edges cells entries live
  other (i : Fin 81) (free : i.val+31 ∉ [64,65,87,92,96,97,98,99,100,101,104,105,106,107,108]) :
    mem (head+31+i.val) = old i

/-- Recover the routing and secondary control pointers from the 112 returned words
of either native bootstrap. The seven-word delivery reserve may precede the geometry. -/
theorem routing_frame_of_words (ops : PacketOperands) (other : Arg → Word w) (old : Fin 81 → Word w)
    (origin edges cells entries live fresh reserve gates outputs width off ell : ℕ) (after : Memory w)
    (room : controlsBase origin edges cells entries live < 2^w) :
    let args := core other origin edges cells
    let pub := ops.bank args
    (∀ i : Fin 31, after ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1))) →
    (∀ i : Fin 81, after ((pub 0).val+31+i.val) =
      Allocation.fields (controlsExtension old origin edges cells entries live) fresh reserve gates outputs width off ell i) →
    RoutingFrame (pub 0).val origin edges cells entries live old after := by
  intro args pub ordinary extended
  have c1 := (ordinary 6).trans (ops.bank_passthrough args 7 (by decide) (by decide))
  have c2 := (ordinary 7).trans (ops.bank_passthrough args 8 (by decide) (by decide))
  have c3 := (ordinary 11).trans (ops.bank_passthrough args 12 (by decide) (by decide))
  have ext (i : Fin 81) (skip : i.val+31 ∉ [96,97,98,99,100,101,104,105,106,107,108]) :
      after ((pub 0).val+(31+i.val)) = controlsExtension old origin edges cells entries live i := by
    rw [← Nat.add_assoc,extended,Allocation.fields_other _ _ _ _ _ _ _ _ i skip]
  have numeric := room
  dsimp [controlsBase,bases] at numeric
  constructor
  · constructor
    · exact (congrArg Fin.val c1).trans (word_val _ _ (by omega))
    · exact (congrArg Fin.val c2).trans (word_val _ _ (by omega))
    · exact (congrArg Fin.val c3).trans (word_val _ _ (by omega))
    · exact (congrArg Fin.val (ext 33 (by decide))).trans (word_val _ _ (by dsimp [bases]; omega))
    · exact (congrArg Fin.val (ext 34 (by decide))).trans (word_val _ _ (by dsimp [bases]; omega))
    · exact (congrArg Fin.val (ext 56 (by decide))).trans (word_val _ _ (by dsimp [bases]; omega))
  · exact (congrArg Fin.val (ext 61 (by decide))).trans (word_val _ _ room)
  · intro i skip
    have geo : i.val+31 ∉ [96,97,98,99,100,101,104,105,106,107,108] := fun bad =>
      skip (by simp only [List.mem_cons] at bad ⊢; tauto)
    have ctl : i.val+31 ≠ 92 := fun eq => skip (by simp [eq])
    have routing : i.val+31 ∉ [64,65,87] := fun bad =>
      skip (by simp only [List.mem_cons] at bad ⊢; tauto)
    rw [Nat.add_assoc,ext i geo,controlsExtension_other _ _ _ _ _ _ _ ctl,extension_other _ _ _ _ _ _ routing]

/-- The routing pointers in the real public bank and selected reader extension feed
the original, live and end-offset tables through the complete signed native prefix.
No physical frame slot needs to be supplied separately at its end. -/
theorem routing_header {F : Pins.ProcessorFields (arena.operands team slot p).layout} (other : Arg → Word w) (old : Fin 81 → Word w) (origin edges cells entries live : ℕ)
    (reserve gates outputs width off ell : ℕ) (guess : ℕ → Bool) (fits : (B).Fits w)
    (room : controlsBase origin edges cells entries live < 2^w)
    {fresh : ℕ} (packed : p.extension = Allocation.fields (controlsExtension old origin edges cells entries live)
      fresh reserve gates outputs width off ell) :
    let args := core other origin edges cells
    let pub := (B).bank args
    JointHeader.BootHeaderState F f A p pub bits bank saved →
    (∀ j < arena.next, after j = Pins.preparedMemory (B).layout guess saved (B).layout.count j) →
    RoutingFrame arena.frame origin edges cells entries live old after := by
  intro args pub boot resident
  have base : (pub 0).val = arena.frame := (B).frameBase_word args fits
  obtain ⟨ordinary,extended⟩ := resident_frames arena team slot p guess base boot resident
  rw [packed] at extended
  exact base ▸ routing_frame_of_words (B) other old origin edges cells entries live fresh reserve gates outputs width off ell
    after room ordinary extended

/-- The five scalar fields read by the public delivery directory at startup. -/
structure DirectoryHeader (D : Directory.Layout) (head : ℕ) (mem : Memory w) : Prop where
  entries : readings mem (head+66) = D.entries
  sites : readings mem (head+67) = D.sites
  block : readings mem (head+68) = D.block
  description : readings mem (head+69) = D.description
  fields : readings mem (head+70) = D.fields-1

/-- With the directory's length-only operands in the chosen extension, the real routing
header also supplies all five actual delivery dimensions. -/
theorem routing_directory {head origin edges cells live : ℕ} (old : Fin 81 → Word w) (D : Directory.Layout)
    (h : RoutingFrame head origin edges cells D.entries live (directoryFields old D) after)
    (room : D.entries < 2^w ∧ D.sites < 2^w ∧ D.block < 2^w ∧ D.description < 2^w ∧ D.fields-1 < 2^w) :
    Header head origin edges cells D.entries (readings after) ∧
      readings after (head+92) = controlsBase origin edges cells D.entries live ∧ DirectoryHeader D head after := by
  have atWord (i : Fin 81) (free : i.val+31 ∉ [64,65,87,92,96,97,98,99,100,101,104,105,106,107,108]) :
      (after (head+(31+i.val))).val = (directoryFields old D i).val := by
    simpa only [Nat.add_assoc] using congrArg Fin.val (h.other i free)
  refine ⟨h.header,h.control,?_,?_,?_,?_,?_⟩
  · exact (atWord 35 (by decide)).trans (word_val _ _ room.1)
  · exact (atWord 36 (by decide)).trans (word_val _ _ room.2.1)
  · exact (atWord 37 (by decide)).trans (word_val _ _ room.2.2.1)
  · exact (atWord 38 (by decide)).trans (word_val _ _ room.2.2.2.1)
  · exact (atWord 39 (by decide)).trans (word_val _ _ room.2.2.2.2)

/-- Populate the true ordinary routing operands in each team's signed site data before
the chosen reader replaces its packet-owned fields. -/
def routingSites {R r reg a : ℕ} (S : SiteData R r reg 32 w a) (origin edges cells : ℕ) :
    SiteData R r reg 32 w a :=
  {S with publicWords := fun u => core (S.publicWords u) origin edges cells}

/-- The postcondition exposed by every genuine returning chosen profile path. -/
def BootResidence {k : ℕ} {F : Pins.ProcessorFields (arena.operands team slot p).layout}
    (f : BroadcastFrame) (A : AdviceLayout) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (bits : List Bool) (initial : Memory w) (bank : Bank w) (guess : Fin k → Bool) (after : Memory w) : Prop :=
  ∃ trace z saved, Runs pub mac JointHeader.bootHeader bank initial trace z saved ∧
    JointHeader.BootHeaderState F f A p pub bits z saved ∧
    ∀ j < arena.next, after j = Pins.preparedMemory (arena.operands team slot p).layout
      (Pins.extendGuess guess) saved (arena.operands team slot p).layout.count j

/-- Attach the physical routing and directory frame to every returning path while
retaining its pin-specific low-memory assertion, sign, cost, and geometry outputs. -/
theorem ProfilePaths.with_routing_directory {k o time dest : ℕ} {mac : TeamOpcode.Macros w 8}
    {F : Pins.ProcessorFields (arena.operands team slot p).layout} {initial : Memory w} {body : Code}
    {words : Fin o → ℕ} {ok : Prop} (other : Arg → Word w) (old : Fin 81 → Word w)
    (D : Directory.Layout) (origin edges cells live reserve gates outputs width off ell : ℕ)
    (fits : (B).Fits w) (room : controlsBase origin edges cells D.entries live < 2^w)
    (directoryRoom : D.entries < 2^w ∧ D.sites < 2^w ∧ D.block < 2^w ∧ D.description < 2^w ∧ D.fields-1 < 2^w)
    {fresh : ℕ} (packed : p.extension = Allocation.fields (controlsExtension (directoryFields old D) origin edges cells D.entries live)
      fresh reserve gates outputs width off ell) :
    let pub := (B).bank (core other origin edges cells)
    let source := BootResidence (F := F) (k := k) arena team slot p f A pub mac bits initial bank
    ProfilePaths body k pub mac bank initial ok time dest words source →
    ProfilePaths body k pub mac bank initial ok time dest words (fun guess m => source guess m ∧
      Header arena.frame origin edges cells D.entries (readings m) ∧
      readings m (arena.frame+92) = controlsBase origin edges cells D.entries live ∧ DirectoryHeader D arena.frame m) := by
  intro pub source paths
  apply paths.map_memory
  intro guess mem path
  have original := path
  obtain ⟨trace,z,saved,_,post,resident⟩ := path
  have h := routing_header arena team slot p other (directoryFields old D) origin edges cells D.entries live
    reserve gates outputs width off ell (Pins.extendGuess guess) fits room packed post resident
  exact ⟨original,routing_directory old D h directoryRoom⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedSewnFragmentSortCover
section


/-! # From unique physical coverage to the ordered sewing partition

An address in the predecessor interval belongs to one raw row occurrence. This
criterion handles repeated records, interleaved owners, and empty reservations. The
sparse sort turns it into a gap-free partition in the order consumed by the scan.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment



variable {n w old k : ℕ}

private def hit (j : ℕ) (p : Interval) : Bool := decide (p.oldStart ≤ j ∧ j < p.oldStart+p.width)

private theorem count_one {xs : List Interval} {j : ℕ}
    (one : ∃! i : Fin xs.length, (xs.get i).oldStart ≤ j ∧ j < (xs.get i).oldStart+(xs.get i).width) :
    xs.countP (hit j) = 1 := by
  obtain ⟨i,hi,only⟩ := one
  have e : hit j ∘ xs.get = fun a => decide (a = i) := by
    funext a
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply,hit,decide_eq_true_eq]
    exact ⟨fun ha => only a ha, fun eq => eq ▸ hi⟩
  calc
    xs.countP (hit j) = ((List.finRange xs.length).map xs.get).countP (hit j) := by rw [List.map_get_finRange]
    _ = ((List.finRange xs.length).filter (fun a => decide (a=i))).length := by
      rw [List.countP_map,e,List.countP_eq_length_filter]
    _ = 1 := by simp [List.filter_eq]

private theorem partition_of_counts (xs : List Interval) (cap : k ≤ old)
    (bounds : ∀ p ∈ xs, k ≤ p.oldStart ∧ p.oldStart+p.width ≤ old)
    (pos : ∀ p ∈ xs, 0 < p.width) (order : xs.Pairwise (fun a b => a.oldStart ≤ b.oldStart))
    (one : ∀ j, k ≤ j → j < old → xs.countP (hit j) = 1) : Partition old k xs := by
  induction xs generalizing k with
  | nil =>
    change k = old
    by_contra! hn
    have h := one k le_rfl (lt_of_le_of_ne cap hn)
    simp at h
  | cons a xs ih =>
    have ⟨alo,ahi⟩ := bounds a List.mem_cons_self
    have aw := pos a List.mem_cons_self
    have hp (p) (mem : p ∈ xs) := pos p (List.mem_cons_of_mem _ mem)
    have hbound (p) (mem : p ∈ xs) := bounds p (List.mem_cons_of_mem _ mem)
    have minKey := (List.pairwise_cons.mp order).1
    have atStart : a.oldStart = k := by
      have hc := one k le_rfl (by omega)
      have nonempty : 0 < (a::xs).countP (hit k) := by omega
      obtain ⟨p,mem,contains⟩ := List.countP_pos_iff.mp nonempty
      have bound := (of_decide_eq_true contains : p.oldStart ≤ k ∧ k < p.oldStart+p.width).1
      rcases List.mem_cons.mp mem with rfl|mem
      · omega
      · exact le_antisymm ((minKey p mem).trans bound) alo
    refine ⟨atStart,ahi,ih ahi ?_ hp (List.pairwise_cons.mp order).2 ?_⟩
    · intro p mem
      refine ⟨?_,(hbound p mem).2⟩
      by_contra! overlaps
      have hmin := minKey p mem
      have pw := hp p mem
      have hc := one p.oldStart (hbound p mem).1 (by have := (hbound p mem).2; omega)
      have aHit : hit p.oldStart a = true := decide_eq_true ⟨hmin,overlaps⟩
      have pHit : hit p.oldStart p = true := decide_eq_true ⟨le_rfl,by omega⟩
      have ht := List.countP_pos_iff.mpr ⟨p,mem,pHit⟩
      rw [List.countP_cons_of_pos aHit] at hc
      omega
    · intro j lo hi
      have hc := one j (by omega) hi
      exact (List.countP_cons_of_neg (p := hit j) (a := a) (l := xs) (by simp [hit,not_lt_of_ge lo])).symm.trans hc

/-- An unordered sparse source covers every old lane exactly once by occurrence.
Zero-width rows have no occurrences and may be enabled before the sort. -/
def UniqueCover (old : ℕ) (xs : List Interval) : Prop :=
  ∀ j : Fin old, ∃! i : Fin xs.length,
    (xs.get i).oldStart ≤ j.val ∧ j.val < (xs.get i).oldStart+(xs.get i).width

/-- The owner's physical rows form a complete consecutive partition after sorting as soon
as the raw rows are in bounds and each old lane has one covering row occurrence. -/
theorem Sorted.sitePartition_of_cover {x y : Pin n w → Bool} (h : Sorted x y) (v old : ℕ)
    (fit : ∀ p ∈ siteRuns v (list x), p.oldStart+p.width ≤ old)
    (one : UniqueCover old (siteRuns v (list x))) : Partition old 0 (siteRuns v (list y)) := by
  let raw := siteRuns v (list x)
  let keep := fun p : Interval => decide (0<p.width)
  have perm : (siteRuns v (list y)).Perm (raw.filter keep) := by
    have m := h.perm.filterMap (fun p => if p.site=v then some p.run else none)
    change (siteRuns v (list y)).Perm (siteRuns v _) at m
    simpa only [positive_projection] using m
  apply partition_of_counts _ (Nat.zero_le _)
    (fun p mem => ⟨Nat.zero_le _,fit p (List.mem_filter.mp (perm.subset mem)).1⟩)
    (fun p mem => of_decide_eq_true (List.mem_filter.mp (perm.subset mem)).2) (projected_order h.ordered v)
  intro j _ hj
  have counts := perm.countP_eq (hit j)
  rw [List.countP_filter] at counts
  have keepHit : (fun p => hit j p && keep p) = hit j := by
    funext p
    by_cases h : p.oldStart ≤ j ∧ j < p.oldStart+p.width
    · have hw : 0 < p.width := by omega
      simp [hit,keep,h,hw]
    · simp [hit,h]
  rw [keepHit] at counts
  exact counts.trans (count_one (one ⟨j,hj⟩))

/-- At an authentically covered owner, coalescing the live sorted fragments computes
the canonical intervals of the full predecessor-to-source map. -/
theorem Sorted.coalesced_siteRuns_of_cover {x y : Pin n w → Bool} (h : Sorted x y) (v : ℕ)
    {next : ℕ} (read : Fin old → Option (Fin next)) (fit : ∀ p ∈ siteRuns v (list x), p.oldStart+p.width ≤ old)
    (one : UniqueCover old (siteRuns v (list x))) (good : ∀ p ∈ siteRuns v (list x), Good read p) :
    siteRuns v (coalesce (list y)) = intervals read := by
  have m := h.perm.filterMap (fun p => if p.site=v then some p.run else none)
  change (siteRuns v (list y)).Perm (siteRuns v _) at m
  rw [positive_projection] at m
  rw [project_coalesce _ _ h.siteOrder]
  exact localRuns_eq read _ (h.sitePartition_of_cover v old fit one)
    (fun p hp => of_decide_eq_true (List.mem_filter.mp (m.subset hp)).2)
    (fun p hp => good p (List.mem_filter.mp (m.subset hp)).1)

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0377x0
section


-- SOURCE OAI.Computability.BorderVNP.PackedSewnFragmentPairGate
section
/-! # Gate circuit joining two exterior partial translations -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open VPVNP.VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)


namespace PairGate

/-- Two physical fragment slots. -/
abbrev Raw (w : ℕ) := Bool × Column w

/-- The two slots together with the three sums for the old end, merged width and source end. -/
abbrev Mid (w : ℕ) := Raw w ⊕ (Fin 3 × Fin w)

variable {w : ℕ}

/-- An operand of the address adder. -/
def inputWord (b : Bool) (k : Fin 4) (j : Fin w) : Expr (Raw w) := .input (b,.inr (k,j))

/-- Offset fields advance by the left width. The width field adds the two widths. -/
def sumBit (k : Fin 3) (j : Fin w) : Expr (Raw w) :=
  addWord (inputWord false k.succ) (inputWord (decide (k = 1)) 2) j

/-- Preserve each original pin beside the sums. -/
def loadBit : Mid w → Expr (Raw w)
  | .inl p => .input p
  | .inr (k,j) => sumBit k j

/-- Stage the address sums before comparing their binary values. -/
noncomputable def loaded (w : ℕ) : Frame (Raw w) (Mid w) := (Frame.initial id).step loadBit

/-- A live or source-presence flag on the comparison bus. -/
def flag (b t : Bool) : Expr (Mid w) := .input (.inl (b,.inl t))

/-- One original binary field on the comparison bus. -/
def rawWord (b : Bool) (k : Fin 4) (j : Fin w) : Expr (Mid w) := .input (.inl (b,.inr (k,j)))

/-- An address sum on the comparison bus. -/
def sumWord (k : Fin 3) (j : Fin w) : Expr (Mid w) := .input (.inr (k,j))

/-- Both intervals are clamps, or the right translation starts where the left one ends. -/
def sameSource : Expr (Mid w) :=
  .or (.and (.not (flag false true)) (.not (flag true true)))
    (.and (flag false true) (.and (flag true true) (OAI.Computability.BorderVNP.ParseRecords.eqWord (sumWord 2) (rawWord true 3))))

/-- Live adjacent intervals of a single site continuing the same partial translation. -/
def merge : Expr (Mid w) :=
  .and (flag false false) (.and (flag true false)
    (.and (OAI.Computability.BorderVNP.ParseRecords.eqWord (rawWord false 0) (rawWord true 0))
      (.and (OAI.Computability.BorderVNP.ParseRecords.eqWord (sumWord 0) (rawWord true 1)) sameSource)))

/-- The merged width goes into the left slot and the absorbed right slot is disabled. -/
def outputBit : Raw w → Expr (Mid w)
  | (true,.inl false) => .and (flag true false) (.not merge)
  | (false,.inr (k,j)) =>
    if k = 2 then mux merge (sumWord 1 j) (rawWord false k j) else rawWord false k j
  | p => .input (.inl p)

end PairGate

/-- One physical two-slot coalescing circuit. -/
noncomputable def pair (w : ℕ) : Frame (Bool × Column w) (Bool × Column w) :=
  (PairGate.loaded w).step PairGate.outputBit

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnFragmentPairTest
section
/-! # Compatibility test for two physical exterior fragments

The adder may wrap on an inactive slot. Its result is tested as an address
only when the left slot is live and, for source addresses, actually sourced.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment.PairGate

open VPVNP.VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)


variable {w : ℕ}

private theorem loaded_bit (x : Raw w → Bool) (i : Mid w) :
    (loaded w).eval x i = (loadBit i).eval x := by
  rw [loaded, Frame.step_eval]
  exact congrArg ((loadBit i).eval) (funext (Frame.initial_eval id x))

private theorem flag_value (x : Raw w → Bool) (b t : Bool) :
    (flag b t).eval ((loaded w).eval x) = x (b,.inl t) :=
  loaded_bit x (.inl (b,.inl t))

private theorem raw_value (x : Raw w → Bool) (b : Bool) (k : Fin 4) :
    wordValue ((loaded w).eval x) (rawWord b k) = word (fun j => x (b,j)) k := by
  apply congrArg value
  exact funext fun j => loaded_bit x (.inl (b,.inr (k,j)))

/-- A representable staged sum decodes to the full sum of its two original fields. -/
theorem sum_value (x : Raw w → Bool) (k : Fin 3)
    (h : word (fun j => x (false,j)) k.succ + word (fun j => x (decide (k=1),j)) 2 < 2^w) :
    wordValue ((loaded w).eval x) (sumWord k) =
      word (fun j => x (false,j)) k.succ + word (fun j => x (decide (k=1),j)) 2 := by
  calc
    _ = wordValue x (addWord (inputWord false k.succ) (inputWord (decide (k=1)) 2)) := by
      apply congrArg value
      exact funext fun j => loaded_bit x (.inr (k,j))
    _ = _ := addWord_value x _ _ h

private theorem sameSource_iff (x : Raw w → Bool)
    (fit : (parseRow (fun j => x (false,j))).Fits w) :
    sameSource.eval ((loaded w).eval x) = true ↔
      (parseRow (fun j => x (false,j))).run.source.map
        (· + (parseRow (fun j => x (false,j))).run.width) =
      (parseRow (fun j => x (true,j))).run.source := by
  simp only [sameSource, StatementCircuit.Expr.eval, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', flag_value, OAI.Computability.BorderVNP.ParseRecords.eqWord_eval, raw_value, parseRow]
  by_cases hl : x (false,.inl true) = true
  · by_cases hr : x (true,.inl true) = true
    · have hs := fit.2 (word (fun j => x (false,j)) 3) (by simp [parseRow,hl])
      simp [hl,hr,sum_value x 2 hs]
    · simp [hl,hr]
  · by_cases hr : x (true,.inl true) = true <;> simp [hl,hr,Bool.eq_false_iff]

/-- The physical Boolean test recognizes exactly two live compatible fragments. -/
theorem merge_iff (x : Raw w → Bool)
    (fits : ∀ b : Bool, ∀ a ∈ read (fun j => x (b,j)), a.Fits w) :
    merge.eval ((loaded w).eval x) = true ↔
      x (false,.inl false) = true ∧ x (true,.inl false) = true ∧
      (parseRow (fun j => x (false,j))).compatible (parseRow (fun j => x (true,j))) := by
  simp only [merge, StatementCircuit.Expr.eval, Bool.and_eq_true, flag_value, OAI.Computability.BorderVNP.ParseRecords.eqWord_eval,
    raw_value]
  by_cases hl : x (false,.inl false) = true
  · have hf := fits false (parseRow (fun j => x (false,j))) (by simp [read,hl])
    rw [sum_value x 0 hf.1, sameSource_iff x hf]
    rfl
  · simp [hl]

end Packing.SewnField.Fragment.PairGate

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnFragmentPairSize
section
/-! # Size of a two-fragment coalescing frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open VPVNP.VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)


namespace PairGate

private theorem load_size {w : ℕ} (p : Mid w) :
    (loadBit p).size ≤ 16*w+22 := by
  rcases p with p | ⟨k,j⟩
  · change 1 ≤ _; omega
  · exact sumWord_size_le false (inputWord false k.succ) (inputWord (decide (k = 1)) 2) 1
      (fun _ => le_rfl) (fun _ => le_rfl) j

private theorem merge_size (w : ℕ) : (merge (w := w)).size ≤ 90*w+25 := by
  have site := OAI.Computability.BorderVNP.ParseRecords.eqWord_size (rawWord (w := w) false 0) (rawWord true 0) (fun _ => le_rfl) (fun _ => le_rfl)
  have old := OAI.Computability.BorderVNP.ParseRecords.eqWord_size (sumWord (w := w) 0) (rawWord true 1) (fun _ => le_rfl) (fun _ => le_rfl)
  have source := OAI.Computability.BorderVNP.ParseRecords.eqWord_size (sumWord (w := w) 2) (rawWord true 3) (fun _ => le_rfl) (fun _ => le_rfl)
  simp only [merge,sameSource,flag,StatementCircuit.Expr.size]
  omega

private theorem output_size {w : ℕ} (p : Raw w) : (outputBit p).size ≤ 180*w+56 := by
  have hm := merge_size w
  rcases p with ⟨b,t | ⟨k,j⟩⟩
  · cases b <;> cases t <;> simp only [outputBit,flag,StatementCircuit.Expr.size] <;> omega
  · cases b
    · by_cases hk : k = 2 <;> simp [outputBit,hk,mux,rawWord,sumWord,StatementCircuit.Expr.size]
      omega
    · change 1 ≤ _; omega

end PairGate

/-- Gate count of both batches, including all the address adders and every output bit. -/
theorem pair_size_quadratic (w : ℕ) : (pair w).size ≤ 2000*(w+1)^2 := by
  open PairGate in
  have h := Frame.step_size_le (Frame.initial (id : Raw w → _)) loadBit _ load_size
  open PairGate in
  have hout := Frame.step_size_le (PairGate.loaded w) outputBit _ output_size
  simp only [PairGate.Mid,PairGate.Raw,Column,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,
    Fintype.card_bool,Frame.initial_size,zero_add] at h hout
  change (PairGate.loaded w).size ≤ _ at h
  change (pair w).size ≤ _ at hout
  exact hout.trans ((Nat.add_le_add_right h _).trans (by nlinarith))

/-- The per-pair bound used for the sparse multi-row folding network. -/
theorem pair_size (w : ℕ) : (pair w).size ≤ 20000*(w+1)^3 := by
  exact (pair_size_quadratic w).trans (Nat.mul_le_mul (by decide)
    (Nat.pow_le_pow_right (Nat.succ_pos w) (by decide)))

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnFragmentPair
section
/-! # Observable correctness of the two-fragment coalescing circuit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open VPVNP.VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open PairGate

variable {w : ℕ}

private theorem saved (x : Raw w → Bool) (p : Raw w) : (PairGate.loaded w).eval x (.inl p) = x p := by
  simp [PairGate.loaded,loadBit,StatementCircuit.Expr.eval]

private theorem identity_of_false (x : Raw w → Bool) (hm : merge.eval ((PairGate.loaded w).eval x) = false) :
    (pair w).eval x = x := by
  funext ⟨b,c⟩
  cases b <;> rcases c with f | ⟨k,j⟩
  · cases f <;> simp [pair,outputBit,StatementCircuit.Expr.eval,saved]
  · by_cases h : k = 2 <;> simp [pair,outputBit,h,mux_eval,hm,rawWord,StatementCircuit.Expr.eval,saved]
  · cases f <;> simp [pair,outputBit,flag,hm,StatementCircuit.Expr.eval,saved]
  · simp [pair,outputBit,StatementCircuit.Expr.eval,saved]

private theorem joined_width (x : Raw w → Bool) (hm : merge.eval ((PairGate.loaded w).eval x) = true)
    (fits : word (fun j => x (false,j)) 2 + word (fun j => x (true,j)) 2 < 2^w) :
    word (fun j => (pair w).eval x (false,j)) 2 =
      word (fun j => x (false,j)) 2 + word (fun j => x (true,j)) 2 := by
  have hs := sum_value x (1 : Fin 3) (by simpa using fits)
  simp only [decide_true] at hs
  simp only [word,pair,Frame.step_eval,outputBit,ite_true,mux_eval,hm]
  exact hs

private theorem identity_absorb {l r : Column w → Bool}
    (h : ¬ (l (.inl false) = true ∧ r (.inl false) = true ∧ (parseRow l).compatible (parseRow r))) :
    absorb (read l) (read r) = (read l,read r) := by
  cases hl : l (.inl false) <;> cases hr : r (.inl false) <;> simp_all [absorb,read]

/-- For every pair of in-bounds enabled descriptors, the circuit returns the exact
joined interval in its left slot and clears its right slot precisely when the two
partial translations continue. -/
theorem pair_spec (w : ℕ) : PairSpec (pair w) := by
  intro x fits
  let l : Column w → Bool := fun j => x (false,j)
  let r : Column w → Bool := fun j => x (true,j)
  let z := (pair w).eval x
  change (read (fun j => z (false,j)),read (fun j => z (true,j))) = absorb (read l) (read r)
  have test := merge_iff x fits
  change _ ↔ l (.inl false) = true ∧ r (.inl false) = true ∧ (parseRow l).compatible (parseRow r) at test
  cases hm : merge.eval ((PairGate.loaded w).eval x) with
  | false =>
    have neg := mt test.mpr (by simp [hm])
    have h := identity_of_false x hm
    change z = x at h
    rw [h]
    exact (identity_absorb neg).symm
  | true =>
    obtain ⟨hl,hr,hc⟩ := test.mp hm
    have hb := fits true (parseRow r) (by change parseRow r ∈ read r; simp [read,hr])
    have hw := (Parsed.join_fits hc hb).1
    change word l 1 + (word l 2 + word r 2) < 2^w at hw
    have width := joined_width x hm (by change word l 2 + word r 2 < _; omega)
    have field (k : Fin 4) (h : k ≠ 2) : word (fun j => z (false,j)) k = word l k := by
      simp [z,pair,word,outputBit,h,rawWord,StatementCircuit.Expr.eval,saved,l]
    have enabled (t : Bool) : z (false,.inl t) = l (.inl t) := by
      cases t <;> simp [z,pair,outputBit,StatementCircuit.Expr.eval,saved,l]
    have disabled : z (true,.inl false) = false := by
      simp [z,pair,outputBit,hm,StatementCircuit.Expr.eval]
    change word (fun j => z (false,j)) 2 = word l 2 + word r 2 at width
    simp only [read,enabled,disabled,hl,hr,ite_true,Bool.false_eq_true,ite_false,absorb,hc]
    simp only [parseRow,Parsed.join,enabled,field 0 (by decide),field 1 (by decide),field 3 (by decide),width]

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnFragmentScan
section
/-! # Sparse right-to-left coalescing of adjacent physical intervals

Only the first two slots of a suffix are updated. The whole older suffix
passes through on its existing wires, so each new position charges one
two-fragment circuit regardless of the number of physical lanes it spans.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open VPVNP.VerifierNetwork

variable {w n : ℕ} (p : Frame (Bool × Column w) (Bool × Column w))
local notation3 "Joint" => Pin (n+2) w ⊕ Pin (n+1) w

def pairInput (z : Bool × Column w) : Joint :=
  if z.1 then .inr (0,z.2) else .inl (0,z.2)

def deliver (z : Pin (n+2) w) : Joint ⊕ (Bool × Column w) :=
  Fin.cases (.inr (false,z.2))
    (fun i => Fin.cases (.inr (true,z.2)) (fun k => .inl (.inr (k.succ,z.2))) i) z.1

/-- Add one raw fragment at the left of a previously coalesced physical suffix. -/
noncomputable def advance (prior : Frame (Pin (n+1) w) (Pin (n+1) w)) :
    Frame (Pin (n+2) w) (Pin (n+2) w) :=
  let past := prior.subst (Frame.initial (fun z : Pin (n+1) w => (z.1.succ,z.2)))
  let edge := p.subst (Frame.initial (pairInput (n := n)))
  (edge.withInput.select deliver).subst past.withInput

/-- Each physical sparse position charges one pair of interval headers. -/
noncomputable def scan : (n : ℕ) → Frame (Pin n w) (Pin n w)
  | 0 => Frame.initial id
  | 1 => Frame.initial id
  | n+2 => advance p (scan (n+1))

/-- The coalescing pass uses at most one local pair circuit per reserved fragment. -/
theorem scan_size (n : ℕ) : (scan p n).size ≤ n*p.size := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    cases n with
    | zero => simp [scan]
    | succ n =>
      calc
        _ = (scan p (n+1)).size+p.size := by simp only [scan,advance,Frame.subst_size,Frame.initial_size,
          Frame.select_size,Frame.withInput_size,Nat.zero_add]
        _ ≤ (n+1)*p.size+p.size := Nat.add_le_add_right ih _
        _ = _ := (Nat.succ_mul (n+1) p.size).symm

/-- Remove the leftmost physical slot by fixed input wiring. -/
def tail (x : Pin (n+1) w → Bool) : Pin n w → Bool := fun z => x (z.1.succ,z.2)

/-- The decoded chronological input splits at the first reserved slot. -/
theorem list_cons (x : Pin (n+1) w → Bool) :
    list x = (read (fun j => x (0,j))).toList ++ list (tail x) := by
  simp only [list,List.finRange_succ,List.filterMap_cons,List.filterMap_map,Function.comp_def]
  cases h : x (0,.inl false) <;> simp [active,read,h,tail,parse] <;> rfl

def input (x : Pin (n+2) w → Bool) (y : Pin (n+1) w → Bool) : Bool × Column w → Bool :=
  fun z => if z.1 then y (0,z.2) else x (0,z.2)

theorem advance_bit (prior : Frame (Pin (n+1) w) (Pin (n+1) w)) (x : Pin (n+2) w → Bool) :
    let y := prior.eval (tail x)
    let joined := p.eval (input x y)
    ∀ i : Fin (n+2), ∀ j, (advance p prior).eval x (i,j) =
      Fin.cases (joined (false,j)) (fun k => Fin.cases (joined (true,j)) (fun r => y (r.succ,j)) k) i := by
  intro y joined i j
  let f := prior.subst (Frame.initial (fun z : Pin (n+1) w => (z.1.succ,z.2)))
  have prev (r : Pin (n+1) w) : f.eval x r = y r := by
    have eqn : (Frame.initial (fun z : Pin (n+1) w => (z.1.succ,z.2))).eval x = tail x :=
      funext (Frame.initial_eval _ _)
    exact (Frame.subst_eval ..).trans (congrArg (fun a => prior.eval a r) eqn)
  have dat : (Frame.initial (pairInput (w := w) (n := n))).eval (f.withInput.eval x) = input x y := by
    funext z
    rcases z with ⟨b,j⟩
    cases b <;> simp [pairInput,input,Frame.initial_eval,prev]
  have bit (b : Bool) : (p.subst (Frame.initial (pairInput (n := n)))).eval (f.withInput.eval x) (b,j) =
      joined (b,j) := by rw [Frame.subst_eval,dat]
  rw [advance,Frame.subst_eval]
  change ((p.subst (Frame.initial (pairInput (n := n)))).withInput.select deliver).eval (f.withInput.eval x) (i,j) = _
  induction i using Fin.cases with
  | zero => simpa only [deliver,Fin.cases_zero,Frame.select_eval,Frame.withInput_eval_inr] using bit false
  | succ i =>
    induction i using Fin.cases with
    | zero => simpa only [deliver,Fin.cases_succ,Fin.cases_zero,Frame.select_eval,Frame.withInput_eval_inr] using bit true
    | succ r => simpa only [deliver,Fin.cases_succ,Frame.select_eval,Frame.withInput_eval_inl,Frame.withInput_eval_inr] using prev (r.succ,j)

/-- True sparse rows occupy a prefix of the sorted physical array. -/
def Compact {n w : ℕ} (x : Pin n w → Bool) : Prop :=
  ∀ i j : Fin n, i ≤ j → active x j = true → active x i = true

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0370x1
section


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryRoutingControls
section
/-! # The profile evaluator publishes the real routing image and secondary controls

The emitter uses the sewn state pins and the two shared constant wires. The cable, slot
and owned-cell arrays precede the 28 control words. Neither their literal values nor
addresses derived from the final gate count alter the length of the native program.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM VerifierNetwork RoutingISA GeometryFrameEncoding DiagonalResidueRAM ParseBatchSort
open Packing Packing.RoutingOutputs Diagonal.ExternalSew.FieldExport
open BinPackingGames.Foundations.Complexity.CookLevin



variable {X Y V S Z : Type*} [Fintype X] [Fintype Y] [Fintype V] [Fintype S] [Fintype Z]
variable {s m n c d k w W j a o active reserve : ℕ}
variable (F : CellAddressCircuit.Fields s m n c d k w (S ⊕ Bool)) (hk : k ≤ w)
variable (old : Fin j → Fin s) (ports : Fin a → Fin n) (rest : VerifierNetwork.Frame (S ⊕ Bool) (Outputs o w))

/-- Complete terminal word array over the real selected history pins. -/
noncomputable def controlEmitter (source : VerifierNetwork.Frame Z S) (controls : Fin 28 → Fin (2^w)) :=
  (routingEmitter F hk old ports (withPrivateViews F old (withControls controls rest))).subst (withSewnFields source)

/-- The actual profile decoder's output words supply all the sparse rows and the same
addressed secondary control vector, including the local report buffer capacity at slot 8. -/
theorem profile_controls (source : VerifierNetwork.Frame Z S) (controls : Fin 28 → Fin (2^w)) (input : Z → Bool)
    (origin : ℕ) (mem : Memory W) (width : w ≤ W)
    (out : ∀ i, readings mem (origin+i.val) = value (fun b => (controlEmitter F hk old ports rest source controls).eval input (i,b))) :
    let y := (withSewnFields source).eval input
    Image F old ports y origin (readings mem) ∧
    (∀ i : Fin ((c+(j+c))+(28+o)), mem (origin+m*3+RoutingOutputs.count m c j a+i.val) =
      DiagonalResidueRAM.word W (value fun b => (withPrivateViews F old (withControls controls rest)).eval y (.inl (i,b)))) ∧
    ∀ i : Fin 28, readings mem (controlsBase origin m c j a+i.val) = (controls i).val := by
  intro y
  have raw (i : Fin (m*3+(RoutingOutputs.count m c j a+((c+(j+c))+(28+o))))) : mem (origin+i.val) =
      DiagonalResidueRAM.word W (value fun b => (full F hk old ports (withPrivateViews F old (withControls controls rest))).eval y (.inl (i,b))) := by
    apply Fin.ext
    rw [word_val _ _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide : 0<2) width))]
    simpa only [controlEmitter,routingEmitter,Frame.subst_eval,Frame.select_eval,y,readings] using out i
  obtain ⟨image,fields⟩ := of_packed_words F hk width old ports _ y origin mem raw
  exact ⟨image,fields,controls_at F source input old controls rest origin mem width fields⟩

/-- Choosing the actual secondary control addresses after computing the program size on
a dummy vector is exact, even after the zero-padding test and original history guard. -/
theorem geometryTable_size_controls (history : VerifierNetwork.Frame (X ⊕ Y) (V ⊕ Unit))
    (order : Y ≃ Fin active) (fit : active ≤ reserve) (source : VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ V) S)
    (x : X → Bool) (left right : Fin 28 → Fin (2^w)) :
    (geometryTable history order fit (controlEmitter F hk old ports rest source left) x).size =
      (geometryTable history order fit (controlEmitter F hk old ports rest source right) x).size := by
  have same : (controlEmitter F hk old ports rest source left).core.fragment.gates =
      (controlEmitter F hk old ports rest source right).core.fragment.gates := by
    apply subst_gates
    change (full F hk old ports (withPrivateViews F old (withControls left rest))).core.fragment.gates =
      (full F hk old ports (withPrivateViews F old (withControls right rest))).core.fragment.gates
    apply prepend_gates
    apply prepend_gates
    apply prepend_gates
    rfl
  apply compile_gates
  apply subst_gates
  simp only [Crossing.parallelFrame,JointScalar.parallel,Frame.select,Frame.withInput,Frame.subst,
    spliceCore,CircuitBatch.Fragment.append,Frame.initial,CircuitBatch.Frame.initial,CircuitBatch.Fragment.empty,
    List.map_nil,List.append_nil,same]

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalRetainedEmitter
section
/-! # Terminal routing and packet output with the separately retained chronological tape

The canonical routing outputs depend on the terminal field bus. The complete cell
packet also reads the saved public history. Both buses are evaluated on the same
native input before the routing fields and packet programs are joined.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open Crossing Packing Packing.CellAddressCircuit Packing.RoutingOutputs GeometryFrameEncoding VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {Z H Γ A : Type*} [Fintype Z] [Fintype H] [Fintype Γ] [Fintype A]
variable {s m n C d k w J P o u v : ℕ}

/-- Lift a field computation by wiring all its primary inputs to the first
part of the common terminal bus. This adds no gates. -/
noncomputable def lift (f : Frame Z A) : Frame (Z ⊕ H) A := f.subst (Frame.initial Sum.inl)

@[simp] theorem lift_size (f : Frame Z A) : (lift (H := H) f).size = f.size := by simp [lift]

@[simp] theorem lift_eval (f : Frame Z A) (z : Z → Bool) (h : H → Bool) (i : A) :
    (lift f).eval (Sum.elim z h) i = f.eval z i := by
  have eqn : (Frame.initial (Sum.inl : Z → Z ⊕ H)).eval (Sum.elim z h) = z := by funext j; simp
  simp only [lift,Frame.subst_eval,eqn]

/-- Hold only the additional pins fixed in the evaluation lemma. The emitted
program itself always reads them from its actual separately retained tape. -/
noncomputable def atExtra (f : Frame (Z ⊕ H) A) (h : H → Bool) : Frame Z A :=
  f.subst ((Frame.initial (id : Z → Z)).step (Sum.elim StatementCircuit.Expr.input (StatementCircuit.Expr.const ∘ h)))

@[simp] theorem atExtra_eval (f : Frame (Z ⊕ H) A) (h : H → Bool) (z : Z → Bool) (i : A) :
    (atExtra f h).eval z i = f.eval (Sum.elim z h) i := by
  have eqn : ((Frame.initial (id : Z → Z)).step (Sum.elim StatementCircuit.Expr.input (StatementCircuit.Expr.const ∘ h))).eval z = Sum.elim z h := by
    funext p; cases p <;> simp [StatementCircuit.Expr.eval]
  simp only [atExtra,Frame.subst_eval,eqn]

private theorem prepended {l : ℕ} (f : Frame Z (Fin l × Fin w)) (rest : Frame (Z ⊕ H) (Outputs o w))
    (r : Frame Z (Outputs o w)) (z : Z → Bool) (h : H → Bool)
    (same : ∀ j, rest.eval (Sum.elim z h) j = r.eval z j) (i : Outputs (l+o) w) :
    (GeometryOutput.prepend (lift f) rest).eval (Sum.elim z h) i = (GeometryOutput.prepend f r).eval z i := by
  rcases i with ⟨i,j⟩ | ⟨⟩
  · refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;> simp [same]
  · exact (GeometryOutput.prepend_valid ..).trans ((same _).trans (GeometryOutput.prepend_valid ..).symm)

/-- Insert control words as aliases of the two shared constant input wires.
The packet's gate table does not depend on any chosen control address. -/
noncomputable def joinedControls (controls : Fin v → Fin (2^w))
    (packet : Frame ((Z ⊕ Bool) ⊕ H) (Outputs o w)) : Frame ((Z ⊕ Bool) ⊕ H) (Outputs (v+o) w) :=
  packet.withInput.select (Sum.elim (fun p => Fin.addCases
    (fun i => Sum.inl (.inl (.inr ((ParseBatchCounts.numberWords w).symm (controls i) p.2))))
    (fun i => Sum.inr (.inl (i,p.2))) p.1) (fun j => Sum.inr (.inr j)))

@[simp] theorem joinedControls_first (controls : Fin v → Fin (2^w)) (packet : Frame ((Z ⊕ Bool) ⊕ H) (Outputs o w))
    (z : Z ⊕ Bool → Bool) (h : H → Bool) (i : Fin v) (j : Fin w) :
    (joinedControls controls packet).eval (Sum.elim z h) (.inl (i.castAdd o,j)) = (controlWords controls).eval z (i,j) := by
  simp [joinedControls,controlWords]

@[simp] theorem joinedControls_rest (controls : Fin v → Fin (2^w)) (packet : Frame ((Z ⊕ Bool) ⊕ H) (Outputs o w))
    (x : (Z ⊕ Bool) ⊕ H → Bool) (i : Fin o) (j : Fin w) :
    (joinedControls controls packet).eval x (.inl (Fin.natAdd v i,j)) = packet.eval x (.inl (i,j)) := by simp [joinedControls]

@[simp] theorem joinedControls_valid (controls : Fin v → Fin (2^w)) (packet : Frame ((Z ⊕ Bool) ⊕ H) (Outputs o w))
    (x : (Z ⊕ Bool) ⊕ H → Bool) :
    (joinedControls controls packet).eval x (.inr ()) = packet.eval x (.inr ()) := by simp [joinedControls]

/-- Public addresses and the length-only control words precede the joined
private packet. The packet can read both current fields and retained rows. -/
noncomputable def privateControls (F : Fields s m n C d k w (Z ⊕ Bool)) (old : Fin J → Fin s)
    (controls : Fin v → Fin (2^w)) (packet : Frame ((Z ⊕ Bool) ⊕ H) (Outputs o w)) :
    Frame ((Z ⊕ Bool) ⊕ H) (Outputs ((C+(J+C))+(v+o)) w) :=
  GeometryOutput.prepend (lift (privateViews F old)) (joinedControls controls packet)

theorem privateControls_size (F : Fields s m n C d k w (Z ⊕ Bool)) (old : Fin J → Fin s)
    (controls : Fin v → Fin (2^w)) (packet : Frame ((Z ⊕ Bool) ⊕ H) (Outputs o w)) :
    (privateControls F old controls packet).size = (privateViews F old).size+packet.size := by
  simp [privateControls,joinedControls]

theorem privateControls_eval (F : Fields s m n C d k w (Z ⊕ Bool)) (old : Fin J → Fin s)
    (controls : Fin v → Fin (2^w)) (packet : Frame ((Z ⊕ Bool) ⊕ H) (Outputs o w))
    (z : Z ⊕ Bool → Bool) (h : H → Bool) (i : Outputs ((C+(J+C))+(v+o)) w) :
    (privateControls F old controls packet).eval (Sum.elim z h) i =
      (withPrivateViews F old (withControls controls (atExtra packet h))).eval z i := by
  apply prepended
  intro col
  rcases col with ⟨i,j⟩ | ⟨⟩
  · refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;> simp
  · exact (joinedControls_valid ..).trans ((atExtra_eval ..).symm.trans (withControls_valid ..).symm)

variable (F : Fields s m n C d k w Z) (hk : k≤w) (old : Fin J → Fin s) (ports : Fin P → Fin n)
variable (rest : Frame (Z ⊕ H) (Outputs o w)) (src : Frame Γ Z) (keep : Frame Γ H)

/-- One fixed native emitter on the original branch. The retained program is
compiled once alongside the terminal fields, before all numeric outputs are selected. -/
noncomputable def emitter : Frame Γ (Fin (m*3+(RoutingOutputs.count m C J P+o)) × Fin w) :=
  let f := GeometryOutput.prepend (lift (CableTriples.frame F hk le_rfl))
    (GeometryOutput.prepend (lift (tail F hk old ports)) rest)
  (f.select Sum.inl).subst (parallelFrame src keep)

theorem emitter_size : (emitter F hk old ports rest src keep).size =
    src.size+keep.size+(CableTriples.frame F hk le_rfl).size+(tail F hk old ports).size+rest.size := by
  simp [emitter]
  omega

/-- The native retained emitter has the ordinary routing prefix and exactly
the new packet suffix evaluated on the same branch's real historical outputs. -/
theorem emitter_eval (y : Γ → Bool) (i : Fin (m*3+(RoutingOutputs.count m C J P+o)) × Fin w) :
    (emitter F hk old ports rest src keep).eval y i =
      (full F hk old ports (atExtra rest (keep.eval y))).eval (src.eval y) (.inl i) := by
  have joined : (parallelFrame src keep).eval y = Sum.elim (src.eval y) (keep.eval y) := by
    funext z; cases z <;> simp
  simp only [emitter,Frame.subst_eval,Frame.select_eval,joined,full]
  apply prepended
  intro c
  apply prepended
  intro j
  exact (atExtra_eval ..).symm

end PackedHistoryCircuit.Retained

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalRetainedReturn
section
/-! # Actual retained-terminal execution, original routing fields, and the compact packet address -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open Packing Packing.CellAddressCircuit Packing.RoutingOutputs GeometryFrameEncoding VPVNP.VerifierNetwork
open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM ParseBatchSort

variable {X Y V Z H : Type*} [Fintype X] [Fintype Y] [Fintype V] [Fintype Z] [Fintype H]
variable {s m n C d k w J P o W active reserve v : ℕ}

variable (F : Fields s m n C d k w Z) (hk : k≤w) (old : Fin J → Fin s) (ports : Fin P → Fin n)
variable (rest : Frame (Z ⊕ H) (Outputs o w)) (src : Frame ((X ⊕ Fin reserve) ⊕ V) Z) (keep : Frame ((X ⊕ Fin reserve) ⊕ V) H)

/-- Relabeling the additional inputs gives a comparison circuit with the
same number of gates as the actual rest program. -/
noncomputable def wiresOnly (extra : H → Z) : Frame Z (Outputs o w) := rest.subst (Frame.initial (Sum.elim id extra))

theorem emitter_size_relative (extra : H → Z) :
    (emitter F hk old ports rest src keep).size =
      keep.size+(terminalEmitter F hk old ports (wiresOnly rest extra) src).size := by
  rw [emitter_size]
  simp [terminalEmitter,full,wiresOnly]
  omega

/-- The fixed profile interpretation on the real public input and its checked
terminal output pins. -/
noncomputable def branch (history : Frame (X ⊕ Y) (V ⊕ Unit)) (order : Y ≃ Fin active) (fit : active≤reserve)
    (x : X → Bool) (word : Fin reserve → Bool) : ((X ⊕ Fin reserve) ⊕ V) → Bool :=
  Sum.elim (Sum.elim x word) (fun j => history.eval (Sum.elim x (readProfile order fit word)) (.inl j))

variable (history : Frame (X ⊕ Y) (V ⊕ Unit)) (order : Y ≃ Fin active) (fit : active≤reserve)
variable (x : X → Bool) (word : Fin reserve → Bool)
local notation3 "y₀" => branch history order fit x word

/-- For proofs about the ordinary routing arrays the concrete, retained
execution can use the established exporter with the very same numerical outputs. -/
theorem emitted_eq :
    emittedWords history order fit (emitter F hk old ports rest src keep) x word =
      emittedWords history order fit (terminalEmitter F hk old ports (atExtra rest (keep.eval y₀)) src) x word := by
  funext i
  apply congrArg value
  funext j
  exact (emitter_eval F hk old ports rest src keep y₀ (i,j)).trans (by simp [terminalEmitter,branch])

variable {pub : Arg → Word W} {mac : TeamOpcode.Macros W 8} {bank after : Bank W} {mem result : Memory W}
variable {fresh dest clock : ℕ} {es : List (TeamRAM.Event W)}

/-- The same native execution returns its routing image and every true joined
packet value. The output addresses are those used by the existing row producers. -/
theorem routing_return (width : w≤W)
    (run : GeometryReturn pub mac bank mem fresh dest clock
      (emittedWords history order fit (emitter F hk old ports rest src keep) x word) es after result) :
    Image F old ports (src.eval y₀) dest (readings result) ∧
      ∀ i : Fin o, result (dest+m*3+RoutingOutputs.count m C J P+i.val) =
        DiagonalResidueRAM.word W (value fun j => rest.eval (Sum.elim (src.eval y₀) (keep.eval y₀)) (.inl (i,j))) := by
  rw [emitted_eq] at run
  obtain ⟨_,_,image,other,_⟩ :=
    GeometryReturn.routing_image history order fit F hk width old ports (atExtra rest (keep.eval y₀)) src x word run
  exact ⟨image,fun i => (other i).trans (by simp [branch])⟩

/-- First RAM word of the actual packet output, following the fixed routing,
private-view and control words. -/
def packetBase (origin m C J P v : ℕ) := controlsBase origin m C J P+v

variable (B : Fields s m n C d k w (Z ⊕ Bool)) (controls : Fin v → Fin (2^w))
variable (packet : Frame ((Z ⊕ Bool) ⊕ H) (Outputs o w)) (sewn : Frame ((X ⊕ Fin reserve) ⊕ V) (Z ⊕ Bool))

/-- The native placement stage returns the real packet words at the exact
following contiguous segment. Both current geometry and the old tape are
read on the same reserved profile branch. -/
theorem packet_return (width : w≤W)
    (run : GeometryReturn pub mac bank mem fresh dest clock
      (emittedWords history order fit
        (emitter B hk old ports (privateControls B old controls packet) sewn keep) x word) es after result) :
    Image B old ports (sewn.eval y₀) dest (readings result) ∧
      ∀ i : Fin o, readings result (packetBase dest m C J P v+i.val) =
        value (fun j => packet.eval (Sum.elim (sewn.eval y₀) (keep.eval y₀)) (.inl (i,j))) := by
  obtain ⟨img,other⟩ := routing_return B hk old ports (privateControls B old controls packet) sewn keep
    history order fit x word width run
  refine ⟨img,fun i => ?_⟩
  have raw := other (Fin.natAdd (C+(J+C)) (Fin.natAdd v i))
  simp only [privateControls,GeometryOutput.prepend_rest,joinedControls_rest,Fin.val_natAdd] at raw
  have addr : packetBase dest m C J P v+i.val =
      dest+m*3+RoutingOutputs.count m C J P+(C+(J+C)+(v+i.val)) := by
    dsimp [packetBase,controlsBase,bases,RoutingOutputs.count]; omega
  rw [addr]
  exact (congrArg Fin.val raw).trans (word_val _ _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide : 0<2) width)))

end PackedHistoryCircuit.Retained

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedRoutingDemandHeader
section
/-! # The raw demand bank and its actual scalar layout in the startup header

Ordinary operand nine supplies frame word eight. The four processor dimensions come
from the existing packet operands, while the five private/site dimensions come from
the installed extension. These words are enough to decode the actual directory reader.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction.ProcessorSlots Packing Packing.RoutingOutputs DiagonalResidueRAM


/-- Install the first free workspace address as the demand-table base in ordinary operand nine. -/
def withDemandBase {W : ℕ} (other : Arg → Word W) (base : ℕ) : Arg → Word W :=
  Function.update other 9 (word W base)

/-- The actual ordinary and extended startup frame decodes the intended directory layout.
The native program writes its seven-word rows at the beginning of the reserved workspace. -/
theorem decoded_demand_header {W : ℕ} (D : Directory.Layout) (B : PacketOperands)
    (other : Arg → Word W) (base origin edges cells : ℕ) (mem : Memory W)
    (dims : D.teams = B.layout.teams ∧ D.processors = B.layout.processors ∧
      D.literal = B.layout.literal ∧ D.link = B.layout.link)
    (fit : B.Fits W) (baseFit : base < 2^W) (fields : 0 < D.fields) :
    let args := core (withDemandBase other base) origin edges cells
    let pub := B.bank args
    (∀ i : Fin 31, mem ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1))) →
    DirectoryHeader D (pub 0).val mem →
    Directory.ISA.frameLayout (readings pub) (readings mem) = D ∧
      frameField (readings pub) (readings mem) 8 = base := by
  intro args pub stored ext
  have first (i : Fin 31) : frameField (readings pub) (readings mem) i.val =
      readings pub (Fin.ofNat 32 (i.val+1)) := congrArg Fin.val (stored i)
  have r1 : frameField (readings pub) (readings mem) 1 = D.teams :=
    (first 1).trans ((read_claim B args 2 rfl (fit _ (by simp [PacketOperands.values]))).trans dims.1.symm)
  have r2 : frameField (readings pub) (readings mem) 2 = D.processors :=
    (first 2).trans ((read_claim B args 3 rfl (fit _ (by simp [PacketOperands.values]))).trans dims.2.1.symm)
  have r3 : frameField (readings pub) (readings mem) 3 = D.literal :=
    (first 3).trans ((read_claim B args 4 rfl (fit _ (by simp [PacketOperands.values]))).trans dims.2.2.1.symm)
  have r4 : frameField (readings pub) (readings mem) 4 = D.link :=
    (first 4).trans ((read_claim B args 5 rfl (fit _ (by simp [PacketOperands.values]))).trans dims.2.2.2.symm)
  refine ⟨?_,?_⟩
  · dsimp only [Directory.ISA.frameLayout]
    rw [r1,r2,r3,r4]
    have high : frameField (readings pub) (readings mem) 70+1 = D.fields :=
      (congrArg (·+1) ext.fields).trans (Nat.sub_add_cancel fields)
    change ⟨D.teams,D.processors,D.literal,D.link,_,_,_,_,_⟩ = D
    rw [high]
    change ⟨D.teams,D.processors,D.literal,D.link,readings mem ((pub 0).val+67),
      readings mem ((pub 0).val+68),readings mem ((pub 0).val+69),readings mem ((pub 0).val+66),D.fields⟩ = D
    rw [ext.sites,ext.block,ext.description,ext.entries]
  · refine (first 8).trans ?_
    change (B.bank args 9).val = base
    rw [B.bank_passthrough args 9 (by decide) (by decide)]
    change (withDemandBase other base 9).val = base
    rw [withDemandBase, Function.update_self,word_val _ _ baseFit]

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryPrivatePlacement
section
/-! # The next native placement pass on each actual profile return

Use the physical return of the guarded history, its copied header and its 28 emitted
control words to run the private-placement instructions. The input consists of the real
cable triples, cell counts, private slots and live pairs from that return.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM VerifierNetwork RoutingISA RoutingISA.Evaluator Crossing GeometryFrameEncoding
open Packing Packing.RoutingOutputs Diagonal.ExternalSew.FieldExport

variable {K s m n C d k b W a o guesses time origin : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable {S Z : Type*} [Fintype S] [Fintype Z]

set_option maxRecDepth 3500 in
/-- Every actual accepted history prefix runs the following native private-slot pass with
its certified linear charge. The indirect gap is read from the geometry output's eighth
control and the other dimensions from the actual retained public frame. -/
theorem profile_private_placement (D : Directory.Layout) (N : Network K P bits) (cell : N.Site → Fin C)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (F : CellAddressCircuit.Fields s m n C d k b (S ⊕ Bool)) (source : VerifierNetwork.Frame Z S) (input : Z → Bool)
    (rep : CellAddressPhysical.Represents N cell aux siteID edgeID portID F ((withSewnFields source).eval input))
    (ids : ∀ c, (F.cells c).val = c.val) (wireFit : ∀ c,
      CellAddresses.guessedSize N cell c+CellAddresses.siteSize N cell c aux+CellAddresses.suppliedSize N cell c < 2^b)
    (hk : k ≤ b) (width : b ≤ W) (original : Fin D.entries → N.Site) (live : Fin a → P)
    (controls : Fin 28 → Fin (2^b)) (rest : VerifierNetwork.Frame (S ⊕ Bool) (Outputs o b))
    (body : Code) (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8) (bank : Bank W) (mem : Memory W) (ok : Prop)
    (prior : (Fin guesses → Bool) → Memory W → Prop) :
    let head := (pub 0).val
    let words := fun i => ParseBatchSort.value (fun j => (controlEmitter F hk (siteID ∘ original) (portID ∘ live)
      rest source controls).eval input (i,j))
    let resident := fun guess after => prior guess after ∧ Header head origin m C D.entries (readings after) ∧
      readings after (head+92) = controlsBase origin m C D.entries a ∧ DirectoryHeader D head after
    let gap := (controls 8).val
    let l := privateLayout head origin m C D.entries D.description gap
    ProfilePaths body guesses pub mac bank mem ok time origin words resident →
    head+92 < 2^W → controlsBase origin m C D.entries a+8 < 2^W →
    (∀ c, CellAddresses.suppliedSize N cell c+gap+D.entries*D.description < 2^W) →
    ∀ v : Returns body pub mac bank mem,
      BoundedRun pub mac PrivatePlacement.program v.val.2.1 v.val.2.2
        (PrivatePlacement.setup.slots+(D.entries*15+1)) (fun z => l.Image (readings v.val.2.2) D.entries z.mem) := by
  intro head words resident gap l paths frameRoom controlRoom bankRoom v
  obtain ⟨E,effects⟩ := paths.outputs (paths.passes.mp ⟨v⟩)
  obtain ⟨g,rfl⟩ := E.surjective v
  let h := E g
  obtain ⟨_,header,ptr,fields⟩ := paths.memory h g (effects g).1
  obtain ⟨img,_,controlWords⟩ := profile_controls F hk (siteID ∘ original) (portID ∘ live) rest source controls input
    origin h.val.2.2 width (effects g).2.2.2
  have address : (bases origin m C D.entries).livePairs < 2^W := by dsimp only [controlsBase] at controlRoom; omega
  have fits : readings h.val.2.2 (head+92)+8 < 2^W := ptr ▸ controlRoom
  have readGap : readings h.val.2.2 (readings h.val.2.2 (head+92)+8) = gap := ptr ▸ controlWords 8
  exact img.private_run N cell aux siteID edgeID portID F rep ids wireFit original live pub mac h.val.2.1 h.val.2.2
    origin D.description gap header fields.entries fields.description readGap frameRoom fits address bankRoom

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedRetainedControlReturn
section
/-! # Physical length-only controls of the retained packet emitter

The actual geometry decoder returns all control words at their numbered
positions before the packet. Changing the values of these controls leaves
the size of the serialized gate table fixed even when an additional public
history is required for the private packet.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open VPVNP VPVNP.VerifierNetwork VPVNP.BurstRAM RoutingISA GeometryFrameEncoding DiagonalResidueRAM
open Packing Packing.CellAddressCircuit Packing.RoutingOutputs Diagonal.ExternalSew.FieldExport
open BinPackingGames.Foundations.Complexity.CookLevin



variable {X Y V Z H : Type*} [Fintype X] [Fintype Y] [Fintype V] [Fintype Z] [Fintype H]
variable {s m n C d k w J P o W active reserve v : ℕ}
variable (B : Fields s m n C d k w (Z ⊕ Bool)) (hk : k≤w) (old : Fin J → Fin s) (ports : Fin P → Fin n)
    (packet : Frame ((Z ⊕ Bool) ⊕ H) (Outputs o w)) (src : Frame ((X ⊕ Fin reserve) ⊕ V) Z)
    (keep : Frame ((X ⊕ Fin reserve) ⊕ V) H)
    (hist : Frame (X ⊕ Y) (V ⊕ Unit)) (ord : Y ≃ Fin active) (fit : active≤reserve) (x : X → Bool)

local notation3 "emit" ctrl => emitter B hk old ports (privateControls B old ctrl packet) (withSewnFields src) keep

/-- Arbitrary shared terminal staging can forward the two constant wires.
The stored word uses those actual wire values at the caller's branch. -/
theorem controls_return_of_pins (sewn : Frame ((X ⊕ Fin reserve) ⊕ V) (Z ⊕ Bool))
    (controls : Fin v → Fin (2^w)) (word : Fin reserve → Bool) (hw : w≤W)
    (constants : ∀ b, sewn.eval (branch hist ord fit x word) (.inr b) = b)
    {pub : Arg → Word W} {mac : TeamOpcode.Macros W 8} {start after : Bank W} {mem result : Memory W}
    {fresh dest clock : ℕ} {es : List (TeamRAM.Event W)}
    (run : GeometryReturn pub mac start mem fresh dest clock (emittedWords hist ord fit
      (emitter B hk old ports (privateControls B old controls packet) sewn keep) x word) es after result) :
    ∀ i : Fin v, readings result (controlsBase dest m C J P+i.val) = (controls i).val := by
  let y := branch hist ord fit x word
  obtain ⟨_,raw⟩ := routing_return B hk old ports (privateControls B old controls packet) sewn keep
    hist ord fit x word hw run
  intro i
  have atWord := raw (Fin.natAdd (C+(J+C)) (i.castAdd o))
  simp only [privateControls,GeometryOutput.prepend_rest,joinedControls_first,controlWords,Frame.initial_eval,
    constants,Fin.val_natAdd,Fin.val_castAdd,ParseBatchCounts.value_encode] at atWord
  have addr : controlsBase dest m C J P+i.val = dest+m*3+RoutingOutputs.count m C J P+(C+(J+C)+i.val) := by
    dsimp only [controlsBase,bases,RoutingOutputs.count]; omega
  rw [addr]
  exact (congrArg Fin.val atWord).trans (word_val _ _ ((controls i).isLt.trans_le
    (Nat.pow_le_pow_right (by decide : 0<2) hw)))

/-- All controls read by the task, sparse fragment, and report stages come
from the same retained public execution as the packet and cable arrays. -/
theorem controls_return (controls : Fin v → Fin (2^w)) (word : Fin reserve → Bool) (hw : w≤W)
    {pub : Arg → Word W} {mac : TeamOpcode.Macros W 8} {start after : Bank W} {mem result : Memory W}
    {fresh dest clock : ℕ} {es : List (TeamRAM.Event W)}
    (run : GeometryReturn pub mac start mem fresh dest clock
      (emittedWords hist ord fit (emit controls) x word) es after result) :
    ∀ i : Fin v, readings result (controlsBase dest m C J P+i.val) = (controls i).val := by
  let y := branch hist ord fit x word
  obtain ⟨_,raw⟩ := routing_return B hk old ports (privateControls B old controls packet) (withSewnFields src) keep
    hist ord fit x word hw run
  apply controls_at B src y old controls (atExtra packet (keep.eval y)) dest result hw
  intro i
  simpa only [privateControls_eval] using raw i

/-- Absolute task addresses may be computed using an all-zero provisional
control vector and then embedded at the actual values. The compiled native
gate count, hence the geometry allocation, agrees exactly. -/
theorem geometryTable_size_controlWords (sewn : Frame ((X ⊕ Fin reserve) ⊕ V) (Z ⊕ Bool)) (a b : Fin v → Fin (2^w)) :
    let rows := fun ctrl => emitter B hk old ports (privateControls B old ctrl packet) sewn keep
    (geometryTable hist ord fit (rows a) x).size=(geometryTable hist ord fit (rows b) x).size := by
  intro rows
  have same : (rows a).core.fragment.gates=(rows b).core.fragment.gates := by
    apply subst_gates
    change (GeometryOutput.prepend (lift (CableTriples.frame B hk le_rfl))
      (GeometryOutput.prepend (lift (tail B hk old ports)) (privateControls B old a packet))).core.fragment.gates = _
    apply prepend_gates
    apply prepend_gates
    apply prepend_gates
    rfl
  apply compile_gates
  apply subst_gates
  simp only [Crossing.parallelFrame,JointScalar.parallel,Frame.select,Frame.withInput,Frame.subst,
    spliceCore,CircuitBatch.Fragment.append,Frame.initial,CircuitBatch.Frame.initial,CircuitBatch.Fragment.empty,
    List.map_nil,List.append_nil,same]

end PackedHistoryCircuit.Retained

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSparseArgumentControls
section
/-! # The sparse external-argument directory in the geometry output

The 28 existing control words are followed by nine physical controls for grouping
the live external fragments and preparing the compact cell arguments. The remaining
packet words begin at offset 37. All constant controls share the same two Boolean wires.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM VerifierNetwork RoutingISA GeometryFrameEncoding DiagonalResidueRAM ParseBatchSort
open Packing Packing.RoutingOutputs Diagonal.ExternalSew.FieldExport

variable {S Z : Type*} [Fintype S] [Fintype Z]
variable {s m n C d k w W J A o : ℕ}

/-- Read the original controls and the nine sparse-argument words from the same
successful native geometry return. No fresh runtime initialization of the extensions
is required. -/
theorem sparse_argument_controls (F : CellAddressCircuit.Fields s m n C d k w (S ⊕ Bool)) (hk : k ≤ w)
    (old : Fin J → Fin s) (ports : Fin A → Fin n) (rest : Frame (S ⊕ Bool) (Outputs o w))
    (source : Frame Z S) (controls : Fin 28 → Fin (2^w)) (extra : Fin 9 → Fin (2^w)) (input : Z → Bool)
    (origin : ℕ) (mem : Memory W) (width : w ≤ W) :
    let emit := controlEmitter F hk old ports (withControls extra rest) source controls
    (∀ i, readings mem (origin+i.val) = value (fun j => emit.eval input (i,j))) →
      (∀ i : Fin 28, readings mem (controlsBase origin m C J A+i.val) = (controls i).val) ∧
      (∀ i : Fin 9, readings mem (controlsBase origin m C J A+28+i.val) = (extra i).val) ∧
      ∀ i : Fin o, readings mem (controlsBase origin m C J A+37+i.val) =
        value (fun j => rest.eval ((withSewnFields source).eval input) (.inl (i,j))) := by
  intro emit out
  obtain ⟨_,raw,base⟩ := profile_controls F hk old ports (withControls extra rest) source controls input origin mem width out
  refine ⟨base,?_,?_⟩
  · intro i
    have part := raw (Fin.natAdd (C+(J+C)) (Fin.natAdd 28 (i.castAdd o)))
    simp only [withPrivateViews,GeometryOutput.prepend_rest,withControls_rest,withControls_first,
      Fin.val_natAdd,Fin.val_castAdd,control_value] at part
    have addr : controlsBase origin m C J A+28+i.val =
        origin+m*3+count m C J A+(C+(J+C)+(28+i.val)) := by dsimp [controlsBase,bases,count]; omega
    rw [addr]
    exact (congrArg Fin.val part).trans (word_val _ _ ((extra i).isLt.trans_le
      (Nat.pow_le_pow_right (by decide : 0<2) width)))
  · intro i
    have part := raw (Fin.natAdd (C+(J+C)) (Fin.natAdd 28 (Fin.natAdd 9 i)))
    simp only [withPrivateViews,GeometryOutput.prepend_rest,withControls_rest,Fin.val_natAdd] at part
    have addr : controlsBase origin m C J A+37+i.val =
        origin+m*3+count m C J A+(C+(J+C)+(28+(9+i.val))) := by dsimp [controlsBase,bases,count]; omega
    rw [addr]
    exact (congrArg Fin.val part).trans (word_val _ _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide) width)))

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedRetainedProfileImage
section
/-! # Routing and packet arrays at a complete signed or field profile return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open VPVNP.VerifierNetwork VPVNP.BurstRAM RoutingISA GeometryFrameEncoding DiagonalResidueRAM
open Packing Packing.CellAddressCircuit Packing.RoutingOutputs ParseBatchSort

variable {Γ Z H : Type*} [Fintype Γ] [Fintype Z] [Fintype H] {s m n C d k b J A v o W : ℕ}

/-- Recover every section of the actual returned packet emitter from the
physical words at the end of startup and pin preparation. This also applies
when the caller has kept the complete prefix return instead of its inner
geometry-only trace. -/
theorem packet_image_of_words (B : Fields s m n C d k b (Z ⊕ Bool)) (keys : k≤b) (width : b≤W)
    (old : Fin J → Fin s) (ports : Fin A → Fin n) (controls : Fin v → Fin (2^b))
    (packet : Frame ((Z ⊕ Bool) ⊕ H) (Outputs o b)) (src : Frame Γ (Z ⊕ Bool)) (keep : Frame Γ H)
    (y : Γ → Bool) (constants : ∀ bit, src.eval y (.inr bit) = bit)
    (dest : ℕ) (result : Memory W)
    (returned : ∀ i, readings result (dest+i.val) = value (fun j =>
      (emitter B keys old ports (privateControls B old controls packet) src keep).eval y (i,j))) :
    Image B old ports (src.eval y) dest (readings result) ∧
      (∀ i : Fin (C+(J+C)), readings result (dest+m*3+RoutingOutputs.count m C J A+i.val) =
        value (fun j => (privateViews B old).eval (src.eval y) (i,j))) ∧
      (∀ i : Fin v, readings result (controlsBase dest m C J A+i.val) = (controls i).val) ∧
      ∀ i : Fin o, readings result (packetBase dest m C J A v+i.val) =
        value (fun j => packet.eval (Sum.elim (src.eval y) (keep.eval y)) (.inl (i,j))) := by
  let rest := atExtra (privateControls B old controls packet) (keep.eval y)
  have low (f : Fin b → Bool) : (word W (value f)).val=value f :=
    word_val W _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide) width))
  have raw (i : Fin (m*3+(RoutingOutputs.count m C J A+((C+(J+C))+(v+o))))) :
      result (dest+i.val) = word W (value (fun j => (full B keys old ports rest).eval (src.eval y) (.inl (i,j)))) := by
    apply Fin.ext
    rw [low]
    simpa only [emitter_eval,readings,rest] using returned i
  obtain ⟨image,extra⟩ := of_packed_words B keys width old ports rest (src.eval y) dest result raw
  have data (i : Fin ((C+(J+C))+(v+o))) :
      readings result (dest+m*3+RoutingOutputs.count m C J A+i.val) =
        value (fun j => (privateControls B old controls packet).eval (Sum.elim (src.eval y) (keep.eval y)) (.inl (i,j))) := by
    simpa only [rest,atExtra_eval,readings] using (congrArg Fin.val (extra i)).trans (low _)
  refine ⟨image,fun i => ?_,fun i => ?_,fun i => ?_⟩
  · simpa only [privateControls,GeometryOutput.prepend_first,lift_eval,Fin.val_castAdd] using data (i.castAdd (v+o))
  · have val := data (Fin.natAdd (C+(J+C)) (i.castAdd o))
    simp only [privateControls,GeometryOutput.prepend_rest,joinedControls_first,controlWords,
      Frame.initial_eval,constants,Fin.val_natAdd,Fin.val_castAdd,ParseBatchCounts.value_encode] at val
    have addr : controlsBase dest m C J A+i.val =
      dest+m*3+RoutingOutputs.count m C J A+(C+(J+C)+i.val) := by dsimp [controlsBase,bases,RoutingOutputs.count]; omega
    exact addr ▸ val
  · have val := data (Fin.natAdd (C+(J+C)) (Fin.natAdd v i))
    simp only [privateControls,GeometryOutput.prepend_rest,joinedControls_rest,Fin.val_natAdd] at val
    have addr : packetBase dest m C J A v+i.val =
      dest+m*3+RoutingOutputs.count m C J A+(C+(J+C)+(v+i.val)) := by
      dsimp [packetBase,controlsBase,bases,RoutingOutputs.count]; omega
    exact addr ▸ val

end PackedHistoryCircuit.Retained

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0377x1a
section


-- SOURCE OAI.Computability.BorderVNP.PackedSewnFragmentScanImage
section
/-! # Exact chronological image of the sparse physical coalescing circuit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open VPVNP.VerifierNetwork


variable {w n : ℕ} (p : Frame (Bool × Column w) (Bool × Column w))

private theorem list_mem (x : Pin n w → Bool) (i : Fin n) {a : Parsed}
    (ha : a ∈ read (fun j => x (i,j))) : a ∈ list x := by
  apply List.mem_filterMap.mpr
  exact ⟨i,List.mem_finRange i,ha⟩

private theorem no_rows (x : Pin (n+1) w → Bool) (hc : Compact x) (h : active x 0 = false) : list x = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro i _
  have dead : active x i = false := by
    by_contra! live
    exact Bool.noConfusion (h.symm.trans (hc 0 i (Fin.zero_le _) (Bool.eq_true_of_not_eq_false live)))
  simp only [dead,Bool.false_eq_true,ite_false]

private theorem tail_compact (x : Pin (n+1) w → Bool) (hc : Compact x) : Compact (tail x) :=
  fun i j h => hc i.succ j.succ (Fin.succ_le_succ_iff.mpr h)

private theorem absorb_front (a b : Option Parsed) : (absorb a b).1.isSome = a.isSome := by
  cases a <;> cases b <;> simp [absorb,apply_ite Prod.fst,apply_ite Option.isSome]

private theorem absorb_list (a b : Option Parsed) (rest : List Parsed) (empty : b=none → rest=[]) :
    (absorb a b).1.toList ++ ((absorb a b).2.toList ++ rest) =
      a.elim (b.toList ++ rest) (fun r => prepend r (b.toList ++ rest)) := by
  cases a with
  | none => rfl
  | some a =>
    cases b with
    | none => rw [empty rfl]; rfl
    | some b => by_cases h : a.compatible b <;> simp [absorb,prepend,h]

private theorem read_flag (x : Column w → Bool) : (read x).isSome = x (.inl false) := by
  cases h : x (.inl false) <;> simp [read,h]

private theorem identity_eval (x : Pin n w → Bool) : (Frame.initial (id : Pin n w → _)).eval x = x :=
  funext (Frame.initial_eval _ _)

/-- Every enabled output is one maximal run, in the old-lane order of the sorted
positive source, and the first source position is retained whenever it is live. -/
theorem scan_state (hp : PairSpec p) (n : ℕ) (x : Pin n w → Bool) (hc : Compact x)
    (fit : ∀ a ∈ list x, a.Fits w) :
    list ((scan p n).eval x) = coalesce (list x) ∧
      ∀ i : Fin n, i.val = 0 → active ((scan p n).eval x) i = active x i := by
  induction n with
  | zero => exact ⟨rfl,fun i => i.elim0⟩
  | succ n ih =>
    cases n with
    | zero =>
      rw [scan,identity_eval]
      refine ⟨?_,fun _ _ => rfl⟩
      rw [list_cons]
      change _ ++ [] = coalesce (_ ++ [])
      cases read (fun j => x (0,j)) <;> rfl
    | succ n =>
      let xx := tail x
      let y := (scan p (n+1)).eval xx
      let z := (scan p (n+2)).eval x
      let u := input x y
      let a := read (fun j => x (0,j))
      let b := read (fun j => y (0,j))
      have priorImage := ih xx (tail_compact x hc) (fun r hr => fit r (list_cons x ▸ List.mem_append_right _ hr))
      have raw : (∀ k : Bool, ∀ t ∈ read (fun j => u (k,j)), t.Fits w) := by
        rintro (_|_) t h
        · exact fit t (list_mem x 0 h)
        · exact coalesce_fits (fun r hr => fit r (list_cons x ▸ List.mem_append_right _ hr)) t
            (priorImage.1 ▸ list_mem y 0 h)
      have update := hp u raw
      have same := advance_bit p (scan p (n+1)) x
      have left : (fun j => z (0,j)) = (fun j => p.eval u (false,j)) :=
        funext (same 0)
      have right : (fun j => z ((0 : Fin (n+1)).succ,j)) = (fun j => p.eval u (true,j)) :=
        funext (same (0 : Fin (n+1)).succ)
      have later : tail (tail z) = tail y := by
        funext q
        exact same q.1.succ.succ q.2
      have pairEq : (read (fun j => z (0,j)),read (fun j => (tail z) (0,j))) = absorb a b := by
        change (read (fun j => z (0,j)),read (fun j => z ((0 : Fin (n+1)).succ,j))) = _
        rw [left,right]
        exact update
      have lh : read (fun j => z (0,j)) = (absorb a b).1 := congrArg Prod.fst pairEq
      have rh : read (fun j => (tail z) (0,j)) = (absorb a b).2 := congrArg Prod.snd pairEq
      have head : active z 0 = active x 0 := by
        simpa only [a,read_flag,active] using (congrArg Option.isSome (congrArg Prod.fst pairEq)).trans (absorb_front a b)
      have vacant (h : b=none) : list (tail y) = [] := by
        have first : active xx 0 = false := by
          have val := congrArg Option.isSome h
          rw [←priorImage.2 0 rfl]
          exact (read_flag (fun j => y (0,j))).symm.trans val
        have noneLeft := no_rows xx (tail_compact x hc) first
        have nil : list y = [] := priorImage.1.trans ((congrArg coalesce noneLeft).trans rfl)
        rw [list_cons] at nil
        exact (List.append_eq_nil_iff.mp nil).2
      refine ⟨?_,?_⟩
      · change list z = _
        rw [list_cons z,list_cons (tail z),later,lh,rh,
          absorb_list a b (list (tail y)) vacant]
        rw [show b.toList ++ list (tail y) = list y from (list_cons y).symm,show list y = coalesce (list xx) from priorImage.1,list_cons x]
        cases aeq : read (fun j => x (0,j)) <;> simp [a,aeq,xx,coalesce]
      · intro i hi
        have eqn : i = 0 := Fin.ext hi
        exact eqn ▸ head

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnFragmentCanonical
section
/-! # Canonical zero source word for a clamped physical interval -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {n w : ℕ}

def zeroClamp (z : Pin n w) : Expr (Pin n w) :=
  match z.2 with
  | .inr (k,j) => if k = 3 then .and (.input (z.1,.inl true)) (.input (z.1,.inr (k,j))) else .input z
  | .inl _ => .input z

/-- A clamp writes a physical zero operand into its unused source position. -/
noncomputable def canonical (n w : ℕ) : Frame (Pin n w) (Pin n w) :=
  (Frame.initial id).step zeroClamp

/-- Only the existing source bits need one gate each to clear clamped words. -/
theorem canonical_size : (canonical n w).size ≤ n*(2+4*w)*3 := by
  have h (z : Pin n w) : (zeroClamp z).size ≤ 3 := by
    rcases z with ⟨i,c|⟨k,j⟩⟩
    · change 1 ≤ 3; decide
    · by_cases h : k=3 <;> simp [zeroClamp,h,StatementCircuit.Expr.size]
  simpa only [canonical,Frame.initial_size,Nat.zero_add,Pin,Column,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_fin] using Frame.step_size_le (Frame.initial (id : Pin n w → _)) zeroClamp 3 h

private theorem flags (x : Pin n w → Bool) (i : Fin n) (b : Bool) :
    (canonical n w).eval x (i,.inl b) = x (i,.inl b) := by
  simp [canonical,zeroClamp,StatementCircuit.Expr.eval]

private theorem values (x : Pin n w → Bool) (i : Fin n) (k : Fin 4) :
    word (fun j => (canonical n w).eval x (i,j)) k =
      if k=3 ∧ x (i,.inl true)=false then 0 else word (fun j => x (i,j)) k := by
  have zero : ∀ w, value (fun _ : Fin w => false) = 0 := by
    intro w
    induction w with
    | zero => rfl
    | succ w ih => simpa [value] using ih
  by_cases hk : k=3 <;> cases hb : x (i,.inl true) <;>
    simp [word,canonical,zeroClamp,StatementCircuit.Expr.eval,hk,hb,zero]

/-- Every nonsourced output has a literal numerical zero in its source column. -/
theorem canonical_clamp (x : Pin n w → Bool) (i : Fin n) (clamp : (canonical n w).eval x (i,.inl true)=false) :
    word (fun j => (canonical n w).eval x (i,j)) 3 = 0 := by
  rw [flags] at clamp
  simp [values,clamp]

/-- Clearing the ignored physical operand preserves the entire decoded chronology. -/
theorem canonical_list (x : Pin n w → Bool) : list ((canonical n w).eval x) = list x := by
  apply List.filterMap_congr
  intro i _
  simp only [active,parse,parseRow,flags,values]
  have h₀ : (0 : Fin 4) ≠ 3 := by decide
  have h₁ : (1 : Fin 4) ≠ 3 := by decide
  have h₂ : (2 : Fin 4) ≠ 3 := by decide
  by_cases h : x (i,.inl true) = true <;> simp [h,h₀,h₁,h₂]

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnWireFragments
section
/-! # Public gates for the retained wire intervals of exterior sewing

Every old cable has two potential sparse rows. A live, positive-width cable
contributes at each incident site, with a single source row for a self-loop.
The two singleton scans supply its local start before and after sewing.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.WireFragments

open Crossing PackedHistogram CellAddressCircuit CellAddressViews Inherited ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin


open scoped Classical

/-- Stable raw slot of an old row and its endpoint selector. The true selector denotes the source. -/
def ordinal {m : ℕ} : (Fin m × Bool) ≃ Fin (2*m) :=
  ((Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans finProdFinEquiv).trans (finCongr (Nat.mul_comm m 2))

variable {s m n M N C k w : ℕ} {σ τ : Type} [Fintype σ] [Fintype τ]
variable (before : Fields s m n C w k w σ) (after : Fields s M N C w k w τ)
variable (old : σ → τ) (present : Fin m → σ) (retained : Fin m → Fin M)

abbrev Pins (τ : Type) (s m n M N w : ℕ) :=
  τ ⊕ ((View s m n s × Fin w) ⊕ (View s M N s × Fin w))

noncomputable def starts : Frame τ (Pins τ s m n M N w) :=
  (parallelFrame ((Views.frame before).subst (Frame.initial old)) (Views.frame after)).withInput

def ptr (i : Fin m) (src : Bool) (j : Fin w) : Expr (Pins τ s m n M N w) :=
  .input (.inl (old (before.ptr (Layer.edgeEnd i src) j)))

def width (i : Fin m) (j : Fin w) : Expr (Pins τ s m n M N w) :=
  .input (.inl (old (before.edgeWidth i j)))

def live (i : Fin m) (src : Bool) : Expr (Pins τ s m n M N w) :=
  let nonzero := .not (OAI.Computability.BorderVNP.ParseRecords.eqWord (width before old i) (fun _ => .const false))
  let keep := if src then .const true else .not (OAI.Computability.BorderVNP.ParseRecords.eqWord (ptr before old i true) (ptr before old i false))
  .and (.input (.inl (old (present i)))) (.and nonzero keep)

def select (i : Fin m) (src : Bool) : Fragment.Column w → Expr (Pins τ s m n M N w)
  | .inl false => live before old present i src
  | .inl true => .const true
  | .inr (field,j) =>
    match field.val with
    | 0 => ptr before old i src j
    | 1 => .input (.inr (.inl (.inl (Layer.edgeEnd i src),j)))
    | 2 => width before old i j
    | _ => .input (.inr (.inr (.inl (Layer.edgeEnd (retained i) src),j)))

/-- Executable four-word rows on the actual old and sewn cable tables. -/
noncomputable def frame : Frame τ (Fragment.Pin (2*m) w) :=
  (starts before after old).step fun z => select before old present retained (ordinal.symm z.1).1 (ordinal.symm z.1).2 z.2

private theorem raw {x : τ → Bool} (z : τ) : (starts before after old).eval x (.inl z) = x z :=
  Frame.withInput_eval_inl ..

/-- The flags test actual occupancy, positive width and distinct endpoint pointers. -/
theorem frame_active (x : τ → Bool) (i : Fin m) (src : Bool) :
    Fragment.active ((frame before after old present retained).eval x) (ordinal (i,src)) = true ↔
    x (old (present i)) = true ∧ 0 < value (x ∘ old ∘ before.edgeWidth i) ∧
    (src=true ∨ value (x ∘ old ∘ before.ptr (Layer.edgeEnd i true)) ≠ value (x ∘ old ∘ before.ptr (Layer.edgeEnd i false))) := by
  let z := (starts before after old).eval x
  have ptrEq : (OAI.Computability.BorderVNP.ParseRecords.eqWord (ptr (M := M) (N := N) before old i true) (ptr before old i false)).eval z = true ↔
      value (x ∘ old ∘ before.ptr (Layer.edgeEnd i true)) = value (x ∘ old ∘ before.ptr (Layer.edgeEnd i false)) := by
    rw [OAI.Computability.BorderVNP.ParseRecords.eqWord_eval]
    simp only [wordValue,ptr,StatementCircuit.Expr.eval,z,raw,Function.comp_def]
  have zeroEq : (OAI.Computability.BorderVNP.ParseRecords.eqWord (width (M := M) (N := N) before old i) (fun _ => .const false)).eval z = true ↔
      value (x ∘ old ∘ before.edgeWidth i) = 0 := by
    rw [OAI.Computability.BorderVNP.ParseRecords.eqWord_eval]
    simp only [wordValue,width,StatementCircuit.Expr.eval,z,raw,Function.comp_def,Packing.CellAddressCircuit.zero_value]
  cases src <;> simp [Fragment.active,frame,select,live,StatementCircuit.Expr.eval,raw,z,←Bool.not_eq_true,ptrEq,zeroEq,Nat.pos_iff_ne_zero]

/-- The four decoded scalar fields use the raw owner pointer, the old and new
singleton incidence starts, and the live old word width. -/
theorem frame_parse (x : τ → Bool) (i : Fin m) (src : Bool) :
    Fragment.parse ((frame before after old present retained).eval x) (ordinal (i,src)) =
      ⟨value (x ∘ old ∘ before.ptr (Layer.edgeEnd i src)),
        ⟨value (fun j => (Views.frame before).eval (x ∘ old) (.inl (Layer.edgeEnd i src),j)),
         value (x ∘ old ∘ before.edgeWidth i),
         some (value (fun j => (Views.frame after).eval x (.inl (Layer.edgeEnd (retained i) src),j)))⟩⟩ := by
  have projection : (Frame.initial old).eval x = x ∘ old := funext (Frame.initial_eval old x)
  simp [Fragment.parse,Fragment.parseRow,Fragment.word,frame,select,ptr,width,starts,StatementCircuit.Expr.eval,projection,Function.comp_def]

/-- The only additional gates after the two scans are the word comparisons and sparse output pins. -/
theorem frame_size :
    (frame before after old present retained).size ≤ (Views.frame before).size+(Views.frame after).size+
      (2*m)*(2+4*w)*(60*w+20) := by
  have cmp {u v : Fin w → Expr (Pins τ s m n M N w)} (hu : ∀ j, (u j).size ≤ 1) (hv : ∀ j, (v j).size ≤ 1) :=
    OAI.Computability.BorderVNP.ParseRecords.eqWord_size u v hu hv
  have bound (i : Fin m) (b : Bool) : (live (M := M) (N := N) before old present i b).size ≤ 60*w+20 := by
    have p := cmp (u := ptr before old i true) (v := ptr before old i false) (fun _ => le_rfl) (fun _ => le_rfl)
    have z := cmp (u := width before old i) (v := fun _ => .const false) (fun _ => le_rfl) (fun _ => le_rfl)
    cases b <;> simp only [live,Bool.false_eq_true,ite_false,ite_true,StatementCircuit.Expr.size] <;> omega
  have all (z : Fragment.Pin (2*m) w) :
      (select before old present retained (ordinal.symm z.1).1 (ordinal.symm z.1).2 z.2 :
        Expr (Pins τ s m n M N w)).size ≤ 60*w+20 := by
    rcases z with ⟨i,b|⟨f,j⟩⟩
    · cases b
      · exact bound _ _
      · simp [select,StatementCircuit.Expr.size]
    · fin_cases f <;> simp [select,ptr,width,StatementCircuit.Expr.size]
  have h := Frame.step_size_le (starts before after old) _ (60*w+20) all
  simpa only [frame,starts,Frame.withInput_size,parallelFrame_size,Frame.subst_size,Frame.initial_size,zero_add,
    Fragment.Pin,Fragment.Column,Fintype.card_prod,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin,Nat.mul_assoc] using h

end Packing.SewnField.WireFragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnTileViews
section
/-! # Real singleton incidence columns for the six tile fragment slots

The two public site-local address scans run on the shared previous and
sewn endpoint columns. The owner is read through the old port pointer,
including zero extension to the common scalar width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment.Tile

open CellAddressCircuit CellAddressViews Inherited Crossing ParseBatchSort VPVNP.VerifierNetwork

variable {γ σ τ : Type*} [Fintype γ] [Fintype σ] [Fintype τ]
variable {s old p m n C C' d d' k k' w : ℕ}

/-- Shared upstream pins followed by the two virtual singleton-cell view tables. -/
abbrev Banks (γ : Type*) (s old p m n w : ℕ) :=
  γ ⊕ ((View s old p s × Fin w) ⊕ (View s m n s × Fin w))

variable (F : Fields s old p C d k w σ) (B : Fields s m n C' d' k' w τ)
variable (oldPin : σ → γ) (newPin : τ → γ)

/-- Gather both virtual singleton-cell passes on the same shared upstream pins. -/
noncomputable def physicalBase : Frame γ (Banks γ s old p m n w) :=
  (parallelFrame ((Views.frame F).subst (Frame.initial oldPin)) ((Views.frame B).subst (Frame.initial newPin))).withInput

/-- Actual physical sources of the four frozen fragment words. -/
def physicalFields (hd : d≤w) (zero : γ) : Inputs (Banks γ s old p m n w) p m n w where
  owner a j := .inl (widthPins hd zero (oldPin ∘ F.ptr (.inr a)) j)
  oldStart a j := .inr (.inl (.inl (.inr a),j))
  newStart e j := .inr (.inr (.inl e,j))

/-- The old owner word on the actual joined input. -/
theorem physical_owner (hd : d≤w) (zero : γ) (x : γ → Bool) (hz : x zero=false) (a : Fin p) :
    value ((physicalBase F B oldPin newPin).eval x ∘ (physicalFields (m:=m) (n:=n) F oldPin hd zero).owner a) =
      value (x ∘ oldPin ∘ F.ptr (.inr a)) := by
  have e : ((physicalBase F B oldPin newPin).eval x ∘ (physicalFields (m:=m) (n:=n) F oldPin hd zero).owner a) =
      x ∘ widthPins hd zero (oldPin ∘ F.ptr (.inr a)) := by funext j; simp [physicalFields,physicalBase]
  rw [e,widthPins_value hd zero _ x hz]

/-- The old slot is an address in the original site's one-copy slab. -/
theorem physical_oldStart (hd : d≤w) (zero : γ) (x : γ → Bool) (a : Fin p) :
    value ((physicalBase F B oldPin newPin).eval x ∘ (physicalFields (m:=m) (n:=n) F oldPin hd zero).oldStart a) =
      value (fun j => (Views.frame F).eval (x ∘ oldPin) (.inl (.inr a),j)) := by
  apply congrArg value
  funext j
  simp [physicalBase,physicalFields,Frame.subst_eval]
  rw [show (Frame.initial oldPin).eval x = x ∘ oldPin from funext (Frame.initial_eval oldPin x)]

/-- Every chosen new source uses its true singleton-cell incidence column. -/
theorem physical_newStart (hd : d≤w) (zero : γ) (x : γ → Bool) (e : End m n) :
    value ((physicalBase F B oldPin newPin).eval x ∘ (physicalFields (m:=m) (n:=n) F oldPin hd zero).newStart e) =
      value (fun j => (Views.frame B).eval (x ∘ newPin) (.inl e,j)) := by
  apply congrArg value
  funext j
  simp [physicalBase,physicalFields,Frame.subst_eval]
  rw [show (Frame.initial newPin).eval x = x ∘ newPin from funext (Frame.initial_eval newPin x)]

/-- The complete source of frozen tile fragments after the common geometry
state. Old and new coordinate fields may be wired to different subbanks. -/
noncomputable def physicalFrame {slots : ℕ} (hd : d≤w) (zero : γ) (rows : Fin slots → Option (Item p m n)) :
    Frame γ (Pin slots w) :=
  (frame (physicalFields F oldPin hd zero) rows).subst (physicalBase F B oldPin newPin)

theorem physicalFrame_eval {slots : ℕ} (hd : d≤w) (zero : γ) (rows : Fin slots → Option (Item p m n))
    (x : γ → Bool) :
    (physicalFrame F B oldPin newPin hd zero rows).eval x =
      (frame (physicalFields F oldPin hd zero) rows).eval ((physicalBase F B oldPin newPin).eval x) :=
  funext (Frame.subst_eval _ _ x)

/-- Both public singleton scans are shared across all tile slots. -/
theorem physicalFrame_size {slots : ℕ} (hd : d≤w) (zero : γ) (rows : Fin slots → Option (Item p m n)) :
    (physicalFrame F B oldPin newPin hd zero rows).size ≤
      (Views.frame F).size+(Views.frame B).size+slots*(2+4*w)*(16*w+22) := by
  simp only [physicalFrame,Frame.subst_size,physicalBase,Frame.withInput_size,parallelFrame_size,Frame.initial_size,zero_add]
  have bound := frame_size (physicalFields F oldPin hd zero) rows
  omega

/-- Exactly the genuine positive intervals survive the fixed rectangle. -/
theorem physicalFrame_active {slots : ℕ} (hd : d≤w) (zero : γ) (rows : Fin slots → Option (Item p m n))
    (x : γ → Bool) (i : Fin slots) :
    active ((physicalFrame F B oldPin newPin hd zero rows).eval x) i = true ↔ ∃ a, rows i=some a ∧ 0<a.span := by
  rw [physicalFrame_eval,active_iff]

/-- A populated physical row reads the parsed data of its actual input banks. -/
theorem physicalFrame_parse {slots : ℕ} (hd : d≤w) (zero : γ) (rows : Fin slots → Option (Item p m n))
    (x : γ → Bool) {i : Fin slots} {a : Item p m n} (row : rows i=some a)
    (fits : (physicalFields F oldPin hd zero).Fits ((physicalBase F B oldPin newPin).eval x) a) :
    parse ((physicalFrame F B oldPin newPin hd zero rows).eval x) i =
      (physicalFields F oldPin hd zero).parsed ((physicalBase F B oldPin newPin).eval x) a := by
  rw [physicalFrame_eval]
  exact parse_eq _ _ _ row fits

end Packing.SewnField.Fragment.Tile

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnTileColumnReads
section
/-! # Both physical endpoints of a sewn cable in the virtual singleton-site address scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Views

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical CellAddressViews ParseBatchSort VPVNP.VerifierNetwork



variable {D s m n C d k w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)
variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n) {x : σ → Bool}
variable (h : EndpointData N F siteID edgeID portID x) (fit : ∀ v, incoming N v < 2^w)

include h fit in
/-- The source column of the endpoint-only frame gives the exact site-local wire start. -/
theorem source_from_endpoints (e : N.Edge) :
    value (fun j => (frame F).eval x (.inl (Layer.edgeEnd (edgeID e) true),j)) =
      wireStart N edgeID portID (N.src e) ⟨e,Or.inl rfl⟩ := by
  change value (fun j => (frame F).eval x (.inl (.inl (.inl (edgeID e))),j)) = _
  simp only [frame,Frame.subst_eval]
  exact (CellAddressViews.source_value N siteID (fun _ => 0) siteID edgeID portID (fields F)
    (virtual_rep N F siteID edgeID portID h) (capacity N siteID fit) e).trans (wire_relabel N siteID edgeID portID _ _)

include h fit in
/-- The destination column also reads the shared input on a self-loop. -/
theorem dest_from_endpoints (e : N.Edge) :
    value (fun j => (frame F).eval x (.inl (Layer.edgeEnd (edgeID e) false),j)) =
      wireStart N edgeID portID (N.dst e) ⟨e,Or.inr rfl⟩ := by
  change value (fun j => (frame F).eval x (.inl (.inl (.inr (edgeID e))),j)) = _
  simp only [frame,Frame.subst_eval]
  exact (CellAddressViews.dest_value N siteID (fun _ => 0) siteID edgeID portID (fields F)
    (virtual_rep N F siteID edgeID portID h) (capacity N siteID fit) e).trans (wire_relabel N siteID edgeID portID _ _)

end Packing.Inherited.Views

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.W0007
section


-- SOURCE OAI.Computability.BorderVNP.PackedRoutingChooserHeader
section
/-! # The sparse chooser decodes its actual frame after the two placement passes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open RoutingISA VPVNP.BurstRAM DiagonalResidueRAM Cube.LabelIndex

/-- The private placement writes after the cable triples, so it preserves the
public frame and the entire triple array at their original addresses. -/
theorem private_before_ends {head origin m C J desc gap i : ℕ} {before after : ℕ → ℕ}
    (run : (privateLayout head origin m C J desc gap).Image before i after) (a : ℕ)
    (lt : a < (bases origin m C J).ends) : after a = before a := by
  apply run.outside
  · intro j _
    dsimp [privateLayout,bases] at *
    omega
  · left
    dsimp [privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied] at *
    omega

/-- Frame 6 is the actual geometry result, 7 the full physical cable count, 8 the
demand base, 9 its populated length, and 11 the true cell count after publication. -/
theorem chooser_header {W head origin m C J desc gap base : ℕ} (before : ℕ → ℕ)
    (after : Memory W) (rows : List Directory.Row) (initial : Header head origin m C J before)
    (f8 : before (head+8) = base) (headGeom : head+11 < origin) (headDemand : head+11 < base)
    (run : (privateLayout head origin m C J desc gap).Image before J (readings after))
    (fit : rows.length < 2^W) :
    let mem := readings (Directory.ISA.publish after head base rows)
    let l := Cube.LabelIndex.layout head mem
    l.cables = origin ∧ l.cableCount = m ∧ l.deliveries = base ∧
      l.deliveryCount = rows.length ∧ l.cells = C := by
  intro mem l
  have kept (i : ℕ) (hi : i ≤ 11) (ne : i ≠ 9) : mem (head+i) = before (head+i) := by
    have d := CableTriples.published_outside after head base rows (head+i) (by omega) (Or.inl (by omega))
    have p := private_before_ends run (head+i) (by dsimp [bases]; omega)
    exact (congrArg Fin.val d).trans p
  have cnt := (Directory.ISA.publish_read after head base rows (by omega)).1
  exact ⟨(kept 6 (by decide) (by decide)).trans initial.cables,
    (kept 7 (by decide) (by decide)).trans initial.edges,
    (kept 8 (by decide) (by decide)).trans f8,(congrArg Fin.val cnt).trans (word_val _ _ fit),
    (kept 11 (by decide) (by decide)).trans initial.cells⟩

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedRoutingPublishedRun
section
/-! # Native private placement and demand publication in one execution

From the actual geometry result, run the original-site prefix pass and then the compact
directory writer in the same memory. The output includes exactly the positive rows and
the true row count. Address room is obtained from the real cell-bank sizes and public
dimensions. An arbitrary value read by an unused terminal slice places no constraint on
the initial memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA VPVNP.BurstRAM
open scoped Classical

variable {D s m n C d k b W : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable {σ : Type*} [Fintype σ]

set_option maxHeartbeats 1000000 in
/-- One real native instruction trace computes the occupied placements and all seven-word
delivery records. Its two portions make no guesses and have positive sign. -/
theorem Image.publish_directory (dir : Directory.Layout) (N : Network D P bits) (cell : N.Site → Fin C)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (F : Fields s m n C d k b σ) {x : σ → Bool}
    (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (original : Fin dir.entries → N.Site) (live : Fin (dir.teams*dir.sites) → P)
    (origin base gap extent : ℕ) (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8) (bank : Bank W) (mem : Memory W)
    (img : Image F (siteID ∘ original) (portID ∘ live) x origin (readings mem))
    (header : Header (pub 0).val origin m C dir.entries (readings mem))
    (shape : Directory.ISA.frameLayout (readings pub) (readings mem) = dir)
    (dest : frameField (readings pub) (readings mem) 8 = base)
    (readGap : readings mem (readings mem ((pub 0).val+92)+8) = gap)
    (controlRoom : readings mem ((pub 0).val+92)+8 < 2^W)
    (before : (pub 0).val+92 < base) (reserve : base+7*dir.candidates ≤ origin)
    (bounds : dir.DestinationBounds) (teams : 0 < dir.teams) (fields : 0 < dir.fields)
    (sites : dir.processors ≤ dir.sites) (originals : dir.entries ≤ dir.teams*dir.sites)
    (cap : ∀ c, suppliedSize N cell c+gap+dir.entries*dir.description ≤ extent) :
    let head := (pub 0).val
    let b₀ := bases origin m C dir.entries
    let q := privateLayout head origin m C dir.entries dir.description gap
    Directory.ISA.wordBound (Directory.ISA.placementBound dir b₀.privatePairs b₀.livePairs extent) < 2^W →
    ∃ (es fs : List (TeamRAM.Event W)) (t u : Bank W) (mid : Memory W),
      let rows := dir.directory (Directory.ISA.placement (readings mid) b₀.privatePairs)
        (Directory.ISA.placement (readings mid) b₀.livePairs)
      let result := Directory.ISA.publish mid head base rows
      Runs pub mac PrivatePlacement.program bank mem es t mid ∧ q.Image (readings mem) dir.entries (readings mid) ∧
      Runs pub mac Directory.ISA.program t mid fs u result ∧
      Runs pub mac (.seq PrivatePlacement.program Directory.ISA.program) bank mem (es++fs) u result ∧
      traceCost (es++fs) ≤ PackedHistoryCircuit.deliveryScanTicks dir.entries dir.teams dir.sites ∧
      ∀ ev ∈ es++fs, ev.choices = [] ∧ ev.sign = .plus := by
  intro head b₀ q room
  let B := Directory.ISA.placementBound dir b₀.privatePairs b₀.livePairs extent
  have small : B < 2^W := by
    refine lt_of_le_of_lt ?_ room
    unfold Directory.ISA.wordBound
    nlinarith [Nat.zero_le (B^4),Nat.zero_le (B^3),Nat.zero_le (B^2)]
  have limits : b₀.livePairs ≤ B ∧ extent ≤ B := by dsimp [B,Directory.ISA.placementBound]; omega
  have lo : origin ≤ b₀.livePairs := by dsimp [b₀,bases]; omega
  have hl : base ≤ origin := (Nat.le_add_right ..).trans reserve
  have headerRoom := before.trans_le (hl.trans (lo.trans limits.1))
  have entries : readings mem (head+66) = dir.entries := congrArg Directory.Layout.entries shape
  have desc : readings mem (head+69) = dir.description := congrArg Directory.Layout.description shape
  obtain ⟨es,t,mid,run,ct,pref⟩ := img.private_run N cell aux siteID edgeID portID F net code fit original live
    pub mac bank mem origin dir.description gap header entries desc readGap (headerRoom.trans small) controlRoom
    (limits.1.trans_lt small) (fun c => (cap c).trans_lt (limits.2.trans_lt small))
  change q.Image (readings mem) dir.entries (readings mid) at pref
  have kept (j : ℕ) (hj : j≤92) : frameField (readings pub) (readings mid) j =
      frameField (readings pub) (readings mem) j := by
    apply private_before_ends pref
    change head+j < (bases origin m C dir.entries).ends
    dsimp only [bases]
    omega
  have now : Directory.ISA.frameLayout (readings pub) (readings mid) = dir := by
    rw [←shape]
    dsimp only [Directory.ISA.frameLayout]
    rw [kept 1 (by decide),kept 2 (by decide),kept 3 (by decide),kept 4 (by decide),
      kept 66 (by decide),kept 67 (by decide),kept 68 (by decide),kept 69 (by decide),kept 70 (by decide)]
  have offsets := img.occupied_offsets N cell aux siteID edgeID portID F net code fit original live
    head origin dir.description gap extent (readings mem) (readings mid) pref cap
  have hp : origin ≤ b₀.privatePairs := by dsimp [b₀,bases]; omega
  obtain ⟨fs,u,writer,cf⟩ := Directory.ISA.occupied_program_runs pub mac t mid dir base b₀.privatePairs b₀.livePairs
    extent bounds teams fields sites originals now ⟨(kept 8 (by decide)).trans dest,
      (kept 64 (by decide)).trans header.privatePairs,(kept 65 (by decide)).trans header.livePairs⟩
    offsets.1 offsets.2 room (by change head+70<base; omega) ⟨reserve.trans hp,reserve.trans lo⟩
  have joint := run.seq writer
  refine ⟨es,fs,t,u,mid,run,pref,writer,joint,?_,?_⟩
  · rw [show traceCost (es++fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
    exact Nat.add_le_add ct cf
  · exact joint.unsigned_events (by decide)

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryDemandPublication
section
/-! # The positive demand directory on each real chosen profile return

The actual return carries the installed ordinary and extended scalar words, the emitted
28 controls, and the final placement image. Both native placement passes continue from
that return's registers and memory, with no further profile choice.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM VerifierNetwork RoutingISA RoutingISA.Evaluator Crossing GeometryFrameEncoding
open Packing Packing.RoutingOutputs Diagonal.ExternalSew.FieldExport TeamContraction.ProcessorSlots
open DiagonalResidueRAM

variable {K s m n C d k b W o guesses time origin dg : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable {S Z : Type*} [Fintype S] [Fintype Z]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
/-- On every accepting execution of the real profile reader, the private prefix and
directory scanner publish exactly the chosen physical rows into the reserved workspace.
The initial scalar words are decoded from the actual startup. -/
theorem profile_demand_publication (D : Directory.Layout) (N : Network K P bits) (cell : N.Site → Fin C)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (F : CellAddressCircuit.Fields s m n C d k b (S ⊕ Bool)) (source : Frame Z S) (input : Z → Bool)
    (rep : CellAddressPhysical.Represents N cell aux siteID edgeID portID F ((withSewnFields source).eval input))
    (ids : ∀ c, (F.cells c).val = c.val) (wireFit : ∀ c,
      CellAddresses.guessedSize N cell c+CellAddresses.siteSize N cell c aux+CellAddresses.suppliedSize N cell c < 2^b)
    (hk : k ≤ b) (width : b ≤ W) (original : Fin D.entries → N.Site) (live : Fin (D.teams*D.sites) → P)
    (controls : Fin 28 → Fin (2^b)) (rest : Frame (S ⊕ Bool) (Outputs o b))
    (arena : StartupArena) (team : Fin arena.teams) (slot : ℕ) (p : ReferencePacket W dg)
    (other : Arg → Word W) (body : Code) (mac : TeamOpcode.Macros W 8) (bank : Bank W) (mem : Memory W) (ok : Prop)
    {PF : Pins.ProcessorFields (arena.operands team slot p).layout} (frame : BroadcastFrame) (A : AdviceLayout)
    (headerBits : List Bool) (extent : ℕ) :
    let a := D.teams*D.sites
    let B := arena.operands team slot p
    let pub := B.bank (core (withDemandBase other arena.next) origin m C)
    let words := fun i => ParseBatchSort.value (fun j => (controlEmitter F hk (siteID ∘ original) (portID ∘ live)
      rest source controls).eval input (i,j))
    let resident := fun g after => BootResidence (F:=PF) (k:=guesses) arena team slot p frame A pub mac headerBits mem bank g after ∧
      Header arena.frame origin m C D.entries (readings after) ∧
      readings after (arena.frame+92) = controlsBase origin m C D.entries a ∧ DirectoryHeader D arena.frame after
    let q := privateLayout arena.frame origin m C D.entries D.description (controls 8).val
    let t := bases origin m C D.entries
    ProfilePaths body guesses pub mac bank mem ok time origin words resident →
    B.Fits W → D.teams = B.layout.teams ∧ D.processors = B.layout.processors ∧
      D.literal = B.layout.literal ∧ D.link = B.layout.link →
    D.DestinationBounds → 0 < D.teams → 0 < D.fields → D.processors ≤ D.sites → D.entries ≤ a →
    arena.next+7*D.candidates ≤ origin → controlsBase origin m C D.entries a+8 < 2^W →
    (∀ c, CellAddresses.suppliedSize N cell c+(controls 8).val+D.entries*D.description ≤ extent) →
    Directory.ISA.wordBound (Directory.ISA.placementBound D t.privatePairs t.livePairs extent) < 2^W →
    ∀ v : Returns body pub mac bank mem, ∃ (es fs : List (TeamRAM.Event W)) (z u : Bank W) (mid : Memory W),
      let rows := D.directory (Directory.ISA.placement (readings mid) t.privatePairs)
        (Directory.ISA.placement (readings mid) t.livePairs)
      let result := Directory.ISA.publish mid arena.frame arena.next rows
      Runs pub mac PrivatePlacement.program v.val.2.1 v.val.2.2 es z mid ∧
      q.Image (readings v.val.2.2) D.entries (readings mid) ∧
      Runs pub mac Directory.ISA.program z mid fs u result ∧
      Runs pub mac (.seq PrivatePlacement.program Directory.ISA.program) v.val.2.1 v.val.2.2 (es++fs) u result ∧
      traceCost (es++fs) ≤ deliveryScanTicks D.entries D.teams D.sites ∧
      ∀ ev ∈ es++fs, ev.choices = [] ∧ ev.sign = .plus := by
  intro a B pub words resident q t paths fit dims bounds teams fields sites originalCap reserve controlRoom cap wordRoom v
  obtain ⟨E,effects⟩ := paths.outputs (paths.passes.mp ⟨v⟩)
  obtain ⟨g,rfl⟩ := E.surjective v
  let h := E g
  obtain ⟨⟨_,z,saved,_,boot,kept⟩,header,ptr,ext⟩ := paths.memory h g (effects g).1
  have same : (pub 0).val = arena.frame := B.frameBase_word _ fit
  have first := (resident_frames arena team slot p (Pins.extendGuess g) same boot kept).1
  have low : arena.frame+112 ≤ arena.next := by
    dsimp [StartupArena.next,StartupArena.hbase,StartupArena.ibase,StartupArena.broadcastBase,StartupArena.dense]
    omega
  have nextRoom : arena.next < 2^W :=
    ((Nat.le_add_right ..).trans reserve).trans_lt
      ((show origin ≤ controlsBase origin m C D.entries a by dsimp [controlsBase,bases]; omega).trans_lt (by omega))
  have ext' : DirectoryHeader D (pub 0).val h.val.2.2 := same ▸ ext
  obtain ⟨shape,base⟩ := decoded_demand_header D B other arena.next origin m C h.val.2.2 dims fit nextRoom fields first ext'
  obtain ⟨img,_,control⟩ := profile_controls F hk (siteID ∘ original) (portID ∘ live) rest source controls input
    origin h.val.2.2 width (effects g).2.2.2
  have run := img.publish_directory D N cell aux siteID edgeID portID F rep ids wireFit original live
    origin arena.next (controls 8).val extent pub mac h.val.2.1 h.val.2.2 (same ▸ header) shape base
    (by rw [same,ptr]; exact control 8) (by rw [same,ptr]; exact controlRoom)
    (by rw [same]; omega) reserve bounds teams fields sites originalCap cap wordRoom
  simpa only [same] using run

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteProfileInputs
section
/-! # Physical routing sources on the chosen profile return

The signed startup initializes the processor words, substitution bank and
broadcast operands. These three source regions lie below the true geometry
scratch and delivery directory. The private placement and publication stages
preserve them while writing the compact delivery count in field nine.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction ProcessorSlots Packing


variable {w d : ℕ} {P : Pins.Layout}

/-- Physical inputs for one team at the routing scheduler entry. -/
structure ProfileRouteInputs (F : Pins.ProcessorFields P) (f : BroadcastFrame)
    (pub : Arg → Word w) (guess : ℕ → Bool) (m : Memory w) : Prop where
  physical : F.ContainsInput m
  substituted : Pins.SubstitutionAt P guess m
  broadcast : f.At (readings pub) (readings m)

variable {f : BroadcastFrame} {pub : Arg → Word w} {guess : ℕ → Bool} {m after : Memory w}

/-- Agreement on the original input, frozen index and seven broadcast words suffices
to transfer the actual routing sources, independently of the other frame fields. -/
theorem ProfileRouteInputs.congr {F : Pins.ProcessorFields P} (src : ProfileRouteInputs F f pub guess m)
    (input : ∀ a < F.header.length, after a = m a)
    (pins : ∀ j < P.count, after (P.ibase+j) = m (P.ibase+j))
    (frame : ∀ k ∈ [0,1,2,3,4,5,25], after ((pub 0).val+k) = m ((pub 0).val+k)) :
    ProfileRouteInputs F f pub guess after := by
  refine ⟨fun a ha => (input a ha).trans (src.physical a ha),fun j hj => (pins j hj).trans (src.substituted j hj),?_⟩
  have eq (k : ℕ) (hk : k ∈ [0,1,2,3,4,5,25]) :
      frameField (readings pub) (readings after) k = frameField (readings pub) (readings m) k :=
    congrArg Fin.val (frame k hk)
  simpa only [BroadcastFrame.At,eq 0 (by decide),eq 1 (by decide),eq 2 (by decide),
    eq 3 (by decide),eq 4 (by decide),eq 5 (by decide),eq 25 (by decide)] using src.broadcast

/-- A prepared native memory retains the original input and seven broadcast operands
and has exactly the selected pin array. This form applies also to a finite profile
startup that reads the broadcast without installing a reference packet. -/
theorem profileRouteInputs_of_prepared {F : Pins.ProcessorFields P} {fresh : ℕ}
    (input : F.ContainsInput m) (frame : f.At (readings pub) (readings m)) (sep : Pins.Separated P)
    (inputClear : PinClear P 0 F.header.length) (frameClear : PinClear P (pub 0).val 112)
    (tapeRoom : F.header.length ≤ fresh) (frameRoom : (pub 0).val+112 ≤ fresh)
    (pinRoom : P.ibase+P.count ≤ fresh)
    (resident : ∀ j < fresh, after j = Pins.preparedMemory P guess m P.count j) :
    ProfileRouteInputs F f pub guess after := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    have keep := PinClear.read inputClear guess m x hx
    rw [Nat.zero_add] at keep
    exact (resident x (hx.trans_le tapeRoom)).trans (keep.trans (input x hx))
  · intro j hj
    exact (resident _ (by omega)).trans (Pins.preparedMemory_substitute P guess m sep le_rfl hj)
  · have keep (k : ℕ) (hk : k < 112) :
        frameField (readings pub) (readings after) k = frameField (readings pub) (readings m) k :=
      congrArg Fin.val ((resident ((pub 0).val+k) (by omega)).trans (PinClear.read frameClear guess m k hk))
    simpa only [BroadcastFrame.At,keep 0 (by decide),keep 1 (by decide),keep 2 (by decide),
      keep 3 (by decide),keep 4 (by decide),keep 5 (by decide),keep 25 (by decide)] using frame

variable (a : StartupArena) (team : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d)
local notation "L" => PacketOperands.layout (a.operands team slot packet)

/-- The original processor tapes end exactly at the boot frame, and the entire
substitution bank and 112-word frame precede the first available scratch word. -/
theorem routeInput_room (F : Pins.ProcessorFields L) :
    F.header.length = a.frame ∧ a.frame+112 ≤ a.next ∧
      a.frame+112 ≤ (L).ibase ∧ (L).ibase+(L).count ≤ a.next := by
  have stride : (L).stride = a.stride := by
    change a.literal+(a.teams-1)*a.link+a.literal = 2*a.literal+(a.teams-1)*a.link
    omega
  refine ⟨by rw [F.header_length,stride]; rfl,?_⟩
  change a.frame+112 ≤ a.frame+112+a.copied+a.header+a.count+a.count ∧
    a.frame+112 ≤ a.frame+112+a.copied+a.header ∧
    a.ibase+a.count ≤ a.ibase+a.count+a.count
  omega

private theorem pinSeparated : Pins.Separated L := by
  have stride : (L).stride = a.stride := by
    change a.literal+(a.teams-1)*a.link+a.literal = 2*a.literal+(a.teams-1)*a.link
    omega
  apply Pins.Separated.of_intervals
  · rw [stride]
    change a.frame ≤ a.frame+112+a.copied+a.header
    omega
  · rw [stride]
    change a.frame ≤ a.frame+112+a.copied+a.header+a.count
    omega
  · exact .inl le_rfl

variable {F : Pins.ProcessorFields (a.operands team slot packet).layout}
variable {A : AdviceLayout} {bits : List Bool} {z : Bank w} {saved : Memory w}

/-- At any true geometry return, the signed boot and concrete prepared-memory
residence recover all three routing inputs for exactly that path's pin choices. -/
theorem profileRouteInputs_of_boot (base : (pub 0).val = a.frame)
    (boot : JointHeader.BootHeaderState F f A packet pub bits z saved)
    (resident : ∀ j < a.next, after j = Pins.preparedMemory L guess saved (L).count j) :
    ProfileRouteInputs F f pub guess after := by
  obtain ⟨input,fr,_,last⟩ := routeInput_room a team slot packet F
  have clear := arena_pin_clear a team slot packet
  exact profileRouteInputs_of_prepared boot.input boot.frame.broadcast (pinSeparated a team slot packet)
    (F.header_length ▸ clear.1) (base ▸ clear.2.1) (by omega) (base ▸ fr) last resident

/-- The low-memory part of the actual chosen-profile path certificate contains its
boot return and its own native substitution choices. -/
theorem BootResidence.routeInputs {k : ℕ} {mac : TeamOpcode.Macros w 8} {bank : Bank w}
    {initial : Memory w} {g : Fin k → Bool} (base : (pub 0).val = a.frame)
    (path : BootResidence (F := F) a team slot packet f A pub mac bits initial bank g after) :
    ProfileRouteInputs F f pub (Pins.extendGuess g) after := by
  obtain ⟨_,_,_,_,boot,resident⟩ := path
  exact profileRouteInputs_of_boot a team slot packet base boot resident

/-- The actual geometry interpreter supplies residence directly from its protected
prefix when run on the memory returned by native pin preparation. -/
theorem GeometryReturn.routeInputs {o fresh dest clock : ℕ} {output : Fin o → ℕ}
    {mac : TeamOpcode.Macros w 8} {s t : Bank w} {trace : List (TeamRAM.Event w)}
    (base : (pub 0).val = a.frame) (boot : JointHeader.BootHeaderState F f A packet pub bits z saved)
    (geo : GeometryReturn pub mac s (Pins.preparedMemory L guess saved (L).count) fresh dest clock output trace t after)
    (lower : a.next ≤ fresh) : ProfileRouteInputs F f pub guess after :=
  profileRouteInputs_of_boot a team slot packet base boot fun j hj => geo.preserved j (hj.trans_le lower)

/-- After the real private placement and directory publication, every word below
the first delivery record survives except the field where publication stores the count. -/
theorem directoryPublished_low {frame origin edges cells entries desc gap next : ℕ}
    {before placed : Memory w} (rows : List Directory.Row)
    (place : (RoutingOutputs.privateLayout frame origin edges cells entries desc gap).Image
      (readings before) entries (readings placed)) (room : next ≤ origin)
    (x : ℕ) (hx : x < next) (other : x ≠ frame+9) :
    Directory.ISA.publish placed frame next rows x = before x := by
  rw [CableTriples.published_outside placed frame next rows x other (Or.inl hx)]
  apply Fin.ext
  exact RoutingOutputs.private_before_ends place x (by dsimp [RoutingOutputs.bases]; omega)

/-- All physical source predicates hold on the memory from which the native
public group schedule starts. The delivery rows may have arbitrary contents. -/
theorem ProfileRouteInputs.atPublishedDirectory {origin edges cells entries desc gap : ℕ}
    {placed : Memory w} (src : ProfileRouteInputs F f pub guess m) (base : (pub 0).val = a.frame)
    (rows : List Directory.Row) (place : (RoutingOutputs.privateLayout a.frame origin edges cells entries desc gap).Image
      (readings m) entries (readings placed)) (room : a.next ≤ origin) :
    ProfileRouteInputs F f pub guess (Directory.ISA.publish placed a.frame a.next rows) := by
  obtain ⟨input,fr,ib,last⟩ := routeInput_room a team slot packet F
  apply src.congr
  · intro x hx
    rw [input] at hx
    exact directoryPublished_low rows place room x (by omega) (by omega)
  · intro j hj
    exact directoryPublished_low rows place room _ (by omega) (by omega)
  · intro k hk
    rw [base]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    exact directoryPublished_low rows place room _ (by omega) (by omega)

/-- The compact demand stream is compiled from the real placements at the end of the
private pass. This specializes the low-source proof to the exact pre-schedule state
published by the physical profile path. -/
theorem BootResidence.demandInputs {k origin edges cells gap : ℕ} {mac : TeamOpcode.Macros w 8}
    {bank : Bank w} {initial placed : Memory w} {g : Fin k → Bool}
    (base : (pub 0).val = a.frame) (D : Directory.Layout)
    (path : BootResidence (F := F) a team slot packet f A pub mac bits initial bank g after)
    (place : (RoutingOutputs.privateLayout a.frame origin edges cells D.entries D.description gap).Image
      (readings after) D.entries (readings placed)) (reserve : a.next+7*D.candidates ≤ origin) :
    let tables := RoutingOutputs.bases origin edges cells D.entries
    let rows := D.directory (Directory.ISA.placement (readings placed) tables.privatePairs)
      (Directory.ISA.placement (readings placed) tables.livePairs)
    ProfileRouteInputs F f pub (Pins.extendGuess g) (Directory.ISA.publish placed a.frame a.next rows) := by
  intro tables rows
  exact (path.routeInputs a team slot packet base).atPublishedDirectory a team slot packet base rows place (by omega)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedRoutingWorkspace
section
/-! # Placement workspace for the actual selected geometry output

The one-field and two-field instances reserve the true candidate count before
the selected circuit's scratch. Both placement-table bases and all thirty-seven
indirect controls lie within that allocation. The site block width is the
ceiling obtained from the actual number of occupied verifier slots.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open Filter TeamScales Packing RoutingOutputs
open GeometryAdviceRate (packetWords)

/-- Uniform room for the real directory and geometry, including a verifier
whose occupied slots use just one live field. -/
theorem eventually_cover_workspace_fields (I : Type) [Fintype I] [Nonempty I]
    {α τ : ℝ} (ha : 0 < α) (ha' : α < 1/1000) (ht : 0 < τ) (hts : τ < α/100)
    {K : ℕ} (hK : 1 ≤ K) (fan : τ*Real.logb 2 K ≤ α) :
    ∀ᶠ n : ℕ in atTop, ∀ (r header copied w slots u k o b : ℕ) (D : Directory.Layout),
      0 < r → 0 < slots → r*literal α n ≤ slots → slots ≤ r*n →
      let N := teams α τ K n
      let V := CoverScale.sites I (CoverScale.initialDepth I r n)
      let arena : StartupArena := ⟨N,r,literal α n,link (τ/5) N n,header,copied⟩
      D.teams = N → D.processors = r → D.entries = K^epochs τ n*V → D.fields ≤ 2 →
      D.block = blockWidth slots V → D.literal = literal α n →
      header ≤ r*arena.link → copied ≤ r*block (τ/5) n → logWidth r n ≤ w → 1 ≤ b → 1 ≤ w →
      packetWords k u o b*w ≤ r*width n (95/100:ℝ) →
      let fresh := arena.next+7*D.candidates
      let stop := GeometryAdvice.Allocation.stop fresh u k o b w
      arena.frame+112 ≤ arena.next ∧ stop ≤ 2*r*n ∧ stop < 2^w := by
  have base := eventually_cover_workspace I ha ha' ht hts hK fan 1 (by decide)
  have arenas := StartupArena.eventually_fits (by linarith : 0<τ/5) (by linarith : τ/5≤α)
  filter_upwards [base,arenas,eventually_many_teams ha τ hK 3] with n cut asize three
  intro r header copied w slots u k o b D hr hs litSlots slotCap N V arena nt nr ne nf nb nl hH hC hw hb hw' cap fresh stop
  let two := { D with fields := 2 }
  have x := cut r header copied w slots u k o b two hr hs litSlots slotCap nt nr ne rfl nb nl hH hC hw hb hw' cap
  let top := GeometryAdvice.Allocation.stop (arena.next+7*two.candidates) u k o b w
  change arena.frame+112 ≤ arena.next ∧ _ ∧ 1*(top-arena.next) ≤ r*n ∧ top < 2^w at x
  have counts : D.candidates ≤ two.candidates := by
    change 2*D.entries+D.teams*D.processors*D.fields*(D.literal/D.block+2) ≤
      2*D.entries+D.teams*D.processors*2*(D.literal/D.block+2)
    gcongr
  have le : stop ≤ top := by
    dsimp only [stop,top,GeometryAdvice.Allocation.stop,GeometryAdvice.Allocation.packed,GeometryAdvice.Allocation.dense,
      GeometryAdvice.Allocation.dest,GeometryAdvice.Allocation.temp,fresh]
    omega
  have arenaRoom := (asize r N header copied w hr three hH hC hw).1
  change arena.next < r*n at arenaRoom
  have diff := x.2.2.1
  rw [one_mul] at diff
  exact ⟨x.1,by rw [Nat.mul_assoc]; omega,le.trans_lt x.2.2.2⟩

/-- Concrete placement room obtained from the real evaluator's output count
and the end of its allocated scratch, on each selected network. -/
theorem output_directory_room {n r W base u k o b gap m C slots : ℕ} {α ξ : ℝ}
    (D : Directory.Layout) (hn : 1 ≤ n) (hr : 1 ≤ r) (ha : 0 ≤ α) (hx : 0 ≤ ξ)
    (teams : D.teams ≤ n) (procs : D.processors = r) (fields : D.fields ≤ 2)
    (lit : D.literal = literal α n) (linkEq : D.link = link ξ D.teams n)
    (sites : r ≤ D.sites) (cover : D.sites ≤ r*n) (block : D.block = blockWidth slots D.sites)
    (pos : 0 < slots) (supply : r*D.literal ≤ slots) (slotCap : slots ≤ r*n)
    (desc : D.description ≤ D.literal/2) (entries : D.entries ≤ D.teams*D.sites)
    (tails : D.entries*D.description ≤ D.teams*r*(D.literal/2))
    (extra : gap ≤ n^2) (wide : 16*(logWidth r n+2) ≤ W) :
    let a := D.teams*D.sites
    let fresh := base+7*D.candidates
    let origin := GeometryAdvice.Allocation.dest fresh u k o b
    let stop := GeometryAdvice.Allocation.stop fresh u k o b W
    let p := bases origin m C D.entries
    m*3+RoutingOutputs.count m C D.entries a+((C+(D.entries+C))+37) ≤ o →
    stop ≤ 2*r*n → stop < 2^W →
    base+7*D.candidates ≤ origin ∧ controlsBase origin m C D.entries a+36 < 2^W ∧
      width n (1/5)+gap+D.entries*D.description ≤ 3*(r*n)^2 ∧
      Directory.ISA.wordBound (Directory.ISA.placementBound D p.privatePairs p.livePairs (3*(r*n)^2)) < 2^W := by
  intro a fresh origin stop p out small room
  have whole : controlsBase origin m C D.entries a+37 ≤ stop := by
    dsimp only [controlsBase,bases,RoutingOutputs.count] at out ⊢
    change _ ≤ origin+o+GeometryOutput.packetCount u k o b*W+GeometryOutput.packetCount u k o b
    omega
  have indices : p.privatePairs ≤ 2*r*n ∧ p.livePairs ≤ 2*r*n := by
    dsimp only [controlsBase,p,bases] at whole ⊢
    omega
  exact ⟨by dsimp only [origin,GeometryAdvice.Allocation.dest,GeometryAdvice.Allocation.temp,fresh]; omega,
    by omega,Directory.ISA.directory_slot_word_room D hn hr ha hx teams procs fields lit linkEq sites cover block
      pos supply slotCap desc entries tails indices extra wide⟩

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSeedBoxRate
section
/-! # Fixed common header and immutable body lengths for the original private tapes

The scalar field count of the body is linear in the initial fine-site and channel capacities.
Every wire operand is relative to this site. Its binary length therefore fits the ordinary
machine width uniformly in the number of processors.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover CoverScale TeamScales Filter Diagonal.ExternalSew


/-- Capacity of the private one-copy tape's relative addresses and its stored fine factors.
The incoming bank counts both ends of each possible directed channel and the single grouped port. -/
noncomputable def seedBoxCapacity (n r q depth degree : ℕ) :=
  5*seedSiteCapacity n r q depth + GridHosts.inputBlockWidth r n q depth +
    2*degree*seedChannelWidth n r q depth

/-- The actual padded route budget controls all relative indices in the one-copy body. -/
theorem seedBoxCapacity_le (n r q depth degree : ℕ) :
    seedBoxCapacity n r q depth degree ≤ (11+2*degree)*seedChannelWidth n r q depth := by
  have h := seed_capacity_le n r q depth
  unfold seedBoxCapacity
  nlinarith only [Nat.mul_le_mul_left 5 h.2,h.1]

theorem box_bounds {n r q depth degree : ℕ} (hn : 8 ≤ n) (hr : 1 ≤ r)
    (cap : seedBoxCapacity n r q depth degree ≤ n) :
    BottomGridBank.bodyBudget (seedBoxCapacity n r q depth degree) ≤
      (4*(1+19*(11+2*degree)))*(seedChannelWidth n r q depth+1)*logWidth r n := by
  let C := seedChannelWidth n r q depth
  let K := seedBoxCapacity n r q depth degree
  let L := logWidth r n
  have bits := (Nat.size_le_size (max_le hn cap)).trans (CellMacro.Generator.size_le_logWidth n r hr)
  have length : 1 ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from Shortening.PublicCapacity.public_logWidth ..]
    exact (show 1 = Nat.clog 2 2 by decide).le.trans (Nat.clog_mono_right 2 (by nlinarith))
  have hcap := seedBoxCapacity_le n r q depth degree
  change K ≤ (11+2*degree)*C at hcap
  have hbase : 1+19*K ≤ (1+19*(11+2*degree))*(C+1) := by nlinarith only [hcap]
  have hbits : 2*(max 8 K).size+2 ≤ 4*L := by change (max 8 K).size ≤ L at bits; omega
  exact (Nat.mul_le_mul hbase hbits).trans_eq (by ring)

/-- Instantiate the original tape rate with the actual length formula for the stored
one-copy Boolean factors and the three-field weighted-occurrence sidecar. Both the
individual two-processor delivery and the simultaneous storage of every original site
hold for one common width fixed solely by the dimensions. -/
theorem eventually_padded_seed_description {α τ : ℝ} (hα : 0 < α) (hα' : α < 1/1000) (hτ : 0 < τ)
    (hτ' : τ < α/100) (q degree headerFactor : ℕ) [NeZero q] :
    ∃ ω B : ℝ, 0 < ω ∧ 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      (r:ℝ) ≤ 2^((n:ℝ)^ω) → ∀ depth : ℕ, depth+1 = initialDepth (Fin q) r n →
      let H := headerFactor*logWidth r n
      let cap := seedBoxCapacity n r q depth degree
      let dB := seedDescriptionWidth n r q depth H (BottomGridBank.bodyBudget cap)
      let V := GridHosts.tileCount q depth
      cap ≤ n ∧ (dB:ℝ) ≤ B*(n:ℝ)^(1/10+τ/20)*(logWidth r n:ℝ)^4 ∧
        ((V*dB : ℕ):ℝ) ≤ B*volume τ r n*(logWidth r n:ℝ)^4 ∧ dB ≤ literal α n/2 ∧
        ∀ K, K^epochs τ n * V * dB ≤ teams α τ K n*r*(literal α n/2) := by
  obtain ⟨u,hu,tapes⟩ := eventually_seed_tapes hα hα' hτ hτ' q 1
  let A := max headerFactor (4*(1+19*(11+2*degree)))
  obtain ⟨B,hB,rates⟩ := tapes A
  obtain ⟨v,hv,seed⟩ := eventually_seed_capacity q hτ
  obtain ⟨w,hw,poly⟩ := exists_polylog_budget 3 (show (0:ℝ)<1/10 by norm_num)
  let ω := min (min u v) w
  let C : ℝ := (11+2*(degree:ℝ))*((96*(4*q+1)+1:ℝ)*factor (Fin q))
  have hg := eventually_rpow_gap (show 1/10+τ/20+1/10 < (1:ℝ) by linarith) C
  refine ⟨ω,B,lt_min (lt_min hu hv) hw,hB,?_⟩
  filter_upwards [rates,seed,poly,hg,eventually_ge_atTop 8] with n rateN seedN polyN absorb hn
  intro r hr rmax depth hd H cap dB V
  have hn1 : 1 ≤ n := by omega
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have sm := (seedN r hr (batch_mono hn1 ((min_le_left _ _).trans (min_le_right _ _)) rmax) depth hd).1
  have log := polyN r hr (batch_mono hn1 (min_le_right _ _) rmax)
  have capBound : cap ≤ n := by
    apply (Nat.cast_le (α:=ℝ)).mp
    calc
      (cap:ℝ) ≤ (11+2*(degree:ℝ))*seedChannelWidth n r q depth := by exact_mod_cast seedBoxCapacity_le n r q depth degree
      _ ≤ C*(n:ℝ)^(1/10+τ/20)*(n:ℝ)^(1/10:ℝ) := by
        apply (mul_le_mul_of_nonneg_left sm (by positivity : 0 ≤ 11+2*(degree:ℝ))).trans
        dsimp only [C]
        calc
          _ = ((11+2*(degree:ℝ))*((96*(4*q+1)+1:ℝ)*factor (Fin q))*(n:ℝ)^(1/10+τ/20))*(logWidth r n:ℝ)^3 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left log (by positivity)
      _ = C*(n:ℝ)^(1/10+τ/20+1/10) := by rw [Real.rpow_add hn0 (1/10+τ/20) (1/10)]; ring
      _ ≤ _ := by simpa only [Real.rpow_one] using absorb
  have head : H ≤ A*(logWidth r n)^1 := by
    rw [pow_one]
    exact Nat.mul_le_mul_right _ (le_max_left ..)
  have body : BottomGridBank.bodyBudget cap ≤ A*(seedChannelWidth n r q depth+1)*(logWidth r n)^1 := by
    rw [pow_one]
    exact (box_bounds hn hr capBound).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right ..)))
  have run := rateN r hr (batch_mono hn1 ((min_le_left _ _).trans (min_le_left _ _)) rmax) depth hd H
    (BottomGridBank.bodyBudget cap)
  have one := run 1 head body
  exact ⟨capBound,one.1,one.2.1,one.2.2.1,fun K => (run K head body).2.2.2⟩

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSeedSewnCaps
section
/-!
# Sewn record budgets at the actual seed description and channel widths

The private one-copy payload includes the whole opaque padded description.
The sparse initial count uses only public names. One admissible processor
exponent controls both charges and all outer histories.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover CoverScale TeamScales Filter Diagonal.ExternalSew
open scoped Classical

/-- Specializing the two sewn resource estimates to the true finite-cover
width and complete one-copy private descriptor, with integral copy, epoch and
cell thresholds. The fixed bound A may include the direction catalog and
the native per-record constants. -/
theorem eventually_seed_sewn_caps {α τ : ℝ} (hα : 0 < α) (hα' : α < 1/1000) (hτ : 0 < τ)
    (ht : τ < α/100) {fan C : ℕ} (hfan : 1 ≤ fan) (hc : 1 ≤ C)
    (fanGrowth : τ*Real.logb 2 fan ≤ α) (growth : τ*Real.logb 2 C ≤ α/10)
    (q degree headerFactor A : ℕ) [NeZero q] :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n:ℝ)^ω) →
      ∀ depth, depth+1 = initialDepth (Fin q) r n →
      let H := seedChannelWidth n r q depth
      let cap := seedBoxCapacity n r q depth degree
      let dB := seedDescriptionWidth n r q depth (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)
      let b := width n α
      let T := epochs τ n
      ∀ BP BE : ℕ, BP ≤ A*b → BE ≤ A*b*(1+H+dB) →
        5*b*(C^T*BP) ≤ width n (1/100) ∧ 7*(C^T*BE) ≤ width n (1/5) ∧ BE ≤ width n (1/5) := by
  obtain ⟨u,hu,hw⟩ := eventually_seed_capacity q hτ
  obtain ⟨v,B,hv,hB,htape⟩ := eventually_padded_seed_description hα hα' hτ ht q degree headerFactor
  have hcr : 1 ≤ (C:ℝ) := by exact_mod_cast hc
  obtain ⟨z,hz,hbud⟩ := eventually_sewn_resources hα' hτ ht hfan fanGrowth hcr growth 4
  let A₁ := (96*(4*(q:ℝ)+1)+1)*factor (Fin q)
  have hA₁ : 0 ≤ A₁ := by dsimp [A₁]; positivity
  let A₂ := (A:ℝ)*(1+A₁+B)
  have hA₂ : 0 ≤ A₂ := by dsimp [A₂]; positivity
  refine ⟨min u (min v z),lt_min hu (lt_min hv hz),?_⟩
  filter_upwards [hw,htape,hbud A₂ hA₂,eventually_ge_atTop 1] with n hW hT hS hn
  intro r hr room depth level H cap dB b T BP BE hp he
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have mono (γ : ℝ) (hγ : min u (min v z) ≤ γ) : (r:ℝ) ≤ 2^((n:ℝ)^γ) :=
    room.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Real.rpow_le_rpow_of_exponent_le hn' hγ))
  have hH := (hW r hr (mono u (min_le_left ..)) depth level).1
  have hdB := (hT r hr (mono v ((min_le_right ..).trans (min_le_left ..))) depth level).2.1
  let L := (logWidth r n:ℝ)
  let N := (n:ℝ)^(1/10+τ/20)
  have hL : 1 ≤ L := by
    have h := Nat.clog_mono_right 2 (show 2 ≤ 2*n*r by nlinarith)
    change 1 ≤ (logWidth r n:ℝ)
    rw [Shortening.PublicCapacity.public_logWidth n r]
    exact_mod_cast ((by decide : 1 ≤ Nat.clog 2 2).trans h)
  have hN : 1 ≤ N := Real.one_le_rpow hn' (by linarith)
  have hH' : (H:ℝ) ≤ A₁*N*L^4 := hH.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by decide : 3 ≤ 4)) (by positivity))
  have hdB' : (dB:ℝ) ≤ B*N*L^4 := hdB
  have hsum : (1+H+dB:ℝ) ≤ (1+A₁+B)*(N*L^4) := by
    have h₁ : 1 ≤ N*L^4 := one_le_mul_of_one_le_of_one_le hN (one_le_pow₀ hL)
    nlinarith only [hH',hdB',h₁]
  have hA : (A:ℝ) ≤ A₂ := le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)
  have pub : ((C^T*BP:ℕ):ℝ) ≤ A₂*(C:ℝ)^T*b := by
    push_cast
    have hp' : (BP:ℝ) ≤ A*b := by exact_mod_cast hp
    calc
      _ ≤ (C:ℝ)^T*(A₂*b) := mul_le_mul_of_nonneg_left (hp'.trans (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _))) (by positivity)
      _ = _ := by ring
  have mass : ((C^T*BE:ℕ):ℝ) ≤ A₂*(C:ℝ)^T*b*N*L^4 := by
    have he' : (BE:ℝ) ≤ A*b*(1+H+dB) := by exact_mod_cast he
    push_cast
    calc
      _ ≤ (C:ℝ)^T*((A:ℝ)*b*((1+A₁+B)*(N*L^4))) := by gcongr; exact he'.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
      _ = _ := by dsimp [A₂]; ring
  have h := hS r hr (mono z ((min_le_right ..).trans (min_le_right ..))) (C^T*BP) (C^T*BE) pub mass
  refine ⟨h.1,h.2,?_⟩
  have hpow : 0 < C^T := pow_pos (by omega) _
  exact ((Nat.le_mul_of_pos_left BE hpow).trans (Nat.le_mul_of_pos_left _ (by decide : 0<7))).trans h.2

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalEmitterCost
section
/-! # Cost of the terminal deck and routing emitter

The final catalog lookup uses one sparse table and one query per reserved
site. The same frame then supplies all cable, delivery, address and public
control words. The original history is read once by wire selection.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Cover Cover.AddressCircuit Crossing Packing Packing.CellAddressCircuit Packing.RoutingOutputs
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport VPVNP.VerifierNetwork GeometryFrameEncoding


variable {I X Y Move : Type} [Fintype I] [Fintype X] [Fintype Y] [Fintype Move]
    {q d V E C b w L R n J o v reserve : ℕ} (enum : Fin q ≃ I) (number : (I → Deck (d+1)) ≃ Fin C)
    (cf : C ≤ 2^b)

omit [Fintype I] in
/-- Linear-in-rows cubic-in-word-length cost of the finite cover lookup. -/
theorem owner_cost (rows : C+V ≤ R) (hr : 0<R) (word : keyWidth q (d+1) ≤ L)
    (bits : b ≤ L) (logs : Nat.clog 2 R ≤ L) :
    (frame (V:=V) (E:=E) (w:=w) enum number cf Move).size ≤ 1000*R*(L+1)^3 := by
  have h := frame_size (V:=V) (E:=E) (w:=w) enum number cf Move
  have ord := (Nat.clog_mono_right 2 rows).trans logs
  exact h.trans ((Nat.mul_le_mul (padded rows hr) (lookup_poly word bits ord)).trans (by ring_nf; rfl))

omit [Fintype I] in
/-- Both immutable field bits and all dynamic source arrays contribute their
actual gate counts. The three slot-marker arrays and length-only control
fields are included. All remaining packet outputs contribute through rest. -/
theorem emitter_cost (p : Params) (vf : V ≤ 2^w) (host width : Fin n → ℕ)
    (name : ℕ → ℕ → ℕ) (hb : b ≤ w) (old : Fin J → Fin V)
    (aux : Frame ((X ⊕ Fin reserve) ⊕ Y) (Fin V × Fin w)) (read : RouteRows.Pins Move q (d+1) V E w → Y)
    (controls : Fin v → Fin (2^w)) (rest : Frame (Wires Move q d V E w b ⊕ Bool) (Outputs o w))
    (rows : 1+CellAddressCircuit.count V (E+p.slots) ((p.R+1)*p.sites) C + J + ((p.R+1)*p.sites) ≤ R)
    (word : keyWidth q (d+1) ≤ L) (widths : b ≤ L ∧ w ≤ L ∧ Nat.clog 2 R ≤ L) :
    let src := boundFrame enum number cf (Frame.initial (Sum.inr ∘ read)) aux
    let F := TerminalCells.fields (Move:=Move) (q:=q) (d:=d) (E:=E) vf cf host width
    let B := FieldExport.fields F p name
    let em := terminalEmitter B hb old id (withPrivateViews B old (withControls controls rest)) (withSewnFields src)
    em.size ≤ aux.size + rest.size + 16000*R*(L+1)^3 + 4 := by
  intro src F B em
  have base : 1+(((E+p.slots+C)+(V+C))+(((E+p.slots+(E+p.slots))+(p.R+1)*p.sites)+C))+J+(p.R+1)*p.sites ≤ R := rows
  have lookup := owner_cost (V:=V) (E:=E) (w:=w) (Move:=Move) enum number cf
    (show C+V ≤ R by omega) (by omega) word widths.1 widths.2.2
  have source := boundFrame_size enum number cf
    (Frame.initial (Sum.inr ∘ read) : Frame ((X ⊕ Fin reserve) ⊕ Y) _) aux
  have total := sewn_export_size p F src name hb old (withControls controls rest) rows
    ⟨widths.2.1,widths.1,widths.2.1,widths.2.2⟩
  simp only [Frame.initial_size,Nat.zero_add] at source
  simp only [terminalEmitter,Frame.subst_size,Frame.select_size,em]
  simp only [Frame.subst_size,withControls_size] at total
  change (withSewnFields src).size+(full B hb old id (withPrivateViews B old (withControls controls rest))).size ≤
    src.size+2+rest.size+15000*R*(L+1)^3 at total
  change src.size ≤ aux.size+_+2 at source
  have both : 1000*R*(L+1)^3+15000*R*(L+1)^3 = 16000*R*(L+1)^3 := by ring
  omega

/-- The actual interpreter output-word count includes the cable triples,
placement pairs, private-size views, immutable controls, and remaining
packet words. Its routing contribution is bounded by the same rectangle. -/
theorem output_count {s m n C J A v o R : ℕ}
    (rows : 1+CellAddressCircuit.count s m n C+J+A ≤ R) :
    3*m+(RoutingOutputs.count m C J A+((C+(J+C))+(v+o))) ≤ 3*R+v+o := by
  unfold CellAddressCircuit.count at rows
  unfold RoutingOutputs.count
  omega

/-- The actual quaternion-word key and both pointer widths are polylogarithmic
in the selected team parameters, even when most reserved site rows are vacant. -/
theorem sorting_width (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] {r n R d : ℕ} (hr : 1≤r) (hn : 1≤n)
    (tiles : Fintype.card (I → Deck (d+1)) ≤ R) (space : R ≤ r*n) :
    let H := TeamScales.logWidth r n
    let K := (360*Fintype.card I+60)*H
    keyWidth (Fintype.card I) (d+1) ≤ K ∧ 60*H ≤ K ∧ Nat.clog 2 R ≤ K := by
  classical
  intro H K
  have budget : Nat.clog 2 R ≤ H := by
    change Nat.clog 2 R ≤ TeamScales.logWidth r n
    rw [Shortening.PublicCapacity.public_logWidth]
    exact Nat.clog_mono_right 2 (space.trans (by nlinarith only [Nat.zero_le (r*n)]))
  have hH : 1≤H := by
    change 1 ≤ TeamScales.logWidth r n
    rw [Shortening.PublicCapacity.public_logWidth]
    exact (by decide : 1≤Nat.clog 2 2).trans (Nat.clog_mono_right 2 (by nlinarith [Nat.mul_le_mul hr hn]))
  have hdepth := Shortening.PublicPopulation.depth_le_clog_tiles I (d+1)
  have hsort := (Nat.clog_mono_right 2 tiles).trans budget
  have hd : d+2 ≤ 4*H := by omega
  have hkey := Nat.mul_le_mul_left (90*Fintype.card I) hd
  have eq : keyWidth (Fintype.card I) (d+1) = 90*Fintype.card I*(d+2) := by
    dsimp [keyWidth,Cover.AddressCircuit.width]; ring
  have base : 60*H ≤ K := Nat.mul_le_mul_right _ (Nat.le_add_left ..)
  have tail : H ≤ 60*H := Nat.le_mul_of_pos_left H (by decide)
  refine ⟨?_,base,budget.trans (tail.trans base)⟩
  rw [eq]
  exact hkey.trans (by dsimp only [K]; rw [Nat.add_mul]; nlinarith only [Nat.zero_le H])

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalPacketCost
section
/-! # One Boolean emitter for routing and the ordered sparse cell packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Cover Cover.AddressCircuit Crossing Packing Packing.CellAddressCircuit Packing.RoutingOutputs
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport VPVNP.VerifierNetwork GeometryFrameEncoding
open CellPacketGeometry CellPacketGeometry.LiveWords

variable {I X Y Move EPin IPin Orig HistoryPins : Type} [Fintype HistoryPins] [Fintype I] [Fintype X] [Fintype Y] [Fintype Move]
  [Fintype EPin] [Fintype IPin] {q d V E C PC b w L R n J v reserve s k a : ℕ}
  (enum : Fin q ≃ I) (number : (I → Deck (d+1)) ≃ Fin C) (cf : C ≤ 2^b)
  (p : Params) (vf : V ≤ 2^w) (host width : Fin n → ℕ)
  (name : ℕ → ℕ → ℕ) (hb : b ≤ w) (old : Fin J → Fin V)
  (aux : Frame ((X ⊕ Fin reserve) ⊕ Y) (Fin V × Fin w)) (read : RouteRows.Pins Move q (d+1) V E w → Y)
  (controls : Fin v → Fin (2^w)) (keep : Frame ((X ⊕ Fin reserve) ⊕ Y) HistoryPins)
  (T : Template EPin IPin Orig s PC)
  (up : Frame ((Wires Move q d V E w b ⊕ Bool) ⊕ HistoryPins) (Base s k w EPin IPin))
  (anchors : Frame ((Wires Move q d V E w b ⊕ Bool) ⊕ HistoryPins) (Fin s × Fin a)) (baseOwner : Fin s → Fin PC)
  (pin : Orig → T.Fields) (pad : s < 2^a) (dest H : ℕ)

local notation "rest" => T.orderedFrame up anchors baseOwner pin pad dest H
local notation "packetWords" => Total T.publicDepth T.chunkDepth
local notation "sites" => (p.R+1)*p.sites
local notation "cables" => E+p.slots
local notation "words" => cables*3+(RoutingOutputs.count cables C J sites+((C+(J+C))+(v+packetWords)))
local notation "src" => boundFrame enum number cf (Frame.initial (Sum.inr ∘ read)) aux
local notation "F" => TerminalCells.fields (Move:=Move) (q:=q) (d:=d) (E:=E) vf cf host width
local notation "B" => FieldExport.fields F p name

omit [Fintype I] in
/-- Actual retained-emitter cost for any joint packet program. In particular
the packet may share a single evaluation of its historical and final-row
feeds. Its gate count and output arity appear once each. -/
theorem retainedPacket_bits {o : ℕ} (packet : Frame ((Wires Move q d V E w b ⊕ Bool) ⊕ HistoryPins) (Outputs o w))
    (rows : 1+CellAddressCircuit.count V cables sites C+J+sites ≤ R)
    (key : keyWidth q (d+1) ≤ L) (widths : b ≤ L ∧ w ≤ L ∧ Nat.clog 2 R ≤ L) :
    let output := cables*3+(RoutingOutputs.count cables C J sites+((C+(J+C))+(v+o)))
    let emitted := Retained.emitter B hb old id (Retained.privateControls B old controls packet) (withSewnFields src) keep
    emitted.size+output*w ≤ aux.size+keep.size+packet.size+16000*R*(L+1)^3+4+(3*R+v+o)*w := by
  intro output emitted
  let view := packet.subst (Frame.initial (Sum.elim id (fun _ : HistoryPins => Sum.inr false)))
  let common := terminalEmitter B hb old id (withPrivateViews B old (withControls controls view)) (withSewnFields src)
  have shares : emitted.size = keep.size+common.size := by
    dsimp only [emitted]
    rw [Retained.emitter_size,Retained.privateControls_size]
    simp [common,terminalEmitter,RoutingOutputs.full,withPrivateViews,withControls_size,view]
    omega
  have size : view.size = packet.size := by simp [view]
  have legacy := emitter_cost (Move:=Move) enum number cf p vf host width name hb old aux read controls view rows key widths
  change common.size ≤ aux.size+view.size+16000*R*(L+1)^3+4 at legacy
  have arity : output ≤ 3*R+v+o := by
    simpa only [output,Nat.mul_comm 3 cables] using (output_count (v:=v) (o:=o) rows)
  have wordCost := Nat.mul_le_mul_right w arity
  omega

/-- The genuine pre-lowering Boolean emitter. The real cumulative history pins and the current terminal
field bus are both computed from the same public input. The packet gate DAG is joined to the real routing,
private-view and control words in the same native output table. -/
noncomputable def packetEmitter : Frame ((X ⊕ Fin reserve) ⊕ Y) (Fin words × Fin w) :=
  Retained.emitter B hb old id (Retained.privateControls B old controls rest) (withSewnFields src) keep

local notation "em" => packetEmitter enum number cf p vf host width name hb old aux read controls keep T
  up anchors baseOwner pin pad dest H

omit [Fintype I] in
/-- Gate and output-bit count of the single actual emitter. Its public-volume
term charges the sparse source words before padding and their expression nodes. -/
theorem packetEmitter_size
    (rows : 1+CellAddressCircuit.count V cables sites C+J+sites ≤ R)
    (key : keyWidth q (d+1) ≤ L) (widths : b ≤ L ∧ w ≤ L ∧ Nat.clog 2 R ≤ L)
    (wk : k≤L) (wa : a≤L) (wp : T.publicDepth≤L) (wd : T.chunkDepth≤L)
    (wb : T.recordDepth≤L) (wh : Nat.clog 2 (s+PC) ≤ L) :
    (em).size+words*w ≤ aux.size+keep.size+up.size+anchors.size+
      (20000*R+250050*T.publicVolume+v)*(L+1)^3 := by
  have route := retainedPacket_bits enum number cf p vf host width name hb old aux read controls keep rest rows key widths
  have packet := T.orderedFrame_cubic up anchors baseOwner pin pad dest H L wk widths.2.1 wa wp wd wb wh
  have ones : 1 ≤ (L+1)^3 := Nat.succ_le_of_lt (pow_pos (by omega) _)
  have hw : w ≤ (L+1)^3 := widths.2.1.trans (by nlinarith [Nat.zero_le (L^2),Nat.zero_le (L^3)])
  have num : (3*R+v+packetWords)*w ≤ (3*R+v+20*T.publicVolume)*(L+1)^3 :=
    Nat.mul_le_mul (Nat.add_le_add_left T.output_linear _) hw
  change (em).size+words*w ≤ aux.size+keep.size+(rest).size+16000*R*(L+1)^3+4+(3*R+v+packetWords)*w at route
  have add : 4 ≤ 4*R*(L+1)^3 := by
    have hr : 1 ≤ R := by omega
    calc
      4 = 4*1*1 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hr) ones
  calc
    _ ≤ aux.size+keep.size+up.size+anchors.size+250000*T.publicVolume*(L+1)^3+
        16000*R*(L+1)^3+4+(3*R+v+20*T.publicVolume)*(L+1)^3 := by omega
    _ ≤ _ := by
      simp only [Nat.add_mul,Nat.mul_assoc] at add ⊢
      omega

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnFragmentMaximal
section
/-! # Public sparse circuit for the maximal exterior sewing intervals

Starting with unordered physical fragments, the circuit removes empty rows,
sorts by site and old start, combines every continuing translation or zero
clamp, and canonicalizes the absent-source word. All fields of a maximal row
are carried in its first physical slot in the sorted order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open VPVNP.VerifierNetwork

variable {n w old next : ℕ}

/-- Complete sparse maximal-run compiler, including physical sorting and clamp formatting. -/
noncomputable def maximal (n w : ℕ) : Frame (Pin n w) (Pin n w) :=
  ((canonical n w).subst (scan (pair w) n)).subst (sortedFrame n w)

/-- The raw gate count is linear in the number of physical fragment slots and cubic
in the public word width plus the logarithm of the sparse rectangle. -/
theorem maximal_size (n w : ℕ) : (maximal n w).size ≤
    3000*(n+1)*(w + Nat.clog 2 n + 1)^3 := by
  let W := w + Nat.clog 2 n + 1
  have pos : 1 ≤ W := by dsimp [W]; omega
  have hw : w+1 ≤ W := by dsimp [W]; omega
  have hlog : Nat.clog 2 n ≤ W := by dsimp [W]; omega
  have q : W^2 ≤ W^3 := Nat.pow_le_pow_right pos (by decide)
  have l : W ≤ W^3 := by simpa using Nat.pow_le_pow_right pos (by decide : 1≤3)
  have a : n*(2+4*w)*(30*w+6) ≤ 120*(n+1)*W^3 := by
    have row : 2+4*w ≤ 4*W := by omega
    have flag : 30*w+6 ≤ 30*W := by omega
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ _) row) flag).trans
      ((by ring : (n+1)*(4*W)*(30*W) = 120*(n+1)*W^2).trans_le (Nat.mul_le_mul_left _ q))
  have b : 2*(n+1)*(6*w+4)*2 ≤ 24*(n+1)*W^3 := by
    have row : 6*w+4 ≤ 6*W := by omega
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (2*(n+1)) row)).trans
      ((by ring : 2*(n+1)*(6*W)*2 = 24*(n+1)*W).trans_le (Nat.mul_le_mul_left _ l))
  have c : (Nat.clog 2 n)^2 * (2*(n+1)*(24*(6*w+4)+1)) ≤ 290*(n+1)*W^3 := by
    have row : 24*(6*w+4)+1 ≤ 145*W := by omega
    exact (Nat.mul_le_mul (Nat.pow_le_pow_left hlog 2) (Nat.mul_le_mul_left _ row)).trans_eq (by ring)
  have d : n*(pair w).size ≤ 2000*(n+1)*W^3 := by
    exact (Nat.mul_le_mul (Nat.le_succ _) ((pair_size_quadratic w).trans (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left hw 2).trans q)))).trans_eq (by simp only [Nat.succ_eq_add_one]; ring)
  have f : n*(2+4*w)*3 ≤ 12*(n+1)*W^3 := by
    have row : 2+4*w ≤ 4*W := by omega
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_succ _) row)).trans
      ((by ring : (n+1)*(4*W)*3 = 12*(n+1)*W).trans_le (Nat.mul_le_mul_left _ l))
  unfold maximal
  rw [Frame.subst_size,Frame.subst_size]
  apply (Nat.add_le_add (sortedFrame_size n w) (Nat.add_le_add (scan_size _ n) canonical_size)).trans
  change _ ≤ 3000*(n+1)*W^3
  calc _ ≤ 120*(n+1)*W^3 + 24*(n+1)*W^3 + 290*(n+1)*W^3 + (2000*(n+1)*W^3 + 12*(n+1)*W^3) :=
             Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a b) c) (Nat.add_le_add d f)
       _ ≤ _ := by rw [show 3000*(n+1)*W^3 = 3000*((n+1)*W^3) by ring]; simp only [Nat.mul_assoc]; omega

/-- A clamped row has a zero source word on its actual public output wires. -/
theorem maximal_clamp (x : Pin n w → Bool) (i : Fin n) (off : (maximal n w).eval x (i,.inl true)=false) :
    word (fun j => (maximal n w).eval x (i,j)) 3 = 0 := by
  simp only [maximal,Frame.subst_eval] at off ⊢
  exact canonical_clamp _ i off

/-- The physical output has exactly the sparse, chronologically coalesced list. -/
theorem maximal_list (x : Pin n w → Bool) (fit : ∀ a ∈ list x, 0 < a.run.width → a.Fits w) :
    list ((maximal n w).eval x) = coalesce (list ((sortedFrame n w).eval x)) := by
  let y := (sortedFrame n w).eval x
  have correct := sortedFrame_values x
  have compact : Compact y := fun i j hij live => (correct.compact i).mpr (Nat.lt_of_le_of_lt hij ((correct.compact j).mp live))
  have hfit (a) (ha : a ∈ list y) := List.mem_filter.mp (correct.perm.subset ha)
  have allFit (a) (ha : a ∈ list y) := fit a (hfit a ha).1 (of_decide_eq_true (hfit a ha).2)
  have output : (maximal n w).eval x = (canonical n w).eval ((scan (pair w) n).eval y) := by
    funext i
    simp [maximal,Frame.subst_eval,y]
  rw [output,canonical_list]
  exact (scan_state _ (pair_spec w) n y compact allFit).1

/-- Each actual site sees precisely its mathematical maximal partial translations.
The raw rectangle may interleave arbitrary owners, and empty fragments are ignored. -/
theorem maximal_siteRuns (x : Pin n w → Bool) (fit : ∀ a ∈ list x, 0 < a.run.width → a.Fits w)
    (v : ℕ) (read : Fin old → Option (Fin next)) (roster : List Interval)
    (rows : (siteRuns v (list x)).Perm roster) (tiles : Partition old 0 roster)
    (good : ∀ p ∈ roster, Good read p) :
    siteRuns v (list ((maximal n w).eval x)) = intervals read := by
  rw [maximal_list x fit]
  exact (sortedFrame_values x).coalesced_siteRuns v read roster rows tiles good

/-- The true input may be supplied solely as an unordered, uniquely covering physical
roster. No predecessor bit is an input pin to the coalescing circuit. -/
theorem maximal_siteRuns_of_cover (x : Pin n w → Bool) (fit : ∀ a ∈ list x, 0 < a.run.width → a.Fits w)
    (v : ℕ) (read : Fin old → Option (Fin next)) (cover : Covers (siteRuns v (list x)) read)
    (one : UniqueCover old (siteRuns v (list x))) :
    siteRuns v (list ((maximal n w).eval x)) = intervals read := by
  rw [maximal_list x fit]
  exact (sortedFrame_values x).coalesced_siteRuns_of_cover v read cover.oldFit one
    (fun p hp j hj k hk => cover.agrees p hp j hj k hk)

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnFragmentOwnerBounds
section
/-! # Attained owners and exclusive address bounds of the sparse sewing stream

Every enabled raw fragment is read from its site's partial map. Sorting drops empty
fragments. A merge carries the left owner and the exclusive endpoints of its continuing
right fragment, so every emitted interval has a real site and both ends fit the word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment



variable {V : Type*} {w n : ℕ}

/-- The enable flag identifies an actual member of the decoded chronological list. -/
theorem active_mem {x : Pin n w → Bool} {i : Fin n} (live : active x i = true) : parse x i ∈ list x := by
  apply List.mem_filterMap.mpr
  exact ⟨i,List.mem_finRange i,by simp [live]⟩

/-- A fragment in the global array occurs at its owner without changing any interval fields. -/
theorem mem_at_owner {L : List Parsed} {a : Parsed} (ha : a ∈ L) {v : ℕ} (owner : a.site=v) :
    a.run ∈ siteRuns v L := by
  apply List.mem_filterMap.mpr
  exact ⟨a,ha,by simp [owner]⟩

/-- Each merged owner was already present in the original stream. The selected witness is
an actual input occurrence; the merged interval itself may be wider than that occurrence. -/
theorem coalesce_owner {L : List Parsed} {r : Parsed} (hr : r ∈ coalesce L) :
    ∃ a ∈ L, a.site = r.site := by
  have mem := (coalesce_sites L).subset (List.mem_map.mpr ⟨r,hr,rfl⟩)
  exact List.mem_map.mp mem

/-- The two exclusive addresses used by the comparison circuit fit whenever this true
owner's old and new incidence extents fit the word. This also applies to zero-width rows. -/
theorem fits_at_owner {L : List Parsed} {a : Parsed} (ha : a ∈ L) {key old next : ℕ}
    (owner : a.site = key) {read : Fin old → Option (Fin next)}
    (cover : Covers (siteRuns key L) read) (oldRoom : old < 2^w) (newRoom : next < 2^w) : a.Fits w := by
  have mem := mem_at_owner ha owner
  exact ⟨(cover.oldFit _ mem).trans_lt oldRoom,fun j hj => (cover.newFit _ mem j hj).trans_lt newRoom⟩

variable (key : V → ℕ) (old next : V → ℕ) (read : ∀ v, Fin (old v) → Option (Fin (next v)))

/-- Pointwise fit for all enabled raw occurrences, extracted from the true per-site covers. -/
theorem raw_fits {L : List Parsed} (owned : ∀ a ∈ L, ∃ v, a.site=key v)
    (cover : ∀ v, Covers (siteRuns (key v) L) (read v))
    (oldRoom : ∀ v, old v < 2^w) (newRoom : ∀ v, next v < 2^w) :
    ∀ a ∈ L, a.Fits w := by
  intro a ha
  obtain ⟨v,hv⟩ := owned a ha
  exact fits_at_owner ha hv (cover v) (oldRoom v) (newRoom v)

/-- The actual sorter exposes a positive input witness for every coalesced owner's word,
and the exclusive ends of its merged interval fit the public word width. Only the retained
positive raw fragments need valid owner keys and bounds. -/
theorem Sorted.coalesced_owner_fits {x y : Pin n w → Bool} (h : Sorted x y)
    (owned : ∀ a ∈ list x, 0 < a.run.width → ∃ v, a.site=key v)
    (fit : ∀ a ∈ list x, 0 < a.run.width → a.Fits w) {r : Parsed} (hr : r ∈ coalesce (list y)) :
    (∃ a ∈ list x, 0<a.run.width ∧ a.site=r.site) ∧ (∃ v, r.site=key v) ∧ r.Fits w := by
  have real {a : Parsed} (ha : a ∈ list y) : a ∈ list x ∧ 0 < a.run.width := by
    obtain ⟨mem,on⟩ := List.mem_filter.mp (h.perm.subset ha)
    exact ⟨mem,of_decide_eq_true on⟩
  obtain ⟨a,ha,site⟩ := coalesce_owner hr
  have src := real ha
  obtain ⟨v,hv⟩ := owned a src.1 src.2
  exact ⟨⟨a,src.1,src.2,site⟩,⟨v,site.symm.trans hv⟩,coalesce_fits (fun p hp => fit p (real hp).1 (real hp).2) r hr⟩

/-- A sorted stream produced from complete physical covers needs no separate arithmetic
or owner assumptions on its coalesced output. -/
theorem Sorted.covered_owner_fits {x y : Pin n w → Bool} (h : Sorted x y)
    (owned : ∀ a ∈ list x, ∃ v, a.site=key v)
    (cover : ∀ v, Covers (siteRuns (key v) (list x)) (read v))
    (oldRoom : ∀ v, old v < 2^w) (newRoom : ∀ v, next v < 2^w) {r : Parsed}
    (hr : r ∈ coalesce (list y)) : (∃ v, r.site=key v) ∧ r.Fits w :=
  (h.coalesced_owner_fits key (fun a ha _ => owned a ha)
    (fun a ha _ => raw_fits key old next read owned cover oldRoom newRoom a ha) hr).2

/-- Every enabled row of the actual sort/merge frame is owned by a genuine site and
contains two valid exclusive addresses. This is the owner condition consumed by the
frozen-tape image at the sewn state. -/
theorem maximal_active_owner_fits (x : Pin n w → Bool)
    (owned : ∀ a ∈ list x, ∃ v, a.site=key v)
    (cover : ∀ v, Covers (siteRuns (key v) (list x)) (read v))
    (oldRoom : ∀ v, old v < 2^w) (newRoom : ∀ v, next v < 2^w) (i : Fin n)
    (live : active ((maximal n w).eval x) i = true) :
    let r := parse ((maximal n w).eval x) i
    (∃ v, r.site=key v) ∧ r.Fits w := by
  intro r
  have fit := raw_fits key old next read owned cover oldRoom newRoom
  have member : r ∈ list ((maximal n w).eval x) := active_mem live
  rw [maximal_list x (fun a ha _ => fit a ha)] at member
  exact (sortedFrame_values x).covered_owner_fits key old next read owned cover oldRoom newRoom member

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI
end
end
end
