module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Grouped.G001
public import OAI.Grouped.G012
public import OAI.Grouped.G025
public import OAI.Grouped.G008
public import OAI.Grouped.G004
public import OAI.Grouped.G013
public import OAI.Compact.P025
public import OAI.Grouped.G017
public import OAI.Grouped.G030

@[expose] public section

-- CLEAN MODULE OAI.Compact.P080
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedBandCircuit
section


/-! # Emitting the boundaries of every direction band

For each bin the common width of its inverse seed determines the right end of a prefix.
The two adjacent residual cuts and the final tail are computed without iterating over any
cable bits. All output rows share the DAG supplying the bin directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PoolCircuit

open Word Shortening.SeedIntervals VPVNP.VerifierNetwork ParseBatchSort
open scoped Classical

def endpointExpr (D : ℕ) (b : Band D) (right : Bool) : WidthExpr (LocalWord D) :=
  let pool := Sum.inl 1
  match b, right with
  | none, false => scaleExpr pool D
  | none, true => .field (.inl 0)
  | some (i,true), false => scaleExpr pool i.val
  | some (i,false), true => scaleExpr pool (i.val+1)
  | some (i,_), _ => .binary .add (scaleExpr pool i.val) (.field (.inr i))

/-- Choose the left or right endpoint of the allocator's actual cut interval. -/
def bandEnd {D : ℕ} (c pool : ℕ) (take : Fin D → ℕ) (b : Band D) (right : Bool) : ℕ :=
  if right then (bandCuts c pool take b).2 else (bandCuts c pool take b).1

private theorem endpoint_eval {D : ℕ} (x : LocalWord D → ℕ) (b : Band D) (r : Bool) :
    (endpointExpr D b r).eval x = bandEnd (x (.inl 0)) (x (.inl 1)) (fun i => x (.inr i)) b r := by
  rcases b with _ | ⟨i,t⟩
  · cases r <;> simp [endpointExpr,bandEnd,bandCuts,WidthExpr.eval,scale_eval]
  · cases t <;> cases r <;> simp [endpointExpr,bandEnd,bandCuts,WidthExpr.eval,Op.apply,scale_eval]

private theorem endpoint_fits {D w : ℕ} (x : LocalWord D → ℕ)
    (h : ∀ j, x j < 2^w) (hd : D * x (.inl 1) ≤ x (.inl 0))
    (ht : ∀ i, x (.inr i) ≤ x (.inl 1)) (b : Band D) (r : Bool) :
    (endpointExpr D b r).Fits w x := by
  let pool := x (.inl 1)
  have hscale (k : ℕ) (hk : k ≤ D) : (scaleExpr (.inl 1) k).Fits w x :=
    scale_fits w _ _ _ (h _) ((Nat.mul_le_mul_right pool hk).trans_lt (hd.trans_lt (h _)))
  rcases b with _ | ⟨i,t⟩
  · cases r
    · exact hscale D le_rfl
    · exact h _
  · have hadd : (.binary .add (scaleExpr (.inl 1) i.val) (.field (.inr i)) :
        WidthExpr (LocalWord D)).Fits w x := by
      refine ⟨hscale i.val i.isLt.le,h _,?_⟩
      simp only [Op.apply,WidthExpr.eval,scale_eval]
      calc
        i.val * pool + x (.inr i) ≤ i.val * pool + pool := Nat.add_le_add_left (ht i) _
        _ = (i.val+1) * pool := (Nat.succ_mul _ _).symm
        _ ≤ D * pool := Nat.mul_le_mul_right _ i.isLt
        _ < _ := hd.trans_lt (h _)
    cases t <;> cases r
    · exact hadd
    · exact hscale _ i.isLt
    · exact hscale _ i.isLt.le
    · exact hadd

/-- Total number of arithmetic operations across the fixed one-bin cuts. -/
def endpointNodes (D : ℕ) : ℕ :=
  ∑ i : Band D × Bool, (endpointExpr D i.1 i.2).nodes

/-- Emit both endpoints for every band of every bin. The gate cost scales linearly with
the number of bins; the geometric dimension occurs only in the fixed multiplier. -/
theorem endpoints_frame {A σ : Type*} [Fintype A] [Fintype σ] (D w : ℕ)
    (directory : Frame σ (A × LocalWord D × Fin w)) :
    ∃ f : Frame σ (A × Band D × Bool × Fin w),
      f.size ≤ directory.size + 1 + Fintype.card A * (endpointNodes D * (100*(w+1)^2)) ∧
      ∀ (x : σ → Bool) (a : A),
        let fields := fun i => value (fun j => directory.eval x (a,i,j))
        D * fields (.inl 1) ≤ fields (.inl 0) →
        (∀ d, fields (.inr d) ≤ fields (.inl 1)) →
        ∀ b r, value (fun j => f.eval x (a,b,r,j)) =
          bandEnd (fields (.inl 0)) (fields (.inl 1)) (fun i => fields (.inr i)) b r := by
  let row (i : A × (Band D × Bool)) :=
    ((endpointExpr D i.2.1 i.2.2).frame w).subst (Frame.initial (fun p => (i.1,p)))
  obtain ⟨joint,hj,he⟩ := Crossing.exists_parallelFrames row
  let names (z : A × Band D × Bool × Fin w) : Σ _ : A × (Band D × Bool), Fin w :=
    ⟨(z.1,z.2.1,z.2.2.1),z.2.2.2⟩
  refine ⟨(joint.select names).subst directory, ?_, ?_⟩
  · have hsum : (∑ i, (row i).size) ≤ Fintype.card A * (endpointNodes D * (100*(w+1)^2)) := by
      simp only [row, Frame.subst_size, Frame.initial_size,zero_add]
      calc
        _ ≤ ∑ i : A × (Band D × Bool), (endpointExpr D i.2.1 i.2.2).nodes * (100*(w+1)^2) :=
          Finset.sum_le_sum (fun i _ => (endpointExpr D i.2.1 i.2.2).frame_size w)
        _ = _ := by
          rw [Fintype.sum_prod_type]
          simp only [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,endpointNodes,mul_assoc,Nat.cast_id]
    rw [Frame.subst_size,Frame.select_size]
    omega
  · intro x a fields hd ht b r
    let z := fun i : LocalWord D × Fin w => directory.eval x (a,i)
    have hz : (fun j => (joint.select names).eval (directory.eval x) (a,b,r,j)) =
        ((endpointExpr D b r).frame w).eval z := by
      funext j
      simp only [Frame.select_eval, names,he,row,Frame.subst_eval]
      congr 1
      funext i
      simp [z]
    have hv : (fun j => ((joint.select names).subst directory).eval x (a,b,r,j)) =
        ((endpointExpr D b r).frame w).eval z := by
      simpa only [Frame.subst_eval] using hz
    rw [hv, (endpointExpr D b r).frame_value w z (endpoint_fits fields (fun i => value_lt _) hd ht b r),
      endpoint_eval]

end Packing.PoolCircuit

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.ShortenPublicMovedBin
section


/-!
# Reading the actual sampled bin from a cable's source tile

A prepared segment type fixes its midpoint tangent frame relative to the
tile of its source endpoint. Its dynamic source tile and the common pack
translation suffice to recover the canonical moved midpoint tile and the
bin of the prepared chart. The emitted frame uses finite tables and deck
arithmetic, with the matrices and the factor permutation fixed by the pack
motion.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicMovedBin

open Cover Cover.Frame Cover.AddressCircuit Hecke Epoch Crossing PackMotions Framed
open scoped Classical

variable {q D n : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
variable (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)

/-- Integral representative of the source endpoint's tile, using the joint
lift of the relative segment in each factor. -/
noncomputable def sourceTile (t : B.types) (b : Cube D → gamma 1) (i : Cube D) : gamma 1 :=
  b i * (Catalog.toTile t.val.ends.1 i)⁻¹

/-- At every positive cover depth the source tile is the canonical address
of the projected source point, including tie-resolved boundaries. -/
theorem sourceTile_address (t : B.types) (b : Cube D → gamma 1)
    (l : ℕ) (hl : 0 < l) (i : Cube D) :
    addressAt l hl ((productProjection l (translatePoint b t.val.ends.1)) i) =
      (sourceTile B t b i : Deck l) := by
  cases l with
  | zero => omega
  | succ l =>
    change ((toBaseTile (gammaSL 1 (b i) • t.val.ends.1 i))⁻¹ : Deck (l+1)) = _
    rw [toBaseTile_smul, QuotientGroup.mk_mul, _root_.mul_inv_rev, QuotientGroup.mk_inv, inv_inv]
    rfl

private noncomputable def anchoredFrame (t : B.types) (j : Cube D) : SL :=
  gammaSL 1 (Catalog.toTile t.val.ends.1 j) * frameOfTangent (t.val.center j) (t.val.direction j)

private theorem source_frame (t : B.types) (b : Cube D → gamma 1) (p : Equiv.Perm (Cube D))
    (i : Cube D) :
    gammaSL 1 (sourceTile B t b (p i)) * anchoredFrame B t (p i) = sourceFrame t.val b p i := by
  simp [sourceTile, anchoredFrame, sourceFrame, mul_assoc]

/-- The deck name and relative bin of the exact whole-pack sample for this
oriented segment, prior to serialization into bits. -/
noncomputable def sampleBin {l : ℕ} (t : B.types) (b : Cube D → gamma 1)
    (p : Equiv.Perm (Cube D)) (word : ProductSample (lattice 1) elliptic (Cube D) n)
    (shift : Cube D → Deck l) : (Cube D → Deck l) × B.Bin :=
  (shiftedAddress shift (movedCarry t.val b p word), ⟨t, (B.chart t).code (configuration t.val b p word)⟩)

/-- Canonical tile bits and the one-hot relative bin of a sampled active edge. -/
noncomputable def binWires {l : ℕ} (a : (Cube D → Deck l) × B.Bin) :
    ProductSlots q l ⊕ B.Bin → Bool :=
  Sum.elim (productWires l (a.1 ∘ enum)) (fun u => decide (u=a.2))

private noncomputable def relativeBin (t : B.types) (p : Equiv.Perm (Cube D))
    (u : Fin q → SL) : B.Bin :=
  let z (i : Cube D) := frameCoordinates (u (enum.symm i))
  ⟨t, (B.chart t).code (WithLp.toLp 2 (fun i => (z i).1),
    fromAngles (speed t.val) p (fun i => (z i).2 ^ 2))⟩

/-- One circuit computes the exact moved midpoint tile and relative chart
bin for all segment types, source lifts, and common posttranslations. -/
theorem movedBin_frames (p : Equiv.Perm (Cube D))
    (word : ProductSample (lattice 1) elliptic (Cube D) n) :
    ∃ C k : ℕ, ∀ d : ℕ, 1 ≤ d →
      ∃ f : VPVNP.VerifierNetwork.Frame
        (↥B.types ⊕ (ProductSlots q (d+2*n) ⊕ ProductSlots q (d+2*n+2*n)))
        (ProductSlots q (d+2*n) ⊕ B.Bin), f.size ≤ C*(d+1)^k ∧
        ∀ (t : B.types) (b : Cube D → gamma 1) (shift : Cube D → Deck (d+2*n)),
          f.eval (rowInput t (shift ∘ enum)
            (fun j => (sourceTile B t b (enum j) : Deck (d+2*n+2*n)))) =
          binWires B enum (sampleBin B t b p word shift) := by
  let g (j : Fin q) := wordMatrix word (enum j)
  let perm := (enum.trans p).trans enum.symm
  let rel (t : B.types) (j : Fin q) := anchoredFrame B t (enum j)
  let code (t : B.types) (u : Fin q → SL) (i : B.Bin) := decide (i = relativeBin B enum t p u)
  obtain ⟨C,k,all⟩ := geometricPackRow_frames (T := ↥B.types) (I := B.Bin) (g := g)
    (fun j => wordMatrix_clears word (enum j))
  refine ⟨C,k,fun d hd => ?_⟩
  obtain ⟨f,hs,he⟩ := all d hd perm rel code
  refine ⟨f, hs, fun t b shift => ?_⟩
  let move (j : Fin q) := gammaSL 1 (shift (enum j)).out *
    (g j * (gammaSL 1 (sourceTile B t b (enum (perm j))) * rel t (perm j)))
  have motion (j) : move j = gammaSL 1 (shift (enum j)).out *
      (wordMatrix word (enum j) * sourceFrame t.val b p (enum j)) := by
    simp only [move, rel, perm, Equiv.trans_apply, Equiv.apply_symm_apply, source_frame, g]
  have tiles (j) : (frameCarry (move j) : Deck (d+2*n)) = (sampleBin B t b p word shift).1 (enum j) := by
    rw [motion, frameCarry_translate, QuotientGroup.mk_mul, QuotientGroup.out_eq']
    rfl
  have frames (i : Cube D) : relativeFrame (move (enum.symm i)) =
      relativeFrame (wordMatrix word i * sourceFrame t.val b p i) := by
    rw [motion, relativeFrame_translate, Equiv.apply_symm_apply]
  have bin : relativeBin B enum t p (fun i => relativeFrame (move i)) = (sampleBin B t b p word shift).2 := by
    dsimp only [relativeBin, sampleBin]
    simp only [frames]
    rfl
  have hactual := he t (fun j => (shift (enum j)).out) (fun j => sourceTile B t b (enum j))
  simp only [QuotientGroup.out_eq'] at hactual
  rw [show shift ∘ enum = (fun j => shift (enum j)) from rfl, hactual]
  funext o
  cases o with
  | inl j =>
    change deckWires _ (frameCarry (move j.1) : Deck _) j.2 = _
    rw [tiles]
    rfl
  | inr i =>
    change decide (i = relativeBin B enum t p (fun j => relativeFrame (move j))) =
      decide (i = (sampleBin B t b p word shift).2)
    rw [bin]

/-- For an active physical cable the chart bin and midpoint tile computed
from its prepared type and lift are exactly the geometric sample tag. -/
theorem sampleBin_eq_tag {copies depth : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
    (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
    (kind : Active input active → B.types) (lift : Active input active → Cube D → gamma 1)
    (w : Active input active) (s : PackSample (lattice 1) elliptic (Cube D) depth n) :
    B.tag (d := depth) input active kind lift w.1 s w.2.val =
      some (sampleBin B (kind w) (lift w) s.1 s.2.1 s.2.2) := by
  simp only [PreparedBins.tag, sampledBin, dite_eq_left w.2.property]
  rfl

/-- The public tile address of an actual source site is the deck reduction
of the prepared segment's source lift. -/
theorem label_source_address {copies l : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
    (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) l)
    (L : PreparedBins.Labels B input active sites) (w : Active input active) (hl : 0 < l) :
    (fun j => addressAt l hl ((sites w.1 ((input w.1).layout.src w.2.val)) (enum j))) =
      (fun j => (sourceTile B (L.kind w) (L.lift w) (enum j) : Deck l)) := by
  rw [← L.src w]
  exact funext (fun j => sourceTile_address B (L.kind w) (L.lift w) l hl (enum j))

/-- At a physical old cable row, the source address comes directly from
the placed source site. The resulting output bits encode precisely the
actual sampled tag for that edge. -/
theorem activeMovedBin_frames (p : Equiv.Perm (Cube D))
    (word : ProductSample (lattice 1) elliptic (Cube D) n) :
    ∃ C k : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d),
      ∃ f : VPVNP.VerifierNetwork.Frame
        (↥B.types ⊕ (ProductSlots q (d+2*n) ⊕ ProductSlots q (d+2*n+2*n)))
        (ProductSlots q (d+2*n) ⊕ B.Bin), f.size ≤ C*(d+1)^k ∧
        ∀ {copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
          (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
          (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
          (L : PreparedBins.Labels B input active sites) (w : Active input active)
          (shift : Cube D → Deck (d+2*n)),
          ∃ a : (Cube D → Deck (d+2*n)) × B.Bin,
            B.tag (d := d+2*n) input active L.kind L.lift w.1 (p,word,shift) w.2.val = some a ∧
            f.eval (rowInput (L.kind w) (shift ∘ enum) (fun j => addressAt _ (by omega)
              ((sites w.1 ((input w.1).layout.src w.2.val)) (enum j)))) = binWires B enum a := by
  obtain ⟨C,k,H⟩ := movedBin_frames B enum p word
  refine ⟨C,k,fun d hd => ?_⟩
  obtain ⟨f,hs,he⟩ := H d hd
  refine ⟨f,hs,fun input active sites L w shift => ?_⟩
  refine ⟨sampleBin B (L.kind w) (L.lift w) p word shift,
    sampleBin_eq_tag B input active L.kind L.lift w (p,word,shift), ?_⟩
  rw [label_source_address B enum input active sites L w]
  exact he _ _ _

end Shortening.PublicMovedBin

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.ShortenPublicMotionBin
section


/-!
# Dispatching the selected whole-pack motion for each charged cable

A finite catalog index specifies the factor permutation and the Hecke words.
The common posttranslation remains a dynamic deck word. One Boolean frame
takes these inputs and reports the moved midpoint address and prepared bin.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicMovedBin

open Cover Cover.Frame Cover.AddressCircuit Hecke Epoch Crossing Framed PackMotions
open BorderVNP.StackFrame RationalHitting
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {q D n : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
variable (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)

/-- Reading a finite motion index in addition to the relative segment type
and deck words still has a polynomial gate bound in the cover depth. -/
theorem motionBin_frames {M : Type*} [Fintype M] [DecidableEq M]
    (perm : M → Equiv.Perm (Cube D)) (word : M → ProductSample (lattice 1) elliptic (Cube D) n) :
    ∃ C k : ℕ, ∀ d : ℕ, 1 ≤ d →
      ∃ f : Frame (M ⊕ (↥B.types ⊕ (ProductSlots q (d+2*n) ⊕ ProductSlots q (d+2*n+2*n))))
        (ProductSlots q (d+2*n) ⊕ B.Bin), f.size ≤ C*(d+1)^k ∧
        ∀ (a : M) (t : B.types) (b : Cube D → gamma 1) (shift : Cube D → Deck (d+2*n)),
          f.eval (Sum.elim (fun j => decide (j=a)) (rowInput t (shift ∘ enum)
            (fun j => (sourceTile B t b (enum j) : Deck (d+2*n+2*n))))) =
          binWires B enum (sampleBin B t b (perm a) (word a) shift) := by
  choose C k H using fun a => movedBin_frames B enum (perm a) (word a)
  let A := Finset.univ.sup C
  let e := Finset.univ.sup k
  let l : TimeBound := TimeBound.variable + .const (2*n)
  let out : TimeBound := .const (90*q)*l + .const (Fintype.card B.Bin)
  let cost : TimeBound := 1 + .const (Fintype.card M*A)*TimeBound.variable^e +
    out * .const (4*Fintype.card M+1)
  obtain ⟨c,p,_,_,hc⟩ := cost.growth
  refine ⟨c,p,fun d hd => ?_⟩
  choose rows size sem using fun a => H a d hd
  obtain ⟨f,hf,he⟩ := catalogDispatch rows
  refine ⟨f, ?_, fun a t b shift => (he a _).trans (sem a t b shift)⟩
  have hrow (a : M) : (rows a).size ≤ A*(d+1)^e := (size a).trans
    (Nat.mul_le_mul (Finset.le_sup (Finset.mem_univ a)) (Nat.pow_le_pow_right (by omega)
      (Finset.le_sup (Finset.mem_univ a))))
  have hsum := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => hrow a)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hout : Fintype.card (ProductSlots q (d+2*n) ⊕ B.Bin) = out.eval (d+1) := by
    simp [ProductSlots, Slots, OAI.Computability.BorderVNP.Cover.AddressCircuit.width, out, l, TimeBound.eval_add, TimeBound.eval_mul]
    ring
  have bound := hc (d+1) (by omega)
  simp only [cost,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_const,TimeBound.eval_pow,
    TimeBound.eval_numeral,TimeBound.eval_variable] at bound
  rw [hout] at hf
  apply hf.trans
  rw [Nat.mul_assoc] at bound
  exact (Nat.add_le_add_right (Nat.add_le_add_left hsum 1) _).trans bound

/-- A dynamic motion choice computes the exact geometric tag of the charged
edge, reading the source tile from its public endpoint row. -/
theorem activeMotionBin_frames {M : Type*} [Fintype M] [DecidableEq M]
    (perm : M → Equiv.Perm (Cube D)) (word : M → ProductSample (lattice 1) elliptic (Cube D) n) :
    ∃ C k : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d),
      ∃ f : Frame (M ⊕ (↥B.types ⊕ (ProductSlots q (d+2*n) ⊕ ProductSlots q (d+2*n+2*n))))
        (ProductSlots q (d+2*n) ⊕ B.Bin), f.size ≤ C*(d+1)^k ∧
        ∀ {copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
          (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
          (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
          (L : PreparedBins.Labels B input active sites) (w : Active input active)
          (a : M) (shift : Cube D → Deck (d+2*n)),
          ∃ z : (Cube D → Deck (d+2*n)) × B.Bin,
            B.tag (d := d+2*n) input active L.kind L.lift w.1 (perm a,word a,shift) w.2.val = some z ∧
            f.eval (Sum.elim (fun j => decide (j=a)) (rowInput (L.kind w) (shift ∘ enum)
              (fun j => addressAt _ (by omega) ((sites w.1 ((input w.1).layout.src w.2.val)) (enum j))))) =
              binWires B enum z := by
  obtain ⟨C,k,H⟩ := motionBin_frames B enum perm word
  refine ⟨C,k,fun d hd => ?_⟩
  obtain ⟨f,hs,he⟩ := H d hd
  refine ⟨f,hs,fun input active sites L w a shift =>
    ⟨sampleBin B (L.kind w) (L.lift w) (perm a) (word a) shift,
      sampleBin_eq_tag B input active L.kind L.lift w (perm a,word a,shift), ?_⟩⟩
  rw [label_source_address B enum input active sites L w]
  exact he _ _ _ _

end Shortening.PublicMovedBin

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0329x0
section


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicPopulation
section
/-! # Counting moved cable widths from sparse public rows

The physical row name stays fixed while its charge bit, width and moved bin are
inputs. A row contributes once even if the cable's slots are shared by several
local computations. An unused row or uncharged cable contributes zero regardless
of its address and payload. One query is made for each legal bin, including empty
bins. No query or source row is allocated for each individual cable bit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Crossing ParseBatchSort PackedHistogram VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin
open scoped BigOperators

variable {U σ : Type*} {A : Type} {k w : ℕ}

/-- Pin selection from a preceding moved-row frame. Distinct fields may share wires. -/
structure Pins (U σ : Type*) (k w : ℕ) where
  /-- Set only on an occupied, charged row. -/
  active : U → σ
  /-- Numerical address of the moved bin. -/
  key : U → Fin k → σ
  /-- Binary cable width. -/
  width : U → Fin w → σ

variable (p : Pins U σ k w)

def weight (u : U) (j : Fin w) : Expr σ :=
  .and (.input (p.active u)) (.input (p.width u j))

private theorem zeroValue : ∀ v, value (fun _ : Fin v => false) = 0
  | 0 => rfl
  | v+1 => by simp [value, zeroValue v]

theorem weight_value (x : σ → Bool) (u : U) :
    wordValue x (weight p u) = if x (p.active u) then value (x ∘ p.width u) else 0 := by
  cases h : x (p.active u) <;> simp [weight,wordValue,StatementCircuit.Expr.eval,h,
    Function.comp_def,zeroValue]

variable [Fintype U] [Fintype A] [Fintype σ]

/-- One sparse batch of additions. Source and query rows are padded jointly. -/
noncomputable def frame (code : A ↪ Fin (2^k)) : Frame σ (A × Fin w) :=
  queries (layout U A) (fun u j => .input (p.key u j)) (weight p) (fun a => fixed (code a))

/-- Gate bound per padded lane in the two sorts and segmented addition. -/
def laneCost (b k w : ℕ) : ℕ :=
  (k+1+w)*3 + ((w+b)+1+k) + b^2*(24*((w+b)+1+k)+1) +
    w*(60*k+16*w+33) + b^2*(24*(w+b)+1)

/-- The sorting width is logarithmic in the number of real rows and legal bins.
Only the linear prefactor depends directly on that row count. -/
theorem frame_size (code : A ↪ Fin (2^k)) :
    let n := Fintype.card U + Fintype.card A
    (frame p code).size ≤ 2*(n+1)*laneCost (Nat.clog 2 n) k w := by
  intro n
  have pad : 2^(Nat.clog 2 n) ≤ 2*(n+1) := by
    by_cases hn : n = 0
    · simp [hn]
    · have := layout_size U A (Nat.pos_of_ne_zero hn)
      change 2^(Nat.clog 2 n) < 2*n at this
      omega
  exact (queries_size (layout U A) (fun u j => .input (p.key u j)) (weight p)
    (fun a => fixed (code a)) 3 (by decide) (fun _ _ => by change 1 ≤ 3; decide)
    (fun _ _ => le_rfl) (fun _ _ => by change 1 ≤ 3; decide)).trans (Nat.mul_le_mul_right _ pad)

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits) (bin : N.Edge → Option A)
    (slot : N.Edge ↪ U) (code : A ↪ Fin (2^k)) (x : σ → Bool)

omit [Fintype U] [Fintype A] [Fintype σ] in
/-- The relation between the physical moved rows and the mathematical network.
Only a live row has to hold a legal address or a correct width. -/
structure Represents : Prop where
  /-- Exactly the edges assigned a bin are active in their reserved row. -/
  active : ∀ e, x (p.active (slot e)) = (bin e).isSome
  /-- The remaining reserved row names are inactive. -/
  absent : ∀ u, u ∉ Set.range slot → x (p.active u) = false
  /-- The numerical address names the bin of the moved cable. -/
  address : ∀ e a, bin e = some a → value (x ∘ p.key (slot e)) = (code a).val
  /-- The active cable's word gives its full width. -/
  width : ∀ e a, bin e = some a → value (x ∘ p.width (slot e)) = N.width e

omit [Fintype A] [Fintype σ] in
private theorem bucket_eq (h : Represents p N bin slot code x) (t : ℕ) :
    (∑ u, if wordValue x (fun j => .input (p.key u j)) = t then wordValue x (weight p u) else 0) =
      ∑ e, if (bin e).any (fun a => decide ((code a).val = t)) then N.width e else 0 := by
  classical
  let g (u : U) := if wordValue x (fun j => .input (p.key u j)) = t then wordValue x (weight p u) else 0
  change ∑ u, g u = _
  rw [← Finset.sum_subset (s₁ := Finset.univ.map slot) (s₂ := Finset.univ)
    (Finset.subset_univ _) (f := g) (by
      intro u _ hu
      have hr : u ∉ Set.range slot := by simpa using hu
      simp [g, weight_value, h.absent u hr])]
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro e _
  cases hb : bin e with
  | none => simp [g,weight_value,h.active,hb]
  | some a =>
    have hk : wordValue x (fun j => .input (p.key (slot e) j)) = (code a).val := h.address e a hb
    simp [g,weight_value,h.active,hb,hk,h.width e a hb]

/-- Every output word equals the bin's integral population in the interval allocator.
The word-fit hypothesis only concerns legal bins. It permits unused numerical keys
and arbitrary stale data at every inactive slot. -/
theorem frame_count (h : Represents p N bin slot code x)
    (fits : ∀ a, SeedIntervals.count N bin a < 2^w) (a : A) :
    value (fun j => (frame p code).eval x (a,j)) = SeedIntervals.count N bin a := by
  classical
  let ks (u : U) (j : Fin k) : Expr σ := .input (p.key u j)
  have atCode (b : A) :
      (∑ u, if wordValue x (ks u) = (code b).val then wordValue x (weight p u) else 0) =
        SeedIntervals.count N bin b := by
    rw [SeedIntervals.count_eq_sum, bucket_eq p N bin slot code x h]
    apply Finset.sum_congr rfl
    intro e _
    cases he : bin e <;> simp [Fin.val_inj, code.injective.eq_iff]
  have hf (t : ℕ) : (∑ u, if wordValue x (ks u) = t then wordValue x (weight p u) else 0) < 2^w := by
    by_cases ht : ∃ b, (code b).val = t
    · obtain ⟨b,rfl⟩ := ht
      exact (atCode b).trans_lt (fits b)
    · rw [bucket_eq p N bin slot code x h]
      have hz (e : N.Edge) : (bin e).any (fun a => decide ((code a).val = t)) = false := by
        cases bin e with
        | none => rfl
        | some a => simp [show (code a).val ≠ t from fun eq => ht ⟨a,eq⟩]
      simp [hz]
  rw [frame, queries_value _ _ _ _ _ hf, fixed_value]
  exact atCode a

/-- One expanded-size bound supplies all required per-bin word capacities. -/
theorem frame_count_of_total (h : Represents p N bin slot code x)
    (fits : (∑ e, N.width e) < 2^w) (a : A) :
    value (fun j => (frame p code).eval x (a,j)) = SeedIntervals.count N bin a := by
  classical
  apply frame_count p N bin slot code x h _ a
  intro b
  rw [SeedIntervals.count_eq_sum]
  apply lt_of_le_of_lt _ fits
  exact Finset.sum_le_sum fun _ _ => by split <;> omega

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicPopulationKeys
section
/-! # Numeric bin addresses from moved product-tile wires

A marker combines the canonical quaternion wires with the finite relative-bin
ordinal. The same key is obtained on a moved row by rewiring its tile and bin
fields. The population network therefore needs one marker per geometric address,
independently of the gaps in its numerical key space.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.AddressCircuit ParseBatchCounts ParseBatchSort ParseBatchLookup PackedHistogram
open VPVNP.VerifierNetwork (Frame)

variable {q l r w D : ℕ} {U σ : Type*} {B : Type}

/-- Fixed numerical encoding for the finite relative-bin alphabet, including an empty alphabet. -/
noncomputable def binCode (B : Type) [Fintype B] :
    B ↪ Fin (2^(Nat.clog 2 (Fintype.card B))) :=
  (Fintype.equivFin B).toEmbedding.trans (Fin.castLEEmb (Nat.le_pow_clog (by decide) _))

/-- Key of a legal pair consisting of a moved tile and a relative bin. -/
noncomputable def tileBinCode (q l : ℕ) (b : B ↪ Fin (2^r)) :
    ((Fin q → Deck l) × B) ↪ Fin (2^(r+keyWidth q l)) where
  toFun a := numberWords _ (prepend (keyWord q l a.1) ((numberWords r).symm (b a.2)))
  inj' := by
    intro a c h
    have he := (numberWords _).injective h
    apply Prod.ext
    · apply (productKey q l).injective
      apply congrArg (numberWords _)
      funext j
      simpa only [prepend_high] using congrFun he (highPin r j)
    · apply b.injective
      apply (numberWords r).symm.injective
      funext j
      simpa only [prepend_low] using congrFun he (lowPin (keyWidth q l) j)

/-- Join the moved tile's actual physical slots and the relative-bin wires without gates. -/
def tilePins (active : U → σ) (tile : U → ProductSlots q l → σ) (rel : U → Fin r → σ)
    (width : U → Fin w → σ) : Pins U σ (r+keyWidth q l) w where
  active := active
  key u := prepend (tile u ∘ (keySlots q l).symm) (rel u)
  width := width

/-- Rewiring a valid tile and relative field yields its numeric bin key. -/
theorem tilePins_address (active : U → σ) (tile : U → ProductSlots q l → σ)
    (rel : U → Fin r → σ) (width : U → Fin w → σ) (x : σ → Bool)
    (b : B ↪ Fin (2^r)) (u : U) (a : (Fin q → Deck l) × B)
    (ht : x ∘ tile u = productWires l a.1) (hb : x ∘ rel u = (numberWords r).symm (b a.2)) :
    value (x ∘ (tilePins active tile rel width).key u) = (tileBinCode q l b a).val := by
  have hp : x ∘ (tile u ∘ (keySlots q l).symm) = keyWord q l a.1 := by
    funext j
    exact congrFun ht ((keySlots q l).symm j)
  change value (x ∘ prepend _ _) = value (prepend _ _)
  rw [prepend_map,hp,hb]

variable [Fintype U] [Fintype B] [Fintype σ]
variable {P : Type*} {bits : P → ℕ} (N : Crossing.Network D P bits)
    (bin : N.Edge → Option ((Fin q → Deck l) × B)) (slot : N.Edge ↪ U)
    (active : U → σ) (tile : U → ProductSlots q l → σ) (rel : U → Fin r → σ)
    (width : U → Fin w → σ) (code : B ↪ Fin (2^r))

/-- Exact bin populations on all legal product-tile addresses of a sparse moved table. -/
theorem tileFrame_count (x : σ → Bool)
    (enabled : ∀ e, x (active (slot e)) = (bin e).isSome)
    (empty : ∀ u, u ∉ Set.range slot → x (active u) = false)
    (tileWord : ∀ e a, bin e = some a → x ∘ tile (slot e) = productWires l a.1)
    (binWord : ∀ e a, bin e = some a → x ∘ rel (slot e) = (numberWords r).symm (code a.2))
    (widthWord : ∀ e a, bin e = some a → value (x ∘ width (slot e)) = N.width e)
    (fits : ∀ a, SeedIntervals.count N bin a < 2^w) (a : (Fin q → Deck l) × B) :
    value (fun j => (frame (tilePins active tile rel width) (tileBinCode q l code)).eval x (a,j)) =
      SeedIntervals.count N bin a :=
  frame_count _ _ _ _ _ _ ⟨enabled, empty, fun e a he =>
    tilePins_address _ _ _ _ _ _ _ _ (tileWord e a he) (binWord e a he), widthWord⟩ fits a

/-- Size on the actual cover: one marker per legal tile/bin pair. The key has
ninety bits per cover level per factor, plus the relative-bin ordinal. -/
theorem tileFrame_size :
    let n := Fintype.card U + Fintype.card (Fin q → Deck l)*Fintype.card B
    (frame (tilePins active tile rel width) (tileBinCode q l code)).size ≤
      2*(n+1)*laneCost (Nat.clog 2 n) (r+q*(30*(l+1)*3)) w := by
  simpa only [Fintype.card_prod] using frame_size (tilePins active tile rel width) (tileBinCode q l code)

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0329x1
section


-- SOURCE OAI.Computability.BorderVNP.PackedStableActiveOffsets
section
/-! # Restored offsets for active and inactive sparse public slots

Inactive slots have zero weight in the scan regardless of the contents of their
address and width registers. A separate retained input wire can still read a
frozen cable's physical width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Crossing PackedHistogram Packing.Names ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped Classical


variable {m k w : ℕ} {σ : Type*} [Fintype σ] (p : Pins (Fin m) σ k w)

/-- The real row's unchanged ordinal inside the padded power-of-two batch. -/
def paddedSlot (m : ℕ) : Fin m ↪ Fin (2^Nat.clog 2 m) := Fin.castLEEmb (Nat.le_pow_clog (by decide) _)

def rawExpr (a : Stable.Input (Nat.clog 2 m) k w) : Expr σ :=
  if h : a.1.val < m then
    a.2.elim (fun j => .input (p.key ⟨a.1.val,h⟩ j)) (fun j => weight p ⟨a.1.val,h⟩ j)
  else .const false

noncomputable def rawFrame : Frame σ (Stable.Input (Nat.clog 2 m) k w) :=
  (Frame.initial id).step (rawExpr p)

/-- The exact same-bin offsets, returned at each real source row in its original order. -/
noncomputable def offsets : Frame σ (Fin m × Fin w) :=
  ((Stable.frame (Nat.clog 2 m) k w).subst (rawFrame p)).select (fun uj => (paddedSlot m uj.1,uj.2))

/-- Gate cost for the active mask, two padded sorts, and the exclusive arithmetic scan. -/
theorem offsets_size : let b := Nat.clog 2 m
    (offsets p).size ≤ 1 + 2^b * ((k+w)*3 + ((w+b)+1+k) +
      b^2*(24*((w+b)+1+k)+1) + w*(60*k+40*w+63) + b^2*(24*(w+b)+1)) := by
  intro b
  have he (q : Stable.Input (Nat.clog 2 m) k w) : (rawExpr p q).size ≤ 3 := by
    rcases q with ⟨u,j|j⟩ <;> simp only [rawExpr] <;> split <;> simp [weight, StatementCircuit.Expr.size]
  have h := Frame.step_size_le (Frame.initial (id : σ → σ)) (rawExpr p) 3 he
  simp only [Stable.Input,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Frame.initial_size,zero_add] at h
  change (rawFrame p).size ≤ 2^b*(k+w)*3 at h
  rw [offsets, Frame.select_size, Frame.subst_size]
  exact (Nat.add_le_add h (Stable.frame_size b k w)).trans (by ring_nf; rfl)

private theorem raw_eval (x : σ → Bool) (q : Stable.Input (Nat.clog 2 m) k w) :
    (rawFrame p).eval x q = (rawExpr p q).eval x := by
  have he : (Frame.initial (id : σ → σ)).eval x = x := funext (Frame.initial_eval id x)
  simp only [rawFrame, Frame.step_eval, he]

private theorem raw_key (x : σ → Bool) (i : Fin m) :
    Stable.key ((rawFrame p).eval x) (paddedSlot m i) = value (x ∘ p.key i) := by
  simp [Stable.key, raw_eval, rawExpr, paddedSlot, i.isLt, StatementCircuit.Expr.eval, Function.comp_def]

private theorem raw_weight (x : σ → Bool) (i : Fin m) :
    Stable.weight ((rawFrame p).eval x) (paddedSlot m i) =
      if x (p.active i) then value (x ∘ p.width i) else 0 := by
  simpa [Stable.weight, raw_eval, rawExpr, paddedSlot, i.isLt, wordValue] using weight_value p x i

private theorem padding_zero (x : σ → Bool) (u : Fin (2^Nat.clog 2 m)) (hu : ¬ u.val < m) :
    Stable.weight ((rawFrame p).eval x) u = 0 := by
  have zero : ∀ n, value (fun _ : Fin n => false) = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simpa [value] using ih
  simp [Stable.weight, raw_eval, rawExpr, hu, StatementCircuit.Expr.eval, zero]

variable {A : Type} {D : ℕ} {P : Type*} {bits : P → ℕ}
variable (N : Network D P bits) (bin : N.Edge → Option A) (slot : N.Edge ↪ Fin m) (code : A ↪ Fin (2^k))

/-- The populated sparse input describes the same bin totals before and after power-of-two padding.
The predicate selects either all rows or the rows strictly before one cable. -/
private theorem selected_sum (x : σ → Bool) (h : Represents p N bin slot code x) (t : ℕ)
    (pick : Fin (2^Nat.clog 2 m) → Bool) :
    let y := (rawFrame p).eval x
    (∑ u, if Stable.key y u = t ∧ pick u = true then Stable.weight y u else 0) =
      ∑ e, if (bin e).any (fun a => decide ((code a).val = t)) && pick (paddedSlot m (slot e)) then N.width e else 0 := by
  intro y
  symm
  let r := slot.trans (paddedSlot m)
  apply Fintype.sum_of_injective r r.injective
  · intro u hu
    by_cases hr : u.val < m
    · let v : Fin m := ⟨u.val,hr⟩
      have he : paddedSlot m v = u := Fin.ext rfl
      have hv : v ∉ Set.range slot := fun ⟨e,hh⟩ => hu ⟨e, (congrArg (paddedSlot m) hh).trans he⟩
      rw [← he, raw_weight p x v, h.absent v hv]
      simp
    · rw [padding_zero p x u hr]
      simp
  · intro e
    change _ = if Stable.key y (paddedSlot m (slot e)) = t ∧ pick (paddedSlot m (slot e)) = true
      then Stable.weight y (paddedSlot m (slot e)) else 0
    rw [raw_key, raw_weight, h.active]
    cases hb : bin e with
    | none => simp
    | some a => simp [h.address e a hb, h.width e a hb]

/-- The active masked source gives exactly the dense allocator's offset. Unused rows and
frozen uncharged widths may contain arbitrary stale bits. Only legal bin totals must fit. -/
theorem offsets_dense (x : σ → Bool) (h : Represents p N bin slot code x)
    (fits : ∀ a, SeedIntervals.count N bin a < 2^w) (e : N.Edge) (a : A) (he : bin e = some a) :
    value (fun j => (offsets p).eval x (slot e,j)) =
      SeedIntervals.cableOffset (denseLayout N slot) (bin ∘ (denseSlot N slot).symm) a (denseSlot N slot e) := by
  let y := (rawFrame p).eval x
  have hb (t : ℕ) : bucket (Stable.key y) (Stable.weight y) t =
      ∑ e, if (bin e).any (fun a => decide ((code a).val = t)) then N.width e else 0 := by
    simpa only [y,bucket,and_true,Bool.and_true] using selected_sum p N bin slot code x h t (fun _ => true)
  have hf (t : ℕ) : bucket (Stable.key y) (Stable.weight y) t < 2^w := by
    rw [hb]
    by_cases ha : ∃ a, (code a).val = t
    · obtain ⟨v,rfl⟩ := ha
      have hsame (g : N.Edge) : (bin g).any (fun a => decide ((code a).val = (code v).val)) = decide (bin g = some v) := by
        cases hh : bin g <;> simp [Fin.val_inj, code.injective.eq_iff]
      simpa only [SeedIntervals.count_eq_sum, hsame, decide_eq_true_eq] using fits v
    · have hn (g : N.Edge) : (bin g).any (fun a => decide ((code a).val = t)) = false := by
        cases bin g with
        | none => rfl
        | some a => simp [show (code a).val ≠ t from fun hv => ha ⟨a,hv⟩]
      simp [hn]
  simp only [offsets, Frame.select_eval, Frame.subst_eval]
  rw [Stable.frame_value y hf, denseOffset]
  have hkey : Stable.key y (paddedSlot m (slot e)) = (code a).val := (raw_key p x _).trans (h.address e a he)
  rw [hkey]
  have hh := selected_sum p N bin slot code x h (code a).val (fun u => decide (u < paddedSlot m (slot e)))
  simp only [decide_eq_true_eq] at hh
  rw [hh]
  apply Finset.sum_congr rfl
  intro g _
  cases hg : bin g <;> simp [Fin.val_inj, code.injective.eq_iff, paddedSlot]

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBandLookup
section
/-! # Computing and scattering the band boundaries to the live cables

Only one copy of the population and pool computations is run. A sorted batch of sparse
queries returns the cut positions from each live cable's own bin, even when the assignment
of cable rows to bins depends on all earlier public profiles.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PoolCircuit

open VPVNP.VerifierNetwork ParseBatchSort Shortening Shortening.SeedIntervals
open scoped Classical

/-- Read every field of a sparse table at the dynamic address of each query. Independent
fields share all gates of the source, including the computation of addresses and payloads. -/
theorem table_reads {A U F σ : Type*} [Fintype A] [Fintype U] [Fintype F] [Fintype σ]
    (k w : ℕ) (code : A ↪ Fin (2^k)) (field : A → F → Fin w → σ) (addr : U → Fin k → σ) :
    let n := Fintype.card A + Fintype.card U
    ∃ f : Frame σ (U × F × Fin w),
      f.size ≤ 1 + Fintype.card F * (2*(n+1)*PublicPopulation.laneCost (Nat.clog 2 n) k w) ∧
      ∀ x u a, value (x ∘ addr u) = (code a).val →
        ∀ f' j, f.eval x (u,f',j) = x (field a f' j) := by
  intro n
  let row (v : F) := PackedLookup.lookup (PackedHistogram.layout A U) code
    (fun a j => .input (field a v j)) (fun u j => .input (addr u j))
  obtain ⟨joint,hj,he⟩ := Crossing.exists_parallelFrames row
  refine ⟨joint.select (fun z => ⟨z.2.1,(z.1,z.2.2)⟩),?_,?_⟩
  · have hpad : 2^(Nat.clog 2 n) ≤ 2*(n+1) := by
      by_cases hz : n = 0
      · simp [hz]
      · exact (PackedHistogram.layout_size A U (Nat.pos_of_ne_zero hz)).le.trans (by dsimp [n]; omega)
    have hr (v : F) : (row v).size ≤ 2*(n+1)*PublicPopulation.laneCost (Nat.clog 2 n) k w := by
      refine (PackedHistogram.queries_size _ _ _ _ 3 (by decide)
        (fun _ _ => by change 1 ≤ 3; decide)
        (fun _ _ => by change 1 ≤ 3; decide)
        (fun _ _ => by change 1 ≤ 3; decide)).trans ?_
      exact Nat.mul_le_mul_right _ hpad
    rw [Frame.select_size]
    apply hj.trans (Nat.add_le_add_left _ 1)
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun v _ => hr v)
  · intro x u a hu v j
    rw [Frame.select_eval,he]
    exact PackedLookup.lookup_bits (PackedHistogram.layout A U) code
      (fun a j => .input (field a v j)) (fun u j => .input (addr u j)) x u a hu j

/-- The combined gate count for compiling bin populations, their pool directories, all
band endpoints and one scatter of those endpoints back to every sparse old row. -/
def scatterCost (A U D C e k w : ℕ) : ℕ :=
  let n := A+U
  let sort := 2*(n+1)*PublicPopulation.laneCost (Nat.clog 2 n) k w
  sort + (2 + A*(C*(w+1)^e)) + 1 + A*(endpointNodes D*(100*(w+1)^2)) +
    (1 + Fintype.card (Band D × Bool) * sort)

/-- A single deterministic Boolean DAG returns the geometric allocator's cut endpoints
at the reserved slot of each charged cable. Both its bin and its pool widths are dynamic. -/
theorem scatter_frames (D m : ℕ) [NeZero D] (hm : 0 < m) :
    ∃ C e : ℕ, ∀ (k w : ℕ) {A : Type} {U σ : Type*} [Fintype A] [Fintype U] [Fintype σ]
      (p : PublicPopulation.Pins U σ k w) (code : A ↪ Fin (2^k)) (perm : Fin D → Equiv.Perm A),
      ∃ f : Frame σ (U × (Band D × Bool) × Fin w),
        f.size ≤ scatterCost (Fintype.card A) (Fintype.card U) D C e k w ∧
        ∀ {P : Type*} {bits : P → ℕ} (N : Crossing.Network D P bits) (bin : N.Edge → Option A)
          (slot : N.Edge ↪ U) (x : σ → Bool),
          PublicPopulation.Represents p N bin slot code x → (∀ a, count N bin a < 2^w) →
          ∀ c a, bin c = some a → ∀ b r, value (fun j => f.eval x (slot c,(b,r),j)) =
            bandEnd (count N bin a) (count N bin a / D) (take N bin perm m a) b r := by
  obtain ⟨C,e,ds⟩ := directory_frames D m hm
  refine ⟨C,e,fun k w A U σ _ _ _ p code perm => ?_⟩
  obtain ⟨dir,hd,ed⟩ := ds w perm
  let pop := PublicPopulation.frame p code
  let directory := dir.subst pop
  obtain ⟨ends,hs,es⟩ := endpoints_frame D w directory
  let retained := Crossing.parallelFrame (Frame.initial (id : σ → σ)) ends
  let pos := fun (a : A) (f : Band D × Bool) (j : Fin w) =>
    (Sum.inr (a,f.1,f.2,j) : σ ⊕ (A × Band D × Bool × Fin w))
  let addr := fun u j => (Sum.inl (p.key u j) : σ ⊕ (A × Band D × Bool × Fin w))
  obtain ⟨reads, hr, er⟩ := table_reads k w code pos addr
  refine ⟨reads.subst retained,?_,?_⟩
  · rw [Frame.subst_size]
    simp only [retained,Crossing.parallelFrame_size,Frame.initial_size,zero_add]
    have hp := PublicPopulation.frame_size p code
    simp only [directory,Frame.subst_size,pop] at hs
    dsimp only [scatterCost]
    dsimp only at hr hp
    rw [Nat.add_comm (Fintype.card U) (Fintype.card A)] at hp
    omega
  · intro P bits N bin slot x hx fit c a hc b r
    have ep := PublicPopulation.frame_count p N bin slot code x hx fit
    have hdir (a : A) (j : LocalWord D) :
        value (fun i => directory.eval x (a,j,i)) = localWord N bin perm m a j := by
      simp only [directory,Frame.subst_eval]
      exact ed N bin (pop.eval x) ep a j
    let fld := fun j : LocalWord D => value (fun i => directory.eval x (a,j,i))
    have hpool : D*fld (.inl 1) ≤ fld (.inl 0) := by
      simpa only [fld,hdir,localWord,Sum.elim_inl,Matrix.cons_val_zero,Matrix.cons_val_one,
        Nat.mul_comm D] using Nat.div_mul_le_self (count N bin a) D
    have htake : ∀ d : Fin D, fld (.inr d) ≤ fld (.inl 1) := by
      intro d
      simpa [fld,hdir,localWord] using take_le N bin perm m a d
    have haddr : value (retained.eval x ∘ addr (slot c)) = (code a).val := by
      have heq : retained.eval x ∘ addr (slot c) = x ∘ p.key (slot c) := by
        funext j
        simp [retained,addr,Function.comp_apply]
      rw [heq]
      exact hx.address c a hc
    have hre : (fun j => (reads.subst retained).eval x (slot c,(b,r),j)) =
        fun j => ends.eval x (a,b,r,j) := by
      funext j
      rw [Frame.subst_eval, er _ _ _ haddr]
      simp [retained,pos]
    rw [hre]
    simpa [hdir,localWord] using es x a hpool htake b r

end Packing.PoolCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicPopulationRows
section
/-! # Counting a batch of moved rows with one-hot relative-bin tags

The geometric move classifier emits a product tile and one flag per relative
bin. Each occupied row's flags select its binary bin ordinal once. The
following population circuit reuses the existing moved-row frame and its
unchanged active and width fields.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.AddressCircuit ParseBatchCounts ParseBatchSort
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open scoped BigOperators

variable {U σ : Type*} {B : Type} [Fintype U] [Fintype B] [Fintype σ] {q l r w D : ℕ}
    (flag : U → B → σ) (code : B ↪ Fin (2^r))

noncomputable def digit (u : U) (j : Fin r) : Expr σ :=
  Expr.disjoin (Finset.univ.toList.map fun b =>
    if (numberWords r).symm (code b) j then .input (flag u b) else .const false)

omit [Fintype U] [Fintype σ] in
private theorem digit_size (u : U) (j : Fin r) : (digit flag code u j).size ≤ 2*Fintype.card B+1 := by
  apply (Expr.size_disjoin_le _ 1 ?_).trans
  · simp [Nat.mul_comm]
  · intro e he
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp he
    split <;> rfl

omit [Fintype U] [Fintype σ] in
private theorem digit_eval (x : σ → Bool) (u : U) (b : B)
    (h : ∀ c, x (flag u c) = true ↔ c = b) (j : Fin r) :
    (digit flag code u j).eval x = (numberWords r).symm (code b) j := by
  have single (c : B) :
      ((if (numberWords r).symm (code c) j then Expr.input (flag u c) else .const false).eval x = true) ↔
        (numberWords r).symm (code c) j = true ∧ c = b := by
    cases (numberWords r).symm (code c) j <;> simp [Expr.eval,h]
  apply Bool.eq_iff_iff.mpr
  simp [digit,Expr.eval_disjoin_true,single]

/-- Encode one-hot relative-bin tags independently for each named public row. -/
noncomputable def ordinals : Frame σ (U × Fin r) :=
  (Frame.initial id).step fun uj => digit flag code uj.1 uj.2

/-- The binary representation of a valid tag is the chosen numerical bin code. -/
theorem ordinals_eval (x : σ → Bool) (u : U) (b : B)
    (h : ∀ c, x (flag u c) = true ↔ c = b) (j : Fin r) :
    (ordinals flag code).eval x (u,j) = (numberWords r).symm (code b) j := by
  have hid : (Frame.initial id).eval x = x := funext (Frame.initial_eval id x)
  rw [ordinals, Frame.step_eval, hid]
  exact digit_eval flag code x u b h j

/-- Binary tag computation is linear in row count, with a fixed finite-bin factor. -/
theorem ordinals_size : (ordinals flag code).size ≤ Fintype.card U*r*(2*Fintype.card B+1) := by
  simpa only [ordinals,Frame.initial_size,zero_add,Fintype.card_prod,Fintype.card_fin] using
    Frame.step_size_le (Frame.initial (id : σ → σ))
      (fun uj : U × Fin r => digit flag code uj.1 uj.2) _ (fun uj => digit_size flag code uj.1 uj.2)

variable (active : U → σ) (tile : U → ProductSlots q l → σ) (width : U → Fin w → σ)

def codedPins : Pins U (σ ⊕ (U × Fin r)) (r+keyWidth q l) w :=
  tilePins (Sum.inl ∘ active) (fun u => Sum.inl ∘ tile u) (fun u j => .inr (u,j))
    (fun u => Sum.inl ∘ width u)

/-- Complete histogram from the moved tile and one-hot relative classifier. -/
noncomputable def fromRows : Frame σ (((Fin q → Deck l) × B) × Fin w) :=
  (frame (codedPins (r := r) active tile width) (tileBinCode q l code)).subst
    (ordinals flag code).withInput

/-- Work is linear in public rows and legal tile-bin pairs times a polynomial
in sort depth and binary widths. The tag lookup never scans the tiles. -/
theorem fromRows_size :
    let n := Fintype.card U + Fintype.card (Fin q → Deck l)*Fintype.card B
    (fromRows flag code active tile width).size ≤ Fintype.card U*r*(2*Fintype.card B+1) +
      2*(n+1)*laneCost (Nat.clog 2 n) (r+keyWidth q l) w := by
  intro n
  rw [fromRows,Frame.subst_size,Frame.withInput_size]
  exact Nat.add_le_add (ordinals_size flag code) (tileFrame_size _ _ _ _ _)

variable {P : Type*} {bits : P → ℕ} (N : Crossing.Network D P bits)
    (bin : N.Edge → Option ((Fin q → Deck l) × B)) (slot : N.Edge ↪ U)

/-- The one-hot batch computes the population used by every direction pool. It
requires no tag, geometric or width field to be meaningful on inactive rows. -/
theorem fromRows_count (x : σ → Bool)
    (enabled : ∀ e, x (active (slot e)) = (bin e).isSome)
    (empty : ∀ u, u ∉ Set.range slot → x (active u) = false)
    (tileWord : ∀ e a, bin e = some a → x ∘ tile (slot e) = productWires l a.1)
    (tag : ∀ e a, bin e = some a → ∀ c, x (flag (slot e) c) = true ↔ c = a.2)
    (widthWord : ∀ e a, bin e = some a → value (x ∘ width (slot e)) = N.width e)
    (fits : ∀ a, SeedIntervals.count N bin a < 2^w) (a : (Fin q → Deck l) × B) :
    value (fun j => (fromRows flag code active tile width).eval x (a,j)) = SeedIntervals.count N bin a := by
  simp only [fromRows,Frame.subst_eval]
  refine tileFrame_count N bin slot (Sum.inl ∘ active) (fun u => Sum.inl ∘ tile u)
    (fun u j => Sum.inr (u,j)) (fun u => Sum.inl ∘ width u) code
    ((ordinals flag code).withInput.eval x) ?_ ?_ ?_ ?_ ?_ fits a
  · simpa only [Function.comp_apply,Frame.withInput_eval_inl] using enabled
  · simpa only [Function.comp_apply,Frame.withInput_eval_inl] using empty
  · simpa only [Function.comp_def,Frame.withInput_eval_inl] using tileWord
  · intro e b hb
    funext j
    rw [Function.comp_apply, Frame.withInput_eval_inr, ordinals_eval flag code x (slot e) b.2 (tag e b hb)]
  · simpa only [Function.comp_def,Frame.withInput_eval_inl] using widthWord

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicPopulationBatch
section
/-! # Stable-name batch of the actual moved segment classifiers

Each occupied cable's motion and tag computation is run once. Rows can
share the pack's translation or any earlier public computations. The following
stage reads all tiles and tags simultaneously while retaining the original
charge and width wires.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.AddressCircuit ParseBatchSort ParseBatchCounts
open VPVNP.VerifierNetwork (Frame)
open scoped BigOperators

variable {U σ : Type*} {B : Type} [Fintype U] [Fintype B] [Fintype σ] {q l r w D : ℕ}
    (row : U → Frame σ (ProductSlots q l ⊕ B))

noncomputable def classifiers : Frame σ (U × (ProductSlots q l ⊕ B)) :=
  (Crossing.exists_parallelFrames (out := fun _ : U => ProductSlots q l ⊕ B) row).choose.select
    (fun uj => ⟨uj.1,uj.2⟩)

private theorem classifiers_size : (classifiers row).size ≤ 1 + ∑ u, (row u).size := by
  simpa only [classifiers,Frame.select_size] using
    (Crossing.exists_parallelFrames (out := fun _ : U => ProductSlots q l ⊕ B) row).choose_spec.1

private theorem classifiers_eval (x : σ → Bool) (u : U) (j : ProductSlots q l ⊕ B) :
    (classifiers row).eval x (u,j) = (row u).eval x j := by
  simpa only [classifiers, Frame.select_eval] using
    (Crossing.exists_parallelFrames (out := fun _ : U => ProductSlots q l ⊕ B) row).choose_spec.2 x u j

variable (code : B ↪ Fin (2^r)) (active : U → σ) (width : U → Fin w → σ)

/-- Run each row frame and form all true bin counts with a single shared sparse scan. -/
noncomputable def movedRows : Frame σ (((Fin q → Deck l) × B) × Fin w) :=
  (fromRows (fun u b => .inr (u,.inr b)) code (Sum.inl ∘ active) (fun u j => .inr (u,.inl j))
    (fun u => Sum.inl ∘ width u)).subst (classifiers row).withInput

/-- Each row program's gate charge is counted once. There is no product
of row count with the number of absolute tiles. -/
theorem movedRows_size :
    let n := Fintype.card U + Fintype.card (Fin q → Deck l)*Fintype.card B
    (movedRows row code active width).size ≤ 1 + (∑ u, (row u).size) +
      (Fintype.card U*r*(2*Fintype.card B+1) + 2*(n+1)*laneCost (Nat.clog 2 n) (r+keyWidth q l) w) := by
  intro n
  rw [movedRows,Frame.subst_size,Frame.withInput_size]
  exact Nat.add_le_add (classifiers_size row) (fromRows_size _ _ _ _ _)

variable {P : Type*} {bits : P → ℕ} (N : Crossing.Network D P bits)
    (bin : N.Edge → Option ((Fin q → Deck l) × B)) (slot : N.Edge ↪ U)

/-- The wired batch returns the exact population of the network's moved
bin, using the one-row classifier equality only at live cable names. -/
theorem movedRows_count (x : σ → Bool)
    (enabled : ∀ e, x (active (slot e)) = (bin e).isSome)
    (empty : ∀ u, u ∉ Set.range slot → x (active u) = false)
    (tileWord : ∀ e a, bin e = some a → ∀ j, (row (slot e)).eval x (.inl j) = productWires l a.1 j)
    (tag : ∀ e a, bin e = some a → ∀ c, (row (slot e)).eval x (.inr c) = true ↔ c = a.2)
    (widthWord : ∀ e a, bin e = some a → value (x ∘ width (slot e)) = N.width e)
    (fits : ∀ a, SeedIntervals.count N bin a < 2^w) (a : (Fin q → Deck l) × B) :
    value (fun j => (movedRows row code active width).eval x (a,j)) = SeedIntervals.count N bin a := by
  simp only [movedRows, Frame.subst_eval]
  refine fromRows_count (fun u b => Sum.inr (u,Sum.inr b)) code (Sum.inl ∘ active)
    (fun u j => Sum.inr (u,Sum.inl j)) (fun u => Sum.inl ∘ width u) N bin slot
    ((classifiers row).withInput.eval x) ?_ ?_ ?_ ?_ ?_ fits a
  · simpa only [Function.comp_apply,Frame.withInput_eval_inl] using enabled
  · simpa only [Function.comp_apply,Frame.withInput_eval_inl] using empty
  · intro e b hb
    funext j
    rw [Function.comp_apply,Frame.withInput_eval_inr,classifiers_eval,tileWord e b hb]
  · intro e b hb c
    rw [Frame.withInput_eval_inr,classifiers_eval,tag e b hb]
  · simpa only [Function.comp_def,Frame.withInput_eval_inl] using widthWord

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicPopulationNamed
section
/-! # Histogram at the geometric pack's original factor names

A product-cover row circuit numbers factors by `Fin q`, while the shortening
layout uses factors indexed by the cube. Reading the batch through this
enumeration returns the original allocator count at each seed, with the
same gate budget.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.AddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped BigOperators Classical

variable {I A B C : Type} {U σ : Type*} {q l r w D : ℕ}

/-- Packing the ordered tuple of tile factors does not identify distinct addresses. -/
def indexBins (enum : Fin q ≃ I) : ((I → Deck l) × B) ≃ ((Fin q → Deck l) × B) where
  toFun a := (a.1 ∘ enum, a.2)
  invFun a := (a.1 ∘ enum.symm, a.2)
  left_inv a := by ext j <;> simp [Function.comp_def]
  right_inv a := by ext j <;> simp [Function.comp_def]

variable {P : Type*} {bits : P → ℕ} (N : Crossing.Network D P bits)

/-- Injective recoding of an optional bin leaves its bit population unchanged. -/
theorem count_map (bin : N.Edge → Option A) (f : A ↪ C) (a : A) :
    SeedIntervals.count N (fun e => (bin e).map f) (f a) = SeedIntervals.count N bin a := by
  rw [SeedIntervals.count_eq_sum,SeedIntervals.count_eq_sum]
  apply Finset.sum_congr rfl
  intro e _
  cases he : bin e <;> simp [f.injective.eq_iff]

variable [Fintype U] [Fintype σ] [Fintype B] [Fintype I] [DecidableEq I]
    (enum : Fin q ≃ I) (row : U → Frame σ (ProductSlots q l ⊕ B))
    (code : B ↪ Fin (2^r)) (active : U → σ) (width : U → Fin w → σ)

/-- Return the complete moved histogram in the geometric layout's own factor order. -/
noncomputable def namedRows : Frame σ (((I → Deck l) × B) × Fin w) :=
  (movedRows row code active width).select fun aj => (indexBins enum aj.1, aj.2)

/-- The size bound counts the occupied or reserved rows plus all actual legal geometric bins. -/
theorem namedRows_size :
    let n := Fintype.card U + Fintype.card (I → Deck l)*Fintype.card B
    (namedRows enum row code active width).size ≤ 1 + (∑ u, (row u).size) +
      (Fintype.card U*r*(2*Fintype.card B+1) + 2*(n+1)*laneCost (Nat.clog 2 n) (r+keyWidth q l) w) := by
  have card : Fintype.card (Fin q → Deck l) = Fintype.card (I → Deck l) := by
    simp only [Fintype.card_fun, Fintype.card_congr enum]
  simpa only [namedRows,Frame.select_size,card] using movedRows_size row code active width

variable (bin : N.Edge → Option ((I → Deck l) × B)) (slot : N.Edge ↪ U)

/-- Use the one-hot classifier's full output equality at each active old edge.
The result is the literal `count` at the original geometric seed. -/
theorem namedRows_count (x : σ → Bool)
    (enabled : ∀ e, x (active (slot e)) = (bin e).isSome)
    (empty : ∀ u, u ∉ Set.range slot → x (active u) = false)
    (classifies : ∀ e a, bin e = some a → (row (slot e)).eval x =
      Sum.elim (productWires l (a.1 ∘ enum)) (fun b => decide (b = a.2)))
    (widthWord : ∀ e a, bin e = some a → value (x ∘ width (slot e)) = N.width e)
    (fits : ∀ a, SeedIntervals.count N bin a < 2^w) (a : (I → Deck l) × B) :
    value (fun j => (namedRows enum row code active width).eval x (a,j)) = SeedIntervals.count N bin a := by
  let f := (indexBins (l := l) (B := B) enum).toEmbedding
  let tags (e : N.Edge) := (bin e).map f
  have unmap (e : N.Edge) (b) (h : tags e = some b) : ∃ c, bin e = some c ∧ f c = b := by
    cases hc : bin e <;> simp_all [tags]
  have hcount (c) : SeedIntervals.count N tags (f c) = SeedIntervals.count N bin c := count_map N bin f c
  rw [← hcount]
  simp only [namedRows,Frame.select_eval]
  apply movedRows_count row code active width N tags slot x _ empty _ _ _ _ (f a)
  · intro e
    simpa only [tags,Option.isSome_map] using enabled e
  · intro e b he j
    obtain ⟨c,hc,rfl⟩ := unmap e b he
    rw [classifies e c hc]
    rfl
  · intro e b he c
    obtain ⟨b,hb,rfl⟩ := unmap e b he
    rw [classifies e b hb]
    simp [f,indexBins]
  · intro e b he
    obtain ⟨c,hc,_⟩ := unmap e b he
    exact widthWord e c hc
  · intro b
    obtain ⟨c,rfl⟩ := (indexBins enum).surjective b
    exact (hcount c).trans_lt (fits c)

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicPopulationInput
section
/-! # Public operands of the combined moved-bin population

Old rows retain stable cable names. A pack's selected motion and posttranslation
are shared across its rows. Each live cable reads the catalog type selected from
its endpoints, the canonical tile of its source endpoint, and its old width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.AddressCircuit Epoch Crossing Packing PackMotions Hecke
open scoped Classical

/-- Wire references for moved-row dispatch, after the shared endpoint-table join. -/
structure JointPins (T M U σ : Type*) (q l deep w copies : ℕ) where
  /-- Pack owning a reserved row. -/
  home : U → Fin copies
  /-- Active positive segment bit. -/
  live : U → σ
  /-- Binary width of the named cable. -/
  width : U → Fin w → σ
  /-- One-hot oriented relative segment type. -/
  kind : U → T → σ
  /-- Canonical product tile of the source endpoint. -/
  source : U → ProductSlots q deep → σ
  /-- Candidate motion index, one-hot and shared by its whole pack. -/
  choice : Fin copies → M → σ
  /-- Product deck posttranslation, shared by the same pack. -/
  shift : Fin copies → ProductSlots q l → σ

variable {T M U σ : Type*} {q l deep w copies : ℕ}

/-- The row reads its own type and source, and the move and shift of its pack. -/
def JointPins.dispatch (a : JointPins T M U σ q l deep w copies) (u : U) :
    M ⊕ (T ⊕ (ProductSlots q l ⊕ ProductSlots q deep)) → σ :=
  Sum.elim (a.choice (a.home u)) (Sum.elim (a.kind u) (Sum.elim (a.shift (a.home u)) (a.source u)))

variable {D n d : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
    (a : JointPins (↥B.types) M U σ q (d+2*n) (d+2*n+2*n) w copies)
    {P : Type} {bits : P → ℕ} {K : Type*}
    (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
    (L : PreparedBins.Labels B input active sites) (slot : (parallelPacks input).layout.Edge ↪ U)
    [DecidableEq M] (pick : Fin copies → M) (shift : Fin copies → Cube D → Deck (d+2*n))
    (x : σ → Bool)

/-- Values read by occupied cable slots and the per-copy motion bank. -/
structure JointReads (hd : 1 ≤ d) : Prop where
  /-- The stable name retains the original pack number. -/
  owner : ∀ e, a.home (slot e) = e.1
  /-- A positive charged old cable is a live segment. -/
  live : ∀ e, x (a.live (slot e)) = active e.1 e.2
  /-- Padding is inactive. -/
  empty : ∀ u, u ∉ Set.range slot → x (a.live u) = false
  /-- The active row width is the old cable width. -/
  widths : ∀ z : Active input active, ParseBatchSort.value (x ∘ a.width (slot ⟨z.1,z.2.val⟩)) =
    (input z.1).layout.width z.2.val
  /-- Source and destination were classified jointly by this prepared catalog. -/
  kinds : ∀ z : Active input active, x ∘ a.kind (slot ⟨z.1,z.2.val⟩) = fun t => decide (t=L.kind z)
  /-- The site-table join returns the occupied edge's actual source tile. -/
  sources : ∀ z : Active input active, x ∘ a.source (slot ⟨z.1,z.2.val⟩) = productWires _ (fun j =>
    addressAt _ (by omega) ((sites z.1 ((input z.1).layout.src z.2.val)) (enum j)))
  /-- Shared one-hot candidate selected for each input pack. -/
  choices : ∀ i, x ∘ a.choice i = fun m => decide (m = pick i)
  /-- Shared final deck translation selected for each input pack. -/
  shifts : ∀ i, x ∘ a.shift i = productWires _ (shift i ∘ enum)

/-- The complete operand word at an active row is the physical row input
of the finite-motion classifier at exactly the motion selected by its owner. -/
theorem JointReads.dispatch_value {hd : 1 ≤ d}
    (reads : JointReads B enum a input active sites L slot pick shift x hd) (z : Active input active) :
    x ∘ a.dispatch (slot ⟨z.1,z.2.val⟩) =
      Sum.elim (fun j => decide (j = pick z.1)) (rowInput (L.kind z) (shift z.1 ∘ enum)
        (fun j => addressAt _ (by omega) ((sites z.1 ((input z.1).layout.src z.2.val)) (enum j)))) := by
  have ho := reads.owner ⟨z.1,z.2.val⟩
  funext j
  rcases j with j | (j | (j | j))
  · simpa only [Function.comp_apply, JointPins.dispatch, Sum.elim_inl, ho] using congrFun (reads.choices z.1) j
  · exact congrFun (reads.kinds z) j
  · simpa only [Function.comp_apply, JointPins.dispatch, Sum.elim_inr, Sum.elim_inl, ho, rowInput] using
      congrFun (reads.shifts z.1) j
  · exact congrFun (reads.sources z) j

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicPopulationAddresses
section
/-! # Numeric moved-bin words at stable old cable names

The original input is retained, so active, occupied, sign, endpoint and width
fields can be read by the prefix allocator. The finite relative tag is encoded
once per row and appended to its canonical tile wires by pure reindexing.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.AddressCircuit ParseBatchCounts ParseBatchLookup ParseBatchSort PackedHistogram
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {U σ : Type*} {I B : Type} {q l r w D : ℕ}
    (enum : Fin q ≃ I) (code : B ↪ Fin (2^r))

/-- The canonical sparse numerical address of an allocator bin in the original factor order. -/
noncomputable def addressCode : ((I → Deck l) × B) ↪ Fin (2^(r+keyWidth q l)) :=
  (indexBins enum).toEmbedding.trans (tileBinCode q l code)

variable [Fintype U] [Fintype B] [Fintype σ] (rows : Frame σ (U × (ProductSlots q l ⊕ B)))

noncomputable def encodeRows : Frame σ ((σ ⊕ (U × (ProductSlots q l ⊕ B))) ⊕ U × Fin r) :=
  ((ordinals (fun u b => Sum.inr (u,Sum.inr b)) code).withInput).subst rows.withInput

/-- Append the relative ordinal to the moved tile key and retain all original inputs. -/
noncomputable def addressFrame : Frame σ (σ ⊕ U × Fin (r+keyWidth q l)) :=
  (encodeRows code rows).select (Sum.elim (Sum.inl ∘ Sum.inl) (fun uj =>
    prepend (fun b => Sum.inl (Sum.inr (uj.1,Sum.inl ((keySlots q l).symm b))))
      (fun j => Sum.inr (uj.1,j)) uj.2))

/-- The only additional gates encode the finite relative-bin alphabet. -/
theorem addressFrame_size : (addressFrame code rows).size ≤ rows.size + Fintype.card U*r*(2*Fintype.card B+1) := by
  simp only [addressFrame,Frame.select_size,encodeRows,Frame.subst_size,Frame.withInput_size]
  exact Nat.add_le_add_left (ordinals_size _ _) _

/-- Original input fields retain their wire values. -/
theorem addressFrame_input (x : σ → Bool) (i : σ) : (addressFrame code rows).eval x (.inl i) = x i := by
  simp [addressFrame,encodeRows]

/-- The numerical key emitted at a valid cable's stable name is the canonical
encoding of its geometric bin. Other rows may contain arbitrary metadata. -/
theorem addressFrame_key (x : σ → Bool) (u : U) (a : (I → Deck l) × B)
    (ht : ∀ j, rows.eval x (u,Sum.inl j) = productWires l (a.1 ∘ enum) j)
    (hb : ∀ b, rows.eval x (u,Sum.inr b) = true ↔ b = a.2) :
    value (fun j => (addressFrame code rows).eval x (.inr (u,j))) = (addressCode enum code a).val := by
  let E := (encodeRows code rows).eval x
  have hrel (j : Fin r) : E (.inr (u,j)) = (numberWords r).symm (code a.2) j := by
    dsimp only [E,encodeRows]
    rw [Frame.subst_eval,Frame.withInput_eval_inr]
    apply ordinals_eval
    simpa only [Frame.withInput_eval_inr] using hb
  have htile (j : Fin (keyWidth q l)) : E (.inl (.inr (u,.inl ((keySlots q l).symm j)))) =
      keyWord q l (a.1 ∘ enum) j := by
    simp only [E,encodeRows,Frame.subst_eval,Frame.withInput_eval_inl,Frame.withInput_eval_inr]
    exact ht _
  change value _ = value (prepend _ _)
  apply congrArg value
  funext j
  simp only [addressFrame,Frame.select_eval,Sum.elim_inr]
  let Mid := (σ ⊕ U × (ProductSlots q l ⊕ B)) ⊕ U × Fin r
  let high : Fin (keyWidth q l) → Mid := fun t => Sum.inl (Sum.inr (u,Sum.inl ((keySlots q l).symm t)))
  let low : Fin r → Mid := fun t => Sum.inr (u,t)
  change E (prepend high low j) = _
  exact (congrFun (prepend_map E high low) j).trans (by
    rw [show E ∘ high = keyWord q l (a.1 ∘ enum) from funext htile,
      show E ∘ low = (numberWords r).symm (code a.2) from funext hrel]
    rfl)

/-- Active, numeric address and width pins directly consumable by the sparse prefix directory. -/
def addressedPins {k : ℕ} (active : U → σ) (width : U → Fin w → σ) : Pins U (σ ⊕ U × Fin k) k w where
  active := Sum.inl ∘ active
  key u j := .inr (u,j)
  width u := Sum.inl ∘ width u

variable {P : Type*} {bits : P → ℕ} (N : Crossing.Network D P bits)
    (bin : N.Edge → Option ((I → Deck l) × B)) (slot : N.Edge ↪ U)
    (active : U → σ) (width : U → Fin w → σ) (x : σ → Bool)

/-- The old interval directory's full representation relation, including
absence of unoccupied rows and true old widths on every charged cable. -/
theorem addressFrame_represents
    (enabled : ∀ e, x (active (slot e)) = (bin e).isSome)
    (empty : ∀ u, u ∉ Set.range slot → x (active u) = false)
    (classifies : ∀ e a, bin e = some a →
      (∀ j, rows.eval x (slot e,Sum.inl j) = productWires l (a.1 ∘ enum) j) ∧
        ∀ b, rows.eval x (slot e,Sum.inr b) = true ↔ b = a.2)
    (widthWord : ∀ e a, bin e = some a → value (x ∘ width (slot e)) = N.width e) :
    Represents (addressedPins active width) N bin slot (addressCode enum code) ((addressFrame code rows).eval x) := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [addressedPins,Function.comp_apply,addressFrame_input] using enabled
  · simpa only [addressedPins,Function.comp_apply,addressFrame_input] using empty
  · intro e a he
    exact addressFrame_key enum code rows x (slot e) a (classifies e a he).1 (classifies e a he).2
  · simpa only [addressedPins,Function.comp_def,addressFrame_input] using widthWord

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicPopulationCandidateRows
section
/-! # Stable rows for the candidate population of one physical pack

Every candidate reads the same active cable rows. Only the sampled motion
changes between candidates. The deck posttranslation in these histograms
is the identity, supplied by two shared Boolean literals in each row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.Frame Cover.AddressCircuit Epoch Crossing Packing PackMotions Hecke ParseBatchSort
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

/-- Wires of the stable cable table belonging to one pack. -/
structure CandidatePins (T U σ : Type*) (q deep w : ℕ) where
  /-- Active charged segment. -/
  live : U → σ
  /-- Binary cable width. -/
  width : U → Fin w → σ
  /-- One-hot catalog type of the oriented segment. -/
  kind : U → T → σ
  /-- Product tile of the source endpoint. -/
  source : U → ProductSlots q deep → σ

variable {D q d n w copies : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
    {U σ : Type*} (a : CandidatePins (↥B.types) U σ q (d+2*n+2*n) w)
    {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
    (active : ∀ i, (input i).layout.Edge → Bool)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
    (L : PreparedBins.Labels B input active sites) (i : Fin copies)
    (slot : (input i).layout.Edge ↪ U) (x : σ → Bool)

/-- Occupied rows retain the original charge, width, type and source. -/
structure CandidateReads (hd : 1 ≤ d) : Prop where
  /-- The physical charge bit of a named old edge. -/
  live : ∀ e, x (a.live (slot e)) = active i e
  /-- Reserved names without edges are inactive. -/
  empty : ∀ u, u ∉ Set.range slot → x (a.live u) = false
  /-- Width words of the active old edges. -/
  widths : ∀ e, active i e → value (x ∘ a.width (slot e)) = (input i).layout.width e
  /-- The oriented catalog type assigned by the endpoint join. -/
  kinds : ∀ e (he : active i e), x ∘ a.kind (slot e) = fun t => decide (t=L.kind ⟨i,e,he⟩)
  /-- Tile of the source site in the deep cover. -/
  sources : ∀ e, active i e → x ∘ a.source (slot e) = productWires _ (fun j =>
    addressAt _ (by omega) ((sites i ((input i).layout.src e)) (enum j)))

private noncomputable def rowOperands [Fintype σ] (u : U) :
    Frame σ (↥B.types ⊕ (ProductSlots q (d+2*n) ⊕ ProductSlots q (d+2*n+2*n))) :=
  let literals : Frame σ Bool := (Frame.initial (id : σ → σ)).step fun b => .const b
  literals.withInput.select (Sum.elim (.inl ∘ a.kind u) (Sum.elim
    (.inr ∘ productWires _ (1 : Fin q → Deck (d+2*n))) (.inl ∘ a.source u)))

private theorem rowOperands_size [Fintype σ] (u : U) : (rowOperands B a u).size ≤ 2 := by
  have h := Frame.step_size_le (Frame.initial (id : σ → σ)) (fun b : Bool => .const b) 1
    (fun _ => le_rfl)
  simpa [rowOperands] using h

private theorem rowOperands_eval [Fintype σ] {hd : 1 ≤ d}
    (reads : CandidateReads B enum a input active sites L i slot x hd) (e) (he : active i e) :
    (rowOperands B a (slot e)).eval x = rowInput (L.kind ⟨i,e,he⟩) ((1 : Cube D → Deck (d+2*n)) ∘ enum)
      (fun j => addressAt _ (by omega) ((sites i ((input i).layout.src e)) (enum j))) := by
  funext v
  rcases v with v | (v | v)
  · simpa [rowOperands,rowInput] using congrFun (reads.kinds e he) v
  · simp only [rowOperands,Frame.select_eval,Sum.elim_inr,Sum.elim_inl,Function.comp_apply,
      Frame.withInput_eval_inr,Frame.step_eval,rowInput]
    rfl
  · simpa [rowOperands,rowInput] using congrFun (reads.sources e he) v

/-- Geometric tag of the old pack for a fixed candidate before any deck translation. -/
noncomputable def candidateTag (p : Equiv.Perm (Cube D))
    (word : ProductSample (lattice 1) elliptic (Cube D) n) :
    (input i).layout.Edge → Option ((Cube D → Deck (d+2*n)) × B.Bin) :=
  B.tag input active L.kind L.lift i (p,word,1)

set_option maxHeartbeats 1500000 in
/-- One candidate histogram with its literal integral widths. The emitted circuit depends
only on the stable physical table dimensions and pin names. -/
theorem candidateRow_frames (p : Equiv.Perm (Cube D))
    (word : ProductSample (lattice 1) elliptic (Cube D) n) :
    ∃ C k : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d) (w : ℕ) {U σ : Type*} [Fintype U] [Fintype σ]
      (a : CandidatePins (↥B.types) U σ q (d+2*n+2*n) w),
      ∃ f : Frame σ (((Cube D → Deck (d+2*n)) × B.Bin) × Fin w),
        (let v := Fintype.card U + Fintype.card (Cube D → Deck (d+2*n))*Fintype.card B.Bin
         let r := Nat.clog 2 (Fintype.card B.Bin)
         f.size ≤ 1 + Fintype.card U*(C*(d+1)^k) + (Fintype.card U*r*(2*Fintype.card B.Bin+1) +
           2*(v+1)*laneCost (Nat.clog 2 v) (r+keyWidth q (d+2*n)) w)) ∧
        ∀ {copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
          (active : ∀ i, (input i).layout.Edge → Bool)
          (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
          (L : PreparedBins.Labels B input active sites) (i : Fin copies)
          (slot : (input i).layout.Edge ↪ U) (x : σ → Bool),
          CandidateReads B enum a input active sites L i slot x hd →
          let bin := candidateTag B input active sites L i p word
          (∀ b, SeedIntervals.count (input i).layout bin b < 2^w) → ∀ b,
            value (fun j => f.eval x (b,j)) = SeedIntervals.count (input i).layout bin b := by
  obtain ⟨C,k,rows⟩ := PublicMovedBin.activeMovedBin_frames B enum p word
  refine ⟨2+C,k,?_⟩
  intro d hd w U σ instU instσ a
  obtain ⟨g,hg,sem⟩ := rows d hd
  let row (u : U) := g.subst (rowOperands B a u)
  refine ⟨namedRows enum row (binCode B.Bin) a.live a.width, ?_, ?_⟩
  · have hsize := namedRows_size enum row (binCode B.Bin) a.live a.width
    have hrow (u : U) : (row u).size ≤ (2+C)*(d+1)^k := by
      have h1 : 1 ≤ (d+1)^k := Nat.one_le_pow _ _ (by omega)
      simp only [row, Frame.subst_size,Nat.add_mul]
      exact Nat.add_le_add ((rowOperands_size B a u).trans (Nat.le_mul_of_pos_right _ h1)) hg
    have sum := Finset.sum_le_sum (s := Finset.univ) (fun u _ => hrow u)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at sum
    exact hsize.trans (Nat.add_le_add_right (Nat.add_le_add_left sum 1) _)
  · intro copies P bits K input active sites L i slot x reads bin fits b
    have mask (e) : (bin e).isSome = active i e := sampledBin_mask _ _ _ _ _ _ _ _ _
    apply namedRows_count (input i).layout enum row (binCode B.Bin) a.live a.width bin slot x
      (fun e => (reads.live e).trans (mask e).symm) reads.empty _ _ fits b
    · intro e b hb
      have he : active i e := by rw [←mask e,hb]; rfl
      obtain ⟨z,hz,hval⟩ := sem input active sites L ⟨i,e,he⟩ 1
      have ez : z = b := Option.some.inj (hz.symm.trans hb)
      subst b
      funext j
      rw [show row (slot e) = g.subst (rowOperands B a (slot e)) from rfl,
        Frame.subst_eval,rowOperands_eval B enum a input active sites L i slot x reads e he,hval]
      cases j with
      | inl j => rfl
      | inr b =>
        by_cases h : b = z.2 <;> simp [PublicMovedBin.binWires,h]
    · intro e b hb
      apply reads.widths
      rw [←mask e,hb]
      rfl

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicPopulationBudget
section
/-! # Descriptor-linear population work in the paper's size parameters

The stable cover index grows exponentially with depth. Thus reading the
whole canonical quaternion key costs logarithmically many bits in the tile
count, even when the numerical key space contains many unused words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.AddressCircuit
open scoped Classical

/-- The sort, segmented additions and row masking take at most cubic work per padded lane. -/
theorem laneCost_le (b k w : ℕ) : laneCost b k w ≤ 200*(b+k+w+1)^3 := by
  unfold laneCost
  ring_nf
  omega

/-- The standard width for an expanded-size bound accommodates every bin's
actual width, including a bin containing all active bits. -/
theorem count_fits_expanded {D S w : ℕ} {P : Type*} {bits : P → ℕ} (N : Crossing.Network D P bits)
    {A : Type} (bin : N.Edge → Option A) (total : (∑ e, N.width e) ≤ S)
    (words : Nat.clog 2 (S+1) ≤ w) (a : A) : SeedIntervals.count N bin a < 2^w := by
  rw [SeedIntervals.count_eq_sum]
  have hc : (∑ e, if bin e = some a then N.width e else 0) ≤ ∑ e, N.width e :=
    Finset.sum_le_sum fun _ _ => by split <;> omega
  exact (Nat.lt_succ_of_le (hc.trans total)).trans_le ((Nat.le_pow_clog (by decide) _).trans
    (Nat.pow_le_pow_right (by decide) words))

/-- Cover depth is bounded by the binary logarithm of the actual product tile count. -/
theorem depth_le_clog_tiles (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I] (l : ℕ) :
    l ≤ Nat.clog 2 (Fintype.card (I → Deck l)) + 2 := by
  cases l with
  | zero => omega
  | succ l =>
    cases l with
    | zero => omega
    | succ l =>
      have hp : 2^l ≤ Fintype.card (Deck (l+2)) := by
        rw [← Nat.card_eq_fintype_card,deck_card,tileCount_eq]
        exact (Nat.pow_le_pow_left (by decide : 2 ≤ 7^3) _).trans
          (Nat.le_mul_of_pos_right _ tileCount_two_bounds.1)
      have hs : Fintype.card (Deck (l+2)) ≤ Fintype.card (I → Deck (l+2)) :=
        Fintype.card_le_of_injective (Function.const I) Function.const_injective
      have h := Nat.clog_mono_right 2 (hp.trans hs)
      rw [Nat.clog_pow _ _ (by decide)] at h
      exact Nat.add_le_add_right h 2

/-- For fixed motion costs, number of factors and relative bins, the exact batch cost is
linear in reserved descriptors plus tiles, times a polynomial in the logarithm of the
expanded bound and tile count. The expanded bound covers all rows and their word values. -/
theorem jointCost_polylog (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I] (q bins C e : ℕ) :
    ∃ A p : ℕ, ∀ (d l w rows S : ℕ), d ≤ l → rows ≤ S → w ≤ Nat.clog 2 (S+1) →
      let V := Fintype.card (I → Deck l)
      let v := rows + V*bins
      let r := Nat.clog 2 bins
      1 + rows*(C*(d+1)^e) + (rows*r*(2*bins+1) + 2*(v+1)*laneCost (Nat.clog 2 v) (r+keyWidth q l) w) ≤
        (rows+V+1)*A*(Nat.clog 2 (S+V+2)+1)^p := by
  let r := Nat.clog 2 bins
  let K := Nat.clog 2 (bins+1) + r + 270*q + 4
  let A := 1 + C*3^e + r*(2*bins+1) + 400*(bins+1)*K^3
  refine ⟨A,max 3 e,?_⟩
  intro d l w rows S hd hrows hw V v
  let L := Nat.clog 2 (S+V+2)+1
  let N := rows+V+1
  have hL : 1 ≤ L := Nat.le_add_left _ _
  have depth := depth_le_clog_tiles I l
  have hvol := Nat.clog_mono_right 2 (show V ≤ S+V+2 by omega)
  have hdep : l+1 ≤ 3*L := by change l ≤ Nat.clog 2 V + 2 at depth; dsimp [L]; omega
  have hword : w ≤ L := by
    exact hw.trans ((Nat.clog_mono_right 2 (by omega : S+1 ≤ S+V+2)).trans (Nat.le_succ _))
  have count : v ≤ (bins+1)*(S+V+2) := by dsimp [v]; nlinarith only [hrows]
  have sort : Nat.clog 2 v ≤ Nat.clog 2 (bins+1) + Nat.clog 2 (S+V+2) := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    exact count.trans (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _))
  have hkey : keyWidth q l ≤ 270*q*L := by
    change q*(30*(l+1)*3) ≤ _
    calc
      _ = 90*q*(l+1) := by ring
      _ ≤ 90*q*(3*L) := Nat.mul_le_mul_left _ hdep
      _ = _ := by ring
  have words : Nat.clog 2 v+(r+keyWidth q l)+w+1 ≤ K*L := by
    have hs := Nat.le_mul_of_pos_right (Nat.clog 2 (bins+1)) hL
    have hr := Nat.le_mul_of_pos_right r hL
    have hx : Nat.clog 2 (S+V+2) ≤ L := Nat.le_succ _
    simp only [K,Nat.add_mul]
    omega
  have hc : laneCost (Nat.clog 2 v) (r+keyWidth q l) w ≤ 200*(K*L)^3 :=
    (laneCost_le ..).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left words _))
  have hpad : v+1 ≤ N*(bins+1) := by dsimp [N,v]; nlinarith
  have hrow : rows ≤ N := by dsimp [N]; omega
  have hn : 1 ≤ N := Nat.le_add_left _ _
  have hbase : d+1 ≤ 3*L := (Nat.add_le_add_right hd 1).trans hdep
  have hE : L^e ≤ L^(max 3 e) := Nat.pow_le_pow_right hL (le_max_right ..)
  have h3 : L^3 ≤ L^(max 3 e) := Nat.pow_le_pow_right hL (le_max_left ..)
  have h1 : 1 ≤ L^(max 3 e) := Nat.one_le_pow _ _ hL
  have hrun : rows*(C*(d+1)^e) ≤ N*(C*3^e)*L^(max 3 e) := by
    calc
      _ ≤ N*(C*(3*L)^e) := Nat.mul_le_mul hrow (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _))
      _ = N*(C*3^e)*L^e := by rw [mul_pow]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hE
  have htag : rows*r*(2*bins+1) ≤ N*(r*(2*bins+1))*L^(max 3 e) := by
    calc
      _ ≤ N*r*(2*bins+1) := by gcongr
      _ = N*(r*(2*bins+1))*1 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h1
  have hsort : 2*(v+1)*laneCost (Nat.clog 2 v) (r+keyWidth q l) w ≤
      N*(400*(bins+1)*K^3)*L^(max 3 e) := by
    calc
      _ ≤ 2*(N*(bins+1))*(200*(K*L)^3) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hpad) hc
      _ = N*(400*(bins+1)*K^3)*L^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h3
  have hone : 1 ≤ N*L^(max 3 e) := by simpa only [one_mul] using Nat.mul_le_mul hn h1
  change 1 + rows*(C*(d+1)^e) + (rows*r*(2*bins+1) + _) ≤ N*A*L^(max 3 e)
  calc
    _ ≤ N*L^(max 3 e) + N*(C*3^e)*L^(max 3 e) +
        (N*(r*(2*bins+1))*L^(max 3 e) + N*(400*(bins+1)*K^3)*L^(max 3 e)) :=
      Nat.add_le_add (Nat.add_le_add hone hrun) (Nat.add_le_add htag hsort)
    _ = N*A*L^(max 3 e) := by dsimp only [A]; ring

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicPopulationJoint
section
/-! # Whole-pack motions and the actual combined integer populations

At each cover level the single frame below handles any legal vector of
per-pack motion choices and shifts and any widths of the named old cables.
Its output is the true integral `jointBin` population used to allocate pools.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.Frame Cover.AddressCircuit Epoch Crossing Packing PackMotions Hecke
open ParseBatchSort
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D q n d w copies : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
    {M U σ : Type*} [Fintype M] [DecidableEq M] [Fintype U] [Fintype σ]
    (perm : M → Equiv.Perm (Cube D)) (word : M → ProductSample (lattice 1) elliptic (Cube D) n)

variable {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
    (active : ∀ i, (input i).layout.Edge → Bool)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
    (L : PreparedBins.Labels B input active sites)
    (pick : Fin copies → M) (shift : Fin copies → Cube D → Deck (d+2*n))

/-- Tags of the disjoint-union network under the chosen whole-pack motions. -/
noncomputable def jointTags : (parallelPacks input).layout.Edge → Option ((Cube D → Deck (d+2*n)) × B.Bin) :=
  jointBin input (B.tag (d := d+2*n) input active L.kind L.lift)
    (fun i => (perm (pick i),word (pick i),shift i))

omit [Fintype M] [DecidableEq M] in
/-- The true joint tag is present precisely on a positive charged input cable. -/
theorem jointTags_mask (e : (parallelPacks input).layout.Edge) :
    (jointTags B perm word input active sites L pick shift e).isSome = active e.1 e.2 :=
  sampledBin_mask _ _ _ _ _ _ _ _ _

variable (a : JointPins (↥B.types) M U σ q (d+2*n) (d+2*n+2*n) w copies)

/-- A complete population circuit with the already constructed finite-motion row classifier. -/
noncomputable def jointFrame (f : Frame (M ⊕ (↥B.types ⊕
    (ProductSlots q (d+2*n) ⊕ ProductSlots q (d+2*n+2*n)))) (ProductSlots q (d+2*n) ⊕ B.Bin)) :
    Frame σ (((Cube D → Deck (d+2*n)) × B.Bin) × Fin w) :=
  namedRows (I := Cube D) (U := U) (B := B.Bin) (σ := σ) (q := q) (l := d+2*n)
    (r := Nat.clog 2 (Fintype.card B.Bin)) (w := w) enum (fun u => f.subst (Frame.initial (a.dispatch u))) (binCode B.Bin) a.live a.width

set_option maxHeartbeats 1500000 in
/-- Finite-motion dispatch and sparse accumulation give the exact moved
histogram, with one named row per old cable and one query per legal seed. -/
theorem joint_frames :
    ∃ C p : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d) (w copies : ℕ) {U σ : Type*} [Fintype U] [Fintype σ]
      (a : JointPins (↥B.types) M U σ q (d+2*n) (d+2*n+2*n) w copies),
      ∃ f : Frame σ (((Cube D → Deck (d+2*n)) × B.Bin) × Fin w),
        (let v := Fintype.card U + Fintype.card (Cube D → Deck (d+2*n))*Fintype.card B.Bin
         let r := Nat.clog 2 (Fintype.card B.Bin)
         f.size ≤ 1 + Fintype.card U*(C*(d+1)^p) + (Fintype.card U*r*(2*Fintype.card B.Bin+1) +
           2*(v+1)*laneCost (Nat.clog 2 v) (r+keyWidth q (d+2*n)) w)) ∧
        ∀ {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
          (active : ∀ i, (input i).layout.Edge → Bool)
          (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
          (L : PreparedBins.Labels B input active sites) (slot : (parallelPacks input).layout.Edge ↪ U)
          (pick : Fin copies → M) (shift : Fin copies → Cube D → Deck (d+2*n)) (x : σ → Bool),
          JointReads B enum a input active sites L slot pick shift x hd →
          let bin := jointTags B perm word input active sites L pick shift
          (∀ b, SeedIntervals.count (parallelPacks input).layout bin b < 2^w) → ∀ b,
            value (fun j => f.eval x (b,j)) = SeedIntervals.count (parallelPacks input).layout bin b := by
  obtain ⟨C,p,rows⟩ := PublicMovedBin.activeMotionBin_frames B enum perm word
  refine ⟨C,p,?_⟩
  intro d hd w copies U σ instU instσ a
  obtain ⟨g,hg,sem⟩ := rows d hd
  let row (u : U) : Frame σ (ProductSlots q (d+2*n) ⊕ B.Bin) := g.subst (Frame.initial (a.dispatch u))
  refine ⟨jointFrame B enum a g, ?_, ?_⟩
  · have bound := namedRows_size (l := d+2*n) (q := q) (B := B.Bin) enum row (binCode B.Bin) a.live a.width
    have each (u : U) : (row u).size ≤ C*(d+1)^p := by simpa [row] using hg
    have sum := Finset.sum_le_sum (s := Finset.univ) (fun u _ => each u)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at sum
    exact bound.trans (Nat.add_le_add_right (Nat.add_le_add_left sum 1) _)
  · intro P bits K input active sites L slot pick shift x reads bin fits b
    let N := (parallelPacks input).layout
    have mask (e : N.Edge) : (bin e).isSome = active e.1 e.2 :=
      jointTags_mask B perm word input active sites L pick shift e
    refine namedRows_count (l := d+2*n) (q := q) (B := B.Bin) N enum row (binCode B.Bin) a.live a.width bin slot x
      (fun e => (reads.live e).trans (mask e).symm) reads.empty ?_ ?_ fits b
    · intro e c hc
      let z : Active input active := ⟨e.1,e.2,by rw [←mask e,hc]; rfl⟩
      obtain ⟨v,hv,he⟩ := sem input active sites L z (pick z.1) (shift z.1)
      have ec : v = c := Option.some.inj (hv.symm.trans hc)
      subst c
      have source : (Frame.initial (a.dispatch (slot e))).eval x = x ∘ a.dispatch (slot e) :=
        funext (Frame.initial_eval _ _)
      have selected := reads.dispatch_value B enum a input active sites L slot pick shift x z
      change x ∘ a.dispatch (slot e) = _ at selected
      funext j
      rw [show row (slot e) = g.subst (Frame.initial (a.dispatch (slot e))) from rfl,
        Frame.subst_eval,source,selected]
      apply (congrFun he j).trans
      rcases j with j | b
      · rfl
      · by_cases equal : b = v.2 <;> simp [PublicMovedBin.binWires,equal]
    · intro e c hc
      exact reads.widths ⟨e.1,e.2,by rw [← mask e,hc]; rfl⟩

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicPopulationMovedRows
section
/-! # Moved bin addresses at the original public cable names

The prefix allocator reads the moved address at its stable cable number.
All rows of one pack use the same candidate and translation inputs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.Frame Cover.AddressCircuit Epoch Crossing Packing PackMotions Hecke
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D q n : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
    {M U σ : Type*} [Fintype M] [DecidableEq M] [Fintype U] [Fintype σ]
    (perm : M → Equiv.Perm (Cube D)) (word : M → ProductSample (lattice 1) elliptic (Cube D) n)

/-- A batch of chosen-motion addresses, prior to sorting or interval matching.
The address returned on each active edge is its actual sampled bin. -/
theorem jointRows_frames :
    ∃ C p : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d) (w copies : ℕ) {U σ : Type*} [Fintype U] [Fintype σ]
      (a : JointPins (↥B.types) M U σ q (d+2*n) (d+2*n+2*n) w copies),
      ∃ f : Frame σ (U × (ProductSlots q (d+2*n) ⊕ B.Bin)),
        f.size ≤ 1 + Fintype.card U*(C*(d+1)^p) ∧
        ∀ {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
          (active : ∀ i, (input i).layout.Edge → Bool)
          (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
          (L : PreparedBins.Labels B input active sites) (slot : (parallelPacks input).layout.Edge ↪ U)
          (pick : Fin copies → M) (shift : Fin copies → Cube D → Deck (d+2*n)) (x : σ → Bool),
          JointReads B enum a input active sites L slot pick shift x hd → ∀ z : Active input active,
            ∃ b, B.tag input active L.kind L.lift z.1 (perm (pick z.1),word (pick z.1),shift z.1) z.2.val = some b ∧
            ∀ j, f.eval x (slot ⟨z.1,z.2.val⟩,j) = PublicMovedBin.binWires B enum b j := by
  obtain ⟨C,p,rows⟩ := PublicMovedBin.activeMotionBin_frames B enum perm word
  refine ⟨C,p,?_⟩
  intro d hd w copies U σ instU instσ a
  obtain ⟨g,hg,sem⟩ := rows d hd
  let row (u : U) : Frame σ (ProductSlots q (d+2*n) ⊕ B.Bin) := g.subst (Frame.initial (a.dispatch u))
  obtain ⟨all,hall,he⟩ := exists_parallelFrames row
  refine ⟨all.select (fun uj => ⟨uj.1,uj.2⟩),?_,?_⟩
  · have h (u : U) : (row u).size ≤ C*(d+1)^p := by simpa [row] using hg
    have sum := Finset.sum_le_sum (s := Finset.univ) (fun u _ => h u)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at sum
    simpa only [Frame.select_size] using hall.trans (Nat.add_le_add_left sum 1)
  · intro P bits K input active sites L slot pick shift x reads z
    obtain ⟨b,hb,bit⟩ := sem input active sites L z (pick z.1) (shift z.1)
    refine ⟨b,hb,fun j => ?_⟩
    let u := slot ⟨z.1,z.2.val⟩
    have source : (Frame.initial (a.dispatch u)).eval x = x ∘ a.dispatch u := funext (Frame.initial_eval _ _)
    simp only [Frame.select_eval,he,row,Frame.subst_eval]
    rw [source,reads.dispatch_value B enum a input active sites L slot pick shift x z]
    exact congrFun bit j

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicPopulationJointKeys
section
/-! # Numeric interval-directory input for the chosen whole-pack motions -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.Frame Cover.AddressCircuit Epoch Crossing Packing PackMotions Hecke
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D q n : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
    {M : Type*} [Fintype M] [DecidableEq M] (perm : M → Equiv.Perm (Cube D))
    (word : M → ProductSample (lattice 1) elliptic (Cube D) n)

/-- Every active named old cable presents its true numeric moved-bin address
to the directory. The stage preserves all raw endpoint, width, and activity
wires, so they can be used alongside this key for cutting and scattering. -/
theorem jointAddress_frames :
    ∃ C p : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d) (w copies : ℕ) {U σ : Type*} [Fintype U] [Fintype σ]
      (a : JointPins (↥B.types) M U σ q (d+2*n) (d+2*n+2*n) w copies),
      let r := Nat.clog 2 (Fintype.card B.Bin)
      ∃ f : Frame σ (σ ⊕ U × Fin (r+keyWidth q (d+2*n))),
        f.size ≤ 1 + Fintype.card U*(C*(d+1)^p) + Fintype.card U*r*(2*Fintype.card B.Bin+1) ∧
        (∀ x j, f.eval x (.inl j) = x j) ∧
        ∀ {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
          (active : ∀ i, (input i).layout.Edge → Bool)
          (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
          (L : PreparedBins.Labels B input active sites) (slot : (parallelPacks input).layout.Edge ↪ U)
          (pick : Fin copies → M) (shift : Fin copies → Cube D → Deck (d+2*n)) (x : σ → Bool),
          JointReads B enum a input active sites L slot pick shift x hd →
          Represents (addressedPins a.live a.width) (parallelPacks input).layout
            (jointTags B perm word input active sites L pick shift) slot
            (addressCode enum (binCode B.Bin)) (f.eval x) := by
  obtain ⟨C,p,make⟩ := jointRows_frames B enum perm word
  refine ⟨C,p,?_⟩
  intro d hd w copies U σ instU instσ a r
  obtain ⟨rows,hsize,values⟩ := make d hd w copies a
  let code := binCode B.Bin
  refine ⟨addressFrame code rows,(addressFrame_size _ _).trans (Nat.add_le_add_right hsize _),
    addressFrame_input _ _,?_⟩
  intro P bits K input active sites L slot pick shift x reads
  let tags := jointTags B perm word input active sites L pick shift
  have mask (e : (parallelPacks input).layout.Edge) : (tags e).isSome = active e.1 e.2 :=
    jointTags_mask B perm word input active sites L pick shift e
  refine addressFrame_represents enum code rows (parallelPacks input).layout tags slot a.live a.width x
    (fun e => (reads.live e).trans (mask e).symm) reads.empty ?_ ?_
  · intro e b hb
    let z : Active input active := ⟨e.1,e.2,by rw [← mask e,hb]; rfl⟩
    obtain ⟨c,hc,fields⟩ := values input active sites L slot pick shift x reads z
    have eq : c = b := Option.some.inj (hc.symm.trans hb)
    subst b
    refine ⟨fun j => fields (.inl j),fun b => ?_⟩
    have field : rows.eval x (slot e,.inr b) = PublicMovedBin.binWires B enum c (.inr b) := fields _
    rw [field]
    simp [PublicMovedBin.binWires]
  · intro e b hb
    exact reads.widths ⟨e.1,e.2,by rw [← mask e,hb]; rfl⟩

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicPopulationCandidates
section
/-! # Finite bank of candidate histograms for one pack

The complete finite motion catalog is evaluated on the same reserved rows.
Candidate planes are wired into the factor order used by the deck selector.
Their total size is linear in rows and actual tiles times a polylogarithmic
factor, with the catalog held fixed before any input dimensions are chosen.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.Frame Cover.AddressCircuit Epoch Crossing Packing PackMotions Hecke ParseBatchSort
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D q n m : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
    (perm : Fin m → Equiv.Perm (Cube D)) (word : Fin m → ProductSample (lattice 1) elliptic (Cube D) n)

set_option maxHeartbeats 1500000 in
/-- All finite candidate arrays for one pack before posttranslation. The histogram at the
deck selector's product address is the actual count at the corresponding geometric seed. -/
theorem candidate_frames :
    ∃ A p : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d) (w : ℕ) {U σ : Type*} [Fintype U] [Fintype σ]
      (a : CandidatePins (↥B.types) U σ q (d+2*n+2*n) w),
      ∃ f : Frame σ (Fin m × B.Bin × (Fin q → Deck (d+2*n)) × Fin w),
        (∀ T : ℕ, Fintype.card U ≤ T → w ≤ Nat.clog 2 (T+1) →
          let V := Fintype.card (Cube D → Deck (d+2*n))
          f.size ≤ (Fintype.card U+V+1)*A*(Nat.clog 2 (T+V+2)+1)^p) ∧
        ∀ {copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
          (active : ∀ i, (input i).layout.Edge → Bool)
          (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
          (L : PreparedBins.Labels B input active sites) (i : Fin copies)
          (slot : (input i).layout.Edge ↪ U) (x : σ → Bool),
          CandidateReads B enum a input active sites L i slot x hd →
          let bin := fun j => candidateTag B input active sites L i (perm j) (word j)
          (∀ j b, SeedIntervals.count (input i).layout (bin j) b < 2^w) →
          ∀ j b (g : Fin q → Deck (d+2*n)),
            value (fun k => f.eval x (j,b,g,k)) =
              SeedIntervals.count (input i).layout (bin j) (g ∘ enum.symm,b) := by
  choose C e all using fun j => candidateRow_frames B enum (perm j) (word j)
  let c := Finset.univ.sup C
  let k := Finset.univ.sup e
  obtain ⟨A,p,hpoly⟩ := jointCost_polylog (Cube D) q (Fintype.card B.Bin) c k
  refine ⟨m*A+1,p,?_⟩
  intro d hd w U σ instU instσ a
  choose f size he using fun j => all j d hd w a
  obtain ⟨batch,hbatch,eval⟩ := exists_parallelFrames f
  let output (j : Fin m × B.Bin × (Fin q → Deck (d+2*n)) × Fin w) :
      Σ _ : Fin m, ((Cube D → Deck (d+2*n)) × B.Bin) × Fin w :=
    Sigma.mk j.1 ((j.2.2.1 ∘ enum.symm,j.2.1),j.2.2.2)
  refine ⟨batch.select output, ?_, ?_⟩
  · intro T hT hw V
    let R := Fintype.card U+V+1
    let W := (Nat.clog 2 (T+V+2)+1)^p
    have each (j : Fin m) : (f j).size ≤ R*A*W := by
      have row := size j
      have factor : C j*(d+1)^(e j) ≤ c*(d+1)^k :=
        Nat.mul_le_mul (Finset.le_sup (Finset.mem_univ j))
          (Nat.pow_le_pow_right (by omega) (Finset.le_sup (Finset.mem_univ j)))
      apply row.trans
      apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ factor) 1) _)
      exact hpoly d (d+2*n) w (Fintype.card U) T (by omega) hT hw
    have sum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => each j)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
    have hR : 1 ≤ R := Nat.le_add_left _ _
    have hW : 1 ≤ W := Nat.one_le_pow _ _ (Nat.le_add_left _ _)
    change batch.size ≤ R*(m*A+1)*W
    calc
      _ ≤ 1 + m*(R*A*W) := hbatch.trans (Nat.add_le_add_left sum 1)
      _ ≤ R*W + m*(R*A*W) := Nat.add_le_add_right (by simpa only [one_mul] using Nat.mul_le_mul hR hW) _
      _ = _ := by ring
  · intro copies P bits K input active sites L i slot x reads bin fits j b g
    simp only [Frame.select_eval,output,eval]
    exact he j input active sites L i slot x reads (fits j) (g ∘ enum.symm,b)

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDescriptorInputs
section
/-! # Source words for every cut of an actual pack

The cable table uses sparse stable names. Its physical representative has only the occupied
cables, ordered by their row IDs. Combining the stable offsets, scattered band endpoints
and the frozen-tail rule supplies each of the four inputs of the clipping circuit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CutCircuit

open Crossing Shortening Shortening.SeedIntervals ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D M : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (slot : N.Edge ↪ Fin M) {A : Type} (bin : N.Edge → Option A)

/-- The bin labeling transported to the physical dense presentation. -/
noncomputable def denseBin : (Names.denseLayout N slot).Edge → Option A :=
  bin ∘ (Names.denseSlot N slot).symm

/-- The public sparse ID is retained when the real cables are relabeled by dense rank. -/
noncomputable def denseRows : (Names.denseLayout N slot).Edge ↪ Fin M :=
  (Names.denseSlot N slot).symm.toEmbedding.trans slot

/-- No bin width changes when a physical layout is reordered. -/
theorem dense_count (a : A) :
    count (Names.denseLayout N slot) (denseBin N slot bin) a = count N bin a := by
  classical
  rw [count_eq_sum,count_eq_sum,← (Names.denseSlot N slot).sum_comp]
  apply Finset.sum_congr rfl
  intro e _
  change (if bin ((Names.denseSlot N slot).symm (Names.denseSlot N slot e)) = some a
      then (Names.denseLayout N slot).width (Names.denseSlot N slot e) else 0) = _
  rw [Equiv.symm_apply_apply]
  split_ifs
  · exact Names.width_slot N _ _ e
  · rfl

/-- Sparse occupied/charged input rows represent the reordered physical layout as well. -/
theorem dense_represents {σ : Type*} {k w : ℕ} (p : PublicPopulation.Pins (Fin M) σ k w)
    (code : A ↪ Fin (2^k)) (x : σ → Bool) (h : PublicPopulation.Represents p N bin slot code x) :
    PublicPopulation.Represents p (Names.denseLayout N slot) (denseBin N slot bin)
      (denseRows N slot) code x where
  active e := h.active _
  absent u hu := h.absent u (fun ⟨e,he⟩ => hu ⟨Names.denseSlot N slot e,by
    simpa [denseRows] using he⟩)
  address e a he := h.address _ a he
  width e a he := (h.width _ a he).trans (by
    obtain ⟨f,rfl⟩ := (Names.denseSlot N slot).surjective e
    rw [Equiv.symm_apply_apply]
    exact (Names.width_slot N _ _ f).symm)

/-- Both charged and frozen rows produce one actual cut descriptor in public ID order. -/
noncomputable def liveDescriptor [NeZero D] (perm : Fin D → Equiv.Perm A) (m : ℕ)
    (names : A → ℕ) (e : N.Edge) (b : Band D) : CutDescriptor :=
  let L := Names.denseLayout N slot
  let c := Names.denseSlot N slot e
  match hb : bin e with
  | none => frozenDescriptor L 0 c b
  | some a => descriptor L (denseBin N slot bin) perm m names
      (⟨c,by simpa [c,denseBin] using hb⟩ : {c // denseBin N slot bin c = some a}) b

/-- An uncharged physical cable uses the intact tail descriptor. -/
theorem live_frozen [NeZero D] (perm : Fin D → Equiv.Perm A) (m : ℕ) (names : A → ℕ)
    (e : N.Edge) (h : bin e = none) (b : Band D) :
    liveDescriptor N slot bin perm m names e b =
      frozenDescriptor (Names.denseLayout N slot) 0 (Names.denseSlot N slot e) b := by
  unfold liveDescriptor
  split
  · rfl
  · rename_i a ha
    cases h.symm.trans ha

/-- A charged physical cable receives the descriptor of its actual labeled bin. -/
theorem live_charged [NeZero D] (perm : Fin D → Equiv.Perm A) (m : ℕ) (names : A → ℕ)
    (e : N.Edge) (a : A) (h : bin e = some a) (b : Band D) :
    liveDescriptor N slot bin perm m names e b =
      descriptor (Names.denseLayout N slot) (denseBin N slot bin) perm m names
        (⟨Names.denseSlot N slot e,by simpa only [denseBin,Function.comp_apply,Equiv.symm_apply_apply] using h⟩ :
          {c // denseBin N slot bin c = some a}) b := by
  unfold liveDescriptor
  split
  · rename_i ha
    cases ha.symm.trans h
  · rename_i a' ha
    obtain rfl := Option.some.inj (h.symm.trans ha)
    rfl

/-- The offset of a live cable plus its own width fits in its bin. -/
theorem offset_width_le (a : A) (e : N.Edge) (h : bin e = some a) :
    cableOffset N bin a e + N.width e ≤ count N bin a := by
  classical
  rw [cableOffset_eq_sum,count_eq_sum]
  have hsingle : N.width e = ∑ f : N.Edge, if f = e then N.width f else 0 := by simp
  conv_lhs => rhs; rw [hsingle]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro f _
  by_cases he : f = e
  · subst f
    simp [h]
  · by_cases hb : bin f = some a <;> by_cases ht : cableName N f < cableName N e <;> simp [he,hb,ht]

/-- No cut extends past the input bin, including when one of its direction pools is empty. -/
theorem bandEnd_le {D : ℕ} (n : ℕ) (take : Fin D → ℕ) (h : ∀ d, take d ≤ n/D)
    (b : Band D) (r : Bool) : PoolCircuit.bandEnd n (n/D) take b r ≤ n := by
  have hD : D*(n/D) ≤ n := by simpa only [Nat.mul_comm] using Nat.div_mul_le_self n D
  have hx (k : ℕ) (hk : k ≤ D) : k*(n/D) ≤ n := (Nat.mul_le_mul_right _ hk).trans hD
  have hs (d : Fin D) : d.val*(n/D)+take d ≤ n :=
    (Nat.add_le_add_left (h d) _).trans ((Nat.succ_mul d.val (n/D)) ▸ hx _ d.isLt)
  rcases b with _ | ⟨d,t⟩
  · cases r
    · exact hD
    · exact le_rfl
  · cases t <;> cases r
    · exact hs d
    · exact hx _ d.isLt
    · exact hx _ d.isLt.le
    · exact hs d

/-- Every live row fits the word width whenever bin totals and individual cable widths fit. -/
theorem live_fits [NeZero D] (perm : Fin D → Equiv.Perm A) (m w : ℕ) (names : A → ℕ)
    (fit : ∀ a, count N bin a < 2^w) (e : N.Edge) (he : N.width e < 2^w) (b : Band D) :
    let d := liveDescriptor N slot bin perm m names e b
    d.start + d.width < 2^w ∧ d.lo < 2^w ∧ d.hi < 2^w := by
  let L := Names.denseLayout N slot
  let c := Names.denseSlot N slot e
  let f := denseBin N slot bin
  have hw : L.width c = N.width e := Names.width_slot N _ _ e
  cases hb : bin e with
  | none =>
    dsimp only
    rw [live_frozen N slot bin perm m names e hb b]
    change 0 + L.width c < 2^w ∧ 0 < 2^w ∧ (if b.isNone then L.width c else 0) < 2^w
    rw [Nat.zero_add,hw]
    exact ⟨he,Nat.two_pow_pos _,by split <;> first | exact he | exact Nat.two_pow_pos _⟩
  | some a =>
    have ha : f c = some a := by simpa only [f,c,denseBin,Function.comp_apply,Equiv.symm_apply_apply] using hb
    have hc : count L f a < 2^w := (dense_count N slot bin a).trans_lt (fit a)
    let cuts := bandCuts (count L f a) (count L f a / D) (take L f perm m a) b
    dsimp only
    rw [live_charged N slot bin perm m names e a hb b]
    change cableOffset L f a c + L.width c < 2^w ∧ cuts.1 < 2^w ∧ cuts.2 < 2^w
    exact ⟨(offset_width_le L f a c ha).trans_lt hc,
      (bandEnd_le _ _ (take_le L f perm m a) b false).trans_lt hc,
      (bandEnd_le _ _ (take_le L f perm m a) b true).trans_lt hc⟩

end Packing.CutCircuit

end BorderVNP
end Computability
end OAI
end
end
end

-- CLEAN MODULE OAI.Computability.BorderVNP.DiagonalPhysicalMeanOwner
section


/-! # The public cell placement and native owner used for each diagonal path -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.PacketPlacement

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical
open scoped Classical

variable {D n d b h K : ℕ} {Team C A P : Type} {bits : P → ℕ}
variable [Fintype C] [DecidableEq C] [Fintype A]

/-- The public placement selects its actual padded wire slots and its first-minimum
team for every possible selector tuple. The equivalence numbers physical teams
in exactly the order in which the native assignment scans them. -/
noncomputable def ofNativeMean {r : ℕ} (number : Fin (r+1) ≃ Team) (s : ℕ)
    (N : Network D P bits) (cell : N.Site → C) (recv : A → C) (w : A → ℕ)
    {m : ℕ} (ord : N.CrossingEdge cell ≃ Fin m) (cs : List C) (hn : cs.Nodup)
    (cover : cs.toFinset = Finset.univ) (hd : 0 < d) (hb : 0 < h*b) {W : ℝ} {M : ℕ}
    (budget : PackedLabelBudget N cell recv w W M (d^(n+1))) : PacketPlacement Team n d b h K N :=
  ofMean N cell recv w ord cs hn cover hd hb budget
    (fun u g => number (greedyOwner r b s (meanPackedLabel N cell recv w cs n d hd) recv w u g))

omit [Fintype C] [DecidableEq C] in
/-- Reindexing the cells of a packed network to the native directory preserves the
declared symbol weights and therefore every greedy owner. -/
theorem greedyOwner_reindex {r blocks s : ℕ} {C' : Type} (cells : C ≃ C') (label : C → Label (n+1) d)
    (recv : A → C) (w : A → ℕ) (select : Packet n d blocks → Selector n K h) (g : Fin d) :
    greedyOwner r b s (label ∘ cells.symm) (cells ∘ recv) w select g = greedyOwner r b s label recv w select g := by
  let decl : LengthDeclaration n d := (chosen b s select,subtotals itemRow (crossCount b s select) (chosen b s select))
  apply congrArg (fun f : ℕ → ℕ => TeamNative.owner r f g.val) (a₁ := declarationWeight blocks b K h decl _ _ w)
  funext k
  simp [declarationWeight,incomingWidth,decl]

/-- The owner used by the diagonal path sum has exactly the team number read from the
native owner table after the unique passing length declaration is scheduled. -/
theorem ofNativeMean_owner_stored {l : GroupWeights.Layout} {teams : TeamNative.Layout}
    (number : Fin (teams.r+1) ≃ Team) (s : ℕ) (N : Network D P bits)
    (cell : N.Site → C) (recv : A → C) (w : A → ℕ) (cells : C ≃ Fin l.cells) {m : ℕ}
    (ord : N.CrossingEdge cell ≃ Fin m) (cs : List C) (hn : cs.Nodup) (cover : cs.toFinset = Finset.univ)
    (hd : 0 < l.groups) (hb : 0 < h*b) {W : ℝ} {M : ℕ}
    (budget : PackedLabelBudget N cell recv w W M (l.groups^(n+1)))
    {orig mem : ℕ → ℕ} (sched : GroupWeights.ScheduleResult l teams orig mem)
    (select : Packet n l.groups (blocksFor W (h*b) (l.groups^(n+1))) → Selector n K h)
    {decl : LengthDeclaration n l.groups} (pass : passesLengths b s select decl)
    (image : GroupWeights.PhysicalImage l orig (blocksFor W (h*b) (l.groups^(n+1))) b K h decl
      (meanPackedLabel N cell recv w cs n l.groups hd ∘ cells.symm) (cells ∘ recv) w)
    (g : Fin l.groups) :
    let placement : PacketPlacement Team n l.groups b h K N := ofNativeMean number s N cell recv w ord cs hn cover hd hb budget
    mem (teams.owners+g.val) = (number.symm (placement.team select g)).val := by
  intro placement
  have eq := greedyOwner_stored sched select pass _ _ _ image g
  rw [greedyOwner_reindex cells] at eq
  simpa only [placement,ofNativeMean,ofMean,Equiv.symm_apply_apply] using eq

end Diagonal.CellEntries.PacketPlacement

end BorderVNP
end Computability
end OAI
end
