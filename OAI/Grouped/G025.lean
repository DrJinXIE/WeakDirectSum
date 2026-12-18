module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Grouped.G008
public import OAI.Fused.B0285x1
public import OAI.Grouped.G012
public import OAI.Grouped.G013
public import OAI.Grouped.G002
public import OAI.Grouped.G001
public import OAI.Compact.P032
public import OAI.Grouped.G004
public import OAI.Grouped.G009
public import OAI.Grouped.G017
public import OAI.Grouped.G021
public import OAI.Compact.P031
public import OAI.Grouped.G024
public import OAI.Grouped.G011
public import OAI.Grouped.G019
public import OAI.Grouped.G015
public import OAI.Grouped.G018
public import OAI.Grouped.G020
public import OAI.Grouped.G006
public import Mathlib.Algebra.BigOperators.Intervals
public import OAI.Fused.B0076x4
public import OAI.Fused.B0293x0
public import OAI.Compact.P002
public import OAI.Compact.P027
public import OAI.Compact.P064

@[expose] public section

-- CLEAN MODULE OAI.Compact.P073
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.CoverPlacedTileFrame
section


/-!
# Computing the tile of a moved relative pattern

Given the deep tile address, two parallel frames compute the motion correction and
the shallower residue used to select a displacement. Their product is the geometric
placement. The polynomial gate bound depends on the motion and its clearing exponent
and works for every displacement table at every depth.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open RationalHitting BorderVNP.StackFrame
open VPVNP.VerifierNetwork (Frame)

/-- Polynomial gate bound for the actual relative-pattern placement, uniform over
arbitrary fixed displacements on the finite low-residue domain. -/
theorem placedTile_frames {g : Cover.Frame.SL} {a : ℕ} (hg : Cover.Frame.Clears g a) :
    ∃ C e : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d) (offset : Deck (1+2*a) → Deck (d+2*a)),
      ∃ f : Frame (Slots (width (d+2*a+2*a))) (Slots (width (d+2*a))),
        f.size ≤ C*(d+1)^e ∧ ∀ x, f.eval (deckWires _ x) =
          deckWires _ (Cover.Frame.placedTile hg hd offset x) := by
  obtain ⟨M,m,hM⟩ := motionDeck_frames hg
  obtain ⟨R,r,hR⟩ := deckReduction_frames
  obtain ⟨U,u,hU⟩ := deckMul_frames
  let k := 1+2*a
  let A := Fintype.card (Deck k)
  let out : TimeBound := TimeBound.variable + .const (2*a)
  let deep : TimeBound := out + .const (2*a)
  let lookup : TimeBound := .const (A*(9*width k+2)) + .const (90*(2*A+1)) * out
  let bound : TimeBound := (.const M * out^m + (.const R * deep^r + lookup)) + .const U * out^u
  obtain ⟨C,e,_,_,hC⟩ := bound.growth
  refine ⟨C,e,?_⟩
  intro d hd offset
  let l := d+2*a
  let z := l+2*a
  have hk : k ≤ z := by dsimp [k,z,l]; omega
  have hl : 1 ≤ l := by dsimp [l]; omega
  obtain ⟨move,hm,hmove⟩ := hM l
  obtain ⟨low,hr,hlow⟩ := hR z k hk
  obtain ⟨table,ht,htable⟩ := offsetFrame k l offset
  obtain ⟨mul,hu,hmul⟩ := hU l
  let pair := Crossing.parallelFrame move (table.subst low)
  refine ⟨mul.subst pair, ?_, ?_⟩
  · have ho : out.eval (d+1) = l+1 := by simp [out,l]; omega
    have hz : deep.eval (d+1) = z+1 := by simp [deep,ho,z]; omega
    have ht' : table.size ≤ lookup.eval (d+1) := by
      simp only [lookup,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_const,ho]
      exact ht.trans (by dsimp [width,A]; ring_nf; rfl)
    have h := Nat.add_le_add (Nat.add_le_add hm (Nat.add_le_add hr ht')) hu
    simp only [pair,Frame.subst_size,Crossing.parallelFrame_size]
    apply h.trans
    simpa only [bound,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_const,TimeBound.eval_pow,ho,hz]
      using hC (d+1) (by omega)
  · intro x
    have hpair : pair.eval (deckWires z x) = Sum.elim
        (deckWires l (Cover.Frame.motionDeck hg hl x))
        (deckWires l (offset (deckReduction hk x))) := by
      funext i
      cases i with
      | inl i => simpa only [pair,Crossing.parallelFrame_eval_inl,Sum.elim_inl] using congrFun (hmove hl x) i
      | inr i =>
        simp only [pair,Crossing.parallelFrame_eval_inr,Sum.elim_inr,Frame.subst_eval,hlow,htable]
    funext i
    rw [Frame.subst_eval,hpair]
    exact congrFun (hmul _ _) i

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.CoverProductPlacementFrame
section


/-! # Moving a row of product-tile addresses

For a fixed finite Hecke motion in each factor, a fixed permutation rewires the
factor inputs. Each factor computes the carry from its finite relative-type table
and the modular correction. A second variable deck operand translates each
result on the left, as in the product pack law.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open RationalHitting BorderVNP.StackFrame
open VPVNP.VerifierNetwork (Frame)

/-- The concatenated address wires of the surface factors. -/
abbrev ProductSlots (q l : ℕ) := Fin q × Slots (width l)

/-- The canonical simultaneous address of a tuple of deck elements. -/
def productWires {q : ℕ} (l : ℕ) (x : Fin q → Deck l) : ProductSlots q l → Bool :=
  fun j => deckWires l (x j.1) j.2

/-- The product-tile output of a common pack motion with a specified permutation,
displacement table per factor, and independently supplied left translations. -/
noncomputable def translatedProductPlacement {q a d : ℕ}
    {g : Fin q → Cover.Frame.SL} (hg : ∀ i, Cover.Frame.Clears (g i) a) (hd : 1 ≤ d)
    (perm : Equiv.Perm (Fin q)) (offset : Fin q → Deck (1+2*a) → Deck (d+2*a))
    (shift : Fin q → Deck (d+2*a)) (x : Fin q → Deck (d+2*a+2*a)) : Fin q → Deck (d+2*a) :=
  fun i => shift i * Cover.Frame.placedTile (hg i) hd (offset i) (x (perm i))

/-- A genuine geometric table, built from the representative frame in each
factor, produces the carries of the moved frames. The left translations are
integral representatives of the output deck labels. -/
theorem translatedProductPlacement_geometric {q a d : ℕ} {g : Fin q → Cover.Frame.SL}
    (hg : ∀ i, Cover.Frame.Clears (g i) a) (hd : 1 ≤ d) (perm : Equiv.Perm (Fin q))
    (relative : Fin q → Cover.Frame.SL) (shift x : Fin q → gamma 1) :
    translatedProductPlacement hg hd perm
      (fun i low => (Cover.Frame.frameCarry (Cover.Frame.movedLowFrame (g i) low (relative (perm i))) :
        Deck (d+2*a))) (fun i => (shift i : Deck (d+2*a))) (fun i => (x i : Deck (d+2*a+2*a))) =
      fun i => (Cover.Frame.frameCarry (gammaSL 1 (shift i) *
        (g i * (gammaSL 1 (x (perm i)) * relative (perm i)))) : Deck (d+2*a)) := by
  funext i
  rw [Cover.Frame.frameCarry_translate, QuotientGroup.mk_mul, Cover.Frame.moved_carry_eq (hg i) hd]
  rfl

/-- Shared polynomial-size circuits for translated product placements. The
same bound works for every permutation, displacement table and input tuple. -/
theorem translatedProductPlacement_frames {q a : ℕ} {g : Fin q → Cover.Frame.SL}
    (hg : ∀ i, Cover.Frame.Clears (g i) a) :
    ∃ C e : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d) (perm : Equiv.Perm (Fin q))
      (offset : Fin q → Deck (1+2*a) → Deck (d+2*a)),
      ∃ f : Frame (ProductSlots q (d+2*a) ⊕ ProductSlots q (d+2*a+2*a)) (ProductSlots q (d+2*a)),
      f.size ≤ C*(d+1)^e ∧ ∀ shift x,
        f.eval (Sum.elim (productWires _ shift) (productWires _ x)) =
          productWires _ (translatedProductPlacement hg hd perm offset shift x) := by
  classical
  choose M m hM using fun i => placedTile_frames (hg i)
  obtain ⟨U,u,hU⟩ := deckMul_frames
  let P := ∑ i, M i
  let e := Finset.univ.sup m
  let out : TimeBound := TimeBound.variable + .const (2*a)
  let bound : TimeBound := 1 + .const q * (.const P * TimeBound.variable^e + .const U * out^u)
  obtain ⟨C,k,_,_,hb⟩ := bound.growth
  refine ⟨C,k,?_⟩
  intro d hd perm offset
  let l := d+2*a
  let z := l+2*a
  let X := ProductSlots q l ⊕ ProductSlots q z
  choose place hp he using fun i => hM i d hd (offset i)
  obtain ⟨mul,hm,hmul⟩ := hU l
  let shiftInput (i : Fin q) : Frame X (Slots (width l)) := Frame.initial (fun j => .inl (i,j))
  let permInput (i : Fin q) : Frame X (Slots (width z)) := Frame.initial (fun j => .inr (perm i,j))
  let lane (i : Fin q) := mul.subst (Crossing.parallelFrame (shiftInput i) ((place i).subst (permInput i)))
  obtain ⟨p,hs,heval⟩ := Crossing.exists_parallelFrames lane
  refine ⟨p.select (fun j => ⟨j.1,j.2⟩), ?_, ?_⟩
  · have hm' (i : Fin q) : M i ≤ P := Finset.single_le_sum (f := M)
        (fun j _ => Nat.zero_le (M j)) (Finset.mem_univ i)
    have hlane (i : Fin q) : (lane i).size ≤ P*(d+1)^e + U*(l+1)^u := by
      simp only [lane,shiftInput,permInput,Frame.subst_size,Crossing.parallelFrame_size,
        Frame.initial_size,zero_add]
      exact Nat.add_le_add ((hp i).trans (Nat.mul_le_mul (hm' i)
        (Nat.pow_le_pow_right (by omega) (Finset.le_sup (Finset.mem_univ i))))) hm
    have hs' := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hlane i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs'
    have ho : out.eval (d+1) = l+1 := by simp [out,l]; omega
    have hb' := hb (d+1) (by omega)
    simp only [bound,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_const,TimeBound.eval_pow,
      TimeBound.eval_variable,TimeBound.eval_numeral,ho] at hb'
    exact (hs.trans (Nat.add_le_add_left hs' 1)).trans hb'
  · intro shift x
    let input := Sum.elim (productWires _ shift) (productWires _ x)
    funext ⟨i,j⟩
    rw [Frame.select_eval,heval]
    have hi : (permInput i).eval input = deckWires z (x (perm i)) :=
      funext fun b => by simp [permInput,input,productWires,z,l]
    have ha : (Crossing.parallelFrame (shiftInput i) ((place i).subst (permInput i))).eval input =
        Sum.elim (deckWires l (shift i)) (deckWires l (Cover.Frame.placedTile (hg i) hd (offset i) (x (perm i)))) := by
      funext b
      cases b with
      | inl b => simp [shiftInput,input,productWires,l]
      | inr b =>
        rw [Crossing.parallelFrame_eval_inr,Frame.subst_eval,hi,Sum.elim_inr]
        exact congrFun (he i (x (perm i))) b
    change (mul.subst _).eval input j = _
    rw [Frame.subst_eval,ha]
    exact congrFun (hmul _ _) j

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.CoverDescriptorPlacementFrame
section


/-! # Placing dynamically typed segment rows

A finite catalog assigns a displacement table to each relative descriptor.
The row carries its catalog index in one-hot form. All coordinates of the
output consult the same index and the same tuple of deck translations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open RationalHitting BorderVNP.StackFrame
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

private noncomputable def selectBit {T X Y : Type*} [Fintype T] (j : Y) :
    Expr ((T ⊕ X) ⊕ (Σ _ : T, Y)) :=
  Expr.disjoin (Finset.univ.toList.map fun t : T =>
    .and (.input (.inl (.inl t))) (.input (.inr ⟨t,j⟩)))

private theorem selectBit_size {T X Y : Type*} [Fintype T] (j : Y) :
    (selectBit (T := T) (X := X) j).size ≤ 4*Fintype.card T+1 := by
  apply (Expr.size_disjoin_le _ 3 ?_).trans
  · simp [mul_comm]
  · intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    rfl

/-- Dispatch a family of shared circuits on a one-hot type index. -/
theorem catalogDispatch {T X Y : Type*} [Fintype T] [DecidableEq T] [Fintype X] [Fintype Y]
    (rows : T → Frame X Y) :
    ∃ f : Frame (T ⊕ X) Y,
      f.size ≤ 1 + ∑ t, (rows t).size + Fintype.card Y*(4*Fintype.card T+1) ∧
      ∀ t x, f.eval (Sum.elim (fun u => decide (u=t)) x) = (rows t).eval x := by
  let fromRow := Frame.initial (Sum.inr : X → T ⊕ X)
  let bank (t : T) := (rows t).subst fromRow
  obtain ⟨p,hs,he⟩ := Crossing.exists_parallelFrames bank
  refine ⟨p.withInput.step selectBit, ?_, ?_⟩
  · have h := Frame.step_size_le p.withInput (selectBit (Y := Y)) _ selectBit_size
    exact h.trans (Nat.add_le_add_right (by simpa only [Frame.withInput_size,bank,
      Frame.subst_size,fromRow,Frame.initial_size,zero_add] using hs) _)
  · intro t x
    let v := Sum.elim (fun u => decide (u=t)) x
    have hi : fromRow.eval v = x := funext fun j => by simp [fromRow,v]
    have hbank (u : T) (j : Y) : p.withInput.eval v (.inr ⟨u,j⟩) = (rows u).eval x j := by
      rw [Frame.withInput_eval_inr,he,Frame.subst_eval,hi]
    have htype (u : T) : p.withInput.eval v (.inl (.inl u)) = decide (u=t) := by
      rw [Frame.withInput_eval_inl]; rfl
    funext j
    rw [Frame.step_eval]
    apply Bool.eq_iff_iff.mpr
    change (selectBit j).eval (p.withInput.eval v) = true ↔ (rows t).eval x j = true
    simp [selectBit,Expr.eval_disjoin_true,Expr.eval,htype,hbank]

/-- A finite type tag selects the displacement table dynamically in one
product-placement frame. The gate bound is uniform in the tables and the
permutation of the surface factors. -/
theorem descriptorPlacement_frames {T : Type*} [Fintype T] [DecidableEq T] {q a : ℕ}
    {g : Fin q → Cover.Frame.SL} (hg : ∀ i, Cover.Frame.Clears (g i) a) :
    ∃ C e : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d) (perm : Equiv.Perm (Fin q))
      (offset : T → Fin q → Deck (1+2*a) → Deck (d+2*a)),
      ∃ f : Frame (T ⊕ (ProductSlots q (d+2*a) ⊕ ProductSlots q (d+2*a+2*a)))
        (ProductSlots q (d+2*a)), f.size ≤ C*(d+1)^e ∧ ∀ t shift x,
      f.eval (Sum.elim (fun u => decide (u=t)) (Sum.elim (productWires _ shift) (productWires _ x))) =
        productWires _ (translatedProductPlacement hg hd perm (offset t) shift x) := by
  obtain ⟨M,m,hM⟩ := translatedProductPlacement_frames hg
  let A := Fintype.card T
  let out : TimeBound := TimeBound.variable + .const (2*a)
  let bound : TimeBound := 1 + .const (A*M) * TimeBound.variable^m +
    .const (90*q*(4*A+1)) * out
  obtain ⟨C,e,_,_,hb⟩ := bound.growth
  refine ⟨C,e,?_⟩
  intro d hd perm offset
  let l := d+2*a
  choose row hsize heval using fun t => hM d hd perm (offset t)
  obtain ⟨f,hf,he⟩ := catalogDispatch row
  refine ⟨f, ?_, ?_⟩
  · have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hsize i)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
    have ho : out.eval (d+1) = l+1 := by simp [out,l]; omega
    have hh := hb (d+1) (by omega)
    simp only [bound,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_const,TimeBound.eval_pow,
      TimeBound.eval_variable,TimeBound.eval_numeral,ho] at hh
    apply hf.trans
    calc
      _ ≤ 1 + (A * (M*(d+1)^m)) + Fintype.card (ProductSlots q l)*(4*A+1) :=
        Nat.add_le_add_right (Nat.add_le_add_left hs _) _
      _ = 1 + (A*M)*(d+1)^m + (90*q*(4*A+1))*(l+1) := by
        simp [ProductSlots,Slots,width]; ring
      _ ≤ _ := hh
  · intro t shift x
    rw [he,heval]

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0291bb
section


-- SOURCE OAI.Computability.BorderVNP.CoverProductMetadataFrame
section
/-!
# Relative metadata selected by low product-tile addresses

A relative catalog entry is supplied by its one-hot type and the current
product tile by its canonical deck wires. Each coordinate is projected to the
fixed low quotient before a single finite lookup emits all requested
metadata bits. The lookup table can contain segment IDs, bins, or histogram
positions, and its gate bound is uniform in the high cover depth.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open BorderVNP.StackFrame
open VPVNP.VerifierNetwork (Frame)

/-- Dynamic relative type and product-address input for a finite metadata table. -/
def metadataInput {T : Type*} [DecidableEq T] {q : ℕ} (l : ℕ) (t : T) (x : Fin q → Deck l) :
    T ⊕ (Fin q × Slots (width l)) → Bool :=
  Sum.elim (fun s => decide (s=t)) (fun p => deckWires l (x p.1) p.2)

private theorem metadataInput_injective {T : Type*} [DecidableEq T] (q k : ℕ) :
    Function.Injective (fun p : T × (Fin q → Deck k) => metadataInput k p.1 p.2) := by
  intro a b h
  apply Prod.ext
  · have he := congrFun h (.inl a.1)
    simpa [metadataInput] using he
  · funext i
    apply deckWires_injective k
    funext j
    exact congrFun h (.inr (i,j))

/-- A polynomial-size frame performs any fixed finite lookup indexed by the
one-hot relative type and all low residues of a `q`-factor tile. All table
entries share the same actual high-to-low quotient computations. -/
theorem productMetadataFrames {T I : Type*} [Fintype T] [DecidableEq T] [Fintype I]
    (q k : ℕ) :
    ∃ C e : ℕ, ∀ (l : ℕ) (h : k ≤ l) (table : T → (Fin q → Deck k) → I → Bool),
      ∃ f : Frame (T ⊕ (Fin q × Slots (width l))) I, f.size ≤ C*(l+1)^e ∧
        ∀ (t : T) (x : Fin q → Deck l),
          f.eval (metadataInput l t x) = table t (fun i => deckReduction h (x i)) := by
  obtain ⟨D,e,hD⟩ := deckReduction_frames
  let N := Fintype.card (T × (Fin q → Deck k))
  let L := N*(3*Fintype.card (T ⊕ (Fin q × Slots (width k)))+2) + Fintype.card I*(2*N+1)
  refine ⟨1+q*D+L,e,?_⟩
  intro l h table
  obtain ⟨low,hl,hel⟩ := hD l k h
  let read (i : Fin q) (j : Slots (width l)) : T ⊕ (Fin q × Slots (width l)) := .inr (i,j)
  let factors (i : Fin q) := low.subst (Frame.initial (read i))
  obtain ⟨all,ha,hea⟩ := Crossing.exists_parallelFrames (out := fun _ : Fin q => Slots (width k)) factors
  let joint := Crossing.parallelFrame (Frame.initial Sum.inl)
    (all.select fun z : Fin q × Slots (width k) => ⟨z.1,z.2⟩)
  have hj : joint.size ≤ 1+q*D*(l+1)^e := by
    have hb : all.size ≤ 1+q*low.size := by
      simpa [factors] using ha
    simp only [joint, Crossing.parallelFrame_size, Frame.initial_size, zero_add, Frame.select_size]
    exact hb.trans (Nat.add_le_add_left (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left q hl) _)
  have hjEval (t : T) (x : Fin q → Deck l) :
      joint.eval (metadataInput l t x) = metadataInput k t (fun i => deckReduction h (x i)) := by
    funext j
    cases j with
    | inl s => simp [joint,metadataInput]
    | inr z =>
      have hr : (Frame.initial (read z.1)).eval (metadataInput l t x) = deckWires l (x z.1) :=
        funext fun i => by simp [read,metadataInput]
      simp only [joint, Crossing.parallelFrame_eval_inr, Frame.select_eval, hea, factors,
        Frame.subst_eval, hr, hel]
      rfl
  let key (p : T × (Fin q → Deck k)) := metadataInput k p.1 p.2
  obtain ⟨pick,hp,hep⟩ := lookupFrame key (metadataInput_injective q k) (fun p => table p.1 p.2)
  refine ⟨pick.subst joint, ?_, ?_⟩
  · change pick.size ≤ L at hp
    rw [Frame.subst_size]
    have hz : 1 ≤ (l+1)^e := Nat.one_le_pow _ _ (by omega)
    apply (Nat.add_le_add hj hp).trans
    have hL := Nat.mul_le_mul_left L hz
    simp only [Nat.mul_one] at hL
    nlinarith only [hz,hL]
  · intro t x
    funext i
    rw [Frame.subst_eval,hjEval]
    exact congrFun (hep (t,fun j => deckReduction h (x j))) i

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverPackRowFrame
section
/-! # Exact tile and relative metadata of a moved pack row

The circuit reads a relative catalog index, a tuple of shared posttranslations
and a deep tile address. It emits both the moved tile and all finite metadata
bits in one shared frame. Instantiating the finite tables by geometric carries
and relative-frame predicates computes the actual results on representatives,
including tie-resolved tile boundaries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open RationalHitting BorderVNP.StackFrame
open VPVNP.VerifierNetwork (Frame)

/-- Input wires of a single typed pack row, with its common deck translation. -/
def rowInput {T : Type*} [DecidableEq T] {q l z : ℕ} (t : T)
    (shift : Fin q → Deck l) (x : Fin q → Deck z) : T ⊕ (ProductSlots q l ⊕ ProductSlots q z) → Bool :=
  Sum.elim (fun u => decide (u=t)) (Sum.elim (productWires l shift) (productWires z x))

/-- One polynomial bound covers all finite displacement and metadata tables.
The output is the moved tile together with every low-residue metadata bit. -/
theorem packRow_frames {T I : Type*} [Fintype T] [DecidableEq T] [Fintype I] {q a : ℕ}
    {g : Fin q → Cover.Frame.SL} (hg : ∀ i, Cover.Frame.Clears (g i) a) :
    ∃ C e : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d) (perm : Equiv.Perm (Fin q))
      (offset : T → Fin q → Deck (1+2*a) → Deck (d+2*a))
      (table : T → (Fin q → Deck (1+2*a)) → I → Bool),
      ∃ f : Frame (T ⊕ (ProductSlots q (d+2*a) ⊕ ProductSlots q (d+2*a+2*a)))
        (ProductSlots q (d+2*a) ⊕ I), f.size ≤ C*(d+1)^e ∧ ∀ t shift x,
      f.eval (rowInput t shift x) =
        Sum.elim (productWires _ (translatedProductPlacement hg hd perm (offset t) shift x))
          (table t (fun i => deckReduction (show 1+2*a ≤ d+2*a+2*a by omega) (x i))) := by
  obtain ⟨P,p,hP⟩ := descriptorPlacement_frames (T := T) hg
  obtain ⟨M,m,hM⟩ := productMetadataFrames (T := T) (I := I) q (1+2*a)
  let zt : TimeBound := TimeBound.variable + .const (2*a+2*a)
  let cost : TimeBound := .const P * TimeBound.variable^p + .const M * zt^m
  obtain ⟨C,e,_,_,hc⟩ := cost.growth
  refine ⟨C,e,?_⟩
  intro d hd perm offset table
  let z := d+2*a+2*a
  have hk : 1+2*a ≤ z := by dsimp [z]; omega
  obtain ⟨place,hp,hep⟩ := hP d hd perm offset
  obtain ⟨lookup,hm,hem⟩ := hM z hk table
  let pick (i : T ⊕ ProductSlots q z) : T ⊕ (ProductSlots q (d+2*a) ⊕ ProductSlots q z) :=
    i.elim Sum.inl (Sum.inr ∘ Sum.inr)
  let get := Frame.initial pick
  refine ⟨Crossing.parallelFrame place (lookup.subst get), ?_, ?_⟩
  · have hz : zt.eval (d+1) = z+1 := by simp [zt,z]; omega
    have h := hc (d+1) (by omega)
    simp only [cost,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_pow,
      TimeBound.eval_variable,TimeBound.eval_const,hz] at h
    simpa only [Crossing.parallelFrame_size,Frame.subst_size,get,Frame.initial_size,zero_add] using
      (Nat.add_le_add hp hm).trans h
  · intro t shift x
    have hget : get.eval (rowInput t shift x) = metadataInput z t x := by
      funext i
      cases i <;> simp [get,pick,rowInput,metadataInput,productWires]
    funext i
    cases i with
    | inl i => exact (Crossing.parallelFrame_eval_inl ..).trans (congrFun (hep t shift x) i)
    | inr i =>
      rw [Crossing.parallelFrame_eval_inr,Frame.subst_eval,hget,hem]
      rfl

set_option maxHeartbeats 1200000 in
/-- The complete per-row geometric computation. The relative type supplies
the frame in each source factor, and any finite classification of the moved
relative frames (for example the segment or bin) is emitted alongside the
true translated tile. The polynomial bound is uniform in all these tables. -/
theorem geometricPackRow_frames {T I : Type*} [Fintype T] [DecidableEq T] [Fintype I] {q a : ℕ}
    {g : Fin q → Cover.Frame.SL} (hg : ∀ i, Cover.Frame.Clears (g i) a) :
    ∃ C e : ℕ, ∀ (d : ℕ) (_ : 1 ≤ d) (perm : Equiv.Perm (Fin q))
      (relative : T → Fin q → Cover.Frame.SL) (classify : T → (Fin q → Cover.Frame.SL) → I → Bool),
      ∃ f : Frame (T ⊕ (ProductSlots q (d+2*a) ⊕ ProductSlots q (d+2*a+2*a)))
        (ProductSlots q (d+2*a) ⊕ I), f.size ≤ C*(d+1)^e ∧ ∀ t (shift x : Fin q → gamma 1),
        let moved (i : Fin q) := gammaSL 1 (shift i) *
          (g i * (gammaSL 1 (x (perm i)) * relative t (perm i)))
        f.eval (rowInput t (fun i => (shift i : Deck (d+2*a))) (fun i => (x i : Deck (d+2*a+2*a)))) =
          Sum.elim (productWires _ fun i => (Cover.Frame.frameCarry (moved i) : Deck (d+2*a)))
            (classify t fun i => Cover.Frame.relativeFrame (moved i)) := by
  obtain ⟨C,e,hr⟩ := packRow_frames (T := T) (I := I) hg
  refine ⟨C,e,?_⟩
  intro d hd perm relative classify
  let offset (t : T) (i : Fin q) (low : Deck (1+2*a)) : Deck (d+2*a) :=
    (Cover.Frame.frameCarry (Cover.Frame.movedLowFrame (g i) low (relative t (perm i))) : Deck (d+2*a))
  let table (t : T) (low : Fin q → Deck (1+2*a)) := classify t (fun i =>
    Cover.Frame.relativeFrame (Cover.Frame.movedLowFrame (g i) (low (perm i)) (relative t (perm i))))
  obtain ⟨f,hs,he⟩ := hr d hd perm offset table
  refine ⟨f,hs,?_⟩
  intro t shift x
  dsimp only
  rw [he,translatedProductPlacement_geometric hg hd perm (relative t) shift x]
  congr 1
  apply congrArg (classify t)
  funext i
  rw [Cover.Frame.relativeFrame_translate,Cover.Frame.moved_relative_eq (hg i)]
  rfl

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicSegmentFrame
section
/-!
# Boolean circuits for recovering segment tags from ordered site rows

The input gives the two site tags in one-hot form and their canonical product
tile words. The circuit extracts a fixed low window in each coordinate, then
reads a finite table on the two tags and two low residues. No circuit evaluates
a distance or a real-coordinate chart.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Epoch Catalog AddressCircuit StackFrame
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open scoped Classical

/-- One endpoint's normalized site index and product deck address. -/
abbrev FieldBit (Site I : Type*) (l : ℕ) := Site ⊕ I × Slots (width l)

/-- Two public endpoint rows in the stable cable orientation. -/
def pairInput {Site I : Type*} [DecidableEq Site] (l : ℕ) (a b : Site) (x y : I → Deck l) :
    Bool × FieldBit Site I l → Bool := fun z =>
  if z.1 then z.2.elim (fun u => decide (u=a)) (fun i => deckWires l (x i.1) i.2)
  else z.2.elim (fun u => decide (u=b)) (fun i => deckWires l (y i.1) i.2)

private def jointTag {Site I : Type*} (l : ℕ) (u : Site × Site) :
    Expr (Bool × FieldBit Site I l) :=
  .and (.input (true,.inl u.1)) (.input (false,.inl u.2))

/-- A depth-polynomial row circuit reads an arbitrary fixed finite table on
the ordered site tags and their relative low deck displacement. -/
theorem pairLookup_frames {Site I Out : Type*} [Fintype Site] [DecidableEq Site]
    [Fintype I] [Fintype Out] (k : ℕ) :
    ∃ C e, ∀ l (hk : k ≤ l) (read : Site → Site → (I → Deck k) → Out → Bool),
      ∃ f : Frame (Bool × FieldBit Site I l) Out, f.size ≤ C*(l+1)^e ∧ ∀ a b x y,
        f.eval (pairInput l a b x y) = read a b fun i => deckReduction hk ((x i)⁻¹ * y i) := by
  let q := Fintype.card (Bool × I)
  let enum : Fin q ≃ Bool × I := (Fintype.equivFin _).symm
  obtain ⟨P,e,hP⟩ := productMetadataFrames (T := Site × Site) (I := Out) q k
  refine ⟨3*Fintype.card (Site × Site)+P,e,?_⟩
  intro l hk read
  let table (v : Site × Site) (s : Fin q → Deck k) :=
    read v.1 v.2 fun i => (s (enum.symm (true,i)))⁻¹ * s (enum.symm (false,i))
  obtain ⟨get,hsize,heval⟩ := hP l hk table
  let tag : Frame (Bool × FieldBit Site I l) (Site × Site) :=
    (Frame.initial id).step (jointTag l)
  let addr : Frame (Bool × FieldBit Site I l) (Fin q × Slots (width l)) :=
    Frame.initial fun i => ((enum i.1).1,.inr ((enum i.1).2,i.2))
  let joint := Crossing.parallelFrame tag addr
  refine ⟨get.subst joint,?_,?_⟩
  · have ht := Frame.step_size_le (Frame.initial id) (jointTag (I := I) (Site := Site) l) 3 fun _ => le_rfl
    have hs : joint.size ≤ 3*Fintype.card (Site × Site) := by
      simpa [joint,tag,addr,mul_comm] using ht
    rw [Frame.subst_size]
    have one : 1 ≤ (l+1)^e := Nat.one_le_pow _ _ (by omega)
    exact (Nat.add_le_add hs hsize).trans (by
      rw [Nat.add_mul]
      exact Nat.add_le_add_right (by simpa using Nat.mul_le_mul_left (3*Fintype.card (Site × Site)) one) _)
  · intro a b x y
    let s (i : Fin q) := if (enum i).1 then x (enum i).2 else y (enum i).2
    have hj : joint.eval (pairInput l a b x y) = metadataInput l (a,b) s := by
      funext z
      cases z with
      | inl u =>
        simp [joint,tag,Frame.step_eval,jointTag,Expr.eval,pairInput,metadataInput,Prod.ext_iff]
      | inr u =>
        rw [show joint = Crossing.parallelFrame tag addr from rfl,Crossing.parallelFrame_eval_inr]
        change addr.eval (pairInput l a b x y) u = deckWires l (s u.1) u.2
        cases hc : (enum u.1).1 <;> simp [addr,pairInput,s,hc]
    funext j
    rw [Frame.subst_eval,hj,heval]
    simp [table,s]

variable {D : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)

/-- Physical site row in the finite catalog and deck-wire representation. -/
noncomputable def siteBits {d : ℕ} (x : SurfaceHost (Cube D) (d+1)) (hx : relative d x ∈ S) :
    FieldBit (↥S) (Cube D) (d+1) → Bool :=
  Sum.elim (fun u => decide (u=(⟨relative d x,hx⟩ : ↥S)))
    (fun z => deckWires (d+1) (productAddress d x z.1) z.2)

/-- Exactly the two wiresets obtained by following an old cable's source and destination IDs. -/
noncomputable def endpointBits {d : ℕ} (x y : SurfaceHost (Cube D) (d+1))
    (hx : relative d x ∈ S) (hy : relative d y ∈ S) : Bool × FieldBit (↥S) (Cube D) (d+1) → Bool :=
  pairInput (d+1) (⟨relative d x,hx⟩ : ↥S) ⟨relative d y,hy⟩ (productAddress d x) (productAddress d y)

/-- The output row has no tag for a coincident cable and has precisely one
distance-realizing catalog tag for every positive-length short cable. -/
def TypeRow (d : ℕ) (f : Frame (Bool × FieldBit (↥S) (Cube D) (d+1)) B.types) : Prop :=
  (∀ (x : SurfaceHost (Cube D) (d+1)) (hx : relative d x ∈ S),
    f.eval (endpointBits x x hx hx) = fun _ => false) ∧
  ∀ (x y : SurfaceHost (Cube D) (d+1)) (hx : relative d x ∈ S) (hy : relative d y ∈ S),
    x ≠ y → dist x y ≤ 2*h → ∃ t : B.types, Realizes x y t.val.ends ∧
      f.eval (endpointBits x y hx hy) = fun u => decide (u=t)

/-- A shared depth-polynomial circuit reads both endpoint records, including
zero-length cables that must contribute zero to the population. -/
theorem totalTypeRow_frames :
    ∃ k C e, ∀ d, k ≤ d+1 → ∃ f, f.size ≤ C*(d+2)^e ∧ TypeRow B d f := by
  obtain ⟨k,valid⟩ := exists_total_lookup_level B
  obtain ⟨C,e,frames⟩ := pairLookup_frames (Site := ↥S) (I := Cube D) (Out := ↥B.types) k
  refine ⟨k,C,e,?_⟩
  intro d hk
  let read (a b : ↥S) (disp : Cube D → Deck k) (t : B.types) := decide (lookup B k (a.val,b.val,disp) = some t)
  obtain ⟨f,hs,hf⟩ := frames (d+1) hk read
  refine ⟨f,hs,?_,?_⟩
  · intro x hx
    rw [endpointBits,hf]
    funext u
    change decide (lookup B k (endpointKey hk x x) = some u) = false
    simp [(valid hk).1 x]
  intro x y hx hy hn hxy
  obtain ⟨t,ht,hr⟩ := (valid hk).2 x y hx hy hn hxy
  refine ⟨t,hr,?_⟩
  rw [endpointBits,hf]
  funext u
  change decide (lookup B k (endpointKey hk x y) = some u) = decide (u=t)
  simp [ht,eq_comm]

/-- The tag recovery circuit supplies a genuine catalog realization of every
active ordered cable from the two words obtained by the public endpoint join. -/
theorem geometricLookup_frames :
    ∃ k C e, ∀ d, k ≤ d+1 → ∃ f : Frame (Bool × FieldBit (↥S) (Cube D) (d+1)) B.types,
      f.size ≤ C*(d+2)^e ∧ ∀ (x y : SurfaceHost (Cube D) (d+1))
      (hx : relative d x ∈ S) (hy : relative d y ∈ S), x ≠ y → dist x y ≤ 2*h →
      ∃ t : B.types, Realizes x y t.val.ends ∧ f.eval (endpointBits x y hx hy) = fun u => decide (u=t) := by
  obtain ⟨k,C,e,frames⟩ := totalTypeRow_frames B
  refine ⟨k,C,e,?_⟩
  intro d hd
  obtain ⟨f,hf,he⟩ := frames d hd
  exact ⟨f,hf,he.2⟩

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicSegmentLabels
section
/-!
# Jointly realized geometric labels for the public segment reader

The labels used by the fitted-pack and mean-coverage proofs can be chosen
to agree with the Boolean row circuit simultaneously on all active edges.
The enabled bit is computed from the original charge bit and the presence of
a segment tag, which removes coincident and unused cables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Epoch Catalog Crossing PreparedBins PackMotions
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open scoped Classical

variable {D d : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
variable {copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
variable (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
variable (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+1))
variable (catalogued : ∀ i v, relative d (sites i v) ∈ S)

/-- The two canonically encoded site payloads of an actual edge in one of the packs. -/
noncomputable def cableBits (i : Fin copies) (e : (input i).layout.Edge) :=
  endpointBits (sites i ((input i).layout.src e)) (sites i ((input i).layout.dst e))
    (catalogued i _) (catalogued i _)

/-- Fitted placement may use the exact type chosen by the circuit on every cable
of every pack. The two endpoints have a common integral lift with unchanged length. -/
theorem labels_of_typeRow {f : Frame (Bool × FieldBit (↥S) (Cube D) (d+1)) B.types}
    (row : TypeRow B d f)
    (positive : ∀ w : Active input active, sites w.1 ((input w.1).layout.src w.2.val) ≠
      sites w.1 ((input w.1).layout.dst w.2.val))
    (short : ∀ w : Active input active, dist (sites w.1 ((input w.1).layout.src w.2.val))
      (sites w.1 ((input w.1).layout.dst w.2.val)) ≤ 2*h) :
    ∃ L : Labels B input active sites, ∀ w : Active input active,
      f.eval (cableBits input sites catalogued w.1 w.2.val) = fun u => decide (u=L.kind w) := by
  have edge (w : Active input active) := row.2 _ _ (catalogued w.1 _) (catalogued w.1 _) (positive w) (short w)
  choose kind represented read using edge
  choose lift src dst len using represented
  exact ⟨⟨kind,lift,src,dst,fun w => (len w).symm.trans (kind w).val.dist_ends⟩,read⟩

/-- The enabled wire tests the original charge and the existence of a type bit.
The circuit shares its type outputs with the following motion table. -/
noncomputable def enabledExpr {T : Type*} [Fintype T] {X : Type*} :
    Expr ((Unit ⊕ X) ⊕ T) :=
  .and (.input (.inl (.inl ()))) (Expr.disjoin (Finset.univ.toList.map fun t : T => .input (.inr t)))

private theorem enabledExpr_size {T X : Type*} [Fintype T] :
    (enabledExpr (T := T) (X := X)).size ≤ 2*Fintype.card T+3 := by
  let xs := Finset.univ.toList.map fun t : T => (Expr.input (.inr t) : Expr ((Unit ⊕ X) ⊕ T))
  have h := Expr.size_disjoin_le xs 1 fun z hz => by
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hz
    rfl
  change 1+(Expr.disjoin xs).size+1 ≤ _
  dsimp [xs]
  simp [xs] at h
  omega

/-- Forward the type mask and compute one public activity bit from its presence. -/
noncomputable def markRow {T X : Type*} [Fintype T] [Fintype X] (f : Frame X T) :
    Frame (Unit ⊕ X) (Unit ⊕ T) :=
  let typed := (f.subst (Frame.initial Sum.inr)).withInput
  let mark := (Frame.initial id).step fun _ : Unit => enabledExpr (T := T) (X := X)
  (parallelFrame mark (Frame.initial Sum.inr)).subst typed

/-- Gate cost of the charge-and-presence computation. -/
theorem markRow_size {T X : Type*} [Fintype T] [Fintype X] (f : Frame X T) :
    (markRow f).size ≤ f.size + 2*Fintype.card T+3 := by
  have h := Frame.step_size_le (Frame.initial id) (fun _ : Unit => enabledExpr (T := T) (X := X))
    _ (fun _ => enabledExpr_size)
  simpa [markRow, Nat.add_assoc] using Nat.add_le_add_left h f.size

/-- The forwarded type bits are exactly the outputs of the geometric reader. -/
theorem markRow_tag {T X : Type*} [Fintype T] [Fintype X] (f : Frame X T)
    (b : Bool) (x : X → Bool) (t : T) :
    (markRow f).eval (Sum.elim (fun _ => b) x) (.inr t) = f.eval x t := by
  have get : (Frame.initial (Sum.inr : X → Unit ⊕ X)).eval (Sum.elim (fun _ => b) x) = x :=
    funext fun _ => by simp
  simp [markRow,Frame.subst_eval,get,Frame.withInput_eval_inr]

/-- The presence bit ignores zero-length or uncharged wires and accepts every
charged wire carrying a catalog tag. -/
theorem markRow_enabled {T X : Type*} [Fintype T] [Fintype X] (f : Frame X T)
    (b : Bool) (x : X → Bool) :
    (markRow f).eval (Sum.elim (fun _ => b) x) (.inl ()) = true ↔ b = true ∧ ∃ t, f.eval x t = true := by
  have get : (Frame.initial (Sum.inr : X → Unit ⊕ X)).eval (Sum.elim (fun _ => b) x) = x :=
    funext fun _ => by simp
  simp [markRow,Frame.subst_eval,get,Frame.step_eval,enabledExpr,Expr.eval,
    Expr.eval_disjoin_true,Frame.withInput_eval_inl,Frame.withInput_eval_inr]

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI
end
end
end

-- CLEAN MODULE OAI.Compact.P077
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.CrossingStageChecker
section


/-!
# Actual signed verifiers for every iterated crossing stage

This instantiates the terminal and mode decoder with the verified normally ordered
fermionic kernel. Both its number of private choices and its gate count are bounded
by one polynomial independently of the selected terminal assignment or orientation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.FusionStage

open Signed

/-- The signed local table computation, with its own private choices and formal
sum of integer path signs. -/
noncomputable def checker {q H : ℕ} (w : WireStates H q) (E : ℕ) (reverse left : Bool) :
    Checker w E reverse left where
  guesses := KernelFrame.width left (E+H) w.weight
  frame := KernelWrapper.frame w reverse left (KernelFrame.gates left (E+H) w.weight)
  correct := KernelWrapper.frame_sum w reverse left _ (KernelFrame.gates_sum left)

/-- Uniform polynomial bounds on the two resources of the concrete local checker. -/
theorem checker_budget {q H : ℕ} (w : WireStates H q) (E : ℕ) (reverse left : Bool) :
    (checker w E reverse left).guesses ≤ (q+H+E+2)^210 ∧
      (checker w E reverse left).frame.size ≤ (q+H+E+2)^210 :=
  factorChecker_budget w.weight_le (KernelFrame.gates_size left (E+H) w.weight)
    (KernelFrame.width_le left (E+H) w.weight) (KernelWrapper.frame_size w reverse left _)

/-- A single polynomial in the alphabet cardinality controls every stage of the fusion. -/
theorem checker_stage_budget {q H D m : ℕ} (w : WireStates H q) (E : ℕ) (reverse left : Bool)
    (hD : D ≤ m) (hm : m ≤ q) (hH : 2*H ≤ q) (hE : E ≤ D*H) :
    (checker w E reverse left).guesses ≤ (q+2)^420 ∧
      (checker w E reverse left).frame.size ≤ (q+2)^420 := by
  have h := checker_budget w E reverse left
  exact ⟨factorChecker_stage_budget hD hm hH hE h.1, factorChecker_stage_budget hD hm hH hE h.2⟩

end Crossing.FusionStage

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0317
section


-- SOURCE OAI.Computability.BorderVNP.CrossingFusionAtLength
section
/-!
# The all-length signed side projections in Section 4.3

Use one polynomial in `q = 2^m` for the source length needed to check all the paths and
output variables of an oriented side. Choosing `m = ⌊c₁ log₂ n⌋` with a single absolute
`c₁ > 0` makes that length available at every sufficiently large `n`. The two extra bridge
ports accommodate rounding each binary field separately. All the chosen states, layouts
and Boolean checkers are independent of the coefficient field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

universe u

open Filter VPVNP
open FusionStage

private noncomputable def localCheckers {m D : ℕ} (w : WireStates (leastEnergy m) (2^m))
    (left : Bool) (o : Fin D → Bool) : Checkers w left o := fun i =>
  checker w (i.val*leastEnergy m) (!(o i.rev)) (if o i.rev then left else !left)

/-- Every orientation of either side is a variable-or-scalar specialization over any
coefficient ring once the source has room for the weighted Boolean verifier. -/
theorem side_projection_at_sourceCap {n m D p : ℕ} (w : WireStates (leastEnergy m) (2^m))
    (addr : CutBit D (2*leastEnergy m) (stateCountAt (D*leastEnergy m)) ↪ Fin p × Fin m)
    (left : Bool) (o : Fin D → Bool) (hD : D ≤ m) (hp : p ≤ 2^m) (hH : 2*leastEnergy m ≤ 2^m)
    (hn : sourceCap (2^m) ≤ n) (R : Type u) [CommRing R] :
    ∃ φ : Projection R (Fin n × Bool) ((Fin D ⊕ Fin p) × Fin (2^m)),
      φ.hom (MvPolynomial.map (Int.castRingHom R) (Pstar n)) =
        sidePolynomial (binarySideTensor R w addr left o) := by
  let B := checkerCap (2^m)
  let f := localCheckers w left o
  obtain ⟨F⟩ := exists_fullFrame f addr
  have hlocal (i : Fin D) : (f i).guesses ≤ B ∧ (f i).frame.size ≤ B :=
    checker_stage_budget w (i.val*leastEnergy m) _ _ hD Nat.lt_two_pow_self.le hH
      (Nat.mul_le_mul_right _ i.isLt.le)
  obtain ⟨hr, ht', hs⟩ := side_resources f addr hD hp hH hlocal F.size_le
  have ht : Fintype.card (Labels D p m) ≤ fullCap B := by
    simpa only [Labels, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Nat.add_comm ((D+p)*2^m) D] using ht'
  exact projection_at_length R f addr F (fullCap B) n hr ht hs hn

/-- Concrete signed side projections at a fixed length, including the complete Boolean
frame, the weighted-CNF projection and all gate, label and certificate budgets. -/
theorem binarySideProjections_at_sourceCap {n m D : ℕ} (hm : 0 < m) (hD : D ≤ m)
    (hp : bridgePorts m D + 2 ≤ 2^m) (hH : 2*leastEnergy m ≤ 2^m)
    (hn : sourceCap (2^m) ≤ n) (K : Type u) [Field K] : HasBinarySideProjections K n m D := by
  obtain ⟨w⟩ := exists_wireStates (leastEnergy m) (2^m) (leastEnergy_spec m).1 (leastEnergy_spec m).2
  let addr := cutBitAddress (binary_capacity hm hD)
  exact ⟨w, addr, fun o => side_projection_at_sourceCap w addr true o hD hp hH hn K⟩

/-- One absolute choice of the logarithmic bit width works for every fixed direction
constant, every sufficiently large source length and all fields. -/
theorem exists_width_binarySideProjections :
    ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧ ∀ c₀ : ℝ, 0 < c₀ → ∀ᶠ n : ℕ in atTop,
      ∀ (K : Type u) [Field K], HasBinarySideProjections K n (width c₁ n) (directions c₀ (width c₁ n)) := by
  obtain ⟨c₁, hc₁, hc₁', hfit⟩ := fits_source_length_of_polynomial
    (bits := fun m => sourceCap (2^m)) sourceCap_polynomial (Filter.Eventually.of_forall fun _ => le_rfl)
  refine ⟨c₁, hc₁, hc₁', ?_⟩
  intro c₀ hc₀
  filter_upwards [hfit, (tendsto_width hc₁).eventually eventually_initial_table_le,
    eventual_layout_dimensions hc₀ hc₁ hc₁'] with n hn hH hd
  let m := width c₁ n
  let D := directions c₀ m
  let p := bridgePorts m D + 2
  obtain ⟨hm, hlarge, hD, hp, _, _, _⟩ := hd
  change 441 ≤ D at hlarge
  change (p : ℝ) ≤ 21/20 * Real.sqrt D at hp
  have hroot : 21 ≤ Real.sqrt D := Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hlarge)
  have hpd : p ≤ D := by
    apply (Nat.cast_le (α := ℝ)).mp
    calc
      _ ≤ 21/20 * Real.sqrt D := hp
      _ ≤ Real.sqrt D * Real.sqrt D := mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      _ = _ := Real.mul_self_sqrt (Nat.cast_nonneg _)
  intro K _
  exact binarySideProjections_at_sourceCap hm hD ((hpd.trans hD).trans Nat.lt_two_pow_self.le) hH.2 hn K

/-- An approximation at the common length now produces the paid antipodal identity without
any assumption of side-program availability. -/
theorem exists_width_paidIdentity_of_small_approximation :
    ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧ ∀ c₀ : ℝ, 0 < c₀ → 6*c₀^2 < 1/500 → ∀ᶠ n : ℕ in atTop,
      let m := width c₁ n
      let D := directions c₀ m
      ∀ (K : Type u) [Field K] (s : ℕ), (s : ℝ) ≤ (2:ℝ)^(1/100 * (m * Real.sqrt D)) →
        geometricApprox n s (MvPolynomial.map (Int.castRingHom K) (Pstar n)) →
        2 ≤ D ∧ ∃ t : ℕ, 0 < t*m ∧ Nonempty (PaidIdentity K D (t*m)) := by
  obtain ⟨c₁, h₁, h₁', hproj⟩ := exists_width_binarySideProjections.{u}
  refine ⟨c₁, h₁, h₁', ?_⟩
  intro c₀ h₀ hsmall
  filter_upwards [hproj c₀ h₀, eventually_paidIdentity_of_small_approximation.{u} h₀ h₁ h₁' hsmall]
    with n hp h
  dsimp only at h ⊢
  intro K inst s hs ha
  exact h K (hp K) s hs ha

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RateCrossing
section
/-! # The actual shortening argument at the quantitative rate

The signed coefficient queries and the paid crossing come from the gate and
projection constructions in §4. For each ground characteristic only the
stretch implication of Theorem 3.2 is needed in the deduction below. Its
exponent is allowed to depend on the individual identity.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Rate

open Filter BorderVNP.Crossing MvPolynomial
universe u

/-- The border stretch assertion of §3 for the algebraic closure of a prime field.
The wire configuration, widths and tables are all part of the paid identity. -/
def PrimeFieldStretch (K : Type) [Field K] : Prop :=
  ∀ D ≥ 2, ∀ m > 0, Nonempty (PaidIdentity (AlgebraicClosure K) D m) →
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, (2 : ℝ)^((n : ℝ)^ε) ≤
      borderSize n (map (Int.castRingHom (AlgebraicClosure K)) (Pstar n))

/-- A single absolute rate constant works for all characteristics satisfying §3.2.
Every exceptional length is tested using the actual degree-projected image closure
and yields the concrete signed-table shortening of §4. -/
theorem absolute_ground_rate :
    ∃ c : ℝ, 0 < c ∧ ∀ (K : Type) [Field K], PrimeFieldStretch K →
      ∀ᶠ n : ℕ in atTop, rate c n ≤ borderSize n (map (Int.castRingHom K) (Pstar n)) := by
  obtain ⟨c₁, hc₁, _, hcross⟩ := exists_width_paidIdentity_of_small_approximation.{0}
  let c₀ : ℝ := 1/100
  let c₂ : ℝ := 1/100
  let c := crossingConstant c₀ c₁ c₂
  have h₀ : 0 < c₀ := by norm_num [c₀]
  have h₂ : 0 < c₂ := by norm_num [c₂]
  have hall := hcross c₀ h₀ (by norm_num [c₀])
  have perField (K : Type) [Field K] (hK : PrimeFieldStretch K) :
      ∀ᶠ n : ℕ in atTop, rate c n ≤ borderSize n (map (Int.castRingHom K) (Pstar n)) := by
    let s (n : ℕ) := borderSize n (map (Int.castRingHom K) (Pstar n))
    apply eventual_rate_of_single_shortening h₀ hc₁ h₂ s (HasProfileShortening (AlgebraicClosure K))
    · filter_upwards [hall] with n hsmall
      intro hn
      have ha := borderSize_spec n (map (Int.castRingHom K) (Pstar n))
      have he : (algebraMap K (AlgebraicClosure K)).comp (Int.castRingHom K) =
        Int.castRingHom (AlgebraicClosure K) := Subsingleton.elim ..
      simp only [BorderApprox, MvPolynomial.map_map, he] at ha
      obtain ⟨hd,t,ht,hpaid⟩ := hsmall (AlgebraicClosure K) (s n) hn ha
      exact (hasProfileShortening_iff_paid _).mpr ⟨_,hd,_,ht,hpaid⟩
    · intro hs
      obtain ⟨D,hD,m,hm,hi⟩ := (hasProfileShortening_iff_paid _).mp hs
      obtain ⟨ε,hε,hbound⟩ := hK D hD m hm hi
      refine ⟨ε,hε,?_⟩
      filter_upwards [hbound] with n hn
      have he : (algebraMap K (AlgebraicClosure K)).comp (Int.castRingHom K) =
        Int.castRingHom (AlgebraicClosure K) := Subsingleton.elim ..
      have eq := borderSize_map (E := AlgebraicClosure K) n (map (Int.castRingHom K) (Pstar n))
      rw [MvPolynomial.map_map, he] at eq
      exact hn.trans_eq (congrArg Nat.cast eq)
  exact ⟨c,crossingConstant_pos h₀ hc₁ h₂,perField⟩

/-- The uniform field conclusion specializes the same absolute coefficient to the
rational prime field and to each positive-characteristic prime field. -/
theorem uniform_rate_of_border_stretch
    (hzero : PrimeFieldStretch ℚ)
    (hpos : ∀ q : ℕ, ∀ hq : q.Prime, letI : Fact q.Prime := ⟨hq⟩; PrimeFieldStretch (ZMod q)) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ (F : Type u) [Field F] [CharP F q],
      rate c n ≤ borderSize n (map (Int.castRingHom F) (Pstar n)) := by
  obtain ⟨c,hc,perField⟩ := absolute_ground_rate
  refine ⟨c,hc,uniform_of_prime_fields Pstar id c (perField ℚ hzero) ?_⟩
  intro q hq
  let : Fact q.Prime := ⟨hq⟩
  exact perField (ZMod q) (hpos q hq)

end Rate

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalUniformResources
section
/-! # Simultaneous asymptotic room for the native reader

The polynomial ceiling is chosen before the ground field, length and circuit.
Every fixed polynomial in this ceiling fits inside one stretched-exponential
batch, including the serialized pin, fixed program, row advice and entry ticks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial VPVNP Filter
open scoped Classical

universe u v

variable {K : Type v} [Field K] {D m : ℕ} {ι : Type} [Fintype ι]

theorem ReaderInputs.mono {G : PaidIdentity K D m} {aux : ι → K} {q k s : ℕ}
    {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField G aux q k s ord}
    {chart : AdvisedBranch R} {teams r bits T U : ℕ}
    (h : ReaderInputs chart teams r bits T) (htu : T ≤ U) : ReaderInputs chart teams r bits U :=
  ⟨h.parameters.trans htu, h.degrees.trans htu, h.monomials.trans htu,
    h.fieldBits.trans htu, h.gates.trans htu, h.labels.trans htu, h.multiplicities.trans htu⟩

/-- A polynomial in the entire Section 9 advice parameter fits below the
batch count with the exact roundings, even when the candidate size varies. -/
theorem polynomial_at_adviceScale_lt_batch {σ ρ : ℝ} (hσ : 0 < σ) (hσρ : σ < ρ)
    {f : ℕ → ℕ} (hf : PolynomiallyBounded f) :
    ∀ᶠ n : ℕ in atTop, f (adviceScale σ ρ n) < stretch ρ n := by
  obtain ⟨A,C,bound⟩ := hf.exists_global_bound
  filter_upwards [advice_polynomial_lt_batch hσ hσρ (A*2^C) C, eventually_ge_atTop 1]
    with n hr hn
  let M := adviceScale σ ρ n
  have hM : 1 ≤ M := by dsimp [M,adviceScale]; omega
  calc
    f M ≤ A*(M+1)^C := bound M
    _ ≤ A*(2*M)^C := Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega) _)
    _ = A*2^C*M^C := by rw [mul_pow]; ring
    _ < _ := hr

/-- Select one polynomial ceiling that covers the number of physical teams,
the word and tally widths, and all numerical inputs of the actual reader.
These choices precede the field, finite chart and distinguished pin. -/
theorem eventually_reader_inputs (q : ℕ) [CharP K q] (G : PaidIdentity K D m) (aux : ι → K)
    {σ ρ : ℝ} (hσ : 0 < σ) (hσρ : σ < ρ) (physical : ℕ → ℕ) {W e : ℕ}
    (hphysical : ∀ᶠ n : ℕ in atTop, physical n ≤ W*(adviceScale σ ρ n+1)^e) :
    ∃ ceiling : ℕ → ℕ, PolynomiallyBounded ceiling ∧
      (∀ A C : ℕ, ∀ᶠ n : ℕ in atTop, A*(ceiling (adviceScale σ ρ n)+1)^C < stretch ρ n) ∧
      ∀ᶠ n : ℕ in atTop, let T := ceiling (adviceScale σ ρ n)
        physical n ≤ T ∧ ∀ k, k+1 = n → ∀ s ≤ stretch σ n, ∀ teams ≤ physical n,
        ∀ multBits ≤ physical n,
        ∀ (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (F : Type u) [Field F] [CharP F q],
          BorderApprox (k+1) s (map (Int.castRingHom F) (Pstar (k+1))) →
          ∃ (R : CommonField G aux q k s ord) (chart : AdvisedBranch R),
            ReaderInputs chart teams (stretch ρ n) multBits T := by
  obtain ⟨A,C,chooseData⟩ := common_reader_inputs.{u,v} q G aux
  let room (M : ℕ) := 3*(M+1) + W*(M+1)^e
  let ceiling (M : ℕ) := A*(room M+1)^C + room M
  have h1 := PolynomiallyBounded.id.add (.const 1)
  have hroom : PolynomiallyBounded room := ((PolynomiallyBounded.const 3).mul h1).add
    ((PolynomiallyBounded.const W).mul (h1.pow e))
  have hc : PolynomiallyBounded ceiling :=
    ((PolynomiallyBounded.const A).mul ((hroom.add (.const 1)).pow C)).add hroom
  refine ⟨ceiling,hc,fun A' C' => polynomial_at_adviceScale_lt_batch hσ hσρ
    ((PolynomiallyBounded.const A').mul ((hc.add (.const 1)).pow C')),?_⟩
  filter_upwards [hphysical] with n hphys
  let M := adviceScale σ ρ n
  have hr : physical n ≤ room M := hphys.trans (Nat.le_add_left _ _)
  have ht : room M ≤ ceiling M := Nat.le_add_left _ _
  refine ⟨hr.trans ht,?_⟩
  intro k hk s hs teams hteams mb hmb ord F _ _ hp
  have hm : 2*(k+1)+s+1 ≤ room M := by dsimp [room,M,adviceScale]; omega
  have hlog : Nat.clog 2 (stretch ρ n+1) ≤ room M := by dsimp [room,M,adviceScale]; omega
  obtain ⟨R,chart,hchart⟩ := chooseData k s teams (stretch ρ n) mb (room M)
    hm (hteams.trans hr) hlog (hmb.trans hr) ord F hp
  exact ⟨R,chart,hchart.mono (Nat.le_add_right _ _)⟩

/-- Ruling out the floored candidate circuit at every sufficiently large
length gives the stretch theorem's real-valued inequality for those lengths. -/
theorem stretch_bound_of_exclusion (F : Type*) [Field F] (σ : ℝ)
    (excluded : ∀ᶠ n : ℕ in atTop,
      ¬ BorderApprox n (stretch σ n) (map (Int.castRingHom F) (Pstar n))) :
    ∀ᶠ n : ℕ in atTop, (2 : ℝ)^((n : ℝ)^σ) ≤ borderSize n (map (Int.castRingHom F) (Pstar n)) := by
  filter_upwards [excluded] with n h
  by_contra! hsmall
  exact h (borderSize_le_iff.mp (Nat.le_floor hsmall.le))

end Diagonal

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0305x1
section


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryAllWordProjection
section
/-! # Projections of compiled history frames on all input and guess words

The retained state and the subtree validity bit agree even when a local
profile or an earlier child's profile fails its guard.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Packing VPVNP.VerifierNetwork


variable {k b : ℕ} {W V G : ℕ → Type}
    [∀ j, Fintype (W j)] [∀ j, Fintype (V j)] [∀ j, Fintype (G j)]

/-- Every local state projection commutes with the retained word and the validity
wire on arbitrary child states and arbitrary local profile guesses. -/
def StepsProject (pick : ∀ j, V j → W j) (aug : Steps k b W G) (plain : Steps k b V G) : Prop :=
  ∀ j hj (x : LocalPins k (W j) (G j) → Bool) (r : Result (V (j+1))),
    (aug j hj).eval x (Sum.map (pick (j+1)) id r) =
      (plain j hj).eval (x ∘ Sum.map (Prod.map id (pick j)) id) r

/-- Correspondence of two arrays of leaf frames in the original row-major tree. -/
def LeavesProject {U Z : Type*} (rel : U → Z → Prop) : (n : ℕ) → Leaves k U n → Leaves k Z n → Prop
  | 0, u, z => rel u z
  | n+1, u, z => ∀ i, LeavesProject rel n (u i) (z i)

variable {σ τ : Type*} [Fintype σ] [Fintype τ]
    {pick : ∀ j, V j → W j} {aug : Steps k b W G} {plain : Steps k b V G}

/-- The retained output and the physical validity bit of the entire tree
are preserved on every choice string, including malformed ones. The two
initial frames can read different input domains. -/
theorem StepsProject.tree (project : StepsProject pick aug plain) (n : ℕ) (hn : n ≤ b)
    (fs : Leaves k (Frame σ (W 0)) n) (gs : Leaves k (Frame τ (V 0)) n)
    (x : σ → Bool) (y : τ → Bool)
    (leaves : LeavesProject (fun (f : Frame σ (W 0)) (h : Frame τ (V 0)) => f.eval x ∘ pick 0 = h.eval y) n fs gs)
    (g : Slot k G n → Bool) :
    output aug n hn fs x g ∘ pick n = output plain n hn gs y g ∧
      flag aug n hn fs x g = flag plain n hn gs y g := by
  induction n with
  | zero =>
    have initial : (fs : Frame σ (W 0)).eval x ∘ pick 0 = (gs : Frame τ (V 0)).eval y := leaves
    exact ⟨(congrArg (fun f => f ∘ pick 0) (output_zero aug fs x g)).trans
      (initial.trans (output_zero plain gs y g).symm), (flag_zero aug fs x g).trans (flag_zero plain gs y g).symm⟩
  | succ n ih =>
    have children (i : Fin k) := ih (by omega) (fs i) (gs i) (leaves i) (childGuess g i)
    have inputs : localInput aug n hn fs x g ∘ Sum.map (Prod.map id (pick n)) id =
        localInput plain n hn gs y g := by
      funext z
      cases z with
      | inl z => exact congrFun (children z.1).1 z.2
      | inr z => rfl
    have node (r : Result (V (n+1))) :
        (aug n hn).eval (localInput aug n hn fs x g) (Sum.map (pick (n+1)) id r) =
        (plain n hn).eval (localInput plain n hn gs y g) r :=
      (project n hn _ r).trans (congrArg (fun x => (plain n hn).eval x r) inputs)
    constructor
    · funext z
      change output aug (n+1) hn fs x g (pick (n+1) z) = output plain (n+1) hn gs y g z
      rw [output_succ, output_succ]
      exact node (.inl z)
    · apply Bool.eq_iff_iff.mpr
      rw [flag_succ, flag_succ]
      exact and_congr (forall_congr' fun i => iff_of_eq (congrArg (· = true) (children i).2))
        (iff_of_eq (congrArg (· = true) (node (.inr ()))))

/-- In the outer normalized history the same seed initializer is repeated at
every leaf. Its single pointwise input relation suffices on all profiles. -/
theorem StepsProject.repeatLeaf (project : StepsProject pick aug plain) (n : ℕ) (hn : n ≤ b)
    (f : Frame σ (W 0)) (h : Frame τ (V 0)) (x : σ → Bool) (y : τ → Bool)
    (leaf : f.eval x ∘ pick 0 = h.eval y) (g : Slot k G n → Bool) :
    output aug n hn (repeatLeaf k f n) x g ∘ pick n = output plain n hn (repeatLeaf k h n) y g ∧
      flag aug n hn (repeatLeaf k f n) x g = flag plain n hn (repeatLeaf k h n) y g := by
  apply project.tree
  clear g hn
  induction n with
  | zero => exact leaf
  | succ n ih => exact fun _ => ih

/-- Projecting a flattened epoch preserves every compiled state bit and the
flag for every original input, without a precondition on the guess word. -/
theorem StepsProject.flatEpoch (project : StepsProject pick aug plain)
    (x : LocalPins (k^b) (W 0) (Slot k G b) → Bool) (r : Result (V b)) :
    (flatEpoch aug).eval x (Sum.map (pick b) id r) =
      (flatEpoch plain).eval (x ∘ Sum.map (Prod.map id (pick 0)) id) r := by
  let xa : Fin (k^b) × W 0 → Bool := fun j => x (.inl j)
  let xp : Fin (k^b) × V 0 → Bool := fun j => xa (j.1, pick 0 j.2)
  let g : Slot k G b → Bool := fun j => x (.inr j)
  have mapped {U Z : Type} (rel : U → Z → Prop) (t : ℕ)
      (u : Fin (k^t) → U) (z : Fin (k^t) → Z) (all : ∀ i, rel (u i) (z i)) :
      LeavesProject rel t (leavesEquiv k U t u) (leavesEquiv k Z t z) := by
    induction t with
    | zero => exact all 0
    | succ t ih => exact fun i => ih (fun j => u (copyIndex k t (i,j))) (fun j => z (copyIndex k t (i,j))) (fun _ => all _)
  have leaves : LeavesProject (fun (f : Frame (Fin (k^b) × W 0) (W 0)) (h : Frame (Fin (k^b) × V 0) (V 0)) =>
      f.eval xa ∘ pick 0 = h.eval xp) b (leafFrames k b (W 0)) (leafFrames k b (V 0)) := by
    unfold leafFrames
    apply mapped
    intro i
    funext z
    exact (Frame.initial_eval _ xa (pick 0 z)).trans (Frame.initial_eval (fun v : V 0 => (i,v)) xp z).symm
  have all := project.tree b le_rfl _ _ xa xp leaves g
  have left : Sum.elim xa g = x := by funext z; cases z <;> rfl
  have right : Sum.elim xp g = x ∘ Sum.map (Prod.map id (pick 0)) id := by funext z; cases z <;> rfl
  cases r with
  | inl v =>
    have hv := congrFun all.1 v
    simpa only [Function.comp_apply, output, left, right, PackedHistoryCircuit.flatEpoch, Sum.map_inl] using hv
  | inr v =>
    cases v
    simpa only [flag, left, right, PackedHistoryCircuit.flatEpoch, Sum.map_inr, id_eq] using all.2

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryOuterReadout
section
/-! # Public transcript sum of an iterated physical pack expansion -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Packing Crossing VPVNP.VerifierNetwork
open scoped Classical

variable {K T : ℕ} {A : ℕ → Type*} {W G : ℕ → Type}
variable [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]
variable {σ R : Type*} [Fintype σ] [AddCommMonoid R]

/-- A public bit assignment contributes the value of its actual outer physical pack.
Invalid assignments contribute zero, and the whole sum reproduces precisely the
manuscript's dependent packHistory with its original multiplicities. -/
theorem sum_outer (bottom : A 0) (epoch : ∀ t, (Fin K → A t) → ProfileSum (A (t+1)))
    (C : Codec (outerSystem T epoch) G) (rep : Represents A W) (step : Steps K T W G)
    (ok : LocalCorrect C rep step) (f : Frame σ (W 0)) (x : σ → Bool) (h : rep 0 (f.eval x) bottom)
    (readout : (W T → Bool) → R) (value : A T → R) (hr : ∀ z s, rep T z s → readout z = value s) :
    (∑ g : Slot K G T → Bool, if flag step T le_rfl (repeatLeaf K f T) x g then
      readout (output step T le_rfl (repeatLeaf K f T) x g) else 0) =
      ∑ q, value ((packHistory bottom epoch T).term q) := by
  have hl (n : ℕ) : LeafState rep x n (repeatLeaf K bottom n) (repeatLeaf K f n) := by
    induction n with
    | zero => exact h
    | succ n ih => exact fun _ => ih
  rw [sum_transcripts C rep step ok T le_rfl _ _ x (hl T) readout value hr]
  rw [← (outerEquiv bottom epoch T le_rfl).sum_comp]
  exact Finset.sum_congr rfl fun q _ => congrArg value (outerEquiv_state bottom epoch T le_rfl q).symm

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryOuterCapacity
section
/-! # All genuine outer histories above a bounded bottom pack -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Packing VPVNP.VerifierNetwork
open scoped Classical

variable {k T : ℕ} {A : ℕ → Type*}
    (epoch : ∀ t, (Fin k → A t) → ProfileSum (A (t+1)))
    (good : ∀ t, A t → Prop) (closed : Capacity.Closed (outerSystem T epoch) good)
    (bottom : {a // good 0 a})

private theorem erase_repeat {X : Type*} {p : X → Prop} (x : {a // p a}) (n : ℕ) :
    Capacity.eraseLeaves n (repeatLeaf k x n) = repeatLeaf k x.val n := by
  induction n with
  | zero => rfl
  | succ n ih => exact funext fun _ => ih

/-- The public bounded-state verifier retains the entire original outer pack expansion.
The equivalence preserves the computed pack including its routing records. -/
theorem outer_bounded_indices :
    let S := Capacity.restrict (outerSystem T epoch) good closed
    let a := repeatLeaf k bottom T
    ∃ idx : (S.histories T le_rfl a).Index ≃ (packHistory bottom.val epoch T).Index,
      ∀ q, (packHistory bottom.val epoch T).term (idx q) = (state (S := S) T le_rfl a q).val := by
  intro S a
  have he := Capacity.history_equiv (outerSystem T epoch) good closed T le_rfl a
  rw [show Capacity.eraseLeaves T a = _ from erase_repeat bottom T] at he
  obtain ⟨f,hf⟩ := he
  exact ⟨f.trans (outerEquiv bottom.val epoch T le_rfl),fun q =>
    (outerEquiv_state bottom.val epoch T le_rfl (f q)).trans (hf q)⟩

variable {W G : ℕ → Type} [∀ j, Fintype (W j)] [∀ j, Fintype (G j)] {σ : Type*} [Fintype σ]
    (C : Codec (Capacity.restrict (outerSystem T epoch) good closed) G)
    (rep : Represents A W) (step : Steps k T W G)
    (ok : LocalCorrect C (fun j z a => rep j z a.val) step)
    (f : Frame σ (W 0)) (x : σ → Bool) (base : rep 0 (f.eval x) bottom.val)

include base in
theorem leaf_repeated (n : ℕ) : LeafState (fun j z a => rep j z (a : {s // good j s}).val) x n
    (repeatLeaf k bottom n) (repeatLeaf k f n) := by
  induction n with
  | zero => exact base
  | succ n ih => exact fun _ => ih

/-- Fixed guessed bits above admissible leaves encode every original physical branch exactly
once, even when the mathematical factory accepts arbitrarily large packs on other inputs. -/
noncomputable def acceptedOuterBounded :
    (packHistory bottom.val epoch T).Index ≃
      {g : Slot k G T → Bool // flag step T le_rfl (repeatLeaf k f T) x g = true} :=
  (outer_bounded_indices epoch good closed bottom).choose.symm.trans
    (acceptedEquiv C (fun j z a => rep j z a.val) step ok T le_rfl _ _ x (leaf_repeated good bottom rep f x base T))

/-- On the accepted word for a genuine branch the circuit yields its original routed pack. -/
theorem acceptedOuterBounded_state (q : (packHistory bottom.val epoch T).Index) :
    rep T (output step T le_rfl (repeatLeaf k f T) x
      ((acceptedOuterBounded epoch good closed bottom C rep step ok f x base q).val))
      ((packHistory bottom.val epoch T).term q) := by
  let idx := (outer_bounded_indices epoch good closed bottom).choose
  have he := (outer_bounded_indices epoch good closed bottom).choose_spec (idx.symm q)
  change (packHistory bottom.val epoch T).term (idx (idx.symm q)) = _ at he
  rw [idx.apply_symm_apply q] at he
  rw [he]
  exact (semantics C (fun j z a => rep j z a.val) step ok T le_rfl _ _ x
    (leaf_repeated good bottom rep f x base T) _).2 (idx.symm q) rfl

include ok base in
/-- The original physical history sum equals the public bit sum on the bounded-state DAG. -/
theorem sum_outer_bounded {R : Type*} [AddCommMonoid R] (readout : (W T → Bool) → R) (value : A T → R)
    (hr : ∀ z s, rep T z s → readout z = value s) :
    (∑ g : Slot k G T → Bool, if flag step T le_rfl (repeatLeaf k f T) x g then
      readout (output step T le_rfl (repeatLeaf k f T) x g) else 0) =
      ∑ q, value ((packHistory bottom.val epoch T).term q) := by
  rw [sum_transcripts C (fun j z a => rep j z a.val) step ok T le_rfl _ _ x
    (leaf_repeated good bottom rep f x base T) readout (fun a => value a.val) (fun z a h => hr z a.val h)]
  let idx := (outer_bounded_indices epoch good closed bottom).choose
  rw [← idx.sum_comp]
  exact Finset.sum_congr rfl fun q _ => congrArg value ((outer_bounded_indices epoch good closed bottom).choose_spec q).symm

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryBroadcast
section
/-! # Actual reserved broadcast positions for the adaptive profile history

Child transcripts are consecutive, in child order, followed by the local
profile pins in the supplied directory order. The unused tail of the reserved
bank is forced to zero. The exact outer history index is therefore equivalent
to a passing physical word in the auxiliary field of the evaluation header.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Packing VPVNP.VerifierNetwork

/-- Length of the concatenation of the child transcripts and local pin words. -/
def broadcastWidth (k : ℕ) (width : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => k*broadcastWidth k width n + width n

/-- Child-major recursive numbering of physical profile slots. The ordering of
each node's own fixed pins is supplied by its actual site descriptor. -/
def broadcastOrder {G : ℕ → Type} (k : ℕ) (width : ℕ → ℕ) (order : ∀ j, G j ≃ Fin (width j)) :
    (n : ℕ) → Slot k G n ≃ Fin (broadcastWidth k width n)
  | 0 => ⟨Empty.elim,Fin.elim0,(fun j => nomatch j),(fun j => Fin.elim0 j)⟩
  | n+1 =>
    let children := ((Equiv.refl (Fin k)).prodCongr (broadcastOrder k width order n)).trans finProdFinEquiv
    (children.sumCongr (order n)).trans finSumFinEquiv

/-- Exact active width used by the packed-history circuit's accounting theorem. -/
theorem broadcastWidth_eq_card {G : ℕ → Type} [∀ j, Fintype (G j)] (k : ℕ) (width : ℕ → ℕ)
    (order : ∀ j, G j ≃ Fin (width j)) (n : ℕ) :
    broadcastWidth k width n = Fintype.card (Slot k G n) := by
  simpa only [Fintype.card_fin] using (Fintype.card_congr (broadcastOrder k width order n)).symm

variable {α : Type*} {active reserve : ℕ}

/-- Place the actual bit at its directory position and force every unused slot to zero. -/
def paddedProfile (order : α ≃ Fin active) (bits : α → Bool) (i : Fin reserve) : Bool :=
  if h : i.val < active then bits (order.symm ⟨i.val,h⟩) else false

/-- Recover active bits from their assigned physical positions. -/
def readProfile (order : α ≃ Fin active) (fit : active ≤ reserve) (word : Fin reserve → Bool) : α → Bool :=
  fun i => word ((order i).castLE fit)

/-- Accept exactly the flag-tested active profile with a canonically zero padding tail. -/
def validProfile (order : α ≃ Fin active) (fit : active ≤ reserve) (ok : (α → Bool) → Prop)
    (word : Fin reserve → Bool) : Prop :=
  ok (readProfile order fit word) ∧ ∀ i, active ≤ i.val → word i = false

/-- Padded physical bank words satisfying the flag and padding test have exactly
the same valid choices as the original active slot bank. -/
def acceptedPadded (order : α ≃ Fin active) (fit : active ≤ reserve) (ok : (α → Bool) → Prop) :
    {bits : α → Bool // ok bits} ≃ {word : Fin reserve → Bool // validProfile order fit ok word} := by
  have rd (bits : α → Bool) : readProfile order fit (paddedProfile order bits) = bits := by
    funext i
    simp only [readProfile,paddedProfile,Fin.val_castLE,dite_eq_left (order i).isLt,Fin.eta,Equiv.symm_apply_apply]
  refine ⟨fun b => ⟨paddedProfile order b.val,(rd b.val).symm ▸ b.property,fun i hi => dite_eq_right (not_lt.mpr hi)⟩,
    fun w => ⟨readProfile order fit w.val,w.property.1⟩,fun b => Subtype.ext (rd b.val),fun w => ?_⟩
  apply Subtype.ext
  funext i
  by_cases h : i.val < active
  · simp [paddedProfile,readProfile,h]
  · exact (dite_eq_right h).trans (w.property.2 i (Nat.le_of_not_gt h)).symm

/-- Convert any checked history equivalence, including one obtained by restricting
the physical states to their width capacities, to the same reserved broadcast bank. -/
def acceptedBroadcastOfEquiv {I : Type*} (order : α ≃ Fin active) (fit : active ≤ reserve)
    (ok : (α → Bool) → Prop) (checked : I ≃ {bits : α → Bool // ok bits}) :
    I ≃ {word : Fin reserve → Bool // validProfile order fit ok word} :=
  checked.trans (acceptedPadded order fit ok)

variable {K T : ℕ} {A : ℕ → Type*} {W G : ℕ → Type} [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]
  {σ : Type*} [Fintype σ]

/-- Each genuine dependent outer pack history corresponds to exactly one accepted
fixed-width physical broadcast word. The flag is the actual compiled outer circuit's
test on the child-major ordering, including all the local epoch checks. -/
noncomputable def acceptedOuterBroadcast (bottom : A 0) (epoch : ∀ j, (Fin K → A j) → ProfileSum (A (j+1)))
    (C : Codec (outerSystem T epoch) G) (rep : Represents A W) (step : Steps K T W G)
    (correct : LocalCorrect C rep step) (f : Frame σ (W 0)) (x : σ → Bool) (hx : rep 0 (f.eval x) bottom)
    (width : ℕ → ℕ) (order : ∀ j, G j ≃ Fin (width j)) (fit : broadcastWidth K width T ≤ reserve) :
    (packHistory bottom epoch T).Index ≃
      {word : Fin reserve → Bool // validProfile (broadcastOrder K width order T) fit
        (fun g => flag step T le_rfl (repeatLeaf K f T) x g = true) word} :=
  acceptedBroadcastOfEquiv _ fit _ (acceptedOuter bottom epoch C rep step correct f x hx)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryBudget
section
/-! # Gate and guess budget for the compiled full Boolean history

Both the frame and its actual static input type are charged. The bound remains
uniform in the team count, in the computed leaf frames, and in the state
and profile bank formats at each height.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Filter Packing Shortening.Adaptive TeamScales VPVNP.VerifierNetwork

/-- Eventual strict cost bound on the actual compiled frame and its static profile pins. -/
def CompiledBudget (k b D Q : ℕ) (α τ growth γ : ℝ) : Prop :=
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A →
      ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n : ℝ)^ω) →
      let T := epochs τ n
      let cap := A * (r * (n : ℝ)^(9/10 : ℝ)) * (growth^T * width n α) * (logWidth r n : ℝ)^D
      ∀ (σ : Type) [Fintype σ] (W G : ℕ → Type) [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]
        (step : Steps k (b*T) W G) (fs : Leaves k (Frame σ (W 0)) (b*T)) (L M U : ℕ),
        ((L+1 : ℕ) : ℝ) ≤ cap → (M : ℝ) ≤ cap → (U : ℝ) ≤ cap →
        everyLeaf (fun f : Frame σ (W 0) => f.size ≤ L) (b*T) fs →
        (∀ j (hj : j<b*T), (step j hj).size + (2*k+4) ≤ M) →
        (∀ j < b*T, Fintype.card (G j) ≤ U) →
        ((Q*(compile step (b*T) le_rfl fs).size + Fintype.card (Slot k G (b*T)) : ℕ) : ℝ) <
          r * (n : ℝ)^γ

/-- Any strictly larger exponent than the sparse resource exponent absorbs a fixed gate
serialization factor and the entire profile-word bank. -/
theorem eventually_compiled_history_below {α τ growth : ℝ} {k : ℕ} (b D Q : ℕ)
    (hα : α < 1/1000) (hτ : 0 < τ) (hτ' : τ < α/100) (hk : 0 < k)
    (hteams : τ * Real.logb 2 (k^b : ℕ) ≤ α) (hg : 1 ≤ growth)
    (hgrowth : τ * Real.logb 2 growth ≤ α/10) (γ : ℝ)
    (hγ : 2*α+9/10+1/100+τ/2000 < γ) : CompiledBudget k b D Q α τ growth γ := by
  let β := (2*α+9/10+1/100+τ/2000+γ)/2
  have hβ : 2*α+9/10+1/100+τ/2000 < β := by dsimp [β]; linarith
  have hβγ : β < γ := by dsimp [β]; linarith
  obtain ⟨ω,hω,work⟩ := eventually_historyTreeCost_below b D hα hτ hτ' hk hteams hg hgrowth β hβ
  refine ⟨ω,hω,fun A hA => ?_⟩
  filter_upwards [work A hA, eventually_rpow_gap hβγ (Q+1)] with n htree hgap
  intro r hr hmax T cap σ _ W G _ _ step fs L M U hL hM hU hf hm hu
  have hs := compile_size step (b*T) le_rfl fs L M hf hm
  have hc := slot_card_le k G (b*T) U hu
  have hx : ((compile step (b*T) le_rfl fs).size : ℝ) < r*(n:ℝ)^β :=
    (by exact_mod_cast hs : ((compile step (b*T) le_rfl fs).size : ℝ) ≤ historyTreeCost k (L+1) M (b*T)).trans_lt
      (htree r hr hmax (L+1) M hL hM)
  have hy : (Fintype.card (Slot k G (b*T)) : ℝ) < r*(n:ℝ)^β :=
    (by exact_mod_cast hc : (Fintype.card (Slot k G (b*T)) : ℝ) ≤ historyTreeCost k 0 U (b*T)).trans_lt
      (htree r hr hmax 0 U (by simpa using (Nat.cast_nonneg (L+1)).trans hL) hU)
  push_cast
  calc
    _ < (Q:ℝ)*(r*(n:ℝ)^β) + r*(n:ℝ)^β :=
      add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx.le (Nat.cast_nonneg _)) hy
    _ = r*((Q+1)*(n:ℝ)^β) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg _)

/-- The public frame and all guessed count bits fit below exponent 0.92, leaving room for the native traversal in Proposition 7.2(ii). -/
theorem eventually_compiled_history_92 {α τ growth : ℝ} {k : ℕ} (b D Q : ℕ)
    (hα : α < 1/1000) (hτ : 0 < τ) (hτ' : τ < α/100) (hk : 0 < k)
    (hteams : τ * Real.logb 2 (k^b : ℕ) ≤ α) (hg : 1 ≤ growth)
    (hgrowth : τ * Real.logb 2 growth ≤ α/10) : CompiledBudget k b D Q α τ growth (92/100) :=
  eventually_compiled_history_below b D Q hα hτ hτ' hk hteams hg hgrowth _ (by linarith)

/-- The compiled history also fits the block scheduler allowance at exponent 0.95. -/
theorem eventually_compiled_history {α τ growth : ℝ} {k : ℕ} (b D Q : ℕ)
    (hα : α < 1/1000) (hτ : 0 < τ) (hτ' : τ < α/100) (hk : 0 < k)
    (hteams : τ * Real.logb 2 (k^b : ℕ) ≤ α) (hg : 1 ≤ growth)
    (hgrowth : τ * Real.logb 2 growth ≤ α/10) : CompiledBudget k b D Q α τ growth (95/100) :=
  eventually_compiled_history_below b D Q hα hτ hτ' hk hteams hg hgrowth _ (by linarith)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOuterReplay
section
/-! # Independent private assignments on the public outer tree of site epochs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Outer

open Crossing Shortening Adaptive Packing
open scoped BigOperators Classical

universe u

variable {D K b : ℕ} {P Team Param Gadget Hidden E : Type} [Fintype Team] [Fintype Param]
    [Fintype Hidden] [Field E] {bits : P → ℕ} {A : ℕ → Type u}
    (layout : ∀ n, A n → Network D (Port K P n) (width bits K n))
    (bottom : A 0) (epoch : ∀ n, (Fin K → A n) → ProfileSum (A (n+1)))

/-- Row-major enumeration of the original batches after these packing stages. -/
local instance {n : ℕ} : Fintype (Port K Team n) := Replay.batchFinite K Team n

/-- The local evaluator for one actual site epoch, with a separate
conditioned tagged table for every child. `SiteReplay.term` supplies this
map on the geometric execution and its attained profile index. -/
abbrev Advance :=
  ∀ n (child : Fin K → A n),
    (∀ i, Tracked (Port K Team n) Param Gadget b (layout n (child i))) →
    (q : (epoch n child).Index) →
      Tracked (Port K Team (n+1)) Param Gadget b (layout (n+1) ((epoch n child).term q))

variable (base : Hidden → Tracked Team Param Gadget b (layout 0 bottom))
    (advance : Advance (Team := Team) (Param := Param) (Gadget := Gadget) (b := b) layout epoch)

/-- Replay the very same public epoch index used by the packing procedure.
The independently supplied bottom private strings are indexed row-major. -/
noncomputable def term : (n : ℕ) → (Fin (K^n) → Hidden) →
    (q : (packHistory bottom epoch n).Index) →
      Tracked (Port K Team n) Param Gadget b (layout n ((packHistory bottom epoch n).term q))
  | 0, z, _ => base (z 0)
  | n+1, z, q =>
    let h := packHistory bottom epoch n
    let child := fun i : Fin K => h.term (q.1 i)
    let tagged := fun i : Fin K => term n (fun j => z (copyIndex K n (i,j))) (q.1 i)
    advance n child tagged q.2

omit [Fintype Hidden] in
/-- The product over the conditioned inputs is the sum over exactly the
public profile histories returned by the recursive outer packing procedure. -/
theorem sum_terms (values : Gadget → E) (top : ℕ)
    (exact : ∀ n, n < top → ∀ child tagged x, (∏ i, ((tagged i).valued values).tensor (fun p => x (i,p))) =
      ∑ q, ((advance n child tagged q).valued values).tensor x)
    (n : ℕ) (hn : n ≤ top) (z : Fin (K^n) → Hidden) (x : Ports (fun q : Fin (K^n) × P => bits q.2)) :
    (∏ i, ((base (z i)).valued values).tensor (fun p => x (i,p))) =
      ∑ q, ((term layout bottom epoch base advance n z q).valued values).tensor
        (nestedPorts bits K n x) := by
  induction n with
  | zero =>
    exact (Fintype.prod_unique (fun i : Fin 1 => ((base (z i)).valued values).tensor (fun p => x (i,p)))).trans
      (Fintype.sum_unique (fun _ : PUnit => ((base (z 0)).valued values).tensor (fun p => x (0,p)))).symm
  | succ n ih =>
    let h := packHistory bottom epoch n
    let val := fun i : Fin (K^(n+1)) => ((base (z i)).valued values).tensor (fun p => x (i,p))
    have flat := (copyIndex K n).prod_comp val
    rw [Fintype.prod_prod_type] at flat
    refine flat.symm.trans ?_
    let z' := fun (i : Fin K) (j : Fin (K^n)) => z (copyIndex K n (i,j))
    let x' := fun (i : Fin K) (p : Fin (K^n) × P) => x (copyIndex K n (i,p.1),p.2)
    trans ∏ i : Fin K, ∑ q : h.Index,
      ((term layout bottom epoch base advance n (z' i) q).valued values).tensor (nestedPorts bits K n (x' i))
    · exact Finset.prod_congr rfl fun i _ => ih (by omega) (z' i) (x' i)
    rw [Fintype.prod_sum]
    change _ = ∑ q : Σ c : Fin K → h.Index, (epoch n (fun i => h.term (c i))).Index, _
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro c _
    exact exact n (by omega) (fun i => h.term (c i))
      (fun i => term layout bottom epoch base advance n (z' i) (c i)) (nestedPorts bits K (n+1) x)

/-- Sum over all fine inputs as well, commuting the finite hidden choices
past the public profile enumeration. This order matches a processor that
chooses the common public history before reading private cell factors. -/
theorem sum_private_and_public (values : Gadget → E) (top : ℕ)
    (exact : ∀ n, n < top → ∀ child tagged x, (∏ i, ((tagged i).valued values).tensor (fun p => x (i,p))) =
      ∑ q, ((advance n child tagged q).valued values).tensor x)
    (n : ℕ) (hn : n ≤ top) (x : Ports (fun q : Fin (K^n) × P => bits q.2)) :
    (∏ i, ∑ z : Hidden, ((base z).valued values).tensor (fun p => x (i,p))) =
      ∑ q, ∑ z : Fin (K^n) → Hidden, ((term layout bottom epoch base advance n z q).valued values).tensor
        (nestedPorts bits K n x) := by
  rw [Fintype.prod_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => sum_terms layout bottom epoch base advance values top exact n hn z x

end Diagonal.CellEntries.Outer

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryBroadcastRAM
section
/-! # Reading the dependent outer pack history from the native header copy

The first copied word is the evaluation mode. The reserved profile word begins
one address later, before the declarations and subtotal claims. The physical
bits include the forced zero suffix of the profile reservation. The public
profile equivalence decodes them to the original dependent history index and
its represented final state.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP.BurstRAM VPVNP.VerifierNetwork Packing TeamContraction JointHeader
open DiagonalResidueRAM (word word_val)
open RoutingISA (readings)

variable {R d w reserve : ℕ}

/-- Read the first auxiliary field of the evaluation header from the actual RAM. -/
def profileRAM (m : Memory w) (base : ℕ) (i : Fin reserve) : Bool :=
  decide ((m (base+1+i.val)).val = 1)

/-- The profile precedes every declaration and subtotal word. The returned machine word
is exactly the Boolean field bit at the specified offset, also when the machine width is zero. -/
theorem profile_word_at {m : Memory w} {base tallyBits : ℕ} (profile : Fin reserve → Bool)
    (declarations : List Bool) (claims : Fin R → Fin d → ℕ)
    (copy : FlatAt m base (evaluation (List.ofFn profile ++ declarations) tallyBits claims))
    (i : Fin reserve) : m (base+1+i.val) = word w (profile i).toNat := by
  have tail := FlatAt.right (xs := [true])
    (ys := (List.ofFn profile ++ declarations) ++ (DiagonalTallyRAM.broadcast tallyBits claims).flatten) copy
  have bank : FlatAt m (base+1) (List.ofFn profile) := tail.left.left
  have hi : i.val < (List.ofFn profile).length := by simp
  have h := bank ⟨i.val,hi⟩
  change m (base+1+i.val) = word w (List.ofFn profile)[i.val].toNat at h
  simpa only [List.getElem_ofFn] using h

/-- Optional zero padding of the common physical header leaves each profile read at
the same absolute address. -/
theorem profile_word_at_padded {m : Memory w} {base tallyBits extra : ℕ} (profile : Fin reserve → Bool)
    (declarations : List Bool) (claims : Fin R → Fin d → ℕ)
    (copy : FlatAt m base (padded (evaluation (List.ofFn profile ++ declarations) tallyBits claims) extra))
    (i : Fin reserve) : m (base+1+i.val) = word w (profile i).toNat :=
  profile_word_at profile declarations claims copy.left i

/-- At positive width, the natural readings of every copied profile bit are precisely zero or one. -/
theorem profile_reading_at {m : Memory w} {base tallyBits extra : ℕ} (hw : 0 < w)
    (profile : Fin reserve → Bool) (declarations : List Bool) (claims : Fin R → Fin d → ℕ)
    (copy : FlatAt m base (padded (evaluation (List.ofFn profile ++ declarations) tallyBits claims) extra))
    (i : Fin reserve) : readings m (base+1+i.val) = (profile i).toNat := by
  change (m _).val = _
  rw [profile_word_at_padded profile declarations claims copy, word_val _ _
    ((Bool.toNat_lt _).trans_le (Nat.one_lt_two_pow hw.ne'))]

/-- Decode the whole fixed-width bank directly from RAM, before consuming declarations
and tally bits. -/
theorem profileRAM_eq_of_copy {m : Memory w} {base tallyBits extra : ℕ} (hw : 0 < w)
    (profile : Fin reserve → Bool) (declarations : List Bool) (claims : Fin R → Fin d → ℕ)
    (copy : FlatAt m base (padded (evaluation (List.ofFn profile ++ declarations) tallyBits claims) extra)) :
    profileRAM m base = profile := by
  funext i
  change decide (readings m (base+1+i.val) = 1) = profile i
  rw [profile_reading_at hw profile declarations claims copy i]
  cases profile i <;> rfl

/-- Reading the unpadded header gives the same entire profile bank. -/
theorem profileRAM_eq {m : Memory w} {base tallyBits : ℕ} (hw : 0 < w)
    (profile : Fin reserve → Bool) (declarations : List Bool) (claims : Fin R → Fin d → ℕ)
    (copy : FlatAt m base (evaluation (List.ofFn profile ++ declarations) tallyBits claims)) :
    profileRAM m base = profile :=
  profileRAM_eq_of_copy (extra := 0) hw profile declarations claims (by simpa [padded] using copy)

/-- A valid physical profile copy has the zero machine word at every unused
reserved position, independently of any subsequent declaration or claim. -/
theorem profileRAM_padding {α : Type*} {active : ℕ} (order : α ≃ Fin active) (fit : active ≤ reserve)
    (ok : (α → Bool) → Prop) {m : Memory w} {base tallyBits extra : ℕ}
    (profile : Fin reserve → Bool) (valid : validProfile order fit ok profile)
    (declarations : List Bool) (claims : Fin R → Fin d → ℕ)
    (copy : FlatAt m base (padded (evaluation (List.ofFn profile ++ declarations) tallyBits claims) extra))
    (i : Fin reserve) (hi : active ≤ i.val) : m (base+1+i.val) = 0 := by
  rw [profile_word_at_padded profile declarations claims copy i,valid.2 i hi]
  rfl

/-- Removing the reserved zero suffix from a broadcast word restores all the bits
of the checked encoder, including encoders whose states carry capacity proofs. -/
theorem readProfile_of_broadcast {I α : Type*} {active : ℕ} (order : α ≃ Fin active)
    (fit : active ≤ reserve) (ok : (α → Bool) → Prop) (checked : I ≃ {g // ok g}) (q : I) :
    readProfile order fit ((acceptedBroadcastOfEquiv order fit ok checked) q).val = (checked q).val := by
  change readProfile order fit (paddedProfile order (checked q).val) = _
  funext i
  simp [readProfile,paddedProfile]

/-- Exact physical readback for any checked outer profile equivalence. The recovered active
bits are the actual encoder output, and its inverse on the full padded bank recovers the index. -/
theorem decodeBroadcastOfEquiv_of_copy {I α : Type*} {active : ℕ} (order : α ≃ Fin active)
    (fit : active ≤ reserve) (ok : (α → Bool) → Prop) (checked : I ≃ {g // ok g}) (q : I)
    {m : Memory w} {base tallyBits extra : ℕ} (hw : 0 < w)
    (declarations : List Bool) (claims : Fin R → Fin d → ℕ) :
    let E := acceptedBroadcastOfEquiv order fit ok checked
    FlatAt m base (padded (evaluation (List.ofFn (E q).val ++ declarations) tallyBits claims) extra) →
    (∃ passed, E.symm ⟨profileRAM m base,passed⟩ = q) ∧
      readProfile order fit (profileRAM m base) = (checked q).val := by
  intro E copy
  have h := profileRAM_eq_of_copy hw (E q).val declarations claims copy
  refine ⟨⟨h ▸ (E q).property, E.injective ((E.apply_symm_apply _).trans (Subtype.ext h))⟩,?_⟩
  rw [h]
  exact readProfile_of_broadcast order fit ok checked q

variable {K T : ℕ} {A : ℕ → Type*} {W G : ℕ → Type} [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]
  {σ : Type*} [Fintype σ]
  (bottom : A 0) (epoch : ∀ j, (Fin K → A j) → ProfileSum (A (j+1)))
  (C : Codec (outerSystem T epoch) G) (rep : Represents A W) (step : Steps K T W G)
  (correct : LocalCorrect C rep step) (f : Frame σ (W 0)) (x : σ → Bool) (hx : rep 0 (f.eval x) bottom)
  (width : ℕ → ℕ) (order : ∀ j, G j ≃ Fin (width j)) (fit : broadcastWidth K width T ≤ reserve)

/-- The output state computed from a decoded physical profile represents exactly the
corresponding term of the dependent pack history. This also applies to factory histories,
whose term contains the physical pack and its routes. -/
theorem acceptedOuterBroadcast_state (q : (packHistory bottom epoch T).Index) :
    let bank := acceptedOuterBroadcast bottom epoch C rep step correct f x hx width order fit q
    rep T (output step T le_rfl (repeatLeaf K f T) x (readProfile (broadcastOrder K width order T) fit bank.val))
      ((packHistory bottom epoch T).term q) := by
  intro bank
  let Q := outerEquiv bottom epoch T (le_refl T)
  let idx := Q.symm q
  let code := encode C T (le_refl T) (repeatLeaf K bottom T) idx
  have read : readProfile (broadcastOrder K width order T) fit bank.val = code := by
    change readProfile (broadcastOrder K width order T) fit (paddedProfile (broadcastOrder K width order T) code) = code
    funext i
    simp [readProfile,paddedProfile]
  have hl (n : ℕ) : LeafState rep x n (repeatLeaf K bottom n) (repeatLeaf K f n) := by
    induction n with
    | zero => exact hx
    | succ n ih => exact fun _ => ih
  have hs := (semantics C rep step correct T le_rfl _ _ x (hl T) code).2 idx rfl
  rw [read]
  have finalState := outerEquiv_state bottom epoch T (le_refl T) idx
  change (packHistory bottom epoch T).term (Q idx) = _ at finalState
  rw [show Q idx = q from Q.apply_symm_apply q] at finalState
  exact finalState.symm ▸ hs

/-- Decoding from a valid physical RAM word recovers the unique history and its represented
final state. Distinct histories are distinguished even when their final packs agree. -/
theorem decodeOuterRAM {m : Memory w} {base : ℕ}
    (passed : validProfile (broadcastOrder K width order T) fit
      (fun g => flag step T le_rfl (repeatLeaf K f T) x g = true) (profileRAM m base)) :
    let E := acceptedOuterBroadcast bottom epoch C rep step correct f x hx width order fit
    let q := E.symm ⟨profileRAM m base,passed⟩
    (∃! i, (E i).val = profileRAM m base) ∧
      rep T (output step T le_rfl (repeatLeaf K f T) x
        (readProfile (broadcastOrder K width order T) fit (profileRAM m base)))
        ((packHistory bottom epoch T).term q) := by
  intro E q
  have eqv : E q = ⟨profileRAM m base,passed⟩ := E.apply_symm_apply _
  refine ⟨⟨q,congrArg Subtype.val eqv,fun i hi => E.injective (Subtype.ext (hi.trans (congrArg Subtype.val eqv).symm))⟩,?_⟩
  have state := acceptedOuterBroadcast_state bottom epoch C rep step correct f x hx width order fit q
  change rep T (output step T le_rfl (repeatLeaf K f T) x
    (readProfile (broadcastOrder K width order T) fit (E q).val)) ((packHistory bottom epoch T).term q) at state
  rwa [eqv] at state

/-- A genuine history written into the copied evaluation header decodes back to itself.
The subtotal bank, declaration bits and optional header padding may be arbitrary. -/
theorem decodeOuterRAM_of_copy {m : Memory w} {base tallyBits extra : ℕ} (hw : 0 < w)
    (q : (packHistory bottom epoch T).Index) (declarations : List Bool) (claims : Fin R → Fin d → ℕ) :
    let E := acceptedOuterBroadcast bottom epoch C rep step correct f x hx width order fit
    FlatAt m base (padded (evaluation (List.ofFn (E q).val ++ declarations) tallyBits claims) extra) →
    ∃ passed, E.symm ⟨profileRAM m base,passed⟩ = q := by
  intro E copy
  have h := profileRAM_eq_of_copy hw (E q).val declarations claims copy
  refine ⟨h ▸ (E q).property, ?_⟩
  apply E.injective
  exact (E.apply_symm_apply _).trans (Subtype.ext h)

/-- For the capacity-restricted factory encoder, accepted physical bits still
decode to the original unrestricted history index and its actual final routed pack. -/
theorem boundedOuterRAM_state (good : ∀ j, A j → Prop) (closed : Capacity.Closed (outerSystem T epoch) good)
    (leaf : {a // good 0 a}) (code : Codec (Capacity.restrict (outerSystem T epoch) good closed) G)
    (localOK : LocalCorrect code (fun j z a => rep j z a.val) step) (hLeaf : rep 0 (f.eval x) leaf.val)
    {m : Memory w} {base : ℕ} (passed : validProfile (broadcastOrder K width order T) fit
      (fun g => flag step T le_rfl (repeatLeaf K f T) x g = true) (profileRAM m base)) :
    let checked := acceptedOuterBounded epoch good closed leaf code rep step localOK f x hLeaf
    let E := acceptedBroadcastOfEquiv (broadcastOrder K width order T) fit _ checked
    let q := E.symm ⟨profileRAM m base,passed⟩
    rep T (output step T le_rfl (repeatLeaf K f T) x
      (readProfile (broadcastOrder K width order T) fit (profileRAM m base)))
      ((packHistory leaf.val epoch T).term q) := by
  intro checked E q
  have eqv : E q = ⟨profileRAM m base,passed⟩ := E.apply_symm_apply _
  have h := readProfile_of_broadcast (broadcastOrder K width order T) fit _ checked q
  change readProfile (broadcastOrder K width order T) fit (E q).val = (checked q).val at h
  rw [eqv] at h
  rw [h]
  exact acceptedOuterBounded_state epoch good closed leaf code rep step localOK f x hLeaf q

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryGuardedFrame
section
/-! # Wiring the physical profile reservation into the public history frame

The active profile fields use their child-major ordinals. The trailing reservation is checked
for zero in the same shared gate program as the original validity flag. Every selected output
bit refers directly to its original gate result.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP.VerifierNetwork ParseBatchVerifier
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {σ S V : Type*} [Fintype σ] [Fintype S] [Fintype V] {active reserve : ℕ}

def inputPin (order : S ≃ Fin active) (fit : active ≤ reserve) : σ ⊕ S → σ ⊕ Fin reserve :=
  Sum.elim Sum.inl (fun j => .inr ((order j).castLE fit))

def padPos (fit : active ≤ reserve) (j : Fin (reserve-active)) : Fin reserve := ⟨active+j.val,by omega⟩

def padCheck (fit : active ≤ reserve) : Expr ((σ ⊕ Fin reserve) ⊕ (V ⊕ Unit)) :=
  .and (.input (.inr (.inr ()))) (every fun j : Fin (reserve-active) => .not (.input (.inl (.inr (padPos fit j)))))

noncomputable def padPost (fit : active ≤ reserve) : Frame ((σ ⊕ Fin reserve) ⊕ (V ⊕ Unit)) (V ⊕ Unit) :=
  (((Frame.initial id).step (fun _ : Unit => padCheck fit)).withInput).select
    (Sum.elim (fun i => .inl (.inr (.inl i))) Sum.inr)

/-- A gate list taking the copied physical bits, retaining all live outputs and testing the
unused tail of the public profile array exactly once. -/
noncomputable def paddedFrame (f : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active)
    (fit : active ≤ reserve) : Frame (σ ⊕ Fin reserve) (V ⊕ Unit) :=
  (padPost fit).subst (f.subst (Frame.initial (inputPin order fit))).withInput

private theorem wired (order : S ≃ Fin active) (fit : active ≤ reserve)
    (x : σ → Bool) (word : Fin reserve → Bool) :
    (Frame.initial (inputPin order fit)).eval (Sum.elim x word) = Sum.elim x (readProfile order fit word) := by
  funext j; cases j <;> simp [inputPin,readProfile]

/-- Original output bits are read at the exact physical profile assignment. -/
theorem paddedFrame_state (f : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active)
    (fit : active ≤ reserve) (x : σ → Bool) (word : Fin reserve → Bool) (i : V) :
    (paddedFrame f order fit).eval (Sum.elim x word) (.inl i) =
      f.eval (Sum.elim x (readProfile order fit word)) (.inl i) := by
  simp [paddedFrame,padPost,wired]

/-- The gate guard rejects each malformed active assignment and every nonzero tail bit. -/
theorem paddedFrame_valid (f : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active)
    (fit : active ≤ reserve) (x : σ → Bool) (word : Fin reserve → Bool) :
    (paddedFrame f order fit).eval (Sum.elim x word) (.inr ()) = true ↔
      validProfile order fit (fun g => f.eval (Sum.elim x g) (.inr ()) = true) word := by
  let u := (f.subst (Frame.initial (inputPin order fit))).withInput.eval (Sum.elim x word)
  have hi : (Frame.initial (id : ((σ ⊕ Fin reserve) ⊕ (V ⊕ Unit)) → _)).eval u = u := funext (Frame.initial_eval id u)
  rw [paddedFrame,Frame.subst_eval]
  change (padPost fit).eval u (.inr ()) = true ↔ _
  simp only [padPost,Frame.select_eval,Sum.elim_inr,Frame.withInput_eval_inr,Frame.step_eval,hi,padCheck,
    StatementCircuit.Expr.eval,Bool.and_eq_true,every_eval,Bool.not_eq_true',validProfile]
  have original : u (.inr (.inr ())) = f.eval (Sum.elim x (readProfile order fit word)) (.inr ()) := by simp [u,wired]
  rw [original]
  apply and_congr_right; intro _
  have bit (j : Fin (reserve-active)) : u (.inl (.inr (padPos fit j))) = word (padPos fit j) := by simp [u]
  simp only [bit]
  refine ⟨fun h i hi => ?_,fun h j => h _ (by dsimp [padPos]; omega)⟩
  have eq : padPos fit (⟨i.val-active,by have := i.isLt; omega⟩ : Fin (reserve-active)) = i := Fin.ext (by dsimp [padPos]; omega)
  simpa only [eq] using h (⟨i.val-active,by have := i.isLt; omega⟩ : Fin (reserve-active))

/-- Only the padding checks and one final conjunction are added to the shared frame. -/
theorem paddedFrame_size (f : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active) (fit : active ≤ reserve) :
    (paddedFrame f order fit).size ≤ f.size + 3*(reserve-active)+3 := by
  have hv := every_size (fun j : Fin (reserve-active) =>
    (StatementCircuit.Expr.not (.input (.inl (.inr (padPos fit j)))) : Expr ((σ ⊕ Fin reserve) ⊕ (V ⊕ Unit)))) 2 (fun _ => le_rfl)
  have check : (padCheck (σ := σ) (V := V) fit).size ≤ 3*(reserve-active)+3 := by
    simp only [padCheck,StatementCircuit.Expr.size]; omega
  have h := Frame.step_size_le (Frame.initial (id : ((σ ⊕ Fin reserve) ⊕ (V ⊕ Unit)) → _))
    (fun _ : Unit => padCheck fit) _ (fun _ => check)
  simp only [Frame.initial_size,zero_add,Fintype.card_unit,one_mul] at h
  simpa only [paddedFrame,padPost,Frame.subst_size,Frame.withInput_size,Frame.select_size,Frame.initial_size,
    Nat.zero_add,Nat.add_assoc] using Nat.add_le_add_left h f.size

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.ShortenPublicRelative
section


/-!
# Finite relative site table for one shortening motion

A row stores the site's normalized position in the old catalog and the product
deck address of its tile. The chosen permutation and cleared matrices act on
the whole lifted point. The relative output depends only on the old catalog
entry and the low residues. The separate posttranslation affects its tile.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Crossing Catalog Epoch Cover Cover.AddressCircuit
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {I : Type*} [Fintype I] {q D m : ℕ} {K : Type*} [Field K]

/-- Integral lift of the tile containing each coordinate. -/
noncomputable def carry (x : HyperbolicHost I) : I → gamma 1 :=
  fun i => (toTile x i)⁻¹

omit [Fintype I] in
/-- Recovering a lifted point uses the carry of its own tile, including on seams. -/
theorem carry_smul_normalize (x : HyperbolicHost I) (i : I) :
    gammaSL 1 (carry x i) • normalize x i = x i := by
  change gammaSL 1 (toTile x i)⁻¹ • (gammaSL 1 (toTile x i) • x i) = x i
  rw [map_inv,inv_smul_smul]

/-- Actual lifted site after the permuted motion and the shared posttranslation. -/
noncomputable def moved (p : Pattern I D) (n : Fin p.moves) (shift : I → gamma 1)
    (x : HyperbolicHost I) : HyperbolicHost I :=
  translatePoint shift (motion (p.perm n) (p.matrix n) x)

/-- Contents of the relative point table at a low address, before any deep
level, tile translation or histogram has been chosen. -/
noncomputable def lowSite (p : Pattern I D) (n : Fin p.moves) (t : HyperbolicHost I)
    (key : I → Deck (1 + 2*p.depth)) : HyperbolicHost I :=
  WithLp.toLp 2 fun i =>
    Cover.Frame.relativeFrame (Cover.Frame.movedLowFrame (p.matrix n i)
      (key (p.perm n i)) (t (p.perm n i)).toSL2R) • UpperHalfPlane.I

private theorem frame_position (p : Pattern I D) (n : Fin p.moves)
    (shift : I → gamma 1) (x : HyperbolicHost I) (i : I) :
    (gammaSL 1 (shift i) * (p.matrix n i *
      (gammaSL 1 (carry x (p.perm n i)) * (normalize x (p.perm n i)).toSL2R))) •
        UpperHalfPlane.I = moved p n shift x i := by
  rw [mul_smul,mul_smul,mul_smul,UpperHalfPlane.toSL2R_smul_I,carry_smul_normalize]
  rfl

/-- The fixed table yields the exact normalized position of every lifted site.
All left posttranslations and all representatives of the same low key agree. -/
theorem lowSite_exact (p : Pattern I D) (n : Fin p.moves) (shift : I → gamma 1)
    (x : HyperbolicHost I) :
    lowSite p n (normalize x) (fun i => (carry x i : Deck (1 + 2*p.depth))) =
      normalize (moved p n shift x) := by
  ext1 i
  let j := p.perm n i
  let g := gammaSL 1 (shift i) * (p.matrix n i *
    (gammaSL 1 (carry x j) * (normalize x j).toSL2R))
  have hf : Cover.Frame.relativeFrame g = Cover.Frame.relativeFrame
      (Cover.Frame.movedLowFrame (p.matrix n i) (carry x j : Deck (1 + 2*p.depth))
        (normalize x j).toSL2R) := by
    dsimp only [g]
    rw [Cover.Frame.relativeFrame_translate,Cover.Frame.moved_relative_eq (p.clears n i)]
  change Cover.Frame.relativeFrame _ • UpperHalfPlane.I = _
  rw [← hf,Cover.Frame.relativeFrame,mul_smul,show g • UpperHalfPlane.I = _ from
    frame_position p n shift x i]
  rfl

/-- Successor catalog name of the moved site. The two members of a tie use
the same normalization and the catalog is shared by all choices of profile. -/
noncomputable def movedIndex (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) (n : Fin p.moves) (shift : I → gamma 1)
    (x : HyperbolicHost I) (hx : normalize x ∈ S) : ↥(p.nextSites e S) :=
  ⟨normalize (moved p n shift x),Finset.mem_union_left _
    (p.mem_movedSites S n x hx shift)⟩

/-- Finite lookup of the successor catalog index. An out-of-catalog row
has no index. Every input row arising from a physical lift has one. -/
noncomputable def lowIndex (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) (n : Fin p.moves) (t : ↥S)
    (key : I → Deck (1 + 2*p.depth)) : Option ↥(p.nextSites e S) :=
  if h : lowSite p n t.val key ∈ p.nextSites e S then some ⟨_,h⟩ else none

/-- All deep lifts of a catalogued row select its actual successor index
from the fixed table, before its high tile address is computed. -/
theorem lowIndex_exact (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) (n : Fin p.moves) (shift : I → gamma 1)
    (x : HyperbolicHost I) (hx : normalize x ∈ S) :
    lowIndex p e S n ⟨normalize x,hx⟩ (fun i => (carry x i : Deck (1 + 2*p.depth))) =
      some (movedIndex p e S n shift x hx) := by
  have h := lowSite_exact p n shift x
  have hm := (movedIndex p e S n shift x hx).property
  change normalize (moved p n shift x) ∈ p.nextSites e S at hm
  simp only [lowIndex,dite_eq_left (h ▸ hm),Option.some.injEq,Subtype.ext_iff]
  exact h

/-- Integral displacement supplied by the same low-residue table in one
factor. Its value is independent of the modulus at which it will be used. -/
noncomputable def lowCarry (p : Pattern I D) (n : Fin p.moves) (t : HyperbolicHost I)
    (i : I) (key : Deck (1 + 2*p.depth)) : gamma 1 :=
  Cover.Frame.frameCarry (Cover.Frame.movedLowFrame (p.matrix n i) key (t (p.perm n i)).toSL2R)

/-- The output deck name is the posttranslation times the modular correction
times the integral carry from the fixed table, with the permuted source factor. -/
theorem carry_exact (p : Pattern I D) (n : Fin p.moves) (shift : I → gamma 1)
    (x : HyperbolicHost I) (i : I) {d : ℕ} (hd : 1 ≤ d) :
    (carry (moved p n shift x) i : Deck (d+2*p.depth)) =
      (shift i : Deck (d+2*p.depth)) * Cover.Frame.placedTile (p.clears n i) hd
        (fun key => (lowCarry p n (normalize x) i key : Deck (d+2*p.depth)))
        (carry x (p.perm n i) : Deck (d+2*p.depth+2*p.depth)) := by
  change ((Cover.Frame.toBaseTile (moved p n shift x i))⁻¹ : Deck _) = _
  rw [← frame_position p n shift x i]
  change (Cover.Frame.frameCarry (_ * _) : Deck _) = _
  rw [Cover.Frame.frameCarry_translate,QuotientGroup.mk_mul,
    Cover.Frame.moved_carry_eq (p.clears n i) hd]
  rfl

/-- The canonical product tile wires of a lifted point. Enumerating the
factors only numbers the wires; the tile itself is obtained by normalization. -/
noncomputable def tileWord (enum : Fin q ≃ I) (l : ℕ) (x : HyperbolicHost I) :
    ProductSlots q l → Bool :=
  productWires l (fun i => (carry x (enum i) : Deck l))

/-- Wires read by one retained record in a pack. -/
noncomputable def siteInput (enum : Fin q ≃ I) (S : Finset (HyperbolicHost I))
    (l z : ℕ) (shift : I → gamma 1) (x : HyperbolicHost I) (hx : normalize x ∈ S) :
    ↥S ⊕ (ProductSlots q l ⊕ ProductSlots q z) → Bool :=
  rowInput (⟨normalize x,hx⟩ : ↥S) (fun i => (shift (enum i) : Deck l))
    (fun i => (carry x (enum i) : Deck z))

/-- Exact semantics of a moved public site row. The two outputs are the deep
tile address and the unique one-hot index in the next round's catalog. -/
def SiteRow (enum : Fin q ≃ I) (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) (n : Fin p.moves) (d : ℕ)
    (f : Frame (↥S ⊕ (ProductSlots q (d+2*p.depth) ⊕ ProductSlots q (d+2*p.depth+2*p.depth)))
      (ProductSlots q (d+2*p.depth) ⊕ ↥(p.nextSites e S))) : Prop :=
  ∀ shift x (hx : normalize x ∈ S),
    f.eval (siteInput enum S _ _ shift x hx) =
      Sum.elim (tileWord enum _ (moved p n shift x))
        (fun t => decide (t = movedIndex p e S n shift x hx))

set_option maxHeartbeats 1200000 in
/-- For a fixed motion every retained site's address and successor index are
computed by a shared Boolean circuit polynomial in the cover depth. -/
theorem siteRow_frames (enum : Fin q ≃ I) (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) (n : Fin p.moves) :
    ∃ C k : ℕ, ∀ d : ℕ, 1 ≤ d → ∃ f, SiteRow enum p e S n d f ∧ Frame.size f ≤ C*(d+1)^k := by
  let g (i : Fin q) := p.matrix n (enum i)
  let perm := (enum.trans (p.perm n)).trans enum.symm
  let types (t : ↥S) (j : Fin q) := (t.val (enum j)).toSL2R
  let classify (_ : ↥S) (u : Fin q → Cover.Frame.SL) (v : ↥(p.nextSites e S)) :=
    decide (v.val = WithLp.toLp 2 (fun i => u (enum.symm i) • UpperHalfPlane.I))
  obtain ⟨C,k,h⟩ := geometricPackRow_frames (T := ↥S) (I := ↥(p.nextSites e S))
    (g := g) (fun i => p.clears n (enum i))
  refine ⟨C,k,?_⟩
  intro d hd
  obtain ⟨f,hsize,he⟩ := h d hd perm types classify
  refine ⟨f,?_,hsize⟩
  intro shift x hx
  let old : ↥S := ⟨normalize x,hx⟩
  let mtx (i : Fin q) := gammaSL 1 (shift (enum i)) *
    (g i * (gammaSL 1 (carry x (enum (perm i))) * types old (perm i)))
  have hpos (i) : mtx i • UpperHalfPlane.I = moved p n shift x (enum i) := by
    simpa only [mtx,g,perm,Equiv.trans_apply,Equiv.apply_symm_apply,types,old]
      using frame_position p n shift x (enum i)
  have hrel : WithLp.toLp 2 (fun i => Cover.Frame.relativeFrame (mtx (enum.symm i)) •
      UpperHalfPlane.I) = normalize (moved p n shift x) := by
    ext1 i
    change Cover.Frame.relativeFrame _ • UpperHalfPlane.I = _
    rw [Cover.Frame.relativeFrame,mul_smul,hpos,Equiv.apply_symm_apply]
    rfl
  rw [siteInput,he]
  funext j
  cases j with
  | inl j =>
    change deckWires _ (Cover.Frame.frameCarry (mtx j.1) : Deck _) j.2 = _
    rw [Cover.Frame.frameCarry,hpos]
    rfl
  | inr j =>
    change decide (j.val = WithLp.toLp 2 (fun i => Cover.Frame.relativeFrame (mtx (enum.symm i)) •
      UpperHalfPlane.I)) = decide (j = movedIndex p e S n shift x hx)
    rw [hrel]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq,Subtype.ext_iff]; rfl)

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.ShortenPublicRelativeBank
section


/-!
# Successor rows for inserted terminals and bank sites

The relative seed address and the bank site are a single finite lookup key.
Their canonical chart fixes the lifted position before any counts are known.
The output row applies the shared seed translation to this position and
records the resulting tile together with its next-catalog index.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Catalog Epoch Crossing Cover Cover.AddressCircuit BorderVNP.StackFrame RationalHitting
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {I : Type*} [Fintype I] {q D m : ℕ} {K : Type*} [Field K]

/-- Fixed chart position of an inserted public site, indexed by bin and bank site. -/
noncomputable def bankPoint (p : Pattern I D) (e : PaidIdentity K D m) (t : Fin p.bins × BankSite e) :
    HyperbolicHost I := (p.chart t.1).atSite (bankPosition e t.2)

/-- The catalog index of an inserted site is chosen independently of its
seed tile, histogram and private bits. -/
noncomputable def bankIndex (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) (t : Fin p.bins × BankSite e) : ↥(p.nextSites e S) :=
  ⟨normalize (bankPoint p e t),
   Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩)⟩

/-- The type emitted from the finite key names the exact position in the
posttranslated tile, on its boundary as well as in its interior. -/
theorem bankIndex_exact (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) (t : Fin p.bins × BankSite e) (shift : I → gamma 1) :
    (bankIndex p e S t).val = normalize (translatePoint shift (bankPoint p e t)) :=
  (normalize_translate shift (bankPoint p e t)).symm

/-- Semantics of an inserted site descriptor. The input contains just the
one-hot seed/site key and the actual output-level tile of the seed. -/
def BankRow (enum : Fin q ≃ I) (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) (d : ℕ) (f : Frame ((Fin p.bins × BankSite e) ⊕ ProductSlots q d)
      (ProductSlots q d ⊕ ↥(p.nextSites e S))) : Prop :=
  ∀ t (shift : I → gamma 1),
    f.eval (Sum.elim (fun v => decide (v=t)) (productWires d fun i => (shift (enum i) : Deck d))) =
      Sum.elim (tileWord enum d (translatePoint shift (bankPoint p e t))) (fun v => decide (v = bankIndex p e S t))

private noncomputable def zeroTileInputs (T : Type*) [Fintype T] (q d : ℕ) :
    Frame (T ⊕ ProductSlots q d) (T ⊕ (ProductSlots q d ⊕ ProductSlots q d)) :=
  (Frame.initial id).step (fun j => match j with
    | .inl t => .input (.inl t)
    | .inr (.inl s) => .input (.inr s)
    | .inr (.inr s) => .const (deckWires d 1 s.2))

private theorem zeroTileInputs_size (T : Type*) [Fintype T] (q d : ℕ) :
    (zeroTileInputs T q d).size ≤ Fintype.card T + 180*q*(d+1) := by
  unfold zeroTileInputs
  apply (Frame.step_size_le _ _ 1 ?_).trans
  · simp [ProductSlots,Slots,OAI.Computability.BorderVNP.Cover.AddressCircuit.width]; ring_nf; exact le_rfl
  · rintro (t | s | s) <;> rfl

set_option maxHeartbeats 1200000 in
/-- One circuit for all seed addresses and profile sites at the indicated depth.
The fixed chart lookup and modular deck multiplication have polynomial cost. -/
theorem bankRow_frames (enum : Fin q ≃ I) (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) :
    ∃ C k : ℕ, ∀ d : ℕ, 1 ≤ d → ∃ f, BankRow enum p e S d f ∧ f.size ≤ C*(d+1)^k := by
  let T := Fin p.bins × BankSite e
  let g (_ : Fin q) : Cover.Frame.SL := 1
  have hg (i) : Cover.Frame.Clears (g i) 0 := Cover.Frame.clears_lattice 1 (Subgroup.one_mem _)
  obtain ⟨M,k,h⟩ := geometricPackRow_frames (T := T) (I := ↥(p.nextSites e S)) hg
  simp only [Nat.mul_zero,Nat.add_zero] at h
  let B : TimeBound := .const (Fintype.card T) + .const (180*q) * TimeBound.variable +
    .const M * TimeBound.variable^k
  obtain ⟨C,u,_,_,hB⟩ := B.growth
  refine ⟨C,u,?_⟩
  intro d hd
  let types (t : T) (i : Fin q) := (bankPoint p e t (enum i)).toSL2R
  let classify (t : T) (_ : Fin q → Cover.Frame.SL) (v : ↥(p.nextSites e S)) := decide (v = bankIndex p e S t)
  obtain ⟨row,hs,he⟩ := h d hd (Equiv.refl _) types classify
  refine ⟨row.subst (zeroTileInputs T q d),?_,?_⟩
  · intro t shift
    let v := Sum.elim (fun s : T => decide (s=t)) (productWires d fun i => (shift (enum i) : Deck d))
    have hread : (zeroTileInputs T q d).eval v = rowInput t (fun i => (shift (enum i) : Deck d)) (fun _ => (1 : Deck d)) := by
      funext j
      rcases j with t | s | s <;> simp [zeroTileInputs,v,rowInput,productWires,Expr.eval]
    change (row.subst _).eval v = _
    funext j
    rw [Frame.subst_eval,hread]
    have hout := he t (fun i => shift (enum i)) (fun _ => (1 : gamma 1))
    simp only [g,Equiv.refl_apply,map_one,one_mul,QuotientGroup.mk_one] at hout
    refine (congrFun hout j).trans ?_
    rcases j with ⟨i,s⟩ | v
    · change deckWires _ (Cover.Frame.frameCarry (gammaSL 1 (shift (enum i)) * types t i) : Deck _) s = _
      rw [Cover.Frame.frameCarry,mul_smul,UpperHalfPlane.toSL2R_smul_I]
      rfl
    · apply Bool.eq_iff_iff.mpr
      simp only [Sum.elim_inr,classify,decide_eq_true_eq]
  · rw [Frame.subst_size]
    have bound := hB (d+1) (by omega)
    simp only [B,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_pow,TimeBound.eval_variable,
      TimeBound.eval_const] at bound
    exact (Nat.add_le_add (zeroTileInputs_size T q d) hs).trans bound

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.ShortenPublicRelativeRounds
section


/-!
# Dynamic motion selection throughout the finite catalog sequence

Each row carries the motion chosen for its pack. Dispatching the finite
candidate list retains the modular cost of the individual site updates.
The bound is chosen once for the prepared rounds, before any cover depth.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Catalog Epoch Crossing Cover.AddressCircuit BorderVNP.StackFrame RationalHitting
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {I : Type*} [Fintype I] {q D m : ℕ} {K : Type*} [Field K]

/-- Semantics when the motion index is supplied on the row's input wires. -/
def MotionRow (enum : Fin q ≃ I) (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) (d : ℕ)
    (f : Frame (Fin p.moves ⊕ (↥S ⊕ (ProductSlots q (d+2*p.depth) ⊕
      ProductSlots q (d+2*p.depth+2*p.depth)))) (ProductSlots q (d+2*p.depth) ⊕ ↥(p.nextSites e S))) : Prop :=
  ∀ (n : Fin p.moves) shift x (hx : normalize x ∈ S),
    f.eval (Sum.elim (fun u => decide (u=n)) (siteInput enum S _ _ shift x hx)) =
      Sum.elim (tileWord enum _ (moved p n shift x)) (fun t => decide (t = movedIndex p e S n shift x hx))

/-- A single circuit per depth handles all motions. Every descriptor of a
pack may read the same one-hot motion choice and posttranslation. -/
theorem motionRow_frames (enum : Fin q ≃ I) (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) :
    ∃ C k : ℕ, ∀ d : ℕ, 1 ≤ d → ∃ f, MotionRow enum p e S d f ∧ f.size ≤ C*(d+1)^k := by
  choose C k h using siteRow_frames enum p e S
  let M := Finset.univ.sup C
  let u := Finset.univ.sup k
  let l : TimeBound := TimeBound.variable + .const (2*p.depth)
  let Y : TimeBound := .const (90*q) * l + .const (p.nextSites e S).card
  let B : TimeBound := 1 + .const (p.moves*M) * TimeBound.variable^u + Y * .const (4*p.moves+1)
  obtain ⟨A,b,_,_,hB⟩ := B.growth
  refine ⟨A,b,?_⟩
  intro d hd
  choose rows hr hs using fun i => h i d hd
  obtain ⟨f,hf,he⟩ := catalogDispatch rows
  refine ⟨f,?_,?_⟩
  · intro n shift x hx
    rw [he,hr n shift x hx]
  · have hb (i) : (rows i).size ≤ M*(d+1)^u := (hs i).trans (Nat.mul_le_mul
      (Finset.le_sup (Finset.mem_univ i)) (Nat.pow_le_pow_right (by omega) (Finset.le_sup (Finset.mem_univ i))))
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hb i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
    have hout : Fintype.card (ProductSlots q (d+2*p.depth) ⊕ ↥(p.nextSites e S)) = Y.eval (d+1) := by
      simp [ProductSlots,Slots,OAI.Computability.BorderVNP.Cover.AddressCircuit.width,Y,l,TimeBound.eval_add,TimeBound.eval_mul]
      ring
    have htotal := hB (d+1) (by omega)
    simp only [B,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_pow,TimeBound.eval_const,
      TimeBound.eval_numeral,TimeBound.eval_variable] at htotal
    rw [hout,Fintype.card_fin] at hf
    apply hf.trans
    rw [Nat.mul_assoc] at htotal
    exact (Nat.add_le_add_right (Nat.add_le_add_left hsum 1) _).trans htotal

/-- All chosen rounds have one depth-polynomial gate bound. The catalogs
may be prepared recursively from the preceding relative types. -/
theorem finiteRound_frames (enum : Fin q ≃ I) (e : PaidIdentity K D m)
    (initial : Finset (HyperbolicHost I)) (round : ℕ → Finset (HyperbolicHost I) → Pattern I D)
    (b : ℕ) :
    ∃ C k : ℕ, ∀ (j : Fin b) (d : ℕ), 1 ≤ d →
      let S := siteCatalogs e initial round j
      ∃ f, MotionRow enum (round j S) e S d f ∧ f.size ≤ C*(d+1)^k := by
  choose C k h using fun j : Fin b =>
    motionRow_frames enum (round j (siteCatalogs e initial round j)) e (siteCatalogs e initial round j)
  refine ⟨Finset.univ.sup C,Finset.univ.sup k,?_⟩
  intro j d hd
  obtain ⟨f,hf,hs⟩ := h j d hd
  exact ⟨f,hf,hs.trans (Nat.mul_le_mul (Finset.le_sup (Finset.mem_univ j))
    (Nat.pow_le_pow_right (by omega) (Finset.le_sup (Finset.mem_univ j))))⟩

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0314a
section


-- SOURCE OAI.Computability.BorderVNP.ResidueEntryScalar
section
/-!
# Canonical binary encoding of an arbitrary matrix scalar

Lemma 10.1 allows any element of the finite coefficient field in a matrix query.
The input supplies its prime-field basis coordinates in binary. A linear-size
arithmetic circuit reconstructs the scalar, so one reader handles the entire
coefficient field without storing a table of its elements.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryVerifier

open ResiduePins ResidueFourier ResidueBox ResidueIndex ResidueEntryInput ResidueEntryBudget
open ResidueEntryOutput ResidueEntryVerifierCore ResidueEntryField
open VPVNP ExactQuantumFactoring MvPolynomial
open scoped BigOperators Classical

/-- Little-endian base-two reconstruction using ring-valued bits. -/
def binaryValue {R : Type*} [Ring R] : (m : ℕ) → (Fin m → R) → R
  | 0, _ => 0
  | m+1, b => 2 * binaryValue m (b ∘ Fin.succ) + b 0

/-- Reconstruct the natural numeral inside the ring, in any characteristic. -/
theorem binaryValue_bits {R : Type*} [CommRing R] (m n : ℕ) (h : n < 2^m) :
    binaryValue m (fun i => if n.testBit i.val then (1 : R) else 0) = n := by
  induction m generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using h
    simp [binaryValue, hn]
  | succ m ih =>
    let k := n >>> 1
    have hk : k < 2 ^ m := by rw [pow_succ] at h; exact (Nat.div_lt_iff_lt_mul (by decide)).mpr h
    have hbits : (fun i : Fin (m+1) => if n.testBit i.val then (1:R) else 0) ∘ Fin.succ =
        (fun i => if k.testBit i.val then 1 else 0) := by
      funext i; simp [k, Nat.testBit_shiftRight, Nat.add_comm]
    have ht := n.bit_testBit_zero_shiftRight_one
    change Nat.bit (n.testBit 0) k = n at ht
    rw [binaryValue, hbits, ih _ hk]
    cases hbit : n.testBit 0 <;> simp [hbit, Nat.bit] at ht ⊢ <;> rw [← ht] <;> push_cast <;> ring

/-- Formal evaluation commutes with binary reconstruction. -/
theorem map_binaryValue {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) (m : ℕ) (b : Fin m → R) :
    φ (binaryValue m b) = binaryValue m (φ ∘ b) := by
  induction m with
  | zero => simp [binaryValue]
  | succ m ih => simp [binaryValue, ih, Function.comp_assoc, map_ofNat]

private theorem size_binaryValue {R σ : Type*} [CommRing R] (m : ℕ) (x : Fin m → σ) :
    circuitSize (binaryValue m (fun i => X (x i) : Fin m → MvPolynomial σ R)) ≤ 2*m := by
  induction m with
  | zero => simpa only [binaryValue, Nat.mul_zero, map_zero] using (circuitSize_C (σ := σ) (0:R)).le
  | succ m ih =>
    rw [binaryValue]
    let V := binaryValue m (fun i => (X (x i.succ) : MvPolynomial σ R))
    have hv : circuitSize V ≤ 2*m := ih (x ∘ Fin.succ)
    have hm := circuitSize_binOp_le .mul (C (2:R)) V
    have ha := circuitSize_binOp_le .add (C (2:R) * V) (X (x 0))
    simp only [BinOp.apply, circuitSize_C, circuitSize_X, Nat.zero_add, Nat.add_zero] at hm ha
    change circuitSize ((2 : MvPolynomial σ R) * V + X (x 0)) ≤ 2*(m+1)
    have bound : circuitSize (C (2:R) * V + X (x 0)) ≤ 2*(m+1) := by omega
    simpa only [map_ofNat] using bound

variable {σ ι E K : Type*} [Fintype σ] [Fintype ι] [Field E] [Field K] [Fintype K]
variable {p idx D d w : ℕ} [Fact p.Prime] [Algebra (ZMod p) E] [Algebra (ZMod p) K]

/-- The input coordinate words, interpreted through the field basis and embedding. -/
noncomputable def scalarPolynomial (σ : Type*) (idx m : ℕ) (BE : Module.Basis (Fin D) (ZMod p) E)
    (φ : E →+* K) : MvPolynomial (GadgetInput σ idx (Fin D) m) K :=
  ∑ j, C (φ (BE j)) * binaryValue m (fun i => X (.inr (j,i)))

omit [Fintype K] [Algebra (ZMod p) K] in
private theorem scalar_size (σ : Type*) (idx m : ℕ) (BE : Module.Basis (Fin D) (ZMod p) E)
    (φ : E →+* K) : circuitSize (scalarPolynomial σ idx m BE φ) ≤ D*(2*m+2) := by
  let term := fun j : Fin D => C (φ (BE j)) * binaryValue m
    (fun i => (X (.inr (j,i)) : MvPolynomial (GadgetInput σ idx (Fin D) m) K))
  have size_term (j : Fin D) : circuitSize (term j) ≤ 2*m+1 := by
    apply (circuitSize_binOp_le .mul ..).trans
    rw [circuitSize_C, Nat.zero_add]
    exact Nat.add_le_add_right (size_binaryValue m _) 1
  have size_sum (s : Finset (Fin D)) : circuitSize (∑ j ∈ s, term j) ≤ s.card*(2*m+2) := by
    induction s using Finset.induction_on with
    | empty => simpa using (circuitSize_C (σ := GadgetInput σ idx (Fin D) m) (0:K)).le
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj, Nat.add_mul, one_mul]
      have := size_term j
      exact (circuitSize_binOp_le .add ..).trans (by omega)
  simpa only [scalarPolynomial, term, Finset.card_univ, Fintype.card_fin] using size_sum Finset.univ

omit [Fintype σ] [Fintype K] [Algebra (ZMod p) K] in
private theorem scalar_eval (idx m : ℕ) (BE : Module.Basis (Fin D) (ZMod p) E) (φ : E →+* K)
    (a : E) (hm : p ≤ 2^m) (z : GadgetInput σ idx (Fin D) m → K)
    (hz : ∀ j i, z (.inr (j,i)) = if (BE.coord j a).val.testBit i.val then 1 else 0) :
    eval z (scalarPolynomial σ idx m BE φ) = φ a := by
  rw [scalarPolynomial, map_sum]
  conv_rhs => rw [← BE.sum_repr a, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, eval_C, map_binaryValue]
  have e : eval z ∘ (fun i : Fin m => X (.inr (j,i))) =
      (fun i => if (BE.coord j a).val.testBit i.val then 1 else 0) := by
    funext i; rw [Function.comp_apply, eval_X, hz]
  rw [e, binaryValue_bits m _ ((ZMod.val_lt _).trans_le hm)]
  change φ (BE j) * ((BE.coord j a).val : K) = φ (BE.coord j a • BE j)
  have hs : BE.coord j a • BE j = ((BE.coord j a).val : E) * BE j := by
    rw [Algebra.smul_def, ← map_natCast (algebraMap (ZMod p) E), ZMod.natCast_zmod_val]
  rw [hs, map_mul, map_natCast, mul_comm]

omit [Algebra (ZMod p) K] in
/-- One shared field circuit works for all additive-coordinate encodings of a coefficient,
all basis rows and all exponents. -/
theorem exists_scalar_dag (BE : Module.Basis (Fin D) (ZMod p) E) (φ : E →+* K)
    (q H width idx s m : ℕ) (hq : 0 < q) (hm : p ≤ 2^m)
    (hw : 2*H*q+3*H+q+width+1 < 2^idx) (g : ι → MvPolynomial (Option σ) E)
    (hwidth : width = (q-1) * ∑ t, (g t).totalDegree) (hg : ∀ t, circuitSize (g t) ≤ s) :
    ∃ n ≤ entryGateBudget (Fintype.card ι) (Fintype.card (Option σ)) s (q-1).size
        (Fintype.card Kˣ-1).size idx + D*(2*m+2)+1,
      ∃ c : Circuit K (GadgetInput σ idx (Fin D) m) n, ∀ a b : E, ∀ e μ k : Exponent σ,
        Fits H e → Fits H μ → Fits H k → ∀ x : Option σ → Kˣ,
        c.eval id (Sum.elim (queryAssignment q H width idx x (encode idx H e μ k) 1 (φ b))
          (fun (j,i) => if (BE.coord j a).val.testBit i.val then 1 else 0)) =
          pathSummand φ q g a b e μ k x := by
  let A := GadgetInput σ idx (Fin D) m
  let S := scalarPolynomial σ idx m BE φ
  obtain ⟨n, hn, c, hc⟩ := exists_rawEntryCircuit φ q H width idx s hq hw g hwidth hg
  let c' := c.subst (fun i => Sum.inl (Sum.inl i : A)) id
  obtain ⟨r, hr⟩ := circuitSize_spec S
  refine ⟨n+circuitSize S+1, Nat.add_le_add_right (Nat.add_le_add hn (scalar_size σ idx m BE φ)) _,
    c'.combine .mul r, ?_⟩
  intro a b e μ k he hμ hk x
  let y := queryAssignment q H width idx x (encode idx H e μ k) (1:K) (φ b)
  let z := Sum.elim y (fun j : Fin D × Fin m => if (BE.coord j.1 a).val.testBit j.2.val then (1:K) else 0)
  have hbase : c'.eval id z = pathSummand φ q g 1 b e μ k x := by
    simp only [c', Circuit.eval_subst, Sum.elim_inl]
    change c.eval id (queryAssignment q H width idx x (encode idx H e μ k) (1:K) (φ b)) = _
    simpa only [map_one] using hc 1 b e μ k he hμ hk x
  have hscalar : r.eval id z = φ a := by
    trans eval z r.polynomial
    · rw [Circuit.polynomial, Circuit.eval_hom]
      congr 1 <;> funext i <;> simp
    · rw [hr]
      exact scalar_eval idx m BE φ a hm z (fun _ _ => rfl)
  change (c'.combine .mul r).eval id z = _
  rw [Circuit.eval_combine, hbase, hscalar]
  simp only [BinOp.apply, pathSummand, map_one, one_mul]
  split_ifs <;> ring

end ResidueEntryVerifier

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueEntryScalarReader
section
/-! # A single polynomial-size entry reader for all field coefficients

The word-bank interpretation here is the additive prime-field basis encoding, with one
word per coefficient. The sum ranges over actual binary guesses. It therefore supplies
the arbitrary-scalar computation in Lemma 10.1 independently of the multiplicative
gadget encoding needed later for §11.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryVerifier

open VPVNP ExactQuantumFactoring Module ResidueEntryBudget ResidueEntryInput
open ResidueFourier ResiduePins ResidueBox ResidueIndex ResidueEntryOutput
open ResidueEntryVerifierCore ResidueEntryField
open scoped BigOperators Classical

/-- A single shared bounded Boolean circuit for all arbitrary scalar queries at the
given scale, with canonical additive basis coordinates and an exact prime-field count. -/
def ScalarEntryReader {σ ι E : Type*} [Fintype σ] [Fintype ι] [Field E] [Fintype E]
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) E] {D : ℕ} (BE : Basis (Fin D) (ZMod p) E)
    (q : ℕ) (hq : 0 < q) (H s : ℕ) (g : ι → MvPolynomial (Option σ) E) : Prop :=
    let width := (q-1) * ∑ t, (g t).totalDegree
    let idx := workWidth q H width
    let h := Fintype.card (Option σ)
    let b := Nat.clog 2 p
    let w := b+1
    ∃ N ≤ Fintype.card E * (width+1), width < N-1 ∧
      ∃ d, D ≤ Nat.clog 2 N ∧ d ≤ Nat.clog 2 N ∧ p ≤ N ∧
      ∃ circuit : BooleanNetwork (Fintype.card (Input σ idx D (Fin D) b d w b)) 1,
        circuit.net.count ≤ jointBudget h idx D d w D b
          (entryGateBudget (Fintype.card ι) h s (q-1).size (N-1-1).size idx + D*(2*b+2)+1) ∧
        ∀ (a : E) (μ : Exponent σ), Fits H μ → ∀ i j : Index (Fin D) σ H,
          (∑ guess : Guess σ d w b → Bool, if circuit.eval (number (Sum.elim
            (encodeQuery idx H b i.2.val μ j.2.val i.1 j.1 (fun l => (BE.coord l a).val)) guess)) 0
            then (1 : ZMod p) else 0) = weights BE H q hq g (.id E) μ a i j

/-- The concrete arbitrary-scalar reader on the bounded interpolation extension.
Both the field and the Boolean network are fixed before the coefficient, monomial
and two pin indices are supplied. -/
theorem exists_scalar_reader {σ ι E : Type*} [Fintype σ] [Fintype ι] [Field E] [Fintype E]
    (p : ℕ) [Fact p.Prime] [CharP E p] [Algebra (ZMod p) E] {D : ℕ}
    (BE : Basis (Fin D) (ZMod p) E) (q H s : ℕ) (hq : 0 < q)
    (g : ι → MvPolynomial (Option σ) E) (hg : ∀ t, circuitSize (g t) ≤ s) :
    ScalarEntryReader BE q hq H s g := by
  unfold ScalarEntryReader
  intro width idx h b w
  obtain ⟨K, hK, hfin, hAlgebra, φ, d, BK, hfield, hcard, hD, hd, hpN⟩ :=
    exists_bounded_grid_basis p BE width
  let N := Fintype.card K
  have hsize : Fintype.card Kˣ = N-1 := Fintype.card_units K
  have hp : p < 2^w := (dimensions_le BK (Nat.le_pow_clog Nat.one_lt_two N)).2.2
  choose π hπ using fun j => exists_coordinate_extension p φ (BE.coord j)
  obtain ⟨k, hk, C, hc⟩ := exists_scalar_dag BE φ.toRingHom q H width idx s b hq
    (Nat.le_pow_clog Nat.one_lt_two p) (workWidth_fit q H width) g rfl hg
  let F := verifier BK hp C (fieldNet (b := b) q H width BK (φ ∘ BE)) (valid p) yNet (project w BK π)
  have budget := joint_count (b := b) q H width BK hp C (φ ∘ BE) π
  rw [Fintype.card_fin] at budget
  rw [hsize] at hk
  refine ⟨N, hcard, hsize ▸ hfield, d, hD, hd, hpN, F, budget.trans (jointBudget_mono_dag h idx D d w D b hk), ?_⟩
  intro a μ hm i j
  have h := counted_scalar BE BK φ π hπ hp q H width hq g hfield a C i j μ
    (fun l => (BE.coord l a).val) (fun x => hc a (BE i.1) i.2.val μ j.2.val
      (fits_of_inBox i.2.property) hm (fits_of_inBox j.2.property) x)
  simpa only [build, Transcript.circuit_eval] using h

end ResidueEntryVerifier

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueGeometricReader
section
/-!
# The branch pin and entry reader for the signed universal table

The selected Frobenius power, common vector, distinguished index and both
shared readers precede the choice of the diagonal layout. The row circuit
bound is obtained directly from the chart advice that produced the place.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch ResidueBox ResiduePins ResidueEntryVerifier Module IsLocalRing MvPolynomial
open scoped BigOperators Classical

universe u

variable {Pin Wire Proc E : Type*} [Fintype Wire] [Fintype Proc]
  [Field E] [Fintype E] (p : ℕ) [Fact p.Prime] [CharP E p] [Algebra (ZMod p) E]

/-- The literal equations used for the arithmetic branch of the signed paired family. -/
noncomputable abbrev signedAdviceEquations (k s : ℕ)
    [Fintype (DegreeMonomial (Fin (2*(k+1))) (k+1))]
    (e : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (advice : CurveAdvice E (parameterCount (2*(k+1)) k s)) :=
  advice.equations (numberedTable E (2*(k+1)) k s)
    (Int.castRingHom E ∘ coeffVector (k+1) (rename e (Pstar (k+1))))
    (pairedDegreeExponent (k+1)) ((k+2)^(2*(k+1)))

/-- On the concrete branch of Proposition 9.2, one common matrix reader serves every
layout and input. For its distinguished index the claimed unit-plus-column identity
fails on at least one input of each expansion of the true signed row. -/
theorem geometric_signed_reader_fixed (k s : ℕ)
    [Fintype (DegreeMonomial (Fin (2*(k+1))) (k+1))]
    (e : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (advice : CurveAdvice E (parameterCount (2*(k+1)) k s))
    (branch : GeometricBranch (numberedTable E (2*(k+1)) k s)
      (Int.castRingHom E ∘ coeffVector (k+1) (rename e (Pstar (k+1))))
      (fun i => genericRow (signedAdviceEquations k s e advice i)))
    [Finite (ResidueField branch.place)]
    {D : ℕ} (B : Basis (Fin D) (ZMod p) E) (L : ℕ) (hL : Fintype.card Proc * (2*k+1) ≤ L) :
    let g := signedAdviceEquations k s e advice
    let h := parameterCount (2*(k+1)) k s
    let S := ∑ j, (g j).totalDegree
    let H := radius L S
    let I := Index (Fin D) (Fin h) H
    let size := adviceGateBudget (2*(k+1)) k s
    ∃ r > 0, p^r ≤ Fintype.card E * max (chartBoxPoleBudget h H S) 1 ∧ (∀ a : E, a ^ (p^r) = a) ∧
      ∃ (Ω : I → ZMod p) (star : I), Ω star ≠ 0 ∧
      ScalarEntryReader B (p^r) (pow_pos (Fact.out : p.Prime).pos r) H size g ∧
      (∀ (J : Type*) [Fintype J] (m : ℕ) (gadgets : J → E),
        GadgetEntryReader B (p^r) (pow_pos (Fact.out : p.Prime).pos r) H size g m gadgets) ∧
      ∀ (layout : Proc → Fin (k+1) → InputSlot Pin Wire) (encode : I → Pin → Bool)
        (Path : I → Type u) [∀ i, Fintype (Path i)]
        (μ : ∀ i, Path i → Fin h →₀ ℕ) (a : ∀ i, Path i → E),
        (∀ i, numberedSubstituted E k s e layout (encode i) =
          ∑ j, monomial (μ i j) (a i j)) →
        ∃ j, (signedContraction layout (encode j) : ZMod p) ≠
          (if j = star then 1 else 0) + ∑ i, ∑ l,
            entryWeight p B H (p^r) (pow_pos (Fact.out : p.Prime).pos r) g (μ i l) i j (a i l) := by
  intro g h S H I size
  obtain ⟨r,hr,hbound,hfix,Ω,star,hstar,hcol⟩ :=
    geometric_branch_excludes_unit_evaluator (Pin := Pin) (Wire := Wire) p k s e g branch B L hL
  have hg (i : Fin h) : VPVNP.circuitSize (g i) ≤ size := advice.equations_circuitSize ..
  refine ⟨r,hr,hbound,hfix,Ω,star,hstar,?_,?_,?_⟩
  · exact exists_scalar_reader p B (p^r) H size (pow_pos (Fact.out : p.Prime).pos r) g hg
  · intro J _ m gadgets
    exact exists_reader_over_base p B (p^r) H size m (pow_pos (Fact.out : p.Prime).pos r) g hg gadgets

  · intro layout encode Path _ μ a hex
    obtain ⟨j,hj⟩ := hcol layout encode Path μ a hex
    refine ⟨j, ?_⟩
    by_cases he : j = star
    · simpa only [ite_eq_left he] using hj
    · simpa only [ite_eq_right he] using hj

/-- On the concrete branch of Proposition 9.2, one common matrix reader serves every
layout and input. For its distinguished index the claimed unit-plus-column identity
fails on at least one input of each expansion of the true signed row. -/
theorem geometric_signed_reader (k s : ℕ)
    [Fintype (DegreeMonomial (Fin (2*(k+1))) (k+1))]
    (e : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (advice : CurveAdvice E (parameterCount (2*(k+1)) k s))
    (branch : GeometricBranch (numberedTable E (2*(k+1)) k s)
      (Int.castRingHom E ∘ coeffVector (k+1) (rename e (Pstar (k+1))))
      (fun i => genericRow (signedAdviceEquations k s e advice i)))
    [Finite (ResidueField branch.place)]
    {D : ℕ} (B : Basis (Fin D) (ZMod p) E) (L : ℕ) (hL : Fintype.card Proc * (2*k+1) ≤ L) :
    let g := signedAdviceEquations k s e advice
    let h := parameterCount (2*(k+1)) k s
    let S := ∑ j, (g j).totalDegree
    let H := radius L S
    let I := Index (Fin D) (Fin h) H
    let size := adviceGateBudget (2*(k+1)) k s
    ∃ r > 0, p^r ≤ Fintype.card E * max (chartBoxPoleBudget h H S) 1 ∧
      ∃ (Ω : I → ZMod p) (star : I), Ω star ≠ 0 ∧
      ScalarEntryReader B (p^r) (pow_pos (Fact.out : p.Prime).pos r) H size g ∧
      (∀ (J : Type*) [Fintype J] (m : ℕ) (gadgets : J → E),
        GadgetEntryReader B (p^r) (pow_pos (Fact.out : p.Prime).pos r) H size g m gadgets) ∧
      ∀ (layout : Proc → Fin (k+1) → InputSlot Pin Wire) (encode : I → Pin → Bool)
        (Path : I → Type u) [∀ i, Fintype (Path i)]
        (μ : ∀ i, Path i → Fin h →₀ ℕ) (a : ∀ i, Path i → E),
        (∀ i, numberedSubstituted E k s e layout (encode i) =
          ∑ j, monomial (μ i j) (a i j)) →
        ∃ j, (signedContraction layout (encode j) : ZMod p) ≠
          (if j = star then 1 else 0) + ∑ i, ∑ l,
            entryWeight p B H (p^r) (pow_pos (Fact.out : p.Prime).pos r) g (μ i l) i j (a i l) := by
  obtain ⟨r,hr,hb,_,Ω,star,hstar,reader,gadget,hex⟩ :=
    geometric_signed_reader_fixed (Pin := Pin) (Wire := Wire) p k s e advice branch B L hL
  exact ⟨r,hr,hb,Ω,star,hstar,reader,gadget,hex⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryNestedCost
section
/-! # Uniform cost of the actual nested epoch DAG, including both boundary frames -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Filter Packing Shortening.Adaptive TeamScales VPVNP.VerifierNetwork

variable {k b T : ℕ} {O : ℕ → Type} {W G : ℕ → ℕ → Type}
    [∀ t, Fintype (O t)] [∀ t j, Fintype (W t j)] [∀ t j, Fintype (G t j)]
    (inner : ∀ t, t<T → Steps k b (W t) (G t))
    (pre : ∀ t, t<T → Frame (Fin (k^b) × O t) (Fin (k^b) × W t 0))
    (post : ∀ t, t<T → Frame ((Fin (k^b) × O t) ⊕ W t b) (O (t+1)))

/-- The same outer tree consumes genuine subdivisions, all inner count fields,
and the returned rounded site bank at each successive epoch. -/
noncomputable def nestedSteps : Steps (k^b) T O (fun t => Slot k (G t) b) :=
  fun t ht => wrappedEpoch (pre t ht) (inner t ht) (post t ht)

/-- The fixed inner depth and fixed fan-in multiply the per-node cap by this
constant; the surrounding subdivision and rounding are each charged once. -/
def epochFactor (k b : ℕ) : ℕ := 2 + (k^b)*(1+b) + 2*(k^b)+4

theorem nestedSteps_size (hk : 0<k) (M : ℕ) (hM : 1≤M) (t : ℕ) (ht : t<T)
    (start : (pre t ht).size ≤ M) (finish : (post t ht).size ≤ M)
    (nodes : ∀ j (hj : j<b), (inner t ht j hj).size + (2*k+4) ≤ M) :
    (nestedSteps inner pre post t ht).size + (2*(k^b)+4) ≤ epochFactor k b*M := by
  have htree := (flatEpoch_size (inner t ht) M nodes).trans (historyTreeCost_le hk 1 M b)
  have hinner : (flatEpoch (inner t ht)).size ≤ (k^b)*((1+b)*M) :=
    htree.trans (Nat.mul_le_mul_left _ (by rw [Nat.add_mul,one_mul]; omega))
  have overhead : 2*(k^b)+4 ≤ (2*(k^b)+4)*M := Nat.le_mul_of_pos_right _ hM
  change (wrappedEpoch (pre t ht) (inner t ht) (post t ht)).size + _ ≤ _
  rw [wrappedEpoch_size]
  calc
    _ ≤ M + (k^b)*((1+b)*M) + M + (2*(k^b)+4)*M :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add start hinner) finish) overhead
    _ = _ := by unfold epochFactor; ring

/-- The outer node's true guess type is the disjoint union of its inner guesses,
with no rank, motion ordinal, padding or duplicate witnesses added by nesting. -/
theorem nestedSlots_size (k b M : ℕ) (hk : 0<k) (G : ℕ → Type) [∀ j, Fintype (G j)]
    (fields : ∀ j<b, Fintype.card (G j) ≤ M) : Fintype.card (Slot k G b) ≤ epochFactor k b*M := by
  have h := (slot_card_le k G b M fields).trans (historyTreeCost_le hk 0 M b)
  refine h.trans ?_
  unfold epochFactor
  ring_nf
  omega

private theorem repeated_size {σ U : Type} [Fintype σ] [Fintype U] (k : ℕ) (f : Frame σ U) (n : ℕ) :
    everyLeaf (fun g : Frame σ U => g.size ≤ f.size) n (repeatLeaf k f n) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact fun _ => ih

set_option maxHeartbeats 1200000 in
/-- Both kinds of public work on the actual epoch circuit fit the strict 0.92
exponent. The bound is uniform over the physical circuits for every absolute
level and over the number of processors in the specified range. -/
theorem eventually_nested_history_92 {α τ growth : ℝ} {k : ℕ} (b D Q : ℕ)
    (hα : α < 1/1000) (hτ : 0<τ) (hτ' : τ < α/100) (hk : 0<k)
    (hteams : τ*Real.logb 2 (k^b : ℕ) ≤ α) (hg : 1≤growth) (hgrowth : τ*Real.logb 2 growth ≤ α/10) :
    ∃ ω : ℝ, 0<ω ∧ ∀ A : ℝ, 0≤A → ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ) ≤ 2^((n:ℝ)^ω) →
      let T := epochs τ n
      let cap := A * (r*(n:ℝ)^(9/10:ℝ)) * (growth^T*width n α) * (logWidth r n:ℝ)^D
      ∀ (M : ℕ), (M:ℝ)≤cap →
      ∀ (σ : Type) [Fintype σ] (O : ℕ → Type) (W G : ℕ → ℕ → Type)
        [∀ t, Fintype (O t)] [∀ t j, Fintype (W t j)] [∀ t j, Fintype (G t j)]
        (f : Frame σ (O 0)) (inner : ∀ t, t<T → Steps k b (W t) (G t))
        (pre : ∀ t, t<T → Frame (Fin (k^b) × O t) (Fin (k^b) × W t 0))
        (post : ∀ t, t<T → Frame ((Fin (k^b) × O t) ⊕ W t b) (O (t+1))),
        f.size+1 ≤ M → (∀ t (ht : t<T), (pre t ht).size ≤ M ∧ (post t ht).size ≤ M) →
        (∀ t (ht : t<T) j (hj : j<b), (inner t ht j hj).size + (2*k+4) ≤ M) →
        (∀ t<T, ∀ j<b, Fintype.card (G t j) ≤ M) →
        ((Q*(compile (nestedSteps inner pre post) T le_rfl (repeatLeaf (k^b) f T)).size +
          Fintype.card (Slot (k^b) (fun t => Slot k (G t) b) T) : ℕ) : ℝ) < r*(n:ℝ)^(92/100:ℝ) := by
  have hteam : τ*Real.logb 2 ((k^b)^1 : ℕ) ≤ α := by simpa using hteams
  have hβ : 2*α+9/10+1/100+τ/2000 < (183:ℝ)/200 := by linarith
  obtain ⟨ω,hω,hwork⟩ := eventually_historyTreeCost_below 1 D hα hτ hτ' (pow_pos hk b) hteam hg hgrowth _ hβ
  refine ⟨ω,hω,fun A hA => ?_⟩
  let factor := epochFactor k b
  filter_upwards [hwork (factor*A) (by positivity),
    eventually_rpow_gap (show (183:ℝ)/200 < 92/100 by norm_num) (Q+1)] with n hb gap
  intro r hr hr' T cap M hM σ _ O W G _ _ _ f inner pre post hf hio hn hw
  have bound := hb r hr hr'
  dsimp only at bound
  simp only [Nat.one_mul] at bound
  have hcap : ((factor*M:ℕ):ℝ) ≤ (factor*A)*(r*(n:ℝ)^(9/10:ℝ))*(growth^T*width n α)*(logWidth r n:ℝ)^D := by
    push_cast
    calc
      _ ≤ factor*cap := mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg _)
      _ = _ := by dsimp [cap]; ring
  have hfac : 0<factor := by dsimp [factor,epochFactor]; omega
  have hleaf : ((f.size+1:ℕ):ℝ) ≤ (factor*M:ℕ) := by exact_mod_cast hf.trans (Nat.le_mul_of_pos_left M hfac)
  let steps := nestedSteps inner pre post
  let fs := repeatLeaf (k^b) f T
  have hg := compile_size steps T le_rfl fs f.size (factor*M) (repeated_size _ _ _)
    (fun t ht => nestedSteps_size inner pre post hk M (by omega) t ht (hio t ht).1 (hio t ht).2 (hn t ht))
  have hs := slot_card_le (k^b) (fun t => Slot k (G t) b) T (factor*M)
    (fun t ht => nestedSlots_size k b M hk (G t) (hw t ht))
  have gate : ((compile steps T le_rfl fs).size : ℝ) < r*(n:ℝ)^(183/200:ℝ) :=
    (by exact_mod_cast hg : ((compile steps T le_rfl fs).size : ℝ) ≤ historyTreeCost (k^b) (f.size+1) (factor*M) T).trans_lt
      (bound (f.size+1) (factor*M) (hleaf.trans hcap) hcap)
  have slots : (Fintype.card (Slot (k^b) (fun t => Slot k (G t) b) T):ℝ) < r*(n:ℝ)^(183/200:ℝ) :=
    (by exact_mod_cast hs : (Fintype.card (Slot (k^b) (fun t => Slot k (G t) b) T):ℝ) ≤
        historyTreeCost (k^b) 0 (factor*M) T).trans_lt
      (bound 0 (factor*M) (by simpa using (Nat.cast_nonneg (factor*M)).trans hcap) hcap)
  push_cast
  calc
    _ < (Q:ℝ)*(r*(n:ℝ)^(183/200:ℝ)) + r*(n:ℝ)^(183/200:ℝ) :=
      add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left gate.le (Nat.cast_nonneg _)) slots
    _ = r*((Q+1)*(n:ℝ)^(183/200:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg _)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryWrappedProjection
section
/-! # Passing an all-word projection through a full prepared and returned epoch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP.VerifierNetwork

variable {k b : ℕ} {V W G : ℕ → Type} [∀ j,Fintype (V j)] [∀ j,Fintype (W j)] [∀ j,Fintype (G j)]
variable {pick : ∀ j, V j → W j} {aug : Steps k b W G} {plain : Steps k b V G}
variable {X Y Z U : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype U]

/-- The physical input preparation and final placement may use all child arrays.
When their geometric fields commute on arbitrary valuations and the true inner
kernels do as well, the whole epoch projects on every word and every flag. -/
theorem StepsProject.wrappedEpoch (project : StepsProject pick aug plain) (before : Y → X) (after : U → Z)
    (a : Frame X (Fin (k^b) × W 0)) (v : Frame Y (Fin (k^b) × V 0))
    (endA : Frame (X ⊕ W b) Z) (endV : Frame (Y ⊕ V b) U)
    (prep : ∀ x i j, a.eval x (i,pick 0 j) = v.eval (x ∘ before) (i,j))
    (post : ∀ x y j,endA.eval (Sum.elim x y) (after j) = endV.eval (Sum.elim (x ∘ before) (y ∘ pick b)) j)
    (xg : X ⊕ Slot k G b → Bool) (result : Result U) :
    (PackedHistoryCircuit.wrappedEpoch a aug endA).eval xg (Sum.map after id result) =
      (PackedHistoryCircuit.wrappedEpoch v plain endV).eval (xg ∘ Sum.map before id) result := by
  let x := xg ∘ Sum.inl
  let g := xg ∘ Sum.inr
  have left : xg = Sum.elim x g := by funext z; cases z <;> rfl
  have right : xg ∘ Sum.map before id = Sum.elim (x ∘ before) g := by funext z; cases z <;> rfl
  have mid : Sum.elim (a.eval x) g ∘ Sum.map (Prod.map id (pick 0)) id = Sum.elim (v.eval (x ∘ before)) g := by
    funext z; cases z with
    | inl z => exact prep x z.1 z.2
    | inr z => rfl
  have inside (r : Result (V b)) := (project.flatEpoch (Sum.elim (a.eval x) g) r).trans
    (congrArg (fun y => (PackedHistoryCircuit.flatEpoch plain).eval y r) mid)
  rw [right,left]
  cases result with
  | inr z =>
    cases z
    exact (wrappedEpoch_flag a aug endA x g).trans ((inside (.inr ())).trans (wrappedEpoch_flag v plain endV _ g).symm)
  | inl z =>
    let wa := fun j => (PackedHistoryCircuit.flatEpoch aug).eval (Sum.elim (a.eval x) g) (.inl j)
    let wv := fun j => (PackedHistoryCircuit.flatEpoch plain).eval (Sum.elim (v.eval (x ∘ before)) g) (.inl j)
    have root : wa ∘ pick b = wv := funext fun j => inside (.inl j)
    have terminal := post x wa z
    rw [root] at terminal
    exact (congrFun (wrappedEpoch_state a aug endA x g) (after z)).trans
      (terminal.trans (congrFun (wrappedEpoch_state v plain endV _ g) z).symm)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryGeometryTable
section
/-! # Shared geometry output words for a physically addressed profile reservation

The public row emitter can read all original pins, the physical profile bank, and the final
history state. Its reference to the history's validity flag is kept separate from the words.
Only profile bits are runtime queries to the installed gate table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP.VerifierNetwork GeometryFrameEncoding Crossing

variable {σ S V : Type*} [Fintype σ] [Fintype S] [Fintype V] {active reserve o b : ℕ}

/-- All fixed public inputs are encoded in the advised gate descriptions. The varying
queries are exactly the bits copied from the physical profile reservation. -/
def profilePins (x : σ → Bool) : σ ⊕ Fin reserve → (Fin reserve ⊕ Fin 0) ⊕ Bool :=
  Sum.elim (Sum.inr ∘ x) (Sum.inl ∘ Sum.inl)

omit [Fintype σ] in
/-- Semantic interpretation of this literal pin table. -/
theorem profilePins_eval (x : σ → Bool) (word : Fin reserve → Bool) :
    (fun i => (profilePins x i).elim (Sum.elim word Fin.elim0) id) = Sum.elim x word := by
  funext i; cases i <;> rfl

/-- Retain the exact profile validity wire while sharing its entire history evaluation among
all public sparse output rows. The emitter may refer back to an earlier raw profile field. -/
noncomputable def exportRows (history : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active) (fit : active ≤ reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) : Frame (σ ⊕ Fin reserve) (Outputs o b) :=
  let take : (σ ⊕ Fin reserve) ⊕ V → (σ ⊕ Fin reserve) ⊕ (V ⊕ Unit) := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
  let h := paddedFrame history order fit
  (parallelFrame (emit.subst (Frame.initial take)) (Frame.initial (Sum.inr ∘ Sum.inr))).subst h.withInput

/-- Reading an emitted bit uses the true public pins and represented terminal state. -/
theorem exportRows_bit (history : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active) (fit : active ≤ reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : σ → Bool) (word : Fin reserve → Bool) (p : Fin o × Fin b) :
    (exportRows history order fit emit).eval (Sum.elim x word) (.inl p) =
      emit.eval (Sum.elim (Sum.elim x word) (fun v => history.eval (Sum.elim x (readProfile order fit word)) (.inl v))) p := by
  simp only [exportRows,Frame.subst_eval,parallelFrame_eval_inl]
  congr 1
  funext i
  cases i <;> simp [paddedFrame_state]

/-- The complete row emitter preserves the canonical profile test. -/
theorem exportRows_valid (history : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active) (fit : active ≤ reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : σ → Bool) (word : Fin reserve → Bool) :
    (exportRows history order fit emit).eval (Sum.elim x word) (.inr ()) = true ↔
      validProfile order fit (fun g => history.eval (Sum.elim x g) (.inr ()) = true) word := by
  simp [exportRows,paddedFrame_valid]

/-- The final compiled geometry advice uses the history and emitter gates exactly once, plus
three gates per padding bit and a constant guard cost. -/
theorem exportRows_size (history : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active) (fit : active ≤ reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : σ → Bool) :
    (GeometryFrameEncoding.compile (exportRows history order fit emit) (profilePins x)).size ≤
      4*(history.size+emit.size+3*(reserve-active)+3) := by
  apply (GeometryFrameEncoding.size_le ..).trans
  have h := paddedFrame_size history order fit
  simp only [exportRows,Frame.subst_size,parallelFrame_size,Frame.initial_size,Frame.withInput_size]
  omega

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalSiteFrame
section
/-!
# Computing a moved terminal site's tile from its stored row

The input is a relative catalog index and the product deck coordinates. Deep
levels use modular quaternion arithmetic. The finitely many shallow levels
use finite residue tables with the same geometric semantics.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Terminal

open Cover Cover.AddressCircuit Shortening Shortening.Catalog Shortening.PublicRelative Epoch
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open scoped Classical

variable {I : Type} [Fintype I] {q a : ℕ} (enum : Fin q ≃ I) (S : Finset (HyperbolicHost I))

/-- Stored relative catalog tag and tile coordinates at a lifted site. -/
noncomputable def liftRow (l : ℕ) (x : HyperbolicHost I) (hx : normalize x ∈ S) :
    ↥S ⊕ ProductSlots q l → Bool :=
  Sum.elim (fun t => decide (t=(⟨normalize x,hx⟩ : ↥S))) (tileWord enum l x)

/-- Geometric interpretation of the modular output on all attained rows. -/
def MovesSite {g : I → Cover.Frame.SL} (l : ℕ)
    (f : Frame (↥S ⊕ ProductSlots q (l+2*a)) (ProductSlots q l)) : Prop :=
  ∀ x (hx : normalize x ∈ S), f.eval (liftRow enum S (l+2*a) x hx) =
    tileWord enum l (motion (Equiv.refl I) g x)

private theorem deep_frames {g : I → Cover.Frame.SL} (hg : ∀ i, Cover.Frame.Clears (g i) a) :
    ∃ C k : ℕ, ∀ d : ℕ, 1 ≤ d → ∃ f, MovesSite (a := a) enum S (g := g) (d+2*a) f ∧
      f.size ≤ C*(d+1)^k := by
  let rel (t : ↥S) (i : Fin q) := (t.val (enum i)).toSL2R
  obtain ⟨C,k,h⟩ := geometricPackRow_frames (T := ↥S) (I := Empty) (fun i : Fin q => hg (enum i))
  refine ⟨C+90*q*(6*a+2)+S.card, max 1 k,?_⟩
  intro d hd
  let l := d+2*a
  let X := ↥S ⊕ ProductSlots q (l+2*a)
  obtain ⟨f,hsize,he⟩ := h d hd (Equiv.refl _) rel (fun _ _ j => j.elim)
  let pins : ↥S ⊕ (ProductSlots q l ⊕ ProductSlots q (l+2*a)) → Expr X := Sum.elim
    (fun t => .input (.inl t)) (Sum.elim (fun s => .const (productWires l (fun _ : Fin q => 1) s))
      (fun s => .input (.inr s)))
  let read := (Frame.initial id).step pins
  refine ⟨(f.select Sum.inl).subst read,?_,?_⟩
  · intro x hx
    let t : ↥S := ⟨normalize x,hx⟩
    let one (i : Fin q) : gamma 1 := 1
    let old i := carry x (enum i)
    have hr : read.eval (liftRow enum S _ x hx) =
        rowInput t (fun i => (one i : Deck l)) (fun i => (old i : Deck (l+2*a))) := by
      funext j
      rcases j with u | s | s <;> simp [read,pins,liftRow,rowInput,Expr.eval,one,old,t,tileWord]
    funext j
    rw [Frame.subst_eval,hr,Frame.select_eval,he t one old]
    change deckWires l (Cover.Frame.frameCarry (gammaSL 1 1 * (g (enum j.1) *
      (gammaSL 1 (carry x (enum j.1)) * (normalize x (enum j.1)).toSL2R))) : Deck l) j.2 = _
    rw [map_one,one_mul]
    unfold Cover.Frame.frameCarry
    rw [mul_smul,mul_smul,UpperHalfPlane.toSL2R_smul_I,carry_smul_normalize]
    rfl
  · have hr := Frame.step_size_le (Frame.initial (id : X → X)) pins 1 (by
        rintro (t | s | s) <;> rfl)
    have hout : read.size ≤ S.card + 90*q*(l+1)+90*q*(l+2*a+1) := by
      simpa [read,ProductSlots,StackFrame.Slots,width,Nat.mul_add,Nat.add_mul,Nat.mul_comm,Nat.mul_left_comm,
        Nat.mul_assoc,Nat.add_assoc] using hr
    have hu : (d+1)^k ≤ (d+1)^max 1 k := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have hlin : d+1 ≤ (d+1)^max 1 k := (pow_one (d+1)).symm.le.trans
      (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
    rw [Frame.subst_size,Frame.select_size]
    -- Wiring the fixed unit shift uses one gate per field.
    have h1 : S.card ≤ S.card*(d+1)^max 1 k := Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
    have hl : (l+1)+(l+2*a+1) ≤ (6*a+2)*(d+1)^max 1 k :=
      (show (l+1)+(l+2*a+1) ≤ (6*a+2)*(d+1) by dsimp [l]; nlinarith).trans
        (Nat.mul_le_mul_left _ hlin)
    have h₂ := Nat.mul_le_mul_left (90*q) hl
    have h₃ := Nat.mul_le_mul_left C hu
    rw [Nat.mul_add] at h₂
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc]
    omega

/-- The quotient point represented by a tile and a relative position. -/
private noncomputable def pointFromTile (l : ℕ) (z : UpperHalfPlane) : Deck l → Surface l :=
  Quotient.lift (fun b : gamma 1 => projectPoint l (gammaSL 1 b • z)) (by
    intro a b h
    have h' := QuotientGroup.leftRel_apply.mp h
    have hc : b.val * a.val⁻¹ ∈ gamma l := (gammaNormal _).mem_comm h'
    let c : gamma l := ⟨_,hc⟩
    apply Quotient.sound
    refine ⟨c,?_⟩
    change gammaSL 1 (b*a⁻¹) • (gammaSL 1 a • z) = _
    simp [mul_smul])

private theorem small_frame {g : I → Cover.Frame.SL} (hg : ∀ i, Cover.Frame.Clears (g i) a) (d : ℕ) :
    ∃ f, MovesSite (a := a) enum S (g := g) (d+2) f := by
  let l := d+2
  let z := l+2*a
  let A := ↥S × (Fin q → Deck z)
  let enc (v : A) : ↥S ⊕ ProductSlots q z → Bool :=
    Sum.elim (fun t => decide (t=v.1)) (productWires z v.2)
  let point (v : A) : SurfaceHost I z :=
    WithLp.toLp 2 fun i => pointFromTile z (v.1.val i) (v.2 (enum.symm i))
  let table (v : A) := productWires l fun i => productAddress (d+1)
    (productMotion l (Equiv.refl _) hg (point v)) (enum i)
  have inj : Function.Injective enc := by
    intro x y eqn
    apply Prod.ext
    · have hh := congrFun eqn (.inl x.1)
      simpa [enc] using hh
    · funext i
      apply deckWires_injective z
      exact funext fun j => congrFun eqn (.inr (i,j))
  obtain ⟨f,_,hf⟩ := lookupFrame enc inj table
  refine ⟨f,?_⟩
  intro x hx
  let key : A := (⟨normalize x,hx⟩,fun i => (carry x (enum i) : Deck z))
  have hp : point key = productProjection z x := by
    ext1 i
    change pointFromTile z (normalize x i) (carry x (enum (enum.symm i)) : Deck z) = _
    rw [Equiv.apply_symm_apply]
    change projectPoint z (gammaSL 1 (carry x i) • normalize x i) = _
    rw [carry_smul_normalize]; rfl
  have he : liftRow enum S z x hx = enc key := rfl
  rw [he,hf]
  change productWires l (fun i => productAddress (d+1) (productMotion l (Equiv.refl _) hg (point key)) (enum i)) = _
  rw [hp]; rfl

/-- For every output level at least two the actual rounded site address is
read by a polynomial-size shared circuit. The constants depend only on the
fixed motion and catalog. -/
theorem site_frames {g : I → Cover.Frame.SL} (hg : ∀ i, Cover.Frame.Clears (g i) a) :
    ∃ C k : ℕ, ∀ d, ∃ f, MovesSite (a := a) enum S (g := g) (d+2) f ∧ f.size ≤ C*(d+3)^k := by
  obtain ⟨C,k,hdeep⟩ := deep_frames enum S hg
  choose f hf using fun i : Fin (2*a) => small_frame enum S hg i.val
  let M := Finset.univ.sup (fun i => (f i).size)
  refine ⟨C+M,k,?_⟩
  intro d
  by_cases hd : d+1 < 2*a
  · let i : Fin (2*a) := ⟨d,by omega⟩
    refine ⟨f i,hf i,(Finset.le_sup (f := fun i => (f i).size) (Finset.mem_univ i)).trans ?_⟩
    exact (Nat.le_add_left M C).trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _))
  · obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show 2*a ≤ d+1 by omega)
    have hz : d+2 = (u+1)+2*a := by omega
    obtain ⟨y,hy,hs⟩ := hdeep (u+1) (by omega)
    rw [hz]
    refine ⟨y,hy,hs.trans ?_⟩
    exact Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_left (by omega) _)

end PackedHistoryCircuit.Terminal

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.ShortenPublicRelativeBatch
section


/-!
# Parallel site reconstruction on stable public row numbers

All retained sites of a copy read the very same selected motion and deck
translation. All inserted sites of a seed read the same bin and output tile.
A bank-site tag is hardwired by its row in the seed's fixed bank rectangle.
The batch uses one depth-polynomial gate allowance for each reserved site.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Catalog Epoch Crossing Cover Cover.AddressCircuit BorderVNP.StackFrame RationalHitting
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {I : Type*} [Fintype I] {q D m : ℕ} {K : Type*} [Field K]

/-- Shared per-copy fields, retained per-site fields and shared per-seed fields. -/
abbrev BatchPorts (q : ℕ) (p : Pattern I D) (S : Finset (HyperbolicHost I)) (d copies sites seeds : ℕ) :=
  (Fin copies × (Fin p.moves ⊕ ProductSlots q (d+2*p.depth))) ⊕
  (Fin sites × (↥S ⊕ ProductSlots q (d+2*p.depth+2*p.depth))) ⊕
  (Fin seeds × (Fin p.bins ⊕ ProductSlots q (d+2*p.depth)))

/-- Numbering used by the packed site rows, including padding and all fixed bank sites. -/
noncomputable def siteOrdinal (e : PaidIdentity K D m) (sites seeds : ℕ) :
    Fin sites ⊕ (Fin seeds × BankSite e) ≃ Fin (StaticRows.siteCapacity e sites seeds) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.prodCongr (Equiv.refl _)
    (Fintype.equivFin (BankSite e))).trans finProdFinEquiv)).trans finSumFinEquiv

/-- Wiring of one old site. Its selected candidate and shift are shared with
all other sites whose stable numbers belong to the same copy. -/
def oldPin (q : ℕ) (p : Pattern I D) (S : Finset (HyperbolicHost I)) (d : ℕ)
    {copies sites seeds : ℕ} (home : Fin sites → Fin copies) (r : Fin sites) :
    Fin p.moves ⊕ (↥S ⊕ (ProductSlots q (d+2*p.depth) ⊕ ProductSlots q (d+2*p.depth+2*p.depth))) →
      BatchPorts q p S d copies sites seeds
  | .inl n => .inl (home r,.inl n)
  | .inr (.inl t) => .inr (.inl (r,.inl t))
  | .inr (.inr (.inl s)) => .inl (home r,.inr s)
  | .inr (.inr (.inr s)) => .inr (.inl (r,.inr s))

/-- Read the seed bin and tile and form the joint bin/site tag of this bank row. -/
noncomputable def bankRead (q : ℕ) (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) (d copies sites : ℕ) {seeds : ℕ} (a : Fin seeds) (v : BankSite e) :
    Frame (BatchPorts q p S d copies sites seeds) ((Fin p.bins × BankSite e) ⊕ ProductSlots q (d+2*p.depth)) :=
  (Frame.initial id).step fun j => match j with
    | .inl (k,u) => if u=v then .input (.inr (.inr (a,.inl k))) else .const false
    | .inr s => .input (.inr (.inr (a,.inr s)))

private theorem bankRead_size (q : ℕ) (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) (d copies sites : ℕ) {seeds : ℕ} (a : Fin seeds) (v : BankSite e) :
    (bankRead q p e S d copies sites a v).size ≤ p.bins*Fintype.card (BankSite e) + 90*q*(d+2*p.depth+1) := by
  unfold bankRead
  apply (Frame.step_size_le _ _ 1 ?_).trans_eq
  · simp [ProductSlots,Slots,OAI.Computability.BorderVNP.Cover.AddressCircuit.width]; ring
  · rintro (⟨k,u⟩ | s)
    · by_cases h : u=v <;> simp [h,Expr.size]
    · rfl

/-- Correctness of the hardwired bank-site tag requires only the seed bin and its tile. -/
theorem bankRead_eval (enum : Fin q ≃ I) (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) (d copies sites : ℕ) {seeds : ℕ} (a : Fin seeds)
    (v : BankSite e) (z : BatchPorts q p S d copies sites seeds → Bool)
    (k : Fin p.bins) (shift : I → gamma 1)
    (hz : ∀ s, z (.inr (.inr (a,s))) = Sum.elim (fun u => decide (u=k))
      (productWires _ fun i => (shift (enum i) : Deck _)) s) :
    (bankRead q p e S d copies sites a v).eval z =
      Sum.elim (fun u => decide (u=(k,v))) (productWires _ fun i => (shift (enum i) : Deck _)) := by
  funext j
  rcases j with ⟨h,u⟩ | s
  · by_cases he : u=v
    · subst u
      simp [bankRead,Expr.eval,hz]
    · simp [bankRead,he,Expr.eval]
  · simp [bankRead,Expr.eval,hz]

/-- Physical output of any occupied site row. Each premise describes just the
fields read by this row, so arbitrary padding rows never require catalog data. -/
structure BatchRows (enum : Fin q ≃ I) (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) (d : ℕ) {copies sites seeds : ℕ} (home : Fin sites → Fin copies)
    (f : Frame (BatchPorts q p S d copies sites seeds) (Fin (StaticRows.siteCapacity e sites seeds) ×
      (ProductSlots q (d+2*p.depth) ⊕ ↥(p.nextSites e S)))) : Prop where
  /-- Semantics at an occupied retained row. -/
  old : ∀ (z : BatchPorts q p S d copies sites seeds → Bool) r n shift x (hx : normalize x ∈ S),
    z ∘ oldPin q p S d home r = Sum.elim (fun u => decide (u=n)) (siteInput enum S _ _ shift x hx) →
      ∀ j, f.eval z (siteOrdinal e sites seeds (.inl r),j) =
        Sum.elim (tileWord enum _ (moved p n shift x)) (fun t => decide (t = movedIndex p e S n shift x hx)) j
  /-- Semantics at an occupied seed rectangle. -/
  bank : ∀ (z : BatchPorts q p S d copies sites seeds → Bool) a v k (shift : I → gamma 1),
    (∀ s, z (.inr (.inr (a,s))) = Sum.elim (fun u => decide (u=k))
      (productWires _ fun i => (shift (enum i) : Deck _)) s) →
      ∀ j, f.eval z (siteOrdinal e sites seeds (.inr (a,v)),j) =
        Sum.elim (tileWord enum _ (translatePoint shift (bankPoint p e (k,v))))
          (fun t => decide (t = bankIndex p e S (k,v))) j

set_option maxHeartbeats 1200000 in
/-- The gate bound is linear in the number of reserved sites times a fixed
polynomial in the cover depth. There is no multiplicative bit-width or tile-count scan. -/
theorem batchRow_frames (enum : Fin q ≃ I) (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) :
    ∃ C k : ℕ, ∀ d : ℕ, 1 ≤ d → ∀ (copies sites seeds : ℕ) (home : Fin sites → Fin copies),
      ∃ f, BatchRows enum p e S d (seeds := seeds) home f ∧
        f.size ≤ (1 + StaticRows.siteCapacity e sites seeds) * C * (d+1)^k := by
  obtain ⟨M,u,hM⟩ := motionRow_frames enum p e S
  obtain ⟨B,v,hB⟩ := bankRow_frames enum p e S
  let l : TimeBound := TimeBound.variable + .const (2*p.depth)
  let bound : TimeBound := 1 + .const M * TimeBound.variable^u + .const (p.bins*Fintype.card (BankSite e)) +
    .const (90*q)*l + .const B*l^v
  obtain ⟨C,k,hC,_,hc⟩ := bound.growth
  refine ⟨C,k,?_⟩
  intro d hd copies sites seeds home
  let o := d+2*p.depth
  obtain ⟨old,hold,hs⟩ := hM d hd
  obtain ⟨bank,hbank,ht⟩ := hB o (by dsimp [o]; omega)
  let Row := Fin sites ⊕ (Fin seeds × BankSite e)
  let Y := ProductSlots q o ⊕ ↥(p.nextSites e S)
  let lane : Row → Frame (BatchPorts q p S d copies sites seeds) Y := Sum.elim
    (fun r => old.subst (Frame.initial (oldPin q p S d home r)))
    (fun a => bank.subst (bankRead q p e S d copies sites a.1 a.2))
  obtain ⟨out,hout,he⟩ := exists_parallelFrames (out := fun _ : Row => Y) lane
  refine ⟨out.select (fun j => ⟨(siteOrdinal e sites seeds).symm j.1,j.2⟩),⟨?_,?_⟩,?_⟩
  · intro z r n shift x hx hz j
    rw [Frame.select_eval,Equiv.symm_apply_apply,he]
    change (old.subst (Frame.initial (oldPin q p S d home r))).eval z j = _
    have read : (Frame.initial (oldPin q p S d home r)).eval z = z ∘ oldPin q p S d home r :=
      funext (Frame.initial_eval _ _)
    rw [Frame.subst_eval,read,hz]
    exact congrFun (hold n shift x hx) j
  · intro z a v k shift hz j
    rw [Frame.select_eval,Equiv.symm_apply_apply,he]
    change (bank.subst (bankRead q p e S d copies sites a v)).eval z j = _
    rw [Frame.subst_eval,bankRead_eval enum p e S d copies sites a v z k shift hz]
    exact congrFun (hbank (k,v) shift) j
  · have hl : l.eval (d+1) = o+1 := by simp [l,o]; omega
    have hb := hc (d+1) (by omega)
    simp only [bound,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_pow,TimeBound.eval_numeral,
      TimeBound.eval_const,TimeBound.eval_variable,hl] at hb
    have hlane (r : Row) : (lane r).size ≤ C*(d+1)^k := by
      rcases r with r | ⟨a,v⟩
      · change (old.subst (Frame.initial _)).size ≤ _
        rw [Frame.subst_size,Frame.initial_size,zero_add]
        omega
      · change (bank.subst (bankRead q p e S d copies sites a v)).size ≤ _
        rw [Frame.subst_size]
        have h := bankRead_size q p e S d copies sites a v
        change _ ≤ p.bins*Fintype.card (BankSite e) + 90*q*(o+1) at h
        omega
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hlane i)
    have hcard : Fintype.card Row = StaticRows.siteCapacity e sites seeds :=
      (Fintype.card_congr (siteOrdinal e sites seeds)).trans (Fintype.card_fin _)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hcard] at hsum
    have hone : 1 ≤ C*(d+1)^k := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hC.ne' (pow_ne_zero _ (by omega)))
    rw [Frame.select_size,add_mul,one_mul,Nat.add_mul,Nat.mul_assoc]
    exact hout.trans (Nat.add_le_add hone hsum)

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0332
section


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicRelativePlacement
section
/-!
# Exact site descriptors of every physical shortening profile

The packed input stores each copy motion and translation once, each retained
site's old catalog and tile at its existing row, and each seed's bin and tile
at its own address. The output at the existing static site number is proved
equal to the tile and catalog of the sewn placement for every public histogram.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Catalog Epoch Crossing CombiningStep Cover Cover.AddressCircuit
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {I : Type*} [Fintype I] {q D m : ℕ} [NeZero D] {K : Type*} [Field K]

noncomputable def atNamedRow {X Y : Type*} {n : ℕ} (name : X ↪ Fin n)
    (value : X → Y → Bool) (r : Fin n) (j : Y) : Bool :=
  if h : ∃ x, name x = r then value h.choose j else false

private theorem atNamedRow_eval {X Y : Type*} {n : ℕ} (name : X ↪ Fin n)
    (value : X → Y → Bool) (x : X) (j : Y) : atNamedRow name value (name x) j = value x j := by
  have h : ∃ u, name u = name x := ⟨x,rfl⟩
  simp only [atNamedRow,dite_eq_left h,name.injective h.choose_spec]

variable {P : Type*} {bits : P → ℕ} {A : Type} [Fintype A] (N : Pack D P bits K)
variable (bin : N.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)

/-- Packing the genuine geometric fields uses each actual row's stable name.
Unused input site and seed rows are zero-filled, including empty catalogs. -/
noncomputable def placementInput (enum : Fin q ≃ I) (p : Pattern I D) (S : Finset (HyperbolicHost I))
    (d lev : ℕ) (g : Placement (m := m) N bin perm I (SurfaceHost I (lev+1)))
    (a : PublicPlacement p S N bin perm lev g) {copies sites seeds : ℕ}
    (old : N.layout.Site ↪ Fin sites) (seed : A ↪ Fin seeds) (pick : Fin copies → Fin p.moves)
    (shift : Fin copies → I → gamma 1) : BatchPorts q p S d copies sites seeds → Bool :=
  Sum.elim (fun j => Sum.elim (fun n => decide (n=pick j.1))
    (productWires _ fun i => (shift j.1 (enum i) : Deck _)) j.2)
    (Sum.elim (fun j => atNamedRow old (fun v => Sum.elim
      (fun t => decide (t=(⟨normalize (a.oldLift v),a.oldType v⟩ : ↥S)))
      (tileWord enum _ (a.oldLift v))) j.1 j.2)
      (fun j => atNamedRow seed (fun s => Sum.elim (fun k => decide (k=a.code s))
        (productWires _ fun i => (a.deck s (enum i) : Deck _))) j.1 j.2))

/-- Wire encoding of the actual quotient site, with the output depth named
separately so that the positive quotient index can be written as a successor. -/
noncomputable def quotientRow (enum : Fin q ≃ I) (S : Finset (HyperbolicHost I)) {l : ℕ}
    (lev : ℕ) (hl : lev+1=l) (x : SurfaceHost I (lev+1)) : ProductSlots q l ⊕ ↥S → Bool :=
  Sum.elim (productWires l (fun i => hl ▸ productAddress lev x (enum i)))
    (fun t => decide (t.val=relative lev x))

private theorem quotientRow_projection (enum : Fin q ≃ I) (S : Finset (HyperbolicHost I)) {l : ℕ}
    (lev : ℕ) (hl : lev+1=l) (x : HyperbolicHost I) :
    quotientRow enum S lev hl (productProjection (lev+1) x) =
      Sum.elim (tileWord enum l x) (fun t => decide (t.val=normalize x)) := by
  subst l
  rfl

/-- The occupied old and seed rows of a physical placement. This contract
allows arbitrary bits at unused padded site names. -/
structure PlacementReads (enum : Fin q ≃ I) (p : Pattern I D) (S : Finset (HyperbolicHost I))
    {d copies sites seeds lev : ℕ} (home : Fin sites → Fin copies)
    (g : Placement (m := m) N bin perm I (SurfaceHost I (lev+1)))
    (a : PublicPlacement p S N bin perm lev g) (oldSite : N.layout.Site ↪ Fin sites) (seed : A ↪ Fin seeds)
    (z : BatchPorts q p S d copies sites seeds → Bool) : Prop where
  /-- The site's own row and the shared choice bank of its copy. -/
  old : ∀ v, z ∘ oldPin q p S d home (oldSite v) = Sum.elim (fun n => decide (n=a.copyMotion v))
    (siteInput enum S _ _ (a.oldDeck v) (a.oldLift v) (a.oldType v))
  /-- The relative seed bin and the shared seed tile. -/
  bank : ∀ s i, z (.inr (.inr (seed s,i))) = Sum.elim (fun k => decide (k=a.code s))
    (productWires _ fun j => (a.deck s (enum j) : Deck _)) i

omit [Field K] [Fintype A] in
/-- The canonical zero-padded source is one realization of the occupied-row contract. -/
theorem placementInput_reads (enum : Fin q ≃ I) (p : Pattern I D) (S : Finset (HyperbolicHost I))
    (d lev : ℕ) (g : Placement (m := m) N bin perm I (SurfaceHost I (lev+1)))
    (a : PublicPlacement p S N bin perm lev g) {copies sites seeds : ℕ}
    (old : N.layout.Site ↪ Fin sites) (seed : A ↪ Fin seeds) (pick : Fin copies → Fin p.moves)
    (shift : Fin copies → I → gamma 1) (home : Fin sites → Fin copies)
    (hp : ∀ v, pick (home (old v)) = a.copyMotion v) (hs : ∀ v, shift (home (old v)) = a.oldDeck v) :
    PlacementReads N bin perm enum p S home g a old seed
      (placementInput N bin perm enum p S d lev g a old seed pick shift) := by
  constructor
  · intro v
    funext j
    rcases j with j | j | j | j <;>
      simp only [placementInput,oldPin,Function.comp_apply,Sum.elim_inl,Sum.elim_inr,
        siteInput,rowInput,tileWord,hp,hs,atNamedRow_eval]
  · intro s i
    simp [placementInput,atNamedRow_eval]

set_option maxHeartbeats 1400000 in
/-- Every selected histogram has the same site-row circuit. Its answer at
each stable physical site number is the tile and relative position of that
specific retained site, terminal or bank site in the actual sewn placement. -/
theorem BatchRows.placement_rows_of_reads (enum : Fin q ≃ I) (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) {d copies sites seeds : ℕ} (home : Fin sites → Fin copies)
    {f : Frame (BatchPorts q p S d copies sites seeds) (Fin (StaticRows.siteCapacity e sites seeds) ×
      (ProductSlots q (d+2*p.depth) ⊕ ↥(p.nextSites e S)))} (batch : BatchRows enum p e S d home f)
    (lev : ℕ) (hl : lev+1=d+2*p.depth) (g : Placement (m := m) N bin perm I (SurfaceHost I (lev+1)))
    (a : PublicPlacement p S N bin perm lev g) (old : N.layout.Site ↪ Fin sites) (seed : A ↪ Fin seeds)
    (z : BatchPorts q p S d copies sites seeds → Bool)
    (reads : PlacementReads N bin perm enum p S home g a old seed z)
    (positive : N.layout.Edge → Bool) (counts : Counts e N bin perm)
    (v : (physical N bin perm e positive counts).Site) (j : ProductSlots q (d+2*p.depth) ⊕ ↥(p.nextSites e S)) :
    f.eval z
      (StaticRows.siteRows e N old seed v,j) =
      quotientRow enum (p.nextSites e S) lev hl (g.postSites N bin perm e positive counts v) j := by
  rcases v with v | ⟨s,v⟩
  · change N.layout.Site at v
    change f.eval z (siteOrdinal e sites seeds (.inl (old v)),j) =
      quotientRow enum (p.nextSites e S) lev hl (g.old v) j
    rw [batch.old z _ _ _ _ _ (reads.old v) j,a.moved v,quotientRow_projection]
    rcases j with j | j
    · rfl
    · apply Bool.eq_iff_iff.mpr
      simp only [Sum.elim_inr,decide_eq_true_eq,Subtype.ext_iff,movedIndex,moved]
  · change BankSite e at v
    change f.eval z (siteOrdinal e sites seeds (.inr (seed s,(v : BankSite e))),j) =
      quotientRow enum (p.nextSites e S) lev hl (g.project s ((g.chart s).atSite
        ((e.profile (SeedIntervals.blocks N.layout bin perm m s) (counts s).val).position v))) j
    rw [batch.bank z (seed s) v (a.code s) (a.deck s) (reads.bank s) j,a.projects,quotientRow_projection,a.chartEq,
      profile_position e _ _ v]
    rcases j with j | j
    · rfl
    · apply Bool.eq_iff_iff.mpr
      simp only [Sum.elim_inr,decide_eq_true_eq,Subtype.ext_iff,bankIndex,bankPoint,normalize_translate]

set_option maxHeartbeats 1400000 in
/-- Every selected histogram has the same site-row circuit. Its answer at
each stable physical site number is the tile and relative position of that
specific retained site, terminal or bank site in the actual sewn placement. -/
theorem BatchRows.placement_rows (enum : Fin q ≃ I) (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) {d copies sites seeds : ℕ} (home : Fin sites → Fin copies)
    {f : Frame (BatchPorts q p S d copies sites seeds) (Fin (StaticRows.siteCapacity e sites seeds) ×
      (ProductSlots q (d+2*p.depth) ⊕ ↥(p.nextSites e S)))} (batch : BatchRows enum p e S d home f)
    (lev : ℕ) (hl : lev+1=d+2*p.depth) (g : Placement (m := m) N bin perm I (SurfaceHost I (lev+1)))
    (a : PublicPlacement p S N bin perm lev g) (old : N.layout.Site ↪ Fin sites) (seed : A ↪ Fin seeds)
    (pick : Fin copies → Fin p.moves) (shift : Fin copies → I → gamma 1)
    (hp : ∀ v, pick (home (old v)) = a.copyMotion v) (hs : ∀ v, shift (home (old v)) = a.oldDeck v)
    (positive : N.layout.Edge → Bool) (counts : Counts e N bin perm)
    (v : (physical N bin perm e positive counts).Site) (j : ProductSlots q (d+2*p.depth) ⊕ ↥(p.nextSites e S)) :
    f.eval (placementInput N bin perm enum p S d lev g a old seed pick shift)
      (StaticRows.siteRows e N old seed v,j) =
      quotientRow enum (p.nextSites e S) lev hl (g.postSites N bin perm e positive counts v) j := by
  apply batch.placement_rows_of_reads N bin perm enum p e S home lev hl g a old seed _
  exact placementInput_reads N bin perm enum p S d lev g a old seed pick shift home hp hs


end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalStagedChart
section
/-! # The same residue pin and native reader at a selected signed branch

The word program, Frobenius power and distinguished index precede the later
layout and its private term expansion. The scalar entries of the weighted
reader are exactly the chosen common shortening and cube entries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResiduePins ResidueBox ResidueEntryInput
open DiagonalResidueRAM ResidueRates
open scoped Classical BigOperators

variable {K : Type*} [Field K] {D m : ℕ} {ι : Type} [Fintype ι]
variable {G : PaidIdentity K D m} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField G aux q k s ord}

/-- The scalar read at a fixed shortening or cube table position in the chart field. -/
noncomputable def AdvisedBranch.gadgets (chart : AdvisedBranch R) : G.Entry ⊕ ι → chart.E :=
  algebraMap R.E₀ chart.E ∘ R.entry

variable {Pin Wire : Type} [Fintype Wire]

/-- For this distinguished index, the paper's unit-plus-column rule fails on
some live input of every exact path expansion of the substituted network. -/
def ColumnFailure {E : Type} [Field E] {p d : ℕ} [Fact p.Prime] [Algebra (ZMod p) E]
    (B : Module.Basis (Fin d) (ZMod p) E) (H Q : ℕ) (hQ : 0 < Q)
    (teams r k s : ℕ) (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (g : Fin (pairedTableParameters (k+1) s) → MvPolynomial (Option (Fin (pairedTableParameters (k+1) s))) E)
    (star : Index (Fin d) (Fin (pairedTableParameters (k+1) s)) H) : Prop :=
  let h := pairedTableParameters (k+1) s
  ∀ (layout : Fin teams × Fin r → Fin (k+1) → InputSlot Pin Wire)
    (encode : Index (Fin d) (Fin h) H → Pin → Bool) (Path : Index (Fin d) (Fin h) H → Type)
    [∀ i, Fintype (Path i)] (μ : ∀ i, Path i → Fin h →₀ ℕ) (a : ∀ i, Path i → E),
    (∀ i, numberedSubstituted E k s ord layout (encode i) =
      ∑ j, monomial (μ i j) (a i j)) →
    ∃ j, (signedContraction layout (encode j) : ZMod p) ≠
      (if j = star then 1 else 0) + ∑ i, ∑ l, entryWeight p B H Q hQ g (μ i l) i j (a i l)

/-- A small border circuit supplies the branch separately via `common_reader_inputs`.
Every such branch with the proved numerical ceilings supplies a charged physical
reader at the very pin and power that rule out the live column identity. -/
theorem staged_chart_data (G : PaidIdentity K D m) (aux : ι → K) :
    ∃ A C : ℕ, ∀ (Pin Wire : Type) [Fintype Wire] {q k s : ℕ}
      {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField G aux q k s ord}
      (chart : AdvisedBranch R) (teams r multBits tally word T : ℕ),
      ReaderInputs chart teams r multBits T → tally ≤ T → word ≤ T →
      letI : Fact R.p.Prime := ⟨R.prime⟩
      letI := Fintype.ofFinite chart.E
      letI : Algebra (ZMod R.p) chart.E := ZMod.algebra _ _
      let h := pairedTableParameters (k+1) s
      let L := batchDegree teams h r k
      let H := radius L chart.degreeSum
      let d := Module.finrank (ZMod R.p) chart.E
      let B := Module.finBasis (ZMod R.p) chart.E
      let g := signedEquations chart.E k s ord chart.advice
      let size := adviceGateBudget (2*(k+1)) k s
      ∃ (e : ℕ) (_ : 0 < e),
        let Q := R.p^e
        let hQ := pow_pos R.prime.pos e
        let width := (Q-1)*chart.degreeSum
        (∀ a : chart.E, a^Q = a) ∧
        ∃ (Ω : Index (Fin d) (Fin h) H → ZMod R.p) (star : Index (Fin d) (Fin h) H), Ω star ≠ 0 ∧
          ColumnFailure (Pin := Pin) (Wire := Wire) B H Q hQ teams r k s ord g star ∧
          ∃ (hd : d ≤ 2^(T+6)) (hH : 2*H < 2^(T+6)) (N d' gates : ℕ),
            let x : ReaderSizes := ⟨h,size,Fintype.card (G.Entry ⊕ ι),multBits,T+6,tally,d,d',word,
              R.p,Q,H,width,N⟩
            x.stagedCharge gates ≤ A*(T+1)^C ∧ ∃ circuit,
              StagedEntries (Guess (Fin h) d' (Nat.clog 2 R.p+1) (Nat.clog 2 R.p))
                B Q H hQ hd hH g chart.gadgets multBits tally (k := gates) circuit := by
  obtain ⟨A,C,reader⟩ := uniform_staged_reader.{0,0}
  refine ⟨A,C,?_⟩
  intro Pin Wire _ q k s ord R chart teams r multBits tally word T cap ht hw
  let : Fact R.p.Prime := ⟨R.prime⟩
  let := Fintype.ofFinite chart.E
  let : Algebra (ZMod R.p) chart.E := ZMod.algebra _ _
  intro h L H d B g size
  let := Fintype.ofFinite (DegreeMonomial (Fin (2*(k+1))) (k+1))
  have hn : 0 < h := parameterCount_pos (by omega) k s
  obtain ⟨e,he,hpower,hfix,Ω,star,hstar,_,_,fail⟩ :=
    geometric_signed_reader_fixed.{0,0,0,0,0,0} (Pin := Pin) (Wire := Wire) R.p k s ord chart.advice chart.branch B L
      (processors_fit_degree teams h r k hn)
  have hp := pow_pos R.prime.pos e
  have fieldCap : Fintype.card chart.E ≤ 2^T := by
    simpa only [Nat.card_eq_fintype_card] using (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp cap.fieldBits
  have hL : L ≤ 2^T := (Nat.le_succ L).trans ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp cap.monomials)
  have hS : chart.degreeSum ≤ 2^T := (Nat.le_succ _).trans
    ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp cap.degrees)
  have gates (i : Fin h) : VPVNP.circuitSize (g i) ≤ size := chart.advice.equations_circuitSize ..
  obtain ⟨hd,hH,N,_,d',_,num,cost,circuit,entry⟩ := reader R.p B g chart.gadgets
    (R.p^e) L size multBits tally word T hp cap.parameters hL hS fieldCap cap.gates cap.labels
    cap.multiplicities ht hw hpower gates
  exact ⟨e,he,hfix,Ω,star,hstar,fail,hd,hH,N,d',num,cost,circuit,entry⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRealizedColumn
section
/-! # The concrete row expansion and live-column target for the fixed processor

Both equalities refer to the same programmed literals and physical wiring.
Every term records each selected parameter bit and the multiplicity of every
original scalar table position, even if that position contains zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch ResiduePins ResidueBox MvPolynomial
open scoped Classical BigOperators

variable {E Gadget Edge : Type} [Field E] [Fintype Gadget] [Fintype Edge]
variable {p d k s H Q pin : ℕ} [Fact p.Prime] [Algebra (ZMod p) E]

/-- Output required of the physical processor construction. The same placed
and programmed wiring computes the live universal-machine counts and the
numbered table polynomial. -/
structure RealizedBranchColumn (B : Module.Basis (Fin d) (ZMod p) E) (hQ : 0 < Q)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (g : Fin (pairedTableParameters (k+1) s) →
      MvPolynomial (Option (Fin (pairedTableParameters (k+1) s))) E)
    (values : Gadget → E) (hd : d ≤ 2^pin) (hH : 2*H < 2^pin)
    (star : Index (Fin d) (Fin (pairedTableParameters (k+1) s)) H)
    (teamsPred r t link inner : ℕ) (Edge : Type) [Fintype Edge] where
  /-- Literal bits and every real wire index of the programmed processor input. -/
  wiring : TeamContraction.Wiring teamsPred r t ((pairedTableParameters (k+1) s+2)*pin)
    link inner (k+1) Edge
  /-- Choices left free after fixing the substituted pin. -/
  Path : Index (Fin d) (Fin (pairedTableParameters (k+1) s)) H → Type
  [pathFinite : ∀ i, Fintype (Path i)]
  /-- Powers and table occurrences seen on each physical assignment. -/
  assigned : ∀ i, Path i → Tally (Fin (teamsPred+1)) (Fin (pairedTableParameters (k+1) s))
    Gadget (Nat.clog 2 (r*(2*k+1)+1))
  /-- Equation (11.2) on the substituted pin. -/
  expansion : ∀ i, numberedSubstituted E k s ord wiring.slot
    ((boxPinCodec (pairedTableParameters (k+1) s) hd hH).encode i) =
      ∑ j, monomial (assigned i j).exponents ((assigned i j).coefficient values)
  /-- Equation (11.3) on the live pin, evaluated by the same literal program. -/
  column : ∀ j, (signedContraction wiring.slot
      ((boxPinCodec (pairedTableParameters (k+1) s) hd hH).encode j) : ZMod p) =
      (if j = star then 1 else 0) + ∑ i, ∑ a, entryWeight p B H Q hQ g
        (assigned i a).exponents i j ((assigned i a).coefficient values)

attribute [instance] RealizedBranchColumn.pathFinite

/-- A realized column would contradict the actual arithmetic branch at its
distinguished pin. The fixed processor must supply both displayed equalities
for this very wiring in order to invoke the contradiction. -/
theorem RealizedBranchColumn.contradiction
    {B : Module.Basis (Fin d) (ZMod p) E} {hQ : 0 < Q}
    {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {g : Fin (pairedTableParameters (k+1) s) →
      MvPolynomial (Option (Fin (pairedTableParameters (k+1) s))) E}
    {values : Gadget → E} {hd : d ≤ 2^pin} {hH : 2*H < 2^pin}
    {star : Index (Fin d) (Fin (pairedTableParameters (k+1) s)) H}
    {teamsPred r t link inner : ℕ}
    (col : RealizedBranchColumn B hQ ord g values hd hH star teamsPred r t link inner Edge)
    (fail : ColumnFailure (Pin := Fin ((pairedTableParameters (k+1) s+2)*pin))
      (Wire := Layout.Wire teamsPred r link Edge) B H Q hQ (teamsPred+1) r k s ord g star) : False := by
  obtain ⟨j,hj⟩ := fail col.wiring.slot (boxPinCodec (pairedTableParameters (k+1) s) hd hH).encode
    col.Path (fun i a => (col.assigned i a).exponents)
    (fun i a => (col.assigned i a).coefficient values) col.expansion
  exact hj (col.column j)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSpecializedChart
section
/-! # The same finite-field scalar advice in a fixed geometric replay -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing MvPolynomial
open scoped Classical

variable {K : Type*} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {R : CommonField G aux q k s ord} (chart : AdvisedBranch R)

omit [Fintype ι] in
/-- The finite chart's shortening entries satisfy every integral relation in
the reference field. They occupy the first block of the shared scalar advice. -/
theorem AdvisedBranch.preserves_paid (f : MvPolynomial G.Entry ℤ)
    (h : eval₂Hom (Int.castRingHom K) G.entry f = 0) :
    eval₂Hom (Int.castRingHom chart.E) (chart.gadgets ∘ Sum.inl) f = 0 := by
  have hf := chart.preserves_tables (rename (Sum.inl : G.Entry → G.Entry ⊕ ι) f)
  simpa [AdvisedBranch.gadgets, eval₂Hom_rename, Function.comp_def, h] using hf

/-- The paid identity interpreted by the reader in this chart. Its public
histogram count, layouts and widths are those of the fixed reference identity. -/
noncomputable def AdvisedBranch.shortening : PaidIdentity chart.E D m :=
  G.specialize (chart.gadgets ∘ Sum.inl) chart.preserves_paid

omit [Fintype ι] in
/-- The reader fetches the shortening scalar at its exact joint table position. -/
theorem AdvisedBranch.shortening_entry (a : G.Entry) :
    chart.shortening.entry a = chart.gadgets (.inl a) := rfl

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalChosenReader
section
/-! # Concrete input to the live program at a boundary point

The public program receives a distinguished index and the staged Boolean
circuit for a matrix entry. The residue eigenvector is used in the proof and
occupies no part of the processor input.
-/

namespace OAI
namespace Computability
namespace BorderVNP

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput
open DiagonalResidueRAM ResidueRates VPVNP
open scoped Classical BigOperators

variable {K : Type*} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
variable {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
variable {R : CommonField G aux q k s ord}

/-- The box radius used simultaneously for the live and substituted pin. -/
noncomputable abbrev AdvisedBranch.pinRadius (chart : AdvisedBranch R) (teams r : ℕ) : ℕ :=
  radius (batchDegree teams (pairedTableParameters (k+1) s) r k) chart.degreeSum

/-- A field and pin reader, with all its concrete counting and memory resources.
The basis is shared with the matrix action. The pin only names the distinguished
coordinate, and the finite verifier accepts the matrix-entry witnesses. -/
structure ChosenReader (chart : AdvisedBranch R) [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
    (teams r multBits tally word pin : ℕ) where
  /-- Exponent in the extraction power of the prime characteristic. -/
  power : ℕ
  positive : 0 < power
  fixes : ∀ a : chart.E, a^(R.p^power) = a
  /-- The one index that the unit branch is programmed to recognize. -/
  star : Index (Fin (Module.finrank (ZMod R.p) chart.E)) (Fin (pairedTableParameters (k+1) s))
    (chart.pinRadius teams r)
  rankFits : Module.finrank (ZMod R.p) chart.E ≤ 2^pin
  boxFits : 2*(chart.pinRadius teams r) < 2^pin
  /-- Cardinality of the finite interpolation field. -/
  gridCard : ℕ
  /-- Number of prime-field limbs in an interpolation-grid element. -/
  gridRank : ℕ
  /-- Length of the actual gate program supplied in the literals. -/
  gates : ℕ
  /-- Shared Boolean program reading the two pins, subtotals and finite-field guesses. -/
  circuit : BooleanTranscript.Circuit (Fin (Fintype.card
    (Board.Physical (pairedTableParameters (k+1) s) pin tally (G.Entry ⊕ ι) ⊕
      Guess (Fin (pairedTableParameters (k+1) s)) gridRank (Nat.clog 2 R.p+1) (Nat.clog 2 R.p)))) gates
  counts : StagedEntries
    (Guess (Fin (pairedTableParameters (k+1) s)) gridRank (Nat.clog 2 R.p+1) (Nat.clog 2 R.p))
    (Module.finBasis (ZMod R.p) chart.E) (R.p^power) (chart.pinRadius teams r)
    (pow_pos R.prime.pos power) rankFits boxFits
    (signedEquations chart.E k s ord chart.advice) chart.gadgets multBits tally circuit

variable {chart : AdvisedBranch R} [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
variable {teams r multBits tally word pin : ℕ}

/-- The bit, register and execution cost of the actual selected reader. -/
noncomputable def ChosenReader.charge (reader : ChosenReader chart teams r multBits tally word pin) : ℕ :=
  let Q := R.p^reader.power
  let sizes : ReaderSizes :=
    ⟨pairedTableParameters (k+1) s, adviceGateBudget (2*(k+1)) k s, Fintype.card (G.Entry ⊕ ι),
      multBits, pin, tally, Module.finrank (ZMod R.p) chart.E, reader.gridRank, word, R.p, Q,
      chart.pinRadius teams r,(Q-1)*chart.degreeSum,reader.gridCard⟩
  sizes.stagedCharge reader.gates

/-- The exact typed certificate that the native packing and evaluation program
must supply on the chosen chart and reader. -/
abbrev ChosenReader.Realization {teamsPred : ℕ}
    (reader : ChosenReader chart (teamsPred+1) r multBits tally word pin)
    (t link inner : ℕ) (Edge : Type) [Fintype Edge] :=
  RealizedBranchColumn (Module.finBasis (ZMod R.p) chart.E) (pow_pos R.prime.pos reader.power)
    ord (signedEquations chart.E k s ord chart.advice) chart.gadgets reader.rankFits reader.boxFits
    reader.star teamsPred r t link inner Edge

/-- The chart construction chooses a charged reader such that a correct realization
on a specified physical wire system would give the diagonal contradiction. -/
theorem exists_chosen_reader (G : PaidIdentity K D m) (aux : ι → K) :
    ∃ A C : ℕ, ∀ {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
      {R : CommonField G aux q k s ord} (chart : AdvisedBranch R)
      (teamsPred r multBits tally word T link : ℕ) (Edge : Type) [Fintype Edge],
      ReaderInputs chart (teamsPred+1) r multBits T → tally ≤ T → word ≤ T →
      letI : Fact R.p.Prime := ⟨R.prime⟩
      letI : Algebra (ZMod R.p) chart.E := ZMod.algebra _ _
      ∃ reader : ChosenReader chart (teamsPred+1) r multBits tally word (T+6),
        reader.charge ≤ A*(T+1)^C ∧ ∀ t inner, IsEmpty (reader.Realization t link inner Edge) := by
  obtain ⟨A,C,stage⟩ := staged_chart_data G aux
  refine ⟨A,C,?_⟩
  intro q k s ord R chart pred r mb tally word T link Edge _ inputs ht hw
  let : Fact R.p.Prime := ⟨R.prime⟩
  let : Algebra (ZMod R.p) chart.E := ZMod.algebra _ _
  let h := pairedTableParameters (k+1) s
  obtain ⟨e,he,fixes,_,star,_,fail,hd,hH,N,d',gates,cost,circuit,counts⟩ :=
    stage (Fin ((h+2)*(T+6))) (Layout.Wire pred r link Edge) chart (pred+1) r mb tally word T inputs ht hw
  let reader : ChosenReader chart (pred+1) r mb tally word (T+6) :=
    ⟨e,he,fixes,star,hd,hH,N,d',gates,circuit,counts⟩
  exact ⟨reader,cost,fun _ _ => ⟨fun col => col.contradiction fail⟩⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalStretchAssembly
section
/-! # The final scale and quantifier inference of the border stretch theorem

The remaining program obligation has two concrete outputs on the same wired
signed machine. They are the exact polynomial expansion and the native live
column. The arithmetic branch independently rules out that pair of outputs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial VPVNP Filter
open scoped Classical BigOperators

/-- Public physical sizes chosen for the stretch proof before the later field
and matrix pin. A team count is positive by construction. -/
structure StretchSchedule where
  /-- Exponent in the candidate gate count. -/
  σ : ℝ
  /-- Exponent in the number of processors per team. -/
  ρ : ℝ
  positive : 0 < σ
  separated : σ < ρ
  /-- One less than the number of teams. -/
  teamsPred : ℕ → ℕ
  /-- Bits on each direct exterior link per processor. -/
  link : ℕ → ℕ
  /-- Binary width of each table-entry occurrence count. -/
  multBits : ℕ → ℕ
  /-- Width of the transmitted global subtotals. -/
  tally : ℕ → ℕ
  /-- Word width of the physical RAM. -/
  word : ℕ → ℕ
  /-- Interior wire names of a single team of processors. -/
  Edge : ℕ → Type
  [finiteEdge : ∀ n, Fintype (Edge n)]
  resources : ∃ W e : ℕ, ∀ᶠ n : ℕ in atTop,
    teamsPred n + 1 + multBits n + tally n + word n ≤ W*(adviceScale σ ρ n+1)^e

attribute [instance] StretchSchedule.finiteEdge

variable {K : Type*} [Field K] {D m : ℕ} {ι : Type} [Fintype ι]

/-- Native target for a fixed shortening and cube. For every sufficiently
large length, the actual packed layout, local programs and transmitted data
must produce a finite signed-path certificate. The chart and entry circuit
have a shared, length-independent polynomial resource estimate. -/
def NativeColumns (q : ℕ) (G : PaidIdentity K D m) (aux : ι → K) (S : StretchSchedule) : Prop :=
  ∀ f : ℕ → ℕ, PolynomiallyBounded f → ∀ A C : ℕ, ∀ᶠ n : ℕ in atTop,
    let r := stretch S.ρ n
    let s := stretch S.σ n
    let T := f (adviceScale S.σ S.ρ n)
    ∀ k, k+1 = n → ∀ (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
      (R : CommonField G aux q k s ord) (chart : AdvisedBranch R),
      letI : Fact R.p.Prime := ⟨R.prime⟩
      letI : Algebra (ZMod R.p) chart.E := ZMod.algebra _ _
      ReaderInputs chart (S.teamsPred n+1) r (S.multBits n) T →
      S.tally n ≤ T → S.word n ≤ T →
      ∀ reader : ChosenReader chart (S.teamsPred n+1) r (S.multBits n) (S.tally n) (S.word n) (T+6),
        reader.charge ≤ A*(T+1)^C →
        ∃ t inner, Nonempty (reader.Realization t (S.link n) inner (S.Edge n))

/-- Once the native construction supplies its physical column, the same
`σ` works for all fields of the given characteristic. -/
theorem stretch_of_native_columns (q : ℕ) [CharP K q] (G : PaidIdentity K D m)
    (aux : ι → K) (S : StretchSchedule) (run : NativeColumns q G aux S)
    (F : Type*) [Field F] [CharP F q] :
    ∀ᶠ n : ℕ in atTop, (2 : ℝ)^((n : ℝ)^S.σ) ≤ borderSize n (map (Int.castRingHom F) (Pstar n)) := by
  obtain ⟨W,e,hphysical⟩ := S.resources
  let physical n := S.teamsPred n+1+S.multBits n+S.tally n+S.word n
  obtain ⟨f,hf,_,supply⟩ := eventually_reader_inputs q G aux S.positive S.separated physical hphysical
  obtain ⟨A,C,chooseReader⟩ := exists_chosen_reader G aux
  apply stretch_bound_of_exclusion
  filter_upwards [supply,run f hf A C,eventually_ge_atTop 1] with n provide execute hn
  intro small
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)) := (Fintype.equivFin _).trans
    (finCongr (by simp [Nat.mul_comm]))
  let n := k+1
  let r := stretch S.ρ n
  let s := stretch S.σ n
  let T := f (adviceScale S.σ S.ρ n)
  obtain ⟨room,charts⟩ := provide
  have ht : S.tally n ≤ T := (show S.tally n ≤ physical n by dsimp [physical]; omega).trans room
  have hw : S.word n ≤ T := (show S.word n ≤ physical n by dsimp [physical]; omega).trans room
  obtain ⟨R,chart,inputs⟩ := charts k rfl s le_rfl (S.teamsPred n+1) (by dsimp [physical,n]; omega)
    (S.multBits n) (by dsimp [physical,n]; omega) ord F small
  let : Fact R.p.Prime := ⟨R.prime⟩
  let : Algebra (ZMod R.p) chart.E := ZMod.algebra _ _
  obtain ⟨reader,cost,excluded⟩ := chooseReader chart (S.teamsPred n) r (S.multBits n)
    (S.tally n) (S.word n) T (S.link n) (S.Edge n) inputs ht hw
  obtain ⟨t,inner,col⟩ := execute k rfl ord R chart inputs ht hw reader cost
  exact (excluded t inner).false col.some

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalAssignedPowerBounds
section
/-! # Box and binary word bounds for the actual assigned parameter powers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch ResidueBox ResidueIndex
open scoped BigOperators Classical

variable {Gadget : Type*} {teams h k r : ℕ}

/-- The real weighted use bits give the degree bound of the residue chart
for every assigned term, including unrestricted and repeated occurrences. -/
theorem Tally.assigned_degree (t : Tally (Fin teams) (Fin h) Gadget (Nat.clog 2 (r*(2*k+1)+1))) :
    t.exponents.degree ≤ batchDegree teams h r k := by
  simpa only [Tally.exponents,batchDegree,Fintype.card_fin] using exponent_degree_le t.powers

/-- The true parameter shift lies in the chart box on all coordinates. -/
theorem Tally.assigned_shift (t : Tally (Fin teams) (Fin h) Gadget (Nat.clog 2 (r*(2*k+1)+1))) (deg : ℕ) :
    Fits (radius (batchDegree teams h r k) deg) (parameterShift t.exponents) := by
  intro i
  have hl := t.assigned_degree
  cases i with
  | none =>
    change -(radius (batchDegree teams h r k) deg : ℤ) ≤ 0 ∧ 0 ≤ _
    omega
  | some i =>
    have hμ := (Finsupp.le_degree i t.exponents).trans hl
    change -(radius (batchDegree teams h r k) deg : ℤ) ≤ (t.exponents i : ℤ) ∧
      (t.exponents i : ℤ) ≤ radius (batchDegree teams h r k) deg
    unfold radius
    omega

/-- At the source schedule, the full degree, even when all grammar slots
are selected, is bounded by a fixed polynomial in the batch input length. -/
theorem assigned_degree_polynomial (teams r k s : ℕ) (hr : 1 ≤ r)
    (ht : teams ≤ r*(k+1)+1) (hs : s ≤ r*(k+1)+1) :
    batchDegree teams (pairedTableParameters (k+1) s) r k ≤ 288*(r*(k+1)+1)^7 := by
  let M := r*(k+1)+1
  have hM : 0 < M := Nat.succ_pos _
  have hn : k+1 ≤ M := (Nat.le_mul_of_pos_left _ hr).trans (Nat.le_succ _)
  have hsum : 2*(k+1)+s+1 ≤ 4*M := by change s ≤ M at hs; omega
  have h2 : M^2 ≤ M^5 := Nat.pow_le_pow_right hM (by decide)
  have hh : pairedTableParameters (k+1) s ≤ 72*M^5 := by
    calc
      _ ≤ (2*(k+1)+s+1)*(2*(k+1)) + (k+1)^2*(2*(k+1)+s+1)^3 :=
        pairedTableParameters_le _ _
      _ ≤ (4*M)*(2*M) + M^2*(4*M)^3 :=
        Nat.add_le_add (Nat.mul_le_mul hsum (Nat.mul_le_mul_left 2 hn))
          (Nat.mul_le_mul (Nat.pow_le_pow_left hn _) (Nat.pow_le_pow_left hsum _))
      _ = 8*M^2+64*M^5 := by ring
      _ ≤ _ := by omega
  have hinput : r*(2*k+1)+1 ≤ 2*M := by
    dsimp [M]
    nlinarith
  have hw : 2^Nat.clog 2 (r*(2*k+1)+1)-1 ≤ 4*M := by
    have hp : 2^Nat.clog 2 (r*(2*k+1)+1) < 2*(r*(2*k+1)+1) :=
      TeamSorting.padding_lt_twice (Nat.succ_pos _)
    omega
  calc
    _ ≤ (M*(72*M^5))*(4*M) := Nat.mul_le_mul (Nat.mul_le_mul ht hh) hw
    _ = _ := by ring

/-- Each numbered parameter word in the live residue call therefore fits
the same physical word capacity used by the genuine RAM and tally header. -/
theorem Tally.assigned_power_lt {s tally : ℕ}
    (t : Tally (Fin teams) (Fin (pairedTableParameters (k+1) s)) Gadget (Nat.clog 2 (r*(2*k+1)+1)))
    (hr : 1 ≤ r) (ht : teams ≤ r*(k+1)+1) (hs : s ≤ r*(k+1)+1)
    (room : 288*(r*(k+1)+1)^7 < 2^tally) (i : Fin (pairedTableParameters (k+1) s)) :
    t.exponents i < 2^tally :=
  (Finsupp.le_degree i t.exponents).trans_lt
    (t.assigned_degree.trans_lt ((assigned_degree_polynomial teams r k s hr ht hs).trans_lt room))

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalScheduledSizes
section
/-! # Physical sizes of the fixed diagonal processor program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales TeamContraction
open scoped Classical

/-- The actual §7 RAM address logarithm is controlled by the branch advice
scale even when the batch size is stretched exponential. -/
theorem logWidth_le_adviceScale (σ ρ : ℝ) (n : ℕ) :
    logWidth (stretch ρ n) n ≤ adviceScale σ ρ n + 1 := by
  let r := stretch ρ n
  have hlog : logWidth r n = Nat.clog 2 (2*n*r) := by
    unfold logWidth
    rw [← Real.natCeil_logb_natCast]
    norm_cast
  change logWidth r n ≤ _
  rw [hlog]
  refine (Nat.clog_le_of_le_pow (show 2*n*r ≤ 2^(1+n+Nat.clog 2 (r+1)) from ?_)).trans ?_
  · rw [pow_add,pow_add,pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 Nat.lt_two_pow_self.le)
      ((Nat.le_succ r).trans (Nat.le_pow_clog (by decide) _))
  · unfold adviceScale
    dsimp [r]
    omega

/-- A concrete schedule uses the source team count and exterior width,
logarithmic-power counter words, and the actual sorter and state-frame
wire names. Register count and all powers are fixed by the program. -/
noncomputable def physicalSchedule {σ ρ α τ : ℝ} (hσ : 0 < σ) (hσρ : σ < ρ)
    (K : ℕ) (hK : 1 ≤ K) (hτ : 0 ≤ τ) (hg : τ * Real.logb 2 K ≤ α)
    (hα : 2*α ≤ 1) (reg wordDegree tallyDegree multDegree : ℕ) : StretchSchedule where
  σ := σ
  ρ := ρ
  positive := hσ
  separated := hσρ
  teamsPred n := teams α τ K n - 1
  link n := TeamScales.link (τ/5) (teams α τ K n) n
  word n := logWidth (stretch ρ n) n ^ wordDegree
  tally n := logWidth (stretch ρ n) n ^ tallyDegree
  multBits n := logWidth (stretch ρ n) n ^ multDegree
  Edge n := let r := stretch ρ n
            let w := logWidth r n ^ wordDegree
            Wires.Edge r reg w (Wires.sortExponent (block (τ/5) n)) (w+1)
  resources := by
    let d := max 1 (max wordDegree (max tallyDegree multDegree))
    refine ⟨4,d,?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    let M := adviceScale σ ρ n + 1
    have hM : 0 < M := Nat.succ_pos _
    have hlength : n < M := by dsimp [M,adviceScale]; omega
    have hnreal : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have htReal : (teams α τ K n : ℝ) ≤ n := (teams_le hK hn hτ hg).trans
      ((Real.rpow_le_rpow_of_exponent_le hnreal hα).trans_eq (Real.rpow_one _))
    have ht : teams α τ K n ≤ n := by exact_mod_cast htReal
    have hp (j : ℕ) (hj : j ≤ d) : logWidth (stretch ρ n) n ^ j ≤ M ^ d :=
      (Nat.pow_le_pow_left (logWidth_le_adviceScale σ ρ n) _).trans (Nat.pow_le_pow_right hM hj)
    have hw := hp wordDegree (by dsimp [d]; omega)
    have hcount := hp multDegree (by dsimp [d]; omega)
    have htot := hp tallyDegree (by dsimp [d]; omega)
    have hMp : M ≤ M^d := Nat.le_self_pow (by dsimp [d]; omega) _
    change teams α τ K n - 1 + 1 + _ + _ + _ ≤ 4*M^d
    omega

/-- On every positive length, the public schedule has exactly the stated
number of teams, including the floor in the initial copy multiplicity. -/
theorem physicalSchedule_teams {σ ρ α τ : ℝ} (hσ : 0 < σ) (hσρ : σ < ρ)
    (K : ℕ) (hK : 1 ≤ K) (hτ : 0 ≤ τ) (hg : τ * Real.logb 2 K ≤ α)
    (ha : 0 ≤ α) (hα : 2*α ≤ 1) (reg wordDegree tallyDegree multDegree : ℕ)
    {n : ℕ} (hn : 1 ≤ n) :
    (physicalSchedule hσ hσρ K hK hτ hg hα reg wordDegree tallyDegree multDegree).teamsPred n + 1 =
      teams α τ K n := by
  apply Nat.sub_add_cancel
  apply Nat.one_le_iff_ne_zero.mpr
  unfold teams
  have hw : 1 ≤ width n α := by
    apply Nat.le_floor
    simpa using Real.one_le_rpow (by exact_mod_cast hn : (1:ℝ) ≤ n) ha
  exact Nat.mul_ne_zero (by omega) (pow_ne_zero _ (by omega))

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPrimeFieldStretch
section
/-! # The profile-shortening hypothesis and the degree-component size in Theorem 3.2 -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Rate

open Crossing Diagonal Filter MvPolynomial

/-- Normalizing a shortening can increase its terminal multiplicity. Quantifying
over multiplicities gives exactly the paper's existential shortening hypothesis.
The closure over the algebraically closed ground field gives the same minimum
gate count as the geometric closure used by the residue construction. -/
theorem primeFieldStretch_iff_profile (K : Type) [Field K] :
    PrimeFieldStretch K ↔
      (HasProfileShortening (AlgebraicClosure K) →
        ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, (2 : ℝ)^((n : ℝ)^ε) ≤
          groundBorderSize n (map (Int.castRingHom (AlgebraicClosure K)) (Pstar n))) := by
  simp only [← borderSize_eq_groundBorderSize]
  constructor
  · intro stretch small
    obtain ⟨D,hD,m,hm,identity⟩ := (hasProfileShortening_iff_paid _).mp small
    exact stretch D hD m hm identity
  · intro stretch D hD m hm identity
    exact stretch ((hasProfileShortening_iff_paid _).mpr ⟨D,hD,m,hm,identity⟩)

/-- An installed native column for each paid identity supplies the stretch
lemma with the exponent of the schedule selected for that identity. -/
theorem primeFieldStretch_of_native_columns (K : Type) [Field K] (q : ℕ) [CharP K q]
    (construct : ∀ D ≥ 2, ∀ m > 0, ∀ G : PaidIdentity (AlgebraicClosure K) D m,
      ∃ (ι : Type) (enumeration : Fintype ι) (aux : ι → AlgebraicClosure K) (S : StretchSchedule),
        @NativeColumns (AlgebraicClosure K) _ D m ι enumeration q G aux S) : PrimeFieldStretch K := by
  rintro D hD m hm ⟨G⟩
  obtain ⟨ι,enumeration,aux,S,run⟩ := construct D hD m hm G
  let : Fintype ι := enumeration
  exact ⟨S.σ,S.positive,stretch_of_native_columns q G aux S run (AlgebraicClosure K)⟩

end Rate

end BorderVNP
end Computability
end OAI
end
end
end

-- CLEAN MODULE OAI.Compact.P050
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.FinitePrewireOuter
section


/-! # Physical equality fanout and zero clamps for an arbitrary input bit network

The outer tensor has one visible terminal for each retained field slot and one
joining terminal per original query bit. Each private interior edge name is one
summed Boolean index. A degree-two test at each joining terminal installs its
literal clamp or its equality to the corresponding public or interior wire.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FinitePrewire

open Crossing ParseBatch
open scoped BigOperators Classical

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
    (f : X → (Y ⊕ I) ⊕ Bool)

/-- The join bit and its source. For a clamp the second incidence is unused by
the truth table and uses the join bit's existing equality chain. -/
def operand (x : X) (j : Fin 2) : (Y ⊕ X) ⊕ I :=
  if j = 0 then .inl (.inr x) else
    match f x with
    | .inl (.inl y) => .inl (.inl y)
    | .inl (.inr e) => .inr e
    | .inr _ => .inl (.inr x)

/-- The bounded-degree physical fanout and join-test layout. -/
noncomputable abbrev outer := Layout.ofArguments (fun _ : X => 2) (operand f)

/-- At each join compare the old input with its wired source or its actual clamp. -/
def test {A : Type*} [Zero A] [One A] (x : X) (u : Fin 2 → Bool) : A :=
  if u 0 = (f x).elim (fun _ => u 1) id then 1 else 0

omit [Fintype X] [Fintype Y] [Fintype I] in
private theorem test_read {A : Type*} [Zero A] [One A]
    (y : Y → Bool) (x : X → Bool) (h : I → Bool) (t : X) :
    test (A := A) f t (fun j => Sum.elim (Sum.elim y x) h (operand f t j)) =
      if x t = Prewire.readInput f y h t then 1 else 0 := by
  rcases ht : f t with (v | e) | b <;> simp [test, operand, Prewire.readInput, ht]

/-- The boundary tensor of the fanout component, before attaching the old input
network. The same interior assignment supplies every occurrence of a named bit. -/
theorem outer_value {A : Type*} [CommSemiring A] (y : Y → Bool) (x : X → Bool) :
    (outer f).network.value ((outer f).tables (test (A := A) f)) (fun p _ => p.elim y x) =
      ∑ h : I → Bool, if x = Prewire.readInput f y h then 1 else 0 := by
  refine ((outer f).network_value (test (A := A) f) (Sum.elim y x)).trans ?_
  unfold Layout.contract
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro h _
  change (∏ t, test f t (fun j => Sum.elim (Sum.elim y x) h (operand f t j))) = _
  simp_rw [test_read]
  rw [Fintype.prod_boole]
  by_cases he : x = Prewire.readInput f y h
  · simp [he]
  · simp [he, funext_iff.not.mp he]

/-- The fanout model has bit cables, distinct visible leaf sites and at most
three incident endpoints at every vertex. -/
theorem outer_trivalent : (outer f).network.Trivalent := by
  refine ⟨fun _ => rfl,fun v => ?_⟩
  have ht := (outer f).degree_le_three (fun _ => by change 2 ≤ 3; decide) v
  unfold Network.bitDegree
  convert ht using 2
  ext e
  rcases e with p | ⟨e,b⟩
  · simp [Layout.incident]
  · cases b <;> simp [Layout.incident]

/-- The full wiring overhead is linear in the number of old input slots.
The bound includes both the old join leaves and the retained public leaves. -/
theorem outer_volume (h : Fintype.card Y + Fintype.card I ≤ Fintype.card X) :
    (outer f).network.bitVolume ≤ 15 * Fintype.card X := by
  unfold Network.bitVolume
  rw [Layout.volume_eq,Layout.uses_eq]
  simp only [outer,Layout.ofArguments,Fintype.card_sum,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul, Nat.cast_id]
  omega

end FinitePrewire

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.FiniteProcessorWeightContraction
section


/-! # The field processor contraction over the original signed branch tapes

All interface wires, instructions, local replay strings and site clock limits
are unchanged by the finite field accumulator. Each original accepting leaf is
assigned the exact terminal field output of its unique instrumented replay.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape TeamSite TeamContraction UniversalMachine Filter
open scoped BigOperators Classical

variable {Q Γ : Type} [Fintype Q] {p r k a m g : ℕ} {F : Type*} [Field F] [Fintype F]
variable {R batch t d link inner n : ℕ} {Edge : Type}

/-- Weight of one actual original signed physical leaf under the finite-field processor. -/
noncomputable def leafValue (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (w : Returns Q Γ F m a) (G : Wiring R batch t d link inner n Edge) (pin : Fin d → Bool)
    (ext : Exterior R batch link → Bool) (int : Edge → Bool) (team : Fin (R+1)) (j : Fin batch)
    (x : ↥(TeamContraction.physicalLeaves G TeamSite.Layout.input (Processor.code P lib) Processor.negative
      Processor.start 36 pin ext int team j)) : F :=
  ((FieldStack.leafEquiv (Processor.code P lib) (factor lib w) terminal Processor.negative (n^36)
    Processor.start (StackCompiler.labeledInput TeamSite.Layout.input (G.input pin ext int team j)) 1) x).val.2

/-- With its own true field prefix, the actual team contraction sums exactly the
same accepted original branch tapes, weighted by their instrumented outputs. -/
theorem eventually_contraction (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (w : Returns Q Γ F m a) :
    ∀ᶠ n : ℕ in atTop, ∀ (R batch t d link inner : ℕ) (Edge : Type) [Fintype Edge]
      (G : Wiring R batch t d link inner n Edge), G.program = programPrefix (machine P lib w) →
      ∀ pin, FieldTeam.fieldContraction G F pin =
        ∑ ext : Exterior R batch link → Bool, ∏ team : Fin (R+1), ∑ int : Edge → Bool,
          ∑ leaves : (j : Fin batch) → ↥(TeamContraction.physicalLeaves G TeamSite.Layout.input
            (Processor.code P lib) Processor.negative Processor.start 36 pin ext int team j),
            ∏ j, leafValue P lib w G pin ext int team j (leaves j) := by
  filter_upwards [FieldTeam.eventually_replay_contraction TeamSite.Layout.input 36 (by decide) (by decide)
    (code P lib w) (FieldStack.productOutput (factor lib w) terminal) (Processor.start,Fintype.equivFin F 1)] with n h
  intro R batch t d link inner Edge _ G hg pin
  rw [h _ _ _ _ _ _ _ G hg]
  apply Finset.sum_congr rfl
  intro ext _
  apply Finset.prod_congr rfl
  intro team _
  apply Finset.sum_congr rfl
  intro int _
  let E := Equiv.piCongrRight (fun j : Fin batch => FieldStack.leafEquiv (Processor.code P lib) (factor lib w)
    terminal Processor.negative (n^36) Processor.start
    (StackCompiler.labeledInput TeamSite.Layout.input (G.input pin ext int team j)) 1)
  exact (E.sum_comp (fun xs => ∏ j, (xs j).val.2)).symm

end FieldProcessor

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.FiniteProcessorLoop
section


/-! # Field-augmented elementary instruction loop

Clock charging, timestamp reset and ordinary memory callbacks are the same
elementary instructions of the signed validator and carry a neutral field factor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape TeamSite TeamPrivateFragment
open VPVNP.BurstRAM (Word wordBits)
open RAMSerialization (WordRecord)



variable {Q Γ : Type} {p r k a m g width H : ℕ} {F : Type*} [Field F] [Fintype F] {hw : 2 ≤ width+1}

/-- The private-halt factor in the actual nested instruction loop. -/
noncomputable def loopFactor {P : TeamOpcode.Program p r k a} (lib : Fin a → Macro Q Γ m g)
    (w : Returns Q Γ F m a) : Loop.Label P Q m g → F
  | .privateCall _ j _ q => privateFactor (lib j) (w j) q
  | _ => 1

/-- The original loop code with field weights, ready to install in the physical processor. -/
noncomputable def loopCode (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (w : Returns Q Γ F m a) :=
  FieldStack.productCode (Loop.code P lib) (loopFactor lib w)

/-- A charged fetch preserves the accumulator on every physical clock and dispatcher row. -/
theorem clock_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (w : Returns Q Γ F m a)
    (sg : Option Bool) (acc : F) (pub : Fin k → Word width) (s : TeamOpcode.State width p r)
    (block left elapsed cap : Word width) (safe : elapsed.val+left.val < 2^width)
    (base : Stacks (TeamSite.Port r k (m*g))) (hc : base ∘ TeamSite.Port.clock = TeamLocalClock.bank pub s block left elapsed cap)
    (bits : List Bool) :
    let x := TeamLocalClock.Loop.result P pub s block left elapsed cap
    ∃ n ≤ 1050*(width+1)^2, StackRuns (replay (loopCode P lib w)) n
      ((.clock sg (.enter s.pc),Fintype.equivFin F acc),bits) base
      ((.clock sg (.exit x.1),Fintype.equivFin F acc),bits) (installStacks TeamSite.Port.clock base x.2) := by
  intro x
  obtain ⟨n,hn,h⟩ := TeamLocalClock.Loop.step P pub s block left elapsed cap safe
  let label := fun q => (Loop.Label.clock (P := P) (Q := Q) (m := m) (g := g) sg q,Fintype.equivFin F acc)
  have r := h.lift TeamSite.Port.clock (fun _ _ he => TeamSite.Port.clock.inj he) label base (target := loopCode P lib w) (by
    intro q hq
    have eq : Loop.code P lib (.clock sg q) = (TeamLocalClock.Loop.rows P q).rename TeamSite.Port.clock (.clock sg) := by
      cases q <;> first | rfl | simp [TeamLocalClock.Loop.rows] at hq
    simp only [loopCode,FieldStack.productCode,label,loopFactor,Equiv.symm_apply_apply,mul_one,eq,rename_acc])
  have he := installStacks_eq (fun _ _ he => TeamSite.Port.clock.inj he) base (TeamLocalClock.bank pub s block left elapsed cap) (congrFun hc)
  exact ⟨n,hn,by simpa only [he] using replay_segment r bits⟩

/-- Timestamp clearing contributes no field factor and reaches the original next PC. -/
theorem reset_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (w : Returns Q Γ F m a)
    (sg : Option Bool) (acc : F) (pc : Fin p) (s : Stacks (TeamSite.Port r k (m*g))) (bits : List Bool) :
    StackRuns (replay (loopCode P lib w)) ((s (.clock .stamp)).length+1)
      ((Loop.resume sg pc,Fintype.equivFin F acc),bits) s
      ((.clock sg (.enter pc),Fintype.equivFin F acc),bits) (Function.update s (.clock .stamp) []) := by
  let q := fun z => (Loop.Label.reset (P := P) (Q := Q) (m := m) (g := g) sg pc z,Fintype.equivFin F acc)
  apply replay_segment
  apply TeamLink.routine_id (SliceArithmetic.CallClear.clear_runs _ s) (loopCode P lib w) q (.clock sg (.enter pc),Fintype.equivFin F acc)
  intro u
  simp only [loopCode,FieldStack.productCode,q,Loop.code,loopFactor,Equiv.symm_apply_apply,mul_one,rename_acc]
  congr 1
  funext o
  cases o <;> rfl

/-- An ordinary memory callback consumes the same previous-word bits, emits the
same records and preserves the field accumulator. -/
theorem memory_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (w : Returns Q Γ F m a)
    (sg : Option Bool) (acc : F) (pc : Fin p) (op : TeamMemoryCallback.Op r) (old : Word width) (suffix : List Bool)
    {s : Stacks (TeamSite.Port r k (m*g))} {rs : List (WordRecord (width+1))}
    (ready : Work.Ready hw H rs s) (pub : Fin k → Word width) (state : TeamOpcode.State width p r)
    (meter : Fin 6 → Word width) (tick cap : Word width)
    (clock : s ∘ TeamSite.Port.clock = TeamLocalClock.banks pub state.logged meter cap (wordBits tick))
    (free : rs.length+2 ≤ 4*H) :
    ∃ t out, t ≤ 186*width+227 ∧ StackRuns (replay (loopCode P lib w)) t
      ((.clock sg (.exit (.callback (Work.memoryExit pc op))),Fintype.equivFin F acc),(wordBits old).reverse++suffix) s
      ((Loop.resume sg pc,Fintype.equivFin F acc),suffix) out ∧ Work.Ready hw H (rs++TeamMemoryCallback.pair op state.reg tick old) out ∧
      out ∘ TeamSite.Port.clock = TeamLocalClock.banks pub
        (TeamOpcode.State.logged ⟨pc,TeamMemoryCallback.registers op state.reg old⟩) meter cap (wordBits tick) := by
  have entry := ready.memoryReady (pub := pub) (reg := state.reg) (tick := tick)
    (funext fun j => congrFun clock (.isa j)) (congrFun clock .stamp) (congrFun clock .copyScratch)
  obtain ⟨t,b,ht,run,out⟩ := TeamMemoryCallback.run op old suffix entry free
  let label := fun z => (Loop.Label.memory (P := P) (Q := Q) (m := m) (g := g) sg pc op z,Fintype.equivFin F acc)
  have path := TeamLink.replay_lift run (loopCode P lib w) TeamSite.memory TeamSite.memory_injective label s (by
    intro j hj
    have eq : Loop.code P lib (.memory sg pc op j) = (TeamMemoryCallback.code op j).rename TeamSite.memory (.memory sg pc op) := by
      cases j <;> first | rfl | simp [TeamMemoryCallback.code] at hj
    simp only [loopCode,FieldStack.productCode,label,loopFactor,Equiv.symm_apply_apply,mul_one,eq,rename_acc])
  have first : StackRuns (replay (loopCode P lib w)) 1
      ((.clock sg (.exit (.callback (Work.memoryExit pc op))),Fintype.equivFin F acc),(wordBits old).reverse++suffix) s
      (label (TeamMemoryCallback.entry op),(wordBits old).reverse++suffix) s := by
    cases op <;> apply StackRuns.cons _ (StackRuns.nil ..) <;> apply StackStep.goto <;>
      simp [replay,loopCode,FieldStack.productCode,Loop.code,loopFactor,Work.memoryExit,label,Loop.callback,StackOp.rename]
  have last : StackRuns (replay (loopCode P lib w)) 1 (label .done,suffix) (Work.withMemory s b)
      ((Loop.resume sg pc,Fintype.equivFin F acc),suffix) (Work.withMemory s b) := by
    apply StackRuns.cons _ (StackRuns.nil ..)
    exact .goto (by simp [replay,loopCode,FieldStack.productCode,Loop.code,loopFactor,label,StackOp.rename])
  rw [installStacks_eq TeamSite.memory_injective s (s ∘ TeamSite.memory) (fun _ => rfl),Work.installMemory] at path
  refine ⟨_,_,by omega,(first.trans path).trans last,ready.withMemory out,?_⟩
  funext j
  cases j with
  | isa j => exact congrFun out.registers j
  | stamp => exact out.time
  | copyScratch => exact out.tmp
  | meter j => exact congrFun clock (.meter j)
  | maxBurst => exact congrFun clock .maxBurst

end FieldProcessor

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.FiniteProcessorLoopBurst
section


/-! # The physical burst prefix of a field-valued callback

The consecutive read words, old-value guesses, emitted record pairs and clocks
are those of the original guarded burst. The field accumulator reaches the
private loader without changing.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP BurstRAM RAMTape TeamSite TeamSite.Work TeamPrivateFragment
open RAMSerialization (WordRecord)




variable {Q Γ : Type} {p r k a m g w H : ℕ} {F : Type*} [Field F] [Fintype F] {hw : 2 ≤ w+1}
variable {rs : List (WordRecord (w+1))}

omit [Field F] in
private theorem rows_acc {K R : Type} (addr len : Fin r) (ports : TeamBurstCallbackSetup.Port r → K)
    (label : TeamBurstCallback.State addr len → R) (resume : R) (z : TeamBurstCallback.State addr len) (acc : F) :
    (TeamBurstCallback.rows addr len ports label resume z).rename id (fun q => (q,Fintype.equivFin F acc)) =
    TeamBurstCallback.rows addr len ports (fun q => (label q,Fintype.equivFin F acc)) (resume,Fintype.equivFin F acc) z := by
  cases z with
  | setup u | entry u =>
    simp only [TeamBurstCallback.rows,rename_acc]
    congr 1
    funext z
    cases z <;> rfl
  | loop q =>
    cases q with
    | test =>
      simp only [TeamBurstCallback.rows,TeamBurstProbe.rows,StackOp.rename,id_eq]
      congr 1
      funext b
      cases b <;> rfl
    | guess u =>
      simp only [TeamBurstCallback.rows,TeamBurstProbe.rows,rename_acc]
      congr 1
      funext z
      cases z <;> rfl
    | emit u | finish u =>
      simp only [TeamBurstCallback.rows,TeamBurstProbe.rows,rename_acc]
      congr 1
      funext z
      cases z <;> rfl

/-- A valid physical burst produces the exact record suffix, fills the private
input in chronological order, and retains every clock and architectural port.
Its last transition already enters the real private loader. -/
theorem burst_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (weights : Returns Q Γ F m a) (acc : F) (sg : Option Bool) (j : Fin a) (addr len : Fin r) (pc : Fin p)
    {s : Stacks (Port r k (m*g))} (h : Ready hw H rs s) (start length tick cap : Word w)
    (address : s (isa (.reg addr)) = wordBits start) (count : s (isa (.reg len)) = wordBits length)
    (stamp : s (.clock .stamp) = wordBits tick) (maxBurst : s (.clock .maxBurst) = wordBits cap)
    (legal : length.val ≤ cap.val ∧ start.val+length.val ≤ 2^w)
    (free : rs.length+2*length.val ≤ 4*H) (vs : List (Word w)) (hv : vs.length = length.val) (suffix : List Bool) :
    ∃ t out, t ≤ 1 + TeamBurstCallback.entryCost w length.val + TeamBurstProbe.loopTime w length.val 0 ∧
      StackRuns (replay (loopCode P lib weights)) t
        ((.clock sg (.exit (.callback (.call j addr len pc))),Fintype.equivFin F acc), TeamBurstProbe.choices vs++suffix) s
        ((.privateCall sg j pc (.load .start),Fintype.equivFin F acc),suffix) out ∧
      Bank hw H (rs++TeamBurstProbe.records start tick vs) (TeamPrivateCall.inputBits vs) out ∧
      out ∘ Port.clock = s ∘ Port.clock := by
  let label := fun z => (Loop.Label.burst (P := P) (Q := Q) (m := m) (g := g) sg j addr len pc z,Fintype.equivFin F acc)
  let resume := (Loop.Label.privateCall (P := P) (Q := Q) (m := m) (g := g) sg j pc (.load .start),Fintype.equivFin F acc)
  let base := s ∘ Loop.burstPort
  have ready := h.burstReady addr len address count stamp maxBurst
  obtain ⟨t,u,ht,run,step,raw,marks,width,saved,regs,st,cap',guard,high⟩ :=
    TeamBurstCallback.replay_callback (loopCode P lib weights) Loop.burstPort Loop.burstPort_injective label resume
      (fun z => by simp only [loopCode,FieldStack.productCode,label,loopFactor,Equiv.symm_apply_apply,mul_one,Loop.code]
                   exact rows_acc ..) s ready legal free vs hv suffix
  rw [installStacks_eq Loop.burstPort_injective s base (fun _ => rfl), installBurst] at run
  have first : StackRuns (replay (loopCode P lib weights)) 1
      ((.clock sg (.exit (.callback (.call j addr len pc))),Fintype.equivFin F acc), TeamBurstProbe.choices vs++suffix) s
      (label (TeamBurstCallback.start addr len),TeamBurstProbe.choices vs++suffix) s := by
    apply StackRuns.cons _ (StackRuns.nil ..)
    exact .goto (by simp [replay,loopCode,FieldStack.productCode,Loop.code,loopFactor,Loop.callback,label,StackOp.rename])
  refine ⟨_,_,by omega,first.trans run,?_,burstClock s u regs st cap'⟩
  refine ⟨?_,step.scratch,step.lifted,step.buffer,step.fields,?_,
    raw.trans (TeamBurstProbe.bytes_eq_inputBits _),h.temp,h.tracks⟩
  · intro i
    cases i with
    | address => rw [show withBurst s u (probe (.operand .address)) = _ from step.address, length_wordBits]
    | tick => rw [show withBurst s u (probe (.operand .tick)) = _ from step.time, length_wordBits]
    | before => rw [show withBurst s u (probe (.operand .before)) = [] from step.before]; simp
    | after => rw [show withBurst s u (probe (.operand .after)) = [] from step.after]; simp
  · intro aux
    cases aux with
    | reverse => change (u (.step .privateReverse)).length ≤ w; rw [show u (.step .privateReverse) = [] from step.bytes]; simp
    | marks => change (u (.step .marks)).length ≤ w; simp [marks]
    | width => change (u (.step .width)).length ≤ w; simp [width]
    | saved => change (u (.step .saved)).length ≤ w; simp [saved]
    | high => change (u .high).length ≤ w; simp [high]
    | guard i =>
      change (u (.guard i)).length ≤ w; rw [guard]
      cases i with
      | length => change (s (isa (.reg len))).length ≤ w; simp [count]
      | address => exact h.aux (.guard .address)
      | cap => exact h.aux (.guard .cap)
      | _ => exact Nat.zero_le _

end FieldProcessor

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteConsistencyScale
section


/-! # Instantiating the team path bijection at the paper's exact clock and widths

A single sufficiently large input length works for every positive team size. The native
word width is a positive integral power of the rounded binary logarithm of the global
input capacity. The extra physical bit holds the paired-record phase ordinal.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency

open VPVNP TeamScales TeamContraction.Wires Filter
open BurstRAM (Word)

/-- Numerical range of every public field and physical block of the one-team path bijection. -/
structure Geometry (teams n p w H q T e : ℕ) : Prop where
  /-- Finite native program counter fits. -/
  pcs : p ≤ 2^w
  /-- Physical tags fit. -/
  width : 2 ≤ w+1
  /-- Charged local block length fits its logical word. -/
  blockWord : H < 2^w
  /-- Largest private burst fits its logical word. -/
  capWord : q < 2^w
  /-- Entire global tick cutoff fits its logical word. -/
  tickWord : T < 2^w
  /-- Every virtual sorter index fits the phase-extended width. -/
  sorter : 2^(Nat.clog 2 teams)*2^e < 2^(w+1)
  /-- All real local initialized memory words fit in the shared logical address space. -/
  header : teams*(3*H) ≤ 2^w
  /-- Physical slot allocation accommodates paired read/write records. -/
  rowCapacity : 2*H ≤ 2^e
  /-- The greedy charged schedule admits the entire native cutoff. -/
  schedule : T ≤ teams*(H-q)
  /-- Padded local sorter block parameter fits within processor input length. -/
  localSort : 2^e ≤ n

/-- All RAM and physical-sorter word hypotheses hold uniformly in the real team size at
the paper's exact rounded time, burst, local-block and polylogarithmic word widths. -/
theorem eventually_setupGeometry {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 3/2) (p D : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, 0 < teams →
      Geometry teams n p (logWidth teams n^(D+1)) (block ξ n) (width n (1/2))
        (ticks ξ teams n) (sortExponent (block ξ n)) := by
  filter_upwards [eventually_rpow_gap (show 1-ξ/3 < 1 by linarith) 4,
    eventually_ticks_fit hξ hξ', eventually_ge_atTop (max p 2)] with n sub schedule hn
  intro teams ht
  have hnpos : 0 < n := by omega
  let H := block ξ n
  let L := logWidth teams n
  let w := L^(D+1)
  have floor := Nat.floor_le (Real.rpow_nonneg (by positivity : 0 ≤ (n : ℝ)) (1-ξ/3))
  change (H : ℝ) ≤ (n : ℝ)^(1-ξ/3) at floor
  rw [Real.rpow_one] at sub
  have four : 4*H ≤ n := by exact_mod_cast (show 4*(H : ℝ) ≤ n by linarith)
  have pack := schedule teams ht
  change ticks ξ teams n < teams*(H-width n (1/2)) at pack
  have qlt : width n (1/2) < H := by
    by_contra! no
    rw [Nat.sub_eq_zero_of_le no, Nat.mul_zero] at pack
    omega
  have hL : L = Nat.clog 2 (2*n*teams) := by
    unfold L logWidth; rw [← Real.natCeil_logb_natCast]; norm_cast
  have scale : 2*n*teams ≤ 2^L := hL ▸ Nat.le_pow_clog (by decide) _
  have positive : 0 < L := by
    by_contra! hz
    have eq : L=0 := by omega
    rw [eq,pow_zero] at scale
    have := Nat.le_mul_of_pos_right (2*n) ht
    omega
  have lower : L ≤ w := by
    dsimp [w]; rw [pow_succ]; exact Nat.le_mul_of_pos_left _ (pow_pos positive _)
  have bound := scale.trans (Nat.pow_le_pow_right (by decide : 0<2) lower)
  have big : n < 2^w := by have := Nat.le_mul_of_pos_right (2*n) ht; omega
  have dpad := TeamSorting.padding_lt_twice ht
  have epad := TeamSorting.padding_lt_twice (show 0<2*H by omega)
  have localSort : 2^sortExponent H ≤ n := by unfold sortExponent; omega
  change Geometry teams n p w H (width n (1/2)) (ticks ξ teams n) (sortExponent H)
  refine ⟨by omega, by omega, by omega, by omega,
    (TeamTapeHandoff.ticks_fit_word hξ.le hnpos ht).trans_le (Nat.pow_le_pow_right (by decide) lower),
    ?_,?_,Nat.le_pow_clog (by decide) _,pack.le,localSort⟩
  · calc
      2^Nat.clog 2 teams * 2^sortExponent H < (2*teams)*2^sortExponent H :=
        Nat.mul_lt_mul_of_pos_right dpad (Nat.two_pow_pos _)
      _ ≤ (2*teams)*n := Nat.mul_le_mul_left _ localSort
      _ = 2*n*teams := by ring
      _ ≤ 2^w := bound
      _ ≤ 2^(w+1) := Nat.pow_le_pow_right (by decide) (by omega)
  · calc
      teams*(3*H) ≤ teams*(2*n) := Nat.mul_le_mul_left _ (by omega)
      _ = 2*n*teams := by ring
      _ ≤ 2^w := bound

/-- Concatenating all real header chunks respects their common per-processor input cap. -/
theorem header_length_le {teams B : ℕ} (input : Fin teams → List Bool) (fit : ∀ j, (input j).length ≤ B) :
    (List.ofFn input).flatten.length ≤ teams*B := by
  induction teams with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons,List.length_append,Nat.succ_mul]
    have h := ih (fun j => input j.succ) (fun j => fit j.succ)
    have head := fit 0
    omega

/-- Supply the native machine, its actual input bits, and the private clock to the
verified path bijection with all numerical obligations discharged by the paper's geometry. -/
def Geometry.setup {teams n p w H q T e r k a : ℕ} (geo : Geometry teams n p w H q T e)
    (hr : 0 < teams) (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : TeamOpcode.Macros w a)
    (start : TeamOpcode.State w p r) (privateClock : ℕ) (input : Fin teams → List Bool)
    (own : ∀ j, (input j).length ≤ 3*H) : Setup teams w p r k a e :=
  ⟨P,pub,lib,start,⟨H,geo.blockWord⟩,⟨T,geo.tickWord⟩,⟨q,geo.capWord⟩,privateClock,input,hr,geo.pcs,
    geo.width,geo.sorter,(header_length_le input own).trans geo.header,own,geo.rowCapacity,geo.schedule⟩

end TeamSiteConsistency

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.FiniteProcessorLoopPrivate
section


/-! # Physical read interval and native finite-field callback

The ordinary RAM loop passes the previous words directly to the private
interpreter. The original burst, native choices, cleanup and sign continuation
use exactly their existing bounded elementary time.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP BurstRAM RAMTape TeamSite TeamSite.Work TeamPrivateFragment
open RAMSerialization (WordRecord)
variable {Q Γ : Type} {p r k a m g w H : ℕ} {F : Type*} [Field F] [Fintype F] {hw : 2 ≤ w+1}
variable {rs : List (WordRecord (w+1))}

/-- The actual weighted callback from the charged register bank, through each probe
and the bounded native path, back to the next RAM instruction's reset label. -/
theorem loop_private_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (weights : Returns Q Γ F m a) (acc : F) (sg : Option Bool) (j : Fin a) (addr len : Fin r) (pc : Fin p)
    {s : Stacks (TeamSite.Port r k (m*g))} (h : Ready hw H rs s) (start length tick cap : Word w)
    (address : s (isa (.reg addr)) = wordBits start) (count : s (isa (.reg len)) = wordBits length)
    (stamp : s (.clock .stamp) = wordBits tick) (maxBurst : s (.clock .maxBurst) = wordBits cap)
    (legal : length.val ≤ cap.val ∧ start.val+length.val ≤ 2^w)
    (free : rs.length+2*length.val ≤ 4*H) (vs : List (Word w)) (hv : vs.length = length.val)
    {n choices sign u} (native : Run (TeamPrivateTape.trackTable (lib j).alphabet (lib j).table)
      n (lib j).start ((lib j).initial vs) choices sign u) (fuel : ℕ) (hf : n < fuel) (suffix : List Bool) :
    let ret := FieldSelect.nativeReturn (lib j).table (lib j).alphabet.blank (weights j) fuel (lib j).start
      (TeamPrivateTape.input (lib j).alphabet.blank (lib j).digit (lib j).inputTape (TeamPrivateCall.inputBits vs)) choices
    ∃ t out, t ≤ 1+TeamBurstCallback.entryCost w length.val+TeamBurstProbe.loopTime w length.val 0 +
        ((2*g+4)*(vs.length*w)+n*(3*(m*g)+2)+2*(m*g)+6) ∧
      StackRuns (replay (loopCode P lib weights)) t
        ((.clock sg (.exit (.callback (.call j addr len pc))),Fintype.equivFin F acc),TeamBurstProbe.choices vs++(choices++suffix)) s
        ((Loop.resume (Loop.times sg sign) pc,Fintype.equivFin F (acc * adjustment sign ret)),suffix) out ∧
      Ready hw H (rs++TeamBurstProbe.records start tick vs) out ∧ out ∘ TeamSite.Port.clock = s ∘ TeamSite.Port.clock := by
  intro ret
  obtain ⟨t,b,ht,burst,ready,clock⟩ := burst_run P lib weights acc sg j addr len pc h start length tick cap
    address count stamp maxBurst legal free vs hv (choices++suffix)
  let raw := TeamPrivateCall.inputBits vs
  let label := fun q : FieldStack.ProductState (TeamPrivateCompiler.Control Q m g) F =>
    (Loop.Label.privateCall (P := P) sg j pc q.1,q.2)
  have run := FieldProcessor.private_run (lib j) (weights j) raw native fuel hf acc suffix
  have path := TeamLink.replay_lift run (loopCode P lib weights) privateTape privateTape_injective label b (by
    rintro ⟨q,i⟩ hc
    cases q with
    | result sg => simp [privateCode,FieldStack.productCode,TeamPrivateCompiler.code,StackOp.returns] at hc
    | load z | run z =>
      simp only [loopCode,FieldStack.productCode,label,loopFactor,Loop.code,Macro.rows,privateCode]
      generalize TeamPrivateCompiler.code (lib j).alphabet (lib j).digit (lib j).inputTape (lib j).table (lib j).start _ = op
      cases op <;> rfl)
  rw [installStacks_eq privateTape_injective b (TeamPrivateInput.initial raw) (congrFun ready.privateInput),installPrivate] at path
  let after := Fintype.equivFin F (acc*adjustment sign ret)
  have last : StackRuns (replay (loopCode P lib weights)) 1 ((.privateCall sg j pc (.result sign),after),suffix) (clearPrivate b)
      ((Loop.resume (Loop.times sg sign) pc,after),suffix) (clearPrivate b) := by
    apply StackRuns.cons _ (StackRuns.nil ..)
    exact .goto (by simp [replay,loopCode,FieldStack.productCode,Loop.code,loopFactor,privateFactor,StackOp.rename])
  have time := TeamPrivateCompiler.run_input_cost_le (lib j).alphabet (lib j).digit (lib j).inputTape
    (lib j).table (lib j).start raw native
  rw [show raw.length = vs.length*w from TeamPrivateCall.inputBits_length vs] at time
  exact ⟨_,_,by omega,(burst.trans path).trans last,ready.clearPrivate,clock⟩

end FieldProcessor

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamProcessorLiteralScale
section


/-!
# Fitting the real fixed processor code, public header and interior ports

All fixed code and metadata, the distributed advice bit, and the arbitrary
free suffix occupy the manuscript's single literal of length t₀. Its duplicate
pin field and the direct exterior links form exactly the native input stride.
The physical comparator ports, including both possible virtual sorting lanes,
fit with these inputs uniformly throughout the prescribed range of team sizes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM UniversalMachine TeamScales Wires Filter
open TeamTapeInputRoute (comparisonSize)

variable {pc reg k routines m g : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)

/-- Free coordinates after the program, all encoded parameters and the designated advice bit. -/
noncomputable def siteFree (α : ℝ) (teams w n : ℕ) : ℕ :=
  literal α n - freeStart P lib teams w n

theorem log_width (teams n : ℕ) : logWidth teams n = Nat.clog 2 (2*n*teams) := by
  unfold logWidth
  rw [← Real.natCeil_logb_natCast]
  norm_cast

theorem log_dominates {teams n : ℕ} (ht : 0 < teams) (hn : 0 < n) :
    1 ≤ logWidth teams n ∧ Nat.clog 2 (n+1) ≤ logWidth teams n ∧ Nat.clog 2 teams ≤ logWidth teams n := by
  rw [log_width]
  have h : 2*n ≤ 2*n*teams := Nat.le_mul_of_pos_right _ ht
  have t : teams ≤ 2*n*teams := Nat.le_mul_of_pos_left _ (by omega)
  exact ⟨Nat.clog_pos (by decide) (by omega), Nat.clog_mono_right _ (by omega), Nat.clog_mono_right _ t⟩

/-- Explicit cost of the true finite program prefix and every public parameter in its
literal. The logarithm includes the incoming PC and both sorting roles. -/
theorem freeStart_le (teams w n : ℕ) (ht : 0 < teams) (hn : 0 < n) (wide : logWidth teams n ≤ w) :
    freeStart P lib teams w n ≤ ((programPrefix (TeamSite.Processor.machine P lib)).length + k + reg + 48)*w := by
  obtain ⟨hL,hnlog,htlog⟩ := log_dominates ht hn
  have h₁ : Nat.clog 2 (n+1) ≤ w := hnlog.trans wide
  have h₂ : Nat.clog 2 teams ≤ w := htlog.trans wide
  have hw : 1 ≤ w := hL.trans wide
  let len := (programPrefix (TeamSite.Processor.machine P lib)).length
  have hp : len ≤ len*w := Nat.le_mul_of_pos_right _ hw
  rw [freeStart_eq]
  unfold entryLiteral cutWidth setupWidth prefixCapacity
  change len + (4*Nat.clog 2 (n+1)+2 + ((2*(w+1)+1 + (2*Nat.clog 2 (n+1)+1)) +
    ((k+8)*w+2 + (1+(reg+2)*w) + (2*Nat.clog 2 (n+1)+1) + 2*(2*Nat.clog 2 teams+1)+1+1))) ≤
    (len+k+reg+48)*w
  nlinarith

/-- Reducing the team-size exponent preserves every previous large-input bound. -/
theorem admissible_smaller {n teams : ℕ} {u v : ℝ} (hn : 1 ≤ n) (huv : u ≤ v)
    (h : (teams : ℝ) ≤ (2 : ℝ)^((n : ℝ)^u)) : (teams : ℝ) ≤ (2 : ℝ)^((n : ℝ)^v) :=
  h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) huv))

/-- One team-size exponent accommodates arbitrary fixed code overheads in the reserved
literal and arbitrary constant multiples of the physical bit-port budget. -/
theorem exists_common_exponent (D : ℕ) {α ξ : ℝ} (hα : α < 3) (hξ : 0 < ξ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ c : ℕ, ∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, 0 < teams →
      (teams : ℝ) ≤ (2 : ℝ)^((n : ℝ)^ω) →
      c*logWidth teams n^D ≤ literal α n ∧ c*block ξ n*logWidth teams n^(D+2) ≤ n := by
  let γ := (1-α/3)/2
  obtain ⟨u,hu,hp⟩ := exists_polylog_budget D (show 0 < γ by dsimp [γ]; linarith)
  obtain ⟨v,hv,hs⟩ := eventually_sorting_links (D+2) hξ
  refine ⟨min u v,lt_min hu hv,fun c => ?_⟩
  filter_upwards [hp,hs c,eventually_ge_atTop 1,
    eventually_rpow_gap (show γ < 1-α/3 by dsimp [γ]; linarith) c] with n hl hsort hn hgap
  intro teams ht bound
  have a := hl teams ht (admissible_smaller hn (min_le_left _ _) bound)
  refine ⟨?_,hsort teams ht (admissible_smaller hn (min_le_right _ _) bound)⟩
  apply Nat.le_floor
  push_cast
  exact (mul_le_mul_of_nonneg_left a (by positivity)).trans hgap

/-- Uniform geometric and input-layout facts used by the actual compiler and validator.
The literal has the exact prescribed length, and at least half is available for the
two shared geometry stripes and original private descriptions. -/
structure SiteGeometry (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
    (α ξ : ℝ) (teams n other w e : ℕ) : Prop where
  /-- Word arithmetic, global sort addresses and the exact manuscript clock fit. -/
  baseline : TeamSiteConsistency.Geometry teams n pc w (block ξ n) (width n (1/2)) (ticks ξ teams n) e
  /-- Every real processor and virtual sorter index can be decoded at input length n. -/
  dimensions : 2+e+Nat.clog 2 teams ≤ n
  /-- The widened paired read/write sorter uses words of at most n bits. -/
  widened : w+1 ≤ n
  /-- The actual comparator portion, including every Batcher layer, fits the public input. -/
  comparators : comparisonSize (Nat.clog 2 teams) e (w+1) ≤ n
  /-- Free suffix in the actual literal, after the advice bit and code. -/
  reserved : 2*freeStart P lib teams w n ≤ literal α n
  /-- Exact complete literal, including the encoded finite machine's program prefix. -/
  literalSize : entryLiteral (TeamSite.Processor.machine P lib) (w+1) n
    (prefixCapacity teams k reg w n+1+siteFree P lib α teams w n) = literal α n
  /-- The initialized field order is literal, exterior, then the optional pin copy. -/
  stride : entryStride (TeamSite.Processor.machine P lib) (w+1) n
    (prefixCapacity teams k reg w n+1+siteFree P lib α teams w n) other (link ξ (other+1) n) =
    2*literal α n+other*link ξ (other+1) n
  /-- All three fields together require at most three local logical blocks. -/
  localInput : 2*literal α n+other*link ξ (other+1) n ≤ 3*block ξ n
  /-- The actual per-site parser, its pin input and the interior wiring fit in n physical slots. -/
  fits : Fits P lib teams w (siteFree P lib α teams w n) other (link ξ (other+1) n) n e

/-- Choose the polynomial logarithmic word exponent before the admissible team exponent.
Every fixed RAM program then has one large-input threshold, uniform in positive team
size, number of exterior teams, all fixed pins and all actual interior assignments. -/
theorem eventually_siteGeometry (D : ℕ) {α ξ : ℝ} (hα : α < 3) (hξ : 0 < ξ)
    (hsmall : ξ < 3/2) (horder : ξ ≤ α) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ {pc reg k routines m g : ℕ} {Q Γ : Type} [Fintype Q]
      (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g),
      ∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, 0 < teams → (teams : ℝ) ≤ (2 : ℝ)^((n : ℝ)^ω) →
      ∀ other : ℕ, SiteGeometry P lib α ξ teams n other (logWidth teams n^(D+1)) (sortExponent (block ξ n)) := by
  obtain ⟨ω,hω,cap⟩ := exists_common_exponent (D+1) hα hξ
  refine ⟨ω,hω,?_⟩
  intro pc reg k routines m g Q Γ inst P lib
  let len := (programPrefix (TeamSite.Processor.machine P lib)).length
  let C := 2*(len+k+reg+48) + (2*reg+700)
  filter_upwards [cap C,TeamSiteConsistency.eventually_setupGeometry hξ hsmall pc D,
    eventually_ge_atTop 1] with n hcap hgeo hn
  intro teams hr hrmax other
  let L := logWidth teams n
  let w := L^(D+1)
  let H := block ξ n
  let e := sortExponent H
  let V := H*L^(D+1+2)
  obtain ⟨prefixBound,slots⟩ := hcap teams hr hrmax
  change C*w ≤ literal α n at prefixBound
  change C*H*L^(D+1+2) ≤ n at slots
  rw [Nat.mul_assoc] at slots
  change C*V ≤ n at slots
  have geo := hgeo teams hr
  obtain ⟨hL,_,hd⟩ := log_dominates hr hn
  have hH : 0 < H := by
    apply Nat.le_floor
    simpa only [Nat.cast_one] using Real.one_le_rpow (by exact_mod_cast hn : 1 ≤ (n : ℝ))
      (show 0 ≤ 1-ξ/3 by linarith)
  have hwide : L ≤ w := by
    change L ≤ L^(D+1)
    simpa only [pow_one] using Nat.pow_le_pow_right hL (show 1 ≤ D+1 by omega)
  have hPow : w ≤ L^(D+1+2) := Nat.pow_le_pow_right hL (by omega)
  have hwV : w ≤ V := hPow.trans (Nat.le_mul_of_pos_left _ hH)
  have hV : 1 ≤ V := (hL.trans hwide).trans hwV
  have hHV : H ≤ V := Nat.le_mul_of_pos_right _ (pow_pos hL _)
  have hp := freeStart_le P lib teams w n hr hn hwide
  have hpre : 2*freeStart P lib teams w n ≤ literal α n := by
    apply (Nat.mul_le_mul_left 2 hp).trans
    change 2*((len+k+reg+48)*w) ≤ _
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right w (by dsimp [C]; omega)).trans prefixBound
  let a := siteFree P lib α teams w n
  have literalEq : entryLiteral (TeamSite.Processor.machine P lib) (w+1) n (prefixCapacity teams k reg w n+1+a) = literal α n := by
    have base := freeStart_eq (r := teams) (w := w) P lib n
    unfold entryLiteral at base ⊢
    dsimp only [a,siteFree]; omega
  have strideEq : entryStride (TeamSite.Processor.machine P lib) (w+1) n
      (prefixCapacity teams k reg w n+1+a) other (link ξ (other+1) n) = 2*literal α n+other*link ξ (other+1) n := by
    simp only [entryStride,literalEq]
  have fields : 2*literal α n+other*link ξ (other+1) n ≤ 3*H := by
    simpa only [Nat.add_sub_cancel] using input_fields_le hn hξ.le horder (other+1)
  have inner : innerWidth teams reg w e (w+1) ≤ (2*reg+686)*V := by
    simpa only [w,L,V,H,e,Nat.mul_assoc] using innerWidth_bound hr hn hH reg (D+1)
  have portBound : 3*H + innerWidth teams reg w e (w+1) ≤ n := by
    refine (Nat.add_le_add (Nat.mul_le_mul_left 3 hHV) inner).trans ?_
    rw [← Nat.add_mul]
    exact (Nat.mul_le_mul_right V (by dsimp [C]; omega)).trans slots
  have hE : 2^e ≤ 4*H := (TeamSorting.padding_lt_twice (show 0 < 2*H by omega)).le.trans_eq (by ring)
  have ee : e ≤ 2^e := Nat.lt_two_pow_self.le
  have ddim : Nat.clog 2 teams ≤ V := (hd.trans hwide).trans hwV
  have slack : 10*V ≤ n := (Nat.mul_le_mul_right _ (by dsimp [C]; omega : 10 ≤ C)).trans slots
  change SiteGeometry P lib α ξ teams n other w e
  refine ⟨geo,by omega,by omega,?_,hpre,literalEq,strideEq,fields,?_⟩
  · have hi := (Nat.le_add_left _ _).trans portBound
    unfold innerWidth at hi
    omega
  · unfold Fits
    rw [strideEq]
    exact (Nat.add_le_add_right fields _).trans portBound

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TransmissionSiteRowContext
section


/-! # The signed processor row installed on each physical contraction tape

The prepared row is obtained by executing the fixed parser and frame cutters from
the literal word, exterior pins and shared interior bits. Its primary sorting lane
contains the real time-zero records for its local portion of RAM initialization.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RAMTape TeamTapeHandoff TeamSite TeamSite.Processor

variable {pc reg k routines m g R r w a n e : ℕ} {Q Γ : Type}
variable {P : TeamOpcode.Program pc reg k routines} {lib : Fin routines → Macro Q Γ m g}

/-- Field-by-field identification of a physical processor context with the owner,
the fixed team parameters, and the interior assignment of the actual contraction. -/
structure RowInstalled (S : SiteData R r reg k w a) (u : Fin (R+1)) (j : Fin r)
    (int : Wires.Edge r reg w e (w+1) → Bool) (f : Frame w reg)
    (raw data : List Bool) (address : ℕ)
    (X : Row.Context P lib n (Nat.clog 2 r) e w) : Prop where
  rawEq : X.raw = raw
  lastEq : X.last = last j
  frameEq : X.frame = f
  pubEq : X.pub = S.publicWords u
  blockEq : X.block = S.block
  limitEq : X.limit = S.limit
  capEq : X.cap = S.burst
  primaryEq : X.primary = Wires.primary j
  secondaryEq : X.secondary = Wires.secondary j
  fieldsEq : X.fields = (Wires.edgeEquiv int).2
  initialEq : X.initial = TeamTapeInputEmit.records (w+1) address data
  outgoing : X.base .outgoing = egress int j
  dataWithin : data.length ≤ n
  preludeBound : X.preludeTicks ≤ preludeTime (entryBudget w n e data.length) reg k w (last j)

variable {S : SiteData R r reg k w a} {u : Fin (R+1)} {j : Fin r}
    {int : Wires.Edge r reg w e (w+1) → Bool} {f : Frame w reg}
    {raw data : List Bool} {address : ℕ} {X : Row.Context P lib n (Nat.clog 2 r) e w}

/-- Parser and frame extraction consume at most the prefix budget used by the uniform
row clock. -/
theorem RowInstalled.prefix_le (h : RowInstalled S u j int f raw data address X) :
    X.preludeTicks ≤ Budget.inputCost n w (2^e) data.length + Budget.prefixCost reg k w X.last := by
  rw [h.lastEq]
  have pre := h.preludeBound
  unfold preludeTime entryBudget at pre
  unfold Budget.inputCost Budget.prefixCost
  omega

/-- Bound the complete local physical path using this actual initialization length,
real owner role and runtime record count. -/
theorem RowInstalled.cost_le (h : RowInstalled S u j int f raw data address X)
    (body : ℕ) (es : List (TeamRAM.Event w)) :
    X.cost body es ≤ Budget.total reg k n (Nat.clog 2 r) e w data.length body
      (X.slots es).length (last j) := by
  have pre := h.preludeBound
  unfold preludeTime entryBudget at pre
  unfold Row.Context.cost Budget.total Budget.inputCost Budget.prefixCost
  omega

/-- The first optional padded sorter block cannot coincide with its real owner. -/
private theorem secondary_ne (j : Fin r) (v : Word (Nat.clog 2 r))
    (h : Wires.secondary j = some v) : v ≠ Wires.primary j := by
  unfold Wires.secondary at h
  split at h
  · cases h
    intro eq
    have val := congrArg Fin.val eq
    change j.val+r = j.val at val
    have bound := j.isLt
    omega
  · contradiction

set_option maxHeartbeats 800000 in
set_option maxRecDepth 3000 in
/-- Construction of the row context from the genuine fixed input tape, including
all input registers, the signed-loop bank and both actual sorting lanes. A sender
can supply any candidate output bits. The typed incoming frame names its bits. -/
theorem siteRowContextWith (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc reg k routines)
    (lib : Fin routines → Macro Q Γ m g) (S : SiteData R r reg k w a)
    (d link n e : ℕ) (fit : fitsWith physical reg k r w a R link n e)
    (hw : 0 < w) (hB : 2^e ≤ n) (hD : Nat.clog 2 r ≤ n) (hW : w+1 ≤ n)
    (hL : TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ n)
    (capacity : 2^Nat.clog 2 r*2^e < 2^(w+1)) (pcs : pc ≤ 2^w)
    (u : Fin (R+1)) (j : Fin r) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (int : Wires.Edge r reg w e (w+1) → Bool)
    (ibase hbase starbase : ℕ) (f : Frame w reg) (incoming : f.bits = ingress (S.start P u) int j) :
    let G := wiringWith physical P S d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    let data := F.row j
    let stride := entryStride physical (w+1) n (prefixCapacity r k reg w n+1+a) R link
    let address := j.val*stride
    let raw := List.ofFn (G.word pin ext int u j)
    2*(address+data.length) ≤ 2^(w+1) → 2*data.length+2*S.block.val ≤ 4*2^e →
    ∃ X : Row.Context P lib n (Nat.clog 2 r) e w, RowInstalled S u j int f raw data address X := by
  intro G F data stride address raw room space
  have initSpace : 2*data.length ≤ 4*2^e := by omega
  obtain ⟨t,bank,clock,parsed,startup,work,route,sent,payload,_⟩ :=
    sitePreludeWith physical P lib S d link n e fit hw hB u j pin ext int ibase hbase starbase room initSpace
  let X : Row.Context P lib n (Nat.clog 2 r) e w := {
    raw := raw
    base := bank
    last := last j
    preludeTicks := t
    prelude := parsed
    pub := S.publicWords u
    block := S.block
    limit := S.limit
    cap := S.burst
    frame := f
    startup := by rw [incoming]; exact startup
    payload := payload
    fields := (Wires.edgeEquiv int).2
    primary := Wires.primary j
    secondary := Wires.secondary j
    distinct := secondary_ne j
    initial := TeamTapeInputEmit.records (w+1) address data
    hw₂ := by omega
    capacity := capacity
    hd := hD
    hw := hW
    hB := hB
    hL := hL
    work := work
    space := by simpa only [TeamTapeInputEmit.length_records] using space
    fits := pcs
    route := route }
  have len := congrArg List.length (wordEqWith physical P S d link n e fit u j pin ext int ibase hbase starbase)
  change raw.length = (data ++ ownerStream int j ++ _).length at len
  have width : raw.length = n := List.length_ofFn
  simp only [List.length_append,width] at len
  exact ⟨X, rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,sent,by omega,clock⟩

variable [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

set_option maxRecDepth 3000 in
/-- The signed physical processor instance, using its own universal program prefix. -/
theorem siteRowContext (d link n e : ℕ) (fit : Fits P lib r w a R link n e)
    (hw : 0 < w) (hB : 2^e ≤ n) (hD : Nat.clog 2 r ≤ n) (hW : w+1 ≤ n)
    (hL : TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ n)
    (capacity : 2^Nat.clog 2 r*2^e < 2^(w+1)) (pcs : pc ≤ 2^w)
    (u : Fin (R+1)) (j : Fin r) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (int : Wires.Edge r reg w e (w+1) → Bool)
    (ibase hbase starbase : ℕ) (f : Frame w reg) (incoming : f.bits = ingress (S.start P u) int j) :
    let G := wiring P lib S d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    let data := F.row j
    let stride := entryStride (Processor.machine P lib) (w+1) n (prefixCapacity r k reg w n+1+a) R link
    let address := j.val*stride
    let raw := List.ofFn (G.word pin ext int u j)
    2*(address+data.length) ≤ 2^(w+1) → 2*data.length+2*S.block.val ≤ 4*2^e →
    ∃ X : Row.Context P lib n (Nat.clog 2 r) e w, RowInstalled S u j int f raw data address X := siteRowContextWith (Processor.machine P lib) P lib S d link n e fit hw hB hD hW hL
    capacity pcs u j pin ext int ibase hbase starbase f incoming

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.FiniteProcessorCallback
section


/-! # All finite-field callbacks of the actual validator

An enabled callback updates the processor by the native field correction for the
resolved opcode. The words, choices, records and signed continuation coincide
with the original physical instruction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP BurstRAM RAMTape TeamSite TeamSite.Work TeamPrivateFragment
open RAMSerialization (WordRecord)
open TeamEventRecords (physicalSlots)



variable {Q Γ : Type} {p r k a m g w H : ℕ} {F : Type*} [Field F] [Fintype F] {hw : 2 ≤ w+1}

private theorem choose_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a)
    (sg : Option Bool) (acc : F) (yes no : Fin p) (b : Bool) (rest : List Bool) (s : Stacks (Port r k (m*g))) :
    StackRuns (replay (loopCode P lib weights)) 1
      ((.clock sg (.exit (.callback (.native (.choose yes no)))),Fintype.equivFin F acc),b::rest) s
      ((Loop.resume sg (if b then yes else no),Fintype.equivFin F acc),rest) s := by
  cases b <;> apply StackRuns.cons _ (StackRuns.nil ..) <;> exact .goto (by
    simp [replay,loopCode,FieldStack.productCode,Loop.code,loopFactor,Loop.callback,StackOp.rename])

/-- Every successful RAM event replays on the real charged site with exactly its
old-word and native choices. Its canonical records are appended, the native
successor registers are committed, and its path contribution multiplies the
site sign before the next instruction is entered. -/
theorem callback_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (fuel : ℕ)
    (weights : Returns Q Γ F m a) (acc : F) (sg : Option Bool) (out : TeamOpcode.Exit p r a) (bank : PrivateRAM.LogConfig w p r)
    (e : TeamRAM.Event w) (next : TeamOpcode.State w p r) (win : Window w) (tick : Word w)
    (pub : Fin k → Word w) {rs : List (WordRecord (w+1))} {s : Stacks (Port r k (m*g))}
    (work : Ready hw H rs s) (clock : s ∘ Port.clock = win.callbackBank pub bank.reg tick)
    (action : (out.action (fun j => (lib j).eval fuel) bank).action = some e.action)
    (advance : (out.action (fun j => (lib j).eval fuel) bank).advance e.choices e.old = some (next,e.sign))
    (cap : e.action.extra ≤ win.cap.val) (time : tick.val+e.action.extra ≤ 2^w)
    (free : rs.length+2*e.old.length ≤ 4*H) (suffix : List Bool) :
    ∃ t b, t ≤ eventBudget w m g fuel e.action.extra ∧
      StackRuns (replay (loopCode P lib weights)) t
        ((.clock sg (.exit (.callback out)),Fintype.equivFin F acc),eventBits e ++ suffix) s
        ((Loop.resume (Loop.times sg (signBit e.sign)) next.pc,Fintype.equivFin F (acc*eventAdjustment lib weights fuel out e)),suffix) b ∧
      Ready hw H (rs++physicalSlots tick.val e) b ∧ b ∘ Port.clock = win.callbackBank pub next.reg tick := by
  simp only [eventBits,List.append_assoc]
  rcases e with ⟨ac,vs,bits,weight⟩
  have simpleTime : 1 ≤ eventBudget w m g fuel 0 := le_trans (by omega) (ordinary_budget w m g fuel)
  have regs (i) : s (isa (.reg i)) = wordBits (bank.reg i) := congrFun clock (.isa (.reg i))
  have st : s (.clock .stamp) = wordBits tick := congrFun clock .stamp
  have max : s (.clock .maxBurst) = wordBits win.cap := congrFun clock .maxBurst
  cases out with
  | sign negative pc =>
    change some (.ordinary none) = some ac at action
    cases action
    cases bits <;> cases vs <;> try contradiction
    change some (⟨pc,bank.reg⟩, if negative then .minus else .plus) = some (next,weight) at advance
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj advance)
    simp only [eventAdjustment,mul_one,slots_empty,List.append_nil,encode_negative]
    exact ⟨1,s,simpleTime,.cons (.goto (by simp [replay,loopCode,FieldStack.productCode,Loop.code,loopFactor,Loop.callback,StackOp.rename,TeamBurstProbe.choices])) (.nil ..),work,clock⟩
  | native cb =>
    cases cb with
    | accept | reject | returnState => contradiction
    | next pc =>
      change some (.ordinary none) = some ac at action
      cases action
      cases bits <;> cases vs <;> try contradiction
      change some (⟨pc,bank.reg⟩,.plus) = some (next,weight) at advance
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj advance)
      simp only [eventAdjustment,mul_one,slots_empty,List.append_nil,times_plus]
      exact ⟨1,s,simpleTime,.cons (.goto (by simp [replay,loopCode,FieldStack.productCode,Loop.code,loopFactor,Loop.callback,StackOp.rename,TeamBurstProbe.choices])) (.nil ..),work,clock⟩
    | choose yes no =>
      change some (.ordinary none) = some ac at action
      cases action
      rcases bits with _ | ⟨b,_ | ⟨_,tail⟩⟩ <;> cases vs <;> try contradiction
      change some (⟨if b then yes else no,bank.reg⟩,.plus) = some (next,weight) at advance
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj advance)
      simp only [eventAdjustment,mul_one,slots_empty,List.append_nil,times_plus]
      exact ⟨1,s,simpleTime,choose_run P lib weights sg acc yes no b suffix s,work,clock⟩
    | read dst addr pc =>
      change some (.ordinary (some ((bank.reg addr).val,none))) = some ac at action
      cases action
      cases bits <;> rcases vs with _ | ⟨v,_ | ⟨_,tail⟩⟩ <;> try contradiction
      change some (⟨pc, Function.update bank.reg dst v⟩,.plus) = some (next,weight) at advance
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj advance)
      obtain ⟨t,b,ht,run,ready,bank'⟩ := memory_run P lib weights sg acc pc (.load dst addr) v suffix work pub
        ⟨pc,bank.reg⟩ (TeamTapeHandoff.chargeRegisters win.block win.global win.elapsed 0) tick win.cap clock
        (by simpa using free)
      rw [show TeamMemoryCallback.pair (.load dst addr) bank.reg tick v = _ from
        TeamEventRecords.ordinary_slots (.load dst addr) bank.reg tick v [] .plus] at ready
      simp only [eventAdjustment,mul_one,times_plus]
      exact ⟨t,b,ht.trans (ordinary_budget ..),by simpa [TeamBurstProbe.choices,memoryExit] using run,ready,bank'⟩
    | write addr src pc =>
      change some (.ordinary (some ((bank.reg addr).val,some (bank.reg src)))) = some ac at action
      cases action
      cases bits <;> rcases vs with _ | ⟨v,_ | ⟨_,tail⟩⟩ <;> try contradiction
      change some (⟨pc,bank.reg⟩,.plus) = some (next,weight) at advance
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj advance)
      obtain ⟨t,b,ht,run,ready,bank'⟩ := memory_run P lib weights sg acc pc (.store addr src) v suffix work pub
        ⟨pc,bank.reg⟩ (TeamTapeHandoff.chargeRegisters win.block win.global win.elapsed 0) tick win.cap clock
        (by simpa using free)
      rw [show TeamMemoryCallback.pair (.store addr src) bank.reg tick v = _ from
        TeamEventRecords.ordinary_slots (.store addr src) bank.reg tick v [] .plus] at ready
      simp only [eventAdjustment,mul_one,times_plus]
      exact ⟨t,b,ht.trans (ordinary_budget ..),by simpa [TeamBurstProbe.choices,memoryExit] using run,ready,bank'⟩
  | call j addr len pc =>
    change (if (bank.reg addr).val+(bank.reg len).val ≤ 2^w
      then some (.burst (bank.reg addr).val (bank.reg len).val) else none) = some ac at action
    split at action <;> try contradiction
    rename_i legal
    obtain rfl := Option.some.inj action
    change (if vs.length = (bank.reg len).val then ((lib j).eval fuel vs bits).map
      (fun z => (⟨pc,bank.reg⟩,z)) else none) = some (next,weight) at advance
    split at advance <;> try contradiction
    rename_i length
    obtain ⟨z,he,eq⟩ := Option.map_eq_some_iff.mp advance
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨n,hn,sign,u,native,rfl⟩ := ((lib j).eval_iff ..).mp he
    have range : (bank.reg addr).val+vs.length ≤ 2^w := length.symm ▸ legal
    have ticks : tick.val+vs.length ≤ 2^w := length.symm ▸ time
    obtain ⟨t,b,ht,run,ready,bank'⟩ := loop_private_run P lib weights acc sg j addr len pc work (bank.reg addr)
      (bank.reg len) tick win.cap (regs addr) (regs len) st max ⟨cap,legal⟩ (length ▸ free)
      vs length native fuel hn suffix
    have eqSlots := TeamEventRecords.burst_slots (bank.reg addr) tick vs bits (TeamPrivateCall.sign sign) range ticks
    rw [length] at eqSlots
    rw [eqSlots] at ready
    rw [length] at ht
    simp only [eventAdjustment,returned,signBit_sign]
    exact ⟨_,_,ht.trans (burst_budget _ _ _ _ _ _ hn.le),run,ready,bank'.trans clock⟩

end FieldProcessor

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.FiniteProcessorChunk
section


/-! # Chronological finite-field instruction blocks

The physical guarded fetch, exact callback and timestamp reset realize every
source event in its original time. The whole chunk reads its recorded private
choices and carries the product of field adjustments to its exit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape TeamSite TeamPrivateFragment TeamTapeHandoff
open BurstRAM (Word wordBits)
open RAMSerialization (WordRecord)
open TeamRAM (Event)
open TeamEventRecords (physicalSlots)


variable {Q Γ : Type} {p r k a m g w H : ℕ} {F : Type*} [Field F] [Fintype F] {hw : 2 ≤ w+1}

/-- One full charged native instruction, with no hidden choices in dispatch or reset.
The output is ready for any subsequent instruction on the same bank. -/
theorem event_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) (weights : Returns Q Γ F m a) (acc : F)
    (pub : Fin k → Word w) (s next : TeamOpcode.State w p r) (c : Window w) (sg : Option Bool)
    (e : Event w) (rs : List (WordRecord (w+1))) (base : Stacks (Port r k (m*g))) (rest : List Bool)
    (safe : c.Safe) (fits : c.Fits e.action.extra) (cap : e.action.extra ≤ c.cap.val)
    (act : (P.fetch pub (fun j => (lib j).eval fuel) s).action = some e.action)
    (go : (P.fetch pub (fun j => (lib j).eval fuel) s).advance e.choices e.old = some (next,e.sign))
    (clock : base ∘ Port.clock = c.bank pub s) (ready : Work.Ready hw H rs base)
    (space : rs.length+2*c.block.val ≤ 4*H) :
    ∃ n out, n ≤ instructionBudget w m g fuel e.action.extra ∧
      StackRuns (replay (loopCode P lib weights)) n ((.clock sg (.enter s.pc),Fintype.equivFin F acc),eventBits e++rest) base
        ((.clock (Loop.times sg (signBit e.sign)) (.enter next.pc),Fintype.equivFin F (acc*eventAdjustment lib weights fuel (TeamOpcode.prepare P pub s).1 e)),rest) out ∧
      Work.Ready hw H (rs++physicalSlots (c.elapsed.val+1) e) out ∧
      out ∘ Port.clock = (c.charge e.action.extra).bank pub next ∧
      (rs++physicalSlots (c.elapsed.val+1) e).length + 2*(c.charge e.action.extra).block.val ≤ 4*H := by
  let M : TeamOpcode.Macros w a := fun j => (lib j).eval fuel
  let prep := TeamOpcode.prepare P pub s
  let win := c.charge e.action.extra
  let ticks := c.first
  let cb := win.callbackBank pub prep.2.reg ticks
  let mid := installStacks Port.clock base cb
  have cr := charged_result P pub M s c e act cap fits
  obtain ⟨n,hn,guard⟩ := clock_run P lib weights sg acc pub s c.block c.global c.elapsed c.cap safe base clock (eventBits e++rest)
  rw [cr] at guard
  have cm : mid ∘ Port.clock = cb := funext fun u => installStacks_at (fun _ _ he => Port.clock.inj he) ..
  rw [← TeamOpcode.prepare_action] at act go
  have first := c.first_val safe fits
  obtain ⟨hblock,_,htime,hs⟩ := c.charged_values e.action.extra safe fits
  have tickBound : ticks.val+e.action.extra ≤ 2^w := by
    have he := (c.charge e.action.extra).elapsed.isLt
    change c.first.val + _ ≤ _; rw [first]; omega
  have count := old_length_le _ _ _ act go
  have room := fits.1
  obtain ⟨t,b,ht,callback,hr,cbank⟩ := callback_run P lib fuel weights acc sg prep.1 prep.2 e next win ticks pub
    (ready.installClock cb) cm act go cap tickBound (by omega) rest
  have reset := reset_run P lib weights (Loop.times sg (signBit e.sign)) (acc*eventAdjustment lib weights fuel prep.1 e) next.pc b rest
  have tickLen : (b (.clock .stamp)).length = w := (congrArg List.length (congrFun cbank .stamp)).trans (BurstRAM.length_wordBits _)
  rw [tickLen] at reset
  rw [show ticks.val = c.elapsed.val+1 from first] at hr
  refine ⟨_,_,Nat.add_le_add_right (Nat.add_le_add hn ht) _, (guard.trans callback).trans reset,hr.reset,
    reset_clock win pub next ticks b cbank,?_⟩
  rw [List.length_append,hblock]
  have hlen := slots_length_le (c.elapsed.val+1) e
  omega

/-- The complete chronological native block replays from the actual register, countdown
and record bank. Every subsequent continuation receives the untouched suffix of choice
bits and the unmodified order of the accumulated typed sorter slots. -/
theorem chunk_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (fuel : ℕ) (weights : Returns Q Γ F m a) (pub : Fin k → Word w) {s last : TeamOpcode.State w p r} {c fin : Window w}
    {es : List (Event w)} (chunk : Chunk (P.fetch pub (fun j => (lib j).eval fuel)) s c es last fin)
    (sg : Option Bool) (acc : F) (rs : List (WordRecord (w+1))) (base : Stacks (Port r k (m*g))) (rest : List Bool)
    (safe : c.Safe) (clock : base ∘ Port.clock = c.bank pub s) (ready : Work.Ready hw H rs base)
    (space : rs.length+2*c.block.val ≤ 4*H) :
    ∃ n out, n ≤ Work.chunkBudget w m g fuel es ∧
      StackRuns (replay (loopCode P lib weights)) n ((.clock sg (.enter s.pc),Fintype.equivFin F acc),chunkBits es++rest) base
        ((.clock (chunkSign sg es) (.enter last.pc),Fintype.equivFin F (acc*foldEvents P pub lib fuel (eventAdjustment lib weights fuel) s es)),rest) out ∧
      Work.Ready hw H (rs++chunkSlots (c.elapsed.val+1) es) out ∧
      out ∘ Port.clock = fin.bank pub last ∧
      (rs++chunkSlots (c.elapsed.val+1) es).length + 2*fin.block.val ≤ 4*H := by
  induction chunk generalizing sg acc rs base with
  | nil =>
    simp only [foldEvents,mul_one]
    refine ⟨0,base,le_rfl,.nil ..,?_,clock,?_⟩ <;> simpa only [chunkSlots,TeamEventRecords.historySlots,List.append_nil]
  | @cons s c e next es last fin act go fits cap later ih =>
    obtain ⟨n,b,hn,first,hb,cb,room⟩ := event_run P lib fuel weights acc pub s next c sg e rs base
      (chunkBits es++rest) safe fits cap act go clock ready space
    obtain ⟨_,_,time,hs⟩ := c.charged_values e.action.extra safe fits
    obtain ⟨t,out,ht,tail,ready',bank',space'⟩ := ih (Loop.times sg (signBit e.sign)) (acc*eventAdjustment lib weights fuel (TeamOpcode.prepare P pub s).1 e) _ b hs cb hb room
    have hgo : (P.fetch pub (TeamSiteEvents.macros lib fuel) s).advance e.choices e.old = some (next,e.sign) := go
    have stamp : (c.charge e.action.extra).elapsed.val + 1 = c.elapsed.val+1+(1+e.action.extra) := by omega
    refine ⟨n+t,out,Nat.add_le_add hn ht,?_,?_,bank',?_⟩
    · simpa only [chunkBits, List.flatMap_cons, List.append_assoc, chunkSign,List.foldl_cons,foldEvents,hgo,mul_assoc] using first.trans tail
    · simpa only [chunkSlots,TeamEventRecords.historySlots, stamp, List.append_assoc] using ready'
    · simpa only [chunkSlots,TeamEventRecords.historySlots, stamp, List.append_assoc] using space'

end FieldProcessor

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TransmissionSiteRowChecks
section


/-! # Identifying the installed endpoint and memory checks with team traversal

The public first frame or the shared predecessor bits determine the typed input.
The final owner tests for a halt, and every other owner compares every successor
bit. The rows used by the physical sorter begin at the same addresses and clock
offsets as the traversal's chronological rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RAMTape TeamTapeHandoff TeamSite TeamSite.Processor
open TeamSiteTraversal (Reads Writes)

variable {pc reg k routines m g R r w a n e : ℕ} {Q Γ : Type}
variable {P : TeamOpcode.Program pc reg k routines} {lib : Fin routines → Macro Q Γ m g}
variable {S : SiteData R r reg k w a} {u : Fin (R+1)} {j : Fin r}
    {int : Wires.Edge r reg w e (w+1) → Bool} {f : Frame w reg}
    {raw data : List Bool} {address : ℕ} {X : Row.Context P lib n (Nat.clog 2 r) e w}

/-- The traversal predicate reads exactly the sender or public frame chosen by the
real local processor. At the first site this uses injectivity of the frame bits. -/
theorem ingress_eq_iff (start f : Frame w reg) (int : Wires.Edge r reg w e (w+1) → Bool) (j : Fin r) :
    f.bits = ingress start int j ↔ Reads (Wires.edgeEquiv int).1 start j f := by
  by_cases first : j.val = 0
  · simp only [ingress,Reads,first,ite_true]
    exact Frame.bits_injective.eq_iff
  · simp only [ingress,Reads,first,ite_false]

/-- The actual guard for a proposed endpoint is the traversal's full frame comparison
at an interior owner and its accepting-halt test at the last owner. -/
theorem RowInstalled.guard_iff (h : RowInstalled S u j int f raw data address X) (out : Frame w reg) :
    X.guard out = true ↔ Writes (Wires.edgeEquiv int).1 j out := by
  have bound := j.isLt
  by_cases interior : j.val+1 < r
  · have later : j.val+1 ≠ r := by omega
    simp [Row.Context.guard,h.lastEq,last,later,h.outgoing,egress,Writes,interior]
  · have final : j.val+1 = r := by omega
    simp [Row.Context.guard,h.lastEq,last,final,Writes]

/-- The two real sorting lanes read the chronological probes for exactly this owner,
starting at its global input address and at the tick of the decoded predecessor. -/
theorem RowInstalled.sorted_iff (h : RowInstalled S u j int f raw data address X)
    (rows : Fin r → List Bool) (source : data = rows j)
    (offset : address = TeamTapeInputEmit.rowStart rows j) (es : List (TeamRAM.Event w)) :
    X.sorted es ↔ TeamSiteTraversal.sorted X.hw₂ X.capacity rows int j f es := by
  have eq : X.rows es = fun v => if v = Wires.primary j then
      TeamTapeInputEmit.records (w+1) (TeamTapeInputEmit.rowStart rows j) (rows j) ++
        TeamEventRecords.historySlots (f.elapsed.val+1) es else [] := by
    funext v
    simp only [Row.Context.rows,Row.Context.slots,h.primaryEq,h.initialEq,h.frameEq,source,offset,chunkSlots]
  simp only [Row.Context.sorted,TeamSiteTraversal.sorted,eq,h.primaryEq,h.secondaryEq,h.fieldsEq]

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.FiniteProcessorLoopClose
section


/-! # The field product at the physical halt or handoff of a charged chunk -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape TeamSite TeamSiteEvents SupplyRun TeamPrivateFragment
open BurstRAM (Word)
open RAMSerialization (WordRecord)
open TeamRAM (Event)

variable {Q Γ : Type} {p r k a m g w H : ℕ} {F : Type*} [Field F] [Fintype F] {hw : 2 ≤ w+1}

/-- A complete guarded chunk carries its field product into the physical close or
handoff, on the actual chronological record bank and with its original clock. -/
theorem close_complete (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : Fin a → Macro Q Γ m g)
    (weights : Returns Q Γ F m a) (fuel : ℕ) {s last : TeamOpcode.State w p r} {c fin : Window w} {es : List (Event w)}
    (chunk : Chunk (P.fetch pub (macros lib fuel)) s c es last fin) (live : Option (Fin p)) (closed : Closed P pub last fin live)
    (sg : Option Bool) (acc : F) (rs : List (WordRecord (w+1))) (base : Stacks (Port r k (m*g))) (suffix : List Bool)
    (safe : c.Safe) (clock : base ∘ Port.clock = c.bank pub s) (work : Work.Ready hw H rs base) (space : rs.length+2*c.block.val ≤ 4*H) :
    let endAcc := acc*foldEvents P pub lib fuel (eventAdjustment lib weights fuel) s es
    ∃ n b, n ≤ Work.chunkBudget w m g fuel es+Work.closeBudget w ∧
      StackRuns (replay (loopCode P lib weights)) n
        ((.clock sg (.enter s.pc),Fintype.equivFin F acc),chunkBits es++suffix) base
        ((.close (chunkSign sg es) live,Fintype.equivFin F endAcc),suffix) b ∧
      Work.Ready hw H (rs++chunkSlots (c.elapsed.val+1) es) b ∧ b ∘ Port.clock = fin.bank pub last := by
  intro endAcc
  obtain ⟨n,b,hn,path,ready,hclock,_⟩ := chunk_run P lib fuel weights pub chunk sg acc rs base suffix safe clock work space
  obtain ⟨t,ht,guard⟩ := clock_run P lib weights (chunkSign sg es) endAcc pub last fin.block fin.global fin.elapsed fin.cap
    (chunk.clock safe).2.2.1 b hclock suffix
  change StackRuns (replay (loopCode P lib weights)) _ _ _
    ((.clock (chunkSign sg es) (.exit (exit P pub last fin)),Fintype.equivFin F endAcc),suffix)
    (installStacks Port.clock b (outputBank P pub last fin)) at guard
  have noCall : ∀ o, exit P pub last fin ≠ .callback o := by
    rcases closed with ⟨_,h⟩ | ⟨_,h⟩ <;> simp [h]
  rw [noncallback_bank P pub last fin noCall,installStacks_eq (fun _ _ he => Port.clock.inj he) b _ (congrFun hclock)] at guard
  have finalStep : StackRuns (replay (loopCode P lib weights)) 1
      ((.clock (chunkSign sg es) (.exit (exit P pub last fin)),Fintype.equivFin F endAcc),suffix) b
      ((.close (chunkSign sg es) live,Fintype.equivFin F endAcc),suffix) b := by
    rcases closed with ⟨rfl,h⟩ | ⟨rfl,h⟩ <;> rw [h] <;> apply StackRuns.cons _ (StackRuns.nil ..) <;>
      exact .goto (by simp [replay,loopCode,FieldStack.productCode,Loop.code,loopFactor,StackOp.rename])
  exact ⟨_,_,by unfold Work.closeBudget; omega,(path.trans guard).trans finalStep,ready,hclock⟩

end FieldProcessor

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamContractionSignedSum
section


/-! # Integer readout after the checked row dictionary -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP TeamSite TeamSiteConsistency TeamSiteEvents UniversalMachine TeamContraction.Wires Filter
open scoped Classical

variable {p regs k a m g : ℕ} {Q Γ : Type} [Fintype Q]

/-- The fixed compiled program has the true native signed value whenever the concrete
row replay dictionary holds. Its one compilation threshold is independent of the
wire layout, geometry, team size and machine inputs. -/
theorem eventually_value_of_rows (P : TeamOpcode.Program p regs k a) (lib : Fin a → Macro Q Γ m g) :
    ∀ᶠ n : ℕ in atTop, ∀ (R teams t d link inner e w : ℕ) (M : Setup teams w p regs k a e)
      (G : Wiring R teams t d link inner n (Edge teams regs w e (w+1))),
      M.program = P → G.program = programPrefix (Processor.machine P lib) →
      ∀ pin ext team fuel, M.lib = macros lib fuel → max 1 (fuel-1) ≤ M.privateClock →
      RowDictionary M G lib pin ext team → G.value pin ext team = nativeValue M.machine M.limit.val M.cap.val M.privateClock := by
  filter_upwards [eventually_processor_witnesses P lib] with n compiled
  intro R teams t d link inner e w M G program header pin ext team fuel library clock dictionary
  subst P
  have b := dictionary.bijection fuel library clock
  have signed := compiled R teams t d link inner (Edge teams regs w e (w+1)) G header pin ext team
  refine signed.trans (Eq.trans ?_ b.sum_eq_native)
  apply Finset.sum_congr
  · ext s; simp only [Finset.mem_univ]
  · intro s _; rfl

end TeamContraction

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteProcessorRowClock
section


/-! # The measured clock for a native certificate on the physical input row

A native row cannot charge more than its initial block countdown. The parser
cost and the physical geometry therefore bound the replay on every choice
string at this row, including zero-weight private computations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor.Row

open VPVNP BurstRAM RAMTape TeamSiteEvents TeamTapeHandoff Filter

variable {Q Γ : Type} {p r k a m g n d e w : ℕ}
variable {P : TeamOpcode.Program p r k a} {lib : Fin a → Macro Q Γ m g}
variable (X : Context P lib n d e w)

/-- Native endpoint validation bounds the charged events by this row's actual
initial local countdown, including already halted predecessor frames. -/
theorem Context.charge_le (fuel : ℕ) {es : List (TeamRAM.Event w)} {out : Frame w r}
    (certificate : EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out) :
    TeamTapeHandoff.cost es ≤ X.block.val := by
  cases frame : X.frame with
  | accepted elapsed =>
    rw [frame] at certificate
    obtain ⟨rfl,_,_⟩ := certificate
    exact Nat.zero_le _
  | live word regs elapsed =>
    rw [frame] at certificate
    obtain ⟨ok,pc,z,fin,_,chunk,_⟩ := certificate
    exact (chunk.clock (X.windowSafe elapsed ok)).1

/-- The total physical budget covers the row cost when its executed prefix is
bounded by the input parser and word/frame loader costs. -/
theorem Context.cost_le_total (dataLength : ℕ) (prefixBound : X.preludeTicks ≤
      Budget.inputCost n w (2^e) dataLength + Budget.prefixCost r k w X.last)
    (body : ℕ) (es : List (TeamRAM.Event w)) :
    X.cost body es ≤ Budget.total r k n d e w dataLength body (X.slots es).length X.last := by
  unfold Context.cost Budget.total
  omega

/-- At every sufficiently large length, one clock covers all measured physical
rows and every endpoint certificate. The threshold depends on the fixed machine
architecture. The words, processor roles, inputs, and histories may all vary. -/
theorem eventually_row_clock (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) :
    ∀ᶠ n : ℕ in atTop, ∀ {d e w : ℕ} (X : Context P lib n d e w) (fuel dataLength : ℕ),
      X.block.val ≤ n → 2+e+d ≤ n → dataLength ≤ n → fuel ≤ n^25+1 →
      X.preludeTicks ≤ Budget.inputCost n w (2^e) dataLength + Budget.prefixCost r k w X.last →
      X.coversClock fuel (n^36) (fun es => X.cost (nativeCost w m g fuel es) es) := by
  filter_upwards [Budget.eventually_chunk_clock r k m g] with n clock
  intro d e w X fuel dataLength block dim data native front es out certificate
  have ticks := (X.charge_le fuel certificate).trans block
  exact (X.cost_le_total dataLength front _ es).trans
    (clock es (X.slots es).length X.last X.hw X.hB dim data native ticks)

end TeamSite.Processor.Row

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.FiniteProcessorEndpoint
section


/-! # Field-augmented endpoint decoder, live loop and sender -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape TeamSite TeamSite.Endpoint TeamPrivateFragment TeamLocalClock TeamTapeHandoff
open BurstRAM (Word)
open RAMTape.PublicExprMachine


variable {Q Γ : Type} {p r k a m g w : ℕ} {F : Type*} [Field F] [Fintype F]

/-- Only the instruction loop can contribute an endpoint field factor. -/
noncomputable def endpointFactor {P : TeamOpcode.Program p r k a} (lib : Fin a → Macro Q Γ m g)
    (weights : Returns Q Γ F m a) : Endpoint.Label P Q m g → F
  | .loop _ q => loopFactor lib weights q
  | _ => 1

/-- Actual finite-control endpoint with its accumulator. -/
noncomputable def endpointCode (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a) :=
  FieldStack.productCode (Endpoint.code P lib) (endpointFactor lib weights)

private def closing {P : TeamOpcode.Program p r k a} : Endpoint.Label P Q m g → Prop
  | .loop _ (.close ..) | .finish .. | .done .. | .invalid => True
  | _ => False

private theorem closing_next (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (q : Endpoint.Label P Q m g) (hq : closing q) : FieldStack.AllNext closing (Endpoint.code P lib q) := by
  cases q with
  | startup _ _ => exact hq.elim
  | loop last q => cases q <;> first | exact hq.elim | trivial
  | finish sg q =>
    cases q <;> first
      | exact FieldStack.allNext_rename _ _ _ _ (fun _ => trivial)
      | (rename_i ok; cases ok <;> trivial)
  | done _ | invalid => trivial

omit [Fintype F] in
private theorem closing_neutral (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a)
    (q : Endpoint.Label P Q m g) (h : closing q) : endpointFactor lib weights q = 1 := by
  cases q with
  | loop last q => cases q <;> first | rfl | exact h.elim
  | _ => rfl

/-- All physical sender and closing rows preserve the field element. -/
theorem close_lift (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a)
    (acc : F) {last sg live bits s q tail out n}
    (h : StackRuns (replay (Endpoint.code P lib)) n (.loop last (.close sg live),bits) s (q,tail) out) :
    StackRuns (replay (endpointCode P lib weights)) n ((.loop last (.close sg live),Fintype.equivFin F acc),bits) s
      ((q,Fintype.equivFin F acc),tail) out :=
  FieldStack.neutral_forward _ _ closing acc (closing_neutral P lib weights) (closing_next P lib) h trivial

/-- The physically checked predecessor frame is decoded on the original stacks,
and the field control enters its chosen next phase at the same time. -/
theorem predecessor_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (weights : Returns Q Γ F m a) (acc : F) (last : Bool) (fits : p ≤ 2^w) (pub : Fin k → Word w)
    (f : Frame w r) (H limit cap : Word w) (suffix bits : List Bool) (base : Stacks (Endpoint.Port r k (m*g)))
    (ready : base ∘ Endpoint.startup = Startup.input pub H limit cap (f.bits++suffix)) :
    ∃ t ≤ Startup.budget r w+1, StackRuns (replay (endpointCode P lib weights)) t
      ((.startup last (Startup.entry p r),Fintype.equivFin F acc),bits) base
      ((afterStartup last (Startup.result p f limit),Fintype.equivFin F acc),bits)
      (installStacks Endpoint.startup base (Startup.decoded pub f H (Startup.remaining p f limit) cap suffix)) := by
  obtain ⟨t,ht,hr⟩ := Startup.run p fits pub f H limit cap suffix
  let label := fun z => (Endpoint.Label.startup (P := P) (Q := Q) (m := m) (g := g) last z,Fintype.equivFin F acc)
  have lift := hr.lift Endpoint.startup startup_injective label base (target := endpointCode P lib weights) (by
    intro z hz
    have eq : Endpoint.code P lib (.startup last z) = (Startup.code p r k z).rename Endpoint.startup (.startup last) := by
      cases z with
      | done b => cases b <;> contradiction
      | _ => rfl
    simp only [endpointCode,FieldStack.productCode,label,endpointFactor,Equiv.symm_apply_apply,mul_one,eq,rename_acc])
  rw [installStacks_eq startup_injective base _ (congrFun ready)] at lift
  let b := installStacks Endpoint.startup base (Startup.decoded pub f H (Startup.remaining p f limit) cap suffix)
  have step : StackRuns (endpointCode P lib weights) 1 (label (.done (Startup.result p f limit))) b
      (afterStartup last (Startup.result p f limit),Fintype.equivFin F acc) b := by
    apply StackRuns.cons _ (StackRuns.nil ..)
    exact .goto (by simp [endpointCode,FieldStack.productCode,Endpoint.code,label,endpointFactor,StackOp.rename])
  exact ⟨_,by omega,replay_segment (lift.trans step) bits⟩

/-- Install an entire weighted loop run in the physical endpoint, preserving both
accumulators, every choice bit and all non-loop stacks. -/
theorem loop_segment (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a)
    (last : Bool) {t q acc bits s q' v rest out}
    (hr : StackRuns (replay (loopCode P lib weights)) t ((q,acc),bits) s ((q',v),rest) out)
    (base : Stacks (Endpoint.Port r k (m*g))) (ready : base ∘ Endpoint.Port.site = s) :
    StackRuns (replay (endpointCode P lib weights)) t ((.loop last q,acc),bits) base
      ((.loop last q',v),rest) (installStacks Endpoint.Port.site base out) := by
  let label := fun z : FieldStack.ProductState (Loop.Label P Q m g) F => (Endpoint.Label.loop last z.1,z.2)
  have r := TeamLink.replay_lift hr (endpointCode P lib weights) Endpoint.Port.site (fun _ _ he => Endpoint.Port.site.inj he)
    label base (by
    rintro ⟨z,i⟩ hz
    have eq : Endpoint.code P lib (.loop last z) = (Loop.code P lib z).rename Endpoint.Port.site (.loop last) := by
      cases z <;> first | rfl | simp [loopCode,FieldStack.productCode,Loop.code,StackOp.returns] at hz
    simp only [label,endpointCode,loopCode,FieldStack.productCode,endpointFactor,eq]
    cases Loop.code P lib z <;> rfl)
  rwa [installStacks_eq (fun _ _ he => Endpoint.Port.site.inj he) base s (congrFun ready)] at r

end FieldProcessor

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamProcessorInstallation
section


/-!
# The scaled RAM setup and measured physical processor contexts

The same exact literal, its optional pin copy and its exterior fields initialize
the native RAM and the physical row. The complete setup is valid for all choices
of their data. At every sufficiently large length the real processor context on
each such row fits the universal n³⁶ clock, including its private computations
and the concrete comparison sort.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP RAMTape BurstRAM TeamTapeHandoff TeamSite TeamSite.Processor TeamScales Filter

variable {pc reg k routines m g teams other n e w d : ℕ} {Q Γ : Type} [Fintype Q]
variable {P : TeamOpcode.Program pc reg k routines} {lib : Fin routines → Macro Q Γ m g}
variable {α ξ : ℝ}

/-- Supply arbitrary public registers and bits at the physical word width, while
fixing the three encoded clock parameters to the manuscript's actual integers. -/
noncomputable def SiteGeometry.data (geo : SiteGeometry P lib α ξ teams n other w e)
    (publicWords : Fin (other+1) → Fin k → Word w) (registers : Fin (other+1) → Fin reg → Word w)
    (advice : Fin (other+1) → Fin teams → Bool)
    (free : Fin (other+1) → Fin teams → Fin (siteFree P lib α teams w n) → Bool) :
    SiteData other teams reg k w (siteFree P lib α teams w n) :=
  ⟨publicWords,⟨block ξ n,geo.baseline.blockWord⟩,⟨ticks ξ teams n,geo.baseline.tickWord⟩,
    ⟨width n (1/2),geo.baseline.capWord⟩,registers,advice,free⟩

/-- At least half the reserved literal can carry the arbitrary original site
descriptions and the two striped public packets. -/
theorem SiteGeometry.free_half (geo : SiteGeometry P lib α ξ teams n other w e) :
    literal α n ≤ 2*siteFree P lib α teams w n := by
  have := geo.reserved
  unfold siteFree
  omega

/-- The actual parsed row length equals the charged stride for arbitrary exterior
bits and arbitrary optional pin assignments. -/
theorem SiteGeometry.input_length (geo : SiteGeometry P lib α ξ teams n other w e)
    (S : SiteData other teams reg k w (siteFree P lib α teams w n)) (u : Fin (other+1)) (j : Fin teams)
    (pin : Fin d → Bool) (ext : Exterior other teams (link ξ (other+1) n) → Bool)
    (ibase hbase starbase : ℕ) :
    let G := wiring P lib S d (link ξ (other+1) n) n e geo.fits
    let F := G.processorFields u pin ext ibase hbase starbase
    (F.row j).length = 2*literal α n+other*link ξ (other+1) n := by
  intro G F
  apply (F.row_length j).trans
  let t := entryLiteral (Processor.machine P lib) (w+1) n
    (prefixCapacity teams k reg w n+1+siteFree P lib α teams w n)
  change t+(other+1-1)*link ξ (other+1) n+t = _
  have he : t = literal α n := geo.literalSize
  rw [he,Nat.add_sub_cancel]; ring

/-- The complete native Setup for the literal, exterior bits and optional pins of
this specific physical contraction. The checked initialization uses one bit per
RAM word, exactly as the physical parser does. -/
noncomputable def SiteGeometry.nativeSetup (geo : SiteGeometry P lib α ξ teams n other w e)
    (hr : 0 < teams) (S : SiteData other teams reg k w (siteFree P lib α teams w n))
    (u : Fin (other+1)) (pin : Fin d → Bool) (ext : Exterior other teams (link ξ (other+1) n) → Bool)
    (ibase hbase starbase fuel privateClock : ℕ) : TeamSiteConsistency.Setup teams w pc reg k routines e :=
  let G := wiring P lib S d (link ξ (other+1) n) n e geo.fits
  let F := G.processorFields u pin ext ibase hbase starbase
  geo.baseline.setup hr P (S.publicWords u) (TeamSiteEvents.macros lib fuel) ⟨P.base.entry,S.registers u⟩
    privateClock F.row (fun j => (geo.input_length S u j pin ext ibase hbase starbase).trans_le geo.localInput)

/-- When the site literals carry the prescribed caps, the physical validator and the
native Setup use identical words for the block, cumulative cutoff and private burst.
The canonical `SiteGeometry.data` constructor satisfies the three premises definitionally. -/
theorem SiteGeometry.nativeSetup_words (geo : SiteGeometry P lib α ξ teams n other w e)
    (hr : 0 < teams) (S : SiteData other teams reg k w (siteFree P lib α teams w n))
    (blockEq : S.block.val = block ξ n) (limitEq : S.limit.val = ticks ξ teams n)
    (capEq : S.burst.val = width n (1/2)) (u : Fin (other+1)) (pin : Fin d → Bool)
    (ext : Exterior other teams (link ξ (other+1) n) → Bool) (ibase hbase starbase fuel privateClock : ℕ) :
    let native := geo.nativeSetup hr S u pin ext ibase hbase starbase fuel privateClock
    native.block = S.block ∧ native.limit = S.limit ∧ native.cap = S.burst :=
  ⟨Fin.ext blockEq.symm,Fin.ext limitEq.symm,Fin.ext capEq.symm⟩

/-- At this geometry every incoming verified frame has a measured physical context
on the actual input tape, for arbitrary pins, comparator wires and successor guess. -/
def SiteGeometry.measured (geo : SiteGeometry P lib α ξ teams n other w e) : Prop :=
  ∀ (S : SiteData other teams reg k w (siteFree P lib α teams w n)), S.block.val = block ξ n →
    ∀ (fuel : ℕ), fuel ≤ n^25+1 → ∀ {d : ℕ} (u : Fin (other+1)) (j : Fin teams) (pin : Fin d → Bool)
    (ext : Exterior other teams (link ξ (other+1) n) → Bool) (int : Wires.Edge teams reg w e (w+1) → Bool)
    (ibase hbase starbase : ℕ) (f : Frame w reg), f.bits = ingress (S.start P u) int j →
    let G := wiring P lib S d (link ξ (other+1) n) n e geo.fits
    let F := G.processorFields u pin ext ibase hbase starbase
    let stride := 2*literal α n+other*link ξ (other+1) n
    ∃ X : Row.Context P lib n (Nat.clog 2 teams) e w,
      RowInstalled S u j int f (List.ofFn (G.word pin ext int u j)) (F.row j) (j.val*stride) X ∧
      X.coversClock fuel (n^36) (fun es => X.cost (Row.nativeCost w m g fuel es) es)

/-- The universal clock covers every row at the validated numerical geometry. -/
theorem SiteGeometry.measured_of_clock (geo : SiteGeometry P lib α ξ teams n other w e)
    (clock : ∀ (X : Row.Context P lib n (Nat.clog 2 teams) e w) (fuel dataLength : ℕ),
      X.block.val ≤ n → 2+e+Nat.clog 2 teams ≤ n → dataLength ≤ n → fuel ≤ n^25+1 →
      X.preludeTicks ≤ Budget.inputCost n w (2^e) dataLength + Budget.prefixCost reg k w X.last →
      X.coversClock fuel (n^36) (fun es => X.cost (Row.nativeCost w m g fuel es) es)) : geo.measured := by
  intro S hBlock fuel hfuel d u j pin ext int ibase hbase starbase f incoming G F stride
  have len : (F.row j).length = stride := geo.input_length S u j pin ext ibase hbase starbase
  have localCap : stride ≤ 3*block ξ n := geo.localInput
  have atEnd : (j.val+1)*stride ≤ 2^w :=
    (Nat.mul_le_mul j.isLt localCap).trans geo.baseline.header
  have hwidth := geo.baseline.width
  have dim := geo.dimensions
  have prepare := siteRowContext P lib S d (link ξ (other+1) n) n e geo.fits (by omega)
    geo.baseline.localSort (by omega) geo.widened geo.comparators geo.baseline.sorter geo.baseline.pcs
    u j pin ext int ibase hbase starbase f incoming
  change (2*(j.val*(entryStride (Processor.machine P lib) (w+1) n
    (prefixCapacity teams k reg w n+1+siteFree P lib α teams w n) other (link ξ (other+1) n)) + (F.row j).length) ≤ 2^(w+1)) →
    2*(F.row j).length + 2*S.block.val ≤ 4*2^e → _ at prepare
  rw [geo.stride] at prepare
  obtain ⟨X,hX⟩ := prepare
    (by rw [len,pow_succ]; change 2*(j.val*stride+stride) ≤ 2^w*2; rw [← Nat.succ_mul]; exact (Nat.mul_le_mul_left 2 atEnd).trans_eq (Nat.mul_comm ..))
    (by rw [len,hBlock]; have := geo.baseline.rowCapacity; omega)
  have hn : block ξ n ≤ n := by have h₁ := geo.baseline.rowCapacity; have h₂ := geo.baseline.localSort; omega
  exact ⟨X,hX,clock X fuel _ (hX.blockEq ▸ hBlock ▸ hn) dim hX.dataWithin hfuel hX.prefix_le⟩

/-- Uniform instantiation of the quantitative team layout and the whole physical row clock.
The positive team exponent is fixed before the RAM program. Every permitted team size and
every setting of the optional pins, public data and exterior/interior bits is covered. -/
theorem eventually_measured_sites (D : ℕ) {α ξ : ℝ} (hα : α < 3) (hξ : 0 < ξ)
    (hsmall : ξ < 3/2) (horder : ξ ≤ α) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ {pc reg k routines m g : ℕ} {Q Γ : Type} [Fintype Q]
      (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → Macro Q Γ m g),
      ∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, 0 < teams → (teams : ℝ) ≤ (2 : ℝ)^((n : ℝ)^ω) →
      ∀ other : ℕ, ∃ geo : SiteGeometry P lib α ξ teams n other (logWidth teams n^(D+1))
        (Wires.sortExponent (block ξ n)), geo.measured := by
  obtain ⟨ω,hω,hgeom⟩ := eventually_siteGeometry D hα hξ hsmall horder
  refine ⟨ω,hω,?_⟩
  intro pc reg k routines m g Q Γ inst P lib
  filter_upwards [hgeom P lib,Row.eventually_row_clock P lib] with n geometry clock
  intro teams hr bound other
  have geo := geometry teams hr bound other
  exact ⟨geo,geo.measured_of_clock (fun X => clock X)⟩

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamContractionInstalled
section


/-! # The signed RAM value in a physically installed team

The fixed site-program literal is interpreted on its actual input wires. At every
sufficiently large length all accepted physical leaves correspond to the genuine
signed bounded executions on the same initialized memory. The inclusive native
private transition cap uses one extra interpreter tick to observe its halt.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RAMTape UniversalMachine TeamSite TeamSite.Processor TeamSiteEvents
open TeamSiteConsistency TeamTapeHandoff TeamSiteTraversal Filter
open scoped BigOperators Classical

variable {pc reg k routines m g : ℕ} {Q Γ : Type} [Fintype Q]

/-- The concrete raw wire words realize both finite physical row dictionaries.
They retain the true accepting signs and also detect a checked zero contribution. -/
theorem eventually_installed_rows (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → Macro Q Γ m g) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r w a d link e : ℕ) (S : SiteData R r reg k w a)
      (fit : Fits P lib r w a R link n e) (hr : 0 < r)
      (geo : Geometry r n pc w S.block.val S.burst.val S.limit.val e),
      w+1 ≤ n → 2+e+Nat.clog 2 r ≤ n →
      TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ n → S.block.val ≤ n →
      (∀ j vs, vs.length ≤ S.burst.val → (lib j).bounded (n^25+1) (vs : List (Word w))) →
      ∀ (u : Fin (R+1)) pin ext (ibase hbase starbase : ℕ),
        let G := wiring P lib S d link n e fit
        let F := G.processorFields u pin ext ibase hbase starbase
        ∀ own : ∀ j, (F.row j).length ≤ 3*S.block.val,
          let M := geo.setup hr P (S.publicWords u) (macros lib (n^25+1)) ⟨P.base.entry,S.registers u⟩ (n^25) F.row own
          RowDictionary M G lib pin ext u ∧ CheckedDictionary M G lib pin u ext := by
  filter_upwards [Row.eventually_row_clock P lib] with n rowClock
  intro R r w a d link e S fit hr geo hw hd hL hH bounded u pin ext ibase hbase starbase G F own M
  let stride := entryStride (machine P lib) (w+1) n (prefixCapacity r k reg w n+1+a) R link
  have offset (j : Fin r) : j.val*stride = TeamTapeInputEmit.rowStart F.row j := by
    apply Eq.trans _ (processor_rowStart F j).symm
    apply congrArg (j.val * ·)
    let lit := entryLiteral (machine P lib) (w+1) n (prefixCapacity r k reg w n+1+a)
    change 2*lit + R*link = (lit + ((R+1)-1)*link)+lit
    rw [Nat.add_sub_cancel,Nat.two_mul]
    ac_rfl
  have lookup (int : Wires.Edge r reg w e (w+1) → Bool) (j : Fin r) (f : Frame w reg)
      (received : Reads (Wires.edgeEquiv int).1 M.first j f) :
      ∃ X : Row.Context P lib n (Nat.clog 2 r) e w, RowInstalled S u j int f (List.ofFn (G.word pin ext int u j))
        (F.row j) (j.val*stride) X := by
    have ingressEq := (ingress_eq_iff (S.start P u) f int j).mpr received
    have room := row_input_size F.row M.header j
    rw [← offset j] at room
    have space : 2*(F.row j).length+2*S.block.val ≤ 4*2^e := by
      have hh := own j
      have hs := geo.rowCapacity
      omega
    exact siteRowContext P lib S d link n e fit (by have := geo.width; omega)
      geo.localSort (by omega) hw hL geo.sorter geo.pcs u j pin ext int ibase hbase starbase f ingressEq room space
  have localRows (int : Wires.Edge r reg w e (w+1) → Bool) (j : Fin r) (f : Frame w reg)
      (received : Reads (Wires.edgeEquiv int).1 M.first j f) (bits : List Bool) (sg : Option Bool) :
      let observed := ∃ es out, EndpointRow M.program M.pub M.lib M.block M.limit M.cap f es out ∧
        Writes (Wires.edgeEquiv int).1 j out ∧ sorted M.width M.sorter M.input int j f es ∧
        bits = chunkBits es ∧ chunkSign (some false) es = sg
      (checkedSite M G lib pin u ext int j bits sg ↔ observed) ∧
      (∀ neg, sg = some neg →
        ((bits,neg) ∈ physicalLeaves G Layout.input (Processor.code P lib) Processor.negative Processor.start
          36 pin ext int u j ↔ observed)) := by
    intro observed
    obtain ⟨X,installed⟩ := lookup int j f received
    have raw : X.raw = G.input pin ext int u j := installed.rawEq.trans (G.read_bits pin ext (fun _ => int) u j)
    have bound (j : Fin routines) (vs : List (Word w)) (len : vs.length ≤ X.cap.val) :
        (lib j).bounded (n^25+1) vs := bounded j vs (installed.capEq ▸ len)
    have time := rowClock X (n^25+1) (F.row j).length (installed.blockEq ▸ hH) hd installed.dataWithin le_rfl installed.prefix_le
    have rhs : X.certified (n^25+1) bits sg ↔ observed := by
      unfold Row.Context.certified
      simp only [installed.pubEq,installed.blockEq,installed.limitEq,installed.capEq,installed.frameEq,
        installed.guard_iff,installed.sorted_iff F.row rfl (offset j)]
      rfl
    constructor
    · have law := X.checked_row_iff (n^25+1) (n^36) bound time bits sg
      unfold Row.Context.checkedRun at law
      rw [raw] at law
      exact law.trans rhs
    · rintro neg rfl
      have law := X.row_iff (n^25+1) (n^36) bound time bits neg
      rw [raw] at law
      exact law.trans rhs
  exact ⟨fun int j f received bits neg => (localRows int j f received bits (some neg)).2 neg rfl,
    fun int j f received bits sg => (localRows int j f received bits sg).1⟩

/-- The signed contraction on a physically installed team equals the sum of its genuine
native RAM executions on the initialized header, with the original inclusive private
transition cutoff. The common threshold precedes all choices of dimensions and fields. -/
theorem eventually_installed_value (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → Macro Q Γ m g) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r w a d link e : ℕ) (S : SiteData R r reg k w a)
      (fit : Fits P lib r w a R link n e) (hr : 0 < r)
      (geo : Geometry r n pc w S.block.val S.burst.val S.limit.val e),
      w+1 ≤ n → 2+e+Nat.clog 2 r ≤ n →
      TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ n → S.block.val ≤ n →
      (∀ j vs, vs.length ≤ S.burst.val → (lib j).bounded (n^25+1) (vs : List (Word w))) →
      ∀ (u : Fin (R+1)) pin ext (ibase hbase starbase : ℕ),
        let G := wiring P lib S d link n e fit
        let F := G.processorFields u pin ext ibase hbase starbase
        ∀ own : ∀ j, (F.row j).length ≤ 3*S.block.val,
          let M := geo.setup hr P (S.publicWords u) (macros lib (n^25+1)) ⟨P.base.entry,S.registers u⟩ (n^25) F.row own
          G.value pin ext u = nativeValue M.machine M.limit.val M.cap.val M.privateClock := by
  filter_upwards [eventually_installed_rows P lib,eventually_value_of_rows P lib,eventually_ge_atTop 1]
    with n actual signed positive
  intro R r w a d link e S fit hr geo hw hd hL hH bounded u pin ext ibase hbase starbase G F own M
  have law := (actual R r w a d link e S fit hr geo hw hd hL hH bounded u pin ext ibase hbase starbase own).1
  apply signed R r _ d link _ e w M G rfl rfl pin ext u (n^25+1) rfl _ law
  change max 1 (n^25+1-1) ≤ n^25
  rw [Nat.add_sub_cancel]
  exact max_le (Nat.pow_pos positive) le_rfl

/-- Every exterior transmission is summed once, with independent native paths on each
team and true initialization of the corresponding local header. The equality concerns
the actual contraction on the installed universal processor input slots. -/
theorem eventually_installed_contraction (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → Macro Q Γ m g) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r w a d link e : ℕ) (S : SiteData R r reg k w a)
      (fit : Fits P lib r w a R link n e) (hr : 0 < r)
      (geo : Geometry r n pc w S.block.val S.burst.val S.limit.val e),
      w+1 ≤ n → 2+e+Nat.clog 2 r ≤ n →
      TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ n → S.block.val ≤ n →
      (∀ j vs, vs.length ≤ S.burst.val → (lib j).bounded (n^25+1) (vs : List (Word w))) →
      ∀ (pin : Fin d → Bool) (ibase hbase starbase : Fin (R+1) → ℕ),
        let G := wiring P lib S d link n e fit
        let F := fun (ext : Exterior R r link → Bool) (u : Fin (R+1)) =>
          G.processorFields u pin ext (ibase u) (hbase u) (starbase u)
        ∀ own : ∀ ext u j, ((F ext u).row j).length ≤ 3*S.block.val,
          Diagonal.signedContraction G.slot pin = ∑ ext, ∏ u,
            let M := geo.setup hr P (S.publicWords u) (macros lib (n^25+1)) ⟨P.base.entry,S.registers u⟩
              (n^25) (F ext u).row (own ext u)
            nativeValue M.machine M.limit.val M.cap.val M.privateClock := by
  filter_upwards [eventually_installed_value P lib] with n value
  intro R r w a d link e S fit hr geo hw hd hL hH bounded pin ibase hbase starbase G F own
  rw [G.contraction_eq]
  apply Finset.sum_congr rfl
  intro ext _
  apply Finset.prod_congr rfl
  intro u _
  exact value R r w a d link e S fit hr geo hw hd hL hH bounded u pin ext (ibase u) (hbase u) (starbase u) (own ext u)

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.FiniteProcessorEndpointLive
section


/-! # End-to-end field endpoint replay on a live incoming frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamSite TeamSite.Endpoint
open TeamPrivateFragment TeamLocalClock TeamTapeHandoff

variable {w p r k a m g : ℕ} {Q Γ : Type} {F : Type*} [Field F] [Fintype F]

/-- An actual field-weighted loop replay on the just-decoded live bank gives an end-to-end
physical endpoint execution on the original incoming and outgoing streams. Its terminal
sign includes the outgoing frame test and its complete record-emission bank is exposed
to the sorter. -/
theorem live_block (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (weights : Returns Q Γ F m a) (acc accOut : F) (last : Bool) (fits : p ≤ 2^w) (pub : Fin k → Word w) (start z : TeamOpcode.State w p r)
    (H limit elapsed max block' left' elapsed' : Word w) (safe : elapsed ≤ limit)
    (suffix script rest stamp : List Bool) (base : Stacks (Endpoint.Port r k (m*g)))
    (ready : base ∘ startup =
      Startup.input pub H limit max ((Frame.live (packed w start.pc.val) start.reg elapsed).bits ++ suffix))
    (payload : base .payload = []) (steps : ℕ) (sg : Option Bool) (live : Option (Fin p))
    (final : Stacks (TeamSite.Port r k (m*g)))
    (run : StackRuns (replay (loopCode P lib weights)) steps
      ((.clock (some false) (.enter start.pc),Fintype.equivFin F acc), script)
      (installStacks TeamSite.Port.clock (base ∘ Endpoint.Port.site)
        (TeamLocalClock.bank pub start H (packed w (limit.val-elapsed.val)) elapsed max))
      ((.close sg live,Fintype.equivFin F accOut), rest) final)
    (finalClock : ∀ i, final (.clock i) = banks pub z.logged (chargeRegisters block' left' elapsed' 0) max stamp i) :
    ∃ t ≤ Startup.budget r w + 1 + steps + (7*r+40)*(w+1), ∃ out,
      StackRuns (replay (endpointCode P lib weights)) t ((.startup last (Startup.entry p r),Fintype.equivFin F acc),script) base
        ((finishLabel sg (valid (closeMode live) last z.reg elapsed' (base .outgoing)),Fintype.equivFin F accOut),rest) out ∧
      ∀ i, out (.site i) = final i := by
  let f := Frame.live (packed w start.pc.val) start.reg elapsed
  let decoded := Startup.decoded pub f H (packed w (limit.val-elapsed.val)) max suffix
  let mid := installStacks startup base decoded
  obtain ⟨t, ht, first⟩  := FieldProcessor.predecessor_run P lib weights acc last fits pub f H limit max suffix script base ready
  have hv : (packed w start.pc.val).val = start.pc.val := packed_val (lt_of_lt_of_le start.pc.isLt fits)
  have hl : TeamLocalClockPC.lookup p start.pc.val = .live start.pc := by
    simpa only [hv] using TeamLocalClockPC.lookup_packed start.pc fits
  simp only [f, Startup.result, Frame.elapsed, safe, ite_true, hl,
    afterStartup, Startup.remaining, hv, start.pc.isLt, and_self] at first
  have hmid := startup_site base pub start.pc (packed w start.pc.val) start.reg H
    (packed w (limit.val-elapsed.val)) elapsed max suffix
  have body := FieldProcessor.loop_segment P lib weights last run mid hmid
  let endBank := installStacks Endpoint.Port.site mid final
  have aux (i : Endpoint.Port r k (m*g)) (h : ∀ u, Endpoint.Port.site u ≠ i) : endBank i = mid i :=
    installStacks_outside mid final h
  have temp : endBank .tmp = [] := (aux _ (fun _ => by simp)).trans
    (installStacks_at startup_injective base decoded Startup.Port.tmp)
  have stream : endBank .outgoing = base .outgoing := (aux _ (fun _ => by simp)).trans
    (installStacks_outside base decoded (fun u => by cases u <;> simp [startup]))
  have empty : endBank .payload = [] := (aux _ (fun _ => by simp)).trans
    ((installStacks_outside base decoded (fun u => by cases u <;> simp [startup])).trans payload)
  have site (i : TeamSite.Port r k (m*g)) : endBank (.site i) = final i :=
    installStacks_at (fun _ _ h => Endpoint.Port.site.inj h) mid final i
  obtain ⟨time, hb, out, endRun, preserve⟩ := close_run P lib sg live last pub z.logged block' left'
    elapsed' max stamp rest endBank (fun i => (site (.clock i)).trans (finalClock i)) empty temp
  rw [stream] at endRun
  exact ⟨t+steps+time, by omega, out, (first.trans body).trans (close_lift P lib weights accOut endRun), fun i => (preserve i).trans (site i)⟩

end FieldProcessor

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamProcessorUniform
section


/-!
# One admissible exponent for every quantitative team-simulation condition

Fix the word power and all logarithmic degrees first. Choose a single positive
exponent for the real team count which simultaneously pays for the actual
interior wiring in little-o scale, the processor's whole measured computation,
and the requested logarithmic overhead allowance.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open TeamScales Wires Filter

private theorem eventually_port_ratio (D : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (hsmall : ξ < 3) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ reg c : ℕ, ∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, 0 < teams →
      (teams : ℝ) ≤ (2 : ℝ)^((n : ℝ)^ω) →
      let w := logWidth teams n^D
      c*innerWidth teams reg w (sortExponent (block ξ n)) (w+1) ≤ n := by
  obtain ⟨ω,hω,cap⟩ := eventually_sorting_links (D+2) hξ
  refine ⟨ω,hω,fun reg c => ?_⟩
  filter_upwards [cap (c*(2*reg+686)),eventually_ge_atTop 1] with n hc hn
  intro teams ht bound w
  have H : 0 < block ξ n := by
    apply Nat.le_floor
    simpa only [Nat.cast_one] using Real.one_le_rpow (by exact_mod_cast hn : 1 ≤ (n : ℝ))
      (show 0 ≤ 1-ξ/3 by linarith)
  exact (Nat.mul_le_mul_left c (innerWidth_bound ht hn H reg D)).trans
    (by simpa only [Nat.mul_assoc] using hc teams ht bound)

/-- Uniform quantitative installation at the full processor range of §§7.1–7.2.
The logarithmic allowance `γ` can be `Δ/100`. The arbitrary constant multiple
in the second conjunct expresses the physical per-site interior port count as
`o(n)` uniformly in the team size. The third conjunct constructs the actual
word/register/clock geometry and verifies the physical path clock. -/
theorem uniform_installation (D logDegree : ℕ) {α ξ γ : ℝ} (hα : α < 3)
    (hξ : 0 < ξ) (hsmall : ξ < 3/2) (horder : ξ ≤ α) (hγ : 0 < γ) :
    ∃ ω : ℝ, 0 < ω ∧
      (∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, 0 < teams → (teams : ℝ) ≤ (2 : ℝ)^((n : ℝ)^ω) →
        (logWidth teams n : ℝ)^logDegree ≤ (n : ℝ)^γ) ∧
      (∀ reg c : ℕ, ∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, 0 < teams → (teams : ℝ) ≤ (2 : ℝ)^((n : ℝ)^ω) →
        let w := logWidth teams n^(D+1)
        c*innerWidth teams reg w (sortExponent (block ξ n)) (w+1) ≤ n) ∧
      (∀ {pc reg k routines m g : ℕ} {Q Γ : Type} [Fintype Q]
        (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g),
        ∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, 0 < teams → (teams : ℝ) ≤ (2 : ℝ)^((n : ℝ)^ω) →
        ∀ other : ℕ, ∃ geo : SiteGeometry P lib α ξ teams n other (logWidth teams n^(D+1))
          (sortExponent (block ξ n)), geo.measured) := by
  obtain ⟨u,hu,logs⟩ := exists_polylog_budget logDegree hγ
  obtain ⟨v,hv,ports⟩ := eventually_port_ratio (D+1) hξ (by linarith)
  obtain ⟨z,hz,measured⟩ := eventually_measured_sites D hα hξ hsmall horder
  let ω := min u (min v z)
  refine ⟨ω,lt_min hu (lt_min hv hz),?_,?_,?_⟩
  · filter_upwards [logs,eventually_ge_atTop 1] with n cap hn
    intro teams ht bound
    exact cap teams ht (admissible_smaller hn (min_le_left ..) bound)
  · intro reg c
    filter_upwards [ports reg c,eventually_ge_atTop 1] with n cap hn
    intro teams ht bound
    exact cap teams ht (admissible_smaller hn ((min_le_right ..).trans (min_le_left ..)) bound)
  · intro pc reg k routines m g Q Γ inst P lib
    filter_upwards [measured P lib,eventually_ge_atTop 1] with n cap hn
    intro teams ht bound
    exact cap teams ht (admissible_smaller hn ((min_le_right ..).trans (min_le_right ..)) bound)

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.FiniteProcessorRegions
section


/-! # Neutral raw-input and final-sorting phases of the finite-field processor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape TeamSite TeamPrivateFragment
open FieldStack (AllNext allNext_rename)
variable {Q Γ : Type} {p r k a m g : ℕ} {F : Type*} [Field F] [Fintype F]

theorem allNext_map {K L S T : Type} (op : StackOp K S) (ports : K → L) (labels : S → T) (A : T → Prop) :
    AllNext A (op.rename ports labels) ↔ AllNext (A ∘ labels) op := by cases op <;> rfl

private def startupRegion {P : TeamOpcode.Program p r k a} : Processor.Label P Q m g → Prop
  | .block (.startup ..) => True
  | .block _ | .close .. | .sort .. | .reject => False
  | _ => True

private theorem startup_closed (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (q : Processor.Label P Q m g) (h : ¬ startupRegion q) :
    AllNext (fun z => ¬startupRegion z) (Processor.code P lib q) := by
  cases q with
  | block q =>
    cases q with
    | startup _ _ => exact (h trivial).elim
    | loop last q =>
      simp only [Processor.code,allNext_map]
      cases q <;> simp only [Endpoint.code] <;> first
        | exact allNext_rename _ _ _ _ (fun _ => id)
        | exact id
    | finish sg q =>
      simp only [Processor.code,allNext_map]
      cases q <;> simp only [Endpoint.code] <;> first
        | exact allNext_rename _ _ _ _ (fun _ => id)
        | (rename_i ok; cases ok <;> exact id)
    | done _ => exact id
    | invalid => trivial
  | close _ _ => apply allNext_rename; intro z; cases z <;> exact id
  | sort _ _ => exact allNext_rename _ _ _ _ (fun _ => id)
  | reject => trivial
  | _ => exact (h trivial).elim

/-- The raw-input prelude cannot visit a private call before reaching the
startup decoder. Its original concrete run has the very same accumulator. -/
theorem prelude_lift (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (weights : Returns Q Γ F m a) (acc : F) {last s out n}
    (h : StackRuns (Processor.code P lib) n Processor.start s (Processor.beginBlock last) out) (bits : List Bool) :
    StackRuns (replay (code P lib weights)) n ((Processor.start,Fintype.equivFin F acc),bits) s
      ((Processor.beginBlock last,Fintype.equivFin F acc),bits) out := by
  apply FieldStack.neutral_backward _ _ startupRegion acc _ (startup_closed P lib) (replay_segment h bits) trivial
  intro q hq
  cases q with
  | block q => cases q <;> first | rfl | exact hq.elim
  | _ => rfl

private def sortRegion {P : TeamOpcode.Program p r k a} : Processor.Label P Q m g → Prop
  | .block (.done _) | .close .. | .sort .. | .reject => True
  | _ => False

/-- Once the endpoint has returned, the complete physical record closure and both
sorting lanes keep their actual elapsed time, checks and field element. -/
theorem sorter_lift (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (weights : Returns Q Γ F m a) (acc : F) {sg s q out bits rest n}
    (h : StackRuns (replay (Processor.code P lib)) n (.block (.done sg),bits) s (q,rest) out) :
    StackRuns (replay (code P lib weights)) n ((.block (.done sg),Fintype.equivFin F acc),bits) s
      ((q,Fintype.equivFin F acc),rest) out := by
  apply FieldStack.neutral_forward _ _ sortRegion acc _ _ h trivial
  · intro z hz
    cases z with
    | block z => cases z <;> first | rfl | exact hz.elim
    | _ => rfl
  · intro z hz
    cases z with
    | block z => cases z <;> first | exact hz.elim | trivial
    | close _ _ => apply allNext_rename; intro b; cases b <;> trivial
    | sort _ _ => exact allNext_rename _ _ _ _ (fun _ => trivial)
    | reject => trivial
    | _ => exact hz.elim

/-- Install the field-weighted endpoint at the real frame and site ports, preserving
the field product through its physical ingress and egress. -/
theorem endpoint_replay (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a)
    {t q acc bits localBank q' acc' rest out}
    (h : StackRuns (replay (endpointCode P lib weights)) t ((q,acc),bits) localBank ((q',acc'),rest) out)
    (s : Stacks (TeamSite.Layout.Port r k (m*g))) (ready : s ∘ Processor.endpoint = localBank) :
    StackRuns (replay (code P lib weights)) t ((.block q,acc),bits) s ((.block q',acc'),rest)
      (installStacks Processor.endpoint s out) := by
  let label := fun z : FieldStack.ProductState (Endpoint.Label P Q m g) F => (Processor.Label.block z.1,z.2)
  have lift := TeamLink.replay_lift h (code P lib weights) Processor.endpoint Processor.endpoint_injective label s (by
    rintro ⟨z,i⟩ hz
    have eq : Processor.code P lib (.block z) = (Endpoint.code P lib z).rename Processor.endpoint .block := by
      cases z <;> first | rfl | simp [endpointCode,FieldStack.productCode,Endpoint.code,StackOp.returns] at hz
    have hf : factor lib weights (Processor.Label.block z) = endpointFactor lib weights z := by
      cases z with
      | loop _ z => cases z <;> rfl
      | _ => rfl
    simp only [label,code,endpointCode,FieldStack.productCode,hf,eq]
    cases Endpoint.code P lib z <;> rfl)
  rwa [installStacks_eq Processor.endpoint_injective s localBank (congrFun ready)] at lift

end FieldProcessor

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.FiniteProcessorAccepted
section


/-! # Field output after all checks of a successful real processor row

The exact signed row model already runs the final frame and physical sort tests.
Its deterministic suffix is recovered after the supplied weighted replay reaches
a retired block, and all of those remaining rows preserve the field accumulator.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape TeamSite TeamPrivateFragment
open FieldStack (AllNext allNext_rename)



variable {Q Γ : Type} {p r k a m g n d e w : ℕ} {F : Type*} [Field F] [Fintype F]

/-- After its live loop, a processor can only verify its frame and sorting fields. -/
def retired {P : TeamOpcode.Program p r k a} : Processor.Label P Q m g → Prop
  | .block (.finish ..) | .block (.done _) | .block .invalid | .close .. | .sort .. | .reject => True
  | _ => False

private theorem retired_closed (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (q : Processor.Label P Q m g) (h : retired q) : AllNext retired (Processor.code P lib q) := by
  cases q with
  | block q =>
    cases q with
    | finish sg q =>
      simp only [Processor.code,allNext_map]
      cases q <;> simp only [Endpoint.code] <;> first
        | exact allNext_rename _ _ _ _ (fun _ => trivial)
        | (rename_i ok; cases ok <;> trivial)
    | _ => first | exact h.elim | trivial
  | close _ _ => apply allNext_rename; intro z; cases z <;> trivial
  | sort _ _ => exact allNext_rename _ _ _ _ (fun _ => trivial)
  | reject => trivial
  | _ => exact h.elim

private theorem completion {K S : Type} [DecidableEq K] {C : StackCode K S}
    {k t q s mid b endQ out ok} (h : StackRuns C k q s mid b) (full : StackRuns C t q s endQ out)
    (halt : C endQ = .halt ok) : ∃ u, k+u=t ∧ StackRuns C u mid b endQ out := by
  induction h generalizing t with
  | nil => exact ⟨_,by simp,full⟩
  | cons step _ ih =>
    cases full with
    | nil => cases step <;> simp_all
    | cons step' next =>
      obtain ⟨rfl,rfl⟩ := TeamContraction.Replay.step_unique step step'
      obtain ⟨u,hu,run⟩ := ih next
      exact ⟨u,by omega,run⟩

/-- A passing signed row model and the actual weighted prefix to its retired block
give a complete accepting leaf of the full field validator. Its final scalar is
the accumulated field element times the original sorter sign. -/
theorem accepted_leaf (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a)
    (X : Processor.Row.Context P lib n d e w) (bits : List Bool) (sg : Option Bool) (pass : Prop)
    (clock : ℕ) (model : X.Model bits sg pass clock) (ok : pass) (hnz : sg.isSome = true)
    {k mid bank} (endAcc : F) (done : retired mid)
    (prefixRun : StackRuns (replay (code P lib weights)) k
      ((Processor.start,Fintype.equivFin F 1),bits) (StackCompiler.labeledInput Layout.input X.raw)
      ((mid,Fintype.equivFin F endAcc),[]) bank) :
    (bits, endAcc * (if sg.getD false then -1 else 1)) ∈ FieldReplay.leaves (code P lib weights)
      (FieldStack.productOutput (factor lib weights) terminal) clock (Processor.start,Fintype.equivFin F 1)
      (StackCompiler.labeledInput Layout.input X.raw) := by
  obtain ⟨t,ht,q,out,b,full,halt,accept,check,_⟩ := model
  obtain rfl := accept.mpr ⟨ok,hnz⟩
  obtain ⟨z,rfl,_⟩ := (check sg).mpr ⟨ok,rfl⟩
  have pre := FieldStack.replay_project (Processor.code P lib) (factor lib weights) prefixRun
  have termRow : replay (Processor.code P lib) (.sort sg (some z),[]) = .halt true := by simp [replay,halt]
  obtain ⟨u,he,tail⟩ := completion pre full termRow
  have ending := FieldStack.neutral_forward (Processor.code P lib) (factor lib weights) retired endAcc
    (fun q h => by cases q with
                   | block q => cases q <;> first | rfl | exact h.elim
                   | _ => rfl) (retired_closed P lib) tail done
  apply (FieldReplay.mem_leaves_iff ..).mpr
  refine ⟨_,he ▸ ht,_,_,prefixRun.trans ending,?_,?_⟩
  · simp [code,FieldStack.productCode,halt,StackOp.rename]
  · cases hs : sg.getD false <;> simp [FieldStack.productOutput,factor,terminal,Processor.negative,hs]

end FieldProcessor

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.FiniteProcessorRowValue
section


/-! # Field values of actual passing processor rows

A typed live row produces precisely its adaptive source field product after
frame and sorting verification. A propagated halted frame contributes one.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape BurstRAM RAMSerialization TeamSite TeamPrivateFragment TeamSiteEvents
open TeamTapeHandoff TeamLocalClock RAMTape.PublicExprMachine TeamSite.SupplyRun
open scoped BigOperators Classical

variable {Q Γ : Type} {p r k a m g n d e w : ℕ} {F : Type*} [Field F] [Fintype F]

omit [Fintype F] in
private theorem chunk_product (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : Fin a → Macro Q Γ m g)
    (weights : Returns Q Γ F m a) (fuel : ℕ) {s z : TeamOpcode.State w p r} {c fin : Window w} {es : List (TeamRAM.Event w)}
    (chunk : Chunk (P.fetch pub (macros lib fuel)) s c es z fin) :
    pathProduct P pub lib weights fuel s es =
      (TeamContraction.pathWeight es : F) * foldEvents P pub lib fuel (eventAdjustment lib weights fuel) s es := by
  induction chunk with
  | nil => simp [pathProduct,foldEvents,TeamContraction.pathWeight]
  | @cons s c e next es z fin act adv fits cap tail ih =>
    simp only [pathProduct,foldEvents,adv,TeamContraction.pathWeight,List.map_cons,List.prod_cons,Function.comp_apply,Int.cast_mul]
    rw [event_eq P pub lib weights fuel s next e adv]
    change foldEvents P pub lib fuel (eventWeight lib weights fuel) next es = _ at ih
    rw [ih]
    unfold TeamContraction.pathWeight
    ring

omit [Fintype F] in
private theorem signed_product (es : List (TeamRAM.Event w)) (nonzero : (chunkSign (some false) es).isSome = true) :
    (if (chunkSign (some false) es).getD false then -1 else 1 : F) = (TeamContraction.pathWeight es : F) := by
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp nonzero
  have eq := chunkSign_value (some false) es
  change (TeamPrivateCall.sign (chunkSign (some false) es)).value = 1 * TeamContraction.pathWeight es at eq
  rw [hb,one_mul] at eq
  rw [hb,← eq]
  cases b <;> simp [TeamPrivateCall.sign,TeamRAM.Sign.value]

/-- At a live input the real field processor's accepted leaf is the original
source field product. Every private and word-probe choice is exactly that row's
choice string. The bound is the signed processor's proved clock envelope. -/
theorem live_leaf (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a)
    (X : Processor.Row.Context P lib n d e w) (fuel : ℕ) (s z : TeamOpcode.State w p r) (elapsed : Word w)
    (frame : X.frame = .live (packed w s.pc.val) s.reg elapsed) (safe : elapsed ≤ X.limit)
    (es : List (TeamRAM.Event w)) (fin : Window w) (live : Option (Fin p))
    (chunk : Chunk (P.fetch X.pub (macros lib fuel)) s (X.window elapsed) es z fin) (closed : Closed P X.pub z fin live)
    (guard : X.guard (Finish.frame (Endpoint.closeMode live) z.reg fin.elapsed) = true) (sorted : X.sorted es)
    (nonzero : (chunkSign (some false) es).isSome = true) :
    (chunkBits es,pathProduct P X.pub lib weights fuel s es) ∈ FieldReplay.leaves (code P lib weights)
      (FieldStack.productOutput (factor lib weights) terminal) (X.cost (Processor.Row.nativeCost w m g fuel es) es)
      (Processor.start,Fintype.equivFin F 1) (StackCompiler.labeledInput Layout.input X.raw) := by
  let delta := foldEvents P X.pub lib fuel (eventAdjustment lib weights fuel) s es
  let sg := chunkSign (some false) es
  have sc := X.windowSafe elapsed safe
  obtain ⟨t,b,_,run,_,clock⟩ := close_complete P X.pub lib weights fuel chunk live closed (some false) 1 X.initial
    (X.loopBank s elapsed) [] sc (X.loopBank_clock ..) (X.loopBank_work ..) X.space
  rw [one_mul,List.append_nil] at run
  have fc : fin.cap = X.cap := (chunk.clock sc).2.2.2.2.2.2
  have view := X.startup
  rw [frame] at view
  obtain ⟨tt,_,out,ep,_⟩ := live_block P lib weights 1 delta X.last X.fits X.pub s z X.block X.limit
    elapsed X.cap fin.block fin.global fin.elapsed safe [] (chunkBits es) [] [] (X.base ∘ Processor.endpoint)
    (by simpa only [List.append_nil,Function.comp_assoc] using view) X.payload t sg live b run (fun i => by
      rw [← fc]; exact congrFun clock i)
  rw [X.guard_frame] at guard
  change Endpoint.valid (Endpoint.closeMode live) X.last z.reg fin.elapsed ((X.base ∘ Processor.endpoint) Endpoint.Port.outgoing) = true at guard
  rw [guard] at ep
  have full := (prelude_lift P lib weights 1 X.prelude (chunkBits es)).trans (endpoint_replay P lib weights ep X.base rfl)
  have model := X.live_model fuel s z elapsed frame safe es fin live chunk closed
  rw [X.guard_frame] at model
  have leaf := accepted_leaf P lib weights X (chunkBits es) sg _ _ model ⟨guard,sorted⟩ nonzero delta (by trivial) full
  have eq : delta * (if sg.getD false then -1 else 1) = pathProduct P X.pub lib weights fuel s es := by
    rw [signed_product es nonzero,chunk_product P X.pub lib weights fuel chunk]; exact mul_comm ..
  rwa [eq] at leaf

/-- The exact accepted leaf on a propagated halt has empty tape and unit field weight. -/
theorem halted_leaf (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a)
    (X : Processor.Row.Context P lib n d e w) (fuel : ℕ) (elapsed : Word w)
    (frame : X.frame = .accepted elapsed) (safe : elapsed ≤ X.limit) (guard : X.guard (.accepted elapsed) = true)
    (sorted : X.sorted []) :
    ([],(1:F)) ∈ FieldReplay.leaves (code P lib weights) (FieldStack.productOutput (factor lib weights) terminal)
      (X.cost (Processor.Row.nativeCost w m g fuel []) []) (Processor.start,Fintype.equivFin F 1) (StackCompiler.labeledInput Layout.input X.raw) := by
  have pre := prelude_lift P lib weights 1 X.prelude []
  have start := X.startup
  rw [frame] at start
  obtain ⟨_,_,ep⟩ := FieldProcessor.predecessor_run P lib weights 1 X.last X.fits X.pub (.accepted elapsed)
    X.block X.limit X.cap [] [] (X.base ∘ Processor.endpoint) (by simpa only [List.append_nil,Function.comp_assoc] using start)
  simp only [Startup.result,Frame.elapsed,safe,ite_true,Endpoint.afterStartup] at ep
  have full := pre.trans (endpoint_replay P lib weights ep X.base rfl)
  have cert : EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame [] (.accepted elapsed) := by
    rw [frame]; exact ⟨rfl,safe,rfl⟩
  have model := X.forward fuel [] (.accepted elapsed) cert
  have leaf := accepted_leaf P lib weights X [] (some false) _ _ model ⟨guard,sorted⟩ rfl 1 (by trivial) full
  simpa using leaf

end FieldProcessor

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.FiniteProcessorFrames
section


/-! # Joining adaptive field products at the actual handoff frames -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape BurstRAM TeamSite TeamSiteEvents TeamSiteConsistency TeamTapeHandoff
open RAMTape.PublicExprMachine TeamLocalClock
open scoped BigOperators Classical

variable {Q Γ : Type} {p r k a m g n d e w teams : ℕ} {F : Type*} [Field F] [Fintype F]

/-- Source field value of a processor block from its transmitted incoming state.
The halted branch reads no native events. -/
noncomputable def rowProduct (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : Fin a → Macro Q Γ m g)
    (weights : Returns Q Γ F m a) (fuel : ℕ) (f : Frame w r) (es : List (TeamRAM.Event w)) : F :=
  match f with
  | .accepted _ => 1
  | .live word regs _ => if h : word.val < p then pathProduct P pub lib weights fuel ⟨⟨word.val,h⟩,regs⟩ es else 0

omit [Fintype F] in
theorem rowProduct_live (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : Fin a → Macro Q Γ m g)
    (weights : Returns Q Γ F m a) (fuel : ℕ) (s : TeamOpcode.State w p r) (elapsed : Word w)
    (fits : p ≤ 2^w) (es : List (TeamRAM.Event w)) :
    rowProduct P pub lib weights fuel (.live (packed w s.pc.val) s.reg elapsed) es =
      pathProduct P pub lib weights fuel s es := by
  have he := packed_val (s.pc.isLt.trans_le fits)
  have hp : (packed w s.pc.val).val < p := by rw [he]; exact s.pc.isLt
  simp only [rowProduct,hp,dite_true]
  congr 1
  have eq : (⟨(packed w s.pc.val).val,hp⟩ : Fin p) = s.pc := Fin.ext he
  rw [eq]

/-- The physically checked leaf of any passing typed block, at its actual chosen
clock, is the adaptive field product from the received state. -/
theorem row_leaf (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a)
    (X : Processor.Row.Context P lib n d e w) (fuel clock : ℕ) (es : List (TeamRAM.Event w)) (out : Frame w r)
    (cert : EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out)
    (pass : X.guard out = true) (sorted : X.sorted es) (nonzero : (chunkSign (some false) es).isSome = true)
    (budget : X.cost (Processor.Row.nativeCost w m g fuel es) es ≤ clock) :
    (chunkBits es,rowProduct P X.pub lib weights fuel X.frame es) ∈ FieldReplay.leaves (code P lib weights)
      (FieldStack.productOutput (factor lib weights) terminal) clock (Processor.start,Fintype.equivFin F 1)
      (StackCompiler.labeledInput Layout.input X.raw) := by
  have here : (chunkBits es,rowProduct P X.pub lib weights fuel X.frame es) ∈ FieldReplay.leaves (code P lib weights)
      (FieldStack.productOutput (factor lib weights) terminal) (X.cost (Processor.Row.nativeCost w m g fuel es) es)
      (Processor.start,Fintype.equivFin F 1) (StackCompiler.labeledInput Layout.input X.raw) := by
    cases fr : X.frame with
    | accepted elapsed =>
      rw [fr] at cert
      obtain ⟨rfl,safe,rfl⟩ := cert
      exact halted_leaf P lib weights X fuel elapsed fr safe pass sorted
    | live word regs elapsed =>
      rw [fr] at cert
      obtain ⟨safe,pc,z,fin,rfl,ch,ending⟩ := cert
      let s : TeamOpcode.State w p r := ⟨pc,regs⟩
      rw [rowProduct_live P X.pub lib weights fuel s elapsed X.fits es]
      rcases ending with ⟨guard,rfl⟩ | ⟨guard,rfl⟩
      · exact live_leaf P lib weights X fuel s z elapsed fr safe es fin none ch
          (Or.inl ⟨rfl,congrArg Prod.fst guard⟩) pass sorted nonzero
      · exact live_leaf P lib weights X fuel s z elapsed fr safe es fin (some z.pc) ch
          (Or.inr ⟨rfl,congrArg Prod.fst guard⟩) pass sorted nonzero
  obtain ⟨t,ht,z,b,run,halt,val⟩ := (FieldReplay.mem_leaves_iff ..).mp here
  exact (FieldReplay.mem_leaves_iff ..).mpr ⟨t,ht.trans_le budget,z,b,run,halt,val⟩

omit [Fintype F] in
private theorem chunk_append (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : Fin a → Macro Q Γ m g)
    (weights : Returns Q Γ F m a) (fuel : ℕ) {s z : TeamOpcode.State w p r} {c fin : Window w} {es : List (TeamRAM.Event w)}
    (ch : Chunk (P.fetch pub (macros lib fuel)) s c es z fin) (suffix : List (TeamRAM.Event w)) :
    pathProduct P pub lib weights fuel s (es++suffix) =
      pathProduct P pub lib weights fuel s es * pathProduct P pub lib weights fuel z suffix := by
  induction ch with
  | nil => simp [pathProduct,foldEvents]
  | cons _ adv _ _ _ ih =>
    simpa only [List.cons_append,pathProduct,foldEvents,adv,mul_assoc] using congrArg (eventWeight lib weights fuel _ _ * ·) ih

private theorem accepted_tail {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w} {lib : TeamOpcode.Macros w a}
    {H limit cap elapsed : Word w} {rows : List (List (TeamRAM.Event w))} {frames : List (Frame w r)}
    (check : EndpointRows P pub lib H limit cap (.accepted elapsed) rows frames) : rows.flatten = [] := by
  induction rows generalizing frames with
  | nil => rfl
  | cons es rows ih =>
    cases frames with
    | nil => exact check.elim
    | cons f fs =>
      obtain ⟨⟨rfl,_,rfl⟩,rest⟩ := check
      exact ih rest

omit [Fintype F] in
/-- Across all true incoming frames, multiplying the local field products is the
field product of the complete chronological event list on the original registers. -/
theorem product_rows (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : Fin a → Macro Q Γ m g)
    (weights : Returns Q Γ F m a) (fuel : ℕ) (fits : p ≤ 2^w) (H limit cap : Word w)
    (start : TeamOpcode.State w p r) (blocks : Fin teams → List (TeamRAM.Event w)) (outs : Fin teams → Frame w r)
    (checked : EndpointRows P pub (macros lib fuel) H limit cap (initial (packed w start.pc.val) start.reg)
      (List.ofFn blocks) (List.ofFn outs)) :
    (∏ j : Fin teams, rowProduct P pub lib weights fuel (predecessor (initial (packed w start.pc.val) start.reg) outs j) (blocks j)) =
      pathProduct P pub lib weights fuel start (List.ofFn blocks).flatten := by
  have aux (N : ℕ) (first : Frame w r) (rows : Fin N → List (TeamRAM.Event w)) (fs ins : Fin N → Frame w r)
      (hd : ∀ j, j.val = 0 → ins j = first) (adj : ∀ i j, j.val = i.val+1 → ins j = fs i)
      (rowsOK : EndpointRows P pub (macros lib fuel) H limit cap first (List.ofFn rows) (List.ofFn fs))
      (firstFits : ∀ word regs elapsed, first = .live word regs elapsed → word.val < p) :
      (∏ j : Fin N, rowProduct P pub lib weights fuel (ins j) (rows j)) =
        rowProduct P pub lib weights fuel first (List.ofFn rows).flatten := by
    induction N generalizing first with
    | zero =>
      cases first with
      | accepted => simp [rowProduct]
      | live word regs elapsed => simp [rowProduct,firstFits word regs elapsed rfl,pathProduct,foldEvents]
    | succ N ih =>
      rw [List.ofFn_succ,List.ofFn_succ] at rowsOK
      obtain ⟨here,later⟩ := rowsOK
      have nextFits : ∀ word regs elapsed, fs 0 = .live word regs elapsed → word.val < p := by
        intro word regs elapsed outEq
        cases first with
        | accepted t =>
          have he := here.2.2
          rw [outEq] at he; contradiction
        | live word₀ regs₀ t =>
          obtain ⟨_,_,z,fin,_,_,he⟩ := here
          rcases he with ⟨_,h⟩ | ⟨_,h⟩
          · rw [outEq] at h; contradiction
          · rw [outEq] at h
            have eq := (Frame.live.inj h).1
            rw [eq,packed_val (z.pc.isLt.trans_le fits)]
            exact z.pc.isLt
      have sub := ih (fs 0) (fun j => rows j.succ) (fun j => fs j.succ) (fun j => ins j.succ)
        (fun j h => adj 0 j.succ (by simp [h])) (fun i j h => adj i.succ j.succ (by simp [h])) later nextFits
      rw [Fin.prod_univ_succ,hd 0 rfl,sub,List.ofFn_succ,List.flatten_cons]
      cases first with
      | accepted t =>
        obtain ⟨he,_,h⟩ := here
        simp [h,rowProduct]
      | live word regs elapsed =>
        obtain ⟨_,pc,z,fin,hword,ch,he⟩ := here
        rw [hword]
        let s : TeamOpcode.State w p r := ⟨pc,regs⟩
        rw [rowProduct_live P pub lib weights fuel s elapsed fits, rowProduct_live P pub lib weights fuel s elapsed fits,
          chunk_append P pub lib weights fuel ch]
        rcases he with ⟨_,h⟩ | ⟨_,h⟩
        · rw [h] at later ⊢
          simp [s,accepted_tail later,rowProduct,pathProduct,foldEvents]
        · rw [h,rowProduct_live P pub lib weights fuel z fin.elapsed fits]
  let first := initial (packed w start.pc.val) start.reg
  have frames := native_frame_checks first outs
  have hf : ∀ word regs elapsed, first = .live word regs elapsed → word.val < p := by
    intro word regs elapsed h
    have he := (Frame.live.inj h).1
    rw [← he,packed_val (start.pc.isLt.trans_le fits)]
    exact start.pc.isLt
  exact (aux teams first blocks outs (predecessor first outs) frames.initial frames.adjacent checked hf).trans
    (rowProduct_live P pub lib weights fuel start 0 fits _)

end FieldProcessor

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.FiniteProcessorTeamValue
section


/-! # Reindexing the actual field processor leaves by adaptive native RAM paths -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape UniversalMachine TeamSite TeamContraction TeamSiteConsistency TeamSiteEvents
open TeamSiteTraversal TeamTapeHandoff Filter
open scoped BigOperators Classical


variable {R teams t d link inner n p r k a e w m g : ℕ} {Q Γ : Type} [Fintype Q] {F : Type*} [Field F] [Fintype F]
variable (M : Setup teams w p r k a e) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a)
variable (G : Wiring R teams t d link inner n (Wires.Edge teams r w e (w+1)))
variable (pin : Fin d → Bool) (ext : Exterior R teams link → Bool) (u : Fin (R+1))

/-- Source-side field value of the initialized, charged RAM. The source state
reconstructs each routine identifier before applying its returned field element. -/
noncomputable def nativeSum (fuel : ℕ) : F :=
  letI := Fintype.ofFinite M.Paths
  ∑ z : M.Paths, pathProduct M.program M.pub lib weights fuel M.start z.val

/-- Actual field leaves for passing, nonzero-signed rows at this physical layout. -/
def RowValues (fuel : ℕ) : Prop :=
  ∀ int j f, Reads (Wires.edgeEquiv int).1 M.first j f → ∀ es out,
    EndpointRow M.program M.pub M.lib M.block M.limit M.cap f es out →
    Writes (Wires.edgeEquiv int).1 j out → sorted M.width M.sorter M.input int j f es →
    (chunkSign (some false) es).isSome = true →
    (chunkBits es,rowProduct M.program M.pub lib weights fuel f es) ∈
      FieldReplay.leaves (code M.program lib weights) (FieldStack.productOutput (factor lib weights) terminal)
        (n^36) (Processor.start,Fintype.equivFin F 1)
        (StackCompiler.labeledInput Layout.input (G.input pin ext int u j))

omit [Fintype Q] in
/-- The row values and the original physical/signed path dictionary identify each
entire team's field product with the actual finite-field RAM path sum. -/
theorem witnesses_sum (fuel : ℕ) (hlib : M.lib = macros lib fuel) (hclock : max 1 (fuel-1) ≤ M.privateClock)
    (dictionary : RowDictionary M G lib pin ext u) (values : RowValues M lib weights G pin ext u fuel) :
    (∑ s : SiteWitness G M.program lib pin ext u, ∏ j, leafValue M.program lib weights G pin ext s.1 u j (s.2 j)) =
      nativeSum M lib weights fuel := by
  let b := dictionary.bijection fuel hlib hclock
  let := Fintype.ofFinite M.Paths
  have sumNZ : nativeSum M lib weights fuel =
      ∑ z : NonzeroPath M.machine M.limit.val M.cap.val M.privateClock, pathProduct M.program M.pub lib weights fuel M.start z.val.val := by
    unfold nativeSum
    rw [← Fintype.sum_subtype_add_sum_subtype (fun z : M.Paths => pathWeight z.val ≠ 0)
      (fun z => pathProduct M.program M.pub lib weights fuel M.start z.val)]
    apply add_eq_left.mpr
    apply Finset.sum_eq_zero
    intro z _
    have zero : pathWeight z.val.val = 0 := not_ne_iff.mp z.property
    have loc := (TeamRAM.execute_spec z.val.property.1).1
    change TeamRAM.Local (M.program.fetch M.pub M.lib) M.start z.val.val at loc
    rw [hlib] at loc
    rw [pathProduct_eq _ _ _ _ _ _ _ loc,zero,Int.cast_zero,zero_mul]
  rw [sumNZ]
  apply Finset.sum_equiv b.nativeEquiv (by simp)
  intro s _
  let z := b.rawEquiv s
  have spelled := b.spells_equiv s
  let raw := z.val.val
  obtain ⟨rows,last,frames,owners⟩ := (M.endpointChecks_iff_fuel raw lib fuel hlib hclock).mpr z.val.property
  let ins := predecessor M.first raw.frames
  have site (j : Fin teams) : leafValue M.program lib weights G pin ext s.1 u j (s.2 j) =
      rowProduct M.program M.pub lib weights fuel (ins j) (raw.blocks j) := by
    have f := frame_conditions (Wires.edgeEquiv raw.links).1 M.first ins raw.frames frames last j
    have checked := (sorted_iff_global M.width M.sorter M.input raw.links raw.blocks j (ins j)
      (elapsed M rows j)).mpr (owners j)
    have good := (rawWeight_ne_zero_iff raw).mp z.property j
    have native := values raw.links j (ins j) f.1 (raw.blocks j) (raw.frames j) (rows j) f.2 checked good
    have linkEq : s.1 = raw.links := spelled.links
    have tapeEq : chunkBits (raw.blocks j) = (s.2 j).val.1 := spelled.bits j
    rw [← linkEq,tapeEq] at native
    let E := FieldStack.leafEquiv (Processor.code M.program lib) (factor lib weights) terminal Processor.negative (n^36)
      Processor.start (StackCompiler.labeledInput Layout.input (G.input pin ext s.1 u j)) 1
    exact FieldReplay.output_unique _ _ _ _ _ (s.2 j).val.1 (E (s.2 j)).property native
  have all := (endpointRows_iff_pointwise ..).mpr rows
  rw [hlib] at all
  exact (Finset.prod_congr rfl fun j _ => site j).trans (product_rows M.program M.pub lib weights fuel M.pcs
    M.block M.limit M.cap M.start raw.blocks raw.frames all)

variable {Edge : Type}

/-- The physical team sum is over the same finite set of signed-site witnesses,
with the field output supplied by each unique instrumented replay. -/
theorem eventually_witnesses (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a) :
    ∀ᶠ n : ℕ in atTop, ∀ (R teams t d link inner : ℕ) (Edge : Type) [Fintype Edge]
      (G : Wiring R teams t d link inner n Edge), G.program = programPrefix (machine P lib weights) → ∀ pin ext u,
      FieldTeam.fieldValue G F pin ext u = ∑ s : SiteWitness G P lib pin ext u, ∏ j, leafValue P lib weights G pin ext s.1 u j (s.2 j) := by
  filter_upwards [FieldTeam.eventually_replay_value Layout.input 36 (by decide) (by decide)
    (code P lib weights) (FieldStack.productOutput (factor lib weights) terminal) (Processor.start,Fintype.equivFin F 1)] with n hn
  intro R teams t d link inner Edge _ G h pin ext u
  rw [hn _ _ _ _ _ _ _ G h]
  refine Eq.trans ?_ (Fintype.sum_sigma' (fun (int : Edge → Bool) (xs : (j : Fin teams) → ↥(physicalLeaves G
    Layout.input (Processor.code P lib) Processor.negative Processor.start 36 pin ext int u j)) =>
      ∏ j, leafValue P lib weights G pin ext int u j (xs j))).symm
  apply Finset.sum_congr rfl
  intro int _
  let E := Equiv.piCongrRight (fun j : Fin teams => FieldStack.leafEquiv (Processor.code P lib) (factor lib weights)
    terminal Processor.negative (n^36) Processor.start (StackCompiler.labeledInput Layout.input (G.input pin ext int u j)) 1)
  exact (E.sum_comp (fun xs => ∏ j, (xs j).val.2)).symm

end FieldProcessor

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.FiniteProcessorInstallation
section


/-! # Field-valued team simulation on its genuine physical site geometry

The universal program in every site word is the actual field-instrumented
processor. Its raw prefix length also determines every literal, pin and memory
offset used by the concrete parser and handoff/sort network.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP BurstRAM RAMTape TeamSite TeamSiteEvents TeamContraction TeamSiteConsistency
open TeamContraction.ProcessorSlots TeamSiteTraversal TeamTapeHandoff Filter
open scoped BigOperators Classical

variable {pc reg k routines m g : ℕ} {Q Γ : Type} [Fintype Q] {F : Type*} [Field F] [Fintype F]

set_option maxHeartbeats 1000000 in
/-- For every bounded native routine and valid physical dimensions, the actual
field team sum equals its adaptive finite-field RAM execution on the initialized
header. The native private bound is n²⁵ transitions plus one halt check. -/
theorem eventually_installed (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → Macro Q Γ m g)
    (weights : Returns Q Γ F m routines) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r w a d link e : ℕ) (S : SiteData R r reg k w a)
      (fit : fitsWith (machine P lib weights) reg k r w a R link n e) (hr : 0 < r)
      (geo : Geometry r n pc w S.block.val S.burst.val S.limit.val e),
      w+1 ≤ n → 2+e+Nat.clog 2 r ≤ n →
      TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ n → S.block.val ≤ n →
      (∀ j vs, vs.length ≤ S.burst.val → (lib j).bounded (n^25+1) (vs : List (Word w))) →
      ∀ (u : Fin (R+1)) pin ext (ibase hbase starbase : ℕ),
        let G := wiringWith (machine P lib weights) P S d link n e fit
        let fields := G.processorFields u pin ext ibase hbase starbase
        ∀ own : ∀ j, (fields.row j).length ≤ 3*S.block.val,
          let M := geo.setup hr P (S.publicWords u) (macros lib (n^25+1)) ⟨P.base.entry,S.registers u⟩ (n^25) fields.row own
          FieldTeam.fieldValue G F pin ext u = nativeSum M lib weights (n^25+1) ∧
          SpellingBijection M G lib pin ext u ∧ CheckedDictionary M G lib pin u ext ∧ RowValues M lib weights G pin ext u (n^25+1) := by
  filter_upwards [Processor.Row.eventually_row_clock P lib, eventually_witnesses P lib weights, eventually_ge_atTop 1] with n rowClock readout hn
  intro R r w a d link e S fit hr geo hw hd hL hH bounded u pin ext ibase hbase starbase G fields own M
  let physical := machine P lib weights
  let fuel := n^25+1
  let stride := entryStride physical (w+1) n (prefixCapacity r k reg w n+1+a) R link
  have offset (j : Fin r) : j.val*stride = TeamTapeInputEmit.rowStart fields.row j := by
    apply Eq.trans _ (processor_rowStart fields j).symm
    apply congrArg (j.val * ·)
    let lit := entryLiteral physical (w+1) n (prefixCapacity r k reg w n+1+a)
    change 2*lit+R*link = (lit+((R+1)-1)*link)+lit
    rw [Nat.add_sub_cancel,Nat.two_mul]
    ac_rfl
  have lookup (int : Wires.Edge r reg w e (w+1) → Bool) (j : Fin r) (f : Frame w reg)
      (received : Reads (Wires.edgeEquiv int).1 M.first j f) :
      ∃ X : Processor.Row.Context P lib n (Nat.clog 2 r) e w,
        RowInstalled S u j int f (List.ofFn (G.word pin ext int u j)) (fields.row j) (j.val*stride) X ∧
        X.raw = G.input pin ext int u j ∧
        X.coversClock fuel (n^36) (fun es => X.cost (Processor.Row.nativeCost w m g fuel es) es) := by
    have incoming := (ingress_eq_iff (S.start P u) f int j).mpr received
    have room := row_input_size fields.row M.header j
    rw [← offset j] at room
    have space : 2*(fields.row j).length+2*S.block.val ≤ 4*2^e := by
      have h := own j
      have r := geo.rowCapacity
      omega
    obtain ⟨X,hX⟩ := siteRowContextWith physical P lib S d link n e fit (by have := geo.width; omega)
      geo.localSort (by omega) hw hL geo.sorter geo.pcs u j pin ext int ibase hbase starbase f incoming room space
    exact ⟨X,hX,hX.rawEq.trans (G.read_bits pin ext (fun _ => int) u j),rowClock X fuel (fields.row j).length
      (hX.blockEq ▸ hH) hd hX.dataWithin le_rfl hX.prefix_le⟩
  have dict : RowDictionary M G lib pin ext u := by
    intro int j f recv bits neg
    obtain ⟨X,hX,raw,clock⟩ := lookup int j f recv
    have bound (j : Fin routines) (vs : List (Word w)) (len : vs.length ≤ X.cap.val) : (lib j).bounded fuel vs := bounded j vs (hX.capEq ▸ len)
    have row := X.row_iff fuel (n^36) bound clock bits neg
    rw [raw] at row
    refine row.trans ?_
    unfold Processor.Row.Context.certified
    simp only [hX.pubEq,hX.blockEq,hX.limitEq,hX.capEq,hX.frameEq,hX.guard_iff,hX.sorted_iff fields.row rfl (offset j)]
    rfl
  have checked : CheckedDictionary M G lib pin u ext := by
    intro int j f recv bits sg
    obtain ⟨X,hX,raw,clock⟩ := lookup int j f recv
    have bound (j : Fin routines) (vs : List (Word w)) (len : vs.length ≤ X.cap.val) : (lib j).bounded fuel vs := bounded j vs (hX.capEq ▸ len)
    have row := X.checked_row_iff fuel (n^36) bound clock bits sg
    unfold Processor.Row.Context.checkedRun at row
    rw [raw] at row
    refine row.trans ?_
    unfold Processor.Row.Context.certified
    simp only [hX.pubEq,hX.blockEq,hX.limitEq,hX.capEq,hX.frameEq,hX.guard_iff,hX.sorted_iff fields.row rfl (offset j)]
    rfl
  have values : RowValues M lib weights G pin ext u fuel := by
    intro int j f recv es out cert write sort nonzero
    obtain ⟨X,hX,raw,clock⟩ := lookup int j f recv
    have pm : M.program = P := rfl
    have pubM : M.pub = S.publicWords u := rfl
    have libM : M.lib = macros lib fuel := rfl
    have hb : M.block = S.block := rfl
    have hl : M.limit = S.limit := rfl
    have hcap : M.cap = S.burst := rfl
    rw [pm,pubM,libM,hb,hl,hcap] at cert
    rw [pm,pubM]
    have hc : EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out := by
      simpa only [hX.pubEq,hX.blockEq,hX.limitEq,hX.capEq,hX.frameEq] using cert
    have run := row_leaf P lib weights X fuel (n^36) es out hc ((hX.guard_iff out).mpr write)
      ((hX.sorted_iff fields.row rfl (offset j) es).mpr sort) nonzero (clock es out hc)
    simpa only [raw,hX.pubEq,hX.frameEq] using run
  have limit : max 1 (fuel-1) ≤ M.privateClock := by
    change max 1 (n^25+1-1) ≤ n^25
    have := Nat.pow_pos (by omega : 0 < n) (n := 25)
    omega
  refine ⟨?_,dict.bijection fuel rfl limit,checked,values⟩
  have sum := witnesses_sum M lib weights G pin ext u fuel rfl limit dict values
  have hm : M.program = P := rfl
  rw [hm] at sum
  have evaluated := readout R r _ d link _ (Wires.Edge r reg w e (w+1)) G rfl pin ext u
  refine evaluated.trans (Eq.trans ?_ sum)
  apply Finset.sum_congr
  · ext s; simp only [Finset.mem_univ]
  · intro s _; rfl

/-- For every bounded native routine and valid physical dimensions, the actual
field team sum equals its adaptive finite-field RAM execution on the initialized
header. The native private bound is n²⁵ transitions plus one halt check. -/
theorem eventually_installed_value (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → Macro Q Γ m g)
    (weights : Returns Q Γ F m routines) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r w a d link e : ℕ) (S : SiteData R r reg k w a)
      (fit : fitsWith (machine P lib weights) reg k r w a R link n e) (hr : 0 < r)
      (geo : Geometry r n pc w S.block.val S.burst.val S.limit.val e),
      w+1 ≤ n → 2+e+Nat.clog 2 r ≤ n →
      TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ n → S.block.val ≤ n →
      (∀ j vs, vs.length ≤ S.burst.val → (lib j).bounded (n^25+1) (vs : List (Word w))) →
      ∀ (u : Fin (R+1)) pin ext (ibase hbase starbase : ℕ),
        let G := wiringWith (machine P lib weights) P S d link n e fit
        let fields := G.processorFields u pin ext ibase hbase starbase
        ∀ own : ∀ j, (fields.row j).length ≤ 3*S.block.val,
          let M := geo.setup hr P (S.publicWords u) (macros lib (n^25+1)) ⟨P.base.entry,S.registers u⟩ (n^25) fields.row own
          FieldTeam.fieldValue G F pin ext u = nativeSum M lib weights (n^25+1) := by
  filter_upwards [eventually_installed P lib weights] with n h
  intro R r w a d link e S fit hr geo hw hd hL hH bounded u pin ext ib hb sb G fields own M
  exact (h R r w a d link e S fit hr geo hw hd hL hH bounded u pin ext ib hb sb own).1

end FieldProcessor

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0326
section


-- SOURCE OAI.Computability.BorderVNP.RoutingISAFiniteScalarBatch
section
/-! # Chronological finite-field scalar calls after the owned cell validators

The fixed stage reloads the prepared compact task table, obtains each actual
tail width by its global call-row number, and executes one field routine.
Its sole successful chronology includes all ordinary packing stores and one
field-returning burst per owned cell, with no new choices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FiniteScalarBatch

open VPVNP.BurstRAM CellDispatch Finset

/-- Reload the concrete frame and task-directory operands after the signed validators. -/
def setup : Code := .block [readFrame 40 62 63 30,readFrame 41 62 63 89,readFrame 42 62 63 90,
  readFrame 50 62 63 14,readFrame 51 62 63 92,.constant 52 7,.binary .add 51 51 52,.load 51 51,
  .constant 52 3,.constant 43 0,.constant 44 7,.constant 47 1]

/-- Fixed scalar suffix entry with one loop iteration per owned typed task. -/
def code : Code := .seq setup (.whileLt 43 42 body)

/-- The scalar suffix writes only packed count words into the existing cell scratch arenas. -/
def written {w : ℕ} (m : Memory w) (rows : ℕ → Row) : ℕ → Memory w
  | 0 => m
  | i+1 => (rows i).image (written m rows i)

/-- Recognize a native private call, including a call on a zero-length interval. -/
def isBurst {w : ℕ} (e : TeamRAM.Event w) : Bool := match e.action with
  | .burst .. => true
  | .ordinary .. => false

/-- Every private call in the scalar suffix, in instruction order. -/
def bursts {w : ℕ} (es : List (TeamRAM.Event w)) := es.filter isBurst

/-- The one genuine scalar return at the indicated owned cell. -/
def Row.event (r : Row) (w : ℕ) := FiniteScalarCall.event r.task.cell.scratchBase (r.words w)

theorem noBursts {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c s m es t mt} (run : Runs pub mac c s m es t mt) (h : c.deterministic=true) : bursts es=[] := by
  apply List.filter_eq_nil_iff.mpr
  intro e he
  obtain ⟨p,action⟩ := FiniteDiagonal.ordinary_of_deterministic run h e he
  simp [isBurst,action]

private theorem rowBursts {w : ℕ} (r : Row) : bursts [r.event w,tick w] = [r.event w] := rfl

private theorem setup_run {w table count calls tails : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (frame : (pub 0).val+92 < 2^w)
    (width : (m ((pub 0).val+30)).val=w) (tableWord : (m ((pub 0).val+89)).val=table)
    (len : (m ((pub 0).val+90)).val=count) (callWord : (m ((pub 0).val+14)).val=calls)
    (control : (m ((pub 0).val+92)).val+7 < 2^w) (tailWord : (m ((m ((pub 0).val+92)).val+7)).val=tails) :
    ∃ es t, Runs pub mac setup s m es t m ∧ traceCost es ≤ setup.slots ∧ Ready table count calls tails 0 t := by
  have safe : setup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide:=true}) [setup,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,readings]
    have nz : w ≠ 0 := by rintro rfl; simp at frame
    omega
  obtain ⟨es,t,r,c,hr⟩ := setup.runReadOnly pub mac m s safe
  refine ⟨_,t,r,c,?_⟩
  change (readings t 40=w ∧ readings t 41=table ∧ readings t 42=count ∧ readings t 43=0 ∧
    readings t 44=7 ∧ readings t 47=1) ∧ readings t 50=calls ∧ readings t 51=tails ∧ readings t 52=3
  rw [hr]
  simp (config := {decide:=true}) [setup,readFrame,Code.block,Code.evalNat,addressOp,readings,width,tableWord,len,callWord,tailWord]

theorem loop {w table count calls tails : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (m : Memory w) (rows : ℕ → Row) (hw : 0 < w) (space : table+7*count ≤ 2^w)
    (source : ∀ i < count, Stored (rows i) (written m rows i) table calls tails i)
    (fit : ∀ i < count, Fits (rows i) w tails)
    (scalar : ∀ i < count, ∀ bs, mac 1 ((rows i).words w) bs = if bs.isEmpty then some .plus else none)
    (i : ℕ) (hi : i ≤ count) (s : Bank w) (ready : Ready table count calls tails i s) :
    ∃ es t, Runs pub mac (.whileLt 43 42 body) s (written m rows i) es t (written m rows count) ∧
      traceCost es ≤ (∑ j ∈ Ico i count, ((rows j).cost w+1))+1 ∧
      bursts es = (List.range' i (count-i)).map (fun j => (rows j).event w) ∧
      (∀ e ∈ es, e.choices=[] ∧ e.sign=.plus) ∧
      ∀ fs v mv, Runs pub mac (.whileLt 43 42 body) s (written m rows i) fs v mv →
        fs=es ∧ v=t ∧ mv=written m rows count := by
  have hindex := ready.1.2.2.2.1
  have hcount := ready.1.2.2.1
  by_cases endRow : i=count
  · rw [endRow]
    have guard : ¬ s 43 < s 42 := show ¬ (s 43).val < (s 42).val by omega
    refine ⟨[tick w],s,.whileDone guard,?_,?_,?_,fun _ _ _ r => while_last r guard⟩
    · change 1 ≤ _; omega
    · simp [bursts,isBurst,tick]
    · simp [tick]
  · have lt : i<count := by omega
    have guard : s 43 < s 42 := show (s 43).val < (s 42).val by omega
    obtain ⟨pre,u,v,ordinary,first,cost,next,unique⟩ := body_run (pub:=pub) (mac:=mac) (rows i) s
      (written m rows i) hw ready (source i lt) (fit i lt) lt space (scalar i lt)
    let one := pre++[(rows i).event w,tick w]
    change Runs pub mac body s (written m rows i) one v (written m rows (i+1)) at first
    obtain ⟨ys,t,rest,cy,byes,clean,only⟩ := loop pub mac m rows hw space source fit scalar (i+1) lt v next
    refine ⟨_,t,.whileStep guard first rest,?_,?_,?_,?_⟩
    · change 1+traceCost (one++ys) ≤ _
      rw [show traceCost (one++ys) = traceCost one+traceCost ys from VPVNP.RAMBuckets.cost_append ..,sum_eq_sum_Ico_succ_bot lt]
      change traceCost one ≤ (rows i).cost w at cost
      omega
    · have bp := noBursts ordinary (by decide)
      have br := rowBursts (w:=w) (rows i)
      have hr : count-i = (count-(i+1))+1 := by omega
      simp only [bursts] at bp br byes ⊢
      have firstFalse : isBurst (tick w) = false := rfl
      simp only [List.filter_cons,firstFalse,Bool.false_eq_true,ite_false,one,List.filter_append,bp,br,byes,List.nil_append,hr,
        List.range'_succ,List.map_cons,List.singleton_append]
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨rfl,rfl⟩
      · rcases List.mem_append.mp he with h | h
        · rcases List.mem_append.mp h with h | h
          · exact ordinary.unsigned_events (by decide) _ h
          · rcases List.mem_cons.mp h with rfl | h
            · exact ⟨rfl,rfl⟩
            · obtain rfl := List.mem_singleton.mp h; exact ⟨rfl,rfl⟩
        · exact clean _ h
    · intro fs b mb r
      obtain ⟨gs,a,ma,zs,rfl,step,ending⟩ := while_next r guard
      obtain ⟨rfl,rfl,rfl⟩ := unique _ _ _ step
      obtain ⟨rfl,rfl,rfl⟩ := only _ _ _ ending
      exact ⟨rfl,rfl,rfl⟩
termination_by count-i

/-- The actual native suffix has one returning chronology. The private calls are
exactly the ordered fixed-macro events on the bit-major reports, with no further
private guesses and with total RAM charge linear in the true supplied tail sizes. -/
theorem run {w table count calls tails : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (rows : ℕ → Row) (frame : (pub 0).val+92 < 2^w)
    (width : (m ((pub 0).val+30)).val=w) (tableWord : (m ((pub 0).val+89)).val=table)
    (len : (m ((pub 0).val+90)).val=count) (callWord : (m ((pub 0).val+14)).val=calls)
    (control : (m ((pub 0).val+92)).val+7 < 2^w) (tailWord : (m ((m ((pub 0).val+92)).val+7)).val=tails)
    (space : table+7*count ≤ 2^w)
    (source : ∀ i < count, Stored (rows i) (written m rows i) table calls tails i)
    (fit : ∀ i < count, Fits (rows i) w tails)
    (scalar : ∀ i < count, ∀ bs, mac 1 ((rows i).words w) bs = if bs.isEmpty then some .plus else none) :
    ∃ es t, Runs pub mac code s m es t (written m rows count) ∧
      traceCost es ≤ setup.slots+(∑ j ∈ Finset.range count, ((rows j).cost w+1))+1 ∧
      bursts es = (List.range count).map (fun j => (rows j).event w) ∧
      (∀ e ∈ es, e.choices=[] ∧ e.sign=.plus) ∧
      ∀ fs v mv, Runs pub mac code s m fs v mv → fs=es ∧ v=t ∧ mv=written m rows count := by
  obtain ⟨gs,u,init,cs,ready⟩ := setup_run pub mac s m frame width tableWord len callWord control tailWord
  have hw : 0 < w := by cases w with
    | zero => simp at frame
    | succ w => exact Nat.zero_lt_succ w
  obtain ⟨ys,t,rest,cy,bs,cl,only⟩ := loop pub mac m rows hw space source fit scalar 0 (Nat.zero_le _) u ready
  refine ⟨_,t,init.seq rest,?_,?_,?_,?_⟩
  · rw [show traceCost (gs++ys)=traceCost gs+traceCost ys from VPVNP.RAMBuckets.cost_append ..]
    rw [Nat.Ico_zero_eq_range] at cy
    omega
  · have zero := noBursts init (by decide)
    change bursts (gs++ys) = _
    rw [show bursts (gs++ys) = bursts gs++bursts ys from List.filter_append ..,zero,List.nil_append,bs]
    simp [List.range_eq_range']
  · exact fun e he => (List.mem_append.mp he).elim (init.unsigned_events (by decide) e) (cl e)
  · intro fs v mv r
    obtain ⟨zs,a,ma,ss,rfl,first,ending⟩ := Runs.seq_iff.mp r
    obtain ⟨rfl,rfl,rfl⟩ := init.unique_of_deterministic (by decide) first
    obtain ⟨rfl,rfl,rfl⟩ := only _ _ _ ending
    exact ⟨rfl,rfl,rfl⟩

end RoutingISA.FiniteScalarBatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAFiniteScalarPhysical
section
/-! # The native scalar suffix with the actual finite-field routine installed

The ordinal for each scalar is fixed in the finite control. A cell supplies
only its bit-major digit bank, as physically addressed in the task table.
All extracted private events and their finite-field outputs agree with
the original cell subtotals.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FiniteScalarBatch

open VPVNP.BurstRAM TeamSite FiniteScalarRounds FiniteScalarLibrary

/-- On a well-formed finite-field row the fixed library at slot one has only the
empty successful choice string. Its unique native return is the row's field multiplier. -/
theorem Row.scalar {Q : Type} {m d w fuel : ℕ} (F : Type*) [Field F] [Fintype F]
    (lib : Fin 8 → TeamSite.Macro Q (Option Bool) m AlphabetWidth) (old : FieldProcessor.Returns Q (Option Bool) F m 8)
    (r : Row) (c : Index F → Fin d → Bool) (hw : 0 < w) (claims : r.claims=stream F c)
    (clock : 2*d*Fintype.card F < fuel) :
    (∀ bs, TeamSiteEvents.macros (combine F lib) fuel 1 (r.words w) bs =
      if bs.isEmpty then some .plus else none) ∧
    FieldProcessor.returned (combine F lib 1) (returns F lib old 1) fuel (r.event w) =
      some (∏ i, (Fintype.equivFin F).symm i ^ FieldPowers.digits (List.ofFn (c i))) := by
  constructor
  · intro bs
    rw [Row.words,claims]
    exact macro_one F lib c hw fuel clock bs
  · have oldWords : (r.event w).old=CompactFrame.pack w (stream F c) := congrArg (CompactFrame.pack w) claims
    rw [scalar_return F lib old c hw (r.event w) fuel oldWords clock]
    rfl

/-- The checked digit suffix is physically present whenever the real task's external
bank is the supplied-port prefix followed by that digit bank. -/
theorem Row.source {w : ℕ} (r : Row) (m : Memory w) (bank : r.task.cell.external = r.supplied ++ r.claims)
    (actual : CompactWrite.Source m r.task.cell.externalBase r.task.cell.external) :
    CompactWrite.Source m r.src r.claims := by
  rw [bank] at actual
  intro i hi
  have h := actual (r.supplied.length+i) (by simp;omega)
  simpa only [Row.src,Nat.add_assoc,List.getElem_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left] using h

/-- Every private event of the true scalar-stage chronology receives its original
field product. Retaining the event itself also distinguishes a zero field return
from a failing count validation at the preceding signed cell. -/
theorem field_run {Q : Type} {w m table count calls tails fuel : ℕ} (F : Type*) [Field F] [Fintype F]
    (lib : Fin 8 → TeamSite.Macro Q (Option Bool) m AlphabetWidth) (old : FieldProcessor.Returns Q (Option Bool) F m 8)
    (pub : Arg → Word w) (s : Bank w) (mem : Memory w) (rows : ℕ → Row)
    (d : ℕ → ℕ) (claim : (i : ℕ) → Index F → Fin (d i) → Bool)
    (frame : (pub 0).val+92 < 2^w) (width : (mem ((pub 0).val+30)).val=w)
    (tableWord : (mem ((pub 0).val+89)).val=table) (len : (mem ((pub 0).val+90)).val=count)
    (callWord : (mem ((pub 0).val+14)).val=calls) (control : (mem ((pub 0).val+92)).val+7 < 2^w)
    (tailWord : (mem ((mem ((pub 0).val+92)).val+7)).val=tails) (space : table+7*count ≤ 2^w)
    (source : ∀ i < count, Stored (rows i) (written mem rows i) table calls tails i)
    (fit : ∀ i < count, Fits (rows i) w tails)
    (streamAt : ∀ i < count, (rows i).claims=stream F (claim i))
    (clock : ∀ i < count, 2*d i*Fintype.card F < fuel) :
    let mac := TeamSiteEvents.macros (combine F lib) fuel
    ∃ es t, Runs pub mac code s mem es t (written mem rows count) ∧
      traceCost es ≤ setup.slots+(∑ j ∈ Finset.range count, ((rows j).cost w+1))+1 ∧
      bursts es = (List.range count).map (fun j => (rows j).event w) ∧
      (bursts es).map (FieldProcessor.returned (combine F lib 1) (returns F lib old 1) fuel) =
        (List.range count).map (fun j => some (∏ i, (Fintype.equivFin F).symm i ^
          FieldPowers.digits (List.ofFn (claim j i)))) ∧
      (∀ e ∈ es, e.choices=[] ∧ e.sign=.plus) ∧
      ∀ gs v mu, Runs pub mac code s mem gs v mu → gs=es ∧ v=t ∧ mu=written mem rows count := by
  intro mac
  have hw : 0 < w := by cases w with
    | zero => simp at frame
    | succ w => exact Nat.zero_lt_succ w
  have h (i : ℕ) (hi : i < count) := (rows i).scalar F lib old (claim i) hw (streamAt i hi) (clock i hi)
  obtain ⟨es,t,r,cost,events,clean,unique⟩ := run pub mac s mem rows frame width tableWord len callWord
    control tailWord space source fit (fun i hi => (h i hi).1)
  refine ⟨es,t,r,cost,events,?_,clean,unique⟩
  rw [events,List.map_map]
  exact List.map_congr_left (fun i hi => (h i (List.mem_range.mp hi)).2)

end RoutingISA.FiniteScalarBatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteWideBootScale
section
/-! # Uniform cost and literal space for the finite-field boot

All 81 extended-frame fields are stored after the physical startup prefix
and before the geometry stripe. The team-size exponent precedes the fixed
program and constant word-growth bound. The same estimates cover the full
interval from one processor to the stretched-exponential batch bound.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteBoot

open GeometryAdvice RoutingISA TeamContraction VPVNP Filter

/-- Start of the independent bootstrap advice after the program, ordinary
public arguments, handoff fields, and the older one-bit advice slot. -/
def offset (p : UniversalMachine.Program) (args regs r W n : ℕ) :=
  entryLiteral p (W+1) n (ProcessorSlots.prefixCapacity r args regs W n+1)

/-- The actual proven native boot bound at the 81-word finite-field frame. -/
def bootTicks (W : ℕ) := setup.slots + (81*W)*(copyStripeBit.slots+1)+1 +
  (ExtendedFrame.setup.slots+8*81*(W+1)+8)

private theorem ticks_bound (W : ℕ) (hW : 0 < W) : bootTicks W ≤ 4096*W := by
  have h₁ : setup.slots ≤ 100 := by decide
  have h₂ : ExtendedFrame.setup.slots ≤ 100 := by decide
  have h₃ : copyStripeBit.slots+1 = 10 := by decide
  unfold bootTicks
  rw [h₃]
  omega

/-- For every sufficiently large length, every positive batch up to the
chosen upper bound fits both the real processor prefix and the entire
multi-bit boot stripe in the first quarter of the literal. -/
theorem eventually_fits (E : ℕ) {α : ℝ} (hα : (95/100:ℝ) < 1-α/3) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ B : ℝ, 0 ≤ B → ∀ (p : UniversalMachine.Program) (args regs : ℕ),
      ∀ᶠ n : ℕ in atTop, ∀ r W : ℕ, 1 ≤ r → (r:ℝ) ≤ 2^((n:ℝ)^ω) → 1 ≤ W →
      (W:ℝ) ≤ B*(TeamScales.logWidth r n:ℝ)^E →
      bootTicks W ≤ r*TeamScales.width n (95/100:ℝ) ∧
      offset p args regs r W n + width (81*W) r < TeamScales.literal α n/4 := by
  obtain ⟨ω,hω,all⟩ := GeometryAdviceRate.eventually_fits 0 E hα
  refine ⟨ω,hω,fun B hB p args regs => ?_⟩
  filter_upwards [all 4096 B (by norm_num) hB p (args+81) regs,eventually_ge_atTop 1] with n hn npos
  intro r W hr hbatch hW hword
  have hnreal : (1:ℝ) ≤ n := by exact_mod_cast npos
  have hrreal : (1:ℝ) ≤ r := by exact_mod_cast hr
  have cost : ((0+4096+0*1:ℕ):ℝ) ≤ 4096*r*(n:ℝ)^(93/100:ℝ)*(TeamScales.logWidth r n:ℝ)^0 := by
    simp only [pow_zero,mul_one]
    norm_num
    have one := Real.one_le_rpow hnreal (by norm_num : (0:ℝ) ≤ 93/100)
    nlinarith [mul_le_mul hrreal one (by norm_num : (0:ℝ) ≤ 1) (by positivity : (0:ℝ) ≤ r)]
  have h := hn r 0 0 4096 0 1 W hr hbatch le_rfl (by simp) cost hword
  have charge := h.1
  have room := h.2.1
  have packet : GeometryAdviceRate.packetWords 0 4096 0 1 ≥ 4096 := by decide
  have tw := ticks_bound W hW
  have bits := Nat.mul_le_mul_right W packet
  have stripe : width (81*W) r ≤ 81*W := width_le (by omega) hr (Nat.le_mul_of_pos_left _ hr)
  have hoff : offset p args regs r W n + 81*W =
      entryLiteral p (W+1) n (ProcessorSlots.prefixCapacity r (args+81) regs W n+1) := by
    unfold offset entryLiteral ProcessorSlots.prefixCapacity
    ring
  exact ⟨tw.trans (bits.trans ((Nat.le_add_left ..).trans charge)),(Nat.add_le_add_left stripe _).trans_lt (hoff ▸ room)⟩

end FiniteBoot

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteLiteral
section
/-! # The free literal field at a field-valued processor

The literal address uses the encoded size of the program that actually runs.
After that program, the public decoder, role and handoff fields, and the first
advice bit, every following free position reads exactly its assigned bit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM UniversalMachine TeamTapeHandoff RoutingISA.Pins

variable {pc reg k routines R r w a d : ℕ}

/-- Absolute offset of the first free bit, using the actual field-program length. -/
abbrev freeStartWith (physical : Program) (r k reg w n : ℕ) :=
  FiniteBoot.offset physical k reg r w n

/-- The free literal follows the distributed reference bit of this same physical program. -/
theorem freeStartWith_eq_adviceOffsetWith_succ (physical : Program) (r k reg w n : ℕ) :
    freeStartWith physical r k reg w n = adviceOffsetWith physical r k reg w n + 1 := by
  simp only [freeStartWith,FiniteBoot.offset,adviceOffsetWith,entryLiteral,Nat.add_assoc]

/-- The whole free suffix on the true literal, in its original order. -/
theorem literal_splitWith (physical : Program) (P : TeamOpcode.Program pc reg k routines)
    (S : SiteData R r reg k w a) (link n e : ℕ)
    (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1)) (j : Fin r)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ) :
    let G := wiringWith physical P S d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    ∃ pref : List Bool, pref.length = freeStartWith physical r k reg w n ∧ F.literal j = pref ++ List.ofFn (S.free u j) := by
  intro G F
  let stride := entryStride physical (w+1) n (prefixCapacity r k reg w n+1+a) R link
  let interior := Wires.innerWidth r reg w e (w+1)
  let control := sitePrefix (S.publicWords u) S.block S.limit S.burst (S.start P u) j e n
  let first := programPrefix physical ++ TeamTapeInput.parameters (TeamTapeInput.digits n stride)
    (TeamTapeInput.digits n interior) ++ TeamTapeInput.Entry.setupBits (w+1) n (j.val*stride) (2^e)
  let cap := prefixCapacity r k reg w n
  refine ⟨first ++ control ++ List.replicate (cap-control.length) false ++ [S.advice u j],?_,?_⟩
  · have hc : control.length ≤ cap := sitePrefix_length_le ..
    simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil,first,
      TeamTapeInput.length_parameters,length_setupBits,freeStartWith,FiniteBoot.offset,entryLiteral]
    dsimp only [cap] at *
    unfold cutWidth
    omega
  · change programPrefix physical ++ List.ofFn (cutTail n stride interior
      (entryTail (w+1) n (j.val*stride) (2^e) (S.siteBits P n e u j))) = _
    rw [ofFn_cutTail,ofFn_entryTail,SiteData.siteBits,ofFn_payloadBits]
    simp only [first,control,cap,payload,List.append_assoc]

/-- Read a supplied free bit on the same raw input that reaches the field
accumulator and its native row checker. -/
theorem literal_free_getWith (physical : Program) (P : TeamOpcode.Program pc reg k routines)
    (S : SiteData R r reg k w a) (link n e : ℕ)
    (fit : fitsWith physical reg k r w a R link n e)
    (u : Fin (R+1)) (j : Fin r) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (ibase hbase starbase : ℕ) (z : Fin a) :
    let G := wiringWith physical P S d link n e fit
    ((G.processorFields u pin ext ibase hbase starbase).literal j)[freeStartWith physical r k reg w n+z.val]? =
      some (S.free u j z) := by
  intro G
  obtain ⟨pref,hl,eq⟩ := literal_splitWith physical P S link n e fit u j pin ext ibase hbase starbase
  rw [eq,←hl,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  simp

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteProcessorScale
section
/-! # Finite-field team simulation uniformly over all admissible team sizes

The admissible team exponent precedes the program and field. Each fixed
field processor has a common length threshold for all team counts, exterior
wiring, advice, private input pins and physical interior assignments.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP BurstRAM UniversalMachine TeamContraction TeamContraction.ProcessorSlots TeamSite
open TeamSiteConsistency TeamSiteEvents TeamTapeHandoff TeamScales Filter
open scoped BigOperators Classical


/-- Number of freely supplied literal bits after the actual field program and its
physical register and handoff metadata. -/
noncomputable def freeWidth (physical : Program) (α : ℝ) (args regs teams w n : ℕ) :=
  literal α n - freeStartWith physical teams args regs w n

theorem start_le (physical : Program) (args regs teams w n : ℕ) (hr : 0 < teams)
    (hn : 0 < n) (wide : logWidth teams n ≤ w) :
    freeStartWith physical teams args regs w n ≤ ((programPrefix physical).length+args+regs+48)*w := by
  obtain ⟨hL,hnlog,htlog⟩ := log_dominates hr hn
  have h₁ : Nat.clog 2 (n+1) ≤ w := hnlog.trans wide
  have h₂ : Nat.clog 2 teams ≤ w := htlog.trans wide
  have hw : 1 ≤ w := hL.trans wide
  let len := (programPrefix physical).length
  have hp : len ≤ len*w := Nat.le_mul_of_pos_right _ hw
  unfold freeStartWith FiniteBoot.offset entryLiteral cutWidth setupWidth prefixCapacity
  change len + (4*Nat.clog 2 (n+1)+2 + ((2*(w+1)+1+(2*Nat.clog 2 (n+1)+1))+
    ((args+8)*w+2+(1+(regs+2)*w)+(2*Nat.clog 2 (n+1)+1)+2*(2*Nat.clog 2 teams+1)+1+1))) ≤ (len+args+regs+48)*w
  nlinarith

/-- The charged word geometry, exact length and free suffix of the true field literal. -/
structure Scale (physical : Program) (pc regs args : ℕ) (α ξ : ℝ) (teams n other w e : ℕ) : Prop where
  /-- Real RAM, sorter and chronological cutoff. -/
  baseline : Geometry teams n pc w (block ξ n) (width n (1/2)) (ticks ξ teams n) e
  /-- Decodability of virtual owners and layers. -/
  dimensions : 2+e+Nat.clog 2 teams ≤ n
  /-- Space for the widened memory records. -/
  widened : w+1 ≤ n
  /-- Size of the actual sorter-message slice. -/
  comparators : TeamTapeInputRoute.comparisonSize (Nat.clog 2 teams) e (w+1) ≤ n
  /-- At least half the literal remains available after the true field prefix. -/
  reserved : 2*freeStartWith physical teams args regs w n ≤ literal α n
  /-- Length of the true field literal. -/
  literalSize : entryLiteral physical (w+1) n (prefixCapacity teams args regs w n+1+freeWidth physical α args regs teams w n) = literal α n
  /-- Per-site input capacity. -/
  localInput : 2*literal α n+other*link ξ (other+1) n ≤ 3*block ξ n
  /-- The true word strides and the prescribed shared interior edges fit. -/
  fits : fitsWith physical regs args teams w (freeWidth physical α args regs teams w n) other (link ξ (other+1) n) n e

variable {pc reg k a m g teams n other w e : ℕ} {Q Γ : Type} [Fintype Q] {F : Type*} [Field F] [Fintype F] {α ξ : ℝ}
variable (P : TeamOpcode.Program pc reg k a) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a)

/-- Replace the fixed finite processor description while retaining the same RAM and
sorter geometry. The new description and its complete startup header fit the literal. -/
theorem Scale.of_reserved (physical : Program) (geo : SiteGeometry P lib α ξ teams n other w e)
    (reserved : 2*freeStartWith physical teams k reg w n ≤ literal α n) :
    Scale physical pc reg k α ξ teams n other w e := by
  let free := freeWidth physical α k reg teams w n
  have litEq : entryLiteral physical (w+1) n (prefixCapacity teams k reg w n+1+free) = literal α n := by
    unfold freeWidth freeStartWith FiniteBoot.offset entryLiteral at *
    dsimp only [free,freeWidth,freeStartWith,FiniteBoot.offset,entryLiteral]
    omega
  have fit := geo.fits
  unfold Fits at fit
  rw [geo.stride] at fit
  refine ⟨geo.baseline,geo.dimensions,geo.widened,geo.comparators,reserved,litEq,geo.localInput,?_⟩
  unfold fitsWith entryStride
  rw [litEq]
  exact fit

variable (geo : Scale (machine P lib weights) pc reg k α ξ teams n other w e)

/-- Install arbitrary data after the true field processor's fixed prefix. -/
noncomputable def Scale.data (publicWords : Fin (other+1) → Fin k → Word w)
    (registers : Fin (other+1) → Fin reg → Word w) (advice : Fin (other+1) → Fin teams → Bool)
    (free : Fin (other+1) → Fin teams → Fin (freeWidth (machine P lib weights) α k reg teams w n) → Bool) :
    SiteData other teams reg k w (freeWidth (machine P lib weights) α k reg teams w n) :=
  ⟨publicWords,⟨block ξ n,geo.baseline.blockWord⟩,⟨ticks ξ teams n,geo.baseline.tickWord⟩,
    ⟨width n (1/2),geo.baseline.capWord⟩,registers,advice,free⟩

/-- All legal fields of the exact fixed-width site geometry admit the field-valued
native execution and its physical path correspondence, with arbitrary constants. -/
def AtScale (hr : 0 < teams) : Prop :=
  ∀ (pub : Fin (other+1) → Fin k → Word w) (regs : Fin (other+1) → Fin reg → Word w)
    (advice : Fin (other+1) → Fin teams → Bool)
    (free : Fin (other+1) → Fin teams → Fin (freeWidth (machine P lib weights) α k reg teams w n) → Bool),
    (∀ j vs, vs.length ≤ width n (1/2) → (lib j).bounded (n^25+1) (vs : List (Word w))) →
    ∀ {d : ℕ} (u : Fin (other+1)) (pin : Fin d → Bool) (ext : Exterior other teams (link ξ (other+1) n) → Bool)
      (ib hb sb : ℕ),
      let S := Scale.data P lib weights geo pub regs advice free
      let G := wiringWith (machine P lib weights) P S d (link ξ (other+1) n) n e geo.fits
      let rows := (G.processorFields u pin ext ib hb sb).row
      ∃ own : ∀ j, (rows j).length ≤ 3*S.block.val,
        let M := geo.baseline.setup hr P (S.publicWords u) (macros lib (n^25+1)) ⟨P.base.entry,S.registers u⟩ (n^25) rows own
        FieldTeam.fieldValue G F pin ext u = nativeSum M lib weights (n^25+1) ∧
          SpellingBijection M G lib pin ext u ∧ CheckedDictionary M G lib pin u ext ∧ RowValues M lib weights G pin ext u (n^25+1)

set_option maxHeartbeats 1000000 in
/-- Finite-field form of the team simulation of Lemma 7.1. The team-size exponent
is chosen before the finite field, RAM, private routines and all field return values.
The interior-bit budget is sublinear uniformly over these positive team sizes. -/
theorem lemma7_1 (D logDegree : ℕ) {α ξ γ : ℝ} (hα : α < 3) (hξ : 0 < ξ)
    (hsmall : ξ < 3/2) (horder : ξ ≤ α) (hγ : 0 < γ) :
    ∃ ω : ℝ, 0 < ω ∧
      (∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, 0 < teams → (teams:ℝ) ≤ (2:ℝ)^((n:ℝ)^ω) →
        (logWidth teams n:ℝ)^logDegree ≤ (n:ℝ)^γ) ∧
      (∀ reg c : ℕ, ∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, 0 < teams → (teams:ℝ) ≤ (2:ℝ)^((n:ℝ)^ω) →
        let w := logWidth teams n^(D+1)
        c*Wires.innerWidth teams reg w (Wires.sortExponent (block ξ n)) (w+1) ≤ n) ∧
      (∀ {pc reg k a m g : ℕ} {Q Γ : Type} [Fintype Q] {F : Type*} [Field F] [Fintype F]
        (P : TeamOpcode.Program pc reg k a) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a),
        ∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, ∀ hr : 0 < teams, (teams:ℝ) ≤ (2:ℝ)^((n:ℝ)^ω) →
        ∀ other : ℕ, ∃ geo : Scale (machine P lib weights) pc reg k α ξ teams n other (logWidth teams n^(D+1))
          (Wires.sortExponent (block ξ n)), AtScale P lib weights geo hr) := by
  obtain ⟨v,hv,logs,ports,sites⟩ := uniform_installation D logDegree hα hξ hsmall horder hγ
  obtain ⟨u,hu,cap⟩ := exists_common_exponent (D+1) hα hξ
  refine ⟨min u v,lt_min hu hv,?_,?_,?_⟩
  · filter_upwards [logs,eventually_ge_atTop 1] with n h hn
    exact fun r hr hh => h r hr (admissible_smaller hn (min_le_right ..) hh)
  · intro reg c
    filter_upwards [ports reg c,eventually_ge_atTop 1] with n h hn
    exact fun r hr hh => h r hr (admissible_smaller hn (min_le_right ..) hh)
  · intro pc reg k a m g Q Γ _ F _ _ P lib weights
    let physical := machine P lib weights
    let C := 2*((programPrefix physical).length+k+reg+48)
    filter_upwards [sites P lib,cap C,eventually_installed P lib weights,eventually_ge_atTop 1] with n atSite room installed hn
    intro teams hr batch other
    let W := logWidth teams n^(D+1)
    let E := Wires.sortExponent (block ξ n)
    obtain ⟨orig,_⟩ := atSite teams hr (admissible_smaller hn (min_le_right ..) batch) other
    have budget := (room teams hr (admissible_smaller hn (min_le_left ..) batch)).1
    have hL := (log_dominates hr hn).1
    have hwide : logWidth teams n ≤ W := by simpa only [pow_one] using Nat.pow_le_pow_right hL (show 1 ≤ D+1 by omega)
    have hpre := Nat.mul_le_mul_left 2 (start_le physical k reg teams W n hr hn hwide)
    have hreserved : 2*freeStartWith physical teams k reg W n ≤ literal α n := hpre.trans (by rwa [← Nat.mul_assoc])
    let geo := Scale.of_reserved P lib physical orig hreserved
    refine ⟨geo,?_⟩
    intro pub regs advice free bounded d team pin ext ib hb sb S G rows
    have own (j : Fin teams) : (rows j).length ≤ 3*S.block.val := by
      have size := (G.processorFields team pin ext ib hb sb).row_length j
      let lit := entryLiteral physical (W+1) n (prefixCapacity teams k reg W n+1+freeWidth physical α k reg teams W n)
      change (rows j).length = lit+((other+1)-1)*link ξ (other+1) n+lit at size
      have he : lit = literal α n := geo.literalSize
      rw [size,he,Nat.add_sub_cancel]
      exact (show literal α n+other*link ξ (other+1) n+literal α n = 2*literal α n+other*link ξ (other+1) n by ring) ▸ geo.localInput
    refine ⟨own,?_⟩
    have hH : block ξ n ≤ n := by have h1 := geo.baseline.rowCapacity; have h2 := geo.baseline.localSort; omega
    exact installed other teams W _ d _ E S geo.fits hr geo.baseline geo.widened geo.dimensions geo.comparators hH
      bounded team pin ext ib hb sb own

end FieldProcessor

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionJointProgram
section
/-! # Joint advice for the actual selected field or signed processor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM UniversalMachine RoutingISA RoutingISA.Pins


variable {pc reg k routines R r w a d link n e : ℕ}
variable (physical : Program) (P : TeamOpcode.Program pc reg k routines) (S : SiteData R r reg k w a)
variable (D : Packing.Directory.Layout) (pack : Fin (R+1) → ReferencePacket w d)
variable (boot geom : GeometryAdvice.Stripe) (bootBits geomBits : Fin (R+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)
variable (fit : fitsWith physical reg k r w a R link n e)
variable (u : Fin (R+1)) (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ib hb sb : ℕ)

local notation "start" => freeStartWith physical r k reg w n
local notation "sites" => S.joint D start pack boot geom bootBits geomBits strings
local notation "wired" => wiringWith physical P sites d link n e fit
local notation "fields" => Wiring.processorFields (wired) u pin ext ib hb sb

/-- The real field-valued, or signed, processor with its own program prefix obtains
the same canonical joint image. Its physical prefix length is computed from that program. -/
theorem joint_image_with (room : JointRoom D start a boot geom) :
    JointImage D start a boot geom (bootBits u) (geomBits u) strings u.val (fields) := by
  refine ⟨room, fun j {addr} lo hi => ?_⟩
  have len := room.literal
  let z : Fin a := ⟨addr-start,by omega⟩
  have off : start+z.val = addr := by dsimp only [z]; omega
  have bit := literal_free_getWith physical P sites link n e fit u j pin ext ib hb sb z
  change ((fields).literal j)[start+z.val]? = some (D.literalBit (fun _ =>
    jointHead boot geom (bootBits u) (geomBits u)) strings u.val j.val (start+z.val)) at bit
  rwa [off] at bit

/-- A field processor's private-data directory reads the same literal that contains
the actual weighted program and its signed/field-specific startup parameters. -/
theorem joint_literal_with (room : JointRoom D start a boot geom) (j : Fin r) :
    (fields).literal j = List.ofFn (fun i : Fin D.literal => D.literalBit (wired).literalHead strings u j i) := by
  obtain ⟨pref,len,eq⟩ := literal_splitWith physical P sites link n e fit u j pin ext ib hb sb
  have lf : ((fields).literal j).length = D.literal :=
    (congrArg List.length eq).trans (by rw [List.length_append,List.length_ofFn,len,room.literal])
  apply literalRow_eq (wired) D u j pin ext ib hb sb strings (fields) rfl lf
  intro i hi
  have bs := room.bootStart
  have be := room.bootEnd
  have ge := room.geomEnd
  have im := joint_image_with physical P S D pack boot geom bootBits geomBits strings fit u pin ext ib hb sb room
  exact (im.free j (by omega : start ≤ i.val) i.isLt).trans
    (congrArg some (literalBit_tail D _ _ _ _ _ _ hi))

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionJointGeometry
section
/-! # Fitting the joint signed processor, wide geometry and private half-tail -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM TeamScales Filter Packing
open GeometryAdviceRate (stripeWidth packetWords)

/-- The large batch reads the small scalar packet from the single designated bit in
each processor. It needs no second wide boot stripe. -/
def emptyBoot (offset : ℕ) : GeometryAdvice.Stripe := ⟨offset,0,0,0⟩

/-- The shared geometry occupies at most one eighth of the literal starting at one
quarter. The dense pointer is independent of the bit positions in the input. -/
def geometryStripe (literal bits r dense words : ℕ) : GeometryAdvice.Stripe :=
  ⟨literal/4,stripeWidth bits r,dense,words⟩

/-- The source and destination capacities hold together for the actual physical
program, all its native interior slots, the serialized geometry and every private
site description. A single choice of the growth exponent works for arbitrary fixed
description and runtime constants. -/
theorem eventually_joint_geometry (E D : ℕ) {α τ ξ : ℝ}
    (ha : 0 < α) (hsmall : α < 1/1000) (ht : 0 < τ) (hts : τ < α/100) (hx : 0 < ξ) (hxa : ξ ≤ α) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ (A B : ℝ), 0 ≤ A → 0 ≤ B →
      ∀ {pc reg k routines m g : ℕ} {Q Γ : Type} [Fintype Q]
        (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g),
      ∀ᶠ n : ℕ in atTop, ∀ (r other K V dB original gates u o b dense : ℕ)
        (L : Packing.Directory.Layout),
        1 ≤ r → (r:ℝ) ≤ 2^((n:ℝ)^ω) → 1 ≤ b → gates ≤ 4*original →
        ((original+u+o*b:ℕ):ℝ) ≤ A*r*(n:ℝ)^(93/100:ℝ)*(logWidth r n:ℝ)^D →
        ((V*dB:ℕ):ℝ) ≤ B*volume τ r n*(logWidth r n:ℝ)^D →
        (dB:ℝ) ≤ B*(logWidth r n:ℝ)^D → L.literal = literal α n →
        let W := logWidth r n^(E+1)
        let start := freeStart P lib r W n
        let words := packetWords gates u o b
        let bits := words*W
        let stripe := geometryStripe L.literal bits r dense words
        SiteGeometry P lib α ξ r n other W (Wires.sortExponent (block ξ n)) ∧
          JointRoom L start (siteFree P lib α r W n) (emptyBoot start) stripe ∧
          bits ≤ r*stripe.width ∧ GeometryAdviceRate.ticks gates u o b W + bits ≤ r*width n (95/100:ℝ) ∧
          dB ≤ L.literal/2 ∧ K^epochs τ n*V*dB ≤ teams α τ K n*r*(L.literal/2) := by
  obtain ⟨ωs,hs,site⟩ := eventually_siteGeometry E (by linarith : α < 3) hx (by linarith) hxa
  obtain ⟨ωg,hg,geom⟩ := GeometryAdviceRate.eventually_fits D (E+1) (by linarith : (95/100:ℝ) < 1-α/3)
  obtain ⟨ωt,ht',tails⟩ := eventually_private_directory_fits ha hsmall ht hts D
  obtain ⟨ωd,hd,desc⟩ := exists_polylog_budget D (by norm_num : (0:ℝ) < 1/2)
  let ω := min (min ωs ωg) (min ωt ωd)
  refine ⟨ω, lt_min (lt_min hs hg) (lt_min ht' hd), fun A B hA hB pc reg k routines m g Q Γ _ P lib => ?_⟩
  have grow := eventually_le_rounded_width (by linarith : (1/2:ℝ) < 1-α/3) (by linarith : 0 < 1-α/3)
    (by norm_num : (0:ℝ) < 1/2) B
  filter_upwards [site P lib,geom A 1 hA (by norm_num) (TeamSite.Processor.machine P lib) k reg,
    tails B hB,desc,grow,eventually_ge_atTop 1] with n ns ng nt nd nc hn
  intro r other K V dB original gates u o b dense L hr up hb hgate size data single lit W start words bits stripe
  have bound {z : ℝ} (hz : ω ≤ z) := admissible_smaller hn hz up
  have hw : (W:ℝ) ≤ 1*(logWidth r n:ℝ)^(E+1) := by dsimp [W]; norm_cast; omega
  have s := ns r hr (bound ((min_le_left ..).trans (min_le_left ..))) other
  obtain ⟨time,head,cap,_,ends⟩ := ng r original gates u o b W hr (bound ((min_le_left ..).trans (min_le_right ..)))
    hb hgate size hw
  have priv := nt r K V dB hr (bound ((min_le_right ..).trans (min_le_left ..))) data
  have hdB := single.trans ((mul_le_mul_of_nonneg_left
    (nd r hr (bound ((min_le_right ..).trans (min_le_right ..)))) hB).trans nc)
  have twice : 2*dB ≤ L.literal := by
    rw [lit]
    change 2*dB ≤ width n (1-α/3)
    exact_mod_cast (show 2*(dB:ℝ) ≤ (width n (1-α/3):ℝ) by linarith)
  have hstart : start < L.literal/4 := lit ▸ ((freeStart_eq P lib n).trans_lt head)
  have last : stripe.offset+stripe.width ≤ L.literal-L.literal/2 := by
    dsimp [stripe,geometryStripe,bits,words]; rwa [lit]
  refine ⟨s,⟨?_,le_rfl,?_,last⟩,cap,time,by omega,lit ▸ priv⟩
  · change start+(literal α n-start) = L.literal
    rw [← lit]; omega
  · change start+0 ≤ L.literal/4
    omega

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalScheduleMachineBudget
section
/-! # A common admissible batch exponent for the private packet and finite field processor

The packet word and transition allowances refer to the physical packed burst
and the generated sparse validator. The team installation uses the exact
register, argument and routine counts of the fixed diagonal machine. The
batch exponent is chosen before the field, processor code and private returns.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales TeamContraction TeamSite VPVNP BurstRAM
open RoutingISA CellSparse CellMacro CellMacro.Generator
universe u

/-- The manuscript's packed-word and native step allowances for each actual compact
packet at this length and batch count, with the separate physical translation clock. -/
def PacketBudgetAt (A B j n r : ℕ) : Prop :=
  ∀ M E w p t : ℕ, M ≤ width n (1/5) → E ≤ width n (1/4) → 0 < w → w ≤ n →
    ∀ (D : Directory) (ext : List Bool), ext.length ≤ E →
    D.StaticBounds A M → D.CompactFields p (4*(M+E+1)^3) →
    D.records.length ≤ 4*(M+E+1)^3 → D.reportedCounts.length ≤ 4*(M+E+1)^3 →
    Packet.storedMass D ≤ A*(M+1)^2 → (∀ v ∈ Packet.words D p, v.size ≤ B*(logWidth r n+1)^j) →
    t ≤ B*(M+E+1)^96*(logWidth r n+1)^j →
    (CompactFrame.pack w (Packet.input D p ext)).length ≤ width n (1/2) ∧
    let s := D.program p
    let ops := (CompactMachine.withExternal ext s).expand []
    2*(3*((CompactFrame.pack w (Packet.input D p ext)).length*w)+
      CompactPacket.generationCost 8 (Packet.bits D p) ext s t+(2*(stream ops).length+1)+budget ops) ≤ n^25

/-- The actual finite-field installation and path/weight correspondence, at every exterior
team count, on the physical word and Batcher-sort geometry for this diagonal schedule. -/
def FieldBudgetAt (α τ : ℝ) (E : ℕ) {pc m g : ℕ} {Q Γ : Type} [Fintype Q]
    {F : Type u} [Field F] [Fintype F] (P : TeamOpcode.Program pc 64 32 8)
    (lib : Fin 8 → Macro Q Γ m g) (weights : FieldProcessor.Returns Q Γ F m 8) (n r : ℕ) : Prop :=
  ∀ hr : 0 < r, ∀ other : ℕ,
    ∃ geo : FieldProcessor.Scale (FieldProcessor.machine P lib weights) pc 64 32 α (τ/5) r n other
      ((logWidth r n)^(E+1)) (Wires.sortExponent (block (τ/5) n)),
      FieldProcessor.AtScale P lib weights geo hr

/-- A single admissible batch exponent simultaneously bounds the validator, word-width
logarithms, interior port count, and the actual installations over all finite fields. -/
structure MachineBudget (α τ : ℝ) (E d A B j : ℕ) (ω : ℝ) : Prop where
  packet : AdmissibleRange ω (PacketBudgetAt A B j)
  log : AdmissibleRange ω (fun n r => (logWidth r n : ℝ)^d ≤ (n : ℝ)^(τ/2000))
  ports : ∀ c : ℕ, AdmissibleRange ω (fun n r =>
    let w := (logWidth r n)^(E+1)
    c*Wires.innerWidth r 64 w (Wires.sortExponent (block (τ/5) n)) (w+1) ≤ n)
  field : ∀ {pc m g : ℕ} {Q Γ : Type} [Fintype Q] {F : Type u} [Field F] [Fintype F]
    (P : TeamOpcode.Program pc 64 32 8) (lib : Fin 8 → Macro Q Γ m g)
    (weights : FieldProcessor.Returns Q Γ F m 8), AdmissibleRange ω (FieldBudgetAt α τ E P lib weights)

/-- Any smaller batch exponent preserves the same four uniform machine guarantees. -/
theorem MachineBudget.shrink {α τ u' v : ℝ} {E d A B j : ℕ} (h : MachineBudget.{u} α τ E d A B j v)
    (huv : u' ≤ v) : MachineBudget.{u} α τ E d A B j u' where
  packet := h.packet.shrink huv
  log := h.log.shrink huv
  ports c := (h.ports c).shrink huv
  field P lib weights := (h.field P lib weights).shrink huv

/-- Choose a common strictly positive exponent before fixing a field, processor,
private library, or return weights. Thresholds for their installations may depend on
these subsequently fixed data. -/
theorem exists_machineBudget {α τ : ℝ} (hα : 0 < α) (ha : α < 1/1000) (hτ : 0 < τ)
    (ht : τ < α/100) (E d A B j : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ MachineBudget.{u} α τ E d A B j ω := by
  obtain ⟨v,hv,packet⟩ := CompactPacket.eventually_global_clock A B j
  obtain ⟨w,hw,log,ports,field⟩ := FieldProcessor.lemma7_1.{u} E d (α := α) (ξ := τ/5) (γ := τ/2000)
    (by linarith only [ha]) (by positivity) (by linarith only [ha,ht])
    (by linarith only [hα,ht]) (by positivity)
  have packet' : AdmissibleRange v (PacketBudgetAt A B j) := by
    filter_upwards [packet] with n atPacket
    intro r hr room M E' w' p t hm he hpos hlen
    exact atPacket r M E' w' p t hr room hm he hpos hlen
  refine ⟨min v w,lt_min hv hw,packet'.shrink (min_le_left ..),?_,?_,?_⟩
  · exact (show AdmissibleRange w (fun n r => (logWidth r n : ℝ)^d ≤ (n : ℝ)^(τ/2000)) from log).shrink
      (min_le_right ..)
  · intro c
    exact (show AdmissibleRange w _ from ports 64 c).shrink (min_le_right ..)
  · intro pc m g Q Γ instQ F instF fintypeF P lib weights
    apply AdmissibleRange.shrink (v := w) _ (min_le_right ..)
    filter_upwards [field P lib weights] with n atField
    intro r hr room positive other
    exact atField r positive room other

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalScheduleGeometry
section
/-! # Geometry, packet stream and tail estimates on the same processor range -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales TeamContraction TeamContraction.ProcessorSlots VPVNP.BurstRAM
open GeometryAdviceRate (packetWords)

variable {pc m g : ℕ} {Q Γ : Type} [Fintype Q]

/-- Physical geometry and stream for the 64-register, 32-argument evaluator. -/
def jointGeometryAt (P : TeamOpcode.Program pc 64 32 8) (lib : Fin 8 → TeamSite.Macro Q Γ m g)
    (E d copies : ℕ) (α τ A B : ℝ) (n r : ℕ) : Prop :=
  ∀ V dB original gates u o b dense : ℕ, ∀ L : Packing.Directory.Layout,
    1 ≤ b → gates ≤ 4*original →
    ((original+u+o*b:ℕ):ℝ) ≤ A*r*(n:ℝ)^(93/100:ℝ)*(logWidth r n:ℝ)^d →
    ((V*dB:ℕ):ℝ) ≤ B*volume τ r n*(logWidth r n:ℝ)^d →
    (dB:ℝ) ≤ B*(logWidth r n:ℝ)^d → L.literal = literal α n →
    let W := logWidth r n^(E+1)
    let R := teams α τ copies n
    let start := freeStart P lib r W n
    let words := packetWords gates u o b
    let bits := words*W
    let stripe := geometryStripe L.literal bits r dense words
    SiteGeometry P lib α (τ/5) r n (R-1) W (Wires.sortExponent (block (τ/5) n)) ∧
      JointRoom L start (siteFree P lib α r W n) (emptyBoot start) stripe ∧
      bits ≤ r*stripe.width ∧ GeometryAdviceRate.ticks gates u o b W + bits ≤ r*width n (95/100:ℝ) ∧
      dB ≤ L.literal/2 ∧ copies^epochs τ n*V*dB ≤ R*r*(L.literal/2)

/-- Uniformity in fixed program and library, with both chosen ahead of the input length. -/
def GeometryBudget (E d copies : ℕ) (α τ ω : ℝ) : Prop :=
  ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
    ∀ {pc m g : ℕ} {Q Γ : Type} [Fintype Q]
      (P : TeamOpcode.Program pc 64 32 8) (lib : Fin 8 → TeamSite.Macro Q Γ m g),
      AdmissibleRange ω (jointGeometryAt P lib E d copies α τ A B)

theorem GeometryBudget.shrink {E d copies : ℕ} {α τ u v : ℝ}
    (b : GeometryBudget E d copies α τ v) (huv : u ≤ v) :
    GeometryBudget E d copies α τ u :=
  fun A B ha hb _ _ _ _ _ _ P lib => (b A B ha hb P lib).shrink huv

theorem exists_geometryBudget {α τ : ℝ} (ha : 0 < α) (has : α < 1/1000)
    (ht : 0 < τ) (hts : τ < α/100) (E d copies : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ GeometryBudget E d copies α τ ω := by
  obtain ⟨ω,hω,fit⟩ := eventually_joint_geometry E d ha has ht hts
    (show 0 < τ/5 by positivity) (show τ/5 ≤ α by linarith)
  refine ⟨ω,hω,?_⟩
  intro A B hA hB pc m g Q Γ fq P lib
  filter_upwards [fit A B hA hB P lib] with n hn
  intro r hr room V dB original gates u o b dense L
  exact hn r (teams α τ copies n-1) copies V dB original gates u o b dense L hr room

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FinitePrewireGeometry
section
/-! # Sewing two trivalent one-bit networks at their matching ports -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FinitePrewire

open Crossing
open scoped BigOperators Classical

variable {D : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
    (O : Network D (Y ⊕ X) (fun _ => 1)) (N : Network D X (fun _ => 1))

/-- The free and the glued terminals are both single-bit ports. -/
abbrev joinBits : Y ⊕ X → ℕ := Sum.elim (fun _ => 1) (fun _ => 1)

/-- Identical sites, edges, widths and attachments, with the port family
expressed in the two cases consumed by the sewing constructor. -/
abbrev splitOuter : Network D (Y ⊕ X) (joinBits (X := X) (Y := Y)) where
  Site := O.Site
  Edge := O.Edge
  finiteSite := O.finiteSite
  finiteEdge := O.finiteEdge
  src := O.src
  dst := O.dst
  width := O.width
  attach := O.attach
  position := O.position
  in_ball := O.in_ball

omit [Fintype X] [Fintype Y] in
theorem joinWidth (p : Y ⊕ X) : joinBits p = 1 := by cases p <;> rfl

/-- The outer factors consume the same bit at each public and joining terminal. -/
def splitTables {A : Type*} (table : O.Tables A) : (splitOuter O).Tables A :=
  fun v a y => table v a (fun p i => y p (i.cast (joinWidth p.val).symm))

/-- The network on the remaining free field slots. Each joining cable
replaces one port on either side. -/
abbrev sewn := (splitOuter O).sew N

/-- The actual local factor attached to each old site after sewing. -/
def sewnTables {A : Type*} (ot : O.Tables A) (nt : N.Tables A) : (sewn O N).Tables A :=
  (splitOuter O).sewTables N (splitTables O ot) nt

omit [Fintype Y] in
/-- Matching old and new ports gives the exact pointwise tensor contraction
over one shared choice of each join bit. -/
theorem value_sewn {A : Type*} [CommSemiring A] (ot : O.Tables A) (nt : N.Tables A)
    (y : Y → Bool) :
    (sewn O N).value (sewnTables O N ot nt) (fun p _ => y p) =
    ∑ x : X → Bool, O.value ot (fun p _ => p.elim y x) * N.value nt (fun p _ => x p) := by
  rw [sewnTables, Network.value_sew]
  let eqv : Ports (fun _ : X => 1) ≃ (X → Bool) :=
    Equiv.piCongrRight fun _ => Equiv.funUnique (Fin 1) Bool
  apply Finset.sum_equiv eqv (fun _ => by simp)
  intro z _
  have hz (i : X) (j : Fin 1) : z i j = eqv z i := congrArg (z i) (Subsingleton.elim _ _)
  apply congrArg₂ (· * ·)
  · unfold Network.value
    apply Finset.sum_congr (Finset.ext fun _ => by simp)
    intro a _
    apply Finset.prod_congr (Finset.ext fun _ => by simp)
    intro v _
    apply congrArg (ot v (fun e => a e.val))
    funext p j
    rcases p with ⟨q | i,hp⟩
    · rfl
    · exact hz i _
  · apply congrArg (N.value nt)
    funext i j
    exact hz i j



omit [Fintype Y] in
private theorem sewn_edges_sum (f : (sewn O N).Edge → ℕ) :
    (∑ e, f e) = (∑ i : X, f (.inl i)) + (∑ o : O.Edge, f (.inr (.inl o))) +
      (∑ n : N.Edge, f (.inr (.inr n))) := by
  rw [Nat.add_assoc]
  exact (Fintype.sum_sum_type f).trans (congrArg _ (Fintype.sum_sum_type (fun e => f (.inr e))))

private theorem sewn_degree (v : (sewn O N).Site) :
    (sewn O N).bitDegree v = v.elim O.bitDegree N.bitDegree := by
  rcases v with o | n
  · change (sewn O N).bitDegree (.inl o) = O.bitDegree o
    rw [Crossing.Network.degree_eq (sewn O N) (.inl o), Crossing.Network.degree_eq O o]
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [sewn_edges_sum O N, sewn_edges_sum O N]
    dsimp only [sewn, Network.sew, splitOuter]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq,
      Sum.inr_ne_inl, ite_false, Finset.sum_const_zero, Nat.zero_add, Nat.add_zero]
    omega
  · change (sewn O N).bitDegree (.inr n) = N.bitDegree n
    rw [Crossing.Network.degree_eq (sewn O N) (.inr n), Crossing.Network.degree_eq N n]
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [sewn_edges_sum O N, sewn_edges_sum O N]
    dsimp only [sewn, Network.sew, splitOuter]
    simp only [Sum.elim_inl, Sum.elim_inr, Sum.inr.injEq, Sum.inl_ne_inr,
      ite_false, Finset.sum_const_zero, Nat.zero_add, Nat.add_zero]
    omega

/-- Trivalence is preserved at every site, including sites with several joining ports. -/
theorem trivalent_sewn (ho : O.Trivalent) (hn : N.Trivalent) : (sewn O N).Trivalent := by
  refine ⟨?_,?_⟩
  · rintro (i | e | e)
    · rfl
    · exact ho.1 e
    · exact hn.1 e
  · intro v
    rw [sewn_degree]
    cases v with
    | inl o => exact ho.2 o
    | inr n => exact hn.2 n

omit [Fintype Y] in
/-- Joining preserves distinct free input leaves when the outer leaves are distinct. -/
theorem sewn_attach_injective (h : Function.Injective O.attach) : Function.Injective (sewn O N).attach :=
  fun _ _ he => Sum.inl.inj (h (Sum.inl.inj he))

/-- Each join becomes one cable and the two consumed ports disappear from the count. -/
theorem sewn_volume : (sewn O N).bitVolume + Fintype.card X = O.bitVolume + N.bitVolume := by
  change Fintype.card (O.Site ⊕ N.Site) + Fintype.card (X ⊕ O.Edge ⊕ N.Edge) +
    Fintype.card Y + Fintype.card X = (Fintype.card O.Site + Fintype.card O.Edge +
    Fintype.card (Y ⊕ X)) + (Fintype.card N.Site + Fintype.card N.Edge + Fintype.card X)
  simp only [Fintype.card_sum]
  omega

end FinitePrewire

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FinitePrewireNetwork
section
/-! # Prewiring the terminals of any trivalent finite-field input network -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FinitePrewire

open Crossing ParseBatch
open scoped BigOperators Classical

variable {D : ℕ} {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
    (f : X → (Y ⊕ I) ⊕ Bool) (B : Network D X (fun _ => 1))

/-- The freely visible Y bits are leaves. All original X terminals have become
internal join cables, with I variables summed by the bounded-degree fanout component. -/
noncomputable abbrev wired := sewn ((outer f).network.inDimension D) B

/-- Install the equality/clamp tests along with the *given* tensor tables of B. -/
noncomputable def wiredTables {A : Type*} [CommSemiring A] (table : B.Tables A) : (wired f B).Tables A :=
  sewnTables ((outer f).network.inDimension D) B ((outer f).tables (test f)) table

/-- Even if many old terminals share one private variable, this contraction
sums that variable once and pins every literal zero before routing. -/
theorem wired_value {A : Type*} [CommSemiring A] (table : B.Tables A) (y : Y → Bool) :
    (wired f B).value (wiredTables f B table) (fun p _ => y p) =
    ∑ h : I → Bool, B.value table (fun x _ => Prewire.readInput f y h x) := by
  refine (value_sewn ((outer f).network.inDimension D) B ((outer f).tables (test f)) table y).trans ?_
  have hv (x : X → Bool) :
      ((outer f).network.inDimension D).value ((outer f).tables (test (A := A) f))
        (fun p _ => p.elim y x) = ∑ h : I → Bool, if x = Prewire.readInput f y h then 1 else 0 :=
    outer_value f y x
  simp_rw [hv,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro h _
  simp [ite_mul]

/-- No local table of the proposed network increases in degree when its ports
become join edges. Several ports may originally be attached at the same site. -/
theorem wired_trivalent (hb : B.Trivalent) : (wired f B).Trivalent :=
  trivalent_sewn _ B (outer_trivalent f) hb

/-- The retained public field bits have distinct physical input leaves. -/
theorem wired_attach_injective : Function.Injective (wired f B).attach :=
  sewn_attach_injective _ B (outer f).distinct_input_leaves

/-- The full prewiring costs at most fifteen sites, edges and terminals per
old visible input bit, in addition to the proposed network's original volume. -/
theorem wired_volume (h : Fintype.card Y + Fintype.card I ≤ Fintype.card X) :
    (wired f B).bitVolume ≤ B.bitVolume + 15*Fintype.card X := by
  have hv := sewn_volume ((outer f).network.inDimension D) B
  have ho : ((outer f).network.inDimension D).bitVolume ≤ 15*Fintype.card X := outer_volume f h
  change (sewn ((outer f).network.inDimension D) B).bitVolume ≤ _
  omega

end FinitePrewire

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FinitePrewireGrid
section
/-! # Public deck-grid placement of an arbitrary proposed finite-field batch

All interior assignments are summed by the fine network before its routes
are chosen. Its public leaves follow the live field ordering and the full
processor-word address stride. Each padded channel's table is the actual
local aggregation of the routed, subdivided input factors.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FinitePrewire

open Crossing ParseBatch Prewire Packing Packing.GridPlacement Cover TeamContraction
open scoped BigOperators Classical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
    {G : Type} [Group G] [Fintype G] {J : Type} [Fintype J]
    {place : N.Site → G} {step : J → G} {invStep : ∀ j, ∃ j', step j' = (step j)⁻¹} {load h : ℕ}
    (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (route : Routed N place step invStep load h) (unit : ∀ e, N.width e ≤ 1)

/-- Concrete polynomial or field table formed by local equality subdivision,
private cell contraction and padded packing on the certified ordered routes. -/
noncomputable def routedTables {A : Type*} [CommSemiring A] (table : N.Tables A) :
    (N.cayleyGrid place position step (cableWidth G load h)).Tables A :=
  (routedPacking position route unit).tables ((N.subdivide (wireRoutes position route)).cellTables
    (GridPlacement.cell position route) position (N.subdivideTables (wireRoutes position route) table))

omit [Fintype P] in
/-- The concrete routed grid computes the fine tensor on every retained port assignment. -/
theorem routed_value {A : Type*} [CommSemiring A] (table : N.Tables A) (x : Ports bits) :
    (N.cayleyGrid place position step (cableWidth G load h)).value (routedTables position route unit table) x =
      N.value table x := by
  exact ((routedPacking position route unit).value_uniformGrid _ x).trans
    (((N.subdivide (wireRoutes position route)).value_cellNetwork (GridPlacement.cell position route) position
      (N.subdivideTables (wireRoutes position route) table) x).trans (N.value_subdivide _ _ x))

/-- Each public padded grid entry reads its private boundary slices, then
runs the finite-field scan of the *local* routed component. The assignment
type below contains only the cables wholly inside the named cell. -/
theorem routedTables_scan {F : Type*} [Field F] [Fintype F] (table : N.Tables F) :
    let B := N.subdivide (wireRoutes position route)
    let cell := GridPlacement.cell position route
    let T := N.subdivideTables (wireRoutes position route) table
    routedTables position route unit table = (routedPacking position route unit).tables (fun c a x =>
      let L := FiniteLocalCell.network B cell c
      let sites := FiniteLocalCell.siteList B cell c
      let w := Nat.clog 2 (sites.length+1)
      ∑ z : L.Assignment, ∑ report : Fin (Fintype.card F) → Fin w → Bool,
        FieldDirectory.scan L sites (FiniteLocalCell.tables B cell c T) w z
          (FiniteLocalCell.ports B cell c a x) report) := by
  intro B cell T
  apply congrArg (routedPacking position route unit).tables
  funext c a x
  exact (FiniteLocalCell.sum_scan_cellTables B cell c position T a x).symm



private theorem internal_degree_of_trivalent {S : Type} [Fintype S]
    (M : Network D S (fun _ => 1)) (hm : M.Trivalent) (v : M.Site) :
    (Finset.univ.filter fun e => M.src e = v).card +
      (Finset.univ.filter fun e => M.dst e = v).card ≤ 3 := by
  apply le_trans _ (hm.2 v)
  rw [Crossing.Network.degree_eq M v]
  exact Nat.le_add_right _ _

section Actual
variable {R r t d link inner n : ℕ} {Edge : Type} [Fintype Edge]
    (T : Wiring R r t d link inner n Edge)
    (B : Network D (Fin r × Fin n) (fun _ => 1))
    (q depth : ℕ)
    (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))
    (pos : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- The visible fields use their processor-major addresses in the full r*n
leaf capacity; the private tensor realization has at most the proposed
volume plus the linear sewing overhead. -/
noncomputable def fieldGrid (volume : ℕ) :
    Network D (Fin r × Fin (publicWidth T)) (fun _ => 1) :=
  publicGridSlots pos (DeckGrid.step q (depth+2)) finProdFinEquiv order (fun _ => 1)
    (r*n) (Nat.mul_le_mul_left r ((Nat.le_add_right (publicWidth T) inner).trans T.fits))
    (volume + 15*(r*n)) (q*(1+3*depth^3))

/-- The routed physical tables are chosen before all visible field values
and recover the interior-summed tensor on every possible public assignment. -/
theorem field_grid_queries {A : Type*} [CommSemiring A]
    (volume : ℕ) (hV : B.bitVolume ≤ volume) (tri : B.Trivalent)
    (hedge : Fintype.card Edge ≤ r*inner) (table : B.Tables A) :
    ∃ gridTable : (fieldGrid T q depth order pos volume).Tables A,
      ∀ y : (Fin r × Fin (publicWidth T)) → Bool,
        (fieldGrid T q depth order pos volume).value gridTable (fun p _ => y p) =
          ∑ int : Edge → Bool, B.value table
            (fun p _ => readInput (Function.uncurry (source T)) y int p) := by
  let f := Function.uncurry (source T)
  let M := wired f B
  have hm : M.Trivalent := wired_trivalent f B tri
  have hi := wired_attach_injective f B
  have hs : Fintype.card M.Site ≤ volume + 15*(r*n) := by
    have hv := wired_volume f B (card_public_private_le T hedge)
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hv
    exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (hv.trans (Nat.add_le_add_right hV _)))
  have fit := Nat.mul_le_mul_left r ((Nat.le_add_right (publicWidth T) inner).trans T.fits)
  obtain ⟨rt⟩ := routed_public_slots (DeckGrid.step q (depth+2)) finProdFinEquiv order M hi (r*n) fit
    (DeckGrid.inverse_letter q (depth+2)) hs (internal_degree_of_trivalent M hm) (DeckGrid.short_words q depth)
  unfold fieldGrid
  rw [← grid_eq_public_slots pos (DeckGrid.step q (depth+2)) finProdFinEquiv order M hi (r*n) fit]
  let unit : ∀ e, M.width e ≤ 1 := fun e => (hm.1 e).le
  refine ⟨routedTables pos rt unit (wiredTables f B table),?_⟩
  intro y
  exact (routed_value pos rt unit _ (fun p _ => y p)).trans (wired_value f B table y)

/-- The section's proposed arbitrary trivalent finite-field tensor is first
internally wired, then placed on the correct common grid. Every team reads
the same private tables, with its literal, exterior and pin values at the
actual public positions. -/
theorem field_grid_value {F : Type*} [Field F] [Fintype F]
    (volume : ℕ) (hV : B.bitVolume ≤ volume) (tri : B.Trivalent)
    (hedge : Fintype.card Edge ≤ r*inner) (table : B.Tables F)
    (computes : ∀ x, B.value table x = FiniteDiagonal.tensorPower F n r x) :
    ∃ gridTable : (fieldGrid T q depth order pos volume).Tables F,
      ∀ (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (team : Fin (R+1)),
      (fieldGrid T q depth order pos volume).value gridTable (fun p _ => publicBits T team pin ext p) =
        FieldTeam.fieldValue T F pin ext team := by
  obtain ⟨gridTable, hv⟩ := field_grid_queries T B q depth order pos volume hV tri hedge table
  refine ⟨gridTable,?_⟩
  intro pin ext team
  rw [hv]
  unfold FieldTeam.fieldValue
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro int _
  rw [computes, FiniteDiagonal.tensorPower]
  apply Finset.prod_congr (Finset.ext fun _ => by simp)
  intro j _
  exact congrArg (FPath.U F) (funext (source_read T team pin ext int j))

end Actual
end FinitePrewire

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FinitePrewireAssigned
section
/-! # Assigned terms after the interior-wired finite-field substitution

Only the exterior bits are independent of the packed history. All original
within-team variables already occur inside the private cells. The remaining
indices of a shortened term are its actual history and its internal wires.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FinitePrewire

open Crossing Packing Shortening ParseBatch.Prewire TeamContraction FieldTeam FiniteDiagonal
open scoped BigOperators Classical

variable {D R r t d link inner n b K h : ℕ} {Edge : Type} [Fintype Edge]
    (T : Wiring R r t d link inner n Edge) {F : Type*} [Field F] [Fintype F]
    (e : PackPorts Unit b K h ≃ Fin (R+1))

/-- The visible inputs of each assigned term are supplied by the shared
exterior assignment and the processor fields at the fixed pin. -/
def historyPorts (pin : Fin d → Bool) (ext : Exterior R r link → Bool) :
    Ports (packWidth (fun _ : Fin r × Fin (publicWidth T) => 1) b K h) :=
  packInputs b K h (fun u p _ => publicBits T (e u) pin ext p)

/-- The public exterior assignment, the selected actual packed history and its
internal cables. The initial private edge assignments have already been summed. -/
abbrev GridAssignedTerm (R r link : ℕ) {P : Type} {bits : P → ℕ}
    (H : ProfileSum (ValuedPack F D bits)) :=
  (Exterior R r link → Bool) × (i : H.Index) × (H.term i).1.Assignment

variable (H : ProfileSum (ValuedPack F D (packWidth (fun _ : Fin r × Fin (publicWidth T) => 1) b K h)))

/-- The product of the actual local tables at the selected private assignment. -/
noncomputable def gridAssignedWeight (pin : Fin d → Bool) (a : GridAssignedTerm R r link H) : F :=
  let p := H.term a.2.1
  ∏ v, p.1.read p.2 a.2.2 (historyPorts T e pin a.1) v

/-- The full live field contraction equals the sum of the assigned adaptive
terms of the prewired grid. Exterior links are counted once and no separate
interior assignment appears outside the contracted team tables. -/
theorem field_contraction_eq_grid_assignments
    (M : ValuedPack F D (fun _ : Fin r × Fin (publicWidth T) => 1))
    (pin : Fin d → Bool)
    (computes : ∀ ext team, M.tensor (fun p _ => publicBits T team pin ext p) = fieldValue T F pin ext team)
    (expand : ∀ ports, (unshortened M b K h).tensor ports = ∑ i, (H.term i).tensor ports) :
    fieldContraction T F pin = ∑ a : GridAssignedTerm R r link H, gridAssignedWeight T e H pin a := by
  rw [fieldContraction_eq,Fintype.sum_prod_type]
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro ext _
  trans (unshortened M b K h).tensor (historyPorts T e pin ext)
  · rw [unshortened_copies,historyPorts]
    simp only [copyPorts_packInputs, computes]
    exact (e.prod_comp (fieldValue T F pin ext)).symm
  · rw [expand,Fintype.sum_sigma]
    apply Finset.sum_congr (Finset.ext fun _ => by simp)
    intro i _
    unfold Pack.tensor Network.value gridAssignedWeight
    apply Finset.sum_congr (Finset.ext fun _ => by simp)
    intro a _
    exact Finset.prod_congr (Finset.ext fun _ => by simp) fun _ _ => rfl

end FinitePrewire

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalCubeGrid
section
/-! # Fully assigned cube terms of the prewired finite-field grid

Within-team physical wires are contracted when the batch is prewired. The
independent indices left after packet substitution are the exterior links,
the actual adaptive history, and a private, singleton, and cube assignment
for that history's real network and slot directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FinitePrewire

open Crossing Packing ParseBatch.Prewire TeamContraction FieldTeam FiniteDiagonal
open scoped BigOperators Classical

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000

variable {D R r t d link inner n b K h : ℕ} {Edge : Type} [Fintype Edge]
  {F : Type*} [Field F] [Fintype F]
  (T : Wiring R r t d link inner n Edge)
  (e : PackPorts Unit b K h ≃ Fin (R+1))
  (H : ProfileSum (ValuedPack F D (packWidth (fun _ : Fin r × Fin (publicWidth T) => 1) b K h)))
  (plans : ∀ i : H.Index, FieldPacketPlan (H.term i).1 F)

/-- One complete term after the section 8.2 replacement, with the copied
input bits supplied by its own shared exterior assignment. -/
abbrev GridCubeTerm (R r link : ℕ) {P : Type} {bits : P → ℕ}
    (H : ProfileSum (ValuedPack F D bits)) (plans : ∀ i : H.Index, FieldPacketPlan (H.term i).1 F) :=
  (Exterior R r link → Bool) × (i : H.Index) × (plans i).Path

/-- Actual host and selected cube factors of a term with its true public input. -/
noncomputable def gridCubeWeight (pin : Fin d → Bool) (a : GridCubeTerm R r link H plans) : F :=
  (plans a.2.1).weight (H.term a.2.1).2 (historyPorts T e pin a.1) a.2.2

omit [Fintype Edge] [Fintype F] in
/-- Section 8.2 gives an equality of sums between the independent packet
assignments and the original wires of all selected histories. -/
theorem sum_gridCubeWeight (pin : Fin d → Bool) :
    (∑ a : GridCubeTerm R r link H plans, gridCubeWeight T e H plans pin a) =
      ∑ a : GridAssignedTerm R r link H, gridAssignedWeight T e H pin a := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine Finset.sum_congr (Finset.ext fun _ => by simp) fun ext _ => ?_
  rw [Fintype.sum_sigma,Fintype.sum_sigma]
  refine Finset.sum_congr (Finset.ext fun _ => by simp) fun i _ => ?_
  exact ((plans i).value_eq_sum (H.term i).2 (historyPorts T e pin ext)).symm

/-- The field contraction equals the sum of the *post*-cube terms, each with
its real choices of selector and its own private and cube wire assignments. -/
theorem field_contraction_eq_grid_cube_terms
    (B : ValuedPack F D (fun _ : Fin r × Fin (publicWidth T) => 1))
    (pin : Fin d → Bool)
    (computes : ∀ ext team, B.tensor (fun p _ => publicBits T team pin ext p) = fieldValue T F pin ext team)
    (expand : ∀ ports, (unshortened B b K h).tensor ports = ∑ i, (H.term i).tensor ports) :
    fieldContraction T F pin = ∑ a : GridCubeTerm R r link H plans, gridCubeWeight T e H plans pin a :=
  (field_contraction_eq_grid_assignments T e H B pin computes expand).trans
    (sum_gridCubeWeight T e H plans pin).symm

end FinitePrewire

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridBoxBudget
section
/-! # Stored metadata and expanded visits of an initial private cell

The Boolean table at a trivalent site has at most eight rows and three arguments.
A unary source uses one wire address and one external report port. The actual sparse
packet stores the one-copy factors once and the repeated physical box as one record.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse Finset
open scoped Classical
variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (c : C) {m n s : ℕ}
variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable (rules : ∀ v : {v : N.Site // cell v = c}, Rule N v.val)

/-- Bounding the three actual fields of a reported-use port is sufficient for a unary
descriptor. Boolean truth tables have no named report fields. -/
def Rule.reportBound {N : Network D P bits} {v : N.Site} (U : ℕ) : Rule N v → Prop
  | .truth _ => True
  | .unary _ p => p.base ≤ U ∧ p.copyStride ≤ U ∧ p.laneStride ≤ U

/-- At degree three the one-copy comparison matrix has at most `(3+1)*(8+1)` entries. -/
theorem rule_staticMass_le (v : {v : N.Site // cell v = c})
    (order : CellBox.Lane N v.val ≃ Fin (Fintype.card (CellBox.Lane N v.val)))
    (degree : Fintype.card (CellBox.Lane N v.val) ≤ 3) (a : Rule N v.val) :
    (ruleFactor N cell c edgeID portID v order a).staticMass ≤ 36 := by
  cases a with
  | unary => change 1 ≤ 36; decide
  | truth =>
    simp only [ruleFactor,Factor.staticMass,boolRows,List.length_ofFn]
    exact Nat.mul_le_mul (Nat.succ_le_succ degree)
      (Nat.succ_le_succ (Nat.pow_le_pow_right (by decide : 0 < 2) degree))

/-- Every transported field of one stored factor is bounded by the actual cell stride,
the bounds on its report port and the constant eight for table row counts. -/
theorem rule_factorFields (v : {v : N.Site // cell v = c})
    (order : CellBox.Lane N v.val ≃ Fin (Fintype.card (CellBox.Lane N v.val)))
    (degree : Fintype.card (CellBox.Lane N v.val) ≤ 3) {U : ℕ}
    (h8 : 8 ≤ U) (hs : stride N cell c ≤ U) (a : Rule N v.val) (hp : a.reportBound U) :
    Packet.FactorFields (ruleFactor N cell c edgeID portID v order a) U := by
  cases a with
  | unary l p =>
    exact ⟨⟨trivial,(lane N cell c edgeID portID v l).isLt.le.trans hs,hp⟩,trivial⟩
  | truth f =>
    have hr := Nat.pow_le_pow_right (by decide : 0 < 2) degree
    refine ⟨⟨⟨?_,?_⟩,?_⟩,trivial⟩
    · simpa only [List.length_ofFn] using degree.trans (by omega : 3 ≤ U)
    · simpa only [boolRows,List.length_ofFn] using hr.trans h8
    · intro i hi
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
      exact (lane N cell c edgeID portID v (order.symm j)).isLt.le.trans hs

/-- The sole box block has its original base, copy count, full cell stride and stored
factor list. Its expanded visit count is copies times the number of fine sites. -/
theorem directory_blocks (b : ℕ) :
    (directory N cell c siteID edgeID portID rules b).blocks =
      [⟨0,b,stride N cell c,factors N cell c siteID edgeID portID rules⟩] := rfl

/-- Number of expanded visits is exact for every copy count, including zero. -/
theorem directory_visitCount (b : ℕ) :
    (directory N cell c siteID edgeID portID rules b).visitCount =
      b*Fintype.card {v : N.Site // cell v = c} := by
  simp only [Directory.visitCount,directory_blocks,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,Nat.add_zero,factors,List.length_map,siteList_length]

set_option maxRecDepth 8000 in
/-- Static sweep size charges the one-copy factors only; copy repetition remains a
single public record. -/
theorem directory_boxMass (b : ℕ)
    (deg : ∀ v : {v : N.Site // cell v = c}, Fintype.card (CellBox.Lane N v.val) ≤ 3) :
    (directory N cell c siteID edgeID portID rules b).boxMass ≤
      5 + 360001*Fintype.card {v : N.Site // cell v = c} := by
  let vs := siteList N cell c siteID
  let fs := factors N cell c siteID edgeID portID rules
  have hh : (fs.map (fun f => 10000*f.staticMass)).sum ≤ 360000 * vs.length := by
    unfold fs factors
    rw [List.map_map]
    have hi := List.sum_le_sum (l := vs) (g := Function.const _ 360000)
      (fun v _ => Nat.mul_le_mul_left 10000 (rule_staticMass_le N cell c edgeID portID v
        (Fintype.equivFin _) (deg v) (rules v)))
    simp only [List.map_const,List.sum_replicate,nsmul_eq_mul,Nat.cast_id] at hi
    rw [Nat.mul_comm 360000]
    exact hi
  simp only [Directory.boxMass,sweepMass,directory_blocks,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,Nat.add_zero]
  change 4 + fs.length + (fs.map (fun f => 10000*f.staticMass)).sum + 1 ≤ _
  have hf : fs.length = vs.length := List.length_map _
  have hv : vs.length = Fintype.card {v : N.Site // cell v = c} := siteList_length N cell c siteID
  omega

/-- All original natural fields in the serialized directory, including headers of
empty boxes, meet the bound. -/
theorem directory_rawFields (b wires U : ℕ) (h8 : 8 ≤ U) (hb : b ≤ U) (hw : wires ≤ U)
    (hs : stride N cell c ≤ U) (hv : Fintype.card {v : N.Site // cell v = c} ≤ U)
    (deg : ∀ v : {v : N.Site // cell v = c}, Fintype.card (CellBox.Lane N v.val) ≤ 3)
    (hr : ∀ v, (rules v).reportBound U) :
    Packet.RawFields (directory N cell c siteID edgeID portID rules b) wires U := by
  refine ⟨hw,by simp [directory]; omega,?_,?_,?_⟩
  · intro fs hfs
    simp only [directory,List.mem_singleton] at hfs
    subst fs
    refine ⟨by simpa only [factors,List.length_map,siteList_length] using hv,?_⟩
    intro f hf
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hf
    exact rule_factorFields N cell c edgeID portID v (Fintype.equivFin _) (deg v) h8 hs (rules v) (hr v)
  · intro rec hrec
    simp only [directory,List.mem_singleton] at hrec
    subst rec
    exact ⟨trivial,Nat.zero_le _,Nat.zero_le _,hb,hs⟩
  · simp [directory]

end Packing.GridBoxes

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridBoxRead
section
/-! # Exact contraction of the sparse one-copy private box

The supplied bank places all guessed and boundary bits at their canonical offsets.
Bits for the unary reports can follow them or be supplied elsewhere by the enclosing
bundle. A passing assignment contributes one in the guard contraction, including
characteristic two. Summing all private wire assignments computes the actual cell entry.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse CellAddresses
open scoped Classical
variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} [Fintype C] (cell : N.Site → C) (c : C)
variable {m n s : ℕ} (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable (rules : ∀ v : N.Site, Rule N v)
variable {R : Type*} [CommSemiring R]

omit [Fintype C] in
/-- On the exact physical cell bank, the Boolean success of the sparse directory
is the semiring-valued product of all the actual local guards. -/
theorem oneCopy_product (use : Port → Bool) (g : Fin (guessedSize N cell c) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool) (bank : ℕ → Bool)
    (hread : ∀ i : Fin (stride N cell c), bank i.val = copyBits N cell c g x i)
    (huse : ∀ v : {v : N.Site // cell v = c}, ∀ l p, rules v.val = .unary l p →
      bank (p.atBit 0 0) = use p) :
    (if ((directory N cell c siteID edgeID portID (fun v => rules v.val) 1).observations bank).isSome
      then (1:R) else 0) =
      CellAddresses.factor N cell c edgeID portID (guardedTable N rules use) g x := by
  unfold CellAddresses.factor guardedTable
  rw [Fintype.prod_boole]
  apply ite_congr _ (fun _ => rfl) (fun _ => rfl)
  apply propext
  rw [directory_accepts]
  have atSite (v : {v : N.Site // cell v = c}) :
      accepts N cell c edgeID portID v bank 0 0 (rules v.val) =
      (rules v.val).passes (fun
        | .inl ⟨e,k⟩ => (wire N cell c edgeID portID v e k).elim g x
        | .inr ⟨p,k⟩ => x (port N cell c edgeID portID v p k)) use := by
    rw [accepts_passes]
    have hl : (fun l => bank (0+(lane N cell c edgeID portID v l).val)) = (fun
        | .inl ⟨e,k⟩ => (wire N cell c edgeID portID v e k).elim g x
        | .inr ⟨p,k⟩ => x (port N cell c edgeID portID v p k)) := by
      funext l
      rw [Nat.zero_add, hread]
      rcases l with ⟨e,k⟩ | ⟨p,k⟩ <;> simp only [lane,copyBits,Equiv.symm_apply_apply,Sum.elim_inr]
    rw [hl]
    cases hv : rules v.val with
    | truth => rfl
    | unary l p => rw [Rule.passes,Rule.passes,huse v l p hv]
  constructor
  · intro h v
    convert! (atSite v).symm.trans (by simpa using h 0 (by decide) v) using 2
    funext l
    rcases l with ⟨e,k⟩ | ⟨p,k⟩ <;> rfl
  · intro h i hi v
    have he : i = 0 := by omega
    subst i
    simp only [Nat.zero_mul]
    apply (atSite v).trans
    convert! h v using 2
    funext l
    rcases l with ⟨e,k⟩ | ⟨p,k⟩ <;> rfl

/-- The private directory with one guessed vector per cell gives exactly the
`cellTables` entry on the exposed cable and external words, for any commutative semiring. -/
theorem sum_privateBox (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (use : Port → Bool) (w : ∀ e : Boundary N cell c, Fin (N.width e.val.val) → Bool)
    (args : ∀ p : {p : P // cell (N.attach p) = c}, Fin (bits p.val) → Bool)
    (bank : (Fin (guessedSize N cell c) → Bool) → ℕ → Bool)
    (hread : ∀ g i, bank g i.val = copyBits N cell c g
      ((suppliedWords N cell c edgeID portID).symm (fun u =>
        match u with | .inl e => w e | .inr p => args p)) i)
    (huse : ∀ g (v : {v : N.Site // cell v = c}) l p,
      rules v.val = .unary l p → bank g (p.atBit 0 0) = use p) :
    (∑ g, if ((directory N cell c siteID edgeID portID (fun v => rules v.val) 1).observations (bank g)).isSome
      then (1:R) else 0) =
      N.cellTables cell position (guardedTable N rules use) c w args := by
  rw [← CellAddresses.sum_factor N cell c edgeID portID position (guardedTable N rules use) w args]
  exact Finset.sum_congr rfl fun g _ => oneCopy_product N cell c siteID edgeID portID rules
    use g _ (bank g) (hread g) (huse g)

end Packing.GridBoxes

end BorderVNP
end Computability
end OAI
end
end
end

-- CLEAN MODULE OAI.Computability.BorderVNP.DiagonalExternalSewFields
section


/-! # Boolean fields of the sewn and grouped terminal pack

Each possible exterior interval has three columns in the stable rectangle. Both
endpoint words name original grid sites through their retained public identifiers.
One grouped port of width `g` is used per original team and grid site. The pointer
and width bits of these parameter-only columns select two shared constant gates.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FieldExport

open Crossing Packing.CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

/-- Sparse ABI parameters of the exterior fields. -/
structure Params where
  /-- One fewer than the number of teams. -/
  R : ℕ
  /-- Processors per team. -/
  processors : ℕ
  /-- Number of bits in one literal or pinned field. -/
  literal : ℕ
  /-- Width of the pair field. -/
  link : ℕ
  /-- Initial site-block width. -/
  g : ℕ
  /-- Number of initial grid sites. -/
  sites : ℕ

/-- Size of the four-slot rectangle appended after the internal cable rows. -/
def Params.slots (p : Params) := 4*(p.R+1)*p.sites

/-- Physical probe address for one candidate ordinal. -/
def Params.key (p : Params) (j : Fin p.slots) := (FourSlot.slotOrdinal (p.R+1) p.sites).symm j

/-- Parameter-only arithmetic for the actual clipped candidate. -/
def Params.record (p : Params) (j : Fin p.slots) : FourSlot.Row :=
  let x := p.key j
  FourSlot.row p.R p.processors p.literal (2*p.literal+p.R*p.link) p.link p.g
    x.1.val x.2.1.val x.2.2.1 x.2.2.2

/-- The raw public site pointer. A dead slot has a canonical zero word. -/
def Params.pointer (p : Params) (name : ℕ → ℕ → ℕ) (j : Fin p.slots) (high : Bool) :=
  let r := p.record j
  if r.live then
    if high then name r.partner r.remote else name (p.key j).1.val (p.key j).2.1.val
  else 0

/-- No unused exterior candidate contributes any cable bits. -/
def Params.width (p : Params) (j : Fin p.slots) :=
  let r := p.record j
  if r.live then r.width else 0

/-- One shared false and one shared true output, along with every input wire. -/
noncomputable def constants (σ : Type*) [Fintype σ] : Frame σ (σ ⊕ Bool) :=
  ((Frame.initial (id : σ → σ)).step (fun b : Bool => (.const b : Expr σ))).withInput

/-- Live input wire or the constant selected by the fixed public geometry bit. -/
theorem constants_eval {σ : Type*} [Fintype σ] (x : σ → Bool) :
    (constants σ).eval x = Sum.elim x id := by
  funext i
  cases i <;> simp [constants,StatementCircuit.Expr.eval]

/-- The shared constant stage has at most two Boolean gates. -/
theorem constants_size (σ : Type*) [Fintype σ] : (constants σ).size ≤ 2 := by
  unfold constants
  rw [Frame.withInput_size]
  simpa using (Frame.initial (id : σ → σ)).step_size_le (fun b : Bool => (.const b : Expr σ)) 1 (fun _ => le_rfl)

/-- Fixed most-significant-first bit projections of a word from the shared constants. -/
def constPins {σ : Type*} (w a : ℕ) (i : Fin w) : σ ⊕ Bool := .inr (a.testBit (w-1-i.val))

/-- Recover a constant word from its public pins. -/
theorem constPins_value {σ : Type*} [Fintype σ] (x : σ → Bool) (w a : ℕ) (fit : a < 2^w) :
    value ((constants σ).eval x ∘ constPins w a) = a := by
  rw [constants_eval]
  exact (ParseRecords.bigValue_testBit w a).trans (Nat.mod_eq_of_lt fit)

variable {σ : Type*} {s old n C d k w : ℕ} (F : Fields s old n C d k w σ)

/-- Append the sparse exterior columns, retain the true dynamic internal cable and
site columns, and expose exactly one compressed free block per team and site. -/
def fields (p : Params) (name : ℕ → ℕ → ℕ) :
    Fields s (old+p.slots) ((p.R+1)*p.sites) C d k w (σ ⊕ Bool) where
  sites := F.sites
  cells := F.cells
  owner v j := .inl (F.owner v j)
  auxWidth v j := .inl (F.auxWidth v j)
  ptr
    | .inl (.inl i) => Sum.elim (fun u j => .inl (F.ptr (.inl (.inl u)) j))
        (fun u => constPins d (p.pointer name u false)) (finSumFinEquiv.symm i)
    | .inl (.inr i) => Sum.elim (fun u j => .inl (F.ptr (.inl (.inr u)) j))
        (fun u => constPins d (p.pointer name u true)) (finSumFinEquiv.symm i)
    | .inr i => let a : Fin (p.R+1) × Fin p.sites := finProdFinEquiv.symm i
                constPins d (name a.1.val a.2.val)
  edgeWidth i := Sum.elim (fun u j => .inl (F.edgeWidth u j)) (fun u => constPins w (p.width u))
    (finSumFinEquiv.symm i)
  portWidth _ := constPins w p.g

end Diagonal.ExternalSew.FieldExport

end BorderVNP
end Computability
end OAI
end
