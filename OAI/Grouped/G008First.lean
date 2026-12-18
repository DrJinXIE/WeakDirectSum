module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Grouped.G004
public import OAI.Compact.P020
public import OAI.Grouped.G005
public import OAI.Compact.P006
public import OAI.Fused.B0012
public import OAI.Computability.StackProofs
public import OAI.Compact.P015
public import OAI.Grouped.G002
public import Mathlib.MeasureTheory.Constructions.Pi
public import OAI.Compact.P005
public import OAI.Compact.P002
public import OAI.Compact.P004
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import OAI.Compact.P031
public import OAI.Computability.MachineProofs
public import OAI.Compact.P017
public import OAI.Compact.P007
public import Lemmata.FockCircuits.Core
public import OAI.Grouped.G006
public import OAI.Fused.B0021
public import OAI.Fused.B0022
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.List.FinRange
public import OAI.Compact.P009

@[expose] public section

-- CLEAN MODULE OAI.Computability.BorderVNP.DiagonalResidueRAMPins
section


/-!
# Checked bit guard for padded residue pins

A pin arrives as individual little-endian binary fields. The fixed advice
checks the basis address, the signed time exponent and all nonnegative
parameter exponents. No table of the exponentially many pins is needed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM.Pins

open Diagonal ResiduePins ResidueEntryField ExactQuantumFactoring ExactQuantumFactoring.BooleanNetwork
open ExactQuantumFactoring.BitArithmetic VPVNP.RAMSerialization

variable {h w β H : ℕ}

/-- Retrieve a chosen field of the packed pin directly from its contiguous wires. -/
def field (i : Fin (h+2)) : BooleanNetwork ((h+2)*w) w :=
  select (fun j => finProdFinEquiv (i,j))

/-- The little-endian Boolean word value is exactly the word decoded by the pin codec. -/
theorem field_value (i : Fin (h+2)) (b : Fin ((h+2)*w) → Bool) :
    value ((field i).eval b) = ((arrayBits (h+2) w).symm b i).val := by
  let a := (arrayBits (h+2) w).symm b
  have hbits : (field i).eval b = fun j => (a i).val.testBit j.val := by
    funext j
    rw [VPVNP.LiveHeader.testBit_wordBits]
    change b (finProdFinEquiv (i,j)) = wordBits w (a i) j
    rw [← arrayBits_at a i j]
    exact (congrFun ((arrayBits (h+2) w).apply_symm_apply b) _).symm
  exact hbits ▸ bitsValue_ofFn (a i)

/-- The range guard for an address works even when every bit pattern is legal,
and rejects the empty-basis case. -/
def basisCheck (h w β : ℕ) : BooleanNetwork ((h+2)*w) 1 :=
  if β = 0 then constant false else wordLe (field 0) (literal _ w (β-1))

/-- A parameter coordinate is shifted by H, so its word is in the closed interval [H,2H]. -/
def coordinate (w H : ℕ) (j : Fin h) : BooleanNetwork ((h+2)*w) 1 :=
  (wordLe (literal _ w H) (field j.succ.succ)).band
    (wordLe (field j.succ.succ) (literal _ w (2*H)))

/-- Complete range guard for one actual external pin field. -/
def guard (h w β H : ℕ) : BooleanNetwork ((h+2)*w) 1 :=
  (basisCheck h w β).band ((wordLe (field 1) (literal _ w (2*H))).band
    (all (List.ofFn (coordinate w H : Fin h → _))))

private theorem literal_value {n a w : ℕ} (ha : a < 2^w) (b : Basis n) :
    (bitsValue ((literal n w a).eval b)).toNat = a := by
  rw [literal,wordConstant_eval,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha]

/-- The actual bit guard accepts exactly the words that decode to box indices,
including the zero padding outside the allowed matrix dimension. -/
theorem guard_correct (hβ : β ≤ 2^w) (hH : 2*H < 2^w) (b : Fin ((h+2)*w) → Bool) :
    (guard h w β H).eval b 0 = true ↔ ((boxPinCodec h hβ hH).decode b).isSome = true := by
  rw [boxPinCodec_decode_isSome_iff]
  let a := (arrayBits (h+2) w).symm b
  have vb (i : Fin (h+2)) : (bitsValue ((field i).eval b)).toNat = (a i).val := field_value i b
  have hb : (basisCheck h w β).eval b 0 = true ↔ (a 0).val < β := by
    by_cases zero : β = 0
    · simp [basisCheck,zero]
    · simp [basisCheck,zero,wordLe_eval,vb,literal_value (show β-1<2^w by omega)]
      omega
  simp only [guard,eval_band,Bool.and_eq_true,hb,wordLe_eval,vb,literal_value hH,
    decide_eq_true_eq, all_eval, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
    coordinate, literal_value (show H<2^w by omega), within, a]

/-- The Boolean node count is linear in the number of coordinates and in the pin word width. -/
theorem guard_count (h w β H : ℕ) : (guard h w β H).net.count ≤ (h+3)*(100*w+25) := by
  have lit (a) : (literal ((h+2)*w) w a).net.count = w := wordConstant_count _
  have fld (i : Fin (h+2)) : (field (w := w) i).net.count = 0 := rfl
  have hb : (basisCheck h w β).net.count ≤ 49*w+9 := by
    by_cases hz : β=0
    · unfold basisCheck
      rw [ite_eq_left hz]
      simp
    · unfold basisCheck
      rw [ite_eq_right hz]
      have bound := wordLe_count (field (h := h) (w := w) 0) (literal _ w (β-1))
      simp only [lit,fld] at bound
      omega
  have hwc (j : Fin h) : (coordinate w H j).net.count ≤ 98*w+19 := by
    have ha := wordLe_count (literal ((h+2)*w) w H) (field j.succ.succ)
    have hb := wordLe_count (field j.succ.succ) (literal ((h+2)*w) w (2*H))
    simp only [coordinate,count_band,lit,fld] at ha hb ⊢
    omega
  have ht := wordLe_count (field (h := h) (w := w) 1) (literal _ w (2*H))
  have hall := all_count (List.ofFn (coordinate w H : Fin h → _)) (c := 98*w+19)
    (by intro c hc; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc; exact hwc j)
  simp only [guard,count_band,lit,fld,List.length_ofFn] at ht hall ⊢
  nlinarith

end DiagonalResidueRAM.Pins

end BorderVNP
end Computability
end OAI
end

-- CLEAN MODULE OAI.Compact.P033
section


-- ORIGINAL MODULE OAI.Fused.B0214
section


-- SOURCE OAI.Computability.BorderVNP.CoverDeckBitArithmetic
section
/-!
# Bit cost of modular tile-address multiplication

The word-operation count of Lemma 5.1 is output-linear up to a polynomial in
the cover depth. Each modular quaternion multiplication can be carried out by
one fixed binary stack program in polynomially many bit steps. Its inputs
are the positive modulus and the eight residue coordinates in binary.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open RationalHitting RationalHitting.StackLanguage Function

private def remainderRoutine : Program (Fin 10) :=
  .seq divide (.seq (clear 7) (clear 5))

private theorem eval_remainder (a m : ℕ) (hm : 0 < m) :
    ∃ t ≤ 400*(a.bits.length+m.bits.length+1)^2,
      Eval remainderRoutine (both (0 : Fin 10) 5 a.bits m.bits) (single 0 (a%m).bits) t := by
  let s := both (0 : Fin 10) 5 a.bits m.bits
  obtain ⟨t,ht,he⟩ := eval_divide s (by simp [s,divScratch,both,single])
    (by simp [s,both,single]) (by simp [s,both,single]) (by simpa [s] using hm)
  simp only [s,both_first (by decide : (0 : Fin 10) ≠ 5),both_second,wordValue_bits] at ht he
  let u := update (update s 0 (a%m).bits) 7 (a/m).bits
  let v := update u 7 []
  have hc := Eval.seq he (Eval.seq (eval_clear 7 u) (eval_clear 5 v))
  have hend : update v 5 [] = single 0 (a%m).bits := by
    funext k
    by_cases h0 : k = 0 <;> by_cases h5 : k = 5 <;> by_cases h7 : k = 7 <;>
      simp_all [v,u,s,both,single]
  rw [hend] at hc
  refine ⟨_,?_,hc⟩
  simp [v,u,s]
  have hq := nat_bits_mono (Nat.div_le_self a m)
  have hprod : (a.bits.length+1)*(m.bits.length+1) ≤
      (a.bits.length+m.bits.length+1)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  nlinarith only [ht,hprod,hq,Nat.zero_le a.bits.length,Nat.zero_le m.bits.length,
    Nat.zero_le (a.bits.length^2),Nat.zero_le (m.bits.length^2)]

/-- Binary long division on the existing stack machine computes the canonical
remainder with a quadratic bit-step bound. -/
theorem modularRemainder_poly : Poly (fun p : ℕ × {n : ℕ // 0 < n} => p.1 % p.2.val) := by
  refine ⟨Procedure.fromBinary remainderRoutine 0 5 0 (by decide)
    (400*TimeBound.variable^2) ?_ ?_⟩
  · intro a b
    change ∃ t ≤ 400*(a.bits.length+b.val.bits.length+1)^2,
      Eval remainderRoutine (both 0 5 a.bits b.val.bits) (single 0 (a%b.val).bits) t
    exact eval_remainder a b.val b.2
  · intro a b
    have h := nat_bits_mono (Nat.mod_le a b.val)
    change (a%b.val).bits.length ≤ 400*(a.bits.length+b.val.bits.length+1)^2
    have hh : a.bits.length+b.val.bits.length+1 ≤ (a.bits.length+b.val.bits.length+1)^2 :=
      Nat.le_self_pow (by decide) _
    omega

attribute [local fun_prop] modularRemainder_poly

/-- Four natural coordinates in the binary residue representation. -/
abbrev BinaryCoords := ℕ × ℕ × ℕ × ℕ

/-- Inputs to one uniform modular quaternion product. -/
abbrev ProductInput := {n : ℕ // 0 < n} × BinaryCoords × BinaryCoords

def negDigit (m b : ℕ) := ((m : ℤ) - (b : ℤ)).natAbs

@[local fun_prop] private theorem negDigit_poly : Poly (fun t : ℕ × ℕ => negDigit t.1 t.2) :=
  Poly.natDifferenceAbs

/-- Multiply modular quaternion coordinates by natural additions and
multiplications, using the additive inverse of a reduced second-operand
coordinate for each negative term. -/
def binaryProduct (p : ProductInput) : BinaryCoords :=
  let m := p.1
  let x := p.2.1
  let y := p.2.2
  let nz := negDigit m.val
  ((x.1*y.1 + 2*x.2.1*y.2.1 + 3*x.2.2.1*y.2.2.1 + 6*x.2.2.2*nz y.2.2.2) % m.val,
   (x.1*y.2.1 + x.2.1*y.1 + 3*x.2.2.1*nz y.2.2.2 + 3*x.2.2.2*y.2.2.1) % m.val,
   (x.1*y.2.2.1 + 2*x.2.1*y.2.2.2 + x.2.2.1*y.1 + 2*x.2.2.2*nz y.2.1) % m.val,
   (x.1*y.2.2.2 + x.2.1*y.2.2.1 + x.2.2.1*nz y.2.1 + x.2.2.2*y.1) % m.val)

/-- A single bit-stack program computes the modular product, with a
polynomial bound uniform in the modulus and its binary operands. -/
theorem binaryProduct_poly : Poly binaryProduct := by
  have rem {f : ProductInput → ℕ} (hf : Poly f) :
      Poly (fun p => f p % p.1.val) := modularRemainder_poly.comp (hf.pair Poly.fst)
  unfold binaryProduct
  exact Poly.pair (rem (by fun_prop))
    (Poly.pair (rem (by fun_prop)) (Poly.pair (rem (by fun_prop))
      (rem (by fun_prop))))

/-- Extract the four natural representatives of a modular address. -/
def binaryCoords (l : ℕ) (x : Address l) : BinaryCoords :=
  (x.re.val,x.imI.val,x.imJ.val,x.imK.val)

/-- The stack program's output is exactly the canonical four-residue encoding
of the quaternion product used by the enumerator. -/
theorem binaryProduct_correct (l : ℕ) (x y : Address l) :
    binaryProduct (⟨7^l, by positivity⟩,binaryCoords l x,binaryCoords l y) =
      binaryCoords l (x*y) := by
  let n := 7^l
  have hn : 0 < n := by dsimp [n]; positivity
  let : NeZero n := ⟨hn.ne'⟩
  have minus (v : ZMod (7^l)) : (negDigit (7^l) v.val : ZMod (7^l)) = -v := by
    have hv := ZMod.val_lt v
    have hi : 0 ≤ (n : ℤ) - (v.val : ℤ) := by omega
    have hcast : (((n : ℤ) - (v.val : ℤ)).natAbs : ℤ) = (n : ℤ) - (v.val : ℤ) := by
      rw [Int.natCast_natAbs,abs_of_nonneg hi]
    have hh := congrArg (fun z : ℤ => (z : ZMod n)) hcast
    change (((n : ℤ) - (v.val : ℤ)).natAbs : ZMod n) = -v
    simpa only [Int.cast_natCast,Int.cast_sub,ZMod.natCast_self,zero_sub,ZMod.natCast_zmod_val] using hh
  have hc (a : ℕ) (z : ZMod n) (h : (a : ZMod n) = z) : a % n = z.val := by
    simpa only [ZMod.val_natCast] using congrArg ZMod.val h
  rcases x with ⟨a,b,c,d⟩
  rcases y with ⟨u,v,w,z⟩
  apply Prod.ext
  · apply hc
    simp only [binaryCoords, Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
      ZMod.natCast_zmod_val,minus,QuaternionAlgebra.mk_mul_mk]
    ring
  · apply Prod.ext
    · apply hc
      simp only [binaryCoords, Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
        ZMod.natCast_zmod_val,minus,QuaternionAlgebra.mk_mul_mk]
      ring
    · apply Prod.ext
      all_goals
        apply hc
        simp only [binaryCoords, Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
          ZMod.natCast_zmod_val,minus,QuaternionAlgebra.mk_mul_mk]
        ring

/-- The canonical binary product input has length linear in the cover depth. -/
theorem binaryProduct_input_length (l : ℕ) (x y : Address l) :
    (code ((⟨7^l, by positivity⟩, binaryCoords l x, binaryCoords l y) : ProductInput)).length
      + 1 ≤ 80*(l+1) := by
  have bits (z : ZMod (7^l)) : z.val.bits.length ≤ 3*l := by
    rw [Nat.size_eq_bits_len,Nat.size_le]
    exact residue_lt_bit_bound l z
  have bm : (7^l).bits.length ≤ 3*l+1 := by
    rw [Nat.size_eq_bits_len,Nat.size_le,pow_succ]
    have hh := Nat.pow_le_pow_left (show 7 ≤ 2^3 by decide) l
    rw [← pow_mul] at hh
    have hp : 0 < 2^(3*l) := by positivity
    omega
  simp only [binaryCoords,prod_code_length,nat_code_length]
  change 2 * (7^l).bits.length + 1 + _ + 1 ≤ _
  have b1 := bits x.re
  have b2 := bits x.imI
  have b3 := bits x.imJ
  have b4 := bits x.imK
  have b5 := bits y.re
  have b6 := bits y.imI
  have b7 := bits y.imJ
  have b8 := bits y.imK
  omega

/-- One fixed finite stack program realizes every modular multiplication in
the listing algorithm, with a polynomial bit-step bound in the cover depth.
The output is the exact coordinate encoding of the product. -/
theorem binaryProduct_bit_steps :
    ∃ p : Procedure code code binaryProduct,
      ∀ (l : ℕ) (x y : Address l), ∃ t ≤ p.bound.eval (80*(l+1)),
        Eval p.program
          (single p.input (code ((⟨7^l, by positivity⟩, binaryCoords l x, binaryCoords l y)
            : ProductInput)))
          (single p.output (code (binaryCoords l (x*y)))) t := by
  obtain ⟨p⟩ := binaryProduct_poly
  refine ⟨p,?_⟩
  intro l x y
  obtain ⟨t,ht,he⟩ := p.correct (⟨7^l, by positivity⟩, binaryCoords l x, binaryCoords l y)
  rw [binaryProduct_correct] at he
  exact ⟨t, ht.trans (p.bound.monotone (binaryProduct_input_length l x y)), he⟩

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverMotionNumerator
section
/-!
# Exact integral numerator of a deck correction

For the finite-table formula on p. 16, clearing the denominator in both the
motion and its inverse leaves a factor of `7^(2*a)`. Dividing the canonical
residue of that numerator by this factor recovers the canonical output
residue, even if an underlying integral coefficient is negative.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

/-- The quaternion inverse representative stored for a fixed low tile. -/
noncomputable def inverseRepresentative (a : ℕ) (t : Deck (1+2*a)) : Order :=
  ((baseFrame.symm ((deckTileEquiv (1+2*a) t).out)).val⁻¹ : Orderˣ).val

/-- The integral representative of the matrix correction in the base group. -/
noncomputable def correctedUnit {g : SL} {a : ℕ} (hg : Clears g a) (x : gamma 1) : gamma 1 :=
  baseFrame.symm (correction hg (baseFrame x))

/-- The numerator formula before reduction to a finite address. Both cleared
quaternions belong to a fixed motion table. -/
theorem cleared_numerator {g : SL} {a : ℕ} (hg : Clears g a) (u v : Order)
    (hu : (7:ℝ)^a • (g : Mat) = split u) (hv : (7:ℝ)^a • ((g⁻¹ : SL) : Mat) = split v)
    (x : gamma 1) :
    u * x.val.val * inverseRepresentative a (x : Deck (1+2*a)) * v =
      (7:ℤ)^(2*a) • (correctedUnit hg x).val.val := by
  let y : gamma 1 := baseFrame.symm (lowRepresentative a (baseFrame x))
  let z := correctedUnit hg x
  have he : baseFrame y = lowRepresentative a (baseFrame x) := baseFrame.apply_symm_apply _
  have hy : split ((y.val⁻¹ : Orderˣ).val) = (((lowRepresentative a (baseFrame x))⁻¹ : lattice 1) : Mat) := by
    change ((baseFrame y⁻¹ : lattice 1) : Mat) = _
    rw [map_inv,he]
  have hz : split z.val.val = ((correction hg (baseFrame x) : lattice 1) : Mat) := by
    change ((baseFrame z : lattice 1) : Mat) = _
    rw [show baseFrame z = correction hg (baseFrame x) from baseFrame.apply_symm_apply _]
  apply split_injective
  change split (u*x.val.val*(y.val⁻¹ : Orderˣ).val*v) = split ((7:ℤ)^(2*a) • z.val.val)
  rw [map_mul,map_mul,map_mul,← hu,← hv,hy,map_zsmul,← Int.cast_smul_eq_zsmul ℝ,hz]
  change (((7:ℝ)^a • (g:Mat)) * split x.val.val * _ * ((7:ℝ)^a • ((g⁻¹:SL):Mat))) =
    (((7:ℤ)^(2*a) : ℤ) : ℝ) • ((g:Mat)*(split x.val.val * _)*((g⁻¹:SL):Mat))
  push_cast
  rw [two_mul,pow_add,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul]
  congr 1
  simp only [mul_assoc]

/-- Recover a signed integral coefficient at the smaller modulus by division
of the nonnegative canonical representative at the larger modulus. -/
theorem divide_scaled_residue (d e : ℕ) (z : ℤ) :
    (((7:ℤ)^e*z : ℤ) : ZMod (7^(d+e))).val / 7^e = (z : ZMod (7^d)).val := by
  have h : (((7:ℤ)^e*z : ℤ) : ZMod (7^(d+e))).val = 7^e*(z : ZMod (7^d)).val := by
    apply Int.ofNat_inj.mp
    rw [ZMod.val_intCast,Int.natCast_mul,ZMod.val_intCast]
    push_cast
    rw [pow_add,mul_comm ((7:ℤ)^d) _,Int.mul_emod_mul_of_pos _ _ (by positivity)]
  rw [h,Nat.mul_div_cancel_left _ (by positivity)]

/-- Divide each of the four canonical numerator residues by the known
positive denominator. -/
def divideCoords (k : ℕ) (z : BinaryCoords) : BinaryCoords :=
  (z.1/k,z.2.1/k,z.2.2.1/k,z.2.2.2/k)

/-- The computed output consists of the exact four coordinates of the
geometric correction at level `d`. -/
theorem divided_numerator {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ)
    (u v : Order) (hu : (7:ℝ)^a • (g : Mat) = split u)
    (hv : (7:ℝ)^a • ((g⁻¹:SL) : Mat) = split v) (x : gamma 1) :
    let l := d+2*a
    divideCoords (7^(2*a)) (binaryCoords l
      (reduce l u * coordinates l x.val * reduce l (inverseRepresentative a (x : Deck (1+2*a))) *
        reduce l v)) = binaryCoords d (coordinates d (correctedUnit hg x).val) := by
  dsimp only
  change divideCoords _ (binaryCoords _ (reduce _ _ * reduce _ _ * reduce _ _ * reduce _ _)) = _
  rw [← map_mul,← map_mul,← map_mul]
  change divideCoords _ (binaryCoords _ (reduce _
    (u*x.val.val*inverseRepresentative a (x : Deck (1+2*a))*v))) = _
  rw [cleared_numerator hg u v hu hv x]
  unfold divideCoords binaryCoords
  exact Prod.ext (divide_scaled_residue ..)
    (Prod.ext (divide_scaled_residue ..) (Prod.ext (divide_scaled_residue ..) (divide_scaled_residue ..)))

/-- Reading the correction coordinates gives the same label as the geometric
motion table, for every valid input tile. -/
theorem correctedUnit_address {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 1 ≤ d) (x : gamma 1) :
    motionDeck hg hd (x : Deck (d+2*a)) = ((correctedUnit hg x) : Deck d) := by
  apply (deckTileEquiv d).injective
  rw [motionDeck_rep,deckTileEquiv_rep]
  exact congrArg (tile d) (baseFrame.apply_symm_apply _).symm

end Cover.Frame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverMotionTable
section
/-!
# Executable residue-table correction for a quaternion frame motion

The two cleared motion quaternions and the inverse low representatives form
fixed finite data. Given only the high-level modular address, the correction
uses a table lookup, three modular quaternion products, and exact division of
the four output coefficients. The table has no dependence on the high level.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

/-- Canonical nonnegative residue of a signed fixed-table entry. -/
def storedInt (m : ℕ) (z : ℤ) : ℕ :=
  if z < 0 then (m - z.natAbs % m) % m else z.natAbs % m

private theorem storedInt_correct (m : ℕ) (hm : 0 < m) (z : ℤ) :
    storedInt m z = (z : ZMod m).val := by
  let : NeZero m := ⟨hm.ne'⟩
  cases z with
  | ofNat n =>
    simp [storedInt,ZMod.val_natCast]
  | negSucc n =>
    have hh := Nat.mod_lt (n+1) hm
    have hneg : (Int.negSucc n : ℤ) < 0 := by omega
    simp only [storedInt,hneg,↓reduceIte,Int.natAbs_negSucc,Int.cast_negSucc]
    rw [← ZMod.val_natCast,Nat.cast_sub hh.le,ZMod.natCast_self,zero_sub,ZMod.natCast_mod]

/-- Canonical binary encoding of a fixed signed quaternion at the modulus
specified by the running instance. -/
def storedCoords (m : ℕ) (z : Order) : BinaryCoords :=
  (storedInt m z.re, storedInt m z.imI, storedInt m z.imJ, storedInt m z.imK)

/-- Stored constants reduce to the genuine quaternion residue coordinates. -/
theorem storedCoords_correct (l : ℕ) (z : Order) :
    storedCoords (7^l) z = binaryCoords l (reduce l z) := by
  simp only [storedCoords,storedInt_correct _ (show 0 < 7^l by positivity),binaryCoords,reduce,
    RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk]

/-- Restrict a four-residue address to a lower modulus. -/
def lowCoords (m : ℕ) (z : BinaryCoords) : BinaryCoords :=
  (z.1%m,z.2.1%m,z.2.2.1%m,z.2.2.2%m)

private theorem low_word {l k : ℕ} (hk : k ≤ l) (z : ℤ) :
    (z : ZMod (7^l)).val % 7^k = (z : ZMod (7^k)).val := by
  let f := ZMod.castHom (Nat.pow_dvd_pow 7 hk) (ZMod (7^k))
  rw [← ZMod.val_natCast]
  apply congrArg ZMod.val
  calc
    _ = f (((z : ZMod (7^l)).val : ℕ) : ZMod (7^l)) := (map_natCast f _).symm
    _ = _ := by rw [ZMod.natCast_zmod_val,map_intCast]

/-- Reducing the four modular coordinates recovers the coordinates at every shallower level. -/
theorem lowCoords_correct {k l : ℕ} (hk : k ≤ l) (x : Order) :
    lowCoords (7^k) (binaryCoords l (reduce l x)) = binaryCoords k (reduce k x) :=
  Prod.ext (low_word hk _) (Prod.ext (low_word hk _) (Prod.ext (low_word hk _) (low_word hk _)))

def key (l : ℕ) (v : Deck l) : BinaryCoords := binaryCoords l (deckAddress l v).val

private theorem key_injective (l : ℕ) : Function.Injective (key l) := by
  intro x y h
  apply deckAddress_injective l
  apply Units.ext
  apply QuaternionAlgebra.ext
  · exact ZMod.val_injective _ (congrArg Prod.fst h)
  · exact ZMod.val_injective _ (congrArg (fun z => z.2.1) h)
  · exact ZMod.val_injective _ (congrArg (fun z => z.2.2.1) h)
  · exact ZMod.val_injective _ (congrArg (fun z => z.2.2.2) h)

/-- The complete fixed inverse-representative table for one denominator
exponent. Its keys are canonical four-coordinate low addresses. -/
noncomputable def inverseTable (a : ℕ) : List (BinaryCoords × Order) :=
  (Finset.univ : Finset (Deck (1+2*a))).toList.map
    (fun v => (key (1+2*a) v, inverseRepresentative a v))

/-- Scan the fixed table. The fallback makes the operation total on malformed
addresses as well as on the valid quaternion tiles. -/
def lookupInverse (k : BinaryCoords) : List (BinaryCoords × Order) → Order
  | [] => 1
  | (v,g) :: tail => if k = v then g else lookupInverse k tail

private theorem lookup_map {S : Type*} (idx : S → BinaryCoords) (hidx : Function.Injective idx)
    (value : S → Order) (xs : List S) {x : S} (hx : x ∈ xs) :
    lookupInverse (idx x) (xs.map fun s => (idx s,value s)) = value x := by
  induction xs with
  | nil => simp at hx
  | cons s xs ih =>
    simp only [List.map_cons,lookupInverse]
    by_cases h : x = s
    · simp [h]
    · have hn : idx x ≠ idx s := fun he => h (hidx he)
      simpa only [hn,↓reduceIte] using ih ((List.mem_cons.mp hx).resolve_left h)

/-- Every valid tile retrieves its assigned integral low representative. -/
theorem lookupInverse_correct (a : ℕ) (v : Deck (1+2*a)) :
    lookupInverse (key (1+2*a) v) (inverseTable a) = inverseRepresentative a v :=
  lookup_map _ (key_injective _) _ _ (by simp)

/-- The four-coordinate procedure. The table and the two signed quaternions
are fixed for each motion. The varying inputs are the modulus and address. -/
def tableCorrection (a : ℕ) (u v : Order) (table : List (BinaryCoords × Order))
    (m : {n : ℕ // 0 < n}) (x : BinaryCoords) : BinaryCoords :=
  let δ := lookupInverse (lowCoords (7^(1+2*a)) x) table
  let t := binaryProduct (m, storedCoords m.val u, x)
  let r := binaryProduct (m, t, storedCoords m.val δ)
  divideCoords (7^(2*a)) (binaryProduct (m, r, storedCoords m.val v))

/-- The table calculation agrees with the matrix action for every valid input
tile and every output level of positive depth. -/
theorem tableCorrection_exact {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 1 ≤ d)
    (u v : Order) (hu : (7:ℝ)^a • (g:Mat) = split u)
    (hv : (7:ℝ)^a • ((g⁻¹:SL):Mat) = split v) (input : Deck (d+2*a)) :
    tableCorrection a u v (inverseTable a) ⟨7^(d+2*a), by positivity⟩
      (binaryCoords _ (deckAddress _ input).val) =
      binaryCoords d (deckAddress d (motionDeck hg hd input)).val := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective ((gamma (d+2*a)).subgroupOf (gamma 1)) input
  change _ = binaryCoords d (deckAddress d (motionDeck hg hd (x : Deck (d+2*a)))).val
  rw [correctedUnit_address hg hd x]
  change tableCorrection _ _ _ _ _ (binaryCoords _ (reduce _ x.val.val)) =
    binaryCoords d (coordinates d (correctedUnit hg x).val)
  unfold tableCorrection
  rw [lowCoords_correct (show 1+2*a ≤ d+2*a by omega) x.val.val]
  change divideCoords _ (binaryProduct (_, binaryProduct (_, binaryProduct
    (_, storedCoords _ u, binaryCoords _ (reduce _ x.val.val)),
    storedCoords _ (lookupInverse (key _ (x : Deck (1+2*a))) (inverseTable a))), storedCoords _ v)) = _
  rw [lookupInverse_correct,storedCoords_correct,storedCoords_correct,storedCoords_correct,
    binaryProduct_correct,binaryProduct_correct,binaryProduct_correct]
  exact divided_numerator hg d u v hu hv x

end Cover.Frame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverMotionFibers
section
/-!
# Bounded preimages of a finite-tile placement

The locality estimate in §6 can be expressed directly in tile addresses. Fix
one relative source segment. Its output tile is the motion correction times
a displacement depending only on the fixed low residue. For the same low
residue the displacement cancels. Conjugating back by the inverse motion
then bounds the number of possible input tiles by a fixed congruence index.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

private theorem lift_card (d k l : ℕ) (hl : l = d+k) (hd : 2 ≤ d) (t : Deck d) :
    (CoverDeck.fiber (deckReduction (show d ≤ l by omega)) t).card = (7^3)^k := by
  subst l
  let π := deckReduction (show d ≤ d+k by omega)
  have hs := deckReduction_surjective (show d ≤ d+k by omega)
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := π) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  change Finset.univ.card = ∑ v, (CoverDeck.fiber π v).card at hsum
  simp_rw [CoverDeck.fiber_card_eq_kernel π hs] at hsum
  simp only [Finset.card_univ,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,
    ← Nat.card_eq_fintype_card (α := Deck _),deck_card] at hsum
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hd
  have hg : tileCount (d+k) = (7^3)^k * tileCount d := by
    rw [show d+k = (n+k)+2 by omega,show d=n+2 by omega,tileCount_eq (n+k),tileCount_eq n,pow_add]
    ring
  have hp : 0 < tileCount d := by
    rw [show d=n+2 by omega,tileCount_eq n]
    exact Nat.mul_pos (by positivity) tileCount_two_bounds.1
  rw [hg] at hsum
  rw [CoverDeck.fiber_card_eq_kernel π hs t]
  exact Nat.mul_right_cancel hp ((mul_comm _ _).trans hsum.symm)

/-- Two representatives with the same low table entry and the same output
correction at depth `d+2*a` have the same input tile at depth `d`. -/
theorem same_depth_of_same_correction {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ)
    (x y : lattice 1) (hl : tile (1+2*a) x = tile (1+2*a) y)
    (ho : tile (d+2*a) (correction hg x) = tile (d+2*a) (correction hg y)) :
    tile d x = tile d y := by
  have hr : lowRepresentative a x = lowRepresentative a y := congrArg Quotient.out hl
  have h := conjugate_lattice hg.inv d ((tile_eq_iff _ _ _).mp ho)
  apply (tile_eq_iff _ _ _).mpr
  change g⁻¹*((g*((y:SL)*(lowRepresentative a y : SL)⁻¹)*g⁻¹) *
    (g*((x:SL)*(lowRepresentative a x : SL)⁻¹)*g⁻¹)⁻¹)*g⁻¹⁻¹ ∈ lattice d at h
  rw [hr] at h
  simpa only [show g⁻¹*((g*((y:SL)*(lowRepresentative a y : SL)⁻¹)*g⁻¹) *
    (g*((x:SL)*(lowRepresentative a y : SL)⁻¹)*g⁻¹)⁻¹)*g⁻¹⁻¹ = (y:SL)*(x:SL)⁻¹ by group] using h

/-- Output tile of one fixed relative pattern. The fixed table determines
the displacement from the correction tile. -/
noncomputable def placedTile {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 1 ≤ d)
    (offset : Deck (1+2*a) → Deck (d+2*a)) (x : Deck (d+2*a+2*a)) : Deck (d+2*a) :=
  motionDeck hg (show 1 ≤ d+2*a by omega) x *
    offset (deckReduction (show 1+2*a ≤ d+2*a+2*a by omega) x)

private theorem coarse_of_same_placement {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 1 ≤ d)
    (offset : Deck (1+2*a) → Deck (d+2*a)) (x y : Deck (d+2*a+2*a))
    (hl : deckReduction (show 1+2*a ≤ d+2*a+2*a by omega) x =
      deckReduction (show 1+2*a ≤ d+2*a+2*a by omega) y)
    (ho : placedTile hg hd offset x = placedTile hg hd offset y) :
    deckReduction (show d ≤ d+2*a+2*a by omega) x =
      deckReduction (show d ≤ d+2*a+2*a by omega) y := by
  unfold placedTile at ho
  rw [hl] at ho
  have he := mul_right_cancel ho
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective ((gamma _).subgroupOf (gamma 1)) x
  obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective ((gamma _).subgroupOf (gamma 1)) y
  have hl' := congrArg (deckTileEquiv (1+2*a)) hl
  change tile _ (baseFrame u) = tile _ (baseFrame v) at hl'
  have ho' := congrArg (deckTileEquiv (d+2*a)) he
  change deckTileEquiv _ (motionDeck hg _ (u : Deck (d+2*a+2*a))) =
    deckTileEquiv _ (motionDeck hg _ (v : Deck (d+2*a+2*a))) at ho'
  rw [motionDeck_rep,motionDeck_rep] at ho'
  exact (deckTileEquiv d).injective (same_depth_of_same_correction hg d _ _ hl' ho')

/-- The inverse-image multiplicity of a relative segment's output tile is
bounded independently of the output level. The factor `tileCount (1+2*a)`
counts low table keys, and `343^(4*a)` counts all high lifts after the
inverse-conjugation calculation. -/
theorem placedTile_fiber_bound {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 2 ≤ d)
    (offset : Deck (1+2*a) → Deck (d+2*a)) (t : Deck (d+2*a)) :
    (CoverDeck.fiber (placedTile hg (by omega) offset) t).card ≤
      tileCount (1+2*a) * (7^3)^(4*a) := by
  let P := placedTile hg (show 1 ≤ d by omega) offset
  let L := deckReduction (show 1+2*a ≤ d+2*a+2*a by omega)
  let Q := deckReduction (show d ≤ d+2*a+2*a by omega)
  let S := CoverDeck.fiber P t
  have hh (v : Deck (1+2*a)) : (S.filter (fun x => L x = v)).card ≤ (7^3)^(4*a) := by
    by_cases h : (S.filter (fun x => L x = v)).Nonempty
    · obtain ⟨x,hx⟩ := h
      have sub : S.filter (fun y => L y = v) ⊆ CoverDeck.fiber Q (Q x) := by
        intro y hy
        obtain ⟨sy,ly⟩ := Finset.mem_filter.mp hy
        obtain ⟨sx,lx⟩ := Finset.mem_filter.mp hx
        have he := coarse_of_same_placement hg (by omega) offset y x (ly.trans lx.symm)
          ((Finset.mem_filter.mp sy).2.trans (Finset.mem_filter.mp sx).2.symm)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
      refine (Finset.card_le_card sub).trans_eq ?_
      exact lift_card d (4*a) (d+2*a+2*a) (by omega) hd (Q x)
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  have hs := Finset.card_eq_sum_card_fiberwise (f := L) (s := S) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  change S.card ≤ _
  rw [hs]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,
    ← Nat.card_eq_fintype_card (α := Deck _),deck_card] using
      Finset.sum_le_sum (s := Finset.univ) (fun v _ => hh v)

end Cover.Frame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverMotionProgram
section
/-!
# Bit implementation of the finite quaternion motion table

A fixed positive denominator and a finite table of signed integral entries
are compiled into one stack program. On input the cover depth and four binary
address fields, the program evaluates the exact correction using polynomially
many bit steps in the depth. The output fields are canonical residues.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open RationalHitting RationalHitting.StackLanguage Function

abbrev Modulus := {n : ℕ // 0 < n}

private def quotientRoutine : Program (Fin 10) := .seq divide (.seq (clear 0) (clear 5))

private theorem eval_quotient (a m : ℕ) (hm : 0 < m) :
    ∃ t ≤ 400*(a.bits.length+m.bits.length+1)^2,
      Eval quotientRoutine (both (0 : Fin 10) 5 a.bits m.bits) (single 7 (a/m).bits) t := by
  let s := both (0 : Fin 10) 5 a.bits m.bits
  obtain ⟨t,ht,he⟩ := eval_divide s (by simp [s,divScratch,both,single])
    (by simp [s,both,single]) (by simp [s,both,single]) (by simpa [s] using hm)
  simp only [s,both_first (by decide : (0 : Fin 10) ≠ 5),both_second,wordValue_bits] at ht he
  let u := update (update s 0 (a%m).bits) 7 (a/m).bits
  let v := update u 0 []
  have hc := Eval.seq he (Eval.seq (eval_clear 0 u) (eval_clear 5 v))
  have hend : update v 5 [] = single 7 (a/m).bits := by
    funext k
    by_cases h0 : k = 0 <;> by_cases h5 : k = 5 <;> by_cases h7 : k = 7 <;>
      simp_all [v,u,s,both,single]
  rw [hend] at hc
  refine ⟨_,?_,hc⟩
  simp [v,u,s]
  have hq := nat_bits_mono (Nat.mod_le a m)
  have hprod : (a.bits.length+1)*(m.bits.length+1) ≤
      (a.bits.length+m.bits.length+1)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  nlinarith only [ht,hprod,hq,Nat.zero_le a.bits.length,Nat.zero_le m.bits.length,
    Nat.zero_le (a.bits.length^2),Nat.zero_le (m.bits.length^2)]

/-- Binary long division by a positive denominator is polynomial-time on the stack machine. -/
theorem quotient_poly : Poly (fun p : ℕ × Modulus => p.1/p.2.val) := by
  refine ⟨Procedure.fromBinary quotientRoutine 0 5 7 (by decide)
    (400*TimeBound.variable^2) ?_ ?_⟩
  · intro a b
    change ∃ t ≤ 400*(a.bits.length+b.val.bits.length+1)^2,
      Eval quotientRoutine (both 0 5 a.bits b.val.bits) (single 7 (a/b.val).bits) t
    exact eval_quotient a b.val b.2
  · intro a b
    have h := nat_bits_mono (Nat.div_le_self a b.val)
    change (a/b.val).bits.length ≤ 400*(a.bits.length+b.val.bits.length+1)^2
    have hh : a.bits.length+b.val.bits.length+1 ≤ (a.bits.length+b.val.bits.length+1)^2 :=
      Nat.le_self_pow (by decide) _
    omega

private theorem positive_remainder {A : Type} [Coding A] {f : A → ℕ} {m : A → Modulus}
    (hf : Poly f) (hm : Poly m) : Poly (fun a => f a % (m a).val) :=
  modularRemainder_poly.comp (hf.pair hm)

private theorem storedInt_poly (z : ℤ) : Poly (fun m : Modulus => storedInt m.val z) := by
  have hr : Poly (fun m : Modulus => z.natAbs%m.val) :=
    positive_remainder (StackLanguage.Poly.const _) Poly.id
  by_cases hz : z < 0
  · have hd := Poly.natDifferenceAbs.comp ((Poly.subtypeVal _).pair hr)
    have hs : Poly (fun m : Modulus => m.val - z.natAbs%m.val) := hd.of_eq (by
      intro m
      have h := Nat.mod_lt z.natAbs m.2
      have he : ((m.val - z.natAbs%m.val : ℕ) : ℤ) = (m.val:ℤ) - (z.natAbs%m.val:ℕ) :=
        Nat.cast_sub h.le
      rw [← he,Int.natAbs_natCast])
    simpa only [storedInt,hz,↓reduceIte] using positive_remainder hs Poly.id
  · simpa only [storedInt,hz,↓reduceIte] using hr

private theorem storedCoords_poly (z : Order) : Poly (fun m : Modulus => storedCoords m.val z) :=
  (storedInt_poly _).pair ((storedInt_poly _).pair ((storedInt_poly _).pair (storedInt_poly _)))

private theorem lowCoords_poly (m : Modulus) : Poly (lowCoords m.val) := by
  have cut {f : BinaryCoords → ℕ} (hf : Poly f) : Poly (fun z => f z % m.val) :=
    positive_remainder hf (StackLanguage.Poly.const m)
  exact (cut Poly.fst).pair ((cut (by fun_prop)).pair ((cut (by fun_prop)).pair (cut (by fun_prop))))

private theorem coord_eq_poly (v : BinaryCoords) : Poly (fun z : BinaryCoords => decide (z = v)) := by
  have bit {f : BinaryCoords → ℕ} (hf : Poly f) (n : ℕ) : Poly (fun z => decide (f z = n)) :=
    (Poly.natZero.comp (Poly.natDifferenceAbs.comp (hf.pair (StackLanguage.Poly.const n)))).of_eq (by intro z; simp [sub_eq_zero])
  have conj {f g : BinaryCoords → Bool} (hf : Poly f) (hg : Poly g) :
      Poly (fun x => f x && g x) := Poly.boolAnd.comp (hf.pair hg)
  have h := conj (bit Poly.fst v.1) (conj (bit (f := fun x => x.2.1) (by fun_prop) v.2.1)
    (conj (bit (f := fun x => x.2.2.1) (by fun_prop) v.2.2.1)
      (bit (f := fun x => x.2.2.2) (by fun_prop) v.2.2.2)))
  apply h.of_eq
  rintro ⟨a,b,c,d⟩
  rcases v with ⟨u,v,w,z⟩
  by_cases ha : a=u <;> by_cases hb : b=v <;> by_cases hc : c=w <;> by_cases hd : d=z <;> simp [ha,hb,hc,hd]

private theorem lookup_poly (table : List (BinaryCoords × Order)) :
    Poly (fun p : Modulus × BinaryCoords => storedCoords p.1.val (lookupInverse p.2 table)) := by
  induction table with
  | nil => exact (storedCoords_poly 1).comp Poly.fst
  | cons e t ih =>
    apply (Poly.cond ((coord_eq_poly e.1).comp Poly.snd) ((storedCoords_poly e.2).comp Poly.fst)
      ih).of_eq
    intro p
    by_cases h : p.2 = e.1 <;> simp [lookupInverse,h]

private theorem divideCoords_poly (m : Modulus) : Poly (divideCoords m.val) := by
  have cut {f : BinaryCoords → ℕ} (hf : Poly f) : Poly (fun z => f z / m.val) :=
    quotient_poly.comp (hf.pair (StackLanguage.Poly.const m))
  exact (cut Poly.fst).pair ((cut (by fun_prop)).pair ((cut (by fun_prop)).pair (cut (by fun_prop))))

/-- A binary polynomial-time stack procedure evaluates the entire fixed table,
including signed constant reduction, lookup, multiplication and division. -/
theorem tableCorrection_poly (a : ℕ) (u v : Order) (t : List (BinaryCoords × Order)) :
    Poly (fun p : Modulus × BinaryCoords => tableCorrection a u v t p.1 p.2) := by
  have prod {f h : Modulus × BinaryCoords → BinaryCoords} (hf : Poly f) (hh : Poly h) :
      Poly (fun p => binaryProduct (p.1, f p, h p)) :=
    binaryProduct_poly.comp (Poly.fst.pair (hf.pair hh))
  have hi := (lookup_poly t).comp (Poly.fst.pair ((lowCoords_poly ⟨7^(1+2*a),by positivity⟩).comp Poly.snd))
  exact (divideCoords_poly ⟨7^(2*a),by positivity⟩).comp
    (prod (prod (prod ((storedCoords_poly u).comp Poly.fst) Poly.snd) hi)
      ((storedCoords_poly v).comp Poly.fst))

private theorem high_modulus_poly (a : ℕ) :
    Poly (fun d : Unary => (⟨7^(d.val+2*a), by positivity⟩ : Modulus)) := by
  have hp : Poly (fun d : Unary => (7:ℤ)^d.val) := Poly.intPow.comp ((StackLanguage.Poly.const 7).pair Poly.id)
  have hn : Poly (fun d : Unary => (7:ℕ)^d.val) :=
    (Poly.intAbs.comp hp).of_eq (by intro d; simp)
  have h := Poly.natMul.comp (hn.pair (StackLanguage.Poly.const (7^(2*a))))
  exact (h.of_eq (by intro d; exact (pow_add 7 d.val (2*a)).symm)).subtypeMk
    (fun _ => by positivity)

/-- Input to the running machine consists solely of the output depth and the
four binary coordinates of the input tile. -/
def correctionAt (a : ℕ) (u v : Order) (t : List (BinaryCoords × Order))
    (input : Unary × BinaryCoords) : BinaryCoords :=
  tableCorrection a u v t ⟨7^(input.1.val+2*a), by positivity⟩ input.2

private theorem correctionAt_poly (a : ℕ) (u v : Order) (t : List (BinaryCoords × Order)) :
    Poly (correctionAt a u v t) := by
  let next (i : Unary × BinaryCoords) : Modulus × BinaryCoords :=
    (⟨7^(i.1.val+2*a),by positivity⟩,i.2)
  have step : Poly next := Poly.pair ((high_modulus_poly a).comp Poly.fst) Poly.snd
  have h := (tableCorrection_poly a u v t).comp step
  exact h.of_eq (fun _ => rfl)

/-- The unary depth and the four modular coordinates fit in the linear motion-input budget. -/
theorem motionDeck_input_length (d a : ℕ) (x : Address (d+2*a)) :
    (code ((⟨d⟩,binaryCoords (d+2*a) x) : Unary × BinaryCoords)).length+1 ≤
      30*(d+2*a+1) := by
  have bits (z : ZMod (7^(d+2*a))) : z.val.bits.length ≤ 3*(d+2*a) := by
    rw [Nat.size_eq_bits_len,Nat.size_le]
    exact residue_lt_bit_bound _ z
  simp only [binaryCoords,prod_code_length,unary_code_length,nat_code_length]
  have b1 := bits x.re
  have b2 := bits x.imI
  have b3 := bits x.imJ
  have b4 := bits x.imK
  omega

/-- For a fixed finite motion, one finite stack program computes the exact
deck correction from the varying depth and modular input address in a
polynomial number of bit steps. -/
theorem motionDeck_bit_steps {g : SL} {a : ℕ} (hg : Clears g a) :
    ∃ (u v : Order) (p : Procedure code code (correctionAt a u v (inverseTable a))),
      ∀ (d : ℕ) (hd : 1 ≤ d) (x : Deck (d+2*a)), ∃ n ≤ p.bound.eval (30*(d+2*a+1)),
        Eval p.program
          (single p.input (code ((⟨d⟩,binaryCoords _ (deckAddress _ x).val) : Unary × BinaryCoords)))
          (single p.output (code (binaryCoords d (deckAddress d (motionDeck hg hd x)).val))) n := by
  obtain ⟨u,hu⟩ := hg.1
  obtain ⟨v,hv⟩ := hg.2
  obtain ⟨p⟩ := correctionAt_poly a u v (inverseTable a)
  refine ⟨u,v,p,?_⟩
  intro d hd x
  obtain ⟨n,hn,he⟩ := p.correct (⟨d⟩,binaryCoords _ (deckAddress _ x).val)
  rw [show correctionAt a u v (inverseTable a) (⟨d⟩,binaryCoords _ (deckAddress _ x).val) =
    binaryCoords _ (deckAddress _ (motionDeck hg hd x)).val from
      tableCorrection_exact hg hd u v hu hv x] at he
  exact ⟨n,hn.trans (p.bound.monotone (motionDeck_input_length d a _)),he⟩

end Cover.Frame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverRelativePlacement
section
/-!
# Relative position tables for moving whole networks

Normalize the position of a frame into the tie-resolved base tile, retaining
its direction. One finite table, indexed by the low residue and relative
segment type, gives the new relative frame and an integral tile carry. The
modular correction supplies the other factor of the output tile address.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open UpperHalfPlane Set BorderVNP.Hecke

/-- Unique quaternion moving a position into the tie-resolved base tile. -/
noncomputable def toBaseTile (z : UpperHalfPlane) : gamma 1 :=
  (existsUnique_mem_planeTile 0 z).exists.choose

/-- The chosen quaternion puts the position in the exact tile. -/
theorem toBaseTile_mem (z : UpperHalfPlane) : gammaSL 1 (toBaseTile z) • z ∈ planeTile 0 :=
  (existsUnique_mem_planeTile 0 z).exists.choose_spec

/-- Multiplying a position by a lattice element changes its normalization by the inverse element. -/
theorem toBaseTile_smul (b : gamma 1) (z : UpperHalfPlane) :
    toBaseTile (gammaSL 1 b • z) = toBaseTile z * b⁻¹ := by
  apply (existsUnique_mem_planeTile 0 (gammaSL 1 b • z)).unique (toBaseTile_mem _)
  rw [map_mul, map_inv, mul_smul, inv_smul_smul]
  exact toBaseTile_mem z

/-- Representative retaining the actual direction after translating the position into the base tile. -/
noncomputable def relativeFrame (x : SL) : SL := gammaSL 1 (toBaseTile (x • I)) * x

/-- Integral tile carry of a frame. -/
noncomputable def frameCarry (x : SL) : gamma 1 := (toBaseTile (x • I))⁻¹

/-- Recover the exact frame from the carry and its representative, including on seams. -/
theorem carry_mul_relative (x : SL) : gammaSL 1 (frameCarry x) * relativeFrame x = x := by
  simp [frameCarry, relativeFrame]

/-- The relative frame lies over the position tile. -/
theorem relativeFrame_mem (x : SL) : relativeFrame x • I ∈ planeTile 0 := by
  rw [relativeFrame,mul_smul]
  exact toBaseTile_mem _

/-- An integral deck translation changes only the tile address. -/
theorem relativeFrame_translate (b : gamma 1) (x : SL) :
    relativeFrame (gammaSL 1 b * x) = relativeFrame x := by
  simp [relativeFrame, mul_smul, toBaseTile_smul, mul_assoc]

/-- Carries transform by the same integral translation as the full frame. -/
theorem frameCarry_translate (b : gamma 1) (x : SL) :
    frameCarry (gammaSL 1 b * x) = b * frameCarry x := by
  simp [frameCarry, mul_smul, toBaseTile_smul]

/-- Low-key table for a fixed relative type. Its frame data are independent of the depth. -/
noncomputable def movedLowFrame (g : SL) {a : ℕ} (low : Deck (1+2*a)) (frame : SL) : SL :=
  g * ((deckTileEquiv (1+2*a) low).out : SL) * frame

private theorem moved_low_factor {g : SL} {a : ℕ} (hg : Clears g a) (b : gamma 1) (frame : SL) : g * (gammaSL 1 b * frame) = gammaSL 1 (baseFrame.symm (correction hg (baseFrame b))) *
      movedLowFrame g (b : Deck (1+2*a)) frame := by
    change g * (gammaSL 1 b * frame) = (baseFrame (baseFrame.symm (correction hg (baseFrame b))) : SL) *
      (g * (lowRepresentative a (baseFrame b) : SL) * frame)
    rw [baseFrame.apply_symm_apply, ← mul_assoc (correction hg (baseFrame b) : SL), correction_formula, mul_assoc]
    rfl

/-- The relative frame after motion is exactly the low-table representative. -/
theorem moved_relative_eq {g : SL} {a : ℕ} (hg : Clears g a) (b : gamma 1) (frame : SL) :
    relativeFrame (g * (gammaSL 1 b * frame)) =
      relativeFrame (movedLowFrame g (b : Deck (1+2*a)) frame) := by
  rw [moved_low_factor hg b frame, relativeFrame_translate]

/-- The low table supplies a finite displacement; the modular correction accounts for
the remaining high digits. Together they give the actual output tile of every frame. -/
theorem moved_carry_eq {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 1 ≤ d)
    (b : gamma 1) (frame : SL) :
    (frameCarry (g * (gammaSL 1 b * frame)) : Deck (d+2*a)) =
      placedTile hg hd (fun low => (frameCarry (movedLowFrame g low frame) : Deck (d+2*a)))
        (b : Deck (d+2*a+2*a)) := by
  rw [moved_low_factor hg b frame, frameCarry_translate, QuotientGroup.mk_mul, placedTile]
  congr 1

/-- Finite relative-type catalogs are closed under a fixed finite motion list,
uniformly over all deep levels and all tile addresses. -/
theorem finite_relative_catalog {a : ℕ} {M T : Type*} [Finite M] [Finite T]
    (motion : M → SL) (hg : ∀ i, Clears (motion i) a) (typeFrame : T → SL) :
    ∃ S : Set SL, S.Finite ∧ ∀ i t (b : gamma 1),
      relativeFrame (motion i * (gammaSL 1 b * typeFrame t)) ∈ S := by
  let f (v : M × Deck (1+2*a) × T) := relativeFrame (movedLowFrame (motion v.1) v.2.1 (typeFrame v.2.2))
  refine ⟨range f,finite_range f,?_⟩
  intro i t b
  exact ⟨(i,(b : Deck (1+2*a)),t),(moved_relative_eq (hg i) b (typeFrame t)).symm⟩

end Cover.Frame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverRelativeChart
section
/-!
# Recovering the actual relative frame from the quotient

The chosen representative lies over the exact position tile. On the image of
the tile interior the choice is locally continuous. This open set has full
quotient Haar mass, and its representative coordinates have the required
product law.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open UpperHalfPlane Set MeasureTheory Filter Hecke
open scoped Topology

/-- The tie-resolved representative of a frame coset. -/
noncomputable def quotientRepresentative : Cosets (lattice 1) → SL :=
  Quotient.lift relativeFrame fun x y h => by
    obtain ⟨b,hb⟩ := QuotientGroup.rightRel_apply.mp h
    have he : y = gammaSL 1 b * x := by rw [hb]; group
    rw [he,relativeFrame_translate]

/-- A representative already over the chosen base tile is fixed by normalization. -/
theorem relativeFrame_fixed {x : SL} (hx : x • I ∈ planeTile 0) : relativeFrame x = x := by
  have h1 : toBaseTile (x • I) = 1 := (existsUnique_mem_planeTile 0 _).unique
    (toBaseTile_mem _) (by simpa using hx)
  simp [relativeFrame,h1]

/-- The representative is Borel on the whole quotient, including the tie choices. -/
theorem quotientRepresentative_measurable : Measurable quotientRepresentative := by
  apply measurable_from_quotient.mpr
  change Measurable relativeFrame
  apply Measurable.mul _ measurable_id
  let A (b : gamma 1) := {x : SL | gammaSL 1 b • (x • I) ∈ planeTile 0}
  have hA (b : gamma 1) : MeasurableSet (A b) := (planeTile_measurable 0).preimage
    (show Continuous (fun x : SL => gammaSL 1 b • (x • I)) by fun_prop).measurable
  intro S hS
  have h : (fun x : SL => gammaSL 1 (toBaseTile (x • I))) ⁻¹' S =
      ⋃ b : {b : gamma 1 // gammaSL 1 b ∈ S}, A b := by
    ext x
    constructor
    · intro hx
      exact mem_iUnion.mpr ⟨⟨toBaseTile (x • I),hx⟩,toBaseTile_mem _⟩
    · intro hx
      obtain ⟨b,hb⟩ := mem_iUnion.mp hx
      have he := (existsUnique_mem_planeTile 0 _).unique (toBaseTile_mem _) hb
      change gammaSL 1 (toBaseTile (x • I)) ∈ S
      rw [he]
      exact b.property
  change MeasurableSet ((fun x : SL => gammaSL 1 (toBaseTile (x • I))) ⁻¹' S)
  rw [h]
  exact MeasurableSet.iUnion fun b => hA b

/-- Representative coordinates vary continuously at every frame over the tile interior. -/
theorem quotientRepresentative_continuousAt {x : SL} (hx : x • I ∈ interior (planeTile 0)) :
    ContinuousAt quotientRepresentative (coset (lattice 1) x) := by
  apply (coset_openQuotient (lattice 1)).continuousAt_comp_iff.mp
  apply continuousAt_id.congr
  filter_upwards [(show Continuous (fun x : SL => x • I) by fun_prop).continuousAt
    (isOpen_interior.mem_nhds hx)] with y hy
  exact (relativeFrame_fixed (interior_subset hy)).symm

/-- The normalized quotient law over the base position tile. -/
noncomputable def baseHaar : Measure (Cosets (lattice 1)) :=
  tileHaar (lattice 1) (((volume : Measure UpperHalfPlane) (planeTile 0))⁻¹ • frameVolume)
    (positionFrameTile 0)

instance baseHaar_probability : IsProbabilityMeasure baseHaar :=
  tileHaar_probability 1 _ (positionFrameTile_mass 0)

instance baseHaar_openPos : baseHaar.IsOpenPosMeasure := by
  have hn := Measure.IsHaarMeasure.smul frameVolume
    (ENNReal.inv_ne_zero.mpr (planeTile_volume_ne_top 0))
    (ENNReal.inv_ne_top.mpr (planeTile_volume_ne_zero 0))
  exact tileHaar_openPos 1 _ (exact_position_frame_tile 0).1 (exact_position_frame_tile 0).2

private theorem positionLaw_ae_interior : ∀ᵐ p ∂positionLaw 0, p ∈ interior (planeTile 0) := by
  have hmem : ∀ᵐ p ∂positionLaw 0, p ∈ planeTile 0 :=
    Measure.ae_smul_measure (ae_restrict_mem (planeTile_measurable 0)) _
  have hnull : positionLaw 0 (frontier (planeTile 0)) = 0 := by
    apply le_antisymm _ bot_le
    apply (positionLaw_le 0 _).trans
    simp [Epoch.planeTile_frontier_null]
  filter_upwards [hmem,measure_eq_zero_iff_ae_notMem.mp hnull] with p hp hn
  exact (mem_interior_iff_notMem_frontier hp).mpr hn

/-- Normalization is continuous almost everywhere for the actual invariant quotient measure. -/
theorem quotientRepresentative_ae_continuous : ∀ᵐ x ∂baseHaar, ContinuousAt quotientRepresentative x := by
  let U := coset (lattice 1) '' (fun x : SL => x • I) ⁻¹' interior (planeTile 0)
  have hu : IsOpen U := (coset_openQuotient (lattice 1)).isOpenMap _
    (isOpen_interior.preimage (by fun_prop))
  have h : ∀ᵐ x ∂baseHaar, x ∈ U := by
    rw [baseHaar,quotient_frame_disintegration]
    apply (ae_map_iff ((coset_openQuotient (lattice 1)).continuous.comp frameCoordinates.symm.continuous).measurable.aemeasurable (p := fun q => q ∈ U) hu.measurableSet).mpr
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae positionLaw_ae_interior] with p hp
    refine ⟨frameCoordinates.symm p,?_,rfl⟩
    change (p.1.toSL2R * spin p.2) • I ∈ interior (planeTile 0)
    simpa [mul_smul,spin_fixes_I] using hp
  filter_upwards [h] with q hq
  obtain ⟨x,hx,rfl⟩ := hq
  exact quotientRepresentative_continuousAt hx

/-- Recovering position and rotation from a random quotient frame gives exactly
the independent normalized position and angular Haar laws. -/
theorem quotient_coordinates_preserving :
    MeasurePreserving (frameCoordinates ∘ quotientRepresentative) baseHaar
      ((positionLaw 0).prod Epoch.angularHaar) := by
  refine ⟨frameCoordinates.continuous.measurable.comp quotientRepresentative_measurable,?_⟩
  rw [baseHaar,quotient_frame_disintegration,Measure.map_map
    (frameCoordinates.continuous.measurable.comp quotientRepresentative_measurable)
    ((coset_openQuotient _).continuous.comp frameCoordinates.symm.continuous).measurable]
  have he : (frameCoordinates ∘ quotientRepresentative) ∘ (coset (lattice 1) ∘ frameCoordinates.symm)
      =ᵐ[(positionLaw 0).prod Epoch.angularHaar] id := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae positionLaw_ae_interior] with p hp
    change frameCoordinates (relativeFrame (frameCoordinates.symm p)) = p
    rw [relativeFrame_fixed, frameCoordinates.apply_symm_apply]
    change (p.1.toSL2R * spin p.2) • I ∈ planeTile 0
    simpa [mul_smul,spin_fixes_I] using interior_subset hp
  rw [Measure.map_congr he, Measure.map_id]

end Cover.Frame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverSiteRounding
section
/-!
# Rounding endpoints to sites of the congruence quotient

The chosen Borel base tile resolves seams before passing to finite covers.
Each point has an equivariant integral address and a position relative to
its tile. If the sites of two nearby points differ, a closest lift of the
second point, translated by the address of the first, leaves the base tile.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix Set UpperHalfPlane MeasureTheory
open scoped ENNReal

def includeLevel (d : ℕ) : gamma (d+1) →* gamma 1 :=
  Subgroup.inclusion (gamma_le_one d)

theorem project_includeLevel (d : ℕ) (a : gamma (d+1)) :
    ((includeLevel d a : gamma 1) : Deck (d+1)) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr a.property

/-- The deck address of the tile containing the point of the level-`d+1` surface. -/
noncomputable def surfaceAddress (d : ℕ) : Surface (d+1) → Deck (d+1) :=
  Quotient.lift (fun z => ((Frame.toBaseTile z)⁻¹ : gamma 1)) (by
    rintro x _ ⟨a,rfl⟩
    change ((Frame.toBaseTile x)⁻¹ : Deck (d+1)) =
      (((Frame.toBaseTile (gammaSL 1 (includeLevel d a) • x))⁻¹ : gamma 1) : Deck (d+1))
    rw [Frame.toBaseTile_smul,_root_.mul_inv_rev,inv_inv]
    simp only [QuotientGroup.mk_mul, project_includeLevel, one_mul, QuotientGroup.mk_inv])

/-- The position in the base tile relative to the deck address. -/
noncomputable def relativePosition (d : ℕ) : Surface (d+1) → ℍ :=
  Quotient.lift (fun z => gammaSL 1 (Frame.toBaseTile z) • z) (by
    rintro x _ ⟨a,rfl⟩
    change _ = gammaSL 1 (Frame.toBaseTile (gammaSL 1 (includeLevel d a) • x)) •
      (gammaSL 1 (includeLevel d a) • x)
    rw [Frame.toBaseTile_smul,map_mul,map_inv,mul_smul,inv_smul_smul])

/-- The chosen representative for any point of the quotient lies in the canonical tile. -/
theorem relativePosition_mem (d : ℕ) (x : Surface (d+1)) : relativePosition d x ∈ planeTile 0 := by
  rcases x with ⟨x⟩
  exact Frame.toBaseTile_mem x

/-- The site belonging to a given deck address. -/
noncomputable def deckSite (d : ℕ) : Deck (d+1) → Surface (d+1) :=
  Quotient.lift (fun a : gamma 1 => projectPoint (d+1) (gammaSL 1 a • I)) (by
    intro a b h
    have h' := QuotientGroup.leftRel_apply.mp h
    have h'' : b.val * a.val⁻¹ ∈ gamma (d+1) := (gammaNormal _).mem_comm h'
    let c : gamma (d+1) := ⟨_, h''⟩
    apply Quotient.sound
    refine ⟨c,?_⟩
    change gammaSL 1 (b*a⁻¹) • (gammaSL 1 a • I) = _
    simp [mul_smul])

/-- Round a surface endpoint to its tile's distinguished site. -/
noncomputable def roundedSite (d : ℕ) (x : Surface (d+1)) : Surface (d+1) :=
  deckSite d (surfaceAddress d x)

/-- Distinct endpoint sites force a point outside the canonical tile at distance no
greater than the segment length from the first endpoint's relative position. -/
theorem exists_outside_of_rounding {d : ℕ} {x y : Surface (d+1)} {r : ℝ}
    (hr : dist x y ≤ r) (hne : roundedSite d x ≠ roundedSite d y) :
    ∃ v : ℍ, v ∉ planeTile 0 ∧ dist (relativePosition d x) v ≤ r := by
  rcases x with ⟨x⟩
  rcases y with ⟨y⟩
  obtain ⟨a,ha⟩ := orbitDistance_attained (d+1) x y
  let w := gammaSL (d+1) a • y
  let u := Frame.toBaseTile x
  refine ⟨gammaSL 1 u • w, ?_, ?_⟩
  · intro hw
    have hu : Frame.toBaseTile w = u :=
      (existsUnique_mem_planeTile 0 w).unique (Frame.toBaseTile_mem w) hw
    have he : projectPoint (d+1) y = projectPoint (d+1) w := Quotient.sound ⟨a,rfl⟩
    apply hne
    change roundedSite d (projectPoint (d+1) x) = roundedSite d (projectPoint (d+1) y)
    rw [he]
    change deckSite d (((Frame.toBaseTile x)⁻¹ : gamma 1) : Deck (d+1)) =
      deckSite d (((Frame.toBaseTile w)⁻¹ : gamma 1) : Deck (d+1))
    rw [hu]
  · change dist (gammaSL 1 u • x) (gammaSL 1 u • w) ≤ r
    rw [dist_smul, ← ha]
    exact hr

/-- A single measurable test for a given radius covers every distinct-site rounding
event, simultaneously for all congruence levels. Its area grows at most linearly. -/
theorem surface_rounding_test : ∃ C ≥ (0 : ℝ), ∀ r > (0 : ℝ), 4*r ≤ 1 →
    ∃ S : Set ℍ, IsOpen S ∧ volume (frontier S) = 0 ∧ volume S ≤ ENNReal.ofReal (C*r) ∧
      ∀ d (x y : Surface (d+1)), dist x y ≤ r → roundedSite d x ≠ roundedSite d y →
        relativePosition d x ∈ S := by
  obtain ⟨C,hC,hs⟩ := Epoch.exists_planeTile_rounding_test 0
  refine ⟨C,hC,?_⟩
  intro r hr hr'
  obtain ⟨S,ho,hn,hm,hcover⟩ := hs r hr hr'
  refine ⟨S,ho,hn,hm,?_⟩
  intro d x y hxy hne
  obtain ⟨v,hv,hd⟩ := exists_outside_of_rounding hxy hne
  exact hcover _ (relativePosition_mem _ _) v (fun h => hv (interior_subset h)) hd

/-- There is one finite list of allowed site moves for every cover level. It covers
rounding of all pairs at distance at most a fixed radius. -/
theorem finite_rounding_moves (h : ℝ) : ∃ (R : ℝ) (M : Finset (gamma 1)), 0 ≤ R ∧
    (∀ a ∈ M, dist I (gammaSL 1 a • I) ≤ 2*R+h) ∧
    ∀ d (x y : Surface (d+1)), dist x y ≤ h →
      ∃ a ∈ M, surfaceAddress d y = surfaceAddress d x * (a : Deck (d+1)) := by
  classical
  obtain ⟨R,hR,hbound⟩ := dirichlet_bounded 1
  let B := Metric.closedBall I (2*R+h)
  let hm := finite_sites 1 (ProperSpace.isCompact_closedBall I (2*R+h))
  refine ⟨R,hm.toFinset,hR,?_,?_⟩
  · intro a ha
    rw [dist_comm]
    exact hm.mem_toFinset.mp ha
  · rintro d ⟨x⟩ ⟨y⟩ hxy
    obtain ⟨u,hu⟩ := orbitDistance_attained (d+1) x y
    let w := gammaSL (d+1) u • y
    let b := Frame.toBaseTile x
    let c := Frame.toBaseTile w
    have hw : projectPoint (d+1) y = projectPoint (d+1) w := Quotient.sound ⟨u,rfl⟩
    have hb : dist (gammaSL 1 b • x) I ≤ R := hbound (Frame.toBaseTile_mem x).1
    have hc : dist (gammaSL 1 c • w) I ≤ R := hbound (Frame.toBaseTile_mem w).1
    have he : dist (gammaSL 1 b • w) (gammaSL 1 b • x) ≤ h := by
      rw [dist_smul,dist_comm]
      exact hu ▸ hxy
    refine ⟨b*c⁻¹,hm.mem_toFinset.mpr ?_,?_⟩
    · change dist (gammaSL 1 (b*c⁻¹) • I) I ≤ 2*R+h
      have e : dist (gammaSL 1 (b*c⁻¹) • I) (gammaSL 1 b • w) ≤ R := by
        rw [map_mul,map_inv,mul_smul,dist_smul,← dist_smul (gammaSL 1 c),smul_inv_smul,dist_comm]
        exact hc
      linarith [dist_triangle (gammaSL 1 (b*c⁻¹) • I) (gammaSL 1 b • w) (gammaSL 1 b • x),
        dist_triangle (gammaSL 1 (b*c⁻¹) • I) (gammaSL 1 b • x) I]
    · change surfaceAddress d (projectPoint (d+1) y) = _
      rw [hw]
      change ((c⁻¹ : gamma 1) : Deck (d+1)) =
        ((b⁻¹ : gamma 1) : Deck (d+1)) * ((b*c⁻¹ : gamma 1) : Deck (d+1))
      rw [← QuotientGroup.mk_mul]; simp

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverSiteRoundingLaw
section
/-!
# Ideal position probabilities for site rounding

Take the normalized hyperbolic area of the canonical base tile in every
coordinate. One open null-boundary test contains all failures of simultaneous
site rounding and has probability at most a constant times the segment length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Set Finset MeasureTheory UpperHalfPlane
open scoped ENNReal

/-- The ideal position marginal in the product host, after returning each coordinate
to the base tile by its integral address. -/
noncomputable def productPositionLaw (q : ℕ) : Measure (Fin q → ℍ) :=
  Measure.pi fun _ => Frame.positionLaw 0

/-- A common linear probability estimate for every quotient level and every endpoint
pair in the product. The number of surface factors enters only by the union bound. -/
theorem product_rounding_test : ∃ C ≥ (0 : ℝ), ∀ (q : ℕ) (r : ℝ), 0 < r → 4*r ≤ 1 →
    ∃ T : Set (Fin q → ℍ), IsOpen T ∧ productPositionLaw q (frontier T) = 0 ∧
      productPositionLaw q T ≤ ENNReal.ofReal (q*C*r) ∧
      ∀ d (x y : Fin q → Surface (d+1)), (∀ i, dist (x i) (y i) ≤ r) →
        (fun i => roundedSite d (x i)) ≠ (fun i => roundedSite d (y i)) →
        (fun i => relativePosition d (x i)) ∈ T := by
  obtain ⟨K,hK,hT⟩ := surface_rounding_test
  let m := ((volume : Measure ℍ) (planeTile 0))⁻¹
  have hm : m ≠ ∞ := ENNReal.inv_ne_top.mpr (Frame.planeTile_volume_ne_zero 0)
  refine ⟨m.toReal*K,by positivity,?_⟩
  intro q r hr hr'
  obtain ⟨S,ho,hn,hp,hc⟩ := hT r hr hr'
  let E (i : Fin q) := (Function.eval i : (Fin q → ℍ) → ℍ) ⁻¹' S
  let T := ⋃ i, E i
  have he (i : Fin q) : MeasurePreserving (Function.eval i) (productPositionLaw q) (Frame.positionLaw 0) :=
    measurePreserving_eval (fun _ => Frame.positionLaw 0) i
  have hnull : Frame.positionLaw 0 (frontier S) = 0 := by
    apply le_zero_iff.mp
    exact (Frame.positionLaw_le 0 _).trans (by simp [hn])
  have hmass : Frame.positionLaw 0 S ≤ ENNReal.ofReal (m.toReal*K*r) := by
    calc
      Frame.positionLaw 0 S ≤ m * volume S := Frame.positionLaw_le 0 S
      _ ≤ m * ENNReal.ofReal (K*r) := by gcongr
      _ = ENNReal.ofReal (m.toReal*K*r) := by
        rw [mul_assoc, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hm]
  refine ⟨T,isOpen_iUnion (fun i => ho.preimage (continuous_apply i)),?_,?_,?_⟩
  · have hsub : frontier T ⊆ ⋃ i, frontier (E i) := by
      simpa [T] using (Finset.univ : Finset (Fin q)).frontier_biUnion_subset E
    apply measure_mono_null hsub (measure_iUnion_null fun i => ?_)
    have hfront : frontier (E i) ⊆ (Function.eval i : (Fin q → ℍ) → ℍ) ⁻¹' frontier S :=
      (show Continuous (Function.eval i : (Fin q → ℍ) → ℍ) from continuous_apply i).frontier_preimage_subset S
    apply measure_mono_null hfront
    rw [(he i).measure_preimage isClosed_frontier.measurableSet.nullMeasurableSet, hnull]
  · calc
      _ ≤ ∑ i : Fin q, productPositionLaw q (E i) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _ : Fin q, ENNReal.ofReal (m.toReal*K*r) := Finset.sum_le_sum fun i _ => by
        rw [(he i).measure_preimage ho.measurableSet.nullMeasurableSet]; exact hmass
      _ = _ := by simp [mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  · intro d x y hxy hne
    obtain ⟨i,hi⟩ : ∃ i, roundedSite d (x i) ≠ roundedSite d (y i) := by
      by_contra! h
      exact hne (funext h)
    exact mem_iUnion.mpr ⟨i,hc d _ _ (hxy i) hi⟩

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverSiteMotionNeighbors
section
/-!
# Uniform fan-in and fan-out at the final site rounding

Fix a segment radius and a denominator. The source point determines one source
site, and the motion sends its neighborhood into a bounded neighborhood of
the image of that site. Conversely, every destination site has a fixed finite
number of inverse images. Lifting its neighborhood to those points bounds
the number of possible source tiles independently of the level and pack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Finset Set UpperHalfPlane BorderVNP.Cover.Frame
open scoped Classical

/-- The surface address at any specified positive level, including noncanonical sums
of depths. -/
noncomputable def addressAt : (d : ℕ) → 0 < d → Surface d → Deck d
  | 0, h => False.elim (Nat.lt_irrefl 0 h)
  | d+1, _ => surfaceAddress d

/-- The surface site of an address at any positive level. -/
noncomputable def siteAt : (d : ℕ) → 0 < d → Deck d → Surface d
  | 0, h => False.elim (Nat.lt_irrefl 0 h)
  | d+1, _ => deckSite d

/-- Every endpoint is within a fixed distance of its own site, uniformly in the depth. -/
theorem uniform_site_distance : ∃ R ≥ (0:ℝ), ∀ d (x : Surface (d+1)), dist x (roundedSite d x) ≤ R := by
  obtain ⟨R,hR,hb⟩ := dirichlet_bounded 1
  refine ⟨R,hR,?_⟩
  rintro d ⟨x⟩
  let u := Frame.toBaseTile x
  change dist (projectPoint _ x) (projectPoint _ (gammaSL 1 u⁻¹ • I)) ≤ R
  apply (dist_projectPoint_le _ _ _).trans
  rw [← dist_smul (gammaSL 1 u),map_inv,smul_inv_smul]
  exact hb (toBaseTile_mem x).1

private theorem site_distance_all : ∃ R ≥ (0:ℝ), ∀ l (hl : 0 < l) (x : Surface l),
    dist x (siteAt l hl (addressAt l hl x)) ≤ R := by
  obtain ⟨R,hR,h⟩ := uniform_site_distance
  refine ⟨R,hR,?_⟩
  rintro (_|l) hl x
  · omega
  · exact h l x

private theorem rounding_moves_all (r : ℝ) : ∃ M : Finset (gamma 1), ∀ l (hl : 0 < l)
    (x y : Surface l), dist x y ≤ r → ∃ m ∈ M,
      addressAt l hl y = addressAt l hl x * (m : Deck l) := by
  obtain ⟨_,M,_,_,h⟩ := finite_rounding_moves r
  refine ⟨M,?_⟩
  rintro (_|l) hl x y hxy
  · omega
  · exact h l x y hxy

/-- Uniform forward and inverse tile neighborhoods for moving all points within `ρ`
of a source point. The choices cover every possible source and endpoint at once. -/
theorem single_motion_neighbors (ρ : ℝ) (a : ℕ) : ∃ N : ℕ, ∀ d {g : SL} (hg : Clears g a),
    ∃ (forward : Deck (d+2+2*a) → Finset (Deck (d+2)))
      (backward : Deck (d+2) → Finset (Deck (d+2+2*a))),
      (∀ s, (forward s).card ≤ N) ∧ (∀ t, (backward t).card ≤ N) ∧
      ∀ x y : Surface (d+2+2*a), dist x y ≤ ρ →
        let s := addressAt (d+2+2*a) (by omega) x
        let t := addressAt (d+2) (by omega) (surfaceMotion hg (d+2) y)
        t ∈ forward s ∧ s ∈ backward t := by
  classical
  obtain ⟨R,_,hR⟩ := site_distance_all
  obtain ⟨M,hM⟩ := rounding_moves_all (R+ρ)
  let D : ℕ := (7^3)^(2*a)
  refine ⟨D*M.card,?_⟩
  intro d g hg
  let inLevel := d+2+2*a
  let outLevel := d+2
  let f := surfaceMotion hg (d+2)
  let X (t : Deck (d+2)) := {z : Surface (d+2+2*a) // f z = siteAt outLevel (by dsimp [outLevel]; omega) t}
  have hx (t : Deck (d+2)) : Nat.card (X t) = D := surfaceMotion_card hg d _
  let finX (t : Deck (d+2)) : Fintype (X t) := by
    have : Finite (X t) := Nat.finite_of_card_ne_zero ((hx t).trans_ne (by dsimp [D]; positivity))
    exact Fintype.ofFinite _
  let forward (s : Deck (d+2+2*a)) := M.image (fun m : gamma 1 =>
    addressAt outLevel (by dsimp [outLevel]; omega) (f (siteAt inLevel (by dsimp [inLevel]; omega) s)) * (m : Deck (d+2)))
  let backward (t : Deck (d+2)) := (Finset.univ : Finset (X t × ↥M)).image
    (fun p => addressAt inLevel (by dsimp [inLevel]; omega) p.1.val * (p.2.val : Deck (d+2+2*a)))
  refine ⟨forward,backward,?_,?_,?_⟩
  · intro s
    exact card_image_le.trans (Nat.le_mul_of_pos_left _ (by dsimp [D]; positivity))
  · intro t
    have hc : Fintype.card (X t) = D := (Nat.card_eq_fintype_card.symm).trans (hx t)
    exact card_image_le.trans (by simp [hc])
  · intro x y hxy
    dsimp only
    let z := f y
    let S := addressAt inLevel (by dsimp [inLevel]; omega) x
    let T := addressAt outLevel (by dsimp [outLevel]; omega) z
    have hforward : dist (f (siteAt inLevel (by dsimp [inLevel]; omega) S)) z ≤ R+ρ := by
      apply (surfaceMotion_dist_le hg _ _ _).trans
      have hxR := hR inLevel (by dsimp [inLevel]; omega) x
      rw [dist_comm] at hxR
      exact (dist_triangle _ x y).trans (add_le_add hxR hxy)
    obtain ⟨m,hm,e⟩ := hM outLevel (by dsimp [outLevel]; omega) _ _ hforward
    have hback : siteAt outLevel (by dsimp [outLevel]; omega) T ∈ Metric.closedBall (f x) (R+ρ) := by
      have hzR := hR outLevel (by dsimp [outLevel]; omega) z
      rw [dist_comm] at hzR
      have hzX : dist z (f x) ≤ ρ := by
        rw [dist_comm]; exact (surfaceMotion_dist_le hg _ _ _).trans hxy
      exact (dist_triangle _ z _).trans (add_le_add hzR hzX)
    rw [← surfaceMotion_closedBall hg (d+2) x] at hback
    obtain ⟨w,hw,hwf⟩ := hback
    obtain ⟨v,hv,ev⟩ := hM inLevel (by dsimp [inLevel]; omega) w x hw
    exact ⟨mem_image.mpr ⟨m,hm,e.symm⟩,
      mem_image.mpr ⟨(⟨w,hwf⟩,⟨v,hv⟩),mem_univ _,ev.symm⟩⟩

/-- The same relation simultaneously controls all coordinates of the product host. -/
private theorem product_neighbors (ρ : ℝ) (a : ℕ) (I : Type*) [Fintype I] [DecidableEq I] : ∃ N : ℕ,
    ∀ d (g : I → SL) (hg : ∀ k, Clears (g k) a),
      ∃ sources : (I → Deck (d+2)) → Finset (I → Deck (d+2+2*a)),
        (∀ t, (sources t).card ≤ N) ∧
        (∀ s, (Finset.univ.filter fun t => s ∈ sources t).card ≤ N) ∧
        ∀ x y : I → Surface (d+2+2*a), (∀ k, dist (x k) (y k) ≤ ρ) →
          (fun k => addressAt (d+2+2*a) (by omega) (x k)) ∈
            sources (fun k => addressAt (d+2) (by omega) (surfaceMotion (hg k) (d+2) (y k))) := by
  classical
  obtain ⟨B,hB⟩ := single_motion_neighbors ρ a
  refine ⟨B^(Fintype.card I),?_⟩
  intro d g hg
  choose f b hf hb hr using fun k => hB d (hg k)
  let src (t : I → Deck (d+2)) := (Fintype.piFinset (fun k => b k (t k))).filter
    fun s => ∀ k, t k ∈ f k (s k)
  refine ⟨src,?_,?_,?_⟩
  · intro t
    apply (card_filter_le _ _).trans
    rw [Fintype.card_piFinset,← Finset.card_univ,← Finset.prod_const]
    exact prod_le_prod fun k _ => hb k _
  · intro s
    apply (card_le_card (t := Fintype.piFinset (fun k => f k (s k))) ?_).trans
    · rw [Fintype.card_piFinset,← Finset.card_univ,← Finset.prod_const]
      exact prod_le_prod fun k _ => hf k _
    · intro t ht
      exact Fintype.mem_piFinset.mpr (mem_filter.mp (mem_filter.mp ht).2).2
  · intro x y hxy
    exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun k => (hr k _ _ (hxy k)).2),
      fun k => (hr k _ _ (hxy k)).1⟩

/-- The same relation simultaneously controls all coordinates of the product host. -/
theorem finite_product_motion_neighbors (ρ : ℝ) (a : ℕ) (I : Type*) [Fintype I] : ∃ N : ℕ,
    ∀ d (g : I → SL) (hg : ∀ k, Clears (g k) a),
      ∃ sources : (I → Deck (d+2)) → Finset (I → Deck (d+2+2*a)),
        (∀ t, (sources t).card ≤ N) ∧
        (∀ s, (Finset.univ.filter fun t => s ∈ sources t).card ≤ N) ∧
        ∀ x y : I → Surface (d+2+2*a), (∀ k, dist (x k) (y k) ≤ ρ) →
          (fun k => addressAt (d+2+2*a) (by omega) (x k)) ∈
            sources (fun k => addressAt (d+2) (by omega) (surfaceMotion (hg k) (d+2) (y k))) :=
  product_neighbors ρ a I

/-- The same relation simultaneously controls all coordinates of the product host. -/
theorem product_motion_neighbors (ρ : ℝ) (a q : ℕ) : ∃ N : ℕ,
    ∀ d (g : Fin q → SL) (hg : ∀ k, Clears (g k) a),
      ∃ sources : (Fin q → Deck (d+2)) → Finset (Fin q → Deck (d+2+2*a)),
        (∀ t, (sources t).card ≤ N) ∧
        (∀ s, (Finset.univ.filter fun t => s ∈ sources t).card ≤ N) ∧
        ∀ x y : Fin q → Surface (d+2+2*a), (∀ k, dist (x k) (y k) ≤ ρ) →
          (fun k => addressAt (d+2+2*a) (by omega) (x k)) ∈
            sources (fun k => addressAt (d+2) (by omega) (surfaceMotion (hg k) (d+2) (y k))) :=
  product_neighbors ρ a (Fin q)

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverLorentzMoves
section
/-!
# Allowed site moves in the actual product cover

A site has one congruence address in each surface factor. All nonidentity site
moves with displacement at most a fixed constant form a finite set, independent
of the level. The constant can be chosen to include both routing generators and
all outcomes of rounding a sufficiently short segment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open UpperHalfPlane Set Matrix BorderVNP.Epoch

variable {I : Type*} [Fintype I]

/-- The base site in the product universal cover. -/
def productOrigin (I : Type*) : HyperbolicHost I := WithLp.toLp 2 (fun _ => UpperHalfPlane.I)

/-- An integral site translation moves every coordinate by its own quaternion. -/
noncomputable def translatePoint (s : I → gamma 1) (x : HyperbolicHost I) : HyperbolicHost I :=
  WithLp.toLp 2 (fun i => gammaSL 1 (s i) • x i)

/-- The distance between product points is invariant under the integral translation. -/
theorem translatePoint_isometry (s : I → gamma 1) : Isometry (translatePoint s) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, host_dist_sq,host_dist_sq]
  exact Finset.sum_congr rfl (fun i _ => congrArg (·^2) (dist_smul (gammaSL 1 (s i)) (x i) (y i)))

/-- Displacement of a site move upstairs, before passing to any particular quotient. -/
noncomputable def moveLength (s : I → gamma 1) : ℝ :=
  dist (productOrigin I) (translatePoint s (productOrigin I))

/-- Freeness identifies exactly the moves of positive length. -/
theorem moveLength_pos {s : I → gamma 1} : 0 < moveLength s ↔ s ≠ 1 := by
  rw [moveLength,dist_pos]
  constructor
  · intro h he
    apply h
    subst s
    apply PiLp.ext
    intro i
    change UpperHalfPlane.I = gammaSL 1 1 • UpperHalfPlane.I
    simp
  · intro h he
    apply h
    funext i
    exact eq_one_of_fix (s i) UpperHalfPlane.I (congrArg (fun x : HyperbolicHost I => x i) he.symm)

private theorem finite_choices {G : Type*} {s : Set G} (h : s.Finite) :
    (Set.pi univ (fun _ : I => s)).Finite := by
  classical
  have := h.fintype
  apply (finite_range (fun a : I → s => fun i => (a i).val)).subset
  intro a ha
  exact ⟨fun i => ⟨a i,ha i (mem_univ i)⟩,rfl⟩

/-- All bounded-displacement integral product moves form a finite catalog. -/
theorem finite_bounded_moves (L : ℝ) : {s : I → gamma 1 | moveLength s ≤ L}.Finite := by
  have h := finite_sites 1 (ProperSpace.isCompact_closedBall UpperHalfPlane.I L)
  apply (finite_choices (I := I) h).subset
  intro s hs i _
  change dist (gammaSL 1 (s i) • UpperHalfPlane.I) UpperHalfPlane.I ≤ L
  rw [dist_comm]
  exact (PiLp.dist_apply_le (productOrigin I) (translatePoint s (productOrigin I)) i).trans hs

/-- Positive-length allowed moves at a prescribed displacement budget. -/
noncomputable def allowedMoves (I : Type*) [Fintype I] (L : ℝ) : Finset (I → gamma 1) := by
  classical
  exact (finite_bounded_moves (I := I) L).toFinset.erase 1

/-- The catalog admits every nontrivial displacement up to and including its budget. -/
theorem mem_allowedMoves {L : ℝ} {s : I → gamma 1} :
    s ∈ allowedMoves I L ↔ s ≠ 1 ∧ moveLength s ≤ L := by
  classical
  rw [allowedMoves,Finset.mem_erase,(finite_bounded_moves _).mem_toFinset]; rfl

/-- Rounding each factor produces the product tile address of an endpoint. -/
noncomputable def productAddress (d : ℕ) (x : SurfaceHost I (d+1)) : I → Deck (d+1) :=
  fun i => surfaceAddress d (x i)

/-- Reduction of an integral product move to any cover level. -/
def reduceMove (d : ℕ) (s : I → gamma 1) : I → Deck (d+1) := fun i => (s i : Deck (d+1))

/-- At one level-independent budget, all routing generators and all nonlocal outcomes of
rounding a segment of length at most `h` belong to the same allowed-move catalog. -/
theorem exists_move_budget (h : ℝ) : ∃ L : ℝ, 0 < L ∧
    (∀ s : I → gamma 1, s ≠ 1 → (∀ i, s i = 1 ∨ (s i).val ∈ routingGenerators) →
      s ∈ allowedMoves I L) ∧
    ∀ d (x y : SurfaceHost I (d+1)), dist x y ≤ h → productAddress d x ≠ productAddress d y →
      ∃ s ∈ allowedMoves I L, productAddress d y = productAddress d x * reduceMove d s := by
  classical
  obtain ⟨_,M,_,_,hM⟩ := finite_rounding_moves h
  let G := {u : gamma 1 | u = 1 ∨ u.val ∈ routingGenerators}
  have hG : G.Finite := (Set.finite_singleton 1).union
    (routingGenerators.finite_toSet.preimage Subtype.val_injective.injOn)
  let T := Set.pi univ (fun _ : I => G ∪ (M : Set (gamma 1)))
  have hT : T.Finite := finite_choices (I := I) (hG.union M.finite_toSet)
  obtain ⟨b,hb⟩ := (hT.image (moveLength (I := I))).bddAbove
  let L := max b 0 + 1
  have bound (s : I → gamma 1) (hs : s ∈ T) : moveLength s ≤ L :=
    (hb ⟨s,hs,rfl⟩).trans ((le_max_left b 0).trans (le_add_of_nonneg_right zero_le_one))
  refine ⟨L,by dsimp [L]; positivity,?_,?_⟩
  · intro s hs hg
    exact mem_allowedMoves.mpr ⟨hs,bound _ (fun i _ => Or.inl (hg i))⟩
  · intro d x y hxy hne
    choose s hs he using (fun i => hM d (x i) (y i) ((PiLp.dist_apply_le x y i).trans hxy))
    have heq : productAddress d y = productAddress d x * reduceMove d s := funext he
    have hn : s ≠ 1 := by
      intro h
      apply hne
      rw [heq,h]
      funext i
      change surfaceAddress d (x i) = surfaceAddress d (x i) * ((1 : gamma 1) : Deck (d+1))
      simp
    exact ⟨s,mem_allowedMoves.mpr ⟨hn,bound _ (fun i _ => Or.inr (hs i))⟩,heq⟩

/-- Uniformly at every sufficiently deep level, the product site wire has exactly its
catalogued length, whatever its initial address. -/
theorem eventually_move_length (L : ℝ) : ∃ l, ∀ d ≥ l, ∀ a : I → gamma 1,
    ∀ s ∈ allowedMoves I L,
      dist (productProjection d (translatePoint a (productOrigin I)))
        (productProjection d (translatePoint a (translatePoint s (productOrigin I)))) = moveLength s := by
  obtain ⟨l,hl⟩ := eventually_productProjection_isometry (I := I) L
  refine ⟨l,?_⟩
  intro d hd a s hs
  let x := translatePoint a (productOrigin I)
  let y := translatePoint a (translatePoint s (productOrigin I))
  have hlen : dist x y = moveLength s := (translatePoint_isometry a).dist_eq _ _
  have hL : 0 ≤ L := (dist_nonneg.trans hlen.le).trans (mem_allowedMoves.mp hs).2
  have hy : y ∈ Metric.closedBall x L := by rw [Metric.mem_closedBall,dist_comm,hlen]; exact (mem_allowedMoves.mp hs).2
  exact ((hl d hd x).dist_eq ⟨x,Metric.mem_closedBall_self hL⟩ ⟨y,hy⟩).trans hlen

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochNeighbors
section
/-!
# Uniformly bounded neighborhoods for the concrete output midpoints

The same finite list of relative deck moves works on every sufficiently deep
level. A source and destination within a fixed radius have tile addresses
related by one such move per surface factor. In particular, expanding a seed
into its actual paid profile changes the tile concentration by a bounded
factor independent of the number of tiles and of the wire widths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Cover Shortening Crossing Finset
open scoped Classical

variable {I T B : Type*} [Fintype I] [Group T] [Fintype T] [Fintype B]

/-- Donor addresses for an output tile: all relative bins of any tile that can
reach the output by one of the finite list of local moves. -/
noncomputable def donorNeighbors (moves : Finset T) (o : T) : Finset (T × B) :=
  (moves.image (fun m => o*m⁻¹)) ×ˢ Finset.univ

omit [Fintype T] in
/-- The number of eligible donor addresses is uniform in the output tile. -/
theorem donorNeighbors_card (moves : Finset T) (o : T) :
    (donorNeighbors (B := B) moves o).card ≤ moves.card * Fintype.card B := by
  rw [donorNeighbors, card_product, card_univ]
  exact Nat.mul_le_mul_right _ card_image_le

omit [Fintype T] in
/-- A local move puts the donor in the destination's bounded list. -/
theorem mem_donorNeighbors (moves : Finset T) {m : T} (hm : m ∈ moves) {a : T × B} {o : T}
    (ho : o = a.1*m) : a ∈ donorNeighbors moves o :=
  mem_product.mpr ⟨mem_image.mpr ⟨m,hm,by rw [ho,mul_inv_cancel_right]⟩,mem_univ _⟩

/-- Each donor can enter at most one output tile per move. -/
theorem donorNeighbors_fanOut (moves : Finset T) (a : T × B) :
    (univ.filter fun o => a ∈ donorNeighbors moves o).card ≤ moves.card := by
  apply (card_le_card (t := moves.image (fun m => a.1*m)) ?_).trans card_image_le
  intro o ho
  obtain ⟨m,hm,ha⟩ := mem_image.mp (mem_product.mp (mem_filter.mp ho).2).1
  exact mem_image.mpr ⟨m,hm,by rw [← ha,inv_mul_cancel_right]⟩

variable {d : ℕ}

/-- The tile name of a position in the product quotient. -/
noncomputable def productTileName (d : ℕ) (x : SurfaceHost I (d+1)) : I → Deck (d+1) :=
  fun i => surfaceAddress d (x i)

/-- A single multiplicity bound works for the tile names of all nearby point
pairs in every cover, including product directions with zero components. -/
theorem exists_local_deck_moves (ρ : ℝ) :
    ∃ M : ℕ, ∀ d, ∃ moves : Finset (I → Deck (d+1)), moves.card ≤ M ∧
      ∀ x y : SurfaceHost I (d+1), dist x y ≤ ρ →
        ∃ m ∈ moves, productTileName d y = productTileName d x * m := by
  classical
  obtain ⟨_,base,_,_,h⟩ := finite_rounding_moves ρ
  refine ⟨base.card ^ Fintype.card I, ?_⟩
  intro d
  let project (f : I → ↥base) (i : I) : Deck (d+1) := ((f i).val : Deck (d+1))
  let moves := univ.image project
  refine ⟨moves,?_,?_⟩
  · exact card_image_le.trans (by simp)
  · intro x y hxy
    choose m hm he using fun i => h d (x i) (y i) ((PiLp.dist_apply_le x y i).trans hxy)
    let f (i : I) : ↥base := ⟨m i,hm i⟩
    exact ⟨project f,mem_image_of_mem _ (mem_univ f),funext he⟩

variable {D : ℕ}

/-- Every inserted site, including local selector boxes, lies within one
radius of the representative crossing center in the lifted hyperbolic host. -/
theorem SeedChart.dist_atSite_center (c : SeedChart I D) (hr : 0 ≤ c.radius)
    (z : EuclideanSpace ℝ (Fin D)) (hz : ‖z‖ ≤ 1) : dist (c.atSite z) c.center ≤ c.radius := by
  rw [show c.center = shiftTo c.center (productChart 0) from (shiftTo_chart_zero _).symm]
  change dist (shiftTo c.center (productChart (c.radius • c.axes z)))
    (shiftTo c.center (productChart 0)) ≤ _
  rw [(shiftTo_isometry _).dist_eq]
  apply (productChart_dist_le _ _).trans
  rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,c.axes.norm_map]
  exact mul_le_of_le_one_right hr hz

/-- The intended geodesic terminal is exactly one radius from the seed center. -/
theorem SeedChart.dist_atTerminal_center (c : SeedChart I D) (hr : 0 ≤ c.radius)
    (p : Fin D × Bool) : dist (c.atTerminal p) c.center = c.radius := by
  have h0 (u : PiLp 2 (fun _ : I => ℂ)) : productLine u 0 = productChart 0 := by
    ext1 i
    change tangentLine (unitDirection (u i)) (0 * ‖u i‖) = tangentChart 0
    simp [tangentLine]
  let v := c.axes (antipodalPosition p)
  have hv : ‖v‖ = 1 := by
    rw [show ‖v‖ = ‖antipodalPosition p‖ from c.axes.norm_map _]
    rcases p with ⟨i,b⟩; cases b <;> simp [antipodalPosition]
  calc
    _ = dist (shiftTo c.center (productLine v c.radius)) (shiftTo c.center (productLine v 0)) := by
      rw [h0,shiftTo_chart_zero]; rfl
    _ = _ := by rw [(shiftTo_isometry _).dist_eq,dist_productLine,sub_zero,abs_of_nonneg hr,hv,mul_one]

/-- A midpoint of a new quotient cable stays within a bounded neighborhood
when both endpoints are near the representative. This needs only the two
actual endpoint distances; the network may have cycles winding in the quotient. -/
theorem midpoint_near_center {Q : Type*} [PseudoMetricSpace Q] {a b o mid : Q}
    {r err : ℝ} (ha : dist a o ≤ r) (hb : dist b o ≤ r+err)
    (hm : dist mid a ≤ dist a b / 2) :
    dist mid o ≤ 2*r + err/2 := by
  have htriangle := dist_triangle a o b
  rw [dist_comm o b] at htriangle
  linarith only [dist_triangle mid a o, htriangle,ha,hb,hm]

end Epoch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochSewnLocality
section
/-!
# Midpoint locality for the quotient profile

No common lift of the pack is required. The seed's inserted sites share
one local chart, and each old endpoint has its own close lift. The quotient
projection contracts distances. These facts place each new midpoint in the
bounded deck neighborhood of the seed's donor tile, independently of the
profile and of the number of slots in the old cable interval.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Epoch Cover Crossing Finset
open scoped Classical

variable {I B : Type} [Fintype I] [Fintype B] {D : ℕ} {d : ℕ}

/-- Any internal profile cable, including selector and feeder cables,
has its quotient midpoint within twice the radius of the projected center. -/
theorem SeedChart.internal_midpoint_distance (c : SeedChart I D) (hr : 0 ≤ c.radius)
    (π : HyperbolicHost I → SurfaceHost I (d+1)) (hπ : ∀ x y, dist (π x) (π y) ≤ dist x y)
    (v w : EuclideanSpace ℝ (Fin D)) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    {mid : SurfaceHost I (d+1)} (hm : dist mid (π (c.atSite v)) ≤
      dist (π (c.atSite v)) (π (c.atSite w)) / 2) :
    dist mid (π c.center) ≤ 2*c.radius := by
  have h1 := (hπ _ _).trans (Epoch.SeedChart.dist_atSite_center c hr v hv)
  have h2 := (hπ _ _).trans (Epoch.SeedChart.dist_atSite_center c hr w hw)
  simpa using midpoint_near_center (err := 0) h1 (by simpa using h2) hm

/-- A hook joins an inserted site to the projection of a separately lifted
old endpoint. Its midpoint is in the same bounded deck neighborhood. -/
theorem SeedChart.hook_midpoint_distance (c : SeedChart I D) (hr : 0 ≤ c.radius)
    (π : HyperbolicHost I → SurfaceHost I (d+1)) (hπ : ∀ x y, dist (π x) (π y) ≤ dist x y)
    (v : EuclideanSpace ℝ (Fin D)) (hv : ‖v‖ ≤ 1) (terminal : Fin D × Bool)
    (lift : HyperbolicHost I) {err : ℝ} (hclose : dist lift (c.atTerminal terminal) ≤ err)
    {mid : SurfaceHost I (d+1)} (hm : dist mid (π (c.atSite v)) ≤
      dist (π (c.atSite v)) (π lift) / 2) :
    dist mid (π c.center) ≤ 2*c.radius + err/2 := by
  apply midpoint_near_center ((hπ _ _).trans (Epoch.SeedChart.dist_atSite_center c hr v hv)) _ hm
  apply (hπ _ _).trans
  have h := dist_triangle lift (c.atTerminal terminal) c.center
  rw [Epoch.SeedChart.dist_atTerminal_center c hr] at h
  linarith

set_option maxHeartbeats 1000000 in
/-- For a fixed locality radius, both the degree of the tile-address relation
and its reverse degree have uniform bounds at all quotient levels. Any chosen
pair of points in this radius automatically meets the membership requirement
of the sewn-profile concentration theorem. -/
theorem quotient_seed_neighbors (ρ : ℝ) :
    ∃ M : ℕ, ∀ d, ∃ near : (I → Deck (d+1)) → Finset ((I → Deck (d+1)) × B),
      (∀ o, (near o).card ≤ M * Fintype.card B) ∧
      (∀ a, (univ.filter fun o => a ∈ near o).card ≤ M) ∧
      ∀ x y : SurfaceHost I (d+1), dist x y ≤ ρ → ∀ b : B,
        (productTileName d x,b) ∈ near (productTileName d y) := by
  obtain ⟨M,hM⟩ := exists_local_deck_moves (I := I) ρ
  refine ⟨M,?_⟩
  intro d
  obtain ⟨moves,hcard,h⟩ := hM d
  refine ⟨donorNeighbors moves,fun o => (donorNeighbors_card moves o).trans
    (Nat.mul_le_mul_right _ hcard),?_,?_⟩
  · intro a
    convert! (donorNeighbors_fanOut moves a).trans hcard using 2
    ext o
    simp
  · intro x y hxy b
    obtain ⟨m,hm,he⟩ := h x y hxy
    exact mem_donorNeighbors moves hm he

end Shortening

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0227
section


-- SOURCE OAI.Computability.BorderVNP.CoverLorentzSubdivision
section
/-!
# Fixed geodesic subdivision of the allowed site moves

For each allowed integral displacement choose one oriented unit-speed geodesic.
One integer number of hops works for all catalog entries. Translation changes
only the input tile address: the endpoint and midpoint carries are fixed table
entries of the move and hop.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Set Matrix UpperHalfPlane BorderVNP.Epoch

variable {I : Type*} [Fintype I]

/-- An oriented unit-speed realization of one integral site move. -/
structure MoveLine (s : I → gamma 1) where
  /-- Unit-speed geodesic starting at the product site. -/
  atTime : ℝ → HyperbolicHost I
  /-- Distance along the line is elapsed time. -/
  isometry : Isometry atTime
  /-- The first endpoint is the distinguished site. -/
  start : atTime 0 = productOrigin I
  /-- The final endpoint is the site reached by the given move. -/
  stop : atTime (moveLength s) = translatePoint s (productOrigin I)

/-- A fixed, level-independent geodesic for each positive allowed displacement. -/
noncomputable def moveLine {L : ℝ} (s : allowedMoves I L) : MoveLine s.val := by
  apply Classical.choice
  have hp := moveLength_pos.mpr (mem_allowedMoves.mp s.2).1
  obtain ⟨c,v,hv,ha,hb⟩ := exists_product_midpoint_line (productOrigin I)
    (translatePoint s.val (productOrigin I)) (dist_pos.mp hp)
  refine ⟨⟨fun t => shiftTo c (productLine v (t - moveLength s.val/2)),?_,?_,?_⟩⟩
  · apply Isometry.of_dist_eq
    intro t u
    rw [(shiftTo_isometry c).dist_eq,dist_productLine,hv,mul_one,Real.dist_eq]
    congr 1
    ring
  · simpa only [zero_sub,moveLength] using ha
  · rw [show moveLength s.val - moveLength s.val/2 = moveLength s.val/2 by ring]
    exact hb

/-- One fixed subdivision count suffices for the entire allowed-move catalog. -/
noncomputable def hopCount (L h : ℝ) : ℕ := ⌈L/h⌉₊ + 1

/-- A table index for one geometric segment in an allowed move. -/
abbrev Hop (I : Type*) [Fintype I] (L h : ℝ) := (allowedMoves I L) × Fin (hopCount L h)

/-- The common length of the pieces of a given integral move. -/
noncomputable def hopLength {L : ℝ} (h : ℝ) (s : allowedMoves I L) : ℝ :=
  moveLength s.val / hopCount L h

/-- Each catalogued subdivision piece has strictly positive length bounded by the cut scale. -/
theorem hopLength_bounds {L h : ℝ} (hh : 0 < h) (s : allowedMoves I L) : 0 < hopLength h s ∧ hopLength h s ≤ h := by
  have hn : 0 < (hopCount L h : ℝ) := by simp [hopCount]; positivity
  have hl := mem_allowedMoves.mp s.2
  refine ⟨div_pos (moveLength_pos.mpr hl.1) hn, (div_le_iff₀ hn).mpr ?_⟩
  have hb : L/h ≤ (hopCount L h : ℝ) := (Nat.le_ceil _).trans (by simp [hopCount])
  exact hl.2.trans ((div_le_iff₀ hh).mp hb |>.trans_eq (mul_comm _ _))

/-- Position at fraction `f` of a particular catalog hop: `f=0,1/2,1` select its start, midpoint,
and end. -/
noncomputable def hopPosition {L h : ℝ} (t : Hop I L h) (f : ℝ) : HyperbolicHost I :=
  (moveLine t.1).atTime (((t.2.val : ℝ)+f)*hopLength h t.1)

/-- Actual distance between the endpoints of each fixed subdivision pattern. -/
theorem dist_hopPosition {L h : ℝ} (hh : 0 < h) (t : Hop I L h) :
    dist (hopPosition t 0) (hopPosition t 1) = hopLength h t.1 := by
  rw [hopPosition,hopPosition,(moveLine t.1).isometry.dist_eq,Real.dist_eq]
  rw [show ((t.2.val:ℝ)+0)*hopLength h t.1 - ((t.2.val:ℝ)+1)*hopLength h t.1 = -hopLength h t.1 by ring,
    abs_neg,abs_of_nonneg (hopLength_bounds hh t.1).1.le]

/-- Adjacent hops in the catalog have exactly the same joining endpoint. -/
theorem hopPosition_next {L h : ℝ} (s : allowedMoves I L) (i j : Fin (hopCount L h))
    (hj : i.val+1 = j.val) : hopPosition (s,i) 1 = hopPosition (s,j) 0 := by
  simp only [hopPosition,add_zero]
  exact congrArg (fun n : ℝ => (moveLine s).atTime (n*hopLength h s)) (by exact_mod_cast hj)

/-- The first hop starts at the distinguished site. -/
theorem hopPosition_first {L h : ℝ} (s : allowedMoves I L) (i : Fin (hopCount L h))
    (hi : i.val = 0) : hopPosition (s,i) 0 = productOrigin I := by
  simp only [hopPosition,hi,Nat.cast_zero,zero_add,zero_mul,(moveLine s).start]

/-- The last hop ends at the site of the prescribed move. -/
theorem hopPosition_last {L h : ℝ} (s : allowedMoves I L) (i : Fin (hopCount L h))
    (hi : i.val+1 = hopCount L h) : hopPosition (s,i) 1 = translatePoint s.val (productOrigin I) := by
  have hn : (hopCount L h : ℝ) ≠ 0 := by simp [hopCount]; positivity
  have he : (i.val:ℝ)+1 = hopCount L h := by exact_mod_cast hi
  simp only [hopPosition,he,hopLength,mul_div_cancel₀ _ hn,(moveLine s).stop]

omit [Fintype I] in
/-- Translating an endpoint from a template changes the tile name by multiplication with the
fixed carry. This formula works also for seam points. -/
theorem productAddress_translate (d : ℕ) (a : I → gamma 1) (z : HyperbolicHost I) :
    productAddress d (productProjection (d+1) (translatePoint a z)) =
      reduceMove d a * productAddress d (productProjection (d+1) z) := by
  funext i
  change (↑(Frame.toBaseTile (gammaSL 1 (a i) • z i))⁻¹ : Deck (d+1)) =
    (↑(a i) : Deck (d+1)) * (↑(Frame.toBaseTile (z i))⁻¹ : Deck (d+1))
  rw [Frame.toBaseTile_smul,_root_.mul_inv_rev,inv_inv,QuotientGroup.mk_mul]

/-- A level-independent integral carry from the start address to a slot of a catalogued hop. -/
noncomputable def hopCarry {L h : ℝ} (t : Hop I L h) (f : ℝ) : I → gamma 1 :=
  fun i => (Frame.toBaseTile ((hopPosition t f) i))⁻¹

/-- The finite subdivision table computes the actual quotient tile of each segment endpoint or
midpoint by a single right multiplication. -/
theorem hopAddress {L h : ℝ} (t : Hop I L h) (f : ℝ) (d : ℕ) (a : I → gamma 1) :
    productAddress d (productProjection (d+1) (translatePoint a (hopPosition t f))) =
      reduceMove d a * reduceMove d (hopCarry t f) := productAddress_translate _ _ _

/-- The sum of the projected hop lengths is at most the initial site-wire length upstairs. -/
theorem sum_projected_hops_le {L h : ℝ} (hh : 0 < h) (s : allowedMoves I L) (d : ℕ) (a : I → gamma 1) :
    ∑ j : Fin (hopCount L h), dist (productProjection d (translatePoint a (hopPosition (s,j) 0)))
      (productProjection d (translatePoint a (hopPosition (s,j) 1))) ≤ moveLength s.val := by
  have hn : (hopCount L h : ℝ) ≠ 0 := by simp [hopCount]; positivity
  calc
    _ ≤ ∑ _j : Fin (hopCount L h), hopLength h s := by
      apply Finset.sum_le_sum
      intro j _
      exact (productProjection_dist_le _ _ _).trans_eq (((translatePoint_isometry a).dist_eq _ _).trans
        (dist_hopPosition hh (s,j)))
    _ = _ := by simp [hopLength]; field_simp

/-- Subdivision gives the initial total charged-length estimate `W ≤ L B` for arbitrary wire
widths and input sites. -/
theorem initial_length_le {L h : ℝ} (hh : 0 < h) {E : Type*} [Fintype E] (d : ℕ)
    (a : E → I → gamma 1) (s : E → allowedMoves I L) (width : E → ℕ) :
    ∑ e, (width e : ℝ) * ∑ j : Fin (hopCount L h),
      dist (productProjection d (translatePoint (a e) (hopPosition (s e,j) 0)))
        (productProjection d (translatePoint (a e) (hopPosition (s e,j) 1))) ≤ L * ∑ e, width e := by
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  rw [mul_comm L]
  exact mul_le_mul_of_nonneg_left ((sum_projected_hops_le hh (s e) d (a e)).trans
    (mem_allowedMoves.mp (s e).2).2) (Nat.cast_nonneg _)

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenRelativeEndpoints
section
/-!
# Finite relative point and segment catalogs

Normalize a point in each surface factor to its actual tie-resolved base
tile. A bounded wire whose endpoints have catalogued relative positions
then has only finitely many types: the second endpoint differs from its
representative by an integral displacement of bounded length. This works
for quotient wires using a separate distance-realizing lift for each one.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Catalog

open Cover Cover.Frame Epoch Hecke Set UpperHalfPlane
open scoped Pointwise

variable {I : Type*}

/-- Integral translation from a lifted point's tile to the base tile. -/
noncomputable def toTile (x : HyperbolicHost I) : I → gamma 1 :=
  fun i => Frame.toBaseTile (x i)

/-- Product of the exact relative endpoint positions. -/
noncomputable def normalize (x : HyperbolicHost I) := translatePoint (toTile x) x

/-- Relative endpoint of a quotient point; this is independent of its lift. -/
noncomputable def relative (d : ℕ) (x : SurfaceHost I (d+1)) : HyperbolicHost I :=
  WithLp.toLp 2 fun i => relativePosition d (x i)

/-- Projection commutes with taking the relative endpoint in every factor. -/
theorem relative_projection (d : ℕ) (x : HyperbolicHost I) :
    relative d (productProjection (d+1) x) = normalize x := rfl

private theorem translate_mul (a b : I → gamma 1) (x : HyperbolicHost I) :
    translatePoint (a*b) x = translatePoint a (translatePoint b x) := by
  ext1 i
  change gammaSL 1 (a i*b i) • x i = gammaSL 1 (a i) • (gammaSL 1 (b i) • x i)
  rw [map_mul,mul_smul]

private theorem translate_inv (a : I → gamma 1) (x : HyperbolicHost I) :
    translatePoint a⁻¹ (translatePoint a x) = x := by
  ext1 i
  change gammaSL 1 (a i)⁻¹ • (gammaSL 1 (a i) • x i) = x i
  rw [map_inv, inv_smul_smul]

/-- An integral tile translation changes only the address, even at a seam. -/
theorem normalize_translate (a : I → gamma 1) (x : HyperbolicHost I) :
    normalize (translatePoint a x) = normalize x := by
  ext1 i
  change gammaSL 1 (Frame.toBaseTile (gammaSL 1 (a i) • x i)) • (gammaSL 1 (a i) • x i) = _
  rw [Frame.toBaseTile_smul, map_mul, map_inv, mul_smul, inv_smul_smul]
  rfl

/-- Full product motion on the lifted positions, including the factor permutation. -/
noncomputable def motion (σ : Equiv.Perm I) (g : I → SL) (x : HyperbolicHost I) : HyperbolicHost I :=
  WithLp.toLp 2 fun i => g i • x (σ i)

variable [Fintype I]

/-- A finite catalog of relative sites survives every choice in a fixed finite
motion list, uniformly over input lifts, tile addresses, level and deck translation. -/
theorem finite_moved_points {M : Type*} [Finite M] {a : ℕ}
    (σ : M → Equiv.Perm I) (g : M → I → SL) (clear : ∀ m i, Clears (g m i) a)
    {S : Set (HyperbolicHost I)} (hS : S.Finite) :
    ∃ R : Set (HyperbolicHost I), R.Finite ∧ ∀ m x, normalize x ∈ S →
      ∀ deck : I → gamma 1, normalize (translatePoint deck (motion (σ m) (g m) x)) ∈ R := by
  classical
  let := hS.fintype
  obtain ⟨F,hF,hrel⟩ := finite_relative_catalog
    (fun z : M × I => g z.1 z.2) (fun z => clear z.1 z.2)
    (fun z : S × I => (z.1.val z.2).toSL2R)
  let := hF.fintype
  let coord := fun f : I → F => WithLp.toLp 2 (fun i => (f i).val • UpperHalfPlane.I)
  refine ⟨range coord, finite_range coord, ?_⟩
  intro m x hx deck
  rw [normalize_translate]
  let j := σ m
  let lift := fun i => (toTile x (j i))⁻¹
  let z := fun i => g m i * (gammaSL 1 (lift i) * ((normalize x) (j i)).toSL2R)
  have hf (i) : relativeFrame (z i) ∈ F := hrel (m,i) (⟨normalize x,hx⟩,j i) (lift i)
  refine ⟨fun i => ⟨_,hf i⟩, ?_⟩
  ext1 i
  change relativeFrame (z i) • UpperHalfPlane.I =
    gammaSL 1 (toBaseTile (g m i • x (j i))) • (g m i • x (j i))
  have hz : z i • UpperHalfPlane.I = g m i • x (j i) := by
    change (g m i * (gammaSL 1 ((toTile x (j i))⁻¹) * ((normalize x) (j i)).toSL2R)) •
      UpperHalfPlane.I = _
    rw [mul_smul,mul_smul,UpperHalfPlane.toSL2R_smul_I,map_inv]
    exact congrArg (fun p : UpperHalfPlane => g m i • p)
      (inv_smul_smul (gammaSL 1 (toTile x (j i))) (x (j i)))
  rw [relativeFrame,mul_smul,hz]

/-- Both endpoints of a quotient wire are obtained from this one local
lifted type with one common tile translation, preserving their distance. -/
def Realizes {d : ℕ} (x y : SurfaceHost I (d+1)) (t : HyperbolicHost I × HyperbolicHost I) : Prop :=
  ∃ b : I → gamma 1, productProjection (d+1) (translatePoint b t.1) = x ∧
    productProjection (d+1) (translatePoint b t.2) = y ∧ dist t.1 t.2 = dist x y

/-- Bounded quotient wires with endpoints in a finite relative site catalog
have a finite set of ordered, jointly lifted endpoint pairs, uniform in the level. -/
theorem finite_pairs {S : Set (HyperbolicHost I)} (hS : S.Finite) (L : ℝ) :
    ∃ T : Set (HyperbolicHost I × HyperbolicHost I), T.Finite ∧
      ∀ d (x y : SurfaceHost I (d+1)), relative d x ∈ S → relative d y ∈ S →
        dist x y ≤ L → ∃ t ∈ T, Realizes x y t := by
  classical
  obtain ⟨r,hr⟩ := (hS.image (fun z => dist (productOrigin I) z)).bddAbove
  let moves := {k : I → gamma 1 | moveLength k ≤ r+L+r}
  have hm : moves.Finite := finite_bounded_moves _
  let := hS.fintype
  let := hm.fintype
  let f := fun t : S × moves × S => (t.1.val, translatePoint t.2.1.val t.2.2.val)
  refine ⟨range f,finite_range f,?_⟩
  intro d x y hx hy hlen
  obtain ⟨u,hu,_⟩ := productProjection_closest_lift (productOrigin I) x
  obtain ⟨v,hv,hd⟩ := productProjection_closest_lift u y
  rw [hu] at hd
  have hux : normalize u ∈ S := by rw [← relative_projection d u,hu]; exact hx
  have hvy : normalize v ∈ S := by rw [← relative_projection d v,hv]; exact hy
  let k := toTile u * (toTile v)⁻¹
  have hk : translatePoint k (normalize v) = translatePoint (toTile u) v := by
    dsimp only [k,normalize]
    rw [translate_mul,translate_inv]
  have hdist : dist (normalize u) (translatePoint k (normalize v)) = dist x y := by
    rw [hk,normalize,(translatePoint_isometry _).dist_eq,hd]
  have hkm : k ∈ moves := by
    change dist (productOrigin I) (translatePoint k (productOrigin I)) ≤ r+L+r
    have hb := hr (show dist (productOrigin I) (normalize u) ∈ _ from ⟨_,hux,rfl⟩)
    have he := hr (show dist (productOrigin I) (normalize v) ∈ _ from ⟨_,hvy,rfl⟩)
    have hlast : dist (translatePoint k (normalize v)) (translatePoint k (productOrigin I)) ≤ r := by
      rw [(translatePoint_isometry k).dist_eq,dist_comm]; exact he
    linarith only [hb,hlast,hdist,hlen,
      dist_triangle (productOrigin I) (normalize u) (translatePoint k (normalize v)),
      dist_triangle (productOrigin I) (translatePoint k (normalize v)) (translatePoint k (productOrigin I))]
  refine ⟨(normalize u,translatePoint k (normalize v)), ⟨(⟨_,hux⟩,⟨_,hkm⟩,⟨_,hvy⟩),rfl⟩,
    (toTile u)⁻¹, ?_, ?_,hdist⟩
  · change productProjection (d+1) (translatePoint (toTile u)⁻¹ (translatePoint (toTile u) u)) = x
    rw [translate_inv,hu]
  · change productProjection (d+1) (translatePoint (toTile u)⁻¹ (translatePoint k (normalize v))) = y
    rw [hk,translate_inv,hv]

/-- An oriented relative segment as used by the next round's frame motion. -/
structure SegmentType (I : Type*) [Fintype I] where
  /-- Lifted representative center. -/
  center : HyperbolicHost I
  /-- Product unit tangent, including the speeds of all factors. -/
  direction : PiLp 2 (fun _ : I => ℂ)
  /-- Half-length of the segment. -/
  radius : ℝ
  unit : ‖direction‖ = 1
  positive : 0 < radius

/-- Both oriented endpoints of a relative segment type. -/
noncomputable def SegmentType.ends (s : SegmentType I) : HyperbolicHost I × HyperbolicHost I :=
  (shiftTo s.center (productLine s.direction (-s.radius)), shiftTo s.center (productLine s.direction s.radius))

/-- Positive charged wires admit a finite level-independent catalog including
their lengths, midpoint positions and oriented tangent data. -/
theorem finite_segments {S : Set (HyperbolicHost I)} (hS : S.Finite) (L : ℝ) :
    ∃ V : Set (SegmentType I), V.Finite ∧ ∀ d (x y : SurfaceHost I (d+1)),
      relative d x ∈ S → relative d y ∈ S → x ≠ y → dist x y ≤ L →
        ∃ v ∈ V, Realizes x y v.ends := by
  classical
  obtain ⟨T,hT,h⟩ := finite_pairs hS L
  let U := {t ∈ T | t.1 ≠ t.2}
  have hU : U.Finite := hT.subset fun _ ht => ht.1
  let := hU.fintype
  have line (t : U) := exists_product_midpoint_line t.val.1 t.val.2 t.property.2
  choose c v hv hl hr using line
  let f := fun t : U => (⟨c t,v t,dist t.val.1 t.val.2 / 2,hv t,half_pos (dist_pos.mpr t.property.2)⟩ : SegmentType I)
  refine ⟨range f,finite_range f,?_⟩
  intro d x y hx hy hne hb
  obtain ⟨t,ht,realizes⟩ := h d x y hx hy hb
  have hn : t.1 ≠ t.2 := by
    obtain ⟨_,_,_,hd⟩ := realizes
    exact dist_pos.mp (hd.symm ▸ dist_pos.mpr hne)
  let u : U := ⟨t,ht,hn⟩
  refine ⟨f u,⟨u,rfl⟩,?_⟩
  have eq : (f u).ends = t := Prod.ext (hl u) (hr u)
  rw [eq]; exact realizes

end Shortening.Catalog

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverLorentzSubdivisionCounts
section
/-!
# Site loads during geodesic subdivision

The table for each hop sends records to one fixed offset of the initial
tile. Consequently the fan-in and fan-out are bounded independently of
the congruence level, for both public records and expanded bit slots.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Set Finset

section Arrays

variable {G S J : Type*} [Group G] [Fintype S] [Fintype J]

/-- Charge each wire at its initial tile and separate the charges by move type. -/
def sourceMass (rows : G → S → ℝ) (g : G) : ℝ := ∑ s, rows g s

/-- Reassign one copy of each record to each prescribed segment slot, preserving its mass. -/
def slotMass (rows : G → S → ℝ) (offset : S × J → G) (b : G) : ℝ :=
  ∑ t : S × J, rows (b * (offset t)⁻¹) t.1

/-- Bounded initial load per tile implies bounded load at every fixed slot type. -/
theorem slotMass_le_max (rows : G → S → ℝ) (offset : S × J → G) {M : ℝ}
    (hpos : ∀ g s, 0 ≤ rows g s) (hM : ∀ g, sourceMass rows g ≤ M) (b : G) :
    slotMass rows offset b ≤ Fintype.card (S × J) * M := by
  calc
    _ ≤ ∑ _t : S × J, M := by
      apply sum_le_sum
      intro t _
      exact (single_le_sum (fun s _ => hpos _ s) (mem_univ t.1)).trans (hM _)
    _ = _ := by simp

/-- Squared midpoint loads are bounded using Cauchy–Schwarz and the fact that every
fixed carry acts as a permutation of the tile names. -/
theorem slotMass_energy [Fintype G] (rows : G → S → ℝ) (offset : S × J → G)
    (hpos : ∀ g s, 0 ≤ rows g s) :
    ∑ b, (slotMass rows offset b)^2 ≤
      (Fintype.card (S × J) : ℝ)^2 * ∑ a, (sourceMass rows a)^2 := by
  let T := Fintype.card (S × J)
  have term (b : G) (t : S × J) : rows (b*(offset t)⁻¹) t.1 ^ 2 ≤ sourceMass rows (b*(offset t)⁻¹)^2 :=
    pow_le_pow_left₀ (hpos _ _) (single_le_sum (fun s _ => hpos _ s) (mem_univ t.1)) 2
  calc
    _ ≤ ∑ b, (T:ℝ) * ∑ t : S × J, sourceMass rows (b*(offset t)⁻¹)^2 := by
      apply sum_le_sum
      intro b _
      calc
        _ ≤ (T:ℝ) * ∑ t : S × J, rows (b*(offset t)⁻¹) t.1 ^ 2 := by
          simpa only [T,slotMass,card_univ] using (sq_sum_le_card_mul_sum_sq
            (s := (univ : Finset (S × J))) (f := fun t => rows (b*(offset t)⁻¹) t.1))
        _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum (fun t _ => term b t)) (Nat.cast_nonneg _)
    _ = (T:ℝ) * ∑ t : S × J, ∑ b : G, sourceMass rows (b*(offset t)⁻¹)^2 := by
      rw [← mul_sum, sum_comm]
    _ = _ := by
      have he (t : S × J) : (∑ b : G, sourceMass rows (b*(offset t)⁻¹)^2) =
          ∑ b : G, sourceMass rows b^2 :=
        Equiv.sum_comp (Equiv.mulRight ((offset t)⁻¹)) (fun b => sourceMass rows b ^ 2)
      simp_rw [he]
      simp [T,pow_two,mul_assoc]

variable {E : Type*} [Fintype E]

/-- Populate the public rows by grouping the actual wires by source tile and chosen move. -/
noncomputable def sourceRows (atTile : E → G) (move : E → S) (charge : E → ℝ) (a : G) (s : S) : ℝ := by
  classical
  exact ∑ e, if atTile e = a ∧ move e = s then charge e else 0

omit [Group G] [Fintype S] [Fintype J] in
/-- Nonnegative wire charges give nonnegative public rows. -/
theorem sourceRows_nonneg (atTile : E → G) (move : E → S) {charge : E → ℝ} (hc : ∀ e, 0 ≤ charge e) :
    ∀ a s, 0 ≤ sourceRows atTile move charge a s := by
  classical
  exact fun _ _ => sum_nonneg fun e _ => by split_ifs <;> simp_all

omit [Group G] [Fintype J] in
/-- Grouping by move preserves the source count. -/
theorem sourceMass_rows [DecidableEq G] (atTile : E → G) (move : E → S) (charge : E → ℝ) (a : G) :
    sourceMass (sourceRows atTile move charge) a = ∑ e, if atTile e = a then charge e else 0 := by
  classical
  simp only [sourceMass,sourceRows]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  by_cases h : atTile e = a <;> simp [h]

/-- The histogram with carries counts exactly the wires whose actual slot lands at the
specified tile. -/
theorem slotMass_rows [DecidableEq G] (atTile : E → G) (move : E → S) (charge : E → ℝ)
    (offset : S × J → G) (b : G) :
    slotMass (sourceRows atTile move charge) offset b =
      ∑ e, ∑ j : J, if atTile e * offset (move e,j) = b then charge e else 0 := by
  classical
  simp only [slotMass,sourceRows]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_eq_single (move e)]
  · simp [eq_mul_inv_iff_mul_eq]
  · intro s _ hs
    simp [Ne.symm hs]
  · simp

end Arrays

open BorderVNP.Epoch
open scoped Classical

variable {I : Type*} [Fintype I] {L h : ℝ}

/-- Exact histogram of physical midpoints, with wires indexed by their actual start and move. -/
theorem midpoint_histogram {E : Type*} [Fintype E] (d : ℕ) (a : E → I → gamma 1)
    (s : E → allowedMoves I L) (charge : E → ℝ) (b : I → Deck (d+1)) :
    slotMass (sourceRows (fun e => reduceMove d (a e)) s charge)
      (fun t : Hop I L h => reduceMove d (hopCarry t (1/2))) b =
    ∑ e, ∑ j : Fin (hopCount L h), if productAddress d (productProjection (d+1)
      (translatePoint (a e) (hopPosition (s e,j) (1/2)))) = b then charge e else 0 := by
  classical
  simp_rw [hopAddress]
  exact slotMass_rows _ _ _ _ _

/-- Midpoint concentration after subdivision is bounded by the site-incidence concentration
times the fixed catalog size. Incoming endpoint incidences may also be charged in `ends`. -/
theorem initial_concentration_le (d : ℕ) (rows : (I → Deck (d+1)) → allowedMoves I L → ℝ)
    (ends : (I → Deck (d+1)) → ℝ) (hpos : ∀ a s, 0 ≤ rows a s)
    (he : ∀ a, sourceMass rows a ≤ ends a) :
    Real.sqrt (Fintype.card (I → Deck (d+1))) *
      Real.sqrt (∑ b, (slotMass rows (fun t : Hop I L h => reduceMove d (hopCarry t (1/2))) b)^2) ≤
    Fintype.card (Hop I L h) * (Real.sqrt (Fintype.card (I → Deck (d+1))) *
      Real.sqrt (∑ a, (ends a)^2)) := by
  have hsum : (∑ a, (sourceMass rows a)^2) ≤ ∑ a, (ends a)^2 :=
    sum_le_sum (fun a _ => pow_le_pow_left₀ (sum_nonneg (fun s _ => hpos a s)) (he a) 2)
  have hz := (slotMass_energy rows (fun t : Hop I L h => reduceMove d (hopCarry t (1/2))) hpos).trans
    (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))
  have hroot := Real.sqrt_le_sqrt hz
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _)] at hroot
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg _)

/-- Retaining the old tile records and adding the new first-end, equality-site and last-end
records costs a level-independent multiple of the input per-tile bound. The same proof
applies with expanded records charged by their slot widths. -/
theorem subdivision_tile_load_le (d : ℕ) (rows : (I → Deck (d+1)) → allowedMoves I L → ℝ)
    (retained : (I → Deck (d+1)) → ℝ) {M : ℝ} (hpos : ∀ a s, 0 ≤ rows a s)
    (he : ∀ a, sourceMass rows a ≤ M) (hr : ∀ a, retained a ≤ M) (b : I → Deck (d+1)) :
    retained b + slotMass rows (fun t : Hop I L h => reduceMove d (hopCarry t 0)) b +
      slotMass rows (fun t : Hop I L h => reduceMove d (hopCarry t 0)) b +
      slotMass rows (fun t : Hop I L h => reduceMove d (hopCarry t 1)) b ≤
      (1 + 3*(Fintype.card (Hop I L h) : ℝ))*M := by
  have hs (f : ℝ) := slotMass_le_max rows (fun t : Hop I L h => reduceMove d (hopCarry t f)) hpos he b
  linarith only [hr b,hs 0,hs 1]

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverLorentzSitePack
section
/-!
# Subdividing the charged cables of a site pack

At an initial site each charged cable has an allowed move from its starting
address to its final address. The identity subdivision retains every external
port, gives every hop a fresh shared index, and inserts equality tables only on
charged wires. The independent physical placement of the resulting network
uses the corresponding translated geodesic catalog.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open BorderVNP.Epoch BorderVNP.Shortening BorderVNP.Crossing
open scoped Classical

variable {I : Type*} [Fintype I] {L h : ℝ} {D d : ℕ} {P R : Type*} {bits : P → ℕ}

/-- Concrete site addresses and allowed moves for the designated charged edges. -/
structure SiteRoutes (p : Pack D P bits R) (I : Type*) [Fintype I] (d : ℕ) (L : ℝ) where
  /-- Integral representatives of the product site addresses. -/
  origin : p.layout.Site → I → gamma 1
  /-- Exactly the nonlocal charged cables to subdivide. -/
  active : p.layout.Edge → Bool
  /-- Each such wire is one of the fixed site moves. -/
  step : (e : p.layout.Edge) → active e → allowedMoves I L
  /-- Final and initial tile addresses agree with the registered move at this cover level. -/
  aligned : ∀ e (he : active e), reduceMove d (origin (p.layout.dst e)) =
    reduceMove d (origin (p.layout.src e)) * reduceMove d (step e he).val

namespace SiteRoutes

variable {p : Pack D P bits R} (r : SiteRoutes p I d L)

/-- Equality sites for internal index subdivision. Placement in the hyperbolic host is
provided separately by `physical`, as in the general pack representation. -/
noncomputable def routes (h : ℝ) : Network.WireRoutes p.layout where
  interior e := if r.active e then ⌈L/h⌉₊ else 0
  place _ _ := ⟨0,by simp⟩

/-- The exact pack with the equality factors and all the split cable indices. -/
noncomputable def subdivided [CommSemiring R] (h : ℝ) : Pack D P bits R :=
  ⟨p.layout.subdivide (r.routes h),p.layout.subdivideTables (r.routes h) p.table⟩

/-- Subdivision preserves the complete tensor on all external port assignments. -/
theorem tensor_subdivided [CommSemiring R] (h : ℝ) : (r.subdivided h).tensor = p.tensor := by
  funext x
  exact p.layout.value_subdivide (r.routes h) p.table x

/-- The product site corresponding to the address of an original pack vertex. -/
noncomputable def site (v : p.layout.Site) : SurfaceHost I (d+1) :=
  productProjection (d+1) (translatePoint (r.origin v) (productOrigin I))

private theorem site_of_move {e : p.layout.Edge} (he : r.active e) :
    productProjection (d+1) (translatePoint (r.origin (p.layout.src e))
      (translatePoint (r.step e he).val (productOrigin I))) = r.site (p.layout.dst e) := by
  apply PiLp.ext
  intro i
  have hr := congrFun (r.aligned e he) i
  change ((r.origin (p.layout.dst e) i : gamma 1) : Deck (d+1)) =
    ↑(r.origin (p.layout.src e) i) * ↑((r.step e he).val i) at hr
  rw [← QuotientGroup.mk_mul] at hr
  have hs := congrArg (deckSite d) hr.symm
  change projectPoint (d+1) (gammaSL 1 (r.origin (p.layout.src e) i) •
    (gammaSL 1 ((r.step e he).val i) • UpperHalfPlane.I)) = _
  rw [← mul_smul,← map_mul]
  exact hs

/-- The actual quotient location of every old vertex and every inserted equality vertex. -/
noncomputable def physical (h : ℝ) :
    (p.layout.subdivide (r.routes h)).Site → SurfaceHost I (d+1) :=
  Sum.elim r.site (fun j => if he : r.active j.1 then
    productProjection (d+1) (translatePoint (r.origin (p.layout.src j.1))
      ((moveLine (r.step j.1 he)).atTime (((j.2.val:ℝ)+1)*hopLength h (r.step j.1 he))))
    else r.site (p.layout.src j.1))

/-- Every charged index in the subdivided tensor network belongs to the geometric catalog. -/
theorem hop_index {e : p.layout.Edge} (he : r.active e)
    (j : Fin ((r.routes h).interior e + 1)) : j.val < hopCount L h := by
  simpa only [routes,he,ite_true,hopCount] using j.isLt

/-- The source slot of every charged hop is the translated initial endpoint in the catalog. -/
theorem physical_source {e : p.layout.Edge} (he : r.active e)
    (j : Fin ((r.routes h).interior e + 1)) :
    r.physical h ((p.layout.subdivide (r.routes h)).src ⟨e,j⟩) =
      productProjection (d+1) (translatePoint (r.origin (p.layout.src e))
        (hopPosition (r.step e he, ⟨j.val,r.hop_index he j⟩) 0)) := by
  refine Fin.cases ?_ (fun i => ?_) j
  · change r.site (p.layout.src e) = _
    rw [hopPosition_first _ _ rfl]
    rfl
  · simp only [Network.subdivide,Fin.cases_succ,physical,Sum.elim_inr,he,reduceDIte,
      hopPosition,Fin.val_succ,Nat.cast_add,Nat.cast_one,add_zero]

/-- The target slot of every charged hop is the translated final endpoint in the catalog. -/
theorem physical_target {e : p.layout.Edge} (he : r.active e)
    (j : Fin ((r.routes h).interior e + 1)) :
    r.physical h ((p.layout.subdivide (r.routes h)).dst ⟨e,j⟩) =
      productProjection (d+1) (translatePoint (r.origin (p.layout.src e))
        (hopPosition (r.step e he, ⟨j.val,r.hop_index he j⟩) 1)) := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [Network.subdivide,Fin.lastCases_last,physical,Sum.elim_inl]
    rw [hopPosition_last _ _ (by simp [routes,he,hopCount])]
    exact (r.site_of_move he).symm
  · simp only [Network.subdivide,Fin.lastCases_castSucc,physical,Sum.elim_inr,he,reduceDIte,
      hopPosition,Fin.val_castSucc]

/-- Every physically placed charged hop has length at most the chosen subdivision scale. -/
theorem physical_hop_le {e : p.layout.Edge} (he : r.active e) (hh : 0 < h)
    (j : Fin ((r.routes h).interior e + 1)) :
    dist (r.physical h ((p.layout.subdivide (r.routes h)).src ⟨e,j⟩))
      (r.physical h ((p.layout.subdivide (r.routes h)).dst ⟨e,j⟩)) ≤ hopLength h (r.step e he) := by
  rw [r.physical_source he,r.physical_target he]
  exact (productProjection_dist_le _ _ _).trans_eq (((translatePoint_isometry _).dist_eq _ _).trans
    (dist_hopPosition hh _))

/-- The true network length of the subdivided pack is bounded by the initial total charged
width times the site-move budget. -/
theorem chargedLength_subdivided (hh : 0 < h) :
    chargedLength (p.layout.subdivide (r.routes h)) (r.physical h) (fun j => r.active j.1) ≤
      L * ∑ e, if r.active e then (p.layout.width e : ℝ) else 0 := by
  classical
  unfold chargedLength
  erw [Fintype.sum_sigma]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  by_cases he : r.active e
  · simp only [he,ite_true]
    calc
      _ ≤ ∑ _j : Fin ((r.routes h).interior e + 1), (p.layout.width e : ℝ) * hopLength h (r.step e he) := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (r.physical_hop_le he hh j) (Nat.cast_nonneg _)
      _ = (p.layout.width e:ℝ)*moveLength (r.step e he).val := by
        have hn : (hopCount L h : ℝ) ≠ 0 := by simp [hopCount]; positivity
        have hc : (r.routes h).interior e + 1 = hopCount L h := by simp [routes,he,hopCount]
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hc,hopLength]
        field_simp
      _ ≤ _ := by
        rw [mul_comm L]
        exact mul_le_mul_of_nonneg_left (mem_allowedMoves.mp (r.step e he).2).2 (Nat.cast_nonneg _)
  · simp [he]

end SiteRoutes
end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverLorentzHopCatalog
section
/-!
# Oriented segment templates and the transition back to site packs

The subdivision geodesics have strictly positive, level-independent lengths.
Their finitely many endpoint pairs admit the normalized midpoint presentation
used by the frame motions. When an epoch rounds its short segments back to
sites, the resulting pack carries an allowed route for every nonlocal charged
wire, ready for the next epoch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix Set UpperHalfPlane BorderVNP.Epoch BorderVNP.Shortening
open scoped Classical

variable {I : Type*} [Fintype I] {L h : ℝ}

/-- The geometric midpoint and oriented unit tangent template of one catalog segment. -/
structure FramedHop (t : Hop I L h) where
  /-- Center in the lifted host. -/
  center : HyperbolicHost I
  /-- Unit product direction, including possible zero component speeds. -/
  direction : PiLp 2 (fun _ : I => ℂ)
  /-- Unit speed on the full product. -/
  unit : ‖direction‖ = 1
  /-- The catalog's first endpoint. -/
  first : shiftTo center (productLine direction (-(hopLength h t.1/2))) = hopPosition t 0
  /-- The catalog's second endpoint. -/
  last : shiftTo center (productLine direction (hopLength h t.1/2)) = hopPosition t 1

/-- Fix an oriented midpoint line for each of the finitely many strictly positive catalog hops. -/
noncomputable def framedHop (hh : 0 < h) (t : Hop I L h) : FramedHop t := by
  apply Classical.choice
  have hp : 0 < dist (hopPosition t 0) (hopPosition t 1) :=
    (dist_hopPosition hh t).symm ▸ (hopLength_bounds hh t.1).1
  obtain ⟨c,v,hv,ha,hb⟩ := exists_product_midpoint_line _ _ (dist_pos.mp hp)
  rw [dist_hopPosition hh t] at ha hb
  exact ⟨⟨c,v,hv,ha,hb⟩⟩

/-- The oriented template gives a fixed integral carry for the tile of its center. -/
noncomputable def centerCarry (hh : 0 < h) (t : Hop I L h) : I → gamma 1 :=
  fun i => (Frame.toBaseTile ((framedHop hh t).center i))⁻¹

/-- The tile in which an oriented midpoint is binned is a table offset of its start tile. -/
theorem centerAddress (hh : 0 < h) (t : Hop I L h) (d : ℕ) (a : I → gamma 1) :
    productAddress d (productProjection (d+1) (translatePoint a (framedHop hh t).center)) =
      reduceMove d a * reduceMove d (centerCarry hh t) := productAddress_translate _ _ _

/-- Along the true fixed geodesic, all points of a catalog hop stay within the overall
site displacement budget. -/
theorem hop_in_ball (hh : 0 < h) (t : Hop I L h) {f : ℝ} (hf : f ∈ Icc 0 1) :
    hopPosition t f ∈ Metric.closedBall (productOrigin I) L := by
  have hn : (hopCount L h : ℝ) ≠ 0 := by simp [hopCount]; positivity
  have hle : (t.2.val : ℝ)+1 ≤ hopCount L h := by exact_mod_cast t.2.isLt
  have hp := (hopLength_bounds hh t.1).1
  rw [Metric.mem_closedBall,hopPosition,← (moveLine t.1).start,(moveLine t.1).isometry.dist_eq,Real.dist_eq,sub_zero]
  rw [abs_of_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) hf.1) hp.le)]
  calc
    _ ≤ (hopCount L h : ℝ)*hopLength h t.1 := mul_le_mul_of_nonneg_right (by linarith [hf.2]) hp.le
    _ = moveLength t.1.val := by dsimp [hopLength]; field_simp
    _ ≤ L := (mem_allowedMoves.mp t.1.2).2

/-- Beyond a fixed level the actual projected, translated wire has precisely its catalogued
length at each subdivision hop. -/
theorem eventually_hop_length (hh : 0 < h) : ∃ l, ∀ d ≥ l, ∀ (a : I → gamma 1) (t : Hop I L h),
    dist (productProjection d (translatePoint a (hopPosition t 0)))
      (productProjection d (translatePoint a (hopPosition t 1))) = hopLength h t.1 := by
  obtain ⟨l,hl⟩ := eventually_productProjection_isometry (I := I) L
  refine ⟨l,?_⟩
  intro d hd a t
  let o := translatePoint a (productOrigin I)
  have hin (f : ℝ) (hf : f ∈ Icc 0 1) : translatePoint a (hopPosition t f) ∈ Metric.closedBall o L :=
    ((translatePoint_isometry a).dist_eq _ _).le.trans (hop_in_ball hh t hf)
  exact ((hl d hd o).dist_eq ⟨_,hin 0 (by simp)⟩ ⟨_,hin 1 (by simp)⟩).trans
    (((translatePoint_isometry a).dist_eq _ _).trans (dist_hopPosition hh t))

/-- All short endpoint pairs round to a pack with genuine allowed site moves, uniformly over
the tensor tables, the nonlocal subset, and the depth of the cover. -/
theorem rounded_site_routes (h : ℝ) : ∃ L : ℝ, 0 < L ∧
    (∀ s : I → gamma 1, s ≠ 1 → (∀ i, s i = 1 ∨ (s i).val ∈ routingGenerators) → s ∈ allowedMoves I L) ∧
    ∀ {D d : ℕ} {P R : Type*} {bits : P → ℕ} (p : Pack D P bits R)
      (atPoint : p.layout.Site → SurfaceHost I (d+1)) (charged : p.layout.Edge → Bool),
    (∀ e, charged e → dist (atPoint (p.layout.src e)) (atPoint (p.layout.dst e)) ≤ h) →
    ∃ routes : SiteRoutes p I d L, (∀ v, reduceMove d (routes.origin v) = productAddress d (atPoint v)) ∧
      (∀ e, routes.active e ↔ charged e ∧
        productAddress d (atPoint (p.layout.src e)) ≠ productAddress d (atPoint (p.layout.dst e))) ∧
      ∀ v i, routes.site v i = roundedSite d (atPoint v i) := by
  obtain ⟨L,hL,hgen,hpair⟩ := exists_move_budget (I := I) h
  refine ⟨L,hL,hgen,?_⟩
  intro D d P R bits p pos charged hc
  let a (v : p.layout.Site) (i : I) : gamma 1 := (productAddress d (pos v) i).out
  have ha (v : p.layout.Site) : reduceMove d (a v) = productAddress d (pos v) :=
    funext (fun i => Quotient.out_eq _)
  let active (e : p.layout.Edge) := decide (charged e ∧
    productAddress d (pos (p.layout.src e)) ≠ productAddress d (pos (p.layout.dst e)))
  have hs (e : p.layout.Edge) (he : active e) : ∃ s ∈ allowedMoves I L,
      productAddress d (pos (p.layout.dst e)) = productAddress d (pos (p.layout.src e)) * reduceMove d s := by
    have he' := of_decide_eq_true he
    exact hpair d _ _ (hc e he'.1) he'.2
  let routes : SiteRoutes p I d L :=
    { origin := a, active := active, step := fun e he => ⟨(hs e he).choose,(hs e he).choose_spec.1⟩
      aligned := fun e he => by rw [ha,ha]; exact (hs e he).choose_spec.2 }
  refine ⟨routes,ha,fun e => by simp [routes,active],?_⟩
  intro v i
  exact congrArg (deckSite d) (congrFun (ha v) i)

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverLorentzSubdivisionRecords
section
/-!
# The exact record accounting of wire subdivision

At each old box its payload, port intervals and the original cable end records
are retained. An inserted equality site adds precisely one box and two ends of
the width of its cable. This formula applies to both public and expanded counts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open BorderVNP.Crossing BorderVNP.Shortening Finset
open scoped Classical

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}

/-- Exact public and expanded counts at arbitrary tested sites after equality subdivision. -/
theorem subdivision_records_eq (N : Network D P bits) (routes : Network.WireRoutes N)
    (expanded : Bool) (prior payload : N.Site → ℕ)
    (test : (N.subdivide routes).Site → Prop) :
    localRecords (N.subdivide routes) expanded (Sum.elim prior (fun _ => 0))
      (Sum.elim payload (fun _ => 0)) test =
      localRecords N expanded prior payload (fun v => test (.inl v)) +
        ∑ e : N.Edge, ∑ j : Fin (routes.interior e), if test (.inr ⟨e,j⟩) then
          1+2*recordCost expanded (N.width e) else 0 := by
  let endCost (e : N.Edge) := recordCost expanded (N.width e)
  let eqCount (e : N.Edge) (j : Fin (routes.interior e)) :=
    if test (.inr ⟨e,j⟩) then 1 else 0
  let ends (e : N.Edge) (j : Fin (routes.interior e)) :=
    if test (.inr ⟨e,j⟩) then endCost e else 0
  have hs (e : N.Edge) : (∑ j : Fin (routes.interior e+1),
      if test ((N.subdivide routes).src ⟨e,j⟩) then endCost e else 0) =
      (if test (.inl (N.src e)) then endCost e else 0) + ∑ j, ends e j := by
    rw [Fin.sum_univ_succ]; rfl
  have hd (e : N.Edge) : (∑ j : Fin (routes.interior e+1),
      if test ((N.subdivide routes).dst ⟨e,j⟩) then endCost e else 0) =
      (∑ j, ends e j) + (if test (.inl (N.dst e)) then endCost e else 0) := by
    rw [Fin.sum_univ_castSucc]
    simp [Network.subdivide,ends]
  have hbox :
      testedWidth (fun v : (N.subdivide routes).Site =>
        boxCost expanded (Sum.elim prior (fun _ => 0) v) (Sum.elim payload (fun _ => 0) v)) test =
      testedWidth (fun v : N.Site => boxCost expanded (prior v) (payload v)) (fun v => test (.inl v)) +
        ∑ e, ∑ j, eqCount e j := by
    unfold testedWidth
    erw [Fintype.sum_sum_type]
    congr 1
    rw [Fintype.sum_sigma]
    simp [eqCount,boxCost,recordCost]
  have hsrc : testedWidth (fun f => recordCost expanded ((N.subdivide routes).width f))
      (fun f => test ((N.subdivide routes).src f)) =
      testedWidth (fun e => endCost e) (fun e => test (.inl (N.src e))) + ∑ e, ∑ j, ends e j := by
    unfold testedWidth
    erw [Fintype.sum_sigma]
    change (∑ e, ∑ j, if test ((N.subdivide routes).src ⟨e,j⟩) then endCost e else 0) = _
    simp_rw [hs]; rw [sum_add_distrib]
  have hdst : testedWidth (fun f => recordCost expanded ((N.subdivide routes).width f))
      (fun f => test ((N.subdivide routes).dst f)) =
      (∑ e, ∑ j, ends e j) + testedWidth (fun e => endCost e) (fun e => test (.inl (N.dst e))) := by
    unfold testedWidth
    erw [Fintype.sum_sigma]
    change (∑ e, ∑ j, if test ((N.subdivide routes).dst ⟨e,j⟩) then endCost e else 0) = _
    simp_rw [hd]; rw [sum_add_distrib]
  have hlocal (e : N.Edge) (j : Fin (routes.interior e)) :
      (if test (.inr ⟨e,j⟩) then 1+2*recordCost expanded (N.width e) else 0) =
      eqCount e j + (ends e j + ends e j) := by
    by_cases h : test (.inr ⟨e,j⟩) <;> simp [eqCount,ends,endCost,h,two_mul]
  unfold localRecords
  rw [hbox,hsrc,hdst]
  simp_rw [hlocal,sum_add_distrib]
  change _ = _ + _
  dsimp only [endCost,Network.subdivide]
  omega

/-- The distinguished center is itself the selected representative of its base-tile address. -/
theorem baseTile_origin : Frame.toBaseTile UpperHalfPlane.I = 1 := by
  let o := UpperHalfPlane.I
  have hd : o ∈ dirichlet 1 := fun u => (dist_self o).le.trans dist_nonneg
  have hm : o ∈ planeTile 0 := by
    refine ⟨hd,?_⟩
    intro u hu
    have hh := hu u
    rw [dist_self] at hh
    have h := dist_eq_zero.mp (le_antisymm hh dist_nonneg)
    rw [h]
  have h1 : gammaSL 1 1 • o ∈ planeTile 0 := by simpa using hm
  exact (existsUnique_mem_planeTile 0 o).unique (Frame.toBaseTile_mem _) h1

variable {I : Type*} [Fintype I] {d : ℕ} {L h : ℝ} {R : Type*} {p : Pack D P bits R}

namespace SiteRoutes

omit [Fintype P] in
/-- Site representatives reconstruct the original deck address, including at the base site. -/
theorem address_site (r : SiteRoutes p I d L) (v : p.layout.Site) :
    productAddress d (r.site v) = reduceMove d (r.origin v) := by
  rw [site,productAddress_translate]
  have h1 : productAddress d (productProjection (d+1) (productOrigin I)) = 1 := by
    funext i
    change (↑(Frame.toBaseTile UpperHalfPlane.I)⁻¹ : Deck (d+1)) = 1
    simp [baseTile_origin]
  rw [h1,mul_one]

omit [Fintype P] in
/-- Each inserted equality site is the end of its preceding charged hop. -/
theorem physical_equality (r : SiteRoutes p I d L) {e : p.layout.Edge} (he : r.active e)
    (j : Fin ((r.routes h).interior e)) :
    r.physical h (.inr ⟨e,j⟩) =
      productProjection (d+1) (translatePoint (r.origin (p.layout.src e))
        (hopPosition (r.step e he,⟨j.val,r.hop_index he j.castSucc⟩) 1)) := by
  simp only [physical,Sum.elim_inr,he,reduceDIte,hopPosition]

end SiteRoutes
end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverLorentzSiteLoad
section
/-!
# Per-tile descriptor and expanded bounds for the actual subdivided pack

Grouping old cable ends by source address and move is enough to bound all new
equality boxes and their two ends. The incoming data of any old box, including
previously retained history, remains at its actual site.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open BorderVNP.Crossing BorderVNP.Shortening Finset
open scoped Classical

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {I : Type*} [Fintype I]
  {d : ℕ} {L h : ℝ} {R : Type*} {p : Pack D P bits R}

/-- Source address of each old cable in the product deck group. -/
def sourceAddress (r : SiteRoutes p I d L) (e : p.layout.Edge) : I → Deck (d+1) :=
  reduceMove d (r.origin (p.layout.src e))

/-- Noncharged wires use the empty code, which produces no intermediate equality site. -/
noncomputable def moveCode (r : SiteRoutes p I d L) (e : p.layout.Edge) : Option (allowedMoves I L) :=
  if he : r.active e then some (r.step e he) else none

/-- Endpoint carry of a catalog hop. A dummy code can be charged at its own source. -/
noncomputable def endCarry (d : ℕ) (t : Option (allowedMoves I L) × Fin (hopCount L h)) : I → Deck (d+1) :=
  t.1.elim 1 (fun s => reduceMove d (hopCarry (s,t.2) 1))

omit [Fintype P] in
/-- Each real equality box and its two ends are charged at a true endpoint of the preceding
hop. The terminal hop in the upper bound may contribute an additional record. -/
private theorem equality_load (r : SiteRoutes p I d L) (expanded : Bool) (b : I → Deck (d+1))
    (e : p.layout.Edge) :
    (∑ j : Fin ((r.routes h).interior e), if productAddress d (r.physical h (.inr ⟨e,j⟩)) = b then
      1+2*recordCost expanded (p.layout.width e) else 0) ≤
    3 * ∑ j : Fin (hopCount L h), if r.sourceAddress e * endCarry d (r.moveCode e,j) = b then
      recordCost expanded (p.layout.width e) else 0 := by
  by_cases he : r.active e
  · let n := (r.routes h).interior e
    have hn : n+1 = hopCount L h := by simp [n,routes,he,hopCount]
    let F (i : Fin (hopCount L h)) :=
      if r.sourceAddress e * endCarry d (r.moveCode e,i) = b then recordCost expanded (p.layout.width e) else 0
    have hf (j : Fin n) : productAddress d (r.physical h (.inr ⟨e,j⟩)) =
        r.sourceAddress e * endCarry d (r.moveCode e,(finCongr hn) j.castSucc) := by
      rw [r.physical_equality he,hopAddress]
      simp [moveCode,he,endCarry,sourceAddress]
      rfl
    calc
      _ ≤ ∑ j : Fin n, 3*F (finCongr hn j.castSucc) := by
        apply sum_le_sum
        intro j _
        rw [hf j]
        dsimp only [F]
        split_ifs
        · unfold recordCost; omega
        · simp
      _ ≤ ∑ i : Fin (n+1), 3*F (finCongr hn i) := by rw [Fin.sum_univ_castSucc]; omega
      _ = ∑ i : Fin (hopCount L h), 3*F i := Equiv.sum_comp (finCongr hn) (fun i => 3*F i)
      _ = _ := (mul_sum _ _ _).symm
  · have : IsEmpty (Fin ((r.routes h).interior e)) := Fin.isEmpty_iff.mpr (by simp [routes,he])
    rw [Finset.sum_of_isEmpty]
    exact Nat.zero_le _

/-- The actual `localRecords` for both modes of §6, retaining all old payloads and
histories, satisfies a bound independent of level and pack size. -/
theorem localRecords_subdivided_le (r : SiteRoutes p I d L) (expanded : Bool)
    (prior payload : p.layout.Site → ℕ) (M : ℕ)
    (old : ∀ a : I → Deck (d+1), localRecords p.layout expanded prior payload
      (fun v => reduceMove d (r.origin v) = a) ≤ M) (b : I → Deck (d+1)) :
    localRecords (p.layout.subdivide (r.routes h)) expanded (Sum.elim prior (fun _ => 0))
      (Sum.elim payload (fun _ => 0)) (fun v => productAddress d (r.physical h v) = b) ≤
      (1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L h)))*M := by
  classical
  let w (e : p.layout.Edge) := recordCost expanded (p.layout.width e)
  let rows := sourceRows r.sourceAddress r.moveCode (fun e => (w e : ℝ))
  have hpos := sourceRows_nonneg r.sourceAddress r.moveCode (fun e => Nat.cast_nonneg (w e))
  have hrow (a : I → Deck (d+1)) : sourceMass rows a ≤ (M:ℝ) := by
    rw [show rows = _ by rfl,sourceMass_rows]
    have he : testedWidth w (fun e => r.sourceAddress e = a) ≤ M := by
      apply le_trans _ (old a)
      unfold localRecords
      change testedWidth w (fun e => r.sourceAddress e = a) ≤
        _ + testedWidth w (fun e => r.sourceAddress e = a) + _ + _
      omega
    unfold testedWidth at he
    have he' : (∑ e, if r.sourceAddress e = a then w e else 0) ≤ M := by
      convert! he using 2 with e
      split_ifs <;> rfl
    exact_mod_cast he'
  have hz := slotMass_le_max rows (endCarry (h := h) d) hpos hrow b
  change slotMass (sourceRows r.sourceAddress r.moveCode (fun e => (w e:ℝ))) _ b ≤ _ at hz
  rw [slotMass_rows] at hz
  have hZ : (∑ e, ∑ j : Fin (hopCount L h), if r.sourceAddress e * endCarry d (r.moveCode e,j) = b then
      w e else 0) ≤ Fintype.card (Option (allowedMoves I L) × Fin (hopCount L h))*M := by
    exact_mod_cast hz
  rw [subdivision_records_eq]
  have horig : (fun v => productAddress d (r.physical h (.inl v)) = b) =
      fun v => reduceMove d (r.origin v) = b := by
    funext v
    change (productAddress d (r.site v) = b) = _
    rw [r.address_site]
  rw [horig]
  have hadd := sum_le_sum (s := (univ : Finset p.layout.Edge)) (fun e _ => r.equality_load (h := h) expanded b e)
  rw [← mul_sum] at hadd
  rw [add_mul,one_mul,mul_assoc]
  have final := Nat.add_le_add (old b) (hadd.trans (Nat.mul_le_mul_left 3 hZ))
  convert! final using 2
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> rfl

end Cover.SiteRoutes

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridWalks
section
/-! # Realizing host-graph walks as physical cable routes

The ordered vertices of each walk become equality boxes. Its first and last
boxes share the endpoint cell, so those two extra hops never add cross-cell load.
The same visit count controls the private equality records retained in a cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.WalkLayout

open BorderVNP.Crossing BorderVNP.Shortening Finset SimpleGraph
open scoped Classical
variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {G : Type} (graph : SimpleGraph G) (place : N.Site → G)
variable (walk : ∀ e : N.Edge, graph.Walk (place (N.src e)) (place (N.dst e)))
variable (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- One inserted equality box for every ordered vertex in the physical route. -/
abbrev routes : N.WireRoutes where
  interior e := (walk e).length + 1
  place e i := position ((walk e).getVert i.val)

/-- Old sites retain their placement. Equality sites are placed at the visited tiles. -/
abbrev cells : (N.subdivide (routes N graph place walk position)).Site → G :=
  Sum.elim place (fun p => (walk p.1).getVert p.2.val)

/-- Each vertex is counted with its multiplicity in the ordered walk. -/
theorem sum_vertex_hits {s t : G} (w : graph.Walk s t) (g : G) :
    (∑ i : Fin (w.length+1), if w.getVert i.val = g then 1 else 0) = w.support.count g := by
  induction w with
  | @nil u =>
    change (∑ _ : Fin 1, if u = g then 1 else 0) = [u].count g
    rw [Fin.sum_univ_one]
    by_cases hu : u = g <;> simp [hu]
  | @cons x y z h w ih =>
    rw [Walk.length_cons, Fin.sum_univ_succ]
    change (if x = g then 1 else 0) + (∑ i : Fin (w.length+1), if w.getVert i.val = g then 1 else 0) =
      (x :: w.support).count g
    rw [ih,List.count_cons,add_comm]
    simp

/-- At a fixed cell, the crossing load omits all same-cell wires. -/
private theorem crossing_eq {C : Type} (c : N.Site → C) (v : C) :
    N.crossingLoad c v =
      ∑ e, if c (N.src e) ≠ c (N.dst e) then
        if c (N.src e) = v then N.width e else 0 else 0 := by
  unfold Network.crossingLoad
  symm
  rw [← sum_filter]
  exact sum_subtype _ (fun _ => by simp) _

private abbrev hopSrc (e : N.Edge) (i : Fin ((walk e).length+2)) :=
  cells N graph place walk position ((N.subdivide (routes N graph place walk position)).src ⟨e,i⟩)

private abbrev hopDst (e : N.Edge) (i : Fin ((walk e).length+2)) :=
  cells N graph place walk position ((N.subdivide (routes N graph place walk position)).dst ⟨e,i⟩)

private theorem src_zero (e : N.Edge) : hopSrc N graph place walk position e 0 = place (N.src e) :=
  rfl

private theorem src_succ (e : N.Edge) (i : Fin ((walk e).length+1)) :
    hopSrc N graph place walk position e i.succ = (walk e).getVert i.val := by
  change cells N graph place walk position ((N.subdivide (routes N graph place walk position)).src ⟨e,i.succ⟩) =
    cells N graph place walk position (.inr ⟨e,i⟩)
  apply congrArg
  simp only [Network.subdivide, Fin.cases_succ]

private theorem dst_cast (e : N.Edge) (i : Fin ((walk e).length+1)) :
    hopDst N graph place walk position e i.castSucc = (walk e).getVert i.val := by
  change cells N graph place walk position ((N.subdivide (routes N graph place walk position)).dst ⟨e,i.castSucc⟩) =
    cells N graph place walk position (.inr ⟨e,i⟩)
  apply congrArg
  simp only [Network.subdivide, Fin.lastCases_castSucc]

private theorem dst_last (e : N.Edge) :
    hopDst N graph place walk position e (Fin.last ((walk e).length+1)) = place (N.dst e) := by
  change cells N graph place walk position ((N.subdivide (routes N graph place walk position)).dst ⟨e,(Fin.last ((walk e).length+1))⟩) =
    cells N graph place walk position (.inl (N.dst e))
  apply congrArg
  simp only [Network.subdivide, Fin.lastCases_last]

private theorem dst_zero (e : N.Edge) : hopDst N graph place walk position e 0 = place (N.src e) :=
  (dst_cast N graph place walk position e 0).trans (walk e).getVert_zero

/-- The outgoing cross-cell width is at most the width-weighted number of actual visits. -/
theorem crossingLoad_le (g : G) :
    (N.subdivide (routes N graph place walk position)).crossingLoad
      (cells N graph place walk position) g ≤ ∑ e, N.width e * (walk e).support.count g := by
  rw [crossing_eq]
  erw [Fintype.sum_sigma]
  apply sum_le_sum
  intro e _
  rw [← sum_vertex_hits graph, mul_sum]
  change (∑ i : Fin ((walk e).length+2), if hopSrc N graph place walk position e i ≠
    hopDst N graph place walk position e i then if hopSrc N graph place walk position e i = g then N.width e else 0
    else 0) ≤ _
  rw [Fin.sum_univ_succ, src_zero, dst_zero]
  simp only [ne_self_iff_false,ite_false,zero_add,src_succ]
  apply sum_le_sum
  intro i _
  by_cases hv : (walk e).getVert i.val = g <;> simp [hv]
  split <;> omega

/-- Every actual crossing hop is one edge of the host graph. -/
theorem adjacent (e : (N.subdivide (routes N graph place walk position)).CrossingEdge
    (cells N graph place walk position)) :
    graph.Adj (cells N graph place walk position ((N.subdivide (routes N graph place walk position)).src e.val))
      (cells N graph place walk position ((N.subdivide (routes N graph place walk position)).dst e.val)) := by
  rcases e with ⟨⟨e,i⟩,hc⟩
  change hopSrc N graph place walk position e i ≠ hopDst N graph place walk position e i at hc
  change graph.Adj (hopSrc N graph place walk position e i) (hopDst N graph place walk position e i)
  revert hc
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [src_zero,dst_zero]; simp
  · rw [src_succ]
    refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [Fin.succ_last, dst_last, Fin.val_last, Walk.getVert_length]
      simp
    · rw [Fin.succ_castSucc, dst_cast]
      intro _
      exact (walk e).adj_getVert_succ k.isLt

/-- Public and expanded private equality records use the same visit bound. Every visit
costs one inserted site and two endpoint records of the original cable width. -/
theorem fine_records [Fintype P] (expanded : Bool) (prior payload : N.Site → ℕ) (g : G) :
    localRecords (N.subdivide (routes N graph place walk position)) expanded
      (Sum.elim prior (fun _ => 0)) (Sum.elim payload (fun _ => 0))
        (fun v => cells N graph place walk position v = g) =
    localRecords N expanded prior payload (fun v => place v = g) +
      ∑ e, (1+2*recordCost expanded (N.width e)) * (walk e).support.count g := by
  rw [BorderVNP.Cover.subdivision_records_eq]
  congr 1
  apply sum_congr rfl
  intro e _
  rw [← sum_vertex_hits graph, mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases h : (walk e).getVert i.val = g <;> simp [cells,h]

end Packing.WalkLayout

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridPlacement
section
/-! # Routing a degree-three bit network into a fixed public grid

The integral width bound depends on the endpoint multiplicity, the host diameter
and its site count. The same intermediate choices control the private equality
descriptions and the congestion of all public cables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPlacement

open Crossing Shortening Finset
open scoped Classical
variable {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits)
variable {G J : Type} [Group G] [Fintype G] (place : N.Site → G)
variable (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
variable (step : J → G) (invStep : ∀ j, ∃ k, step k = (step j)⁻¹) (k h : ℕ)

/-- A public integer congestion bound shared by all allowed directed neighbor cables. -/
def cableWidth (G : Type) [Fintype G] (k h : ℕ) : ℕ :=
  8*k*(h+1) + Nat.clog 2 (Fintype.card G)

/-- The host and integer parameters determine the cap using only binary lengths. -/
theorem real_bound_le_cableWidth (G : Type) [Fintype G] [Nonempty G] (k h : ℕ) :
    8*(k:ℝ)*(h+1) + Real.log (Fintype.card G) ≤ cableWidth G k h := by
  simp only [cableWidth,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  apply add_le_add_right
  let m := Nat.clog 2 (Fintype.card G)
  have hh : (Fintype.card G : ℝ) ≤ (2:ℝ)^m := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card G)
  have ht : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ Real.log ((2:ℝ)^m) := Real.log_le_log (Nat.cast_pos.mpr Fintype.card_pos) hh
    _ = m * Real.log 2 := Real.log_pow ..
    _ ≤ m := by simpa using mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg m)

/-- The actual ordered walks, with one common public upper bound on all visit totals. -/
structure Routed where
  /-- Sequence of adjacent host sites for every fine wire. -/
  walk : ∀ e : N.Edge, (CayleyPaths.graph step invStep).Walk (place (N.src e)) (place (N.dst e))
  /-- All inserted boxes at a tile, counting each visit separately. -/
  visits : ∀ g, (∑ e, (walk e).support.count g) ≤ cableWidth G k h

/-- Bounded endpoint multiplicity and the host word diameter suffice to choose all the
private routes simultaneously. The choice requires no table contents or scalar values. -/
theorem exists_routed
    (hs : ∀ g, (univ.filter fun e => place (N.src e) = g).card ≤ k)
    (hd : ∀ g, (univ.filter fun e => place (N.dst e) = g).card ≤ k)
    (short : ∀ u : G, ∃ w : List J, w.length ≤ h ∧ (w.map step).prod = u) :
    Nonempty (Routed N place step invStep k h) := by
  obtain ⟨walk,hw⟩ := CayleyPaths.exists_walks step invStep (fun e => place (N.src e))
    (fun e => place (N.dst e)) k h hs hd short
  refine ⟨walk,fun g => ?_⟩
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_sum]
  exact (hw g).trans (real_bound_le_cableWidth G k h)

variable {N place step invStep k h} (r : Routed N place step invStep k h)

/-- The physical subdivision used for the exact equality factors in this placement. -/
abbrev wireRoutes := WalkLayout.routes N _ place r.walk position

/-- The private site-to-cell map on all original and inserted equality boxes. -/
abbrev cell := WalkLayout.cells N _ place r.walk position

/-- For a bit network the sum of all crossing widths leaving each cell is bounded by
its total visit count. -/
theorem outgoing_le (unit : ∀ e, N.width e ≤ 1) (g : G) :
    (N.subdivide (wireRoutes position r)).crossingLoad (cell position r) g ≤ cableWidth G k h := by
  apply (WalkLayout.crossingLoad_le N _ place r.walk position g).trans
  apply le_trans _ (r.visits g)
  exact sum_le_sum fun e _ => (Nat.mul_le_mul_right _ (unit e)).trans_eq (one_mul _)

/-- Bounds on private box descriptions can charge each retained original item and at
most five extra records/bit occurrences per route visit (one site and its two one-bit ends). -/
theorem private_records_le [Fintype P] (unit : ∀ e, N.width e ≤ 1)
    (expanded : Bool) (prior payload : N.Site → ℕ) (g : G) :
    localRecords (N.subdivide (wireRoutes position r)) expanded
      (Sum.elim prior (fun _ => 0)) (Sum.elim payload (fun _ => 0)) (fun v => cell position r v = g) ≤
    localRecords N expanded prior payload (fun v => place v = g) + 5 * cableWidth G k h := by
  rw [WalkLayout.fine_records]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ e, 5 * (r.walk e).support.count g := by
      apply sum_le_sum
      intro e _
      apply Nat.mul_le_mul_right
      have hu := unit e
      cases expanded with
      | false => simp [recordCost]
      | true => simp [recordCost]; omega
    _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (r.visits g)

variable [Fintype J]
include r

/-- The fine routed network is realized on exactly the public equal-width grid. All
private choices occur inside its site tables. -/
theorem exists_tables {R : Type*} [CommSemiring R] (unit : ∀ e, N.width e ≤ 1) (table : N.Tables R) :
    ∃ t : (N.cayleyGrid place position step (cableWidth G k h)).Tables R,
      ∀ x, (N.cayleyGrid place position step (cableWidth G k h)).value t x = N.value table x := by
  have near (e : (N.subdivide (wireRoutes position r)).CrossingEdge (cell position r)) :=
    (WalkLayout.adjacent N (CayleyPaths.graph step invStep) place r.walk position e).2
  exact N.exists_grid_of_routes position step (cableWidth G k h) table (wireRoutes position r)
    (cell position r) near (outgoing_le position r unit)

/-- The bottom pack on the fixed grid computes the original `b` independent batches
on the same numbered external slots. Only the internal cable widths grow by `b`. -/
theorem exists_bottom_bundle {R : Type*} [CommSemiring R] (unit : ∀ e, N.width e ≤ 1)
    (table : N.Tables R) (b : ℕ) :
    ∃ t : (N.cayleyGrid place position step (cableWidth G k h)).Tables R,
      let M := N.cayleyGrid place position step (cableWidth G k h)
      (Pack.mk (M.repeatGrid b) (M.repeatTables b t)).tensor =
        (parallelPacks (fun _ : Fin b => (⟨N,table⟩ : ValuedPack R D bits))).tensor := by
  obtain ⟨t,ht⟩ := exists_tables position r unit table
  refine ⟨t,?_⟩
  funext x
  exact ((N.cayleyGrid place position step (cableWidth G k h)).value_repeatGrid b t x).trans
    ((prod_congr rfl fun i _ => ht (fun p => x (i,p))).trans
      (Network.parallel_value (fun _ : Fin b => N) (fun _ => table) x).symm)

end Packing.GridPlacement

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridInitial
section
/-! # Ordered initial placement of the actual bit network

Each input leaf keeps its input ordinal. Other vertices cycle through the cells.
A tile thus sees only the incidences of its two bounded blocks, and the resulting
private routing realizes the public Cayley grid without changing its port numbering.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open BorderVNP.Packing BorderVNP.Packing.GridPlacement Finset
open scoped Classical
variable {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits)

/-- The physical fine sites other than the attached external leaves. -/
abbrev OtherSite := {v : N.Site // v ∉ Set.range N.attach}

/-- Number the distinct input leaves in the prescribed order and then the other sites. -/
noncomputable def siteOrder {n : ℕ} (input : P ≃ Fin n) (inject : Function.Injective N.attach) :
    N.Site ≃ Fin n ⊕ Fin (Fintype.card N.OtherSite) :=
  (Equiv.Set.sumCompl (Set.range N.attach)).symm.trans
    (((Equiv.ofInjective N.attach inject).symm.trans input).sumCongr (Fintype.equivFin _))

/-- The leaf numbering on each external port is exactly its specified public ordinal. -/
theorem siteOrder_attach {n : ℕ} (input : P ≃ Fin n) (inject : Function.Injective N.attach) (p : P) :
    N.siteOrder input inject (N.attach p) = Sum.inl (input p) := by
  simp [siteOrder,Equiv.Set.sumCompl_symm_apply_of_mem]

variable {G : Type} [Group G] [Fintype G]

/-- Public block placement for the fine sites after choosing the external and tile orders. -/
noncomputable def initialPlace {n : ℕ} (input : P ≃ Fin n) (inject : Function.Injective N.attach)
    (order : Fin (Fintype.card G) ≃ G) (v : N.Site) : G :=
  order ((initialAddress (Fintype.card_pos (α := G)) n (Fintype.card N.OtherSite)
    (N.siteOrder input inject v)).1)

/-- The public leaf slots are consecutive blocks in the given input order. -/
theorem initialPlace_attach {n : ℕ} (input : P ≃ Fin n) (inject : Function.Injective N.attach)
    (order : Fin (Fintype.card G) ≃ G) (p : P) :
    N.initialPlace input inject order (N.attach p) =
      order ((leafSlot (Fintype.card_pos (α := G)) n (input p)).1) := by
  rw [initialPlace,siteOrder_attach]; rfl

/-- Each endpoint multiplicity is at most three times the two block capacities at a tile. -/
noncomputable def initialLoad {n : ℕ} (_ : P ≃ Fin n) (G : Type) [Fintype G] :=
  3 * (blockWidth n (Fintype.card G) + blockWidth (Fintype.card N.OtherSite) (Fintype.card G))

/-- A bit network with distinct external leaves and internal degree at most three has
the required physical routing after the external leaf slots have been fixed. -/
theorem routed_initial {J : Type} (step : J → G) (invStep : ∀ j, ∃ k, step k = (step j)⁻¹)
    {n h : ℕ} (input : P ≃ Fin n) (inject : Function.Injective N.attach)
    (order : Fin (Fintype.card G) ≃ G)
    (degree : ∀ v, (univ.filter fun e => N.src e = v).card + (univ.filter fun e => N.dst e = v).card ≤ 3)
    (short : ∀ u : G, ∃ w : List J, w.length ≤ h ∧ (w.map step).prod = u) :
    Nonempty (Routed N (N.initialPlace input inject order) step invStep (N.initialLoad input G) h) := by
  obtain ⟨p,hp⟩ := CayleyPaths.simple_paths step invStep h short
  let idx := N.siteOrder input inject
  have hd (v) : (univ.filter fun e => idx (N.src e) = v).card +
      (univ.filter fun e => idx (N.dst e) = v).card ≤ 3 := by
    simpa only [← Equiv.eq_symm_apply] using degree (idx.symm v)
  have hs (u : G) : (CayleyPaths.sites step invStep p u).card ≤ h+1 := by
    rw [CayleyPaths.sites,List.toFinset_card_of_nodup (p u).nodup_support,(p u).val.length_support]
    exact Nat.succ_le_succ (hp u)
  obtain ⟨mid,hm⟩ := exists_initial_routing order (CayleyPaths.sites step invStep p)
    (fun e => idx (N.src e)) (fun e => idx (N.dst e)) hd hs
  let cell := N.initialPlace input inject order
  let left := cell ∘ N.src
  let right := cell ∘ N.dst
  refine ⟨fun e => CayleyPaths.route step invStep p (left e) (right e) (mid e), fun g => ?_⟩
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_sum]
  apply le_trans (Finset.sum_le_sum fun e _ => Nat.cast_le.mpr (CayleyPaths.count_route
    step invStep p left right e (mid e) g))
  apply (hm g).trans
  apply le_trans _ (real_bound_le_cableWidth G (N.initialLoad input G) h)
  simp only [initialLoad,Nat.cast_add,Nat.cast_one]
  rfl

end Crossing.Network

namespace ParseBatch.Layout

open Finset
open scoped Classical
variable {X W T : Type} [Fintype X] [Fintype W] [Fintype T] (L : Layout X W T)

/-- Distinct public input pins of the fanout network occupy distinct leaf sites. -/
theorem distinct_input_leaves : Function.Injective L.network.attach :=
  fun _ _ h => Sum.inl.inj (Sum.inl.inj (Sum.inr.inj h))

/-- The sum of source and destination counts includes both ends of loops and is bounded
by the degree bound that also charges external pins. -/
theorem internal_degree (v : L.Site) :
    (univ.filter fun e => L.network.src e = v).card + (univ.filter fun e => L.network.dst e = v).card ≤
      (univ.filter fun e => L.incident e = v).card := by
  simp only [card_eq_sum_ones,sum_filter]
  change _ ≤ ∑ e : X ⊕ (L.Edge × Bool), if L.incident e = v then 1 else 0
  conv_rhs => rw [Fintype.sum_sum_type, Fintype.sum_prod_type_right (fun e : L.Edge × Bool => if L.incident (.inr e) = v then 1 else 0), Fintype.sum_bool]
  simp only [incident,Bool.false_eq_true,ite_false,ite_true]
  omega

end ParseBatch.Layout

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalInitialGridRouted
section
/-! # The tagged grid chosen by the ordered route placement

The hidden variables belong to the routed fine network, including its inserted
equality boxes. Public vertex identifiers and channels are the Cayley placement
of Proposition 7.2, with its certified congestion width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPlacement

open Crossing Diagonal.CellEntries Shortening
open scoped BigOperators Classical

variable {D b : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    {G J : Type} [Group G] [Fintype G] [Fintype J]
    {place : N.Site → G} {step : J → G} {invStep : ∀ j, ∃ k, step k = (step j)⁻¹} {k h : ℕ}
    (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (r : Routed N place step invStep k h) (unit : ∀ e, N.width e ≤ 1)

/-- A fine hidden assignment in each *actual routed* private box. -/
abbrev PrivateAssignments :=
  ∀ i, (N.subdivide (wireRoutes position r)).InsideAssignment (cell position r) i

/-- Channel numbering and the congestion certificate used by the placed grid. -/
noncomputable def routedPacking :
    ((N.subdivide (wireRoutes position r)).cellNetwork (cell position r) position).ChannelPacking
      (fun q : G × J => q.1) (fun q => q.1 * step q.2) (cableWidth G k h) :=
  (N.subdivide (wireRoutes position r)).cayleyPacking (cell position r) position step _
    (fun e => (WalkLayout.adjacent N (CayleyPaths.graph step invStep) place r.walk position e).2)
    (outgoing_le position r unit)

variable {Team Param Gadget E : Type*} [Fintype Team] [Fintype Param]
    {tags : N.Tables (Entry Param Gadget)} (sites : PowerSites Team Param Gadget b N tags)

/-- Each fixed private assignment gives one tagged grid table. -/
noncomputable def privateGridTags (tags : N.Tables (Entry Param Gadget)) (z : PrivateAssignments position r) :
    (N.cayleyGrid place position step (cableWidth G k h)).Tables (Entry Param Gadget) :=
  conditionedGridTags (cell position r) position (routedPacking position r unit)
    (N.subdivideTables (wireRoutes position r) tags) z

/-- The placement supplies the true coarse owners and fine selected bits. -/
noncomputable def privateGridWords (z : PrivateAssignments position r) :
    PowerWords Team Param Gadget b (N.cayleyGrid place position step (cableWidth G k h))
      (privateGridTags position r unit tags z) :=
  ((sites.subdivision (wireRoutes position r)).toWords).gridWords (cell position r) position z
    (routedPacking position r unit)

/-- The public owner of each original occurrence is precisely its selected placement cell. -/
theorem privateGridWords_site (z : PrivateAssignments position r) (w : PowerSlot Team Param b) :
    (privateGridWords position r unit sites z).site w = place (sites.site w) := rfl

variable [CommSemiring E] (values : Gadget → E)

omit [Fintype Param] in
private theorem interpret_subdivide (routes : N.WireRoutes) (v : (N.subdivide routes).Site) (a x) :
    interpret values (N.subdivideTables routes tags v a x) =
      N.subdivideTables routes (fun i z y => interpret values (tags i z y)) v a x := by
  rcases v with old | new
  · rfl
  · simp only [Network.subdivideTables]
    split <;> simp

omit [Fintype Param] in
/-- Summing the conditioned private tables on the real public grid recovers
the fine contraction, including every equality introduced along the private routes. -/
theorem sum_privateGrid_value (x : Ports bits) :
    (∑ z : PrivateAssignments position r, (N.cayleyGrid place position step (cableWidth G k h)).value
      (fun v a y => interpret values (privateGridTags position r unit tags z v a y)) x) =
      N.value (fun v a y => interpret values (tags v a y)) x := by
  have hs := sum_conditioned_grid_value (cell position r) position (routedPacking position r unit)
    (N.subdivideTables (wireRoutes position r) tags) values x
  simp_rw [interpret_subdivide] at hs
  exact hs.trans (N.value_subdivide (wireRoutes position r) _ x)

end Packing.GridPlacement

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalInitialGridBundle
section
/-! # The initial repeated public grid of the shortening history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPlacement

open Crossing Diagonal.CellEntries Shortening
open scoped BigOperators Classical

variable {D b : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    {G J : Type} [Group G] [Fintype G] [Fintype J]
    {place : N.Site → G} {step : J → G} {invStep : ∀ j, ∃ k, step k = (step j)⁻¹} {k h : ℕ}
    (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (r : Routed N place step invStep k h) (unit : ∀ e, N.width e ≤ 1)
    {Team Param Gadget E : Type*} [Fintype Team] [Fintype Param]
    {tags : N.Tables (Entry Param Gadget)} (sites : PowerSites Team Param Gadget b N tags)
    {copies : ℕ} (z : Fin copies → PrivateAssignments position r)

/-- A separate hidden fine assignment in each slice of the repeated public grid.
Each copy retains all its original unary occurrences. -/
noncomputable def privateBundleWords :
    PowerWords (Fin copies × Team) Param Gadget b
      ((N.cayleyGrid place position step (cableWidth G k h)).repeatGrid copies)
      (repeatedTags (fun i => privateGridTags position r unit tags (z i))) :=
  PowerWords.repeated _ fun i => privateGridWords position r unit sites (z i)

/-- The public cell of a fine unary occurrence is the same on every grid slice. -/
theorem privateBundleWords_site (w : PowerSlot (Fin copies × Team) Param b) :
    (privateBundleWords position r unit sites z).site w = place (sites.site (w.1.2,w.2)) := rfl

omit [Fintype Param] in
/-- The complete bottom bundle sums one hidden assignment per copy, on top
of its public repeated-width cable words, to recover the exact product of
the fine batch tensors on all copy-indexed external ports. -/
theorem sum_privateBundle_value [CommSemiring E] (values : Gadget → E)
    (x : Ports (fun p : Fin copies × P => bits p.2)) :
    (∑ z : Fin copies → PrivateAssignments position r,
      ((N.cayleyGrid place position step (cableWidth G k h)).repeatGrid copies).value
        (fun v a y => interpret values (repeatedTags (fun i => privateGridTags position r unit tags (z i)) v a y)) x) =
      ∏ i, N.value (fun v a y => interpret values (tags v a y)) (fun p => x (i,p)) := by
  simp_rw [value_repeatedTags]
  symm
  calc
    _ = ∏ i, ∑ z : PrivateAssignments position r,
        (N.cayleyGrid place position step (cableWidth G k h)).value
          (fun v a y => interpret values (privateGridTags position r unit tags z v a y)) (fun p => x (i,p)) :=
      Finset.prod_congr rfl fun _ _ => (sum_privateGrid_value position r unit values _).symm
    _ = _ := Fintype.prod_sum _

include r unit sites in
/-- The seed of the packing history with its finite hidden term type. Its
local tags serve in every coefficient ring and for every external input. -/
theorem exists_privateBundle_terms (copies : ℕ) :
    let M := (N.cayleyGrid place position step (cableWidth G k h)).repeatGrid copies
    ∃ (Hidden : Type) (_ : Fintype Hidden) (term : Hidden → M.Tables (Entry Param Gadget)),
      (∀ z, Nonempty (PowerWords (Fin copies × Team) Param Gadget b M (term z))) ∧
      ∀ (E : Type*) [CommSemiring E] (values : Gadget → E) (x : Ports (fun p : Fin copies × P => bits p.2)),
        (∑ z, M.value (fun v a y => interpret values (term z v a y)) x) =
          ∏ i, N.value (fun v a y => interpret values (tags v a y)) (fun p => x (i,p)) := by
  refine ⟨Fin copies → PrivateAssignments position r, inferInstance,
    fun z => repeatedTags (fun i => privateGridTags position r unit tags (z i)), ?_, ?_⟩
  · exact fun z => ⟨privateBundleWords position r unit sites z⟩
  · intro E _ values x
    have hh := sum_privateBundle_value (tags := tags) position r unit values x
    exact (Finset.sum_congr (Finset.ext fun _ => by simp) fun _ _ => rfl).trans hh

end Packing.GridPlacement

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverLorentzSiteIncidence
section
/-!
# Incidence concentration for the actual geodesic catalog

The old site count charges each original active wire at both ends. The
subdivided segment count charges each oriented hop once, in the tile of its
midpoint. The normalized ℓ² concentration of these actual counts grows by at
most the size of the fixed subdivision catalog.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open BorderVNP.Crossing BorderVNP.Shortening Finset
open scoped Classical

variable {I : Type*} [Fintype I] {d D : ℕ} {L h : ℝ} {P R : Type*} {bits : P → ℕ}
  {p : Pack D P bits R} (r : SiteRoutes p I d L)

/-- The active wire indices, preserving distinct cables between the same two sites. -/
abbrev Active := {e : p.layout.Edge // r.active e}

/-- Width of the physical active wires incident at each site, counting both ends. -/
noncomputable def incidence (b : I → Deck (d+1)) : ℝ :=
  (∑ e : r.Active, if r.sourceAddress e.val = b then (p.layout.width e.val : ℝ) else 0) +
  ∑ e : r.Active, if reduceMove d (r.origin (p.layout.dst e.val)) = b then (p.layout.width e.val : ℝ) else 0

/-- The actual quotient tile of an oriented subsegment's midpoint. -/
noncomputable def segmentAddress (hh : 0 < h) (e : r.Active) (j : Fin (hopCount L h)) : I → Deck (d+1) :=
  productAddress d (productProjection (d+1) (translatePoint (r.origin (p.layout.src e.val))
    (framedHop hh (r.step e.val e.property,j)).center))

/-- Width of the subdivided segments binned by their actual geometric midpoint tiles. -/
noncomputable def midpointBits (hh : 0 < h) (b : I → Deck (d+1)) : ℝ :=
  ∑ e : r.Active, ∑ j : Fin (hopCount L h), if r.segmentAddress hh e j = b then (p.layout.width e.val : ℝ) else 0

/-- The initial `X` in the midpoint metric is bounded by the catalog size times the initial
`Xsite`. Both expressions use exactly the same level's tile-count normalization. -/
theorem initial_midpoint_concentration (hh : 0 < h) :
    Real.sqrt (Fintype.card (I → Deck (d+1))) * Real.sqrt (∑ b, (r.midpointBits hh b)^2) ≤
      Fintype.card (Hop I L h) * (Real.sqrt (Fintype.card (I → Deck (d+1))) *
        Real.sqrt (∑ b, (r.incidence b)^2)) := by
  classical
  let start (e : r.Active) := r.sourceAddress e.val
  let kind (e : r.Active) := r.step e.val e.property
  let w (e : r.Active) : ℝ := p.layout.width e.val
  let rows := sourceRows start kind w
  let offset (t : Hop I L h) := reduceMove d (centerCarry hh t)
  have hp : ∀ a s, 0 ≤ rows a s := sourceRows_nonneg start kind (fun e => Nat.cast_nonneg _)
  have hb (b : I → Deck (d+1)) : r.midpointBits hh b = slotMass rows offset b := by
    unfold midpointBits
    change _ = slotMass (sourceRows start kind w) offset b
    rw [slotMass_rows]
    apply sum_congr rfl
    intro e _
    apply sum_congr rfl
    intro j _
    have haddr : r.segmentAddress hh e j = start e * offset (kind e,j) := centerAddress _ _ _ _
    rw [haddr]
  have hsrc (a : I → Deck (d+1)) : sourceMass rows a ≤ r.incidence a := by
    change sourceMass (sourceRows start kind w) a ≤ _
    rw [sourceMass_rows]
    unfold incidence
    apply le_add_of_nonneg_right
    exact sum_nonneg (fun e _ => by split_ifs <;> positivity)
  have henergy := slotMass_energy rows offset hp
  have he : (∑ a, sourceMass rows a^2) ≤ ∑ a, r.incidence a^2 :=
    sum_le_sum (fun a _ => pow_le_pow_left₀ (sum_nonneg (fun s _ => hp a s)) (hsrc a) 2)
  have hz := Real.sqrt_le_sqrt (henergy.trans (mul_le_mul_of_nonneg_left he (sq_nonneg _)))
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _)] at hz
  simp_rw [hb]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg _)

end Cover.SiteRoutes

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverLorentzHopFrames
section
/-!
# The actual frames and modular table lookups of a subdivided cable

One real frame and one speed per factor recover both endpoints of each catalog
hop. Transporting these frames uses the same single quaternion motion throughout
a pack. The carries of a fixed catalog slot are computed by the checked modular
quaternion multiplication program at every level.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix UpperHalfPlane BorderVNP.Epoch BorderVNP.Cover.Frame
open RationalHitting RationalHitting.StackLanguage

variable {I : Type*} [Fintype I] {L h : ℝ}

/-- The component speeds of a fixed oriented catalog segment. -/
noncomputable def templateSpeed (hh : 0 < h) (t : Hop I L h) (i : I) :=
  ‖(framedHop hh t).direction i‖

/-- The frame locating and orienting this segment in one factor. -/
noncomputable def templateFrame (hh : 0 < h) (t : Hop I L h) (i : I) : SL :=
  frameOfTangent ((framedHop hh t).center i) ((framedHop hh t).direction i)

/-- The fixed tuple of component speeds is normalized to product speed one. -/
theorem templateSpeed_unit (hh : 0 < h) (t : Hop I L h) : ∑ i, templateSpeed hh t i ^ 2 = 1 := by
  rw [show (∑ i, templateSpeed hh t i ^ 2) = ‖(framedHop hh t).direction‖^2 from
    (PiLp.norm_sq_eq_of_L2 _ _).symm,(framedHop hh t).unit,one_pow]

/-- The table's orientation and elapsed time reconstruct both actual segment endpoints. -/
theorem template_endpoints (hh : 0 < h) (t : Hop I L h) :
    framePoint (templateSpeed hh t) (templateFrame hh t) (-(hopLength h t.1/2)) = hopPosition t 0 ∧
    framePoint (templateSpeed hh t) (templateFrame hh t) (hopLength h t.1/2) = hopPosition t 1 := by
  constructor
  · exact (framePoint_ofTangent _ _ _).trans (framedHop hh t).first
  · exact (framePoint_ofTangent _ _ _).trans (framedHop hh t).last

/-- A whole-pack product motion sends the catalog frame tuple to the actual output
geodesic, including the selected factor permutation and the wire's initial tile. -/
theorem motion_template (hh : 0 < h) (t : Hop I L h) (k : ℝ) (b : I → gamma 1)
    {a : ℕ} (d : ℕ) (e : I ≃ I) {g : I → SL} (hg : ∀ i, Clears (g i) a) :
    productMotion d e hg (productProjection (d+2*a)
      (translatePoint b (framePoint (templateSpeed hh t) (templateFrame hh t) k))) =
      productProjection d (framePoint (templateSpeed hh t ∘ e)
        (fun i => g i * (gammaSL 1 (b (e i)) * templateFrame hh t (e i))) k) := by
  apply PiLp.ext
  intro i
  change projectPoint d (g i • (gammaSL 1 (b (e i)) •
    (templateFrame hh t (e i) • tangentLine 1 (k*templateSpeed hh t (e i))))) =
    projectPoint d ((g i * (gammaSL 1 (b (e i)) * templateFrame hh t (e i))) • _)
  rw [mul_smul,mul_smul]
  rfl

/-- For any fixed finite motion list, all relative frames of the resulting hops belong
to a single finite catalog, independently of depth, input tile and factor permutation. -/
theorem finite_moved_template_frames (hh : 0 < h) {a : ℕ} {M : Type*} [Finite M]
    (g : M → SL) (hg : ∀ m, Clears (g m) a) :
    ∃ S : Set SL, S.Finite ∧ ∀ (m : M) (t : Hop I L h) (i : I) (b : gamma 1),
      relativeFrame (g m * (gammaSL 1 b * templateFrame hh t i)) ∈ S := by
  obtain ⟨S,hS,he⟩ := finite_relative_catalog g hg
    (fun ti : Hop I L h × I => templateFrame hh ti.1 ti.2)
  exact ⟨S,hS,fun m t i b => he m (t,i) b⟩

/-- The actual tile name of a translated slot is obtained by one modular
quaternion product in each factor. -/
theorem hop_binaryAddress {t : Hop I L h} (f : ℝ) (d : ℕ) (b : I → gamma 1) (i : I) :
    binaryProduct (⟨7^(d+1),by positivity⟩,
      binaryCoords (d+1) (reduce (d+1) (b i).val.val),
      binaryCoords (d+1) (reduce (d+1) (hopCarry t f i).val.val)) =
    binaryCoords (d+1) (deckAddress (d+1) (productAddress d
      (productProjection (d+1) (translatePoint b (hopPosition t f))) i)).val := by
  rw [binaryProduct_correct,hopAddress]
  change _ = binaryCoords (d+1) (deckAddress (d+1) (reduceMove d b i * reduceMove d (hopCarry t f) i)).val
  rw [map_mul]; rfl

/-- The same single stack program computes a slot address in polynomially many bit steps
at every level; the slot displacement is one fixed entry of the catalog. -/
theorem hop_binary_steps (hh : 0 < h) :
    ∃ p : Procedure code code binaryProduct, ∀ (d : ℕ) (t : Hop I L h) (b : I → gamma 1)
      (i : I), ∃ n ≤ p.bound.eval (80*(d+2)), Eval p.program
        (single p.input (code ((⟨7^(d+1),by positivity⟩,
          binaryCoords (d+1) (reduce (d+1) (b i).val.val),
          binaryCoords (d+1) (reduce (d+1) (centerCarry hh t i).val.val)) : ProductInput)))
        (single p.output (code (binaryCoords (d+1) (deckAddress (d+1) (productAddress d
          (productProjection (d+1) (translatePoint b (framedHop hh t).center)) i)).val))) n := by
  obtain ⟨p,hp⟩ := binaryProduct_bit_steps
  refine ⟨p,?_⟩
  intro d t b i
  obtain ⟨n,hn,he⟩ := hp (d+1) (reduce (d+1) (b i).val.val) (reduce (d+1) (centerCarry hh t i).val.val)
  refine ⟨n,hn,?_⟩
  rw [centerAddress]
  change Eval _ _ (single p.output (code (binaryCoords (d+1)
    (deckAddress (d+1) (reduceMove d b i * reduceMove d (centerCarry hh t) i)).val))) n
  rw [map_mul]
  exact he

end Cover

end BorderVNP
end Computability
end OAI
end
end
end

