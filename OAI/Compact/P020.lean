module
public import Mathlib.Data.BitVec
-- Regrouped for the proof of MO-444412. See NOTICE and audit/.
public import OAI.Compact.P006
public import OAI.Fused.B0023
public import OAI.Compact.P004
public import OAI.Grouped.G004

@[expose] public section

-- ORIGINAL MODULE OAI.Fused.B0085
section


-- SOURCE OAI.Computability.QuantumFactoring.BitArithmetic
section
namespace OAI

section
open scoped BigOperators


namespace ExactQuantumFactoring
namespace BitArithmetic
open Std.Sat Std.Tactic.BVDecide.BVExpr.bitblast
open AIGCompiler BooleanNetwork

/-- The two actual little-endian input words of the bitblaster. -/
def binaryInputs (w : ℕ) : AIG.BinaryRefVec (inputs (w+w)).1 w :=
  ⟨refVector (fun i => (inputs (w+w)).2 (i.castAdd w)),
   refVector (fun i => (inputs (w+w)).2 (Fin.natAdd w i))⟩

def leftWord {w : ℕ} (x : Fin (w+w) → Bool) : BitVec w :=
  bitsValue (fun i => x (i.castAdd w))
def rightWord {w : ℕ} (x : Fin (w+w) → Bool) : BitVec w :=
  bitsValue (fun i => x (Fin.natAdd w i))

lemma binaryInputs_left (w : ℕ) (x : Fin (w+w) → Bool) (i : ℕ) (hi : i < w) :
    AIG.denote x ⟨(inputs (w+w)).1, (binaryInputs w).lhs.get i hi⟩ =
      (leftWord x).getLsbD i := by
  rw [binaryInputs, refVector_get, inputs_correct]
  exact (bitsValue_bit (fun j => x (j.castAdd w)) ⟨i,hi⟩).symm

lemma binaryInputs_right (w : ℕ) (x : Fin (w+w) → Bool) (i : ℕ) (hi : i < w) :
    AIG.denote x ⟨(inputs (w+w)).1, (binaryInputs w).rhs.get i hi⟩ =
      (rightWord x).getLsbD i := by
  rw [binaryInputs, refVector_get, inputs_correct]
  exact (bitsValue_bit (fun j => x (Fin.natAdd w j)) ⟨i,hi⟩).symm

def add (w : ℕ) : BooleanNetwork (w+w) w :=
  let res := blastAdd (inputs (w+w)).1 (binaryInputs w)
  compileVec res.aig res.vec

lemma add_correct (w : ℕ) (x : Fin (w+w) → Bool) (i : Fin w) :
    (add w).eval x i = (leftWord x + rightWord x).getLsbD i.val := by
  rw [add, compileVec_correct]
  exact denote_blastAdd _ _ _ _ _ (binaryInputs_left w x) (binaryInputs_right w x) _ _

def mul (w : ℕ) : BooleanNetwork (w+w) w :=
  let res := blastMul (inputs (w+w)).1 (binaryInputs w)
  compileVec res.aig res.vec

lemma mul_correct (w : ℕ) (x : Fin (w+w) → Bool) (i : Fin w) :
    (mul w).eval x i = (leftWord x * rightWord x).getLsbD i.val := by
  rw [mul, compileVec_correct]
  exact denote_blastMul _ _ _ _ _ (binaryInputs_left w x) (binaryInputs_right w x) _ _

lemma add_count (w : ℕ) : (add w).net.count ≤ 86*w+6 := by
  have h := compileVec_count (blastAdd (inputs (w+w)).1 (binaryInputs w)).aig
    (blastAdd (inputs (w+w)).1 (binaryInputs w)).vec
  have hs := AIGBounds.add_size (inputs (w+w)).1 (binaryInputs w)
  rw [inputs_size] at hs
  dsimp only [add]
  omega

lemma mul_count (w : ℕ) : (mul w).net.count ≤ 90*w*w+14*w+6 := by
  have h := compileVec_count (blastMul (inputs (w+w)).1 (binaryInputs w)).aig
    (blastMul (inputs (w+w)).1 (binaryInputs w)).vec
  have hs := AIGBounds.mul_size (inputs (w+w)).1 (binaryInputs w)
  rw [inputs_size] at hs
  dsimp only [mul]
  nlinarith

end BitArithmetic
end ExactQuantumFactoring


end

end OAI
end


-- SOURCE OAI.Computability.QuantumFactoring.BitArithmeticDivision
section
namespace OAI

section
open scoped BigOperators


namespace ExactQuantumFactoring.BitArithmetic
open Std.Sat Std.Tactic.BVDecide.BVExpr.bitblast
open AIGCompiler BooleanNetwork

def sub (w : ℕ) : BooleanNetwork (w+w) w :=
  let res := blastSub (inputs (w+w)).1 (binaryInputs w)
  compileVec res.aig res.vec

lemma sub_correct (w : ℕ) (x : Fin (w+w) → Bool) (i : Fin w) :
    (sub w).eval x i = (leftWord x - rightWord x).getLsbD i.val := by
  rw [sub, compileVec_correct]
  exact denote_blastSub _ _ _ _ _ (binaryInputs_left w x) (binaryInputs_right w x) _ _

lemma sub_count (w : ℕ) : (sub w).net.count ≤ 158*w+6 := by
  have h := compileVec_count (blastSub (inputs (w+w)).1 (binaryInputs w)).aig
    (blastSub (inputs (w+w)).1 (binaryInputs w)).vec
  have hs := AIGBounds.sub_size (inputs (w+w)).1 (binaryInputs w)
  rw [inputs_size] at hs
  dsimp only [sub]
  nlinarith

def div (w : ℕ) : BooleanNetwork (w+w) w :=
  let res := blastUdiv (inputs (w+w)).1 (binaryInputs w)
  compileVec res.aig res.vec

lemma div_correct (w : ℕ) (x : Fin (w+w) → Bool) (i : Fin w) :
    (div w).eval x i = (leftWord x / rightWord x).getLsbD i.val := by
  rw [div, compileVec_correct]
  exact denote_blastUdiv _ _ _ _ _ (binaryInputs_left w x) (binaryInputs_right w x) _ _

lemma div_count (w : ℕ) : (div w).net.count ≤ 216*w*w+56*w+6 := by
  have h := compileVec_count (blastUdiv (inputs (w+w)).1 (binaryInputs w)).aig
    (blastUdiv (inputs (w+w)).1 (binaryInputs w)).vec
  have hs := AIGBounds.div_size (inputs (w+w)).1 (binaryInputs w)
  rw [inputs_size] at hs
  dsimp only [div]
  nlinarith

def mod (w : ℕ) : BooleanNetwork (w+w) w :=
  let res := blastUmod (inputs (w+w)).1 (binaryInputs w)
  compileVec res.aig res.vec

lemma mod_correct (w : ℕ) (x : Fin (w+w) → Bool) (i : Fin w) :
    (mod w).eval x i = (leftWord x % rightWord x).getLsbD i.val := by
  rw [mod, compileVec_correct]
  exact denote_blastUmod _ _ _ _ _ (binaryInputs_left w x) (binaryInputs_right w x) _ _

lemma mod_count (w : ℕ) : (mod w).net.count ≤ 216*w*w+56*w+6 := by
  have h := compileVec_count (blastUmod (inputs (w+w)).1 (binaryInputs w)).aig
    (blastUmod (inputs (w+w)).1 (binaryInputs w)).vec
  have hs := AIGBounds.mod_size (inputs (w+w)).1 (binaryInputs w)
  rw [inputs_size] at hs
  dsimp only [mod]
  nlinarith

end ExactQuantumFactoring.BitArithmetic


end

end OAI
end


-- SOURCE OAI.Computability.QuantumFactoring.WordNetworks
section
namespace OAI

section
open scoped BigOperators


namespace ExactQuantumFactoring
open scoped BigOperators
namespace BitArithmetic
open BooleanNetwork

lemma leftWord_append {w : ℕ} (a b : Basis w) : leftWord (Fin.append a b) = bitsValue a := by
  simp [leftWord]
lemma rightWord_append {w : ℕ} (a b : Basis w) : rightWord (Fin.append a b) = bitsValue b := by
  simp only [rightWord, Fin.append_right]

lemma mul_word (w : ℕ) (a b : Basis w) :
    bitsValue ((mul w).eval (Fin.append a b)) = bitsValue a * bitsValue b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [show (bitsValue ((mul w).eval (Fin.append a b))).getLsbD i =
    (mul w).eval (Fin.append a b) ⟨i,hi⟩ from bitsValue_bit _ ⟨i,hi⟩,
    mul_correct, leftWord_append, rightWord_append]

lemma mod_word (w : ℕ) (a b : Basis w) :
    bitsValue ((mod w).eval (Fin.append a b)) = bitsValue a % bitsValue b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [show (bitsValue ((mod w).eval (Fin.append a b))).getLsbD i =
    (mod w).eval (Fin.append a b) ⟨i,hi⟩ from bitsValue_bit _ ⟨i,hi⟩,
    mod_correct, leftWord_append, rightWord_append]

lemma add_word (w : ℕ) (a b : Basis w) :
    bitsValue ((add w).eval (Fin.append a b)) = bitsValue a + bitsValue b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [show (bitsValue ((add w).eval (Fin.append a b))).getLsbD i =
    (add w).eval (Fin.append a b) ⟨i,hi⟩ from bitsValue_bit _ ⟨i,hi⟩,
    add_correct, leftWord_append, rightWord_append]

lemma bitsValue_append_zero {w t : ℕ} (x : Basis w) :
    bitsValue (Fin.append x (fun _ : Fin t => false)) = (bitsValue x).setWidth (w+t) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [show (bitsValue (Fin.append x (fun _ : Fin t => false))).getLsbD i =
    Fin.append x (fun _ => false) ⟨i,hi⟩ from bitsValue_bit _ ⟨i,hi⟩,
    BitVec.getLsbD_setWidth]
  simp only [hi, decide_true, Bool.true_and]
  by_cases hw : i < w
  · have he : (⟨i,hi⟩ : Fin (w+t)) = (⟨i,hw⟩ : Fin w).castAdd t := Fin.ext rfl
    rw [he, Fin.append_left]
    exact (bitsValue_bit x ⟨i,hw⟩).symm
  · have he : (⟨i,hi⟩ : Fin (w+t)) = Fin.natAdd w (⟨i-w,by omega⟩ : Fin t) := by
      apply Fin.ext
      simp only [Fin.val_natAdd]
      omega
    rw [he, Fin.append_right, BitVec.getLsbD_of_ge _ _ (by omega)]

lemma padRight_word (w t : ℕ) (x : Basis w) :
    bitsValue ((padRight w t).eval x) = (bitsValue x).setWidth (w+t) := by
  rw [eval_padRight, bitsValue_append_zero]

lemma bitsValue_take {w t : ℕ} (x : Basis (w+t)) :
    bitsValue (x ∘ (Fin.castAdd t)) = (bitsValue x).setWidth w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [show (bitsValue (x ∘ Fin.castAdd t)).getLsbD i = x ((⟨i,hi⟩ : Fin w).castAdd t) from
    bitsValue_bit _ ⟨i,hi⟩, BitVec.getLsbD_setWidth]
  simp only [hi, decide_true, Bool.true_and]
  exact (bitsValue_bit x ((⟨i,hi⟩ : Fin w).castAdd t)).symm

lemma setWidth_toNat_of_le {w t : ℕ} (h : w ≤ t) (x : BitVec w) :
    (x.setWidth t).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt]
  exact lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) h)

/-- A word of constants uses at most one Boolean node per output bit. -/
def wordConstant {n : ℕ} {w : ℕ} (v : BitVec w) : BooleanNetwork n w :=
  vector (fun i => constant (v.getLsbD i.val))

lemma wordConstant_eval {n w : ℕ} (v : BitVec w) (x : Basis n) :
    bitsValue ((wordConstant v).eval x) = v := by
  have he : (wordConstant (n := n) v).eval x = fun i => v.getLsbD i.val := by
    funext i
    simp [wordConstant]
  rw [he, bitsValue_bits]

lemma wordConstant_count {n w : ℕ} (v : BitVec w) :
    (wordConstant (n := n) v).net.count = w := by
  simp [wordConstant]

end BitArithmetic
end ExactQuantumFactoring


end

end OAI
end


-- SOURCE OAI.Computability.QuantumFactoring.WordBlocks
section
namespace OAI

section
open scoped BigOperators


namespace ExactQuantumFactoring.BitArithmetic
open BooleanNetwork
open scoped BigOperators

/-- Consecutive fixed-width words; construction duplicates a word network at
most w times and so has a direct polynomial-size bound. -/
def wordBlocks {n s w : ℕ} (f : Fin s → BooleanNetwork n w) : BooleanNetwork n (s*w) :=
  vector (fun k => (f (finProdFinEquiv.symm k).1).rewire
    (fun _ => (finProdFinEquiv.symm k).2))

def block {s w : ℕ} (x : Basis (s*w)) (i : Fin s) : Basis w :=
  fun j => x (finProdFinEquiv (i,j))

def blockNet (s w : ℕ) (i : Fin s) : BooleanNetwork (s*w) w :=
  select (fun j => finProdFinEquiv (i,j))

@[simp] lemma blockNet_eval {s w : ℕ} (i : Fin s) (x : Basis (s*w)) :
    (blockNet s w i).eval x = block x i := rfl
@[simp] lemma blockNet_count {s w : ℕ} (i : Fin s) : (blockNet s w i).net.count=0 := rfl

lemma wordBlocks_eval {n s w : ℕ} (f : Fin s → BooleanNetwork n w) (x : Basis n) (i : Fin s) :
    block ((wordBlocks f).eval x) i=(f i).eval x := by
  funext j
  simp only [block,wordBlocks,eval_vector,eval_rewire,Function.comp_apply,Equiv.symm_apply_apply]

lemma wordBlocks_count {n s w c : ℕ} (f : Fin s → BooleanNetwork n w)
    (h : ∀ i, (f i).net.count ≤ c) : (wordBlocks f).net.count ≤ s*w*c := by
  apply count_vector_le
  intro i
  simpa only [count_rewire] using h (finProdFinEquiv.symm i).1

/-- One extra carry bit before reduction avoids overflow even on noncanonical
coefficient representatives; all arrays use exactly as many bits as specified. -/
def addMod {n w : ℕ} (a b m : BooleanNetwork n w) : BooleanNetwork n w :=
  let p := ((a.comp (padRight w 1)).pair (b.comp (padRight w 1))).comp (add (w+1))
  ((p.pair (m.comp (padRight w 1))).comp (mod (w+1))).rewire (Fin.castAdd 1)

lemma addMod_count {n w : ℕ} (a b m : BooleanNetwork n w) :
    (addMod a b m).net.count ≤ a.net.count+b.net.count+m.net.count+
      216*(w+1)^2+142*(w+1)+15 := by
  have h₁ := add_count (w+1)
  have h₂ := mod_count (w+1)
  simp only [addMod,count_rewire,count_comp,count_pair,count_padRight]
  nlinarith

lemma addMod_value {n w : ℕ} (a b m : BooleanNetwork n w) (x : Basis n)
    (hm : 0 < (bitsValue (m.eval x)).toNat) :
    (bitsValue ((addMod a b m).eval x)).toNat =
      ((bitsValue (a.eval x)).toNat+(bitsValue (b.eval x)).toNat)%
        (bitsValue (m.eval x)).toNat := by
  simp only [addMod,eval_rewire,eval_comp,eval_pair]
  rw [bitsValue_take,mod_word,BitVec.toNat_setWidth,BitVec.toNat_umod,add_word,BitVec.toNat_add]
  simp only [padRight_word,setWidth_toNat_of_le (by omega : w ≤ w+1)]
  have hp : (bitsValue (a.eval x)).toNat+(bitsValue (b.eval x)).toNat < 2^(w+1) := by
    rw [pow_succ]
    have ha := (bitsValue (a.eval x)).isLt
    have hb := (bitsValue (b.eval x)).isLt
    omega
  rw [Nat.mod_eq_of_lt hp,Nat.mod_eq_of_lt]
  exact (Nat.mod_lt _ hm).trans (bitsValue (m.eval x)).isLt

/-- Linear-length modular accumulation, not a repeated expanded expression. -/
def sumMod {n w : ℕ} (m : BooleanNetwork n w) : List (BooleanNetwork n w) → BooleanNetwork n w
  | [] => wordConstant 0
  | a::as => addMod a (sumMod m as) m

lemma sumMod_value {n w : ℕ} (m : BooleanNetwork n w) (as : List (BooleanNetwork n w))
    (x : Basis n) (hm : 0 < (bitsValue (m.eval x)).toNat) :
    (bitsValue ((sumMod m as).eval x)).toNat =
      (as.map (fun a => (bitsValue (a.eval x)).toNat)).sum%(bitsValue (m.eval x)).toNat := by
  induction as with
  | nil => simp [sumMod,wordConstant_eval]
  | cons a as ih =>
    rw [sumMod,addMod_value _ _ _ _ hm,ih]
    simp only [List.map_cons,List.sum_cons,Nat.add_mod_mod]

lemma sumMod_count {n w c : ℕ} (m : BooleanNetwork n w) (as : List (BooleanNetwork n w))
    (h : ∀ a ∈ as, a.net.count ≤ c) :
    (sumMod m as).net.count ≤ w+as.length*(c+m.net.count+216*(w+1)^2+142*(w+1)+15) := by
  induction as with
  | nil => simp [sumMod,wordConstant_count]
  | cons a as ih =>
    have ha := h a (by simp)
    have hi := ih (fun b hb => h b (by simp [hb]))
    have hh := addMod_count a (sumMod m as) m
    simp only [sumMod,List.length_cons]
    nlinarith

end ExactQuantumFactoring.BitArithmetic


end

end OAI
end


-- SOURCE OAI.Computability.QuantumFactoring.WordResize
section
namespace OAI

section
open scoped BigOperators


namespace ExactQuantumFactoring.BitArithmetic
open BooleanNetwork

/-- Ordinary zero extension/truncation, without copying a word circuit once per bit. -/
def resizeWord (u w : ℕ) : BooleanNetwork u w :=
  vector (fun i => if h : i.val<u then bit ⟨i.val,h⟩ else constant false)

lemma resizeWord_value (u w : ℕ) (x : Basis u) :
    bitsValue ((resizeWord u w).eval x)=(bitsValue x).setWidth w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [show (bitsValue ((resizeWord u w).eval x)).getLsbD i =
    (resizeWord u w).eval x ⟨i,hi⟩ from bitsValue_bit _ ⟨i,hi⟩,
    BitVec.getLsbD_setWidth]
  simp only [hi,decide_true,Bool.true_and,resizeWord,eval_vector]
  by_cases hu : i<u
  · rw [dite_eq_left hu,eval_bit]
    exact (bitsValue_bit x ⟨i,hu⟩).symm
  · rw [dite_eq_right hu]
    simpa only [eval_constant] using (BitVec.getLsbD_of_ge (bitsValue x) i (by omega)).symm

lemma resizeWord_count (u w : ℕ) : (resizeWord u w).net.count≤w := by
  have hh := count_vector_le (c:=1)
    (fun i : Fin w => if h : i.val<u then bit ⟨i.val,h⟩ else constant false) (by
      intro i
      by_cases h : i.val<u
      · have he : (if h : i.val<u then bit (n:=u) ⟨i.val,h⟩ else constant false)=bit ⟨i.val,h⟩ := dite_eq_left h
        exact (congrArg (fun c : BooleanNetwork u 1 => c.net.count) he).trans_le (by simp)
      · have he : (if h : i.val<u then bit (n:=u) ⟨i.val,h⟩ else constant false)=constant false := dite_eq_right h
        exact (congrArg (fun c : BooleanNetwork u 1 => c.net.count) he).trans_le (by simp))
  simpa only [resizeWord,mul_one] using hh

lemma resizeWord_toNat {u w : ℕ} (h : u≤w) (x : Basis u) :
    (bitsValue ((resizeWord u w).eval x)).toNat=(bitsValue x).toNat := by
  rw [resizeWord_value,setWidth_toNat_of_le h]

end ExactQuantumFactoring.BitArithmetic


end

end OAI
end


-- SOURCE OAI.Computability.QuantumFactoring.ModularMultiply
section
namespace OAI

section
open scoped BigOperators


namespace ExactQuantumFactoring.BitArithmetic
open BooleanNetwork

/-- Full double-width product followed by full double-width remainder, with no
word overflow. The narrow remainder is valid because the modulus is a word. -/
def mulMod {n w : ℕ} (a b m : BooleanNetwork n w) : BooleanNetwork n w :=
  let p := ((a.comp (padRight w w)).pair (b.comp (padRight w w))).comp (mul (w+w))
  ((p.pair (m.comp (padRight w w))).comp (mod (w+w))).rewire (Fin.castAdd w)

lemma mulMod_count {n w : ℕ} (a b m : BooleanNetwork n w) :
    (mulMod a b m).net.count ≤
      a.net.count + b.net.count + m.net.count + (1224*w*w+143*w+12) := by
  have h₁ := mul_count (w+w)
  have h₂ := mod_count (w+w)
  simp only [mulMod, count_rewire, count_comp, count_pair, count_padRight]
  nlinarith

lemma mulMod_word {n w : ℕ} (a b m : BooleanNetwork n w) (x : Basis n)
    (hm : 0 < (bitsValue (m.eval x)).toNat) :
    (bitsValue ((mulMod a b m).eval x)).toNat =
      (bitsValue (a.eval x)).toNat * (bitsValue (b.eval x)).toNat %
        (bitsValue (m.eval x)).toNat := by
  simp only [mulMod, eval_rewire, eval_comp, eval_pair]
  rw [bitsValue_take, mod_word, BitVec.toNat_setWidth, BitVec.toNat_umod,
    mul_word, BitVec.toNat_mul]
  simp only [padRight_word, setWidth_toNat_of_le (by omega : w ≤ w+w)]
  have hp : (bitsValue (a.eval x)).toNat * (bitsValue (b.eval x)).toNat < 2^(w+w) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (bitsValue (a.eval x)).isLt
      (bitsValue (b.eval x)).isLt
  rw [Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt]
  exact (Nat.mod_lt _ hm).trans (bitsValue (m.eval x)).isLt

/-- A word mux shares previously computed word outputs via fanout; it does not
recompute the operand circuit separately at every bit. -/
def wordMux {n w : ℕ} (c : BooleanNetwork n 1) (a b : BooleanNetwork n w) :
    BooleanNetwork n w :=
  ((c.pair a).pair b).comp (vector (fun i =>
    mux (bit ⟨0,by omega⟩) (bit ⟨1+i.val,by omega⟩)
      (bit ⟨1+w+i.val,by omega⟩)))

lemma wordMux_eval {n w : ℕ} (c : BooleanNetwork n 1) (a b : BooleanNetwork n w)
    (x : Basis n) :
    (wordMux c a b).eval x = if c.eval x 0 then a.eval x else b.eval x := by
  funext i
  simp only [wordMux, eval_comp, eval_vector, eval_mux, eval_bit, eval_pair]
  have h₀ : (⟨0,by omega⟩ : Fin (1+w+w)) = (Fin.castAdd w ((0 : Fin 1).castAdd w)) := rfl
  have h₁ : (⟨1+i.val,by omega⟩ : Fin (1+w+w)) = (Fin.natAdd 1 i).castAdd w := rfl
  have h₂ : (⟨1+w+i.val,by omega⟩ : Fin (1+w+w)) = Fin.natAdd (1+w) i := rfl
  simp only [h₀,h₁,h₂,Fin.append_left,Fin.append_right]
  split <;> rfl

lemma wordMux_count {n w : ℕ} (c : BooleanNetwork n 1) (a b : BooleanNetwork n w) :
    (wordMux c a b).net.count = c.net.count+a.net.count+b.net.count+7*w := by
  simp [wordMux, count_comp, count_pair, Nat.mul_comm]

end ExactQuantumFactoring.BitArithmetic


end

end OAI
end


-- SOURCE OAI.Computability.QuantumFactoring.ArithmeticPredicates
section
namespace OAI

section
open scoped BigOperators


namespace ExactQuantumFactoring.BitArithmetic
open Std.Sat Std.Tactic.BVDecide
open AIGCompiler BooleanNetwork

def ult (w : ℕ) : BooleanNetwork (w+w) 1 :=
  let r := BVPred.mkUlt (inputs (w+w)).1 (binaryInputs w)
  compile r.aig (fun _ => r.ref)

lemma ult_correct (w : ℕ) (a b : Basis w) :
    (ult w).eval (Fin.append a b) 0 =
      decide ((bitsValue a).toNat < (bitsValue b).toNat) := by
  rw [ult,compile_correct]
  have h := BVPred.mkUlt_denote_eq (inputs (w+w)).1
    (leftWord (Fin.append a b)) (rightWord (Fin.append a b))
    (binaryInputs w) (Fin.append a b) (binaryInputs_left w _) (binaryInputs_right w _)
  simpa only [leftWord_append,rightWord_append,BitVec.ult] using h

lemma ult_count (w : ℕ) : (ult w).net.count ≤ 48*w+8 := by
  have h := compile_count (BVPred.mkUlt (inputs (w+w)).1 (binaryInputs w)).aig
    (m := 1) (fun _ => (BVPred.mkUlt (inputs (w+w)).1 (binaryInputs w)).ref)
  have hs := AIGBounds.ult_size (inputs (w+w)).1 (binaryInputs w)
  rw [inputs_size] at hs
  dsimp only [ult]
  omega

def wordLt {n w : ℕ} (a b : BooleanNetwork n w) : BooleanNetwork n 1 :=
  (a.pair b).comp (ult w)

lemma wordLt_eval {n w : ℕ} (a b : BooleanNetwork n w) (x : Basis n) :
    (wordLt a b).eval x 0 = decide ((bitsValue (a.eval x)).toNat < (bitsValue (b.eval x)).toNat) := by
  rw [wordLt,eval_comp,eval_pair,ult_correct]

lemma wordLt_count {n w : ℕ} (a b : BooleanNetwork n w) :
    (wordLt a b).net.count ≤ a.net.count+b.net.count+48*w+8 := by
  simp only [wordLt,count_comp,count_pair]
  have := ult_count w
  omega

def wordLe {n w : ℕ} (a b : BooleanNetwork n w) : BooleanNetwork n 1 :=
  (wordLt b a).bnot

lemma wordLe_eval {n w : ℕ} (a b : BooleanNetwork n w) (x : Basis n) :
    (wordLe a b).eval x 0 = decide ((bitsValue (a.eval x)).toNat ≤ (bitsValue (b.eval x)).toNat) := by
  rw [wordLe,eval_bnot,wordLt_eval]
  by_cases h : (bitsValue (a.eval x)).toNat ≤ (bitsValue (b.eval x)).toNat
  · simp [h,Nat.not_lt.mpr h]
  · simp [h,Nat.lt_of_not_ge h]

lemma wordLe_count {n w : ℕ} (a b : BooleanNetwork n w) :
    (wordLe a b).net.count ≤ a.net.count+b.net.count+48*w+9 := by
  simp only [wordLe,count_bnot]
  have := wordLt_count b a
  omega

def wordEq (w : ℕ) : BooleanNetwork (w+w) 1 :=
  ((ult w).bor (((select (Fin.addCases (Fin.natAdd w) (Fin.castAdd w))).comp (ult w)))).bnot

lemma wordEq_eval (w : ℕ) (a b : Basis w) :
    (wordEq w).eval (Fin.append a b) 0 = decide (bitsValue a = bitsValue b) := by
  have he : (select (Fin.addCases (Fin.natAdd w) (Fin.castAdd w))).eval (Fin.append a b) =
      Fin.append b a := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [eval_select,Function.comp_apply,Fin.addCases_left,Fin.addCases_right,
        Fin.append_left,Fin.append_right]
  rw [wordEq,eval_bnot,eval_bor,eval_comp,he,ult_correct,ult_correct]
  have hh : bitsValue a = bitsValue b ↔ (bitsValue a).toNat=(bitsValue b).toNat := by
    constructor
    · exact congrArg BitVec.toNat
    · exact BitVec.eq_of_toNat_eq
  simp only [hh]
  cases h₁ : decide ((bitsValue a).toNat < (bitsValue b).toNat) <;>
    cases h₂ : decide ((bitsValue b).toNat < (bitsValue a).toNat) <;>
    simp_all <;> omega

lemma wordEq_count (w : ℕ) : (wordEq w).net.count ≤ 96*w+21 := by
  simp only [wordEq,count_bnot,count_bor,count_comp,count_select,zero_add]
  have := ult_count w
  omega

/-- Static natural exponent, with retained accumulator and no repeated
construction of earlier expressions. This circuit has O(e w²) Boolean nodes. -/
def staticPowerStep (w : ℕ) : BooleanNetwork (w+w) (w+w) :=
  (select (Fin.castAdd w)).pair (mul w)

def staticPower (w e : ℕ) : BooleanNetwork w w :=
  ((select id).pair (wordConstant (BitVec.ofNat w 1))).comp
    (((staticPowerStep w).iterate e).rewire (Fin.natAdd w))

lemma staticPowerStep_eval (w : ℕ) (a b : Basis w) :
    (staticPowerStep w).eval (Fin.append a b) =
      Fin.append a ((mul w).eval (Fin.append a b)) := by
  simp only [staticPowerStep,eval_pair,eval_select]
  congr 1
  funext i
  exact Fin.append_left a b i

lemma staticPower_iterate (w e : ℕ) (a b : Basis w) :
    ∃ z : Basis w,
      ((staticPowerStep w).iterate e).eval (Fin.append a b) = Fin.append a z ∧
      bitsValue z = bitsValue a^e * bitsValue b := by
  induction e generalizing b with
  | zero => refine ⟨b,?_,?_⟩ <;> simp [eval_iterate]
  | succ e ih =>
    rw [eval_iterate,Function.iterate_succ_apply,staticPowerStep_eval]
    have h := ih ((mul w).eval (Fin.append a b))
    rw [eval_iterate] at h
    obtain ⟨z,hz,hv⟩ := h
    refine ⟨z,hz,?_⟩
    rw [hv,mul_word,pow_succ]
    exact (mul_assoc _ _ _).symm

lemma staticPower_eval (w e : ℕ) (a : Basis w) :
    bitsValue ((staticPower w e).eval a) = bitsValue a^e := by
  simp only [staticPower,eval_comp,eval_pair,eval_select,Function.comp_id,eval_rewire]
  obtain ⟨z,hz,hv⟩ := staticPower_iterate w e a ((wordConstant (BitVec.ofNat w 1)).eval a)
  rw [hz]
  have he : Fin.append a z ∘ Fin.natAdd w = z := by funext i; exact Fin.append_right _ _ i
  rw [he,hv,wordConstant_eval]
  simp

lemma staticPower_count (w e : ℕ) : (staticPower w e).net.count ≤
    w+e*(90*w*w+14*w+6) := by
  simp only [staticPower,count_comp,count_pair,count_select,wordConstant_count,zero_add,
    count_rewire,count_iterate,staticPowerStep]
  have h := mul_count w
  exact Nat.add_le_add_left (Nat.mul_le_mul_left e h) w

end ExactQuantumFactoring.BitArithmetic


end

end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.ResidueEntryFieldTranscript
section


/-! # Boolean arithmetic networks in the residue-entry interpreter

Translate the project's bounded fan-in word networks to the shared AND/NOT transcript
used by the live processor. The translation emits one gate per source node.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryField

open ExactQuantumFactoring VPVNP
namespace Transcript

def liftRef {n k : ℕ} : Ref Bool (Fin n) k → Ref Bool (Fin n) (k+1)
  | .const b => .const b
  | .var i => .var i
  | .gate i => .gate i.castSucc

theorem liftRef_read {n k : ℕ} (r : Ref Bool (Fin n) k) (x : Fin n → Bool)
    (v : Fin k → Bool) (b : Bool) : (liftRef r).read id x (Fin.snoc v b) = r.read id x v := by
  cases r <;> simp [liftRef, Ref.read]

def node {n k m : ℕ} (r : Fin m → Ref Bool (Fin n) k) :
    BoolNode m → BooleanTranscript.Gate (Fin n) k
  | .constant b => .and (.const b) (.const true)
  | .copy i => .and (r i) (.const true)
  | .neg i => .not (r i)
  | .conj i j => .and (r i) (r j)

theorem node_eval {n k m : ℕ} (r : Fin m → Ref Bool (Fin n) k)
    (x : Fin n → Bool) (v : Fin k → Bool) (o : BoolNode m) :
    (node r o).eval x v = o.eval (fun i => (r i).read id x v) := by
  cases o <;> simp [node, BoolNode.eval, BooleanTranscript.Gate.eval, Ref.read]

structure Translation {n m : ℕ} (net : BoolNet n m) where
  program : BooleanTranscript.Program (Fin n) net.count
  refs : Fin m → Ref Bool (Fin n) net.count
  correct (x : Fin n → Bool) (i : Fin m) : (refs i).read id x (program.run x) = net.eval x i

noncomputable def translate {n m : ℕ} (net : BoolNet n m) : Translation net := by
  induction net with
  | input => exact ⟨.nil, .var, fun _ _ => rfl⟩
  | @add k net o ih =>
    let refs : Fin (k+1) → Ref Bool (Fin n) (net.count+1) :=
      Fin.snoc (fun i => liftRef (ih.refs i)) (.gate (Fin.last net.count))
    refine ⟨ih.program.snoc (node ih.refs o), refs, ?_⟩
    intro x i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have hr : refs (Fin.last k) = .gate (Fin.last net.count) := Fin.snoc_last ..
      rw [hr, BoolNet.eval_add_last]
      simp only [Ref.read, BooleanTranscript.Program.run]
      rw [Fin.snoc_last, node_eval]
      congr 1
      funext j
      exact ih.correct x j
    · have hr : refs j.castSucc = liftRef (ih.refs j) := Fin.snoc_castSucc ..
      rw [hr, BoolNet.eval_add_castSucc]
      exact (liftRef_read _ _ _ _).trans (ih.correct x j)

/-- Select any output of a shared word network in the AND/NOT circuit model of §11. -/
noncomputable def circuit {n m : ℕ} (N : BooleanNetwork n m) (i : Fin m) :
    BooleanTranscript.Circuit (Fin n) N.net.count :=
  ⟨(translate N.net).program, (translate N.net).refs (N.output i)⟩

/-- The designated output bit agrees on every assignment. -/
theorem circuit_eval {n m : ℕ} (N : BooleanNetwork n m) (i : Fin m) (x : Fin n → Bool) :
    (circuit N i).eval x = N.eval x i := (translate N.net).correct x _

end Transcript
end ResidueEntryField

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0106x1
section


-- SOURCE OAI.Computability.BorderVNP.ResidueEntryField
section
/-! # Prime-field limbs for the §10.2 residue-entry computation

Coordinates in a supplied basis of the finite extension use ordinary binary representatives
in the prime field. The multiplication table and the matrix of a linear coordinate
projection are advice. The circuits below use binary modular arithmetic on the limbs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryField

open ExactQuantumFactoring BooleanNetwork BitArithmetic
open scoped BigOperators

variable {n d w p : ℕ}

/-- Natural value of a little-endian bit word. -/
def value (x : Fin w → Bool) : ℕ := (bitsValue x).toNat

/-- A fixed binary limb. This is also how the modulus is supplied to the reduction circuit. -/
def literal (n w a : ℕ) : BooleanNetwork n w := wordConstant (.ofNat w a)

private theorem literal_value (a : ℕ) (x : Fin n → Bool) (ha : a < 2^w) :
    value ((literal n w a).eval x) = a := by
  simp [literal, value, wordConstant_eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]

private theorem literal_count (a : ℕ) : (literal n w a).net.count = w :=
  wordConstant_count _

/-- Polynomial bound for the fixed overhead of a single prime-field operation. -/
def limbCost (w : ℕ) : ℕ := 2000 * (w+1)^2

/-- Multiply two prime-field limbs, returning the least nonnegative representative. -/
def times (p : ℕ) (a b : BooleanNetwork n w) : BooleanNetwork n w :=
  mulMod a b (literal n w p)

/-- Add two prime-field limbs and reduce the result modulo the prime. -/
def plus (p : ℕ) (a b : BooleanNetwork n w) : BooleanNetwork n w :=
  addMod a b (literal n w p)

private theorem times_count (a b : BooleanNetwork n w) :
    (times p a b).net.count ≤ a.net.count + b.net.count + limbCost w := by
  have h := mulMod_count a b (literal n w p)
  rw [literal_count] at h
  dsimp only [times, limbCost]
  nlinarith

private theorem plus_count (a b : BooleanNetwork n w) :
    (plus p a b).net.count ≤ a.net.count + b.net.count + limbCost w := by
  have h := addMod_count a b (literal n w p)
  rw [literal_count] at h
  dsimp only [plus, limbCost]
  nlinarith

variable [Fact p.Prime]

private theorem times_value (hp : p < 2^w) (a b : BooleanNetwork n w) (x : Fin n → Bool)
    (s t : ZMod p) (hs : value (a.eval x) = s.val) (ht : value (b.eval x) = t.val) :
    value ((times p a b).eval x) = (s*t).val := by
  have hm := literal_value p x hp
  have pos := (Fact.out : Nat.Prime p).pos
  unfold times value at *
  rw [mulMod_word _ _ _ _ (hm.symm ▸ pos), hm, hs, ht, ZMod.val_mul]

private theorem plus_value (hp : p < 2^w) (a b : BooleanNetwork n w) (x : Fin n → Bool)
    (s t : ZMod p) (hs : value (a.eval x) = s.val) (ht : value (b.eval x) = t.val) :
    value ((plus p a b).eval x) = (s+t).val := by
  have hm := literal_value p x hp
  have pos := (Fact.out : Nat.Prime p).pos
  unfold plus value at *
  rw [addMod_value _ _ _ _ (hm.symm ▸ pos), hm, hs, ht, ZMod.val_add]

/-- Sum a finite table of prime-field limb networks with a linear sequence of modular additions. -/
def sumLimbs (p : ℕ) (f : Fin d → BooleanNetwork n w) : BooleanNetwork n w :=
  sumMod (literal n w p) (List.ofFn f)

private theorem sumLimbs_value (hp : p < 2^w) (f : Fin d → BooleanNetwork n w)
    (x : Fin n → Bool) (v : Fin d → ZMod p) (hv : ∀ i, value ((f i).eval x) = (v i).val) :
    value ((sumLimbs p f).eval x) = (∑ i, v i).val := by
  have hm := literal_value p x hp
  have pos := (Fact.out : Nat.Prime p).pos
  unfold sumLimbs value at *
  rw [sumMod_value _ _ _ (hm.symm ▸ pos), hm, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply, hv]
  rw [← ZMod.val_natCast]
  simp

omit [Fact p.Prime] in
private theorem sumLimbs_count (f : Fin d → BooleanNetwork n w) (c : ℕ)
    (hc : ∀ i, (f i).net.count ≤ c) :
    (sumLimbs p f).net.count ≤ w + d * (c + limbCost w) := by
  have h := sumMod_count (literal n w p) (List.ofFn f) (c := c) (by
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact hc i)
  rw [List.length_ofFn, literal_count] at h
  refine h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _)
  dsimp only [limbCost]
  nlinarith

variable {K : Type*} [Field K] [Algebra (ZMod p) K]

/-- All limbs equal the canonical prime-field representatives of the basis coordinates. -/
def Represents (B : Module.Basis (Fin d) (ZMod p) K) (v : Fin (d*w) → Bool) (a : K) : Prop :=
  ∀ i, value (block v i) = (B.coord i a).val

/-- Encode a supplied field constant as its basis coordinates. -/
noncomputable def fieldConst (n w : ℕ) (B : Module.Basis (Fin d) (ZMod p) K) (a : K) :
    BooleanNetwork n (d*w) := wordBlocks fun i => literal n w (B.coord i a).val

/-- Constant advice yields the canonical encoding. -/
theorem fieldConst_value (hp : p < 2^w) (B : Module.Basis (Fin d) (ZMod p) K)
    (a : K) (x : Fin n → Bool) : Represents B ((fieldConst n w B a).eval x) a := by
  intro i
  rw [fieldConst, wordBlocks_eval]
  exact literal_value _ _ ((ZMod.val_lt _).trans hp)

/-- Number of Boolean gates used to materialize a field constant. -/
theorem fieldConst_count (B : Module.Basis (Fin d) (ZMod p) K) (a : K) :
    (fieldConst n w B a).net.count ≤ d*w*w :=
  wordBlocks_count _ (fun _ => (literal_count _).le)

private theorem coord_mul (B : Module.Basis (Fin d) (ZMod p) K) (a b : K) (i : Fin d) :
    ∑ j, ∑ k, (B.coord j a * B.coord k b) * B.coord i (B j * B k) = B.coord i (a*b) := by
  conv_rhs => rw [← B.sum_repr a, ← B.sum_repr b]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul,
    smul_eq_mul, mul_assoc, Module.Basis.coord_apply]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

/-- Circuit for a single output coordinate of a multiplication table. -/
noncomputable def productLimb (B : Module.Basis (Fin d) (ZMod p) K)
    (u v : Fin d → BooleanNetwork n w) (i : Fin d) : BooleanNetwork n w :=
  sumLimbs p fun j => sumLimbs p fun k =>
    times p (times p (u j) (v k)) (literal n w (B.coord i (B j * B k)).val)

private theorem productLimb_value (hp : p < 2^w) (B : Module.Basis (Fin d) (ZMod p) K)
    (u v : Fin d → BooleanNetwork n w) (x : Fin n → Bool) (a b : K)
    (hu : ∀ j, value ((u j).eval x) = (B.coord j a).val)
    (hv : ∀ k, value ((v k).eval x) = (B.coord k b).val) (i : Fin d) :
    value ((productLimb B u v i).eval x) = (B.coord i (a*b)).val := by
  rw [← coord_mul B a b i]
  apply sumLimbs_value hp
  intro j
  apply sumLimbs_value hp
  intro k
  apply times_value hp
  · exact times_value hp _ _ _ _ _ (hu _) (hv _)
  · exact literal_value _ _ ((ZMod.val_lt _).trans hp)

/-- Fixed gate budget for one multiplication coordinate with both operands supplied on wires. -/
def productLimbCost (d w : ℕ) : ℕ :=
  w + d * (w + d * (w + 3 * limbCost w) + limbCost w)

private theorem productLimb_count (B : Module.Basis (Fin d) (ZMod p) K)
    (u v : Fin d → BooleanNetwork n w) (hu : ∀ j, (u j).net.count = 0)
    (hv : ∀ k, (v k).net.count = 0) (i : Fin d) :
    (productLimb B u v i).net.count ≤ productLimbCost d w := by
  apply sumLimbs_count
  intro j
  refine (sumLimbs_count _ (w + 2*limbCost w) ?_).trans ?_
  · intro k
    have h := times_count (p := p) (u j) (v k)
    rw [hu, hv] at h
    have h' := times_count (p := p) (times p (u j) (v k)) (literal n w (B.coord i (B j*B k)).val)
    rw [literal_count] at h'
    omega
  · apply Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_)
    omega

/-- Apply a supplied prime-field linear projection to a field element. -/
noncomputable def linearLimb (B : Module.Basis (Fin d) (ZMod p) K) (π : K →ₗ[ZMod p] ZMod p) :
    BooleanNetwork (d*w) w := sumLimbs p fun i =>
      times p (blockNet d w i) (literal (d*w) w (π (B i)).val)

/-- The projection circuit computes the true prime-field coordinate. -/
theorem linearLimb_value (hp : p < 2^w) (B : Module.Basis (Fin d) (ZMod p) K)
    (π : K →ₗ[ZMod p] ZMod p) (a : K) (x : Fin (d*w) → Bool) (hx : Represents B x a) :
    value ((linearLimb B π).eval x) = (π a).val := by
  have h : (∑ i, B.coord i a * π (B i)) = π a := by
    conv_rhs => rw [← B.sum_repr a]
    simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]
  rw [← h]
  apply sumLimbs_value hp
  intro i
  exact times_value hp _ _ _ _ _ (hx i) (literal_value _ _ ((ZMod.val_lt _).trans hp))

/-- Gate count of a supplied linear projection. -/
theorem linearLimb_count (B : Module.Basis (Fin d) (ZMod p) K) (π : K →ₗ[ZMod p] ZMod p) :
    (linearLimb (w := w) B π).net.count ≤ w + d*(w + limbCost w + limbCost w) := by
  apply sumLimbs_count
  intro i
  simpa only [blockNet_count, zero_add, literal_count] using
    times_count (p := p) (blockNet d w i) (literal (d*w) w (π (B i)).val)

def operand (side : Fin (d*w) → Fin (d*w+d*w)) (i : Fin d) :
    BooleanNetwork (d*w+d*w) w := select fun j => side (finProdFinEquiv (i,j))

/-- A field gate on a pair of encoded operands. Subtraction negates the second limb
by a prime-field scalar multiplication. Multiplication contracts the supplied table. -/
noncomputable def fieldGate (w : ℕ) (B : Module.Basis (Fin d) (ZMod p) K)
    (op : VPVNP.BinOp) : BooleanNetwork (d*w+d*w) (d*w) := wordBlocks fun i =>
  let u := operand (Fin.castAdd (d*w))
  let v := operand (Fin.natAdd (d*w))
  match op with
  | .add => plus p (u i) (v i)
  | .sub => plus p (u i) (times p (v i) (literal _ _ (-1 : ZMod p).val))
  | .mul => productLimb B u v i

/-- All three field operations agree on every pair of canonically encoded inputs. -/
theorem fieldGate_value (hp : p < 2^w) (B : Module.Basis (Fin d) (ZMod p) K)
    (op : VPVNP.BinOp) (x y : Fin (d*w) → Bool) (a b : K)
    (hx : Represents B x a) (hy : Represents B y b) :
    Represents B ((fieldGate w B op).eval (Fin.append x y)) (op.apply a b) := by
  let u := operand (Fin.castAdd (d*w))
  let v := operand (Fin.natAdd (d*w))
  have hu (i : Fin d) : value ((u i).eval (Fin.append x y)) = (B.coord i a).val := by
    convert hx i using 2
    funext j
    exact Fin.append_left _ _ _
  have hv (i : Fin d) : value ((v i).eval (Fin.append x y)) = (B.coord i b).val := by
    convert hy i using 2
    funext j
    exact Fin.append_right _ _ _
  intro i
  rw [fieldGate, wordBlocks_eval]
  cases op with
  | add => simpa only [VPVNP.BinOp.apply, map_add] using
      plus_value hp (u i) (v i) _ _ _ (hu i) (hv i)
  | sub =>
    have hs := times_value hp (v i) (literal _ w (-1 : ZMod p).val) (Fin.append x y)
      (B.coord i b) (-1) (hv i) (literal_value _ _ ((ZMod.val_lt _).trans hp))
    simpa only [VPVNP.BinOp.apply, map_sub, map_add, map_neg, mul_neg, mul_one, sub_eq_add_neg] using
      plus_value hp (u i) (times p (v i) (literal _ _ (-1 : ZMod p).val)) _ _ _ (hu i) hs
  | mul => exact productLimb_value hp B u v _ a b hu hv i

/-- A common polynomial gate budget for the field operations. -/
def fieldGateCost (d w : ℕ) : ℕ := d*w*(w + 2*limbCost w + productLimbCost d w)

/-- The bit complexity of one shared arithmetic operation is polynomial in the number of
coordinates and the modulus width, including the cost of reading the advised table. -/
theorem fieldGate_count (B : Module.Basis (Fin d) (ZMod p) K) (op : VPVNP.BinOp) :
    (fieldGate w B op).net.count ≤ fieldGateCost d w := by
  apply wordBlocks_count
  intro i
  let u := operand (Fin.castAdd (d*w))
  let v := operand (Fin.natAdd (d*w))
  have hu (j : Fin d) : (u j).net.count = 0 := rfl
  have hv (j : Fin d) : (v j).net.count = 0 := rfl
  cases op with
  | add =>
    have h := plus_count (p := p) (u i) (v i)
    rw [hu,hv] at h
    exact h.trans (by omega)
  | sub =>
    have h := times_count (p := p) (v i) (literal _ w (-1 : ZMod p).val)
    have hh := plus_count (p := p) (u i) (times p (v i) (literal _ w (-1 : ZMod p).val))
    rw [hv, literal_count] at h
    rw [hu] at hh
    exact hh.trans (by omega)
  | mul => exact (productLimb_count B u v hu hv i).trans (by omega)

end ResidueEntryField

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueEntryFieldProgram
section
/-! # Compile field straight-line evaluations on a residue branch

The Boolean compiler retains every previously computed field value. Input variables and
gate references select already available wires. Thus the bit-gate cost grows linearly with
the arithmetic DAG size, regardless of fanout.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryField

open ExactQuantumFactoring BooleanNetwork BitArithmetic VPVNP

variable {p s d w k : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K]

/-- Additional bit gates allowed per arithmetic gate, including two literal operands. -/
def stepCost (d w : ℕ) : ℕ := 2*(d*w*w) + fieldGateCost d w

structure Bank (B : Module.Basis (Fin d) (ZMod p) K) (w : ℕ)
    (P : Program K (Fin s) k) where
  width : ℕ
  net : BooleanNetwork (s*(d*w)) width
  varWire : Fin s → Fin (d*w) → Fin width
  gateWire : Fin k → Fin (d*w) → Fin width
  cost : net.net.count ≤ k*stepCost d w
  inputs (x : Fin (s*(d*w)) → Bool) (i : Fin s) :
    net.eval x ∘ varWire i = block x i
  gates (x : Fin (s*(d*w)) → Bool) (f : Fin s → K)
    (h : ∀ i, Represents B (block x i) (f i)) (i : Fin k) :
    Represents B (net.eval x ∘ gateWire i) (P.run id f i)

noncomputable def readNet {B : Module.Basis (Fin d) (ZMod p) K} {P : Program K (Fin s) k}
    (A : Bank B w P) : Ref K (Fin s) k → BooleanNetwork A.width (d*w)
  | .var i => select (A.varWire i)
  | .gate j => select (A.gateWire j)
  | .const a => fieldConst A.width w B a

theorem readNet_count {B : Module.Basis (Fin d) (ZMod p) K} {P : Program K (Fin s) k}
    (A : Bank B w P) (r : Ref K (Fin s) k) : (readNet A r).net.count ≤ d*w*w := by
  cases r with
  | var | gate => exact Nat.zero_le _
  | const => exact fieldConst_count _ _

theorem readNet_value {B : Module.Basis (Fin d) (ZMod p) K} {P : Program K (Fin s) k}
    (A : Bank B w P) (hp : p < 2^w) (r : Ref K (Fin s) k) (x : Fin (s*(d*w)) → Bool)
    (f : Fin s → K) (h : ∀ i, Represents B (block x i) (f i)) :
    Represents B ((readNet A r).eval (A.net.eval x)) (r.read id f (P.run id f)) := by
  cases r with
  | var i => simpa only [readNet, eval_select, A.inputs, Ref.read] using h i
  | gate i => exact A.gates _ _ h i
  | const a => exact fieldConst_value hp _ _ _

noncomputable def bank (B : Module.Basis (Fin d) (ZMod p) K) (hp : p < 2^w)
    (P : Program K (Fin s) k) : Bank B w P := by
  induction P with
  | nil => exact ⟨_, select id, fun i j => finProdFinEquiv (i,j), Fin.elim0,
      by simp, fun _ _ => rfl, fun _ _ _ i => i.elim0⟩
  | @snoc k P op r t A =>
    let new := ((readNet A r).pair (readNet A t)).comp (fieldGate w B op)
    let N := A.net.comp ((select id).pair new)
    let oldVar := fun i => Fin.castAdd (d*w) ∘ A.varWire i
    let oldGate := fun i => Fin.castAdd (d*w) ∘ A.gateWire i
    let gates : Fin (k+1) → Fin (d*w) → Fin (A.width + d*w) :=
      Fin.snoc oldGate (Fin.natAdd A.width)
    have hN (x) : N.eval x = Fin.append (A.net.eval x) (new.eval (A.net.eval x)) := by
      simp only [N, eval_comp, eval_pair, eval_select, Function.comp_id]
    refine ⟨_, N, oldVar, gates, ?_, ?_, ?_⟩
    · have hr := readNet_count A r
      have ht := readNet_count A t
      have hg := fieldGate_count (w := w) B op
      simp only [N, new, count_comp, count_pair, count_select, zero_add, Nat.succ_mul]
      have ha := A.cost
      unfold stepCost at *
      omega
    · intro x i
      rw [hN, ← A.inputs x i]
      funext j
      exact Fin.append_left _ _ _
    · intro x f h i
      rw [hN]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [show gates (Fin.last k) = Fin.natAdd A.width from Fin.snoc_last ..]
        rw [show (Fin.append (A.net.eval x) (new.eval (A.net.eval x)) ∘ Fin.natAdd A.width) =
          new.eval (A.net.eval x) from funext (fun _ => Fin.append_right ..)]
        simp only [new, eval_comp, eval_pair, Program.run, Fin.lastCases_last]
        exact fieldGate_value hp _ _ _ _ _ _ (readNet_value A hp r x f h)
          (readNet_value A hp t x f h)
      · rw [show gates j.castSucc = oldGate j from Fin.snoc_castSucc ..]
        rw [show (Fin.append (A.net.eval x) (new.eval (A.net.eval x)) ∘ oldGate j) =
          A.net.eval x ∘ A.gateWire j from funext (fun _ => Fin.append_left ..)]
        simpa only [Program.run, Fin.lastCases_castSucc] using A.gates x f h j

/-- Simulate an exact field circuit on the guessed basis coordinates. -/
noncomputable def compile (B : Module.Basis (Fin d) (ZMod p) K) (hp : p < 2^w)
    (C : Circuit K (Fin s) k) : BooleanNetwork (s*(d*w)) (d*w) :=
  let A := bank B hp C.program
  A.net.comp (readNet A C.output)

/-- The simulation produces the canonical binary limbs of the evaluated field expression. -/
theorem compile_value (B : Module.Basis (Fin d) (ZMod p) K) (hp : p < 2^w)
    (C : Circuit K (Fin s) k) (x : Fin (s*(d*w)) → Bool) (f : Fin s → K)
    (h : ∀ i, Represents B (block x i) (f i)) :
    Represents B ((compile B hp C).eval x) (C.eval id f) := by
  rw [compile, eval_comp]
  exact readNet_value _ hp _ _ _ h

/-- The arithmetic DAG may reuse gates without increasing the linear factor in its size. -/
theorem compile_count (B : Module.Basis (Fin d) (ZMod p) K) (hp : p < 2^w)
    (C : Circuit K (Fin s) k) :
    (compile B hp C).net.count ≤ k*stepCost d w + d*w*w := by
  rw [compile, count_comp]
  exact Nat.add_le_add (bank B hp C.program).cost (readNet_count _ _)

/-- The AND/NOT circuit for any requested output bit of the simulated field register. -/
noncomputable def outputCircuit (B : Module.Basis (Fin d) (ZMod p) K) (hp : p < 2^w)
    (C : Circuit K (Fin s) k) (j : Fin (d*w)) :
    BooleanTranscript.Circuit (Fin (s*(d*w))) (compile B hp C).net.count :=
  Transcript.circuit _ j

/-- Every projected output bit is computed by the live processor's circuit interpreter. -/
theorem outputCircuit_eval (B : Module.Basis (Fin d) (ZMod p) K) (hp : p < 2^w)
    (C : Circuit K (Fin s) k) (j : Fin (d*w)) (x : Fin (s*(d*w)) → Bool) :
    (outputCircuit B hp C j).eval x = (compile B hp C).eval x j :=
  Transcript.circuit_eval _ _ _

end ResidueEntryField

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueEntryBasis
section
/-! # Binary selection of residue basis elements and linear projections

The row index chooses one advised basis element and the column index chooses one
prime-field coordinate functional. Both indices are ordinary little-endian words.
Selection scans only the basis dimension, irrespective of the field cardinality.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryBasis

open ExactQuantumFactoring BooleanNetwork BitArithmetic BorderVNP.ResidueEntryField

variable {n r m D d w p : ℕ}

def addressMatch (addr : Fin r → Fin n) (i : Fin D) : BooleanNetwork n 1 :=
  ((select addr).pair (literal n r i.val)).comp (wordEq r)

private theorem matches_eval (hr : D ≤ 2^r) (addr : Fin r → Fin n) (x : Fin n → Bool) (i : Fin D) :
    (addressMatch addr i).eval x 0 = true ↔ value (x ∘ addr) = i.val := by
  rw [addressMatch,eval_comp,eval_pair,wordEq_eval,decide_eq_true_eq,eval_select]
  change bitsValue (x ∘ addr) = bitsValue ((wordConstant (.ofNat r i.val)).eval x) ↔ _
  rw [wordConstant_eval]
  change bitsValue (x ∘ addr) = BitVec.ofNat r i.val ↔ (bitsValue (x ∘ addr)).toNat = i.val
  have hi := i.isLt.trans_le hr
  constructor
  · intro e; rw [e,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi]
  · intro e; exact BitVec.eq_of_toNat_eq (by rw [e,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi])

private theorem matches_count (addr : Fin r → Fin n) (i : Fin D) :
    (addressMatch addr i).net.count ≤ 97*r+21 := by
  have h := wordEq_count r
  simp only [addressMatch,count_comp,count_pair,count_select,literal,wordConstant_count]
  omega

/-- Scan all `D` possible binary indices and select the matching supplied output word.
Every bit is zero when the input index exceeds the last row. -/
def indexed (addr : Fin r → Fin n) (rows : Fin D → BooleanNetwork n m) : BooleanNetwork n m :=
  vector fun b => any (List.ofFn fun i =>
    (addressMatch addr i).band ((rows i).rewire fun _ => b))

/-- Precise bitwise semantics, valid even on an out-of-range row. -/
theorem indexed_eval (hr : D ≤ 2^r) (addr : Fin r → Fin n) (rows : Fin D → BooleanNetwork n m)
    (x : Fin n → Bool) (b : Fin m) :
    (indexed addr rows).eval x b = true ↔ ∃ i : Fin D, value (x ∘ addr) = i.val ∧
      (rows i).eval x b = true := by
  simp only [indexed,eval_vector,any_eval,List.mem_ofFn,exists_exists_eq_and,eval_band,
    Bool.and_eq_true,matches_eval hr,eval_rewire,Function.comp_apply]

/-- At a given in-range index the whole selected word equals the corresponding row. -/
theorem indexed_at (hr : D ≤ 2^r) (addr : Fin r → Fin n) (rows : Fin D → BooleanNetwork n m)
    (x : Fin n → Bool) (i : Fin D) (hi : value (x ∘ addr) = i.val) :
    (indexed addr rows).eval x = (rows i).eval x := by
  funext b
  apply Bool.eq_iff_iff.mpr
  rw [indexed_eval hr,hi]
  constructor
  · rintro ⟨j,h,hb⟩
    exact Fin.ext h ▸ hb
  · intro h; exact ⟨i,rfl,h⟩

/-- The lookup gate cost is polynomial in both table dimensions, the address width,
and the maximum gate count of a supplied row. -/
def lookupBudget (D m r s : ℕ) := m*(D*(97*r+s+26)+1)

/-- Polynomially many rows of polynomial width and cost give polynomial lookup size. -/
theorem polynomiallyBounded_lookupBudget {D m r s : ℕ → ℕ}
    (hD : VPVNP.PolynomiallyBounded D) (hm : VPVNP.PolynomiallyBounded m)
    (hr : VPVNP.PolynomiallyBounded r) (hs : VPVNP.PolynomiallyBounded s) :
    VPVNP.PolynomiallyBounded fun n => lookupBudget (D n) (m n) (r n) (s n) :=
  let c := VPVNP.PolynomiallyBounded.const
  hm.mul ((hD.mul ((((c 97).mul hr).add hs).add (c 26))).add (c 1))

/-- The gate count of the complete word selector. -/
theorem indexed_count (addr : Fin r → Fin n) (rows : Fin D → BooleanNetwork n m) (s : ℕ)
    (hs : ∀ i, (rows i).net.count ≤ s) : (indexed addr rows).net.count ≤ lookupBudget D m r s := by
  apply count_vector_le
  intro b
  let cs := List.ofFn fun i => (addressMatch addr i).band ((rows i).rewire fun _ : Fin 1 => b)
  have h := any_count (c := 97*r+s+22) cs (by
    intro v hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    simp only [count_band,count_rewire]
    have := matches_count addr i
    have := hs i
    omega)
  simpa only [cs,List.length_ofFn,Nat.add_assoc] using h

/-- Lookup of an arbitrary advised bit table with the minimal binary address width. -/
def adviceLookup (tab : Fin D → Fin m → Bool) : BooleanNetwork (Nat.clog 2 D) m :=
  indexed id fun i => vector fun b => constant (tab i b)

/-- The advised lookup returns exactly the addressed row. -/
theorem adviceLookup_at (tab : Fin D → Fin m → Bool) (x : Fin (Nat.clog 2 D) → Bool)
    (i : Fin D) (hi : value x = i.val) : (adviceLookup tab).eval x = tab i := by
  unfold adviceLookup
  rw [indexed_at (Nat.le_pow_clog Nat.one_lt_two D) _ _ _ i (by simpa using hi)]
  funext b
  simp

/-- Out-of-range addresses return the zero word. -/
theorem adviceLookup_outside (tab : Fin D → Fin m → Bool) (x : Fin (Nat.clog 2 D) → Bool)
    (hi : D ≤ value x) : (adviceLookup tab).eval x = fun _ => false := by
  funext b
  apply Bool.eq_false_iff.mpr
  intro hx
  rw [adviceLookup,indexed_eval (Nat.le_pow_clog Nat.one_lt_two D)] at hx
  obtain ⟨i,h,_⟩ := hx
  change value x = i.val at h
  exact (Nat.not_lt_of_ge hi) (h ▸ i.isLt)

/-- The advised table of width-`m` bit strings uses polynomially many gates. -/
theorem adviceLookup_count (tab : Fin D → Fin m → Bool) :
    (adviceLookup tab).net.count ≤ lookupBudget D m (Nat.clog 2 D) m :=
  indexed_count _ _ _ (fun _ => by simp)

variable {K : Type*} [Field K] [Fact p.Prime] [Algebra (ZMod p) K]

/-- Select a supplied basis element or its image in the interpolation extension. -/
noncomputable def basisLookup (w : ℕ) (B : Module.Basis (Fin d) (ZMod p) K) (u : Fin D → K) :
    BooleanNetwork (Nat.clog 2 D) (d*w) :=
  adviceLookup fun i => (fieldConst 0 w B (u i)).eval Fin.elim0

/-- An addressed row really represents its supplied element in the interpolation-field basis. -/
theorem basisLookup_at (hp : p < 2^w) (B : Module.Basis (Fin d) (ZMod p) K) (u : Fin D → K)
    (x : Fin (Nat.clog 2 D) → Bool) (i : Fin D) (hi : value x = i.val) :
    Represents B ((basisLookup w B u).eval x) (u i) := by
  rw [basisLookup,adviceLookup_at _ x i hi]
  exact fieldConst_value hp B (u i) Fin.elim0

/-- Basis-word advice has polynomial size in both basis dimensions and the prime limb width. -/
theorem basisLookup_count (B : Module.Basis (Fin d) (ZMod p) K) (u : Fin D → K) :
    (basisLookup w B u).net.count ≤ lookupBudget D (d*w) (Nat.clog 2 D) (d*w) :=
  adviceLookup_count _

/-- Select the column's prime-field linear functional using its binary index. The input
is the column index followed by the interpolation-field element. -/
noncomputable def projectionLookup (r w : ℕ) (B : Module.Basis (Fin d) (ZMod p) K)
    (π : Fin D → K →ₗ[ZMod p] ZMod p) : BooleanNetwork (r+d*w) w :=
  indexed (Fin.castAdd (d*w)) fun i => (select (Fin.natAdd r)).comp (linearLimb B (π i))

/-- The selected linear form yields the actual prime-field value of the column. -/
theorem projectionLookup_at (hr : D ≤ 2^r) (hp : p < 2^w) (B : Module.Basis (Fin d) (ZMod p) K)
    (π : Fin D → K →ₗ[ZMod p] ZMod p) (idx : Fin r → Bool) (i : Fin D) (hi : value idx = i.val)
    (x : Fin (d*w) → Bool) (a : K) (hx : Represents B x a) :
    value ((projectionLookup r w B π).eval (Fin.append idx x)) = (π i a).val := by
  have hl : Fin.append idx x ∘ Fin.castAdd (d*w) = idx := by ext; simp
  have hh : Fin.append idx x ∘ Fin.natAdd r = x := by ext; simp
  rw [projectionLookup,indexed_at hr _ _ _ i (by rw [hl]; exact hi),eval_comp,eval_select,hh]
  exact linearLimb_value hp B (π i) a x hx

/-- Cost of the binary-indexed coordinate projection over the prime field. -/
theorem projectionLookup_count (B : Module.Basis (Fin d) (ZMod p) K)
    (π : Fin D → K →ₗ[ZMod p] ZMod p) :
    (projectionLookup r w B π).net.count ≤
      lookupBudget D w r (w+d*(w+limbCost w+limbCost w)) :=
  indexed_count _ _ _ fun i => by
    simpa only [count_comp,count_select,zero_add] using linearLimb_count (w := w) B (π i)

end ResidueEntryBasis

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueEntryFieldGuess
section
/-! # Validity and threshold circuits for the packed residue-entry guesses

The two Boolean tests implement the rejection conditions in the multiplicative grid sum
and the final comparison with the prime-field representative. The tests use no field-sized
lookup table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryField

open ExactQuantumFactoring BitArithmetic BooleanNetwork
open ResidueFourier

variable {d w n p b : ℕ}

/-- Split a binary guess into little-endian prime-field limb words. -/
def limbWords (d w : ℕ) : (Fin (d*w) → Bool) ≃ LimbWords d w :=
  (finProdFinEquiv.symm.arrowCongr (Equiv.refl _)).trans ((Equiv.curry _ _ _).trans
    ((Equiv.refl _).arrowCongr ((bitsEquiv w).trans BitVec.equivFin.toEquiv)))

/-- The numerical value of the specified limb in the binary guess. -/
theorem limbWords_val (x : Fin (d*w) → Bool) (i : Fin d) :
    (limbWords d w x i).val = value (block x i) := rfl

/-- Circuit checking that every guessed prime-field limb is in range and at least one is nonzero. -/
def validGuess (d w p : ℕ) : BooleanNetwork (d*w) 1 :=
  (all (List.ofFn fun i => wordLt (blockNet d w i) (literal _ _ p))).band
    (any (List.ofFn fun i => wordLt (literal _ _ 0) (blockNet d w i)))

/-- Acceptance by the Boolean range check is exactly the paper's multiplicative-grid condition. -/
theorem validGuess_eval (hp : p < 2^w) (x : Fin (d*w) → Bool) :
    (validGuess d w p).eval x 0 = true ↔ validLimbs p (limbWords d w x) := by
  simp only [validGuess, eval_band, Bool.and_eq_true, all_eval, any_eval,
    List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, exists_exists_eq_and,
    wordLt_eval, decide_eq_true_eq, literal, wordConstant_eval, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hp, Nat.zero_mod, blockNet_eval, validLimbs, limbWords_val, value,
    Nat.pos_iff_ne_zero]

/-- Bit complexity of the validity test, linear in the limb count and the limb width. -/
theorem validGuess_count (d w p : ℕ) :
    (validGuess d w p).net.count ≤ d*(49*w+9) + d*(49*w+12) + 3 := by
  let f := fun i => wordLt (blockNet d w i) (literal _ _ p)
  let g := fun i => wordLt (literal _ _ 0) (blockNet d w i)
  have h (i : Fin d) : (f i).net.count ≤ 49*w+8 := by
    have h := wordLt_count (blockNet d w i) (literal _ _ p)
    rw [blockNet_count, literal, wordConstant_count] at h
    exact h.trans (by omega)
  have h' (i : Fin d) : (g i).net.count ≤ 49*w+8 := by
    have h := wordLt_count (literal _ _ 0) (blockNet d w i)
    rw [blockNet_count, literal, wordConstant_count] at h
    exact h.trans (by omega)
  have ha := all_count (List.ofFn f) (c := 49*w+8) (by
    intro c hc
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
    exact h i)
  have hb := any_count (List.ofFn g) (c := 49*w+8) (by
    intro c hc
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
    exact h' i)
  rw [List.length_ofFn] at ha hb
  change ((all (List.ofFn f)).band (any (List.ofFn g))).net.count ≤ _
  rw [count_band]
  norm_num [Nat.add_assoc] at ha hb
  omega

/-- A guess accepted by the range check is the canonical encoding of the unpacked field element. -/
theorem represents_unpack [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K]
    (B : Module.Basis (Fin d) (ZMod p) K) (x : Fin (d*w) → Bool)
    (h : validLimbs p (limbWords d w x)) :
    Represents B x (unpackScalar B (limbWords d w x)) := by
  intro i
  rw [← limbWords_val]
  change _ = (B.equivFun (B.equivFun.symm _) i).val
  rw [LinearEquiv.apply_symm_apply, ZMod.val_natCast_of_lt (h.1 i)]

/-- Widen the final threshold guess to the modulus width, and compare to the prime-field
coordinate computed by the residue-entry evaluator. -/
def threshold (y : BooleanNetwork n b) (coord : BooleanNetwork n w) : BooleanNetwork n 1 :=
  wordLt (y.comp (resizeWord b w)) coord

/-- The threshold circuit returns one exactly on guesses strictly below the representative. -/
theorem threshold_eval (hb : b ≤ w) (y : BooleanNetwork n b) (coord : BooleanNetwork n w)
    (x : Fin n → Bool) (v : ZMod p) (h : value (coord.eval x) = v.val) :
    (threshold y coord).eval x 0 = true ↔ value (y.eval x) < v.val := by
  rw [threshold, wordLt_eval, decide_eq_true_eq, eval_comp, resizeWord_toNat hb, ← h]
  rfl

/-- Cost of the threshold test above the two supplied input circuits. -/
theorem threshold_count (y : BooleanNetwork n b) (coord : BooleanNetwork n w) :
    (threshold y coord).net.count ≤ y.net.count + coord.net.count + 49*w + 8 := by
  have h := wordLt_count (y.comp (resizeWord b w)) coord
  rw [count_comp] at h
  exact h.trans (by have := resizeWord_count b w; omega)

end ResidueEntryField

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueEntryFieldBudget
section
/-! # Bit budget of residue-field arithmetic

The finite-field cardinality bound in §10.2 controls the limb width and the extension
degree simultaneously. The actual Boolean gate budget is polynomial in this bit bound.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryField

variable {p m s k d w : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Fintype K]
  [Algebra (ZMod p) K]

/-- The characteristic and the number of basis limbs are both controlled by the field's
binary size. The extra bit accommodates the literal modulus also at characteristic two. -/
theorem dimensions_le (B : Module.Basis (Fin d) (ZMod p) K)
    (hcard : Fintype.card K ≤ 2^m) :
    d ≤ m ∧ Nat.clog 2 p + 1 ≤ m + 1 ∧ p < 2^(Nat.clog 2 p + 1) := by
  have hc : p^d = Fintype.card K := by
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := K), ZMod.card,
      Module.finrank_eq_card_basis B, Fintype.card_fin]
  have htwo := (Fact.out : Nat.Prime p).two_le
  have hd : 2^d ≤ 2^m := ((Nat.pow_le_pow_left htwo d).trans_eq hc).trans hcard
  have hp : p ≤ 2^m := by
    have h := Fintype.card_le_of_injective _ (algebraMap (ZMod p) K).injective
    rw [ZMod.card] at h
    exact h.trans hcard
  refine ⟨(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hd,
    Nat.succ_le_succ (Nat.clog_le_of_le_pow hp), ?_⟩
  have h := Nat.le_pow_clog (by decide : 1 < 2) p
  exact h.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

omit [Fact p.Prime] in
/-- The cost of an extension-field gate, including two advised constants, grows at most
as the sixth power of the binary size parameter. -/
theorem stepCost_le (hd : d ≤ m) (hw : w ≤ m+1) :
    stepCost d w ≤ 20000 * (m+2)^6 := by
  calc
    _ ≤ stepCost m (m+1) := by
      unfold stepCost fieldGateCost productLimbCost limbCost
      gcongr
    _ ≤ _ := by
      unfold stepCost fieldGateCost productLimbCost limbCost
      ring_nf
      omega

/-- Concrete short-path bound for an arbitrary shared arithmetic DAG on a field with at
most `m` bits per element. Each output bit can be selected as an AND/NOT circuit. -/
theorem compile_count_of_card (B : Module.Basis (Fin d) (ZMod p) K) (C : VPVNP.Circuit K (Fin s) k)
    (hcard : Fintype.card K ≤ 2^m) :
    (compile B (dimensions_le B hcard).2.2 C).net.count ≤ (k+1)*20000*(m+2)^6 := by
  obtain ⟨hd,hw,_⟩ := dimensions_le B hcard
  have h := compile_count B (dimensions_le B hcard).2.2 C
  have hc := stepCost_le hd hw
  have hconst : d*(Nat.clog 2 p+1)*(Nat.clog 2 p+1) ≤ stepCost d (Nat.clog 2 p+1) := by
    unfold stepCost
    omega
  calc
    _ ≤ (k+1)*stepCost d (Nat.clog 2 p+1) := by rw [Nat.add_mul, one_mul]; omega
    _ ≤ (k+1)*(20000*(m+2)^6) := Nat.mul_le_mul_left _ hc
    _ = _ := by ring

end ResidueEntryField

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueEntryVerifierCore
section
/-! # The combined AND/NOT verifier of a residue summand

The input field expressions share a query tape with the grid-validity and threshold
checks. The projection receives the original tape together with the computed field
result, so the column basis index may select a different linear functional per query.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryVerifierCore

open ExactQuantumFactoring BooleanNetwork BitArithmetic VPVNP
open BorderVNP.ResidueEntryField

variable {I K : Type*} [Fintype I] {p n d w k b : ℕ} [Fact p.Prime]
  [Field K] [Algebra (ZMod p) K]

/-- Evaluate the given field SLP on its supplied operand circuits. The bijection of the
finite variable type with numbered registers preserves every gate. -/
noncomputable def evaluate (B : Module.Basis (Fin d) (ZMod p) K) (hp : p < 2^w)
    (C : Circuit K I k) (inputs : I → BooleanNetwork n (d*w)) : BooleanNetwork n (d*w) :=
  let e := Fintype.equivFin I
  (wordBlocks fun i => inputs (e.symm i)).comp (compile B hp (C.subst (Sum.inl ∘ e) id))

/-- The field register represents the arithmetic result for each query whose operand registers
represent the assigned field inputs. -/
theorem evaluate_value (B : Module.Basis (Fin d) (ZMod p) K) (hp : p < 2^w)
    (C : Circuit K I k) (inputs : I → BooleanNetwork n (d*w)) (x : Fin n → Bool) (f : I → K)
    (hf : ∀ i, Represents B ((inputs i).eval x) (f i)) :
    Represents B ((evaluate B hp C inputs).eval x) (C.eval id f) := by
  let e := Fintype.equivFin I
  let A := wordBlocks fun i => inputs (e.symm i)
  let C' := C.subst (Sum.inl ∘ e) id
  have h (i) : Represents B (block (A.eval x) i) (f (e.symm i)) := by
    rw [show block (A.eval x) i = (inputs (e.symm i)).eval x from wordBlocks_eval ..]
    exact hf _
  have hc : C'.eval id (f ∘ e.symm) = C.eval id f := by
    simp [C', Circuit.eval_subst, Function.comp_def]
  rw [evaluate, eval_comp, ← hc]
  exact compile_value B hp C' _ (f ∘ e.symm) h

/-- Cost of evaluating the SLP and reading all supplied input networks. -/
theorem evaluate_count (B : Module.Basis (Fin d) (ZMod p) K) (hp : p < 2^w)
    (C : Circuit K I k) (inputs : I → BooleanNetwork n (d*w)) (a : ℕ)
    (ha : ∀ i, (inputs i).net.count ≤ a) :
    (evaluate B hp C inputs).net.count ≤ Fintype.card I*(d*w)*a + k*stepCost d w + d*w*w := by
  rw [evaluate, count_comp]
  have h := wordBlocks_count (fun i => inputs ((Fintype.equivFin I).symm i)) (fun i => ha _)
  have hc := compile_count B hp (C.subst (Sum.inl ∘ Fintype.equivFin I) id)
  exact (Nat.add_le_add h hc).trans (by omega)

/-- The full residue verifier network, including the indexed projection and binary guess test. -/
noncomputable def verifier (B : Module.Basis (Fin d) (ZMod p) K) (hp : p < 2^w)
    (C : Circuit K I k) (inputs : I → BooleanNetwork n (d*w)) (valid : BooleanNetwork n 1)
    (y : BooleanNetwork n b) (project : BooleanNetwork (n+d*w) w) : BooleanNetwork n 1 :=
  valid.band (threshold y (((select id).pair (evaluate B hp C inputs)).comp project))

/-- Return the validity-filtered threshold bit in the processor's shared AND/NOT gate model. -/
noncomputable def build (B : Module.Basis (Fin d) (ZMod p) K) (hp : p < 2^w)
    (C : Circuit K I k) (inputs : I → BooleanNetwork n (d*w)) (valid : BooleanNetwork n 1)
    (y : BooleanNetwork n b) (project : BooleanNetwork (n+d*w) w) :
    BooleanTranscript.Circuit (Fin n) (verifier B hp C inputs valid y project).net.count :=
  Transcript.circuit _ 0

/-- The combined verifier accepts exactly the valid queries with a successful final guess.
The arithmetic and projection hypotheses are needed only for an accepted validity test. -/
theorem build_eval (B : Module.Basis (Fin d) (ZMod p) K) (hp : p < 2^w) (hb : b ≤ w)
    (C : Circuit K I k) (inputs : I → BooleanNetwork n (d*w)) (valid : BooleanNetwork n 1)
    (y : BooleanNetwork n b) (project : BooleanNetwork (n+d*w) w)
    (x : Fin n → Bool) (f : I → K) (v : ZMod p)
    (hf : valid.eval x 0 = true → ∀ i, Represents B ((inputs i).eval x) (f i))
    (hπ : valid.eval x 0 = true → ∀ z, Represents B z (C.eval id f) →
      value (project.eval (Fin.append x z)) = v.val) :
    (build B hp C inputs valid y project).eval x = true ↔
      valid.eval x 0 = true ∧ value (y.eval x) < v.val := by
  rw [build, Transcript.circuit_eval, verifier, eval_band, Bool.and_eq_true]
  refine and_congr_right fun hv => threshold_eval hb _ _ _ v ?_
  simp only [eval_comp, eval_pair, eval_select, Function.comp_id]
  exact hπ hv _ (evaluate_value B hp C inputs x f (hf hv))

/-- Total bit gate budget. The arithmetic part grows linearly in the shared DAG size;
the projection contributes exactly its own network size. -/
theorem build_count (B : Module.Basis (Fin d) (ZMod p) K) (hp : p < 2^w)
    (C : Circuit K I k) (inputs : I → BooleanNetwork n (d*w)) (valid : BooleanNetwork n 1)
    (y : BooleanNetwork n b) (project : BooleanNetwork (n+d*w) w) (a : ℕ)
    (ha : ∀ i, (inputs i).net.count ≤ a) :
    (verifier B hp C inputs valid y project).net.count ≤ Fintype.card I*(d*w)*a +
      k*stepCost d w + d*w*w + valid.net.count + y.net.count + project.net.count + 49*w + 9 := by
  have h := evaluate_count B hp C inputs a ha
  have ht := threshold_count y (((select id).pair (evaluate B hp C inputs)).comp project)
  simp only [count_comp, count_pair, count_select, zero_add] at ht
  rw [verifier, count_band]
  omega

end ResidueEntryVerifierCore

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueEntryFieldGridGuard
section
/-! # Binary guesses on the multiplicative grid

The raw private tape has one field-limb block per variable and one final threshold word.
Fixed query fields may be installed alongside this tape without changing its path count.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryFieldGrid

open ExactQuantumFactoring BitArithmetic BooleanNetwork VPVNP
open ResidueEntryField ResidueEntryVerifierCore ResidueFourier
open scoped BigOperators Classical

variable {p s d w k b n : ℕ} {K : Type*} [Field K]

/-- Decode the complete tuple of binary field blocks and the final threshold word. -/
def choices (s d w b : ℕ) :
    (Fin (s*(d*w)+b) → Bool) ≃ ((Fin s → LimbWords d w) × Fin (2^b)) :=
  let blocks := (finProdFinEquiv.symm.arrowCongr (Equiv.refl _)).trans
    ((Equiv.curry _ _ _).trans ((Equiv.refl _).arrowCongr (limbWords d w)))
  (Fin.appendEquiv _ _).symm.trans (blocks.prodCongr ((bitsEquiv b).trans BitVec.equivFin.toEquiv))

/-- Give the grid coordinates their chart labels while retaining the same raw bit order. -/
noncomputable def namedChoices (γ : Type*) [Fintype γ] (d w b : ℕ) :
    (Fin (Fintype.card γ*(d*w)+b) → Bool) ≃ ((γ → LimbWords d w) × Fin (2^b)) :=
  (choices (Fintype.card γ) d w b).trans
    (((Fintype.equivFin γ).symm.arrowCongr (Equiv.refl _)).prodCongr (Equiv.refl _))

/-- Sum over all private binary guesses while an arbitrary larger query context is held fixed.
The wiring hypothesis only concerns the observed value on that context's installed guesses. -/
theorem sum_query_choices {γ R Q : Type*} [Fintype γ] [AddCommMonoid R]
    (install : (Fin (Fintype.card γ*(d*w)+b) → Bool) → Q) (read : Q → R)
    (f : (γ → LimbWords d w) → Fin (2^b) → R)
    (h : ∀ x, read (install x) = f (namedChoices γ d w b x).1 (namedChoices γ d w b x).2) :
    ∑ x, read (install x) = ∑ a, ∑ y, f a y := by
  calc
    _ = ∑ x, f (namedChoices γ d w b x).1 (namedChoices γ d w b x).2 :=
      Finset.sum_congr rfl fun x _ => h x
    _ = ∑ ay, f ay.1 ay.2 := (namedChoices γ d w b).sum_comp (fun ay => f ay.1 ay.2)
    _ = _ := Fintype.sum_prod_type _

/-- Inputs of the arithmetic circuit select consecutive grid words. -/
def input (b : ℕ) (i : Fin s) : BooleanNetwork (s*(d*w)+b) (d*w) :=
  select fun j => (finProdFinEquiv (i,j)).castAdd b

/-- Canonical limb words selected for a given variable. -/
theorem choices_input (x : Fin (s*(d*w)+b) → Bool) (i : Fin s) :
    (choices s d w b x).1 i = limbWords d w ((input b i).eval x) := rfl

/-- Select the final threshold word. -/
def guess (g b : ℕ) : BooleanNetwork (g+b) b := select (Fin.natAdd g)

/-- The final threshold value is the natural value of the last wires. -/
theorem choices_threshold (x : Fin (s*(d*w)+b) → Bool) :
    (choices s d w b x).2.val = value ((guess (s*(d*w)) b).eval x) := rfl

/-- Test a list of field registers for grid membership, in parallel on the query tape. -/
def gridGuard (p : ℕ) (inputs : Fin s → BooleanNetwork n (d*w)) : BooleanNetwork n 1 :=
  all (List.ofFn fun i => (inputs i).comp (validGuess d w p))

/-- Every tuple coordinate must be a canonical nonzero field element. -/
theorem gridGuard_eval (hp : p < 2^w) (inputs : Fin s → BooleanNetwork n (d*w)) (x : Fin n → Bool) :
    (gridGuard p inputs).eval x 0 = true ↔ ∀ i, validLimbs p (limbWords d w ((inputs i).eval x)) := by
  simp only [gridGuard, all_eval, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
    eval_comp, validGuess_eval hp]

/-- Cost of checking all grid fields, including materialization of the input words. -/
theorem gridGuard_count (inputs : Fin s → BooleanNetwork n (d*w)) (c : ℕ)
    (hc : ∀ i, (inputs i).net.count ≤ c) :
    (gridGuard p inputs).net.count ≤ s*(c + (d*(49*w+9) + d*(49*w+12) + 3) + 1) + 1 := by
  have hh := all_count (List.ofFn fun i => (inputs i).comp (validGuess d w p))
    (c := c + (d*(49*w+9) + d*(49*w+12) + 3)) (by
      intro a ha
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
      rw [count_comp]
      exact Nat.add_le_add (hc _) (validGuess_count ..))
  simpa only [gridGuard, List.length_ofFn] using hh

end ResidueEntryFieldGrid

end BorderVNP
end Computability
end OAI
end
end
