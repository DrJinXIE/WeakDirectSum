module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Compact.P032
public import OAI.Grouped.G006
public import OAI.Grouped.G004
public import OAI.Grouped.G008
public import OAI.Grouped.G005
public import OAI.Grouped.G010
public import OAI.Grouped.G002
public import OAI.Compact.P051
public import OAI.Grouped.G011
public import Mathlib.Algebra.Order.Floor.Div
public import OAI.Grouped.G009
public import OAI.Compact.P004
public import Mathlib.Data.Nat.Size
public import Mathlib.Algebra.MvPolynomial.Rename
public import OAI.Compact.P020
public import Mathlib.Data.List.MinMax
public import Mathlib.Data.List.FinRange
public import OAI.Fused.B0104
public import OAI.Compact.P002

@[expose] public section

-- CLEAN MODULE OAI.Compact.P038
section


-- ORIGINAL MODULE OAI.Fused.B0276
section


-- SOURCE OAI.Computability.BorderVNP.CrossingFusionModeFlags
section
/-! # Checking the range of binary mode fields

The local path indices occupy fixed-width binary fields. This verifier rejects each
unused bit pattern, including all patterns when the label set is empty.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.FusionFlags

open VPVNP
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

variable {σ : Type*} {d M : ℕ}

/-- Decode a little-endian field without restricting it to valid mode labels. -/
noncomputable def decoded {a : ℕ} (bits : Fin a → Bool) : Fin (2^a) :=
  (RAMSerialization.wordBits a).symm bits

/-- The physical bits of a decoded field, including a field of width zero. -/
theorem decoded_bit {a : ℕ} (bits : Fin a → Bool) (b : Fin a) :
    (decoded bits).val.testBit b.val = bits b := by
  rw [LiveHeader.testBit_wordBits, decoded, Equiv.apply_symm_apply]

def validOne (wire : Fin (Nat.clog 2 M) → σ) : Expr σ :=
  Expr.disjoin (List.ofFn fun j : Fin M => OracleBinaryTarget.expr wire j.val)

private theorem validOne_eval (wire : Fin (Nat.clog 2 M) → σ) (x : σ → Bool) :
    (validOne wire).eval x = true ↔ (decoded (x ∘ wire)).val < M := by
  rw [validOne, Expr.eval_disjoin_true]
  simp only [List.mem_ofFn, exists_exists_eq_and]
  have h (j : Fin M) : (OracleBinaryTarget.expr wire j.val).eval x =
      decide ((decoded (x ∘ wire)).val = j.val) :=
    OracleBinaryTarget.expr_eval wire j.val _ (decoded _).isLt x
      (fun i => (decoded_bit (x ∘ wire) i).symm)
  simp only [h, decide_eq_true_eq]
  exact ⟨fun ⟨j,hj⟩ => hj ▸ j.isLt, fun hj => ⟨⟨_,hj⟩,rfl⟩⟩

private theorem validOne_size (wire : Fin (Nat.clog 2 M) → σ) :
    (validOne wire).size ≤ M * (Nat.clog 2 M * 3 + 3) + 1 := by
  have hs := Expr.size_disjoin_le
    (List.ofFn fun j : Fin M => OracleBinaryTarget.expr wire j.val) (Nat.clog 2 M * 3 + 2)
    (fun e he => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he; exact OracleBinaryTarget.expr_size_le ..)
  simpa only [validOne, List.length_ofFn, Nat.add_assoc] using hs

/-- A range check on all mode indices, expressed in the ordinary shared verifier circuit. -/
def modeValidity (wire : Fin d → Fin (Nat.clog 2 M) → σ) : Expr σ :=
  .not (Expr.disjoin (List.ofFn fun i => .not (validOne (wire i))))

/-- The test accepts exactly the tuples of actual mode labels. -/
theorem modeValidity_eval (wire : Fin d → Fin (Nat.clog 2 M) → σ) (x : σ → Bool) :
    (modeValidity wire).eval x = true ↔ ∀ i, (decoded (x ∘ wire i)).val < M := by
  rw [modeValidity, Expr.eval, Bool.not_eq_true', Bool.eq_false_iff]
  change ¬ (_ = true) ↔ _
  rw [Expr.eval_disjoin_true]
  simp only [List.mem_ofFn, exists_exists_eq_and, Expr.eval, Bool.not_eq_true', not_exists,
    Bool.not_eq_false, validOne_eval]

/-- The range check is polynomial in the number, width and alphabet of the mode fields. -/
theorem modeValidity_size (wire : Fin d → Fin (Nat.clog 2 M) → σ) :
    (modeValidity wire).size ≤ d * (M * (Nat.clog 2 M * 3 + 3) + 3) + 2 := by
  have hs := Expr.size_disjoin_le
    (List.ofFn fun i => Expr.not (validOne (wire i))) (M * (Nat.clog 2 M * 3 + 3) + 2)
    (fun e he => by
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
      exact Nat.add_le_add_right (validOne_size _) _)
  simpa only [modeValidity, Expr.size, List.length_ofFn, Nat.add_assoc] using Nat.add_le_add_right hs 1

end Crossing.FusionFlags

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.SignedVerifier
section
/-!
# Verifying the sign of a universal path

The decoder and transition layers are shared with the exact-circuit verifier.
At the signed clock we read both the accepting state and the symbol at the work
head. This yields one Boolean output for each of the two possible nonzero signs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace SignedVerifier

open VPVNP VPVNP.UniversalMachine VPVNP.VerifierMachineDecode
open VPVNP.VerifierMachineIteration VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Frame (step_gate_count_sum)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit (Expr.eval Expr.size)

abbrev Inputs (n T : ℕ) := Fin n ⊕ Fin T
abbrev Decoded (n T : ℕ) := Inputs n T ⊕ DecoderWire n

noncomputable def parse (n T : ℕ) : Frame (Inputs n T) (Decoded n T) :=
  ((decoder n).subst (Frame.initial Sum.inl)).withInput

def initExpr (n T : ℕ) : Slice n T T → Expr (Decoded n T)
  | .inl i => .input (.inl i)
  | .inr (.inl d) => .input (.inr d)
  | .inr (.inr j) => initialRegisterExpr (fun i => .inl (.inl i)) (.inr .empty) j

noncomputable def start (n T : ℕ) := (parse n T).step (initExpr n T)

private theorem parse_word {n T : ℕ} (x : Fin n → Bool) (w : Fin T → Bool) :
    (Frame.initial Sum.inl : Frame (Inputs n T) (Fin n)).eval (Sum.elim x w) = x := by
  funext i
  simp

private theorem start_decode {n T : ℕ} (x : Fin n → Bool) (w : Fin T → Bool) (d : DecoderWire n) :
    (start n T).eval (Sum.elim x w) (.inr (.inl d)) = (decoder n).eval x d := by
  simp [start, initExpr, Expr.eval, parse, parse_word]

private theorem start_size_le (n T : ℕ) :
    (start n T).size ≤ (decoder n).size + Fintype.card (Slice n T T) * 2 := by
  have h := Frame.step_size_le (parse n T) (initExpr n T) 2 (by
    rintro (i | d | j)
    · exact Nat.le_succ _
    · exact Nat.le_succ _
    · dsimp only [initExpr]
      exact initialRegisterExpr_size_le _ _ j)
  simpa [start, parse] using h

def workHead (n T : ℕ) : Slice n T T :=
  .inr (.inr (.inr (true, windowCenter T, 2)))

def readSign (negative : Bool) (n T : ℕ) (_ : Unit) : Expr (Slice n T T) :=
  let accepted : Expr (Slice n T T) := .and (.input (.inr (.inl .valid))) (.input (.inr (.inr (.inl ⟨1, by omega⟩))))
  let minus : Expr (Slice n T T) := .input (workHead n T)
  .and accepted (if negative then minus else .not minus)

noncomputable def signFrame (negative : Bool) (n T : ℕ) : Frame (Inputs n T) Unit :=
  (simulate (start n T)).step (readSign negative n T)

private theorem signFrame_eval {n T : ℕ} (negative : Bool) (x : Fin n → Bool) (w : Fin T → Bool) :
    (signFrame negative n T).eval (Sum.elim x w) () =
      ((accept (start n T)).eval (Sum.elim x w) () &&
        ((simulate (start n T)).eval (Sum.elim x w) (workHead n T) == negative)) := by
  cases negative <;> cases h : (simulate (start n T)).eval (Sum.elim x w) (workHead n T) <;>
    simp [signFrame, readSign, accept, Expr.eval, h] <;> rfl

private theorem frame_eval_sign {n : ℕ} (negative : Bool) (x : Fin n → Bool)
    (w : Fin (n ^ 100) → Bool) :
    (signFrame negative n (n ^ 100)).eval (Sum.elim x w) () =
      decide (signedWitness x w = if negative then -1 else 1) := by
  let T := n ^ 100
  rw [signFrame_eval]
  cases hd : decode (List.ofFn x) with
  | none =>
    have hv : (start n T).eval (Sum.elim x w) (.inr (.inl .valid)) = false := by
      rw [start_decode, Bool.eq_false_iff]
      simp [decoder_eval_iff, hd]
    rw [accept_eval_invalid _ _ hv, Bool.false_and]
    cases negative <;> simp [signedWitness, hd]
  | some p =>
    have hp : p.extra ≤ n := by simpa using decoded_extra_le_length hd
    have decodeBits (q : DecoderWire n) : (decoder n).eval x q = true ↔ wireHolds p q := by
      simp [decoder_eval_iff, hd]
    have hv : (start n T).eval (Sum.elim x w) (.inr (.inl .valid)) = true := by
      rw [start_decode, decodeBits]; trivial
    have hs (i b k) : (start n T).eval (Sum.elim x w) (.inr (.inl (.slot i b k))) = true ↔
        wireHolds p (.slot i b k) := by rw [start_decode, decodeBits]
    have hr (j : WindowRegister n T) :
        (start n T).eval (Sum.elim x w) (.inr (.inr j)) = registerEncoding (windowInitial p T x) j := by
      rw [start, Frame.step_eval]
      dsimp only [initExpr]
      apply initialRegisterExpr_eval _ _ _ x p
      · intro i; simp [parse]
      · simp only [parse, Frame.withInput_eval_inr, Frame.subst_eval, parse_word]
        exact Bool.eq_iff_iff.mpr (by simpa [wireHolds] using decodeBits .empty)
    have hw (i : Fin T) : (start n T).eval (Sum.elim x w) (.inl (.inr i)) = w i := by
      simp [start, initExpr, Expr.eval, parse]
    let full := (List.ofFn w).foldl (choiceStep p) (initial p (List.ofFn x))
    let win := windowRun p (windowInitial p T x) (List.ofFn w)
    have agrees : WindowAgrees 0 win full := windowRun_agrees p (List.ofFn w) (by simp [T])
      _ _ (windowInitial_agrees p T _ x)
    have headEq : win.secondTape (windowCenter T) = full.secondTape.head := by
      simpa [windowOffset, windowCenter] using agrees.second (windowCenter T)
        (by simp [windowOffset, windowCenter]) (by simp [windowOffset, windowCenter])
    have headBit : (simulate (start n T)).eval (Sum.elim x w) (workHead n T) =
        decide (full.secondTape.head = 2) := by
      rw [workHead, simulate_eval_register _ _ p hp _ w hs hr hw]
      change decide (win.secondTape (windowCenter T) = 2) = _
      rw [headEq]
    rw [accept_eval_valid _ _ p hp _ w hv hs hr hw, headBit]
    change (decide (win.state.val = 1) && (decide (full.secondTape.head = 2) == negative)) = _
    rw [agrees.state]
    simp only [signedWitness, hd, haltOutput]
    change (decide (full.state.val = 1) && (decide (full.secondTape.head = 2) == negative)) =
      decide ((if full.state.val = 1 then if full.secondTape.head = 2 then -1 else 1 else 0 : ℤ) =
        if negative then -1 else 1)
    by_cases ha : full.state.val = 1 <;> by_cases hm : full.secondTape.head = 2 <;>
      cases negative <;> simp [ha, hm]

/-- Gate count of the compiled test for the indicated sign. -/
noncomputable def size (negative : Bool) (n : ℕ) := (signFrame negative n (n ^ 100)).circuitSize ()

/-- The compiled AND/NOT verifier tests for minus when `negative` is true, and plus otherwise. -/
noncomputable def circuit (negative : Bool) (n : ℕ) :
    BooleanTranscript.Circuit (Fin n ⊕ Fin (n ^ 100)) (size negative n) :=
  (signFrame negative n (n ^ 100)).circuit ()

/-- Evaluation of the Boolean gates agrees with the signed outcome on the full, unbounded tapes. -/
theorem circuit_eval {n : ℕ} (negative : Bool) (x : Fin n → Bool) (w : Fin (n ^ 100) → Bool) :
    (circuit negative n).eval (Sum.elim x w) = decide (signedWitness x w = if negative then -1 else 1) :=
  (Frame.circuit_eval ..).trans (frame_eval_sign negative x w)

private theorem size_mono {σ τ ρ : Type*} [Fintype σ] [Fintype τ] [Fintype ρ]
    (f : Frame σ τ) (e : ρ → Expr τ) : f.size ≤ (f.step e).size := by
  unfold Frame.size Frame.step
  rw [step_gate_count_sum]
  exact Nat.le_add_right _ _

private theorem frame_size_le (negative : Bool) (n T : ℕ) :
    (signFrame negative n T).size ≤ (decoder n).size + Fintype.card (Slice n T T) * 2 +
      T * (Fintype.card (Slice n T T) * (1000000 * (n + 2) ^ 2)) + 9 := by
  have ha := accept_size_le (start n T)
  have hm : (simulate (start n T)).size ≤ (accept (start n T)).size := size_mono ..
  have hr := Frame.step_size_le (simulate (start n T)) (readSign negative n T) 6 (fun _ => by
    cases negative <;> simp [readSign, Expr.size])
  simp only [Fintype.card_unit, Nat.one_mul] at hr
  have hi := start_size_le n T
  unfold signFrame
  omega

/-- Both signs have polynomially bounded verifier size, including all decoding and simulation gates. -/
theorem size_polynomiallyBounded (negative : Bool) : PolynomiallyBounded (size negative) := by
  let t (n : ℕ) := n ^ 100
  have ht : PolynomiallyBounded t := PolynomiallyBounded.id.pow _
  have h₂ := PolynomiallyBounded.id.add (.const 2)
  have hcard : PolynomiallyBounded (fun n => Fintype.card (Slice n (t n) (t n))) := by
    simp only [card_slice]
    have table := (PolynomiallyBounded.const 2).add
      (((((PolynomiallyBounded.const 9).mul .id).mul (.const 2)).mul h₂).mul (.const 81))
    have cells := ((PolynomiallyBounded.const 2).mul ht).add (.const 1)
    have tapes := (PolynomiallyBounded.const 2).mul (cells.mul (.const 3))
    exact (PolynomiallyBounded.id.add ht).add (table.add (h₂.add tapes))
  have hdecode := (PolynomiallyBounded.const 6000000000).mul (PolynomiallyBounded.succ.pow 9)
  have hstep := (PolynomiallyBounded.const 1000000).mul (h₂.pow 2)
  have hf : PolynomiallyBounded (fun n => (signFrame negative n (t n)).size) :=
    ((((hdecode.of_le decoder_size_le).add (hcard.mul (.const 2))).add
      (ht.mul (hcard.mul hstep))).add (.const 9)).of_le (fun n => frame_size_le negative n (t n))
  exact ((PolynomiallyBounded.const 4).mul hf).of_le fun n => (signFrame negative n (t n)).circuitSize_le ()

end SignedVerifier

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0288
section


-- SOURCE OAI.Computability.BorderVNP.CrossingRankFrame
section
/-!
# A polynomial-size Boolean verifier for the occupation-state code

A layer for the next occupied mode updates the rank and validity at every residual
budget. The precomputed selectedValue-or-exclude counts are circuit constants. The circuit
returns the full binary rank as well as the validity bit needed when intermediate
states are guessed instead of decoded.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.StateIndex

open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)
open Lemmata.FockCircuits (doubledEnergy)

/-- One input bit per available mode. -/
def occupancy {E : ℕ} (x : Fin E → Bool) : Finset ℕ :=
  (Finset.univ.filter (fun i : Fin E => x i)).map Fin.valEmbedding

private def inputBit {E : ℕ} (x : Fin E → Bool) (i : ℕ) : Bool :=
  if hi : i < E then x ⟨i,hi⟩ else false

private def prefixMask {E : ℕ} (x : Fin E → Bool) (t : ℕ) : Finset ℕ :=
  (Finset.range t).filter (fun i => inputBit x i)

private theorem prefix_succ {E : ℕ} (x : Fin E → Bool) (t : ℕ) :
    prefixMask x (t+1) = if inputBit x t then insert t (prefixMask x t) else prefixMask x t := by
  simp [prefixMask, Finset.range_add_one, Finset.filter_insert]

private theorem pivot_not_mem {E : ℕ} (x : Fin E → Bool) (t : ℕ) : t ∉ prefixMask x t := by
  simp [prefixMask]

private theorem prefix_full {E : ℕ} (x : Fin E → Bool) : prefixMask x E = occupancy x := by
  ext j
  simp only [prefixMask, occupancy, Finset.mem_filter, Finset.mem_range, Finset.mem_map, Finset.mem_univ,
    true_and, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨hj, hx⟩
    exact ⟨⟨j,hj⟩, by simpa [inputBit, hj] using hx, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.isLt, by simpa [inputBit] using hi⟩

abbrev Wires (E : ℕ) := Fin E ⊕ Fin (2*E+1) × Option (Fin (E+1))

def initialExpr (E : ℕ) : Wires E → Expr (Fin E)
  | .inl i => .input i
  | .inr (_, none) => .const true
  | .inr (_, some _) => .const false

def targetBudget {E : ℕ} (t : ℕ) (b : Fin (2*E+1)) : Fin (2*E+1) :=
  ⟨b.val - (2*t+1), (Nat.sub_le ..).trans_lt b.isLt⟩

def readBit {E : ℕ} (b : Fin (2*E+1)) (j : ℕ) : Expr (Wires E) :=
  if hj : j < E+1 then .input (.inr (b,some ⟨j,hj⟩)) else .const false

def layer (E t : ℕ) : Wires E → Expr (Wires E)
  | .inl i => .input (.inl i)
  | .inr (b,j) => if ht : t < E then
      let chosen := Expr.input (.inl ⟨t,ht⟩)
      let selectedValue := match j with
        | none => if 2*t+1 ≤ b.val then .input (.inr (targetBudget t b, none)) else .const false
        | some bit => addConstBit (readBit (targetBudget t b)) (count t b.val) bit.val
      Expr.mux chosen selectedValue (.input (.inr (b,j)))
    else .input (.inr (b,j))

noncomputable def scan (E t : ℕ) : Frame (Fin E) (Wires E) :=
  ((Frame.initial id).step (initialExpr E)).steps (layer E) t

private theorem scan_eval {E : ℕ} (x : Fin E → Bool) (t : ℕ) (ht : t ≤ E) :
    (∀ i, (scan E t).eval x (.inl i) = x i) ∧
      (∀ b, (scan E t).eval x (.inr (b,none)) = decide (doubledEnergy (prefixMask x t) ≤ b.val)) ∧
      ∀ b j, (scan E t).eval x (.inr (b,some j)) = (rank t b.val (prefixMask x t)).testBit j.val := by
  induction t with
  | zero => simp [scan, initialExpr, prefixMask, doubledEnergy, rank, Expr.eval]
  | succ t ih =>
    have hlt : t < E := by omega
    obtain ⟨hinput, hvalid, hbits⟩ := ih hlt.le
    have hstep : scan E (t+1) = (scan E t).step (layer E t) := rfl
    refine ⟨fun i => by simp [hstep, layer, Expr.eval, hinput], ?_, ?_⟩
    · intro b
      rw [hstep, Frame.step_eval, layer, dite_eq_left hlt, Expr.eval_mux, Expr.eval, hinput, prefix_succ]
      have absent := pivot_not_mem x t
      cases hx : x ⟨t,hlt⟩
      · simpa [inputBit, hlt, hx, Expr.eval] using hvalid b
      · simp only [inputBit, hlt, dite_eq_left, hx, ↓reduceIte]
        rw [show doubledEnergy (insert t (prefixMask x t)) = 2*t+1 + doubledEnergy (prefixMask x t) by
          simp [doubledEnergy, Finset.sum_insert absent]]
        by_cases hb : 2*t+1 ≤ b.val
        · simp only [hb, ite_true, Expr.eval, hvalid, targetBudget]
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq]
          omega
        · simp [hb, Expr.eval]
          omega
    · intro b j
      rw [hstep, Frame.step_eval, layer, dite_eq_left hlt, Expr.eval_mux, Expr.eval, hinput, prefix_succ]
      have absent := pivot_not_mem x t
      cases hx : x ⟨t,hlt⟩
      · simpa [inputBit, hlt, hx, rank, absent, Expr.eval] using hbits b j
      · simp only [inputBit, hlt, dite_eq_left, hx, ↓reduceIte, rank, Finset.mem_insert_self,
          Finset.erase_insert absent]
        apply addConstBit_eval
        intro i hij
        have hi : i < E+1 := hij.trans_lt j.isLt
        simpa [readBit, hi, Expr.eval, targetBudget] using hbits (targetBudget t b) ⟨i,hi⟩

/-- The rank bits are little-endian. The additional high bit also tests as zero for every
admissible state since there are at most `2^E` possible masks. -/
noncomputable def rankFrame (E : ℕ) : Frame (Fin E) (Fin (E+1)) :=
  (scan E E).select (fun j => .inr (Fin.last (2*E), some j))

/-- The validity bit detects the energy constraint on guessed occupation masks. -/
noncomputable def validFrame (E : ℕ) : Frame (Fin E) Unit :=
  (scan E E).select (fun _ => .inr (Fin.last (2*E), none))

/-- Every binary rank bit agrees with the canonical indexing from the state table. -/
theorem rankFrame_eval (E : ℕ) (x : Fin E → Bool) (j : Fin (E+1)) :
    (rankFrame E).eval x j = (rank E (2*E) (occupancy x)).testBit j.val := by
  simpa [rankFrame, prefix_full] using (scan_eval x E le_rfl).2.2 (Fin.last (2*E)) j

/-- A guessed mask is accepted exactly when its doubled energy fits the cutoff. -/
theorem validFrame_eval (E : ℕ) (x : Fin E → Bool) :
    (validFrame E).eval x () = decide (doubledEnergy (occupancy x) ≤ 2*E) := by
  simpa [validFrame, prefix_full] using (scan_eval x E le_rfl).2.1 (Fin.last (2*E))

private theorem layer_size (E t : ℕ) (i : Wires E) : (layer E t i).size ≤ 4*E+17 := by
  rcases i with i | ⟨b, _ | j⟩
  · simp [layer, Expr.size]
  · by_cases ht : t < E <;> by_cases hb : 2*t+1 ≤ b.val <;> simp [layer, ht, hb, Expr.mux, Expr.size]
  · by_cases ht : t < E
    · have h := addConstBit_size (readBit (targetBudget t b)) (count t b.val) j.val
          (fun i => by by_cases hi : i < E+1 <;> simp [readBit, hi, Expr.size])
      simp [layer, ht, Expr.mux, Expr.size]
      omega
    · simp [layer, ht, Expr.size]

private theorem scan_size (E : ℕ) :
    (scan E E).size ≤ (E+(2*E+1)*(E+2)) * (1+E*(4*E+17)) := by
  let L := Fintype.card (Wires E)
  have hL : L = E+(2*E+1)*(E+2) := by simp [L, Nat.add_assoc]
  have hi := Frame.step_size_le (Frame.initial (id : Fin E → Fin E)) (initialExpr E) 1
    (fun i => by rcases i with i | ⟨_, _ | _⟩ <;> simp [initialExpr, Expr.size])
  have h := Frame.steps_size_le ((Frame.initial id).step (initialExpr E)) (layer E) E (4*E+17)
    (fun t _ i => layer_size E t i)
  simp only [Frame.initial_size, zero_add, Nat.mul_one] at hi
  change (scan E E).size ≤ _ at h
  calc
    _ ≤ L + E * (L * (4*E+17)) := h.trans (Nat.add_le_add_right hi _)
    _ = _ := by rw [hL]; ring

/-- The rank circuit is polynomial in the largest mode. Its gate bound includes every
residual budget and all of the adder bits, without a table indexed by occupation masks. -/
theorem rankFrame_size (E : ℕ) :
    (rankFrame E).size ≤ (E+(2*E+1)*(E+2)) * (1+E*(4*E+17)) :=
  scan_size E

/-- The validity circuit is a selection from the same bounded gate array. -/
theorem validFrame_size (E : ℕ) :
    (validFrame E).size ≤ (E+(2*E+1)*(E+2)) * (1+E*(4*E+17)) :=
  scan_size E

end Crossing.StateIndex

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingRankMasks
section
/-!
# Unique Boolean encodings of admissible intermediate states

Guessing the occupation bits and checking the energy introduces exactly one witness
per state. The rank outputs of the same circuit use the numbering of the fused cut,
so checking the final rank fixes that state without an additional multiplicity.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.StateIndex

open Lemmata.FockCircuits Lemmata.FockCircuits.Families

/-- Membership in the selected subset is precisely the bit at the corresponding mode. -/
theorem mem_occupancy {E : ℕ} (x : Fin E → Bool) (i : Fin E) :
    i.val ∈ occupancy x ↔ x i = true := by
  simp [occupancy, Finset.mem_map, ← Fin.ext_iff]

theorem occupancy_indicator {E : ℕ} (S : EnergyState E) :
    occupancy (fun i : Fin E => decide (i.val ∈ S.val)) = S.val := by
  ext j
  by_cases hj : j < E
  · simpa only [decide_eq_true_eq] using
      mem_occupancy (fun i : Fin E => decide (i.val ∈ S.val)) ⟨j,hj⟩
  · have hs := Finset.mem_powerset.mp
        (CrossingCircuit.cutoffEmbedding (E := E) le_rfl S).property
    have hout : j ∉ S.val := fun hin => hj (Finset.mem_range.mp (hs hin))
    simp [occupancy, Finset.mem_map, hout]
    intro i _ hi
    exact hj (hi ▸ i.isLt)

/-- Masks surviving the Boolean verifier. -/
abbrev ValidMask (E : ℕ) := {x : Fin E → Bool // (validFrame E).eval x () = true}

/-- A checked occupation mask and an admissible state are interchangeable, including
at energy zero. No unused or noncanonical mask represents a second copy of a state. -/
noncomputable def validMaskEquiv (E : ℕ) : ValidMask E ≃ EnergyState E where
  toFun x := ⟨occupancy x.val, mem_fullCutoff.mpr
    (by simpa only [validFrame_eval, decide_eq_true_eq] using x.property)⟩
  invFun S := ⟨fun i => decide (i.val ∈ S.val), by
    rw [validFrame_eval, decide_eq_true_eq]
    rw [occupancy_indicator]; exact mem_fullCutoff.mp S.property⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    simp [mem_occupancy]
  right_inv S := Subtype.ext (occupancy_indicator S)

/-- Rank bits of every surviving guess use the canonical occupation-state ordinal. -/
theorem rankFrame_validMask (E : ℕ) (x : ValidMask E) (j : Fin (E+1)) :
    (rankFrame E).eval x.val j = (energyStateEquiv E (validMaskEquiv E x)).val.testBit j.val :=
  rankFrame_eval E x.val j

end Crossing.StateIndex

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingFusionPolynomial
section
/-!
# Expanding a fused side polynomial by its signed local paths

The terminal words, mode labels and intermediate occupation masks may all
be guessed. The monomial selects their terminal words and the bridge word
determined by the modes and the final rank. This form avoids guessing any
unconstrained auxiliary bits on the bridge.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open VPVNP.Crossing MvPolynomial

variable {m d p : ℕ}

/-- The external tensor entries with terminal and bridge groups in a single index set. -/
noncomputable def binarySideTensor (R : Type*) [CommRing R] (w : WireStates (leastEnergy m) (2^m))
    (addr : CutBit d (2*leastEnergy m) (stateCountAt (d*leastEnergy m)) ↪ Fin p × Fin m)
    (left : Bool) (b : Fin d → Bool) (a : (Fin d ⊕ Fin p) → Fin (2^m)) : R :=
  (binarySide w addr left b (a ∘ Sum.inl) (a ∘ Sum.inr) : R)

/-- Each terminal or bridge word chooses one variable in its own group. -/
noncomputable def sideMonomial (R : Type*) [CommRing R] (x : Fin d → Fin (2^m))
    (u : Fin p → Fin (2^m)) : MvPolynomial ((Fin d ⊕ Fin p) × Fin (2^m)) R :=
  (∏ i, X (Sum.inl i,x i)) * ∏ i, X (Sum.inr i,u i)

private theorem sum_extend_coeff {I J R : Type*} [Fintype I] [Fintype J] [CommRing R]
    (e : I ↪ J) (a : I → ℤ) (g : J → R) :
    (∑ j, ((Function.extend e a (fun _ => 0) j : ℤ) : R) * g j) =
      ∑ i, (a i : R) * g (e i) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)),
    Finset.sum_image e.injective.injOn]
  · simp only [e.injective.extend_apply]
  · intro j _ hj
    have h : ¬ ∃ i, e i = j := by simpa using hj
    simp only [Function.extend_apply' _ _ _ h, Int.cast_zero, zero_mul]

/-- Product of signed local entries for one complete assignment of all the
state cuts, including the state whose rank is transmitted. -/
noncomputable def chainWeight (w : WireStates (leastEnergy m) (2^m)) (left : Bool)
    (b : Fin d → Bool) (x : Fin d → Fin (2^m)) (j : Fin d → Fin (2*leastEnergy m))
    (z : (i : Fin (d+1)) → Fin (stateCountAt (i.val * leastEnergy m))) : ℤ :=
  ∏ i : Fin d, sideFactor (numberedStep w rankedStates i.val) left
    (b i.rev) (x i.rev) (j i.rev) (z i.castSucc) (z i.succ)

/-- The fused side polynomial is exactly the sum of signed path weights times
the monomials emitted by those paths. Occupation states remain shared between
adjacent factors. The transmitted state is the last one. -/
theorem binarySide_polynomial (R : Type*) [CommRing R] (w : WireStates (leastEnergy m) (2^m))
    (addr : CutBit d (2*leastEnergy m) (stateCountAt (d*leastEnergy m)) ↪ Fin p × Fin m)
    (left : Bool) (b : Fin d → Bool) :
    sidePolynomial (binarySideTensor R w addr left b) =
    ∑ x : Fin d → Fin (2^m), ∑ j : Fin d → Fin (2*leastEnergy m),
      ∑ z : (i : Fin (d+1)) → Fin (stateCountAt (i.val * leastEnergy m)),
        (chainWeight w left b x j z : MvPolynomial _ R) *
          sideMonomial R x (binaryBridge addr (j,z (Fin.last d))) := by
  classical
  rw [sidePolynomial]
  let term (a : (Fin d ⊕ Fin p) → Fin (2^m)) : MvPolynomial _ R :=
    C (binarySideTensor R w addr left b a) * ∏ i, X (i, a i)
  let A := Fin d ⊕ Fin p → Fin (2^m)
  have allInputs : @Finset.univ A (@Pi.instFintype _ _ (fun a b => Classical.propDecidable (a=b))
      (instFintypeSum _ _) (fun _ => Fin.fintype _)) = (Finset.univ : Finset A) := by
    ext a
    simp
  rw [allInputs]
  change ∑ a, term a = _
  rw [← (Equiv.sumArrowEquivProdArrow (Fin d) (Fin p) (Fin (2^m))).symm.sum_comp term,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  let e := Function.Embedding.mk _ (binaryBridge_injective addr)
  have hsum : (∑ u : Fin p → Fin (2^m),
      (binarySide w addr left b x u : MvPolynomial _ R) * sideMonomial R x u) =
      ∑ v, (fusedSide (numberedStep w rankedStates) left d b x v.1 v.2 : MvPolynomial _ R) *
        sideMonomial R x (binaryBridge addr v) :=
    sum_extend_coeff e _ _
  simp only [term, Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_symm_mk, binarySideTensor,
    Function.comp_def, Sum.elim_inl, Sum.elim_inr, Fintype.prod_sum_type, map_intCast]
  rw [show (∑ u : Fin p → Fin (2^m), (binarySide w addr left b x u : MvPolynomial _ R) *
    ((∏ i, X (Sum.inl i, x i)) * ∏ i, X (Sum.inr i,u i))) = _ from hsum,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [← (Fin.snocEquiv (fun i : Fin (d+1) => Fin (stateCountAt (i.val * leastEnergy m)))).sum_comp,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  rw [fusedSide_paths, Int.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  simp only [chainWeight, Fin.snocEquiv, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last]

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingFusionWitnesses
section
/-!
# Product of the local signed crossing verifiers

A global witness contains one path for each crossing. Adjacent verifiers
read the same occupation mask. Their signed weights multiply, and the sum
over their private choices gives the product of the local table entries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.FusionStage

open VPVNP.Crossing MvPolynomial

/-- Local verifier for each factor in the orientation and side in question. -/
abbrev Checkers {m d : ℕ} (w : WireStates (leastEnergy m) (2^m)) (left : Bool)
    (b : Fin d → Bool) := ∀ i : Fin d, Checker w (i.val * leastEnergy m) (!(b i.rev))
      (if b i.rev then left else !left)

/-- The ordinal of a checked occupancy mask under the include-or-exclude ranking. -/
noncomputable def maskIndex (E : ℕ) : StateIndex.ValidMask E ≃ Fin (stateCountAt E) :=
  (StateIndex.validMaskEquiv E).trans (StateIndex.energyStateEquiv E)

variable {m d p : ℕ} {w : WireStates (leastEnergy m) (2^m)} {left : Bool} {b : Fin d → Bool}

/-- One occupation mask at each energy boundary, including the last state on the cut. -/
abbrev States (d H : ℕ) := (i : Fin (d+1)) → StateIndex.ValidMask (i.val * H)

/-- All private local guesses, kept in separate bit blocks. -/
abbrev LocalGuesses (f : Checkers w left b) := (i : Fin d) → Fin (f i).guesses → Bool

/-- Query bits for a single stage of the chain. -/
noncomputable def stageQuery (i : Fin d) (x : Fin d → Fin (2^m)) (j : Fin d → Fin (2*leastEnergy m))
    (v : States d (leastEnergy m)) : Query (2^m) (leastEnergy m) (i.val * leastEnergy m) → Bool :=
  queryBits (x i.rev) (j i.rev) (StateIndex.validMaskEquiv _ (v i.castSucc))
    (nextState rankedStates i.val (leastEnergy m) (maskIndex _ (v i.succ)))

/-- Signed Boolean outputs of one local path, with shared occupancy inputs. -/
noncomputable def stageFlags (f : Checkers w left b) (x : Fin d → Fin (2^m))
    (j : Fin d → Fin (2*leastEnergy m)) (v : States d (leastEnergy m))
    (a : LocalGuesses f) (i : Fin d) : Bool → Bool :=
  (f i).frame.eval (Sum.elim (stageQuery i x j v) (a i))

/-- The signed value of the whole witness is the product of the local signed values. -/
noncomputable def pathSign (f : Checkers w left b) (x : Fin d → Fin (2^m))
    (j : Fin d → Fin (2*leastEnergy m)) (v : States d (leastEnergy m)) (a : LocalGuesses f) : ℤ :=
  ∏ i, signValue (stageFlags f x j v a i)

private theorem sum_paths (f : Checkers w left b) (x : Fin d → Fin (2^m))
    (j : Fin d → Fin (2*leastEnergy m)) (v : States d (leastEnergy m)) :
    ∑ a : LocalGuesses f, pathSign f x j v a =
      chainWeight w left b x j (fun i => maskIndex _ (v i)) := by
  rw [chainWeight]
  simp only [pathSign, stageFlags]
  rw [← Fintype.prod_sum (fun (i : Fin d) (a : Fin (f i).guesses → Bool) =>
    signValue ((f i).frame.eval (Sum.elim (stageQuery i x j v) a)))]
  apply Finset.prod_congr rfl
  intro i _
  rw [sideFactor_numbered]
  simp only [stageQuery, Checker.correct, rankedStates, maskIndex,
    Fin.val_castSucc, Fin.val_succ, Equiv.trans_apply, Equiv.symm_apply_apply]

/-- The fused side polynomial is the weighted sum of the explicitly indexed
terminal words, mode labels, admissible masks and local Boolean witnesses. -/
theorem polynomial_signed_paths (R : Type*) [CommRing R] (f : Checkers w left b)
    (addr : CutBit d (2*leastEnergy m) (stateCountAt (d*leastEnergy m)) ↪ Fin p × Fin m) :
    sidePolynomial (binarySideTensor R w addr left b) =
    ∑ x : Fin d → Fin (2^m), ∑ j : Fin d → Fin (2*leastEnergy m),
      ∑ v : States d (leastEnergy m), ∑ a : LocalGuesses f,
        (pathSign f x j v a : MvPolynomial _ R) *
          sideMonomial R x (binaryBridge addr (j,maskIndex _ (v (Fin.last d)))) := by
  rw [binarySide_polynomial]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro j _
  let e := Equiv.piCongrRight (fun i : Fin (d+1) => maskIndex (i.val * leastEnergy m))
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro v _
  rw [← Finset.sum_mul, ← Int.cast_sum, sum_paths]
  rfl

end Crossing.FusionStage

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingFusionVerifierInput
section
/-!
# Bit blocks of the full side verifier

There is a block for each terminal word, padded mode code, occupation mask
and private path. The good assignments have a unique encoding. Rejecting
other mode codes or invalid occupation masks therefore preserves the
multiplicity of the full signed path sum.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.FusionStage

open VPVNP

variable {m d : ℕ} {w : WireStates (leastEnergy m) (2^m)} {left : Bool} {b : Fin d → Bool}

/-- Coordinates of the bit assignment passed to all of the circuit blocks. -/
abbrev Raw (f : Checkers w left b) :=
  (Fin d × Fin m) ⊕ (Fin d × Fin (Nat.clog 2 (2*leastEnergy m))) ⊕
    (Σ i : Fin (d+1), Fin (i.val * leastEnergy m)) ⊕ (Σ i : Fin d, Fin (f i).guesses)

/-- All typed inputs and witnesses of the signed path sum. -/
abbrev Data (f : Checkers w left b) := (Fin d → Fin (2^m)) ×
  (Fin d → Fin (2*leastEnergy m)) × States d (leastEnergy m) × LocalGuesses f

/-- Terminal words, padded mode words, occupation masks and private witnesses written into the shared input. -/
noncomputable def encode (f : Checkers w left b) (g : Data f) : Raw f → Bool :=
  Sum.elim (fun t => RAMSerialization.wordBits m (g.1 t.1) t.2)
    (Sum.elim (fun t => RAMSerialization.wordBits _ ((g.2.1 t.1).castLE (Nat.le_pow_clog Nat.one_lt_two _)) t.2)
      (Sum.elim (fun t => (g.2.2.1 t.1).val t.2) (fun t => g.2.2.2 t.1 t.2)))

/-- Read the terminal words from a supplied bit assignment. -/
noncomputable def readTerm (f : Checkers w left b) (r : Raw f → Bool) (i : Fin d) : Fin (2^m) :=
  (RAMSerialization.wordBits m).symm (fun k => r (.inl (i,k)))

/-- Read the padded mode code. The range test enforces the published mode bound. -/
noncomputable def readMode (f : Checkers w left b) (r : Raw f → Bool) (i : Fin d) :
    Fin (2 ^ Nat.clog 2 (2*leastEnergy m)) :=
  (RAMSerialization.wordBits _).symm (fun k => r (.inr (.inl (i,k))))

/-- The state mask at one boundary of the chain. -/
def readState (f : Checkers w left b) (r : Raw f → Bool) (i : Fin (d+1)) (k : Fin (i.val * leastEnergy m)) :
    Bool := r (.inr (.inr (.inl ⟨i,k⟩)))

/-- Private path bits of one stage. -/
def readPath (f : Checkers w left b) (r : Raw f → Bool) (i : Fin d) (k : Fin (f i).guesses) :
    Bool := r (.inr (.inr (.inr ⟨i,k⟩)))

@[simp] theorem readTerm_encode (f : Checkers w left b) (g : Data f) (i : Fin d) :
    readTerm f (encode f g) i = g.1 i := by simp [readTerm, encode]

@[simp] theorem readMode_encode (f : Checkers w left b) (g : Data f) (i : Fin d) :
    readMode f (encode f g) i = (g.2.1 i).castLE (Nat.le_pow_clog Nat.one_lt_two _) := by
  simp [readMode, encode]

@[simp] theorem readState_encode (f : Checkers w left b) (g : Data f) (i : Fin (d+1)) :
    readState f (encode f g) i = (g.2.2.1 i).val := rfl

@[simp] theorem readPath_encode (f : Checkers w left b) (g : Data f) (i : Fin d) :
    readPath f (encode f g) i = g.2.2.2 i := rfl

/-- No two assignments of the typed tensor path give the same bit pattern. -/
theorem encode_injective (f : Checkers w left b) : Function.Injective (encode f) := by
  intro g g' h
  apply Prod.ext
  · funext i
    simpa using congrArg (fun r => readTerm f r i) h
  apply Prod.ext
  · funext i
    apply Fin.ext
    simpa using congrArg (fun r => (readMode f r i).val) h
  apply Prod.ext
  · funext i
    apply Subtype.ext
    simpa using congrArg (fun r => readState f r i) h
  · funext i
    simpa using congrArg (fun r => readPath f r i) h

/-- Legal raw assignments use valid modes and satisfy every local energy cutoff. -/
def legal (f : Checkers w left b) (r : Raw f → Bool) : Prop :=
  (∀ i, (readMode f r i).val < 2*leastEnergy m) ∧
    ∀ i, (StateIndex.validFrame (i.val * leastEnergy m)).eval (readState f r i) () = true

/-- Testing mode ranges and energies gives precisely the image of the typed encoding. -/
theorem legal_iff (f : Checkers w left b) (r : Raw f → Bool) :
    legal f r ↔ r ∈ Set.range (encode f) := by
  constructor
  · rintro ⟨hm, hs⟩
    let g : Data f := ⟨readTerm f r, fun i => ⟨(readMode f r i).val, hm i⟩,
      fun i => ⟨readState f r i, hs i⟩, readPath f r⟩
    refine ⟨g, ?_⟩
    funext t
    rcases t with ⟨i,k⟩ | ⟨i,k⟩ | ⟨i,k⟩ | ⟨i,k⟩
    · simp [g, encode, readTerm]
    · have e : ((g.2.1 i).castLE (Nat.le_pow_clog Nat.one_lt_two _)) = readMode f r i := Fin.ext rfl
      simp [encode, e, readMode]
    · rfl
    · rfl
  · rintro ⟨g,rfl⟩
    exact ⟨fun i => by simp,
      fun i => by simpa using (g.2.2.1 i).property⟩

private theorem next_occupancy_cast {E E' : ℕ} (h : E = E') (v : StateIndex.ValidMask E) :
    (rankedStates E' (Fin.cast (congrArg stateCountAt h) (maskIndex E v))).val =
      StateIndex.occupancy v.val := by
  cases h
  simp [rankedStates, maskIndex, StateIndex.validMaskEquiv]

/-- Canonical input bits read by the mode verifier at its lower-energy boundary. -/
theorem stageQuery_old (i : Fin d) (x : Fin d → Fin (2^m)) (j : Fin d → Fin (2*leastEnergy m))
    (v : States d (leastEnergy m)) (k : Fin (i.val*leastEnergy m)) :
    stageQuery i x j v (.inr (.inr (.inl k))) = (v i.castSucc).val k := by
  apply Bool.eq_iff_iff.mpr
  exact decide_eq_true_iff.trans (StateIndex.mem_occupancy _ _)

/-- Canonical input bits read by the mode verifier at the shared upper-energy boundary. -/
theorem stageQuery_next (i : Fin d) (x : Fin d → Fin (2^m)) (j : Fin d → Fin (2*leastEnergy m))
    (v : States d (leastEnergy m)) (k : Fin (i.val*leastEnergy m + leastEnergy m)) :
    stageQuery i x j v (.inr (.inr (.inr k))) =
      (v i.succ).val (k.cast (Nat.succ_mul i.val (leastEnergy m)).symm) := by
  change decide (k.val ∈ (rankedStates _ (Fin.cast _ (maskIndex _ (v i.succ)))).val) = _
  refine (congrArg (fun S : Finset ℕ => decide (k.val ∈ S))
    (next_occupancy_cast (Nat.succ_mul i.val (leastEnergy m)) (v i.succ))).trans ?_
  apply Bool.eq_iff_iff.mpr
  exact decide_eq_true_iff.trans (StateIndex.mem_occupancy (v i.succ).val
    (k.cast (Nat.succ_mul i.val (leastEnergy m)).symm))

end Crossing.FusionStage

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingFusionFlags
section
/-!
# Physical output flags for a fused crossing side

A shared dynamic-programming circuit ranks the final occupation mask. Fixed wires place
these bits and the mode fields into the bridge blocks, filling unused positions with
zero. A binary equality test for each label gives the actual one-hot output used by the
weighted coefficient verifier. The additional validity flag rejects unused mode codes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.FusionFlags

open VPVNP
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

/-- Terminal bit fields, raw mode fields, and the final occupation mask. -/
abbrev EncodedInput (d m a E : ℕ) := (Fin d × Fin m) ⊕ (Fin d × Fin a) ⊕ Fin E

/-- A one-hot indicator for each port value and one check on all mode fields. -/
abbrev Output (d p m : ℕ) := ((Fin d ⊕ Fin p) × Fin (2^m)) ⊕ Unit

variable {d p m M E : ℕ}
local notation "Raw" => EncodedInput d m (Nat.clog 2 M) E
local notation "Ranked" => Raw ⊕ Fin (E+1)
local notation "Bus" => ((Fin d ⊕ Fin p) × Fin m) ⊕ (Fin d × Fin (Nat.clog 2 M))

/-- Physical bit representation of a legal terminal/mode tuple and final mask. -/
def encoded (x : Fin d → Fin (2^m)) (j : Fin d → Fin M) (v : StateIndex.ValidMask E) : Raw → Bool :=
  Sum.elim (fun ib => (x ib.1).val.testBit ib.2.val)
    (Sum.elim (fun ib => (j ib.1).val.testBit ib.2.val) v.val)

theorem rankWidth (E : ℕ) : Nat.clog 2 (stateCountAt E) ≤ E+1 := by
  apply (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr
  rw [stateCountAt, ← StateIndex.count_eq_cutoff]
  exact (StateIndex.count_bound _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))

noncomputable def rankWires : Frame Raw Ranked :=
  ((StateIndex.rankFrame E).subst (Frame.initial (fun k => Sum.inr (Sum.inr k) : Fin E → Raw))).withInput

def fieldExpr (b : CutBit d M (stateCountAt E)) : Expr Ranked :=
  match b with
  | .inl ib => .input (.inl (.inr (.inl ib)))
  | .inr i => .input (.inr (i.castLE (rankWidth E)))

variable (addr : CutBit d M (stateCountAt E) ↪ Fin p × Fin m)

noncomputable def busExpr : Bus → Expr Ranked
  | .inl (.inl i, b) => .input (.inl (.inl (i,b)))
  | .inl (.inr i, b) => Function.extend addr fieldExpr (fun _ => .const false) (i,b)
  | .inr ib => .input (.inl (.inr (.inl ib)))

noncomputable def busFrame : Frame Raw Bus := rankWires.step (busExpr addr)

def outputExpr : Output d p m → Expr Bus
  | .inl (i,z) => OracleBinaryTarget.expr (fun b => .inl (i,b)) z.val
  | .inr _ => modeValidity (fun i b => .inr (i,b))

/-- The shared frame producing the physical labels for the output monomial. -/
noncomputable def frame : Frame Raw (Output d p m) := (busFrame addr).step outputExpr

private theorem field_eval (x : Fin d → Fin (2^m)) (j : Fin d → Fin M)
    (v : StateIndex.ValidMask E) (b : CutBit d M (stateCountAt E)) :
    (fieldExpr b).eval (rankWires.eval (encoded x j v)) =
      cutValueBit (j,FusionStage.maskIndex E v) b := by
  cases b with
  | inl ib => simp [fieldExpr, rankWires, Expr.eval, encoded, cutValueBit]
  | inr i =>
    have h : (Frame.initial (fun k => Sum.inr (Sum.inr k) : Fin E → Raw)).eval (encoded x j v) =
        v.val := by funext k; simp [encoded]
    simp only [fieldExpr, rankWires, Expr.eval, Frame.withInput_eval_inr, Frame.subst_eval, h,
      StateIndex.rankFrame_validMask, FusionStage.maskIndex, cutValueBit, Equiv.trans_apply, Fin.val_castLE]

private theorem bus_port (x : Fin d → Fin (2^m)) (j : Fin d → Fin M)
    (v : StateIndex.ValidMask E) (i : Fin d ⊕ Fin p) (b : Fin m) :
    (busFrame addr).eval (encoded x j v) (.inl (i,b)) =
      ((Sum.elim x (binaryBridge addr (j,FusionStage.maskIndex E v))) i).val.testBit b.val := by
  cases i with
  | inl i => simp [busFrame, busExpr, rankWires, Expr.eval, encoded]
  | inr i =>
    simp only [busFrame, Frame.step_eval, busExpr, Sum.elim_inr]
    by_cases h : (i,b) ∈ Set.range addr
    · obtain ⟨c,hc⟩ := h
      have hw := binaryBridge_bit addr (j,FusionStage.maskIndex E v) c
      rw [hc] at hw
      rw [← hc, addr.injective.extend_apply, field_eval, hw]
    · rw [Function.extend_apply' _ _ _ h, binaryBridge_unused _ _ _ h]
      rfl

/-- Each legal encoding lights precisely the selected terminal or bridge label. -/
theorem frame_flag (x : Fin d → Fin (2^m)) (j : Fin d → Fin M)
    (v : StateIndex.ValidMask E) (i : Fin d ⊕ Fin p) (z : Fin (2^m)) :
    (frame addr).eval (encoded x j v) (.inl (i,z)) =
      decide (Sum.elim x (binaryBridge addr (j,FusionStage.maskIndex E v)) i = z) := by
  rw [frame, Frame.step_eval, outputExpr]
  let u := Sum.elim x (binaryBridge addr (j,FusionStage.maskIndex E v)) i
  simpa only [Fin.ext_iff] using OracleBinaryTarget.expr_eval (fun b => Sum.inl (i,b)) z.val u.val
    u.isLt ((busFrame addr).eval (encoded x j v)) (bus_port addr x j v i)

/-- The validity output reads the original physical mode fields even on arbitrary masks. -/
theorem frame_modeValid (u : Raw → Bool) :
    (frame addr).eval u (.inr ()) = true ↔
      ∀ i : Fin d, (decoded (fun b => u (.inr (.inl (i,b))))).val < M := by
  rw [frame, Frame.step_eval, outputExpr, modeValidity_eval]
  simp [busFrame, busExpr, rankWires, Function.comp_def, Expr.eval]

/-- Every canonical mode tuple passes the validity output. -/
theorem frame_valid_encoded (x : Fin d → Fin (2^m)) (j : Fin d → Fin M)
    (v : StateIndex.ValidMask E) : (frame addr).eval (encoded x j v) (.inr ()) = true := by
  apply (frame_modeValid addr _).mpr
  intro i
  let y : Fin (2 ^ Nat.clog 2 M) := ⟨(j i).val, (j i).isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two M)⟩
  have he : (fun b : Fin (Nat.clog 2 M) => (j i).val.testBit b.val) = RAMSerialization.wordBits _ y :=
    funext (fun b => LiveHeader.testBit_wordBits y b)
  change (decoded (fun b : Fin (Nat.clog 2 M) => (j i).val.testBit b.val)).val < M
  rw [he, decoded, Equiv.symm_apply_apply]
  exact (j i).isLt

/-- Explicit polynomial gate bound, including the shared state-ranking circuit, the physical
bit wiring, all one-hot equality tests, and the rejection of unused mode codes. -/
theorem frame_size :
    (frame addr).size ≤ (E+(2*E+1)*(E+2)) * (1+E*(4*E+17)) +
      ((d+p)*m + d*Nat.clog 2 M) +
      ((d+p)*2^m+1) * (m*3+2 + d*(M*(Nat.clog 2 M*3+3)+3)+2) := by
  have hwire (i : Bus) : (busExpr addr i).size ≤ 1 := by
    rcases i with ⟨i|i,b⟩ | ib
    · rfl
    · by_cases he : (i,b) ∈ Set.range addr
      · obtain ⟨c,hc⟩ := he
        simp only [busExpr, ← hc, addr.injective.extend_apply]
        cases c <;> rfl
      · simp only [busExpr, Function.extend_apply' _ _ _ he, Expr.size, le_rfl]
    · rfl
  have hbus := Frame.step_size_le rankWires (busExpr addr) 1 hwire
  have hr := StateIndex.rankFrame_size E
  have hsize (i : Output d p m) : (outputExpr (M := M) i).size ≤
      m*3+2 + d*(M*(Nat.clog 2 M*3+3)+3)+2 := by
    rcases i with ⟨i,z⟩ | ⟨⟩
    · exact (OracleBinaryTarget.expr_size_le _ _).trans (by omega)
    · exact (modeValidity_size _).trans (by omega)
  have hout := Frame.step_size_le (busFrame addr) outputExpr _ hsize
  simp only [rankWires, Frame.withInput_size, Frame.subst_size, Frame.initial_size, zero_add,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, mul_one] at hbus
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit] at hout
  exact hout.trans (Nat.add_le_add_right (hbus.trans (Nat.add_le_add_right hr _)) _)

end Crossing.FusionFlags

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingCoefficientFrame
section
/-!
# Boolean circuits for the scalar part of the crossing modes

The mode, the two endpoint energies and the source grade have polynomially many possible
values. One lookup enforces the energy shift and supplies the integer mark coefficient
or the bare orientation sign. The exterior-state paths are supplied by the word circuits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Signed.CoefficientFrame

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
open VPVNP.VerifierNetwork (Frame)
open VPVNP.JointScalar (parallel parallel_eval parallel_size)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open scoped BigOperators

/-- Integer contributed by positive and negative Boolean outputs. -/
def value (o : Bool → Bool) : ℤ := (o false).toNat - ((o true).toNat : ℤ)

/-- Multiply signed Boolean outputs by combining the like and unlike sign pairs. -/
noncomputable def times {X : Type*} [Fintype X] (f g : Frame X Bool) : Frame X Bool :=
  (parallel f g).step fun neg => .or (.and (.input (.inl false)) (.input (.inr neg)))
    (.and (.input (.inl true)) (.input (.inr (!neg))))

/-- Product law even if both output flags are true. -/
theorem times_value {X : Type*} [Fintype X] (f g : Frame X Bool) (x : X → Bool) :
    value ((times f g).eval x) = value (f.eval x) * value (g.eval x) := by
  simp only [times, value, Frame.step_eval, Expr.eval, parallel_eval, Sum.elim_inl, Sum.elim_inr,
    Bool.not_false, Bool.not_true]
  cases f.eval x false <;> cases f.eval x true <;> cases g.eval x false <;> cases g.eval x true <;> decide

/-- Number of additional gates needed to multiply two signed output pairs. -/
theorem times_size {X : Type*} [Fintype X] (f g : Frame X Bool) :
    (times f g).size ≤ f.size + g.size + 14 := by
  apply (Frame.step_size_le (parallel f g) _ 7 (fun _ => le_rfl)).trans
  simp

/-- A quadratic upper bound for every doubled energy in an `L`-mode Fock space. -/
abbrev cap (L : ℕ) := L * (2*L+1)

/-- Inputs to the scalar circuit, in the order mode, source, output and input masks. -/
abbrev Query (L W : ℕ) := Fin W ⊕ Fin L ⊕ Fin L ⊕ Fin L

/-- The three unary grade/energy indices of a scalar lookup. -/
abbrev Grades (L : ℕ) := Fin (cap L+1) × Fin (cap L+1) × Fin (cap L+1)

/-- Bits required for the scalar multiplicity. -/
abbrev bits (L W : ℕ) := W + cap L + 1

def sourceWeight (marked : Bool) (i : ℕ) : ℕ := if marked then 2*i+1 else 1

def grade {L : ℕ} (marked : Bool) (A : Index L) : ℕ :=
  ∑ i ∈ A.val, sourceWeight marked i

private theorem grade_le {L : ℕ} (marked : Bool) (A : Index L) : grade marked A ≤ cap L := by
  calc
    grade marked A ≤ ∑ _ ∈ A.val, (2*L+1) := by
      apply Finset.sum_le_sum
      intro i hi
      have := Finset.mem_range.mp (Finset.mem_powerset.mp A.property hi)
      cases marked
      · simp [sourceWeight]
      · simp [sourceWeight]; omega
    _ ≤ _ := by
      have h := Finset.card_le_card (Finset.mem_powerset.mp A.property)
      simpa [cap] using Nat.mul_le_mul_right (2*L+1) h

def scalar {L W : ℕ} (marked : Bool) (k : Fin W × Grades L) : ℤ :=
  if (k.2.2.1.val : ℤ) - k.2.2.2.val = (if marked then shift W k.1 else -(shift W k.1)) then
    if marked then markCoefficient W k.2.1.val k.1 else (-1) ^ (k.2.1.val * (k.2.1.val-1) / 2)
  else 0

private theorem scalar_bound {L W : ℕ} (marked : Bool) (k : Fin W × Grades L) :
    (scalar marked k).natAbs ≤ 2 ^ bits L W := by
  cases marked with
  | false =>
    simp only [scalar, Bool.false_eq_true, ite_false]
    split_ifs
    · simpa using (Nat.one_le_two_pow : 1 ≤ 2 ^ bits L W)
    · simp
  | true =>
    simp only [scalar, ite_true]
    split_ifs
    · simp only [markCoefficient, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one,
        one_pow, one_mul, Int.natAbs_natCast]
      exact (Nat.choose_le_two_pow _ _).trans
        (Nat.pow_le_pow_right (by decide) (by have := k.2.1.isLt; unfold bits; omega))
    · simp

abbrev Graded (L W : ℕ) := Fin W ⊕ Fin (cap L+1) ⊕ Fin (cap L+1) ⊕ Fin (cap L+1)

abbrev Bus (L W : ℕ) := Graded L W ⊕ Fin (bits L W)

noncomputable def energies (L W : ℕ) (marked : Bool) : Frame (Query L W) (Graded L W) := by
  exact parallel (Frame.initial Sum.inl) (parallel
    ((MaskCounter.counters (cap L) (fun i : Fin L => sourceWeight marked i)).subst
      (Frame.initial (fun i => Sum.inr (Sum.inl i)))) (parallel
    ((MaskCounter.energy L).subst (Frame.initial (fun i => Sum.inr (Sum.inr (Sum.inl i)))))
    ((MaskCounter.energy L).subst (Frame.initial (fun i => Sum.inr (Sum.inr (Sum.inr i)))))))

def chooseAddress {L W : ℕ} (i : (Fin W × Grades L) ⊕ Fin (bits L W)) : Expr (Bus L W) :=
  match i with
  | .inl (r,a,i,j) => .and (.and (.input (.inl (.inl r))) (.input (.inl (.inr (.inl a)))))
      (.and (.input (.inl (.inr (.inr (.inl i))))) (.input (.inl (.inr (.inr (.inr j))))))
  | .inr j => .input (.inr j)

noncomputable def addresses (L W : ℕ) (marked : Bool) :
    Frame (Query L W ⊕ Fin (bits L W)) ((Fin W × Grades L) ⊕ Fin (bits L W)) :=
  (parallel ((energies L W marked).subst (Frame.initial Sum.inl)) (Frame.initial Sum.inr)).step chooseAddress

/-- The actual signed Boolean program for the scalar multiplying an operator entry. -/
noncomputable def frame (L W : ℕ) (marked : Bool) : Frame (Query L W ⊕ Fin (bits L W)) Bool :=
  (Lookup.frame (scalar (L := L) (W := W) marked) (bits L W)).subst (addresses L W marked)

/-- Assignment describing the selected mode and three Fock-space basis states. -/
def query {L W : ℕ} (r : Fin W) (A I J : Index L) : Query L W → Bool :=
  Sum.elim (fun s => decide (r = s)) (Sum.elim (MaskCounter.mask A)
    (Sum.elim (MaskCounter.mask I) (MaskCounter.mask J)))

private def key {L W : ℕ} (marked : Bool) (r : Fin W) (A I J : Index L) : Fin W × Grades L :=
  (r, ⟨grade marked A, Nat.lt_succ_of_le (grade_le marked A)⟩,
    ⟨doubledEnergy I.val, Nat.lt_succ_of_le (grade_le true I)⟩,
    ⟨doubledEnergy J.val, Nat.lt_succ_of_le (grade_le true J)⟩)

private theorem grade_eval {L W : ℕ} (marked : Bool) (r : Fin W) (A I J : Index L) :
    (energies L W marked).eval (query r A I J) =
      Sum.elim (fun s => decide (r = s)) (Sum.elim (fun a => decide (grade marked A = a.val))
        (Sum.elim (fun i => decide (doubledEnergy I.val = i.val)) (fun j => decide (doubledEnergy J.val = j.val)))) := by
  funext u
  rcases u with s | a | i | j
  · simp [energies, query]
  · simp only [energies, parallel_eval, Sum.elim_inr, Sum.elim_inl, Frame.subst_eval]
    have he : (Frame.initial (fun k : Fin L => Sum.inr (Sum.inl k))).eval (query r A I J) =
        MaskCounter.mask A := funext (fun k => Frame.initial_eval _ _ k)
    rw [he, MaskCounter.counters_eval, MaskCounter.total_index]
    rfl
  · simp only [energies, parallel_eval, Sum.elim_inr, Sum.elim_inl, Frame.subst_eval]
    have he : (Frame.initial (fun k : Fin L => Sum.inr (Sum.inr (Sum.inl k)))).eval (query r A I J) =
        MaskCounter.mask I := funext (fun k => Frame.initial_eval _ _ k)
    rw [he, MaskCounter.energy_eval]
  · simp only [energies, parallel_eval, Sum.elim_inr, Frame.subst_eval]
    have he : (Frame.initial (fun k : Fin L => Sum.inr (Sum.inr (Sum.inr k)))).eval (query r A I J) =
        MaskCounter.mask J := funext (fun k => Frame.initial_eval _ _ k)
    rw [he, MaskCounter.energy_eval]

private theorem addresses_eval {L W : ℕ} (marked : Bool) (r : Fin W) (A I J : Index L)
    (x : Fin (bits L W) → Bool) :
    (addresses L W marked).eval (Sum.elim (query r A I J) x) =
      Sum.elim (fun t => decide (key marked r A I J = t)) x := by
  have he : (Frame.initial (Sum.inl : Query L W → Query L W ⊕ Fin (bits L W))).eval
      (Sum.elim (query r A I J) x) = query r A I J := funext (fun j => Frame.initial_eval _ _ j)
  funext u
  rcases u with ⟨s,a,i,j⟩ | k
  · simp [addresses, chooseAddress, Expr.eval, he, grade_eval, key, Prod.ext_iff, Fin.ext_iff, Bool.and_assoc]
  · simp [addresses, chooseAddress, Expr.eval]

/-- The scalar in the two energy-filtered operator modes. -/
def multiplier {L W : ℕ} (marked : Bool) (r : Fin W) (A I J : Index L) : ℤ :=
  if (doubledEnergy I.val : ℤ) - doubledEnergy J.val = (if marked then shift W r else -shift W r) then
    if marked then markCoefficient W (doubledEnergy A.val) r else dualSign A.val
  else 0

/-- Summing the signed scalar witnesses enforces exactly the energy shift, binomial mark,
or bare-state orientation sign used in the coefficient tables. -/
theorem frame_sum {L W : ℕ} (marked : Bool) (r : Fin W) (A I J : Index L) :
    ∑ x : Fin (bits L W) → Bool, value ((frame L W marked).eval (Sum.elim (query r A I J) x)) =
      multiplier marked r A I J := by
  simp only [frame, value, Frame.subst_eval, addresses_eval]
  rw [Lookup.frame_sum _ _ _ (scalar_bound marked _)]
  cases marked <;> simp [scalar, key, multiplier, grade, sourceWeight, doubledEnergy, dualSign]

/-- Polynomial scalar circuit bound in the three energies, the mode address count and the
binary multiplicity width. -/
theorem frame_size (L W : ℕ) (marked : Bool) :
    (frame L W marked).size ≤
      3*((L+cap L+1) + L*((L+cap L+1)*8)) +
      (W*(cap L+1)^3+bits L W)*7 + 2*(W*(cap L+1)^3*(1+3*bits L W+3)+1) := by
  let c := (L+cap L+1) + L*((L+cap L+1)*8)
  have hs : (energies L W marked).size ≤ 3*c := by
    simp only [energies, parallel_size, Frame.initial_size, Frame.subst_size, Nat.zero_add]
    have h1 := MaskCounter.counters_size (cap L) (fun i : Fin L => sourceWeight marked i)
    have h2 := MaskCounter.counters_size (cap L) (fun i : Fin L => 2*i.val+1)
    change _ + (_ + _) ≤ 3*c
    change (MaskCounter.energy L).size ≤ c at h2
    change (MaskCounter.counters _ _).size ≤ c at h1
    omega
  have hc : Fintype.card (Fin W × Grades L) = W*(cap L+1)^3 := by
    simp only [Grades, Fintype.card_prod, Fintype.card_fin]
    ring
  have ha := Frame.step_size_le
    (parallel ((energies L W marked).subst (Frame.initial Sum.inl)) (Frame.initial Sum.inr))
    chooseAddress 7 (fun i => by cases i with
      | inl p => exact le_rfl
      | inr j => change 1 ≤ 7; decide)
  simp only [parallel_size, Frame.subst_size, Frame.initial_size, Nat.zero_add, Nat.add_zero,
    Fintype.card_sum, Fintype.card_fin, hc] at ha
  have hl := Lookup.frame_size (scalar (L := L) (W := W) marked) (bits L W)
  rw [hc] at hl
  change (addresses L W marked).size ≤ _ at ha
  rw [frame, Frame.subst_size]
  omega

end Crossing.Signed.CoefficientFrame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingFactorChecker
section
/-!
# Wiring a local Fock-space coefficient verifier to a fused crossing

Terminal selectors decode the chosen wire state from a polynomial-size read-only table.
An old occupation mask is zero-extended to the common Fock space, the orientation fixes
the row and column, and invalid padded mode numbers suppress both output flags. The
reverse marked cut exchanges the two flags when its integral orientation sign is negative.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.KernelWrapper

open Signed Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
open Lemmata.FockCircuits.CrossingCircuit
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

variable {q H E g : ℕ} (w : WireStates H q)

abbrev Input (q H E g : ℕ) := FusionStage.Query q H E ⊕ Fin g

noncomputable def rom (E g : ℕ) (i : Fin (E+H)) : Expr (Input q H E g) :=
  Expr.disjoin (Finset.univ.toList.map fun a : Fin q =>
    if i.val ∈ (w.labels E a).val then .input (.inl (.inl a)) else .const false)

private theorem rom_eval (x : Fin q) (j : Fin (2*H)) (old : EnergyState E)
    (next : EnergyState (E+H)) (y : Fin g → Bool) (i : Fin (E+H)) :
    (rom w E g i).eval (Sum.elim (FusionStage.queryBits x j old next) y) =
      MaskCounter.mask (w.labels E x) i := by
  apply Bool.eq_iff_iff.mpr
  simp only [rom, Expr.eval_disjoin_true, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
    MaskCounter.mask, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨a,rfl⟩, he⟩
    split_ifs at he with ha
    · have hax : a = x := of_decide_eq_true he
      exact hax ▸ ha
    · contradiction
  · intro h
    refine ⟨_, ⟨x,rfl⟩, ?_⟩
    rw [ite_eq_left h]
    simp [Expr.eval, FusionStage.queryBits]

def oldBit (q H E g : ℕ) (i : Fin (E+H)) : Expr (Input q H E g) :=
  if h : i.val < E then .input (.inl (.inr (.inr (.inl ⟨i,h⟩)))) else .const false

def newBit (q H E g : ℕ) (i : Fin (E+H)) : Expr (Input q H E g) :=
  .input (.inl (.inr (.inr (.inr i))))

private theorem oldBit_eval (x : Fin q) (j : Fin (2*H)) (old : EnergyState E)
    (next : EnergyState (E+H)) (y : Fin g → Bool) (i : Fin (E+H)) :
    (oldBit q H E g i).eval (Sum.elim (FusionStage.queryBits x j old next) y) =
      MaskCounter.mask (cutoffEmbedding (Nat.le_add_right E H) old) i := by
  change _ = decide (i.val ∈ old.val)
  by_cases h : i.val < E
  · simp [oldBit, h, Expr.eval, FusionStage.queryBits]
  · have hs := Finset.mem_powerset.mp (cutoffEmbedding (E := E) le_rfl old).property
    have hn : i.val ∉ old.val := fun hm => h (Finset.mem_range.mp (hs hm))
    simp [oldBit, h, Expr.eval, hn]

private def newIndex (next : EnergyState (E+H)) : Index (E+H) := cutoffEmbedding le_rfl next
private def oldIndex (old : EnergyState E) : Index (E+H) := cutoffEmbedding (Nat.le_add_right E H) old

noncomputable def inputs (E g : ℕ) (oldFirst : Bool) :
    CoefficientFrame.Query (E+H) w.weight ⊕ Fin g → Expr (Input q H E g)
  | .inr k => .input (.inr k)
  | .inl (.inl r) => .input (.inl (.inr (.inl (Fin.castLE w.weight_le r))))
  | .inl (.inr (.inl i)) => rom w E g i
  | .inl (.inr (.inr (.inl i))) => if oldFirst then oldBit q H E g i else newBit q H E g i
  | .inl (.inr (.inr (.inr i))) => if oldFirst then newBit q H E g i else oldBit q H E g i

noncomputable def wired (E g : ℕ) (oldFirst : Bool) :
    Frame (Input q H E g) (CoefficientFrame.Query (E+H) w.weight ⊕ Fin g) :=
  (Frame.initial id).step (inputs w E g oldFirst)

private theorem wired_eval (oldFirst : Bool) (x : Fin q) (j : Fin (2*H)) (hj : j.val < w.weight)
    (old : EnergyState E) (next : EnergyState (E+H)) (y : Fin g → Bool) :
    (wired w E g oldFirst).eval (Sum.elim (FusionStage.queryBits x j old next) y) =
      Sum.elim (CoefficientFrame.query ⟨j,hj⟩ (w.labels E x)
        (if oldFirst then oldIndex old else newIndex next)
        (if oldFirst then newIndex next else oldIndex old)) y := by
  funext v
  have he (z : Input q H E g → Bool) : (Frame.initial id).eval z = z :=
    funext (fun i => Frame.initial_eval id z i)
  simp only [wired, Frame.step_eval, he]
  rcases v with (r | i | i | i) | k
  · simp [inputs, Expr.eval, FusionStage.queryBits, CoefficientFrame.query, Fin.ext_iff, eq_comm]
  · exact rom_eval w x j old next y i
  · cases oldFirst
    · rfl
    · exact oldBit_eval x j old next y i
  · cases oldFirst
    · exact oldBit_eval x j old next y i
    · rfl
  · rfl

noncomputable def goodMode (E g : ℕ) : Expr (Input q H E g ⊕ Bool) :=
  Expr.disjoin (Finset.univ.toList.map fun r : Fin w.weight =>
    .input (.inl (.inl (.inr (.inl (Fin.castLE w.weight_le r))))))

private theorem goodMode_eval (x : Fin q) (j : Fin (2*H)) (old : EnergyState E)
    (next : EnergyState (E+H)) (y : Fin g → Bool) (flags : Bool → Bool) :
    (goodMode w E g).eval (Sum.elim (Sum.elim (FusionStage.queryBits x j old next) y) flags) =
      decide (j.val < w.weight) := by
  apply Bool.eq_iff_iff.mpr
  simp only [goodMode, Expr.eval_disjoin_true, List.mem_map, Finset.mem_toList, Finset.mem_univ,
    true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨r,rfl⟩, he⟩
    have hr : Fin.castLE w.weight_le r = j := of_decide_eq_true he
    exact hr ▸ r.isLt
  · intro h
    refine ⟨_, ⟨⟨j,h⟩,rfl⟩, ?_⟩
    change decide (Fin.castLE w.weight_le (⟨j,h⟩ : Fin w.weight) = j) = true
    simp

def orientationSign (W : ℕ) (reverse left : Bool) : ℤ :=
  if reverse && left then -sigma W else 1

private theorem unit_sign (W : ℕ) (reverse left : Bool) :
    orientationSign W reverse left = 1 ∨ orientationSign W reverse left = -1 := by
  have h := sigma_mul_self W
  have h' : sigma W = 1 ∨ sigma W = -1 := by
    have hp : (sigma W - 1) * (sigma W + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hp with h | h <;> omega
  cases reverse <;> cases left <;> simp [orientationSign]
  omega

private theorem value_swap {z : ℤ} (hz : z = 1 ∨ z = -1) (o : Bool → Bool) :
    FusionStage.signValue (fun b => o (if z = -1 then !b else b)) = z * CoefficientFrame.value o := by
  rcases hz with rfl | rfl <;> simp [FusionStage.signValue, CoefficientFrame.value]

/-- Input decoding, orientation and padded-mode checks around a signed Fock verifier. -/
noncomputable def frame (reverse left : Bool)
    (f : Frame (CoefficientFrame.Query (E+H) w.weight ⊕ Fin g) Bool) :
    Frame (Input q H E g) Bool :=
  ((f.subst (wired w E g (reverse == left))).withInput).step fun b =>
    .and (goodMode w E g) (.input (.inr (if orientationSign w.weight reverse left = -1 then !b else b)))

private theorem frame_flags (reverse left : Bool)
    (f : Frame (CoefficientFrame.Query (E+H) w.weight ⊕ Fin g) Bool)
    (x : Fin q) (j : Fin (2*H)) (old : EnergyState E) (next : EnergyState (E+H)) (y : Fin g → Bool) :
    (frame w reverse left f).eval (Sum.elim (FusionStage.queryBits x j old next) y) =
      fun b => decide (j.val < w.weight) &&
        (f.subst (wired w E g (reverse == left))).eval (Sum.elim (FusionStage.queryBits x j old next) y)
          (if orientationSign w.weight reverse left = -1 then !b else b) := by
  let z := Sum.elim (FusionStage.queryBits x j old next) y
  let F := f.subst (wired w E g (reverse == left))
  have h : F.withInput.eval z = Sum.elim z (F.eval z) := by
    funext a
    cases a <;> simp
  funext b
  change ((F.withInput.step _).eval z b) = _
  rw [Frame.step_eval, h]
  simp only [Expr.eval, goodMode_eval, Sum.elim_inr, z, F]

/-- The signed sum of the wired verifier is exactly the specified padded coefficient. -/
theorem frame_sum (reverse left : Bool)
    (f : Frame (CoefficientFrame.Query (E+H) w.weight ⊕ Fin g) Bool)
    (hf : ∀ (r : Fin w.weight) (A I J : Index (E+H)),
      ∑ y : Fin g → Bool, CoefficientFrame.value (f.eval (Sum.elim (CoefficientFrame.query r A I J) y)) =
        if left then markedMode ℤ (E+H) w.weight r (dualState ℤ (E+H) A.val) I J
        else oppositeMode ℤ (E+H) w.weight r (dualSign A.val • Pi.single A 1) I J)
    (x : Fin q) (j : Fin (2*H)) (old : EnergyState E) (next : EnergyState (E+H)) :
    (∑ y : Fin g → Bool, FusionStage.signValue ((frame w reverse left f).eval
      (Sum.elim (FusionStage.queryBits x j old next) y))) =
      if hj : j.val < w.weight then w.factors E reverse left (⟨j,hj⟩,next) x old else 0 := by
  simp_rw [frame_flags]
  by_cases h : j.val < w.weight
  · simp only [h, decide_true, Bool.true_and, dite_true, Frame.subst_eval, wired_eval w _ _ _ h]
    simp_rw [value_swap (unit_sign ..), ← Finset.mul_sum, hf]
    cases reverse <;> cases left <;> simp [orientationSign, WireStates.factors, oldIndex, newIndex]
    all_goals first | rfl | exact Or.inl rfl
  · simp [h, FusionStage.signValue]

private theorem inputs_size (oldFirst : Bool) (i : CoefficientFrame.Query (E+H) w.weight ⊕ Fin g) :
    (inputs w E g oldFirst i).size ≤ 2*q+1 := by
  rcases i with (r | i | i | i) | k
  · simp [inputs, Expr.size]
  · have hb := Expr.size_disjoin_le (Finset.univ.toList.map fun a : Fin q =>
        if i.val ∈ (w.labels E a).val then Expr.input (.inl (.inl a) : Input q H E g) else .const false)
        1 (by intro e he; obtain ⟨a,_,rfl⟩ := List.mem_map.mp he; split_ifs <;> rfl)
    simpa [inputs, rom, Nat.mul_comm] using hb
  · by_cases hi : i.val < E <;> cases oldFirst <;> simp [inputs, oldBit, newBit, hi, Expr.size]
  · by_cases hi : i.val < E <;> cases oldFirst <;> simp [inputs, oldBit, newBit, hi, Expr.size]
  · simp [inputs, Expr.size]

/-- The ROM and padded-mode check add polynomially many gates to the underlying kernel. -/
theorem frame_size (reverse left : Bool)
    (f : Frame (CoefficientFrame.Query (E+H) w.weight ⊕ Fin g) Bool) :
    (frame w reverse left f).size ≤ f.size + (w.weight+3*(E+H)+g)*(2*q+1) + 2*(2*w.weight+3) := by
  have hi := Frame.step_size_le (Frame.initial (id : Input q H E g → _))
    (inputs w E g (reverse == left)) _ (inputs_size w _)
  have hw : (wired w E g (reverse == left)).size ≤ (w.weight+3*(E+H)+g)*(2*q+1) := by
    change (wired w E g (reverse == left)).size ≤ _ at hi
    simp only [Frame.initial_size, zero_add, CoefficientFrame.Query, Fintype.card_sum, Fintype.card_fin] at hi
    convert hi using 1
    ring
  have hv : (goodMode w E g).size ≤ 2*w.weight+1 := by
    apply (Expr.size_disjoin_le _ 1 (by intro e he; obtain ⟨_,_,rfl⟩ := List.mem_map.mp he; rfl)).trans
    simp [Nat.mul_comm]
  have bound := Frame.step_size_le (f.subst (wired w E g (reverse == left))).withInput
    (fun b : Bool => .and (goodMode w E g) (.input (.inr
      (if orientationSign w.weight reverse left = -1 then !b else b)))) (2*w.weight+3)
      (fun _ => by simp only [Expr.size]; omega)
  change (frame w reverse left f).size ≤ _ at bound
  simp only [Frame.withInput_size, Frame.subst_size, Fintype.card_bool] at bound
  omega

end Crossing.KernelWrapper

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingKernelAssembly
section
/-!
# Combining the scalar and exterior word witnesses

A bare mode has one word witness and one scalar witness. A marked mode also guesses the
intermediate derivative subset and a second word witness for its dual coordinate. All the
witness banks are independent, so summing over them gives the product of the integer
entries and, for the marked mode, the required sum over derivative subsets.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Signed.KernelFrame

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
open Lemmata.FockCircuits.CrossingCircuit
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit (Expr)
open CoefficientFrame (Query value query multiplier times times_value times_size)
open scoped BigOperators

/-- Occupancy masks of the word, the output state and the input state. -/
abbrev WordQuery (L : ℕ) := Fin L ⊕ Fin L ⊕ Fin L

/-- One deletion flag, mode code and multiplicity code per derivative order. -/
abbrev Packets (L : ℕ) := Fin L × (Unit ⊕ Fin (2*L+1) ⊕ Fin (2*L+1))

/-- Gates checking one normally ordered word. -/
abbrev WordCircuit (L : ℕ) := Frame (WordQuery L ⊕ Packets L) Bool

/-- The basis-state masks supplied to a word circuit. -/
def wordQuery {L : ℕ} (A I J : Index L) : WordQuery L → Bool :=
  Sum.elim (MaskCounter.mask A) (Sum.elim (MaskCounter.mask I) (MaskCounter.mask J))

/-- The integer path sum computed by a word circuit in either of the two fields. -/
def wordEntry {L : ℕ} (dual : Bool) (A I J : Index L) : ℤ :=
  let word := if dual then dualWord A else derivativeWord A
  ∑ p : ModePath L word.length, modeWeight word p I.val J.val

/-- Specification of the reusable single-word checking block. -/
def ChecksWord {L : ℕ} (dual : Bool) (f : WordCircuit L) : Prop := ∀ A I J : Index L,
  ∑ y : Packets L → Bool, value (f.eval (Sum.elim (wordQuery A I J) y)) = wordEntry dual A I J

/-- Guessing one bit per mode enumerates the finite derivative subsets exactly once. -/
def maskEquiv (L : ℕ) : Index L ≃ (Fin L → Bool) where
  toFun := MaskCounter.mask
  invFun x := ⟨(Finset.univ.filter fun i : Fin L => x i).map Fin.valEmbedding,
    Finset.mem_powerset.mpr (by intro k hk; obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hk; exact Finset.mem_range.mpr i.isLt)⟩
  left_inv A := by
    apply Subtype.ext
    ext i
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      MaskCounter.mask, decide_eq_true_eq]
    constructor
    · rintro ⟨j,h,rfl⟩; exact h
    · intro hi; exact ⟨⟨i, Finset.mem_range.mp ((Finset.mem_powerset.mp A.property) hi)⟩, hi, rfl⟩
  right_inv x := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp [MaskCounter.mask, Fin.val_inj]

private theorem sum_split {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (f : (A ⊕ B → Bool) → ℤ) :
    ∑ z, f z = ∑ a : A → Bool, ∑ b : B → Bool, f (Sum.elim a b) := by
  rw [← ((Equiv.sumArrowEquivProdArrow A B Bool).symm.sum_comp f), Fintype.sum_prod_type]
  rfl

local instance packetDecidableEq (L : ℕ) : DecidableEq (Packets L) :=
  inferInstanceAs (DecidableEq (Fin L × (Unit ⊕ Fin (2*L+1) ⊕ Fin (2*L+1))))

/-- Separate witness banks for the bare and marked modes. -/
abbrev Hidden : Bool → ℕ → ℕ → Type
  | true, L, W => Fin L ⊕ Packets L ⊕ Packets L ⊕ Fin (CoefficientFrame.bits L W)
  | false, L, W => Packets L ⊕ Fin (CoefficientFrame.bits L W)

instance (marked : Bool) (L W : ℕ) : Fintype (Hidden marked L W) :=
  match marked with
  | false => inferInstanceAs (Fintype (Packets L ⊕ Fin (CoefficientFrame.bits L W)))
  | true => inferInstanceAs (Fintype (Fin L ⊕ Packets L ⊕ Packets L ⊕ Fin (CoefficientFrame.bits L W)))

instance (marked : Bool) (L W : ℕ) : DecidableEq (Hidden marked L W) :=
  match marked with
  | false => inferInstanceAs (DecidableEq (Packets L ⊕ Fin (CoefficientFrame.bits L W)))
  | true => inferInstanceAs (DecidableEq (Fin L ⊕ Packets L ⊕ Packets L ⊕ Fin (CoefficientFrame.bits L W)))

abbrev BareInput (L W : ℕ) := Query L W ⊕ Hidden false L W
abbrev MarkInput (L W : ℕ) := Query L W ⊕ Hidden true L W

def bareWordWire {L W : ℕ} : WordQuery L ⊕ Packets L → BareInput L W :=
  Sum.elim (Sum.inl ∘ Sum.inr) (Sum.inr ∘ Sum.inl)

def bareScalarWire {L W : ℕ} : Query L W ⊕ Fin (CoefficientFrame.bits L W) → BareInput L W :=
  Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)

noncomputable def bareFrame {L : ℕ} (W : ℕ) (deriv : WordCircuit L) : Frame (BareInput L W) Bool :=
  times (deriv.subst (Frame.initial bareWordWire))
    ((CoefficientFrame.frame L W false).subst (Frame.initial bareScalarWire))

def dualInputs {L W : ℕ} : WordQuery L ⊕ Packets L → Expr (MarkInput L W)
  | .inl (.inl i) => .input (.inl (.inr (.inl i)))
  | .inl (.inr (.inl i)) => .input (.inr (.inl i))
  | .inl (.inr (.inr _)) => .const false
  | .inr p => .input (.inr (.inr (.inl p)))

def derivInputs {L W : ℕ} : WordQuery L ⊕ Packets L → MarkInput L W
  | .inl (.inl i) => .inr (.inl i)
  | .inl (.inr ij) => .inl (.inr (.inr ij))
  | .inr p => .inr (.inr (.inr (.inl p)))

def markInputs {L W : ℕ} : Query L W ⊕ Fin (CoefficientFrame.bits L W) → MarkInput L W
  | .inl (.inl r) => .inl (.inl r)
  | .inl (.inr (.inl i)) => .inr (.inl i)
  | .inl (.inr (.inr ij)) => .inl (.inr (.inr ij))
  | .inr x => .inr (.inr (.inr (.inr x)))

noncomputable def markedFrame {L : ℕ} (W : ℕ) (dual deriv : WordCircuit L) : Frame (MarkInput L W) Bool :=
  times (dual.subst ((Frame.initial id).step dualInputs))
    (times (deriv.subst (Frame.initial derivInputs)) ((CoefficientFrame.frame L W true).subst (Frame.initial markInputs)))

private def vac (L : ℕ) : Index L := ⟨∅, by simp⟩

private theorem value_subst {X Y : Type*} [Fintype X] [Fintype Y] (f : Frame Y Bool)
    (g : Frame X Y) (x : X → Bool) : value ((f.subst g).eval x) = value (f.eval (g.eval x)) := by
  simp only [value, Frame.subst_eval]

private theorem word_deriv {L : ℕ} (A I J : Index L) :
    wordEntry false A I J = matrix ℤ L (Pi.single A 1) I J := by
  rw [matrix_single_paths, one_mul]
  rfl

private theorem word_dual_vac {L : ℕ} (A B : Index L) : wordEntry true A B (vac L) = dualState ℤ L A.val B :=
  (dualState_paths A B).symm

private theorem bare_sum {L W : ℕ} (f : WordCircuit L) (hf : ChecksWord false f)
    (r : Fin W) (A I J : Index L) :
    ∑ y : Hidden false L W → Bool, value ((bareFrame W f).eval (Sum.elim (query r A I J) y)) =
      oppositeMode ℤ L W r (dualSign A.val • Pi.single A 1) I J := by
  rw [sum_split]
  simp only [bareFrame, times_value, value_subst]
  have h1 (p : Packets L → Bool) (s : Fin (CoefficientFrame.bits L W) → Bool) :
      (Frame.initial bareWordWire).eval (Sum.elim (query r A I J) (Sum.elim p s)) = Sum.elim (wordQuery A I J) p := by
    funext k; cases k <;> exact Frame.initial_eval _ _ _
  have h2 (p : Packets L → Bool) (s : Fin (CoefficientFrame.bits L W) → Bool) :
      (Frame.initial bareScalarWire).eval (Sum.elim (query r A I J) (Sum.elim p s)) = Sum.elim (query r A I J) s := by
    funext k; cases k <;> exact Frame.initial_eval _ _ _
  simp only [h1, h2, ← Finset.mul_sum, CoefficientFrame.frame_sum, ← Finset.sum_mul]
  rw [hf A I J, word_deriv]
  simp only [oppositeMode, diagonal, multiplier, Bool.false_eq_true, ite_false, matrix_smul,
    Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

private theorem marked_sum {L W : ℕ} (dual deriv : WordCircuit L) (hdual : ChecksWord true dual)
    (hderiv : ChecksWord false deriv) (r : Fin W) (A I J : Index L) :
    ∑ y : Hidden true L W → Bool, value ((markedFrame W dual deriv).eval (Sum.elim (query r A I J) y)) =
      markedMode ℤ L W r (dualState ℤ L A.val) I J := by
  rw [sum_split, ← (maskEquiv L).sum_comp]
  simp_rw [sum_split (B := Packets L ⊕ Fin (CoefficientFrame.bits L W)),
    sum_split (B := Fin (CoefficientFrame.bits L W))]
  let inputs (B : Index L) (p d : Packets L → Bool) (s : Fin (CoefficientFrame.bits L W) → Bool) :
      MarkInput L W → Bool := Sum.elim (query r A I J) (Sum.elim (MaskCounter.mask B) (Sum.elim p (Sum.elim d s)))
  have h1 B p d s : ((Frame.initial id).step (dualInputs (L := L) (W := W))).eval (inputs B p d s) =
      Sum.elim (wordQuery A B (vac L)) p := by
    funext k; rcases k with (i | j | k) | q <;> simp [dualInputs, Expr.eval, inputs, query, wordQuery, vac, MaskCounter.mask]
  have h2 B p d s : (Frame.initial (derivInputs (L := L) (W := W))).eval (inputs B p d s) =
      Sum.elim (wordQuery B I J) d := by
    funext k; rcases k with (i | j | k) | q <;> exact Frame.initial_eval _ _ _
  have h3 B p d s : (Frame.initial (markInputs (L := L) (W := W))).eval (inputs B p d s) =
      Sum.elim (query r B I J) s := by
    funext k; rcases k with (i | j | k | t) | q <;> exact Frame.initial_eval _ _ _
  change ∑ B : Index L, ∑ p, ∑ d, ∑ s, value ((markedFrame W dual deriv).eval (inputs B p d s)) = _
  simp only [markedFrame, times_value, value_subst, h1, h2, h3, ← Finset.mul_sum,
    CoefficientFrame.frame_sum, ← Finset.sum_mul]
  simp only [multiplier, ite_true, markedMode, diagonal]
  split_ifs with h
  · rw [matrix_eq_sum_single]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mark_apply, Int.cast_id]
    apply Finset.sum_congr rfl
    intro B _
    rw [hdual A B (vac L), hderiv B I J, word_dual_vac, word_deriv]
    ring
  · simp

/-- Assemble the two word blocks with a binary signed scalar lookup. -/
noncomputable def assemble {L : ℕ} (marked : Bool) (W : ℕ) (dual deriv : WordCircuit L) :
    Frame (Query L W ⊕ Hidden marked L W) Bool :=
  match marked with
  | true => markedFrame W dual deriv
  | false => bareFrame W deriv

/-- A correctly implemented word checker yields the exact integer mode entry in both orientations. -/
theorem assemble_sum {L W : ℕ} (marked : Bool) (dual deriv : WordCircuit L)
    (hdual : ChecksWord true dual) (hderiv : ChecksWord false deriv) (r : Fin W) (A I J : Index L) :
    ∑ y : Hidden marked L W → Bool, value ((assemble marked W dual deriv).eval (Sum.elim (query r A I J) y)) =
      if marked then markedMode ℤ L W r (dualState ℤ L A.val) I J
      else oppositeMode ℤ L W r (dualSign A.val • Pi.single A 1) I J := by
  cases marked
  · exact bare_sum deriv hderiv r A I J
  · exact marked_sum dual deriv hdual hderiv r A I J

/-- Number of guessed bits when the banks are flattened to a single Boolean witness word. -/
def width (marked : Bool) (L W : ℕ) := Fintype.card (Hidden marked L W)

private theorem width_numeric (n : ℕ) : n + n*(1+(2*n+1)+(2*n+1)) + n*(1+(2*n+1)+(2*n+1)) +
    (n + n*(2*n+1)+1) ≤ (n+2)^6 := by
  zify
  apply sub_nonneg.mp
  ring_nf
  positivity

/-- A uniform polynomial bound on all guessed bits. -/
theorem width_le (marked : Bool) (L W : ℕ) : width marked L W ≤ (L+W+2)^100 := by
  let n := L+W
  have hL : L ≤ n := Nat.le_add_right _ _
  have hW : W ≤ n := Nat.le_add_left _ _
  have hb : width marked L W ≤ n + n*(1+(2*n+1)+(2*n+1)) + n*(1+(2*n+1)+(2*n+1)) +
      (n + n*(2*n+1)+1) := by
    cases marked
    · change Fintype.card (Packets L ⊕ Fin (CoefficientFrame.bits L W)) ≤ _
      simp only [Packets, Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_fin,
        CoefficientFrame.bits, CoefficientFrame.cap]
      apply Nat.add_le_add
      · calc
          _ ≤ n*(1+(2*n+1)+(2*n+1)) := by simp only [Nat.add_assoc]; gcongr
          _ ≤ _ := Nat.le_add_left _ _
      · gcongr
    · change Fintype.card (Fin L ⊕ Packets L ⊕ Packets L ⊕ Fin (CoefficientFrame.bits L W)) ≤ _
      simp only [Packets, Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_fin,
        CoefficientFrame.bits, CoefficientFrame.cap, Nat.add_assoc]
      gcongr
  exact (hb.trans (width_numeric n)).trans (Nat.pow_le_pow_right (by omega) (by decide))

private def scalarCost (L W : ℕ) : ℕ :=
  let D := CoefficientFrame.cap L
  let b := CoefficientFrame.bits L W
  3*((L+D+1) + L*((L+D+1)*8)) + (W*(D+1)^3+b)*7 + 2*(W*(D+1)^3*(1+3*b+3)+1)

private theorem scalarCost_numeric (n : ℕ) : scalarCost n n ≤ (n+2)^30 := by
  unfold scalarCost CoefficientFrame.cap CoefficientFrame.bits
  dsimp only
  zify
  apply sub_nonneg.mp
  ring_nf
  positivity

private theorem assembly_overhead (n : ℕ) : 3*n + n*(1+(2*n+1)+(2*n+1)) ≤ (n+2)^6 := by
  zify
  apply sub_nonneg.mp
  ring_nf
  positivity

/-- Polynomial size of the assembled checker from the two polynomial-size word circuits. -/
theorem assemble_size {L W : ℕ} (marked : Bool) (dual deriv : WordCircuit L)
    (hd : dual.size ≤ (L+2)^20) (hv : deriv.size ≤ (L+2)^20) :
    (assemble marked W dual deriv).size ≤ (L+W+2)^100 := by
  let n := L+W
  have hL : L ≤ n := Nat.le_add_right _ _
  have hW : W ≤ n := Nat.le_add_left _ _
  have hbase : 2 ≤ n+2 := by omega
  have mono (k t : ℕ) (h : k ≤ t) : (n+2)^k ≤ (n+2)^t := Nat.pow_le_pow_right (by omega) h
  have hc (m : Bool) : (CoefficientFrame.frame L W m).size ≤ (n+2)^30 := by
    apply (CoefficientFrame.frame_size _ _ _).trans
    change scalarCost L W ≤ _
    apply le_trans _ (scalarCost_numeric n)
    have hd : CoefficientFrame.cap L ≤ CoefficientFrame.cap n := by
      unfold CoefficientFrame.cap
      gcongr
    have hb : CoefficientFrame.bits L W ≤ CoefficientFrame.bits n n :=
      Nat.add_le_add_right (Nat.add_le_add hW hd) 1
    unfold scalarCost
    dsimp only
    repeat' first | assumption | exact le_rfl | apply Nat.add_le_add | apply Nat.mul_le_mul
  have hdu : dual.size ≤ (n+2)^30 := hd.trans ((Nat.pow_le_pow_left (Nat.add_le_add_right hL 2) _).trans (mono _ _ (by decide)))
  have hde : deriv.size ≤ (n+2)^30 := hv.trans ((Nat.pow_le_pow_left (Nat.add_le_add_right hL 2) _).trans (mono _ _ (by decide)))
  have h14 : 14 ≤ (n+2)^30 := (show 14 ≤ 2^4 by decide).trans ((Nat.pow_le_pow_left hbase 4).trans (mono _ _ (by decide)))
  apply le_trans _ (mono 33 100 (by decide))
  calc
    _ ≤ 8*(n+2)^30 := by
      cases marked
      · have ht := times_size (deriv.subst (Frame.initial (bareWordWire (L := L) (W := W))))
          ((CoefficientFrame.frame L W false).subst (Frame.initial bareScalarWire))
        simp only [Frame.subst_size, Frame.initial_size, Nat.zero_add] at ht
        change (bareFrame W deriv).size ≤ _
        change (bareFrame W deriv).size ≤ _ at ht
        have := hc false
        omega
      · have hr := Frame.step_size_le (Frame.initial (id : MarkInput L W → _)) (dualInputs (L := L) (W := W)) 1
          (by rintro ((i|j|k)|p) <;> rfl)
        simp only [Frame.initial_size, WordQuery, Packets, Fintype.card_sum, Fintype.card_prod,
          Fintype.card_unit, Fintype.card_fin, Nat.zero_add, Nat.mul_one] at hr
        have hrow : ((Frame.initial (id : MarkInput L W → _)).step dualInputs).size ≤ (n+2)^30 := by
          apply hr.trans
          apply le_trans _ ((assembly_overhead n).trans (mono _ _ (by decide)))
          rw [show 3*n = n+(n+n) by omega, Nat.add_assoc 1]
          gcongr
        have hs := times_size (deriv.subst (Frame.initial (derivInputs (L := L) (W := W))))
          ((CoefficientFrame.frame L W true).subst (Frame.initial markInputs))
        have ht := times_size (dual.subst ((Frame.initial id).step dualInputs))
          (times (deriv.subst (Frame.initial derivInputs)) ((CoefficientFrame.frame L W true).subst (Frame.initial markInputs)))
        simp only [Frame.subst_size, Frame.initial_size, Nat.zero_add] at hs ht
        change (markedFrame W dual deriv).size ≤ _ at ht ⊢
        have := hc true
        omega
    _ ≤ (n+2)^3*(n+2)^30 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbase 3)
    _ = _ := by rw [← pow_add]

end Crossing.Signed.KernelFrame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingWordPorts
section
/-! # Boolean input ports and erasure transitions for the signed field-word verifier -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Signed.WordFrame

open Lemmata.FockCircuits.FiniteIdentity (Index)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)

/-- The source, output and input occupation-mask ports. -/
abbrev Masks (L : ℕ) := Fin L ⊕ Fin L ⊕ Fin L
/-- The deletion bit and two binary guesses for one derivative row. -/
abbrev Fields (L : ℕ) := Unit ⊕ Fin (Padded.width L) ⊕ Fin (Padded.width L)
/-- The complete fixed-width signed witness. -/
abbrev Witnesses (L : ℕ) := Fin L × Fields L
/-- All free wires of the field-word verifier. -/
abbrev Inputs (L : ℕ) := Masks L ⊕ Witnesses L

/-- All source, requested-output and initial-input occupation bits, followed by the packets. -/
def pack {L : ℕ} (A I J : Finset ℕ) (x : Witnesses L → Bool) : Inputs L → Bool :=
  Sum.elim (Sum.elim (fun i => decide (i.val ∈ A))
    (Sum.elim (fun i => decide (i.val ∈ I)) (fun i => decide (i.val ∈ J)))) x

/-- Address of the creation/deletion selector. -/
def delPort {L : ℕ} (m : Fin L) : Inputs L := .inr (m,.inl ())
/-- Address of a bit of the guessed mode. -/
def modePort {L : ℕ} (m : Fin L) (i : Fin (Padded.width L)) : Inputs L := .inr (m,.inr (.inl i))
/-- Address of a bit of the guessed multiplicity. -/
def weightPort {L : ℕ} (m : Fin L) (i : Fin (Padded.width L)) : Inputs L := .inr (m,.inr (.inr i))

/-- Decode the Boolean fields of a packet into finite binary numbers. -/
def packet {L : ℕ} (x : Witnesses L → Bool) (m : Fin L) : Padded.Packet L :=
  (x (m, .inl ()), Lookup.number _ (fun i => x (m,.inr (.inl i))),
    Lookup.number _ (fun i => x (m,.inr (.inr i))))

/-- Each bit assignment encodes one packet tuple and each packet tuple has one encoding. -/
def packetEquiv (L : ℕ) : (Witnesses L → Bool) ≃ (Fin L → Padded.Packet L) where
  toFun := packet
  invFun p a := a.2.elim (fun _ => (p a.1).1)
    (Sum.elim ((Lookup.number _).symm (p a.1).2.1) ((Lookup.number _).symm (p a.1).2.2))
  left_inv x := by
    funext ⟨m,f⟩
    rcases f with u | k | k
    · cases u; rfl
    · simp [packet]
    · simp [packet]
  right_inv p := by funext m; simp [packet]

/-- Boolean equality test for the mode code and a fixed natural value. -/
def isMode {L : ℕ} (m : Fin L) (k : ℕ) : Expr (Inputs L) :=
  .and (Lookup.less _ (modePort m) (k+1)) (.not (Lookup.less _ (modePort m) k))

theorem isMode_eval {L : ℕ} (m : Fin L) (k : ℕ) (A I J : Finset ℕ) (x : Witnesses L → Bool) :
    (isMode m k).eval (pack A I J x) = decide ((packet x m).2.1.val = k) := by
  rw [isMode, Expr.eval, Expr.eval, Lookup.less_eval, Lookup.less_eval]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  dsimp [packet, modePort, pack, Function.comp_def]
  omega

theorem isMode_size {L : ℕ} (m : Fin L) (k : ℕ) :
    (isMode m k).size ≤ 6 * Padded.width L + 4 := by
  simp only [isMode, Expr.size]
  have := Lookup.less_size _ (modePort m) (k+1)
  have := Lookup.less_size _ (modePort m) k
  omega

/-- Propagate all ports while erasing the chosen mode from the active endpoint. -/
def afterExpr {L : ℕ} (m : Fin L) : Inputs L → Expr (Inputs L)
  | .inl (.inr (.inl k)) =>
    .and (.input (.inl (.inr (.inl k)))) (.not (.and (.input (.inl (.inl m)))
      (.and (.not (.input (delPort m))) (isMode m k))))
  | .inl (.inr (.inr k)) =>
    .and (.input (.inl (.inr (.inr k)))) (.not (.and (.input (.inl (.inl m)))
      (.and (.input (delPort m)) (isMode m k))))
  | p => .input p

/-- Gate frame updating the live masks for the next derivative. -/
noncomputable def after {L : ℕ} (m : Fin L) : Frame (Inputs L) (Inputs L) :=
  (Frame.initial id).step (afterExpr m)

theorem after_eval {L : ℕ} (m : Fin L) (A I J : Finset ℕ) (x : Witnesses L → Bool) :
    (after m).eval (pack A I J x) =
      let ij := Padded.next (decide (m.val ∈ A)) (packet x m) I J
      pack A ij.1 ij.2 x := by
  funext p
  have h : (Frame.initial (id : Inputs L → Inputs L)).eval (pack A I J x) = pack A I J x := by ext; simp
  rw [after, Frame.step_eval, h]
  rcases p with (k | k | k) | w
  · rfl
  · simp only [afterExpr, Expr.eval, isMode_eval]
    by_cases hm : m.val ∈ A <;> cases hd : x (m,.inl ()) <;>
      simp [Padded.next, hm, hd, pack, packet, delPort, Finset.mem_erase, eq_comm, and_comm]
  · simp only [afterExpr, Expr.eval, isMode_eval]
    by_cases hm : m.val ∈ A <;> cases hd : x (m,.inl ()) <;>
      simp [Padded.next, hm, hd, pack, packet, delPort, Finset.mem_erase, eq_comm, and_comm]
  · rfl

theorem after_size {L : ℕ} (m : Fin L) :
    (after m).size ≤ Fintype.card (Inputs L) * (6 * Padded.width L + 14) := by
  apply (Frame.step_size_le (Frame.initial id) (afterExpr m) (6 * Padded.width L + 14) ?_).trans (by simp)
  intro p
  rcases p with (k | k | k) | w
  · change 1 ≤ _; omega
  · simp only [afterExpr, Expr.size]; have := isMode_size m k; omega
  · simp only [afterExpr, Expr.size]; have := isMode_size m k; omega
  · change 1 ≤ _; omega

/-- Sign-selecting circuit outputs. The zero value sets both outputs to false. -/
def flag (z : ℤ) (neg : Bool) : Bool := if neg then decide (z < 0) else decide (0 < z)

end Crossing.Signed.WordFrame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingWordPhase
section
/-! # Exterior and normal-order signs of a padded field packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Signed.WordFrame

open Lemmata.FockCircuits.FiniteIdentity (Index)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)
open VPVNP.JointScalar (parallel parallel_size parallel_eval)

def belowExpr {L : ℕ} (m k : Fin L) : Expr (Inputs L) :=
  .and (.not (Lookup.less _ (modePort m) (k.val+1)))
    (Expr.mux (.input (delPort m)) (.input (.inl (.inr (.inr k)))) (.input (.inl (.inr (.inl k)))))

noncomputable def below {L : ℕ} (m : Fin L) : Frame (Inputs L) (Fin L) :=
  (Frame.initial id).step (belowExpr m)

private def lowerState {L : ℕ} (g : Padded.Packet L) (I J : Index L) : Index L :=
  ⟨(if g.1 then J.val else I.val).filter (· < g.2.1.val), Finset.mem_powerset.mpr
    ((Finset.filter_subset ..).trans (by cases h : g.1 <;> simp [Finset.mem_powerset.mp]))⟩

private theorem below_eval {L : ℕ} (m : Fin L) (A I J : Index L) (x : Witnesses L → Bool) :
    (below m).eval (pack A.val I.val J.val x) = MaskCounter.mask (lowerState (packet x m) I J) := by
  have hx : (Frame.initial (id : Inputs L → Inputs L)).eval (pack A.val I.val J.val x) =
      pack A.val I.val J.val x := by ext; simp
  funext k
  rw [below, Frame.step_eval, hx, belowExpr, Expr.eval, Expr.eval, Lookup.less_eval, Expr.eval_mux]
  apply Bool.eq_iff_iff.mpr
  cases hd : x (m,.inl ()) <;> simp [MaskCounter.mask, lowerState, Expr.eval, delPort, modePort, packet, pack,
    Function.comp_def, hd, and_comm]

private theorem below_size {L : ℕ} (m : Fin L) :
    (below m).size ≤ L * (3 * Padded.width L + 12) := by
  apply (Frame.step_size_le (Frame.initial id) (belowExpr m) (3*Padded.width L+12) ?_).trans
  · simp
  intro k
  have := Lookup.less_size _ (modePort m) (k.val+1)
  simp only [belowExpr, Expr.mux, Expr.size]
  omega

/-- The number of occupied derivative orders still to be processed. -/
def remaining (T A : Finset ℕ) : ℕ := (A.filter (· ∈ T)).card

abbrev PhasePorts (L : ℕ) := Inputs L ⊕ (Unit ⊕ Unit)

def phaseExpr {L : ℕ} (m : Fin L) (neg : Bool) : Expr (PhasePorts L) :=
  let lower : Expr (PhasePorts L) := .input (.inr (.inl ()))
  let normal : Expr (PhasePorts L) := .and (.input (.inl (delPort m))) (.input (.inr (.inr ())))
  let minus := Expr.and (.input (.inl (.inl (.inl m)))) (Expr.mux normal (.not lower) lower)
  if neg then minus else .not minus

/-- The pair of flags recording the product of the exterior and normal-ordering signs. -/
noncomputable def phase {L : ℕ} (m : Fin L) (T : Finset ℕ) : Frame (Inputs L) Bool :=
  let lower := (MaskCounter.parity (fun _ : Fin L => true)).subst (below m)
  let tail := (MaskCounter.parity (fun i : Fin L => decide (i.val ∈ T))).subst
    (Frame.initial (fun i : Fin L => (Sum.inl (Sum.inl i) : Inputs L)))
  (parallel lower tail).withInput.step (phaseExpr m)

/-- Mathematical sign computed by the parity counters. -/
def phaseValue {L : ℕ} (m : Fin L) (T A I J : Finset ℕ) (g : Padded.Packet L) : ℤ :=
  if m.val ∈ A then
    (if g.1 then (-1 : ℤ) ^ remaining T A else 1) *
      insertionSign g.2.1.val ((if g.1 then J else I).erase g.2.1.val)
  else 1

private theorem erase_lower (S : Finset ℕ) (k : ℕ) :
    (S.erase k).filter (· < k) = S.filter (· < k) := by ext; simp; omega

private theorem sign_flag (n : ℕ) (b : Bool) :
    flag ((-1 : ℤ)^n) b = if b then decide (n%2=1) else !(decide (n%2=1)) := by
  rw [neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> cases b <;> simp [h, flag]

theorem phase_eval {L : ℕ} (m : Fin L) (T : Finset ℕ) (A I J : Index L) (x : Witnesses L → Bool)
    (b : Bool) :
    (phase m T).eval (pack A.val I.val J.val x) b =
      flag (phaseValue m T A.val I.val J.val (packet x m)) b := by
  let g := packet x m
  let S := if g.1 then J.val else I.val
  let n := (S.filter (· < g.2.1.val)).card
  have h₁ : ((MaskCounter.parity (fun _ : Fin L => true)).subst (below m)).eval
      (pack A.val I.val J.val x) () = decide (n % 2 = 1) := by
    rw [Frame.subst_eval, below_eval]
    simpa [lowerState, n, S, g] using MaskCounter.parity_eval_index (fun _ => true) (lowerState g I J)
  have h₂ : ((MaskCounter.parity (fun i : Fin L => decide (i.val ∈ T))).subst
      (Frame.initial (fun i : Fin L => (Sum.inl (Sum.inl i) : Inputs L)))).eval (pack A.val I.val J.val x) () =
      decide (remaining T A.val % 2 = 1) := by
    rw [Frame.subst_eval]
    have hi : (Frame.initial (fun i : Fin L => (Sum.inl (Sum.inl i) : Inputs L))).eval
        (pack A.val I.val J.val x) = MaskCounter.mask A := by ext; simp [pack, MaskCounter.mask]
    rw [hi, MaskCounter.parity_eval_index (fun i => decide (i ∈ T))]
    have he : A.val.filter (fun i => decide (i ∈ T)) = A.val.filter (· ∈ T) := by ext; simp
    rw [he]
    rfl
  have hr : (phase m T).eval (pack A.val I.val J.val x) b =
      let minus := decide (m.val ∈ A.val) &&
        (if g.1 && decide (remaining T A.val % 2 = 1) then !(decide (n % 2 = 1)) else decide (n % 2 = 1))
      if b then minus else !minus := by
    cases b <;>
      simp only [phase, Frame.step_eval, phaseExpr, Bool.false_eq_true, ite_false, ite_true, Expr.eval,
        Expr.eval_mux, Frame.withInput_eval_inl, Frame.withInput_eval_inr, parallel_eval, Sum.elim_inl,
        Sum.elim_inr, h₁, h₂] <;> rfl
  rw [hr]
  have he : insertionSign g.2.1.val (S.erase g.2.1.val) = (-1)^n := by rw [insertionSign, erase_lower]
  by_cases hm : m.val ∈ A.val
  · simp only [phaseValue, hm, ite_true, decide_true, Bool.true_and]
    change _ = flag ((if g.1 then (-1:ℤ) ^ remaining T A.val else 1) * insertionSign g.2.1.val (S.erase g.2.1.val)) b
    rw [he]
    cases hd : g.1
    · simp [sign_flag]
    · simp only [ite_true, Bool.true_and, ← pow_add, sign_flag]
      rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
        rcases Nat.mod_two_eq_zero_or_one (remaining T A.val) with ht | ht <;> cases b <;>
        simp [Nat.add_mod, hn, ht]
  · cases b <;> simp [phaseValue, hm, flag]

theorem phase_size {L : ℕ} (m : Fin L) (T : Finset ℕ) : (phase m T).size ≤ 120*(L+1)^2 := by
  unfold phase
  apply (Frame.step_size_le _ _ 20 (fun b => ?_)).trans
  · simp only [Frame.withInput_size, parallel_size, Frame.subst_size, Frame.initial_size, zero_add,
      Fintype.card_bool]
    have h₁ := MaskCounter.parity_size (fun _ : Fin L => true)
    have h₂ := MaskCounter.parity_size (fun i : Fin L => decide (i.val ∈ T))
    have h₃ := below_size m
    unfold Padded.width at h₃
    nlinarith
  · cases b <;> simp [phaseExpr, Expr.mux, Expr.size]

end Crossing.Signed.WordFrame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchVertexCodes
section
/-! # Short names for vertices and their truth-table rows in Lemma 2.3 -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open ParseBatch ParseBatchCounts

/-- The volume bound of Lemma 2.3 permits a site and its at most three bits of
input to be addressed with only a fixed constant plus four logarithms. -/
theorem entry_address_capacity (m r : ℕ) :
    8 * (180000000 * (m*r) * (Nat.clog 2 (2*m*r)+3)^3) ≤
      2 ^ (38 + 4 * Nat.clog 2 (2*m*r)) := by
  let l := Nat.clog 2 (2*m*r)
  have hmr : m*r ≤ 2^l := (show m*r ≤ 2*m*r by nlinarith).trans (Nat.le_pow_clog (by decide) _)
  have hl : l + 3 ≤ 4 * 2^l := by have := l.lt_two_pow_self; have := Nat.two_pow_pos l; omega
  calc
    _ ≤ 8 * (180000000 * (2^l) * (4 * 2^l)^3) := by gcongr
    _ = (8*180000000*64) * (2^l)^4 := by ring
    _ ≤ (2^38) * (2^l)^4 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by rw [pow_add, Nat.mul_comm 4 _, pow_mul]

/-- A truth-table row is a site with one Boolean value for each of its incident
endpoints. This includes external pins in the count. -/
abbrev Entry {X W T : Type} [Fintype X] [Fintype W] [Fintype T] (L : Layout X W T) :=
  Σ v : L.Site, {e : L.Endpoint // L.incident e = v} → Bool

open scoped Classical in
/-- A physical table entry has an injective binary identifier of logarithmic
length, including the arguments at the site, in every batch network satisfying
the proved volume and degree bounds. -/
theorem entry_encoding {X W T : Type} [Fintype X] [Fintype W] [Fintype T] (L : Layout X W T)
    (m r : ℕ) (hvol : Fintype.card L.Site ≤ 180000000*(m*r)*(Nat.clog 2 (2*m*r)+3)^3)
    (hdeg : ∀ v : L.Site, (Finset.univ.filter fun e : L.Endpoint => L.incident e = v).card ≤ 3) :
    Nonempty (Entry L ↪ (Fin (38 + 4*Nat.clog 2 (2*m*r)) → Bool)) := by
  classical
  let (v : L.Site) : Fintype {e : L.Endpoint // L.incident e = v} := Fintype.ofFinite _
  have hentry : Fintype.card (Entry L) ≤ 8 * Fintype.card L.Site := by
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _v : L.Site, 8 := by
        apply Finset.sum_le_sum
        intro v _
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype]
        exact (Nat.pow_le_pow_right (by decide : 0 < 2) (hdeg v)).trans_eq (by decide)
      _ = 8 * Fintype.card L.Site := by simp [Nat.mul_comm]
  have bound := hentry.trans ((Nat.mul_le_mul_left _ hvol).trans (entry_address_capacity m r))
  exact ⟨(Fintype.equivFin (Entry L)).toEmbedding.trans
    ((Fin.castLEEmb bound).trans (numberWords _).symm.toEmbedding)⟩

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI
end
end
end

-- CLEAN MODULE OAI.Fused.B0265
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyRAMCode
section
/-!
# The tally stage of the common team evaluator

The frame at public argument zero supplies the ten words in slots 32–41. The
routine first accumulates its verified local record stream, then decodes the
common bit broadcast, verifies the team's row, and writes all global totals.
The same finite table runs at every width and on every team.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM

/-- Slots 32–35 give the local tally base, dimension, record base and record count. -/
def scatterSetup : Code := .block [
  readFrame 48 60 61 32, readFrame 49 60 61 33, readFrame 50 60 61 34,
  readFrame 52 60 61 35, .binary .add 51 52 52, .binary .add 51 50 51,
  .constant 63 1]

/-- Slots 36–38,40 give the input bit address, decoded base, team count, and bit width. -/
def packSetup : Code := .block [
  readFrame 50 60 61 36, readFrame 53 60 61 37, readFrame 51 60 61 38,
  readFrame 54 60 61 33, .binary .mul 51 51 54, readFrame 52 60 61 40, .constant 63 1]

/-- Compute the beginning of the current team's row using its public number in slot 39. -/
def verifySetup : Code := .block [
  readFrame 48 60 61 32, readFrame 49 60 61 33, readFrame 50 60 61 37,
  readFrame 54 60 61 39, .binary .mul 54 54 49, .binary .add 50 50 54,
  .binary .add 49 48 49, .constant 63 1]

/-- Start the column scan at coordinate zero. The final output bank is in slot 41. -/
def aggregateSetup : Code := .block [
  readFrame 49 60 61 33, readFrame 50 60 61 38, readFrame 58 60 61 41,
  readFrame 59 60 61 37, .constant 56 0, .constant 63 1]

/-- The complete fixed native subprogram for the two subtotal vectors. -/
def stage : Code := .block [
  scatterSetup, DiagonalTallyScatter.scatter, packSetup, DiagonalTallyBits.pack,
  verifySetup, verifyRow, aggregateSetup, aggregate]

/-- All tally instructions are deterministic. -/
theorem stage_deterministic : stage.deterministic = true := by decide

/-- Each successful path returns to its caller, where the Fourier reader can use the
computed coordinates. No internal instruction accepts early. -/
theorem stage_withoutAccept : stage.withoutAccept = true := by decide

/-- Distinct RAM histories never multiply the contribution of a valid subtotal row. -/
theorem stage_unique {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s t u : Bank w} {m mt mu : Memory w} {es fs}
    (a : Runs pub macros stage s m es t mt) (b : Runs pub macros stage s m fs u mu) :
    es = fs ∧ t = u ∧ mt = mu := a.unique_of_deterministic stage_deterministic b

/-- A run of the assembled table has exactly its recorded choice tape and trace. -/
theorem stage_execute_iff {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s t : Bank w} {m mt : Memory w} {es} (h : Runs pub macros stage s m es t mt)
    (bits : List (List Bool)) (fs : List (TeamRAM.Event w)) :
    TeamRAM.execute (stage.program.fetch pub macros) ⟨0,s⟩ m bits = some fs ↔
      fs = es ∧ bits = es.map TeamRAM.Event.choices := by
  rw [Code.execute_iff_runs (c := stage) stage_withoutAccept]
  constructor
  · rintro ⟨⟨z,mz,run⟩,rfl⟩
    obtain ⟨rfl,_,_⟩ := stage_unique h run
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨t,mt,h⟩,rfl⟩

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyRAMFrame
section
/-! # The ten public frame words of the tally stage -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM

/-- The fixed directory positions supplying the tally kernels. -/
structure Frame extends TotalsFrame where
  /-- Base of this team's local count array. -/
  localBase : ℕ
  /-- Start of the sparse coordinate/increment record stream. -/
  records : ℕ
  /-- Number of sparse records. -/
  count : ℕ
  /-- First input bit of the subtotal part of the common prefix. -/
  rawBits : ℕ
  /-- Number of this team in the common team order. -/
  team : ℕ
  /-- Number of binary places in each broadcast subtotal. -/
  width : ℕ

/-- Public argument zero identifies the directory. Its ten physical words encode
the addresses and dimensions used by all four fixed fragments. -/
def Frame.resident (f : Frame) {w : ℕ} (pub : Arg → Word w) (m : Memory w) : Prop :=
  let a := (pub 0).val
  (m (a+32)).val = f.localBase ∧ (m (a+33)).val = f.dim ∧ (m (a+34)).val = f.records ∧
  (m (a+35)).val = f.count ∧ (m (a+36)).val = f.rawBits ∧ (m (a+37)).val = f.claims ∧
  (m (a+38)).val = f.teams ∧ (m (a+39)).val = f.team ∧ (m (a+40)).val = f.width ∧
  (m (a+41)).val = f.totals

/-- Sufficient word-address space for the finite directory and every array cursor,
including the one-past-the-end cursor used in a terminating test. -/
def Frame.addressesFit (f : Frame) (w base : ℕ) : Prop :=
  base+41 < 2^w ∧ f.localBase+f.dim < 2^w ∧ f.records+2*f.count < 2^w ∧
    f.rawBits+(f.teams*f.dim)*f.width < 2^w ∧
    f.claims+f.teams*f.dim+f.dim < 2^w ∧ f.totals+f.dim < 2^w ∧
    f.team < f.teams ∧ f.teams < 2^w ∧ f.width ≤ w

private theorem fit_index (f : Frame) {w a : ℕ} (hf : f.addressesFit w a) :
    f.team*f.dim < 2^w ∧ f.claims+f.team*f.dim < 2^w ∧
      f.claims+f.team*f.dim+f.dim < 2^w := by
  obtain ⟨_,_,_,_,hc,_,ht,_,_⟩ := hf
  have hh := Nat.mul_le_mul_right f.dim ht.le
  omega

variable {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (m : Memory w)
  (s : Bank w) (f : Frame)

private abbrev safe (c : Code) (w : ℕ) (pub : Arg → Word w) (m : Memory w) (s : Bank w) :=
  c.safeReadOnly w (readings pub) (readings m) (readings s)

private abbrev result (c : Code) {w : ℕ} (pub : Arg → Word w) (m : Memory w) (s : Bank w) :=
  c.evalNat (readings pub) (readings m) (readings s)

set_option maxRecDepth 3000 in
private theorem scatterSetup_spec (hr : f.resident pub m) (hf : f.addressesFit w (pub 0).val) :
    safe scatterSetup w pub m s ∧
    let t := result scatterSetup pub m s
    t 48 = f.localBase ∧ t 49 = f.dim ∧ t 50 = f.records ∧ t 51 = f.records+2*f.count ∧ t 63 = 1 := by
  obtain ⟨h32,h33,h34,h35,_,_,_,_,_,_⟩ := hr
  obtain ⟨hdir,_,hstop,_,_,_,_,_,_⟩ := hf
  have hw : w ≠ 0 := by intro hw; subst w; simp at hdir
  simp [safe,result,scatterSetup,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,
    addressOpFits,addressOp,readings,Function.update,h32,h33,h34,h35]; omega

/-- Read the directory, calculate the record end pointer, and load the scatter ABI. -/
theorem scatterSetup_runs (hr : f.resident pub m) (hf : f.addressesFit w (pub 0).val) :
    ∃ es t, Runs pub mac scatterSetup s m es t m ∧ traceCost es ≤ scatterSetup.slots ∧
      DiagonalTallyScatter.Loaded t f.localBase f.dim f.records (f.records+2*f.count) := by
  obtain ⟨safe, he⟩ := scatterSetup_spec pub m s f hr hf
  obtain ⟨es,t,r,c,ht⟩ := Code.runReadOnly scatterSetup pub mac m s safe
  refine ⟨es,t,r,c,?_⟩
  change readings t 48 = _ ∧ readings t 49 = _ ∧ readings t 50 = _ ∧ readings t 51 = _ ∧
    readings t 63 = _
  rw [ht]
  exact he

set_option maxRecDepth 3000 in
private theorem packSetup_spec (hr : f.resident pub m) (hf : f.addressesFit w (pub 0).val) :
    safe packSetup w pub m s ∧
    let t := result packSetup pub m s
    t 50 = f.rawBits ∧ t 51 = f.teams*f.dim ∧ t 52 = f.width ∧ t 53 = f.claims ∧ t 63 = 1 := by
  obtain ⟨_,h33,_,_,h36,h37,h38,_,h40,_⟩ := hr
  obtain ⟨hdir,_,_,_,hclaim,_,_,_,_⟩ := hf
  have hw : w ≠ 0 := by intro hw; subst w; simp at hdir
  simp [safe,result,packSetup,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,
    addressOpFits,addressOp,readings,Function.update,h33,h36,h37,h38,h40]; omega

/-- Read the input and output cursors and the fixed-length broadcast encoding. -/
theorem packSetup_runs (hr : f.resident pub m) (hf : f.addressesFit w (pub 0).val) :
    ∃ es t, Runs pub mac packSetup s m es t m ∧ traceCost es ≤ packSetup.slots ∧
      (t 50).val = f.rawBits ∧ (t 51).val = f.teams*f.dim ∧ (t 52).val = f.width ∧
      (t 53).val = f.claims ∧ (t 63).val = 1 := by
  obtain ⟨safe, he⟩ := packSetup_spec pub m s f hr hf
  obtain ⟨es,t,r,c,ht⟩ := Code.runReadOnly packSetup pub mac m s safe
  dsimp only [result] at he
  rw [← ht] at he
  exact ⟨es,t,r,c,he⟩

set_option maxRecDepth 3000 in
private theorem verifySetup_spec (hr : f.resident pub m) (hf : f.addressesFit w (pub 0).val) :
    safe verifySetup w pub m s ∧
    let t := result verifySetup pub m s
    t 48 = f.localBase ∧ t 49 = f.localBase+f.dim ∧ t 50 = f.claims+f.team*f.dim ∧ t 63 = 1 := by
  obtain ⟨h32,h33,_,_,_,h37,_,h39,_,_⟩ := hr
  have h := fit_index f hf
  obtain ⟨hdir,hlocal,_,_,_,_,_,_,_⟩ := hf
  have hw : w ≠ 0 := by intro hw; subst w; simp at hdir
  simp [safe,result,verifySetup,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,
    addressOpFits,addressOp,readings,Function.update,h32,h33,h37,h39]; omega

private theorem eq_word_of_val {n : ℕ} {v : Word w} (h : v.val = n) : v = word w n := by
  subst n
  exact Fin.ext (word_val _ _ v.isLt).symm

/-- The local verifier is positioned on the exact row selected by its public team number. -/
theorem verifySetup_runs (hr : f.resident pub m) (hf : f.addressesFit w (pub 0).val) :
    ∃ es t, Runs pub mac verifySetup s m es t m ∧ traceCost es ≤ verifySetup.slots ∧
      t 48 = word w f.localBase ∧ t 49 = word w (f.localBase+f.dim) ∧
      t 50 = word w (f.claims+f.team*f.dim) ∧ t 63 = 1 := by
  obtain ⟨safe, he⟩ := verifySetup_spec pub m s f hr hf
  obtain ⟨es,t,r,c,ht⟩ := Code.runReadOnly verifySetup pub mac m s safe
  dsimp only [result] at he
  rw [← ht] at he
  exact ⟨es,t,r,c, eq_word_of_val he.1, eq_word_of_val he.2.1,
    eq_word_of_val he.2.2.1, eq_word_of_val he.2.2.2⟩

set_option maxRecDepth 3000 in
private theorem aggregateSetup_spec (hr : f.resident pub m) (hf : f.addressesFit w (pub 0).val) :
    safe aggregateSetup w pub m s ∧
    let t := result aggregateSetup pub m s
    t 49 = f.dim ∧ t 50 = f.teams ∧ t 58 = f.totals ∧ t 59 = f.claims ∧ t 63 = 1 ∧ t 56 = 0 := by
  obtain ⟨_,h33,_,_,_,h37,h38,_,_,h41⟩ := hr
  obtain ⟨hdir,_,_,_,_,_,_,_,_⟩ := hf
  have hw : w ≠ 0 := by intro hw; subst w; simp at hdir
  simp [safe,result,aggregateSetup,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,
    addressOpFits,addressOp,readings,Function.update,h33,h37,h38,h41]; omega

/-- The aggregation reads every team in the same order and stores into the public output bank. -/
theorem aggregateSetup_runs (hr : f.resident pub m) (hf : f.addressesFit w (pub 0).val) :
    ∃ es t, Runs pub mac aggregateSetup s m es t m ∧ traceCost es ≤ aggregateSetup.slots ∧
      f.toTotalsFrame.loaded t ∧ t 56 = 0 := by
  obtain ⟨safe, he⟩ := aggregateSetup_spec pub m s f hr hf
  obtain ⟨es,t,r,c,ht⟩ := Code.runReadOnly aggregateSetup pub mac m s safe
  dsimp only [result] at he
  rw [← ht] at he
  exact ⟨es,t,r,c, ⟨eq_word_of_val he.1, eq_word_of_val he.2.1, eq_word_of_val he.2.2.1,
    eq_word_of_val he.2.2.2.1, eq_word_of_val he.2.2.2.2.1⟩, eq_word_of_val he.2.2.2.2.2⟩

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyRAMTrace
section
/-! # Ordinary ticks in the tally stage

Tally assembly uses neither signed returns, private calls nor branch guesses.
Consequently every genuine tick contributes one positive factor and costs exactly
one tick, including each individual shared word probe.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA

/-- Only ordinary deterministic operations occur on either side of every control branch. -/
def ordinary : Code → Bool
  | .sign _ | .call .. | .choose .. => false
  | .seq a b | .ifLt _ _ a b | .ifEq _ _ a b => ordinary a && ordinary b
  | .whileLt _ _ body => ordinary body
  | _ => true

private def ordinaryInstruction {w : ℕ} {S : Type*} : TeamRAM.Instr w S → Prop
  | .accept | .reject | .localStep _ .plus | .load .. | .store .. => True
  | _ => False

private theorem ordinary_atom {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c : Code} {s t : Bank w} {act bs words sign} (h : ordinary c = true)
    (ha : (c.atom pub mac s).action = some act)
    (hb : (c.atom pub mac s).advance bs words = some (t,sign)) :
    bs = [] ∧ sign = .plus ∧ act.extra = 0 := by
  have ok : ordinaryInstruction (c.atom pub mac s) := by
    cases c <;> try contradiction
    all_goals dsimp only [Code.atom]
    all_goals first | trivial | (split <;> trivial)
  generalize hh : c.atom pub mac s = i at ok ha hb
  cases i with
  | accept | reject => cases ha
  | call | choose => contradiction
  | localStep next z =>
    cases z <;> try contradiction
    cases ha
    cases bs <;> cases words <;> simp [TeamRAM.Instr.advance] at hb
    rcases hb with ⟨rfl,rfl⟩
    exact ⟨rfl,rfl,rfl⟩
  | load | store =>
    cases ha
    cases bs <;> cases words <;> simp [TeamRAM.Instr.advance] at hb
    rename_i tail; cases tail <;> simp at hb
    rcases hb with ⟨rfl,rfl⟩; exact ⟨rfl,rfl,rfl⟩

/-- On any ordinary assembly run, every event costs one native tick and has sign +1. -/
theorem ordinary_run {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c : Code} {s t : Bank w} {m mt : Memory w} {es} (hc : ordinary c = true)
    (r : Runs pub mac c s m es t mt) :
    ∀ e ∈ es, e.choices = [] ∧ e.sign = .plus ∧ e.action.extra = 0 := by
  induction r with
  | atom _ ha hb =>
    obtain ⟨rfl,rfl,hex⟩ := ordinary_atom hc ha hb
    simp [hex]
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hc
    exact fun e he => (List.mem_append.mp he).elim (ih₁ h₁ e) (ih₂ h₂ e)
  | ifEq _ ih | ifLt _ ih =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hc
    have hh := ih (by split <;> assumption)
    intro e he
    rcases List.mem_cons.mp he with rfl | h
    · exact ⟨rfl,rfl,rfl⟩
    · exact hh e h
  | choose => contradiction
  | whileDone => simp [tick,TeamTranscript.Action.extra]
  | whileStep _ _ _ ih₁ ih₂ =>
    intro e he
    rcases List.mem_cons.mp he with rfl | h
    · exact ⟨rfl,rfl,rfl⟩
    · exact (List.mem_append.mp h).elim (ih₁ hc e) (ih₂ hc e)

/-- The chronological trace length equals the full burst-accounting cost on such a run. -/
theorem ordinary_cost {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c : Code} {s t : Bank w} {m mt : Memory w} {es} (hc : ordinary c = true)
    (r : Runs pub mac c s m es t mt) : traceCost es = es.length := by
  have h := ordinary_run hc r
  clear hc r
  induction es with
  | nil => rfl
  | cons e es ih =>
    have he := (h e List.mem_cons_self).2.2
    simp only [traceCost, VPVNP.RAMBuckets.cost, he, Nat.add_zero, List.length_cons]
    change 1+traceCost es = _
    rw [ih (fun x hx => h _ (.tail _ hx))]
    omega

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyBitsPack
section
/-! # Exact native trace and output words of the broadcast decoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyBits

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open DiagonalResidueRAM (word word_val TraceOK)
open VPVNP.TapeWord (value value_lt)

variable {w : ℕ}

/-- Outside the destination interval the final memory agrees with its input. -/
theorem outputMemory_outside (m : Memory w) (d a : ℕ) (xs : List (List Bool))
    (h : a < d ∨ d+xs.length ≤ a) : outputMemory m d xs a = m a := by
  induction xs generalizing d m with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons] at h
    rw [outputMemory, ih _ _ (by omega),Function.update_of_ne (by omega)]

/-- The output word at each coordinate is the decoded little-endian value of exactly
its own `width` bits, including when the width is zero. -/
theorem outputMemory_word (m : Memory w) (d : ℕ) (xs : List (List Bool)) (i : ℕ) (hi : i < xs.length) :
    outputMemory m d xs (d+i) = word w (value xs[i]) := by
  induction xs generalizing m d i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero => simp [outputMemory,outputMemory_outside _ _ _ _ (.inl (Nat.lt_succ_self _))]
    | succ i =>
      have hi' : i < bs.length := by simpa using hi
      simpa [outputMemory,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        ih (Function.update m d (word w (value b))) (d+1) i hi'

/-- The raw value fits without truncation under the checked machine-width condition. -/
theorem outputMemory_word_val (m : Memory w) (d : ℕ) (xs : List (List Bool)) (i : ℕ)
    (hi : i < xs.length) (hfit : xs[i].length ≤ w) :
    (outputMemory m d xs (d+i)).val = value xs[i] := by
  rw [outputMemory_word m d xs i hi]
  exact word_val _ _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide) hfit))

/-- The exact number of ticks through the width guard, setup, and both packing loops. -/
def ticks (count width : ℕ) := widthTicks width + 1 + (count*(8*width+8)+1)

/-- The decoder has linear cost in the number of input bits and output words. -/
theorem ticks_le (count width : ℕ) : ticks count width ≤ 8*count*(width+1)+8 := by
  unfold ticks widthTicks
  split <;> nlinarith

/-- On a disjoint bounded layout and a canonical bit stream the physical instruction
table decodes every broadcast word. Registers outside the documented ABI scratch
are preserved and the event record has no private guesses or sign changes. -/
theorem pack_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (xs : List (List Bool)) {p d width : ℕ} (hp : (s 50).val = p) (hd : (s 53).val = d)
    (hc : (s 51).val = xs.length) (hw : (s 52).val = width) (hone : (s 63).val = 1)
    (hwidth : width ≤ w) (hwords : ∀ b ∈ xs, b.length = width)
    (hfit : p+xs.length*width < 2^w) (hdfit : d+xs.length < 2^w)
    (hsep : p+xs.length*width ≤ d ∨ d+xs.length ≤ p) (hb : WordsAt m p xs) :
    ∃ es t, Runs pub mac pack s m es t (outputMemory m d xs) ∧
      TraceOK es [] (ticks xs.length width) ∧ Preserves scratch s t ∧
      (t 50).val = p+xs.length*width ∧ (t 53).val = d+xs.length := by
  obtain ⟨es,t,guard,ht,hp₁⟩ := widthGuard_runs pub mac s m hone (hw ▸ hwidth)
  let u := Function.update t (54 : Reg) (0 : Word w)
  have init : Runs pub mac (.constant 54 0) t m [tick w] u m := Runs.localStep _ rfl rfl
  have hu (j : Reg) (h : j ∉ [54,60,61]) : u j = s j := by
    simp at h
    simp [u,h,hp₁ j (by simp [h])]
  obtain ⟨fs,z,run,hfs,hp₂,hz,hz'⟩ := wordsLoop_runs pub mac u m xs
    ((congrArg Fin.val (hu 50 (by decide))).trans hp) ((congrArg Fin.val (hu 53 (by decide))).trans hd)
    (i := 0) (by simp [u]) ((congrArg Fin.val (hu 51 (by decide))).trans hc)
    ((congrArg Fin.val (hu 52 (by decide))).trans hw) ((congrArg Fin.val (hu 63 (by decide))).trans hone)
    (Nat.zero_add _) hwords hfit hdfit hsep hb
  refine ⟨_,z,.seq guard (.seq init run),?_,?_,hz,hz'⟩
  · have h₁ : TraceOK [tick w] [] 1 := by simp [TraceOK,tick]
    simpa [ticks,hw,Nat.add_assoc] using ht.append (h₁.append hfs)
  · intro j hj
    apply (hp₂ j hj).trans
    apply hu
    simp [scratch] at hj
    simp [hj]

/-- Native acceptance at any choice tape is unique for a returning pack execution. -/
theorem pack_execute_iff {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s m es t mt}
    (h : Runs pub mac pack s m es t mt) (bits : List (List Bool)) (fs : List (TeamRAM.Event w)) :
    TeamRAM.execute (pack.program.fetch pub mac) ⟨0,s⟩ m bits = some fs ↔
      fs = es ∧ bits = es.map TeamRAM.Event.choices := by
  rw [Code.execute_iff_runs (c := pack) (by decide)]
  constructor
  · rintro ⟨⟨z,mz,run⟩,rfl⟩
    obtain ⟨rfl,_,_⟩ := h.unique_of_deterministic (by decide) run
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨t,mt,h⟩,rfl⟩

end DiagonalTallyBits

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyRAMStage
section
/-! # Linked execution of the complete distributed tally stage

The only comparison with the candidate common prefix is the check of the current
team's own row. Every entry of the global output is computed from that prefix. Once
all teams pass their checks, the broadcast therefore has one possible value.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

variable {w : ℕ}

/-- The encoded subtotal proposed at a «given» team and coordinate. -/
def claimWord (f : Frame) (xs : List (List Bool)) (i j : ℕ) : Word w :=
  word w (VPVNP.TapeWord.value (xs[j+f.dim*i]?.getD []))

/-- The directory and input words immediately before and after decoding the broadcast. -/
structure Input {w : ℕ} (f : Frame) (pub : Arg → Word w) (m : Memory w)
    (rs : List (ℕ × ℕ)) (xs : List (List Bool)) : Prop where
  /-- All pointers and dimensions including end sentinels fit. -/
  fits : f.addressesFit w (pub 0).val
  /-- The original directory. -/
  initialFrame : f.resident pub m
  /-- The sparse record stream occupies its prescribed interval. -/
  recordsAt : DiagonalTallyScatter.RecordsAt m f.records rs
  /-- The record count agrees with the installed frame. -/
  recordCount : rs.length = f.count
  /-- Every coordinate is in the combined tally bank. -/
  coords : ∀ r ∈ rs, r.1 < f.dim
  /-- No partial sum wraps at any physical counter address. -/
  sumsFit : ∀ a, (m a).val + DiagonalTallyScatter.incrementAt f.localBase a rs < 2^w
  /-- Scatter does not overwrite its yet-unread records. -/
  separate : DiagonalTallyScatter.Separate f.localBase f.dim f.records (f.records+2*f.count)
  /-- The scalar directory remains readable after the local updates. -/
  afterLocalFrame : f.resident pub (DiagonalTallyScatter.after f.localBase rs m)
  /-- The bit stream of common, fixed-width subtotal words remains readable after scatter. -/
  bitsAt : DiagonalTallyBits.WordsAt (DiagonalTallyScatter.after f.localBase rs m) f.rawBits xs
  /-- The broadcast has one word for every team and coordinate. -/
  claimCount : xs.length = f.teams*f.dim
  /-- Every subtotal has its exact fixed binary length. -/
  wordLengths : ∀ b ∈ xs, b.length = f.width
  /-- The raw and decoded intervals do not overlap. -/
  packSeparate : f.rawBits+(f.teams*f.dim)*f.width ≤ f.claims ∨
    f.claims+f.teams*f.dim ≤ f.rawBits
  /-- The scalar directory is readable at both final subroutines. -/
  decodedFrame : f.resident pub (DiagonalTallyBits.outputMemory (DiagonalTallyScatter.after f.localBase rs m) f.claims xs)
  /-- The global output follows the decoded claim array. -/
  totalsSeparate : f.claims+f.dim*f.teams ≤ f.totals
  /-- The decoded subtotal words are separate from the local count bank. -/
  localSeparate : f.localBase+f.dim ≤ f.claims ∨ f.claims+f.teams*f.dim ≤ f.localBase

/-- The linked routine returns after the four directory reads and the sparse
update, bit decode, one row check, and all column sums. -/
def costBound (f : Frame) : ℕ :=
  scatterSetup.slots + packSetup.slots + verifySetup.slots + aggregateSetup.slots +
    (13*f.count+3) + (8*(f.teams*f.dim)*(f.width+1)+8) + (6*f.dim+1) +
    ((5*f.teams+8)*f.dim+1)

/-- Every encoded word appears at its prescribed rectangular address in the decoded memory. -/
theorem contains_claimWord (f : Frame) (xs : List (List Bool)) (m : Memory w)
    (hx : xs.length = f.teams*f.dim) :
    f.toTotalsFrame.contains (claimWord f xs) (DiagonalTallyBits.outputMemory m f.claims xs) := by
  intro i hi j hj
  have hj' : j+f.dim*i < xs.length := by
    rw [hx, Nat.mul_comm f.teams f.dim]
    have h := Nat.mul_le_mul_left f.dim (Nat.succ_le_of_lt hi)
    rw [Nat.mul_succ] at h
    omega
  rw [Nat.add_assoc, DiagonalTallyBits.outputMemory_word _ _ _ _ hj']
  simp [claimWord, List.getElem?_eq_getElem hj']

/-- The actual linked table has a positive, choice-free path for a valid assignment
and a broadcast agreeing with its own row. At the output it has written precisely the
sums of the individual decoded subtotal words. -/
theorem stage_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : Frame) (rs : List (ℕ × ℕ)) (xs : List (List Bool))
    (h : Input f pub m rs xs)
    (hm : ∀ j < f.dim, DiagonalTallyScatter.after f.localBase rs m (f.localBase+j) =
      claimWord f xs f.team j) :
    let packed := DiagonalTallyBits.outputMemory (DiagonalTallyScatter.after f.localBase rs m) f.claims xs
    ∃ es t, Runs pub mac stage s m es t (writeTotals f.toTotalsFrame
        (fun j => ∑ i : Fin f.teams, claimWord f xs i.val j) packed 0 f.dim) ∧
      traceCost es ≤ costBound f ∧ ∀ e ∈ es, e.choices = [] ∧ e.sign = .plus ∧ e.action.extra = 0 := by
  let localMem := DiagonalTallyScatter.after f.localBase rs m
  let packed := DiagonalTallyBits.outputMemory localMem f.claims xs
  have hh := h.fits
  obtain ⟨dir,localFit,recordFit,rawFit,claimFit,totalFit,teamFit,teamsFit,widthFit⟩ := hh
  obtain ⟨a,s₁,r₁,c₁,loaded⟩ := scatterSetup_runs pub mac m s f h.initialFrame h.fits
  obtain ⟨b,s₂,r₂,_,_,c₂⟩ := DiagonalTallyScatter.scatter_runs pub mac s₁ m rs loaded (by rw [h.recordCount])
    localFit.le h.separate h.recordsAt h.coords h.sumsFit
  obtain ⟨c,s₃,r₃,c₃,p₅₀,p₅₁,p₅₂,p₅₃,p₆₃⟩ := packSetup_runs pub mac localMem s₂ f h.afterLocalFrame h.fits
  obtain ⟨d,s₄,r₄,c₄,_,_,_⟩ := DiagonalTallyBits.pack_runs pub mac s₃ localMem xs p₅₀ p₅₃
    (p₅₁.trans h.claimCount.symm) p₅₂ p₆₃ widthFit h.wordLengths
    (h.claimCount ▸ rawFit) (by rw [h.claimCount]; omega)
    (h.claimCount ▸ h.packSeparate) h.bitsAt
  obtain ⟨e,s₅,r₅,c₅,h₄₈,h₄₉,h₅₀,h₆₃⟩ := verifySetup_runs pub mac packed s₄ f h.decodedFrame h.fits
  have table := contains_claimWord f xs localMem h.claimCount
  have indexFit := Nat.mul_le_mul_right f.dim (Nat.succ_le_of_lt teamFit)
  rw [Nat.succ_mul] at indexFit
  obtain ⟨g,s₆,r₆,c₆,_,_,_,_⟩ := verifyRow_runs (pub := pub) (macros := mac) f.dim f.localBase
    (f.claims+f.team*f.dim) s₅ packed localFit (by omega) h₄₈ h₄₉ h₅₀ h₆₃ (by
      intro j hj
      have outside : f.localBase+j < f.claims ∨ f.claims+xs.length ≤ f.localBase+j := by
        rw [h.claimCount]
        rcases h.localSeparate with h | h <;> omega
      have he := DiagonalTallyBits.outputMemory_outside localMem f.claims (f.localBase+j) xs outside
      have hx := table f.team teamFit j hj
      exact he.trans ((hm j hj).trans (by simpa [Nat.mul_comm, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using hx.symm)))
  obtain ⟨k,s₇,r₇,c₇,hf,hj⟩ := aggregateSetup_runs pub mac packed s₆ f h.decodedFrame h.fits
  obtain ⟨l,t,r₈,c₈,_,_⟩ := aggregate_runs (pub := pub) (macros := mac) f.toTotalsFrame
    ⟨by simpa [Nat.mul_comm] using claimFit,totalFit,teamsFit⟩ h.totalsSeparate
    (claimWord f xs) 0 f.dim (Nat.zero_add _) s₇ packed hf (by simpa using hj) table
  have run := r₁.seq (r₂.seq (r₃.seq (r₄.seq (r₅.seq (r₆.seq (r₇.seq r₈))))))
  refine ⟨_,t,run, ?_, ordinary_run (show ordinary stage = true by decide) run⟩
  simp only [traceCost,VPVNP.RAMBuckets.cost_append]
  change traceCost a + (traceCost b + (traceCost c + (traceCost d + (traceCost e +
    (traceCost g + (traceCost k + traceCost l)))))) ≤ _
  rw [ordinary_cost (by decide) r₂, ordinary_cost (by decide) r₄, ordinary_cost (by decide) r₆,
    ordinary_cost (by decide) r₈, c₂.1, c₄.1, c₆.1, c₈.1, h.claimCount,h.recordCount]
  have hx := DiagonalTallyBits.ticks_le (f.teams*f.dim) f.width
  unfold costBound
  omega

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalResidueRAMPayload
section
/-! # The finite payload of gate records, public operands, and query addresses -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA

variable {w u v k : ℕ}

/-- The six word operands consumed by the fixed entry evaluator. -/
def headerWords (w : ℕ) (d : Frame) : List (Word w) :=
  [word w d.gates,word w d.guesses,word w d.advice,word w d.base,word w d.output,word w d.query]

/-- The single packed literal payload: frame words, gate records, gather addresses. -/
def payload (w base start : ℕ) (c : Circuit (Fin u ⊕ Fin v) k) (src : Fin u → ℕ) : List (Word w) :=
  headerWords w (frame base (start+6) c) ++
    adviceData (List.ofFn (rows base c.program)) ++ List.ofFn (word w ∘ src)

/-- Literal length is independent of query values and private guesses. -/
theorem payload_length (base start : ℕ) (c : Circuit (Fin u ⊕ Fin v) k) (src : Fin u → ℕ) :
    (payload w base start c src).length = 6+3*k+u := by
  simp [payload,headerWords,adviceData_length]; omega

/-- All words are present in memory at successive addresses. -/
def Words (m : Memory w) (start : ℕ) (xs : List (Word w)) : Prop :=
  ∀ i : Fin xs.length, m (start+i.val) = xs[i.val]

/-- Split a contiguous word array at the known first-block length. -/
theorem Words.append {m : Memory w} {start : ℕ} {xs ys : List (Word w)}
    (h : Words m start (xs++ys)) : Words m start xs ∧ Words m (start+xs.length) ys := by
  constructor
  · intro i
    exact (h ⟨i.val,by simp; omega⟩).trans (List.getElem_append_left i.isLt)
  · intro i
    have hx := h ⟨xs.length+i.val, by simp⟩
    simpa [Nat.add_assoc,List.getElem_append_right] using hx

/-- The bit packing routine reproduces the original word array. -/
theorem words_after_pack (m : Memory w) (start : ℕ) (xs : List (Word w)) :
    Words (DiagonalTallyBits.outputMemory m start (xs.map BurstRAM.wordBits)) start xs := by
  intro i
  rw [DiagonalTallyBits.outputMemory_word m start _ i.val (by simp), List.getElem_map,
    TapeWord.value_wordBits]
  exact Fin.ext (word_val w _ xs[i.val].isLt)

/-- The advised words split into a valid six-word header, the circuit's
three-word records, and the address of each public bit. -/
theorem payload_parts {m : Memory w} {base start : ℕ} {c : Circuit (Fin u ⊕ Fin v) k}
    {src : Fin u → ℕ} (h : Words m start (payload w base start c src)) :
    Words m start (headerWords w (frame base (start+6) c)) ∧ hasAdvice m base (start+6) c ∧
      (∀ i, m (start+6+3*k+i.val) = word w (src i)) := by
  obtain ⟨h₁,hs⟩ := h.append
  obtain ⟨hh,hg⟩ := h₁.append
  refine ⟨hh,hg,?_⟩
  intro i
  have h' := hs ⟨i.val, by simp⟩
  simp [headerWords,adviceData_length] at h'
  convert h' using 2; omega

/-- The list of address/bit pairs is independent of private branch choices. -/
def pairs (src : Fin u → ℕ) (x : Fin u → Bool) : List (ℕ × Bool) :=
  List.ofFn (fun i => (src i,x i))

/-- Reconstruct the semantic source-list contract from real memory words. -/
theorem sourcesAt_of_words (m : Memory w) (ip : ℕ) (xs : List (ℕ × Bool))
    (ha : Words m ip (xs.map (word w ∘ Prod.fst)))
    (hb : ∀ t ∈ xs, t.1 < 2^w ∧ m t.1 = wordBit w t.2) : sourcesAt m ip xs := by
  induction xs generalizing ip with
  | nil => trivial
  | cons t ts ih =>
    obtain ⟨a,b⟩ := t
    have h₀ := ha ⟨0,by simp⟩
    have h := hb (a,b) (by simp)
    refine ⟨by simpa using h₀,h.1,h.2,ih (ip+1) ?_ (fun t ht => hb _ (by simp [ht]))⟩
    intro i
    have h' := ha ⟨i.val+1,by simpa using i.isLt⟩
    simpa [Nat.add_assoc,Nat.add_comm 1] using h'

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.GeometryAdviceStripe
section
/-! # Distributed geometry advice in the processors' actual literal fields

Bits of the geometry circuit are stored consecutively in a fixed stripe of each
processor literal. The finite RAM table reads only the occupied prefix of these
stripes. Its destination is a dense sequence of bit words for the shared gate reader.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvice

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Runtime locations and public sizes of the striped advice. -/
structure Stripe where
  /-- Offset of the geometry bits within each processor's literal. -/
  offset : ℕ
  /-- Bits reserved per processor. -/
  width : ℕ
  /-- First dense scratch address. -/
  dense : ℕ
  /-- Total number of native words in the encoded advice. -/
  words : ℕ

/-- Public scalar arguments are actual shared-memory words in the extended frame. -/
def Stripe.At (a : Stripe) (w : ℕ) (pub : Arg → ℕ) (mem : ℕ → ℕ) : Prop :=
  frameField pub mem 96 = a.offset ∧ frameField pub mem 97 = a.width ∧
    frameField pub mem 98 = a.dense ∧ frameField pub mem 100 = a.words ∧ frameField pub mem 101 = w

/-- Source word for the `i`-th bit of the serialized geometry advice. -/
def Stripe.src (a : Stripe) (stride i : ℕ) := i/a.width*stride+a.offset+i%a.width

/-- Source and destination fit the real physical processor fields and memory word. -/
structure Stripe.Fits (a : Stripe) (f : BroadcastFrame) (w frame : ℕ) : Prop where
  /-- Nonempty stripe for Euclidean division. -/
  positive : 0 < a.width
  /-- The literal prefix of each processor contains its assigned stripe. -/
  literal : a.offset+a.width ≤ f.literal
  /-- Only initialized source bits are read. -/
  capacity : a.words*w ≤ f.processors*a.width
  /-- Dense storage is disjoint from physical input and the extended frame. -/
  afterFrame : frame+112 ≤ a.dense
  /-- The dense end sentinel fits the machine word. -/
  denseFit : a.dense+a.words*w < 2^w

/-- Every requested bit is in the literal of the indicated processor. -/
theorem Stripe.src_lt {a : Stripe} {f : BroadcastFrame} {w b i : ℕ} (h : a.Fits f w b)
    (hi : i < a.words*w) : a.src f.stride i < f.processors*f.stride := by
  have hp := (Nat.div_lt_iff_lt_mul h.positive).mpr (hi.trans_le h.capacity)
  have hh := Nat.mul_le_mul_right f.stride (show i/a.width+1 ≤ f.processors from hp)
  have hj := Nat.mod_lt i h.positive
  have hl := h.literal
  have hstride : f.literal ≤ f.stride := by unfold BroadcastFrame.stride; omega
  rw [Nat.succ_mul] at hh
  unfold src; omega

/-- Read geometry locations and form the processor stride and occupied bit count. -/
def beginStripe : Code := .block [
  .constant 0 0,.constant 1 1,.constant 17 2,
  readFrame 2 62 63 1,readFrame 3 62 63 2,readFrame 4 62 63 3,readFrame 5 62 63 4,
  readFrame 6 62 63 96,readFrame 7 62 63 97,readFrame 8 62 63 98,
  readFrame 9 62 63 100,readFrame 10 62 63 101,
  .binary .sub 11 2 1,.binary .mul 11 11 5,.binary .mul 16 4 17,.binary .add 11 16 11,
  .binary .mul 12 9 10,.copy 13 0]

/-- Decode the source processor and bit offset, copy the actual word, and advance. -/
def copyStripeBit : Code := .block [
  .binary .div 14 13 7,.binary .mul 14 14 11,.binary .add 14 14 6,
  .binary .mod 15 13 7,.binary .add 14 14 15,.load 16 14,
  .binary .add 15 8 13,.store 15 16,.binary .add 13 13 1]

/-- Fixed table, independent of the graph, its profiles and its Boolean circuit. -/
def readStripe : Code := .seq beginStripe (.whileLt 13 12 copyStripeBit)

/-- Memory after the first `n` geometry-advice bits have been copied. -/
def Stripe.image (a : Stripe) (stride : ℕ) {α : Type*} (m : ℕ → α) (n j : ℕ) : α :=
  if a.dense ≤ j ∧ j-a.dense < n then m (a.src stride (j-a.dense)) else m j

/-- Read the deinterleaved bit from its dense position. -/
theorem Stripe.image_at {a : Stripe} {stride n i : ℕ} {α : Type*} (m : ℕ → α) (hi : i<n) :
    a.image stride m n (a.dense+i) = m (a.src stride i) := by simp [image,hi]

/-- Other words survive the entire advice-copy prefix. -/
theorem Stripe.image_outside {a : Stripe} {stride n j : ℕ} {α : Type*} (m : ℕ → α)
    (h : j < a.dense ∨ a.dense+n ≤ j) : a.image stride m n j = m j := by
  simp [image, show ¬ (a.dense ≤ j ∧ j-a.dense<n) by omega]

private theorem image_succ (a : Stripe) (stride n : ℕ) {α : Type*} (m : ℕ → α) :
    Function.update (a.image stride m n) (a.dense+n) (m (a.src stride n)) = a.image stride m (n+1) := by
  funext j
  by_cases he : j = a.dense+n
  · subst j
    simp [Stripe.image]
  · rw [Function.update_of_ne he]
    unfold Stripe.image
    split_ifs <;> first | rfl | omega

private structure State (a : Stripe) (stride w : ℕ) (m : ℕ → ℕ) (i : ℕ) (z : NatState) : Prop where
  one : z.reg 1 = 1
  offset : z.reg 6 = a.offset
  width : z.reg 7 = a.width
  dest : z.reg 8 = a.dense
  strideEq : z.reg 11 = stride
  count : z.reg 12 = a.words*w
  cursor : z.reg 13 = i
  mem : z.mem = a.image stride m i

private theorem read_fit {w : ℕ} (d : Reg) (field : Word 8) (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (s : Reg → ℕ) : (readFrame d 62 63 field).safeReadOnly w pub mem s ↔ pub 0 + field.val < 2^w := by
  simp (config := { decide := true }) [readFrame,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits]
  omega

private theorem setup_run {w : ℕ} (a : Stripe) (f : BroadcastFrame) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) (frame : f.At (readings pub) (readings m))
    («given» : a.At w (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (space : a.Fits f w (pub 0).val) :
    BoundedRun pub mac beginStripe s m beginStripe.slots (State a f.stride w (readings m) 0) := by
  obtain ⟨_,R,r,lit,link,_,_⟩ := frame
  obtain ⟨o,b,d,c,v⟩ := «given»
  have frameRoom : readings pub 0+101 < 2^w := by change (pub 0).val+101 < _; have := space.afterFrame; have := space.denseFit; omega
  have sr : 2*f.literal+(f.teams-1)*f.link < 2^w :=
    (Nat.le_mul_of_pos_left f.stride fit.procs).trans_lt (fit.input.trans_lt (pub 0).isLt)
  have hw : w ≠ 0 := by rintro rfl; simp at frameRoom
  have safe : beginStripe.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := { decide := true }) [beginStripe,Code.block,Code.safeReadOnly,Code.evalNat,
      read_fit,readFrameFixed,addressOpFits,addressOp,R,lit,link,c,v,hw]
    have := fit.three
    have := space.denseFit
    omega
  obtain ⟨es,z,run,ct,hz⟩ := beginStripe.runReadOnly pub mac m s safe
  refine ⟨es,z,m,run,ct,?_⟩
  constructor
  case mem => funext i; simp [Stripe.image,NatState.ofWords]
  all_goals
    change readings z _ = _
    rw [hz]
    simp (config := {decide := true}) [beginStripe,Code.block,Code.evalNat,readFrameFixed,addressOp,
      BroadcastFrame.stride,R,lit,link,o,b,d,c,v,Nat.mul_comm]

private theorem copy_run {w : ℕ} (a : Stripe) (f : BroadcastFrame) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (original : ℕ → ℕ) (fit : f.Fits w (pub 0).val)
    (space : a.Fits f w (pub 0).val) (i : ℕ) (hi : i<a.words*w) (s : Bank w) (m : Memory w)
    (h : State a f.stride w original i (.ofWords s m)) :
    BoundedRun pub mac copyStripeBit s m copyStripeBit.slots (State a f.stride w original (i+1)) := by
  let z := NatState.ofWords s m
  change State a f.stride w original i z at h
  obtain ⟨hone,hoff,hb,hd,hs,hn,hi',hm⟩ := h
  have before := (a.src_lt space hi).trans_le fit.input
  have atSource : z.mem (a.src f.stride i) = original (a.src f.stride i) :=
    (congrFun hm _).trans (a.image_outside original (Or.inl (by have := space.afterFrame; omega)))
  have srcRoom := lt_trans before (pub 0).isLt
  have destRoom := space.denseFit
  have safe : copyStripeBit.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [copyStripeBit,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,hi',hs,hoff,hb,hd,hone,space.positive]
    dsimp only [Stripe.src] at srcRoom
    omega
  apply (copyStripeBit.runFixed pub mac s m safe).mono le_rfl
  intro z' hz
  rw [hz]
  change State a f.stride w original (i+1) (copyStripeBit.fixedEval (readings pub) z)
  constructor
  case mem =>
    simp (config := {decide := true}) [copyStripeBit,Code.block,Code.fixedEval,Code.evalNat,addressOp,
      hi',hs,hoff,hb,hd]
    change Function.update z.mem (a.dense+i) (z.mem (a.src f.stride i)) = _
    rw [atSource,hm,image_succ]
  all_goals
    simp (config := {decide := true}) [copyStripeBit,Code.block,Code.fixedEval,Code.evalNat,addressOp,
      hi',hs,hoff,hb,hd,hone,hn]

/-- A caller with a different startup frame can reuse the same native stripe loop.
The seven registers give unit, offset, stripe width, dense base, processor stride,
bit count and the initial zero index. -/
theorem copyStripeLoop_runs {w : ℕ} (a : Stripe) (f : BroadcastFrame) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) (fit : f.Fits w (pub 0).val)
    (space : a.Fits f w (pub 0).val) (one : (s 1).val = 1) (off : (s 6).val = a.offset)
    (width : (s 7).val = a.width) (dst : (s 8).val = a.dense) (stride : (s 11).val = f.stride)
    (count : (s 12).val = a.words*w) (zero : (s 13).val = 0) :
    ∃ es z, Runs pub mac (.whileLt 13 12 copyStripeBit) s m es z (a.image f.stride m (a.words*w)) ∧
      traceCost es ≤ (a.words*w)*(copyStripeBit.slots+1)+1 := by
  let I := State a f.stride w (readings m)
  have init : I 0 (.ofWords s m) := ⟨one,off,width,dst,stride,count,zero,by
    funext i; simp [Stripe.image,NatState.ofWords]⟩
  obtain ⟨es,z,mz,run,ct,h⟩ := run_counted_loop pub mac 13 12 copyStripeBit (a.words*w) copyStripeBit.slots I
    (fun _ _ h => ⟨h.cursor,h.count⟩) (fun i hi => copy_run a f pub mac _ fit space i hi) 0 (Nat.zero_le _) s m init
  have out : mz = a.image f.stride m (a.words*w) := by
    funext i
    apply Fin.ext
    simpa only [NatState.ofWords,readings,Stripe.image,apply_ite Fin.val] using congrFun h.mem i
  exact ⟨es,z,out ▸ run,by simpa only [Nat.sub_zero] using ct⟩

/-- Actual word loads deinterleave the complete serialized advice with nine ordinary
instructions and one loop guard per bit. The postcondition gives every memory word. -/
theorem readStripe_runs {w : ℕ} (a : Stripe) (f : BroadcastFrame) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) (frame : f.At (readings pub) (readings m))
    («given» : a.At w (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (space : a.Fits f w (pub 0).val) :
    ∃ es t, Runs pub mac readStripe s m es t (a.image f.stride m (a.words*w)) ∧
      traceCost es ≤ beginStripe.slots+(a.words*w)*(copyStripeBit.slots+1)+1 := by
  obtain ⟨es,t,mt,setup,ct,h⟩ := setup_run a f pub mac s m frame «given» fit space
  have same : mt = m := by
    funext j
    apply Fin.ext
    simpa only [NatState.ofWords,readings,Stripe.image,Nat.not_lt_zero,and_false,ite_false] using congrFun h.mem j
  subst mt
  obtain ⟨fs,z,loop,ft⟩ := copyStripeLoop_runs a f pub mac t m fit space h.one h.offset h.width h.dest
    h.strideEq h.count h.cursor
  refine ⟨_,z,setup.seq loop,?_⟩
  rw [show traceCost (es++fs) = traceCost es+traceCost fs from VPVNP.RAMBuckets.cost_append ..]
  omega

end GeometryAdvice

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyRAMAcceptance
section
/-!
# Returning from the tally validator forces the claimed row

This is the converse to the constructed run. It uses the actual deterministic prefixes of
the emitted table, so a false claim cannot contribute a second successful continuation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

theorem seq_tail {a b : Code} {s u z : Bank w} {m mu mz : Memory w} {es fs}
    (ra : Runs pub mac a s m es u mu) (hd : a.deterministic = true)
    (r : Runs pub mac (.seq a b) s m fs z mz) : ∃ gs, Runs pub mac b u mu gs z mz := by
  cases r with
  | atom h _ _ => cases h
  | seq first second =>
    obtain ⟨_,rfl,rfl⟩ := ra.unique_of_deterministic hd first
    exact ⟨_,second⟩

/-- A successful run on a well-formed input forces agreement of all coordinates
in this team's claimed row with its true local increments. -/
theorem stage_sound (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : Frame) (rs : List (ℕ × ℕ)) (xs : List (List Bool))
    (h : Input f pub m rs xs) {es t mt} (r : Runs pub mac stage s m es t mt) :
    ∀ j < f.dim, DiagonalTallyScatter.after f.localBase rs m (f.localBase+j) =
      claimWord f xs f.team j := by
  let localMem := DiagonalTallyScatter.after f.localBase rs m
  let packed := DiagonalTallyBits.outputMemory localMem f.claims xs
  obtain ⟨_,localFit,_,rawFit,claimFit,_,teamFit,_,widthFit⟩ := h.fits
  obtain ⟨_,s₁,r₁,_,loaded⟩ := scatterSetup_runs pub mac m s f h.initialFrame h.fits
  obtain ⟨_,s₂,r₂,_,_,_⟩ := DiagonalTallyScatter.scatter_runs pub mac s₁ m rs loaded
    (by rw [h.recordCount]) localFit.le h.separate h.recordsAt h.coords h.sumsFit
  obtain ⟨_,s₃,r₃,_,p₅₀,p₅₁,p₅₂,p₅₃,p₆₃⟩ := packSetup_runs pub mac localMem s₂ f h.afterLocalFrame h.fits
  obtain ⟨_,s₄,r₄,_,_,_,_⟩ := DiagonalTallyBits.pack_runs pub mac s₃ localMem xs p₅₀ p₅₃
    (p₅₁.trans h.claimCount.symm) p₅₂ p₆₃ widthFit h.wordLengths
    (h.claimCount ▸ rawFit) (by rw [h.claimCount]; omega)
    (h.claimCount ▸ h.packSeparate) h.bitsAt
  obtain ⟨_,s₅,r₅,_,h48,h49,h50,h63⟩ := verifySetup_runs pub mac packed s₄ f h.decodedFrame h.fits
  obtain ⟨_,rt₁⟩ := seq_tail r₁ (by decide) r
  obtain ⟨_,rt₂⟩ := seq_tail r₂ (by decide) rt₁
  obtain ⟨_,rt₃⟩ := seq_tail r₃ (by decide) rt₂
  obtain ⟨_,rt₄⟩ := seq_tail r₄ (by decide) rt₃
  obtain ⟨_,rt₅⟩ := seq_tail r₅ (by decide) rt₄
  cases rt₅ with
  | atom h _ _ => cases h
  | seq check _ =>
    have hIndex := Nat.mul_le_mul_right f.dim (Nat.succ_le_of_lt teamFit)
    rw [Nat.succ_mul] at hIndex
    have sound := verifyRow_sound (pub := pub) (macros := mac) f.dim f.localBase
      (f.claims+f.team*f.dim) s₅ packed localFit (by omega) h48 h49 h50 h63 check
    intro j hj
    have outside : f.localBase+j < f.claims ∨ f.claims+xs.length ≤ f.localBase+j := by
      rw [h.claimCount]
      rcases h.localSeparate with h | h <;> omega
    have left := DiagonalTallyBits.outputMemory_outside localMem f.claims (f.localBase+j) xs outside
    have right := contains_claimWord f xs localMem h.claimCount f.team teamFit j hj
    exact left.symm.trans ((sound j hj).trans (by
      simpa [Nat.mul_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using right))

/-- The fixed native table has an accepting choice tape exactly for matching claims. -/
theorem stage_accepts_iff (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : Frame) (rs : List (ℕ × ℕ)) (xs : List (List Bool))
    (h : Input f pub m rs xs) :
    (∃ bits es, TeamRAM.execute (stage.program.fetch pub mac) ⟨0,s⟩ m bits = some es) ↔
      ∀ j < f.dim, DiagonalTallyScatter.after f.localBase rs m (f.localBase+j) =
        claimWord f xs f.team j := by
  constructor
  · rintro ⟨bits,es,run⟩
    obtain ⟨⟨t,mt,hr⟩,_⟩ := (Code.execute_iff_runs (c := stage) stage_withoutAccept).mp run
    exact stage_sound pub mac s m f rs xs h hr
  · intro hm
    obtain ⟨es,t,run,_,_⟩ := stage_runs pub mac s m f rs xs h hm
    exact ⟨_,_,(stage_execute_iff run _ _).mpr ⟨rfl,rfl⟩⟩

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyUnpack
section
/-! # Bit serialization of the global tally words

The Fourier query circuit consumes one word per Boolean input. A fixed loop takes
the quotient and remainder of the output offset by the bit width, reads the named
counter, then shifts and masks it. The least significant bit occupies offset zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyUnpack

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM

/-- Select the source word and digit corresponding to the current output offset. -/
def selectBit : Code := .block [.binary .div 54 52 49, .binary .mod 55 52 49,
  .binary .add 54 48 54, .load 56 54, .binary .add 57 50 52]

/-- Read the selected bit using one shift and one mask, then write it. -/
def storeBit : Code := .block [.binary .shiftRight 56 56 55, .binary .bitAnd 56 56 63,
  .store 57 56, .binary .add 52 52 63]

/-- One iteration has a fixed instruction count. -/
def body : Code := .seq selectBit storeBit

/-- Flatten the coordinate-major, little-endian bit array. Registers 48,49,50,51,52
hold the source base, bit width, destination base, total bit count, and current offset. -/
def unpack : Code := .whileLt 52 51 body

variable {w : ℕ}

/-- The chosen word, its bit width, and both physical memory intervals. -/
structure Frame where
  /-- Word address of the first input tally. -/
  src : ℕ
  /-- Bit width to be supplied per coordinate. -/
  width : ℕ
  /-- Word address of the first Boolean output bit. -/
  dst : ℕ
  /-- Number of coordinates times the bit width. -/
  total : ℕ

/-- Registers fixed throughout the loop. -/
def Frame.loaded (f : Frame) (s : Bank w) : Prop :=
  (s 48).val = f.src ∧ (s 49).val = f.width ∧ (s 50).val = f.dst ∧
    (s 51).val = f.total ∧ (s 63).val = 1

/-- In-bounds disjoint layout, including the final sentinel. -/
def Frame.fits (f : Frame) (w : ℕ) : Prop :=
  0 < f.width ∧ f.width ≤ w ∧ f.src+f.total/f.width+1 < 2^w ∧ f.dst+f.total < 2^w ∧
    (f.src+f.total/f.width+1 ≤ f.dst ∨ f.dst+f.total ≤ f.src)

/-- Bit at a flattened coordinate of the output array, expressed in the original memory. -/
def Frame.digit (f : Frame) (m : Memory w) (i : ℕ) : Bool :=
  (m (f.src+i/f.width)).val.testBit (i%f.width)

private theorem storedBit_value (a b one : Word w) (hb : b.val < w) (ho : one.val = 1) :
    BinaryOp.bitAnd.eval (BinaryOp.shiftRight.eval a b) one =
      word w ((a.val.testBit b.val).toNat) := by
  have hd : (a.val >>> b.val) < 2^w :=
    (by rw [Nat.shiftRight_eq_div_pow]; exact (Nat.div_le_self ..).trans_lt a.isLt)
  rw [Nat.shiftRight_eq_div_pow] at hd
  simp only [BinaryOp.eval, hb, ite_true, Fin.val_ofNat, ho, Nat.and_one_is_mod,
    Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hd]
  by_cases h : a.val / 2^b.val % 2 = 1
  · simp [h,word]
  · have he : a.val / 2^b.val % 2 = 0 := by omega
    simp [he,word]

private theorem body_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (f : Frame) (hl : f.loaded s) (hf : f.fits w) {i : ℕ} (hi : i < f.total) (hs : (s 52).val = i) :
    ∃ es t, Runs pub mac body s m es t
        (Function.update m (f.dst+i) (word w (f.digit m i).toNat)) ∧ traceCost es ≤ 9 ∧
      f.loaded t ∧ (t 52).val = i+1 := by
  obtain ⟨s48,s49,s50,s51,s63⟩ := hl
  obtain ⟨hw,hw',hsrc,hdst,_⟩ := hf
  have hdiv : i/f.width ≤ f.total/f.width := Nat.div_le_div_right hi.le
  have hsrc' : f.src+i/f.width < 2^w := by omega
  have hdst' : f.dst+i < 2^w := by omega
  have his : i+1 < 2^w := by omega
  have ha : selectBit.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp [selectBit,Code.block,Code.safeReadOnly,Code.evalNat,readings,addressOpFits,addressOp,
      Function.update,s48,s49,s50,hs,hw,hsrc',hdst']
  obtain ⟨es,t,hr,hc,ht⟩ := Code.runReadOnly selectBit pub mac m s ha
  have H : (t 55).val = i%f.width ∧ t 56 = m (f.src+i/f.width) ∧ (t 57).val = f.dst+i ∧
      f.loaded t ∧ (t 52).val = i := by
    have hh : readings t 55 = i%f.width ∧ readings t 56 = (m (f.src+i/f.width)).val ∧
        readings t 57 = f.dst+i ∧ readings t 48 = f.src ∧ readings t 49 = f.width ∧
        readings t 50 = f.dst ∧ readings t 51 = f.total ∧ readings t 63 = 1 ∧ readings t 52 = i := by
      rw [ht]
      simp [selectBit,Code.block,Code.evalNat,readings,addressOp,Function.update,s48,s49,s50,s51,s63,hs]
    exact ⟨hh.1, Fin.ext hh.2.1, hh.2.2.1, ⟨hh.2.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2.1,
      hh.2.2.2.2.2.2.1,hh.2.2.2.2.2.2.2.1⟩,hh.2.2.2.2.2.2.2.2⟩
  obtain ⟨t55,t56,t57,tFrame,t52⟩ := H
  obtain ⟨t48,t49,t50,t51,t63⟩ := tFrame
  have he : BinaryOp.bitAnd.eval (BinaryOp.shiftRight.eval (t 56) (t 55)) (t 63) =
      word w (f.digit m i).toNat := by
    rw [storedBit_value _ _ _ (by rw [t55]; exact (Nat.mod_lt _ hw).trans_le hw') t63, t56,t55]
    rfl
  let e := effect false t m storeBit
  have run := effect_runs pub mac false t m storeBit (by decide)
  have info : e.mem = Function.update m (f.dst+i) (word w (f.digit m i).toNat) ∧
      f.loaded e.bank ∧ (e.bank 52).val = i+1 ∧ TraceOK e.trace [] 4 := by
    have hadd : (t 52+t 63).val = i+1 := by rw [Fin.val_add,t52,t63,Nat.mod_eq_of_lt his]
    simp [e,storeBit,Code.block,effect,Frame.loaded,Function.update,t48,t49,t50,t51,t63,t57,
      TraceOK,tick,BinaryOp.eval] at hadd ⊢
    simp_all [BinaryOp.eval,Frame.digit]
  change Runs pub mac storeBit t m e.trace e.bank e.mem at run
  rw [info.1] at run
  refine ⟨_,_,.seq hr run, ?_, info.2.1, info.2.2.1⟩
  rw [show traceCost (es++e.trace) = traceCost es+traceCost e.trace from VPVNP.RAMBuckets.cost_append ..,
    DiagonalTallyRAM.ordinary_cost (by decide) run,info.2.2.2.1]
  have hslt : selectBit.slots = 5 := by decide
  omega

/-- Memory after writing a consecutive slice of the flattened Boolean output. -/
def writeSlice (dst : ℕ) (g : ℕ → Bool) (m : Memory w) (i : ℕ) : ℕ → Memory w
  | 0 => m
  | n+1 => writeSlice dst g (Function.update m (dst+i) (word w (g i).toNat)) (i+1) n

/-- Decode any suffix of the coordinate-major bit array. It costs at most ten
native ticks per bit and one final test, with all previous words recorded. -/
theorem unpack_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (f : Frame)
    (s : Bank w) (m : Memory w) (i n : ℕ) (hf : f.fits w) (hl : f.loaded s)
    (hi : (s 52).val = i) (hlen : i+n = f.total) :
    ∃ es t, Runs pub mac unpack s m es t (writeSlice f.dst (f.digit m) m i n) ∧
      traceCost es ≤ 10*n+1 ∧ f.loaded t ∧ (t 52).val = f.total := by
  induction n generalizing i s m with
  | zero =>
    have ht := hl.2.2.2.1
    have hid : i = f.total := by omega
    refine ⟨_,_, .whileDone (by change ¬(s 52).val < (s 51).val; omega), ?_, hl, hi.trans hid⟩
    simp [traceCost,VPVNP.RAMBuckets.cost,tick,TeamTranscript.Action.extra]
  | succ n ih =>
    have hj : i < f.total := by omega
    have hg : s 52 < s 51 := by
      change (s 52).val < (s 51).val
      rw [hi,hl.2.2.2.1]
      exact hj
    obtain ⟨es,t,step,hc,ht,hti⟩ := body_runs pub mac s m f hl hf hj hi
    let m' := Function.update m (f.dst+i) (word w (f.digit m i).toNat)
    obtain ⟨fs,z,loop,hc',hz,hzi⟩ := ih t m' (i+1) ht hti (by omega)
    have he (j : ℕ) (h : j < f.total) : f.digit m' j = f.digit m j := by
      have hdiv : j/f.width ≤ f.total/f.width := Nat.div_le_div_right h.le
      have hsep := hf.2.2.2.2
      have hne : f.src+j/f.width ≠ f.dst+i := by
        rcases hsep with h₁ | h₂
        · exact ((Nat.lt_succ_of_le (Nat.add_le_add_left hdiv _)).trans_le
            (h₁.trans (Nat.le_add_right _ _))).ne
        · exact ((Nat.add_lt_add_left hj _).trans_le (h₂.trans (Nat.le_add_right _ _))).ne'
      simp [Frame.digit,m',hne]
    have congrSlice (start len : ℕ) (hbound : start+len ≤ f.total) (mem : Memory w) :
        writeSlice f.dst (f.digit m') mem start len = writeSlice f.dst (f.digit m) mem start len := by
      induction len generalizing start mem with
      | zero => rfl
      | succ len ih' => rw [writeSlice,writeSlice,he start (by omega),ih' (start+1) (by omega)]
    rw [congrSlice (i+1) n (by omega) m'] at loop
    refine ⟨_,_, .whileStep hg step loop, ?_, hz, hzi⟩
    change 1 + traceCost (es++fs) ≤ _
    rw [show traceCost (es++fs) = traceCost es+traceCost fs from VPVNP.RAMBuckets.cost_append ..]
    omega

/-- The native output at each named coordinate and bit has the required Boolean value. -/
theorem writeSlice_at (dst : ℕ) (g : ℕ → Bool) (m : Memory w) (i n j : ℕ)
    (hi : i ≤ j) (hj : j < i+n) : writeSlice dst g m i n (dst+j) = word w (g j).toNat := by
  have outside (mem : Memory w) (a len b : ℕ) (hb : b < a ∨ a+len ≤ b) :
      writeSlice dst g mem a len (dst+b) = mem (dst+b) := by
    induction len generalizing a mem with
    | zero => rfl
    | succ len ih => rw [writeSlice,ih _ _ (by omega),Function.update_of_ne (by omega)]
  induction n generalizing m i with
  | zero => omega
  | succ n ih =>
    rw [writeSlice]
    rcases Nat.eq_or_lt_of_le hi with rfl | h
    · rw [outside _ _ _ _ (.inl (by omega)), Function.update_self]
    · exact ih _ _ (by omega) (by omega)

/-- Output offset `c*width+j` reads bit `j` of counter `c`, in the original memory. -/
theorem digit_at (f : Frame) (m : Memory w) {c j : ℕ} (hj : j < f.width) :
    f.digit m (c*f.width+j) = (m (f.src+c)).val.testBit j := by
  have hp : 0 < f.width := by omega
  rw [Frame.digit, Nat.mul_comm c f.width, Nat.mul_add_div hp, Nat.div_eq_of_lt hj, Nat.add_zero,
    Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hj]

end DiagonalTallyUnpack

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyRAMSerialize
section
/-! # Passing the computed subtotals to the Fourier query

The instruction table reads the result bank, bit destination and common word width
from frame slots 41–43. The serialized coordinate-major buffer is the input to
the index and scalar assembly, which can extend each word by zero bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

/-- Load the word array and requested bit width, then compute the flat bit count. -/
def serializeSetup : Code := .block [
  readFrame 48 60 61 41, readFrame 49 60 61 43, readFrame 50 60 61 42,
  readFrame 51 60 61 33, .binary .mul 51 51 49, .constant 52 0, .constant 63 1]

/-- Read every global word and write its low-to-high bits for the residue entry. -/
def serialize : Code := .seq serializeSetup DiagonalTallyUnpack.unpack

/-- The complete local routine for subtotals, global sums, and the Boolean input layout. -/
def complete : Code := .seq stage serialize

variable {w : ℕ}

/-- Contents of the four directory words used by the bit output stage. -/
def serializeFrame (pub : Arg → Word w) (m : Memory w)
    (f : DiagonalTallyUnpack.Frame) (dim : ℕ) : Prop :=
  let a := (pub 0).val
  (m (a+41)).val = f.src ∧ (m (a+42)).val = f.dst ∧ (m (a+43)).val = f.width ∧
    (m (a+33)).val = dim ∧ f.total = dim*f.width

set_option maxRecDepth 3000 in
theorem serializeSetup_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (f : DiagonalTallyUnpack.Frame) (dim : ℕ)
    (hframe : serializeFrame pub m f dim) (hf : f.fits w) (hdir : (pub 0).val+43 < 2^w) :
    ∃ es t, Runs pub mac serializeSetup s m es t m ∧ traceCost es ≤ serializeSetup.slots ∧
      f.loaded t ∧ (t 52).val = 0 := by
  obtain ⟨src,dst,width,hDim,hCount⟩ := hframe
  have hspace := hf.2.2.2.1
  have hw : w ≠ 0 := by intro he; subst w; simp at hdir
  have hsafe : serializeSetup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp [serializeSetup,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,readings,
      addressOp,addressOpFits,Function.update,width,hDim]; omega
  obtain ⟨es,t,r,hc,ht⟩ := Code.runReadOnly serializeSetup pub mac m s hsafe
  refine ⟨es,t,r,hc,?_⟩
  change (readings t 48 = _ ∧ readings t 49 = _ ∧ readings t 50 = _ ∧ readings t 51 = _ ∧
    readings t 63 = _) ∧ readings t 52 = _
  rw [ht]
  simp [serializeSetup,readFrame,Code.block,Code.evalNat,readings,addressOp,Function.update,
    src,dst,width,hDim,hCount]

/-- The serialized image of the total words is obtained by genuine instructions.
Bit `j` of word `c` is placed at `dst+c*width+j`. -/
theorem serialize_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (f : DiagonalTallyUnpack.Frame) (dim : ℕ)
    (hframe : serializeFrame pub m f dim) (hf : f.fits w) (hdir : (pub 0).val+43 < 2^w) :
    ∃ es t m', Runs pub mac serialize s m es t m' ∧
      traceCost es ≤ serializeSetup.slots+10*f.total+1 ∧
      ∀ c < dim, ∀ j < f.width,
        m' (f.dst+(c*f.width+j)) = word w ((m (f.src+c)).val.testBit j).toNat := by
  obtain ⟨a,u,ra,ha,hload,hi⟩ := serializeSetup_runs pub mac s m f dim hframe hf hdir
  obtain ⟨b,t,rb,hb,_,_⟩ :=
    DiagonalTallyUnpack.unpack_runs pub mac f u m 0 f.total hf hload hi (Nat.zero_add _)
  refine ⟨a++b,t,_,.seq ra rb,?_,?_⟩
  · rw [show traceCost (a++b) = traceCost a+traceCost b from VPVNP.RAMBuckets.cost_append ..]
    omega
  · intro c hc j hj
    have hbound : c*f.width+j < f.total := by
      have hh := Nat.mul_le_mul_right f.width (Nat.succ_le_of_lt hc)
      rw [Nat.succ_mul] at hh
      rw [hframe.2.2.2.2]; omega
    rw [DiagonalTallyUnpack.writeSlice_at _ _ _ _ _ _ (Nat.zero_le _) (by omega),
      DiagonalTallyUnpack.digit_at f m hj]

/-- The final serialized stage is deterministic through every private and public word probe. -/
theorem complete_unique {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s t u : Bank w} {m mt mu : Memory w} {es fs}
    (a : Runs pub mac complete s m es t mt) (b : Runs pub mac complete s m fs u mu) :
    es = fs ∧ t = u ∧ mt = mu := a.unique_of_deterministic (by decide) b

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyRAMResult
section
/-! # The compiled distributed tally table and its literal output bits -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

variable {w : ℕ}

/-- Result bank obtained before bit serialization. -/
def resultBank (f : Frame) (rs : List (ℕ × ℕ)) (xs : List (List Bool)) (m : Memory w) :
    Memory w :=
  let packed := DiagonalTallyBits.outputMemory (DiagonalTallyScatter.after f.localBase rs m) f.claims xs
  writeTotals f.toTotalsFrame (fun j => ∑ i : Fin f.teams, claimWord f xs i.val j) packed 0 f.dim

/-- The linked native program checks the current team's common row, sums *every* team
on each coordinate, and returns the literal bits of the resulting word totals. -/
theorem complete_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : Frame) (g : DiagonalTallyUnpack.Frame)
    (rs : List (ℕ × ℕ)) (xs : List (List Bool)) (hi : Input f pub m rs xs)
    (hm : ∀ j < f.dim, DiagonalTallyScatter.after f.localBase rs m (f.localBase+j) =
      claimWord f xs f.team j)
    (hf : g.fits w) (hdir : (pub 0).val+43 < 2^w) (hs : g.src = f.totals)
    (hg : serializeFrame pub (resultBank f rs xs m) g f.dim) :
    ∃ es t m', Runs pub mac complete s m es t m' ∧
      traceCost es ≤ costBound f + serializeSetup.slots+10*g.total+1 ∧
      (∀ e ∈ es, e.choices = [] ∧ e.sign = .plus ∧ e.action.extra = 0) ∧
      ∀ c < f.dim, ∀ j < g.width, m' (g.dst+(c*g.width+j)) =
        word w (((∑ i : Fin f.teams, claimWord (w := w) f xs i.val c).val.testBit j).toNat) := by
  obtain ⟨a,u,ra,ha,_⟩ := stage_runs pub mac s m f rs xs hi hm
  obtain ⟨b,t,mt,rb,hb,bits⟩ := serialize_runs pub mac u (resultBank f rs xs m) g f.dim hg hf hdir
  have run : Runs pub mac complete s m (a++b) t mt := ra.seq rb
  refine ⟨a++b,t,mt,run,?_,ordinary_run (by decide) run,?_⟩
  · unfold traceCost
    rw [VPVNP.RAMBuckets.cost_append]; change traceCost a+traceCost b ≤ _; omega
  · intro c hc j hj
    rw [bits c hc j hj, hs, resultBank, writeTotals_at _ _ _ _ _ _ (Nat.zero_le _) (by omega)]

/-- In every accepting execution, including executions of the subsequent bit encoder,
each claim of the current team agrees with the actual subtotal. -/
theorem complete_sound (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : Frame) (rs : List (ℕ × ℕ)) (xs : List (List Bool))
    (hi : Input f pub m rs xs) {es t mt} (r : Runs pub mac complete s m es t mt) :
    ∀ j < f.dim, DiagonalTallyScatter.after f.localBase rs m (f.localBase+j) =
      claimWord f xs f.team j := by
  cases r with
  | atom h _ _ => cases h
  | seq check _ => exact stage_sound pub mac s m f rs xs hi check

/-- Under the machine-word bound the produced bit is the corresponding bit of the
natural sum, even when the final index offset uses many more bits. -/
theorem claimSum_val (f : Frame) (xs : List (List Bool)) (c : ℕ)
    (a : Fin f.teams → ℕ) (h : ∀ i, claimWord (w := w) f xs i.val c = word w (a i))
    (hfit : ∑ i, a i < 2^w) :
    (∑ i : Fin f.teams, claimWord (w := w) f xs i.val c).val = ∑ i, a i := by
  simp_rw [h]
  exact congrArg Fin.val (word_sum a) |>.trans (word_val _ _ hfit)

/-- The complete compiled table admits exactly its chronological tape of empty
choice lists. Every instruction event on a constructed run has positive sign. -/
theorem complete_execute_iff {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s t : Bank w} {m mt : Memory w} {es} (r : Runs pub mac complete s m es t mt)
    (bits : List (List Bool)) (fs : List (TeamRAM.Event w)) :
    TeamRAM.execute (complete.program.fetch pub mac) ⟨0,s⟩ m bits = some fs ↔
      fs = es ∧ bits = es.map TeamRAM.Event.choices := by
  rw [Code.execute_iff_runs (c := complete) (by decide)]
  constructor
  · rintro ⟨⟨z,mz,run⟩,rfl⟩
    obtain ⟨rfl,_,_⟩ := complete_unique r run
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨t,mt,r⟩,rfl⟩

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyRAMLayout
section
/-!
# Installing the native tally stage on disjoint word intervals

Only the input memory and the numerical interval endpoints need to be checked by the
caller. The emitted instructions preserve their directory, the still unread common bits,
and every local count outside a written interval.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyScatter

variable {w : ℕ}

/-- Disjoint half-open physical intervals, allowing either physical ordering. -/
def separated (base len base' len' : ℕ) : Prop :=
  base+len ≤ base' ∨ base'+len' ≤ base

private theorem outside_of_separated {a b x y i : ℕ} (hs : separated a b x y)
    (hl : x ≤ i) (hu : i < x+y) : i < a ∨ a+b ≤ i := by
  rcases hs with h | h <;> omega

theorem scatter_outside (m : Memory w) (base dim i : ℕ) (rs : List (ℕ × ℕ))
    (hs : ∀ r ∈ rs, r.1 < dim) (ho : i < base ∨ base+dim ≤ i) : after base rs m i = m i := by
  have hz : incrementAt base i rs = 0 := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      have hc := hs r List.mem_cons_self
      have he : base+r.1 ≠ i := by omega
      simp only [incrementAt,he,ite_false,zero_add]
      exact ih (fun x hx => hs x (.tail _ hx))
  simp [DiagonalTallyScatter.after,hz,word]

theorem resident_congr (f : Frame) (pub : Arg → Word w) (m m' : Memory w)
    (hr : f.resident pub m)
    (he : ∀ j, (pub 0).val+32 ≤ j → j < (pub 0).val+44 → m' j = m j) :
    f.resident pub m' := by
  dsimp [Frame.resident] at *
  repeat' rw [he _ (by omega) (by omega)]
  exact hr

/-- Build the execution input from the initial directory, records, and common bit buffer,
using disjoint address intervals. No proof about an intermediate instruction state is needed. -/
theorem Input.of_disjoint (f : Frame) (pub : Arg → Word w) (m : Memory w)
    (rs : List (ℕ × ℕ)) (xs : List (List Bool))
    (fit : f.addressesFit w (pub 0).val) (resident : f.resident pub m)
    (records : RecordsAt m f.records rs) (count : rs.length = f.count)
    (coords : ∀ r ∈ rs, r.1 < f.dim)
    (valuesFit : ∀ a, (m a).val + incrementAt f.localBase a rs < 2^w)
    (raw : DiagonalTallyBits.WordsAt m f.rawBits xs)
    (num : xs.length = f.teams*f.dim) (lengths : ∀ b ∈ xs, b.length = f.width)
    (recordsDisjoint : separated f.records (2*f.count) f.localBase f.dim)
    (localDir : separated f.localBase f.dim ((pub 0).val+32) 12)
    (claimDir : separated f.claims (f.teams*f.dim) ((pub 0).val+32) 12)
    (rawLocal : separated f.localBase f.dim f.rawBits ((f.teams*f.dim)*f.width))
    (rawClaim : separated f.rawBits ((f.teams*f.dim)*f.width) f.claims (f.teams*f.dim))
    (claimLocal : separated f.localBase f.dim f.claims (f.teams*f.dim))
    (claimBeforeTotal : f.claims+f.dim*f.teams ≤ f.totals) :
    Input f pub m rs xs := by
  let localMem := after f.localBase rs m
  have keep j (hl : (pub 0).val+32 ≤ j) (hu : j < (pub 0).val+44) :
      localMem j = m j :=
    scatter_outside m f.localBase f.dim j rs coords (outside_of_separated localDir hl (by omega))
  have localFrame := resident_congr f pub m localMem resident keep
  refine ⟨fit,resident,records,count,coords,valuesFit,?_,localFrame,?_,num,lengths,rawClaim,?_,
    claimBeforeTotal,claimLocal⟩
  · intro i hi
    exact outside_of_separated recordsDisjoint (Nat.le_add_right ..) (by omega)
  · apply DiagonalTallyBits.words_congr m localMem f.rawBits f.width xs raw lengths
    intro i hl hu
    rw [num] at hu
    exact scatter_outside m _ _ _ rs coords (outside_of_separated rawLocal hl hu)
  · apply resident_congr f pub localMem _ localFrame
    intro j hl hu
    apply DiagonalTallyBits.outputMemory_outside
    rw [num]
    exact outside_of_separated claimDir hl (by omega)

theorem total_outside (f : TotalsFrame) (a : ℕ → Word w) (m : Memory w) (j len p : ℕ)
    (h : p < f.totals+j ∨ f.totals+(j+len) ≤ p) : writeTotals f a m j len p = m p := by
  induction len generalizing m j with
  | zero => rfl
  | succ len ih =>
    rw [writeTotals,ih _ _ (by omega)]
    exact Function.update_of_ne (by omega) ..

/-- The final bit encoder can use the original directory in every ordinary layout. -/
theorem resultBank_serializeFrame (f : Frame) (g : DiagonalTallyUnpack.Frame) (pub : Arg → Word w)
    (m : Memory w) (rs : List (ℕ × ℕ)) (xs : List (List Bool))
    (hi : Input f pub m rs xs) (hg : serializeFrame pub m g f.dim)
    (localDir : separated f.localBase f.dim ((pub 0).val+32) 12)
    (claimDir : separated f.claims (f.teams*f.dim) ((pub 0).val+32) 12)
    (totalDir : separated f.totals f.dim ((pub 0).val+32) 12) :
    serializeFrame pub (resultBank f rs xs m) g f.dim := by
  have he (i : ℕ) (hl : (pub 0).val+32 ≤ i) (hu : i < (pub 0).val+44) :
      resultBank f rs xs m i = m i := by
    have ht := outside_of_separated totalDir hl (by omega : i < (pub 0).val+32+12)
    have hc := outside_of_separated claimDir hl (by omega : i < (pub 0).val+32+12)
    have hh := outside_of_separated localDir hl (by omega : i < (pub 0).val+32+12)
    rw [resultBank,total_outside _ _ _ _ _ _ (by simpa using ht),
      DiagonalTallyBits.outputMemory_outside _ _ _ _ (hi.claimCount ▸ hc)]
    exact scatter_outside m _ _ _ rs hi.coords hh
  dsimp [serializeFrame] at *
  repeat' rw [he _ (by omega) (by omega)]
  exact hg

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyRAMBroadcast
section
/-! # Uniqueness of the actual common bit prefix

Each team constrains a different row in a row-major encoding. A fixed field width gives
each bounded subtotal a unique little-endian representation, so the physical broadcast
has multiplicity one for a fully assigned substituted contraction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM VPVNP.TapeWord

variable {w b R d : ℕ}

/-- Flatten a table of subtotal words to their literal little-endian fields. -/
def broadcast (b : ℕ) (a : Fin R → Fin d → ℕ) : List (List Bool) :=
  List.ofFn fun k : Fin (R*d) => wordBits (word b (a k.divNat k.modNat))

/-- Native input word at a row and coordinate. -/
def fieldWord (w : ℕ) (xs : List (List Bool)) (i : Fin R) (j : Fin d) : Word w :=
  word w (value (xs[(finProdFinEquiv (i,j)).val]?.getD []))

/-- The native reader and the rectangular array use the same flattening order. -/
theorem claimWord_fieldWord (f : Frame) (hd : f.dim = d) (xs : List (List Bool))
    (i : Fin R) (j : Fin d) : claimWord (w := w) f xs i.val j.val = fieldWord w xs i j := by
  simp only [claimWord,fieldWord,hd,finProdFinEquiv_apply_val]

private theorem encoded_field (a : Fin R → Fin d → ℕ) (b : ℕ) (i : Fin R) (j : Fin d) :
    (broadcast b a)[(finProdFinEquiv (i,j)).val]?.getD [] = wordBits (word b (a i j)) := by
  let k := finProdFinEquiv (i,j)
  have hh : k.val < (broadcast b a).length := by simp [broadcast]
  change (broadcast b a)[k.val]?.getD [] = _
  rw [List.getElem?_eq_getElem hh]
  simp only [Option.getD_some,broadcast,List.getElem_ofFn]
  have he : (k.divNat,k.modNat) = (i,j) := finProdFinEquiv.symm_apply_apply _
  exact congrArg (fun p => wordBits (word b (a p.1 p.2))) he

/-- The actual width-limited decode of a generated word gives the specified subtotal. -/
theorem fieldWord_broadcast (a : Fin R → Fin d → ℕ) (hfit : ∀ i j, a i j < 2^b)
    (i : Fin R) (j : Fin d) : fieldWord w (broadcast b a) i j = word w (a i j) := by
  rw [fieldWord,encoded_field,value_wordBits,word_val _ _ (hfit i j)]

theorem force_field (a : Fin R → Fin d → ℕ) (hb : b ≤ w)
    (hfit : ∀ i j, a i j < 2^b) (xs : List (List Bool)) (hlen : xs.length = R*d)
    (hw : ∀ z ∈ xs, z.length = b)
    (hclaim : ∀ i j, fieldWord w xs i j = word w (a i j)) :
    xs = broadcast b a := by
  apply List.ext_getElem (by simpa [broadcast] using hlen)
  intro k h1 h2
  let l : Fin (R*d) := ⟨k,hlen ▸ h1⟩
  let i := l.divNat
  let j := l.modNat
  have hp : (finProdFinEquiv (i,j)).val = k :=
    congrArg Fin.val (finProdFinEquiv.apply_symm_apply l)
  have hb' : xs[k].length = b := hw _ (List.getElem_mem h1)
  have hcap : 2^b ≤ 2^w := Nat.pow_le_pow_right (by decide) hb
  have hv := value_lt xs[k]
  rw [hb'] at hv
  have hword := hclaim i j
  rw [fieldWord,hp,List.getElem?_eq_getElem h1,Option.getD_some] at hword
  have hval := congrArg Fin.val hword
  rw [word_val _ _ (hv.trans_le hcap),word_val _ _ ((hfit i j).trans_le hcap)] at hval
  have hdest := encoded_field a b i j
  rw [hp,List.getElem?_eq_getElem h2,Option.getD_some] at hdest
  rw [hdest]
  apply eq_of_length_value
  · simpa using hb'
  · rwa [value_wordBits,word_val _ _ (hfit i j)]

/-- Exactly one fixed-width common bit buffer passes all numeric row constraints. -/
theorem unique_broadcast (a : Fin R → Fin d → ℕ) (hb : b ≤ w) (hfit : ∀ i j, a i j < 2^b) :
    ∃! xs : List (List Bool), xs.length = R*d ∧ (∀ z ∈ xs, z.length = b) ∧
      ∀ i j, fieldWord w xs i j = word w (a i j) := by
  refine ⟨broadcast b a, ⟨by simp [broadcast], ?_, fieldWord_broadcast a hfit⟩, ?_⟩
  · intro z hz
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hz
    exact length_wordBits _
  · rintro xs ⟨hl,hw,hc⟩
    exact force_field a hb hfit xs hl hw hc

/-- A common broadcast accepted by every native team table equals the literal encoding
of its actual local count words, regardless of the traces and ending states. -/
theorem broadcast_of_complete_runs (a : Fin R → Fin d → ℕ) (hb : b ≤ w)
    (hfit : ∀ i j, a i j < 2^b) (xs : List (List Bool)) (hlen : xs.length = R*d)
    (hw : ∀ z ∈ xs, z.length = b) (f : Fin R → Frame)
    (pub : Fin R → Arg → Word w) (mac : Fin R → TeamOpcode.Macros w 8)
    (s : Fin R → Bank w) (m : Fin R → Memory w) (rs : Fin R → List (ℕ × ℕ))
    (hf : ∀ i, (f i).dim = d ∧ (f i).team = i.val)
    (input : ∀ i, Input (f i) (pub i) (m i) (rs i) xs)
    (localCounts : ∀ i (j : Fin d),
      DiagonalTallyScatter.after (f i).localBase (rs i) (m i) ((f i).localBase+j.val) = word w (a i j))
    (accepted : ∀ i, ∃ es t mt, Runs (pub i) (mac i) complete (s i) (m i) es t mt) :
    xs = broadcast b a := by
  apply force_field a hb hfit xs hlen hw
  intro i j
  obtain ⟨es,t,mt,r⟩ := accepted i
  have hm := complete_sound (pub i) (mac i) (s i) (m i) (f i) (rs i) xs (input i) r
    j.val ((hf i).1 ▸ j.isLt)
  rw [(hf i).2,claimWord_fieldWord (f i) (hf i).1 xs i j,localCounts] at hm
  exact hm.symm

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyRAMClear
section
/-! # Initializing the local counter array through the actual instruction table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

/-- Locate the team's fresh counter bank and initialize the clear-loop cursor. -/
def clearSetup : Code := .block [readFrame 48 60 61 32,readFrame 49 60 61 33,
  .constant 50 0,.constant 51 0,.constant 63 1]

/-- Explicitly write one zero word and advance the coordinate number. -/
def clearStep : Code := .block [.binary .add 52 48 50,.store 52 51,.binary .add 50 50 63]

/-- The scratch contents before the routine may be arbitrary. -/
def clear : Code := .seq clearSetup (.whileLt 50 49 clearStep)

/-- Memory after resetting a prefix of the team's local counters. -/
def cleared {α : Type*} [Zero α] (m : ℕ → α) (base n a : ℕ) : α :=
  if base≤a ∧ a<base+n then 0 else m a

private theorem cleared_succ {α : Type*} [Zero α] (m : ℕ → α) (base n : ℕ) :
    Function.update (cleared m base n) (base+n) 0 = cleared m base (n+1) := by
  funext a
  by_cases h : a=base+n
  · subst a; simp [cleared]
  · rw [Function.update_of_ne h]
    unfold cleared; split_ifs <;> first | rfl | omega

private structure ClearState (base dim i : ℕ) (orig : ℕ → ℕ) (z : NatState) : Prop where
  baseEq : z.reg 48=base
  limit : z.reg 49=dim
  cursor : z.reg 50=i
  zeroEq : z.reg 51=0
  oneEq : z.reg 63=1
  mem : z.mem=cleared orig base i

variable {w : ℕ}

private theorem clear_step_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (base dim i : ℕ) (orig : ℕ → ℕ)
    (hi : i<dim) (room : base+dim<2^w) (hs : ClearState base dim i orig (.ofWords s m)) :
    BoundedRun pub mac clearStep s m clearStep.slots (ClearState base dim (i+1) orig) := by
  let z := NatState.ofWords s m
  change ClearState base dim i orig z at hs
  obtain ⟨b,d,c,zeroEq,oneEq,mem⟩ := hs
  have safe : clearStep.fixedSafe w (readings pub) z := by
    simp [clearStep,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,
      Function.update,addressOpFits,addressOp,b,c,oneEq]; omega
  apply (clearStep.runFixed pub mac s m safe).mono le_rfl
  intro z' eq
  rw [eq]
  change ClearState base dim (i+1) orig (clearStep.fixedEval (readings pub) z)
  constructor
  case mem =>
    simp [clearStep,Code.block,Code.fixedEval,Code.evalNat,Function.update,addressOp,b,c,zeroEq,mem,
      cleared_succ]
  all_goals simp [clearStep,Code.block,Code.fixedEval,Code.evalNat,Function.update,addressOp,b,d,c,zeroEq,oneEq]

/-- Every local coordinate starts at zero after the native routine, independently of
old memory. All other addresses retain their preceding values. -/
theorem clear_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : Frame) (hr : f.resident pub m) (fit : f.addressesFit w (pub 0).val) :
    ∃ es t, Runs pub mac clear s m es t (cleared m f.localBase f.dim) ∧
      traceCost es ≤ clearSetup.slots+4*f.dim+1 := by
  obtain ⟨base,dim,_,_,_,_,_,_,_,_⟩ := hr
  obtain ⟨dir,room,_,_,_,_,_,_,_⟩ := fit
  have hw : w≠0 := by rintro rfl; simp at dir
  have safe : clearSetup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp [clearSetup,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,
      addressOpFits,readings,hw]; omega
  obtain ⟨a,t,ra,ha,ht⟩ := clearSetup.runReadOnly pub mac m s safe
  have init : ClearState f.localBase f.dim 0 (readings m) (.ofWords t m) := by
    constructor
    case mem => funext i; simp [cleared,NatState.ofWords]
    all_goals
      change readings t _ = _
      rw [ht]
      simp [clearSetup,readFrame,Code.block,Code.evalNat,readings,Function.update,addressOp,base,dim]
  obtain ⟨b,z,mz,rb,hb,hz⟩ := run_counted_loop pub mac 50 49 clearStep f.dim clearStep.slots
    (fun i => ClearState f.localBase f.dim i (readings m)) (fun _ _ h => ⟨h.cursor,h.limit⟩)
    (fun i hi su mu h => clear_step_runs pub mac su mu f.localBase f.dim i _ hi room h)
    0 (by omega) t m init
  have hm : mz=cleared m f.localBase f.dim := by
    funext j
    apply Fin.ext
    simpa only [cleared,NatState.ofWords,readings,apply_ite Fin.val,Fin.val_zero] using congrFun hz.mem j
  refine ⟨_,_,ra.seq (hm ▸ rb),?_⟩
  rw [show traceCost (a++b) = traceCost a+traceCost b from VPVNP.RAMBuckets.cost_append ..]
  simp only [Nat.sub_zero,show clearStep.slots = 3 by decide] at hb; omega

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalResidueRAMStage
section
/-!
# Unpacking residue advice supplied as distributed literal bits

Frame fields 28, 19, 29 and 30 supply the dense input-bit base, packed
output base, number of words and physical word width. The first six
decoded words are loaded into registers 32–37 using individual probes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM VPVNP.BooleanTranscript RoutingISA

/-- Load a shared frame word through register 47, using 60 as address scratch. -/
def readField (dst : Reg) (f : Word 8) : Code := .block [
  .constant 60 f, .binary .add 60 47 60, .load dst 60]

/-- Complete register initialization for the existing ordinary bit-packing routine. -/
def packRegisters : Code := .block [
  readField 50 28, readField 53 19, readField 51 29, readField 52 30,
  .copy 48 53, .constant 63 1]

/-- Get the public frame address before reading any shared header word. -/
def beginPack : Code := .seq (.publicWord 47 0) packRegisters

/-- Load one decoded operand, retaining the pointer to the next operand. -/
def operand (r : Reg) : Code := .seq (.load r 48) (.binary .add 48 48 63)

/-- Read the six operands from the front of the packed literal data. -/
def loadHeader : Code := .block [operand 32, operand 33, operand 34, operand 35, operand 36, operand 37]

/-- Before entry evaluation the team runs only fixed finite operations. -/
def prepare : Code := .seq beginPack (.seq DiagonalTallyBits.pack (.seq loadHeader gather))

/-- The complete staged reader, including its residue query's final true-bit guard. -/
def stagedReader : Code := .seq prepare reader

variable {w u v k : ℕ}

/-- Physical memory frame operands for the packed, delivered bit payload. -/
def packFrame (pub : Arg → Word w) (m : Memory w) (dense start count : ℕ) : Prop :=
  let b := (pub 0).val
  m (b+28) = word w dense ∧ m (b+19) = word w start ∧
    m (b+29) = word w count ∧ m (b+30) = word w w

/-- Read the four actual physical frame words and preserve the packed base
for the next stage. This takes fifteen instructions on any starting bank. -/
theorem beginPack_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (dense start count : ℕ) (h : packFrame pub m dense start count)
    (hb : (pub 0).val+30 < 2^w) :
    ∃ z, Exact pub mac beginPack s m [] 15 z m ∧ z 50 = word w dense ∧ z 53 = word w start ∧
      z 51 = word w count ∧ z 52 = word w w ∧ z 63 = 1 ∧ z 48 = word w start := by
  let t := Function.update s (47 : Reg) (pub 0)
  let e := effect false t m packRegisters
  have hpub : Exact pub mac (.publicWord 47 0) s m [] 1 t m :=
    ⟨[tick w],Runs.localStep _ rfl rfl,by simp [TraceOK,tick]⟩
  have htrace : TraceOK e.trace [] 14 := by simp [e,packRegisters,readField,Code.block,effect,TraceOK,tick]
  have hrest : Exact pub mac packRegisters t m [] 14 e.bank m :=
    ⟨_,effect_runs pub mac false t m packRegisters (by decide),htrace⟩
  refine ⟨e.bank,hpub.seq hrest,?_⟩
  rcases h with ⟨h₀,h₁,h₂,h₃⟩
  have val (n : ℕ) (hn : n ≤ 30) :
      ((pub 0) + word w n).val = (pub 0).val + n := by
    have hv := word_val w n (by omega)
    change ((pub 0).val + (word w n).val) % 2^w = _
    rw [hv,Nat.mod_eq_of_lt (by omega)]
  simp only [e,packRegisters,readField,Code.block,effect]
  simp [BinaryOp.eval, t, Function.update]
  change m ((pub 0)+word w 28).val = _ ∧ m ((pub 0)+word w 19).val = _ ∧
    m ((pub 0)+word w 29).val = _ ∧ m ((pub 0)+word w 30).val = _ ∧ _ ∧ _
  rw [val 28 (by decide),val 19 (by decide),val 29 (by decide),val 30 (by decide)]
  refine ⟨h₀,h₁,h₂,h₃,rfl,?_⟩
  change m ((pub 0)+word w 19).val = _
  rw [val 19 (by decide)]; exact h₁

/-- Directly reading the six known header words yields precisely the register
frame accepted by the generic native entry evaluator. -/
theorem loadHeader_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (start : ℕ) (d : Frame)
    (hp : s 48 = word w start) (hone : s 63 = 1) (hf : start+5 < 2^w)
    (h : Words m start (headerWords w d)) :
    ∃ z, Exact pub mac loadHeader s m [] 12 z m ∧ d.loaded z := by
  let e := effect false s m loadHeader
  refine ⟨e.bank,⟨e.trace,effect_runs pub mac false s m loadHeader (by decide),?_⟩,?_⟩
  · simp [e,loadHeader,operand,Code.block,effect,TraceOK,tick]
  · have atField (n : ℕ) (hn : n<6) := h ⟨n,hn⟩
    have step (a : ℕ) : word w a+1 = word w (a+1) := (word_add w a 1).symm
    simp only [Frame.loaded,e,loadHeader,operand,Code.block,effect]
    simp [BinaryOp.eval, Function.update, hp,hone,step,-word_add,Nat.add_assoc]
    simp only [word_val w start (by omega),word_val w (start+1) (by omega),
      word_val w (start+2) (by omega),word_val w (start+3) (by omega),
      word_val w (start+4) (by omega),word_val w (start+5) hf]
    exact ⟨atField 0 (by decide),atField 1 (by decide),atField 2 (by decide),
      atField 3 (by decide),atField 4 (by decide),atField 5 (by decide)⟩

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI
end
end

-- CLEAN MODULE OAI.Compact.P026
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.ResidueEntryCircuitPower
section


/-! # Shared arithmetic gates for powers with an input exponent

The exponent in a residue entry varies with the two pin indices. Its bits are
input operands. Horner's rule in base two squares the preceding result and
uses the current bit to select multiplication by the original base.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueFourier

open VPVNP Homogenize MvPolynomial

/-- Binary powering on little-endian ring-valued bit inputs. -/
def binaryPower {R : Type*} [Ring R] (x : R) : (w : ℕ) → (Fin w → R) → R
  | 0, _ => 1
  | w+1, b => (binaryPower x w (b ∘ Fin.succ)) ^ 2 * (1 + b 0 * (x - 1))

/-- Evaluating the powering polynomial at the bits of an integer gives the specified power. -/
theorem binaryPower_testBit {R : Type*} [Ring R] (x : R) (w n : ℕ) (hn : n < 2 ^ w) :
    binaryPower x w (fun j => if n.testBit j.val then 1 else 0) = x ^ n := by
  induction w generalizing n with
  | zero =>
    have h : n = 0 := by simpa using hn
    simp [binaryPower, h]
  | succ w ih =>
    let m := n >>> 1
    have hm : m < 2^w := by
      rw [pow_succ] at hn
      exact (Nat.div_lt_iff_lt_mul (by decide)).mpr hn
    have hbits : (fun (j : Fin (w+1)) => if n.testBit j.val then (1:R) else 0) ∘ Fin.succ =
        fun j => if m.testBit j.val then 1 else 0 := by
      funext j
      simp [m, Nat.testBit_shiftRight, Nat.add_comm]
    have h := n.bit_testBit_zero_shiftRight_one
    change Nat.bit (n.testBit 0) m = n at h
    rw [binaryPower, hbits, ih _ hm, ← pow_mul]
    cases hb : n.testBit 0 <;> simp [hb, Nat.bit, Nat.mul_comm] at h ⊢
    · rw [h]
    · rw [← pow_succ, h]

/-- Binary powering commutes with evaluating all input wires. -/
theorem map_binaryPower {R S : Type*} [Ring R] [Ring S] (φ : R →+* S)
    (x : R) (w : ℕ) (b : Fin w → R) :
    φ (binaryPower x w b) = binaryPower (φ x) w (φ ∘ b) := by
  induction w with
  | zero => simp [binaryPower]
  | succ w ih => simp [binaryPower, ih, Function.comp_assoc]

variable {R σ : Type*} [CommRing R]

/-- The shared binary powering circuit needs five additional gates per exponent bit,
regardless of the cost of the original base and bit operands. -/
theorem binaryPower_wires {n : ℕ} (p : Program R σ n) (x : MvPolynomial σ R)
    (hx : HasWire p x) (w : ℕ) (b : Fin w → MvPolynomial σ R) (hb : ∀ i, HasWire p (b i)) :
    ∃ q : Program R σ (n+5*w), Preserves p q ∧ HasWire q (binaryPower x w b) := by
  induction w with
  | zero =>
    exact ⟨p, fun _ h => h, by simpa [binaryPower] using hasWire_const p 1⟩
  | succ w ih =>
    obtain ⟨q, hpq, hacc⟩ := ih (b ∘ Fin.succ) (fun i => hb _)
    obtain ⟨q₁, h₁, hs⟩ := append_binary q .mul hacc hacc
    obtain ⟨q₂, h₂, hd⟩ := append_binary q₁ .sub (h₁ _ (hpq _ hx)) (hasWire_const q₁ 1)
    obtain ⟨q₃, h₃, hm⟩ := append_binary q₂ .mul (h₂ _ (h₁ _ (hpq _ (hb 0)))) hd
    obtain ⟨q₄, h₄, ht⟩ := append_binary q₃ .add (hasWire_const q₃ 1) hm
    obtain ⟨q₅, h₅, hr⟩ := append_binary q₄ .mul (h₄ _ (h₃ _ (h₂ _ hs))) ht
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact ⟨q₅, fun f hf => h₅ f (h₄ f (h₃ f (h₂ f (h₁ f (hpq f hf))))),
      by simpa [binaryPower, BinOp.apply, pow_two] using hr⟩

/-- A fixed exponent uses the bit constants in the same bounded circuit. -/
theorem circuitSize_power_le (x : MvPolynomial σ R) (n : ℕ) :
    circuitSize (x ^ n) ≤ circuitSize x + 5*n.size := by
  obtain ⟨c, hc⟩ := circuitSize_spec x
  have hx : HasWire c.program x := ⟨c.output, hc⟩
  let b (j : Fin n.size) : MvPolynomial σ R := if n.testBit j.val then 1 else 0
  obtain ⟨q, _, v, hv⟩ := binaryPower_wires c.program x hx n.size b (by
    intro i
    dsimp [b]
    split
    · simpa only [map_one] using hasWire_const c.program (1 : R)
    · simpa only [map_zero] using hasWire_const c.program (0 : R))
  refine circuitSize_le_iff.mpr ⟨_, le_rfl, ⟨q,v⟩, hv.trans ?_⟩
  exact binaryPower_testBit x n.size n (Nat.lt_size_self n)

end ResidueFourier

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.ResidueEntryCircuit
section


/-! # One field circuit for the variable residue-matrix entry

On a valid query, subtracting the test exponent from the extraction index
gives a nonnegative integer in each coordinate. The circuit takes the bits
of those differences, the validity flag, the two field scalars and the
guessed multiplicative-grid tuple as inputs. Neither its wiring nor its
constants depend on the pin indices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueFourier

open VPVNP Homogenize ResidueBox MvPolynomial
open scoped BigOperators Classical

/-- The three scalar inputs at the end are the validity bit, the monomial
coefficient, and the row basis element, respectively. -/
abbrev EntryInput (σ : Type*) (w : ℕ) := Option σ ⊕ (Option σ × Fin w) ⊕ Fin 3

/-- Field assignment to the variable entry circuit, with zero/one encoding of bits. -/
def entryAssignment {σ K : Type*} [Field K] {w : ℕ} (x : Option σ → Kˣ)
    (bits : Option σ → Fin w → Bool) (valid : Bool) (a b : K) : EntryInput σ w → K :=
  Sum.elim (fun i => (x i : K)) (Sum.elim (fun z => if bits z.1 z.2 then 1 else 0)
    ![if valid then 1 else 0, a, b])

variable {σ ι E K : Type*} [Field E] [Field K] [Fintype K] [Fintype ι] [Fintype σ]

/-- The ordinary polynomial evaluated on guessed field tuples and binary query data.
Inverse powers on the grid use the Fermat exponent `card Kˣ - 1`. -/
noncomputable def entryPolynomial (φ : E →+* K) (q w : ℕ)
    (g : ι → MvPolynomial (Option σ) E) : MvPolynomial (EntryInput σ w) K :=
  C (((Fintype.card Kˣ : K)^Fintype.card (Option σ))⁻¹) *
    X (.inr (.inr 0)) * X (.inr (.inr 1)) * X (.inr (.inr 2)) *
    (∏ t, (rename Sum.inl (map φ (g t))) ^ (q-1)) *
    ∏ i, binaryPower (X (.inl i) ^ (Fintype.card Kˣ-1)) w (fun j => X (.inr (.inl (i,j))))

private theorem unit_inverse_power (x : Kˣ) : (x : K) ^ (Fintype.card Kˣ - 1) = (x : K)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ, Nat.sub_add_cancel (Fintype.card_pos (α := Kˣ))]
  exact congrArg Units.val (pow_card_eq_one (x := x))

/-- One fixed polynomial gives the actual summand for every row, column, weight,
and grid tuple. Only valid query words need to encode the difference exponent. -/
theorem eval_entryPolynomial (φ : E →+* K) (q w : ℕ) (g : ι → MvPolynomial (Option σ) E)
    (a b : E) (e μ k : Exponent σ) (x : Option σ → Kˣ) (bits : Option σ → Fin w → Bool)
    (valid : Bool) (hv : valid = true ↔
      inShiftedBox e (sourceIndex q (k-μ)) ((q-1) * ∑ t, (g t).totalDegree))
    (hbits : valid = true → ∀ i j, bits i j = ((sourceIndex q (k-μ) i - e i).toNat).testBit j.val)
    (hwidth : (q-1) * ∑ t, (g t).totalDegree < 2^w) :
    eval (entryAssignment x bits valid (φ a) (φ b)) (entryPolynomial φ q w g) =
      pathSummand φ q g a b e μ k x := by
  let j := sourceIndex q (k-μ)
  let z := entryAssignment x bits valid (φ a) (φ b)
  have hx : z ∘ Sum.inl = fun i => (x i : K) := rfl
  have bit_eval (i : Option σ) : (eval z ∘ (fun r : Fin w => X (Sum.inr (Sum.inl (i,r))))) =
      fun r => if bits i r then 1 else 0 := by
    funext r
    rw [Function.comp_apply, eval_X]
    rfl
  change eval z _ = _
  simp only [entryPolynomial, map_mul, map_prod, map_pow, eval_C, eval_X, eval_rename,
    ← eval₂_eq_eval_map, map_binaryPower, bit_eval]
  change _ * (if valid then 1 else 0) * φ a * φ b *
    (∏ t, eval₂ φ (z ∘ Sum.inl) (g t) ^ (q-1)) *
    (∏ i, binaryPower ((x i : K)^(Fintype.card Kˣ-1)) w (fun r => if bits i r then 1 else 0)) = _
  rw [hx]
  by_cases h : valid = true
  · have he := hv.mp h
    have hpow (i : Option σ) :
        binaryPower ((x i : K)^(Fintype.card Kˣ-1)) w (fun r => if bits i r then 1 else 0) =
        (x i : K) ^ ((e - j) i) := by
      let d := (j i - e i).toNat
      have hd : (d : ℤ) = j i - e i := Int.toNat_of_nonneg (sub_nonneg.mpr (he i).1)
      have hbound : d < 2^w := by
        have hh := (he i).2
        change j i ≤ _ at hh
        omega
      rw [unit_inverse_power, show (fun r : Fin w => if bits i r then (1 : K) else 0) =
        fun r => if d.testBit r.val then 1 else 0 from by simp only [d, j, hbits h],
        binaryPower_testBit _ _ d hbound, inv_pow, ← zpow_natCast, hd, ← zpow_neg]
      congr 1
      change -(j i - e i) = e i - j i
      omega
    simp only [hpow, h, ite_true, mul_one, pathSummand, he]
    have hm := monomialValue_mul_neg x e j
    change _ * _ * _ * _ * monomialValue x (e-j) =
      _ * (_ * monomialValue x e * _ * monomialValue x (-j))
    rw [← hm]
    ring
  · simp [h, pathSummand, mt hv.mpr h]

omit [Fintype K] in
private theorem size_product {τ J : Type*} (s : Finset J) (p : J → MvPolynomial τ K) (t : ℕ)
    (h : ∀ i ∈ s, circuitSize (p i) ≤ t) :
    circuitSize (∏ i ∈ s, p i) ≤ s.card*(t+1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (circuitSize_C (σ := τ) (1 : K)).le
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul]
    have hs := ih fun j hj => h j (by simp [hj])
    have hh := h i (Finset.mem_insert_self ..)
    exact (circuitSize_binOp_le .mul ..).trans (by omega)

/-- Gate budget of the joint evaluator. It is polynomial in the chart gate
bound, the two coordinate counts and the bit widths of the field and the powers. -/
def entryGateBudget (charts coords chartSize qBits fieldBits w : ℕ) : ℕ :=
  5 + charts*(chartSize+5*qBits+1) + coords*(5*fieldBits+5*w+1)

/-- Gate count for one circuit with all exponents, both scalar factors, and the
grid point as variable inputs. -/
theorem circuitSize_entryPolynomial (φ : E →+* K) (q w s : ℕ)
    (g : ι → MvPolynomial (Option σ) E) (hg : ∀ t, circuitSize (g t) ≤ s) :
    circuitSize (entryPolynomial φ q w g) ≤ entryGateBudget
      (Fintype.card ι) (Fintype.card (Option σ)) s (q-1).size (Fintype.card Kˣ-1).size w := by
  let A := EntryInput σ w
  have gc (t : ι) : circuitSize ((rename (Sum.inl : Option σ → A) (map φ (g t)))^(q-1)) ≤
      s+5*(q-1).size := by
    apply (circuitSize_power_le ..).trans
    apply Nat.add_le_add_right
    rw [rename_eq_aeval]
    exact (circuitSize_projection_le (fun i => Sum.inl (Sum.inl i)) _).trans
      ((circuitSize_map_le φ _).trans (hg t))
  let gprod : MvPolynomial A K := ∏ t, (rename Sum.inl (map φ (g t))) ^ (q-1)
  have hgp : circuitSize gprod ≤ Fintype.card ι * (s+5*(q-1).size+1) :=
    size_product Finset.univ _ _ (fun i _ => gc i)
  let term (i : Option σ) : MvPolynomial A K := binaryPower (X (.inl i)^(Fintype.card Kˣ-1)) w
    fun r => X (.inr (.inl (i,r)))
  have tc (i : Option σ) : circuitSize (term i) ≤ 5*(Fintype.card Kˣ-1).size+5*w := by
    let y : MvPolynomial A K := X (.inl i)^(Fintype.card Kˣ-1)
    obtain ⟨c,hc⟩ := circuitSize_spec y
    have hy : HasWire c.program y := ⟨c.output,hc⟩
    obtain ⟨u, _, v, h⟩ := binaryPower_wires c.program y hy w
      (fun r => X (.inr (.inl (i,r)))) (fun _ => hasWire_var c.program _)
    have := circuitSize_le_iff.mpr ⟨_, le_rfl, ⟨u,v⟩, h⟩
    refine this.trans (Nat.add_le_add_right ?_ _)
    simpa only [circuitSize_X, Nat.zero_add] using
      circuitSize_power_le (X (.inl i) : MvPolynomial A K) (Fintype.card Kˣ-1)
  have htp : circuitSize (∏ i, term i) ≤
      Fintype.card (Option σ) * (5*(Fintype.card Kˣ-1).size+5*w+1) :=
    size_product Finset.univ term _ (fun i _ => tc i)
  have hm (f g : MvPolynomial A K) : circuitSize (f*g) ≤ circuitSize f+circuitSize g+1 :=
    circuitSize_binOp_le .mul _ _
  change circuitSize (C _ * X _ * X _ * X _ * gprod * ∏ i, term i) ≤ _
  calc
    _ ≤ circuitSize (C _ * X _ * X _ * X _) + circuitSize gprod + 1 +
        circuitSize (∏ i, term i) + 1 := (hm ..).trans (by gcongr; exact hm ..)
    _ ≤ 3 + circuitSize gprod + 1 + circuitSize (∏ i, term i) + 1 := by
      gcongr
      apply (hm ..).trans
      simp only [circuitSize_X, Nat.add_zero]
      have h₂ := hm (C (((Fintype.card Kˣ : K)^Fintype.card (Option σ))⁻¹) * X (.inr (.inr 0)))
          (X (.inr (.inr 1)))
      have h₁ := hm (C (((Fintype.card Kˣ : K)^Fintype.card (Option σ))⁻¹)) (X (.inr (.inr 0)))
      simp only [circuitSize_C, circuitSize_X, Nat.add_zero] at h₁ h₂
      omega
    _ ≤ _ := by unfold entryGateBudget; omega

/-- The circuit selected before the row, column, or grid tuple is known computes all
their summands within the same gate bound. -/
theorem exists_entryCircuit (φ : E →+* K) (q w s : ℕ)
    (g : ι → MvPolynomial (Option σ) E) (hg : ∀ t, circuitSize (g t) ≤ s)
    (hwidth : (q-1) * ∑ t, (g t).totalDegree < 2^w) :
    ∃ n ≤ entryGateBudget (Fintype.card ι) (Fintype.card (Option σ)) s
        (q-1).size (Fintype.card Kˣ-1).size w, ∃ c : Circuit K (EntryInput σ w) n,
      ∀ (a b : E) (e μ k : Exponent σ) (x : Option σ → Kˣ) (bits : Option σ → Fin w → Bool)
        (valid : Bool),
        (valid = true ↔ inShiftedBox e (sourceIndex q (k-μ)) ((q-1)*∑ t, (g t).totalDegree)) →
        (valid = true → ∀ i j, bits i j = ((sourceIndex q (k-μ) i - e i).toNat).testBit j.val) →
        c.eval id (entryAssignment x bits valid (φ a) (φ b)) =
          pathSummand φ q g a b e μ k x := by
  obtain ⟨c, hc⟩ := circuitSize_spec (entryPolynomial φ q w g)
  refine ⟨_, circuitSize_entryPolynomial φ q w s g hg, c, ?_⟩
  intro a b e μ k x bits valid hv hb
  let z := entryAssignment x bits valid (φ a) (φ b)
  have he : eval z c.polynomial = c.eval id z := by
    rw [Circuit.polynomial, Circuit.eval_hom]
    congr 1 <;> funext i <;> simp
  rw [← he, hc]
  exact eval_entryPolynomial φ q w g a b e μ k x bits valid hv hb hwidth

end ResidueFourier

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.ResiduePinRates
section


/-!
# Binary widths on the actual selected residue box

One bound on the coordinate count and on the binary lengths of the scalar
field, input degree and total chart degree suffices for the box addresses,
the Cartier power and the finite interpolation field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueRates

open Branch ResidueBox ResiduePins VPVNP

/-- Bit bound for the chosen extraction power on inputs with common size ceiling M. -/
def powerBits (M : ℕ) :=
  let b := 2*M+7
  let c := ((b+2)*(4*(M+3))+2)*(M+1)
  M+(c+b)+c*M

/-- Bit and dimension ceiling for the interpolation field, the power and the box. -/
def gridBits (M : ℕ) := powerBits M + 2*M + 8

theorem polynomiallyBounded_gridBits : PolynomiallyBounded gridBits := by
  let n := PolynomiallyBounded.id
  let k := PolynomiallyBounded.const
  have b := ((k 2).mul n).add (k 7)
  have c := (((b.add (k 2)).mul ((k 4).mul (n.add (k 3)))).add (k 2)).mul (n.add (k 1))
  exact (((n.add (c.add b)).add (c.mul n)).add ((k 2).mul n)).add (k 8)

/-- The padded pin has `h+2` fields of `M+6` bits. The same numerical ceiling
also bounds the binary lengths of the interpolation interval and its field. -/
theorem chart_bit_bounds {h L S card q D N M : ℕ} (hh : h ≤ M) (hL : L ≤ 2^M)
    (hS : S ≤ 2^M) (hE : card ≤ 2^M) (hD : D ≤ M)
    (hq : q ≤ card * max (chartBoxPoleBudget h (radius L S) S) 1)
    (hN : N ≤ card * ((q-1)*S+1)) :
    let H := radius L S
    let width := (q-1)*S
    D ≤ 2^(M+6) ∧ 2*H < 2^(M+6) ∧
      Nat.clog 2 q ≤ powerBits M ∧ Nat.clog 2 H ≤ gridBits M ∧
      Nat.clog 2 width ≤ gridBits M ∧ Nat.clog 2 N ≤ gridBits M ∧
      (h+2)*(M+6) ≤ (M+2)*(M+6) := by
  intro H width
  have hm : M ≤ 2^M := (Nat.lt_two_pow_self : M < 2^M).le
  have hp : 0 < 2^M := pow_pos (by decide) _
  have hH : H ≤ 2^(M+4) := by
    dsimp only [H, radius]
    rw [pow_add]
    omega
  have hdeg : boxEliminantInputDegree h H S ≤ 2^(2*M+7) := by
    dsimp only [boxEliminantInputDegree]
    have ha : h*H ≤ 2^M * 2^(M+4) := Nat.mul_le_mul (hh.trans hm) hH
    have hs : 2^M ≤ 2^M * 2^M := Nat.le_mul_of_pos_right _ hp
    rw [two_mul, pow_add, pow_add]
    rw [pow_add] at ha hH
    norm_num only [Nat.reducePow] at ha hH ⊢
    rw [← Nat.mul_assoc] at ha
    omega
  have hb := chart_box_pin_power_bits hE hdeg hq
  have hq' : Nat.clog 2 q ≤ powerBits M := by
    dsimp only [powerBits]
    apply hb.trans
    gcongr
  have hQ : q ≤ 2^powerBits M := (Nat.le_pow_clog (by decide) q).trans (Nat.pow_le_pow_right (by decide) hq')
  have hw : width ≤ 2^(powerBits M + M) := by
    rw [pow_add]
    exact Nat.mul_le_mul ((Nat.sub_le ..).trans hQ) hS
  have hN' : N ≤ 2^(powerBits M+2*M+1) := by
    have hw1 : width+1 ≤ 2^(powerBits M+M+1) := by
      rw [pow_succ]
      have : 0 < 2^(powerBits M+M) := pow_pos (by decide) _
      omega
    have hn := hN.trans (Nat.mul_le_mul hE hw1)
    rw [← pow_add] at hn
    convert hn using 1
    congr 1
    omega
  have h6 : M+6 ≤ gridBits M := by unfold gridBits; omega
  have hd6 := hD.trans (hm.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (show M ≤ M+6 by omega)))
  have ht6 : 2*H < 2^(M+6) := by
    rw [pow_add] at hH ⊢
    omega
  refine ⟨hd6,ht6,hq', (Nat.clog_le_of_le_pow hH).trans (by omega),?_,?_, Nat.mul_le_mul_right _ (by omega)⟩
  · exact (Nat.clog_le_of_le_pow hw).trans (by unfold gridBits; omega)
  · exact (Nat.clog_le_of_le_pow hN').trans (by unfold gridBits; omega)

end ResidueRates

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0289
section


-- SOURCE OAI.Computability.BorderVNP.ParseBatchVerifierMarkerSort
section
/-!
# Sparse histogram verification by sorted end markers

Use rows are tagged zero; each label has one end-marker row tagged one, with
a proposed position in the low bits. Padding is tagged by a separate high bit.
A single Batcher sort and local comparisons with hardwired output positions
certify all the proposed ranks simultaneously.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchCounts

open VPVNP.VerifierNetwork ParseBatchVerifier ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin

variable {U P : Type*} {a b : ℕ}

/-- Binary use labels followed by one guessed rank word per possible label. -/
abbrev MarkerPins (U : Type*) (a b : ℕ) := (U × Fin a) ⊕ (Fin (2^a) × Fin b)

/-- The numerical label obtained by reading the bits of one occurrence. -/
noncomputable def readLabel (z : MarkerPins U a b → Bool) (u : U) : Fin (2^a) :=
  numberWords a (fun j => z (.inl (u,j)))

def zeroCode (w : ℕ) : Fin (2^w) := ⟨0, Nat.two_pow_pos _⟩

noncomputable def prepare (row : Rows U (2^a) P) :
    Fin ((b+1+a)+1) → Expr (MarkerPins U a b) :=
  match row with
  | .inl u => word (.const false) (fun j => .input (.inl (u,j))) (.const false)
      (fun _ => .const false)
  | .inr (.inl i) => word (.const false) (fun j => .const ((numberWords a).symm i j)) (.const true)
      (fun j => .input (.inr (i,j)))
  | .inr (.inr _) => word (.const true) (fun j => .const ((numberWords a).symm (zeroCode a) j))
      (.const false) (fun _ => .const false)

private noncomputable def rowWord (z : MarkerPins U a b → Bool) :
    Rows U (2^a) P → Fin ((b+1+a)+1) → Bool
  | .inl u => word false (fun j => z (.inl (u,j))) false (fun _ => false)
  | .inr (.inl i) => word false ((numberWords a).symm i) true (fun j => z (.inr (i,j)))
  | .inr (.inr _) => word true ((numberWords a).symm (zeroCode a)) false (fun _ => false)

private theorem prepare_eval (row : Rows U (2^a) P) (z : MarkerPins U a b → Bool) :
    (fun j => (prepare row j).eval z) = rowWord z row := by
  rcases row with u | i | p <;> exact word_map (StatementCircuit.Expr.eval z) ..

private theorem word_size {σ : Type*} {a b : ℕ} (p m : Expr σ) (l : Fin a → Expr σ)
    (v : Fin b → Expr σ) (hp : p.size = 1) (hm : m.size = 1) (hl : ∀ i, (l i).size = 1)
    (hv : ∀ i, (v i).size = 1) (j : Fin ((b+1+a)+1)) : (word p l m v j).size = 1 := by
  have he := word_map StatementCircuit.Expr.size p l m v
  have hc : word (1 : ℕ) (fun _ : Fin a => 1) 1 (fun _ : Fin b => 1) = fun _ => 1 := by
    have hz := word_map (fun _ : Unit => (1 : ℕ)) () (fun _ : Fin a => ()) () (fun _ : Fin b => ())
    exact hz.symm
  change (StatementCircuit.Expr.size ∘ word p l m v) j = _
  rw [he, hp, hm, show StatementCircuit.Expr.size ∘ l = fun _ => 1 from funext hl,
    show StatementCircuit.Expr.size ∘ v = fun _ => 1 from funext hv, hc]

private theorem prepare_size (row : Rows U (2^a) P) (j : Fin ((b+1+a)+1)) :
    (prepare row j).size = 1 := by
  rcases row with u | i | p <;> exact word_size _ _ _ _ rfl rfl (fun _ => rfl) (fun _ => rfl) j

private theorem row_key (z : MarkerPins U a b → Bool) (row : Rows U (2^a) P) :
    value (rowWord z row) / 2^b = key (readLabel z) row := by
  rcases row with u | i | p
  · simp [rowWord, word_key, key, readLabel, numberWords]
  · simp [rowWord, word_key, key]
  · simp [rowWord, word_key, key, zeroCode]

noncomputable def positionCheck (i : Fin (2^b)) : Expr (Pins b ((b+1+a)+1)) :=
  .or (.not (.input (i, tagPin a b))) <| every (fun j : Fin b =>
    let bit : Expr (Pins b ((b+1+a)+1)) := .input (i, positionPin a b j)
    if (numberWords b).symm i j then bit else .not bit)

private theorem positionCheck_eval (i : Fin (2^b)) (z : Pins b ((b+1+a)+1) → Bool) :
    (positionCheck i).eval z = true ↔
      z (i,tagPin a b) = true → value (fun j => z (i,positionPin a b j)) = i.val := by
  have bitCheck (j : Fin b) :
      (if (numberWords b).symm i j then (.input (i,positionPin a b j) : Expr _)
        else .not (.input (i,positionPin a b j))).eval z = true ↔
        z (i,positionPin a b j) = (numberWords b).symm i j := by
    cases (numberWords b).symm i j <;> simp [StatementCircuit.Expr.eval]
  have whole : (∀ j, z (i,positionPin a b j) = (numberWords b).symm i j) ↔
      value (fun j => z (i,positionPin a b j)) = i.val := by
    rw [← value_encode i, (value_injective b).eq_iff, funext_iff]
  cases h : z (i,tagPin a b) <;> simp [positionCheck, StatementCircuit.Expr.eval, every_eval, h, bitCheck, whole]

private theorem positionCheck_size (i : Fin (2^b)) : (positionCheck (a := a) i).size ≤ 3*b+4 := by
  apply Nat.le_trans ?_ (Nat.le_refl _)
  have hs := every_size (fun j : Fin b =>
    let bit : Expr (Pins b ((b+1+a)+1)) := .input (i,positionPin a b j)
    if (numberWords b).symm i j then bit else .not bit) 2 (fun j => by split <;> simp [StatementCircuit.Expr.size])
  dsimp [positionCheck, StatementCircuit.Expr.size] at *
  omega

variable [Fintype U] [Fintype P]

/-- The physical histogram sorting circuit checks all ranks with one sorting network. -/
noncomputable def markerFrame (layout : Fin (2^b) ≃ Rows U (2^a) P) :
    Frame (MarkerPins U a b) Unit :=
  let raw := (Frame.initial id).step (fun ij : Pins b ((b+1+a)+1) => prepare (layout ij.1) ij.2)
  ((phases b le_rfl raw).step positionCheck).step (fun _ => every fun i => .input i)

omit [Fintype P] in
private theorem rowFrame_eval (layout : Fin (2^b) ≃ Rows U (2^a) P) (z : MarkerPins U a b → Bool)
    (i : Fin (2^b)) (j : Fin ((b+1+a)+1)) :
    ((Frame.initial id).step (fun ij : Pins b ((b+1+a)+1) => prepare (layout ij.1) ij.2)).eval z (i,j) =
      rowWord z (layout i) j := by
  have hi : (Frame.initial (id : MarkerPins U a b → MarkerPins U a b)).eval z = z :=
    funext fun v => Frame.initial_eval id z v
  simpa only [Frame.step_eval, hi] using congrFun (prepare_eval (layout i) z) j

/-- The guessed words passing the sorted-row checks are exactly the true marker ranks.
The permutation argument includes every copy of a repeated use row. -/
theorem markerFrame_eval (layout : Fin (2^b) ≃ Rows U (2^a) P) (z : MarkerPins U a b → Bool) :
    (markerFrame layout).eval z () = true ↔
      ∀ i : Fin (2^a), value (fun j => z (.inr (i,j))) = markerRank (readLabel z) i := by
  let f := (Frame.initial id).step (fun ij : Pins b ((b+1+a)+1) => prepare (layout ij.1) ij.2)
  let s := phases b le_rfl f
  obtain ⟨π, hπ⟩ := phases_order f z
  let e := π.trans layout
  have wire (i j) : s.eval z (i,j) = rowWord z (e i) j :=
    (hπ i j).trans (rowFrame_eval layout z (π i) j)
  have hs : Monotone (fun i => key (readLabel z) (e i)) := by
    intro i j hij
    change key (readLabel z) (e i) ≤ key (readLabel z) (e j)
    rw [← row_key z (e i), ← row_key z (e j)]
    apply Nat.div_le_div_right
    have ei : rowWord z (e i) = fun v => s.eval z (i,v) := (funext (wire i)).symm
    have ej : rowWord z (e j) = fun v => s.eval z (j,v) := (funext (wire j)).symm
    rw [ei, ej]
    exact phases_monotone f z hij
  change ((s.step positionCheck).step (fun _ : Unit => every fun i => .input i)).eval z () = true ↔ _
  simp only [Frame.step_eval, every_eval, StatementCircuit.Expr.eval, positionCheck_eval]
  constructor
  · intro h i
    let u := e.symm (.inr (.inl i))
    have hu : e u = .inr (.inl i) := e.apply_symm_apply _
    have step := h u
    simp only [wire, hu, rowWord, word_tag, true_implies, word_position] at step
    exact step.trans (marker_rank_eq (readLabel z) e hs i)
  · intro h i
    rcases hi : e i with u | l | p
    · simp [wire, hi, rowWord]
    · simp only [wire, hi, rowWord, word_tag, true_implies, word_position]
      exact (h l).trans ((marker_rank_eq (readLabel z) e hs l).symm.trans
        (congrArg Fin.val (e.symm_apply_eq.mpr hi.symm)))
    · simp [wire, hi, rowWord]

omit [Fintype P] in
/-- The sole sort and all surrounding scans charge a polynomial in word width
per row. No loop over all parameters is performed for any occurrence. -/
theorem markerFrame_size (layout : Fin (2^b) ≃ Rows U (2^a) P) :
    (markerFrame layout).size ≤ 2^b * ((b+1+a+1) + b^2*(24*(b+1+a+1)+1) + (3*b+4)+2) + 1 := by
  let f := (Frame.initial id).step (fun ij : Pins b ((b+1+a)+1) => prepare (layout ij.1) ij.2)
  have h₁ := Frame.step_size_le (Frame.initial id) (fun ij : Pins b ((b+1+a)+1) => prepare (layout ij.1) ij.2) 1
    (fun ij => (prepare_size _ _).le)
  change f.size ≤ _ at h₁
  simp only [Frame.initial_size, zero_add, Fintype.card_prod, Fintype.card_fin, mul_one] at h₁
  have h₂ := phases_size b le_rfl f
  have h₃ := Frame.step_size_le (phases b le_rfl f) positionCheck (3*b+4) (fun i => positionCheck_size i)
  have h₄ := Frame.step_size_le ((phases b le_rfl f).step positionCheck) (fun _ : Unit => every fun i => .input i)
    (2 * 2^b + 1) (fun _ => every_size _ 1 (fun _ => le_rfl))
  simp only [Fintype.card_fin, Fintype.card_unit, one_mul] at h₃ h₄
  change _ ≤ _ at h₄
  exact h₄.trans (by nlinarith only [h₁,h₂,h₃])

end ParseBatchCounts

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverDeckProductKey
section
/-!
# Binary keys for sparse product-cover tables

A product residue is keyed by the concatenated canonical quaternion address
wires of its factors. Sorting records by these keys needs one row per residue
even when many binary keys do not encode a tile.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open BorderVNP.StackFrame

/-- Width of the ordinary binary sort key for a product residue. -/
abbrev keyWidth (q d : ℕ) := q * (width d * 3)

/-- Fixed ordering of the product factor, quaternion position, and symbol. -/
def keySlots (q d : ℕ) : Fin q × Slots (width d) ≃ Fin (keyWidth q d) :=
  let symbol : Option Bool ≃ Fin 3 :=
    (Equiv.optionCongr finTwoEquiv.symm).trans (finSuccEquiv 2).symm
  let slot := (Equiv.prodCongr (Equiv.refl (Fin (width d))) symbol).trans finProdFinEquiv
  (Equiv.prodCongr (Equiv.refl (Fin q)) slot).trans finProdFinEquiv

/-- Flattened product-address wires in numerical sort order. -/
def keyWord (q d : ℕ) (x : Fin q → Deck d) (b : Fin (keyWidth q d)) : Bool :=
  let i := (keySlots q d).symm b
  deckWires d (x i.1) i.2

@[simp] theorem keyWord_slot (q d : ℕ) (x : Fin q → Deck d) (i : Fin q) (j : Slots (width d)) :
    keyWord q d x (keySlots q d (i,j)) = deckWires d (x i) j := by simp [keyWord]

/-- A sparse numerical key directly readable from the quaternion wires. -/
noncomputable def productKey (q d : ℕ) : (Fin q → Deck d) ↪ Fin (2^(keyWidth q d)) where
  toFun x := ParseBatchCounts.numberWords _ (keyWord q d x)
  inj' := by
    intro x y h
    have hword := (ParseBatchCounts.numberWords _).injective h
    funext i
    apply deckWires_injective
    funext j
    simpa using congrFun hword (keySlots q d (i,j))

@[simp] theorem encode_productKey (q d : ℕ) (x : Fin q → Deck d) :
    (ParseBatchCounts.numberWords _).symm (productKey q d x) = keyWord q d x := by
  exact (ParseBatchCounts.numberWords _).symm_apply_apply _

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverDeckGreedy
section
/-!
# Completing a deterministic deck translation down the tower

At each level the procedure chooses the first child minimizing the exact
histogram score. At the final level conditioning on the chosen residue is
conditioning on the translation itself. The resulting translation therefore
has no larger squared-deviation increment than the initial conditional mean.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

private theorem product_reduce_self (q l : ℕ) (x : Fin q → Deck l) :
    productReduction q (le_rfl : l ≤ l) x = x := by
  funext i
  change deckReduction le_rfl (x i) = x i
  obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective _ (x i)
  rw [← hg]
  rfl

private theorem self_mean (q l : ℕ) (f : (Fin q → Deck l) → ℚ) (x : Fin q → Deck l) :
    CoverDeck.residueMean (productReduction q (le_rfl : l ≤ l)) f x = f x := by
  have he : CoverDeck.fiber (productReduction q (le_rfl : l ≤ l)) x = {x} := by
    ext y
    simp [CoverDeck.fiber,product_reduce_self]
  simp [CoverDeck.residueMean,CoverDeck.histogram,he]

/-- Ascending canonical quaternion-address order breaks ties at every level. -/
noncomputable def digitChildren (q d : ℕ) (v : Fin q → Deck d) : List (Fin q → Deck (d+1)) :=
  letI := LinearOrder.lift' (AddressCircuit.productKey q (d+1)) (AddressCircuit.productKey q (d+1)).injective
  (CoverDeck.fiber (productReduction q (Nat.le_succ d)) v).sort

/-- Resolve `k` successive translation digits, retaining the selected
parent residue between steps. -/
noncomputable def refineDigits {B : Type*} [Fintype B] (q d l : ℕ)
    (prior candidate : B → (Fin q → Deck l) → ℚ) (mean : B → ℚ) (start : Fin q → Deck d) :
    (k : ℕ) → d+k ≤ l → Option (Fin q → Deck (d+k))
  | 0, _ => some start
  | k+1, hk => (refineDigits q d l prior candidate mean start k (by omega)).bind fun v =>
    CoverDeck.chooseResidue (CoverDeck.conditionalScore (productReduction q hk) prior candidate mean)
      (digitChildren q (d+k) v)

private theorem resolve_mean {B : Type*} [Fintype B] (q d l : ℕ)
    (prior candidate : B → (Fin q → Deck l) → ℚ) (mean : B → ℚ) (start : Fin q → Deck d)
    (k : ℕ) (hk : d+k ≤ l) :
    ∃ v, refineDigits q d l prior candidate mean start k hk = some v ∧
      CoverDeck.residueMean (productReduction q hk) (CoverDeck.increment prior candidate mean) v ≤
      CoverDeck.residueMean (productReduction q (show d ≤ l by omega))
        (CoverDeck.increment prior candidate mean) start := by
  induction k with
  | zero => exact ⟨start,rfl,le_rfl⟩
  | succ k ih =>
    obtain ⟨v,hv,hprior⟩ := ih (by omega)
    have hlist (w) : w ∈ digitChildren q (d+k) v ↔
        productReduction q (Nat.le_succ (d+k)) w = v := by
      simp [digitChildren,CoverDeck.fiber]
    obtain ⟨u,hu,_,hule⟩ := choose_product_digit q (d+k) l hk prior candidate mean
      v (digitChildren q (d+k) v) hlist
    exact ⟨u, by rw [refineDigits,hv,Option.bind_some]; exact hu, hule.trans hprior⟩

/-- Resolving every remaining digit returns an actual translation whose
unconditional increment in the selected placement meets the original
conditional bound. -/
theorem refineDigits_complete {B : Type*} [Fintype B] (q d k : ℕ)
    (prior candidate : B → (Fin q → Deck (d+k)) → ℚ) (mean : B → ℚ)
    (start : Fin q → Deck d) :
    ∃ v, refineDigits q d (d+k) prior candidate mean start k le_rfl = some v ∧
      CoverDeck.increment prior candidate mean v ≤
      CoverDeck.residueMean (productReduction q (show d ≤ d+k by omega))
        (CoverDeck.increment prior candidate mean) start := by
  obtain ⟨v,hv,h⟩ := resolve_mean q d (d+k) prior candidate mean start k le_rfl
  exact ⟨v,hv,by rwa [self_mean] at h⟩

/-- The level-one starting residue is unique, so the fully resolved translation
meets the expectation over all product deck translations. -/
theorem refineDigits_uniform {B : Type*} [Fintype B] (q k : ℕ)
    (prior candidate : B → (Fin q → Deck (1+k)) → ℚ) (mean : B → ℚ) :
    ∃ v, refineDigits q 1 (1+k) prior candidate mean 1 k le_rfl = some v ∧
      CoverDeck.increment prior candidate mean v ≤
        (∑ h, CoverDeck.increment prior candidate mean h) / Fintype.card (Fin q → Deck (1+k)) := by
  have hroot (v : Deck 1) : v = 1 := by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ v
    exact (QuotientGroup.eq_one_iff _).mpr g.property
  have hπ (h : Fin q → Deck (1+k)) : productReduction q (show 1 ≤ 1+k by omega) h = 1 :=
    funext fun i => hroot _
  obtain ⟨v,hv,h⟩ := refineDigits_complete q 1 k prior candidate mean 1
  exact ⟨v,hv,by simpa [CoverDeck.residueMean,CoverDeck.histogram,CoverDeck.fiber,hπ] using h⟩

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverDeckChildFrames
section
/-!
# Listing the children of a dynamically supplied product-cover residue

One shared literal test identifies each possible parent in the public table.
The second gate layer reads the addresses of that parent's children in
ascending canonical order. The number of tests is the number of actual
parent tiles, independently of the ambient binary key space.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open VPVNP.VerifierNetwork (Frame)
open VPVNP.VerifierMachineDecode
open BinPackingGames.Foundations.Complexity.CookLevin

/-- Number of children of any parent at the given level. -/
noncomputable def childCount (q d : ℕ) :=
  (CoverDeck.fiber (productReduction q (Nat.le_succ d)) 1).card

/-- The first quotient layer may be smaller than later layers. Every layer
used in digit refinement has at most this fixed number of children. -/
theorem childCount_le (q d : ℕ) (hd : 1 ≤ d) : childCount q d ≤ 7^(3*q) := by
  rcases d with _ | _ | d
  · omega
  · have h := Finset.card_le_univ (CoverDeck.fiber (productReduction q (Nat.le_succ 1)) 1)
    simp only [Fintype.card_fun,Fintype.card_fin,← Nat.card_eq_fintype_card (α := Deck _),deck_card] at h
    exact h.trans ((Nat.pow_le_pow_left tileCount_two_bounds.2 q).trans_eq (pow_mul ..).symm)
  · exact (product_children_card q d 1).le

/-- The fiber over the identity contains the identity. -/
theorem childCount_pos (q d : ℕ) : 0 < childCount q d := by
  exact Finset.card_pos.mpr ⟨1,by simp [CoverDeck.fiber]⟩

/-- The ordered child list has the same length at each parent. -/
theorem digitChildren_length (q d : ℕ) (u : Fin q → Deck d) :
    (digitChildren q d u).length = childCount q d := by
  simpa [digitChildren,childCount] using
    CoverDeck.fiber_card_eq_kernel _ (productReduction_surjective q (Nat.le_succ d)) u

/-- The child with a specified position in the ordered list. -/
noncomputable def childAt (q d : ℕ) (u : Fin q → Deck d) (j : Fin (childCount q d)) :
    Fin q → Deck (d+1) := (digitChildren q d u)[j.val]'(by rw [digitChildren_length]; exact j.isLt)

theorem childAt_list (q d : ℕ) (u : Fin q → Deck d) :
    List.ofFn (childAt q d u) = digitChildren q d u := by
  apply List.ext_getElem (by simp [digitChildren_length])
  intros
  simp [childAt]

def parentTest (q d : ℕ) (u : Fin q → Deck d) :=
  matchAt (keyWidth q d) 0 (List.ofFn (keyWord q d u))

private theorem parentTest_eval (q d : ℕ) (u v : Fin q → Deck d) :
    (parentTest q d v).eval (keyWord q d u) = decide (u = v) := by
  apply Bool.eq_iff_iff.mpr
  simp only [parentTest,eval_matchAt_drop,Nat.zero_le,List.drop_zero,true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨t,ht⟩
    have hlen := congrArg List.length ht
    simp only [List.length_append,List.length_ofFn] at hlen
    have hempty : t = [] := List.length_eq_zero_iff.mp (by omega)
    have hw := List.ofFn_injective (by simpa [hempty] using ht)
    apply (productKey q d).injective
    exact congrArg (ParseBatchCounts.numberWords _) hw
  · rintro rfl
    exact ⟨[],by simp⟩

noncomputable def parentFlags (q d : ℕ) : Frame (Fin (keyWidth q d)) (Fin q → Deck d) :=
  (Frame.initial id).step (parentTest q d)

private theorem parentFlags_size (q d : ℕ) : (parentFlags q d).size ≤
    Fintype.card (Fin q → Deck d) * (3 * keyWidth q d + 1) := by
  apply (Frame.step_size_le (Frame.initial id) (parentTest q d) _ ?_).trans_eq (Nat.zero_add _)
  intro u
  simpa [parentTest] using size_matchAt (keyWidth q d) 0 (List.ofFn (keyWord q d u))

/-- Shared parent equality tests followed by hardwired table reads. -/
noncomputable def childrenFrame (q d : ℕ) :
    Frame (Fin (keyWidth q d)) (Fin (childCount q d) × Fin (keyWidth q (d+1))) :=
  (parentFlags q d).step fun p =>
    StatementCircuit.table (fun u => keyWord q (d+1) (childAt q d u p.1) p.2)
      StatementCircuit.Expr.input true

/-- On canonical product-address wires, every output row is the indicated
child of the supplied parent. -/
theorem childrenFrame_eval (q d : ℕ) (u : Fin q → Deck d) (j : Fin (childCount q d))
    (b : Fin (keyWidth q (d+1))) :
    (childrenFrame q d).eval (keyWord q d u) (j,b) = keyWord q (d+1) (childAt q d u j) b := by
  rw [childrenFrame,Frame.step_eval]
  have hf (v : Fin q → Deck d) :
      (StatementCircuit.Expr.input v).eval ((parentFlags q d).eval (keyWord q d u)) = decide (u=v) := by
    have hid : (Frame.initial id).eval (keyWord q d u) = keyWord q d u :=
      funext (Frame.initial_eval id (keyWord q d u))
    simpa [parentFlags,StatementCircuit.Expr.eval,hid] using parentTest_eval q d u v
  simpa using StatementCircuit.eval_table ((parentFlags q d).eval (keyWord q d u))
    (fun v => keyWord q (d+1) (childAt q d v j) b) StatementCircuit.Expr.input u hf true

/-- The table circuit has linear cost in the actual number of parents at
fixed output arity and key width. -/
theorem childrenFrame_size (q d : ℕ) : (childrenFrame q d).size ≤
    Fintype.card (Fin q → Deck d) * (3 * keyWidth q d + 1) +
    (childCount q d * keyWidth q (d+1)) * (Fintype.card (Fin q → Deck d) * 4 + 1) := by
  unfold childrenFrame
  have h := Frame.step_size_le (parentFlags q d)
    (fun (p : Fin (childCount q d) × Fin (keyWidth q (d+1))) =>
      StatementCircuit.table (fun u => keyWord q (d+1) (childAt q d u p.1) p.2)
        StatementCircuit.Expr.input true) _ (fun _ => StatementCircuit.size_table_le _ _ _ 1 (fun _ => le_rfl))
  simp only [Fintype.card_prod,Fintype.card_fin] at h
  exact h.trans (Nat.add_le_add_right (parentFlags_size q d) _)

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDeckChoice
section
/-! # First minimizing child in a batch of unsigned exact scores -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckChoice

open VPVNP.VerifierNetwork ParseBatchVerifier ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {m w : ℕ}

/-- Earlier candidates must be strictly more expensive. Later candidates may tie. -/
def wins (i : Fin m) : Expr (Fin m × Fin w) := every (fun j : Fin m =>
  if j < i then .not (leExpr (fun k => (j,k)) (fun k => (i,k)))
  else leExpr (fun k => (i,k)) (fun k => (j,k)))

/-- One-hot first-minimum selector with the original list order for ties. -/
noncomputable def firstMin (m w : ℕ) : Frame (Fin m × Fin w) (Fin m) :=
  (Frame.initial id).step wins

theorem firstMin_size (m w : ℕ) : (firstMin m w).size ≤ m * ((15*w+3)*m+1) := by
  apply (Frame.step_size_le _ _ ((15*w+3)*m+1) ?_).trans (by simp)
  intro i
  apply every_size _ (15*w+2)
  intro j
  split <;> simp [StatementCircuit.Expr.size, leExpr_size]

/-- The selector agrees with the manuscript's first-minimum list routine, including ties. -/
theorem firstMin_eval (z : Fin m × Fin w → Bool) (i : Fin m) :
    (firstMin m w).eval z i = true ↔ (List.finRange m).argmin (fun l => value (fun d => z (l,d))) = some i := by
  let f (j : Fin m) := value (fun d => z (j,d))
  have hi : (Frame.initial (id : Fin m × Fin w → _)).eval z = z := funext (Frame.initial_eval id z)
  have check (j : Fin m) :
      ((if j < i then StatementCircuit.Expr.not (leExpr (fun d : Fin w => (j,d)) (fun d => (i,d)))
        else leExpr (fun d => (i,d)) (fun d => (j,d)))).eval z = true ↔
      if j < i then f i < f j else f i ≤ f j := by
    by_cases h : j < i <;> simp [h, StatementCircuit.Expr.eval, leExpr_eval, f, Function.comp_def]
  simp only [firstMin, Frame.step_eval, hi, wins, every_eval, check, List.argmin_eq_some_iff,
    List.mem_finRange, true_and, true_implies, List.idxOf_finRange]
  change (∀ j, if j < i then f i < f j else f i ≤ f j) ↔
    (∀ j, f i ≤ f j) ∧ ∀ j, f j ≤ f i → i.val ≤ j.val
  constructor
  · intro h
    constructor
    · intro j
      by_cases hji : j < i
      · exact (show f i < f j by simpa [hji] using h j).le
      · simpa [hji] using h j
    · intro j hj
      by_contra! hji
      have hlt : j < i := hji
      exact (not_lt_of_ge hj) (by simpa [hlt] using h j)
  · rintro ⟨hm,ht⟩ j
    by_cases hji : j < i
    · rw [ite_eq_left hji]
      exact lt_of_not_ge (fun h => hji.not_ge (ht j h))
    · simpa [hji] using hm j

/-- Applying a function to an ordered child list commutes with choosing its minimum,
when the compared scores are transported exactly. -/
theorem argmin_map {T S : Type*} [LinearOrder S] (g : Fin m → T) (s : T → S) :
    (List.ofFn g).argmin s = ((List.finRange m).argmin (s ∘ g)).map g := by
  have aux (l : List (Fin m)) : (l.map g).argmin s = (l.argmin (s ∘ g)).map g := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons, List.argmin_cons, ih, List.argmin_cons]
      cases l.argmin (s ∘ g) with
      | none => rfl
      | some b =>
        simp only [Option.map_some, Function.comp_apply]
        split <;> rfl
  simpa [List.finRange, List.map_ofFn, Function.comp_def] using aux (List.finRange m)

/-- Identical weak orders, including ties, give the same first list minimum. -/
theorem argmin_congr {T R S : Type*} [LinearOrder R] [LinearOrder S]
    (a : T → R) (b : T → S) (h : ∀ i j, a i ≤ a j ↔ b i ≤ b j) (l : List T) :
    l.argmin a = l.argmin b := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [List.argmin_cons, List.argmin_cons, ih]
    cases l.argmin b with
    | none => rfl
    | some j =>
      change (if a j < a v then some j else some v) = if b j < b v then some j else some v
      have hlt : a j < a v ↔ b j < b v := by simpa only [not_le] using (h v j).not
      simp only [hlt]

end PackedDeckChoice

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.GeometryOutputModel
section
/-! # Geometry output addresses and word order

Geometry frames name bits from high to low. The literal output directory names the
validity wire first, then all word bits from low to high, as consumed by the packer.
The same gate valuation supplies both the validity check and the complete word array.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryOutput

open VPVNP VPVNP.BurstRAM GeometryFrameEncoding DiagonalResidueRAM

variable {σ : Type*} {o b w u v : ℕ}

/-- Output references grouped by word, in the order consumed by the RAM packer. -/
def refChunks (t : Table σ o b) : List (List (Ref Bool σ t.size)) :=
  List.ofFn fun i => (List.ofFn (t.bit i)).reverse

/-- Read a geometry reference after executing the one shared gate program. -/
def readBit (t : Table σ o b) (x : σ → Bool) (r : Ref Bool σ t.size) : Bool :=
  r.read id x (t.program.run x)

/-- The valid flag read by the native output guard. -/
def validBit (t : Table σ o b) (x : σ → Bool) : Bool := readBit t x t.valid

/-- Actual low-to-high output digits, with a separate list for each word. -/
def chunks (t : Table σ o b) (x : σ → Bool) : List (List Bool) :=
  (refChunks t).map (List.map (readBit t x))

@[simp] theorem chunks_length (t : Table σ o b) (x : σ → Bool) : (chunks t x).length = o := by
  simp [chunks,refChunks]

/-- Each chunk is the reverse of the named geometry wires for that word. -/
theorem chunk_eq (t : Table σ o b) (x : σ → Bool) (i : Fin o) :
    (chunks t x)[i.val]'(by simp) =
      (List.ofFn fun j => (t.bit i j).read id x (t.program.run x)).reverse := by
  simp [chunks,refChunks,readBit,List.map_reverse, List.map_ofFn, Function.comp_def]

/-- All output chunks have the frame's specified bit width, including width zero. -/
theorem chunk_width (t : Table σ o b) (x : σ → Bool) (bits : List Bool)
    (h : bits ∈ chunks t x) : bits.length = b := by
  obtain ⟨_,hr,rfl⟩ := List.mem_map.mp h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
  simp

/-- Reversing the named wires changes an MSB-first word into its LSB-first
representation with the identical natural value. -/
theorem value_reverse_ofFn (bits : Fin b → Bool) :
    TapeWord.value (List.ofFn bits).reverse = ParseBatchSort.value bits := by
  induction b with
  | zero => simp [TapeWord.value,ParseBatchSort.value]
  | succ b ih =>
    rw [List.ofFn_succ,List.reverse_cons,TapeWord.value_append,ParseBatchSort.value,ih]
    simp [TapeWord.value, Nat.mul_comm, Nat.add_comm]

/-- The packed RAM word has the same numerical value as the original geometry word. -/
theorem chunk_value (t : Table σ o b) (x : σ → Bool) (i : Fin o) :
    TapeWord.value ((chunks t x)[i.val]'(by simp)) =
      ParseBatchSort.value (fun j => (t.bit i j).read id x (t.program.run x)) := by
  rw [chunk_eq,value_reverse_ofFn]

/-- On a compiled geometry frame this is exactly the validity flag of the original circuit. -/
theorem compiled_valid {τ : Type*} [Fintype σ] (f : VerifierNetwork.Frame σ (Outputs o b))
    (pins : σ → τ ⊕ Bool) (x : τ → Bool) :
    validBit (compile f pins) x = f.eval (fun j => (pins j).elim x id) (.inr ()) :=
  valid_eval f pins x

/-- The packed output of a compiled frame gives its original MSB-first numerical word. -/
theorem compiled_chunk_value {τ : Type*} [Fintype σ] (f : VerifierNetwork.Frame σ (Outputs o b))
    (pins : σ → τ ⊕ Bool) (x : τ → Bool) (i : Fin o) :
    TapeWord.value ((chunks (compile f pins) x)[i.val]'(by simp)) =
      ParseBatchSort.value (fun j => f.eval (fun a => (pins a).elim x id) (.inl (i,j))) := by
  rw [chunk_value]
  exact congrArg ParseBatchSort.value (funext fun j => bit_eval f pins i j x)

/-- Address/bit pairs expected by the native indirect-gather loop, excluding the validity flag. -/
def outputPairs (base : ℕ) (t : Table (Fin u ⊕ Fin v) o b) (x : Fin u ⊕ Fin v → Bool) :
    List (ℕ × Bool) :=
  (refChunks t).flatten.map fun r => (address base r, readBit t x r)

/-- Literal address table. Its contents depend only on the compiled circuit and its base. -/
def referenceWords (w base : ℕ) (t : Table (Fin u ⊕ Fin v) o b) : List (Word w) :=
  word w (address base t.valid) :: (refChunks t).flatten.map (word w ∘ address base)

private theorem ref_count (t : Table σ o b) : (refChunks t).flatten.length = o*b := by
  rw [List.length_flatten]
  simp [refChunks, List.map_ofFn, Function.comp_def,List.ofFn_const]

@[simp] theorem referenceWords_length (base : ℕ) (t : Table (Fin u ⊕ Fin v) o b) :
    (referenceWords w base t).length = o*b+1 := by simp only [referenceWords,List.length_cons,List.length_map,ref_count]

@[simp] theorem outputPairs_length (base : ℕ) (t : Table (Fin u ⊕ Fin v) o b)
    (x : Fin u ⊕ Fin v → Bool) : (outputPairs base t x).length = o*b := by
  simp only [outputPairs,List.length_map,ref_count]

/-- The bit stream gathered through the directory is the concatenation of the packed chunks. -/
theorem outputPairs_bits (base : ℕ) (t : Table (Fin u ⊕ Fin v) o b) (x : Fin u ⊕ Fin v → Bool) :
    (outputPairs base t x).map Prod.snd = (chunks t x).flatten := by
  simp only [outputPairs,List.map_map, Function.comp_def, List.map_flatten, chunks]

/-- Every selected output points into the finite valuation bank, including repeated references. -/
theorem outputPairs_address_lt (base : ℕ) (t : Table (Fin u ⊕ Fin v) o b)
    (x : Fin u ⊕ Fin v → Bool) (p : ℕ × Bool) (hp : p ∈ outputPairs base t x) :
    p.1 < gateBase base u v + t.size := by
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hp
  exact address_lt base r

/-- The actual literal words and the gate-memory invariant supply the guard operand and
the complete indirect address/bit stream required by the native output reader. -/
theorem references_loaded (base ptr : ℕ) (t : Table (Fin u ⊕ Fin v) o b)
    (x : Fin u → Bool) (y : Fin v → Bool) (m : Memory w)
    (advice : Words m ptr (referenceWords w base t))
    (run : Knows base x y (t.program.run (Sum.elim x y)) m)
    (fit : gateBase base u v + t.size ≤ 2^w) :
    m ptr = word w (address base t.valid) ∧
      m (address base t.valid) = wordBit w (validBit t (Sum.elim x y)) ∧
      sourcesAt m (ptr+1) (outputPairs base t (Sum.elim x y)) := by
  change Words m ptr ([word w (address base t.valid)] ++ _) at advice
  obtain ⟨first,rest⟩ := advice.append
  refine ⟨by simpa using first ⟨0, by simp⟩,run t.valid,?_⟩
  apply sourcesAt_of_words
  · simpa only [outputPairs,List.map_map,Function.comp_def,List.length_singleton] using rest
  · intro pair hp
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hp
    exact ⟨(address_lt base r).trans_le fit, run r⟩

end GeometryOutput

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchLookupFrame
section
/-! # Shared Boolean circuit for simultaneous reads

The sort reads address bits followed by a table/read tag and a suffix. The
adjacent check reads these same physical wires after sorting. The optional
payload positions in the suffix may omit the request number and other tie breakers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchLookup

open VPVNP.VerifierNetwork BorderVNP.ParseBatchSort

/-- Physical positions of the high field of a packed word. -/
def highPin (w : ℕ) : {a : ℕ} → Fin a → Fin (w+a)
  | 0, i => i.elim0
  | _+1, i => Fin.cases 0 (fun j => (highPin w j).succ) i

/-- Physical positions of the low field after skipping the high field. -/
def lowPin {w : ℕ} : (a : ℕ) → Fin w → Fin (w+a)
  | 0, j => j
  | a+1, j => (lowPin a j).succ

private theorem repack {w a : ℕ} (z : Fin (w+a) → Bool) :
    prepend (z ∘ highPin w) (z ∘ lowPin a) = z := by
  induction a with
  | zero => rfl
  | succ a ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [prepend, highPin]
    · change (Fin.cons (α := fun _ => Bool) _ (prepend (fun j => z ((highPin w j).succ))
        (fun j => z ((lowPin a j).succ)))) j.succ = _
      rw [Fin.cons_succ]
      exact congrFun (ih (z ∘ Fin.succ)) j

/-- Decode a designated subset of the low-field pins after the address and tag. -/
def selectedPayload {p w : ℕ} (a : ℕ) (pick : Fin p → Fin w) (z : Fin ((w+1)+a) → Bool) :
    Fin p → Bool := fun j => z (lowPin a (pick j).succ)

/-- Reading the physical slice pins recovers the decoder used to prove lookup correctness. -/
theorem row_from_pins {a p w : ℕ} (pick : Fin p → Fin w) (z : Fin ((w+1)+a) → Bool) :
    fromWord w (selectedPayload a pick) z =
      ⟨value (z ∘ highPin (w+1)), z (lowPin a 0), selectedPayload a pick z⟩ := by
  let tag := z (lowPin a 0)
  let address := z ∘ highPin (w+1)
  let tail := fun j : Fin w => z (lowPin a j.succ)
  have hz : bits address tag tail = z := by
    have ht : Fin.cons tag tail = z ∘ lowPin a := by
      funext i; exact Fin.cases rfl (fun _ => rfl) i
    rw [bits, ht]
    exact repack z
  simpa only [hz] using fromWord_bits (selectedPayload a pick) address tag tail

variable {σ : Type*} [Fintype σ] {b a w p : ℕ}

/-- Sort and check all rows, selecting payload pins inside the low field. -/
noncomputable def lookupFrame (f : Frame σ (Pins b ((w+1)+a))) (pick : Fin p → Fin w) :
    Frame σ Unit :=
  adjacentFrame (phases b le_rfl f) (fun i j => (i, highPin (w+1) j))
    (fun i => (i, lowPin a 0)) (fun i j => (i, lowPin a (pick j).succ))

/-- The actual sorted circuit accepts exactly the prescribed table reads, in their original
positions. The only inputs are the table data and requests, including proposed values. -/
theorem lookupFrame_eval (f : Frame σ (Pins b ((w+1)+a))) (pick : Fin p → Fin w)
    (x : σ → Bool) (table : ℕ → Option (Fin p → Bool))
    (ht : TableSpec table (fun i => fromWord w (selectedPayload a pick) (fun j => f.eval x (i,j)))) :
    (lookupFrame f pick).eval x () = true ↔ ∀ i,
      table (value (fun j => f.eval x (i,highPin (w+1) j))) =
        some (fun j => f.eval x (i,lowPin a (pick j).succ)) := by
  rw [lookupFrame, adjacentFrame_eval]
  have hrows : pinRows (fun i j => (i, highPin (w+1) j)) (fun i => (i, lowPin a 0))
      (fun i j => (i, lowPin a (pick j).succ)) ((phases b le_rfl f).eval x) =
      fun i => fromWord w (selectedPayload a pick) (fun j => (phases b le_rfl f).eval x (i,j)) := by
    funext i
    rw [row_from_pins]
    rfl
  rw [hrows, checks_after_sort_iff f x w (selectedPayload a pick) table ht]
  simp only [row_from_pins, Function.comp_def]
  rfl

/-- Explicit gate cost of the complete sort, physical slice comparisons, and final conjunction. -/
theorem lookupFrame_size (f : Frame σ (Pins b ((w+1)+a))) (pick : Fin p → Fin w) :
    (lookupFrame f pick).size ≤ f.size + b^2 * (2^b*(24*((w+1)+a)+1)) +
      2^b*(10*(a+p)+11)+2 := by
  apply (adjacentFrame_size _ _ _ _).trans
  have h := phases_size b le_rfl f
  omega

end ParseBatchLookup

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistogramWords
section
/-! # Packing a bucket-sort record and its stable return address -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

open ParseBatchLookup ParseBatchSort

variable {α β : Type*} {k b w : ℕ}

/-- The high and low bit fields commute with evaluating or renaming every bit. -/
theorem prepend_map (f : α → β) (a : Fin k → α) (v : Fin w → α) :
    f ∘ prepend a v = prepend (f ∘ a) (f ∘ v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    simpa [prepend, Function.comp_def] using congrFun (ih (fun i => a i.succ)) j

/-- Selecting a high-field bit in a packed word returns the chosen input bit. -/
@[simp] theorem prepend_high (a : Fin k → α) (v : Fin w → α) (j : Fin k) :
    prepend a v (highPin w j) = a j := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    refine Fin.cases rfl (fun l => ?_) j
    simpa [prepend, highPin] using ih (fun i => a i.succ) l

/-- Selecting a low-field bit in a packed word returns the chosen input bit. -/
@[simp] theorem prepend_low (a : Fin k → α) (v : Fin w → α) (j : Fin w) :
    prepend a v (lowPin k j) = v j := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [prepend, lowPin] using ih (fun i => a i.succ)

/-- Sort key, query tag, original ordinal, and unsigned weight. -/
def record (address : Fin k → α) (query : α) (ordinal : Fin b → α) (weight : Fin w → α) :
    Fin (((w+b)+1)+k) → α := bits address query (prepend ordinal weight)

/-- Pin occupied by an address bit in a record. -/
def addressPin (b w : ℕ) (i : Fin k) : Fin (((w+b)+1)+k) := highPin ((w+b)+1) i

/-- Pin occupied by an ordinal bit in a record. -/
def ordinalPin (k w : ℕ) (i : Fin b) : Fin (((w+b)+1)+k) := lowPin k (highPin w i).succ

/-- Pin occupied by a weight bit in a record. -/
def weightPin (k b : ℕ) (i : Fin w) : Fin (((w+b)+1)+k) := lowPin k (lowPin b i).succ

@[simp] theorem record_address (a : Fin k → α) (q : α) (o : Fin b → α) (v : Fin w → α) (i : Fin k) :
    record a q o v (addressPin b w i) = a i := by simp [record, bits, addressPin]

@[simp] theorem record_ordinal (a : Fin k → α) (q : α) (o : Fin b → α) (v : Fin w → α) (i : Fin b) :
    record a q o v (ordinalPin k w i) = o i := by simp [record, bits, ordinalPin]

@[simp] theorem record_weight (a : Fin k → α) (q : α) (o : Fin b → α) (v : Fin w → α) (i : Fin w) :
    record a q o v (weightPin k b i) = v i := by simp [record, bits, weightPin]

/-- Evaluating a physical record evaluates each field separately. -/
theorem record_map (f : α → β) (a : Fin k → α) (q : α) (o : Fin b → α) (v : Fin w → α) :
    f ∘ record a q o v = record (f ∘ a) (f q) (f ∘ o) (f ∘ v) := by
  simp only [record, bits, prepend_map, Fin.comp_cons]

/-- Every pin belongs to one of the original fields, including the tag. -/
theorem record_const (x : α) :
    record (fun _ : Fin k => x) x (fun _ : Fin b => x) (fun _ : Fin w => x) = fun _ => x :=
  (record_map (fun _ : Unit => x) (fun _ => ()) () (fun _ => ()) (fun _ => ())).symm

/-- The high field of a return record is its original ordinal. -/
theorem ordinal_of_return (o : Fin b → Bool) (v : Fin w → Bool) :
    value (prepend o v) / 2^w = value o := by
  rw [value_prepend, Nat.mul_comm (value o), Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt (value_lt _), Nat.add_zero]

end PackedHistogram

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchKeyPins
section
/-! # Physical pins of concatenated binary keys -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchLookup

/-- Pointwise functions commute with binary field concatenation. -/
theorem map_prepend {α β : Type*} {a w : ℕ} (f : α → β)
    (high : Fin a → α) (low : Fin w → α) :
    f ∘ prepend high low = prepend (f ∘ high) (f ∘ low) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact congrFun (ih (fun k => high k.succ)) j

/-- Pointwise evaluation commutes with packing all three fields. -/
theorem map_bits {α β : Type*} {a w : ℕ} (f : α → β) (high : Fin a → α) (tag : α)
    (low : Fin w → α) : f ∘ bits high tag low = bits (f ∘ high) (f tag) (f ∘ low) := by
  simp only [bits, map_prepend]
  congr 1
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

/-- The physical high-field pins are a left inverse to packing the high field. -/
theorem high_prepend {α : Type*} {a w : ℕ} (high : Fin a → α) (low : Fin w → α) :
    prepend high low ∘ highPin w = high := by
  induction a with
  | zero => exact Subsingleton.elim ..
  | succ a ih =>
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact congrFun (ih (fun k => high k.succ)) j

/-- The physical low-field pins are a left inverse to packing the low field. -/
theorem low_prepend {α : Type*} {a w : ℕ} (high : Fin a → α) (low : Fin w → α) :
    prepend high low ∘ lowPin a = low := by
  induction a with
  | zero => rfl
  | succ a ih =>
    funext j
    exact congrFun (ih (fun k => high k.succ)) j

/-- All payload pins of a packed record read its original payload. -/
theorem selectedPayload_bits {a w : ℕ} (address : Fin a → Bool) (tag : Bool)
    (payload : Fin w → Bool) : selectedPayload a id (bits address tag payload) = payload := by
  funext j
  exact congrFun (low_prepend address (Fin.cons tag payload)) j.succ

/-- Every position of a concatenation has either a high-field or a low-field source. -/
theorem forall_prepend {α : Type*} {a w : ℕ} (P : α → Prop)
    (high : Fin a → α) (low : Fin w → α) (hh : ∀ i, P (high i)) (hl : ∀ j, P (low j)) :
    ∀ k, P (prepend high low k) := by
  induction a with
  | zero => exact hl
  | succ a ih => exact Fin.cases (hh 0) (ih (fun k => high k.succ) (fun k => hh k.succ))

end ParseBatchLookup

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchTwoReads
section
/-! # Two simultaneous child reads per preorder row

Each physical slot carries a table entry or one of the two proposed child
records. Inactive and padding slots repeat a table entry, introducing no
additional choices. A single Batcher sort and adjacent scan checks all reads.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TwoReads

open VPVNP.VerifierNetwork BorderVNP.ParseBatchSort BorderVNP.ParseBatchLookup
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {ι : Type*} {J a p : ℕ}

/-- Live fields for the table value and two requested address/value pairs per row. -/
structure Columns (ι : Type*) (J a p : ℕ) where
  /-- Table row payload. -/
  table : Fin J → Fin p → Expr ι
  /-- Only binary productions issue child reads. -/
  active : Fin J → Expr ι
  /-- The two child addresses, encoded most significant bit first. -/
  address : Fin J → Bool → Fin a → Expr ι
  /-- The depth and state requested at each child. -/
  payload : Fin J → Bool → Fin p → Expr ι

/-- The payload returned by a simultaneous read must equal the proposed payload.
An out-of-range address has no row that could satisfy this condition. -/
def Checks (c : Columns ι J a p) (z : ι → Bool) : Prop :=
  ∀ u side, (c.active u).eval z = true → ∃ v : Fin J,
    v.val = value (fun k => (c.address u side k).eval z) ∧
      (fun k => (c.table v k).eval z) = fun k => (c.payload u side k).eval z

/-- Number of Batcher address bits needed for the table and both reads. -/
def sortBits (J : ℕ) := Nat.clog 2 (3*J)

def index (hJ : 0 < J) (lane : Fin (2^(sortBits J))) : Fin J :=
  ⟨lane.val % J, Nat.mod_lt _ hJ⟩

def side (J : ℕ) (lane : Fin (2^(sortBits J))) : Option Bool :=
  if lane.val / J = 1 then some false else if lane.val / J = 2 then some true else none

def position (u : Fin J) (t : Fin 3) : Fin (2^(sortBits J)) :=
  ⟨t.val*J+u.val, lt_of_lt_of_le (by have := t.isLt; have := u.isLt; nlinarith) (Nat.le_pow_clog (by decide) _)⟩

private theorem index_position (hJ : 0 < J) (u : Fin J) (t : Fin 3) : index hJ (position u t) = u := by
  apply Fin.ext
  simp only [index, position, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt u.isLt]

private theorem side_position (hJ : 0 < J) (u : Fin J) (t : Fin 3) :
    side J (position u t) = if t.val = 1 then some false else if t.val = 2 then some true else none := by
  simp [side, position, Nat.mul_comm t.val J, Nat.mul_add_div hJ, Nat.div_eq_of_lt u.isLt]

private def tableAt (c : Columns ι J a p) (z : ι → Bool) (k : ℕ) : Option (Fin p → Bool) :=
  if h : k < J then some (fun j => (c.table ⟨k,h⟩ j).eval z) else none

private theorem tableAt_iff (c : Columns ι J a p) (z : ι → Bool) (k : ℕ) (out : Fin p → Bool) :
    tableAt c z k = some out ↔ ∃ v : Fin J, v.val = k ∧ (fun j => (c.table v j).eval z) = out := by
  constructor
  · unfold tableAt
    split
    · intro he; exact ⟨_,rfl,Option.some.inj he⟩
    · simp
  · rintro ⟨v,rfl,rfl⟩
    simp [tableAt, v.isLt]

def tableRow (c : Columns ι J a p) (z : ι → Bool) (u : Fin J) : Row (Fin p → Bool) :=
  ⟨u.val, false, fun k => (c.table u k).eval z⟩

def childRow (c : Columns ι J a p) (z : ι → Bool) (u : Fin J) (s : Bool) : Row (Fin p → Bool) :=
  ⟨value (fun k => (c.address u s k).eval z), true, fun k => (c.payload u s k).eval z⟩

def row (hJ : 0 < J) (c : Columns ι J a p) (z : ι → Bool) (lane : Fin (2^(sortBits J))) :
    Row (Fin p → Bool) :=
  let u := index hJ lane
  match side J lane with
  | none => tableRow c z u
  | some s => if (c.active u).eval z then childRow c z u s else tableRow c z u

private theorem spec (hJ : 0 < J) (c : Columns ι J a p) (z : ι → Bool) :
    TableSpec (tableAt c z) (row hJ c z) := by
  constructor
  · intro lane
    cases hs : side J lane with
    | none => simp [row, hs, tableAt, tableRow, (index hJ lane).isLt]
    | some s =>
      cases ha : (c.active (index hJ lane)).eval z <;>
        simp [row, hs, ha, tableAt, tableRow, childRow, (index hJ lane).isLt]
  · intro k val hv
    obtain ⟨u,hu,_⟩ := (tableAt_iff c z k val).mp hv
    refine ⟨position u 0, ?_⟩
    simpa [row, index_position, side_position hJ, tableRow] using hu

private theorem rows_check_iff (hJ : 0 < J) (c : Columns ι J a p) (z : ι → Bool) :
    (∀ lane, tableAt c z (row hJ c z lane).address = some (row hJ c z lane).payload) ↔ Checks c z := by
  constructor
  · intro h u s ha
    let t : Fin 3 := if s then 2 else 1
    have hh := h (position u t)
    cases s <;> simpa [row, index_position, side_position hJ, t, ha, childRow, tableAt_iff] using hh
  · intro h lane
    cases hs : side J lane with
    | none => simp [row, hs, tableRow, tableAt, (index hJ lane).isLt]
    | some s =>
      cases ha : (c.active (index hJ lane)).eval z with
      | false => simp [row, hs, ha, tableRow, tableAt, (index hJ lane).isLt]
      | true =>
        simpa [row, hs, ha, childRow, tableAt_iff] using h (index hJ lane) s ha

def tableKey (c : Columns ι J a p) (u : Fin J) :=
  bits (ParseRecords.constWord a u.val) (.const false) (c.table u)

def requestKey (c : Columns ι J a p) (u : Fin J) (s : Bool) :=
  bits (c.address u s) (.const true) (c.payload u s)

/-- Pack the table and both conditional read requests into a power-of-two block. -/
def expr (hJ : 0 < J) (c : Columns ι J a p) (lane : Fin (2^(sortBits J))) (k : Fin ((p+1)+a)) :
    Expr ι :=
  let u := index hJ lane
  match side J lane with
  | none => tableKey c u k
  | some s => mux (c.active u) (requestKey c u s k) (tableKey c u k)

private theorem decoded (hJ : 0 < J) (hwidth : J ≤ 2^a) (c : Columns ι J a p) (z : ι → Bool)
    (lane : Fin (2^(sortBits J))) :
    fromWord p (selectedPayload a id) (fun k => (expr hJ c lane k).eval z) = row hJ c z lane := by
  let E := fun e : Expr ι => e.eval z
  have tableDecoded (u : Fin J) : fromWord p (selectedPayload a id) (E ∘ tableKey c u) = tableRow c z u := by
    simp only [tableKey, map_bits, fromWord_bits, selectedPayload_bits]
    have h := ParseRecords.constWord_value z a u.val (u.isLt.trans_le hwidth)
    exact congrArg (fun v => Row.mk v false (E ∘ c.table u)) h
  have requestDecoded (u : Fin J) (s : Bool) :
      fromWord p (selectedPayload a id) (E ∘ requestKey c u s) = childRow c z u s := by
    simp only [requestKey, map_bits, fromWord_bits, selectedPayload_bits]
    rfl
  cases hs : side J lane with
  | none => simpa [expr, row, hs, E, Function.comp_def] using tableDecoded (index hJ lane)
  | some s =>
    cases ha : (c.active (index hJ lane)).eval z with
    | false => simpa [expr, row, hs, ha, mux_eval, E, Function.comp_def] using tableDecoded (index hJ lane)
    | true => simpa [expr, row, hs, ha, mux_eval, E, Function.comp_def] using requestDecoded (index hJ lane) s

/-- Compile simultaneous child lookups into a Boolean frame after any preceding shared gates. -/
noncomputable def frame {σ : Type*} [Fintype σ] [Fintype ι] (f : Frame σ ι)
    (hJ : 0 < J) (c : Columns ι J a p) : Frame σ Unit :=
  lookupFrame (f.step fun i : Pins (sortBits J) ((p+1)+a) => expr hJ c i.1 i.2) id

/-- The emitted gates check both child requests at every active row. -/
theorem frame_eval {σ : Type*} [Fintype σ] [Fintype ι] (f : Frame σ ι) (hJ : 0 < J)
    (hwidth : J ≤ 2^a) (c : Columns ι J a p) (x : σ → Bool) :
    (frame f hJ c).eval x () = true ↔ Checks c (f.eval x) := by
  let g := f.step fun i : Pins (sortBits J) ((p+1)+a) => expr hJ c i.1 i.2
  let z := f.eval x
  have dec (i) : fromWord p (selectedPayload a id) (fun k => g.eval x (i,k)) = row hJ c z i := by
    simpa only [g, z, Frame.step_eval] using decoded hJ hwidth c z i
  have htable : TableSpec (tableAt c z) (fun i => fromWord p (selectedPayload a id) (fun k => g.eval x (i,k))) := by
    simpa only [dec] using spec hJ c z
  change (lookupFrame g id).eval x () = true ↔ _
  rw [lookupFrame_eval g id x (tableAt c z) htable, ← rows_check_iff hJ c z]
  apply forall_congr'
  intro i
  rw [← dec i, row_from_pins]
  rfl

/-- Each primitive field bit is a wire selection or constant in a packed child lookup. -/
def UnitFields (c : Columns ι J a p) : Prop :=
  (∀ u j, (c.table u j).size ≤ 1) ∧ (∀ u, (c.active u).size ≤ 1) ∧
  (∀ u s j, (c.address u s j).size ≤ 1) ∧ (∀ u s j, (c.payload u s j).size ≤ 1)

private theorem expr_size (c : Columns ι J a p) (h : UnitFields c) (hJ : 0 < J)
    (lane : Fin (2^(sortBits J))) (k : Fin ((p+1)+a)) : (expr hJ c lane k).size ≤ 8 := by
  have hh (u : Fin J) : ∀ k, (tableKey c u k).size ≤ 1 :=
    forall_prepend (fun e : Expr ι => e.size ≤ 1) (ParseRecords.constWord a u.val)
      (Fin.cons (.const false) (c.table u)) (fun _ => le_rfl) (fun j => by
        induction j using Fin.cases with
        | zero => exact le_rfl
        | succ j => exact h.1 u j)
  have hq (u : Fin J) (s : Bool) : ∀ k, (requestKey c u s k).size ≤ 1 :=
    forall_prepend (fun e : Expr ι => e.size ≤ 1) (c.address u s)
      (Fin.cons (.const true) (c.payload u s)) (h.2.2.1 u s) (fun j => by
        induction j using Fin.cases with
        | zero => exact le_rfl
        | succ j => exact h.2.2.2 u s j)
  cases hs : side J lane with
  | none => simpa only [expr, hs] using (hh (index hJ lane) k).trans (by decide : 1 ≤ 8)
  | some s =>
    simp only [expr, hs, mux, StatementCircuit.Expr.size]
    have ha := h.2.1 (index hJ lane)
    have ht := hh (index hJ lane) k
    have hr := hq (index hJ lane) s k
    omega

/-- Gate cost including table packing, both reads, sorting, and the adjacent checks. -/
theorem frame_size {σ : Type*} [Fintype σ] [Fintype ι] (f : Frame σ ι) (hJ : 0 < J)
    (c : Columns ι J a p) (h : UnitFields c) :
    let b := sortBits J
    (frame f hJ c).size ≤ f.size + 2^b*((p+1)+a)*8 +
      b^2*(2^b*(24*((p+1)+a)+1)) + 2^b*(10*(a+p)+11)+2 := by
  have hs := Frame.step_size_le f (fun i : Pins (sortBits J) ((p+1)+a) => expr hJ c i.1 i.2) 8
    (fun i => expr_size c h hJ i.1 i.2)
  simp only [Pins, Fintype.card_prod, Fintype.card_fin] at hs
  exact (lookupFrame_size _ _).trans (by gcongr)

end TwoReads

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchChildWords
section
/-! # Address and label words emitted by a binary parse record -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin

/-- Three extra address bits suffice for all intermediate calculations on a whole tree. -/
def workingWidth (m g n : ℕ) := recordWidth m g n + 3

/-- The widened word range contains all input bounds and all addresses up to four
times the largest field bound. -/
theorem workingWidth_bound (m g n : ℕ) :
    4*max m (max g n) + 2 < 2 ^ workingWidth m g n := by
  have h : max m (max g n)+1 ≤ 2^recordWidth m g n :=
    Nat.le_pow_clog (by decide) _
  simp only [workingWidth, pow_add]
  omega

/-- Six most-significant-bit-first output words: left address, layer, state and then
right address, layer, state. These outputs are consumed only on a binary record. -/
def requestWordExpr (m g n u : ℕ) :
    Fin 6 → Fin (workingWidth m g n) → Expr (BitSlot (recordWidth m g n)) :=
  let w := workingWidth m g n
  let b := rawWord w 2
  ![constWord w (u+1), b, rawWord w 3,
    addWord (constWord w (u+2)) (doubleWord b),
    subWord (rawWord w 1) (incWord b), rawWord w 4]

/-- Mathematical payload of the six words from one binary production. -/
def requestValues {g n : ℕ} (u : ℕ) (d : Fin n) (b : Fin d.val) (i j : Fin g) : Fin 6 → ℕ :=
  ![u+1, b.val, i.val, u+2*(b.val+1), d.val-1-b.val, j.val]

/-- Every word of the two requests decodes to its unbounded natural number. In particular
no wrapping address or borrow changes a lookup in a valid block. -/
theorem requestWordExpr_eval {m g n : ℕ} (u : ℕ) (hu : u < 2*n)
    (a : Fin n) (h i j : Fin g) (b : Fin a.val)
    (z : BitSlot (recordWidth m g n) → Bool)
    (hz : fieldsOfBits z = pack (.inr ⟨a, h, b, i, j⟩ : GrammarLabel (Fin m × Bool) (Fin g) n))
    (k : Fin 6) :
    wordValue z (requestWordExpr m g n u k) = requestValues u a b i j k := by
  let w := workingWidth m g n
  have hh := workingWidth_bound m g n
  have ha := a.isLt
  have hb := b.isLt
  have hw : recordWidth m g n ≤ w := by dsimp [w, workingWidth]; omega
  have val (l : Fin 6) : wordValue z (rawWord w l) =
      (pack (.inr ⟨a,h,b,i,j⟩ : GrammarLabel (Fin m × Bool) (Fin g) n)).word l := by
    rw [rawWord_value hw, hz]
  have hsplit : wordValue z (rawWord w 2) = b.val := val 2
  have hlayer : wordValue z (rawWord w 1) = a.val := val 1
  have hdouble := doubleWord_value z (rawWord w 2) (by rw [hsplit]; dsimp [w]; omega)
  have hinc := incWord_value z (rawWord w 2) (by rw [hsplit]; dsimp [w]; omega)
  have hc := constWord_value z w (u+2) (by dsimp [w]; omega)
  have hadd := addWord_value z (constWord w (u+2)) (doubleWord (rawWord w 2))
    (by rw [hc, hdouble, hsplit]; dsimp [w]; omega)
  have hsub := subWord_value z (rawWord w 1) (incWord (rawWord w 2)) (by rw [hinc, hlayer, hsplit]; omega)
  fin_cases k
  · exact constWord_value z w _ (by dsimp [w]; omega)
  · exact val 2
  · exact val 3
  · change wordValue z (addWord (constWord w (u+2)) (doubleWord (rawWord w 2))) = u+2*(b.val+1)
    rw [hadd, hc, hdouble, hsplit]
    omega
  · change wordValue z (subWord (rawWord w 1) (incWord (rawWord w 2))) = a.val-1-b.val
    rw [hsub, hlayer, hinc, hsplit]
    omega
  · exact val 4

/-- Every request bit has quadratic formula size even if its ripple carry is copied.
There are six words of these bits per row. -/
theorem requestWordExpr_size (m g n u : ℕ) (k : Fin 6) (j : Fin (workingWidth m g n)) :
    (requestWordExpr m g n u k j).size ≤ 300*(workingWidth m g n+1)^2 := by
  let w := workingWidth m g n
  have raw (a : Fin 6) (i : Fin w) : ((rawWord (v := recordWidth m g n) w a i).size) ≤ 1 :=
    (rawWord_size ..).le
  have con (a : ℕ) (i : Fin w) : ((constWord w a i : Expr (BitSlot (recordWidth m g n))).size) ≤ 1 := le_rfl
  have inc (i : Fin w) : ((incWord (rawWord (v := recordWidth m g n) w 2) i).size) ≤ 16*w+22 :=
    sumWord_size_le true _ _ 1 (raw 2) (fun _ => le_rfl) i
  have hd (i : Fin w) : ((doubleWord (rawWord (v := recordWidth m g n) w 2) i).size) ≤ 1 :=
    doubleWord_size_le _ 1 (raw 2) i
  have hsum := sumWord_size_le false _ _ 1 (con (u+2)) hd j
  have hsub := subWord_size_le (rawWord w 1) (incWord (rawWord w 2)) (16*w+22)
    (fun i => (raw 1 i).trans (by omega)) inc j
  change _ ≤ 300*(w+1)^2
  fin_cases k
  · change 1 ≤ _; nlinarith
  · exact (raw 2 j).trans (by nlinarith)
  · exact (raw 3 j).trans (by nlinarith)
  · exact hsum.trans (by nlinarith)
  · exact hsub.trans (by nlinarith)
  · exact (raw 4 j).trans (by nlinarith)

end ParseRecords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchRowFrame
section
/-!
# Physical Boolean frame for the rows of a parse block

The first output flag tests the canonical encoding, the record interval, and the label
of the root. The second flag identifies rows that emit child reads. The six output
words give the two addresses and their expected layer/state payloads. The raw inputs
remain available to the other parts of the batched verifier for leaf and weight checks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin

def eqWord {ι : Type*} {w : ℕ} (a b : Fin w → Expr ι) : Expr ι :=
  (wordLE a b).and (wordLE b a)

theorem eqWord_eval {ι : Type*} {w : ℕ} (a b : Fin w → Expr ι) (z : ι → Bool) :
    (eqWord a b).eval z = true ↔ wordValue z a = wordValue z b := by
  simp only [eqWord, StatementCircuit.Expr.eval, wordLE_eval, Bool.and_eq_true, decide_eq_true_eq]
  exact le_antisymm_iff.symm

theorem eqWord_size {ι : Type*} {w : ℕ} (a b : Fin w → Expr ι)
    (ha : ∀ k, (a k).size ≤ 1) (hb : ∀ k, (b k).size ≤ 1) :
    (eqWord a b).size ≤ 30*w+3 := by
  have h := wordLE_size a b (by decide : 1 ≤ 1) ha hb
  have h' := wordLE_size b a (by decide : 1 ≤ 1) hb ha
  simp only [eqWord, StatementCircuit.Expr.size]
  omega

/-- Actual AND/OR/NOT check on one raw row, including the fixed state at index zero. -/
def localFlag {n g : ℕ} (m : ℕ) (d : Fin n) (h : Fin g) (u : Fin (2*d.val+1)) :
    Expr (BitSlot (recordWidth m g n)) :=
  let w := workingWidth m g n
  let root := if u.val = 0 then
    (eqWord (rawWord w 1) (constWord w d.val)).and (eqWord (rawWord w 0) (constWord w h.val))
    else .const true
  let inside := wordLE (rawWord w 1) (constWord w ((2*d.val - u.val)/2))
  (rawFormat m g n).and (inside.and root)

/-- The three local tests hold exactly when this row is a canonical label, fits in
its interval, and has the prescribed layer and state if it is at the root. -/
theorem localFlag_eval {n g : ℕ} (m : ℕ) (d : Fin n) (h : Fin g) (u : Fin (2*d.val+1))
    (z : BitSlot (recordWidth m g n) → Bool) :
    (localFlag m d h u).eval z = true ↔
      ∃ t, unpack m g n (fieldsOfBits z) = some t ∧ u.val + 2*depth t < 2*d.val+1 ∧
        (u.val = 0 → depth t = d.val ∧ state t = h) := by
  let w := workingWidth m g n
  have hw : recordWidth m g n ≤ w := by dsimp [w, workingWidth]; omega
  have hW := workingWidth_bound m g n
  have hidx := u.isLt
  have hd := d.isLt
  have hg := h.isLt
  have layer := rawWord_value hw 1 z
  have parent := rawWord_value hw 0 z
  change wordValue z (rawWord w 1) = (fieldsOfBits z).layer at layer
  change wordValue z (rawWord w 0) = (fieldsOfBits z).parent at parent
  have cb := constWord_value z w ((2*d.val-u.val)/2) (by dsimp [w]; omega)
  have cd := constWord_value z w d.val (by dsimp [w]; omega)
  have ch := constWord_value z w h.val (by dsimp [w]; omega)
  have payload {t : GrammarLabel (Fin m × Bool) (Fin g) n} (ht : unpack m g n (fieldsOfBits z) = some t) :
      (fieldsOfBits z).layer = depth t ∧ (fieldsOfBits z).parent = (state t).val := by
    rw [unpack_eq_some_iff.mp ht]
    rcases t with t | ⟨a,i,b,j,k⟩ <;> exact ⟨rfl,rfl⟩
  change ((rawFormat m g n).and ((wordLE (rawWord w 1) (constWord w ((2*d.val-u.val)/2))).and
    (if u.val = 0 then (eqWord (rawWord w 1) (constWord w d.val)).and
      (eqWord (rawWord w 0) (constWord w h.val)) else .const true))).eval z = true ↔ _
  by_cases hu : u.val = 0
  · simp only [hu, ite_true, StatementCircuit.Expr.eval, Bool.and_eq_true, rawFormat_eval,
      wordLE_eval, decide_eq_true_eq, eqWord_eval, layer, parent, cd, ch, true_implies,
      Nat.sub_zero, Nat.zero_add] at cb ⊢
    rw [cb]
    constructor
    · rintro ⟨⟨t,ht⟩, hl, he, hs⟩
      obtain ⟨hL,hS⟩ := payload ht
      exact ⟨t,ht,by omega, by omega, Fin.ext (hS.symm.trans hs)⟩
    · rintro ⟨t,ht,hl,he,hs⟩
      obtain ⟨hL,hS⟩ := payload ht
      exact ⟨⟨t,ht⟩, by omega, hL.trans he, hS.trans (congrArg Fin.val hs)⟩
  · simp only [hu, ite_false, StatementCircuit.Expr.eval, Bool.and_eq_true, rawFormat_eval,
      wordLE_eval, decide_eq_true_eq, layer, cb, and_true, false_implies]
    constructor
    · rintro ⟨⟨t, ht⟩, hle⟩
      have hh := (payload ht).1
      exact ⟨t, ht, by omega⟩
    · rintro ⟨t, ht, hle⟩
      have hh := (payload ht).1
      exact ⟨⟨t,ht⟩, by omega⟩

private theorem localFlag_size {n g : ℕ} (m : ℕ) (d : Fin n) (h : Fin g) (u : Fin (2*d.val+1)) :
    (localFlag m d h u).size ≤ 300*(workingWidth m g n + 1)^2 := by
  let w := workingWidth m g n
  have raw (a : Fin 6) (i : Fin w) : ((rawWord (v := recordWidth m g n) w a i).size) ≤ 1 :=
    (rawWord_size ..).le
  have con (a : ℕ) (i : Fin w) : ((constWord w a i : Expr (BitSlot (recordWidth m g n))).size) ≤ 1 := le_rfl
  have hf : (rawFormat m g n).size ≤ 165*w+40 := rawFormat_size ..
  have hi := wordLE_size _ _ (by decide : 1 ≤ 1) (raw 1) (con ((2*d.val-u.val)/2))
  have hd := eqWord_size _ _ (raw 1) (con d.val)
  have hh := eqWord_size _ _ (raw 0) (con h.val)
  change _ ≤ 300*(w+1)^2
  unfold localFlag
  split <;> simp only [StatementCircuit.Expr.size] <;> nlinarith

/-- The outputs for one row. Words are ordered as left and right address/layer/state
triples, with the most significant bit first. -/
def rowExpressions {n g : ℕ} (m : ℕ) (d : Fin n) (h : Fin g) (u : Fin (2*d.val+1)) :
    BitSlot (workingWidth m g n) → Expr (BitSlot (recordWidth m g n))
  | .inl false => localFlag m d h u
  | .inl true => .input (.inl false)
  | .inr (k,j) => requestWordExpr m g n u.val k j

/-- Parallel local frame over one tree's entire block, taking the raw record bits as its inputs. -/
noncomputable def rowFrame {n g : ℕ} (m : ℕ) (d : Fin n) (h : Fin g) :
    Frame (Fin (2*d.val+1) × BitSlot (recordWidth m g n))
      (Fin (2*d.val+1) × BitSlot (workingWidth m g n)) :=
  (Frame.initial id).step fun (t : Fin (2*d.val+1) × BitSlot (workingWidth m g n)) =>
    (rowExpressions m d h t.1 t.2).rename (fun i => (t.1,i))

/-- Each row is read directly from its own physical bits. -/
theorem rowFrame_eval {n g : ℕ} (m : ℕ) (d : Fin n) (h : Fin g) (u : Fin (2*d.val+1))
    (z : Fin (2*d.val+1) × BitSlot (recordWidth m g n) → Bool) (i : BitSlot (workingWidth m g n)) :
    (rowFrame m d h).eval z (u,i) = (rowExpressions m d h u i).eval (fun j => z (u,j)) := by
  simp [rowFrame]

/-- The frame's format/interval/root output is equivalent to the exact local conditions. -/
theorem rowFrame_valid {n g : ℕ} (m : ℕ) (d : Fin n) (h : Fin g) (u : Fin (2*d.val+1))
    (z : Fin (2*d.val+1) × BitSlot (recordWidth m g n) → Bool) :
    (rowFrame m d h).eval z (u,.inl false) = true ↔
      ∃ t, unpack m g n (fieldsOfBits fun j => z (u,j)) = some t ∧
        u.val + 2*depth t < 2*d.val+1 ∧ (u.val = 0 → depth t = d.val ∧ state t = h) := by
  rw [rowFrame_eval]
  exact localFlag_eval ..

/-- The second flag is the raw row's binary-production tag. -/
theorem rowFrame_tag {n g : ℕ} (m : ℕ) (d : Fin n) (h : Fin g) (u : Fin (2*d.val+1))
    (z : Fin (2*d.val+1) × BitSlot (recordWidth m g n) → Bool) :
    (rowFrame m d h).eval z (u,.inl true) = z (u,.inl false) :=
  rowFrame_eval ..

/-- The selected word on a checked production has the exact address, layer, or state
of the appropriate child. -/
theorem rowFrame_requestWords {n g : ℕ} (m : ℕ) (d : Fin n) (h : Fin g) (u : Fin (2*d.val+1))
    (z : Fin (2*d.val+1) × BitSlot (recordWidth m g n) → Bool)
    (a : Fin n) (v i j : Fin g) (b : Fin a.val)
    (hz : unpack m g n (fieldsOfBits fun k => z (u,k)) = some (.inr ⟨a,v,b,i,j⟩)) (k : Fin 6) :
    value (fun t => (rowFrame m d h).eval z (u,.inr (k,t))) = requestValues u.val a b i j k := by
  simp only [rowFrame_eval]
  exact requestWordExpr_eval u.val (by have := u.isLt; have := d.isLt; omega) a v i j b _
    (unpack_eq_some_iff.mp hz) k

/-- The total AND/OR/NOT gate count is linear in the number of rows times a cubic
polynomial in the working width. -/
theorem rowFrame_size {n g : ℕ} (m : ℕ) (d : Fin n) (h : Fin g) :
    let w := workingWidth m g n
    (rowFrame m d h).size ≤ (2*d.val+1) * (2+6*w) * (300*(w+1)^2) := by
  let w := workingWidth m g n
  apply (Frame.step_size_le _ _ (300*(w+1)^2) ?_).trans
  · simp only [Frame.initial_size, zero_add, Fintype.card_prod, Fintype.card_fin, card_bitSlot]
    rfl
  · rintro ⟨u, flag | ⟨k,j⟩⟩ <;> rw [StatementCircuit.Expr.size_rename]
    · cases flag
      · exact localFlag_size ..
      · exact Nat.succ_le_of_lt (Nat.mul_pos (by decide) (pow_pos (Nat.succ_pos w) _))
    · exact requestWordExpr_size ..

end ParseRecords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueIndexScale
section
/-! # Binary multiplication of the Laurent index fields by the fixed extraction power -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueIndex

open VPVNP.VerifierNetwork ParseBatchSort ParseRecords
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped Classical

variable {I : Type*} [Fintype I] {w : ℕ}

def digit (q : ℕ) (i : I) : Fin w → Expr ((I × Fin w) ⊕ (I × Fin w)) :=
  let acc : Fin w → Expr ((I × Fin w) ⊕ (I × Fin w)) := fun j => .input (.inr (i,j))
  let src : Fin w → Expr ((I × Fin w) ⊕ (I × Fin w)) := fun j => .input (.inl (i,j))
  if q % 2 = 1 then addWord (doubleWord acc) src else doubleWord acc

/-- Horner multiplication of every word by the same fixed `t`-bit natural number.
Each Horner step has its own gates and shares the preceding accumulator. -/
noncomputable def scale (I : Type*) [Fintype I] (w : ℕ) :
    ℕ → ℕ → Frame (I × Fin w) (I × Fin w)
  | 0, _ => (Frame.initial id).step fun _ => .const false
  | t+1, q => (scale I w t (q / 2)).withInput.step fun (i,j) => digit q i j

/-- Horner multiplication recovers the exact natural product whenever it fits the word. -/
theorem scale_value (t q : ℕ) (x : I × Fin w → Bool) (i : I)
    (hq : q < 2^t) (h : q * value (fun j => x (i,j)) < 2^w) :
    value (fun j => (scale I w t q).eval x (i,j)) = q * value (fun j => x (i,j)) := by
  induction t generalizing q with
  | zero =>
    have : q = 0 := by simpa using hq
    subst q
    simp only [scale, Frame.step_eval, StatementCircuit.Expr.eval, Nat.zero_mul]
    simpa using bigValue_testBit w 0
  | succ t ih =>
    let a := value (fun j => x (i,j))
    let prev := scale I w t (q/2)
    let z := prev.withInput.eval x
    let acc : Fin w → Expr ((I × Fin w) ⊕ (I × Fin w)) := fun j => .input (.inr (i,j))
    let src : Fin w → Expr ((I × Fin w) ⊕ (I × Fin w)) := fun j => .input (.inl (i,j))
    have hm := Nat.mod_add_div q 2
    have he : q / 2 < 2^t := by rw [pow_succ] at hq; omega
    have hsmall : (q/2) * a ≤ q * a := Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
    have ha := ih (q/2) he (hsmall.trans_lt h)
    have hacc : wordValue z acc = (q/2) * a := by
      simpa [wordValue,z,acc,prev,StatementCircuit.Expr.eval,a] using ha
    have hsrc : wordValue z src = a := by simp [wordValue,z,src,a,StatementCircuit.Expr.eval]
    have hd : 2 * ((q/2) * a) ≤ q*a := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    have hdouble := doubleWord_value z acc (by rw [hacc]; exact hd.trans_lt h)
    rw [hacc] at hdouble
    change value (fun j => ((prev.withInput.step (fun (k,l) => digit q k l)).eval x (i,j))) = q*a
    simp only [Frame.step_eval, digit]
    split_ifs with hp
    · change wordValue z (addWord (doubleWord acc) src) = q*a
      have heq : 2 * ((q/2)*a) + a = q*a := by
        calc
          _ = (2*(q/2)+1)*a := by ring
          _ = q*a := by congr 1; omega
      rw [addWord_value z _ _ (by rw [hdouble,hsrc,heq]; exact h),hdouble,hsrc,heq]
    · change wordValue z (doubleWord acc) = q*a
      rw [hdouble, ← Nat.mul_assoc]
      congr 1
      omega

omit [Fintype I] in
private theorem digit_size (q : ℕ) (i : I) (j : Fin w) :
    (digit q i j).size ≤ 64*(w+1) := by
  unfold digit
  split
  · exact (sumWord_size_le false _ _ 1 (fun l => doubleWord_size_le _ 1 (fun _ => le_rfl) l)
      (fun _ => le_rfl) j).trans (by omega)
  · exact (doubleWord_size_le _ 1 (fun _ => le_rfl) j).trans (by omega)

/-- All coordinate products use at most a cubic number of gates in word width and a
linear number in the number of input coordinates. -/
theorem scale_size (t q : ℕ) :
    (scale I w t q).size ≤ (t+1) * (Fintype.card I * w * (64*(w+1))) := by
  induction t generalizing q with
  | zero =>
    refine ((Frame.initial (id : I × Fin w → I × Fin w)).step_size_le _ 1
      (fun _ => le_rfl)).trans ?_
    simp only [Frame.initial_size,Fintype.card_prod,Fintype.card_fin,zero_add,one_mul,mul_one]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  | succ t ih =>
    have hh := (scale I w t (q/2)).withInput.step_size_le
      (fun (i,j) => digit q i j) (64*(w+1)) (fun (i,j) => digit_size q i j)
    simp only [Frame.withInput_size,Fintype.card_prod,Fintype.card_fin] at hh
    exact hh.trans ((Nat.add_le_add_right (ih (q/2)) _).trans_eq
      (Nat.succ_mul (t+1) _).symm)

end ResidueIndex

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.ResidueEntryCircuitIndex
section


/-! # Preprocessing the variable Laurent monomial indices in §10.2

Encode each signed coordinate by adding `H`. For shifted words `E,M,K` for
`e,μ,k`, the signed Fourier index difference `sourceIndex q (k-μ) - e` is
the difference of two unsigned words `A = qK + q-1 + H` and `B = qM + E`.
The box test uses `B ≤ A ≤ B + width`, so its verdict is correct even when
the requested difference would underflow unsigned subtraction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueIndex

open VPVNP.VerifierNetwork ParseBatchSort ParseRecords ResidueBox ResidueFourier
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped Classical

/-- Three signed Laurent exponent vectors, stored with a common offset, MSB first. -/
abbrev Raw (σ : Type*) (w : ℕ) := Fin 3 × Option σ × Fin w

/-- A validity flag and one little-endian exponent word per grid coordinate. -/
abbrev Out (σ : Type*) (w : ℕ) := Unit ⊕ Option σ × Fin w

/-- Range condition on a signed index before adding the encoding offset. -/
def Fits {σ : Type*} (H : ℕ) (e : Exponent σ) : Prop :=
  ∀ i, -(H : ℤ) ≤ e i ∧ e i ≤ H

/-- Every paper box index can be encoded by offsetting all coordinates by `H`. -/
theorem fits_of_inBox {σ : Type*} {e : Exponent σ} {H : ℕ} (h : InBox H e) : Fits H e
  | none => h.1
  | some i => ⟨(by omega : -(H : ℤ) ≤ 0).trans (h.2 i).1,(h.2 i).2⟩

/-- Canonical binary query input for the row, multiplier and column exponent. -/
def encode {σ : Type*} (w H : ℕ) (e μ k : Exponent σ) : Raw σ w → Bool := fun (s,i,b) =>
  let a := if s = 0 then e i else if s = 1 then μ i else k i
  (a+H).toNat.testBit (w-1-b.val)

variable {σ : Type*} [Fintype σ] {w : ℕ}

abbrev Words (σ : Type*) (w : ℕ) := (Fin 3 × Option σ) × Fin w

noncomputable def scaled (q w : ℕ) : Frame (Raw σ w) (Words σ w) :=
  (scale (Fin 3 × Option σ) w w q).subst (Frame.initial fun ((s,i),b) => (s,i,b))

def arithmetic (q H width : ℕ) (i : Option σ) (s : Fin 3) :
    Fin w → Expr (Raw σ w ⊕ Words σ w) :=
  let qa : Fin w → Expr _ := fun b => .input (.inr ((2,i),b))
  let qm : Fin w → Expr _ := fun b => .input (.inr ((1,i),b))
  let e : Fin w → Expr _ := fun b => .input (.inl (0,i,b))
  let bword := addWord qm e
  if s = 0 then addWord qa (constWord w (q-1+H))
    else if s = 1 then bword else addWord bword (constWord w width)

noncomputable def limits (q H width w : ℕ) : Frame (Raw σ w) (Words σ w) :=
  (scaled q w).withInput.step fun ((s,i),b) => arithmetic q H width i s b

abbrev Local (σ : Type*) (w : ℕ) := Option σ ⊕ Option σ × Fin w

def pin (s : Fin 3) (i : Option σ) (b : Fin w) : Words σ w := ((s,i),b)

def localBits : Local σ w → Expr (Words σ w)
  | .inl i => .not (.and (leExpr (pin 1 i) (pin 0 i)) (leExpr (pin 0 i) (pin 2 i)))
  | .inr (i,b) => subWord (fun l => .input (pin 0 i l)) (fun l => .input (pin 1 i l)) b.rev

noncomputable def gather : Out σ w → Expr (Local σ w)
  | .inl _ => VPVNP.JointScalar.allZero (Sum.inl ∘ (Fintype.equivFin (Option σ)).symm)
  | .inr j => .input (.inr j)

/-- Joint Boolean circuit producing the shifted-box flag and all bits of the nonnegative
difference required to raise the inverse grid point to the correct Laurent power. -/
noncomputable def frame (σ : Type*) [Fintype σ] (q H width w : ℕ) : Frame (Raw σ w) (Out σ w) :=
  ((limits q H width w).step localBits).step gather

def offset (H : ℕ) (a : ℤ) : ℕ := (a+H).toNat

private theorem offset_spec (H : ℕ) (a : ℤ) (h : -(H:ℤ) ≤ a ∧ a ≤ H) :
    (offset H a : ℤ) = a+H ∧ offset H a ≤ 2*H := by
  unfold offset
  omega

def left (q H : ℕ) (k : ℤ) := q * offset H k + (q-1+H)
def right (q H : ℕ) (μ e : ℤ) := q * offset H μ + offset H e

omit [Fintype σ] in
theorem difference (q H : ℕ) (hq : 0 < q) (e μ k : Exponent σ) (i : Option σ)
    (he : Fits H e) (hm : Fits H μ) (hk : Fits H k) :
    (left q H (k i) : ℤ) - right q H (μ i) (e i) = sourceIndex q (k-μ) i - e i := by
  simp only [left,right,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ q),
    Nat.cast_one, (offset_spec _ _ (he i)).1, (offset_spec _ _ (hm i)).1,
    (offset_spec _ _ (hk i)).1, sourceIndex, Pi.sub_apply]
  ring

private theorem limits_value (q H width w : ℕ) (hq : 0 < q)
    (hw : 2*H*q+3*H+q+width+1 < 2^w) (e μ k : Exponent σ)
    (he : Fits H e) (hm : Fits H μ) (hk : Fits H k) (i : Option σ) (s : Fin 3) :
    value ((limits q H width w).eval (encode w H e μ k) ∘ pin s i) =
      if s = 0 then left q H (k i) else if s = 1 then right q H (μ i) (e i)
      else right q H (μ i) (e i) + width := by
  let x := encode w H e μ k
  let z := (scaled q w).withInput.eval x
  let sq (s : Fin 3) : Fin w → Expr (Raw σ w ⊕ Words σ w) := fun j => .input (.inr ((s,i),j))
  let er : Fin w → Expr (Raw σ w ⊕ Words σ w) := fun j => .input (.inl (0,i,j))
  have ek := (offset_spec H _ (hk i)).2
  have em := (offset_spec H _ (hm i)).2
  have ee := (offset_spec H _ (he i)).2
  have kq : q * offset H (k i) ≤ 2*H*q := by simpa [mul_comm q] using Nat.mul_le_mul_left q ek
  have mq : q * offset H (μ i) ≤ 2*H*q := by simpa [mul_comm q] using Nat.mul_le_mul_left q em
  have bitval (s : Fin 3) (a : ℤ)
      (hs : (fun j : Fin w => x (s,i,j)) = fun j => (offset H a).testBit (w-1-j.val))
      (ha : offset H a ≤ 2*H) : value (fun j : Fin w => x (s,i,j)) = offset H a := by
    rw [hs,bigValue_testBit,Nat.mod_eq_of_lt (by omega)]
  have xv0 : value (fun j : Fin w => x (0,i,j)) = offset H (e i) := bitval 0 _ (by rfl) ee
  have xv1 : value (fun j : Fin w => x (1,i,j)) = offset H (μ i) := bitval 1 _ (by rfl) em
  have xv2 : value (fun j : Fin w => x (2,i,j)) = offset H (k i) := bitval 2 _ (by rfl) ek
  have sv (s : Fin 3) (v : ℕ) (hs : value (fun j : Fin w => x (s,i,j)) = v)
      (hv : q*v < 2^w) : ParseBatchSort.wordValue z (sq s) = q*v := by
    simp only [ParseBatchSort.wordValue,z,sq,StatementCircuit.Expr.eval,Frame.withInput_eval_inr,scaled,Frame.subst_eval]
    let xx := (Frame.initial (fun ((t,k),b) => (t,k,b) : Words σ w → Raw σ w)).eval x
    have hx : value (fun j => xx ((s,i),j)) = v := by simpa [xx] using hs
    rw [scale_value w q xx (s,i) (by omega) (hx ▸ hv),hx]
  have sk := sv 2 _ xv2 (by omega)
  have sm := sv 1 _ xv1 (by omega)
  have se : ParseBatchSort.wordValue z er = offset H (e i) := by
    simpa [ParseBatchSort.wordValue,z,er,StatementCircuit.Expr.eval] using xv0
  have sb : ParseBatchSort.wordValue z (addWord (sq 1) er) = right q H (μ i) (e i) := by
    rw [addWord_value z _ _ (by rw [sm,se]; omega),sm,se,right]
  have hl := constWord_value z w (q-1+H) (by omega)
  have hd := constWord_value z w width (by omega)
  simp only [limits,Function.comp_def,pin,Frame.step_eval,arithmetic]
  split_ifs with h0 h1
  · change ParseBatchSort.wordValue z (addWord (sq 2) _) = left q H (k i)
    rw [addWord_value z _ _ (by rw [sk,hl]; omega),sk,hl,left]
  · exact sb
  · change ParseBatchSort.wordValue z (addWord (addWord (sq 1) er) _) = _
    rw [addWord_value z _ _ (by rw [sb,hd,right]; omega),sb,hd]

/-- Exact membership test for the shifted Laurent box, including failure below the
lower face. -/
theorem frame_valid (q H width w : ℕ) (hq : 0 < q)
    (hw : 2*H*q+3*H+q+width+1 < 2^w) (e μ k : Exponent σ)
    (he : Fits H e) (hm : Fits H μ) (hk : Fits H k) :
    (frame σ q H width w).eval (encode w H e μ k) (.inl ()) = true ↔
      inShiftedBox e (sourceIndex q (k-μ)) width := by
  let z := (limits q H width w).eval (encode w H e μ k)
  have val := limits_value q H width w hq hw e μ k he hm hk
  have localOK (i : Option σ) : (localBits (Sum.inl i : Local σ w)).eval z = false ↔
      e i ≤ sourceIndex q (k-μ) i ∧ sourceIndex q (k-μ) i ≤ e i + width := by
    have h := difference q H hq e μ k i he hm hk
    simp only [localBits,StatementCircuit.Expr.eval,Bool.not_eq_false',Bool.and_eq_true,
      leExpr_eval, decide_eq_true_eq, z, val]
    norm_num
    omega
  simp only [frame, Frame.step_eval, gather, VPVNP.JointScalar.allZero_eval, decide_eq_true_eq,
    Function.comp_apply]
  constructor
  · intro h i
    exact (localOK i).mp (by simpa using h (Fintype.equivFin _ i))
  · intro h i
    exact (localOK _).mpr (h _)

/-- On a valid row, the preprocessor emits the requested inverse-monomial exponent
in little-endian order. -/
theorem frame_delta (q H width w : ℕ) (hq : 0 < q)
    (hw : 2*H*q+3*H+q+width+1 < 2^w) (e μ k : Exponent σ)
    (he : Fits H e) (hm : Fits H μ) (hk : Fits H k)
    (hv : inShiftedBox e (sourceIndex q (k-μ)) width) (i : Option σ) (b : Fin w) :
    (frame σ q H width w).eval (encode w H e μ k) (.inr (i,b)) =
      ((sourceIndex q (k-μ) i - e i).toNat).testBit b.val := by
  let z := (limits q H width w).eval (encode w H e μ k)
  let aw : Fin w → Expr (Words σ w) := fun j => .input (pin 0 i j)
  let bw : Fin w → Expr (Words σ w) := fun j => .input (pin 1 i j)
  let d := (sourceIndex q (k-μ) i - e i).toNat
  have ha : ParseBatchSort.wordValue z aw = left q H (k i) := by
    simpa [ParseBatchSort.wordValue,z,aw,Function.comp_def,StatementCircuit.Expr.eval] using
      limits_value q H width w hq hw e μ k he hm hk i 0
  have hb : ParseBatchSort.wordValue z bw = right q H (μ i) (e i) := by
    simpa [ParseBatchSort.wordValue,z,bw,Function.comp_def,StatementCircuit.Expr.eval] using
      limits_value q H width w hq hw e μ k he hm hk i 1
  have h := difference q H hq e μ k i he hm hk
  have hi := hv i
  have heq : ParseBatchSort.wordValue z (subWord aw bw) = d := by
    rw [subWord_value z _ _ (by rw [ha,hb]; omega),ha,hb]
    dsimp [d]; omega
  have hd : d < 2^w := heq ▸ value_lt _
  have hx := value_injective w (heq.trans ((bigValue_testBit w d).trans (Nat.mod_eq_of_lt hd)).symm)
  simp only [frame,Frame.step_eval,gather,StatementCircuit.Expr.eval,localBits]
  change (subWord aw bw b.rev).eval z = d.testBit b.val
  simpa [Fin.val_rev,show w-1-(w-(b+1:ℕ)) = b.val by have := b.isLt; omega] using congrFun hx b.rev

/-- A sufficient word width, logarithmic even when the extraction power and chart
degree are singly exponential. -/
def workWidth (q H width : ℕ) : ℕ := Nat.clog 2 (2*H*q+3*H+q+width+2)

/-- The chosen word width avoids overflow in both endpoints of every comparison. -/
theorem workWidth_fit (q H width : ℕ) : 2*H*q+3*H+q+width+1 < 2^workWidth q H width :=
  Nat.lt_of_succ_le (Nat.le_pow_clog Nat.one_lt_two _)

/-- Polynomial bit lengths of the radius, power and interval imply polynomial working width. -/
theorem polynomiallyBounded_workWidth {q H width : ℕ → ℕ}
    (hq : VPVNP.PolynomiallyBounded fun n => Nat.clog 2 (q n))
    (hH : VPVNP.PolynomiallyBounded fun n => Nat.clog 2 (H n))
    (hw : VPVNP.PolynomiallyBounded fun n => Nat.clog 2 (width n)) :
    VPVNP.PolynomiallyBounded fun n => workWidth (q n) (H n) (width n) :=
  let c (n : ℕ) := (VPVNP.PolynomiallyBounded.const n).clog
  VPVNP.PolynomiallyBounded.clog_add (VPVNP.PolynomiallyBounded.clog_add
    (VPVNP.PolynomiallyBounded.clog_add (VPVNP.PolynomiallyBounded.clog_add
      (VPVNP.PolynomiallyBounded.clog_mul (VPVNP.PolynomiallyBounded.clog_mul (c 2) hH) hq)
      (VPVNP.PolynomiallyBounded.clog_mul (c 3) hH)) hq) hw) (c 2)

omit [Fintype σ] in
private theorem arithmetic_size (q H width : ℕ) (i : Option σ) (s : Fin 3) (b : Fin w) :
    (arithmetic q H width i s b).size ≤ 512*(w+1)^2 := by
  unfold arithmetic
  split_ifs
  · exact (sumWord_size_le false _ _ 1 (fun _ => le_rfl) (fun _ => le_rfl) b).trans (by nlinarith)
  · exact (sumWord_size_le false _ _ 1 (fun _ => le_rfl) (fun _ => le_rfl) b).trans (by nlinarith)
  · have sub (j : Fin w) : (addWord (fun b => (.input (.inr ((1,i),b)) : Expr (Raw σ w ⊕ Words σ w)))
        (fun b => .input (.inl (0,i,b))) j).size ≤ 16*w+22 :=
      sumWord_size_le false _ _ 1 (fun _ => le_rfl) (fun _ => le_rfl) j
    exact (sumWord_size_le false _ _ (16*w+22) sub (fun _ => (by
      change 1 ≤ 16*w+22; omega)) b).trans (by nlinarith)

omit [Fintype σ] in
private theorem local_size (j : Local σ w) : (localBits j).size ≤ 64*(w+1) := by
  rcases j with i | ⟨i,b⟩
  · simp only [localBits,StatementCircuit.Expr.size,leExpr_size]
    omega
  · exact (subWord_size_le _ _ 1 (fun _ => le_rfl) (fun _ => le_rfl) b.rev).trans (by omega)

private theorem gather_size (j : Out σ w) : (gather j).size ≤ 2*Fintype.card (Option σ)+2 := by
  rcases j with j | j
  · exact VPVNP.JointScalar.allZero_size _
  · change 1 ≤ 2*Fintype.card (Option σ)+2; omega

/-- Explicit bound for the shared binary preprocessor, with `h` including the parameter
coordinate and `w` the working width. -/
def budget (h w : ℕ) : ℕ :=
  (w+1)*(3*h*w*(64*(w+1))) + 3*h*w*(512*(w+1)^2) +
    (h+h*w)*(64*(w+1)) + (1+h*w)*(2*h+2)

/-- The entire shared multi-output frame has polynomial size. -/
theorem frame_size (σ : Type*) [Fintype σ] (q H width w : ℕ) :
    (frame σ q H width w).size ≤ budget (Fintype.card (Option σ)) w := by
  let h := Fintype.card (Option σ)
  have hs : (scaled (σ := σ) q w).size ≤ (w+1)*(3*h*w*(64*(w+1))) := by
    simpa only [scaled,Frame.subst_size,Frame.initial_size,zero_add,Fintype.card_prod,Fintype.card_fin,h]
      using scale_size (I := Fin 3 × Option σ) (w := w) w q
  have hl := (scaled (σ := σ) q w).withInput.step_size_le
    (fun ((s,i),b) => arithmetic q H width i s b) (512*(w+1)^2)
    (fun ((s,i),b) => arithmetic_size q H width i s b)
  change (limits (σ := σ) q H width w).size ≤ _ at hl
  simp only [Frame.withInput_size,Fintype.card_prod,Fintype.card_fin] at hl
  have hb := (limits (σ := σ) q H width w).step_size_le localBits (64*(w+1)) local_size
  have hf := ((limits (σ := σ) q H width w).step localBits).step_size_le gather (2*h+2) gather_size
  change (frame σ q H width w).size ≤ _ at hf
  simp only [Local,Out,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit] at hb hf
  exact hf.trans (Nat.add_le_add_right (hb.trans (Nat.add_le_add_right
    (hl.trans (Nat.add_le_add_right hs _)) _)) _)

/-- A polynomially bounded coordinate count and word width give polynomial gate cost. -/
theorem polynomiallyBounded_budget {h w : ℕ → ℕ}
    (hh : VPVNP.PolynomiallyBounded h) (hw : VPVNP.PolynomiallyBounded w) :
    VPVNP.PolynomiallyBounded fun n => budget (h n) (w n) :=
  let c := VPVNP.PolynomiallyBounded.const
  let sw := hw.add (c 1)
  let n := ((c 3).mul hh).mul hw
  let bit := (c 64).mul sw
  (((sw.mul (n.mul bit)).add (n.mul ((c 512).mul (sw.pow 2)))).add
    ((hh.add (hh.mul hw)).mul bit)).add (((c 1).add (hh.mul hw)).mul (((c 2).mul hh).add (c 2)))

end ResidueIndex

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.ResidueEntryCircuitRaw
section


/-! # Residue evaluation from the raw binary pin exponents

The same Boolean preprocessor and the same field circuit serve all entries
of all matrices. The former operates on signed integer labels and the
latter on the resulting words and the guessed multiplicative grid point.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueFourier

open VPVNP ResidueBox ResidueIndex
open scoped Classical

/-- Connect the output wires of the binary query preprocessor to the field circuit. -/
noncomputable def queryAssignment {σ K : Type*} [Fintype σ] [Field K]
    (q H width w : ℕ) (x : Option σ → Kˣ) (raw : Raw σ w → Bool) (a b : K) :
    EntryInput σ w → K :=
  let y := (frame σ q H width w).eval raw
  entryAssignment x (fun i j => y (.inr (i,j))) (y (.inl ())) a b

/-- With raw binary pin exponents, the field circuit chosen once per chart produces
the Fourier summand of every matrix entry, including the out-of-box rejection case. -/
theorem exists_rawEntryCircuit {σ ι E K : Type*} [Fintype σ] [Fintype ι]
    [Field E] [Field K] [Fintype K] (φ : E →+* K) (q H width w s : ℕ) (hq : 0 < q)
    (hw : 2*H*q+3*H+q+width+1 < 2^w) (g : ι → MvPolynomial (Option σ) E)
    (hwidth : width = (q-1) * ∑ t, (g t).totalDegree) (hg : ∀ t, circuitSize (g t) ≤ s) :
    ∃ n ≤ entryGateBudget (Fintype.card ι) (Fintype.card (Option σ)) s
        (q-1).size (Fintype.card Kˣ-1).size w, ∃ c : Circuit K (EntryInput σ w) n,
      ∀ (a b : E) (e μ k : Exponent σ), Fits H e → Fits H μ → Fits H k →
      ∀ x : Option σ → Kˣ, c.eval id (queryAssignment q H width w x (encode w H e μ k) (φ a) (φ b)) =
        pathSummand φ q g a b e μ k x := by
  subst width
  obtain ⟨n, hn, c, hc⟩ := exists_entryCircuit φ q w s g hg (by omega)
  refine ⟨n, hn, c, ?_⟩
  intro a b e μ k he hm hk x
  let width := (q-1) * ∑ t, (g t).totalDegree
  let y := (frame σ q H width w).eval (encode w H e μ k)
  have valid := frame_valid q H width w hq hw e μ k he hm hk
  exact hc a b e μ k x (fun i j => y (.inr (i,j))) (y (.inl ())) valid
    fun h => frame_delta q H width w hq hw e μ k he hm hk (valid.mp h)

/-- Polynomial growth of all bit widths and chart sizes suffices for the field gate
budget, even when the raw powers and the grid itself have exponential size. -/
theorem polynomiallyBounded_entryGateBudget {charts coords s q f w : ℕ → ℕ}
    (hc : PolynomiallyBounded charts) (hn : PolynomiallyBounded coords)
    (hs : PolynomiallyBounded s) (hq : PolynomiallyBounded q)
    (hf : PolynomiallyBounded f) (hw : PolynomiallyBounded w) :
    PolynomiallyBounded fun n => entryGateBudget (charts n) (coords n) (s n) (q n) (f n) (w n) :=
  let c := PolynomiallyBounded.const
  ((c 5).add (hc.mul ((hs.add ((c 5).mul hq)).add (c 1)))).add
    (hn.mul ((((c 5).mul hf).add ((c 5).mul hw)).add (c 1)))

end ResidueFourier

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.ResidueEntryCircuitGadget
section


/-! # Gadget multiplicities in the common residue evaluator

Section 11 supplies the multiplicities of a fixed list of advised field values.
The matrix scalar is their product, evaluated on the incoming binary words.
The circuit uses the same list and the same gates for all contractions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueFourier

open VPVNP Homogenize ResidueBox ResidueIndex MvPolynomial
open scoped Classical

/-- Joint inputs with a little-endian multiplicity word for each advised gadget value. -/
abbrev GadgetInput (σ : Type*) (w : ℕ) (J : Type*) (m : ℕ) := EntryInput σ w ⊕ J × Fin m

variable {σ J ι E K : Type*} [Fintype J] [Fintype σ] [Fintype ι] [Field E] [Field K] [Fintype K]

/-- Multiply the advised gadget values raised to input-controlled exponents. -/
noncomputable def gadgetProduct (σ : Type*) (w m : ℕ) (gadgets : J → K) :
    MvPolynomial (GadgetInput σ w J m) K :=
  ∏ j, binaryPower (C (gadgets j)) m (fun t => X (.inr (j,t)))

omit [Fintype K] in
/-- The entire scalar product is a straight-line circuit of linear size in the
number of multiplicity bits. -/
theorem circuitSize_gadgetProduct (σ : Type*) (w m : ℕ) (gadgets : J → K) :
    circuitSize (gadgetProduct σ w m gadgets) ≤ Fintype.card J*(5*m+1) := by
  let R := MvPolynomial (GadgetInput σ w J m) K
  let t (j : J) : R := binaryPower (C (gadgets j)) m (fun i => X (.inr (j,i)))
  have ht (j : J) : circuitSize (t j) ≤ 5*m := by
    let p := (Program.nil : Program K (GadgetInput σ w J m) 0)
    obtain ⟨q, _, u, hu⟩ := binaryPower_wires p (C (gadgets j)) (hasWire_const p _) m
      (fun i => X (.inr (j,i))) (fun _ => hasWire_var p _)
    exact circuitSize_le_iff.mpr ⟨_, by simp, ⟨q,u⟩, hu⟩
  have hs (S : Finset J) : circuitSize (∏ j ∈ S, t j) ≤ S.card * (5*m+1) := by
    induction S using Finset.induction_on with
    | empty => simpa using (circuitSize_C (σ := GadgetInput σ w J m) (1 : K)).le
    | insert j S hj ih =>
      rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, Nat.add_mul, one_mul]
      have := ht j
      exact (circuitSize_binOp_le .mul ..).trans (by omega)
  exact hs Finset.univ

/-- One chart circuit works on raw index and gadget multiplicity inputs. The old
scalar slot is wired to one and the variable gadget product is applied at the output. -/
theorem exists_gadgetEntryCircuit (φ : E →+* K) (q H width w s m : ℕ) (hq : 0 < q)
    (hw : 2*H*q+3*H+q+width+1 < 2^w) (g : ι → MvPolynomial (Option σ) E)
    (hwidth : width = (q-1) * ∑ t, (g t).totalDegree) (hg : ∀ t, circuitSize (g t) ≤ s)
    (gadgets : J → E) :
    ∃ n ≤ entryGateBudget (Fintype.card ι) (Fintype.card (Option σ)) s
        (q-1).size (Fintype.card Kˣ-1).size w + Fintype.card J*(5*m+1)+1,
      ∃ c : Circuit K (GadgetInput σ w J m) n, ∀ (b : E) (e μ k : Exponent σ),
      Fits H e → Fits H μ → Fits H k → ∀ (x : Option σ → Kˣ) (δ : J → ℕ),
      (∀ j, δ j < 2^m) →
        c.eval id (Sum.elim (queryAssignment q H width w x (encode w H e μ k) 1 (φ b))
          (fun (j,i) => if (δ j).testBit i.val then 1 else 0)) =
        pathSummand φ q g (∏ j, gadgets j^(δ j)) b e μ k x := by
  let A := GadgetInput σ w J m
  let G := gadgetProduct σ w m (φ ∘ gadgets)
  obtain ⟨n,hn,c,hc⟩ := exists_rawEntryCircuit φ q H width w s hq hw g hwidth hg
  let c' := c.subst (fun i => Sum.inl (Sum.inl i : A)) id
  obtain ⟨u,hu⟩ := circuitSize_spec G
  refine ⟨n+circuitSize G+1, Nat.add_le_add_right (Nat.add_le_add hn
    (circuitSize_gadgetProduct σ w m (φ ∘ gadgets))) _, c'.combine .mul u, ?_⟩
  intro b e μ k he hm hk x δ hδ
  let input := queryAssignment q H width w x (encode w H e μ k) (1 : K) (φ b)
  let bits : J × Fin m → K := fun (j,i) => if (δ j).testBit i.val then 1 else 0
  let z := Sum.elim input bits
  have hbase : c'.eval id z = pathSummand φ q g 1 b e μ k x := by
    simp only [c', Circuit.eval_subst, Sum.elim_inl]
    change c.eval id (queryAssignment q H width w x (encode w H e μ k) 1 (φ b)) = _
    simpa only [map_one] using hc 1 b e μ k he hm hk x
  have hu' : u.eval id z = eval z G := by
    refine Eq.trans ?_ (congrArg (eval z) hu)
    rw [Circuit.polynomial, Circuit.eval_hom]
    congr 1 <;> funext i <;> simp
  have hbits (j : J) : (eval z ∘ (fun i : Fin m => X (Sum.inr (j,i)))) =
      fun i => if (δ j).testBit i.val then (1 : K) else 0 := by
    funext i
    rw [Function.comp_apply, eval_X]
    rfl
  have prod : eval z G = φ (∏ j, gadgets j ^ δ j) := by
    simp only [G, gadgetProduct, map_prod, map_binaryPower, eval_C, hbits, map_pow]
    exact Finset.prod_congr rfl (fun j _ => binaryPower_testBit _ _ _ (hδ j))
  change (c'.combine .mul u).eval id z = _
  rw [Circuit.eval_combine, hbase, hu', prod]
  simp only [BinOp.apply, pathSummand, map_one, one_mul]
  split_ifs <;> ring

end ResidueFourier

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0303ab
section


-- SOURCE OAI.Computability.BorderVNP.ResidueEntryInput
section
/-! # Register inputs of the shared residue-entry verifier

The query supplies the three offset exponent vectors, the row and column basis indices,
and the gadget multiplicities. The guess supplies the interpolation grid and the final
threshold. All selections are from this same numbered tape.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryInput

open ExactQuantumFactoring BooleanNetwork BitArithmetic
open ResidueIndex ResidueFourier ResidueEntryField ResidueBox

/-- Query bits. The Boolean selector labels the row address by false and the column by true. -/
abbrev Query (σ : Type*) (idx D : ℕ) (J : Type*) (m : ℕ) :=
  Raw σ idx ⊕ ((Bool × Fin (Nat.clog 2 D)) ⊕ J × Fin m)

/-- Guess bits. Each coordinate gets one extension-field word, followed by a threshold word. -/
abbrev Guess (σ : Type*) (d w b : ℕ) := (Option σ × Fin (d*w)) ⊕ Fin b

/-- Named wires of the joint query and guess. -/
abbrev Input (σ : Type*) (idx D : ℕ) (J : Type*) (m d w b : ℕ) :=
  Query σ idx D J m ⊕ Guess σ d w b

variable {σ J K : Type*} {idx D m d w b p : ℕ}

/-- Encode an in-range row or column in the minimal little-endian address width. -/
def addressWord (i : Fin D) : Fin (Nat.clog 2 D) → Bool :=
  fun j => (BitVec.ofNat (Nat.clog 2 D) i.val).getLsbD j.val

/-- Decoding the address bits gives the original table index, including for a singleton table. -/
theorem addressWord_value (i : Fin D) : value (addressWord i) = i.val := by
  unfold value addressWord
  rw [bitsValue_bits,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  exact i.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two D)

/-- Serialize all fixed query fields, with multiplicities in little-endian order. -/
def encodeQuery (idx H m : ℕ) (e μ k : Exponent σ) (row col : Fin D) (δ : J → ℕ) :
    Query σ idx D J m → Bool :=
  Sum.elim (encode idx H e μ k) (Sum.elim
    (fun (side,j) => addressWord (if side then col else row) j)
    (fun (j,i) => (δ j).testBit i.val))

/-- Serialize the guessed grid and threshold words. -/
def encodeGuess (grid : Option σ → Fin (d*w) → Bool) (y : Fin b → Bool) :
    Guess σ d w b → Bool := Sum.elim (fun (i,j) => grid i j) y

/-- Row or column address on the joint tape. -/
def addressWire (side : Bool) (j : Fin (Nat.clog 2 D)) : Input σ idx D J m d w b := .inl (.inr (.inl (side,j)))

/-- A bit of one guessed grid coordinate. -/
def gridWire (i : Option σ) (j : Fin (d*w)) : Input σ idx D J m d w b := .inr (.inl (i,j))

/-- A bit of the final threshold. -/
def thresholdWire (j : Fin b) : Input σ idx D J m d w b := .inr (.inr j)

/-- Number a named assignment by the finite equivalence used by the Boolean interpreter. -/
noncomputable def number {S : Type*} [Fintype S] (a : S → Bool) : Fin (Fintype.card S) → Bool :=
  a ∘ (Fintype.equivFin S).symm

/-- Zero-cost selection of named wires from a numbered input. -/
noncomputable def route {S : Type*} [Fintype S] {l : ℕ} (f : Fin l → S) :
    BooleanNetwork (Fintype.card S) l := select (Fintype.equivFin S ∘ f)

/-- Reading selected named wires commutes with numbering. -/
theorem route_eval {S : Type*} [Fintype S] {l : ℕ} (f : Fin l → S) (a : S → Bool) :
    (route f).eval (number a) = a ∘ f := by
  funext i
  simp [route,number]

/-- Named selections introduce no gates. -/
theorem route_count {S : Type*} [Fintype S] {l : ℕ} (f : Fin l → S) :
    (route f).net.count = 0 := rfl

variable [Fintype σ] [Fintype J]

local notation "Tape" => Input σ idx D J m d w b

noncomputable def indexBit (q H width : ℕ) (pin : Out σ idx) :
    BooleanNetwork (Fintype.card Tape) 1 :=
  let raw (j : Fin (Fintype.card (Raw σ idx))) : Tape :=
    .inl (.inl ((Fintype.equivFin _).symm j))
  ((route raw).comp (ResidueEntryFrame.network (frame σ q H width idx))).rewire
    fun _ => Fintype.equivFin _ pin

private theorem indexBit_eval (q H width : ℕ) (pin : Out σ idx) (a : Tape → Bool) :
    (indexBit q H width pin).eval (number a) 0 =
      (frame σ q H width idx).eval (fun j => a (.inl (.inl j))) pin := by
  simp only [indexBit, eval_rewire, Function.comp_apply, eval_comp, route_eval]
  exact ResidueEntryFrame.network_eval (frame σ q H width idx) (fun j => a (.inl (.inl j))) pin

private theorem indexBit_count (q H width : ℕ) (pin : Out σ idx) :
    (indexBit (D := D) (J := J) (m := m) (d := d) (w := w) (b := b) q H width pin).net.count ≤
      4 * ResidueIndex.budget (Fintype.card (Option σ)) idx := by
  simp only [indexBit,count_rewire,count_comp,route_count,zero_add]
  exact (ResidueEntryFrame.network_count _).trans (Nat.mul_le_mul_left 4 (frame_size ..))

variable [Field K] [Fact p.Prime] [Algebra (ZMod p) K]

noncomputable def liftBit {n : ℕ} (w : ℕ) (B : Module.Basis (Fin d) (ZMod p) K)
    (v : BooleanNetwork n 1) : BooleanNetwork n (d*w) :=
  wordMux v (fieldConst n w B 1) (fieldConst n w B 0)

private theorem liftBit_value {n : ℕ} (hp : p < 2^w) (B : Module.Basis (Fin d) (ZMod p) K)
    (v : BooleanNetwork n 1) (x : Fin n → Bool) :
    Represents B ((liftBit w B v).eval x) (if v.eval x 0 then 1 else 0) := by
  rw [liftBit,wordMux_eval]
  split <;> exact fieldConst_value hp B _ x

private theorem liftBit_count {n : ℕ} (B : Module.Basis (Fin d) (ZMod p) K)
    (v : BooleanNetwork n 1) :
    (liftBit w B v).net.count ≤ v.net.count + 2*(d*w*w) + 7*(d*w) := by
  rw [liftBit,wordMux_count]
  have := fieldConst_count (n := n) (w := w) B (1 : K)
  have := fieldConst_count (n := n) (w := w) B (0 : K)
  omega

/-- Each input of the single arithmetic entry circuit is read as a field register. The
old scalar slot is one because the gadget multiplicities provide the scalar separately. -/
noncomputable def fieldNet (q H width : ℕ) (B : Module.Basis (Fin d) (ZMod p) K)
    (u : Fin D → K) : GadgetInput σ idx J m → BooleanNetwork (Fintype.card Tape) (d*w)
  | .inl (.inl i) => route (gridWire i)
  | .inl (.inr (.inl (i,j))) => liftBit w B (indexBit q H width (.inr (i,j)))
  | .inl (.inr (.inr t)) => Fin.cases (liftBit w B (indexBit q H width (.inl ())))
      (Fin.cases (fieldConst _ w B 1) (fun _ =>
        (route (addressWire false)).comp (ResidueEntryBasis.basisLookup w B u))) t
  | .inr (j,i) => liftBit w B (route fun _ => (.inl (.inr (.inr (j,i))) : Tape))

/-- Every arithmetic input has its required formal assignment under a decoded grid guess. -/
theorem fieldNet_represents (q H width : ℕ) (hp : p < 2^w)
    (B : Module.Basis (Fin d) (ZMod p) K) (u : Fin D → K)
    (e μ k : Exponent σ) (row col : Fin D) (δ : J → ℕ)
    (grid : Option σ → Fin (d*w) → Bool) (y : Fin b → Bool) (x : Option σ → Kˣ)
    (hx : ∀ i, Represents B (grid i) (x i : K)) (v : GadgetInput σ idx J m) :
    Represents B ((fieldNet q H width B u v).eval
      (number (Sum.elim (encodeQuery idx H m e μ k row col δ) (encodeGuess grid y))))
      ((Sum.elim (queryAssignment q H width idx x (encode idx H e μ k) 1 (u row))
        (fun (j,i) => if (δ j).testBit i.val then 1 else 0)) v) := by
  let a : Tape → Bool := Sum.elim (encodeQuery idx H m e μ k row col δ) (encodeGuess grid y)
  have hidx (j : Out σ idx) : (indexBit q H width j).eval (number a) 0 =
      (frame σ q H width idx).eval (encode idx H e μ k) j := indexBit_eval ..
  rcases v with (i | (⟨i,j⟩ | t)) | ⟨j,i⟩
  · change Represents B ((route (gridWire i)).eval (number a)) (x i : K)
    rw [route_eval]; exact hx i
  · change Represents B ((liftBit w B (indexBit q H width (.inr (i,j)))).eval (number a))
      (if (frame σ q H width idx).eval (encode idx H e μ k) (.inr (i,j)) then 1 else 0)
    rw [← hidx]
    exact liftBit_value hp B _ _
  · fin_cases t
    · change Represents B ((liftBit w B (indexBit q H width (.inl ()))).eval (number a))
        (if (frame σ q H width idx).eval (encode idx H e μ k) (.inl ()) then 1 else 0)
      rw [← hidx]
      exact liftBit_value hp B _ _
    · exact fieldConst_value hp B 1 (number a)
    · change Represents B (((route (addressWire false)).comp _).eval (number a)) (u row)
      rw [eval_comp,route_eval]
      exact ResidueEntryBasis.basisLookup_at hp B u _ row (addressWord_value row)
  · let v : BooleanNetwork (Fintype.card Tape) 1 :=
      route fun _ => (.inl (.inr (.inr (j,i))) : Tape)
    change Represents B ((liftBit w B v).eval (number a))
      (if (δ j).testBit i.val then 1 else 0)
    have he : v.eval (number a) 0 = (δ j).testBit i.val := by unfold v; rw [route_eval]; rfl
    rw [← he]
    exact liftBit_value hp B _ _

/-- Accepted grid words supply precisely the decoded field registers of the query. -/
theorem fieldNet_represents_valid (q H width : ℕ) (hp : p < 2^w)
    (B : Module.Basis (Fin d) (ZMod p) K) (u : Fin D → K)
    (e μ k : Exponent σ) (row col : Fin D) (δ : J → ℕ)
    (grid : Option σ → Fin (d*w) → Bool) (y : Fin b → Bool) (x : Option σ → Kˣ)
    (hv : ∀ i, validLimbs p (limbWords d w (grid i)))
    (hx : ∀ i, (x i : K) = unpackScalar B (limbWords d w (grid i))) (v : GadgetInput σ idx J m) :
    Represents B ((fieldNet q H width B u v).eval
      (number (Sum.elim (encodeQuery idx H m e μ k row col δ) (encodeGuess grid y))))
      ((Sum.elim (queryAssignment q H width idx x (encode idx H e μ k) 1 (u row))
        (fun (j,i) => if (δ j).testBit i.val then 1 else 0)) v) :=
  fieldNet_represents q H width hp B u e μ k row col δ grid y x
    (fun i => hx i ▸ represents_unpack B _ (hv i)) v

/-- Gate bound for any one input register, with no field-cardinality enumeration. -/
def budget (h idx D d w : ℕ) : ℕ :=
  4*ResidueIndex.budget h idx + 2*(d*w*w) + 7*(d*w) +
    ResidueEntryBasis.lookupBudget D (d*w) (Nat.clog 2 D) (d*w)

/-- Binary selection of a grid word, index bit, field-basis element or multiplicity bit
costs at most the common polynomial input-register budget. -/
theorem fieldNet_count (q H width : ℕ) (B : Module.Basis (Fin d) (ZMod p) K)
    (u : Fin D → K) (v : GadgetInput σ idx J m) :
    (fieldNet (w := w) (b := b) q H width B u v).net.count ≤ budget (Fintype.card (Option σ)) idx D d w := by
  have hb (j : Out σ idx) := indexBit_count (D := D) (J := J) (m := m) (d := d) (w := w)
    (b := b) q H width j
  let h := Fintype.card (Option σ)
  have hbit (j : Out σ idx) :
      (liftBit w B (indexBit (D := D) (J := J) (m := m) (d := d) (w := w) (b := b)
        q H width j)).net.count ≤ budget h idx D d w := by
    apply (liftBit_count B _).trans
    unfold budget; have := hb j; dsimp [h]; omega
  rcases v with (i | (⟨i,j⟩ | t)) | ⟨j,i⟩
  · exact Nat.zero_le _
  · exact hbit _
  · fin_cases t
    · exact hbit _
    · exact (fieldConst_count B 1).trans (by unfold budget; omega)
    · change ((route (addressWire false : _ → Tape)).comp _).net.count ≤ _
      rw [count_comp,route_count,zero_add]
      exact (ResidueEntryBasis.basisLookup_count B u).trans (by unfold budget; omega)
  · apply (liftBit_count B _).trans
    rw [route_count]; unfold budget; omega

/-- Polynomial dimensions and word widths give a polynomial input-register gate count. -/
theorem polynomiallyBounded_budget {h idx D d w : ℕ → ℕ} (hh : VPVNP.PolynomiallyBounded h)
    (hi : VPVNP.PolynomiallyBounded idx) (hD : VPVNP.PolynomiallyBounded D)
    (hd : VPVNP.PolynomiallyBounded d) (hw : VPVNP.PolynomiallyBounded w) :
    VPVNP.PolynomiallyBounded fun n => budget (h n) (idx n) (D n) (d n) (w n) := by
  let c := VPVNP.PolynomiallyBounded.const
  let dw := hd.mul hw
  let lookup := dw.mul ((hD.mul ((((c 97).mul hD.clog).add dw).add (c 26))).add (c 1))
  exact ((((c 4).mul (ResidueIndex.polynomiallyBounded_budget hh hi)).add
    ((c 2).mul (dw.mul hw))).add ((c 7).mul dw)).add lookup

end ResidueEntryInput

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueEntryInputWidths
section
/-! # Widths and multiplicity of the residue query and guess tapes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryInput

open ResidueFourier ResidueEntryField ExactQuantumFactoring

variable {σ J : Type*} {idx D m d w b : ℕ}

/-- The fixed input consists of three offset exponent vectors, two addresses and the
gadget multiplicity words. -/
theorem query_card [Fintype σ] [Fintype J] :
    Fintype.card (Query σ idx D J m) =
      3*(Fintype.card (Option σ)*idx) + 2*Nat.clog 2 D + Fintype.card J*m := by
  simp [Query,ResidueIndex.Raw,Nat.add_assoc]

/-- The guess uses exactly one binary field register per coordinate and one threshold. -/
theorem guess_card [Fintype σ] :
    Fintype.card (Guess σ d w b) = Fintype.card (Option σ)*(d*w)+b := by
  simp [Guess]

/-- Exact arity of the shared entry verifier. -/
theorem input_card [Fintype σ] [Fintype J] :
    Fintype.card (Input σ idx D J m d w b) =
      (3*(Fintype.card (Option σ)*idx) + 2*Nat.clog 2 D + Fintype.card J*m) +
      (Fintype.card (Option σ)*(d*w)+b) := by
  unfold Input
  rw [Fintype.card_sum, query_card, guess_card]

/-- The private named tape enumerates every tuple of candidate limb words and every
threshold word exactly once, including invalid candidates rejected by the grid guard. -/
def guessEquiv (σ : Type*) (d w b : ℕ) :
    (Guess σ d w b → Bool) ≃ ((Option σ → LimbWords d w) × Fin (2^b)) :=
  let grid := (Equiv.curry _ _ _).trans ((Equiv.refl _).arrowCongr (limbWords d w))
  (Equiv.sumArrowEquivProdArrow _ _ _).trans
    (grid.prodCongr ((bitsEquiv b).trans BitVec.equivFin.toEquiv))

/-- The guess equivalence on an encoded tuple performs ordinary little-endian decoding. -/
theorem guessEquiv_encodeGuess (grid : Option σ → Fin (d*w) → Bool) (y : Fin b → Bool) :
    guessEquiv σ d w b (encodeGuess grid y) =
      (fun i => limbWords d w (grid i), ⟨value y,(bitsValue y).isLt⟩) := rfl

/-- The inverse of the guess equivalence selects the binary representation of each limb
word and of the threshold. -/
theorem guessEquiv_symm (z : Option σ → LimbWords d w) (y : Fin (2^b)) :
    (guessEquiv σ d w b).symm (z,y) =
      encodeGuess (fun i => (limbWords d w).symm (z i))
        (((bitsEquiv b).trans BitVec.equivFin.toEquiv).symm y) := rfl

end ResidueEntryInput

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueEntryOutput
section
/-! # Output wiring of the variable residue-entry verifier

A common input tape carries the queried column, a multiplicative grid tuple and
the final threshold word. The output circuit reads the column's linear form
from its advised basis table, rejects noncanonical and zero grid coordinates,
and tests the threshold against the resulting prime-field representative.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryOutput

open ExactQuantumFactoring BooleanNetwork BitArithmetic
open ResidueEntryField ResidueEntryFieldGrid ResidueEntryInput ResidueFourier ResidueBox
open scoped Classical

variable {σ J K : Type*} [Fintype σ] [Fintype J] {idx D m d w b p : ℕ}
local notation "Tape" => Input σ idx D J m d w b

/-- A grid tuple is accepted only if all limb vectors encode nonzero field elements. -/
noncomputable def valid (p : ℕ) : BooleanNetwork (Fintype.card Tape) 1 :=
  gridGuard p fun i => route (gridWire ((Fintype.equivFin (Option σ)).symm i))

/-- Every grid coordinate, including the Laurent parameter, is checked. -/
theorem valid_eval (hp : p < 2^w) (query : Query σ idx D J m → Bool)
    (grid : Option σ → Fin (d*w) → Bool) (y : Fin b → Bool) :
    (valid p).eval (number (Sum.elim query (encodeGuess grid y))) 0 = true ↔
      ∀ i, validLimbs p (limbWords d w (grid i)) := by
  rw [valid,gridGuard_eval hp]
  simp only [route_eval]
  have read (i : Option σ) : Sum.elim query (encodeGuess grid y) ∘ gridWire i = grid i := rfl
  simp only [read]
  constructor
  · intro h i
    simpa only [Equiv.symm_apply_apply] using h (Fintype.equivFin _ i)
  · intro h i
    exact h _

/-- The grid guard checks a polynomial number of binary limbs. -/
theorem valid_count (p : ℕ) :
    (valid (σ := σ) (idx := idx) (D := D) (J := J) (m := m) (d := d) (w := w) (b := b) p).net.count ≤
      Fintype.card (Option σ)*((d*(49*w+9)+d*(49*w+12)+3)+1)+1 := by
  exact (gridGuard_count (p := p) _ 0 (fun _ => le_rfl)).trans_eq (by simp)

/-- Final threshold word as supplied by the private guess. -/
noncomputable def yNet : BooleanNetwork (Fintype.card Tape) b := route thresholdWire

/-- Reading the threshold costs zero gates. -/
theorem yNet_count : (yNet (σ := σ) (idx := idx) (D := D) (J := J) (m := m)
    (d := d) (w := w) (b := b)).net.count = 0 := rfl

/-- The threshold reads all bits in their incoming little-endian order. -/
theorem yNet_eval (query : Query σ idx D J m → Bool)
    (grid : Option σ → Fin (d*w) → Bool) (y : Fin b → Bool) :
    yNet.eval (number (Sum.elim query (encodeGuess grid y))) = y := by
  rw [yNet,route_eval]
  rfl

variable [Field K] [Fact p.Prime] [Algebra (ZMod p) K]

/-- Feed the raw column address followed by the terminal register to the
advised table of prime-field coordinate functionals. -/
noncomputable def project (width : ℕ) (B : Module.Basis (Fin d) (ZMod p) K)
    (π : Fin D → K →ₗ[ZMod p] ZMod p) : BooleanNetwork (Fintype.card (Input σ idx D J m d width b)+d*width) width :=
  let T := Input σ idx D J m d width b
  let column := select fun j => ((Fintype.equivFin T) (addressWire true j)).castAdd (d*width)
  let register := select (Fin.natAdd (Fintype.card T))
  (column.pair register).comp (ResidueEntryBasis.projectionLookup _ width B π)

/-- The linear functional selected from the tape is exactly the queried column's
functional on the represented field register. -/
theorem project_eval (hp : p < 2^w) (B : Module.Basis (Fin d) (ZMod p) K)
    (π : Fin D → K →ₗ[ZMod p] ZMod p) (H : ℕ) (e μ k : Exponent σ)
    (row col : Fin D) (δ : J → ℕ) (grid : Option σ → Fin (d*w) → Bool)
    (y : Fin b → Bool) (z : Fin (d*w) → Bool) (a : K) (hz : Represents B z a) :
    value ((project (idx := idx) (m := m) w B π).eval (Fin.append
      (number (Sum.elim (encodeQuery idx H m e μ k row col δ) (encodeGuess grid y))) z)) =
        (π col a).val := by
  let tape : Tape → Bool := Sum.elim (encodeQuery idx H m e μ k row col δ) (encodeGuess grid y)
  let f := Fin.append (number tape) z
  have left : f ∘ (fun j => ((Fintype.equivFin Tape) (addressWire true j)).castAdd (d*w)) =
      addressWord col := by
    funext j
    simp only [f,Function.comp_apply,Fin.append_left,number,Equiv.symm_apply_apply]
    rfl
  have right : f ∘ Fin.natAdd (Fintype.card Tape) = z := funext (fun _ => Fin.append_right ..)
  change value ((project w B π).eval f) = _
  rw [project,eval_comp,eval_pair,eval_select,eval_select,left,right]
  exact ResidueEntryBasis.projectionLookup_at (Nat.le_pow_clog Nat.one_lt_two _) hp B π
    _ col (addressWord_value col) z a hz

/-- The routing before the projection table adds no gates. -/
theorem project_count (B : Module.Basis (Fin d) (ZMod p) K)
    (π : Fin D → K →ₗ[ZMod p] ZMod p) :
    (project (σ := σ) (idx := idx) (J := J) (m := m) (b := b) w B π).net.count ≤
      ResidueEntryBasis.lookupBudget D w (Nat.clog 2 D) (w+d*(w+limbCost w+limbCost w)) := by
  simpa only [project,count_comp,count_pair,count_select,zero_add] using
    ResidueEntryBasis.projectionLookup_count (r := Nat.clog 2 D) (w := w) B π

end ResidueEntryOutput

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalResidueRAMBoard
section
/-!
# Wiring external pins and unshifted team tallies to the residue verifier

The physical pin fields and tally words are little-endian. The Laurent
preprocessor expects three high-bit-first offset words. The only arithmetic
in this wiring adds the advised box radius to each parameter multiplicity
using a bit adder at the full index width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM.Board

open Diagonal ResidueEntryInput ResidueEntryField ExactQuantumFactoring BooleanNetwork BitArithmetic
open ResiduePins ResidueBox VPVNP.RAMSerialization
open scoped Classical

/-- The row and column pin fields and the team's serialized parameter and gadget tallies. -/
abbrev Physical (h pin tally : ℕ) (J : Type*) :=
  (Bool × Fin ((h+2)*pin)) ⊕ ((Fin h ⊕ J) × Fin tally)

variable {h pin tally idx m D H : ℕ} {J G : Type*} [Fintype J] [Fintype G]

set_option maxHeartbeats 2000000

local notation "BoardTape" => Physical h pin tally J ⊕ G
local notation "Net" => BooleanNetwork (Fintype.card BoardTape)

/-- The actual public bits are packed pin fields and unsigned team tallies.
There is no tally for the distinguished time coordinate. -/
def physicalInput (row col : Fin ((h+2)*pin) → Bool) (μ : Fin h → ℕ) (δ : J → ℕ) :
    Physical h pin tally J → Bool :=
  Sum.elim (fun (side,j) => (if side then col else row) j)
    (fun (t,j) => (Sum.elim μ δ t).testBit j.val)

/-- Pin field zero holds the basis address, field one the time exponent. -/
def exponentField : Option (Fin h) → Fin (h+2)
  | none => 1
  | some j => j.succ.succ

/-- A physical packed pin selected from the joint input. -/
noncomputable def pinBits (side : Bool) : Net ((h+2)*pin) :=
  route (fun j => (.inl (.inl (side,j)) : BoardTape))

/-- A physical tally word selected from the joint input. -/
noncomputable def tallyBits (tag : Fin h ⊕ J) : Net tally :=
  route (fun j => (.inl (.inr (tag,j)) : BoardTape))

/-- The shifted unsigned multiplier at index width. Its time-coordinate power is zero. -/
noncomputable def offsetNet (idx H : ℕ) (i : Option (Fin h)) : Net idx :=
  match i with
  | none => literal _ idx H
  | some j => ((((tallyBits (.inl j)).comp (resizeWord tally idx)).pair (literal _ idx H)).comp (add idx))

/-- Select one bit of an already computed shared word. -/
def pick {n k : ℕ} (A : BooleanNetwork n k) (i : Fin k) : BooleanNetwork n 1 :=
  A.rewire (fun _ => i)

/-- A complete joint verifier input bit, routed from the physical packet.
Taking a bit after resizing zero-extends small fields and reverses the
exponent words to the preprocessor's high-bit-first convention. -/
noncomputable def queryBit (H : ℕ) : (Query (Fin h) idx D J m ⊕ G) → Net 1
  | .inl (.inl (tag,i,j)) =>
    if tag = 1 then pick (offsetNet idx H i) j.rev
    else pick (((pinBits (tag != 0)).comp (Pins.field (exponentField i))).comp
      (resizeWord pin idx)) j.rev
  | .inl (.inr (.inl (side,j))) =>
    pick (((pinBits side).comp (Pins.field 0)).comp (resizeWord pin (Nat.clog 2 D))) j
  | .inl (.inr (.inr (l,j))) => pick ((tallyBits (.inr l)).comp (resizeWord tally m)) j
  | .inr g => bit (Fintype.equivFin BoardTape (.inr g))

private theorem resizeBit {n a k : ℕ} (A : BooleanNetwork n a) (x : Basis n) (j : Fin k) :
    ((A.comp (resizeWord a k)).eval x j) = (value (A.eval x)).testBit j.val := by
  rw [eval_comp, ← bitsValue_bit ((resizeWord a k).eval (A.eval x)) j,resizeWord_value,BitVec.getLsbD_setWidth]
  simp [value,BitVec.getLsbD,j.isLt]

private theorem offset_value (H : ℕ) (i : Option (Fin h)) (row col : Fin ((h+2)*pin) → Bool)
    (μ : Fin h → ℕ) (δ : J → ℕ) (guess : G → Bool) (hm : ∀ j, μ j < 2^tally)
    (b : Fin idx) :
    (offsetNet idx H i).eval (number (Sum.elim (physicalInput (tally := tally) row col μ δ) guess)) b =
      ((i.elim 0 μ) + H).testBit b.val := by
  cases i with
  | none =>
    rw [offsetNet,literal,← bitsValue_bit ((wordConstant _).eval _) b,wordConstant_eval]
    simp only [BitVec.getLsbD_ofNat, b.isLt, decide_true, Bool.true_and, Option.elim_none, zero_add]
  | some j =>
    let x := number (Sum.elim (physicalInput (tally := tally) row col μ δ) guess)
    have hv : value ((tallyBits (.inl j)).eval x) = μ j := by
      change value ((route _).eval (number _)) = _
      rw [route_eval]
      exact bitsValue_ofFn ⟨μ j,hm j⟩
    rw [offsetNet,eval_comp,eval_pair,add_correct,leftWord_append,rightWord_append,eval_comp,resizeWord_value,
      literal,wordConstant_eval,BitVec.getLsbD,BitVec.toNat_add,
      BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    change (((value ((tallyBits (.inl j)).eval x)) % 2^idx + H % 2^idx) % 2^idx).testBit b.val = _
    rw [hv, ← Nat.add_mod, Nat.testBit_mod_two_pow]
    simp

private theorem pin_field_val (hβ : D ≤ 2^pin) (hH : 2*H < 2^pin)
    (i : Index (Fin D) (Fin h) H) (f : Fin (h+2)) :
    value ((Pins.field f).eval ((boxPinCodec h hβ hH).encode i)) = (pinWords hβ hH i f).val := by
  rw [Pins.field_value]
  exact congrArg (fun z : Fin (h+2) → VPVNP.BurstRAM.Word pin => (z f).val)
    ((arrayBits (h+2) pin).symm_apply_apply _)

/-- On actual pin words and unsigned tally bits, each selected wire has the
exact value used in the residue coefficient formula. -/
theorem queryBit_value (hβ : D ≤ 2^pin) (hH : 2*H < 2^pin)
    (i j : Index (Fin D) (Fin h) H) (μ : Fin h →₀ ℕ) (δ : J → ℕ)
    (hm : ∀ l, μ l < 2^tally) (hd : ∀ l, δ l < 2^tally) (guess : G → Bool)
    (t : Query (Fin h) idx D J m ⊕ G) :
    let raw := physicalInput (tally := tally) ((boxPinCodec h hβ hH).encode i) ((boxPinCodec h hβ hH).encode j) μ δ
    (queryBit H t).eval (number (Sum.elim raw guess)) 0 =
      Sum.elim (encodeQuery idx H m i.2.val (parameterShift μ) j.2.val i.1 j.1 δ) guess t := by
  intro raw
  rcases t with (⟨tag,l,b⟩ | (⟨side,b⟩ | ⟨k,b⟩)) | g
  · by_cases one : tag = 1
    · rw [queryBit, ite_eq_left one]
      change (offsetNet idx H l).eval (number (Sum.elim raw guess)) b.rev = _
      rw [offset_value H l _ _ _ _ guess hm b.rev]
      cases l <;> simp [ResidueIndex.encode,encodeQuery,one,parameterShift,Fin.rev,Nat.sub_sub,Nat.add_comm]
      congr 1; omega
    · rw [queryBit, ite_eq_right one]
      change ((_ : Net pin).comp (resizeWord pin idx)).eval _ b.rev = _
      rw [resizeBit,eval_comp,pinBits,route_eval]
      by_cases zero : tag = 0
      · have bits : (Sum.elim raw guess ∘ fun k => Sum.inl (Sum.inl (tag != 0,k))) =
            (boxPinCodec h hβ hH).encode i := by funext k; simp [raw,physicalInput,zero]
        rw [bits,pin_field_val hβ hH i]
        cases l <;> simp [encodeQuery,ResidueIndex.encode,zero,pinWords,exponentField,Fin.rev,Nat.sub_sub,Nat.add_comm]
      · have bits : (Sum.elim raw guess ∘ fun k => Sum.inl (Sum.inl (tag != 0,k))) =
            (boxPinCodec h hβ hH).encode j := by funext k; simp [raw,physicalInput,zero]
        rw [bits,pin_field_val hβ hH j]
        cases l <;> simp [encodeQuery,ResidueIndex.encode,zero,one,pinWords,exponentField,Fin.rev,Nat.sub_sub,Nat.add_comm]
  · change ((_ : Net pin).comp (resizeWord pin (Nat.clog 2 D))).eval _ b = _
    rw [resizeBit,eval_comp,pinBits,route_eval]
    cases side <;> simp [raw,physicalInput,Function.comp_def,pin_field_val hβ hH,encodeQuery,
      addressWord, pinWords, -BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat]
  · change ((_ : Net tally).comp (resizeWord tally m)).eval _ b = _
    rw [resizeBit,tallyBits,route_eval]
    have hv := bitsValue_ofFn (⟨δ k,hd k⟩ : Fin (2^tally))
    rw [show value (Sum.elim raw guess ∘ fun z => Sum.inl (Sum.inr (Sum.inr k,z))) = δ k from hv]
    rfl
  · simp [queryBit,number]

end DiagonalResidueRAM.Board

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0303b
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalResidueRAMBoardNetwork
section
/-!
# The complete padded-pin query preprocessor

One advised Boolean network takes the actual two pin fields and the unsigned
team subtotals. Invalid pins produce zero. Valid pins select the exact joint
input of the field verifier, including a multiword addition of the advised
box radius.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM.Board

open Diagonal ResidueEntryInput ResidueEntryField ResiduePins ExactQuantumFactoring BooleanNetwork BitArithmetic
open scoped Classical

variable {h pin tally idx m D H : ℕ} {J G : Type*} [Fintype J] [Fintype G]

local notation "Source" => Physical h pin tally J ⊕ G
local notation "Target" => Query (Fin h) idx D J m ⊕ G

/-- All joint input pins, numbered exactly as in the chart verifier. -/
noncomputable def inputNet (H : ℕ) : BooleanNetwork (Fintype.card Source) (Fintype.card Target) :=
  vector (fun i => queryBit H ((Fintype.equivFin Target).symm i))

/-- Reject each invalid padded pin, and otherwise run the field verifier on
the prepared input. -/
noncomputable def guarded (H : ℕ) (N : BooleanNetwork (Fintype.card Target) 1) :
    BooleanNetwork (Fintype.card Source) 1 :=
  (((pinBits false).comp (Pins.guard h pin D H)).band ((pinBits true).comp (Pins.guard h pin D H))).band
    ((inputNet H).comp N)

/-- All preprocessed input bits, including the private guesses, agree with the
joint verifier input on a valid pin pair. -/
theorem inputNet_value (hβ : D ≤ 2^pin) (hH : 2*H < 2^pin)
    (i j : Index (Fin D) (Fin h) H) (μ : Fin h →₀ ℕ) (δ : J → ℕ)
    (hm : ∀ l, μ l < 2^tally) (hd : ∀ l, δ l < 2^tally) (guess : G → Bool) :
    let raw := physicalInput (tally := tally) ((boxPinCodec h hβ hH).encode i) ((boxPinCodec h hβ hH).encode j) μ δ
    (inputNet (idx := idx) (m := m) H).eval (number (Sum.elim raw guess)) =
      number (Sum.elim (encodeQuery idx H m i.2.val (parameterShift μ) j.2.val i.1 j.1 δ) guess) := by
  intro raw
  funext t
  rw [inputNet,eval_vector]
  exact queryBit_value hβ hH i j μ δ hm hd guess _

private theorem sideBits (side : Bool) (row col : Fin ((h+2)*pin) → Bool)
    (μ : Fin h → ℕ) (δ : J → ℕ) (guess : G → Bool) :
    (pinBits side).eval (number (Sum.elim (physicalInput (tally := tally) row col μ δ) guess)) =
      if side then col else row := by
  rw [pinBits,route_eval]
  cases side <;> rfl

/-- Full semantics on every pair of raw external pins, including out-of-box
words. The offsets and basis addresses come from the actual decoded indices. -/
theorem guarded_eval (hβ : D ≤ 2^pin) (hH : 2*H < 2^pin) (N : BooleanNetwork (Fintype.card Target) 1)
    (row col : Fin ((h+2)*pin) → Bool) (μ : Fin h →₀ ℕ) (δ : J → ℕ)
    (hm : ∀ l, μ l < 2^tally) (hd : ∀ l, δ l < 2^tally) (guess : G → Bool) :
    let codec := boxPinCodec h hβ hH
    let raw := physicalInput (tally := tally) row col μ δ
    (guarded H N).eval (number (Sum.elim raw guess)) 0 =
      (codec.decode row).elim false fun i => (codec.decode col).elim false fun j =>
        N.eval (number (Sum.elim (encodeQuery idx H m i.2.val (parameterShift μ) j.2.val i.1 j.1 δ) guess)) 0 := by
  intro codec raw
  simp only [guarded, eval_band, eval_comp]
  rw [show (pinBits false).eval (number (Sum.elim raw guess)) = row from sideBits false row col μ δ guess,
      show (pinBits true).eval (number (Sum.elim raw guess)) = col from sideBits true row col μ δ guess]
  have check (b : Fin ((h+2)*pin) → Bool) : (Pins.guard h pin D H).eval b 0 = (codec.decode b).isSome :=
    Bool.eq_iff_iff.mpr (Pins.guard_correct hβ hH b)
  rw [check,check]
  cases hr : codec.decode row with
  | none => rfl
  | some i =>
    cases hc : codec.decode col with
    | none => rfl
    | some j =>
      obtain rfl := (codec.decode_eq_some row i).mp hr
      obtain rfl := (codec.decode_eq_some col j).mp hc
      rw [inputNet_value hβ hH i j μ δ hm hd guess]
      rfl

/-- A single output pin needs at most one width-indexed addition and two width
conversions. Constant zero, source selection and endianness use no extra gates. -/
theorem queryBit_count (H : ℕ) (t : Target) :
    ((queryBit H t : BooleanNetwork (Fintype.card Source) 1).net.count) ≤
      100*(idx+m+Nat.clog 2 D+1) := by
  have off (i : Option (Fin h)) :
      ((offsetNet idx H i : BooleanNetwork (Fintype.card Source) idx).net.count) ≤ 88*idx+6 := by
    cases i with
    | none => simp [offsetNet,literal,wordConstant_count]; omega
    | some j =>
      have hw := resizeWord_count tally idx
      have hAdd := add_count idx
      simp only [offsetNet,count_comp,count_pair,tallyBits,route_count,literal,wordConstant_count]
      omega
  rcases t with (⟨tag,i,j⟩ | (⟨side,j⟩ | ⟨l,j⟩)) | g
  · by_cases one : tag = 1
    · rw [queryBit,ite_eq_left one]
      simp only [pick,count_rewire]
      exact (off i).trans (by omega)
    · rw [queryBit,ite_eq_right one]
      simp only [pick,count_rewire, count_comp, pinBits,route_count, Pins.field,count_select]
      have := resizeWord_count pin idx
      omega
  · simp only [queryBit,pick,count_rewire,count_comp,pinBits,route_count,Pins.field,count_select]
    have := resizeWord_count pin (Nat.clog 2 D)
    omega
  · simp only [queryBit,pick,count_rewire,count_comp,tallyBits,route_count]
    have := resizeWord_count tally m
    omega
  · simp [queryBit]

/-- The physical-board preprocessing and both range guards have an explicit
polynomial budget, with one occurrence of the shared chart verifier. -/
theorem guarded_count (H : ℕ) (N : BooleanNetwork (Fintype.card Target) 1) :
    ((guarded H N : BooleanNetwork (Fintype.card Source) 1).net.count) ≤
      N.net.count + Fintype.card Target*(100*(idx+m+Nat.clog 2 D+1)) +
        2*((h+3)*(100*pin+25)) + 2 := by
  have hin := count_vector_le
    (fun t => (queryBit H ((Fintype.equivFin Target).symm t) : BooleanNetwork (Fintype.card Source) 1))
    (fun t => queryBit_count H ((Fintype.equivFin Target).symm t))
  have hguard := Pins.guard_count h pin D H
  simp only [guarded,inputNet,count_band,count_comp,pinBits,route_count]
  omega

end DiagonalResidueRAM.Board

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueEntryBudget
section
/-! # Polynomial resource bounds for the shared §10.2 matrix-entry checker

Count the fixed input wires, the Boolean expansion of the field DAG, grid range checks
and the selected basis functional. The advice is the gate description consumed by the
fixed word-RAM interpreter. Its word width suffices for the entire description and the
valuation array at the same time.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryBudget

open VPVNP ResidueFourier ResidueEntryField ResidueEntryInput

/-- Query bit count for the three exponents, two basis addresses and gadget multiplicities. -/
def queryWidth (h idx D labels m : ℕ) := 3*(h*idx) + 2*Nat.clog 2 D + labels*m

/-- Private grid and threshold guess width. -/
def guessWidth (h d w b : ℕ) := h*(d*w)+b

/-- Number of field inputs to the joint gadget DAG. -/
def fieldArity (h idx labels m : ℕ) := h + (h*idx+3) + labels*m

/-- Arity counts the exact number of live field input registers. -/
theorem gadget_card (σ J : Type*) [Fintype σ] [Fintype J] (idx m : ℕ) :
    Fintype.card (GadgetInput σ idx J m) = fieldArity (Fintype.card (Option σ)) idx (Fintype.card J) m := by
  simp only [GadgetInput,EntryInput,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,fieldArity]

/-- Number of gates in the shared field DAG including its input-controlled gadget product. -/
def gadgetBudget (charts h s qBits fieldBits idx labels m : ℕ) :=
  entryGateBudget charts h s qBits fieldBits idx + labels*(5*m+1)+1

/-- Boolean cost of verifying that each interpolation coordinate is nonzero and canonical. -/
def guardBudget (h d w : ℕ) := h*((d*(49*w+9)+d*(49*w+12)+3)+1)+1

/-- Boolean cost of selecting the addressed prime-field projection. -/
def projectBudget (D d w : ℕ) :=
  ResidueEntryBasis.lookupBudget D w (Nat.clog 2 D) (w+d*(w+limbCost w+limbCost w))

/-- Gate budget of the complete joint checker, with the Fourier/gadget arithmetic DAG
supplied at gate count `dag`. The result measures AND/NOT transcript gates. -/
def jointBudget (h idx D d w labels m dag : ℕ) :=
  fieldArity h idx labels m * (d*w) * ResidueEntryInput.budget h idx D d w +
    dag*stepCost d w + d*w*w + guardBudget h d w + projectBudget D d w + 49*w + 9

/-- A valid upper bound for the field DAG may replace its actual gate count. -/
theorem jointBudget_mono_dag (h idx D d w labels m : ℕ) {k k' : ℕ} (hk : k ≤ k') :
    jointBudget h idx D d w labels m k ≤ jointBudget h idx D d w labels m k' := by
  unfold jointBudget
  gcongr

/-- A sufficient width for two disjoint banks starting at zero, including
all six header words and the two Boolean constants. -/
def ramWidth (u v g : ℕ) := Nat.clog 2 (u+v+4*g+16)

/-- The complete binary advice length for three addressed gate fields and six header words. -/
def adviceBits (u v g : ℕ) := DiagonalResidueRAM.adviceWords g * ramWidth u v g

/-- Placing the valuation bank immediately after the advice bank leaves all query,
guess and gate addresses representable in the chosen width. -/
theorem addresses_fit (u v g : ℕ) :
    DiagonalResidueRAM.adviceWords g + 2 + u + v + g < 2^ramWidth u v g := by
  apply lt_of_lt_of_le _ (Nat.le_pow_clog Nat.one_lt_two _)
  unfold DiagonalResidueRAM.adviceWords
  omega

/-- Neither address in any serialized gate record is truncated by the chosen RAM width. -/
theorem rows_fit {u v g : ℕ} (c : BooleanTranscript.Circuit (Fin u ⊕ Fin v) g) (i : Fin g) :
    let row := DiagonalResidueRAM.rows (DiagonalResidueRAM.adviceWords g) c.program i
    row.left < 2^ramWidth u v g ∧ row.right < 2^ramWidth u v g := by
  have ha := DiagonalResidueRAM.rows_addresses (DiagonalResidueRAM.adviceWords g) c.program i
  exact ⟨ha.1.trans (addresses_fit u v g),ha.2.trans (addresses_fit u v g)⟩

/-- The serialized gate records of any instantiated checker, including its header,
have precisely the charged binary length. -/
theorem advice_length {u v g : ℕ} (c : BooleanTranscript.Circuit (Fin u ⊕ Fin v) g) :
    ((DiagonalResidueRAM.adviceData (w := ramWidth u v g)
      (List.ofFn (DiagonalResidueRAM.rows (DiagonalResidueRAM.adviceWords g) c.program))).length + 6) *
        ramWidth u v g = adviceBits u v g := by
  rw [DiagonalResidueRAM.adviceData_length,List.length_ofFn]
  rfl

/-- Polynomial counts of coordinates, bits and labels give polynomial public input width. -/
theorem polynomiallyBounded_queryWidth {h idx D labels m : ℕ → ℕ}
    (hh : PolynomiallyBounded h) (hi : PolynomiallyBounded idx) (hD : PolynomiallyBounded D)
    (hL : PolynomiallyBounded labels) (hm : PolynomiallyBounded m) :
    PolynomiallyBounded fun n => queryWidth (h n) (idx n) (D n) (labels n) (m n) :=
  (((PolynomiallyBounded.const 3).mul (hh.mul hi)).add ((PolynomiallyBounded.const 2).mul hD.clog)).add (hL.mul hm)

/-- The full tuple of guesses has polynomial bit length. -/
theorem polynomiallyBounded_guessWidth {h d w b : ℕ → ℕ}
    (hh : PolynomiallyBounded h) (hd : PolynomiallyBounded d) (hw : PolynomiallyBounded w)
    (hb : PolynomiallyBounded b) :
    PolynomiallyBounded fun n => guessWidth (h n) (d n) (w n) (b n) :=
  (hh.mul (hd.mul hw)).add hb

/-- The arithmetic gate bound is polynomial in the chart gate count, dimensions and
binary widths of the extraction power, interpolation field and input multiplicities. -/
theorem polynomiallyBounded_gadgetBudget {charts h s qBits fieldBits idx labels m : ℕ → ℕ}
    (hc : PolynomiallyBounded charts) (hh : PolynomiallyBounded h) (hs : PolynomiallyBounded s)
    (hq : PolynomiallyBounded qBits) (hf : PolynomiallyBounded fieldBits) (hi : PolynomiallyBounded idx)
    (hL : PolynomiallyBounded labels) (hm : PolynomiallyBounded m) :
    PolynomiallyBounded fun n => gadgetBudget (charts n) (h n) (s n) (qBits n) (fieldBits n)
      (idx n) (labels n) (m n) :=
  ((polynomiallyBounded_entryGateBudget hc hh hs hq hf hi).add
    (hL.mul (((PolynomiallyBounded.const 5).mul hm).add (PolynomiallyBounded.const 1)))).add
    (PolynomiallyBounded.const 1)

/-- Polynomial Boolean cost of an extension-field step, including the multiplication table. -/
theorem polynomiallyBounded_stepCost {d w : ℕ → ℕ}
    (hd : PolynomiallyBounded d) (hw : PolynomiallyBounded w) :
    PolynomiallyBounded fun n => stepCost (d n) (w n) := by
  refine ((PolynomiallyBounded.const 20000).mul (((hd.add hw).add (.const 2)).pow 6)).of_le ?_
  intro n
  exact stepCost_le (Nat.le_add_right _ _) (by omega : w n ≤ d n + w n + 1)

/-- Polynomiality of the complete checker gate budget. -/
theorem polynomiallyBounded_jointBudget {h idx D d w labels m dag : ℕ → ℕ}
    (hh : PolynomiallyBounded h) (hi : PolynomiallyBounded idx) (hD : PolynomiallyBounded D)
    (hd : PolynomiallyBounded d) (hw : PolynomiallyBounded w) (hL : PolynomiallyBounded labels)
    (hm : PolynomiallyBounded m) (hg : PolynomiallyBounded dag) :
    PolynomiallyBounded fun n => jointBudget (h n) (idx n) (D n) (d n) (w n) (labels n) (m n) (dag n) := by
  let c := PolynomiallyBounded.const
  let ar := (hh.add ((hh.mul hi).add (c 3))).add (hL.mul hm)
  let dw := hd.mul hw
  let limb := (c 2000).mul ((hw.add (c 1)).pow 2)
  let sw := (c 49).mul hw
  let guard := (hh.mul ((((hd.mul (sw.add (c 9))).add (hd.mul (sw.add (c 12)))).add (c 3)).add (c 1))).add (c 1)
  let proj := ResidueEntryBasis.polynomiallyBounded_lookupBudget hD hw hD.clog
    (hw.add (hd.mul ((hw.add limb).add limb)))
  let ins := ResidueEntryInput.polynomiallyBounded_budget hh hi hD hd hw
  exact (((((((ar.mul dw).mul ins).add (hg.mul (polynomiallyBounded_stepCost hd hw))).add
    (dw.mul hw)).add guard).add proj).add sw).add (c 9)

/-- The full fixed description has polynomial bit length whenever the number of
public bits, private bits and shared gates is polynomially bounded. -/
theorem polynomiallyBounded_adviceBits {u v g : ℕ → ℕ}
    (hu : PolynomiallyBounded u) (hv : PolynomiallyBounded v) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded fun n => adviceBits (u n) (v n) (g n) :=
  let c := PolynomiallyBounded.const
  (((c 3).mul hg).add (c 6)).mul ((((hu.add hv).add ((c 4).mul hg)).add (c 16)).clog)

/-- Monotonicity of the advice-bit charge in the number of gates. -/
theorem adviceBits_mono (u v : ℕ) {g g' : ℕ} (h : g ≤ g') :
    adviceBits u v g ≤ adviceBits u v g' := by
  unfold adviceBits DiagonalResidueRAM.adviceWords ramWidth
  apply Nat.mul_le_mul
  · omega
  · exact Nat.clog_mono_right _ (by omega)

end ResidueEntryBudget

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueEntryBudgetJoint
section
/-! # The complete Boolean entry verifier satisfies the polynomial budget -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryBudget

open VPVNP ResidueFourier ResidueEntryInput ResidueEntryOutput ResidueEntryVerifierCore
open ExactQuantumFactoring BooleanNetwork ResidueEntryField

variable {σ J K : Type*} [Fintype σ] [Fintype J] [Field K]
  {idx D d w m b p dag : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

/-- Bound the actual numbered tape verifier using its gate-free grid, threshold and
column address routing, the index preprocessor, and the shared arithmetic DAG. -/
theorem joint_count (q H width : ℕ) (B : Module.Basis (Fin d) (ZMod p) K) (hp : p < 2^w)
    (C : Circuit K (GadgetInput σ idx J m) dag) (u : Fin D → K)
    (π : Fin D → K →ₗ[ZMod p] ZMod p) :
    (verifier B hp C (fieldNet (b := b) q H width B u) (valid p) yNet (project w B π)).net.count ≤
      jointBudget (Fintype.card (Option σ)) idx D d w (Fintype.card J) m dag := by
  let h := Fintype.card (Option σ)
  have hb := build_count B hp C (fieldNet (b := b) q H width B u)
    (valid p) yNet (project w B π) (ResidueEntryInput.budget h idx D d w) (fieldNet_count q H width B u)
  have hv := valid_count (σ := σ) (idx := idx) (D := D) (J := J) (m := m)
    (d := d) (w := w) (b := b) p
  have hπ := project_count (σ := σ) (idx := idx) (J := J) (m := m) (b := b) (w := w) B π
  simp only [yNet_count,Nat.add_zero,gadget_card] at hb
  apply hb.trans
  dsimp only [jointBudget,guardBudget,projectBudget,h]
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add_left hv _) hπ) _) _

/-- A DAG gate upper bound controls both the instantiated Boolean circuit and its
complete serialized advice on the exact query and guess types. -/
theorem joint_resources (q H width k : ℕ) (B : Module.Basis (Fin d) (ZMod p) K) (hp : p < 2^w)
    (C : Circuit K (GadgetInput σ idx J m) dag) (u : Fin D → K)
    (π : Fin D → K →ₗ[ZMod p] ZMod p) (hk : dag ≤ k) :
    let g := (verifier B hp C (fieldNet (b := b) q H width B u) (valid p) yNet (project w B π)).net.count
    let h := Fintype.card (Option σ)
    let L := Fintype.card J
    let T := jointBudget h idx D d w L m k
    g ≤ T ∧ adviceBits (Fintype.card (Query σ idx D J m)) (Fintype.card (Guess σ d w b)) g ≤
      adviceBits (queryWidth h idx D L m) (guessWidth h d w b) T := by
  dsimp only
  have h := (joint_count (b := b) q H width B hp C u π).trans (jointBudget_mono_dag _ _ _ _ _ _ _ hk)
  refine ⟨h,?_⟩
  rw [ResidueEntryInput.query_card,ResidueEntryInput.guess_card]
  exact adviceBits_mono _ _ h

end ResidueEntryBudget

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueEntryOutputEvaluation
section
/-! # Acceptance of the binary residue-entry verifier on every raw guess -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryOutput

open ExactQuantumFactoring BooleanNetwork BitArithmetic VPVNP
open ResidueEntryInput ResidueEntryField ResidueEntryVerifierCore ResidueFourier ResidueBox
open scoped Classical

variable {σ J ι E K : Type*} [Fintype σ] [Fintype J] [Fintype ι]
  [Field E] [Field K] [Fintype K] {idx D m d w b p gates : ℕ}
  [Fact p.Prime] [Algebra (ZMod p) K]

/-- For fixed query data and arbitrary binary guesses, the common verifier
accepts exactly when the final word is below the projected interpolation
summand. Out-of-range limbs and zero grid points give value zero. -/
theorem build_eval_scalar (hp : p < 2^w) (hb : b ≤ w) (B : Module.Basis (Fin d) (ZMod p) K)
    (φ : E →+* K) (basis : Fin D → E) (π : Fin D → K →ₗ[ZMod p] ZMod p)
    (C : Circuit K (GadgetInput σ idx J m) gates) (q H width : ℕ)
    (g : ι → MvPolynomial (Option σ) E) (a : E)
    (e μ k : Exponent σ) (row col : Fin D) (δ : J → ℕ)
    (hc : ∀ x : Option σ → Kˣ, C.eval id
        (Sum.elim (queryAssignment q H width idx x (ResidueIndex.encode idx H e μ k) 1 (φ (basis row)))
          (fun (j,i) => if (δ j).testBit i.val then 1 else 0)) =
        pathSummand φ q g a (basis row) e μ k x)
    (grid : Option σ → Fin (d*w) → Bool) (y : Fin b → Bool) :
    (build B hp C (fieldNet q H width B (φ ∘ basis)) (valid p) yNet (project w B π)).eval
        (number (Sum.elim (encodeQuery idx H m e μ k row col δ) (encodeGuess grid y))) = true ↔
      value y < (packedValue B (fun x => π col
        (pathSummand φ q g a (basis row) e μ k x))
        (fun i => limbWords d w (grid i))).val := by
  let query := encodeQuery idx H m e μ k row col δ
  let raw := number (Sum.elim query (encodeGuess grid y))
  let inputs := fieldNet (σ := σ) (idx := idx) (J := J) (m := m) (w := w) (b := b) q H width B (φ ∘ basis)
  let C' := build B hp C inputs (valid p) yNet (project w B π)
  let f (x : Option σ → Kˣ) : GadgetInput σ idx J m → K := Sum.elim
    (queryAssignment q H width idx x (ResidueIndex.encode idx H e μ k) 1 (φ (basis row)))
    (fun (j,i) => if (δ j).testBit i.val then (1 : K) else 0)
  let R (x : Option σ → Kˣ) := pathSummand φ q g a (basis row) e μ k x
  let limbs (i : Option σ) := limbWords d w (grid i)
  have guard := valid_eval hp query grid y
  have hg (hv : ∀ i, validLimbs p (limbs i)) (x : Option σ → Kˣ)
      (hx : ∀ i, (x i : K) = unpackScalar B (limbs i)) :
      C'.eval raw = true ↔ value y < (π col (R x)).val := by
    have hh := build_eval B hp hb C inputs (valid p) yNet (project w B π) raw (f x) (π col (R x))
      (fun _ => fieldNet_represents_valid q H width hp B (φ ∘ basis) e μ k row col δ grid y x hv hx)
      (fun _ z hz => (project_eval hp B π H e μ k row col δ grid y z _ hz).trans
        (congrArg (fun a => (π col a).val) (hc x)))
    rw [yNet_eval query grid y] at hh
    exact hh.trans (and_iff_right (guard.mpr hv))
  change C'.eval raw = true ↔ value y < (packedValue B (fun x => π col (R x)) limbs).val
  rw [packedValue]
  split
  next hv => exact hg hv _ (fun _ => rfl)
  next hv =>
    have h := build_eval B hp hb C inputs (valid p) yNet (project w B π) raw
      (fun _ => 0) 0 (fun ok => (hv (guard.mp ok)).elim) (fun ok => (hv (guard.mp ok)).elim)
    exact h.trans (by simp)

/-- Specialization to the product of gadget values specified by their multiplicity words. -/
theorem build_eval_packed (hp : p < 2^w) (hb : b ≤ w) (B : Module.Basis (Fin d) (ZMod p) K)
    (φ : E →+* K) (basis : Fin D → E) (π : Fin D → K →ₗ[ZMod p] ZMod p)
    (C : Circuit K (GadgetInput σ idx J m) gates) (q H width : ℕ)
    (g : ι → MvPolynomial (Option σ) E) (gadgets : J → E)
    (e μ k : Exponent σ) (row col : Fin D) (δ : J → ℕ)
    (hc : ∀ x : Option σ → Kˣ, C.eval id
        (Sum.elim (queryAssignment q H width idx x (ResidueIndex.encode idx H e μ k) 1 (φ (basis row)))
          (fun (j,i) => if (δ j).testBit i.val then 1 else 0)) =
        pathSummand φ q g (∏ j, gadgets j^δ j) (basis row) e μ k x)
    (grid : Option σ → Fin (d*w) → Bool) (y : Fin b → Bool) :
    (build B hp C (fieldNet q H width B (φ ∘ basis)) (valid p) yNet (project w B π)).eval
        (number (Sum.elim (encodeQuery idx H m e μ k row col δ) (encodeGuess grid y))) = true ↔
      value y < (packedValue B (fun x => π col
        (pathSummand φ q g (∏ j, gadgets j^δ j) (basis row) e μ k x))
        (fun i => limbWords d w (grid i))).val :=
  build_eval_scalar hp hb B φ basis π C q H width g (∏ j, gadgets j^δ j) e μ k row col δ hc grid y

end ResidueEntryOutput

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueEntryVerifier
section
/-! # The single advised matrix-entry circuit

At one scale, the shared binary verifier is selected before the substituted row, live
column, gadget multiplicities and parameter exponents. Summing its Boolean outputs over
all private guesses gives the actual prime-field matrix entry of §10.2. The gate budget
only charges binary lengths and the dimensions of the chart, field bases, and gadget list.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryVerifier

open ResiduePins ResidueFourier ResidueBox ResidueIndex ResidueEntryInput ResidueEntryBudget
open ResidueEntryOutput ResidueEntryVerifierCore ResidueEntryField
open VPVNP ExactQuantumFactoring
open scoped BigOperators Classical

variable {σ ι J E K : Type*} [Fintype σ] [Fintype ι] [Fintype J] [Field E] [Field K] [Fintype K]
variable {p idx D d w m : ℕ} [Fact p.Prime] [Algebra (ZMod p) E] [Algebra (ZMod p) K]

/-- Count the accepted tapes of any field DAG giving the true summand at a fixed query. -/
theorem counted_scalar (BE : Module.Basis (Fin D) (ZMod p) E) (BK : Module.Basis (Fin d) (ZMod p) K)
    (φ : E →ₐ[ZMod p] K) (π : Fin D → K →ₗ[ZMod p] ZMod p)
    (hπ : ∀ j, (π j).comp φ.toLinearMap = BE.coord j)
    (hp : p < 2^w) (q H width : ℕ) (hq : 0 < q) (g : ι → MvPolynomial (Option σ) E)
    (hwidth : (q-1) * ∑ t, (g t).totalDegree < Fintype.card Kˣ) (a : E)
    {gates : ℕ} (C : Circuit K (GadgetInput σ idx J m) gates) (i j : Index (Fin D) σ H)
    (μ : Exponent σ) (δ : J → ℕ)
    (hc : ∀ x : Option σ → Kˣ, C.eval id (Sum.elim
      (queryAssignment q H width idx x (ResidueIndex.encode idx H i.2.val μ j.2.val) 1 (φ (BE i.1)))
      (fun (l,b) => if (δ l).testBit b.val then 1 else 0)) =
        pathSummand φ q g a (BE i.1) i.2.val μ j.2.val x) :
    let b := Nat.clog 2 p
    let query := encodeQuery idx H m i.2.val μ j.2.val i.1 j.1 δ
    let F := build BK hp C (fieldNet (b := b) q H width BK (φ ∘ BE)) (valid p) yNet (project w BK π)
    (∑ guess : Guess σ d w b → Bool, if F.eval (number (Sum.elim query guess)) then
      (1 : ZMod p) else 0) = weights BE H q hq g (.id E) μ a i j := by
  intro b query F
  let R (x : Option σ → Kˣ) := π j.1 (pathSummand φ q g a (BE i.1) i.2.val μ j.2.val x)
  let S (z : Option σ → LimbWords d w) (y : Fin (2^b)) : ZMod p :=
    if y.val < (packedValue BK R z).val then 1 else 0
  let e := guessEquiv σ d w b
  have hb : b ≤ w := Nat.clog_le_of_le_pow hp.le
  have hbit (z : Option σ → LimbWords d w) (y : Fin (2^b)) :
      (if F.eval (number (Sum.elim query (e.symm (z,y)))) then (1 : ZMod p) else 0) = S z y := by
    let grid := fun s => (limbWords d w).symm (z s)
    let bits := ((bitsEquiv b).trans BitVec.equivFin.toEquiv).symm y
    have hv := build_eval_scalar hp hb BK φ.toRingHom BE π C q H width g a i.2.val μ j.2.val
      i.1 j.1 δ hc grid bits
    have hval : value bits = y.val := congrArg Fin.val
      (((bitsEquiv b).trans BitVec.equivFin.toEquiv).apply_symm_apply y)
    have he : F.eval (number (Sum.elim query (e.symm (z,y)))) = true ↔
        y.val < (packedValue BK R z).val := by
      rw [show e.symm (z,y) = encodeGuess grid bits from rfl]
      dsimp only [F, query, R]
      simp only [hval, grid, Equiv.apply_symm_apply] at hv
      exact hv
    exact if_congr he rfl rfl
  calc
    _ = ∑ zy : (Option σ → LimbWords d w) × Fin (2^b), S zy.1 zy.2 := by
      rw [← e.symm.sum_comp (fun guess =>
        if F.eval (number (Sum.elim query guess)) then (1 : ZMod p) else 0)]
      exact Finset.sum_congr rfl fun zy _ => hbit zy.1 zy.2
    _ = ∑ z, ∑ y, S z y := Fintype.sum_prod_type _
    _ = _ := (packed_entry_count BK hp.le φ (BE.coord j.1) (π j.1) (hπ j.1) q hq g
      a (BE i.1) i.2.val μ j.2.val hwidth).symm

/-- A single shared binary network for all pins, exponents and gadget products. Its accepting
path count, reduced in the prime field, is the specified entry of the matrix in (10.1). -/
theorem exists_reader_network (BE : Module.Basis (Fin D) (ZMod p) E) (BK : Module.Basis (Fin d) (ZMod p) K)
    (φ : E →ₐ[ZMod p] K) (hp : p < 2 ^ w) (q H width s : ℕ) (hq : 0 < q)
    (hidx : 2*H*q+3*H+q+width+1 < 2^idx) (g : ι → MvPolynomial (Option σ) E)
    (hdeg : width = (q-1) * ∑ t, (g t).totalDegree) (hfield : width < Fintype.card Kˣ)
    (hg : ∀ t, circuitSize (g t) ≤ s) (gadgets : J → E) :
    let h := Fintype.card (Option σ)
    let b := Nat.clog 2 p
    let dag := gadgetBudget (Fintype.card ι) h s (q-1).size (Fintype.card Kˣ-1).size
      idx (Fintype.card J) m
    ∃ N : BooleanNetwork (Fintype.card (Input σ idx D J m d w b)) 1,
      N.net.count ≤ jointBudget h idx D d w (Fintype.card J) m dag ∧
        ∀ (i j : Index (Fin D) σ H) (μ : Exponent σ), Fits H μ →
        ∀ δ : J → ℕ, (∀ l, δ l < 2^m) →
          (∑ guess : Guess σ d w b → Bool, if N.eval (number (Sum.elim
            (encodeQuery idx H m i.2.val μ j.2.val i.1 j.1 δ) guess)) 0 then
              (1 : ZMod p) else 0) =
          weights BE H q hq g (.id E) μ (∏ l, gadgets l ^ δ l) i j := by
  intro h b dag
  choose π hπ using fun j => exists_coordinate_extension p φ (BE.coord j)
  obtain ⟨k, hk, C, hC⟩ := exists_gadgetEntryCircuit φ.toRingHom q H width idx s m hq hidx g hdeg hg gadgets
  let N := verifier BK hp C (fieldNet (b := b) q H width BK (φ ∘ BE)) (valid p) yNet (project w BK π)
  refine ⟨N, (joint_count (b := b) q H width BK hp C (φ ∘ BE) π).trans
    (jointBudget_mono_dag h idx D d w (Fintype.card J) m hk), ?_⟩
  intro i j μ hm δ hδ
  have hs := counted_scalar BE BK φ π hπ hp q H width hq g (hdeg ▸ hfield) (∏ l, gadgets l ^ δ l) C i j μ δ
    (fun x => hC (BE i.1) i.2.val μ j.2.val (fits_of_inBox i.2.property) hm
      (fits_of_inBox j.2.property) x δ hδ)
  simpa only [build, Transcript.circuit_eval] using hs

/-- A single binary circuit for all pins, exponents and gadget products. Its accepting
path count, reduced in the prime field, is the specified entry of the matrix in (10.1). -/
theorem exists_reader (BE : Module.Basis (Fin D) (ZMod p) E) (BK : Module.Basis (Fin d) (ZMod p) K)
    (φ : E →ₐ[ZMod p] K) (hp : p < 2 ^ w) (q H width s : ℕ) (hq : 0 < q)
    (hidx : 2*H*q+3*H+q+width+1 < 2^idx) (g : ι → MvPolynomial (Option σ) E)
    (hdeg : width = (q-1) * ∑ t, (g t).totalDegree) (hfield : width < Fintype.card Kˣ)
    (hg : ∀ t, circuitSize (g t) ≤ s) (gadgets : J → E) :
    let h := Fintype.card (Option σ)
    let b := Nat.clog 2 p
    let dag := gadgetBudget (Fintype.card ι) h s (q-1).size (Fintype.card Kˣ-1).size
      idx (Fintype.card J) m
    ∃ gates ≤ jointBudget h idx D d w (Fintype.card J) m dag,
      ∃ c : BooleanTranscript.Circuit (Fin (Fintype.card (Input σ idx D J m d w b))) gates,
        ∀ (i j : Index (Fin D) σ H) (μ : Exponent σ), Fits H μ →
        ∀ δ : J → ℕ, (∀ l, δ l < 2^m) →
          (∑ guess : Guess σ d w b → Bool, if c.eval (number (Sum.elim
            (encodeQuery idx H m i.2.val μ j.2.val i.1 j.1 δ) guess)) then
              (1 : ZMod p) else 0) =
          weights BE H q hq g (.id E) μ (∏ l, gadgets l ^ δ l) i j := by
  intro h b dag
  obtain ⟨N, hN, hcount⟩ := exists_reader_network (idx := idx) (m := m) BE BK φ hp q H width s hq hidx
    g hdeg hfield hg gadgets
  refine ⟨N.net.count, hN, Transcript.circuit N 0, ?_⟩
  intro i j μ hm δ hδ
  simpa only [Transcript.circuit_eval] using hcount i j μ hm δ hδ

end ResidueEntryVerifier

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueEntryBudgetFamily
section
/-! # Singly exponential coefficient and exponent bounds suffice for short matrix entries

The available hypotheses are on binary sizes of the field cardinality, extraction power,
chart radius and interval. They yield polynomial query and guess lengths, gate count and
serialized advice length simultaneously in the manuscript's size parameter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryBudget

open VPVNP ResidueEntryField

/-- If the coefficient field embeds in the interpolation field, both basis dimensions
and the modulus fit the one interpolation-field bit bound. -/
theorem field_dimensions {p D d : ℕ} [Fact p.Prime] {E K : Type*} [Field E] [Field K]
    [Fintype E] [Fintype K] [Algebra (ZMod p) E] [Algebra (ZMod p) K] (φ : E →+* K)
    (B₀ : Module.Basis (Fin D) (ZMod p) E) (B : Module.Basis (Fin d) (ZMod p) K) :
    D ≤ Nat.clog 2 (Fintype.card K) ∧ d ≤ Nat.clog 2 (Fintype.card K) ∧ p ≤ Fintype.card K := by
  have hk := Nat.le_pow_clog Nat.one_lt_two (Fintype.card K)
  have he := (Fintype.card_le_of_injective φ φ.injective).trans hk
  exact ⟨(dimensions_le B₀ he).1,(dimensions_le B hk).1,by
    simpa only [ZMod.card] using Fintype.card_le_of_injective _ (algebraMap (ZMod p) K).injective⟩

private theorem size_pred_le_clog (n : ℕ) : (n-1).size ≤ Nat.clog 2 n := by
  apply Nat.size_le.mpr
  have := Nat.le_pow_clog Nat.one_lt_two n
  have : 0 < 2^Nat.clog 2 n := by positivity
  omega

/-- Under the paper's dimension and logarithmic cardinality/radius bounds all four
entry resources are polynomially bounded in the original index. Here `card` is the
interpolation field's cardinality, so `(card-1-1).size` is the width of the Fermat
exponent used by the circuit for the inverse of a nonzero grid element. -/
theorem polynomiallyBounded_paperResources {h charts s q H width card D d p labels m : ℕ → ℕ}
    (hh : PolynomiallyBounded h) (hc : PolynomiallyBounded charts) (hs : PolynomiallyBounded s)
    (hq : PolynomiallyBounded fun n => Nat.clog 2 (q n))
    (hH : PolynomiallyBounded fun n => Nat.clog 2 (H n))
    (hwidth : PolynomiallyBounded fun n => Nat.clog 2 (width n))
    (hf : PolynomiallyBounded fun n => Nat.clog 2 (card n))
    (hL : PolynomiallyBounded labels) (hm : PolynomiallyBounded m)
    (hfield : ∀ n, D n ≤ Nat.clog 2 (card n) ∧ d n ≤ Nat.clog 2 (card n) ∧ p n ≤ card n) :
    let idx := fun n => ResidueIndex.workWidth (q n) (H n) (width n)
    let b := fun n => Nat.clog 2 (p n)
    let w := fun n => b n + 1
    let dag := fun n => gadgetBudget (charts n) (h n) (s n) (q n - 1).size (card n - 1 - 1).size
      (idx n) (labels n) (m n)
    let gates := fun n => jointBudget (h n) (idx n) (D n) (d n) (w n) (labels n) (m n) (dag n)
    let u := fun n => queryWidth (h n) (idx n) (D n) (labels n) (m n)
    let v := fun n => guessWidth (h n) (d n) (w n) (b n)
    PolynomiallyBounded u ∧ PolynomiallyBounded v ∧ PolynomiallyBounded gates ∧
      PolynomiallyBounded fun n => adviceBits (u n) (v n) (gates n) := by
  have hi := ResidueIndex.polynomiallyBounded_workWidth hq hH hwidth
  have hb := hf.of_le (fun n => Nat.clog_mono_right 2 (hfield n).2.2)
  have hw := hb.add (.const 1)
  have hD := hf.of_le fun n => (hfield n).1
  have hd := hf.of_le fun n => (hfield n).2.1
  have hqbits := hq.of_le fun n => size_pred_le_clog (q n)
  have hfbits := hf.of_le fun n => (Nat.size_le_size (show card n-1-1 ≤ card n-1 by omega)).trans
    (size_pred_le_clog (card n))
  have hdag := polynomiallyBounded_gadgetBudget hc hh hs hqbits hfbits hi hL hm
  have hgate := polynomiallyBounded_jointBudget hh hi hD hd hw hL hm hdag
  have hu := polynomiallyBounded_queryWidth hh hi hD hL hm
  have hv := polynomiallyBounded_guessWidth hh hd hw hb
  exact ⟨hu,hv,hgate,polynomiallyBounded_adviceBits hu hv hgate⟩

end ResidueEntryBudget

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueEntryReaderExtension
section
/-! # Choosing a small interpolation field for the common binary entry reader

The circuit uses one field extension for the whole matrix family. Its order is at most
the ground-field order times one more than the width of the interpolation interval.
Only the bit length of this order enters the Boolean circuit and advice bounds.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryVerifier

open ExactQuantumFactoring Module ResidueFourier ResidueBox ResiduePins
open ResidueEntryInput ResidueEntryBudget ResidueIndex VPVNP
open scoped BigOperators Classical

universe u

private theorem gridField (E : Type u) [Field E] [Fintype E] (width : ℕ) :
    ∃ (K : Type u) (_ : Field K) (_ : Fintype K) (_ : E →+* K),
      width < Nat.card Kˣ ∧ Nat.card K ≤ Fintype.card E * (width + 1) := by
  obtain ⟨K, hfinite, hw, hcard⟩ := exists_interpolation_field E width
  let _ : Fintype K := Fintype.ofFinite K
  exact ⟨↥K, inferInstance, inferInstance, algebraMap E K, hw, hcard⟩

private noncomputable def gridBasis (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Finite K]
    [Algebra (ZMod p) K] : Basis (Fin (Module.finrank (ZMod p) K)) (ZMod p) K :=
  Module.finBasis _ _

/-- A bounded interpolation field with a numbered prime-field basis. This same field
can serve either the arbitrary scalar encoding or the gadget-product encoding. -/
theorem exists_bounded_grid_basis {E : Type u} [Field E] [Fintype E] (p : ℕ) [Fact p.Prime]
    [CharP E p] [Algebra (ZMod p) E] {D : ℕ} (BE : Basis (Fin D) (ZMod p) E) (width : ℕ) :
    ∃ (K : Type u) (_ : Field K) (_ : Fintype K) (_ : Algebra (ZMod p) K),
      ∃ (_ : E →ₐ[ZMod p] K) (d : ℕ) (_ : Basis (Fin d) (ZMod p) K),
      width < Fintype.card Kˣ ∧ Fintype.card K ≤ Fintype.card E * (width+1) ∧
      D ≤ Nat.clog 2 (Fintype.card K) ∧ d ≤ Nat.clog 2 (Fintype.card K) ∧ p ≤ Fintype.card K := by
  obtain ⟨K, hK, hfinite, ιK, hwidth', hcard⟩ := gridField E width
  rw [Nat.card_eq_fintype_card] at hwidth' hcard
  let _ : CharP K p := charP_of_injective_ringHom ιK.injective p
  let _ : Algebra (ZMod p) K := ZMod.algebra _ _
  let φ : E →ₐ[ZMod p] K := { ιK with
    commutes' := DFunLike.congr_fun (RingHom.ext_zmod (ιK.comp (algebraMap _ _)) _) }
  let BK := gridBasis p K
  exact ⟨K, hK, hfinite, inferInstance, φ, _, BK, hwidth', hcard, field_dimensions φ.toRingHom BE BK⟩

/-- A common polynomially bounded binary reader for the multiplicative gadget query
at one scale, with explicit interpolation-field and bit-width bounds. -/
def GadgetEntryReader {σ ι J E : Type*} [Fintype σ] [Fintype ι] [Fintype J] [Field E] [Fintype E]
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) E] {D : ℕ} (BE : Basis (Fin D) (ZMod p) E)
    (q : ℕ) (hq : 0 < q) (H s : ℕ) (g : ι → MvPolynomial (Option σ) E)
    (m : ℕ) (gadgets : J → E) : Prop :=
    let width := (q-1) * ∑ t, (g t).totalDegree
    let idx := workWidth q H width
    let h := Fintype.card (Option σ)
    let b := Nat.clog 2 p
    let w := b+1
    ∃ N ≤ Fintype.card E * (width+1), width < N-1 ∧
      ∃ d, D ≤ Nat.clog 2 N ∧ d ≤ Nat.clog 2 N ∧ p ≤ N ∧
      ∃ circuit : BooleanNetwork (Fintype.card (Input σ idx D J m d w b)) 1,
        circuit.net.count ≤ jointBudget h idx D d w (Fintype.card J) m
          (gadgetBudget (Fintype.card ι) h s (q-1).size (N-1-1).size idx (Fintype.card J) m) ∧
        ∀ (i j : Index (Fin D) σ H) (μ : Exponent σ), Fits H μ →
        ∀ δ : J → ℕ, (∀ l, δ l < 2^m) →
          (∑ guess : Guess σ d w b → Bool, if circuit.eval (number (Sum.elim
            (encodeQuery idx H m i.2.val μ j.2.val i.1 j.1 δ) guess)) 0 then
              (1 : ZMod p) else 0) =
          weights BE H q hq g (.id E) μ (∏ l, gadgets l ^ δ l) i j

/-- Choose the actual interpolation extension, the limb basis and the common reader
before all basis and box indices. The resulting AND/NOT network has a resource bound
depending only on ground-field, degree, width and circuit-size parameters. -/
theorem exists_reader_over_base {σ ι J E : Type*} [Fintype σ] [Fintype ι] [Fintype J]
    [Field E] [Fintype E] (p : ℕ) [Fact p.Prime] [CharP E p] [Algebra (ZMod p) E]
    {D : ℕ} (BE : Basis (Fin D) (ZMod p) E) (q H s m : ℕ) (hq : 0 < q)
    (g : ι → MvPolynomial (Option σ) E) (hg : ∀ t, circuitSize (g t) ≤ s) (gadgets : J → E) :
    GadgetEntryReader BE q hq H s g m gadgets := by
  unfold GadgetEntryReader
  intro width idx h b w
  obtain ⟨K, hK, hfinite, hAlgebra, φ, d, BK, hwidth', hcard, hD, hd, hpN⟩ :=
    exists_bounded_grid_basis p BE width
  let N := Fintype.card K
  have hsize : Fintype.card Kˣ = N-1 := Fintype.card_units K
  have hp : p < 2^w := (ResidueEntryField.dimensions_le BK (Nat.le_pow_clog Nat.one_lt_two N)).2.2
  obtain ⟨c, hc, hcount⟩ := exists_reader_network (m := m) BE BK φ hp q H width s hq
    (workWidth_fit q H width) g rfl hwidth' hg gadgets
  refine ⟨N, hcard, hsize ▸ hwidth', _, hD, hd, hpN, c, ?_, hcount⟩
  rw [← hsize]; exact hc

end ResidueEntryVerifier

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalResidueRAMEntry
section
/-! # The actual finite-opcode processor for the §10.2 residue matrix entry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM RoutingISA ResiduePins ResidueBox ResidueIndex ResidueFourier
open ResidueEntryInput ResidueEntryBudget
open scoped BigOperators Classical

variable {σ ι J E K : Type*} [Fintype σ] [Fintype ι] [Fintype J] [Field E] [Field K] [Fintype K]
variable {p idx D d w m : ℕ} [Fact p.Prime] [Algebra (ZMod p) E] [Algebra (ZMod p) K]

set_option maxHeartbeats 2000000 in
/-- Once per chart, choose the Boolean advice for the finite opcode table.
For every queried pair of pins and every vector of parameter and gadget
multiplicities, the prime-field reduction of the actual number of native
accepting traces equals the specified residue matrix entry. -/
theorem exists_native_entry (BE : Module.Basis (Fin D) (ZMod p) E)
    (BK : Module.Basis (Fin d) (ZMod p) K) (φ : E →ₐ[ZMod p] K)
    (hp : p < 2 ^ w) (q H width s : ℕ) (hq : 0 < q)
    (hidx : 2*H*q+3*H+q+width+1 < 2^idx) (g : ι → MvPolynomial (Option σ) E)
    (hdeg : width = (q-1) * ∑ t, (g t).totalDegree) (hfield : width < Fintype.card Kˣ)
    (hg : ∀ t, circuitSize (g t) ≤ s) (gadgets : J → E) :
    let h := Fintype.card (Option σ)
    let b := Nat.clog 2 p
    let dag := gadgetBudget (Fintype.card ι) h s (q-1).size (Fintype.card Kˣ-1).size idx (Fintype.card J) m
    ∃ k ≤ jointBudget h idx D d w (Fintype.card J) m dag,
      ∃ C : BooleanTranscript.Circuit (Fin (Fintype.card (Input σ idx D J m d w b))) k,
        ∀ (wordWidth : ℕ) (pub : Arg → Word wordWidth) (mac : TeamOpcode.Macros wordWidth 8)
          (base advice : ℕ) (state : Bank wordWidth) (mem : Memory wordWidth),
        gateBase base (Fintype.card (Query σ idx D J m)) (Fintype.card (Guess σ d w b)) + k ≤ advice →
        advice + 3*k < 2^wordWidth →
        ∀ (i j : Index (Fin D) σ H) (μ : Exponent σ), Fits H μ →
        ∀ δ : J → ℕ, (∀ l, δ l < 2^m) →
          let query := encodeQuery idx H m i.2.val μ j.2.val i.1 j.1 δ
          (Nat.card (typedPaths (G := Guess σ d w b) pub mac base advice C query state mem) : ZMod p) =
            weights BE H q hq g (.id E) μ (∏ l, gadgets l ^ δ l) i j := by
  intro h b dag
  obtain ⟨k,hk,C,count⟩ := ResidueEntryVerifier.exists_reader (idx := idx) (m := m) BE BK φ hp q H width s
    hq hidx g hdeg hfield hg gadgets
  refine ⟨k,hk,C,?_⟩
  intro W pub mac base advice state mem hspace hlimit i j μ hm δ hδ query
  have hh := typed_count (Q := Query σ idx D J m) (G := Guess σ d w b)
    pub mac base advice C query state mem ⟨hspace,hlimit⟩
  have cast := congrArg (fun z : ℤ => (z : ZMod p)) hh
  push_cast at cast
  refine cast.trans (Eq.trans ?_ (count i j μ hm δ hδ))
  apply Finset.sum_congr (Finset.ext (fun _ => by simp)) (fun _ _ => rfl)

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI
end
end
end
