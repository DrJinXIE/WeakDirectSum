module
-- Regrouped for the proof of MO-444412. See NOTICE and audit/.
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Nat.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Multiset.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases

@[expose] public section

-- ORIGINAL MODULE OAI.Computability.VPVNP.Circuits
section


/-! # Exact arithmetic circuits and projections

Gates are listed in topological order. Each operand may use any earlier gate, a variable,
or any scalar in the coefficient ring. Only binary operations count toward the size.
The designated output is evaluated in the ring of formal multivariate polynomials.
-/

namespace OAI
namespace Computability
namespace VPVNP

/-- A binary addition, subtraction, or multiplication gate in an exact arithmetic circuit. -/
inductive BinOp where
  | add | sub | mul

/-- Interpret a gate's operation on its two ordered inputs in the target ring. -/
def BinOp.apply {A : Type*} [Ring A] : BinOp → A → A → A
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)

/-- A reference available after exactly `n` gates have been computed. -/
inductive Ref (R σ : Type*) (n : ℕ) where
  | var : σ → Ref R σ n
  | const : R → Ref R σ n
  | gate : Fin n → Ref R σ n

/-- A topologically ordered list of arithmetic gates. The index counts the gates already
available to subsequent operands. -/
inductive Program (R σ : Type*) : ℕ → Type _ where
  | nil : Program R σ 0
  | snoc {n : ℕ} (prev : Program R σ n) (op : BinOp) (a b : Ref R σ n) : Program R σ (n+1)

/-- An arithmetic program with one designated output. Its size index counts binary operations. -/
structure Circuit (R σ : Type*) (n : ℕ) where
  /-- The sequence of binary gates available to the output reference. -/
  program : Program R σ n
  /-- The input variable, ring constant, or previously computed gate selected as the output. -/
  output : Ref R σ n

variable {R S σ τ A B : Type*} {n : ℕ}

/-- Resolve an operand using the supplied interpretation of constants, inputs, and earlier gate
values. -/
def Ref.read (scalar : R → A) (input : σ → A) (wires : Fin n → A) : Ref R σ n → A
  | .const r => scalar r
  | .var i => input i
  | .gate i => wires i

/-- Evaluate the gates in topological order and return the value at every gate index. -/
def Program.run [Ring A] (scalar : R → A) (input : σ → A) :
    {n : ℕ} → Program R σ n → Fin n → A
  | _, .nil => Fin.elim0
  | _, .snoc p op a b =>
    let wires := p.run scalar input
    Fin.lastCases (op.apply (a.read scalar input wires) (b.read scalar input wires)) wires

/-- Read the designated output after evaluating the circuit with the supplied scalar and
variable assignments. -/
def Circuit.eval [Ring A] (c : Circuit R σ n) (scalar : R → A) (input : σ → A) : A :=
  c.output.read scalar input (c.program.run scalar input)

/-- The formal polynomial computed when each input is its corresponding indeterminate and each
scalar is a constant polynomial. -/
noncomputable def Circuit.polynomial [CommRing R] (c : Circuit R σ n) : MvPolynomial σ R :=
  c.eval MvPolynomial.C MvPolynomial.X

/-- Substitutions allowed in a projection. A variable may become a variable or a scalar. -/
abbrev Projection (R σ τ : Type*) := σ → τ ⊕ R

/-- Apply a projection to a variable operand and the supplied scalar map to a constant operand.
A gate reference keeps its index. -/
def Ref.subst (φ : Projection S σ τ) (f : R → S) : Ref R σ n → Ref S τ n
  | .var i => (φ i).elim Ref.var Ref.const
  | .const r => .const (f r)
  | .gate i => .gate i

/-- Project the variable operands and map the constants of every gate in the program. -/
def Program.subst (φ : Projection S σ τ) (f : R → S) :
    {n : ℕ} → Program R σ n → Program S τ n
  | _, .nil => .nil
  | _, .snoc p op a b => .snoc (p.subst φ f) op (a.subst φ f) (b.subst φ f)

/-- Apply the same variable projection and scalar map to the program and its designated output
reference. -/
def Circuit.subst (c : Circuit R σ n) (φ : Projection S σ τ) (f : R → S) : Circuit S τ n :=
  ⟨c.program.subst φ f, c.output.subst φ f⟩

/-- Specialize each scalar operand along the given map while retaining the circuit's input
variables. -/
def Circuit.mapConstants (c : Circuit R σ n) (f : R → S) : Circuit S σ n :=
  c.subst Sum.inl f

private theorem Ref.read_subst (φ : Projection S σ τ) (f : R → S)
    (s : S → A) (x : τ → A) (w : Fin n → A) (r : Ref R σ n) :
    (r.subst φ f).read s x w = r.read (s ∘ f) (fun i => (φ i).elim x s) w := by
  cases r with
  | var i => cases h : φ i <;> simp [Ref.subst, Ref.read, h]
  | const | gate => rfl

private theorem Program.run_subst [Ring A] (φ : Projection S σ τ) (f : R → S)
    (s : S → A) (x : τ → A) (p : Program R σ n) :
    (p.subst φ f).run s x = p.run (s ∘ f) (fun i => (φ i).elim x s) := by
  induction p with
  | nil => rfl
  | snoc p op a b ih => simp only [Program.subst, Program.run, ih, Ref.read_subst]

theorem Circuit.eval_subst [Ring A] (c : Circuit R σ n) (φ : Projection S σ τ)
    (f : R → S) (s : S → A) (x : τ → A) :
    (c.subst φ f).eval s x = c.eval (s ∘ f) (fun i => (φ i).elim x s) := by
  simp only [Circuit.eval, Circuit.subst, Program.run_subst, Ref.read_subst]

private theorem Ref.read_hom [Ring A] [Ring B] (h : A →+* B) (s : R → A) (x : σ → A)
    (w : Fin n → A) (r : Ref R σ n) :
    h (r.read s x w) = r.read (h ∘ s) (h ∘ x) (h ∘ w) := by cases r <;> rfl

private theorem Program.run_hom [Ring A] [Ring B] (h : A →+* B) (s : R → A) (x : σ → A)
    (p : Program R σ n) : h ∘ p.run s x = p.run (h ∘ s) (h ∘ x) := by
  induction p with
  | nil => funext j; exact j.elim0
  | snoc p op a b ih =>
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [Function.comp_apply, Program.run, Fin.lastCases_last]
      cases op <;> simp [BinOp.apply, Ref.read_hom, ih]
    · simpa [Program.run, Function.comp_def] using congrFun ih i

theorem Circuit.eval_hom [Ring A] [Ring B] (c : Circuit R σ n) (h : A →+* B)
    (s : R → A) (x : σ → A) : h (c.eval s x) = c.eval (h ∘ s) (h ∘ x) := by
  simp only [Circuit.eval, Ref.read_hom, Program.run_hom]

/-- Scalar specialization preserves every binary gate of the circuit. -/
theorem Circuit.map_polynomial [CommRing R] [CommRing S] (c : Circuit R σ n) (f : R →+* S) :
    (c.mapConstants f).polynomial = MvPolynomial.map f c.polynomial := by
  rw [Circuit.mapConstants, Circuit.polynomial, Circuit.eval_subst, Circuit.polynomial,
    Circuit.eval_hom]
  congr 1 <;> funext i <;> simp

/-- The coefficient-preserving polynomial semiring homomorphism substituting each source
variable by its prescribed target variable or scalar. -/
noncomputable def Projection.hom [CommSemiring R] (φ : Projection R σ τ) :
    MvPolynomial σ R →+* MvPolynomial τ R :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i => (φ i).elim MvPolynomial.X MvPolynomial.C)

/-- Projecting a formal polynomial computed with `n` gates gives an `n`-gate circuit. -/
theorem Circuit.project_polynomial [CommRing R] (c : Circuit R σ n) (φ : Projection R σ τ) :
    (c.subst φ id).polynomial = φ.hom c.polynomial := by
  rw [Circuit.polynomial, Circuit.eval_subst, Circuit.polynomial, Circuit.eval_hom]
  congr 1 <;> funext i <;> simp [Projection.hom]

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0009x0
section


-- SOURCE OAI.Computability.VPVNP.RAMSortPulse
section
/-!
# Boolean bitonic sequences

A cyclic block of consecutive ones describes the thresholded input to a
bitonic merge. Comparing opposite positions splits the block into two
shorter blocks, independently of its starting position.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

/-- A periodic sequence whose first `ones` positions after shifting are true. -/
def pulse (width shift ones i : ℕ) : Bool := decide ((i + shift) % width < ones)

private theorem opposite_residues (x : ℕ) {n : ℕ} (hn : 0 < n) :
    (x % (2 * n) = x % n ∧ (x + n) % (2 * n) = x % n + n) ∨
    (x % (2 * n) = x % n + n ∧ (x + n) % (2 * n) = x % n) := by
  let r := x % (2 * n)
  have hr : r < 2 * n := Nat.mod_lt _ (by omega)
  have hsmall : r % n = x % n := Nat.mod_mod_of_dvd _ ⟨2, Nat.mul_comm ..⟩
  have hopp : (r + n) % (2 * n) = (x + n) % (2 * n) := Nat.mod_add_mod ..
  change (r = _ ∧ _) ∨ (r = _ ∧ _)
  rw [← hsmall, ← hopp]
  by_cases h : r < n
  · left
    rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (show r + n < 2 * n by omega)]
    exact ⟨rfl, rfl⟩
  · right
    have h₁ : r % n = r - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have h₂ : (r + n) % (2 * n) = r - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [h₁, h₂]
    omega

/-- The smaller Boolean output at each opposite pair is a pulse with the
excess over half the original width. -/
theorem pulse_and {n : ℕ} (hn : 0 < n) (shift ones i : ℕ) :
    (pulse (2 * n) shift ones i && pulse (2 * n) shift ones (i + n)) =
      pulse n shift (ones - n) i := by
  simp only [pulse, ← Bool.decide_and, decide_eq_decide]
  rw [show i + n + shift = i + shift + n by omega]
  rcases opposite_residues (i + shift) hn with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    rw [h₁, h₂] <;> omega

/-- The larger Boolean output at each opposite pair is a pulse capped at
half the original width. -/
theorem pulse_or {n : ℕ} (hn : 0 < n) (shift ones i : ℕ) :
    (pulse (2 * n) shift ones i || pulse (2 * n) shift ones (i + n)) =
      pulse n shift (min ones n) i := by
  simp only [pulse, ← Bool.decide_or, decide_eq_decide]
  rw [show i + n + shift = i + shift + n by omega]
  have hlt := Nat.mod_lt (i + shift) hn
  rcases opposite_residues (i + shift) hn with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    rw [h₁, h₂] <;> omega

/-- A rising segment at cut `a` followed by a falling segment at cut `b`
forms one cyclic pulse of length `n - a + b`. -/
theorem pulse_of_segments {n a b i : ℕ} (ha : a ≤ n) (hb : b ≤ n) (hi : i < 2 * n) :
    pulse (2 * n) (2 * n - a) (n - a + b) i =
      if i < n then decide (a ≤ i) else decide (i - n < b) := by
  unfold pulse
  by_cases h : i < a
  · rw [ite_eq_left (show i < n by omega), Nat.mod_eq_of_lt (by omega), decide_eq_decide]
    omega
  · have hm : (i + (2 * n - a)) % (2 * n) = i - a := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hm]
    split <;> rw [decide_eq_decide] <;> omega

end RAMSort

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMClock
section
/-!
# The word-step exponent for parsimonious RAM transcripts

The site loop can charge a linear scan of the private-write log at each
instruction. The sorting term pays for every offset at every comparator
layer. Since the word width and the stage counts are polylogarithmic, their
constants and powers fit the slack in the exponent of Lemma 10.1.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

open Filter

/-- A fixed polynomial in the logarithm fits within the input length,
with a threshold independent of every private computation or message. -/
theorem eventually_polylog_le (A k : ℕ) : ∀ᶠ n : ℕ in atTop, A * (n.log2 + 1)^k ≤ n := by
  have hk := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k
    (r := 2) (by norm_num)).def (c := ((A+1 : ℕ) : ℝ)⁻¹ / 2^k) (by positivity)
  obtain ⟨L, hL⟩ := eventually_atTop.mp hk
  filter_upwards [eventually_ge_atTop (2^(max L 1))] with n hn
  have hn0 : 0 < n := (Nat.two_pow_pos _).trans_le hn
  have hlarge : max L 1 ≤ n.log2 := (Nat.le_log2 hn0.ne').mpr hn
  have hpos : 1 ≤ n.log2 := (le_max_right _ _).trans hlarge
  have hh := hL n.log2 ((le_max_left ..).trans hlarge)
  simp only [Real.norm_eq_abs, abs_pow, abs_of_nonneg (show 0 ≤ (n.log2 : ℝ) by positivity), abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))] at hh
  have hreal : ((A+1 : ℕ) : ℝ) * 2^k * (n.log2 : ℝ)^k ≤ (2:ℝ)^n.log2 := by
    have hp : 0 < ((A+1 : ℕ) : ℝ) := by positivity
    have htwo : 0 < (2:ℝ)^k := by positivity
    calc
      _ ≤ ((A+1 : ℕ) : ℝ) * 2^k * (((A+1 : ℕ) : ℝ)⁻¹ / 2^k * (2:ℝ)^n.log2) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = (2:ℝ)^n.log2 := by field_simp
  have hnat : (A+1) * 2^k * n.log2^k ≤ 2^n.log2 := by exact_mod_cast hreal
  calc
    A * (n.log2 + 1)^k ≤ (A+1) * (2*n.log2)^k := by gcongr <;> omega
    _ = (A+1) * 2^k * n.log2^k := by rw [mul_pow, Nat.mul_assoc]
    _ ≤ 2^n.log2 := hnat
    _ ≤ n := (Nat.le_log2 hn0.ne').mp le_rfl

/-- The logarithmic number of address bits and the prescribed quartic word
width simultaneously fit the bounds used below. `r ≤ B(log₂ n+1)` includes
the rounded address format of the live and virtual RAMs. -/
theorem eventually_word_stage_le (B D : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ r t : ℕ,
    r ≤ B * (n.log2 + 1) → t ≤ D * (n.log2 + 1) →
    (r + 10)^4 ≤ n ∧ t ≤ n := by
  filter_upwards [eventually_polylog_le ((B+10)^4) 4, eventually_polylog_le D 1] with n hw ht
  intro r t hr hts
  constructor
  · have h : r+10 ≤ (B+10)*(n.log2+1) := by
      rw [Nat.add_mul]; omega
    exact (Nat.pow_le_pow_left h 4).trans (by simpa [mul_pow] using hw)
  · simpa using hts.trans (by simpa using ht)

/-- An upper envelope in primitive word steps. Here `stages` is the number
of bitonic phases, `H` the bucket capacity, and `k` a fixed program constant.
Each of the `4H` slots is visited at each sorting layer. -/
def transcriptWorkBound (k w H stages fuel : ℕ) : ℕ :=
  2048 * (w + 1) + 2048 * (H + 1) * (fuel + 1) * (fuel + 1) * (w + k + 2) +
    (stages + 1).choose 2 * (4 * H * (1024 * (w + 1)) + 9)

set_option maxRecDepth 8192 in
/-- The envelope with private fuel `n^u` is within the paper's site clock.
The threshold on the fixed program constant and the polylogarithmic
parameters can be taken before choosing the messages. -/
theorem transcriptWorkBound_le_clock {n u k w H stages : ℕ} (hn : 2048 ≤ n)
    (hk : k+2 ≤ n) (hw : w ≤ n) (hH : H ≤ 2*n) (hstage : stages+1 ≤ n) :
    transcriptWorkBound k w H stages (n^u) ≤ n^(10*u+30) := by
  have hn2 : 2 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hs : 2*n ≤ n^2 := by rw [pow_two]; exact Nat.mul_le_mul_right n hn2
  have hw' : w+1 ≤ n^2 := (by omega : w+1 ≤ 2*n).trans hs
  have hk' : w+k+2 ≤ n^2 := (by omega : w+k+2 ≤ 2*n).trans hs
  have hH' : H+1 ≤ n^2 := by
    rw [pow_two]
    exact (by omega : H+1 ≤ 3*n).trans (Nat.mul_le_mul_right n (by omega))
  have hf : n^u + 1 ≤ n^(u+1) := by
    rw [pow_succ]
    have h := Nat.pow_pos (by omega : 0 < n) (n := u)
    exact (by omega : n^u+1 ≤ n^u*2).trans (Nat.mul_le_mul_left _ hn2)
  have hb : 4*H ≤ n^2 := by
    rw [pow_two]
    exact (by omega : 4*H ≤ 8*n).trans (Nat.mul_le_mul_right n (by omega))
  have hc : (stages+1).choose 2 ≤ n^2 := by
    rw [Nat.choose_two_right, pow_two]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul hstage (by omega))
  have a : 2048*(w+1) ≤ n^3 := by
    calc _ ≤ n*n^2 := Nat.mul_le_mul hn hw'
         _ = _ := by ring
  have b : 2048*(H+1)*(n^u+1)*(n^u+1)*(w+k+2) ≤ n^(2*u+7) := by
    calc _ ≤ n*n^2*n^(u+1)*n^(u+1)*n^2 := by gcongr
         _ = _ := by rw [show 2*u+7 = 1+2+(u+1)+(u+1)+2 by omega]; simp only [pow_add, pow_one]
  have c : 4*H*(1024*(w+1)) ≤ n^5 := by
    calc _ ≤ n^2*(n*n^2) := by gcongr; omega
         _ = _ := by ring
  have cc : (stages+1).choose 2 * (4*H*(1024*(w+1))+9) ≤ n^8 := by
    calc _ ≤ n^2 * n^6 := by
           apply Nat.mul_le_mul hc
           rw [show n^6=n^5*n by ring]
           have hp : 9 ≤ n^5 := (by omega : 9 ≤ n).trans (Nat.le_self_pow (by decide) n)
           exact (by omega : 4*H*(1024*(w+1))+9 ≤ n^5*2).trans (Nat.mul_le_mul_left _ hn2)
         _ = _ := by ring
  have ha := a.trans (Nat.pow_le_pow_right hn1 (show 3 ≤ 2*u+8 by omega))
  have hbb := b.trans (Nat.pow_le_pow_right hn1 (show 2*u+7 ≤ 2*u+8 by omega))
  have hcc := cc.trans (Nat.pow_le_pow_right hn1 (show 8 ≤ 2*u+8 by omega))
  calc
    transcriptWorkBound k w H stages (n^u) ≤ n^(2*u+8)*3 := by unfold transcriptWorkBound; omega
    _ ≤ n^(2*u+8)*n := Nat.mul_le_mul_left _ (by omega)
    _ = n^(2*u+9) := (pow_succ n (2*u+8)).symm
    _ ≤ n^(10*u+30) := Nat.pow_le_pow_right hn1 (by omega)

/-- With `S=2^d`, `H=2^e`, a logarithmic site identifier and
`H ≤ 2n`, the site-clock estimate holds eventually and uniformly over all
permitted choices of the parameters. -/
theorem eventually_transcriptWorkBound_le_clock (B D k u : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r d e : ℕ, r ≤ B * (n.log2 + 1) → d ≤ D * (n.log2 + 1) →
      2^e ≤ 2*n →
      transcriptWorkBound k ((r+10)^4) (2^e) (2+e+d) (n^u) ≤ n^(10*u+30) := by
  filter_upwards [eventually_ge_atTop 2048, eventually_ge_atTop (k+2),
    eventually_word_stage_le B (D+4)] with n hn hk hparams
  intro r d e hr hd hH
  have hn0 : n ≠ 0 := by omega
  have he := (Nat.le_log2 (by omega : 2*n ≠ 0)).mpr hH
  rw [Nat.log2_two_mul hn0] at he
  have ht : 2+e+d+1 ≤ (D+4)*(n.log2+1) := by rw [Nat.add_mul]; omega
  obtain ⟨hw, hstage⟩ := hparams r _ hr ht
  exact transcriptWorkBound_le_clock hn hk hw hH hstage

end BurstRAM

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeCeilLogCost
section
/-!
# Cost of computing the ceiling binary logarithm on a unary tape

Each round pairs the remaining marks, keeps a mark for an unpaired last one,
outputs `B` marks, and transfers the shortened tally for the next round.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.CeilLog

theorem clog_step {n : ℕ} (hn : 2 ≤ n) :
    Nat.clog 2 n = Nat.clog 2 ((n + 1) / 2) + 1 := by
  simpa using Nat.clog_of_two_le (by decide : 1 < 2) hn

/-- Count the unary scan, pair emission, fixed output and return transfer. -/
def roundCost (B n : ℕ) : ℕ := n + 3 * ((n + 1) / 2) + B + 3

/-- The stopping tests take one instruction on an empty tally and two on a singleton. -/
def cost (B n : ℕ) : ℕ :=
  if _h : 2 ≤ n then roundCost B n + cost B ((n + 1) / 2) else n + 1
termination_by n
decreasing_by omega

@[simp] theorem cost_zero (B : ℕ) : cost B 0 = 1 := by rw [cost, dite_eq_right (by decide)]

@[simp] theorem cost_one (B : ℕ) : cost B 1 = 2 := by rw [cost, dite_eq_right (by decide)]

theorem cost_step (B : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    cost B n = roundCost B n + cost B ((n + 1) / 2) := by
  rw [cost, dite_eq_left hn]

/-- For fixed output width the total instruction count is linear in the initial tally. -/
theorem cost_le (B n : ℕ) : cost B n ≤ (B + 32) * (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : 2 ≤ n
    · have hhalf : (n + 1) / 2 < n := by omega
      have hB : B * ((n + 1) / 2 + 1) + B ≤ B * (n + 1) := by
        rw [← Nat.mul_succ]
        exact Nat.mul_le_mul_left B (by omega)
      rw [cost_step B hn]
      calc
        _ ≤ roundCost B n + (B + 32) * ((n + 1) / 2 + 1) :=
          Nat.add_le_add_left (ih _ hhalf) _
        _ ≤ (B + 32) * (n + 1) := by simp only [roundCost, Nat.add_mul]; omega
    · rw [cost, dite_eq_right hn]
      exact Nat.le_mul_of_pos_left _ (by omega)

end RAMTape.CeilLog

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.CompressionParameters
section
/-!
# Rounded compression and bucket exponents

Section 9.1 of *VP and VNP differ over every field* chooses the number of
compressor blocks and the sizes of the live and virtual transcript buckets
by rounding multiples of the binary logarithm of the input length.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

/-- Number of compressor blocks used in §12. -/
noncomputable def blockCount (θ : ℝ) (n : ℕ) : ℕ := ⌊θ * Real.logb 2 n⌋₊

/-- Binary exponent of a transcript bucket. -/
noncomputable def bucketExponent (x : ℝ) (n : ℕ) : ℕ := ⌈x * Real.logb 2 n⌉₊

/-- The live group uses buckets of size `K`. -/
noncomputable def liveBucket (δ : ℝ) (n : ℕ) : ℕ := 2 ^ bucketExponent (1 - δ) n

/-- The virtual network uses buckets of size `K′`. -/
noncomputable def virtualBucket (n : ℕ) : ℕ := 2 ^ bucketExponent (1 / 4) n

/-- Comparing a rounded-down rational exponent requires only an integer power comparison. -/
theorem le_blockCount_ratio_iff {a b n k : ℕ} (hb : 0 < b) (hn : 1 ≤ n) :
    k ≤ blockCount ((a : ℝ) / b) n ↔ 2 ^ (k * b) ≤ n ^ a := by
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) ^ a := pow_pos (zero_lt_one.trans_le hn') _
  have hlog := Real.logb_nonneg (by norm_num : 1 < (2 : ℝ)) hn'
  rw [blockCount, Nat.le_floor_iff (mul_nonneg (by positivity) hlog), div_mul_eq_mul_div,
    le_div_iff₀ hb', ← Real.logb_pow, ← Nat.cast_mul,
    Real.le_logb_iff_rpow_le (by norm_num) hpos, Real.rpow_natCast]
  norm_cast

/-- Comparing a rounded-up rational exponent requires only an integer power comparison. -/
theorem bucketExponent_ratio_le_iff {a b n k : ℕ} (hb : 0 < b) (hn : 1 ≤ n) :
    bucketExponent ((a : ℝ) / b) n ≤ k ↔ n ^ a ≤ 2 ^ (k * b) := by
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) ^ a := pow_pos (zero_lt_one.trans_le hn') _
  rw [bucketExponent, Nat.ceil_le, div_mul_eq_mul_div, div_le_iff₀ hb',
    ← Real.logb_pow, ← Nat.cast_mul, Real.logb_le_iff_le_rpow (by norm_num) hpos,
    Real.rpow_natCast]
  norm_cast

/-- An executable integer formula for the number of compressor blocks. -/
theorem blockCount_ratio_eq {a b n : ℕ} (hb : 0 < b) (hn : 1 ≤ n) :
    blockCount ((a : ℝ) / b) n = Nat.log 2 (n ^ a) / b := by
  apply eq_of_forall_le_iff
  intro k
  rw [le_blockCount_ratio_iff hb hn, Nat.le_div_iff_mul_le hb,
    Nat.le_log_iff_pow_le Nat.one_lt_two (pow_ne_zero _ (by omega))]

/-- An executable integer formula for the binary exponent of a transcript bucket. -/
theorem bucketExponent_ratio_eq {a b n : ℕ} (hb : 0 < b) (hn : 1 ≤ n) :
    bucketExponent ((a : ℝ) / b) n = (Nat.clog 2 (n ^ a) + b - 1) / b := by
  apply eq_of_forall_ge_iff
  intro k
  rw [bucketExponent_ratio_le_iff hb hn, ← Nat.ceilDiv_eq_add_pred_div,
    ceilDiv_le_iff_le_mul hb, Nat.clog_le_iff_le_pow Nat.one_lt_two, Nat.mul_comm b k]

private theorem two_rpow_mul_logb (x : ℝ) {y : ℝ} (hy : 0 < y) :
    (2 : ℝ) ^ (x * Real.logb 2 y) = y ^ x := by
  rw [mul_comm, Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)),
    Real.rpow_logb (by norm_num) (by norm_num) hy]

/-- Rounding a nonnegative bucket exponent upwards costs at most a factor of two. -/
theorem bucketExponent_bounds {x : ℝ} {n : ℕ} (hx : 0 ≤ x) (hn : 1 ≤ n) :
    (n : ℝ) ^ x ≤ (2 : ℝ) ^ bucketExponent x n ∧
      (2 : ℝ) ^ bucketExponent x n ≤ 2 * (n : ℝ) ^ x := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := zero_lt_one.trans_le hn'
  have hnonneg := mul_nonneg hx (Real.logb_nonneg (by norm_num : 1 < (2 : ℝ)) hn')
  rw [← two_rpow_mul_logb x hnpos, bucketExponent, ← Real.rpow_natCast]
  constructor
  · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
  · calc
      _ ≤ (2 : ℝ) ^ (x * Real.logb 2 n + 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.ceil_lt_add_one hnonneg).le
      _ = _ := by rw [Real.rpow_add_one (by norm_num), mul_comm]

theorem liveBucket_bounds {δ : ℝ} {n : ℕ} (hδ : δ ≤ 1) (hn : 1 ≤ n) :
    (n : ℝ) ^ (1 - δ) ≤ (liveBucket δ n : ℝ) ∧
      (liveBucket δ n : ℝ) ≤ 2 * (n : ℝ) ^ (1 - δ) := by
  simpa [liveBucket] using bucketExponent_bounds (sub_nonneg.mpr hδ) hn

theorem virtualBucket_bounds {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (1 / 4 : ℝ) ≤ (virtualBucket n : ℝ) ∧
      (virtualBucket n : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 4 : ℝ) := by
  simpa [virtualBucket] using bucketExponent_bounds (by norm_num : 0 ≤ (1 / 4 : ℝ)) hn

/-- Rounding the number of blocks down costs at most a factor of two in
the compression estimate. -/
theorem inv_two_pow_blockCount (θ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    1 / (2 : ℝ) ^ blockCount θ n ≤ 2 * (n : ℝ) ^ (-θ) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hfloor := (Nat.lt_floor_add_one (θ * Real.logb 2 n)).le
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2 : ℝ)) hfloor
  rw [two_rpow_mul_logb θ hn', Real.rpow_add_one (by norm_num), Real.rpow_natCast] at h
  rw [Real.rpow_neg hn'.le, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity)
    (Real.rpow_pos_of_pos hn' θ), one_mul, mul_comm]
  exact h

/-- The growth of histories through all blocks fits the power slack fixed in §9.1. -/
theorem history_pow_blockCount_le {C₂ θ : ℝ} {n : ℕ} (hC : 1 ≤ C₂) (hθ : 0 ≤ θ)
    (hn : 1 ≤ n) (hexp : θ * Real.logb 2 C₂ ≤ 1 / 100) :
    C₂ ^ blockCount θ n ≤ (n : ℝ) ^ (1 / 100 : ℝ) := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos := zero_lt_one.trans_le hn'
  have hnonneg := mul_nonneg hθ (Real.logb_nonneg (by norm_num : 1 < (2 : ℝ)) hn')
  rw [blockCount, ← Real.rpow_natCast]
  calc
    _ ≤ C₂ ^ (θ * Real.logb 2 n) := Real.rpow_le_rpow_of_exponent_le hC (Nat.floor_le hnonneg)
    _ = (2 : ℝ) ^ (Real.logb 2 C₂ * (θ * Real.logb 2 n)) := by
      rw [Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)),
        Real.rpow_logb (by norm_num) (by norm_num) (zero_lt_one.trans_le hC)]
    _ = (n : ℝ) ^ (θ * Real.logb 2 C₂) := by
      rw [mul_left_comm, ← mul_assoc, two_rpow_mul_logb _ hnpos]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn' hexp

/-- The rational exponents of §9.1 can be chosen for every fixed per-block
growth constant from Theorem 7.1. -/
theorem exists_compression_exponents (C₂ : ℝ) (hC : 1 ≤ C₂) :
    ∃ θ δ : ℚ, 0 < θ ∧ θ < 1 / 100 ∧ 0 < δ ∧ δ < θ / 10 ∧
      (θ : ℝ) * Real.logb 2 C₂ ≤ 1 / 100 := by
  have hlog := Real.logb_nonneg (b := 2) (by norm_num) hC
  have hpos : 0 < 1 + Real.logb 2 C₂ := by linarith
  have hb : 0 < min (1 / 100 : ℝ) ((1 / 100) / (1 + Real.logb 2 C₂)) :=
    lt_min (by norm_num) (div_pos (by norm_num) hpos)
  obtain ⟨θ, hθ, hθb⟩ := exists_rat_btwn hb
  obtain ⟨hsmall, hbudget⟩ := lt_min_iff.mp hθb
  have hθq : 0 < θ := Rat.cast_pos.mp hθ
  refine ⟨θ, θ / 20, hθq, ?_, div_pos hθq (by norm_num), ?_, ?_⟩
  · apply (Rat.cast_lt (K := ℝ)).mp
    simpa using hsmall
  · linarith
  · have hprod := (lt_div_iff₀ hpos).mp hbudget
    linarith

/-- The same fixed pair of rationals gives the required history bound at
every positive input length. -/
theorem exists_compression_budgets (C₂ : ℝ) (hC : 1 ≤ C₂) :
    ∃ θ δ : ℚ, 0 < θ ∧ θ < 1 / 100 ∧ 0 < δ ∧ δ < θ / 10 ∧
      ∀ n : ℕ, 1 ≤ n → C₂ ^ blockCount (θ : ℝ) n ≤ (n : ℝ) ^ (1 / 100 : ℝ) := by
  obtain ⟨θ, δ, hθ, hθ', hδ, hδ', hlog⟩ := exists_compression_exponents C₂ hC
  exact ⟨θ, δ, hθ, hθ', hδ, hδ', fun _ hn =>
    history_pow_blockCount_le hC (Rat.cast_nonneg.mpr hθ.le) hn hlog⟩

/-- Every positive choice of the block exponent yields arbitrarily many blocks
at sufficiently large input lengths. -/
theorem tendsto_blockCount {θ : ℝ} (hθ : 0 < θ) :
    Filter.Tendsto (blockCount θ) Filter.atTop Filter.atTop :=
  tendsto_nat_floor_atTop.comp (Filter.Tendsto.const_mul_atTop hθ
    ((Real.tendsto_logb_atTop (by norm_num : 1 < (2 : ℝ))).comp tendsto_natCast_atTop_atTop))

/-- An address multiplier at least the rounded lane demand per binary
logarithm supplies all lane bits required by the compressor blocks. -/
theorem laneBits_le_addressWidth {θ : ℝ} {b₀ B n : ℕ} (hθ : 0 ≤ θ) (hn : 1 ≤ n)
    (hB : ⌈(b₀ : ℝ) * θ⌉₊ ≤ B) :
    b₀ * blockCount θ n ≤ B * Nat.clog 2 n := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog := Real.logb_nonneg (by norm_num : 1 < (2 : ℝ)) hn'
  have hB' : (b₀ : ℝ) * θ ≤ B := (Nat.le_ceil _).trans (by exact_mod_cast hB)
  have hclog : Real.logb 2 n ≤ (Nat.clog 2 n : ℝ) := by
    rw [← Real.natCeil_logb_natCast 2 n]
    exact Nat.le_ceil _
  have hfloor : (blockCount θ n : ℝ) ≤ θ * Real.logb 2 n := Nat.floor_le (mul_nonneg hθ hlog)
  have h : (b₀ : ℝ) * (blockCount θ n : ℝ) ≤ (B : ℝ) * (Nat.clog 2 n : ℝ) := calc
    _ ≤ (b₀ : ℝ) * (θ * Real.logb 2 n) := mul_le_mul_of_nonneg_left hfloor (Nat.cast_nonneg _)
    _ = ((b₀ : ℝ) * θ) * Real.logb 2 n := (mul_assoc ..).symm
    _ ≤ _ := mul_le_mul hB' hclog hlog (Nat.cast_nonneg _)
  exact_mod_cast h

/-- Choosing the multiplier of the address width at least five ensures the
processor count dominates the fifth power used in the counter budget. -/
theorem pow_five_le_processorCount (n : ℕ) {B : ℕ} (hB : 5 ≤ B) :
    n ^ 5 ≤ 2 ^ (B * Nat.clog 2 n) := by
  calc
    n ^ 5 ≤ (2 ^ Nat.clog 2 n) ^ 5 := Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two n) _
    _ = 2 ^ (5 * Nat.clog 2 n) := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hB)

end Compression

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.Compression
section
/-!
# Iterating the wire energy estimate

Equation (7.4) of *VP and VNP differ over every field* follows from the
energy estimate for one block and the geometric decrease in the number of
positions. The bound below gives the constant multiplying the initial
position count explicitly.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

open scoped BigOperators

/-- With positive wire masses of total one, the energy controls total width. -/
theorem widthSum_le_sqrtEnergy {Wire : Type*} [Fintype Wire]
    (width mass : Wire → ℝ) (hpos : ∀ e, 0 < mass e) (htotal : ∑ e, mass e = 1) :
    ∑ e, width e ≤ Real.sqrt (∑ e, width e ^ 2 / mass e) := by
  apply Real.le_sqrt_of_sq_le
  have h := Finset.sq_sum_div_le_sum_sq_div Finset.univ width (fun i _ => hpos i)
  simpa only [htotal, div_one] using h

/-- Multiplication by `4^i` makes the one-block estimates telescope. The term
from block `i` then has ratio `4/κ²` to the corresponding term from block
`i-1`. Only the estimates before the specified horizon are needed. -/
theorem scaledEnergy_le (L : ℕ → ℝ) (P c κ : ℝ) (T : ℕ)
    (hstep : ∀ i < T, L (i + 1) ≤ L i / 4 + c * (P / κ ^ i) ^ 2) :
    4 ^ T * L T ≤ L 0 + 4 * c * P ^ 2 * ∑ i ∈ Finset.range T, (4 / κ ^ 2) ^ i := by
  induction T with
  | zero => simp
  | succ t ih =>
    have hprev := ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    have hblock := mul_le_mul_of_nonneg_left (hstep t (Nat.lt_succ_self _))
      (by positivity : 0 ≤ (4 : ℝ) ^ (t + 1))
    have hpow : (κ ^ t) ^ 2 = (κ ^ 2) ^ t := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    rw [Finset.sum_range_succ, mul_add, ← add_assoc]
    refine hblock.trans (le_trans ?_ (add_le_add_left hprev _))
    rw [pow_succ, div_pow, div_pow, hpow]
    exact le_of_eq (by ring)

/-- Equation (7.4), with an error coefficient independent of the number
of blocks. Here `P / κ^i` is the position count at the start of block `i`. -/
theorem sqrtEnergy_le (L : ℕ → ℝ) {P c κ : ℝ} (T : ℕ)
    (hP : 0 ≤ P) (hc : 0 ≤ c) (hκ : 2 < κ) (hinit : 0 ≤ L 0)
    (hstep : ∀ i < T, L (i + 1) ≤ L i / 4 + c * (P / κ ^ i) ^ 2) :
    Real.sqrt (L T) ≤ (Real.sqrt (L 0) + P * Real.sqrt (4 * c / (1 - 4 / κ ^ 2))) / 2 ^ T := by
  let r := 4 / κ ^ 2
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr' : r < 1 := by
    apply (div_lt_iff₀ (by nlinarith : 0 < κ ^ 2)).mpr
    nlinarith [sq_nonneg (κ - 2)]
  have hsum : ∑ i ∈ Finset.range T, r ^ i ≤ 1 / (1 - r) := by
    simpa using (geom_sum_Ico_le_of_lt_one (m := 0) (n := T) hr hr')
  have hscaled := scaledEnergy_le L P c κ T hstep
  have hbound : 4 ^ T * L T ≤ L 0 + P ^ 2 * (4 * c / (1 - r)) := by
    calc
      _ ≤ L 0 + 4 * c * P ^ 2 * ∑ i ∈ Finset.range T, r ^ i := hscaled
      _ ≤ L 0 + 4 * c * P ^ 2 * (1 / (1 - r)) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hsum (by positivity)) _
      _ = _ := by ring
  have hs : 0 ≤ 4 * c / (1 - r) := div_nonneg (by positivity) (sub_nonneg.mpr hr'.le)
  change Real.sqrt (L T) ≤ (Real.sqrt (L 0) + P * Real.sqrt (4 * c / (1 - r))) / 2 ^ T
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [div_pow, ← pow_mul, Nat.mul_comm T 2, pow_mul]
  norm_num
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm]
  calc
    _ ≤ L 0 + P ^ 2 * (4 * c / (1 - r)) := hbound
    _ ≤ _ := by
      rw [add_sq, mul_pow, Real.sq_sqrt hinit, Real.sq_sqrt hs]
      linarith [mul_nonneg (Real.sqrt_nonneg (L 0))
        (mul_nonneg hP (Real.sqrt_nonneg (4 * c / (1 - r))))]

end Compression

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.CompressionBudget
section
/-!
# Communication budgets for a compressed pair of groups

Sections 12 and 13 of *VP and VNP differ over every field* compare the
compressed bit count and the number of external accesses with the budget
of a live group. All bounds below are uniform in the choice of compression
terms, with thresholds depending only on the fixed constants.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

open Filter Asymptotics

/-- Every fixed power of the binary logarithm is eventually absorbed by any
positive gap between two real power exponents, with any prescribed coefficient. -/
theorem eventually_absorb_polylog (A : ℝ) (k : ℕ) {a b ε : ℝ} (hab : a < b) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, A * (n : ℝ) ^ a * (n.log2 + 1 : ℝ) ^ k ≤ ε * (n : ℝ) ^ b := by
  let D := ⌈(b - a)⁻¹⌉₊ + 1
  let M := ⌈A / ε⌉₊
  have hD : 0 < (D : ℝ) := by dsimp [D]; positivity
  have hgap : (D : ℝ)⁻¹ ≤ b - a := by
    have hceil := Nat.le_ceil ((b - a)⁻¹)
    have hle : (b - a)⁻¹ ≤ (D : ℝ) := by dsimp [D]; push_cast; linarith
    simpa only [inv_inv] using (inv_le_inv₀ hD (inv_pos.mpr (sub_pos.mpr hab))).mpr hle
  filter_upwards [BurstRAM.eventually_polylog_le (M ^ D) (k * D), eventually_ge_atTop 1] with n hn hn1
  have hbase : 1 ≤ (n : ℝ) := by exact_mod_cast hn1
  have hnpos : 0 < (n : ℝ) := by linarith
  have hpoly : ((M : ℝ) * (n.log2 + 1 : ℝ) ^ k) ^ D ≤ n := by
    rw [mul_pow, ← pow_mul]
    exact_mod_cast hn
  have hsmall : (M : ℝ) * (n.log2 + 1 : ℝ) ^ k ≤ (n : ℝ) ^ (b - a) := by
    apply le_trans _ (Real.rpow_le_rpow_of_exponent_le hbase hgap)
    apply (Real.le_rpow_inv_iff_of_pos (by positivity) hnpos.le hD).mpr
    simpa only [Real.rpow_natCast] using hpoly
  have hA : A ≤ ε * M := by
    have hm := Nat.le_ceil (A / ε)
    rwa [div_le_iff₀ hε, mul_comm] at hm
  calc
    _ ≤ (ε * M) * (n : ℝ) ^ a * (n.log2 + 1 : ℝ) ^ k := by gcongr
    _ = ε * (n : ℝ) ^ a * ((M : ℝ) * (n.log2 + 1 : ℝ) ^ k) := by ring
    _ ≤ ε * (n : ℝ) ^ a * (n : ℝ) ^ (b - a) := by gcongr
    _ = ε * (n : ℝ) ^ b := by rw [mul_assoc, ← Real.rpow_add hnpos]; ring_nf

/-- The live address exponent can be fixed after the polynomial preparation
exponent. The multiplicative constant and the polylogarithmic power may
still depend on the chosen address exponent. -/
theorem preparation_isLittleO_processors (A : ℕ → ℝ) (k : ℕ → ℕ) {e B : ℕ} (he : e < B) :
    (fun n : ℕ => A B * (n : ℝ) ^ e * (n.log2 + 1 : ℝ) ^ k B) =o[atTop]
      (fun n : ℕ => (2 : ℝ) ^ (B * Nat.clog 2 n)) := by
  apply IsLittleO.of_bound
  intro ε hε
  have hsmall := eventually_absorb_polylog |A B| (k B) (show (e : ℝ) < B by exact_mod_cast he) hε
  filter_upwards [hsmall] with n h
  have hn : (n : ℝ) ^ B ≤ (2 : ℝ) ^ (B * Nat.clog 2 n) := by
    rw [Nat.mul_comm, pow_mul]
    exact_mod_cast Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) n) B
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),
    abs_of_nonneg (by positivity : 0 ≤ (n.log2 + 1 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  exact (by simpa only [Real.rpow_natCast] using h : _ ≤ ε * (n : ℝ) ^ B).trans
    (mul_le_mul_of_nonneg_left hn hε.le)

/-- Equation (12.1) for every energy sequence satisfying the one-block recurrence.
`P` and `W` are the initial position count and width, and `R` is the live site count.
The eventual threshold is independent of these counts and the term choices. -/
theorem eventually_finalWidth_le {θ d c κ A B : ℝ} (hθ : 0 < θ) (hd : 0 ≤ d)
    (hc : 0 ≤ c) (hκ : 2 < κ) (hA : 0 ≤ A) (s t : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (R P W : ℕ) (L : ℕ → ℝ),
      (P : ℝ) ≤ A * R * (n : ℝ) ^ (3 / 4 : ℝ) * (n.log2 + 1 : ℝ) ^ s →
      (W : ℝ) ≤ B * (n : ℝ) ^ (1 / 4 : ℝ) * (n.log2 + 1 : ℝ) ^ t →
      0 ≤ L 0 → Real.sqrt (L 0) ≤ d * P * W →
      (∀ i < blockCount θ n, L (i + 1) ≤ L i / 4 + c * ((P : ℝ) / κ ^ i) ^ 2) →
      Real.sqrt (L (blockCount θ n)) ≤ (R : ℝ) * (n : ℝ) ^ (1 - θ / 2) := by
  let D := Real.sqrt (4 * c / (1 - 4 / κ ^ 2))
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hterm₁ := eventually_absorb_polylog (2 * d * A * B) (s + t)
    (show 1 - θ < 1 - θ / 2 by linarith) (show (0 : ℝ) < 1 / 2 by norm_num)
  have hterm₂ := eventually_absorb_polylog (2 * A * D) s
    (show 3 / 4 - θ < 1 - θ / 2 by linarith) (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [hterm₁, hterm₂, eventually_ge_atTop 1] with n h₁ h₂ hn
  intro R P W L hP hW hinit hstart hstep
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
  calc
    _ ≤ (Real.sqrt (L 0) + P * D) / 2 ^ blockCount θ n :=
      sqrtEnergy_le L _ (by positivity) hc hκ hinit hstep
    _ ≤ (d * P * W + P * D) * (2 * (n : ℝ) ^ (-θ)) := by
      rw [div_eq_mul_one_div]; gcongr; exact inv_two_pow_blockCount θ hn
    _ ≤ (d * (A * R * (n : ℝ) ^ (3 / 4 : ℝ) * (n.log2 + 1 : ℝ) ^ s) *
          (B * (n : ℝ) ^ (1 / 4 : ℝ) * (n.log2 + 1 : ℝ) ^ t) +
          (A * R * (n : ℝ) ^ (3 / 4 : ℝ) * (n.log2 + 1 : ℝ) ^ s) * D) *
          (2 * (n : ℝ) ^ (-θ)) := by gcongr
    _ = (R : ℝ) * ((2 * d * A * B) * (n : ℝ) ^ (1 - θ) * (n.log2 + 1 : ℝ) ^ (s + t) +
          (2 * A * D) * (n : ℝ) ^ (3 / 4 - θ) * (n.log2 + 1 : ℝ) ^ s) := by
      rw [show (1 - θ) = (3 / 4 + 1 / 4) + (-θ) by ring, Real.rpow_add hnpos, Real.rpow_add hnpos,
        sub_eq_add_neg, Real.rpow_add hnpos, pow_add]
      ring
    _ ≤ (R : ℝ) * ((1/2) * (n : ℝ) ^ (1-θ/2) + (1/2) * (n : ℝ) ^ (1-θ/2)) := by gcongr
    _ = _ := by ring

/-- Proposition 13.1's external calls and probes use a vanishing fraction of
`R K`. The hypotheses separate the initial geometry, final bit count and the
per-path operation estimate from this asymptotic comparison. -/
theorem simulationCost_isLittleO {R P F work : ℕ → ℕ} {θ δ A C : ℝ} {s t : ℕ}
    (hθ : 0 < θ) (hθ' : θ < 1 / 100) (hδ : δ < θ / 10) (hC : 0 ≤ C)
    (hP : ∀ᶠ n in atTop, (P n : ℝ) ≤ A * R n * (n : ℝ) ^ (3 / 4 : ℝ) * (n.log2 + 1 : ℝ) ^ s)
    (hF : ∀ᶠ n in atTop, (F n : ℝ) ≤ R n * (n : ℝ) ^ (1 - θ / 2))
    (hwork : ∀ᶠ n in atTop, (work n : ℝ) ≤ C *
      (P n * (n : ℝ) ^ (1 / 100 : ℝ) * (n.log2 + 1 : ℝ) ^ t + F n)) :
    (fun n => (work n : ℝ)) =o[atTop] (fun n => (R n : ℝ) * liveBucket δ n) := by
  apply IsLittleO.of_bound
  intro ε hε
  have hs := eventually_absorb_polylog (C * A) (s + t)
    (show 3 / 4 + 1 / 100 < 1 - δ by linarith) (half_pos hε)
  have hf := eventually_absorb_polylog C 0
    (show 1 - θ / 2 < 1 - δ by linarith) (half_pos hε)
  filter_upwards [hP, hF, hwork, hs, hf, eventually_ge_atTop 1] with n hpos hbits hcost hsmall hfinal hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
  simp only [pow_zero, mul_one] at hfinal
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  calc
    _ ≤ _ := hcost
    _ ≤ C * (A * R n * (n : ℝ) ^ (3 / 4 : ℝ) * (n.log2 + 1 : ℝ) ^ s *
          (n : ℝ) ^ (1 / 100 : ℝ) * (n.log2 + 1 : ℝ) ^ t + R n * (n : ℝ) ^ (1 - θ / 2)) := by gcongr
    _ = R n * ((C * A) * (n : ℝ) ^ (3 / 4 + 1 / 100 : ℝ) * (n.log2 + 1 : ℝ) ^ (s + t) +
          C * (n : ℝ) ^ (1 - θ / 2)) := by rw [Real.rpow_add hnpos, pow_add]; ring
    _ ≤ R n * ((ε / 2) * (n : ℝ) ^ (1 - δ) + (ε / 2) * (n : ℝ) ^ (1 - δ)) := by gcongr
    _ = ε * ((R n : ℝ) * (n : ℝ) ^ (1 - δ)) := by ring
    _ ≤ _ := by gcongr; exact (liveBucket_bounds (by linarith : δ ≤ 1) hn).1

/-- Combine the wire-energy and operation estimates for an entire family of paths.
The final bit count is the sum of the actual final arc widths. Only the per-block
recurrence, initial envelopes, and accounting inequality for the simulated path
are required as input. -/
theorem pairSimulation_budget {Wire : ℕ → Type*} [∀ n, Fintype (Wire n)]
    (width : ∀ n, Wire n → ℕ) (mass : ∀ n, Wire n → ℝ)
    (hmass : ∀ᶠ n in atTop, ∀ e, 0 < mass n e) (hnorm : ∀ᶠ n in atTop, ∑ e, mass n e = 1)
    {R P W work : ℕ → ℕ} {L : ℕ → ℕ → ℝ} {θ δ d c κ A B C : ℝ} {s t k : ℕ}
    (hθ : 0 < θ) (hθ' : θ < 1 / 100) (hδ : δ < θ / 10)
    (hd : 0 ≤ d) (hc : 0 ≤ c) (hκ : 2 < κ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hP : ∀ᶠ n in atTop, (P n : ℝ) ≤ A * R n * (n : ℝ) ^ (3/4 : ℝ) * (n.log2 + 1 : ℝ) ^ s)
    (hW : ∀ᶠ n in atTop, (W n : ℝ) ≤ B * (n : ℝ) ^ (1/4 : ℝ) * (n.log2 + 1 : ℝ) ^ t)
    (hinit : ∀ᶠ n in atTop, 0 ≤ L n 0 ∧ Real.sqrt (L n 0) ≤ d * P n * W n)
    (hstep : ∀ᶠ n in atTop, ∀ i < blockCount θ n,
      L n (i + 1) ≤ L n i / 4 + c * ((P n : ℝ) / κ ^ i) ^ 2)
    (hfinal : ∀ᶠ n in atTop, ∑ e, (width n e : ℝ) ^ 2 / mass n e ≤ L n (blockCount θ n))
    (hwork : ∀ᶠ n in atTop, (work n : ℝ) ≤ C *
      (P n * (n : ℝ) ^ (1 / 100 : ℝ) * (n.log2 + 1 : ℝ) ^ k + ↑(∑ e, width n e))) :
    (∀ᶠ n in atTop, (∑ e, (width n e : ℝ)) ≤ R n * (n : ℝ) ^ (1 - θ / 2)) ∧
    (fun n => (work n : ℝ)) =o[atTop] (fun n => (R n : ℝ) * liveBucket δ n) := by
  have hF : ∀ᶠ n in atTop, (∑ e, (width n e : ℝ)) ≤ R n * (n : ℝ) ^ (1 - θ / 2) := by
    filter_upwards [hP, hW, hinit, hstep, hfinal, hmass, hnorm,
      eventually_finalWidth_le (B := B) hθ hd hc hκ hA s t] with n hp hw hi hs hf hm hunit hbound
    exact (widthSum_le_sqrtEnergy (fun e => (width n e : ℝ)) (mass n) hm hunit).trans
      ((Real.sqrt_le_sqrt hf).trans (hbound (R n) (P n) (W n) (L n) hp hw hi.1 hi.2 hs))
  exact ⟨hF, simulationCost_isLittleO (F := fun n => ∑ e, width n e) hθ hθ' hδ hC hP
    (by simpa using hF) hwork⟩

/-- In a regular network with `P d` arcs of equal mass, bounding each width by `W`
bounds the initial square-root energy by `P d W`, also for an empty network. -/
theorem regularWire_sqrtEnergy_le {Wire : Type*} [Fintype Wire] (width : Wire → ℕ)
    {P d W : ℕ} (hcard : Fintype.card Wire = P * d) (hW : ∀ e, width e ≤ W) :
    Real.sqrt (∑ e, (width e : ℝ) ^ 2 / (1 / ((P : ℝ) * d))) ≤ (P : ℝ) * d * W := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ ∑ _e : Wire, (W : ℝ) ^ 2 / (1 / ((P : ℝ) * d)) :=
      Finset.sum_le_sum fun e _ => by gcongr; exact_mod_cast hW e
    _ = _ := by simp [hcard, div_eq_mul_inv]; ring

/-- Field lengths and local monomial degrees satisfy the section 12 exponents
whenever the block growth bound is `C₂^T (W+1)`, with any fixed multiplier. -/
theorem eventually_fieldGrowth_le {θ C₂ A B : ℝ} (hθ : 0 ≤ θ) (hC : 1 ≤ C₂)
    (hexp : θ * Real.logb 2 C₂ ≤ 1 / 100) (hA : 0 ≤ A) (t : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ W : ℕ,
      (W : ℝ) ≤ B * (n : ℝ) ^ (1 / 4 : ℝ) * (n.log2 + 1 : ℝ) ^ t →
      A * C₂ ^ blockCount θ n * (W + 1 : ℝ) ≤ (n : ℝ) ^ (3 / 10 : ℝ) ∧
      A * C₂ ^ blockCount θ n * (W + 1 : ℝ) ≤ (n : ℝ) ^ (2 / 5 : ℝ) := by
  have hmain := eventually_absorb_polylog (A * (B + 1)) t
    (show (1/100 + 1/4 : ℝ) < 3/10 by norm_num) zero_lt_one
  filter_upwards [hmain, eventually_ge_atTop 1] with n hmain hn
  intro W hW
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hg : 1 ≤ (n : ℝ) ^ (1 / 4 : ℝ) * (n.log2 + 1 : ℝ) ^ t :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hn1 (by norm_num))
      (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n.log2]))
  have hw : (W + 1 : ℝ) ≤ (B + 1) * (n : ℝ) ^ (1/4 : ℝ) * (n.log2 + 1 : ℝ) ^ t := by
    calc _ ≤ B * (n : ℝ) ^ (1/4 : ℝ) * (n.log2 + 1 : ℝ) ^ t +
              (n : ℝ) ^ (1/4 : ℝ) * (n.log2 + 1 : ℝ) ^ t := add_le_add hW hg
         _ = _ := by ring
  have hlen : A * C₂ ^ blockCount θ n * (W + 1 : ℝ) ≤ (n : ℝ) ^ (3/10 : ℝ) := calc
    _ ≤ A * (n : ℝ) ^ (1/100 : ℝ) * ((B + 1) * (n : ℝ) ^ (1/4 : ℝ) * (n.log2 + 1 : ℝ) ^ t) := by
      gcongr; exact history_pow_blockCount_le hC hθ hn hexp
    _ = A * (B + 1) * (n : ℝ) ^ (1/100 + 1/4 : ℝ) * (n.log2 + 1 : ℝ) ^ t := by
      rw [Real.rpow_add (zero_lt_one.trans_le hn1)]; ring
    _ ≤ _ := by simpa only [one_mul] using hmain
  exact ⟨hlen, hlen.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))⟩

/-- Fetching the incident bits and history descriptors at one final vertex fits
in a live bucket. The fixed number of counter updates may be included in `A`. -/
theorem eventually_burst_le {δ : ℝ} (hδ : δ ≤ 1 / 2) (A : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      A * ((n : ℝ) ^ (3/10 : ℝ) + (n : ℝ) ^ (1/100 : ℝ) * (n.log2 + 1 : ℝ) ^ k) ≤
        (n : ℝ) ^ (1/2 : ℝ) ∧ (n : ℝ) ^ (1/2 : ℝ) ≤ liveBucket δ n := by
  have h₁ := eventually_absorb_polylog A 0 (show (3/10 : ℝ) < 1/2 by norm_num)
    (show (0 : ℝ) < 1/2 by norm_num)
  have h₂ := eventually_absorb_polylog A k (show (1/100 : ℝ) < 1/2 by norm_num)
    (show (0 : ℝ) < 1/2 by norm_num)
  filter_upwards [h₁, h₂, eventually_ge_atTop 1] with n ha hb hn
  simp only [pow_zero, mul_one] at ha
  constructor
  · linarith only [ha, hb]
  · exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)).trans
      (liveBucket_bounds (by linarith) hn).1

/-- With `R ≥ n^5` the total increment from at most `P n^0.01` map occurrences
of degree at most `n^0.4` fits strictly below `R²`, the limit of a `2r`-bit counter. -/
theorem eventually_counter_lt (A : ℝ) (s : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ R P : ℕ, n ^ 5 ≤ R →
      (P : ℝ) ≤ A * R * (n : ℝ) ^ (3/4 : ℝ) * (n.log2 + 1 : ℝ) ^ s →
      (P : ℝ) * (n : ℝ) ^ (1/100 : ℝ) * (n : ℝ) ^ (2/5 : ℝ) < (R : ℝ) ^ 2 := by
  have hsmall := eventually_absorb_polylog A s
    (show (3/4 + 1/100 + 2/5 : ℝ) < 4 by norm_num) zero_lt_one
  filter_upwards [hsmall, eventually_ge_atTop 2] with n hsmall hn
  intro R P hR hP
  have hn1 : 1 < (n : ℝ) := by exact_mod_cast hn
  have hR' : (n : ℝ)^5 ≤ R := by exact_mod_cast hR
  have hnpos : 0 < (n : ℝ) := zero_lt_one.trans hn1
  have hpos : 0 < (R : ℝ) := (pow_pos hnpos 5).trans_le hR'
  calc
    _ ≤ (A * R * (n : ℝ) ^ (3/4 : ℝ) * (n.log2 + 1 : ℝ) ^ s) *
        (n : ℝ) ^ (1/100 : ℝ) * (n : ℝ) ^ (2/5 : ℝ) := by gcongr
    _ = (R : ℝ) * (A * (n : ℝ) ^ (3/4 + 1/100 + 2/5 : ℝ) * (n.log2 + 1 : ℝ) ^ s) := by
      rw [Real.rpow_add hnpos, Real.rpow_add hnpos]; ring
    _ ≤ (R : ℝ) * (n : ℝ) ^ (4 : ℕ) := by gcongr; simpa using hsmall
    _ < (R : ℝ) * (n : ℝ) ^ (5 : ℕ) :=
      mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hn1 (by decide)) hpos
    _ ≤ _ := by rw [pow_two]; gcongr

end Compression

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.OrderedParse
section
/-!
# Finite ordered parses

A parse of layer `d` has `d + 1` terminal occurrences. At a binary production, the
split records the layer of the left child, and the two state labels specify the roots
of the child parses. The root state of the entire parse is supplied by the grammar.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseGrammar

universe u v

/-- Ordered binary parse with terminal variables, child states and fixed leaf count. -/
inductive OrderedParse (V : Type u) (H : Type v) : ℕ → Type (max u v) where
  | leaf (v : V) : OrderedParse V H 0
  | node {d : ℕ} (b : Fin (d + 1)) (i j : H)
      (left : OrderedParse V H b.val) (right : OrderedParse V H (d - b.val)) :
      OrderedParse V H (d + 1)

namespace OrderedParse

variable {V : Type u} {H : Type v}

/-- A parse in degree one is determined by its sole terminal. -/
def leafEquiv : OrderedParse V H 0 ≃ V where
  toFun | leaf v => v
  invFun := leaf
  left_inv t := by cases t; rfl
  right_inv _ := rfl

/-- Decompose a binary parse into its split, child states and ordered subtrees. -/
def nodeEquiv (d : ℕ) : OrderedParse V H (d + 1) ≃
    Σ b : Fin (d + 1), H × H × OrderedParse V H b.val × OrderedParse V H (d - b.val) where
  toFun | node b i j left right => ⟨b, i, j, left, right⟩
  invFun | ⟨b, i, j, left, right⟩ => node b i j left right
  left_inv t := by cases t; rfl
  right_inv _ := rfl

instance instFintype [Fintype V] [Fintype H] : (d : ℕ) → Fintype (OrderedParse V H d)
  | 0 => Fintype.ofEquiv _ leafEquiv.symm
  | d + 1 => by
    letI (b : Fin (d + 1)) : Fintype (OrderedParse V H b.val) := instFintype b.val
    letI (b : Fin (d + 1)) : Fintype (OrderedParse V H (d - b.val)) := instFintype (d - b.val)
    exact Fintype.ofEquiv _ (nodeEquiv d).symm
termination_by d => d
decreasing_by
  · exact b.isLt
  · exact Nat.lt_succ_of_le (Nat.sub_le _ _)

/-- Terminal word, read from left to right with multiplicity. -/
def leaves {d : ℕ} : OrderedParse V H d → List V
  | leaf v => [v]
  | node _ _ _ left right => leaves left ++ leaves right

@[simp] theorem length_leaves {d : ℕ} (t : OrderedParse V H d) :
    t.leaves.length = d + 1 := by
  induction t with
  | leaf => rfl
  | node b _ _ _ _ ih₁ ih₂ =>
    rw [leaves, List.length_append, ih₁, ih₂]
    have := b.isLt
    omega

end OrderedParse
end ParseGrammar

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ParseGrammar
section
/-!
# Graded parse tables for arithmetic circuits

Section 8.1 of *VP and VNP differ over every field* uses an ordered binary grammar to
record a homogeneous component of a circuit output. Here the layer index `d : Fin n`
represents degree `d.val + 1`. Each production has its own scalar, including a separate
scalar for each choice of terminal variable.
-/

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial

/-- Scalar labels on all terminals and ordered binary productions through degree `n`. -/
structure ParseGrammar (R V H : Type*) (n : ℕ) where
  /-- The scalar weight for emitting terminal variable `v` from state `h` in degree one. -/
  terminal : H → V → R
  /-- The scalar weight for a binary production at layer `d`, given its parent state, split and
  ordered child states. -/
  binary : (d : Fin n) → H → Fin d.val → H → H → R

namespace ParseGrammar

variable {R V H : Type*} {n : ℕ}

/-- Layer of the left child at split `b`. Its degree is `b.val + 1`. -/
def leftDegree (d : Fin n) (b : Fin d.val) : Fin n :=
  ⟨b.val, b.isLt.trans d.isLt⟩

/-- Layer of the right child. Its degree is the remaining `d.val - b.val`. -/
def rightDegree (d : Fin n) (b : Fin d.val) : Fin n :=
  ⟨d.val - 1 - b.val, by have := b.isLt; have := d.isLt; omega⟩

theorem leftDegree_lt (d : Fin n) (b : Fin d.val) : (leftDegree d b).val < d.val :=
  b.isLt

theorem rightDegree_lt (d : Fin n) (b : Fin d.val) : (rightDegree d b).val < d.val := by
  change d.val - 1 - b.val < d.val
  have := b.isLt
  omega

theorem split_degrees (d : Fin n) (b : Fin d.val) :
    ((leftDegree d b).val + 1) + ((rightDegree d b).val + 1) = d.val + 1 := by
  change b.val + 1 + (d.val - 1 - b.val + 1) = d.val + 1
  have := b.isLt
  omega

variable [Fintype V] [Fintype H] [CommSemiring R]

/-- Evaluate a grammar state as a formal polynomial by multiplying the two ordered
children of each binary production and summing over all productions. -/
noncomputable def eval (G : ParseGrammar R V H n) (d : Fin n) (h : H) : MvPolynomial V R :=
  if d.val = 0 then ∑ v, C (G.terminal h v) * X v
  else ∑ b, ∑ i, ∑ j,
    C (G.binary d h b i j) * G.eval (leftDegree d b) i * G.eval (rightDegree d b) j
termination_by d.val
decreasing_by
  all_goals first | exact leftDegree_lt _ _ | exact rightDegree_lt _ _

theorem eval_terminal (G : ParseGrammar R V H n) {d : Fin n} (hd : d.val = 0) (h : H) :
    G.eval d h = ∑ v, C (G.terminal h v) * X v := by
  rw [eval]; simp [hd]

theorem eval_binary (G : ParseGrammar R V H n) {d : Fin n} (hd : d.val ≠ 0) (h : H) :
    G.eval d h = ∑ b, ∑ i, ∑ j,
      C (G.binary d h b i j) * G.eval (leftDegree d b) i * G.eval (rightDegree d b) j := by
  rw [eval]; simp [hd]

/-- The recursive evaluation agrees with every state table that satisfies the grammar
equations, simultaneously for all states and positive degrees through `n`. -/
theorem eval_eq_of_recurrence (G : ParseGrammar R V H n) (f : Fin n → H → MvPolynomial V R)
    (hterminal : ∀ d h, d.val = 0 → f d h = ∑ v, C (G.terminal h v) * X v)
    (hbinary : ∀ d h, d.val ≠ 0 → f d h = ∑ b, ∑ i, ∑ j,
      C (G.binary d h b i j) * f (leftDegree d b) i * f (rightDegree d b) j)
    (d : Fin n) (h : H) : G.eval d h = f d h := by
  induction d using (measure (fun d : Fin n ↦ d.val)).wf.induction generalizing h with
  | h d ih =>
    by_cases hd : d.val = 0
    · rw [eval_terminal _ hd, hterminal _ _ hd]
    · rw [eval_binary _ hd, hbinary _ _ hd]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ih _ (leftDegree_lt d b) i, ih _ (rightDegree_lt d b) j]

/-- Every state polynomial is homogeneous in the input variables of its declared degree. -/
theorem eval_isHomogeneous (G : ParseGrammar R V H n) (d : Fin n) (h : H) :
    (G.eval d h).IsHomogeneous (d.val + 1) := by
  induction d using (measure (fun d : Fin n ↦ d.val)).wf.induction generalizing h with
  | h d ih =>
    by_cases hd : d.val = 0
    · rw [eval_terminal _ hd, hd]
      refine IsHomogeneous.sum _ _ _ fun v _ ↦ ?_
      simpa using (isHomogeneous_C V (G.terminal h v)).mul (isHomogeneous_X R v)
    · rw [eval_binary _ hd]
      refine IsHomogeneous.sum _ _ _ fun b _ ↦ IsHomogeneous.sum _ _ _ fun i _ ↦
        IsHomogeneous.sum _ _ _ fun j _ ↦ ?_
      simpa [split_degrees] using
        ((isHomogeneous_C V (G.binary d h b i j)).mul (ih _ (leftDegree_lt d b) i)).mul
          (ih _ (rightDegree_lt d b) j)


variable (G : ParseGrammar R V H n)

/-- Multiply the terminal and internal scalar labels occurring in this ordered parse. -/
def weight (G : ParseGrammar R V H n) (d : Fin n) (h : H) (p : OrderedParse V H d.val) : R :=
  match d, p with
  | ⟨0, _⟩, .leaf v => G.terminal h v
  | ⟨k + 1, hk⟩, .node b i j l r =>
    G.binary ⟨k + 1, hk⟩ h b i j *
      G.weight (leftDegree ⟨k + 1, hk⟩ b) i l *
      G.weight (rightDegree ⟨k + 1, hk⟩ b) j r
termination_by d.val
decreasing_by
  all_goals first | exact leftDegree_lt _ _ | exact rightDegree_lt _ _

omit [Fintype V] [Fintype H] in
@[simp] theorem weight_leaf (hn : 0 < n) (h : H) (v : V) :
    G.weight ⟨0, hn⟩ h (.leaf v) = G.terminal h v := by
  rw [weight]

omit [Fintype V] [Fintype H] in
@[simp] theorem weight_node {k : ℕ} (hk : k + 1 < n) (h : H) (b : Fin (k + 1))
    (i j : H) (l : OrderedParse V H b.val) (r : OrderedParse V H (k - b.val)) :
    G.weight ⟨k + 1, hk⟩ h (.node b i j l r) =
      G.binary ⟨k + 1, hk⟩ h b i j *
      G.weight (leftDegree ⟨k + 1, hk⟩ b) i l *
      G.weight (rightDegree ⟨k + 1, hk⟩ b) j r := by
  rw [weight]

/-- Expansion of the state polynomial as a sum over the actual ordered parse trees.
The multiplicative terminal monomial reads the leaves in their left-to-right order. -/
theorem eval_eq_sum (d : Fin n) (h : H) :
    G.eval d h = ∑ p : OrderedParse V H d.val,
      C (G.weight d h p) * (p.leaves.map (X (R := R))).prod := by
  classical
  apply G.eval_eq_of_recurrence
    (fun d h ↦ ∑ p : OrderedParse V H d.val, C (G.weight d h p) * (p.leaves.map X).prod)
  · rintro ⟨d, hd⟩ h rfl
    rw [← (OrderedParse.leafEquiv (V := V) (H := H)).symm.sum_comp]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    change C (G.weight ⟨0, hd⟩ h (.leaf v)) * (List.map X [v]).prod = _
    simp
  · rintro ⟨k, hk⟩ h hpos
    cases k with
    | zero => exact (hpos rfl).elim
    | succ k =>
      rw [← (OrderedParse.nodeEquiv (V := V) (H := H) k).symm.sum_comp]
      simp only [Fintype.sum_sigma, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      change C (G.weight ⟨k+1, hk⟩ h (.node b i j l r)) *
        (List.map X (l.leaves ++ r.leaves)).prod = _
      simp only [weight_node, map_mul, List.map_append, List.prod_append]
      ac_rfl

/-- Evaluate the parse expansion with arbitrary terminal values and a change of scalars. -/
theorem eval₂_eq_sum {S : Type*} [CommSemiring S] (scalar : R →+* S) (input : V → S)
    (d : Fin n) (h : H) :
    eval₂Hom scalar input (G.eval d h) = ∑ p : OrderedParse V H d.val,
      scalar (G.weight d h p) * (p.leaves.map input).prod := by
  rw [G.eval_eq_sum]
  simp only [map_sum, map_mul, eval₂Hom_C, map_list_prod, List.map_map]
  simp [Function.comp_def]

end ParseGrammar

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ParseIncidenceDefs
section
/-! # Local incidence conditions for ordered grammar parses

An event names a half-open interval of leaves by its starting offset and its length
minus one. A binary event requests precisely its two ordered child intervals.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseGrammar

/-- A candidate production occurrence in an ordered parse, recording a leaf interval, the state
at its root and the production used there. -/
structure ParseEvent (V H : Type*) where
  /-- The zero-based offset of the first leaf in the occurrence. -/
  start : ℕ
  /-- The length of the occurrence's leaf interval minus one. -/
  layer : ℕ
  /-- The grammar state at the root of the occurrence. -/
  state : H
  /-- The terminal variable emitted by a leaf, or the left child's layer and the ordered pair
  of child states at a binary node. -/
  production : V ⊕ (ℕ × H × H)
  deriving DecidableEq

variable {V H : Type*}

/-- A terminal has one leaf. A binary split has two positive child lengths. -/
def ParseEvent.WellFormed (e : ParseEvent V H) : Prop :=
  match e.production with
  | .inl _ => e.layer = 0
  | .inr (b, _, _) => b < e.layer

/-- An occurrence matches a requested interval and state when its start, layer and root state
agree with all three arguments. -/
def ParseEvent.Matches (e : ParseEvent V H) (l d : ℕ) (h : H) : Prop :=
  e.start = l ∧ e.layer = d ∧ e.state = h

/-- A binary occurrence requests its two ordered child intervals and their states. A terminal
occurrence has no child requests. -/
def ParseEvent.Requests (e : ParseEvent V H) (l d : ℕ) (h : H) : Prop :=
  match e.production with
  | .inl _ => False
  | .inr (b, i, j) => (l = e.start ∧ d = b ∧ h = i) ∨
      (l = e.start + b + 1 ∧ d = e.layer - b - 1 ∧ h = j)

/-- Exactly one production at every occupied interval, with the designated root and
both children of each binary production. Every other event has an incoming request. -/
structure IsParseTable (T : Finset (ParseEvent V H)) (l d : ℕ) (h : H) : Prop where
  root : ∃ e ∈ T, e.Matches l d h
  typed : ∀ e ∈ T, e.WellFormed
  unique : ∀ e ∈ T, ∀ f ∈ T, e.start = f.start → e.layer = f.layer → e = f
  children : ∀ e ∈ T, ∀ l d h, e.Requests l d h → ∃ f ∈ T, f.Matches l d h
  parent : ∀ e ∈ T, e.Matches l d h ∨ ∃ f ∈ T, f.Requests e.start e.layer e.state

end ParseGrammar

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ParseEvents
section
/-! # Canonical interval tables of ordered parses -/

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseGrammar.OrderedParse

variable {V H : Type*} {d : ℕ}

/-- The occurrence at the root interval, including its production choice. -/
def rootEvent : {d : ℕ} → OrderedParse V H d → ℕ → H → ParseEvent V H
  | _, .leaf v, l, h => ⟨l, 0, h, .inl v⟩
  | _ + 1, .node (d := d) b i j _ _, l, h => ⟨l, d + 1, h, .inr (b.val, i, j)⟩

@[simp] theorem rootEvent_matches (t : OrderedParse V H d) (l : ℕ) (h : H) :
    (t.rootEvent l h).Matches l d h := by cases t <;> exact ⟨rfl, rfl, rfl⟩

open scoped Classical

/-- Include the root and concatenate the two children in their leaf intervals. -/
noncomputable def events : {d : ℕ} → OrderedParse V H d → ℕ → H → Finset (ParseEvent V H)
  | _, .leaf v, l, h => {(.leaf v : OrderedParse V H 0).rootEvent l h}
  | _, .node b i j left right, l, h =>
    insert ((.node b i j left right : OrderedParse V H _).rootEvent l h)
      (left.events l i ∪ right.events (l + b.val + 1) j)

@[simp] theorem rootEvent_mem (t : OrderedParse V H d) (l : ℕ) (h : H) :
    t.rootEvent l h ∈ t.events l h := by cases t <;> simp [events]

/-- Every occupied interval is contained in the leaf interval of its ancestor. -/
theorem event_bounds (t : OrderedParse V H d) (l : ℕ) (h : H) {e : ParseEvent V H}
    (he : e ∈ t.events l h) : l ≤ e.start ∧ e.start + e.layer ≤ l + d := by
  induction t generalizing l h with
  | leaf v =>
    simp only [events, Finset.mem_singleton] at he
    subst e
    simp [rootEvent]
  | node b i j left right ih₁ ih₂ =>
    simp only [events, Finset.mem_insert, Finset.mem_union] at he
    rcases he with rfl | h₁ | h₂
    · simp [rootEvent]
    · have := ih₁ l i h₁
      have := b.isLt
      omega
    · have := ih₂ (l + b.val + 1) j h₂
      have := b.isLt
      omega

/-- The left and right subtrees have disjoint occurrences. -/
theorem disjoint_childEvents {k : ℕ} (b : Fin (k + 1)) (i j : H)
    (left : OrderedParse V H b.val) (right : OrderedParse V H (k - b.val)) (l : ℕ) :
    Disjoint (left.events l i) (right.events (l + b.val + 1) j) := by
  rw [Finset.disjoint_left]
  intro e h₁ h₂
  have := left.event_bounds l i h₁
  have := right.event_bounds (l + b.val + 1) j h₂
  omega

theorem rootEvent_notMem_children {k : ℕ} (b : Fin (k + 1)) (i j : H)
    (left : OrderedParse V H b.val) (right : OrderedParse V H (k - b.val)) (l : ℕ) (h : H) :
    (.node b i j left right : OrderedParse V H _).rootEvent l h ∉
      left.events l i ∪ right.events (l + b.val + 1) j := by
  intro he
  rcases Finset.mem_union.mp he with he | he
  · have := left.event_bounds l i he
    simp only [rootEvent] at this
    have := b.isLt
    omega
  · have := right.event_bounds (l + b.val + 1) j he
    simp only [rootEvent] at this
    omega

end ParseGrammar.OrderedParse

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ParseEventBounds
section
/-! # Finite Boolean coordinates for ordered parse occurrences

The coordinates bound the start, layer and binary split independently. This rectangular
index set includes candidate productions which may be ruled out by the local grammar
conditions. Its cardinality is polynomial in the degree cutoff and the alphabet sizes.
A Boolean word specifies a finite table by its characteristic function on these coordinates.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseGrammar

/-- An occurrence fits the coordinate table if all its numerical fields are below `D`. -/
def ParseEvent.Bounded {V H : Type*} (e : ParseEvent V H) (D : ℕ) : Prop :=
  e.start < D ∧ e.layer < D ∧ match e.production with
    | .inl _ => True
    | .inr (b, _, _) => b < D

theorem ParseEvent.bounded_of_wellFormed {V H : Type*} (e : ParseEvent V H)
    (h : e.WellFormed) {D : ℕ} (hs : e.start < D) (hl : e.layer < D) : e.Bounded D := by
  refine ⟨hs, hl, ?_⟩
  cases hp : e.production with
  | inl v => trivial
  | inr s =>
    rcases s with ⟨b, i, j⟩
    have hb : b < e.layer := by simpa [ParseEvent.WellFormed, hp] using h
    exact hb.trans hl

/-- A candidate event has an interval, parent state and either a terminal or a split
together with the two ordered child states. -/
abbrev EventCode (V H : Type*) (D : ℕ) :=
  Fin D × Fin D × H × (V ⊕ (Fin D × H × H))

namespace EventCode

variable {V H : Type*} {D : ℕ}

/-- Decode a candidate event by taking the natural values of its start, layer and binary split
indices. -/
def event (c : EventCode V H D) : ParseEvent V H :=
  ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.map id (fun (b, i, j) => (b.val, i, j))⟩

theorem event_bounded (c : EventCode V H D) : c.event.Bounded D := by
  rcases c with ⟨l, d, h, v | ⟨b, i, j⟩⟩
  · exact ⟨l.isLt, d.isLt, trivial⟩
  · exact ⟨l.isLt, d.isLt, b.isLt⟩

/-- The coordinate tuple is recovered from the natural-valued event and its bounds. -/
def ofEvent (e : ParseEvent V H) (he : e.Bounded D) : EventCode V H D :=
  (⟨e.start, he.1⟩, ⟨e.layer, he.2.1⟩, e.state, match hp : e.production with
    | .inl v => .inl v
    | .inr (b, i, j) => .inr (⟨b, by simpa [hp] using he.2.2⟩, i, j))

@[simp] theorem event_ofEvent (e : ParseEvent V H) (he : e.Bounded D) :
    (ofEvent e he).event = e := by
  rcases e with ⟨l, d, h, v | ⟨b, i, j⟩⟩ <;> rfl

@[simp] theorem ofEvent_event (c : EventCode V H D) : ofEvent c.event (event_bounded c) = c := by
  rcases c with ⟨l, d, h, v | ⟨b, i, j⟩⟩ <;> rfl

/-- The bijection between event codes with indices in `Fin D` and parse events whose start,
layer and binary split are below `D`. -/
def boundedEquiv : EventCode V H D ≃ {e : ParseEvent V H // e.Bounded D} where
  toFun c := ⟨c.event, c.event_bounded⟩
  invFun e := ofEvent e.1 e.2
  left_inv := ofEvent_event
  right_inv e := Subtype.ext (event_ofEvent e.1 e.2)

theorem event_injective : Function.Injective (event (V := V) (H := H) (D := D)) :=
  fun _ _ h => boundedEquiv.injective (Subtype.ext h)

variable (V H) [Fintype V] [Fintype H] (D : ℕ)

theorem card : Fintype.card (EventCode V H D) =
    D * D * Fintype.card H * (Fintype.card V + D * Fintype.card H * Fintype.card H) := by
  simp [EventCode, Nat.mul_assoc]

/-- Enumerate the rectangular coordinate set with a single finite address. -/
noncomputable def enumerate (i : Fin (Fintype.card (EventCode V H D))) : ParseEvent V H :=
  event ((Fintype.equivFin (EventCode V H D)).symm i)

theorem enumerate_injective : Function.Injective (enumerate V H D) :=
  event_injective.comp (Fintype.equivFin _).symm.injective

theorem enumerate_bounded (i : Fin (Fintype.card (EventCode V H D))) :
    (enumerate V H D i).Bounded D := event_bounded _

theorem exists_enumerate_iff (e : ParseEvent V H) :
    (∃ i, enumerate V H D i = e) ↔ e.Bounded D := by
  constructor
  · rintro ⟨i, rfl⟩
    exact enumerate_bounded V H D i
  · intro he
    refine ⟨Fintype.equivFin _ (ofEvent e he), ?_⟩
    simp [enumerate]

/-- Table of all occurrences whose enumerated Boolean flags are set. -/
noncomputable def selected (x : Fin (Fintype.card (EventCode V H D)) → Bool) :
    Finset (ParseEvent V H) := by
  classical
  exact (Finset.univ.filter (fun i => x i = true)).image (enumerate V H D)

theorem mem_selected (x : Fin (Fintype.card (EventCode V H D)) → Bool) (e : ParseEvent V H) :
    e ∈ selected V H D x ↔ ∃ i, x i = true ∧ enumerate V H D i = e := by
  classical
  simp [selected]

@[simp] theorem enumerate_mem_selected (x : Fin (Fintype.card (EventCode V H D)) → Bool)
    (i : Fin (Fintype.card (EventCode V H D))) :
    enumerate V H D i ∈ selected V H D x ↔ x i = true := by
  rw [mem_selected]
  constructor
  · rintro ⟨j, hj, h⟩
    exact (enumerate_injective V H D h) ▸ hj
  · exact fun hi => ⟨i, hi, rfl⟩

/-- Boolean words and bounded occurrence tables are in bijection, without additional
bits for unused events or auxiliary witnesses. -/
noncomputable def selectedEquiv : (Fin (Fintype.card (EventCode V H D)) → Bool) ≃
    {T : Finset (ParseEvent V H) // ∀ e ∈ T, e.Bounded D} := by
  classical
  exact {
    toFun := fun x => ⟨selected V H D x, fun e he =>
      let ⟨i, _, hi⟩ := (mem_selected V H D x e).mp he
      hi ▸ enumerate_bounded V H D i⟩
    invFun := fun T i => decide (enumerate V H D i ∈ T.1)
    left_inv := fun x => by
      funext i
      simp
    right_inv := fun T => by
      apply Subtype.ext
      ext e
      rw [mem_selected]
      constructor
      · rintro ⟨i, hi, rfl⟩
        simpa using hi
      · intro he
        obtain ⟨i, hi⟩ := (exists_enumerate_iff V H D e).mpr (T.2 e he)
        exact ⟨i, by simpa [hi] using he, hi⟩ }

@[simp] theorem selectedEquiv_apply (x : Fin (Fintype.card (EventCode V H D)) → Bool) :
    (selectedEquiv V H D x).1 = selected V H D x := rfl

end EventCode
end ParseGrammar

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ParseEventValidity
section
/-! # Local incidence validity of an ordered parse tree

Each non-root occurrence is requested by its parent, and each binary occurrence
requests exactly the roots of its two ordered subtrees. Their disjoint leaf
intervals give uniqueness at every occupied interval.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseGrammar.OrderedParse

variable {V H : Type*}

private theorem node_unique [DecidableEq V] [DecidableEq H] {r : ParseEvent V H}
    {L R : Finset (ParseEvent V H)} {l d b : ℕ} {i j : H}
    (hl : IsParseTable L l b i) (hr : IsParseTable R (l + b + 1) (d - b) j)
    (hrl : r.layer = d + 1) (hb : b ≤ d)
    (boundsL : ∀ e ∈ L, e.start + e.layer ≤ l + b ∧ e.layer ≤ b)
    (boundsR : ∀ e ∈ R, l + b + 1 ≤ e.start ∧ e.layer ≤ d - b) :
    ∀ e ∈ insert r (L ∪ R), ∀ f ∈ insert r (L ∪ R),
      e.start = f.start → e.layer = f.layer → e = f := by
  intro e he f hf hs hd
  simp only [Finset.mem_insert, Finset.mem_union] at he hf
  rcases he with rfl | he | he <;> rcases hf with rfl | hf | hf
  · rfl
  · have := (boundsL f hf).2
    omega
  · have := (boundsR f hf).2
    omega
  · have := (boundsL e he).2
    omega
  · exact hl.unique e he f hf hs hd
  · have := (boundsL e he).1
    have := (boundsR f hf).1
    omega
  · have := (boundsR e he).2
    omega
  · have := (boundsR e he).1
    have := (boundsL f hf).1
    omega
  · exact hr.unique e he f hf hs hd

private theorem table_node {V H : Type*} [DecidableEq V] [DecidableEq H]
    {L R : Finset (ParseEvent V H)} {l d b : ℕ} {h i j : H}
    (hb : b ≤ d) (hl : IsParseTable L l b i) (hr : IsParseTable R (l + b + 1) (d - b) j)
    (boundsL : ∀ e ∈ L, e.start + e.layer ≤ l + b ∧ e.layer ≤ b)
    (boundsR : ∀ e ∈ R, l + b + 1 ≤ e.start ∧ e.layer ≤ d - b) :
    IsParseTable (insert ⟨l, d + 1, h, .inr (b, i, j)⟩ (L ∪ R)) l (d + 1) h := by
  let r : ParseEvent V H := ⟨l, d + 1, h, .inr (b, i, j)⟩
  let T := insert r (L ∪ R)
  have rootMem : r ∈ T := Finset.mem_insert_self _ _
  have leftSub : L ⊆ T := fun _ he => Finset.mem_insert_of_mem (Finset.mem_union_left _ he)
  have rightSub : R ⊆ T := fun _ he => Finset.mem_insert_of_mem (Finset.mem_union_right _ he)
  have splitMem (e : ParseEvent V H) (he : e ∈ T) : e = r ∨ e ∈ L ∨ e ∈ R := by
    simpa only [T, Finset.mem_insert, Finset.mem_union] using he
  have req (x k : ℕ) (a : H) : r.Requests x k a ↔
      (x = l ∧ k = b ∧ a = i) ∨ (x = l + b + 1 ∧ k = d - b ∧ a = j) := by
    simp only [r, ParseEvent.Requests, show d + 1 - b - 1 = d - b by omega]
  refine ⟨⟨r, rootMem, ⟨rfl, rfl, rfl⟩⟩, ?_, ?_, ?_, ?_⟩
  · intro e he
    rcases splitMem e he with rfl | he | he
    · exact Nat.lt_succ_of_le hb
    · exact hl.typed e he
    · exact hr.typed e he
  · exact node_unique hl hr rfl hb boundsL boundsR
  · intro e he x k a ha
    rcases splitMem e he with rfl | he | he
    · rcases (req x k a).mp ha with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · obtain ⟨f, hf, hm⟩ := hl.root
        exact ⟨f, leftSub hf, hm⟩
      · obtain ⟨f, hf, hm⟩ := hr.root
        exact ⟨f, rightSub hf, hm⟩
    · obtain ⟨f, hf, hm⟩ := hl.children e he x k a ha
      exact ⟨f, leftSub hf, hm⟩
    · obtain ⟨f, hf, hm⟩ := hr.children e he x k a ha
      exact ⟨f, rightSub hf, hm⟩
  · intro e he
    rcases splitMem e he with rfl | he | he
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · right
      rcases hl.parent e he with hm | ⟨f, hf, hm⟩
      · exact ⟨r, rootMem, (req _ _ _).mpr (Or.inl hm)⟩
      · exact ⟨f, leftSub hf, hm⟩
    · right
      rcases hr.parent e he with hm | ⟨f, hf, hm⟩
      · exact ⟨r, rootMem, (req _ _ _).mpr (Or.inr hm)⟩
      · exact ⟨f, rightSub hf, hm⟩

/-- The interval occurrences of an ordered parse satisfy all local table conditions. -/
theorem events_isParseTable {V H : Type*} {d : ℕ} (t : OrderedParse V H d) (l : ℕ) (h : H) :
    IsParseTable (t.events l h) l d h := by
  classical
  induction t generalizing l h with
  | leaf v =>
    let r := (leaf v : OrderedParse V H 0).rootEvent l h
    have mem {e : ParseEvent V H} (he : e ∈ (leaf v).events l h) : e = r := by
      simpa only [events, Finset.mem_singleton] using he
    refine ⟨⟨r, rootEvent_mem _ _ _, rootEvent_matches _ _ _⟩, ?_, ?_, ?_, ?_⟩
    · intro e he
      rw [mem he]
      rfl
    · intro e he f hf _ _
      exact (mem he).trans (mem hf).symm
    · intro e he x k a ha
      rw [mem he] at ha
      exact False.elim ha
    · intro e he
      rw [mem he]
      exact Or.inl (rootEvent_matches _ _ _)
  | node b i j left right ih₁ ih₂ =>
    apply table_node (Nat.le_of_lt_succ b.isLt) (ih₁ l i) (ih₂ (l + b.val + 1) j)
    · intro e he
      have := left.event_bounds l i he
      omega
    · intro e he
      have := right.event_bounds (l + b.val + 1) j he
      omega

end ParseGrammar.OrderedParse

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ParseIncidence
section
/-! # Reconstructing ordered parses from their incidence tables

Starting at a selected event, follow the two child requests to build a parse. Child
layers decrease strictly. Conversely, every selected event has a chain of parents
ending at the root. This rules out disconnected selections and makes the encoding
parsimonious.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseGrammar

variable {V H : Type*}

private theorem exists_subtree {T : Finset (ParseEvent V H)}
    (htyped : ∀ e ∈ T, e.WellFormed)
    (hchildren : ∀ e ∈ T, ∀ l d h, e.Requests l d h → ∃ f ∈ T, f.Matches l d h)
    (d l : ℕ) (h : H) (hex : ∃ e ∈ T, e.Matches l d h) :
    ∃ t : OrderedParse V H d, t.events l h ⊆ T := by
  classical
  induction d using Nat.strong_induction_on generalizing l h with
  | ind d ih =>
    obtain ⟨⟨l', d', h', rule⟩, he, hm⟩ := hex
    obtain ⟨rfl, rfl, rfl⟩ := hm
    have hform := htyped _ he
    rcases rule with v | ⟨b, i, j⟩
    · change d' = 0 at hform
      subst d'
      exact ⟨.leaf v, by simpa [OrderedParse.events, OrderedParse.rootEvent] using he⟩
    · change b < d' at hform
      cases d' with
      | zero => omega
      | succ k =>
        let left := hchildren _ he l' b i (Or.inl ⟨rfl, rfl, rfl⟩)
        have rlayer : k + 1 - b - 1 = k - b := by omega
        let right := hchildren _ he (l' + b + 1) (k - b) j (Or.inr ⟨rfl, rlayer.symm, rfl⟩)
        obtain ⟨t₁, ht₁⟩ := ih b hform l' i left
        obtain ⟨t₂, ht₂⟩ := ih (k - b) (by change k - b < k + 1; omega) (l' + b + 1) j right
        refine ⟨.node ⟨b, hform⟩ i j t₁ t₂, ?_⟩
        simpa [OrderedParse.events, OrderedParse.rootEvent] using
          (Finset.insert_subset_iff.mpr ⟨he, Finset.union_subset ht₁ ht₂⟩)

private theorem subtree_unique {T : Finset (ParseEvent V H)}
    (hunique : ∀ e ∈ T, ∀ f ∈ T, e.start = f.start → e.layer = f.layer → e = f)
    {d : ℕ} (t u : OrderedParse V H d) (l : ℕ) (h : H)
    (ht : t.events l h ⊆ T) (hu : u.events l h ⊆ T) : t = u := by
  classical
  induction t generalizing l h with
  | leaf v =>
    cases u with
    | leaf w =>
      have eq := hunique _ (ht (OrderedParse.rootEvent_mem _ _ _)) _
        (hu (OrderedParse.rootEvent_mem _ _ _)) rfl rfl
      have hv := congrArg ParseEvent.production eq
      simpa [OrderedParse.rootEvent] using hv
  | @node k b i j left right ih₁ ih₂ =>
    cases u with
    | node b' i' j' left' right' =>
      have eq := hunique _ (ht (OrderedParse.rootEvent_mem _ _ _)) _
        (hu (OrderedParse.rootEvent_mem _ _ _)) rfl rfl
      have hs := congrArg ParseEvent.production eq
      simp only [OrderedParse.rootEvent, Sum.inr.injEq, Prod.mk.injEq] at hs
      obtain ⟨hb, rfl, rfl⟩ := hs
      have hb' : b = b' := Fin.ext hb
      subst b'
      simp only [OrderedParse.events, Finset.insert_subset_iff, Finset.union_subset_iff] at ht hu
      rw [ih₁ left' l i ht.2.1 hu.2.1, ih₂ right' (l + b.val + 1) j ht.2.2 hu.2.2]

private theorem requested_layer_lt {e : ParseEvent V H} (hw : e.WellFormed)
    {l d : ℕ} {h : H} (hr : e.Requests l d h) : d < e.layer := by
  rcases e with ⟨l', d', h', v | ⟨b, i, j⟩⟩
  · exact hr.elim
  · change b < d' at hw
    obtain ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ := hr <;> dsimp <;> omega

/-- If two locally valid tables have the same root and one is contained in the other,
they coincide. Ascending parent links ends at the root because the table is finite. -/
private theorem eq_of_valid_subset {S T : Finset (ParseEvent V H)} {l d : ℕ} {h : H}
    (hS : IsParseTable S l d h) (hT : IsParseTable T l d h) (hst : S ⊆ T) : S = T := by
  classical
  apply Finset.Subset.antisymm hst
  intro e he
  induction e using (measure fun e : ParseEvent V H ↦ T.sup ParseEvent.layer - e.layer).wf.induction with
  | h e ih =>
    rcases hT.parent e he with hr | ⟨f, hf, hreq⟩
    · obtain ⟨g, hg, hgr⟩ := hS.root
      exact (hT.unique _ (hst hg) _ he (hgr.1.trans hr.1.symm) (hgr.2.1.trans hr.2.1.symm)) ▸ hg
    · have hlt := requested_layer_lt (hT.typed f hf) hreq
      have hmax := Finset.le_sup (f := ParseEvent.layer) hf
      have hparent : f ∈ S := ih f (by change T.sup ParseEvent.layer - f.layer < T.sup ParseEvent.layer - e.layer; omega) hf
      obtain ⟨g, hg, hgm⟩ := hS.children f hparent _ _ _ hreq
      exact (hT.unique _ (hst hg) _ he hgm.1 hgm.2.1) ▸ hg

/-- Local incidence tests give exactly one ordered parse, with one event for each
terminal or binary production occurrence. -/
theorem IsParseTable.existsUnique_parse {T : Finset (ParseEvent V H)} {l d : ℕ} {h : H}
    (hT : IsParseTable T l d h) : ∃! t : OrderedParse V H d, t.events l h = T := by
  obtain ⟨t, ht⟩ := exists_subtree hT.typed hT.children d l h hT.root
  have heq : t.events l h = T := eq_of_valid_subset (t.events_isParseTable l h) hT ht
  refine ⟨t, heq, fun u hu ↦ subtree_unique hT.unique u t l h ?_ ht⟩
  rw [hu]

end ParseGrammar

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ParseCoefficients
section
/-!
# Extracting squarefree coefficients of parse products

In §8.1 of *VP and VNP differ over every field*, each queried monomial uses each
of its variables once. A product gate partitions those variables between its two
ordered children. For a product of linear forms this amounts to assigning each
leaf one queried variable, using every queried variable exactly once.
-/

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial

variable {σ ι κ R : Type*} [CommSemiring R]

/-- The exponent vector of the squarefree monomial supported on `s`. -/
noncomputable def squarefreeDegree (s : Finset σ) : σ →₀ ℕ :=
  ∑ j ∈ s, Finsupp.single j 1

@[simp] theorem squarefreeDegree_apply [DecidableEq σ] (s : Finset σ) (j : σ) :
    squarefreeDegree s j = if j ∈ s then 1 else 0 := by
  simp [squarefreeDegree, Finsupp.finsetSum_apply, Finsupp.single_apply]

@[simp] theorem support_squarefreeDegree (s : Finset σ) : (squarefreeDegree s).support = s := by
  classical
  ext j
  by_cases hj : j ∈ s <;> simp [Finsupp.mem_support_iff, hj]

private theorem split_squarefreeDegree [DecidableEq σ] {s : Finset σ} {a b : σ →₀ ℕ}
    (h : a + b = squarefreeDegree s) :
    a.support ⊆ s ∧ squarefreeDegree a.support = a ∧ squarefreeDegree (s \ a.support) = b := by
  have hj (j : σ) : a j + b j = if j ∈ s then 1 else 0 := by
    simpa using DFunLike.congr_fun h j
  refine ⟨?_, Finsupp.ext fun j ↦ ?_, Finsupp.ext fun j ↦ ?_⟩
  · intro j hj'
    have hnon := Finsupp.mem_support_iff.mp hj'
    by_contra hjs
    simpa [hjs, hnon] using hj j
  · simp only [squarefreeDegree_apply, Finsupp.mem_support_iff]
    have := hj j
    split at this <;> split <;> omega
  · simp only [squarefreeDegree_apply, Finset.mem_sdiff, Finsupp.mem_support_iff]
    have := hj j
    by_cases hjs : j ∈ s <;> simp [hjs] at this ⊢ <;> (try split_ifs) <;> omega

/-- The coefficient at a squarefree monomial of a product is a sum over subsets.
The first factor uses exactly that subset and the second factor uses its complement. -/
theorem coeff_mul_squarefree [DecidableEq σ] (p q : MvPolynomial σ R) (s : Finset σ) :
    (p * q).coeff (squarefreeDegree s) =
      ∑ t ∈ s.powerset, p.coeff (squarefreeDegree t) * q.coeff (squarefreeDegree (s \ t)) := by
  rw [coeff_mul]
  symm
  refine Finset.sum_bij (fun t _ ↦ (squarefreeDegree t, squarefreeDegree (s \ t)))
    ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro t ht
    apply Finset.mem_antidiagonal.mpr
    apply Finsupp.ext
    intro j
    by_cases hjt : j ∈ t
    · simp [hjt, Finset.mem_powerset.mp ht hjt]
    · simp [hjt]
  · intro t _ u _ h
    simpa using congrArg (fun x : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ x.1.support) h
  · rintro ⟨a,b⟩ h
    obtain ⟨hsub, ha, hb⟩ := split_squarefreeDegree (Finset.mem_antidiagonal.mp h)
    exact ⟨a.support, Finset.mem_powerset.mpr hsub, Prod.ext ha hb⟩

private theorem assignment_degree_eq_iff [Fintype ι] (s : Finset σ) (f : ι → σ) :
    (∑ i, Finsupp.single (f i) 1) = squarefreeDegree s ↔
      ∃ e : ι ≃ ↥s, ∀ i, (e i : σ) = f i := by
  classical
  constructor
  · intro h
    have hcount (j : σ) :
        (Finset.univ.filter (fun i ↦ f i = j)).card = if j ∈ s then 1 else 0 := by
      have hj := DFunLike.congr_fun h j
      simpa [squarefreeDegree_apply, Finsupp.finsetSum_apply, Finsupp.single_apply] using hj
    have hmem (i : ι) : f i ∈ s := by
      by_contra hnot
      have hzero : (Finset.univ.filter (fun k ↦ f k = f i)).card = 0 := by
        simpa [hnot] using hcount (f i)
      have hempty := Finset.card_eq_zero.mp hzero
      have hi : i ∈ Finset.univ.filter (fun k ↦ f k = f i) := by simp
      simp [hempty] at hi
    have hone (j : ↥s) : ∃! i, f i = j.val := by
      have hc : (Finset.univ.filter (fun i ↦ f i = j.val)).card = 1 := by
        simpa [j.property] using hcount j.val
      simpa using Finset.card_eq_one_iff_existsUnique.mp hc
    let g (i : ι) : ↥s := ⟨f i, hmem i⟩
    have hb : Function.Bijective g := by
      constructor
      · intro a b hab
        exact (hone (g b)).unique (congrArg Subtype.val hab) rfl
      · intro j
        obtain ⟨i, hi⟩ := (hone j).exists
        exact ⟨i, Subtype.ext hi⟩
    exact ⟨Equiv.ofBijective g hb, fun _ ↦ rfl⟩
  · rintro ⟨e, he⟩
    simp_rw [← he]
    calc
      ∑ i, Finsupp.single ((e i).val) 1 =
          ∑ j : ↥s, Finsupp.single j.val 1 :=
        e.sum_comp (fun j ↦ Finsupp.single j.val (1 : ℕ))
      _ = squarefreeDegree s := by
        simpa only [squarefreeDegree, Finset.attach_eq_univ] using
          Finset.sum_attach s (fun j ↦ Finsupp.single j (1 : ℕ))

/-- A squarefree coefficient of a product of linear forms is the sum of the
weights of all bijections from the factors to the selected variables. -/
theorem coeff_prod_linearForms [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]
    (s : Finset σ) (a : ι → σ → R) :
    (∏ i, ∑ j, C (a i j) * X j).coeff (squarefreeDegree s) =
      ∑ e : ι ≃ ↥s, ∏ i, a i (e i).val := by
  classical
  simp_rw [C_mul_X_eq_monomial]
  rw [Fintype.prod_sum, coeff_sum]
  simp_rw [← monomial_sum_prod, coeff_monomial]
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun (e : ι ≃ ↥s) _ ↦ fun i ↦ (e i).val)
  · intro e _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (assignment_degree_eq_iff _ _).mpr
      ⟨e, fun _ ↦ rfl⟩⟩
  · intro e _ e' _ h
    exact Equiv.ext fun i ↦ Subtype.ext (congrFun h i)
  · intro f hf
    obtain ⟨e, he⟩ := (assignment_degree_eq_iff s f).mp (Finset.mem_filter.mp hf).2
    exact ⟨e, Finset.mem_univ _, funext he⟩
  · intro _ _
    rfl

/-- Indexed form of the leaf-bijection rule in §8.1. The query is an embedding,
so every chosen variable occurs once even when a leaf could choose any variable
of the ambient polynomial ring. -/
theorem coeff_prod_linearForms_query [Fintype σ] [Fintype ι] [Fintype κ]
    [DecidableEq σ] [DecidableEq ι] [DecidableEq κ] (query : κ ↪ σ) (a : ι → σ → R) :
    (∏ i, ∑ j, C (a i j) * X j).coeff (∑ j, Finsupp.single (query j) 1) =
      ∑ e : ι ≃ κ, ∏ i, a i (query (e i)) := by
  let s := Finset.univ.map query
  have hd : squarefreeDegree s = ∑ j, Finsupp.single (query j) 1 := by
    simp [s, squarefreeDegree]
  rw [← hd, coeff_prod_linearForms]
  let u : κ ≃ ↥(Finset.univ : Finset κ) :=
    ⟨fun j ↦ ⟨j, Finset.mem_univ j⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e := u.trans (Finset.equivMap query Finset.univ)
  exact ((Equiv.equivCongr (Equiv.refl ι) e).sum_comp
    (fun f : ι ≃ ↥s ↦ ∏ i, a i (f i).val)).symm

end VPVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0033x4
section


-- SOURCE OAI.Computability.VPVNP.SlotGraph
section
/-!
# Indexed directed regular wire graphs

In Section 7 of *VP and VNP differ over every field* each vertex has `d`
outgoing and `d` incoming slots. A permutation sends each outgoing slot to
the unique incoming slot of its arc. The two numberings are independent.
An arc translates its source lane by its own displacement.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

/-- A directed multigraph with separate incoming and outgoing slot numberings. -/
structure SlotGraph (V : Type*) (d : ℕ) where
  /-- The permutation matching each outgoing base slot to the incoming base slot at the other
  end of its directed arc. -/
  target : Equiv.Perm (V × Fin d)
  ends_ne : ∀ p, (target p).1 ≠ p.1

/-- A base slot graph equipped with its lane displacements. -/
structure LiftedSlots (V : Type*) (d : ℕ) (L : Type*) where
  /-- The directed slot graph whose arcs are lifted over the lane group. -/
  base : SlotGraph V d
  /-- The lane increment assigned to each outgoing base slot, added to the source lane to
  obtain the target lane. -/
  displacement : V × Fin d → L

namespace LiftedSlots

variable {V L : Type*} {d : ℕ} [AddCommGroup L] (G : LiftedSlots V d L)

/-- Match each actual outgoing slot to its actual incoming slot. The inverse
recovers the source base arc and subtracts its displacement. -/
def actualTarget : Equiv.Perm ((V × Fin d) × L) where
  toFun p := (G.base.target p.1, p.2 + G.displacement p.1)
  invFun q := (G.base.target.symm q.1, q.2 - G.displacement (G.base.target.symm q.1))
  left_inv := by rintro ⟨p, g⟩; simp
  right_inv := by rintro ⟨q, g⟩; simp

@[simp] theorem actualTarget_apply (p : V × Fin d) (g : L) :
    G.actualTarget (p, g) = (G.base.target p, g + G.displacement p) := rfl

@[simp] theorem actualTarget_symm_apply (q : V × Fin d) (g : L) :
    G.actualTarget.symm (q, g) =
      (G.base.target.symm q, g - G.displacement (G.base.target.symm q)) := rfl

/-- Slot endpoints move together when all lanes translate by a common offset. -/
theorem actualTarget_translate (p : V × Fin d) (g a : L) :
    G.actualTarget (p, g + a) = ((G.actualTarget (p,g)).1, (G.actualTarget (p,g)).2 + a) := by
  simp [add_right_comm]

/-- Forget the lane structure, retaining the full directed regular graph. -/
def actualGraph : SlotGraph (V × L) d where
  target :=
    let e := Equiv.prodAssoc V L (Fin d) |>.trans
      ((Equiv.refl V).prodCongr (Equiv.prodComm L (Fin d))) |>.trans
      (Equiv.prodAssoc V (Fin d) L).symm
    e.trans (G.actualTarget.trans e.symm)
  ends_ne := by
    rintro ⟨⟨x, g⟩, i⟩ h
    exact G.base.ends_ne (x,i) (congrArg (fun z : V × L => z.1) h)

@[simp] theorem actualGraph_target (x : V) (g : L) (i : Fin d) :
    G.actualGraph.target ((x,g),i) =
      (((G.base.target (x,i)).1, g + G.displacement (x,i)), (G.base.target (x,i)).2) := rfl

@[simp] theorem actualGraph_target_symm (y : V) (g : L) (i : Fin d) :
    G.actualGraph.target.symm ((y,g),i) =
      (((G.base.target.symm (y,i)).1, g - G.displacement (G.base.target.symm (y,i))),
        (G.base.target.symm (y,i)).2) := rfl

end LiftedSlots

end Compression

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.SlotPacking
section
/-!
# Positions, bundles and placements for the shrinking step

Appendix C of *VP and VNP differ over every field* splits a lane into color
bits, an outgoing-slot label, a tag and an unconsumed lane. A wire whose
endpoints are both thick goes into the bundle indexed by its base arc, source
tag and remaining lane. Every other wire supplies exactly one CD demand. Its
C endpoint is thin, with ties settled by the original direction of the arc.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

/-- A word of the given length with entries in the additive group of integers modulo two. -/
abbrev BitWord (c : ℕ) := Fin c → ZMod 2
/-- A packed site specified by a base vertex, a tag, and the unconsumed lane coordinate. -/
abbrev Site (V Tag L : Type*) := V × (Tag × L)
/-- An old position specified by its packed site, color-bit word, and lane coordinate used to
label a slot. -/
abbrev Position (V H Tag L : Type*) (c : ℕ) := Site V Tag L × (BitWord c × H)
/-- An old arc address consisting of a site, an incident slot number, and the color and
slot-label coordinates of its lane. -/
abbrev Arc (V H Tag L : Type*) (d c : ℕ) := (Site V Tag L × Fin d) × (BitWord c × H)

/-- Input to Appendix C after selecting the proper coloring and tag offsets.
The bijection `slotLabel` lets the lane use a binary vector group even when
the graph's outgoing slots are labeled by `Fin d`. -/
structure PackingData (V H Tag L : Type*) (d c : ℕ) where
  /-- The directed regular base graph matching outgoing and incoming slots for the shrinking
  step. -/
  slots : SlotGraph V d
  /-- The proper coloring of the base vertices used to select the bit that determines whether a
  position is thick. -/
  color : V → Fin c
  proper : ∀ p, color p.1 ≠ color (slots.target p).1
  /-- Bijection from the slot-label coordinate of a lane to the index of one of the outgoing
  slots. -/
  slotLabel : H ≃ Fin d
  /-- Tag increment at each base vertex used when assigning a thin position to its outgoing
  bundle. -/
  offset : V → Tag
  /-- Change in the color-bit word along each base arc, added to the source word when lifting
  the arc. -/
  bitShift : V × Fin d → BitWord c
  /-- Additive displacement of the slot-label coordinate along each base arc. -/
  slotShift : V × Fin d → H
  /-- Displacement of the tag and unconsumed lane coordinates along a base arc of the lifted
  site graph. -/
  siteShift : V × Fin d → Tag × L

variable {V H Tag L : Type*} {d c : ℕ}

/-- Forget the slot of an outgoing (or, dually, incoming) endpoint. -/
def sourcePosition (a : Arc V H Tag L d c) : Position V H Tag L c := (a.1.1, a.2)

namespace PackingData

variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c)

/-- Once the color bits and slot label are suppressed, bundles themselves
form a regular lift with only tag and remaining-lane coordinates. -/
def siteGraph : SlotGraph (Site V Tag L) d := (LiftedSlots.mk P.slots P.siteShift).actualGraph

/-- Each old arc's permutation of the complete coordinate tuple. -/
def actual : Equiv.Perm (Arc V H Tag L d c) :=
  (LiftedSlots.mk P.siteGraph (fun p ↦
    (P.bitShift (p.1.1,p.2), P.slotShift (p.1.1,p.2)))).actualTarget

@[simp] theorem actual_apply (p : Site V Tag L × Fin d) (w : BitWord c) (h : H) :
    P.actual (p,w,h) = (P.siteGraph.target p,w + P.bitShift (p.1.1,p.2),
      h + P.slotShift (p.1.1,p.2)) := rfl

@[simp] theorem actual_symm_apply (p : Site V Tag L × Fin d) (w : BitWord c) (h : H) :
    P.actual.symm (p,w,h) = (P.siteGraph.target.symm p,
      w - P.bitShift (P.slots.target.symm (p.1.1,p.2)),
      h - P.slotShift (P.slots.target.symm (p.1.1,p.2))) := rfl

/-- Test the bit belonging to the position's base color. -/
def thick (x : Position V H Tag L c) : Prop := x.2.1 (P.color x.1.1) = 1

instance (x : Position V H Tag L c) : Decidable (P.thick x) := by unfold thick; infer_instance

/-- The bundle assignment offsets the tag while preserving the unconsumed lane. -/
def offsetSite : Equiv.Perm (Site V Tag L) where
  toFun x := (x.1, x.2.1 + P.offset x.1, x.2.2)
  invFun x := (x.1, x.2.1 - P.offset x.1, x.2.2)
  left_inv := by rintro ⟨x,t,g⟩; simp
  right_inv := by rintro ⟨x,t,g⟩; simp

/-- Each thin position is assigned to its own outgoing slot at the offset tag. -/
def assignedBundle (x : Position V H Tag L c) : Site V Tag L × Fin d :=
  (P.offsetSite x.1, P.slotLabel x.2.2)

/-- The demand motifs are indexed by all actual wires outside thick–thick bundles. -/
abbrev Motif := {a : Arc V H Tag L d c //
  ¬ (P.thick (sourcePosition a) ∧ P.thick (sourcePosition (P.actual a)))}

/-- On a thin–thin wire `C` is the outgoing endpoint. -/
def C (m : P.Motif) : Position V H Tag L c :=
  if P.thick (sourcePosition m.val) then sourcePosition (P.actual m.val) else sourcePosition m.val

/-- The old endpoint opposite `C`. -/
def D (m : P.Motif) : Position V H Tag L c :=
  if P.thick (sourcePosition m.val) then sourcePosition m.val else sourcePosition (P.actual m.val)

/-- In both possible directions the designated C endpoint is thin. -/
theorem not_thick_C (m : P.Motif) : ¬ P.thick (P.C m) := by
  unfold C
  split_ifs with h
  · exact fun ht ↦ m.property ⟨h,ht⟩
  · exact h

/-- The single bundle which receives this CD demand. -/
def bundle (m : P.Motif) : Site V Tag L × Fin d := P.assignedBundle (P.C m)

/-- The source site of the bundle assigned to a demand motif, serving as its A site. -/
def roleA (m : P.Motif) : Site V Tag L := (P.bundle m).1

/-- The target site of the bundle assigned to a demand motif, serving as its B site. -/
def roleB (m : P.Motif) : Site V Tag L := (P.siteGraph.target (P.bundle m)).1

/-- `false` puts every thin position at the source of its assigned bundle,
`true` puts it at the destination. Every thick position stays at its packed site. -/
def placement (layout : Bool) (x : Position V H Tag L c) : Site V Tag L :=
  if P.thick x then x.1 else if layout then (P.siteGraph.target (P.assignedBundle x)).1
    else (P.assignedBundle x).1

/-- A `D` map moves with the whole old factor at that position. -/
def roleD (layout : Bool) (m : P.Motif) : Site V Tag L := P.placement layout (P.D m)

@[simp] theorem placement_C_source (m : P.Motif) : P.placement false (P.C m) = P.roleA m := by
  simp [placement, P.not_thick_C, roleA, bundle]

@[simp] theorem placement_C_target (m : P.Motif) : P.placement true (P.C m) = P.roleB m := by
  simp [placement, P.not_thick_C, roleB, bundle]

end PackingData

end Compression

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.BitSlotIndex
section
/-!
# Binary numbering of wire slots and tags

The shrinking step in Appendix C of *VP and VNP differ over every field*
uses a fixed coordinate block to label a power-of-two set of slots. The
first coordinate is the most significant bit. Encoding and decoding recurse
on the tail, so the same numbering works for both slot and tag blocks.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

/-- Read a binary coordinate block in decreasing order of place value. -/
def bitWordFinEquiv : (n : ℕ) → BitWord n ≃ Fin (2 ^ n)
  | 0 => ⟨fun _ ↦ 0, fun _ i ↦ i.elim0, fun _ ↦ Subsingleton.elim _ _,
      fun _ ↦ @Subsingleton.elim (Fin 1) _ _ _⟩
  | n + 1 =>
    (Fin.consEquiv (fun _ : Fin (n + 1) ↦ ZMod 2)).symm.trans
      (((Equiv.refl (Fin 2)).prodCongr (bitWordFinEquiv n)).trans
        (finProdFinEquiv.trans (finCongr (pow_succ' 2 n).symm)))

/-- Encoding the head and tail as a single ordinary binary integer. -/
theorem bitWordFinEquiv_val (n : ℕ) (w : BitWord (n + 1)) :
    (bitWordFinEquiv (n + 1) w).val =
      (bitWordFinEquiv n (Fin.tail w)).val + 2 ^ n * (w 0).val := rfl

/-- Decoding the most significant coordinate divides by the tail's range. -/
theorem bitWordFinEquiv_symm_head (n : ℕ) (i : Fin (2 ^ (n + 1))) :
    ((bitWordFinEquiv (n + 1)).symm i 0).val = i.val / 2 ^ n := rfl

/-- The remaining coordinates decode the residue modulo the size of the tail. -/
theorem bitWordFinEquiv_symm_tail (n : ℕ) (i : Fin (2 ^ (n + 1))) :
    Fin.tail ((bitWordFinEquiv (n + 1)).symm i) =
      (bitWordFinEquiv n).symm ⟨i.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩ := rfl

end Compression

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.Hamiltonian
section
/-!
# Directed Hamiltonian cycles as binary matrices

Section 1.1 of *VP and VNP differ over every field* projects the pair of
variables encoding an edge bit to `(1, X e)`. This gives one monomial for
each accepted adjacency matrix. The identity below identifies their sum,
as a formal polynomial, with the sum indexed by single-cycle permutations.
-/

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial

/-- The edge polynomial obtained by retaining exactly the variables at true bits. -/
noncomputable def booleanPolynomial {E R : Type*} [Fintype E] [DecidableEq E] [CommSemiring R]
    (u : (E → Bool) → R) : MvPolynomial E R :=
  ∑ x, C (u x) * ∏ e, if x e then X e else 1

/-- The adjacency matrix of the directed edges from each vertex to its image. -/
def permutationEdges {m : ℕ} (π : Equiv.Perm (Fin m)) (e : Fin m × Fin m) : Bool :=
  decide (π e.1 = e.2)

theorem permutationEdges_injective {m : ℕ} :
    Function.Injective (permutationEdges (m := m)) := by
  intro π τ h
  apply Equiv.ext
  intro i
  have hi : τ i = π i := by simpa [permutationEdges] using congrFun h (i, π i)
  exact hi.symm

/-- Single directed cycles on all vertices. A loop is a cycle of order one. -/
noncomputable def spanningCycles (m : ℕ) : Finset (Equiv.Perm (Fin m)) := by
  classical
  exact Finset.univ.filter (fun π => 0 < m ∧ π.IsCycleOn Set.univ)

/-- Scan a row for its first edge. The diagonal default is used for an empty row. -/
def rowSuccessor {m : ℕ} (x : Fin m × Fin m → Bool) (i : Fin m) : Fin m :=
  ((List.finRange m).find? (fun j => x (i, j))).getD i

theorem rowSuccessor_permutationEdges {m : ℕ} (π : Equiv.Perm (Fin m)) :
    rowSuccessor (permutationEdges π) = π := by
  funext i
  unfold rowSuccessor
  cases h : (List.finRange m).find? (fun j => permutationEdges π (i, j)) with
  | none =>
    have hn := List.find?_eq_none.mp h (π i) (List.mem_finRange _)
    simp [permutationEdges] at hn
  | some j =>
    have hj := List.find?_some h
    simpa [permutationEdges, eq_comm] using hj

/-- Each row is the graph of its scanned successor,
every column is hit, and all vertices occur in the first `m` steps starting from `root`.
Every quantifier in this Boolean test ranges over the vertices. -/
def acceptsCycleMatrix {m : ℕ} (root : Fin m) (x : Fin m × Fin m → Bool) : Bool :=
  decide ((∀ i j, x (i, j) = decide (rowSuccessor x i = j)) ∧
    (∀ j, ∃ i, rowSuccessor x i = j) ∧
    (∀ j, ∃ k : Fin m, (rowSuccessor x)^[k.val] root = j))

theorem acceptsCycleMatrix_iff {m : ℕ} (root : Fin m) (x : Fin m × Fin m → Bool) :
    acceptsCycleMatrix root x = true ↔ x ∈ (spanningCycles m).image permutationEdges := by
  classical
  rw [acceptsCycleMatrix, decide_eq_true_eq]
  have hm : 0 < m := Nat.zero_lt_of_lt root.isLt
  constructor
  · rintro ⟨hrow, hsurj, hreach⟩
    let π : Equiv.Perm (Fin m) := Equiv.ofBijective (rowSuccessor x)
      ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
    have orbit (i : Fin m) : π.SameCycle root i := by
      obtain ⟨k, hk⟩ := hreach i
      refine ⟨(k.val : ℤ), ?_⟩
      rw [zpow_natCast]
      change (rowSuccessor x)^[k.val] root = i
      exact hk
    have hπ : π.IsCycleOn Set.univ :=
      ⟨π.bijective.bijOn_univ, fun i _ j _ => (orbit i).symm.trans (orbit j)⟩
    refine Finset.mem_image.mpr ⟨π, by simpa [spanningCycles, hm] using hπ, ?_⟩
    funext ⟨i, j⟩
    exact (hrow i j).symm
  · rintro hx
    obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp hx
    rw [rowSuccessor_permutationEdges]
    refine ⟨fun _ _ => rfl, π.surjective, ?_⟩
    intro j
    have hcyc : π.IsCycleOn (Finset.univ : Finset (Fin m)) := by
      simpa [spanningCycles, hm] using hπ
    obtain ⟨n, hn, heq⟩ := hcyc.exists_pow_eq (Finset.mem_univ root) (Finset.mem_univ j)
    exact ⟨⟨n, by simpa using hn⟩, by simpa only [Equiv.Perm.coe_pow] using heq⟩

/-- The zero-one coefficient for a deterministic Hamiltonian-cycle predicate. -/
noncomputable def cycleIndicator (R : Type*) [CommSemiring R] (m : ℕ)
    (x : Fin m × Fin m → Bool) : R := by
  classical
  exact if x ∈ (spanningCycles m).image permutationEdges then 1 else 0

theorem cycleIndicator_eq_check (R : Type*) [CommSemiring R] {m : ℕ}
    (root : Fin m) (x : Fin m × Fin m → Bool) :
    cycleIndicator R m x = if acceptsCycleMatrix root x then 1 else 0 := by
  classical
  simp only [cycleIndicator, acceptsCycleMatrix_iff]

/-- The directed Hamiltonian-cycle polynomial in matrix indeterminates. -/
noncomputable def hamiltonianCyclePolynomial (R : Type*) [CommSemiring R] (m : ℕ) :
    MvPolynomial (Fin m × Fin m) R :=
  ∑ π ∈ spanningCycles m, ∏ i, X (i, π i)

theorem booleanPolynomial_cycleIndicator (R : Type*) [CommSemiring R] (m : ℕ) :
    booleanPolynomial (cycleIndicator R m) = hamiltonianCyclePolynomial R m := by
  classical
  unfold booleanPolynomial cycleIndicator hamiltonianCyclePolynomial
  simp only [apply_ite C, map_one, map_zero, ite_mul, one_mul, zero_mul]
  rw [Fintype.sum_ite_mem, Finset.sum_image permutationEdges_injective.injOn]
  apply Finset.sum_congr rfl
  intro π _
  rw [Fintype.prod_prod_type]
  simp [permutationEdges]

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.HamiltonianGadget
section
/-!
# Directed Hamiltonian-cycle graph for exact-one clauses

Each variable has a track with endpoints, one pair of ports per occurrence slot, and a
buffer between successive pairs. At the slot belonging to a literal, the directed
crossing for the literal's true value passes through its clause vertex. The opposite
crossing uses the edge between the ports.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace HCGadget

/-- The Hamiltonian reduction has a track for each variable, ports for literal occurrences,
separators between tracks, and one vertex per clause. -/
inductive Vertex (k h c : ℕ) where
  | sep (i : Fin k)
  | endpoint (i : Fin k) (side : Bool)
  | buffer (i : Fin k) (j : Fin (h + 1))
  | port (i : Fin k) (j : Fin h) (side : Bool)
  | clause (a : Fin c)
  deriving DecidableEq, Fintype

variable {k h c : ℕ}

/-- Left neighbor of a buffer in the linear order on its track. -/
def prevPort (i : Fin k) (j : Fin (h + 1)) : Vertex k h c :=
  Fin.cases (.endpoint i false) (fun s => .port i s true) j

/-- Right neighbor of a buffer in the linear order on its track. -/
def nextPort (i : Fin k) (j : Fin (h + 1)) : Vertex k h c :=
  Fin.lastCases (.endpoint i true) (fun s => .port i s false) j

/-- Each port has exactly one adjacent buffer along its track. -/
def portBuffer (i : Fin k) (j : Fin h) (b : Bool) : Vertex k h c :=
  .buffer i (if b then j.succ else j.castSucc)

@[simp] theorem prevPort_zero (i : Fin k) : prevPort (h := h) (c := c) i 0 = .endpoint i false := rfl

@[simp] theorem prevPort_succ (i : Fin k) (j : Fin h) :
    prevPort (c := c) i j.succ = .port i j true := by simp [prevPort]

@[simp] theorem nextPort_last (i : Fin k) :
    nextPort (c := c) i (Fin.last h) = .endpoint i true := by simp [nextPort]

@[simp] theorem nextPort_castSucc (i : Fin k) (j : Fin h) :
    nextPort (c := c) i j.castSucc = .port i j false := by simp [nextPort]

/-- Allowed directed edges. The occurrence data give the variable, clause and
satisfying variable value of each slot. -/
inductive Allowed (occ : Fin h → Fin k × Fin c × Bool) : Vertex k h c → Vertex k h c → Prop
  | bufferPrev (i : Fin k) (j : Fin (h + 1)) : Allowed occ (.buffer i j) (prevPort i j)
  | prevBuffer (i : Fin k) (j : Fin (h + 1)) : Allowed occ (prevPort i j) (.buffer i j)
  | bufferNext (i : Fin k) (j : Fin (h + 1)) : Allowed occ (.buffer i j) (nextPort i j)
  | nextBuffer (i : Fin k) (j : Fin (h + 1)) : Allowed occ (nextPort i j) (.buffer i j)
  | enterTrack (i : Fin k) (b : Bool) : Allowed occ (.sep i) (.endpoint i b)
  | exitTrack (i : Fin k) (b : Bool) : Allowed occ (.endpoint i b) (.sep (finRotate k i))
  | cross (i : Fin k) (j : Fin h) (b : Bool) (inactive : (occ j).1 ≠ i ∨ (occ j).2.2 = b) :
      Allowed occ (.port i j b) (.port i j (!b))
  | enterClause (j : Fin h) : Allowed occ (.port (occ j).1 j (!(occ j).2.2)) (.clause (occ j).2.1)
  | exitClause (j : Fin h) : Allowed occ (.clause (occ j).2.1) (.port (occ j).1 j (occ j).2.2)

/-- The graph uses polynomially many vertices, including for empty occurrence lists. -/
theorem card_vertex (k h c : ℕ) : Fintype.card (Vertex k h c) = k * (3 * h + 4) + c := by
  rw [← Fintype.card_congr (proxy_equiv% (Vertex k h c))]
  simp
  ring


variable {occ : Fin h → Fin k × Fin c × Bool}
variable {i : Fin k} {j : Fin (h + 1)} {a : Fin c} {v : Vertex k h c}

private def isPortOrEndpoint : Vertex k h c → Bool
  | .port .. | .endpoint .. => true
  | _ => false

private theorem prevPort_kind (i : Fin k) (j : Fin (h + 1)) :
    isPortOrEndpoint (prevPort (c := c) i j) = true := by
  cases j using Fin.cases <;> simp [isPortOrEndpoint]

private theorem nextPort_kind (i : Fin k) (j : Fin (h + 1)) :
    isPortOrEndpoint (nextPort (c := c) i j) = true := by
  cases j using Fin.lastCases <;> simp [isPortOrEndpoint]

private theorem ne_prevPort_of_kind_false (u : Vertex k h c) (i : Fin k)
    (j : Fin (h + 1)) (hu : isPortOrEndpoint u = false) : u ≠ prevPort i j := by
  intro e
  have he := congrArg isPortOrEndpoint e
  simp only [hu, prevPort_kind] at he
  contradiction

private theorem ne_nextPort_of_kind_false (u : Vertex k h c) (i : Fin k)
    (j : Fin (h + 1)) (hu : isPortOrEndpoint u = false) : u ≠ nextPort i j := by
  intro e
  have he := congrArg isPortOrEndpoint e
  simp only [hu, nextPort_kind] at he
  contradiction

theorem allowed_from_buffer_iff :
    Allowed occ (.buffer i j) v ↔ v = prevPort i j ∨ v = nextPort i j := by
  constructor
  · intro e
    generalize hv : Vertex.buffer i j = u at e
    cases e <;> (try simp_all) <;>
      first | exact (ne_prevPort_of_kind_false _ _ _ rfl hv).elim
            | exact (ne_nextPort_of_kind_false _ _ _ rfl hv).elim
  · rintro (rfl | rfl)
    · exact .bufferPrev i j
    · exact .bufferNext i j

theorem allowed_to_buffer_iff :
    Allowed occ v (.buffer i j) ↔ v = prevPort i j ∨ v = nextPort i j := by
  constructor
  · intro e
    generalize hv : Vertex.buffer i j = u at e
    cases e <;> (try simp_all) <;>
      first | exact (ne_prevPort_of_kind_false _ _ _ rfl hv).elim
            | exact (ne_nextPort_of_kind_false _ _ _ rfl hv).elim
  · rintro (rfl | rfl)
    · exact .prevBuffer i j
    · exact .nextBuffer i j

theorem allowed_from_sep_iff :
    Allowed occ (.sep i) v ↔ ∃ b, v = .endpoint i b := by
  constructor
  · intro e
    generalize hv : Vertex.sep i = u at e
    cases e <;> (simp_all) <;>
      first | exact (ne_prevPort_of_kind_false _ _ _ rfl hv).elim
            | exact (ne_nextPort_of_kind_false _ _ _ rfl hv).elim
  · rintro ⟨b, rfl⟩
    exact .enterTrack i b

theorem allowed_to_sep_iff :
    Allowed occ v (.sep i) ↔ ∃ b, v = .endpoint ((finRotate k).symm i) b := by
  constructor
  · intro e
    generalize hv : Vertex.sep i = u at e
    cases e <;> (simp_all [-finRotate_apply, -finRotate_symm_apply]) <;>
      first | exact (ne_prevPort_of_kind_false _ _ _ rfl hv).elim
            | exact (ne_nextPort_of_kind_false _ _ _ rfl hv).elim
  · rintro ⟨b, rfl⟩
    simpa only [Equiv.apply_symm_apply] using Allowed.exitTrack (occ := occ) ((finRotate k).symm i) b

theorem allowed_from_clause_iff :
    Allowed occ (.clause a) v ↔ ∃ j, (occ j).2.1 = a ∧ v = .port (occ j).1 j (occ j).2.2 := by
  constructor
  · intro e
    generalize hv : Vertex.clause a = u at e
    cases e <;> (simp_all) <;>
      first | exact (ne_prevPort_of_kind_false _ _ _ rfl hv).elim
            | exact (ne_nextPort_of_kind_false _ _ _ rfl hv).elim
  · rintro ⟨j, rfl, rfl⟩
    exact .exitClause j

theorem allowed_to_clause_iff :
    Allowed occ v (.clause a) ↔ ∃ j, (occ j).2.1 = a ∧ v = .port (occ j).1 j (!(occ j).2.2) := by
  constructor
  · intro e
    generalize hv : Vertex.clause a = u at e
    cases e <;> (simp_all) <;>
      first | exact (ne_prevPort_of_kind_false _ _ _ rfl hv).elim
            | exact (ne_nextPort_of_kind_false _ _ _ rfl hv).elim
  · rintro ⟨j, rfl, rfl⟩
    exact .enterClause j

end HCGadget

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.HCForward
section
/-!
# Directed traversal determined by an exact-one assignment

The bit of each variable orients its entire track. At a satisfied occurrence
the traversal visits the clause vertex, then continues at the other port of
the same slot. The unique satisfied occurrence determines the outgoing arc
from each clause.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace HCGadget

open Equiv

variable {k h c : ℕ}
variable (occ : Fin h → Fin k × Fin c × Bool) (x : Fin k → Bool)

/-- Occurrences are distinct slots, including repeated literals within a clause. -/
def Exact : Prop :=
  ∀ a : Fin c, ∃! j : Fin h, (occ j).2.1 = a ∧ x (occ j).1 = (occ j).2.2

variable (hx : Exact occ x)

/-- The unique satisfied occurrence at the clause. -/
noncomputable def chosen (a : Fin c) : Fin h := (hx a).exists.choose

theorem chosen_spec (a : Fin c) :
    (occ (chosen occ x hx a)).2.1 = a ∧
      x (occ (chosen occ x hx a)).1 = (occ (chosen occ x hx a)).2.2 :=
  (hx a).exists.choose_spec

theorem chosen_eq {a : Fin c} {j : Fin h}
    (hj : (occ j).2.1 = a ∧ x (occ j).1 = (occ j).2.2) : chosen occ x hx a = j :=
  (hx a).unique (chosen_spec occ x hx a) hj

/-- The next vertex along the cycle specified by the assignment. -/
noncomputable def nextVertex : Vertex k h c → Vertex k h c
  | .sep i => .endpoint i (!x i)
  | .endpoint i b => if b = x i then .sep (finRotate k i)
      else .buffer i (if b then Fin.last h else 0)
  | .buffer i j => if x i then nextPort i j else prevPort i j
  | .port i j b => if b = x i then portBuffer i j b
      else if (occ j).1 = i ∧ (occ j).2.2 = x i then .clause (occ j).2.1
      else .port i j (x i)
  | .clause a =>
    let j := chosen occ x hx a
    .port (occ j).1 j (occ j).2.2

theorem nextVertex_prevPort {i : Fin k} (hi : x i = true) (j : Fin (h + 1)) :
    nextVertex occ x hx (prevPort i j) = .buffer i j := by
  cases j using Fin.cases <;> simp [nextVertex, hi, portBuffer]

theorem nextVertex_nextPort {i : Fin k} (hi : x i = false) (j : Fin (h + 1)) :
    nextVertex occ x hx (nextPort i j) = .buffer i j := by
  cases j using Fin.lastCases <;> simp [nextVertex, hi, portBuffer]

theorem nextVertex_ingress (i : Fin k) (j : Fin h) :
    nextVertex occ x hx (.port i j (!x i)) =
      if (occ j).1 = i ∧ (occ j).2.2 = x i then .clause (occ j).2.1 else .port i j (x i) := by
  cases hi : x i <;> simp [nextVertex, hi]

theorem nextVertex_clause_of_active {i : Fin k} {j : Fin h}
    (ha : (occ j).1 = i ∧ (occ j).2.2 = x i) :
    nextVertex occ x hx (.clause (occ j).2.1) = .port i j (x i) := by
  have hc := chosen_eq occ x hx (a := (occ j).2.1) (j := j) ⟨rfl, by rw [ha.1, ha.2]⟩
  simp [nextVertex, hc, ha.1, ha.2]

theorem nextVertex_surjective : Function.Surjective (nextVertex occ x hx) := by
  intro v
  cases v with
  | sep i =>
    let q := (finRotate k).symm i
    exact ⟨.endpoint q (x q), by simp only [nextVertex, ite_true, q, Equiv.apply_symm_apply]⟩
  | endpoint i b =>
    cases hb : b <;> cases hi : x i
    · exact ⟨.buffer i 0, by simp [nextVertex, hi]⟩
    · exact ⟨.sep i, by simp [nextVertex, hi]⟩
    · exact ⟨.sep i, by simp [nextVertex, hi]⟩
    · exact ⟨.buffer i (Fin.last h), by simp [nextVertex, hi]⟩
  | buffer i j =>
    cases hi : x i with
    | false => exact ⟨nextPort i j, nextVertex_nextPort occ x hx hi j⟩
    | true => exact ⟨prevPort i j, nextVertex_prevPort occ x hx hi j⟩
  | port i j b =>
    by_cases hb : b = x i
    · subst b
      by_cases ha : (occ j).1 = i ∧ (occ j).2.2 = x i
      · exact ⟨.clause (occ j).2.1, nextVertex_clause_of_active occ x hx ha⟩
      · exact ⟨.port i j (!x i), by rw [nextVertex_ingress, ite_eq_right ha]⟩
    · cases b <;> cases hi : x i <;> simp [hi] at hb
      · exact ⟨.buffer i j.castSucc, by simp [nextVertex, hi]⟩
      · exact ⟨.buffer i j.succ, by simp [nextVertex, hi]⟩
  | clause a =>
    let j := chosen occ x hx a
    obtain ⟨hc, hp⟩ := chosen_spec occ x hx a
    refine ⟨.port (occ j).1 j (!x (occ j).1), ?_⟩
    rw [nextVertex_ingress, ite_eq_left ⟨rfl, hp.symm⟩, hc]

/-- The traversal uses every vertex once as a successor. -/
noncomputable def cycleOfAssignment : Perm (Vertex k h c) :=
  Equiv.ofBijective (nextVertex occ x hx)
    ⟨Finite.injective_iff_surjective.mpr (nextVertex_surjective occ x hx),
      nextVertex_surjective occ x hx⟩

@[simp] theorem cycleOfAssignment_apply (v : Vertex k h c) :
    cycleOfAssignment occ x hx v = nextVertex occ x hx v := rfl

theorem nextVertex_allowed (v : Vertex k h c) :
    Allowed occ v (nextVertex occ x hx v) := by
  cases v with
  | sep i => exact .enterTrack _ _
  | endpoint i b =>
    by_cases hb : b = x i
    · simpa [nextVertex, hb] using Allowed.exitTrack (occ := occ) i b
    · cases b
      · simpa [nextVertex, hb] using Allowed.prevBuffer (occ := occ) i (0 : Fin (h + 1))
      · simpa [nextVertex, hb] using Allowed.nextBuffer (occ := occ) i (Fin.last h)
  | buffer i j =>
    cases hi : x i
    · simpa [nextVertex, hi] using Allowed.bufferPrev (occ := occ) i j
    · simpa [nextVertex, hi] using Allowed.bufferNext (occ := occ) i j
  | port i j b =>
    by_cases hb : b = x i
    · rw [nextVertex, ite_eq_left hb]
      cases b
      · simpa [portBuffer] using Allowed.nextBuffer (occ := occ) i j.castSucc
      · simpa [portBuffer] using Allowed.prevBuffer (occ := occ) i j.succ
    · have hn : (!b) = x i := by cases b <;> cases hi : x i <;> simp [hi] at *
      by_cases ha : (occ j).1 = i ∧ (occ j).2.2 = x i
      · have hs : (!(occ j).2.2) = b := by rw [ha.2, ← hn]; simp
        rw [nextVertex, ite_eq_right hb, ite_eq_left ha]
        have he := Allowed.enterClause (occ := occ) j
        rw [ha.1, hs] at he
        exact he
      · have inactive : (occ j).1 ≠ i ∨ (occ j).2.2 = b := by
          by_cases he : (occ j).1 = i
          · right
            have hs : (occ j).2.2 ≠ x i := fun H => ha ⟨he, H⟩
            cases b <;> cases hp : (occ j).2.2 <;> cases hi : x i <;> simp [hi, hp] at *
          · exact Or.inl he
        simpa [nextVertex, hb, ha, hn] using Allowed.cross (occ := occ) i j b inactive
  | clause a =>
    have he := Allowed.exitClause (occ := occ) (chosen occ x hx a)
    rw [(chosen_spec occ x hx a).1] at he
    exact he

end HCGadget

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.HCGadgetSpanning
section
/-!
# Connectivity of the directed Hamiltonian-cycle gadget

If each pair of ports and each buffer belongs to the same permutation cycle as its
neighbors, the whole variable track lies in one cycle. The separators join the tracks
in cyclic order, and a single incident port suffices to attach each clause.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace HCGadget

open Equiv.Perm

variable {k h c : ℕ}

/-- The local connectivity conditions for variable tracks, separators and clause
vertices suffice to make the permutation a Hamiltonian cycle. -/
theorem isCycleOn_of_track_connections (π : Equiv.Perm (Vertex k h c)) (hk : 0 < k)
    (buffers : ∀ i j, π.SameCycle (prevPort i j) (.buffer i j) ∧
      π.SameCycle (.buffer i j) (nextPort i j))
    (pairs : ∀ i j, π.SameCycle (.port i j false) (.port i j true))
    (entries : ∀ i, ∃ b, π.SameCycle (.sep i) (.endpoint i b))
    (exits : ∀ i, ∃ b, π.SameCycle (.endpoint i b) (.sep (finRotate k i)))
    (clauses : ∀ a, ∃ i j b, π.SameCycle (.port i j b) (.clause a)) :
    π.IsCycleOn Set.univ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have toBuffer (i : Fin (k + 1)) (j : Fin (h + 1)) :
      π.SameCycle (.endpoint i false) (.buffer i j) := by
    induction j using Fin.induction with
    | zero => simpa using (buffers i 0).1
    | succ j ih =>
      have left : π.SameCycle (.buffer i j.castSucc) (.port i j false) := by
        simpa using (buffers i j.castSucc).2
      have right : π.SameCycle (.port i j true) (.buffer i j.succ) := by
        simpa using (buffers i j.succ).1
      exact ((ih.trans left).trans (pairs i j)).trans right
  have toEndpoint (i : Fin (k + 1)) (b : Bool) :
      π.SameCycle (.endpoint i false) (.endpoint i b) := by
    cases b with
    | false => exact SameCycle.rfl
    | true => simpa using (toBuffer i (Fin.last h)).trans (buffers i (Fin.last h)).2
  have fromSep (i : Fin (k + 1)) : π.SameCycle (.sep i) (.endpoint i false) := by
    obtain ⟨b, hb⟩ := entries i
    exact hb.trans (toEndpoint i b).symm
  have toSep (i : Fin (k + 1)) : π.SameCycle (.sep 0) (.sep i) := by
    induction i using Fin.induction with
    | zero => exact SameCycle.rfl
    | succ i ih =>
      obtain ⟨b, hb⟩ := exits i.castSucc
      have rot : finRotate (k + 1) i.castSucc = i.succ := finRotate_of_lt i.isLt
      rw [rot] at hb
      exact ((ih.trans (fromSep i.castSucc)).trans (toEndpoint i.castSucc b)).trans hb
  have track (i : Fin (k + 1)) : π.SameCycle (.sep 0) (.endpoint i false) :=
    (toSep i).trans (fromSep i)
  have port (i : Fin (k + 1)) (j : Fin h) (b : Bool) : π.SameCycle (.sep 0) (.port i j b) := by
    have left : π.SameCycle (.buffer i j.castSucc) (.port i j false) := by
      simpa using (buffers i j.castSucc).2
    have first := ((track i).trans (toBuffer i j.castSucc)).trans left
    cases b with
    | false => exact first
    | true => exact first.trans (pairs i j)
  have all (v : Vertex (k + 1) h c) : π.SameCycle (.sep 0) v := by
    cases v with
    | sep i => exact toSep i
    | endpoint i b => exact (track i).trans (toEndpoint i b)
    | buffer i j => exact (track i).trans (toBuffer i j)
    | port i j b => exact port i j b
    | clause a =>
      obtain ⟨i, j, b, hab⟩ := clauses a
      exact (port i j b).trans hab
  exact ⟨π.bijective.bijOn_univ, fun x _ y _ => (all x).symm.trans (all y)⟩

end HCGadget

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.GadgetPorts
section
/-! # Port neighborhoods of the exact-one Hamiltonian-cycle graph -/

namespace OAI
namespace Computability
namespace VPVNP

namespace HCGadget

variable {k h c : ℕ} {occ : Fin h → Fin k × Fin c × Bool}

private theorem prevPort_buffer {i i' : Fin k} {j : Fin h} {b : Bool}
    (t : Fin (h + 1)) (he : prevPort (c := c) i' t = .port i j b) :
    .buffer i' t = portBuffer (c := c) i j b := by
  induction t using Fin.cases with
  | zero => simp at he
  | succ t => simp only [prevPort_succ, Vertex.port.injEq] at he; rcases he with ⟨rfl,rfl,rfl⟩; rfl

private theorem nextPort_buffer {i i' : Fin k} {j : Fin h} {b : Bool}
    (t : Fin (h + 1)) (he : nextPort (c := c) i' t = .port i j b) :
    .buffer i' t = portBuffer (c := c) i j b := by
  induction t using Fin.lastCases with
  | last => simp at he
  | cast t => simp only [nextPort_castSucc, Vertex.port.injEq] at he; rcases he with ⟨rfl,rfl,rfl⟩; rfl

theorem Allowed.from_port {i : Fin k} {j : Fin h} {b : Bool} {v : Vertex k h c}
    (edge : Allowed occ (.port i j b) v) :
    v = portBuffer i j b ∨ (v = .port i j (!b) ∧ ((occ j).1 ≠ i ∨ (occ j).2.2 = b)) ∨
      (v = .clause (occ j).2.1 ∧ (occ j).1 = i ∧ b = !(occ j).2.2) := by
  generalize hs : Vertex.port i j b = u at edge
  cases edge with
  | prevBuffer i' t => exact Or.inl (prevPort_buffer t hs.symm)
  | nextBuffer i' t => exact Or.inl (nextPort_buffer t hs.symm)
  | cross i' j' b' hcross => cases hs; exact Or.inr (Or.inl ⟨rfl, hcross⟩)
  | enterClause j' => cases hs; simp
  | _ => cases hs

theorem Allowed.to_port {i : Fin k} {j : Fin h} {b : Bool} {u : Vertex k h c}
    (edge : Allowed occ u (.port i j b)) :
    u = portBuffer i j b ∨ (u = .port i j (!b) ∧ ((occ j).1 ≠ i ∨ (occ j).2.2 = !b)) ∨
      (u = .clause (occ j).2.1 ∧ (occ j).1 = i ∧ b = (occ j).2.2) := by
  generalize hs : Vertex.port i j b = v at edge
  cases edge with
  | bufferPrev i' t => exact Or.inl (prevPort_buffer t hs.symm)
  | bufferNext i' t => exact Or.inl (nextPort_buffer t hs.symm)
  | cross i' j' b' hcross => cases hs; exact Or.inr (Or.inl (by simpa using hcross))
  | exitClause j' => cases hs; simp
  | _ => cases hs

/-- The buffer next to an endpoint, indexed by its side of the track. -/
def endpointBuffer (i : Fin k) (b : Bool) : Vertex k h c :=
  .buffer i (if b then Fin.last h else 0)

private theorem prevEndpoint_buffer {i i' : Fin k} {b : Bool}
    (t : Fin (h + 1)) (he : prevPort (c := c) i' t = .endpoint i b) :
    .buffer i' t = endpointBuffer (c := c) i b := by
  induction t using Fin.cases with
  | zero => simp only [prevPort_zero, Vertex.endpoint.injEq] at he; rcases he with ⟨rfl,rfl⟩; rfl
  | succ t => simp at he

private theorem nextEndpoint_buffer {i i' : Fin k} {b : Bool}
    (t : Fin (h + 1)) (he : nextPort (c := c) i' t = .endpoint i b) :
    .buffer i' t = endpointBuffer (c := c) i b := by
  induction t using Fin.lastCases with
  | last => simp only [nextPort_last, Vertex.endpoint.injEq] at he; rcases he with ⟨rfl,rfl⟩; rfl
  | cast t => simp at he

theorem Allowed.from_endpoint {i : Fin k} {b : Bool} {v : Vertex k h c}
    (edge : Allowed occ (.endpoint i b) v) :
    v = endpointBuffer i b ∨ v = .sep (finRotate k i) := by
  generalize hs : Vertex.endpoint i b = u at edge
  cases edge with
  | prevBuffer i' t => exact Or.inl (prevEndpoint_buffer t hs.symm)
  | nextBuffer i' t => exact Or.inl (nextEndpoint_buffer t hs.symm)
  | exitTrack i' b' => cases hs; exact Or.inr rfl
  | _ => cases hs

theorem Allowed.to_endpoint {i : Fin k} {b : Bool} {u : Vertex k h c}
    (edge : Allowed occ u (.endpoint i b)) : u = endpointBuffer i b ∨ u = .sep i := by
  generalize hs : Vertex.endpoint i b = v at edge
  cases edge with
  | bufferPrev i' t => exact Or.inl (prevEndpoint_buffer t hs.symm)
  | bufferNext i' t => exact Or.inl (nextEndpoint_buffer t hs.symm)
  | enterTrack i' b' => cases hs; exact Or.inr rfl
  | _ => cases hs

/-- The left and right neighbor of a buffer are distinct, including an empty track. -/
theorem prev_next_ne (i : Fin k) (t : Fin (h + 1)) :
    prevPort (c := c) i t ≠ nextPort i t := by
  suffices disjoint : ∀ l r : Fin (h + 1), prevPort (c := c) i l ≠ nextPort i r from disjoint t t
  intro l r
  induction l using Fin.cases <;> induction r using Fin.lastCases <;> simp

/-- A spanning permutation cannot contain a 2-cycle: a track has at least four vertices. -/
theorem no_two_cycle (π : Equiv.Perm (Vertex k h c)) (cycle : π.IsCycleOn Set.univ)
    (i : Fin k) (v : Vertex k h c) : π (π v) ≠ v := by
  intro hv
  have hcy : π.IsCycleOn (Finset.univ : Finset (Vertex k h c)) := by simpa using cycle
  have hdiv := (hcy.pow_apply_eq (Finset.mem_univ v) (n := 2)).mp
    (by simpa [pow_two] using hv)
  rw [Finset.card_univ, card_vertex] at hdiv
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hdiv
  have hi : 0 < k := Nat.zero_lt_of_lt i.isLt
  have hmul := Nat.le_mul_of_pos_left (3*h+4) hi
  omega

/-- A tour passes through each degree-two buffer from one side to the other. -/
theorem buffer_directions (π : Equiv.Perm (Vertex k h c)) (cycle : π.IsCycleOn Set.univ)
    (allowed : ∀ v, Allowed occ v (π v)) (i : Fin k) (t : Fin (h + 1)) :
    (π (.buffer i t) = nextPort i t ∧ π (prevPort i t) = .buffer i t) ∨
    (π (.buffer i t) = prevPort i t ∧ π (nextPort i t) = .buffer i t) := by
  obtain ⟨v, hv⟩ := π.surjective (.buffer i t)
  have he := allowed v
  rw [hv] at he
  have hin := allowed_to_buffer_iff.mp he
  have hout := allowed_from_buffer_iff.mp (allowed (.buffer i t))
  have hne := no_two_cycle π cycle i v
  rw [hv] at hne
  rcases hin with rfl | rfl
  · exact Or.inl ⟨hout.resolve_left hne, hv⟩
  · exact Or.inr ⟨hout.resolve_right hne, hv⟩

end HCGadget

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.HCReadback
section
/-!
# Reading an assignment from a spanning cycle of the exact-one graph

At a buffer, the predecessor and successor must lie on opposite sides. Two
consecutive buffers must point in the same direction: otherwise both intervening
ports would have to send edges to the same clause vertex, or both would need
incoming edges from it. Thus a single bit determines the direction of each track.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace HCGadget

open Equiv

variable {k h c : ℕ} {occ : Fin h → Fin k × Fin c × Bool} {π : Perm (Vertex k h c)}

private theorem cannot_return (cyc : π.IsCycleOn Set.univ) (i : Fin k) {u v : Vertex k h c}
    (go : π u = v) : π v ≠ u := by
  simpa only [go] using no_two_cycle π cyc i u

private theorem allowed_predecessor (edge : ∀ v, Allowed occ v (π v)) (v : Vertex k h c) :
    Allowed occ (π.symm v) v := by simpa using edge (π.symm v)

private theorem no_two_incoming_buffers (cyc : π.IsCycleOn Set.univ)
    (edge : ∀ v, Allowed occ v (π v)) (i : Fin k) (j : Fin h)
    (arrive : ∀ b, π (portBuffer i j b) = .port i j b) : False := by
  have out (b : Bool) : π (.port i j b) = .clause (occ j).2.1 := by
    rcases (edge (.port i j b)).from_port with hb | ⟨hc, _⟩ | ⟨hcl, _⟩
    · exact (cannot_return cyc i (arrive b) hb).elim
    · have he := π.injective (hc.trans (arrive (!b)).symm)
      simp [portBuffer] at he
    · exact hcl
  have he := π.injective ((out false).trans (out true).symm)
  simp at he

private theorem no_two_outgoing_buffers (cyc : π.IsCycleOn Set.univ)
    (edge : ∀ v, Allowed occ v (π v)) (i : Fin k) (j : Fin h)
    (depart : ∀ b, π (.port i j b) = portBuffer i j b) : False := by
  have src (b : Bool) : π.symm (.port i j b) = .clause (occ j).2.1 := by
    rcases (allowed_predecessor edge (.port i j b)).to_port with hb | ⟨hc, _⟩ | ⟨hcl, _⟩
    · have hback := (π.symm_apply_eq.mp hb).symm
      exact (cannot_return cyc i (depart b) hback).elim
    · have he := (π.symm_apply_eq.mp hc).trans (depart (!b))
      simp [portBuffer] at he
    · exact hcl
  have he := π.symm.injective ((src false).trans (src true).symm)
  simp at he

/-- The two edges of a cycle incident to a buffer have the direction indicated
by the variable bit. -/
private def trackDirection (π : Perm (Vertex k h c)) (i : Fin k) (j : Fin (h + 1))
    (bit : Bool) : Prop :=
  if bit then π (.buffer i j) = nextPort i j ∧ π (prevPort i j) = .buffer i j
  else π (.buffer i j) = prevPort i j ∧ π (nextPort i j) = .buffer i j

private theorem trackDirection_step (cyc : π.IsCycleOn Set.univ)
    (edge : ∀ v, Allowed occ v (π v)) (i : Fin k) (j : Fin h) (bit : Bool)
    (here : trackDirection π i j.castSucc bit)
    (options : trackDirection π i j.succ true ∨ trackDirection π i j.succ false) :
    trackDirection π i j.succ bit := by
  cases bit with
  | false =>
    rcases options with right | left
    · have dep : ∀ b, π (.port i j b) = portBuffer i j b := by
        intro b
        cases b
        · simpa [portBuffer] using (show _ ∧ _ from here).2
        · simpa [portBuffer] using (show _ ∧ _ from right).2
      exact (no_two_outgoing_buffers cyc edge i j dep).elim
    · exact left
  | true =>
    rcases options with right | left
    · exact right
    · have arr : ∀ b, π (portBuffer i j b) = .port i j b := by
        intro b
        cases b
        · simpa [portBuffer] using (show _ ∧ _ from here).1
        · simpa [portBuffer] using (show _ ∧ _ from left).1
      exact (no_two_incoming_buffers cyc edge i j arr).elim

private theorem trackDirections (cyc : π.IsCycleOn Set.univ)
    (edge : ∀ v, Allowed occ v (π v)) :
    ∃ x : Fin k → Bool, ∀ i t, trackDirection π i t (x i) := by
  classical
  have options (i : Fin k) (t : Fin (h + 1)) :
      trackDirection π i t true ∨ trackDirection π i t false :=
    buffer_directions π cyc edge i t
  let x (i : Fin k) := decide (trackDirection π i 0 true)
  refine ⟨x, fun i t => ?_⟩
  induction t using Fin.induction with
  | zero =>
    by_cases hi : trackDirection π i 0 true
    · simp [x, hi]
    · simpa [x, hi] using (options i 0).resolve_left hi
  | succ j ih =>
    exact trackDirection_step cyc edge i j (x i) ih (options i j.succ)

private theorem aligned_port_buffers {x : Fin k → Bool}
    (align : ∀ i t, trackDirection π i t (x i)) (i : Fin k) (j : Fin h) :
    π (portBuffer i j (!x i)) = .port i j (!x i) ∧
    π (.port i j (x i)) = portBuffer i j (x i) := by
  have left := align i j.castSucc
  have right := align i j.succ
  cases hx : x i <;> simp [trackDirection, hx] at left right <;> simp [portBuffer, left, right]

private theorem aligned_endpoint_buffers {x : Fin k → Bool}
    (align : ∀ i t, trackDirection π i t (x i)) (i : Fin k) :
    π (endpointBuffer i (x i)) = .endpoint i (x i) ∧
    π (.endpoint i (!x i)) = endpointBuffer i (!x i) := by
  have left := align i 0
  have right := align i (Fin.last h)
  cases hx : x i <;> simp [trackDirection, hx] at left right <;> simp [endpointBuffer, left, right]

private theorem aligned_ingress {x : Fin k → Bool} (cyc : π.IsCycleOn Set.univ)
    (edge : ∀ v, Allowed occ v (π v)) (align : ∀ i t, trackDirection π i t (x i))
    (i : Fin k) (j : Fin h) :
    π (.port i j (!x i)) =
      if (occ j).1 = i ∧ (occ j).2.2 = x i then .clause (occ j).2.1 else .port i j (x i) := by
  rcases (edge (.port i j (!x i))).from_port with hb | ⟨direct, hinactive⟩ | ⟨detour, hi, hb⟩
  · exact (cannot_return cyc i (aligned_port_buffers align i j).1 hb).elim
  · have h : ¬ ((occ j).1 = i ∧ (occ j).2.2 = x i) := by
      rintro ⟨hi, hb⟩
      rcases hinactive with hn | hn
      · exact hn hi
      · simp [hb] at hn
    simpa [h] using direct
  · have h : (occ j).1 = i ∧ (occ j).2.2 = x i := ⟨hi, by simpa using (congrArg Bool.not hb).symm⟩
    simpa [h] using detour

private theorem aligned_detour_exit {x : Fin k → Bool} (cyc : π.IsCycleOn Set.univ)
    (edge : ∀ v, Allowed occ v (π v)) (align : ∀ i t, trackDirection π i t (x i))
    (i : Fin k) (j : Fin h) (active : (occ j).1 = i ∧ (occ j).2.2 = x i) :
    π (.clause (occ j).2.1) = .port i j (x i) := by
  rcases (allowed_predecessor edge (.port i j (x i))).to_port with hb | ⟨cross, _⟩ | ⟨detour, _⟩
  · exact (cannot_return cyc i (aligned_port_buffers align i j).2
      (π.symm_apply_eq.mp hb).symm).elim
  · have depart := aligned_ingress cyc edge align i j
    rw [ite_eq_left active] at depart
    have he := (π.symm_apply_eq.mp cross).trans depart
    cases he
  · exact (π.symm_apply_eq.mp detour).symm

private theorem aligned_track_end {x : Fin k → Bool} (cyc : π.IsCycleOn Set.univ)
    (edge : ∀ v, Allowed occ v (π v)) (align : ∀ i t, trackDirection π i t (x i))
    (i : Fin k) :
    π (.sep i) = .endpoint i (!x i) ∧ π (.endpoint i (x i)) = .sep (finRotate k i) := by
  obtain ⟨arrive, depart⟩ := aligned_endpoint_buffers align i
  constructor
  · rcases (allowed_predecessor edge (.endpoint i (!x i))).to_endpoint with hb | hs
    · exact (cannot_return cyc i depart (π.symm_apply_eq.mp hb).symm).elim
    · exact (π.symm_apply_eq.mp hs).symm
  · exact (edge (.endpoint i (x i))).from_endpoint.resolve_left (cannot_return cyc i arrive)

private theorem aligned_exact {x : Fin k → Bool} (cyc : π.IsCycleOn Set.univ)
    (edge : ∀ v, Allowed occ v (π v)) (align : ∀ i t, trackDirection π i t (x i)) :
    Exact occ x := by
  intro a
  obtain ⟨j, hcl, hpred⟩ := allowed_to_clause_iff.mp (allowed_predecessor edge (.clause a))
  have toClause := (π.symm_apply_eq.mp hpred).symm
  have active : x (occ j).1 = (occ j).2.2 := by
    by_contra h
    have he : (!(occ j).2.2) = x (occ j).1 := by
      cases ha : (occ j).2.2 <;> cases hx : x (occ j).1 <;> simp_all
    rw [he, (aligned_port_buffers align (occ j).1 j).2] at toClause
    cases toClause
  refine ⟨j, ⟨hcl, active⟩, ?_⟩
  rintro s ⟨hs, hv⟩
  have from_s := aligned_ingress cyc edge align (occ s).1 s
  rw [ite_eq_left ⟨rfl, hv.symm⟩, hs] at from_s
  have he := π.injective (from_s.trans toClause.symm)
  exact (Vertex.port.inj he).2.1

private theorem read_aligned_cycle {x : Fin k → Bool} (cyc : π.IsCycleOn Set.univ)
    (edge : ∀ v, Allowed occ v (π v)) (align : ∀ i t, trackDirection π i t (x i))
    (exactly : Exact occ x) (v : Vertex k h c) : π v = nextVertex occ x exactly v := by
  cases v with
  | sep i => exact (aligned_track_end cyc edge align i).1
  | endpoint i b =>
    by_cases hb : b = x i
    · subst b
      simpa [nextVertex] using (aligned_track_end cyc edge align i).2
    · have he : b = !(x i) := by cases b <;> cases hx : x i <;> simp_all
      rw [nextVertex, ite_eq_right hb, he]
      exact (aligned_endpoint_buffers align i).2
  | buffer i j =>
    have atBuffer := align i j
    cases hi : x i <;> simp [trackDirection, hi] at atBuffer <;> simp [nextVertex, hi, atBuffer]
  | port i j b =>
    by_cases hb : b = x i
    · subst b
      simpa [nextVertex] using (aligned_port_buffers align i j).2
    · have he : b = !(x i) := by cases b <;> cases hx : x i <;> simp_all
      rw [he, nextVertex_ingress]
      exact aligned_ingress cyc edge align i j
  | clause a =>
    let j := chosen occ x exactly a
    obtain ⟨hcl, hv⟩ := chosen_spec occ x exactly a
    have he := aligned_detour_exit cyc edge align (occ j).1 j ⟨rfl, hv.symm⟩
    change π (.clause a) = .port (occ j).1 j (occ j).2.2
    simpa only [j, hcl, hv] using he

/-- Every allowed spanning cycle is precisely the traversal constructed from
an assignment satisfying every exact-one constraint. -/
theorem exists_exact_assignment (cyc : π.IsCycleOn Set.univ) (edge : ∀ v, Allowed occ v (π v)) :
    ∃ (x : Fin k → Bool) (hx : Exact occ x), π = cycleOfAssignment occ x hx := by
  obtain ⟨x, align⟩ := trackDirections cyc edge
  let hx := aligned_exact cyc edge align
  exact ⟨x, hx, Equiv.ext (read_aligned_cycle cyc edge align hx)⟩

/-- The outgoing arc at each separator recovers its track bit, so distinct
satisfying assignments give distinct tours. -/
theorem cycleOfAssignment_injective (occ : Fin h → Fin k × Fin c × Bool) :
    Function.Injective (fun x : {x : Fin k → Bool // Exact occ x} =>
      cycleOfAssignment occ x.val x.property) := by
  intro x y he
  apply Subtype.ext
  funext i
  have e := Equiv.congr_fun he (.sep i)
  have hb := (Vertex.endpoint.inj (show Vertex.endpoint (h := h) (c := c) i (!(x.val i)) =
    .endpoint i (!(y.val i)) from e)).2
  simpa using congrArg Bool.not hb

end HCGadget

end VPVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0010
section


-- SOURCE OAI.Computability.VPVNP.LivePublicExpr
section
/-!
# Length-only operands of the live instruction table

The physical reader supplies the input length, address width, bucket size and
word width. Literals belong to the fixed program. Arithmetic is performed on
natural numbers before packing each output as a word. `Fits` checks every
intermediate result, including inputs to division and logarithms.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace LiveProgram

/-- Public dimensions read by the live processor, comprising input length, site-address width,
bucket capacity, and RAM word width. -/
structure Geometry where
  /-- The physical input length in bits. -/
  n : ℕ
  /-- Bit width of the site address, so a group has two to this power sites. -/
  d : ℕ
  /-- The per-site RAM bucket capacity. -/
  H : ℕ
  /-- Bit width of a RAM word in this geometry. -/
  w : ℕ
  deriving DecidableEq, Repr

/-- Length expression formed from geometry parameters, literals, natural arithmetic, constant
division, binary logarithms, and powers of two. -/
inductive PublicExpr where
  | lit (v : ℕ)
  | n | d | H | w
  | add (a b : PublicExpr)
  | sub (a b : PublicExpr)
  | mul (a b : PublicExpr)
  | divConst (a : PublicExpr) (b : ℕ)
  | log2 (a : PublicExpr)
  | clog2 (a : PublicExpr)
  | pow2 (a : PublicExpr)
  deriving DecidableEq, Repr

namespace PublicExpr

/-- Evaluate a public expression in natural numbers, using truncated subtraction, floor
division, and the indicated floor or ceiling binary logarithm. -/
def eval (g : Geometry) : PublicExpr → ℕ
  | .lit v => v
  | .n => g.n
  | .d => g.d
  | .H => g.H
  | .w => g.w
  | .add a b => a.eval g + b.eval g
  | .sub a b => a.eval g - b.eval g
  | .mul a b => a.eval g * b.eval g
  | .divConst a b => a.eval g / b
  | .log2 a => Nat.log 2 (a.eval g)
  | .clog2 a => Nat.clog 2 (a.eval g)
  | .pow2 a => 2^(a.eval g)

/-- Bound on every intermediate register. The denominator of `divConst` is
also a program literal and must fit if division is performed with word arithmetic. -/
def Fits (g : Geometry) (bound : ℕ) (e : PublicExpr) : Prop :=
  e.eval g < bound ∧ match e with
  | .add a b | .sub a b | .mul a b => a.Fits g bound ∧ b.Fits g bound
  | .divConst a b => a.Fits g bound ∧ b < bound
  | .log2 a | .clog2 a | .pow2 a => a.Fits g bound
  | _ => True

/-- Fixed nonnegative integer powers use repeated multiplication. -/
def natPow (a : PublicExpr) : ℕ → PublicExpr
  | 0 => .lit 1
  | k+1 => .mul (natPow a k) a

@[simp] theorem eval_natPow (a : PublicExpr) (k : ℕ) (g : Geometry) :
    (a.natPow k).eval g = (a.eval g)^k := by
  induction k with
  | zero => simp [natPow, eval]
  | succ k ih => simp [natPow, eval, ih, Nat.pow_succ]

end PublicExpr
end LiveProgram

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.LeafBijection
section
/-!
# Matching terminal occurrences to query slots

The terminal word and the query have a label-preserving bijection of positions
exactly when they represent the same multiset. For a query with distinct labels
the bijection is unique.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseGrammar

/-- An assignment of every terminal occurrence to a distinct query slot with its label. -/
abbrev LeafBijection {V : Type*} {m : ℕ} (l : List V) (q : Fin m → V) :=
  { e : Fin l.length ≃ Fin m // ∀ i, l.get i = q (e i) }

namespace LeafBijection

private theorem exists_equiv_of_perm {V : Type*} {l r : List V} (h : l.Perm r) :
    ∃ e : Fin l.length ≃ Fin r.length, ∀ i, l.get i = r.get (e i) := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun _ => rfl⟩
  | @cons a l r _ ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨((finSuccEquiv l.length).trans (Equiv.optionCongr e)).trans
      (finSuccEquiv r.length).symm, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simpa using he j
  | swap a b l =>
    let z : Fin (l.length + 2) := 0
    let o : Fin (l.length + 2) := (0 : Fin (l.length + 1)).succ
    refine ⟨Equiv.swap z o, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · rw [show (0 : Fin (l.length + 2)) = z from rfl, Equiv.swap_apply_left]
      rfl
    · rw [show (0 : Fin (l.length + 1)).succ = o from rfl, Equiv.swap_apply_right]
      rfl
    · rw [Equiv.swap_apply_of_ne_of_ne (by simp [z]) (fun h => Fin.succ_ne_zero k (Fin.succ_inj.mp h))]
      rfl
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e, he⟩ := ih₁
    obtain ⟨f, hf⟩ := ih₂
    exact ⟨e.trans f, fun i => (he i).trans (hf (e i))⟩

/-- Assignments exist exactly for the multiset of terminals selected by the query. -/
theorem nonempty_iff {V : Type*} {m : ℕ} (l : List V) (q : Fin m → V) :
    Nonempty (LeafBijection l q) ↔
      (l : Multiset V) = (List.ofFn q : Multiset V) := by
  rw [Multiset.coe_eq_coe]
  constructor
  · rintro ⟨⟨e, he⟩⟩
    have hlen : l.length = m := by simpa using Fintype.card_congr e
    subst m
    have h : l.get = q ∘ e := funext he
    have hw : l = List.ofFn (q ∘ e) := (List.ofFn_get l).symm.trans (congrArg List.ofFn h)
    exact (congrArg (fun w => w.Perm (List.ofFn q)) hw).mpr (Equiv.Perm.ofFn_comp_perm e q)
  · intro h
    obtain ⟨e, he⟩ := exists_equiv_of_perm h
    refine ⟨⟨e.trans (finCongr List.length_ofFn), fun i => ?_⟩⟩
    exact (he i).trans (List.get_ofFn q (e i))

/-- Distinct query labels determine the assignment at every terminal occurrence. -/
theorem subsingleton_of_injective {V : Type*} {m : ℕ} (l : List V)
    {q : Fin m → V} (hq : Function.Injective q) : Subsingleton (LeafBijection l q) :=
  ⟨fun a b => Subtype.ext <| Equiv.ext fun i => hq ((a.2 i).symm.trans (b.2 i))⟩

end LeafBijection
end ParseGrammar

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.WireTensor
section
/-!
# Multipartite tensors and local restrictions

Finite coefficient arrays implement the restriction preorder of Section 2 of
*VP and VNP differ over every field*. Each party has its own finite basis. A
local restriction independently applies one matrix at each party. The ordinary
sum of arrays in the same bases differs from the direct sum, which uses separate
local coordinate blocks at every party.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v w w'

namespace WireTensor

/-- A scalar for every simultaneous choice of one basis index at each party. -/
abbrev Array (k : Type u) {J : Type v} (B : J → Type w) := ((j : J) → B j) → k

/-- A tensor given by its entries in a finite basis at each party. -/
structure Tensor (k : Type u) (J : Type v) where
  /-- The basis-index type for the tensor factor at each party. -/
  Basis : J → Type w
  finiteBasis : ∀ j, Fintype (Basis j)
  /-- The coefficients of the tensor in the specified product basis. -/
  coeff : Array k Basis

attribute [instance] Tensor.finiteBasis

variable {k : Type u} {J : Type v}

/-- Apply a linear map at each party, contracting its old index against the
corresponding column of the matrix. -/
noncomputable def applyLocal [Fintype J] [CommSemiring k] {B : J → Type*} {C : J → Type*}
    [∀ j, Fintype (B j)] (L : ∀ j, C j → B j → k) (T : Array k B) : Array k C := by
  classical exact fun c ↦ ∑ b, (∏ j, L j (c j) (b j)) * T b

/-- The tensor restriction preorder, oriented from supply to demand. -/
def Restricts [Fintype J] [CommSemiring k] (Y : Tensor.{u,v,w} k J) (X : Tensor.{u,v,w'} k J) : Prop :=
  ∃ L : ∀ j, X.Basis j → Y.Basis j → k, applyLocal L Y.coeff = X.coeff

/-- Product with parallel factors regrouped at each party. -/
def tensorProduct [Mul k] (T : Tensor.{u,v,w} k J) (U : Tensor.{u,v,w'} k J) : Tensor k J where
  Basis j := T.Basis j × U.Basis j
  finiteBasis _ := inferInstance
  coeff p := T.coeff (fun j ↦ (p j).1) * U.coeff (fun j ↦ (p j).2)

/-- The simple unit tensor with singleton bases. -/
def unit [One k] : Tensor.{u,v,w} k J where
  Basis _ := PUnit
  finiteBasis _ := inferInstance
  coeff _ := 1

/-- The all-parties equality tensor. -/
noncomputable def diagonal [Zero k] [One k] (I : Type w) [Fintype I] : Tensor k J where
  Basis _ := I
  finiteBasis _ := inferInstance
  coeff x := by classical exact if ∃ i, ∀ j, x j = i then 1 else 0

/-- The direct sum includes the first array in the left block and the second
array in the right block. The coefficient vanishes on every mixed block. -/
noncomputable def directSum [Fintype J] [CommSemiring k]
    (T : Tensor.{u,v,w} k J) (U : Tensor.{u,v,w'} k J) : Tensor k J where
  Basis j := T.Basis j ⊕ U.Basis j
  finiteBasis _ := inferInstance
  coeff := by
    classical
    exact applyLocal (fun _ i b ↦ if i = Sum.inl b then 1 else 0) T.coeff +
      applyLocal (fun _ i b ↦ if i = Sum.inr b then 1 else 0) U.coeff

/-- A wire has one endpoint index at `a`, one at `b`, and trivial factors at
other parties. The proof-indexed functions keep both local factors even when
the two endpoints coincide. -/
noncomputable def wire [Zero k] [One k] (a b : J) (I : Type w) [Fintype I] : Tensor k J where
  Basis j := (j = a → I) × (j = b → I)
  finiteBasis j := by classical exact inferInstance
  coeff x := by classical exact if (x a).1 rfl = (x b).2 rfl then 1 else 0

section Restrictions

variable [Fintype J] [CommSemiring k]

/-- Selecting one old coordinate at each party pulls back the coefficient array. -/
theorem applyLocal_pullback {B C : J → Type*} [∀ j, Fintype (B j)]
    [∀ j, DecidableEq (B j)] (f : ∀ j, C j → B j) (T : Array k B) :
    applyLocal (fun j c b ↦ if f j c = b then 1 else 0) T =
      fun c ↦ T (fun j ↦ f j (c j)) := by
  classical
  funext c
  simp [applyLocal, Fintype.prod_boole, ← funext_iff, ite_mul]

theorem applyLocal_id {B : J → Type*} [∀ j, Fintype (B j)] [∀ j, DecidableEq (B j)]
    (T : Array k B) :
    applyLocal (fun _ c b ↦ if c = b then 1 else 0) T = T :=
  applyLocal_pullback (fun _ ↦ id) T

/-- Composing two local restrictions multiplies the matrices at each party. -/
theorem applyLocal_comp {A B C : J → Type*} [∀ j, Fintype (A j)] [∀ j, Fintype (B j)]
    (M : ∀ j, C j → B j → k) (L : ∀ j, B j → A j → k) (T : Array k A) :
    applyLocal M (applyLocal L T) =
      applyLocal (fun j c a ↦ ∑ b, M j c b * L j b a) T := by
  classical
  funext c
  simp only [applyLocal, Fintype.prod_sum, Finset.prod_mul_distrib, Finset.mul_sum,
    Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

theorem Restricts.refl (T : Tensor k J) : Restricts T T := by
  classical
  exact ⟨_, applyLocal_id T.coeff⟩

theorem Restricts.trans {T U V : Tensor k J} (hTU : Restricts T U) (hUV : Restricts U V) :
    Restricts T V := by
  obtain ⟨L, hL⟩ := hTU
  obtain ⟨M, hM⟩ := hUV
  exact ⟨_, (applyLocal_comp M L T.coeff).symm.trans (by rw [hL, hM])⟩

/-- Relabeling the finite bases at every party gives mutual local restrictions. -/
theorem restricts_of_reindex {T U : Tensor k J} (e : ∀ j, U.Basis j ≃ T.Basis j)
    (h : ∀ c, U.coeff c = T.coeff (fun j ↦ e j (c j))) :
    Restricts T U ∧ Restricts U T := by
  classical
  constructor
  · exact ⟨_, (applyLocal_pullback (fun j ↦ e j) T.coeff).trans (funext h).symm⟩
  · refine ⟨_, (applyLocal_pullback (fun j ↦ (e j).symm) U.coeff).trans ?_⟩
    funext b
    simp [h]

end Restrictions

section Products

variable [Fintype J] [CommSemiring k]

/-- Independent restrictions of two tensors combine after the parallel local
factors are regrouped, by taking their Kronecker products at each party. -/
theorem Restricts.tensorProduct {T T' U U' : Tensor k J} (hT : Restricts T T')
    (hU : Restricts U U') : Restricts (tensorProduct T U) (tensorProduct T' U') := by
  classical
  obtain ⟨L, hL⟩ := hT
  obtain ⟨M, hM⟩ := hU
  refine ⟨fun j p q ↦ L j p.1 q.1 * M j p.2 q.2, ?_⟩
  funext c
  let f (b : ∀ j, T.Basis j) := (∏ j, L j (c j).1 (b j)) * T.coeff b
  let g (b : ∀ j, U.Basis j) := (∏ j, M j (c j).2 (b j)) * U.coeff b
  change (∑ b : ∀ j, T.Basis j × U.Basis j,
    (∏ j, L j (c j).1 (b j).1 * M j (c j).2 (b j).2) *
      (T.coeff (fun j ↦ (b j).1) * U.coeff (fun j ↦ (b j).2))) =
    T'.coeff (fun j ↦ (c j).1) * U'.coeff (fun j ↦ (c j).2)
  rw [← hL, ← hM]
  change _ = (∑ b, f b) * ∑ b, g b
  calc
    _ = ∑ p : (∀ j, T.Basis j) × (∀ j, U.Basis j), f p.1 * g p.2 := by
      apply Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow J T.Basis U.Basis)
      intro b
      rw [Finset.prod_mul_distrib, mul_mul_mul_comm]
      rfl
    _ = _ := by rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

end Products

section DirectSum
variable [Fintype J] [CommSemiring k]

/-- Coefficients on the first block of the direct sum. -/
theorem directSum_coeff_inl [Nonempty J] (T : Tensor.{u,v,w} k J) (U : Tensor.{u,v,w'} k J)
    (x : (j : J) → T.Basis j) :
    (directSum T U).coeff (fun j ↦ Sum.inl (x j)) = T.coeff x := by
  classical
  simp [directSum, applyLocal, Fintype.prod_boole, ← funext_iff, ite_mul]

/-- Coefficients on the second block of the direct sum. -/
theorem directSum_coeff_inr [Nonempty J] (T : Tensor.{u,v,w} k J) (U : Tensor.{u,v,w'} k J)
    (x : (j : J) → U.Basis j) :
    (directSum T U).coeff (fun j ↦ Sum.inr (x j)) = U.coeff x := by
  classical
  simp [directSum, applyLocal, Fintype.prod_boole, ← funext_iff, ite_mul]

/-- An entry using the left block at one party and the right block at another is zero. -/
theorem directSum_coeff_mixed (T : Tensor.{u,v,w} k J) (U : Tensor.{u,v,w'} k J)
    (x : (j : J) → T.Basis j ⊕ U.Basis j) {a b : J} {i : T.Basis a} {l : U.Basis b}
    (ha : x a = Sum.inl i) (hb : x b = Sum.inr l) :
    (directSum T U).coeff x = 0 := by
  classical
  have hleft (y : (j : J) → T.Basis j) : ¬ ∀ j, x j = Sum.inl (y j) := by
    intro h
    simpa [hb] using h b
  have hright (y : (j : J) → U.Basis j) : ¬ ∀ j, x j = Sum.inr (y j) := by
    intro h
    simpa [ha] using h a
  simp [directSum, applyLocal, Fintype.prod_boole, hleft, hright]

/-- A local map on a direct sum acts separately on the two blocks, after which
the resulting arrays are added in the ordinary sense. -/
theorem applyLocal_directSum {C : J → Type*} (T : Tensor.{u,v,w} k J)
    (U : Tensor.{u,v,w'} k J) (L : ∀ j, C j → (T.Basis j ⊕ U.Basis j) → k) :
    applyLocal L (directSum T U).coeff =
      applyLocal (fun j c b ↦ L j c (.inl b)) T.coeff +
      applyLocal (fun j c b ↦ L j c (.inr b)) U.coeff := by
  classical
  funext c
  simp only [directSum, applyLocal, Pi.add_apply, Fintype.prod_boole, ite_mul,
    one_mul, zero_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_ite, mul_zero]
  congr 1 <;> rw [Finset.sum_comm] <;> apply Finset.sum_congr rfl <;> intro x hx <;>
    simp [← funext_iff]

/-- Merging corresponding coordinates of the two blocks realizes the
ordinary sum as a restriction of the direct sum. -/
theorem directSum_restricts_add {B : J → Type w} [b : ∀ j, Fintype (B j)] (T U : Array k B) :
    Restricts (directSum (Tensor.mk B b T) (Tensor.mk B b U)) (Tensor.mk B b (T + U)) := by
  classical
  let L (j : J) (c : B j) (p : B j ⊕ B j) : k := if c = p.elim id id then 1 else 0
  refine ⟨L, ?_⟩
  refine (applyLocal_directSum (C := B) (Tensor.mk B b T) (Tensor.mk B b U) L).trans ?_
  change applyLocal (fun j (c x : B j) ↦ if c = x then 1 else 0) T +
      applyLocal (fun j (c x : B j) ↦ if c = x then 1 else 0) U = T + U
  funext c
  simp [applyLocal, Fintype.prod_boole, ← funext_iff, ite_mul]

end DirectSum

/-- Local restrictions on the two summands act independently on the corresponding
blocks at each party. -/
theorem directSum_restricts [Fintype J] [CommSemiring k]
    {T : Tensor k J} {U : Tensor k J} {T' : Tensor k J} {U' : Tensor k J} (hT : Restricts T T') (hU : Restricts U U') :
    Restricts (directSum T U) (directSum T' U') := by
  classical
  obtain ⟨L, hL⟩ := hT
  obtain ⟨M, hM⟩ := hU
  let K (j : J) (c : T'.Basis j ⊕ U'.Basis j) (b : T.Basis j ⊕ U.Basis j) : k :=
    match c, b with
    | .inl x, .inl y => L j x y
    | .inr x, .inr y => M j x y
    | _, _ => 0
  refine ⟨K, (applyLocal_directSum (C := fun j ↦ T'.Basis j ⊕ U'.Basis j) T U K).trans ?_⟩
  simp only [directSum, ← hL, ← hM, applyLocal_comp]
  congr 1
  · apply congrArg (fun m ↦ applyLocal m T.coeff)
    funext j c b
    cases c <;> simp [K, ite_mul]
  · apply congrArg (fun m ↦ applyLocal m U.coeff)
    funext j c b
    cases c <;> simp [K, ite_mul]

section Summand
variable [Fintype J] [CommSemiring k] [Nonempty J]

/-- Projection onto the first coordinate block restricts a direct sum to its first summand. -/
theorem directSum_restricts_left (T : Tensor.{u,v,w} k J) (U : Tensor.{u,v,w'} k J) :
    Restricts (directSum T U) T := by
  classical
  let L (j : J) (c : T.Basis j) : T.Basis j ⊕ U.Basis j → k :=
    Sum.elim (fun b ↦ if c = b then 1 else 0) (fun _ ↦ 0)
  refine ⟨L, (applyLocal_directSum (C := T.Basis) T U L).trans ?_⟩
  change applyLocal (fun j (c x : T.Basis j) ↦ if c = x then 1 else 0) T.coeff +
      applyLocal (fun _ _ _ ↦ 0) U.coeff = T.coeff
  funext c
  simp [applyLocal, Fintype.prod_boole, ← funext_iff, ite_mul]

/-- Projection onto the second coordinate block restricts a direct sum to its second summand. -/
theorem directSum_restricts_right (T : Tensor.{u,v,w} k J) (U : Tensor.{u,v,w'} k J) :
    Restricts (directSum T U) U := by
  classical
  let L (j : J) (c : U.Basis j) : T.Basis j ⊕ U.Basis j → k :=
    Sum.elim (fun _ ↦ 0) (fun b ↦ if c = b then 1 else 0)
  refine ⟨L, (applyLocal_directSum (C := U.Basis) T U L).trans ?_⟩
  change applyLocal (fun _ _ _ ↦ 0) T.coeff +
      applyLocal (fun j (c x : U.Basis j) ↦ if c = x then 1 else 0) U.coeff = U.coeff
  funext c
  simp [applyLocal, Fintype.prod_boole, ← funext_iff, ite_mul]

end Summand

/-- Move the factors indexed by `R` to the prescribed parties, grouping all
factors at the same party into one local basis. -/
noncomputable def placedTensor {R : Type*} [Fintype R] (place : R → J) (B : R → Type w)
    [∀ r, Fintype (B r)] (T : Array k B) : Tensor k J where
  Basis j := (r : R) → j = place r → B r
  finiteBasis _ := by classical exact inferInstance
  coeff x := T (fun r ↦ x (place r) r rfl)

/-- The tensor enforcing equality of the indices at both ends of every edge.
The local basis lists its incoming and outgoing endpoint indices separately. -/
noncomputable def wireNetwork [CommSemiring k] {E : Type*} [Fintype E]
    (a b : E → J) (I : E → Type w) [∀ e, Fintype (I e)] : Tensor k J where
  Basis j := ((e : E) → j = a e → I e) × ((e : E) → j = b e → I e)
  finiteBasis _ := by classical exact inferInstance
  coeff x := by classical exact ∏ e, if (x (a e)).1 e rfl = (x (b e)).2 e rfl then 1 else 0

/-- Encode a global assignment of indices to edges as the local half-wire
assignments at a party. This is the point on the diagonal of the wire tensor. -/
def edgeAssignment {E : Type*} (a b : E → J) {I : E → Type w} (x : (e : E) → I e) (j : J) :
    ((e : E) → j = a e → I e) × ((e : E) → j = b e → I e) :=
  ⟨fun e _ ↦ x e, fun e _ ↦ x e⟩

private def endpointEquiv {E : Type*} (a b : E → J) (I : E → Type w) :
    (((e : E) → I e) × ((e : E) → I e)) ≃
      ((j : J) → ((e : E) → j = a e → I e) × ((e : E) → j = b e → I e)) where
  toFun xy _ := ⟨fun e _ ↦ xy.1 e, fun e _ ↦ xy.2 e⟩
  invFun x := ⟨fun e ↦ (x (a e)).1 e rfl, fun e ↦ (x (b e)).2 e rfl⟩
  left_inv _ := rfl
  right_inv x := by
    funext j
    apply Prod.ext
    · funext e h
      subst j
      rfl
    · funext e h
      subst j
      rfl

open scoped Classical in
/-- Contraction of the equality network leaves exactly one sum per edge,
including when there are parallel edges or repeated parties. -/
theorem applyLocal_wireNetwork [Fintype J] [CommSemiring k] {E : Type*} [Fintype E]
    (a b : E → J) (I : E → Type w) [∀ e, Fintype (I e)] {C : J → Type*}
    (L : ∀ j, C j → (wireNetwork (k := k) a b I).Basis j → k) (c : (j : J) → C j) :
    applyLocal L (wireNetwork a b I).coeff c =
      ∑ x : (e : E) → I e, ∏ j, L j (c j) (edgeAssignment a b x j) := by
  classical
  unfold applyLocal
  let f := fun z : (j : J) → (wireNetwork (k := k) a b I).Basis j ↦
    (∏ j, L j (c j) (z j)) * (wireNetwork (k := k) a b I).coeff z
  change (∑ z, f z) = _
  calc
    _ = ∑ xy, f (endpointEquiv a b I xy) := ((endpointEquiv a b I).sum_comp f).symm
    _ = _ := ?_
  dsimp only [f]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  simp [wireNetwork, endpointEquiv, Fintype.prod_boole, ← funext_iff, mul_ite, edgeAssignment]

end WireTensor

namespace WireTensor

variable {k : Type u} {J : Type v} [Fintype J] [Nonempty J]

/-- A nonzero coefficient gives a restriction to the unit tensor. Each party
selects its coordinate, and one party divides by the selected coefficient. -/
theorem restricts_unit_of_ne_zero [Field k] (T : Tensor.{u,v,w} k J) (hT : T.coeff ≠ 0) :
    Restricts T (unit.{u,v,0} (k := k) (J := J)) := by
  classical
  obtain ⟨p, hp⟩ : ∃ p, T.coeff p ≠ 0 :=
    Classical.not_forall.mp (fun h ↦ hT (funext h))
  let a : J := Classical.choice inferInstance
  let L (j : J) (_ : PUnit) (i : T.Basis j) : k :=
    if i = p j then (if j = a then (T.coeff p)⁻¹ else 1) else 0
  refine ⟨L, ?_⟩
  funext c
  change (∑ b : (j : J) → T.Basis j, (∏ j, L j (c j) (b j)) * T.coeff b) = 1
  rw [Finset.sum_eq_single p]
  · simpa [L, Finset.prod_ite_eq'] using inv_mul_cancel₀ hp
  · intro b _ hbp
    obtain ⟨j, hj⟩ : ∃ j, b j ≠ p j := Classical.not_forall.mp (fun h ↦ hbp (funext h))
    have hprod : (∏ j, L j (c j) (b j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [L, hj])
    rw [hprod, zero_mul]
  · simp

/-- The diagonal indexed by all tuples of basis coordinates restricts to
the tensor, giving the product of the local dimensions as a rank bound.
One party contributes the selected coefficient, and all parties check their
component of the tuple. -/
theorem diagonal_restricts_of_card [CommSemiring k] (T : Tensor.{u,v,w} k J) :
    Restricts (diagonal (Fin (∏ j, Fintype.card (T.Basis j)))) T := by
  classical
  let I := Fin (∏ j, Fintype.card (T.Basis j))
  let e : ((j : J) → T.Basis j) ≃ I := Fintype.equivFinOfCardEq Fintype.card_pi
  let a : J := Classical.choice inferInstance
  let L (j : J) (i : T.Basis j) (s : I) : k :=
    if i = e.symm s j then (if j = a then T.coeff (e.symm s) else 1) else 0
  refine ⟨L, ?_⟩
  funext p
  simp only [applyLocal, diagonal]
  rw [Finset.sum_eq_single (fun _ ↦ e p)]
  · simp [L, Finset.prod_ite_eq']
  · intro x _ hx
    split_ifs with hdiag
    · obtain ⟨s, hs⟩ := hdiag
      obtain ⟨j, hj⟩ : ∃ j, p j ≠ e.symm s j := by
        apply Classical.not_forall.mp
        intro he
        have hep : e p = s := by rw [funext he, e.apply_symm_apply]
        exact hx (funext (fun i ↦ (hs i).trans hep.symm))
      have hprod : (∏ j, L j (p j) (x j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [L, hs j, hj])
      rw [hprod, zero_mul]
    · simp
  · intro h
    exact (h (Finset.mem_univ _)).elim

end WireTensor

namespace WireTensor

private theorem nonpos_of_nat_mul_bounded {x C : ℝ} (h : ∀ m : ℕ, (m : ℝ) * x ≤ C) :
    x ≤ 0 := by
  by_contra! hx
  obtain ⟨m, hm⟩ := exists_nat_gt (C / x)
  exact (not_lt_of_ge (h m)) ((div_lt_iff₀ hx).mp hm)

/-- In Section 2.1, the monotonicity and multiplicativity of the value on
integer-dimensional wires force the power law. For each power of `q`, compare
the adjacent powers of two and then apply the same comparison to their images. -/
theorem monotone_dimension_power_law (f : ℕ →* ℝ) (hf : Monotone f) {q : ℕ} (hq : 0 < q) :
    f q = (q : ℝ) ^ (Real.log (f 2) / Real.log 2) := by
  have hf_one (i : ℕ) (hi : 0 < i) : 1 ≤ f i := by
    simpa using hf (show 1 ≤ i from hi)
  have hf_pos (i : ℕ) (hi : 0 < i) : 0 < f i := zero_lt_one.trans_le (hf_one i hi)
  have hb : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd : 0 ≤ Real.log (f 2) := Real.log_nonneg (hf_one _ (by decide))
  have hlog {i j : ℕ} (hi : 0 < i) (hij : i ≤ j) : Real.log i ≤ Real.log j :=
    Real.log_le_log (by exact_mod_cast hi) (by exact_mod_cast hij)
  have hbounds (m : ℕ) :
      (m : ℝ) * (Real.log (f q) * Real.log 2 - Real.log q * Real.log (f 2)) ≤
          Real.log (f 2) * Real.log 2 ∧
      (m : ℝ) * (Real.log q * Real.log (f 2) - Real.log (f q) * Real.log 2) ≤
          Real.log (f 2) * Real.log 2 := by
    let r := Nat.log 2 (q ^ m)
    have hlo : 2 ^ r ≤ q ^ m := Nat.pow_log_le_self 2 (pow_ne_zero _ hq.ne')
    have hhi : q ^ m ≤ 2 ^ r.succ := (Nat.lt_pow_succ_log_self (by decide) _).le
    have hlo_log := hlog (by positivity) hlo
    have hhi_log := hlog (pow_pos hq _) hhi
    have hlo_image := Real.log_le_log (hf_pos _ (by positivity)) (hf hlo)
    have hhi_image := Real.log_le_log (hf_pos _ (pow_pos hq _)) (hf hhi)
    simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_succ] at hlo_log hhi_log
    simp only [map_pow, Real.log_pow, Nat.cast_succ] at hlo_image hhi_image
    constructor
    · linarith only [mul_le_mul_of_nonneg_right hhi_image hb.le,
        mul_le_mul_of_nonneg_right hlo_log hd]
    · linarith only [mul_le_mul_of_nonneg_right hlo_image hb.le,
        mul_le_mul_of_nonneg_right hhi_log hd]
  have hcross : Real.log (f q) * Real.log 2 = Real.log q * Real.log (f 2) :=
    le_antisymm (sub_nonpos.mp (nonpos_of_nat_mul_bounded fun m ↦ (hbounds m).1))
      (sub_nonpos.mp (nonpos_of_nat_mul_bounded fun m ↦ (hbounds m).2))
  rw [Real.rpow_def_of_pos (by exact_mod_cast hq), ← Real.exp_log (hf_pos q hq)]
  congr 1
  calc
    Real.log (f q) = (Real.log q * Real.log (f 2)) / Real.log 2 :=
      (eq_div_iff hb.ne').mpr hcross
    _ = _ := by ring


section WireArithmetic

variable {k : Type u} {J : Type v}

section Wires

variable [Fintype J] [CommSemiring k]

/-- Swapping the endpoints of a wire permutes the local bases. -/
theorem wire_swap (a b : J) (I : Type*) [Fintype I] :
    Restricts (wire (k := k) a b I) (wire b a I) ∧
      Restricts (wire (k := k) b a I) (wire a b I) := by
  classical
  apply restricts_of_reindex (fun _ ↦ Equiv.prodComm _ _)
  intro z
  change (if (z b).1 rfl = (z a).2 rfl then (1 : k) else 0) =
    if (z a).2 rfl = (z b).1 rfl then 1 else 0
  rw [@eq_comm _ ((z b).1 rfl) ((z a).2 rfl)]

/-- A wire on a smaller index set is obtained by coordinate selection at its endpoints. -/
theorem wire_restricts_of_embedding (a b : J) {I K : Type*} [Fintype I] [Fintype K]
    (e : I ↪ K) : Restricts (wire (k := k) a b K) (wire a b I) := by
  classical
  let f (j : J) (z : (j = a → I) × (j = b → I)) :
      (j = a → K) × (j = b → K) := (e ∘ z.1, e ∘ z.2)
  refine ⟨_, (applyLocal_pullback f (wire (k := k) a b K).coeff).trans ?_⟩
  funext z
  simp [wire, f]

theorem wire_restricts_of_le (a b : J) {m n : ℕ} (h : m ≤ n) :
    Restricts (wire (k := k) a b (Fin n)) (wire a b (Fin m)) :=
  wire_restricts_of_embedding a b (Fin.castLEEmb h)

/-- The two coordinate components of an ordered pair give the two parallel wires. -/
theorem wire_tensorProduct (a b : J) (I K : Type*) [Fintype I] [Fintype K] :
    Restricts (wire (k := k) a b (I × K)) (tensorProduct (wire a b I) (wire a b K)) ∧
      Restricts (tensorProduct (wire (k := k) a b I) (wire a b K)) (wire a b (I × K)) := by
  classical
  let e (j : J) :
      ((j = a → I) × (j = b → I)) × ((j = a → K) × (j = b → K)) ≃
        ((j = a → I × K) × (j = b → I × K)) :=
    { toFun := fun z ↦ (fun h ↦ (z.1.1 h, z.2.1 h), fun h ↦ (z.1.2 h, z.2.2 h))
      invFun := fun z ↦ ((fun h ↦ (z.1 h).1, fun h ↦ (z.2 h).1),
                         (fun h ↦ (z.1 h).2, fun h ↦ (z.2 h).2))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  apply restricts_of_reindex e
  intro z
  have he : (e a (z a)).1 rfl = (e b (z b)).2 rfl ↔
      (z a).1.1 rfl = (z b).1.2 rfl ∧ (z a).2.1 rfl = (z b).2.2 rfl :=
    Prod.mk.injEq _ _ _ _ |>.to_iff
  simp only [wire, tensorProduct]
  split_ifs <;> simp_all <;> contradiction

/-- Sending each copy of the unit to the matching pair of endpoint basis
vectors produces a wire of the same dimension. -/
theorem diagonal_restricts_wire (a b : J) (I : Type*) [Fintype I] :
    Restricts (diagonal (k := k) I) (wire a b I) := by
  classical
  let L (j : J) (z : (j = a → I) × (j = b → I)) (i : I) : k :=
    if (∀ h, z.1 h = i) ∧ (∀ h, z.2 h = i) then 1 else 0
  refine ⟨L, ?_⟩
  funext z
  simp only [applyLocal, diagonal, wire, L, Fintype.prod_boole]
  rw [Finset.sum_eq_single (fun _ ↦ (z a).1 rfl)]
  · have he : (∀ j, (∀ h : j = a, (z j).1 h = (z a).1 rfl) ∧
                (∀ h : j = b, (z j).2 h = (z a).1 rfl)) ↔ (z a).1 rfl = (z b).2 rfl := by
      constructor
      · exact fun h ↦ ((h b).2 rfl).symm
      · intro h j
        exact ⟨by rintro rfl; rfl, by rintro rfl; exact h.symm⟩
    have hc : ∃ i : I, ∀ _ : J, (z a).1 rfl = i := ⟨_, fun _ ↦ rfl⟩
    simp only [hc, ite_true, mul_one, he]
  · intro x _ hx
    split_ifs with hloc hdiag
    · obtain ⟨i, hi⟩ := hdiag
      exact False.elim (hx (funext (fun j ↦ (hi j).trans ((hi a).symm.trans ((hloc a).1 rfl).symm))))
    all_goals simp
  · intro h
    exact (h (Finset.mem_univ _)).elim

end Wires

section UnitWires

variable [Fintype J] [CommSemiring k]

/-- A one-dimensional wire is the simple unit, including when its endpoints coincide. -/
theorem wire_one (a b : J) :
    Restricts (unit.{u,v,0} (k := k) (J := J)) (wire a b (Fin 1)) ∧
      Restricts (wire (k := k) a b (Fin 1)) unit.{u,v,0} := by
  classical
  let (j : J) : Unique ((j = a → Fin 1) × (j = b → Fin 1)) :=
    uniqueOfSubsingleton (fun _ ↦ 0, fun _ ↦ 0)
  apply restricts_of_reindex (fun j ↦ Equiv.equivPUnit ((j = a → Fin 1) × (j = b → Fin 1)))
  intro z
  simp [wire, unit, Subsingleton.elim ((z a).1 rfl) ((z b).2 rfl)]

/-- A loop carries both endpoint indices at a single party, so its Kronecker
delta can be created by a linear map from that party's one-dimensional leg. -/
theorem unit_restricts_loop (a : J) (I : Type*) [Fintype I] :
    Restricts (unit.{u,v,0} (k := k) (J := J)) (wire a a I) := by
  classical
  let L (j : J) (z : (j = a → I) × (j = a → I)) (_ : PUnit) : k :=
    if ∀ h, z.1 h = z.2 h then 1 else 0
  refine ⟨L, ?_⟩
  funext z
  have he : (∀ j, ∀ h : j = a, (z j).1 h = (z j).2 h) ↔ (z a).1 rfl = (z a).2 rfl :=
    ⟨fun h ↦ h a rfl, fun h _ eq ↦ by subst eq; exact h⟩
  change (∑ x : J → PUnit, (∏ j, L j (z j) (x j)) * 1) = _
  rw [Fintype.sum_unique]
  simp [wire, L, Fintype.prod_boole, he]

end UnitWires

/-- Contracting the common endpoint of two wires produces the wire between
their outside endpoints. This works even when some of the three parties coincide. -/
theorem restricts_wire_triangle [Fintype J] [CommSemiring k] (a b c : J)
    (I : Type w) [Fintype I] :
    Restricts (tensorProduct (wire (k := k) a b I) (wire b c I)) (wire a c I) := by
  classical
  let ok (j : J) (z : (wire (k := k) a c I).Basis j)
      (y : (tensorProduct (wire (k := k) a b I) (wire b c I)).Basis j) : Prop :=
    (∀ h : j = a, z.1 h = y.1.1 h) ∧ (∀ h : j = b, y.1.2 h = y.2.1 h) ∧
      (∀ h : j = c, z.2 h = y.2.2 h)
  refine ⟨fun j z y ↦ if ok j z y then 1 else 0, ?_⟩
  funext z
  let y₀ (j : J) : (tensorProduct (wire (k := k) a b I) (wire b c I)).Basis j :=
    ((fun _ ↦ (z a).1 rfl, fun _ ↦ (z a).1 rfl),
     (fun _ ↦ (z c).2 rfl, fun _ ↦ (z c).2 rfl))
  have hok : (∀ j, ok j (z j) (y₀ j)) ↔ (z a).1 rfl = (z c).2 rfl := by
    refine ⟨fun h ↦ (h b).2.1 rfl, fun h j ↦ ⟨?_, ?_, ?_⟩⟩
    · rintro rfl
      rfl
    · rintro rfl
      exact h
    · rintro rfl
      rfl
  have uniqueY (y : ∀ j, (tensorProduct (wire (k := k) a b I) (wire b c I)).Basis j)
      (h : ∀ j, ok j (z j) (y j))
      (hl : (y a).1.1 rfl = (y b).1.2 rfl) (hr : (y b).2.1 rfl = (y c).2.2 rfl) :
      y = y₀ := by
    funext j
    apply Prod.ext
    · apply Prod.ext
      · funext hj
        subst j
        exact ((h a).1 rfl).symm
      · funext hj
        subst j
        exact hl.symm.trans ((h a).1 rfl).symm
    · apply Prod.ext
      · funext hj
        subst j
        exact hr.trans ((h c).2.2 rfl).symm
      · funext hj
        subst j
        exact ((h c).2.2 rfl).symm
  have product (y : ∀ j, (tensorProduct (wire (k := k) a b I) (wire b c I)).Basis j) :
      (∏ j, if ok j (z j) (y j) then (1 : k) else 0) =
        if ∀ j, ok j (z j) (y j) then 1 else 0 := Fintype.prod_boole (p := fun j ↦ ok j (z j) (y j))
  rw [applyLocal, Finset.sum_eq_single y₀]
  · rw [product, if_congr hok (rfl : (1 : k) = 1) (rfl : (0 : k) = 0)]
    simp [tensorProduct, wire, y₀]
  · intro y _ hy
    rw [product]
    simp only [tensorProduct, wire]
    split_ifs with h hl hr <;> simp only [zero_mul, mul_zero, one_mul]
    exact (hy (uniqueY y h hl hr)).elim
  · simp

end WireArithmetic

end WireTensor


universe z

namespace WireTensor

variable {k J R : Type*} [CommSemiring k] [Fintype J] [Fintype R]

/-- The extra edge in `Option R` carries the factorization index. -/
def cutBasis (B : R → Type z) (K : Type z) : Option R → Type z
  | none => K
  | some r => B r

instance cutBasisFintype (B : R → Type z) (K : Type z) [∀ r, Fintype (B r)] [Fintype K]
    (e : Option R) : Fintype (cutBasis B K e) := by
  cases e with
  | none => exact inferInstanceAs (Fintype K)
  | some r => exact inferInstanceAs (Fintype (B r))

/-- The terminals feed into the center on their own side. The remaining edge
carries the common matrix-factorization index from the first center to the second. -/
def cutSource (place : R → J) (center : Bool → J) : Option R → J
  | none => center false
  | some r => place r

/-- Send each routed wire to the center on its selected side of the cut, and the auxiliary wire
to the true-side center. -/
def cutTarget (side : R → Bool) (center : Bool → J) : Option R → J
  | none => center true
  | some r => center (side r)

private theorem prod_at [DecidableEq J] (a : J) (f : ∀ j, j = a → k) :
    ∏ j, (if h : j = a then f j h else 1) = f a rfl := by
  rw [Finset.prod_eq_single a]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

private def cutBasisEquiv (B : R → Type z) (K : Type z) :
    K × ((r : R) → B r) ≃ ((e : Option R) → cutBasis B K e) where
  toFun p | none => p.1 | some r => p.2 r
  invFun x := (x none, fun r ↦ x (some r))
  left_inv _ := rfl
  right_inv x := by funext e; cases e <;> rfl

open scoped Classical in
/-- Any matrix factorization across a cut of the terminal roles can be realized
by terminal-to-center wires plus a rank wire between the two centers. Roles and
centers may coincide as parties. Used for both shifted cuts in Lemma 3.2. -/
theorem cutFactorization_restricts (place : R → J) (side : R → Bool) (center : Bool → J)
    (B : R → Type z) [∀ r, Fintype (B r)] (K : Type z) [Fintype K]
    (F : ((r : R) → side r = false → B r) → K → k)
    (G : ((r : R) → side r = true → B r) → K → k) :
    Restricts (wireNetwork (cutSource place center) (cutTarget side center) (cutBasis B K))
      (placedTensor place B (fun x ↦ ∑ z, F (fun r _ ↦ x r) z * G (fun r _ ↦ x r) z)) := by
  classical
  let _ : DecidableEq (Option R) := Classical.decEq _
  let a := cutSource place center
  let b := cutTarget side center
  let I := cutBasis B K
  let L (j : J) (u : (r : R) → j = place r → B r)
      (w : (wireNetwork (k := k) a b I).Basis j) : k :=
    (∏ r, if h : j = place r then (if u r h = w.1 (some r) h then (1 : k) else 0) else 1) *
    (if h : j = center false then
      F (fun r hr ↦ w.2 (some r) (h.trans (congrArg center hr).symm)) (w.1 none h) else 1) *
    (if h : j = center true then
      G (fun r hr ↦ w.2 (some r) (h.trans (congrArg center hr).symm)) (w.2 none h) else 1)
  refine ⟨L, ?_⟩
  funext u
  refine (applyLocal_wireNetwork a b I L u).trans ?_
  let f := fun x : (e : Option R) → I e ↦ ∏ j, L j (u j) (edgeAssignment a b x j)
  change (∑ x, f x) = _
  calc
    _ = ∑ p, f (cutBasisEquiv B K p) := ((cutBasisEquiv B K).sum_comp f).symm
    _ = _ := ?_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  let out := fun r ↦ u (place r) r rfl
  have hp (x : (r : R) → B r) : f (cutBasisEquiv B K (z, x)) =
      (if out = x then 1 else 0) * F (fun r _ ↦ x r) z * G (fun r _ ↦ x r) z := by
    dsimp only [f, L, edgeAssignment, cutBasisEquiv, Equiv.coe_fn_mk]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_comm]
    simp_rw [prod_at]
    simp [Fintype.prod_boole, out, ← funext_iff]
  change (∑ x, f (cutBasisEquiv B K (z, x))) = _
  simp_rw [hp]
  simp [ite_mul, out]

end WireTensor

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.WireSpectrum
section
/-!
# Spectral points on finite multipartite tensors

A spectral point of Section 2 of *VP and VNP differ over every field* is a
nonnegative, normalized, additive and multiplicative function that is monotone
under local linear restriction. This presentation uses coefficient arrays and
derives invariance under mutual restrictions from monotonicity.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v
open scoped NNReal

namespace WireTensor

/-- A spectral point on finite multipartite tensors over `k`. -/
structure SpectralPoint (k : Type u) (J : Type v) [Field k] [Fintype J] where
  /-- The nonnegative real value assigned to each tensor by this point of the asymptotic
  spectrum. -/
  value : Tensor.{u,v,0} k J → ℝ≥0
  monotone {Y X} : Restricts Y X → value X ≤ value Y
  value_unit : value unit = 1
  value_zero (T) : T.coeff = 0 → value T = 0
  value_directSum (T U) : value (directSum T U) = value T + value U
  value_tensorProduct (T U) : value (tensorProduct T U) = value T * value U

section Diagonals

variable {k : Type u} {J : Type v} [Field k] [Fintype J]

/-- A bijection of labels gives mutual restrictions between the diagonals. -/
theorem diagonal_reindex_mutual {I K : Type} [Fintype I] [Fintype K] (e : I ≃ K) :
    Restricts (diagonal (k := k) (J := J) I) (diagonal K) ∧
      Restricts (diagonal (k := k) (J := J) K) (diagonal I) := by
  apply restricts_of_reindex (fun _ ↦ e.symm)
  intro x
  change J → K at x
  have h : (∃ i : K, ∀ j, x j = i) ↔ (∃ i : I, ∀ j, e.symm (x j) = i) := by
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨e.symm i, fun j ↦ congrArg e.symm (hi j)⟩
    · rintro ⟨i, hi⟩
      exact ⟨e i, fun j ↦ (e.apply_symm_apply (x j)).symm.trans (congrArg e (hi j))⟩
  simp only [diagonal]
  split_ifs <;> tauto

private theorem diagonal_sum_coeff [Nonempty J] {I K : Type} [Fintype I] [Fintype K]
    (x : J → I ⊕ K) :
    (directSum (diagonal I) (diagonal K)).coeff x = (diagonal (k := k) (I ⊕ K)).coeff x := by
  classical
  by_cases h : ∃ i, ∀ j, x j = i
  · obtain ⟨i | i, hi⟩ := h
    · have hx : x = fun _ ↦ Sum.inl i := funext hi
      rw [hx]
      exact (directSum_coeff_inl (diagonal I) (diagonal K) (fun _ ↦ i)).trans (by simp [diagonal])
    · have hx : x = fun _ ↦ Sum.inr i := funext hi
      rw [hx]
      exact (directSum_coeff_inr (diagonal I) (diagonal K) (fun _ ↦ i)).trans (by simp [diagonal])
  · simp only [directSum, Pi.add_apply, applyLocal, diagonal, Fintype.prod_boole, h, ↓reduceIte]
    calc
      _ = (0 : k) + 0 := by
        apply congrArg₂ (· + ·)
        all_goals
          apply Finset.sum_eq_zero
          intro y _
          split_ifs with hy ha
          · obtain ⟨a, ha⟩ := ha
            exact False.elim (h ⟨_, fun j ↦ by rw [hy j, ha j]⟩)
          all_goals simp
      _ = _ := by simp

/-- The diagonal on a disjoint union and the direct sum of the diagonals have
the same coefficients in the sum basis. -/
theorem diagonal_sum_mutual [Nonempty J] (I K : Type) [Fintype I] [Fintype K] :
    Restricts (diagonal (k := k) (J := J) (I ⊕ K)) (directSum (diagonal I) (diagonal K)) ∧
      Restricts (directSum (diagonal (k := k) (J := J) I) (diagonal K)) (diagonal (I ⊕ K)) :=
  restricts_of_reindex (fun _ ↦ Equiv.refl _) diagonal_sum_coeff

/-- A one-dimensional diagonal is mutually restrictable with the unit. -/
theorem diagonal_unit_mutual :
    Restricts (diagonal (k := k) (J := J) (Fin 1)) unit.{u,v,0} ∧
      Restricts (unit.{u,v,0} (k := k) (J := J)) (diagonal (Fin 1)) := by
  apply restricts_of_reindex (fun _ ↦ Equiv.ofUnique PUnit (Fin 1))
  intro x
  have h : ∃ i : Fin 1, ∀ j : J, Equiv.ofUnique PUnit (Fin 1) (x j) = i :=
    ⟨0, fun _ ↦ Subsingleton.elim _ _⟩
  simp only [unit, diagonal]
  split_ifs <;> tauto

end Diagonals

namespace SpectralPoint

variable {k : Type u} {J : Type v} [Field k] [Fintype J] (F : SpectralPoint k J)

/-- Mutual restrictions give equal spectral values. -/
theorem value_eq_of_mutual {T U : Tensor.{u,v,0} k J} (h : Restricts T U ∧ Restricts U T) :
    F.value T = F.value U := le_antisymm (F.monotone h.2) (F.monotone h.1)

/-- Ordinary addition of arrays in common bases is subadditive at a spectral point. -/
theorem value_add_le {B : J → Type} [b : ∀ j, Fintype (B j)] (T U : Array k B) :
    F.value (.mk B b (T + U)) ≤ F.value (.mk B b T) + F.value (.mk B b U) :=
  (F.monotone (directSum_restricts_add T U)).trans_eq (F.value_directSum _ _)

/-- The unit restriction bounds each nonzero tensor's spectral value from below. -/
theorem one_le_value [Nonempty J] (T : Tensor.{u,v,0} k J) (hT : T.coeff ≠ 0) :
    1 ≤ F.value T := F.value_unit.symm.le.trans (F.monotone (restricts_unit_of_ne_zero T hT))


/-- Subadditivity for finite ordinary sums in common bases. -/
theorem value_sum_le {B : J → Type} [b : ∀ j, Fintype (B j)] {ι : Type*}
    (s : Finset ι) (T : ι → Array k B) :
    F.value (.mk B b (∑ i ∈ s, T i)) ≤ ∑ i ∈ s, F.value (.mk B b (T i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (F.value_zero _ rfl).le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (F.value_add_le _ _).trans (add_le_add_right ih _)

/-- Changing the finite index set of a diagonal by a bijection preserves its value. -/
theorem value_diagonal_congr {I K : Type} [Fintype I] [Fintype K] (e : I ≃ K) :
    F.value (diagonal I) = F.value (diagonal K) :=
  F.value_eq_of_mutual (diagonal_reindex_mutual e)

/-- The diagonal indexed by a disjoint union is the direct sum of its two diagonals. -/
theorem value_diagonal_sum [Nonempty J] (I K : Type) [Fintype I] [Fintype K] :
    F.value (diagonal (I ⊕ K)) = F.value (diagonal I) + F.value (diagonal K) :=
  (F.value_eq_of_mutual (diagonal_sum_mutual I K)).trans (F.value_directSum _ _)

private theorem value_diagonal_one : F.value (diagonal (Fin 1)) = 1 :=
  (F.value_eq_of_mutual diagonal_unit_mutual).trans F.value_unit

/-- Every spectral point has value `n` on the `n`-dimensional all-parties diagonal. -/
theorem value_diagonal_fin [Nonempty J] (n : ℕ) : F.value (diagonal (Fin n)) = n := by
  induction n with
  | zero =>
    rw [Nat.cast_zero]
    apply F.value_zero
    funext x
    simp [diagonal]
  | succ n ih =>
    calc
      F.value (diagonal (Fin (n + 1))) = F.value (diagonal (Fin n ⊕ Fin 1)) :=
        (F.value_diagonal_congr finSumFinEquiv).symm
      _ = F.value (diagonal (Fin n)) + F.value (diagonal (Fin 1)) := F.value_diagonal_sum _ _
      _ = _ := by rw [ih, F.value_diagonal_one, Nat.cast_succ]

/-- The diagonal value counts its finite index set. -/
theorem value_diagonal [Nonempty J] (I : Type) [Fintype I] :
    F.value (diagonal I) = Fintype.card I :=
  (F.value_diagonal_congr (Fintype.equivFin I)).trans (F.value_diagonal_fin _)

/-- The coordinate rank bound controls the spectral value of every tensor. -/
theorem value_le_basis_product [Nonempty J] (T : Tensor.{u,v,0} k J) :
    F.value T ≤ (∏ j, Fintype.card (T.Basis j) : ℕ) :=
  (F.monotone (diagonal_restricts_of_card T)).trans_eq (F.value_diagonal_fin _)

end SpectralPoint


variable {k : Type u} {J : Type v} [Field k] [Fintype J]

/-- Product of a finite family of tensors, regrouping all factors at each party. -/
noncomputable def tensorFamilyProduct {E : Type} [Fintype E] (T : E → Tensor.{u,v,0} k J) :
    Tensor.{u,v,0} k J where
  Basis j := (e : E) → (T e).Basis j
  finiteBasis _ := by classical exact inferInstance
  coeff x := ∏ e, (T e).coeff (fun j ↦ x j e)

namespace SpectralPoint

variable (F : SpectralPoint k J)

private theorem value_finProduct (n : ℕ) (T : Fin n → Tensor.{u,v,0} k J) :
    F.value (tensorFamilyProduct T) = ∏ i, F.value (T i) := by
  classical
  induction n with
  | zero =>
    have h : Restricts unit (tensorFamilyProduct T) ∧ Restricts (tensorFamilyProduct T) unit := by
      apply restricts_of_reindex (fun j ↦ Equiv.equivPUnit ((i : Fin 0) → (T i).Basis j))
      intro c
      simp [tensorFamilyProduct, unit]
    simpa using (F.value_eq_of_mutual h).symm.trans F.value_unit
  | succ n ih =>
    let rest := tensorFamilyProduct (fun i : Fin n ↦ T i.succ)
    have h : Restricts (tensorProduct (T 0) rest) (tensorFamilyProduct T) ∧
        Restricts (tensorFamilyProduct T) (tensorProduct (T 0) rest) := by
      apply restricts_of_reindex (fun j ↦ (Fin.consEquiv (fun i ↦ (T i).Basis j)).symm)
      intro c
      change (∏ e, (T e).coeff (fun j ↦ c j e)) = _
      rw [Fin.prod_univ_succ]
      rfl
    rw [← F.value_eq_of_mutual h, F.value_tensorProduct, Fin.prod_univ_succ]
    exact congrArg (F.value (T 0) * ·) (ih _)

/-- Finite multiplicativity, including the empty product. -/
theorem value_tensorFamilyProduct {E : Type} [Fintype E] (T : E → Tensor.{u,v,0} k J) :
    F.value (tensorFamilyProduct T) = ∏ e, F.value (T e) := by
  classical
  let e := (Fintype.equivFin E).symm
  let Ts (i : Fin (Fintype.card E)) := T (e i)
  have h : Restricts (tensorFamilyProduct Ts) (tensorFamilyProduct T) ∧
      Restricts (tensorFamilyProduct T) (tensorFamilyProduct Ts) := by
    apply restricts_of_reindex (fun j ↦ (Equiv.piCongrLeft (fun i ↦ (T i).Basis j) e).symm)
    intro c
    change (∏ i, (T i).coeff (fun j ↦ c j i)) = _
    rw [← e.prod_comp (fun i ↦ (T i).coeff (fun j ↦ c j i))]
    rfl
  rw [← F.value_eq_of_mutual h, value_finProduct]
  exact e.prod_comp (fun i ↦ F.value (T i))

/-- The value of an equality-wire network is the product of the values of its individual
edges, even if endpoints repeat or different wires have different index types. -/
theorem value_wireNetwork {E : Type} [Fintype E] (a b : E → J) (I : E → Type)
    [∀ e, Fintype (I e)] : F.value (wireNetwork a b I) =
      ∏ e, F.value (wire (a e) (b e) (I e)) := by
  classical
  let T (e : E) : Tensor k J := wire (a e) (b e) (I e)
  have h : Restricts (wireNetwork a b I) (tensorFamilyProduct T) ∧
      Restricts (tensorFamilyProduct T) (wireNetwork a b I) := by
    apply restricts_of_reindex (fun j ↦ Equiv.arrowProdEquivProdArrow E
      (fun e ↦ j = a e → I e) (fun e ↦ j = b e → I e))
    intro c
    rfl
  exact (F.value_eq_of_mutual h).trans (F.value_tensorFamilyProduct T)

end SpectralPoint

namespace SpectralPoint

variable {k : Type u} {J : Type v} [Field k] [Fintype J] (F : SpectralPoint k J)

/-- Equal wire index cardinalities give equal spectral values. -/
theorem value_wire_equiv (a b : J) {I K : Type} [Fintype I] [Fintype K] (e : I ≃ K) :
    F.value (wire a b I) = F.value (wire a b K) :=
  F.value_eq_of_mutual ⟨wire_restricts_of_embedding _ _ e.symm.toEmbedding,
    wire_restricts_of_embedding _ _ e.toEmbedding⟩

/-- The spectral value of a wire as a multiplicative function of its dimension. -/
noncomputable def wireDimension (a b : J) : ℕ →* ℝ where
  toFun q := F.value (wire a b (Fin q))
  map_one' := by
    exact_mod_cast (F.value_eq_of_mutual (wire_one a b)).symm.trans F.value_unit
  map_mul' m n := by
    have h := F.value_wire_equiv a b (finProdFinEquiv (m := m) (n := n))
    rw [F.value_eq_of_mutual (wire_tensorProduct a b (Fin m) (Fin n)),
      F.value_tensorProduct] at h
    exact_mod_cast h.symm

theorem wireDimension_monotone (a b : J) : Monotone (F.wireDimension a b) :=
  fun _ _ h ↦ NNReal.coe_le_coe.mpr (F.monotone (wire_restricts_of_le a b h))

theorem one_le_wireDimension (a b : J) {q : ℕ} (hq : 0 < q) : 1 ≤ F.wireDimension a b q := by
  simpa using F.wireDimension_monotone a b (show 1 ≤ q from hq)

/-- Base-two logarithm of the two-dimensional wire value, as in Section 2.1. -/
noncomputable def wireDistance (a b : J) : ℝ :=
  Real.log (F.wireDimension a b 2) / Real.log 2

theorem wireDistance_nonneg (a b : J) : 0 ≤ F.wireDistance a b :=
  div_nonneg (Real.log_nonneg (F.one_le_wireDimension a b (by decide))) (Real.log_pos (by norm_num)).le

theorem wireDistance_self (a : J) : F.wireDistance a a = 0 := by
  have hle := (F.monotone (unit_restricts_loop a (Fin 2))).trans_eq F.value_unit
  have heq := le_antisymm (show F.wireDimension a a 2 ≤ 1 by exact_mod_cast hle)
    (F.one_le_wireDimension a a (by decide))
  simp [wireDistance, heq]

theorem wireDistance_comm (a b : J) : F.wireDistance a b = F.wireDistance b a := by
  exact congrArg (fun x : ℝ≥0 ↦ Real.log x / Real.log 2)
    (F.value_eq_of_mutual (wire_swap a b (Fin 2)))

theorem wireDistance_triangle (a b c : J) :
    F.wireDistance a c ≤ F.wireDistance a b + F.wireDistance b c := by
  have h := F.monotone (restricts_wire_triangle a b c (Fin 2))
  rw [F.value_tensorProduct] at h
  have hval : F.wireDimension a c 2 ≤ F.wireDimension a b 2 * F.wireDimension b c 2 := by
    exact_mod_cast h
  have hp (i j : J) : 0 < F.wireDimension i j 2 := zero_lt_one.trans_le
    (F.one_le_wireDimension i j (by decide))
  have hlog := Real.log_le_log (hp a c) hval
  rw [Real.log_mul (hp a b).ne' (hp b c).ne'] at hlog
  simpa only [wireDistance, ← add_div] using
    div_le_div_of_nonneg_right hlog (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le

/-- The wire pseudometric induced by a spectral point on the party set. -/
@[instance_reducible] noncomputable def wirePseudoMetric : PseudoMetricSpace J where
  dist := F.wireDistance
  dist_self := F.wireDistance_self
  dist_comm := F.wireDistance_comm
  dist_triangle := F.wireDistance_triangle

theorem wireDistance_le_one (a b : J) : F.wireDistance a b ≤ 1 := by
  have : Nonempty J := ⟨a⟩
  have h := (F.monotone (diagonal_restricts_wire a b (Fin 2))).trans_eq (F.value_diagonal_fin 2)
  have hle : F.wireDimension a b 2 ≤ 2 := by exact_mod_cast h
  have hp := zero_lt_one.trans_le (F.one_le_wireDimension a b (by decide : 0 < 2))
  exact (div_le_one (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr (Real.log_le_log hp hle)

/-- Every positive-dimensional wire follows the same power law at this spectral point. -/
theorem value_wire_eq_rpow (a b : J) {q : ℕ} (hq : 0 < q) :
    (F.value (wire a b (Fin q)) : ℝ) = (q : ℝ) ^ F.wireDistance a b :=
  monotone_dimension_power_law (F.wireDimension a b) (F.wireDimension_monotone a b) hq

/-- The spectral value of a matrix factorization is bounded by the product of the
wire values between terminals and centers and the wire between centers. -/
theorem value_cutFactorization_le {R : Type} [Fintype R]
    (place : R → J) (side : R → Bool) (center : Bool → J)
    (B : R → Type) [∀ r, Fintype (B r)] (K : Type) [Fintype K]
    (L : ((r : R) → side r = false → B r) → K → k)
    (M : ((r : R) → side r = true → B r) → K → k) :
    F.value (placedTensor place B (fun x ↦ ∑ z, L (fun r _ ↦ x r) z * M (fun r _ ↦ x r) z)) ≤
      F.value (wire (center false) (center true) K) *
        ∏ r, F.value (wire (place r) (center (side r)) (B r)) := by
  have h := F.monotone (cutFactorization_restricts place side center B K L M)
  rw [F.value_wireNetwork, Fintype.prod_option] at h
  exact h


/-- Each edge contributes its index cardinality raised to the distance between
its endpoints. This includes parallel edges and loops. -/
theorem value_wireNetwork_eq_prod_rpow {E : Type} [Fintype E] (a b : E → J) (I : E → Type)
    [∀ e, Fintype (I e)] (hI : ∀ e, 0 < Fintype.card (I e)) :
    (F.value (wireNetwork a b I) : ℝ) =
      ∏ e, (Fintype.card (I e) : ℝ) ^ F.wireDistance (a e) (b e) := by
  rw [F.value_wireNetwork, NNReal.coe_prod]
  apply Finset.prod_congr rfl
  intro e _
  rw [F.value_wire_equiv _ _ (Fintype.equivFin (I e))]
  exact F.value_wire_eq_rpow _ _ (hI e)

/-- The value of binary wires with varying bit widths, as used in Section 6. -/
theorem value_binary_wireNetwork {E : Type} [Fintype E] (a b : E → J) (width : E → ℕ) :
    (F.value (wireNetwork a b (fun e ↦ Fin (2 ^ width e))) : ℝ) =
      (2 : ℝ) ^ ∑ e, (width e : ℝ) * F.wireDistance (a e) (b e) := by
  rw [F.value_wireNetwork_eq_prod_rpow _ _ _ (fun e ↦ by simp)]
  rw [Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
  simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]

/-- The base-two logarithm of a binary wire network's spectral value is the
sum of edge widths weighted by wire distances. -/
theorem log2_value_binary_wireNetwork {E : Type} [Fintype E] (a b : E → J) (width : E → ℕ) :
    Real.log (F.value (wireNetwork a b (fun e ↦ Fin (2 ^ width e)))) / Real.log 2 =
      ∑ e, (width e : ℝ) * F.wireDistance (a e) (b e) := by
  rw [F.value_binary_wireNetwork, Real.log_rpow (by norm_num : (0 : ℝ) < 2),
    mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

end SpectralPoint

end WireTensor

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.StarTensor
section
/-!
# Adding a center to a tensor

In the star construction of Theorem 2.4, the added party holds one end of
every wire. Its product basis is indexed by the full tuple of leaf indices.
A covector at the center can therefore specify the entries of an arbitrary
old-party tensor independently.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v w

namespace WireTensor

variable {k : Type u} {J : Type v}

/-- Extend an old tuple of indices by an index for the additional party. -/
def withCenter {B : Option J → Type w} (c : B none) (x : (j : J) → B (some j)) :
    (t : Option J) → B t
  | none => c
  | some j => x j

/-- Embed an old tensor by using a one-dimensional factor at the center. -/
def embedOld (T : Tensor.{u,v,w} k J) : Tensor.{u,v,w} k (Option J) where
  Basis
    | none => PUnit
    | some j => T.Basis j
  finiteBasis
    | none => inferInstance
    | some j => T.finiteBasis j
  coeff x := T.coeff (fun j ↦ x (some j))

/-- Evaluate a covector on the center leg while keeping all the old legs. -/
def contractCenter [CommSemiring k] (T : Tensor.{u,v,w} k (Option J))
    (ξ : T.Basis none → k) : Tensor.{u,v,w} k J where
  Basis j := T.Basis (some j)
  finiteBasis j := T.finiteBasis (some j)
  coeff x := ∑ c, ξ c * T.coeff (withCenter c x)

/-- The basis of a star of wires. The center stores a tuple and leaf `j`
stores only its component at `j`. -/
def starBasis (I : J → Type v) : Option J → Type v
  | none => (j : J) → I j
  | some j => I j

/-- Equality wires from the center to every old party, in their product basis. -/
noncomputable def starTensor [Fintype J] [Zero k] [One k]
    (I : J → Type v) [∀ j, Fintype (I j)] : Tensor k (Option J) where
  Basis := starBasis I
  finiteBasis
    | none => by classical exact Pi.instFintype
    | some j => inferInstanceAs (Fintype (I j))
  coeff x := by
    classical exact if x none = fun j ↦ x (some j) then 1 else 0

/-- A single unrestricted covector on the center of the star realizes any
coefficient array in the indicated local dimensions. -/
theorem contractCenter_starTensor [Fintype J] [CommSemiring k]
    (I : J → Type v) [b : ∀ j, Fintype (I j)] (T : Array k I) :
    contractCenter (starTensor I) T = Tensor.mk I b T := by
  classical
  unfold contractCenter
  dsimp only [starTensor, starBasis, withCenter]
  congr 1
  funext x
  rw [Finset.sum_eq_single x]
  · simp
  · intro c _ hc
    simp [hc]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- A tensor power with its copies indexed by `Fin n` and their local legs
grouped at each party. -/
def tensorPowerFin [CommMonoid k] (n : ℕ) (T : Tensor.{u,v,w} k J) :
    Tensor.{u,v,w} k J where
  Basis j := Fin n → T.Basis j
  finiteBasis j := inferInstanceAs (Fintype (Fin n → T.Basis j))
  coeff x := ∏ a, T.coeff (fun j ↦ x j a)


private def starNetworkBasisEquiv (I : J → Type v) (t : Option J) :
    starBasis I t ≃ (((j : J) → t = none → I j) × ((j : J) → t = some j → I j)) :=
  match t with
  | none =>
    { toFun := fun c ↦ ⟨fun j _ ↦ c j, fun _ h ↦ nomatch h⟩
      invFun := fun x j ↦ x.1 j rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ by
        apply Prod.ext
        · rfl
        · funext j h; exact nomatch h }
  | some i =>
    { toFun := fun c ↦ ⟨(fun _ h ↦ nomatch h), fun j h ↦ cast (congrArg I (Option.some.inj h)) c⟩
      invFun := fun x ↦ x.2 i rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ by
        apply Prod.ext
        · funext j h; exact nomatch h
        · funext j h
          obtain rfl := Option.some.inj h
          rfl }

/-- The tuple-indexed star is the wire network joining the center to each
leaf, up to invertible local changes of basis. -/
theorem starTensor_wireNetwork [Fintype J] [CommSemiring k]
    (I : J → Type v) [∀ j, Fintype (I j)] :
    Restricts (wireNetwork (k := k) (fun _ ↦ none) some I) (starTensor I) ∧
    Restricts (starTensor I) (wireNetwork (k := k) (fun _ ↦ none) some I) := by
  classical
  apply restricts_of_reindex (starNetworkBasisEquiv I)
  intro x
  simp only [starTensor, wireNetwork, Fintype.prod_boole]
  congr 1
  apply propext
  change (x none = fun j ↦ x (some j)) ↔ ∀ j : J, x none j = x (some j)
  exact funext_iff

private def starProductBasisEquiv (I K : J → Type v) (t : Option J) :
    starBasis (fun j ↦ I j × K j) t ≃ (starBasis I t × starBasis K t) :=
  match t with
  | none => Equiv.arrowProdEquivProdArrow J I K
  | some _ => Equiv.refl _

private theorem indicator_eq_product [MulZeroOneClass k] {P Q R : Prop}
    [Decidable P] [Decidable Q] [Decidable R] (h : P ↔ Q ∧ R) :
    (if P then (1 : k) else 0) = (if Q then 1 else 0) * (if R then 1 else 0) := by
  split_ifs <;> simp_all

/-- Multiplying two stars independently combines their two sets of wire
indices at each leaf and at the center. -/
theorem starTensor_tensorProduct [Fintype J] [CommSemiring k]
    (I K : J → Type v) [∀ j, Fintype (I j)] [∀ j, Fintype (K j)] :
    Restricts (tensorProduct (starTensor (k := k) I) (starTensor K))
      (starTensor (fun j ↦ I j × K j)) ∧
    Restricts (starTensor (k := k) (fun j ↦ I j × K j))
      (tensorProduct (starTensor I) (starTensor K)) := by
  classical
  apply restricts_of_reindex (starProductBasisEquiv I K)
  intro x
  let f : (j : J) → I j × K j := x none
  let g : (j : J) → I j × K j := fun j ↦ x (some j)
  let e := Equiv.arrowProdEquivProdArrow J I K
  have he : f = g ↔ (e f).1 = (e g).1 ∧ (e f).2 = (e g).2 :=
    e.injective.eq_iff.symm.trans Prod.ext_iff
  apply indicator_eq_product
  exact he

private def starPowerBasisEquiv (I : J → Type v) (n : ℕ) (t : Option J) :
    starBasis (fun j ↦ Fin n → I j) t ≃ (Fin n → starBasis I t) :=
  match t with
  | none => ⟨fun x a j ↦ x j a, fun x j a ↦ x a j, fun _ ↦ rfl, fun _ ↦ rfl⟩
  | some _ => Equiv.refl _

/-- The power of a star has one enlarged wire of dimension `|I j| ^ n` at
each leaf. This identifies its joint center, including the zeroth power. -/
theorem starTensor_powerFin [Fintype J] [CommSemiring k]
    (I : J → Type v) [∀ j, Fintype (I j)] (n : ℕ) :
    Restricts (tensorPowerFin n (starTensor (k := k) I))
      (starTensor (fun j ↦ Fin n → I j)) ∧
    Restricts (starTensor (k := k) (fun j ↦ Fin n → I j))
      (tensorPowerFin n (starTensor I)) := by
  classical
  apply restricts_of_reindex (starPowerBasisEquiv I n)
  intro x
  simp only [starTensor, tensorPowerFin, Fintype.prod_boole]
  congr 1
  apply propext
  change (x none = fun j ↦ x (some j)) ↔
    ∀ a : Fin n, (fun j ↦ x none j a) = fun j ↦ x (some j) a
  constructor
  · intro h a
    exact funext fun j ↦ congrFun (congrFun h j) a
  · intro h
    exact funext fun j ↦ funext fun a ↦ congrFun (h a) j

/-- Arbitrary leaf coefficients on a power of the star are realized by one
covector on its entire center leg. Its coordinates transpose the copy and
party indices. -/
theorem contractCenter_starPowerFin [Fintype J] [CommSemiring k]
    (I : J → Type v) [∀ j, Fintype (I j)] (n : ℕ) (T : Array k (fun j ↦ Fin n → I j)) :
    ∃ ξ : (tensorPowerFin n (starTensor (k := k) I)).Basis none → k,
      (contractCenter (tensorPowerFin n (starTensor I)) ξ).coeff = T := by
  classical
  refine ⟨fun c ↦ T (fun j a ↦ c a j), ?_⟩
  funext x
  change (j : J) → Fin n → I j at x
  simp only [contractCenter, tensorPowerFin, starTensor, withCenter, starBasis]
  let c : Fin n → (j : J) → I j := fun a j ↦ x j a
  rw [Finset.sum_eq_single c]
  · simp [c]
  · intro b _ hb
    have h : ¬ ∀ a : Fin n, b a = fun j ↦ x j a := fun H ↦ hb (funext H)
    obtain ⟨a, ha⟩ := Classical.not_forall.mp h
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ a) (by simp only [ha, ↓reduceIte]))
  · intro h
    exact (h (Finset.mem_univ _)).elim

end WireTensor

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.TensorDistributivity
section
/-!
# Direct sums and products up to local restriction

Relabeling local bases lets us permute and regroup direct summands, and distribute
a tensor product over a direct sum. Pure coordinate blocks carry the entries of
their summands and mixed blocks vanish.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v

namespace WireTensor

variable {k : Type u} {J : Type v}

/-- An assignment to disjoint local bases lies in one block at every party, or uses both. -/
theorem sum_assignment_cases {A : J → Type*} {B : J → Type*} (x : ∀ j, A j ⊕ B j) :
    (∃ a : ∀ j, A j, x = fun j ↦ Sum.inl (a j)) ∨
      (∃ b : ∀ j, B j, x = fun j ↦ Sum.inr (b j)) ∨
      (∃ (i j : J) (a : A i) (b : B j), x i = Sum.inl a ∧ x j = Sum.inr b) := by
  classical
  by_cases hl : ∀ j, ∃ a, x j = Sum.inl a
  · choose a ha using hl
    exact Or.inl ⟨a, funext ha⟩
  by_cases hr : ∀ j, ∃ b, x j = Sum.inr b
  · choose b hb using hr
    exact Or.inr (Or.inl ⟨b, funext hb⟩)
  push Not at hl hr
  obtain ⟨i, hi⟩ := hr
  obtain ⟨j, hj⟩ := hl
  cases hai : x i with
  | inr b => exact (hi b hai).elim
  | inl a =>
    cases hbj : x j with
    | inl b => exact (hj b hbj).elim
    | inr b => exact Or.inr (Or.inr ⟨i, j, a, b, hai, hbj⟩)

/-- Regrouping the three coordinate blocks at every party preserves the tensor. -/
theorem directSum_assoc_mutual [Fintype J] [CommSemiring k] (T U V : Tensor k J) :
    Restricts (directSum (directSum T U) V) (directSum T (directSum U V)) ∧
      Restricts (directSum T (directSum U V)) (directSum (directSum T U) V) := by
  classical
  let e (j : J) := Equiv.sumAssoc (T.Basis j) (U.Basis j) (V.Basis j)
  let M (j : J) (c b : T.Basis j ⊕ (U.Basis j ⊕ V.Basis j)) : k := if c = b then 1 else 0
  let L (j : J) (c : T.Basis j ⊕ (U.Basis j ⊕ V.Basis j))
      (b : (T.Basis j ⊕ U.Basis j) ⊕ V.Basis j) := M j c (e j b)
  have h :
      applyLocal L (directSum (directSum T U) V).coeff =
      applyLocal M (directSum T (directSum U V)).coeff := by
    erw [applyLocal_directSum (directSum T U) V L, applyLocal_directSum T (directSum U V) M,
      applyLocal_directSum T U, applyLocal_directSum U V, add_assoc]
    rfl
  have hL : L = fun j c b ↦ if (e j).symm c = b then 1 else 0 := by
    funext j c b
    simp [L, M, Equiv.symm_apply_eq]
  dsimp only [M] at h
  erw [hL, applyLocal_pullback (fun j c ↦ (e j).symm c), applyLocal_id] at h
  apply restricts_of_reindex (fun j ↦ (e j).symm)
  exact fun c ↦ (congrFun h c).symm

variable [CommSemiring k] [Fintype J] [Nonempty J]

/-- Swapping the left and right local blocks interchanges the summands. -/
theorem directSum_comm_mutual (T U : Tensor.{u,v,0} k J) :
    Restricts (directSum T U) (directSum U T) ∧ Restricts (directSum U T) (directSum T U) := by
  apply restricts_of_reindex (fun j ↦ Equiv.sumComm (U.Basis j) (T.Basis j))
  intro x
  rcases sum_assignment_cases x with ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨i, j, a, b, hi, hj⟩
  · exact (directSum_coeff_inl U T a).trans (directSum_coeff_inr T U a).symm
  · exact (directSum_coeff_inr U T b).trans (directSum_coeff_inl T U b).symm
  · rw [directSum_coeff_mixed U T x hi hj]
    symm
    apply directSum_coeff_mixed T U _ (a := j) (b := i) (i := b) (l := a)
    · rw [hj]
      rfl
    · rw [hi]
      rfl

/-- Local distribution of product coordinates over a disjoint union gives
mutual restrictions for the distributive law. -/
theorem tensorProduct_directSum_mutual (T U V : Tensor.{u,v,0} k J) :
    Restricts (tensorProduct T (directSum U V))
      (directSum (tensorProduct T U) (tensorProduct T V)) ∧
    Restricts (directSum (tensorProduct T U) (tensorProduct T V))
      (tensorProduct T (directSum U V)) := by
  let e (j : J) := (Equiv.prodSumDistrib (T.Basis j) (U.Basis j) (V.Basis j)).symm
  apply restricts_of_reindex e
  intro x
  rcases sum_assignment_cases x with ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨i, j, a, b, hi, hj⟩
  · rw [directSum_coeff_inl]
    change _ = T.coeff (fun j ↦ (a j).1) * (directSum U V).coeff (fun j ↦ Sum.inl (a j).2)
    rw [directSum_coeff_inl]
    rfl
  · rw [directSum_coeff_inr]
    change _ = T.coeff (fun j ↦ (b j).1) * (directSum U V).coeff (fun j ↦ Sum.inr (b j).2)
    rw [directSum_coeff_inr]
    rfl
  · rw [directSum_coeff_mixed _ _ x hi hj]
    change 0 = T.coeff _ * (directSum U V).coeff (fun l ↦ (e l (x l)).2)
    have hl : (e i (x i)).2 = Sum.inl a.2 := by rw [hi]; rfl
    have hr : (e j (x j)).2 = Sum.inr b.2 := by rw [hj]; rfl
    rw [directSum_coeff_mixed U V _ hl hr, mul_zero]

end WireTensor

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.TensorRestriction
section
/-!
# Tensor classes modulo mutual restriction

Each class retains its concrete restriction comparisons. The smaller class
is the demand and the larger class is the supply. Direct sums and products
descend to the quotient because independent local maps act on both factors.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

universe u v

variable (k : Type u) (J : Type v) [Field k] [Fintype J]

/-- Identifying exactly those tensors that restrict to each other. -/
def restrictionSetoid : Setoid (Tensor.{u,v,0} k J) where
  r T U := Restricts T U ∧ Restricts U T
  iseqv := ⟨fun T => ⟨.refl T, .refl T⟩, fun h => h.symm,
    fun h g => ⟨h.1.trans g.1, g.2.trans h.2⟩⟩

/-- The restriction classes used to form the semiring of Section 2. -/
def RestrictionClass := Quotient (restrictionSetoid k J)

namespace RestrictionClass

variable {k J}

/-- Map a concrete tensor to its equivalence class under mutual restriction by local linear
maps. -/
def ofTensor (T : Tensor.{u,v,0} k J) : RestrictionClass k J :=
  Quotient.mk (restrictionSetoid k J) T

theorem ofTensor_eq_iff (T U : Tensor.{u,v,0} k J) :
    ofTensor T = ofTensor U ↔ Restricts T U ∧ Restricts U T :=
  Quotient.eq

theorem ofTensor_surjective : Function.Surjective (ofTensor (k := k) (J := J)) :=
  Quotient.exists_rep

instance : LE (RestrictionClass k J) where
  le x y := Quotient.liftOn₂ x y (fun T U => Restricts U T) <| by
    intro a b c d hab hcd
    exact propext ⟨fun h => hcd.2.trans (h.trans hab.1), fun h => hcd.1.trans (h.trans hab.2)⟩

theorem ofTensor_le_iff (T U : Tensor.{u,v,0} k J) :
    ofTensor T ≤ ofTensor U ↔ Restricts U T := Iff.rfl

instance : PartialOrder (RestrictionClass k J) where
  le_refl x := Quotient.inductionOn x Restricts.refl
  le_trans x y z := Quotient.inductionOn₃ x y z fun _ _ _ h g => Restricts.trans g h
  le_antisymm x y := Quotient.inductionOn₂ x y fun _ _ h g => Quotient.sound ⟨g, h⟩

noncomputable instance : Add (RestrictionClass k J) where
  add := Quotient.map₂ directSum fun _ _ h _ _ g =>
    ⟨directSum_restricts h.1 g.1, directSum_restricts h.2 g.2⟩

instance : Mul (RestrictionClass k J) where
  mul := Quotient.map₂ tensorProduct fun _ _ h _ _ g =>
    ⟨h.1.tensorProduct g.1, h.2.tensorProduct g.2⟩

noncomputable instance : Zero (RestrictionClass k J) := ⟨ofTensor (diagonal (Fin 0))⟩

instance : One (RestrictionClass k J) := ⟨ofTensor unit⟩

@[simp] theorem ofTensor_directSum (T U : Tensor.{u,v,0} k J) :
    ofTensor (directSum T U) = ofTensor T + ofTensor U := rfl

@[simp] theorem ofTensor_tensorProduct (T U : Tensor.{u,v,0} k J) :
    ofTensor (tensorProduct T U) = ofTensor T * ofTensor U := rfl

@[simp] theorem ofTensor_diagonal_zero : ofTensor (diagonal (Fin 0)) = (0 : RestrictionClass k J) :=
  rfl

@[simp] theorem ofTensor_unit : ofTensor unit = (1 : RestrictionClass k J) := rfl

end RestrictionClass
end WireTensor

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.TensorUnitLaws
section
/-!
# Tensor identities under mutual local restriction

Regrouping or permuting tensor factors only relabels their local bases.
The diagonal with empty bases represents zero under local restriction.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v

namespace WireTensor

variable {k : Type u} {J : Type v} [CommSemiring k] [Fintype J]

/-- The simple tensor is the multiplicative unit up to local restriction. -/
theorem tensorProduct_unit_mutual (T : Tensor.{u,v,0} k J) :
    Restricts (tensorProduct T (unit.{u,v,0})) T ∧
      Restricts T (tensorProduct T (unit.{u,v,0})) := by
  apply restricts_of_reindex (fun j ↦ (Equiv.prodPUnit (T.Basis j)).symm)
  intro x
  exact (mul_one (T.coeff x)).symm

/-- Reassociating three tensor factors preserves the local restriction class. -/
theorem tensorProduct_assoc_mutual (T U V : Tensor.{u,v,0} k J) :
    Restricts (tensorProduct (tensorProduct T U) V) (tensorProduct T (tensorProduct U V)) ∧
      Restricts (tensorProduct T (tensorProduct U V)) (tensorProduct (tensorProduct T U) V) := by
  apply restricts_of_reindex (fun j ↦ (Equiv.prodAssoc (T.Basis j) (U.Basis j) (V.Basis j)).symm)
  intro x
  exact (mul_assoc _ _ _).symm

/-- Swapping the two factors preserves the local restriction class. -/
theorem tensorProduct_comm_mutual (T U : Tensor.{u,v,0} k J) :
    Restricts (tensorProduct T U) (tensorProduct U T) ∧
      Restricts (tensorProduct U T) (tensorProduct T U) := by
  apply restricts_of_reindex (fun j ↦ Equiv.prodComm (U.Basis j) (T.Basis j))
  intro x
  exact mul_comm _ _

variable [Nonempty J]

/-- The empty diagonal is the additive unit up to local restriction. -/
theorem directSum_zero_mutual (T : Tensor.{u,v,0} k J) :
    Restricts (directSum T (diagonal (Fin 0))) T ∧
      Restricts T (directSum T (diagonal (Fin 0))) := by
  apply restricts_of_reindex (fun j ↦ (Equiv.sumEmpty (T.Basis j) (Fin 0)).symm)
  intro x
  exact (directSum_coeff_inl T (diagonal (Fin 0)) x).symm

/-- Every tensor restricts to the empty diagonal. -/
theorem restricts_zero (T : Tensor.{u,v,0} k J) : Restricts T (diagonal (Fin 0)) := by
  refine ⟨fun _ _ _ ↦ 0, ?_⟩
  funext c
  exact Fin.elim0 (c (Classical.choice ‹Nonempty J›))

/-- The empty diagonal restricts exactly to tensors with zero coefficient array. -/
theorem zero_restricts_iff (T : Tensor.{u,v,0} k J) :
    Restricts (diagonal (Fin 0)) T ↔ T.coeff = 0 := by
  constructor
  · rintro ⟨L, hL⟩
    rw [← hL]
    funext x
    simp [applyLocal, diagonal]
  · intro hT
    refine ⟨fun _ _ _ ↦ 0, ?_⟩
    rw [hT]
    funext x
    simp [applyLocal, diagonal]

/-- The tensor product with the empty diagonal has zero coefficient array. -/
theorem tensorProduct_zero_mutual (T : Tensor.{u,v,0} k J) :
    Restricts (tensorProduct T (diagonal (Fin 0))) (diagonal (Fin 0)) ∧
      Restricts (diagonal (Fin 0)) (tensorProduct T (diagonal (Fin 0))) := by
  refine ⟨restricts_zero _, (zero_restricts_iff _).2 ?_⟩
  funext x
  exact Fin.elim0 (x (Classical.choice ‹Nonempty J›)).2

end WireTensor

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.MatrixWire
section
/-!
# Matrix restrictions of a wire

A wire carries the summation index of a matrix factorization between its two
endpoints. Taking the rows or the columns as the factorization index bounds
the wire dimension by either local dimension in the split-star construction.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

variable {k J I K Z : Type*} [Fintype I] [Fintype K] [Fintype Z]

/-- Place the row and column indices of a matrix at the indicated parties. -/
noncomputable def matrixTensor (a b : J) (M : Matrix I K k) : Tensor k J where
  Basis j := (j = a → I) × (j = b → K)
  finiteBasis _ := by classical exact inferInstance
  coeff x := M ((x a).1 rfl) ((x b).2 rfl)

theorem matrixTensor_one [DecidableEq I] [Zero k] [One k] (a b : J) :
    matrixTensor a b (1 : Matrix I I k) = wire a b I := by
  unfold matrixTensor wire
  congr 1
  funext x
  simp [Matrix.one_apply]

private def wireEndpoints (a b : J) (Z : Type*) :
    (Z × Z) ≃ ((j : J) → (j = a → Z) × (j = b → Z)) where
  toFun p _ := (fun _ ↦ p.1, fun _ ↦ p.2)
  invFun x := ((x a).1 rfl, (x b).2 rfl)
  left_inv _ := rfl
  right_inv x := by
    funext j
    apply Prod.ext <;> funext h <;> subst j <;> rfl

variable [Fintype J] [CommSemiring k]

/-- An exact factorization with inner index `Z` is obtained by acting with
its two factors at the respective ends of a `Z`-dimensional wire. -/
theorem wire_restricts_matrixTensor_of_factorization (a b : J) (M : Matrix I K k)
    (A : Matrix I Z k) (B : Matrix Z K k) (h : ∀ i j, M i j = ∑ z, A i z * B z j) :
    Restricts (wire (k := k) a b Z) (matrixTensor a b M) := by
  classical
  let L (j : J) (x : (j = a → I) × (j = b → K)) (y : (j = a → Z) × (j = b → Z)) :=
    (if e : j = a then A (x.1 e) (y.1 e) else 1) *
    (if e : j = b then B (y.2 e) (x.2 e) else 1)
  refine ⟨L, ?_⟩
  funext x
  let f (y : ∀ j, (j = a → Z) × (j = b → Z)) :=
    (∏ j, L j (x j) (y j)) * (wire (k := k) a b Z).coeff y
  change (∑ y, f y) = M ((x a).1 rfl) ((x b).2 rfl)
  rw [← (wireEndpoints a b Z).sum_comp f, Fintype.sum_prod_type, h]
  apply Finset.sum_congr rfl
  intro z _
  dsimp only [f, L, wireEndpoints, wire, Equiv.coe_fn_mk]
  simp only [Finset.prod_mul_distrib, Fintype.prod_dite_eq']
  simp [mul_ite]

/-- Use the row index as the wire index and put the whole matrix at the column endpoint. -/
theorem wire_restricts_matrixTensor_left (a b : J) (M : Matrix I K k) :
    Restricts (wire (k := k) a b I) (matrixTensor a b M) := by
  classical
  apply wire_restricts_matrixTensor_of_factorization a b M (1 : Matrix I I k) M
  intro i j
  simp [Matrix.one_apply, ite_mul]

/-- Use the column index as the wire index and put the whole matrix at the row endpoint. -/
theorem wire_restricts_matrixTensor_right (a b : J) (M : Matrix I K k) :
    Restricts (wire (k := k) a b K) (matrixTensor a b M) := by
  classical
  apply wire_restricts_matrixTensor_of_factorization a b M M (1 : Matrix K K k)
  intro i j
  simp [Matrix.one_apply, mul_ite]

end WireTensor

end VPVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0013x4
section


-- SOURCE OAI.Computability.VPVNP.ProjectionDegree
section
/-! # Total degree under variable-or-scalar projections -/

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial

/-- A p-projection preserves the total-degree upper bound, even when it identifies
variables or specializes them to arbitrary constants. -/
theorem Projection.totalDegree_hom_le {R σ τ : Type*} [CommSemiring R]
    (φ : Projection R σ τ) (p : MvPolynomial σ R) : (φ.hom p).totalDegree ≤ p.totalDegree := by
  classical
  rcases subsingleton_or_nontrivial R with h | h
  · rw [Subsingleton.elim (φ.hom p) 0, totalDegree_zero]
    exact Nat.zero_le _
  conv_lhs => rw [p.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [Projection.hom, eval₂Hom_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd m.support _).trans (le_trans ?_ (le_totalDegree hm))
  apply Finset.sum_le_sum
  intro i hi
  cases hφ : φ i with
  | inl j => simp [hφ]
  | inr r =>
    simp only [hφ, Sum.elim_inr]
    change (C r ^ m i : MvPolynomial τ R).totalDegree ≤ m i
    rw [← map_pow, totalDegree_C]
    exact Nat.zero_le _

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PermanentPadding
section
/-!
# Diagonal padding for the permanent

Section 15.1 of *VP and VNP differ over every field* pads a matrix of
indeterminates by adjoining one diagonal entry equal to one and setting all
other entries in its new row and column to zero.
-/

namespace OAI
namespace Computability
namespace VPVNP

open Equiv MvPolynomial

/-- The permanent of the generic `m` by `m` matrix. -/
noncomputable def permanentPolynomial (R : Type*) [CommSemiring R] (m : ℕ) :
    MvPolynomial (Fin m × Fin m) R :=
  Matrix.permanent (Matrix.of fun i j => X (i, j))

/-- The row-first formula used in the paper. -/
theorem permanentPolynomial_eq_sum (R : Type*) [CommSemiring R] (m : ℕ) :
    permanentPolynomial R m = ∑ π : Perm (Fin m), ∏ i, X (i, π i) := by
  exact (Matrix.permanent_transpose (Matrix.of fun i j : Fin m => X (R := R) (i, j))).symm

/-- Vertex zero is the new vertex, and `Fin.succ` embeds the old indices. -/
def permanentPadding (R : Type*) [CommRing R] (m : ℕ) :
    Projection R (Fin (m + 1) × Fin (m + 1)) (Fin m × Fin m) := fun (i, j) =>
  Fin.cases (Fin.cases (.inr 1) (fun _ => .inr 0) j)
    (fun i => Fin.cases (.inr 0) (fun j => .inl (i, j)) j) i

/-- Exactly the permutations fixing the new index survive diagonal padding. -/
theorem permanentPadding_polynomial (R : Type*) [CommRing R] (m : ℕ) :
    (permanentPadding R m).hom (permanentPolynomial R (m + 1)) = permanentPolynomial R m := by
  classical
  rw [permanentPolynomial_eq_sum, permanentPolynomial_eq_sum, map_sum,
    Finset.univ_perm_fin_succ, Finset.sum_map, Fintype.sum_prod_type, Fin.sum_univ_succ]
  simp only [Equiv.toEmbedding_apply, Fin.prod_univ_succ,
    Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ]
  simp [Projection.hom, permanentPadding]

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PermanentCoefficient
section
/-!
# The permanent as a squarefree column coefficient

In a product of row forms, a summand chooses one column in each row. It contributes
to the monomial using every column once precisely when the choices form a permutation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial
open scoped BigOperators

variable {V R : Type*} [Fintype V] [DecidableEq V] [CommSemiring R]

/-- One occurrence of each column. -/
noncomputable def fullDegree (V : Type*) [Fintype V] : V →₀ ℕ :=
  ∑ j : V, Finsupp.single j 1

@[simp] theorem fullDegree_apply (j : V) : fullDegree V j = 1 := by
  simp [fullDegree, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem degrees_eq_full_iff (f : V → V) :
    (∑ i, Finsupp.single (f i) 1) = fullDegree V ↔ Function.Bijective f := by
  constructor
  · intro h
    apply (Fintype.bijective_iff_surjective_and_card _).mpr
    refine ⟨?_, rfl⟩
    intro j
    by_contra! hmiss
    have hj := DFunLike.congr_fun h j
    simp [Finsupp.finsetSum_apply, hmiss] at hj
  · intro hf
    exact (Equiv.ofBijective f hf).sum_comp (fun j => Finsupp.single j 1)

omit [Fintype V] [DecidableEq V] in
theorem prod_monomials {I : Type*} (s : Finset I) (d : I → V →₀ ℕ) (a : I → R) :
    (∏ i ∈ s, monomial (d i) (a i)) = monomial (∑ i ∈ s, d i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih]

/-- The product of the row forms over an arbitrary finite index type. -/
noncomputable def rowProduct (M : Matrix V V R) : MvPolynomial V R :=
  ∏ i, ∑ j, C (M i j) * X j

theorem coeff_rowProduct (M : Matrix V V R) : (rowProduct M).coeff (fullDegree V) = M.permanent := by
  classical
  simp only [rowProduct, Fintype.prod_sum, C_mul_X_eq_monomial, prod_monomials, coeff_sum,
    coeff_monomial, degrees_eq_full_iff]
  rw [← Finset.sum_filter]
  have hsub := Finset.sum_subtype (p := Function.Bijective (α := V) (β := V))
    (F := inferInstance)
    (Finset.univ.filter Function.Bijective) (fun x => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x)))
    (fun f : V → V => ∏ i, M i (f i))
  rw [hsub]
  calc
    _ = ∑ e : Equiv.Perm V, ∏ i, M i (e i) :=
      Equiv.bijectiveEquiv.sum_comp (fun e : Equiv.Perm V => ∏ i, M i (e i))
    _ = M.permanent := Matrix.permanent_transpose M

end PermanentReduction

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PermanentRings
section
/-!
# Variable rings in the permanent reduction

Each row of a variable ring chooses its own column or the next column cyclically.
Covering all columns exactly once forces a common choice throughout each ring.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open scoped BigOperators

/-- One ring of length `m + 2` for each of the `k` variables. -/
abbrev RingRow (k m : ℕ) := Fin k × Fin (m + 2)

variable {k m : ℕ}

/-- The false edge stays in the column of its row. The true edge advances cyclically. -/
def ringTarget (u : RingRow k m) (b : Bool) : RingRow k m :=
  (u.1, if b then u.2 + 1 else u.2)

/-- Two consecutive rows of a permutation must make the same choice. -/
private theorem ringChoice_step (b : RingRow k m → Bool)
    (hb : Function.Bijective fun u => ringTarget u (b u))
    (v : Fin k) (j : Fin (m + 1)) :
    b (v, j.succ) = b (v, j.castSucc) := by
  cases hj : b (v, j.castSucc) <;> cases hs : b (v, j.succ)
  · rfl
  · obtain ⟨⟨v', i⟩, hi⟩ := hb.2 (v, j.succ)
    have hv : v' = v := congrArg Prod.fst hi
    subst v'
    have hc := congrArg Prod.snd hi
    cases h : b (v, i) with
    | false =>
      have e : i = j.succ := by simpa [ringTarget, h] using hc
      rw [e, hs] at h
      contradiction
    | true =>
      have e : i + 1 = j.castSucc + 1 := by simpa [ringTarget, h, Fin.coeSucc_eq_succ] using hc
      rw [add_right_cancel e, hj] at h
      contradiction
  · have e := hb.1 (a₁ := (v, j.castSucc)) (a₂ := (v, j.succ))
        (by simp [ringTarget, hj, hs, Fin.coeSucc_eq_succ])
    exact (Fin.castSucc_lt_succ.ne (congrArg Prod.snd e)).elim
  · rfl

/-- The destinations permute all ring positions exactly when each variable chooses
one of its two orientations consistently. -/
theorem ringTarget_bijective_iff (b : RingRow k m → Bool) :
    (Function.Bijective fun u => ringTarget u (b u)) ↔
      ∀ v j, b (v, j) = b (v, 0) := by
  constructor
  · intro hb v j
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih => exact (ringChoice_step b hb v j).trans ih
  · intro h
    constructor
    · rintro ⟨v, i⟩ ⟨w, j⟩ he
      have hw : v = w := congrArg Prod.fst he
      subst w
      have hc := congrArg Prod.snd he
      cases hv : b (v, 0) <;> simpa [ringTarget, h v i, h v j, hv] using hc
    · rintro ⟨v, i⟩
      cases hv : b (v, 0) with
      | false => exact ⟨(v, i), by simp [ringTarget, h v i, hv]⟩
      | true => exact ⟨(v, i - 1), by simp [ringTarget, h v (i - 1), hv]⟩

/-- The full column monomial selects precisely the consistent ring choices. -/
theorem ringDegrees_eq_full_iff (b : RingRow k m → Bool) :
    (∑ u, Finsupp.single (ringTarget u (b u)) 1) = fullDegree (RingRow k m) ↔
      ∀ v j, b (v, j) = b (v, 0) := by
  rw [degrees_eq_full_iff, ringTarget_bijective_iff]

/-- Reading the orientation at position zero identifies consistent choices with
Boolean assignments to the variables. -/
def ringChoicesEquiv (k m : ℕ) :
    {b : RingRow k m → Bool // ∀ v j, b (v, j) = b (v, 0)} ≃ (Fin k → Bool) where
  toFun b v := b.1 (v, 0)
  invFun x := ⟨fun u => x u.1, fun _ _ => rfl⟩
  left_inv b := Subtype.ext (funext fun u => (b.2 u.1 u.2).symm)
  right_inv _ := rfl

open scoped Classical in
/-- After imposing the full ring-column degree, the sum over row choices counts
each Boolean assignment once, with its original weight. -/
theorem sum_ring_choices {A : Type*} [AddCommMonoid A] (weight : (RingRow k m → Bool) → A) :
    (∑ b, if (∑ u, Finsupp.single (ringTarget u (b u)) 1) = fullDegree (RingRow k m)
      then weight b else 0) = ∑ x : Fin k → Bool, weight (fun u => x u.1) := by
  simp_rw [ringDegrees_eq_full_iff]
  rw [← Finset.sum_filter, Finset.sum_subtype (p := fun b : RingRow k m → Bool =>
    ∀ v j, b (v, j) = b (v, 0)) _ (by simp)]
  exact (ringChoicesEquiv k m).symm.sum_comp (fun b => weight b.val) |>.symm

end PermanentReduction

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PermanentEquality
section
/-!
# An equality gadget for the permanent

The three internal rows have column weights `(-b,-b,b)`, `(-1,-1,1)`,
and `(1,1,1)`. The first two rows can also exit with weights `A` and `B`.
Taking the coefficient that fills every internal column exactly once
cancels the choices that use only one incoming port.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial

variable {R : Type*} [CommRing R]

/-- Product of the three internal row forms, including the two possible exits. -/
noncomputable def equalityRows (b A B : R) : MvPolynomial (Fin 3) R :=
  (-C b * X 0 - C b * X 1 + C b * X 2 + C A) *
    (-X 0 - X 1 + X 2 + C B) * (X 0 + X 1 + X 2)

/-- Weights of the internal directed edges, in port order. -/
def equalityMatrix (b : R) : Matrix (Fin 3) (Fin 3) R :=
  !![-b, -b, b; -1, -1, 1; 1, 1, 1]

/-- Each row chooses an internal column or exits the gadget. -/
theorem equalityRows_eq_prod (b A B : R) :
    equalityRows b A B = ∏ i : Fin 3,
      ((∑ j : Fin 3, C (equalityMatrix b i j) * X j) + C (![A, B, 0] i)) := by
  rw [Fin.prod_univ_three]
  simp [equalityRows, equalityMatrix, Fin.sum_univ_three, sub_eq_add_neg]

private theorem eq_fullDegree_three (d : Fin 3 →₀ ℕ) :
    d = fullDegree (Fin 3) ↔ d 0 = 1 ∧ d 1 = 1 ∧ d 2 = 1 := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨h₀, h₁, h₂⟩
    ext j
    fin_cases j <;> simpa

/-- When neither port enters, the internal cycle covers have total weight
one. When both enter, the two exits contribute `A * B`. -/
theorem coeff_equalityRows (b A B : R) (hb : -2 * b = 1) (i₀ i₁ : Bool) :
    ((if i₀ then X 0 else 1) * (if i₁ then X 1 else 1) *
      equalityRows b A B).coeff (fullDegree (Fin 3)) =
      if i₀ then (if i₁ then A * B else 0) else (if i₁ then 0 else 1) := by
  cases i₀ <;> cases i₁ <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, one_mul, mul_one] <;>
    simp only [equalityRows, X, C_apply, sub_eq_add_neg, add_mul, mul_add, neg_mul, mul_neg,
      monomial_mul_monomial, AddMonoidAlgebra.coeff_add, coeff_neg, coeff_monomial, eq_fullDegree_three,
      Finsupp.add_apply, Finsupp.zero_apply, Finsupp.single_apply] <;>
    simp (config := { decide := true })
  · calc
      _ = -2 * b := by ring
      _ = 1 := hb
  all_goals ring

/-- In a field of characteristic different from two, the required weight
`b = −1/2` remains normalized after applying any coefficient homomorphism. -/
theorem map_neg_half_normalized {F : Type*} [Field F] (q : ℕ) [CharP F q]
    (hq : q ≠ 2) (φ : F →+* R) : -2 * φ (-(2 : F)⁻¹) = 1 := by
  have h₂ : (2 : F) ≠ 0 := Ring.two_ne_zero (by simpa [ringChar.eq F q] using hq)
  have h : -(2 : F) * (-(2 : F)⁻¹) = 1 := by simp [h₂]
  simpa [map_ofNat] using congrArg φ h

end PermanentReduction

end VPVNP
end Computability
end OAI
end
end
