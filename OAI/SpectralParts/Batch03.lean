module
-- Split at an original section boundary. See NOTICE and audit/line-limits.md.
public import OAI.SpectralParts.Batch03First
import all Init.Control.State

@[expose] public section
-- PART OAI.SpectralParts.P11
section


-- MODULE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarPatchGluing
section
/-! # Contracting tables across the dual tree of a triangulated patch

Each internal separator transmits the states at its two endpoints. The
trivalent triangle table enforces equality of the shared states. Contracting
the whole tree amounts to summing once over the state at each polygon vertex.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped BigOperators Classical
namespace PlanarPatch

variable {K : Type*} [CommSemiring K]

namespace Triangulation

variable {l h : ℕ}

/-- The message on a side is a table in its two endpoint states. Vertex factors
are assigned to outgoing polygon sides and each edge factor to its root side. -/
def eval {l h : ℕ} (T : Triangulation l h) (S : ℕ → Type*) [∀ i, Fintype (S i)]
    (U : ∀ i, S i → K) (E : ∀ i j, S i → S j → K) : S l → S h → K :=
  match T with
  | .side i => fun x y ↦ E i (i+1) x y * U i x
  | .split (lo := i) (mid := m) (hi := j) _ _ L R =>
    fun x y ↦ E i j x y * ∑ z : S m, L.eval S U E x z * R.eval S U E z y

abbrev Interior (S : ℕ → Type*) (l h : ℕ) := (i : Set.Ioo l h) → S i.val

private def splitInterior (S : ℕ → Type*) {l m h : ℕ} (hl : l < m) (hr : m < h) :
    Interior S l h ≃ S m × Interior S l m × Interior S m h where
  toFun a := (a ⟨m,hl,hr⟩,fun i ↦ a ⟨i.val,i.property.1,i.property.2.trans hr⟩,
    fun i ↦ a ⟨i.val,hl.trans i.property.1,i.property.2⟩)
  invFun v i := if h₁ : i.val < m then v.2.1 ⟨i.val,i.property.1,h₁⟩
    else if h₂ : m < i.val then v.2.2 ⟨i.val,h₂,i.property.2⟩
    else (show m = i.val by omega) ▸ v.1
  left_inv a := by
    funext ⟨i,hi⟩
    dsimp only
    split_ifs with h₁ h₂
    · rfl
    · rfl
    · have he : m = i := by omega
      subst i
      rfl
  right_inv v := by
    obtain ⟨x,y,z⟩ := v
    apply Prod.ext
    · simp
    · apply Prod.ext
      · funext i
        simp [i.property.2]
      · funext i
        simp [i.property.1, i.property.1.not_gt]

private def summand {l h : ℕ} (T : Triangulation l h) (S : ℕ → Type*) (U : ∀i, S i → K)
    (E : ∀i j, S i → S j → K) : S l → S h → Interior S l h → K :=
  match T with
  | .side i => fun x y _ ↦ E i (i+1) x y * U i x
  | .split (lo := i) (hi := j) h₁ h₂ L R => fun x y a ↦
    let z := splitInterior S h₁ h₂ a
    E i j x y * (L.summand S U E x z.1 z.2.1 * R.summand S U E z.1 y z.2.2)

private theorem eval_sum (T : Triangulation l h) (S : ℕ → Type*) [∀i, Fintype (S i)]
    (U : ∀i,S i → K) (E : ∀i j,S i → S j → K) (x : S l) (y : S h) :
    T.eval S U E x y = ∑ a : Interior S l h, T.summand S U E x y a := by
  induction T with
  | side i =>
    have : IsEmpty (Set.Ioo i (i+1)) := ⟨fun p ↦ by have := p.property; rcases this with ⟨_,_⟩; omega⟩
    simp [eval, summand, Interior]
  | @split i m j h₁ h₂ L R il ir =>
    rw [eval]
    simp_rw [il, ir, Finset.sum_mul, Finset.mul_sum]
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    symm
    exact Fintype.sum_equiv ((splitInterior S h₁ h₂).trans (Equiv.prodAssoc _ _ _).symm) _ _
      (fun _ ↦ rfl)

/-- With all corner states fixed, the triangle product contains each non-root
vertex table and each triangulation edge test exactly once. -/
private theorem summand_global (T : Triangulation l h) (S : ℕ → Type*) (U : ∀i,S i → K)
    (E : ∀i j,S i → S j → K) (s : ∀i,S i) :
    T.summand S U E (s l) (s h) (fun i ↦ s i.val) =
      (∏ i ∈ Finset.Ico l h, U i (s i)) * ∏ e ∈ T.edges, E e.1 e.2 (s e.1) (s e.2) := by
  induction T with
  | side i => simp [summand, edges, mul_comm]
  | @split i m j h₁ h₂ L R il ir =>
    change E i j (s i) (s j) * (L.summand S U E (s i) (s m) (fun v ↦ s v.val) *
      R.summand S U E (s m) (s j) (fun v ↦ s v.val)) = _
    rw [il, ir, edges]
    have hn : (i,j) ∉ L.edges ∪ R.edges := by
      intro he
      rcases Finset.mem_union.mp he with he | he
      · have := L.bounds_of_mem_edges he
        omega
      · have := R.bounds_of_mem_edges he
        omega
    rw [Finset.prod_insert hn, Finset.prod_union (L.disjoint_branches R),
      ← Finset.Ico_union_Ico_eq_Ico h₁.le h₂.le,
      Finset.prod_union (by apply Finset.disjoint_left.mpr; simp [Finset.mem_Ico]; omega)]
    ring


private def polygonSplit (S : ℕ → Type*) (h : ℕ) (hh : 0 < h) :
    ((i : Fin (h+1)) → S i.val) ≃ (S 0 × S h) × Interior S 0 h where
  toFun a := ((a 0, a (Fin.last h)), fun i ↦ a ⟨i.val, by have := i.property.2; omega⟩)
  invFun z i := if hl : i.val = 0 then cast (congrArg S hl.symm) z.1.1
    else if hr : i.val = h then cast (congrArg S hr.symm) z.1.2
    else z.2 ⟨i.val, by omega, by have := i.isLt; omega⟩
  left_inv a := by
    funext ⟨i,hi⟩
    dsimp only
    split_ifs with hl hr
    · subst i; rfl
    · subst i; rfl
    · rfl
  right_inv := by
    rintro ⟨⟨x,y⟩,z⟩
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · simp [Fin.last, Nat.ne_of_gt hh]
    · funext i
      simp [Nat.ne_of_gt i.property.1, Nat.ne_of_lt i.property.2]

/-- Extend the finite independent state assignment for evaluating factors on
natural-number-labelled vertices. Only vertices in the polygon enter the product. -/
def polygonState {S : ℕ → Type*} [∀i,Nonempty (S i)] {h : ℕ}
    (a : (i : Fin (h+1)) → S i.val) (v : ℕ) : S v :=
  if hv : v < h+1 then a ⟨v,hv⟩ else Classical.choice inferInstance

theorem polygonState_fin {S : ℕ → Type*} [∀i,Nonempty (S i)] {h : ℕ}
    (a : (i : Fin (h+1)) → S i.val) (i : Fin (h+1)) : polygonState a i.val = a i := by
  simp [polygonState, i.isLt]

/-- Closing the root edge and summing over the separator indices gives the
sum over independent corner states with one vertex table and one edge check
per polygon vertex and triangulation edge, respectively. -/
theorem eval_closed {n : ℕ} (T : Triangulation 0 n) (hn : 0 < n)
    (S : ℕ → Type*) [∀i,Fintype (S i)] [∀i,Nonempty (S i)]
    (U : ∀i,S i → K) (E : ∀i j,S i → S j → K) :
    (∑ x : S 0, ∑ y : S n, U n y * T.eval S U E x y) =
      ∑ a : (i : Fin (n+1)) → S i.val, (∏ i : Fin (n+1), U i.val (a i)) *
        ∏ e ∈ T.edges, E e.1 e.2 (polygonState a e.1) (polygonState a e.2) := by
  simp_rw [eval_sum, Finset.mul_sum]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  symm
  apply Fintype.sum_equiv (polygonSplit S n hn)
  intro a
  let s := polygonState a
  have hv (i : Fin (n+1)) : s i.val = a i := polygonState_fin a i
  change _ = U n (a (Fin.last n)) *
    T.summand S U E (a 0) (a (Fin.last n)) (fun i ↦ a ⟨i.val, _⟩)
  rw [← hv (Fin.last n), ← hv 0]
  have hs : (fun i : Set.Ioo 0 n ↦ a ⟨i.val, by have := i.property.2; omega⟩) =
      (fun i : Set.Ioo 0 n ↦ s i.val) := funext fun _ ↦ (hv _).symm
  rw [hs]
  simp only [Fin.val_zero, Fin.val_last]
  rw [T.summand_global S U E s, Nat.Ico_zero_eq_range]
  simp_rw [← hv]
  rw [Fin.prod_univ_eq_prod_range (fun i ↦ U i (s i)) (n+1), Finset.prod_range_succ]
  change _ = U n (s n) * ((∏ i ∈ Finset.range n, U i (s i)) * _)
  ring

end Triangulation
end PlanarPatch

end

end SpectralBooks
end LinearAlgebra
end OAI
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.RestrictionClosure
section
/-! # Zariski closure under local linear maps -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- A local linear map of the target preserves membership in the Zariski
closure of restrictions of the source. Its coordinates are linear polynomials
in the intermediate tensor's coefficients. -/
theorem mem_restrictionClosure_of_isRestriction {K I : Type*} [Field K] [Fintype I]
    {A B C : I → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    {X : (∀ i, A i) → K} {Y : (∀ i, B i) → K} {Z : (∀ i, C i) → K}
    (hZY : Crossing.IsRestriction Z Y)
    (hYX : Y ∈ affineZariskiClosure {T | Crossing.IsRestriction T X}) :
    Z ∈ affineZariskiClosure {T | Crossing.IsRestriction T X} := by
  classical
  obtain ⟨M, hM⟩ := hZY
  let p (c : ∀ i, C i) := ∑ b : (∀ i, B i),
    MvPolynomial.X b * MvPolynomial.C (∏ i, M i (c i) (b i))
  have heval (T : (∀ i, B i) → K) (c : ∀ i, C i) :
      MvPolynomial.eval T (p c) = ∑ b, T b * ∏ i, M i (c i) (b i) := by simp [p]
  have hm : Set.MapsTo (fun T c ↦ MvPolynomial.eval T (p c))
      {T | Crossing.IsRestriction T X} {T | Crossing.IsRestriction T X} := by
    intro T hT
    exact SiteTensor.restrict_trans ⟨M, heval T⟩ hT
  have hz : Z = (fun c ↦ MvPolynomial.eval Y (p c)) :=
    funext fun c ↦ (hM c).trans (heval Y c).symm
  exact hz ▸ mapsTo_affineZariskiClosure_of_polynomial p hm hYX

end SpectralBooks
end LinearAlgebra
end OAI
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.SignedWitness
section
/-! # The signed universal witness polynomial

Section 2 of *An explicit VNP family requires superpolynomial border circuit size over
every field* leaves the choice of a self-delimiting binary encoding of multitape programs
open. Here the header `1^k 0` gives the length of the program body. Within the body, all
natural numbers use unary notation with a zero terminator. The body gives the number of
work tapes, the number of transition rules, and the rules themselves. An instruction
contains precisely one work-tape entry per tape. This is a finite transition table that a
universal machine can scan at each simulated step.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open SignedMachine

namespace ProgramCode

abbrev Parser := StateT (List Bool) Option

/-- The code for a natural number is a run of ones followed by a zero. -/
def unary (n : ℕ) : List Bool := List.replicate n true ++ [false]

def readNat : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: tail => some (0, tail)
  | true :: tail => do
    let (n, rest) ← readNat tail
    pure (n + 1, rest)

def natField : Parser ℕ := readNat

def readFields {α : Type} (field : Parser α) : ℕ → Parser (List α)
  | 0 => pure []
  | n + 1 => do
    let a ← field
    let rest ← readFields field n
    pure (a :: rest)

def three {α : Type} (a b c : α) : Parser α := do
  match ← natField with
  | 0 => pure a
  | 1 => pure b
  | 2 => pure c
  | _ => failure

def symbol : Parser Symbol := three .blank .zero .one
def direction : Parser Direction := three .left .stay .right

def transition (tapes : ℕ) : Parser Transition := do
  let state ← natField
  let move ← direction
  let tapeMoves ← readFields (Prod.mk <$> symbol <*> direction) tapes
  pure ⟨state, move, tapeMoves⟩

def action (tapes : ℕ) : Parser Action := do
  match ← natField with
  | 0 => return .halt (← three .zero .pos .neg)
  | 1 => return .step (← transition tapes)
  | 2 => return .branch (← transition tapes) (← transition tapes)
  | _ => failure

def rule (tapes : ℕ) : Parser Rule := do
  return ⟨← natField, ← symbol, ← readFields symbol tapes, ← action tapes⟩

def table (tapes : ℕ) : Parser (List Rule) := do
  let count ← natField
  let rules ← readFields (rule tapes) count
  guard (rules.map (fun r => (r.state, r.inputSymbol, r.workSymbols))).Nodup
  pure rules

/-- Check that the entire program body is one well-formed table. -/
def decodeBody (body : List Bool) : Option Program := do
  let (tapes, fields) ← readNat body
  let (rules, rest) ← (table tapes).run fields
  guard rest.isEmpty
  pure ⟨tapes, rules⟩

/-- Read the initial program while retaining all bits as input to the simulation. -/
def decode (bits : List Bool) : Option Program := do
  let (k, rest) ← readNat bits
  guard (k ≤ rest.length)
  decodeBody (rest.take k)

private theorem readNat_unary_append (n : ℕ) (tail : List Bool) :
    readNat (unary n ++ tail) = some (n, tail) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change readNat (true :: (unary n ++ tail)) = _
    simp [readNat, ih]

/-- Appending any data after a framed program preserves the decoded program. -/
theorem decode_frame_append (body data : List Bool) :
    decode (unary body.length ++ (body ++ data)) = decodeBody body := by
  simp [decode, readNat_unary_append]

def symbolBits : Symbol → List Bool
  | .blank => unary 0
  | .zero => unary 1
  | .one => unary 2

def directionBits : Direction → List Bool
  | .left => unary 0
  | .stay => unary 1
  | .right => unary 2

def outputBits : Output → List Bool
  | .zero => unary 0
  | .pos => unary 1
  | .neg => unary 2

def moveBits (m : Symbol × Direction) : List Bool := symbolBits m.1 ++ directionBits m.2

def transitionBits (t : Transition) : List Bool :=
  unary t.state ++ directionBits t.inputMove ++ t.workMoves.flatMap moveBits

def actionBits : Action → List Bool
  | .halt out => unary 0 ++ outputBits out
  | .step t => unary 1 ++ transitionBits t
  | .branch s t => unary 2 ++ transitionBits s ++ transitionBits t

def ruleBits (r : Rule) : List Bool :=
  unary r.state ++ symbolBits r.inputSymbol ++ r.workSymbols.flatMap symbolBits ++ actionBits r.action

def bodyBits (p : Program) : List Bool :=
  unary p.workTapes ++ unary p.table.length ++ p.table.flatMap ruleBits

/-- Write a self-delimiting program prefix. -/
def encode (p : Program) : List Bool := unary (bodyBits p).length ++ bodyBits p

/-- Each transition acts on exactly the specified number of work tapes. -/
def ActionArity (k : ℕ) : Action → Prop
  | .halt _ => True
  | .step t => t.workMoves.length = k
  | .branch s t => s.workMoves.length = k ∧ t.workMoves.length = k

/-- A deterministic transition-table lookup, with one test and one update per work tape. -/
def WellFormed (p : Program) : Prop :=
  (p.table.map (fun r => (r.state, r.inputSymbol, r.workSymbols))).Nodup ∧
  ∀ r ∈ p.table, r.workSymbols.length = p.workTapes ∧ ActionArity p.workTapes r.action

private abbrev Reads {α : Type} (f : Parser α) (bits : List Bool) (a : α) : Prop :=
  ∀ rest, f.run (bits ++ rest) = some (a, rest)

private theorem reads_nat (n : ℕ) (rest : List Bool) :
    natField.run (unary n ++ rest) = some (n, rest) := readNat_unary_append n rest

private theorem reads_symbol (s : Symbol) : Reads symbol (symbolBits s) s := by
  cases s <;> exact fun _ => rfl

private theorem reads_direction (d : Direction) : Reads direction (directionBits d) d := by
  cases d <;> exact fun _ => rfl

private theorem reads_output (o : Output) : Reads (three .zero .pos .neg) (outputBits o) o := by
  cases o <;> exact fun _ => rfl

private theorem reads_fields {α : Type} {field : Parser α} {bits : α → List Bool} (xs : List α)
    (h : ∀ x ∈ xs, Reads field (bits x) x) :
    Reads (readFields field xs.length) (xs.flatMap bits) xs := by
  induction xs with
  | nil => exact fun _ => rfl
  | cons x xs ih =>
    intro rest
    simp [readFields, List.append_assoc, StateT.run_bind, h x (by simp),
      ih (fun a ha => h a (by simp [ha]))]

private theorem reads_move (m : Symbol × Direction) :
    Reads (Prod.mk <$> symbol <*> direction) (moveBits m) m := by
  intro rest
  simp [moveBits, List.append_assoc, StateT.run_seq, StateT.run_map, reads_symbol,
    reads_direction]

private theorem reads_transition {k : ℕ} (t : Transition) (ht : t.workMoves.length = k) :
    Reads (transition k) (transitionBits t) t := by
  subst k
  intro rest
  simp [transition, transitionBits, List.append_assoc, StateT.run_bind, reads_nat,
    reads_direction, reads_fields _ (fun x _ => reads_move x)]

private theorem reads_action {k : ℕ} (a : Action) (ha : ActionArity k a) :
    Reads (action k) (actionBits a) a := by
  intro rest
  cases a with
  | halt o =>
    simp [action, actionBits, List.append_assoc, StateT.run_bind, reads_nat,
      reads_output]
  | step t =>
    simp [action, actionBits, List.append_assoc, StateT.run_bind, reads_nat,
      reads_transition t ha]
  | branch s t =>
    simp [action, actionBits, List.append_assoc, StateT.run_bind, reads_nat,
      reads_transition s ha.1, reads_transition t ha.2]

private theorem reads_rule {k : ℕ} (r : Rule)
    (hr : r.workSymbols.length = k ∧ ActionArity k r.action) :
    Reads (rule k) (ruleBits r) r := by
  obtain ⟨rfl, ha⟩ := hr
  intro rest
  simp [rule, ruleBits, List.append_assoc, StateT.run_bind, reads_nat,
    reads_symbol, reads_fields _ (fun x _ => reads_symbol x), reads_action r.action ha]

/-- Every well-formed program is represented and can be followed by arbitrary input data. -/
theorem decode_encode_append (p : Program) (hp : WellFormed p) (data : List Bool) :
    decode (encode p ++ data) = some p := by
  have ht := reads_fields p.table (fun r hr => reads_rule r (hp.2 r hr)) []
  simp only [List.append_nil] at ht
  rw [encode, List.append_assoc, decode_frame_append]
  simp [decodeBody, bodyBits, List.append_assoc, readNat_unary_append, table, reads_nat,
    StateT.run_bind, ht, hp.1]

private theorem readNat_length {bits rest : List Bool} {k : ℕ}
    (h : readNat bits = some (k, rest)) : k + 1 + rest.length = bits.length := by
  induction bits generalizing k rest with
  | nil => simp [readNat] at h
  | cons b bs ih =>
    cases b with
    | false =>
      obtain ⟨rfl, rfl⟩ := (by simpa [readNat] using h : 0 = k ∧ bs = rest)
      simp [Nat.add_comm]
    | true =>
      cases h' : readNat bs with
      | none => simp [readNat, h'] at h
      | some pair =>
        obtain ⟨m, tail⟩ := pair
        simp [readNat, h'] at h
        have := ih h'
        obtain ⟨rfl, rfl⟩ := h
        simp
        omega

private theorem readFields_length {α : Type} (field : Parser α) {n : ℕ}
    {bits rest : List Bool} {xs : List α}
    (h : (readFields field n).run bits = some (xs, rest)) : xs.length = n := by
  induction n generalizing bits xs with
  | zero =>
    change some ([], bits) = some (xs, rest) at h
    cases h
    rfl
  | succ n ih =>
    change (do
      let (a, mid) ← field.run bits
      let (ys, tail) ← (readFields field n).run mid
      return (a :: ys, tail)) = _ at h
    cases he : field.run bits with
    | none => simp [he] at h
    | some pair =>
      obtain ⟨a, mid⟩ := pair
      cases hy : (readFields field n).run mid with
      | none => simp [he, hy] at h
      | some pair =>
        obtain ⟨ys, tail⟩ := pair
        simp [he, hy] at h
        rcases h with ⟨rfl, rfl⟩
        simp [ih hy]

private theorem table_bound {k : ℕ} {bits rest : List Bool} {rs : List Rule}
    (h : (table k).run bits = some (rs, rest)) : rs.length ≤ bits.length := by
  simp only [table, natField, StateT.run_bind] at h
  change (do
    let p ← readNat bits
    let q ← (readFields (rule k) p.1).run p.2
    let u ← (guard (q.1.map (fun (r : Rule) => (r.state, r.inputSymbol, r.workSymbols))).Nodup :
      Parser Unit).run q.2
    pure (q.1, u.2)) = _ at h
  cases he : readNat bits with
  | none => simp [he] at h
  | some pair =>
    obtain ⟨m, mid⟩ := pair
    cases hr : (readFields (rule k) m).run mid with
    | none => simp [he, hr] at h
    | some pair =>
      obtain ⟨rows, tail⟩ := pair
      have hlen := readFields_length _ hr
      have hbound := readNat_length he
      by_cases hv : (rows.map (fun r => (r.state, r.inputSymbol, r.workSymbols))).Nodup
      · simp [he, hr, guard, hv] at h
        obtain ⟨rfl, rfl⟩ := h
        omega
      · simp [he, hr, guard, hv] at h

/-- The tape count and the number of transition rules of a decoded program are both
bounded by the whole input length. -/
theorem decode_size_bounds {bits : List Bool} {p : Program} (h : decode bits = some p) :
    p.workTapes ≤ bits.length ∧ p.table.length ≤ bits.length := by
  cases hn : readNat bits with
  | none => simp [decode, hn] at h
  | some frame =>
    obtain ⟨len, rest⟩ := frame
    by_cases hlen : len ≤ rest.length
    · simp [decode, hn, hlen] at h
      cases ht : readNat (rest.take len) with
      | none => simp [decodeBody, ht] at h
      | some fields =>
        obtain ⟨k, data⟩ := fields
        cases hr : (table k).run data with
        | none => simp [decodeBody, ht, hr] at h
        | some result =>
          obtain ⟨rs, rem⟩ := result
          cases rem with
          | nil =>
            simp [decodeBody, ht, hr] at h
            subst p
            have hk := readNat_length ht
            have hrule := table_bound hr
            have hl := readNat_length hn
            simp at hk
            change k ≤ bits.length ∧ rs.length ≤ bits.length
            omega
          | cons => simp [decodeBody, ht, hr] at h
    · simp [decode, hn, hlen] at h

/-- Every configuration reached before the signed-witness clock expires occupies only
polynomially many tape cells, also when the program and its tape count vary with its input. -/
theorem reachable_cells_le {bits : List Bool} {p : Program} {t : ℕ} {c : Config}
    (hp : decode bits = some p) (h : p.Reachable bits t c) (ht : t ≤ bits.length ^ 100) :
    c.cells ≤ max 1 bits.length + bits.length ^ 100 + bits.length * (1 + bits.length ^ 100) :=
  h.cells_le.trans (Nat.add_le_add (Nat.add_le_add_left ht _) (Nat.mul_le_mul
    (decode_size_bounds hp).1 (Nat.add_le_add_left ht 1)))

/-- A single interpreted transition checks at most quadratically many work symbols. -/
theorem lookup_comparisons_le {bits : List Bool} {p : Program} {t : ℕ} {c : Config}
    (hp : decode bits = some p) (h : p.Reachable bits t c) :
    (scanRules c p.table).2 ≤ bits.length ^ 2 := by
  rw [pow_two]
  obtain ⟨hk, hr⟩ := decode_size_bounds hp
  exact (scanRules_spec _ _).2.trans (Nat.mul_le_mul hr (h.tape_bounds.1.le.trans hk))

/-- All successor states fit the indicated bound. Halting programs have no successors. -/
def ActionStateBound (bound : ℕ) : Action → Prop
  | .halt _ => True
  | .step t => t.state ≤ bound
  | .branch s t => s.state ≤ bound ∧ t.state ≤ bound

private theorem flatMap_length_le {α β : Type*} (l : List α) (f : α → List β) (k : ℕ)
    (h : ∀ a ∈ l, (f a).length ≤ k) : (l.flatMap f).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    exact (Nat.add_le_add (h _ (by simp)) (ih (fun b hb => h _ (by simp [hb])))).trans_eq
      (Nat.add_comm ..)

private theorem symbolBits_length_le (s : Symbol) : (symbolBits s).length ≤ 3 := by
  cases s <;> decide

private theorem directionBits_length_le (d : Direction) : (directionBits d).length ≤ 3 := by
  cases d <;> decide

private theorem transitionBits_length_oneTape {bound : ℕ} (t : Transition)
    (h : t.workMoves.length = 1) (hs : t.state ≤ bound) : (transitionBits t).length ≤ bound + 10 := by
  have hm := flatMap_length_le t.workMoves moveBits 6 (fun m _ => by
    have hd := directionBits_length_le m.2
    have hw := symbolBits_length_le m.1
    simpa only [moveBits, List.length_append] using Nat.add_le_add hw hd)
  rw [h, one_mul] at hm
  have hd := directionBits_length_le t.inputMove
  simp only [transitionBits, List.length_append, unary, List.length_replicate,
    List.length_cons, List.length_nil] at *
  omega

private theorem actionBits_length_oneTape {bound : ℕ} (a : Action)
    (h : ActionArity 1 a) (hs : ActionStateBound bound a) :
    (actionBits a).length ≤ 2 * bound + 23 := by
  cases a with
  | halt o =>
    cases o <;> simp [actionBits, outputBits, unary]
  | step t =>
    have := transitionBits_length_oneTape t h hs
    simp [actionBits, unary]
    omega
  | branch s t =>
    have := transitionBits_length_oneTape s h.1 hs.1
    have := transitionBits_length_oneTape t h.2 hs.2
    simp [actionBits, unary]
    omega

/-- The unary encoding of a one-work-tape program is linear in the table length for a
fixed bound on state names. The bound includes both the rules and their destinations. -/
theorem encode_length_oneTape_le (p : Program) (bound : ℕ) (hk : p.workTapes = 1)
    (hp : WellFormed p) (h : ∀ r ∈ p.table, r.state ≤ bound ∧ ActionStateBound bound r.action) :
    (encode p).length ≤ (p.table.length + 1) * (8 * bound + 100) := by
  have hrows := flatMap_length_le p.table ruleBits (3 * bound + 30) (by
    intro r hr
    obtain ⟨hw, ha⟩ := hp.2 r hr
    rw [hk] at hw ha
    obtain ⟨hs, hu⟩ := h r hr
    have hhead := symbolBits_length_le r.inputSymbol
    have hwork := flatMap_length_le r.workSymbols symbolBits 3 (fun s _ => symbolBits_length_le s)
    rw [hw, one_mul] at hwork
    have hact := actionBits_length_oneTape r.action ha hu
    simp only [ruleBits, unary, List.length_append, List.length_replicate, List.length_cons,
      List.length_nil]
    omega)
  simp only [encode, bodyBits, unary, List.length_append, List.length_cons, List.length_nil,
    List.length_replicate, hk]
  rw [Nat.mul_add] at hrows ⊢
  simp only [Nat.add_mul, Nat.one_mul, Nat.mul_left_comm p.table.length] at hrows ⊢
  omega

end ProgramCode

/-- The integer path sum of the program at the start of `x`, with the clock `n^100`. -/
def signedWitness {n : ℕ} (x : Fin n → Bool) : ℤ :=
  let bits := List.ofFn x
  match ProgramCode.decode bits with
  | none => 0
  | some p => pathSum p bits (n ^ 100)

theorem abs_signedWitness_le {n : ℕ} (x : Fin n → Bool) :
    |signedWitness x| ≤ (2 : ℤ) ^ (n ^ 100) := by
  simp only [signedWitness]
  split
  · simp
  · apply abs_pathSum_le

/-- Deterministic signed verifier, with exactly as many guess bits as clock steps. -/
def signedVerifier {n : ℕ} (x : Fin n → Bool) (guesses : Fin (n ^ 100) → Bool) : Output :=
  let bits := List.ofFn x
  match ProgramCode.decode bits with
  | none => .zero
  | some p => paddedOutput p.next (n ^ 100) (p.initial bits) guesses

/-- Unused guesses are required to be zero, so padding does not change the multiplicity of paths. -/
theorem signedWitness_eq_sum_verifier {n : ℕ} (x : Fin n → Bool) :
    signedWitness x = ∑ guesses, (signedVerifier x guesses).value := by
  unfold signedWitness signedVerifier
  dsimp only
  cases h : ProgramCode.decode (List.ofFn x) with
  | none => simp [Output.value]
  | some p => exact (sum_paddedRun p.next (n ^ 100) (p.initial _) (le_refl _)).symm

/-- The explicit comparison family `P_n^*`, with its integral coefficients mapped to `R`. -/
noncomputable def signedWitnessPolynomial (R : Type*) [CommRing R] (n : ℕ) :
    MvPolynomial (Fin n × Bool) R :=
  ∑ x : Fin n → Bool, MvPolynomial.C (signedWitness x : R) *
    ∏ i, MvPolynomial.X (i, x i)

theorem signedWitnessPolynomial_isHomogeneous (R : Type*) [CommRing R] (n : ℕ) :
    (signedWitnessPolynomial R n).IsHomogeneous n := by
  apply MvPolynomial.IsHomogeneous.sum
  intro x _
  apply MvPolynomial.IsHomogeneous.C_mul
  simpa using MvPolynomial.IsHomogeneous.prod (Finset.univ : Finset (Fin n))
    (fun i => MvPolynomial.X (R := R) (i, x i)) (fun _ => 1)
    (fun i _ => MvPolynomial.isHomogeneous_X R (i, x i))

/-- Selecting one variable in each pair recovers the associated signed path sum. -/
theorem eval_signedWitnessPolynomial (R : Type*) [CommRing R] {n : ℕ} (x : Fin n → Bool) :
    MvPolynomial.eval (fun p : Fin n × Bool => if p.2 = x p.1 then 1 else 0)
      (signedWitnessPolynomial R n) = (signedWitness x : R) := by
  classical
  rw [signedWitnessPolynomial, map_sum, Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
    simp only [map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]
    have h : (∏ i, (if y i = x i then (1 : R) else 0)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [hj]
    rw [h, mul_zero]
  · simp

/-- Specialization to a field (or ring) takes the coefficient-wise image of the integral family. -/
theorem map_signedWitnessPolynomial (R : Type*) [CommRing R] (n : ℕ) :
    MvPolynomial.map (Int.castRingHom R) (signedWitnessPolynomial ℤ n) =
    signedWitnessPolynomial R n := by
  simp [signedWitnessPolynomial]

end SpectralBooks
end LinearAlgebra
end OAI
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.SiteTensor.AddLaws
section
/-!
# Relabeling laws for direct sums of site tensors
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor

variable {I K : Type*} [Fintype I] [AddCommMonoid K]
variable {A B C : I → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, Fintype (C i)]

private theorem pushCoeff_relabel {X Y Z : Type*} [Fintype X]
    (e : Y ≃ Z) (f : X → Y) (g : X → Z) (h : ∀ x, e (f x) = g x)
    (T : X → K) (y : Y) : pushCoeff f T y = pushCoeff g T (e y) := by
  classical
  unfold pushCoeff
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← h, e.injective.eq_iff]

private theorem pushCoeff_add_apply {X Y : Type*} [Fintype X]
    (f : X → Y) (T U : X → K) (y : Y) :
    pushCoeff f (fun x => T x + U x) y = pushCoeff f T y + pushCoeff f U y :=
  congrFun (pushCoeff_add f T U) y

/-- Interchanging the two summands interchanges their tags at every site. -/
theorem sumCoeff_comm (T : (∀ i, A i) → K) (U : (∀ i, B i) → K)
    (x : ∀ i, A i ⊕ B i) :
    sumCoeff T U x = sumCoeff U T (fun i => Equiv.sumComm _ _ (x i)) := by
  let e := Equiv.piCongrRight fun i => Equiv.sumComm (A i) (B i)
  unfold sumCoeff
  rw [add_comm]
  exact congrArg₂ (· + ·) (pushCoeff_relabel e _ _ (fun _ => rfl) U x)
    (pushCoeff_relabel e _ _ (fun _ => rfl) T x)

/-- Reassociating three direct summands reassociates their tags site by site. -/
theorem sumCoeff_assoc (T : (∀ i, A i) → K) (U : (∀ i, B i) → K) (V : (∀ i, C i) → K)
    (x : ∀ i, (A i ⊕ B i) ⊕ C i) :
    sumCoeff (sumCoeff T U) V x =
      sumCoeff T (sumCoeff U V) (fun i => Equiv.sumAssoc _ _ _ (x i)) := by
  let e := Equiv.piCongrRight fun i => Equiv.sumAssoc (A i) (B i) (C i)
  unfold sumCoeff
  simp_rw [pushCoeff_add_apply, pushCoeff_comp, add_assoc]
  exact congrArg₂ (· + ·) (pushCoeff_relabel e _ _ (fun _ => rfl) T x)
    (congrArg₂ (· + ·) (pushCoeff_relabel e _ _ (fun _ => rfl) U x)
      (pushCoeff_relabel e _ _ (fun _ => rfl) V x))

/-- Adding the tensor with empty local bases on the right preserves coefficients. -/
theorem sumCoeff_zero [∀ i, IsEmpty (B i)] (T : (∀ i, A i) → K) (x : ∀ i, A i ⊕ B i) :
    sumCoeff T (0 : (∀ i, B i) → K) x = T (fun i => Equiv.sumEmpty _ _ (x i)) := by
  let e := Equiv.piCongrRight fun i => Equiv.sumEmpty (A i) (B i)
  unfold sumCoeff
  rw [pushCoeff_relabel e _ (Equiv.refl _) (fun _ => rfl) T, pushCoeff_equiv]
  simp only [pushCoeff, Pi.zero_apply, ite_self, Finset.sum_const_zero, add_zero]
  rfl

/-- Adding the tensor with empty local bases on the left preserves coefficients. -/
theorem zero_sumCoeff [∀ i, IsEmpty (A i)] (U : (∀ i, B i) → K) (x : ∀ i, A i ⊕ B i) :
    sumCoeff (0 : (∀ i, A i) → K) U x = U (fun i => Equiv.emptySum _ _ (x i)) := by
  rw [sumCoeff_comm, sumCoeff_zero]
  rfl

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.SiteTensor.Distrib
section
/-! # Tensor product distributes over the direct sum

The relabeling at each site sends a paired index with a left (respectively,
right) tag to a left (respectively, right) tagged pair. All sites must choose
the same tag for a coefficient of the direct sum to contribute.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

variable {I K : Type*} [Fintype I] [Nonempty I] [CommSemiring K]
  {A B C : I → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, Fintype (C i)]

/-- Left distributivity of the coefficient tensor product over the direct
sum, up to the canonical relabeling at each site. -/
theorem sumCoeff_product_distrib (T : (∀ i, A i) → K) (U : (∀ i, B i) → K)
    (V : (∀ i, C i) → K) (x : ∀ i, A i × (B i ⊕ C i)) :
    T (fun i => (x i).1) * sumCoeff U V (fun i => (x i).2) =
      sumCoeff (fun y : ∀ i, A i × B i => T (fun i => (y i).1) * U (fun i => (y i).2))
        (fun y : ∀ i, A i × C i => T (fun i => (y i).1) * V (fun i => (y i).2))
        (fun i => Equiv.prodSumDistrib _ _ _ (x i)) := by
  classical
  let u (i : I) := (x i).1
  let v (i : I) := (x i).2
  change T u * sumCoeff U V v = sumCoeff _ _ (fun i => Equiv.prodSumDistrib _ _ _ (u i, v i))
  generalize v = w
  by_cases hl : ∃ y : ∀ i, B i, (fun i => Sum.inl (y i)) = w
  · obtain ⟨y, rfl⟩ := hl
    simp only [Equiv.prodSumDistrib_apply_left, sumCoeff_inl]
  by_cases hr : ∃ y : ∀ i, C i, (fun i => Sum.inr (y i)) = w
  · obtain ⟨y, rfl⟩ := hr
    simp only [Equiv.prodSumDistrib_apply_right, sumCoeff_inr]
  have hleft (z : ∀ i, A i × B i) :
      (fun i => Sum.inl (z i)) ≠ (fun i => Equiv.prodSumDistrib _ _ _ (u i, w i)) := by
    intro eq
    refine hl ⟨fun i => (z i).2, funext fun i => ?_⟩
    have h := congrArg (fun t => ((Equiv.prodSumDistrib (A i) (B i) (C i)).symm t).2)
      (congrFun eq i)
    simpa using h
  have hright (z : ∀ i, A i × C i) :
      (fun i => Sum.inr (z i)) ≠ (fun i => Equiv.prodSumDistrib _ _ _ (u i, w i)) := by
    intro eq
    refine hr ⟨fun i => (z i).2, funext fun i => ?_⟩
    have h := congrArg (fun t => ((Equiv.prodSumDistrib (A i) (B i) (C i)).symm t).2)
      (congrFun eq i)
    simpa using h
  rw [sumCoeff_mixed _ _ _ (not_exists.mp hl) (not_exists.mp hr),
    sumCoeff_mixed _ _ _ hleft hright, mul_zero]

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.SiteTensor.Push
section
/-! # Padding the local coordinate spaces with zeros -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor

open Crossing

variable {I K : Type*} [Fintype I] [CommSemiring K]
variable {A B : I → Type*} [∀ i, Fintype (A i)]

/-- Pushing the coefficients along local functions is a restriction, with each
basis vector sent to the basis vector indexed by its image. -/
theorem pushCoeff_restricts (f : ∀ i, A i → B i) (X : (∀ i, A i) → K) :
    IsRestriction (pushCoeff (fun x i => f i (x i)) X) X := by
  refine ⟨fun i b a => if f i a = b then 1 else 0, fun x => ?_⟩
  simp only [pushCoeff, Fintype.prod_boole, ← funext_iff, mul_ite, mul_one, mul_zero]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> simp_all

/-- An injection of basis indices at each site pads a tensor with zeros.
The coordinate projections restrict the padded tensor back to the original. -/
theorem equivalent_pushCoeff [∀ i, Fintype (B i)] (f : ∀ i, A i ↪ B i)
    (X : (∀ i, A i) → K) :
    IsRestriction X (pushCoeff (fun x i => f i (x i)) X) ∧
    IsRestriction (pushCoeff (fun x i => f i (x i)) X) X := by
  refine ⟨?_, pushCoeff_restricts (fun i => f i) X⟩
  refine ⟨fun i a b => if b = f i a then 1 else 0, fun x => ?_⟩
  rw [sum_pushCoeff_mul]
  simp [Fintype.prod_boole, ← funext_iff, mul_ite]

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw
section
/-! # Finite coefficient tensors and local restriction

The coordinate type at each site is arbitrary and finite. Keeping the local
types in the format lets the tensor product use pairs of basis indices and the
direct sum use disjoint unions. Mutual restriction identifies changes of basis
and redundant local dimensions.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v u w

/-- A finite local format, together with the tensor's coefficients. -/
structure Raw (I : Type u) (K : Type w) where
  Leg : I → Type v
  finiteLeg : ∀ i, Fintype (Leg i)
  coeff : (∀ i, Leg i) → K

attribute [instance] Raw.finiteLeg

namespace Raw

variable {I : Type u} {K : Type w}

noncomputable section
open scoped Classical

/-- Restriction by one matrix at each site, expressed in the chosen bases. -/
abbrev Restricts [Fintype I] [CommSemiring K] (X Y : Raw.{v} I K) :=
  Crossing.IsRestriction X.coeff Y.coeff

/-- The equivalence relation used to form the tensor semiring. -/
def Equivalent [Fintype I] [CommSemiring K] (X Y : Raw.{v} I K) : Prop :=
  X.Restricts Y ∧ Y.Restricts X

/-- Mutual restriction is a setoid by composition of local matrices. -/
def setoid (I : Type u) (K : Type w) [Fintype I] [CommSemiring K] : Setoid (Raw.{v} I K) where
  r := Equivalent
  iseqv := ⟨fun X => ⟨restrict_refl X.coeff, restrict_refl X.coeff⟩,
    fun h => And.symm h, fun h g => ⟨restrict_trans h.1 g.1, restrict_trans g.2 h.2⟩⟩

/-- Relabeling each coordinate basis by a bijection preserves mutual restriction. -/
theorem reindex_equivalent [Fintype I] [CommSemiring K] {X Y : Raw.{v} I K}
    (e : ∀ i, X.Leg i ≃ Y.Leg i) (h : ∀ x, X.coeff x = Y.coeff (fun i => e i (x i))) :
    X.Equivalent Y := by
  refine ⟨restrict_of_equiv e h, restrict_of_equiv (fun i => (e i).symm) ?_⟩
  intro y
  simpa using (h (fun i => (e i).symm (y i))).symm

/-- The empty local format represents the additive identity. -/
def zero (I : Type u) (K : Type w) [Zero K] : Raw.{v} I K :=
  ⟨fun _ => PEmpty, fun _ => inferInstance, fun _ => 0⟩

/-- The scalar unit has one basis vector at each site. -/
def one (I : Type u) (K : Type w) [One K] : Raw.{v} I K :=
  ⟨fun _ => PUnit, fun _ => inferInstance, fun _ => 1⟩

/-- Tensor multiplication groups the two local factors at each site. -/
def mul [Mul K] (X Y : Raw.{v} I K) : Raw.{v} I K :=
  ⟨fun i => X.Leg i × Y.Leg i, fun _ => inferInstance,
    fun x => X.coeff (fun i => (x i).1) * Y.coeff (fun i => (x i).2)⟩

/-- The common-label diagonal, with one summand per label. -/
def diagonal (I : Type u) (K : Type w) (α : Type v) [Fintype α] [CommSemiring K] : Raw.{v} I K :=
  ⟨fun _ => α, fun _ => inferInstance, fun x => ∑ a : α, if x = fun _ => a then 1 else 0⟩

end
end Raw

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.SiteTensor.Sum
section
/-! # Direct sums preserve tensor restrictions -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor

open Crossing

variable {I : Type*} [Fintype I] {K : Type*} [CommSemiring K]
variable {A B C D : I → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    [∀ i, Fintype (C i)] [∀ i, Fintype (D i)]

omit [∀ i, Fintype (C i)] in
/-- Pushing output indices after a restriction sums the rows of each local matrix
over the corresponding fibers. -/
theorem pushCoeff_restriction {X : (∀ i, B i) → K} {T : (∀ i, A i) → K}
    (M : ∀ i, B i → A i → K)
    (hM : ∀ x, X x = ∑ a, T a * ∏ i, M i (x i) (a i))
    (f : ∀ i, B i → C i) (y : ∀ i, C i) :
    pushCoeff (fun x i => f i (x i)) X y =
      ∑ a, T a * ∏ i, ∑ b, if f i b = y i then M i b (a i) else 0 := by
  simp only [Fintype.prod_sum, Finset.mul_sum, Fintype.prod_ite_zero, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  unfold pushCoeff
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hM x, funext_iff]
  split <;> simp [*]

/-- Apply the two given restrictions on their respective diagonal blocks. -/
theorem restrict_sum {X : (∀ i, B i) → K} {Y : (∀ i, D i) → K}
    {T : (∀ i, A i) → K} {U : (∀ i, C i) → K}
    (h : IsRestriction X T) (h' : IsRestriction Y U) :
    IsRestriction (sumCoeff X Y) (sumCoeff T U) := by
  obtain ⟨M, hM⟩ := h
  obtain ⟨N, hN⟩ := h'
  let L (i : I) : B i ⊕ D i → A i ⊕ C i → K
    | .inl b, .inl a => M i b a
    | .inr d, .inr c => N i d c
    | _, _ => 0
  refine ⟨L, fun y => ?_⟩
  simp only [sumCoeff, add_mul, Finset.sum_add_distrib, sum_pushCoeff_mul]
  rw [pushCoeff_restriction M hM, pushCoeff_restriction N hN]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => congrArg (T a * ·) ?_
    refine Finset.prod_congr rfl fun i _ => ?_
    cases y i <;> simp [L]
  · refine Finset.sum_congr rfl fun c _ => congrArg (U c * ·) ?_
    refine Finset.prod_congr rfl fun i _ => ?_
    cases y i <;> simp [L]

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

-- MODULE OAI.Fused.B0101
section
-- SOURCE OAI.Geometry.HyperbolicGroups.TriangleEdgeIntersection
section
namespace OAI

/-! A nondegenerate triangular simplex meets every edge in its boundary. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
open TriangleSquare
variable {V : Type*} [Fintype V] [DecidableEq V] {K : AbstractSimplicialComplex V}

lemma triangle_boundary_of_edge {a b c d e : V} (h : {a,b,c} ∈ K.faces)
    (hi : Function.Injective ![a,b,c]) (h' : {d,e} ∈ K.faces)
    (z : Triangle) (r : I) (he : (trianglePoint h z).val = edgePath K h' r) :
    (∃ s, z = quotient (s,0)) ∨ (∃ s, z = quotient (0,s)) ∨ (∃ s, z = quotient (1,s)) := by
  have hab : a ≠ b := by intro hh; have := hi (a₁:=0) (a₂:=1) hh; exact (by decide : (0:Fin 3) ≠ 1) this
  have hac : a ≠ c := by intro hh; have := hi (a₁:=0) (a₂:=2) hh; exact (by decide : (0:Fin 3) ≠ 2) this
  have hbc : b ≠ c := by intro hh; have := hi (a₁:=1) (a₂:=2) hh; exact (by decide : (1:Fin 3) ≠ 2) this
  have hn : ¬ ({a,b,c} : Finset V) ⊆ {d,e} := by
    intro hs
    have hc := Finset.card_le_card hs
    have hc' := Finset.card_le_two (a:=d) (b:=e)
    have h3 : ({a,b,c} : Finset V).card = 3 := by simp [hab,hac,hbc]
    omega
  obtain ⟨j,hj,hjn⟩ := Finset.not_subset.mp hn
  have hz (i : Fin 3) (hij : ![a,b,c] i = j) : z.val i = 0 := by
    rw [←trianglePoint_coordinate h hi z i,hij]
    have hh := congrArg (fun x : Carrier K => x.val j) he
    rw [edgePath_coordinate] at hh
    have hd : j ≠ d := fun h => hjn (by simp [h])
    have he : j ≠ e := fun h => hjn (by simp [h])
    simpa [hd,he] using hh
  simp only [Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl|rfl|rfl
  · exact Or.inr (Or.inr ⟨_,eq_right_of_zero z (hz 0 rfl)⟩)
  · exact Or.inr (Or.inl ⟨_,eq_left_of_zero z (hz 1 rfl)⟩)
  · exact Or.inl ⟨_,eq_bottom_of_zero z (hz 2 rfl)⟩

end HyperbolicObstruction.FinitePolyhedron.Voltage
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.VoltageFacePrisms
section
namespace OAI

/-! Constructions of the actual face-prism input: every edge, and every
nondegenerate triangle with a literal three-sided contracting prism. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
open TriangleSquare
variable {V : Type*} [Fintype V] [DecidableEq V] {K : AbstractSimplicialComplex V}
  {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  (v : Voltage K G) (z : v.TotalSpace) (E : v.EdgePrisms z)

variable {a b : V} (h : {a,b} ∈ K.faces)
def edgeFacePrism : v.FacePrism z E {a,b} h where
  anchor := a
  mem_anchor := by simp
  H g := (E.H h g).comp ⟨fun tx => (tx.1,edgeParameter tx.2),
    continuous_fst.prodMk ((edgeParameter_continuous a b).comp continuous_snd)⟩
  initial g x := by
    change E.H h g (0,edgeParameter x) = _
    rw [E.initial]
    change v.faceLift h (a := a) (by simp) g (edgePoint h (edgeParameter x)) = _
    rw [edgePoint_parameter]
  final g x := E.final h g (edgeParameter x)
  edge h' g k t r x he := by
    apply E.agree
    change v.faceLift h (a := a) (by simp) g (edgePoint h (edgeParameter x)) = _
    rw [edgePoint_parameter]
    exact he

variable {c : V} (ht : {a,b,c} ∈ K.faces) (hi : Function.Injective ![a,b,c])
variable (H : G → C(I × Triangle,v.TotalSpace))
  (h0 : ∀ g p, H g (0,p) = v.triangleLift ht g p)
  (h1 : ∀ g p, H g (1,p) = z)
  (hb : ∀ g t r, H g (t,quotient (r,0)) = E.H (edge_of_subset K ht (by simp) (by simp) : {a,b} ∈ K.faces) g (t,r))
  (hl : ∀ g t r, H g (t,quotient (0,r)) = E.H (edge_of_subset K ht (by simp) (by simp) : {a,c} ∈ K.faces) g (t,r))
  (hr : ∀ g t r, H g (t,quotient (1,r)) = E.H (edge_of_subset K ht (by simp) (by simp) : {b,c} ∈ K.faces) (g*v.value a b) (t,r))

lemma triangleCoordinates_symm_point (x : closedFace (K := K) {a,b,c}) :
    trianglePoint ht ((triangleCoordinates ht hi).symm x) = x := by
  rw [←triangleCoordinates_apply ht hi,(triangleCoordinates ht hi).apply_symm_apply]

include hi hb hl hr in
lemma trianglePrism_edge_agree {d e : V} (h' : {d,e} ∈ K.faces) (g k : G) (t r : I)
    (p : Triangle) (he : v.triangleLift ht g p = v.edgeLift h' k r) :
    H g (t,p) = E.H h' k (t,r) := by
  have hp : (trianglePoint ht p).val = edgePath K h' r := congrArg v.proj he
  rcases triangle_boundary_of_edge ht hi h' p r hp with ⟨s,rfl⟩|⟨s,rfl⟩|⟨s,rfl⟩
  · rw [hb]
    apply E.agree
    exact (v.triangleLift_bottom ht g s).symm.trans he
  · rw [hl]
    apply E.agree
    exact (v.triangleLift_left ht g s).symm.trans he
  · rw [hr]
    apply E.agree
    exact (v.triangleLift_right ht g s).symm.trans he

def triangleFacePrism : v.FacePrism z E {a,b,c} ht where
  anchor := a
  mem_anchor := by simp
  H g := (H g).comp ((ContinuousMap.id I).prodMap
    ⟨(triangleCoordinates ht hi).symm,(triangleCoordinates ht hi).symm.continuous⟩)
  initial g x := by
    change H g (0,(triangleCoordinates ht hi).symm x) = _
    rw [h0]
    change v.faceLift ht (a := a) (by simp) g (trianglePoint ht ((triangleCoordinates ht hi).symm x)) = _
    rw [triangleCoordinates_symm_point ht hi]
  final g x := h1 g ((triangleCoordinates ht hi).symm x)
  edge h' g k t r x he := by
    apply v.trianglePrism_edge_agree z E ht hi H hb hl hr
    change v.faceLift ht (a := a) (by simp) g (trianglePoint ht ((triangleCoordinates ht hi).symm x)) = _
    rw [triangleCoordinates_symm_point ht hi]
    exact he

variable (hd : ∀ s ∈ K.faces, s.card ≤ 3)
  (hf : ∀ s (hs : s ∈ K.faces), s.card = 3 → Nonempty (v.FacePrism z E s hs))
include hd hf in
lemma facePrism_exists (s : Finset V) (hs : s ∈ K.faces) : Nonempty (v.FacePrism z E s hs) := by
  by_cases hc : s.card ≤ 2
  · obtain ⟨a,b,rfl⟩ := nonempty_pair_of_card_le_two (K.isRelLowerSet_faces hs).1 hc
    exact ⟨v.edgeFacePrism z E hs⟩
  · exact hf s hs (by have := hd s hs; omega)

def fromTrianglePrisms : C(I × v.TotalSpace,v.TotalSpace) :=
  v.contraction z E (fun s hs => Classical.choice (v.facePrism_exists z E hd hf s hs)) hd

lemma fromTrianglePrisms_initial (e : v.TotalSpace) : v.fromTrianglePrisms z E hd hf (0,e) = e :=
  v.contraction_initial z E _ hd e
lemma fromTrianglePrisms_final (e : v.TotalSpace) : v.fromTrianglePrisms z E hd hf (1,e) = z :=
  v.contraction_final z E _ hd e

lemma fromTrianglePrisms_edge {a b : V} (h : {a,b} ∈ K.faces) (g : G) (t r : I) :
    v.fromTrianglePrisms z E hd hf (t,v.edgeLift h g r) = E.H h g (t,r) :=
  v.contraction_edge z E _ hd h g t r

end HyperbolicObstruction.FinitePolyhedron.Voltage
end

end OAI
end
end

-- MODULE OAI.Fused.B0111
section
-- SOURCE OAI.Geometry.HyperbolicGroups.CATZeroFurther
section
namespace OAI

section
section
noncomputable section
open scoped Topology ContinuousMap
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section

namespace HyperbolicObstruction
namespace CATZero
variable {X : Type*} [MetricSpace X]

/-- The midpoint part of square rigidity, retaining just the metric data
needed later. -/
theorem square_mid (h : CATZero X) {p q r s : X}
    (hpq : dist p q ^ 2 = 1) (hqr : dist q r ^ 2 = 1)
    (hrs : dist r s ^ 2 = 1) (hsp : dist s p ^ 2 = 1)
    (hpr : dist p r ^ 2 = 2) (hqs : dist q s ^ 2 = 2) :
    mid h p r = mid h q s := by
  have hq := quadrilateral h p q r s
  rw [hpq, hqr, hrs, hsp, hpr, hqs] at hq
  apply dist_eq_zero.mp
  nlinarith [dist_nonneg (x := mid h p r) (y := mid h q s)]

end CATZero
namespace TangentCone
variable {X : Type*} [MetricSpace X] (h : CATZero X)

/-- A log-isometric base gives every radial CN equality, directly from the
constructed cone metric law and uniqueness of segments. -/
theorem cn_eq_of_log_dist (o x y : X)
    (he : dist (log h o x) (log h o y) = dist x y) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist o (CATZero.segment h x y t) ^ 2 =
      (1 - t) * dist o x ^ 2 + t * dist o y ^ 2 - t * (1 - t) * dist x y ^ 2 := by
  have hmap := CATZero.map_segment_of_dist h (catZero h o) (log h o)
    (dist_log_le h o) x y he ht
  have hn := (coneData h o).normSq_segment (catZero h o) (log h o x) (log h o y) ht
  rw [← hmap, normSq_log, normSq_log, normSq_log, he] at hn
  exact hn

/-- The fan midpoint identity, derived from a metric square and the central
flatness of its line diagonal. -/
theorem fan_identity (c x y a b : X)
    (hcx : dist c x ^ 2 = 3 / 4) (hcy : dist c y ^ 2 = 3 / 4)
    (hca : dist c a ^ 2 = 3 / 4) (hcb : dist c b ^ 2 = 3 / 4)
    (hxa : dist x a ^ 2 = 1) (hay : dist a y ^ 2 = 1)
    (hyb : dist y b ^ 2 = 1) (hbx : dist b x ^ 2 = 1)
    (hxy : dist x y ^ 2 = 2) (hab : dist a b ^ 2 = 2)
    (hflat : dist c (CATZero.mid h a b) ^ 2 = 1 / 4) :
    (coneData h c).pairing (log h c x) (log h c y) = -1 / 4 ∧
    (coneData h c).add (catZero h c) (log h c x) (log h c y) =
      (coneData h c).add (catZero h c) (log h c a) (log h c b) := by
  have hm := CATZero.square_mid h hxa hay hyb hbx hxy hab
  have heab : dist c (CATZero.mid h a b) ^ 2 =
      (dist c a ^ 2 + dist c b ^ 2) / 2 - dist a b ^ 2 / 4 := by
    rw [hca, hcb, hab, hflat]
    norm_num
  have hexy : dist c (CATZero.mid h x y) ^ 2 =
      (dist c x ^ 2 + dist c y ^ 2) / 2 - dist x y ^ 2 / 4 := by
    rw [hm, hflat, hcx, hcy, hxy]
    norm_num
  constructor
  · unfold ConeData.pairing
    rw [normSq_log, normSq_log, log_dist_of_midpoint_equality h c x y hexy, hcx, hcy, hxy]
    norm_num
  · unfold ConeData.add
    rw [← log_mid_of_midpoint_equality h c x y hexy,
      ← log_mid_of_midpoint_equality h c a b heab, hm]

/-- Source exceptional-incidence identity. Its hypotheses are entirely metric,
including the fixed-fraction test; no flat triangle or cone identity is assumed. -/
theorem exceptional_identity (c p q z k : X)
    (hcp : dist c p ^ 2 = 3 / 4) (hcq : dist c q ^ 2 = 3 / 4)
    (hcz : dist c z ^ 2 = 3 / 4) (hck : dist c k ^ 2 = 3 / 4)
    (hpq : dist p q ^ 2 = 2) (hpz : dist p z ^ 2 = 2) (hqz : dist q z ^ 2 = 2)
    (hcj : dist c (CATZero.mid h p q) ^ 2 = 1 / 4)
    (hkj : dist k (CATZero.mid h p q) ^ 2 = 1 / 2) (hkz : dist k z ^ 2 = 1)
    (hfrac : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      t ^ 2 * (1 / 2 + 1) ≤ dist (CATZero.segment h k (CATZero.mid h p q) t)
        (CATZero.segment h k z t) ^ 2) :
    log h c k = (coneData h c).add (catZero h c)
      ((coneData h c).add (catZero h c) (log h c p) (log h c q)) (log h c z) := by
  let j := CATZero.mid h p q
  let b := CATZero.segment h j z (1 / 3)
  have hjz : dist j z ^ 2 = 3 / 2 := by
    have hlo := hfrac 1 (by norm_num)
    rw [(CATZero.segment_spec h k j).2.1, (CATZero.segment_spec h k z).2.1] at hlo
    have hhi := CATZero.mid_cn h p q z
    rw [dist_comm z p, dist_comm z q, hpz, hqz, hpq, dist_comm z j] at hhi
    norm_num at hlo
    linarith
  have hlogk : dist (log h k j) (log h k z) = dist j z := by
    apply log_dist_of_right_fractional h k j z
    · rw [hjz, hkj, hkz]
      norm_num
    · intro t ht
      rw [hkj, hkz]
      exact hfrac t ht
  have hkb : dist k b ^ 2 = 1 / 3 := by
    have he := cn_eq_of_log_dist h k j z hlogk (t := 1 / 3) (by norm_num)
    rw [hkj, hkz, hjz] at he
    dsimp only [b]
    linarith
  have hcb : dist c b ^ 2 ≤ 1 / 12 := by
    have he := CATZero.segment_cn h j z c (t := 1 / 3) (by norm_num)
    rw [hcj, hcz, hjz] at he
    exact le_trans he (by norm_num)
  have hkbl : dist k b = 2 / 3 * dist c k := by
    nlinarith [dist_nonneg (x := k) (y := b), dist_nonneg (x := c) (y := k)]
  have hcbl : dist c b = 1 / 3 * dist c k := by
    have htri := dist_triangle c b k
    rw [dist_comm b k, hkbl] at htri
    nlinarith [dist_nonneg (x := c) (y := b), dist_nonneg (x := c) (y := k)]
  have hb : b = CATZero.segment h c k (1 / 3) := by
    apply CATZero.eq_segment_of_dist h (by norm_num)
    · exact hcbl
    · rw [dist_comm, hkbl]
      ring
  have hec : dist c b ^ 2 =
      (1 - 1 / 3) * dist c j ^ 2 + (1 / 3) * dist c z ^ 2 -
        (1 / 3) * (1 - 1 / 3) * dist j z ^ 2 := by
    rw [hcbl, hcj, hcz, hjz, mul_pow, hck]
    norm_num
  have hlogc := log_dist_of_interior_equality h c j z (t := 1 / 3) (by norm_num) hec
  have hmap := CATZero.map_segment_of_dist h (catZero h c) (log h c) (dist_log_le h c)
    j z hlogc (t := 1 / 3) (by norm_num)
  have hlogb : log h c b = (coneData h c).scale (1 / 3) (log h c k) := by
    rw [hb, log_radial h c k (by norm_num)]
  have hsum : log h c k = (coneData h c).add (catZero h c)
      ((coneData h c).scale 2 (log h c j)) (log h c z) := by
    have he := congrArg ((coneData h c).scale 3) hmap
    change (coneData h c).scale 3 (log h c b) = _ at he
    rw [hlogb, (coneData h c).scale_mul (by norm_num) (by norm_num)] at he
    norm_num only [show (3 : ℝ) * (1 / 3) = 1 by norm_num, (coneData h c).scale_one] at he
    rw [(coneData h c).segment_eq_add_scale (catZero h c) _ _ (by norm_num),
      (coneData h c).scale_add (catZero h c) (by norm_num),
      (coneData h c).scale_mul (by norm_num) (by norm_num),
      (coneData h c).scale_mul (by norm_num) (by norm_num)] at he
    norm_num at he
    simpa only [(coneData h c).scale_one] using he
  have hepq : dist c j ^ 2 = (dist c p ^ 2 + dist c q ^ 2) / 2 - dist p q ^ 2 / 4 := by
    rw [hcj, hcp, hcq, hpq]
    norm_num
  rw [hsum, log_mid_of_midpoint_equality h c p q hepq]
  rfl

end TangentCone
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction

/-- Squared metric data for the unit square, in cyclic order. -/
structure MetricSquare {X : Type*} [MetricSpace X] (p q r s : X) : Prop where
  side₀ : dist p q ^ 2 = 1
  side₁ : dist q r ^ 2 = 1
  side₂ : dist r s ^ 2 = 1
  side₃ : dist s p ^ 2 = 1
  diagonal₀ : dist p r ^ 2 = 2
  diagonal₁ : dist q s ^ 2 = 2

theorem MetricSquare.mid_eq {X : Type*} [MetricSpace X] {p q r s : X}
    (hs : MetricSquare p q r s) (h : CATZero X) : CATZero.mid h p r = CATZero.mid h q s :=
  CATZero.square_mid h hs.side₀ hs.side₁ hs.side₂ hs.side₃ hs.diagonal₀ hs.diagonal₁

/-- Full incidences among the six lines AB, AC, AD, BC, BD, CD at A,B,C,D.
These are exactly the doubled fans of the source. -/
def fullLines : Fin 4 → Finset (Fin 6) :=
  ![{0, 1, 2}, {0, 3, 4}, {1, 3, 5}, {2, 4}]

/-- The specific subconfiguration used by the source obstruction. This is
metric input to a contradiction, not an assumed existence assertion. All its
conditions are consequences asserted by source Proposition `configuration`;
the existence-from-actions direction remains a separate obligation. -/
structure FiniteObstructionData {X : Type*} [MetricSpace X] (h : CATZero X) where
  c : X
  x : Fin 4 → X
  y : Fin 4 → X
  line : Fin 6 → X
  radiusX : ∀ i, dist c (x i) ^ 2 = 3 / 4
  radiusY : ∀ i, dist c (y i) ^ 2 = 3 / 4
  radiusLine : ∀ i, dist c (line i) ^ 2 = 3 / 4
  lineDist : ∀ a b, a ≠ b → dist (line a) (line b) ^ 2 = 2
  lineFlat : ∀ a b, a ≠ b → dist c (CATZero.mid h (line a) (line b)) ^ 2 = 1 / 4
  square : ∀ i a b, a ∈ fullLines i → b ∈ fullLines i → a ≠ b →
    MetricSquare (x i) (line a) (y i) (line b)
  twoStepX : dist (x 2) (x 3) ^ 2 = 2
  twoStepY : dist (y 2) (x 3) ^ 2 = 2
  loose : dist (line 5) (x 3) ^ 2 = 1
  missing : 3 ≤ dist (y 3) (line 5) ^ 2
  fractional : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
    t ^ 2 * (1 / 2 + 1) ≤
      dist (CATZero.segment h (line 5) (CATZero.mid h (x 2) (y 2)) t)
        (CATZero.segment h (line 5) (x 3) t) ^ 2

/-- The complete finite CAT(0) metric obstruction from Section 6. The proof
constructs the completed tangent cone and all rigidity identities internally. -/
theorem no_finite_obstruction {X : Type*} [MetricSpace X] (h : CATZero X)
    (D : FiniteObstructionData h) : False := by
  let T := TangentCone.coneData h D.c
  let H := TangentCone.catZero h D.c
  let L : Fin 6 → TangentCone h D.c := fun i => TangentCone.log h D.c (D.line i)
  let U : Fin 4 → TangentCone h D.c := fun i => TangentCone.log h D.c (D.x i)
  let V : Fin 4 → TangentCone h D.c := fun i => TangentCone.log h D.c (D.y i)
  let M : Fin 4 → TangentCone h D.c := fun i => T.add H (U i) (V i)
  have hnL (i) : T.normSq (L i) = 3 / 4 := by
    exact (TangentCone.normSq_log h D.c (D.line i)).trans (D.radiusLine i)
  have hnU (i) : T.normSq (U i) = 3 / 4 := by
    exact (TangentCone.normSq_log h D.c (D.x i)).trans (D.radiusX i)
  have hnV (i) : T.normSq (V i) = 3 / 4 := by
    exact (TangentCone.normSq_log h D.c (D.y i)).trans (D.radiusY i)
  have hpL (a b) (hne : a ≠ b) : T.pairing (L a) (L b) = -1 / 4 := by
    have he : dist D.c (CATZero.mid h (D.line a) (D.line b)) ^ 2 =
        (dist D.c (D.line a) ^ 2 + dist D.c (D.line b) ^ 2) / 2 -
          dist (D.line a) (D.line b) ^ 2 / 4 := by
      rw [D.lineFlat a b hne, D.radiusLine a, D.radiusLine b, D.lineDist a b hne]
      norm_num
    have hd := TangentCone.log_dist_of_midpoint_equality h D.c (D.line a) (D.line b) he
    change dist (L a) (L b) = _ at hd
    rw [ConeData.pairing, hnL, hnL, hd, D.lineDist a b hne]
    norm_num
  have hfan (i a b) (ha : a ∈ fullLines i) (hb : b ∈ fullLines i) (hne : a ≠ b) :
      T.pairing (U i) (V i) = -1 / 4 ∧ M i = T.add H (L a) (L b) := by
    have hs := D.square i a b ha hb hne
    exact TangentCone.fan_identity h D.c (D.x i) (D.y i) (D.line a) (D.line b)
      (D.radiusX i) (D.radiusY i) (D.radiusLine a) (D.radiusLine b)
      hs.side₀ hs.side₁ hs.side₂ hs.side₃ hs.diagonal₀ hs.diagonal₁ (D.lineFlat a b hne)
  have hA₁ := hfan 0 0 1 (by decide) (by decide) (by decide)
  have hA₂ := hfan 0 1 2 (by decide) (by decide) (by decide)
  have hB₁ := hfan 1 0 3 (by decide) (by decide) (by decide)
  have hB₂ := hfan 1 3 4 (by decide) (by decide) (by decide)
  have hC := hfan 2 1 3 (by decide) (by decide) (by decide)
  have hD := hfan 3 2 4 (by decide) (by decide) (by decide)
  have hnM₂ : T.normSq (M 2) = 1 := by
    change T.normSq (T.add H (U 2) (V 2)) = 1
    rw [T.normSq_add, hnU, hnV, hC.1]
    norm_num
  have hnM₃ : T.normSq (M 3) = 1 := by
    change T.normSq (T.add H (U 3) (V 3)) = 1
    rw [T.normSq_add, hnU, hnV, hD.1]
    norm_num
  have hmy : T.pairing (M 3) (V 3) = 1 / 2 := by
    rw [T.pairing_comm]
    change T.pairing (V 3) (T.add H (U 3) (V 3)) = _
    rw [T.pairing_add_right, hD.1, hnV]
    norm_num
  have hmx : T.pairing (M 3) (U 3) = 1 / 2 := by
    rw [T.pairing_comm]
    change T.pairing (U 3) (T.add H (U 3) (V 3)) = _
    rw [T.pairing_add_left, hD.1, hnU]
    norm_num
  have hmid : D.c = CATZero.mid h (D.y 3) (D.line 5) := by
    have hc := CATZero.mid_cn h (D.y 3) (D.line 5) D.c
    rw [D.radiusY, D.radiusLine] at hc
    apply dist_eq_zero.mp
    nlinarith [D.missing, dist_nonneg (x := D.c) (y := CATZero.mid h (D.y 3) (D.line 5))]
  have hop : T.Opposite (V 3) (L 5) := by
    have he := TangentCone.opposite_mid_logs h (D.y 3) (D.line 5)
    rw [← hmid] at he
    exact he
  have hsC := D.square 2 5 1 (by decide) (by decide) (by decide)
  have hcj : dist D.c (CATZero.mid h (D.x 2) (D.y 2)) ^ 2 = 1 / 4 := by
    rw [hsC.mid_eq h]
    exact D.lineFlat 5 1 (by decide)
  have hkj : dist (D.line 5) (CATZero.mid h (D.x 2) (D.y 2)) ^ 2 = 1 / 2 := by
    rw [hsC.mid_eq h, CATZero.dist_left_mid, div_pow, D.lineDist 5 1 (by decide)]
    norm_num
  have hex : L 5 = T.add H (M 2) (U 3) :=
    TangentCone.exceptional_identity h D.c (D.x 2) (D.y 2) (D.x 3) (D.line 5)
      (D.radiusX 2) (D.radiusY 2) (D.radiusX 3) (D.radiusLine 5)
      hsC.diagonal₀ D.twoStepX D.twoStepY hcj hkj D.loose D.fractional
  have hopex : T.Opposite (M 2) (M 3) :=
    T.exceptional_antipodes H hnM₂ hnM₃ hmy hmx hop hex
  apply T.five_line_fans_contradiction H (fun i : Fin 5 => L i.castSucc)
  · intro i
    exact hnL i.castSucc
  · intro i j hij
    exact hpL i.castSucc j.castSucc (fun he => hij (Fin.ext (congrArg (fun k : Fin 6 => k.val) he)))
  · exact hA₁.2.symm.trans hA₂.2
  · exact hB₁.2.symm.trans hB₂.2
  · change T.Opposite (T.add H (L 1) (L 3)) (T.add H (L 2) (L 4))
    rw [← hC.2, ← hD.2]
    exact hopex

end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
namespace CATZero
open Filter Topology
variable {X : Type*} [MetricSpace X]

/-- The elementary endpoint estimate behind first variation: fixing one
radial endpoint changes a comparison product by at most a first-order error.
It follows from the triangle inequality and convexity of the real square. -/
theorem radialPairing_endpoint_gap (h : CATZero X) (o x y : X) {a b : ℝ}
    (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hb : b ∈ Set.Ioc (0 : ℝ) 1) :
    2 * b * (radialPairing h o x y a b - radialPairing h o x y a 1) ≤
      a * dist o x ^ 2 := by
  let u := dist (segment h o x a) (segment h o y b)
  let v := dist (segment h o x a) y
  have htri : v ≤ u + (1 - b) * dist o y := by
    have he := dist_triangle (segment h o x a) (segment h o y b) y
    rw [segment_right h o y ⟨hb.1.le, hb.2⟩] at he
    exact he
  have huv : v ^ 2 ≤ (u + (1 - b) * dist o y) ^ 2 := by
    have hv : 0 ≤ v := dist_nonneg
    have hu : 0 ≤ u := dist_nonneg
    nlinarith [mul_nonneg (sub_nonneg.mpr hb.2) (dist_nonneg (x := o) (y := y))]
  have hs : b * v ^ 2 ≤ u ^ 2 + b * (1 - b) * dist o y ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left huv hb.1.le,
      mul_nonneg (sub_nonneg.mpr hb.2) (sq_nonneg (u - b * dist o y))]
  have he₁ : 2 * a * radialPairing h o x y a 1 =
      a ^ 2 * dist o x ^ 2 + dist o y ^ 2 - v ^ 2 := by
    dsimp [radialPairing, v]
    rw [(segment_spec h o y).2.1]
    field_simp [ha.1.ne', hb.1.ne']
  have he₂ : 2 * a * b * radialPairing h o x y a b =
      a ^ 2 * dist o x ^ 2 + b ^ 2 * dist o y ^ 2 - u ^ 2 := by
    dsimp [radialPairing, u]
    field_simp [ha.1.ne', hb.1.ne']
  apply (mul_le_mul_iff_of_pos_left ha.1).mp
  have he₁' := congrArg (fun z : ℝ => b * z) he₁
  nlinarith [mul_nonneg hb.1.le (mul_nonneg (sq_nonneg a) (sq_nonneg (dist o x)))]

/-- First-variation comparison product along a quadratic radial parameter.
This suffices for the minimizer argument and avoids any assumed angle theorem. -/
theorem radialPairing_endpoint_tendsto (h : CATZero X) (o x y : X) :
    Tendsto (fun t : ℝ => radialPairing h o x y (t ^ 2) 1) (𝓝[>] 0)
      (𝓝 (tangentPairing h o x y)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have htp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  have hlim := radialPairing_tendsto h o x y (by simpa using ht.pow 2) ht
    (htp.mono fun _ hh => sq_pos_of_pos hh) htp
  have hlo : Tendsto (fun t : ℝ => radialPairing h o x y (t ^ 2) t -
      t * dist o x ^ 2 / 2) (𝓝[>] 0) (𝓝 (tangentPairing h o x y)) := by
    simpa using hlim.sub ((ht.mul_const (dist o x ^ 2)).div_const 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [htp, ht.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with t ht0 ht1
    have hts : t ^ 2 ∈ Set.Ioc (0 : ℝ) 1 := ⟨sq_pos_of_pos ht0, by nlinarith⟩
    have he := radialPairing_endpoint_gap h o x y hts ⟨ht0, ht1⟩
    apply (mul_le_mul_iff_of_pos_left ht0).mp
    nlinarith
  · filter_upwards [htp, ht.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with t ht0 ht1
    exact radialPairing_le_tangentPairing h o x y ⟨sq_pos_of_pos ht0, by nlinarith⟩
      (by norm_num)

end CATZero
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
namespace CATZero
open Filter Topology
variable {X : Type*} [MetricSpace X] {ι : Type*} [Fintype ι]

/-- A finite squared-distance minimizer has nonpositive directional product
sum. The proof uses the actual comparison-product limit, not first variation
as an imported hypothesis. -/
theorem tangentPairing_sum_nonpos_of_minimum (h : CATZero X) (o : X) (y : ι → X)
    (hmin : ∀ x : X, (∑ i, dist o (y i) ^ 2) ≤ ∑ i, dist x (y i) ^ 2) (z : X) :
    (∑ i, tangentPairing h o z (y i)) ≤ 0 := by
  have hbound (a : ℝ) (ha : a ∈ Set.Ioc (0 : ℝ) 1) :
      (∑ i, radialPairing h o z (y i) a 1) ≤
        a * (Fintype.card ι : ℝ) * dist o z ^ 2 / 2 := by
    have he (i : ι) : dist (segment h o z a) (y i) ^ 2 =
        a ^ 2 * dist o z ^ 2 + dist o (y i) ^ 2 -
          2 * a * radialPairing h o z (y i) a 1 := by
      dsimp [radialPairing]
      rw [(segment_spec h o (y i)).2.1]
      field_simp [ha.1.ne']
      ring
    have hes := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
      (fun i _ => he i)
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at hes
    have hm := hmin (segment h o z a)
    apply (mul_le_mul_iff_of_pos_left ha.1).mp
    nlinarith
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have htp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  have hlim := tendsto_finsetSum Finset.univ
    (fun i _ => radialPairing_endpoint_tendsto h o z (y i))
  have hr : Tendsto (fun t : ℝ => t ^ 2 * (Fintype.card ι : ℝ) * dist o z ^ 2 / 2)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (((ht.pow 2).mul_const (Fintype.card ι : ℝ)).mul_const
      (dist o z ^ 2)).div_const 2
  apply le_of_tendsto_of_tendsto hlim hr
  filter_upwards [htp, ht.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with t ht0 ht1
  exact hbound (t ^ 2) ⟨sq_pos_of_pos ht0, by nlinarith⟩

end CATZero
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
namespace TangentCone
open UniformSpace
variable {X : Type*} [MetricSpace X] (h : CATZero X) (o : X)

theorem pairing_ray_log (p : TangentRay h o) (y : X) :
    (coneData h o).pairing (p : TangentCone h o) (log h o y) =
      (p.weight : ℝ) * CATZero.tangentPairing h o p.point y := by
  unfold ConeData.pairing ConeData.normSq
  change (dist (vertex h o) (p : TangentCone h o) ^ 2 +
    dist (vertex h o) (log h o y) ^ 2 - dist (p : TangentCone h o) (log h o y) ^ 2) / 2 = _
  rw [dist_vertex_log, vertex, log, Completion.dist_eq, Completion.dist_eq,
    TangentRay.dist_vertex, TangentRay.dist_sq]
  dsimp only [TangentRay.log, NNReal.coe_one]
  ring

/-- The tangent barycenter inequality at an actual finite squared-distance
minimizer, extended to the completed cone by density. -/
theorem pairing_sum_nonpos_of_minimum {ι : Type*} [Fintype ι] (y : ι → X)
    (hmin : ∀ x : X, (∑ i, dist o (y i) ^ 2) ≤ ∑ i, dist x (y i) ^ 2)
    (v : TangentCone h o) : (∑ i, (coneData h o).pairing v (log h o (y i))) ≤ 0 := by
  induction v using Completion.induction_on with
  | hp =>
    apply isClosed_le _ continuous_const
    unfold ConeData.pairing ConeData.normSq
    fun_prop
  | ih p =>
    simp_rw [pairing_ray_log]
    rw [← Finset.mul_sum]
    exact mul_nonpos_of_nonneg_of_nonpos p.weight.coe_nonneg
      (CATZero.tangentPairing_sum_nonpos_of_minimum h o y hmin p.point)

/-- Variance form of the zero tangent barycenter. -/
theorem variance_of_minimum {ι : Type*} [Fintype ι] (y : ι → X)
    (hmin : ∀ x : X, (∑ i, dist o (y i) ^ 2) ≤ ∑ i, dist x (y i) ^ 2)
    (v : TangentCone h o) :
    (Fintype.card ι : ℝ) * (coneData h o).normSq v + (∑ i, dist o (y i) ^ 2) ≤
      ∑ i, dist v (log h o (y i)) ^ 2 := by
  have hs := pairing_sum_nonpos_of_minimum h o y hmin v
  simp_rw [(coneData h o).dist_sq, normSq_log]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  linarith

end TangentCone
end HyperbolicObstruction

noncomputable section

end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.GeometricAction
section
namespace OAI

section
section
noncomputable section
open scoped Topology ContinuousMap
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section

namespace HyperbolicObstruction
namespace CATZero
variable {X : Type*} [MetricSpace X]

theorem dist_mid_mid_le (h : CATZero X) (a b c d : X) :
    dist (mid h a b) (mid h c d) ≤ (dist a c + dist b d) / 2 := by
  have h₁ := radial_contraction h a b d (t := 1 / 2) (by norm_num)
  have h₂ := radial_contraction h d a c (t := 1 / 2) (by norm_num)
  change dist (mid h a b) (mid h a d) ≤ _ at h₁
  change dist (mid h d a) (mid h d c) ≤ _ at h₂
  rw [mid_swap h a d, mid_swap h c d] at h₂
  have ht := dist_triangle (mid h a b) (mid h a d) (mid h c d)
  linarith

theorem dist_mid_mid_sq_le (h : CATZero X) (a b c d : X) :
    dist (mid h a b) (mid h c d) ^ 2 ≤ (dist a c ^ 2 + dist b d ^ 2) / 2 := by
  have he := dist_mid_mid_le h a b c d
  have hn := dist_nonneg (x := mid h a b) (y := mid h c d)
  have ha := dist_nonneg (x := a) (y := c)
  have hb := dist_nonneg (x := b) (y := d)
  nlinarith [sq_nonneg (dist a c - dist b d)]

theorem isometry_mid (h : CATZero X) (e : X ≃ᵢ X) (a b : X) :
    e (mid h a b) = mid h (e a) (e b) :=
  map_segment_of_dist h h e (fun a b => (e.isometry.dist_eq a b).le) a b
    (e.isometry.dist_eq a b) (by norm_num)

/-- Crossed-midpoint convexity turns a minimum of a symmetric displacement
energy into a minimum of the squared distances to the fixed orbit tuple. -/
theorem orbit_minimum_of_energy_minimum {ι : Type*} [Fintype ι]
    (h : CATZero X) (e : ι → X ≃ᵢ X) (σ : ι ≃ ι)
    (hinv : ∀ i, e (σ i) = (e i).symm) (o : X)
    (hmin : ∀ y : X, (∑ i, dist o (e i o) ^ 2) ≤ ∑ i, dist y (e i y) ^ 2) :
    ∀ y : X, (∑ i, dist o (e i o) ^ 2) ≤ ∑ i, dist y (e i o) ^ 2 := by
  intro y
  have hc (i : ι) : dist (mid h o y) (e i (mid h o y)) ^ 2 ≤
      (dist o (e i y) ^ 2 + dist y (e i o) ^ 2) / 2 := by
    rw [isometry_mid, mid_swap h (e i y) (e i o)]
    exact dist_mid_mid_sq_le h o y (e i y) (e i o)
  have he (i : ι) : dist o (e i y) = dist y (e (σ i) o) := by
    rw [hinv i, dist_comm y]
    simpa using ((e i).symm.isometry.dist_eq o (e i y)).symm
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) => hc i)
  simp_rw [he] at hs
  simp only [← Finset.sum_div, Finset.sum_add_distrib] at hs
  rw [σ.sum_comp (fun i => dist y (e i o) ^ 2)] at hs
  have hm := hmin (mid h o y)
  linarith

end CATZero

/-- The zero-barycenter conclusion, for any attained symmetric
isometric displacement-energy minimum. -/
theorem energy_tangent_barycenter {X : Type*} [MetricSpace X] {ι : Type*} [Fintype ι]
    (h : CATZero X) (e : ι → X ≃ᵢ X) (σ : ι ≃ ι)
    (hinv : ∀ i, e (σ i) = (e i).symm) (o : X)
    (hmin : ∀ y : X, (∑ i, dist o (e i o) ^ 2) ≤ ∑ i, dist y (e i y) ^ 2)
    (v : TangentCone h o) :
    (∑ i, (TangentCone.coneData h o).pairing v (TangentCone.log h o (e i o))) ≤ 0 :=
  TangentCone.pairing_sum_nonpos_of_minimum h o (fun i => e i o)
    (CATZero.orbit_minimum_of_energy_minimum h e σ hinv o hmin) v

end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
namespace GeometricAction
open Filter Topology
variable {G X : Type*} [Group G] [MetricSpace X]

/-- Displacement is invariant under simultaneous point/generator conjugation. -/
theorem displacement_conjugate (A : GeometricAction G X) (g s : G) (x : X) :
    dist x (A.act (g⁻¹ * s * g) x) = dist (A.act g x) (A.act s (A.act g x)) := by
  calc
    _ = dist (A.act g x) (A.act g (A.act (g⁻¹ * s * g) x)) :=
      ((A.act g).isometry.dist_eq _ _).symm
    _ = _ := by simp [map_mul, IsometryEquiv.mul_apply]

/-- Properness and cocompactness give an attained displacement-energy minimum.
No CAT(0) assumption is needed for this compactness step. -/
theorem energy_minimum [Nonempty X] [ProperSpace X] {ι : Type*} [Fintype ι]
    (A : GeometricAction G X) (S : ι → G) :
    ∃ o : X, ∀ y : X, (∑ i, dist o (A.act (S i) o) ^ 2) ≤
      ∑ i, dist y (A.act (S i) y) ^ 2 := by
  classical
  let E (x : X) : ℝ := ∑ i, dist x (A.act (S i) x) ^ 2
  have hE : Continuous E := by
    unfold E
    fun_prop
  have hn (x : X) : 0 ≤ E x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb : BddBelow (Set.range E) := ⟨0, by rintro _ ⟨x, rfl⟩; exact hn x⟩
  obtain ⟨v, hvanti, hv, hvr⟩ := exists_seq_tendsto_sInf (Set.range_nonempty E) hb
  choose u hu using hvr
  obtain ⟨C, hC, hcover⟩ := A.cocompact
  choose g c hc hgc using fun n : ℕ => hcover (u n)
  let x₀ : X := Classical.arbitrary X
  obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall x₀
  have hv₀ : 0 ≤ v 0 := by rw [← hu 0]; exact hn _
  let B := Metric.closedBall x₀ (R + v 0 + 1)
  have hCB : C ⊆ B := by
    intro x hx
    have hr := hR hx
    change dist x x₀ ≤ _ at hr ⊢
    linarith
  let H : Set G := {s | ∃ x ∈ B, A.act s x ∈ B}
  have hH : H.Finite := A.proper B (isCompact_closedBall _ _)
  have hd (n : ℕ) (i : ι) : dist (u n) (A.act (S i) (u n)) ≤ v 0 + 1 := by
    have hi : dist (u n) (A.act (S i) (u n)) ^ 2 ≤ E (u n) := by
      change dist (u n) (A.act (S i) (u n)) ^ 2 ≤ ∑ j, dist (u n) (A.act (S j) (u n)) ^ 2
      exact Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset ι)) =>
        sq_nonneg (dist (u n) (A.act (S j) (u n)))) (Finset.mem_univ i)
    rw [hu n] at hi
    have hvn := hvanti (Nat.zero_le n)
    nlinarith [sq_nonneg (dist (u n) (A.act (S i) (u n)) - 1 / 2)]
  have hconj (n : ℕ) (i : ι) : (g n)⁻¹ * S i * g n ∈ H := by
    refine ⟨c n, hCB (hc n), ?_⟩
    have hdr : dist (c n) (A.act ((g n)⁻¹ * S i * g n) (c n)) ≤ v 0 + 1 := by
      rw [displacement_conjugate, hgc n]
      exact hd n i
    have hcr := hR (hc n)
    have ht := dist_triangle (A.act ((g n)⁻¹ * S i * g n) (c n)) (c n) x₀
    rw [dist_comm (A.act _ _) (c n)] at ht
    change dist (c n) x₀ ≤ R at hcr
    change dist (A.act _ _) x₀ ≤ _
    linarith
  let : Fintype H := hH.fintype
  let q (n : ℕ) : ι → H := fun i => ⟨(g n)⁻¹ * S i * g n, hconj n i⟩
  have hf : ∃ᶠ n : ℕ in atTop, ∃ k : ι → H, q n = k :=
    Filter.Frequently.of_forall fun n => ⟨q n, rfl⟩
  obtain ⟨k, hk⟩ := Filter.frequently_exists.mp hf
  obtain ⟨φ, hφ, hq⟩ := Filter.extraction_of_frequently_atTop hk
  obtain ⟨z, _, ψ, hψ, hz⟩ := hC.tendsto_subseq (fun n => hc (φ n))
  let E' (x : X) : ℝ := ∑ i, dist x (A.act ((g (φ 0))⁻¹ * S i * g (φ 0)) x) ^ 2
  have hE' : Continuous E' := by
    unfold E'
    fun_prop
  have heq (n : ℕ) : E' (c (φ (ψ n))) = v (φ (ψ n)) := by
    have hh (i : ι) : (g (φ 0))⁻¹ * S i * g (φ 0) =
        (g (φ (ψ n)))⁻¹ * S i * g (φ (ψ n)) := by
      exact congrArg Subtype.val (congrFun ((hq 0).trans (hq (ψ n)).symm) i)
    simp_rw [E', hh, displacement_conjugate, hgc]
    exact hu _
  have hez : E' z = sInf (Set.range E) := by
    apply tendsto_nhds_unique ((hE'.tendsto z).comp hz)
    have hlim := hv.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)
    exact hlim.congr' (Filter.Eventually.of_forall fun n => (heq n).symm)
  refine ⟨A.act (g (φ 0)) z, ?_⟩
  intro y
  have hx : E (A.act (g (φ 0)) z) = E' z := by
    simp_rw [E, E', ← displacement_conjugate]
  change E _ ≤ E y
  rw [hx, hez]
  exact csInf_le hb (Set.mem_range_self y)

end GeometricAction
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
namespace GeometricAction
variable {G X : Type*} [Group G] [MetricSpace X]

/-- An infinite group with a proper action cannot have zero displacement
energy on a finite generating tuple. -/
theorem energy_pos [Infinite G] {ι : Type*} [Fintype ι]
    (A : GeometricAction G X) (S : ι → G)
    (hgen : Subgroup.closure (Set.range S) = ⊤) (o : X) :
    0 < ∑ i, dist o (A.act (S i) o) ^ 2 := by
  classical
  have hn : 0 ≤ ∑ i, dist o (A.act (S i) o) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_contra hp
  have he : (∑ i, dist o (A.act (S i) o) ^ 2) = 0 := le_antisymm (not_lt.mp hp) hn
  have hs (i : ι) : A.act (S i) o = o := by
    have hi : dist o (A.act (S i) o) ^ 2 ≤ ∑ j, dist o (A.act (S j) o) ^ 2 :=
      Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset ι)) =>
        sq_nonneg (dist o (A.act (S j) o))) (Finset.mem_univ i)
    rw [he] at hi
    exact (dist_eq_zero.mp (by nlinarith [dist_nonneg (x := o) (y := A.act (S i) o)])).symm
  have hfix (g : G) : A.act g o = o := by
    have hg : g ∈ Subgroup.closure (Set.range S) := by rw [hgen]; trivial
    induction hg using Subgroup.closure_induction with
    | mem a ha => obtain ⟨i, rfl⟩ := ha; exact hs i
    | one => simp
    | mul a b _ _ ha hb => simp [map_mul, IsometryEquiv.mul_apply, ha, hb]
    | inv a _ ha =>
      have hh := congrArg (fun x => (A.act a)⁻¹ x) ha
      simpa using hh.symm
  have hf := A.proper {o} isCompact_singleton
  have hall : ({g : G | ∃ x ∈ ({o} : Set X), A.act g x ∈ ({o} : Set X)}) = Set.univ := by
    ext g
    simp [hfix g]
  rw [hall] at hf
  exact Set.infinite_univ hf

end GeometricAction
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
open scoped BigOperators

/-- Splitting off the last coordinate of a uniform independent tuple. -/
theorem expect_snoc {ι : Type*} [Fintype ι] (n : ℕ) (f : (Fin (n + 1) → ι) → ℝ) :
    (𝔼 a, f a) = 𝔼 a : Fin n → ι, 𝔼 i : ι, f (Fin.snoc a i) := by
  calc
    _ = 𝔼 p : ι × (Fin n → ι), f (Fin.snoc p.2 p.1) := by
      apply Fintype.expect_equiv (Fin.snocEquiv (fun _ : Fin (n + 1) => ι)).symm
      intro a
      simp
    _ = 𝔼 i : ι, 𝔼 a : Fin n → ι, f (Fin.snoc a i) := by
      rw [← Finset.univ_product_univ, Finset.expect_product]
    _ = _ := Finset.expect_comm _ _ _

namespace ConeData
variable {X : Type*} [MetricSpace X] (T : ConeData X)

theorem normSq_segment_pairing (h : CATZero X) (x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    T.normSq (CATZero.segment h x y t) = (1 - t) ^ 2 * T.normSq x +
      t ^ 2 * T.normSq y + 2 * t * (1 - t) * T.pairing x y := by
  rw [T.normSq_segment h x y ht, T.dist_sq]
  ring

/-- The ordered inductive mean, with the harmless value vertex for an empty
list. For a list of length j+1, append its last point with weight 1/(j+1). -/
def inductiveMean (T : ConeData X) (h : CATZero X) : (n : ℕ) → (Fin n → X) → X
  | 0, _ => T.vertex
  | n + 1, v => CATZero.segment h
      (inductiveMean T h n (fun i => v i.castSucc)) (v (Fin.last n)) (1 / (n + 1 : ℝ))

theorem reciprocal_mem (n : ℕ) : 1 / (n + 1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · positivity
  · exact (div_le_one (by positivity : (0 : ℝ) < n + 1)).mpr (by
      have hn : (0 : ℝ) ≤ n := by positivity
      linarith)

/-- Deterministic concavity for the ordered mean; no associative cone
addition is used. -/
theorem pairing_inductiveMean (h : CATZero X) (w : X) (n : ℕ) (v : Fin n → X) :
    (∑ i, T.pairing w (v i)) ≤ (n : ℝ) * T.pairing w (T.inductiveMean h n v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hi := ih (fun i => v i.castSucc)
    have hc := T.pairing_segment h w (T.inductiveMean h n (fun i => v i.castSucc))
      (v (Fin.last n)) (reciprocal_mem n)
    have hh : (n : ℝ) * T.pairing w (T.inductiveMean h n (fun i => v i.castSucc)) +
        T.pairing w (v (Fin.last n)) ≤
        (n + 1 : ℝ) * T.pairing w (T.inductiveMean h (n + 1) v) := by
      calc
        _ = (n + 1 : ℝ) * ((1 - 1 / (n + 1 : ℝ)) *
          T.pairing w (T.inductiveMean h n (fun i => v i.castSucc)) +
          (1 / (n + 1 : ℝ)) * T.pairing w (v (Fin.last n))) := by
            field_simp
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)
    push_cast
    linarith

/-- One genuinely independent averaging step, using the zero-barycenter
inequality rather than any linear ambient vector space. -/
theorem expected_step {ι : Type*} [Fintype ι] [Nonempty ι]
    (h : CATZero X) (v : ι → X)
    (hbar : ∀ u, (𝔼 i, T.pairing u (v i)) ≤ 0)
    (hen : (𝔼 i, T.normSq (v i)) = 1) (u : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (𝔼 i, T.normSq (CATZero.segment h u (v i) t)) ≤ (1 - t) ^ 2 * T.normSq u + t ^ 2 := by
  simp_rw [T.normSq_segment_pairing h u _ ht]
  simp only [Finset.expect_add_distrib, ← Finset.mul_expect, Fintype.expect_const, hen, mul_one]
  have hh := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht.1) (sub_nonneg.mpr ht.2)) (hbar u)
  linarith

theorem expected_inductiveMean_step {ι : Type*} [Fintype ι] [Nonempty ι]
    (h : CATZero X) (v : ι → X)
    (hbar : ∀ u, (𝔼 i, T.pairing u (v i)) ≤ 0)
    (hen : (𝔼 i, T.normSq (v i)) = 1) (n : ℕ) :
    (𝔼 a : Fin (n + 1) → ι, T.normSq (T.inductiveMean h (n + 1) (v ∘ a))) ≤
      (1 - 1 / (n + 1 : ℝ)) ^ 2 *
        (𝔼 a : Fin n → ι, T.normSq (T.inductiveMean h n (v ∘ a))) +
          (1 / (n + 1 : ℝ)) ^ 2 := by
  rw [expect_snoc]
  simp only [inductiveMean, Function.comp_apply, Fin.snoc_castSucc, Fin.snoc_last]
  calc
    _ ≤ 𝔼 a : Fin n → ι, ((1 - 1 / (n + 1 : ℝ)) ^ 2 *
        T.normSq (T.inductiveMean h n (v ∘ a)) + (1 / (n + 1 : ℝ)) ^ 2) := by
      apply Finset.expect_le_expect
      intro a _
      exact T.expected_step h v hbar hen (T.inductiveMean h n (v ∘ a)) (reciprocal_mem n)
    _ = _ := by
      rw [Finset.expect_add_distrib, ← Finset.mul_expect, Fintype.expect_const]

/-- The exact 1/t mean-square decay for t independent uniform samples. -/
theorem expected_inductiveMean {ι : Type*} [Fintype ι] [Nonempty ι]
    (h : CATZero X) (v : ι → X)
    (hbar : ∀ u, (𝔼 i, T.pairing u (v i)) ≤ 0)
    (hen : (𝔼 i, T.normSq (v i)) = 1) (n : ℕ) :
    (𝔼 a : Fin (n + 1) → ι, T.normSq (T.inductiveMean h (n + 1) (v ∘ a))) ≤
      1 / (n + 1 : ℝ) := by
  induction n with
  | zero =>
    have hh := T.expected_inductiveMean_step h v hbar hen 0
    simpa using hh
  | succ n ih =>
    calc
      _ ≤ (1 - 1 / ((n + 1 : ℕ) + 1 : ℝ)) ^ 2 *
          (𝔼 a : Fin (n + 1) → ι, T.normSq (T.inductiveMean h (n + 1) (v ∘ a))) +
          (1 / ((n + 1 : ℕ) + 1 : ℝ)) ^ 2 :=
        T.expected_inductiveMean_step h v hbar hen (n + 1)
      _ ≤ (1 - 1 / ((n + 1 : ℕ) + 1 : ℝ)) ^ 2 * (1 / (n + 1 : ℝ)) +
          (1 / ((n + 1 : ℕ) + 1 : ℝ)) ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left ih (sq_nonneg _)) le_rfl
      _ = _ := by
        push_cast
        field_simp
        ring

end ConeData
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
open scoped BigOperators

/-- A finite probability law, retaining real weights for the conditional
couplings. Uniform laws are exactly the table match distributions. -/
structure FiniteLaw (α : Type*) [Fintype α] where
  mass : α → ℝ
  nonneg : ∀ a, 0 ≤ mass a
  sum_one : (∑ a, mass a) = 1

namespace FiniteLaw
variable {α β : Type*} [Fintype α] [Fintype β]

def expect (μ : FiniteLaw α) (f : α → ℝ) : ℝ := ∑ a, μ.mass a * f a

def uniform [Nonempty α] : FiniteLaw α where
  mass _ := 1 / (Fintype.card α : ℝ)
  nonneg _ := by positivity
  sum_one := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hh : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hh]

theorem expect_uniform [Nonempty α] (f : α → ℝ) :
    (uniform : FiniteLaw α).expect f = 𝔼 a, f a := by
  rw [Fintype.expect_eq_sum_div_card]
  simp only [expect, uniform, ← Finset.mul_sum]
  ring

theorem expect_const (μ : FiniteLaw α) (c : ℝ) : μ.expect (fun _ => c) = c := by
  rw [expect, ← Finset.sum_mul, μ.sum_one, one_mul]

theorem expect_add (μ : FiniteLaw α) (f g : α → ℝ) :
    μ.expect (fun a => f a + g a) = μ.expect f + μ.expect g := by
  simp [expect, mul_add, Finset.sum_add_distrib]

theorem expect_sub (μ : FiniteLaw α) (f g : α → ℝ) :
    μ.expect (fun a => f a - g a) = μ.expect f - μ.expect g := by
  simp [expect, mul_sub, Finset.sum_sub_distrib]

theorem expect_mul (μ : FiniteLaw α) (c : ℝ) (f : α → ℝ) :
    μ.expect (fun a => c * f a) = c * μ.expect f := by
  simp [expect, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem expect_sum (μ : FiniteLaw α) {ι : Type*} [Fintype ι] (f : ι → α → ℝ) :
    μ.expect (fun a => ∑ i, f i a) = ∑ i, μ.expect (f i) := by
  simp only [expect, Finset.mul_sum]
  exact Finset.sum_comm

theorem expect_mono (μ : FiniteLaw α) {f g : α → ℝ} (hle : ∀ a, f a ≤ g a) :
    μ.expect f ≤ μ.expect g :=
  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hle a) (μ.nonneg a)

theorem expect_nonneg (μ : FiniteLaw α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    0 ≤ μ.expect f := Finset.sum_nonneg fun a _ => mul_nonneg (μ.nonneg a) (hf a)

def map (μ : FiniteLaw α) (f : α → β) : FiniteLaw β := by
  classical
  exact {
    mass := fun b => ∑ a, if f a = b then μ.mass a else 0
    nonneg := fun b => Finset.sum_nonneg fun a _ => by
      split
      · exact μ.nonneg a
      · exact le_rfl
    sum_one := by rw [Finset.sum_comm]; simpa using μ.sum_one }

theorem expect_map (μ : FiniteLaw α) (f : α → β) (g : β → ℝ) :
    (μ.map f).expect g = μ.expect (g ∘ f) := by
  classical
  unfold expect map
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp

def totalVariation (μ ν : FiniteLaw α) : ℝ := (∑ a, |μ.mass a - ν.mass a|) / 2

theorem totalVariation_nonneg (μ ν : FiniteLaw α) : 0 ≤ μ.totalVariation ν := by
  exact div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

/-- Exact finite total-variation comparison, with the constant 2B. -/
theorem expect_sub_bound (μ ν : FiniteLaw α) (f : α → ℝ) {B : ℝ}
    (hB : ∀ a, |f a| ≤ B) :
    |μ.expect f - ν.expect f| ≤ 2 * B * μ.totalVariation ν := by
  have he : μ.expect f - ν.expect f = ∑ a, (μ.mass a - ν.mass a) * f a := by
    simp [expect, sub_mul, Finset.sum_sub_distrib]
  rw [he]
  calc
    _ ≤ ∑ a, |(μ.mass a - ν.mass a) * f a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, |μ.mass a - ν.mass a| * B := by
      apply Finset.sum_le_sum
      intro a _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hB a) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; unfold totalVariation; ring

/-- Finite-probability Cauchy--Schwarz in the scalar form needed for cone
norms under arbitrary conditional couplings. -/
theorem expect_le_sqrt (μ : FiniteLaw α) (f : α → ℝ) :
    μ.expect f ≤ Real.sqrt (μ.expect (fun a => f a ^ 2)) := by
  have hn := μ.expect_nonneg (fun a => sq_nonneg (f a - μ.expect f))
  have he : μ.expect (fun a => (f a - μ.expect f) ^ 2) =
      μ.expect (fun a => f a ^ 2) - μ.expect f ^ 2 := by
    simp_rw [sub_sq, show ∀ a, 2 * f a * μ.expect f = (2 * μ.expect f) * f a by intro a; ring]
    rw [μ.expect_add, μ.expect_sub, μ.expect_mul, μ.expect_const]
    ring
  rw [he] at hn
  have hpos := μ.expect_nonneg (fun a => sq_nonneg (f a))
  have hs := Real.sq_sqrt hpos
  have hs' := Real.sqrt_nonneg (μ.expect (fun a => f a ^ 2))
  nlinarith

end FiniteLaw
end HyperbolicObstruction

noncomputable section

end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.FiniteLaw
section
namespace OAI

section
section
noncomputable section
open scoped Topology ContinuousMap
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section

namespace HyperbolicObstruction
open scoped BigOperators

namespace FiniteLaw
variable {α β : Type*} [Fintype α] [Fintype β]

theorem expect_comm (μ : FiniteLaw α) (ν : FiniteLaw β) (f : α → β → ℝ) :
    μ.expect (fun a => ν.expect (f a)) = ν.expect (fun b => μ.expect (fun a => f a b)) := by
  simp only [expect, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem expect_le_of_totalVariation (μ ν : FiniteLaw α) (f : α → ℝ) {B η : ℝ}
    (hB : 0 ≤ B) (hf : ∀ a, |f a| ≤ B) (hη : μ.totalVariation ν ≤ η) :
    μ.expect f ≤ ν.expect f + 2 * B * η := by
  have hh := (abs_le.mp (μ.expect_sub_bound ν f hf)).2
  have hm := mul_le_mul_of_nonneg_left hη (show (0 : ℝ) ≤ 2 * B by positivity)
  linarith

theorem totalVariation_comm (μ ν : FiniteLaw α) : μ.totalVariation ν = ν.totalVariation μ := by
  unfold totalVariation
  simp_rw [abs_sub_comm (μ.mass _) (ν.mass _)]

end FiniteLaw

namespace ConeData
variable {X : Type*} [MetricSpace X] (T : ConeData X)

theorem abs_pairing_le (x y : X) :
    |T.pairing x y| ≤ dist T.vertex x * dist T.vertex y := by
  have ha := dist_nonneg (x := T.vertex) (y := x)
  have hb := dist_nonneg (x := T.vertex) (y := y)
  have hd := dist_nonneg (x := x) (y := y)
  have hab : dist x y ≤ dist T.vertex x + dist T.vertex y := by
    simpa [dist_comm] using dist_triangle x T.vertex y
  have hba : |dist T.vertex x - dist T.vertex y| ≤ dist x y := by
    have h₁ := dist_triangle T.vertex x y
    have h₂ := dist_triangle T.vertex y x
    rw [dist_comm y x] at h₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hs := sq_le_sq₀ (abs_nonneg (dist T.vertex x - dist T.vertex y)) hd |>.mpr hba
  have hs' := sq_le_sq₀ hd (add_nonneg ha hb) |>.mpr hab
  rw [sq_abs] at hs
  unfold pairing normSq
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

theorem normSq_inductiveMean_le (h : CATZero X) {M : ℝ} (hM : 0 ≤ M)
    (n : ℕ) (v : Fin n → X) (hv : ∀ i, dist T.vertex (v i) ≤ M) :
    T.normSq (T.inductiveMean h n v) ≤ M ^ 2 := by
  induction n with
  | zero => simpa [inductiveMean] using sq_nonneg M
  | succ n ih =>
    have hi := ih (fun i => v i.castSucc) (fun i => hv i.castSucc)
    have hl : T.normSq (v (Fin.last n)) ≤ M ^ 2 :=
      (sq_le_sq₀ dist_nonneg hM).mpr (hv _)
    have ht := reciprocal_mem n
    have hc := T.normSq_segment h (T.inductiveMean h n (fun i => v i.castSucc))
      (v (Fin.last n)) ht
    have hh := add_le_add (mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left hl ht.1)
    have hd := mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
      (sq_nonneg (dist (T.inductiveMean h n (fun i => v i.castSucc)) (v (Fin.last n))))
    change T.normSq (CATZero.segment h _ _ _) ≤ _
    nlinarith

theorem dist_inductiveMean_le (h : CATZero X) {M : ℝ} (hM : 0 ≤ M)
    (n : ℕ) (v : Fin n → X) (hv : ∀ i, dist T.vertex (v i) ≤ M) :
    dist T.vertex (T.inductiveMean h n v) ≤ M := by
  have hh := T.normSq_inductiveMean_le h hM n v hv
  unfold normSq at hh
  nlinarith [dist_nonneg (x := T.vertex) (y := T.inductiveMean h n v)]

/-- The manuscript's quantitative conditional test. The hypotheses describe
an actual finite coupling, with all of its branch and leaf errors explicit.
The action-dependent function is not required to be independent of the law. -/
theorem conditional_test {α β ι : Type*} [Fintype α] [Fintype β]
    [Fintype ι] [Nonempty ι] (h : CATZero X)
    (μ : FiniteLaw α) (κ : FiniteLaw β) (v : ι → X)
    (hbar : ∀ u, (𝔼 i, T.pairing u (v i)) ≤ 0)
    (hen : (𝔼 i, T.normSq (v i)) = 1)
    (test : α → X) (letter : α → ι) (n : ℕ)
    (branch : Fin (n + 1) → β → α)
    (agree : ∀ j b, test (branch j b) = test (branch 0 b))
    {M B η : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hv : ∀ i, dist T.vertex (v i) ≤ M)
    (htest : ∀ a, dist T.vertex (test a) ≤ B)
    (hbranch : ∀ j, (κ.map (branch j)).totalVariation μ ≤ η)
    (hleaf : (κ.map (fun b j => letter (branch j b))).totalVariation
      (FiniteLaw.uniform : FiniteLaw (Fin (n + 1) → ι)) ≤ η) :
    μ.expect (fun a => T.pairing (test a) (v (letter a))) ≤
      B * Real.sqrt (1 / (n + 1 : ℝ) + 2 * M ^ 2 * η) + 2 * B * M * η := by
  let f : α → ℝ := fun a => T.pairing (test a) (v (letter a))
  let ℓ : β → (Fin (n + 1) → ι) := fun b j => letter (branch j b)
  let mean : (Fin (n + 1) → ι) → X := fun a => T.inductiveMean h (n + 1) (v ∘ a)
  let U : FiniteLaw (Fin (n + 1)) := FiniteLaw.uniform
  have hf : ∀ a, |f a| ≤ B * M := by
    intro a
    exact (T.abs_pairing_le _ _).trans
      (mul_le_mul (htest a) (hv _) dist_nonneg hB)
  have hb : μ.expect f ≤ κ.expect (fun b => U.expect (fun j => f (branch j b))) +
      2 * B * M * η := by
    have hh : ∀ j, μ.expect f ≤ κ.expect (fun b => f (branch j b)) + 2 * (B * M) * η := by
      intro j
      have hj := μ.expect_le_of_totalVariation (κ.map (branch j)) f (η := η) (mul_nonneg hB hM) hf
        (by rw [FiniteLaw.totalVariation_comm]; exact hbranch j)
      rw [FiniteLaw.expect_map] at hj
      exact hj
    have he := U.expect_mono hh
    rw [U.expect_const, U.expect_add, U.expect_const, FiniteLaw.expect_comm] at he
    nlinarith
  have hmean : κ.expect (fun b => T.normSq (mean (ℓ b))) ≤
      1 / (n + 1 : ℝ) + 2 * M ^ 2 * η := by
    have hh := (κ.map ℓ).expect_le_of_totalVariation FiniteLaw.uniform
      (fun a => T.normSq (mean a)) (sq_nonneg M)
      (fun a => by
        rw [abs_of_nonneg (T.normSq_nonneg _)]
        exact T.normSq_inductiveMean_le h hM _ _ (fun i => hv _)) hleaf
    rw [FiniteLaw.expect_map, FiniteLaw.expect_uniform] at hh
    have hi := T.expected_inductiveMean h v hbar hen n
    exact hh.trans (add_le_add hi le_rfl)
  have hp : ∀ b, U.expect (fun j => f (branch j b)) ≤
      B * dist T.vertex (mean (ℓ b)) := by
    intro b
    have hi := T.pairing_inductiveMean h (test (branch 0 b)) (n + 1) (v ∘ ℓ b)
    have hd : (0 : ℝ) < n + 1 := by positivity
    have hc : U.expect (fun j => f (branch j b)) ≤ T.pairing (test (branch 0 b)) (mean (ℓ b)) := by
      rw [FiniteLaw.expect_uniform, Fintype.expect_eq_sum_div_card]
      simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
      apply (div_le_iff₀ hd).mpr
      have he : (∑ j, f (branch j b)) = ∑ j, T.pairing (test (branch 0 b)) (v (ℓ b j)) := by
        apply Finset.sum_congr rfl
        intro j _
        change T.pairing (test (branch j b)) (v _) = _
        rw [agree j b]
      rw [he]
      simpa only [Function.comp_apply, Nat.cast_add, Nat.cast_one, mul_comm] using hi
    exact hc.trans ((le_abs_self _).trans ((T.abs_pairing_le _ _).trans
      (mul_le_mul_of_nonneg_right (htest _) dist_nonneg)))
  have hs := κ.expect_le_sqrt (fun b => dist T.vertex (mean (ℓ b)))
  have hs' := Real.sqrt_le_sqrt hmean
  have hfinal := κ.expect_mono hp
  rw [κ.expect_mul] at hfinal
  calc
    _ ≤ κ.expect (fun b => U.expect (fun j => f (branch j b))) + 2 * B * M * η := hb
    _ ≤ B * κ.expect (fun b => dist T.vertex (mean (ℓ b))) + 2 * B * M * η :=
      add_le_add hfinal le_rfl
    _ ≤ B * Real.sqrt (1 / (n + 1 : ℝ) + 2 * M ^ 2 * η) + 2 * B * M * η :=
      add_le_add (mul_le_mul_of_nonneg_left (hs.trans hs') hB) le_rfl

end ConeData
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
open scoped BigOperators
open Filter Topology

/-- Passing to the limit in the quantitative conditional test, first with
sample size fixed and then letting it tend to infinity. -/
theorem conditional_test_eventually {a : ℕ → ℝ} {B M : ℝ}
    (hbound : ∀ n : ℕ, ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ ν in atTop, a ν ≤ B * Real.sqrt (1 / (n + 1 : ℝ) + 2 * M ^ 2 * η ν) +
        2 * B * M * η ν) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ ν in atTop, a ν < ε := by
  intro ε hε
  have hz : Tendsto (fun n : ℕ => B * Real.sqrt (1 / (n + 1 : ℝ))) atTop (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto (0 : ℝ) |>.comp
      tendsto_one_div_add_atTop_nhds_zero_nat).const_mul B
  obtain ⟨n, hn⟩ := (hz.eventually (gt_mem_nhds hε)).exists
  obtain ⟨η, hη, hineq⟩ := hbound n
  have ht : Tendsto (fun ν => B * Real.sqrt (1 / (n + 1 : ℝ) + 2 * M ^ 2 * η ν) +
      2 * B * M * η ν) atTop (𝓝 (B * Real.sqrt (1 / (n + 1 : ℝ)))) := by
    have hsum : Tendsto (fun ν => 1 / (n + 1 : ℝ) + 2 * M ^ 2 * η ν) atTop
        (𝓝 (1 / (n + 1 : ℝ) + 2 * M ^ 2 * 0)) :=
      tendsto_const_nhds.add (hη.const_mul (2 * M ^ 2))
    have hh := ((Real.continuous_sqrt.tendsto _).comp hsum).const_mul B
    simpa using hh.add (hη.const_mul (2 * B * M))
  filter_upwards [hineq, ht.eventually (gt_mem_nhds hn)] with ν hν hν'
  exact hν.trans_lt hν'

namespace FiniteLaw
variable {α β : Type*} [Fintype α] [Fintype β]

theorem expect_le_density (μ ν : FiniteLaw α) {R : ℝ}
    (hm : ∀ a, μ.mass a ≤ R * ν.mass a) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    μ.expect f ≤ R * ν.expect f := by
  unfold expect
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hm a) (hf a)

theorem expect_map_le_uniform [Nonempty β] (μ : FiniteLaw α) (e : α → β) {R : ℝ}
    (hm : ∀ b, (μ.map e).mass b ≤ R / Fintype.card β)
    (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    μ.expect (f ∘ e) ≤ R * (𝔼 b, f b) := by
  have hh := (μ.map e).expect_le_density uniform (R := R)
    (fun b => by simpa [uniform, div_eq_mul_inv] using hm b) f hf
  rwa [expect_map, expect_uniform] at hh

end FiniteLaw

namespace GeometricAction
variable {G X : Type*} [Group G] [MetricSpace X]

theorem displacement_inv (A : GeometricAction G X) (x : X) (g : G) :
    dist x (A.act g⁻¹ x) = dist x (A.act g x) := by
  have hh := (A.act g).isometry.dist_eq x (A.act g⁻¹ x)
  have he : A.act g (A.act g⁻¹ x) = x := by
    rw [← IsometryEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [he, dist_comm] at hh
  exact hh.symm

theorem displacement_mul_le (A : GeometricAction G X) (x : X) (g k : G) :
    dist x (A.act (g * k) x) ≤ dist x (A.act g x) + dist x (A.act k x) := by
  calc
    _ ≤ dist x (A.act g x) + dist (A.act g x) (A.act (g * k) x) := dist_triangle _ _ _
    _ = _ := by rw [map_mul, IsometryEquiv.mul_apply, (A.act g).isometry.dist_eq]

theorem displacement_prod_le (A : GeometricAction G X) (x : X) (w : List G) :
    dist x (A.act w.prod x) ≤ (w.map (fun g => dist x (A.act g x))).sum := by
  induction w with
  | nil => simp
  | cons g w ih =>
    simpa only [List.prod_cons, List.map_cons, List.sum_cons] using
      (A.displacement_mul_le x g w.prod).trans (add_le_add le_rfl ih)

/-- Averaging the actual six-letter relations gives the uniform displacement
bound. Marginal domination is pointwise, so no independence of the action
chosen after the rows is needed. -/
theorem six_letter_displacement_bound {α ι : Type*} [Fintype α] [Fintype ι]
    [Nonempty ι] (A : GeometricAction G X) (x : X) (letter : ι → G)
    (hen : (𝔼 i, dist x (A.act (letter i) x) ^ 2) = 1)
    (a : G) (κ : FiniteLaw α) (row : α → Fin 5 → ι)
    (hrow : ∀ b, (List.ofFn (letter ∘ row b)).prod = a⁻¹)
    {R : ℝ} (hmarg : ∀ j i, (κ.map (fun b => row b j)).mass i ≤ R / Fintype.card ι) :
    dist x (A.act a x) ^ 2 ≤ 25 * R := by
  have hb : ∀ b, dist x (A.act a x) ^ 2 ≤ 5 * ∑ j, dist x (A.act (letter (row b j)) x) ^ 2 := by
    intro b
    have hp := A.displacement_prod_le x (List.ofFn (letter ∘ row b))
    rw [hrow b, A.displacement_inv x a, List.map_ofFn, List.sum_ofFn] at hp
    have hc := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun j : Fin 5 => dist x (A.act (letter (row b j)) x))
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at hc
    have hs := (sq_le_sq₀ dist_nonneg (Finset.sum_nonneg (fun _ _ => dist_nonneg))).mpr hp
    exact hs.trans hc
  have hh := κ.expect_mono hb
  rw [κ.expect_const, κ.expect_mul, κ.expect_sum] at hh
  have hj : ∀ j : Fin 5, κ.expect (fun b => dist x (A.act (letter (row b j)) x) ^ 2) ≤ R := by
    intro j
    have he := κ.expect_map_le_uniform (fun b => row b j) (hmarg j)
      (fun i => dist x (A.act (letter i) x) ^ 2) (fun _ => sq_nonneg _)
    simpa only [Function.comp_def, hen, mul_one] using he
  have hs := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 5))) => hj j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hs
  linarith

end GeometricAction
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
namespace CATZero
variable {X : Type*} [MetricSpace X]

/-- The exact equality case of the quadrilateral inequality, also used for
hexagons whose diagonals have squared length at least three. -/
theorem quadrilateral_saturation (h : CATZero X) (a b c d : X) (r s : ℝ)
    (hac : r ≤ dist a c ^ 2) (hbd : s ≤ dist b d ^ 2)
    (hsides : dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 = r + s) :
    dist a c ^ 2 = r ∧ dist b d ^ 2 = s ∧ mid h a c = mid h b d := by
  have hq := quadrilateral h a b c d
  rw [hsides] at hq
  have hn := sq_nonneg (dist (mid h a c) (mid h b d))
  refine ⟨by linarith, by linarith, ?_⟩
  apply dist_eq_zero.mp
  nlinarith [dist_nonneg (x := mid h a c) (y := mid h b d)]

end CATZero

/-- Six cyclic vertices, with exactly the path information obtained from the
square decorations and admissible three-edge paths. -/
structure MetricHexagon {X : Type*} [MetricSpace X] (z : Fin 6 → X) : Prop where
  side : ∀ i, dist (z i) (z (i + 1)) ^ 2 = 1
  twoStep : ∀ i, dist (z i) (z (i + 2)) ^ 2 = 2
  opposite : ∀ i, 3 ≤ dist (z i) (z (i + 3)) ^ 2

/-- The squared distances, by cyclic separation, not planar hexagon angles. -/
def hexDistSq (i j : Fin 6) : ℕ :=
  (![![0,1,2,3,2,1], ![1,0,1,2,3,2], ![2,1,0,1,2,3],
      ![3,2,1,0,1,2], ![2,3,2,1,0,1], ![1,2,3,2,1,0]] : Fin 6 → Fin 6 → ℕ) i j

lemma hexDistSq_opposite_sum : ∀ i j : Fin 6,
    hexDistSq i j + hexDistSq i (j + 3) = 3 := by
  decide

lemma hexDistSq_opposite : ∀ j : Fin 6, hexDistSq j (j + 3) = 3 := by
  decide

namespace MetricHexagon
variable {X : Type*} [MetricSpace X] {z : Fin 6 → X}

theorem rigidity (D : MetricHexagon z) (h : CATZero X) :
    (∀ i j, dist (z i) (z j) ^ 2 = hexDistSq i j) ∧
    (∀ j, CATZero.mid h (z j) (z (j + 3)) = CATZero.mid h (z 0) (z 3)) := by
  have hs0 : dist (z 0) (z 1) ^ 2 = 1 := D.side 0
  have hs1 : dist (z 1) (z 2) ^ 2 = 1 := D.side 1
  have hs2 : dist (z 2) (z 3) ^ 2 = 1 := D.side 2
  have hs3 : dist (z 3) (z 4) ^ 2 = 1 := D.side 3
  have hs4 : dist (z 4) (z 5) ^ 2 = 1 := D.side 4
  have hs5 : dist (z 5) (z 0) ^ 2 = 1 := D.side 5
  have ht0 : dist (z 0) (z 2) ^ 2 = 2 := D.twoStep 0
  have ht1 : dist (z 1) (z 3) ^ 2 = 2 := D.twoStep 1
  have ht2 : dist (z 2) (z 4) ^ 2 = 2 := D.twoStep 2
  have ht3 : dist (z 3) (z 5) ^ 2 = 2 := D.twoStep 3
  have ht4 : dist (z 4) (z 0) ^ 2 = 2 := D.twoStep 4
  have ht5 : dist (z 5) (z 1) ^ 2 = 2 := D.twoStep 5
  have ho0 : 3 ≤ dist (z 0) (z 3) ^ 2 := D.opposite 0
  have ho1 : 3 ≤ dist (z 1) (z 4) ^ 2 := D.opposite 1
  have ho2 : 3 ≤ dist (z 2) (z 5) ^ 2 := D.opposite 2
  have hq0 := CATZero.quadrilateral_saturation h (z 0) (z 1) (z 3) (z 4) 3 3
    ho0 ho1 (by rw [hs0, ht1, hs3, ht4]; norm_num)
  have hq1 := CATZero.quadrilateral_saturation h (z 1) (z 2) (z 4) (z 5) 3 3
    ho1 ho2 (by rw [hs1, ht2, hs4, ht5]; norm_num)
  have hd0 := hq0.1
  have hd1 := hq0.2.1
  have hd2 := hq1.2.1
  constructor
  · intro i j
    fin_cases i <;> fin_cases j
    · change dist (z 0) (z 0) ^ 2 = (0 : ℕ)
      simp
    · change dist (z 0) (z 1) ^ 2 = (1 : ℕ)
      simpa only [Nat.cast_ofNat, Nat.cast_one] using hs0
    · change dist (z 0) (z 2) ^ 2 = (2 : ℕ)
      simpa only [Nat.cast_ofNat, Nat.cast_one] using ht0
    · change dist (z 0) (z 3) ^ 2 = (3 : ℕ)
      simpa only [Nat.cast_ofNat, Nat.cast_one] using hd0
    · change dist (z 0) (z 4) ^ 2 = (2 : ℕ)
      rw [dist_comm]
      simpa only [Nat.cast_ofNat, Nat.cast_one] using ht4
    · change dist (z 0) (z 5) ^ 2 = (1 : ℕ)
      rw [dist_comm]
      simpa only [Nat.cast_ofNat, Nat.cast_one] using hs5
    · change dist (z 1) (z 0) ^ 2 = (1 : ℕ)
      rw [dist_comm]
      simpa only [Nat.cast_ofNat, Nat.cast_one] using hs0
    · change dist (z 1) (z 1) ^ 2 = (0 : ℕ)
      simp
    · change dist (z 1) (z 2) ^ 2 = (1 : ℕ)
      simpa only [Nat.cast_ofNat, Nat.cast_one] using hs1
    · change dist (z 1) (z 3) ^ 2 = (2 : ℕ)
      simpa only [Nat.cast_ofNat, Nat.cast_one] using ht1
    · change dist (z 1) (z 4) ^ 2 = (3 : ℕ)
      simpa only [Nat.cast_ofNat, Nat.cast_one] using hd1
    · change dist (z 1) (z 5) ^ 2 = (2 : ℕ)
      rw [dist_comm]
      simpa only [Nat.cast_ofNat, Nat.cast_one] using ht5
    · change dist (z 2) (z 0) ^ 2 = (2 : ℕ)
      rw [dist_comm]
      simpa only [Nat.cast_ofNat, Nat.cast_one] using ht0
    · change dist (z 2) (z 1) ^ 2 = (1 : ℕ)
      rw [dist_comm]
      simpa only [Nat.cast_ofNat, Nat.cast_one] using hs1
    · change dist (z 2) (z 2) ^ 2 = (0 : ℕ)
      simp
    · change dist (z 2) (z 3) ^ 2 = (1 : ℕ)
      simpa only [Nat.cast_ofNat, Nat.cast_one] using hs2
    · change dist (z 2) (z 4) ^ 2 = (2 : ℕ)
      simpa only [Nat.cast_ofNat, Nat.cast_one] using ht2
    · change dist (z 2) (z 5) ^ 2 = (3 : ℕ)
      simpa only [Nat.cast_ofNat, Nat.cast_one] using hd2
    · change dist (z 3) (z 0) ^ 2 = (3 : ℕ)
      rw [dist_comm]
      simpa only [Nat.cast_ofNat, Nat.cast_one] using hd0
    · change dist (z 3) (z 1) ^ 2 = (2 : ℕ)
      rw [dist_comm]
      simpa only [Nat.cast_ofNat, Nat.cast_one] using ht1
    · change dist (z 3) (z 2) ^ 2 = (1 : ℕ)
      rw [dist_comm]
      simpa only [Nat.cast_ofNat, Nat.cast_one] using hs2
    · change dist (z 3) (z 3) ^ 2 = (0 : ℕ)
      simp
    · change dist (z 3) (z 4) ^ 2 = (1 : ℕ)
      simpa only [Nat.cast_ofNat, Nat.cast_one] using hs3
    · change dist (z 3) (z 5) ^ 2 = (2 : ℕ)
      simpa only [Nat.cast_ofNat, Nat.cast_one] using ht3
    · change dist (z 4) (z 0) ^ 2 = (2 : ℕ)
      simpa only [Nat.cast_ofNat, Nat.cast_one] using ht4
    · change dist (z 4) (z 1) ^ 2 = (3 : ℕ)
      rw [dist_comm]
      simpa only [Nat.cast_ofNat, Nat.cast_one] using hd1
    · change dist (z 4) (z 2) ^ 2 = (2 : ℕ)
      rw [dist_comm]
      simpa only [Nat.cast_ofNat, Nat.cast_one] using ht2
    · change dist (z 4) (z 3) ^ 2 = (1 : ℕ)
      rw [dist_comm]
      simpa only [Nat.cast_ofNat, Nat.cast_one] using hs3
    · change dist (z 4) (z 4) ^ 2 = (0 : ℕ)
      simp
    · change dist (z 4) (z 5) ^ 2 = (1 : ℕ)
      simpa only [Nat.cast_ofNat, Nat.cast_one] using hs4
    · change dist (z 5) (z 0) ^ 2 = (1 : ℕ)
      simpa only [Nat.cast_ofNat, Nat.cast_one] using hs5
    · change dist (z 5) (z 1) ^ 2 = (2 : ℕ)
      simpa only [Nat.cast_ofNat, Nat.cast_one] using ht5
    · change dist (z 5) (z 2) ^ 2 = (3 : ℕ)
      rw [dist_comm]
      simpa only [Nat.cast_ofNat, Nat.cast_one] using hd2
    · change dist (z 5) (z 3) ^ 2 = (2 : ℕ)
      rw [dist_comm]
      simpa only [Nat.cast_ofNat, Nat.cast_one] using ht3
    · change dist (z 5) (z 4) ^ 2 = (1 : ℕ)
      rw [dist_comm]
      simpa only [Nat.cast_ofNat, Nat.cast_one] using hs4
    · change dist (z 5) (z 5) ^ 2 = (0 : ℕ)
      simp
  · intro j
    fin_cases j
    · rfl
    · exact hq0.2.2.symm
    · exact hq1.2.2.symm.trans hq0.2.2.symm
    · exact CATZero.mid_swap h (z 0) (z 3)
    · exact (CATZero.mid_swap h (z 1) (z 4)).trans hq0.2.2.symm
    · exact (CATZero.mid_swap h (z 2) (z 5)).trans (hq1.2.2.symm.trans hq0.2.2.symm)

/-- The radius squared at the common opposite-pair midpoint. -/
theorem radius (D : MetricHexagon z) (h : CATZero X) (j : Fin 6) :
    dist (CATZero.mid h (z 0) (z 3)) (z j) ^ 2 = 3 / 4 := by
  obtain ⟨hd, hc⟩ := D.rigidity h
  rw [← hc j, dist_comm, CATZero.dist_left_mid, div_pow, hd, hexDistSq_opposite]
  norm_num

end MetricHexagon
end HyperbolicObstruction

noncomputable section

end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.Random
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction
open scoped BigOperators
namespace FiniteLaw
variable {α : Type*} [Fintype α]
/-- Product of the independent Bernoulli trials in the source table model. -/
def bernoulliProduct {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) : FiniteLaw (I → Bool) where
  mass w := ∏ i, if w i then p i else 1 - p i
  nonneg w := Finset.prod_nonneg (fun i _ => by
    split_ifs
    · exact (hp i).1
    · exact sub_nonneg.mpr (hp i).2)
  sum_one := by
    rw [← Fintype.prod_sum (fun i (b : Bool) => if b then p i else 1 - p i)]
    simp

lemma bernoulliProduct_expect_product {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (f : I → Bool → ℝ) :
    (bernoulliProduct p hp).expect (fun w => ∏ i, f i (w i)) =
      ∏ i, ((1 - p i) * f i false + p i * f i true) := by
  unfold expect bernoulliProduct
  simp only
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (b : Bool) => (if b then p i else 1 - p i) * f i b)]
  simp [add_comm]

/-- Probability of simultaneous inclusion for any specified, distinct trials. -/
lemma bernoulliProduct_all {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (s : Finset I) :
    (bernoulliProduct p hp).expect (fun w => if ∀ i ∈ s, w i = true then 1 else 0) =
      ∏ i ∈ s, p i := by
  classical
  have hprod (w : I → Bool) :
      (if ∀ i ∈ s, w i = true then (1 : ℝ) else 0) =
        ∏ i, if i ∈ s → w i = true then (1 : ℝ) else 0 := by
    rw [Fintype.prod_boole]
  rw [show (fun w : I → Bool => if ∀ i ∈ s, w i = true then (1 : ℝ) else 0) =
      (fun w => ∏ i, if i ∈ s → w i = true then (1 : ℝ) else 0) from funext hprod]
  rw [bernoulliProduct_expect_product p hp (fun i b => if i ∈ s → b = true then 1 else 0)]
  calc
    _ = ∏ i, if i ∈ s then p i else 1 := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases h : i ∈ s <;> simp [h]
    _ = ∏ i ∈ s, p i := by simp

/-- Probability, in real rather than ENNReal coordinates, of a finite event. -/
def prob (μ : FiniteLaw α) (E : α → Prop) [DecidablePred E] : ℝ :=
  μ.expect (fun a => if E a then 1 else 0)

lemma prob_nonneg (μ : FiniteLaw α) (E : α → Prop) [DecidablePred E] :
    0 ≤ μ.prob E := by
  unfold prob expect
  exact Finset.sum_nonneg fun a _ => mul_nonneg (μ.nonneg a) (by dsimp only; split_ifs <;> norm_num)

lemma prob_le_one (μ : FiniteLaw α) (E : α → Prop) [DecidablePred E] :
    μ.prob E ≤ 1 := by
  unfold prob expect
  calc
    _ ≤ ∑ a, μ.mass a := by
      apply Finset.sum_le_sum
      intro a _
      dsimp only
      split_ifs <;> simp [μ.nonneg]
    _ = 1 := μ.sum_one

/-- The finite union bound; no independence is assumed here. -/
lemma prob_exists_le {J : Type*} [Fintype J] (μ : FiniteLaw α)
    (E : J → α → Prop) [∀ j, DecidablePred (E j)] :
    μ.prob (fun a => ∃ j, E j a) ≤ ∑ j, μ.prob (E j) := by
  classical
  unfold prob expect
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro a _
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (μ.nonneg a)
  by_cases h : ∃ j, E j a
  · obtain ⟨j, hj⟩ := h
    simp only [show ∃ j, E j a from ⟨j, hj⟩, ↓reduceIte]
    exact (Finset.single_le_sum (f := fun j => if E j a then (1 : ℝ) else 0)
      (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ j)).trans' (by simp [hj])
  · simp only [h, ↓reduceIte]
    exact Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num

end FiniteLaw

namespace TableModel
variable {F R A : Type*} [Fintype F] [Fintype R] [Fintype A]
  [DecidableEq F] [DecidableEq R] [DecidableEq A]

/-- Each table has a distinct type, but all its coordinate fields use the same
alphabet. Coinciding numerical values at different fields are permitted. -/
abbrev Entry (support : R → Finset F) := Σ r, (support r → A)

def row (support : R → Finset F) (σ : F → A) (r : R) : Entry (A := A) support :=
  ⟨r, fun j => σ j⟩

omit [Fintype F] [Fintype R] [Fintype A] [DecidableEq F] [DecidableEq R] [DecidableEq A] in
lemma row_injective (support : R → Finset F) (σ : F → A) :
    Function.Injective (row support σ) := by
  intro r s he
  exact congrArg Sigma.fst he

def law (support : R → Finset F) (p : R → ℝ)
    (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) :
    FiniteLaw (Entry (A := A) support → Bool) :=
  FiniteLaw.bernoulliProduct (fun e => p e.1) (fun e => hp e.1)

def IsMatch (support : R → Finset F) (w : Entry (A := A) support → Bool)
    (σ : F → A) : Prop := ∀ r, w (row support σ r) = true

instance (support : R → Finset F) (w : Entry (A := A) support → Bool) (σ : F → A) :
    Decidable (IsMatch support w σ) := inferInstanceAs (Decidable (∀ r, w (row support σ r) = true))

omit [Fintype F] in
/-- A master assignment uses exactly one trial of each distinct array. Hence
its inclusion probability is independent of every letter value and collision. -/
theorem prob_isMatch (support : R → Finset F) (p : R → ℝ)
    (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (σ : F → A) :
    (law support p hp).prob (fun w => IsMatch support w σ) = ∏ r, p r := by
  classical
  have he (w : Entry (A := A) support → Bool) :
      IsMatch support w σ ↔ ∀ e ∈ Finset.univ.image (row support σ), w e = true := by
    simp [IsMatch]
  simp only [FiniteLaw.prob, he, law]
  rw [FiniteLaw.bernoulliProduct_all]
  rw [Finset.prod_image (fun _ _ _ _ heq => row_injective support σ heq)]
  rfl

/-- The number of master matches for the given finite table instance. -/
def matchCount (support : R → Finset F) (w : Entry (A := A) support → Bool) : ℕ :=
  (Finset.univ.filter (IsMatch support w)).card

/-- Exact first moment. No asymptotic approximation or injectivity restriction
on a match is involved, as in source Equation `sample:eq-master-mean`. -/
theorem expect_matchCount (support : R → Finset F) (p : R → ℝ)
    (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) :
    (law (A := A) support p hp).expect (fun w => (matchCount support w : ℝ)) =
      (Fintype.card A : ℝ) ^ Fintype.card F * ∏ r, p r := by
  classical
  have he (w : Entry (A := A) support → Bool) :
      (matchCount support w : ℝ) = ∑ σ : F → A, if IsMatch support w σ then 1 else 0 := by
    simp [matchCount]
  simp_rw [he]
  unfold FiniteLaw.expect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ σ : F → A, (∏ r, p r) := by
      apply Finset.sum_congr rfl
      intro σ _
      exact prob_isMatch support p hp σ
    _ = _ := by simp

end TableModel
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
open scoped BigOperators
namespace TableModel
variable {F R A : Type*} [Fintype F] [Fintype R] [Fintype A]
  [DecidableEq F] [DecidableEq R] [DecidableEq A]

/-- The common entries of two master assignments, counted by array type. -/
def overlapRows (support : R → Finset F) (σ τ : F → A) : Finset R :=
  Finset.univ.filter (fun r => row support σ r = row support τ r)

omit [Fintype F] [Fintype A] [DecidableEq F] in
lemma overlap_image (support : R → Finset F) (σ τ : F → A) :
    (Finset.univ.image (row support σ)) ∩ (Finset.univ.image (row support τ)) =
      (overlapRows support σ τ).image (row support σ) := by
  classical
  ext e
  simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
    overlapRows, Finset.mem_filter]
  constructor
  · rintro ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
    have hrs : r = s := congrArg Sigma.fst (hr.trans hs.symm)
    subst s
    exact ⟨r, hr.trans hs.symm, hr⟩
  · rintro ⟨r, he, hr⟩
    exact ⟨⟨r, hr⟩, ⟨r, he.symm.trans hr⟩⟩

omit [Fintype F] in
/-- Exact joint-inclusion identity, retaining the recoverable cost of every
shared entry. Different fields with equal numerical values are not identified. -/
theorem prob_pair_mul_overlap (support : R → Finset F) (p : R → ℝ)
    (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (σ τ : F → A) :
    (law support p hp).prob (fun w => IsMatch support w σ ∧ IsMatch support w τ) *
      (∏ r ∈ overlapRows support σ τ, p r) = (∏ r, p r) ^ 2 := by
  classical
  have he (w : Entry (A := A) support → Bool) :
      (IsMatch support w σ ∧ IsMatch support w τ) ↔
      ∀ e ∈ Finset.univ.image (row support σ) ∪ Finset.univ.image (row support τ),
        w e = true := by
    simp only [IsMatch, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hσ, hτ⟩ e (⟨r, hr⟩ | ⟨r, hr⟩)
      · simpa only [← hr] using hσ r
      · simpa only [← hr] using hτ r
    · intro hh
      exact ⟨fun r => hh _ (Or.inl ⟨r, rfl⟩), fun r => hh _ (Or.inr ⟨r, rfl⟩)⟩
  simp only [FiniteLaw.prob, he, law]
  rw [FiniteLaw.bernoulliProduct_all]
  have hov : (∏ e ∈ (Finset.univ.image (row support σ)) ∩
      (Finset.univ.image (row support τ)), p e.1) =
      ∏ r ∈ overlapRows support σ τ, p r := by
    rw [overlap_image, Finset.prod_image (fun _ _ _ _ h => row_injective support σ h)]
    rfl
  rw [← hov, Finset.prod_union_inter,
    Finset.prod_image (fun _ _ _ _ h => row_injective support σ h),
    Finset.prod_image (fun _ _ _ _ h => row_injective support τ h)]
  simp [row, pow_two]

omit [Fintype F] in
/-- Inclusion ratio agrees exactly with the product of reciprocal shared-entry
probabilities. Positivity is retained, rather than silently cancelling zero. -/
theorem prob_pair (support : R → Finset F) (p : R → ℝ)
    (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (hpos : ∀ r, 0 < p r) (σ τ : F → A) :
    (law support p hp).prob (fun w => IsMatch support w σ ∧ IsMatch support w τ) =
      (∏ r, p r) ^ 2 / (∏ r ∈ overlapRows support σ τ, p r) := by
  apply (eq_div_iff (ne_of_gt (Finset.prod_pos (fun r _ => hpos r)))).mpr
  exact prob_pair_mul_overlap support p hp σ τ

/-- Turning the square of the match count into ordered pairs is exact for every
finite table instance. -/
theorem expect_matchCount_sq (support : R → Finset F) (p : R → ℝ)
    (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) :
    (law (A := A) support p hp).expect (fun w => (matchCount support w : ℝ) ^ 2) =
      ∑ σ : F → A, ∑ τ : F → A,
        (law support p hp).prob (fun w => IsMatch support w σ ∧ IsMatch support w τ) := by
  classical
  have hc (w : Entry (A := A) support → Bool) :
      (matchCount support w : ℝ) ^ 2 =
      ∑ σ : F → A, ∑ τ : F → A, if IsMatch support w σ ∧ IsMatch support w τ then 1 else 0 := by
    have hcount : (matchCount support w : ℝ) =
        ∑ σ : F → A, if IsMatch support w σ then 1 else 0 := by simp [matchCount]
    rw [hcount, pow_two, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro τ _
    by_cases hσ : IsMatch support w σ <;> by_cases hτ : IsMatch support w τ <;> simp [hσ, hτ]
  simp_rw [hc]
  unfold FiniteLaw.prob FiniteLaw.expect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.sum_comm]

end TableModel
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
open scoped BigOperators
namespace TableModel
variable {F R A : Type*} [Fintype F] [Fintype R] [Fintype A]
  [DecidableEq F] [DecidableEq R] [DecidableEq A]

/-- Coincidence counting uses equality only within each coordinate field;
the letters in other fields range independently over the very same alphabet. -/
lemma sum_coincidence (σ : F → A) (W : Finset F) :
    (∑ τ : F → A, if ∀ i ∈ W, τ i = σ i then (1 : ℝ) else 0) =
      (Fintype.card A : ℝ) ^ (Fintype.card F - W.card) := by
  classical
  have he (τ : F → A) :
      (if ∀ i ∈ W, τ i = σ i then (1 : ℝ) else 0) =
      ∏ i, if i ∈ W → τ i = σ i then (1 : ℝ) else 0 := by
    rw [Fintype.prod_boole]
  simp_rw [he]
  rw [← Fintype.prod_sum (fun i (a : A) => if i ∈ W → a = σ i then (1 : ℝ) else 0)]
  calc
    _ = ∏ i : F, if i ∈ W then (1 : ℝ) else Fintype.card A := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ W <;> simp [hi]
    _ = _ := by
      rw [Finset.prod_ite]
      simp [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.subset_univ W)]

omit [Fintype F] [Fintype R] [Fintype A] [DecidableEq F] [DecidableEq R] [DecidableEq A] in
lemma row_eq_iff (support : R → Finset F) (σ τ : F → A) (r : R) :
    row support σ r = row support τ r ↔ ∀ i ∈ support r, σ i = τ i := by
  classical
  simp only [row, Sigma.mk.inj_iff, heq_eq_eq, true_and]
  constructor
  · intro he i hi
    exact congrFun he ⟨i, hi⟩
  · intro he
    exact funext fun i => he i i.property

omit [Fintype F] [Fintype R] [Fintype A] [DecidableEq R] [DecidableEq A] in
lemma rows_eq_iff (support : R → Finset F) (σ τ : F → A) (J : Finset R) :
    (∀ r ∈ J, row support σ r = row support τ r) ↔
      ∀ i ∈ J.biUnion support, σ i = τ i := by
  classical
  simp only [row_eq_iff, Finset.mem_biUnion]
  constructor
  · rintro hh i ⟨r, hr, hi⟩
    exact hh r hr i hi
  · intro hh r hr i hi
    exact hh i ⟨r, hr, hi⟩

omit [Fintype A] in
/-- Exact expansion of the pair-inclusion ratio by subsets of the shared
row types. This form permits counting prescribed coordinate equalities rather
than making an incorrect disjoint-domain assumption. -/
lemma inverse_overlap_expansion (support : R → Finset F) (p : R → ℝ)
    (σ τ : F → A) :
    (∏ r ∈ overlapRows support σ τ, p r)⁻¹ =
      ∑ J : Finset R, if ∀ i ∈ J.biUnion support, σ i = τ i then
        ∏ r ∈ J, ((p r)⁻¹ - 1) else 0 := by
  classical
  calc
    _ = ∏ r : R, (1 + if row support σ r = row support τ r then (p r)⁻¹ - 1 else 0) := by
      rw [← Finset.prod_inv_distrib]
      simp only [overlapRows, Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro r _
      split_ifs <;> ring
    _ = ∑ J ∈ (Finset.univ : Finset R).powerset,
        ∏ r ∈ J, if row support σ r = row support τ r then (p r)⁻¹ - 1 else 0 := by
      rw [Finset.prod_one_add]
    _ = _ := by
      simp only [Finset.powerset_univ]
      apply Finset.sum_congr rfl
      intro J _
      simp only [← rows_eq_iff]
      by_cases hh : ∀ r ∈ J, row support σ r = row support τ r
      · rw [ite_eq_left hh]
        exact Finset.prod_congr rfl fun r hr => ite_eq_left (hh r hr)
      · simp only [hh, ↓reduceIte]
        push Not at hh
        obtain ⟨r, hr, he⟩ := hh
        exact Finset.prod_eq_zero hr (by simp [he])

/-- Summing the exact overlap identity over the second assignment. -/
lemma sum_inverse_overlap (support : R → Finset F) (p : R → ℝ) (σ : F → A) :
    (∑ τ : F → A, (∏ r ∈ overlapRows support σ τ, p r)⁻¹) =
      ∑ J : Finset R, (Fintype.card A : ℝ) ^ (Fintype.card F - (J.biUnion support).card) *
        ∏ r ∈ J, ((p r)⁻¹ - 1) := by
  classical
  simp_rw [inverse_overlap_expansion]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro J _
  rw [← sum_coincidence σ (J.biUnion support), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro τ _
  have hh : (∀ i ∈ J.biUnion support, σ i = τ i) ↔
      ∀ i ∈ J.biUnion support, τ i = σ i := by simp only [eq_comm]
  simp only [hh]
  split_ifs <;> simp

end TableModel
end HyperbolicObstruction
end
end
end
end

section

end
end

end OAI
end
end
end

-- PART OAI.SpectralParts.P12
section


-- MODULE OAI.Fused.B0112
section
-- SOURCE OAI.Geometry.HyperbolicGroups.PictureGenus
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]

lemma sameCycle_after_swap_right (p : Perm D) {a b : D}
    (h : ¬ p.SameCycle a b) : (p * swap a b).SameCycle a b := by
  by_contra hn
  have h1 := cycles_merge_right p h
  have h2 := cycles_merge_right (p * swap a b) hn
  simp only [mul_assoc,swap_mul_self,mul_one] at h2
  omega

namespace PictureMap
variable (M : PictureMap D)

lemma components_le_glue_switch (a b : D) :
    M.components ≤ glue (M.switch a b).components a b := by
  let s := glue (M.switch a b).components a b
  have hs : (M.switch a b).components ≤ s := le_glue _ _ _
  have ht : ∀ x, s x (swap a b x) := fun x =>
    sameCycle_swap_le (glue_pair _ a b) SameCycle.rfl.apply_right
  apply M.components_le
  · intro x
    exact hs ((M.switch a b).face_le_components SameCycle.rfl.apply_right)
  · intro x
    have hx := hs ((M.switch a b).edge_le_components (SameCycle.rfl (x := swap a b x)).apply_right)
    have hh := s.trans' (ht x) (s.trans' hx (ht ((M.switch a b).edge (swap a b x))))
    simpa only [switch,mul_apply,swap_apply_self] using hh

lemma switch_components_le_glue (a b : D) :
    (M.switch a b).components ≤ glue M.components a b := by
  let s := glue M.components a b
  have hs : M.components ≤ s := le_glue _ _ _
  have ht : ∀ x, s x (swap a b x) := fun x =>
    sameCycle_swap_le (glue_pair _ a b) SameCycle.rfl.apply_right
  apply (M.switch a b).components_le
  · intro x
    exact hs (M.face_le_components SameCycle.rfl.apply_right)
  · intro x
    have hx := hs (M.edge_le_components (SameCycle.rfl (x := swap a b x)).apply_right)
    exact s.trans' (ht x) (s.trans' hx (ht (M.edge (swap a b x))))

/-- Restoring a single connection between the two new apex instances recovers
exactly the previous surface components. In particular a switch can split
only the affected component, into at most two components. -/
theorem switch_components_glue (a b : D) (hv : M.vertex.SameCycle a b) :
    glue (M.switch a b).components a b = M.components := by
  have hab : M.components a b := M.vertex_le_components hv
  have hnew : (M.switch a b).components ≤ M.components := by
    have h := M.switch_components_le_glue a b
    rwa [glue_eq_of_rel _ _ _ hab] at h
  exact le_antisymm (glue_le _ _ _ hnew hab) (M.components_le_glue_switch a b)

theorem switch_components_card (a b : D) (hv : M.vertex.SameCycle a b) :
    (Nat.card (Quotient (M.switch a b).components) : ℤ) =
      Nat.card (Quotient M.components) +
        if (M.switch a b).components a b then 0 else 1 := by
  have h := card_glue (M.switch a b).components a b
  rw [M.switch_components_glue a b hv] at h
  omega

omit [Fintype D] in
lemma switch_edge_a (a b : D)
    (hfar : ¬ M.vertex.SameCycle a (M.edge b)) :
    (M.switch a b).edge a = M.edge b := by
  have ha : M.edge b ≠ a := fun he => hfar (he.symm.sameCycle M.vertex)
  simp only [switch,mul_apply,swap_apply_left,
    swap_apply_of_ne_of_ne ha (M.edge_ne b)]

omit [Fintype D] in
lemma switch_edge_b (a b : D) (hv : M.vertex.SameCycle a b)
    (hfar : ¬ M.vertex.SameCycle a (M.edge a)) :
    (M.switch a b).edge b = M.edge a := by
  have hb : M.edge a ≠ b := fun he => hfar (he.symm ▸ hv)
  simp only [switch,mul_apply,swap_apply_right,
    swap_apply_of_ne_of_ne (M.edge_ne a) hb]

/-- When the far vertices were distinct, their merged link still joins both
switched edges. Thus no component is split in this case. -/
theorem switch_components_eq_of_far_distinct (a b : D)
    (hv : M.vertex.SameCycle a b)
    (hfar₁ : ¬ M.vertex.SameCycle a (M.edge a))
    (hfar₂ : ¬ M.vertex.SameCycle a (M.edge b))
    (hne : ¬ M.vertex.SameCycle (M.edge a) (M.edge b)) :
    (M.switch a b).components = M.components := by
  let q := M.vertex * swap (M.edge a) (M.edge b)
  have hq : q.SameCycle (M.edge a) (M.edge b) := sameCycle_after_swap_right _ hne
  have hqab : q.SameCycle a b := (sameCycle_right_swap_away _ hfar₁ hfar₂).mpr hv
  have hqa : ¬ q.SameCycle (M.edge a) a := fun h =>
    hfar₁ ((sameCycle_right_swap_away _ hfar₁ hfar₂).mp h.symm)
  have hqb : ¬ q.SameCycle (M.edge a) b := fun h => hqa (h.trans hqab.symm)
  have hnew : (M.switch a b).vertex.SameCycle (M.edge a) (M.edge b) := by
    rw [M.vertex_switch]
    exact (sameCycle_right_swap_away q hqa hqb).mpr hq
  have ha : (M.switch a b).components a (M.edge b) := by
    rw [← M.switch_edge_a a b hfar₂]
    exact (M.switch a b).edge_le_components SameCycle.rfl.apply_right
  have hb : (M.switch a b).components b (M.edge a) := by
    rw [← M.switch_edge_b a b hv hfar₁]
    exact (M.switch a b).edge_le_components SameCycle.rfl.apply_right
  have hab : (M.switch a b).components a b :=
    (M.switch a b).components.trans' ha
      ((M.switch a b).components.trans' ((M.switch a b).vertex_le_components hnew.symm)
        ((M.switch a b).components.symm' hb))
  have h := M.switch_components_glue a b hv
  rwa [glue_eq_of_rel _ _ _ hab] at h

/-- Genus-zero preservation under radial-label normalization.
Counts refer to actual permutation cycles and their actual
component quotient; Euler's bound was proved without surface classification. -/
theorem switch_genusZero (hM : M.GenusZero) (a b : D) (hab : a ≠ b)
    (hv : M.vertex.SameCycle a b)
    (hfar₁ : ¬ M.vertex.SameCycle a (M.edge a))
    (hfar₂ : ¬ M.vertex.SameCycle a (M.edge b)) : (M.switch a b).GenusZero := by
  have hE := M.switch_euler a b hab hv hfar₁ hfar₂
  change M.euler = _ at hM
  change (M.switch a b).euler = _
  by_cases hf : M.vertex.SameCycle (M.edge a) (M.edge b)
  · rw [ite_eq_left hf,hM] at hE
    have hC := M.switch_components_card a b hv
    have hbound := (M.switch a b).euler_le
    split_ifs at hC <;> omega
  · rw [ite_eq_right hf,hM] at hE
    rw [M.switch_components_eq_of_far_distinct a b hv hfar₁ hfar₂ hf]
    omega

/-- In the same-far-vertex case there are exactly TWO descendants of the old
component (globally, the component count increases by one). -/
theorem switch_card_of_far_same (hM : M.GenusZero) (a b : D) (hab : a ≠ b)
    (hv : M.vertex.SameCycle a b)
    (hfar₁ : ¬ M.vertex.SameCycle a (M.edge a))
    (hfar₂ : ¬ M.vertex.SameCycle a (M.edge b))
    (hf : M.vertex.SameCycle (M.edge a) (M.edge b)) :
    Nat.card (Quotient (M.switch a b).components) = Nat.card (Quotient M.components) + 1 := by
  have hG := M.switch_genusZero hM a b hab hv hfar₁ hfar₂
  have hE := M.switch_euler a b hab hv hfar₁ hfar₂
  rw [ite_eq_left hf] at hE
  change M.euler = _ at hM
  change (M.switch a b).euler = _ at hG
  omega

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.MappedPicture
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]

namespace PictureMap

omit [DecidableEq D] [Fintype D] in
@[ext] lemma ext {M N : PictureMap D} (hf : M.face = N.face) (he : M.edge = N.edge) : M = N := by
  cases M
  cases N
  cases hf
  cases he
  rfl

instance : Finite (PictureMap D) :=
  Finite.of_injective (fun M : PictureMap D => (M.face,M.edge))
    (fun _ _ h => PictureMap.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

variable {L V : Type*}

/-- Literal oriented-edge and vertex labels into any target one-skeleton.
The vertex label of a dart is the initial vertex of its oriented edge label.
No filling or normal-form conclusion is included in this compatibility. -/
def Respects (M : PictureMap D) (label : D → L) (start : L → V) (rev : L → L) : Prop :=
  (∀ d, start (label (M.vertex d)) = start (label d)) ∧
    ∀ d, label (M.edge d) = rev (label d)

omit [Fintype D] in
lemma switch_respects {M : PictureMap D} {label : D → L} {start : L → V} {rev : L → L}
    (hM : M.Respects label start rev) {a b : D} (hab : label a = label b) :
    (M.switch a b).Respects label start rev := by
  constructor
  · intro x
    have hfar : start (label (M.edge a)) = start (label (M.edge b)) := by
      rw [hM.2 a,hM.2 b,hab]
    have hnear : start (label a) = start (label b) := congrArg start hab
    rw [M.vertex_switch]
    simp only [mul_apply,hM.1]
    change (start ∘ label) (swap (M.edge a) (M.edge b) (swap a b x)) = (start ∘ label) x
    rw [Equiv.apply_swap_eq_self (v := start ∘ label) hfar,
      Equiv.apply_swap_eq_self (v := start ∘ label) hnear]
  · intro x
    change label (swap a b (M.edge (swap a b x))) = rev (label x)
    rw [Equiv.apply_swap_eq_self hab,hM.2,Equiv.apply_swap_eq_self hab]

/-- A finite normalizing producer for radial labels on actual side-pairings.
The same darts, face cycles and mapped oriented edge labels are retained.
Thus all face maps/lifted face chains remain unchanged. Genus zero is retained
by the checked switch theorem, not assumed of the output.

`radial` is the target incidence fact: every edge starting at an apex ends at
an ordinary vertex. The conclusion says each outgoing radial label occurs
at most once in each actual apex vertex-link cycle. -/
theorem normalize_radial {M : PictureMap D} {label : D → L} {start : L → V} {rev : L → L}
    (isApex : V → Bool) (hM : M.Respects label start rev) (hG : M.GenusZero)
    (radial : ∀ d, isApex (start (label d)) = true →
      isApex (start (rev (label d))) = false) :
    ∃ N : PictureMap D, N.face = M.face ∧ N.Respects label start rev ∧ N.GenusZero ∧
      ∀ a b, isApex (start (label a)) = true → N.vertex.SameCycle a b →
        label a = label b → a = b := by
  classical
  let c : D → Bool := fun d => isApex (start (label d))
  let good : PictureMap D → Prop := fun N => N.face = M.face ∧ N.Respects label start rev ∧ N.GenusZero
  let := Fintype.ofFinite (PictureMap D)
  let s := Finset.univ.filter good
  have hm : M ∈ s := by simp only [s,Finset.mem_filter,Finset.mem_univ,true_and]; exact ⟨rfl,hM,hG⟩
  obtain ⟨N,hN,hmax⟩ := s.exists_max_image (fun N => N.apexCount c) ⟨M,hm⟩
  have hn : good N := (Finset.mem_filter.mp hN).2
  refine ⟨N,hn.1,hn.2.1,hn.2.2,?_⟩
  intro a b ha hv hl
  by_contra hne
  have hc : ∀ x, c (N.vertex x) = c x := fun x => congrArg isApex (hn.2.1.1 x)
  have hb : c b = true := by change isApex (start (label b)) = true; rw [← hl]; exact ha
  have hfa : c (N.edge a) = false := by
    change isApex (start (label (N.edge a))) = false
    rw [hn.2.1.2 a]
    exact radial a ha
  have hfb : c (N.edge b) = false := by
    change isApex (start (label (N.edge b))) = false
    rw [hn.2.1.2 b]
    exact radial b hb
  have hs : good (N.switch a b) := ⟨hn.1,switch_respects hn.2.1 hl,
    N.switch_genusZero hn.2.2 a b hne hv
      (N.radial_far c hc ha hfa) (N.radial_far c hc ha hfb)⟩
  have hmem : N.switch a b ∈ s := by simp only [s,Finset.mem_filter,Finset.mem_univ,true_and]; exact hs
  have hbound := hmax (N.switch a b) hmem
  have hinc := N.switch_apexCount c hc hne hv ha hb hfa hfb
  omega

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PictureMapFurther
section
namespace OAI

section
section
noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [Fintype D]

namespace PictureMap
variable (M : PictureMap D) (P : D → Prop)

/-- A union of whole polygonal components can be kept, discarding the others.
This is a literal restriction of both permutations. -/
def restrict (hf : ∀ x, P (M.face x) ↔ P x) (he : ∀ x, P (M.edge x) ↔ P x) :
    PictureMap (Subtype P) where
  face := M.face.subtypePerm hf
  edge := M.edge.subtypePerm he
  edge_sq := by
    ext x
    exact M.edge_edge x.val
  edge_ne := by
    intro x hx
    exact M.edge_ne x.val (congrArg Subtype.val hx)

omit [Fintype D] in
lemma restrict_vertex (hf : ∀ x, P (M.face x) ↔ P x) (he : ∀ x, P (M.edge x) ↔ P x) :
    (M.restrict P hf he).vertex = M.vertex.subtypePerm (fun x => (hf (M.edge x)).trans (he x)) := by
  ext x
  rfl

lemma restrict_components (hf : ∀ x, P (M.face x) ↔ P x) (he : ∀ x, P (M.edge x) ↔ P x) :
    (M.restrict P hf he).components = M.components.comap (Subtype.val : Subtype P → D) := by
  rw [components,restrict_vertex,components]
  have hv : ∀ x, P (M.vertex x) ↔ P x := fun x => (hf (M.edge x)).trans (he x)
  rw [comap_sup_of_invariant _ _ P (invariant_of_sameCycle M.vertex hv)
    (invariant_of_sameCycle M.edge he)]
  congr 1
  · ext x y
    exact sameCycle_subtypePerm_iff M.vertex hv x y
  · ext x y
    exact sameCycle_subtypePerm_iff M.edge he x y

lemma component_invariant (hf : ∀ x, P (M.face x) ↔ P x) (he : ∀ x, P (M.edge x) ↔ P x)
    {x y : D} (h : M.components x y) : P x ↔ P y := by
  have hh : M.components ≤ Setoid.ker P :=
    M.components_le (fun x => propext (hf x).symm) (fun x => propext (he x).symm)
  exact Iff.of_eq (hh h)

lemma components_split (hf : ∀ x, P (M.face x) ↔ P x) (he : ∀ x, P (M.edge x) ↔ P x) :
    Nat.card (Quotient M.components) =
      Nat.card (Quotient (M.restrict P hf he).components) +
      Nat.card (Quotient (M.restrict (fun x => ¬ P x)
        (fun x => not_congr (hf x)) (fun x => not_congr (he x))).components) := by
  rw [restrict_components,restrict_components]
  exact card_quotient_split M.components P (M.component_invariant P hf he)

variable [DecidableEq D]

lemma card_darts_even (M : PictureMap D) : ∃ n : ℤ, (Fintype.card D : ℤ) = 2*n := by
  obtain ⟨l,_,hc,_⟩ := involution_pairs M.edge M.edge_sq
  have hs : M.edge.support = Finset.univ := by ext x; simp [mem_support,M.edge_ne]
  rw [hs,Finset.card_univ] at hc
  exact ⟨l.length,by exact_mod_cast hc.symm⟩

/-- The Euler characteristic is additive over actual invariant dart subsets. -/
theorem euler_split (hf : ∀ x, P (M.face x) ↔ P x) (he : ∀ x, P (M.edge x) ↔ P x) :
    M.euler = (M.restrict P hf he).euler + (M.restrict (fun x => ¬ P x)
      (fun x => not_congr (hf x)) (fun x => not_congr (he x))).euler := by
  have hc := Fintype.card_congr (Equiv.sumCompl P)
  rw [Fintype.card_sum] at hc
  obtain ⟨n,hn⟩ := (M.restrict P hf he).card_darts_even
  obtain ⟨m,hm⟩ := (M.restrict (fun x => ¬ P x)
    (fun x => not_congr (hf x)) (fun x => not_congr (he x))).card_darts_even
  have hv := cycles_subtype_split M.vertex (fun x => (hf (M.edge x)).trans (he x))
  have hface := cycles_subtype_split M.face hf
  simp only [euler]
  rw [M.restrict_vertex P hf he,M.restrict_vertex (fun x => ¬ P x)
    (fun x => not_congr (hf x)) (fun x => not_congr (he x))]
  dsimp only [restrict]
  have hc' : (Fintype.card D : ℤ) = Fintype.card (Subtype P) + Fintype.card {x : D // ¬ P x} := by
    exact_mod_cast hc.symm
  omega

/-- Discarding components of a genus-zero picture preserves genus zero. This
justifies keeping the disk component and deleting sphere components after
crosswise switches, at the level of the actual finite side-pairing. -/
theorem restrict_genusZero (hM : M.GenusZero)
    (hf : ∀ x, P (M.face x) ↔ P x) (he : ∀ x, P (M.edge x) ↔ P x) :
    (M.restrict P hf he).GenusZero := by
  have hE := M.euler_split P hf he
  have hC := M.components_split P hf he
  have h₁ := (M.restrict P hf he).euler_le
  have h₂ := (M.restrict (fun x => ¬ P x)
    (fun x => not_congr (hf x)) (fun x => not_congr (he x))).euler_le
  change M.euler = _ at hM
  change (M.restrict P hf he).euler = _
  omega

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.GeneralSwitch
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D]
namespace PictureMap
variable (M : PictureMap D)

lemma switch_opposite (a : D) : M.switch a (M.edge a) = M := by
  refine PictureMap.ext (M := M.switch a (M.edge a)) (N := M) rfl ?_
  change swap a (M.edge a) * M.edge * swap a (M.edge a) = M.edge
  rw [mul_assoc,mul_swap_eq_swap_mul M.edge a (M.edge a),M.edge_edge,swap_comm (M.edge a) a]
  rw [← mul_assoc,swap_mul_self,one_mul]

lemma switch_edge_a_of_ne (a b : D) (hn : M.edge b ≠ a) :
    (M.switch a b).edge a = M.edge b := by
  simp only [switch,mul_apply,swap_apply_left,swap_apply_of_ne_of_ne hn (M.edge_ne b)]

lemma switch_edge_b_of_ne (a b : D) (hn : M.edge a ≠ b) :
    (M.switch a b).edge b = M.edge a := by
  simp only [switch,mul_apply,swap_apply_right,swap_apply_of_ne_of_ne (M.edge_ne a) hn]

lemma vertex_switch_order (a b : D) (hne : b ≠ M.edge a) :
    (M.switch a b).vertex = (M.vertex * swap a b) * swap (M.edge a) (M.edge b) := by
  have hab : a ≠ M.edge b := by
    intro he
    apply hne
    rw [he,M.edge_edge]
  have hdis : (swap (M.edge a) (M.edge b)).Disjoint (swap a b) := by
    apply disjoint_iff_eq_or_eq.mpr
    intro x
    by_cases ha : x = a
    · subst x
      exact Or.inl (swap_apply_of_ne_of_ne (M.edge_ne a).symm hab)
    by_cases hb : x = b
    · subst x
      exact Or.inl (swap_apply_of_ne_of_ne hne (M.edge_ne b).symm)
    exact Or.inr (swap_apply_of_ne_of_ne ha hb)
  rw [M.vertex_switch,mul_assoc,hdis.commute.eq,← mul_assoc]

variable [Fintype D]

/-- Genus-zero is preserved by ANY cross-pairing of two outgoing edges at a
single actual source vertex, even when some far vertex is the same source
vertex. This includes the switches used in elementary disk cancellation.
The radial case is the disjoint-far-vertices special case. -/
theorem switch_genusZero_general (hM : M.GenusZero) (a b : D)
    (hv : M.vertex.SameCycle a b) : (M.switch a b).GenusZero := by
  by_cases heq : a = b
  · subst b
    have hs : M.switch a a = M := by
      apply PictureMap.ext (M := M.switch a a) (N := M) rfl
      change swap a a * M.edge * swap a a = M.edge
      rw [swap_self]
      change (1 : Perm D) * M.edge * 1 = M.edge
      simp only [one_mul,mul_one]
    rwa [hs]
  by_cases hop : b = M.edge a
  · subst b
    rwa [M.switch_opposite]
  have hba : M.edge a ≠ b := Ne.symm hop
  have hab : M.edge b ≠ a := by
    intro he
    apply hop
    have hh := congrArg M.edge he
    simpa only [M.edge_edge] using hh
  let q := M.vertex * swap a b
  have hq : cycles q = cycles M.vertex + 1 := cycles_split_right _ heq hv
  have hnew := M.vertex_switch_order a b hop
  have hC := M.switch_components_card a b hv
  change M.euler = _ at hM
  change (M.switch a b).euler = _
  by_cases hf : q.SameCycle (M.edge a) (M.edge b)
  · have hc := cycles_split_right q (M.edge.injective.ne heq) hf
    have hE : (M.switch a b).euler = M.euler + 2 := by
      simp only [euler,switch_face,hnew]
      change cycles (q * swap (M.edge a) (M.edge b)) + _ - _ = _
      rw [hc,hq]; ring
    have he := (M.switch a b).euler_le
    split_ifs at hC <;> omega
  · have hc := cycles_merge_right q hf
    have hE : (M.switch a b).euler = M.euler := by
      simp only [euler,switch_face,hnew]
      change cycles (q * swap (M.edge a) (M.edge b)) + _ - _ = _
      omega
    have hf' : (M.switch a b).vertex.SameCycle (M.edge a) (M.edge b) := by
      rw [hnew]
      exact sameCycle_after_swap_right q hf
    have h1 : (M.switch a b).components a (M.edge b) := by
      rw [← M.switch_edge_a_of_ne a b hab]
      exact (M.switch a b).edge_le_components SameCycle.rfl.apply_right
    have h2 : (M.switch a b).components b (M.edge a) := by
      rw [← M.switch_edge_b_of_ne a b hba]
      exact (M.switch a b).edge_le_components SameCycle.rfl.apply_right
    have hsame : (M.switch a b).components a b :=
      (M.switch a b).components.trans' h1 ((M.switch a b).components.trans'
        ((M.switch a b).vertex_le_components hf'.symm)
        ((M.switch a b).components.symm' h2))
    rw [ite_eq_left hsame] at hC
    omega

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.DipoleSwitch
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D I L V : Type*}
namespace PictureMap

/-- Two oppositely oriented face boundaries, including their particular
cyclic parametrizations. The two occurrences are disjoint, even if the target
cell or some target boundary vertices coincide. -/
structure OppositeFaces (f : Perm D) (q : Perm I) (a b : I → D) : Prop where
  a_inj : Function.Injective a
  b_inj : Function.Injective b
  disjoint : ∀ i j, a i ≠ b j
  a_face : ∀ i, f (a i) = a (q i)
  b_face : ∀ i, f (b (q i)) = b i
  cyclic : ∀ i j, q.SameCycle i j

variable (M : PictureMap D) {q : Perm I} {a b : I → D}

lemma paired_reverse {i : I} (h : M.edge (a i) = b i) : M.edge (b i) = a i := by
  rw [← h,M.edge_edge]

lemma dipole_sameVertex (hF : OppositeFaces M.face q a b) {i : I}
    (hp : M.edge (a i) = b i) :
    M.vertex.SameCycle (a (q i)) (M.edge (b (q i))) := by
  have hy : M.vertex (M.edge (b (q i))) = b i := by
    change M.face (M.edge (M.edge (b (q i)))) = b i
    rw [M.edge_edge,hF.b_face]
  have hx : M.vertex (b i) = a (q i) := by
    change M.face (M.edge (b i)) = a (q i)
    rw [M.paired_reverse hp,hF.a_face]
  have hh : M.vertex.SameCycle (M.edge (b (q i)))
      (M.vertex (M.vertex (M.edge (b (q i))))) := SameCycle.rfl.apply_right.apply_right
  rw [hy,hx] at hh
  exact hh.symm

variable [DecidableEq D]

/-- The elementary cancellation switch pairs the next two boundary sides,
while retaining every already paired side of the two cancellation faces. -/
lemma dipole_switch_pairs (hF : OppositeFaces M.face q a b) (k : I) :
    (M.switch (a k) (M.edge (b k))).edge (a k) = b k ∧
      ∀ j, M.edge (a j) = b j → (M.switch (a k) (M.edge (b k))).edge (a j) = b j := by
  have hnew : (M.switch (a k) (M.edge (b k))).edge (a k) = b k := by
    rw [M.switch_edge_a_of_ne]
    · exact M.edge_edge (b k)
    · rw [M.edge_edge]
      exact (hF.disjoint k k).symm
  refine ⟨hnew,?_⟩
  intro j hj
  by_cases he : j = k
  · simpa only [he] using hnew
  have h₁ : a j ≠ a k := hF.a_inj.ne he
  have h₂ : a j ≠ M.edge (b k) := by
    intro h
    have hh := congrArg M.edge h
    rw [M.edge_edge,hj] at hh
    exact he (hF.b_inj hh)
  have h₃ : b j ≠ a k := (hF.disjoint k j).symm
  have h₄ : b j ≠ M.edge (b k) := by
    intro h
    have hh := congrArg M.edge h
    rw [M.edge_edge,M.paired_reverse hj] at hh
    exact hF.disjoint j k hh
  change swap (a k) (M.edge (b k)) (M.edge (swap (a k) (M.edge (b k)) (a j))) = b j
  rw [swap_apply_of_ne_of_ne h₁ h₂,hj,swap_apply_of_ne_of_ne h₃ h₄]

variable [Fintype D] [Fintype I]

/-- A complete dipole can be separated by finitely many genuine crosswise
side-pairing switches. This is the producer behind cancellation in a minimal
mapped sphere/disk picture. It preserves genus zero, the face permutation and
all original oriented side labels; it does NOT presuppose a normal picture. -/
theorem isolate_dipole (hF : OppositeFaces M.face q a b) (i₀ : I)
    (hseed : M.edge (a i₀) = b i₀) {label : D → L} {start : L → V} {rev : L → L}
    (hM : M.Respects label start rev) (hG : M.GenusZero)
    (hinv : ∀ l, rev (rev l) = l) (hop : ∀ i, label (b i) = rev (label (a i))) :
    ∃ N : PictureMap D, N.face = M.face ∧ N.Respects label start rev ∧ N.GenusZero ∧
      (∀ i, M.edge (a i) = b i → N.edge (a i) = b i) ∧ ∀ i, N.edge (a i) = b i := by
  classical
  let good : PictureMap D → Prop := fun N => N.face = M.face ∧ N.Respects label start rev ∧
    N.GenusZero ∧ ∀ i, M.edge (a i) = b i → N.edge (a i) = b i
  let paired : PictureMap D → Finset I := fun N => Finset.univ.filter (fun i => N.edge (a i) = b i)
  let := Fintype.ofFinite (PictureMap D)
  let s := Finset.univ.filter good
  have hm : M ∈ s := by
    simp only [s,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨rfl,hM,hG,fun _ h => h⟩
  obtain ⟨N,hN,hmax⟩ := s.exists_max_image (fun N => (paired N).card) ⟨M,hm⟩
  have hn : good N := (Finset.mem_filter.mp hN).2
  have fn : OppositeFaces N.face q a b := by rw [hn.1]; exact hF
  have hadvance : ∀ i, N.edge (a i) = b i → N.edge (a (q i)) = b (q i) := by
    intro i hi
    by_contra hbad
    let T := N.switch (a (q i)) (N.edge (b (q i)))
    have hl : label (a (q i)) = label (N.edge (b (q i))) := by
      rw [hn.2.1.2,hop,hinv]
    have ht : good T := ⟨hn.1,switch_respects hn.2.1 hl,
      N.switch_genusZero_general hn.2.2.1 _ _ (N.dipole_sameVertex fn hi),
      fun j hj => (N.dipole_switch_pairs fn (q i)).2 j (hn.2.2.2 j hj)⟩
    have hsub : paired N ⊆ paired T := by
      intro j hj
      have hj' : N.edge (a j) = b j := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(N.dipole_switch_pairs fn (q i)).2 j hj'⟩
    have hnew : q i ∈ paired T :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(N.dipole_switch_pairs fn (q i)).1⟩
    have hold : q i ∉ paired N := by simpa only [paired,Finset.mem_filter,Finset.mem_univ,true_and] using hbad
    have hstrict : paired N ⊂ paired T := lt_of_le_of_ne hsub (fun he => hold (he ▸ hnew))
    have hlt := Finset.card_lt_card hstrict
    have hmem : T ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩
    have hle := hmax T hmem
    omega
  refine ⟨N,hn.1,hn.2.1,hn.2.2.1,hn.2.2.2,?_⟩
  intro i
  obtain ⟨n,rfl⟩ := (hF.cyclic i₀ i).exists_nat_pow_eq
  induction n with
  | zero => simpa only [pow_zero,one_apply] using hn.2.2.2 i₀ hseed
  | succ n ih =>
      rw [pow_succ',mul_apply]
      exact hadvance _ ih

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.DipoleRemove
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D I : Type*}
namespace PictureMap

/-- The darts of the two particular face occurrences being cancelled. -/
def InDipole (a b : I → D) (x : D) : Prop := (∃ i, a i = x) ∨ ∃ i, b i = x

namespace OppositeFaces
variable {f : Perm D} {q : Perm I} {a b : I → D} (h : OppositeFaces f q a b)
include h

lemma range_a_invariant (x : D) : (∃ i, a i = f x) ↔ ∃ i, a i = x := by
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨q.symm i,f.injective ?_⟩
    rw [h.a_face,q.apply_symm_apply]
    exact hi
  · rintro ⟨i,rfl⟩
    exact ⟨q i,(h.a_face i).symm⟩

lemma range_b_invariant (x : D) : (∃ i, b i = f x) ↔ ∃ i, b i = x := by
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨q i,f.injective ((h.b_face i).trans hi)⟩
  · rintro ⟨i,rfl⟩
    exact ⟨q.symm i,by simpa only [q.apply_symm_apply] using (h.b_face (q.symm i)).symm⟩

lemma inDipole_face (x : D) : InDipole a b (f x) ↔ InDipole a b x :=
  or_congr (h.range_a_invariant x) (h.range_b_invariant x)

lemma a_sameCycle [Fintype I] (i j : I) : f.SameCycle (a i) (a j) := by
  have hh : SameCycle.setoid q ≤ (SameCycle.setoid f).comap a := by
    apply sameCycle_le_of_apply
    intro k
    change f.SameCycle (a k) (a (q k))
    rw [← h.a_face]
    exact SameCycle.rfl.apply_right
  exact hh (h.cyclic i j)

lemma b_sameCycle [Fintype I] (i j : I) : f.SameCycle (b i) (b j) := by
  have hh : SameCycle.setoid q ≤ (SameCycle.setoid f).comap b := by
    apply sameCycle_le_of_apply
    intro k
    change f.SameCycle (b k) (b (q k))
    rw [← h.b_face]
    exact SameCycle.rfl.apply_left
  exact hh (h.cyclic i j)

lemma not_sameCycle_ab [Fintype D] (i j : I) : ¬ f.SameCycle (a i) (b j) := by
  intro hab
  have hh := invariant_of_sameCycle (P := fun x => ∃ i, a i = x) f h.range_a_invariant hab
  obtain ⟨k,hk⟩ := hh.mp ⟨i,rfl⟩
  exact h.disjoint k j hk

/-- Exactly the two face classes, not an arbitrary assumed two-cell subset. -/
def dipoleClassesEquiv [Fintype D] [Fintype I] (i₀ : I) : Bool ≃
    Quotient ((SameCycle.setoid f).comap (Subtype.val : {x // InDipole a b x} → D)) := by
  let g : Bool → Quotient ((SameCycle.setoid f).comap (Subtype.val : {x // InDipole a b x} → D)) :=
    fun t => if t then Quotient.mk _ ⟨b i₀,Or.inr ⟨i₀,rfl⟩⟩ else Quotient.mk _ ⟨a i₀,Or.inl ⟨i₀,rfl⟩⟩
  refine Equiv.ofBijective g ⟨?_,?_⟩
  · intro x y hxy
    cases x <;> cases y
    · rfl
    · exact False.elim (h.not_sameCycle_ab i₀ i₀ (Quotient.exact hxy))
    · exact False.elim (h.not_sameCycle_ab i₀ i₀ (Quotient.exact hxy.symm))
    · rfl
  · intro x
    induction x using Quotient.inductionOn with
    | h x =>
      rcases x.property with ⟨i,hi⟩ | ⟨i,hi⟩
      · refine ⟨false,Quotient.sound ?_⟩
        change f.SameCycle (a i₀) x.val
        rw [← hi]
        exact h.a_sameCycle i₀ i
      · refine ⟨true,Quotient.sound ?_⟩
        change f.SameCycle (b i₀) x.val
        rw [← hi]
        exact h.b_sameCycle i₀ i

lemma cycles_dipole [DecidableEq D] [Fintype D] [Fintype I] (i₀ : I) :
    cycles (f.subtypePerm h.inDipole_face) = 2 := by
  rw [cycles_eq_card_classes]
  have he : Nat.card (Quotient (SameCycle.setoid (f.subtypePerm h.inDipole_face))) =
      Nat.card (Quotient ((SameCycle.setoid f).comap (Subtype.val : {x // InDipole a b x} → D))) :=
    Nat.card_congr (Quotient.congrRight (sameCycle_subtypePerm_iff f h.inDipole_face))
  rw [he,← Nat.card_congr (h.dipoleClassesEquiv i₀)]
  norm_num

end OppositeFaces
variable (M : PictureMap D) {q : Perm I} {a b : I → D}

lemma inDipole_edge (hp : ∀ i, M.edge (a i) = b i) (x : D) :
    InDipole a b (M.edge x) ↔ InDipole a b x := by
  have hfwd : ∀ x, InDipole a b x → InDipole a b (M.edge x) := by
    intro x hx
    rcases hx with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact Or.inr ⟨i,(hp i).symm⟩
    · exact Or.inl ⟨i,(M.paired_reverse (hp i)).symm⟩
  constructor
  · intro hx
    simpa only [M.edge_edge] using hfwd (M.edge x) hx
  · exact hfwd x

/-- Delete the isolated dipole; every unremoved face and dart retains its
original index, and every surviving side pairing is unchanged. -/
def removeDipole (hF : OppositeFaces M.face q a b) (hp : ∀ i, M.edge (a i) = b i) :
    PictureMap {x : D // ¬ InDipole a b x} :=
  M.restrict _ (fun x => not_congr (hF.inDipole_face x)) (fun x => not_congr (M.inDipole_edge hp x))

lemma removeDipole_genusZero [DecidableEq D] [Fintype D]
    (hF : OppositeFaces M.face q a b) (hp : ∀ i, M.edge (a i) = b i)
    (hG : M.GenusZero) : (M.removeDipole hF hp).GenusZero := by
  classical
  convert M.restrict_genusZero (fun x => ¬ InDipole a b x) hG
    (fun x => not_congr (hF.inDipole_face x))
    (fun x => not_congr (M.inDipole_edge hp x)) using 1
  rfl

lemma removeDipole_faces [DecidableEq D] [Fintype D] [Fintype I]
    (hF : OppositeFaces M.face q a b) (hp : ∀ i, M.edge (a i) = b i) (i₀ : I) :
    cycles (M.removeDipole hF hp).face = cycles M.face - 2 := by
  have hh := cycles_subtype_split M.face hF.inDipole_face
  rw [hF.cycles_dipole i₀] at hh
  change cycles (M.face.subtypePerm (fun x => not_congr (hF.inDipole_face x))) = _
  omega

lemma restrict_respects {L V : Type*} {label : D → L} {start : L → V} {rev : L → L}
    (hM : M.Respects label start rev) (P : D → Prop)
    (hf : ∀ x, P (M.face x) ↔ P x) (he : ∀ x, P (M.edge x) ↔ P x) :
    (M.restrict P hf he).Respects (label ∘ Subtype.val) start rev := by
  constructor
  · intro x; exact hM.1 x.val
  · intro x; exact hM.2 x.val

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.FaceSplice
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]

namespace PictureMap
variable (M : PictureMap D)

/-- Splicing oriented boundary polygons at their outgoing corners. This is
connected sum at the outside faces when the two corners are in distinct
components; no edge or side map is changed. -/
def splice (a b : D) : PictureMap D where
  face := M.face * swap a b
  edge := M.edge
  edge_sq := M.edge_sq
  edge_ne := M.edge_ne

omit [Fintype D] in
lemma splice_vertex (a b : D) :
    (M.splice a b).vertex = M.vertex * swap (M.edge a) (M.edge b) := by
  rw [vertex,splice,vertex]
  have h : swap a b * M.edge = M.edge * swap (M.edge a) (M.edge b) := by
    rw [mul_swap_eq_swap_mul,M.edge_edge,M.edge_edge]
  rw [mul_assoc,h,← mul_assoc]

lemma splice_components_le (a b : D) :
    (M.splice a b).components ≤ glue M.components a b := by
  let s := glue M.components a b
  have hs : M.components ≤ s := le_glue _ _ _
  have ht : ∀ x, s x (swap a b x) := fun x =>
    sameCycle_swap_le (glue_pair _ a b) SameCycle.rfl.apply_right
  apply (M.splice a b).components_le
  · intro x
    exact s.trans' (ht x) (hs (M.face_le_components (SameCycle.rfl (x := swap a b x)).apply_right))
  · intro x
    exact hs (M.edge_le_components SameCycle.rfl.apply_right)

lemma components_le_splice (a b : D) (h : (M.splice a b).components a b) :
    M.components ≤ (M.splice a b).components := by
  let s := (M.splice a b).components
  have ht : ∀ x, s x (swap a b x) := fun x =>
    sameCycle_swap_le h SameCycle.rfl.apply_right
  apply M.components_le
  · intro x
    have hf := (M.splice a b).face_le_components (SameCycle.rfl (x := swap a b x)).apply_right
    have he : (M.splice a b).face (swap a b x) = M.face x := by simp [splice]
    rw [he] at hf
    exact s.trans' (ht x) hf
  · intro x
    exact (M.splice a b).edge_le_components SameCycle.rfl.apply_right

/-- Two components are joined, with their actual new component equivalence
exactly the quotient gluing relation. -/
theorem splice_components (a b : D) (h : ¬ M.components a b) :
    (M.splice a b).components = glue M.components a b := by
  have hf : ¬ M.face.SameCycle a b := fun hh => h (M.face_le_components hh)
  have hn : (M.splice a b).components a b :=
    (M.splice a b).face_le_components (sameCycle_after_swap_right M.face hf)
  apply le_antisymm (M.splice_components_le a b)
  exact glue_le _ _ _ (M.components_le_splice a b hn) hn

lemma splice_euler (a b : D) (h : ¬ M.components a b) :
    (M.splice a b).euler + 2 = M.euler := by
  have hf : ¬ M.face.SameCycle a b := fun hh => h (M.face_le_components hh)
  have hv : ¬ M.vertex.SameCycle (M.edge a) (M.edge b) := by
    intro hh
    exact h (M.components.trans' (M.edge_le_components (SameCycle.rfl (x := a)).apply_right)
      (M.components.trans' (M.vertex_le_components hh)
        (M.components.symm' (M.edge_le_components (SameCycle.rfl (x := b)).apply_right))))
  have hF := cycles_merge_right M.face hf
  have hV := cycles_merge_right M.vertex hv
  rw [euler,euler,splice_vertex]
  change cycles (M.vertex * swap (M.edge a) (M.edge b)) + cycles (M.face * swap a b) - _ + 2 = _
  omega

/-- Joining two genus-zero components along the outside face preserves genus
zero. This is the finite combinatorial gluing used to assemble disk pictures. -/
theorem splice_genusZero (hM : M.GenusZero) (a b : D) (h : ¬ M.components a b) :
    (M.splice a b).GenusZero := by
  have hE := M.splice_euler a b h
  have hC := card_glue M.components a b
  rw [ite_eq_right h] at hC
  rw [← M.splice_components a b h] at hC
  change M.euler = _ at hM
  change (M.splice a b).euler = _
  omega

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.IndexedFace
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable

variable {D S : Type*}

/-- An indexed cellular face map. Commutation records EACH indexed side (not
just its edge label); injectivity on a face rules out wrapping a cell twice. -/
structure IndexedFaceMap (f : Perm D) (t : Perm S) (j : D → S) : Prop where
  commute : ∀ x, j (f x) = t (j x)
  injective : ∀ {x y}, f.SameCycle x y → j x = j y → x = y

lemma semiconj_perm_pow {f : Perm D} {t : Perm S} {j : D → S}
    (h : ∀ x, j (f x) = t (j x)) (k : ℕ) (x : D) :
    j ((f ^ k) x) = (t ^ k) (j x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ',mul_apply,h,ih,pow_succ',mul_apply]

lemma semiconj_perm_inv {f : Perm D} {t : Perm S} {j : D → S}
    (h : ∀ x, j (f x) = t (j x)) (x : D) :
    j (f⁻¹ x) = t⁻¹ (j x) := by
  apply t.injective
  simpa only [Perm.inv_def,apply_symm_apply] using (h (f⁻¹ x)).symm

lemma semiconj_perm_zpow {f : Perm D} {t : Perm S} {j : D → S}
    (h : ∀ x, j (f x) = t (j x)) (k : ℤ) (x : D) :
    j ((f ^ k) x) = (t ^ k) (j x) := by
  cases k with
  | ofNat k => simpa using semiconj_perm_pow h k x
  | negSucc k =>
    simpa only [zpow_negSucc,inv_pow] using
      semiconj_perm_pow (semiconj_perm_inv h) (k+1) x

lemma semiconj_perm_sameCycle {f : Perm D} {t : Perm S} {j : D → S}
    (h : ∀ x, j (f x) = t (j x)) {a b : D} (hab : f.SameCycle a b) :
    t.SameCycle (j a) (j b) := by
  obtain ⟨k,rfl⟩ := hab
  exact ⟨k,(semiconj_perm_zpow h k a).symm⟩

namespace IndexedFaceMap
variable {f : Perm D} {t : Perm S} {j : D → S} (h : IndexedFaceMap f t j)
include h

/-- Every indexed face maps ONTO its full target side cycle as well. -/
lemma orbit_surjective (a : D) {s : S} (hs : t.SameCycle (j a) s) :
    ∃ b, f.SameCycle a b ∧ j b = s := by
  obtain ⟨k,rfl⟩ := hs
  exact ⟨(f^k) a,SameCycle.rfl.zpow_right,semiconj_perm_zpow h.commute k a⟩

def orbitEquiv (a : D) : {x : D // f.SameCycle a x} ≃ {s : S // t.SameCycle (j a) s} :=
  Equiv.ofBijective (fun x => ⟨j x.val,semiconj_perm_sameCycle h.commute x.property⟩) (by
    constructor
    · intro x y he
      exact Subtype.ext (h.injective (x.property.symm.trans y.property) (congrArg Subtype.val he))
    · intro s
      obtain ⟨b,hb,he⟩ := h.orbit_surjective a s.property
      exact ⟨⟨b,hb⟩,Subtype.ext he⟩)

@[simp] lemma orbitEquiv_val (a : D) (x : {x : D // f.SameCycle a x}) :
    (h.orbitEquiv a x).val = j x.val := rfl

/-- Opposite target sides, including their INDEX, determine opposite complete
source face parametrizations. In particular, this derives cancellation data
from a cellular map rather than taking opposite copies as an extra normality
assumption. Target cycles of opposite orientations are disjoint. -/
theorem opposite_faces [DecidableEq D] [Fintype D]
    (r : Perm S) (hr : r * r = 1)
    (hrev : ∀ s, r (t s) = t⁻¹ (r s))
    (hdisj : ∀ s, ¬ t.SameCycle s (r s))
    (a b : D) (hab : j b = r (j a)) :
    ∃ q : Perm {x : D // f.SameCycle a x},
      ∃ v : {x : D // f.SameCycle a x} → D,
        PictureMap.OppositeFaces f q Subtype.val v ∧
        v ⟨a,SameCycle.rfl⟩ = b ∧ ∀ x, j (v x) = r (j x.val) := by
  classical
  let I := {x : D // f.SameCycle a x}
  let q : Perm I := f.subtypePerm (fun x => sameCycle_apply_right)
  have hr' (s : S) : r (r s) = s := congrArg (fun p : Perm S => p s) hr
  have hv (x : I) : ∃ y, f.SameCycle b y ∧ j y = r (j x.val) := by
    apply h.orbit_surjective b
    rw [hab]
    exact (semiconj_perm_sameCycle hrev
      (semiconj_perm_sameCycle h.commute x.property)).of_inv
  let v : I → D := fun x => (hv x).choose
  have v_cycle (x : I) : f.SameCycle b (v x) := (hv x).choose_spec.1
  have v_map (x : I) : j (v x) = r (j x.val) := (hv x).choose_spec.2
  have v_inj : Function.Injective v := by
    intro x y he
    apply Subtype.ext
    apply h.injective (x.property.symm.trans y.property)
    apply r.injective
    rw [← v_map,← v_map,he]
  have v_disj (x y : I) : x.val ≠ v y := by
    intro he
    have hc : f.SameCycle a b := x.property.trans (he ▸ (v_cycle y).symm)
    have ht := semiconj_perm_sameCycle h.commute hc
    rw [hab] at ht
    exact hdisj (j a) ht
  have v_face (x : I) : f (v (q x)) = v x := by
    apply h.injective ((v_cycle (q x)).apply_right.symm.trans (v_cycle x))
    rw [h.commute,v_map,v_map]
    change t (r (j (f x.val))) = r (j x.val)
    rw [h.commute,hrev,Perm.inv_def,apply_symm_apply]
  refine ⟨q,v,⟨Subtype.val_injective,v_inj,v_disj,fun _ => rfl,v_face,?_⟩,?_,v_map⟩
  · intro x y
    exact (sameCycle_subtypePerm).mpr (x.property.symm.trans y.property)
  · apply h.injective (v_cycle ⟨a,SameCycle.rfl⟩).symm
    exact (v_map ⟨a,SameCycle.rfl⟩).trans hab.symm

end IndexedFaceMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PictureSum
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D E : Type*} [DecidableEq D] [DecidableEq E] [Fintype D] [Fintype E]

lemma cycles_sum (p : Perm D) (q : Perm E) :
    cycles (Equiv.sumCongr p q) = cycles p + cycles q := by
  let j : D ⊕ E → Quotient (SameCycle.setoid p) ⊕ Quotient (SameCycle.setoid q) :=
    Sum.map (Quotient.mk _) (Quotient.mk _)
  have hc : ∀ x y, SameCycle (Equiv.sumCongr p q) x y ↔ j x = j y := by
    intro x y
    constructor
    · intro h
      apply sameCycle_one.mp (semiconj_perm_sameCycle (t := (1 : Perm (Quotient (SameCycle.setoid p) ⊕ Quotient (SameCycle.setoid q)))) (j := j) ?_ h)
      intro z; cases z with
      | inl z =>
        exact congrArg Sum.inl (Quotient.sound (SameCycle.rfl (f := p) (x := z)).apply_left)
      | inr z =>
        exact congrArg Sum.inr (Quotient.sound (SameCycle.rfl (f := q) (x := z)).apply_left)
    · cases x with
      | inl x => cases y with
        | inl y =>
          intro h
          exact semiconj_perm_sameCycle (f := p) (t := Equiv.sumCongr p q)
            (j := Sum.inl) (fun _ => rfl) (Quotient.exact (Sum.inl.inj h))
        | inr y =>
          intro h
          exact False.elim (Sum.inl_ne_inr (by exact h))
      | inr x => cases y with
        | inl y =>
          intro h
          exact False.elim (Sum.inr_ne_inl (by exact h))
        | inr y =>
          intro h
          exact semiconj_perm_sameCycle (f := q) (t := Equiv.sumCongr p q)
            (j := Sum.inr) (fun _ => rfl) (Quotient.exact (Sum.inr.inj h))
  have hj : Function.Surjective j := by
    intro z; cases z with
    | inl z => obtain ⟨x,rfl⟩ := Quotient.exists_rep z; exact ⟨Sum.inl x,rfl⟩
    | inr z => obtain ⟨x,rfl⟩ := Quotient.exists_rep z; exact ⟨Sum.inr x,rfl⟩
  rw [cycles_eq_card_classes,card_quotient_of_classifier _ j hc hj,Nat.card_sum,
    Nat.cast_add,← cycles_eq_card_classes,← cycles_eq_card_classes]

namespace PictureMap
variable (M : PictureMap D) (N : PictureMap E)

/-- Literal disjoint union of polygon side-pairings. -/
def sum : PictureMap (D ⊕ E) where
  face := Equiv.sumCongr M.face N.face
  edge := Equiv.sumCongr M.edge N.edge
  edge_sq := by
    apply Equiv.ext
    intro x; cases x <;> simp [M.edge_edge,N.edge_edge]
  edge_ne := by
    intro x h; cases x with
    | inl x => exact M.edge_ne x (Sum.inl.inj h)
    | inr x => exact N.edge_ne x (Sum.inr.inj h)

omit [DecidableEq D] [DecidableEq E] [Fintype D] [Fintype E] in
lemma sum_vertex : (M.sum N).vertex = Equiv.sumCongr M.vertex N.vertex := by
  apply Equiv.ext
  intro x; cases x <;> rfl

def sumClassifier : D ⊕ E → Quotient M.components ⊕ Quotient N.components :=
  Sum.map (Quotient.mk _) (Quotient.mk _)

omit [DecidableEq D] [DecidableEq E] in
lemma sum_components : ∀ x y, (M.sum N).components x y ↔ M.sumClassifier N x = M.sumClassifier N y := by
  have hleft : M.components ≤ ((M.sum N).components.comap Sum.inl) := by
    apply M.components_le
    · intro x
      exact (M.sum N).face_le_components (SameCycle.rfl (x := Sum.inl x)).apply_right
    · intro x
      exact (M.sum N).edge_le_components (SameCycle.rfl (x := Sum.inl x)).apply_right
  have hright : N.components ≤ ((M.sum N).components.comap Sum.inr) := by
    apply N.components_le
    · intro x
      exact (M.sum N).face_le_components (SameCycle.rfl (x := Sum.inr x)).apply_right
    · intro x
      exact (M.sum N).edge_le_components (SameCycle.rfl (x := Sum.inr x)).apply_right
  have hk : (M.sum N).components ≤ Setoid.ker (M.sumClassifier N) := by
    apply (M.sum N).components_le
    · intro x; cases x with
      | inl x => exact congrArg Sum.inl (Quotient.sound (M.face_le_components SameCycle.rfl.apply_right))
      | inr x => exact congrArg Sum.inr (Quotient.sound (N.face_le_components SameCycle.rfl.apply_right))
    · intro x; cases x with
      | inl x => exact congrArg Sum.inl (Quotient.sound (M.edge_le_components SameCycle.rfl.apply_right))
      | inr x => exact congrArg Sum.inr (Quotient.sound (N.edge_le_components SameCycle.rfl.apply_right))
  intro x y
  refine ⟨fun h => hk h,?_⟩
  cases x with
  | inl x => cases y with
    | inl y => intro h; exact hleft (Quotient.exact (Sum.inl.inj h))
    | inr y => intro h; exact False.elim (Sum.inl_ne_inr (by exact h))
  | inr x => cases y with
    | inl y => intro h; exact False.elim (Sum.inr_ne_inl (by exact h))
    | inr y => intro h; exact hright (Quotient.exact (Sum.inr.inj h))

omit [DecidableEq D] [DecidableEq E] in
lemma sum_components_card : Nat.card (Quotient (M.sum N).components) =
    Nat.card (Quotient M.components) + Nat.card (Quotient N.components) := by
  rw [card_quotient_of_classifier _ (M.sumClassifier N) (M.sum_components N) ?_,Nat.card_sum]
  intro z; cases z with
  | inl z => obtain ⟨x,rfl⟩ := Quotient.exists_rep z; exact ⟨Sum.inl x,rfl⟩
  | inr z => obtain ⟨x,rfl⟩ := Quotient.exists_rep z; exact ⟨Sum.inr x,rfl⟩

omit [DecidableEq D] [DecidableEq E] in
lemma sum_not_components (x : D) (y : E) : ¬ (M.sum N).components (Sum.inl x) (Sum.inr y) := by
  rw [M.sum_components N]
  exact Sum.inl_ne_inr

lemma sum_euler : (M.sum N).euler = M.euler + N.euler := by
  obtain ⟨n,hn⟩ := M.card_darts_even
  obtain ⟨m,hm⟩ := N.card_darts_even
  rw [euler,euler,euler,sum_vertex,cycles_sum]
  change cycles M.vertex + cycles N.vertex + cycles (Equiv.sumCongr M.face N.face) - _ = _
  rw [cycles_sum,Fintype.card_sum,Nat.cast_add]
  omega

theorem sum_genusZero (hM : M.GenusZero) (hN : N.GenusZero) : (M.sum N).GenusZero := by
  change (M.sum N).euler = _
  rw [M.sum_euler N,M.sum_components_card N]
  change M.euler = _ at hM
  change N.euler = _ at hN
  rw [hM,hN,Nat.cast_add,mul_add]

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PictureTriangulation
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*}
namespace PictureMap
variable (M : PictureMap D)

/-- Three individually indexed sides for each old side: its old edge, and
two radii to the new center of the old face. This is literal face starring. -/
abbrev StarDart (D : Type*) := D ⊕ (D ⊕ D)

def starFace : Perm (StarDart D) where
  toFun := fun x => match x with
    | .inl x => .inr (.inl x)
    | .inr (.inl x) => .inr (.inr x)
    | .inr (.inr x) => .inl x
  invFun := fun x => match x with
    | .inl x => .inr (.inr x)
    | .inr (.inl x) => .inl x
    | .inr (.inr x) => .inr (.inl x)
  left_inv := by rintro (x | (x | x)) <;> rfl
  right_inv := by rintro (x | (x | x)) <;> rfl

def starEdgeFun : StarDart D → StarDart D
  | .inl x => .inl (M.edge x)
  | .inr (.inl x) => .inr (.inr (M.face x))
  | .inr (.inr x) => .inr (.inl (M.face⁻¹ x))

lemma starEdge_sq (x : StarDart D) : M.starEdgeFun (M.starEdgeFun x) = x := by
  rcases x with x | (x | x) <;> simp only [starEdgeFun,M.edge_edge,Perm.inv_def,
    Equiv.symm_apply_apply,Equiv.apply_symm_apply]

def starEdge : Perm (StarDart D) where
  toFun := M.starEdgeFun
  invFun := M.starEdgeFun
  left_inv := M.starEdge_sq
  right_inv := M.starEdge_sq

/-- A triangular rotation system obtained by starring every face; old edge
copies are preserved, and each old face has a distinct new center. -/
def triangulation : PictureMap (StarDart D) where
  face := starFace
  edge := M.starEdge
  edge_sq := by ext x; exact M.starEdge_sq x
  edge_ne := by
    rintro (x | (x | x)) h
    · exact M.edge_ne x (Sum.inl.inj h)
    · exact Sum.inr_ne_inl (Sum.inr.inj h)
    · exact Sum.inl_ne_inr (Sum.inr.inj h)

@[simp] lemma triangulation_face_left (x : D) :
    M.triangulation.face (.inl x) = .inr (.inl x) := rfl
@[simp] lemma triangulation_face_middle (x : D) :
    M.triangulation.face (.inr (.inl x)) = .inr (.inr x) := rfl
@[simp] lemma triangulation_face_right (x : D) :
    M.triangulation.face (.inr (.inr x)) = .inl x := rfl
@[simp] lemma triangulation_vertex_left (x : D) :
    M.triangulation.vertex (.inl x) = .inr (.inl (M.edge x)) := rfl
@[simp] lemma triangulation_vertex_middle (x : D) :
    M.triangulation.vertex (.inr (.inl x)) = .inl (M.face x) := rfl
@[simp] lemma triangulation_vertex_right (x : D) :
    M.triangulation.vertex (.inr (.inr x)) = .inr (.inr (M.face⁻¹ x)) := rfl

def starIndex : StarDart D → D := Sum.elim id (Sum.elim id id)

lemma star_face_to_left (x : StarDart D) :
    M.triangulation.face.SameCycle x (.inl (starIndex x)) := by
  rcases x with x | (x | x)
  · exact SameCycle.rfl
  · exact (SameCycle.rfl (x := Sum.inl x)).apply_left
  · exact (SameCycle.rfl (x := Sum.inr (Sum.inr x))).apply_right

lemma triangulation_face_cycle (x y : StarDart D) :
    M.triangulation.face.SameCycle x y ↔ starIndex x = starIndex y := by
  constructor
  · intro h
    apply sameCycle_one.mp (semiconj_perm_sameCycle
      (t := (1 : Perm D)) (j := starIndex) ?_ h)
    rintro (z | (z | z)) <;> rfl
  · intro h
    exact (M.star_face_to_left x).trans (by rw [h]; exact (M.star_face_to_left y).symm)

variable [DecidableEq D] [Fintype D]

lemma triangulation_face_cycles : cycles M.triangulation.face = (Fintype.card D : ℤ) := by
  rw [cycles_eq_card_classes,card_quotient_of_classifier _ starIndex M.triangulation_face_cycle ?_]
  · rw [Nat.card_eq_fintype_card]
  · intro x; exact ⟨.inl x,rfl⟩

/-- All new faces have exactly three sides, including when the old map had
loops, multiple edges, or monogons. -/
lemma triangulation_face_degree (x : StarDart D) :
    Fintype.card {y : StarDart D // M.triangulation.face.SameCycle x y} = 3 := by
  rw [Fintype.card_of_subtype
    ({.inl (starIndex x),.inr (.inl (starIndex x)),.inr (.inr (starIndex x))} : Finset (StarDart D))
    (by
      rintro (y | (y | y)) <;> rw [M.triangulation_face_cycle] <;>
        simp [starIndex,eq_comm])]
  simp

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PolygonSphereFurther
section
namespace OAI

section
section
noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D B : Type*}

namespace PolygonSphere
variable {I : Type*} (q : Perm I)

def turn : Perm (Bool × I) where
  toFun x := (x.1,if x.1 then q x.2 else q⁻¹ x.2)
  invFun x := (x.1,if x.1 then q⁻¹ x.2 else q x.2)
  left_inv := by rintro ⟨b,i⟩; cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,Perm.inv_def,apply_symm_apply,symm_apply_apply]
  right_inv := by rintro ⟨b,i⟩; cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,Perm.inv_def,apply_symm_apply,symm_apply_apply]

def flip : Perm (Bool × I) where
  toFun x := (!x.1,x.2)
  invFun x := (!x.1,x.2)
  left_inv := by rintro ⟨b,i⟩; cases b <;> rfl
  right_inv := by rintro ⟨b,i⟩; cases b <;> rfl

/-- The sphere obtained by pairing a polygon with a reversed copy. It is the
literal base case of a cellular disk picture after adjoining its outside. -/
def pairing : PictureMap (Bool × I) where
  face := turn q
  edge := flip
  edge_sq := by apply Equiv.ext; rintro ⟨b,i⟩; cases b <;> rfl
  edge_ne := by rintro ⟨b,i⟩ he; cases b <;> exact Bool.noConfusion (congrArg Prod.fst he)

lemma turn_orientation (x : Bool × I) : (turn q x).1 = x.1 := rfl

lemma face_sameCycle_pos {i j : I} (h : q.SameCycle i j) :
    (turn q).SameCycle (true,i) (true,j) :=
  semiconj_perm_sameCycle (j := fun i => (true,i)) (fun _ => rfl) h

lemma face_sameCycle_neg {i j : I} (h : q.SameCycle i j) :
    (turn q).SameCycle (false,i) (false,j) :=
  semiconj_perm_sameCycle (j := fun i => (false,i)) (fun _ => rfl) h.inv

lemma face_classes (hq : ∀ i j, q.SameCycle i j) (x y : Bool × I) :
    (turn q).SameCycle x y ↔ x.1 = y.1 := by
  constructor
  · intro h
    exact sameCycle_one.mp (semiconj_perm_sameCycle (t := (1 : Perm Bool))
      (j := Prod.fst) (turn_orientation q) h)
  · rcases x with ⟨b,i⟩; rcases y with ⟨c,j⟩
    intro h
    cases h
    cases b
    · exact face_sameCycle_neg q (hq i j)
    · exact face_sameCycle_pos q (hq i j)

/-- Vertex classifier for the doubled boundary: vertices are NOT assumed as
incidence fields; they are computed from face-turn times side-pairing. -/
def vertexIndex (x : Bool × I) : I := if x.1 then x.2 else q x.2

lemma vertex_index (x : Bool × I) : vertexIndex q ((pairing q).vertex x) = vertexIndex q x := by
  rcases x with ⟨b,i⟩; cases b <;> simp [vertexIndex,PictureMap.vertex,pairing,turn,flip]

lemma vertex_classes (x y : Bool × I) :
    (pairing q).vertex.SameCycle x y ↔ vertexIndex q x = vertexIndex q y := by
  constructor
  · intro h
    exact sameCycle_one.mp (semiconj_perm_sameCycle (t := (1 : Perm I))
      (j := vertexIndex q) (vertex_index q) h)
  · rcases x with ⟨b,i⟩; rcases y with ⟨c,j⟩
    cases b <;> cases c <;> intro h
    · have he : i = j := q.injective h
      subst j
      exact SameCycle.rfl
    · have he : q i = j := h
      subst j
      exact SameCycle.rfl.apply_right
    · have he : i = q j := h
      subst i
      have h' : (pairing q).vertex (true,q j) = (false,j) := by
        simp [PictureMap.vertex,pairing,turn,flip]
      exact h' ▸ (SameCycle.rfl (x := (true,q j))).apply_right
    · have he : i = j := h
      subst j
      exact SameCycle.rfl

variable [Fintype I]

lemma connected (hq : ∀ i j, q.SameCycle i j) (x y : Bool × I) :
    (pairing q).components x y := by
  have h₁ : (pairing q).components x (true,y.2) := by
    rcases x with ⟨b,i⟩
    cases b
    · exact (pairing q).components.trans'
        ((pairing q).edge_le_components (SameCycle.rfl (x := (false,i))).apply_right)
        ((pairing q).face_le_components (face_sameCycle_pos q (hq i y.2)))
    · exact (pairing q).face_le_components (face_sameCycle_pos q (hq i y.2))
  have h₂ : (pairing q).components (true,y.2) y := by
    rcases y with ⟨b,j⟩; cases b
    · exact (pairing q).edge_le_components (SameCycle.rfl (x := (true,j))).apply_right
    · exact (pairing q).components.refl' _
  exact (pairing q).components.trans' h₁ h₂

theorem genusZero [DecidableEq I] (hq : ∀ i j, q.SameCycle i j) (i₀ : I) : (pairing q).GenusZero := by
  have hf : cycles (pairing q).face = 2 := by
    change cycles (turn q) = 2
    have h := cycles_of_classifier (turn q) Prod.fst (face_classes q hq) (fun b => ⟨(b,i₀),rfl⟩)
    simpa using h
  have hv : cycles (pairing q).vertex = Fintype.card I :=
    cycles_of_classifier _ (vertexIndex q) (vertex_classes q) (fun i => ⟨(true,i),rfl⟩)
  have hc : Nat.card (Quotient (pairing q).components) = 1 := by
    have h := card_quotient_of_classifier (pairing q).components (fun _ => ())
      (fun x y => ⟨fun _ => rfl,fun _ => connected q hq x y⟩) (fun _ => ⟨(true,i₀),rfl⟩)
    simpa using h
  change (pairing q).euler = 2 * (Nat.card (Quotient (pairing q).components) : ℤ)
  rw [PictureMap.euler,hf,hv,hc,Fintype.card_prod,Fintype.card_bool]
  push_cast
  omega

end PolygonSphere
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PlanarEdgeOrdering
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]

omit [DecidableEq D] [Fintype D] in
lemma joins_append (s : Setoid D) (l r : List (D × D)) :
    joins s (l ++ r) = joins (joins s l) r := by
  induction l generalizing s with
  | nil => rfl
  | cons ab l ih => exact ih _

omit [Fintype D] in
lemma swaps_append (l r : List (D × D)) : swaps (l ++ r) = swaps l * swaps r := by
  simp only [swaps,List.map_append,List.prod_append]

/-- Equality in the Euler potential propagates to every initial segment.
It therefore rules out a hidden handle in every sub-pairing, not only in the
fully glued surface. -/
lemma potential_prefix_eq {p : Perm D} {s : Setoid D}
    (hp : SameCycle.setoid p ≤ s) (l r : List (D × D))
    (he : cycles (p * swaps (l ++ r)) - 2 * (Nat.card (Quotient (joins s (l ++ r))) : ℤ) =
      cycles p - 2 * (Nat.card (Quotient s) : ℤ) + (l ++ r).length) :
    cycles (p * swaps l) - 2 * (Nat.card (Quotient (joins s l)) : ℤ) =
      cycles p - 2 * (Nat.card (Quotient s) : ℤ) + l.length := by
  have h₁ := potential_list hp l
  have h₂ := potential_list (sameCycle_joins hp l) r
  rw [swaps_append,joins_append,← mul_assoc,List.length_append,Nat.cast_add] at he
  omega

/-- At an Euler-equality step, an edge already in a connected component MUST
split a boundary cycle. Merging two boundary cycles within that component
would create a handle and strictly lose two units of Euler potential. -/
lemma potential_step_sameCycle {p : Perm D} {s : Setoid D}
    (hp : SameCycle.setoid p ≤ s) (a b : D)
    (he : cycles (p * swap a b) - 2 * (Nat.card (Quotient (glue s a b)) : ℤ) =
      cycles p - 2 * (Nat.card (Quotient s) : ℤ) + 1) :
    p.SameCycle a b ↔ s a b := by
  refine ⟨fun h => hp h,?_⟩
  intro hs
  by_contra hn
  rw [glue_eq_of_rel _ _ _ hs] at he
  have hc := cycles_merge_right p hn
  omega

namespace PictureMap
variable (M : PictureMap D)

lemma paired_joins (l : List (D × D)) (hl : swaps l = M.edge)
    (hpairs : ∀ ab ∈ l, M.edge ab.1 = ab.2) :
    joins (SameCycle.setoid M.vertex) l = M.components := by
  apply le_antisymm
  · apply joins_le _ _ _ M.vertex_le_components
    intro ab hab
    apply M.edge_le_components
    rw [← hpairs ab hab]
    exact SameCycle.rfl.apply_right
  · apply sup_le
    · exact le_joins _ _
    · have h₁ : SameCycle.setoid (1 : Perm D) ≤ SameCycle.setoid M.vertex := by
        intro a b hab
        exact (hab.eq_of_left rfl).sameCycle M.vertex
      have h := sameCycle_joins h₁ l
      simpa only [one_mul,hl] using h

lemma paired_potential_eq (hG : M.GenusZero) (l : List (D × D))
    (hl : swaps l = M.edge) (hn : 2 * l.length = Fintype.card D)
    (hpairs : ∀ ab ∈ l, M.edge ab.1 = ab.2) :
    cycles (M.vertex * swaps l) -
      2 * (Nat.card (Quotient (joins (SameCycle.setoid M.vertex) l)) : ℤ) =
      cycles M.vertex - 2 * (Nat.card (Quotient (SameCycle.setoid M.vertex)) : ℤ) + l.length := by
  rw [M.paired_joins l hl hpairs,hl]
  have hv : M.vertex * M.edge = M.face := by rw [vertex,mul_assoc,M.edge_sq,mul_one]
  rw [hv,← cycles_eq_card_classes]
  have he : M.euler = cycles M.vertex + cycles M.face - l.length := by
    rw [euler]
    omega
  change M.euler = _ at hG
  omega

/-- Every actual genus-zero side pairing admits an edge ordering in which
EVERY partial gluing is maximally planar. This is a finite-permutation
consequence of the actual Euler definition, not a planarity assumption. -/
theorem planar_pairing_order (hG : M.GenusZero) :
    ∃ l : List (D × D), swaps l = M.edge ∧ 2 * l.length = Fintype.card D ∧
      (∀ ab ∈ l, ab.1 ≠ ab.2 ∧ M.edge ab.1 = ab.2) ∧
      ∀ (r t : List (D × D)) (a b : D), l = r ++ (a,b)::t →
        ((M.vertex * swaps r).SameCycle a b ↔ joins (SameCycle.setoid M.vertex) r a b) := by
  obtain ⟨l,hl,hn,hpairs⟩ := involution_pairs M.edge M.edge_sq
  have hsupp : M.edge.support = Finset.univ := by
    ext x; simp only [mem_support,Finset.mem_univ,iff_true]; exact M.edge_ne x
  rw [hsupp,Finset.card_univ] at hn
  refine ⟨l,hl,hn,hpairs,?_⟩
  intro r t a b he
  have hfull := M.paired_potential_eq hG l hl hn (fun ab hab => (hpairs ab hab).2)
  rw [he] at hfull
  have hr := potential_prefix_eq (p := M.vertex) (s := SameCycle.setoid M.vertex) le_rfl r ((a,b)::t) hfull
  have hmid : cycles (M.vertex * swaps (r ++ [(a,b)])) -
      2 * (Nat.card (Quotient (joins (SameCycle.setoid M.vertex) (r ++ [(a,b)]))) : ℤ) =
      cycles M.vertex - 2 * (Nat.card (Quotient (SameCycle.setoid M.vertex)) : ℤ) + (r ++ [(a,b)]).length := by
    apply potential_prefix_eq (p := M.vertex) (s := SameCycle.setoid M.vertex) le_rfl (r ++ [(a,b)]) t
    simpa only [List.append_assoc,List.singleton_append] using hfull
  apply potential_step_sameCycle (sameCycle_joins (p := M.vertex) (s := SameCycle.setoid M.vertex) le_rfl r) a b
  rw [swaps_append,show swaps [(a,b)] = swap a b from by simp only [swaps,List.map_cons,
      List.map_nil,List.prod_cons,List.prod_nil,mul_one],← mul_assoc,joins_append] at hmid
  simp only [joins,List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one] at hmid
  omega

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PlanarSubpairing
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]

lemma joins_pairing (p q : Perm D) (l : List (D × D)) (hl : swaps l = q)
    (hpairs : ∀ ab ∈ l, q ab.1 = ab.2) :
    joins (SameCycle.setoid p) l = SameCycle.setoid p ⊔ SameCycle.setoid q := by
  apply le_antisymm
  · apply joins_le _ _ _ le_sup_left
    intro ab hab
    apply (show SameCycle.setoid q ≤ SameCycle.setoid p ⊔ SameCycle.setoid q from le_sup_right)
    rw [← hpairs ab hab]; exact SameCycle.rfl.apply_right
  · apply sup_le (le_joins _ _)
    have h₁ : SameCycle.setoid (1 : Perm D) ≤ SameCycle.setoid p := by
      intro a b hab; exact (hab.eq_of_left rfl).sameCycle p
    have h := sameCycle_joins h₁ l
    simpa only [one_mul,hl] using h

namespace PictureMap
variable (M : PictureMap D) (q : Perm D)
variable (hsub : ∀ x, q x = x ∨ q x = M.edge x)
include hsub

omit [DecidableEq D] [Fintype D] in
lemma subpairing_edge (x : D) : q (M.edge x) = M.edge (q x) := by
  rcases hsub x with hx | hx
  · rw [hx]
    rcases hsub (M.edge x) with he | he
    · exact he
    · rw [M.edge_edge] at he
      have hh := q.injective (he.trans hx.symm)
      exact False.elim (M.edge_ne x hh)
  · rw [hx,M.edge_edge]
    rcases hsub (M.edge x) with he | he
    · have hh := q.injective (hx.trans he.symm)
      exact False.elim ((M.edge_ne x) hh.symm)
    · simpa only [M.edge_edge] using he

omit [DecidableEq D] [Fintype D] in
lemma subpairing_sq : q * q = 1 := by
  ext x
  change q (q x) = x
  rcases hsub x with hx | hx
  · rw [hx,hx]
  · rw [hx,M.subpairing_edge q hsub x,hx,M.edge_edge]

omit [DecidableEq D] [Fintype D] in
lemma complement_subpairing (x : D) : (q * M.edge) x = x ∨ (q * M.edge) x = M.edge x := by
  rw [mul_apply,M.subpairing_edge q hsub x]
  rcases hsub x with hx | hx
  · exact Or.inr (congrArg M.edge hx)
  · exact Or.inl ((congrArg M.edge hx).trans (M.edge_edge x))

lemma complement_support : (q * M.edge).support = Finset.univ \ q.support := by
  ext x
  simp only [mem_support,Finset.mem_sdiff,Finset.mem_univ,true_and,not_not]
  rw [mul_apply,M.subpairing_edge q hsub x]
  rcases hsub x with hx | hx
  · rw [hx]; exact ⟨fun _ => rfl,fun _ => M.edge_ne x⟩
  · rw [hx,M.edge_edge]
    simp only [ne_eq,not_true_eq_false]
    exact iff_of_false (fun h => h) (M.edge_ne x)

/-- Literal edge-subgraph planarity with retained vertex slots. Fixed points
of q are unpaired stubs, so support/2 counts ONLY remaining edges. This
Euler equation is proved for EVERY chosen subset of actual edges, and is the
subgraph input needed in a recursive planar separator construction. -/
theorem subpairing_euler (hG : M.GenusZero) :
    cycles M.vertex + cycles (M.vertex * q) - (q.support.card : ℤ) / 2 =
      2 * (Nat.card (Quotient (SameCycle.setoid M.vertex ⊔ SameCycle.setoid q)) : ℤ) := by
  obtain ⟨l,hl,hn,hpairs⟩ := involution_pairs q (M.subpairing_sq q hsub)
  let r := q * M.edge
  have hrsub := M.complement_subpairing q hsub
  obtain ⟨t,ht,htn,htpairs⟩ := involution_pairs r (M.subpairing_sq r hrsub)
  have hsupp : q.support.card + r.support.card = Fintype.card D := by
    rw [show r.support = Finset.univ \ q.support from M.complement_support q hsub]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
    have hh := Finset.card_le_card (Finset.subset_univ q.support)
    rw [Finset.card_univ] at hh
    omega
  have hprod : swaps (l ++ t) = M.edge := by
    rw [swaps_append,show swaps l = q from hl,show swaps t = r from ht]
    change q * (q * M.edge) = M.edge
    rw [← mul_assoc,M.subpairing_sq q hsub,one_mul]
  have hlen : 2 * (l ++ t).length = Fintype.card D := by
    rw [List.length_append]; omega
  have hact : ∀ ab ∈ l ++ t, M.edge ab.1 = ab.2 := by
    intro ab hab
    rcases List.mem_append.mp hab with hab | hab
    · obtain ⟨hne,he⟩ := hpairs ab hab
      rcases hsub ab.1 with hx | hx
      · exact False.elim (hne (hx.symm.trans he))
      · exact hx.symm.trans he
    · obtain ⟨hne,he⟩ := htpairs ab hab
      rcases hrsub ab.1 with hx | hx
      · exact False.elim (hne (hx.symm.trans he))
      · exact hx.symm.trans he
  have hfull := M.paired_potential_eq hG (l ++ t) hprod hlen hact
  have hp := potential_prefix_eq (p := M.vertex) (s := SameCycle.setoid M.vertex) le_rfl l t hfull
  rw [joins_pairing M.vertex q l hl (fun ab hab => (hpairs ab hab).2),
    show swaps l = q from hl,← cycles_eq_card_classes] at hp
  omega

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.FaceSplit
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]
namespace PictureMap
variable (M : PictureMap D)

lemma components_le_glue_splice (a b : D) :
    M.components ≤ glue (M.splice a b).components a b := by
  let s := glue (M.splice a b).components a b
  have hs : (M.splice a b).components ≤ s := le_glue _ _ _
  have ht : ∀ x, s x (swap a b x) := fun x =>
    sameCycle_swap_le (glue_pair _ a b) SameCycle.rfl.apply_right
  apply M.components_le
  · intro x
    have hf := hs ((M.splice a b).face_le_components (SameCycle.rfl (x := swap a b x)).apply_right)
    have he : (M.splice a b).face (swap a b x) = M.face x := by simp [splice]
    rw [he] at hf
    exact s.trans' (ht x) hf
  · intro x
    exact hs ((M.splice a b).edge_le_components SameCycle.rfl.apply_right)

lemma split_components_glue (a b : D) (hf : M.face.SameCycle a b) :
    glue (M.splice a b).components a b = M.components := by
  have hab : M.components a b := M.face_le_components hf
  have hnew : (M.splice a b).components ≤ M.components := by
    have h := M.splice_components_le a b
    rwa [glue_eq_of_rel _ _ _ hab] at h
  exact le_antisymm (glue_le _ _ _ hnew hab) (M.components_le_glue_splice a b)

lemma split_components_card (a b : D) (hf : M.face.SameCycle a b) :
    (Nat.card (Quotient (M.splice a b).components) : ℤ) =
      Nat.card (Quotient M.components) +
        if (M.splice a b).components a b then 0 else 1 := by
  have h := card_glue (M.splice a b).components a b
  rw [M.split_components_glue a b hf] at h
  omega

/-- Split a face at ANY two of its corners, identifying their endpoint
regions. Neither an embedded boundary nor distinct source endpoints is
required. If the endpoints were already equal the affected sphere can
split into two; otherwise the number of components is unchanged. -/
theorem split_genusZero (hM : M.GenusZero) (a b : D)
    (hne : a ≠ b) (hf : M.face.SameCycle a b) : (M.splice a b).GenusZero := by
  have hF := cycles_split_right M.face hne hf
  have hC := M.split_components_card a b hf
  have hV := M.splice_vertex a b
  change M.euler = _ at hM
  change (M.splice a b).euler = _
  by_cases hv : M.vertex.SameCycle (M.edge a) (M.edge b)
  · have hc := cycles_split_right M.vertex (M.edge.injective.ne hne) hv
    have hE : (M.splice a b).euler = M.euler + 2 := by
      rw [euler,euler,hV]
      change cycles (M.vertex * swap (M.edge a) (M.edge b)) + cycles (M.face * swap a b) - _ = _
      rw [hc,hF]; ring
    have he := (M.splice a b).euler_le
    split_ifs at hC <;> omega
  · have hc := cycles_merge_right M.vertex hv
    have hE : (M.splice a b).euler = M.euler := by
      rw [euler,euler,hV]
      change cycles (M.vertex * swap (M.edge a) (M.edge b)) + cycles (M.face * swap a b) - _ = _
      omega
    have hv' : (M.splice a b).vertex.SameCycle (M.edge a) (M.edge b) := by
      rw [hV]
      exact sameCycle_after_swap_right M.vertex hv
    have hsame : (M.splice a b).components a b := by
      apply (M.splice a b).components.trans' ((M.splice a b).edge_le_components (SameCycle.rfl (x := a)).apply_right)
      exact (M.splice a b).components.trans' ((M.splice a b).vertex_le_components hv')
        ((M.splice a b).components.symm' ((M.splice a b).edge_le_components (SameCycle.rfl (x := b)).apply_right))
    rw [ite_eq_left hsame] at hC
    omega

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end
end

-- MODULE OAI.LinearAlgebra.MatrixMultiplication.Arithmetic.Complexity
section
namespace OAI

/-! Division-free arithmetic programs over a field and their operation counts. -/

noncomputable section

open scoped BigOperators

namespace MatrixMultiplication.Arithmetic

namespace Gate

variable {F Input Register : Type*}

end Gate

namespace Program

variable {F Input : Type*}

@[simp] theorem eval_step_zero [Field F] {r : ℕ} (p : Program F Input r)
    (g : Gate F Input (Fin r)) (inputs : Input → F) :
    (p.step g).eval inputs 0 = g.eval inputs (p.eval inputs) := rfl

@[simp] theorem eval_step_succ [Field F] {r : ℕ} (p : Program F Input r)
    (g : Gate F Input (Fin r)) (inputs : Input → F) (i : Fin r) :
    (p.step g).eval inputs i.succ = p.eval inputs i := rfl

@[simp] theorem cost_step {r : ℕ} (p : Program F Input r)
    (g : Gate F Input (Fin r)) : (p.step g).cost = p.cost + g.cost := rfl

end Program

namespace MatrixAlgorithm

variable {F : Type*} [Field F] {a b c : ℕ}

theorem correct_iff_entries (P : MatrixAlgorithm F a b c) :
    P.Correct ↔ ∀ (A : Matrix (Fin a) (Fin b) F) (B : Matrix (Fin b) (Fin c) F)
      (i : Fin a) (k : Fin c),
      P.program.eval (matrixInputs A B) (P.output i k) = ∑ j, A i j * B j k := by
  constructor
  · intro h A B i k
    exact congrFun (congrFun (h A B) i) k
  · intro h A B
    funext i k
    exact h A B i k

end MatrixAlgorithm

def scalarAlgorithm (F : Type*) [Field F] : MatrixAlgorithm F 1 1 1 where
  registers := 3
  program := ((Program.nil.step (.input (.inl (0, 0)))).step
    (.input (.inr (0, 0)))).step (.mul 1 0)
  output := fun _ _ => 0

theorem scalarAlgorithm_correct (F : Type*) [Field F] : (scalarAlgorithm F).Correct := by
  intro A B
  funext i k
  have hi : i = 0 := Subsingleton.elim _ _
  have hk : k = 0 := Subsingleton.elim _ _
  subst i
  subst k
  change A 0 0 * B 0 0 = (A * B) 0 0
  simp [Matrix.mul_apply]

@[simp] theorem scalarAlgorithm_cost (F : Type*) [Field F] : (scalarAlgorithm F).cost = 1 := rfl

theorem one_le_innerSize {n : ℕ} (hn : 1 ≤ n) (k : ℝ) : 1 ≤ innerSize n k := by
  apply Nat.one_le_ceil_iff.mpr
  exact Real.rpow_pos_of_pos (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)) k

@[simp] theorem innerSize_zero (n : ℕ) : innerSize n 0 = 1 := by
  simp [innerSize]

@[simp] theorem innerSize_one (n : ℕ) : innerSize n 1 = n := by
  simp [innerSize]

theorem innerSize_mono {n : ℕ} (hn : 1 ≤ n) {k l : ℝ} (hkl : k ≤ l) :
    innerSize n k ≤ innerSize n l := by
  exact Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hkl)

theorem innerSize_le_pow {a b n t : ℕ} {k : ℝ} (hk : 0 ≤ k)
    (hn : n ≤ a ^ t) (hab : (a : ℝ) ^ k ≤ b) : innerSize n k ≤ b ^ t := by
  apply Nat.ceil_le.mpr
  calc
    (n : ℝ) ^ k ≤ ((a ^ t : ℕ) : ℝ) ^ k :=
      Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hn) hk
    _ = ((a : ℝ) ^ k) ^ t := by
      rw [Nat.cast_pow, ← Real.rpow_pow_comm (Nat.cast_nonneg a)]
    _ ≤ (b : ℝ) ^ t := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg a) k) hab t
    _ = ((b ^ t : ℕ) : ℝ) := by rw [Nat.cast_pow]

theorem innerSize_cast_le {n : ℕ} (hn : 1 ≤ n) {k : ℝ} (hk : 0 ≤ k) :
    (innerSize n k : ℝ) ≤ 2 * (n : ℝ) ^ k := by
  have hpow : 1 ≤ (n : ℝ) ^ k := Real.one_le_rpow (by exact_mod_cast hn) hk
  have hceil := (Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg n) k)).le
  change (⌈(n : ℝ) ^ k⌉₊ : ℝ) ≤ _
  linarith

end MatrixMultiplication.Arithmetic

end

end OAI
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.Fermion.PascalInverse
section
/-! # Integral unimodularity of the fermion pairing

Vandermonde and Cauchy--Binet identify the unsigned pairing with the Gram
matrix of Pascal minors. Energy truncation removes only zero columns from
each row. Equal-energy blocks of the Pascal matrix are identity matrices.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

open Matrix Finset

private noncomputable def pascalMatrix (H : ℕ) : Matrix (Label H) (Label H) ℤ :=
  Matrix.of fun i j ↦ pascalMinor i.val j.val

private theorem det_pascalMatrix (H : ℕ) : (pascalMatrix H).det = 1 := by
  classical
  let w (i : Label H) := weight i.val
  have ht : (pascalMatrix H).transpose.BlockTriangular w := by
    intro i j hj
    change pascalMinor j.val i.val = 0
    by_contra hn
    rcases eq_or_weight_lt_of_pascalMinor_ne_zero hn with he | he
    · simp only [w, he, lt_self_iff_false] at hj
    · exact he.not_gt hj
  have hblock (a : ℕ) : ((pascalMatrix H).transpose.toSquareBlock w a) = 1 := by
    ext i j
    by_cases he : i = j
    · subst j
      rw [Matrix.one_apply_eq]
      exact pascalMinor_self i.val.val
    · rw [Matrix.one_apply_ne he]
      change pascalMinor j.val.val i.val.val = 0
      by_contra hn
      rcases eq_or_weight_lt_of_pascalMinor_ne_zero hn with hval | hlt
      · exact he (Subtype.ext (Subtype.ext hval.symm))
      · exact hlt.ne (i.property.trans j.property.symm)
  rw [← Matrix.det_transpose, ht.det]
  simp [hblock]

private theorem gram_pairing (H : ℕ) :
    (Matrix.of (fun i j : Label H ↦ pairing i.val j.val)) =
      (Matrix.diagonal (fun i : Label H ↦ pairingSign i.val)) *
        (pascalMatrix H * (pascalMatrix H).transpose) := by
  classical
  ext i j
  rw [Matrix.diagonal_mul]
  simp only [Matrix.of_apply, pairing, Matrix.mul_apply,
    Matrix.transpose_apply, pascalMatrix]
  congr 1
  have hset {S : Finset ℕ} (hS : S ∈ (states (H : ℤ)).erase ∅) : S ⊆ range H := by
    intro k hk
    exact mem_range.mpr ((mode_lt_weight hk).trans_le (label_weight_le ⟨S,hS⟩))
  rw [pascal_gram_minor (hset i.property)]
  change _ = ∑ a : Label H, pascalMinor i.val a.val * pascalMinor j.val a.val
  rw [Finset.sum_coe_sort ((states (H : ℤ)).erase ∅) (fun S ↦ pascalMinor i.val S * pascalMinor j.val S)]
  symm
  apply sum_subset (fun S hS ↦ mem_powerset.mpr (hset hS))
  intro S _ hS
  by_cases hn : pascalMinor i.val S = 0
  · simp [hn]
  · apply False.elim (hS _)
    apply mem_erase.mpr
    constructor
    · intro h0
      subst S
      have hc : (∅ : Finset ℕ).card ≠ i.val.card := by
        simpa using (label_nonempty i).card_pos.ne
      exact hn (by rw [pascalMinor, stateMinor, dite_eq_right hc])
    · rw [mem_states, Int.ofNat_le]
      rcases eq_or_weight_lt_of_pascalMinor_ne_zero hn with he | he
      · exact he ▸ label_weight_le i
      · exact he.le.trans (label_weight_le i)

/-- The finite truncated coefficient pairing admits an integral left inverse
for all energy cutoffs, including an empty label set. -/
theorem pairing_left_inverse (H : ℕ) :
    ∃ A : Matrix (Label H) (Label H) ℤ,
      A * (Matrix.of (fun i j : Label H ↦ pairing i.val j.val)) = 1 := by
  classical
  apply IsUnit.exists_left_inv
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [gram_pairing, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    det_pascalMatrix, mul_one, mul_one, Matrix.det_diagonal]
  apply IsUnit.prod_univ_iff.mpr
  exact fun i ↦ IsUnit.pow _ (isUnit_one.neg)

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- PART OAI.SpectralParts.P13
section


-- MODULE OAI.Fused.B0048
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.ScalarRestriction
section
/-! # Absorbing a scalar in one tensor leg -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

variable {I K : Type*} [Fintype I] [Nonempty I] [CommSemiring K]
  {A : I → Type*} [∀ i, Fintype (A i)]

/-- Scaling the identity matrix at one site realizes a scalar multiple as a
restriction. The scalar may be zero. -/
theorem scalar_mul_restricts (c : K) (T : (∀ i, A i) → K) :
    Crossing.IsRestriction (c • T) T := by
  classical
  let i₀ := Classical.arbitrary I
  refine ⟨fun i y x ↦ if x = y then (if i = i₀ then c else 1) else 0, fun x ↦ ?_⟩
  simp_rw [Fintype.prod_ite_zero]
  simp [← funext_iff, mul_ite, mul_comm]

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.RankSpan
section
/-! # Rank of tensors in a finitely generated span -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation

/-- A linear combination of a finite family of tensors of rank at most
`s` has rank at most `s` times the size of the family. -/
theorem rankAtMost_of_mem_span {F X Y Z I : Type*} [CommSemiring F] [Fintype I]
    (W : I → Tensor F X Y Z) {s : ℕ} (hW : ∀ i, (W i).RankAtMost s)
    {T : Tensor F X Y Z} (hT : T ∈ Submodule.span F (Set.range W)) :
    T.RankAtMost (Fintype.card I * s) := by
  obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hT
  choose a b c h using fun i => (hW i).scale (d i)
  let A (p : I × Fin s) := a p.1 p.2
  let B (p : I × Fin s) := b p.1 p.2
  let C (p : I × Fin s) := c p.1 p.2
  have heq : ∑ i, d i • W i = fun x y z =>
      ∑ p, Tensor.rankOne (A p) (B p) (C p) x y z := by
    funext x y z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl (fun i _ => congrFun (congrFun (congrFun (h i) x) y) z)
  rw [heq]
  simpa using Tensor.rankAtMost_sum_rankOne A B C

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PermutationStretch
section
/-!
# The independent diagonals in the permutation stretch

Write the sites as a common site `u` and two families `B`, `C`. The other sites
carry one-dimensional spaces. We keep the coordinates at *each* site of each
family. A tagged permutation acts on the power factors at all sites of `C`.
A local map at `u` reads the tag chosen for a pair of words and completes the
permutation of the private `C` tensor. This yields equation `doubling-independent`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open scoped BigOperators Classical
open MatrixMultiplication.Foundation

section

variable {K B C : Type*} [CommSemiring K]

/-- An ordinary restriction, with a separate matrix at every site of `B` and `C`. -/
def SiteRestriction [Fintype B] [Fintype C]
    {U U' : Type*} {X X' : B → Type*} {Y Y' : C → Type*}
    [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (target : Tensor K U' (∀ b, X' b) (∀ c, Y' c))
    (source : Tensor K U (∀ b, X b) (∀ c, Y c)) : Prop :=
  ∃ (A : U' → U → K) (L : ∀ b, X' b → X b → K) (R : ∀ c, Y' c → Y c → K),
    target = Tensor.restrict A (fun x' x => ∏ b, L b (x' b) (x b))
      (fun y' y => ∏ c, R c (y' c) (y c)) source

/-- Choosing one input coordinate for each output coordinate, independently at each
site, gives an ordinary tensor restriction over any commutative semiring. -/
theorem siteRestriction_pullback [Fintype B] [Fintype C]
    {U U' : Type*} {X X' : B → Type*} {Y Y' : C → Type*}
    [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (a : U' → U) (l : ∀ b, X' b → X b) (r : ∀ c, Y' c → Y c)
    (T : Tensor K U (∀ b, X b) (∀ c, Y c)) :
    SiteRestriction (Tensor.pullback a (fun x b => l b (x b)) (fun y c => r c (y c)) T) T := by
  classical
  refine ⟨fun u' u => if u = a u' then 1 else 0,
    fun b x' x => if x = l b x' then 1 else 0,
    fun c y' y => if y = r c y' then 1 else 0, ?_⟩
  rw [Tensor.pullback_eq_restrict]
  simp_rw [Fintype.prod_boole, ← funext_iff]

namespace PermutationStretch

variable {M R W Tag UB UC : Type*} {X : B → Type*} {Y : C → Type*}

/-- A power of a private tensor, keeping its power coordinates at the original sites. -/
def privatePower [Fintype M] (P : UB → (∀ b, X b) → K)
    (u : M → UB) (x : ∀ b, M → X b) : K := ∏ t, P (u t) (fun b => x b t)

/-- Simultaneous permutation at every occupied site fixes a tensor power. -/
theorem privatePower_perm [Fintype M] (P : UB → (∀ b, X b) → K)
    (π : Equiv.Perm M) (u : M → UB) (x : ∀ b, M → X b) :
    privatePower P (u ∘ π) (fun b => x b ∘ π) = privatePower P u x :=
  Equiv.prod_comp π (fun t => P (u t) (fun b => x b t))

/-- A common diagonal on the center and every site of one side of the book. -/
noncomputable def diagonalCoeff (w : W) (x : B → W) : K := by
  classical
  exact if ∀ b, x b = w then 1 else 0

/-- The coefficient of `X^⊗m`, with word coordinates grouped separately from the
coordinates of the two private powers. -/
def sharedPower [Fintype M] (P : UB → (∀ b, X b) → K) (Q : UC → (∀ c, Y c) → K) :
    Tensor K ((M → R) × (M → UB) × (M → UC))
      (∀ b, (M → R) × (M → X b)) (∀ c, (M → R) × (M → Y c)) :=
  fun u x y =>
    diagonalCoeff u.1 (fun b => (x b).1) * diagonalCoeff u.1 (fun c => (y c).1) *
    privatePower P u.2.1 (fun b => (x b).2) * privatePower Q u.2.2 (fun c => (y c).2)

private theorem diagonalCoeff_power [Fintype M] (w : M → R) (x : B → M → R) :
    (∏ t, diagonalCoeff (K := K) (w t) (fun b => x b t)) = diagonalCoeff w x := by
  classical
  have h : (∀ t b, x b t = w t) ↔ ∀ b, x b = w :=
    ⟨fun h b => funext (fun t => h t b), fun h t b => congrFun (h b) t⟩
  simp only [diagonalCoeff, Fintype.prod_boole, h]

/-- The shared power is exactly the sitewise product of `m` copies of a single
common diagonal times the two original private tensors. -/
theorem sharedPower_eq_prod [Fintype M] (P : UB → (∀ b, X b) → K) (Q : UC → (∀ c, Y c) → K)
    (w : M → R) (u : M → UB) (v : M → UC)
    (x : ∀ b, (M → R) × (M → X b)) (y : ∀ c, (M → R) × (M → Y c)) :
    sharedPower P Q (w, u, v) x y =
      ∏ t, diagonalCoeff (w t) (fun b => (x b).1 t) * diagonalCoeff (w t) (fun c => (y c).1 t) *
        P (u t) (fun b => (x b).2 t) * Q (v t) (fun c => (y c).2 t) := by
  simp only [sharedPower, privatePower, Finset.prod_mul_distrib, diagonalCoeff_power]

/-- Tag each permutation at the center and permute its power coordinates at each
site of `C`. Evaluating a coefficient with a fixed tag selects exactly its summand. -/
def tagged [Fintype M] (π : Tag → Equiv.Perm M)
    (P : UB → (∀ b, X b) → K) (Q : UC → (∀ c, Y c) → K) :
    Tensor K (Tag × (M → R) × (M → UB) × (M → UC))
      (∀ b, (M → R) × (M → X b)) (∀ c, (M → R) × (M → Y c)) :=
  fun u x y => sharedPower P Q u.2 x
    (fun c => ((y c).1 ∘ π u.1, (y c).2 ∘ π u.1))

/-- The two private powers times two independent `W`-diagonals, one on each side. -/
def independent [Fintype M] (P : UB → (∀ b, X b) → K) (Q : UC → (∀ c, Y c) → K) :
    Tensor K (W × W × (M → UB) × (M → UC))
      (∀ b, W × (M → X b)) (∀ c, W × (M → Y c)) :=
  fun u x y =>
    diagonalCoeff u.1 (fun b => (x b).1) * diagonalCoeff u.2.1 (fun c => (y c).1) *
    privatePower P u.2.2.1 (fun b => (x b).2) * privatePower Q u.2.2.2 (fun c => (y c).2)

/-- Equation `doubling-independent`. The covering property asks for one permutation
per ordered pair of words. An embedding allows the balanced words `W` to be a
proper subset of the full set `M → R` of diagonal labels. -/
theorem independent_restriction [Fintype B] [Fintype C] [Fintype M] [DecidableEq M] [Fintype R]
    [Fintype Tag] [Fintype UB] [Fintype UC] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (word : W ↪ (M → R)) (π : Tag → Equiv.Perm M)
    (cover : ∀ i j, ∃ k, word j ∘ π k = word i)
    (P : UB → (∀ b, X b) → K) (Q : UC → (∀ c, Y c) → K) :
    SiteRestriction (independent (M := M) (W := W) P Q) (tagged (R := R) π P Q) := by
  classical
  choose k hk using cover
  let center : W × W × (M → UB) × (M → UC) → Tag × (M → R) × (M → UB) × (M → UC) :=
    fun ⟨i, j, u, v⟩ => (k i j, word i, u, v ∘ π (k i j))
  let left : ∀ b, W × (M → X b) → (M → R) × (M → X b) := fun _ x => (word x.1, x.2)
  let right : ∀ c, W × (M → Y c) → (M → R) × (M → Y c) := fun _ y => (word y.1, y.2)
  have e : independent (M := M) (W := W) P Q = Tensor.pullback center
      (fun x b => left b (x b)) (fun y c => right c (y c)) (tagged π P Q) := by
    funext ⟨i, j, u, v⟩ x y
    have hpair (z : W) : word z ∘ π (k i j) = word i ↔ z = j := by
      rw [← hk i j]
      constructor
      · exact fun h => word.injective (funext (fun t => by simpa using congrFun h ((π (k i j)).symm t)))
      · rintro rfl; rfl
    simp only [independent, Tensor.pullback, center, left, right, tagged, sharedPower,
      diagonalCoeff, Function.Embedding.apply_eq_iff_eq, hpair, privatePower_perm]
    split_ifs <;> rfl
  rw [e]
  exact siteRestriction_pullback center left right _

end PermutationStretch
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PermutationControl
section
/-! # The two upper restrictions for permutation stretch

Tensor coordinates are ordered as the common site, the sites of `B`, and the sites
of `C`. A tag selects a permutation of the tensor factors. For the first restriction
each site of `C` reads its own copy of the tag. For the collapsed placements the maps
act on one grouped site. Distinct tags with the same reordered sequence come from a
single copy of that product tensor.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace PermutationControl

open MatrixMultiplication.Foundation
open scoped BigOperators Classical

noncomputable section

variable {K U B C Tag : Type*} [CommSemiring K]

/-- Coefficients of the tagged sum `𝓟(T)`, with the tag in the first slot. -/
def tagged (readC : Tag → C → C) (T : Tensor K U B C) :
    Tensor K (Tag × U) B C :=
  fun x b c => T x.2 b (readC x.1 c)

theorem tagged_sum {J : Type*} [Fintype J] (readC : Tag → C → C)
    (T : J → Tensor K U B C) :
    tagged readC (fun x b c => ∑ j, T j x b c) =
      fun x b c => ∑ j, tagged readC (T j) x b c := rfl

section LocalControl

variable {I : Type*} {V : I → Type*} [Fintype I] [DecidableEq I]
  [∀ i, Fintype (V i)] [Fintype Tag] [Fintype U] [Fintype B]

/-- Product with a common diagonal label at `u` and at every site of `C`. -/
def diagonalControl (T : Tensor K U B (∀ i, V i)) :
    Tensor K (Tag × U) B (∀ i, Tag × V i) := by
  classical
  exact fun x b c =>
    if ∀ i, (c i).1 = x.1 then T x.2 b (fun i => (c i).2) else 0

/-- Each matrix in the product over `i` acts at one original site of `C`.
Only that site's own diagonal label is read, and the matrix at `u` keeps its tag. -/
private theorem tagged_eq_restrict_diagonal (T : Tensor K U B (∀ i, V i))
    (read : Tag → ∀ i, V i → V i) :
    ∃ (A : (Tag × U) → (Tag × U) → K) (M : B → B → K)
      (P : ∀ i, V i → (Tag × V i) → K),
    tagged (fun t c i => read t i (c i)) T =
      Tensor.restrict A M (fun c d => ∏ i, P i (c i) (d i)) (diagonalControl T) ∧
      ∀ b d, M b d = (by classical exact if d = b then 1 else 0) := by
  classical
  refine ⟨fun x d => if d = x then 1 else 0, fun b d => if d = b then 1 else 0,
    fun i c d => if d.2 = read d.1 i c then 1 else 0, ?_, fun _ _ => rfl⟩
  funext x b c
  symm
  unfold Tensor.restrict
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single (fun i => (x.1, read x.1 i (c i)))]
      · simp [diagonalControl, tagged]
      · intro d _ hd
        by_cases h : ∀ i, (d i).1 = x.1
        · have hn : ¬ ∀ i, (d i).2 = read (d i).1 i (c i) := by
            intro he
            exact hd (funext fun i => Prod.ext (h i) ((he i).trans (by rw [h i])))
          simp [Fintype.prod_boole, hn]
        · simp [diagonalControl, h]
      · simp
    · intro d _ hd
      simp [hd]
    · simp
  · intro d _ hd
    simp [hd]
  · simp

/-- The first upper restriction in the permutation stretch: the matrices are local
even before collapsing either side of the book. -/
theorem tagged_siteRestriction_diagonal {H : Type*} [Fintype H] {X : H → Type*}
    [∀ h, Fintype (X h)] (T : Tensor K U (∀ h, X h) (∀ i, V i))
    (read : Tag → ∀ i, V i → V i) :
    SiteRestriction (tagged (fun t c i => read t i (c i)) T) (diagonalControl (Tag := Tag) T) := by
  classical
  obtain ⟨A, M, P, eq, hM⟩ := tagged_eq_restrict_diagonal T read
  refine ⟨A, fun _ b d => if d = b then 1 else 0, P, ?_⟩
  convert eq using 2
  funext b d
  simp only [Fintype.prod_boole, ← funext_iff, hM]
  split_ifs <;> rfl

end LocalControl

/-- The tagged tensor used for the independent-diagonal lower restriction and the
tagged operator used for the upper restrictions agree coefficient by coefficient. -/
theorem tagged_sharedPower {H I J R UB UC : Type*} [Fintype J]
    {X : H → Type*} {Y : I → Type*} (perm : Tag → Equiv.Perm J)
    (P : UB → (∀ h, X h) → K) (Q : UC → (∀ i, Y i) → K) :
    PermutationStretch.tagged (R := R) perm P Q =
    tagged (fun t y i => ((y i).1 ∘ perm t, (y i).2 ∘ perm t))
      (PermutationStretch.sharedPower P Q) := rfl

/-- When `u,C` are grouped, the entire tagged sum is one linear map on that site. -/
def groupedCMap (readC : Tag → C → C) :
    ((U × C) → K) →ₗ[K] (((Tag × U) × C) → K) where
  toFun v := fun x => v (x.1.2, readC x.1.1 x.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem tagged_groupedC (readC : Tag → C → C) (T : Tensor K U B C) (b : B) :
    (fun x : (Tag × U) × C => tagged readC T x.1 b x.2) =
      groupedCMap readC (fun x => T x.1 b x.2) := rfl

section Product

variable {J L H I : Type*} [Fintype J] {X : H → Type*} {Y : I → Type*}

/-- An elementary product summand, with its power coordinates kept at each site. -/
def wordProduct (T : L → Tensor K U (∀ h, X h) (∀ i, Y i)) (s : J → L) :
    Tensor K (J → U) (∀ h, J → X h) (∀ i, J → Y i) :=
  fun u b c => ∏ j, T (s j) (u j) (fun h => b h j) (fun i => c i j)

/-- A product word in nonzero summands is nonzero. The nonzero coordinate of each
factor may be chosen independently. -/
theorem wordProduct_ne_zero [Nontrivial K] [NoZeroDivisors K]
    (T : L → Tensor K U (∀ h, X h) (∀ i, Y i)) (hT : ∀ l, T l ≠ 0) (s : J → L) :
    wordProduct T s ≠ 0 := by
  classical
  have witness (j : J) : ∃ u b c, T (s j) u b c ≠ 0 := by
    by_contra! hn
    exact hT (s j) (funext fun u => funext fun b => funext fun c => hn u b c)
  choose u b c hn using witness
  intro hz
  have hzero := congrFun (congrFun (congrFun hz u) (fun h j => b j h)) (fun i j => c j i)
  exact (Finset.prod_ne_zero_iff.mpr (fun j _ => hn j)) hzero

omit [Fintype J] in
/-- The tag remembers each permutation block, so a tagged nonzero product remains
nonzero even in positive characteristic. -/
theorem tagged_permutations_ne_zero [Nonempty Tag]
    (perm : Tag → Equiv.Perm J) (T : Tensor K U B (∀ i, J → Y i)) (hT : T ≠ 0) :
    tagged (fun t d i => d i ∘ perm t) T ≠ 0 := by
  classical
  obtain ⟨t⟩ := ‹Nonempty Tag›
  intro hzero
  apply hT
  funext u b c
  have h := congrFun (congrFun (congrFun hzero (t, u)) b) (fun i => c i ∘ (perm t).symm)
  simpa [tagged, Function.comp_assoc] using h

/-- The expansion of a tensor power into its product summands, in the original
coordinate spaces. -/
theorem power_sum_eq_sum_wordProduct [Fintype L] [DecidableEq J]
    (T : L → Tensor K U (∀ h, X h) (∀ i, Y i))
    (u : J → U) (b : ∀ h, J → X h) (c : ∀ i, J → Y i) :
    (∏ j, ∑ l, T l (u j) (fun h => b h j) (fun i => c i j)) =
      ∑ s : J → L, wordProduct T s u b c := Fintype.prod_sum _

/-- Expanding an ordinary-sum representation of the shared target gives its tagged
power as the sum of the tagged products bounded by the two upper restrictions.
Pairs of power coordinates and powers of pairs are identified by evaluation. -/
theorem tagged_sharedPower_eq_sum_wordProduct [Fintype L] [DecidableEq J]
    {R UB UC : Type*} (perm : Tag → Equiv.Perm J)
    (P : UB → (∀ h, X h) → K) (Q : UC → (∀ i, Y i) → K)
    (T : L → Tensor K (R × UB × UC) (∀ h, R × X h) (∀ i, R × Y i))
    (hsum : ∀ w u v (b : ∀ h, R × X h) (c : ∀ i, R × Y i),
      PermutationStretch.diagonalCoeff w (fun h => (b h).1) *
        PermutationStretch.diagonalCoeff w (fun i => (c i).1) *
        P u (fun h => (b h).2) * Q v (fun i => (c i).2) = ∑ l, T l (w, u, v) b c)
    (a : Tag × (J → R) × (J → UB) × (J → UC))
    (b : ∀ h, (J → R) × (J → X h)) (c : ∀ i, (J → R) × (J → Y i)) :
    PermutationStretch.tagged perm P Q a b c =
      ∑ s : J → L, tagged (fun t d i => d i ∘ perm t) (wordProduct T s)
        (a.1, fun j => (a.2.1 j, a.2.2.1 j, a.2.2.2 j))
        (fun h j => ((b h).1 j, (b h).2 j)) (fun i j => ((c i).1 j, (c i).2 j)) := by
  rcases a with ⟨tag, w, u, v⟩
  simp only [PermutationStretch.tagged, PermutationStretch.sharedPower_eq_prod, tagged,
    wordProduct, Function.comp_apply]
  let f (j : J) (l : L) := T l (w j, u j, v j) (fun h => ((b h).1 j, (b h).2 j))
    (fun i => ((c i).1 (perm tag j), (c i).2 (perm tag j)))
  refine Eq.trans ?_ (Fintype.prod_sum f)
  apply Finset.prod_congr rfl
  intro j _
  exact hsum _ _ _ (fun h => ((b h).1 j, (b h).2 j))
    (fun i => ((c i).1 (perm tag j), (c i).2 (perm tag j)))

/-- Moving a permutation from `C` to the other two blocks reorders the sequence. -/
theorem wordProduct_permuteC (T : L → Tensor K U (∀ h, X h) (∀ i, Y i)) (s : J → L)
    (π : Equiv.Perm J) (u : J → U) (b : ∀ h, J → X h) (c : ∀ i, J → Y i) :
    wordProduct T s u b (fun i => c i ∘ π) =
      wordProduct T (s ∘ π.symm) (u ∘ π.symm) (fun h => b h ∘ π.symm) c := by
  simpa [wordProduct, Function.comp_def] using
    Equiv.prod_comp π (fun j => T (s (π.symm j)) (u (π.symm j))
      (fun h => b h (π.symm j)) (fun i => c i j))

/-- Simultaneously reordering the factors of a product acts by coordinate
permutations separately at every site, so cannot increase its price. -/
theorem wordProduct_reorder_restriction [DecidableEq J] [Fintype H] [Fintype I] [Fintype U]
    [∀ h, Fintype (X h)] [∀ i, Fintype (Y i)]
    (T : L → Tensor K U (∀ h, X h) (∀ i, Y i)) (s : J → L) (π : Equiv.Perm J) :
    SiteRestriction (wordProduct T (s ∘ π.symm)) (wordProduct T s) := by
  classical
  let a (u : J → U) := u ∘ π
  let l (h : H) (b : J → X h) := b ∘ π
  let r (i : I) (c : J → Y i) := c ∘ π
  have heq : wordProduct T (s ∘ π.symm) =
      Tensor.pullback a (fun b h => l h (b h)) (fun c i => r i (c i)) (wordProduct T s) := by
    funext u b c
    symm
    simpa only [Tensor.pullback, a, l, r, wordProduct, Function.comp_apply,
      Equiv.symm_apply_apply] using
      Equiv.prod_comp π (fun j => T (s (π.symm j)) (u j) (fun h => b h j) (fun i => c i j))
  rw [heq]
  exact siteRestriction_pullback a l r _

/-- The single map on the grouped site `u,B` supplying all tags in the fiber of
one reordered sequence. A coefficient at an output tag is read from precisely one
basis coordinate and is zero if the tag belongs to another fiber. -/
def groupedBMap (perm : Tag → Equiv.Perm J) (s q : J → L) :
    (((J → U) × (∀ h, J → X h)) → K) →ₗ[K] (((Tag × (J → U)) × (∀ h, J → X h)) → K) := by
  classical
  exact
    { toFun := fun v x =>
        if s ∘ (perm x.1.1).symm = q then
          v (x.1.2 ∘ (perm x.1.1).symm, fun h => x.2 h ∘ (perm x.1.1).symm)
        else 0
      map_add' := by
        intro f g
        funext x
        split <;> simp_all
      map_smul' := by
        intro a f
        funext x
        split <;> simp_all }

/-- The tagged product is an ordinary sum of grouped-site restrictions, one for each
sequence `q`. The number of possible summands is `|L| ^ |J|`. -/
theorem tagged_wordProduct_eq_groupedB_sum [Fintype L] [DecidableEq J]
    (T : L → Tensor K U (∀ h, X h) (∀ i, Y i)) (s : J → L) (perm : Tag → Equiv.Perm J)
    (x : Tag × (J → U)) (b : ∀ h, J → X h) (c : ∀ i, J → Y i) :
    tagged (fun t d i => d i ∘ perm t) (wordProduct T s) x b c =
      ∑ q : J → L, groupedBMap perm s q
        (fun v => wordProduct T q v.1 v.2 c) (x, b) := by
  classical
  simp [tagged, groupedBMap, wordProduct_permuteC T s (perm x.1) x.2 b c]

end Product
end
end PermutationControl

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteRestrictionBridge
section
/-!
# Restriction at the common site and the two private site families

A tensor with a distinguished site and two private site families is a tensor on
their disjoint union. This identifies the two matrix descriptions of tensor restriction.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open scoped BigOperators Classical
open MatrixMultiplication.Foundation

section

universe u v

/-- The common site, followed by the two families of private sites. -/
abbrev BookSite (B C : Type*) := Unit ⊕ (B ⊕ C)

/-- The basis at each site, with no grouping of private sites. -/
def bookLeg {B C : Type*} (U : Type u) (X : B → Type u) (Y : C → Type u) :
    BookSite B C → Type u
  | .inl _ => U
  | .inr (.inl b) => X b
  | .inr (.inr c) => Y c

instance {B C : Type*} {U : Type u} {X : B → Type u} {Y : C → Type u}
    [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)] :
    ∀ i, Fintype (bookLeg U X Y i)
  | .inl _ => inferInstanceAs (Fintype U)
  | .inr (.inl b) => inferInstanceAs (Fintype (X b))
  | .inr (.inr c) => inferInstanceAs (Fintype (Y c))

variable {K B C : Type*}
variable {U : Type u} {X : B → Type u} {Y : C → Type u}
variable {U' : Type v} {X' : B → Type v} {Y' : C → Type v}

/-- Writing a site assignment as its common coordinate and its two families of
private coordinates. -/
def bookCoordinates : (∀ i, bookLeg U X Y i) ≃ U × (∀ b, X b) × (∀ c, Y c) where
  toFun x := (x (.inl ()), fun b => x (.inr (.inl b)), fun c => x (.inr (.inr c)))
  invFun x
    | .inl _ => x.1
    | .inr (.inl b) => x.2.1 b
    | .inr (.inr c) => x.2.2 c
  left_inv := by intro x; funext i; rcases i with _ | b | c <;> rfl
  right_inv := by rintro ⟨u, x, y⟩; rfl

/-- Interpret grouped coefficient arguments as a tensor on the full site set. -/
def bookTensor (T : Tensor K U (∀ b, X b) (∀ c, Y c)) (x : ∀ i, bookLeg U X Y i) : K :=
  T (bookCoordinates x).1 (bookCoordinates x).2.1 (bookCoordinates x).2.2

variable [CommSemiring K] [Fintype B] [Fintype C]
  [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]

local instance (priority := 4000) {A : Type*} : DecidableEq A := Classical.decEq A

private theorem bookRestriction_sum (M : ∀ i, bookLeg U' X' Y' i → bookLeg U X Y i → K)
    (T : Tensor K U (∀ b, X b) (∀ c, Y c)) (x : ∀ i, bookLeg U' X' Y' i) :
    (∑ a, bookTensor T a * ∏ i, M i (x i) (a i)) = Tensor.restrict (M (.inl ()))
      (fun y' y => ∏ b, M (.inr (.inl b)) (y' b) (y b))
      (fun z' z => ∏ c, M (.inr (.inr c)) (z' c) (z c)) T
      (bookCoordinates x).1 (bookCoordinates x).2.1 (bookCoordinates x).2.2 := by
  let e := bookCoordinates (U := U) (X := X) (Y := Y)
  rw [← Equiv.sum_comp e.symm]
  simp only [Fintype.sum_prod_type, Fintype.prod_sum_type, Fintype.prod_unique,
    Tensor.restrict, bookTensor, e, bookCoordinates, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  ac_rfl

/-- Separate site matrices are equivalent to the restriction preorder on arbitrary
site-indexed tensors, in either direction. -/
theorem siteRestriction_iff_isRestriction
    (T : Tensor K U' (∀ b, X' b) (∀ c, Y' c)) (S : Tensor K U (∀ b, X b) (∀ c, Y c)) :
    SiteRestriction T S ↔ Crossing.IsRestriction (bookTensor T) (bookTensor S) := by
  constructor
  · rintro ⟨A, L, R, rfl⟩
    let M : ∀ i, bookLeg U' X' Y' i → bookLeg U X Y i → K
      | .inl _ => A
      | .inr (.inl b) => L b
      | .inr (.inr c) => R c
    exact ⟨M, fun x => (bookRestriction_sum M S x).symm⟩
  · rintro ⟨M, hM⟩
    refine ⟨M (.inl ()), fun b => M (.inr (.inl b)), fun c => M (.inr (.inr c)), ?_⟩
    funext u x y
    let a := bookCoordinates.symm (u, x, y)
    exact (hM a).trans (bookRestriction_sum M S a)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.StretchPrice
section
/-! # Log prices on tensor coefficients at the sites of the stretch

An evaluation on restriction classes can be read on any finite set of local
coordinates. We record the monotonicity and finite ordinary-sum laws of this
coordinate evaluation for use in selecting one common summand.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation
open scoped Classical BigOperators

section

/-- The coordinate evaluation of a price on the sites `u`, `B`, `C`. The
ordinary-sum coefficient is the log price of a binary diagonal on these sites.
At the zero tensor the conventional extension of a nonnegative log price is zero. -/
structure SitePriceEval (K : Type*) [CommSemiring K] (B C : Type) [Fintype B] [Fintype C] where
  value : {U : Type} → {X : B → Type} → {Y : C → Type} → [Fintype U] →
    [∀ b, Fintype (X b)] → [∀ c, Fintype (Y c)] → Tensor K U (∀ b, X b) (∀ c, Y c) → ℝ
  mono : ∀ {U U' : Type} {X X' : B → Type} {Y Y' : C → Type}
    [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    [Fintype U'] [∀ b, Fintype (X' b)] [∀ c, Fintype (Y' c)]
    {T : Tensor K U (∀ b, X b) (∀ c, Y c)} {T' : Tensor K U' (∀ b, X' b) (∀ c, Y' c)},
    SiteRestriction T' T → value T' ≤ value T

/-- The ordinary-sum estimate on a fixed format; only the index set and the
coordinates vary. At an all-zero sum the extension by zero gives the same estimate. -/
def SitePriceEval.OrdinarySumBound {K : Type*} [CommSemiring K] {B C : Type} [Fintype B] [Fintype C]
    (p : SitePriceEval K B C) (D : ℝ) : Prop :=
  ∀ {L U : Type} {X : B → Type} {Y : C → Type}
    [Fintype L] [Nonempty L] [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (T : L → Tensor K U (∀ b, X b) (∀ c, Y c)), ∃ i,
      p.value (fun u x y => ∑ l, T l u x y) ≤ p.value (T i) + D * Real.logb 2 (Fintype.card L)

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.StretchPriceUpper
section
/-! # Upper price bounds for the same tagged product word

In the first collapsed placement the tag and every controlled permutation are
at a single site. In the second, one grouped linear map supplies an entire
fiber of tags, so the ordinary-sum cost is controlled by the number of words
rather than the number of permutations.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation
open scoped BigOperators Classical

section

open PermutationControl

variable {K : Type*} [CommSemiring K] {B C : Type} [Fintype B] [Fintype C]

/-- Monotonicity under a linear map on the single site obtained by grouping
`u` with all the sites of `C`. The other sites keep their original coordinates. -/
def SitePriceEval.MonoGroupedC (p : SitePriceEval K B C) : Prop :=
  ∀ {U V : Type} {X : B → Type} {Y Y' : C → Type}
    [Fintype U] [Fintype V] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)] [∀ c, Fintype (Y' c)]
    (T : Tensor K U (∀ i, X i) (∀ i, Y i))
    (A : ((U × (∀ i, Y i)) → K) →ₗ[K] ((V × (∀ i, Y' i)) → K)),
    p.value (fun v x y => A (fun t => T t.1 x t.2) (v, y)) ≤ p.value T

/-- Monotonicity under a linear map on the single site obtained by grouping
`u` with all the sites of `B`. -/
def SitePriceEval.MonoGroupedB (p : SitePriceEval K B C) : Prop :=
  ∀ {U V : Type} {X X' : B → Type} {Y : C → Type}
    [Fintype U] [Fintype V] [∀ b, Fintype (X b)] [∀ b, Fintype (X' b)] [∀ c, Fintype (Y c)]
    (T : Tensor K U (∀ i, X i) (∀ i, Y i))
    (A : ((U × (∀ i, X i)) → K) →ₗ[K] ((V × (∀ i, X' i)) → K)),
    p.value (fun v x y => A (fun t => T t.1 t.2 y) (v, x)) ≤ p.value T

/-- Product additivity and the price of the diagonal on `u,C` give this bound
for a product with a finite common label. -/
def SitePriceEval.DiagonalControlBound (p : SitePriceEval K B C) (E : ℝ) : Prop :=
  ∀ {Tag U : Type} {X : B → Type} {Y : C → Type}
    [Fintype Tag] [Nonempty Tag] [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (T : Tensor K U (∀ i, X i) (∀ i, Y i)),
    p.value (diagonalControl (Tag := Tag) T) ≤ p.value T + E * Real.logb 2 (Fintype.card Tag)

variable {U J L Tag : Type} {X : B → Type} {Y : C → Type}
  [Fintype U] [Fintype J] [DecidableEq J] [Fintype Tag] [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]

/-- Equation `doubling-control-a`. -/
theorem taggedWord_price_upper_a (a : SitePriceEval K B C) {E : ℝ}
    (hdiag : a.DiagonalControlBound E) [Nonempty Tag]
    (T : L → Tensor K U (∀ i, X i) (∀ i, Y i)) (s : J → L) (perm : Tag → Equiv.Perm J) :
    a.value (tagged (fun t y i => y i ∘ perm t) (wordProduct T s)) ≤
      a.value (wordProduct T s) + E * Real.logb 2 (Fintype.card Tag) := by
  exact (a.mono (tagged_siteRestriction_diagonal (wordProduct T s)
    (fun t _ y => y ∘ perm t))).trans (hdiag (Tag := Tag) _)

/-- Equation `doubling-control-bc`. The slice inequality is used only at the
tagged tensor. Reordered words with an empty fiber give the zero map, so the
same estimate also holds for those summands over arbitrary characteristic. -/
theorem taggedWord_price_upper_bc (a b c : SitePriceEval K B C) {E : ℝ}
    (hb : b.MonoGroupedC) (hc : c.MonoGroupedB) (hcSum : c.OrdinarySumBound E)
    [Fintype L] [Nonempty L] (T : L → Tensor K U (∀ i, X i) (∀ i, Y i)) (s : J → L)
    (perm : Tag → Equiv.Perm J)
    (hslice : let Z := tagged (fun t y i => y i ∘ perm t) (wordProduct T s)
      a.value Z ≤ b.value Z + c.value Z) :
    a.value (tagged (fun t y i => y i ∘ perm t) (wordProduct T s)) ≤
      b.value (wordProduct T s) + c.value (wordProduct T s) +
        E * (Fintype.card J : ℝ) * Real.logb 2 (Fintype.card L) := by
  classical
  let Z := tagged (fun t y i => y i ∘ perm t) (wordProduct T s)
  change a.value Z ≤ _ at hslice ⊢
  have hB : b.value Z ≤ b.value (wordProduct T s) :=
    hb (wordProduct T s) (groupedCMap (fun t y i => y i ∘ perm t))
  let G (q : J → L) (S : Tensor K (J → U) (∀ i, J → X i) (∀ i, J → Y i)) :
      Tensor K (Tag × (J → U)) (∀ i, J → X i) (∀ i, J → Y i) := fun u x y =>
    groupedBMap perm s q (fun v => S v.1 v.2 y) (u, x)
  let parts (q : J → L) := G q (wordProduct T q)
  have he : Z = fun u x y => ∑ q, parts q u x y :=
    funext fun u => funext fun x => funext fun y =>
      tagged_wordProduct_eq_groupedB_sum T s perm u x y
  obtain ⟨q, hq⟩ := hcSum parts
  rw [← he] at hq
  have hpart : c.value (parts q) ≤ c.value (wordProduct T s) := by
    by_cases hit : ∃ t, s ∘ (perm t).symm = q
    · obtain ⟨t, rfl⟩ := hit
      exact (hc _ (groupedBMap perm s _)).trans (c.mono (wordProduct_reorder_restriction T s _))
    · have hzero : parts q = G q (wordProduct T s) := by
        funext u x y
        have h : s ∘ (perm u.1).symm ≠ q := fun h => hit ⟨u.1, h⟩
        simp [parts, G, groupedBMap, h]
      rw [hzero]
      exact hc _ (groupedBMap perm s _)
  have hcard : Real.logb 2 (Fintype.card (J → L)) =
      (Fintype.card J : ℝ) * Real.logb 2 (Fintype.card L) := by
    simp [Real.logb_pow]
  rw [hcard] at hq
  calc
    a.value Z ≤ b.value Z + c.value Z := hslice
    _ ≤ b.value (wordProduct T s) +
        (c.value (wordProduct T s) + E * ((Fintype.card J : ℝ) * Real.logb 2 (Fintype.card L))) :=
      add_le_add hB (hq.trans (add_le_add_left hpart _))
    _ = _ := by ring

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.StretchProducts
section
/-! # Pricing the independent diagonals

The common target and the restriction produced by the permutation stretch factor
into private tensors and diagonals. All changes in the order of coordinates
take place separately at each original site.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open MatrixMultiplication.Foundation
open scoped Classical BigOperators

section

variable {K : Type*} [Field K] {B C : Type} [Fintype B] [Fintype C]

namespace SitePriceEval

/-- Sitewise tensor product in the common-site/two-family coordinates. -/
def splitProduct {U V : Type} {X X' : B → Type} {Y Y' : C → Type}
    (A : Tensor K U (∀ b, X b) (∀ c, Y c)) (S : Tensor K V (∀ b, X' b) (∀ c, Y' c)) :
    Tensor K (U × V) (∀ b, X b × X' b) (∀ c, Y c × Y' c) :=
  fun u x y => A u.1 (fun b => (x b).1) (fun c => (y c).1) *
    S u.2 (fun b => (x b).2) (fun c => (y c).2)

/-- Additivity of log price on binary products of nonzero tensors. -/
def BinaryProductAdditive (p : SitePriceEval K B C) : Prop :=
  ∀ {U V : Type} {X X' : B → Type} {Y Y' : C → Type} [Fintype U] [Fintype V]
    [∀ b, Fintype (X b)] [∀ b, Fintype (X' b)] [∀ c, Fintype (Y c)] [∀ c, Fintype (Y' c)]
    (A : Tensor K U (∀ b, X b) (∀ c, Y c)) (S : Tensor K V (∀ b, X' b) (∀ c, Y' c)),
    A ≠ 0 → S ≠ 0 → p.value (splitProduct A S) = p.value A + p.value S

/-- Finite product additivity in the power coordinates used for product words. -/
def WordProductAdditive (p : SitePriceEval K B C) : Prop :=
  ∀ {J L U : Type} {X : B → Type} {Y : C → Type} [Fintype J] [DecidableEq J] [Fintype U]
    [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (T : L → Tensor K U (∀ b, X b) (∀ c, Y c)), (∀ l, T l ≠ 0) → ∀ s : J → L,
    p.value (PermutationControl.wordProduct T s) = ∑ j, p.value (T (s j))

/-- A change of basis labels separately at every site preserves any monotone price. -/
theorem value_reindex (p : SitePriceEval K B C)
    {U V : Type} {X X' : B → Type} {Y Y' : C → Type} [Fintype U] [Fintype V]
    [∀ b, Fintype (X b)] [∀ b, Fintype (X' b)] [∀ c, Fintype (Y c)] [∀ c, Fintype (Y' c)]
    {A : Tensor K U (∀ b, X b) (∀ c, Y c)} {S : Tensor K V (∀ b, X' b) (∀ c, Y' c)}
    (e : U ≃ V) (l : ∀ b, X b ≃ X' b) (r : ∀ c, Y c ≃ Y' c)
    (h : ∀ u x y, A u x y = S (e u) (fun b => l b (x b)) (fun c => r c (y c))) :
    p.value A = p.value S := by
  apply le_antisymm
  · apply p.mono
    have ha : A = Tensor.pullback e (fun x b => l b (x b)) (fun y c => r c (y c)) S :=
      funext fun u => funext fun x => funext fun y => h u x y
    rw [ha]
    exact siteRestriction_pullback _ (fun b => l b) (fun c => r c) _
  · apply p.mono
    have hs : S = Tensor.pullback e.symm (fun x b => (l b).symm (x b))
        (fun y c => (r c).symm (y c)) A := by
      funext v x y
      simpa only [Tensor.pullback, Equiv.apply_symm_apply] using
        (h (e.symm v) (fun b => (l b).symm (x b)) (fun c => (r c).symm (y c))).symm
    rw [hs]
    exact siteRestriction_pullback _ (fun b => (l b).symm) (fun c => (r c).symm) _

end SitePriceEval

namespace PermutationStretch

variable {R W M UB UC : Type} {X : B → Type} {Y : C → Type}

/-- A private tensor supported on the common site and the sites in `B`. -/
def placeB (C : Type) (P : UB → (∀ b, X b) → K) : Tensor K UB (∀ b, X b) (C → Unit) :=
  fun u x _ => P u x

/-- A private tensor supported on the common site and the sites in `C`. -/
def placeC (B : Type) (Q : UC → (∀ c, Y c) → K) : Tensor K UC (B → Unit) (∀ c, Y c) :=
  fun u _ y => Q u y

/-- The product of the two private tensors, omitting one-dimensional slots. -/
def joinedPrivate (P : UB → (∀ b, X b) → K) (Q : UC → (∀ c, Y c) → K) :
    Tensor K (UB × UC) (∀ b, X b) (∀ c, Y c) :=
  fun u x y => P u.1 x * Q u.2 y

/-- Diagonal on `{u} ∪ B`, with one-dimensional slots on `C`. -/
def diagB (B C W : Type) := placeB (K := K) C (diagonalCoeff (W := W) (B := B))

/-- Diagonal on `{u} ∪ C`, with one-dimensional slots on `B`. -/
def diagC (B C W : Type) := placeC (K := K) B (diagonalCoeff (W := W) (B := C))

/-- Diagonal on the union of the two sides. -/
def diagAll (B C W : Type) : Tensor K W (B → W) (C → W) :=
  fun w x y => diagonalCoeff w x * diagonalCoeff w y

/-- The shared diagonal times the two original private tensors
(`doubling-target` in the manuscript). -/
def sharedTarget (P : UB → (∀ b, X b) → K) (Q : UC → (∀ c, Y c) → K) :
    Tensor K (R × UB × UC) (∀ b, R × X b) (∀ c, R × Y c) :=
  fun u x y =>
    diagonalCoeff u.1 (fun b => (x b).1) * diagonalCoeff u.1 (fun c => (y c).1) *
      P u.2.1 (fun b => (x b).2) * Q u.2.2 (fun c => (y c).2)

omit [Fintype B] [Fintype C] in
private theorem placeB_ne_zero {P : UB → (∀ b, X b) → K} (hP : P ≠ 0) :
    placeB C P ≠ 0 := by
  intro h
  exact hP (funext fun u => funext fun x => congrFun (congrFun (congrFun h u) x) (fun _ => ()))

omit [Fintype B] [Fintype C] in
private theorem placeC_ne_zero {Q : UC → (∀ c, Y c) → K} (hQ : Q ≠ 0) :
    placeC B Q ≠ 0 := by
  intro h
  exact hQ (funext fun u => funext fun y => congrFun (congrFun (congrFun h u) (fun _ => ())) y)

omit [Fintype B] [Fintype C] in
private theorem joinedPrivate_ne_zero {P : UB → (∀ b, X b) → K} {Q : UC → (∀ c, Y c) → K}
    (hP : P ≠ 0) (hQ : Q ≠ 0) : joinedPrivate P Q ≠ 0 := by
  contrapose hP
  obtain ⟨v, y, hv⟩ : ∃ v y, Q v y ≠ 0 := by
    by_contra! hn
    exact hQ (funext fun v => funext (hn v))
  funext u x
  exact (mul_eq_zero.mp (congrFun (congrFun (congrFun hP (u, v)) x) y)).resolve_right hv

omit [Fintype B] in
private theorem diagonalCoeff_ne_zero [Nonempty W] :
    diagonalCoeff (K := K) (B := B) (W := W) ≠ 0 := by
  intro h
  obtain ⟨w⟩ := ‹Nonempty W›
  simpa [diagonalCoeff] using congrFun (congrFun h w) (fun _ => w)

omit [Fintype B] [Fintype C] in
private theorem diagAll_ne_zero [Nonempty W] : diagAll (K := K) B C W ≠ 0 := by
  intro h
  obtain ⟨w⟩ := ‹Nonempty W›
  simpa [diagAll, diagonalCoeff] using congrFun (congrFun (congrFun h w) (fun _ => w)) (fun _ => w)

omit [Fintype B] [Fintype C] in
theorem diagC_ne_zero [Nonempty W] : diagC (K := K) B C W ≠ 0 :=
  placeC_ne_zero diagonalCoeff_ne_zero

omit [Fintype B] in
private theorem privatePower_ne_zero [Fintype M]
    {P : UB → (∀ b, X b) → K} (hP : P ≠ 0) :
    privatePower (M := M) P ≠ 0 := by
  obtain ⟨u, x, hx⟩ : ∃ u x, P u x ≠ 0 := by
    by_contra! hn
    exact hP (funext fun u => funext (hn u))
  intro hz
  have h := congrFun (congrFun hz (fun _ => u)) (fun b _ => x b)
  exact (Finset.prod_ne_zero_iff.mpr (fun j _ => hx)) h

omit [Fintype B] [Fintype C] in
theorem sharedTarget_ne_zero [Nonempty R]
    {P : UB → (∀ b, X b) → K} {Q : UC → (∀ c, Y c) → K} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    sharedTarget (R := R) P Q ≠ 0 := by
  obtain ⟨w⟩ := ‹Nonempty R›
  intro hz
  apply joinedPrivate_ne_zero hP hQ
  funext u x y
  simpa [sharedTarget, diagonalCoeff, joinedPrivate] using
    congrFun (congrFun (congrFun hz (w, u)) (fun b => (w, x b))) (fun c => (w, y c))

variable [Fintype UB] [Fintype UC] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]

/-- The price of a product of private tensors is the sum of their prices at their
respective placements. -/
theorem value_joinedPrivate (p : SitePriceEval K B C) (hmul : p.BinaryProductAdditive)
    (P : UB → (∀ b, X b) → K) (Q : UC → (∀ c, Y c) → K) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    p.value (joinedPrivate P Q) = p.value (placeB C P) + p.value (placeC B Q) := by
  rw [← hmul (placeB C P) (placeC B Q) (placeB_ne_zero hP) (placeC_ne_zero hQ)]
  apply p.value_reindex (Equiv.refl _) (fun b => (Equiv.prodUnique (X b) Unit).symm)
    (fun c => (Equiv.uniqueProd (Y c) Unit).symm)
  intros
  rfl

/-- Pricing the original shared diagonal times the two private tensors. -/
theorem value_sharedTarget [Fintype R] [Nonempty R] (p : SitePriceEval K B C)
    (hmul : p.BinaryProductAdditive) (P : UB → (∀ b, X b) → K)
    (Q : UC → (∀ c, Y c) → K) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    p.value (sharedTarget (R := R) P Q) =
      p.value (diagAll (K := K) B C R) + (p.value (placeB C P) + p.value (placeC B Q)) := by
  rw [← value_joinedPrivate p hmul P Q hP hQ,
    ← hmul _ _ diagAll_ne_zero (joinedPrivate_ne_zero hP hQ)]
  congr 1
  funext u x y
  simp only [sharedTarget, SitePriceEval.splitProduct, diagAll, joinedPrivate, mul_assoc]

/-- A power of the product of private tensors, in paired power coordinates at
the common site. -/
theorem value_privatePowers [Fintype M] [DecidableEq M] (p : SitePriceEval K B C)
    (hword : p.WordProductAdditive) (P : UB → (∀ b, X b) → K)
    (Q : UC → (∀ c, Y c) → K) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    p.value (joinedPrivate (privatePower (M := M) P) (privatePower (M := M) Q)) =
      Fintype.card M * p.value (joinedPrivate P Q) := by
  let A (_ : Unit) := joinedPrivate P Q
  let s (_ : M) := ()
  calc
    _ = p.value (PermutationControl.wordProduct A s) := by
      apply p.value_reindex (Equiv.arrowProdEquivProdArrow M (fun _ => UB) (fun _ => UC)).symm
        (fun _ => Equiv.refl _) (fun _ => Equiv.refl _)
      intro u x y
      simp only [joinedPrivate, privatePower, PermutationControl.wordProduct, A, s,
        Equiv.arrowProdEquivProdArrow_symm_apply, Equiv.refl_apply, Finset.prod_mul_distrib]
    _ = _ := by
      rw [hword A (fun _ => joinedPrivate_ne_zero hP hQ) s]
      simp [A]

/-- Regrouping power coordinates independently at each site identifies the
price of the shared power with the length times the one-copy price. -/
theorem value_sharedPower [Fintype M] [DecidableEq M] [Fintype R] [Nonempty R]
    (p : SitePriceEval K B C) (hword : p.WordProductAdditive)
    (P : UB → (∀ b, X b) → K) (Q : UC → (∀ c, Y c) → K) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    p.value (sharedPower (M := M) (R := R) P Q) =
      Fintype.card M * p.value (sharedTarget (R := R) P Q) := by
  let pair (A D : Type) := (Equiv.arrowProdEquivProdArrow M (fun _ => A) (fun _ => D)).symm
  let e := ((Equiv.refl (M → R)).prodCongr (pair UB UC)).trans (pair R (UB × UC))
  let T (_ : Unit) := sharedTarget (R := R) P Q
  let s (_ : M) := ()
  calc
    _ = p.value (PermutationControl.wordProduct T s) := by
      apply p.value_reindex e (fun b => pair R (X b)) (fun c => pair R (Y c))
      rintro ⟨w, u, v⟩ x y
      exact sharedPower_eq_prod P Q w u v x y
    _ = _ := by
      rw [hword T (fun _ => sharedTarget_ne_zero hP hQ) s]
      simp [T]

/-- Pricing the four-factor restriction in the first line of
`doubling-stretched`, over any field. -/
theorem value_independent [Fintype M] [DecidableEq M] [Fintype W] [Nonempty W]
    (p : SitePriceEval K B C) (hmul : p.BinaryProductAdditive) (hword : p.WordProductAdditive)
    (P : UB → (∀ b, X b) → K) (Q : UC → (∀ c, Y c) → K) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    p.value (independent (M := M) (W := W) P Q) =
      Fintype.card M * p.value (joinedPrivate P Q) +
        (p.value (diagB (K := K) B C W) + p.value (diagC (K := K) B C W)) := by
  let dB := diagonalCoeff (K := K) (W := W) (B := B)
  let dC := diagonalCoeff (K := K) (W := W) (B := C)
  let P' := privatePower (M := M) P
  let Q' := privatePower (M := M) Q
  calc
    _ = p.value (SitePriceEval.splitProduct (joinedPrivate dB dC) (joinedPrivate P' Q')) := by
      apply p.value_reindex (Equiv.prodAssoc _ _ _).symm
        (fun _ => Equiv.refl _) (fun _ => Equiv.refl _)
      intro u x y
      simp only [SitePriceEval.splitProduct, joinedPrivate, independent, P', Q', dB, dC,
        Equiv.prodAssoc_symm_apply, Equiv.refl_apply, mul_assoc]
    _ = _ := by
      rw [hmul _ _ (joinedPrivate_ne_zero diagonalCoeff_ne_zero diagonalCoeff_ne_zero)
        (joinedPrivate_ne_zero (privatePower_ne_zero hP) (privatePower_ne_zero hQ)),
        value_privatePowers p hword P Q hP hQ,
        value_joinedPrivate p hmul dB dC diagonalCoeff_ne_zero diagonalCoeff_ne_zero]
      exact add_comm _ _

/-- The independent-diagonal lower bound after removing the known price of
the shared diagonal from the one-copy target. -/
theorem value_independent_eq_sharedTarget_sub [Fintype M] [DecidableEq M] [Fintype W] [Nonempty W]
    [Fintype R] [Nonempty R] (p : SitePriceEval K B C)
    (hmul : p.BinaryProductAdditive) (hword : p.WordProductAdditive)
    (P : UB → (∀ b, X b) → K) (Q : UC → (∀ c, Y c) → K) (hP : P ≠ 0) (hQ : Q ≠ 0)
    {D E : ℝ} (hd : p.value (diagAll (K := K) B C R) = D * Real.logb 2 (Fintype.card R))
    (hdB : p.value (diagB (K := K) B C W) = D * Real.logb 2 (Fintype.card W))
    (hdC : p.value (diagC (K := K) B C W) = E * Real.logb 2 (Fintype.card W)) :
    p.value (independent (M := M) (W := W) P Q) =
      Fintype.card M * (p.value (sharedTarget (R := R) P Q) - D * Real.logb 2 (Fintype.card R)) +
        (D + E) * Real.logb 2 (Fintype.card W) := by
  rw [value_independent p hmul hword P Q hP hQ, value_sharedTarget p hmul P Q hP hQ,
    value_joinedPrivate p hmul P Q hP hQ, hd, hdB, hdC]
  ring

/-- The collapsed-placement target increment (`doubling-increment`). The two
placements agree with the surviving private price, and a tensor entirely
collapsed to the common site has price zero. -/
theorem sharedTarget_increment [Fintype R] [Nonempty R] (a b c : SitePriceEval K B C)
    (ha : a.BinaryProductAdditive) (hb : b.BinaryProductAdditive) (hc : c.BinaryProductAdditive)
    (P : UB → (∀ i, X i) → K) (Q : UC → (∀ i, Y i) → K) (hP : P ≠ 0) (hQ : Q ≠ 0)
    {D E : ℝ} (had : a.value (diagAll (K := K) B C R) = D * Real.logb 2 (Fintype.card R))
    (hbd : b.value (diagAll (K := K) B C R) = D * Real.logb 2 (Fintype.card R))
    (hcd : c.value (diagAll (K := K) B C R) = E * Real.logb 2 (Fintype.card R))
    (hbP : b.value (placeB C P) = a.value (placeB C P)) (hbQ : b.value (placeC B Q) = 0)
    (hcP : c.value (placeB C P) = 0) (hcQ : c.value (placeC B Q) = a.value (placeC B Q)) :
    b.value (sharedTarget (R := R) P Q) + c.value (sharedTarget (R := R) P Q) =
      a.value (sharedTarget (R := R) P Q) + E * Real.logb 2 (Fintype.card R) := by
  rw [value_sharedTarget a ha P Q hP hQ, value_sharedTarget b hb P Q hP hQ,
    value_sharedTarget c hc P Q hP hQ, had, hbd, hcd, hbP, hbQ, hcP, hcQ]
  ring

end PermutationStretch
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SitePriceEval.StretchWordPrice
section
/-! # Additivity of price on product words -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation
open scoped Classical BigOperators

namespace SitePriceEval
open PermutationControl

variable {K : Type*} [Field K] {B C : Type} [Fintype B] [Fintype C]
  (p : SitePriceEval K B C) (hmul : p.BinaryProductAdditive)

include hmul

private theorem value_finWordProduct {U L : Type} {X : B → Type} {Y : C → Type}
    [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (T : L → Tensor K U (∀ b, X b) (∀ c, Y c)) (hT : ∀ l, T l ≠ 0)
    (n : ℕ) (s : Fin n → L) :
    p.value (wordProduct T s) = ∑ j, p.value (T (s j)) := by
  induction n with
  | zero =>
    let W := wordProduct T s
    let e (V : Type) : (Fin 0 → V) ≃ (Fin 0 → V) × (Fin 0 → V) :=
      (Equiv.prodUnique _ _).symm
    have hW := wordProduct_ne_zero T hT s
    have hself : p.value W = p.value (splitProduct W W) := by
      apply p.value_reindex (e U) (fun b => e (X b)) (fun c => e (Y c))
      intros
      simp [splitProduct, W, wordProduct]
    rw [hmul W W hW hW] at hself
    simpa [W] using (show p.value W = 0 by linarith only [hself])
  | succ n ih =>
    let tail : Fin n → L := s ∘ Fin.succ
    let e (V : Type) := (Fin.consEquiv (fun _ : Fin (n + 1) => V)).symm
    have he : p.value (wordProduct T s) =
        p.value (splitProduct (T (s 0)) (wordProduct T tail)) := by
      apply p.value_reindex (e U) (fun b => e (X b)) (fun c => e (Y c))
      intro u x y
      exact Fin.prod_univ_succ (fun j => T (s j) (u j) (fun b => x b j) (fun c => y c j))
    rw [he, hmul _ _ (hT _) (wordProduct_ne_zero T hT _), ih, Fin.sum_univ_succ]
    rfl

/-- Binary product additivity implies the sum formula for any finite word, even
the empty word. Its coefficient tensor has one coordinate at every site and is
isomorphic to its square. -/
theorem wordProductAdditive_of_binaryProductAdditive : p.WordProductAdditive := by
  intro J L U X Y _ _ _ _ _ T hT s
  let e := Fintype.equivFin J
  let read (V : Type) := e.arrowCongr (Equiv.refl V)
  have he : p.value (wordProduct T s) = p.value (wordProduct T (s ∘ e.symm)) := by
    apply p.value_reindex (read U) (fun b => read (X b)) (fun c => read (Y c))
    intro u x y
    exact (Equiv.prod_comp e.symm (fun j => T (s j) (u j) (fun b => x b j) (fun c => y c j))).symm
  rw [he, value_finWordProduct p hmul T hT]
  exact Equiv.sum_comp e.symm (fun j => p.value (T (s j)))

end SitePriceEval

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.StretchDiagonalControl
section
/-! # Price of the diagonal used to control the tagged permutations -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation
open scoped Classical

section
open PermutationControl PermutationStretch

/-- Equation `doubling-control-a` only pays for the shared label on `{u} ∪ C`.
The other factor is exactly the underlying tensor, up to inserting unit slots. -/
theorem SitePriceEval.diagonalControlBound_of_product {K : Type*} [Field K]
    {B C : Type} [Fintype B] [Fintype C] (p : SitePriceEval K B C)
    (hmul : p.BinaryProductAdditive) {E : ℝ} (hE : 0 ≤ E)
    (hdiag : ∀ (W : Type) [Fintype W] [Nonempty W],
      p.value (diagC (K := K) B C W) = E * Real.logb 2 (Fintype.card W)) :
    p.DiagonalControlBound E := by
  intro Tag U X Y _ _ _ _ _ T
  by_cases hz : T = 0
  · have leT : p.value (diagonalControl (Tag := Tag) T) ≤ p.value T := by
      apply p.mono
      refine ⟨fun _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0, ?_⟩
      funext u x y
      simp [Tensor.restrict, diagonalControl, hz]
    have hcard : (1 : ℝ) ≤ Fintype.card Tag := by exact_mod_cast Fintype.card_pos (α := Tag)
    exact leT.trans (le_add_of_nonneg_right (mul_nonneg hE (Real.logb_nonneg (by norm_num) hcard)))
  · let D := diagC (K := K) B C Tag
    have hre : p.value (diagonalControl (Tag := Tag) T) = p.value (SitePriceEval.splitProduct D T) := by
      apply p.value_reindex (Equiv.refl _) (fun b => (Equiv.uniqueProd (X b) Unit).symm)
        (fun _ => Equiv.refl _)
      intro u x y
      simp [D, SitePriceEval.splitProduct, diagonalControl, diagC, placeC, diagonalCoeff, ite_mul]
    rw [hre, hmul D T diagC_ne_zero hz, hdiag Tag, add_comm]

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.StretchSelection
section
/-! # Selecting a common product summand in the permutation stretch

The lower restriction and both upper restrictions are applied to the same tagged
ordinary sum. Choosing a term once, via the ordinary-sum bound for `a`, preserves
both upper estimates when its tag is removed.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped Classical BigOperators
open MatrixMultiplication.Foundation

section

open PermutationStretch PermutationControl

variable {K : Type*} [CommSemiring K] {B C : Type} [Fintype B] [Fintype C]
    {X : B → Type} {Y : C → Type} [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    {R UB UC J W L Tag : Type} [Fintype R] [Fintype UB] [Fintype UC]
    [Fintype J] [DecidableEq J] [Fintype W] [Fintype L] [Nonempty L] [Fintype Tag] [Nonempty Tag]

omit [Nonempty L] [Nonempty Tag] in
/-- The source and target of the tagged-power expansion use sitewise permutations
of coordinates. The maps below make the expansion an ordinary sum in a single
format up to restriction. -/
theorem tagged_expansion_restriction (perm : Tag → Equiv.Perm J)
    (P : UB → (∀ h, X h) → K) (Q : UC → (∀ i, Y i) → K)
    (T : L → Tensor K (R × UB × UC) (∀ h, R × X h) (∀ i, R × Y i))
    (hsum : ∀ w u v (b : ∀ h, R × X h) (c : ∀ i, R × Y i),
      diagonalCoeff w (fun h => (b h).1) * diagonalCoeff w (fun i => (c i).1) *
        P u (fun h => (b h).2) * Q v (fun i => (c i).2) = ∑ l, T l (w, u, v) b c) :
    SiteRestriction (PermutationStretch.tagged (R := R) perm P Q) (fun u b c => ∑ s : J → L,
      PermutationControl.tagged (fun t d i => d i ∘ perm t) (wordProduct T s) u b c) := by
  let center (a : Tag × (J → R) × (J → UB) × (J → UC)) :=
    (a.1, fun j => (a.2.1 j, a.2.2.1 j, a.2.2.2 j))
  let left (h : B) (b : (J → R) × (J → X h)) := fun j => (b.1 j, b.2 j)
  let right (i : C) (c : (J → R) × (J → Y i)) := fun j => (c.1 j, c.2 j)
  let S := fun u b c => ∑ s : J → L,
    PermutationControl.tagged (fun t d i => d i ∘ perm t) (wordProduct T s) u b c
  have h : PermutationStretch.tagged (R := R) perm P Q =
      Tensor.pullback center (fun b h => left h (b h)) (fun c i => right i (c i)) S :=
    funext fun a => funext fun b => funext fun c => tagged_sharedPower_eq_sum_wordProduct perm P Q T hsum a b c
  change SiteRestriction _ S
  rw [h]
  exact siteRestriction_pullback center left right S

/-- For each power length, a word `s` witnesses all three price inequalities in
the proof of Lemma `stretch`. The input `hslice` is the bound from the two
collapsed slice placements. -/
theorem exists_stretch_word (a b c : SitePriceEval K B C) {D E : ℝ}
    (haSum : a.OrdinarySumBound D) (haDiag : a.DiagonalControlBound E)
    (hb : b.MonoGroupedC) (hc : c.MonoGroupedB) (hcSum : c.OrdinarySumBound E)
    (word : W ↪ (J → R)) (perm : Tag → Equiv.Perm J) (hcover : ∀ i j, ∃ t, word j ∘ perm t = word i)
    (P : UB → (∀ h, X h) → K) (Q : UC → (∀ i, Y i) → K)
    (T : L → Tensor K (R × UB × UC) (∀ h, R × X h) (∀ i, R × Y i))
    (hsum : ∀ w u v (x : ∀ h, R × X h) (y : ∀ i, R × Y i),
      diagonalCoeff w (fun h => (x h).1) * diagonalCoeff w (fun i => (y i).1) *
        P u (fun h => (x h).2) * Q v (fun i => (y i).2) = ∑ l, T l (w, u, v) x y)
    (hslice : ∀ s : J → L,
      let Z := PermutationControl.tagged (fun t d i => d i ∘ perm t) (wordProduct T s)
      a.value Z ≤ b.value Z + c.value Z) :
    ∃ (s : J → L) (z : ℝ),
      a.value (independent (W := W) (M := J) P Q) ≤ z + D * Fintype.card J * Real.logb 2 (Fintype.card L) ∧
      z ≤ a.value (wordProduct T s) + E * Real.logb 2 (Fintype.card Tag) ∧
      z ≤ b.value (wordProduct T s) + c.value (wordProduct T s) +
        E * Fintype.card J * Real.logb 2 (Fintype.card L) := by
  let Z (s : J → L) := PermutationControl.tagged (fun t d i => d i ∘ perm t) (wordProduct T s)
  have hlower := a.mono (independent_restriction word perm hcover P Q)
  have hexpand := a.mono (tagged_expansion_restriction perm P Q T hsum)
  obtain ⟨s, hs⟩ := haSum Z
  refine ⟨s, a.value (Z s), ?_, taggedWord_price_upper_a a haDiag T s perm,
    taggedWord_price_upper_bc a b c hb hc hcSum T s perm (hslice s)⟩
  exact (hlower.trans hexpand).trans (by simpa [Real.logb_pow, mul_assoc] using hs)

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PermutationStretch.StretchDiagonals
section
/-! # Diagonal price as a function of the label count

A label is copied to every occupied site. At the two families of private sites
we allow a family of label coordinates, with one coordinate on an occupied
site and none on an unoccupied site. This treats the full diagonal and both
private diagonals with the same product and restriction argument.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open MatrixMultiplication.Foundation
open scoped Classical BigOperators

namespace PermutationStretch

variable {K : Type*} [Field K] {B C : Type} [Fintype B] [Fintype C]

private def copies (B C H J W : Type) : Tensor K W (B → H → W) (C → J → W) :=
  fun w x y => if (∀ b h, x b h = w) ∧ (∀ c j, y c j = w) then 1 else 0

omit [Fintype B] [Fintype C] in
private theorem copies_ne_zero (B C H J W : Type) [Nonempty W] :
    copies (K := K) B C H J W ≠ 0 := by
  obtain ⟨w⟩ := ‹Nonempty W›
  intro he
  simpa [copies] using congrFun (congrFun (congrFun he w) (fun _ _ => w)) (fun _ _ => w)

variable (p : SitePriceEval K B C) (H J : Type) [Fintype H] [DecidableEq H]
  [Fintype J] [DecidableEq J]

private theorem value_copies_mono {V W : Type} [Fintype V] [Fintype W] (e : V ↪ W) :
    p.value (copies (K := K) B C H J V) ≤ p.value (copies (K := K) B C H J W) := by
  apply p.mono
  convert siteRestriction_pullback e (fun _ : B => fun (x : H → V) => e ∘ x)
    (fun _ : C => fun (y : J → V) => e ∘ y) (copies (K := K) B C H J W) using 1
  funext w x y
  simp [copies, Tensor.pullback]

private theorem value_copies_mul (hmul : p.BinaryProductAdditive) (V W : Type)
    [Fintype V] [Nonempty V] [Fintype W] [Nonempty W] :
    p.value (copies (K := K) B C H J (V × W)) =
      p.value (copies (K := K) B C H J V) + p.value (copies (K := K) B C H J W) := by
  rw [← hmul _ _ (copies_ne_zero B C H J V) (copies_ne_zero B C H J W)]
  apply p.value_reindex (Equiv.refl _) (fun _ => Equiv.arrowProdEquivProdArrow H _ _)
    (fun _ => Equiv.arrowProdEquivProdArrow J _ _)
  intro w x y
  have he : ((∀ b h, x b h = w) ∧ (∀ c j, y c j = w)) ↔
      (((∀ b h, (x b h).1 = w.1) ∧ (∀ c j, (y c j).1 = w.1)) ∧
       ((∀ b h, (x b h).2 = w.2) ∧ (∀ c j, (y c j).2 = w.2))) := by
    simp only [Prod.ext_iff, forall_and]
    tauto
  simp only [copies, he, SitePriceEval.splitProduct, Equiv.refl_apply,
    Equiv.arrowProdEquivProdArrow_apply]
  split_ifs <;> simp_all

private theorem value_copies_eq_logb (hmul : p.BinaryProductAdditive) (W : Type)
    [Fintype W] [Nonempty W] :
    p.value (copies (K := K) B C H J W) =
      p.value (copies (K := K) B C H J (Fin 2)) * Real.logb 2 (Fintype.card W) := by
  let f (n : ℕ) := p.value (copies (K := K) B C H J (Fin n))
  have hc {V Z : Type} [Fintype V] [Fintype Z] (e : V ≃ Z) :
      p.value (copies (K := K) B C H J V) = p.value (copies (K := K) B C H J Z) :=
    le_antisymm (value_copies_mono p H J e.toEmbedding) (value_copies_mono p H J e.symm.toEmbedding)
  have hm (i j : ℕ) (hi : 0 < i) (hj : 0 < j) : f (i*j) = f i + f j := by
    have : Nonempty (Fin i) := Fin.pos_iff_nonempty.mp hi
    have : Nonempty (Fin j) := Fin.pos_iff_nonempty.mp hj
    exact (hc (finProdFinEquiv (m := i) (n := j)).symm).trans (value_copies_mul p H J hmul _ _)
  have hone : f 1 = 0 := by have h := hm 1 1 (by decide) (by decide); norm_num at h; exact h
  exact (hc (Fintype.equivFin W)).trans (dimension_price_eq_logb (p := f)
    (fun _ _ _ hij => value_copies_mono p H J (Fin.castLEEmb hij)) hone hm Fintype.card_pos)

private theorem all_unit {P : Unit → Prop} : (∀ u, P u) ↔ P PUnit.unit :=
  ⟨fun h => h (), fun h u => by cases u; exact h⟩

private theorem value_copies_B (W : Type) [Fintype W] :
    p.value (copies (K := K) B C Unit Empty W) = p.value (diagB (K := K) B C W) := by
  apply p.value_reindex (Equiv.refl _) (fun _ => Equiv.funUnique Unit W)
    (fun _ => Equiv.ofUnique _ _)
  intro w x y
  simp [copies, diagB, placeB, diagonalCoeff, Equiv.funUnique, Equiv.piUnique, all_unit]
  split_ifs with h
  · exact (ite_eq_left h).symm
  · exact (ite_eq_right h).symm

private theorem value_copies_C (W : Type) [Fintype W] :
    p.value (copies (K := K) B C Empty Unit W) = p.value (diagC (K := K) B C W) := by
  apply p.value_reindex (Equiv.refl _) (fun _ => Equiv.ofUnique _ _)
    (fun _ => Equiv.funUnique Unit W)
  intro w x y
  simp [copies, diagC, placeC, diagonalCoeff, Equiv.funUnique, Equiv.piUnique, all_unit]
  split_ifs with h
  · exact (ite_eq_left h).symm
  · exact (ite_eq_right h).symm

private theorem value_copies_all (W : Type) [Fintype W] :
    p.value (copies (K := K) B C Unit Unit W) = p.value (diagAll (K := K) B C W) := by
  apply p.value_reindex (Equiv.refl _) (fun _ => Equiv.funUnique Unit W)
    (fun _ => Equiv.funUnique Unit W)
  intro w x y
  simp only [copies, diagAll, diagonalCoeff, Equiv.refl_apply]
  by_cases hx : ∀ b, x b PUnit.unit = w <;> by_cases hy : ∀ c, y c PUnit.unit = w <;>
    simp [Equiv.funUnique, Equiv.piUnique, all_unit, hx, hy]

/-- Every private diagonal on the left has logarithmic price determined by the
two-label diagonal on that side. -/
theorem value_diagB_eq_logb (hmul : p.BinaryProductAdditive) (W : Type) [Fintype W] [Nonempty W] :
    p.value (diagB (K := K) B C W) =
      p.value (diagB (K := K) B C (Fin 2)) * Real.logb 2 (Fintype.card W) := by
  simpa only [value_copies_B] using value_copies_eq_logb p Unit Empty hmul W

/-- The same price formula for a diagonal on the right. -/
theorem value_diagC_eq_logb (hmul : p.BinaryProductAdditive) (W : Type) [Fintype W] [Nonempty W] :
    p.value (diagC (K := K) B C W) =
      p.value (diagC (K := K) B C (Fin 2)) * Real.logb 2 (Fintype.card W) := by
  simpa only [value_copies_C] using value_copies_eq_logb p Empty Unit hmul W

/-- The full shared diagonal is priced by its binary value. -/
theorem value_diagAll_eq_logb (hmul : p.BinaryProductAdditive) (W : Type) [Fintype W] [Nonempty W] :
    p.value (diagAll (K := K) B C W) =
      p.value (diagAll (K := K) B C (Fin 2)) * Real.logb 2 (Fintype.card W) := by
  simpa only [value_copies_all] using value_copies_eq_logb p Unit Unit hmul W

/-- The binary diagonal price on the right is nonnegative, since the
one-label diagonal is its restriction and has zero log price. -/
theorem value_diagC_two_nonneg (hmul : p.BinaryProductAdditive) :
    0 ≤ p.value (diagC (K := K) B C (Fin 2)) := by
  have h1 : p.value (diagC (K := K) B C (Fin 1)) = 0 := by
    simpa only [Fintype.card_fin, Nat.cast_one, Real.logb_one, mul_zero] using
      value_diagC_eq_logb p hmul (Fin 1)
  rw [← h1, ← value_copies_C, ← value_copies_C]
  exact value_copies_mono p Empty Unit (Fin.castLEEmb (by decide))

end PermutationStretch

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.StretchCollapse
section
/-! # Diagonals and private vectors at a collapsed placement

At a grouped site a single linear map can multiply by the indicator of
agreement with its central label. Any nonzero private vector at that site
is mutually obtainable with the scalar unit.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open MatrixMultiplication.Foundation
open scoped Classical
section
open PermutationStretch

variable {K : Type*} [Field K] {B C : Type} [Fintype B] [Fintype C]

private def weightedRead {I J : Type} (read : J → I) (weight : J → K) :
    (I → K) →ₗ[K] (J → K) where
  toFun f := fun j => weight j * f (read j)
  map_add' := by intros; ext; simp [mul_add]
  map_smul' := by intros; ext; simp [mul_left_comm]

/-- On nonzero scalar units product additivity forces the price to vanish. -/
theorem SitePriceEval.value_unit_eq_zero (p : SitePriceEval K B C) (hmul : p.BinaryProductAdditive) :
    p.value (fun (_ : Unit) (_ : B → Unit) (_ : C → Unit) => (1 : K)) = 0 := by
  let T : Tensor K Unit (B → Unit) (C → Unit) := fun _ _ _ => 1
  have hn : T ≠ 0 := by
    intro hz
    exact one_ne_zero (congrFun (congrFun (congrFun hz ()) (fun _ => ())) (fun _ => ()))
  have h : p.value T = p.value (SitePriceEval.splitProduct T T) := by
    apply p.value_reindex (Equiv.prodPUnit Unit).symm (fun _ => (Equiv.prodPUnit Unit).symm)
      (fun _ => (Equiv.prodPUnit Unit).symm)
    intros
    simp [T, SitePriceEval.splitProduct]
  rw [hmul T T hn hn] at h
  change p.value T = 0
  linarith

/-- In a placement grouping the common site with `C`, the full diagonal
has the price of the `B` diagonal. -/
theorem SitePriceEval.MonoGroupedC.value_diagAll_eq_diagB {p : SitePriceEval K B C}
    (hg : p.MonoGroupedC) (W : Type) [Fintype W] :
    p.value (diagAll (K := K) B C W) = p.value (diagB (K := K) B C W) := by
  apply le_antisymm
  · let A := weightedRead (fun (z : W × (C → W)) => (z.1, (fun _ : C => ())))
        (fun z => diagonalCoeff (K := K) z.1 z.2)
    convert hg (diagB (K := K) B C W) A using 2
    funext v x y
    simp [A, weightedRead, diagAll, diagB, placeB, mul_comm]
  · let A := LinearMap.funLeft K K (fun (z : W × (C → Unit)) => (z.1, (fun _ : C => z.1)))
    convert hg (diagAll (K := K) B C W) A using 2
    funext v x y
    simp [A, diagAll, diagB, placeB, diagonalCoeff]

/-- In a placement grouping the common site with `B`, the full diagonal
has the price of the `C` diagonal. -/
theorem SitePriceEval.MonoGroupedB.value_diagAll_eq_diagC {p : SitePriceEval K B C}
    (hg : p.MonoGroupedB) (W : Type) [Fintype W] :
    p.value (diagAll (K := K) B C W) = p.value (diagC (K := K) B C W) := by
  apply le_antisymm
  · let A := weightedRead (fun (z : W × (B → W)) => (z.1, (fun _ : B => ())))
        (fun z => diagonalCoeff (K := K) z.1 z.2)
    convert hg (diagC (K := K) B C W) A using 2
    rfl
  · let A := LinearMap.funLeft K K (fun (z : W × (B → Unit)) => (z.1, (fun _ : B => z.1)))
    convert hg (diagAll (K := K) B C W) A using 2
    funext v x y
    simp [A, diagAll, diagC, placeC, diagonalCoeff]

/-- A nonzero tensor private to the grouped `C` side is a vector at that site. -/
theorem SitePriceEval.MonoGroupedC.value_placeC_eq_zero {p : SitePriceEval K B C}
    (hg : p.MonoGroupedC) (hmul : p.BinaryProductAdditive)
    {U : Type} {Y : C → Type} [Fintype U] [∀ i, Fintype (Y i)]
    (Q : U → (∀ i, Y i) → K) (hQ : Q ≠ 0) : p.value (placeC B Q) = 0 := by
  let T : Tensor K Unit (B → Unit) (C → Unit) := fun _ _ _ => 1
  rw [← p.value_unit_eq_zero hmul]
  change p.value (placeC B Q) = p.value T
  apply le_antisymm
  · let A := weightedRead (fun _ : U × (∀ c, Y c) => ((), (fun _ : C => ())))
        (fun z => Q z.1 z.2)
    convert hg T A using 2
    funext v x y
    simp [A, weightedRead, T, placeC]
  · obtain ⟨u, y, hy⟩ : ∃ u y, Q u y ≠ 0 := by
      by_contra! hh
      exact hQ (funext fun u => funext (hh u))
    let A := weightedRead (fun _ : Unit × (C → Unit) => (u, y)) (fun _ => (Q u y)⁻¹)
    convert hg (placeC B Q) A using 2
    funext v x y
    simp [A, weightedRead, T, placeC, hy]

/-- A nonzero tensor private to the grouped `B` side is a vector at that site. -/
theorem SitePriceEval.MonoGroupedB.value_placeB_eq_zero {p : SitePriceEval K B C}
    (hg : p.MonoGroupedB) (hmul : p.BinaryProductAdditive)
    {U : Type} {X : B → Type} [Fintype U] [∀ i, Fintype (X i)]
    (P : U → (∀ i, X i) → K) (hP : P ≠ 0) : p.value (placeB C P) = 0 := by
  let T : Tensor K Unit (B → Unit) (C → Unit) := fun _ _ _ => 1
  rw [← p.value_unit_eq_zero hmul]
  change p.value (placeB C P) = p.value T
  apply le_antisymm
  · let A := weightedRead (fun _ : U × (∀ b, X b) => ((), (fun _ : B => ())))
        (fun z => P z.1 z.2)
    convert hg T A using 2
    funext v x y
    simp [A, weightedRead, T, placeB]
  · obtain ⟨u, x, hx⟩ : ∃ u x, P u x ≠ 0 := by
      by_contra! hh
      exact hP (funext fun u => funext (hh u))
    let A := weightedRead (fun _ : Unit × (B → Unit) => (u, x)) (fun _ => (P u x)⁻¹)
    convert hg (placeB C P) A using 2
    funext v x y
    simp [A, weightedRead, T, placeB, hx]

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BookRaw
section
/-! # Book-site coordinates as a finite tensor format -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation
open scoped Classical

universe u v

variable {K B C : Type*}
  {U : Type u} {X : B → Type u} {Y : C → Type u}
  {U' : Type u} {X' : B → Type u} {Y' : C → Type u}
  [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
  [Fintype U'] [∀ b, Fintype (X' b)] [∀ c, Fintype (Y' c)]

/-- The finite tensor on the entire book site set, with its format recorded. -/
def bookRaw (T : Tensor K U (∀ b, X b) (∀ c, Y c)) : SiteTensor.Raw (BookSite B C) K :=
  ⟨bookLeg U X Y, inferInstance, bookTensor T⟩

/-- Passing to the raw format preserves the exact coefficient tensor's
nonvanishing. -/
theorem bookRaw_coeff_ne_zero_iff [Zero K] (T : Tensor K U (∀ b, X b) (∀ c, Y c)) :
    (bookRaw T).coeff ≠ 0 ↔ T ≠ 0 := by
  apply not_congr
  constructor
  · intro h
    funext u x y
    exact congrFun h (bookCoordinates.symm (u, x, y))
  · rintro rfl
    rfl

/-- Book-site restrictions are precisely restrictions in the full finite tensor format. -/
theorem bookRaw_restricts_iff [CommSemiring K] [Fintype B] [Fintype C]
    (T : Tensor K U' (∀ b, X' b) (∀ c, Y' c)) (S : Tensor K U (∀ b, X b) (∀ c, Y c)) :
    (bookRaw T).Restricts (bookRaw S) ↔ SiteRestriction T S :=
  (siteRestriction_iff_isRestriction T S).symm

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteFlattening
section
/-! # Matrix flattenings of finite-party coefficient tensors -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open scoped BigOperators Classical

namespace Crossing

variable {I : Type*} (s : I → Prop) [DecidablePred s]

/-- Separate the indices across the two sides of a cut. -/
abbrev cutEquiv (B : I → Type*) := Equiv.piEquivPiSubtypeProd s B

private theorem cut_symm_left {D : I → Type*} (u : ∀ i : {i // s i}, D i)
      (v : ∀ i : {i // ¬ s i}, D i) (i : {i // s i}) :
      (cutEquiv s D).symm (u,v) i = u i := by
    simp [cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply, i.property]
private theorem cut_symm_right {D : I → Type*} (u : ∀ i : {i // s i}, D i)
      (v : ∀ i : {i // ¬ s i}, D i) (i : {i // ¬ s i}) :
      (cutEquiv s D).symm (u,v) i = v i := by
    simp [cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply, i.property]

/-- Flattening places the indices from the first side of the cut in the rows
and those from the other side in the columns. -/
def cutMatrix {K : Type*} {B : I → Type*} (T : (∀ i, B i) → K) :
    Matrix (∀ i : {i // s i}, B i) (∀ i : {i // ¬ s i}, B i) K :=
  fun r c ↦ T ((cutEquiv s B).symm (r, c))

variable {K : Type*} [Field K] [Fintype I] {A B : I → Type*}
variable [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

omit [∀ i, Fintype (B i)] in
/-- Local linear maps multiply the flattened matrix on its left and right.
Both multipliers are products of the local entries on their respective sides. -/
theorem cutMatrix_factor_of_restriction (X : (∀ i, B i) → K) (Y : (∀ i, A i) → K)
    (h : IsRestriction X Y) :
    ∃ (P : Matrix (∀ i : {i // s i}, B i) (∀ i : {i // s i}, A i) K)
      (Q : Matrix (∀ i : {i // ¬ s i}, A i) (∀ i : {i // ¬ s i}, B i) K),
      cutMatrix s X = P * cutMatrix s Y * Q := by
  classical
  obtain ⟨M, hm⟩ := h
  let P : Matrix (∀ i : {i // s i}, B i) (∀ i : {i // s i}, A i) K :=
    fun r a ↦ ∏ i : {i // s i}, M i.val (r i) (a i)
  let Q : Matrix (∀ i : {i // ¬ s i}, A i) (∀ i : {i // ¬ s i}, B i) K :=
    fun a c ↦ ∏ i : {i // ¬ s i}, M i.val (c i) (a i)
  refine ⟨P, Q, ?_⟩
  ext r c
  rw [cutMatrix, hm, ← Equiv.sum_comp (cutEquiv s A).symm, Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Fintype.prod_subtype_mul_prod_subtype s]
  simp only [cut_symm_left, cut_symm_right, P, Q, cutMatrix]
  ring
/-- Matrix rank across any cut decreases under tensor restriction. -/
theorem cutMatrix_rank_le_of_restriction (X : (∀ i, B i) → K) (Y : (∀ i, A i) → K)
    (h : IsRestriction X Y) : (cutMatrix s X).rank ≤ (cutMatrix s Y).rank := by
  obtain ⟨P, Q, e⟩ := cutMatrix_factor_of_restriction s X Y h
  rw [e]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

end Crossing

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.TensorDiagonalCopies
section
/-! # Sums of restrictions of a fixed tensor -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor.Raw

universe v
variable {I K : Type*} [Fintype I] [CommSemiring K]

/-- A sum of local restrictions of a fixed tensor is a restriction of its product
with the common-label diagonal on the summand indices. -/
theorem restricts_diagonal_mul_of_coefficients {α : Type v} [Fintype α] {X Y : Raw.{v} I K}
    (h : ∃ M : ∀ (_ : α) i, X.Leg i → Y.Leg i → K, ∀ x,
      X.coeff x = ∑ a, ∑ y, Y.coeff y * ∏ i, M a i (x i) (y i)) :
    X.Restricts ((diagonal I K α).mul Y) := by
  classical
  obtain ⟨M, hM⟩ := h
  refine ⟨fun i x y => M y.1 i x y.2, fun x => ?_⟩
  rw [hM x]
  symm
  let e := Equiv.arrowProdEquivProdArrow I (fun _ => α) Y.Leg
  calc
    _ = ∑ p : (I → α) × (∀ i, Y.Leg i),
        (diagonal I K α).coeff p.1 * Y.coeff p.2 * ∏ i, M (p.1 i) i (x i) (p.2 i) :=
      Fintype.sum_equiv e _ _ fun _ => rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [diagonal, Finset.sum_mul, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_comm]
      conv_lhs => enter [2, y]; rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      exact Finset.sum_comm

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0058x2
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarPatchTree
section
/-!
# Ordered tensor trees from a patch triangulation

Each vertex table is assigned to its outgoing side. The leaf on that side
exposes a physical port when the table has a free index. A triangle joins
its two child messages by matching the three pairs of corner states.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace PlanarPatch

variable {K V : Type*} [CommSemiring K] {d : V → ℕ}

/-- A corner table with its incident state and at most one physical boundary leg. -/
inductive CornerTable (K : Type*) {V : Type*} (d : V → ℕ) (A : Type*)
  | scalar (table : A → K)
  | stub (v : V) (table : A → Fin (d v) → K)

namespace CornerTable

def label {A : Type*} (U : CornerTable K d A) : Option V :=
  match U with
  | .scalar _ => none
  | .stub v _ => some v

def value {A : Type*} (U : CornerTable K d A) (x : ∀ v, Fin (d v)) : A → K :=
  match U with
  | .scalar f => f
  | .stub v f => fun a ↦ f a (x v)

/-- A boundary side contributes its polygon edge check and the table of its
left endpoint. -/
def sideTree {A B : Type*} [Fintype A] [Fintype B]
    (U : CornerTable K d A) (e : A → B → K) :
    OrderedTensorTree K d (Fintype.card (A × B)) :=
  match U with
  | .scalar f => .scalar (fun k ↦ let p := statePair A B k; e p.1 p.2 * f p.1)
  | .stub v f => .stub v (fun k c ↦ let p := statePair A B k; e p.1 p.2 * f p.1 c)

@[simp] theorem sideTree_labels {A B : Type*} [Fintype A] [Fintype B]
    (U : CornerTable K d A) (e : A → B → K) :
    (U.sideTree e).labels = U.label.toList := by cases U <;> rfl

@[simp] theorem sideTree_eval {A B : Type*} [Fintype A] [Fintype B]
    (U : CornerTable K d A) (e : A → B → K) (x : ∀ v, Fin (d v)) (k) :
    (U.sideTree e).eval x k = e (statePair A B k).1 (statePair A B k).2 *
      U.value x (statePair A B k).1 := by
  cases U with
  | scalar => rfl
  | stub v f => simp [sideTree, OrderedTensorTree.eval, value, linEval, boundaryValue, mul_ite]

theorem sideTree_bounded {A B : Type*} [Fintype A] [Fintype B]
    (U : CornerTable K d A) (e : A → B → K) {m : ℕ} (hq : Fintype.card (A × B) ≤ m)
    (hd : ∀ v, U.label = some v → d v ≤ m) : (U.sideTree e).Bounded m := by
  cases U with
  | scalar => exact hq
  | stub v f => exact ⟨hq, hd v rfl⟩

end CornerTable

namespace Triangulation

variable {l h : ℕ}

/-- The ordered tensor tree computes the triangulation's two-endpoint message. -/
def orderedTree {l h : ℕ} (T : Triangulation l h) (S : ℕ → Type*) [∀ i, Fintype (S i)]
    (U : ∀ i, CornerTable K d (S i)) (E : ∀ i j, S i → S j → K) :
    OrderedTensorTree K d (Fintype.card (S l × S h)) :=
  match T with
  | .side i => (U i).sideTree (E i (i+1))
  | .split (lo := i) (mid := m) (hi := j) _ _ L R =>
    .branch (pairingTable (S m) (E i j)) (L.orderedTree S U E) (R.orderedTree S U E)

theorem orderedTree_eval (T : Triangulation l h) (S : ℕ → Type*) [∀ i, Fintype (S i)]
    (U : ∀ i, CornerTable K d (S i)) (E : ∀ i j, S i → S j → K)
    (x : ∀ v, Fin (d v)) (k : Fin (Fintype.card (S l × S h))) :
    (T.orderedTree S U E).eval x k = T.eval S (fun i ↦ (U i).value x) E
      (statePair (S l) (S h) k).1 (statePair (S l) (S h) k).2 := by
  induction T with
  | side i => exact (U i).sideTree_eval _ _ _
  | split hl hr L R il ir =>
    simp only [orderedTree, OrderedTensorTree.eval]
    rw [funext il, funext ir]
    exact triEval_pairingTable _ _ _ k

/-- The leaves retain the cyclic order, starting after the distinguished root stub. -/
theorem orderedTree_labels (T : Triangulation l h) (S : ℕ → Type*) [∀ i, Fintype (S i)]
    (U : ∀ i, CornerTable K d (S i)) (E : ∀ i j, S i → S j → K) :
    (T.orderedTree S U E).labels =
      (List.range' l (h-l)).filterMap (fun i ↦ (U i).label) := by
  induction T with
  | side i =>
    simp only [orderedTree, CornerTable.sideTree_labels, Nat.add_sub_cancel_left, List.range'_succ,
      List.range'_zero, List.filterMap_cons, List.filterMap_nil]
    cases (U i).label <;> rfl
  | @split i m j hl hr L R il ir =>
    rw [orderedTree, OrderedTensorTree.labels, il, ir, ← List.filterMap_append]
    have hlist := @List.range'_append i (m-i) (j-m) 1
    rw [one_mul, show i+(m-i)=m by omega, show m-i+(j-m)=j-i by omega] at hlist
    rw [hlist]

/-- Only polygon-side pairs and the existing stub dimensions occur as channel dimensions. -/
theorem orderedTree_bounded (T : Triangulation l h) (S : ℕ → Type*) [∀ i, Fintype (S i)]
    (U : ∀ i, CornerTable K d (S i)) (E : ∀ i j, S i → S j → K) {m : ℕ}
    (hp : ∀ a b, (a,b) ∈ T.edges → Fintype.card (S a × S b) ≤ m)
    (hd : ∀ i v, l ≤ i → i < h → (U i).label = some v → d v ≤ m) :
    (T.orderedTree S U E).Bounded m := by
  induction T with
  | side i => exact (U i).sideTree_bounded _ (hp _ _ (root_mem _)) (fun v ↦ hd i v le_rfl (by omega))
  | split hl hr L R il ir =>
    refine ⟨hp _ _ (root_mem _), il ?_ ?_, ir ?_ ?_⟩
    · exact fun a b he ↦ hp a b (split_hasEdge.mpr (Or.inr (Or.inl he)))
    · exact fun i v h₁ h₂ ↦ hd i v h₁ (h₂.trans hr)
    · exact fun a b he ↦ hp a b (split_hasEdge.mpr (Or.inr (Or.inr he)))
    · exact fun i v h₁ h₂ ↦ hd i v (hl.le.trans h₁) h₂

end Triangulation
end PlanarPatch

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarPatchTreeRoot
section
/-! # Closing and pruning a planar patch at its distinguished boundary stub

The root sums both endpoint states of the triangulation. Its boundary tensor
acts on the final state and exposes the distinguished stub as the free output.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PlanarPatch.Triangulation

open scoped BigOperators

variable {K V : Type*} [CommSemiring K] {d : V → ℕ} {lo hi q : ℕ}
    (T : Triangulation lo hi) (S : ℕ → Type*) [∀ i, Fintype (S i)]
    (U : ∀ i, CornerTable K d (S i)) (E : ∀ i j, S i → S j → K)
    (A : Fin q → S hi → K)

/-- Contract the endpoints of the root edge with the distinguished output. -/
def rootedTree : OrderedTensorTree K d q :=
  .unary (fun c k ↦ A c (statePair (S lo) (S hi) k).2) (T.orderedTree S U E)

/-- The root edge sums each pair of endpoint states once. -/
theorem rootedTree_eval (x : ∀ v, Fin (d v)) (c : Fin q) :
    (T.rootedTree S U E A).eval x c =
      ∑ p : S lo × S hi, A c p.2 * T.eval S (fun i ↦ (U i).value x) E p.1 p.2 := by
  unfold rootedTree OrderedTensorTree.eval linEval
  apply Fintype.sum_equiv (statePair (S lo) (S hi))
  intro k
  rw [orderedTree_eval]

/-- With at least two other boundary stubs, closing and pruning the root
preserves the partition sum and the boundary order. All surviving vertices
are trivalent, and their number is two fewer than the total stub count. -/
theorem pruned_rootedTree {B : ℕ} (hq : q ≤ B)
    (hp : ∀ i j, (i,j) ∈ T.edges → Fintype.card (S i × S j) ≤ B)
    (hd : ∀ i v, lo ≤ i → i < hi → (U i).label = some v → d v ≤ B)
    (hl : 2 ≤ ((List.range' lo (hi-lo)).filterMap (fun i ↦ (U i).label)).length) :
    ∃ t : TrivalentTree K d q, t.labels = (List.range' lo (hi-lo)).filterMap (fun i ↦ (U i).label) ∧
      t.Bounded B ∧ t.vertices + 2 = t.labels.length + 1 ∧
      ∀ x c, t.eval x c =
        ∑ p : S lo × S hi, A c p.2 * T.eval S (fun i ↦ (U i).value x) E p.1 p.2 := by
  have hb := T.orderedTree_bounded S U E hp hd
  have heq : (T.rootedTree S U E A).labels =
      (List.range' lo (hi-lo)).filterMap (fun i ↦ (U i).label) := T.orderedTree_labels S U E
  obtain ⟨t, ht, htb, htv, he⟩ := (T.rootedTree S U E A).trivalent_pruning ⟨hq, hb⟩ (by simpa only [heq] using hl)
  refine ⟨t, ht.trans heq, htb, ht.symm ▸ htv, fun x c ↦ ?_⟩
  exact (congrFun (he x) c).trans (T.rootedTree_eval S U E A x c)

/-- A triangulation message uses the corner tables on its half-open interval. -/
private theorem eval_congr_corners (T : Triangulation lo hi) (S : ℕ → Type*) [∀ i, Fintype (S i)]
    {U W : ∀ i, S i → K} (E : ∀ i j, S i → S j → K)
    (h : ∀ i, lo ≤ i → i < hi → U i = W i) : T.eval S U E = T.eval S W E := by
  induction T with
  | side i => simp [eval, h i le_rfl (by omega)]
  | @split a b c hab hbc L R il ir =>
    rw [eval, eval, il (fun i ha hb ↦ h i ha (hb.trans hbc)),
      ir (fun i hb hc ↦ h i (hab.le.trans hb) hc)]

/-- If the corner weights include the distinguished end table, the root
value is the state sum with each corner weight and each edge test once. -/
theorem rootedTree_eval_partition {n : ℕ} (T : Triangulation 0 n) (hn : 0 < n)
    (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    (U : ∀ i, CornerTable K d (S i)) (E : ∀ i j, S i → S j → K)
    (A : Fin q → S n → K) (x : ∀ v, Fin (d v)) (c : Fin q)
    (W : ∀ i, S i → K) (hW : ∀ i, i < n → (U i).value x = W i)
    (hA : A c = W n) :
    (T.rootedTree S U E A).eval x c =
      ∑ a : (i : Fin (n+1)) → S i.val, (∏ i : Fin (n+1), W i.val (a i)) *
        ∏ e ∈ T.edges, E e.1 e.2 (polygonState a e.1) (polygonState a e.2) := by
  rw [T.rootedTree_eval, T.eval_congr_corners S E (fun i _ hi ↦ hW i hi),
    hA, Fintype.sum_prod_type]
  exact T.eval_closed hn S W E

/-- A single bounded trivalent tree realizes the patch partition tensor
simultaneously for all assignments to the physical boundary indices. -/
theorem pruned_rootedTree_partition {n B : ℕ} (T : Triangulation 0 n) (hn : 0 < n)
    (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    (U : ∀ i, CornerTable K d (S i)) (E : ∀ i j, S i → S j → K)
    (A : Fin q → S n → K) (W : (∀ v, Fin (d v)) → Fin q → ∀ i, S i → K)
    (hW : ∀ x c i, i < n → (U i).value x = W x c i)
    (hA : ∀ x c, A c = W x c n)
    (hq : q ≤ B) (hp : ∀ i j, (i,j) ∈ T.edges → Fintype.card (S i × S j) ≤ B)
    (hd : ∀ i v, i < n → (U i).label = some v → d v ≤ B)
    (hl : 2 ≤ ((List.range' 0 n).filterMap (fun i ↦ (U i).label)).length) :
    ∃ t : TrivalentTree K d q, t.labels = (List.range' 0 n).filterMap (fun i ↦ (U i).label) ∧
      t.Bounded B ∧ t.vertices + 2 = t.labels.length + 1 ∧
      ∀ x c, t.eval x c =
        ∑ a : (i : Fin (n+1)) → S i.val, (∏ i : Fin (n+1), W x c i.val (a i)) *
          ∏ e ∈ T.edges, E e.1 e.2 (polygonState a e.1) (polygonState a e.2) := by
  obtain ⟨t, ht, hb, hv, he⟩ := T.pruned_rootedTree S U E A hq hp (fun i v _ ↦ hd i v)
    (by simpa only [Nat.sub_zero] using hl)
  refine ⟨t, by simpa only [Nat.sub_zero] using ht, hb, hv, fun x c ↦ ?_⟩
  rw [he, ← T.rootedTree_eval S U E A x c]
  exact T.rootedTree_eval_partition hn S U E A x c (W x c) (hW x c) (hA x c)

end PlanarPatch.Triangulation

end

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.LinearAlgebra.MatrixMultiplication.AuxiliarySeparation.Spectrum.StateObstruction
section
namespace OAI

/-!+# Finite obstructions to normalized additive states

The state equations are homogeneous integer inequalities, except for the
normalization at the unit. Their finite certificates are interpreted in the
additive group completion, preserving catalysts in the original semiring.
-/

noncomputable section

namespace MatrixMultiplication.AuxiliarySeparation

open Set

variable {S : Type*} [CommSemiring S] [Preorder S]

/-- The homogeneous inequalities defining a normalized additive state. Both
signs of the additive relation are included. -/
inductive StateConstraint (S : Type*) [Preorder S] where
  | lower (x : S)
  | upper (x : S)
  | addPos (x y : S)
  | addNeg (x y : S)
  | order (x y : S) (h : x ≤ y)
  | detector (x : S)

/-- Integer coefficient vector of a homogeneous state constraint. -/
def stateConstraintVector (R : S → ℕ) (d : S) (k : ℕ)
    (c : StateConstraint S) : S →₀ ℤ := by
  classical
  exact match c with
  | .lower x => Finsupp.single x 1
  | .upper x => Finsupp.single (1 : S) (R x : ℤ) - Finsupp.single x 1
  | .addPos x y => Finsupp.single (x + y) 1 - Finsupp.single x 1 - Finsupp.single y 1
  | .addNeg x y => -(Finsupp.single (x + y) 1 - Finsupp.single x 1 - Finsupp.single y 1)
  | .order x y _ => Finsupp.single y 1 - Finsupp.single x 1
  | .detector x => Finsupp.single (d * x) 1 - Finsupp.single x (k : ℤ)

/-- Evaluation of a finite integer coefficient vector on a real-valued function. -/
def statePairing (f : S → ℝ) : (S →₀ ℤ) →ₗ[ℤ] ℝ :=
  Finsupp.linearCombination ℤ f

omit [CommSemiring S] [Preorder S] in
theorem statePairing_apply (f : S → ℝ) (v : S →₀ ℤ) :
    statePairing f v = ∑ x ∈ v.support, (v x : ℝ) * f x := by
  simp [statePairing, Finsupp.linearCombination_apply, Finsupp.sum, zsmul_eq_mul]

omit [CommSemiring S] [Preorder S] in
@[simp] theorem statePairing_single (f : S → ℝ) (x : S) (n : ℤ) :
    statePairing f (Finsupp.single x n) = (n : ℝ) * f x := by
  simp [statePairing, zsmul_eq_mul]

omit [CommSemiring S] [Preorder S] in
theorem continuous_statePairing (v : S →₀ ℤ) :
    Continuous (fun f : S → ℝ ↦ statePairing f v) := by
  simp only [statePairing_apply]
  exact continuous_finsetSum _ fun x _ ↦ continuous_const.mul (continuous_apply x)

theorem normalizedStates_iff_stateConstraint (R : S → ℕ) (d : S) (k : ℕ)
    (f : S → ℝ) :
    f ∈ normalizedStates (fun x ↦ (R x : ℝ)) d k ↔
      f 1 = 1 ∧ ∀ c : StateConstraint S, 0 ≤ statePairing f (stateConstraintVector R d k c) := by
  classical
  constructor
  · intro hf
    refine ⟨hf.2.1, ?_⟩
    intro c
    cases c with
    | lower x => simpa [stateConstraintVector] using (hf.1 x).1
    | upper x =>
      simp only [stateConstraintVector, map_sub, statePairing_single, Int.cast_natCast,
        Int.cast_one, one_mul, hf.2.1, mul_one, sub_nonneg]
      exact (hf.1 x).2
    | addPos x y => simp [stateConstraintVector, hf.2.2.1]
    | addNeg x y => simp [stateConstraintVector, hf.2.2.1]
    | order x y h => simpa [stateConstraintVector, sub_nonneg] using hf.2.2.2.1 x y h
    | detector x => simpa [stateConstraintVector, sub_nonneg] using hf.2.2.2.2 x
  · rintro ⟨hn, hc⟩
    refine ⟨?_, hn, ?_, ?_, ?_⟩
    · intro x
      constructor
      · simpa [stateConstraintVector] using hc (.lower x)
      · simpa [stateConstraintVector, hn, sub_nonneg] using hc (.upper x)
    · intro x y
      have hp := hc (.addPos x y)
      have hm := hc (.addNeg x y)
      simp [stateConstraintVector] at hp hm
      linarith
    · intro x y hxy
      simpa [stateConstraintVector, sub_nonneg] using hc (.order x y hxy)
    · intro x
      simpa [stateConstraintVector, sub_nonneg] using hc (.detector x)

/-- The ordinary monotonicity difference in a state constraint. -/
def stateConstraintLower (c : StateConstraint S) : S :=
  match c with
  | .lower _ => 0
  | .upper x => x
  | .order x _ _ => x
  | _ => 0

def stateConstraintUpper (R : S → ℕ) (c : StateConstraint S) : S :=
  match c with
  | .lower x => x
  | .upper x => R x
  | .order _ y _ => y
  | _ => 0

/-- The multiplier of the distinguished detector difference. -/
def stateConstraintDetector (c : StateConstraint S) : S :=
  match c with
  | .detector x => x
  | _ => 0

theorem stateConstraintLower_le_upper (R : S → ℕ)
    (hzero : ∀ x : S, 0 ≤ x) (hbound : ∀ x : S, x ≤ (R x : S))
    (c : StateConstraint S) :
    stateConstraintLower c ≤ stateConstraintUpper R c := by
  cases c with
  | lower x => exact hzero x
  | upper x => exact hbound x
  | order _ _ h => exact h
  | addPos _ _ => exact le_rfl
  | addNeg _ _ => exact le_rfl
  | detector _ => exact le_rfl

/-- Interpreting a constraint in the group completion separates its ordinary
order difference from its detector difference. -/
theorem stateConstraintVector_completion (R : S → ℕ) (d : S) (k : ℕ)
    (c : StateConstraint S) :
    Finsupp.linearCombination ℤ (Algebra.GrothendieckAddGroup.of (M := S))
        (stateConstraintVector R d k c) =
      Algebra.GrothendieckAddGroup.of (stateConstraintUpper R c) -
        Algebra.GrothendieckAddGroup.of (stateConstraintLower c) +
      Algebra.GrothendieckAddGroup.of (d * stateConstraintDetector c) -
        k • Algebra.GrothendieckAddGroup.of (stateConstraintDetector c) := by
  classical
  have hcast (n : ℕ) : Algebra.GrothendieckAddGroup.of (n : S) =
      n • Algebra.GrothendieckAddGroup.of (1 : S) := by
    rw [← nsmul_one, map_nsmul]
  cases c <;>
    simp [stateConstraintVector, stateConstraintLower, stateConstraintUpper,
      stateConstraintDetector, hcast, Nat.cast_smul_eq_nsmul, map_add] <;> abel

/-- In the absence of a catalytic obstruction, no positive multiple of the
negative unit is a natural combination of state-constraint vectors. -/
theorem no_stateConstraint_certificate (R : S → ℕ) (d : S) (k : ℕ)
    (hzero : ∀ x : S, 0 ≤ x) (hbound : ∀ x : S, x ≤ (R x : S))
    (hadd : ∀ a b c e : S, a ≤ b → c ≤ e → a + c ≤ b + e)
    (hno : ∀ (D s : S) (m : ℕ), 0 < m →
      ¬D + (m : S) + d * s ≤ D + (k : S) * s)
    {I : Type*} [Fintype I] (cs : I → StateConstraint S) :
    ¬∃ m : ℕ, 0 < m ∧ ∃ n : I → ℕ,
      ∑ i, n i • stateConstraintVector R d k (cs i) =
        -(m : ℤ) • Finsupp.single (1 : S) (1 : ℤ) := by
  classical
  rintro ⟨m, hm, n, hn⟩
  have heq := congrArg
    (Finsupp.linearCombination ℤ (Algebra.GrothendieckAddGroup.of (M := S))) hn
  simp only [map_sum, map_nsmul, map_smul, Finsupp.linearCombination_single,
    one_smul, stateConstraintVector_completion] at heq
  obtain ⟨D, hD⟩ := exists_catalyst_of_completion_sum_eq hadd m k d n
    (fun i ↦ stateConstraintLower (cs i)) (fun i ↦ stateConstraintUpper R (cs i))
    (fun i ↦ stateConstraintDetector (cs i))
    (fun i ↦ stateConstraintLower_le_upper R hzero hbound (cs i)) heq.symm
  exact hno D _ m hm hD

/-- Every finite family of constraints supported on `H` has a normalized
solution that vanishes outside `H`, provided no positive catalyst exists. -/
theorem finite_stateConstraint_solution (R : S → ℕ) (d : S) (k : ℕ)
    (hzero : ∀ x : S, 0 ≤ x) (hbound : ∀ x : S, x ≤ (R x : S))
    (hadd : ∀ a b c e : S, a ≤ b → c ≤ e → a + c ≤ b + e)
    (hno : ∀ (D s : S) (m : ℕ), 0 < m →
      ¬D + (m : S) + d * s ≤ D + (k : S) * s)
    {I : Type*} [Fintype I] (cs : I → StateConstraint S) (H : Finset S) (hOne : (1 : S) ∈ H)
    (hH : ∀ i, (stateConstraintVector R d k (cs i)).support ⊆ H) :
    ∃ f : S → ℝ, f 1 = 1 ∧
      (∀ i, 0 ≤ statePairing f (stateConstraintVector R d k (cs i))) ∧
      ∀ x ∉ H, f x = 0 := by
  classical
  let A : I → H → ℤ := fun i j ↦ stateConstraintVector R d k (cs i) j
  let u : H → ℤ := fun j ↦ (Finsupp.single (1 : S) (1 : ℤ)) j
  have hcert : ¬∃ m : ℕ, 0 < m ∧ ∃ n : I → ℕ,
      ∀ j, ∑ i, (n i : ℤ) * A i j = -(m : ℤ) * u j := by
    rintro ⟨m, hm, n, hn⟩
    apply no_stateConstraint_certificate R d k hzero hbound hadd hno cs
    refine ⟨m, hm, n, ?_⟩
    ext x
    by_cases hx : x ∈ H
    · have heq := hn ⟨x, hx⟩
      by_cases hx1 : (1 : S) = x <;>
        simpa [A, u, Finsupp.coe_finsetSum, Finset.sum_apply,
          Finsupp.smul_apply, nsmul_eq_mul, zsmul_eq_mul, Finsupp.single_apply, hx1] using heq
    · have hz : ∀ i, stateConstraintVector R d k (cs i) x = 0 := by
        intro i
        apply Finsupp.notMem_support_iff.mp
        exact fun h ↦ hx (hH i h)
      simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
        hz, smul_zero, Finset.sum_const_zero]
      have hx1 : x ≠ 1 := by
        rintro rfl
        exact hx hOne
      simp [hx1]
  obtain ⟨L, hLu, hLA⟩ :=
    exists_normalized_nonneg_linear_of_no_nat_certificate A u hcert
  let f := finiteCoordinateState H L
  refine ⟨f, ?_, ?_, ?_⟩
  · have heq := linearCombination_finiteCoordinateState H L
      (Finsupp.single (1 : S) (1 : ℤ))
    simpa [f, u] using heq.trans hLu
  · intro i
    simpa only [statePairing, f, linearCombination_finiteCoordinateState, A] using hLA i
  · intro x hx
    exact finiteCoordinateState_eq_zero_of_not_mem H L hx

/-- A finite collection of state constraints can be solved while keeping all
coordinates in their rank intervals. -/
theorem bounded_finite_stateConstraint_solution (R : S → ℕ) (d : S) (k : ℕ)
    (hzero : ∀ x : S, 0 ≤ x) (hbound : ∀ x : S, x ≤ (R x : S))
    (hadd : ∀ a b c e : S, a ≤ b → c ≤ e → a + c ≤ b + e)
    (hno : ∀ (D s : S) (m : ℕ), 0 < m →
      ¬D + (m : S) + d * s ≤ D + (k : S) * s)
    (F : Finset (StateConstraint S)) :
    ∃ f : S → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ R x) ∧ f 1 = 1 ∧
      ∀ c ∈ F, 0 ≤ statePairing f (stateConstraintVector R d k c) := by
  classical
  let H : Finset S := insert 1 (F.biUnion fun c ↦ (stateConstraintVector R d k c).support)
  have hOne : (1 : S) ∈ H := Finset.mem_insert_self _ _
  let cs : F ⊕ (Bool × H) → StateConstraint S
    | .inl c => c
    | .inr (false, x) => .lower x
    | .inr (true, x) => .upper x
  have hH : ∀ i, (stateConstraintVector R d k (cs i)).support ⊆ H := by
    intro i a ha
    cases i with
    | inl c =>
      exact Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨c, c.property, ha⟩)
    | inr i =>
      rcases i with ⟨tag, x⟩
      by_contra hnot
      have ha1 : a ≠ 1 := by
        rintro rfl
        exact hnot hOne
      have hax : a ≠ (x : S) := by
        rintro rfl
        exact hnot x.property
      have ha0 := Finsupp.mem_support_iff.mp ha
      cases tag <;>
        simp [cs, stateConstraintVector, ha1, hax] at ha0
  obtain ⟨f, hf1, hfc, hfzero⟩ :=
    finite_stateConstraint_solution R d k hzero hbound hadd hno cs H hOne hH
  refine ⟨f, ?_, hf1, ?_⟩
  · intro x
    by_cases hx : x ∈ H
    · have hlo := hfc (.inr (false, ⟨x, hx⟩))
      have hhi := hfc (.inr (true, ⟨x, hx⟩))
      constructor
      · simpa [cs, stateConstraintVector] using hlo
      · simpa [cs, stateConstraintVector, hf1, sub_nonneg] using hhi
    · rw [hfzero x hx]
      exact ⟨le_rfl, Nat.cast_nonneg _⟩
  · intro c hc
    exact hfc (.inl ⟨c, hc⟩)

/-- Absence of positive scalar-gain catalysts guarantees the existence of a
normalized additive monotone state satisfying the detector inequality. -/
theorem normalizedStates_nonempty_of_no_catalyst (R : S → ℕ) (d : S) (k : ℕ)
    (hzero : ∀ x : S, 0 ≤ x) (hbound : ∀ x : S, x ≤ (R x : S))
    (hadd : ∀ a b c e : S, a ≤ b → c ≤ e → a + c ≤ b + e)
    (hno : ∀ (D s : S) (m : ℕ), 0 < m →
      ¬D + (m : S) + d * s ≤ D + (k : S) * s) :
    (normalizedStates (fun x ↦ (R x : ℝ)) d k).Nonempty := by
  let B : Set (S → ℝ) := {f | ∀ x, 0 ≤ f x ∧ f x ≤ R x}
  let K : Set (S → ℝ) := B ∩ {f | f 1 = 1}
  let t : StateConstraint S → Set (S → ℝ) :=
    fun c ↦ {f | 0 ≤ statePairing f (stateConstraintVector R d k c)}
  have hBcompact : IsCompact B :=
    isCompact_pi_infinite (fun x ↦ isCompact_Icc (a := (0 : ℝ)) (b := (R x : ℝ)))
  have hKcompact : IsCompact K :=
    hBcompact.inter_right (isClosed_eq (continuous_apply 1) continuous_const)
  have htclosed : ∀ c, IsClosed (t c) := fun c ↦
    isClosed_le continuous_const (continuous_statePairing (stateConstraintVector R d k c))
  have hfinite : ∀ F : Finset (StateConstraint S), (K ∩ ⋂ c ∈ F, t c).Nonempty := by
    intro F
    obtain ⟨f, hfb, hf1, hfc⟩ :=
      bounded_finite_stateConstraint_solution R d k hzero hbound hadd hno F
    refine ⟨f, ⟨hfb, hf1⟩, ?_⟩
    simp only [Set.mem_iInter]
    exact hfc
  obtain ⟨f, hfK, hft⟩ := hKcompact.inter_iInter_nonempty t htclosed hfinite
  refine ⟨f, (normalizedStates_iff_stateConstraint R d k f).mpr ?_⟩
  exact ⟨hfK.2, fun c ↦ Set.mem_iInter.mp hft c⟩

end MatrixMultiplication.AuxiliarySeparation

end

end OAI
end

-- MODULE OAI.LinearAlgebra.MatrixMultiplication.ComplexArithmetic.ProgramComposition
section
namespace OAI

/-! Complex arithmetic programs and asymptotic matrix multiplication costs. -/

noncomputable section

namespace MatrixMultiplication.Foundation.Arithmetic

namespace Gate

variable {Input Input' Register : Type*}

def mapInput (f : Input → Input') : Gate Input Register → Gate Input' Register
  | .constant z => .constant z
  | .input i => .input (f i)
  | .add i j => .add i j
  | .sub i j => .sub i j
  | .mul i j => .mul i j

@[simp] theorem eval_mapInput (f : Input → Input') (g : Gate Input Register)
    (inputs : Input' → ℂ) (registers : Register → ℂ) :
    (g.mapInput f).eval inputs registers = g.eval (inputs ∘ f) registers := by
  cases g <;> rfl

@[simp] theorem cost_mapInput (f : Input → Input') (g : Gate Input Register) :
    (g.mapInput f).cost = g.cost := by
  cases g <;> rfl

def mapSource (f : Input → Input' ⊕ ℂ) : Gate Input Register → Gate Input' Register
  | .constant z => .constant z
  | .input i => match f i with
    | .inl j => .input j
    | .inr z => .constant z
  | .add i j => .add i j
  | .sub i j => .sub i j
  | .mul i j => .mul i j

@[simp] theorem eval_mapSource (f : Input → Input' ⊕ ℂ) (g : Gate Input Register)
    (inputs : Input' → ℂ) (registers : Register → ℂ) :
    (g.mapSource f).eval inputs registers =
      g.eval (fun i => Sum.elim inputs id (f i)) registers := by
  cases g with
  | input i => cases h : f i <;> simp [mapSource, h, eval]
  | constant => rfl
  | add => rfl
  | sub => rfl
  | mul => rfl

@[simp] theorem cost_mapSource (f : Input → Input' ⊕ ℂ) (g : Gate Input Register) :
    (g.mapSource f).cost = g.cost := by
  cases g with
  | input i => cases h : f i <;> simp [mapSource, h, cost]
  | constant => rfl
  | add => rfl
  | sub => rfl
  | mul => rfl

end Gate

namespace Program

variable {Input Input' Mid : Type*}

def mapInput (f : Input → Input') : {r : ℕ} → Program Input r → Program Input' r
  | 0, .nil => .nil
  | _ + 1, .step p g => (p.mapInput f).step (g.mapInput f)

@[simp] theorem eval_mapInput (f : Input → Input') {r : ℕ} (p : Program Input r)
    (inputs : Input' → ℂ) :
    ∀ i : Fin r, (p.mapInput f).eval inputs i = p.eval (inputs ∘ f) i := by
  induction p with
  | nil => intro i; exact Fin.elim0 i
  | @step r p g ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [mapInput, eval_step_zero, Gate.eval_mapInput]
      rw [funext ih]
    · exact ih j

@[simp] theorem cost_mapInput (f : Input → Input') {r : ℕ} (p : Program Input r) :
    (p.mapInput f).cost = p.cost := by
  induction p with
  | nil => rfl
  | step p g ih => simp only [mapInput, cost_step, Gate.cost_mapInput, ih]

def mapSource (f : Input → Input' ⊕ ℂ) : {r : ℕ} → Program Input r → Program Input' r
  | 0, .nil => .nil
  | _ + 1, .step p g => (p.mapSource f).step (g.mapSource f)

@[simp] theorem eval_mapSource (f : Input → Input' ⊕ ℂ) {r : ℕ}
    (p : Program Input r) (inputs : Input' → ℂ) :
    ∀ i : Fin r, (p.mapSource f).eval inputs i =
      p.eval (fun j => Sum.elim inputs id (f j)) i := by
  induction p with
  | nil => intro i; exact Fin.elim0 i
  | @step r p g ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [mapSource, eval_step_zero, Gate.eval_mapSource]
      rw [funext ih]
    · exact ih j

@[simp] theorem cost_mapSource (f : Input → Input' ⊕ ℂ) {r : ℕ}
    (p : Program Input r) : (p.mapSource f).cost = p.cost := by
  induction p with
  | nil => rfl
  | step p g ih => simp only [mapSource, cost_step, Gate.cost_mapSource, ih]

structure Substituted {r s : ℕ} (p : Program Input r) (q : Program Mid s)
    (wires : Mid → Fin r) where
  registers : ℕ
  program : Program Input registers
  oldOutput : Fin r → Fin registers
  output : Fin s → Fin registers
  correctOld : ∀ inputs i, program.eval inputs (oldOutput i) = p.eval inputs i
  correct : ∀ inputs i, program.eval inputs (output i) =
    q.eval (fun j => p.eval inputs (wires j)) i
  cost_eq : program.cost = p.cost + q.cost

namespace Substituted

def step {r s : ℕ} {p : Program Input r} {q : Program Mid s}
    {wires : Mid → Fin r} (a : Substituted p q wires)
    (g : Gate Mid (Fin s)) (h : Gate Input (Fin a.registers))
    (heval : ∀ inputs, h.eval inputs (a.program.eval inputs) =
      g.eval (fun j => p.eval inputs (wires j))
        (q.eval (fun j => p.eval inputs (wires j))))
    (hcost : h.cost = g.cost) : Substituted p (q.step g) wires where
  registers := a.registers + 1
  program := a.program.step h
  oldOutput := fun i => (a.oldOutput i).succ
  output := Fin.cases 0 (fun i => (a.output i).succ)
  correctOld := by
    intro inputs i
    exact a.correctOld inputs i
  correct := by
    intro inputs i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact heval inputs
    · exact a.correct inputs j
  cost_eq := by
    simp only [cost_step, a.cost_eq, hcost, Nat.add_assoc]

end Substituted

def substitute {r : ℕ} (p : Program Input r) :
    {s : ℕ} → (q : Program Mid s) → (wires : Mid → Fin r) → Substituted p q wires
  | 0, .nil, wires =>
    { registers := r
      program := p
      oldOutput := id
      output := Fin.elim0
      correctOld := fun _ _ => rfl
      correct := fun _ i => Fin.elim0 i
      cost_eq := by simp only [cost, Nat.add_zero] }
  | _ + 1, .step q g, wires =>
    let a := substitute p q wires
    match g with
    | .input j =>
      { registers := a.registers
        program := a.program
        oldOutput := a.oldOutput
        output := Fin.cases (a.oldOutput (wires j)) a.output
        correctOld := a.correctOld
        correct := by
          intro inputs i
          refine Fin.cases ?_ (fun k => ?_) i
          · exact a.correctOld inputs (wires j)
          · exact a.correct inputs k
        cost_eq := by
          simpa only [cost_step, Gate.cost, Nat.add_zero] using a.cost_eq }
    | .constant z =>
      a.step (.constant z) (.constant z) (fun _ => rfl) rfl
    | .add i j =>
      a.step (.add i j) (.add (a.output i) (a.output j))
        (by intro inputs; simp only [Gate.eval, a.correct]) rfl
    | .sub i j =>
      a.step (.sub i j) (.sub (a.output i) (a.output j))
        (by intro inputs; simp only [Gate.eval, a.correct]) rfl
    | .mul i j =>
      a.step (.mul i j) (.mul (a.output i) (a.output j))
        (by intro inputs; simp only [Gate.eval, a.correct]) rfl

end Program

end MatrixMultiplication.Foundation.Arithmetic

end

end OAI
end

-- MODULE OAI.LinearAlgebra.MatrixMultiplication.Polynomial.ComplexExpressionFamily
section
namespace OAI

/-! Polynomial tensor restrictions and exact coefficient extraction. -/

noncomputable section

open scoped BigOperators

namespace MatrixMultiplication.Foundation.Arithmetic.Expression

variable {Input Output : Type*}

structure CompiledFamily [Fintype Output] (expressions : Output → Expression Input) where
  registers : ℕ
  program : Program Input registers
  output : Output → Fin registers
  correct : ∀ inputs i, program.eval inputs (output i) = (expressions i).eval inputs
  cost_eq : program.cost = ∑ i, (expressions i).cost

def compileFinFamily : (n : ℕ) → (expressions : Fin n → Expression Input) →
    CompiledFamily expressions
  | 0, _ =>
    { registers := 0
      program := Program.nil
      output := Fin.elim0
      correct := by
        intro inputs i
        exact Fin.elim0 i
      cost_eq := by simp [Program.cost] }
  | n + 1, expressions =>
    let p := compile (expressions 0)
    let q := compileFinFamily n (fun i => expressions i.succ)
    { registers := p.registers + q.registers
      program := p.program.append q.program
      output := Fin.cases (Program.oldIndex _ _ p.output)
        (fun i => Program.newIndex _ _ (q.output i))
      correct := by
        intro inputs i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact (Program.eval_append_old p.program q.program inputs p.output).trans
            (p.correct inputs)
        · exact (Program.eval_append_new p.program q.program inputs (q.output j)).trans
            (q.correct inputs j)
      cost_eq := by
        rw [Program.cost_append, p.cost_eq, q.cost_eq, Fin.sum_univ_succ] }

def compileFamily [Fintype Output] (expressions : Output → Expression Input) :
    CompiledFamily expressions :=
  let e := Fintype.equivFin Output
  let p := compileFinFamily (Fintype.card Output) (fun i => expressions (e.symm i))
  { registers := p.registers
    program := p.program
    output := fun i => p.output (e i)
    correct := by
      intro inputs i
      simpa only [Equiv.symm_apply_apply] using p.correct inputs (e i)
    cost_eq := by
      rw [p.cost_eq]
      exact e.symm.sum_comp (fun i => (expressions i).cost) }

end MatrixMultiplication.Foundation.Arithmetic.Expression

end

end OAI
end

-- MODULE OAI.LinearAlgebra.MatrixMultiplication.Tensor.ComplexTensorFlattening
section
namespace OAI

/-! Finite coefficient tensors and their algebraic transformations. -/

noncomputable section

open scoped BigOperators

namespace MatrixMultiplication.Foundation
namespace Tensor

variable {K X Y Z : Type*} [Field K]

theorem RankAtMost.card_le_of_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Tensor K X Y Z} {r : ℕ} (hT : RankAtMost T r)
    (x : ι → X) (y : ι → Y) (z : ι → Z)
    (hidentity : ∀ i j, T (x i) (y i) (z j) = if i = j then 1 else 0) :
    Fintype.card ι ≤ r := by
  rcases hT with ⟨a, b, c, heq⟩
  let L : Matrix ι (Fin r) K := fun i q => a q (x i) * b q (y i)
  let R : Matrix (Fin r) ι K := fun q j => c q (z j)
  have hmul : L * R = (1 : Matrix ι ι K) := by
    funext i j
    change (∑ q, (a q (x i) * b q (y i)) * c q (z j)) = if i = j then 1 else 0
    calc
      (∑ q, (a q (x i) * b q (y i)) * c q (z j)) = T (x i) (y i) (z j) :=
        (congrFun (congrFun (congrFun heq (x i)) (y i)) (z j)).symm
      _ = _ := hidentity i j
  have hle : (1 : Matrix ι ι K).rank ≤ r := by
    rw [← hmul]
    exact (Matrix.rank_mul_le_left L R).trans (by
      simpa only [Fintype.card_fin] using Matrix.rank_le_card_width L)
  simpa only [Matrix.rank_one] using hle

theorem directSum_matrixCoefficients_rank_lower
    {Label A B C : Type*} [Fintype Label] [Fintype A] [Fintype C]
    [DecidableEq Label] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    [Nonempty B] {r : ℕ}
    (h : RankAtMost (directSum (fun _ : Label => matrixCoefficients (K := K) A B C)) r) :
    Fintype.card Label * (Fintype.card C * Fintype.card A) ≤ r := by
  classical
  let b₀ : B := Classical.choice inferInstance
  have hminor : ∀ i j : Label × (C × A),
      directSum (fun _ : Label => matrixCoefficients (K := K) A B C)
        (i.1, (i.2.2, b₀)) (i.1, (b₀, i.2.1)) j = if i = j then 1 else 0 := by
    intro i j
    simp only [directSum, matrixCoefficients]
    split_ifs <;> simp_all [Prod.ext_iff]
  have hlower := h.card_le_of_identity
    (fun i : Label × (C × A) => (i.1, (i.2.2, b₀)))
    (fun i : Label × (C × A) => (i.1, (b₀, i.2.1)))
    (fun i : Label × (C × A) => i) hminor
  simpa only [Fintype.card_prod] using hlower

theorem directSum_square_rank_lower (k n r : ℕ) (hn : 0 < n)
    (h : RankAtMost (directSum (fun _ : Fin k =>
      matrixCoefficients (K := K) (Fin n) (Fin n) (Fin n))) r) :
    k * n ^ 2 ≤ r := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa only [Fintype.card_fin, pow_two] using directSum_matrixCoefficients_rank_lower h

end Tensor
end MatrixMultiplication.Foundation

end

end OAI
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.DiagonalProduct
section
/-! # Restriction and multiplication of common-label diagonals -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

open scoped BigOperators Classical

universe v
variable {I K : Type*} {α β : Type v} [Fintype I] [CommSemiring K]

namespace Raw

/-- A diagonal coefficient is one when all sites agree with the fixed site. -/
theorem diagonal_coeff_at (i₀ : I) [Fintype α] (x : I → α) :
    (diagonal I K α).coeff x = if ∀ i, x i = x i₀ then 1 else 0 := by
  classical
  simp only [diagonal]
  rw [Finset.sum_eq_single (x i₀)]
  · simp [funext_iff]
  · intro b _ hb
    apply ite_eq_right
    intro hx
    exact hb (congrFun hx i₀).symm
  · simp

/-- Tensor multiplication pairs the two independent common labels. -/
theorem diagonal_product_equivalent [Nonempty I] [Fintype α] [Fintype β] :
    ((diagonal I K α).mul (diagonal I K β)).Equivalent (diagonal I K (α × β)) := by
  classical
  let i₀ : I := Classical.choice inferInstance
  apply reindex_equivalent (X := (diagonal I K α).mul (diagonal I K β))
    (Y := diagonal I K (α × β)) (fun _ => Equiv.refl _)
  intro (x : I → α × β)
  change (diagonal I K α).coeff (fun i => (x i).1) *
    (diagonal I K β).coeff (fun i => (x i).2) = (diagonal I K (α × β)).coeff x
  simp only [diagonal_coeff_at i₀, Prod.ext_iff, forall_and,
    ← ite_and, ite_mul, one_mul, zero_mul]

end Raw
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.SiteSpectrum
section
/-!
# Finite-party diagonal bounds and simultaneous extension constraints

Each coordinate tensor is a restriction of the full diagonal indexed by its
coordinate positions. Conversely a nonzero coefficient supplies a restriction
to the scalar unit. The resulting bounds give compactness for spectral
evaluations, which lets the old tensor prices in a site extension be prescribed
simultaneously once every finite list can be matched.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical NNReal
noncomputable section

section

namespace Crossing

variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]
variable {B : I → Type*} [∀ i, Fintype (B i)]

/-- Expand a tensor in the local coordinate bases. A common diagonal label
selects the entire coordinate tuple. A distinguished site supplies its coefficient. -/
theorem restricts_from_coordinate_diagonal_equiv {L : Type*} [Fintype L]
    (e : L ≃ (∀ i, B i)) (T : (∀ i, B i) → K) :
    IsRestriction T (basisTensor (I := I) (fun (l : L) _ ↦ l)) := by
  classical
  let o : I := Classical.choice inferInstance
  let M (i : I) (b : B i) (a : ∀ i, B i) : K :=
    (if b = a i then 1 else 0) * (if i = o then T a else 1)
  apply (restriction_basisTensor_iff _ _).mpr
  refine ⟨fun i b l ↦ M i b (e l), fun b ↦ ?_⟩
  have hprod (a : ∀ i, B i) :
      (∏ i, M i (b i) a) = if b = a then T a else 0 := by
    simp only [M, Finset.prod_mul_distrib, Fintype.prod_boole, ← funext_iff]
    simp
  rw [e.sum_comp (fun a ↦ ∏ i, M i (b i) a)]
  simp [hprod]

/-- A single nonzero coefficient makes the scalar unit a local linear image. -/
theorem unit_restricts_of_nonzero {T : (∀ i, B i) → K} (h : T ≠ 0) :
    IsRestriction (fun _ : I → PUnit ↦ (1 : K)) T := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, T a ≠ 0 := by
    by_contra! hn
    exact h (funext hn)
  let o : I := Classical.choice inferInstance
  let M (i : I) (_ : PUnit) (b : B i) : K :=
    (if b = a i then 1 else 0) * (if i = o then (T a)⁻¹ else 1)
  refine ⟨M, fun _ ↦ ?_⟩
  have hprod (b : ∀ i, B i) :
      (∏ i, M i PUnit.unit (b i)) = if b = a then (T a)⁻¹ else 0 := by
    simp only [M, Finset.prod_mul_distrib, Fintype.prod_boole, ← funext_iff]
    simp
  simp [hprod, mul_ite, ha]

end Crossing

namespace SiteTensor.Raw

universe v

/-- A concrete diagonal of finite size supplies every coefficient array,
even if the coordinate spaces and the set of sites use different universes. -/
theorem restricts_diagonal (I : Type*) [Fintype I] [Nonempty I]
    {K : Type*} [Field K] (X : Raw.{v} I K) :
    X.Restricts (diagonal I K (ULift.{v} (Fin (Fintype.card (∀ i, X.Leg i))))) := by
  classical
  let e : ULift.{v} (Fin (Fintype.card (∀ i, X.Leg i))) ≃ (∀ i, X.Leg i) :=
    Equiv.ulift.trans (Fintype.equivFin _).symm
  have h := Crossing.restricts_from_coordinate_diagonal_equiv e X.coeff
  unfold Crossing.basisTensor at h
  convert! h using 1
  funext x
  simp only [diagonal]
  congr 1
  funext a
  split_ifs <;> simp_all

/-- Conversely the multiplicative unit is a restriction of every nonzero tensor. -/
theorem one_restricts_of_nonzero {I : Type*} [Fintype I] [Nonempty I]
    {K : Type*} [Field K] (X : Raw.{v} I K) (h : X.coeff ≠ 0) :
    (one I K).Restricts X :=
  Crossing.unit_restricts_of_nonzero h

end SiteTensor.Raw

/-- On the enlarged site set, finite compatibility gives agreement on all
old evaluations and retains any closed wire-distance constraint. This also
allows prescribed values on uncountably many old tensors. -/
theorem exists_matching_spectral_point {S A : Type*} [Semiring S]
    (restricts : S → S → Prop) (hrank : ∀ x, ∃ n : ℕ, restricts x n)
    (tensor : A → S) (target : A → ℝ≥0)
    (wire : Set (normalizedSpectrum restricts)) (hclosed : IsClosed wire)
    (hfinite : ∀ a : Finset A, ∃ f ∈ wire, ∀ i ∈ a, f.val (tensor i) = target i) :
    ∃ f ∈ wire, ∀ i, f.val (tensor i) = target i := by
  classical
  let : CompactSpace (normalizedSpectrum restricts) :=
    isCompact_iff_compactSpace.mp (isCompact_normalizedSpectrum restricts hrank)
  let C (a : A) : Set (normalizedSpectrum restricts) := {f | f.val (tensor a) = target a}
  have hc (a : A) : IsClosed (C a) :=
    isClosed_eq ((continuous_apply (tensor a)).comp continuous_subtype_val) continuous_const
  have hp : (wire ∩ ⋂ a, C a).Nonempty :=
    hclosed.isCompact.inter_iInter_nonempty _ hc (fun a ↦ by
      obtain ⟨f, hf, ha⟩ := hfinite a
      exact ⟨f, hf, Set.mem_iInter₂.mpr ha⟩)
  obtain ⟨f, hf, h⟩ := hp
  exact ⟨f, hf, Set.mem_iInter.mp h⟩

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.SiteTensor.DiagonalEmbedding
section
/-! # Embedding the labels of a diagonal tensor -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor.Raw

universe u v w

variable (I : Type u) (K : Type w) [Fintype I] [Nonempty I] [CommSemiring K]
variable {α β : Type v} [Fintype α] [Fintype β]

/-- Coordinate projections at every site restrict a diagonal to an embedded label set. -/
theorem diagonal_restricts_of_embedding (e : α ↪ β) :
    (diagonal I K α).Restricts (diagonal I K β) := by
  classical
  unfold Restricts diagonal
  refine ⟨fun _ a b => if b = e a then 1 else 0, fun x => ?_⟩
  simp_rw [Fintype.prod_boole]
  have heq (y : I → β) : (∀ i, y i = e (x i)) ↔ y = fun i => e (x i) :=
    funext_iff.symm
  simp only [heq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  let i₀ : I := Classical.choice inferInstance
  rw [Finset.sum_eq_single (x i₀), Finset.sum_eq_single (e (x i₀))]
  · simp [funext_iff]
  · intro b _ hb
    exact ite_eq_right fun h => (hb (congrFun h i₀).symm).elim
  · simp
  · intro a _ ha
    exact ite_eq_right fun h => (ha (congrFun h i₀).symm).elim
  · simp

/-- A larger diagonal restricts to every diagonal with at most as many labels. -/
theorem diagonal_restricts_of_card_le (h : Fintype.card α ≤ Fintype.card β) :
    (diagonal I K α).Restricts (diagonal I K β) := by
  apply diagonal_restricts_of_embedding
  exact (Fintype.equivFin α).toEmbedding.trans
    ((Fin.castLEEmb h).trans (Fintype.equivFin β).symm.toEmbedding)

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.SiteTensor.MulLaws
section
/-! # Multiplication laws for finite tensors up to mutual restriction -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor.Raw

variable {I K : Type*} [Fintype I] [CommSemiring K]

/-- The tensor product is associative after relabeling the paired bases. -/
theorem mul_assoc_equivalent (X Y Z : Raw I K) :
    ((X.mul Y).mul Z).Equivalent (X.mul (Y.mul Z)) := by
  apply reindex_equivalent (fun _ => Equiv.prodAssoc _ _ _)
  intro x
  apply mul_assoc

/-- Swapping the local product factors commutes the tensor product. -/
theorem mul_comm_equivalent (X Y : Raw I K) :
    (X.mul Y).Equivalent (Y.mul X) := by
  apply reindex_equivalent (fun _ => Equiv.prodComm _ _)
  intro x
  apply mul_comm

/-- Dropping the singleton basis index identifies a unit product with its other factor. -/
theorem one_mul_equivalent (X : Raw I K) : ((one I K).mul X).Equivalent X := by
  apply reindex_equivalent (fun _ => Equiv.punitProd _)
  intro x
  apply one_mul

/-- Tensoring with the empty tensor gives an empty basis at each site. -/
theorem zero_mul_equivalent [Nonempty I] (X : Raw I K) :
    ((zero I K).mul X).Equivalent (zero I K) := by
  apply reindex_equivalent (fun _ => Equiv.pemptyProd _)
  intro x
  exact (x (Classical.arbitrary I)).1.elim

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.SiteTensor.Ops
section
/-! # Direct sum of finite coefficient tensors -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor.Raw

universe v u w

variable {I : Type u} {K : Type w} [Fintype I]

/-- The direct sum uses a disjoint union at every site. -/
noncomputable def add [AddCommMonoid K] (X Y : Raw.{v} I K) : Raw.{v} I K :=
  ⟨fun i => X.Leg i ⊕ Y.Leg i, fun _ => inferInstance, sumCoeff X.coeff Y.coeff⟩

/-- Tensoring the local restricting maps restricts a product. -/
theorem mul_restricts [CommSemiring K] {X Y U V : Raw.{v} I K}
    (h : X.Restricts Y) (h' : U.Restricts V) : (X.mul U).Restricts (Y.mul V) :=
  restrict_product h h'

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.SiteTensor.Quotient
section
/-! # Tensor classes ordered by restriction

Mutual restriction identifies precisely those tensors with the same upper and lower
bounds in the local restriction preorder.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v u w

/-- Finite site tensors up to mutual restriction. -/
def TensorClass (I : Type u) (K : Type w) [Fintype I] [CommSemiring K] :=
  Quotient (Raw.setoid.{v} I K)

variable {I : Type u} {K : Type w} [Fintype I] [CommSemiring K]

/-- Pass a coefficient tensor to its class under mutual restriction. -/
def ofRaw (X : Raw.{v} I K) : TensorClass.{v} I K :=
  Quotient.mk _ X

@[simp] theorem ofRaw_eq_iff {X Y : Raw.{v} I K} :
    ofRaw X = ofRaw Y ↔ X.Equivalent Y := Quotient.eq

instance : LE (TensorClass.{v} I K) where
  le := Quotient.lift₂ Raw.Restricts fun _ _ _ _ hX hY => propext
    ⟨fun h => restrict_trans hX.2 (restrict_trans h hY.1),
     fun h => restrict_trans hX.1 (restrict_trans h hY.2)⟩

@[simp] theorem ofRaw_le_iff {X Y : Raw.{v} I K} :
    ofRaw X ≤ ofRaw Y ↔ X.Restricts Y := Iff.rfl

instance : PartialOrder (TensorClass.{v} I K) where
  le_refl X := Quotient.inductionOn X fun x => restrict_refl x.coeff
  le_trans X Y Z := Quotient.inductionOn₃ X Y Z fun _ _ _ => restrict_trans
  le_antisymm X Y := Quotient.inductionOn₂ X Y fun _ _ h g => Quotient.sound ⟨h, g⟩

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end
end
