module
public import Mathlib.Data.Int.NatAbs
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Tactic

@[expose] public section

-- SOURCE OAI.Computability.RationalHitting.Model
section


namespace OAI

namespace RationalHitting

universe u

inductive Formula (n : ℕ) where
  | var : Fin n → Formula n
  | const : ℚ → Formula n
  | add : Formula n → Formula n → Formula n
  | mul : Formula n → Formula n → Formula n
  | inv : Formula n → Formula n
  deriving DecidableEq

namespace Formula

def size {n : ℕ} : Formula n → ℕ
  | .var _ | .const _ => 1
  | .add f g | .mul f g => f.size + g.size + 1
  | .inv f => f.size + 1

/-- Evaluation in any rational algebra; a unary inverse requires an actual
    two-sided inverse of the evaluated operand, not a totalized inverse. -/
inductive Eval {n : ℕ} {R : Type u} [Ring R]
    (c : ℚ →+* R) (X : Fin n → R) : Formula n → R → Prop where
  | var (i) : Eval c X (.var i) (X i)
  | const (a) : Eval c X (.const a) (c a)
  | add {f g a b} : Eval c X f a → Eval c X g b → Eval c X (.add f g) (a + b)
  | mul {f g a b} : Eval c X f a → Eval c X g b → Eval c X (.mul f g) (a * b)
  | inv {f a b} : Eval c X f a → a * b = 1 → b * a = 1 → Eval c X (.inv f) b

end Formula

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℚ
abbrev Tuple (n d : ℕ) := Fin n → Mat d

def Evaluates {n d : ℕ} (f : Formula n) (X : Tuple n d) (v : Mat d) : Prop :=
  f.Eval (algebraMap ℚ (Mat d)) X v

def Admissible {n : ℕ} (f : Formula n) : Prop :=
  ∃ d, 0 < d ∧ ∃ (X : Tuple n d), ∃ v, Evaluates f X v

def Nonzero {n : ℕ} (f : Formula n) : Prop :=
  ∃ d, 0 < d ∧ ∃ (X : Tuple n d), ∃ v, Evaluates f X v ∧ v ≠ 0

/-- All output tuples have one common positive dimension. -/
structure Output (n : ℕ) where
  dimension : ℕ
  dimension_pos : 0 < dimension
  tuples : List (Tuple n dimension)

/-- Little-endian unsigned binary, prefixed by a unary bit-length and a zero
    terminator. This is a self-delimiting binary encoding, including zero. -/
def encodeNat (a : ℕ) : List Bool :=
  let ds := (Nat.digits 2 a).map (fun b => b != 0)
  List.replicate ds.length true ++ [false] ++ ds

/-- Sign bit, binary numerator magnitude, and positive binary denominator.
    Rat.num and Rat.den are the canonical reduced numerator and denominator. -/
def encodeRat (a : ℚ) : List Bool :=
  [decide (a.num < 0)] ++ encodeNat a.num.natAbs ++ encodeNat a.den

def encodeTuple {n d : ℕ} (X : Tuple n d) : List Bool :=
  (List.finRange n).flatMap fun i =>
    (List.finRange d).flatMap fun j =>
      (List.finRange d).flatMap fun k => encodeRat (X i j k)

def encodeOutput {n : ℕ} (H : Output n) : List Bool :=
  encodeNat H.dimension ++ encodeNat H.tuples.length ++ H.tuples.flatMap encodeTuple

/-- 0 is blank, 1 and 2 are the two literal binary digits, 3 is work space.
    Fixed finite tape alphabet and finite state space; no advice or oracle. -/
abbrev Alphabet := Fin 4
abbrev Machine (m : ℕ) := Turing.TM0.Machine Alphabet (Fin (m + 1))
abbrev Config (m : ℕ) := Turing.TM0.Cfg Alphabet (Fin (m + 1))

def tapeBit (b : Bool) : Alphabet := if b then 2 else 1

def unaryInput (n s : ℕ) : List Alphabet :=
  List.replicate n 2 ++ [1] ++ List.replicate s 2

/-- Exactly t ordinary deterministic TM0 transitions. -/
def run {m : ℕ} (G : Machine m) : ℕ → Config m → Option (Config m)
  | 0, a => some a
  | t + 1, a => (Turing.TM0.step G a).bind (run G t)

def OutputsWithin {m n : ℕ} (G : Machine m) (s bound : ℕ) (H : Output n) : Prop :=
  ∃ t ≤ bound, ∃ a : Config m,
    run G t (Turing.TM0.init (unaryInput n s)) = some a ∧
    Turing.TM0.step G a = none ∧
    a.Tape.right₀ = Turing.ListBlank.mk ((encodeOutput H).map tapeBit)

def Hits {n : ℕ} (s : ℕ) (H : Output n) : Prop :=
  ∀ f : Formula n, f.size ≤ s → Admissible f → Nonzero f →
    ∃ X ∈ H.tuples, ∃ v, Evaluates f X v ∧ IsUnit v

/-- A fixed polynomial bound on bit time, full binary output length,
and common positive dimension. -/
def MainStatement : Prop :=
  ∃ (m : ℕ) (G : Machine m) (C k : ℕ), 0 < C ∧ 0 < k ∧
    ∀ n s : ℕ, 1 ≤ n → 1 ≤ s → ∃ H : Output n,
      H.dimension ≤ C * (n + s + 1) ^ k ∧
      (encodeOutput H).length ≤ C * (n + s + 1) ^ k ∧
      OutputsWithin G s (C * (n + s + 1) ^ k) H ∧ Hits s H

end RationalHitting

end OAI
end

-- SOURCE OAI.Computability.RationalHitting.StackLanguage
section


namespace OAI

namespace RationalHitting.TMTime
open Turing

def exec {α : Type*} (step : α → Option α) : ℕ → α → Option α
  | 0,a => some a
  | t+1,a => (step a).bind (exec step t)

@[simp] lemma exec_zero {α : Type*} (step : α → Option α) (a : α) : exec step 0 a = some a := rfl

lemma exec_add {α : Type*} (step : α → Option α) (s t : ℕ) (a : α) :
    exec step (s+t) a = (exec step s a).bind (exec step t) := by
  induction s generalizing a with
  | zero => simp [exec]
  | succ s ih =>
    simp only [Nat.succ_add,exec,ih,Option.bind_assoc]

lemma exec_trans {α : Type*} {step : α → Option α} {s t : ℕ} {a b c : α}
    (h : exec step s a = some b) (h' : exec step t b = some c) :
    exec step (s+t) a = some c := by rw [exec_add,h,Option.bind_some,h']

lemma exec_positive_congr {α : Type*} {step : α → Option α} {t : ℕ} (ht : 0<t)
    {a b : α} (h : step a = step b) : exec step t a = exec step t b := by
  cases t with
  | zero => omega
  | succ t => simp only [exec,h]

namespace OneToZero
variable {Γ Λ σ : Type*} [Inhabited Γ] [Inhabited Λ] [Inhabited σ]

/-- Syntactic statement bound, fixed once the finite machine is fixed. -/
def weight : TM1.Stmt Γ Λ σ → ℕ
  | .move _ q | .write _ q | .load _ q => weight q+1
  | .branch _ q r => max (weight q) (weight r)+1
  | .goto _ | .halt => 1

lemma weight_pos.{v_1, v_2, v_3} {Γ : Type v_1} {Λ : Type v_2}
  {σ : Type v_3} [Inhabited Γ] [Inhabited Λ] [Inhabited σ] (q : Turing.TM1.Stmt Γ Λ σ) :
  0 < RationalHitting.TMTime.OneToZero.weight q := by cases q <;> simp [weight]

/-- Each TM1 macro-step takes at most its statement size in real TM0 steps.
Load and branch are absorbed into the next primitive step by Mathlib's compiler. -/
theorem statement_time (M : Λ → TM1.Stmt Γ Λ σ) (q : TM1.Stmt Γ Λ σ) (v : σ) (T : Tape Γ) :
    ∃ t, 0<t ∧ t ≤ weight q ∧
      exec (TM0.step (TM1to0.tr M)) t ⟨(some q,v),T⟩ =
        some (TM1to0.trCfg M (TM1.stepAux q v T)) := by
  induction q generalizing v T with
  | move d q ih =>
    obtain ⟨t,ht,hb,he⟩ := ih v (T.move d)
    refine ⟨t+1,by omega,by simpa [weight] using Nat.add_le_add_right hb 1,?_⟩
    simpa only [exec,TM0.step,TM1to0.tr,TM1to0.trAux,
      Option.map_some,Option.bind_some,TM1.stepAux] using he
  | write f q ih =>
    obtain ⟨t,ht,hb,he⟩ := ih v (T.write (f T.head v))
    refine ⟨t+1,by omega,by simpa [weight] using Nat.add_le_add_right hb 1,?_⟩
    simpa only [exec,TM0.step,TM1to0.tr,TM1to0.trAux,
      Option.map_some,Option.bind_some,TM1.stepAux] using he
  | load f q ih =>
    obtain ⟨t,ht,hb,he⟩ := ih (f T.head v) T
    refine ⟨t,ht,by simp only [weight]; omega,?_⟩
    rw [exec_positive_congr ht (by rfl : TM0.step (TM1to0.tr M)
      ⟨(some (.load f q),v),T⟩ = TM0.step (TM1to0.tr M) ⟨(some q,f T.head v),T⟩)]
    exact he
  | branch f q r ihq ihr =>
    cases hh : f T.head v with
    | false =>
      obtain ⟨t,ht,hb,he⟩ := ihr v T
      refine ⟨t,ht,by simp only [weight]; omega,?_⟩
      rw [exec_positive_congr ht (by simp only [TM0.step,TM1to0.tr,TM1to0.trAux,hh,Bool.cond_false] :
        TM0.step (TM1to0.tr M) ⟨(some (.branch f q r),v),T⟩ =
        TM0.step (TM1to0.tr M) ⟨(some r,v),T⟩)]
      simpa [TM1.stepAux,hh] using he
    | true =>
      obtain ⟨t,ht,hb,he⟩ := ihq v T
      refine ⟨t,ht,by simp only [weight]; omega,?_⟩
      rw [exec_positive_congr ht (by simp only [TM0.step,TM1to0.tr,TM1to0.trAux,hh,Bool.cond_true] :
        TM0.step (TM1to0.tr M) ⟨(some (.branch f q r),v),T⟩ =
        TM0.step (TM1to0.tr M) ⟨(some q,v),T⟩)]
      simpa [TM1.stepAux,hh] using he
  | goto f =>
    refine ⟨1,by omega,by simp [weight],?_⟩
    simp [exec,TM0.step,TM1to0.tr,TM1to0.trAux,TM1.stepAux,TM1to0.trCfg,Tape.write_self]
  | halt =>
    refine ⟨1,by omega,by simp [weight],?_⟩
    simp [exec,TM0.step,TM1to0.tr,TM1to0.trAux,TM1.stepAux,TM1to0.trCfg,Tape.write_self]

/-- Linear transition overhead for a finitely supported TM1 program. -/
theorem execution_time (M : Λ → TM1.Stmt Γ Λ σ) (S : Finset Λ)
    (hs : TM1.Supports M S) (C : ℕ) (hC : ∀ l ∈ S, weight (M l) ≤ C)
    (t : ℕ) (a b : TM1.Cfg Γ Λ σ) (ha : a.l ∈ Finset.insertNone S)
    (hr : exec (TM1.step M) t a = some b) :
    ∃ u ≤ C*t, exec (TM0.step (TM1to0.tr M)) u (TM1to0.trCfg M a) =
      some (TM1to0.trCfg M b) := by
  induction t generalizing a with
  | zero =>
    simp only [exec,Option.some.injEq] at hr
    subst b
    exact ⟨0, by omega, rfl⟩
  | succ t ih =>
    obtain ⟨l,v,T⟩ := a
    cases l with
    | none => simp [exec,TM1.step] at hr
    | some l =>
      have hl : l ∈ S := Finset.some_mem_insertNone.mp ha
      have hnext : (TM1.stepAux (M l) v T).l ∈ Finset.insertNone S :=
        TM1.step_supports M hs (by rfl) ha
      change exec (TM1.step M) t (TM1.stepAux (M l) v T) = some b at hr
      obtain ⟨u,hu,he⟩ := ih _ hnext hr
      obtain ⟨v',_,hv',hv⟩ := statement_time M (M l) v T
      refine ⟨v'+u,?_,exec_trans hv he⟩
      have := hC l hl
      nlinarith

@[simp] theorem halts (M : Λ → TM1.Stmt Γ Λ σ) (a : TM1.Cfg Γ Λ σ)
    (h : TM1.step M a = none) : TM0.step (TM1to0.tr M) (TM1to0.trCfg M a) = none := by
  rcases a with ⟨l,v,T⟩
  cases l <;> simp_all [TM1.step,TM1to0.trCfg,TM0.step,TM1to0.tr]

end OneToZero
end RationalHitting.TMTime

/-! A finite structured binary-stack language. Every primitive is a push,
pop, or transfer. -/
namespace RationalHitting.StackLanguage
open Turing
open RationalHitting.TMTime
variable {K : Type} [DecidableEq K]

inductive Program (K : Type) where
  | skip : Program K
  | push : K → Bool → Program K
  | drop : K → Program K
  | transfer : K → K → Program K
  | seq : Program K → Program K → Program K
  | branch : K → Program K → Program K → Program K → Program K
  | loop : K → Program K → Program K
  deriving DecidableEq

abbrev Store (K : Type) := K → List Bool
abbrev Labels (K : Type) := Option (List (Program K))

/-- Move one head symbol if present, popping the first register before
updating the second, including when both registers coincide. -/
def transfer (a b : K) (s : Store K) : Store K :=
  match (s a).head? with
  | none => s
  | some x => Function.update (Function.update s a (s a).tail) b
      (x :: (Function.update s a (s a).tail) b)

inductive Eval : Program K → Store K → Store K → ℕ → Prop where
  | skip (s : Store K) : Eval .skip s s 1
  | push (k : K) (b : Bool) (s : Store K) :
    Eval (.push k b) s (Function.update s k (b::s k)) 1
  | drop (k : K) (s : Store K) : Eval (.drop k) s (Function.update s k (s k).tail) 1
  | transfer (a b : K) (s : Store K) : Eval (.transfer a b) s (transfer a b s) 1
  | seq {p q : Program K} {s u v : Store K} {t w : ℕ} :
    Eval p s u t → Eval q u v w → Eval (.seq p q) s v (1+t+w)
  | branchNone {k : K} {p q r : Program K} {s v : Store K} {t : ℕ} :
    s k = [] → Eval p s v t → Eval (.branch k p q r) s v (1+t)
  | branchFalse {k : K} {p q r : Program K} {s v : Store K} {t : ℕ} {ls : List Bool} :
    s k = false::ls → Eval q s v t → Eval (.branch k p q r) s v (1+t)
  | branchTrue {k : K} {p q r : Program K} {s v : Store K} {t : ℕ} {ls : List Bool} :
    s k = true::ls → Eval r s v t → Eval (.branch k p q r) s v (1+t)
  | whileNil {k : K} {p : Program K} {s : Store K} :
    s k = [] → Eval (.loop k p) s s 1
  | whileCons {k : K} {p : Program K} {s u v : Store K} {t w : ℕ} :
    s k ≠ [] → Eval p s u t → Eval (.loop k p) u v w → Eval (.loop k p) s v (1+t+w)

variable (K) in
abbrev Stmt := TM2.Stmt (fun _ : K => Bool) (Labels K) (Option Bool)

def jump (ps : List (Program K)) : Stmt K :=
  .load (fun _ => none) (.goto (fun _ => some ps))

def instruction : List (Program K) → Stmt K
  | [] => .halt
  | .skip :: ps => jump ps
  | .push k b :: ps => .push k (fun _ => b) (jump ps)
  | .drop k :: ps => .pop k (fun _ _ => none) (jump ps)
  | .transfer a b :: ps => .peek a (fun _ x => x)
      (.branch (fun x => x.isSome)
        (.pop a (fun v _ => v) (.push b (fun v => v.getD false) (jump ps))) (jump ps))
  | .seq p q :: ps => jump (p::q::ps)
  | .branch k p q r :: ps => .peek k (fun _ x => x)
      (.branch (fun x => x.isNone) (jump (p::ps))
        (.branch (fun x => x.getD false) (jump (r::ps)) (jump (q::ps))))
  | .loop k p :: ps => .peek k (fun _ x => x)
      (.branch (fun x => x.isNone) (jump ps) (jump (p::.loop k p::ps)))

def machine (p : Program K) : Labels K → Stmt K
  | none => jump [p]
  | some ps => instruction ps

def cfg (ps : List (Program K)) (s : Store K) : TM2.Cfg (fun _ : K => Bool) (Labels K) (Option Bool) :=
  ⟨some (some ps),none,s⟩

@[simp] theorem jump_eval (ps : List (Program K)) (v : Option Bool) (s : Store K) :
    TM2.stepAux (jump ps) v s = cfg ps s := rfl

/-- Exact big-step correctness in real TM2 steps, with no unbounded internal
state or alphabet. -/
theorem eval_compiles {p : Program K} {s v : Store K} {t : ℕ}
    (h : Eval p s v t) (main : Program K) (ps : List (Program K)) :
    exec (TM2.step (machine main)) t (cfg (p::ps) s) = some (cfg ps v) := by
  induction h generalizing ps with
  | skip s => rfl
  | push k b s => simp [exec,cfg,machine,instruction,TM2.step,TM2.stepAux,jump]
  | drop k s => simp [exec,cfg,machine,instruction,TM2.step,TM2.stepAux,jump]
  | transfer a b s =>
    cases hh : s a with
    | nil => simp [exec,cfg,machine,instruction,TM2.step,TM2.stepAux,jump,transfer,hh]
    | cons x xs => simp [exec,cfg,machine,instruction,TM2.step,TM2.stepAux,jump,transfer,hh]
  | @seq p q s u v t w hp hq ihp ihq =>
    have h₁ : exec (TM2.step (machine main)) 1 (cfg (.seq p q::ps) s) =
        some (cfg (p::q::ps) s) := by rfl
    simpa only [Nat.add_assoc] using exec_trans h₁ (exec_trans (ihp (q::ps)) (ihq ps))
  | @branchNone k p q r s v t hh h ih =>
    have h₁ : exec (TM2.step (machine main)) 1 (cfg (.branch k p q r::ps) s) =
        some (cfg (p::ps) s) := by simp [exec,cfg,machine,instruction,TM2.step,TM2.stepAux,jump,hh]
    exact exec_trans h₁ (ih ps)
  | @branchFalse k p q r s v t ls hh h ih =>
    have h₁ : exec (TM2.step (machine main)) 1 (cfg (.branch k p q r::ps) s) =
        some (cfg (q::ps) s) := by simp [exec,cfg,machine,instruction,TM2.step,TM2.stepAux,jump,hh]
    exact exec_trans h₁ (ih ps)
  | @branchTrue k p q r s v t ls hh h ih =>
    have h₁ : exec (TM2.step (machine main)) 1 (cfg (.branch k p q r::ps) s) =
        some (cfg (r::ps) s) := by simp [exec,cfg,machine,instruction,TM2.step,TM2.stepAux,jump,hh]
    exact exec_trans h₁ (ih ps)
  | @whileNil k p s hh =>
    simp [exec,cfg,machine,instruction,TM2.step,TM2.stepAux,jump,hh]
  | @whileCons k p s u v t w hh hp hw ihp ihw =>
    have h₁ : exec (TM2.step (machine main)) 1 (cfg (.loop k p::ps) s) =
        some (cfg (p::.loop k p::ps) s) := by
      cases hv : s k with
      | nil => exact (hh hv).elim
      | cons x xs => simp [exec,cfg,machine,instruction,TM2.step,TM2.stepAux,jump,hv]
    simpa only [Nat.add_assoc] using exec_trans h₁ (exec_trans (ihp (.loop k p::ps)) (ihw ps))

/-- Possible jump targets; inspecting a head has only three finite cases. -/
def successors : List (Program K) → Finset (List (Program K))
  | [] => ∅
  | .skip :: ps => {ps}
  | .push _ _ :: ps | .drop _ :: ps | .transfer _ _ :: ps => {ps}
  | .seq p q :: ps => {p::q::ps}
  | .branch _ p q r :: ps => {p::ps,q::ps,r::ps}
  | .loop k p :: ps => {ps,p::.loop k p::ps}

/-- Finite control locations, computed structurally, despite unbounded loop
iteration counts. -/
def locations : Program K → List (Program K) → Finset (List (Program K))
  | p@(.skip),ps | p@(.push ..),ps | p@(.drop ..),ps | p@(.transfer ..),ps => {p::ps,ps}
  | p@(.seq a b),ps => insert (p::ps) (locations a (b::ps) ∪ locations b ps)
  | p@(.branch _ a b c),ps => insert (p::ps) (locations a ps ∪ locations b ps ∪ locations c ps)
  | p@(.loop _ a),ps => insert (p::ps) (insert ps (locations a (p::ps)))

@[simp] theorem entry_mem (p : Program K) (ps : List (Program K)) : p::ps ∈ locations p ps := by
  cases p <;> simp [locations]

@[simp] theorem exit_mem (p : Program K) (ps : List (Program K)) : ps ∈ locations p ps := by
  induction p generalizing ps <;> simp_all [locations]

lemma root_closed (p : Program K) (ps : List (Program K)) (S : Finset (List (Program K)))
    (hs : locations p ps ⊆ S) : successors (p::ps) ⊆ S := by
  cases p with
  | skip | push k b | drop k | transfer a b => simpa [successors] using hs (exit_mem _ _)
  | seq a b => simpa [successors] using hs (by simp [locations])
  | branch k a b c =>
    simp only [successors,Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨hs (by simp [locations]),hs (by simp [locations]),hs (by simp [locations])⟩
  | loop k a =>
    simp only [successors,Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨hs (by simp [locations]),hs (by simp [locations])⟩

lemma locations_closed (p : Program K) (ps : List (Program K)) (S : Finset (List (Program K)))
    (hs : locations p ps ⊆ S) (hk : successors ps ⊆ S) :
    ∀ l ∈ locations p ps, successors l ⊆ S := by
  induction p generalizing ps S with
  | skip | push k b | drop k | transfer a b =>
    intro l hl
    simp only [locations,Finset.mem_insert,Finset.mem_singleton] at hl
    rcases hl with rfl|rfl
    · exact root_closed _ _ _ hs
    · exact hk
  | seq a b iha ihb =>
    have hb : locations b ps ⊆ S := fun l hl => hs (by simp [locations,hl])
    have ha : locations a (b::ps) ⊆ S := fun l hl => hs (by simp [locations,hl])
    have hb' := ihb ps S hb hk
    intro l hl
    simp only [locations,Finset.mem_insert,Finset.mem_union] at hl
    rcases hl with rfl|hl|hl
    · exact root_closed _ _ _ hs
    · exact iha (b::ps) S ha (hb' _ (entry_mem b ps)) l hl
    · exact hb' l hl
  | branch k a b c iha ihb ihc =>
    intro l hl
    simp only [locations,Finset.mem_insert,Finset.mem_union] at hl
    rcases hl with rfl|(hl|hl)|hl
    · exact root_closed _ _ _ hs
    · exact iha ps S (fun x hx => hs (by simp [locations,hx])) hk l hl
    · exact ihb ps S (fun x hx => hs (by simp [locations,hx])) hk l hl
    · exact ihc ps S (fun x hx => hs (by simp [locations,hx])) hk l hl
  | loop k a ih =>
    intro l hl
    simp only [locations,Finset.mem_insert] at hl
    rcases hl with rfl|rfl|hl
    · exact root_closed _ _ _ hs
    · exact hk
    · exact ih _ S (fun x hx => hs (by simp [locations,hx])) (root_closed _ _ _ hs) l hl


def support (p : Program K) : Finset (Labels K) := insert none ((locations p []).image some)

lemma instruction_supported (S : Finset (Labels K)) (ps : List (Program K))
    (h : ∀ q ∈ successors ps, some q ∈ S) : TM2.SupportsStmt S (instruction ps) := by
  cases ps with
  | nil => trivial
  | cons p ps =>
    cases p <;> simp only [instruction,TM2.SupportsStmt,jump,successors,
      Finset.mem_insert,Finset.mem_singleton] at * <;> aesop

theorem machine_supported (p : Program K) : TM2.Supports (machine p) (support p) := by
  constructor
  · exact Finset.mem_insert_self _ _
  · intro q hq
    simp only [support,Finset.mem_insert,Finset.mem_image] at hq
    rcases hq with rfl|⟨ps,hps,rfl⟩
    · simp only [machine,jump,TM2.SupportsStmt]
      intro v
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨[p],entry_mem p [],rfl⟩)
    · apply instruction_supported
      intro qs hqs
      have hh := locations_closed p [] (locations p []) (fun _ h => h)
        (by simp [successors]) ps hps hqs
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨qs,hh,rfl⟩)

/-- Entry and halting are one actual macrostep apiece. -/
theorem complete_run {p : Program K} {s v : Store K} {t : ℕ} (h : Eval p s v t) :
    exec (TM2.step (machine p)) (t+2) ⟨some none,none,s⟩ = some ⟨none,none,v⟩ := by
  have he : exec (TM2.step (machine p)) 1 ⟨some none,none,s⟩ = some (cfg [p] s) := rfl
  have hf : exec (TM2.step (machine p)) 1 (cfg [] v) = some ⟨none,none,v⟩ := rfl
  simpa only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using
    exec_trans he (exec_trans (eval_compiles h p []) hf)

end RationalHitting.StackLanguage

end OAI
end

-- SOURCE OAI.Computability.RationalHitting.StackWords
section


namespace OAI

namespace RationalHitting.StackLanguage
open Function
variable {K : Type} [DecidableEq K]

def clear (a : K) : Program K := .loop a (.drop a)
def reverse (a b : K) : Program K := .loop a (.transfer a b)

lemma eval_clear (a : K) (s : Store K) :
    Eval (clear a) s (update s a []) (2*(s a).length+1) := by
  generalize he : s a = l
  induction l generalizing s with
  | nil =>
    have hh : update s a [] = s := by ext k; by_cases hk : k=a <;> simp_all
    simpa [clear,he,hh] using (Eval.whileNil (p:=Program.drop a) he)
  | cons b l ih =>
    let s₁ := update s a l
    have h₁ : Eval (Program.drop a) s s₁ 1 := by simpa [s₁,he] using Eval.drop a s
    have h₂ := ih s₁ (by simp [s₁])
    have hh : update s₁ a [] = update s a [] := by simp [s₁]
    have h := Eval.whileCons (by simp [he]) h₁ h₂
    convert h using 1 <;> simp_all [clear,s₁,Nat.mul_add,Nat.add_assoc] ; omega

lemma transfer_cons {a b : K} (hab : a ≠ b) (s : Store K) (x : Bool) (l : List Bool)
    (hs : s a = x::l) : transfer a b s = update (update s a l) b (x::s b) := by
  simp [transfer,hs,Ne.symm hab]

lemma eval_reverse {a b : K} (hab : a ≠ b) (s : Store K) :
    Eval (reverse a b) s (update (update s a []) b ((s a).reverse ++ s b))
      (2*(s a).length+1) := by
  generalize he : s a = l
  induction l generalizing s with
  | nil =>
    have hh : update (update s a []) b (s b) = s := by
      ext k
      by_cases hka : k=a <;> by_cases hkb : k=b <;> simp_all
    simpa [reverse,he,hh] using (Eval.whileNil (p:=Program.transfer a b) he)
  | cons x l ih =>
    let s₁ := update (update s a l) b (x::s b)
    have ha : s₁ a = l := by simp [s₁,hab]
    have hb : s₁ b = x::s b := by simp [s₁]
    have h₁ : Eval (Program.transfer a b) s s₁ 1 := by
      simpa [transfer_cons hab s x l he,s₁] using Eval.transfer a b s
    have h₂ := ih s₁ ha
    have hh : update (update s₁ a []) b (l.reverse++s₁ b) =
        update (update s a []) b ((x::l).reverse++s b) := by
      ext k
      by_cases hka : k=a <;> by_cases hkb : k=b <;>
        simp_all [s₁,List.reverse_cons,List.append_assoc]
    have h := Eval.whileCons (by simp [he]) h₁ h₂
    convert h using 1 <;> simp_all [reverse,Nat.mul_add,Nat.add_assoc] ; omega

/-- Copy a nonempty head to another register without consuming it. -/
def copyHead (a b : K) : Program K := .branch a .skip (.push b false) (.push b true)

lemma eval_copyHead {a b : K} (s : Store K) (x : Bool) (l : List Bool) (hs : s a = x::l) :
    Eval (copyHead a b) s (update s b (x::s b)) 2 := by
  cases x with
  | false => exact Eval.branchFalse hs (Eval.push b false s)
  | true => exact Eval.branchTrue hs (Eval.push b true s)

/-- Two simultaneous reversed copies of a word, consuming the operand. -/
def duplicateReverse (a b c : K) : Program K :=
  .loop a (.seq (.transfer a b) (copyHead b c))

lemma eval_duplicateReverse {a b c : K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (s : Store K) :
    Eval (duplicateReverse a b c) s
      (update (update (update s a []) b ((s a).reverse++s b)) c ((s a).reverse++s c))
      (5*(s a).length+1) := by
  generalize he : s a = l
  induction l generalizing s with
  | nil =>
    have hh : update (update (update s a []) b (s b)) c (s c) = s := by
      ext k
      by_cases hka : k=a <;> by_cases hkb : k=b <;> by_cases hkc : k=c <;> simp_all
    simpa [duplicateReverse,he,hh] using
      (Eval.whileNil (p:=Program.seq (.transfer a b) (copyHead b c)) he)
  | cons x l ih =>
    let s₁ := update (update s a l) b (x::s b)
    let s₂ := update s₁ c (x::s c)
    have h₁ : Eval (Program.transfer a b) s s₁ 1 := by
      simpa [transfer_cons hab s x l he,s₁] using Eval.transfer a b s
    have h₂ : Eval (copyHead b c) s₁ s₂ 2 := by
      simpa [s₂,s₁,hac,hbc,Ne.symm hab,Ne.symm hac,Ne.symm hbc] using
        eval_copyHead (a:=b) (b:=c) s₁ x (s b) (by simp [s₁])
    have ha : s₂ a = l := by simp [s₂,s₁,hab,hac,]
    have ht := ih s₂ ha
    have hh : update (update (update s₂ a []) b (l.reverse++s₂ b)) c (l.reverse++s₂ c) =
        update (update (update s a []) b ((x::l).reverse++s b)) c ((x::l).reverse++s c) := by
      ext k
      by_cases hka : k=a <;> by_cases hkb : k=b <;> by_cases hkc : k=c <;>
        simp_all [s₂,s₁,List.reverse_cons,List.append_assoc]
    have h := Eval.whileCons (by simp [he]) (Eval.seq h₁ h₂) ht
    convert h using 1 <;> simp_all [duplicateReverse,Nat.mul_add,Nat.add_assoc] ; omega

/-- Copy an arbitrary binary word, restoring the operand and clearing
temporary storage; all registers have fixed indices. -/
def copy (a b tmp : K) : Program K :=
  .seq (clear b) (.seq (clear tmp) (.seq (reverse a tmp) (duplicateReverse tmp a b)))

lemma eval_copy {a b tmp : K} (hab : a ≠ b) (hat : a ≠ tmp) (hbt : b ≠ tmp)
    (s : Store K) :
    Eval (copy a b tmp) s (update (update s b (s a)) tmp [])
      (7*(s a).length+2*(s b).length+2*(s tmp).length+7) := by
  let s₁ := update s b []
  let s₂ := update s₁ tmp []
  let s₃ := update (update s₂ a []) tmp ((s₂ a).reverse++s₂ tmp)
  have h₁ := eval_clear b s
  have h₂ := eval_clear tmp s₁
  have h₃ := eval_reverse hat s₂
  have h₄ := eval_duplicateReverse (Ne.symm hat) (Ne.symm hbt) hab s₃
  have h := Eval.seq h₁ (Eval.seq h₂ (Eval.seq h₃ h₄))
  have hh : update (update (update s₃ tmp []) a ((s₃ tmp).reverse++s₃ a)) b
        ((s₃ tmp).reverse++s₃ b) = update (update s b (s a)) tmp [] := by
    ext k
    by_cases hka : k=a <;> by_cases hkb : k=b <;> by_cases hkt : k=tmp <;>
      simp_all [s₃,s₂,s₁]
  change Eval (copy a b tmp) s
    (update (update (update s₃ tmp []) a ((s₃ tmp).reverse++s₃ a)) b
        ((s₃ tmp).reverse++s₃ b)) _ at h
  rw [hh] at h
  convert h using 1
  simp [s₃,s₂,s₁,hab,hat,Ne.symm hbt]
  omega

end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function
variable {K : Type} [DecidableEq K]

/-- Little-endian binary words; zero has the empty word. -/
def wordValue : List Bool → ℕ
  | [] => 0
  | b::l => (if b then 1 else 0)+2*wordValue l

def incrementWord : List Bool → List Bool
  | [] => [true]
  | false::l => true::l
  | true::l => false::incrementWord l

@[simp] theorem incrementWord_value (l : List Bool) : wordValue (incrementWord l) = wordValue l+1 := by
  induction l with
  | nil => simp [incrementWord,wordValue]
  | cons b l ih => cases b <;> simp [incrementWord,wordValue,ih] <;> omega

def carrySplit : List Bool → ℕ × List Bool
  | [] => (0,[true])
  | false::l => (0,true::l)
  | true::l => let r := carrySplit l; (r.1+1,r.2)

theorem carrySplit_spec (l : List Bool) :
    incrementWord l = List.replicate (carrySplit l).1 false ++ (carrySplit l).2 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases b with
    | false => rfl
    | true => simp [incrementWord,carrySplit,List.replicate_succ,ih]

theorem carrySplit_length (l : List Bool) : (carrySplit l).1 ≤ l.length := by
  induction l with
  | nil => simp [carrySplit]
  | cons b l ih => cases b <;> simp [carrySplit] ; omega

theorem incrementWord_length (l : List Bool) : (incrementWord l).length ≤ l.length+1 := by
  induction l with
  | nil => simp [incrementWord]
  | cons b l ih => cases b <;> simp [incrementWord] ; omega

def incrementBody (a tmp flag : K) : Program K := .branch a
  (.seq (.push a true) (clear flag))
  (.seq (.drop a) (.seq (.push a true) (clear flag)))
  (.seq (.drop a) (.push tmp false))

def incrementLoop (a tmp flag : K) : Program K := .loop flag (incrementBody a tmp flag)

lemma eval_incrementLoop {a tmp flag : K} (hat : a ≠ tmp) (haf : a ≠ flag) (htf : tmp ≠ flag)
    (s : Store K) (hf : s flag = [true]) :
    ∃ t ≤ 5*(s a).length+10, Eval (incrementLoop a tmp flag) s
      (update (update (update s a (carrySplit (s a)).2) tmp
        (List.replicate (carrySplit (s a)).1 false ++ s tmp)) flag []) t := by
  generalize he : s a = l
  induction l generalizing s with
  | nil =>
    let s₁ := update s a [true]
    have hf₁ : s₁ flag = [true] := by simp [s₁,Ne.symm haf,hf]
    have hclear : Eval (clear flag) s₁ (update s₁ flag []) 3 := by
      simpa [hf₁] using eval_clear flag s₁
    have hpush : Eval (Program.push a true) s s₁ 1 := by
      simpa [s₁,he] using Eval.push a true s
    have hb : Eval (incrementBody a tmp flag) s (update s₁ flag []) 6 :=
      Eval.branchNone he (Eval.seq hpush hclear)
    have halt : Eval (incrementLoop a tmp flag) (update s₁ flag []) (update s₁ flag []) 1 :=
      Eval.whileNil (by simp)
    have h := Eval.whileCons (by simp [hf]) hb halt
    have hh : update (update (update s a [true]) tmp (s tmp)) flag [] = update s₁ flag [] := by
      ext k
      by_cases hka : k=a <;> by_cases hkt : k=tmp <;> by_cases hkf : k=flag <;> simp_all [s₁]
    refine ⟨8,by simp,?_⟩
    simpa [incrementLoop,he,carrySplit,hh] using h
  | cons b l ih =>
    cases b with
    | false =>
      let s₁ := update s a l
      let s₂ := update s₁ a (true::l)
      have hf₂ : s₂ flag = [true] := by simp [s₂,s₁,Ne.symm haf,hf]
      have hclear : Eval (clear flag) s₂ (update s₂ flag []) 3 := by
        simpa [hf₂] using eval_clear flag s₂
      have hdrop : Eval (Program.drop a) s s₁ 1 := by simpa [s₁,he] using Eval.drop a s
      have hpush : Eval (Program.push a true) s₁ s₂ 1 := by simpa [s₂,s₁] using Eval.push a true s₁
      have hb : Eval (incrementBody a tmp flag) s (update s₂ flag []) 8 :=
        Eval.branchFalse he (Eval.seq hdrop (Eval.seq hpush hclear))
      have halt : Eval (incrementLoop a tmp flag) (update s₂ flag []) (update s₂ flag []) 1 :=
        Eval.whileNil (by simp)
      have h := Eval.whileCons (by simp [hf]) hb halt
      have hh : update (update (update s a (true::l)) tmp (s tmp)) flag [] = update s₂ flag [] := by
        ext k
        by_cases hka : k=a <;> by_cases hkt : k=tmp <;> by_cases hkf : k=flag <;> simp_all [s₂,s₁]
      refine ⟨10,by simp,?_⟩
      simpa [incrementLoop,he,carrySplit,hh] using h
    | true =>
      let s₁ := update s a l
      let s₂ := update s₁ tmp (false::s tmp)
      have ha₂ : s₂ a = l := by simp [s₂,s₁,hat]
      have hf₂ : s₂ flag = [true] := by simp [s₂,s₁,Ne.symm haf,Ne.symm htf,hf]
      have hdrop : Eval (Program.drop a) s s₁ 1 := by simpa [s₁,he] using Eval.drop a s
      have hpush : Eval (Program.push tmp false) s₁ s₂ 1 := by simpa [s₂,s₁,Ne.symm hat] using Eval.push tmp false s₁
      have hb : Eval (incrementBody a tmp flag) s s₂ 4 :=
        Eval.branchTrue he (Eval.seq hdrop hpush)
      obtain ⟨t,ht,hev⟩ := ih s₂ hf₂ ha₂
      have h := Eval.whileCons (by simp [hf]) hb hev
      have hh :
        update (update (update s₂ a (carrySplit l).2) tmp
          (List.replicate (carrySplit l).1 false++s₂ tmp)) flag [] =
        update (update (update s a (carrySplit l).2) tmp
          (List.replicate ((carrySplit l).1+1) false++s tmp)) flag [] := by
        ext k
        by_cases hka : k=a <;> by_cases hkt : k=tmp <;> by_cases hkf : k=flag <;>
          simp_all [s₂,s₁,List.replicate_add,List.append_assoc]
      refine ⟨5+t,by simp only [List.length_cons] at *; omega,?_⟩
      simpa only [incrementLoop,ha₂,carrySplit,hh] using h

def increment (a tmp flag : K) : Program K :=
  .seq (clear tmp) (.seq (clear flag) (.seq (.push flag true)
    (.seq (incrementLoop a tmp flag) (reverse tmp a))))

lemma eval_increment {a tmp flag : K} (hat : a ≠ tmp) (haf : a ≠ flag) (htf : tmp ≠ flag)
    (s : Store K) :
    ∃ t ≤ 7*(s a).length+2*(s tmp).length+2*(s flag).length+18,
      Eval (increment a tmp flag) s
        (update (update (update s a (incrementWord (s a))) tmp []) flag []) t := by
  let s₁ := update s tmp []
  let s₂ := update s₁ flag []
  let s₃ := update s₂ flag [true]
  have ha₃ : s₃ a = s a := by simp [s₃,s₂,s₁,hat,haf]
  have ht₃ : s₃ tmp = [] := by simp [s₃,s₂,s₁,htf]
  obtain ⟨t,ht,hloop⟩ := eval_incrementLoop hat haf htf s₃ (by simp [s₃])
  let s₄ := update (update (update s₃ a (carrySplit (s a)).2) tmp
        (List.replicate (carrySplit (s a)).1 false)) flag []
  change Eval (incrementLoop a tmp flag) s₃ _ t at hloop
  have hloop' : Eval (incrementLoop a tmp flag) s₃ s₄ t := by
    simpa [ha₃,ht₃,s₄] using hloop
  have h₁ := eval_clear tmp s
  have h₂ := eval_clear flag s₁
  have hp : Eval (Program.push flag true) s₂ s₃ 1 := by simpa [s₂,s₃] using Eval.push flag true s₂
  have hrev := eval_reverse (Ne.symm hat) s₄
  have h := Eval.seq h₁ (Eval.seq h₂ (Eval.seq hp (Eval.seq hloop' hrev)))
  have hfinal : update (update s₄ tmp []) a ((s₄ tmp).reverse++s₄ a) =
      update (update (update s a (incrementWord (s a))) tmp []) flag [] := by
    ext k
    by_cases hka : k=a <;> by_cases hkt : k=tmp <;> by_cases hkf : k=flag <;>
      simp_all [s₄,s₃,s₂,s₁,carrySplit_spec]
  rw [hfinal] at h
  refine ⟨_,?_,h⟩
  have hc := carrySplit_length (s a)
  simp only [ha₃] at ht
  simp [s₄,s₃,s₂,s₁,htf,Ne.symm htf]
  omega

end RationalHitting.StackLanguage

end OAI
end

-- SOURCE OAI.Computability.RationalHitting.BinaryAddition
section


namespace OAI

namespace RationalHitting.StackLanguage
open Function
variable {K : Type} [DecidableEq K]

lemma wordValue_head_tail (l : List Bool) :
    wordValue l = (if l.headD false then 1 else 0)+2*wordValue l.tail := by
  cases l with
  | nil => rfl
  | cons b l => rfl

/-- Grade-school addition, scanning the second operand one bit at a time.
The first operand is shifted after adding the incoming low bit. -/
def addWord : List Bool → List Bool → List Bool
  | a, [] => a
  | a, false::b => a.headD false :: addWord a.tail b
  | a, true::b => (incrementWord a).headD false :: addWord (incrementWord a).tail b

@[simp] theorem addWord_value (a b : List Bool) :
    wordValue (addWord a b) = wordValue a + wordValue b := by
  induction b generalizing a with
  | nil => simp [addWord,wordValue]
  | cons x b ih =>
    cases x with
    | false =>
      simp only [addWord,wordValue,Bool.false_eq_true,↓reduceIte,zero_add,ih]
      rw [wordValue_head_tail a]
      omega
    | true =>
      simp only [addWord,wordValue,↓reduceIte,ih]
      have hh := wordValue_head_tail (incrementWord a)
      rw [incrementWord_value] at hh
      omega

lemma incrementWord_tail_length (a : List Bool) : (incrementWord a).tail.length ≤ a.length := by
  have hh := incrementWord_length a
  rw [List.length_tail]
  omega

lemma addWord_length (a b : List Bool) : (addWord a b).length ≤ a.length+b.length := by
  induction b generalizing a with
  | nil => simp [addWord]
  | cons x b ih =>
    cases x with
    | false =>
      have hh := ih a.tail
      simp only [addWord,List.length_cons]
      have ht : a.tail.length ≤ a.length := by simp
      omega
    | true =>
      have hh := ih (incrementWord a).tail
      have ht := incrementWord_tail_length a
      simp only [addWord,List.length_cons]
      omega

/-- Emits one least-significant bit, supplying zero for an exhausted operand. -/
def emitLow (a out : K) : Program K :=
  .branch a (.push out false) (.transfer a out) (.transfer a out)

lemma eval_emitLow {a out : K} (hao : a ≠ out) (s : Store K) :
    Eval (emitLow a out) s
      (update (update s a (s a).tail) out ((s a).headD false::s out)) 2 := by
  cases he : s a with
  | nil =>
    have hh : update (update s a (s a).tail) out ((s a).headD false::s out) =
        update s out (false::s out) := by
      ext k; by_cases hka : k=a <;> by_cases hko : k=out <;> simp_all
    simp only [he] at hh
    rw [hh]
    exact Eval.branchNone he (Eval.push out false s)
  | cons x xs =>
    have ht := Eval.transfer a out s
    simp only [transfer,he,Function.update_of_ne (Ne.symm hao)] at ht
    cases x with
    | false => simpa [emitLow,he] using Eval.branchFalse he ht
    | true => simpa [emitLow,he] using Eval.branchTrue he ht

/-- Output invariant for the single pass: a reversed low part is on `out`. -/
def addSplit : List Bool → List Bool → List Bool × List Bool
  | a, [] => ([],a)
  | a, false::b =>
    let r := addSplit a.tail b
    (a.headD false::r.1,r.2)
  | a, true::b =>
    let r := addSplit (incrementWord a).tail b
    ((incrementWord a).headD false::r.1,r.2)

lemma addSplit_spec (a b : List Bool) : (addSplit a b).1++(addSplit a b).2 = addWord a b := by
  induction b generalizing a with
  | nil => rfl
  | cons x b ih => cases x <;> simp [addSplit,addWord,ih]

lemma addSplit_first_length (a b : List Bool) : (addSplit a b).1.length = b.length := by
  induction b generalizing a with
  | nil => rfl
  | cons x b ih => cases x <;> simp [addSplit,ih]

def addBody (a b out tmp flag : K) : Program K :=
  .branch b .skip (.seq (.drop b) (emitLow a out))
    (.seq (.drop b) (.seq (increment a tmp flag) (emitLow a out)))

def addLoop (a b out tmp flag : K) : Program K := .loop b (addBody a b out tmp flag)

lemma eval_addLoop {a b out tmp flag : K}
    (hab : a ≠ b) (hao : a ≠ out) (hat : a ≠ tmp) (haf : a ≠ flag)
    (hbo : b ≠ out) (hbt : b ≠ tmp) (hbf : b ≠ flag)
    (hot : out ≠ tmp) (hof : out ≠ flag) (htf : tmp ≠ flag)
    (s : Store K) (ht : s tmp = []) (hf : s flag = []) :
    ∃ t ≤ (s b).length*(7*(s a).length+25)+1,
      Eval (addLoop a b out tmp flag) s
        (update (update (update s a (addSplit (s a) (s b)).2) b []) out
          ((addSplit (s a) (s b)).1.reverse++s out)) t := by
  generalize he : s b = l
  induction l generalizing s with
  | nil =>
    have hh : update (update (update s a (s a)) b []) out (s out) = s := by
      ext k; by_cases hka : k=a <;> by_cases hkb : k=b <;> by_cases hko : k=out <;> simp_all
    refine ⟨1,by simp,?_⟩
    change Eval (addLoop a b out tmp flag) s
      (update (update (update s a (s a)) b []) out (s out)) 1
    rw [hh]
    exact Eval.whileNil he
  | cons x l ih =>
    let s₁ := update s b l
    have hdrop : Eval (Program.drop b) s s₁ 1 := by simpa [s₁,he] using Eval.drop b s
    cases x with
    | false =>
      let s₂ := update (update s₁ a (s a).tail) out ((s a).headD false::s out)
      have hh : Eval (emitLow a out) s₁ s₂ 2 := by
        simpa [s₂,s₁,hab,Ne.symm hbo] using eval_emitLow hao s₁
      have hb : Eval (addBody a b out tmp flag) s s₂ 5 :=
        Eval.branchFalse he (Eval.seq hdrop hh)
      have hta : s₂ a = (s a).tail := by simp [s₂,hao]
      have htb : s₂ b = l := by simp [s₂,s₁,hbo,Ne.symm hab]
      have htt : s₂ tmp = [] := by simp [s₂,s₁,Ne.symm hot,Ne.symm hat,Ne.symm hbt,ht]
      have htf' : s₂ flag = [] := by simp [s₂,s₁,Ne.symm hof,Ne.symm haf,Ne.symm hbf,hf]
      obtain ⟨t,htime,hloop⟩ := ih s₂ htt htf' htb
      have h := Eval.whileCons (by simp [he]) hb hloop
      have hfinal :
        update (update (update s₂ a (addSplit (s₂ a) (s₂ b)).2) b []) out
          ((addSplit (s₂ a) (s₂ b)).1.reverse++s₂ out) =
        update (update (update s a (addSplit (s a) (false::l)).2) b []) out
          ((addSplit (s a) (false::l)).1.reverse++s out) := by
        ext k
        by_cases hka : k=a <;> by_cases hkb : k=b <;> by_cases hko : k=out <;>
          simp_all [s₂,s₁,addSplit,List.append_assoc]
      simp only [htb] at hfinal
      rw [hfinal] at h
      refine ⟨6+t,?_,by simpa [addLoop,he] using h⟩
      simp only [hta] at htime
      have hlen : (s a).tail.length ≤ (s a).length := by simp
      have hmul := Nat.mul_le_mul_left l.length (Nat.add_le_add_right (Nat.mul_le_mul_left 7 hlen) 25)
      simp only [List.length_cons]
      nlinarith
    | true =>
      obtain ⟨u,hu,hinc⟩ := eval_increment hat haf htf s₁
      let s₂ := update (update (update s₁ a (incrementWord (s a))) tmp []) flag []
      have hii : Eval (increment a tmp flag) s₁ s₂ u := by simpa [s₂,s₁,hab] using hinc
      let s₃ := update (update s₂ a (incrementWord (s a)).tail) out
        ((incrementWord (s a)).headD false::s out)
      have hh : Eval (emitLow a out) s₂ s₃ 2 := by
        simpa [s₃,s₂,s₁,hat,haf,Ne.symm hao,Ne.symm hbo,hot,hof] using eval_emitLow hao s₂
      have hb : Eval (addBody a b out tmp flag) s s₃ (6+u) := by
        simpa [addBody,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
          (Eval.branchTrue he (Eval.seq hdrop (Eval.seq hii hh)))
      have hta : s₃ a = (incrementWord (s a)).tail := by simp [s₃,hao]
      have htb : s₃ b = l := by simp [s₃,s₂,s₁,hbo,hbt,hbf,Ne.symm hab]
      have htt : s₃ tmp = [] := by simp [s₃,s₂,Ne.symm hot,Ne.symm hat,htf]
      have htf' : s₃ flag = [] := by simp [s₃,s₂,Ne.symm hof,Ne.symm haf]
      obtain ⟨t,htime,hloop⟩ := ih s₃ htt htf' htb
      have h := Eval.whileCons (by simp [he]) hb hloop
      have hfinal :
        update (update (update s₃ a (addSplit (s₃ a) (s₃ b)).2) b []) out
          ((addSplit (s₃ a) (s₃ b)).1.reverse++s₃ out) =
        update (update (update s a (addSplit (s a) (true::l)).2) b []) out
          ((addSplit (s a) (true::l)).1.reverse++s out) := by
        ext k
        by_cases hka : k=a <;> by_cases hkb : k=b <;> by_cases hko : k=out <;>
        by_cases hkt : k=tmp <;> by_cases hkf : k=flag <;>
          simp_all [s₃,s₂,s₁,addSplit,List.append_assoc]
      simp only [htb] at hfinal
      rw [hfinal] at h
      refine ⟨7+u+t,?_,by simpa [addLoop,he,←Nat.add_assoc] using h⟩
      simp only [hta] at htime
      have hlen := incrementWord_tail_length (s a)
      have hmul := Nat.mul_le_mul_left l.length (Nat.add_le_add_right (Nat.mul_le_mul_left 7 hlen) 25)
      simp [s₁,hab,Ne.symm hbt,Ne.symm hbf,ht,hf] at hu
      simp only [List.length_cons]
      nlinarith

/-- Destructive binary addition. The second operand and all scratch words are
cleared; the first register holds the exact sum. -/
def add (a b out tmp flag : K) : Program K :=
  .seq (clear out) (.seq (clear tmp) (.seq (clear flag)
    (.seq (addLoop a b out tmp flag) (reverse out a))))

lemma eval_add {a b out tmp flag : K}
    (hab : a ≠ b) (hao : a ≠ out) (hat : a ≠ tmp) (haf : a ≠ flag)
    (hbo : b ≠ out) (hbt : b ≠ tmp) (hbf : b ≠ flag)
    (hot : out ≠ tmp) (hof : out ≠ flag) (htf : tmp ≠ flag)
    (s : Store K) :
    ∃ t ≤ (s b).length*(7*(s a).length+27)+
        2*(s out).length+2*(s tmp).length+2*(s flag).length+9,
      Eval (add a b out tmp flag) s
        (update (update (update (update (update s a (addWord (s a) (s b))) b []) out []) tmp []) flag []) t := by
  let s₁ := update s out []
  let s₂ := update s₁ tmp []
  let s₃ := update s₂ flag []
  have ha₃ : s₃ a = s a := by simp [s₃,s₂,s₁,hao,hat,haf]
  have hb₃ : s₃ b = s b := by simp [s₃,s₂,s₁,hbo,hbt,hbf]
  have ho₃ : s₃ out = [] := by simp [s₃,s₂,s₁,hot,hof]
  obtain ⟨t,ht,hloop⟩ := eval_addLoop hab hao hat haf hbo hbt hbf hot hof htf s₃
    (by simp [s₃,s₂,htf]) (by simp [s₃])
  let s₄ := update (update (update s₃ a (addSplit (s a) (s b)).2) b []) out
      (addSplit (s a) (s b)).1.reverse
  have hlo : Eval (addLoop a b out tmp flag) s₃ s₄ t := by
    simpa [s₄,ha₃,hb₃,ho₃] using hloop
  have hrev := eval_reverse (Ne.symm hao) s₄
  have h := Eval.seq (eval_clear out s) (Eval.seq (eval_clear tmp s₁)
    (Eval.seq (eval_clear flag s₂) (Eval.seq hlo hrev)))
  have hfinal : update (update s₄ out []) a ((s₄ out).reverse++s₄ a) =
      update (update (update (update (update s a (addWord (s a) (s b))) b []) out []) tmp []) flag [] := by
    ext k
    by_cases hka : k=a <;> by_cases hkb : k=b <;> by_cases hko : k=out <;>
    by_cases hkt : k=tmp <;> by_cases hkf : k=flag <;>
      simp_all [s₄,s₃,s₂,s₁,addSplit_spec]
  rw [hfinal] at h
  refine ⟨_,?_,h⟩
  rw [ha₃,hb₃] at ht
  simp [s₄,s₃,s₂,s₁,Ne.symm hot,Ne.symm hof,Ne.symm htf,addSplit_first_length]
  nlinarith

end RationalHitting.StackLanguage

end OAI
end

-- SOURCE OAI.Computability.RationalHitting.BinaryMultiply
section


namespace OAI

namespace RationalHitting.StackLanguage
open Function
variable {K : Type} [DecidableEq K]

lemma wordValue_append (a b : List Bool) :
    wordValue (a++b) = wordValue a + 2^a.length * wordValue b := by
  induction a with
  | nil => simp [wordValue]
  | cons x a ih => simp [wordValue,ih,pow_succ]; ring

/-- Removes the high zero bits of a most-significant-first word. -/
def trimMSD : List Bool → List Bool
  | [] => []
  | false::l => trimMSD l
  | true::l => true::l

lemma trimMSD_length (l : List Bool) : (trimMSD l).length ≤ l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [trimMSD] ; omega

lemma trimMSD_reverse_value (l : List Bool) :
    wordValue (trimMSD l).reverse = wordValue l.reverse := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [trimMSD,List.reverse_cons,wordValue_append,wordValue,ih]

def Canonical (l : List Bool) : Prop := l = [] ∨ ∃ w, l = w++[true]

lemma canonical_tail {b : Bool} {l : List Bool} (h : Canonical (b::l)) : Canonical l := by
  obtain h | ⟨w,hw⟩ := h
  · contradiction
  · cases w with
    | nil => simp only [List.nil_append,List.cons.injEq] at hw; exact Or.inl hw.2
    | cons x w =>
      simp only [List.cons_append,List.cons.injEq] at hw
      exact Or.inr ⟨w,hw.2⟩

lemma canonical_single {b : Bool} (h : Canonical [b]) : b = true := by
  obtain h | ⟨w,hw⟩ := h
  · contradiction
  · cases w with
    | nil => simpa using hw
    | cons a w =>
      have hl := congrArg List.length hw
      simp only [List.length_cons,List.length_append] at hl
      omega

lemma bits_wordValue (l : List Bool) (h : Canonical l) : (wordValue l).bits = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have htail := ih (canonical_tail h)
    have hz : wordValue l = 0 → b = true := by
      intro hh
      have hl : l = [] := by simpa [hh] using htail.symm
      subst l
      exact canonical_single h
    have he : wordValue (b::l) = Nat.bit b (wordValue l) := by
      cases b <;> simp [wordValue,Nat.bit] ; omega
    rw [he,Nat.bits_append_bit _ _ hz,htail]

lemma canonical_trim_reverse (l : List Bool) : Canonical (trimMSD l).reverse := by
  induction l with
  | nil => exact Or.inl rfl
  | cons b l ih =>
    cases b with
    | false => exact ih
    | true => exact Or.inr ⟨l.reverse,by simp [trimMSD]⟩

def normalizeWord (l : List Bool) : List Bool := (trimMSD l.reverse).reverse

@[simp] theorem normalizeWord_value (l : List Bool) : wordValue (normalizeWord l) = wordValue l := by
  simpa [normalizeWord] using trimMSD_reverse_value l.reverse

@[simp] theorem normalizeWord_eq_bits (l : List Bool) : normalizeWord l = (wordValue l).bits := by
  rw [← normalizeWord_value l]
  exact (bits_wordValue _ (canonical_trim_reverse l.reverse)).symm

lemma normalizeWord_length (l : List Bool) : (normalizeWord l).length = (wordValue l).size := by
  rw [normalizeWord_eq_bits,Nat.size_eq_bits_len]

def trimBody (a flag : K) : Program K := .branch a (clear flag) (.drop a) (clear flag)
def trimLoop (a flag : K) : Program K := .loop flag (trimBody a flag)

lemma eval_trimLoop {a flag : K} (haf : a ≠ flag) (s : Store K) (hf : s flag = [true]) :
    ∃ t ≤ 3*(s a).length+6,
      Eval (trimLoop a flag) s (update (update s a (trimMSD (s a))) flag []) t := by
  generalize he : s a = l
  induction l generalizing s with
  | nil =>
    have hh : update (update s a []) flag [] = update s flag [] := by
      ext k; by_cases hka : k=a <;> by_cases hkf : k=flag <;> simp_all
    have hc : Eval (clear flag) s (update s flag []) 3 := by simpa [hf] using eval_clear flag s
    have hb : Eval (trimBody a flag) s (update s flag []) 4 := Eval.branchNone he hc
    have halt : Eval (trimLoop a flag) (update s flag []) (update s flag []) 1 := Eval.whileNil (by simp)
    refine ⟨6,by simp,?_⟩
    simpa [trimLoop,he,trimMSD,hh] using Eval.whileCons (by simp [hf]) hb halt
  | cons b l ih =>
    cases b with
    | false =>
      let s₁ := update s a l
      have hh : s₁ flag = [true] := by simp [s₁,Ne.symm haf,hf]
      obtain ⟨t,ht,hloop⟩ := ih s₁ hh (by simp [s₁])
      have hd : Eval (Program.drop a) s s₁ 1 := by simpa [s₁,he] using Eval.drop a s
      have hb : Eval (trimBody a flag) s s₁ 2 := Eval.branchFalse he hd
      have h := Eval.whileCons (by simp [hf]) hb hloop
      refine ⟨3+t,by simp only [List.length_cons]; omega,?_⟩
      simpa [trimLoop,trimMSD,s₁] using h
    | true =>
      have hh : update (update s a (true::l)) flag [] = update s flag [] := by
        ext k; by_cases hka : k=a <;> by_cases hkf : k=flag <;> simp_all
      have hc : Eval (clear flag) s (update s flag []) 3 := by simpa [hf] using eval_clear flag s
      have hb : Eval (trimBody a flag) s (update s flag []) 4 := Eval.branchTrue he hc
      have halt : Eval (trimLoop a flag) (update s flag []) (update s flag []) 1 := Eval.whileNil (by simp)
      refine ⟨6,by simp,?_⟩
      simpa [trimLoop,trimMSD,hh] using Eval.whileCons (by simp [hf]) hb halt

def normalize (a tmp flag : K) : Program K :=
  .seq (clear tmp) (.seq (clear flag) (.seq (.push flag true)
    (.seq (reverse a tmp) (.seq (trimLoop tmp flag) (reverse tmp a)))))

lemma eval_normalize {a tmp flag : K} (hat : a ≠ tmp) (haf : a ≠ flag) (htf : tmp ≠ flag)
    (s : Store K) :
    ∃ t ≤ 7*(s a).length+2*(s tmp).length+2*(s flag).length+16,
      Eval (normalize a tmp flag) s
        (update (update (update s a (normalizeWord (s a))) tmp []) flag []) t := by
  let s₁ := update s tmp []
  let s₂ := update s₁ flag []
  let s₃ := update s₂ flag [true]
  let s₄ := update (update s₃ a []) tmp (s a).reverse
  have hr : Eval (reverse a tmp) s₃ s₄ (2*(s a).length+1) := by
    simpa [s₄,s₃,s₂,s₁,hat,haf,htf] using eval_reverse hat s₃
  obtain ⟨t,ht,htrim⟩ := eval_trimLoop htf s₄ (by simp [s₄,s₃,Ne.symm htf,Ne.symm haf])
  let s₅ := update (update s₄ tmp (trimMSD (s a).reverse)) flag []
  have htr : Eval (trimLoop tmp flag) s₄ s₅ t := by simpa [s₅,s₄] using htrim
  have hp : Eval (Program.push flag true) s₂ s₃ 1 := by simpa [s₃,s₂] using Eval.push flag true s₂
  have h := Eval.seq (eval_clear tmp s) (Eval.seq (eval_clear flag s₁)
    (Eval.seq hp (Eval.seq hr (Eval.seq htr (eval_reverse (Ne.symm hat) s₅)))))
  have heq : update (update s₅ tmp []) a ((s₅ tmp).reverse++s₅ a) =
      update (update (update s a (normalizeWord (s a))) tmp []) flag [] := by
    ext k
    by_cases hka : k=a <;> by_cases hkt : k=tmp <;> by_cases hkf : k=flag <;>
      simp_all [s₅,s₄,s₃,s₂,s₁,normalizeWord]
  rw [heq] at h
  refine ⟨_,?_,h⟩
  have hl := trimMSD_length (s a).reverse
  simp [s₄] at ht
  simp [s₅,s₄,s₃,s₂,s₁,htf,Ne.symm htf]
  simp only [List.length_reverse] at hl
  omega

end RationalHitting.StackLanguage

end OAI
end

-- SOURCE OAI.Computability.RationalHitting.BinarySubtract
section


namespace OAI

namespace RationalHitting.StackLanguage
open Function

/-- Shift-and-add on explicit little-endian words. -/
def mulAccWord : List Bool → List Bool → List Bool → List Bool
  | _a, [], c => c
  | a, false::b, c => mulAccWord (false::a) b c
  | a, true::b, c => mulAccWord (false::a) b (addWord c a)

@[simp] theorem mulAccWord_value (a b c : List Bool) :
    wordValue (mulAccWord a b c) = wordValue c + wordValue a*wordValue b := by
  induction b generalizing a c with
  | nil => simp [mulAccWord,wordValue]
  | cons x b ih => cases x <;> simp [mulAccWord,wordValue,ih,addWord_value] <;> ring

lemma mulAccWord_length (a b c : List Bool) :
    (mulAccWord a b c).length ≤ c.length+b.length*(a.length+b.length) := by
  induction b generalizing a c with
  | nil => simp [mulAccWord]
  | cons x b ih =>
    cases x with
    | false =>
      have h := ih (false::a) c
      simp only [mulAccWord,List.length_cons] at *
      nlinarith
    | true =>
      have h := ih (false::a) (addWord c a)
      have hh := addWord_length c a
      simp only [mulAccWord,List.length_cons] at *
      nlinarith

/-- Registers: 0 multiplicand, 1 multiplier, 2 accumulator,
3 copied addend, 4/5/6 addition scratch, 7 copy scratch. -/
def mulBody : Program (Fin 8) := .branch 1 .skip
  (.seq (.drop 1) (.push 0 false))
  (.seq (.drop 1) (.seq (copy 0 3 7) (.seq (add 2 3 4 5 6) (.push 0 false))))

def mulLoop : Program (Fin 8) := .loop 1 mulBody

lemma eval_mulLoop (s : Store (Fin 8))
    (hf : ∀ k : Fin 8, 3 ≤ k.val → s k = []) (A C : ℕ)
    (hA : (s 0).length+(s 1).length ≤ A)
    (hC : (s 2).length+(s 1).length*((s 0).length+(s 1).length) ≤ C) :
    ∃ t ≤ (s 1).length*(A*(7*C+34)+23)+1,
      Eval mulLoop s
        (update (update (update s 0 (List.replicate (s 1).length false++s 0)) 1 [])
          2 (mulAccWord (s 0) (s 1) (s 2))) t := by
  generalize he : s 1 = l at *
  induction l generalizing s with
  | nil =>
    have hh : update (update (update s 0 (s 0)) 1 []) 2 (s 2) = s := by
      ext k; fin_cases k <;> simp_all
    refine ⟨1,by simp,?_⟩
    change Eval mulLoop s (update (update (update s 0 (s 0)) 1 []) 2 (s 2)) 1
    rw [hh]
    exact Eval.whileNil he
  | cons x l ih =>
    let s₁ := update s 1 l
    have hd : Eval (Program.drop 1) s s₁ 1 := by simpa [s₁,he] using Eval.drop (1 : Fin 8) s
    cases x with
    | false =>
      let s₂ := update s₁ 0 (false::s 0)
      have hp : Eval (Program.push 0 false) s₁ s₂ 1 := by simpa [s₂,s₁] using Eval.push (0 : Fin 8) false s₁
      have hb : Eval mulBody s s₂ 4 := Eval.branchFalse he (Eval.seq hd hp)
      have hf₂ : ∀ k : Fin 8, 3 ≤ k.val → s₂ k = [] := by
        intro k hk; fin_cases k <;> simp_all [s₂,s₁]
      have hA₂ : (s₂ 0).length+(s₂ 1).length ≤ A := by simp [s₂,s₁]; simp only [List.length_cons] at hA; omega
      have hC₂ : (s₂ 2).length+(s₂ 1).length*((s₂ 0).length+(s₂ 1).length) ≤ C := by
        simp [s₂,s₁]; simp only [List.length_cons] at hC
        nlinarith
      obtain ⟨t,ht,hloop⟩ := ih s₂ hf₂ (by simp [s₂,s₁]) (by simpa [s₂,s₁] using hA₂) (by simpa [s₂,s₁] using hC₂)
      have h := Eval.whileCons (by simp [he]) hb hloop
      have heq :
        update (update (update s₂ 0 (List.replicate l.length false++s₂ 0)) 1 [])
          2 (mulAccWord (s₂ 0) l (s₂ 2)) =
        update (update (update s 0 (List.replicate (l.length+1) false++s 0)) 1 [])
          2 (mulAccWord (s 0) (false::l) (s 2)) := by
        ext k; fin_cases k <;> simp [s₂,s₁,mulAccWord,List.replicate_add,List.append_assoc]
      rw [heq] at h
      refine ⟨5+t,?_,by simpa [mulLoop] using h⟩
      simp only [List.length_cons]
      nlinarith
    | true =>
      have hc := eval_copy (a := (0 : Fin 8)) (b := 3) (tmp := 7) (by decide) (by decide) (by decide) s₁
      let s₂ := update (update s₁ 3 (s 0)) 7 []
      have hc' : Eval (copy 0 3 7) s₁ s₂ (7*(s 0).length+7) := by
        have h3 := hf 3 (by decide); have h7 := hf 7 (by decide)
        simpa [s₂,s₁,h3,h7] using hc
      obtain ⟨u,hu,ha⟩ := eval_add (a := (2 : Fin 8)) (b := 3) (out := 4) (tmp := 5) (flag := 6)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) s₂
      let s₃ := update (update (update (update (update s₂ 2 (addWord (s 2) (s 0))) 3 []) 4 []) 5 []) 6 []
      have ha' : Eval (add 2 3 4 5 6) s₂ s₃ u := by simpa [s₃,s₂,s₁] using ha
      let s₄ := update s₃ 0 (false::s 0)
      have hp : Eval (Program.push 0 false) s₃ s₄ 1 := by
        simpa [s₄,s₃,s₂,s₁] using Eval.push (0 : Fin 8) false s₃
      have hb : Eval mulBody s s₄ (6+(7*(s 0).length+7)+u) := by
        convert (Eval.branchTrue (p := Program.skip)
          (q := Program.seq (.drop 1) (.push 0 false)) he
          (Eval.seq hd (Eval.seq hc' (Eval.seq ha' hp)))) using 1 <;> first | rfl | omega
      have hf₄ : ∀ k : Fin 8, 3 ≤ k.val → s₄ k = [] := by
        intro k hk; fin_cases k <;> simp_all [s₄,s₃,s₂,s₁]
      have hA₄ : (s₄ 0).length+(s₄ 1).length ≤ A := by simp [s₄,s₃,s₂,s₁]; simp only [List.length_cons] at hA; omega
      have hC₄ : (s₄ 2).length+(s₄ 1).length*((s₄ 0).length+(s₄ 1).length) ≤ C := by
        have hh := addWord_length (s 2) (s 0)
        simp [s₄,s₃,s₂,s₁]; simp only [List.length_cons] at hC
        nlinarith
      obtain ⟨t,ht,hloop⟩ := ih s₄ hf₄ (by simp [s₄,s₃,s₂,s₁]) (by simpa [s₄,s₃,s₂,s₁] using hA₄) (by simpa [s₄,s₃,s₂,s₁] using hC₄)
      have h := Eval.whileCons (by simp [he]) hb hloop
      have heq :
        update (update (update s₄ 0 (List.replicate l.length false++s₄ 0)) 1 [])
          2 (mulAccWord (s₄ 0) l (s₄ 2)) =
        update (update (update s 0 (List.replicate (l.length+1) false++s 0)) 1 [])
          2 (mulAccWord (s 0) (true::l) (s 2)) := by
        have h3 := hf 3 (by decide); have h4 := hf 4 (by decide)
        have h5 := hf 5 (by decide); have h6 := hf 6 (by decide); have h7 := hf 7 (by decide)
        ext k; fin_cases k <;> simp [s₄,s₃,s₂,s₁,mulAccWord,List.replicate_add,List.append_assoc,h3,h4,h5,h6,h7]
      rw [heq] at h
      refine ⟨7+(7*(s 0).length+7)+u+t,?_,by simpa [mulLoop,←Nat.add_assoc] using h⟩
      have ha0 : (s 0).length ≤ A := by simp only [List.length_cons] at hA; omega
      have hc0 : (s 2).length ≤ C := by omega
      have h4 := hf 4 (by decide); have h5 := hf 5 (by decide); have h6 := hf 6 (by decide)
      simp [s₂,s₁,h4,h5,h6] at hu
      have hmul := Nat.mul_le_mul ha0 (Nat.add_le_add_right (Nat.mul_le_mul_left 7 hc0) 34)
      simp only [List.length_cons]
      nlinarith

/-- The normalized multiplication instruction; the accumulator starts at zero.
After execution register 2 is the canonical binary product. -/
def multiply : Program (Fin 8) := .seq mulLoop (normalize 2 5 6)

lemma eval_multiply (s : Store (Fin 8)) (hzero : s 2 = [])
    (hf : ∀ k : Fin 8, 3 ≤ k.val → s k = []) :
    let A := (s 0).length+(s 1).length
    let C := (s 1).length*A
    ∃ t ≤ (s 1).length*(A*(7*C+34)+23)+7*C+18,
      Eval multiply s
        (update (update (update s 0 (List.replicate (s 1).length false++s 0)) 1 [])
          2 (wordValue (s 0)*wordValue (s 1)).bits) t := by
  dsimp only
  obtain ⟨t,ht,hloop⟩ := eval_mulLoop s hf ((s 0).length+(s 1).length)
    ((s 1).length*((s 0).length+(s 1).length)) (le_refl _) (by simp [hzero])
  let v := update (update (update s 0 (List.replicate (s 1).length false++s 0)) 1 [])
    2 (mulAccWord (s 0) (s 1) (s 2))
  obtain ⟨u,hu,hnorm⟩ := eval_normalize (a := (2 : Fin 8)) (tmp := 5) (flag := 6)
    (by decide) (by decide) (by decide) v
  have h := Eval.seq hloop hnorm
  have h5 := hf 5 (by decide); have h6 := hf 6 (by decide)
  have heq : update (update (update v 2 (normalizeWord (v 2))) 5 []) 6 [] =
      update (update (update s 0 (List.replicate (s 1).length false++s 0)) 1 [])
        2 (wordValue (s 0)*wordValue (s 1)).bits := by
    ext k; fin_cases k <;> simp [v,normalizeWord_eq_bits,mulAccWord_value,hzero,wordValue,h5,h6]
  rw [heq] at h
  refine ⟨1+t+u,?_,h⟩
  have hl := mulAccWord_length (s 0) (s 1) (s 2)
  simp [v,h5,h6,hzero] at hu
  simp [hzero] at hl
  omega

lemma wordValue_lt (l : List Bool) : wordValue l < 2^l.length := by
  induction l with
  | nil => simp [wordValue]
  | cons b l ih => cases b <;> simp [wordValue,pow_succ] <;> omega

lemma product_bits_length (a b : List Bool) :
    (wordValue a * wordValue b).bits.length ≤ a.length+b.length := by
  rw [Nat.size_eq_bits_len,Nat.size_le,pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (wordValue_lt a) (wordValue_lt b)

end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

/-- Boolean full-subtractor gate. -/
def differenceBit (x y c : Bool) : Bool := (x ^^ y) ^^ c
def borrowBit (x y c : Bool) : Bool := ((!x) && (y || c)) || (y && c)
def bitNat (x : Bool) : ℕ := if x then 1 else 0
@[simp] lemma bitNat_false : bitNat false = 0 := rfl
lemma wordValue_bit (x : Bool) (a : List Bool) : wordValue (x::a) = bitNat x+2*wordValue a := rfl
@[simp] lemma wordValue_nil : wordValue [] = 0 := rfl

lemma digit_subtract (x y c : Bool) :
    bitNat x + 2*bitNat (borrowBit x y c) =
      bitNat (differenceBit x y c)+bitNat y+bitNat c := by
  cases x <;> cases y <;> cases c <;> decide

/-- Fixed-width subtraction, returning the overflow borrow. Registers may have
leading zeros. Width is exactly the larger input word length. -/
def subtractWord : List Bool → List Bool → Bool → List Bool × Bool
  | [],[],c => ([],c)
  | x::a,b,c =>
    let u := subtractWord a b.tail (borrowBit x (b.headD false) c)
    (differenceBit x (b.headD false) c :: u.1,u.2)
  | [],y::b,c =>
    let u := subtractWord [] b (borrowBit false y c)
    (differenceBit false y c :: u.1,u.2)

lemma subtractWord_length (a b : List Bool) (c : Bool) :
    (subtractWord a b c).1.length = max a.length b.length := by
  fun_induction subtractWord a b c with
  | case1 c => simp []
  | case2 x a b c u ih =>
    cases b <;> simp_all [u,Nat.succ_max_succ]
  | case3 y b c u ih => simp_all [u]

lemma subtractWord_value (a b : List Bool) (c : Bool) :
    wordValue a + 2^(max a.length b.length)*bitNat (subtractWord a b c).2 =
      wordValue (subtractWord a b c).1 + wordValue b + bitNat c := by
  fun_induction subtractWord a b c with
  | case1 c => simp [wordValue]
  | case2 x a b c u ih =>
    have hd := digit_subtract x (b.headD false) c
    cases b <;>
      simp only [u,List.tail_nil,List.tail_cons,List.headD_nil,List.headD_cons,
        List.length_nil,List.length_cons,Nat.max_zero,Nat.succ_max_succ,
        pow_succ,wordValue_bit,wordValue_nil,bitNat_false] at * <;>
      linear_combination 2*ih+hd
  | case3 y b c u ih =>
    have hd := digit_subtract false y c
    simp only [u,List.length_nil,List.length_cons,Nat.zero_max,
      pow_succ,wordValue_bit,wordValue_nil,bitNat_false] at *
    linear_combination 2*ih+hd

lemma subtractWord_borrow (a b : List Bool) :
    (subtractWord a b false).2 = true ↔ wordValue a < wordValue b := by
  have hv := subtractWord_value a b false
  have hx := wordValue_lt (subtractWord a b false).1
  rw [subtractWord_length] at hx
  have ha := (wordValue_lt a).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_max_left a.length b.length))
  have hb := (wordValue_lt b).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_max_right a.length b.length))
  cases he : (subtractWord a b false).2 <;> simp [he,bitNat] at hv ⊢ <;> omega

lemma subtractWord_nonnegative {a b : List Bool} (h : wordValue b ≤ wordValue a) :
    (subtractWord a b false).2 = false ∧
      wordValue (subtractWord a b false).1 = wordValue a-wordValue b := by
  have hn : (subtractWord a b false).2 = false := by
    cases he : (subtractWord a b false).2
    · rfl
    · have := (subtractWord_borrow a b).mp he; omega
  have hv := subtractWord_value a b false
  simp [hn,bitNat] at hv
  exact ⟨hn,by omega⟩

variable {K : Type} [DecidableEq K]

def readBit (k : K) (f : Bool → Program K) : Program K := .branch k (f false) (f false) (f true)
lemma eval_readBit (k : K) (f : Bool → Program K) (s v : Store K) (t : ℕ)
    (h : Eval (f ((s k).headD false)) s v t) : Eval (readBit k f) s v (1+t) := by
  cases he : s k with
  | nil => exact Eval.branchNone he (by simpa [he] using h)
  | cons b l =>
    cases b with
    | false => exact Eval.branchFalse he (by simpa [he] using h)
    | true => exact Eval.branchTrue he (by simpa [he] using h)

/-- Registers 0,1 input, 2 reverse output, 3 singleton borrow, 4 loop flag. -/
def subtractDigit : Program (Fin 5) :=
  readBit 0 fun x => readBit 1 fun y => readBit 3 fun c =>
    .seq (.drop 0) (.seq (.drop 1) (.seq (.drop 3)
      (.seq (.push 3 (borrowBit x y c)) (.push 2 (differenceBit x y c)))))

lemma eval_subtractDigit (s : Store (Fin 5)) (c : Bool) (hc : s 3 = [c]) :
    Eval subtractDigit s
      (update (update (update (update s 0 (s 0).tail) 1 (s 1).tail)
        3 [borrowBit ((s 0).headD false) ((s 1).headD false) c])
        2 (differenceBit ((s 0).headD false) ((s 1).headD false) c :: s 2)) 12 := by
  unfold subtractDigit
  apply eval_readBit (t := 11)
  apply eval_readBit (t := 10)
  apply eval_readBit (t := 9)
  let s₁ := update s 0 (s 0).tail
  let s₂ := update s₁ 1 (s 1).tail
  let s₃ := update s₂ 3 []
  have h1 := Eval.drop (0 : Fin 5) s
  have h2 := Eval.drop (1 : Fin 5) s₁
  have h3 : Eval (Program.drop 3) s₂ s₃ 1 := by simpa [s₃,s₂,s₁,hc] using Eval.drop (3 : Fin 5) s₂
  have h4 := Eval.push (3 : Fin 5) (borrowBit ((s 0).headD false) ((s 1).headD false) c) s₃
  have h4' : Eval (Program.push 3 (borrowBit ((s 0).headD false) ((s 1).headD false) c)) s₃
    (update s₃ 3 [borrowBit ((s 0).headD false) ((s 1).headD false) c]) 1 := by simpa [s₃] using h4
  have h5 := Eval.push (2 : Fin 5) (differenceBit ((s 0).headD false) ((s 1).headD false) c)
    (update s₃ 3 [borrowBit ((s 0).headD false) ((s 1).headD false) c])
  simpa [s₃,s₂,s₁,hc] using Eval.seq h1 (Eval.seq h2 (Eval.seq h3 (Eval.seq h4' h5)))

end RationalHitting.StackLanguage

end OAI
end

-- SOURCE OAI.Computability.RationalHitting.BinaryDivision
section


namespace OAI

namespace RationalHitting.StackLanguage
open Function

def subtractBody : Program (Fin 5) :=
  .branch 0 (.branch 1 (clear 4) subtractDigit subtractDigit) subtractDigit subtractDigit

def subtractLoop : Program (Fin 5) := .loop 4 subtractBody

def subStep (s : Store (Fin 5)) (c : Bool) : Store (Fin 5) :=
  update (update (update (update s 0 (s 0).tail) 1 (s 1).tail)
    3 [borrowBit ((s 0).headD false) ((s 1).headD false) c])
    2 (differenceBit ((s 0).headD false) ((s 1).headD false) c :: s 2)

def subFinish (s : Store (Fin 5)) (c : Bool) : Store (Fin 5) :=
  let r := subtractWord (s 0) (s 1) c
  update (update (update (update (update s 0 []) 1 []) 2 (r.1.reverse++s 2))
    3 [r.2]) 4 []

lemma eval_subtractLoop (s : Store (Fin 5)) (c : Bool) (hc : s 3 = [c]) (hf : s 4 = [true]) :
    ∃ t ≤ 15*((s 0).length+(s 1).length)+7,
      Eval subtractLoop s (subFinish s c) t := by
  generalize ha : s 0 = a, hb : s 1 = b
  induction a generalizing b c s with
  | nil =>
    induction b generalizing c s with
    | nil =>
      have hclear : Eval (clear 4) s (update s 4 []) 3 := by simpa [hf] using eval_clear (4 : Fin 5) s
      have hbody : Eval subtractBody s (update s 4 []) 5 :=
        Eval.branchNone ha (Eval.branchNone hb hclear)
      have h := Eval.whileCons (k := (4 : Fin 5)) (by simp [hf]) hbody (Eval.whileNil (k := (4 : Fin 5)) (p := subtractBody) (by simp))
      have heq : subFinish s c = update s 4 [] := by
        ext k; fin_cases k <;> simp [subFinish,ha,hb,subtractWord,hc]
      exact ⟨7,by simp,by simpa [subtractLoop,heq] using h⟩
    | cons y b ih =>
      let u := subStep s c
      have hcd : u 3 = [borrowBit false y c] := by simp [u,subStep,ha,hb]
      have hflag : u 4 = [true] := by simp [u,subStep,hf]
      obtain ⟨t,ht,hr⟩ := ih u (borrowBit false y c) hcd hflag
        (by simp [u,subStep,ha]) (by simp [u,subStep,hb])
      have hd : Eval subtractDigit s u 12 := eval_subtractDigit s c hc
      have hbdy : Eval subtractBody s u 14 := by
        cases y with
        | false => exact Eval.branchNone ha (Eval.branchFalse hb hd)
        | true => exact Eval.branchNone ha (Eval.branchTrue hb hd)
      have heq : subFinish u (borrowBit false y c) = subFinish s c := by
        ext k; fin_cases k <;>
          simp [subFinish,u,subStep,ha,hb,subtractWord,List.reverse_cons,List.append_assoc]
      rw [heq] at hr
      refine ⟨15+t,?_,Eval.whileCons (by simp [hf]) hbdy hr⟩
      simp [List.length_cons] at *
      omega
  | cons x a ih =>
    let u := subStep s c
    have hcd : u 3 = [borrowBit x (b.headD false) c] := by simp [u,subStep,ha,hb]
    have hflag : u 4 = [true] := by simp [u,subStep,hf]
    obtain ⟨t,ht,hr⟩ := ih u (borrowBit x (b.headD false) c) hcd hflag
      b.tail (by simp [u,subStep,ha]) (by simp [u,subStep,hb])
    have hd : Eval subtractDigit s u 12 := eval_subtractDigit s c hc
    have hbdy : Eval subtractBody s u 13 := by
      cases x with
      | false => exact Eval.branchFalse ha hd
      | true => exact Eval.branchTrue ha hd
    have heq : subFinish u (borrowBit x (b.headD false) c) = subFinish s c := by
      ext k; fin_cases k <;>
        simp [subFinish,u,subStep,ha,hb,subtractWord,List.reverse_cons,List.append_assoc]
    rw [heq] at hr
    refine ⟨14+t,?_,Eval.whileCons (by simp [hf]) hbdy hr⟩
    have hlen : b.tail.length ≤ b.length := by cases b <;> simp
    simp only [List.length_cons]
    omega

/-- Subtract and compare, destructively. Output register 2 has the little-endian
fixed-width modular difference; singleton register 3 is exactly the comparison
bit (true iff the first number was smaller). -/
def subtract : Program (Fin 5) :=
  .seq (clear 2) (.seq (clear 3) (.seq (clear 4) (.seq (.push 3 false)
    (.seq (.push 4 true) (.seq subtractLoop (reverse 2 0))))))

lemma eval_subtract (s : Store (Fin 5)) :
    ∃ t ≤ 17*((s 0).length+(s 1).length)+2*(s 2).length+2*(s 3).length+2*(s 4).length+19,
      Eval subtract s
        (update (update (update (update (update s 0 (subtractWord (s 0) (s 1) false).1) 1 []) 2 [])
          3 [(subtractWord (s 0) (s 1) false).2]) 4 []) t := by
  let s₁ := update s 2 []
  let s₂ := update s₁ 3 []
  let s₃ := update s₂ 4 []
  let s₄ := update s₃ 3 [false]
  let s₅ := update s₄ 4 [true]
  obtain ⟨t,ht,hl⟩ := eval_subtractLoop s₅ false (by simp [s₅,s₄]) (by simp [s₅])
  have hr := eval_reverse (a := (2 : Fin 5)) (b := 0) (by decide) (subFinish s₅ false)
  have hp3 : Eval (Program.push 3 false) s₃ s₄ 1 := by simpa [s₄,s₃,s₂] using Eval.push (3 : Fin 5) false s₃
  have hp4 : Eval (Program.push 4 true) s₄ s₅ 1 := by simpa [s₅,s₄,s₃] using Eval.push (4 : Fin 5) true s₄
  have h := Eval.seq (eval_clear (2 : Fin 5) s) (Eval.seq (eval_clear (3 : Fin 5) s₁)
    (Eval.seq (eval_clear (4 : Fin 5) s₂) (Eval.seq hp3 (Eval.seq hp4 (Eval.seq hl hr)))))
  have heq : update (update (subFinish s₅ false) 2 []) 0
      (((subFinish s₅ false) 2).reverse++(subFinish s₅ false) 0) =
        update (update (update (update (update s 0 (subtractWord (s 0) (s 1) false).1) 1 []) 2 [])
          3 [(subtractWord (s 0) (s 1) false).2]) 4 [] := by
    ext k; fin_cases k <;> simp [subFinish,s₅,s₄,s₃,s₂,s₁]
  rw [heq] at h
  refine ⟨_,?_,h⟩
  have hlength := subtractWord_length (s 0) (s 1) false
  simp [s₅,s₄,s₃,s₂,s₁,subFinish] at *
  omega

end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage

lemma bitNat_le_one (x : Bool) : bitNat x ≤ 1 := by cases x <;> decide

def reduceWord (a b : List Bool) : List Bool × Bool :=
  let r := subtractWord a b false
  if r.2 then (normalizeWord a,false) else (normalizeWord r.1,true)

lemma normalize_length_of_lt (a : List Bool) (B : ℕ) (h : wordValue a < 2^B) :
    (normalizeWord a).length ≤ B := by
  rw [normalizeWord_length,Nat.size_le]
  exact h

lemma reduceWord_spec (a b : List Bool) (_hb : 0<wordValue b)
    (ha : wordValue a < 2*wordValue b) :
    wordValue (reduceWord a b).1 < wordValue b ∧
    wordValue (reduceWord a b).1+bitNat (reduceWord a b).2*wordValue b = wordValue a ∧
    (reduceWord a b).1.length ≤ b.length := by
  by_cases hl : wordValue a < wordValue b
  · have hc := (subtractWord_borrow a b).mpr hl
    simp only [reduceWord,hc,ite_true,normalizeWord_value,bitNat_false,zero_mul,add_zero,true_and]
    exact ⟨hl,normalize_length_of_lt a b.length (hl.trans (wordValue_lt b))⟩
  · obtain ⟨hc,hv⟩ := subtractWord_nonnegative (Nat.le_of_not_gt hl)
    have hs : wordValue (subtractWord a b false).1 < wordValue b := by omega
    simp only [reduceWord,hc,Bool.false_eq_true,ite_false,normalizeWord_value]
    refine ⟨hs,?_,normalize_length_of_lt _ _ (hs.trans (wordValue_lt b))⟩
    simp only [bitNat,ite_true,one_mul]
    omega

/-- Long division, scanning the original numerator most-significant-bit first.
The quotient and remainder registers remain ordinary little-endian words. -/
def divideDigits (b : List Bool) : List Bool → List Bool → List Bool → List Bool × List Bool
  | [],r,q => (r,q)
  | x::l,r,q =>
    let v := reduceWord (x::r) b
    divideDigits b l v.1 (v.2::q)

lemma divideDigits_spec (b l r q : List Bool) (hb : 0<wordValue b) (hr : wordValue r<wordValue b) :
    wordValue (divideDigits b l r q).1 < wordValue b ∧
    wordValue (divideDigits b l r q).2*wordValue b+wordValue (divideDigits b l r q).1 =
      (wordValue q*wordValue b+wordValue r)*2^l.length+wordValue l.reverse ∧
    (divideDigits b l r q).2.length = q.length+l.length ∧
    (divideDigits b l r q).1.length ≤ max r.length b.length := by
  induction l generalizing r q with
  | nil => simp [divideDigits,hr]
  | cons x l ih =>
    have hx := bitNat_le_one x
    have hc : wordValue (x::r) < 2*wordValue b := by rw [wordValue_bit]; omega
    obtain ⟨hv,he,hlen⟩ := reduceWord_spec (x::r) b hb hc
    obtain ⟨hv',he',hq',hl'⟩ := ih (reduceWord (x::r) b).1 ((reduceWord (x::r) b).2::q) hv
    refine ⟨hv',?_,?_,?_⟩
    · rw [wordValue_bit] at he he'
      simp only [divideDigits,List.length_cons]
      rw [he',List.reverse_cons,wordValue_append,wordValue_bit,wordValue_nil,mul_zero,add_zero,List.length_reverse]
      simp only [pow_succ]
      linear_combination (2^l.length)*he
    · simpa [divideDigits,List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hq'
    · exact hl'.trans (max_le (hlen.trans (Nat.le_max_right _ _)) (Nat.le_max_right _ _))

lemma divideDigits_quotient_remainder (a b : List Bool) (hb : 0<wordValue b) :
    wordValue (divideDigits b a.reverse [] []).1 = wordValue a % wordValue b ∧
    wordValue (divideDigits b a.reverse [] []).2 = wordValue a / wordValue b := by
  obtain ⟨hr,he,_,_⟩ := divideDigits_spec b a.reverse [] [] hb (by simpa [wordValue] using hb)
  simp [wordValue] at he
  have hm := congrArg (fun k => k % wordValue b) he
  simp [Nat.add_mod,Nat.mod_eq_of_lt hr] at hm
  refine ⟨hm,?_⟩
  symm
  exact Nat.div_eq_of_lt_le (by omega) (by nlinarith only [he,hr])

end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function
variable {K L : Type} [DecidableEq K] [DecidableEq L]

def Program.rename (f : K → L) : Program K → Program L
  | .skip => .skip
  | .push k b => .push (f k) b
  | .drop k => .drop (f k)
  | .transfer a b => .transfer (f a) (f b)
  | .seq a b => .seq (a.rename f) (b.rename f)
  | .branch k a b c => .branch (f k) (a.rename f) (b.rename f) (c.rename f)
  | .loop k a => .loop (f k) (a.rename f)

lemma extend_update_store (f : K → L) (hf : Injective f) (s : Store K) (S : Store L)
    (k : K) (w : List Bool) :
    extend f (update s k w) S = update (extend f s S) (f k) w := by
  classical
  funext l
  by_cases h : ∃ a, f a = l
  · obtain ⟨a,rfl⟩ := h
    by_cases ha : a=k
    · subst a; simp [hf.extend_apply]
    · have hfa : f a ≠ f k := fun h => ha (hf h)
      simp [hf.extend_apply,ha,hfa]
  · have hfk : l ≠ f k := fun he => h ⟨k,he.symm⟩
    simp [extend_apply' _ _ _ h,hfk]

lemma extend_transfer_store (f : K → L) (hf : Injective f) (s : Store K) (S : Store L)
    (a b : K) :
    extend f (transfer a b s) S = transfer (f a) (f b) (extend f s S) := by
  classical
  simp only [transfer,hf.extend_apply]
  cases he : (s a).head? with
  | none => rfl
  | some x =>
    rw [extend_update_store f hf,extend_update_store f hf]
    congr 1
    rw [←extend_update_store f hf,hf.extend_apply]

/-- Uniform register allocation: renaming injectively never changes time and
preserves every register outside its finite image. -/
theorem Eval.rename {p : Program K} {s v : Store K} {t : ℕ} (h : Eval p s v t)
    (f : K → L) (hf : Injective f) (S : Store L) :
    Eval (p.rename f) (extend f s S) (extend f v S) t := by
  classical
  induction h with
  | skip s => exact Eval.skip _
  | push k b s =>
    simpa [Program.rename,extend_update_store f hf,hf.extend_apply] using
      Eval.push (f k) b (extend f s S)
  | drop k s =>
    simpa [Program.rename,extend_update_store f hf,hf.extend_apply] using
      Eval.drop (f k) (extend f s S)
  | transfer a b s =>
    simpa [Program.rename,extend_transfer_store f hf] using Eval.transfer (f a) (f b) (extend f s S)
  | seq h1 h2 ih1 ih2 => exact Eval.seq ih1 ih2
  | branchNone he hh ih => exact Eval.branchNone (by simpa only [hf.extend_apply] using he) ih
  | branchFalse he hh ih => exact Eval.branchFalse (by simpa only [hf.extend_apply] using he) ih
  | branchTrue he hh ih => exact Eval.branchTrue (by simpa only [hf.extend_apply] using he) ih
  | whileNil he => exact Eval.whileNil (by simpa only [hf.extend_apply] using he)
  | whileCons he h1 h2 ih1 ih2 => exact Eval.whileCons (by simpa only [hf.extend_apply] using he) ih1 ih2

lemma extend_pull_store {K L : Type} [DecidableEq K] [DecidableEq L]
  (f : K → L) (hf : Function.Injective f) (S : RationalHitting.StackLanguage.Store L) :
  Function.extend f (fun k => S (f k)) S = S := by
  classical
  funext l
  by_cases h : ∃ a, f a = l
  · obtain ⟨a,rfl⟩ := h; exact hf.extend_apply ..
  · exact extend_apply' _ _ _ h

lemma eval_rename_from (f : K → L) (hf : Injective f) (S : Store L)
    {p : Program K} {v : Store K} {t : ℕ} (h : Eval p (fun k => S (f k)) v t) :
    Eval (p.rename f) S (extend f v S) t := by
  simpa only [extend_pull_store f hf S] using h.rename f hf S

end RationalHitting.StackLanguage

end OAI
end

-- SOURCE OAI.Computability.RationalHitting.BinaryGcd
section


namespace OAI

namespace RationalHitting.StackLanguage
open Function

def subEmbed : Fin 5 ↪ Fin 10 := Fin.castAddEmb 5

def subtract10 : Program (Fin 10) := subtract.rename subEmbed

lemma eval_subtract10 (s : Store (Fin 10)) :
    ∃ t ≤ 17*((s 0).length+(s 1).length)+2*(s 2).length+2*(s 3).length+2*(s 4).length+19,
      Eval subtract10 s
        (update (update (update (update (update s 0 (subtractWord (s 0) (s 1) false).1) 1 []) 2 [])
          3 [(subtractWord (s 0) (s 1) false).2]) 4 []) t := by
  obtain ⟨t,ht,he⟩ := eval_subtract (fun k : Fin 5 => s (subEmbed k))
  have hh := eval_rename_from subEmbed subEmbed.injective s he
  refine ⟨t,ht,?_⟩
  have h0 : subEmbed 0 = 0 := by decide
  have h1 : subEmbed 1 = 1 := by decide
  have h2 : subEmbed 2 = 2 := by decide
  have h3 : subEmbed 3 = 3 := by decide
  have h4 : subEmbed 4 = 4 := by decide
  simpa only [subtract10,h0,h1,h2,h3,h4,extend_update_store subEmbed subEmbed.injective,
    extend_pull_store subEmbed subEmbed.injective] using hh

def reducePick : Program (Fin 10) :=
  .branch 3 .skip (.push 7 true) (.seq (copy 8 0 9) (.push 7 false))

lemma eval_reducePick (s : Store (Fin 10)) (c : Bool) (hc : s 3 = [c]) (h9 : s 9 = []) :
    ∃ t ≤ 7*(s 8).length+2*(s 0).length+10,
      Eval reducePick s
        (update (update s 0 (if c then s 8 else s 0)) 7 ((!c)::s 7)) t := by
  cases c with
  | false =>
    refine ⟨2,by omega,?_⟩
    simpa [reducePick] using (Eval.branchFalse (p := Program.skip)
      (r := Program.seq (copy 8 0 9) (.push 7 false)) hc (Eval.push (7 : Fin 10) true s))
  | true =>
    let u := update (update s 0 (s 8)) 9 []
    have hc' := eval_copy (a := (8 : Fin 10)) (b := 0) (tmp := 9) (by decide) (by decide) (by decide) s
    have hp : Eval (Program.push 7 false) u (update u 7 (false::s 7)) 1 := by
      simpa [u] using Eval.push (7 : Fin 10) false u
    have hh := Eval.branchTrue (p := Program.skip) (q := Program.push 7 true) hc (Eval.seq hc' hp)
    have heq : update u 7 (false::s 7) = update (update s 0 (s 8)) 7 (false::s 7) := by
      funext k; by_cases hk0 : k=0 <;> by_cases hk7 : k=7 <;> by_cases hk9 : k=9 <;> simp_all [u]
    rw [heq] at hh
    refine ⟨7*(s 8).length+2*(s 0).length+10,le_refl _,?_⟩
    convert hh using 1 <;> simp [reducePick,h9,Nat.add_comm] ; omega

def reduceOnce : Program (Fin 10) :=
  .seq (copy 0 8 9) (.seq (copy 5 1 9) (.seq subtract10 (.seq reducePick
    (.seq (normalize 0 2 4) (.seq (clear 3) (clear 8))))))

def divScratch (s : Store (Fin 10)) : Prop :=
  s 1 = [] ∧ s 2 = [] ∧ s 3 = [] ∧ s 4 = [] ∧ s 8 = [] ∧ s 9 = []

lemma eval_reduceOnce (s : Store (Fin 10)) (hs : divScratch s) :
    ∃ t ≤ 100*((s 0).length+(s 5).length+1),
      Eval reduceOnce s (update (update s 0 (reduceWord (s 0) (s 5)).1)
        7 ((reduceWord (s 0) (s 5)).2::s 7)) t := by
  obtain ⟨h1,h2,h3,h4,h8,h9⟩ := hs
  let s₁ := update (update s 8 (s 0)) 9 []
  let s₂ := update (update s₁ 1 (s 5)) 9 []
  have hc0 : Eval (copy 0 8 9) s s₁ (7*(s 0).length+7) := by
    simpa [s₁,h8,h9] using eval_copy (a := (0 : Fin 10)) (b := 8) (tmp := 9) (by decide) (by decide) (by decide) s
  have hc5 : Eval (copy 5 1 9) s₁ s₂ (7*(s 5).length+7) := by
    simpa [s₂,s₁,h1] using eval_copy (a := (5 : Fin 10)) (b := 1) (tmp := 9) (by decide) (by decide) (by decide) s₁
  obtain ⟨t,ht,hd⟩ := eval_subtract10 s₂
  let r := subtractWord (s 0) (s 5) false
  let s₃ := update (update (update (update (update s₂ 0 r.1) 1 []) 2 []) 3 [r.2]) 4 []
  have hd' : Eval subtract10 s₂ s₃ t := by simpa [s₃,r,s₂,s₁] using hd
  obtain ⟨u,hu,hp⟩ := eval_reducePick s₃ r.2 (by simp [s₃]) (by simp [s₃,s₂])
  let s₄ := update (update s₃ 0 (if r.2 then s 0 else r.1)) 7 ((!r.2)::s 7)
  have hp' : Eval reducePick s₃ s₄ u := by simpa [s₄,s₃,s₂,s₁] using hp
  obtain ⟨v,hv,hn⟩ := eval_normalize (a := (0 : Fin 10)) (tmp := 2) (flag := 4)
    (by decide) (by decide) (by decide) s₄
  let s₅ := update (update (update s₄ 0 (normalizeWord (s₄ 0))) 2 []) 4 []
  have hn' : Eval (normalize 0 2 4) s₄ s₅ v := hn
  let s₆ := update s₅ 3 []
  have hclear3 : Eval (clear 3) s₅ s₆ 3 := by simpa [s₆,s₅,s₄,s₃] using eval_clear (3 : Fin 10) s₅
  have hclear8 : Eval (clear 8) s₆ (update s₆ 8 []) (2*(s 0).length+1) := by
    simpa [s₆,s₅,s₄,s₃,s₂,s₁] using eval_clear (8 : Fin 10) s₆
  have heval := Eval.seq hc0 (Eval.seq hc5 (Eval.seq hd' (Eval.seq hp' (Eval.seq hn' (Eval.seq hclear3 hclear8)))))
  have heq : update s₆ 8 [] = update (update s 0 (reduceWord (s 0) (s 5)).1)
      7 ((reduceWord (s 0) (s 5)).2::s 7) := by
    funext k
    cases hr : r.2 <;> dsimp [r] at hr <;> fin_cases k <;>
      simp [s₆,s₅,s₄,s₃,s₂,s₁,reduceWord,r,hr,h1,h2,h3,h4,h8,h9]
  rw [heq] at heval
  refine ⟨_,?_,heval⟩
  have hlen : r.1.length = max (s 0).length (s 5).length := subtractWord_length ..
  have hchosen : (if r.2 then s 0 else r.1).length ≤ (s 0).length+(s 5).length := by
    cases r.2 <;> simp [hlen]
  simp [s₂,s₁,h2,h3,h4] at ht
  simp [s₃,s₂,s₁] at hu
  simp [s₄,s₃] at hv
  omega

end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

@[simp] lemma wordValue_bits (n : ℕ) : wordValue n.bits=n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih =>
    rw [Nat.bits_append_bit _ _ hn]
    cases b <;> simp [wordValue,ih,Nat.bit] ; omega

/-- Remainder 0, denominator 5, unread MSD numerator 6, quotient 7. -/
def divBody : Program (Fin 10) :=
  readBit 6 fun x => .seq (.drop 6) (.seq (.push 0 x) reduceOnce)
def divLoop : Program (Fin 10) := .loop 6 divBody

lemma eval_divBody (s : Store (Fin 10)) (hs : divScratch s) (x : Bool) (l : List Bool)
    (h6 : s 6=x::l) :
    ∃ t ≤ 110*((s 0).length+(s 5).length+2),
      Eval divBody s (update (update (update s 6 l) 0 (reduceWord (x::s 0) (s 5)).1)
        7 ((reduceWord (x::s 0) (s 5)).2::s 7)) t := by
  let s₁ := update s 6 l
  let s₂ := update s₁ 0 (x::s 0)
  have hd : Eval (Program.drop 6) s s₁ 1 := by simpa [s₁,h6] using Eval.drop (6 : Fin 10) s
  have hp : Eval (Program.push 0 x) s₁ s₂ 1 := by simpa [s₂,s₁] using Eval.push (0 : Fin 10) x s₁
  have hs₂ : divScratch s₂ := by simpa [divScratch,s₂,s₁] using hs
  obtain ⟨t,ht,he⟩ := eval_reduceOnce s₂ hs₂
  have hh := eval_readBit 6 (fun x => Program.seq (.drop 6) (.seq (.push 0 x) reduceOnce)) s _ _
    (by simpa [h6] using Eval.seq hd (Eval.seq hp he))
  refine ⟨1+(2+(2+t)),?_,?_⟩
  · simp [s₂,s₁] at ht
    omega
  · simpa [divBody,s₂,s₁,update_idem] using hh

lemma eval_divLoop (s : Store (Fin 10)) (hs : divScratch s)
    (hb : 0<wordValue (s 5)) (hr : wordValue (s 0)<wordValue (s 5))
    (B : ℕ) (hB : (s 0).length ≤ B) (hbB : (s 5).length ≤ B) :
    ∃ t ≤ (s 6).length*(250*(B+1))+1,
      Eval divLoop s
        (update (update (update s 6 []) 0 (divideDigits (s 5) (s 6) (s 0) (s 7)).1)
          7 (divideDigits (s 5) (s 6) (s 0) (s 7)).2) t := by
  generalize h6 : s 6 = l
  induction l generalizing s with
  | nil =>
    have heq : update (update (update s 6 []) 0 (s 0)) 7 (s 7) = s := by
      funext k; by_cases hk6 : k=6 <;> by_cases hk0 : k=0 <;> by_cases hk7 : k=7 <;> simp_all
    refine ⟨1,by simp,?_⟩
    simpa only [divideDigits,heq,divLoop] using (Eval.whileNil (p := divBody) h6)
  | cons x l ih =>
    let r := reduceWord (x::s 0) (s 5)
    let u := update (update (update s 6 l) 0 r.1) 7 (r.2::s 7)
    have hc : wordValue (x::s 0) < 2*wordValue (s 5) := by
      have hx := bitNat_le_one x
      rw [wordValue_bit]; omega
    obtain ⟨hr',_,hlen⟩ := reduceWord_spec (x::s 0) (s 5) hb hc
    obtain ⟨t,ht,he⟩ := eval_divBody s hs x l h6
    have hs' : divScratch u := by simpa [divScratch,u] using hs
    obtain ⟨v,hv,hloop⟩ := ih u hs' (by simpa [u] using hb) (by simpa [u,r] using hr')
      (by simpa [u,r] using hlen.trans hbB) (by simpa [u] using hbB) (by simp [u])
    have h := Eval.whileCons (by simp [h6]) he hloop
    have heq : update (update (update u 6 []) 0 (divideDigits (u 5) l (u 0) (u 7)).1)
        7 (divideDigits (u 5) l (u 0) (u 7)).2 =
        update (update (update s 6 []) 0 (divideDigits (s 5) (x::l) (s 0) (s 7)).1)
        7 (divideDigits (s 5) (x::l) (s 0) (s 7)).2 := by
      funext k; by_cases hk6 : k=6 <;> by_cases hk0 : k=0 <;> by_cases hk7 : k=7 <;>
        simp_all [u,r,divideDigits]
    rw [heq] at h
    refine ⟨1+t+v,?_,h⟩
    simp only [List.length_cons]
    have hstep : 1+t ≤ 250*(B+1) := by omega
    nlinarith

/-- Binary division starts with numerator in 0 and denominator in 5.
The original denominator is retained; quotient is placed in 7, remainder in 0.
Every other register is cleared. -/
def divide : Program (Fin 10) :=
  .seq (reverse 0 6) (.seq divLoop (normalize 7 2 4))

lemma eval_divide (s : Store (Fin 10)) (hs : divScratch s) (h6 : s 6=[]) (h7 : s 7=[])
    (hb : 0<wordValue (s 5)) :
    ∃ t ≤ 300*((s 0).length+1)*((s 5).length+1)+30,
      Eval divide s (update (update s 0 (wordValue (s 0)%wordValue (s 5)).bits)
        7 (wordValue (s 0)/wordValue (s 5)).bits) t := by
  let u := update (update s 0 []) 6 (s 0).reverse
  have hre : Eval (reverse 0 6) s u (2*(s 0).length+1) := by
    simpa [u,h6] using eval_reverse (a := (0 : Fin 10)) (b := 6) (by decide) s
  have hu : divScratch u := by simpa [divScratch,u] using hs
  obtain ⟨t,ht,he⟩ := eval_divLoop u hu (by simpa [u] using hb)
    (by simpa [u,wordValue] using hb) (s 5).length (by simp [u]) (by simp [u])
  let r := divideDigits (s 5) (s 0).reverse [] []
  let v := update (update (update u 6 []) 0 r.1) 7 r.2
  have he' : Eval divLoop u v t := by simpa [v,r,u,h7] using he
  obtain ⟨w,hw,hn⟩ := eval_normalize (a := (7 : Fin 10)) (tmp := 2) (flag := 4)
    (by decide) (by decide) (by decide) v
  have h := Eval.seq hre (Eval.seq he' hn)
  obtain ⟨hr,hq⟩ := divideDigits_quotient_remainder (s 0) (s 5) hb
  have hrnorm : normalizeWord r.1 = r.1 := by
    -- Each nonempty digit loop ends in a normalized one-step remainder.
    have aux (b l a q : List Bool) (ha : normalizeWord a=a) :
        normalizeWord (divideDigits b l a q).1=(divideDigits b l a q).1 := by
      induction l generalizing a q with
      | nil => exact ha
      | cons x l ih =>
        apply ih
        cases hh : (subtractWord (x::a) b false).2 <;>
          simp [reduceWord,hh,normalizeWord_eq_bits]
    exact aux _ _ _ _ (by rfl)
  have hrbits : r.1=(wordValue (s 0)%wordValue (s 5)).bits := by
    rw [←hrnorm,normalizeWord_eq_bits]
    exact congrArg Nat.bits hr
  have h2 := hs.2.1
  have h4 := hs.2.2.2.1
  have heq : update (update (update v 7 (normalizeWord (v 7))) 2 []) 4 [] =
      update (update s 0 (wordValue (s 0)%wordValue (s 5)).bits)
        7 (wordValue (s 0)/wordValue (s 5)).bits := by
    funext k; by_cases hk0 : k=0 <;> by_cases hk7 : k=7 <;> by_cases hk2 : k=2 <;>
      by_cases hk4 : k=4 <;> by_cases hk6 : k=6 <;>
      simp_all [v,u,hrbits,normalizeWord_eq_bits,r]
  rw [heq] at h
  refine ⟨_,?_,h⟩
  obtain ⟨_,_,hlen,_⟩ := divideDigits_spec (s 5) (s 0).reverse [] [] hb (by simpa [wordValue] using hb)
  simp [v,u,h2,h4] at hw
  simp [u] at ht
  simp at hlen
  change r.2.length = (s 0).length at hlen
  rw [hlen] at hw
  nlinarith

end RationalHitting.StackLanguage

end OAI
end

-- SOURCE OAI.Computability.RationalHitting.BinaryFactorial
section


namespace OAI

namespace RationalHitting.StackLanguage
open Function

def gcdBody : Program (Fin 10) := .seq divide (.seq (copy 5 6 9)
  (.seq (copy 0 5 9) (.seq (copy 6 0 9) (.seq (clear 6) (clear 7)))))
def gcdLoop : Program (Fin 10) := .loop 5 gcdBody

def gcdScratch (s : Store (Fin 10)) : Prop := divScratch s ∧ s 6=[] ∧ s 7=[]

lemma eval_gcdBody (s : Store (Fin 10)) (hs : gcdScratch s) (hb : 0<wordValue (s 5))
    (B : ℕ) (h0 : (s 0).length ≤ B) (h5 : (s 5).length ≤ B) :
    ∃ t ≤ 500*(B+1)^2,
      Eval gcdBody s (update (update s 0 (s 5)) 5 (wordValue (s 0)%wordValue (s 5)).bits) t := by
  obtain ⟨hd,h6,h7⟩ := hs
  obtain ⟨t,ht,he⟩ := eval_divide s hd h6 h7 hb
  let r := (wordValue (s 0)%wordValue (s 5)).bits
  let q := (wordValue (s 0)/wordValue (s 5)).bits
  let u := update (update s 0 r) 7 q
  let v := update (update u 6 (s 5)) 9 []
  let w := update (update v 5 r) 9 []
  let z := update (update w 0 (s 5)) 9 []
  have h9 := hd.2.2.2.2.2
  have hc1 : Eval (copy 5 6 9) u v (7*(s 5).length+7) := by
    simpa [v,u,h6,h9] using eval_copy (a := (5 : Fin 10)) (b := 6) (tmp := 9)
      (by decide) (by decide) (by decide) u
  have hc2 : Eval (copy 0 5 9) v w (7*r.length+2*(s 5).length+7) := by
    simpa [w,v,u] using eval_copy (a := (0 : Fin 10)) (b := 5) (tmp := 9)
      (by decide) (by decide) (by decide) v
  have hc3 : Eval (copy 6 0 9) w z (7*(s 5).length+2*r.length+7) := by
    simpa [z,w,v,u] using eval_copy (a := (6 : Fin 10)) (b := 0) (tmp := 9)
      (by decide) (by decide) (by decide) w
  have hclear6 : Eval (clear 6) z (update z 6 []) (2*(s 5).length+1) := by
    simpa [z,w,v,u] using eval_clear (6 : Fin 10) z
  have hclear7 : Eval (clear 7) (update z 6 []) (update (update z 6 []) 7 []) (2*q.length+1) := by
    simpa [z,w,v,u] using eval_clear (7 : Fin 10) (update z 6 [])
  have h := Eval.seq he (Eval.seq hc1 (Eval.seq hc2 (Eval.seq hc3 (Eval.seq hclear6 hclear7))))
  have heq : update (update z 6 []) 7 [] = update (update s 0 (s 5)) 5 r := by
    funext k; fin_cases k <;> simp [z,w,v,u,h6,h7,h9]
  rw [heq] at h
  refine ⟨_,?_,h⟩
  have hrlen : r.length ≤ (s 5).length := by
    rw [Nat.size_eq_bits_len,Nat.size_le]
    exact (Nat.mod_lt _ hb).trans (wordValue_lt _)
  have hqlen : q.length ≤ (s 0).length := by
    rw [Nat.size_eq_bits_len,Nat.size_le]
    exact (Nat.div_le_self _ _).trans_lt (wordValue_lt _)
  have hmul := Nat.mul_le_mul (Nat.add_le_add_right h0 1) (Nat.add_le_add_right h5 1)
  nlinarith

/-- Euclid's product is halved at every ordered step. -/
lemma gcd_product_halving {a b : ℕ} (ha : 0<a) (hab : a≤b) :
    2*(a*(b%a)) ≤ a*b := by
  have hr := Nat.mod_lt b ha
  have hq : 1 ≤ b/a := (Nat.one_le_div_iff ha).mpr hab
  have hid := Nat.mod_add_div b a
  have hmul := Nat.mul_le_mul_left a hq
  have hhalf : 2*(b%a) ≤ b := by omega
  nlinarith

lemma eval_gcdLoop_ordered (f : ℕ) (s : Store (Fin 10)) (hs : gcdScratch s)
    (hcan0 : (wordValue (s 0)).bits=s 0) (hcan5 : (wordValue (s 5)).bits=s 5)
    (hab : wordValue (s 5)≤wordValue (s 0))
    (hf : wordValue (s 0)*wordValue (s 5)<2^f)
    (B : ℕ) (h0 : (s 0).length≤B) (h5 : (s 5).length≤B) :
    ∃ t ≤ f*(500*(B+1)^2+1)+1,
      Eval gcdLoop s (update (update s 0 (Nat.gcd (wordValue (s 0)) (wordValue (s 5))).bits) 5 []) t := by
  induction f generalizing s with
  | zero =>
    have hz : wordValue (s 5)=0 := by simp only [pow_zero] at hf; nlinarith
    have he5 : s 5=[] := by rw [←hcan5,hz]; rfl
    have heq : update (update s 0 (Nat.gcd (wordValue (s 0)) (wordValue (s 5))).bits) 5 []=s := by
      simp [hz,hcan0,←he5]
    refine ⟨1,by simp,?_⟩
    rw [heq]
    exact Eval.whileNil he5
  | succ f ih =>
    by_cases hz : wordValue (s 5)=0
    · have he5 : s 5=[] := by rw [←hcan5,hz]; rfl
      have heq : update (update s 0 (Nat.gcd (wordValue (s 0)) (wordValue (s 5))).bits) 5 []=s := by
        simp [hz,hcan0,←he5]
      refine ⟨1,by omega,?_⟩
      rw [heq]
      exact Eval.whileNil he5
    · have hb : 0<wordValue (s 5) := Nat.pos_of_ne_zero hz
      let u := update (update s 0 (s 5)) 5 (wordValue (s 0)%wordValue (s 5)).bits
      obtain ⟨t,ht,he⟩ := eval_gcdBody s hs hb B h0 h5
      have hu : gcdScratch u := by simpa [gcdScratch,divScratch,u] using hs
      have hu0 : (wordValue (u 0)).bits=u 0 := by simpa [u] using hcan5
      have hu5 : (wordValue (u 5)).bits=u 5 := by simp [u]
      have hule : wordValue (u 5)≤wordValue (u 0) := by simpa [u] using Nat.le_of_lt (Nat.mod_lt (wordValue (s 0)) hb)
      have huf : wordValue (u 0)*wordValue (u 5)<2^f := by
        have hh := gcd_product_halving hb hab
        simp only [pow_succ] at hf
        simp [u]
        nlinarith
      have hulen : (u 5).length≤B := by
        simp only [u,update_self]
        apply le_trans _ h5
        rw [Nat.size_eq_bits_len,Nat.size_le]
        exact (Nat.mod_lt _ hb).trans (wordValue_lt _)
      obtain ⟨v,hv,hl⟩ := ih u hu hu0 hu5 hule huf (by simpa [u] using h5) hulen
      have hnz : s 5≠[] := by intro hh; simp [hh] at hb
      have h := Eval.whileCons hnz he hl
      have hg : Nat.gcd (wordValue (s 5)) (wordValue (s 0)%wordValue (s 5)) =
          Nat.gcd (wordValue (s 0)) (wordValue (s 5)) := by
        calc _ = Nat.gcd (wordValue (s 0)%wordValue (s 5)) (wordValue (s 5)) := Nat.gcd_comm ..
             _ = Nat.gcd (wordValue (s 5)) (wordValue (s 0)) := (Nat.gcd_rec _ _).symm
             _ = _ := Nat.gcd_comm ..
      have heq : update (update u 0 (Nat.gcd (wordValue (u 0)) (wordValue (u 5))).bits) 5 [] =
          update (update s 0 (Nat.gcd (wordValue (s 0)) (wordValue (s 5))).bits) 5 [] := by
        simp [u,hg,update_idem,update_comm (show (0 : Fin 10) ≠ 5 by decide)]
      rw [heq] at h
      exact ⟨1+t+v,by nlinarith,h⟩


/-- No value-sized fuel: the compiler executes an ordinary while loop, and
Euclid's product-halving supplies a bound linear in the input bit lengths. -/
lemma eval_gcdLoop (s : Store (Fin 10)) (hs : gcdScratch s)
    (hcan0 : (wordValue (s 0)).bits=s 0) (hcan5 : (wordValue (s 5)).bits=s 5)
    (B : ℕ) (h0 : (s 0).length≤B) (h5 : (s 5).length≤B) :
    ∃ t ≤ (2*B+1)*(500*(B+1)^2+1)+1,
      Eval gcdLoop s (update (update s 0 (Nat.gcd (wordValue (s 0)) (wordValue (s 5))).bits) 5 []) t := by
  by_cases hz : wordValue (s 5)=0
  · have he5 : s 5=[] := by rw [←hcan5,hz]; rfl
    have heq : update (update s 0 (Nat.gcd (wordValue (s 0)) (wordValue (s 5))).bits) 5 []=s := by
      simp [hz,hcan0,←he5]
    refine ⟨1,by omega,?_⟩
    rw [heq]
    exact Eval.whileNil he5
  · have hb : 0<wordValue (s 5) := Nat.pos_of_ne_zero hz
    let u := update (update s 0 (s 5)) 5 (wordValue (s 0)%wordValue (s 5)).bits
    obtain ⟨t,ht,he⟩ := eval_gcdBody s hs hb B h0 h5
    have hu : gcdScratch u := by simpa [gcdScratch,divScratch,u] using hs
    have hu0 : (wordValue (u 0)).bits=u 0 := by simpa [u] using hcan5
    have hu5 : (wordValue (u 5)).bits=u 5 := by simp [u]
    have hule : wordValue (u 5)≤wordValue (u 0) := by simpa [u] using Nat.le_of_lt (Nat.mod_lt (wordValue (s 0)) hb)
    have hu0len : (u 0).length≤B := by simpa [u] using h5
    have hu5len : (u 5).length≤B := by
      simp only [u,update_self]
      apply le_trans _ h5
      rw [Nat.size_eq_bits_len,Nat.size_le]
      exact (Nat.mod_lt _ hb).trans (wordValue_lt _)
    have hf : wordValue (u 0)*wordValue (u 5)<2^(2*B) := by
      have hlt0 := (wordValue_lt (u 0)).trans_le (Nat.pow_le_pow_right (by decide) hu0len)
      have hlt5 := (wordValue_lt (u 5)).trans_le (Nat.pow_le_pow_right (by decide) hu5len)
      rw [two_mul,pow_add]
      exact mul_lt_mul'' hlt0 hlt5 (Nat.zero_le _) (Nat.zero_le _)
    obtain ⟨v,hv,hl⟩ := eval_gcdLoop_ordered (2*B) u hu hu0 hu5 hule hf B hu0len hu5len
    have hnz : s 5≠[] := by intro hh; simp [hh] at hb
    have h := Eval.whileCons hnz he hl
    have hg : Nat.gcd (wordValue (s 5)) (wordValue (s 0)%wordValue (s 5)) =
        Nat.gcd (wordValue (s 0)) (wordValue (s 5)) := by
      calc _ = Nat.gcd (wordValue (s 0)%wordValue (s 5)) (wordValue (s 5)) := Nat.gcd_comm ..
           _ = Nat.gcd (wordValue (s 5)) (wordValue (s 0)) := (Nat.gcd_rec _ _).symm
           _ = _ := Nat.gcd_comm ..
    have heq : update (update u 0 (Nat.gcd (wordValue (u 0)) (wordValue (u 5))).bits) 5 [] =
        update (update s 0 (Nat.gcd (wordValue (s 0)) (wordValue (s 5))).bits) 5 [] := by
      simp [u,hg,update_idem,update_comm (show (0 : Fin 10) ≠ 5 by decide)]
    rw [heq] at h
    exact ⟨1+t+v,by nlinarith,h⟩

end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

/-- Destructive exact binary quotient, retaining its positive denominator. -/
def quotient : Program (Fin 10) := .seq divide (.seq (copy 7 0 9) (clear 7))

lemma eval_quotient (s : Store (Fin 10)) (hs : gcdScratch s)
    (hb : 0<wordValue (s 5)) (B : ℕ) (h0 : (s 0).length≤B) (h5 : (s 5).length≤B) :
    ∃ t ≤ 400*(B+1)^2,
      Eval quotient s (update s 0 (wordValue (s 0)/wordValue (s 5)).bits) t := by
  obtain ⟨hd,h6,h7⟩ := hs
  obtain ⟨t,ht,he⟩ := eval_divide s hd h6 h7 hb
  let q := (wordValue (s 0)/wordValue (s 5)).bits
  let r := (wordValue (s 0)%wordValue (s 5)).bits
  let u := update (update s 0 r) 7 q
  let v := update (update u 0 q) 9 []
  have h9 := hd.2.2.2.2.2
  have hc : Eval (copy 7 0 9) u v (7*q.length+2*r.length+7) := by
    simpa [q,r,u,v,h9] using eval_copy (a := (7 : Fin 10)) (b := 0) (tmp := 9)
      (by decide) (by decide) (by decide) u
  have hz : Eval (clear 7) v (update s 0 q) (2*q.length+1) := by
    have hh := eval_clear (7 : Fin 10) v
    have heq : update v 7 []=update s 0 q := by
      funext k; fin_cases k <;> simp [v,u,h7,h9]
    rw [heq] at hh
    simpa [v,u] using hh
  have hbq : q.length≤B := by
    apply le_trans _ h0
    rw [Nat.size_eq_bits_len,Nat.size_le]
    exact (Nat.div_le_self _ _).trans_lt (wordValue_lt _)
  have hbr : r.length≤B := by
    apply le_trans _ h5
    rw [Nat.size_eq_bits_len,Nat.size_le]
    exact (Nat.mod_lt _ hb).trans (wordValue_lt _)
  refine ⟨_,?_,Eval.seq he (Eval.seq hc hz)⟩
  have hp := Nat.mul_le_mul h0 h5
  nlinarith

/-- Extra work registers for retaining numerator and denominator through Euclid. -/
def fractionArith : Fin 10 ↪ Fin 12 :=
  ⟨fun i => ⟨i.val,by omega⟩,by intro i j h; apply Fin.ext; exact congrArg (fun x : Fin 12 => x.val) h⟩

@[simp] lemma fractionArith_val (i : Fin 10) : (fractionArith i).val=i.val := rfl

def fractionScratch (s : Store (Fin 12)) : Prop :=
  ∀ k : Fin 10, k≠0 → k≠5 → s (fractionArith k)=[]

lemma fractionScratch_gcd (s : Store (Fin 12)) (hs : fractionScratch s) :
    gcdScratch (fun k => s (fractionArith k)) := by
  unfold gcdScratch divScratch
  exact ⟨⟨hs 1 (by decide) (by decide),hs 2 (by decide) (by decide),
    hs 3 (by decide) (by decide),hs 4 (by decide) (by decide),
    hs 8 (by decide) (by decide),hs 9 (by decide) (by decide)⟩,
    hs 6 (by decide) (by decide),hs 7 (by decide) (by decide)⟩

lemma eval_fractionGcd (s : Store (Fin 12)) (hs : fractionScratch s)
    (hcan0 : (wordValue (s 0)).bits=s 0) (hcan5 : (wordValue (s 5)).bits=s 5)
    (B : ℕ) (h0 : (s 0).length≤B) (h5 : (s 5).length≤B) :
    ∃ t ≤ (2*B+1)*(500*(B+1)^2+1)+1,
      Eval (gcdLoop.rename fractionArith) s
        (update (update s 0 (Nat.gcd (wordValue (s 0)) (wordValue (s 5))).bits) 5 []) t := by
  obtain ⟨t,ht,he⟩ := eval_gcdLoop (fun k => s (fractionArith k))
    (fractionScratch_gcd s hs) hcan0 hcan5 B h0 h5
  have hh := eval_rename_from fractionArith fractionArith.injective s he
  simp only [extend_update_store fractionArith fractionArith.injective,
    extend_pull_store fractionArith fractionArith.injective] at hh
  exact ⟨t,ht,hh⟩

lemma eval_fractionQuotient (s : Store (Fin 12)) (hs : fractionScratch s)
    (hb : 0<wordValue (s 5)) (B : ℕ) (h0 : (s 0).length≤B) (h5 : (s 5).length≤B) :
    ∃ t ≤ 400*(B+1)^2,
      Eval (quotient.rename fractionArith) s
        (update s 0 (wordValue (s 0)/wordValue (s 5)).bits) t := by
  obtain ⟨t,ht,he⟩ := eval_quotient (fun k => s (fractionArith k))
    (fractionScratch_gcd s hs) hb B h0 h5
  have hh := eval_rename_from fractionArith fractionArith.injective s he
  simp only [extend_update_store fractionArith fractionArith.injective,
    extend_pull_store fractionArith fractionArith.injective] at hh
  exact ⟨t,ht,hh⟩

lemma fractionScratch_update (s : Store (Fin 12)) (hs : fractionScratch s)
    (i : Fin 12) (hi : i = 0 ∨ i = 5 ∨ 10 ≤ i.val) (w : List Bool) :
    fractionScratch (update s i w) := by
  intro k h0 h5
  have hki : fractionArith k≠i := by
    rcases hi with rfl|rfl|hi
    · intro h; have hh := congrArg Fin.val h; apply h0; apply Fin.ext; exact hh
    · intro h; have hh := congrArg Fin.val h; apply h5; apply Fin.ext; exact hh
    · intro h; have hh := congrArg Fin.val h; simp only [fractionArith_val] at hh; omega
  simp [hki,hs k h0 h5]

end RationalHitting.StackLanguage

end OAI
end

-- SOURCE OAI.Computability.RationalHitting.BinaryBinomial
section


namespace OAI

namespace RationalHitting.StackLanguage
open Function

/-- Clean multiplication interface used by the finite rising-product loop. -/
def multiplyClean : Program (Fin 8) :=
  .seq multiply (.seq (clear 0) (.seq (copy 2 0 7) (clear 2)))

lemma eval_multiplyClean (s : Store (Fin 8)) (hf : ∀ k : Fin 8, 2≤k.val → s k=[])
    (B : ℕ) (ha : (s 0).length≤B) (hb : (s 1).length≤B) :
    ∃ t≤200*(B+1)^4, Eval multiplyClean s
      (update (update s 0 (wordValue (s 0)*wordValue (s 1)).bits) 1 []) t := by
  obtain ⟨t,ht,hm⟩ := eval_multiply s (hf 2 (by decide)) (fun k hk => hf k (by omega))
  let A := wordValue (s 0)
  let D := wordValue (s 1)
  let u := update (update (update s 0 (List.replicate (s 1).length false++s 0)) 1 []) 2 (A*D).bits
  let v := update u 0 []
  let z := update v 0 (A*D).bits
  have h1 : Eval (clear 0) u v (2*((s 1).length+(s 0).length)+1) := by
    simpa [u,v] using eval_clear (0 : Fin 8) u
  have h2 : Eval (copy 2 0 7) v z (7*(A*D).bits.length+7) := by
    have hh := eval_copy (a:=(2 : Fin 8)) (b:=0) (tmp:=7) (by decide) (by decide) (by decide) v
    have he : update (update v 0 (v 2)) 7 []=z := by
      funext k; fin_cases k <;> simp [u,v,z,hf 7 (by decide)]
    rw [he] at hh
    simpa [u,v,hf 7 (by decide)] using hh
  have h3 := eval_clear (2 : Fin 8) z
  have he : update z 2 []=update (update s 0 (A*D).bits) 1 [] := by
    funext k; fin_cases k <;> simp [z,v,u,hf 2 (by decide)]
  rw [he] at h3
  have hm' : Eval multiply s u t := hm
  have h := Eval.seq hm' (Eval.seq h1 (Eval.seq h2 h3))
  refine ⟨_,?_,h⟩
  have hp : (A*D).bits.length≤2*B := (product_bits_length (s 0) (s 1)).trans (by omega)
  simp [z,v,u] at *
  have h₀ : (s 0).length+(s 1).length≤2*B := by omega
  have h₁ : (s 1).length*((s 0).length+(s 1).length)≤2*B^2 := by nlinarith
  have h₂ : ((s 0).length+(s 1).length)*(7*((s 1).length*((s 0).length+(s 1).length))+34)≤
      2*B*(14*B^2+34) := Nat.mul_le_mul h₀ (by omega)
  have h₃ := Nat.mul_le_mul hb (Nat.add_le_add_right h₂ 23)
  nlinarith only [ht,hp,h₀,h₁,h₃,Nat.zero_le (B^2),Nat.zero_le (B^3)]

def factorMul : Fin 8 ↪ Fin 10 := ⟨fun k => ⟨k.val,by omega⟩,by intro i j h; exact Fin.ext (show i.val=j.val from congrArg (fun k : Fin 10 => k.val) h)⟩

def factorialScratch (s : Store (Fin 10)) : Prop :=
  ∀ k : Fin 10, 1≤k.val → k.val<8 → s k=[]

lemma eval_factorMul (s : Store (Fin 10)) (hf : ∀ k : Fin 10, 2≤k.val → k.val<8 → s k=[])
    (B : ℕ) (ha : (s 0).length≤B) (hb : (s 1).length≤B) :
    ∃ t≤200*(B+1)^4, Eval (multiplyClean.rename factorMul) s
      (update (update s 0 (wordValue (s 0)*wordValue (s 1)).bits) 1 []) t := by
  obtain ⟨t,ht,he⟩ := eval_multiplyClean (fun k => s (factorMul k))
    (fun k hk => hf (factorMul k) hk (by exact k.isLt)) B ha hb
  have hh := eval_rename_from factorMul factorMul.injective s he
  have hx : extend factorMul (update (update (fun k => s (factorMul k)) 0
      (wordValue (s 0)*wordValue (s 1)).bits) 1 []) s =
      update (update s 0 (wordValue (s 0)*wordValue (s 1)).bits) 1 [] := by
    simp only [extend_update_store _ factorMul.injective,extend_pull_store _ factorMul.injective]
    rfl
  change Eval (multiplyClean.rename factorMul) s
    (extend factorMul (update (update (fun k => s (factorMul k)) 0
      (wordValue (s 0)*wordValue (s 1)).bits) 1 []) s) t at hh
  rw [hx] at hh
  exact ⟨t,ht,hh⟩

/-- One rising-product step: multiply accumulator by the copied current index,
advance the binary index, and drop one symbol of the unary loop counter. -/
def factorialBody : Program (Fin 10) :=
  .seq (copy 8 1 7) (.seq (multiplyClean.rename factorMul)
    (.seq (increment 8 5 6) (.drop 9)))

lemma eval_factorialBody (s : Store (Fin 10)) (hf : factorialScratch s)
    (B : ℕ) (h0 : (s 0).length≤B) (h8 : (s 8).length≤B) :
    ∃ t≤300*(B+1)^4, Eval factorialBody s
      (update (update (update s 0 (wordValue (s 0)*wordValue (s 8)).bits)
        8 (incrementWord (s 8))) 9 (s 9).tail) t := by
  let u := update s 1 (s 8)
  let v := update s 0 (wordValue (s 0)*wordValue (s 8)).bits
  let z := update v 8 (incrementWord (s 8))
  have h1 : Eval (copy 8 1 7) s u (7*(s 8).length+7) := by
    have hh := eval_copy (a:=(8 : Fin 10)) (b:=1) (tmp:=7) (by decide) (by decide) (by decide) s
    have he : update (update s 1 (s 8)) 7 []=u := by
      funext k; fin_cases k <;> simp [u,hf 7 (by decide) (by decide)]
    rw [he] at hh
    simpa [hf 1 (by decide) (by decide),hf 7 (by decide) (by decide)] using hh
  obtain ⟨t,ht,hh⟩ := eval_factorMul u (by
    intro k hk hk'; have h := hf k (by omega) hk'; simp [u,show k≠1 by omega,h])
    B (by simpa [u] using h0) (by simpa [u] using h8)
  have he : update (update u 0 (wordValue (u 0)*wordValue (u 1)).bits) 1 []=v := by
    funext k; fin_cases k <;> simp [v,u,hf 1 (by decide) (by decide)]
  rw [he] at hh
  obtain ⟨t',ht',hi⟩ := eval_increment (a:=(8 : Fin 10)) (tmp:=5) (flag:=6)
    (by decide) (by decide) (by decide) v
  have he' : update (update (update v 8 (incrementWord (v 8))) 5 []) 6 []=z := by
    funext k; fin_cases k <;> simp [z,v,hf 5 (by decide) (by decide),hf 6 (by decide) (by decide)]
  rw [he'] at hi
  have hd : Eval (Program.drop 9) z (update z 9 (s 9).tail) 1 := by
    simpa [z,v] using Eval.drop (9 : Fin 10) z
  have hs := Eval.seq h1 (Eval.seq hh (Eval.seq hi hd))
  refine ⟨_,?_,hs⟩
  simp [v,hf 5 (by decide) (by decide),hf 6 (by decide) (by decide)] at ht'
  nlinarith only [ht,ht',h8,Nat.zero_le (B^2),Nat.zero_le (B^3)]

end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

@[simp] lemma factorial_wordValue_bits (n : ℕ) : wordValue n.bits=n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih =>
    rw [Nat.bits_append_bit _ _ hn]
    cases b <;> simp [wordValue,ih,Nat.bit] ; omega

def factorialLoop : Program (Fin 10) := .loop 9 factorialBody

/-- Rising products, with a unary iteration budget obtained from the input.
No scalar factorial operation occurs in this fixed finite program. -/
lemma eval_factorialLoop (n L : ℕ) (s : Store (Fin 10))
    (hf : factorialScratch s) (hcan : (wordValue (s 0)).bits=s 0)
    (hn : (s 9).length=n)
    (hp : (s 0).length+n*((s 8).length+n)≤L)
    (hi : (s 8).length+n≤L) :
    ∃ t≤n*(300*(L+1)^4+1)+1, ∃ v,
      Eval factorialLoop s v t ∧
      v 0 = (wordValue (s 0)*(wordValue (s 8)).ascFactorial n).bits ∧
      wordValue (v 8)=wordValue (s 8)+n ∧ v 9=[] ∧ factorialScratch v ∧
      (v 8).length≤(s 8).length+n := by
  induction n generalizing s with
  | zero =>
    have hz : s 9=[] := List.length_eq_zero_iff.mp hn
    exact ⟨1,by simp,s,Eval.whileNil hz,by simpa using hcan.symm,by simp,hz,hf,by simp⟩
  | succ n ih =>
    let u := update (update (update s 0 (wordValue (s 0)*wordValue (s 8)).bits)
      8 (incrementWord (s 8))) 9 (s 9).tail
    obtain ⟨t,ht,he⟩ := eval_factorialBody s hf L (by omega) (by omega)
    have hu : factorialScratch u := by
      intro k hk hk'; simpa [u,show k≠0 by omega,show k≠8 by omega,show k≠9 by omega]
        using hf k hk hk'
    have hc : (wordValue (u 0)).bits=u 0 := by simp [u]
    have hcnt : (u 9).length=n := by simp [u,List.length_tail,hn]
    have hlen0 : (u 0).length≤(s 0).length+(s 8).length := by
      simpa [u] using product_bits_length (s 0) (s 8)
    have hlen8 : (u 8).length≤(s 8).length+1 := by
      simpa [u] using incrementWord_length (s 8)
    have hpot : (u 0).length+n*((u 8).length+n)≤L := by nlinarith
    have hidx : (u 8).length+n≤L := by omega
    obtain ⟨w,hw,v,hv,hv0,hv8,hv9,hvf,hvl⟩ := ih u hu hc hcnt hpot hidx
    have hstep : Eval factorialBody s u t := he
    have hne : s 9≠[] := by intro h; simp [h] at hn
    refine ⟨1+t+w,by nlinarith,v,Eval.whileCons hne hstep hv,?_,?_,hv9,hvf,?_⟩
    · have hasc := Nat.ascFactorial_mul_ascFactorial (wordValue (s 8)) 1 n
      have hid : wordValue (s 8)*(wordValue (s 8)+1).ascFactorial n =
          (wordValue (s 8)).ascFactorial (n+1) := by
        simpa [Nat.ascFactorial_succ,Nat.add_comm] using hasc
      simpa [u,Nat.mul_assoc,hid] using hv0
    · simpa [u,Nat.add_assoc,Nat.add_comm] using hv8
    · omega

/-- Ordinary factorial on unary n, including zero, with polynomial bit cost.
The two binary registers initially contain 1; no computed value is an input. -/
theorem eval_factorial (n : ℕ) (s : Store (Fin 10))
    (hf : factorialScratch s) (h0 : s 0=[true]) (h8 : s 8=[true])
    (h9 : (s 9).length=n) :
    ∃ t≤n*(300*(1+n*(1+n)+1)^4+1)+1, ∃ v,
      Eval factorialLoop s v t ∧ v 0=n.factorial.bits ∧
      wordValue (v 8)=n+1 ∧ v 9=[] ∧ factorialScratch v := by
  obtain ⟨t,ht,v,hv,hv0,hv8,hv9,hvf,hvl⟩ :=
    eval_factorialLoop n (1+n*(1+n)) s hf (by simp [h0,wordValue]) h9
      (by simp [h0,h8]) (by simp [h8]; nlinarith)
  exact ⟨t,ht,v,hv,by simpa [h0,h8,wordValue,Nat.one_ascFactorial] using hv0,
    by simpa [h8,wordValue,Nat.add_comm] using hv8,hv9,hvf⟩

end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

lemma factorial_bits_length (n : ℕ) : n.factorial.bits.length≤1+n*(n+1) := by
  have hbits (k : ℕ) : k.bits.length≤k := by
    rw [Nat.size_eq_bits_len,Nat.size_le]
    induction k with
    | zero => decide
    | succ k ih => simp only [pow_succ]; nlinarith
  induction n with
  | zero => decide
  | succ n ih =>
    have hm := product_bits_length (n+1).bits n.factorial.bits
    simp only [factorial_wordValue_bits,←Nat.factorial_succ] at hm
    have hn := hbits (n+1)
    nlinarith

/-- Factorial with clean local registers: only the unary counter and output
register are changed. This is the binary subroutine for the Taylor binomials. -/
def factorialCore : Program (Fin 10) :=
  .seq (.push 0 true) (.seq (.push 8 true) (.seq factorialLoop (clear 8)))

lemma eval_factorialCore (s : Store (Fin 10))
    (hs : ∀ k : Fin 10, k.val<9 → s k=[]) :
    ∃ t≤(s 9).length*(300*(1+(s 9).length*(1+(s 9).length)+1)^4+1)+2*(s 9).length+10,
    Eval factorialCore s (update (update s 0 (s 9).length.factorial.bits) 9 []) t := by
  let u := update s 0 [true]
  let v := update u 8 [true]
  have h1 : Eval (Program.push 0 true) s u 1 := by simpa [u,hs 0 (by decide)] using Eval.push (0 : Fin 10) true s
  have h2 : Eval (Program.push 8 true) u v 1 := by simpa [v,u,hs 8 (by decide)] using Eval.push (8 : Fin 10) true u
  have hf : factorialScratch v := by
    intro k hk hk'; simp [v,u,show k≠0 by omega,show k≠8 by omega,hs k (by omega)]
  obtain ⟨t,ht,z,hz,hz0,hz8,hz9,hzf,hzl⟩ := eval_factorialLoop (s 9).length
    (1+(s 9).length*(1+(s 9).length)) v hf (by simp [v,u,wordValue])
    (by simp [v,u]) (by simp [v,u]) (by simp [v,u];nlinarith)
  have hz0' : z 0=(s 9).length.factorial.bits := by
    simpa [v,u,wordValue,Nat.one_ascFactorial] using hz0
  have h3 := eval_clear (8 : Fin 10) z
  have heq : update z 8 []=update (update s 0 (s 9).length.factorial.bits) 9 [] := by
    funext k; fin_cases k <;> simp [hz0',hz9,hzf 1 (by decide) (by decide),hzf 2 (by decide) (by decide),
      hzf 3 (by decide) (by decide),hzf 4 (by decide) (by decide),hzf 5 (by decide) (by decide),
      hzf 6 (by decide) (by decide),hzf 7 (by decide) (by decide),hs 1 (by decide),hs 2 (by decide),
      hs 3 (by decide),hs 4 (by decide),hs 5 (by decide),hs 6 (by decide),hs 7 (by decide),hs 8 (by decide)]
  rw [heq] at h3
  have hh := Eval.seq h1 (Eval.seq h2 (Eval.seq hz h3))
  refine ⟨_,?_,hh⟩
  simp [v,u] at ht hzl
  omega

end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function
variable {K : Type} [DecidableEq K]

def unaryDiffBody (a b flag : K) : Program K :=
  .branch a (.seq (.drop b) (.push flag true))
    (.seq (.drop a) (.drop b)) (.seq (.drop a) (.drop b))
def unaryDiff (a b flag : K) : Program K := .loop b (unaryDiffBody a b flag)

/-- Variable-length subtraction of unary loop counters. The leftover flag is
nonempty exactly when the second counter exceeded the first. -/
theorem eval_unaryDiff {a b flag : K} (hab : a≠b) (haf : a≠flag) (hbf : b≠flag)
    (s : Store K) :
    Eval (unaryDiff a b flag) s
      (update (update (update s a ((s a).drop (s b).length)) b [])
        flag (List.replicate ((s b).length-(s a).length) true++s flag))
      (5*(s b).length+1) := by
  generalize he : s b=w
  induction w generalizing s with
  | nil =>
    have heq : update (update (update s a (s a)) b []) flag (s flag)=s := by
      simp [←he]
    simp only [List.length_nil,List.drop_zero,Nat.zero_sub,List.replicate_zero,List.nil_append,
      Nat.mul_zero,Nat.zero_add,heq]
    exact Eval.whileNil he
  | cons x w ih =>
    cases ha : s a with
    | nil =>
      let u := update (update s b w) flag (true::s flag)
      have h1 : Eval (Program.drop b) s (update s b w) 1 := by
        simpa [he] using Eval.drop b s
      have h2 : Eval (Program.push flag true) (update s b w) u 1 := by
        simpa [u,Ne.symm hbf] using Eval.push flag true (update s b w)
      have hb : Eval (unaryDiffBody a b flag) s u 4 := Eval.branchNone ha (Eval.seq h1 h2)
      have hu : u b=w := by simp [u,hbf]
      have hl := ih u hu
      have hh := Eval.whileCons (by simp [he]) hb hl
      have heq : update (update (update u a ((u a).drop w.length)) b [])
          flag (List.replicate (w.length-(u a).length) true++u flag) =
          update (update (update s a ((s a).drop (x::w).length)) b [])
          flag (List.replicate ((x::w).length-(s a).length) true++s flag) := by
        funext k; by_cases hk : k=a <;> by_cases hk' : k=b <;> by_cases hk'' : k=flag <;>
          simp_all [u,List.replicate_add,List.append_assoc]
      rw [heq] at hh
      convert hh using 1 <;> simp [unaryDiff,ha] ; ring
    | cons y v =>
      let u := update (update s a v) b w
      have h1 : Eval (Program.drop a) s (update s a v) 1 := by simpa [ha] using Eval.drop a s
      have h2 : Eval (Program.drop b) (update s a v) u 1 := by
        simpa [u,Ne.symm hab,he] using Eval.drop b (update s a v)
      have hb : Eval (unaryDiffBody a b flag) s u 4 := by
        cases y
        · exact Eval.branchFalse ha (Eval.seq h1 h2)
        · exact Eval.branchTrue ha (Eval.seq h1 h2)
      have hu : u b=w := by simp [u]
      have hl := ih u hu
      have hh := Eval.whileCons (by simp [he]) hb hl
      have heq : update (update (update u a ((u a).drop w.length)) b [])
          flag (List.replicate (w.length-(u a).length) true++u flag) =
          update (update (update s a ((s a).drop (x::w).length)) b [])
          flag (List.replicate ((x::w).length-(s a).length) true++s flag) := by
        funext k; by_cases hk : k=a <;> by_cases hk' : k=b <;> by_cases hk'' : k=flag <;>
          simp_all [u]
      rw [heq] at hh
      convert hh using 1 <;> simp [unaryDiff,ha] ; ring

end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage.Binomial
open Function

def arith : Fin 10 ↪ Fin 18 := ⟨fun k => ⟨k.val,by omega⟩,by
  intro i j h; exact Fin.ext (show i.val=j.val from congrArg (fun k : Fin 18 => k.val) h)⟩

def lowEmpty (s : Store (Fin 18)) : Prop := ∀ k : Fin 18, k.val<10 → s k=[]
def factorialCost (n : ℕ) : ℕ := n*(300*(1+n*(1+n)+1)^4+1)+2*n+10

def factorBlock (a b : Fin 18) : Program (Fin 18) :=
  .seq (copy a 9 17) (.seq (factorialCore.rename arith) (.seq (copy 0 b 17) (clear 0)))

def factorCost (n b : ℕ) : ℕ := factorialCost n+7*n+9*(1+n*(n+1))+2*b+20

lemma eval_factorBlock (a b : Fin 18) (ha : 10≤a.val) (hb : 10≤b.val)
    (ha17 : a≠17) (hb17 : b≠17) (s : Store (Fin 18)) (hs : lowEmpty s) (h17 : s 17=[]) :
    ∃ t≤factorCost (s a).length (s b).length,
      Eval (factorBlock a b) s (update s b (s a).length.factorial.bits) t := by
  have ha9 : a≠9 := by omega
  have hb0 : b≠0 := by omega
  let n := (s a).length
  let f := n.factorial.bits
  let u := update s 9 (s a)
  let v := update s 0 f
  let w := update v b f
  have e1 : Eval (copy a 9 17) s u (7*n+7) := by
    have hh := eval_copy (a:=a) (b:=9) (tmp:=17) ha9 ha17 (by decide) s
    have hx : update (update s 9 (s a)) 17 []=u := by
      funext k; by_cases h9 : k=9 <;> by_cases h17k : k=17 <;> simp_all [u]
    rw [hx] at hh
    simpa [n,hs 9 (by decide),h17] using hh
  obtain ⟨t,ht,he⟩ := eval_factorialCore (fun k => u (arith k)) (by
    intro k hk
    have ha9 : arith k≠9 := by intro hh; have hv:=congrArg (fun k : Fin 18 => k.val) hh; change k.val=9 at hv; omega
    simpa [u,ha9] using hs (arith k) (by change k.val<10;omega))
  have he' := eval_rename_from arith arith.injective u he
  have hx : extend arith (update (update (fun k => u (arith k)) 0
      (u (arith 9)).length.factorial.bits) 9 []) u = v := by
    simp only [extend_update_store _ arith.injective,extend_pull_store _ arith.injective]
    change update (update u 0 (u 9).length.factorial.bits) 9 []=v
    funext k; by_cases h0 : k=0 <;> by_cases h9 : k=9 <;> simp_all [u,v,f,n,hs 9 (by decide)]
  rw [hx] at he'
  have e2 : Eval (factorialCore.rename arith) u v t := he'
  have e3 : Eval (copy 0 b 17) v w (7*f.length+2*(s b).length+7) := by
    have hh := eval_copy (a:=(0 : Fin 18)) (b:=b) (tmp:=17) (Ne.symm hb0) (by decide) hb17 v
    have hx : update (update v b (v 0)) 17 []=w := by
      funext k; by_cases h0 : k=0 <;> by_cases hbk : k=b <;>
        by_cases h17k : k=17 <;> simp_all [v,w]
    rw [hx] at hh
    simpa [v,h17,hb0] using hh
  have e4 := eval_clear (0 : Fin 18) w
  have hx' : update w 0 []=update s b f := by
    funext k; by_cases h0 : k=0 <;> by_cases hbk : k=b <;> simp_all [w,v,hs 0 (by decide)]
  rw [hx'] at e4
  have hh := Eval.seq e1 (Eval.seq e2 (Eval.seq e3 e4))
  refine ⟨_,?_,hh⟩
  change t≤factorialCost n at ht
  have hfl : f.length ≤ 1+n*(n+1) := factorial_bits_length n
  simp only [w,update_of_ne (Ne.symm hb0),v,update_self]
  change _≤factorCost n (s b).length
  unfold factorCost
  omega

end RationalHitting.StackLanguage.Binomial

namespace RationalHitting.StackLanguage.Binomial
open Function

def input (n k : ℕ) : Store (Fin 18) :=
  update (update (fun _ => []) 14 (List.replicate n true)) 15 (List.replicate k true)
def prepared (n k : ℕ) : Store (Fin 18) :=
  update (update (input n k) 12 (List.replicate (n-k) true)) 13 (List.replicate (k-n) true)

def prepare : Program (Fin 18) :=
  .seq (copy 14 12 17) (.seq (copy 15 16 17) (unaryDiff 12 16 13))

lemma eval_prepare (n k : ℕ) : Eval prepare (input n k) (prepared n k) (7*n+12*k+17) := by
  let s := input n k
  let u := update s 12 (List.replicate n true)
  let v := update u 16 (List.replicate k true)
  have h1 := eval_copy (a:=(14 : Fin 18)) (b:=12) (tmp:=17) (by decide) (by decide) (by decide) s
  have he1 : update (update s 12 (s 14)) 17 []=u := by
    funext j; fin_cases j <;> simp [s,u,input]
  rw [he1] at h1
  have e1 : Eval (copy 14 12 17) s u (7*n+7) := by simpa [s,input] using h1
  have h2 := eval_copy (a:=(15 : Fin 18)) (b:=16) (tmp:=17) (by decide) (by decide) (by decide) u
  have he2 : update (update u 16 (u 15)) 17 []=v := by
    funext j; fin_cases j <;> simp [v,u,s,input]
  rw [he2] at h2
  have e2 : Eval (copy 15 16 17) u v (7*k+7) := by simpa [u,s,input] using h2
  have h3 := eval_unaryDiff (a:=(12 : Fin 18)) (b:=16) (flag:=13) (by decide) (by decide) (by decide) v
  have he3 : update (update (update v 12 ((v 12).drop (v 16).length)) 16 []) 13
      (List.replicate ((v 16).length-(v 12).length) true++v 13)=prepared n k := by
    funext j; fin_cases j <;> simp [prepared,v,u,s,input]
  rw [he3] at h3
  have e3 : Eval (unaryDiff 12 16 13) v (prepared n k) (5*k+1) := by simpa [v,u,s,input] using h3
  convert Eval.seq e1 (Eval.seq e2 e3) using 1 <;> first |rfl |omega

lemma lowEmpty_input (n k : ℕ) : lowEmpty (input n k) := by
  intro j hj
  simp [input,show j≠14 by omega,show j≠15 by omega]
lemma lowEmpty_update (s : Store (Fin 18)) (hs : lowEmpty s) (j : Fin 18) (hj : 10≤j.val) (w : List Bool) :
    lowEmpty (update s j w) := by
  intro i hi
  simpa [show i≠j by intro he;subst j;omega] using hs i hi
lemma lowEmpty_prepared (n k : ℕ) : lowEmpty (prepared n k) :=
  lowEmpty_update _ (lowEmpty_update _ (lowEmpty_input n k) 12 (by decide) _) 13 (by decide) _

end RationalHitting.StackLanguage.Binomial

end OAI
end

-- SOURCE OAI.Computability.RationalHitting.DenseRecords
section


namespace OAI

namespace RationalHitting.StackLanguage
open Function

/-- Self-delimiting word records (distinct from the final output encoding). -/
def codeWord : List Bool → List Bool
  | [] => [true]
  | b::w => false::b::codeWord w

@[simp] theorem codeWord_length (w : List Bool) : (codeWord w).length = 2*w.length+1 := by
  induction w <;> simp_all [codeWord] ; omega

def pairWord (w : List Bool) : List Bool := w.flatMap (fun b => [false,b])
@[simp] lemma pairWord_nil : pairWord [] = [] := rfl
@[simp] lemma pairWord_cons (b : Bool) (w : List Bool) :
    pairWord (b::w) = false::b::pairWord w := rfl
@[simp] lemma pairWord_append (u v : List Bool) : pairWord (u++v) = pairWord u++pairWord v := by
  simp [pairWord]
lemma codeWord_pair (w : List Bool) : codeWord w = pairWord w++[true] := by
  induction w <;> simp_all [codeWord]

def packLoop (a b : Fin 3) : Program (Fin 3) :=
  .loop a (.seq (.transfer a b) (.push b false))

lemma eval_packLoop (a b : Fin 3) (hab : a ≠ b) (s : Store (Fin 3)) :
    Eval (packLoop a b) s (update (update s a []) b (pairWord (s a).reverse++s b))
      (4*(s a).length+1) := by
  generalize he : s a = w
  induction w generalizing s with
  | nil =>
    have hh : update (update s a []) b (s b) = s := by
      funext k; by_cases hka : k=a <;> by_cases hkb : k=b <;> simp_all
    simpa [packLoop,he,hh] using
      (Eval.whileNil (p := Program.seq (.transfer a b) (.push b false)) he)
  | cons x w ih =>
    let u := update (update s a w) b (x::s b)
    let v := update u b (false::x::s b)
    have h1 : Eval (Program.transfer a b) s u 1 := by
      simpa [u,transfer_cons hab s x w he] using Eval.transfer a b s
    have h2 : Eval (Program.push b false) u v 1 := by simpa [u,v] using Eval.push b false u
    have h3 := ih v (by simp [v,u,hab])
    have hh := Eval.whileCons (by simp [he]) (Eval.seq h1 h2) h3
    have heq : update (update v a []) b (pairWord w.reverse++v b) =
        update (update s a []) b (pairWord (x::w).reverse++s b) := by
      funext k; by_cases hka : k=a <;> by_cases hkb : k=b <;>
        simp_all [v,u,List.reverse_cons,List.append_assoc]
    rw [heq] at hh
    convert hh using 1 <;> simp [packLoop] ; omega

/-- Consume a binary word, prepending one encoded reversed record. -/
def packRecord : Program (Fin 3) := .seq (.push 1 true) (packLoop 0 1)

lemma eval_packRecord (s : Store (Fin 3)) :
    Eval packRecord s (update (update s 0 []) 1 (codeWord (s 0).reverse++s 1))
      (4*(s 0).length+3) := by
  have h1 := Eval.push (1 : Fin 3) true s
  have h2 := eval_packLoop 0 1 (by decide) (update s 1 (true::s 1))
  have hh := Eval.seq h1 h2
  have heq : update (update (update s 1 (true::s 1)) 0 []) 1
      (pairWord (s 0).reverse++true::s 1) =
      update (update s 0 []) 1 (codeWord (s 0).reverse++s 1) := by
    funext k; by_cases h0 : k=0 <;> by_cases h1 : k=1 <;>
      simp_all [codeWord_pair,List.append_assoc]
  simp only [update_of_ne (by decide : (0 : Fin 3) ≠ 1),update_self,heq] at hh
  convert hh using 1 <;> simp [packRecord] ; omega

def unpackBody : Program (Fin 3) :=
  .branch 0 (.drop 2) (.seq (.drop 0) (.transfer 0 1)) (.seq (.drop 0) (.drop 2))

lemma eval_unpackLoop (w tail : List Bool) (s : Store (Fin 3))
    (h0 : s 0 = codeWord w++tail) (h2 : s 2 = [true]) :
    Eval (Program.loop 2 unpackBody) s
      (update (update (update s 0 tail) 1 (w.reverse++s 1)) 2 []) (5*w.length+6) := by
  induction w generalizing s with
  | nil =>
    let u := update s 0 tail
    let v := update u 2 []
    have h01 : s 0 = true::tail := by simpa [codeWord] using h0
    have hd0 : Eval (Program.drop 0) s u 1 := by simpa [u,h01] using Eval.drop (0 : Fin 3) s
    have hd2 : Eval (Program.drop 2) u v 1 := by simpa [v,u,h2] using Eval.drop (2 : Fin 3) u
    have hb : Eval unpackBody s v 4 := Eval.branchTrue h01 (Eval.seq hd0 hd2)
    have hnil := Eval.whileNil (p:=unpackBody) (by simp [v] : v 2 = [])
    have hh := Eval.whileCons (by simp [h2]) hb hnil
    have heq : v = update (update (update s 0 tail) 1 (([] : List Bool).reverse++s 1)) 2 [] := by
      funext k; fin_cases k <;> simp [v,u]
    simpa [heq] using hh
  | cons b w ih =>
    let u := update s 0 (b::codeWord w++tail)
    let v := update (update u 0 (codeWord w++tail)) 1 (b::s 1)
    have h01 : s 0 = false::b::codeWord w++tail := by simpa [codeWord] using h0
    have hd : Eval (Program.drop 0) s u 1 := by simpa [u,h01] using Eval.drop (0 : Fin 3) s
    have ht : Eval (Program.transfer 0 1) u v 1 := by
      have ht := Eval.transfer (0 : Fin 3) 1 u
      rw [transfer_cons (by decide : (0 : Fin 3) ≠ 1) u b (codeWord w++tail) (by simp [u])] at ht
      simpa [v,u] using ht
    have hb : Eval unpackBody s v 4 := Eval.branchFalse h01 (Eval.seq hd ht)
    have hi := ih v (by simp [v]) (by simp [v,u,h2])
    have hh := Eval.whileCons (by simp [h2]) hb hi
    have heq : update (update (update v 0 tail) 1 (w.reverse++v 1)) 2 [] =
        update (update (update s 0 tail) 1 ((b::w).reverse++s 1)) 2 [] := by
      funext k; fin_cases k <;> simp [v,u,List.reverse_cons,List.append_assoc]
    rw [heq] at hh
    convert hh using 1 ; simp ; omega

/-- Remove one self-delimiting record; produce its reversed binary word. -/
def unpackRecord : Program (Fin 3) := .seq (.push 2 true) (.loop 2 unpackBody)

lemma eval_unpackRecord (w tail : List Bool) (s : Store (Fin 3))
    (h0 : s 0 = codeWord w++tail) (h2 : s 2 = []) :
    Eval unpackRecord s
      (update (update (update s 0 tail) 1 (w.reverse++s 1)) 2 []) (5*w.length+8) := by
  have h1 := Eval.push (2 : Fin 3) true s
  have h2' := eval_unpackLoop w tail (update s 2 [true]) (by simp [h0]) (by simp)
  have hh := Eval.seq h1 (by simpa [h2] using h2')
  have heq : update (update (update (update s 2 [true]) 0 tail) 1 (w.reverse++s 1)) 2 [] =
      update (update (update s 0 tail) 1 (w.reverse++s 1)) 2 [] := by
    funext k; fin_cases k <;> simp
  simp only [heq] at hh
  convert hh using 1 <;> simp [unpackRecord] ; omega

end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

/-- Dense serialized arrays of variable-width binary records. -/
def codeArray (ws : List (List Bool)) : List Bool := ws.flatMap codeWord
@[simp] lemma codeArray_nil : codeArray [] = [] := rfl
@[simp] lemma codeArray_cons (w : List Bool) (ws : List (List Bool)) :
    codeArray (w::ws) = codeWord w++codeArray ws := rfl
@[simp] lemma codeArray_append (u v : List (List Bool)) :
    codeArray (u++v) = codeArray u++codeArray v := by simp [codeArray]

lemma codeArray_nonempty (w : List Bool) (ws : List (List Bool)) : codeArray (w::ws) ≠ [] := by
  have := codeWord_length w
  intro h
  have hl := congrArg List.length h
  simp only [codeArray_cons,List.length_append,List.length_nil] at hl
  omega

def unpackMove : Fin 3 ↪ Fin 4 := ⟨![0,2,3],by decide⟩
def packMove : Fin 3 ↪ Fin 4 := ⟨![2,1,3],by decide⟩
def recordMove : Program (Fin 4) :=
  .seq (unpackRecord.rename unpackMove) (packRecord.rename packMove)

lemma eval_recordMove (w tail : List Bool) (s : Store (Fin 4))
    (h0 : s 0 = codeWord w++tail) (h2 : s 2 = []) (h3 : s 3 = []) :
    Eval recordMove s (update (update s 0 tail) 1 (codeWord w++s 1)) (9*w.length+12) := by
  have h1 := eval_rename_from unpackMove unpackMove.injective s
    (eval_unpackRecord w tail (fun k => s (unpackMove k)) h0 h3)
  let u := update (update (update s 0 tail) 2 w.reverse) 3 []
  have hu : Eval (unpackRecord.rename unpackMove) s u (5*w.length+8) := by
    simp only [extend_update_store unpackMove unpackMove.injective,
      extend_pull_store unpackMove unpackMove.injective] at h1
    simpa [unpackMove,u,h2] using h1
  have h2' := eval_rename_from packMove packMove.injective u
    (eval_packRecord (fun k => u (packMove k)))
  have hv : Eval (packRecord.rename packMove) u
      (update (update s 0 tail) 1 (codeWord w++s 1)) (4*w.length+3) := by
    simp only [extend_update_store packMove packMove.injective,
      extend_pull_store packMove packMove.injective] at h2'
    have heq : extend packMove
        (update (update (fun k => u (packMove k)) 0 []) 1
          (codeWord (u (packMove 0)).reverse++u (packMove 1))) u =
        update (update s 0 tail) 1 (codeWord w++s 1) := by
      simp only [extend_update_store packMove packMove.injective,
        extend_pull_store packMove packMove.injective]
      funext k; fin_cases k <;> simp [u,packMove,h2,h3]
    -- Frame every register not allocated to the three-register packer.
    have hv' : update (update u (packMove 0) []) (packMove 1)
        (codeWord (u (packMove 0)).reverse++u (packMove 1)) =
        update (update s 0 tail) 1 (codeWord w++s 1) := by
      funext k; fin_cases k <;> simp [u,packMove,h2,h3]
    rw [hv'] at h2'
    simpa [u,packMove] using h2'
  have hh := Eval.seq hu hv
  convert hh using 1 <;> first | rfl | omega

lemma eval_recordMove_rename {K : Type} [DecidableEq K] (f : Fin 4 ↪ K)
    (w tail : List Bool) (s : Store K)
    (h0 : s (f 0) = codeWord w++tail) (h2 : s (f 2) = []) (h3 : s (f 3) = []) :
    Eval (recordMove.rename f) s
      (update (update s (f 0) tail) (f 1) (codeWord w++s (f 1))) (9*w.length+12) := by
  have hh := eval_rename_from f f.injective s
    (eval_recordMove w tail (fun k => s (f k)) h0 h2 h3)
  simpa only [extend_update_store f f.injective,extend_pull_store f f.injective] using hh

def arrayForward : Fin 4 ↪ Fin 8 := ⟨![0,1,2,3],by decide⟩
def arrayBackward : Fin 4 ↪ Fin 8 := ⟨![1,0,2,3],by decide⟩
def scanBody : Program (Fin 8) := .seq (recordMove.rename arrayForward) (.drop 4)
def scan : Program (Fin 8) := .loop 4 scanBody

/-- Number of real finite-stack macrosteps for scanning a given prefix. -/
def scanCost (ws : List (List Bool)) : ℕ :=
  (ws.map (fun w => 9*w.length+15)).sum+1

lemma eval_scan (pre : List (List Bool)) (tail : List Bool) (s : Store (Fin 8))
    (h0 : s 0 = codeArray pre++tail) (h4 : s 4 = List.replicate pre.length true)
    (h2 : s 2 = []) (h3 : s 3 = []) :
    Eval scan s (update (update (update s 0 tail) 1 (codeArray pre.reverse++s 1)) 4 [])
      (scanCost pre) := by
  induction pre generalizing s with
  | nil =>
    have hs : update (update (update s 0 tail) 1 (codeArray ([] : List (List Bool)).reverse++s 1)) 4 [] = s := by
      funext k; by_cases h0k : k=0 <;> by_cases h1k : k=1 <;> by_cases h4k : k=4 <;>
        simp_all
    simp only [List.reverse_nil,codeArray_nil,List.nil_append] at hs
    simpa [scan,scanCost,h4,hs] using (Eval.whileNil (p:=scanBody) (by simpa using h4))
  | cons w pre ih =>
    let u := update (update s 0 (codeArray pre++tail)) 1 (codeWord w++s 1)
    let v := update u 4 (List.replicate pre.length true)
    have hm : Eval (recordMove.rename arrayForward) s u (9*w.length+12) := by
      simpa [u,arrayForward] using eval_recordMove_rename arrayForward w (codeArray pre++tail) s
        (by simpa [arrayForward,List.append_assoc] using h0) h2 h3
    have hd : Eval (Program.drop 4) u v 1 := by simpa [u,v,h4] using Eval.drop (4 : Fin 8) u
    have hi := ih v (by simp [v,u]) (by simp [v]) (by simp [v,u,h2]) (by simp [v,u,h3])
    have hh := Eval.whileCons (by simp [h4]) (Eval.seq hm hd) hi
    have heq : update (update (update v 0 tail) 1 (codeArray pre.reverse++v 1)) 4 [] =
        update (update (update s 0 tail) 1 (codeArray (w::pre).reverse++s 1)) 4 [] := by
      funext k; by_cases h0k : k=0 <;> by_cases h1k : k=1 <;> by_cases h4k : k=4 <;>
        simp_all [v,u,List.reverse_cons,List.append_assoc]
    rw [heq] at hh
    convert hh using 1 <;> simp [scan,scanCost,scanBody] ; omega

lemma scanCost_bound (ws : List (List Bool)) :
    scanCost ws ≤ 15*(codeArray ws).length+1 := by
  induction ws with
  | nil => simp [scanCost]
  | cons w ws ih => simp only [scanCost,List.map_cons,List.sum_cons,codeArray_cons,List.length_append,
      codeWord_length] at *; nlinarith

end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

def restore : Program (Fin 8) := .loop 1 (recordMove.rename arrayBackward)
def restoreCost (ws : List (List Bool)) : ℕ :=
  (ws.map (fun w => 9*w.length+13)).sum+1

lemma eval_restore (ws : List (List Bool)) (s : Store (Fin 8))
    (h1 : s 1 = codeArray ws) (h2 : s 2 = []) (h3 : s 3 = []) :
    Eval restore s (update (update s 1 []) 0 (codeArray ws.reverse++s 0)) (restoreCost ws) := by
  induction ws generalizing s with
  | nil =>
    have hs : update (update s 1 []) 0 (s 0) = s := by
      funext k; by_cases h0k : k=0 <;> by_cases h1k : k=1 <;> simp_all
    simpa [restore,restoreCost,h1,hs] using
      (Eval.whileNil (p:=recordMove.rename arrayBackward) (by simpa using h1))
  | cons w ws ih =>
    let u := update (update s 1 (codeArray ws)) 0 (codeWord w++s 0)
    have hm : Eval (recordMove.rename arrayBackward) s u (9*w.length+12) := by
      simpa [u,arrayBackward] using eval_recordMove_rename arrayBackward w (codeArray ws) s h1 h2 h3
    have hi := ih u (by simp [u]) (by simp [u,h2]) (by simp [u,h3])
    have hh := Eval.whileCons (by rw [h1]; exact codeArray_nonempty w ws) hm hi
    have heq : update (update u 1 []) 0 (codeArray ws.reverse++u 0) =
        update (update s 1 []) 0 (codeArray (w::ws).reverse++s 0) := by
      funext k; by_cases h0k : k=0 <;> by_cases h1k : k=1 <;>
        simp_all [u,List.reverse_cons,List.append_assoc]
    rw [heq] at hh
    convert hh using 1 <;> simp [restore,restoreCost] ; omega

lemma restoreCost_bound (ws : List (List Bool)) :
    restoreCost ws ≤ 13*(codeArray ws).length+1 := by
  induction ws with
  | nil => simp [restoreCost]
  | cons w ws ih => simp only [restoreCost,List.map_cons,List.sum_cons,codeArray_cons,List.length_append,
      codeWord_length] at *; nlinarith

@[simp] lemma codeArray_reverse_length (ws : List (List Bool)) :
    (codeArray ws.reverse).length = (codeArray ws).length := by
  simp [codeArray,List.length_flatMap]

def peekUnpack : Fin 3 ↪ Fin 8 := ⟨![0,2,3],by decide⟩
def peekPack : Fin 3 ↪ Fin 8 := ⟨![2,0,3],by decide⟩
def peekRecord : Program (Fin 8) :=
  .seq (unpackRecord.rename peekUnpack) (.seq (copy 2 6 7)
    (.seq (packRecord.rename peekPack) (reverse 6 5)))

lemma eval_peekRecord (w tail : List Bool) (s : Store (Fin 8))
    (h0 : s 0 = codeWord w++tail) (h2 : s 2 = []) (h3 : s 3 = [])
    (h5 : s 5 = []) (h6 : s 6 = []) (h7 : s 7 = []) :
    Eval peekRecord s (update s 5 w) (18*w.length+22) := by
  let u := update (update (update s 0 tail) 2 w.reverse) 3 []
  let v := update (update u 6 w.reverse) 7 []
  let z := update (update v 2 []) 0 (codeWord w++tail)
  have h1 := eval_rename_from peekUnpack peekUnpack.injective s
    (eval_unpackRecord w tail (fun k => s (peekUnpack k)) h0 h3)
  have hu : Eval (unpackRecord.rename peekUnpack) s u (5*w.length+8) := by
    simp only [extend_update_store peekUnpack peekUnpack.injective,
      extend_pull_store peekUnpack peekUnpack.injective] at h1
    simpa [peekUnpack,u,h2] using h1
  have hv : Eval (copy 2 6 7) u v (7*w.length+7) := by
    simpa [v,u,h6,h7] using eval_copy (a := (2 : Fin 8)) (b := 6) (tmp := 7)
      (by decide) (by decide) (by decide) u
  have h3' := eval_rename_from peekPack peekPack.injective v
    (eval_packRecord (fun k => v (peekPack k)))
  have hz : Eval (packRecord.rename peekPack) v z (4*w.length+3) := by
    simp only [extend_update_store peekPack peekPack.injective,
      extend_pull_store peekPack peekPack.injective] at h3'
    simpa [peekPack,z,v,u] using h3'
  have h4 := eval_reverse (a := (6 : Fin 8)) (b := 5) (by decide) z
  have hfinal : update (update z 6 []) 5 ((z 6).reverse++z 5) = update s 5 w := by
    funext k; fin_cases k <;> simp [z,v,u,h0,h2,h3,h5,h6,h7]
  rw [hfinal] at h4
  have hh := Eval.seq hu (Eval.seq hv (Eval.seq hz h4))
  convert hh using 1 <;> simp [peekRecord,z,v,u] ; omega

/-- Indexed read. Register 4 is a unary index; register 0 is a serialized
array and is restored byte-for-byte. Register 5 receives the exact binary word. -/
def arrayRead : Program (Fin 8) := .seq scan (.seq peekRecord restore)

theorem eval_arrayRead (pre post : List (List Bool)) (w : List Bool) (s : Store (Fin 8))
    (h0 : s 0 = codeArray (pre++w::post)) (h1 : s 1 = [])
    (h2 : s 2 = []) (h3 : s 3 = []) (h4 : s 4 = List.replicate pre.length true)
    (h5 : s 5 = []) (h6 : s 6 = []) (h7 : s 7 = []) :
    ∃ t ≤ 50*(s 0).length+30,
      Eval arrayRead s (update (update s 4 []) 5 w) t := by
  let tail := codeArray (w::post)
  let u := update (update (update s 0 tail) 1 (codeArray pre.reverse)) 4 []
  let v := update u 5 w
  have hu : Eval scan s u (scanCost pre) := by
    simpa [u,h1] using eval_scan pre tail s (by simpa [tail] using h0) h4 h2 h3
  have hv : Eval peekRecord u v (18*w.length+22) := by
    apply eval_peekRecord w (codeArray post) u <;> simp [u,tail,h2,h3,h5,h6,h7]
  have hz := eval_restore pre.reverse v (by simp [v,u]) (by simp [v,u,h2]) (by simp [v,u,h3])
  have hfinal : update (update v 1 []) 0 (codeArray pre.reverse.reverse++v 0) =
      update (update s 4 []) 5 w := by
    funext k; fin_cases k <;> simp [v,u,tail,h0,h1]
  rw [hfinal] at hz
  have hh := Eval.seq hu (Eval.seq hv hz)
  refine ⟨_,?_,hh⟩
  have hs := scanCost_bound pre
  have hr := restoreCost_bound pre.reverse
  simp only [codeArray_reverse_length] at hr
  rw [h0]
  simp only [codeArray_append,codeArray_cons,List.length_append,codeWord_length]
  omega

end RationalHitting.StackLanguage

end OAI
end

-- SOURCE OAI.Computability.RationalHitting.SignedBinary
section


namespace OAI

namespace RationalHitting.StackLanguage
open Function

/-- Replace the front variable-width record, consuming the replacement in 5. -/
def replaceRecord : Program (Fin 8) :=
  .seq (unpackRecord.rename peekUnpack) (.seq (clear 2)
    (.seq (reverse 5 2) (packRecord.rename peekPack)))

lemma eval_replaceRecord (old new tail : List Bool) (s : Store (Fin 8))
    (h0 : s 0 = codeWord old++tail) (h2 : s 2 = []) (h3 : s 3 = [])
    (h5 : s 5 = new) :
    Eval replaceRecord s (update (update s 0 (codeWord new++tail)) 5 [])
      (7*old.length+6*new.length+16) := by
  let u := update (update (update s 0 tail) 2 old.reverse) 3 []
  let v := update u 2 []
  let z := update (update v 5 []) 2 new.reverse
  have h1 := eval_rename_from peekUnpack peekUnpack.injective s
    (eval_unpackRecord old tail (fun k => s (peekUnpack k)) h0 h3)
  have hu : Eval (unpackRecord.rename peekUnpack) s u (5*old.length+8) := by
    simp only [extend_update_store peekUnpack peekUnpack.injective,
      extend_pull_store peekUnpack peekUnpack.injective] at h1
    simpa [peekUnpack,u,h2] using h1
  have hv : Eval (clear 2) u v (2*old.length+1) := by
    simpa [u,v] using eval_clear (2 : Fin 8) u
  have hz : Eval (reverse 5 2) v z (2*new.length+1) := by
    simpa [v,u,z,h5] using eval_reverse (a := (5 : Fin 8)) (b := 2) (by decide) v
  have h4 := eval_rename_from peekPack peekPack.injective z
    (eval_packRecord (fun k => z (peekPack k)))
  simp only [extend_update_store peekPack peekPack.injective,
    extend_pull_store peekPack peekPack.injective] at h4
  have heq : update (update z (peekPack 0) []) (peekPack 1)
      (codeWord (z (peekPack 0)).reverse++z (peekPack 1)) =
      update (update s 0 (codeWord new++tail)) 5 [] := by
    funext k; fin_cases k <;> simp [z,v,u,peekPack,h2,h3]
  rw [heq] at h4
  have hh := Eval.seq hu (Eval.seq hv (Eval.seq hz h4))
  convert hh using 1 <;> simp [replaceRecord,z,v,u,peekPack] ; omega

/-- Indexed overwrite with no fixed cell width or numerical oracle. -/
def arrayWrite : Program (Fin 8) := .seq scan (.seq replaceRecord restore)

theorem eval_arrayWrite (pre post : List (List Bool)) (old new : List Bool) (s : Store (Fin 8))
    (h0 : s 0 = codeArray (pre++old::post)) (h1 : s 1 = [])
    (h2 : s 2 = []) (h3 : s 3 = []) (h4 : s 4 = List.replicate pre.length true)
    (h5 : s 5 = new) :
    ∃ t ≤ 40*(s 0).length+6*new.length+30,
      Eval arrayWrite s (update (update (update s 0 (codeArray (pre++new::post))) 4 []) 5 []) t := by
  let tail := codeArray (old::post)
  let u := update (update (update s 0 tail) 1 (codeArray pre.reverse)) 4 []
  let v := update (update u 0 (codeWord new++codeArray post)) 5 []
  have hu : Eval scan s u (scanCost pre) := by
    simpa [u,h1] using eval_scan pre tail s (by simpa [tail] using h0) h4 h2 h3
  have hv : Eval replaceRecord u v (7*old.length+6*new.length+16) := by
    apply eval_replaceRecord old new (codeArray post) u <;> simp [u,tail,h2,h3,h5]
  have hz := eval_restore pre.reverse v (by simp [v,u]) (by simp [v,u,h2]) (by simp [v,u,h3])
  have hfinal : update (update v 1 []) 0 (codeArray pre.reverse.reverse++v 0) =
      update (update (update s 0 (codeArray (pre++new::post))) 4 []) 5 [] := by
    funext k; fin_cases k <;> simp [v,u,h1]
  rw [hfinal] at hz
  have hh := Eval.seq hu (Eval.seq hv hz)
  refine ⟨_,?_,hh⟩
  have hs := scanCost_bound pre
  have hr := restoreCost_bound pre.reverse
  simp only [codeArray_reverse_length] at hr
  rw [h0]
  simp only [codeArray_append,codeArray_cons,List.length_append,codeWord_length]
  omega

end RationalHitting.StackLanguage


namespace RationalHitting.StackLanguage
open Function

/-- Repeated multiplication, preserving the binary base in register 8 and
consuming a unary exponent in register 9. Used in the Taylor input matrices. -/
def powerBody : Program (Fin 10) :=
  .seq (copy 8 1 7) (.seq (multiplyClean.rename factorMul) (.drop 9))

def powerLoop : Program (Fin 10) := .loop 9 powerBody

lemma eval_powerBody (s : Store (Fin 10)) (hf : factorialScratch s)
    (B : ℕ) (h0 : (s 0).length≤B) (h8 : (s 8).length≤B) :
    ∃ t≤250*(B+1)^4, Eval powerBody s
      (update (update s 0 (wordValue (s 0)*wordValue (s 8)).bits) 9 (s 9).tail) t := by
  let u := update s 1 (s 8)
  let v := update s 0 (wordValue (s 0)*wordValue (s 8)).bits
  have h1 : Eval (copy 8 1 7) s u (7*(s 8).length+7) := by
    have hh := eval_copy (a:=(8 : Fin 10)) (b:=1) (tmp:=7) (by decide) (by decide) (by decide) s
    have he : update (update s 1 (s 8)) 7 []=u := by
      funext k; fin_cases k <;> simp [u,hf 7 (by decide) (by decide)]
    rw [he] at hh
    simpa [hf 1 (by decide) (by decide),hf 7 (by decide) (by decide)] using hh
  obtain ⟨t,ht,hh⟩ := eval_factorMul u (by
    intro k hk hk'; have h := hf k (by omega) hk'; simp [u,show k≠1 by omega,h])
    B (by simpa [u] using h0) (by simpa [u] using h8)
  have he : update (update u 0 (wordValue (u 0)*wordValue (u 1)).bits) 1 []=v := by
    funext k; fin_cases k <;> simp [v,u,hf 1 (by decide) (by decide)]
  rw [he] at hh
  have hd : Eval (Program.drop 9) v (update v 9 (s 9).tail) 1 := by
    simpa [v] using Eval.drop (9 : Fin 10) v
  refine ⟨_,?_,Eval.seq h1 (Eval.seq hh hd)⟩
  nlinarith only [ht,h8,Nat.zero_le (B^2),Nat.zero_le (B^3)]

lemma eval_powerLoop (n B : ℕ) (s : Store (Fin 10))
    (hf : factorialScratch s) (hcan : (wordValue (s 0)).bits=s 0)
    (hn : (s 9).length=n) (hp : (s 0).length+n*(s 8).length≤B)
    (hb : (s 8).length≤B) :
    ∃ t≤n*(250*(B+1)^4+1)+1, Eval powerLoop s
      (update (update s 0 (wordValue (s 0)*wordValue (s 8)^n).bits) 9 []) t := by
  induction n generalizing s with
  | zero =>
    have hz : s 9=[] := List.length_eq_zero_iff.mp hn
    have hh : update (update s 0 (wordValue (s 0)*wordValue (s 8)^0).bits) 9 []=s := by
      simp [hcan,←hz]
    rw [hh]
    exact ⟨1,by simp,Eval.whileNil hz⟩
  | succ n ih =>
    let u := update (update s 0 (wordValue (s 0)*wordValue (s 8)).bits) 9 (s 9).tail
    obtain ⟨t,ht,he⟩ := eval_powerBody s hf B (by omega) hb
    have hu : factorialScratch u := by
      intro k hk hk'; simpa [u,show k≠0 by omega,show k≠9 by omega] using hf k hk hk'
    have hc : (wordValue (u 0)).bits=u 0 := by simp [u]
    have hn' : (u 9).length=n := by simp [u,List.length_tail,hn]
    have hlen : (u 0).length≤(s 0).length+(s 8).length := by simpa [u] using product_bits_length (s 0) (s 8)
    have hp' : (u 0).length+n*(u 8).length≤B := by
      have h8eq : u 8=s 8 := by simp [u]
      rw [h8eq]
      nlinarith only [hlen,hp]
    obtain ⟨w,hw,he'⟩ := ih u hu hc hn' hp' (by simpa [u] using hb)
    have hx : update (update u 0 (wordValue (u 0)*wordValue (u 8)^n).bits) 9 []=
        update (update s 0 (wordValue (s 0)*wordValue (s 8)^(n+1)).bits) 9 [] := by
      funext k; by_cases hk0 : k=0 <;> by_cases hk9 : k=9 <;>
        simp_all [u,pow_succ,Nat.mul_assoc,Nat.mul_comm]
    rw [hx] at he'
    have hne : s 9≠[] := by intro h; simp [h] at hn
    exact ⟨1+t+w,by nlinarith,Eval.whileCons hne he he'⟩

def powerCore : Program (Fin 10) := .seq (.push 0 true) powerLoop

/-- A fixed finite power subroutine. Its exponent is unary and its output is
canonical binary. No exponentiation instruction is supplied by the machine. -/
theorem eval_powerCore (s : Store (Fin 10)) (hf : factorialScratch s) (h0 : s 0=[])
    (n : ℕ) (hn : (s 9).length=n) :
    ∃ t≤n*(250*(2+(n+1)*(s 8).length)^4+1)+3,
      Eval powerCore s (update (update s 0 (wordValue (s 8)^n).bits) 9 []) t := by
  let u := update s 0 [true]
  have hu : factorialScratch u := by
    intro k hk hk'; simpa [u,show k≠0 by omega] using hf k hk hk'
  obtain ⟨t,ht,he⟩ := eval_powerLoop n (1+(n+1)*(s 8).length) u hu
    (by simp [u,wordValue]) (by simpa [u] using hn)
    (by simp [u];nlinarith) (by simp [u];nlinarith)
  have hh : Eval (Program.push 0 true) s u 1 := by simpa [u,h0] using Eval.push (0 : Fin 10) true s
  have hx : update (update u 0 (wordValue (u 0)*wordValue (u 8)^n).bits) 9 []=
      update (update s 0 (wordValue (s 8)^n).bits) 9 [] := by simp [u,wordValue]
  rw [hx] at he
  refine ⟨1+1+t,?_,Eval.seq hh he⟩
  have heq : 1+(n+1)*(s 8).length+1=2+(n+1)*(s 8).length := by omega
  rw [heq] at ht
  omega

end RationalHitting.StackLanguage


namespace RationalHitting.StackLanguage
open Function
variable {K : Type} [DecidableEq K]

lemma wordValue_complement (w : List Bool) :
    wordValue (w.map Bool.not)+wordValue w+1=2^w.length := by
  induction w with
  | nil => simp [wordValue]
  | cons b w ih => cases b <;> simp [wordValue,pow_succ] at * <;> omega

def flipReverse (a b : K) : Program K :=
  .loop a (readBit a (fun x => .seq (.drop a) (.push b (!x))))

lemma eval_flipReverse {a b : K} (hab : a≠b) (s : Store K) :
    Eval (flipReverse a b) s
      (update (update s a []) b (((s a).map Bool.not).reverse ++ s b))
      (5*(s a).length+1) := by
  generalize he : s a=w
  induction w generalizing s with
  | nil =>
    have hh : update (update s a []) b (s b)=s := by
      funext k; by_cases ha : k=a <;> by_cases hb : k=b <;> simp_all
    simpa [flipReverse,he,hh] using (Eval.whileNil (p:=readBit a (fun x => .seq (.drop a) (.push b (!x)))) he)
  | cons x w ih =>
    let u := update s a w
    let v := update u b ((!x)::s b)
    have h1 : Eval (Program.drop a) s u 1 := by simpa [u,he] using Eval.drop a s
    have h2 : Eval (Program.push b (!x)) u v 1 := by simpa [v,u,Ne.symm hab] using Eval.push b (!x) u
    have hr : Eval (readBit a (fun y => Program.seq (.drop a) (.push b (!y)))) s v 4 := by
      apply eval_readBit a _ s v 3
      simpa [he] using Eval.seq h1 h2
    have h3 := ih v (by simp [v,u,hab])
    have hh := Eval.whileCons (by simp [he]) hr h3
    have heq : update (update v a []) b ((w.map Bool.not).reverse++v b)=
        update (update s a []) b (((x::w).map Bool.not).reverse++s b) := by
      funext k; by_cases ha : k=a <;> by_cases hb : k=b <;>
        simp_all [v,u,List.reverse_cons,List.append_assoc]
    rw [heq] at hh
    convert hh using 1 <;> simp [flipReverse] ; omega

def flipWord (a b : K) : Program K := .seq (flipReverse a b) (reverse b a)

lemma eval_flipWord {a b : K} (hab : a≠b) (s : Store K) (hb : s b=[]) :
    Eval (flipWord a b) s (update s a ((s a).map Bool.not)) (7*(s a).length+3) := by
  let u := update (update s a []) b ((s a).map Bool.not).reverse
  have e1 : Eval (flipReverse a b) s u (5*(s a).length+1) := by
    simpa [u,hb] using eval_flipReverse hab s
  have e2 := eval_reverse (a:=b) (b:=a) (Ne.symm hab) u
  have heq : update (update u b []) a ((u b).reverse++u a)=update s a ((s a).map Bool.not) := by
    funext k; by_cases ha : k=a <;> by_cases hc : k=b <;> simp_all [u]
  rw [heq] at e2
  have hh := Eval.seq e1 e2
  convert hh using 1 <;> simp [flipWord,u] ; omega

def absoluteWord (a b : List Bool) : List Bool :=
  let r := subtractWord a b false
  if r.2 then incrementWord (r.1.map Bool.not) else r.1

lemma absoluteWord_length (a b : List Bool) :
    (absoluteWord a b).length≤ max a.length b.length+1 := by
  dsimp only [absoluteWord]
  split
  · exact (incrementWord_length _).trans (by simp [subtractWord_length])
  · rw [subtractWord_length]; omega

lemma absoluteWord_value (a b : List Bool) :
    wordValue (absoluteWord a b)=((wordValue a : ℤ)-(wordValue b : ℤ)).natAbs := by
  have hv := subtractWord_value a b false
  have hc := wordValue_complement (subtractWord a b false).1
  rw [subtractWord_length] at hc
  by_cases hlt : wordValue a<wordValue b
  · have hr := (subtractWord_borrow a b).mpr hlt
    simp only [absoluteWord,hr,ite_true,incrementWord_value]
    simp [hr,bitNat] at hv
    rw [Int.natAbs_natCast_sub_natCast_of_le (by omega)]
    omega
  · obtain ⟨hr,he⟩ := subtractWord_nonnegative (by omega : wordValue b≤wordValue a)
    simp [absoluteWord,hr,he,Int.natAbs_natCast_sub_natCast_of_ge (by omega : wordValue b≤wordValue a)]

/-- Convert the modular subtraction result to an absolute magnitude according
to its genuinely computed borrow bit. -/
def absolutize : Program (Fin 5) :=
  .seq (.branch 3 .skip .skip (.seq (flipWord 0 1) (increment 0 1 2))) (normalize 0 1 2)

lemma eval_absolutize (s : Store (Fin 5)) (c : Bool) (h3 : s 3=[c]) (h1 : s 1=[]) (h2 : s 2=[]) :
    ∃ t ≤ 30*(s 0).length+52, Eval absolutize s
      (update s 0 (wordValue (if c then incrementWord ((s 0).map Bool.not) else s 0)).bits) t := by
  let w := if c then incrementWord ((s 0).map Bool.not) else s 0
  have hw : w.length≤(s 0).length+1 := by
    cases c <;> simp only [w,Bool.false_eq_true,ite_true,ite_false]
    · omega
    · simpa using incrementWord_length ((s 0).map Bool.not)
  have hpre : ∃ t ≤ 14*(s 0).length+23,
      Eval (Program.branch (3 : Fin 5) .skip .skip (.seq (flipWord 0 1) (increment 0 1 2)))
        s (update s 0 w) t := by
    cases c with
    | false => exact ⟨2,by omega,by simpa [w] using Eval.branchFalse h3 (Eval.skip s)⟩
    | true =>
      let u := update s 0 ((s 0).map Bool.not)
      have e1 := eval_flipWord (a:=0) (b:=1) (by decide) s h1
      obtain ⟨t,ht,e2⟩ := eval_increment (a:=0) (tmp:=1) (flag:=2)
        (by decide) (by decide) (by decide) u
      have hh := Eval.branchTrue (p:=.skip) (q:=.skip) h3 (Eval.seq e1 e2)
      have heq : update (update (update u 0 (incrementWord (u 0))) 1 []) 2 []=update s 0 w := by
        funext k; fin_cases k <;> simp [u,w,h1,h2]
      rw [heq] at hh
      refine ⟨_,?_,hh⟩
      simp [u,h1,h2] at ht
      omega
  obtain ⟨t,ht,e1⟩ := hpre
  let v := update s 0 w
  obtain ⟨u,hu,e2⟩ := eval_normalize (a:=0) (tmp:=1) (flag:=2)
    (by decide) (by decide) (by decide) v
  have heq : update (update (update v 0 (normalizeWord (v 0))) 1 []) 2 []=
      update s 0 (wordValue w).bits := by
    funext k; fin_cases k <;> simp [v,h1,h2,normalizeWord_eq_bits]
  rw [heq] at e2
  refine ⟨1+t+u,?_,Eval.seq e1 e2⟩
  simp [v,h1,h2] at hu
  omega

/-- Signed difference of arbitrary naturals, in canonical signed magnitude. -/
def signedDifference : Program (Fin 5) := .seq subtract absolutize

lemma eval_signedDifference (s : Store (Fin 5)) (h2 : s 2=[]) (h3 : s 3=[]) (h4 : s 4=[]) :
    ∃ t ≤ 100*((s 0).length+(s 1).length+1), Eval signedDifference s
      (update (update (update s 0 (((wordValue (s 0):ℤ)-(wordValue (s 1):ℤ)).natAbs).bits) 1 [])
        3 [decide (wordValue (s 0)<wordValue (s 1))]) t := by
  obtain ⟨t,ht,e1⟩ := eval_subtract s
  let r := subtractWord (s 0) (s 1) false
  let v := update (update s 0 r.1) 1 []
  let u := update v 3 [r.2]
  have ev1 : Eval subtract s u t := by
    have he : update (update (update (update (update s 0 r.1) 1 []) 2 []) 3 [r.2]) 4 []=u := by
      funext k; fin_cases k <;> simp [u,v,h2,h4]
    change Eval subtract s (update (update (update (update (update s 0 r.1) 1 []) 2 []) 3 [r.2]) 4 []) t at e1
    simpa only [he] using e1
  obtain ⟨u',hu,e2⟩ := eval_absolutize u r.2 (by simp [u])
    (by simp [u,v]) (by simp [u,v,h2])
  have hh := Eval.seq ev1 e2
  have hr : r.2=decide (wordValue (s 0)<wordValue (s 1)) := by
    have he := subtractWord_borrow (s 0) (s 1)
    cases hc : r.2 <;> simp_all [r]
  have heq : update u 0 (wordValue (if r.2 then incrementWord ((u 0).map Bool.not) else u 0)).bits=
      update (update (update s 0 (((wordValue (s 0):ℤ)-(wordValue (s 1):ℤ)).natAbs).bits) 1 [])
        3 [decide (wordValue (s 0)<wordValue (s 1))] := by
    have hv : wordValue (if r.2 then incrementWord ((u 0).map Bool.not) else u 0)=
        ((wordValue (s 0):ℤ)-(wordValue (s 1):ℤ)).natAbs := by
      simpa [u,v,absoluteWord,r] using absoluteWord_value (s 0) (s 1)
    rw [hv]
    funext k; fin_cases k <;> simp [u,v,hr]
  rw [heq] at hh
  refine ⟨1+t+u',?_,hh⟩
  simp [u,v,r,subtractWord_length] at hu
  simp [h2,h3,h4] at ht
  omega

end RationalHitting.StackLanguage

end OAI
end

-- SOURCE OAI.Computability.RationalHitting.RationalBinary
section


namespace OAI

namespace RationalHitting.StackLanguage
open Function

lemma eval_copy9 (s : Store (Fin 12)) (a b : Fin 12)
    (hab : a≠b) (ha : a≠9) (hb : b≠9) (h9 : s 9=[]) :
    Eval (copy a b 9) s (update s b (s a)) (7*(s a).length+2*(s b).length+7) := by
  have hh := eval_copy hab ha hb s
  have he : update (update s b (s a)) 9 []=update s b (s a) := by
    funext k; by_cases hk : k=9 <;> simp_all [Ne.symm hb]
  rw [he] at hh
  simpa [h9] using hh

/-- Euclid followed by two binary divisions, destructively producing the
coprime numerator and positive denominator magnitudes. -/
def fractionReduce : Program (Fin 12) :=
  .seq (copy 0 10 9) (.seq (copy 5 11 9) (.seq (gcdLoop.rename fractionArith)
    (.seq (copy 0 5 9) (.seq (copy 10 0 9) (.seq (quotient.rename fractionArith)
    (.seq (copy 0 10 9) (.seq (copy 11 0 9) (.seq (quotient.rename fractionArith)
    (.seq (copy 0 5 9) (.seq (copy 10 0 9) (.seq (clear 10) (clear 11))))))))))))

lemma eval_fractionReduce (s : Store (Fin 12)) (hs : fractionScratch s)
    (h10 : s 10=[]) (h11 : s 11=[])
    (hcan0 : (wordValue (s 0)).bits=s 0) (hcan5 : (wordValue (s 5)).bits=s 5)
    (hb : 0<wordValue (s 5)) (B : ℕ) (h0 : (s 0).length≤B) (h5 : (s 5).length≤B) :
    ∃ t ≤ 3000*(B+1)^3,
      Eval fractionReduce s
        (update (update s 0 (wordValue (s 0)/Nat.gcd (wordValue (s 0)) (wordValue (s 5))).bits)
          5 (wordValue (s 5)/Nat.gcd (wordValue (s 0)) (wordValue (s 5))).bits) t := by
  let A := wordValue (s 0)
  let D := wordValue (s 5)
  let g := Nat.gcd A D
  have hg : 0<g := Nat.gcd_pos_of_pos_right A hb
  have h9 : s 9=[] := hs 9 (by decide) (by decide)
  have hgl : g.bits.length≤B := by
    apply le_trans _ h5
    rw [Nat.size_eq_bits_len,Nat.size_le]
    exact (Nat.le_of_dvd hb (Nat.gcd_dvd_right A D)).trans_lt (wordValue_lt _)
  have hAl : (A/g).bits.length≤B := by
    apply le_trans _ h0; rw [Nat.size_eq_bits_len,Nat.size_le]
    exact (Nat.div_le_self _ _).trans_lt (wordValue_lt _)
  have hDl : (D/g).bits.length≤B := by
    apply le_trans _ h5; rw [Nat.size_eq_bits_len,Nat.size_le]
    exact (Nat.div_le_self _ _).trans_lt (wordValue_lt _)
  let u1 := update s 10 (s 0)
  let u2 := update u1 11 (s 5)
  let u3 := update (update u2 0 g.bits) 5 []
  let u4 := update u3 5 g.bits
  let u5 := update u4 0 (s 0)
  let u6 := update u5 0 (A/g).bits
  let u7 := update u6 10 (A/g).bits
  let u8 := update u7 0 (s 5)
  let u9 := update u8 0 (D/g).bits
  let u10 := update u9 5 (D/g).bits
  let u11 := update u10 0 (A/g).bits
  let u12 := update u11 10 []
  have e1 : Eval (copy 0 10 9) s u1 (7*(s 0).length+7) := by
    simpa [u1,h10] using eval_copy9 s 0 10 (by decide) (by decide) (by decide) h9
  have e2 : Eval (copy 5 11 9) u1 u2 (7*(s 5).length+7) := by
    simpa [u2,u1,h11] using eval_copy9 u1 5 11 (by decide) (by decide) (by decide) (by simp [u1,h9])
  have hs2 : fractionScratch u2 :=
    fractionScratch_update _ (fractionScratch_update _ hs 10 (by simp) _) 11 (by simp) _
  obtain ⟨t3,ht3,e3⟩ := eval_fractionGcd u2 hs2 (by simpa [u2,u1] using hcan0)
    (by simpa [u2,u1] using hcan5) B (by simpa [u2,u1] using h0) (by simpa [u2,u1] using h5)
  change Eval (gcdLoop.rename fractionArith) u2 u3 t3 at e3
  have e4 : Eval (copy 0 5 9) u3 u4 (7*g.bits.length+7) := by
    simpa [u4,u3,u2,u1] using eval_copy9 u3 0 5 (by decide) (by decide) (by decide) (by simp [u3,u2,u1,h9])
  have e5 : Eval (copy 10 0 9) u4 u5 (7*(s 0).length+2*g.bits.length+7) := by
    simpa [u5,u4,u3,u2,u1] using eval_copy9 u4 10 0 (by decide) (by decide) (by decide)
      (by simp [u4,u3,u2,u1,h9])
  have hs5 : fractionScratch u5 := by
    apply fractionScratch_update _ (fractionScratch_update _
      (fractionScratch_update _ (fractionScratch_update _ hs2 0 (by simp) _) 5 (by simp) _)
      5 (by simp) _) 0 (by simp)
  obtain ⟨t6,ht6,e6⟩ := eval_fractionQuotient u5 hs5 (by simpa [u5,u4] using hg) B
    (by simpa [u5] using h0) (by simpa [u5,u4] using hgl)
  have ev6 : Eval (quotient.rename fractionArith) u5 u6 t6 := by
    simpa [u6,u5,u4,A] using e6
  have e7 : Eval (copy 0 10 9) u6 u7 (7*(A/g).bits.length+2*(s 0).length+7) := by
    simpa [u7,u6,u5,u4,u3,u2,u1] using eval_copy9 u6 0 10 (by decide) (by decide) (by decide)
      (by simp [u6,u5,u4,u3,u2,u1,h9])
  have e8 : Eval (copy 11 0 9) u7 u8 (7*(s 5).length+2*(A/g).bits.length+7) := by
    simpa [u8,u7,u6,u5,u4,u3,u2,u1] using eval_copy9 u7 11 0 (by decide) (by decide) (by decide)
      (by simp [u7,u6,u5,u4,u3,u2,u1,h9])
  have hs8 : fractionScratch u8 :=
    fractionScratch_update _ (fractionScratch_update _ (fractionScratch_update _ hs5
      0 (by simp) _) 10 (by simp) _) 0 (by simp) _
  obtain ⟨t9,ht9,e9⟩ := eval_fractionQuotient u8 hs8 (by simpa [u8,u7,u6,u5,u4] using hg) B
    (by simpa [u8] using h5) (by simpa [u8,u7,u6,u5,u4] using hgl)
  have ev9 : Eval (quotient.rename fractionArith) u8 u9 t9 := by
    simpa [u9,u8,u7,u6,u5,u4,D] using e9
  have e10 : Eval (copy 0 5 9) u9 u10 (7*(D/g).bits.length+2*g.bits.length+7) := by
    simpa [u10,u9,u8,u7,u6,u5,u4] using eval_copy9 u9 0 5 (by decide) (by decide) (by decide)
      (by simp [u9,u8,u7,u6,u5,u4,u3,u2,u1,h9])
  have e11 : Eval (copy 10 0 9) u10 u11 (7*(A/g).bits.length+2*(D/g).bits.length+7) := by
    simpa [u11,u10,u9,u8,u7] using eval_copy9 u10 10 0 (by decide) (by decide) (by decide)
      (by simp [u10,u9,u8,u7,u6,u5,u4,u3,u2,u1,h9])
  have e12 : Eval (clear 10) u11 u12 (2*(A/g).bits.length+1) := by
    simpa [u12,u11,u10,u9,u8,u7] using eval_clear (10 : Fin 12) u11
  have e13 := eval_clear (11 : Fin 12) u12
  have heq : update u12 11 [] = update (update s 0 (A/g).bits) 5 (D/g).bits := by
    funext k; fin_cases k <;> simp [u12,u11,u10,u9,u8,u7,u6,u5,u4,u3,u2,u1,h10,h11]
  rw [heq] at e13
  have hh := Eval.seq e1 (Eval.seq e2 (Eval.seq e3 (Eval.seq e4 (Eval.seq e5 (Eval.seq ev6
    (Eval.seq e7 (Eval.seq e8 (Eval.seq ev9 (Eval.seq e10 (Eval.seq e11 (Eval.seq e12 e13)))))))))))
  refine ⟨_,?_,hh⟩
  simp only [show u12 11=s 5 by simp [u12,u11,u10,u9,u8,u7,u6,u5,u4,u3,u2,u1]]
  nlinarith [Nat.zero_le (B^3)]

end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function
variable {K : Type} [DecidableEq K]

/-- Consume a word, emitting its unary length, independently of its bits. -/
def unaryLength (a b : K) : Program K := .loop a (.seq (.drop a) (.push b true))

lemma eval_unaryLength {a b : K} (hab : a≠b) (s : Store K) :
    Eval (unaryLength a b) s
      (update (update s a []) b (List.replicate (s a).length true ++ s b))
      (4*(s a).length+1) := by
  generalize he : s a=w
  induction w generalizing s with
  | nil =>
    have hh : update (update s a []) b (s b)=s := by
      funext k; by_cases ha : k=a <;> by_cases hb : k=b <;> simp_all
    simpa [unaryLength,he,hh] using (Eval.whileNil (p:=Program.seq (.drop a) (.push b true)) he)
  | cons x w ih =>
    let u := update s a w
    let v := update u b (true::s b)
    have e1 : Eval (Program.drop a) s u 1 := by simpa [u,he] using Eval.drop a s
    have e2 : Eval (Program.push b true) u v 1 := by simpa [v,u,Ne.symm hab] using Eval.push b true u
    have e3 := ih v (by simp [v,u,hab])
    have hh := Eval.whileCons (by simp [he]) (Eval.seq e1 e2) e3
    have heq : update (update v a []) b (List.replicate w.length true ++ v b) =
        update (update s a []) b (List.replicate (x::w).length true ++ s b) := by
      funext k; by_cases ha : k=a <;> by_cases hb : k=b <;>
        simp_all [v,u,List.replicate_add,List.append_assoc]
    rw [heq] at hh
    convert hh using 1 <;> simp [unaryLength] ; omega

/-- Canonical output's self-delimiting natural-number encoding, applied to
an already canonical little-endian binary word. -/
def encodedWord (w : List Bool) : List Bool :=
  List.replicate w.length true ++ [false] ++ w

def encodeWord : Program (Fin 4) :=
  .seq (duplicateReverse 0 2 3) (.seq (reverse 2 1)
    (.seq (.push 1 false) (unaryLength 3 1)))

lemma eval_encodeWord (s : Store (Fin 4)) (h2 : s 2=[]) (h3 : s 3=[]) :
    Eval encodeWord s (update (update s 0 []) 1 (encodedWord (s 0)++s 1))
      (11*(s 0).length+7) := by
  let u := update (update (update s 0 []) 2 (s 0).reverse) 3 (s 0).reverse
  let v := update (update u 2 []) 1 (s 0++s 1)
  let z := update v 1 (false::s 0++s 1)
  have e1 : Eval (duplicateReverse 0 2 3) s u (5*(s 0).length+1) := by
    simpa [u,h2,h3] using eval_duplicateReverse (a:=0) (b:=2) (c:=3)
      (by decide) (by decide) (by decide) s
  have e2 : Eval (reverse 2 1) u v (2*(s 0).length+1) := by
    simpa [v,u] using eval_reverse (a:=2) (b:=1) (by decide) u
  have e3 : Eval (Program.push 1 false) v z 1 := by
    simpa [z,v,u] using Eval.push (1 : Fin 4) false v
  have e4 := eval_unaryLength (a:=3) (b:=1) (by decide) z
  have hh := Eval.seq e1 (Eval.seq e2 (Eval.seq e3 e4))
  have heq : update (update z 3 []) 1 (List.replicate (z 3).length true ++ z 1) =
      update (update s 0 []) 1 (encodedWord (s 0)++s 1) := by
    funext k; fin_cases k <;> simp [z,v,u,h2,h3,encodedWord,List.append_assoc]
  rw [heq] at hh
  convert hh using 1 <;> simp [encodeWord,z,v,u] ; omega

lemma digits_bool_bits (a : ℕ) :
    (Nat.digits 2 a).map (fun b => b != 0)=a.bits := by
  rw [Nat.digits_two_eq_bits,List.map_map]
  convert List.map_id a.bits using 1
  congr 1
  funext b; cases b <;> rfl

end RationalHitting.StackLanguage

namespace RationalHitting.RationalCanonical

lemma divInt_num_abs (a b : ℤ) (hb : b≠0) :
    (Rat.divInt a b).num.natAbs = a.natAbs/Nat.gcd a.natAbs b.natAbs := by
  rw [Rat.num_divInt,Int.natAbs_ediv_of_dvd (dvd_mul_of_dvd_right (Int.gcd_dvd_right b a) b.sign),
    Int.natAbs_mul,Int.natAbs_sign_of_ne_zero hb,Int.natAbs_natCast,one_mul]
  simp only [Int.gcd, Nat.gcd_comm]

lemma divInt_den (a b : ℤ) (hb : b≠0) :
    (Rat.divInt a b).den = b.natAbs/Nat.gcd a.natAbs b.natAbs := by
  simp [Rat.den_divInt,hb,Int.gcd,Nat.gcd_comm]

/-- The sign used by the canonical binary rational encoder. -/
lemma divInt_sign (a b : ℤ) (hb : b≠0) :
    decide ((Rat.divInt a b).num<0) =
      if a=0 then false else (decide (a<0) ^^ decide (b<0)) := by
  have hs : (Rat.divInt a b).num<0 ↔ (a:ℚ)/(b:ℚ)<0 := by
    rw [←Rat.num_neg, Rat.divInt_eq_div]
  simp only [hs]
  by_cases ha : a=0
  · simp [ha]
  · rw [ite_eq_right ha]
    rcases lt_or_gt_of_ne ha with hna|hpa <;> rcases lt_or_gt_of_ne hb with hnb|hpb
    · have hp : (0:ℚ)<(a:ℚ)/(b:ℚ) := div_pos_of_neg_of_neg (by exact_mod_cast hna) (by exact_mod_cast hnb)
      simp [hna,hnb,not_lt_of_ge hp.le]
    · have hn : (a:ℚ)/(b:ℚ)<0 := div_neg_of_neg_of_pos (by exact_mod_cast hna) (by exact_mod_cast hpb)
      simp [hna,not_lt_of_gt hpb,hn]
    · have hn : (a:ℚ)/(b:ℚ)<0 := div_neg_of_pos_of_neg (by exact_mod_cast hpa) (by exact_mod_cast hnb)
      simp [not_lt_of_gt hpa,hnb,hn]
    · have hp : (0:ℚ)<(a:ℚ)/(b:ℚ) := div_pos (by exact_mod_cast hpa) (by exact_mod_cast hpb)
      simp [not_lt_of_gt hpa,not_lt_of_gt hpb,not_lt_of_ge hp.le]

end RationalHitting.RationalCanonical

namespace RationalHitting
namespace StackLanguage
open Function

lemma encodedWord_bits (a : ℕ) : encodedWord a.bits=encodeNat a := by
  simp [encodeNat,digits_bool_bits,encodedWord]

lemma eval_encodeWord_rename {K : Type} [DecidableEq K] (f : Fin 4 → K)
    (hf : Injective f) (s : Store K) (h2 : s (f 2)=[]) (h3 : s (f 3)=[]) :
    Eval (encodeWord.rename f) s
      (update (update s (f 0) []) (f 1) (encodedWord (s (f 0))++s (f 1)))
      (11*(s (f 0)).length+7) := by
  have h := eval_rename_from f hf s (eval_encodeWord (fun k => s (f k)) h2 h3)
  simpa only [extend_update_store f hf,extend_pull_store f hf] using h

lemma eval_fractionReduce_rename {K : Type} [DecidableEq K] (f : Fin 12 → K)
    (hf : Injective f) (s : Store K) (hs : fractionScratch (fun k => s (f k)))
    (h10 : s (f 10)=[]) (h11 : s (f 11)=[]) (A D B : ℕ)
    (h0 : s (f 0)=A.bits) (h5 : s (f 5)=D.bits) (hD : 0<D)
    (ha : A.bits.length≤B) (hd : D.bits.length≤B) :
    ∃ t ≤ 3000*(B+1)^3, Eval (fractionReduce.rename f) s
      (update (update s (f 0) (A/Nat.gcd A D).bits) (f 5) (D/Nat.gcd A D).bits) t := by
  obtain ⟨t,ht,he⟩ := eval_fractionReduce (fun k => s (f k)) hs h10 h11
    (by simp [h0]) (by simp [h5]) (by simpa [h5] using hD) B
    (by simpa [h0] using ha) (by simpa [h5] using hd)
  refine ⟨t,ht,?_⟩
  have h := eval_rename_from f hf s he
  simpa only [extend_update_store f hf,extend_pull_store f hf,h0,h5,wordValue_bits] using h

/-- Registers 12 and 13 hold signed-magnitude signs; 15 stores the canonical
result's sign and remains disjoint from the twelve arithmetic registers. -/
def fractionSign : Program (Fin 16) :=
  .branch 0 (.push 15 false)
    (readBit 12 (fun a => readBit 13 (fun b => .push 15 (a ^^ b))))
    (readBit 12 (fun a => readBit 13 (fun b => .push 15 (a ^^ b))))

lemma eval_fractionSign (s : Store (Fin 16)) (a b : Bool) (h12 : s 12=[a]) (h13 : s 13=[b]) :
    ∃ t ≤ 4, Eval fractionSign s
      (update s 15 ((if s 0=[] then false else a ^^ b)::s 15)) t := by
  cases h0 : s 0 with
  | nil =>
    refine ⟨2,by omega,?_⟩
    simpa [fractionSign,h0] using (Eval.branchNone h0 (Eval.push (15 : Fin 16) false s))
  | cons c w =>
    have hr : Eval (readBit 12 (fun a => readBit 13 (fun b => Program.push 15 (a ^^ b)))) s
        (update s 15 ((a ^^ b)::s 15)) 3 := by
      apply eval_readBit 12 _ s _ 2
      simp only [h12,List.headD_cons]
      apply eval_readBit 13 _ s _ 1
      simpa [h13] using Eval.push (15 : Fin 16) (a ^^ b) s
    cases c with
    | false => exact ⟨4,by omega,by simpa [fractionSign,h0] using Eval.branchFalse h0 hr⟩
    | true => exact ⟨4,by omega,by simpa [fractionSign,h0] using Eval.branchTrue h0 hr⟩

def reduceReg (i : Fin 12) : Fin 16 := ⟨i.val,by omega⟩
lemma reduceReg_inj : Injective reduceReg := by intro a b h; apply Fin.ext; exact congrArg (fun x : Fin 16 => x.val) h

def denominatorReg : Fin 4 → Fin 16 := ![5,14,1,2]
def numeratorReg : Fin 4 → Fin 16 := ![0,14,1,2]
lemma denominatorReg_inj : Injective denominatorReg := by decide
lemma numeratorReg_inj : Injective numeratorReg := by decide

/-- Full signed canonical rational output. No gcd, comparison or sign oracle
occurs in this fixed finite binary-stack program. -/
def rationalEncode : Program (Fin 16) :=
  .seq fractionSign (.seq (fractionReduce.rename reduceReg)
    (.seq (encodeWord.rename denominatorReg)
      (.seq (encodeWord.rename numeratorReg) (.transfer 15 14))))

end StackLanguage
end RationalHitting

namespace RationalHitting.StackLanguage
open Function

/-- Exact final canonical binary fraction, with a cubic bit-time stack implementation.
This supplies the output-format obligation of the uniform list generator. -/
theorem eval_rationalEncode (s : Store (Fin 16)) (a b : ℤ) (hb : b≠0)
    (h0 : s 0=a.natAbs.bits) (h5 : s 5=b.natAbs.bits)
    (h12 : s 12=[decide (a<0)]) (h13 : s 13=[decide (b<0)]) (h15 : s 15=[])
    (hs : ∀ i : Fin 16, i.val<12 → i≠0 → i≠5 → s i=[])
    (B : ℕ) (ha : a.natAbs.bits.length≤B) (hd : b.natAbs.bits.length≤B) :
    ∃ t ≤ 3100*(B+1)^3, Eval rationalEncode s
      (update (update (update s 0 []) 5 []) 14 (encodeRat (Rat.divInt a b)++s 14)) t := by
  let g := Nat.gcd a.natAbs b.natAbs
  let A := a.natAbs/g
  let D := b.natAbs/g
  let sign := decide ((Rat.divInt a b).num<0)
  have hsg : (if s 0=[] then false else decide (a<0) ^^ decide (b<0))=sign := by
    have hz : a.natAbs.bits=[] ↔ a=0 := by
      constructor
      · intro he
        have hy := congrArg wordValue he
        simpa using hy
      · intro he; simp [he]
    simp only [h0,hz]
    exact (RationalCanonical.divInt_sign a b hb).symm
  have hA : A.bits.length≤B := by
    apply le_trans _ ha
    rw [Nat.size_eq_bits_len,Nat.size_le]
    have he := wordValue_lt a.natAbs.bits
    simp only [wordValue_bits] at he
    exact (Nat.div_le_self _ _).trans_lt he
  have hD : D.bits.length≤B := by
    apply le_trans _ hd
    rw [Nat.size_eq_bits_len,Nat.size_le]
    have he := wordValue_lt b.natAbs.bits
    simp only [wordValue_bits] at he
    exact (Nat.div_le_self _ _).trans_lt he
  let u1 := update s 15 [sign]
  let u2 := update (update u1 0 A.bits) 5 D.bits
  let u3 := update (update u2 5 []) 14 (encodedWord D.bits++s 14)
  let u4 := update (update u3 0 []) 14 (encodedWord A.bits++encodedWord D.bits++s 14)
  obtain ⟨t1,ht1,e1⟩ := eval_fractionSign s (decide (a<0)) (decide (b<0)) h12 h13
  have ev1 : Eval fractionSign s u1 t1 := by simpa [u1,hsg,h15] using e1
  have hs1 : fractionScratch (fun k => u1 (reduceReg k)) := by
    intro k hk0 hk5
    have hv : (reduceReg (fractionArith k)).val<12 := (fractionArith k).isLt
    have hn : reduceReg (fractionArith k) ≠ (15 : Fin 16) := by
      intro hh; have hh' := congrArg (fun x : Fin 16 => x.val) hh; change k.val=15 at hh'; omega
    have hn0 : reduceReg (fractionArith k) ≠ (0 : Fin 16) := by
      intro hh; apply hk0; apply Fin.ext; exact congrArg (fun x : Fin 16 => x.val) hh
    have hn5 : reduceReg (fractionArith k) ≠ (5 : Fin 16) := by
      intro hh; apply hk5; apply Fin.ext; exact congrArg (fun x : Fin 16 => x.val) hh
    simpa [u1,hn] using hs _ hv hn0 hn5
  obtain ⟨t2,ht2,e2⟩ := eval_fractionReduce_rename reduceReg reduceReg_inj u1 hs1
    (by simpa [u1,reduceReg] using hs 10 (by decide) (by decide) (by decide))
    (by simpa [u1,reduceReg] using hs 11 (by decide) (by decide) (by decide))
    a.natAbs b.natAbs B (by simpa [u1,reduceReg] using h0)
    (by simpa [u1,reduceReg] using h5) (Int.natAbs_pos.mpr hb) ha hd
  have ev2 : Eval (fractionReduce.rename reduceReg) u1 u2 t2 := e2
  have h1 : s 1=[] := hs 1 (by decide) (by decide) (by decide)
  have h2 : s 2=[] := hs 2 (by decide) (by decide) (by decide)
  have ev3 : Eval (encodeWord.rename denominatorReg) u2 u3 (11*D.bits.length+7) := by
    simpa [denominatorReg,u3,u2,u1] using
      eval_encodeWord_rename denominatorReg denominatorReg_inj u2
        (by simp [denominatorReg,u2,u1,h1]) (by simp [denominatorReg,u2,u1,h2])
  have ev4 : Eval (encodeWord.rename numeratorReg) u3 u4 (11*A.bits.length+7) := by
    simpa [numeratorReg,u4,u3,u2,u1,List.append_assoc] using
      eval_encodeWord_rename numeratorReg numeratorReg_inj u3
        (by simp [numeratorReg,u3,u2,u1,h1]) (by simp [numeratorReg,u3,u2,u1,h2])
  have ev5 := Eval.transfer (15 : Fin 16) 14 u4
  have hh := Eval.seq ev1 (Eval.seq ev2 (Eval.seq ev3 (Eval.seq ev4 ev5)))
  have heq : transfer 15 14 u4 =
      update (update (update s 0 []) 5 []) 14 (encodeRat (Rat.divInt a b)++s 14) := by
    rw [transfer_cons (by decide) u4 sign [] (by simp [u4,u3,u2,u1])]
    funext k
    by_cases hk0 : k=0 <;> by_cases hk5 : k=5 <;> by_cases hk14 : k=14 <;> by_cases hk15 : k=15 <;>
      simp_all [u4,u3,u2,u1,encodeRat,encodedWord_bits,
        RationalCanonical.divInt_num_abs a b hb,RationalCanonical.divInt_den a b hb,A,D,g,sign,
        List.append_assoc]
  refine ⟨1+t1+(1+t2+(1+(11*D.bits.length+7)+(1+(11*A.bits.length+7)+1))),?_,?_⟩
  · nlinarith only [ht1,ht2,hA,hD,Nat.zero_le (B^2),Nat.zero_le (B^3)]
  · simpa only [rationalEncode,heq] using hh

end RationalHitting.StackLanguage

end OAI
end

-- SOURCE OAI.Computability.RationalHitting.Procedures
section


namespace OAI


namespace RationalHitting

/-- A concrete syntax for nonnegative polynomial bounds. This is only used to
bound actual stack transitions, never as an additional machine instruction. -/
inductive TimeBound where
  | const : ℕ → TimeBound
  | variable : TimeBound
  | add : TimeBound → TimeBound → TimeBound
  | mul : TimeBound → TimeBound → TimeBound
  deriving DecidableEq

namespace TimeBound
instance {n : ℕ} : OfNat TimeBound n := ⟨const n⟩
instance : Add TimeBound := ⟨add⟩
instance : Mul TimeBound := ⟨mul⟩

def eval : TimeBound → ℕ → ℕ
  | .const c, _ => c
  | .variable, n => n
  | .add a b, n => a.eval n + b.eval n
  | .mul a b, n => a.eval n * b.eval n

@[simp] lemma eval_const (a n : ℕ) : (const a).eval n = a := rfl
@[simp] lemma eval_variable (n : ℕ) : variable.eval n = n := rfl
@[simp] lemma eval_add (a b : TimeBound) (n : ℕ) : (a+b).eval n=a.eval n+b.eval n := rfl
@[simp] lemma eval_mul (a b : TimeBound) (n : ℕ) : (a*b).eval n=a.eval n*b.eval n := rfl
@[simp] lemma eval_numeral (a n : ℕ) : (ofNat(a) : TimeBound).eval n = a := rfl

lemma monotone (p : TimeBound) : Monotone p.eval := by
  induction p with
  | const c => exact monotone_const
  | «variable» => exact monotone_id
  | add p q hp hq => exact hp.add hq
  | mul p q hp hq => exact fun a b h => Nat.mul_le_mul (hp h) (hq h)

/-- Substitution is again a polynomial with nonnegative coefficients. -/
def comp : TimeBound → TimeBound → TimeBound
  | .const c, _ => .const c
  | .variable, q => q
  | .add a b, q => a.comp q + b.comp q
  | .mul a b, q => a.comp q * b.comp q

@[simp] lemma eval_comp (p q : TimeBound) (n : ℕ) :
    (p.comp q).eval n = p.eval (q.eval n) := by
  induction p <;> simp_all [comp,eval]

/-- These certificates imply an ordinary fixed positive-coefficient, positive-
degree power bound. This prevents any hidden superpolynomial time allowance. -/
theorem growth (p : TimeBound) :
    ∃ C k : ℕ, 0<C ∧ 0<k ∧ ∀ n : ℕ, 1≤n → p.eval n≤C*n^k := by
  induction p with
  | const c =>
    refine ⟨c+1,1,by omega,by omega,?_⟩
    intro n hn
    simp only [eval,pow_one]
    nlinarith only [hn]
  | «variable» => exact ⟨1,1,by omega,by omega,by intro n _; simp [eval]⟩
  | add p q hp hq =>
    obtain ⟨C,k,hC,hk,hp⟩ := hp
    obtain ⟨D,l,hD,hl,hq⟩ := hq
    refine ⟨C+D,k+l,by omega,by omega,?_⟩
    intro n hn
    have hp' := (hp n hn).trans (Nat.mul_le_mul_left C
      (Nat.pow_le_pow_right hn (Nat.le_add_right k l)))
    have hq' := (hq n hn).trans (Nat.mul_le_mul_left D
      (Nat.pow_le_pow_right hn (Nat.le_add_left l k)))
    simpa only [eval,Nat.add_mul] using Nat.add_le_add hp' hq'
  | mul p q hp hq =>
    obtain ⟨C,k,hC,hk,hp⟩ := hp
    obtain ⟨D,l,hD,hl,hq⟩ := hq
    refine ⟨C*D,k+l,Nat.mul_pos hC hD,by omega,?_⟩
    intro n hn
    calc p.eval n*q.eval n ≤ (C*n^k)*(D*n^l) := Nat.mul_le_mul (hp n hn) (hq n hn)
         _ = (C*D)*n^(k+l) := by rw [pow_add]; ac_rfl

end TimeBound
end RationalHitting


/-! Compositional finite-stack implementation. All the constants introduced
here describe actual finite programs, not arithmetic-operation oracles. -/
namespace RationalHitting.StackLanguage
open Function

variable {K L : Type} [DecidableEq K] [DecidableEq L]

def single (k : K) (w : List Bool) : Store K := update (fun _ => []) k w

@[simp] lemma single_self (k : K) (w : List Bool) : single k w k = w := by
  simp [single]
@[simp] lemma single_other {k j : K} (w : List Bool) (h : j≠k) : single k w j = [] := by
  simp [single,h]
@[simp] lemma single_nil (k : K) : single k [] = fun _ => [] := by
  funext j; by_cases h : j=k <;> simp [single,h]

lemma extend_single (f : K → L) (hf : Injective f) (k : K) (w : List Bool) :
    extend f (single k w) (fun _ => []) = single (f k) w := by
  rw [single, extend_update_store f hf]
  congr 1
  funext l
  by_cases h : ∃ a, f a=l
  · obtain ⟨a,rfl⟩ := h; simp [hf.extend_apply]
  · simp [extend_apply' _ _ _ h]

lemma Eval.rename_single {p : Program K} {i o : K} {x y : List Bool} {t : ℕ}
    (h : Eval p (single i x) (single o y) t) (f : K → L) (hf : Injective f) :
    Eval (p.rename f) (single (f i) x) (single (f o) y) t := by
  simpa only [extend_single f hf] using h.rename f hf (fun _ => [])

/-- A quantitative implementation, with completely clean stack input and
output. Both execution and result size are polynomially bounded. -/
structure Procedure {A B : Type} (ca : A → List Bool) (cb : B → List Bool) (f : A → B) where
  Registers : Type
  finite : Fintype Registers
  decEq : DecidableEq Registers
  input : Registers
  output : Registers
  program : @Program Registers
  bound : TimeBound
  correct : ∀ a, ∃ t ≤ bound.eval ((ca a).length+1),
    @Eval Registers decEq program (@single Registers decEq input (ca a))
      (@single Registers decEq output (cb (f a))) t
  size : ∀ a, (cb (f a)).length ≤ bound.eval ((ca a).length+1)

attribute [instance] Procedure.finite Procedure.decEq

/-- A compositional polynomial-time feasibility predicate. -/
def Feasible {A B : Type} (ca : A → List Bool) (cb : B → List Bool) (f : A → B) : Prop :=
  Nonempty (Procedure ca cb f)


/-- Order-preserving transfer, implemented using two stack reversals. -/
def move (a b tmp : K) : Program K := .seq (reverse a tmp) (reverse tmp b)

lemma eval_move {a b tmp : K} (hab : a≠b) (hat : a≠tmp) (hbt : b≠tmp)
    (s : Store K) (hb : s b=[]) (ht : s tmp=[]) :
    Eval (move a b tmp) s (update (update s a []) b (s a)) (4*(s a).length+3) := by
  have h₁ := eval_reverse hat s
  have h₂ := eval_reverse hbt.symm (update (update s a []) tmp ((s a).reverse++s tmp))
  have hh := Eval.seq h₁ h₂
  have he : update (update (update (update s a []) tmp ((s a).reverse++s tmp)) tmp []) b
      (((update (update s a []) tmp ((s a).reverse++s tmp)) tmp).reverse ++
        (update (update s a []) tmp ((s a).reverse++s tmp)) b) =
      update (update s a []) b (s a) := by
    funext j
    by_cases hja : j=a <;> by_cases hjb : j=b <;> by_cases hjt : j=tmp <;>
      simp_all
  rw [he] at hh
  convert hh using 1 <;> simp [move,ht]; omega

lemma Eval.move_single {a b tmp : K} (hab : a≠b) (hat : a≠tmp) (hbt : b≠tmp)
    (w : List Bool) :
    Eval (move a b tmp) (single a w) (single b w) (4*w.length+3) := by
  have h := eval_move hab hat hbt (single a w) (by simp [hab.symm]) (by simp [hat.symm])
  have he : update (update (single a w) a []) b w=single b w := by
    simp [single,update_idem]
  simpa only [single_self,he] using h

/-- Run in an embedded register bank, preserving every register outside it. -/
lemma Eval.runAt {p : Program K} {i o : K} {x y : List Bool} {t : ℕ}
    (h : Eval p (single i x) (single o y) t) (f : K → L) (hf : Injective f)
    (s : Store L) (hs : ∀ k, s (f k)=single i x k) :
    Eval (p.rename f) s (update (update s (f i) []) (f o) y) t := by
  have hi : (fun k => s (f k))=single i x := funext hs
  have he : extend f (fun _ => []) s=update s (f i) [] := by
    funext l
    by_cases hl : ∃ k, f k=l
    · obtain ⟨k,rfl⟩ := hl
      rw [hf.extend_apply]
      by_cases hk : k=i
      · subst k; simp
      · simp [update_of_ne (fun hh => hk (hf hh)),hs,single,hk]
    · have hn : l≠f i := fun hh => hl ⟨i,hh.symm⟩
      simp [extend_apply' _ _ _ hl,hn]
  have hh := eval_rename_from f hf s (hi.symm ▸ h)
  simpa only [single,extend_update_store f hf,he] using hh

namespace Procedure
variable {A B C : Type} {ca : A → List Bool} {cb : B → List Bool} {cc : C → List Bool}
  {f : A → B} {g : B → C}

/-- Identity has no operation of unbounded cost. -/
def identity (ca : A → List Bool) : Procedure ca ca id where
  Registers := Unit
  finite := inferInstance
  decEq := inferInstance
  input := ()
  output := ()
  program := .skip
  bound := TimeBound.variable+1
  correct a := ⟨1,by simp,Eval.skip _⟩
  size a := by simp; omega

/-- Composition uses disjoint scratch banks and an actual order-preserving
stack transfer. -/
def comp (q : Procedure cb cc g) (p : Procedure ca cb f) : Procedure ca cc (g ∘ f) where
  Registers := p.Registers ⊕ (q.Registers ⊕ Unit)
  finite := inferInstance
  decEq := inferInstance
  input := Sum.inl p.input
  output := Sum.inr (Sum.inl q.output)
  program := .seq (p.program.rename Sum.inl)
    (.seq (move (Sum.inl p.output) (Sum.inr (Sum.inl q.input)) (Sum.inr (Sum.inr ())))
      (q.program.rename (Sum.inr ∘ Sum.inl)))
  bound := 5*p.bound + q.bound.comp (p.bound+1) + 5
  correct a := by
    obtain ⟨t,ht,he⟩ := p.correct a
    obtain ⟨u,hu,hq⟩ := q.correct (f a)
    refine ⟨1+t+(1+(4*(cb (f a)).length+3)+u),?_,?_⟩
    · have hsize := p.size a
      have hu' := hu.trans (q.bound.monotone (Nat.add_le_add_right hsize 1))
      simp only [TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,TimeBound.eval_comp] at *
      omega
    · exact Eval.seq (he.rename_single Sum.inl Sum.inl_injective)
        (Eval.seq (Eval.move_single (by simp) (by simp) (by simp) _)
          (hq.rename_single (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective)))
  size a := by
    have hs := (q.size (f a)).trans (q.bound.monotone (Nat.add_le_add_right (p.size a) 1))
    simp only [comp_apply,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,TimeBound.eval_comp]
    omega

/-- Reinterpret equal input/output words, with no additional computation. -/
def recode {A' B' : Type} (p : Procedure ca cb f) (ca' : A' → List Bool)
    (cb' : B' → List Bool) (f' : A' → B') (e : A' → A)
    (hi : ∀ a, ca (e a)=ca' a) (ho : ∀ a, cb (f (e a))=cb' (f' a)) :
    Procedure ca' cb' f' where
  Registers := p.Registers
  finite := p.finite
  decEq := p.decEq
  input := p.input
  output := p.output
  program := p.program
  bound := p.bound
  correct a := by
    obtain ⟨t,ht,he⟩ := p.correct (e a)
    rw [hi,ho] at he
    rw [hi] at ht
    exact ⟨t,ht,he⟩
  size a := by simpa only [hi,ho] using p.size (e a)


end Procedure
end RationalHitting.StackLanguage

end OAI
end

-- SOURCE OAI.Computability.RationalHitting.ProcedurePairs
section


namespace OAI

namespace RationalHitting.StackLanguage
open Function
variable {K L : Type} [DecidableEq K] [DecidableEq L]

/-- Serialization of a typed pair. Only the first field needs a delimiter. -/
def pairCode {A B : Type} (ca : A → List Bool) (cb : B → List Bool) (p : A×B) : List Bool :=
  codeWord (ca p.1) ++ cb p.2
@[simp] lemma pairCode_length {A B : Type} (ca : A → List Bool) (cb : B → List Bool) (p : A×B) :
    (pairCode ca cb p).length=2*(ca p.1).length+1+(cb p.2).length := by
  simp [pairCode]

def both (a b : K) (x y : List Bool) : Store K := update (single a x) b y
@[simp] lemma both_first {a b : K} (hab : a≠b) (x y : List Bool) : both a b x y a=x := by
  simp [both,hab]
@[simp] lemma both_second (a b : K) (x y : List Bool) : both a b x y b=y := by simp [both]
lemma both_comm {a b : K} (hab : a≠b) (x y : List Bool) : both a b x y=both b a y x := by
  exact update_comm hab _ _ _
@[simp] lemma both_nil_left (a b : K) (y : List Bool) : both a b [] y=single b y := by
  simp [both,single]
@[simp] lemma both_nil_right {a b : K} (hab : a≠b) (x : List Bool) : both a b x []=single a x := by
  exact update_eq_self_iff.mpr (by simp [hab.symm])

lemma extend_single_both (f : K → L) (hf : Injective f) (i : K) (x : List Bool)
    (k : L) (y : List Bool) (hk : ∀ a, f a≠k) :
    extend f (single i x) (single k y)=both (f i) k x y := by
  funext l
  by_cases hl : ∃ a, f a=l
  · obtain ⟨a,rfl⟩ := hl
    by_cases ha : a=i
    · subst a; simp [hf.extend_apply,both,hk]
    · have hf' : f a≠f i := fun hh => ha (hf hh)
      simp [hf.extend_apply,single,both,ha,hf',hk]
  · have hli : l≠f i := fun hh => hl ⟨i,hh.symm⟩
    rw [extend_apply' _ _ _ hl]
    by_cases hlk : l=k <;> simp [both,single,hli,hlk]

lemma Eval.rename_both {p : Program K} {i o : K} {x y : List Bool} {t : ℕ}
    (h : Eval p (single i x) (single o y) t) (f : K → L) (hf : Injective f)
    (k : L) (z : List Bool) (hk : ∀ a, f a≠k) :
    Eval (p.rename f) (both (f i) k x z) (both (f o) k y z) t := by
  simpa only [extend_single_both f hf _ _ k z hk] using h.rename f hf (single k z)

lemma eval_copy_single {a b tmp : K} (hab : a≠b) (hat : a≠tmp) (hbt : b≠tmp) (w : List Bool) :
    Eval (copy a b tmp) (single a w) (both a b w w) (7*w.length+7) := by
  have he : update (update (single a w) b w) tmp []=both a b w w := by
    apply update_eq_self_iff.mpr
    simp [single,hat.symm,hbt.symm]
  simpa only [single_self,single_other _ hab.symm,single_other _ hat.symm,List.length_nil,
    Nat.mul_zero,Nat.add_zero,he] using eval_copy hab hat hbt (single a w)

def threeRegs (a b c : K) : Fin 3 → K := ![a,b,c]
lemma threeRegs_inj {K : Type} [DecidableEq K] {a b c : K} (hab : a ≠ b)
  (hac : a ≠ c) (hbc : b ≠ c) : Function.Injective (RationalHitting.StackLanguage.threeRegs a b c) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [threeRegs]

/-- Prefix a record in its original order, consuming the first stack. -/
def prependRecord (a b tmp : K) : Program K :=
  .seq (reverse a tmp) (packRecord.rename (threeRegs tmp b a))

lemma eval_prependRecord {a b tmp : K} (hab : a≠b) (hat : a≠tmp) (hbt : b≠tmp)
    (s : Store K) (ht : s tmp=[]) :
    Eval (prependRecord a b tmp) s
      (update (update s a []) b (codeWord (s a)++s b)) (6*(s a).length+5) := by
  let f := threeRegs tmp b a
  have hf : Injective f := threeRegs_inj hbt.symm hat.symm hab.symm
  let u := update (update s a []) tmp (s a).reverse
  have h₁ : Eval (reverse a tmp) s u (2*(s a).length+1) := by
    simpa only [ht,List.append_nil] using eval_reverse hat s
  have h₂ := eval_rename_from f hf u (eval_packRecord (fun k => u (f k)))
  simp only [extend_update_store f hf,extend_pull_store f hf] at h₂
  have he : update (update u (f 0) []) (f 1) (codeWord (u (f 0)).reverse++u (f 1)) =
      update (update s a []) b (codeWord (s a)++s b) := by
    funext k
    by_cases hka : k=a <;> by_cases hkb : k=b <;> by_cases hkt : k=tmp <;>
      simp_all [u,f,threeRegs]
  rw [he] at h₂
  have hh := Eval.seq h₁ h₂
  convert hh using 1 <;> simp [prependRecord,u,f,threeRegs] ; omega

lemma eval_prependRecord_both {a b tmp : K} (hab : a≠b) (hat : a≠tmp) (hbt : b≠tmp)
    (x y : List Bool) :
    Eval (prependRecord a b tmp) (both a b x y) (single b (codeWord x++y)) (6*x.length+5) := by
  have ht : both a b x y tmp=[] := by simp [both,single,hat.symm,hbt.symm]
  have he : update (update (both a b x y) a []) b (codeWord x++y)=single b (codeWord x++y) := by
    funext k
    by_cases ha : k=a <;> by_cases hb : k=b <;> simp_all [both,single]
  simpa only [both_first hab,both_second,he] using eval_prependRecord hab hat hbt (both a b x y) ht

namespace Procedure
variable {A B C : Type} {ca : A → List Bool} {cb : B → List Bool} {cc : C → List Bool}
  {f : A → B} {g : A → C}

def pair (p : Procedure ca cb f) (q : Procedure ca cc g) :
    Procedure ca (pairCode cb cc) (fun a => (f a,g a)) where
  Registers := p.Registers ⊕ (q.Registers ⊕ Unit)
  finite := inferInstance
  decEq := inferInstance
  input := Sum.inl p.input
  output := Sum.inr (Sum.inl q.output)
  program := .seq (copy (Sum.inl p.input) (Sum.inr (Sum.inl q.input)) (Sum.inr (Sum.inr ())))
    (.seq (p.program.rename Sum.inl)
      (.seq (q.program.rename (Sum.inr ∘ Sum.inl))
        (prependRecord (Sum.inl p.output) (Sum.inr (Sum.inl q.output)) (Sum.inr (Sum.inr ())))))
  bound := 7*TimeBound.variable + 7*p.bound + q.bound + 16
  correct a := by
    obtain ⟨t,ht,hp⟩ := p.correct a
    obtain ⟨u,hu,hq⟩ := q.correct a
    refine ⟨1+(7*(ca a).length+7)+(1+t+(1+u+(6*(cb (f a)).length+5))),?_,?_⟩
    · have hs := p.size a
      simp only [TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,TimeBound.eval_variable]
      omega
    · have hp' := hp.rename_both (Sum.inl : p.Registers → p.Registers ⊕ (q.Registers ⊕ Unit)) Sum.inl_injective (Sum.inr (Sum.inl q.input)) (ca a)
        (by intro k; simp)
      have hq' := hq.rename_both (Sum.inr ∘ Sum.inl : q.Registers → p.Registers ⊕ (q.Registers ⊕ Unit)) (Sum.inr_injective.comp Sum.inl_injective)
        (Sum.inl p.output) (cb (f a)) (by intro k; simp)
      simp only [comp_apply] at hq'
      rw [both_comm (by simp : (Sum.inr (Sum.inl q.input) : p.Registers ⊕ (q.Registers ⊕ Unit))≠Sum.inl p.output),
        both_comm (by simp : (Sum.inr (Sum.inl q.output) : p.Registers ⊕ (q.Registers ⊕ Unit))≠Sum.inl p.output)] at hq'
      exact Eval.seq (eval_copy_single (by simp) (by simp) (by simp) _)
        (Eval.seq hp' (Eval.seq hq' (eval_prependRecord_both (by simp) (by simp) (by simp) _ _)))
  size a := by
    have hp := p.size a
    have hq := q.size a
    simp only [pairCode_length,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,TimeBound.eval_variable]
    omega

end Procedure
end RationalHitting.StackLanguage


namespace RationalHitting.StackLanguage
open Function
variable {K : Type} [DecidableEq K]

lemma eval_clear_both {a b : K} (hab : a≠b) (x y : List Bool) :
    Eval (clear a) (both a b x y) (single b y) (2*x.length+1) := by
  have he : update (both a b x y) a []=single b y := by
    funext k; by_cases ha : k=a <;> by_cases hb : k=b <;> simp_all [both,single]
  simpa only [both_first hab,he] using eval_clear a (both a b x y)

lemma eval_reverse_both {a b : K} (hab : a≠b) (x y : List Bool) :
    Eval (reverse a b) (both a b x y) (single b (x.reverse++y)) (2*x.length+1) := by
  have he : update (update (both a b x y) a []) b (x.reverse++y)=single b (x.reverse++y) := by
    funext k; by_cases ha : k=a <;> by_cases hb : k=b <;> simp_all [both,single]
  simpa only [both_first hab,both_second,he] using eval_reverse hab (both a b x y)

lemma eval_reverse_single {a b : K} (hab : a≠b) (x : List Bool) :
    Eval (reverse a b) (single a x) (single b x.reverse) (2*x.length+1) := by
  simpa only [both_nil_right hab,List.append_nil] using eval_reverse_both hab x []

lemma eval_clear_single (a : K) (x : List Bool) :
    Eval (clear a) (single a x) (fun _ => []) (2*x.length+1) := by
  simpa [single,update_idem] using eval_clear a (single a x)

/-- A finite literal is written by a finite sequence; it is not a primitive
which can materialize a word of unbounded length in one step. -/
def pushWord (k : K) : List Bool → Program K
  | [] => .skip
  | b::w => .seq (pushWord k w) (.push k b)
lemma eval_pushWord (k : K) (w : List Bool) (s : Store K) :
    Eval (pushWord k w) s (update s k (w++s k)) (2*w.length+1) := by
  induction w with
  | nil => simpa [pushWord] using Eval.skip s
  | cons b w ih =>
    have hp := Eval.push k b (update s k (w++s k))
    have hh := Eval.seq ih hp
    convert hh using 1 <;> simp [pushWord]; omega

lemma eval_unpack_pair (x y : List Bool) :
    Eval unpackRecord (single (0 : Fin 3) (codeWord x++y))
      (both 0 1 y x.reverse) (5*x.length+8) := by
  have he := eval_unpackRecord x y (single (0 : Fin 3) (codeWord x++y)) (by simp) (by simp)
  have hs : update (update (update (single (0 : Fin 3) (codeWord x++y)) 0 y) 1 x.reverse) 2 [] =
      both 0 1 y x.reverse := by
    funext k; fin_cases k <;> simp [single,both]
  simpa only [single_other _ (by decide : (1 : Fin 3)≠0),List.append_nil,hs] using he

namespace Procedure
variable {A B : Type}

def const (ca : A → List Bool) (cb : B → List Bool) (b : B) : Procedure ca cb (fun _ => b) where
  Registers := Unit
  finite := inferInstance
  decEq := inferInstance
  input := ()
  output := ()
  program := .seq (clear ()) (pushWord () (cb b))
  bound := 2*TimeBound.variable + TimeBound.const (2*(cb b).length+3)
  correct a := by
    refine ⟨1+(2*(ca a).length+1)+(2*(cb b).length+1),?_,?_⟩
    · simp; omega
    · exact Eval.seq (eval_clear_single () _) (by simpa [single] using eval_pushWord () (cb b) (fun _ => []))
  size a := by simp; omega

def fst (ca : A → List Bool) (cb : B → List Bool) : Procedure (pairCode ca cb) ca Prod.fst where
  Registers := Fin 3
  finite := inferInstance
  decEq := inferInstance
  input := 0
  output := 2
  program := .seq unpackRecord (.seq (clear 0) (reverse 1 2))
  bound := 12*TimeBound.variable+12
  correct a := by
    refine ⟨1+(5*(ca a.1).length+8)+(1+(2*(cb a.2).length+1)+(2*(ca a.1).length+1)),?_,?_⟩
    · simp; omega
    · exact Eval.seq (eval_unpack_pair (ca a.1) (cb a.2))
        (Eval.seq (eval_clear_both (by decide) _ _)
          (by simpa only [List.reverse_reverse,List.length_reverse] using
            eval_reverse_single (by decide : (1 : Fin 3)≠2) (ca a.1).reverse))
  size a := by simp; omega

def snd (ca : A → List Bool) (cb : B → List Bool) : Procedure (pairCode ca cb) cb Prod.snd where
  Registers := Fin 3
  finite := inferInstance
  decEq := inferInstance
  input := 0
  output := 0
  program := .seq unpackRecord (clear 1)
  bound := 12*TimeBound.variable+12
  correct a := by
    refine ⟨1+(5*(ca a.1).length+8)+(2*(ca a.1).length+1),?_,?_⟩
    · simp; omega
    · apply Eval.seq (eval_unpack_pair (ca a.1) (cb a.2))
      rw [both_comm (by decide : (0 : Fin 3)≠1)]
      simpa only [List.length_reverse] using eval_clear_both (by decide : (1 : Fin 3)≠0) (ca a.1).reverse (cb a.2)
  size a := by simp; omega

def appendWord : Procedure (pairCode id id) id (fun p : List Bool×List Bool => p.1++p.2) where
  Registers := Fin 3
  finite := inferInstance
  decEq := inferInstance
  input := 0
  output := 0
  program := .seq unpackRecord (reverse 1 0)
  bound := 12*TimeBound.variable+12
  correct a := by
    refine ⟨1+(5*a.1.length+8)+(2*a.1.length+1),?_,?_⟩
    · simp; omega
    · apply Eval.seq (eval_unpack_pair a.1 a.2)
      rw [both_comm (by decide : (0 : Fin 3)≠1)]
      simpa only [List.length_reverse,List.reverse_reverse,id_eq] using
        eval_reverse_both (by decide : (1 : Fin 3)≠0) a.1.reverse a.2
  size a := by simp; omega

def reverseWord : Procedure id id (List.reverse : List Bool → List Bool) where
  Registers := Fin 2
  finite := inferInstance
  decEq := inferInstance
  input := 0
  output := 1
  program := reverse 0 1
  bound := 2*TimeBound.variable+1
  correct a := ⟨2*a.length+1,by simp,eval_reverse_single (by decide) a⟩
  size a := by simp; omega

end Procedure
end RationalHitting.StackLanguage

end OAI
end

-- SOURCE OAI.Computability.RationalHitting.ProcedureControl
section


namespace OAI

namespace RationalHitting.StackLanguage
open Function
namespace Procedure
variable {A B : Type} {ca : A → List Bool} {cb : B → List Bool} {f : A → B}

/-- Give a procedure a single external input/output port. The two transfers
are real stack programs; scratch registers remain clean. -/
def toPort (p : Procedure ca cb f) : Procedure ca cb f where
  Registers := p.Registers ⊕ Fin 2
  finite := inferInstance
  decEq := inferInstance
  input := Sum.inr 0
  output := Sum.inr 0
  program := .seq (move (Sum.inr 0) (Sum.inl p.input) (Sum.inr 1))
    (.seq (p.program.rename Sum.inl) (move (Sum.inl p.output) (Sum.inr 0) (Sum.inr 1)))
  bound := 5*p.bound+4*TimeBound.variable+8
  correct a := by
    obtain ⟨t,ht,hp⟩ := p.correct a
    refine ⟨1+(4*(ca a).length+3)+(1+t+(4*(cb (f a)).length+3)),?_,?_⟩
    · have hs := p.size a
      simp only [TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,TimeBound.eval_variable]
      omega
    · exact Eval.seq (Eval.move_single (by simp) (by simp) (by simp) _)
        (Eval.seq (hp.rename_single Sum.inl Sum.inl_injective)
          (Eval.move_single (by simp) (by simp) (by simp) _))
  size a := by
    have hs := p.size a
    simp only [TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,TimeBound.eval_variable]
    omega

end Procedure

def splitPair {K : Type} [DecidableEq K] (a b tmp : K) : Program K :=
  .seq (unpackRecord.rename (threeRegs b tmp a)) (reverse tmp a)

lemma eval_splitPair {K : Type} [DecidableEq K] {a b tmp : K}
    (hab : a≠b) (hat : a≠tmp) (hbt : b≠tmp) (x y : List Bool) :
    Eval (splitPair a b tmp) (single b (codeWord x++y)) (both a b x y) (7*x.length+10) := by
  let f := threeRegs b tmp a
  have hf : Injective f := threeRegs_inj hbt hab.symm hat.symm
  have he := (eval_unpack_pair x y).rename f hf (fun _ => [])
  have hx : extend f (both (0 : Fin 3) 1 y x.reverse) (fun _ => [])=both b tmp y x.reverse := by
    simp only [both,extend_update_store f hf,extend_single f hf]
    rfl
  rw [extend_single f hf,hx] at he
  have hrev := eval_reverse hat.symm (both b tmp y x.reverse)
  have heq : update (update (both b tmp y x.reverse) tmp []) a
      ((both b tmp y x.reverse tmp).reverse++both b tmp y x.reverse a)=both a b x y := by
    funext k
    by_cases ha : k=a <;> by_cases hb : k=b <;> by_cases ht : k=tmp <;>
      simp_all [both,single]
  rw [heq] at hrev
  have hh := Eval.seq he hrev
  convert hh using 1 <;> simp [splitPair,f,threeRegs,both] ; omega

lemma extend_both {K L : Type} [DecidableEq K] [DecidableEq L] (f : K → L) (hf : Injective f)
    (i j : K) (x y : List Bool) :
    extend f (both i j x y) (fun _ => [])=both (f i) (f j) x y := by
  simp only [both,extend_update_store f hf,extend_single f hf]

namespace Procedure
variable {A B C K : Type} [Fintype K] [DecidableEq K]
  {ca : A → List Bool} {cb : B → List Bool} {cc : C → List Bool} {f : A×B → C}

/-- Package an independently proved two-input clean register routine as a
serialized procedure. Its polynomial bound is not an operation oracle: the
actual Eval proof is required. -/
def fromBinary (p : Program K) (i j o : K) (hij : i≠j) (bnd : TimeBound)
    (hp : ∀ a b, ∃ t ≤ bnd.eval ((ca a).length+(cb b).length+1),
      Eval p (both i j (ca a) (cb b)) (single o (cc (f (a,b)))) t)
    (hs : ∀ a b, (cc (f (a,b))).length ≤ bnd.eval ((ca a).length+(cb b).length+1)) :
    Procedure (pairCode ca cb) cc f where
  Registers := K ⊕ Unit
  finite := inferInstance
  decEq := inferInstance
  input := Sum.inl j
  output := Sum.inl o
  program := .seq (splitPair (Sum.inl i) (Sum.inl j) (Sum.inr ())) (p.rename Sum.inl)
  bound := bnd + 7*TimeBound.variable+12
  correct a := by
    obtain ⟨t,ht,he⟩ := hp a.1 a.2
    refine ⟨1+(7*(ca a.1).length+10)+t,?_,?_⟩
    · have hh : (ca a.1).length+(cb a.2).length+1 ≤ (pairCode ca cb a).length+1 := by simp; omega
      have ht' := ht.trans (bnd.monotone hh)
      simp only [TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,TimeBound.eval_variable]
      simp only [pairCode_length] at *
      omega
    · exact Eval.seq (eval_splitPair (by simpa using hij) (by simp) (by simp) _ _)
        (by simpa only [extend_single Sum.inl Sum.inl_injective,extend_both Sum.inl Sum.inl_injective]
          using he.rename (Sum.inl : K → K ⊕ Unit) Sum.inl_injective (fun _ => []))
  size a := by
    have hh : (ca a.1).length+(cb a.2).length+1 ≤ (pairCode ca cb a).length+1 := by simp; omega
    have ht := (hs a.1 a.2).trans (bnd.monotone hh)
    simp only [Prod.mk.eta] at ht
    simp only [TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,TimeBound.eval_variable]
    omega

end Procedure
end RationalHitting.StackLanguage


namespace RationalHitting.StackLanguage
open Function

def boolCode (b : Bool) : List Bool := [b]
@[simp] lemma boolCode_length (b : Bool) : (boolCode b).length=1 := rfl

namespace Procedure
variable {A B K : Type} [Fintype K] [DecidableEq K]
  {ca : A → List Bool} {cb : B → List Bool} {f g : A → B}

def rename (p : Procedure ca cb f) (e : p.Registers → K) (he : Injective e) : Procedure ca cb f where
  Registers := K
  finite := inferInstance
  decEq := inferInstance
  input := e p.input
  output := e p.output
  program := p.program.rename e
  bound := p.bound
  correct a := by
    obtain ⟨t,ht,he'⟩ := p.correct a
    exact ⟨t,ht,he'.rename_single e he⟩
  size := p.size

/-- Deterministic Boolean branching on a serialized pair. Only the selected
finite subprogram runs; the tag is physically consumed. -/
def branch (p : Procedure ca cb f) (q : Procedure ca cb g) :
    Procedure (pairCode boolCode ca) cb (fun a => if a.1 then f a.2 else g a.2) := by
  let R := (p.Registers ⊕ q.Registers) ⊕ Fin 3
  let e₁ : p.toPort.Registers → R := Sum.map Sum.inl Fin.castSucc
  let e₂ : q.toPort.Registers → R := Sum.map Sum.inr Fin.castSucc
  have he₁ : Injective e₁ := Sum.inl_injective.sumMap (Fin.castSucc_injective 2)
  have he₂ : Injective e₂ := Sum.inr_injective.sumMap (Fin.castSucc_injective 2)
  let p' := p.toPort.rename e₁ he₁
  let q' := q.toPort.rename e₂ he₂
  let port : R := Sum.inr 0
  let flag : R := Sum.inr 2
  let tmp : R := Sum.inr 1
  have hfp : flag≠port := by simp [flag,port,R]
  have hft : flag≠tmp := by simp [flag,tmp,R]
  have hpt : port≠tmp := by simp [port,tmp,R]
  have hp : p'.input=port ∧ p'.output=port := ⟨rfl,rfl⟩
  have hq : q'.input=port ∧ q'.output=port := ⟨rfl,rfl⟩
  let P := Program.seq (splitPair flag port tmp)
    (.branch flag .skip (.seq (.drop flag) q'.program) (.seq (.drop flag) p'.program))
  refine {
    Registers := R
    finite := inferInstance
    decEq := inferInstance
    input := port
    output := port
    program := P
    bound := p'.bound+q'.bound+25
    correct := ?_
    size := ?_ }
  · intro a
    have hs := eval_splitPair (a:=flag) (b:=port) (tmp:=tmp) hfp hft hpt
      (boolCode a.1) (ca a.2)
    simp only [boolCode_length] at hs
    have hd : Eval (.drop flag) (both flag port (boolCode a.1) (ca a.2)) (single port (ca a.2)) 1 := by
      have hh := Eval.drop flag (both flag port (boolCode a.1) (ca a.2))
      have hx : update (both flag port (boolCode a.1) (ca a.2)) flag [] = single port (ca a.2) := by
        rw [both_comm hfp]
        simp only [both,update_idem]
        exact update_eq_self_iff.mpr (by simp [hfp])
      rw [both_first hfp] at hh
      change Eval _ _ (update (both flag port (boolCode a.1) (ca a.2)) flag []) 1 at hh
      rw [hx] at hh
      exact hh
    have hlen : (ca a.2).length+1≤(pairCode boolCode ca a).length+1 := by simp
    cases hb : a.1 with
    | false =>
      obtain ⟨t,ht,he⟩ := q'.correct a.2
      rw [hq.1,hq.2] at he
      refine ⟨1+17+(1+(1+1+t)),?_,?_⟩
      · have ht' := ht.trans (q'.bound.monotone hlen)
        simp only [TimeBound.eval_add,TimeBound.eval_numeral]
        omega
      · simp only [Bool.false_eq_true,↓reduceIte]
        exact Eval.seq hs (Eval.branchFalse (ls:=[]) (by simp only [both_first hfp,boolCode,hb]) (Eval.seq hd he))
    | true =>
      obtain ⟨t,ht,he⟩ := p'.correct a.2
      rw [hp.1,hp.2] at he
      refine ⟨1+17+(1+(1+1+t)),?_,?_⟩
      · have ht' := ht.trans (p'.bound.monotone hlen)
        simp only [TimeBound.eval_add,TimeBound.eval_numeral]
        omega
      · simp only [↓reduceIte]
        exact Eval.seq hs (Eval.branchTrue (ls:=[]) (by simp only [both_first hfp,boolCode,hb]) (Eval.seq hd he))
  · intro a
    have hlen : (ca a.2).length+1≤(pairCode boolCode ca a).length+1 := by simp
    have h₁ := (p'.size a.2).trans (p'.bound.monotone hlen)
    have h₂ := (q'.size a.2).trans (q'.bound.monotone hlen)
    simp only [TimeBound.eval_add,TimeBound.eval_numeral]
    split <;> omega

end Procedure
end RationalHitting.StackLanguage


namespace RationalHitting.StackLanguage
open Function

/-- Unary loop count. These symbols are explicitly popped by the loop body. -/
def unaryCode (n : ℕ) : List Bool := List.replicate n true
@[simp] lemma unaryCode_length (n : ℕ) : (unaryCode n).length=n := by simp [unaryCode]
@[simp] lemma unaryCode_zero : unaryCode 0=[] := rfl
@[simp] lemma unaryCode_succ (n : ℕ) : unaryCode (n+1)=true::unaryCode n := rfl

namespace Procedure
variable {A : Type} {ca : A → List Bool} {f : A → A}

def iterateProgram (p : Procedure ca ca f) : Program (p.Registers ⊕ Unit) :=
  .loop (Sum.inr ()) (.seq (p.program.rename Sum.inl) (.drop (Sum.inr ())))

lemma eval_iterateProgram (p : Procedure ca ca f) (hport : p.output=p.input)
    (n : ℕ) (a : A) (B : ℕ) (hb : ∀ i≤n, (ca (f^[i] a)).length≤B) :
    ∃ t≤n*(p.bound.eval (B+1)+3)+1,
    Eval (iterateProgram p) (both (Sum.inl p.input) (Sum.inr ()) (ca a) (unaryCode n))
      (single (Sum.inl p.input) (ca (f^[n] a))) t := by
  induction n generalizing a with
  | zero =>
    refine ⟨1,by simp,?_⟩
    simpa only [unaryCode_zero,both_nil_right (by simp : (Sum.inl p.input : p.Registers ⊕ Unit)≠Sum.inr ()),iterate_zero,id_eq,iterateProgram] using
      (Eval.whileNil (p:=.seq (p.program.rename Sum.inl) (.drop (Sum.inr ())))
        (show both (Sum.inl p.input) (Sum.inr ()) (ca a) [] (Sum.inr ())=[] by simp))
  | succ n ih =>
    obtain ⟨u,hu,he⟩ := p.correct a
    have hsize := hb 0 (by omega)
    simp only [iterate_zero,id_eq] at hsize
    have hu' := hu.trans (p.bound.monotone (Nat.add_le_add_right hsize 1))
    have hb' : ∀ i≤n, (ca (f^[i] (f a))).length≤B := by
      intro i hi
      simpa only [iterate_succ_apply] using hb (i+1) (by omega)
    obtain ⟨v,hv,hev⟩ := ih (f a) hb'
    rw [hport] at he
    have he' := he.rename_both (Sum.inl : p.Registers → p.Registers ⊕ Unit) Sum.inl_injective
      (Sum.inr ()) (unaryCode (n+1)) (by intro k; simp)
    have hd : Eval (.drop (Sum.inr ()))
        (both (Sum.inl p.input) (Sum.inr ()) (ca (f a)) (unaryCode (n+1)))
        (both (Sum.inl p.input) (Sum.inr ()) (ca (f a)) (unaryCode n)) 1 := by
      simpa only [both,both_second,unaryCode_succ,List.tail_cons,update_self,update_idem] using
        Eval.drop (Sum.inr ()) (both (Sum.inl p.input) (Sum.inr ()) (ca (f a)) (unaryCode (n+1)))
    refine ⟨1+(1+u+1)+v,?_,?_⟩
    · nlinarith only [hu',hv]
    · have hh := Eval.whileCons (by simp :
        both (Sum.inl p.input) (Sum.inr ()) (ca a) (unaryCode (n+1)) (Sum.inr ())≠[])
        (Eval.seq he' hd) hev
      simpa only [iterateProgram,iterate_succ_apply] using hh

/-- Bounded iteration is compiled to a real finite loop. The semantic size
invariant is a proof obligation, not a loop oracle or added main hypothesis. -/
def iterate (p : Procedure ca ca f) (Q : TimeBound)
    (hQ : ∀ (n : ℕ) (a : A) (i : ℕ), i≤n →
      (ca (f^[i] a)).length≤Q.eval ((pairCode unaryCode ca (n,a)).length+1)) :
    Procedure (pairCode unaryCode ca) ca (fun a => f^[a.1] a.2) := by
  let q := p.toPort
  let r : Procedure (pairCode unaryCode ca) ca (fun a => f^[a.1] a.2) := {
    Registers := (q.Registers ⊕ Unit) ⊕ Unit
    finite := inferInstance
    decEq := inferInstance
    input := Sum.inl (Sum.inl q.input)
    output := Sum.inl (Sum.inl q.input)
    program := .seq (splitPair (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl q.input)) (Sum.inr ()))
      ((iterateProgram q).rename Sum.inl)
    bound := TimeBound.variable*(q.bound.comp (Q+1)+3)+7*TimeBound.variable+Q+12
    correct a := by
      obtain ⟨t,ht,he⟩ := eval_iterateProgram q rfl a.1 a.2
        (Q.eval ((pairCode unaryCode ca a).length+1)) (by simpa only [Prod.mk.eta] using hQ a.1 a.2)
      refine ⟨1+(7*a.1+10)+t,?_,?_⟩
      · have hn : a.1 ≤ (pairCode unaryCode ca a).length+1 := by simp; omega
        have ht' := ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) 1)
        simp only [TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,
          TimeBound.eval_variable,TimeBound.eval_comp]
        omega
      · have hs := eval_splitPair (tmp:=Sum.inr ()) (by simp : (Sum.inl (Sum.inr ()) : (q.Registers ⊕ Unit) ⊕ Unit)≠Sum.inl (Sum.inl q.input))
          (by simp) (by simp) (unaryCode a.1) (ca a.2)
        simp only [unaryCode_length] at hs
        rw [both_comm (by simp : (Sum.inl (Sum.inr ()) : (q.Registers ⊕ Unit) ⊕ Unit)≠Sum.inl (Sum.inl q.input))] at hs
        exact Eval.seq hs (by
          simpa only [extend_both Sum.inl Sum.inl_injective,
            extend_single Sum.inl Sum.inl_injective] using
            he.rename (Sum.inl : (q.Registers ⊕ Unit) → (q.Registers ⊕ Unit) ⊕ Unit) Sum.inl_injective (fun _ => []))
    size a := by
      have hs := hQ a.1 a.2 a.1 le_rfl
      simp only [Prod.mk.eta] at hs
      simp only [TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,
          TimeBound.eval_variable,TimeBound.eval_comp]
      omega }
  exact r

end Procedure
end RationalHitting.StackLanguage

end OAI
end

-- SOURCE OAI.Computability.RationalHitting.Feasibility
section


namespace OAI

namespace RationalHitting.StackLanguage
open Function
namespace Feasible
variable {A B C D : Type} {ca : A → List Bool} {cb : B → List Bool}
  {cc : C → List Bool} {cd : D → List Bool} {f : A → B} {g : B → C}

theorem id (ca : A → List Bool) : Feasible ca ca _root_.id := ⟨Procedure.identity ca⟩
theorem const (ca : A → List Bool) (cb : B → List Bool) (b : B) :
    Feasible ca cb (fun _ => b) := ⟨Procedure.const ca cb b⟩
theorem comp (hg : Feasible cb cc g) (hf : Feasible ca cb f) : Feasible ca cc (g ∘ f) := by
  obtain ⟨p⟩ := hf; obtain ⟨q⟩ := hg; exact ⟨q.comp p⟩
theorem pair {f : A → B} {g : A → C} (hf : Feasible ca cb f) (hg : Feasible ca cc g) :
    Feasible ca (pairCode cb cc) (fun a => (f a,g a)) := by
  obtain ⟨p⟩ := hf; obtain ⟨q⟩ := hg; exact ⟨p.pair q⟩
theorem fst (ca : A → List Bool) (cb : B → List Bool) :
    Feasible (pairCode ca cb) ca Prod.fst := ⟨Procedure.fst ca cb⟩
theorem snd (ca : A → List Bool) (cb : B → List Bool) :
    Feasible (pairCode ca cb) cb Prod.snd := ⟨Procedure.snd ca cb⟩
theorem prodMap {f : A → B} {g : C → D} (hf : Feasible ca cb f) (hg : Feasible cc cd g) :
    Feasible (pairCode ca cc) (pairCode cb cd) (Prod.map f g) :=
  (hf.comp (fst ca cc)).pair (hg.comp (snd ca cc))
theorem recode {A' B' : Type} (hf : Feasible ca cb f) (ca' : A' → List Bool)
    (cb' : B' → List Bool) (f' : A' → B') (e : A' → A)
    (hi : ∀ a,ca (e a)=ca' a) (ho : ∀ a,cb (f (e a))=cb' (f' a)) : Feasible ca' cb' f' := by
  obtain ⟨p⟩ := hf; exact ⟨p.recode ca' cb' f' e hi ho⟩
theorem of_eq {g : A → B} (hf : Feasible ca cb f) (h : ∀ a,f a=g a) : Feasible ca cb g := by
  have : f=g := funext h
  simpa only [this] using hf

theorem branch {f g : A → B} (hf : Feasible ca cb f) (hg : Feasible ca cb g) :
    Feasible (pairCode boolCode ca) cb (fun a => if a.1 then f a.2 else g a.2) := by
  obtain ⟨p⟩ := hf; obtain ⟨q⟩ := hg; exact ⟨p.branch q⟩
theorem cond {c : A → Bool} {f g : A → B} (hc : Feasible ca boolCode c)
    (hf : Feasible ca cb f) (hg : Feasible ca cb g) :
    Feasible ca cb (fun a => if c a then f a else g a) :=
  (hf.branch hg).comp (hc.pair (id ca))

theorem iterate {f : A → A} (hf : Feasible ca ca f) (Q : TimeBound)
    (hQ : ∀ (n : ℕ) (a : A) (i : ℕ), i≤n →
      (ca (f^[i] a)).length≤Q.eval ((pairCode unaryCode ca (n,a)).length+1)) :
    Feasible (pairCode unaryCode ca) ca (fun a => f^[a.1] a.2) := by
  obtain ⟨p⟩ := hf; exact ⟨p.iterate Q hQ⟩

theorem appendWord : Feasible (pairCode _root_.id _root_.id) _root_.id
    (fun a : List Bool×List Bool => a.1++a.2) := ⟨Procedure.appendWord⟩
theorem reverseWord : Feasible _root_.id _root_.id (List.reverse : List Bool → List Bool) :=
  ⟨Procedure.reverseWord⟩

end Feasible
end RationalHitting.StackLanguage


namespace RationalHitting.TimeBound

def power (p : TimeBound) : ℕ → TimeBound
  | 0 => 1
  | n+1 => power p n*p
instance : Pow TimeBound ℕ := ⟨power⟩
@[simp] lemma eval_pow (p : TimeBound) (k n : ℕ) : (p^k).eval n=(p.eval n)^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (p^k*p).eval n=(p.eval n)^(k+1)
    rw [eval_mul,ih,pow_succ]
end RationalHitting.TimeBound


namespace RationalHitting.StackLanguage
open Function

lemma add_bits_length (a b : ℕ) : (a+b).bits.length≤a.bits.length+b.bits.length := by
  have hh := wordValue_lt (addWord a.bits b.bits)
  simp only [addWord_value,wordValue_bits] at hh
  exact (by rw [Nat.size_eq_bits_len,Nat.size_le]; exact hh :
    (a+b).bits.length≤(addWord a.bits b.bits).length) |>.trans (addWord_length _ _)

lemma eval_normalize_single {K : Type} [DecidableEq K] {a tmp flag : K}
    (hat : a≠tmp) (haf : a≠flag) (htf : tmp≠flag) (w : List Bool) :
    ∃ t≤7*w.length+16, Eval (normalize a tmp flag) (single a w)
      (single a (wordValue w).bits) t := by
  obtain ⟨t,ht,he⟩ := eval_normalize hat haf htf (single a w)
  have hx : update (update (update (single a w) a (normalizeWord w)) tmp []) flag []=
      single a (wordValue w).bits := by
    funext k
    by_cases ha : k=a <;> by_cases ht : k=tmp <;> by_cases hf : k=flag <;>
      simp_all [single]
  rw [single_self,hx] at he
  refine ⟨t,?_,he⟩
  simpa [hat.symm,haf.symm] using ht

def addClean : Program (Fin 5) := .seq (add 0 1 2 3 4) (normalize 0 3 4)
lemma eval_addClean (a b : ℕ) : ∃ t≤50*(a.bits.length+b.bits.length+1)^2,
    Eval addClean (both (0 : Fin 5) 1 a.bits b.bits) (single 0 (a+b).bits) t := by
  obtain ⟨t,ht,he⟩ := eval_add (a:=(0 : Fin 5)) (b:=1) (out:=2) (tmp:=3) (flag:=4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (both 0 1 a.bits b.bits)
  have hx : update (update (update (update (update (both (0 : Fin 5) 1 a.bits b.bits)
      0 (addWord a.bits b.bits)) 1 []) 2 []) 3 []) 4 []=single 0 (addWord a.bits b.bits) := by
    funext k; fin_cases k <;> simp [single,both]
  simp only [both_first (by decide : (0 : Fin 5)≠1),both_second,hx] at he
  obtain ⟨u,hu,he'⟩ := eval_normalize_single (a:=(0 : Fin 5)) (tmp:=3) (flag:=4)
    (by decide) (by decide) (by decide) (addWord a.bits b.bits)
  simp only [addWord_value,wordValue_bits] at he'
  refine ⟨1+t+u,?_,Eval.seq he he'⟩
  have hl := addWord_length a.bits b.bits
  simp [both,single] at ht
  nlinarith only [ht,hu,hl,Nat.zero_le (a.bits.length^2),Nat.zero_le (b.bits.length^2)]

namespace Procedure

def binaryAdd : Procedure (pairCode Nat.bits Nat.bits) Nat.bits (fun a => a.1+a.2) :=
  fromBinary addClean 0 1 0 (by decide) (50*TimeBound.variable^2)
    (by intro a b; simpa using eval_addClean a b) (by
      intro a b
      have h := add_bits_length a b
      simp
      nlinarith only [h,Nat.zero_le ((a.bits.length+b.bits.length)^2)])

def binaryMul : Procedure (pairCode Nat.bits Nat.bits) Nat.bits (fun a => a.1*a.2) :=
  fromBinary multiplyClean 0 1 0 (by decide) (200*(TimeBound.variable+1)^4)
    (by
      intro a b
      obtain ⟨t,ht,he⟩ := eval_multiplyClean (both (0 : Fin 8) 1 a.bits b.bits)
        (by intro k hk; simp [both,single,show k≠0 by omega,show k≠1 by omega])
        (a.bits.length+b.bits.length+1) (by simp; omega) (by simp; omega)
      have hx : update (update (both (0 : Fin 8) 1 a.bits b.bits) 0 (a*b).bits) 1 []=
          single 0 (a*b).bits := by funext k; by_cases h0 : k=0 <;> by_cases h1 : k=1 <;> simp_all [both,single]
      simp only [both_first (by decide : (0 : Fin 8)≠1),both_second,wordValue_bits,hx] at he
      exact ⟨t,ht,he⟩)
    (by
      intro a b
      have hl : (a*b).bits.length≤a.bits.length+b.bits.length := by
        simpa only [wordValue_bits] using product_bits_length a.bits b.bits
      have hpow : a.bits.length+b.bits.length+2≤(a.bits.length+b.bits.length+2)^4 :=
        Nat.le_self_pow (by omega) _
      simp only [TimeBound.eval_mul,TimeBound.eval_numeral,TimeBound.eval_pow,
        TimeBound.eval_add,TimeBound.eval_variable,]
      simp only [Nat.add_assoc, show (1:ℕ)+1=2 from rfl] at hpow ⊢
      omega)

end Procedure
namespace Feasible

theorem binaryAdd : Feasible (pairCode Nat.bits Nat.bits) Nat.bits (fun a => a.1+a.2) :=
  ⟨Procedure.binaryAdd⟩
theorem binaryMul : Feasible (pairCode Nat.bits Nat.bits) Nat.bits (fun a => a.1*a.2) :=
  ⟨Procedure.binaryMul⟩

theorem unaryAdd : Feasible (pairCode unaryCode unaryCode) unaryCode (fun a => a.1+a.2) := by
  exact appendWord.recode _ _ _ (fun a => (unaryCode a.1,unaryCode a.2))
    (by intro a; rfl) (by intro a; simp only [unaryCode,id_eq,List.replicate_append_replicate])

end Feasible
end RationalHitting.StackLanguage

end OAI
end

-- SOURCE OAI.Computability.RationalHitting.Tabulation
section


namespace OAI

namespace RationalHitting.StackLanguage
open Function

/-- Reusable dense records. Individual word lengths need not be fixed. -/
def listCode {A : Type} (ca : A → List Bool) (l : List A) : List Bool :=
  l.flatMap (fun a => codeWord (ca a))
@[simp] lemma listCode_nil {A : Type} (ca : A → List Bool) : listCode ca []=[] := rfl
@[simp] lemma listCode_cons {A : Type} (ca : A → List Bool) (a : A) (l : List A) :
    listCode ca (a::l)=codeWord (ca a)++listCode ca l := rfl
@[simp] lemma listCode_append {A : Type} (ca : A → List Bool) (l m : List A) :
    listCode ca (l++m)=listCode ca l++listCode ca m := by simp [listCode]
@[simp] lemma listCode_singleton {A : Type} (ca : A → List Bool) (a : A) :
    listCode ca [a]=codeWord (ca a) := by simp
lemma length_le_listCode {A : Type} (ca : A → List Bool) (l : List A) :
    l.length≤(listCode ca l).length := by
  induction l with
  | nil => simp
  | cons a l ih => simp; omega
lemma listCode_length_le {A : Type} (ca : A → List Bool) (l : List A) (B : ℕ)
    (h : ∀ a∈l,(ca a).length≤B) : (listCode ca l).length≤l.length*(2*B+1) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have ht := ih (by intro b hb; exact h b (by simp [hb]))
    simp
    nlinarith only [ht,ha]
lemma listCode_element {A : Type} (ca : A → List Bool) (l : List A) (a : A) (h : a∈l) :
    (ca a).length≤(listCode ca l).length := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl|h
    · simp; omega
    · have ht := ih h; simp; omega

namespace Feasible
variable {A B : Type} {ca : A → List Bool} {cb : B → List Bool}

theorem listCons (ca : A → List Bool) :
    Feasible (pairCode ca (listCode ca)) (listCode ca) (fun a => a.1::a.2) :=
  (id (pairCode ca (listCode ca))).recode _ _ _ _root_.id (by intro a; rfl) (by intro a; rfl)

theorem listSingleton (ca : A → List Bool) : Feasible ca (listCode ca) (fun a => [a]) :=
  (listCons ca).comp ((id ca).pair (const ca (listCode ca) []))

theorem listAppend (ca : A → List Bool) :
    Feasible (pairCode (listCode ca) (listCode ca)) (listCode ca) (fun a => a.1++a.2) :=
  appendWord.recode _ _ _ (fun a => (listCode ca a.1,listCode ca a.2))
    (by intro a; rfl) (by intro a; exact (listCode_append ca a.1 a.2).symm)

end Feasible
end RationalHitting.StackLanguage


namespace RationalHitting.StackLanguage
open Function

namespace Feasible

theorem unarySucc : Feasible unaryCode unaryCode Nat.succ := by
  exact (unaryAdd.comp ((id unaryCode).pair (const unaryCode unaryCode 1))).of_eq
    (by intro n; rfl)

end Feasible

/-- A complete uniform table-building step: evaluation of a compiled callback,
indexed counter update, and append of an escaped dense record. -/
def tableStep {A B : Type} (f : A × ℕ → B) (a : A × (ℕ × List B)) : A × (ℕ × List B) :=
  (a.1, (a.2.1+1, a.2.2 ++ [f (a.1,a.2.1)]))

def tableStateCode {A B : Type} (ca : A → List Bool) (cb : B → List Bool) :=
  pairCode ca (pairCode unaryCode (listCode cb))

@[simp] lemma tableStateCode_length {A B : Type} (ca : A → List Bool)
    (cb : B → List Bool) (a : A × (ℕ × List B)) :
    (tableStateCode ca cb a).length = 2*(ca a.1).length+2*a.2.1+(listCode cb a.2.2).length+2 := by
  simp [tableStateCode]; omega

lemma tableStep_iterate_fields {A B : Type} (f : A × ℕ → B) (a : A × (ℕ × List B)) (j : ℕ) :
    ((tableStep f)^[j] a).1 = a.1 ∧ ((tableStep f)^[j] a).2.1 = a.2.1+j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply']
    simp [tableStep,ih.1,ih.2,Nat.add_assoc]

lemma tableStep_iterate_size {A B : Type} {ca : A → List Bool} {cb : B → List Bool}
    {f : A × ℕ → B} (p : Procedure (pairCode ca unaryCode) cb f)
    (n : ℕ) (a : A × (ℕ × List B)) (j : ℕ) (hj : j≤n) :
    (tableStateCode ca cb ((tableStep f)^[j] a)).length ≤
      (TimeBound.variable*(2*p.bound+4)).eval
        ((pairCode unaryCode (tableStateCode ca cb) (n,a)).length+1) := by
  let N := (pairCode unaryCode (tableStateCode ca cb) (n,a)).length+1
  let P := p.bound.eval N
  have hN : N = 2*n+2*(ca a.1).length+2*a.2.1+(listCode cb a.2.2).length+4 := by
    dsimp [N]
    simp only [pairCode_length,unaryCode_length,tableStateCode_length]
    omega
  have hb : ∀ j≤n, (tableStateCode ca cb ((tableStep f)^[j] a)).length ≤
      (tableStateCode ca cb a).length+j*(2*P+3) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have ih := ih (by omega)
      have hh := tableStep_iterate_fields f a j
      have hf : (cb (f (((tableStep f)^[j] a).1,((tableStep f)^[j] a).2.1))).length≤P := by
        refine (p.size _).trans (p.bound.monotone ?_)
        simp only [pairCode_length,unaryCode_length,hh.1,hh.2]
        omega
      rw [iterate_succ_apply']
      simp only [tableStateCode_length,tableStep,listCode_append,
        listCode_singleton,List.length_append,codeWord_length] at *
      nlinarith only [ih,hf]
  have hb' := hb j hj
  have hbase : (tableStateCode ca cb a).length≤N := by
    rw [tableStateCode_length,hN]; omega
  have hjN : j≤N := by omega
  change _ ≤ N*(2*P+4)
  nlinarith only [hb',hbase,Nat.mul_le_mul_right (2*P+3) hjN]

lemma tableStep_iterate_start {A B : Type} (f : A × ℕ → B) (a : A) (n : ℕ) :
    (tableStep f)^[n] (a,0,[]) = (a,n,(List.range n).map (fun i => f (a,i))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',ih]
    simp [tableStep,List.range_succ]

namespace Feasible
variable {A B : Type} {ca : A → List Bool} {cb : B → List Bool} {f : A × ℕ → B}

theorem tableStep (hf : Feasible (pairCode ca unaryCode) cb f) :
    Feasible (tableStateCode ca cb) (tableStateCode ca cb) (StackLanguage.tableStep f) := by
  have ha := fst ca (pairCode unaryCode (listCode cb))
  have hr := snd ca (pairCode unaryCode (listCode cb))
  have hi := (fst unaryCode (listCode cb)).comp hr
  have hl := (snd unaryCode (listCode cb)).comp hr
  have hv := hf.comp (ha.pair hi)
  exact (ha.pair ((unarySucc.comp hi).pair
    ((listAppend cb).comp (hl.pair ((listSingleton cb).comp hv))))).of_eq (by intro a; rfl)

/-- Polynomial-time tabulation of an arbitrary polynomial-time callback.
The construction uses only one finite stack program, including all indexing,
record layout, and loop control; the counter is unary. -/
theorem tabulate (hf : Feasible (pairCode ca unaryCode) cb f) :
    Feasible (pairCode unaryCode ca) (listCode cb)
      (fun a => (List.range a.1).map (fun i => f (a.2,i))) := by
  obtain ⟨p⟩ := hf
  have ht := tableStep (show Feasible (pairCode ca unaryCode) cb f from ⟨p⟩)
  have hi := ht.iterate (TimeBound.variable*(2*p.bound+4)) (tableStep_iterate_size p)
  have ha := snd unaryCode ca
  have hn := fst unaryCode ca
  have hinit := ha.pair ((const (pairCode unaryCode ca) unaryCode 0).pair
    (const (pairCode unaryCode ca) (listCode cb) []))
  have he := hi.comp (hn.pair hinit)
  have ho := ((snd unaryCode (listCode cb)).comp (snd ca (pairCode unaryCode (listCode cb)))).comp he
  exact ho.of_eq (by intro a; simp only [comp_apply,tableStep_iterate_start])

end Feasible
end RationalHitting.StackLanguage


namespace RationalHitting.StackLanguage

/-- Canonical storage format for the compositional finite-program proofs. -/
class Coding (A : Type) where
  code : A → List Bool
export Coding (code)

instance : Coding ℕ := ⟨Nat.bits⟩
instance : Coding Bool := ⟨boolCode⟩
instance {A B : Type} [Coding A] [Coding B] : Coding (A×B) := ⟨pairCode code code⟩
instance {A : Type} [Coding A] : Coding (List A) := ⟨listCode code⟩
instance {A : Type} [Coding A] (P : A → Prop) : Coding {a // P a} := ⟨fun a => code a.val⟩

structure Unary where
  val : ℕ
  deriving DecidableEq
instance : Coding Unary := ⟨fun n => unaryCode n.val⟩

structure BitWord where
  val : List Bool
  deriving DecidableEq
instance : Coding BitWord := ⟨BitWord.val⟩

/-- Polynomial time means a concrete finite clean stack program and actual
step bound, through Procedure. It is not machine advice or an oracle. -/
@[fun_prop] def Poly {A B : Type} [Coding A] [Coding B] (f : A → B) : Prop :=
  Feasible code code f

namespace Poly
open Function
variable {A B C D : Type} [Coding A] [Coding B] [Coding C] [Coding D]

@[fun_prop] theorem id : Poly (fun a : A => a) := Feasible.id code
@[fun_prop] theorem const (b : B) : Poly (fun _ : A => b) := Feasible.const code code b
@[fun_prop] theorem comp {f : A → B} {g : B → C} (hg : Poly g) (hf : Poly f) :
    Poly (fun a => g (f a)) := Feasible.comp hg hf
@[fun_prop] theorem pair {f : A → B} {g : A → C} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => (f a,g a)) := Feasible.pair hf hg
@[fun_prop] theorem fst : Poly (Prod.fst : A×B → A) := Feasible.fst code code
@[fun_prop] theorem snd : Poly (Prod.snd : A×B → B) := Feasible.snd code code
@[fun_prop] theorem subtypeVal (P : A → Prop) : Poly (Subtype.val : {a // P a} → A) :=
  (Feasible.id (code : A → List Bool)).recode _ _ _ Subtype.val (by intro a; rfl) (by intro a; rfl)

theorem subtypeMk {f : A → B} {P : B → Prop} (hf : Poly f) (h : ∀ a,P (f a)) :
    Poly (fun a => (⟨f a,h a⟩ : {b // P b})) :=
  hf.recode _ _ _ _root_.id (by intro a; rfl) (by intro a; rfl)

theorem of_eq {f g : A → B} (hf : Poly f) (h : ∀ a,f a=g a) : Poly g :=
  Feasible.of_eq hf h

@[fun_prop] theorem cond {c : A → Bool} {f g : A → B} (hc : Poly c)
    (hf : Poly f) (hg : Poly g) : Poly (fun a => if c a then f a else g a) :=
  Feasible.cond hc hf hg

@[fun_prop] theorem natAdd : Poly (fun a : ℕ×ℕ => a.1+a.2) := Feasible.binaryAdd
@[fun_prop] theorem natMul : Poly (fun a : ℕ×ℕ => a.1*a.2) := Feasible.binaryMul

@[fun_prop] theorem unarySucc : Poly (fun a : Unary => Unary.mk (a.val+1)) :=
  Feasible.unarySucc.recode _ _ _ Unary.val (by intro a; rfl) (by intro a; rfl)
@[fun_prop] theorem unaryAdd : Poly (fun a : Unary×Unary => Unary.mk (a.1.val+a.2.val)) :=
  Feasible.unaryAdd.recode _ _ _ (fun a => (a.1.val,a.2.val)) (by intro a; rfl) (by intro a; rfl)

@[fun_prop] theorem listCons : Poly (fun a : A×List A => a.1::a.2) := Feasible.listCons code
@[fun_prop] theorem listSingleton : Poly (fun a : A => [a]) := Feasible.listSingleton code
@[fun_prop] theorem listAppend : Poly (fun a : List A×List A => a.1++a.2) := Feasible.listAppend code
@[fun_prop] theorem wordAppend : Poly (fun a : BitWord×BitWord => BitWord.mk (a.1.val++a.2.val)) :=
  Feasible.appendWord.recode _ _ _ (fun a => (a.1.val,a.2.val)) (by intro a; rfl) (by intro a; rfl)

theorem tabulate {f : A×Unary → B} (hf : Poly f) :
    Poly (fun a : Unary×A => (List.range a.1.val).map (fun i => f (a.2,⟨i⟩))) := by
  have h := hf.recode (pairCode (code : A→List Bool) unaryCode) code
    (fun a : A×ℕ => f (a.1,⟨a.2⟩)) (fun a => (a.1,Unary.mk a.2))
    (by intro a; rfl) (by intro a; rfl)
  exact h.tabulate.recode _ _ _ (fun a => (a.1.val,a.2)) (by intro a; rfl) (by intro a; rfl)

example : Poly (fun a : ℕ×ℕ => a.1*a.2+a.2) := by fun_prop
example : Poly (fun a : (ℕ×ℕ)×ℕ => (a.1.1+a.2,a.1.2*a.2)) := by fun_prop

end Poly
end RationalHitting.StackLanguage

end OAI
end

-- SOURCE OAI.Computability.RationalHitting.ListProcedures
section


namespace OAI

namespace RationalHitting.StackLanguage
open Function

namespace Procedure

def padEmpty (w : List Bool) : Procedure _root_.id _root_.id
    (fun a : List Bool => if a=[] then w else a) where
  Registers := Unit
  finite := inferInstance
  decEq := inferInstance
  input := ()
  output := ()
  program := .branch () (pushWord () w) .skip .skip
  bound := TimeBound.variable+TimeBound.const (2*w.length+3)
  correct a := by
    cases a with
    | nil =>
      refine ⟨1+(2*w.length+1),by simp,?_⟩
      have h := eval_pushWord () w (single () [])
      simp only [single_self,List.append_nil] at h
      have e : update (single () []) () w=single () w := by simp [single]
      rw [e] at h
      exact Eval.branchNone (by simp) h
    | cons b a =>
      refine ⟨2,by simp; omega,?_⟩
      cases b
      · exact Eval.branchFalse (ls:=a) (by simp [single]) (Eval.skip _)
      · exact Eval.branchTrue (ls:=a) (by simp [single]) (Eval.skip _)
  size a := by split_ifs <;> simp_all <;> omega

def wordEmpty : Procedure _root_.id boolCode (fun a : List Bool => a.isEmpty) where
  Registers := Unit
  finite := inferInstance
  decEq := inferInstance
  input := ()
  output := ()
  program := .branch () (.push () true) (.seq (clear ()) (.push () false))
    (.seq (clear ()) (.push () false))
  bound := 2*TimeBound.variable+4
  correct a := by
    cases a with
    | nil =>
      refine ⟨2,by simp,?_⟩
      have h : Eval (.push () true) (single () []) (single () (boolCode true)) 1 := by
        simpa [single,boolCode] using Eval.push () true (single () [])
      exact Eval.branchNone (by simp) h
    | cons b a =>
      have h := Eval.seq (eval_clear_single () (b::a)) (Eval.push () false (fun _ : Unit => []))
      have h' : Eval (.seq (clear ()) (.push () false)) (single () (b::a))
          (single () (boolCode false)) (2*(b::a).length+3) := by
        convert h using 1 <;> simp [single,boolCode]; omega
      refine ⟨1+(2*(b::a).length+3),by simp; omega,?_⟩
      cases b
      · exact Eval.branchFalse (ls:=a) (by simp [single]) h'
      · exact Eval.branchTrue (ls:=a) (by simp [single]) h'
  size a := by simp

end Procedure

namespace Feasible
variable {A : Type} (ca : A → List Bool)

theorem listUncons (z : A) : Feasible (listCode ca) (pairCode ca (listCode ca))
    (fun a => (a.headD z,a.tail)) := by
  refine (show Feasible _root_.id _root_.id _ from ⟨Procedure.padEmpty (codeWord (ca z))⟩).recode
    _ _ _ (listCode ca) (by intro a; rfl) ?_
  intro a
  cases a with
  | nil => simp [pairCode]
  | cons b a =>
    have hne : codeWord (ca b)++listCode ca a≠[] := by
      intro h
      have := congrArg List.length h
      simp at this
    simp [pairCode,hne]

theorem listTail (z : A) : Feasible (listCode ca) (listCode ca) List.tail :=
  (snd ca (listCode ca)).comp (listUncons ca z)

theorem listHeadD (z : A) : Feasible (listCode ca) ca (fun a => a.headD z) :=
  (fst ca (listCode ca)).comp (listUncons ca z)

theorem listEmpty : Feasible (listCode ca) boolCode (List.isEmpty : List A → Bool) := by
  refine (show Feasible _root_.id boolCode _ from ⟨Procedure.wordEmpty⟩).recode
    _ _ _ (listCode ca) (by intro a; rfl) ?_
  intro a
  cases a with
  | nil => rfl
  | cons b a =>
    cases h : ca b <;> simp [listCode,codeWord,h]

end Feasible

lemma listCode_tail_le {A : Type} (ca : A → List Bool) (a : List A) :
    (listCode ca a.tail).length≤(listCode ca a).length := by
  cases a <;> simp

lemma listCode_iterate_tail_le {A : Type} (ca : A → List Bool) (a : List A) (n : ℕ) :
    (listCode ca (List.tail^[n] a)).length≤(listCode ca a).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply']
    exact (listCode_tail_le ca _).trans ih

namespace Poly
variable {A : Type} [Coding A]

@[fun_prop] theorem listTail [Inhabited A] : Poly (List.tail : List A → List A) :=
  Feasible.listTail code default
@[fun_prop] theorem listHeadD (z : A) : Poly (fun a : List A => a.headD z) :=
  Feasible.listHeadD code z
@[fun_prop] theorem listEmpty : Poly (List.isEmpty : List A → Bool) := Feasible.listEmpty code

theorem iterate {f : A → A} (hf : Poly f) (Q : TimeBound)
    (hQ : ∀ (n : ℕ) (a : A) (i : ℕ), i≤n →
      (code (f^[i] a)).length≤Q.eval ((pairCode unaryCode code (n,a)).length+1)) :
    Poly (fun a : Unary×A => f^[a.1.val] a.2) :=
  (Feasible.iterate hf Q hQ).recode _ _ _ (fun a => (a.1.val,a.2))
    (by intro a; rfl) (by intro a; rfl)

theorem listDrop [Inhabited A] : Poly (fun a : Unary×List A => a.2.drop a.1.val) := by
  have hh := (listTail (A:=A)).iterate TimeBound.variable (by
    intro n a i hi
    have h := listCode_iterate_tail_le (code : A → List Bool) a i
    simp only [TimeBound.eval_variable,pairCode_length,unaryCode_length]
    change (listCode code (List.tail^[i] a)).length≤_ at ⊢
    change _≤2*n+1+(listCode code a).length+1
    omega)
  refine hh.of_eq ?_
  intro a
  exact List.tail_iterate _ _

theorem listGetD [Inhabited A] (z : A) :
    Poly (fun a : Unary×List A => (a.2.drop a.1.val).headD z) :=
  (listHeadD z).comp listDrop

end Poly
end RationalHitting.StackLanguage


namespace RationalHitting.StackLanguage
open Function

/-- Count record delimiters, skipping both the escape bit and payload bit. -/
def recordCount : List Bool → ℕ
  | [] => 0
  | true::w => recordCount w+1
  | false::[] => 0
  | false::_::w => recordCount w

@[simp] lemma recordCount_false (w : List Bool) : recordCount (false::w)=recordCount w.tail := by
  cases w <;> rfl

def countRecordsBody : Program (Fin 2) :=
  .branch 0 .skip (.seq (.drop 0) (.drop 0)) (.seq (.drop 0) (.push 1 true))
def countRecords : Program (Fin 2) := .loop 0 countRecordsBody

lemma drop_both_left (w v : List Bool) :
    Eval (.drop (0 : Fin 2)) (both 0 1 w v) (both 0 1 w.tail v) 1 := by
  convert Eval.drop (0 : Fin 2) (both 0 1 w v) using 1
  funext k; fin_cases k <;> simp [both,single]
lemma push_both_right (w v : List Bool) (b : Bool) :
    Eval (.push (1 : Fin 2) b) (both 0 1 w v) (both 0 1 w (b::v)) 1 := by
  simpa [both] using Eval.push (1 : Fin 2) b (both 0 1 w v)

lemma eval_countRecords (w v : List Bool) : ∃ t≤5*w.length+1,
    Eval countRecords (both 0 1 w v)
      (single 1 (unaryCode (recordCount w)++v)) t := by
  cases w with
  | nil =>
    refine ⟨1,by simp,?_⟩
    simpa [countRecords,both,single,recordCount,unaryCode] using
      (Eval.whileNil (p:=countRecordsBody) (show both (0 : Fin 2) 1 [] v 0=[] by simp [both,single]))
  | cons b w =>
    cases b with
    | false =>
      obtain ⟨t,ht,he⟩ := eval_countRecords w.tail v
      have hb : Eval countRecordsBody (both 0 1 (false::w) v) (both 0 1 w.tail v) 4 :=
        Eval.branchFalse (ls:=w) (by simp [both,single])
          (Eval.seq (drop_both_left (false::w) v) (drop_both_left w v))
      refine ⟨1+4+t,?_,?_⟩
      · simp at ht ⊢; omega
      · simpa only [recordCount_false,countRecords] using Eval.whileCons (by simp [both,single]) hb he
    | true =>
      obtain ⟨t,ht,he⟩ := eval_countRecords w (true::v)
      have hb : Eval countRecordsBody (both 0 1 (true::w) v) (both 0 1 w (true::v)) 4 :=
        Eval.branchTrue (ls:=w) (by simp [both,single])
          (Eval.seq (drop_both_left (true::w) v) (push_both_right w v true))
      have hout : unaryCode (recordCount w)++true::v=unaryCode (recordCount (true::w))++v := by
        simp only [recordCount,unaryCode,List.replicate_add,List.replicate_one,List.append_assoc,
          List.singleton_append]
      rw [hout] at he
      exact ⟨1+4+t,by simp at ht ⊢;omega,Eval.whileCons (by simp [both,single]) hb he⟩
termination_by w.length

lemma recordCount_codeWord (w tail : List Bool) :
    recordCount (codeWord w++tail)=recordCount tail+1 := by
  induction w with
  | nil => rfl
  | cons b w ih => simpa [codeWord,recordCount] using ih

lemma recordCount_listCode {A : Type} (ca : A → List Bool) (l : List A) :
    recordCount (listCode ca l)=l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [recordCount_codeWord,ih]

namespace Procedure

def listLength {A : Type} (ca : A → List Bool) : Procedure (listCode ca) unaryCode List.length where
  Registers := Fin 2
  finite := inferInstance
  decEq := inferInstance
  input := 0
  output := 1
  program := countRecords
  bound := 5*TimeBound.variable+1
  correct a := by
    obtain ⟨t,ht,he⟩ := eval_countRecords (listCode ca a) []
    refine ⟨t,by simp;omega,?_⟩
    simpa [both_nil_right (by decide : (0 : Fin 2)≠1),recordCount_listCode] using he
  size a := by
    have hh := length_le_listCode ca a
    simpa only [unaryCode_length,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,
      TimeBound.eval_variable] using (by omega : a.length≤5*((listCode ca a).length+1)+1)

end Procedure
namespace Poly

@[fun_prop] theorem listLength {A : Type} [Coding A] : Poly (fun a : List A => Unary.mk a.length) :=
  (show Feasible (listCode code) unaryCode List.length from ⟨Procedure.listLength code⟩).recode
    _ _ _ _root_.id (by intro a; rfl) (by intro a; rfl)

end Poly
end RationalHitting.StackLanguage


namespace RationalHitting.StackLanguage
open Function

lemma range_map_drop_headD {A : Type} (l : List A) (z : A) :
    (List.range l.length).map (fun i => (l.drop i).headD z) = l := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map,List.getElem_range]
    rw [List.headD_eq_getD, List.getD_eq_getElem]
    · exact List.getElem_drop
    · simp;omega

namespace Poly
variable {A B C : Type} [Coding A] [Coding B] [Coding C]

theorem listMap [Inhabited B] {f : A×B → C} (hf : Poly f) :
    Poly (fun a : A×List B => a.2.map (fun b => f (a.1,b))) := by
  have hb : Poly (fun a : (A×List B)×Unary => (a.1.2.drop a.2.val).headD default) :=
    (listGetD (default : B)).comp (show Poly (fun a : (A×List B)×Unary => (a.2,a.1.2)) by fun_prop)
  have hg := hf.comp ((show Poly (fun a : (A×List B)×Unary => a.1.1) by fun_prop).pair hb)
  have ht := hg.tabulate.comp
    ((listLength.comp (show Poly (Prod.snd : A×List B → List B) from snd)).pair
      (show Poly (fun a : A×List B => a) from id))
  refine ht.of_eq ?_
  intro a
  have hh := congrArg (List.map (fun b => f (a.1,b))) (range_map_drop_headD a.2 default)
  rw [List.map_map] at hh
  exact hh

end Poly
end RationalHitting.StackLanguage

end OAI
end

-- SOURCE OAI.Computability.RationalHitting.SignedArithmetic
section


namespace OAI

namespace RationalHitting.StackLanguage
open Function

def intCode (z : ℤ) : List Bool := pairCode boolCode Nat.bits (decide (z<0),z.natAbs)
instance : Coding ℤ := ⟨intCode⟩
@[simp] lemma intCode_length (z : ℤ) : (intCode z).length=z.natAbs.bits.length+3 := by
  simp [intCode];omega

lemma nat_bits_mono {a b : ℕ} (h : a≤b) : a.bits.length≤b.bits.length :=
  by simpa only [Nat.size_eq_bits_len] using Nat.size_le_size h

lemma difference_bits_length (a b : ℕ) :
    ((a:ℤ)-(b:ℤ)).natAbs.bits.length≤a.bits.length+b.bits.length := by
  have h := Int.natAbs_sub_le (a:ℤ) (b:ℤ)
  simp only [Int.natAbs_natCast] at h
  exact (nat_bits_mono h).trans (add_bits_length a b)

def differenceAbs : Program (Fin 5) := .seq signedDifference (clear 3)
def differenceSign : Program (Fin 5) := .seq signedDifference (clear 0)

lemma eval_difference_base (a b : ℕ) : ∃ t≤100*(a.bits.length+b.bits.length+1),
    Eval signedDifference (both (0 : Fin 5) 1 a.bits b.bits)
      (both 0 3 (((a:ℤ)-(b:ℤ)).natAbs).bits [decide (a<b)]) t := by
  obtain ⟨t,ht,he⟩ := eval_signedDifference (both (0 : Fin 5) 1 a.bits b.bits)
    (by simp [both,single]) (by simp [both,single]) (by simp [both,single])
  have hx : update (update (update (both (0 : Fin 5) 1 a.bits b.bits)
       0 (((a:ℤ)-(b:ℤ)).natAbs).bits) 1 []) 3 [decide (a<b)]=
       both 0 3 (((a:ℤ)-(b:ℤ)).natAbs).bits [decide (a<b)] := by
    funext k; fin_cases k <;> simp [both,single]
  simp only [both_first (by decide : (0 : Fin 5)≠1),both_second,wordValue_bits,hx] at ht he
  exact ⟨t,ht,he⟩

lemma eval_differenceAbs (a b : ℕ) : ∃ t≤200*(a.bits.length+b.bits.length+1),
    Eval differenceAbs (both (0 : Fin 5) 1 a.bits b.bits)
      (single 0 (((a:ℤ)-(b:ℤ)).natAbs).bits) t := by
  obtain ⟨t,ht,he⟩ := eval_difference_base a b
  have hc : Eval (clear (3 : Fin 5))
      (both 0 3 (((a:ℤ)-(b:ℤ)).natAbs).bits [decide (a<b)])
      (single 0 (((a:ℤ)-(b:ℤ)).natAbs).bits) 3 := by
    rw [both_comm (by decide : (0 : Fin 5)≠3)]
    exact eval_clear_both (by decide) _ _
  exact ⟨1+t+3,by omega,Eval.seq he hc⟩

lemma eval_differenceSign (a b : ℕ) : ∃ t≤200*(a.bits.length+b.bits.length+1),
    Eval differenceSign (both (0 : Fin 5) 1 a.bits b.bits)
      (single 3 [decide (a<b)]) t := by
  obtain ⟨t,ht,he⟩ := eval_difference_base a b
  have hc := eval_clear_both (by decide : (0 : Fin 5)≠3)
    (((a:ℤ)-(b:ℤ)).natAbs).bits [decide (a<b)]
  have hl := difference_bits_length a b
  exact ⟨1+t+(2*(((a:ℤ)-(b:ℤ)).natAbs).bits.length+1),by omega,Eval.seq he hc⟩

namespace Procedure

def differenceAbs : Procedure (pairCode Nat.bits Nat.bits) Nat.bits
    (fun a => ((a.1:ℤ)-(a.2:ℤ)).natAbs) :=
  fromBinary StackLanguage.differenceAbs 0 1 0 (by decide) (200*TimeBound.variable)
    (by intro a b; simpa using eval_differenceAbs a b)
    (by intro a b; have h := difference_bits_length a b; simp;omega)

def differenceSign : Procedure (pairCode Nat.bits Nat.bits) boolCode
    (fun a => decide (a.1<a.2)) :=
  fromBinary StackLanguage.differenceSign 0 1 3 (by decide) (200*TimeBound.variable)
    (by intro a b; simpa [boolCode] using eval_differenceSign a b) (by intro a b;simp;omega)

end Procedure
namespace Poly

@[fun_prop] theorem natDifferenceAbs : Poly (fun a : ℕ×ℕ => ((a.1:ℤ)-(a.2:ℤ)).natAbs) :=
  ⟨Procedure.differenceAbs⟩
@[fun_prop] theorem natLt : Poly (fun a : ℕ×ℕ => decide (a.1<a.2)) := ⟨Procedure.differenceSign⟩

@[fun_prop] theorem natDifference : Poly (fun a : ℕ×ℕ => (a.1:ℤ)-(a.2:ℤ)) := by
  have h := Feasible.pair natLt natDifferenceAbs
  refine h.recode _ _ _ _root_.id (by intro a;rfl) ?_
  intro a
  change pairCode boolCode Nat.bits (decide (a.1<a.2),_) = intCode _
  have hsign : decide (a.1<a.2)=decide ((a.1:ℤ)-(a.2:ℤ)<0) := by
    simp only [sub_neg, Int.ofNat_lt]
  simp only [intCode,hsign, id_eq]

@[fun_prop] theorem intSign : Poly (fun a : ℤ => decide (a<0)) :=
  (Feasible.fst boolCode Nat.bits).recode _ _ _ (fun a : ℤ => (decide (a<0),a.natAbs))
    (by intro a;rfl) (by intro a;rfl)
@[fun_prop] theorem intAbs : Poly (Int.natAbs : ℤ → ℕ) :=
  (Feasible.snd boolCode Nat.bits).recode _ _ _ (fun a : ℤ => (decide (a<0),a.natAbs))
    (by intro a;rfl) (by intro a;rfl)

end Poly
end RationalHitting.StackLanguage


namespace RationalHitting.StackLanguage

def positivePart (z : ℤ) : ℕ := if decide (z<0) then 0 else z.natAbs
def negativePart (z : ℤ) : ℕ := if decide (z<0) then z.natAbs else 0

lemma int_decompose (z : ℤ) : (positivePart z : ℤ)-(negativePart z : ℤ)=z := by
  by_cases h : z<0
  · simp [positivePart,negativePart,h,abs_of_neg h]
  · simp [positivePart,negativePart,h,abs_of_nonneg (by omega : 0≤z)]

namespace Poly

@[fun_prop] theorem positivePart_poly : Poly StackLanguage.positivePart := by
  unfold StackLanguage.positivePart
  fun_prop
@[fun_prop] theorem negativePart_poly : Poly StackLanguage.negativePart := by
  unfold StackLanguage.negativePart
  fun_prop

@[fun_prop] theorem natCastInt : Poly (fun a : ℕ => (a : ℤ)) := by
  have h := natDifference.comp (show Poly (fun a : ℕ => (a,0)) by fun_prop)
  exact h.of_eq (by intro a;simp)
@[fun_prop] theorem intNeg : Poly (fun a : ℤ => -a) := by
  have h := natDifference.comp (show Poly (fun a : ℤ => (negativePart a,positivePart a)) by fun_prop)
  exact h.of_eq (by intro a; have hh := int_decompose a;omega)
@[fun_prop] theorem intAdd : Poly (fun a : ℤ×ℤ => a.1+a.2) := by
  have h := natDifference.comp (show Poly (fun a : ℤ×ℤ =>
      (positivePart a.1+positivePart a.2,negativePart a.1+negativePart a.2)) by fun_prop)
  exact h.of_eq (by intro a;push_cast; have h1 := int_decompose a.1;have h2 := int_decompose a.2;omega)
@[fun_prop] theorem intMul : Poly (fun a : ℤ×ℤ => a.1*a.2) := by
  have h := natDifference.comp (show Poly (fun a : ℤ×ℤ =>
      (positivePart a.1*positivePart a.2+negativePart a.1*negativePart a.2,
      positivePart a.1*negativePart a.2+negativePart a.1*positivePart a.2)) by fun_prop)
  refine h.of_eq ?_
  intro a
  push_cast
  conv_rhs => rw [← int_decompose a.1,← int_decompose a.2]
  ring

@[fun_prop] theorem natZero : Poly (fun a : ℕ => decide (a=0)) := by
  refine (show Feasible _root_.id boolCode _ from ⟨Procedure.wordEmpty⟩).recode
    _ _ _ Nat.bits (by intro a;rfl) ?_
  intro a
  change boolCode a.bits.isEmpty = boolCode (decide (a=0))
  by_cases h : a=0
  · simp [h]
  · have hh : a.bits≠[] := by
      intro e
      have he := congrArg wordValue e
      simp only [wordValue_bits,wordValue] at he
      exact h he
    cases he : a.bits with
    | nil => exact (hh he).elim
    | cons b w => simp [show a≠0 from h]

@[fun_prop] theorem intZero : Poly (fun a : ℤ => decide (a=0)) := by
  have h := natZero.comp intAbs
  exact h.of_eq (by intro a;simp)

@[fun_prop] theorem boolNot : Poly Bool.not := by
  have h : Poly (fun a : Bool => if a then false else true) := by fun_prop
  exact h.of_eq (by intro a;cases a <;> rfl)
@[fun_prop] theorem boolAnd : Poly (fun a : Bool×Bool => a.1 && a.2) := by
  have h : Poly (fun a : Bool×Bool => if a.1 then a.2 else false) := by fun_prop
  exact h.of_eq (by intro a;cases a.1 <;> rfl)

end Poly
end RationalHitting.StackLanguage


namespace RationalHitting.StackLanguage
open Function

@[simp] lemma unary_code_length (n : Unary) : (code n).length=n.val := by
  change (unaryCode n.val).length=n.val
  simp
@[simp] lemma nat_code_length (n : ℕ) : (code n).length=n.bits.length := rfl
@[simp] lemma prod_code_length {A B : Type} [Coding A] [Coding B] (a : A×B) :
    (code a).length=2*(code a.1).length+1+(code a.2).length := pairCode_length ..

lemma succ_iterate (a n : ℕ) : Nat.succ^[n] a=a+n := by
  induction n with
  | zero => simp
  | succ n ih => simp [iterate_succ_apply',ih,Nat.add_assoc]

lemma bits_length_le (n : ℕ) : n.bits.length≤n := by
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.mpr (Nat.lt_two_pow_self (n:=n))

namespace Procedure

def unaryPred : Procedure unaryCode unaryCode Nat.pred where
  Registers := Unit
  finite := inferInstance
  decEq := inferInstance
  input := ()
  output := ()
  program := .drop ()
  bound := TimeBound.variable+1
  correct a := by
    refine ⟨1,by simp,?_⟩
    have h := Eval.drop () (single () (unaryCode a))
    convert h using 1
    · funext k
      cases k
      simp [single,unaryCode,List.tail_replicate]
  size a := by simp; omega

end Procedure

namespace Poly
@[fun_prop] theorem unaryToNat : Poly (Unary.val : Unary → ℕ) := by
  have hs : Poly Nat.succ := by
    exact (natAdd.comp (show Poly (fun a : ℕ => (a,1)) by fun_prop)).of_eq (by intro a;rfl)
  have hh := hs.iterate (2*TimeBound.variable) (by
    intro n a i hi
    simp only [succ_iterate,nat_code_length,TimeBound.eval_mul,TimeBound.eval_numeral,
      TimeBound.eval_variable,pairCode_length,unaryCode_length]
    have h := add_bits_length a i
    have h' := bits_length_le i
    omega)
  have ht := hh.comp (show Poly (fun a : Unary => (a,(0:ℕ))) by fun_prop)
  exact ht.of_eq (by intro a;simp [succ_iterate])

@[fun_prop] theorem unaryPred : Poly (fun a : Unary => Unary.mk (a.val-1)) :=
  (show Feasible unaryCode unaryCode Nat.pred from ⟨Procedure.unaryPred⟩).recode
    _ _ _ Unary.val (by intro a;rfl) (by intro a;rfl)

@[fun_prop] theorem unaryZero : Poly (fun a : Unary => decide (a.val=0)) := by
  exact natZero.comp unaryToNat

@[fun_prop] theorem unaryLt : Poly (fun a : Unary×Unary => decide (a.1.val<a.2.val)) := by
  exact natLt.comp (show Poly (fun a : Unary×Unary => (a.1.val,a.2.val)) by fun_prop)

@[fun_prop] theorem unaryLe : Poly (fun a : Unary×Unary => decide (a.1.val≤a.2.val)) := by
  have hh := boolNot.comp (unaryLt.comp (show Poly (fun a : Unary×Unary => (a.2,a.1)) by fun_prop))
  exact hh.of_eq (by
    intro a
    by_cases h : a.1.val≤a.2.val
    · simp [h,show ¬a.2.val<a.1.val by omega]
    · simp [h,show a.2.val<a.1.val by omega])

@[fun_prop] theorem unaryEq : Poly (fun a : Unary×Unary => decide (a.1.val=a.2.val)) := by
  have hh := boolAnd.comp (unaryLe.pair
    (unaryLe.comp (show Poly (fun a : Unary×Unary => (a.2,a.1)) by fun_prop)))
  exact hh.of_eq (by intro a;by_cases h : a.1.val=a.2.val <;> simp_all;omega)

lemma unaryPred_iterate (a : Unary) (n : ℕ) :
    (fun a : Unary => Unary.mk (a.val-1))^[n] a=Unary.mk (a.val-n) := by
  induction n with
  | zero => cases a;rfl
  | succ n ih => simp [iterate_succ_apply',ih,Nat.sub_sub ]

@[fun_prop] theorem unarySub : Poly (fun a : Unary×Unary => Unary.mk (a.1.val-a.2.val)) := by
  have hh := unaryPred.iterate TimeBound.variable (by
    intro n a i hi
    simp only [unaryPred_iterate,unary_code_length,TimeBound.eval_variable,pairCode_length,
      unaryCode_length]
    omega)
  have ht := hh.comp (show Poly (fun a : Unary×Unary => (a.2,a.1)) by fun_prop)
  exact ht.of_eq (by intro a;exact unaryPred_iterate _ _)

end Poly
end RationalHitting.StackLanguage


namespace RationalHitting.StackLanguage
open Function

lemma int_add_bits_le (a b : ℤ) : (a+b).natAbs.bits.length≤a.natAbs.bits.length+b.natAbs.bits.length :=
  (nat_bits_mono (Int.natAbs_add_le a b)).trans (add_bits_length a.natAbs b.natAbs)

lemma int_mul_bits_le (a b : ℤ) : (a*b).natAbs.bits.length≤a.natAbs.bits.length+b.natAbs.bits.length := by
  simpa only [Int.natAbs_mul, wordValue_bits] using product_bits_length a.natAbs.bits b.natAbs.bits

@[simp] lemma int_code_length (a : ℤ) : (code a).length=a.natAbs.bits.length+3 := intCode_length a

lemma powerStep_iterate (a : ℤ×ℤ) (n : ℕ) :
    (fun a : ℤ×ℤ => (a.1,a.2*a.1))^[n] a=(a.1,a.2*a.1^n) := by
  induction n with
  | zero => simp
  | succ n ih => simp [iterate_succ_apply',ih,pow_succ,mul_assoc]

lemma int_pow_bits_le (a : ℤ) (n : ℕ) : (a^n).natAbs.bits.length≤1+n*a.natAbs.bits.length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have hh := int_mul_bits_le (a^n) a
    nlinarith only [ih,hh]

namespace Poly

@[fun_prop] theorem intPow : Poly (fun a : ℤ×Unary => a.1^a.2.val) := by
  have hs : Poly (fun a : ℤ×ℤ => (a.1,a.2*a.1)) := by fun_prop
  have ht := hs.iterate (10*(TimeBound.variable+1)^2) (by
    intro n a i hi
    simp only [powerStep_iterate,prod_code_length,int_code_length,TimeBound.eval_mul,
      TimeBound.eval_numeral,TimeBound.eval_pow,TimeBound.eval_add,TimeBound.eval_variable,
      pairCode_length,unaryCode_length]
    have hh := int_mul_bits_le a.2 (a.1^i)
    have hp := int_pow_bits_le a.1 i
    have hin := Nat.mul_le_mul_right a.1.natAbs.bits.length hi
    nlinarith only [hh,hp,hin,Nat.zero_le (a.1.natAbs.bits.length^2),
      Nat.zero_le (a.2.natAbs.bits.length^2),Nat.zero_le (n^2)])
  have hm := (show Poly (Prod.snd : ℤ×ℤ → ℤ) from snd).comp
    (ht.comp (show Poly (fun a : ℤ×Unary => (a.2,(a.1,(1:ℤ)))) by fun_prop))
  exact hm.of_eq (by intro a;simp [powerStep_iterate])

end Poly
end RationalHitting.StackLanguage


namespace RationalHitting.StackLanguage
open Function

def sumStep (a : List ℤ×ℤ) : List ℤ×ℤ := (a.1.tail,a.2+a.1.headD 0)

lemma sumStep_code_le (a : List ℤ×ℤ) : (code (sumStep a)).length≤(code a).length := by
  rcases a with ⟨l,z⟩
  cases l with
  | nil => simp [sumStep]
  | cons x l =>
    have hh := int_add_bits_le z x
    simp only [sumStep,List.tail_cons,List.headD_cons,prod_code_length,int_code_length]
    change 2*(listCode code l).length+1+(z+x).natAbs.bits.length+3≤
      2*(listCode code (x::l)).length+1+z.natAbs.bits.length+3
    simp only [listCode_cons,List.length_append,codeWord_length,int_code_length]
    omega

lemma sumStep_code_iterate_le (a : List ℤ×ℤ) (n : ℕ) :
    (code (sumStep^[n] a)).length≤(code a).length := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact (sumStep_code_le _).trans ih

lemma sumStep_iterate_length (l : List ℤ) (z : ℤ) :
    sumStep^[l.length] (l,z)=([],z+l.sum) := by
  induction l generalizing z with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons,iterate_succ_apply]
    simp only [sumStep,List.tail_cons,List.headD_cons,ih,List.sum_cons]
    simp [add_assoc]

namespace Poly
@[fun_prop] theorem listSum : Poly (List.sum : List ℤ → ℤ) := by
  have hs : Poly sumStep := by unfold sumStep; fun_prop
  have ht := hs.iterate TimeBound.variable (by
    intro n a i hi
    have hh := sumStep_code_iterate_le a i
    simp only [TimeBound.eval_variable,pairCode_length,unaryCode_length]
    omega)
  have hm := (show Poly (Prod.snd : List ℤ×ℤ → ℤ) from snd).comp
    (ht.comp (show Poly (fun a : List ℤ => (Unary.mk a.length,(a,(0:ℤ)))) by fun_prop))
  exact hm.of_eq (by intro a;simp [sumStep_iterate_length])

end Poly
end RationalHitting.StackLanguage

end OAI
end

-- SOURCE OAI.Computability.RationalHitting.UnaryArithmetic
section


namespace OAI

namespace RationalHitting.StackLanguage
open Function

lemma unaryMulStep_iterate (a : Unary×Unary) (n : ℕ) :
    (fun a : Unary×Unary => (a.1,Unary.mk (a.2.val+a.1.val)))^[n] a=
      (a.1,Unary.mk (a.2.val+n*a.1.val)) := by
  induction n with
  | zero => cases a; cases ‹Unary› ; simp
  | succ n ih => simp only [iterate_succ_apply',ih];congr 2;simp [Nat.succ_mul,Nat.add_assoc]

namespace Poly
@[fun_prop] theorem unaryMul : Poly (fun a : Unary×Unary => Unary.mk (a.1.val*a.2.val)) := by
  have hs : Poly (fun a : Unary×Unary => (a.1,Unary.mk (a.2.val+a.1.val))) :=
    (show Poly (Prod.fst : Unary×Unary → Unary) from fst).pair
      (unaryAdd.comp (show Poly (fun a : Unary×Unary => (a.2,a.1)) by fun_prop))
  have ht := hs.iterate (10*(TimeBound.variable+1)^2) (by
    intro n a i hi
    simp only [unaryMulStep_iterate,prod_code_length,unary_code_length,TimeBound.eval_mul,
      TimeBound.eval_numeral,TimeBound.eval_pow,TimeBound.eval_add,TimeBound.eval_variable,
      pairCode_length,unaryCode_length]
    have hin := Nat.mul_le_mul_right a.1.val hi
    nlinarith only [hin,Nat.zero_le (a.1.val^2),Nat.zero_le (a.2.val^2),Nat.zero_le (n^2)])
  have hm := (show Poly (Prod.snd : Unary×Unary → Unary) from snd).comp
    (ht.comp (show Poly (fun a : Unary×Unary => (a.2,(a.1,(⟨0⟩:Unary)))) by fun_prop))
  exact hm.of_eq (by intro a;simp [unaryMulStep_iterate,Nat.mul_comm])

theorem unaryPow (k : ℕ) : Poly (fun a : Unary => Unary.mk (a.val^k)) := by
  induction k with
  | zero => simpa using (const (A:=Unary) (Unary.mk 1))
  | succ k ih =>
    exact (unaryMul.comp (ih.pair (show Poly (fun a : Unary => a) from id))).of_eq
      (by intro a;simp [pow_succ])

end Poly
end RationalHitting.StackLanguage


namespace RationalHitting.StackLanguage
open Function

abbrev DivState := Unary×(Unary×Unary)
def divStep (a : DivState) : DivState :=
  (a.1,if 0<a.1.val ∧ a.1.val≤a.2.2.val+1 then
    (⟨a.2.1.val+1⟩,⟨a.2.2.val+1-a.1.val⟩) else (a.2.1,⟨a.2.2.val+1⟩))

lemma divStep_size (a : DivState) : (code (divStep a)).length≤(code a).length+3 := by
  unfold divStep
  split_ifs <;> simp only [prod_code_length,unary_code_length] <;> omega

lemma divStep_iterate_size (a : DivState) (n : ℕ) :
    (code (divStep^[n] a)).length≤(code a).length+3*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply']
    have hh:=divStep_size (divStep^[n] a)
    omega

lemma divStep_expected (d n : ℕ) :
    divStep (⟨d⟩,(⟨n/d⟩,⟨n%d⟩))=(⟨d⟩,(⟨(n+1)/d⟩,⟨(n+1)%d⟩)) := by
  by_cases hd : d=0
  · subst d;simp [divStep]
  have hp : 0<d := by omega
  have hr := Nat.mod_lt n hp
  have he := Nat.div_add_mod n d
  by_cases h : d≤n%d+1
  · have hb : n%d+1=d := by omega
    have hn : n+1=d*(n/d+1) := by nlinarith only [he,hb]
    have hq : (n+1)/d=n/d+1 := Nat.div_eq_of_eq_mul_right hp hn
    have hm : (n+1)%d=0 := by rw [hn,Nat.mul_mod_right]
    simp [divStep,hp,hq,hm,hb]
  · have hb : n%d+1<d := by omega
    have hq : (n+1)/d=n/d := Nat.div_eq_of_lt_le (by simpa [Nat.mul_comm] using (show d*(n/d)≤n+1 by omega)) (by nlinarith only [he,hb])
    have hm : (n+1)%d=n%d+1 := by
      have hh := Nat.div_add_mod (n+1) d
      rw [hq] at hh
      omega
    simp [divStep,h,hq,hm]

lemma divStep_iterate (d : Unary) (n : ℕ) :
    divStep^[n] (d,(⟨0⟩,⟨0⟩))=(d,(⟨n/d.val⟩,⟨n%d.val⟩)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',ih]
    exact divStep_expected d.val n

namespace Poly
@[fun_prop] theorem divStep_poly : Poly divStep := by
  have hc : Poly (fun a : DivState => decide (0<a.1.val ∧ a.1.val≤a.2.2.val+1)) := by
    have hz := boolNot.comp (unaryZero.comp (show Poly (Prod.fst : DivState → Unary) from fst))
    have hle := unaryLe.comp ((show Poly (Prod.fst : DivState → Unary) from fst).pair
      (unarySucc.comp (show Poly (fun a : DivState => a.2.2) by fun_prop)))
    exact (boolAnd.comp (hz.pair hle)).of_eq (by intro a;simp [Nat.pos_iff_ne_zero])
  have hy : Poly (fun a : DivState => ((⟨a.2.1.val+1⟩:Unary),(⟨a.2.2.val+1-a.1.val⟩:Unary))) :=
    (unarySucc.comp (show Poly (fun a : DivState => a.2.1) by fun_prop)).pair
      (unarySub.comp ((unarySucc.comp (show Poly (fun a : DivState => a.2.2) by fun_prop)).pair
        (show Poly (Prod.fst : DivState → Unary) from fst)))
  have hn : Poly (fun a : DivState => (a.2.1,(⟨a.2.2.val+1⟩:Unary))) :=
    (show Poly (fun a : DivState => a.2.1) by fun_prop).pair
      (unarySucc.comp (show Poly (fun a : DivState => a.2.2) by fun_prop))
  exact ((show Poly (Prod.fst : DivState → Unary) from fst).pair (hc.cond hy hn)).of_eq
    (by intro a;simp [divStep])

@[fun_prop] theorem unaryDivMod : Poly (fun a : Unary×Unary => ((⟨a.1.val/a.2.val⟩:Unary),(⟨a.1.val%a.2.val⟩:Unary))) := by
  have hh := divStep_poly.iterate (4*TimeBound.variable) (by
    intro n a i hi
    have h:=divStep_iterate_size a i
    simp only [TimeBound.eval_mul,TimeBound.eval_numeral,TimeBound.eval_variable,pairCode_length,unaryCode_length]
    omega)
  have ho := (show Poly (Prod.snd : DivState → Unary×Unary) from snd).comp
    (hh.comp (show Poly (fun a : Unary×Unary => (a.1,(a.2,((⟨0⟩:Unary),(⟨0⟩:Unary))))) by fun_prop))
  exact ho.of_eq (by intro a;simp [divStep_iterate])

@[fun_prop] theorem unaryDiv : Poly (fun a : Unary×Unary => Unary.mk (a.1.val/a.2.val)) := fst.comp unaryDivMod
@[fun_prop] theorem unaryMod : Poly (fun a : Unary×Unary => Unary.mk (a.1.val%a.2.val)) := snd.comp unaryDivMod
end Poly
end RationalHitting.StackLanguage


namespace RationalHitting.StackLanguage

namespace Procedure

def wordLength : Procedure _root_.id unaryCode List.length where
  Registers := Fin 2
  finite := inferInstance
  decEq := inferInstance
  input := 0
  output := 1
  program := unaryLength 0 1
  bound := 4*TimeBound.variable+1
  correct a := by
    refine ⟨4*a.length+1,by simp,?_⟩
    have hh := eval_unaryLength (a:=(0:Fin 2)) (b:=1) (by decide) (single 0 a)
    simpa [single,unaryCode] using hh
  size a := by simp [unaryCode];omega

end Procedure
namespace Poly
@[fun_prop] theorem bitLength : Poly (fun a : BitWord => Unary.mk a.val.length) :=
  (show Feasible _root_.id unaryCode List.length from ⟨Procedure.wordLength⟩).recode
    _ _ _ BitWord.val (by intro a;rfl) (by intro a;rfl)

@[fun_prop] theorem natBitLength : Poly (fun a : ℕ => Unary.mk a.bits.length) :=
  (show Feasible _root_.id unaryCode List.length from ⟨Procedure.wordLength⟩).recode
    _ _ _ Nat.bits (by intro a;rfl) (by intro a;rfl)

@[fun_prop] theorem natSize : Poly (fun a : ℕ => Unary.mk a.size) :=
  natBitLength.of_eq (fun a => congrArg Unary.mk (Nat.size_eq_bits_len a))
end Poly
end RationalHitting.StackLanguage


namespace RationalHitting.StackLanguage
open Function

def doubleBelow (t v : ℕ) : ℕ := if v≤t then v+v else v

def doubleState (a : Unary×Unary) : Unary×Unary := (a.1,⟨doubleBelow a.1.val a.2.val⟩)

lemma doubleBelow_iterate_bound (t v k : ℕ) : (doubleBelow t)^[k] v≤ max v (2*t) := by
  induction k with
  | zero => exact le_max_left _ _
  | succ k ih =>
    rw [iterate_succ_apply']
    change (if (doubleBelow t)^[k] v≤t then (doubleBelow t)^[k] v+(doubleBelow t)^[k] v
      else (doubleBelow t)^[k] v)≤ max v (2*t)
    split_ifs with h
    · exact (show (doubleBelow t)^[k] v+(doubleBelow t)^[k] v≤2*t by omega).trans (le_max_right _ _)
    · exact ih

lemma doubleState_iterate (a : Unary×Unary) (k : ℕ) :
    doubleState^[k] a=(a.1,⟨(doubleBelow a.1.val)^[k] a.2.val⟩) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iterate_succ_apply',ih,doubleState]

lemma doubleBelow_iterate_pow (t k : ℕ) (hk : k≤t.size) :
    (doubleBelow t)^[k] 1=2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply',ih (by omega)]
    have h : 2^k≤t := by
      by_contra hh
      have hs := Nat.size_le.mpr (show t<2^k by omega)
      omega
    simp [doubleBelow,h,pow_succ,Nat.mul_two]

lemma nat_size_log {t : ℕ} (ht : 0<t) : t.size=Nat.log 2 t+1 := by
  have hle := Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide : 1<2) t)
  have hpow := Nat.pow_log_le_self 2 ht.ne'
  have hlo : Nat.log 2 t<t.size := by
    by_contra hh
    have h := Nat.size_le.mp (show t.size≤Nat.log 2 t by omega)
    omega
  omega

namespace Poly
@[fun_prop] theorem doubleState_poly : Poly doubleState := by
  have hc := unaryLe.comp (show Poly (fun a : Unary×Unary => (a.2,a.1)) by fun_prop)
  have hs := unaryAdd.comp (show Poly (fun a : Unary×Unary => (a.2,a.2)) by fun_prop)
  exact ((show Poly (Prod.fst : Unary×Unary → Unary) from fst).pair
    (hc.cond hs (show Poly (Prod.snd : Unary×Unary → Unary) from snd))).of_eq
      (by intro a;simp [doubleState,doubleBelow];split_ifs <;> rfl)

@[fun_prop] theorem unaryNextPower : Poly (fun a : Unary => Unary.mk (2^a.val.size)) := by
  have hh := doubleState_poly.iterate (2*TimeBound.variable) (by
    intro n a i hi
    rw [doubleState_iterate]
    have hb := doubleBelow_iterate_bound a.1.val a.2.val i
    simp only [TimeBound.eval_mul,TimeBound.eval_numeral,TimeBound.eval_variable,
      pairCode_length,unaryCode_length,prod_code_length,unary_code_length]
    omega)
  have hn := natSize.comp unaryToNat
  have hout := (show Poly (Prod.snd : Unary×Unary → Unary) from snd).comp
    (hh.comp (hn.pair (show Poly (fun a : Unary => (a,(⟨1⟩:Unary))) by fun_prop)))
  exact hout.of_eq (by intro a;simp [doubleState_iterate,doubleBelow_iterate_pow])

@[fun_prop] theorem unaryLogTwo : Poly (fun a : Unary => Unary.mk (Nat.log 2 a.val)) := by
  have hh := unaryPred.comp (natSize.comp unaryToNat)
  refine hh.of_eq ?_
  intro a
  by_cases h : a.val=0
  · simp [h]
  · simp [nat_size_log (show 0<a.val by omega)]

end Poly
end RationalHitting.StackLanguage

end OAI
end
