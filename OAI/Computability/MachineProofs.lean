module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
-- Selected declarations for bounded stack execution and circuit simulation.
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Tactic

@[expose] public section

-- SOURCE OAI.Computability.FiniteCompiler.Machines (Stack lines 466-553, 751-765)
section
namespace OAI
namespace FiniteAlgebraicEnvelopes.MachineRealization
open Turing Relation

namespace FiniteTM2
variable {K : Type*} {Γ : K → Type*} {Λ σ : Type*} [DecidableEq Λ]

 def restrictStmt (S : Finset Λ) (q : TM2.Stmt Γ Λ σ) (h : TM2.SupportsStmt S q) :
    TM2.Stmt Γ {l // l ∈ S} σ :=
  match q with
  | .push k f q => .push k f (restrictStmt S q h)
  | .peek k f q => .peek k f (restrictStmt S q h)
  | .pop k f q => .pop k f (restrictStmt S q h)
  | .load f q => .load f (restrictStmt S q h)
  | .branch f p q => .branch f (restrictStmt S p h.1) (restrictStmt S q h.2)
  | .goto f => .goto (fun v => ⟨f v,h v⟩)
  | .halt => .halt

 def embedCfg (S : Finset Λ) (c : TM2.Cfg Γ {l // l ∈ S} σ) : TM2.Cfg Γ Λ σ :=
  ⟨c.l.map Subtype.val,c.var,c.stk⟩

 variable [DecidableEq K]
omit [DecidableEq Λ] in
 theorem embed_stepAux (S : Finset Λ) (q : TM2.Stmt Γ Λ σ) (h : TM2.SupportsStmt S q)
    (v : σ) (t : ∀ k, List (Γ k)) :
    embedCfg S (TM2.stepAux (restrictStmt S q h) v t) = TM2.stepAux q v t := by
  induction q generalizing v t with
  | push k f q ih | peek k f q ih | pop k f q ih | load f q ih =>
      exact ih h _ _
  | branch f p q ihp ihq =>
      cases hv : f v <;> simp only [restrictStmt,TM2.stepAux,hv,Bool.cond_false,Bool.cond_true]
      · exact ihq h.2 _ _
      · exact ihp h.1 _ _
  | goto f => rfl
  | halt => rfl

 variable [Inhabited Λ] (M : Λ → TM2.Stmt Γ Λ σ) (S : Finset Λ) (h : TM2.Supports M S)
 def machine (l : {l // l ∈ S}) : TM2.Stmt Γ {l // l ∈ S} σ :=
  restrictStmt S (M l.val) (h.2 _ l.property)

omit [DecidableEq Λ] in
 theorem embed_step (c : TM2.Cfg Γ {l // l ∈ S} σ) :
    (TM2.step (machine M S h) c).map (embedCfg S) = TM2.step M (embedCfg S c) := by
  rcases c with ⟨l,v,t⟩
  cases l with
  | none => rfl
  | some l => simpa only [TM2.step,embedCfg,Option.map_some,machine] using
      congrArg some (embed_stepAux S (M l.val) (h.2 _ l.property) v t)

omit [DecidableEq Λ] in
 theorem respects : StateTransition.Respects (TM2.step (machine M S h)) (TM2.step M)
    (fun a b => embedCfg S a = b) := by
  apply StateTransition.fun_respects.mpr
  intro a
  have hh := embed_step M S h a
  cases hc : TM2.step (machine M S h) a with
  | none =>
      change TM2.step M (embedCfg S a) = none
      simpa only [hc,Option.map_none] using hh.symm
  | some b =>
      apply TransGen.single
      change TM2.step M (embedCfg S a) = some (embedCfg S b)
      simpa only [hc,Option.map_some] using hh.symm

omit [DecidableEq Λ] in
 theorem eval_embed (c : TM2.Cfg Γ {l // l ∈ S} σ) :
    StateTransition.eval (TM2.step M) (embedCfg S c) =
      (StateTransition.eval (TM2.step (machine M S h)) c).map (embedCfg S) :=
  StateTransition.tr_eval' _ _ _ (respects M S h) c

 variable [Inhabited σ]
 def initial (k : K) (w : List (Γ k)) : TM2.Cfg Γ {l // l ∈ S} σ :=
  ⟨some ⟨default,h.1⟩,default,Function.update (fun _ => []) k w⟩

omit [DecidableEq Λ] in
 @[simp] theorem embed_initial (k : K) (w : List (Γ k)) :
    embedCfg S (initial M S h k w) = TM2.init k w := rfl

omit [DecidableEq Λ] in
 theorem eval_initial (k : K) (w : List (Γ k)) :
    TM2.eval M k w =
      (StateTransition.eval (TM2.step (machine M S h)) (initial M S h k w)).map
        (fun c => c.stk k) := by
  unfold TM2.eval
  rw [←embed_initial M S h k w,eval_embed]
  simp only [Part.map_map]
  rfl

end FiniteTM2
namespace FiniteTM2
variable {K : Type*} {Γ : K → Type*} {Λ σ : Type*} [DecidableEq Λ]
omit [DecidableEq Λ] in
 theorem embedCfg_injective (A : Finset Λ) : Function.Injective (embedCfg (Γ := Γ) (σ := σ) A) := by
  rintro ⟨l,v,t⟩ ⟨l',v',t'⟩ h
  have hl := congrArg TM2.Cfg.l h
  have hv := congrArg TM2.Cfg.var h
  have ht := congrArg TM2.Cfg.stk h
  dsimp only [embedCfg] at hl hv ht
  have he := Option.map_injective Subtype.val_injective hl
  cases he
  cases hv
  cases ht
  rfl
end FiniteTM2
end FiniteAlgebraicEnvelopes.MachineRealization
end OAI
end

-- SOURCE OAI.Computability.BinPacking.Computation.PoweringMachineRow (Stack lines 8-171)
section
namespace OAI

namespace BinPackingGames.Foundations.Complexity.Runtime

def statementPushBound {K : Type} {Γ : K → Type} {Λ σ : Type} :
    Turing.TM2.Stmt Γ Λ σ → Nat
  | .push _ _ next => statementPushBound next + 1
  | .peek _ _ next => statementPushBound next
  | .pop _ _ next => statementPushBound next
  | .load _ next => statementPushBound next
  | .branch _ yes no => max (statementPushBound yes) (statementPushBound no)
  | .goto _ => 0
  | .halt => 0

def maxLabelPushes {K : Type} {Γ : K → Type} {Λ σ : Type}
    (program : Λ → Turing.TM2.Stmt Γ Λ σ) : List Λ → Nat
  | [] => 0
  | label :: rest => max (statementPushBound (program label)) (maxLabelPushes program rest)

theorem maxLabelPushes_ge {K : Type} {Γ : K → Type} {Λ σ : Type}
    (program : Λ → Turing.TM2.Stmt Γ Λ σ) (labels : List Λ) (label : Λ)
    (member : label ∈ labels) :
    statementPushBound (program label) ≤ maxLabelPushes program labels := by
  induction labels with
  | nil => simp at member
  | cons first rest ih =>
      simp only [List.mem_cons] at member
      rcases member with rfl | member
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih member) (Nat.le_max_right _ _)

noncomputable def programPushBound (tm : Turing.FinTM2) : Nat :=
  maxLabelPushes tm.m tm.ΛFin.elems.toList

theorem statement_le_programPushBound (tm : Turing.FinTM2) (label : tm.Λ) :
    statementPushBound (tm.m label) ≤ programPushBound tm := by
  apply maxLabelPushes_ge
  simpa using tm.ΛFin.complete label

theorem stepAuxStackLength {K : Type} {Γ : K → Type} {Λ σ : Type} [DecidableEq K]
    (stmt : Turing.TM2.Stmt Γ Λ σ) (state : σ) (tapes : ∀ k, List (Γ k)) (k : K) :
    ((Turing.TM2.stepAux stmt state tapes).stk k).length ≤
      (tapes k).length + statementPushBound stmt := by
  induction stmt generalizing state tapes with
  | push j f next ih =>
      have changed : ((Function.update tapes j (f state :: tapes j)) k).length ≤
          (tapes k).length + 1 := by
        by_cases same : k = j
        · subst k; simp
        · simp [Function.update, same]
      have h := ih state (Function.update tapes j (f state :: tapes j))
      simp only [Turing.TM2.stepAux, statementPushBound]
      omega
  | peek j f next ih =>
      simpa only [Turing.TM2.stepAux, statementPushBound] using
        ih (f state (tapes j).head?) tapes
  | pop j f next ih =>
      have changed : ((Function.update tapes j (tapes j).tail) k).length ≤
          (tapes k).length := by
        by_cases same : k = j
        · subst k; simp
        · simp [Function.update, same]
      have h := ih (f state (tapes j).head?) (Function.update tapes j (tapes j).tail)
      simp only [Turing.TM2.stepAux, statementPushBound]
      omega
  | load f next ih =>
      simpa only [Turing.TM2.stepAux, statementPushBound] using ih (f state) tapes
  | branch condition yes no ihYes ihNo =>
      cases decision : condition state with
      | false =>
          have h := ihNo state tapes
          have hm := Nat.le_max_right (statementPushBound yes) (statementPushBound no)
          simp only [Turing.TM2.stepAux, statementPushBound, decision, Bool.cond_false]
          omega
      | true =>
          have h := ihYes state tapes
          have hm := Nat.le_max_left (statementPushBound yes) (statementPushBound no)
          simp only [Turing.TM2.stepAux, statementPushBound, decision, Bool.cond_true]
          omega
  | goto f => simp [Turing.TM2.stepAux, statementPushBound]
  | halt => simp [Turing.TM2.stepAux, statementPushBound]

private theorem iterateSizeBound {α : Type} (f : α → α) (size : α → Nat) (C : Nat)
    (oneStep : ∀ x, size (f x) ≤ size x + C) (n : Nat) (x : α) :
    size ((f^[n]) x) ≤ size x + n * C := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hs := oneStep ((f^[n]) x)
      have bound : size (f ((f^[n]) x)) ≤ size x + (n + 1) * C := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      simpa only [Function.iterate_succ_apply'] using bound

theorem executionSizeBound {σ : Type} (step : σ → Option σ) (size : σ → Nat) (C : Nat)
    (oneStep : ∀ a b, step a = some b → size b ≤ size a + C)
    {start finish : σ} {budget : Nat}
    (execution : StateTransition.EvalsToInTime step start (some finish) budget) :
    size finish ≤ size start + budget * C := by
  let liftedSize : Option σ → Nat := fun state => (state.map size).getD 0
  have liftedStep : ∀ state : Option σ,
      liftedSize (state.bind step) ≤ liftedSize state + C := by
    intro state
    cases state with
    | none => simp [liftedSize]
    | some a =>
        cases transition : step a with
        | none => simp [liftedSize, transition]
        | some b => simpa [liftedSize, transition] using oneStep a b transition
  have bound := iterateSizeBound (fun state : Option σ => state.bind step)
    liftedSize C liftedStep execution.steps (some start)
  change liftedSize ((flip bind step)^[execution.steps] (some start)) ≤ _ at bound
  rw [execution.evals_in_steps] at bound
  simp only [liftedSize, Option.map_some, Option.getD_some] at bound
  exact Nat.le_trans bound (Nat.add_le_add_left
    (Nat.mul_le_mul_right C execution.steps_le_m) _)

theorem stepStackLength (tm : Turing.FinTM2) (k : tm.K) (a b : tm.Cfg)
    (transition : tm.step a = some b) :
    (b.stk k).length ≤ (a.stk k).length + programPushBound tm := by
  cases a with
  | mk label state tapes =>
      cases label with
      | none => simp [Turing.FinTM2.step, Turing.TM2.step] at transition
      | some label =>
          have result := Option.some.inj transition
          rw [← result]
          exact Nat.le_trans (stepAuxStackLength _ _ _ _)
            (Nat.add_le_add_left (statement_le_programPushBound tm label) _)

theorem initialStackLength (tm : Turing.FinTM2) (input : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((Turing.initList tm input).stk k).length ≤ input.length := by
  simp only [Turing.initList]
  split
  next same => subst k; exact Nat.le_refl _
  next _ => simp

@[simp] theorem haltedOutputLength (tm : Turing.FinTM2) (output : List (tm.Γ tm.k₁)) :
    ((Turing.haltList tm output).stk tm.k₁).length = output.length := by
  simp [Turing.haltList]

theorem outputLength_le (tm : Turing.FinTM2) (input : List (tm.Γ tm.k₀))
    (output : List (tm.Γ tm.k₁)) (budget : Nat)
    (execution : Turing.TM2OutputsInTime tm input (some output) budget) :
    output.length ≤ input.length + budget * programPushBound tm := by
  have bound := executionSizeBound tm.step (fun cfg => (cfg.stk tm.k₁).length)
    (programPushBound tm) (stepStackLength tm tm.k₁) execution
  calc
    output.length = ((Turing.haltList tm output).stk tm.k₁).length := (haltedOutputLength tm output).symm
    _ ≤ ((Turing.initList tm input).stk tm.k₁).length + budget * programPushBound tm := bound
    _ ≤ input.length + budget * programPushBound tm :=
      Nat.add_le_add_right (initialStackLength tm input tm.k₁) _

theorem encodedOutputLength {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (certificate : Turing.TM2ComputableInPolyTime ea eb f) (a : α) :
    (eb (f a)).length ≤
      (Polynomial.X + Polynomial.C (programPushBound certificate.tm) * certificate.time).eval
        (ea a).length := by
  have bound := outputLength_le certificate.tm _ _ _ (certificate.outputsFun a)
  simpa only [List.length_map, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C, Nat.mul_comm] using bound

end BinPackingGames.Foundations.Complexity.Runtime
end OAI
end

-- SOURCE OAI.Computability.BinPacking.CookLevin.BoundedExecution (Stack lines 7-362)
section
namespace OAI

namespace BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution

section Transition
variable {C : Type*}

def absorbingNext (step : C → Option C) (c : C) : C := (step c).getD c

@[simp] theorem absorbingNext_of_none (step : C → Option C) {c : C}
    (h : step c = none) : absorbingNext step c = c := by simp [absorbingNext, h]

@[simp] theorem absorbingNext_of_some (step : C → Option C) {c d : C}
    (h : step c = some d) : absorbingNext step c = d := by simp [absorbingNext, h]

private def advance (step : C → Option C) (c : Option C) : Option C := c.bind step

private theorem advance_iterate_none (step : C → Option C) (n : Nat) :
    (advance step)^[n] none = none := Function.iterate_fixed rfl n

theorem absorbing_of_successfulTrace (step : C → Option C) (n : Nat) (a b : C)
    (h : (fun c : Option C => c.bind step)^[n] (some a) = some b) :
    (absorbingNext step)^[n] a = b := by
  change (advance step)^[n] (some a) = some b at h
  induction n generalizing a with
  | zero => exact Option.some.inj h
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (advance step)^[n] (step a) = some b at h
    cases hs : step a with
    | none =>
      rw [hs, advance_iterate_none] at h
      contradiction
    | some c =>
      rw [hs] at h
      rw [absorbingNext_of_some step hs]
      exact ih c h

def executionToAbsorbing (step : C → Option C) (a : C) (T : Nat) :
    StateTransition.EvalsToInTime step a (some ((absorbingNext step)^[T] a)) T := by
  induction T generalizing a with
  | zero => exact StateTransition.EvalsToInTime.refl step a
  | succ n ih =>
    cases hs : step a with
    | none =>
      have fixed : (absorbingNext step)^[n + 1] a = a :=
        Function.iterate_fixed (absorbingNext_of_none step hs) _
      exact {
        steps := 0
        evals_in_steps := by rw [fixed]; rfl
        steps_le_m := Nat.zero_le _ }
    | some b =>
      let first : StateTransition.EvalsToInTime step a (some b) 1 := {
        steps := 1
        evals_in_steps := by change step a = some b; exact hs
        steps_le_m := le_rfl }
      have full := StateTransition.EvalsToInTime.trans step 1 n a b
        (some ((absorbingNext step)^[n] b)) first (ih b)
      simpa only [Function.iterate_succ_apply, absorbingNext_of_some step hs] using full

theorem absorbing_eq_of_execution (step : C → Option C) {a b : C} {T : Nat}
    (execution : StateTransition.EvalsToInTime step a (some b) T)
    (halted : step b = none) : (absorbingNext step)^[T] a = b := by
  have hs : (absorbingNext step)^[execution.steps] a = b := by
    apply absorbing_of_successfulTrace
    exact execution.evals_in_steps
  have ht : T = (T - execution.steps) + execution.steps :=
    (Nat.sub_add_cancel execution.steps_le_m).symm
  rw [ht, Function.iterate_add_apply, hs]
  exact Function.iterate_fixed (absorbingNext_of_none step halted) _

end Transition

abbrev stickyNext (tm : Turing.FinTM2) : tm.Cfg → tm.Cfg := absorbingNext tm.step

def run (tm : Turing.FinTM2) (input : List (tm.Γ tm.k₀)) (n : Nat) : tm.Cfg :=
  (stickyNext tm)^[n] (Turing.initList tm input)

@[simp] theorem run_zero (tm : Turing.FinTM2) (input : List (tm.Γ tm.k₀)) :
    run tm input 0 = Turing.initList tm input := rfl

theorem run_succ (tm : Turing.FinTM2) (input : List (tm.Γ tm.k₀)) (n : Nat) :
    run tm input (n + 1) = stickyNext tm (run tm input n) := by
  simp only [run, Function.iterate_succ_apply']

theorem step_none_iff (tm : Turing.FinTM2) (c : tm.Cfg) :
    tm.step c = none ↔ c.l = none := by
  cases c with
  | mk label state tapes =>
    cases label <;> simp [Turing.FinTM2.step, Turing.TM2.step]
    rfl

theorem stickyNext_live (tm : Turing.FinTM2) (c : tm.Cfg) (label : tm.Λ)
    (h : c.l = some label) :
    stickyNext tm c = Turing.TM2.stepAux (tm.m label) c.var c.stk := by
  cases c with
  | mk l state tapes =>
    change l = some label at h
    subst l
    rfl

theorem run_eq_halt_of_outputs (tm : Turing.FinTM2)
    (input : List (tm.Γ tm.k₀)) (output : List (tm.Γ tm.k₁)) (T : Nat)
    (h : Turing.TM2OutputsInTime tm input (some output) T) :
    run tm input T = Turing.haltList tm output :=
  absorbing_eq_of_execution tm.step h rfl

def outputs_of_run_eq_halt (tm : Turing.FinTM2)
    (input : List (tm.Γ tm.k₀)) (output : List (tm.Γ tm.k₁)) (T : Nat)
    (h : run tm input T = Turing.haltList tm output) :
    Turing.TM2OutputsInTime tm input (some output) T := by
  change StateTransition.EvalsToInTime tm.step (Turing.initList tm input)
    (some (Turing.haltList tm output)) T
  have e : StateTransition.EvalsToInTime tm.step (Turing.initList tm input)
      (some (run tm input T)) T := executionToAbsorbing tm.step _ T
  rw [h] at e
  exact e

theorem outputs_iff_run_eq_halt (tm : Turing.FinTM2)
    (input : List (tm.Γ tm.k₀)) (output : List (tm.Γ tm.k₁)) (T : Nat) :
    Nonempty (Turing.TM2OutputsInTime tm input (some output) T) ↔
      run tm input T = Turing.haltList tm output :=
  ⟨fun ⟨h⟩ => run_eq_halt_of_outputs tm input output T h,
    fun h => ⟨outputs_of_run_eq_halt tm input output T h⟩⟩

def IsStickyTrace (tm : Turing.FinTM2) (T : Nat) (tr : Fin (T + 1) → tm.Cfg) : Prop :=
  ∀ i : Fin T, tr i.succ = stickyNext tm (tr i.castSucc)

def boundedTrace (tm : Turing.FinTM2) (input : List (tm.Γ tm.k₀)) (T : Nat) :
    Fin (T + 1) → tm.Cfg := fun i => run tm input i.val

theorem boundedTrace_isSticky (tm : Turing.FinTM2)
    (input : List (tm.Γ tm.k₀)) (T : Nat) : IsStickyTrace tm T (boundedTrace tm input T) := by
  intro i
  exact run_succ tm input i.val

theorem trace_eq_run (tm : Turing.FinTM2) (input : List (tm.Γ tm.k₀)) (T : Nat)
    (tr : Fin (T + 1) → tm.Cfg) (initial : tr 0 = Turing.initList tm input)
    (next : IsStickyTrace tm T tr) (i : Fin (T + 1)) : tr i = run tm input i.val := by
  have h : ∀ n (hn : n ≤ T), tr ⟨n, by omega⟩ = run tm input n := by
    intro n
    induction n with
    | zero => intro hn; exact initial
    | succ n ih =>
      intro hn
      have hnT : n < T := by omega
      have hs := next ⟨n, hnT⟩
      change tr ⟨n + 1, by omega⟩ = stickyNext tm (tr ⟨n, by omega⟩) at hs
      rw [run_succ, ← ih (Nat.le_of_lt hnT)]
      exact hs
  exact h i.val (by omega)

theorem outputs_iff_trace (tm : Turing.FinTM2)
    (input : List (tm.Γ tm.k₀)) (output : List (tm.Γ tm.k₁)) (T : Nat) :
    Nonempty (Turing.TM2OutputsInTime tm input (some output) T) ↔
      ∃ tr : Fin (T + 1) → tm.Cfg,
        tr 0 = Turing.initList tm input ∧ IsStickyTrace tm T tr ∧
        tr (Fin.last T) = Turing.haltList tm output := by
  constructor
  · rintro ⟨h⟩
    refine ⟨boundedTrace tm input T, rfl, boundedTrace_isSticky tm input T, ?_⟩
    exact run_eq_halt_of_outputs tm input output T h
  · rintro ⟨tr, h0, hs, hT⟩
    apply (outputs_iff_run_eq_halt tm input output T).mpr
    have he := trace_eq_run tm input T tr h0 hs (Fin.last T)
    exact he.symm.trans hT

noncomputable def stackCapacity (tm : Turing.FinTM2)
    (input : List (tm.Γ tm.k₀)) (T : Nat) : Nat :=
  input.length + T * Runtime.programPushBound tm

theorem run_stack_bound (tm : Turing.FinTM2) (input : List (tm.Γ tm.k₀))
    (n : Nat) (k : tm.K) :
    ((run tm input n).stk k).length ≤ input.length + n * Runtime.programPushBound tm := by
  have h := Runtime.executionSizeBound tm.step (fun c => (c.stk k).length)
    (Runtime.programPushBound tm) (Runtime.stepStackLength tm k)
    (executionToAbsorbing tm.step (Turing.initList tm input) n)
  exact h.trans (Nat.add_le_add_right (Runtime.initialStackLength tm input k) _)

theorem run_stack_le (tm : Turing.FinTM2) (input : List (tm.Γ tm.k₀))
    (T n : Nat) (hn : n ≤ T) (k : tm.K) :
    ((run tm input n).stk k).length ≤ stackCapacity tm input T :=
  (run_stack_bound tm input n k).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right (Runtime.programPushBound tm) hn) _)

theorem statement_budget (tm : Turing.FinTM2) (input : List (tm.Γ tm.k₀))
    (T n : Nat) (hn : n < T) (label : tm.Λ) (k : tm.K) :
    ((run tm input n).stk k).length + Runtime.statementPushBound (tm.m label) ≤
      stackCapacity tm input T := by
  have hlen := run_stack_bound tm input n k
  have hstmt := Runtime.statement_le_programPushBound tm label
  have htime := Nat.mul_le_mul_right (Runtime.programPushBound tm) (show n + 1 ≤ T by omega)
  rw [Nat.add_mul, Nat.one_mul] at htime
  unfold stackCapacity
  omega

section Statement
variable {K : Type} {Γ : K → Type} {Λ σ : Type} [DecidableEq K]

def StackBound (S : Nat) (tapes : ∀ k, List (Γ k)) : Prop :=
  ∀ k, (tapes k).length ≤ S

def StatementSafe (S : Nat) : Turing.TM2.Stmt Γ Λ σ → σ → (∀ k, List (Γ k)) → Prop
  | .push k f q, v, tapes => StackBound S tapes ∧ (tapes k).length < S ∧
      StatementSafe S q v (Function.update tapes k (f v :: tapes k))
  | .peek k f q, v, tapes => StackBound S tapes ∧
      StatementSafe S q (f v (tapes k).head?) tapes
  | .pop k f q, v, tapes => StackBound S tapes ∧
      StatementSafe S q (f v (tapes k).head?) (Function.update tapes k (tapes k).tail)
  | .load f q, v, tapes => StackBound S tapes ∧ StatementSafe S q (f v) tapes
  | .branch f yes no, v, tapes => StackBound S tapes ∧
      (if f v then StatementSafe S yes v tapes else StatementSafe S no v tapes)
  | .goto _, _, tapes => StackBound S tapes
  | .halt, _, tapes => StackBound S tapes

theorem StatementSafe.stackBound {S : Nat} {stmt : Turing.TM2.Stmt Γ Λ σ}
    {state : σ} {tapes : ∀ k, List (Γ k)} (h : StatementSafe S stmt state tapes) :
    StackBound S tapes := by
  cases stmt <;> first | exact h.1 | exact h

theorem StatementSafe.push_room {S : Nat} {k : K} {f : σ → Γ k}
    {q : Turing.TM2.Stmt Γ Λ σ} {state : σ} {tapes : ∀ k, List (Γ k)}
    (h : StatementSafe S (.push k f q) state tapes) : (tapes k).length < S := h.2.1

theorem StatementSafe.mono {S S' : Nat} {stmt : Turing.TM2.Stmt Γ Λ σ}
    {state : σ} {tapes : ∀ k, List (Γ k)} (h : StatementSafe S stmt state tapes)
    (hSS' : S ≤ S') : StatementSafe S' stmt state tapes := by
  induction stmt generalizing state tapes with
  | push j f q ih =>
    exact ⟨fun k => (h.1 k).trans hSS', lt_of_lt_of_le h.2.1 hSS', ih h.2.2⟩
  | peek j f q ih => exact ⟨fun k => (h.1 k).trans hSS', ih h.2⟩
  | pop j f q ih => exact ⟨fun k => (h.1 k).trans hSS', ih h.2⟩
  | load f q ih => exact ⟨fun k => (h.1 k).trans hSS', ih h.2⟩
  | branch f yes no ihYes ihNo =>
    refine ⟨fun k => (h.1 k).trans hSS', ?_⟩
    cases decision : f state with
    | false =>
      have hs : StatementSafe S no state tapes := by simpa [decision] using h.2
      simpa [decision] using ihNo hs
    | true =>
      have hs : StatementSafe S yes state tapes := by simpa [decision] using h.2
      simpa [decision] using ihYes hs
  | goto f => exact fun k => (h k).trans hSS'
  | halt => exact fun k => (h k).trans hSS'

theorem StatementSafe.resultBound {S : Nat} {stmt : Turing.TM2.Stmt Γ Λ σ}
    {state : σ} {tapes : ∀ k, List (Γ k)} (h : StatementSafe S stmt state tapes) :
    StackBound S (Turing.TM2.stepAux stmt state tapes).stk := by
  induction stmt generalizing state tapes with
  | push j f q ih => exact ih h.2.2
  | peek j f q ih => exact ih h.2
  | pop j f q ih => exact ih h.2
  | load f q ih => exact ih h.2
  | branch f yes no ihYes ihNo =>
    cases decision : f state with
    | false =>
      have hs : StatementSafe S no state tapes := by simpa [decision] using h.2
      simpa only [Turing.TM2.stepAux, decision, Bool.cond_false] using ihNo hs
    | true =>
      have hs : StatementSafe S yes state tapes := by simpa [decision] using h.2
      simpa only [Turing.TM2.stepAux, decision, Bool.cond_true] using ihYes hs
  | goto f => exact h
  | halt => exact h

omit [DecidableEq K] in
private theorem stackBound_of_budget (S : Nat) (stmt : Turing.TM2.Stmt Γ Λ σ)
    (tapes : ∀ k, List (Γ k))
    (h : ∀ k, (tapes k).length + Runtime.statementPushBound stmt ≤ S) : StackBound S tapes := by
  intro k
  have hk := h k
  omega

theorem statementSafe_of_budget (S : Nat) (stmt : Turing.TM2.Stmt Γ Λ σ)
    (state : σ) (tapes : ∀ k, List (Γ k))
    (h : ∀ k, (tapes k).length + Runtime.statementPushBound stmt ≤ S) :
    StatementSafe S stmt state tapes := by
  induction stmt generalizing state tapes with
  | push j f q ih =>
    refine ⟨stackBound_of_budget S _ tapes h, ?_, ?_⟩
    · have hj := h j
      simp only [Runtime.statementPushBound] at hj
      omega
    · apply ih
      intro k
      have hk := h k
      have changed : ((Function.update tapes j (f state :: tapes j)) k).length ≤
          (tapes k).length + 1 := by
        by_cases same : k = j
        · subst k; simp
        · simp [Function.update, same]
      simp only [Runtime.statementPushBound] at hk
      omega
  | peek j f q ih =>
    exact ⟨stackBound_of_budget S _ tapes h, ih _ _ h⟩
  | pop j f q ih =>
    refine ⟨stackBound_of_budget S _ tapes h, ?_⟩
    apply ih
    intro k
    have hk := h k
    have changed : ((Function.update tapes j (tapes j).tail) k).length ≤
        (tapes k).length := by
      by_cases same : k = j
      · subst k; simp
      · simp [Function.update, same]
    simp only [Runtime.statementPushBound] at hk
    omega
  | load f q ih =>
    exact ⟨stackBound_of_budget S _ tapes h, ih _ _ h⟩
  | branch f yes no ihYes ihNo =>
    refine ⟨stackBound_of_budget S _ tapes h, ?_⟩
    cases decision : f state with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply ihNo
      intro k
      have hk := h k
      have hm := Nat.le_max_right (Runtime.statementPushBound yes) (Runtime.statementPushBound no)
      simp only [Runtime.statementPushBound] at hk
      omega
    | true =>
      simp only [↓reduceIte]
      apply ihYes
      intro k
      have hk := h k
      have hm := Nat.le_max_left (Runtime.statementPushBound yes) (Runtime.statementPushBound no)
      simp only [Runtime.statementPushBound] at hk
      omega
  | goto f => exact stackBound_of_budget S _ tapes h
  | halt => exact stackBound_of_budget S _ tapes h

end Statement

theorem run_statement_safe (tm : Turing.FinTM2) (input : List (tm.Γ tm.k₀))
    (T n : Nat) (hn : n < T) (label : tm.Λ) :
    StatementSafe (stackCapacity tm input T) (tm.m label)
      (run tm input n).var (run tm input n).stk :=
  statementSafe_of_budget _ _ _ _ (statement_budget tm input T n hn label)

theorem trace_stack_le (tm : Turing.FinTM2) (input : List (tm.Γ tm.k₀)) (T : Nat)
    (tr : Fin (T + 1) → tm.Cfg) (initial : tr 0 = Turing.initList tm input)
    (next : IsStickyTrace tm T tr) (i : Fin (T + 1)) (k : tm.K) :
    ((tr i).stk k).length ≤ stackCapacity tm input T := by
  rw [trace_eq_run tm input T tr initial next i]
  exact run_stack_le tm input T i.val (by omega) k

theorem trace_statement_safe (tm : Turing.FinTM2) (input : List (tm.Γ tm.k₀)) (T : Nat)
    (tr : Fin (T + 1) → tm.Cfg) (initial : tr 0 = Turing.initList tm input)
    (next : IsStickyTrace tm T tr) (i : Fin T) (label : tm.Λ) :
    StatementSafe (stackCapacity tm input T) (tm.m label)
      (tr i.castSucc).var (tr i.castSucc).stk := by
  rw [trace_eq_run tm input T tr initial next i.castSucc]
  exact run_statement_safe tm input T i.val i.isLt label

end BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution

end OAI
end

-- SOURCE OAI.Computability.BinPacking.CookLevin.ConfigIndex (Stack lines 15-172, 174-394, 571-1306)
section
namespace OAI

namespace BinPackingGames.Foundations.Complexity.CookLevin.StackEncoding

variable {Γ : Type*}

abbrev Cells (Γ : Type*) (S : Nat) := Fin S → Option Γ

def encode (S : Nat) (xs : List Γ) : Cells Γ S := fun i => xs[i.val]?

def read {S : Nat} (cells : Cells Γ S) (n : Nat) : Option Γ :=
  if h : n < S then cells ⟨n, h⟩ else none

def head {S : Nat} (cells : Cells Γ S) : Option Γ := read cells 0

def isEmpty {S : Nat} (cells : Cells Γ S) : Bool := (head cells).isNone

def popShift {S : Nat} (cells : Cells Γ S) : Cells Γ S :=
  fun i => read cells (i.val + 1)

def pushShift {S : Nat} (a : Γ) (cells : Cells Γ S) : Cells Γ S :=
  fun i => if h : i.val = 0 then some a else cells ⟨i.val - 1, by omega⟩

@[simp] theorem encode_apply (S : Nat) (xs : List Γ) (i : Fin S) :
    encode S xs i = xs[i.val]? := rfl

@[simp] theorem encode_nil (S : Nat) : encode S ([] : List Γ) = fun _ => none := by
  funext i
  simp [encode]

@[simp] theorem read_at {S : Nat} (cells : Cells Γ S) (i : Fin S) :
    read cells i.val = cells i := by
  simp [read, i.isLt]

theorem read_of_capacity_le {S : Nat} (cells : Cells Γ S) (n : Nat) (h : S ≤ n) :
    read cells n = none := by
  simp [read, Nat.not_lt.mpr h]

theorem read_encode {S : Nat} (xs : List Γ) (hlen : xs.length ≤ S) (n : Nat) :
    read (encode S xs) n = xs[n]? := by
  by_cases hn : n < S
  · simp [read, encode, hn]
  · have hx : xs.length ≤ n := by omega
    simp [read, hn, List.getElem?_eq_none hx]

theorem head_encode {S : Nat} (xs : List Γ) (hlen : xs.length ≤ S) :
    head (encode S xs) = xs.head? := by
  rw [head, read_encode xs hlen, List.head?_eq_getElem?]

theorem head_encode_eq_none_iff {S : Nat} (xs : List Γ) (hlen : xs.length ≤ S) :
    head (encode S xs) = none ↔ xs = [] := by
  rw [head_encode xs hlen, List.head?_eq_none_iff]

theorem isEmpty_encode {S : Nat} (xs : List Γ) (hlen : xs.length ≤ S) :
    isEmpty (encode S xs) = xs.isEmpty := by
  rw [isEmpty, head_encode xs hlen]
  cases xs <;> rfl

theorem isEmpty_encode_eq_true_iff {S : Nat} (xs : List Γ) (hlen : xs.length ≤ S) :
    isEmpty (encode S xs) = true ↔ xs = [] := by
  rw [isEmpty_encode xs hlen]
  cases xs <;> simp

theorem encode_tail {S : Nat} (xs : List Γ) (hlen : xs.length ≤ S) :
    encode S xs.tail = popShift (encode S xs) := by
  funext i
  change xs.tail[i.val]? = read (encode S xs) (i.val + 1)
  rw [read_encode xs hlen, List.getElem?_tail]

theorem encode_cons {S : Nat} (a : Γ) (xs : List Γ) :
    encode S (a :: xs) = pushShift a (encode S xs) := by
  funext i
  by_cases hi : i.val = 0 <;> simp [encode, pushShift, List.getElem?_cons, hi]

theorem tail_length_le {S : Nat} (xs : List Γ) (hlen : xs.length ≤ S) :
    xs.tail.length ≤ S := by
  have ht : xs.tail.length ≤ xs.length := by simp
  omega

theorem cons_length_le {S : Nat} (a : Γ) (xs : List Γ) (hroom : xs.length < S) :
    (a :: xs).length ≤ S := by
  simp only [List.length_cons]
  omega

theorem encode_injective {S : Nat} {xs ys : List Γ}
    (hx : xs.length ≤ S) (hy : ys.length ≤ S)
    (h : encode S xs = encode S ys) : xs = ys := by
  apply List.ext_getElem?
  intro n
  rw [← read_encode xs hx n, ← read_encode ys hy n, h]

theorem encode_eq_iff {S : Nat} {xs ys : List Γ}
    (hx : xs.length ≤ S) (hy : ys.length ≤ S) :
    encode S xs = encode S ys ↔ xs = ys :=
  ⟨encode_injective hx hy, fun h => congrArg (encode S) h⟩

abbrev BoundedStack (Γ : Type*) (S : Nat) := {xs : List Γ // xs.length ≤ S}

def boundedEncoding (S : Nat) : BoundedStack Γ S ↪ Cells Γ S where
  toFun xs := encode S xs.val
  inj' := by
    intro xs ys h
    apply Subtype.ext
    exact encode_injective xs.property ys.property h

def boundedPop {S : Nat} (xs : BoundedStack Γ S) : BoundedStack Γ S :=
  ⟨xs.val.tail, tail_length_le xs.val xs.property⟩

def boundedPush {S : Nat} (a : Γ) (xs : BoundedStack Γ S)
    (hroom : xs.val.length < S) : BoundedStack Γ S :=
  ⟨a :: xs.val, cons_length_le a xs.val hroom⟩

theorem boundedPop_correct {S : Nat} (xs : BoundedStack Γ S) :
    boundedEncoding S (boundedPop xs) = popShift (boundedEncoding S xs) :=
  encode_tail xs.val xs.property

theorem boundedPush_correct {S : Nat} (a : Γ) (xs : BoundedStack Γ S)
    (hroom : xs.val.length < S) :
    boundedEncoding S (boundedPush a xs hroom) = pushShift a (boundedEncoding S xs) :=
  encode_cons a xs.val

variable {K : Type} {Alphabet : K → Type} [DecidableEq K]

def encodeTapes (S : Nat) (tapes : ∀ k, List (Alphabet k)) :
    ∀ k, Cells (Alphabet k) S := fun k => encode S (tapes k)

theorem encodeTapes_update (S : Nat) (tapes : ∀ k, List (Alphabet k))
    (k : K) (replacement : List (Alphabet k)) :
    encodeTapes S (Function.update tapes k replacement) =
      Function.update (encodeTapes S tapes) k (encode S replacement) := by
  funext j
  by_cases h : j = k
  · subst j; simp [encodeTapes]
  · simp [encodeTapes, h]

theorem encodeTapes_pop {S : Nat} (tapes : ∀ k, List (Alphabet k)) (k : K)
    (hlen : (tapes k).length ≤ S) :
    encodeTapes S (Function.update tapes k (tapes k).tail) =
      Function.update (encodeTapes S tapes) k (popShift (encode S (tapes k))) := by
  rw [encodeTapes_update, encode_tail (tapes k) hlen]

theorem encodeTapes_push (S : Nat) (tapes : ∀ k, List (Alphabet k)) (k : K)
    (a : Alphabet k) :
    encodeTapes S (Function.update tapes k (a :: tapes k)) =
      Function.update (encodeTapes S tapes) k (pushShift a (encode S (tapes k))) := by
  rw [encodeTapes_update, encode_cons]

omit [DecidableEq K] in
theorem encodeTapes_injective {S : Nat} {tapes other : ∀ k, List (Alphabet k)}
    (h : ∀ k, (tapes k).length ≤ S) (ho : ∀ k, (other k).length ≤ S)
    (heq : encodeTapes S tapes = encodeTapes S other) : tapes = other := by
  funext k
  exact encode_injective (h k) (ho k) (congrFun heq k)

end BinPackingGames.Foundations.Complexity.CookLevin.StackEncoding

namespace BinPackingGames.Foundations.Complexity.CookLevin


inductive Gate where
  | const (value : Bool)
  | not (input : Nat)
  | and (left right : Nat)
  | or (left right : Nat)
  deriving DecidableEq

def Gate.Bounded (g : Gate) (bound : Nat) : Prop :=
  match g with
  | .const _ => True
  | .not x => x < bound
  | .and x y | .or x y => x < bound ∧ y < bound

def Gate.eval (g : Gate) (wires : Nat → Bool) : Bool :=
  match g with
  | .const b => b
  | .not x => !(wires x)
  | .and x y => wires x && wires y
  | .or x y => wires x || wires y

theorem Gate.bounded_mono (g : Gate) {a b : Nat} (hab : a ≤ b)
    (h : g.Bounded a) : g.Bounded b := by
  cases g with
  | const _ => trivial
  | not _ => exact Nat.lt_of_lt_of_le h hab
  | and _ _ => exact ⟨Nat.lt_of_lt_of_le h.1 hab, Nat.lt_of_lt_of_le h.2 hab⟩
  | or _ _ => exact ⟨Nat.lt_of_lt_of_le h.1 hab, Nat.lt_of_lt_of_le h.2 hab⟩

theorem Gate.eval_congr (g : Gate) {bound : Nat} (hg : g.Bounded bound)
    (A B : Nat → Bool) (h : ∀ j, j < bound → A j = B j) :
    g.eval A = g.eval B := by
  cases g with
  | const b => rfl
  | not x => simp only [Gate.eval, h x hg]
  | and x y => simp only [Gate.eval, h x hg.1, h y hg.2]
  | or x y => simp only [Gate.eval, h x hg.1, h y hg.2]

def Ordered (start : Nat) (gates : List Gate) : Prop :=
  ∀ i (hi : i < gates.length), gates[i].Bounded (start + i)

def Consistent (start : Nat) (gates : List Gate) (wires : Nat → Bool) : Prop :=
  ∀ i (hi : i < gates.length), wires (start + i) = gates[i].eval wires

@[simp] theorem ordered_nil (start : Nat) : Ordered start [] := by
  intro i hi
  simp at hi

theorem ordered_cons (start : Nat) (g : Gate) (gs : List Gate) :
    Ordered start (g :: gs) ↔ g.Bounded start ∧ Ordered (start + 1) gs := by
  unfold Ordered
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h0 := h 0 (by simp)
      change g.Bounded (start + 0) at h0
      simpa only [Nat.add_zero] using h0
    · intro i hi
      have ht := h (i + 1) (by simpa using hi)
      change gs[i].Bounded (start + (i + 1)) at ht
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht
  · rintro ⟨hg, hgs⟩ i hi
    cases i with
    | zero => simpa using hg
    | succ i =>
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        hgs i (by simpa using hi)

@[simp] theorem consistent_nil (start : Nat) (A : Nat → Bool) :
    Consistent start [] A := by
  intro i hi
  simp at hi

theorem consistent_cons (start : Nat) (g : Gate) (gs : List Gate) (A : Nat → Bool) :
    Consistent start (g :: gs) A ↔ A start = g.eval A ∧ Consistent (start + 1) gs A := by
  unfold Consistent
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h0 := h 0 (by simp)
      change A (start + 0) = g.eval A at h0
      simpa only [Nat.add_zero] using h0
    · intro i hi
      have ht := h (i + 1) (by simpa using hi)
      change A (start + (i + 1)) = gs[i].eval A at ht
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht
  · rintro ⟨hg, hgs⟩ i hi
    cases i with
    | zero => simpa using hg
    | succ i =>
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        hgs i (by simpa using hi)

theorem consistent_append (start : Nat) (gs hs : List Gate) (A : Nat → Bool) :
    Consistent start (gs ++ hs) A ↔
      Consistent start gs A ∧ Consistent (start + gs.length) hs A := by
  induction gs generalizing start with
  | nil => simp [Consistent]
  | cons g gs ih =>
    simp only [List.cons_append, consistent_cons, ih, List.length_cons]
    simp only [Nat.add_comm, Nat.add_left_comm, and_assoc]

def run (start : Nat) : List Gate → (Nat → Bool) → (Nat → Bool)
  | [], A => A
  | g :: gs, A => run (start + 1) gs (Function.update A start (g.eval A))

theorem run_eq_of_lt (start : Nat) (gs : List Gate) (A : Nat → Bool)
    (j : Nat) (hj : j < start) : run start gs A j = A j := by
  induction gs generalizing start A with
  | nil => rfl
  | cons g gs ih =>
    rw [run, ih (start + 1) _ (by omega)]
    exact Function.update_of_ne (by omega) _ _

theorem run_append (start : Nat) (gs hs : List Gate) (A : Nat → Bool) :
    run start (gs ++ hs) A = run (start + gs.length) hs (run start gs A) := by
  induction gs generalizing start A with
  | nil => simp [run]
  | cons g gs ih =>
    simpa [run, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      ih (start + 1) (Function.update A start (g.eval A))

@[simp] theorem run_singleton (start : Nat) (g : Gate) (A : Nat → Bool) :
    run start [g] A = Function.update A start (g.eval A) := rfl

@[simp] theorem run_singleton_here (start : Nat) (g : Gate) (A : Nat → Bool) :
    run start [g] A start = g.eval A := by simp

theorem run_singleton_other (start : Nat) (g : Gate) (A : Nat → Bool)
    (j : Nat) (hj : j ≠ start) : run start [g] A j = A j := by
  simp [hj]

theorem Ordered.append {start : Nat} {gs hs : List Gate}
    (hg : Ordered start gs) (hh : Ordered (start + gs.length) hs) :
    Ordered start (gs ++ hs) := by
  induction gs generalizing start with
  | nil => simpa using hh
  | cons g gs ih =>
    rcases (ordered_cons start g gs).mp hg with ⟨h0, ht⟩
    apply (ordered_cons start g (gs ++ hs)).mpr
    refine ⟨h0, ih ht ?_⟩
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh

theorem run_consistent (start : Nat) (gs : List Gate) (A : Nat → Bool)
    (h : Ordered start gs) : Consistent start gs (run start gs A) := by
  induction gs generalizing start A with
  | nil => exact consistent_nil start A
  | cons g gs ih =>
    rcases (ordered_cons start g gs).mp h with ⟨hg, hgs⟩
    apply (consistent_cons start g gs _).mpr
    constructor
    · have hout : run start (g :: gs) A start = g.eval A := by
        rw [run, run_eq_of_lt (start + 1) gs _ start (by omega)]
        exact Function.update_self start _ _
      rw [hout]
      exact Gate.eval_congr g hg A (run start (g :: gs) A)
        (fun j hj => (run_eq_of_lt start (g :: gs) A j hj).symm)
    · exact ih (start + 1) _ hgs

theorem run_unique (start : Nat) (gs : List Gate) (A B : Nat → Bool)
    (ho : Ordered start gs) (hc : Consistent start gs B)
    (ha : ∀ j, j < start → A j = B j) :
    ∀ j, j < start + gs.length → run start gs A j = B j := by
  induction gs generalizing start A with
  | nil =>
    intro j hj
    exact ha j (by simpa using hj)
  | cons g gs ih =>
    rcases (ordered_cons start g gs).mp ho with ⟨hg, hgs⟩
    rcases (consistent_cons start g gs B).mp hc with ⟨hb, hbs⟩
    have hnext : ∀ j, j < start + 1 →
        Function.update A start (g.eval A) j = B j := by
      intro j hj
      by_cases heq : j = start
      · subst j
        rw [Function.update_self]
        exact (Gate.eval_congr g hg A B ha).trans hb.symm
      · rw [Function.update_of_ne heq]
        exact ha j (by omega)
    intro j hj
    exact ih (start + 1) _ hgs hbs hnext j (by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hj)

structure Circuit where
  inputs : Nat
  gates : List Gate
  ordered : Ordered inputs gates
  output : Fin (inputs + gates.length)

abbrev Circuit.wires (C : Circuit) : Nat := C.inputs + C.gates.length

def inputEnv {n : Nat} (input : Fin n → Bool) : Nat → Bool :=
  fun j => if h : j < n then input ⟨j, h⟩ else false

def Circuit.evalWires (C : Circuit) (input : Fin C.inputs → Bool) : Nat → Bool :=
  run C.inputs C.gates (inputEnv input)

def Circuit.eval (C : Circuit) (input : Fin C.inputs → Bool) : Bool :=
  C.evalWires input C.output.val

theorem Circuit.evalWires_input (C : Circuit) (input : Fin C.inputs → Bool)
    (j : Fin C.inputs) : C.evalWires input j.val = input j := by
  rw [Circuit.evalWires, run_eq_of_lt _ _ _ _ j.isLt]
  simp [inputEnv, j.isLt]

theorem Circuit.evalWires_consistent (C : Circuit) (input : Fin C.inputs → Bool) :
    Consistent C.inputs C.gates (C.evalWires input) :=
  run_consistent C.inputs C.gates (inputEnv input) C.ordered

theorem Consistent.congr {start : Nat} {gs : List Gate} {A B : Nat → Bool}
    (hc : Consistent start gs A) (ho : Ordered start gs)
    (hab : ∀ j, j < start + gs.length → A j = B j) :
    Consistent start gs B := by
  intro i hi
  have hbound := Gate.bounded_mono gs[i] (by omega : start + i ≤ start + gs.length)
    (ho i hi)
  calc
    B (start + i) = A (start + i) := (hab _ (by omega)).symm
    _ = gs[i].eval A := hc i hi
    _ = gs[i].eval B := Gate.eval_congr gs[i] hbound A B hab

end BinPackingGames.Foundations.Complexity.CookLevin

namespace BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

open Turing
open StackEncoding BoundedExecution

inductive Expr (ι : Type*) where
  | input (index : ι)
  | const (value : Bool)
  | not (arg : Expr ι)
  | and (left right : Expr ι)
  | or (left right : Expr ι)

namespace Expr

variable {ι : Type*}

def eval (input : ι → Bool) : Expr ι → Bool
  | .input i => input i
  | .const b => b
  | .not e => !(eval input e)
  | .and e f => eval input e && eval input f
  | .or e f => eval input e || eval input f

theorem eval_congr (e : Expr ι) (u v : ι → Bool) (h : ∀ i, u i = v i) :
    e.eval u = e.eval v := by
  have : u = v := funext h
  rw [this]

def rename {κ : Type*} (f : ι → κ) : Expr ι → Expr κ
  | .input i => .input (f i)
  | .const b => .const b
  | .not e => .not (e.rename f)
  | .and e g => .and (e.rename f) (g.rename f)
  | .or e g => .or (e.rename f) (g.rename f)

@[simp] theorem eval_rename {κ : Type*} (f : ι → κ) (e : Expr ι) (input : κ → Bool) :
    (e.rename f).eval input = e.eval (fun i => input (f i)) := by
  induction e <;> simp_all [rename, eval]

def size : Expr ι → Nat
  | .input _ | .const _ => 1
  | .not e => e.size + 1
  | .and e f | .or e f => e.size + f.size + 1

theorem size_pos (e : Expr ι) : 0 < e.size := by
  cases e <;> simp [size]

@[simp] theorem size_rename {κ : Type*} (f : ι → κ) (e : Expr ι) :
    (e.rename f).size = e.size := by
  induction e <;> simp_all [rename, size]

def root (start : Nat) (e : Expr ι) : Nat := start + e.size - 1

theorem root_lt (start : Nat) (e : Expr ι) : e.root start < start + e.size := by
  have := e.size_pos
  unfold root
  omega

@[simp] theorem root_not (start : Nat) (e : Expr ι) :
    (Expr.not e).root start = start + e.size := by
  simp only [root, size]
  omega

@[simp] theorem root_and (start : Nat) (e f : Expr ι) :
    (Expr.and e f).root start = start + (e.size + f.size) := by
  simp only [root, size]
  omega

@[simp] theorem root_or (start : Nat) (e f : Expr ι) :
    (Expr.or e f).root start = start + (e.size + f.size) := by
  simp only [root, size]
  omega

def gates (wire : ι → Nat) (start : Nat) : Expr ι → List Gate
  | .input i => [.or (wire i) (wire i)]
  | .const b => [.const b]
  | .not e => e.gates wire start ++ [.not (e.root start)]
  | .and e f => e.gates wire start ++ f.gates wire (start + e.size) ++
      [.and (e.root start) (f.root (start + e.size))]
  | .or e f => e.gates wire start ++ f.gates wire (start + e.size) ++
      [.or (e.root start) (f.root (start + e.size))]

@[simp] theorem gates_length (e : Expr ι) (wire : ι → Nat) (start : Nat) :
    (e.gates wire start).length = e.size := by
  induction e generalizing start <;> simp_all [gates, size, Nat.add_assoc]

private theorem ordered_singleton (start : Nat) (g : Gate) (h : g.Bounded start) :
    Ordered start [g] := by
  exact (ordered_cons start g []).mpr ⟨h, ordered_nil _⟩

theorem gates_ordered (e : Expr ι) (wire : ι → Nat) (start : Nat)
    (hw : ∀ i, wire i < start) : Ordered start (e.gates wire start) := by
  induction e generalizing start with
  | input i => exact ordered_singleton start _ ⟨hw i, hw i⟩
  | const b => exact ordered_singleton start _ trivial
  | not e ih =>
    apply (ih start hw).append
    simpa only [gates_length] using
      ordered_singleton (start + e.size) (.not (e.root start)) (e.root_lt start)
  | and e f ihe ihf =>
    have hf := ihf (start + e.size) (fun i => lt_of_lt_of_le (hw i) (by omega))
    have hp : Ordered start (e.gates wire start ++ f.gates wire (start + e.size)) :=
      (ihe start hw).append (by simpa only [gates_length] using hf)
    apply hp.append
    simp only [List.length_append, gates_length]
    apply ordered_singleton
    exact ⟨lt_of_lt_of_le (e.root_lt start) (by omega), by
      simpa only [Nat.add_assoc] using f.root_lt (start + e.size)⟩
  | or e f ihe ihf =>
    have hf := ihf (start + e.size) (fun i => lt_of_lt_of_le (hw i) (by omega))
    have hp : Ordered start (e.gates wire start ++ f.gates wire (start + e.size)) :=
      (ihe start hw).append (by simpa only [gates_length] using hf)
    apply hp.append
    simp only [List.length_append, gates_length]
    apply ordered_singleton
    exact ⟨lt_of_lt_of_le (e.root_lt start) (by omega), by
      simpa only [Nat.add_assoc] using f.root_lt (start + e.size)⟩

private theorem consistent_singleton (start : Nat) (g : Gate) (A : Nat → Bool)
    (h : Consistent start [g] A) : A start = g.eval A := by
  exact ((consistent_cons start g [] A).mp h).1

theorem eval_of_consistent (e : Expr ι) (wire : ι → Nat) (start : Nat)
    (A : Nat → Bool) (h : Consistent start (e.gates wire start) A) :
    A (e.root start) = e.eval (fun i => A (wire i)) := by
  induction e generalizing start with
  | input i =>
    simpa [gates, root, size, Gate.eval, eval] using
      consistent_singleton start (.or (wire i) (wire i)) A h
  | const b =>
    simpa [gates, root, size, Gate.eval, eval] using
      consistent_singleton start (.const b) A h
  | not e ih =>
    obtain ⟨he, hg⟩ := (consistent_append start _ _ A).mp h
    simp only [gates_length] at hg
    have hg' := consistent_singleton _ _ _ hg
    simpa only [root_not, Gate.eval, eval, ih start he] using hg'
  | and e f ihe ihf =>
    obtain ⟨hef, hg⟩ := (consistent_append start _ _ A).mp h
    obtain ⟨he, hf⟩ := (consistent_append start _ _ A).mp hef
    simp only [gates_length] at hf
    simp only [List.length_append, gates_length] at hg
    have hg' := consistent_singleton _ _ _ hg
    have he' := ihe start he
    have hf' := ihf (start + e.size) hf
    simpa only [root_and, Gate.eval, eval,
      he', hf'] using hg'
  | or e f ihe ihf =>
    obtain ⟨hef, hg⟩ := (consistent_append start _ _ A).mp h
    obtain ⟨he, hf⟩ := (consistent_append start _ _ A).mp hef
    simp only [gates_length] at hf
    simp only [List.length_append, gates_length] at hg
    have hg' := consistent_singleton _ _ _ hg
    have he' := ihe start he
    have hf' := ihf (start + e.size) hf
    simpa only [root_or, Gate.eval, eval,
      he', hf'] using hg'

def circuit {n : Nat} (wire : ι → Fin n) (e : Expr ι) : Circuit where
  inputs := n
  gates := e.gates (fun i => (wire i).val) n
  ordered := e.gates_ordered _ _ (fun i => (wire i).isLt)
  output := ⟨e.root n, by simpa only [gates_length] using e.root_lt n⟩

theorem circuit_eval {n : Nat} (wire : ι → Fin n) (e : Expr ι) (input : Fin n → Bool) :
    (e.circuit wire).eval input = e.eval (fun i => input (wire i)) := by
  have h := e.eval_of_consistent (fun i => (wire i).val) n
    ((e.circuit wire).evalWires input) ((e.circuit wire).evalWires_consistent input)
  change (e.circuit wire).eval input = _ at h
  rw [h]
  apply eval_congr
  intro i
  exact (e.circuit wire).evalWires_input input (wire i)

def mux (condition yes no : Expr ι) : Expr ι :=
  .or (.and condition yes) (.and (.not condition) no)

@[simp] theorem eval_mux (input : ι → Bool) (c x y : Expr ι) :
    (mux c x y).eval input = if c.eval input then x.eval input else y.eval input := by
  cases hc : c.eval input <;> simp [mux, eval, hc]

def disjoin : List (Expr ι) → Expr ι
  | [] => .const false
  | e :: rest => .or e (disjoin rest)

theorem eval_disjoin_true (input : ι → Bool) (es : List (Expr ι)) :
    (disjoin es).eval input = true ↔ ∃ e ∈ es, e.eval input = true := by
  induction es with
  | nil => simp [disjoin, eval]
  | cons e es ih => simp [disjoin, eval, ih]

theorem size_disjoin_le (es : List (Expr ι)) (C : Nat)
    (h : ∀ e ∈ es, e.size ≤ C) : (disjoin es).size ≤ es.length * (C + 1) + 1 := by
  induction es generalizing C with
  | nil => simp [disjoin, size]
  | cons e es ih =>
    have he := h e (by simp)
    have ht := ih C (fun f hf => h f (by simp [hf]))
    simp only [disjoin, size, List.length_cons, Nat.succ_mul]
    omega

end Expr

private theorem bool_ext {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

noncomputable def table {ι A B : Type*} [Fintype A] [DecidableEq B]
    (f : A → B) (x : A → Expr ι) (b : B) : Expr ι :=
  Expr.disjoin (Finset.univ.toList.map (fun a => .and (x a) (.const (decide (f a = b)))))

theorem eval_table {ι A B : Type*} [Fintype A] [DecidableEq A] [DecidableEq B]
    (input : ι → Bool) (f : A → B) (x : A → Expr ι) (a : A)
    (hx : ∀ z, (x z).eval input = decide (a = z)) (b : B) :
    (table f x b).eval input = decide (f a = b) := by
  apply bool_ext
  simp only [table, Expr.eval_disjoin_true, List.mem_map]
  constructor
  · rintro ⟨_, ⟨z, _, rfl⟩, hz⟩
    simp only [Expr.eval, hx, Bool.and_eq_true, decide_eq_true_eq] at hz
    rcases hz with ⟨rfl, hz⟩
    exact decide_eq_true hz
  · intro h
    refine ⟨.and (x a) (.const (decide (f a = b))), ?_, ?_⟩
    · exact ⟨a, by simp, rfl⟩
    · simp [Expr.eval, hx, h]

noncomputable def table₂ {ι A B C : Type*} [Fintype A] [Fintype B] [DecidableEq C]
    (f : A → B → C) (x : A → Expr ι) (y : B → Expr ι) (c : C) : Expr ι :=
  table (fun p : A × B => f p.1 p.2) (fun p => .and (x p.1) (y p.2)) c

theorem eval_table₂ {ι A B C : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (input : ι → Bool) (f : A → B → C) (x : A → Expr ι) (y : B → Expr ι)
    (a : A) (b : B) (hx : ∀ z, (x z).eval input = decide (a = z))
    (hy : ∀ z, (y z).eval input = decide (b = z)) (c : C) :
    (table₂ f x y c).eval input = decide (f a b = c) := by
  apply eval_table input _ _ (a, b)
  rintro ⟨za, zb⟩
  simp [Expr.eval, hx, hy, Prod.mk.injEq]

theorem size_table_le {ι A B : Type*} [Fintype A] [DecidableEq B]
    (f : A → B) (x : A → Expr ι) (b : B) (C : Nat) (h : ∀ a, (x a).size ≤ C) :
    (table f x b).size ≤ Fintype.card A * (C + 3) + 1 := by
  unfold table
  have hb : ∀ e ∈ Finset.univ.toList.map (fun a => Expr.and (x a)
      (.const (decide (f a = b)))), e.size ≤ C + 2 := by
    intro e he
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp he
    simpa only [Expr.size, Nat.add_assoc] using Nat.add_le_add_right (h a) 2
  simpa [Nat.add_assoc] using Expr.size_disjoin_le _ (C + 2) hb

theorem size_table₂_le {ι A B D : Type*} [Fintype A] [Fintype B] [DecidableEq D]
    (f : A → B → D) (x : A → Expr ι) (y : B → Expr ι) (d : D) (C : Nat)
    (hx : ∀ a, (x a).size ≤ C) (hy : ∀ b, (y b).size ≤ C) :
    (table₂ f x y d).size ≤ (Fintype.card A * Fintype.card B) * (2 * C + 4) + 1 := by
  have h := size_table_le (fun p : A × B => f p.1 p.2)
    (fun p => Expr.and (x p.1) (y p.2)) d (2 * C + 1) (fun p => by
      have := hx p.1
      have := hy p.2
      simp only [Expr.size]
      omega)
  simpa only [table₂, Fintype.card_prod, Nat.add_assoc] using h

section Statements

variable {K : Type} {Γ : K → Type} {Λ σ ι : Type}
variable [DecidableEq K] [Fintype σ] [DecidableEq σ]
variable [∀ k, Fintype (Γ k)] [∀ k, DecidableEq (Γ k)] [DecidableEq Λ]

structure DataBits (ι : Type) (Γ : K → Type) (σ : Type) (S : Nat) where
  state : σ → Expr ι
  cells : ∀ k, Fin S → Option (Γ k) → Expr ι

structure ResultBits (ι : Type) (Γ : K → Type) (Λ σ : Type) (S : Nat)
    extends DataBits ι Γ σ S where
  label : Option Λ → Expr ι

def DataBits.Realizes {S : Nat} (bits : DataBits ι Γ σ S) (input : ι → Bool)
    (state : σ) (tapes : ∀ k, List (Γ k)) : Prop :=
  (∀ v, (bits.state v).eval input = decide (state = v)) ∧
  ∀ k i a, (bits.cells k i a).eval input = decide (encode S (tapes k) i = a)

def ResultBits.Realizes {S : Nat} (bits : ResultBits ι Γ Λ σ S) (input : ι → Bool)
    (cfg : TM2.Cfg Γ Λ σ) : Prop :=
  bits.toDataBits.Realizes input cfg.var cfg.stk ∧
  ∀ label, (bits.label label).eval input = decide (cfg.l = label)

def readBits {A : Type} [DecidableEq A] {S : Nat}
    (cells : Fin S → Option A → Expr ι) (n : Nat) (a : Option A) : Expr ι :=
  if h : n < S then cells ⟨n, h⟩ a else .const (decide ((none : Option A) = a))

theorem eval_readBits {A : Type} [DecidableEq A] {S : Nat}
    (input : ι → Bool) (bits : Fin S → Option A → Expr ι) (xs : List A)
    (hlen : xs.length ≤ S)
    (hbits : ∀ i a, (bits i a).eval input = decide (encode S xs i = a))
    (n : Nat) (a : Option A) :
    (readBits bits n a).eval input = decide (xs[n]? = a) := by
  by_cases hn : n < S
  · simp only [readBits, dite_eq_left hn]
    exact hbits ⟨n, hn⟩ a
  · have hx : xs[n]? = none := List.getElem?_eq_none (by omega)
    simp only [readBits, dite_eq_right hn, Expr.eval, hx]

noncomputable def pushBits {S : Nat} (bits : DataBits ι Γ σ S) (k : K)
    (f : σ → Γ k) : DataBits ι Γ σ S where
  state := bits.state
  cells := Function.update bits.cells k (fun i a =>
    if h : i.val = 0 then table (fun v => some (f v)) bits.state a
    else bits.cells k ⟨i.val - 1, by omega⟩ a)

noncomputable def peekBits {S : Nat} (bits : DataBits ι Γ σ S) (k : K)
    (f : σ → Option (Γ k) → σ) : DataBits ι Γ σ S where
  state := table₂ f bits.state (readBits (bits.cells k) 0)
  cells := bits.cells

noncomputable def popBits {S : Nat} (bits : DataBits ι Γ σ S) (k : K)
    (f : σ → Option (Γ k) → σ) : DataBits ι Γ σ S where
  state := table₂ f bits.state (readBits (bits.cells k) 0)
  cells := Function.update bits.cells k (fun i a => readBits (bits.cells k) (i.val + 1) a)

noncomputable def loadBits {S : Nat} (bits : DataBits ι Γ σ S)
    (f : σ → σ) : DataBits ι Γ σ S where
  state := table f bits.state
  cells := bits.cells

def muxResult {S : Nat} (condition : Expr ι) (yes no : ResultBits ι Γ Λ σ S) :
    ResultBits ι Γ Λ σ S where
  state := fun v => .mux condition (yes.state v) (no.state v)
  cells := fun k i a => .mux condition (yes.cells k i a) (no.cells k i a)
  label := fun l => .mux condition (yes.label l) (no.label l)

omit [∀ stack, Fintype (Γ stack)] in
theorem realizes_pushBits {S : Nat} (bits : DataBits ι Γ σ S) (input : ι → Bool)
    (v : σ) (tapes : ∀ k, List (Γ k)) (h : bits.Realizes input v tapes)
    (k : K) (f : σ → Γ k) :
    (pushBits bits k f).Realizes input v (Function.update tapes k (f v :: tapes k)) := by
  refine ⟨h.1, ?_⟩
  intro j i a
  by_cases hj : j = k
  · subst j
    simp only [pushBits, Function.update_self]
    by_cases hi : i.val = 0
    · rw [dite_eq_left hi, eval_table input _ _ v h.1]
      simp [encode, hi]
    · rw [dite_eq_right hi, h.2]
      apply bool_ext
      simp [encode, List.getElem?_cons, hi]
      exact ⟨of_decide_eq_true, decide_eq_true⟩
  · simpa only [pushBits, Function.update_of_ne hj] using h.2 j i a

omit [DecidableEq K] in
theorem realizes_peekBits {S : Nat} (bits : DataBits ι Γ σ S) (input : ι → Bool)
    (v : σ) (tapes : ∀ k, List (Γ k)) (h : bits.Realizes input v tapes)
    (k : K) (f : σ → Option (Γ k) → σ) (hlen : (tapes k).length ≤ S) :
    (peekBits bits k f).Realizes input (f v (tapes k).head?) tapes := by
  refine ⟨?_, h.2⟩
  intro w
  apply eval_table₂ input _ _ _ v (tapes k).head? h.1
  intro a
  simpa [List.head?_eq_getElem?] using
    eval_readBits input (bits.cells k) (tapes k) hlen (h.2 k) 0 a

theorem realizes_popBits {S : Nat} (bits : DataBits ι Γ σ S) (input : ι → Bool)
    (v : σ) (tapes : ∀ k, List (Γ k)) (h : bits.Realizes input v tapes)
    (k : K) (f : σ → Option (Γ k) → σ) (hlen : (tapes k).length ≤ S) :
    (popBits bits k f).Realizes input (f v (tapes k).head?)
      (Function.update tapes k (tapes k).tail) := by
  refine ⟨(realizes_peekBits bits input v tapes h k f hlen).1, ?_⟩
  intro j i a
  by_cases hj : j = k
  · subst j
    simp only [popBits, Function.update_self]
    rw [eval_readBits input (bits.cells k) (tapes k) hlen (h.2 k)]
    simp [encode, List.getElem?_tail]
  · simpa only [popBits, Function.update_of_ne hj] using h.2 j i a

omit [DecidableEq K] [∀ stack, Fintype (Γ stack)] in
theorem realizes_loadBits {S : Nat} (bits : DataBits ι Γ σ S) (input : ι → Bool)
    (v : σ) (tapes : ∀ k, List (Γ k)) (h : bits.Realizes input v tapes)
    (f : σ → σ) : (loadBits bits f).Realizes input (f v) tapes := by
  exact ⟨fun w => eval_table input f bits.state v h.1 w, h.2⟩

omit [DecidableEq K] [Fintype σ] [∀ stack, Fintype (Γ stack)] in
theorem realizes_muxResult {S : Nat} (input : ι → Bool) (condition : Expr ι)
    (yes no : ResultBits ι Γ Λ σ S) (decision : Bool) (hc : condition.eval input = decision)
    (yesCfg noCfg : TM2.Cfg Γ Λ σ)
    (hy : decision = true → yes.Realizes input yesCfg)
    (hn : decision = false → no.Realizes input noCfg) :
    (muxResult condition yes no).Realizes input (if decision then yesCfg else noCfg) := by
  cases decision with
  | false =>
    rcases hn rfl with ⟨⟨hv, hs⟩, hl⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro v; simpa only [muxResult, Expr.eval_mux, hc, Bool.false_eq_true, ite_false, ite_true] using hv v
    · intro k i a; simpa only [muxResult, Expr.eval_mux, hc, Bool.false_eq_true, ite_false, ite_true] using hs k i a
    · intro l; simpa only [muxResult, Expr.eval_mux, hc, Bool.false_eq_true, ite_false, ite_true] using hl l
  | true =>
    rcases hy rfl with ⟨⟨hv, hs⟩, hl⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro v; simpa only [muxResult, Expr.eval_mux, hc, Bool.false_eq_true, ite_false, ite_true] using hv v
    · intro k i a; simpa only [muxResult, Expr.eval_mux, hc, Bool.false_eq_true, ite_false, ite_true] using hs k i a
    · intro l; simpa only [muxResult, Expr.eval_mux, hc, Bool.false_eq_true, ite_false, ite_true] using hl l

noncomputable def compileAux {S : Nat} :
    TM2.Stmt Γ Λ σ → DataBits ι Γ σ S → ResultBits ι Γ Λ σ S
  | .push k f next, bits => compileAux next (pushBits bits k f)
  | .peek k f next, bits => compileAux next (peekBits bits k f)
  | .pop k f next, bits => compileAux next (popBits bits k f)
  | .load f next, bits => compileAux next (loadBits bits f)
  | .branch guard yes no, bits =>
      muxResult (table guard bits.state true) (compileAux yes bits) (compileAux no bits)
  | .goto label, bits =>
      { toDataBits := bits, label := table (fun v => some (label v)) bits.state }
  | .halt, bits =>
      { toDataBits := bits, label := fun l => .const (decide ((none : Option Λ) = l)) }

theorem compileAux_correct {S : Nat} (stmt : TM2.Stmt Γ Λ σ)
    (bits : DataBits ι Γ σ S) (input : ι → Bool) (v : σ) (tapes : ∀ k, List (Γ k))
    (safe : StatementSafe S stmt v tapes) (h : bits.Realizes input v tapes) :
    (compileAux stmt bits).Realizes input (TM2.stepAux stmt v tapes) := by
  induction stmt generalizing bits v tapes with
  | push k f next ih =>
    exact ih _ _ _ safe.2.2 (realizes_pushBits bits input v tapes h k f)
  | peek k f next ih =>
    exact ih _ _ _ safe.2 (realizes_peekBits bits input v tapes h k f (safe.1 k))
  | pop k f next ih =>
    exact ih _ _ _ safe.2 (realizes_popBits bits input v tapes h k f (safe.1 k))
  | load f next ih =>
    exact ih _ _ _ safe.2 (realizes_loadBits bits input v tapes h f)
  | branch guard yes no ihy ihn =>
    have hc : (table guard bits.state true).eval input = guard v := by
      rw [eval_table input guard bits.state v h.1]
      cases guard v <;> rfl
    have hy : guard v = true → (compileAux yes bits).Realizes input (TM2.stepAux yes v tapes) := by
      intro hg
      apply ihy bits v tapes _ h
      simpa [StatementSafe, hg] using safe.2
    have hn : guard v = false → (compileAux no bits).Realizes input (TM2.stepAux no v tapes) := by
      intro hg
      apply ihn bits v tapes _ h
      simpa [StatementSafe, hg] using safe.2
    have hm := realizes_muxResult input _ _ _ (guard v) hc _ _ hy hn
    cases hg : guard v <;> simpa [compileAux, TM2.stepAux, hg] using hm
  | goto label =>
    exact ⟨h, fun l => eval_table input _ bits.state v h.1 l⟩
  | halt => exact ⟨h, fun _ => rfl⟩

end Statements

section Encoding

variable {K : Type} {Γ : K → Type} {Λ σ : Type}
variable [DecidableEq K] [Fintype σ] [DecidableEq σ]
variable [∀ k, Fintype (Γ k)] [∀ k, DecidableEq (Γ k)] [DecidableEq Λ]

abbrev InputBit (Γ : K → Type) (σ : Type) (S : Nat) :=
  σ ⊕ (Σ k, Fin S × Option (Γ k))

abbrev ConfigBit (Γ : K → Type) (Λ σ : Type) (S : Nat) :=
  Option Λ ⊕ InputBit Γ σ S

def inputBits (S : Nat) : DataBits (InputBit Γ σ S) Γ σ S where
  state := fun v => .input (.inl v)
  cells := fun k i a => .input (.inr ⟨k, i, a⟩)

def inputEncoding (S : Nat) (v : σ) (tapes : ∀ k, List (Γ k)) : InputBit Γ σ S → Bool
  | .inl w => decide (v = w)
  | .inr ⟨k, i, a⟩ => decide (encode S (tapes k) i = a)

def configEncoding (S : Nat) (cfg : TM2.Cfg Γ Λ σ) : ConfigBit Γ Λ σ S → Bool
  | .inl label => decide (cfg.l = label)
  | .inr i => inputEncoding S cfg.var cfg.stk i

def resultExpr {ι : Type} {S : Nat} (bits : ResultBits ι Γ Λ σ S) :
    ConfigBit Γ Λ σ S → Expr ι
  | .inl label => bits.label label
  | .inr (.inl v) => bits.state v
  | .inr (.inr ⟨k, i, a⟩) => bits.cells k i a

omit [DecidableEq K] [Fintype σ] [∀ stack, Fintype (Γ stack)] in
theorem inputBits_realizes (S : Nat) (v : σ) (tapes : ∀ k, List (Γ k)) :
    (inputBits S).Realizes (inputEncoding S v tapes) v tapes := by
  exact ⟨fun _ => rfl, fun _ _ _ => rfl⟩

omit [DecidableEq K] [Fintype σ] [∀ stack, Fintype (Γ stack)] in
theorem resultExpr_eval {ι : Type} {S : Nat} (bits : ResultBits ι Γ Λ σ S)
    (input : ι → Bool) (cfg : TM2.Cfg Γ Λ σ) (h : bits.Realizes input cfg)
    (bit : ConfigBit Γ Λ σ S) :
    (resultExpr bits bit).eval input = configEncoding S cfg bit := by
  rcases bit with label | (v | ⟨k, i, a⟩)
  · exact h.2 label
  · exact h.1.1 v
  · exact h.1.2 k i a

noncomputable def transitionExpr (S : Nat) (stmt : TM2.Stmt Γ Λ σ) :
    ConfigBit Γ Λ σ S → Expr (InputBit Γ σ S) :=
  resultExpr (compileAux stmt (inputBits S))

theorem transitionExpr_eval (S : Nat) (stmt : TM2.Stmt Γ Λ σ)
    (v : σ) (tapes : ∀ k, List (Γ k)) (safe : StatementSafe S stmt v tapes)
    (bit : ConfigBit Γ Λ σ S) :
    (transitionExpr S stmt bit).eval (inputEncoding S v tapes) =
      configEncoding S (TM2.stepAux stmt v tapes) bit :=
  resultExpr_eval _ _ _ (compileAux_correct stmt _ _ v tapes safe
    (inputBits_realizes S v tapes)) bit

noncomputable def outputCircuit [Fintype K] (S : Nat) (stmt : TM2.Stmt Γ Λ σ)
    (bit : ConfigBit Γ Λ σ S) : Circuit :=
  (transitionExpr S stmt bit).circuit (Fintype.equivFin (InputBit Γ σ S))

theorem outputCircuit_eval [Fintype K] (S : Nat) (stmt : TM2.Stmt Γ Λ σ)
    (v : σ) (tapes : ∀ k, List (Γ k)) (safe : StatementSafe S stmt v tapes)
    (bit : ConfigBit Γ Λ σ S) :
    (outputCircuit S stmt bit).eval (fun i => inputEncoding S v tapes
      ((Fintype.equivFin (InputBit Γ σ S)).symm i)) =
      configEncoding S (TM2.stepAux stmt v tapes) bit := by
  have he := Expr.circuit_eval (Fintype.equivFin (InputBit Γ σ S))
    (transitionExpr S stmt bit)
    (fun (i : Fin (Fintype.card (InputBit Γ σ S))) => inputEncoding S v tapes
      ((Fintype.equivFin (InputBit Γ σ S)).symm i))
  apply he.trans
  simpa only [Equiv.symm_apply_apply] using transitionExpr_eval S stmt v tapes safe bit

end Encoding

variable {K : Type} {Γ : K → Type} {Λ σ ι : Type}
variable [DecidableEq K] [Fintype σ] [DecidableEq σ]
variable [∀ k, Fintype (Γ k)] [∀ k, DecidableEq (Γ k)] [DecidableEq Λ]

def DataBits.Bounded {S : Nat} (bits : DataBits ι Γ σ S) (C : Nat) : Prop :=
  (∀ v, (bits.state v).size ≤ C) ∧ ∀ k i a, (bits.cells k i a).size ≤ C

def ResultBits.Bounded {S : Nat} (bits : ResultBits ι Γ Λ σ S) (C : Nat) : Prop :=
  bits.toDataBits.Bounded C ∧ ∀ l, (bits.label l).size ≤ C

theorem size_readBits_le {A : Type} [DecidableEq A] {S : Nat}
    (bits : Fin S → Option A → Expr ι) (C : Nat) (hC : 1 ≤ C)
    (h : ∀ i a, (bits i a).size ≤ C) (n : Nat) (a : Option A) :
    (readBits bits n a).size ≤ C := by
  unfold readBits
  split
  · exact h _ _
  · exact hC

noncomputable def unaryCost (σ : Type) [Fintype σ] (C : Nat) : Nat :=
  Fintype.card σ * (C + 3) + 1

noncomputable def headCost (σ A : Type) [Fintype σ] [Fintype A] (C : Nat) : Nat :=
  (Fintype.card σ * Fintype.card (Option A)) * (2 * C + 4) + 1

noncomputable def statementCost : TM2.Stmt Γ Λ σ → Nat → Nat
  | .push _ _ next, C => statementCost next (max C (unaryCost σ C))
  | .peek k _ next, C => statementCost next (max C (headCost σ (Γ k) C))
  | .pop k _ next, C => statementCost next (max C (headCost σ (Γ k) C))
  | .load _ next, C => statementCost next (max C (unaryCost σ C))
  | .branch _ yes no, C =>
      2 * unaryCost σ C + statementCost yes C + statementCost no C + 4
  | .goto _, C => max C (unaryCost σ C)
  | .halt, C => max C 1

omit [DecidableEq σ] [∀ stack, Fintype (Γ stack)] in
theorem pushBits_bounded {S : Nat} (bits : DataBits ι Γ σ S) (C : Nat)
    (h : bits.Bounded C) (k : K) (f : σ → Γ k) :
    (pushBits bits k f).Bounded (max C (unaryCost σ C)) := by
  refine ⟨fun v => (h.1 v).trans (Nat.le_max_left _ _), ?_⟩
  intro j i a
  by_cases hj : j = k
  · subst j
    simp only [pushBits, Function.update_self]
    split
    · exact (size_table_le _ _ _ C h.1).trans (Nat.le_max_right _ _)
    · exact (h.2 _ _ _).trans (Nat.le_max_left _ _)
  · simpa only [pushBits, Function.update_of_ne hj] using
      (h.2 j i a).trans (Nat.le_max_left C (unaryCost σ C))

omit [DecidableEq K] in
theorem peekBits_bounded {S : Nat} (bits : DataBits ι Γ σ S) (C : Nat) (hC : 1 ≤ C)
    (h : bits.Bounded C) (k : K) (f : σ → Option (Γ k) → σ) :
    (peekBits bits k f).Bounded (max C (headCost σ (Γ k) C)) := by
  refine ⟨?_, fun j i a => (h.2 j i a).trans (Nat.le_max_left _ _)⟩
  intro v
  exact (size_table₂_le _ _ _ v C h.1
    (fun a => size_readBits_le _ C hC (h.2 k) 0 a)).trans (Nat.le_max_right _ _)

theorem popBits_bounded {S : Nat} (bits : DataBits ι Γ σ S) (C : Nat) (hC : 1 ≤ C)
    (h : bits.Bounded C) (k : K) (f : σ → Option (Γ k) → σ) :
    (popBits bits k f).Bounded (max C (headCost σ (Γ k) C)) := by
  refine ⟨(peekBits_bounded bits C hC h k f).1, ?_⟩
  intro j i a
  by_cases hj : j = k
  · subst j
    simpa only [popBits, Function.update_self] using
      (size_readBits_le _ C hC (h.2 k) (i.val + 1) a).trans
        (Nat.le_max_left C (headCost σ (Γ k) C))
  · simpa only [popBits, Function.update_of_ne hj] using
      (h.2 j i a).trans (Nat.le_max_left C (headCost σ (Γ k) C))

omit [DecidableEq K] [∀ stack, Fintype (Γ stack)] [∀ stack, DecidableEq (Γ stack)] in
theorem loadBits_bounded {S : Nat} (bits : DataBits ι Γ σ S) (C : Nat)
    (h : bits.Bounded C) (f : σ → σ) :
    (loadBits bits f).Bounded (max C (unaryCost σ C)) := by
  exact ⟨fun v => (size_table_le f bits.state v C h.1).trans (Nat.le_max_right _ _),
    fun k i a => (h.2 k i a).trans (Nat.le_max_left _ _)⟩

omit [DecidableEq K] [Fintype σ] [DecidableEq σ] [∀ stack, Fintype (Γ stack)]
  [∀ stack, DecidableEq (Γ stack)] [DecidableEq Λ] in
theorem muxResult_bounded {S : Nat} (condition : Expr ι) (yes no : ResultBits ι Γ Λ σ S)
    (G Y N : Nat) (hc : condition.size ≤ G) (hy : yes.Bounded Y) (hn : no.Bounded N) :
    (muxResult condition yes no).Bounded (2 * G + Y + N + 4) := by
  have hm (x y : Expr ι) (hx : x.size ≤ Y) (hy : y.size ≤ N) :
      (Expr.mux condition x y).size ≤ 2 * G + Y + N + 4 := by
    simp only [Expr.mux, Expr.size]
    omega
  exact ⟨⟨fun v => hm _ _ (hy.1.1 v) (hn.1.1 v),
    fun k i a => hm _ _ (hy.1.2 k i a) (hn.1.2 k i a)⟩,
    fun l => hm _ _ (hy.2 l) (hn.2 l)⟩

theorem compileAux_bounded {S : Nat} (stmt : TM2.Stmt Γ Λ σ)
    (bits : DataBits ι Γ σ S) (C : Nat) (hC : 1 ≤ C) (h : bits.Bounded C) :
    (compileAux stmt bits).Bounded (statementCost stmt C) := by
  induction stmt generalizing bits C with
  | push k f next ih =>
    exact ih _ _ (hC.trans (Nat.le_max_left _ _)) (pushBits_bounded bits C h k f)
  | peek k f next ih =>
    exact ih _ _ (hC.trans (Nat.le_max_left _ _)) (peekBits_bounded bits C hC h k f)
  | pop k f next ih =>
    exact ih _ _ (hC.trans (Nat.le_max_left _ _)) (popBits_bounded bits C hC h k f)
  | load f next ih =>
    exact ih _ _ (hC.trans (Nat.le_max_left _ _)) (loadBits_bounded bits C h f)
  | branch guard yes no ihy ihn =>
    exact muxResult_bounded _ _ _ _ _ _ (size_table_le guard bits.state true C h.1)
      (ihy bits C hC h) (ihn bits C hC h)
  | goto label =>
    exact ⟨⟨fun v => (h.1 v).trans (Nat.le_max_left _ _),
      fun k i a => (h.2 k i a).trans (Nat.le_max_left _ _)⟩,
      fun l => (size_table_le _ _ l C h.1).trans (Nat.le_max_right _ _)⟩
  | halt =>
    exact ⟨⟨fun v => (h.1 v).trans (Nat.le_max_left _ _),
      fun k i a => (h.2 k i a).trans (Nat.le_max_left _ _)⟩,
      fun _ => Nat.le_max_right _ _⟩

theorem transitionExpr_size_le (S : Nat) (stmt : TM2.Stmt Γ Λ σ)
    (bit : ConfigBit Γ Λ σ S) :
    (transitionExpr S stmt bit).size ≤ statementCost stmt 1 := by
  have h := compileAux_bounded stmt (inputBits S) 1 (by decide)
    ⟨fun _ => Nat.le_refl _, fun _ _ _ => Nat.le_refl _⟩
  rcases bit with label | (v | ⟨k, i, a⟩)
  · exact h.2 label
  · exact h.1.1 v
  · exact h.1.2 k i a

theorem outputCircuit_gates_le [Fintype K] (S : Nat) (stmt : TM2.Stmt Γ Λ σ)
    (bit : ConfigBit Γ Λ σ S) :
    (outputCircuit S stmt bit).gates.length ≤ statementCost stmt 1 := by
  simpa only [outputCircuit, Expr.circuit, Expr.gates_length] using
    transitionExpr_size_le S stmt bit

end BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

namespace BinPackingGames.Foundations.Complexity.CookLevin.ConfigIndex

open StatementCircuit

variable {K : Type} (Γ : K → Type) (Λ σ : Type)

abbrev SymbolBit := Σ k, Option (Γ k)

structure Indexing where
  labelCount : Nat
  stateCount : Nat
  symbolCount : Nat
  labels : Option Λ ≃ Fin labelCount
  states : σ ≃ Fin stateCount
  symbols : SymbolBit Γ ≃ Fin symbolCount

variable {Γ Λ σ}

def Indexing.width (indexing : Indexing Γ Λ σ) (S : Nat) : Nat :=
  indexing.labelCount + indexing.stateCount + S * indexing.symbolCount

def cellReorder (S : Nat) : (Σ k, Fin S × Option (Γ k)) ≃ (Fin S × SymbolBit Γ) where
  toFun cell := (cell.2.1, ⟨cell.1, cell.2.2⟩)
  invFun cell := ⟨cell.2.1, cell.1, cell.2.2⟩
  left_inv cell := by rcases cell with ⟨k, i, a⟩; rfl
  right_inv cell := by rcases cell with ⟨i, k, a⟩; rfl

def Indexing.configIndexEquiv (indexing : Indexing Γ Λ σ) (S : Nat) :
    ConfigBit Γ Λ σ S ≃ Fin (indexing.width S) :=
  (Equiv.sumCongr indexing.labels
    (Equiv.sumCongr indexing.states
      ((cellReorder S).trans
        ((Equiv.prodCongr (Equiv.refl (Fin S)) indexing.symbols).trans finProdFinEquiv)))).trans
    ((Equiv.sumAssoc (Fin indexing.labelCount) (Fin indexing.stateCount)
      (Fin (S * indexing.symbolCount))).symm.trans
      ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin (S * indexing.symbolCount)))).trans
        finSumFinEquiv))

@[simp] theorem Indexing.configIndex_label (indexing : Indexing Γ Λ σ)
    (S : Nat) (label : Option Λ) :
    (indexing.configIndexEquiv S (.inl label)).val = (indexing.labels label).val := by
  rfl

@[simp] theorem Indexing.configIndex_state (indexing : Indexing Γ Λ σ)
    (S : Nat) (state : σ) :
    (indexing.configIndexEquiv S (.inr (.inl state))).val =
      indexing.labelCount + (indexing.states state).val := by
  rfl

@[simp] theorem Indexing.configIndex_cell (indexing : Indexing Γ Λ σ)
    (S : Nat) (k : K) (i : Fin S) (symbol : Option (Γ k)) :
    (indexing.configIndexEquiv S (.inr (.inr ⟨k, i, symbol⟩))).val =
      indexing.labelCount + indexing.stateCount + i.val * indexing.symbolCount +
        (indexing.symbols ⟨k, symbol⟩).val := by
  change indexing.labelCount + indexing.stateCount +
    ((indexing.symbols ⟨k, symbol⟩).val + indexing.symbolCount * i.val) = _
  rw [Nat.mul_comm indexing.symbolCount i.val]
  omega

noncomputable def ofMachine (machine : Turing.FinTM2)
    [∀ k, Fintype (machine.Γ k)] : Indexing machine.Γ machine.Λ machine.σ := by
  letI := machine.kFin
  letI := machine.ΛFin
  letI := machine.σFin
  exact {
    labelCount := Fintype.card (Option machine.Λ)
    stateCount := Fintype.card machine.σ
    symbolCount := Fintype.card (SymbolBit machine.Γ)
    labels := Fintype.equivFin (Option machine.Λ)
    states := Fintype.equivFin machine.σ
    symbols := Fintype.equivFin (SymbolBit machine.Γ) }

end BinPackingGames.Foundations.Complexity.CookLevin.ConfigIndex

end OAI
end

-- SOURCE OAI.Computability.BinPacking.CookLevin.MachineCircuit (Stack lines 7-168)
section
namespace OAI

namespace BinPackingGames.Foundations.Complexity.CookLevin.MachineCircuit

open Turing StatementCircuit BoundedExecution
open scoped BigOperators

variable {K : Type} {Γ : K → Type} {Λ σ : Type}
variable [DecidableEq K] [Fintype Λ] [DecidableEq Λ]
variable [Fintype σ] [DecidableEq σ]
variable [∀ k, Fintype (Γ k)] [∀ k, DecidableEq (Γ k)]

private theorem bool_ext {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

def StepSafe (S : Nat) (program : Λ → TM2.Stmt Γ Λ σ) (cfg : TM2.Cfg Γ Λ σ) : Prop :=
  ∀ label, cfg.l = some label → StatementSafe S (program label) cfg.var cfg.stk

noncomputable def liveCase (S : Nat) (program : Λ → TM2.Stmt Γ Λ σ)
    (bit : ConfigBit Γ Λ σ S) (label : Λ) : Expr (ConfigBit Γ Λ σ S) :=
  .and (.input (.inl (some label)))
    ((transitionExpr S (program label) bit).rename Sum.inr)

noncomputable def stickyExpr (S : Nat) (program : Λ → TM2.Stmt Γ Λ σ)
    (bit : ConfigBit Γ Λ σ S) : Expr (ConfigBit Γ Λ σ S) :=
  .or (.and (.input (.inl none)) (.input bit))
    (Expr.disjoin (Finset.univ.toList.map (liveCase S program bit)))

omit [Fintype Λ] [DecidableEq Λ] [Fintype σ] [DecidableEq σ]
  [∀ stack, Fintype (Γ stack)] [∀ stack, DecidableEq (Γ stack)] in
theorem absorbing_live (program : Λ → TM2.Stmt Γ Λ σ) (cfg : TM2.Cfg Γ Λ σ)
    (label : Λ) (live : cfg.l = some label) :
    absorbingNext (TM2.step program) cfg = TM2.stepAux (program label) cfg.var cfg.stk := by
  cases cfg with
  | mk l v tapes =>
    change l = some label at live
    subst l
    rfl

omit [Fintype Λ] [DecidableEq Λ] [Fintype σ] [DecidableEq σ]
  [∀ stack, Fintype (Γ stack)] [∀ stack, DecidableEq (Γ stack)] in
theorem absorbing_halted (program : Λ → TM2.Stmt Γ Λ σ) (cfg : TM2.Cfg Γ Λ σ)
    (halted : cfg.l = none) : absorbingNext (TM2.step program) cfg = cfg := by
  apply absorbingNext_of_none
  cases cfg with
  | mk l v tapes =>
    change l = none at halted
    subst l
    rfl

omit [Fintype Λ] in
theorem liveCase_eval (S : Nat) (program : Λ → TM2.Stmt Γ Λ σ)
    (cfg : TM2.Cfg Γ Λ σ) (safe : StepSafe S program cfg)
    (bit : ConfigBit Γ Λ σ S) (label : Λ) :
    (liveCase S program bit label).eval (configEncoding S cfg) =
      (decide (cfg.l = some label) &&
        configEncoding S (absorbingNext (TM2.step program) cfg) bit) := by
  by_cases live : cfg.l = some label
  · simp only [liveCase, Expr.eval, Expr.eval_rename, configEncoding, live,
      decide_true, Bool.true_and]
    rw [transitionExpr_eval S (program label) cfg.var cfg.stk (safe label live),
      absorbing_live program cfg label live]
    rfl
  · simp [liveCase, Expr.eval, configEncoding, live]

theorem stickyExpr_eval (S : Nat) (program : Λ → TM2.Stmt Γ Λ σ)
    (cfg : TM2.Cfg Γ Λ σ) (safe : StepSafe S program cfg)
    (bit : ConfigBit Γ Λ σ S) :
    (stickyExpr S program bit).eval (configEncoding S cfg) =
      configEncoding S (absorbingNext (TM2.step program) cfg) bit := by
  have hactive :
      (Expr.disjoin (Finset.univ.toList.map (liveCase S program bit))).eval
        (configEncoding S cfg) = true ↔
      ∃ label, cfg.l = some label ∧
        configEncoding S (absorbingNext (TM2.step program) cfg) bit = true := by
    rw [Expr.eval_disjoin_true]
    simp only [List.mem_map]
    constructor
    · rintro ⟨e, ⟨label, _, rfl⟩, he⟩
      rw [liveCase_eval S program cfg safe] at he
      exact ⟨label, by simpa only [Bool.and_eq_true, decide_eq_true_eq] using he⟩
    · rintro ⟨label, hl, hb⟩
      refine ⟨liveCase S program bit label, ?_, ?_⟩
      · exact ⟨label, by simp, rfl⟩
      · rw [liveCase_eval S program cfg safe]
        simp [hl, hb]
  apply bool_ext
  simp only [stickyExpr, Expr.eval, Bool.or_eq_true, Bool.and_eq_true, hactive]
  cases hl : cfg.l with
  | none =>
    rw [absorbing_halted program cfg hl]
    simp [configEncoding, hl]
  | some label => simp [configEncoding, hl]

omit [DecidableEq K] [Fintype Λ] [Fintype σ] [∀ stack, Fintype (Γ stack)] in
theorem configEncoding_injective (S : Nat) (first second : TM2.Cfg Γ Λ σ)
    (hfirst : ∀ k, (first.stk k).length ≤ S)
    (hsecond : ∀ k, (second.stk k).length ≤ S)
    (same : configEncoding S first = configEncoding S second) : first = second := by
  have hl : first.l = second.l := by
    have h := congrFun same (.inl second.l)
    simpa only [configEncoding, decide_true, decide_eq_true_eq] using h
  have hv : first.var = second.var := by
    have h := congrFun same (.inr (.inl second.var))
    simpa only [configEncoding, inputEncoding, decide_true, decide_eq_true_eq] using h
  have ht : first.stk = second.stk := by
    funext k
    apply StackEncoding.encode_injective (hfirst k) (hsecond k)
    funext i
    have h := congrFun same (.inr (.inr ⟨k, i, StackEncoding.encode S (second.stk k) i⟩))
    simpa only [configEncoding, inputEncoding, decide_true, decide_eq_true_eq] using h
  cases first
  cases second
  simp only at hl hv ht
  cases hl
  cases hv
  cases ht
  rfl

noncomputable def programCost (program : Λ → TM2.Stmt Γ Λ σ) : Nat :=
  ∑ label, statementCost (program label) 1

omit [DecidableEq K] [DecidableEq Λ] [DecidableEq σ]
  [∀ stack, DecidableEq (Γ stack)] in
theorem statementCost_le_programCost (program : Λ → TM2.Stmt Γ Λ σ) (label : Λ) :
    statementCost (program label) 1 ≤ programCost program := by
  unfold programCost
  exact Finset.single_le_sum (f := fun i : Λ => statementCost (program i) 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ label)

noncomputable def expressionCost (program : Λ → TM2.Stmt Γ Λ σ) : Nat :=
  5 + Fintype.card Λ * (programCost program + 3)

omit [DecidableEq K] [DecidableEq Λ] [DecidableEq σ]
  [∀ stack, DecidableEq (Γ stack)] in
theorem one_le_expressionCost (program : Λ → TM2.Stmt Γ Λ σ) :
    1 ≤ expressionCost program := by
  unfold expressionCost
  omega

theorem stickyExpr_size_le (S : Nat) (program : Λ → TM2.Stmt Γ Λ σ)
    (bit : ConfigBit Γ Λ σ S) :
    (stickyExpr S program bit).size ≤ expressionCost program := by
  have hc : ∀ e ∈ Finset.univ.toList.map (liveCase S program bit),
      e.size ≤ programCost program + 2 := by
    intro e he
    rcases List.mem_map.mp he with ⟨label, _, rfl⟩
    have h := (transitionExpr_size_le S (program label) bit).trans
      (statementCost_le_programCost program label)
    simp only [liveCase, Expr.size, Expr.size_rename]
    omega
  have hd := Expr.size_disjoin_le
    (Finset.univ.toList.map (liveCase S program bit)) (programCost program + 2) hc
  simp only [List.length_map, Finset.length_toList, Finset.card_univ] at hd
  simp only [Nat.add_assoc] at hd
  rw [show (2 : Nat) + 1 = 3 by decide] at hd
  simp only [stickyExpr, Expr.size, expressionCost]
  omega

end BinPackingGames.Foundations.Complexity.CookLevin.MachineCircuit

end OAI
end

-- SOURCE OAI.Computability.BinPacking.CookLevin.OutputOrder (Stack lines 11-317)
section
namespace OAI

namespace BinPackingGames.Foundations.Complexity.CookLevin.TransitionTemplate

inductive Position where
  | current
  | zero
  | succ (p : Position)
  | pred (p : Position)
  deriving DecidableEq

def Position.eval (cursor : Nat) : Position → Nat
  | .current => cursor
  | .zero => 0
  | .succ p => p.eval cursor + 1
  | .pred p => p.eval cursor - 1

end BinPackingGames.Foundations.Complexity.CookLevin.TransitionTemplate

namespace BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch

open StatementCircuit

namespace Batch

variable {ι : Type*}

def cost (es : List (Expr ι)) : Nat := (es.map Expr.size).sum

def gates (wire : ι → Nat) (start : Nat) : List (Expr ι) → List Gate
  | [] => []
  | e :: es => e.gates wire start ++ gates wire (start + e.size) es

def roots (start : Nat) : List (Expr ι) → List Nat
  | [] => []
  | e :: es => e.root start :: roots (start + e.size) es

@[simp] theorem cost_nil : cost ([] : List (Expr ι)) = 0 := rfl

@[simp] theorem cost_cons (e : Expr ι) (es : List (Expr ι)) :
    cost (e :: es) = e.size + cost es := by simp [cost]

@[simp] theorem gates_length (wire : ι → Nat) (start : Nat) (es : List (Expr ι)) :
    (gates wire start es).length = cost es := by
  induction es generalizing start with
  | nil => rfl
  | cons e es ih => simp [gates, ih]

@[simp] theorem roots_length (start : Nat) (es : List (Expr ι)) :
    (roots start es).length = es.length := by
  induction es generalizing start <;> simp [roots, *]

theorem gates_ordered (wire : ι → Nat) (start : Nat) (es : List (Expr ι))
    (hw : ∀ i, wire i < start) : Ordered start (gates wire start es) := by
  induction es generalizing start with
  | nil => exact ordered_nil start
  | cons e es ih =>
    apply (e.gates_ordered wire start hw).append
    simpa only [Expr.gates_length] using
      ih (start + e.size) (fun i => lt_of_lt_of_le (hw i) (by omega))

theorem roots_bounds (start : Nat) (es : List (Expr ι)) (r : Nat)
    (hr : r ∈ roots start es) : start ≤ r ∧ r < start + cost es := by
  induction es generalizing start with
  | nil => simp [roots] at hr
  | cons e es ih =>
    simp only [roots, List.mem_cons] at hr
    rcases hr with rfl | hr
    · have hp := e.size_pos
      have hu := e.root_lt start
      simp only [cost_cons]
      constructor
      · unfold Expr.root; omega
      · omega
    · have ht := ih (start + e.size) hr
      simp only [cost_cons]
      omega

theorem eval_roots (wire : ι → Nat) (start : Nat) (es : List (Expr ι))
    (A : Nat → Bool) (hc : Consistent start (gates wire start es) A) :
    (roots start es).map A = es.map (fun e => e.eval (fun i => A (wire i))) := by
  induction es generalizing start with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨he, ht⟩ := (consistent_append start _ _ A).mp hc
    simp only [Expr.gates_length] at ht
    simp only [roots, List.map_cons, e.eval_of_consistent wire start A he,
      ih (start + e.size) ht]

def rootAt (start : Nat) (es : List (Expr ι)) (i : Fin es.length) : Nat :=
  (roots start es)[i.val]'(by simpa only [roots_length] using i.isLt)

theorem rootAt_lt (start : Nat) (es : List (Expr ι)) (i : Fin es.length) :
    rootAt start es i < start + cost es := by
  have hr : rootAt start es i ∈ roots start es :=
    List.mem_of_getElem (rfl :
      (roots start es)[i.val]'(by simpa only [roots_length] using i.isLt) = rootAt start es i)
  exact (roots_bounds start es _ hr).2

theorem eval_rootAt (wire : ι → Nat) (start : Nat) (es : List (Expr ι))
    (A : Nat → Bool) (hc : Consistent start (gates wire start es) A)
    (i : Fin es.length) :
    A (rootAt start es i) = es[i.val].eval (fun j => A (wire j)) := by
  have h := congrArg (fun xs : List Bool => xs[i.val]?) (eval_roots wire start es A hc)
  have hr : i.val < (roots start es).length := by simp
  simpa only [List.getElem?_map, List.getElem?_eq_getElem hr,
    List.getElem?_eq_getElem i.isLt, Option.map_some, Option.some.injEq, rootAt] using h

theorem cost_le (es : List (Expr ι)) (D : Nat)
    (h : ∀ e ∈ es, e.size ≤ D) : cost es ≤ es.length * D := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have he := h e (by simp)
    have ht := ih (fun f hf => h f (by simp [hf]))
    simp only [cost_cons, List.length_cons, Nat.succ_mul]
    omega

theorem cost_ofFn {n : Nat} (es : Fin n → Expr ι) :
    cost (List.ofFn es) = ∑ i, (es i).size := by
  simp [cost, List.map_ofFn, List.sum_ofFn]

theorem cost_ofFn_le {n : Nat} (es : Fin n → Expr ι) (D : Nat)
    (h : ∀ i, (es i).size ≤ D) : cost (List.ofFn es) ≤ n * D := by
  have hc := cost_le (List.ofFn es) D (by
    intro e he
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
    exact h i)
  simpa only [List.length_ofFn] using hc

end Batch

structure Fragment (inputs : Nat) where
  gates : List Gate
  ordered : Ordered inputs gates

namespace Fragment

variable {inputs : Nat}

def empty (inputs : Nat) : Fragment inputs := ⟨[], ordered_nil inputs⟩

def evalWires (f : Fragment inputs) (input : Fin inputs → Bool) : Nat → Bool :=
  run inputs f.gates (inputEnv input)

theorem evalWires_input (f : Fragment inputs) (input : Fin inputs → Bool)
    (j : Fin inputs) : f.evalWires input j.val = input j := by
  rw [evalWires, run_eq_of_lt _ _ _ _ j.isLt]
  simp [inputEnv, j.isLt]

theorem evalWires_consistent (f : Fragment inputs) (input : Fin inputs → Bool) :
    Consistent inputs f.gates (f.evalWires input) :=
  run_consistent inputs f.gates (inputEnv input) f.ordered

def append (f : Fragment inputs) (gs : List Gate)
    (hg : Ordered (inputs + f.gates.length) gs) : Fragment inputs :=
  ⟨f.gates ++ gs, f.ordered.append hg⟩

theorem evalWires_append (f : Fragment inputs) (gs : List Gate)
    (hg : Ordered (inputs + f.gates.length) gs) (input : Fin inputs → Bool) :
    (f.append gs hg).evalWires input =
      run (inputs + f.gates.length) gs (f.evalWires input) :=
  run_append inputs f.gates gs (inputEnv input)

theorem evalWires_append_old (f : Fragment inputs) (gs : List Gate)
    (hg : Ordered (inputs + f.gates.length) gs) (input : Fin inputs → Bool)
    (j : Nat) (hj : j < inputs + f.gates.length) :
    (f.append gs hg).evalWires input j = f.evalWires input j := by
  rw [evalWires_append]
  exact run_eq_of_lt _ _ _ j hj

def toCircuit (f : Fragment inputs) (output : Fin (inputs + f.gates.length)) : Circuit :=
  ⟨inputs, f.gates, f.ordered, output⟩

@[simp] theorem toCircuit_eval (f : Fragment inputs)
    (output : Fin (inputs + f.gates.length)) (input : Fin inputs → Bool) :
    (f.toCircuit output).eval input = f.evalWires input output.val := rfl

end Fragment

structure Frame (inputs width : Nat) where
  fragment : Fragment inputs
  wires : Fin width → Fin (inputs + fragment.gates.length)

namespace Frame

variable {inputs width oldWidth newWidth : Nat}

def eval (f : Frame inputs width) (input : Fin inputs → Bool) : Fin width → Bool :=
  fun i => f.fragment.evalWires input (f.wires i).val

def initial (wire : Fin width → Fin inputs) : Frame inputs width where
  fragment := Fragment.empty inputs
  wires := wire

@[simp] theorem initial_eval (wire : Fin width → Fin inputs) (input : Fin inputs → Bool)
    (i : Fin width) : (initial wire).eval input i = input (wire i) :=
  (Fragment.empty inputs).evalWires_input input (wire i)

def step (f : Frame inputs oldWidth) (es : Fin newWidth → Expr (Fin oldWidth)) :
    Frame inputs newWidth where
  fragment := f.fragment.append
    (Batch.gates (fun i => (f.wires i).val) (inputs + f.fragment.gates.length) (List.ofFn es))
    (Batch.gates_ordered _ _ _ (fun i => (f.wires i).isLt))
  wires := fun i => ⟨Batch.rootAt (inputs + f.fragment.gates.length) (List.ofFn es)
      ⟨i.val, by simpa only [List.length_ofFn] using i.isLt⟩, by
    have h := Batch.rootAt_lt (inputs + f.fragment.gates.length) (List.ofFn es)
      ⟨i.val, by simpa only [List.length_ofFn] using i.isLt⟩
    simpa only [Fragment.append, List.length_append, Batch.gates_length, Nat.add_assoc] using h⟩

@[simp] theorem step_gate_count (f : Frame inputs oldWidth)
    (es : Fin newWidth → Expr (Fin oldWidth)) :
    (f.step es).fragment.gates.length =
      f.fragment.gates.length + Batch.cost (List.ofFn es) := by
  simp only [step, Fragment.append, List.length_append, Batch.gates_length]

theorem step_gate_count_sum (f : Frame inputs oldWidth)
    (es : Fin newWidth → Expr (Fin oldWidth)) :
    (f.step es).fragment.gates.length = f.fragment.gates.length + ∑ i, (es i).size := by
  rw [step_gate_count, Batch.cost_ofFn]

theorem step_gate_count_le (f : Frame inputs oldWidth)
    (es : Fin newWidth → Expr (Fin oldWidth)) (D : Nat) (h : ∀ i, (es i).size ≤ D) :
    (f.step es).fragment.gates.length ≤ f.fragment.gates.length + newWidth * D := by
  rw [step_gate_count]
  exact Nat.add_le_add_left (Batch.cost_ofFn_le es D h) _

theorem step_eval (f : Frame inputs oldWidth) (es : Fin newWidth → Expr (Fin oldWidth))
    (input : Fin inputs → Bool) (i : Fin newWidth) :
    (f.step es).eval input i = (es i).eval (f.eval input) := by
  let start := inputs + f.fragment.gates.length
  let wire := fun j : Fin oldWidth => (f.wires j).val
  let gs := Batch.gates wire start (List.ofFn es)
  have hc : Consistent start gs ((f.step es).fragment.evalWires input) :=
    ((consistent_append inputs f.fragment.gates gs _).mp
      ((f.step es).fragment.evalWires_consistent input)).2
  have he := Batch.eval_rootAt wire start (List.ofFn es)
    ((f.step es).fragment.evalWires input) hc
    ⟨i.val, by simpa only [List.length_ofFn] using i.isLt⟩
  change (f.step es).eval input i = _ at he
  rw [he]
  simp only [List.getElem_ofFn]
  apply Expr.eval_congr
  intro j
  exact f.fragment.evalWires_append_old gs
    (Batch.gates_ordered wire start _ (fun j => (f.wires j).isLt))
    input (f.wires j).val (f.wires j).isLt

theorem step_eval_fun (f : Frame inputs oldWidth) (es : Fin newWidth → Expr (Fin oldWidth))
    (input : Fin inputs → Bool) :
    (f.step es).eval input = fun i => (es i).eval (f.eval input) := by
  funext i
  exact step_eval f es input i

def network (es : Fin width → Expr (Fin width)) (state : Fin width → Bool) :
    Fin width → Bool := fun i => (es i).eval state

def «repeat» (f : Frame inputs width) (es : Fin width → Expr (Fin width)) :
    Nat → Frame inputs width
  | 0 => f
  | t + 1 => («repeat» f es t).step es

theorem repeat_eval (f : Frame inputs width) (es : Fin width → Expr (Fin width))
    (input : Fin inputs → Bool) (T : Nat) :
    (f.repeat es T).eval input = (network es)^[T] (f.eval input) := by
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [«repeat», step_eval_fun, Function.iterate_succ_apply', ← ih]
    rfl

theorem repeat_gate_count (f : Frame inputs width) (es : Fin width → Expr (Fin width))
    (T : Nat) :
    (f.repeat es T).fragment.gates.length =
      f.fragment.gates.length + T * Batch.cost (List.ofFn es) := by
  induction T with
  | zero => simp [«repeat»]
  | succ T ih =>
    rw [«repeat», step_gate_count, ih, Nat.succ_mul]
    omega

theorem repeat_gate_count_sum (f : Frame inputs width) (es : Fin width → Expr (Fin width))
    (T : Nat) :
    (f.repeat es T).fragment.gates.length = f.fragment.gates.length + T * ∑ i, (es i).size := by
  rw [repeat_gate_count, Batch.cost_ofFn]

theorem repeat_gate_count_le (f : Frame inputs width) (es : Fin width → Expr (Fin width))
    (T D : Nat) (h : ∀ i, (es i).size ≤ D) :
    (f.repeat es T).fragment.gates.length ≤ f.fragment.gates.length + T * (width * D) := by
  rw [repeat_gate_count]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left T (Batch.cost_ofFn_le es D h)) _

def toCircuit (f : Frame inputs width) (output : Fin width) : Circuit :=
  f.fragment.toCircuit (f.wires output)

@[simp] theorem toCircuit_eval (f : Frame inputs width) (output : Fin width)
    (input : Fin inputs → Bool) : (f.toCircuit output).eval input = f.eval input output := rfl

theorem repeat_toCircuit_eval (f : Frame inputs width) (es : Fin width → Expr (Fin width))
    (T : Nat) (output : Fin width) (input : Fin inputs → Bool) :
    ((f.repeat es T).toCircuit output).eval input =
      ((network es)^[T] (f.eval input)) output := by
  rw [toCircuit_eval, repeat_eval]

end Frame

end BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch
end OAI
end
