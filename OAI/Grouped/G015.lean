module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Compact.P032
public import OAI.Grouped.G010
public import OAI.Compact.P025
public import OAI.Compact.P029
public import OAI.Grouped.G005
public import OAI.Fused.B0159x0
public import OAI.Compact.P017
public import OAI.Compact.P031
public import OAI.Grouped.G006
public import OAI.Grouped.G009
public import OAI.Compact.P024
public import OAI.Fused.B0022
public import OAI.Grouped.G002
public import Mathlib.Data.List.Forall2
public import OAI.Compact.P004

@[expose] public section

-- CLEAN MODULE OAI.Fused.B0209x2
section


-- SOURCE OAI.Computability.BorderVNP.TeamLocalClockStartup
section
/-!
# Entering the clocked processor from its physical successor link

The receiver decodes into the ISA and clock registers, reconstructs its finite
instruction label and initializes its remaining global budget. A prior accepted
halt checks its elapsed time before propagating. Processor zero enters at its
public instruction label
with the canonical time-zero architecture.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLocalClock.Startup

open VPVNP RAMTape BurstRAM TeamTapeHandoff RAMTape.PublicExprMachine
open TeamLocalClockPC (Outcome)

variable {p r k w : ℕ}

/-- Fixed entry labels for processor zero, the incident decoder, PC lookup and clock guard. -/
inductive State (p r : ℕ) where
  | first (pc : Fin p) | decode (q : (Codec.decode r).State)
  | lookup (q : TeamLocalClockPC.State p) | clock (pc : Fin p) (q : StartupState)
  | haltClock (q : SuccessorCap.State) | done (result : Outcome p)
  deriving Fintype

def afterDecode : Option (Codec.decode r).State → State p r
  | some q => .decode q
  | none => .lookup .status

def afterLookup : TeamLocalClockPC.State p → State p r
  | .done (.live pc) => .clock pc (.scan (.left true))
  | .done .accepted => .haltClock (.left true)
  | .done .reject => .done .reject
  | q => .lookup q

def afterClock (pc : Fin p) : StartupState → State p r
  | .done ok => .done (if ok then .live pc else .reject)
  | q => .clock pc q

abbrev pcPorts : TeamLocalClockPC.Port → Port r k :=
  codecPorts ∘ TeamLocalClockPC.framePorts

abbrev meterPorts : ISA.Port 6 0 → Port r k := Port.clock ∘ TeamLocalClock.Port.meter

def haltPorts : TapeWord.ScanPort → Port r k
  | .left => meterPorts (.reg 2)
  | .right => meterPorts (.reg 1)
  | .tmp => meterPorts (.work 0)
  | .out => meterPorts (.work 1)

private theorem haltPorts_injective : Function.Injective (@haltPorts r k) := by
  intro x y h
  cases x <;> cases y <;> simp_all [haltPorts, meterPorts]

def afterHaltClock : SuccessorCap.State → State p r
  | .done ok => .done (if ok then .accepted else .reject)
  | q => .haltClock q

/-- The fixed control for starting a processor. Runtime width, clock budgets and the incoming
PC do not enter its instruction table. The outgoing terminal is available to a caller. -/
def code (p r k : ℕ) : StackCode (Port r k) (State p r)
  | .first pc => .goto (.done (.live pc))
  | .decode q => ((Codec.decode r).body.code q).rename codecPorts afterDecode
  | .lookup q => (TeamLocalClockPC.code p q).rename pcPorts afterLookup
  | .clock pc q => (startupCode q).rename meterPorts (afterClock pc)
  | .haltClock q => (SuccessorCap.code q).rename haltPorts afterHaltClock
  | .done .reject => .halt false
  | .done _ => .halt true

/-- Start of the noninitial processor's incident-message decoder. -/
def entry (p r : ℕ) : State p r := .decode (Codec.decode r).body.entry

private theorem decode_run (pub : Fin k → Word w) (f : Frame w r) (H limit max : Word w)
    (suffix : List Bool) :
    StackRuns (code p r k) ((r + 2) * (6 * w + 2) + 3) (entry p r)
      (input pub H limit max (f.bits ++ suffix)) (.lookup .status)
      (decoded pub f H limit max suffix) := by
  let start := input (r := r) pub H limit max (f.bits ++ suffix)
  have h := (Codec.decode_runs f suffix).lift (target := code p r k) codecPorts
    codecPorts_injective afterDecode start (fun q hh => by cases q <;> first | rfl | contradiction)
  have eq := installStacks_eq codecPorts_injective start (Codec.incoming r w (f.bits ++ suffix))
    (fun u => installStacks_at codecPorts_injective _ _ u)
  rw [eq, decoded_install] at h
  exact h

private theorem pcRows (q : TeamLocalClockPC.State p)
    (hq : (TeamLocalClockPC.code p q).returns = false) :
    code p r k (afterLookup q) = (TeamLocalClockPC.code p q).rename pcPorts afterLookup := by
  cases q with
  | done o => cases o <;> contradiction
  | _ => rfl

private theorem lookup_run (pub : Fin k → Word w) (pcWord elapsed : Word w)
    (regs : Fin r → Word w) (H limit max : Word w) (suffix : List Bool) :
    let f := Frame.live pcWord regs elapsed
    let s := decoded pub f H limit max suffix
    StackRuns (code p r k) (4 * w + 4) (.lookup .status) s
      (afterLookup (.done (TeamLocalClockPC.lookup p pcWord.val))) s := by
  intro f s
  let ports : TeamLocalClockPC.Port → Port r k := pcPorts
  have inj : Function.Injective ports :=
    codecPorts_injective.comp TeamLocalClockPC.framePorts_injective
  have ht (i) : s (ports i) = Codec.bank f suffix (TeamLocalClockPC.framePorts i) :=
    decoded_codec pub f H limit max suffix _
  have hs := TeamLocalClockPC.live_run p (s ∘ ports) [] (ht .tag) (ht .tmp)
  have lifted := hs.lift ports inj afterLookup s pcRows
  rw [installStacks_eq inj s (s ∘ ports) (fun _ => rfl)] at lifted
  have hp : (s ∘ ports) .pc = wordBits pcWord := (ht .pc).trans rfl
  rw [hp, length_wordBits, TapeWord.value_wordBits] at lifted
  exact lifted

private theorem clock_run (pub : Fin k → Word w) (f : Frame w r) (pc : Fin p)
    (H limit max : Word w) (suffix : List Bool) :
    ∃ t ≤ 8 * w + 2 + 150 * (w + 1) ^ 2,
      StackRuns (code p r k) t (.clock pc (.scan (.left true))) (decoded pub f H limit max suffix)
        (.done (if f.elapsed ≤ limit then .live pc else .reject))
        (decoded pub f H (if f.elapsed ≤ limit then packed w (limit.val - f.elapsed.val)
          else limit) max suffix) := by
  obtain ⟨t, ht, hr⟩ := startup_run H limit f.elapsed 0 (0 : Word w) []
  let s := decoded pub f H limit max suffix
  have inj : Function.Injective (@meterPorts r k) :=
    fun _ _ he => TeamLocalClock.Port.meter.inj (Port.clock.inj he)
  have lifted := hr.lift (target := code p r k) meterPorts inj (afterClock pc) s
    (fun q h => by cases q <;> first | rfl | contradiction)
  have he := installStacks_eq inj s
    (ISA.bank Fin.elim0 0 (startupRegisters H limit f.elapsed 0) []) (fun _ => rfl)
  rw [he] at lifted
  refine ⟨t, ht, ?_⟩
  by_cases h : f.elapsed ≤ limit <;>
    simpa only [s, h, decide_true, decide_false, afterClock, startupRegisters, Bool.false_eq_true,
      ite_false, ite_true, meter_install] using lifted

/-- The actual checked predecessor's words initialize both register banks. A valid program label
is recovered exactly, and clock overruns reject before the first opcode. -/
theorem live_run (pub : Fin k → Word w) (pc : Fin p) (fits : p ≤ 2 ^ w)
    (regs : Fin r → Word w) (H limit elapsed max : Word w) (suffix : List Bool) :
    let f := Frame.live (packed w pc.val) regs elapsed
    ∃ t ≤ (r + 2) * (6 * w + 2) + 3 + (4 * w + 4) + (8 * w + 2 + 150 * (w + 1) ^ 2),
      StackRuns (code p r k) t (entry p r) (input pub H limit max (f.bits ++ suffix))
        (.done (if elapsed ≤ limit then .live pc else .reject))
        (decoded pub f H (if elapsed ≤ limit then packed w (limit.val - elapsed.val)
          else limit) max suffix) := by
  intro f
  have first := decode_run (p := p) pub f H limit max suffix
  have second := lookup_run (p := p) pub (packed w pc.val) elapsed regs H limit max suffix
  dsimp only at second
  rw [TeamLocalClockPC.lookup_packed pc fits] at second
  obtain ⟨t, ht, last⟩ := clock_run pub f pc H limit max suffix
  exact ⟨_, by omega, (first.trans second).trans last⟩

/-- A live wire PC outside the finite instruction table rejects without changing the incoming
fields, even if the word encoding itself is otherwise well formed. -/
theorem invalidPC_run (pub : Fin k → Word w) (pcWord elapsed : Word w) (regs : Fin r → Word w)
    (H limit max : Word w) (suffix : List Bool) (invalid : p ≤ pcWord.val) :
    let f := Frame.live pcWord regs elapsed
    StackRuns (code p r k) ((r + 2) * (6 * w + 2) + 3 + (4 * w + 4)) (entry p r)
      (input pub H limit max (f.bits ++ suffix)) (.done .reject)
      (decoded pub f H limit max suffix) := by
  intro f
  have second := lookup_run (p := p) pub pcWord elapsed regs H limit max suffix
  dsimp only at second
  rw [(TeamLocalClockPC.lookup_reject_iff ..).mpr invalid] at second
  exact (decode_run pub f H limit max suffix).trans second

/-- A canonical accepted frame propagates exactly when its elapsed tick fits the
public cap. This comparison restores all operands and leaves the suffix intact. -/
theorem halted_run (p : ℕ) (pub : Fin k → Word w) (H limit elapsed max : Word w)
    (suffix : List Bool) :
    let f : Frame w r := .accepted elapsed
    StackRuns (code p r k) ((r + 2) * (6 * w + 2) + 3 + 2 + (8 * w + 2)) (entry p r)
      (input pub H limit max (f.bits ++ suffix))
      (.done (if elapsed ≤ limit then .accepted else .reject))
      (decoded pub f H limit max suffix) := by
  intro f
  let s := decoded pub f H limit max suffix
  have h := TeamLocalClockPC.halted_run p (s ∘ pcPorts) []
    (decoded_codec pub f H limit max suffix .tag)
  have inj : Function.Injective (@pcPorts r k) :=
    codecPorts_injective.comp TeamLocalClockPC.framePorts_injective
  have last := h.lift pcPorts inj afterLookup s pcRows
  rw [installStacks_eq inj s (s ∘ pcPorts) (fun _ => rfl)] at last
  have guard := SuccessorCap.run_lift haltPorts haltPorts_injective
    (target := code p r k) afterHaltClock
    (by intro q hq; cases q <;> first | rfl | contradiction) s
    (show (wordBits elapsed).length = (wordBits limit).length by simp) rfl rfl
  change StackRuns _ (8 * (wordBits elapsed).length + 2) _ _
    (afterHaltClock (.done (decide (TapeWord.value (wordBits elapsed) ≤
      TapeWord.value (wordBits limit))))) _ at guard
  simp only [length_wordBits, TapeWord.value_wordBits, afterHaltClock, decide_eq_true_eq] at guard
  exact ((decode_run pub f H limit max suffix).trans last).trans guard

/-- Processor zero starts at the public label with the canonical initial register frame, zero
elapsed ticks and full global budget. It has no predecessor wire to read. -/
theorem first_run (pub : Fin k → Word w) (pc : Fin p) (regs : Fin r → Word w)
    (H limit max : Word w) (suffix : List Bool) :
    let f := initial (packed w pc.val) regs
    let s := decoded pub f H limit max suffix
    StackRuns (code p r k) 1 (.first pc) s (.done (.live pc)) s :=
  .cons (.goto rfl) (.nil ..)

end TeamLocalClock.Startup

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamLocalClockStartupExact
section
/-!
# Exact physical startup on a verified shared message

The accepting sender fixes the raw bits even if an arbitrary witness supplies
its execution time and final bank. The receiving program then has a unique
terminal outcome, bank and instruction count. This covers bad PC values, clock
overruns, accepting halts and live continuations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLocalClock.Startup

open VPVNP RAMTape BurstRAM TeamTapeHandoff RAMTape.PublicExprMachine
open TeamLocalClockPC (Outcome)

variable {p r k w : ℕ}

/-- Terminal dispatch outcome for the local predecessor's actual frame. -/
def result (p : ℕ) (f : Frame w r) (limit : Word w) : Outcome p :=
  if f.elapsed ≤ limit then
    match f with
    | .live pc _ _ => TeamLocalClockPC.lookup p pc.val
    | .accepted _ => .accepted
  else .reject

/-- Only a valid, continuing instruction table entry consumes the startup subtraction. -/
def remaining (p : ℕ) (f : Frame w r) (limit : Word w) : Word w :=
  match f with
  | .live pc _ t => if pc.val < p ∧ t ≤ limit then packed w (limit.val - t.val) else limit
  | .accepted _ => limit

/-- One width-quadratic clock for all startup branches of a fixed register count. -/
def budget (r w : ℕ) : ℕ := (8 * r + 200) * (w + 1) ^ 2

private theorem budget_bound (r w : ℕ) :
    (r + 2) * (6 * w + 2) + 3 + (4 * w + 4) + (8 * w + 2 + 150 * (w + 1) ^ 2) ≤
      budget r w := by
  unfold budget
  nlinarith [Nat.zero_le (r * w), Nat.zero_le (r * w ^ 2), Nat.zero_le (w ^ 2)]

/-- Every canonical candidate has a concrete terminal run at the asserted bank.
The shared bound covers all live and propagated-halt cases. -/
theorem run (p : ℕ) (fits : p ≤ 2 ^ w) (pub : Fin k → Word w) (f : Frame w r)
    (H limit max : Word w) (suffix : List Bool) :
    ∃ t ≤ budget r w, StackRuns (code p r k) t (entry p r)
      (input pub H limit max (f.bits ++ suffix))
      (.done (result p f limit)) (decoded pub f H (remaining p f limit) max suffix) := by
  have cap := budget_bound r w
  cases f with
  | accepted t =>
    exact ⟨_, by omega, halted_run p pub H limit t max suffix⟩
  | live z regs t =>
    by_cases valid : z.val < p
    · let pc : Fin p := ⟨z.val, valid⟩
      have hz : packed w pc.val = z := Fin.ext (packed_val z.isLt)
      have lookup := TeamLocalClockPC.lookup_packed pc fits
      rw [hz] at lookup
      obtain ⟨time, htime, hr⟩ := live_run pub pc fits regs H limit t max suffix
      rw [hz] at hr
      refine ⟨time, htime.trans cap, ?_⟩
      simpa only [result, remaining, Frame.elapsed, valid, true_and, lookup] using hr
    · have bad := Nat.not_lt.mp valid
      have hr := invalidPC_run pub z t regs H limit max suffix bad
      refine ⟨(r + 2) * (6 * w + 2) + 3 + (4 * w + 4), by omega, ?_⟩
      simpa only [result, remaining, valid, false_and, ite_false, Frame.elapsed,
        (TeamLocalClockPC.lookup_reject_iff ..).mpr bad, ite_self] using hr

private theorem step_continues {K Q : Type*} [DecidableEq K] {c : StackCode K Q}
    {q q' : Q} {s s' : Stacks K} (h : StackStep c q s q' s') : (c q).returns = false := by
  cases h <;> simp_all

private theorem step_unique {K Q : Type*} [DecidableEq K] {c : StackCode K Q}
    {q a b : Q} {s x y : Stacks K} (left : StackStep c q s a x) (right : StackStep c q s b y) :
    a = b ∧ x = y := by
  cases left <;> cases right <;> simp_all

private theorem terminal_unique {K Q : Type*} [DecidableEq K] {c : StackCode K Q}
    {q a b : Q} {s x y : Stacks K} {m n : ℕ}
    (first : StackRuns c m q s a x) (hf : (c a).returns = true)
    (second : StackRuns c n q s b y) (hs : (c b).returns = true) : m = n ∧ a = b ∧ x = y := by
  induction first generalizing n b y with
  | nil =>
    cases second with
    | nil => exact ⟨rfl, rfl, rfl⟩
    | cons h _ => exact Bool.noConfusion (hf.symm.trans (step_continues h))
  | cons l _ ih =>
    cases second with
    | nil => exact Bool.noConfusion (hs.symm.trans (step_continues l))
    | cons r rest =>
      obtain ⟨rfl, rfl⟩ := step_unique l r
      obtain ⟨rfl, rfl, rfl⟩ := ih hf rest hs
      exact ⟨rfl, rfl, rfl⟩

/-- The physical candidate admits one typed interpretation and one timed startup result.
The full output bank includes all word fields and the untouched incident suffix. -/
def ExactReception (p : ℕ) (pub : Fin k → Word w) (f : Frame w r)
    (H limit max : Word w) (raw suffix : List Bool) : Prop :=
    (∀ g : Frame w r, g.bits = raw ↔ g = f) ∧
      ∃ t ≤ budget r w, StackRuns (code p r k) t (entry p r) (input pub H limit max (raw ++ suffix))
          (.done (result p f limit)) (decoded pub f H (remaining p f limit) max suffix) ∧
        ∀ (t' : ℕ) (o : Outcome p) (s' : Stacks (Port r k)),
          StackRuns (code p r k) t' (entry p r) (input pub H limit max (raw ++ suffix))
            (.done o) s' →
          t' = t ∧ o = result p f limit ∧
            s' = decoded pub f H (remaining p f limit) max suffix

private theorem exact_of_bits (p : ℕ) (fits : p ≤ 2 ^ w) (pub : Fin k → Word w)
    (f : Frame w r) (H limit max : Word w) (raw suffix : List Bool) (bits : f.bits = raw) :
    ExactReception p pub f H limit max raw suffix := by
  subst raw
  refine ⟨fun g => Frame.bits_injective.eq_iff, ?_⟩
  obtain ⟨t, ht, hr⟩ := run p fits pub f H limit max suffix
  refine ⟨t, ht, hr, ?_⟩
  intro t' o s' other
  have done (v : Outcome p) : (code p r k (.done v)).returns = true := by cases v <;> rfl
  obtain ⟨ht', hv, hs⟩ := terminal_unique other (done _) hr (done _)
  exact ⟨ht', State.done.inj hv, hs⟩

/-- For any accepting sender witness and any receiver witness starting on the same raw
link, all terminal fields, dispatch outcome and elapsed physical runtime agree. -/
theorem verified_receiver_exact (p : ℕ) (fits : p ≤ 2 ^ w) (pub : Fin k → Word w)
    (f : Frame w r) (H limit max : Word w) (raw suffix : List Bool) {tSend : ℕ}
    {sSend : Stacks (Link.Port r)} (sender : StackRuns (Link.sender r) tSend (Link.entry r)
      (Link.senderBank f raw) (.inr (.done true)) sSend) :
    ExactReception p pub f H limit max raw suffix :=
  exact_of_bits p fits pub f H limit max raw suffix
    ((Link.sender_accept_iff f raw).mp ⟨tSend, sSend, sender⟩)

/-- An accepting execution of the actual clocked finisher fixes the next processor's startup.
The outgoing register bank supplies its PC and elapsed tick. An over-limit halt consequently
has the unique rejecting receiver result even when its outgoing bits are canonical. -/
theorem verified_finish_receiver_exact (mode : Finish.Mode p) (fits : p ≤ 2 ^ w)
    (senderPub pub : Fin k → Word w) (s : PrivateRAM.LogConfig w p r)
    (left global elapsed max H limit : Word w) (stamp raw suffix : List Bool) {tSend : ℕ}
    {sSend : Stacks (Finish.Port r k)}
    (sender : StackRuns Finish.rows tSend (.enter mode false)
      (Finish.bank (banks senderPub s (chargeRegisters left global elapsed 0) max stamp) [] raw)
      (.done true) sSend) :
    ExactReception p pub (Finish.frame mode s.reg elapsed) H limit max raw suffix :=
  exact_of_bits p fits pub _ H limit max raw suffix
    ((Finish.successor_accept_iff mode senderPub s left global elapsed max stamp raw).mp
      ⟨tSend, sSend, sender⟩)

/-- Processor zero has the same uniform clock bound and only its canonical time-zero exit. -/
theorem first_exact (pub : Fin k → Word w) (pc : Fin p) (regs : Fin r → Word w)
    (H limit max : Word w) (suffix : List Bool) :
    let f := initial (packed w pc.val) regs
    let s := decoded pub f H limit max suffix
    1 ≤ budget r w ∧ StackRuns (code p r k) 1 (.first pc) s (.done (.live pc)) s ∧
      ∀ t o s', StackRuns (code p r k) t (.first pc) s (.done o) s' →
        t = 1 ∧ o = .live pc ∧ s' = s := by
  intro f s
  have h := first_run pub pc regs H limit max suffix
  refine ⟨by have := budget_bound r w; omega, h, ?_⟩
  intro t o s' other
  have hd : (code p r k (.done o)).returns = true := by cases o <;> rfl
  obtain ⟨ht, ho, hs⟩ := terminal_unique other hd h rfl
  exact ⟨ht, State.done.inj ho, hs⟩

end TeamLocalClock.Startup

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamBurstProbeControl
section
/-! # Fixed control for the consecutive shared-memory reads of a private call

Each consumed length mark leads through one genuine width-bit guess and one timed pair
emission. The final empty pop restores the private input to forward byte order. The rows
are parameterized by physical port and control-label embeddings so the private call and
its signed continuation can be linked without introducing another nondeterministic step.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstProbe

open VPVNP RAMTape BurstRAM
open TeamBurstProbeStep (Port Ready next pair word)

/-- Emit the accumulated words in chronological order on the private input stack. -/
def finish : FiniteRoutine Port := EvaluatorRadixDivision.reverseOnto .privateReverse .privateInput

/-- Fixed states of the variable-length probe loop. -/
inductive LoopState
  | test
  | guess (q : TeamGuessWord.State)
  | emit (q : TeamBurstProbeStep.program.State)
  | finish (q : finish.State)
  deriving Fintype

noncomputable instance : DecidableEq LoopState := Classical.decEq _

/-- The guessing routine writes directly to the read's previous-word register. -/
def guessPorts : TeamGuessWord.Port → Port
  | .width => .width
  | .saved => .saved
  | .out => word .before

theorem guessPorts_injective : Function.Injective guessPorts := by decide

/-- The terminal guess state is the entry to the physical deterministic emission. -/
def guessLabel {R : Type*} (label : LoopState → R) : TeamGuessWord.State → R
  | .done => label (.emit TeamBurstProbeStep.program.body.entry)
  | q => label (.guess q)

/-- Embed the entire loop directly into the outer validator. The empty counter goes to
the private-input reversal; the two choices in each old-word bit remain distinct. -/
def rows {K R : Type} (ports : Port → K) (label : LoopState → R) (resume : R) :
    LoopState → StackOp K R
  | .test => .pop (ports .marks) fun b => b.elim (label (.finish finish.body.entry))
      (fun _ => guessLabel label .scan)
  | .guess q => (TeamGuessWord.code q).rename (ports ∘ guessPorts) (guessLabel label)
  | .emit q => (TeamBurstProbeStep.program.body.code q).rename ports (Option.elim · (label .test) (label ∘ LoopState.emit))
  | .finish q => (finish.body.code q).rename ports (Option.elim · resume (label ∘ LoopState.finish))

variable {K R : Type}

/-- Correct links from the guesser's nonterminal states. -/
theorem guessRows (target : StackCode K R) (ports : Port → K) (label : LoopState → R)
    (resume : R) (hr : ∀ q, target (label q) = rows ports label resume q)
    (q : TeamGuessWord.State) (hq : q ≠ .done) :
    target (guessLabel label q) = (TeamGuessWord.code q).rename (ports ∘ guessPorts) (guessLabel label) := by
  cases q <;> first | exact (hq rfl).elim | exact hr _

variable [DecidableEq K]

private theorem linkedRun (r : FiniteRoutine Port) (target : StackCode K R)
    (ports : Port → K) (hp : Function.Injective ports) (label : r.State → R) (resume : R)
    (hr : ∀ q, target (label q) = (r.body.code q).rename ports (Option.elim · resume label))
    (base : Stacks K) {t : ℕ} {s u : Stacks Port} (run : r.Runs t s u) :
    StackRuns target t (label r.body.entry) (installStacks ports base s) resume (installStacks ports base u) := by
  apply run.lift ports hp (fun q => q.elim resume label) base
  rintro (_ | q) hn
  · contradiction
  · exact hr q

/-- Embedded deterministic emission returns to the next counter test. -/
theorem emitRun (target : StackCode K R) (ports : Port → K) (hp : Function.Injective ports)
    (label : LoopState → R) (resume : R) (hr : ∀ q, target (label q) = rows ports label resume q)
    (base : Stacks K) {t : ℕ} {s u : Stacks Port} (run : TeamBurstProbeStep.program.Runs t s u) :
    StackRuns target t (label (.emit TeamBurstProbeStep.program.body.entry)) (installStacks ports base s)
      (label .test) (installStacks ports base u) :=
  linkedRun TeamBurstProbeStep.program target ports hp (label ∘ LoopState.emit) (label .test)
    (fun q => hr (.emit q)) base run

/-- Stack updates when a complete private argument is installed. -/
def finalized (s : Stacks Port) (rev : List Bool) : Stacks Port :=
  Function.update (Function.update s .privateReverse []) .privateInput rev.reverse

/-- Embedded chronological byte reversal delivers the private input and clears the temporary
reverse stack, including on a zero-length burst. -/
theorem finishRun (target : StackCode K R) (ports : Port → K) (hp : Function.Injective ports)
    (label : LoopState → R) (resume : R) (hr : ∀ q, target (label q) = rows ports label resume q)
    (base : Stacks K) (s : Stacks Port) (rev : List Bool)
    (hrev : s .privateReverse = rev) (hempty : s .privateInput = []) :
    StackRuns target (2*rev.length+1) (label (.finish finish.body.entry)) (installStacks ports base s)
      resume (installStacks ports base (finalized s rev)) := by
  apply linkedRun finish target ports hp (label ∘ LoopState.finish) resume (fun q => hr (.finish q)) base
  have h := EvaluatorRadixDivision.reverseOnto_runs (src := Port.privateReverse) (dst := .privateInput)
    (by decide) s (finalized s rev) (by simp [finalized]) (by simp [finalized, hrev, hempty])
    (fun k h₁ h₂ => by simp [finalized, h₁, h₂])
  simpa only [finish, hrev] using h

/-- Probe pairs emitted on a fixed chronological list of old-word choices. -/
def records {w : ℕ} (a tick : Word w) : List (Word w) → List (RAMSerialization.WordRecord (w+1))
  | [] => []
  | old :: xs => pair a tick old ++ records (next a) (next tick) xs

/-- Private byte stream in low-bit-first word order. -/
def bytes {w : ℕ} (vs : List (Word w)) : List Bool := vs.flatMap BurstRAM.wordBits

/-- Iterated modulo-word address or time counter. -/
def advance {w : ℕ} (k : ℕ) (a : Word w) : Word w :=
  Nat.rec a (fun _ b => next b) k

theorem advance_succ {w : ℕ} (k : ℕ) (a : Word w) : advance (k+1) a = advance k (next a) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg next ih

/-- A loop-ready bank, with an empty private input until the final reversal. -/
structure LoopReady {w : ℕ} (hw : 2 ≤ w+1) (H : ℕ) (a tick : Word w)
    (rs : List (RAMSerialization.WordRecord (w+1))) (rev : List Bool) (q : ℕ) (s : Stacks Port) : Prop where
  step : Ready hw H a tick rs rev s
  marks : s .marks = List.replicate q true
  width : s .width = List.replicate w true
  saved : s .saved = []
  input : s .privateInput = []

variable {w H q : ℕ} {hw : 2 ≤ w+1} {a tick : Word w}
    {rs : List (RAMSerialization.WordRecord (w+1))} {rev : List Bool} {s : Stacks Port}

/-- The deterministic removal of a length mark leaves the entire probe bank intact. -/
def afterPop (s : Stacks Port) (q : ℕ) : Stacks Port := Function.update s .marks (List.replicate q true)

omit [DecidableEq K] in
theorem LoopReady.pop (r : LoopReady hw H a tick rs rev (q+1) s) :
    LoopReady hw H a tick rs rev q (afterPop s q) :=
  ⟨⟨r.step.address,r.step.time,r.step.before,r.step.after,r.step.bytes,r.step.scratch,r.step.lifted,
      r.step.buffer,r.step.fields⟩, Function.update_self .., r.width, r.saved, r.input⟩

/-- The counter test consumes exactly one physical symbol and enters the word guess. -/
theorem consumeMark (target : StackCode K R) (ports : Port → K) (hp : Function.Injective ports)
    (label : LoopState → R) (resume : R) (hr : ∀ q, target (label q) = rows ports label resume q)
    (base : Stacks K) (r : LoopReady hw H a tick rs rev (q+1) s) :
    StackRuns target 1 (label .test) (installStacks ports base s)
      (guessLabel label .scan) (installStacks ports base (afterPop s q)) := by
  have h := StackStep.pop (s := installStacks ports base s) (k := ports .marks) (hr .test)
  simp only [installStacks_at hp, r.marks, List.replicate_succ, List.head?_cons,
    List.tail_cons, Option.elim_some, installStacks_update hp] at h
  exact .cons h (.nil ..)

/-- The empty counter enters the final reversal without modifying any stack. -/
theorem emptyMark (target : StackCode K R) (ports : Port → K) (hp : Function.Injective ports)
    (label : LoopState → R) (resume : R) (hr : ∀ q, target (label q) = rows ports label resume q)
    (base : Stacks K) (r : LoopReady hw H a tick rs rev 0 s) :
    StackRuns target 1 (label .test) (installStacks ports base s)
      (label (.finish finish.body.entry)) (installStacks ports base s) := by
  have h := StackStep.pop (s := installStacks ports base s) (k := ports .marks) (hr .test)
  simp only [installStacks_at hp, r.marks, List.replicate_zero, List.head?_nil,
    List.tail_nil, Option.elim_none, installStacks_update hp] at h
  have he : s .marks = [] := r.marks
  rw [← he, Function.update_eq_self] at h
  exact .cons h (.nil ..)

omit [DecidableEq K] in
/-- The embedded word guess begins in the supplied width template and empty old-word stack. -/
theorem guessInput (ports : Port → K) (hp : Function.Injective ports) (base : Stacks K)
    (r : LoopReady hw H a tick rs rev q s) :
    installStacks (ports ∘ guessPorts) (installStacks ports base s)
      (TeamGuessWord.bank (List.replicate w true) [] []) = installStacks ports base s := by
  apply installStacks_eq (hp.comp guessPorts_injective)
  intro j
  cases j <;> simp [installStacks_at hp, guessPorts, TeamGuessWord.bank,
    r.width, r.saved, r.step.before]

/-- Each word guess changes only the old-word operand of the ambient bank. -/
theorem guessOutput (ports : Port → K) (hp : Function.Injective ports) (base : Stacks K)
    (r : LoopReady hw H a tick rs rev q s) (bits : List Bool) :
    installStacks (ports ∘ guessPorts) (installStacks ports base s)
      (TeamGuessWord.bank (List.replicate w true) [] bits) =
    installStacks ports base (Function.update s (word .before) bits) := by
  have e : Function.update (TeamGuessWord.bank (List.replicate w true) [] []) .out bits =
      TeamGuessWord.bank (List.replicate w true) [] bits := by funext j; cases j <;> rfl
  rw [← e, ← installStacks_update (hp.comp guessPorts_injective), guessInput ports hp base r,
    ← installStacks_update hp]
  rfl

/-- Deterministically emit the just-guessed word and prepare the next iteration. -/
theorem afterGuess (target : StackCode K R) (ports : Port → K) (hp : Function.Injective ports)
    (label : LoopState → R) (resume : R) (hr : ∀ q, target (label q) = rows ports label resume q)
    (base : Stacks K) (r : LoopReady hw H a tick rs rev q s) (old : Word w) (free : rs.length+2 ≤ 4*H) :
    ∃ n u, n ≤ 200*w+230 ∧
      StackRuns target n (guessLabel label .done) (installStacks ports base (Function.update s (word .before) (wordBits old)))
        (label .test) (installStacks ports base u) ∧
      LoopReady hw H (next a) (next tick) (rs++pair a tick old) ((wordBits old).reverse++rev) q u := by
  obtain ⟨n,u,hn,run,step,hm,hwidth,hs,hi⟩ := TeamBurstProbeStep.runs r.step old free
  exact ⟨n,u,hn,emitRun target ports hp label resume hr base run,
    step, hm.trans r.marks, hwidth.trans r.width, hs.trans r.saved, hi.trans r.input⟩

/-- The final reversal clears its scratch space and preserves the complete probe prefix. -/
theorem finalized_ready (r : LoopReady hw H a tick rs rev 0 s) :
    Ready hw H a tick rs [] (finalized s rev) :=
  ⟨r.step.address,r.step.time,r.step.before,r.step.after,rfl,r.step.scratch,r.step.lifted,
    r.step.buffer,r.step.fields⟩

end TeamBurstProbe

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamBurstProbeReplay
section
/-! # Path replay through the consecutive team-memory probe loop

For every list of old words the enclosing physical interpreter consumes exactly the bit
choices encoding that list, appends the consecutive timed read pairs, and releases the
ordered private input. All choice bits belonging to later calls are preserved.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstProbe

open VPVNP RAMTape BurstRAM TeamPrivateFragment
open TeamBurstProbeStep (Port Ready next pair word)

/-- The order of choices along the physical word-guesser path. -/
def choices {w : ℕ} (vs : List (Word w)) : List Bool :=
  vs.flatMap (fun v => (wordBits v).reverse)

/-- Uniform upper bound on one burst, including the final reversal of all collected bits. -/
def loopTime (w q previousBits : ℕ) : ℕ :=
  q*(206*w+233)+2*(previousBits+q*w)+2

private theorem loopTime_succ (w q k : ℕ) :
    loopTime w (q+1) k = 1+(6*w+2)+(200*w+230)+loopTime w q (w+k) := by
  unfold loopTime
  ring

/-- Replay each guess along the actual word-choice rows, emit its two physical records,
and deliver the chronological word bytes to the enclosing signed private call. -/
theorem replay_runs {K R : Type} [DecidableEq K] (target : StackCode K R)
    (ports : Port → K) (hp : Function.Injective ports) (label : LoopState → R)
    (resume : R) (hr : ∀ j, target (label j) = rows ports label resume j)
    (base : Stacks K) {w H : ℕ} {hw : 2 ≤ w+1} (vs : List (Word w))
    (a tick : Word w) (rs : List (RAMSerialization.WordRecord (w+1))) (rev suffix : List Bool)
    (s : Stacks Port) (ready : LoopReady hw H a tick rs rev vs.length s)
    (free : rs.length+2*vs.length ≤ 4*H) :
    ∃ t u, t ≤ loopTime w vs.length rev.length ∧
      StackRuns (replay target) t (label .test, choices vs++suffix) (installStacks ports base s)
        (resume,suffix) (installStacks ports base u) ∧
      Ready hw H (advance vs.length a) (advance vs.length tick) (rs++records a tick vs) [] u ∧
      u .privateInput = rev.reverse++bytes vs ∧ u .marks = [] ∧
      u .width = List.replicate w true ∧ u .saved = [] := by
  induction vs generalizing a tick rs rev s with
  | nil =>
    have first := emptyMark target ports hp label resume hr base ready
    have last := finishRun target ports hp label resume hr base s rev ready.step.bytes ready.input
    have run := replay_segment (first.trans last) suffix
    refine ⟨_,finalized s rev, ?_, run, ?_, ?_, ready.marks, ready.width, ready.saved⟩
    · simp [loopTime]; omega
    · simpa only [records,List.append_nil,List.length_nil,advance,Nat.rec_zero] using finalized_ready ready
    · simp [finalized,bytes]
  | cons v vs ih =>
    have pop := consumeMark target ports hp label resume hr base ready
    have marked := ready.pop
    let u := afterPop s vs.length
    have guess := TeamGuessWord.replay_runs target (ports ∘ guessPorts)
      (hp.comp guessPorts_injective) (guessLabel label) (installStacks ports base u)
      (guessRows target ports label resume hr) (List.replicate w true) (wordBits v)
      (choices vs++suffix) (by simp [length_wordBits])
    rw [guessInput ports hp base marked, guessOutput ports hp base marked] at guess
    simp only [List.length_replicate] at guess
    have freeStep : rs.length+2 ≤ 4*H := by simp only [List.length_cons,Nat.mul_add] at free; omega
    obtain ⟨n,s',hn,emit,nextReady⟩ := afterGuess target ports hp label resume hr base marked v freeStep
    have freeNext : (rs++pair a tick v).length+2*vs.length ≤ 4*H := by
      rw [List.length_append, show (pair a tick v).length = 2 from rfl]
      simp only [List.length_cons,Nat.mul_add] at free
      omega
    obtain ⟨n',out,hn',later,recordsReady,input,marks,width,saved⟩ :=
      ih (next a) (next tick) (rs++pair a tick v) ((wordBits v).reverse++rev) s' nextReady freeNext
    have run := (((replay_segment pop ((wordBits v).reverse++(choices vs++suffix))).trans guess).trans
      (replay_segment emit (choices vs++suffix))).trans later
    refine ⟨1+(6*w+2)+n+n',out,?_,?_,?_,?_,marks,width,saved⟩
    · rw [List.length_cons,loopTime_succ]
      simp only [List.length_append,List.length_reverse,length_wordBits] at hn'
      omega
    · simpa only [choices,List.flatMap_cons,List.append_assoc] using run
    · simpa only [List.length_cons,advance_succ,records,List.append_assoc] using recordsReady
    · simpa only [List.reverse_append,List.reverse_reverse,List.append_assoc,bytes,List.flatMap_cons] using input

end TeamBurstProbe

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamBurstProbeGeometry
section
/-! # The consecutive memory and private-input fields of a team burst

The endpoint of the half-open interval may be exactly the word modulus. Every emitted
record still has its natural address and global tick. The wrap of the final cursor takes
place after the last probe. The bits delivered to the private machine are its actual input.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstProbe

open VPVNP BurstRAM RAMSerialization
open TeamBurstProbeStep (next)
variable {w : ℕ}

/-- The low-bit-first physical private argument has the encoding read by the native call. -/
theorem bytes_eq_inputBits (vs : List (Word w)) : bytes vs = TeamPrivateCall.inputBits vs := by
  simp only [bytes, TeamPrivateCall.inputBits, LiveHeader.testBit_wordBits]
  rfl

/-- Physical address and tick counters advance modulo the full word range. -/
theorem advance_val (k : ℕ) (a : Word w) : (advance k a).val = (a.val+k) % 2^w := by
  induction k with
  | zero => exact (Nat.mod_eq_of_lt a.isLt).symm
  | succ k ih =>
    change ((advance k a).val+1) % 2^w = (a.val+(k+1)) % 2^w
    rw [ih,Nat.mod_add_mod, Nat.add_assoc]

/-- Before the endpoint every physical counter agrees with its natural offset. -/
theorem advance_val_of_lt (a : Word w) (k : ℕ) (h : a.val+k < 2^w) :
    (advance k a).val = a.val+k := (advance_val k a).trans (Nat.mod_eq_of_lt h)

/-- The logical four-field reads emitted by a burst with the indicated old-word choices. -/
def claimed (address tick : ℕ) : List (Word w) → List (TeamRecords.Record (Word w))
  | [] => []
  | v :: vs => ⟨address,tick,v,v⟩ :: claimed (address+1) (tick+1) vs

/-- The old words are exactly the free fields of the paper's consecutive read accesses. -/
theorem claimed_matches (a t : ℕ) (vs : List (Word w)) :
    TeamRecords.Matches (TeamRecords.readBurst a t vs.length) (claimed a t vs) := by
  induction vs generalizing a t with
  | nil => exact .nil
  | cons _ vs ih => exact .cons rfl (ih _ _)

/-- Decoding every physical slot yields precisely the canonical widened pair expansion
of the paper's read records, even when the last read is at the greatest word address. -/
theorem records_decode (a t : Word w) (vs : List (Word w))
    (ha : a.val+vs.length ≤ 2^w) (ht : t.val+vs.length ≤ 2^w) :
    (records a t vs).map WordRecord.record =
      ((claimed a.val t.val vs).map TeamProbeEmit.widenRecord).flatMap TeamRecords.pair := by
  induction vs generalizing a t with
  | nil => rfl
  | cons v vs ih =>
    have first : (TeamBurstProbeStep.pair a t v).map WordRecord.record =
        TeamRecords.pair (TeamProbeEmit.widenRecord ⟨a.val,t.val,v,v⟩) := rfl
    simp only [records, List.map_append, claimed, List.map_cons, List.flatMap_cons, first]
    congr 1
    by_cases e : vs = []
    · subst vs; rfl
    have pos := List.length_pos_iff.mpr e
    simp only [List.length_cons] at ha ht
    have a' : (next a).val = a.val+1 := Nat.mod_eq_of_lt (by omega)
    have t' : (next t).val = t.val+1 := Nat.mod_eq_of_lt (by omega)
    have rest := ih (next a) (next t) (by rw [a']; omega) (by rw [t']; omega)
    simpa only [a',t'] using rest

/-- Replacing the guesses with actual memory yields the canonical shared-memory transcript. -/
theorem claimed_true (m : ℕ → Word w) (a t q : ℕ) :
    claimed a t (List.ofFn fun i : Fin q => m (a+i.val)) =
      TeamRecords.transcript m (TeamRecords.readBurst a t q) := by
  rw [← List.append_nil (TeamRecords.readBurst (Word := Word w) a t q),
    TeamRecords.transcript_readBurst]
  simp only [TeamRecords.transcript,List.append_nil]
  induction q generalizing a t with
  | zero => rfl
  | succ q ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [claimed,Fin.val_zero,Nat.add_zero,Fin.val_succ,List.cons.injEq,true_and]
    simpa only [Nat.add_assoc,Nat.add_comm 1] using ih (a+1) (t+1)

end TeamBurstProbe

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamBurstCallbackSetup
section
/-! # Staging a private-call burst from architectural registers

The setup reads the chosen address and length registers without changing either one.
They may be the same register. It initializes the guesser's width template from the
timestamp, reuses the existing sorter buffer in place and passes the public cap directly
to the range guard. The previous burst cursor and other bounded scratch may be dirty.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstCallbackSetup

open VPVNP BurstRAM RAMTape

variable {r w H : ℕ}

/-- Architectural sources, common emitter, entry guard and length decoder scratch. -/
inductive Port (r : ℕ)
  | reg (i : Fin r)
  | stamp | maxBurst
  | step (p : TeamBurstProbeStep.Port)
  | guard (p : TeamBurstGuard.Port)
  | high
  deriving DecidableEq, Fintype

abbrev word (k : TeamProbeEmit.Operand) : Port r := .step (TeamBurstProbeStep.word k)

abbrev tmp : Port r := .step (.probe .temp)

/-- The guard shares the probe address, the public cap, the countdown and private input. -/
def entryPorts : TeamBurstEntry.Port → Port r
  | .guard .address => word .address
  | .guard .cap => .maxBurst
  | .guard p => .guard p
  | .marks => .step .marks
  | .high => .high
  | .privateInput => .step .privateInput

/-- The entry submachine has distinct physical ports after mounting it in the callback. -/
theorem entryPorts_injective : Function.Injective (entryPorts (r := r)) := by
  intro i j h
  cases i <;> cases j <;> first
    | (rename_i p q; cases p <;> cases q <;> simp_all [entryPorts])
    | (rename_i p; cases p <;> simp_all [entryPorts])
    | simp_all [entryPorts]

/-- Exactly the reused stack locations erased before staging the burst. -/
def overwritten : List (Port r) :=
  [word .address, word .tick, word .before, word .after, tmp, .step .width, .step .saved,
   .step .marks, .step .privateReverse, .step .privateInput, .high, .guard .length,
   .guard .addressCopy, .guard .lengthCopy, .guard .capCopy, .guard .temp, .guard .flag]

/-- Physical precondition at a private-call opcode. Old word scratch may hold any word. -/
structure Ready (hw : 2 ≤ w+1) (H : ℕ) (addr len : Fin r) (a q tick cap : Word w)
    (rs : List (RAMSerialization.WordRecord (w+1))) (s : Stacks (Port r)) : Prop where
  /-- Current address register selected by the opcode. -/
  address : s (.reg addr) = wordBits a
  /-- Current length register selected by the opcode. -/
  length : s (.reg len) = wordBits q
  /-- First probe time supplied by the charging routine. -/
  time : s .stamp = wordBits tick
  /-- Public cap retained throughout the callback. -/
  capWord : s .maxBurst = wordBits cap
  /-- All discarded words and work stacks fit within the logical word width. -/
  short : ∀ i ∈ overwritten, (s i).length ≤ w
  /-- Widened emitter work registers from previous probes. -/
  lifted : ∀ i, (s (.step (.probe (.lifted i)))).length ≤ w+1
  /-- Already emitted physical slots in the sorter. -/
  buffer : RecordBuffer.Holds hw H rs (s ∘ Port.step ∘ TeamBurstProbeStep.Port.probe ∘ TeamProbeEmit.Port.buffer)
  /-- Reused physical record fields fit the sorter width. -/
  fields : ∀ j, (s (.step (.probe (.buffer (.field j))))).length ≤ w+1

/-- Precise post-setup bank, including the new guesses' width template. -/
def prepared (addr len : Fin r) (s : Stacks (Port r)) : Stacks (Port r)
  | .step (.probe (.operand .address)) => s (.reg addr)
  | .step (.probe (.operand .tick)) => s .stamp
  | .step (.probe (.operand _)) | .step (.probe .temp) => []
  | .step .width => List.replicate (s .stamp).length true
  | .step .saved | .step .marks | .step .privateReverse | .step .privateInput | .high => []
  | .guard .length => s (.reg len)
  | .guard .addressCopy | .guard .lengthCopy | .guard .capCopy | .guard .temp | .guard .flag => []
  | p => s p

/-- Fixed finite table for staging two source registers and the first timestamp. -/
def program (addr len : Fin r) : FiniteRoutine (Port r) :=
  ((((SliceArithmetic.CallClear.cleanup overwritten).followedBy
    (SuccessorFields.prependCopy (.reg addr) (word .address) tmp)).followedBy
    (SuccessorFields.prependCopy (.reg len) (.guard .length) tmp)).followedBy
    (SuccessorFields.prependCopy .stamp (word .tick) tmp)).followedBy
    (WordCopy.mapWord tmp (.step .width) (fun _ => true) .stamp)

variable {hw : 2 ≤ w+1} {a q tick cap : Word w}
variable {rs : List (RAMSerialization.WordRecord (w+1))} {s : Stacks (Port r)}

/-- The physical setup cost is independent of the requested length and the public cap. -/
theorem runs (addr len : Fin r) (h : Ready hw H addr len a q tick cap rs s) :
    ∃ n ≤ 60*(w+1), (program addr len).Runs n s (prepared addr len s) := by
  let clean := SliceArithmetic.CallClear.erased overwritten s
  obtain ⟨t,ht,clear⟩ := SliceArithmetic.CallClear.cleanup_runs overwritten s w h.short
  let copy (i j : Port r) (u : Stacks (Port r)) := Function.update u j (u i)
  let x := copy (.reg addr) (word .address) clean
  let y := copy (.reg len) (.guard .length) x
  let z := copy .stamp (word .tick) y
  have c1 := SuccessorFields.prependCopy_runs (.reg addr) (word .address) tmp (by simp)
    (by simp) (by simp) clean (by rfl)
  have c2 := SuccessorFields.prependCopy_runs (.reg len) (.guard .length) tmp (by simp)
    (by simp) (by simp) x (by rfl)
  have c3 := SuccessorFields.prependCopy_runs (.stamp : Port r) (word .tick) tmp (by simp)
    (by simp) (by simp) y (by rfl)
  have c4 := WordCopy.mapWord_run tmp (.step .width) (fun _ => true)
    (src := (Port.stamp : Port r)) (by simp) (by simp) (by simp) z (by rfl)
  have c1' : (SuccessorFields.prependCopy (.reg addr) (word .address) tmp).Runs (5*w+2) clean x := by
    simpa only [show clean (word .address) = [] from rfl, List.append_nil,
      show (clean (.reg addr)).length = w from (congrArg List.length h.address).trans (length_wordBits a)] using c1
  have c2' : (SuccessorFields.prependCopy (.reg len) (.guard .length) tmp).Runs (5*w+2) x y := by
    simpa only [show x (.guard .length) = [] from rfl, List.append_nil,
      show (x (.reg len)).length = w from (congrArg List.length h.length).trans (length_wordBits q)] using c2
  have c3' : (SuccessorFields.prependCopy .stamp (word .tick) tmp).Runs (5*w+2) y z := by
    simpa only [show y (word .tick) = [] from rfl, List.append_nil,
      show (y .stamp).length = w from (congrArg List.length h.time).trans (length_wordBits tick)] using c3
  have eq : Function.update z (.step .width) (List.replicate (z .stamp).length true) =
      prepared addr len s := by
    funext i
    cases i with
    | reg | stamp | maxBurst | high => rfl
    | guard k => cases k <;> rfl
    | step k =>
      cases k with
      | probe p =>
        cases p with
        | operand i => cases i <;> rfl
        | lifted | buffer | temp => rfl
      | _ => rfl
  rw [List.map_const', List.reverse_replicate, show z (.step .width) = [] from rfl,
    List.append_nil, eq, show (z .stamp).length = w from (congrArg List.length h.time).trans (length_wordBits tick)] at c4
  change t ≤ 17*(w+1)+1 at ht
  exact ⟨_, by omega, (((clear.followedBy c1').followedBy c2').followedBy c3').followedBy c4⟩

/-- The finite entry guard sees the same address as the burst probe and a clean countdown. -/
theorem entry_ready {addr len : Fin r} (h : Ready hw H addr len a q tick cap rs s) :
    TeamBurstEntry.Ready a q cap (prepared addr len s ∘ entryPorts) :=
  ⟨⟨h.address,h.length,h.capWord,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

/-- Before the entry table installs the countdown, the loop is ready with zero markers. -/
theorem loop_ready {addr len : Fin r} (h : Ready hw H addr len a q tick cap rs s) :
    TeamBurstProbe.LoopReady hw H a tick rs [] 0 (prepared addr len s ∘ Port.step) :=
  ⟨⟨h.address,h.time,rfl,rfl,rfl,rfl,h.lifted,h.buffer,h.fields⟩,rfl,
    by change List.replicate (s .stamp).length true = _; rw [h.time, length_wordBits],rfl,rfl⟩

end TeamBurstCallbackSetup

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamBurstCallback
section
/-! # Installing the guarded variable-length burst callback

A single finite control starts with the four live RAM operands, prepares the sorter and
guess scratch, checks the address-space and cap inequalities, and enters the physical
consecutive-probe loop. A failed check reaches a literal rejecting halt before any
choice is made. All links preserve the caller's unaddressed stacks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstCallback

open VPVNP BurstRAM RAMTape RAMSerialization
open TeamBurstCallbackSetup (Port Ready)

/-- Labels of the physical setup, range check and probe loop. The selected source registers
are fixed by the RAM instruction's two literal register indices. -/
inductive State {r : ℕ} (addr len : Fin r)
  | setup (z : (TeamBurstCallbackSetup.program addr len).State)
  | entry (z : TeamBurstEntry.program.State)
  | loop (z : TeamBurstProbe.LoopState)
  deriving Fintype

/-- Initial setup control of a fixed burst instruction. -/
def start {r : ℕ} (addr len : Fin r) : State addr len :=
  .setup (TeamBurstCallbackSetup.program addr len).body.entry

/-- Install all callback rows. A normal setup return enters the guard, a normal guard
return enters the loop, and the loop finishes at the supplied private-machine entry. -/
def rows {r : ℕ} {K R : Type} (addr len : Fin r) (ports : Port r → K)
    (label : State addr len → R) (resume : R) : State addr len → StackOp K R
  | .setup z => ((TeamBurstCallbackSetup.program addr len).body.code z).rename ports
      (Option.elim · (label (.entry TeamBurstEntry.program.body.entry)) (label ∘ State.setup))
  | .entry z => (TeamBurstEntry.program.body.code z).rename (ports ∘ TeamBurstCallbackSetup.entryPorts)
      (Option.elim · (label (.loop .test)) (label ∘ State.entry))
  | .loop z => TeamBurstProbe.rows (ports ∘ Port.step) (label ∘ State.loop) resume z

/-- Caller bank at the first loop test, with the fresh private input and the unary countdown. -/
def initialized {r : ℕ} (addr len : Fin r) (s : Stacks (Port r)) (q : ℕ) : Stacks (Port r) :=
  Function.update (TeamBurstCallbackSetup.prepared addr len s) (.step .marks) (List.replicate q true)

/-- Uniform cost bound for a successful deterministic prefix. -/
def entryCost (w q : ℕ) : ℕ := 60*(w+1) + (7*q+29*w+13)

/-- The last instruction counted in this bound reaches the rejecting halt label. -/
def rejectCost (w : ℕ) : ℕ := 60*(w+1) + (18*w+9)

/-- Reinsert a complete probe bank, retaining the caller's registers and guard scratch. -/
def withStep {r : ℕ} (s : Stacks (Port r)) (u : Stacks TeamBurstProbeStep.Port) : Stacks (Port r)
  | .step j => u j
  | j => s j

/-- Framing a probe run in its callback and then in an enclosing machine agrees with
framing it directly in the enclosing machine. -/
theorem mount_step {r : ℕ} {K : Type} (ports : Port r → K) (hp : Function.Injective ports)
    (base : Stacks K) (s : Stacks (Port r)) (u : Stacks TeamBurstProbeStep.Port) :
    installStacks (ports ∘ Port.step) (installStacks ports base s) u =
      installStacks ports base (withStep s u) := by
  apply installStacks_frame (hp.comp (fun _ _ h => Port.step.inj h))
  · intro j
    exact installStacks_at hp base (withStep s u) (.step j)
  · intro k hk
    by_cases h : ∃ j, ports j = k
    · obtain ⟨j,rfl⟩ := h
      rw [installStacks_at hp, installStacks_at hp]
      cases j with
      | step j => exact (hk j rfl).elim
      | _ => rfl
    · rw [installStacks_outside _ _ (not_exists.mp h), installStacks_outside _ _ (not_exists.mp h)]

variable {r w H : ℕ} {hw : 2 ≤ w+1} {addr len : Fin r} {a q tick cap : Word w}
variable {rs : List (WordRecord (w+1))} {s : Stacks (Port r)}

/-- The setup and guard leave exactly the ready bank required by the installed loop. -/
theorem ready_loop (ready : Ready hw H addr len a q tick cap rs s) :
    TeamBurstProbe.LoopReady hw H a tick rs [] q.val ((initialized addr len s q.val) ∘ Port.step) := by
  have first := TeamBurstCallbackSetup.loop_ready ready
  refine ⟨⟨first.step.address, first.step.time, first.step.before, first.step.after, first.step.bytes,
    first.step.scratch, ?_, ?_, ?_⟩, ?_, first.width, first.saved, first.input⟩
  · exact first.step.lifted
  · exact first.step.buffer
  · exact first.step.fields
  · simp [initialized, Function.comp_apply]

variable {K R : Type} [DecidableEq K]

omit [DecidableEq K] in
/-- A guard bank is the restriction of the full callback bank to the guard's physical ports. -/
private theorem mount_eq (ports : Port r → K) (hp : Function.Injective ports) (base : Stacks K)
    (u : Stacks (Port r)) :
    installStacks (ports ∘ TeamBurstCallbackSetup.entryPorts) (installStacks ports base u)
      (u ∘ TeamBurstCallbackSetup.entryPorts) = installStacks ports base u :=
  installStacks_eq (hp.comp TeamBurstCallbackSetup.entryPorts_injective) _ _ fun _ =>
    installStacks_at hp ..

/-- The valid callback deterministically reaches the first probe test on the real bank.
The two source registers may alias. -/
theorem start_valid (target : StackCode K R) (ports : Port r → K) (hp : Function.Injective ports)
    (label : State addr len → R) (resume : R)
    (hr : ∀ z, target (label z) = rows addr len ports label resume z) (base : Stacks K)
    (ready : Ready hw H addr len a q tick cap rs s) (legal : q.val ≤ cap.val ∧ a.val+q.val ≤ 2^w) :
    ∃ n ≤ entryCost w q.val, StackRuns target n (label (start addr len)) (installStacks ports base s)
      (label (.loop .test)) (installStacks ports base (initialized addr len s q.val)) := by
  let u := TeamBurstCallbackSetup.prepared addr len s
  let m := TeamBurstCallbackSetup.entryPorts (r := r)
  obtain ⟨k,hk,rk⟩ := TeamBurstCallbackSetup.runs addr len ready
  have r₁ := TeamLink.routine rk target ports hp (label ∘ State.setup)
    (label (.entry TeamBurstEntry.program.body.entry)) base fun z => hr (.setup z)
  obtain ⟨j,hj,rj⟩ := TeamBurstEntry.runs (TeamBurstCallbackSetup.entry_ready ready) legal
  have inj := hp.comp (TeamBurstCallbackSetup.entryPorts_injective (r := r))
  have r₂ := TeamLink.routine rj target (ports ∘ m) inj (label ∘ State.entry) (label (.loop .test))
    (installStacks ports base u) fun z => hr (.entry z)
  have same := mount_eq ports hp base u
  change installStacks (ports ∘ m) (installStacks ports base u) (u ∘ m) = installStacks ports base u at same
  change StackRuns target j _ (installStacks (ports ∘ m) (installStacks ports base u) (u ∘ m)) _
    (installStacks (ports ∘ m) (installStacks ports base u) (TeamBurstEntry.prepared (u ∘ m) q.val)) at r₂
  rw [TeamBurstEntry.prepared, ← installStacks_update inj, same] at r₂
  change StackRuns target j _ (installStacks ports base u) _
    (Function.update (installStacks ports base u) (ports (.step .marks)) (List.replicate q.val true)) at r₂
  rw [installStacks_update hp] at r₂
  exact ⟨_, Nat.add_le_add hk hj, r₁.trans r₂⟩

/-- A failed guard reaches an actual rejecting row in the enclosing machine without
consuming a choice or entering the word-guess loop. -/
theorem start_invalid_label (target : StackCode K R) (ports : Port r → K) (hp : Function.Injective ports)
    (label : State addr len → R) (resume : R)
    (hr : ∀ z, target (label z) = rows addr len ports label resume z) (base : Stacks K)
    (ready : Ready hw H addr len a q tick cap rs s) (bad : ¬ (q.val ≤ cap.val ∧ a.val+q.val ≤ 2^w)) :
    ∃ n ≤ rejectCost w, ∃ bank, StackRuns target n (label (start addr len)) (installStacks ports base s)
      (label (.entry TeamBurstEntry.rejection)) bank ∧ target (label (.entry TeamBurstEntry.rejection)) = .halt false := by
  let u := TeamBurstCallbackSetup.prepared addr len s
  let m := TeamBurstCallbackSetup.entryPorts (r := r)
  let toState (z : Option TeamBurstEntry.program.State) : R :=
    z.elim (label (.loop .test)) (label ∘ State.entry)
  obtain ⟨k,hk,rk⟩ := TeamBurstCallbackSetup.runs addr len ready
  have r₁ := TeamLink.routine rk target ports hp (label ∘ State.setup)
    (label (.entry TeamBurstEntry.program.body.entry)) base fun z => hr (.setup z)
  have rj := TeamBurstEntry.invalid_runs (TeamBurstCallbackSetup.entry_ready ready) bad
  have r₂ := rj.lift (target := target) (ports ∘ m) (hp.comp TeamBurstCallbackSetup.entryPorts_injective)
    toState (installStacks ports base u) (by
      rintro (_ | z) h
      · contradiction
      · exact hr (.entry z))
  change StackRuns target (18*w+9) (label (.entry TeamBurstEntry.program.body.entry))
    (installStacks (ports ∘ m) (installStacks ports base u) (u ∘ m))
    (label (.entry TeamBurstEntry.rejection))
    (installStacks (ports ∘ m) (installStacks ports base u) (u ∘ m)) at r₂
  have same := mount_eq ports hp base u
  rw [same] at r₂
  refine ⟨_, Nat.add_le_add_right hk _, _, r₁.trans r₂, ?_⟩
  simpa only [rows, TeamBurstEntry.rejection_code, StackOp.rename] using hr (.entry TeamBurstEntry.rejection)

/-- On invalid operands the callback deterministically reaches a rejecting halt. -/
theorem start_invalid (target : StackCode K R) (ports : Port r → K) (hp : Function.Injective ports)
    (label : State addr len → R) (resume : R)
    (hr : ∀ z, target (label z) = rows addr len ports label resume z) (base : Stacks K)
    (ready : Ready hw H addr len a q tick cap rs s) (bad : ¬ (q.val ≤ cap.val ∧ a.val+q.val ≤ 2^w)) :
    ∃ n ≤ rejectCost w, ∃ state bank, StackRuns target n (label (start addr len)) (installStacks ports base s)
      state bank ∧ target state = .halt false := by
  obtain ⟨t,ht,b,run,halt⟩ := start_invalid_label target ports hp label resume hr base ready bad
  exact ⟨t,ht,_,b,run,halt⟩

end TeamBurstCallback

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamBurstCallbackReplay
section
/-! # Chronological path replay through the complete burst callback

The caller selects a fixed pair of live register indices. Along the unique spelling of
a given vector of previous words, the callback takes the range check, emits the prescribed
two sorting records per word, and arrives at the private continuation. The arbitrary
following choice stream is preserved, including when the burst has length zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstCallback

open VPVNP BurstRAM RAMTape RAMSerialization TeamPrivateFragment
open TeamBurstCallbackSetup (Port Ready)

variable {r w H : ℕ} {hw : 2 ≤ w+1} {addr len : Fin r} {a q tick cap : Word w}
variable {rs : List (WordRecord (w+1))} {s : Stacks (Port r)}
variable {K R : Type} [DecidableEq K]

/-- A valid burst replays its chronological vector of guesses, preserves every architectural
register, appends its timed sorter records and fills the private input in low-bit-first order. -/
theorem replay_callback (target : StackCode K R) (ports : Port r → K) (hp : Function.Injective ports)
    (label : State addr len → R) (resume : R)
    (hr : ∀ z, target (label z) = rows addr len ports label resume z) (base : Stacks K)
    (ready : Ready hw H addr len a q tick cap rs s)
    (legal : q.val ≤ cap.val ∧ a.val+q.val ≤ 2^w) (free : rs.length+2*q.val ≤ 4*H)
    (vs : List (Word w)) (length : vs.length = q.val) (suffix : List Bool) :
    ∃ t out, t ≤ entryCost w q.val + TeamBurstProbe.loopTime w q.val 0 ∧
      StackRuns (replay target) t (label (start addr len), TeamBurstProbe.choices vs++suffix)
        (installStacks ports base s) (resume,suffix) (installStacks ports base out) ∧
      TeamBurstProbeStep.Ready hw H (TeamBurstProbe.advance q.val a) (TeamBurstProbe.advance q.val tick)
        (rs++TeamBurstProbe.records a tick vs) [] (out ∘ Port.step) ∧
      out (.step .privateInput) = TeamBurstProbe.bytes vs ∧ out (.step .marks) = [] ∧
      out (.step .width) = List.replicate w true ∧ out (.step .saved) = [] ∧
      (∀ i, out (.reg i) = s (.reg i)) ∧ out .stamp = s .stamp ∧ out .maxBurst = s .maxBurst ∧
      (∀ j, out (.guard j) = initialized addr len s q.val (.guard j)) ∧ out .high = [] := by
  let staged := initialized addr len s q.val
  let bank := installStacks ports base staged
  have inj : Function.Injective (ports ∘ Port.step) := hp.comp fun _ _ h => Port.step.inj h
  have mount : installStacks (ports ∘ Port.step) bank (staged ∘ Port.step) = bank :=
    installStacks_eq inj _ _ fun _ => installStacks_at hp ..
  obtain ⟨n,hn,prep⟩ := start_valid target ports hp label resume hr base ready legal
  have go := replay_segment prep (TeamBurstProbe.choices vs++suffix)
  have hloop : TeamBurstProbe.LoopReady hw H a tick rs [] vs.length (staged ∘ Port.step) := by
    rw [length]; exact ready_loop ready
  obtain ⟨k,u,hk,loop,stepReady,input,marks,width,saved⟩ := TeamBurstProbe.replay_runs
    target (ports ∘ Port.step) inj (label ∘ State.loop) resume (fun z => hr (.loop z)) bank
    vs a tick rs [] suffix (staged ∘ Port.step) hloop (by simpa [length] using free)
  rw [mount, mount_step ports hp base staged] at loop
  simp only [length, List.length_nil, List.reverse_nil, List.nil_append] at hk stepReady input
  exact ⟨_, withStep staged u, Nat.add_le_add hn hk, go.trans loop, stepReady, input, marks,
    width, saved, fun _ => rfl, rfl, rfl, fun _ => rfl, rfl⟩

end TeamBurstCallback

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamPublicWords
section
/-! # Loading the fixed public operands from the team literal

Immediately after the length and initialization fields, the literal holds one logical
width-`w` word per public operand in increasing register order. A fixed finite parser
consumes exactly these bits, retaining the remainder for the subsequent routing and handoff
checks. These same bits already occur in the time-zero memory records.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPublicWords

open VPVNP VPVNP.RAMTape VPVNP.BurstRAM

/-- Input, logical width tally, scratch, and public register stacks. -/
inductive Port (k : ℕ) | input | width | tmp | pub (i : Fin k)
  deriving DecidableEq, Fintype

variable {k w : ℕ}

def onePort (i : Fin k) : SuccessorFields.WordPort → Port k
  | .input => .input | .width => .width | .tmp => .tmp | .out => .pub i

private theorem inj (i : Fin k) : Function.Injective (onePort i) := by
  intro a b eq; cases a <;> cases b <;> first | rfl | cases eq

def one (i : Fin k) : FiniteRoutine (Port k) :=
  FiniteRoutine.ofStackCode SuccessorFields.wordCode (onePort i) .collect (fun q => decide (q = .done))

private theorem one_runs (i : Fin k) (s : Stacks (Port k)) (xs rest : List Bool)
    (hi : s .input = xs ++ rest) (hw : s .width = List.replicate xs.length true) (ht : s .tmp = []) :
    (one i).Runs (6*xs.length+2) s (Function.update (Function.update s .input rest) (.pub i) (xs ++ s (.pub i))) := by
  let small := s ∘ onePort i
  unfold one
  apply FiniteRoutine.runs_ofStackCode_framed (src := SuccessorFields.wordCode) (s := s) (inj i) (normal := fun q : SuccessorFields.Phase => decide (q = .done))
    (entry := .collect) (exit := .done) rfl rfl (fun q h => by have := of_decide_eq_true h; subst q; rfl)
    (SuccessorFields.word_runs small xs rest hi hw ht) (fun _ => rfl)
  · intro j; cases j <;> simp [small, onePort]
  · intro j hj
    have h1 := Ne.symm (hj .out)
    have h2 := Ne.symm (hj .input)
    change j ≠ Port.pub i at h1
    change j ≠ Port.input at h2
    simp [h1, h2]

def read : List (Fin k) → FiniteRoutine (Port k)
  | [] => .ret
  | i :: is => (one i).followedBy (read is)

private def loaded (s : Stacks (Port k)) (is : List (Fin k)) (pub : Fin k → Word w) (tail : List Bool) : Stacks (Port k)
  | .input => tail
  | .pub i => if i ∈ is then wordBits (pub i) ++ s (.pub i) else s (.pub i)
  | p => s p

private theorem read_runs (s : Stacks (Port k)) (is : List (Fin k)) (hd : is.Nodup) (pub : Fin k → Word w)
    (tail : List Bool) (hin : s .input = is.flatMap (wordBits ∘ pub) ++ tail)
    (hw : s .width = List.replicate w true) (ht : s .tmp = []) :
    (read is).Runs (is.length*(6*w+2)+1) s (loaded s is pub tail) := by
  induction is generalizing s with
  | nil =>
    have hl : loaded s [] pub tail = s := by funext p; cases p <;> simp_all [loaded]
    rw [hl, List.length_nil, Nat.zero_mul, Nat.zero_add]; exact Routine.runs_ret s
  | cons i is ih =>
    let rest := is.flatMap (wordBits ∘ pub) ++ tail
    let mid := Function.update (Function.update s .input rest) (.pub i) (wordBits (pub i) ++ s (.pub i))
    have step : (one i).Runs (6*w+2) s mid := by
      simpa only [length_wordBits] using one_runs i s (wordBits (pub i)) rest
        (by simpa only [List.flatMap_cons, List.append_assoc, Function.comp_apply, rest] using hin)
        (by simpa using hw) ht
    have next := ih mid hd.of_cons (by simp [mid, rest]) (by simpa [mid] using hw) (by simpa [mid] using ht)
    have hl : loaded mid is pub tail = loaded s (i :: is) pub tail := by
      funext p
      cases p with
      | pub j => by_cases e : j = i <;> simp [loaded, mid, e, hd.notMem]
      | input | width | tmp => simp [loaded, mid]
    rw [hl] at next
    simpa only [read, List.length_cons, Nat.succ_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      using step.followedBy next

/-- Fixed table for the `k` public register operands of a RAM template. -/
def program (k : ℕ) : FiniteRoutine (Port k) := read (List.finRange k)

/-- Actual public-word bytes embedded in the processor literal. -/
def bytes (pub : Fin k → Word w) : List Bool := (List.finRange k).flatMap (wordBits ∘ pub)

theorem bytes_length (pub : Fin k → Word w) : (bytes pub).length = k*w := by
  simp [bytes, List.length_flatMap, List.map_const', Function.comp_def]

/-- The decoder fills all initially empty public registers with the literal word values. -/
theorem runs (s : Stacks (Port k)) (pub : Fin k → Word w) (tail : List Bool)
    (hin : s .input = bytes pub ++ tail) (hw : s .width = List.replicate w true) (ht : s .tmp = [])
    (empty : ∀ i, s (.pub i) = []) :
    let out : Stacks (Port k) := fun | .input => tail | .pub i => wordBits (pub i) | p => s p
    (program k).Runs (k*(6*w+2)+1) s out := by
  have h := read_runs s (List.finRange k) (List.nodup_finRange k) pub tail hin hw ht
  intro out
  have eq : loaded s (List.finRange k) pub tail = out := by
    funext p
    cases p <;> simp [out, loaded, empty]
  rw [← eq]
  simpa only [program, List.length_finRange] using h

end TeamPublicWords

end BorderVNP
end Computability
end OAI
end
end

-- CLEAN MODULE OAI.Compact.P035
section


-- ORIGINAL MODULE OAI.Fused.B0209x4
section


-- SOURCE OAI.Computability.BorderVNP.ShortenStaticRowsOccupancy
section
/-!
# Occupancy of the static hook and retained rectangles

A charged, matched-prefix band occupies both hook rows. Every other band
occupies its retained row. A hook's seed is recovered from the original
bin by the inverse public direction permutation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows

open Crossing SeedIntervals CombiningStep
open scoped Classical

variable {D m : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} {K : Type*} [Field K]
variable (e : PaidIdentity K D m) (p : Pack D P bits K)
variable {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)

omit [Field K] [Fintype A] in
/-- Matched-prefix rows at the actual permuted source bin have one unique recovered seed. -/
theorem prefix_mem_iff (a : A) (d : Fin D) (c : p.layout.Edge) :
    (c, some (d,true)) ∈ (partition p.layout bin perm m).part a ↔ bin c = some (perm d a) := by
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2.2
  · exact fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,h⟩

omit [Field K] in
/-- The hook rectangle is occupied exactly for a direction prefix of a charged old cable. -/
theorem selected_iff (c : p.layout.Edge) (b : Band D) :
    (c,b) ∈ (partition p.layout bin perm m).selected ↔
      (bin c).isSome = true ∧ ∃ d : Fin D, b = some (d,true) := by
  constructor
  · intro h
    let t := partition p.layout bin perm m
    obtain ⟨⟨a,v⟩,he⟩ := t.edgeIndex.surjective ⟨(c,b),h⟩
    have hv : v.val = (c,b) := congrArg Subtype.val he
    have ha : (c,b) ∈ t.part a := hv ▸ v.property
    obtain ⟨hb,hc⟩ := (Finset.mem_filter.mp ha).2
    exact ⟨by rw [hc]; rfl, ⟨direction b,hb⟩⟩
  · rintro ⟨hc,d,rfl⟩
    cases h : bin c with
    | none => simp [h] at hc
    | some x =>
      let t := partition p.layout bin perm m
      have hs : (c, some (d,true)) ∈ t.part ((perm d).symm x) :=
        (prefix_mem_iff (m := m) p bin perm _ _ _).mpr (by rw [Equiv.apply_symm_apply]; exact h)
      exact (t.includeEdge _ ⟨(c,some (d,true)),hs⟩).property

omit [Field K] [Fintype A] in
private theorem prefix_preimage (a : A) (c : ↥((partition p.layout bin perm m).part a)) :
    ∃ (d : Fin D) (u : {u : p.layout.Edge // bin u = some (perm d a)}),
      (prefixEdge p.layout bin perm m a d u).val = c := by
  let d := direction c.val.2
  let u : {u : p.layout.Edge // bin u = some (perm d a)} := ⟨c.val.1, bin_selected p.layout bin perm m c⟩
  refine ⟨d,u,Subtype.ext ?_⟩
  change (c.val.1, some (d,true)) = c.val
  exact Prod.ext rfl (Finset.mem_filter.mp c.property).2.1.symm

/-- The explicit named hook rows exhaust the actual cut ports of the sewn graph. -/
theorem hook_exhaustive (u : (layout p.layout bin perm m).CutPorts (partition p.layout bin perm m).selected) :
    ∃ (a : A) (d : Fin D) (c : {c : p.layout.Edge // bin c = some (perm d a)}) (source : Bool),
      seedHook e p bin perm a d c source = Sum.inl u := by
  let t := partition p.layout bin perm m
  obtain ⟨⟨a,s⟩,hs⟩ := t.portIndex.surjective u
  cases s with
  | inl c =>
    obtain ⟨d,v,h⟩ := prefix_preimage p bin perm a c
    refine ⟨a,d,v,true,?_⟩
    change Sum.inl (t.includePort a (.inl (prefixEdge p.layout bin perm m a d v).val)) = Sum.inl u
    rw [h]
    exact congrArg Sum.inl hs
  | inr c =>
    obtain ⟨d,v,h⟩ := prefix_preimage p bin perm a c
    refine ⟨a,d,v,false,?_⟩
    change Sum.inl (t.includePort a (.inr (prefixEdge p.layout bin perm m a d v).val)) = Sum.inl u
    rw [h]
    exact congrArg Sum.inl hs

/-- The row number of a physical edge is identical in any two histogram branches. -/
theorem same_histogram_rows {nEdges nSeeds : ℕ} (old : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q r : Counts e p bin perm)
    (c : EdgeShape e p bin perm) :
    outputRows e p bin perm positive first q old seed c = outputRows e p bin perm positive first r old seed c := rfl

end Shortening.StaticRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenHookStaging
section
/-!
# Staging a cut hook separately at its two physical ends

Each incident cell ties its staging slice to the word of the physical hook.
The old end uses original-cable ordinals; the inserted end uses the common
crossing ordinals. The two records can therefore be evaluated in different
cell banks, with the hook itself carrying their shared cable word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing CellSparse

/-- Tie the appropriate staging slice to the actual cable word at one end of a physical hook. -/
def CutDescriptor.hookRow (d : CutDescriptor) (oldEnd : Bool) (copies : ℕ) (stage wire : Port) : Record :=
  .equal copies d.span (if oldEnd then d.oldPort stage else d.terminalPort stage) wire

/-- Semantic equality tested by a repeated slice-to-wire record in one cell bank. -/
def CutDescriptor.hookEq (d : CutDescriptor) (oldEnd : Bool) (copies : ℕ) (stage wire : Port)
    (bank : ℕ → Bool) : Prop :=
  ∀ copy < copies, ∀ i < d.span,
    bank ((if oldEnd then d.oldPort stage else d.terminalPort stage).atBit copy i) =
      bank (wire.atBit copy i)

variable {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (m : ℕ)
variable (binName : A → ℕ) (positive : N.Edge → Bool) (a : A) (d : Fin D)
variable (e : {e : N.Edge // bin e = some (perm d a)})

/-- At the retained site, the sparse local equality record ties exactly the original cable
positions to their corresponding lanes of the hook word. -/
theorem oldHookEq_iff (copies : ℕ) (stage wire : Port) (bank : ℕ → Bool) :
    (descriptor N bin perm m binName e (some (d,true))).hookEq true copies stage wire bank ↔
      ∀ copy < copies, ∀ k : Fin ((layout N bin perm m).width (e.val,some (d,true))),
        bank (stage.atBit copy (N.bandOrder (label N bin perm m) e.val (some (d,true)) k).val.val) =
          bank (wire.atBit copy k.val) := by
  have hw := descriptor_width N bin perm m binName e (some (d,true))
  constructor
  · intro h copy hc k
    exact (congrArg bank (oldPort_atBit N bin perm m binName e (some (d,true)) stage copy k)).symm.trans
      (h copy hc k.val (k.isLt.trans_eq hw))
  · intro h copy hc i hi
    let k : Fin ((layout N bin perm m).width (e.val,some (d,true))) := ⟨i, hi.trans_eq hw.symm⟩
    exact (congrArg bank (oldPort_atBit N bin perm m binName e (some (d,true)) stage copy k)).trans (h copy hc k)

/-- At the inserted site, the local equality record uses the exact bundle ordinals of the
same hook. The orientation flag changes which terminal's staging area is supplied. -/
theorem terminalHookEq_iff (copies : ℕ) (stage wire : Port) (bank : ℕ → Bool) :
    (descriptor N bin perm m binName e (some (d,true))).hookEq false copies stage wire bank ↔
      ∀ copy < copies, ∀ k : Fin ((layout N bin perm m).width (e.val,some (d,true))),
        bank (stage.atBit copy ((bundle N bin perm m positive a).order d ⟨prefixEdge N bin perm m a d e,k⟩).val) =
          bank (wire.atBit copy k.val) := by
  have hw := descriptor_width N bin perm m binName e (some (d,true))
  constructor
  · intro h copy hc k
    exact (congrArg bank (terminalPort_atBit N bin perm m binName positive a d e stage copy k)).symm.trans
      (h copy hc k.val (k.isLt.trans_eq hw))
  · intro h copy hc i hi
    let k : Fin ((layout N bin perm m).width (e.val,some (d,true))) := ⟨i, hi.trans_eq hw.symm⟩
    exact (congrArg bank (terminalPort_atBit N bin perm m binName positive a d e stage copy k)).trans (h copy hc k)

/-- Across all the interval records of one original cable, there is exactly one possible
staged old word for any given collection of physical band words. Empty bands need no bits. -/
theorem unique_oldStage (old : N.Edge)
    (read : ∀ b : Band D, Fin ((layout N bin perm m).width (old,b)) → Bool) :
    ∃! stage : Fin (N.width old) → Bool, ∀ b (k : Fin ((layout N bin perm m).width (old,b))),
      stage (N.bandOrder (label N bin perm m) old b k).val = read b k := by
  let E := N.bandIndex (label N bin perm m) old
  let get := fun q : Σ b : Band D, Fin ((layout N bin perm m).width (old,b)) => read q.1 q.2
  refine ⟨fun k => get (E.symm k),?_,?_⟩
  · intro b k
    exact congrArg get (E.symm_apply_apply ⟨b,k⟩)
  · intro stage hs
    funext k
    obtain ⟨⟨b,i⟩,rfl⟩ := E.surjective k
    exact (hs b i).trans (congrArg get (E.symm_apply_apply ⟨b,i⟩)).symm

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamMemoryCallback
section


/-! # Physical preparation and completion of an ordinary RAM probe

The processor stages the address before changing a load destination, including when the two
registers coincide. It guesses one full previous word, writes the previous and resulting
words to the shared sort buffer, and installs the result of a load. A store's previous word
is guessed and checked exactly like that of a load.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamMemoryCallback

open VPVNP RAMTape BurstRAM RAMSerialization TeamPrivateFragment TeamProbeEmit

variable {r k w H : ℕ}

/-- Register operands of an ordinary shared-memory instruction. -/
inductive Op (r : ℕ) where
  | load (dst address : Fin r)
  | store (address src : Fin r)
  deriving DecidableEq, Fintype

/-- Register whose original word addresses the external probe. -/
def Op.addr : Op r → Fin r | .load _ a | .store a _ => a

/-- The register file, physical paired-probe buffer, probe tick, and reusable copy scratch. -/
abbrev Port (r k : ℕ) := ISA.Port r k ⊕ TeamProbeEmit.Port ⊕ Bool

abbrev isa (p : ISA.Port r k) : Port r k := .inl p
abbrev emit (p : TeamProbeEmit.Port) : Port r k := .inr (.inl p)
abbrev word (p : Operand) : Port r k := emit (.operand p)
abbrev tick : Port r k := .inr (.inr false)
abbrev temp : Port r k := .inr (.inr true)

def src (op : Op r) : Port r k :=
  match op with | .load .. => word .before | .store _ reg => isa (.reg reg)

/-- Original register and tick values and a possibly reused probe buffer. -/
structure Ready (hw : 2 ≤ w+1) (H : ℕ) (pub : Fin k → Word w) (reg : Fin r → Word w)
    (t : Word w) (rs : List (WordRecord (w+1))) (s : Stacks (Port r k)) : Prop where
  /-- Register, public, and arithmetic work ports form a clean instruction boundary. -/
  registers : s ∘ isa = ISA.bank pub 0 reg []
  /-- Tick of the probe, starting at one in the global run. -/
  time : s tick = BurstRAM.wordBits t
  /-- Scratch used by copies and the binary guess is blank. -/
  tmp : s temp = []
  /-- Reused operand ports hold at most one logical word apiece. -/
  short : ∀ i, (s (word i)).length ≤ w
  /-- The scratch of the widening routine is blank. -/
  scratch : s (emit .temp) = []
  /-- All reused widened words fit the sorting width. -/
  lifted : ∀ i, (s (emit (.lifted i))).length ≤ w+1
  /-- Existing record prefix and remaining physical capacity. -/
  buffer : RecordBuffer.Holds hw H rs (s ∘ emit ∘ TeamProbeEmit.Port.buffer)
  /-- The five reusable serialization words fit the physical width. -/
  fields : ∀ j, (s (emit (.buffer (.field j)))).length ≤ w+1

def pre (op : Op r) : FiniteRoutine (Port r k) :=
  ((TeamWords.assign (isa (.reg op.addr)) (word .address) temp).followedBy
    (TeamWords.assign tick (word .tick) temp)).followedBy (SliceArithmetic.CallClear.clear (word .before))

def begun (s : Stacks (Port r k)) (op : Op r) : Stacks (Port r k) :=
  Function.update (Function.update (Function.update s (word .address) (s (isa (.reg op.addr)))) (word .tick)
    (s tick)) (word .before) []

private theorem pre_runs {hw : 2 ≤ w+1} {pub : Fin k → Word w} {reg : Fin r → Word w} {t : Word w}
    {rs : List (WordRecord (w+1))} {s : Stacks (Port r k)} (op : Op r) (ready : Ready hw H pub reg t rs s) :
    ∃ n ≤ 13*w+7, (pre op).Runs n s (begun s op) := by
  let mid := Function.update s (word .address) (s (isa (.reg op.addr)))
  let next := Function.update mid (word .tick) (s tick)
  have h1 := TeamWords.assign_runs (isa (.reg op.addr)) (word .address) temp (by simp) (by simp)
    (by simp) s ready.tmp
  have h2 := TeamWords.assign_runs tick (word .tick) temp (by simp) (by simp) (by simp) mid
    (by simpa [mid] using ready.tmp)
  have h3 := SliceArithmetic.CallClear.clear_runs (word .before) next
  have hreg : s (isa (.reg op.addr)) = BurstRAM.wordBits (reg op.addr) := congrFun ready.registers _
  simp only [mid, Function.update_of_ne (show tick ≠ (word .address : Port r k) by simp)] at h2
  refine ⟨_, ?_, (h1.followedBy h2).followedBy h3⟩
  have ha := ready.short .address; have ht := ready.short .tick; have hb := ready.short .before
  simp [mid, next, hreg, ready.time]; omega

/-- Words in the RAM probe, including the previous word on a store. -/
def operands (op : Op r) (reg : Fin r → Word w) (t old : Word w) : Operand → Word w
  | .address => reg op.addr | .tick => t | .before => old
  | .after => match op with | .load .. => old | .store _ i => reg i

/-- Architectural register update after the memory probe. -/
def registers (op : Op r) (reg : Fin r → Word w) (old : Word w) : Fin r → Word w :=
  match op with | .load dst _ => Function.update reg dst old | .store .. => reg

/-- The two physical slots to append, on the widened sorter wires. -/
def pair (op : Op r) (reg : Fin r → Word w) (t old : Word w) : List (WordRecord (w+1)) :=
  let z := operands op reg t old
  TeamTapeSorting.wordPair (widenRecord (probe z)) (probeFits z)

def setResult (op : Op r) : FiniteRoutine (Port r k) :=
  match op with | .load dst _ => TeamWords.assign (word .before) (isa (.reg dst)) temp | .store .. => .ret

def post (op : Op r) : FiniteRoutine (Port r k) :=
  ((TeamWords.assign (src op) (word .after) temp).followedBy (TeamProbeEmit.program.onPorts emit)).followedBy
    (setResult op)

abbrev guessed (s : Stacks (Port r k)) (op : Op r) (old : Word w) :=
  Function.update (begun s op) (word .before) (BurstRAM.wordBits old)

private theorem emit_inj : Function.Injective (emit : TeamProbeEmit.Port → Port r k) :=
  Sum.inr_injective.comp Sum.inl_injective

private theorem post_runs {hw : 2 ≤ w+1} {pub : Fin k → Word w} {reg : Fin r → Word w} {t : Word w}
    {rs : List (WordRecord (w+1))} {s : Stacks (Port r k)} (op : Op r) (old : Word w)
    (ready : Ready hw H pub reg t rs s) (free : rs.length+2 ≤ 4*H) :
    ∃ n out, n ≤ 167*w+215 ∧ (post op).Runs n (guessed s op old) out ∧
      Ready hw H pub (registers op reg old) t (rs++pair op reg t old) out := by
  let g := guessed s op old
  let z := operands op reg t old
  let staged := Function.update g (word .after) (g (src op))
  have hgReg (i) : g (isa (.reg i)) = BurstRAM.wordBits (reg i) := by
    exact congrFun ready.registers _
  have hsrc : g (src op) = BurstRAM.wordBits (z .after) := by
    cases op with
    | load d a => simp [g, guessed, src, z, operands]
    | store a i => exact hgReg i
  have tmpG : g temp = [] := ready.tmp
  have prepare := TeamWords.assign_runs (src op) (word .after) temp (by cases op <;> simp [src])
    (by cases op <;> simp [src]) (by simp) g tmpG
  have regStage : staged ∘ isa = ISA.bank pub 0 reg [] := ready.registers
  have hs : Staged hw H z rs (staged ∘ emit) := by
    refine ⟨?_,ready.scratch,ready.lifted,ready.buffer,ready.fields⟩
    intro i
    cases i with
    | address => exact congrFun ready.registers _
    | tick => exact ready.time
    | before => simp [staged, g, guessed, operands, z, emit, word]
    | after => simpa [staged, emit, word] using hsrc
  obtain ⟨em, small, he, emitRun, hend⟩ := TeamProbeEmit.runs hs free
  let v := installStacks emit staged small
  have hv : v ∘ emit = small := funext fun p => installStacks_at emit_inj staged small p
  have outside (p : ISA.Port r k) : v (isa p) = staged (isa p) := installStacks_outside _ _ (by simp [emit, isa])
  have outsideAux (p : Bool) : v (.inr (.inr p)) = staged (.inr (.inr p)) := installStacks_outside _ _ (by simp [emit])
  have rt := TeamProbeEmit.program.runs_onPorts emit_inj staged emitRun
  rw [installStacks_eq emit_inj staged (staged ∘ emit) (fun _ => rfl)] at rt
  have vregs : v ∘ isa = ISA.bank pub 0 reg [] := (funext outside).trans regStage
  have postV : Ready hw H pub reg t (rs++pair op reg t old) v := by
    rw [← hv] at hend
    exact ⟨vregs,(outsideAux false).trans ready.time,(outsideAux true).trans ready.tmp,
      fun i => by rw [show v (word i) = BurstRAM.wordBits (z i) from hend.operands i, length_wordBits],
      hend.scratch,hend.work,hend.buffer,hend.fields⟩
  have hl := ready.short .after
  have hlen : (g (word .after)).length ≤ w := hl
  have before : v (word .before) = BurstRAM.wordBits old := (congrFun hv _).trans (hend.operands .before)
  cases op with
  | store a i =>
    refine ⟨_,v,?_,(prepare.followedBy rt).followedBy (Routine.runs_ret v),postV⟩
    rw [hsrc, length_wordBits]; omega
  | load dst a =>
    let final := Function.update v (isa (.reg dst)) (BurstRAM.wordBits old)
    have update := TeamWords.assign_runs (word .before) (isa (.reg dst)) temp (by simp) (by simp) (by simp) v postV.tmp
    rw [before] at update
    have dval : v (isa (.reg dst)) = BurstRAM.wordBits (reg dst) := congrFun vregs _
    refine ⟨_,final,?_,(prepare.followedBy rt).followedBy update,?_,postV.time,postV.tmp,postV.short,
      postV.scratch,postV.lifted,postV.buffer,postV.fields⟩
    · rw [dval, hsrc, length_wordBits, length_wordBits, length_wordBits]; omega
    · rw [registers, ← ISA.bank_updateReg]
      funext p; by_cases eq : p = .reg dst <;> simp [final, eq, isa, ← vregs]

/-- Embedded stack labels of one complete ordinary load or store. -/
inductive Label (k : ℕ) (op : Op r) where
  | setup (q : (pre (k := k) op).State)
  | guess (q : TeamGuessWord.State)
  | finish (q : (post (k := k) op).State)
  | done
  deriving Fintype

def guessPort : TeamGuessWord.Port → Port r k
  | .width => word .address | .saved => temp | .out => word .before

private theorem guess_inj : Function.Injective (guessPort (r := r) (k := k)) := by
  intro p q eq; cases p <;> cases q <;> simp_all [guessPort]

/-- Physical stack machine for one adaptive shared-memory load or store. -/
def code (op : Op r) : StackCode (Port r k) (Label k op)
  | .setup q => ((pre op).body.code q).rename id (fun z => z.elim (.guess .scan) Label.setup)
  | .guess .done => .goto (.finish (post op).body.entry)
  | .guess q => (TeamGuessWord.code q).rename guessPort Label.guess
  | .finish q => ((post op).body.code q).rename id (fun z => z.elim .done Label.finish)
  | .done => .halt true

/-- Entry point for the opcode controller before consuming any guessed old-word bits. -/
def entry (op : Op r) : Label k op := .setup (pre op).body.entry

/-- The real stack machine takes exactly one spelling of the previous word, appends both
physical records, preserves the continuation bits and commits the advertised registers.
The bound includes every instruction of staging, guessing, emission and register writeback. -/
theorem run {hw : 2 ≤ w+1} {pub : Fin k → Word w} {reg : Fin r → Word w} {t : Word w}
    {rs : List (WordRecord (w+1))} {s : Stacks (Port r k)} (op : Op r) (old : Word w) (suffix : List Bool)
    (ready : Ready hw H pub reg t rs s) (free : rs.length+2 ≤ 4*H) :
    ∃ n out, n ≤ 186*w+225 ∧ StackRuns (replay (code op)) n (entry op, (BurstRAM.wordBits old).reverse ++ suffix) s
      (.done,suffix) out ∧ Ready hw H pub (registers op reg old) t (rs++pair op reg t old) out := by
  obtain ⟨a, ha, preRun⟩ := pre_runs op ready
  have hpre := TeamLink.routine_id preRun (code op) Label.setup (.guess .scan) (fun _ => rfl)
  let mid := begun s op
  let bits := BurstRAM.wordBits (reg op.addr)
  have hreg : s (isa (.reg op.addr)) = bits := congrFun ready.registers _
  have hinit : installStacks guessPort mid (TeamGuessWord.bank bits [] []) = mid := by
    apply installStacks_eq guess_inj
    intro p
    cases p <;> simp [mid, begun, guessPort, TeamGuessWord.bank, ready.tmp, hreg]
  have hout : installStacks guessPort mid (TeamGuessWord.bank bits [] (BurstRAM.wordBits old)) = guessed s op old := by
    apply installStacks_frame guess_inj
    · intro p; cases p <;> simp [guessed, begun, guessPort, TeamGuessWord.bank, ready.tmp, hreg]
    · intro p hp
      have ho := Ne.symm (hp .out)
      change p ≠ word .before at ho
      simp [guessed, ho, mid]
  have hguess := TeamGuessWord.replay_runs (code op) guessPort guess_inj Label.guess mid
    (fun q h => by cases q <;> first | rfl | contradiction) bits (BurstRAM.wordBits old) suffix
    (by simp [bits])
  rw [hinit, hout, show bits.length = w from length_wordBits _] at hguess
  have hg : StackRuns (replay (code op)) 1 (.guess .done, suffix) (guessed s op old)
      (.finish (post op).body.entry, suffix) (guessed s op old) := .cons (.goto rfl) (.nil ..)
  obtain ⟨b,out,hb,postRun,houtReady⟩ := post_runs op old ready free
  have hpost := TeamLink.routine_id postRun (code op) Label.finish .done (fun _ => rfl)
  refine ⟨_,out,?_,(((replay_segment hpre _).trans hguess).trans hg).trans (replay_segment hpost suffix),houtReady⟩
  omega

end TeamMemoryCallback

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSitePorts
section


/-! # Physical ports shared by one processor's instruction loop

Every memory callback and every private burst appends to the same physical record
buffer. Private calls receive the burst reader's own input stack. Ordinary loads,
stores and calls use the timestamp supplied by the real clock guard.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape BurstRAM

variable {r k m g d : ℕ}

/-- Persistent registers, the shared record emitter, and disjoint private scratch. -/
inductive Port (r k d : ℕ) where
  | clock (p : TeamLocalClock.Port r k)
  | burst (p : TeamBurstProbeStep.Port)
  | guard (p : TeamBurstGuard.Port)
  | high | privateTemp
  | track (p : TeamPrivateTape.Port d)
  deriving DecidableEq, Fintype

/-- The emitter used by ordinary and consecutive memory probes. -/
abbrev probe (p : TeamProbeEmit.Port) : Port r k d := .burst (.probe p)

/-- The adaptive RAM's word-register bank, shared with the clocked dispatcher. -/
abbrev isa (p : ISA.Port r k) : Port r k d := .clock (.isa p)

/-- Wire a load or store to the actual registers, cumulative timestamp and record buffer. -/
def memory : TeamMemoryCallback.Port r k → Port r k d
  | .inl p => isa p
  | .inr (.inl p) => probe p
  | .inr (.inr false) => .clock .stamp
  | .inr (.inr true) => .clock .copyScratch

/-- The ordinary callback's distinct named ports have distinct physical locations. -/
theorem memory_injective : Function.Injective (memory (r := r) (k := k) (d := d)) := by
  rintro (p | p | b) (q | q | c) h <;>
    first | cases b <;> cases c <;> simp_all [memory] | cases b <;> simp_all [memory] |
      cases c <;> simp_all [memory] | simp_all [memory]

/-- The native private input is the bit string physically assembled by the burst.
The tape workspaces and the loader's reversal scratch are inaccessible to ordinary RAM opcodes. -/
def privateTape : TeamPrivateInput.NativePort m g → Port r k (m*g)
  | .inl false => .burst .privateInput
  | .inl true => .privateTemp
  | .inr p => .track p

/-- The loader and native machine use pairwise distinct physical ports. -/
theorem privateTape_injective : Function.Injective (privateTape (r := r) (k := k) (m := m) (g := g)) := by
  rintro (b | p) (c | q) h <;>
    first | cases b <;> cases c <;> simp_all [privateTape] | cases b <;> simp_all [privateTape] |
      cases c <;> simp_all [privateTape] | simp_all [privateTape]

/-- Lift the actual prepared-register and countdown execution into the shared site bank.
It leaves the probe buffer and all private data exactly as it found them. -/
theorem clock_step {w p m : ℕ} (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (block left elapsed max : Word w)
    (safe : elapsed.val+left.val < 2^w) (base : Stacks (Port r k d))
    (hc : base ∘ Port.clock = TeamLocalClock.bank pub s block left elapsed max) :
    let x := TeamLocalClock.Loop.result P pub s block left elapsed max
    ∃ n ≤ 1050*(w+1)^2, StackRuns (fun q => (TeamLocalClock.Loop.rows P q).rename Port.clock id) n
      (.enter s.pc) base (.exit x.1) (installStacks Port.clock base x.2) := by
  intro x
  obtain ⟨n, hn, h⟩ := TeamLocalClock.Loop.step P pub s block left elapsed max safe
  refine ⟨n, hn, ?_⟩
  have lift := h.lift Port.clock (fun _ _ he => Port.clock.inj he) id base
    (target := fun q => (TeamLocalClock.Loop.rows P q).rename Port.clock id) (fun _ _ => rfl)
  have he := installStacks_eq (fun _ _ he => Port.clock.inj he) base
    (TeamLocalClock.bank pub s block left elapsed max) (congrFun hc)
  simpa only [id_eq, he] using lift

end TeamSite

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0210x2
section


-- SOURCE OAI.Computability.BorderVNP.TeamSitePrivate
section
/-! # Private macro execution inside the signed processor

The same finite alphabet, entry, input tape and native transition table determine
the RAM's private evaluator and its physical bit-stack code. A private halt returns
one of the three signed weights after clearing every private tape.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape BurstRAM TeamPrivateTape TeamPrivateFragment TeamSiteChoices

variable {Q Γ : Type} {m g w r k : ℕ}

/-- A fixed native private subroutine. Its architecture and code are independent
of the input length, the processor count and the clock. -/
structure Macro (Q Γ : Type) (m g : ℕ) where
  /-- Encoding of symbols on synchronized bit tracks. -/
  alphabet : Alphabet Γ g
  /-- Native symbol for each input bit. -/
  digit : Bool → Γ
  /-- Tape receiving the consecutive RAM words. -/
  inputTape : Fin m
  /-- Native program with deterministic transitions, private guesses and signed halts. -/
  table : TapeTable Q Γ m
  /-- Initial control state. -/
  start : Q

/-- Private initial tapes built from the actual values read by the burst. -/
def Macro.initial (M : Macro Q Γ m g) (vs : List (Word w)) : Fin (m*g) → Track :=
  tracks M.alphabet (input M.alphabet.blank M.digit M.inputTape (TeamPrivateCall.inputBits vs))

/-- The native evaluator used in the outer RAM's instruction semantics. -/
noncomputable def Macro.eval (M : Macro Q Γ m g) (fuel : ℕ) (vs : List (Word w)) (bits : List Bool) :
    Option TeamRAM.Sign :=
  (TeamPrivateCall.evaluate (trackTable M.alphabet M.table) fuel M.start (M.initial vs) bits).map
    (fun z => TeamPrivateCall.sign z.1)

/-- A signed RAM result uses exactly the bits on a bounded native path. -/
theorem Macro.eval_iff (M : Macro Q Γ m g) (fuel : ℕ) (vs : List (Word w)) (bits : List Bool)
    (result : TeamRAM.Sign) :
    M.eval fuel vs bits = some result ↔
      ∃ n < fuel, ∃ out u, Run (trackTable M.alphabet M.table) n M.start (M.initial vs) bits out u ∧
        TeamPrivateCall.sign out = result := by
  constructor
  · intro h
    obtain ⟨⟨out,u⟩, hn, hs⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨n,hf,run⟩ := TeamPrivateCall.evaluate_spec hn
    exact ⟨n,hf,out,u,run,hs⟩
  · rintro ⟨n, hf, out, u, run, h⟩
    simp [Macro.eval, TeamPrivateCall.evaluate_of_run run hf, h]

/-- The actual private machine reaches a native halt on every branch within the
given number of native clock checks. -/
def Macro.bounded (M : Macro Q Γ m g) (fuel : ℕ) (vs : List (Word w)) : Prop :=
  TeamPrivateValue.TapeStops M.table M.alphabet.blank fuel M.start
    (input M.alphabet.blank M.digit M.inputTape (TeamPrivateCall.inputBits vs))

/-- All possible private prefixes come from the native program even when its
fresh branch supply is chosen after all RAM probe guesses. -/
theorem Macro.prefix_run (M : Macro Q Γ m g) {fuel : ℕ} (vs : List (Word w))
    (bound : M.bounded fuel vs) (s : Supply) :
    ∃ a n, a ≤ n ∧ n < fuel ∧ ∃ out u, Run (trackTable M.alphabet M.table) n M.start
      (M.initial vs) (takeBits s a) out u ∧ M.eval fuel vs (takeBits s a) = some (TeamPrivateCall.sign out) := by
  obtain ⟨a,n,ha,hn,out,u,run⟩ := private_prefix (P := trackTable M.alphabet M.table)
    ((TeamPrivateValue.track_stops_iff _ _ _ _ _).2 bound) s
  exact ⟨a,n,ha,hn,out,u,run,(M.eval_iff ..).2 ⟨n,hn,out,u,run,rfl⟩⟩

/-- Native macro compiler wired directly to the site burst input and its private scratch. -/
noncomputable def Macro.rows (M : Macro Q Γ m g) :
    StackCode (Port r k (m*g)) (TeamPrivateCompiler.Control Q m g) :=
  fun q => (TeamPrivateCompiler.code M.alphabet M.digit M.inputTape M.table M.start q).rename privateTape id

/-- Replaying the real call in the site bank consumes exactly its own native choices.
Only the private workspace is erased, so the outer program and the already emitted
probe records survive the return. -/
theorem Macro.run (M : Macro Q Γ m g) (vs : List (Word w)) {n choices out u}
    (h : Run (trackTable M.alphabet M.table) n M.start (M.initial vs) choices out u)
    (rest : List Bool) (base : Stacks (Port r k (m*g)))
    (ready : base ∘ privateTape = TeamPrivateInput.initial (TeamPrivateCall.inputBits vs)) :
    ∃ t ≤ (2*g+4)*(vs.length*w) + n*(3*(m*g)+2) + 2*(m*g)+5,
      StackRuns (replay M.rows) t (.load .start, choices++rest) base (.result out,rest)
        (installStacks privateTape base (fun _ => [])) := by
  let bs := TeamPrivateCall.inputBits vs
  have src := TeamPrivateCompiler.run_input M.alphabet M.digit M.inputTape M.table M.start bs h rest
  have time := TeamPrivateCompiler.run_input_cost_le M.alphabet M.digit M.inputTape M.table M.start bs h
  have lift := TeamLink.replay_lift src M.rows privateTape privateTape_injective id base (fun _ _ => rfl)
  have he := installStacks_eq privateTape_injective base (TeamPrivateInput.initial bs) (congrFun ready)
  rw [show bs.length = vs.length*w from TeamPrivateCall.inputBits_length vs] at time
  exact ⟨_,time, by simpa only [id_eq, he] using lift⟩

end TeamSite

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamSiteTimedMacro
section
/-! # Timed private macro calls on the physically gathered RAM words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Macro

open VPVNP.RAMTape VPVNP.BurstRAM TeamPrivateTape TeamPrivateFragment TeamSiteChoices
open TeamPrivateTimeout TeamPrivateCall

variable {Q Γ : Type} {m g w : ℕ} (M : TeamSite.Macro Q Γ m g) (mark : Γ)

/-- The true symbol tapes loaded from the burst, extended by the independently
prepared unary meter on tape zero. -/
def timedSymbols (n : ℕ) (vs : List (Word w)) :=
  timedTapes M.alphabet.blank mark [] n
    (input M.alphabet.blank M.digit M.inputTape (inputBits vs))

/-- The private tracks after data loading and trusted timer installation. -/
noncomputable def timedInitial (n : ℕ) (vs : List (Word w)) :=
  tracks M.alphabet (M.timedSymbols mark n vs)

/-- The transition table in the actual native bit-track control. -/
noncomputable def timedTable :=
  trackTable M.alphabet (TeamPrivateTimeout.table M.alphabet.blank mark M.table)

/-- Signed result of the native timed call, with the exact private path bits. -/
noncomputable def timedEval (n : ℕ) (vs : List (Word w)) (bits : List Bool) : Option TeamRAM.Sign :=
  (evaluate (M.timedTable mark) (n+1) M.start (M.timedInitial mark n vs) bits).map (fun z => sign z.1)

/-- Uniform clock for all bit tracks on every burst, even a malformed one. -/
theorem timedStops (hmark : M.alphabet.blank ≠ mark) (n : ℕ) (vs : List (Word w)) :
    TeamPrivateValue.Stops (M.timedTable mark) (n+1) M.start (M.timedInitial mark n vs) :=
  (TeamPrivateValue.track_stops_iff ..).2 (stops M.alphabet.blank mark M.table hmark n M.start [] _)

/-- On a bounded original call the timed code gives precisely the same result
for every string, including zero paths and surplus unused bits. -/
theorem timedEval_eq (n : ℕ) (vs : List (Word w)) (bits : List Bool)
    (bound : M.bounded (n+1) vs) : M.timedEval mark n vs bits = M.eval (n+1) vs bits := by
  have timed := symbolEval_tracks M.alphabet (TeamPrivateTimeout.table M.alphabet.blank mark M.table) (n+1)
    M.start (M.timedSymbols mark n vs) bits
  let ts := input M.alphabet.blank M.digit M.inputTape (inputBits vs)
  have raw := symbolEval_tracks M.alphabet M.table (n+1) M.start ts bits
  have eq := timed.trans ((symbolEval_at_stops M.alphabet.blank mark M.table n M.start [] ts bits bound).trans raw.symm)
  simpa only [Option.map_map,Function.comp_def,Macro.timedEval,Macro.eval,timedTable,timedInitial,
    Macro.initial,ts] using congrArg (Option.map sign) eq

/-- Every infinite branch supply yields a native prefix spelling by
the original transition table and the true per-call clock. The witness also
covers the zero path generated by an expired meter. -/
theorem timed_prefix_run (hmark : M.alphabet.blank ≠ mark) (n : ℕ) (vs : List (Word w)) (s : Supply) :
    ∃ a t, a ≤ t ∧ t < n+1 ∧ ∃ out u, Run (M.timedTable mark) t M.start (M.timedInitial mark n vs)
      (takeBits s a) out u ∧ M.timedEval mark n vs (takeBits s a) = some (sign out) := by
  obtain ⟨a,t,hat,ht,out,u,hr⟩ := private_prefix (M.timedStops mark hmark n vs) s
  refine ⟨a,t,hat,ht,out,u,hr,?_⟩
  simp [timedEval,evaluate_of_run hr ht]

end TeamSite.Macro

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamSiteTimedReplay
section
/-! # Exact RAM path spellings for the fixed timed private table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Macro

open VPVNP.BurstRAM TeamPrivateTape TeamPrivateCall TeamPrivateFragment TeamPrivateTimeout
variable {Q Γ : Type} {m g w : ℕ} (M : TeamSite.Macro Q Γ m g) (mark : Γ)

/-- Exact bounded physical paths witnessing all three return weights on an arbitrary burst. -/
theorem timedEval_iff (N : ℕ) (vs : List (Word w)) (bits : List Bool) (s : TeamRAM.Sign) :
    M.timedEval mark N vs bits = some s ↔ ∃ n ≤ N, ∃ out u,
      Run (M.timedTable mark) n M.start (M.timedInitial mark N vs) bits out u ∧ sign out = s := by
  constructor
  · intro h
    obtain ⟨⟨out,u⟩, hval, hout⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨n, hn, hr⟩ := evaluate_spec hval
    exact ⟨n,by omega,out,u,hr,hout⟩
  · rintro ⟨n,hn,out,u,hr,rfl⟩
    simp [timedEval,evaluate_of_run hr (Nat.lt_succ_of_le hn)]

private theorem sign_some_iff (z : Option (Option Bool)) (b : Bool) :
    z.map sign = some (sign (some b)) ↔ z.join = some b := by
  rcases z with _ | (_ | (_ | _)) <;> cases b <;> decide

/-- For each nonzero sign and every burst and choice string, the fixed timed program
recognizes exactly the original native paths with that sign. -/
theorem timedEval_signed (hmark : M.alphabet.blank ≠ mark) (N : ℕ) (vs : List (Word w))
    (bits : List Bool) (s : TeamRAM.Sign) (hs : s ≠ .zero) :
    M.timedEval mark N vs bits = some s ↔ M.eval (N+1) vs bits = some s := by
  let ts := input M.alphabet.blank M.digit M.inputTape (inputBits vs)
  let timed := symbolEval (TeamPrivateTimeout.table M.alphabet.blank mark M.table)
    M.alphabet.blank (N+1) M.start (M.timedSymbols mark N vs) bits
  let raw := symbolEval M.table M.alphabet.blank (N+1) M.start ts bits
  have ht : M.timedEval mark N vs bits = timed.map sign := by
    simpa only [timedEval,timedTable,timedInitial,timed,Option.map_map,Function.comp_def] using
      congrArg (Option.map sign) (symbolEval_tracks M.alphabet _ (N+1) M.start (M.timedSymbols mark N vs) bits)
  have hr : M.eval (N+1) vs bits = raw.map sign := by
    simpa only [Macro.eval,Macro.initial,raw,ts,Option.map_map,Function.comp_def] using
      congrArg (Option.map sign) (symbolEval_tracks M.alphabet M.table (N+1) M.start ts bits)
  have he : timed.join = raw.join := symbolEval_signed M.alphabet.blank mark M.table hmark N M.start [] ts bits
  obtain ⟨b, rfl⟩ : ∃ b, s = sign (some b) := by
    cases s with
    | plus => exact ⟨false,rfl⟩
    | minus => exact ⟨true,rfl⟩
    | zero => contradiction
  rw [ht,hr,sign_some_iff,sign_some_iff,he]

end TeamSite.Macro

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamContractionReplay
section
/-! # Finite dictionary of signed accepting stack witnesses

The dictionary contains only the exact consumed bits of a branch, with its actual terminal
sign. Distinct children of the same binary instruction keep different leading bits even
when their destinations and all subsequent tape contents agree. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.Replay

open VPVNP.RAMTape TeamPrivateFragment
open scoped BigOperators

variable {K Q : Type} [DecidableEq K]

def prepend (b : Bool) : (List Bool × Bool) ↪ List Bool × Bool where
  toFun p := (b :: p.1,p.2)
  inj' := by rintro ⟨x,s⟩ ⟨y,t⟩ h; simpa using h

private theorem branches_disjoint (l h : Finset (List Bool × Bool)) :
    Disjoint (l.map (prepend false)) (h.map (prepend true)) := by
  rw [Finset.disjoint_left]
  rintro _ hl hh
  obtain ⟨⟨xs,s⟩,_,rfl⟩ := Finset.mem_map.mp hl
  obtain ⟨⟨ys,t⟩,_,eq⟩ := Finset.mem_map.mp hh
  change (true::ys,t) = (false::xs,s) at eq
  simp at eq

private theorem mem_branch (b c : Bool) (bs : List Bool) (z : Bool) (l : Finset (List Bool × Bool)) :
    (c::bs,z) ∈ l.map (prepend b) ↔ b = c ∧ (bs,z) ∈ l := by
  constructor
  · intro h; obtain ⟨⟨x,y⟩,hm,eq⟩ := Finset.mem_map.mp h
    simp [prepend] at eq
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := eq
    exact ⟨rfl,hm⟩
  · rintro ⟨rfl,h⟩; exact Finset.mem_map.mpr ⟨(bs,z),h,rfl⟩

private theorem nil_not_branch (b z : Bool) (l : Finset (List Bool × Bool)) :
    ([],z) ∉ l.map (prepend b) := by
  intro h; obtain ⟨⟨xs,s⟩,_,eq⟩ := Finset.mem_map.mp h
  change (b :: xs,s) = ([],z) at eq
  simp at eq

/-- All actual accepting leaves at this clock, retaining each branch's consumed bit list
and the negative flag of its terminal control state. -/
def leaves (C : StackCode K Q) (negative : Q → Bool) : ℕ → Q → Stacks K → Finset (List Bool × Bool)
  | 0, _, _ => ∅
  | n+1, q, s => match C q with
    | .push i b u => leaves C negative n u (Function.update s i (b::s i))
    | .pop i f => leaves C negative n (f (s i).head?) (Function.update s i (s i).tail)
    | .goto u => leaves C negative n u s
    | .choose low high => (leaves C negative n low s).map (prepend false) ∪
        (leaves C negative n high s).map (prepend true)
    | .halt ok => if ok then {([],negative q)} else ∅

/-- Signed stack value is exactly the integer sum over this finite dictionary. -/
theorem paths_eq_sum (C : StackCode K Q) (negative : Q → Bool) (t : ℕ) (q : Q) (s : Stacks K) :
    TeamStack.paths C negative t q s = ∑ x ∈ leaves C negative t q s, TeamTape.haltWeight true x.2 := by
  induction t generalizing q s with
  | zero => simp [TeamStack.paths,leaves]
  | succ n ih =>
    cases op : C q with
    | choose low high =>
      simp only [TeamStack.paths,leaves,op,ih]
      rw [Finset.sum_union (branches_disjoint _ _), Finset.sum_map, Finset.sum_map]
      rfl
    | halt b => cases b <;> simp [TeamStack.paths,leaves,op,TeamTape.haltWeight]
    | _ => simp [TeamStack.paths,leaves,op,ih]

private def signAt (negative : Q → Bool) (q : Q × List Bool) : Option Bool :=
  if q.2.isEmpty then some (negative q.1) else none

private theorem mem_iff_observe (C : StackCode K Q) (negative : Q → Bool) (t : ℕ) (q : Q) (s : Stacks K)
    (bs : List Bool) (z : Bool) :
    (bs,z) ∈ leaves C negative t q s ↔ observe (replay C) (signAt negative) t (q,bs) s = some z := by
  induction t generalizing q s bs with
  | zero => simp [leaves,observe]
  | succ n ih =>
    cases op : C q with
    | choose low high =>
      cases bs with
      | nil =>
        simp only [leaves,op,Finset.mem_union,nil_not_branch,false_or,observe,replay]
        simp
      | cons b bs =>
        simp only [leaves,op,Finset.mem_union,mem_branch,observe,replay]
        cases b <;> simp [ih]
    | halt ok => cases ok <;> cases bs <;> simp [leaves,op,observe,replay,signAt,eq_comm]
    | _ => simp [leaves,op,observe,replay,Function.comp_def,ih]

/-- Membership is equivalent to a literal deterministic replay consuming exactly this
choice string and reaching the indicated sign at an accepting control, before timeout. -/
theorem mem_leaves_iff (C : StackCode K Q) (negative : Q → Bool) (t : ℕ) (q : Q)
    (s : Stacks K) (bs : List Bool) (z : Bool) :
    (bs,z) ∈ leaves C negative t q s ↔ ∃ m < t, ∃ u out,
      StackRuns (replay C) m (q,bs) s (u,[]) out ∧ C u = .halt true ∧ negative u = z := by
  rw [mem_iff_observe,observe_iff]
  constructor
  · rintro ⟨m,hm,⟨u,tail⟩,out,run,hr,hz⟩
    cases tail with
    | cons b bs => simp [signAt] at hz
    | nil =>
      have hneg : negative u = z := by simpa [signAt] using hz
      have hsrc : C u = .halt true := by
        cases h : C u <;> simp [replay,h] at hr ⊢
        exact hr
      exact ⟨m,hm,u,out,run,hsrc,hneg⟩
  · rintro ⟨m,hm,u,out,run,hr,hz⟩
    exact ⟨m,hm,(u,[]),out,run,by simp [replay,hr],by simp [signAt,hz]⟩

/-- No consumed tape has two accepting terminal signs. -/
theorem sign_unique (C : StackCode K Q) (negative : Q → Bool) (t : ℕ) (q : Q)
    (s : Stacks K) (bs : List Bool) {x y : Bool} (hx : (bs,x) ∈ leaves C negative t q s)
    (hy : (bs,y) ∈ leaves C negative t q s) : x = y :=
  Option.some.inj (((mem_iff_observe ..).mp hx).symm.trans ((mem_iff_observe ..).mp hy))

end TeamContraction.Replay

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamContractionNative
section
/-! # Signed team values as finite sums over actual replay leaves

One fixed table is compiled once, before the input length is chosen. Each copy of the
universal processor observes its own actual program prefix and data. At any sufficiently
large common length the signed team value is the finite sum of products of terminal
weights over one interior assignment and one exact physical replay leaf per processor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP RAMTape UniversalMachine Filter
open scoped BigOperators Classical

variable {R r t d link inner n : ℕ} {Edge : Type} {K Q : Type}
variable [DecidableEq K] [Fintype K] [Fintype Q]

private theorem list_input (G : Wiring R r t d link inner n Edge) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (int : Edge → Bool) (u : Fin (R+1)) (j : Fin r) :
    List.ofFn (G.word pin ext int u j) = G.input pin ext int u j :=
  G.read_bits pin ext (fun _ => int) u j

/-- The literal code in all sufficiently long physical slots has precisely the signed
stack value of its own input, including that code and its complete public literal. -/
theorem eventually_site_value (input : K) (u : ℕ) (hu : 1 ≤ u) (clock : 2*(u+2)+1 ≤ 100)
    (C : StackCode K Q) (negative : Q → Bool) (start : Q) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r t d link inner : ℕ) (Edge : Type)
      (G : Wiring R r t d link inner n Edge),
      G.program = programPrefix (TeamClocked.machine input u C negative start) →
      ∀ pin ext int team j, signedCount (G.word pin ext int team j) =
        TeamStack.paths C negative (n^u) start
          (StackCompiler.labeledInput input (G.input pin ext int team j)) := by
  filter_upwards [TeamClocked.eventually_prefix_value input u hu clock C negative start] with n compiled
  intro R r t d link inner Edge G hg pin ext int team j
  let word := G.word pin ext int team j
  let raw := G.input pin ext int team j
  let payload := raw.drop G.program.length
  have heq : raw = G.program ++ payload := by simp [payload,raw,Wiring.input,List.append_assoc]
  have hraw : List.ofFn word = G.program ++ payload := (list_input ..).trans heq
  have hlen : (G.program ++ payload).length = n := by rw [← hraw,List.length_ofFn]
  have hc := compiled payload (by simpa only [← hg] using hlen)
  rw [← hg, ← hraw] at hc
  have hout : raw = List.ofFn word := (list_input ..).symm
  change signedCount word = TeamStack.paths C negative (n^u) start (StackCompiler.labeledInput input raw)
  rw [hout]
  simpa only [signedCount, List.ofFn_get, List.length_ofFn, List.get_ofFn, Fin.cast_cast, Fin.cast_eq_self]
    using hc

/-- Finite family of local replay leaves, indexed by each processor's own consumed
choices and terminal sign for the specified interior links. -/
def physicalLeaves (G : Wiring R r t d link inner n Edge) (input : K) (C : StackCode K Q)
    (negative : Q → Bool) (start : Q) (u : ℕ) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (int : Edge → Bool) (team : Fin (R+1)) (j : Fin r) :=
  Replay.leaves C negative (n^u) start (StackCompiler.labeledInput input (G.input pin ext int team j))

/-- Reindex the team's actual universal coefficients by independent local accepting
replays. The one common length threshold works for all numbers of processors, shared
wire types, assigned links, and live pins. -/
theorem eventually_replay_value (input : K) (u : ℕ) (hu : 1 ≤ u) (clock : 2*(u+2)+1 ≤ 100)
    (C : StackCode K Q) (negative : Q → Bool) (start : Q) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r t d link inner : ℕ) (Edge : Type) [Fintype Edge]
      (G : Wiring R r t d link inner n Edge),
      G.program = programPrefix (TeamClocked.machine input u C negative start) →
      ∀ pin ext team, G.value pin ext team =
        ∑ int : Edge → Bool,
          ∑ leaves : (j : Fin r) → ↥(physicalLeaves G input C negative start u pin ext int team j),
            ∏ j, TeamTape.haltWeight true (leaves j).val.2 := by
  filter_upwards [eventually_site_value input u hu clock C negative start] with n atLength
  intro R r t d link inner Edge _ G hG pin ext team
  unfold Wiring.value
  apply Finset.sum_congr rfl
  intro int _
  refine Eq.trans ?_ (Fintype.prod_sum (fun j (z : ↥(physicalLeaves G input C negative start u pin ext int team j)) =>
    TeamTape.haltWeight true z.val.2))
  apply Finset.prod_congr rfl
  intro j _
  rw [atLength _ _ _ _ _ _ _ G hG,Replay.paths_eq_sum]
  exact (Finset.sum_coe_sort (physicalLeaves ..) (fun x => TeamTape.haltWeight true x.2)).symm

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteTeamReplay
section
/-! # Exact field-valued replay leaves

A dictionary key records exactly the binary instructions taken on a bounded stack
execution. Its value is the field element returned by the accepting state. An accepted
zero is a dictionary entry. A rejecting instruction or a timeout has no entry.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldReplay

open VPVNP.RAMTape TeamPrivateFragment
open scoped BigOperators

variable {K Q : Type} [DecidableEq K] {F : Type*}

def consChoice {V : Type*} (b : Bool) : (List Bool × V) ↪ List Bool × V where
  toFun z := (b :: z.1, z.2)
  inj' := by rintro ⟨xs,u⟩ ⟨ys,v⟩ eq; simpa using eq

theorem disjoint_prefix {V : Type*} (lo hi : Finset (List Bool × V)) :
    Disjoint (lo.map (consChoice false)) (hi.map (consChoice true)) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  obtain ⟨⟨xs,u⟩,_,rfl⟩ := Finset.mem_map.mp hp
  obtain ⟨⟨ys,v⟩,_,eq⟩ := Finset.mem_map.mp hq
  change (true :: ys,v) = (false :: xs,u) at eq
  simp at eq

private theorem mem_prefix {V : Type*} (b : Bool) (bs : List Bool) (v : V)
    (l : Finset (List Bool × V)) :
    (bs,v) ∈ l.map (consChoice b) ↔ ∃ tail, bs = b :: tail ∧ (tail,v) ∈ l := by
  constructor
  · intro h
    obtain ⟨⟨ys,u⟩,hu,he⟩ := Finset.mem_map.mp h
    change (b :: ys,u) = (bs,v) at he
    cases he
    exact ⟨ys,rfl,hu⟩
  · rintro ⟨tail,rfl,h⟩
    exact Finset.mem_map.mpr ⟨(tail,v),h,rfl⟩

/-- Exact choice strings paired with their field output, up to the given tick bound.
The leading choice bit keeps the child dictionaries disjoint. -/
def leaves (C : StackCode K Q) (w : Q → F) : ℕ → Q → Stacks K → Finset (List Bool × F)
  | 0, _, _ => ∅
  | n+1, q, s => match C q with
    | .push i b u => leaves C w n u (Function.update s i (b :: s i))
    | .pop i f => leaves C w n (f (s i).head?) (Function.update s i (s i).tail)
    | .goto u => leaves C w n u s
    | .choose l h => (leaves C w n l s).map (consChoice false) |>.disjUnion
        ((leaves C w n h s).map (consChoice true)) (disjoint_prefix ..)
    | .halt ok => if ok then {([],w q)} else ∅

/-- At a binary row the first consumed bit uniquely determines the child dictionary. -/
theorem mem_choose_iff (C : StackCode K Q) (w : Q → F) (t : ℕ) (q : Q)
    (s : Stacks K) (l h : Q) (op : C q = .choose l h) (bs : List Bool) (v : F) :
    (bs,v) ∈ leaves C w (t+1) q s ↔
      (∃ tail, bs = false :: tail ∧ (tail,v) ∈ leaves C w t l s) ∨
      (∃ tail, bs = true :: tail ∧ (tail,v) ∈ leaves C w t h s) := by
  rw [leaves,op]
  simp only [Finset.mem_disjUnion,mem_prefix]

/-- The sum of the accepting dictionary entries is the native stack field value. -/
theorem paths_eq_sum [Field F] (C : StackCode K Q) (w : Q → F) (t : ℕ) (q : Q) (s : Stacks K) :
    FieldStack.paths C w t q s = ∑ p ∈ leaves C w t q s, p.2 := by
  induction t generalizing q s with
  | zero => simp [FieldStack.paths, leaves]
  | succ t ih =>
    cases op : C q with
    | choose l h => simp only [FieldStack.paths, leaves, op, ih, Finset.sum_disjUnion, Finset.sum_map]; rfl
    | halt b => cases b <;> simp [FieldStack.paths, leaves, op]
    | _ => simp [FieldStack.paths, leaves, op, ih]

private theorem mem_test_iff [DecidableEq F] (C : StackCode K Q) (w : Q → F)
    (t : ℕ) (q : Q) (s : Stacks K) (bs : List Bool) (v : F) :
    (bs,v) ∈ leaves C w t q s ↔
      (bs,true) ∈ TeamContraction.Replay.leaves C (fun u => decide (w u = v)) t q s := by
  induction t generalizing q s bs with
  | zero => simp [leaves,TeamContraction.Replay.leaves]
  | succ t ih =>
    cases op : C q with
    | choose l h =>
      let check := fun u => decide (w u = v)
      rw [leaves,TeamContraction.Replay.leaves,op]
      change (bs,v) ∈ ((leaves C w t l s).map (consChoice false)).disjUnion
        ((leaves C w t h s).map (consChoice true)) _ ↔
        (bs,true) ∈ (TeamContraction.Replay.leaves C check t l s).map (consChoice false) ∪
          (TeamContraction.Replay.leaves C check t h s).map (consChoice true)
      simp only [Finset.mem_disjUnion,Finset.mem_union,mem_prefix,ih,check]
    | halt b => cases b <;> simp [leaves, TeamContraction.Replay.leaves,op,eq_comm]
    | _ => simp [leaves,TeamContraction.Replay.leaves,op,ih]

/-- A dictionary entry is exactly a native accepting replay at the stated clock, with
all of its choice bits consumed and the indicated scalar returned by its terminal state. -/
theorem mem_leaves_iff (C : StackCode K Q) (w : Q → F) (t : ℕ) (q : Q)
    (s : Stacks K) (bs : List Bool) (v : F) :
    (bs,v) ∈ leaves C w t q s ↔ ∃ k < t, ∃ u out,
      StackRuns (replay C) k (q,bs) s (u,[]) out ∧ C u = .halt true ∧ w u = v := by
  classical
  rw [mem_test_iff, TeamContraction.Replay.mem_leaves_iff]
  simp

/-- A complete consumed choice tape determines at most one field output, including zero. -/
theorem output_unique (C : StackCode K Q) (w : Q → F) (t : ℕ) (q : Q)
    (s : Stacks K) (bs : List Bool) {v v' : F}
    (hv : (bs,v) ∈ leaves C w t q s) (hv' : (bs,v') ∈ leaves C w t q s) : v = v' := by
  obtain ⟨_,_,u,_,run,halt,rfl⟩ := (mem_leaves_iff ..).mp hv
  obtain ⟨_,_,u',_,run',halt',rfl⟩ := (mem_leaves_iff ..).mp hv'
  have he := TeamContraction.Replay.terminal_unique run run'
    (show replay C (u,[]) = .halt true by simp [replay,halt])
    (show replay C (u',[]) = .halt true by simp [replay,halt'])
  exact congrArg w (congrArg Prod.fst he.2.1)

end FieldReplay

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteProductReplay
section
/-! # Bijection on physical choice tapes under field instrumentation

The field accumulator changes only the next control label. Supplying the same
choice bits to the original and augmented stack programs yields identical
stacks and elapsed time, and one uniquely determined final field element.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldStack

open VPVNP.RAMTape TeamPrivateFragment

variable {K Q : Type} [DecidableEq K] {F : Type*} [Field F] [Fintype F]

omit [DecidableEq K] in
private theorem replay_row (c : StackCode K Q) (w : Q → F) (q : Q) (bs : List Bool) (acc : F) :
    replay (productCode c w) ((q,Fintype.equivFin F acc),bs) =
      (replay c (q,bs)).rename id (fun z => ((z.1,Fintype.equivFin F (acc*w q)),z.2)) := by
  cases op : c q with
  | choose l h => cases bs with
    | nil => simp [replay,productCode,op,StackOp.rename]
    | cons b bs => cases b <;> simp [replay,productCode,op,StackOp.rename]
  | _ => simp [replay,productCode,op,StackOp.rename,Function.comp_def]

theorem lift_step (c : StackCode K Q) (w : Q → F) {q s u out}
    (h : StackStep (replay c) q s u out) (acc : F) :
    StackStep (replay (productCode c w)) ((q.1,Fintype.equivFin F acc),q.2) s
      ((u.1,Fintype.equivFin F (acc*w q.1)),u.2) out := by
  cases h with
  | push h => exact .push (by rw [replay_row,h]; rfl)
  | @pop k f h =>
    exact .pop (k := k) (f := fun b => (((f b).1,Fintype.equivFin F (acc*w q.1)),(f b).2))
      (by rw [replay_row,h]; rfl)
  | goto h => exact .goto (by rw [replay_row,h]; rfl)

/-- Every replay on the original program has a field-augmented replay with exactly
the same steps, consumed choice suffix and stack contents. -/
theorem replay_lift (c : StackCode K Q) (w : Q → F) {q s u out t}
    (h : StackRuns (replay c) t q s u out) (acc : F) :
    ∃ v : F, StackRuns (replay (productCode c w)) t ((q.1,Fintype.equivFin F acc),q.2) s
      ((u.1,Fintype.equivFin F v),u.2) out := by
  induction h generalizing acc with
  | nil => exact ⟨acc,.nil ..⟩
  | cons step _ ih =>
    obtain ⟨v,tail⟩ := ih (acc * w _)
    exact ⟨v,.cons (lift_step c w step acc) tail⟩

/-- Forgetting the finite control's accumulator recovers the literal original replay. -/
theorem replay_project (c : StackCode K Q) (w : Q → F) {q s u out t bs rest v v'}
    (h : StackRuns (replay (productCode c w)) t ((q,v),bs) s ((u,v'),rest) out) :
    StackRuns (replay c) t (q,bs) s (u,rest) out := by
  have lift := TeamLink.replay_lift h c id Function.injective_id Prod.fst s (by
    rintro ⟨z,i⟩ _
    simp only [productCode]
    cases c z <;> rfl)
  have same (b : Stacks K) : installStacks id s b = b := funext fun i => installStacks_at Function.injective_id s b i
  simpa only [same] using lift

private theorem same_end {R : Type} {C : StackCode K R} {t q s u v out out'}
    (h : StackRuns C t q s u out) (h' : StackRuns C t q s v out') : u = v ∧ out = out' := by
  induction h with
  | nil => cases h'; exact ⟨rfl,rfl⟩
  | cons step _ ih =>
    cases h' with
    | cons step' tail =>
      have eq : _ ∧ _ := show _ from TeamContraction.Replay.step_unique step step'
      obtain ⟨rfl,rfl⟩ := eq
      exact ih tail

/-- There is a bijection on bounded executions and the final accumulator is
unique even when it is zero. No additional choice tape is required. -/
theorem replay_unique_iff (c : StackCode K Q) (w : Q → F) (t : ℕ) (q u : Q) (bs rest : List Bool)
    (s out : Stacks K) (acc : F) :
    (∃! v : F, StackRuns (replay (productCode c w)) t ((q,Fintype.equivFin F acc),bs) s
      ((u,Fintype.equivFin F v),rest) out) ↔ StackRuns (replay c) t (q,bs) s (u,rest) out := by
  constructor
  · rintro ⟨v,h,_⟩; exact replay_project c w h
  · intro h
    obtain ⟨v,hv⟩ := replay_lift c w h acc
    refine ⟨v,hv,?_⟩
    intro u hu
    apply (Fintype.equivFin F).injective
    exact congrArg (fun z => z.1.2) (same_end hu hv).1

omit [DecidableEq K] in
private theorem halt_iff (c : StackCode K Q) (w : Q → F) (q : Q) (v : Fin (Fintype.card F)) :
    productCode c w (q,v) = .halt true ↔ c q = .halt true := by
  cases op : c q <;> simp [productCode,op]

/-- The accepting field leaves and signed leaves have precisely the same physical
choice tapes at the same clock. -/
theorem accepting_choices_iff (c : StackCode K Q) (w term : Q → F) (neg : Q → Bool)
    (t : ℕ) (q : Q) (s : Stacks K) (bs : List Bool) (acc : F) :
    (∃ v, (bs,v) ∈ FieldReplay.leaves (productCode c w) (productOutput w term) t (q,Fintype.equivFin F acc) s) ↔
      ∃ sg, (bs,sg) ∈ TeamContraction.Replay.leaves c neg t q s := by
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨k,hk,⟨u,acc'⟩,out,run,halt,_⟩ := (FieldReplay.mem_leaves_iff ..).mp hv
    exact ⟨neg u,(TeamContraction.Replay.mem_leaves_iff ..).mpr ⟨k,hk,u,out,replay_project c w run,
      (halt_iff ..).mp halt,rfl⟩⟩
  · rintro ⟨sg,hm⟩
    obtain ⟨k,hk,u,out,run,halt,_⟩ := (TeamContraction.Replay.mem_leaves_iff ..).mp hm
    obtain ⟨v,hr⟩ := replay_lift c w run acc
    exact ⟨_,(FieldReplay.mem_leaves_iff ..).mpr ⟨k,hk,_,out,hr,(halt_iff ..).mpr halt,rfl⟩⟩

/-- Match each original signed accepting leaf with the unique instrumented leaf
having exactly the same physical choice tape. -/
noncomputable def leafEquiv (c : StackCode K Q) (w term : Q → F) (neg : Q → Bool)
    (t : ℕ) (q : Q) (s : Stacks K) (acc : F) :
    ↥(TeamContraction.Replay.leaves c neg t q s) ≃
    ↥(FieldReplay.leaves (productCode c w) (productOutput w term) t (q,Fintype.equivFin F acc) s) := by
  let forward (x : ↥(TeamContraction.Replay.leaves c neg t q s)) :=
    (accepting_choices_iff c w term neg t q s x.val.1 acc).mpr ⟨x.val.2,x.property⟩
  let backward (x : ↥(FieldReplay.leaves (productCode c w) (productOutput w term) t (q,Fintype.equivFin F acc) s)) :=
    (accepting_choices_iff c w term neg t q s x.val.1 acc).mp ⟨x.val.2,x.property⟩
  refine { toFun := fun x => ⟨(x.val.1,(forward x).choose),(forward x).choose_spec⟩
           invFun := fun x => ⟨(x.val.1,(backward x).choose),(backward x).choose_spec⟩
           left_inv := ?_
           right_inv := ?_ }
  · intro x
    apply Subtype.ext
    apply Prod.ext
    · rfl
    exact TeamContraction.Replay.sign_unique c neg t q s x.val.1 (backward ⟨(x.val.1,(forward x).choose),(forward x).choose_spec⟩).choose_spec x.property
  · intro x
    apply Subtype.ext
    apply Prod.ext
    · rfl
    exact FieldReplay.output_unique _ _ _ _ _ x.val.1 (forward ⟨(x.val.1,(backward x).choose),(backward x).choose_spec⟩).choose_spec x.property

/-- Matching leaves preserves the entire consumed bit list. -/
theorem leafEquiv_choices (c : StackCode K Q) (w term : Q → F) (neg : Q → Bool)
    (t : ℕ) (q : Q) (s : Stacks K) (acc : F) (x : ↥(TeamContraction.Replay.leaves c neg t q s)) :
    ((leafEquiv c w term neg t q s acc) x).val.1 = x.val.1 := rfl

end FieldStack

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0210x3
section


-- SOURCE OAI.Computability.BorderVNP.FiniteNeutralReplay
section
/-! # Neutral field weights on protected regions of a stack program

A forward-closed region protects a closing or sorting execution. A region with
forward-closed complement protects an execution that ends in its startup phase.
Both proofs lift the original choice string, stacks and exact elapsed time.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldStack

open VPVNP.RAMTape TeamPrivateFragment


variable {K Q : Type} [DecidableEq K] {F : Type*} [Field F] [Fintype F]

/-- Every continuing successor of a primitive instruction has the stated property. -/
def AllNext (P : Q → Prop) : StackOp K Q → Prop
  | .goto q | .push _ _ q => P q
  | .pop _ f => ∀ b, P (f b)
  | .choose q r => P q ∧ P r
  | .halt _ => True

omit [DecidableEq K] in
/-- A routine whose labels all lie in a region has no successor outside it. -/
theorem allNext_rename {L R : Type} (P : Q → Prop) (op : StackOp L R) (ports : L → K) (labels : R → Q)
    (h : ∀ z, P (labels z)) : AllNext P (op.rename ports labels) := by
  cases op <;> simp only [AllNext,StackOp.rename,Function.comp_apply] <;> first | exact h _ | exact ⟨h _,h _⟩ | exact fun _ => h _

private theorem next_of_step {C : StackCode K Q} {q s u out} (h : StackStep C q s u out)
    (P : Q → Prop) (hn : AllNext P (C q)) : P u := by
  cases h with
  | push op | goto op => rwa [op] at hn
  | pop op => rw [op] at hn; exact hn _

private theorem next_of_replay {C : StackCode K Q} {q s u out} (h : StackStep (replay C) q s u out)
    (P : Q → Prop) (hn : AllNext P (C q.1)) : P u.1 := by
  apply next_of_step h (fun z => P z.1)
  rcases q with ⟨q,bs⟩
  cases op : C q with
  | choose l r =>
    rw [op] at hn
    cases bs with
    | nil => simp [replay,op,AllNext]
    | cons b bs => cases b <;> simp [replay,op,AllNext,hn.1,hn.2]
  | halt b => simp [replay,op,AllNext]
  | push _ _ _ | pop _ _ | goto _ => simpa [replay,op,AllNext,StackOp.rename,Function.comp_def] using hn

/-- Lift a replay starting in a neutral forward-closed region without changing
the field element. -/
theorem neutral_forward (C : StackCode K Q) (w : Q → F) (P : Q → Prop) (acc : F)
    (neutral : ∀ q, P q → w q = 1) (closed : ∀ q, P q → AllNext P (C q))
    {q s u out t} (h : StackRuns (replay C) t q s u out) (hq : P q.1) :
    StackRuns (replay (productCode C w)) t ((q.1,Fintype.equivFin F acc),q.2) s ((u.1,Fintype.equivFin F acc),u.2) out := by
  induction h with
  | nil => exact .nil ..
  | cons step _ ih =>
    have hs := lift_step C w step acc
    rw [neutral _ hq,mul_one] at hs
    exact .cons hs (ih (next_of_replay step P (closed _ hq)))

/-- Lift a replay ending in a neutral region whose complement is forward-closed.
This applies to startup even when the program subsequently contains weighted calls. -/
theorem neutral_backward (C : StackCode K Q) (w : Q → F) (P : Q → Prop) (acc : F)
    (neutral : ∀ q, P q → w q = 1) (closed : ∀ q, ¬P q → AllNext (fun z => ¬P z) (C q))
    {q s u out t} (h : StackRuns (replay C) t q s u out) (hu : P u.1) :
    StackRuns (replay (productCode C w)) t ((q.1,Fintype.equivFin F acc),q.2) s ((u.1,Fintype.equivFin F acc),u.2) out := by
  have aux {q' s' u' out' t'} (run : StackRuns (replay C) t' q' s' u' out') (endGood : P u'.1) : P q'.1 := by
    induction run with
    | nil => exact endGood
    | cons step _ ih => exact of_not_not (fun hbad => next_of_replay step _ (closed _ hbad) (ih endGood))
  induction h with
  | nil => exact .nil ..
  | cons step tail ih =>
    have hs := lift_step C w step acc
    rw [neutral _ (aux (.cons step tail) hu),mul_one] at hs
    exact .cons hs (ih hu)

end FieldStack

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteOutputSelect
section
/-! # Selecting a field-valued private return in §7.2

Select one numbered field element by binary choices. The ordinary private tape
verifier then checks that the native accepting halt returns that element. Each
accepted path has a unique successful selection. A zero return still has its
successful verifier path and contributes zero to the field sum.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldSelect

open VPVNP.RAMTape TeamPrivateTape TeamPrivateValue
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] {Q Γ : Type} {m : ℕ}

/-- Native field return can depend on the final control, scanned symbols, and sign flag. -/
abbrev Return (Q Γ F : Type*) (m : ℕ) := Q → (Fin m → Γ) → Bool → F

/-- Accept a native halt exactly in its selected output class. A source rejection
remains a rejection in every class. -/
noncomputable def selectTable (P : TapeTable Q Γ m) (w : Return Q Γ F m) (v : F) :
    TapeTable Q Γ m := by
  classical
  exact fun q h => match P q h with
    | .halt ok sign => .halt (ok && decide (w q h sign = v)) false
    | .one c => .one c
    | .two l r => .two l r

/-- The field-valued sum over the native multitape paths, with arbitrary finite
field output for each accepting halt. -/
def tapeValue (P : TapeTable Q Γ m) (blank : Γ) (w : Return Q Γ F m) :
    ℕ → Q → (Fin m → SymbolTape Γ) → F
  | 0, _, _ => 0
  | t+1, q, ts => match P q (fun i => (ts i).head) with
    | .halt ok sign => if ok then w q (fun i => (ts i).head) sign else 0
    | .one c => tapeValue P blank w t c.next (c.apply blank ts)
    | .two l r => tapeValue P blank w t l.next (l.apply blank ts) + tapeValue P blank w t r.next (r.apply blank ts)

omit [Field F] [Fintype F] in
/-- Selecting an output class has no effect on the native path clock. -/
theorem stops_iff (P : TapeTable Q Γ m) (blank : Γ) (w : Return Q Γ F m)
    (t : ℕ) (q : Q) (ts : Fin m → SymbolTape Γ) (v : F) :
    TapeStops (selectTable P w v) blank t q ts ↔ TapeStops P blank t q ts := by
  induction t generalizing q ts with
  | zero => rfl
  | succ t ih =>
    rw [TapeStops, TapeStops]
    cases h : P q (fun i => (ts i).head) <;> simp only [selectTable, h, ih]

/-- Partitioning the signed verifier sums by the actual finite field output recovers
the native path sum, including repeated branches arriving at the same halt. -/
theorem tapeValue_eq_select (P : TapeTable Q Γ m) (blank : Γ) (w : Return Q Γ F m)
    (t : ℕ) (q : Q) (ts : Fin m → SymbolTape Γ) :
    tapeValue P blank w t q ts = ∑ v : F, (tapePaths (selectTable P w v) blank t q ts : F) * v := by
  classical
  induction t generalizing q ts with
  | zero => simp [tapeValue,tapePaths]
  | succ t ih =>
    rw [tapeValue]
    cases hp : P q (fun i => (ts i).head) with
    | halt ok sg =>
      cases ok <;> simp [tapePaths, selectTable, hp, TeamTape.haltWeight, ite_mul]
    | one cmd => simpa only [tapePaths, selectTable, hp] using ih _ _
    | two l r => simp only [tapePaths, selectTable, hp, Int.cast_add, add_mul, Finset.sum_add_distrib, ih]

variable {K S : Type} [DecidableEq K] {k : ℕ}

/-- Selector phase or a verifier running in the selected class. -/
inductive State (k : ℕ) (S : Type) where
  | select (remaining : Fin (k+1))
  | body (idx : Fin k) (q : S)
  deriving Fintype

/-- Guess at most one output class and run its ordinary bounded verifier. The
unused final selector branch rejects without producing an additional value. -/
def code (program : Fin k → StackCode K S) (start : S) : StackCode K (State k S)
  | .select j => if h : j.val = 0 then .halt false else
      let i : Fin k := ⟨j.val-1,by have := j.isLt; omega⟩
      .choose (.body i start) (.select i.castSucc)
  | .body i q => (program i q).rename id (.body i)

/-- Only a successful verifier halt supplies a field output. -/
def output (w : Fin k → S → F) : State k S → F
  | .select _ => 0
  | .body i q => w i q

omit [Fintype F] in
private theorem body_value (p : Fin k → StackCode K S) (w : Fin k → S → F) (start : S)
    (t : ℕ) (i : Fin k) (q : S) (s : Stacks K) :
    FieldStack.paths (code p start) (output w) t (.body i q) s = FieldStack.paths (p i) (w i) t q s := by
  induction t generalizing q s with
  | zero => rfl
  | succ t ih => cases h : p i q <;> simp [FieldStack.paths, code, h, StackOp.rename, ih, output]

omit [Fintype F] in
/-- Each numbered class occurs once, and the fixed number of choice steps is
sufficient for every class verifier's unchanged physical budget. -/
theorem selection_value (p : Fin k → StackCode K S) (w : Fin k → S → F) (start : S)
    (s : Stacks K) (target : Fin k → F) (budget : ℕ)
    (each : ∀ i, ∀ ticks ≥ budget, FieldStack.paths (p i) (w i) ticks start s = target i) :
    ∀ j (hj : j ≤ k) ticks, budget+j ≤ ticks →
      FieldStack.paths (code p start) (output w) ticks (.select ⟨j,by omega⟩) s =
        ∑ i : Fin j, target (i.castLE hj) := by
  intro j
  induction j with
  | zero => intro hj ticks _; cases ticks <;> simp [FieldStack.paths, code]
  | succ j ih =>
    intro hj ticks hb
    obtain ⟨ticks,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ticks ≠ 0)
    let i : Fin k := ⟨j,by omega⟩
    change FieldStack.paths (code p start) (output w) (ticks+1) (.select i.succ) s = _
    simp only [FieldStack.paths, code, Fin.val_succ, Nat.succ_ne_zero, dite_false, Nat.add_sub_cancel]
    rw [body_value, each _ ticks (by omega), Fin.sum_univ_castSucc]
    have h := ih (by omega : j ≤ k) ticks (by omega)
    exact (congrArg (target i + ·) h).trans (add_comm ..)

omit [Fintype F] in
/-- Multiplying each selected signed path by a fixed field element commutes with
the bounded stack semantics, with no division in characteristic two. -/
theorem signed_scalar (p : StackCode K S) (neg : S → Bool) (v : F) (t : ℕ) (q : S) (s : Stacks K) :
    FieldStack.paths p (fun r => if neg r then -v else v) t q s =
      (TeamStack.paths p neg t q s : F) * v := by
  induction t generalizing q s with
  | zero => simp [FieldStack.paths,TeamStack.paths]
  | succ t ih =>
    cases hp : p q with
    | push | pop | goto => simpa only [FieldStack.paths,TeamStack.paths,hp] using ih _ _
    | choose l r => simp [FieldStack.paths,TeamStack.paths,hp,ih,add_mul]
    | halt ok => cases ok <;> cases hn : neg q <;> simp [FieldStack.paths,TeamStack.paths,hp,hn,TeamTape.haltWeight]

end FieldSelect

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteTeamSelectionReplay
section
/-! # Choice-tape accounting for the finite-field return selector

A numbered return class introduces one canonical prefix. The remainder of the
tape is exactly the branch tape of that class's native verifier.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldSelect

open VPVNP.RAMTape
variable {K Q : Type} [DecidableEq K] {F : Type*} [Field F] {k : ℕ}

/-- Once a return class is entered, the branch tape and terminal weight are exactly
those of its private verifier, at the same clock. -/
theorem leaves_body (p : Fin k → StackCode K Q) (w : Fin k → Q → F) (start : Q)
    (t : ℕ) (i : Fin k) (q : Q) (s : Stacks K) :
    FieldReplay.leaves (code p start) (output w) t (.body i q) s =
      FieldReplay.leaves (p i) (w i) t q s := by
  induction t generalizing q s with
  | zero => rfl
  | succ t ih =>
    cases op : p i q <;> simp only [FieldReplay.leaves, code, output, op, StackOp.rename,
      Function.id_def, Function.comp_apply, ih]

/-- Skipping classes uses one true bit per skip and the selecting false bit. -/
def choiceTape (skip : ℕ) (rest : List Bool) : List Bool :=
  List.replicate skip true ++ false :: rest

private theorem tape_succ (d : ℕ) (tail : List Bool) :
    choiceTape (d+1) tail = true :: choiceTape d tail := by
  simp [choiceTape,List.replicate_succ]

/-- The exact physical choice strings, including the clock paid for the selector.
An empty field class and the unused final rejection contribute no successful string. -/
theorem mem_selection_iff (p : Fin k → StackCode K Q) (w : Fin k → Q → F) (start : Q)
    (s : Stacks K) (v : F) (j : ℕ) (hj : j ≤ k) (ticks : ℕ) (bs : List Bool) :
    (bs,v) ∈ FieldReplay.leaves (code p start) (output w) ticks (.select ⟨j,by omega⟩) s ↔
      ∃ (i : Fin k) (skip : ℕ), i.val + skip + 1 = j ∧ ∃ rest,
        bs = choiceTape skip rest ∧ (rest,v) ∈ FieldReplay.leaves (p i) (w i) (ticks-(skip+1)) start s := by
  induction j generalizing ticks bs with
  | zero =>
    cases ticks <;> simp [FieldReplay.leaves,code]
  | succ j ih =>
    cases ticks with
    | zero => simp [FieldReplay.leaves]
    | succ ticks =>
      let i : Fin k := ⟨j,by omega⟩
      have op : code p start (.select i.succ) = .choose (.body i start) (.select i.castSucc) := by
        simp [code,i,Fin.succ,Fin.castSucc]
      change (bs,v) ∈ FieldReplay.leaves (code p start) (output w) (ticks+1) (.select i.succ) s ↔ _
      rw [FieldReplay.mem_choose_iff _ _ _ _ _ _ _ op,leaves_body]
      constructor
      · rintro (⟨rest,rfl,hm⟩ | ⟨tail,rfl,hm⟩)
        · exact ⟨i,0,by simp [i],rest,rfl,by simpa using hm⟩
        · obtain ⟨a,d,hd,rest,rfl,hchild⟩ := (ih (by omega : j ≤ k) ticks tail).mp hm
          exact ⟨a,d+1,by omega,rest,(tape_succ ..).symm,by simpa using hchild⟩
      · rintro ⟨a,d,ha,rest,rfl,hm⟩
        cases d with
        | zero =>
          have eq : a = i := Fin.ext (by dsimp [i]; omega)
          subst a
          exact Or.inl ⟨rest,rfl,by simpa using hm⟩
        | succ d =>
          apply Or.inr
          refine ⟨choiceTape d rest,tape_succ ..,(ih (by omega : j ≤ k) ticks _).mpr ?_⟩
          exact ⟨a,d,by omega,rest,rfl,by simpa using hm⟩

/-- The branch tape determines both the selected class's unary prefix and the
consumed native verifier suffix, regardless of any bits following the delimiter. -/
theorem choiceTape_injective {j k : ℕ} {xs ys : List Bool}
    (h : choiceTape j xs = choiceTape k ys) : j = k ∧ xs = ys := by
  induction j generalizing k with
  | zero => cases k with
            | zero => simpa [choiceTape] using h
            | succ k => simp [choiceTape,List.replicate_succ] at h
  | succ j ih =>
    cases k with
    | zero => simp [choiceTape,List.replicate_succ] at h
    | succ k =>
      rw [tape_succ,tape_succ,List.cons.injEq] at h
      obtain ⟨rfl,rfl⟩ := ih h.2
      exact ⟨rfl,rfl⟩

end FieldSelect

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FinitePrivateCall
section
/-! # The finite-field private tape call in the team RAM

Use a single elementary bit-stack program for input loading, class selection,
native tape simulation and cleanup. The input words may have arbitrary contents.
The overhead for selecting a return class is bounded by the size of the fixed field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldSelect

open VPVNP.RAMTape TeamPrivateTape TeamPrivateValue
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] {Q Γ : Type} {m g : ℕ}

/-- The ordinary private verifier of one numbered output class. -/
noncomputable def classCode (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m)
    (P : TapeTable Q Γ m) (weight : Return Q Γ F m) (start : Q) (v : Fin (Fintype.card F)) :=
  TeamPrivateCompiler.code a digit i (selectTable P weight ((Fintype.equivFin F).symm v)) start

/-- The literal stack-level field-output call, including guessing the return class. -/
noncomputable def call (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m)
    (P : TapeTable Q Γ m) (weight : Return Q Γ F m) (start : Q) :
    StackCode (TeamPrivateInput.NativePort m g) (State (Fintype.card F) (TeamPrivateCompiler.Control Q m g)) :=
  code (classCode a digit i P weight start) (.load .start)

/-- The selected field element multiplies the verified path weight at the terminal state. -/
noncomputable def callOutput : State (Fintype.card F) (TeamPrivateCompiler.Control Q m g) → F :=
  output (fun v q => if TeamPrivateCompiler.negative q then -(Fintype.equivFin F).symm v else (Fintype.equivFin F).symm v)

/-- At the concrete loading, simulation and selection budget, the compiled call returns
exactly the sum of the original field-valued multitape paths. -/
theorem call_value (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (P : TapeTable Q Γ m)
    (weight : Return Q Γ F m) (start : Q) (bs : List Bool) (f ticks : ℕ)
    (stop : TapeStops P a.blank f start (input a.blank digit i bs))
    (fits : TeamPrivateInput.steps g bs + budget f (tracks a (input a.blank digit i bs)) +
      Fintype.card F ≤ ticks) :
    FieldStack.paths (call a digit i P weight start) callOutput ticks (.select (Fin.last _))
      (TeamPrivateInput.initial bs) = tapeValue P a.blank weight f start (input a.blank digit i bs) := by
  let bound := TeamPrivateInput.steps g bs + budget f (tracks a (input a.blank digit i bs))
  let val (j : Fin (Fintype.card F)) : F :=
    (tapePaths (selectTable P weight ((Fintype.equivFin F).symm j)) a.blank f start (input a.blank digit i bs) : F) *
      (Fintype.equivFin F).symm j
  have he (j) (t : ℕ) (ht : bound ≤ t) :
      FieldStack.paths (classCode a digit i P weight start j)
        (fun q => if TeamPrivateCompiler.negative q then -(Fintype.equivFin F).symm j else (Fintype.equivFin F).symm j)
        t (.load .start) (TeamPrivateInput.initial bs) = val j := by
    rw [signed_scalar]
    have hs := (stops_iff P a.blank weight f start (input a.blank digit i bs) ((Fintype.equivFin F).symm j)).mpr stop
    unfold classCode val
    rw [(input_value a digit i (selectTable P weight ((Fintype.equivFin F).symm j)) start bs f hs t ht).2]
  calc
    _ = ∑ j, val j := selection_value _ _ _ _ val bound he (Fintype.card F) le_rfl ticks fits
    _ = _ := by rw [tapeValue_eq_select]; exact (Fintype.equivFin F).symm.sum_comp (fun v => (tapePaths (selectTable P weight v) a.blank f start (input a.blank digit i bs) : F) * v)

end FieldSelect

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FinitePrivateReplay
section
/-! # Exact branch tapes of the physical private compiler

At the same bounded native and physical clocks used for the private value, an
accepting physical tape decodes to the actual bounded track-table execution.
The loader, synchronized track sweeps and cleanup consume no choice bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldSelect

open VPVNP.RAMTape TeamPrivateTape TeamPrivateValue


variable {Q Γ : Type} {m g d : ℕ} {F : Type*}

/-- A deterministic segment preserves the entire leaf dictionary when its exact
elementary time is accounted for. -/
theorem leaves_segment {K S : Type} [DecidableEq K] {C : StackCode K S}
    {n q s u out} (r : StackRuns C n q s u out) (w : S → F) (ticks : ℕ) :
    FieldReplay.leaves C w (ticks+n) q s = FieldReplay.leaves C w ticks u out := by
  induction r with
  | nil => rfl
  | cons step _ ih => cases step <;> simp_all [FieldReplay.leaves]

/-- Read a native signed halt on an exact supplied choice string. Rejects and
unread or missing choice bits all have empty observation. -/
def observe (P : Table Q d) (f : ℕ) (q : Q) (t : Fin d → Track) (bs : List Bool) : Option Bool :=
  (TeamPrivateCall.evaluate P f q t bs).bind Prod.fst

private theorem ready_leaf (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (P : TapeTable Q Γ m)
    (start : Q) (w : TeamPrivateCompiler.Control Q m g → F) (f : ℕ) (q : Q) (t : Fin (m*g) → Track)
    (hs : Stops (trackTable a P) f q t) (ticks : ℕ) (ht : budget f t ≤ ticks)
    (bs : List Bool) (v : F) :
    (bs,v) ∈ FieldReplay.leaves (TeamPrivateCompiler.code a digit i P start) w ticks
      (.run (.inl (.ready q (heads t)))) (ambient t) ↔
    ∃ sg, observe (trackTable a P) f q t bs = some sg ∧ w (.result (some sg)) = v := by
  induction f generalizing q t ticks bs with
  | zero => exact hs.elim
  | succ f ih =>
    let M := TeamPrivateCompiler.code a digit i P start
    have hh : 0 < ticks := by unfold budget at ht; omega
    obtain ⟨ticks,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
    have cont (c : Command Q (m*g)) (hs' : Stops (trackTable a P) f c.next (c.apply t)) (bits : List Bool) :
        (bits,v) ∈ FieldReplay.leaves M w ticks (.run (.inl (.sweep c 0 (heads t)))) (ambient t) ↔
        ∃ sg, observe (trackTable a P) f c.next (c.apply t) bits = some sg ∧ w (.result (some sg)) = v := by
      have hb := cells_apply_le c t
      have hfit : budget f (c.apply t) + (2*(m*g)+1) ≤ ticks := by unfold budget at ht ⊢; rw [Nat.succ_mul] at ht; omega
      let d := 2*(m*g)+1
      have he : ticks = (ticks-d)+d := by dsimp [d]; omega
      rw [he, leaves_segment (sweep a digit i P start c t)]
      exact ih _ _ hs' _ (by dsimp [d]; omega) bits
    change (bs,v) ∈ FieldReplay.leaves M w (ticks+1) (.run (.inl (.ready q (heads t)))) (ambient t) ↔ _
    cases op : (trackTable a P) q (heads t) with
    | halt accept sign =>
      let out := if accept then some sign else none
      have row : M (.run (.inl (.ready q (heads t)))) =
          .goto (.run (.inr (out, (TeamPrivateCleanup.all (Port (m*g))).body.entry))) := by
        simp [M, TeamPrivateCompiler.code, TeamPrivateFragment.rows, TeamPrivateTape.code,
          TeamPrivateTape.negative, op, out]
      have hfit : TeamPrivateCleanup.steps (bank t) < ticks := by
        unfold budget at ht
        rw [TeamPrivateCleanup.steps,bank_cells,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
        omega
      let cost := TeamPrivateCleanup.steps (bank t)
      have he : ticks = (ticks-cost)+cost := by dsimp [cost]; omega
      rw [FieldReplay.leaves,row]
      change (bs,v) ∈ FieldReplay.leaves M w ticks (.run (.inr (out,_))) (ambient t) ↔ _
      rw [he,leaves_segment (cleanup a digit i P start out t)]
      obtain ⟨fuel,hf⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt hfit).ne'
      rw [show ticks-cost = fuel+1 from hf]
      cases accept <;> cases bs <;>
        simp [FieldReplay.leaves,TeamPrivateCompiler.code,out,observe,TeamPrivateCall.evaluate,op,eq_comm]
    | one c =>
      have row : M (.run (.inl (.ready q (heads t)))) = .goto (.run (.inl (.sweep c 0 (heads t)))) := by
        simp [M, TeamPrivateCompiler.code, TeamPrivateFragment.rows, TeamPrivateTape.code, op]
      simp only [Stops,op] at hs
      simpa only [FieldReplay.leaves,row,observe,TeamPrivateCall.evaluate,op] using cont c hs bs
    | two l r =>
      have row : M (.run (.inl (.ready q (heads t)))) =
          .choose (.run (.inl (.sweep l 0 (heads t)))) (.run (.inl (.sweep r 0 (heads t)))) := by
        simp [M, TeamPrivateCompiler.code, TeamPrivateFragment.rows, TeamPrivateTape.code, op]
      simp only [Stops,op] at hs
      rw [FieldReplay.mem_choose_iff _ _ _ _ _ _ _ row]
      cases bs with
      | nil => simp [observe,TeamPrivateCall.evaluate,op]
      | cons b bits => cases b <;> simp [cont l hs.1, cont r hs.2, observe,TeamPrivateCall.evaluate,op]

/-- The compiled private verifier consumes exactly the native choices that lead
to the observed accepting halt, and the physical scalar is its terminal weight. -/
theorem private_leaf_iff (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (P : TapeTable Q Γ m)
    (start : Q) (w : TeamPrivateCompiler.Control Q m g → F) (raw : List Bool) (f ticks : ℕ)
    (hs : TapeStops P a.blank f start (input a.blank digit i raw))
    (ht : TeamPrivateInput.steps g raw + budget f (tracks a (input a.blank digit i raw)) ≤ ticks)
    (bits : List Bool) (v : F) :
    (bits,v) ∈ FieldReplay.leaves (TeamPrivateCompiler.code a digit i P start) w ticks
      (.load .start) (TeamPrivateInput.initial raw) ↔
      ∃ sg, observe (trackTable a P) f start (tracks a (input a.blank digit i raw)) bits = some sg ∧
        w (.result (some sg)) = v := by
  let entry (hs : Fin (m*g) → Bool) : TeamPrivateCompiler.Control Q m g := .run (.inl (.ready start hs))
  have load := TeamPrivateInput.native_runs a digit i raw (TeamPrivateCompiler.code a digit i P start) .load entry (by
    intro q h; cases q <;> first | rfl | simp [TeamPrivateInput.code] at h)
  let time := TeamPrivateInput.steps g raw
  have he : ticks = (ticks-time)+time := by dsimp [time]; omega
  rw [he, leaves_segment load]
  exact ready_leaf a digit i P start w _ _ _ ((track_stops_iff ..).mpr hs) _ (by dsimp [time]; omega) bits v

end FieldSelect

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FinitePrivateReturnTape
section
/-! # Canonical choice strings for finite-field private returns

On raw input, a physical private call accepts precisely the tape obtained by
prefixing the original native choices with the code of their actual return
class. Thus guessing the return class preserves every native path once.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldSelect

open TeamPrivateTape TeamPrivateValue
variable {Q Γ : Type} {F : Type*} {m g : ℕ}

/-- Observe the field output of a native finite-alphabet routine on exactly its
consumed choices. The halt uses one clock tick. -/
def nativeReturn (P : TapeTable Q Γ m) (blank : Γ) (w : Return Q Γ F m) :
    ℕ → Q → (Fin m → SymbolTape Γ) → List Bool → Option F
  | 0, _, _, _ => none
  | t+1, q, ts, bits => match P q (fun i => (ts i).head) with
    | .halt ok sign => if ok && bits.isEmpty then some (w q (fun i => (ts i).head) sign) else none
    | .one c => nativeReturn P blank w t c.next (c.apply blank ts) bits
    | .two l h => match bits with
      | [] => none
      | b :: tail => let c := if b then h else l; nativeReturn P blank w t c.next (c.apply blank ts) tail

private theorem observe_class [DecidableEq F] (a : Alphabet Γ g) (P : TapeTable Q Γ m)
    (w : Return Q Γ F m) (v : F) (f : ℕ) (q : Q) (ts : Fin m → SymbolTape Γ) (bs : List Bool) :
    observe (trackTable a (selectTable P w v)) f q (tracks a ts) bs =
      (if nativeReturn P a.blank w f q ts bs = some v then some false else none) := by
  classical
  induction f generalizing q ts bs with
  | zero => simp [observe,TeamPrivateCall.evaluate,nativeReturn]
  | succ f ih =>
    have heads_eq : (fun i : Fin m => a.read (fun j => heads (tracks a ts) (finProdFinEquiv (i,j)))) =
        (fun i => (ts i).head) := by
      funext i
      simpa only [heads,tracks,Equiv.symm_apply_apply,SymbolTape.track] using a.read_bits (ts i).head
    cases op : P q (fun i => (ts i).head) with
    | halt ok sign =>
      cases ok <;> cases bs <;> by_cases test : w q (fun i => (ts i).head) sign = v <;>
        simp [observe,TeamPrivateCall.evaluate,nativeReturn,trackTable,heads_eq,selectTable,op,test]
    | one c =>
      simp only [observe,TeamPrivateCall.evaluate,nativeReturn,trackTable,heads_eq,selectTable,op,tracks_apply]
      change observe _ f c.next (tracks a (c.apply a.blank ts)) bs = _
      rw [ih]
    | two l h =>
      cases bs with
      | nil => simp [observe,TeamPrivateCall.evaluate,nativeReturn,trackTable,heads_eq,selectTable,op]
      | cons b bs =>
        cases b
        · simp only [observe,TeamPrivateCall.evaluate,nativeReturn,trackTable,heads_eq,selectTable,op,
            Bool.false_eq_true,ite_false,tracks_apply]
          change observe _ f l.next (tracks a (l.apply a.blank ts)) bs = _
          rw [ih]
        · simp only [observe,TeamPrivateCall.evaluate,nativeReturn,trackTable,heads_eq,selectTable,op,
            ite_true,tracks_apply]
          change observe _ f h.next (tracks a (h.apply a.blank ts)) bs = _
          rw [ih]

variable [Field F] [Fintype F]

/-- The exact physical choice prefix for one field return. -/
noncomputable def returnTape (z : F) (bits : List Bool) : List Bool :=
  choiceTape (Fintype.card F - ((Fintype.equivFin F z).val + 1)) bits

/-- The real loader, output-class selector, finite-alphabet tape machine and cleanup
have exactly the native accepting paths. Only the prefix determined by the genuine
return element can pass, even when that element is zero. -/
theorem mem_call_iff (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (P : TapeTable Q Γ m)
    (w : Return Q Γ F m) (start : Q) (raw : List Bool) (f ticks : ℕ)
    (hs : TapeStops P a.blank f start (input a.blank digit i raw))
    (ht : TeamPrivateInput.steps g raw + budget f (tracks a (input a.blank digit i raw)) + Fintype.card F ≤ ticks)
    (tape : List Bool) (z : F) :
    (tape,z) ∈ FieldReplay.leaves (call a digit i P w start) callOutput ticks (.select (Fin.last _))
      (TeamPrivateInput.initial raw) ↔ ∃ bits,
      tape = returnTape z bits ∧ nativeReturn P a.blank w f start (input a.blank digit i raw) bits = some z := by
  classical
  let cls := (Fintype.equivFin F).symm
  let weight := fun (j : Fin (Fintype.card F)) (u : TeamPrivateCompiler.Control Q m g) =>
    if TeamPrivateCompiler.negative u then -(cls j) else cls j
  let ts := input a.blank digit i raw
  have body (j : Fin (Fintype.card F)) (skip : ℕ) (hj : j.val + skip + 1 = Fintype.card F) (bs : List Bool) :
      (bs,z) ∈ FieldReplay.leaves (classCode a digit i P w start j) (weight j) (ticks-(skip+1))
        (.load .start) (TeamPrivateInput.initial raw) ↔
      nativeReturn P a.blank w f start ts bs = some (cls j) ∧ cls j = z := by
    have hstop := (stops_iff P a.blank w f start ts (cls j)).mpr hs
    rw [classCode, private_leaf_iff a digit i _ start _ raw f _ hstop (by omega),observe_class]
    by_cases test : nativeReturn P a.blank w f start ts bs = some (cls j)
    · simp [weight,cls,TeamPrivateCompiler.negative,ts] at test ⊢
    · simp [weight,cls,TeamPrivateCompiler.negative,ts] at test ⊢
  change (tape,z) ∈ FieldReplay.leaves (code (classCode a digit i P w start) (.load .start)) (output weight) ticks
    (.select (Fin.last (Fintype.card F))) (TeamPrivateInput.initial raw) ↔ _
  refine (mem_selection_iff (classCode a digit i P w start) weight (.load .start) (TeamPrivateInput.initial raw) z
    (Fintype.card F) le_rfl ticks tape).trans ?_
  constructor
  · rintro ⟨j,skip,hj,bs,he,hm⟩
    obtain ⟨hv,hz⟩ := (body j skip hj bs).mp hm
    have heq : Fintype.equivFin F z = j := by rw [← hz]; exact (Fintype.equivFin F).apply_symm_apply j
    refine ⟨bs,?_,by simpa only [← hz] using hv⟩
    rw [he,returnTape,heq,show Fintype.card F - (j.val+1) = skip by omega]
  · rintro ⟨bs,he,hv⟩
    let j := Fintype.equivFin F z
    let skip := Fintype.card F - (j.val+1)
    have hj : j.val + skip + 1 = Fintype.card F := by have := j.isLt; dsimp [skip]; omega
    have hz : cls j = z := (Fintype.equivFin F).symm_apply_apply z
    exact ⟨j,skip,hj,bs,he,(body j skip hj bs).mpr ⟨by simpa only [hz] using hv,hz⟩⟩

end FieldSelect

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalCellTraceNative
section
/-! # Individual field returns of the cell's private stack-to-tape compiler

Each continuing stack instruction takes two native steps. The middle step
never branches. Hence each particular consumed binary tape, including an empty
tape and a successful scalar zero, has exactly its original stack return.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.CellTrace

open VPVNP.RAMTape TeamPrivateTape CellMacro.StackTape


variable {K Q : Type} {m : ℕ} [DecidableEq K] {F : Type*}

/-- Lift a stack terminal output to the native finite-state machine. Successful
terminal instructions occur only in a ready state. -/
def terminalOutput (weight : Q → F) : FieldSelect.Return (Control Q m) (Option Bool) F m
  | .ready q, _, _ => weight q
  | .idle q, _, _ | .write _ _ q, _, _ => weight q

/-- At twice the stack clock, each individual consumed choice tape gives exactly
the indicated field output in the installed multitape instruction table. -/
theorem nativeReturn_iff (e : K ≃ Fin m) (C : StackCode K Q) (neg : Q → Bool) (weight : Q → F)
    (fuel : ℕ) (q : Q) (t : Fin m → SymbolTape (Option Bool)) (bs : List Bool) (z : F) :
    FieldSelect.nativeReturn (table e C neg) none (terminalOutput weight) (2*fuel) (.ready q) t bs = some z ↔
      (bs,z) ∈ FieldReplay.leaves C weight fuel q (values e t) := by
  classical
  have idle (q : Control Q m) (t : Fin m → SymbolTape (Option Bool)) :
      (⟨q,fun i => (t i).head,fun _ => none⟩ : TapeCommand _ _ m).apply none t = t := stay_eq t q
  induction fuel generalizing q t bs with
  | zero => simp [FieldSelect.nativeReturn,FieldReplay.leaves]
  | succ fuel ih =>
    rw [Nat.mul_succ]
    cases h : C q with
    | halt ok =>
      cases ok <;> cases bs <;> simp [FieldSelect.nativeReturn,FieldReplay.leaves,table,h,terminalOutput,eq_comm]
    | goto r =>
      simp only [FieldSelect.nativeReturn,table,h,FieldReplay.leaves,stay]
      exact ih r t bs
    | choose l r =>
      rw [FieldReplay.mem_choose_iff C weight fuel q _ l r h]
      cases bs with
      | nil => simp [FieldSelect.nativeReturn,table,h]
      | cons b bs =>
        cases b
        · simpa [FieldSelect.nativeReturn,table,h,stay,idle] using ih l t bs
        · simpa [FieldSelect.nativeReturn,table,h,stay,idle] using ih r t bs
    | pop k f =>
      let u := (pop f (e k) (head t)).apply none t
      have hp := ih (f (head t (e k))) u bs
      simp only [FieldSelect.nativeReturn,table,h,FieldReplay.leaves]
      rw [← pop_eq e k f t,head_eq]
      exact hp
    | push k b r =>
      let u := (seek r (e k) b (head t)).apply none t
      have hp := ih r ((write r (e k) b (head u)).apply none u) bs
      simp only [FieldSelect.nativeReturn,table,h,FieldReplay.leaves]
      rw [← push_eq e k b r t]
      exact hp

end FiniteDiagonal.CellTrace

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0225x0
section


-- SOURCE OAI.Computability.BorderVNP.ShortenStaticRowHoles
section
/-! # Reading unused positions in the three old-band rectangles

A public row is occupied exactly when its old cable exists and the band's
selection agrees with the rectangle. The padded presentation places every
other position at its reserved dummy site as a loop of width zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows

open Crossing SeedIntervals CombiningStep
open scoped Classical

variable {D m nEdges nSeeds : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

def withinBand (row : Fin nEdges) (b : Band D) : Fin (nEdges*(2*D+1)) :=
  finProdFinEquiv (row, bandRow D b)

private theorem withinBand_eq {r r' : Fin nEdges} {b b' : Band D}
    (h : (withinBand r b).val = (withinBand r' b').val) : r = r' ∧ b = b' := by
  have hp := finProdFinEquiv.injective (Fin.ext h : withinBand r b = withinBand r' b')
  exact ⟨congrArg Prod.fst hp, (bandRow D).injective (congrArg Prod.snd hp)⟩

/-- Candidate public row for an old band. Kinds zero and one name its two
hooks, and kind two names its retained cable. -/
def bandCandidate (nSeeds : ℕ) (kind : Fin 3) (row : Fin nEdges) (b : Band D) :
    Fin (edgeCapacity e nEdges nSeeds) :=
  ⟨kind.val*(nEdges*(2*D+1)) + (withinBand row b).val, by
    have h := (withinBand row b).isLt
    have hk : kind.val ≤ 2 := by omega
    have hmul := Nat.mul_le_mul_right (nEdges*(2*D+1)) hk
    dsimp only [edgeCapacity]
    omega⟩

/-- The public candidate number uses only the old row, the band number and the fixed stride. -/
theorem bandCandidate_val (kind : Fin 3) (row : Fin nEdges) (b : Band D) :
    (bandCandidate e nSeeds kind row b).val =
      kind.val*(nEdges*(2*D+1)) + ((bandRow D b).val + (2*D+1)*row.val) := rfl

variable [NeZero D] {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable (old : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)

/-- The two hook names of every selected old band agree with their public candidates. -/
theorem hook_candidate (c : ↥((partition p.layout bin perm m).selected)) :
    edgeRows e p bin perm old seed (.inl (.inl c)) = bandCandidate e nSeeds 0 (old c.val.1) c.val.2 ∧
    edgeRows e p bin perm old seed (.inl (.inr c)) = bandCandidate e nSeeds 1 (old c.val.1) c.val.2 := by
  constructor <;> apply Fin.ext
  · simp only [bandCandidate, Fin.val_zero, zero_mul, zero_add]
    rfl
  · simp only [bandCandidate, Fin.val_one, one_mul]
    rfl

/-- Every unselected old band is named by its kind-two candidate. -/
theorem retained_candidate
    (c : {c : (layout p.layout bin perm m).Edge // c ∉ (partition p.layout bin perm m).selected}) :
    edgeRows e p bin perm old seed (.inr (.inl c)) = bandCandidate e nSeeds 2 (old c.val.1) c.val.2 := by
  apply Fin.ext
  rw [retainedRow, bandCandidate_val]
  simp only [bandAddress]
  omega

omit [NeZero D] in
private theorem candidate_inj {k k' : Fin 3} {r r' : Fin nEdges} {b b' : Band D}
    (hc : bandCandidate e nSeeds k r b = bandCandidate e nSeeds k' r' b') :
    k = k' ∧ r = r' ∧ b = b' := by
  have hval := congrArg Fin.val hc
  change k.val*(nEdges*(2*D+1)) + (withinBand r b).val =
    k'.val*(nEdges*(2*D+1)) + (withinBand r' b').val at hval
  have h := (withinBand r b).isLt
  have h' := (withinBand r' b').isLt
  have hk : k = k' := by
    fin_cases k <;> fin_cases k' <;> simp_all <;> omega
  subst k'
  exact ⟨rfl, withinBand_eq (Nat.add_left_cancel hval)⟩

/-- Occupancy of all three static rectangles, including old row names that
have no cable. The selected bands appear only in kinds zero and one. -/
theorem bandCandidate_mem_iff (k : Fin 3) (r : Fin nEdges) (b : Band D) :
    bandCandidate e nSeeds k r b ∈ Set.range (edgeRows e p bin perm old seed) ↔
      ∃ c : p.layout.Edge, old c = r ∧ ((c,b) ∈ (partition p.layout bin perm m).selected ↔ k.val < 2) := by
  constructor
  · rintro ⟨(u|u),hu⟩
    · rcases u with c | c
      · obtain ⟨hk,hr,hb⟩ := candidate_inj e ((hook_candidate e p bin perm old seed c).1.symm.trans hu)
        exact ⟨c.val.1,hr, by rw [← hb, ← hk]; exact iff_of_true c.property (by decide)⟩
      · obtain ⟨hk,hr,hb⟩ := candidate_inj e ((hook_candidate e p bin perm old seed c).2.symm.trans hu)
        exact ⟨c.val.1,hr, by rw [← hb, ← hk]; exact iff_of_true c.property (by decide)⟩
    · rcases u with c | ⟨a,c⟩
      · obtain ⟨hk,hr,hb⟩ := candidate_inj e ((retained_candidate e p bin perm old seed c).symm.trans hu)
        exact ⟨c.val.1,hr, by rw [← hb, ← hk]; exact iff_of_false c.property (by decide)⟩
      · have hx := congrArg Fin.val hu
        rw [bankRow] at hx
        change _ = k.val*(nEdges*(2*D+1)) + (withinBand r b).val at hx
        have hr := (withinBand r b).isLt
        have hmul := Nat.mul_le_mul_right (nEdges*(2*D+1)) (show k.val ≤ 2 by omega)
        omega
  · rintro ⟨c,rfl,hc⟩
    fin_cases k
    · let v : ↥((partition p.layout bin perm m).selected) := ⟨(c,b),hc.mpr (by decide)⟩
      exact ⟨.inl (.inl v),(hook_candidate e p bin perm old seed v).1⟩
    · let v : ↥((partition p.layout bin perm m).selected) := ⟨(c,b),hc.mpr (by decide)⟩
      exact ⟨.inl (.inr v),(hook_candidate e p bin perm old seed v).2⟩
    · let v : {z : (layout p.layout bin perm m).Edge // z ∉ (partition p.layout bin perm m).selected} :=
        ⟨(c,b),fun h => (by decide : ¬(2 : Fin 3).val < 2) (hc.mp h)⟩
      exact ⟨.inr (.inl v),retained_candidate e p bin perm old seed v⟩

/-- A missing input cable leaves all three candidate rectangles unoccupied. -/
theorem bandCandidate_missing (k : Fin 3) (r : Fin nEdges) (b : Band D) (hr : r ∉ Set.range old) :
    bandCandidate e nSeeds k r b ∉ Set.range (edgeRows e p bin perm old seed) := by
  intro h
  obtain ⟨c,hc,_⟩ := (bandCandidate_mem_iff e p bin perm old seed k r b).mp h
  exact hr ⟨c,hc⟩

/-- At an occupied old row, a rectangle of the wrong kind stays empty. -/
theorem bandCandidate_wrong_kind (k : Fin 3) (c : p.layout.Edge) (b : Band D)
    (wrong : ¬((c,b) ∈ (partition p.layout bin perm m).selected ↔ k.val < 2)) :
    bandCandidate e nSeeds k (old c) b ∉ Set.range (edgeRows e p bin perm old seed) := by
  intro h
  obtain ⟨u,hu,hkind⟩ := (bandCandidate_mem_iff e p bin perm old seed k (old c) b).mp h
  exact wrong (old.injective hu ▸ hkind)

/-- The real padded output gives dummy endpoints and width zero exactly as
required when the old row is missing or its band belongs in another rectangle. -/
theorem bandCandidate_hole (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A)
    (k : Fin 3) (r : Fin nEdges) (b : Band D)
    (hole : ¬∃ c : p.layout.Edge, old c = r ∧ ((c,b) ∈ (partition p.layout bin perm m).selected ↔ k.val < 2)) :
    let N := (output e p bin perm positive first q).layout
    let L := Packing.Names.layout N (outputRows e p bin perm positive first q old seed) dummy
    let i := Packing.Names.rowSlot (bandCandidate e nSeeds k r b)
    L.src i = dummy i ∧ L.dst i = dummy i ∧ L.width i = 0 :=
  Packing.Names.unused_row (output e p bin perm positive first q).layout
    (outputRows e p bin perm positive first q old seed) dummy (bandCandidate e nSeeds k r b)
    (fun h => hole ((bandCandidate_mem_iff e p bin perm old seed k r b).mp h))

end Shortening.StaticRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenHookCellBank
section
/-!
# Hook equality records in the concrete compact cell bank

At either end of a hook, one equality record reads the appropriate slice of
that fine site's staging area and the actual physical wire. An internal
wire reads its canonical shared guess; a crossing wire reads the cell's
supplied endpoint word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing Packing CellSparse

/-- Relative start in the old site or the crossing-terminal staging word. -/
def CutDescriptor.stageOffset (d : CutDescriptor) (oldEnd : Bool) : ℕ :=
  if oldEnd then d.localStart else d.ordinal

variable {D edges ports sites : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (L : Network D P bits)
variable {C : Type} (cell : L.Site → C) (c : C) (edgeID : L.Edge ↪ Fin edges) (portID : P ↪ Fin ports)
variable (siteID : L.Site ↪ Fin sites) (aux : L.Site → ℕ)
variable (v : {v : L.Site // cell v = c}) (wire : {e : L.Edge // L.src e = v.val ∨ L.dst e = v.val})

/-- One fine site's staged word and its incident hook are tied inside the same cell's bank. -/
noncomputable def stagedHookRecord (d : CutDescriptor) (oldEnd : Bool) (base : ℕ) : Record :=
  let stage : Port := ⟨CellAddresses.siteBase L cell c siteID aux v + base,0,1⟩
  let canonical : Port := ⟨CellAddresses.wireBase L cell c edgeID portID aux v wire,0,1⟩
  d.hookRow oldEnd 1 stage canonical

/-- Exact sparse-record semantics on the three physical stack blocks, for both fine ends
and both internal and crossing physical hook cables. -/
theorem stagedHookRecord_valid (d : CutDescriptor) (oldEnd : Bool) (base : ℕ)
    (hw : L.width wire.val = d.span) (hroom : base + d.stageOffset oldEnd + d.span ≤ aux v.val)
    (boxes : List (List Factor)) (guessed : Fin (CellAddresses.guessedSize L cell c) → Bool)
    (staged : Fin (CellAddresses.siteSize L cell c aux) → Bool)
    (supplied : Fin (CellAddresses.suppliedSize L cell c) → Bool) :
    (stagedHookRecord L cell c edgeID portID siteID aux v wire d oldEnd base).Valid boxes
      (lookup (CellAddresses.bank L cell c aux guessed staged supplied)) ↔
    ∀ i : Fin d.span, CellAddresses.siteWords L cell c siteID aux staged v
        ⟨base + d.stageOffset oldEnd + i.val,by omega⟩ =
      (CellAddresses.wire L cell c edgeID portID v wire (Fin.cast hw.symm i)).elim guessed supplied := by
  let read := lookup (CellAddresses.bank L cell c aux guessed staged supplied)
  let stage : Port := ⟨CellAddresses.siteBase L cell c siteID aux v + base,0,1⟩
  let canonical : Port := ⟨CellAddresses.wireBase L cell c edgeID portID aux v wire,0,1⟩
  let sp := if oldEnd then d.oldPort stage else d.terminalPort stage
  have hs (i : Fin d.span) : read (sp.atBit 0 i.val) =
      CellAddresses.siteWords L cell c siteID aux staged v ⟨base + d.stageOffset oldEnd + i.val,by omega⟩ := by
    have he : sp.atBit 0 i.val = CellAddresses.siteBase L cell c siteID aux v + (base + d.stageOffset oldEnd + i.val) := by
      cases oldEnd <;> simp [sp,stage,CutDescriptor.oldPort,CutDescriptor.terminalPort,
        CutDescriptor.slice,CutDescriptor.stageOffset,Port.atBit,Nat.add_assoc]
    rw [he]
    exact CellAddresses.site_at L cell c aux siteID guessed staged supplied v ⟨base + d.stageOffset oldEnd + i.val, by omega⟩
  have hd (i : Fin d.span) : read (canonical.atBit 0 i.val) =
      (CellAddresses.wire L cell c edgeID portID v wire (Fin.cast hw.symm i)).elim guessed supplied := by
    have he : canonical.atBit 0 i.val = CellAddresses.wireBase L cell c edgeID portID aux v wire + i.val := by
      simp [canonical,Port.atBit]
    rw [he]
    exact CellAddresses.wire_at L cell c edgeID portID aux guessed staged supplied v wire (Fin.cast hw.symm i)
  change (∀ copy < 1, ∀ i < d.span, read (sp.atBit copy i) = read (canonical.atBit copy i)) ↔ _
  constructor
  · intro h i
    exact (hs i).symm.trans ((h 0 Nat.zero_lt_one i.val i.isLt).trans (hd i))
  · intro h copy hc i hi
    obtain rfl : copy = 0 := by omega
    exact (hs ⟨i,hi⟩).trans ((h ⟨i,hi⟩).trans (hd ⟨i,hi⟩).symm)

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPhysicalHookBank
section
/-!
# The two local staging checks on every sewn seed hook

The old end and inserted terminal are addressed separately in their own
cells. The layout supplies the physical hook and the proven split width,
so the local sparse record needs only the site's staging-word base.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows

open Crossing SeedIntervals CombiningStep Packing CellSparse

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ} (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
variable (first : Fin D × Bool) (q : Counts e p bin perm) (binName : A → ℕ)

/-- Site receiving one of the two local checks on an incident wire. -/
def incidentSite {H : Type} {b : H → ℕ} (N : Network D H b) (z : N.Edge) (oldEnd : Bool) : N.Site :=
  if oldEnd then N.src z else N.dst z

/-- The named physical wire at its chosen incident site. -/
def incidentWire {H : Type} {b : H → ℕ} (N : Network D H b) (z : N.Edge) (oldEnd : Bool) :
    {u : N.Edge // N.src u = incidentSite N z oldEnd ∨ N.dst u = incidentSite N z oldEnd} :=
  ⟨z,by cases oldEnd <;> simp [incidentSite]⟩

/-- Reading either endpoint's record in the compact cell stack is exactly its site staging
read equated to the guessed or supplied physical hook word. Width comes from the actual
sorted allocator; each endpoint uses its own cell and its own stage base. -/
theorem physicalHookRecord_valid (a : A) (d : Fin D)
    (u : {u : p.layout.Edge // bin u = some (perm d a)}) (source oldEnd : Bool)
    {C : Type} (cell : SiteShape e p A → C) {ns ne np : ℕ}
    (siteID : SiteShape e p A ↪ Fin ns) (edgeID : EdgeShape e p bin perm ↪ Fin ne) (portID : P ↪ Fin np)
    (aux : SiteShape e p A → ℕ) (base : ℕ) :
    let L := (output e p bin perm positive first q).layout
    let z := seedHook e p bin perm a d u source
    let v := incidentSite L z oldEnd
    let c := cell v
    let desc := descriptor p.layout bin perm m binName u (some (d,true))
    let hwidth := (hook_fields e p bin perm positive first q binName a d u source).2.2
    ∀ (room : base + desc.stageOffset oldEnd + desc.span ≤ aux v) (boxes : List (List Factor))
      (g : Fin (CellAddresses.guessedSize L cell c) → Bool) (s : Fin (CellAddresses.siteSize L cell c aux) → Bool)
      (x : Fin (CellAddresses.suppliedSize L cell c) → Bool),
      (stagedHookRecord L cell c edgeID portID siteID aux ⟨v,rfl⟩ (incidentWire L z oldEnd) desc oldEnd base).Valid
        boxes (lookup (CellAddresses.bank L cell c aux g s x)) ↔
      ∀ i : Fin desc.span, CellAddresses.siteWords L cell c siteID aux s ⟨v,rfl⟩
        ⟨base + desc.stageOffset oldEnd + i.val,(Nat.add_lt_add_left i.isLt _).trans_le room⟩ =
        (CellAddresses.wire L cell c edgeID portID ⟨v,rfl⟩ (incidentWire L z oldEnd)
          (Fin.cast hwidth.symm i)).elim g x := by
  intro L z v c desc hw room boxes g s x
  exact stagedHookRecord_valid L cell c edgeID portID siteID aux ⟨v,rfl⟩ (incidentWire L z oldEnd)
    desc oldEnd base hw room boxes g s x

end Shortening.StaticRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankSiteView
section
/-! # Physical word views at the two ends of a sewn cable

Each cell supplies its internal guesses, staging bits and received words. Reading
the packed port at either end gives the corresponding site-local physical
assignment at the same cable lane.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankSite

open Crossing CellSparse Shortening.StaticRows
open scoped Classical

variable {D : ℕ} {P C : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → C)
variable (aux : N.Site → ℕ)

/-- The three blocks of the arbitrary bit assignment in each owning cell. -/
structure CellBanks where
  /-- Internal cable bits are guessed once per cell. -/
  guessed : ∀ c, Fin (CellAddresses.guessedSize N cell c) → Bool
  /-- Auxiliary words reserved for all sites in the cell. -/
  staged : ∀ c, Fin (CellAddresses.siteSize N cell c aux) → Bool
  /-- Endpoint and exterior data supplied to the owning cell. -/
  supplied : ∀ c, Fin (CellAddresses.suppliedSize N cell c) → Bool

variable {N cell aux} (W : CellBanks N cell aux) {ne np : ℕ} (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)

/-- The bank queried by a sparse record at a fine site. -/
noncomputable def CellBanks.read (v : N.Site) : ℕ → Bool :=
  let c := cell v
  lookup (CellAddresses.bank N cell c aux (W.guessed c) (W.staged c) (W.supplied c))

/-- The complete assignment obtained by extending the site's local physical wire values. -/
noncomputable def CellBanks.wires (v : N.Site) : N.Assignment :=
  let c := cell v
  CellAddresses.assignment N cell c edgeID portID (W.guessed c) (W.supplied c)

variable (N cell aux)

/-- The actual cable word base at the named source or destination. -/
noncomputable def cableBase (z : N.Edge) (src : Bool) : ℕ :=
  let v := incidentSite N z src
  CellAddresses.wireBase N cell (cell v) edgeID portID aux ⟨v,rfl⟩ (incidentWire N z src)

/-- The canonical contiguous bit at either end is precisely the chosen physical
assignment. Self-loops share their one guessed cable word. -/
theorem cable_read (z : N.Edge) (src : Bool) (k : Fin (N.width z)) :
    W.read (incidentSite N z src) (cableBase N cell aux edgeID portID z src+k.val) =
      W.wires edgeID portID (incidentSite N z src) z k := by
  let v := incidentSite N z src
  exact CellAddresses.assignment_at N cell (cell v) edgeID portID aux (W.guessed _) (W.staged _) (W.supplied _)
    ⟨v,rfl⟩ (incidentWire N z src) k

end Packing.BankSite

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamPublicStartup
section
/-! # Public RAM registers from the remaining literal bits

The retained physical start-address word has one extra high bit for the paired sorting
records. The startup measures that word and drops one width marker before decoding the
public register bank. The rest of the literal remains available to the routing parser.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPublicStartup

open VPVNP VPVNP.RAMTape VPVNP.BurstRAM

variable {w k : ℕ}

/-- Existing entry workspace and the logical public operand workspace. -/
abbrev Port (k : ℕ) := TeamTapeInput.Entry.Port ⊕ TeamPublicWords.Port k

abbrev peek : Port k := .inl (.inl (.peek .input))
abbrev start : Port k := .inl (.inr .start)
abbrev width : Port k := .inr .width
abbrev tmp : Port k := .inr .tmp

/-- The logical public-word reader consumes the literal remainder. -/
def readPort : TeamPublicWords.Port k → Port k
  | .input => peek
  | p => .inr p

private theorem read_injective : Function.Injective (readPort (k := k)) := by
  intro a b h; cases a <;> cases b <;> simp_all [readPort]

def removeMarker : FiniteRoutine (Port k) :=
  FiniteRoutine.ofRoutine (Routine.popCase width (Routine.halt false) (Routine.halt false) Routine.ret)

/-- Measure the retained physical address width and decode each fixed public register. -/
def program (k : ℕ) : FiniteRoutine (Port k) :=
  ((WordCopy.mapWord tmp width (fun _ => true) start).followedBy removeMarker).followedBy
    ((TeamPublicWords.program k).onPorts readPort)

/-- The output of the fixed physical public-operand loader. -/
def loaded (s : Stacks (Port k)) (pub : Fin k → Word w) (tail : List Bool) : Stacks (Port k)
  | .inl (.inl (.peek .input)) => tail
  | .inr .width => List.replicate w true
  | .inr (.pub i) => wordBits (pub i)
  | p => s p

/-- The loader reads its actual logical word width from the already decoded physical start
word. It consumes exactly the contiguous public fields and preserves the record buffer,
routing stream and all unrelated workspace. -/
theorem runs (s : Stacks (Port k)) (pub : Fin k → Word w) (tail : List Bool)
    (hs : (s start).length = w+1) (hi : s peek = TeamPublicWords.bytes pub ++ tail)
    (hw : s width = []) (ht : s tmp = []) (hp : ∀ i, s (.inr (.pub i)) = []) :
    (program k).Runs ((5*(w+1)+2+2) + (k*(6*w+2)+1)) s (loaded s pub tail) := by
  let marked := Function.update s width (List.replicate (w+1) true)
  let ready := Function.update s width (List.replicate w true)
  have measure : (WordCopy.mapWord tmp width (fun _ => true) start).Runs (5*(w+1)+2) s marked := by
    simpa only [hs, hw, marked, List.map_const', List.reverse_replicate, List.append_nil] using
      WordCopy.mapWord_run tmp width (fun _ => true) (show (start : Port k) ≠ tmp from by intro e; cases e)
        (by intro e; cases e) (by intro e; cases e) s ht
  have marker : marked width = true :: List.replicate w true := by simp [marked, List.replicate_succ]
  have one : (removeMarker (k := k)).Runs 2 marked ready := by
    change (Routine.popCase width (Routine.halt false) (Routine.halt false) Routine.ret).Runs 2 marked ready
    simpa only [marked, ready, Function.update_idem] using
      Routine.runs_popCase_true width (Routine.halt false) (Routine.halt false) Routine.ret marker
        (Routine.runs_ret (Function.update marked width (List.replicate w true)))
  let small := ready ∘ readPort
  have smallRun := TeamPublicWords.runs small pub tail (by simpa [small, ready, readPort] using hi)
    (by simp [small, ready, readPort]) (by simpa [small, ready, readPort] using ht)
    (fun i => by simpa [small, ready, readPort] using hp i)
  have read : ((TeamPublicWords.program k).onPorts readPort).Runs (k*(6*w+2)+1) ready (loaded s pub tail) := by
    apply (TeamPublicWords.program k).runs_onPorts_framed read_injective smallRun (fun _ => rfl)
    · intro p; cases p <;> simp [small, loaded, readPort, ready]
    · intro p h
      have hn := Ne.symm (h .input)
      have hwidth := Ne.symm (h .width)
      have hpub (i) := Ne.symm (h (.pub i))
      rcases p with p | p
      · rcases p with p | p
        · rcases p with p | p | _ | _ | _ <;> first | cases p <;> simp_all [readPort, loaded, ready, peek, width] | simp [loaded, ready]
        · rfl
      · cases p <;> simp_all [readPort, loaded, ready, peek, width]
  exact (measure.followedBy one).followedBy read

end TeamPublicStartup

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamEventRecords
section
/-! # From physical callback rows to the chronological team transcript

The register interpreter chooses a list of old words for each event. Zipping this list
with its prescribed memory accesses reconstructs the four logical fields tested by the
global sorter. The same reconstruction applies across all instruction and block boundaries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamEventRecords

open VPVNP RAMSerialization TeamRAM
open BurstRAM (Word Memory)
variable {w : ℕ}

/-- Reconstruct the four fields at an instruction from its chosen previous words. -/
def eventFields (t : ℕ) (e : Event w) : List (TeamRecords.Record (Word w)) :=
  List.zipWith TeamRecords.Access.record (e.action.accesses t) e.old

/-- Chronological concatenation of the fields produced at each charged instruction. -/
def historyFields : ℕ → List (Event w) → List (TeamRecords.Record (Word w))
  | _, [] => []
  | t, e :: es => eventFields t e ++ historyFields (t+(1+e.action.extra)) es

private theorem zip_old {α : Type*} (as : List (TeamRecords.Access α)) (vs : List α)
    (h : as.length = vs.length) :
    (as.zipWith TeamRecords.Access.record vs).map TeamRecords.Record.before = vs ∧
      TeamRecords.Matches as (as.zipWith TeamRecords.Access.record vs) := by
  induction as generalizing vs with
  | nil => have he := List.length_eq_zero_iff.mp h.symm; subst vs; exact ⟨rfl,.nil⟩
  | cons a as ih =>
    cases vs with
    | nil => simp at h
    | cons v vs =>
      obtain ⟨ho,hm⟩ := ih vs (Nat.succ.inj h)
      exact ⟨congrArg (v :: ·) ho,.cons rfl hm⟩

/-- The number of probes specified by an action is independent of its starting clock. -/
theorem access_length (act : TeamTranscript.Action (Word w)) (t : ℕ) :
    (act.accesses t).length = match act with
      | .ordinary none => 0
      | .ordinary (some _) => 1
      | .burst _ q => q := by
  cases act with
  | ordinary v => cases v <;> rfl
  | burst a q =>
    change (TeamRecords.readBurst (Word := Word w) a t q).length = q
    induction q generalizing a t with
    | zero => rfl
    | succ q ih => exact congrArg (·+1) (ih (t+1) (a+1))

/-- Each locally executed instruction supplies exactly one previous word per access. -/
theorem arity_of_advance {S : Type*} (i : Instr w S) (e : Event w) (next : S)
    (act : i.action = some e.action) (go : i.advance e.choices e.old = some (next,e.sign))
    (t : ℕ) : (e.action.accesses t).length = e.old.length := by
  rcases e with ⟨ac,vs,bs,sg⟩
  cases i with
  | accept | reject => contradiction
  | call a q run nxt =>
    change (if a.val+q ≤ 2^w then some (.burst a.val q) else none) = some ac at act
    split at act <;> try contradiction
    cases act
    change (if vs.length = q then (run vs bs).map _ else none) = some _ at go
    split at go <;> try contradiction
    rw [access_length]; exact ‹vs.length=q›.symm
  | localStep nxt sign | choose nxt | load a nxt | store a v nxt =>
    cases act
    cases vs with
    | nil => cases bs <;> first | rfl | contradiction
    | cons v vs =>
      cases bs with
      | nil => cases vs <;> first | rfl | contradiction
      | cons b bs => cases bs <;> cases vs <;> first | rfl | contradiction

/-- Local register replay has the exact per-event word counts, including signed calls. -/
theorem arity_of_local {S : Type*} {P : S → Instr w S} {s : S} {es : List (Event w)}
    (h : Local P s es) : ∀ e ∈ es, ∀ t, (e.action.accesses t).length = e.old.length := by
  induction es generalizing s with
  | nil => simp
  | cons e es ih =>
    obtain ⟨act,next,go,rest⟩ := h
    intro f hf t
    rcases List.mem_cons.mp hf with rfl | hf
    · exact arity_of_advance _ _ _ act go t
    · exact ih rest _ hf t

/-- A physically reconstructed history satisfies both local field matching and the exact
segmentation and old-word readout required by the native RAM path predicate. -/
theorem history_spec (t : ℕ) (es : List (Event w))
    (arity : ∀ e ∈ es, ∀ i, (e.action.accesses i).length = e.old.length) :
    TeamRecords.Matches (TeamTranscript.probes Event.action t es) (historyFields t es) ∧
      Claims t es (historyFields t es) := by
  induction es generalizing t with
  | nil => exact ⟨.nil,rfl⟩
  | cons e es ih =>
    have hs := arity e (.head _) t
    obtain ⟨fields,matchHead⟩ := zip_old (e.action.accesses t) e.old hs
    obtain ⟨matchTail,claimsTail⟩ := ih (t+(1+e.action.extra))
      (fun x hx => arity x (List.mem_cons_of_mem _ hx))
    have hlen : (eventFields t e).length = (e.action.accesses t).length := matchHead.length_eq.symm
    refine ⟨List.rel_append matchHead matchTail, ?_⟩
    simpa only [Claims,historyFields,←hlen,List.take_left,List.drop_left] using And.intro (show (eventFields t e).map TeamRecords.Record.before = e.old from fields) claimsTail

private theorem zip_eq_of_matches {α : Type*} {as : List (TeamRecords.Access α)} {rs : List (TeamRecords.Record α)}
    (h : TeamRecords.Matches as rs) :
    as.zipWith TeamRecords.Access.record (rs.map TeamRecords.Record.before) = rs := by
  induction h with
  | nil => rfl
  | cons h _ ih => exact congrArg₂ List.cons h.symm ih

/-- The matched, segmented chronological fields are uniquely reconstructed from the
actual instruction events, with no freedom in any sorting payload. -/
theorem history_eq_of_claims (t : ℕ) (es : List (Event w)) (rs : List (TeamRecords.Record (Word w)))
    (matchRows : TeamRecords.Matches (TeamTranscript.probes Event.action t es) rs)
    (claims : Claims t es rs) : historyFields t es = rs := by
  induction es generalizing t rs with
  | nil => exact claims.symm
  | cons e es ih =>
    let n := (e.action.accesses t).length
    obtain ⟨fields,rest⟩ := claims
    have h := List.forall₂_take n matchRows
    have h' := List.forall₂_drop n matchRows
    simp only [TeamTranscript.probes,n,List.take_left] at h
    simp only [TeamTranscript.probes,n,List.drop_left] at h'
    have one : eventFields t e = rs.take n := by
      unfold eventFields
      rw [← fields]
      exact zip_eq_of_matches h
    rw [historyFields,one,ih _ _ h' rest,List.take_append_drop]

/-- Exact chronological memory correctness of the reconstructed event fields. -/
theorem history_eq_transcript_iff {S : Type*} {P : S → Instr w S} {s : S} {es : List (Event w)}
    (localRun : Local P s es) (m : Memory w) (t : ℕ) :
    historyFields t es = TeamRecords.transcript m (TeamTranscript.probes Event.action t es) ↔ Correct m es := by
  have hc := (history_spec t es (arity_of_local localRun)).2
  rw [← claims_transcript_iff m t es]
  exact ⟨fun h => h ▸ hc, history_eq_of_claims t es _ (TeamRecords.matches_transcript ..)⟩

/-- Consecutive blocks reassemble at their charged global times, even if either block is
empty. The result is independent of where the legal handoffs were placed. -/
theorem history_append (t : ℕ) (xs ys : List (Event w)) :
    historyFields t (xs++ys) = historyFields t xs ++
      historyFields (t + RAMBuckets.cost (fun e => e.action.extra) xs) ys := by
  induction xs generalizing t with
  | nil => simp [historyFields,RAMBuckets.cost]
  | cons e es ih =>
    simp only [List.cons_append,historyFields,ih,RAMBuckets.cost,List.append_assoc]
    simp only [Nat.add_assoc]

/-- The logical burst fields are exactly the ones encoded by the physical iterator. -/
theorem burst_fields (a t : ℕ) (vs : List (Word w)) (bs : List Bool) (sg : Sign) :
    eventFields t ⟨.burst a vs.length,vs,bs,sg⟩ = TeamBurstProbe.claimed a t vs := by
  induction vs generalizing a t with
  | nil => rfl
  | cons v vs ih => exact congrArg (⟨a,t,v,v⟩ :: ·) (ih (a+1) (t+1))

/-- Both real sorting slots produced by the physical ordinary load/store implement its
logical event, including the checked previous word on an overwrite. -/
theorem ordinary_decode {r : ℕ} (op : TeamMemoryCallback.Op r) (reg : Fin r → Word w)
    (t old : Word w) (bs : List Bool) (sg : Sign) :
    let act : TeamTranscript.Action (Word w) := .ordinary (some ((reg op.addr).val,
      match op with | .load .. => none | .store _ src => some (reg src)))
    ((TeamMemoryCallback.pair op reg t old).map WordRecord.record) =
      ((eventFields t.val ⟨act,[old],bs,sg⟩).map TeamProbeEmit.widenRecord).flatMap TeamRecords.pair := by
  cases op <;> rfl

/-- The physical consecutive-read slots and the ordinary slots use precisely the same
reconstruction from event fields, with the common widened sorter representation. -/
theorem burst_decode (a t : Word w) (vs : List (Word w)) (bs : List Bool) (sg : Sign)
    (ha : a.val+vs.length ≤ 2^w) (ht : t.val+vs.length ≤ 2^w) :
    (TeamBurstProbe.records a t vs).map WordRecord.record =
      ((eventFields t.val ⟨.burst a.val vs.length,vs,bs,sg⟩).map TeamProbeEmit.widenRecord).flatMap TeamRecords.pair := by
  rw [burst_fields]
  exact TeamBurstProbe.records_decode _ _ _ ha ht

/-- The physical read/write fields seen after deserializing the sorter's paired slots. -/
def physicalFields (t : ℕ) (e : Event w) : List (RAMMemory.Record (Word (w+1))) :=
  ((eventFields t e).map TeamProbeEmit.widenRecord).flatMap TeamRecords.pair

def pack (x : RAMMemory.Record (Word w)) : WordRecord w :=
  ⟨x.kind, Fin.ofNat (2^w) x.address, x.value, Fin.ofNat (2^w) x.startCost, Fin.ofNat (2^w) x.ordinal⟩

private theorem pack_record (r : WordRecord w) : pack r.record = r := by
  obtain ⟨k,a,v,t,i⟩ := r
  have bounded (x : Word w) : Fin.ofNat (2^w) x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
  simp only [pack,WordRecord.record,bounded]

/-- Typed sorter slots reconstructed from the physical fields. On every admitted memory
callback these are exactly the emitted words. -/
def physicalSlots (t : ℕ) (e : Event w) : List (WordRecord (w+1)) :=
  (physicalFields t e).map pack

/-- All physical slots appended by a local block at its charged starting tick. -/
def historySlots : ℕ → List (Event w) → List (WordRecord (w+1))
  | _, [] => []
  | t, e :: es => physicalSlots t e ++ historySlots (t+(1+e.action.extra)) es

/-- A verified decode determines the complete typed buffer append, without extra framing
or bounds hypotheses. -/
theorem physicalSlots_of_decode (t : ℕ) (e : Event w) (slots : List (WordRecord (w+1)))
    (h : slots.map WordRecord.record = physicalFields t e) : physicalSlots t e = slots := by
  rw [physicalSlots,← h,List.map_map]
  simp only [Function.comp_def,pack_record]
  exact List.map_id slots

/-- The staged ordinary callback appends exactly these typed words. -/
theorem ordinary_slots {r : ℕ} (op : TeamMemoryCallback.Op r) (reg : Fin r → Word w)
    (t old : Word w) (bs : List Bool) (sg : Sign) :
    let act : TeamTranscript.Action (Word w) := .ordinary (some ((reg op.addr).val,
      match op with | .load .. => none | .store _ src => some (reg src)))
    TeamMemoryCallback.pair op reg t old = physicalSlots t.val ⟨act,[old],bs,sg⟩ :=
  (physicalSlots_of_decode _ _ _ (ordinary_decode ..)).symm

/-- The mounted private-input loop appends the corresponding typed consecutive rows. -/
theorem burst_slots (a t : Word w) (vs : List (Word w)) (bs : List Bool) (sg : Sign)
    (ha : a.val+vs.length ≤ 2^w) (ht : t.val+vs.length ≤ 2^w) :
    TeamBurstProbe.records a t vs = physicalSlots t.val ⟨.burst a.val vs.length,vs,bs,sg⟩ :=
  (physicalSlots_of_decode _ _ _ (burst_decode a t vs bs sg ha ht)).symm

end TeamEventRecords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteCellCounts
section
/-! # Unique finite-field multiplicity reports in a private cell

The bit bank first lists the network lanes and then one fixed-width subtotal per
field element. For any list of local sites and any fixed cable assignment, exactly
one tuple of subtotal words passes the cell checker. Its field-valued scanner
returns the product of all selected site entries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldDirectory

open Crossing CellSparse VPVNP.RAMSerialization
open scoped Classical BigOperators

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {F : Type*} [Fintype F]

/-- Numbering of every bit of a subtotal following the last original wire bit. -/
noncomputable def claimAddress (w : ℕ) (v : Fin (Fintype.card F)) (i : Fin w) : ℕ :=
  Fintype.card (Wire N) + (finProdFinEquiv (i,v)).val

/-- A public box record references one copy of the cell's local input tables. -/
noncomputable def directory (sites : List N.Site) (table : N.Tables F) (w : ℕ) : Directory where
  boxes := [sites.map (factor N table)]
  records := [.box 0 0 1 0]
  reportedCounts := List.ofFn fun v : Fin (Fintype.card F) => List.ofFn (claimAddress N w v)

/-- Convert a guessed tuple of subtotal words to their actual bank positions. -/
noncomputable def tail (w : ℕ) (claims : Fin (Fintype.card F) → Fin w → Bool) (j : ℕ) : Bool :=
  if hj : j - Fintype.card (Wire N) < w * Fintype.card F then
    let pair := finProdFinEquiv.symm (⟨j-Fintype.card (Wire N),hj⟩ : Fin (w*Fintype.card F))
    claims pair.2 pair.1
  else false

private theorem bank_claim (w : ℕ) (a : N.Assignment) (x : Ports bits)
    (c : Fin (Fintype.card F) → Fin w → Bool) (v : Fin (Fintype.card F)) (i : Fin w) :
    bank N a x (tail N w c) (claimAddress N w v i) = c v i := by
  have h := (finProdFinEquiv (i,v)).isLt
  simp only [bank,claimAddress,Nat.not_lt_of_ge (Nat.le_add_right ..),dite_false,tail,Nat.add_sub_cancel_left,
    h,dite_true,Fin.eta,Equiv.symm_apply_apply]

/-- The checked subtotal at a named scalar equals the integer encoded by those
physical claim bits, including at the empty word width. -/
theorem word_claim (w : ℕ) (a : N.Assignment) (x : Ports bits)
    (c : Fin (Fintype.card F) → Fin w → Bool) (v : Fin (Fintype.card F)) :
    word (bank N a x (tail N w c)) (List.ofFn (claimAddress N w v)) = ((wordBits w).symm (c v)).val := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < w
  · rw [word_digit _ _ _ (by simpa using hi)]
    simp only [List.getElem_ofFn,bank_claim]
    exact (congrFun ((wordBits w).apply_symm_apply (c v)) ⟨i,hi⟩).symm.trans (VPVNP.LiveHeader.testBit_wordBits _ _).symm
  · have hpow : 2^w ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide) (by omega)
    have hleft := word_bound (bank N a x (tail N w c)) (List.ofFn (claimAddress N w v))
    rw [List.length_ofFn] at hleft
    rw [Nat.testBit_lt_two_pow (hleft.trans_le hpow),Nat.testBit_lt_two_pow (((wordBits w).symm (c v)).isLt.trans_le hpow)]

/-- The scalar position selected at each stored site. -/
noncomputable def ids (sites : List N.Site) (table : N.Tables F) (a : N.Assignment) (x : Ports bits) : List ℕ :=
  sites.map fun s => (Fintype.equivFin F (N.read table a x s)).val

private theorem siteObservations (sites : List N.Site) (table : N.Tables F) (a : N.Assignment) (x : Ports bits)
    (extra : ℕ → Bool) (w : ℕ) : (directory N sites table w).observations (bank N a x extra) =
    some ((ids N sites table a x).map fun v => (false,some v)) := by
  have visits : (directory N sites table w).occurrences = sites.map (fun s => (⟨factor N table s,0,0⟩ : Occurrence)) := by
    simp [Directory.occurrences,directory,List.map_map,Function.comp_def,List.range_succ]
  rw [Directory.observations,visits]
  clear visits
  induction sites with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.map_cons,List.mapM_cons,observe_factor,Option.bind_some,ih,Option.pure_def,Option.bind_eq_bind,ids] at *

theorem idFacts (vs : List ℕ) :
    ((vs.map fun v => (false,some v)).filterMap Prod.snd) = vs ∧
    (((vs.map fun v => (false,some v)).map Prod.fst).foldl Bool.xor false) = false := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    constructor
    · change v :: _ = v :: vs
      rw [ih.1]
    · exact ih.2

/-- The literal sparse count checks enforce exactly the true multiplicity in
every numbered field position. -/
theorem countsValid_iff (sites : List N.Site) (table : N.Tables F) (w : ℕ) (a : N.Assignment) (x : Ports bits)
    (c : Fin (Fintype.card F) → Fin w → Bool) :
    countsValid (bank N a x (tail N w c)) (directory N sites table w).reportedCounts
      ((ids N sites table a x).map fun v => (false,some v)) ↔
      ∀ j, (ids N sites table a x).count j.val = ((wordBits w).symm (c j)).val := by
  simp only [countsValid,(idFacts _).1,directory,List.length_ofFn]
  constructor
  · rintro ⟨_, h⟩ j
    have hj := h (Fin.cast (List.length_ofFn ..).symm j)
    simpa only [Fin.getElem_fin,List.getElem_ofFn,Fin.val_cast,word_claim] using hj
  · intro h
    refine ⟨?_, ?_⟩
    · intro z hz
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp hz
      exact Fin.isLt _
    · rintro ⟨v,hv⟩
      let j : Fin (List.ofFn fun i : Fin (Fintype.card F) => List.ofFn (claimAddress N w i)).length := ⟨v,hv⟩
      have hj := h (Fin.cast (List.length_ofFn ..) j)
      simpa only [j,Fin.cast_mk,Fin.getElem_fin,List.getElem_ofFn,word_claim] using hj

/-- If all observations fit, there is exactly one accepted report tuple. -/
theorem unique_claims (sites : List N.Site) (table : N.Tables F) (w : ℕ) (fits : sites.length < 2^w)
    (a : N.Assignment) (x : Ports bits) :
    ∃! c : Fin (Fintype.card F) → Fin w → Bool,
      countsValid (bank N a x (tail N w c)) (directory N sites table w).reportedCounts
        ((ids N sites table a x).map fun v => (false,some v)) := by
  let idList := ids N sites table a x
  let num (j : Fin (Fintype.card F)) : Fin (2^w) := ⟨idList.count j.val,
    (List.count_le_length ..).trans_lt (by simpa [idList,ids] using fits)⟩
  refine ⟨fun j => wordBits w (num j), (countsValid_iff ..).mpr (fun j => by simp [num,idList]), ?_⟩
  intro c hc
  funext j
  apply (wordBits w).symm.injective
  apply Fin.ext
  simpa [num,idList] using ((countsValid_iff ..).mp hc j).symm

/-- Interpret each literal position as its original scalar. -/
noncomputable def scalar (sites : List N.Site) (table : N.Tables F) (w : ℕ) :
    Fin (directory N sites table w).reportedCounts.length → F :=
  fun j => (Fintype.equivFin F).symm (Fin.cast (by simp [directory]) j)

variable [Field F]

/-- With an arbitrary proposed tuple the field-valued private scanner returns
the original local product on the unique passing tuple and zero on the others. -/
theorem scan_claims (sites : List N.Site) (table : N.Tables F) (w : ℕ)
    (a : N.Assignment) (x : Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool) :
    let B := directory N sites table w
    let z := bank N a x (tail N w c)
    let counts := fun i : Fin B.reportedCounts.length => B.reportedCounts[i].map z
    (B.weight z : F) * FieldStack.productPaths (FieldPowers.program (scalar N sites table w))
      FieldPowers.factor (fun _ => 1) (1 + ∑ i, (2*(counts i).length+2)) (.visit (Fin.last _)) counts =
      if (∀ j, (ids N sites table a x).count j.val = ((wordBits w).symm (c j)).val) then
        (sites.map (N.read table a x)).prod else 0 := by
  intro B z counts
  rw [FieldPowers.cell_weight,siteObservations]
  have hp : ∀ r ∈ B.records, r.Valid B.boxes z := by simp [B,directory,Record.Valid]
  change (if (∀ r ∈ B.records, r.Valid B.boxes z) ∧ countsValid z B.reportedCounts _ then _ else 0) = _
  by_cases hc : ∀ j, (ids N sites table a x).count j.val = ((wordBits w).symm (c j)).val
  · have hv := (countsValid_iff N sites table w a x c).mpr hc
    rw [ite_eq_left ⟨hp,hv⟩, ite_eq_left hc, (idFacts _).1,(idFacts _).2]
    simp only [Bool.false_eq_true,ite_false,one_mul]
    unfold ids
    rw [List.map_map]
    congr 2
    funext s
    have hh := (Fintype.equivFin F (N.read table a x s)).isLt
    simp only [Function.comp_apply,FieldPowers.entry,scalar,B,directory,List.length_ofFn,hh,dite_true]
    apply (Fintype.equivFin F).injective
    rw [Equiv.apply_symm_apply]
    exact Fin.ext rfl
  · have hv := (countsValid_iff N sites table w a x c).not.mpr hc
    rw [ite_eq_right (fun h => hv h.2), ite_eq_right hc]


end FieldDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteCellEvaluation
section
/-! # Exact physical field factors on cells of the substituted input network

A fixed tuple of original cable and port bits determines one passing report per
cell, even when a selected entry vanishes. Summing over these reported words
recovers the complete local tensor product. Partitioning sites by their actual
cell labels gives the original network contraction after summing the shared wires.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldDirectory

open Crossing CellSparse
open scoped Classical BigOperators

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {F : Type*} [Field F] [Fintype F]

/-- Signed sparse validation followed by deterministic finite-field output. -/
noncomputable def scan (sites : List N.Site) (table : N.Tables F) (w : ℕ)
    (a : N.Assignment) (x : Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool) : F :=
  let B := directory N sites table w
  let z := bank N a x (tail N w c)
  let counts := fun i : Fin B.reportedCounts.length => B.reportedCounts[i].map z
  (B.weight z : F) * FieldStack.productPaths (FieldPowers.program (scalar N sites table w))
      FieldPowers.factor (fun _ => 1) (1 + ∑ i, (2*(counts i).length+2)) (.visit (Fin.last _)) counts

/-- Sum over every possible report without changing the field weight or the
number of choices of the underlying cable assignment. -/
theorem sum_scan (sites : List N.Site) (table : N.Tables F) (w : ℕ) (fits : sites.length < 2^w)
    (a : N.Assignment) (x : Ports bits) :
    (∑ c, scan N sites table w a x c) = (sites.map (N.read table a x)).prod := by
  obtain ⟨chosen,ok,uniq⟩ := unique_claims N sites table w fits a x
  let good (c : Fin (Fintype.card F) → Fin w → Bool) := ∀ j,
    (ids N sites table a x).count j.val = ((VPVNP.RAMSerialization.wordBits w).symm (c j)).val
  have eqc c : good c ↔ c = chosen := ⟨fun h => uniq c ((countsValid_iff ..).mpr h),
    fun h => h ▸ (countsValid_iff ..).mp ok⟩
  have val c : scan N sites table w a x c = if c = chosen then (sites.map (N.read table a x)).prod else 0 := by
    have h := scan_claims N sites table w a x c
    change scan N sites table w a x c = if good c then _ else 0 at h
    simpa only [eqc] using h
  simp [val]

variable {Cell : Type} [Fintype Cell] (cell : N.Site → Cell)

/-- Choose an order on the sites actually assigned to this cell, as permitted
in the nonuniform literal description of the proposed network. -/
noncomputable def siteList (v : Cell) : List N.Site :=
  List.ofFn fun i : Fin (Fintype.card {s : N.Site // cell s = v}) =>
    ((Fintype.equivFin {s : N.Site // cell s = v}).symm i).val

omit [Fintype P] [Fintype F] [Fintype Cell] in
theorem siteList_prod (table : N.Tables F) (a : N.Assignment) (x : Ports bits) (v : Cell) :
    ((siteList N cell v).map (N.read table a x)).prod = ∏ s : {s : N.Site // cell s = v}, N.read table a x s.val := by
  rw [siteList,List.map_ofFn,List.prod_ofFn]
  exact (Fintype.equivFin {s : N.Site // cell s = v}).symm.prod_comp (fun s => N.read table a x s.val)

omit [Fintype Cell] in
/-- Each cell has exactly one successful tuple at the logarithmic field width
chosen from the number of its actual sites. -/
theorem sum_scan_cell (table : N.Tables F) (a : N.Assignment) (x : Ports bits) (v : Cell) :
    let w := Nat.clog 2 ((siteList N cell v).length+1)
    (∑ c, scan N (siteList N cell v) table w a x c) = ∏ s : {s : N.Site // cell s = v}, N.read table a x s.val := by
  intro w
  exact (sum_scan N _ _ w (Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) _)) _ _).trans
    (siteList_prod N cell table a x v)

/-- The exact input bit-network tensor, as the product of physically checked
cell scalars summed over the independent original internal cable words. -/
theorem value_by_cells (table : N.Tables F) (x : Ports bits) :
    N.value table x = ∑ a : N.Assignment, ∏ v : Cell,
      let sites := siteList N cell v
      ∑ c, scan N sites table (Nat.clog 2 (sites.length+1)) a x c := by
  unfold Network.value
  apply Finset.sum_congr rfl
  intro a _
  rw [← Fintype.prod_fiberwise cell (N.read table a x)]
  exact Finset.prod_congr rfl fun v _ => (sum_scan_cell N cell table a x v).symm

end FieldDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteCellCopies
section
/-! # Sharing one finite-field cell directory across a bottom bundle

The public box record visits every copy at a stride equal to the number of
original lanes. Only one private list of literal site tables is stored.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldDirectory.Copies

open Crossing CellSparse
open scoped BigOperators Classical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {F : Type*} [Fintype F]

/-- The first bank region contains the independent original lanes for every copy. -/
noncomputable def width (copies : ℕ) : ℕ := copies * Fintype.card (Wire N)

/-- Subtotal bits follow the last copy, in bit and then scalar order. -/
noncomputable def claimAddress (copies w : ℕ) (v : Fin (Fintype.card F)) (i : Fin w) : ℕ :=
  width N copies + (finProdFinEquiv (i,v)).val

/-- One box directory and one public repeat instruction, independent of the
number of site visits. -/
noncomputable def directory (sites : List N.Site) (table : N.Tables F) (copies w : ℕ) : Directory where
  boxes := [sites.map (factor N table)]
  records := [.box 0 0 copies (Fintype.card (Wire N))]
  reportedCounts := List.ofFn fun j : Fin (Fintype.card F) => List.ofFn (claimAddress N copies w j)

/-- The physical bank containing every copy and an arbitrary suffix. -/
noncomputable def bank {copies : ℕ} (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits)
    (extra : ℕ → Bool) (j : ℕ) : Bool :=
  if h : j < width N copies then
    let ix := finProdFinEquiv.symm (⟨j,h⟩ : Fin (copies*Fintype.card (Wire N)))
    FieldDirectory.bank N (a ix.1) (x ix.1) (fun _ => false) ix.2.val
  else extra (j - width N copies)

omit [Fintype F] in
private theorem bank_read {copies : ℕ} (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits)
    (extra : ℕ → Bool) (c : Fin copies) (lane : Fin (Fintype.card (Wire N))) :
    bank N a x extra (c.val * Fintype.card (Wire N) + lane.val) =
      FieldDirectory.bank N (a c) (x c) (fun _ => false) lane.val := by
  have he : c.val * Fintype.card (Wire N) + lane.val = (finProdFinEquiv (c,lane)).val := by simp [Nat.add_comm,Nat.mul_comm]
  rw [he]
  simp only [bank,width,(finProdFinEquiv (c,lane)).isLt,dite_true,Fin.eta,Equiv.symm_apply_apply]

omit [Fintype F] in
private theorem read_word {copies : ℕ} (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits)
    (extra : ℕ → Bool) (c : Fin copies) (lanes : List ℕ) (fit : ∀ j ∈ lanes, j < Fintype.card (Wire N)) :
    word (bank N a x extra) (lanes.map (c.val * Fintype.card (Wire N) + ·)) =
    word (FieldDirectory.bank N (a c) (x c) (fun _ => false)) lanes := by
  induction lanes with
  | nil => rfl
  | cons j js ih =>
    have h := bank_read N a x extra c ⟨j,fit j (by simp)⟩
    simp only [List.map_cons,word,h,ih (fun k hk => fit k (by simp [hk]))]

/-- A visit at its physical offset observes the original entry of that copy. -/
theorem observe_site {copies : ℕ} (table : N.Tables F) (s : N.Site) (a : Fin copies → N.Assignment)
    (x : Fin copies → Ports bits) (extra : ℕ → Bool) (c : Fin copies) :
    (factor N table s).observe (bank N a x extra) (c.val*Fintype.card (Wire N)) c.val =
      some (false,some (Fintype.equivFin F (N.read table (a c) (x c) s)).val) := by
  have fit : ∀ j ∈ addresses N s, j < Fintype.card (Wire N) := by
    intro j hj
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
    exact Fin.isLt _
  have eq := FieldDirectory.observe_factor N table s (a c) (x c) (fun _ => false) c.val
  simp only [factor,Factor.observe,Nat.zero_add] at eq ⊢
  rw [read_word N a x extra c _ fit]
  simpa only [show (fun z : ℕ => z) = id from rfl,List.map_id] using eq

/-- Ordered visits made by the repeat instruction. This is its expanded execution,
with one stored row directory for all its visits. -/
def visits {S : Type} (copies : ℕ) (sites : List S) : List (Fin copies × S) :=
  (List.finRange copies).flatMap fun c => sites.map (Prod.mk c)

private theorem range_eq (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem <;> simp

/-- Occurrences of the real sparse directory have the exact copy number and stride. -/
theorem occurrences (sites : List N.Site) (table : N.Tables F) (copies w : ℕ) :
    (directory N sites table copies w).occurrences = (visits copies sites).map
      fun cs => (⟨factor N table cs.2,cs.1.val * Fintype.card (Wire N),cs.1.val⟩ : Occurrence) := by
  simp only [Directory.occurrences,directory,visits,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.getD_cons_zero,Nat.zero_add,List.map_flatMap,List.map_map,Function.comp_def]
  rw [range_eq,List.flatMap_map]

/-- All actual scalars, in copy, site order. -/
def entries {copies : ℕ} (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) : List F :=
  (visits copies sites).map fun cs => N.read table (a cs.1) (x cs.1) cs.2

/-- Literal positions of the entries visited by all copies of a box. -/
noncomputable def ids {copies : ℕ} (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) : List ℕ :=
  (entries N sites table a x).map fun v => (Fintype.equivFin F v).val

/-- The sparse box observations are exactly the positions selected by all copies,
including repeats and zero scalar values. -/
theorem observations {copies : ℕ} (sites : List N.Site) (table : N.Tables F) (w : ℕ)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) (extra : ℕ → Bool) :
    (directory N sites table copies w).observations (bank N a x extra) =
      some ((ids N sites table a x).map fun j => (false,some j)) := by
  rw [Directory.observations,occurrences,ids,entries,List.map_map,List.map_map]
  induction visits copies sites with
  | nil => rfl
  | cons cs rest ih =>
    simp only [List.map_cons,List.mapM_cons,observe_site,ih,Option.pure_def,Option.bind_eq_bind,Option.bind_some,Function.comp_apply]

omit [Fintype P] in
/-- The total number of reported factors is the number of copies times the number of sites. -/
theorem ids_length {copies : ℕ} (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) :
    (ids N sites table a x).length = copies * sites.length := by
  simp [ids,entries,visits,List.length_flatMap,Function.comp_def]

omit [Fintype P] [Fintype F] in
/-- Multiplying the observed scalar entries recovers all independent copies' site products. -/
theorem entries_prod [CommMonoid F] {copies : ℕ} (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) :
    (entries N sites table a x).prod = ∏ c : Fin copies, (sites.map (N.read table (a c) (x c))).prod := by
  simp only [entries,visits,List.map_flatMap,List.map_map,Function.comp_def]
  rw [List.flatMap_def,List.prod_flatten,← List.ofFn_id,List.map_ofFn,List.map_ofFn,List.prod_ofFn]
  rfl

end FieldDirectory.Copies

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteLocalCell
section
/-! # A private component at one public cell of the finite-field construction

Its sites and private cables are exactly the fine sites and whole cables inside
the cell. A crossing cable has one local port, at its endpoint in this cell.
All remaining local ports are the original external inputs attached here.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteLocalCell

open Crossing
open scoped BigOperators Classical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {Cell : Type} [Fintype Cell] [DecidableEq Cell] (cell : N.Site → Cell) (c : Cell)

/-- An endpoint of a crossing cable at this cell. A crossing has only one such endpoint here. -/
abbrev Boundary := {e : N.CrossingEdge cell // cell (N.src e.val) = c ∨ cell (N.dst e.val) = c}

/-- An original externally supplied port attached to a fine site inside this cell. -/
abbrev External := {p : P // cell (N.attach p) = c}

/-- Locally supplied crossing cables and original ports. -/
abbrev Port := Boundary N cell c ⊕ External N cell c

/-- The supplied words retain their original widths. -/
def portWidth : Port N cell c → ℕ :=
  Sum.elim (fun e => N.width e.val.val) (fun p => bits p.val)

/-- The one endpoint of a crossing edge lying inside the cell. -/
def endpoint (e : Boundary N cell c) : {v : N.Site // cell v = c} :=
  if hs : cell (N.src e.val.val) = c then ⟨N.src e.val.val,hs⟩
  else ⟨N.dst e.val.val,e.property.resolve_left hs⟩

/-- A tensor network for just one local box, before summing its fine private
cable words. Its internal assignment type is the cell's exact InsideAssignment. -/
abbrev network : Network D (Port N cell c) (portWidth N cell c) where
  Site := {v : N.Site // cell v = c}
  Edge := N.InsideEdge cell c
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src e := ⟨N.src e.val,e.property.1⟩
  dst e := ⟨N.dst e.val,e.property.2⟩
  width e := N.width e.val
  attach := Sum.elim (endpoint N cell c) (fun p => ⟨N.attach p.val,p.property⟩)
  position v := N.position v.val
  in_ball v := N.in_ball v.val

/-- The external data at this box is precisely its incident crossing words
and attached original port words. -/
def ports (a : ∀ e : Boundary N cell c, Fin (N.width e.val.val) → Bool)
    (x : ∀ p : External N cell c, Fin (bits p.val) → Bool) : Ports (portWidth N cell c) :=
  fun q => match q with
    | .inl e => a e
    | .inr p => x p

omit [Fintype P] [Fintype Cell] in
/-- The local endpoint of the crossing cable agrees with the fine site that reads it. -/
theorem endpoint_eq (v : {v : N.Site // cell v = c}) (e : N.Edge)
    (cross : cell (N.src e) ≠ cell (N.dst e)) (hv : N.src e = v.val ∨ N.dst e = v.val) :
    endpoint N cell c ⟨⟨e,cross⟩,hv.imp (fun h => (congrArg cell h).trans v.property)
      (fun h => (congrArg cell h).trans v.property)⟩ = v := by
  apply Subtype.ext
  rcases hv with hs | hd
  · simp only [endpoint,dite_eq_left ((congrArg cell hs).trans v.property)]
    exact hs
  · have hn : cell (N.src e) ≠ c := fun hs => cross (hs.trans ((congrArg cell hd).trans v.property).symm)
    simp only [endpoint,dite_eq_right hn]
    exact hd

/-- Restrict each fine table to the local network. An edge that stays in
the cell reads a private cable. Every other incident fine edge reads the
external word at its unique crossing port. -/
noncomputable def tables {A : Type*} (table : N.Tables A) : (network N cell c).Tables A :=
  fun v a x => table v.val (fun e =>
    if h : cell (N.src e.val) = cell (N.dst e.val) then
      let ends := e.property.imp (fun hs => (congrArg cell hs).trans v.property)
        (fun hd => (congrArg cell hd).trans v.property)
      let hs := ends.elim id (h.trans ·)
      a ⟨⟨e.val,hs,h.symm.trans hs⟩, e.property.imp (fun hh => Subtype.ext hh) (fun hh => Subtype.ext hh)⟩
    else
      x ⟨.inl ⟨⟨e.val,h⟩,e.property.imp (fun hs => (congrArg cell hs).trans v.property)
        (fun hd => (congrArg cell hd).trans v.property)⟩, endpoint_eq N cell c v _ h e.property⟩)
    (fun p => x ⟨.inr ⟨p.val,(congrArg cell p.property).trans v.property⟩,Subtype.ext p.property⟩)

omit [Fintype P] in
/-- The complete local contraction, with exactly its local assignments and
boundary lanes, equals the corresponding polynomial or field entry in the
aggregated physical cell table. -/
theorem value_eq_cellTables {A : Type*} [CommSemiring A]
    (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (table : N.Tables A) (a x) :
    (network N cell c).value (tables N cell c table) (ports N cell c a x) =
      N.cellTables cell position table c a x := by
  unfold Network.value Network.cellTables
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro z _
  apply Finset.prod_congr (Finset.ext fun _ => by simp)
  intro v _
  apply congrArg (fun e => table v.val e (fun p => x ⟨p.val,(congrArg cell p.property).trans v.property⟩))
  funext e
  by_cases h : cell (N.src e.val) = cell (N.dst e.val) <;> simp [h,ports]

end FiniteLocalCell

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteLocalCellFactors
section
/-! # The actual finite-field sparse entries of a local cell component -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteLocalCell

open Crossing FieldDirectory
open scoped BigOperators Classical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {Cell : Type} [Fintype Cell] [DecidableEq Cell] (cell : N.Site → Cell) (c : Cell)

omit [Fintype P] [Fintype Cell] [DecidableEq Cell] in
private theorem wire_injective (v : N.Site) : Function.Injective (FieldDirectory.wire N v) := by
  rintro (⟨⟨e,he⟩,i⟩ | ⟨⟨e,he⟩,i⟩) (⟨⟨e',he'⟩,j⟩ | ⟨⟨e',he'⟩,j⟩) h
  all_goals simp only [FieldDirectory.wire,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at h
  all_goals cases h
  all_goals rfl

/-- The unique original wire or external port corresponding to a local bank bit. -/
def originalWire : Wire (network N cell c) → Wire N
  | .inl ⟨e,i⟩ => .inl ⟨e.val,i⟩
  | .inr ⟨.inl e,i⟩ => .inl ⟨e.val.val,i⟩
  | .inr ⟨.inr p,i⟩ => .inr ⟨p.val,i⟩

omit [Fintype P] [Fintype Cell] in
/-- A local private bit, crossing bit and external bit can never alias at this component. -/
theorem originalWire_injective : Function.Injective (originalWire N cell c) := by
  rintro (⟨⟨e,he⟩,i⟩ | ⟨(⟨⟨e,he⟩,hc⟩ | ⟨e,he⟩),i⟩)
    (⟨⟨e',he'⟩,j⟩ | ⟨(⟨⟨e',he'⟩,hc'⟩ | ⟨e',he'⟩),j⟩) h
  all_goals simp only [originalWire,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at h
  all_goals cases h
  all_goals first | rfl | exact False.elim (he' (he.1.trans he.2.symm))
                  | exact False.elim (he (he'.1.trans he'.2.symm))

omit [Fintype P] [Fintype Cell] in
theorem crossing_end (e : Boundary N cell c) :
    N.src e.val.val = (endpoint N cell c e).val ∨ N.dst e.val.val = (endpoint N cell c e).val := by
  unfold endpoint
  split <;> simp

/-- Each incident lane at a fine site in the cell comes from the exact
corresponding internal or external lane at that original site. -/
def originalLane (v : (network N cell c).Site) : Lane (network N cell c) v → Lane N v.val
  | .inl ⟨e,i⟩ => .inl ⟨⟨e.val.val, e.property.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩,i⟩
  | .inr ⟨⟨.inl e,h⟩,i⟩ => .inl ⟨⟨e.val.val, (crossing_end N cell c e).imp
      (fun he => he.trans (congrArg Subtype.val h)) (fun he => he.trans (congrArg Subtype.val h))⟩,i⟩
  | .inr ⟨⟨.inr p,h⟩,i⟩ => .inr ⟨⟨p.val,congrArg Subtype.val h⟩,i⟩

omit [Fintype P] [Fintype Cell] in
private theorem originalLane_wire (v : (network N cell c).Site) (l : Lane (network N cell c) v) :
    wire N v.val (originalLane N cell c v l) = originalWire N cell c (wire (network N cell c) v l) := by
  rcases l with ⟨e,i⟩ | ⟨⟨e | p,h⟩,i⟩ <;> rfl

omit [Fintype P] [Fintype Cell] in
private theorem originalLane_inj (v : (network N cell c).Site) :
    Function.Injective (originalLane N cell c v) := by
  intro a b h
  apply wire_injective
  apply originalWire_injective N cell c
  simp only [← originalLane_wire, h]

omit [Fintype Cell] in
/-- Restricting to the local bank keeps every physical site at its original
degree bound, including loops and a boundary word that crosses a cell edge. -/
theorem lane_card_le (v : (network N cell c).Site) :
    Fintype.card (Lane (network N cell c) v) ≤ Fintype.card (Lane N v.val) := by
  exact Fintype.card_le_of_injective _ (originalLane_inj N cell c v)

variable {F : Type*} [Fintype F]

omit [Fintype Cell] in
/-- A literal trivalent site needs at most three locally numbered lane addresses
and eight scalar positions, even though many such sites share a public box. -/
theorem site_factor_size (table : N.Tables F) (v : (network N cell c).Site)
    (bound : Fintype.card (Lane N v.val) ≤ 3) :
    (addresses (network N cell c) v).length ≤ 3 ∧
    (rowIds (network N cell c) (tables N cell c table) v).length ≤ 8 := by
  apply literal_size (network N cell c) (tables N cell c table) v
  apply le_trans _ bound
  simp only [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective (originalLane N cell c v) (originalLane_inj N cell c v)

omit [Fintype Cell] in
/-- The sparse factor at one genuine site returns its fine-table field value
on the actual local hidden assignment and supplied public boundary. -/
theorem observe_site (table : N.Tables F) (v : (network N cell c).Site)
    (z : N.InsideAssignment cell c) (a x) (tail : ℕ → Bool) (copy : ℕ) :
    (factor (network N cell c) (tables N cell c table) v).observe
      (bank (network N cell c) z (ports N cell c a x) tail) 0 copy =
      some (false,some (Fintype.equivFin F (Diagonal.CellEntries.fineFactor cell table c z v a x)).val) := by
  rw [observe_factor]
  congr 4

end FiniteLocalCell

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteTeamReplayValue
section
/-! # Exact field sums over physical team replay leaves

Each team assignment supplies a different input word to every copy of the fixed
validator. Its value is the sum over actual binary executions of those copies.
The common exterior assignment is chosen once for the entire contraction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldTeam

open TeamContraction VPVNP.RAMTape VPVNP.UniversalMachine Filter
open scoped BigOperators Classical

variable {F : Type*} [Field F] [Fintype F] {K Q : Type} [DecidableEq K] [Fintype K] [Fintype Q]
variable {R r t d link inner n : ℕ} {Edge : Type}

/-- Accepting executions at one literal site. Their keys are the exact consumed
choices and their values come from the actual terminal labels. -/
def physicalLeaves (G : Wiring R r t d link inner n Edge) (input : K) (C : StackCode K Q)
    (w : Q → F) (start : Q) (u : ℕ) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (int : Edge → Bool) (team : Fin (R+1)) (j : Fin r) : Finset (List Bool × F) :=
  FieldReplay.leaves C w (n^u) start (StackCompiler.labeledInput input (G.input pin ext int team j))

/-- Expanding each processor by its exact accepting executions introduces one
independent choice tape per processor and one interior assignment per team. -/
theorem eventually_replay_value (input : K) (u : ℕ) (hu : 1 ≤ u) (clock : 2*(u+2)+1 ≤ 100)
    (C : StackCode K Q) (w : Q → F) (start : Q) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r t d link inner : ℕ) (Edge : Type) [Fintype Edge]
      (G : Wiring R r t d link inner n Edge),
      G.program = programPrefix (FieldStack.clockedMachine input u C w start) →
      ∀ pin ext team, fieldValue G F pin ext team =
        ∑ int : Edge → Bool,
          ∑ leaves : (j : Fin r) → ↥(physicalLeaves G input C w start u pin ext int team j),
            ∏ j, (leaves j).val.2 := by
  filter_upwards [eventually_site_value input u hu clock C w start] with n hsite
  intro R r t d link inner Edge _ G hG pin ext team
  unfold fieldValue
  apply Finset.sum_congr rfl
  intro int _
  refine Eq.trans ?_ (Fintype.prod_sum (fun j (z : ↥(physicalLeaves G input C w start u pin ext int team j)) =>
    z.val.2))
  apply Finset.prod_congr rfl
  intro j _
  rw [hsite _ _ _ _ _ _ _ G hG, FieldReplay.paths_eq_sum]
  exact (Finset.sum_coe_sort (physicalLeaves ..) Prod.snd).symm

/-- The whole wired network sums once over common exterior bits and, at each team,
sums all interior settings and their genuine accepting replay tuples. -/
theorem eventually_replay_contraction (input : K) (u : ℕ) (hu : 1 ≤ u) (clock : 2*(u+2)+1 ≤ 100)
    (C : StackCode K Q) (w : Q → F) (start : Q) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r t d link inner : ℕ) (Edge : Type) [Fintype Edge]
      (G : Wiring R r t d link inner n Edge),
      G.program = programPrefix (FieldStack.clockedMachine input u C w start) →
      ∀ pin, fieldContraction G F pin =
        ∑ ext : Exterior R r link → Bool, ∏ team : Fin (R+1),
          ∑ int : Edge → Bool,
            ∑ leaves : (j : Fin r) → ↥(physicalLeaves G input C w start u pin ext int team j),
              ∏ j, (leaves j).val.2 := by
  filter_upwards [eventually_replay_value input u hu clock C w start] with n teamValue
  intro R r t d link inner Edge _ G hG pin
  rw [fieldContraction_eq]
  exact Finset.sum_congr rfl fun ext _ => Finset.prod_congr rfl fun team _ =>
    teamValue _ _ _ _ _ _ _ G hG pin ext team

end FieldTeam

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamSiteConsistencyRows
section
/-! # Chronology of the interleaved physical team rows

Each real sorter block starts with the local literal and exterior input, followed by
that processor's successive ordinary and burst probes. The complete rows are a
permutation of the logical chronology, with every physical phase and payload fixed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency

open VPVNP RAMTape RAMSerialization TeamRAM TeamEventRecords
open BurstRAM (Word Memory)
open TeamProbeEmit (widen widenRecord)
variable {w r : ℕ}

/-- Charged time offset of a real site's first instruction, before adding the initial tick. -/
def blockOffset (blocks : Fin r → List (Event w)) (j : Fin r) : ℕ :=
  RAMBuckets.cost (fun e => e.action.extra) ((List.ofFn blocks).take j.val).flatten

/-- Typed slots appended by the real instruction interpreter. -/
abbrev historySlots {w : ℕ} := @TeamEventRecords.historySlots w

/-- Local chronological four-word fields in the real buffer's interleaved order. -/
def rowFields (input : Fin r → List Bool) (blocks : Fin r → List (Event w)) (j : Fin r) :
    List (TeamRecords.Record (Word (w+1))) :=
  TeamTapeInputEmit.probes (w+1) (TeamTapeInputEmit.rowStart input j) (input j) ++
    (historyFields (1+blockOffset blocks j) (blocks j)).map widenRecord

/-- Typed slots entering the real processor's final memory pass. -/
def realRows (input : Fin r → List Bool) (blocks : Fin r → List (Event w)) (j : Fin r) :
    List (WordRecord (w+1)) :=
  TeamTapeInputEmit.records (w+1) (TeamTapeInputEmit.rowStart input j) (input j) ++
    historySlots (1+blockOffset blocks j) (blocks j)

/-- Logical chronology, with all initializations preceding the whole block trace. -/
def chronology (input : Fin r → List Bool) (blocks : Fin r → List (Event w)) :
    List (TeamRecords.Record (Word (w+1))) :=
  TeamTapeInputEmit.probes (w+1) 0 (List.ofFn input).flatten ++
    (historyFields 1 (List.ofFn blocks).flatten).map widenRecord

private theorem probes_append (k a : ℕ) (xs ys : List Bool) :
    TeamTapeInputEmit.probes k a (xs++ys) = TeamTapeInputEmit.probes k a xs ++
      TeamTapeInputEmit.probes k (a+xs.length) ys := by
  induction xs generalizing a with
  | nil => simp [TeamTapeInputEmit.probes]
  | cons x xs ih =>
    simp only [List.cons_append,TeamTapeInputEmit.probes,ih,List.length_cons]
    rw [show a+1+xs.length = a+(xs.length+1) by omega]

private theorem flatten_input (k a : ℕ) (input : Fin r → List Bool) :
    (List.ofFn fun j => TeamTapeInputEmit.probes k (a+TeamTapeInputEmit.rowStart input j) (input j)).flatten =
      TeamTapeInputEmit.probes k a (List.ofFn input).flatten := by
  induction r generalizing a with
  | zero => rfl
  | succ r ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, List.flatten_cons, probes_append]
    simp only [TeamTapeInputEmit.rowStart, Fin.val_zero, List.take_zero, List.flatten_nil, List.length_nil, Nat.add_zero]
    congr 1
    rw [← ih (a+(input 0).length) (fun i => input i.succ)]
    simp [TeamTapeInputEmit.rowStart,List.ofFn_succ,Nat.add_assoc]

private theorem flatten_blocks (t : ℕ) (blocks : Fin r → List (Event w)) :
    (List.ofFn fun j => historyFields (t+blockOffset blocks j) (blocks j)).flatten =
      historyFields t (List.ofFn blocks).flatten := by
  induction r generalizing t with
  | zero => rfl
  | succ r ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, List.flatten_cons, history_append]
    simp only [blockOffset,Fin.val_zero,List.take_zero,List.flatten_nil,RAMBuckets.cost,Nat.add_zero]
    congr 1
    rw [← ih (t+RAMBuckets.cost (fun e => e.action.extra) (blocks 0)) (fun i => blocks i.succ)]
    simp [blockOffset,List.ofFn_succ,Nat.add_assoc]

private theorem interleave {α : Type*} (xs ys : Fin r → List α) :
    ((List.ofFn xs).flatten++(List.ofFn ys).flatten).Perm
      (List.ofFn fun j => xs j++ys j).flatten := by
  have h := List.flatMap_append_perm (List.ofFn (id : Fin r → Fin r)) xs ys
  simpa only [List.flatMap_def,List.map_ofFn,Function.comp_id,Function.comp_def,id_eq] using h

/-- Reading all real rows changes only the placement of the time-zero records. -/
theorem chronology_perm (input : Fin r → List Bool) (blocks : Fin r → List (Event w)) :
    (chronology input blocks).Perm (List.ofFn (rowFields input blocks)).flatten := by
  have init := flatten_input (w+1) 0 input
  simp only [Nat.zero_add] at init
  have events := congrArg (List.map (TeamProbeEmit.widenRecord (w := w))) (flatten_blocks 1 blocks)
  simp only [List.map_flatten,List.map_ofFn,Function.comp_def] at events
  unfold chronology
  rw [← init,←events]
  exact interleave _ _

private theorem physicalSlots_decode (t : ℕ) (e : Event w)
    (hf : ∀ z ∈ (eventFields t e).map widenRecord, TeamTapeSorting.ProbeFits z) :
    (physicalSlots t e).map WordRecord.record = physicalFields t e := by
  have he := TeamTapeSorting.packRow_decode ((eventFields t e).map widenRecord) hf
  rw [physicalSlots_of_decode t e _ he]
  exact he

/-- The actual bit-level block emission decodes to all and only its widened logical fields. -/
theorem historySlots_decode (t : ℕ) (es : List (Event w))
    (hf : ∀ z ∈ (historyFields t es).map widenRecord, TeamTapeSorting.ProbeFits z) :
    (historySlots t es).map WordRecord.record =
      ((historyFields t es).map widenRecord).flatMap TeamRecords.pair := by
  induction es generalizing t with
  | nil => rfl
  | cons e es ih =>
    simp only [historySlots,TeamEventRecords.historySlots,historyFields,List.map_append,List.flatMap_append]
    have hs := physicalSlots_decode t e (fun z hz => hf z (by simpa [historyFields] using Or.inl hz))
    have ht := ih (t+(1+e.action.extra)) (fun z hz => hf z (by simpa [historyFields] using Or.inr hz))
    rw [hs,ht,physicalFields]

/-- Under the word bounds each real processor's typed buffer is exactly the canonical
pair encoding of its interleaved row. -/
theorem realRows_eq_packRow (input : Fin r → List Bool) (blocks : Fin r → List (Event w))
    (j : Fin r) (size : 2*(TeamTapeInputEmit.rowStart input j + (input j).length) ≤ 2^(w+1))
    (hf : ∀ z ∈ rowFields input blocks j, TeamTapeSorting.ProbeFits z) :
    realRows input blocks j = TeamTapeSorting.packRow (rowFields input blocks j) hf := by
  apply (List.map_injective_iff.mpr WordRecord.record_injective)
  rw [TeamTapeSorting.packRow_decode,realRows,List.map_append,TeamTapeInputEmit.records_decode _ size,
    historySlots_decode _ _ (fun z hz => hf z (List.mem_append_right _ hz))]
  simp only [rowFields,List.flatMap_append]

end TeamSiteConsistency

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamSiteConsistencyBounds
section
/-! # Word bounds and slot capacity of the interleaved processor rows

The interval check permits a burst ending exactly at the word modulus. Each accessed
address still lies strictly below that endpoint. A chronological instruction consumes
one tick plus its burst length. Every input bit and every actual probe emits two slots.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency

open VPVNP TeamRAM TeamEventRecords
open BurstRAM (Word)
variable {w r : ℕ} {S : Type*}

private theorem burstBounds (a t q : ℕ) (vs : List (Word w))
    (ha : a+q ≤ 2^w) (ht : t+q ≤ 2^w) :
    ∀ z ∈ (TeamRecords.readBurst a t q).zipWith TeamRecords.Access.record vs,
      z.address < 2^w ∧ z.tick < 2^w := by
  induction q generalizing a t vs with
  | zero => simp [TeamRecords.readBurst]
  | succ q ih =>
    cases vs with
    | nil => simp
    | cons v vs =>
      intro z hz
      rcases List.mem_cons.mp hz with rfl | h
      · exact ⟨by change a < _; omega, by change t < _; omega⟩
      · exact ih (a+1) (t+1) vs (by omega) (by omega) _ h

private theorem fetchedBounds (i : Instr w S) (e : Event w) (t : ℕ)
    (fetch : i.action = some e.action) (time : t+(1+e.action.extra) ≤ 2^w) :
    ∀ z ∈ eventFields t e, z.address < 2^w ∧ z.tick < 2^w := by
  obtain ⟨act,vs,bs,sg⟩ := e
  cases i with
  | accept | reject => contradiction
  | localStep n v | choose n =>
    cases fetch
    simp [eventFields,TeamTranscript.Action.accesses]
  | load a n | store a v n =>
    cases fetch
    have htime : t < 2^w := by change t+(1+0) ≤ 2^w at time; omega
    cases vs <;> simp [eventFields,TeamTranscript.Action.accesses,TeamRecords.Access.record,a.isLt,htime]
  | call a q fn n =>
    change (if a.val+q ≤ 2^w then some (.burst a.val q) else none) = some act at fetch
    split at fetch <;> try contradiction
    cases fetch
    change t+(1+q) ≤ 2^w at time
    exact burstBounds a.val t q vs ‹a.val+q ≤ 2^w› (by omega)

/-- Addresses and ticks of every locally admitted execution are represented without
wraparound, including the last word of a burst reaching the top of address space. -/
theorem historyFields_bounds {P : S → Instr w S} {start : S} {t : ℕ} {es : List (Event w)}
    (localRun : Local P start es) (budget : t+RAMBuckets.cost (fun e => e.action.extra) es ≤ 2^w) :
    ∀ z ∈ historyFields t es, z.address < 2^w ∧ z.tick < 2^w := by
  induction es generalizing start t with
  | nil => simp [historyFields]
  | cons e es ih =>
    obtain ⟨fetch,next,_,rest⟩ := localRun
    change t+((1+e.action.extra)+RAMBuckets.cost _ es) ≤ 2^w at budget
    intro z hz
    rcases List.mem_append.mp hz with head | tail
    · exact fetchedBounds (P start) e t fetch (by omega) _ head
    · exact ih rest (t := t+(1+e.action.extra)) (by omega) _ tail

private theorem inputFits (a : ℕ) (bs : List Bool) (bound : a+bs.length ≤ 2^w) :
    ∀ z ∈ TeamTapeInputEmit.probes (w+1) a bs, TeamTapeSorting.ProbeFits z := by
  induction bs generalizing a with
  | nil => simp [TeamTapeInputEmit.probes]
  | cons b bs ih =>
    simp only [List.length_cons] at bound
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨TeamTapeSorting.doubledAddress_fits (by omega : a < 2^w), Nat.two_pow_pos _⟩
    · exact ih (a+1) (by omega) _ hz

/-- In any real row, the phase ordinal, address and time all fit the widened word.
The hypothesis on the RAM path applies to the joined blocks at their global tick. -/
theorem rowFields_fit {P : S → Instr w S} {start : S} (input : Fin r → List Bool)
    (blocks : Fin r → List (Event w)) (localRun : Local P start (List.ofFn blocks).flatten)
    (time : 1+RAMBuckets.cost (fun e => e.action.extra) (List.ofFn blocks).flatten ≤ 2^w)
    (header : (List.ofFn input).flatten.length ≤ 2^w) (j : Fin r) :
    ∀ z ∈ rowFields input blocks j, TeamTapeSorting.ProbeFits z := by
  intro z hz
  have hz' := (chronology_perm input blocks).mem_iff.mpr
    (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,hz⟩)
  rcases List.mem_append.mp hz' with hi | he
  · exact inputFits 0 _ (by simpa using header) _ hi
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
    obtain ⟨ha,ht⟩ := historyFields_bounds localRun time v hv
    exact TeamProbeEmit.probeFits_widenRecord v ha ht

/-- The last bit of each physical input segment stays inside the global header. -/
theorem row_input_size (input : Fin r → List Bool) (header : (List.ofFn input).flatten.length ≤ 2^w)
    (j : Fin r) : 2*(TeamTapeInputEmit.rowStart input j + (input j).length) ≤ 2^(w+1) := by
  let xs := List.ofFn input
  have cut := congrArg (fun ys : List (List Bool) => ys.flatten.length)
    (List.take_append_drop (j.val+1) xs)
  rw [List.flatten_append, List.length_append,
    List.take_succ_eq_append_getElem (by simp [xs]),
    List.flatten_append,List.length_append] at cut
  simp only [xs, List.flatten_cons, List.flatten_nil,List.append_nil,List.getElem_ofFn] at cut
  change (TeamTapeInputEmit.rowStart input j + (input j).length) +
    (xs.drop (j.val+1)).flatten.length = xs.flatten.length at cut
  change xs.flatten.length ≤ 2^w at header
  rw [pow_succ]
  omega

private theorem historyFields_length (t : ℕ) (es : List (Event w)) :
    (historyFields t es).length ≤ (TeamTranscript.probes Event.action t es).length := by
  induction es generalizing t with
  | nil => rfl
  | cons e es ih =>
    simp only [historyFields,TeamTranscript.probes,List.length_append,eventFields,List.length_zipWith]
    exact Nat.add_le_add (Nat.min_le_left ..) (ih _)

/-- One locally charged tick accounts for at most one four-field logical probe. -/
theorem historyFields_length_le (t : ℕ) (es : List (Event w)) :
    (historyFields t es).length ≤ RAMBuckets.cost (fun e => e.action.extra) es :=
  (historyFields_length t es).trans (TeamTranscript.probes_spec Event.action t es).1

private theorem pairs_length (xs : List (TeamRecords.Record (Word w))) :
    (xs.flatMap TeamRecords.pair).length = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons _ xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,ih]
    change 2+2*xs.length = 2*(xs.length+1); omega

/-- The concrete sorter occupies exactly two slots for each emitted event record. -/
theorem historySlots_length (t : ℕ) (es : List (Event w)) :
    (historySlots t es).length = 2*(historyFields t es).length := by
  induction es generalizing t with
  | nil => rfl
  | cons e es ih =>
    simp only [historySlots,TeamEventRecords.historySlots,historyFields,physicalSlots,physicalFields,List.length_append,
      List.length_map,pairs_length,ih,Nat.mul_add]

/-- Input and instruction slots together fit a physical block of eight slots per
logical block tick when the input segment has at most three bits per tick. -/
theorem realRows_length_le (input : Fin r → List Bool) (blocks : Fin r → List (Event w))
    (j : Fin r) (H : ℕ) (header : (input j).length ≤ 3*H)
    (cost : RAMBuckets.cost (fun e => e.action.extra) (blocks j) ≤ H) :
    (realRows input blocks j).length ≤ 8*H := by
  simp only [realRows,List.length_append,TeamTapeInputEmit.length_records,historySlots_length]
  have := (historyFields_length_le (1+blockOffset blocks j) (blocks j)).trans cost
  omega

private theorem input_length (k a : ℕ) (bs : List Bool) :
    (TeamTapeInputEmit.probes k a bs).length = bs.length := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih => exact congrArg (·+1) (ih _)

/-- The same physical capacity in the logical-row interface of the sorter. -/
theorem rowFields_length_le (input : Fin r → List Bool) (blocks : Fin r → List (Event w))
    (j : Fin r) (H : ℕ) (header : (input j).length ≤ 3*H)
    (cost : RAMBuckets.cost (fun e => e.action.extra) (blocks j) ≤ H) :
    (rowFields input blocks j).length ≤ 4*H := by
  simp only [rowFields,List.length_append,input_length,List.length_map]
  exact Nat.add_le_add header ((historyFields_length_le _ _).trans cost) |>.trans (by omega)

end TeamSiteConsistency

end BorderVNP
end Computability
end OAI
end
end
end
