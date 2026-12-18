module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Grouped.G019
public import OAI.Grouped.G010
public import OAI.Grouped.G015
public import OAI.Grouped.G018
public import OAI.Grouped.G012
public import OAI.Grouped.G025
public import OAI.Grouped.G008
public import OAI.Grouped.G001
public import OAI.Grouped.G002
public import OAI.Grouped.G014
public import OAI.Grouped.G027
public import OAI.Grouped.G037
public import OAI.Grouped.G042
public import OAI.Grouped.G024
public import OAI.Grouped.G016
public import OAI.Grouped.G030
public import OAI.Grouped.G039
public import OAI.Grouped.G033
public import OAI.Grouped.G035
public import OAI.Grouped.G041
public import OAI.Grouped.G038
public import OAI.Fused.B0076x4
public import OAI.Grouped.G029
public import OAI.Grouped.G034
public import OAI.Compact.P064
public import OAI.Compact.P103
public import OAI.Fused.B0358
public import OAI.Compact.P031
public import OAI.Grouped.G020

@[expose] public section

-- CLEAN MODULE OAI.Compact.P059
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamPrivateMeterCallBanks
section


/-! # Physical banks of a private call with a trusted time budget -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateMeterCall

open VPVNP.RAMTape TeamPrivateTape
variable {Q Γ : Type} {m g : ℕ}

/-- The caller's template, three reset stacks, and the entire private data bank. -/
inductive Port (m g : ℕ) where
  | template | copyScratch | meterRaw | meterScratch
  | native (p : TeamPrivateInput.NativePort (m+1) g)
  deriving DecidableEq, Fintype

/-- The physical data tape is shifted by one position to leave tape zero for the timer. -/
def dataPorts (i : Fin m) (p : TeamPrivateInput.Port g) : Port m g :=
  .native (TeamPrivateInput.ports i.succ p)

/-- The private track bank including the additional clock tape. -/
def trackPort (p : TeamPrivateTape.Port ((m+1)*g)) : Port m g := .native (.inr p)

/-- The reset routine writes the right neighbors of the first tape. -/
def meterPorts : TeamPrivateMeterReset.Port g → Port m g
  | .template => .template
  | .copyScratch => .copyScratch
  | .loader .raw => .meterRaw
  | .loader .scratch => .meterScratch
  | .loader (.lane j) => trackPort (finProdFinEquiv ((0 : Fin (m+1)),j),true)

/-- Independent input loader ports. -/
theorem dataPorts_injective (i : Fin m) : Function.Injective (dataPorts (g := g) i) :=
  fun _ _ h => TeamPrivateInput.ports_injective i.succ (Port.native.inj h)

/-- Independent private tape ports. -/
theorem trackPort_injective : Function.Injective (trackPort (m := m) (g := g)) :=
  fun _ _ h => Sum.inr_injective (Port.native.inj h)

/-- Independent meter reset ports. -/
theorem meterPorts_injective : Function.Injective (meterPorts (m := m) (g := g)) := by
  rintro (_ | _ | (_ | _ | i)) (_ | _ | (_ | _ | j)) h <;> simp_all [meterPorts,trackPort]

/-- Install the call in the processor containing the startup-generated template. -/
def wired (reg k m g : ℕ) : Port m g → TeamClocked.Port (TeamSite.Layout.Port reg k ((m+1)*g))
  | .template => .tally .fuel
  | .copyScratch => .reader .tmp
  | .meterRaw => .reader .input
  | .meterScratch => .reader .size
  | .native p => .user (TeamSite.Layout.site (TeamSite.privateTape p))

/-- Every private port has its own physical stack. -/
theorem wired_injective (reg k m g : ℕ) : Function.Injective (wired reg k m g) := by
  rintro (_ | _ | _ | _ | i) (_ | _ | _ | _ | j) h <;> simp_all [wired]
  exact TeamSite.privateTape_injective (TeamSite.Layout.site_injective h)

/-- Before loading, the true burst and the trusted template are on disjoint stacks. -/
def initial (bs : List Bool) (N : ℕ) : Stacks (Port m g)
  | .template => List.replicate N true
  | .native p => TeamPrivateInput.initial bs p
  | _ => []

/-- Input has been loaded, the timer tape is still blank. -/
def loaded (M : TeamSite.Macro Q Γ m g) (bs : List Bool) (N : ℕ) : Stacks (Port m g)
  | .template => List.replicate N true
  | .native p => TeamPrivateInput.loaded M.alphabet M.digit M.inputTape.succ bs p
  | _ => []

/-- The actual binary tracks of the loaded data and the separate clock tape. -/
def timedInput (M : TeamSite.Macro Q Γ m g) (mark : Γ) (bs : List Bool) (N : ℕ) :=
  tracks M.alphabet (TeamPrivateTimeout.timedTapes M.alphabet.blank mark [] N
    (input M.alphabet.blank M.digit M.inputTape bs))

/-- The physical bank immediately before entering the bounded native simulator. -/
def clocked (M : TeamSite.Macro Q Γ m g) (mark : Γ) (bs : List Bool) (N : ℕ) : Stacks (Port m g)
  | .template => List.replicate N true
  | .native (.inr p) => bank (timedInput M mark bs N) p
  | _ => []

/-- After a return the persistent clock template is ready for the next call. -/
def finished (N : ℕ) : Stacks (Port m g)
  | .template => List.replicate N true
  | _ => []

/-- Initial scanned bits are computed from the first pop of each loader. -/
def timedHeads (M : TeamSite.Macro Q Γ m g) (mark : Γ) (data timer : Option Bool) :
    Fin ((m+1)*g) → Bool := fun i =>
  let (t,j) := finProdFinEquiv.symm i
  Fin.cases (M.alphabet.bits (timer.elim M.alphabet.blank (fun _ => mark)) j)
    (fun v => TeamPrivateInput.headBits M.alphabet M.digit M.inputTape data (finProdFinEquiv (v,j))) t

/-- The two returned loader heads are the actual scanned symbols of the timed machine. -/
theorem timedHeads_eq (M : TeamSite.Macro Q Γ m g) (mark : Γ) (bs : List Bool) (N : ℕ) :
    timedHeads M mark bs.head? (List.replicate N true).head? = heads (timedInput M mark bs N) := by
  funext i
  obtain ⟨⟨t,j⟩,rfl⟩ := finProdFinEquiv.surjective i
  refine Fin.cases ?_ (fun v => ?_) t
  · cases N <;> simp [timedHeads,timedInput,heads,tracks,TeamPrivateTimeout.timedTapes,
      TeamPrivateTimeout.meter,SymbolTape.track,List.replicate_succ]
  · simp [timedHeads,TeamPrivateInput.headBits_eq,heads,timedInput,tracks,TeamPrivateTimeout.timedTapes]



/-- Installing the small loader's terminal image gives the full loaded bank. -/
theorem install_data (M : TeamSite.Macro Q Γ m g) (bs : List Bool) (N : ℕ) :
    installStacks (dataPorts M.inputTape) (initial bs N)
      (TeamPrivateInput.store [] [] (fun j => bs.tail.map (fun b => M.alphabet.bits (M.digit b) j))) =
      loaded M bs N := by
  apply installStacks_frame (dataPorts_injective M.inputTape)
  · exact TeamPrivateInput.loaded_at M.alphabet M.digit M.inputTape.succ bs
  · intro p outside
    cases p with
    | native p =>
      exact TeamPrivateInput.loaded_outside M.alphabet M.digit M.inputTape.succ bs p
        (fun j h => outside j (congrArg Port.native h))
    | _ => rfl

/-- The clock reset encounters the saved true template and empty private reset scratch. -/
theorem loaded_meter (M : TeamSite.Macro Q Γ m g) (bs : List Bool) (N : ℕ)
    (p : TeamPrivateMeterReset.Port g) :
    loaded M bs N (meterPorts p) = TeamPrivateMeterReset.initial g N p := by
  cases p with
  | template | copyScratch => rfl
  | loader p =>
    cases p with
    | raw | scratch => rfl
    | lane j => simp [loaded,meterPorts,trackPort,TeamPrivateInput.loaded,bank,tracks,input,SymbolTape.track]
                rfl

/-- Installing the restored meter preserves the burst tape and produces the timed bank. -/
theorem install_meter (M : TeamSite.Macro Q Γ m g) (mark : Γ) (bs : List Bool) (N : ℕ) :
    installStacks meterPorts (loaded M bs N) (TeamPrivateMeterReset.filled (M.alphabet.bits mark) N) =
      clocked M mark bs N := by
  apply installStacks_frame meterPorts_injective
  · rintro (_ | _ | (_ | _ | j)) <;> try rfl
    cases N <;> simp [clocked,meterPorts,trackPort,timedInput,bank,tracks,SymbolTape.track,
      TeamPrivateTimeout.timedTapes,TeamPrivateTimeout.meter,TeamPrivateMeterReset.filled]
  · rintro (_ | _ | _ | _ | (b | ⟨i,side⟩)) outside <;> try rfl
    obtain ⟨⟨t,j⟩,rfl⟩ := finProdFinEquiv.surjective i
    revert outside
    refine Fin.cases ?_ (fun v => ?_) t
    · intro outside
      cases side with
      | true => exact (outside (.loader (.lane j)) rfl).elim
      | false => cases N <;> simp [clocked,loaded,TeamPrivateInput.loaded,timedInput,bank,tracks,
          SymbolTape.track,input,TeamPrivateTimeout.timedTapes,TeamPrivateTimeout.meter,Ne.symm (Fin.succ_ne_zero M.inputTape)]
    · intro _
      cases side <;> simp [clocked,loaded,TeamPrivateInput.loaded,timedInput,bank,tracks,
        input,TeamPrivateTimeout.timedTapes]

/-- Cleaning all simulated tracks leaves only the trusted caller template. -/
theorem install_empty (M : TeamSite.Macro Q Γ m g) (mark : Γ) (bs : List Bool) (N : ℕ) :
    installStacks trackPort (clocked M mark bs N) (fun _ => []) = finished N := by
  apply installStacks_frame trackPort_injective
  · intro _; rfl
  rintro (_ | _ | _ | _ | (b | p)) outside <;> try rfl
  exact (outside p rfl).elim

end TeamPrivateMeterCall

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0271x1
section


-- SOURCE OAI.Computability.BorderVNP.TeamPrivateMeterCall
section
/-! # Complete fixed private code with per-call initialization of the native timer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateMeterCall

open VPVNP.RAMTape TeamPrivateTape
variable {Q Γ : Type} {m g : ℕ}

/-- Finite private control remembers the first burst digit during the independent clock reset. -/
inductive Control (Q : Type) (m g : ℕ) where
  | load (q : TeamPrivateInput.State g)
  | reset (inputHead : Option Bool) (q : TeamPrivateMeterReset.State g)
  | run (q : TeamPrivateFragment.Label Q ((m+1)*g))
  | result (out : Option Bool)

noncomputable instance [Fintype Q] : Fintype (Control Q m g) := derive_fintype% _

def dataLabel : TeamPrivateInput.State g → Control Q m g
  | .done h => .reset h (TeamPrivateMeterReset.entry g)
  | q => .load q

def resetLabel (M : TeamSite.Macro Q Γ m g) (mark : Γ) (data : Option Bool) :
    TeamPrivateMeterReset.State g → Control Q m g
  | .inr (.done meter) => .run (.inl (.ready M.start (timedHeads M mark data meter)))
  | q => .reset data q

/-- Fixed program loading both tapes and clearing all private tape stacks at the signed return. -/
noncomputable def code (M : TeamSite.Macro Q Γ m g) (mark : Γ) : StackCode (Port m g) (Control Q m g)
  | .load q => (TeamPrivateInput.code (fun b => M.alphabet.bits (M.digit b)) q).rename
      (dataPorts M.inputTape) dataLabel
  | .reset data q => (TeamPrivateMeterReset.code (M.alphabet.bits mark) q).rename
      meterPorts (resetLabel M mark data)
  | .run q => TeamPrivateFragment.rows
      (trackTable M.alphabet (TeamPrivateTimeout.table M.alphabet.blank mark M.table))
      trackPort Control.run Control.result q
  | .result out => .halt out.isSome

/-- Exact elementary steps of both deterministic loaders, the timed native simulation, and cleanup. -/
def steps {m g : ℕ} (bs : List Bool) (N n : ℕ) (u : Fin ((m+1)*g) → Track) :=
  TeamPrivateInput.steps g bs + TeamPrivateMeterReset.steps g N +
    (n * (2*((m+1)*g)+2) + 1 + TeamPrivateCleanup.steps (bank u))

/-- A physical call replays the exact native choices and returns with its reusable template intact. -/
theorem run_input (M : TeamSite.Macro Q Γ m g) (mark : Γ) (bs : List Bool) (N : ℕ)
    {n choices out u}
    (native : TeamPrivateFragment.Run (trackTable M.alphabet (TeamPrivateTimeout.table M.alphabet.blank mark M.table))
      n M.start (timedInput M mark bs N) choices out u) (suffix : List Bool) :
    StackRuns (TeamPrivateFragment.replay (code M mark)) (steps bs N n u)
      (.load .start, choices ++ suffix) (initial bs N) (.result out, suffix) (finished N) := by
  have loadRun := (TeamPrivateInput.runs (fun b => M.alphabet.bits (M.digit b)) bs).lift
    (dataPorts M.inputTape) (dataPorts_injective M.inputTape) dataLabel (initial bs N)
    (target := code M mark) (by
      intro q h
      cases q <;> first | rfl | simp [TeamPrivateInput.code] at h)
  have before (p : TeamPrivateInput.Port g) : initial bs N (dataPorts M.inputTape p) =
      TeamPrivateInput.store bs [] (fun _ => []) p := by cases p <;> rfl
  rw [installStacks_eq (dataPorts_injective M.inputTape) _ _ before,install_data] at loadRun
  have resetRun := (TeamPrivateMeterReset.runs (M.alphabet.bits mark) N).lift
    meterPorts meterPorts_injective (resetLabel M mark bs.head?) (loaded M bs N)
    (target := code M mark) (by
      intro q h
      rcases q with (q | q)
      · rfl
      · cases q <;> first | rfl | simp [TeamPrivateMeterReset.code,TeamPrivateInput.code,StackOp.rename] at h)
  rw [installStacks_eq meterPorts_injective _ _ (loaded_meter M bs N),install_meter] at resetRun
  simp only [resetLabel,timedHeads_eq] at resetRun
  have run := TeamPrivateFragment.run_linked native trackPort trackPort_injective Control.run Control.result
    (code M mark) (fun _ => rfl) (clocked M mark bs N) suffix
  rw [installStacks_eq trackPort_injective (clocked M mark bs N) (bank (timedInput M mark bs N))
    (fun _ => rfl),install_empty] at run
  exact (TeamPrivateFragment.replay_segment (loadRun.trans resetRun) (choices ++ suffix)).trans run

/-- Embed the entire clocked call at named labels of the physical site. Other caller stacks retain
their contents, and the entry's private choice suffix is returned without consuming extra bits. -/
theorem run_wired {reg k : ℕ} {R : Type} (M : TeamSite.Macro Q Γ m g) (mark : Γ) (bs : List Bool) (N : ℕ)
    {n choices out u}
    (native : TeamPrivateFragment.Run (trackTable M.alphabet (TeamPrivateTimeout.table M.alphabet.blank mark M.table))
      n M.start (timedInput M mark bs N) choices out u) (suffix : List Bool)
    (target : StackCode (TeamClocked.Port (TeamSite.Layout.Port reg k ((m+1)*g))) R)
    (label : Control Q m g → R) (base : Stacks (TeamClocked.Port (TeamSite.Layout.Port reg k ((m+1)*g))))
    (ready : ∀ p, base (wired reg k m g p) = initial bs N p)
    (rows : ∀ q, (code M mark q).returns = false → target (label q) =
      (code M mark q).rename (wired reg k m g) label) :
    StackRuns (TeamPrivateFragment.replay target) (steps bs N n u)
      (label (.load .start), choices ++ suffix) base (label (.result out), suffix)
      (installStacks (wired reg k m g) base (finished N)) := by
  have lift := TeamLink.replay_lift (run_input M mark bs N native suffix) target (wired reg k m g)
    (wired_injective reg k m g) label base rows
  rwa [installStacks_eq (wired_injective reg k m g) _ _ ready] at lift

end TeamPrivateMeterCall

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamPrivateMeterCallCost
section
/-! # Physical time for the trusted private clock, including resetting and cleaning its tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateMeterCall

open TeamPrivateTape
variable {Q Γ : Type} {m g : ℕ}

private theorem cells_eq_sum (a : Alphabet Γ g) {v : ℕ} (ts : Fin v → SymbolTape Γ) :
    cells (tracks a ts) = ∑ i : Fin v, ∑ j : Fin g,
      (((ts i).track a j).left.length + ((ts i).track a j).right.length) := by
  unfold cells tracks
  rw [Fintype.sum_equiv finProdFinEquiv.symm _ (fun z : Fin v × Fin g =>
    ((ts z.1).track a z.2).left.length + ((ts z.1).track a z.2).right.length) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]

/-- The initial tapes occupy at most one encoded input string and one encoded unary clock. -/
theorem timedInput_cells_le (M : TeamSite.Macro Q Γ m g) (mark : Γ) (bs : List Bool) (N : ℕ) :
    cells (timedInput M mark bs N) ≤ (N+bs.length)*g := by
  rw [timedInput,cells_eq_sum,Fin.sum_univ_succ]
  simp only [TeamPrivateTimeout.timedTapes,Fin.cons_zero,Fin.cons_succ]
  rw [← cells_eq_sum]
  have data := input_cells_le M.alphabet M.digit M.inputTape bs
  have timer : ∑ j : Fin g, (((TeamPrivateTimeout.meter M.alphabet.blank mark [] N).track M.alphabet j).left.length +
        ((TeamPrivateTimeout.meter M.alphabet.blank mark [] N).track M.alphabet j).right.length) ≤ N*g := by
    cases N <;> simp [TeamPrivateTimeout.meter,SymbolTape.track]
    nlinarith
  rw [Nat.add_mul]
  exact Nat.add_le_add timer data

/-- A uniform linear physical time bound in the actual burst, unary budget, and native steps. -/
theorem steps_le (M : TeamSite.Macro Q Γ m g) (mark : Γ) (bs : List Bool) (N : ℕ) {n choices out u}
    (native : TeamPrivateFragment.Run (trackTable M.alphabet (TeamPrivateTimeout.table M.alphabet.blank mark M.table))
      n M.start (timedInput M mark bs N) choices out u) :
    steps bs N n u ≤ (2*g+4)*bs.length + (2*g+9)*N + n*(3*((m+1)*g)+2) + 2*((m+1)*g)+10 := by
  have cleanup := TeamPrivateFragment.run_cost_le native
  have init := timedInput_cells_le M mark bs N
  have len : bs.tail.length ≤ bs.length := by simp
  have reset : N-1 ≤ N := Nat.sub_le ..
  have lenBound := Nat.mul_le_mul_left (g+4) len
  have resetBound := Nat.mul_le_mul_left (g+4) reset
  unfold steps TeamPrivateInput.steps TeamPrivateMeterReset.steps
  nlinarith

end TeamPrivateMeterCall

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteTrustedClock
section


/-! # Measuring the private call deadline on the real processor input

This fixed program measures its own complete input once, prior to decoding the site.
A separate unary bank retains one mark for every allowed native private-tape transition.
The ordinary signed processor clock still bounds the whole computation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TrustedClock

open VPVNP RAMTape UniversalMachine StackCompiler Filter


variable {K Q : Type} [DecidableEq K]

/-- Canonical bank after measuring the raw, prefix-bearing physical input. -/
def installed (input : K) (raw : Word) : Stacks (TeamClocked.Port K) :=
  Function.update (Function.update (labeledInput (.user input) raw) (.tally .length)
    (List.replicate raw.length true)) (.tally .fuel) (List.replicate (raw.length^25) true)

/-- The original raw input, every ordinary site stack, and both private counters at entry. -/
theorem installed_fields (input : K) (raw : Word) :
    (installed input raw) ∘ TeamClocked.Port.user = labeledInput input raw ∧
      installed input raw (.tally .length) = List.replicate raw.length true ∧
      installed input raw (.tally .fuel) = List.replicate (raw.length^25) true ∧
      ∀ p, installed input raw (.reader p) = [] := by
  constructor
  · funext p
    simp [installed,labeledInput]
  · simp [installed,labeledInput]

/-- Measure the actual raw input and then execute the fixed site table. The latter
may access the separate trusted template at each genuine private call boundary. -/
def code (input : K) (body : StackCode (TeamClocked.Port K) Q) (start : Q) :
    StackCode (TeamClocked.Port K) ((TeamClocked.startup input 25).State ⊕ Q)
  | .inl q => ((TeamClocked.startup input 25).body.code q).rename id (Option.elim · (.inr start) Sum.inl)
  | .inr q => (body q).rename id Sum.inr

/-- The measuring prefix makes no signed or nondeterministic choices. -/
def negative (input : K) (neg : Q → Bool) : (TeamClocked.startup input 25).State ⊕ Q → Bool :=
  Sum.elim (fun _ => false) neg

/-- Exact physical startup from an otherwise empty stack bank, reaching the entry of
the actual site body with the preserved input and its length-dependent unary template. -/
theorem prepare (input : K) (body : StackCode (TeamClocked.Port K) Q) (start : Q) (raw : Word) :
    StackRuns (code input body start) (TeamClocked.prepSteps 25 raw.length)
      (.inl (TeamClocked.startup input 25).body.entry) (labeledInput (.user input) raw)
      (.inr start) (installed input raw) := by
  let label (z : Option (TeamClocked.startup input 25).State) :
      (TeamClocked.startup input 25).State ⊕ Q := z.elim (.inr start) Sum.inl
  have row (q) (hc : ((TeamClocked.startup input 25).body.standalone q).returns = false) :
      code input body start (label q) = ((TeamClocked.startup input 25).body.standalone q).rename id label := by
    cases q with
    | none => contradiction
    | some q => rfl
  let base := labeledInput (TeamClocked.Port.user input) raw
  have eqs (s : Stacks (TeamClocked.Port K)) : installStacks id base s = s := by
    funext i; exact installStacks_at Function.injective_id base s i
  simpa only [eqs,label,Option.elim_some,Option.elim_none,installed,TeamClocked.prepared] using
    (TeamClocked.startup_runs input 25 raw).lift id Function.injective_id label base row

/-- The measuring prefix and its deterministic native startup consume exactly their
charged steps. After that prefix, all signed paths are paths of the selected site body. -/
theorem paths_after (input : K) (body : StackCode (TeamClocked.Port K) Q) (neg : Q → Bool)
    (start : Q) (raw : Word) (fuel : ℕ) :
    TeamStack.paths (code input body start) (negative input neg) (fuel+TeamClocked.prepSteps 25 raw.length)
      (.inl (TeamClocked.startup input 25).body.entry) (labeledInput (.user input) raw) =
      TeamStack.paths body neg fuel start (installed input raw) := by
  let bank := installed input raw
  have h := TeamGuard.paths_lift (target := code input body start) (src := body) (neg := neg)
    (neg' := negative input neg) id Function.injective_id Sum.inr bank (fun _ => rfl)
    (fun _ => rfl) fuel start bank
  have eq : installStacks id bank bank = bank := by funext p; exact installStacks_at Function.injective_id bank bank p
  rw [eq] at h
  exact (TeamGuard.runs_paths (prepare input body start raw) (negative input neg) fuel).trans h

/-- The trusted preparation leaves at least `n^35` steps to the ordinary site body
inside its independently measured `n^36` processor clock. -/
theorem eventually_prep_room :
    ∀ᶠ n : ℕ in atTop, n^35 + TeamClocked.prepSteps 25 n ≤ n^36 := by
  let c := (26*25+113)*2^26
  filter_upwards [eventually_ge_atTop (c+8)] with n hn
  have one : 1 ≤ n := by omega
  have hp := SiteFuel.work_le n 0 0 25 (by decide) (Nat.zero_le _) (Nat.zero_le _)
  have hmul : (n+1)^26 ≤ (2*n)^26 := Nat.pow_le_pow_left (by omega) _
  rw [mul_pow] at hmul
  have work : (SiteFuel.program 25).work (SiteFuel.initial n 0 0) ≤ c*n^26 :=
    hp.trans ((Nat.mul_le_mul_left _ hmul).trans_eq (Nat.mul_assoc ..).symm)
  have n35 : n^26 ≤ n^35 := Nat.pow_le_pow_right one (by decide)
  have lin : n ≤ n^35 := Nat.le_self_pow (by decide) _
  have pos : 1 ≤ n^35 := Nat.one_le_pow _ _ one
  change n^35+(5*n+2+(SiteFuel.program 25).work (SiteFuel.initial n 0 0)) ≤ n^36
  rw [show n^36 = n*n^35 by ring]
  calc
    _ ≤ (c+8)*n^35 := by
      have hwork := work.trans (Nat.mul_le_mul_left c n35)
      rw [Nat.add_mul]; omega
    _ ≤ n*n^35 := Nat.mul_le_mul_right _ hn

variable [Fintype K] [Fintype Q]

/-- A single physical universal program with an independent clock for all site work.
Neither the program code nor its private transition allowance is supplied as advice. -/
noncomputable def machine (input : K) (body : StackCode (TeamClocked.Port K) Q) (neg : Q → Bool) (start : Q) : Program :=
  TeamClocked.machine (.user input) 36 (code input body start) (negative input neg)
    (.inl (TeamClocked.startup input 25).body.entry)

/-- The actual signed coefficient of every sufficiently long word carrying this code
is precisely the body running on the physical input and its true private clock bank. -/
theorem eventually_value (input : K) (body : StackCode (TeamClocked.Port K) Q) (neg : Q → Bool) (start : Q) :
    ∀ᶠ n : ℕ in atTop, ∀ payload : Word,
      let raw := programPrefix (machine input body neg start) ++ payload
      raw.length = n → signedCount raw.get =
        TeamStack.paths body neg (n^36-TeamClocked.prepSteps 25 n) start (installed input raw) := by
  filter_upwards [TeamClocked.eventually_prefix_value (.user input) 36 (by decide) (by decide)
    (code input body start) (negative input neg) (.inl (TeamClocked.startup input 25).body.entry),
    eventually_prep_room] with n eval room
  intro payload raw hn
  have run := eval payload hn
  have endRun := paths_after input body neg start raw (n^36-TeamClocked.prepSteps 25 n)
  rw [hn, Nat.sub_add_cancel (by omega)] at endRun
  exact run.trans endRun

end TeamSite.TrustedClock

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteClockPhases
section


/-! # Processor initialization before any private call

The endpoint startup is entered only from the physical prelude. Once a site starts
its RAM loop, its deterministic steps and its signed choices cannot re-enter the
startup. Thus replacing the private-call rows preserves the existing physical
initialization proof, even for a prelude whose exact internal labels were hidden.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TrustedClock

open VPVNP RAMTape BurstRAM

variable {K J Q S : Type}

/-- Predicate on all successor labels of one instruction, for both values of every
choice and all possible symbols read by a pop. -/
def successors (good : Q → Prop) : StackOp K Q → Prop
  | .push _ _ q | .goto q => good q
  | .pop _ f => ∀ b, good (f b)
  | .choose l r => good l ∧ good r
  | .halt _ => True

theorem successor_rename (ports : K → J) (labels : Q → S) (good : S → Prop)
    (op : StackOp K Q) : successors good (op.rename ports labels) ↔ successors (good ∘ labels) op := by
  cases op <;> rfl

theorem all_successors (ports : K → J) (labels : Q → S) {good : S → Prop} (h : ∀ q, good (labels q))
    (op : StackOp K Q) : successors good (op.rename ports labels) := by
  rw [successor_rename]
  cases op <;> simp only [successors,Function.comp_apply] <;> aesop

theorem step_next [DecidableEq K] {C : StackCode K Q} {q s q' t} (step : StackStep C q s q' t)
    {good : Q → Prop} (h : successors good (C q)) : good q' := by
  cases step with
  | push eq => simpa only [eq,successors] using h
  | goto eq => simpa only [eq,successors] using h
  | pop eq =>
    rw [eq] at h
    exact h _

variable {p r k a m g : ℕ} {Γ : Type} (P : TeamOpcode.Program p r k a)
variable (lib : Fin a → Macro Q Γ m g)

/-- Once initialization finishes the processor can visit the loop, final frame,
sorter and terminal states. None of these can enter the frame startup again. -/
def afterStartup : Processor.Label P Q m g → Prop
  | .block (.startup _ _) => False
  | .block _ | .close _ _ | .sort _ _ | .reject => True
  | _ => False

private theorem finish_late (sign : Option Bool) (ok : Bool) :
    afterStartup P (.block (Endpoint.finishLabel sign ok) : Processor.Label P Q m g) := by
  cases ok <;> trivial

private theorem phase_step (q : Processor.Label P Q m g) (late : afterStartup P q) :
    successors (afterStartup P) (Processor.code P lib q) := by
  cases q with
  | block x =>
    cases x with
    | startup => contradiction
    | done => trivial
    | invalid => trivial
    | loop last x =>
      rw [Processor.code,successor_rename] <;> try (intro sg eq; cases eq)
      cases x <;> simp only [Endpoint.code] <;> first | trivial | exact all_successors _ _ (fun _ => by trivial) _
    | finish sign x =>
      rw [Processor.code,successor_rename] <;> try (intro sg eq; cases eq)
      cases x <;> simp only [Endpoint.code] <;> first | apply finish_late | exact all_successors _ _ (fun _ => by trivial) _
  | close sign x =>
    change successors _ ((_ : StackOp _ _).rename _ _)
    apply all_successors
    rintro (_|_) <;> trivial
  | sort sign x =>
    apply all_successors
    intro; trivial
  | reject => trivial
  | _ => contradiction

/-- The original processor never returns from an already started RAM loop to the
initial endpoint state. -/
theorem afterStartup_runs {t q s q' s'} (run : StackRuns (Processor.code P lib) t q s q' s')
    (late : afterStartup P q) : afterStartup P q' := by
  induction run with
  | nil => exact late
  | cons step tail ih => exact ih (step_next step (phase_step P lib _ late))

theorem step_lift_row {K J Q R : Type} [DecidableEq K] [DecidableEq J] {src : StackCode K Q}
    {target : StackCode J R} {q s q' s'} (step : StackStep src q s q' s') (ports : K → J)
    (inj : Function.Injective ports) (label : Q → R) (outer : Stacks J)
    (row : target (label q) = (src q).rename ports label) :
    StackStep target (label q) (installStacks ports outer s) (label q') (installStacks ports outer s') := by
  cases step with
  | push eq =>
    rw [eq,StackOp.rename] at row
    simpa only [installStacks_at inj,installStacks_update inj] using
      (StackStep.push (s := installStacks ports outer s) row)
  | pop eq =>
    rw [eq,StackOp.rename] at row
    simpa only [Function.comp_apply,installStacks_at inj,installStacks_update inj] using
      (StackStep.pop (s := installStacks ports outer s) row)
  | goto eq => exact .goto (row.trans (by simp [eq]))

/-- Transport any actual physical prelude into a processor that changes only the
private-call phase, while retaining the trusted template and all other extra stacks. -/
theorem lift_prelude {R : Type} {J : Type} [DecidableEq J] (target : StackCode J R)
    (ports : Layout.Port r k (m*g) → J) (inj : Function.Injective ports) (label : Processor.Label P Q m g → R)
    (outer : Stacks J) (rows : ∀ q, ¬ afterStartup P q → target (label q) = ((Processor.code P lib) q).rename ports label)
    {t q s q' s'} (run : StackRuns (Processor.code P lib) t q s q' s') (early : ¬ afterStartup P q') :
    StackRuns target t (label q) (installStacks ports outer s) (label q') (installStacks ports outer s') := by
  induction run with
  | nil => exact .nil ..
  | cons step tail ih =>
    have e : ¬ afterStartup P _ := fun h => early (afterStartup_runs P lib (.cons step tail) h)
    exact .cons (step_lift_row step ports inj label outer (rows _ e)) (ih early)

end TeamSite.TrustedClock

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteTimedDispatch
section


/-! # The trusted native macro call inside the actual signed site table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP BurstRAM RAMTape UniversalMachine TeamPrivateFragment TeamPrivateTape

variable {p reg k routines m g : ℕ} {Q Γ : Type}

/-- The ordinary site control and stack bank are widened by the timer's one symbol tape.
Its initial bits are installed only by the private call's trusted reset code. -/
noncomputable def extend (M : Macro Q Γ m g) (mark : Γ) : Macro Q Γ (m+1) g :=
  ⟨M.alphabet,M.digit,M.inputTape.succ,TeamPrivateTimeout.table M.alphabet.blank mark M.table,M.start⟩

/-- The outer site states and the private call's real finite control have distinct labels.
The return state remembers exactly the signed continuation and the post-probe program counter. -/
inductive Label (P : TeamOpcode.Program p reg k routines) (Q : Type) (m g : ℕ) where
  | site (q : Processor.Label P Q (m+1) g)
  | call (last : Bool) (sign : Option Bool) (routine : Fin routines) (pc : Fin p)
      (q : TeamPrivateMeterCall.Control Q m g)

noncomputable instance (P : TeamOpcode.Program p reg k routines) [Fintype Q] : Fintype (Label P Q m g) :=
  derive_fintype% _

variable (P : TeamOpcode.Program p reg k routines) (lib : Fin routines → Macro Q Γ m g)
variable (mark : Fin routines → Γ)

/-- Actual call-site program. The burst callback has already populated its physical input
stack when it reaches `.load .start`. All private returns pass through the original signed
resume code, including timeout and zero-weight results. -/
noncomputable def code : StackCode (TeamClocked.Port (Layout.Port reg k ((m+1)*g))) (Label P Q m g)
  | .site (.block (.loop last (.privateCall sg j pc (.load .start)))) =>
    .goto (.call last sg j pc (.load .start))
  | .site q => (Processor.code P (fun j => extend (lib j) (mark j)) q).rename TeamClocked.Port.user Label.site
  | .call last sg j pc (.result out) => .goto (.site (.block (.loop last (.privateCall sg j pc (.result out)))))
  | .call last sg j pc q => (TeamPrivateMeterCall.code (lib j) (mark j) q).rename
      (TeamPrivateMeterCall.wired reg k m g) (.call last sg j pc)

/-- The finite sign of a completed timed processor, inherited from its real sorter. -/
def negative : Label P Q m g → Bool
  | .site q => Processor.negative q
  | .call .. => false

/-- The fixed universal-machine description actually placed before the processor input.
Its clock preparation reads the word containing this very description. -/
noncomputable def machine [Fintype Q] : Program :=
  TrustedClock.machine Layout.input (code P lib mark) (negative P) (.site Processor.start)

/-- Every ordinary site instruction except entry to a private macro retains its original
continuations and stack actions in the larger physical bank. -/
theorem site_row (q : Processor.Label P Q (m+1) g)
    (ordinary : ∀ last sg j pc, q ≠ .block (.loop last (.privateCall sg j pc (.load .start)))) :
    code P lib mark (.site q) =
      (Processor.code P (fun j => extend (lib j) (mark j)) q).rename TeamClocked.Port.user Label.site := by
  cases q <;> try rfl
  rename_i q
  cases q <;> try rfl
  rename_i last q
  cases q <;> try rfl
  rename_i sg j pc q
  cases q <;> try rfl
  rename_i q
  cases q <;> first | rfl | exact False.elim (ordinary last sg j pc rfl)

/-- At the actual burst continuation the timed dispatcher, loader, native reset,
clocked symbol-table execution and signed return are one replay, including the
private choice suffix and restored unary template. -/
theorem run_call (last : Bool) (sg : Option Bool) (j : Fin routines) (pc : Fin p)
    (bs : List Bool) (N : ℕ) {steps choices out tracks}
    (native : Run (trackTable (lib j).alphabet (TeamPrivateTimeout.table (lib j).alphabet.blank (mark j) (lib j).table))
      steps (lib j).start (TeamPrivateMeterCall.timedInput (lib j) (mark j) bs N) choices out tracks)
    (suffix : List Bool) (base : Stacks (TeamClocked.Port (Layout.Port reg k ((m+1)*g))))
    (ready : ∀ a, base (TeamPrivateMeterCall.wired reg k m g a) = TeamPrivateMeterCall.initial bs N a) :
    StackRuns (replay (code P lib mark)) (TeamPrivateMeterCall.steps bs N steps tracks + 2)
      (.site (.block (.loop last (.privateCall sg j pc (.load .start)))),choices++suffix) base
      (.site (.block (.loop last (.privateCall sg j pc (.result out)))),suffix)
      (installStacks (TeamPrivateMeterCall.wired reg k m g) base (TeamPrivateMeterCall.finished N)) := by
  let label := Label.call (P := P) (Q := Q) (m := m) (g := g) last sg j pc
  have call := TeamPrivateMeterCall.run_wired (lib j) (mark j) bs N native suffix (code P lib mark) label base ready
    (fun q h => by cases q <;> first | rfl | simp [TeamPrivateMeterCall.code] at h)
  have enter : StackStep (replay (code P lib mark))
      (.site (.block (.loop last (.privateCall sg j pc (.load .start)))),choices++suffix) base
      (label (.load .start),choices++suffix) base := .goto rfl
  let endBank := installStacks (TeamPrivateMeterCall.wired reg k m g) base (TeamPrivateMeterCall.finished N)
  have leave : StackStep (replay (code P lib mark)) (label (.result out),suffix) endBank
      (.site (.block (.loop last (.privateCall sg j pc (.result out)))),suffix) endBank := .goto rfl
  exact .cons enter (call.trans (.cons leave (.nil ..)))

/-- All pre-loop physical site steps can be replayed after the native n^25 startup.
The old stack bank is embedded without modifying the trusted template. -/
theorem prelude_run {t q bank} (raw : List Bool)
    (old : StackRuns (Processor.code P (fun j => extend (lib j) (mark j))) t Processor.start
      (StackCompiler.labeledInput Layout.input raw) q bank) (early : ¬ TrustedClock.afterStartup P q) :
    let installed := TrustedClock.installed (Layout.input (r := reg) (k := k) (d := (m+1)*g)) raw
    StackRuns (code P lib mark) t (.site Processor.start) installed (.site q)
      (installStacks TeamClocked.Port.user installed bank) := by
  intro installed
  have run := TrustedClock.lift_prelude P _ (code P lib mark) TeamClocked.Port.user
    (fun _ _ => TeamClocked.Port.user.inj) Label.site installed (fun z hz =>
      site_row P lib mark z fun last sg j pc eq => hz (eq ▸ (by trivial))) old early
  have init := (TrustedClock.installed_fields (Layout.input (r := reg) (k := k) (d := (m+1)*g)) raw).1
  have same := installStacks_eq (ports := TeamClocked.Port.user) (fun _ _ => TeamClocked.Port.user.inj) installed _ (congrFun init)
  rwa [same] at run

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteTimedBoundary
section


/-! # The physical private-call input and signed return on the site's ordinary stacks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP BurstRAM RAMTape TeamPrivateFragment
variable {p reg k routines m g : ℕ} {Q Γ : Type}
local notation "Bank" => Stacks (TeamClocked.Port (Layout.Port reg k ((m+1)*g)))

/-- The only additional state needed when a real burst has placed its probe values on
the usual private input stack. The private-template stack is the output of the trusted
site initialization and the three extra scratch stacks start empty. -/
def MeterReady (b : Bank) (N : ℕ) : Prop :=
  b (.tally .fuel) = List.replicate N true ∧ b (.reader .tmp) = [] ∧
    b (.reader .input) = [] ∧ b (.reader .size) = []

/-- Installing ordinary site stacks preserves the clock template and every reset
scratch word. -/
theorem MeterReady.install {b : Bank} {N : ℕ} (ready : MeterReady b N)
    (ordinary : Stacks (Layout.Port reg k ((m+1)*g))) :
    MeterReady (installStacks TeamClocked.Port.user b ordinary) N := by
  simpa [MeterReady,installStacks] using ready

/-- The template and reset scratch are supplied by measuring the entire actual raw word. -/
theorem installed_ready (raw : List Bool) :
    MeterReady (TrustedClock.installed (Layout.input (r := reg) (k := k) (d := (m+1)*g)) raw) (raw.length^25) := by
  have h := TrustedClock.installed_fields (Layout.input (r := reg) (k := k) (d := (m+1)*g)) raw
  exact ⟨h.2.2.1,h.2.2.2 _,h.2.2.2 _,h.2.2.2 _⟩

/-- At the callback, the ordinary burst words and trusted auxiliary state give the
whole input required by the private finite table, even for malformed probe data. -/
theorem ready_of_site {b : Bank} {N : ℕ} (bs : List Bool) (meter : MeterReady b N)
    (native : b ∘ TeamClocked.Port.user ∘ Layout.site ∘ privateTape = TeamPrivateInput.initial bs) :
    ∀ x, b (TeamPrivateMeterCall.wired reg k m g x) = TeamPrivateMeterCall.initial bs N x := by
  rintro (_ | _ | _ | _ | i)
  · exact meter.1
  · exact meter.2.1
  · exact meter.2.2.1
  · exact meter.2.2.2
  · exact congrFun native i

/-- Each actual native return leaves the true per-site template ready for the next
burst and empties the three reset scratch stacks. -/
theorem returned_ready (b : Bank) (N : ℕ) :
    MeterReady (installStacks (TeamPrivateMeterCall.wired reg k m g) b (TeamPrivateMeterCall.finished N)) N := by
  have read := installStacks_at (TeamPrivateMeterCall.wired_injective reg k m g) b (TeamPrivateMeterCall.finished N)
  exact ⟨read .template,read .copyScratch,read .meterRaw,read .meterScratch⟩

/-- All ordinary caller stacks equal the old bank with exactly its private workspace
cleared. This includes the data bit lanes and the timer's symbol lanes. -/
theorem return_user (b : Bank) (N : ℕ) :
    (installStacks (TeamPrivateMeterCall.wired reg k m g) b (TeamPrivateMeterCall.finished N)) ∘
        TeamClocked.Port.user =
      installStacks (Layout.site ∘ privateTape) (b ∘ TeamClocked.Port.user)
        (fun _ : TeamPrivateInput.NativePort (m+1) g => []) := by
  funext p
  by_cases h : ∃ i : TeamPrivateInput.NativePort (m+1) g, Layout.site (privateTape i) = p
  · obtain ⟨i,rfl⟩ := h
    exact (installStacks_at (TeamPrivateMeterCall.wired_injective reg k m g) b (TeamPrivateMeterCall.finished N)
      (.native i)).trans (installStacks_at (Layout.site_injective.comp privateTape_injective)
        (b ∘ TeamClocked.Port.user) (fun _ => []) i).symm
  · have absent : ∀ x, TeamPrivateMeterCall.wired reg k m g x ≠ .user p := by
      rintro (_|_|_|_|i) eq <;> first | exact h ⟨i,TeamClocked.Port.user.inj eq⟩ | cases eq
    have absent' : ∀ i : TeamPrivateInput.NativePort (m+1) g, (Layout.site ∘ privateTape) i ≠ p :=
      fun i eq => h ⟨i,eq⟩
    exact (installStacks_outside b (TeamPrivateMeterCall.finished N) absent).trans
      (installStacks_outside (b ∘ TeamClocked.Port.user) (fun _ => []) absent').symm

/-- A fixed native callback on any actual burst, including malformed words, consumes
a prefix of the supplied private choices, returns within the metered transition count,
and restores the physical clock for subsequent bursts. -/
theorem run_any (P : TeamOpcode.Program p reg k routines) (lib : Fin routines → Macro Q Γ m g)
    (mark : Fin routines → Γ) (distinct : ∀ j, (lib j).alphabet.blank ≠ mark j)
    (last : Bool) (sg : Option Bool) (j : Fin routines) (pc : Fin p) {w : ℕ} (vs : List (Word w))
    (N : ℕ) (supply : TeamSiteChoices.Supply) (suffix : List Bool) (b : Bank) (meter : MeterReady b N)
    (burst : b ∘ TeamClocked.Port.user ∘ Layout.site ∘ privateTape =
      TeamPrivateInput.initial (TeamPrivateCall.inputBits vs)) :
    ∃ used steps, used ≤ steps ∧ steps < N+1 ∧ ∃ (out : Option Bool) (tracks : Fin ((m+1)*g) → TeamPrivateTape.Track),
      (lib j).timedEval (mark j) N vs (TeamSiteChoices.takeBits supply used) = some (TeamPrivateCall.sign out) ∧
      let endBank := installStacks (TeamPrivateMeterCall.wired reg k m g) b (TeamPrivateMeterCall.finished N)
      StackRuns (replay (code P lib mark)) (TeamPrivateMeterCall.steps (m := m) (g := g) (TeamPrivateCall.inputBits vs) N steps tracks+2)
        (.site (.block (.loop last (.privateCall sg j pc (.load .start)))),TeamSiteChoices.takeBits supply used++suffix) b
        (.site (.block (.loop last (.privateCall sg j pc (.result out)))),suffix) endBank ∧ MeterReady endBank N := by
  obtain ⟨u,n,hu,hn,out,tr,run,eval⟩ := (lib j).timed_prefix_run (mark j) (distinct j) N vs supply
  exact ⟨u,n,hu,hn,out,tr,eval,run_call P lib mark last sg j pc (TeamPrivateCall.inputBits vs) N run suffix b
    (ready_of_site _ meter burst), returned_ready b N⟩

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteTimedRegular
section


/-! # Replaying ordinary loop segments inside the trusted-clock processor

At the private loader boundary an ordinary segment stops. The next segment is
the separately installed, metered native call. All ordinary registers, record
ports and program counters retain their existing physical embeddings.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP RAMTape BurstRAM TeamPrivateFragment TeamSite.Work
open RAMSerialization (WordRecord)
variable {Q Γ : Type} {w p r k a m g H : ℕ} {hw : 2 ≤ w+1}

/-- Actual location of a local RAM work port, including the shared physical record buffer. -/
abbrev loopPort (q : TeamSite.Port r k ((m+1)*g)) : TeamClocked.Port (Layout.Port r k ((m+1)*g)) :=
  .user (Layout.site q)

theorem loopPort_injective : Function.Injective (loopPort (r:=r) (k:=k) (m:=m) (g:=g)) :=
  (fun _ _ h => Layout.site_injective (TeamClocked.Port.user.inj h))

/-- Genuine outer site label for a local RAM instruction. -/
abbrev loopLabel {P : TeamOpcode.Program p r k a} (last : Bool) (q : Loop.Label P Q (m+1) g) : Label P Q m g :=
  .site (.block (.loop last q))

/-- Elementary loop fragments are cut at entry to the separately metered macro. -/
noncomputable def regular (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (mark : Fin a → Γ) :
    StackCode (TeamSite.Port r k ((m+1)*g)) (Loop.Label P Q (m+1) g)
  | .privateCall _ _ _ (.load .start) => .halt false
  | q => Loop.code P (fun j => extend (lib j) (mark j)) q

variable (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (mark : Fin a → Γ)

private theorem regular_row (last : Bool) (q : Loop.Label P Q (m+1) g)
    (h : (regular P lib mark q).returns = false) :
    code P lib mark (loopLabel last q) = (regular P lib mark q).rename loopPort (loopLabel last) := by
  have away : ∀ sg j pc, q ≠ .privateCall sg j pc (.load .start) := by
    rintro sg j pc rfl
    contradiction
  rw [site_row P lib mark _ (fun _ _ _ _ eq => by
    cases eq
    exact away _ _ _ rfl)]
  have mount (op : StackOp (TeamSite.Port r k ((m+1)*g)) (Loop.Label P Q (m+1) g)) :
      (((op.rename Endpoint.Port.site (.loop last)).rename Processor.endpoint .block).rename
        TeamClocked.Port.user Label.site) = op.rename loopPort (loopLabel last) := by
    cases op <;> rfl
  cases q with
  | close sg live | reject => contradiction
  | privateCall sg j pc q =>
    cases q with
    | load t =>
      cases t <;> first | exact (away sg j pc rfl).elim | (simp only [Processor.code,Endpoint.code,regular]; exact mount _)
    | run _ | result _ => simp only [Processor.code,Endpoint.code,regular]; exact mount _
  | _ => simp only [Processor.code,Endpoint.code,regular]; exact mount _

/-- An ordinary loop segment replays on the actual larger processor, preserving
all external ports, including the independent reusable timer. -/
theorem regular_lift (last : Bool) {t q bs q' rest out}
    (base : Stacks (TeamClocked.Port (Layout.Port r k ((m+1)*g))))
    (h : StackRuns (replay (regular P lib mark)) t (q,bs) (base ∘ loopPort) (q',rest) out) :
    StackRuns (replay (code P lib mark)) t (loopLabel last q,bs) base
      (loopLabel last q',rest) (installStacks loopPort base out) := by
  have x := TeamLink.replay_lift h (code P lib mark) loopPort loopPort_injective (loopLabel last) base
    (regular_row P lib mark last)
  rwa [installStacks_eq loopPort_injective base (base ∘ loopPort) (fun _ => rfl)] at x

/-- The guarded opcode fetch, charge, and transition to its callback are entirely
outside private invocation and consume no branch bits. -/
theorem regular_clock (sg : Option Bool) (pub : Fin k → Word w) (s : TeamOpcode.State w p r)
    (block left elapsed max : Word w) (safe : elapsed.val+left.val < 2^w)
    (base : Stacks (TeamSite.Port r k ((m+1)*g)))
    (hc : base ∘ TeamSite.Port.clock = TeamLocalClock.bank pub s block left elapsed max) (bits : List Bool) :
    let x := TeamLocalClock.Loop.result P pub s block left elapsed max
    ∃ n ≤ 1050*(w+1)^2, StackRuns (replay (regular P lib mark)) n (.clock sg (.enter s.pc),bits) base
      (.clock sg (.exit x.1),bits) (installStacks TeamSite.Port.clock base x.2) := by
  intro x
  obtain ⟨n,hn,run⟩ := TeamLocalClock.Loop.step P pub s block left elapsed max safe
  have lift := run.lift TeamSite.Port.clock (fun _ _ h => TeamSite.Port.clock.inj h) (Loop.Label.clock sg) base
    (target := regular P lib mark) (by intro q h; cases q <;> first | rfl | simp [TeamLocalClock.Loop.rows] at h)
  have he := installStacks_eq (fun _ _ h => TeamSite.Port.clock.inj h) base
    (TeamLocalClock.bank pub s block left elapsed max) (congrFun hc)
  exact ⟨n,hn,by simpa only [he] using replay_segment lift bits⟩

/-- The shared timestamp clear runs after every admitted callback, including private zero. -/
theorem regular_reset (sg : Option Bool) (pc : Fin p) (s : Stacks (TeamSite.Port r k ((m+1)*g))) (bs : List Bool) :
    StackRuns (replay (regular P lib mark)) ((s (.clock .stamp)).length+1)
      (Loop.resume sg pc,bs) s (.clock sg (.enter pc),bs) (Function.update s (.clock .stamp) []) :=
  replay_segment (TeamLink.routine_id (SliceArithmetic.CallClear.clear_runs _ s) (regular P lib mark)
    (.reset sg pc) (.clock sg (.enter pc)) (fun _ => rfl)) bs

/-- An ordinary adaptive read or write uses its actual old-word bits and emits the
canonical record pair while preserving the timer boundary. -/
theorem regular_memory (sg : Option Bool) (pc : Fin p) (op : TeamMemoryCallback.Op r)
    (old : Word w) (suffix : List Bool) {rs : List (WordRecord (w+1))}
    {s : Stacks (TeamSite.Port r k ((m+1)*g))} (h : Ready hw H rs s) (pub : Fin k → Word w)
    (state : TeamOpcode.State w p r) (meter : Fin 6 → Word w) (tick cap : Word w)
    (clock : s ∘ TeamSite.Port.clock = TeamLocalClock.banks pub state.logged meter cap (wordBits tick))
    (free : rs.length+2 ≤ 4*H) :
    ∃ t out, t ≤ 186*w+227 ∧ StackRuns (replay (regular P lib mark)) t
      (.clock sg (.exit (.callback (memoryExit pc op))), (wordBits old).reverse ++ suffix) s
      (Loop.resume sg pc,suffix) out ∧ Ready hw H (rs ++ TeamMemoryCallback.pair op state.reg tick old) out ∧
      out ∘ TeamSite.Port.clock = TeamLocalClock.banks pub
        (TeamOpcode.State.logged ⟨pc,TeamMemoryCallback.registers op state.reg old⟩) meter cap (wordBits tick) := by
  have ready := h.memoryReady (pub := pub) (reg := state.reg) (tick := tick)
    (funext fun j => congrFun clock (.isa j)) (congrFun clock .stamp) (congrFun clock .copyScratch)
  obtain ⟨t,b,ht,run,out⟩ := TeamMemoryCallback.run op old suffix ready free
  let label := Loop.Label.memory (P := P) (Q := Q) (m := m+1) (g := g) sg pc op
  have path := TeamLink.replay_lift run (regular P lib mark) memory memory_injective label s (by
    intro j hj; cases j <;> first | rfl | simp [TeamMemoryCallback.code] at hj)
  have first : StackRuns (replay (regular P lib mark)) 1
      (.clock sg (.exit (.callback (memoryExit pc op))), (wordBits old).reverse ++ suffix) s
      (label (TeamMemoryCallback.entry op), (wordBits old).reverse ++ suffix) s := by
    cases op <;> exact .cons (.goto rfl) (.nil ..)
  have last : StackRuns (replay (regular P lib mark)) 1 (label .done,suffix) (withMemory s b)
      (Loop.resume sg pc,suffix) (withMemory s b) := .cons (.goto rfl) (.nil ..)
  rw [installStacks_eq memory_injective s (s ∘ memory) (fun _ => rfl), installMemory] at path
  refine ⟨_,_,by omega,(first.trans path).trans last,h.withMemory out,?_⟩
  funext j
  cases j with
  | isa j => exact congrFun out.registers j
  | stamp => exact out.time
  | copyScratch => exact out.tmp
  | meter j => exact congrFun clock (.meter j)
  | maxBurst => exact congrFun clock .maxBurst

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteTimedSupply
section


/-! # Chronological branch supplies for a trusted-clock native site

For a fixed budget the native remaining marks can be recorded in a finite control.
This description is used for the RAM transcript alone. The physical program has
a fixed control and represents those marks on its initialized clock tape.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedSupply

open VPVNP VPVNP.RAMTape VPVNP.BurstRAM TeamPrivateTape TeamPrivateFragment
open TeamPrivateValue TeamPrivateTimeout TeamPrivateCall TeamSiteChoices

variable {Q Γ : Type} {m g w : ℕ}

/-- Store the decremented finite counter in the successor control while keeping
every write and tape motion of the native command. -/
def step {N : ℕ} (left : Fin (N+1)) (c : TapeCommand Q Γ m) : TapeCommand (Fin (N+1) × Q) Γ m :=
  ⟨(⟨left.val-1,(Nat.sub_le ..).trans_lt left.isLt⟩,c.next),c.write,c.direction⟩

/-- The auxiliary finite-control table inspects the original halt before it tests
for an exhausted clock. -/
def table (N : ℕ) (P : TapeTable Q Γ m) : TapeTable (Fin (N+1) × Q) Γ m := fun st heads =>
  match P st.2 heads with
  | .halt a s => .halt a s
  | .one c => if st.1.val = 0 then .halt false false else .one (step st.1 c)
  | .two l r => if st.1.val = 0 then .halt false false else .two (step st.1 l) (step st.1 r)

/-- Reindex a natural counter bounded by the initial budget. -/
abbrev count {N : ℕ} (n : ℕ) (h : n ≤ N) : Fin (N+1) := ⟨n,Nat.lt_succ_of_le h⟩

private theorem step_apply {N : ℕ} (left : Fin (N+1)) (c : TapeCommand Q Γ m) (blank : Γ)
    (ts : Fin m → SymbolTape Γ) : (step left c).apply blank ts = c.apply blank ts := rfl

private theorem stop_at (N : ℕ) (P : TapeTable Q Γ m) (blank : Γ) (n : ℕ) (h : n ≤ N)
    (q : Q) (ts : Fin m → SymbolTape Γ) : TapeStops (table N P) blank (n+1) (count n h,q) ts := by
  induction n generalizing q ts with
  | zero => cases e : P q (fun i => (ts i).head) <;> simp [TapeStops,table,e]
  | succ n ih =>
    rw [TapeStops]
    cases e : P q (fun i => (ts i).head) with
    | halt a s => simp [table,e]
    | one c =>
      simp only [table,e,count, Nat.succ_ne_zero,↓reduceIte,step_apply]
      exact ih (by omega) c.next (c.apply blank ts)
    | two l r =>
      simp only [table,e,count, Nat.succ_ne_zero,↓reduceIte,step_apply]
      exact ⟨ih (by omega) l.next (l.apply blank ts),ih (by omega) r.next (r.apply blank ts)⟩

/-- The auxiliary table and the physical timed table return exactly the same
three-valued result on every bit spelling, also at malformed bursts and timeout. -/
theorem symbol_eval (N : ℕ) (P : TapeTable Q Γ m) (blank mark : Γ) (hm : blank ≠ mark)
    (n : ℕ) (h : n ≤ N) (q : Q) (left : List Γ) (ts : Fin m → SymbolTape Γ) (bits : List Bool) :
    symbolEval (table N P) blank (n+1) (count n h,q) ts bits =
      symbolEval (TeamPrivateTimeout.table blank mark P) blank (n+1) q
        (timedTapes blank mark left n ts) bits := by
  have heads (u : ℕ) (left' : List Γ) (zs : Fin m → SymbolTape Γ) :
      (fun i : Fin m => (timedTapes blank mark left' u zs i.succ).head) = fun i => (zs i).head :=
    funext fun i => by simp [timedTapes]
  induction n generalizing q left ts bits with
  | zero =>
    cases e : P q (fun i => (ts i).head) <;>
      simp only [symbolEval,table,TeamPrivateTimeout.table,e,↓reduceIte,
        timedTapes,Fin.cons_zero,Fin.cons_succ,meter,hm]
  | succ n ih =>
    have head : (timedTapes blank mark left (n+1) ts 0).head = mark := by simp [timedTapes,meter]
    rw [symbolEval.eq_2,symbolEval.eq_2]
    simp only [table,TeamPrivateTimeout.table,heads,head,↓reduceIte]
    cases e : P q (fun i => (ts i).head) with
    | halt a s => rfl
    | one c =>
      simp only [count,Nat.succ_ne_zero,↓reduceIte,step_apply,TeamPrivateTimeout.command_apply]
      exact ih (by omega) c.next (blank::left) (c.apply blank ts) bits
    | two l r =>
      cases bits with
      | nil => simp [count]
      | cons b tail =>
        cases b <;> simp only [count,Nat.succ_ne_zero,↓reduceIte,step_apply,
          Bool.false_eq_true,TeamPrivateTimeout.command_apply]
        · exact ih (by omega) l.next (blank::left) (l.apply blank ts) tail
        · exact ih (by omega) r.next (blank::left) (r.apply blank ts) tail

/-- Finite-control description used to obtain chronological event lists at a fixed
length. Its code is independent of the choices and RAM contents. -/
def shadow (N : ℕ) (M : TeamSite.Macro Q Γ m g) : TeamSite.Macro (Fin (N+1) × Q) Γ m g where
  alphabet := M.alphabet
  digit := M.digit
  inputTape := M.inputTape
  table := table N M.table
  start := (count N le_rfl,M.start)

/-- Every possible private input and branch obeys the charged clock of the
auxiliary native description, including all malformed strings. -/
theorem shadow_bounded (N : ℕ) (M : TeamSite.Macro Q Γ m g) (vs : List (Word w)) :
    (shadow N M).bounded (N+1) vs :=
  stop_at N M.table M.alphabet.blank N le_rfl M.start _

/-- Replace the finite-control branch evaluator by the genuine independently
initialized timed macro on exactly the same consecutive words and choice bits. -/
theorem shadow_eval (N : ℕ) (M : TeamSite.Macro Q Γ m g) (mark : Γ)
    (hm : M.alphabet.blank ≠ mark) (vs : List (Word w)) (bits : List Bool) :
    (shadow N M).eval (N+1) vs bits = M.timedEval mark N vs bits := by
  let ts := input M.alphabet.blank M.digit M.inputTape (inputBits vs)
  have raw := symbolEval_tracks M.alphabet (table N M.table) (N+1) (count N le_rfl,M.start) ts bits
  have timed := symbolEval_tracks M.alphabet (TeamPrivateTimeout.table M.alphabet.blank mark M.table)
    (N+1) M.start (M.timedSymbols mark N vs) bits
  have eq := raw.trans ((symbol_eval N M.table M.alphabet.blank mark hm N le_rfl M.start [] ts bits).trans timed.symm)
  simpa only [Macro.eval,Macro.timedEval,Macro.timedInitial,Macro.timedTable,Macro.initial,
    shadow,ts,Option.map_map,Function.comp_def] using congrArg (Option.map sign) eq

/-- The RAM instruction semantics agree at every control state and every path
spelling. This transfers native supply witnesses without changing the events. -/
theorem macros_eq {a : ℕ} (lib : Fin a → TeamSite.Macro Q Γ m g) (mark : Fin a → Γ)
    (hm : ∀ j, (lib j).alphabet.blank ≠ mark j) (N : ℕ) :
    TeamSiteEvents.macros (w:=w) (fun j => shadow N (lib j)) (N+1) =
      fun j => (lib j).timedEval (mark j) N := by
  funext j vs bs
  exact shadow_eval N (lib j) (mark j) (hm j) vs bs

/-- Every infinite supply produces a genuine bounded chronological history for
the actual timed RAM. It returns its exact finite choice prefix and final guard
witness, including the reason for a failed range check. -/
theorem exists_history {p r k a : ℕ} (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → TeamSite.Macro Q Γ m g) (mark : Fin a → Γ)
    (hm : ∀ j, (lib j).alphabet.blank ≠ mark j) (N : ℕ)
    (s : TeamOpcode.State w p r) (c : Window w) (u : Supply) (safe : c.Safe) :
    ∃ es z fin v, Chunk (P.fetch pub (fun j => (lib j).timedEval (mark j) N)) s c es z fin ∧
      TeamSiteEvents.Prefix u (chunkBits es) ∧
      SupplyRun.Run P pub (fun j => shadow N (lib j)) (N+1) z fin
        (drop u (chunkBits es).length) [] z fin v := by
  obtain ⟨es,z,fin,v,h⟩ := SupplyRun.exists_run P pub (fun j => shadow N (lib j)) (N+1)
    s c u safe (fun j vs _ => shadow_bounded N (lib j) vs)
  exact ⟨es,z,fin,v,macros_eq lib mark hm N ▸ h.chunk,h.prefix,h.stopped⟩

end TeamSite.TimedSupply

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteTimedBurst
section


/-! # Reading the real burst argument before a trusted native private call -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP RAMTape BurstRAM TeamPrivateFragment
open RAMSerialization (WordRecord)


variable {Q Γ : Type} {p reg k routines m g w H : ℕ}
variable (P : TeamOpcode.Program p reg k routines) (lib : Fin routines → Macro Q Γ m g)
variable (mark : Fin routines → Γ)
local notation "SitePort" => TeamSite.Port reg k ((m+1)*g)
local notation "FullPort" => TeamClocked.Port (Layout.Port reg k ((m+1)*g))

/-- The guarded word-gather fragment on the regular work bank, cut exactly at
the private machine entry and reusable by both the integer and field processors. -/
theorem regular_burst_gather (sg : Option Bool) (j : Fin routines) (addr len : Fin reg) (pc : Fin p)
    {hw : 2 ≤ w+1} {rs : List (WordRecord (w+1))} {base : Stacks SitePort}
    (h : Work.Ready hw H rs base)
    (start length tick cap : Word w)
    (address : base (isa (.reg addr)) = wordBits start)
    (count : base (isa (.reg len)) = wordBits length)
    (stamp : base (.clock .stamp) = wordBits tick)
    (maxBurst : base (.clock .maxBurst) = wordBits cap)
    (legal : length.val ≤ cap.val ∧ start.val+length.val ≤ 2^w)
    (free : rs.length+2*length.val ≤ 4*H) (vs : List (Word w)) (hv : vs.length = length.val)
    (suffix : List Bool) :
    ∃ t out, t ≤ 1+TeamBurstCallback.entryCost w length.val+TeamBurstProbe.loopTime w length.val 0 ∧
      StackRuns (replay (regular P lib mark)) t
        (.clock sg (.exit (.callback (.call j addr len pc))),TeamBurstProbe.choices vs++suffix)
        base (.privateCall sg j pc (.load .start),suffix) out ∧
      Work.Bank hw H (rs++TeamBurstProbe.records start tick vs) (TeamPrivateCall.inputBits vs) out ∧
      out ∘ Port.clock = base ∘ Port.clock := by
  let s := base
  let label := Loop.Label.burst (P := P) (Q := Q) (m := m+1) (g := g) sg j addr len pc
  let resume := Loop.Label.privateCall (P := P) (Q := Q) (m := m+1) (g := g) sg j pc (.load .start)
  have ready := h.burstReady addr len address count stamp maxBurst
  obtain ⟨t,u,ht,run,step,raw,marks,width,saved,regs,st,cap',guard,high⟩ :=
    TeamBurstCallback.replay_callback (regular P lib mark) Loop.burstPort Loop.burstPort_injective label resume
      (fun _ => rfl) s ready legal free vs hv suffix
  rw [installStacks_eq Loop.burstPort_injective s (s ∘ Loop.burstPort) (fun _ => rfl), Work.installBurst] at run
  refine ⟨t+1,Work.withBurst s u,by omega,.cons (.goto rfl) run,?_,Work.burstClock s u regs st cap'⟩
  refine ⟨?_,step.scratch,step.lifted,step.buffer,step.fields,?_,
    raw.trans (TeamBurstProbe.bytes_eq_inputBits _),h.temp,h.tracks⟩
  · intro i
    cases i with
    | address => rw [show Work.withBurst s u (probe (.operand .address)) = _ from step.address,length_wordBits]
    | tick => rw [show Work.withBurst s u (probe (.operand .tick)) = _ from step.time,length_wordBits]
    | before => rw [show Work.withBurst s u (probe (.operand .before)) = [] from step.before]; simp
    | after => rw [show Work.withBurst s u (probe (.operand .after)) = [] from step.after]; simp
  · intro aux
    cases aux with
    | reverse => change (u (.step .privateReverse)).length ≤ w; rw [show u (.step .privateReverse) = [] from step.bytes]; simp
    | marks => change (u (.step .marks)).length ≤ w; simp [marks]
    | width => change (u (.step .width)).length ≤ w; simp [width]
    | saved => change (u (.step .saved)).length ≤ w; simp [saved]
    | high => change (u .high).length ≤ w; simp [high]
    | guard i =>
      change (u (.guard i)).length ≤ w
      rw [guard]
      cases i with
      | length => change (base (isa (.reg len))).length ≤ w; simp [count]
      | address => exact h.aux (.guard .address)
      | cap => exact h.aux (.guard .cap)
      | _ => exact Nat.zero_le _

/-- The true timed site gathers every old-word bit in order and reaches its genuine
private entry. The checked record suffix, registers, and stacks outside the site
work bank are all determined at this point. -/
theorem burst_gather (last : Bool) (sg : Option Bool) (j : Fin routines) (addr len : Fin reg) (pc : Fin p)
    {hw : 2 ≤ w+1} {rs : List (WordRecord (w+1))} {base : Stacks FullPort}
    (h : Work.Ready hw H rs (base ∘ TeamClocked.Port.user ∘ Layout.site))
    (start length tick cap : Word w)
    (address : base (.user (Layout.site (isa (.reg addr)))) = wordBits start)
    (count : base (.user (Layout.site (isa (.reg len)))) = wordBits length)
    (stamp : base (.user (Layout.site (.clock .stamp))) = wordBits tick)
    (maxBurst : base (.user (Layout.site (.clock .maxBurst))) = wordBits cap)
    (legal : length.val ≤ cap.val ∧ start.val+length.val ≤ 2^w)
    (free : rs.length+2*length.val ≤ 4*H) (vs : List (Word w)) (hv : vs.length = length.val)
    (suffix : List Bool) :
    ∃ t out, t ≤ 1+TeamBurstCallback.entryCost w length.val+TeamBurstProbe.loopTime w length.val 0 ∧
      StackRuns (replay (code P lib mark)) t
        (.site (.block (.loop last (.clock sg (.exit (.callback (.call j addr len pc)))))),TeamBurstProbe.choices vs++suffix)
        base (.site (.block (.loop last (.privateCall sg j pc (.load .start)))),suffix) out ∧
      Work.Bank hw H (rs++TeamBurstProbe.records start tick vs) (TeamPrivateCall.inputBits vs)
        (out ∘ TeamClocked.Port.user ∘ Layout.site) ∧
      out ∘ TeamClocked.Port.user ∘ Layout.site ∘ Port.clock = base ∘ TeamClocked.Port.user ∘ Layout.site ∘ Port.clock ∧
      ∀ x, (∀ a : SitePort, TeamClocked.Port.user (Layout.site a) ≠ x) → out x = base x := by
  obtain ⟨t,out,cost,run,bank,clock⟩ := regular_burst_gather P lib mark sg j addr len pc h
    start length tick cap address count stamp maxBurst legal free vs hv suffix
  let bank' := installStacks loopPort base out
  have image : bank' ∘ TeamClocked.Port.user ∘ Layout.site = out := funext (installStacks_at loopPort_injective base out)
  refine ⟨t,bank',cost,regular_lift P lib mark last base run,image ▸ bank,?_,fun x hx => installStacks_outside _ _ hx⟩
  change (bank' ∘ TeamClocked.Port.user ∘ Layout.site) ∘ Port.clock = _
  rw [image]
  exact clock

/-- A failed range guard halts at the real timed site's rejecting label without consuming choices. -/
theorem burst_reject (last : Bool) (sg : Option Bool) (j : Fin routines) (addr len : Fin reg) (pc : Fin p)
    {hw : 2 ≤ w+1} {rs : List (WordRecord (w+1))} {base : Stacks FullPort}
    (h : Work.Ready hw H rs (base ∘ TeamClocked.Port.user ∘ Layout.site))
    (start length tick cap : Word w)
    (address : base (.user (Layout.site (isa (.reg addr)))) = wordBits start)
    (count : base (.user (Layout.site (isa (.reg len)))) = wordBits length)
    (stamp : base (.user (Layout.site (.clock .stamp))) = wordBits tick)
    (maxBurst : base (.user (Layout.site (.clock .maxBurst))) = wordBits cap)
    (bad : ¬ (length.val ≤ cap.val ∧ start.val+length.val ≤ 2^w)) (suffix : List Bool) :
    ∃ t ≤ 1+TeamBurstCallback.rejectCost w, ∃ out,
      let q : Label P Q m g := .site (.block (.loop last (.burst sg j addr len pc (.entry TeamBurstEntry.rejection))))
      StackRuns (replay (code P lib mark)) t
        (.site (.block (.loop last (.clock sg (.exit (.callback (.call j addr len pc)))))),suffix)
        base (q,suffix) out ∧ code P lib mark q = .halt false := by
  let s := base ∘ loopPort
  let label := Loop.Label.burst (P := P) (Q := Q) (m := m+1) (g := g) sg j addr len pc
  let resume := Loop.Label.privateCall (P := P) (Q := Q) (m := m+1) (g := g) sg j pc (.load .start)
  obtain ⟨t,ht,b,run,halt⟩ := TeamBurstCallback.start_invalid_label (regular P lib mark) Loop.burstPort
    Loop.burstPort_injective label resume (fun _ => rfl) s (h.burstReady addr len address count stamp maxBurst) bad
  rw [installStacks_eq Loop.burstPort_injective s ((base ∘ TeamClocked.Port.user ∘ Layout.site) ∘ Loop.burstPort) (fun _ => rfl)] at run
  have lift := regular_lift P lib mark last base (replay_segment run suffix)
  refine ⟨t+1,by omega,_,.cons (.goto rfl) lift,?_⟩
  change ((((regular P lib mark (label (.entry TeamBurstEntry.rejection))).rename Endpoint.Port.site
    (Endpoint.Label.loop last)).rename Processor.endpoint Processor.Label.block).rename TeamClocked.Port.user Label.site) =
    .halt false
  rw [halt]; rfl

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteTimedFrame
section


/-! # Framing the repeated timed callback in the physical site bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP RAMTape TeamPrivateFragment
variable {r k m g : ℕ}
abbrev Full := Stacks (TeamClocked.Port (Layout.Port r k ((m+1)*g)))

/-- Every stack outside the RAM work ports agrees after a complete callback. -/
def Framed (a b : Full (r:=r) (k:=k) (m:=m) (g:=g)) : Prop :=
  ∀ p, (∀ j, loopPort (m:=m) (g:=g) j ≠ p) → b p = a p

theorem Framed.refl (b : Full (r:=r) (k:=k) (m:=m) (g:=g)) : Framed b b := fun _ _ => rfl

theorem Framed.trans {x y z : Full (r:=r) (k:=k) (m:=m) (g:=g)} (h : Framed x y) (j : Framed y z) :
    Framed x z := fun p outside => (j p outside).trans (h p outside)

theorem Framed.meter {x y : Full (r:=r) (k:=k) (m:=m) (g:=g)} {N : ℕ} (h : Framed x y)
    (meter : MeterReady x N) : MeterReady y N :=
  ⟨(h _ (by simp [loopPort])).trans meter.1, (h _ (by simp [loopPort])).trans meter.2.1,
    (h _ (by simp [loopPort])).trans meter.2.2.1, (h _ (by simp [loopPort])).trans meter.2.2.2⟩

/-- Every deterministic phase that touches only RAM ports preserves the same frame. -/
theorem framed_install (b : Full (r:=r) (k:=k) (m:=m) (g:=g)) (s : Stacks (Port r k ((m+1)*g))) :
    Framed b (installStacks loopPort b s) := fun _ absent => installStacks_outside b s absent

/-- Read back the exact RAM work bank at the end of an ordinary installed phase. -/
theorem loop_install (b : Full (r:=r) (k:=k) (m:=m) (g:=g)) (s : Stacks (Port r k ((m+1)*g))) :
    installStacks loopPort b s ∘ loopPort = s := funext (installStacks_at loopPort_injective b s)

/-- The timed native cleanup erases the private burst and all tracks of the RAM work
bank, retaining its previously constructed records and all remaining registers. -/
theorem returned_loop (b : Full (r:=r) (k:=k) (m:=m) (g:=g)) (N : ℕ) :
    installStacks (TeamPrivateMeterCall.wired r k m g) b (TeamPrivateMeterCall.finished N) ∘ loopPort =
      Work.clearPrivate (b ∘ loopPort) := by
  rw [← Work.installPrivate (m:=m+1) (g:=g)]
  funext p
  by_cases present : ∃ j : TeamPrivateInput.NativePort (m+1) g, privateTape j = p
  · obtain ⟨j,rfl⟩ := present
    exact (installStacks_at (TeamPrivateMeterCall.wired_injective r k m g) b
      (TeamPrivateMeterCall.finished N) (.native j)).trans
      (installStacks_at privateTape_injective (b ∘ loopPort) (fun _ => []) j).symm
  · have absent : ∀ j, TeamPrivateMeterCall.wired r k m g j ≠ loopPort p := by
      rintro (_ | _ | _ | _ | j) eq <;> first | cases eq |
        exact present ⟨j,loopPort_injective eq⟩
    exact (installStacks_outside _ _ absent).trans (installStacks_outside (b ∘ loopPort) (fun _ => []) (not_exists.mp present)).symm

/-- The physically restored unary template and empty reset scratch make the completed
native call preserve the entire external caller frame. -/
theorem returned_frame {b : Full (r:=r) (k:=k) (m:=m) (g:=g)} {N : ℕ} (h : MeterReady b N) :
    Framed b (installStacks (TeamPrivateMeterCall.wired r k m g) b (TeamPrivateMeterCall.finished N)) := by
  intro p outside
  by_cases seen : ∃ j, TeamPrivateMeterCall.wired r k m g j = p
  · obtain ⟨j,rfl⟩ := seen
    rw [installStacks_at (TeamPrivateMeterCall.wired_injective r k m g)]
    cases j with
    | template => exact h.1.symm
    | copyScratch => exact h.2.1.symm
    | meterRaw => exact h.2.2.1.symm
    | meterScratch => exact h.2.2.2.symm
    | native j => exact (outside (privateTape j) rfl).elim
  · exact installStacks_outside _ _ (not_exists.mp seen)

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteTimedOrdinary
section


/-! # Ordinary RAM callbacks in the clocked team interpreter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP BurstRAM RAMTape TeamPrivateFragment TeamSite.Work
open RAMSerialization (WordRecord)
open TeamEventRecords (physicalSlots)


variable {w H p r k a m g : ℕ} {hw : 2 ≤ w+1} {Q Γ : Type}

/-- Every signed continuation, binary guess and ordinary memory action executes
entirely on the regular loop portion and produces its prescribed record suffix.
This uses no bound on any private tape program. -/
theorem ordinary_callback (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (mark : Fin a → Γ) (M : TeamOpcode.Macros w a) (fuel : ℕ)
    (sg : Option Bool) (out : TeamOpcode.Exit p r a) (bank : PrivateRAM.LogConfig w p r)
    (e : TeamRAM.Event w) (next : TeamOpcode.State w p r) (win : Window w) (tick : Word w)
    (pub : Fin k → Word w) {rs : List (WordRecord (w+1))} {s : Stacks (Port r k ((m+1)*g))}
    (work : Ready hw H rs s) (clock : s ∘ Port.clock = win.callbackBank pub bank.reg tick)
    (ordinary : ∀ j addr len pc, out ≠ .call j addr len pc)
    (action : (out.action M bank).action = some e.action)
    (advance : (out.action M bank).advance e.choices e.old = some (next,e.sign))
    (free : rs.length+2*e.old.length ≤ 4*H) (suffix : List Bool) :
    ∃ t b, t ≤ eventBudget w m g fuel e.action.extra ∧
      StackRuns (replay (regular P lib mark)) t
        (.clock sg (.exit (.callback out)),eventBits e ++ suffix) s
        (Loop.resume (Loop.times sg (signBit e.sign)) next.pc,suffix) b ∧
      Ready hw H (rs++physicalSlots tick.val e) b ∧ b ∘ Port.clock = win.callbackBank pub next.reg tick := by
  simp only [eventBits,List.append_assoc]
  rcases e with ⟨ac,vs,bits,weight⟩
  have simpleTime : 1 ≤ eventBudget w m g fuel 0 := le_trans (by omega) (ordinary_budget w m g fuel)
  cases out with
  | sign negative pc =>
    change some (.ordinary none) = some ac at action
    cases action
    cases bits <;> cases vs <;> try contradiction
    change some (⟨pc,bank.reg⟩, if negative then .minus else .plus) = some (next,weight) at advance
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj advance)
    simp only [slots_empty,List.append_nil,encode_negative]
    exact ⟨1,s,simpleTime,.cons (.goto rfl) (.nil ..),work,clock⟩
  | native cb =>
    cases cb with
    | accept | reject | returnState => contradiction
    | next pc =>
      change some (.ordinary none) = some ac at action
      cases action
      cases bits <;> cases vs <;> try contradiction
      change some (⟨pc,bank.reg⟩,.plus) = some (next,weight) at advance
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj advance)
      simp only [slots_empty,List.append_nil,times_plus]
      exact ⟨1,s,simpleTime,.cons (.goto rfl) (.nil ..),work,clock⟩
    | choose yes no =>
      change some (.ordinary none) = some ac at action
      cases action
      rcases bits with _ | ⟨b,_ | ⟨_,tail⟩⟩ <;> cases vs <;> try contradiction
      change some (⟨if b then yes else no,bank.reg⟩,.plus) = some (next,weight) at advance
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj advance)
      simp only [slots_empty,List.append_nil,times_plus]
      exact ⟨1,s,simpleTime,by cases b <;> exact .cons (.goto rfl) (.nil ..),work,clock⟩
    | read dst addr pc =>
      change some (.ordinary (some ((bank.reg addr).val,none))) = some ac at action
      cases action
      cases bits <;> rcases vs with _ | ⟨v,_ | ⟨_,tail⟩⟩ <;> try contradiction
      change some (⟨pc, Function.update bank.reg dst v⟩,.plus) = some (next,weight) at advance
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj advance)
      obtain ⟨t,b,ht,run,ready,bank'⟩ := regular_memory P lib mark sg pc (.load dst addr) v suffix work pub
        ⟨pc,bank.reg⟩ (TeamTapeHandoff.chargeRegisters win.block win.global win.elapsed 0) tick win.cap clock
        (by simpa using free)
      rw [show TeamMemoryCallback.pair (.load dst addr) bank.reg tick v = _ from
        TeamEventRecords.ordinary_slots (.load dst addr) bank.reg tick v [] .plus] at ready
      simp only [times_plus]
      exact ⟨t,b,ht.trans (ordinary_budget ..),by simpa [TeamBurstProbe.choices,memoryExit] using run,ready,bank'⟩
    | write addr src pc =>
      change some (.ordinary (some ((bank.reg addr).val,some (bank.reg src)))) = some ac at action
      cases action
      cases bits <;> rcases vs with _ | ⟨v,_ | ⟨_,tail⟩⟩ <;> try contradiction
      change some (⟨pc,bank.reg⟩,.plus) = some (next,weight) at advance
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj advance)
      obtain ⟨t,b,ht,run,ready,bank'⟩ := regular_memory P lib mark sg pc (.store addr src) v suffix work pub
        ⟨pc,bank.reg⟩ (TeamTapeHandoff.chargeRegisters win.block win.global win.elapsed 0) tick win.cap clock
        (by simpa using free)
      rw [show TeamMemoryCallback.pair (.store addr src) bank.reg tick v = _ from
        TeamEventRecords.ordinary_slots (.store addr src) bank.reg tick v [] .plus] at ready
      simp only [times_plus]
      exact ⟨t,b,ht.trans (ordinary_budget ..),by simpa [TeamBurstProbe.choices,memoryExit] using run,ready,bank'⟩
  | call j addr len pc => exact (ordinary j addr len pc rfl).elim

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedTerminalMoveFrame
section


/-!
# Computing the first aligned final site move

Each candidate multiplies the source coordinates on the right by a fixed
product deck element. Comparing with the destination uses one gate row per
candidate. The old charge bit and the identity test yield the new charge.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Terminal

open Cover Cover.AddressCircuit Epoch Crossing Shortening StackFrame RationalHitting
open ParseBatchVerifier
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open scoped Classical

/-- Old charge and the two product deck words. True selects the source end. -/
abbrev CableIn (q l : ℕ) := Unit ⊕ (Bool × ProductSlots q l)

/-- The physical inputs to the move-name circuit. -/
def cableInput {q l : ℕ} (charge : Bool) (src dst : Fin q → Deck l) : CableIn q l → Bool :=
  Sum.elim (fun _ => charge) (fun j => productWires l (if j.1 then src else dst) j.2)

private def bitEqual {X : Type*} (a b : X) : Expr X :=
  .or (.and (.input a) (.input b)) (.and (.not (.input a)) (.not (.input b)))

private theorem bitEqual_eval {X : Type*} (a b : X) (x : X → Bool) :
    (bitEqual a b).eval x = true ↔ x a = x b := by
  cases ha : x a <;> cases hb : x b <;> simp [bitEqual,Expr.eval,ha,hb]

/-- One shared equality bit comparing all product-coordinate wires. -/
private noncomputable def equalWords (q l : ℕ) : Frame (ProductSlots q l ⊕ ProductSlots q l) Unit :=
  (Frame.initial id).step fun _ => every fun i : Fin (Fintype.card (ProductSlots q l)) =>
    let t := (Fintype.equivFin (ProductSlots q l)).symm i
    bitEqual (.inl t) (.inr t)

private theorem equalWords_size (q l : ℕ) :
    (equalWords q l).size ≤ 900*q*(l+1)+1 := by
  have h := Frame.step_size_le (Frame.initial (id : ProductSlots q l ⊕ ProductSlots q l → _))
    (fun _ : Unit => every fun i : Fin (Fintype.card (ProductSlots q l)) =>
      let t := (Fintype.equivFin (ProductSlots q l)).symm i
      bitEqual (.inl t) (.inr t)) (10*Fintype.card (ProductSlots q l)+1)
    (fun _ => every_size _ 9 (fun _ => le_rfl))
  simpa [equalWords,ProductSlots,Slots,Cover.AddressCircuit.width,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h

private theorem equalWords_eval (q l : ℕ) (x y : Fin q → Deck l) :
    (equalWords q l).eval (Sum.elim (productWires l x) (productWires l y)) () = true ↔ x=y := by
  let z := Sum.elim (productWires l x) (productWires l y)
  have hi : (Frame.initial id).eval z = z := funext (Frame.initial_eval id z)
  change (equalWords q l).eval z () = true ↔ _
  simp only [equalWords,Frame.step_eval,hi,every_eval,bitEqual_eval,z,Sum.elim_inl,Sum.elim_inr]
  constructor
  · intro h
    funext i
    apply deckWires_injective l
    funext j
    simpa only [Equiv.symm_apply_apply,productWires] using h (Fintype.equivFin _ (i,j))
  · rintro rfl; exact fun _ => rfl

/-- Test a single right multiplication against the other end. The cost is
uniform over all fixed displacements in the current quotient. -/
theorem aligned_frames (q : ℕ) : ∃ C k : ℕ, ∀ l (step : Fin q → Deck l),
    ∃ f : Frame (CableIn q l) Unit, f.size ≤ C*(l+1)^k ∧ ∀ charge src dst,
      f.eval (cableInput charge src dst) () = true ↔ dst = src*step := by
  obtain ⟨M,m,hM⟩ := deckMul_frames
  let B : TimeBound := 2 + .const q * (.const 180 * TimeBound.variable + .const M*TimeBound.variable^m) +
    .const (900*q)*TimeBound.variable
  obtain ⟨C,k,_,_,hc⟩ := B.growth
  refine ⟨C,k,?_⟩
  intro l step
  obtain ⟨mul,hs,hmul⟩ := hM l
  let src (i : Fin q) := (Frame.initial (id : CableIn q l → _)).step
    (Sum.elim (fun j : Slots (width l) => Expr.input (.inr (true,i,j)))
      (fun j => Expr.const (deckWires l (step i) j)))
  let lane (i : Fin q) := mul.subst (src i)
  obtain ⟨bank,hbank,he⟩ := exists_parallelFrames (out := fun _ : Fin q => Slots (width l)) lane
  let pair := parallelFrame (bank.select (fun j : ProductSlots q l => ⟨j.1,j.2⟩))
    (Frame.initial fun j : ProductSlots q l => (.inr (false,j) : CableIn q l))
  refine ⟨(equalWords q l).subst pair,?_,?_⟩
  · have hsrc (i : Fin q) : (src i).size ≤ 180*(l+1) := by
      have h := Frame.step_size_le (Frame.initial (id : CableIn q l → _))
        (Sum.elim (fun j : Slots (width l) => Expr.input (.inr (true,i,j)))
          (fun j => Expr.const (deckWires l (step i) j))) 1 (by rintro (j|j) <;> rfl)
      apply h.trans
      simp [Slots,Cover.AddressCircuit.width]
      ring_nf
      rfl
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      show (lane i).size ≤ 180*(l+1)+M*(l+1)^m by rw [show lane i = _ from rfl,Frame.subst_size]; exact Nat.add_le_add (hsrc i) hs)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hsum
    have hout := equalWords_size q l
    simp only [Frame.subst_size,pair,parallelFrame_size,Frame.select_size,Frame.initial_size,add_zero]
    apply le_trans (b := B.eval (l+1)) _ (hc (l+1) (by omega))
    simp only [B,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_const,TimeBound.eval_numeral,
      TimeBound.eval_pow,TimeBound.eval_variable]
    omega
  · intro ch x y
    let z := cableInput ch x y
    have hr (i : Fin q) : (src i).eval z = Sum.elim (deckWires l (x i)) (deckWires l (step i)) := by
      funext j
      cases j <;> simp [src,z,cableInput,Expr.eval,productWires]
    have hp : pair.eval z = Sum.elim (productWires l (x*step)) (productWires l y) := by
      funext j
      cases j with
      | inl j =>
        simp only [pair,parallelFrame_eval_inl,Frame.select_eval,he,lane,Frame.subst_eval,hr,hmul,Sum.elim_inl]
        rfl
      | inr j => simp [pair,z,cableInput,Frame.initial_eval]
    change ((equalWords q l).subst pair).eval z () = true ↔ _
    rw [Frame.subst_eval,hp,equalWords_eval,eq_comm]

variable {I : Type} [Fintype I] {q : ℕ} (enum : Fin q ≃ I) (L : ℝ)

/-- Exact charge and first-move semantics at canonical deck addresses. -/
structure MoveSemantics (d : ℕ) (f : Frame (CableIn q (d+1)) (Unit ⊕ ↥(allowedMoves I L))) : Prop where
  /-- The old charge survives precisely when the addresses differ. -/
  charge : ∀ b (x y : I → Deck (d+1)),
    f.eval (cableInput b (x ∘ enum) (y ∘ enum)) (.inl ()) = (b && decide (x ≠ y))
  /-- The move index is one-hot at the first alignment. -/
  first : ∀ b (x y : I → Deck (d+1)) t, f.eval (cableInput b (x ∘ enum) (y ∘ enum)) (.inr t) = true ↔
    y = x * reduceMove d t.val ∧ ∀ j ∈ SiteRoutes.alignedIndices L d x y, Fintype.equivFin _ t ≤ j

set_option maxHeartbeats 1000000 in
/-- Scan the fixed move list once, including the identity used by the charge mask. -/
theorem move_frames : ∃ C k : ℕ, ∀ d, ∃ f, MoveSemantics enum L d f ∧ f.size ≤ C*(d+2)^k := by
  obtain ⟨M,m,hM⟩ := aligned_frames q
  let Move := ↥(allowedMoves I L)
  let n := Fintype.card Move
  let B : TimeBound := 1 + .const (n+1)*(.const M*TimeBound.variable^m) + .const ((n+1)*(3*n+4))
  obtain ⟨C,k,_,_,hc⟩ := B.growth
  refine ⟨C,k,?_⟩
  intro d
  let disp : Option Move → I → gamma 1 := Option.elim' 1 Subtype.val
  choose test ht he using fun s => hM (d+1) (reduceMove d (disp s) ∘ enum)
  obtain ⟨bank,hbank,hb⟩ := exists_parallelFrames (out := fun _ : Option Move => Unit) test
  let finish : Unit ⊕ Move → Expr (CableIn q (d+1) ⊕ (Σ _ : Option Move, Unit)) := Sum.elim
    (fun _ => .and (.input (.inl (.inl ()))) (.not (.input (.inr ⟨none,()⟩))))
    (fun t => .and (.input (.inr ⟨some t,()⟩))
      (every fun j : Fin n => if j < Fintype.equivFin Move t
        then .not (.input (.inr ⟨some ((Fintype.equivFin Move).symm j),()⟩)) else .const true))
  let f := bank.withInput.step finish
  have hit (b) (x y : I → Deck (d+1)) (s : Option Move) :
      bank.withInput.eval (cableInput b (x ∘ enum) (y ∘ enum)) (.inr ⟨s,()⟩) = true ↔
        y = x * reduceMove d (disp s) := by
    rw [Frame.withInput_eval_inr,hb,he]
    constructor
    · intro h; funext i; simpa [Function.comp_def] using congrFun h (enum.symm i)
    · intro h; subst y; rfl
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · intro b x y
    apply Bool.eq_iff_iff.mpr
    simp only [f,Frame.step_eval,finish,Sum.elim_inl,Expr.eval,Bool.and_eq_true,Frame.withInput_eval_inl,
      Bool.not_eq_true',Bool.eq_false_iff,decide_eq_true_eq]
    change (b = true ∧ ¬ bank.withInput.eval (cableInput b (x ∘ enum) (y ∘ enum)) (.inr ⟨none,()⟩) = true) ↔ _
    rw [hit]
    have h : reduceMove d (disp none) = 1 := funext fun _ => rfl
    rw [h,mul_one]; exact and_congr_right fun _ => ne_comm
  · intro b x y t
    simp only [f,Frame.step_eval,finish,Sum.elim_inr,Expr.eval,Bool.and_eq_true,every_eval,hit]
    apply and_congr_right
    intro _
    constructor
    · intro h j hj
      apply le_of_not_gt
      intro hlt
      have hl : j < Fintype.equivFin Move t := hlt
      have hno := h j
      rw [ite_eq_left hl] at hno
      change (! bank.withInput.eval (cableInput b (x ∘ enum) (y ∘ enum))
        (.inr ⟨some ((Fintype.equivFin Move).symm j),()⟩)) = true at hno
      have hy := (hit b x y (some ((Fintype.equivFin Move).symm j))).mpr (Finset.mem_filter.mp hj).2
      rw [hy] at hno; contradiction
    · intro h j
      by_cases hj : j < Fintype.equivFin Move t
      · rw [ite_eq_left hj]
        change (! bank.withInput.eval (cableInput b (x ∘ enum) (y ∘ enum))
          (.inr ⟨some ((Fintype.equivFin Move).symm j),()⟩)) = true
        rw [Bool.not_eq_true',Bool.eq_false_iff]
        intro heq
        let t' : Move := (Fintype.equivFin Move).symm j
        have hs : y = x * reduceMove d t'.val := (hit b x y (some t')).mp heq
        have hm : j ∈ SiteRoutes.alignedIndices L d x y := Finset.mem_filter.mpr ⟨Finset.mem_univ j,hs⟩
        exact hj.not_ge (h j hm)
      · simp [hj,Expr.eval]
  · have hn : Fintype.card (Unit ⊕ Move) = n+1 := by simp [n,Nat.add_comm]
    have hbnd := Frame.step_size_le bank.withInput finish (3*n+4) (by
      rintro (u|t)
      · change 4 ≤ _; omega
      · change 1 + _ + 1 ≤ _
        have h := every_size (fun j : Fin n => if j < Fintype.equivFin Move t
          then Expr.not (Expr.input (Sum.inr (⟨some ((Fintype.equivFin Move).symm j),()⟩ : Σ _ : Option Move,Unit)))
          else (Expr.const true : Expr (CableIn q (d+1) ⊕ (Σ _ : Option Move,Unit)))) 2
          (fun j => by split <;> simp [Expr.size])
        omega)
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ht i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_option,nsmul_eq_mul] at hsum
    rw [Frame.withInput_size,hn] at hbnd
    have h := hc (d+2) (by omega)
    simp only [B,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_const,TimeBound.eval_numeral,
      TimeBound.eval_pow,TimeBound.eval_variable] at h
    change (bank.withInput.step finish).size ≤ _
    apply hbnd.trans
    have hs' : bank.size ≤ 1+(n+1)*(M*(d+2)^m) := hbank.trans (Nat.add_le_add_left hsum 1)
    omega

end PackedHistoryCircuit.Terminal

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteTimedInstalled
section


/-! # The timed processor on its real wired slot input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP BurstRAM RAMTape UniversalMachine Filter
open TeamContraction TeamContraction.ProcessorSlots TeamTapeHandoff

variable {pc reg k routines m g R r w a : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → Macro Q Γ m g) (mark : Fin routines → Γ)
local notation "physical" => machine P lib mark
local notation "body" => code P lib mark
local notation "input" => Layout.input (r := reg) (k := k) (d := (m+1)*g)

/-- The coefficient program compiled before the length and physical data are chosen
uses the true n^25 template and the remaining independently measured processor fuel. -/
theorem physical_value :
    ∀ᶠ n : ℕ in atTop, ∀ payload : List Bool, let raw := programPrefix physical ++ payload
      raw.length = n → signedCount raw.get =
        TeamStack.paths body (negative P) (n^36-TeamClocked.prepSteps 25 n)
          (.site Processor.start) (TrustedClock.installed input raw) :=
  TrustedClock.eventually_value input body (negative P) (.site Processor.start)

/-- The actual wire row, including the program's own description, supplies the complete
native prelude and reaches the first endpoint instruction with the same register, memory,
frame and sorting data as the ordinary site. Its private timer was constructed from
the length of this row, before any untrusted data or call was read. -/
theorem wired_start (S : SiteData R r reg k w a) (d link n e : ℕ)
    (fit : fitsWith physical reg k r w a R link n e) (hw : 0 < w) (hH : 2^e ≤ n)
    (u : Fin (R+1)) (j : Fin r) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (int : Wires.Edge r reg w e (w+1) → Bool) (ib hb sb : ℕ) :
    let G := wiringWith physical P S d link n e fit
    let F := G.processorFields u pin ext ib hb sb
    let data := F.row j
    let stride := entryStride physical (w+1) n (prefixCapacity r k reg w n+1+a) R link
    let base := j.val*stride
    let raw := List.ofFn (G.word pin ext int u j)
    let start := Label.site (P := P) (Q := Q) (m := m) (g := g) Processor.start
    2*(base+data.length) ≤ 2^(w+1) → 2*data.length ≤ 4*(2^e) →
    ∃ ticks bank, ticks ≤ Processor.preludeTime (entryBudget w n e data.length) reg k w (last j) ∧
      let physicalBank := installStacks TeamClocked.Port.user (TrustedClock.installed input raw) bank
      StackRuns (TrustedClock.code input body start) (TeamClocked.prepSteps 25 n+ticks)
        (.inl (TeamClocked.startup input 25).body.entry) (StackCompiler.labeledInput (.user input) raw)
        (.inr (.site (Processor.beginBlock (last j)))) physicalBank ∧
      MeterReady physicalBank (n^25) ∧ physicalBank ∘ TeamClocked.Port.user = bank ∧
      bank ∘ Processor.endpoint ∘ Endpoint.startup = TeamLocalClock.Startup.input
        (S.publicWords u) S.block S.limit S.burst (ingress (S.start P u) int j) ∧
      Work.Ready (by omega : 2 ≤ w+1) (2^e) (TeamTapeInputEmit.records (w+1) base data) (bank ∘ Layout.site) ∧
      Processor.RouteReady n (Wires.edgeEquiv int).2 (Wires.primary j) (Wires.secondary j) bank ∧
      bank .outgoing = egress int j ∧ bank .payload = [] ∧ bank .tmp = [] := by
  intro G F data stride base raw start room capacity
  obtain ⟨t,b,bound,pre,args,work,route,out,buffer,tmp⟩ :=
    sitePreludeWith physical P (fun j => extend (lib j) (mark j)) S d link n e fit hw hH u j pin ext int ib hb sb room capacity
  have earlier : ¬ TrustedClock.afterStartup P (Processor.beginBlock (Q := Q) (m := m+1) (g := g) (last j)) := by
    change ¬ False; exact not_false
  have inside := prelude_run P lib mark raw pre earlier
  let origin := TrustedClock.installed input raw
  have lift := inside.lift id Function.injective_id Sum.inr origin (target := TrustedClock.code input body start)
    (fun _ _ => rfl)
  have eqs (s : Stacks (TeamClocked.Port (Layout.Port reg k ((m+1)*g)))) : installStacks id origin s = s := by
    funext p; exact installStacks_at Function.injective_id origin s p
  simp only [eqs] at lift
  have run := (TrustedClock.prepare input body start raw).trans lift
  have len : raw.length = n := List.length_ofFn
  rw [len] at run
  have ready := (installed_ready (reg := reg) (k := k) (m := m) (g := g) raw).install b
  rw [len] at ready
  exact ⟨t,b,bound,run,ready,funext fun p => installStacks_at (fun _ _ => TeamClocked.Port.user.inj) origin b p,
    args,work,route,out,buffer,tmp⟩

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteTimedStop
section


/-! # Physical stopping cases for the trusted-clock team loop

An accepted or deferred instruction reaches its true endpoint without touching the
remaining supply. A rejected guard or bad range reaches a physical rejecting row
outside the sorter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP RAMTape BurstRAM TeamPrivateFragment TeamSiteEvents TeamSiteChoices SupplyRun
open RAMSerialization (WordRecord)

variable {Q Γ : Type} {w p r k a m g H : ℕ} {hw : 2 ≤ w+1}
variable (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (mark : Fin a → Γ)
local notation "FullBank" => Stacks (TeamClocked.Port (Layout.Port r k ((m+1)*g)))

/-- The physically reached label distinguishes a good live or halted close from
a rejected instruction, even when an earlier valid private return had weight zero. -/
def outcome (last : Bool) (sg : Option Bool) (pc : Fin p) (q : Label P Q m g) : Verdict → Prop
  | .accepted => q = loopLabel last (.close sg none)
  | .handoff => q = loopLabel last (.close sg (some pc))
  | .reject => (∃ z : Endpoint.Label P Q (m+1) g, q = .site (.block z)) ∧ code P lib mark q = .halt false

private theorem noncallback (pub : Fin k → Word w) (s : TeamOpcode.State w p r) (c : Window w)
    (last : Bool) (sg : Option Bool) (ex : TeamLocalClock.Loop.Exit p r a) (q : Loop.Label P Q (m+1) g)
    (guard : exit P pub s c = ex) (terminal : ∀ out, ex ≠ .callback out)
    (row : regular P lib mark (.clock sg (.exit ex)) = .goto q)
    (base : FullBank) (suffix : List Bool) (safe : c.Safe) (clock : base ∘ loopPort ∘ Port.clock = c.bank pub s) :
    ∃ t ≤ 1050*(w+1)^2+1, StackRuns (replay (code P lib mark)) t
      (loopLabel last (.clock sg (.enter s.pc)),suffix) base (loopLabel last q,suffix) base := by
  let b := base ∘ loopPort (m:=m) (g:=g)
  obtain ⟨t,ht,run⟩ := regular_clock P lib mark sg pub s c.block c.global c.elapsed c.cap safe b clock suffix
  change StackRuns (replay (regular P lib mark)) _ _ _ (.clock sg (.exit (exit P pub s c)),suffix)
    (installStacks Port.clock b (outputBank P pub s c)) at run
  rw [guard,noncallback_bank P pub s c (fun o => guard ▸ terminal o),
    installStacks_eq (fun _ _ he => Port.clock.inj he) b _ (congrFun clock)] at run
  have go : StackRuns (replay (regular P lib mark)) 1 (.clock sg (.exit ex),suffix) b (q,suffix) b :=
    replay_segment (.cons (.goto row) (.nil ..)) suffix
  have lift := regular_lift P lib mark last base (run.trans go)
  rw [installStacks_eq loopPort_injective base b (fun _ => rfl)] at lift
  exact ⟨t+1,by omega,lift⟩

private theorem bad_callback (last : Bool) (sg : Option Bool) (pc : Fin p) (bank : PrivateRAM.LogConfig w p r)
    (out : TeamOpcode.Exit p r a) (bad : Invalid bank out) (win : Window w) (tick : Word w)
    (pub : Fin k → Word w) (rs : List (WordRecord (w+1))) (base : FullBank)
    (ready : Work.Ready hw H rs (base ∘ loopPort)) (clock : base ∘ loopPort ∘ Port.clock = win.callbackBank pub bank.reg tick)
    (suffix : List Bool) :
    ∃ t q b, t ≤ 1+TeamBurstCallback.rejectCost w ∧ StackRuns (replay (code P lib mark)) t
      (loopLabel last (.clock sg (.exit (.callback out))),suffix) base (q,suffix) b ∧ outcome P lib mark last sg pc q .reject := by
  cases bad with
  | nativeReject | nativeReturn =>
    exact ⟨2,.site (.block .invalid),base,by unfold TeamBurstCallback.rejectCost; omega,
      .cons (.goto rfl) (.cons (.goto rfl) (.nil ..)),⟨.invalid,rfl⟩,rfl⟩
  | badAddress j addr len next overflow =>
    obtain ⟨t,ht,b,run,halt⟩ := burst_reject P lib mark last sg j addr len next ready
      (bank.reg addr) (bank.reg len) tick win.cap (congrFun clock (.isa (.reg addr)))
      (congrFun clock (.isa (.reg len))) (congrFun clock .stamp) (congrFun clock .maxBurst)
      (fun h => Nat.not_le_of_lt overflow h.2) suffix
    exact ⟨t,_,b,ht,run,⟨_,rfl⟩,halt⟩

/-- The finite native supply description's terminal case always gives a real physical
terminal or the precise handoff label. The accepting and deferred cases preserve the
full caller bank. -/
theorem stop_run (pub : Fin k → Word w) (N : ℕ) (s : TeamOpcode.State w p r) (c : Window w)
    (u : Supply) (v : Verdict) (halt : SupplyRun.Run P pub (fun j => TimedSupply.shadow N (lib j)) (N+1) s c u [] s c v)
    (last : Bool) (sg : Option Bool) (rs : List (WordRecord (w+1))) (base : FullBank) (suffix : List Bool)
    (safe : c.Safe) (clock : base ∘ loopPort ∘ Port.clock = c.bank pub s) (ready : Work.Ready hw H rs (base ∘ loopPort)) :
    ∃ t q b, t ≤ Work.closeBudget w ∧ StackRuns (replay (code P lib mark)) t
      (loopLabel last (.clock sg (.enter s.pc)),suffix) base (q,suffix) b ∧
      outcome P lib mark last sg s.pc q v ∧ (v ≠ .reject → b = base) := by
  cases halt with
  | accept h =>
    obtain ⟨t,ht,run⟩ := noncallback P lib mark pub s c last sg _ (.close sg none) h (fun _ => by simp) rfl base suffix safe clock
    exact ⟨t,_,base,by unfold Work.closeBudget; omega,run,rfl,fun _ => rfl⟩
  | handoff h =>
    obtain ⟨t,ht,run⟩ := noncallback P lib mark pub s c last sg _ (.close sg (some s.pc)) h (fun _ => by simp) rfl base suffix safe clock
    exact ⟨t,_,base,by unfold Work.closeBudget; omega,run,rfl,fun _ => rfl⟩
  | rejectGuard h =>
    obtain ⟨t,ht,run⟩ := noncallback P lib mark pub s c last sg _ .reject h (fun _ => by simp) rfl base suffix safe clock
    have endStep : StackRuns (replay (code P lib mark)) 1 (loopLabel last .reject,suffix) base
        (.site (.block .invalid),suffix) base := .cons (.goto rfl) (.nil ..)
    exact ⟨t+1,_,base,by unfold Work.closeBudget TeamBurstCallback.rejectCost; omega,
      run.trans endStep,⟨⟨.invalid,rfl⟩,rfl⟩,fun _ => rfl⟩
  | rejectCallback admit _ reason =>
    let b := base ∘ loopPort (m:=m) (g:=g)
    let win := c.charge (opcodeBurst P s).val
    let cb := win.callbackBank pub (TeamOpcode.prepare P pub s).2.reg c.first
    let mid := installStacks Port.clock b cb
    obtain ⟨t,ht,guard⟩ := regular_clock P lib mark sg pub s c.block c.global c.elapsed c.cap safe b clock suffix
    change StackRuns (replay (regular P lib mark)) _ _ _ (.clock sg (.exit (exit P pub s c)),suffix)
      (installStacks Port.clock b (outputBank P pub s c)) at guard
    rw [admit,callback_bank P pub s c _ admit] at guard
    have lift := regular_lift P lib mark last base guard
    let full := installStacks loopPort base mid
    have back : full ∘ loopPort = mid := loop_install base mid
    have hb : (full ∘ loopPort) ∘ Port.clock = cb := by
      rw [back]; exact funext fun j => installStacks_at (fun _ _ he => Port.clock.inj he) ..
    have wr : Work.Ready hw H rs (full ∘ loopPort) := back ▸ ready.installClock cb
    obtain ⟨z,q,out,hz,path,reject⟩ := bad_callback P lib mark last sg s.pc _ _ reason win c.first pub rs full wr hb suffix
    exact ⟨t+z,q,out,by unfold Work.closeBudget; omega,lift.trans path,reject,fun h => (h rfl).elim⟩

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteTimedNativeValue
section


/-! # Equality of the metered and original signed RAM values on every initialized header -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Macro

open VPVNP BurstRAM TeamRAM TeamContraction
variable {w p r k a m g : ℕ} {Q Γ : Type}

/-- Substituting the trusted timed library in the actual ISA fetch preserves every
nonzero advance, including on old words guessed from a malformed interval. -/
theorem timedFetch_agreement (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → TeamSite.Macro Q Γ m g) (mark : Fin a → Γ)
    (hmark : ∀ j, (lib j).alphabet.blank ≠ mark j) (N : ℕ) (s : TeamOpcode.State w p r) :
    (P.fetch pub (fun j => (lib j).timedEval (mark j) N) s).NonzeroAgreement
      (P.fetch pub (TeamSiteEvents.macros lib (N+1)) s) := by
  rw [← TeamOpcode.prepare_action,← TeamOpcode.prepare_action]
  cases (TeamOpcode.prepare P pub s).1 with
  | native cb | sign b pc => exact ⟨Iff.rfl,rfl,fun _ _ _ _ _ => Iff.rfl⟩
  | call j addr len pc =>
    refine ⟨by simp [TeamOpcode.Exit.action],rfl,?_⟩
    intro bs vs next sign hn
    simp only [TeamOpcode.Exit.action,Instr.advance]
    split
    · simp only [Option.map_eq_some_iff,Prod.mk.injEq]
      constructor <;> rintro ⟨sg,hval,hnext,rfl⟩
      · exact ⟨sg,((lib j).timedEval_signed (mark j) (hmark j) N vs bs sg hn).mp hval,hnext,rfl⟩
      · exact ⟨sg,((lib j).timedEval_signed (mark j) (hmark j) N vs bs sg hn).mpr hval,hnext,rfl⟩
    · rfl

/-- For every common input, initial state and chronological resource cutoff, the actual
timed library has the original native value at the inclusive private deadline. -/
theorem nativeValue_timed (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → TeamSite.Macro Q Γ m g) (mark : Fin a → Γ)
    (hmark : ∀ j, (lib j).alphabet.blank ≠ mark j) (N : ℕ)
    (start : TeamOpcode.State w p r) (size : ℕ) (header : ℕ → Word w) (ticks burst clock : ℕ) :
    nativeValue ⟨P.fetch pub (fun j => (lib j).timedEval (mark j) N),start,size,header⟩ ticks burst clock =
      nativeValue ⟨P.fetch pub (TeamSiteEvents.macros lib (N+1)),start,size,header⟩ ticks burst clock := by
  apply nativeValue_congr_nonzero <;> try rfl
  exact timedFetch_agreement P pub lib mark hmark N

/-- Applied to the actual processor memory image, both sides use the same flattened
input rows and the same generated header, logical ticks, burst cap and private-choice bound. -/
theorem nativeValue_setup_timed {teams e : ℕ} (G : TeamSiteConsistency.Setup teams w p r k a e)
    (lib : Fin a → TeamSite.Macro Q Γ m g) (mark : Fin a → Γ)
    (hmark : ∀ j, (lib j).alphabet.blank ≠ mark j) (N : ℕ)
    (hlib : G.lib = fun j => (lib j).timedEval (mark j) N) :
    nativeValue G.machine G.limit.val G.cap.val G.privateClock =
      nativeValue {G.machine with program := G.program.fetch G.pub (TeamSiteEvents.macros lib (N+1))}
        G.limit.val G.cap.val G.privateClock := by
  apply nativeValue_congr_nonzero <;> try rfl
  intro s
  change (G.program.fetch G.pub G.lib s).NonzeroAgreement _
  rw [hlib]
  exact timedFetch_agreement G.program G.pub lib mark hmark N s

end TeamSite.Macro

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteTimedCoefficient
section


/-! # The signed coefficient on the actual clocked processor rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP BurstRAM RAMTape UniversalMachine Filter
open TeamContraction TeamContraction.ProcessorSlots TeamTapeHandoff

variable {pc reg k routines m g : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → Macro Q Γ m g) (mark : Fin routines → Γ)

local notation "physical" => machine P lib mark
local notation "body" => code P lib mark
local notation "input" => Layout.input (r := reg) (k := k) (d := (m+1)*g)

/-- One length threshold works for every team, live pin, exterior and interior
assignment, private site data and installed scalar values. The true polynomial
coefficient runs the timed table on the physically constructed input. -/
theorem eventually_wired_value :
    ∀ᶠ n : ℕ in atTop, ∀ {R r w a d link e : ℕ} (S : SiteData R r reg k w a)
      (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1)) (j : Fin r)
      (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (int : Wires.Edge r reg w e (w+1) → Bool),
      let G := wiringWith physical P S d link n e fit
      let raw := List.ofFn (G.word pin ext int u j)
      signedCount (G.word pin ext int u j) =
        TeamStack.paths body (negative P) (n^36-TeamClocked.prepSteps 25 n)
          (.site Processor.start) (TrustedClock.installed input raw) := by
  filter_upwards [physical_value P lib mark] with n sized
  intro R r w a d link e S fit u j pin ext int G raw
  let F := G.processorFields u pin ext 0 0 0
  let pad := List.replicate (n-(entryStride physical (w+1) n (prefixCapacity r k reg w n+1+a) R link+
    Wires.innerWidth r reg w e (w+1))) false
  let tail := List.ofFn (G.literal u j) ++ (F.exterior j).flatten ++ F.pins j ++ ownerStream int j ++ pad
  have row := wordEqWith physical P S d link n e fit u j pin ext int 0 0 0
  have eq : raw = programPrefix physical ++ tail := by
    change raw = F.row j ++ ownerStream int j ++ pad at row
    rw [row]
    change ((((programPrefix physical ++ List.ofFn (G.literal u j)) ++ (F.exterior j).flatten) ++ F.pins j)
      ++ ownerStream int j) ++ pad = _
    simp only [tail,List.append_assoc]
  have len : (programPrefix physical ++ tail).length = n := eq ▸ List.length_ofFn
  have value := sized tail len
  rw [← eq] at value
  change signedCount (List.ofFn (G.word pin ext int u j)).get = _ at value
  simpa only [signedCount,List.ofFn_get,List.length_ofFn,List.get_ofFn,Fin.cast_cast,Fin.cast_eq_self] using value

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamContractionGeneralLeaves
section


/-! # Signed contraction from a physical row dictionary with arbitrary finite leaf sets

The first public frame initiates traversal. A successful row provides the next frame on
the true shared links. This reconstructs the incoming frames even though arbitrary link
assignments, viewed independently of a successful leaf, need not encode valid frames.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP RAMTape TeamSiteConsistency Wires TeamSite TeamSiteEvents TeamTapeHandoff TeamSiteTraversal
open scoped BigOperators Classical


variable {teams w p regs k a e m g : ℕ} {Q Γ : Type}

/-- Finite physical leaf sets indexed by the actual interior bits and the real processor. -/
abbrev SiteLeaves (teams regs w e : ℕ) :=
  (Edge teams regs w e (w+1) → Bool) → Fin teams → Finset (List Bool × Bool)

/-- Row recognition on a supplied decoded predecessor, with all register, sort and sign checks. -/
def LeafDictionary (M : Setup teams w p regs k a e) (leaves : SiteLeaves teams regs w e) : Prop :=
  ∀ links j incoming, Reads (edgeEquiv links).1 M.first j incoming → ∀ bits neg,
    (bits,neg) ∈ leaves links j ↔
      ∃ es out, EndpointRow M.program M.pub M.lib M.block M.limit M.cap incoming es out ∧
        Writes (edgeEquiv links).1 j out ∧ sorted M.width M.sorter M.input links j incoming es ∧
        bits = chunkBits es ∧ chunkSign (some false) es = some neg

private abbrev LeafTuple (leaves : SiteLeaves teams regs w e) :=
  Σ links, (j : Fin teams) → ↥(leaves links j)

variable (M : Setup teams w p regs k a e) (leaves : SiteLeaves teams regs w e)
variable (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) (hlib : M.lib = macros lib fuel)
variable (bound : max 1 (fuel-1) ≤ M.privateClock) (law : LeafDictionary M leaves)

private theorem sign_get (z : M.NonzeroHistories) (j : Fin teams) :
    chunkSign (some false) (z.val.val.blocks j) = some ((chunkSign (some false) (z.val.val.blocks j)).getD false) := by
  have h := (rawWeight_ne_zero_iff z.val.val).mp z.property j
  cases eq : chunkSign (some false) (z.val.val.blocks j) with
  | none => simp [eq] at h
  | some b => rfl

/-- The unique script tuple of a nonzero history, reading its own register wires and signs. -/
private def spell (z : M.NonzeroHistories) : LeafTuple leaves :=
  ⟨z.val.val.links, fun j => ⟨(chunkBits (z.val.val.blocks j),(chunkSign (some false) (z.val.val.blocks j)).getD false),by
    obtain ⟨rows,last,frames,owners⟩ := (M.endpointChecks_iff_fuel z.val.val lib fuel hlib bound).mpr z.val.property
    let f := predecessor M.first z.val.val.frames j
    have both := frame_conditions (edgeEquiv z.val.val.links).1 M.first _ _ frames last j
    exact (law _ j f both.1 ..).mpr ⟨_,_,rows j,both.2,
      (sorted_iff_global M.width M.sorter M.input _ _ j f (elapsed M rows j)).mpr (owners j),rfl,sign_get M z j⟩⟩⟩

private theorem spell_injective : Function.Injective (spell M leaves lib fuel hlib bound law) := by
  intro x y eq
  apply Subtype.ext
  apply histories_unique_fuel M lib fuel hlib bound x.val y.val
  · exact congrArg Sigma.fst eq
  · intro j
    exact congrArg (fun z : LeafTuple leaves => (z.2 j).val.1) eq

private theorem spell_surjective : Function.Surjective (spell M leaves lib fuel hlib bound law) := by
  rintro ⟨links,tuple⟩
  let row (j : Fin teams) (f : Frame w regs) (es : List (TeamRAM.Event w)) (out : Frame w regs) :=
    EndpointRow M.program M.pub M.lib M.block M.limit M.cap f es out ∧
      sorted M.width M.sorter M.input links j f es ∧ chunkBits es = (tuple j).val.1 ∧
      chunkSign (some false) es = some (tuple j).val.2
  have find (j : Fin teams) (f : Frame w regs) (read : Reads (edgeEquiv links).1 M.first j f) :
      ∃ es out, row j f es out ∧ Writes (edgeEquiv links).1 j out := by
    obtain ⟨es,out,check,write,sort,bits,sign⟩ := (law links j f read ..).mp (tuple j).property
    exact ⟨es,out,⟨check,sort,bits.symm,sign⟩,write⟩
  obtain ⟨blocks,input,outs,frames,rows,last⟩ := collect (edgeEquiv links).1 M.first row find
  obtain rfl : input = predecessor M.first outs := (frameChecks_iff.mp frames).2
  let z : RawHistory teams regs w e := ⟨blocks,outs,links⟩
  have checks : M.EndpointChecks z := by
    refine ⟨fun j => (rows j).1,last,frames,fun j => ?_⟩
    exact (sorted_iff_global M.width M.sorter M.input links blocks j (predecessor M.first outs j)
      (elapsed M (fun j => (rows j).1) j)).mp (rows j).2.1
  have nz : z.weight ≠ 0 := (rawWeight_ne_zero_iff z).mpr (fun j => (rows j).2.2.2 ▸ rfl)
  let hist : M.NonzeroHistories := ⟨⟨z,(M.endpointChecks_iff_fuel z lib fuel hlib bound).mp checks⟩,nz⟩
  refine ⟨hist,congrArg (Sigma.mk links) (funext fun j => Subtype.ext (Prod.ext (rows j).2.2.1 ?_))⟩
  change (chunkSign (some false) (blocks j)).getD false = _
  rw [(rows j).2.2.2]
  rfl

include hlib bound law in
/-- The entire finite signed leaf contraction equals the native value on the true shared
memory. Only the row dictionary for a decoded predecessor is required of the physical leaves. -/
theorem nativeValue_of_leaf_dictionary :
    (∑ links, ∏ j, ∑ z : ↥(leaves links j), TeamTape.haltWeight true z.val.2) =
      nativeValue M.machine M.limit.val M.cap.val M.privateClock := by
  let weight (s : LeafTuple leaves) : ℤ := ∏ j, TeamTape.haltWeight true (s.2 j).val.2
  let bij : M.NonzeroHistories ≃ LeafTuple leaves := Equiv.ofBijective _
    ⟨spell_injective M leaves lib fuel hlib bound law,spell_surjective M leaves lib fuel hlib bound law⟩
  have wgt (z : M.NonzeroHistories) : weight (bij z) = z.val.val.weight := by
    rw [rawWeight_prod]
    apply Finset.prod_congr rfl
    intro j _
    change TeamTape.haltWeight true ((chunkSign (some false) (z.val.val.blocks j)).getD false) = _
    have h := sign_get M z j
    generalize eq : chunkSign (some false) (z.val.val.blocks j) = b at h ⊢
    rcases b with _ | (_ | _) <;> first | contradiction | rfl
  let := Fintype.ofFinite (NativePath M.machine M.limit.val M.cap.val M.privateClock)
  rw [nativeValue_nonzero]
  calc
    _ = ∑ s : LeafTuple leaves, weight s := by
      refine Eq.trans ?_ (Fintype.sum_sigma' (fun links tuple => weight ⟨links,tuple⟩)).symm
      exact Finset.sum_congr rfl fun links _ => Fintype.prod_sum (fun j (z : ↥(leaves links j)) =>
        TeamTape.haltWeight true z.val.2)
    _ = _ := by
      apply Fintype.sum_equiv (bij.symm.trans M.nonzeroEquiv)
      intro s
      exact ((congrArg weight (bij.apply_symm_apply s)).symm.trans (wgt (bij.symm s))).trans
        (M.rawEquivNative_weight (bij.symm s).val)

end TeamContraction

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteTimedBudget
section


/-! # Physical site time with per-call trusted clock reset and cleanup

A private call pays for its actual bit string, its independently reset timer,
the physical tape interpreter and cleanup. The sum of these charges is covered
by the local logical block time. The site pays the clock-generation startup once.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedBudget

open VPVNP TeamPrivateTape TeamSite.Processor TeamPrivateMeterCall Filter

/-- Fixed constant for the concrete timed macro and its two dispatch jumps. -/
def meterCoefficient (m g : ℕ) := (2*g+4)+(2*g+9)+(3*((m+1)*g)+2)+(2*((m+1)*g)+12)

/-- The actual clocked stack run, including the two outer jumps, is bounded in its
original input size and the inclusive source timer. -/
theorem meter_steps {Q Γ : Type} {m g : ℕ} (M : Macro Q Γ m g) (mark : Γ) (bs : List Bool)
    (N : ℕ) {steps choices out u}
    (native : TeamPrivateFragment.Run (trackTable M.alphabet (TeamPrivateTimeout.table M.alphabet.blank mark M.table))
      steps M.start (timedInput M mark bs N) choices out u) (cap : steps ≤ N+1) :
    TeamPrivateMeterCall.steps bs N steps u+2 ≤ meterCoefficient m g*(N+1+bs.length) := by
  let total := N+1+bs.length
  have data : bs.length ≤ total := by dsimp [total]; omega
  have reset : N ≤ total := by dsimp [total]; omega
  have exec : steps ≤ total := cap.trans (Nat.le_add_right ..)
  have unit : 1 ≤ total := by dsimp [total]; omega
  have head := TeamPrivateMeterCall.steps_le M mark bs N native
  calc
    _ ≤ (2*g+4)*bs.length+(2*g+9)*N+steps*(3*((m+1)*g)+2)+(2*((m+1)*g)+12) := by omega
    _ ≤ (2*g+4)*total+(2*g+9)*total+(3*((m+1)*g)+2)*total+(2*((m+1)*g)+12)*total := by
      apply Nat.add_le_add
      · apply Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ data) (Nat.mul_le_mul_left _ reset))
        rw [Nat.mul_comm steps]
        exact Nat.mul_le_mul_left _ exec
      · simpa using Nat.mul_le_mul_left (2*((m+1)*g)+12) unit
    _ = _ := by simp [meterCoefficient,Nat.add_mul,total]

/-- At most one timed call is charged per source instruction. A burst of `q` words
contributes exactly `q*w` input bits in the physical word spelling. -/
def calls {w : ℕ} (K N : ℕ) (es : List (TeamRAM.Event w)) : ℕ :=
  (es.map fun z => K*(N+1+z.action.extra*w)).sum

/-- All private resets and burst moves are covered by the same logical charge used by the scheduler. -/
theorem calls_le {w : ℕ} (K N : ℕ) (es : List (TeamRAM.Event w)) :
    calls K N es ≤ TeamTapeHandoff.cost es * (K*(N+1+w)) := by
  induction es with
  | nil => simp [calls,TeamTapeHandoff.cost,RAMBuckets.cost]
  | cons z es ih =>
    change K*(N+1+z.action.extra*w)+calls K N es ≤ (1+z.action.extra+TeamTapeHandoff.cost es)*_
    rw [Nat.add_mul]
    apply Nat.add_le_add _ ih
    rw [Nat.mul_left_comm (1+z.action.extra) K]
    apply Nat.mul_le_mul_left
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_add]
    omega

/-- The clock for the actual instruction block with metered private callbacks.
Charging the original instruction loop as well includes all register guards,
record emission, finite-PC handoffs and the terminal fetch. -/
def body {w : ℕ} (m g K N : ℕ) (es : List (TeamRAM.Event w)) :=
  Row.nativeCost w m g (N+1) es + calls K N es

/-- A pointwise bound at the paper's exact per-private-call cutoff, independent of
the number or placement of the calls within the block. -/
theorem body_le {w n : ℕ} (m g K : ℕ) (es : List (TeamRAM.Event w)) (hn : 1 ≤ n)
    (width : w ≤ n) (charge : TeamTapeHandoff.cost es ≤ n) :
    body m g K (n^25) es ≤ (Work.coefficient m g+4500+3*K)*n^26 := by
  have p : n ≤ n^25 := Nat.le_self_pow (by decide) n
  have c : n^25+1+w ≤ 3*n^25 := by omega
  have overhead := (calls_le K (n^25) es).trans (Nat.mul_le_mul charge (Nat.mul_le_mul_left K c))
  have coef : n*(K*(3*n^25)) = (3*K)*n^26 := by ring
  exact (Nat.add_le_add (Work.chunk_budget_le m g es hn width le_rfl charge)
    (overhead.trans_eq coef)).trans_eq (Nat.add_mul _ _ _).symm

/-- The entire concrete row fits under the inner site clock, leaving room for the
trusted input-dependent `n^25`-timer preparation within the outer `n^36` horizon. -/
theorem eventually_row (r k m g K : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {w d e dataLength : ℕ} (es : List (TeamRAM.Event w)) (rowCount : ℕ) (last : Bool),
      w+1 ≤ n → 2^e ≤ n → 2+e+d ≤ n → dataLength ≤ n → TeamTapeHandoff.cost es ≤ n →
      let t := Budget.total r k n d e w dataLength (body m g K (n^25) es) rowCount last
      t ≤ n^35 ∧ t+TeamClocked.prepSteps 25 n ≤ n^36 := by
  filter_upwards [eventually_ge_atTop 4000010,eventually_ge_atTop (r+2),eventually_ge_atTop (k+8),
    eventually_ge_atTop (Work.coefficient m g+4500+3*K),TrustedClock.eventually_prep_room] with n big hr hk coeff prep
  intro w d e dataLength es rowCount last hw capacity dim data charge t
  have positive : 1 ≤ n := by omega
  have inner := (body_le m g K es positive (by omega) charge).trans (Nat.mul_le_mul_right (n^26) coeff)
  have fit : body m g K (n^25) es ≤ n^28 := by
    apply inner.trans
    rw [← pow_succ']
    exact Nat.pow_le_pow_right positive (by decide)
  have spent : t ≤ n^35 := (Budget.total_le rowCount last big hr hk hw capacity dim data fit).trans
    (Nat.pow_le_pow_right positive (by decide))
  exact ⟨spent,(Nat.add_le_add_right spent _).trans prep⟩

end TeamSite.TimedBudget

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteTimedPrivateCallback
section


/-! # The complete metered physical burst callback, including signed resumption -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP RAMTape BurstRAM TeamPrivateFragment
open RAMSerialization (WordRecord)
variable {Q Γ : Type} {p reg k routines m g w H N : ℕ}

/-- The real processor gathers the declared interval, executes its trusted metered routine,
multiplies the sign, and resumes with the new record suffix and restored external frame. -/
theorem private_callback (P : TeamOpcode.Program p reg k routines) (lib : Fin routines → Macro Q Γ m g)
    (mark : Fin routines → Γ) (last : Bool) (sg : Option Bool) (j : Fin routines) (addr len : Fin reg)
    (pc : Fin p) {hw : 2 ≤ w+1} {rs : List (WordRecord (w+1))}
    {base : Stacks (TeamClocked.Port (Layout.Port reg k ((m+1)*g)))}
    (work : Work.Ready hw H rs (base ∘ loopPort)) (meter : MeterReady base N)
    (start length tick cap : Word w)
    (address : base (loopPort (isa (.reg addr))) = wordBits start)
    (count : base (loopPort (isa (.reg len))) = wordBits length)
    (stamp : base (loopPort (.clock .stamp)) = wordBits tick)
    (maxBurst : base (loopPort (.clock .maxBurst)) = wordBits cap)
    (legal : length.val ≤ cap.val ∧ start.val+length.val ≤ 2^w)
    (free : rs.length+2*length.val ≤ 4*H) (vs : List (Word w)) (hv : vs.length = length.val)
    {steps bits sign tracks}
    (native : Run ((lib j).timedTable (mark j)) steps (lib j).start ((lib j).timedInitial (mark j) N vs)
      bits sign tracks) (hn : steps ≤ N) (suffix : List Bool) :
    ∃ t out, t ≤ 1+TeamBurstCallback.entryCost w length.val+TeamBurstProbe.loopTime w length.val 0+
      TimedBudget.meterCoefficient m g*(N+1+vs.length*w)+1 ∧
      StackRuns (replay (code P lib mark)) t
        (loopLabel last (.clock sg (.exit (.callback (.call j addr len pc)))),TeamBurstProbe.choices vs++bits++suffix) base
        (loopLabel last (Loop.resume (Loop.times sg sign) pc),suffix) out ∧
      Work.Ready hw H (rs++TeamBurstProbe.records start tick vs) (out ∘ loopPort) ∧
      out ∘ loopPort ∘ Port.clock = base ∘ loopPort ∘ Port.clock ∧ Framed base out := by
  obtain ⟨t,stage,ht,gather,hbank,hclock,hframe⟩ := burst_gather P lib mark last sg j addr len pc work
    start length tick cap address count stamp maxBurst legal free vs hv (bits++suffix)
  have frame : Framed base stage := hframe
  let bs := TeamPrivateCall.inputBits vs
  have inputs := ready_of_site bs (frame.meter meter) hbank.privateInput
  have call := run_call P lib mark last sg j pc bs N native suffix stage inputs
  let out := installStacks (TeamPrivateMeterCall.wired reg k m g) stage (TeamPrivateMeterCall.finished N)
  have back : StackRuns (replay (code P lib mark)) 1
      (loopLabel last (.privateCall sg j pc (.result sign)),suffix) out
      (loopLabel last (Loop.resume (Loop.times sg sign) pc),suffix) out := .cons (.goto rfl) (.nil ..)
  have cost := TimedBudget.meter_steps (lib j) (mark j) bs N native (by omega)
  rw [show bs.length = vs.length*w from TeamPrivateCall.inputBits_length vs] at cost
  refine ⟨t+(TeamPrivateMeterCall.steps bs N steps tracks+2)+1,out,?_,?_,?_,?_,frame.trans (returned_frame (frame.meter meter))⟩
  · exact Nat.add_le_add_right (Nat.add_le_add ht cost) 1
  · simpa only [List.append_assoc] using (gather.trans call).trans back
  · rw [show out ∘ loopPort = Work.clearPrivate (stage ∘ loopPort) from returned_loop stage N]
    exact hbank.clearPrivate
  · change (out ∘ loopPort) ∘ Port.clock = _
    rw [show out ∘ loopPort = Work.clearPrivate (stage ∘ loopPort) from returned_loop stage N]
    exact hclock

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedTerminalArgmin
section


/-! # Selecting a terminal rounding by its actual active cable width

Each candidate has a complete physical route directory. Masking the width of
each cable by its charge bit gives the rounded nonlocal width, even when a
live cable has width zero. The padded binary sum is exact on every input.
One first-minimum selector chooses all fields of the winning directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalArgmin

open RouteRows PackedDeckScore ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {Move : Type*} {q d V E w m : ℕ}

/-- Total width of the cables marked active in a candidate route directory. -/
def score (x : Pins Move q d V E w → Bool) : ℕ :=
  ∑ i : Fin E, if x (.inr (.inl i)) then
    value (fun j => x (.inr (.inr (.inr (i,.inl j))))) else 0

def masked (ij : Fin E × Fin w) : Expr (Pins Move q d V E w) :=
  .and (.input (.inr (.inl ij.1))) (.input (.inr (.inr (.inr (ij.1,.inl ij.2)))))

/-- Compute the full-width score from the active bit and the width bits of each row. -/
noncomputable def scoreFrame (Move : Type*) [Fintype Move] (q d V E w : ℕ) :
    Frame (Pins Move q d V E w) (Fin (sumBits (Fin E) w)) :=
  (sumFrame (Fin E) w).subst ((Frame.initial id).step masked)



/-- Masking and summation count each active width once, including for an empty directory. -/
theorem scoreFrame_value [Fintype Move] (x : Pins Move q d V E w → Bool) :
    value ((scoreFrame Move q d V E w).eval x) = score x := by
  let mask := (Frame.initial id).step (masked : Fin E × Fin w → Expr (Pins Move q d V E w))
  have he : (scoreFrame Move q d V E w).eval x = (sumFrame (Fin E) w).eval (mask.eval x) :=
    funext fun i => Frame.subst_eval _ _ _ _
  rw [he,sumFrame_value,score]
  apply Finset.sum_congr rfl
  intro i _
  cases h : x (.inr (.inl i)) <;>
    simp [mask,masked,StatementCircuit.Expr.eval,h,zeros]

/-- Per-candidate cost for masking and summing all cable widths. -/
def scoreCost (E w : ℕ) : ℕ :=
  E*w*3 + 300*(E+1)*(2*Nat.clog 2 (E+1)+w+1)^3

theorem scoreFrame_size (Move : Type*) [Fintype Move] (q d V E w : ℕ) :
    (scoreFrame Move q d V E w).size ≤ scoreCost E w := by
  let b := Nat.clog 2 (E+1)
  have mask := Frame.step_size_le (Frame.initial id) (masked : Fin E × Fin w → Expr (Pins Move q d V E w))
    3 (fun _ => le_rfl)
  have pad : 2^b ≤ 2*(E+1) := (TeamSorting.padding_lt_twice (by omega : 0 < E+1)).le
  have hs := (sumFrame_size (Fin E) w).trans (queryCost_le ..)
  simp only [batchBits,sumBits,Fintype.card_fin,Fintype.card_unit,Nat.add_zero] at hs
  change (sumFrame (Fin E) w).size ≤ 2^b * (150*(b+(w+b)+1)^3) at hs
  have hs' : (sumFrame (Fin E) w).size ≤ 300*(E+1)*(2*b+w+1)^3 := by
    apply (hs.trans (Nat.mul_le_mul_right _ pad)).trans_eq
    ring
  simpa only [scoreFrame,Frame.subst_size,scoreCost,Frame.initial_size,zero_add,
    Fintype.card_prod,Fintype.card_fin,b] using Nat.add_le_add mask hs'

/-- All output bits, including vacant rows and stable endpoint pointers, are dispatched. -/
theorem pins_card (Move : Type*) [Fintype Move] (q d V E w : ℕ) :
    Fintype.card (Pins Move q d V E w) =
      E*(1+Fintype.card Move) + E + V*q*(90*(d+1)) + E*(3*w) := by
  simp [RouteRows.Pins,Shortening.PublicSegments.Raw,Shortening.PublicEndpoints.Inputs,
    Cover.AddressCircuit.ProductSlots,Cover.AddressCircuit.width,StackFrame.Slots]
  ring

/-- Selection cost on already generated candidate directories. It is linear
in the site and cable counts up to powers of the address and word widths. -/
def cost (Move : Type*) [Fintype Move] (m q d V E w : ℕ) : ℕ :=
  1 + m*scoreCost E w + m*((15*sumBits (Fin E) w+3)*m+1) +
    (m + Fintype.card (Pins Move q d V E w))*(4*m+1)

/-- The selector flags are exactly the first minimizing ordinal. The returned
directory is that same candidate on every wire. -/
theorem exists_frame (Move : Type*) [Fintype Move] (m q d V E w : ℕ) :
    ∃ f : Frame (Fin m × Pins Move q d V E w) (Fin m ⊕ Pins Move q d V E w),
      f.size ≤ cost Move m q d V E w ∧
      ∀ (x : Fin m × Pins Move q d V E w → Bool),
        let best := (List.finRange m).argmin (fun i => score (fun j => x (i,j)))
        (∀ i, f.eval x (.inl i) = true ↔ best = some i) ∧
        ∀ i, best = some i → ∀ j, f.eval x (.inr j) = x (i,j) := by
  let R := Pins Move q d V E w
  let W := sumBits (Fin E) w
  let lane (i : Fin m) : Frame (Fin m × R) (Fin W) :=
    (scoreFrame Move q d V E w).subst (Frame.initial (fun j => (i,j)))
  obtain ⟨p,hsize,heval⟩ := Crossing.exists_parallelFrames (out := fun _ : Fin m => Fin W) lane
  let scores := p.select (fun ij : Fin m × Fin W => ⟨ij.1,ij.2⟩)
  let chosen := (PackedDeckChoice.firstMin m W).subst scores
  let emit : Fin m ⊕ R → Expr ((Fin m × R) ⊕ Fin m) := Sum.elim
    (fun i => .input (.inr i)) (fun j => PackedChoiceMux.read Sum.inr (fun i => .inl (i,j)))
  refine ⟨chosen.withInput.step emit,?_,?_⟩
  · have hl (i : Fin m) : (lane i).size ≤ scoreCost E w := by
      simpa [lane] using scoreFrame_size Move q d V E w
    have hp : p.size ≤ 1 + m*scoreCost E w := hsize.trans (Nat.add_le_add_left
      (by simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)) _)
    have hc := Nat.add_le_add hp (PackedDeckChoice.firstMin_size m W)
    have hout := Frame.step_size_le chosen.withInput emit (4*m+1) (fun j => by
      cases j with
      | inl i => simp [emit,StatementCircuit.Expr.size]
      | inr j => exact PackedChoiceMux.read_size ..)
    simp only [Frame.withInput_size,chosen,Frame.subst_size,scores,Frame.select_size,
      Fintype.card_sum,Fintype.card_fin] at hout
    exact hout.trans (Nat.add_le_add_right hc _)
  · intro x best
    have hscore (i : Fin m) : value (fun j => scores.eval x (i,j)) = score (fun j => x (i,j)) := by
      have h := scoreFrame_value (fun j => x (i,j))
      apply Eq.trans _ h
      apply congrArg value
      funext j
      simp only [scores,Frame.select_eval,heval,lane,Frame.subst_eval]
      congr 1
      funext k
      exact Frame.initial_eval _ _ _
    have hchoice (i : Fin m) : chosen.eval x i = true ↔ best = some i := by
      simp only [chosen,Frame.subst_eval,PackedDeckChoice.firstMin_eval,funext hscore,best]
    refine ⟨fun i => by simpa [emit,StatementCircuit.Expr.eval] using hchoice i,?_⟩
    intro i hi j
    have unique (a : Fin m) : chosen.withInput.eval x (.inr a) = true ↔ a=i := by
      simp only [Frame.withInput_eval_inr,hchoice,hi,Option.some.injEq,eq_comm]
    simpa [emit] using PackedChoiceMux.read_eval Sum.inr (fun a : Fin m => Sum.inl (a,j))
      (chosen.withInput.eval x) i unique

/-- A positive candidate count always supplies a minimizing candidate and its
score is bounded by that of each competing directory. -/
theorem exists_minimum (hm : 0 < m) (x : Fin m × Pins Move q d V E w → Bool) :
    ∃ i : Fin m, (List.finRange m).argmin (fun a => score (fun j => x (a,j))) = some i ∧
      ∀ a, score (fun j => x (i,j)) ≤ score (fun j => x (a,j)) := by
  cases h : (List.finRange m).argmin (fun a => score (fun j => x (a,j))) with
  | none =>
    have z := congrArg List.length (List.argmin_eq_none.mp h)
    simp at z
    omega
  | some i =>
    exact ⟨i,rfl,fun a => (List.argmin_eq_some_iff.mp h).2.1 a (List.mem_finRange a)⟩

/-- Including the generation of every candidate's site, endpoint and move
rows, terminal rounding has linear gate count in the physical rows times a
fixed polynomial in the cover level, word width and row address width. -/
theorem whole_cost_le (Move : Type*) [Fintype Move] (N q Cs ks Cm km : ℕ) :
    ∃ G k : ℕ, ∀ d V E w : ℕ,
      1 + N*(1+V*Cs*(d+3)^ks +
        300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+w+90*q*(d+3)+1)^3 +
        (1+E*Cm*(d+3)^km)) + cost Move N q (d+2) V E w ≤
      (V+E+1)*G*(d+w+Nat.clog 2 (V+2*E+1)+3)^k := by
  let A := 2+Cs+600*(90*q+1)^3+Cm
  let H := 1+N*2403+N*(18*N+1)+(N+(1+Fintype.card Move)+1+90*q+3)*(4*N+1)
  let k := max 3 (max ks km)
  refine ⟨1+N*A+H,k,?_⟩
  intro d V E w
  let S := V+E+1
  let W := d+w+Nat.clog 2 (V+2*E+1)+3
  let B := W^k
  let U := S*B
  have hp : 0 < W := by dsimp [W]; omega
  have hS : 0 < S := by dsimp [S]; omega
  have hB : 0 < B := Nat.pow_pos hp
  have hu : 1 ≤ U := Nat.mul_pos hS hB
  have su : S ≤ U := Nat.le_mul_of_pos_right _ hB
  have bu : B ≤ U := Nat.le_mul_of_pos_left _ hS
  have wb : W ≤ B := Nat.le_self_pow (by dsimp [k]; omega) _
  have leB {a h : ℕ} (ha : a ≤ W) (hh : h ≤ k) : a^h ≤ B :=
    (Nat.pow_le_pow_left ha _).trans (Nat.pow_le_pow_right hp hh)
  have hd : d+3 ≤ W := by dsimp [W]; omega
  have hw : w ≤ W := by dsimp [W]; omega
  have hv : V ≤ S := by dsimp [S]; omega
  have he : E ≤ S := by dsimp [S]; omega
  have he1 : E+1 ≤ S := by dsimp [S]; omega
  have hrect : V+2*E+1 ≤ 2*S := by dsimp [S]; omega
  have logV := Nat.clog_mono_right 2 (show V+2*E ≤ V+2*E+1 by omega)
  have logE := Nat.clog_mono_right 2 (show E+1 ≤ V+2*E+1 by omega)
  have cubic {z c : ℕ} (h : z ≤ c*W) : z^3 ≤ c^3*B :=
    (Nat.pow_le_pow_left h 3).trans (by rw [mul_pow]; exact Nat.mul_le_mul_left _ (leB le_rfl (le_max_left ..)))
  have large : Nat.clog 2 (V+2*E)+w+90*q*(d+3)+1 ≤ (90*q+1)*W := by
    have hz : Nat.clog 2 (V+2*E)+w+1 ≤ W := by dsimp [W]; omega
    have hq := Nat.mul_le_mul_left (90*q) hd
    rw [Nat.add_mul,one_mul]
    omega
  have candidate : 1+V*Cs*(d+3)^ks +
      300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+w+90*q*(d+3)+1)^3 +
      (1+E*Cm*(d+3)^km) ≤ U*A := by
    have hs := leB hd ((le_max_left ks km).trans (le_max_right ..))
    have hm := leB hd ((le_max_right ks km).trans (le_max_right ..))
    calc
      _ ≤ U+S*Cs*B + 300*(2*S)*((90*q+1)^3*B) + (U+S*Cm*B) :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hu (Nat.mul_le_mul (Nat.mul_le_mul_right _ hv) hs))
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ hrect) (cubic large)))
          (Nat.add_le_add hu (Nat.mul_le_mul (Nat.mul_le_mul_right _ he) hm))
      _ = _ := by dsimp [U,A]; ring
  have small : 2*Nat.clog 2 (E+1)+w+1 ≤ 2*W := by dsimp [W]; omega
  have sc : scoreCost E w ≤ U*2403 := by
    calc
      _ ≤ U*3 + 300*S*(2^3*B) := Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul he (hw.trans wb)))
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ he1) (cubic small))
      _ = _ := by dsimp [U]; ring
  have word : sumBits (Fin E) w ≤ U := by
    apply (le_trans _ (wb.trans bu))
    simp only [sumBits,Fintype.card_fin,W]
    omega
  have pick : N*((15*sumBits (Fin E) w+3)*N+1) ≤ U*(N*(18*N+1)) := by
    calc
      _ ≤ N*((15*U+3*U)*N+U) := Nat.mul_le_mul_left _ (Nat.add_le_add
        (Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_left _ word) (Nat.le_mul_of_pos_right _ hu))) hu)
      _ = _ := by ring
  have cardBound : N + Fintype.card (Pins Move q (d+2) V E w) ≤
      U*(N+(1+Fintype.card Move)+1+90*q+3) := by
    rw [pins_card]
    have sites : V*q*(90*(d+2+1)) ≤ U*(90*q) := by
      calc
        _ = V*(d+3)*(90*q) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul hv (hd.trans wb))
    have widths : E*(3*w) ≤ U*3 := by
      calc
        _ = E*w*3 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul he (hw.trans wb))
    calc
      _ ≤ N*U + (U*(1+Fintype.card Move)+U+U*(90*q)+U*3) :=
        Nat.add_le_add (Nat.le_mul_of_pos_right _ hu) (Nat.add_le_add
          (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (he.trans su)) (he.trans su)) sites) widths)
      _ = _ := by ring
  have chosen : cost Move N q (d+2) V E w ≤ U*H := by
    calc
      _ ≤ U + N*(U*2403) + U*(N*(18*N+1)) + (U*(N+(1+Fintype.card Move)+1+90*q+3))*(4*N+1) :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hu (Nat.mul_le_mul_left _ sc)) pick)
          (Nat.mul_le_mul_right _ cardBound)
      _ = _ := by dsimp [H]; ring
  calc
    _ ≤ U+N*(U*A)+U*H := Nat.add_le_add (Nat.add_le_add hu (Nat.mul_le_mul_left _ candidate)) chosen
    _ = _ := by change S*B+N*(S*B*A)+S*B*H = S*(1+N*A+H)*B; ring

end PackedHistoryCircuit.TerminalArgmin

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteTimedCallback
section


/-! # Complete charged callbacks at the true native timeout -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP BurstRAM RAMTape TeamPrivateFragment TeamSite.Work
open RAMSerialization (WordRecord)
open TeamEventRecords (physicalSlots)
variable {w H p r k a m g : ℕ} {hw : 2 ≤ w+1} {Q Γ : Type}
local notation "FullBank" => Stacks (TeamClocked.Port (Layout.Port r k ((m+1)*g)))

private theorem collect_budget (w m g N q : ℕ) :
    1 + TeamBurstCallback.entryCost w q + TeamBurstProbe.loopTime w q 0 + 1 ≤
      eventBudget w m g (N+1) q := by
  unfold eventBudget TeamBurstCallback.entryCost TeamBurstProbe.loopTime
  ring_nf
  omega

/-- The actual fixed clocked processor implements every successful native event, including
a zero-weight timeout on a malformed private input. It charges one reset per private
call and leaves the template, the enclosing frame and its exact records ready. -/
theorem callback_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (mark : Fin a → Γ)
    (N : ℕ) (last : Bool) (sg : Option Bool) (out : TeamOpcode.Exit p r a) (bank : PrivateRAM.LogConfig w p r)
    (e : TeamRAM.Event w) (next : TeamOpcode.State w p r) (win : Window w) (tick : Word w)
    (pub : Fin k → Word w) {rs : List (WordRecord (w+1))} {base : FullBank}
    (work : Ready hw H rs (base ∘ loopPort)) (meter : MeterReady base N)
    (clock : base ∘ loopPort ∘ Port.clock = win.callbackBank pub bank.reg tick)
    (action : (out.action (fun j => (lib j).timedEval (mark j) N) bank).action = some e.action)
    (advance : (out.action (fun j => (lib j).timedEval (mark j) N) bank).advance e.choices e.old = some (next,e.sign))
    (cap : e.action.extra ≤ win.cap.val) (time : tick.val+e.action.extra ≤ 2^w)
    (free : rs.length+2*e.old.length ≤ 4*H) (suffix : List Bool) :
    ∃ t b, t ≤ eventBudget w m g (N+1) e.action.extra + TimedBudget.meterCoefficient m g*(N+1+e.action.extra*w) ∧
      StackRuns (replay (code P lib mark)) t
        (loopLabel last (.clock sg (.exit (.callback out))),eventBits e ++ suffix) base
        (loopLabel last (Loop.resume (Loop.times sg (signBit e.sign)) next.pc),suffix) b ∧
      Ready hw H (rs++physicalSlots tick.val e) (b ∘ loopPort) ∧
      b ∘ loopPort ∘ Port.clock = win.callbackBank pub next.reg tick ∧ Framed base b := by
  by_cases ord : ∀ j addr len pc, out ≠ .call j addr len pc
  · obtain ⟨t,b,ht,run,wr,cb⟩ := ordinary_callback P lib mark (fun j => (lib j).timedEval (mark j) N)
      (N+1) sg out bank e next win tick pub work clock ord action advance free suffix
    have lift := regular_lift P lib mark last base run
    let z := installStacks loopPort base b
    have hz : z ∘ loopPort = b := loop_install base b
    exact ⟨t,z,ht.trans (Nat.le_add_right ..),lift,hz ▸ wr,
      (congrArg (· ∘ Port.clock) hz).trans cb,framed_install base b⟩
  · push Not at ord
    obtain ⟨j,addr,len,pc,rfl⟩ := ord
    rcases e with ⟨ac,vs,bits,weight⟩
    change (if (bank.reg addr).val+(bank.reg len).val ≤ 2^w
      then some (.burst (bank.reg addr).val (bank.reg len).val) else none) = some ac at action
    split at action <;> try contradiction
    rename_i legal
    obtain rfl := Option.some.inj action
    change (if vs.length = (bank.reg len).val then ((lib j).timedEval (mark j) N vs bits).map
      (fun z => (⟨pc,bank.reg⟩,z)) else none) = some (next,weight) at advance
    split at advance <;> try contradiction
    rename_i length
    obtain ⟨z,he,eq⟩ := Option.map_eq_some_iff.mp advance
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨n,hn,sign,u,native,rfl⟩ := ((lib j).timedEval_iff ..).mp he
    have range : (bank.reg addr).val+vs.length ≤ 2^w := length.symm ▸ legal
    have ticks : tick.val+vs.length ≤ 2^w := length.symm ▸ time
    obtain ⟨t,b,ht,run,wr,cb,fr⟩ := private_callback P lib mark last sg j addr len pc work meter
      (bank.reg addr) (bank.reg len) tick win.cap (congrFun clock (.isa (.reg addr))) (congrFun clock (.isa (.reg len)))
      (congrFun clock .stamp) (congrFun clock .maxBurst) ⟨cap,legal⟩ (length ▸ free) vs length native hn suffix
    have eqSlots := TeamEventRecords.burst_slots (bank.reg addr) tick vs bits (TeamPrivateCall.sign sign) range ticks
    rw [length] at eqSlots
    rw [eqSlots] at wr
    have init := collect_budget w m g N (bank.reg len).val
    simp only [eventBits,List.append_assoc,signBit_sign,TeamTranscript.Action.extra]
    refine ⟨t,b,?_,by simpa only [List.append_assoc] using run,wr,cb.trans clock,fr⟩
    rw [length] at ht
    omega

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteTimedEvent
section


/-! # One full timed native RAM instruction on the installed physical site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP RAMTape BurstRAM TeamPrivateFragment
open RAMSerialization (WordRecord)
open TeamEventRecords (physicalSlots)


variable {Q Γ : Type} {w p r k a m g H : ℕ} {hw : 2 ≤ w+1}
local notation "FullBank" => Stacks (TeamClocked.Port (Layout.Port r k ((m+1)*g)))

/-- The true guarded RAM fetch, its actual native callback, and its timestamp reset
form one replay at the physical site. All burst and private choices occur exactly in
the native event's bit string. -/
theorem event_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (mark : Fin a → Γ)
    (N : ℕ) (pub : Fin k → Word w) (last : Bool) (s next : TeamOpcode.State w p r) (c : Window w)
    (sg : Option Bool) (e : TeamRAM.Event w) (rs : List (WordRecord (w+1))) (base : FullBank) (rest : List Bool)
    (safe : c.Safe) (fits : c.Fits e.action.extra) (cap : e.action.extra ≤ c.cap.val)
    (act : (P.fetch pub (fun j => (lib j).timedEval (mark j) N) s).action = some e.action)
    (go : (P.fetch pub (fun j => (lib j).timedEval (mark j) N) s).advance e.choices e.old = some (next,e.sign))
    (clock : base ∘ loopPort ∘ Port.clock = c.bank pub s) (ready : Work.Ready hw H rs (base ∘ loopPort))
    (meter : MeterReady base N) (space : rs.length+2*c.block.val ≤ 4*H) :
    ∃ t out, t ≤ instructionBudget w m g (N+1) e.action.extra + TimedBudget.meterCoefficient m g*(N+1+e.action.extra*w) ∧
      StackRuns (replay (code P lib mark)) t (loopLabel last (.clock sg (.enter s.pc)),eventBits e++rest) base
        (loopLabel last (.clock (Loop.times sg (signBit e.sign)) (.enter next.pc)),rest) out ∧
      Work.Ready hw H (rs++physicalSlots (c.elapsed.val+1) e) (out ∘ loopPort) ∧
      out ∘ loopPort ∘ Port.clock = (c.charge e.action.extra).bank pub next ∧
      (rs++physicalSlots (c.elapsed.val+1) e).length + 2*(c.charge e.action.extra).block.val ≤ 4*H ∧
      Framed base out := by
  let M : TeamOpcode.Macros w a := fun j => (lib j).timedEval (mark j) N
  let prep := TeamOpcode.prepare P pub s
  let win := c.charge e.action.extra
  let tick := c.first
  let cb := win.callbackBank pub prep.2.reg tick
  let mid := installStacks Port.clock (base ∘ loopPort (m:=m) (g:=g)) cb
  let full := installStacks loopPort base mid
  have cr := charged_result P pub M s c e act cap fits
  obtain ⟨n,hn,guard⟩ := regular_clock P lib mark sg pub s c.block c.global c.elapsed c.cap safe (base ∘ loopPort)
    clock (eventBits e++rest)
  rw [cr] at guard
  have staged := regular_lift P lib mark last base guard
  have back : full ∘ loopPort = mid := loop_install base mid
  have cm : (full ∘ loopPort) ∘ Port.clock = cb := by
    rw [back]; exact funext fun u => installStacks_at (fun _ _ he => Port.clock.inj he) ..
  have frame := framed_install base mid
  have wr : Work.Ready hw H rs (full ∘ loopPort) := back ▸ ready.installClock cb
  rw [← TeamOpcode.prepare_action] at act go
  have first := c.first_val safe fits
  obtain ⟨hblock,_,htime,_⟩ := c.charged_values e.action.extra safe fits
  have tickBound : tick.val+e.action.extra ≤ 2^w := by
    have he := (c.charge e.action.extra).elapsed.isLt
    change c.first.val + _ ≤ _; rw [first]; omega
  have count := old_length_le _ _ _ act go
  have room := fits.1
  obtain ⟨t,b,ht,call,hr,cbank,fr⟩ := callback_run P lib mark N last sg prep.1 prep.2 e next win tick pub
    wr (frame.meter meter) cm act go cap tickBound (by omega) rest
  let clean := Function.update (b ∘ loopPort (m:=m) (g:=g)) (.clock .stamp) []
  let out := installStacks loopPort b clean
  have hc : out ∘ loopPort = clean := loop_install b clean
  have reset := regular_lift P lib mark last b
    (regular_reset P lib mark (Loop.times sg (signBit e.sign)) next.pc (b ∘ loopPort) rest)
  have tickLen : ((b ∘ loopPort) (.clock .stamp)).length = w :=
    (congrArg List.length (congrFun cbank .stamp)).trans (BurstRAM.length_wordBits _)
  rw [tickLen] at reset
  rw [show tick.val = c.elapsed.val+1 from first] at hr
  refine ⟨_,out,?_,(staged.trans call).trans reset,hc ▸ hr.reset,?_,?_,frame.trans (fr.trans (framed_install b clean))⟩
  · unfold instructionBudget
    omega
  · change (out ∘ loopPort) ∘ Port.clock = _
    rw [hc]
    exact reset_clock win pub next tick (b ∘ loopPort) cbank
  · rw [List.length_append,hblock]
    have hlen := slots_length_le (c.elapsed.val+1) e
    omega

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteTimedChunk
section


/-! # Exact full-loop replay of the timed site on every physical choice supply -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP RAMTape BurstRAM TeamPrivateFragment TeamSiteEvents TeamSiteChoices SupplyRun
open RAMSerialization (WordRecord)
variable {Q Γ : Type} {w p r k a m g H : ℕ} {hw : 2 ≤ w+1}
local notation "FullBank" => Stacks (TeamClocked.Port (Layout.Port r k ((m+1)*g)))

/-- Every typed charged chunk executes on the installed time-limited physical processor.
The restored template suffices for the next burst, even after a zero-weight timeout. -/
theorem chunk_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (mark : Fin a → Γ)
    (N : ℕ) (pub : Fin k → Word w) (last : Bool) {s z : TeamOpcode.State w p r} {c fin : Window w}
    {es : List (TeamRAM.Event w)} (chunk : Chunk (P.fetch pub (fun j => (lib j).timedEval (mark j) N)) s c es z fin)
    (sg : Option Bool) (rs : List (WordRecord (w+1))) (base : FullBank) (rest : List Bool)
    (safe : c.Safe) (clock : base ∘ loopPort ∘ Port.clock = c.bank pub s) (ready : Work.Ready hw H rs (base ∘ loopPort))
    (meter : MeterReady base N) (space : rs.length+2*c.block.val ≤ 4*H) :
    ∃ t out, t ≤ Work.chunkBudget w m g (N+1) es + TimedBudget.calls (TimedBudget.meterCoefficient m g) N es ∧
      StackRuns (replay (code P lib mark)) t (loopLabel last (.clock sg (.enter s.pc)),chunkBits es++rest) base
        (loopLabel last (.clock (chunkSign sg es) (.enter z.pc)),rest) out ∧
      Work.Ready hw H (rs++chunkSlots (c.elapsed.val+1) es) (out ∘ loopPort) ∧
      out ∘ loopPort ∘ Port.clock = fin.bank pub z ∧
      (rs++chunkSlots (c.elapsed.val+1) es).length+2*fin.block.val ≤ 4*H ∧ Framed base out := by
  induction chunk generalizing sg rs base with
  | nil =>
    refine ⟨0,base,by simp [TimedBudget.calls],.nil ..,?_,clock,?_,Framed.refl base⟩ <;>
      simpa only [chunkSlots,TeamEventRecords.historySlots,List.append_nil]
  | @cons s c e next es z fin act go fits cap later ih =>
    obtain ⟨t,mid,ht,first,wr,cb,room,fr⟩ := event_run P lib mark N pub last s next c sg e rs base
      (chunkBits es++rest) safe fits cap act go clock ready meter space
    obtain ⟨_,_,time,hs⟩ := c.charged_values e.action.extra safe fits
    obtain ⟨u,out,hu,path,wr',cb',room',fr'⟩ := ih (Loop.times sg (signBit e.sign)) _ mid hs cb wr (fr.meter meter) room
    have stamp : (c.charge e.action.extra).elapsed.val+1 = c.elapsed.val+1+(1+e.action.extra) := by omega
    refine ⟨t+u,out,?_,?_,?_,cb',?_,fr.trans fr'⟩
    · simp only [Work.chunkBudget_cons,TimedBudget.calls,List.map_cons,List.sum_cons] at hu ⊢
      omega
    · simpa only [chunkBits,List.flatMap_cons,List.append_assoc,chunkSign,List.foldl_cons] using first.trans path
    · simpa only [chunkSlots,TeamEventRecords.historySlots,stamp,List.append_assoc] using wr'
    · simpa only [chunkSlots,TeamEventRecords.historySlots,stamp,List.append_assoc] using room'

/-- A complete accepting or deferred native chunk reaches precisely the designated
physical local close with its canonical final bank, at the timed-site budget. -/
theorem close_complete (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (mark : Fin a → Γ) (N : ℕ) (last : Bool)
    {s z : TeamOpcode.State w p r} {c fin : Window w} {es : List (TeamRAM.Event w)}
    (chunk : Chunk (P.fetch pub (fun j => (lib j).timedEval (mark j) N)) s c es z fin)
    (live : Option (Fin p)) (closed : Closed P pub z fin live)
    (sg : Option Bool) (rs : List (WordRecord (w+1))) (base : FullBank) (rest : List Bool)
    (safe : c.Safe) (clock : base ∘ loopPort ∘ Port.clock = c.bank pub s) (ready : Work.Ready hw H rs (base ∘ loopPort))
    (meter : MeterReady base N) (space : rs.length+2*c.block.val ≤ 4*H) :
    ∃ t out, t ≤ TimedBudget.body m g (TimedBudget.meterCoefficient m g) N es ∧
      StackRuns (replay (code P lib mark)) t (loopLabel last (.clock sg (.enter s.pc)),chunkBits es++rest) base
        (loopLabel last (.close (chunkSign sg es) live),rest) out ∧
      Work.Ready hw H (rs++chunkSlots (c.elapsed.val+1) es) (out ∘ loopPort) ∧
      out ∘ loopPort ∘ Port.clock = fin.bank pub z ∧ Framed base out := by
  obtain ⟨t,mid,ht,run,wr,cb,_,fr⟩ := chunk_run P lib mark N pub last chunk sg rs base rest safe clock ready meter space
  let sup : Supply := fun _ => false
  have hfin := (chunk.clock safe).2.2.1
  rcases closed with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · obtain ⟨u,q,b,hu,endRun,qeq,beq⟩ := stop_run P lib mark pub N z fin sup .accepted (.accept h) last
      (chunkSign sg es) _ mid rest hfin cb wr
    have same := beq (by decide)
    subst b
    change q = _ at qeq
    subst q
    refine ⟨t+u,mid,?_,run.trans endRun,wr,cb,fr⟩
    unfold TimedBudget.body Processor.Row.nativeCost; omega
  · obtain ⟨u,q,b,hu,endRun,qeq,beq⟩ := stop_run P lib mark pub N z fin sup .handoff (.handoff h) last
      (chunkSign sg es) _ mid rest hfin cb wr
    have same := beq (by decide)
    subst b
    change q = _ at qeq
    subst q
    refine ⟨t+u,mid,?_,run.trans endRun,wr,cb,fr⟩
    unfold TimedBudget.body Processor.Row.nativeCost; omega

/-- On every branch supply, the true processor has a complete finite block path.
No termination assumption is made on the unmetered private program. Accepted and
deferred paths expose the actual canonical records and registers; rejection reaches
the genuine pre-sort zero terminal. -/
theorem supplied_run (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (mark : Fin a → Γ) (hm : ∀ j, (lib j).alphabet.blank ≠ mark j)
    (N : ℕ) (last : Bool) (s : TeamOpcode.State w p r) (c : Window w) (u : Supply)
    (sg : Option Bool) (rs : List (WordRecord (w+1))) (base : FullBank) (suffix : List Bool)
    (safe : c.Safe) (clock : base ∘ loopPort ∘ Port.clock = c.bank pub s) (ready : Work.Ready hw H rs (base ∘ loopPort))
    (meter : MeterReady base N) (space : rs.length+2*c.block.val ≤ 4*H) :
    ∃ es z fin v, Chunk (P.fetch pub (fun j => (lib j).timedEval (mark j) N)) s c es z fin ∧
      Prefix u (chunkBits es) ∧ SupplyRun.Run P pub (fun j => TimedSupply.shadow N (lib j)) (N+1)
        z fin (drop u (chunkBits es).length) [] z fin v ∧
      ∃ t q out, t ≤ TimedBudget.body m g (TimedBudget.meterCoefficient m g) N es ∧
        StackRuns (replay (code P lib mark)) t (loopLabel last (.clock sg (.enter s.pc)),chunkBits es++suffix) base
          (q,suffix) out ∧ outcome P lib mark last (chunkSign sg es) z.pc q v ∧ (v ≠ .reject →
        Work.Ready hw H (rs++chunkSlots (c.elapsed.val+1) es) (out ∘ loopPort) ∧
        out ∘ loopPort ∘ Port.clock = fin.bank pub z ∧ Framed base out) := by
  obtain ⟨es,z,fin,v,ch,pre,h⟩ := TimedSupply.exists_history P pub lib mark hm N s c u safe
  obtain ⟨t,mid,ht,run,wr,cb,_,fr⟩ := chunk_run P lib mark N pub last ch sg rs base suffix safe clock ready meter space
  obtain ⟨u',q,out,hu,endRun,ok,eq⟩ := stop_run P lib mark pub N z fin _ v h last (chunkSign sg es) _ mid suffix
    (ch.clock safe).2.2.1 cb wr
  refine ⟨es,z,fin,v,ch,pre,h,t+u',q,out,?_,run.trans endRun,ok,fun hgood => eq hgood ▸ ⟨wr,cb,fr⟩⟩
  unfold TimedBudget.body Processor.Row.nativeCost; omega

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteTimedRowModel
section


/-! # Reading a true timed RAM certificate from a physical site terminal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor.Row

open VPVNP RAMTape BurstRAM TeamPrivateFragment TeamTapeHandoff TeamSiteChoices TeamSiteEvents
open TeamContraction.Replay (leaves mem_leaves_iff)
variable {Q Γ : Type} {p r k a m g n d e w : ℕ} {P : TeamOpcode.Program p r k a}
variable {lib : Fin a → Macro Q Γ m g} {mark : Fin a → Γ}
/-- The parsed site context uses the ordinary physical port layout widened by the trusted timer tape. -/
abbrev Site (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (mark : Fin a → Γ) (n d e w : ℕ) :=
  Processor.Row.Context P (fun j => extend (lib j) (mark j)) n d e w

variable (X : Site P lib mark n d e w)

/-- The genuine unmasked sorter terminal, including valid zero-weight rows. -/
def Checked (q : Label P Q m g) (sg : Option Bool) : Prop :=
  ∃ z, q = .site (.sort sg (some z)) ∧ TeamTapeInputRoute.Verify.processor.body.code z = .halt true

/-- The physical prelude and whole row start at the bank with its trusted native template.
The enclosing source clock has already charged its generation. -/
def Model (bits : List Bool) (sg : Option Bool) (pass : Prop) (T : ℕ) : Prop :=
  ∃ t < T, ∃ q out b, StackRuns (replay (code P lib mark)) t (.site Processor.start,bits)
    (TrustedClock.installed Layout.input X.raw) (q,[]) out ∧ code P lib mark q = .halt b ∧
    (b = true ↔ pass ∧ sg.isSome = true) ∧
    (∀ z, Checked q z ↔ pass ∧ z = sg) ∧ (b = true → negative P q = sg.getD false)

/-- The clock envelope includes the actual timed reset cost for each call. -/
noncomputable def budget (N : ℕ) (es : List (TeamRAM.Event w)) : ℕ :=
  X.cost (TimedBudget.body m g (TimedBudget.meterCoefficient m g) N es) es

/-- A chronological row with the genuine metered native semantics. -/
abbrev Endpoint (N : ℕ) (es : List (TeamRAM.Event w)) (out : Frame w r) : Prop :=
  EndpointRow P X.pub (fun j => (lib j).timedEval (mark j) N) X.block X.limit X.cap X.frame es out

/-- A row certifies the exact branch string after validating its transmitted
frame and all occupied sorter lanes. -/
def certified (N : ℕ) (bits : List Bool) (sg : Option Bool) : Prop :=
  ∃ es out, Endpoint X N es out ∧ X.guard out = true ∧ X.sorted es ∧ bits = chunkBits es ∧ chunkSign (some false) es = sg

/-- All accepted timed rows reach their exact physical terminal. -/
def forward (N : ℕ) : Prop := ∀ es out, Endpoint X N es out →
  Model X (chunkBits es) (chunkSign (some false) es) (X.guard out = true ∧ X.sorted es) (budget X N es)

/-- Every physical supply gives a rejected row or the checked run of a timed native endpoint. -/
def supplied (N : ℕ) : Prop := ∀ u : Supply,
  (∃ bits sg T, Prefix u bits ∧ Model X bits sg False T) ∨
  ∃ es out, Prefix u (chunkBits es) ∧ Endpoint X N es out ∧
    Model X (chunkBits es) (chunkSign (some false) es) (X.guard out = true ∧ X.sorted es) (budget X N es)

/-- The elapsed clock of an unmasked checked timed row. -/
def checkedRun (T : ℕ) (bits : List Bool) (sg : Option Bool) : Prop :=
  ∃ t < T, ∃ q bank, StackRuns (replay (code P lib mark)) t (.site Processor.start,bits)
    (TrustedClock.installed Layout.input X.raw) (q,[]) bank ∧ Checked q sg

theorem checked_halt {q : Label P Q m g} {sg : Option Bool} (h : Checked q sg) :
    code P lib mark q = .halt sg.isSome ∧ negative P q = sg.getD false := by
  obtain ⟨z,rfl,row⟩ := h
  have old := Processor.Row.checked_halt (lib:=fun j => extend (lib j) (mark j))
    (q:=Processor.Label.sort (P:=P) (Q:=Q) (m:=m+1) (g:=g) sg (some z)) ⟨z,rfl,row⟩
  change (Processor.code P _ (.sort sg (some z))).rename TeamClocked.Port.user Label.site = _ ∧ _
  rw [old.1]
  exact ⟨rfl,rfl⟩

private theorem compare {u : Supply} {bits bs : List Bool} {weight : Option Bool} {pass : Prop} {T t : ℕ}
    (h : Model X bs weight pass T) (hbits : Prefix u bits) (hbs : Prefix u bs)
    {q bank b} (run : StackRuns (replay (code P lib mark)) t (.site Processor.start,bits)
      (TrustedClock.installed Layout.input X.raw) (q,[]) bank) (halt : code P lib mark q = .halt b) :
    bits = bs ∧ (b = true ↔ pass ∧ weight.isSome = true) ∧
      (∀ z, Checked q z ↔ pass ∧ z = weight) ∧ (b = true → negative P q = weight.getD false) := by
  obtain ⟨t',_,q',bank',b',replay,terminal,accepted,checked,sign⟩ := h
  obtain ⟨spelling,_,rfl,_⟩ := TeamSiteWitness.prefix_unique u hbits hbs run replay halt terminal
  obtain rfl := StackOp.halt.inj (halt.symm.trans terminal)
  exact ⟨spelling,accepted,checked,sign⟩

theorem terminal {N : ℕ} (all : supplied X N) {bits : List Bool} {t q bank b}
    (run : StackRuns (replay (code P lib mark)) t (.site Processor.start,bits)
      (TrustedClock.installed Layout.input X.raw) (q,[]) bank) (halt : code P lib mark q = .halt b) :
    (b = true → certified X N bits (some (negative P q))) ∧ (∀ sg, Checked q sg → certified X N bits sg) := by
  let u := TeamSiteChoices.extend bits
  have hb : Prefix u bits := prefix_extend _
  rcases all u with ⟨bs,weight,T,pre,model⟩ | ⟨es,out,pre,row,model⟩
  · obtain ⟨_,accept,check,_⟩ := compare X model hb pre run halt
    exact ⟨fun h => ((accept.mp h).1).elim,fun sg h => (((check sg).mp h).1).elim⟩
  · obtain ⟨eq,accept,check,sign⟩ := compare X model hb pre run halt
    constructor
    · intro h
      obtain ⟨⟨guard,sort⟩,live⟩ := accept.mp h
      refine ⟨es,out,row,guard,sort,eq,?_⟩
      rw [sign h]
      cases eq : chunkSign (some false) es <;> simp_all
    · intro sg h
      obtain ⟨⟨guard,sort⟩,weight⟩ := (check sg).mp h
      exact ⟨es,out,row,guard,sort,eq,weight.symm⟩

/-- True finite leaves coincide with certified chronological spellings and their
nonzero signs at any clock covering the admitted rows. -/
theorem leaf_iff {N T : ℕ} (emit : forward X N) (all : supplied X N)
    (clock : ∀ es out, Endpoint X N es out → budget X N es ≤ T) (bits : List Bool) (z : Bool) :
    (bits,z) ∈ leaves (code P lib mark) (negative P) T (.site Processor.start) (TrustedClock.installed Layout.input X.raw) ↔
      certified X N bits (some z) := by
  rw [mem_leaves_iff]
  constructor
  · rintro ⟨t,_,q,b,run,halt,sg⟩
    exact sg ▸ (terminal X all run halt).1 rfl
  · rintro ⟨es,out,row,guard,sort,rfl,sg⟩
    obtain ⟨t,ht,q,b,ok,run,halt,valid,_,sign⟩ := emit es out row
    have yes := valid.mpr ⟨⟨guard,sort⟩,sg ▸ rfl⟩
    exact ⟨t,ht.trans_le (clock es out row),q,b,run,yes ▸ halt,(sign yes).trans (by rw [sg]; rfl)⟩

/-- Unmasked physical checks also retain zero-weight native paths. -/
theorem checked_iff {N T : ℕ} (emit : forward X N) (all : supplied X N)
    (clock : ∀ es out, Endpoint X N es out → budget X N es ≤ T) (bits : List Bool) (sg : Option Bool) :
    checkedRun X T bits sg ↔ certified X N bits sg := by
  constructor
  · rintro ⟨t,_,q,b,run,check⟩
    exact (terminal X all run (checked_halt (lib:=lib) (mark:=mark) check).1).2 sg check
  · rintro ⟨es,out,row,guard,sort,rfl,rfl⟩
    obtain ⟨t,ht,q,b,_,run,_,_,check,_⟩ := emit es out row
    exact ⟨t,ht.trans_le (clock es out row),q,b,run,(check _).mpr ⟨⟨guard,sort⟩,rfl⟩⟩

end TeamSite.TimedProcessor.Row

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteTimedPostlude
section


/-! # Transport of the physical frame checks and sorter after a timed RAM block -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP RAMTape BurstRAM TeamPrivateFragment TrustedClock


variable {Q Γ : Type} {p r k a m g : ℕ}
variable (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (mark : Fin a → Γ)
local notation "old" => Processor.code P (fun j => extend (lib j) (mark j))
local notation "Full" => Stacks (TeamClocked.Port (Layout.Port r k ((m+1)*g)))

/-- Every processor phase reachable after the RAM exits to its outgoing frame. -/
def postlude : Processor.Label P Q (m+1) g → Prop
  | .block (.loop _ (.close ..)) | .block (.finish ..) | .block (.done _) | .block .invalid |
    .close .. | .sort .. | .reject => True
  | _ => False

private theorem finish_post (sg : Option Bool) (ok : Bool) :
    postlude (m:=m) (g:=g) P (.block (Endpoint.finishLabel (Q:=Q) sg ok)) := by
  cases ok <;> trivial

theorem post_step (q : Processor.Label P Q (m+1) g) (post : postlude P q) :
    successors (postlude P) (old q) := by
  cases q with
  | block ep =>
    cases ep with
    | loop last x => cases x <;> first | contradiction | trivial
    | finish sg x =>
      rw [Processor.code,successor_rename] <;> try (intro z eq; cases eq)
      cases x <;> simp only [Endpoint.code] <;> first | apply finish_post | exact all_successors _ _ (fun _ => by trivial) _
    | done | invalid => trivial
    | startup => contradiction
  | close sg x =>
    apply all_successors
    rintro (_|_) <;> trivial
  | sort sg x => apply all_successors; intro; trivial
  | reject => trivial
  | _ => contradiction

theorem replay_successors {K S : Type} (good : S → Prop) (op : StackOp K S) (bits : List Bool)
    (h : successors good op) :
    successors (fun z : S × List Bool => good z.1)
      (match op with
       | .choose l r => match bits with | [] => .halt false | b::bs => .goto ((if b then r else l),bs)
       | instr => instr.rename id (fun s => (s,bits))) := by
  cases op <;> first | exact h | (cases bits with | nil => trivial | cons b bs => cases b <;> first | exact h.1 | exact h.2)

/-- The real frame comparison, record closure and both virtual sort lanes can run
unchanged after a native timeout. The enclosing template and clock are preserved. -/
theorem postlude_run {t q bits s q' rest s'} (path : StackRuns (replay old) t (q,bits) s (q',rest) s')
    (start : postlude P q) (outer : Full) :
    StackRuns (replay (code P lib mark)) t (.site q,bits) (installStacks TeamClocked.Port.user outer s)
      (.site q',rest) (installStacks TeamClocked.Port.user outer s') := by
  let ports := TeamClocked.Port.user (K := Layout.Port r k ((m+1)*g))
  have inj : Function.Injective ports := fun _ _ => TeamClocked.Port.user.inj
  let labels := fun z : Processor.Label P Q (m+1) g × List Bool => (Label.site (m:=m) z.1,z.2)
  have all {t : ℕ} {z z' : Processor.Label P Q (m+1) g × List Bool} {b b'}
      (run : StackRuns (replay old) t z b z' b') (late : postlude P z.1) :
      StackRuns (replay (code P lib mark)) t (labels z) (installStacks ports outer b)
        (labels z') (installStacks ports outer b') := by
    induction run with
    | nil => exact .nil ..
    | @cons z b u v z' b' t step tail ih =>
      have nxt := step_next step (replay_successors (postlude P) (old z.1) z.2 (post_step P lib mark z.1 late))
      apply StackRuns.cons _ (ih nxt)
      apply step_lift_row step ports inj labels outer
      obtain ⟨q,bs⟩ := z
      have row := site_row P lib mark q fun last sg j pc eq => by subst q; exact late
      dsimp only [labels]
      rw [replay,row,replay]
      cases h : old q <;> simp only [StackOp.rename,Function.comp_def,id_eq,ports]
      cases bs <;> simp; split <;> rfl
  exact all path start

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteTimedRowBudget
section


/-! # Uniform clock for the installed timed endpoint and sorter row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor.Row

open VPVNP RAMTape BurstRAM TeamTapeHandoff Filter
variable {Q Γ : Type} {p r k a m g n d e w : ℕ} {P : TeamOpcode.Program p r k a}
variable {lib : Fin a → Macro Q Γ m g} {mark : Fin a → Γ}

/-- Each real timed endpoint respects the same local logical charge, including
a halted predecessor whose row is empty. -/
theorem charge_le (X : Site P lib mark n d e w) (N : ℕ) {es : List (TeamRAM.Event w)} {out : Frame w r}
    (row : Endpoint X N es out) : TeamTapeHandoff.cost es ≤ X.block.val := by
  change EndpointRow P X.pub _ X.block X.limit X.cap X.frame es out at row
  cases hf : X.frame with
  | accepted elapsed =>
    rw [hf] at row
    obtain ⟨rfl,_,_⟩ := row
    exact Nat.zero_le _
  | live pc regs elapsed =>
    rw [hf] at row
    obtain ⟨safe,pc,z,fin,_,chunk,_⟩ := row
    exact (chunk.clock (X.windowSafe elapsed safe)).1

/-- The actual complete physical row fits the remaining source clock after
the fixed input-measured private timer has been constructed. -/
theorem eventually_budget (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (mark : Fin a → Γ) :
    ∀ᶠ n : ℕ in atTop, ∀ {d e w : ℕ} (X : Site P lib mark n d e w) (dataLength : ℕ),
      X.block.val ≤ n → 2+e+d ≤ n → dataLength ≤ n →
      X.preludeTicks ≤ Processor.Budget.inputCost n w (2^e) dataLength + Processor.Budget.prefixCost r k w X.last →
      ∀ es out, Endpoint X (n^25) es out → budget X (n^25) es ≤ n^36-TeamClocked.prepSteps 25 n := by
  filter_upwards [TimedBudget.eventually_row r k m g (TimedBudget.meterCoefficient m g)] with n bound
  intro d e w X dataLength block dim data pre es out row
  have cost := (charge_le X _ row).trans block
  have step := bound es (X.slots es).length X.last X.hw X.hB dim data cost
  have total := X.cost_le_total dataLength pre (TimedBudget.body m g (TimedBudget.meterCoefficient m g) (n^25) es) es
  change budget X (n^25) es ≤ _ at total
  omega

end TeamSite.TimedProcessor.Row

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteTimedRowStart
section


/-! # Actual trusted-clock row startup on every predecessor frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor.Row

open VPVNP RAMTape RAMTape.PublicExprMachine BurstRAM TeamLocalClock TeamPrivateFragment TeamTapeHandoff
variable {Q Γ : Type} {p r k a m g n d e w : ℕ} {P : TeamOpcode.Program p r k a}
variable {lib : Fin a → Macro Q Γ m g} {mark : Fin a → Γ}
variable (X : Site P lib mark n d e w)
local notation "old" => Processor.code P (fun j => extend (lib j) (mark j))
local notation "initial" => TrustedClock.installed (Layout.input (r:=r) (k:=k) (d:=(m+1)*g)) X.raw
local notation "result" => Startup.result p X.frame X.limit
local notation "decoded" => Startup.decoded X.pub X.frame X.block (Startup.remaining p X.frame X.limit) X.cap []

/-- The physically installed ordinary site after the incoming frame is decoded. -/
noncomputable def decodedSite :=
  installStacks Processor.endpoint X.base (installStacks Endpoint.startup (X.base ∘ Processor.endpoint) decoded)

/-- The installed trusted timer and the physically decoded incoming frame. -/
noncomputable def startBank := installStacks TeamClocked.Port.user initial (decodedSite X)

/-- The deterministic prefix up to the decoded predecessor, just before the
ordinary and timed machines leave startup. No private callback can occur here. -/
theorem decoded_before :
    ∃ t ≤ X.preludeTicks+Startup.budget r w,
      StackRuns old t Processor.start (StackCompiler.labeledInput Layout.input X.raw)
        (.block (.startup X.last (.done result))) (decodedSite X) := by
  let lib' := fun j => extend (lib j) (mark j)
  obtain ⟨t,ht,run⟩ := Startup.run p X.fits X.pub X.frame X.block X.limit X.cap []
  rw [List.append_nil] at run
  let base := X.base ∘ Processor.endpoint
  have hr := run.lift Endpoint.startup Endpoint.startup_injective (Endpoint.Label.startup (P:=P) X.last) base
    (target:=Endpoint.code P lib') (by intro q h; cases q with | done res => cases res <;> contradiction | _ => rfl)
  rw [installStacks_eq Endpoint.startup_injective base _ (congrFun X.startup)] at hr
  have hp := hr.lift Processor.endpoint Processor.endpoint_injective Processor.Label.block X.base (target:=old)
    (by intro q h; cases q <;> first | rfl | simp [Endpoint.code] at h)
  rw [installStacks_eq Processor.endpoint_injective X.base base (fun _ => rfl)] at hp
  exact ⟨_,by omega,X.prelude.trans hp⟩

/-- The ordinary and metered tables have the same deterministic execution up to the
decoded incoming frame. Only the metered table carries the trusted template. -/
theorem decoded_start (bits : List Bool) :
    ∃ t ≤ X.preludeTicks+Startup.budget r w+1,
      StackRuns (replay old) t (Processor.start,bits) (StackCompiler.labeledInput Layout.input X.raw)
        (.block (Endpoint.afterStartup X.last result),bits) (decodedSite X) ∧
      StackRuns (replay (code P lib mark)) t (.site Processor.start,bits) initial
        (.site (.block (Endpoint.afterStartup X.last result)),bits) (startBank X) := by
  obtain ⟨t,ht,oldPrefix⟩ := decoded_before X
  have earlier : ¬ TrustedClock.afterStartup P (.block (.startup X.last (.done result)) : Processor.Label P Q (m+1) g) :=
    not_false
  have newPrefix := prelude_run P lib mark X.raw oldPrefix earlier
  have lastOld : StackRuns old 1 (.block (.startup X.last (.done result))) (decodedSite X)
      (.block (Endpoint.afterStartup X.last result)) (decodedSite X) := .cons (.goto rfl) (.nil ..)
  have lastNew : StackRuns (code P lib mark) 1 (.site (.block (.startup X.last (.done result)))) (startBank X)
      (.site (.block (Endpoint.afterStartup X.last result))) (startBank X) := .cons (.goto rfl) (.nil ..)
  exact ⟨_,by omega,replay_segment (oldPrefix.trans lastOld) bits,replay_segment (newPrefix.trans lastNew) bits⟩

/-- Out-of-range predecessor counters and clocks reject at the actual invalid label. -/
theorem invalid_startup (bad : result = .reject) : ∃ T, Model X [] none False T := by
  obtain ⟨t,_,_,run⟩ := decoded_start X []
  rw [bad] at run
  exact ⟨t+1,t,by omega,_,_,false,run,rfl,by simp,fun z => by simp [Checked,Endpoint.afterStartup],by simp⟩

/-- A genuine live predecessor installs its true clock and registers in the
same work bank as the initialized time-zero records. -/
theorem start_live (s : TeamOpcode.State w p r) (elapsed : Word w)
    (frame : X.frame = .live (packed w s.pc.val) s.reg elapsed) (safe : elapsed ≤ X.limit)
    (bits : List Bool) :
    ∃ t ≤ X.preludeTicks+Startup.budget r w+1,
      StackRuns (replay (code P lib mark)) t (.site Processor.start,bits) initial
        (loopLabel X.last (.clock (some false) (.enter s.pc)),bits) (startBank X) ∧
      startBank X ∘ loopPort = X.loopBank s elapsed ∧ MeterReady (startBank X) (X.raw.length^25) := by
  obtain ⟨t,ht,_,run⟩ := decoded_start X bits
  have hv : (packed w s.pc.val).val = s.pc.val := packed_val (lt_of_lt_of_le s.pc.isLt X.fits)
  have hl : TeamLocalClockPC.lookup p s.pc.val = .live s.pc := by
    simpa only [hv] using TeamLocalClockPC.lookup_packed s.pc X.fits
  simp only [frame,Startup.result,Frame.elapsed,safe,ite_true,hv,hl] at run
  refine ⟨t,ht,run,?_,(installed_ready X.raw).install _⟩
  have hremaining : Startup.remaining p X.frame X.limit = packed w (X.limit.val-elapsed.val) := by
    simp only [frame,Startup.remaining,hv,s.pc.isLt,safe,and_self,ite_true]
  have read (j : TeamSite.Port r k ((m+1)*g)) :
      startBank X (loopPort j) = installStacks Endpoint.startup (X.base ∘ Processor.endpoint) decoded (.site j) :=
    (installStacks_at (fun _ _ => TeamClocked.Port.user.inj) initial (decodedSite X) (Layout.site j)).trans
      (installStacks_at Processor.endpoint_injective X.base _ (.site j))
  have he := Endpoint.startup_site (X.base ∘ Processor.endpoint) X.pub s.pc (packed w s.pc.val) s.reg X.block
    (packed w (X.limit.val-elapsed.val)) elapsed X.cap []
  funext j
  rw [Function.comp_apply,read,hremaining,frame]
  exact congrFun he j

/-- A physical rejected chunk before sorting determines a zero terminal on its
complete consumed spelling, regardless of any earlier signed private result. -/
theorem rejected_loop_model (s z : TeamOpcode.State w p r) (elapsed : Word w)
    (frame : X.frame = .live (packed w s.pc.val) s.reg elapsed) (safe : elapsed ≤ X.limit)
    (bits : List Bool) (sg : Option Bool) {steps q out}
    (run : StackRuns (replay (code P lib mark)) steps
      (loopLabel X.last (.clock (some false) (.enter s.pc)),bits) (startBank X) (q,[]) out)
    (bad : outcome P lib mark X.last sg z.pc q .reject) : ∃ T, Model X bits none False T := by
  obtain ⟨t,_,pre,_,_⟩ := start_live X s elapsed frame safe bits
  obtain ⟨⟨q,rfl⟩,halt⟩ := bad
  exact ⟨t+steps+1,_,by omega,_,_,false,pre.trans run,halt,by simp,fun z => by simp [Checked],by simp⟩

end TeamSite.TimedProcessor.Row

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteTimedDictionary
section


/-! # Installing the timed row dictionary on the sewn physical words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP RAMTape BurstRAM UniversalMachine Filter TeamTapeHandoff
open TeamContraction TeamContraction.ProcessorSlots TeamSiteConsistency TeamSiteTraversal
open scoped Classical

variable {pc reg k routines m g : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → Macro Q Γ m g) (mark : Fin routines → Γ)
local notation "body" => code P lib mark
local notation "input" => Layout.input (r:=reg) (k:=k) (d:=(m+1)*g)

/-- The actual signed leaf set after the independent trusted startup has been
charged against the fixed source site clock. -/
noncomputable def installedLeaves (n : ℕ) (raw : List Bool) :=
  TeamContraction.Replay.leaves body (negative P) (n^36-TeamClocked.prepSteps 25 n)
    (.site Processor.start) (TrustedClock.installed input raw)

omit [Fintype Q] in
/-- A true processor row for any fixed interpreter on the RAM site geometry.
Its time-zero record base is the chronological address in the flattened input. -/
theorem installedContext (physical : UniversalMachine.Program) {R r w a d link e n : ℕ}
    (S : SiteData R r reg k w a) (fit : fitsWith physical reg k r w a R link n e) (hr : 0 < r)
    (geo : Geometry r n pc w S.block.val S.burst.val S.limit.val e) (hw : w+1 ≤ n)
    (hd : 2+e+Nat.clog 2 r ≤ n) (hL : TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ n)
    (u : Fin (R+1)) (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ)
    (links : Wires.Edge r reg w e (w+1) → Bool) (j : Fin r) (f : Frame w reg) :
    let G := wiringWith physical P S d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    ∀ own : ∀ j, (F.row j).length ≤ 3*S.block.val,
      let M := geo.setup hr P (S.publicWords u) (fun j => (lib j).timedEval (mark j) (n^25))
        ⟨P.base.entry,S.registers u⟩ (n^25) F.row own
      Reads (Wires.edgeEquiv links).1 M.first j f →
      ∃ X : Row.Site P lib mark n (Nat.clog 2 r) e w,
        RowInstalled S u j links f (List.ofFn (G.word pin ext links u j)) (F.row j)
          (TeamTapeInputEmit.rowStart F.row j) X := by
  intro G F own M received
  let stride := entryStride physical (w+1) n (prefixCapacity r k reg w n+1+a) R link
  have offset (j : Fin r) : j.val*stride = TeamTapeInputEmit.rowStart F.row j := by
    apply Eq.trans _ (processor_rowStart F j).symm
    apply congrArg (j.val * ·)
    let lit := entryLiteral physical (w+1) n (prefixCapacity r k reg w n+1+a)
    change 2*lit + R*link = (lit + ((R+1)-1)*link)+lit
    rw [Nat.add_sub_cancel,Nat.two_mul]; ac_rfl
  have ingressEq := (ingress_eq_iff (S.start P u) f links j).mpr received
  have room := row_input_size F.row M.header j
  rw [← offset j] at room
  have space : 2*(F.row j).length+2*S.block.val ≤ 4*2^e := by
    have := own j; have := geo.rowCapacity; omega
  obtain ⟨X,installed⟩ := siteRowContextWith physical P (fun j => extend (lib j) (mark j)) S d link n e fit
    (by have := geo.width; omega) geo.localSort (by omega) hw hL geo.sorter geo.pcs u j pin ext links
    ibase hbase starbase f ingressEq room space
  exact ⟨X,offset j ▸ installed⟩

/-- Installing the two complete physical row models supplies the timed local
dictionary on the same true wiring used by the integer contraction. -/
theorem eventually_installed_rows_of_models
    (allModels : ∀ {n d e w} (X : Row.Site P lib mark n d e w),
      Row.forward X (X.raw.length^25) ∧ Row.supplied X (X.raw.length^25))
    (physical : UniversalMachine.Program := machine P lib mark) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r w a d link e : ℕ) (S : SiteData R r reg k w a)
      (fit : fitsWith physical reg k r w a R link n e) (hr : 0 < r)
      (geo : Geometry r n pc w S.block.val S.burst.val S.limit.val e),
      w+1 ≤ n → 2+e+Nat.clog 2 r ≤ n →
      TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ n → S.block.val ≤ n →
      ∀ (u : Fin (R+1)) pin ext (ibase hbase starbase : ℕ),
        let G := wiringWith physical P S d link n e fit
        let F := G.processorFields u pin ext ibase hbase starbase
        ∀ own : ∀ j, (F.row j).length ≤ 3*S.block.val,
          let M := geo.setup hr P (S.publicWords u) (fun j => (lib j).timedEval (mark j) (n^25))
            ⟨P.base.entry,S.registers u⟩ (n^25) F.row own
          ∀ links j f, Reads (Wires.edgeEquiv links).1 M.first j f → ∀ (bits : List Bool) (sg : Option Bool),
            let raw := List.ofFn (G.word pin ext links u j)
            let observed := ∃ es out, EndpointRow M.program M.pub M.lib M.block M.limit M.cap f es out ∧
              Writes (Wires.edgeEquiv links).1 j out ∧ sorted M.width M.sorter M.input links j f es ∧
              bits = chunkBits es ∧ chunkSign (some false) es = sg
            ((∃ t < n^36-TeamClocked.prepSteps 25 n, ∃ q bank, StackRuns (TeamPrivateFragment.replay body) t
                (.site Processor.start,bits) (TrustedClock.installed input raw) (q,[]) bank ∧ Row.Checked q sg) ↔ observed) ∧
              (∀ z, sg = some z → ((bits,z) ∈ installedLeaves P lib mark n raw ↔ observed)) := by
  filter_upwards [Row.eventually_budget P lib mark] with n costs
  intro R r w a d link e S fit hr geo hw hd hL hH u pin ext ibase hbase starbase G F own M links j f received bits sg raw observed
  obtain ⟨X,installed⟩ := installedContext P lib mark physical S fit hr geo hw hd hL u pin ext
    ibase hbase starbase links j f own received
  have len : X.raw.length = n := installed.rawEq ▸ List.length_ofFn
  obtain ⟨emit,coverage⟩ := allModels X
  rw [len] at emit coverage
  have clock := costs X (F.row j).length (installed.blockEq ▸ hH) hd installed.dataWithin installed.prefix_le
  have rhs : Row.certified X (n^25) bits sg ↔ observed := by
    unfold Row.certified Row.Endpoint
    simp only [installed.pubEq,installed.blockEq,installed.limitEq,installed.capEq,installed.frameEq,
      installed.guard_iff,installed.sorted_iff F.row rfl rfl]
    rfl
  constructor
  · have h := Row.checked_iff X emit coverage clock bits sg
    unfold Row.checkedRun at h
    rw [installed.rawEq] at h
    exact h.trans rhs
  · rintro z rfl
    have h := Row.leaf_iff X emit coverage clock bits z
    rw [installed.rawEq] at h
    exact h.trans rhs

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteTimedRowCoverage
section


/-! # Complete timed processor coverage on arbitrary physical supplies -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor.Row

open VPVNP BurstRAM RAMTape TeamTapeHandoff TeamLocalClock TeamSiteChoices TeamSiteEvents SupplyRun
open RAMTape.PublicExprMachine
variable {Q Γ : Type} {p r k a m g n d e w : ℕ} {P : TeamOpcode.Program p r k a}
variable {lib : Fin a → Macro Q Γ m g} {mark : Fin a → Γ}
variable (X : Site P lib mark n d e w)
local notation "N" => X.raw.length^25

private theorem supplied_live (hm : ∀ j, (lib j).alphabet.blank ≠ mark j) (emit : forward X N)
    (u : Supply) (s : TeamOpcode.State w p r) (elapsed : Word w)
    (frame : X.frame = .live (packed w s.pc.val) s.reg elapsed) (safe : elapsed ≤ X.limit) :
    (∃ bits sg T, Prefix u bits ∧ Model X bits sg False T) ∨
    ∃ es out, Prefix u (chunkBits es) ∧ Endpoint X N es out ∧
      Model X (chunkBits es) (chunkSign (some false) es) (X.guard out = true ∧ X.sorted es) (budget X N es) := by
  obtain ⟨_,_,_,read,meter⟩ := start_live X s elapsed frame safe []
  let c := X.window elapsed
  have clock : (startBank X ∘ loopPort) ∘ Port.clock = c.bank X.pub s := by rw [read]; exact X.loopBank_clock ..
  have work : Work.Ready X.hw₂ (2^e) X.initial (startBank X ∘ loopPort) := by rw [read]; exact X.loopBank_work ..
  obtain ⟨es,z,fin,v,ch,pre,stop,t,q,out,_,run,ok,_⟩ := supplied_run P X.pub lib mark hm N X.last s c u
    (some false) X.initial (startBank X) [] (X.windowSafe elapsed safe) clock work meter X.space
  have finish (f : Frame w r) (cert : Endpoint X N es f) :
      (∃ bits sg T, Prefix u bits ∧ Model X bits sg False T) ∨
      ∃ es out, Prefix u (chunkBits es) ∧ Endpoint X N es out ∧
        Model X (chunkBits es) (chunkSign (some false) es) (X.guard out = true ∧ X.sorted es) (budget X N es) :=
    Or.inr ⟨es,f,pre,cert,emit es f cert⟩
  cases v with
  | accepted =>
    have guard : exit P X.pub z fin = .accepted := by cases stop; assumption
    have hb := noncallback_bank P X.pub z fin (fun _ => by simp [guard])
    apply finish (.accepted fin.elapsed)
    unfold Endpoint
    rw [frame]
    exact ⟨safe,s.pc,z,fin,rfl,ch,Or.inl ⟨Prod.ext guard hb,rfl⟩⟩
  | handoff =>
    have guard : exit P X.pub z fin = .handoff z.pc := by cases stop; assumption
    have hb := noncallback_bank P X.pub z fin (fun _ => by simp [guard])
    apply finish (.live (packed w z.pc.val) z.reg fin.elapsed)
    unfold Endpoint
    rw [frame]
    exact ⟨safe,s.pc,z,fin,rfl,ch,Or.inr ⟨Prod.ext guard hb,rfl⟩⟩
  | reject =>
    rw [List.append_nil] at run
    obtain ⟨T,model⟩ := rejected_loop_model X s z elapsed frame safe _ _ run ok
    exact Or.inl ⟨chunkBits es,none,T,pre,model⟩

/-- Genuine endpoint emission and the timed site on every branch supply together
cover malformed predecessors, invalid fetches, overlarge burst addresses and native
timeouts. -/
theorem supplied_of_forward (hm : ∀ j, (lib j).alphabet.blank ≠ mark j) (emit : forward X N) :
    supplied X N := by
  intro u
  have bad (h : Startup.result p X.frame X.limit = .reject) :
      ∃ bits sg T, Prefix u bits ∧ Model X bits sg False T := by
    obtain ⟨T,m⟩ := invalid_startup X h
    exact ⟨[],none,T,prefix_nil u,m⟩
  by_cases safe : X.frame.elapsed ≤ X.limit
  · cases frame : X.frame with
    | live word regs elapsed =>
      have ok : elapsed ≤ X.limit := by simpa only [frame,Frame.elapsed] using safe
      by_cases valid : word.val < p
      · let pc : Fin p := ⟨word.val,valid⟩
        have eq : packed w pc.val = word := Fin.ext (packed_val word.isLt)
        exact supplied_live X hm emit u ⟨pc,regs⟩ elapsed (by simpa only [eq] using frame) ok
      · apply Or.inl (bad ?_)
        simp [Startup.result,frame,Frame.elapsed,ok,(TeamLocalClockPC.lookup_reject_iff ..).mpr (Nat.le_of_not_gt valid)]
    | accepted elapsed =>
      have ok : elapsed ≤ X.limit := by simpa only [frame,Frame.elapsed] using safe
      have cert : Endpoint X N [] (.accepted elapsed) := by
        unfold Endpoint; rw [frame]; exact ⟨rfl,ok,rfl⟩
      exact Or.inr ⟨[],.accepted elapsed,prefix_nil _,cert,emit [] _ cert⟩
  · apply Or.inl (bad ?_)
    simp [Startup.result,safe]

end TeamSite.TimedProcessor.Row

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteTimedRowFinish
section


/-! # Checked physical closure and sorting of a native timed row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor.Row

open VPVNP RAMTape BurstRAM TeamLocalClock TeamPrivateFragment TeamTapeHandoff Layout
variable {Q Γ : Type} {p r k a m g n d e w : ℕ} {P : TeamOpcode.Program p r k a}
variable {lib : Fin a → Macro Q Γ m g} {mark : Fin a → Γ}
variable (X : Site P lib mark n d e w)
local notation "oldLib" => fun j => extend (lib j) (mark j)
local notation "initial" => TrustedClock.installed (Layout.input (r:=r) (k:=k) (d:=(m+1)*g)) X.raw
local notation "Full" => Stacks (TeamClocked.Port (Layout.Port r k ((m+1)*g)))

/-- Extending a real timed run through the physical sorter retains its actual sign,
including a valid row whose native private table returned zero. -/
theorem finish (es : List (TeamRAM.Event w)) (sg : Option Bool) (ok : Bool) (body : ℕ)
    {ticks : ℕ} {out : Full} (bound : ticks+1 ≤ X.preludeTicks+Processor.Budget.endpoint r w body)
    (path : StackRuns (replay (code P lib mark)) ticks (.site Processor.start,chunkBits es) initial
      (.site (.block (TeamSite.Endpoint.finishLabel sg ok)),[]) out)
    (route : Processor.RouteReady n X.fields X.primary X.secondary (out ∘ TeamClocked.Port.user))
    (buffered : RecordBuffer.Holds X.hw₂ (2^e) (X.slots es) (out ∘ TeamClocked.Port.user ∘ buffer)) :
    Model X (chunkBits es) sg (ok = true ∧ X.sorted es) (X.cost body es) := by
  cases ok with
  | false =>
    refine ⟨ticks,?_,_,_,false,path,rfl,by simp,fun z => by simp [Checked,TeamSite.Endpoint.finishLabel],by simp⟩
    unfold Processor.Row.Context.cost
    have pos : 0 < Processor.Budget.sort n d e w := by unfold Processor.Budget.sort; omega
    omega
  | true =>
    let view := out ∘ TeamClocked.Port.user
    have hb : RecordBuffer.Holds X.hw₂ (2^e) (X.rows es X.primary) (view ∘ buffer) := X.rows_primary es ▸ buffered
    obtain ⟨t,ht,q,b,sorted,go,unmasked,check,row⟩ := Processor.closeSort_replay P oldLib sg n X.hw₂ X.capacity
      X.fields X.primary X.secondary (X.rows es) (fun u h => by simp [Processor.Row.Context.rows,X.distinct u h])
      view route X.hd X.hw X.hB X.hL hb (Processor.Budget.sort n d e w) (by rfl)
    have run := postlude_run P lib mark ((Processor.endpoint_done P oldLib sg view []).trans (go [])) (by trivial) out
    rw [installStacks_eq (fun _ _ => TeamClocked.Port.user.inj) out view (fun _ => rfl)] at run
    have physical : code P lib mark (.site (.sort sg (some q))) = .halt (sorted && sg.isSome) := by
      change (Processor.code P _ _).rename _ _ = _
      rw [row]; rfl
    refine ⟨_,?_,_,_,_,path.trans run,physical,?_,?_,?_⟩
    · change t < Processor.Budget.sort n d e w+Processor.Budget.close w (2^e) (X.rows es X.primary).length at ht
      rw [X.rows_primary] at ht
      unfold Processor.Row.Context.cost; omega
    · simp only [Bool.and_eq_true_iff,true_and,Processor.Row.Context.sorted]
      exact and_congr_left (fun _ => check)
    · intro z
      constructor
      · rintro ⟨st,e,yes⟩
        obtain ⟨rfl,h⟩ := Processor.Label.sort.inj (Label.site.inj e)
        obtain rfl := Option.some.inj h
        exact ⟨⟨rfl,check.mp (StackOp.halt.inj (unmasked.symm.trans yes))⟩,rfl⟩
      · rintro ⟨⟨_,good⟩,rfl⟩
        exact ⟨q,rfl,check.mpr good ▸ unmasked⟩
    · intro _; rfl

/-- Outside the endpoint every physical stack still agrees with the literal
prelude after a complete native block, including every proposed sorter stream. -/
theorem endpoint_frame {out : Full} (fr : Framed (startBank X) out) :
    installStacks Processor.endpoint X.base (out ∘ TeamClocked.Port.user ∘ Processor.endpoint) =
      out ∘ TeamClocked.Port.user := by
  apply installStacks_frame (target:=out ∘ TeamClocked.Port.user) Processor.endpoint_injective (fun _ => rfl)
  intro j absent
  have outside : ∀ i, loopPort i ≠ TeamClocked.Port.user j := fun i eq =>
    absent (.site i) (TeamClocked.Port.user.inj eq)
  exact (fr _ outside).trans ((installStacks_at (fun _ _ => TeamClocked.Port.user.inj) initial (decodedSite X) j).trans
    (installStacks_outside X.base _ absent))

/-- The RAM block cannot alter the outgoing stream or the empty frame-generation
scratch prepared by the real predecessor decoder. -/
theorem endpoint_streams {out : Full} (fr : Framed (startBank X) out) :
    out (.user .outgoing) = X.base .outgoing ∧ out (.user .payload) = [] ∧ out (.user .tmp) = [] := by
  let ep := X.base ∘ Processor.endpoint
  let desc := Startup.decoded X.pub X.frame X.block (Startup.remaining p X.frame X.limit) X.cap []
  let mid := installStacks TeamSite.Endpoint.startup ep desc
  have get (i : TeamSite.Endpoint.Port r k ((m+1)*g)) (apart : ∀ j, TeamSite.Endpoint.Port.site j ≠ i) :
      out (.user (Processor.endpoint i)) = mid i := by
    have absent : ∀ j, loopPort j ≠ TeamClocked.Port.user (Processor.endpoint i) := fun j eq =>
      apart j (Processor.endpoint_injective (TeamClocked.Port.user.inj eq))
    exact (fr _ absent).trans ((installStacks_at (fun _ _ => TeamClocked.Port.user.inj) initial (decodedSite X) _).trans
      (installStacks_at Processor.endpoint_injective X.base mid i))
  exact ⟨(get .outgoing (by simp)).trans (installStacks_outside ep desc (fun j => by cases j <;> simp [TeamSite.Endpoint.startup])),
    (get .payload (by simp)).trans ((installStacks_outside ep desc (fun j => by cases j <;> simp [TeamSite.Endpoint.startup])).trans X.payload),
    (get .tmp (by simp)).trans (installStacks_at TeamSite.Endpoint.startup_injective ep desc Startup.Port.tmp)⟩

end TeamSite.TimedProcessor.Row

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteTimedRowHalt
section


/-! # The timed physical processor row after its predecessor has halted -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor.Row

open VPVNP RAMTape RAMTape.PublicExprMachine BurstRAM TeamLocalClock TeamPrivateFragment TeamTapeHandoff




/-- Remove a deterministic prefix from a longer trace ending at a halt. -/
private theorem suffix_to_halt {K Q : Type*} [DecidableEq K] {C : StackCode K Q}
    {p n : ℕ} {q a start b last c sign}
    (head : StackRuns C p q a start b) (full : StackRuns C n q a last c) (halt : C last = .halt sign) :
    ∃ t, p+t = n ∧ StackRuns C t start b last c := by
  induction head generalizing n with
  | nil => exact ⟨n,Nat.zero_add _,full⟩
  | cons first _ ih =>
    cases full with
    | nil => cases first <;> simp_all
    | cons second rest =>
      obtain ⟨rfl,rfl⟩ := OAI.Computability.BorderVNP.TeamContraction.Replay.step_unique first second
      obtain ⟨t,ht,run⟩ := ih rest
      exact ⟨t,by omega,run⟩

variable {Q Γ : Type} {p r k a m g n d e w : ℕ} {P : TeamOpcode.Program p r k a}
variable {lib : Fin a → Macro Q Γ m g} {mark : Fin a → Γ}
variable (X : Site P lib mark n d e w)
local notation "old" => Processor.code P (fun j => extend (lib j) (mark j))
local notation "initial" => TrustedClock.installed (Layout.input (r:=r) (k:=k) (d:=(m+1)*g)) X.raw

private theorem ends_in_postlude {t s s' z z'}
    (run : StackRuns (replay old) t z s z' s') (start : postlude P z.1) : postlude P z'.1 := by
  induction run with
  | nil => exact start
  | @cons q s q' s' _ _ _ step _ ih =>
    apply ih
    exact OAI.Computability.BorderVNP.TeamSite.TrustedClock.step_next step (replay_successors (postlude P) (old q.1) q.2 (post_step P lib mark q.1 start))

/-- A halted incoming frame is propagated and checked on the real metered machine,
including bad elapsed clocks, incorrect outgoing frames and failed sorter checks.
The physical prefix and postlude have exactly the original combined tick count. -/
theorem halted_model (elapsed : Word w) (frame : X.frame = .accepted elapsed) :
    Model X [] (some false)
      (Endpoint.haltValid X.last r elapsed X.limit (X.base .outgoing) = true ∧ X.sorted [])
      (X.cost 0 []) := by
  obtain ⟨t,ht,q,out,b,full,halt,valid,checked,sign⟩ := X.halted_model elapsed frame
  obtain ⟨_,_,oldStart,newStart⟩ := decoded_start X []
  have stop : replay old (q,[]) = .halt b := by simp [replay,halt]
  obtain ⟨length,add,tail⟩ := suffix_to_halt oldStart full stop
  have beginPost : postlude P (Processor.Label.block (Q:=Q) (m:=m+1) (g:=g)
      (Endpoint.afterStartup X.last (Startup.result p X.frame X.limit))) := by
    rw [frame]
    by_cases ok : elapsed ≤ X.limit <;> simp [Startup.result,Frame.elapsed,ok,Endpoint.afterStartup,postlude]
  have terminal := ends_in_postlude tail beginPost
  have suffix := postlude_run P lib mark tail beginPost initial
  refine ⟨_,add ▸ ht,.site q,_,b,newStart.trans suffix,?_,valid,?_,sign⟩
  · rw [site_row P lib mark q (fun last sg j pc eq => by subst q; exact terminal),halt]
    rfl
  · intro z
    simpa only [Checked,Processor.Row.Checked,Label.site.injEq] using checked z

end TeamSite.TimedProcessor.Row

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteTimedScalar
section


/-! # Integer contraction of physical timed teams from their local row laws -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP RAMTape BurstRAM UniversalMachine Filter TeamTapeHandoff
open TeamContraction TeamContraction.ProcessorSlots TeamSiteConsistency TeamSiteTraversal TeamSiteEvents
open scoped Classical BigOperators

variable {pc reg k routines m g : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → Macro Q Γ m g) (mark : Fin routines → Γ)
local notation "physical" => machine P lib mark

/-- The concrete local coefficient expansion and link dictionary yield the original
bounded RAM's exact signed value. At no point must the original private table halt
on an arbitrary string. -/
theorem eventually_installed_value_of_models (hm : ∀ j, (lib j).alphabet.blank ≠ mark j)
    (models : ∀ {n d e w} (X : Row.Site P lib mark n d e w),
      Row.forward X (X.raw.length^25) ∧ Row.supplied X (X.raw.length^25)) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r w a d link e : ℕ) (S : SiteData R r reg k w a)
      (fit : fitsWith physical reg k r w a R link n e) (hr : 0 < r)
      (geo : Geometry r n pc w S.block.val S.burst.val S.limit.val e),
      w+1 ≤ n → 2+e+Nat.clog 2 r ≤ n →
      TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ n → S.block.val ≤ n →
      ∀ (u : Fin (R+1)) pin ext (ibase hbase starbase : ℕ),
        let G := wiringWith physical P S d link n e fit
        let F := G.processorFields u pin ext ibase hbase starbase
        ∀ own : ∀ j, (F.row j).length ≤ 3*S.block.val,
          let M := geo.setup hr P (S.publicWords u) (macros lib (n^25+1))
            ⟨P.base.entry,S.registers u⟩ (n^25) F.row own
          G.value pin ext u = nativeValue M.machine M.limit.val M.cap.val M.privateClock := by
  filter_upwards [eventually_installed_rows_of_models P lib mark models,eventually_wired_value P lib mark,
    eventually_ge_atTop 1] with n rows word positive
  intro R r w a d link e S fit hr geo hw hd hL hH u pin ext ibase hbase starbase G F own M
  let E := Wires.Edge r reg w e (w+1)
  let L := fun (int : E → Bool) (j : Fin r) => installedLeaves P lib mark n (List.ofFn (G.word pin ext int u j))
  let T := geo.setup hr P (S.publicWords u) (fun j => (lib j).timedEval (mark j) (n^25))
    ⟨P.base.entry,S.registers u⟩ (n^25) F.row own
  have dict : LeafDictionary T L := by
    intro int j f reads bs neg
    exact (rows R r w a d link e S fit hr geo hw hd hL hH u pin ext ibase hbase starbase own
      int j f reads bs (some neg)).2 neg rfl
  have hlib : T.lib = macros (fun j => TimedSupply.shadow (n^25) (lib j)) (n^25+1) :=
    (TimedSupply.macros_eq lib mark hm (n^25)).symm
  have budget : max 1 (n^25+1-1) ≤ T.privateClock := by
    change max 1 (n^25+1-1) ≤ n^25
    rw [Nat.add_sub_cancel]
    exact max_le (Nat.pow_pos positive) le_rfl
  have signed := nativeValue_of_leaf_dictionary T L (fun j => TimedSupply.shadow (n^25) (lib j)) (n^25+1) hlib budget dict
  have transfer := Macro.nativeValue_setup_timed T lib mark hm (n^25) rfl
  apply Eq.trans _ (signed.trans transfer)
  unfold Wiring.value
  apply Finset.sum_congr (by ext; simp)
  intro int _
  apply Finset.prod_congr rfl
  intro j _
  have val := word S fit u j pin ext int
  apply val.trans
  rw [TeamContraction.Replay.paths_eq_sum]
  change ∑ z ∈ L int j, TeamTape.haltWeight true z.2 = _
  exact (Finset.sum_attach (L int j) (fun z => TeamTape.haltWeight true z.2)).symm

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteTimedRowLive
section


/-! # From a timed native live chunk to the actual physical sorter verdict -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor.Row

open VPVNP RAMTape RAMTape.PublicExprMachine BurstRAM TeamLocalClock TeamPrivateFragment TeamTapeHandoff
open TeamSiteChoices TeamSiteEvents SupplyRun

variable {Q Γ : Type} {p r k a m g n d e w : ℕ} {P : TeamOpcode.Program p r k a}
variable {lib : Fin a → Macro Q Γ m g} {mark : Fin a → Γ}
variable (X : Site P lib mark n d e w)
local notation "oldLib" => fun j => extend (lib j) (mark j)
local notation "N" => X.raw.length^25

/-- A closed chronological row is realized by the trusted processor from its
actual initialized bank through every signed private call, successor comparison,
record closure and both possible physical sorter lanes. -/
theorem live_model (s z : TeamOpcode.State w p r) (elapsed : Word w)
    (inputFrame : X.frame = .live (packed w s.pc.val) s.reg elapsed) (safe : elapsed ≤ X.limit)
    (es : List (TeamRAM.Event w)) (fin : Window w) (live : Option (Fin p))
    (chunk : Chunk (P.fetch X.pub (fun j => (lib j).timedEval (mark j) N)) s (X.window elapsed) es z fin)
    (closed : Closed P X.pub z fin live) :
    Model X (chunkBits es) (chunkSign (some false) es)
      (X.guard (Finish.frame (TeamSite.Endpoint.closeMode live) z.reg fin.elapsed) = true ∧ X.sorted es)
      (budget X N es) := by
  let sg := chunkSign (some false) es
  let body := TimedBudget.body m g (TimedBudget.meterCoefficient m g) N es
  obtain ⟨t,ht,pre,read,meter⟩ := start_live X s elapsed inputFrame safe (chunkBits es)
  have sc := X.windowSafe elapsed safe
  have cr : startBank X ∘ loopPort ∘ TeamSite.Port.clock = (X.window elapsed).bank X.pub s := by
    rw [← Function.comp_assoc,read]; exact X.loopBank_clock ..
  obtain ⟨t',out,ht',ch,wr,cb,fr⟩ := TimedProcessor.close_complete P X.pub lib mark N X.last chunk live closed
    (some false) X.initial (startBank X) [] sc cr (read ▸ X.loopBank_work s elapsed) meter X.space
  rw [List.append_nil] at ch
  let ordinary := out ∘ TeamClocked.Port.user
  let localBank := ordinary ∘ Processor.endpoint
  obtain ⟨stream,payload,tmp⟩ := endpoint_streams X fr
  have fc : fin.cap = X.cap := (chunk.clock sc).2.2.2.2.2.2
  obtain ⟨time,htime,b,endRun,preserve⟩ := TeamSite.Endpoint.close_run P oldLib sg live X.last X.pub z.logged
    fin.block fin.global fin.elapsed X.cap [] [] localBank (fun i => by rw [← fc]; exact congrFun cb i) payload tmp
  rw [show localBank .outgoing = X.base .outgoing from stream] at endRun
  let after := installStacks Processor.endpoint ordinary b
  let full := installStacks TeamClocked.Port.user out after
  have ep := Processor.endpoint_replay P oldLib endRun ordinary rfl
  have post := postlude_run P lib mark ep (by trivial) out
  rw [installStacks_eq (fun _ _ => TeamClocked.Port.user.inj) out ordinary (fun _ => rfl)] at post
  have underlying : full ∘ TeamClocked.Port.user = after :=
    funext fun i => installStacks_at (fun _ _ => TeamClocked.Port.user.inj) out after i
  have route : Processor.RouteReady n X.fields X.primary X.secondary ordinary := by
    dsimp only [ordinary]
    rw [← endpoint_frame X fr]
    exact X.route.installEndpoint localBank
  have hb : RecordBuffer.Holds X.hw₂ (2^e) (X.slots es) (full ∘ TeamClocked.Port.user ∘ Layout.buffer) := by
    have same : full ∘ TeamClocked.Port.user ∘ Layout.buffer = (out ∘ loopPort) ∘ probe ∘ TeamProbeEmit.Port.buffer := by
      funext i
      exact (congrFun underlying (Layout.buffer i)).trans ((installStacks_at Processor.endpoint_injective ordinary b
        (.site (probe (.buffer i)))).trans (preserve (probe (.buffer i))))
    rw [same,Processor.Row.Context.slots,inputFrame]
    exact wr.buffer
  rw [X.guard_frame]
  apply finish X es sg _ body _ ((pre.trans ch).trans post) (underlying ▸ route.installEndpoint b) hb
  change t' ≤ body at ht'
  unfold Processor.Budget.endpoint
  have hc := Nat.mul_le_mul_right (w+1) (show 7*r+40 ≤ 7*r+45 by omega)
  omega

end TeamSite.TimedProcessor.Row

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteTimedRowLaw
section


/-! # The timed processor realizes the complete signed endpoint relation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor.Row

open VPVNP RAMTape BurstRAM TeamTapeHandoff TeamLocalClock
open RAMTape.PublicExprMachine
variable {Q Γ : Type} {p r k a m g n d e w : ℕ} {P : TeamOpcode.Program p r k a}
variable {lib : Fin a → Macro Q Γ m g} {mark : Fin a → Γ}
variable (X : Site P lib mark n d e w)
local notation "N" => X.raw.length^25

private theorem cast_model {bits sg pass pass' T T'} (model : Model X bits sg pass T) (eq : pass ↔ pass') (le : T ≤ T') :
    Model X bits sg pass' T' := by
  obtain rfl := propext eq
  obtain ⟨t,ht,q,out,b,rest⟩ := model
  exact ⟨t,ht.trans_le le,q,out,b,rest⟩

/-- The finite physical processor replays every source endpoint on its exact choice
word, starting with its true private timer and checking the entire outgoing frame
and sorter data. -/
theorem forward_all : forward X N := by
  intro es out cert
  unfold Endpoint at cert
  cases hf : X.frame with
  | live word regs elapsed =>
    rw [hf] at cert
    obtain ⟨ok,pc,z,fin,hpc,chunk,finish⟩ := cert
    subst word
    let s : TeamOpcode.State w p r := ⟨pc,regs⟩
    rcases finish with ⟨guard,rfl⟩ | ⟨guard,rfl⟩
    · exact live_model X s z elapsed hf ok es fin none chunk (Or.inl ⟨rfl,congrArg Prod.fst guard⟩)
    · exact live_model X s z elapsed hf ok es fin (some z.pc) chunk (Or.inr ⟨rfl,congrArg Prod.fst guard⟩)
  | accepted elapsed =>
    rw [hf] at cert
    obtain ⟨rfl,safe,rfl⟩ := cert
    apply cast_model X (halted_model X elapsed hf)
    · cases h : X.last <;> simp [TeamSite.Endpoint.haltValid,Processor.Row.Context.guard,h,safe,Frame.halted]
    · unfold budget Processor.Row.Context.cost Processor.Budget.endpoint
      omega

/-- Both directions of the complete physical timed row model hold on arbitrary
raw private data with the timer constructed from the actual site input. -/
theorem models (distinct : ∀ j, (lib j).alphabet.blank ≠ mark j) :
    forward X N ∧ supplied X N :=
  ⟨forward_all X,supplied_of_forward X distinct (forward_all X)⟩

end TeamSite.TimedProcessor.Row

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedTerminalCandidate
section


/-!
# Stable route rows for a candidate terminal motion

One parallel bank moves the physical sites. A sparse join retrieves the two
moved addresses at every cable. The resulting tests determine its new charge
and canonical move. Site numbers, port attachments, widths and occupied
zero-width cables continue to have their original public names.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Terminal

open Cover Cover.AddressCircuit Shortening Epoch Catalog PublicRelative PublicSegments PublicEndpoints Crossing
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

/-- Terminal input columns in the public history circuit's ordinary wire order. -/
abbrev Input (Data : Type*) (V E w : ℕ) := Fin E ⊕ Raw Data V E w w

variable {D q lev V E w a : ℕ} {Data P : Type} [Fintype Data] {R : Type*} {bits : P → ℕ}
  (enum : Fin q ≃ Cube D) (S : Finset (HyperbolicHost (Cube D)))

/-- The relative tag and product address are read from the shared geometry column. -/
private def fromField {l : ℕ} (hl : lev+1=l) :
    ↥S ⊕ ProductSlots q l → FieldBit (↥S) (Cube D) (lev+1) :=
  Sum.elim Sum.inl (fun j => .inr (enum j.1, cast (congrArg (fun n => StackFrame.Slots (width n)) hl.symm) j.2))

private theorem fromField_projection {l : ℕ} (hl : lev+1=l) (u : HyperbolicHost (Cube D))
    (h : relative lev (productProjection (lev+1) u) ∈ S) :
    siteBits (productProjection (lev+1) u) h ∘ fromField enum S hl = liftRow enum S l u h := by
  subst l
  funext j
  cases j <;> rfl

private theorem projection_cast {I : Type} {n l : ℕ} (h : n=l) (u : HyperbolicHost I) :
    levelCast h (productProjection n u) = productProjection l u := by cases h; rfl

variable {d : ℕ} (hl : lev+1=d+2+2*a)
  (field : FieldBit (↥S) (Cube D) (lev+1) → Data) {g : Cube D → Cover.Frame.SL}
  (hg : ∀ i, Cover.Frame.Clears (g i) a)

/-- The moved quotient address used by the terminal width objective. -/
noncomputable def addressAfter (v : SurfaceHost (Cube D) (lev+1)) : Cube D → Deck (d+2) :=
  productAddress (d+1) (productMotion (d+2) (Equiv.refl _) hg (levelCast hl v))

variable {p : PlacedPack D P bits R (Cube D) lev} (dir : Normalized.Directory p V E)

/-- Exact low coordinates on each occupied site in its original row. -/
theorem movedSiteBank (one : Frame (↥S ⊕ ProductSlots q (d+2+2*a)) (ProductSlots q (d+2)))
    (ho : MovesSite enum S (g := g) (d+2) one) :
    ∃ f : Frame (Input Data V E w) (Fin V × ProductSlots q (d+2)), f.size ≤ 1+V*one.size ∧
      ∀ {P : Type} {R : Type*} {bits : P → ℕ} {p : PlacedPack D P bits R (Cube D) lev}
        (dir : Normalized.Directory p V E) (x : Input Data V E w → Bool), dir.Reads S field x →
        ∀ v j, f.eval x (dir.sites v,j) = productWires (d+2) (addressAfter hl hg (p.site v) ∘ enum) j := by
  let pin (i : Fin V) j : Input Data V E w := .inr (.inr (.inl (i,field (fromField enum S hl j))))
  let lane i := one.subst (Frame.initial (pin i))
  obtain ⟨bank,hb,he⟩ := exists_parallelFrames (out := fun _ : Fin V => ProductSlots q (d+2)) lane
  refine ⟨bank.select (fun j => ⟨j.1,j.2⟩),?_,?_⟩
  · simpa [lane] using hb
  · intro P R bits p dir x h v j
    obtain ⟨u,hu⟩ := Framed.exists_site_lift (lev+1) (p.site v)
    have hc := h.geometry.valid v
    rw [← hu] at hc
    have hr : (Frame.initial (pin (dir.sites v))).eval x = liftRow enum S (d+2+2*a) u hc := by
      rw [← fromField_projection enum S hl u hc]
      funext t
      rw [Frame.initial_eval]
      change x (.inr (.inr (.inl (dir.sites v,field (fromField enum S hl t))))) = _
      have hz := h.geometry.payload v (fromField enum S hl t)
      simpa only [Function.comp_apply,← hu] using hz
    rw [Frame.select_eval,he,show lane (dir.sites v) = one.subst (Frame.initial (pin (dir.sites v))) from rfl,
      Frame.subst_eval,hr,ho u hc]
    rw [addressAfter,← hu,projection_cast]; rfl

/-- Exact wires of a full candidate, prior to the global comparison of scores. -/
structure CandidateRows (L : ℝ) (y : RouteRows.Pins (allowedMoves (Cube D) L) q (d+2) V E w → Bool) : Prop where
  /-- The same stored addresses and widths, including holes. -/
  names : PublicEndpoints.Represents p.pack.layout dir.sites dir.cables dir.dummy (fun j => y (.inr (.inr j)))
  /-- Candidate tile coordinates at every physical vertex. -/
  origins : ∀ v j, y (.inr (.inr (.inl (dir.sites v,j)))) =
    productWires (d+2) (addressAfter hl hg (p.site v) ∘ enum) j
  /-- Stable occupancy of all physical cable names. -/
  present : ∀ i, y (.inl (i,.inl ())) = true ↔ i ∈ Set.range dir.cables
  /-- Charge mask after the endpoint test. -/
  active : ∀ e, y (.inr (.inl (dir.cables e))) = (p.charged e && decide
    (addressAfter hl hg (p.site (p.pack.layout.src e)) ≠ addressAfter hl hg (p.site (p.pack.layout.dst e))))
  /-- Padding is never charged. -/
  hole : ∀ i, i ∉ Set.range dir.cables → y (.inr (.inl i)) = false
  /-- Move selection agrees with the exact product group equality and fixed list order. -/
  moves : ∀ e t, let src := addressAfter hl hg (p.site (p.pack.layout.src e))
                 let dst := addressAfter hl hg (p.site (p.pack.layout.dst e))
                 y (.inl (dir.cables e,.inr t)) = true ↔
                   dst = src * reduceMove (d+1) t.val ∧
                     ∀ j ∈ SiteRoutes.alignedIndices L (d+1) src dst, Fintype.equivFin _ t ≤ j

set_option maxHeartbeats 1800000 in
/-- One sparse join of the candidate's moved site coordinates handles all
endpoint queries. Its two remaining gate terms are one site frame per site
and one move test per cable. -/
theorem candidate_frames (L : ℝ) (fit : V ≤ 2^w)
    (one : Frame (↥S ⊕ ProductSlots q (d+2+2*a)) (ProductSlots q (d+2)))
    (ho : MovesSite enum S (g := g) (d+2) one)
    (move : Frame (CableIn q (d+2)) (Unit ⊕ ↥(allowedMoves (Cube D) L)))
    (hm : MoveSemantics enum L (d+1) move) :
    ∃ f : Frame (Input Data V E w) (RouteRows.Pins (allowedMoves (Cube D) L) q (d+2) V E w),
      f.size ≤ (1+V*one.size) + 300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+w+Fintype.card (ProductSlots q (d+2))+1)^3 +
        (1+E*move.size) ∧
      ∀ {P : Type} {R : Type*} {bits : P → ℕ} {p : PlacedPack D P bits R (Cube D) lev}
        (dir : Normalized.Directory p V E) (x : Input Data V E w → Bool), dir.Reads S field x →
        CandidateRows enum hl hg dir L (f.eval x) := by
  let T := ProductSlots q (d+2)
  let X := Input Data V E w
  obtain ⟨sites,hsites,horigin⟩ := movedSiteBank (V := V) (E := E) (w := w) enum S hl field hg one ho
  let old := Frame.initial (fun j : Fin E × (Fin w ⊕ Bool × Fin w) => (.inr (.inr (.inr j)) : X))
  let place := parallelFrame sites old
  let join := PublicEndpoints.join T w fit (cables := E)
  let both := (join.subst place).withInput
  let Aug := X ⊕ PublicEndpoints.Outputs T V E w w
  let read (e : Fin E) : CableIn q (d+2) → Aug :=
    Sum.elim (fun _ => .inl (.inr (.inl e))) (fun j => .inr (.inr ((e,j.1),j.2)))
  let lane (i : Fin E) := move.subst (Frame.initial (read i))
  obtain ⟨bank,hbank,heval⟩ := exists_parallelFrames (out := fun _ : Fin E => Unit ⊕ ↥(allowedMoves (Cube D) L)) lane
  let pin : RouteRows.Pins (allowedMoves (Cube D) L) q (d+2) V E w → Aug ⊕ (Σ _ : Fin E, Unit ⊕ ↥(allowedMoves (Cube D) L)) :=
    Sum.elim (fun j => j.2.elim (fun _ => .inl (.inl (.inl j.1))) (fun t => .inr ⟨j.1,.inr t⟩))
      (Sum.elim (fun e => .inr ⟨e,.inl ()⟩) (fun j => .inl (.inr (.inl j))))
  let f := (bank.withInput.subst both).select pin
  refine ⟨f,?_,?_⟩
  · have hj := PublicEndpoints.join_size (cables := E) T w fit
    have hb : bank.size ≤ 1+E*move.size := by simpa [lane] using hbank
    have htotal : f.size = (sites.size+join.size)+bank.size := by
      change (bank.withInput.subst both).size = _
      rw [Frame.subst_size]
      change (join.subst place).size+bank.size = _
      rw [Frame.subst_size]
      change (parallelFrame sites old).size+join.size+bank.size = _
      rw [parallelFrame_size,show old.size = 0 from rfl,add_zero]
    rw [htotal]
    exact Nat.add_le_add (Nat.add_le_add hsites hj) hb
  · intro P R bits p dir x hx
    have names : PublicEndpoints.Represents p.pack.layout dir.sites dir.cables dir.dummy (place.eval x) := by
      constructor
      · intro i side
        simpa [address,place,old] using hx.geometry.names.addresses i side
      · intro i
        simpa [place,old] using hx.geometry.names.widths i
    have copied (j : PublicEndpoints.Inputs T V E w w) : f.eval x (.inr (.inr j)) = place.eval x j := by
      simp only [f,pin,Frame.select_eval,Sum.elim_inr,Frame.subst_eval,Frame.withInput_eval_inl]
      change (join.subst place).withInput.eval x (.inr (.inl j)) = _
      rw [Frame.withInput_eval_inr,Frame.subst_eval]
      exact join_input fit _ _
    have org (v : p.pack.layout.Site) (j : T) : place.eval x (.inl (dir.sites v,j)) =
        productWires (d+2) (addressAfter hl hg (p.site v) ∘ enum) j := by
      rw [show place = parallelFrame sites old from rfl,parallelFrame_eval_inl]
      exact horigin dir x hx v j
    have present (i : Fin E) : f.eval x (.inl (i,.inl ())) = x (.inl i) := by
      simp only [f,pin,Frame.select_eval,Sum.elim_inl,Frame.subst_eval,Frame.withInput_eval_inl]
      exact Frame.withInput_eval_inl _ _ _
    have test (i : Fin E) (j : Unit ⊕ ↥(allowedMoves (Cube D) L)) :
        f.eval x (j.elim (fun _ => .inr (.inl i)) (fun t => .inl (i,.inr t))) =
          move.eval ((Frame.initial (read i)).eval (both.eval x)) j := by
      cases j with
      | inl u => cases u; simp [f,pin,Frame.subst_eval,heval,lane]
      | inr t => simp [f,pin,Frame.subst_eval,heval,lane]
    have read_pair (i : Fin E) (v u : p.pack.layout.Site) (z : ℕ)
        (hj : JoinedRow fit (place.eval x) i (dir.sites v) (dir.sites u) z) :
        (Frame.initial (read i)).eval (both.eval x) = cableInput (x (.inr (.inl i)))
          (addressAfter hl hg (p.site v) ∘ enum) (addressAfter hl hg (p.site u) ∘ enum) := by
      funext j
      rcases j with t | ⟨b,j⟩
      · simp [read,both,cableInput]
      · cases b
        · simp only [Frame.initial_eval,read,Sum.elim_inr,both,Frame.withInput_eval_inr,Frame.subst_eval]
          exact (hj.2.1 j).trans (org u j)
        · simp only [Frame.initial_eval,read,Sum.elim_inr,both,Frame.withInput_eval_inr,Frame.subst_eval]
          exact (hj.1 j).trans (org v j)
    have pair (e : p.pack.layout.Edge) := read_pair (dir.cables e) (p.pack.layout.src e) (p.pack.layout.dst e)
      (p.pack.layout.width e) (join_occupied p.pack.layout dir.sites dir.cables dir.dummy fit names e)
    refine ⟨?_,fun v j => (copied _).trans (org v j),fun i => (present i).symm ▸ hx.present i,?_,?_,?_⟩
    · have h := funext copied
      exact h.symm ▸ names
    · intro e
      apply (test (dir.cables e) (.inl ())).trans
      rw [pair,hm.charge]
      exact congrArg (fun b => b && _) (hx.geometry.charge e)
    · intro i hi
      let v := dir.dummy (Packing.Names.rowSlot i)
      have h := read_pair i v v 0 (join_unused p.pack.layout dir.sites dir.cables dir.dummy fit names i hi)
      apply (test i (.inl ())).trans
      rw [h,hm.charge]
      simp
    · intro e t
      have ht := test (dir.cables e) (.inr t)
      change f.eval x (.inl (dir.cables e,.inr t)) = _ at ht
      rw [ht,pair]
      exact hm.first _ _ _ _

end PackedHistoryCircuit.Terminal

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedTerminalPhysical
section


/-!
# Terminal score and selected routes on the physical pack

The sum over padded cable slots counts each physical width once. Distinct
moved addresses imply that the original charged wire had positive length.
The compiled least alignment agrees with the move carried by the calibrated
site output, even when two integral moves coincide at the current level.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Terminal

open Cover Cover.AddressCircuit Shortening Epoch Epoch.Round Catalog PublicRelative PublicSegments
open PublicEndpoints PublicCapacity Crossing
open scoped Classical

variable {D q d lev V E w a : ℕ} {P : Type} {R : Type*} {bits : P → ℕ}
  {enum : Fin q ≃ Cube D} {hl : lev+1=d+2+2*a}
  {g : Cube D → Cover.Frame.SL} {hg : ∀ i, Cover.Frame.Clears (g i) a}
  {p : PlacedPack D P bits R (Cube D) lev} {dir : Normalized.Directory p V E} {L : ℝ}
  {y : RouteRows.Pins (allowedMoves (Cube D) L) q (d+2) V E w → Bool}

/-- Rounding a coincident pair never separates its addresses. Consequently
the old charge field gives the same test as the positive-length mask. -/
private theorem charge_iff (e : p.pack.layout.Edge) :
    (p.charged e ∧ addressAfter hl hg (p.site (p.pack.layout.src e)) ≠
      addressAfter hl hg (p.site (p.pack.layout.dst e))) ↔
    (p.active e ∧ addressAfter hl hg (p.site (p.pack.layout.src e)) ≠
      addressAfter hl hg (p.site (p.pack.layout.dst e))) := by
  rw [p.active_iff]
  constructor
  · rintro ⟨hc,hn⟩; exact ⟨⟨hc,fun h => hn (congrArg (addressAfter hl hg) h)⟩,hn⟩
  · exact fun h => ⟨h.1.1,h.2⟩

/-- Exact physical integer width represented by the word-sum of this candidate. -/
theorem CandidateRows.score (h : CandidateRows enum hl hg dir L y) :
    (∑ i, if y (.inr (.inl i)) then ParseBatchSort.value (fun j => y (.inr (.inr (.inr (i,.inl j))))) else 0) =
      terminalScore p.pack (fun v => productMotion (d+2) (Equiv.refl _) hg (levelCast hl (p.site v))) p.active := by
  unfold terminalScore
  symm
  apply Fintype.sum_of_injective dir.cables dir.cables.injective
  · intro i hi
    simp [h.hole i hi]
  · intro e
    rw [h.active,h.names.widths]
    change (if p.active e ∧ addressAfter hl hg (p.site (p.pack.layout.src e)) ≠
      addressAfter hl hg (p.site (p.pack.layout.dst e)) then p.pack.layout.width e else 0) =
      if p.charged e && decide _ then storedWidth p.pack.layout dir.cables dir.dummy (dir.cables e) else 0
    have hw := Packing.Names.width_slot p.pack.layout dir.cables dir.dummy e
    change storedWidth p.pack.layout dir.cables dir.dummy (dir.cables e) = p.pack.layout.width e at hw
    rw [hw]
    simp only [Bool.and_eq_true,decide_eq_true_eq,charge_iff (hl := hl) (hg := hg)]

/-- The same reserved sparse rows, now interpreted as rows of the site pack. -/
def boundaryRows (dir : Normalized.Directory p V E) : Rows ⟨V,E⟩ p.pack.layout :=
  ⟨dir.sites,dir.cables⟩

set_option maxHeartbeats 1200000 in
/-- The returned data form the next subdivision's public route-row input. -/
theorem CandidateRows.ready (h : CandidateRows enum hl hg dir L y) (r : SiteRoutes p.pack (Cube D) (d+1) L)
    (hs : ∀ v, reduceMove (d+1) (r.origin v) = addressAfter hl hg (p.site v))
    (ha : ∀ e, r.active e ↔ p.active e ∧ addressAfter hl hg (p.site (p.pack.layout.src e)) ≠
      addressAfter hl hg (p.site (p.pack.layout.dst e))) (hm : r.FirstAligned) :
    RouteRows.Ready enum p.pack r (boundaryRows dir) dir.dummy y := by
  refine ⟨h.names,?_,h.present,?_,h.hole,?_⟩
  · intro v j
    change y (.inr (.inr (.inl (dir.sites v,j)))) = _
    rw [h.origins v j,← hs]
    rfl
  · intro e
    change y (.inr (.inl (dir.cables e))) = _
    rw [h.active]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    exact (charge_iff e).trans (ha e).symm
  · intro e he t
    apply Bool.eq_iff_iff.mpr
    let src := addressAfter hl hg (p.site (p.pack.layout.src e))
    let dst := addressAfter hl hg (p.site (p.pack.layout.dst e))
    have hx := h.moves e t
    change y (.inl (dir.cables e,.inr t)) = true ↔ dst = src * reduceMove (d+1) t.val ∧ _ at hx
    change y (.inl (dir.cables e,.inr t)) = true ↔ decide _ = true
    rw [hx,decide_eq_true_eq]
    let τ := r.step e he
    let ord := Fintype.equivFin ↥(allowedMoves (Cube D) L)
    have hit : dst = src * reduceMove (d+1) τ.val := by
      change addressAfter hl hg (p.site (p.pack.layout.dst e)) =
        addressAfter hl hg (p.site (p.pack.layout.src e)) * _
      rw [← hs,← hs]; exact r.aligned e he
    have min (j : Fin (Fintype.card ↥(allowedMoves (Cube D) L))) (hj : j ∈ SiteRoutes.alignedIndices L (d+1) src dst) :
        ord τ ≤ j := hm e he j (by rw [hs,hs]; exact hj)
    have mem (v : ↥(allowedMoves (Cube D) L)) (hv : dst = src*reduceMove (d+1) v.val) :
        ord v ∈ SiteRoutes.alignedIndices L (d+1) src dst := by
      simpa only [SiteRoutes.alignedIndices,Finset.mem_filter,Finset.mem_univ,true_and,ord,Equiv.symm_apply_apply] using hv
    constructor
    · rintro ⟨ht,hmin⟩
      exact ord.injective (le_antisymm (hmin (ord τ) (mem τ hit)) (min (ord t) (mem t ht)))
    · rintro rfl; exact ⟨hit,min⟩

end PackedHistoryCircuit.Terminal

namespace PackedHistoryCircuit.RouteRows

open Cover Cover.AddressCircuit Shortening Shortening.Adaptive Shortening.PublicCapacity
open scoped Classical

/-- Relabelling the external ports at an epoch boundary keeps the exact stored
site and cable rows. Each flattened port is still attached to its original site. -/
theorem Ready.flatten {I P : Type} [Fintype I] {K : Type*} {q d D k b w : ℕ} {L : ℝ}
    {enum : Fin q ≃ I} {bits : P → ℕ} {p : Pack D (Port k P b) (width bits k b) K}
    {r : SiteRoutes p I d L} {s : Shape} {rows : Rows s p.layout} {dummy : Fin s.edges → p.layout.Site}
    {x : Pins (allowedMoves I L) q (d+1) s.sites s.edges w → Bool}
    (h : Ready enum p r rows dummy x) :
    Ready enum (flattenPack b p) r.flatten rows.flatten dummy x :=
  ⟨⟨h.names.addresses,h.names.widths⟩,h.origins,h.present,h.active,h.hole,h.move⟩

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedTerminalSelection
section


/-!
# A complete public Boolean pass for the terminal site motion

All motion candidates act on the same stored site and cable rows. A single
minimizer supplies the output motion field, all lower tile addresses, and
the move and charge columns of the site pack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Terminal

open Cover Cover.AddressCircuit Shortening Epoch Epoch.Round Catalog PublicRelative PublicSegments
open PublicEndpoints Crossing
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D q a m : ℕ} (enum : Fin q ≃ Cube D) (S : Finset (HyperbolicHost (Cube D)))
  (L : ℝ) {u : Fin m → Cover.Frame.SL} (hu : ∀ i, Cover.Frame.Clears (u i) a)

include hu in
private theorem uniformSiteFrames :
    ∃ C k : ℕ, ∀ d (σ : Cube D → Fin m), ∃ f, MovesSite (a := a) enum S (g := u ∘ σ) (d+2) f ∧
      f.size ≤ C*(d+3)^k := by
  choose M b h using fun σ : Cube D → Fin m => site_frames enum S (fun i => hu (σ i))
  refine ⟨Finset.univ.sup M,Finset.univ.sup b,?_⟩
  intro d σ
  obtain ⟨f,hf,hs⟩ := h σ d
  exact ⟨f,hf,hs.trans (Nat.mul_le_mul (Finset.le_sup (Finset.mem_univ σ))
    (Nat.pow_le_pow_right (by omega) (Finset.le_sup (Finset.mem_univ σ))))⟩

/-- A terminal pass returns the selected motion's one-hot name and the whole route table. -/
abbrev Selected (D m : ℕ) (Move : Type*) (q l V E w : ℕ) :=
  (Cube D → Fin m) ⊕ RouteRows.Pins Move q l V E w

/-- Explicit gate bound before absorbing the fixed motion and move lists into the constant. -/
def selectionCost (Move : Type*) [Fintype Move] (n q Cs ks Cm km d V E w : ℕ) : ℕ :=
  1 + n * (1+V*Cs*(d+3)^ks + 300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+w+90*q*(d+3)+1)^3 +
    (1+E*Cm*(d+3)^km)) + TerminalArgmin.cost Move n q (d+2) V E w

set_option maxHeartbeats 1800000 in
/-- The terminal pass chooses and executes a common minimizing physical motion
using only the prior public descriptor rows. It also returns a readable one-hot
choice for the geometric history, uniformly over all packs and fields. -/
theorem selected_frames (hn : Nonempty (Cube D → Fin m)) :
    ∃ Cs ks Cm km : ℕ, ∀ {Data : Type} [Fintype Data] (d lev : ℕ) (hl : lev+1=d+2+2*a)
      (field : FieldBit (↥S) (Cube D) (lev+1) → Data) (V E w : ℕ), V ≤ 2^w →
      ∃ f : Frame (Input Data V E w) (Selected D m ↥(allowedMoves (Cube D) L) q (d+2) V E w),
        f.size ≤ selectionCost ↥(allowedMoves (Cube D) L) (Fintype.card (Cube D → Fin m)) q Cs ks Cm km d V E w ∧
        ∀ {P : Type} {R : Type*} {bits : P → ℕ} {p : PlacedPack D P bits R (Cube D) lev}
          (dir : Normalized.Directory p V E) (x : Input Data V E w → Bool), dir.Reads S field x →
        let moved (σ : Cube D → Fin m) (v : p.pack.layout.Site) :=
          productMotion (d+2) (Equiv.refl _) (fun i => hu (σ i)) (levelCast hl (p.site v))
        ∃ σ, (∀ τ, terminalScore p.pack (moved σ) p.active ≤ terminalScore p.pack (moved τ) p.active) ∧
          (∀ τ, f.eval x (.inl τ) = decide (τ=σ)) ∧
          CandidateRows enum hl (fun i => hu (σ i)) dir L (f.eval x ∘ Sum.inr) := by
  let Choice := Cube D → Fin m
  let n := Fintype.card Choice
  let order := Fintype.equivFin Choice
  let Move := ↥(allowedMoves (Cube D) L)
  obtain ⟨Cs,ks,hsite⟩ := uniformSiteFrames enum S hu
  obtain ⟨Cm,km,hmove⟩ := move_frames enum L
  refine ⟨Cs,ks,Cm,km,?_⟩
  intro Data _ d lev hl field V E w fit
  let Y := RouteRows.Pins Move q (d+2) V E w
  choose site hsem hsize using fun i : Fin n => hsite d (order.symm i)
  obtain ⟨move,hm,hms⟩ := hmove (d+1)
  choose lane hs hrow using fun i : Fin n =>
    candidate_frames (E := E) enum S hl field (fun k => hu (order.symm i k)) L fit (site i) (hsem i) move hm
  obtain ⟨bank,hbank,he⟩ := exists_parallelFrames (out := fun _ : Fin n => Y) lane
  let table := bank.select (fun j : Fin n × Y => ⟨j.1,j.2⟩)
  obtain ⟨pick,hpick,hbest⟩ := TerminalArgmin.exists_frame Move n q (d+2) V E w
  let f := (pick.subst table).select (Sum.map order id)
  refine ⟨f,?_,?_⟩
  · let M := 1+V*Cs*(d+3)^ks + 300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+w+90*q*(d+3)+1)^3 +
      (1+E*Cm*(d+3)^km)
    have hc : Fintype.card (ProductSlots q (d+2)) = 90*q*(d+3) := by
      simp [ProductSlots,StackFrame.Slots,OAI.Computability.BorderVNP.Cover.AddressCircuit.width]
      ring
    have hLane (i : Fin n) : (lane i).size ≤ M := by
      apply (hs i).trans
      rw [hc]
      have h₁ := Nat.mul_le_mul_left V (hsize i)
      have h₂ := Nat.mul_le_mul_left E hms
      dsimp only [M]
      rw [Nat.mul_assoc V,Nat.mul_assoc E]
      exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left h₁ 1) _) (Nat.add_le_add_left h₂ 1)
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hLane i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hsum
    change (pick.subst table).size ≤ _
    rw [Frame.subst_size,show table.size=bank.size from rfl]
    exact Nat.add_le_add (hbank.trans (Nat.add_le_add_left hsum 1)) hpick
  · intro P R bits p dir x hx moved
    let b := table.eval x
    have hr (i : Fin n) : (fun j => b (i,j)) = (lane i).eval x := by
      funext j; exact (Frame.select_eval _ _ _ _).trans (he _ _ _)
    have hz (i : Fin n) : CandidateRows enum hl (fun j => hu (order.symm i j)) dir L (fun j => b (i,j)) :=
      (hr i).symm ▸ hrow i dir x hx
    have hscore (i : Fin n) : TerminalArgmin.score (fun j => b (i,j)) =
        terminalScore p.pack (moved (order.symm i)) p.active := (hz i).score
    have hN : 0 < n := Fintype.card_pos_iff.mpr hn
    obtain ⟨i,hi,hmin⟩ := TerminalArgmin.exists_minimum hN b
    obtain ⟨hflag,hemit⟩ := hbest b
    have row : f.eval x ∘ Sum.inr = fun j => b (i,j) := by
      funext j
      change f.eval x (.inr j) = _
      rw [show f = (pick.subst table).select (Sum.map order id) from rfl,Frame.select_eval,Sum.map_inr,Frame.subst_eval]
      exact hemit i hi j
    refine ⟨order.symm i,?_,?_,row.symm ▸ hz i⟩
    · intro τ
      have h := hmin (order τ)
      simpa only [hscore,Equiv.symm_apply_apply] using h
    · intro τ
      apply Bool.eq_iff_iff.mpr
      rw [show f = (pick.subst table).select (Sum.map order id) from rfl,Frame.select_eval,Sum.map_inl,Frame.subst_eval]
      change pick.eval b (.inl (order τ)) = true ↔ _
      rw [hflag,hi]
      simp [Equiv.eq_symm_apply,eq_comm]

end PackedHistoryCircuit.Terminal

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedTerminalSchedule
section


/-!
# Executable terminal rounding on a calibrated dense epoch

The schedule supplies the finite terminal catalog, motions and level drop.
The same Boolean frame works on every terminal histogram. Its selected
motion realizes the calibrated site expansion and its returned sparse rows
are exactly the input format of the next epoch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SiteSchedule

open Shortening Shortening.Adaptive Epoch Cover Crossing Terminal Shortening.PublicSegments
open VPVNP.VerifierNetwork (Frame)
open scoped Classical
attribute [local instance] BorderVNP.Epoch.Round.portFintype

variable {D m q : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
  (S : SiteSchedule e) (enum : Fin q ≃ Cube D)

/-- All columns of a public terminal pass are certified on every occupied
input assignment of the schedule's last catalog. -/
def TerminalFrame {Data : Type} [Fintype Data] (d V E w : ℕ)
    (field : FieldBit (↥(S.source.catalog S.rounds)) (Cube D) (S.level d S.rounds+1) → Data)
    (f : Frame (Terminal.Input Data V E w) (Selected D S.motions ↥(allowedMoves (Cube D) S.budget) q (d+2) V E w)) : Prop :=
  ∀ {P : Type} {bits : P → ℕ} {p : PlacedPack D P bits K (Cube D) (S.level d S.rounds)}
    (dir : Directory p V E) (x : Terminal.Input Data V E w → Bool), dir.Reads (S.source.catalog S.rounds) field x →
    ∃ σ, S.Minimizes p σ ∧ (∀ τ, f.eval x (.inl τ) = decide (τ=σ)) ∧
      CandidateRows enum (S.finish_level d) (fun i => S.clears (σ i)) dir S.budget (f.eval x ∘ Sum.inr)

/-- A single nearly linear gate bound covers all terminal packs in all epochs
of the fixed schedule, including the full occupied and move rows. -/
theorem terminal_frames : ∃ G k : ℕ, ∀ {Data : Type} [Fintype Data] (d V E w : ℕ)
    (field : FieldBit (↥(S.source.catalog S.rounds)) (Cube D) (S.level d S.rounds+1) → Data), V ≤ 2^w →
    ∃ f, S.TerminalFrame enum d V E w field f ∧ f.size ≤ (V+E+1)*G*(d+w+Nat.clog 2 (V+2*E+1)+3)^k := by
  obtain ⟨Cs,ks,Cm,km,h⟩ := selected_frames enum (S.source.catalog S.rounds) S.budget S.clears S.hasMotion
  obtain ⟨G,k,hbound⟩ := TerminalArgmin.whole_cost_le ↥(allowedMoves (Cube D) S.budget)
    (Fintype.card (Cube D → Fin S.motions)) q Cs ks Cm km
  refine ⟨G,k,?_⟩
  intro Data _ d V E w field fit
  obtain ⟨f,hf,hr⟩ := h d (S.level d S.rounds) (S.finish_level d) field V E w fit
  exact ⟨f,fun dir x hx => hr dir x hx,hf.trans (hbound d V E w)⟩

variable {S enum} {d V E w : ℕ} {Data : Type} [Fintype Data]
  {field : FieldBit (↥(S.source.catalog S.rounds)) (Cube D) (S.level d S.rounds+1) → Data}
  {f : Frame (Terminal.Input Data V E w) (Selected D S.motions ↥(allowedMoves (Cube D) S.budget) q (d+2) V E w)}
  {P : Type} [Fintype P] {bits : P → ℕ} {M : SiteMachine S d P bits}

/-- The selected rows on the actual enumerated output, after flattening its
external port labels, satisfy the complete next-epoch input contract. -/
theorem TerminalFrame.returnedRows (cert : S.TerminalFrame enum d V E w field f)
    {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
    {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget} (run : SiteExecution S M input route)
    (j : Fin run.expansion.terms) (dir : Directory (M.F.terminal run.flat (run.enum j)) V E)
    (x : Terminal.Input Data V E w → Bool) (reads : dir.Reads (S.source.catalog S.rounds) field x)
    (selected : f.eval x (.inl (run.selected (run.enum j))) = true) :
    RouteRows.Ready enum (run.expansion.pack j) (run.expansion.routes j)
      (boundaryRows dir).flatten dir.dummy (f.eval x ∘ Sum.inr) := by
  obtain ⟨σ,_,flags,rows⟩ := cert dir x reads
  have heq : run.selected (run.enum j) = σ := of_decide_eq_true ((flags _).symm.trans selected)
  subst σ
  apply RouteRows.Ready.flatten
  exact rows.ready (run.out (run.enum j)).routes (run.origins (run.enum j))
    (run.charges (run.enum j)) (run.first (run.enum j))

end PackedHistoryCircuit.Normalized.SiteSchedule

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.W0037
section


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorSparseProgram
section
/-! # Closed finite-field evaluator with the real sparse exterior encoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA BorderVNP.Cube BorderVNP.Cube.Tally

variable {n b h K s : ℕ} {F : Type*} [Fintype F]

/-- The finite count guesser writes the real uncompressed chronological
report tail. Fragment collection and bucketing preserve occupied intervals.
After the typed task and supplemental geometry are installed, the sparse
encoder appends those true report bits to the compressed prefix and writes
the physical byte address and length consumed by slot zero. -/
def prepareSparseTasks : Code := .block [prepareReports,FragmentRows.program,FragmentBucket.program,
  TypedTaskBuilder.program,CellPacket.Supplement.Batch.entry,SparseExterior.prepare]

/-- The public task preparation matching the physical private decoder.
The sparse driver and every public instruction are fixed independently
of the site-dependent interval list. -/
def prepareTasksFor : Cells.Codec → Code
  | .dense => prepareTasks
  | .sparse _ => prepareSparseTasks

/-- True continuation after publication of the seven-word demands. -/
noncomputable def afterPublicationFor (table : TableEntry n b h K s → F) (codec : Cells.Codec) : Code := .seq
  (.seq (Evaluator.scheduleGroups n (selectorWidth n K h)) Evaluator.route)
  (.seq (openCells table) (.seq (prepareTasksFor codec) privateReturns))

/-- True continuation after the private history programs are placed. -/
noncomputable def afterPlacementFor (table : TableEntry n b h K s → F) (codec : Cells.Codec) : Code := .seq
  (.block [Packing.Directory.ISA.program,Evaluator.scheduleGroups n (selectorWidth n K h),Evaluator.route])
  (.seq (openCells table) (.seq (prepareTasksFor codec) privateReturns))

/-- Positive branch on the physically matched exterior encoding. -/
noncomputable def positiveFor (table : TableEntry n b h K s → F) (codec : Cells.Codec) : Code :=
  .seq preparePins (.seq Evaluator.epochPlacement (afterPlacementFor table codec))

/-- Concrete finite program, including its actual wide startup, branch
dispatch, native fragment producer, sparse packet encoder and field calls. -/
noncomputable def programFor (table : TableEntry n b h K s → F) (codec : Cells.Codec) : Code :=
  FiniteDiagonal.dispatchTable FiniteDiagonal.wideStartup (positiveFor table codec)

/-- The one sparse physical evaluator for all authentic interval data. -/
noncomputable def sparseProgram (table : TableEntry n b h K s → F) : Code :=
  programFor table (.sparse fun _ => ⟨0,[],[]⟩)

/-- Sparse metadata are used by the word-correctness proof only; the
assembled native code is identical for every legal private payload. -/
theorem sparseProgram_eq (table : TableEntry n b h K s → F) (fields : ℕ → SparseExterior.Field) :
    programFor table (.sparse fields) = sparseProgram table := rfl

/-- Every positive instruction of the real sparse program returns to the
common dispatcher. -/
theorem positiveFor_returns (table : TableEntry n b h K s → F) (codec : Cells.Codec) :
    (positiveFor table codec).withoutAccept = true := by
  cases codec with
  | dense => exact positive_returns table
  | sparse fields =>
    have sparse : prepareSparseTasks.withoutAccept = true := by decide
    have dense : prepareTasks.withoutAccept = true := by decide
    simpa only [positiveFor,afterPlacementFor,prepareTasksFor,positive,afterPlacement,Code.withoutAccept,sparse,dense]
      using positive_returns table

/-- Actual chronological execution on this table uses exactly the events
and choice blocks of its corresponding positive or unit branch. -/
theorem programFor_execute_iff (table : TableEntry n b h K s → F) (codec : Cells.Codec) {w : ℕ}
    {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {bank : Bank w} {m bits es} :
    TeamRAM.execute ((programFor table codec).program.fetch pub macros) ⟨0,bank⟩ m bits = some es ↔
      (∃ t mt, Runs pub macros (programFor table codec) bank m es t mt) ∧ es.map TeamRAM.Event.choices=bits :=
  Code.execute_iff_runs (FiniteDiagonal.dispatchTable_withoutAccept
    (by decide : FiniteDiagonal.wideStartup.withoutAccept=true) (positiveFor_returns table codec))

end FiniteEvaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorOwnedControlReturns
section
/-! # Native control returns and the two physical padding pins

At the return of the owned packet scans the signed evaluator runs the same
four instructions as the finite evaluator. Across all teams, this part of a
preparation has a unique returning chronology exactly when both ends of every
unused physical slot are zero. Its output is the memory on which the private
bottom-report stage actually starts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.OpenSuffix

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator BorderVNP.Cube DiagonalResidueRAM

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {start : Bank w} {mem : Memory w}

/-- The trace consumes no private choices, carries only positive signs, fits the
physical cost bound, and returns the actual host, bundle and control writes. -/
def Inputs.ReturnImage (H : Inputs) (ret : Returns SignedPrep.controls pub mac start mem) : Prop :=
  TraceOK ret.val.1 [] ret.val.1.length ∧ traceCost ret.val.1 ≤ H.cost (pub 0).val (readings mem) ∧
    readings ret.val.2.2 = H.image (pub 0).val (readings mem)

/-- Equality of the event stream, final register bank and complete RAM of two
returning executions of the four native control stages. -/
theorem control_return_unique (p q : Returns SignedPrep.controls pub mac start mem) : p=q := by
  have eqn := p.property.unique_of_deterministic (by decide) q.property
  exact Subtype.ext (Prod.ext eqn.1 (Prod.ext eqn.2.1 eqn.2.2))

variable (H : Inputs) (ready : Ready H (pub 0).val (readings mem) w)

include ready in
/-- The native four-stage return exists and is unique exactly when the padding
test on its starting word memory passes. -/
theorem unique_return_iff_valid :
    (∃! ret : Returns SignedPrep.controls pub mac start mem, H.ReturnImage ret) ↔
      (Padding.Layout.fromFrame (pub 0).val (readings mem)).Valid (readings mem) := by
  constructor
  · rintro ⟨ret,_,_⟩
    exact ((run H ready).sound ret.property).1
  · intro valid
    obtain ⟨es,r,m,path,clean,cost,words⟩ := Owned.traceRun_unsigned
      ((run (s := start) H ready).complete valid) (by decide)
    exact ⟨⟨(es,r,m),path⟩,⟨clean,cost,words⟩,fun other _ => control_return_unique other _⟩

include ready in
/-- Any actual return, including one extracted from a longer preparation, passes
the local guard and has the indicated trace, cost and complete post-control memory. -/
theorem control_return_facts (ret : Returns SignedPrep.controls pub mac start mem) :
    (Padding.Layout.fromFrame (pub 0).val (readings mem)).Valid (readings mem) ∧ H.ReturnImage ret := by
  have valid := ((run H ready).sound ret.property).1
  obtain ⟨p,hp,_⟩ := (unique_return_iff_valid (start := start) H ready).2 valid
  exact ⟨valid,control_return_unique p ret ▸ hp⟩

section ControlFamily

variable {Team : Type*}

/-- Simultaneous returns from the real post-ownership banks, including every
team's complete event stream, final registers and word memory. -/
abbrev TeamControls (pub : Team → Arg → Word w) (mac : Team → TeamOpcode.Macros w 8)
    (reg : Team → Bank w) (mem : Team → Memory w) :=
  ∀ u, Returns SignedPrep.controls (pub u) (mac u) (reg u) (mem u)

/-- The exact relation of the native controls to a given physical condition.
Every returning family satisfies the image description, including families
extracted from longer preparations with arbitrary subsequent report choices. -/
structure ControlFamily (program : Team → Inputs) (pub : Team → Arg → Word w)
    (mac : Team → TeamOpcode.Macros w 8) (reg : Team → Bank w) (mem : Team → Memory w)
    (pins : Prop) : Prop where
  /-- Unique successful family including its physical trace and output conditions. -/
  unique : (∃! ret : TeamControls pub mac reg mem, ∀ u, (program u).ReturnImage (ret u)) ↔ pins
  /-- A simultaneous return exists exactly on the admitted physical assignments. -/
  returns : Nonempty (TeamControls pub mac reg mem) ↔ pins
  /-- Every returning family computes the specified outputs at all report inputs. -/
  images : ∀ ret : TeamControls pub mac reg mem, ∀ u, (program u).ReturnImage (ret u)

/-- On the actual four-stage entry operands, any returning family is the one
physical family singled out by the success condition. -/
theorem ControlFamily.of_ready {program : Team → Inputs} {publicWord : Team → Arg → Word w}
    {macros : Team → TeamOpcode.Macros w 8} {reg : Team → Bank w} {ram : Team → Memory w}
    {pins : Prop} (readyTeam : ∀ u, Ready (program u) (publicWord u 0).val (readings (ram u)) w)
    (unique : (∃! ret : TeamControls publicWord macros reg ram, ∀ u, (program u).ReturnImage (ret u)) ↔ pins) :
    ControlFamily program publicWord macros reg ram pins := by
  have images (ret : TeamControls publicWord macros reg ram) (u : Team) :=
    (control_return_facts (program u) (readyTeam u) (ret u)).2
  refine ⟨unique,⟨?_,?_⟩,images⟩
  · rintro ⟨ret⟩
    exact unique.mp ⟨ret,images ret,fun other _ => funext fun u => control_return_unique (other u) (ret u)⟩
  · intro passed
    exact ⟨(unique.mpr passed).exists.choose⟩

end ControlFamily

open VPVNP.MotifBase HostAddress Crossing Physical NativeIntervals

variable {Team : Type*} {n d blocks b h K s D m : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type}
variable {N : Network D P bits} {cell : N.Site → Cell} {interval : NativeIntervals.Layout}
variable {before dir : ℕ → ℕ} {ord : N.CrossingEdge cell ≃ Fin m} {row : Fin m ↪o Fin interval.count}
variable {cells : Cell ↪ ℕ} {label : Cell → Label (n+1) d} {hz : d^(n+1) = interval.alphabet}
variable (rows : PhysicalRows N cell interval before ord row cells label (productCode n d interval.alphabet hz))
variable (image : interval.Image before interval.count dir)
variable (cap : ∀ p, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
  (crossWidth N cell ∘ ord.symm) p ≤ blocks*(h*b))
variable {i : Fin (n+1)} {group : Fin d → Team} {number : Team ↪ ℕ}
variable {single : SingleSlot n d blocks (h*b) → Bool} {ends : Packet n d blocks → Ends n → Fin (h*b) → Bool}

section Teams

variable (program : Team → Inputs) (publicWord : Team → Arg → Word w)
variable (macros : Team → TeamOpcode.Macros w 8) (reg : Team → Bank w) (ram : Team → Memory w)

variable (readyTeam : ∀ t, Ready (program t) (publicWord t 0).val (readings (ram t)) w)
variable (banks : EndBanks i group (fun t => (Padding.Layout.fromFrame (publicWord t 0).val (readings (ram t))).packets)
  (fun t => (Padding.Layout.fromFrame (publicWord t 0).val (readings (ram t))).singles)
  (fun t => readings (ram t)) single ends K s)
variable (headers : ∀ t, Padding.TailHeader i group number t
  (Padding.Layout.fromFrame (publicWord t 0).val (readings (ram t))) (readings (ram t))
  (fun k => dir (interval.widths+k)) blocks b h K s)

include rows image readyTeam banks headers in
/-- A simultaneous returning control path exists precisely when the two physical
pins vanish on every unused slot. This path is unique as a dependent family
of actual traces, final register banks and word memories. -/
theorem team_returns_iff_pins :
    (∃! ret : ∀ t, Returns SignedPrep.controls (publicWord t) (macros t) (reg t) (ram t),
      ∀ t, (program t).ReturnImage (ret t)) ↔
    ∀ q ∉ Set.range (packedSlotEmbedding N cell ord label blocks (h*b) cap),
      readEnd single ends false q = false ∧ readEnd single ends true q = false := by
  have physical := Padding.valid_iff_pins (layout := fun t => Padding.Layout.fromFrame (publicWord t 0).val (readings (ram t)))
    rows image cap banks headers
  constructor
  · rintro ⟨ret,_,_⟩
    exact physical.mp fun t => (control_return_facts (program t) (readyTeam t) (ret t)).1
  · intro pins
    have valid := physical.mpr pins
    choose ret result using fun t => ((unique_return_iff_valid (start := reg t) (mac := macros t)
      (program t) (readyTeam t)).mpr (valid t)).exists
    exact ⟨ret,result,fun other _ => funext fun t => control_return_unique (other t) (ret t)⟩

end Teams

section Visits

variable (id : TableEntry n b h K s → ℕ) (program : Team → Inputs)
variable (publicWord : Team → Arg → Word w) (macros : Team → TeamOpcode.Macros w 8)
variable {initial : Team → Bank w} {input : Team → Memory w}
variable (v : ∀ t, SignedPrep.Visits id (publicWord t) (macros t) (initial t) (input t))

variable (readyTeam : ∀ t, Ready (program t) (publicWord t 0).val (readings (v t).owned.val.2.2) w)
variable (banks : EndBanks i group (fun t => (Padding.Layout.fromFrame (publicWord t 0).val (readings (v t).owned.val.2.2)).packets)
  (fun t => (Padding.Layout.fromFrame (publicWord t 0).val (readings (v t).owned.val.2.2)).singles)
  (fun t => readings (v t).owned.val.2.2) single ends K s)
variable (headers : ∀ t, Padding.TailHeader i group number t
  (Padding.Layout.fromFrame (publicWord t 0).val (readings (v t).owned.val.2.2)) (readings (v t).owned.val.2.2)
  (fun k => dir (interval.widths+k)) blocks b h K s)

include rows image readyTeam banks headers in
/-- Extract both zero pins from arbitrary returning signed preparations and identify
the precise memory, empty tape and positive trace at every actual report input. -/
theorem visits_control_pins :
    (∀ q ∉ Set.range (packedSlotEmbedding N cell ord label blocks (h*b) cap),
      readEnd single ends false q = false ∧ readEnd single ends true q = false) ∧
    ∀ t, (program t).ReturnImage (v t).controls := by
  have fact (t : Team) := control_return_facts (program t) (readyTeam t) (v t).controls
  have physical := Padding.valid_iff_pins
    (layout := fun t => Padding.Layout.fromFrame (publicWord t 0).val (readings (v t).owned.val.2.2))
    rows image cap banks headers
  exact ⟨physical.mp (fun t => (fact t).1),fun t => (fact t).2⟩

end Visits
end FiniteEvaluator.OpenSuffix

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorReportMatrices
section
/-! # Finite field matrices of native report returns

Flattening the actual chronological guesses bijects the report preparer's
returning histories with the tapes of the declared length. Splitting at the
owned-cell boundaries gives one bit-major field matrix per cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalResidueRAM TeamRAM
open TaskReadback (ReportTape Matrices)


variable {w : ℕ} {pub : Arg → Word w} {m : Memory w} {l : Layout} {rows : List Row}
variable (start : Start pub m l rows) (mac : TeamOpcode.Macros w 8) (s : Bank w)
local notation "Hist" => Returns prepareReports pub mac s m

include start

theorem cover (x : Hist) :
    let bs := x.val.1.flatMap Event.choices
    bs.length = capacity rows ∧ TraceOK x.val.1 bs x.val.1.length ∧
      traceCost x.val.1 ≤ setup.slots+ticks rows ∧ readings x.val.2.2 = image l (rebit rows bs) (readings m) :=
  prepare_cover pub mac s m l rows start.ptr start.seed start.frame start.control start.endHeaders
    start.headers start.rooms start.apart x.property

/-- Recover the chronological report guesses from a native return. Their length
is fixed by the owned-cell headers, including when the directory is empty. -/
def Start.returnTape (x : Hist) : ReportTape rows := ⟨_,(cover start mac s x).1⟩

theorem bijective : Function.Bijective (start.returnTape mac s) := by
  constructor
  · intro x y eq
    obtain ⟨trace,bank,mem⟩ := prepare_unique x.property y.property (congrArg Subtype.val eq)
    exact Subtype.ext (Prod.ext trace (Prod.ext bank mem))
  · intro tape
    have len := rebit_length rows tape.val
    have input := rebit_inputs l l.headers rows (readings m) tape.val tape.property.symm.le
      start.headers start.rooms start.apart
    obtain ⟨es,t,mt,run,tr,_,_⟩ := prepare_run pub mac s m l (rebit rows tape.val)
      start.ptr (len ▸ start.seed) start.frame start.control (len ▸ start.endHeaders) input
    refine ⟨⟨(es,t,mt),run⟩,Subtype.ext ?_⟩
    change es.flatMap Event.choices = tape.val
    rw [tr.2.1,bits_rebit,List.take_of_length_le tape.property.le]

/-- Each tape of the physical length gives exactly one complete native return. -/
noncomputable def Start.tapeEquiv : ReportTape rows ≃ Hist :=
  (Equiv.ofBijective _ (bijective start mac s)).symm

variable (F : Type*) [Fintype F] (fields : l.scalars=Fintype.card F)

include fields

/-- Every owned header reserves all binary places of all the field labels. -/
theorem Start.bit_length (i : Fin rows.length) : rows[i].bits.length=l.digits*Fintype.card F := by
  simpa only [fields,Nat.mul_comm] using (start.rooms i).2.2.2.2

/-- All complete native returns, indexed by a bit-major field matrix at every
owned global cell. The return contains the chronological events, final bank
and final memory. -/
noncomputable def Start.matrixEquiv : Matrices F l.digits rows ≃ Hist :=
  (TaskReadback.matrixEquiv F l.digits rows (start.bit_length F fields)).trans (start.tapeEquiv mac s)

/-- The trace has exactly the matrix tape's choices, positive signs and the
native time bound. The output memory is the full chronological write image. -/
theorem Start.matrixEquiv_spec (c : Matrices F l.digits rows) :
    let x := start.matrixEquiv mac s F fields c
    let bs := (TaskReadback.matrixEquiv F l.digits rows (start.bit_length F fields) c).val
    TraceOK x.val.1 bs x.val.1.length ∧ traceCost x.val.1 ≤ setup.slots+ticks rows ∧
      readings x.val.2.2 = image l (rebit rows bs) (readings m) := by
  intro x bs
  have tape := (start.tapeEquiv mac s).symm_apply_apply
    (TaskReadback.matrixEquiv F l.digits rows (start.bit_length F fields) c)
  have eq : x.val.1.flatMap Event.choices = bs := congrArg Subtype.val tape
  simpa only [eq] using (cover start mac s x).2

/-- Read the matrix of any genuine report return directly from its own events,
in the chronological owned-row order seen by the field evaluator. -/
theorem Start.matrixEquiv_recover (x : Hist) (i : Fin rows.length) :
    ((rebit rows (x.val.1.flatMap Event.choices))[i.val]'(by simp)).bits =
      FiniteScalarRounds.stream F ((start.matrixEquiv mac s F fields).symm x i) := by
  let c := (start.matrixEquiv mac s F fields).symm x
  have eq := (start.matrixEquiv_spec mac s F fields c).1.2.1
  simp only [c,Equiv.apply_symm_apply] at eq
  exact (congrArg (fun t : List Bool =>
    ((rebit rows t)[i.val]'(by rw [rebit_length]; exact i.isLt)).bits) eq).trans
      (TaskReadback.matrixEquiv_read F l.digits rows (start.bit_length F fields) c i)

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorReportMatrixReadback
section
/-! # Physical readback of the finite report matrices

At each owned global cell the returned memory contains the common report
length, two cleared supplemental counters, and one bit for every field label
and binary place. Later owned rows write disjoint physical locations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator TeamRAM



private theorem image_readback_at (l : Layout) (rows : List Row) (mem : ℕ → ℕ) (i : Fin rows.length)
    (sep : rows[i].Separated l)
    (later : ∀ j : Fin rows.length, i < j → ∀ a, ¬ rows[i].Outside l a → rows[j].Outside l a) :
    let mt := image l rows mem
    let r := rows[i]
    mt (l.tails+r.number) = r.bits.length ∧ mt (l.counters+2*r.number) = 0 ∧
      mt (l.counters+2*r.number+1) = 0 ∧ ∀ k : Fin r.bits.length, mt (r.start+k.val) = r.bits[k].toNat := by
  have split : rows.take i.val ++ rows[i.val] :: rows.drop (i.val+1) = rows := by
    rw [List.getElem_cons_drop i.isLt,List.take_append_drop]
  have endAt := final_readback l (rows.take i.val) (rows.drop (i.val+1)) rows[i.val] mem sep
  rw [split] at endAt
  apply endAt
  intro z hz a h
  obtain ⟨j,rfl⟩ := List.get_of_mem hz
  have lim := j.isLt.trans_eq (show (rows.drop (i.val+1)).length = rows.length-(i.val+1) by simp)
  let k : Fin rows.length := ⟨i.val+1+j.val,by omega⟩
  have lt : i < k := by change i.val < i.val+1+j.val; omega
  simpa only [List.get_eq_getElem,List.getElem_drop,Fin.getElem_fin,k,Fin.val_mk] using later k lt a h

private theorem Row.SameShape.outside {r s : Row} (same : r.SameShape s) (l : Layout) (a : ℕ) :
    r.Outside l a ↔ s.Outside l a := by
  obtain ⟨number,base,canonical,length⟩ := same
  simp only [Row.Outside,Row.start,number,base,canonical,length]

private theorem Row.SameShape.separated {r s : Row} (same : r.SameShape s) (l : Layout) :
    r.Separated l ↔ s.Separated l := by
  obtain ⟨number,base,canonical,length⟩ := same
  simp only [Row.Separated,Row.start,number,base,canonical,length]

private theorem stream_at {F : Type*} [Fintype F] {d : ℕ} (c : FiniteScalarRounds.Index F → Fin d → Bool)
    (v : FiniteScalarRounds.Index F) (k : Fin d) :
    (FiniteScalarRounds.stream F c)[(finProdFinEquiv (k,v)).val]'(by
      rw [FiniteScalarRounds.stream_length]; exact (finProdFinEquiv (k,v)).isLt) = c v k := by
  have stream : FiniteScalarRounds.stream F c = List.ofFn fun j : Fin (d*Fintype.card F) =>
      c (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).1 := OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.reportBits_eq c
  simp only [stream,List.getElem_ofFn,Fin.eta,Equiv.symm_apply_apply]

variable {w : ℕ} {pub : Arg → Word w} {m : Memory w} {l : Layout} {rows : List Row}

/-- An arbitrary real return preserves every address outside the public row
footprints. Report guesses can alter the words inside each footprint only. -/
theorem Start.output_outside (start : Start pub m l rows) {mac : TeamOpcode.Macros w 8} {s : Bank w}
    (x : Returns prepareReports pub mac s m) (a : ℕ) (outside : ∀ i : Fin rows.length, rows[i].Outside l a) :
    readings x.val.2.2 a = readings m a := by
  let tape := start.returnTape mac s x
  have result := prepare_cover pub mac s m l rows start.ptr start.seed start.frame start.control
    start.endHeaders start.headers start.rooms start.apart x.property
  rw [result.2.2.2]
  apply image_outside
  intro r hr
  obtain ⟨j,rfl⟩ := List.get_of_mem hr
  let i := Fin.cast (rebit_length rows tape.val) j
  exact ((shape rows tape.val tape.property.symm.le i).outside l a).mp (outside i)

/-- The actual output bank of a matrix-indexed return, at the exact physical
addresses belonging to the selected owned cell. The separation hypotheses
concern only the addresses and lengths in the original public rows. -/
theorem Start.matrixEquiv_readback (start : Start pub m l rows) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (F : Type*) [Fintype F] (fields : l.scalars=Fintype.card F) (c : TaskReadback.Matrices F l.digits rows)
    (i : Fin rows.length) (sep : rows[i].Separated l)
    (later : ∀ j : Fin rows.length, i < j → ∀ a, ¬ rows[i].Outside l a → rows[j].Outside l a) :
    let mt := readings (start.matrixEquiv mac s F fields c).val.2.2
    let r := rows[i]
    mt (l.tails+r.number) = l.digits*Fintype.card F ∧ mt (l.counters+2*r.number) = 0 ∧
      mt (l.counters+2*r.number+1) = 0 ∧ ∀ v k, mt (r.start+(finProdFinEquiv (k,v)).val) = (c i v k).toNat := by
  let tape := TaskReadback.matrixEquiv F l.digits rows (start.bit_length F fields) c
  let fresh := rebit rows tape.val
  have len : fresh.length = rows.length := rebit_length ..
  let idx := Fin.cast len.symm i
  have same (j : Fin rows.length) := shape rows tape.val tape.property.symm.le j
  have head : rows[i].SameShape fresh[idx] := same i
  have separated := (head.separated l).mp sep
  have later' (j : Fin fresh.length) (lt : idx < j) (a : ℕ) (h : ¬ fresh[idx].Outside l a) : fresh[j].Outside l a :=
    ((same (Fin.cast len j)).outside l a).mp (later (Fin.cast len j) lt a (fun old => h ((head.outside l a).mp old)))
  have read := image_readback_at l fresh (readings m) idx separated later'
  have bits : fresh[idx].bits = FiniteScalarRounds.stream F (c i) :=
    TaskReadback.matrixEquiv_read F l.digits rows (start.bit_length F fields) c i
  intro mt r
  have output : mt = image l fresh (readings m) := (start.matrixEquiv_spec mac s F fields c).2.2
  rw [output]
  change image l fresh (readings m) (l.tails+rows[i].number) = _ ∧ _
  have num : r.number = fresh[idx].number := head.1
  have beg : r.start = fresh[idx].start := congrArg₂ Nat.add head.2.1 head.2.2.1
  refine ⟨(congrArg (fun n => image l fresh (readings m) (l.tails+n)) num).trans
    (read.1.trans (head.2.2.2.symm.trans (start.bit_length F fields i))),?_,?_,?_⟩
  · rw [num]; exact read.2.1
  · rw [num]; exact read.2.2.1
  · intro v k
    let j := finProdFinEquiv (k,v)
    have size : j.val < fresh[idx].bits.length := by rw [bits,FiniteScalarRounds.stream_length]; exact j.isLt
    have bit := read.2.2.2 ⟨j.val,size⟩
    rw [beg,bit]
    have value := congrArg (fun bs : List Bool => bs[j.val]?) bits
    rw [List.getElem?_eq_getElem size,List.getElem?_eq_getElem (by rw [FiniteScalarRounds.stream_length]; exact j.isLt)] at value
    exact congrArg Bool.toNat ((Option.some.inj value).trans (stream_at (c i) v k))

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorControlReportMatrix
section
/-! # Scalar reports at the original controlled receive banks

Every native scalar-report return preserves the previously delivered input of
each owned cell. Its fresh matrix follows that prefix in the global cell's
allocated receive bank. Both the lower public words and the later four-word
and six-word directories survive the report stores.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalTallyAllocation

variable {w scalars digits : ℕ} {ctl : CellControlRows.Layout} {source : ℕ → ℕ}
variable {pre : BeforeTasks} {banks : CellBanks.Layout} {pub : Arg → Word w} {m : Memory w}
variable {mac : TeamOpcode.Macros w 8} {s : Bank w}
local notation "rows" => controlRows ctl source scalars digits
local notation "l" => allocatedLayout pre ctl.frame ctl.control scalars digits
local notation "Hist" => Returns prepareReports pub mac s m
variable (start : Start pub m (allocatedLayout pre ctl.frame ctl.control scalars digits)
  (controlRows ctl source scalars digits))
variable (inBank : ∀ i : Fin (controlRows ctl source scalars digits).length,
  (controlRows ctl source scalars digits)[i].InBank banks)
variable (count : banks.cells ≤ pre.bound.cells) (before : banks.bankStart+banks.cells*banks.stride ≤ pre.start)

include inBank count before in
/-- Recover an arbitrary report return's field matrices at the true global
cell's allocated tail, zero counters, and bit-major receive addresses. -/
theorem control_matrix_readback (F : Type*) [Fintype F] (fields : scalars = Fintype.card F)
    (x : Hist) (i : Fin (rows).length) :
    let r := rows[i]
    let mt := readings x.val.2.2
    let c := (start.matrixEquiv mac s F fields).symm x
    mt (pre.tailWidths+r.number) = digits*Fintype.card F ∧ mt (pre.counters+2*r.number) = 0 ∧
      mt (pre.counters+2*r.number+1) = 0 ∧ ∀ v k, mt (r.start+(finProdFinEquiv (k,v)).val) = (c i v k).toNat := by
  let c := (start.matrixEquiv mac s F fields).symm x
  have separated : rows[i].Separated (l) := row_separated_le (inBank i) count before
  have later (j : Fin (rows).length) (lt : i < j) (a : ℕ) (hit : ¬ rows[i].Outside (l) a) : rows[j].Outside (l) a :=
    row_apart_le (inBank i) (inBank j) count before (fun eq => lt.ne (controlRow_injective eq)) a hit
  have seen := start.matrixEquiv_readback mac s F fields c i separated later
  simp only [c,Equiv.apply_symm_apply] at seen
  simpa only [allocatedLayout] using seen

include start inBank before in
/-- All the old canonical bits of this same globally owned cell remain in
its supplied bank, immediately before the newly appended field report. -/
theorem control_matrix_prefix (x : Hist) (i : Fin (rows).length) (j : ℕ) (inside : j < rows[i].canonical) :
    readings x.val.2.2 (rows[i].base+j) = readings m (rows[i].base+j) := by
  apply start.output_outside
  intro k
  exact supplied_outside_of_banks (inBank i) (inBank k) before
    (fun eq => congrArg (fun j : Fin (rows).length => rows[j]) (controlRow_injective eq)) inside

include start inBank before in
/-- All words below the original receive banks survive every possible native
report history, including the public frame, geometry and owner columns there. -/
theorem control_matrix_low (x : Hist) (a : ℕ) (low : a < banks.bankStart) : readings x.val.2.2 a = readings m a := by
  apply start.output_outside
  intro i
  have base := (inBank i).2.1
  have lo : banks.bankStart ≤ rows[i].base := by rw [base]; exact Nat.le_add_right ..
  have tail : pre.tailWidths = pre.start := rfl
  have counts : pre.start ≤ pre.counters := by
    simp only [BeforeTasks.counters,BeforeTasks.supplement,BeforeTasks.tailWidths]
    omega
  simp only [Row.Outside,Row.start,allocatedLayout]
  omega

include start inBank count before in
/-- The four-word and six-word control tables and all later addresses survive
the report pass even when the public cell reservation has unused entries. -/
theorem control_matrix_directory (x : Hist) (a : ℕ) (high : pre.four ≤ a) : readings x.val.2.2 a = readings m a :=
  start.output_outside x a (fun i => beyond_four_outside_le (inBank i) count before high)

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorScalarReportDirectory
section
/-! # Native finite matrices at the allocated owned cells -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalTallyAllocation DiagonalResidueRAM

/-- The true scalar report start and receiving banks at the output of the
control publisher, including any unused global cell reservations. -/
structure Directory {w : ℕ} (pub : Arg → Word w) (m : Memory w) (pre : BeforeTasks) (banks : CellBanks.Layout)
    (ctl : CellControlRows.Layout) (source : ℕ → ℕ) (scalars digits : ℕ) : Prop where
  start : Start pub m (allocatedLayout pre ctl.frame ctl.control scalars digits) (controlRows ctl source scalars digits)
  inBank : ∀ i : Fin (controlRows ctl source scalars digits).length, (controlRows ctl source scalars digits)[i].InBank banks
  cells : banks.cells ≤ pre.bound.cells
  before : banks.bankStart+banks.cells*banks.stride ≤ pre.start

variable {w scalars digits : ℕ} {pub : Arg → Word w} {m : Memory w} {pre : BeforeTasks} {banks : CellBanks.Layout}
variable {ctl : CellControlRows.Layout} {source : ℕ → ℕ} {s : Bank w} {mac : TeamOpcode.Macros w 8}
variable (d : Directory pub m pre banks ctl source scalars digits) (F : Type*) [Fintype F] (fields : scalars=Fintype.card F)
local notation "rows" => controlRows ctl source scalars digits
local notation "hist" => Returns prepareReports pub mac s m

/-- All native finite report returns are the actual chronological bit-major
matrices. Each returned cell records the exact public tail length, both cleared
counters, and the bit at every allocated scalar address. -/
theorem Directory.matrix_returns :
    let E := d.start.matrixEquiv mac s F fields
    (∀ x : hist, let values := E.symm x
      TraceOK x.val.1 ((TaskReadback.matrixEquiv F digits (rows) (d.start.bit_length F fields)) values).val x.val.1.length ∧
        traceCost x.val.1 ≤ setup.slots+ticks (rows) ∧
        ∀ i : Fin (rows).length,
          ((rebit (rows) (x.val.1.flatMap TeamRAM.Event.choices))[i.val]'(by simp)).bits = FiniteScalarRounds.stream F (values i)) ∧
    (∀ (x : hist) (i : Fin (rows).length), let mt := readings x.val.2.2
      let r := rows[i]
      mt (pre.tailWidths+r.number)=digits*Fintype.card F ∧ mt (pre.counters+2*r.number)=0 ∧
        mt (pre.counters+2*r.number+1)=0 ∧
          ∀ v k, mt (r.start+(finProdFinEquiv (k,v)).val)=((E.symm x) i v k).toNat) := by
  intro E
  constructor
  · intro x values
    have result := d.start.matrixEquiv_spec mac s F fields values
    have he : d.start.matrixEquiv mac s F fields values=x := Equiv.apply_symm_apply E x
    simp only [he] at result
    exact ⟨result.1,result.2.1,fun i => d.start.matrixEquiv_recover mac s F fields x i⟩
  · exact control_matrix_readback d.start d.inBank d.cells d.before F fields

include d

/-- An arbitrary report return retains the whole primary, geometry and owner
region below the receiving banks, including owners of other teams. -/
theorem Directory.low (x : hist) (a : ℕ) (ha : a < banks.bankStart) :
    readings x.val.2.2 a=readings m a := control_matrix_low d.start d.inBank d.before x a ha

/-- The six native header words and every later reserved directory word survive
the scalar report return. -/
theorem Directory.directory_word (x : hist) (a : ℕ) (ha : pre.four ≤ a) :
    readings x.val.2.2 a=readings m a := control_matrix_directory d.start d.inBank d.cells d.before x a ha

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteProfilePublication
section
/-! # Publishing the real finite candidate's delivery rows after its unique prefix

The finite bootstrap installs its ordinary demand pointer and all routing extension words.
Its guarded geometry outputs the actual network arrays and secondary controls. Two native
passes then place the immutable private data and publish the occupied seven-word requests.
The next scheduler reads the original processor rows and the same broadcast declaration.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM VerifierNetwork RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Crossing Packing Packing.RoutingOutputs Diagonal.ExternalSew.FieldExport PackedHistoryCircuit GeometryAdvice
open GeometryFrameEncoding DiagonalResidueRAM

variable {R r lit link inner n W nt ng : ℕ} {Edge : Type} {Q Γ : Type} {K : Type*} [Field K]
variable (G : Wiring R r lit 0 link inner n Edge) (L : Routing.WireLayout (R+1) r link) (u : Fin (R+1))
variable (ext : Exterior R r link → Bool) (bank : Bank W) (lib : Fin 8 → TeamSite.Macro Q Γ nt ng)
variable (ret : FieldProcessor.Returns Q Γ K nt 8) (fuel : ℕ)
variable {dim s m p C d k b o : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {S Z : Type*} [Fintype S] [Fintype Z]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
/-- On an actual accepted finite profile, run the private placement and demand scanner
in one RAM, retaining the routed inputs and cube header at their real addresses. -/
theorem FrontReceipt.publish_image (o v : ℕ) (gapIndex : 8<v) (D : Directory.Layout) (N : Network dim P bits) (cell : N.Site → Fin C)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin p)
    (F : CellAddressCircuit.Fields s m p C d k b Z) (input : Z → Bool)
    (rep : CellAddressPhysical.Represents N cell aux siteID edgeID portID F input)
    (ids : ∀ c, (F.cells c).val = c.val) (wireFit : ∀ c,
      CellAddresses.guessedSize N cell c+CellAddresses.siteSize N cell c aux+CellAddresses.suppliedSize N cell c < 2^b)
    (original : Fin D.entries → N.Site) (live : Fin (D.teams*D.sites) → P)
    (controls : Fin v → Fin (2^b))
    (other : Arg → Word W) (old : Fin 81 → Word W) (start reserve gates off ell extent pinClock : ℕ)
    (headerBits : List Bool) (length : headerBits.length=L.header) :
    let a := ProfileArena.arena G L ([] : List (Word W))
    let liveCount := D.teams*D.sites
    let outputs := m*3+(RoutingOutputs.count m C D.entries liveCount+((C+(D.entries+C))+(v+o)))
    let fresh := a.next+7*D.candidates
    let origin := Allocation.dest fresh reserve gates outputs b
    let extra := Allocation.fields (controlsExtension (directoryFields old D) origin m C D.entries liveCount)
      fresh reserve gates outputs b off ell
    let ops := ProfileArena.operands G L ([] : List (Word W)) extra Fin.elim0 start u
    let pub := ops.bank (core (withDemandBase other a.next) origin m C)
    let f := G.transferFrame u L.header a.broadcastBase
    let fields := G.processorFields u Fin.elim0 ext a.ibase a.hbase a.dense
    let native := TeamSiteEvents.macros lib fuel
    let t := bases origin m C D.entries
    let pl := privateLayout a.frame origin m C D.entries D.description (controls ⟨8,gapIndex⟩).val
    ops.Fits W → D.teams = ops.layout.teams ∧ D.processors = ops.layout.processors ∧
      D.literal = ops.layout.literal ∧ D.link = ops.layout.link →
    D.DestinationBounds → 0<D.teams → 0<D.fields → D.processors≤D.sites → D.entries≤liveCount →
    D.fields-1<2^W → controlsBase origin m C D.entries liveCount+8<2^W →
    (∀ c, CellAddresses.suppliedSize N cell c+(controls ⟨8,gapIndex⟩).val+D.entries*D.description ≤ extent) →
    Directory.ISA.wordBound (Directory.ISA.placementBound D t.privatePairs t.livePairs extent) < 2^W →
    ∀ words : Fin outputs → ℕ, ∀ z : Returns profileFront pub native bank (processorMemory fields W),
      FrontReceipt G u ext a.ibase a.hbase a.dense L.header a.broadcastBase pub bank lib ret fuel z a.copied extra
        headerBits pinClock fresh origin words →
      Image F (siteID ∘ original) (portID ∘ live) input origin (readings z.val.2.2) →
      readings z.val.2.2 (controlsBase origin m C D.entries liveCount+8) = (controls ⟨8,gapIndex⟩).val → ∃ (es fs : List (TeamRAM.Event W)) (midReg finalReg : Bank W) (mid : Memory W),
      let rows := D.directory (Directory.ISA.placement (readings mid) t.privatePairs) (Directory.ISA.placement (readings mid) t.livePairs)
      let result := Directory.ISA.publish mid a.frame a.next rows
      Runs pub native PrivatePlacement.program z.val.2.1 z.val.2.2 es midReg mid ∧ pl.Image (readings z.val.2.2) D.entries (readings mid) ∧
      Runs pub native Directory.ISA.program midReg mid fs finalReg result ∧
      Runs pub native (.seq PrivatePlacement.program Directory.ISA.program) z.val.2.1 z.val.2.2 (es++fs) finalReg result ∧
      traceCost (es++fs) ≤ deliveryScanTicks D.entries D.teams D.sites ∧ (∀ ev ∈ es++fs, ev.choices = [] ∧ ev.sign = .plus) ∧
      ProfileRouteInputs fields f pub (Pins.extendGuess (noPin G u a.ibase a.hbase a.dense)) result ∧
      LocalRow.BootPins pub f extra headerBits result := by
  intro a liveCount outputs fresh origin extra ops pub f fields native t pl fit dims bounds teams positive sites originalCap fieldFit
    controlRoom cap wordRoom words z receipt img reportGap
  have base : (pub 0).val = a.frame := ops.frameBase_word _ fit
  have fr : a.frame+112 ≤ a.broadcastBase := by change a.frame+112≤a.frame+112+a.copied; omega
  have index : a.broadcastBase+L.header = a.ibase := rfl
  have last : a.ibase+a.count = a.hbase := rfl
  have limit : a.hbase+a.count = a.next := rfl
  have count : (G.pinLayout u a.ibase a.hbase a.dense).count = a.count := rfl
  have prior : a.next+7*D.candidates ≤ origin := by dsimp only [origin,fresh,Allocation.dest,Allocation.temp]; omega
  have sourceData := receipt.route_sources G u ext a.ibase a.hbase a.dense L.header a.broadcastBase pub bank lib ret fuel
    (base ▸ fr) (by omega) (by omega) (by dsimp only [fresh]; rw [count]; omega)
  obtain ⟨inputs,ordinary,extension⟩ := sourceData
  have routing := routing_frame_of_words ops (withDemandBase other a.next) (directoryFields old D) origin m C D.entries liveCount
    fresh reserve gates outputs b off ell z.val.2.2 (by omega) ordinary extension
  let upper := Directory.ISA.placementBound D t.privatePairs t.livePairs extent
  have small : upper < 2^W := by
    have bound : 32*(upper+1)^4<2^W := wordRoom
    nlinarith only [bound,Nat.zero_le (upper^4),Nat.zero_le (upper^3),Nat.zero_le (upper^2)]
  have size : D.entries<2^W ∧ D.sites<2^W ∧ D.block<2^W ∧ D.description<2^W ∧ D.fields-1<2^W := by
    dsimp only [upper,Directory.ISA.placementBound,Directory.Layout.candidates] at small; omega
  obtain ⟨head,ptr,dh⟩ := routing_directory old D routing size
  have low : a.next < 2^W := by dsimp only [controlsBase,bases] at controlRoom; omega
  obtain ⟨shape,demandBase⟩ := decoded_demand_header D ops other a.next origin m C z.val.2.2 dims fit low positive ordinary dh
  have made := img.publish_directory D N cell aux siteID edgeID portID F rep ids wireFit original live origin a.next
    (controls ⟨8,gapIndex⟩).val extent pub native z.val.2.1 z.val.2.2 head shape demandBase (by rw [ptr]; exact reportGap)
    (by rw [ptr]; exact controlRoom) (by rw [base]; omega) prior bounds teams positive sites originalCap cap wordRoom
  rw [base] at made
  obtain ⟨es,fs,midReg,finalReg,mid,p1,place,p2,joined,paid,plain⟩ := made
  refine ⟨es,fs,midReg,finalReg,mid,p1,place,p2,joined,paid,plain,?_⟩
  let rows := D.directory (Directory.ISA.placement (readings mid) t.privatePairs) (Directory.ISA.placement (readings mid) t.livePairs)
  have keep := directoryPublished_low rows place ((Nat.le_add_right ..).trans prior)
  have inputLength : fields.header.length = a.frame := by
    rw [Pins.ProcessorFields.header_length]
    change r*((G.program.length+lit)+(R+1-1)*link+(G.program.length+lit)) = r*(2*(G.program.length+lit)+(R+1-1)*link)
    ring
  have pinInput : ProfileRouteInputs fields f pub (Pins.extendGuess (noPin G u a.ibase a.hbase a.dense))
      (Directory.ISA.publish mid a.frame a.next rows) := by
    apply inputs.congr
    · intro i hi; rw [inputLength] at hi; exact keep i (by omega) (by omega)
    · intro i hi; change i<a.count at hi; exact keep _ (by change a.ibase+i<a.next; omega) (by change a.ibase+i ≠ a.frame+9; omega)
    · intro j hj; rw [base]; simp only [List.mem_cons,List.not_mem_nil,or_false] at hj; exact keep _ (by omega) (by omega)
  refine ⟨pinInput,⟨pinInput.broadcast.1,pinInput.broadcast.2.1,pinInput.broadcast.2.2.2.2.2.2,fun j => ?_,fun j => ?_⟩⟩
  · have hj := j.isLt
    rw [base] at extension ⊢
    exact (keep _ (by omega) (by omega)).trans (extension j)
  · have hj := j.isLt
    have valid : j.val < L.header := hj.trans_eq length
    exact (keep _ (by change a.broadcastBase+j.val<a.next; omega) (by change a.broadcastBase+j.val ≠ a.frame+9; omega)).trans
      (receipt.headerAt j)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
/-- On an actual accepted finite profile, run the private placement and demand scanner
in one RAM, retaining the routed inputs and cube header at their real addresses. -/
theorem FrontReceipt.publish_demands (D : Directory.Layout) (N : Network dim P bits) (cell : N.Site → Fin C)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin p)
    (F : CellAddressCircuit.Fields s m p C d k b (S ⊕ Bool)) (source : Frame Z S) (input : Z → Bool)
    (rep : CellAddressPhysical.Represents N cell aux siteID edgeID portID F ((withSewnFields source).eval input))
    (ids : ∀ c, (F.cells c).val = c.val) (wireFit : ∀ c,
      CellAddresses.guessedSize N cell c+CellAddresses.siteSize N cell c aux+CellAddresses.suppliedSize N cell c < 2^b)
    (hk : k ≤ b) (width : b ≤ W) (original : Fin D.entries → N.Site) (live : Fin (D.teams*D.sites) → P)
    (controls : Fin 28 → Fin (2^b)) (rest : Frame (S ⊕ Bool) (Outputs o b))
    (other : Arg → Word W) (old : Fin 81 → Word W) (start reserve gates off ell extent pinClock : ℕ)
    (headerBits : List Bool) (length : headerBits.length=L.header) :
    let a := ProfileArena.arena G L ([] : List (Word W))
    let liveCount := D.teams*D.sites
    let outputs := m*3+(RoutingOutputs.count m C D.entries liveCount+((C+(D.entries+C))+(28+o)))
    let fresh := a.next+7*D.candidates
    let origin := Allocation.dest fresh reserve gates outputs b
    let extra := Allocation.fields (controlsExtension (directoryFields old D) origin m C D.entries liveCount)
      fresh reserve gates outputs b off ell
    let ops := ProfileArena.operands G L ([] : List (Word W)) extra Fin.elim0 start u
    let pub := ops.bank (core (withDemandBase other a.next) origin m C)
    let f := G.transferFrame u L.header a.broadcastBase
    let fields := G.processorFields u Fin.elim0 ext a.ibase a.hbase a.dense
    let native := TeamSiteEvents.macros lib fuel
    let words := fun i => ParseBatchSort.value (fun j => (controlEmitter F hk (siteID ∘ original) (portID ∘ live)
      rest source controls).eval input (i,j))
    let t := bases origin m C D.entries
    let pl := privateLayout a.frame origin m C D.entries D.description (controls 8).val
    ops.Fits W → D.teams = ops.layout.teams ∧ D.processors = ops.layout.processors ∧
      D.literal = ops.layout.literal ∧ D.link = ops.layout.link →
    D.DestinationBounds → 0<D.teams → 0<D.fields → D.processors≤D.sites → D.entries≤liveCount →
    D.fields-1<2^W → controlsBase origin m C D.entries liveCount+8<2^W →
    (∀ c, CellAddresses.suppliedSize N cell c+(controls 8).val+D.entries*D.description ≤ extent) →
    Directory.ISA.wordBound (Directory.ISA.placementBound D t.privatePairs t.livePairs extent) < 2^W →
    ∀ z : Returns profileFront pub native bank (processorMemory fields W),
      FrontReceipt G u ext a.ibase a.hbase a.dense L.header a.broadcastBase pub bank lib ret fuel z a.copied extra
        headerBits pinClock fresh origin words → ∃ (es fs : List (TeamRAM.Event W)) (midReg finalReg : Bank W) (mid : Memory W),
      let rows := D.directory (Directory.ISA.placement (readings mid) t.privatePairs) (Directory.ISA.placement (readings mid) t.livePairs)
      let result := Directory.ISA.publish mid a.frame a.next rows
      Runs pub native PrivatePlacement.program z.val.2.1 z.val.2.2 es midReg mid ∧ pl.Image (readings z.val.2.2) D.entries (readings mid) ∧
      Runs pub native Directory.ISA.program midReg mid fs finalReg result ∧
      Runs pub native (.seq PrivatePlacement.program Directory.ISA.program) z.val.2.1 z.val.2.2 (es++fs) finalReg result ∧
      traceCost (es++fs) ≤ deliveryScanTicks D.entries D.teams D.sites ∧ (∀ ev ∈ es++fs, ev.choices = [] ∧ ev.sign = .plus) ∧
      ProfileRouteInputs fields f pub (Pins.extendGuess (noPin G u a.ibase a.hbase a.dense)) result ∧
      LocalRow.BootPins pub f extra headerBits result := by
  intro a liveCount outputs fresh origin extra ops pub f fields native words t pl fit dims bounds teams positive sites originalCap fieldFit
    controlRoom cap wordRoom z receipt
  obtain ⟨img,_,control⟩ := profile_controls F hk (siteID ∘ original) (portID ∘ live) rest source controls input origin z.val.2.2 width receipt.rows
  exact FrontReceipt.publish_image G L u ext bank lib ret fuel o 28 (by decide) D N cell aux siteID edgeID portID F
    ((withSewnFields source).eval input) rep ids wireFit original live controls other old start reserve gates off ell extent
    pinClock headerBits length fit dims bounds teams positive sites originalCap fieldFit controlRoom cap wordRoom words z receipt img (control 8)

end FiniteDiagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalEnriched
section
/-!
# Compiled terminal rounding on the complete stored state

The input directory may be part of an enriched state whose history includes
data beyond its placed tensor network. The motion computed on each such
histogram supplies both the calibrated physical output and the exact
flattened route rows used by the next epoch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SiteSchedule

open Shortening Shortening.Adaptive Shortening.Catalog Epoch Epoch.Round Cover Crossing Terminal Shortening.PublicSegments
open VPVNP.VerifierNetwork (Frame)
open scoped Classical
attribute [local instance] portFintype

universe u v

variable {D m q : ℕ} [NeZero D] {K : Type v} [Field K] {e : PaidIdentity K D m}
    {S : SiteSchedule e} {enum : Fin q ≃ Cube D} {d V E w : ℕ} {Data : Type} [Fintype Data]
    {field : FieldBit (↥(S.source.catalog S.rounds)) (Cube D) (S.level d S.rounds+1) → Data}
    {f : Frame (Terminal.Input Data V E w)
      (Selected D S.motions ↥(allowedMoves (Cube D) S.budget) q (d+2) V E w)}
    {P : Type} [Fintype P] {bits : P → ℕ} {states : ℕ → Type u}
    {view : S.GeometricView d P bits states} {F : S.EnrichedProgram d view}

/-- The public frame on the actual enriched terminal data chooses the common
motion for each complete histogram. The same enriched physical output meets
the calibrated potential and exact tensor bounds, and realizes every public
route row after flattening the exterior ports. -/
theorem RunsEnriched.withReturnedRows (runs : S.RunsEnriched.{u,v} d)
    (cert : S.TerminalFrame enum d V E w field f)
    (placed : ∀ z, PlacedAt (S.source.catalog S.rounds) S.radius (view S.rounds z))
    (measure : ∀ i c, Nonempty (Stage.Measurements (F.stage i c) S.positiveFanIn S.saving S.tolerance
      (S.source.pattern i).mean (S.source.pattern i).motion)) (save : F.SaveNames)
    (flat : Fin (S.fanIn^S.rounds) → states 0)
    (initial : ∀ i, InitialSites (view 0 (flat i)) S.budget S.radius_pos)
    (dir : ∀ i : F.Hist flat, Directory (F.terminal flat i) V E)
    (x : F.Hist flat → Terminal.Input Data V E w → Bool)
    (reads : ∀ i, (dir i).Reads (S.source.catalog S.rounds) field (x i)) :
    ∃ (σ : F.Hist flat → Cube D → Fin S.motions) (out : EnrichedOutput F flat initial σ),
      (∀ i, S.Minimizes (F.terminal flat i) (σ i)) ∧ ∀ i,
      (∀ τ, f.eval (x i) (.inl τ) = decide (τ=σ i)) ∧
      RouteRows.Ready enum (flattenPack S.rounds (F.terminal flat i).pack) (out.out i).routes.flatten
        (boundaryRows (dir i)).flatten (dir i).dummy (f.eval (x i) ∘ Sum.inr) := by
  choose σ hm flags row using fun i => cert (dir i) (x i) (reads i)
  obtain ⟨out⟩ := runs view F placed measure save flat initial σ hm
  refine ⟨σ,out,hm,fun i => ⟨flags i,?_⟩⟩
  exact ((row i).ready (out.out i).routes (out.origins i) (out.charges i) (out.first i)).flatten

/-- The public rows of a prescribed enriched execution at the ordinary
expansion ordinal, with all exterior attachments in row-major order. -/
theorem TerminalFrame.enrichedReturnedRows (cert : S.TerminalFrame enum d V E w field f)
    {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
    {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget} (run : EnrichedExecution F input route)
    (j : Fin run.expansion.terms) (dir : Directory (F.terminal run.flat (run.enum j)) V E)
    (x : Terminal.Input Data V E w → Bool) (reads : dir.Reads (S.source.catalog S.rounds) field x)
    (selected : f.eval x (.inl (run.selected (run.enum j))) = true) :
    RouteRows.Ready enum (run.expansion.pack j) (run.expansion.routes j)
      (boundaryRows dir).flatten dir.dummy (f.eval x ∘ Sum.inr) := by
  obtain ⟨σ,_,flags,row⟩ := cert dir x reads
  have heq : run.selected (run.enum j) = σ := of_decide_eq_true ((flags _).symm.trans selected)
  subst σ
  exact (row.ready (run.output.out (run.enum j)).routes (run.output.origins (run.enum j))
    (run.output.charges (run.enum j)) (run.output.first (run.enum j))).flatten

end PackedHistoryCircuit.Normalized.SiteSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamSiteTimedGeometry
section
/-! # Physical geometry for the trusted private timer and the sewn parse table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP UniversalMachine TeamScales TeamContraction TeamContraction.ProcessorSlots TeamSite Filter



/-- One team exponent suffices for every fixed processor table, including the
table with a trusted timer. All startup words, both literal copies and the actual
interior sorting edges fit, uniformly in the number of exterior teams. -/
theorem eventually_programGeometry (D : ℕ) {α ξ : ℝ} (hα : α < 3) (hξ : 0 < ξ)
    (hsmall : ξ < 3/2) (horder : ξ ≤ α) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ {pc reg args routines m g : ℕ} {Q Γ : Type} [Fintype Q]
      (_P : TeamOpcode.Program pc reg args routines) (_lib : Fin routines → Macro Q Γ m g)
      (physical : Program), ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 0 < r →
        (r : ℝ) ≤ (2 : ℝ)^((n : ℝ)^ω) → ∀ other : ℕ,
        Scale physical pc reg args α ξ r n other (logWidth r n^(D+1)) (Wires.sortExponent (block ξ n)) := by
  obtain ⟨u,hu,sites⟩ := eventually_siteGeometry D hα hξ hsmall horder
  obtain ⟨v,hv,caps⟩ := exists_common_exponent (D+1) hα hξ
  refine ⟨min u v,lt_min hu hv,?_⟩
  intro pc reg args routines m g Q Γ inst P lib physical
  let C := 2*((programPrefix physical).length+args+reg+48)
  filter_upwards [sites P lib,caps C,eventually_ge_atTop 1] with n site cap hn
  intro r hr bound other
  have geo := site r hr (admissible_smaller hn (min_le_left ..) bound) other
  have room := (cap r hr (admissible_smaller hn (min_le_right ..) bound)).1
  have wide : logWidth r n ≤ logWidth r n^(D+1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (log_dominates hr hn).1 (show 1 ≤ D+1 by omega)
  apply Scale.of_reserved P lib physical geo
  exact (Nat.mul_le_mul_left 2 (start_le physical args reg r _ n hr hn wide)).trans (by rwa [← Nat.mul_assoc])

end FieldProcessor

namespace TeamSite.TimedProcessor

open VPVNP TeamContraction TeamContraction.ProcessorSlots

/-- The installed native processor and the sewn polynomial row have the same
physical wiring. Each free string includes the true globally addressed parser
header and the site data chosen after the template. -/
theorem wiringWith_eq_sewn {pc reg args routines R r w a k e : ℕ}
    (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc reg args routines)
    (S : SiteData R r reg args w a) (pins link : ℕ)
    (fit : fitsWith physical reg args r w a R link (k+1) e) :
    wiringWith physical P S pins link (k+1) e fit =
      Diagonal.CellEntries.SewnTape.wiring physical fit
        (fun u j => entryTail (w+1) (k+1)
          (j.val*entryStride physical (w+1) (k+1) (prefixCapacity r args reg w (k+1)+1+a) R link)
          (2^e) (S.siteBits P (k+1) e u j)) pins := rfl

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamSiteTimedContraction
section
/-! # The sewn physical signed contraction on trusted-clock RAM teams

The source timer is reset on every burst using the measured length of the whole
processor word. Consequently arbitrary malformed bursts are covered by the same
row dictionary as the intended generated packets.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP RAMTape BurstRAM UniversalMachine Filter TeamTapeHandoff TeamSiteEvents
open TeamContraction TeamContraction.ProcessorSlots TeamSiteConsistency TeamSiteTraversal
open scoped BigOperators Classical
variable {pc reg k routines m g : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → Macro Q Γ m g) (mark : Fin routines → Γ)
local notation "physical" => machine P lib mark
local notation "body" => code P lib mark
local notation "input" => Layout.input (r:=reg) (k:=k) (d:=(m+1)*g)

/-- The physically accepted and unmasked checked timed rows coincide with the exact
native events, links and signs. The statement also counts valid zero-return paths. -/
theorem eventually_installed_rows (distinct : ∀ j, (lib j).alphabet.blank ≠ mark j) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r w a d link e : ℕ) (S : SiteData R r reg k w a)
      (fit : fitsWith physical reg k r w a R link n e) (hr : 0 < r)
      (geo : Geometry r n pc w S.block.val S.burst.val S.limit.val e),
      w+1 ≤ n → 2+e+Nat.clog 2 r ≤ n →
      TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ n → S.block.val ≤ n →
      ∀ (u : Fin (R+1)) pin ext (ibase hbase starbase : ℕ),
        let G := wiringWith physical P S d link n e fit
        let F := G.processorFields u pin ext ibase hbase starbase
        ∀ own : ∀ j, (F.row j).length ≤ 3*S.block.val,
          let M := geo.setup hr P (S.publicWords u) (fun j => (lib j).timedEval (mark j) (n^25))
            ⟨P.base.entry,S.registers u⟩ (n^25) F.row own
          ∀ links j f, Reads (Wires.edgeEquiv links).1 M.first j f → ∀ (bits : List Bool) (sg : Option Bool),
            let raw := List.ofFn (G.word pin ext links u j)
            let observed := ∃ es out, EndpointRow M.program M.pub M.lib M.block M.limit M.cap f es out ∧
              Writes (Wires.edgeEquiv links).1 j out ∧ sorted M.width M.sorter M.input links j f es ∧
              bits = chunkBits es ∧ chunkSign (some false) es = sg
            ((∃ t < n^36-TeamClocked.prepSteps 25 n, ∃ q bank, StackRuns (TeamPrivateFragment.replay body) t
                (.site Processor.start,bits) (TrustedClock.installed input raw) (q,[]) bank ∧ Row.Checked q sg) ↔ observed) ∧
              (∀ z, sg = some z → ((bits,z) ∈ installedLeaves P lib mark n raw ↔ observed)) :=
  eventually_installed_rows_of_models P lib mark (fun X => Row.models X distinct)

/-- Fixing the external links and summing the true internal bits of a team gives
the original bounded RAM computation on its actual initialized memory image. -/
theorem eventually_installed_value (distinct : ∀ j, (lib j).alphabet.blank ≠ mark j) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r w a d link e : ℕ) (S : SiteData R r reg k w a)
      (fit : fitsWith physical reg k r w a R link n e) (hr : 0 < r)
      (geo : Geometry r n pc w S.block.val S.burst.val S.limit.val e),
      w+1 ≤ n → 2+e+Nat.clog 2 r ≤ n →
      TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ n → S.block.val ≤ n →
      ∀ (u : Fin (R+1)) pin ext (ibase hbase starbase : ℕ),
        let G := wiringWith physical P S d link n e fit
        let F := G.processorFields u pin ext ibase hbase starbase
        ∀ own : ∀ j, (F.row j).length ≤ 3*S.block.val,
          let M := geo.setup hr P (S.publicWords u) (macros lib (n^25+1))
            ⟨P.base.entry,S.registers u⟩ (n^25) F.row own
          G.value pin ext u = nativeValue M.machine M.limit.val M.cap.val M.privateClock :=
  eventually_installed_value_of_models P lib mark distinct (fun X => Row.models X distinct)

/-- At the true universal clock the complete physical contraction is the exterior
sum of products of original RAM values. The common threshold is chosen before
all word geometries, public tables, free pin values and exterior inputs. -/
theorem eventually_installed_contraction (distinct : ∀ j, (lib j).alphabet.blank ≠ mark j) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r w a d link e : ℕ) (S : SiteData R r reg k w a)
      (fit : fitsWith physical reg k r w a R link n e) (hr : 0 < r)
      (geo : Geometry r n pc w S.block.val S.burst.val S.limit.val e),
      w+1 ≤ n → 2+e+Nat.clog 2 r ≤ n →
      TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ n → S.block.val ≤ n →
      ∀ (pin : Fin d → Bool) (ibase hbase starbase : Fin (R+1) → ℕ),
        let G := wiringWith physical P S d link n e fit
        let F := fun (ext : Exterior R r link → Bool) (u : Fin (R+1)) =>
          G.processorFields u pin ext (ibase u) (hbase u) (starbase u)
        ∀ own : ∀ ext u j, ((F ext u).row j).length ≤ 3*S.block.val,
          Diagonal.signedContraction G.slot pin = ∑ ext, ∏ u,
            let M := geo.setup hr P (S.publicWords u) (macros lib (n^25+1)) ⟨P.base.entry,S.registers u⟩
              (n^25) (F ext u).row (own ext u)
            nativeValue M.machine M.limit.val M.cap.val M.privateClock := by
  filter_upwards [eventually_installed_value P lib mark distinct] with n value
  intro R r w a d link e S fit hr geo hw hd hL hH pin ibase hbase starbase G F own
  rw [G.contraction_eq]
  apply Finset.sum_congr rfl
  intro ext _
  exact Finset.prod_congr rfl fun u _ =>
    value R r w a d link e S fit hr geo hw hd hL hH u pin ext (ibase u) (hbase u) (starbase u) (own ext u)

/-- The explicit sewn-tape specialization at the paper's paired row of positive
length. The true per-processor literal determines its global source address and
the private macro clock is measured from that entire word. -/
theorem eventually_sewn_contraction (distinct : ∀ j, (lib j).alphabet.blank ≠ mark j) :
    ∀ᶠ t : ℕ in atTop, ∀ (R r w a d link e : ℕ) (S : SiteData R r reg k w a)
      (fit : fitsWith physical reg k r w a R link (t+1) e) (hr : 0 < r)
      (geo : Geometry r (t+1) pc w S.block.val S.burst.val S.limit.val e),
      w+1 ≤ t+1 → 2+e+Nat.clog 2 r ≤ t+1 →
      TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ t+1 → S.block.val ≤ t+1 →
      ∀ (pin : Fin d → Bool) (ibase hbase starbase : Fin (R+1) → ℕ),
        let G := Diagonal.CellEntries.SewnTape.wiring (R:=R) (r:=r) (regs:=reg) (w:=w) (ec:=e)
          (width:=w+1) (k:=t) (link:=link) physical fit
          (fun u j => entryTail (w+1) (t+1)
            (j.val*entryStride physical (w+1) (t+1) (prefixCapacity r k reg w (t+1)+1+a) R link)
            (2^e) (S.siteBits P (t+1) e u j)) d
        let F := fun (ext : Exterior R r link → Bool) (u : Fin (R+1)) =>
          G.processorFields u pin ext (ibase u) (hbase u) (starbase u)
        ∀ own : ∀ ext u j, ((F ext u).row j).length ≤ 3*S.block.val,
          Diagonal.signedContraction G.slot pin = ∑ ext, ∏ u,
            let M := geo.setup hr P (S.publicWords u) (macros lib ((t+1)^25+1)) ⟨P.base.entry,S.registers u⟩
              ((t+1)^25) (F ext u).row (own ext u)
            nativeValue M.machine M.limit.val M.cap.val M.privateClock := by
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (eventually_installed_contraction P lib mark distinct)] with t ht
  exact ht

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalScheduleProgramBudget
section
/-! # The executable processor table and the normalized shortening recurrence -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales TeamContraction TeamContraction.ProcessorSlots TeamSite VPVNP BurstRAM
open GeometryAdviceRate (packetWords)

/-- Quantitative (6.1) iteration, at the same rounded epoch count and exterior
link budget as the physical machine. -/
def nonlocalWidthAt (τ : ℝ) (d : ℕ) (A B ε : ℝ) (n r : ℕ) : Prop :=
  ∀ I : ℕ → ℝ, I 0 ≤ A*volume τ r n*(logWidth r n:ℝ)^d →
    (∀ i < epochs τ n, I (i+1) ≤ I i/2+B*r*(n:ℝ)^(9/10:ℝ)) →
    I (epochs τ n) ≤ ε*exterior (τ/5) r n

/-- The concrete stream for the processor's true (possibly timed) table and
its private half-literal. The prefix is computed from that table's code. -/
def programStreamAt (physical : UniversalMachine.Program) (E d : ℕ) (α A : ℝ) (n r : ℕ) : Prop :=
  ∀ original gates u o b dense : ℕ, ∀ L : Packing.Directory.Layout,
    1 ≤ b → gates ≤ 4*original →
    ((original+u+o*b:ℕ):ℝ) ≤ A*r*(n:ℝ)^(93/100:ℝ)*(logWidth r n:ℝ)^d →
    L.literal = literal α n →
    let w := logWidth r n^(E+1)
    let start := freeStartWith physical r 32 64 w n
    let words := packetWords gates u o b
    let bits := words*w
    let stripe := geometryStripe L.literal bits r dense words
    JointRoom L start (FieldProcessor.freeWidth physical α 32 64 r w n) (emptyBoot start) stripe ∧
      bits ≤ r*stripe.width ∧ GeometryAdviceRate.ticks gates u o b w+bits ≤ r*width n (95/100:ℝ)

/-- Geometry for the actual supplied public table, including the trusted
private timer, and the nonlocal-width allowance for every measured history. -/
structure ProgramBudget (α τ : ℝ) (E d : ℕ) (ω : ℝ) : Prop where
  table : ∀ {pc μ g : ℕ} {Q Γ : Type} [Fintype Q]
    (_P : TeamOpcode.Program pc 64 32 8) (_lib : Fin 8 → Macro Q Γ μ g)
    (physical : UniversalMachine.Program), AdmissibleRange ω (fun n r => ∀ other : ℕ,
      FieldProcessor.Scale physical pc 64 32 α (τ/5) r n other (logWidth r n^(E+1))
        (Wires.sortExponent (block (τ/5) n)))
  stream : ∀ A : ℝ, 0 ≤ A → ∀ physical, AdmissibleRange ω (programStreamAt physical E d α A)
  nonlocalWidth : ∀ A B ε : ℝ, 0 ≤ A → 0 ≤ B → 0 < ε →
    AdmissibleRange ω (nonlocalWidthAt τ d A B ε)

theorem ProgramBudget.shrink {α τ : ℝ} {E d : ℕ} {u v : ℝ}
    (h : ProgramBudget α τ E d v) (le : u ≤ v) : ProgramBudget α τ E d u where
  table P lib physical := (h.table P lib physical).shrink le
  stream A ha physical := (h.stream A ha physical).shrink le
  nonlocalWidth A B ε ha hb hε := (h.nonlocalWidth A B ε ha hb hε).shrink le

theorem exists_programBudget {α τ : ℝ} (_ha : 0 < α) (hs : α < 1/1000)
    (ht : 0 < τ) (hts : τ < α/100) (E d : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ProgramBudget α τ E d ω := by
  obtain ⟨wp,hp,programs⟩ := FieldProcessor.eventually_programGeometry E
    (show α < 3 by linarith) (show 0 < τ/5 by positivity) (by linarith) (by linarith)
  obtain ⟨wd,hd,decay⟩ := Packing.eventually_charged_width ht (by linarith) d
  obtain ⟨ws,hws,stripes⟩ := GeometryAdviceRate.eventually_fits d (E+1) (α := α) (by linarith)
  refine ⟨min wp (min ws wd),lt_min hp (lt_min hws hd),⟨?_,?_,?_⟩⟩
  · intro pc μ g Q Γ inst P lib physical
    exact (show AdmissibleRange wp _ from programs P lib physical).shrink (min_le_left ..)
  · intro A hA physical
    apply AdmissibleRange.shrink (v := ws) _ ((min_le_right ..).trans (min_le_left ..))
    filter_upwards [stripes A 1 hA (by norm_num) physical 32 64] with n fit
    intro r hr range original gates u o b dense L hb hg size lit w start words bits stripe
    have hw : (w:ℝ) ≤ 1*(logWidth r n:ℝ)^(E+1) := by simp [w]
    obtain ⟨time,head,cap,_,endCap⟩ := fit r original gates u o b w hr range hb hg size hw
    have hstart : start ≤ L.literal/4 := lit ▸ head.le
    refine ⟨⟨?_,le_rfl,?_,?_⟩,cap,time⟩
    · change start+(literal α n-start)=L.literal
      rw [← lit]; omega
    · change start+0 ≤ L.literal/4
      omega
    · simpa only [stripe,geometryStripe,lit] using endCap
  · intro A B ε ha hb hε
    exact (show AdmissibleRange wd _ from decay A B ε ha hb hε).shrink ((min_le_right ..).trans (min_le_right ..))

end Diagonal

end BorderVNP
end Computability
end OAI
end
end
end

-- CLEAN MODULE OAI.Compact.P106
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedBankBirthOperandBounds
section


/-! # Numerical bounds for the physical operands of fresh crossing sites

The intrinsic program uses the singleton cell at its site before any later
placement. Its bank therefore contains exactly its own work and incidence
words. The expanded tile counts bound both, even for an empty cable.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing CellSparse Shortening Shortening.CombiningStep Shortening.SeedIntervals
  Shortening.StaticRows Inherited InheritedBank CellAddresses BankSite BankJoint BankCircuit
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
noncomputable abbrev operandLayout := (output e p bin perm positive first q).layout
local notation "G" => operandLayout e p bin perm positive first q
local notation "work" => workAt e p bin perm positive first q

/-- The genuine expanded record cap on every tile of the selected crossing. -/
abbrev BirthTileCap {T : Type*} (tile : (operandLayout e p bin perm positive first q).Site → T) (prior payload : p.layout.Site → ℕ) (M : ℕ) : Prop :=
  ∀ t, localRecords G true (Sum.elim prior (fun _ => 0))
    (Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2))
    (fun v => tile v = t) ≤ M

/-- A common bound on the work and incident wires in every singleton birth bank. -/
noncomputable def birthCapacity (M : ℕ) := (BankCharges.bound e+1)*M

variable {T : Type*} (tile : (operandLayout e p bin perm positive first q).Site → T) (prior payload : p.layout.Site → ℕ) (M : ℕ)
    (cap : BirthTileCap e p bin perm positive first q tile prior payload M)

include cap in
/-- Singleton bank addresses remain bounded at the exact start of a zero-width row. -/
theorem birthBank_le (v : (G).Site) :
    guessedSize G id v + siteSize G id v work + suppliedSize G id v ≤ birthCapacity e M := by
  have hw : work v ≤ BankCharges.bound e*M := by
    rcases v with v | ⟨a,z⟩
    · exact Nat.zero_le _
    · exact (Nat.le_add_left _ _).trans (BankCharges.site_le e p bin perm positive first q tile prior payload M cap a z)
  let old : (G).Site → ℕ := Sum.elim prior (fun _ => 0)
  let pay : (G).Site → ℕ := Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2)
  have hi : incoming G v ≤ M :=
    (Nat.le_add_left _ _).trans ((payload_incoming_le G old pay v (fun z => tile z = tile v) rfl).trans (cap (tile v)))
  have hs : siteSize G id v work = work v := by rw [siteSize_eq]; simp [testedWidth]
  rw [hs]
  change guessedSize G id v + suppliedSize G id v ≤ M at hi
  unfold birthCapacity
  rw [Nat.add_mul,Nat.one_mul]
  omega

variable (a : S) {ns ne np : ℕ} (siteID : (operandLayout e p bin perm positive first q).Site ↪ Fin ns) (edgeID : (operandLayout e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
local notation "fields" => raw e p bin perm positive first q a siteID edgeID portID

include cap in
/-- The actual origin or terminal location comes from a finite site offset, its
local zero box number, or a true incident cable at the selected end. -/
theorem birthLocation_le (z : Σ v : TemplateSite e, Location e v) : fields (.inr z) ≤ birthCapacity e M := by
  have bank := birthBank_le e p bin perm positive first q tile prior payload M cap
  rcases z with ⟨v,(_ | _ | b)⟩
  · let u : (G).Site := .inr ⟨a,v⟩
    have h := siteBase_fits G id u siteID work ⟨u,rfl⟩
    exact ((Nat.le_add_right _ _).trans h).trans ((Nat.le_add_right _ _).trans (bank u))
  · exact Nat.zero_le _
  · change (reference e v b).elim 0 _ ≤ _
    cases hr : reference e v b with
    | none => exact Nat.zero_le _
    | some z =>
      let wire : (G).Edge := .inr (.inr ⟨a,z.1⟩)
      let u := incidentSite G wire z.2
      exact (wireBase_le G id u edgeID portID work ⟨u,rfl⟩ (incidentWire G wire z.2)).trans (bank u)

include cap in
/-- All prepared origin, terminal and paid operand words fit a single linear
bound from the true tile cap, including the selected counts and physical bases. -/
theorem birthPrepared_le (hm : 0 < m) (r : Prepared e) : word e fields r ≤ birthCapacity e M := by
  obtain ⟨hh,hp⟩ := BankCharges.header_le_of_tile_cap e p bin perm positive first q hm tile prior payload M cap a
  have h : BankCharges.bound e*M ≤ birthCapacity e M := by unfold birthCapacity; rw [Nat.add_mul]; omega
  rcases r with r | ⟨i,v,b⟩ | z
  · exact (hh r).trans h
  · exact (hp i v b).trans h
  · exact birthLocation_le e p bin perm positive first q tile prior payload M cap a siteID edgeID portID z

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedBankBirthScalarLimits
section


/-! # A numerical scalar bound uniform over fresh crossing-site templates -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing CellSparse Shortening Shortening.CombiningStep Shortening.SeedIntervals Shortening.StaticRows
  InheritedProfile BankSite BankJoint BankCharges BankPacket
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Fixed maximum arithmetic coefficient of the frozen record tape, over every
first spoke and every physical site of the paid identity. -/
noncomputable def birthWordCoefficient :=
  Finset.univ.sup fun t : Fin D × Bool => Finset.univ.sup fun v : TemplateSite e => wordCoefficient e t v

/-- The two data-dependent arguments are the expanded tile load and the old
bin population. The latter covers the untrimmed ordinals of empty hook rows. -/
noncomputable def birthScalarLimit (M B : ℕ) :=
  3 + birthWordCoefficient e*(birthCapacity e M+1) + 2*birthCapacity e M + 2*B + 1

/-- All fixed-record fields are controlled by the same template constant. -/
theorem birthFrozen_le (t : Fin D × Bool) (v : TemplateSite e) (M B : ℕ) :
    wordCoefficient e t v * (birthCapacity e M+1) ≤ birthScalarLimit e M B := by
  have h : wordCoefficient e t v ≤ birthWordCoefficient e :=
    (Finset.le_sup (f := fun u : TemplateSite e => wordCoefficient e t u) (Finset.mem_univ v)).trans
      (Finset.le_sup (f := fun a : Fin D × Bool => Finset.univ.sup fun u : TemplateSite e => wordCoefficient e a u)
        (Finset.mem_univ t))
  have hc := Nat.mul_le_mul_right (birthCapacity e M+1) h
  unfold birthScalarLimit
  omega

/-- Numeric raw record bounds cover the marked integer tape, including the
fixed opcode of a profile command. -/
theorem birthScalar_of_records (M B : ℕ) (s : Site)
    (h : ∀ r ∈ s.rows, Packet.RecordFields r (birthScalarLimit e M B)) :
    s.ScalarBound (birthScalarLimit e M B) := by
  intro x hx
  apply (s.scalarBound_of_recordFields h x hx).trans
  unfold birthScalarLimit
  omega

variable [NeZero D] {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    {T : Type*} (tile : (output e p bin perm positive first q).layout.Site → T) (prior payload : p.layout.Site → ℕ)
    (M : ℕ) (cap : BirthTileCap e p bin perm positive first q tile prior payload M) (hm : 0 < m)
    (a : S) {ns ne np : ℕ} (siteID : (output e p bin perm positive first q).layout.Site ↪ Fin ns)
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)
local notation3 "raw₀" => InheritedProfile.raw e p bin perm positive first q a siteID edgeID portID

include cap hm in
/-- Every public field of the actual origin at birth fits the common scalar
bound, before placement and regardless of the size of a zero-width selector. -/
theorem origin_scalarBound (B : ℕ) :
    (originSite e p bin perm positive first q a siteID edgeID portID).ScalarBound (birthScalarLimit e M B) := by
  apply birthScalar_of_records
  intro r hr
  simp only [originSite,Site.rows,List.reverse_singleton,List.flatten_cons,List.flatten_nil,List.append_nil] at hr
  change r ∈ (format e first (.inl ())).2.map (RecordCode.read (originWords e raw₀)) at hr
  exact (emitted_recordFields e first (.inl ()) (originWords e raw₀) (birthCapacity e M)
    (fun i => birthPrepared_le e p bin perm positive first q tile prior payload M cap a siteID edgeID portID
      hm (pin e (.inl ()) i)) r hr).mono (birthFrozen_le e first (.inl ()) M B)

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedBankPaidScalarBound
section


/-! # Actual operands of a repeated paid site at birth

Its full repeated bundle occupies two consecutive work areas. An incoming
bundle's intrinsic start may coincide with the end of its bank at width zero.
Both cases obey the same scalar cap as the origin and terminal profiles.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing CellSparse Shortening Shortening.CombiningStep Shortening.SeedIntervals Shortening.StaticRows
  InheritedProfile InheritedBank BankCharges BankPacket
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    {T : Type*} (tile : (output e p bin perm positive first q).layout.Site → T) (prior payload : p.layout.Site → ℕ)
    (M : ℕ) (cap : BirthTileCap e p bin perm positive first q tile prior payload M) (hm : 0 < m)
    (a : S) (i : Fin e.count) (v : (e.net i).Site) {ne np : ℕ}
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (position : e.Entry → ℕ)
local notation3 "G" => (output e p bin perm positive first q).layout
local notation3 "ws" => PaidBox.widths (e.net i) v
local notation3 "c₀" => (q a).val i
local notation3 "start₀" => PaidSite.starts e p bin perm positive first q a i v edgeID portID
local notation3 "site₀" => PaidPhysical.site e p bin perm positive first q a i v
local notation3 "V₀" => (Sum.inr (Sum.inr ⟨i,v⟩) : TemplateSite e)

include cap hm in
/-- The physical source, affine copy headers and zero local box number of
every stored paid row fit the common numerical cap. This includes a paid
site of multiplicity zero, whose private table is still stored once. -/
theorem paid_scalarBound (B : ℕ) :
    (PaidSite.physical e p bin perm positive first q a i v edgeID portID position).ScalarBound
      (birthScalarLimit e M B) := by
  let S₀ := birthCapacity e M
  let C := BankCharges.bound e*M
  let data := PaidSite.source ws c₀ start₀
  let x := PaidBinding.fields ws c₀ 0 0 data
  have hb : C ≤ S₀ := by dsimp [C,S₀,birthCapacity]; rw [Nat.add_mul]; omega
  have hinc : incoming G site₀ ≤ M :=
    (Nat.le_add_left _ _).trans ((payload_incoming_le G (Sum.elim prior (fun _ => 0))
      (Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2)) site₀
      (fun z => tile z = tile site₀) rfl).trans (cap (tile site₀)))
  have hwork : PaidSite.work ws c₀ ≤ C := by
    have hs := site_le e p bin perm positive first q tile prior payload M cap a V₀
    change _ + c₀*(1+2*PaidBox.arity e i v) ≤ C at hs
    change c₀*PaidBox.arity e i v + c₀*PaidBox.arity e i v ≤ C
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm _ 2] at hs
    omega
  have room := PaidSite.physical_room e p bin perm positive first q a i v edgeID portID
  obtain ⟨_,hh⟩ := header_le_of_tile_cap e p bin perm positive first q hm tile prior payload M cap a
  have hx : ∀ b, x b ≤ S₀ := by
    rintro (_ | _ | h | r)
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact (hh i v h).trans hb
    · have start : start₀ r ≤ M := ((Nat.le_add_right _ _).trans (room r)).trans hinc
      change PaidSite.work ws c₀ + start₀ r ≤ S₀
      exact (Nat.add_le_add hwork start).trans_eq (by dsimp [C,S₀,birthCapacity]; rw [Nat.add_mul,Nat.one_mul])
  apply birthScalar_of_records
  intro r hr
  change r ∈ (PaidSite.born ws c₀ (incoming G site₀) start₀ (PaidBox.tableFactor e position i v)).directory.records at hr
  rw [PaidSite.directory] at hr
  change r ∈ (format e first V₀).2.map (RecordCode.read x) at hr
  exact (emitted_recordFields e first V₀ x S₀ hx r hr).mono (birthFrozen_le e first V₀ M B)

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedBankTerminalScalarBound
section


/-! # Magnitudes of all frozen and cable-dependent terminal operands

The ordinal in an empty interval can reach the end of the old bin. Charging
the original bin population also covers these rows, without requiring any
positive overlap at the terminal.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing Packing
open scoped Classical

variable {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
    {S : Type} (bin : N.Edge → Option S) (perm : Fin D → Equiv.Perm S) (m : ℕ) (names : S → ℕ)

/-- Both the clipped width and the untrimmed ordinal are bounded by the
old bin's population, up to a factor two for the latter. -/
theorem descriptor_numeric {a : S} (z : {z : N.Edge // bin z = some a}) (b : Band D) :
    let d := descriptor N bin perm m names z b
    d.span ≤ count N bin a ∧ d.ordinal ≤ 2*count N bin a := by
  intro d
  have hc : (∑ i : {i : N.Edge // bin i = some a}, N.width i.val) = count N bin a := by
    simp [count,BinBits,Fintype.card_sigma]
  have hw : d.width ≤ count N bin a := (Finset.single_le_sum (f := fun i : {i : N.Edge // bin i = some a} =>
    N.width i.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ z)).trans_eq hc
  have hs : d.start ≤ count N bin a := by
    apply le_trans _ hc.le
    apply Finset.sum_le_sum
    intro i _
    change (if cableName N i.val < cableName N z.val then N.width i.val else 0) ≤ N.width i.val
    split <;> omega
  unfold CutDescriptor.span CutDescriptor.ordinal CutDescriptor.localStart overlapWidth cutOffset
  omega

omit [NeZero D] in
/-- Total old cable width bounds each actual bin, without an assumption
about the size of the names assigned to those bins. -/
theorem population_le_total (a : S) : count N bin a ≤ ∑ z, N.width z := by
  rw [count_eq_sum]
  apply Finset.sum_le_sum
  intro z _
  split <;> omega

end Shortening.SeedIntervals

namespace Packing.Inherited

open Crossing Crossing.Profile.Cell CellSparse Shortening Shortening.SeedIntervals Shortening.StaticRows
  Shortening.CombiningStep InheritedProfile BankSite BankJoint BankCharges BankPacket BankCircuit CellAddresses

open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    {T : Type*} (tile : (output e p bin perm positive first q).layout.Site → T) (prior payload : p.layout.Site → ℕ)
    (M : ℕ) (cap : BirthTileCap e p bin perm positive first q tile prior payload M)
    (a : S) {ns ne np : ℕ} (siteID : (output e p bin perm positive first q).layout.Site ↪ Fin ns)
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (binName : S → ℕ) (B : ℕ) (pool : ∀ s, count p.layout bin s ≤ B)
local notation3 "G" => (output e p bin perm positive first q).layout
local notation3 "work₀" => workAt e p bin perm positive first q
local notation3 "raw₀" => InheritedProfile.raw e p bin perm positive first q a siteID edgeID portID

include cap pool in
private theorem hook_fields_le (d : Fin D) (z : {z : p.layout.Edge // bin z = some (perm d a)}) (src : Bool) :
    Packet.RecordFields (terminalHook e p bin perm positive first q a id work₀ siteID edgeID portID binName d z src)
      (birthScalarLimit e M B) := by
  let u := seedHook e p bin perm a d z src
  let v := incidentSite G u false
  let v' : {x : (G).Site // id x = v} := ⟨v,rfl⟩
  let wire := incidentWire G u false
  let sb := siteBase G id v siteID work₀ v'
  let wb := wireBase G id v edgeID portID work₀ v' wire
  let desc := descriptor p.layout bin perm m binName z (some (d,true))
  let L := terminalLayout (blocks p.layout bin perm m a) m (q a).val
  let row : Unit ⊕ Unit ⊕ Fin e.count := .inr (.inl ())
  let base := (L.port row).base
  let S₀ := birthCapacity e M
  have hbank := birthBank_le e p bin perm positive first q tile prior payload M cap v
  have hsb : sb ≤ S₀ := ((Nat.le_add_right _ _).trans (siteBase_fits G id v siteID work₀ v')).trans
    ((Nat.le_add_right _ _).trans hbank)
  have hwb : wb ≤ S₀ := (wireBase_le G id v edgeID portID work₀ v' wire).trans hbank
  have hbase : base ≤ S₀ := by
    have hs := site_le e p bin perm positive first q tile prior payload M cap a (.inr (.inl first))
    have hb := slice_le L row .base
    change base ≤ Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*L.stride at hb
    change _ + Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*L.stride ≤ _ at hs
    have h : BankCharges.bound e*M ≤ S₀ := by dsimp [S₀,birthCapacity]; rw [Nat.add_mul]; omega
    exact hb.trans ((Nat.le_add_left _ _).trans (hs.trans h))
  obtain ⟨hspan,hord⟩ := descriptor_numeric p.layout bin perm m binName z (some (d,true))
  change desc.span ≤ _ at hspan
  change desc.ordinal ≤ _ at hord
  have hp := pool (perm d a)
  change (1 ≤ _ ∧ desc.span ≤ _ ∧
    (sb+base+desc.ordinal*1 ≤ _ ∧ 0 ≤ _ ∧ 1 ≤ _) ∧ (wb ≤ _ ∧ 0 ≤ _ ∧ 1 ≤ _)) ∧ True
  dsimp only [S₀] at hsb hwb hbase
  simp only [birthScalarLimit,Nat.mul_one,and_true]
  repeat' constructor <;> omega

include cap pool in
/-- All actual scalar words of a fresh terminal, including every cable-dependent
hook row in the physical order. Empty intervals retain their computed ordinal. -/
theorem terminal_scalarBound (hm : 0 < m) (t : Fin D × Bool) :
    (terminalSite e p bin perm positive first q a siteID edgeID portID binName t).ScalarBound
      (birthScalarLimit e M B) := by
  apply birthScalar_of_records
  intro r hr
  simp only [terminalSite,Site.rows,List.reverse_singleton,List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_append] at hr
  rcases hr with ht | hh
  · change r ∈ (format e first (.inr (.inl t))).2.map (RecordCode.read (terminalWords e raw₀ t)) at ht
    exact (emitted_recordFields e first (.inr (.inl t)) (terminalWords e raw₀ t) (birthCapacity e M)
      (fun i => birthPrepared_le e p bin perm positive first q tile prior payload M cap a siteID edgeID portID
        hm (pin e (.inr (.inl t)) i)) r ht).mono (birthFrozen_le e first (.inr (.inl t)) M B)
  · obtain ⟨z,_,rfl⟩ := List.mem_map.mp hh
    exact hook_fields_le e p bin perm positive first q tile prior payload M cap a siteID edgeID portID
      binName B pool t.1 z _

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.W0041
section


-- SOURCE OAI.Computability.BorderVNP.PackedGridSeedValue
section
/-! # Seed-term survival on the exact native repeated grouped input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes GridPlacement BottomGridBank CellAddresses Inherited Cover TeamContraction
open Diagonal.CellEntries Diagonal.ExternalSew ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped BigOperators Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {Gadget : Type} (report : WeightSites n g r d → Port)
    {m p qe qa : ℕ} (edgeID : (W.routedFine position).Edge ↪ Fin m) (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p)
    (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe) (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa)
    (c : Fin q → Deck (depth+2)) (copies : ℕ)

/-- Use the same equality instance as the actual conditioned deck-grid table. -/
noncomputable local instance seedValueDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation "width₀" => fun _ : Fin (GridHosts.tileCount q depth) => GridHosts.inputBlockWidth r n q depth
local notation "lane₀" => GridHosts.wiredLane G (GridHosts.tileCount q depth) Fintype.card_pos
local notation "pack₀" => routedPacking position W.route (fun _ => le_rfl)
local notation "G₀" => W.seedGrouped position
local notation "N₀" => W.routedFine position
local notation "cell₀" => cell position W.route
local notation "H₀" => seedChannelWidth n r q depth
local notation "input₀" => inputWords (BottomRepeat.wide G₀ copies) channelID groupID c

/-- For each copy, the actual native padding/Boolean tests agree with the true
formal seed tag on the wide cable lanes and the grouped processor word supplied
to this physical site. -/
theorem seed_alive_compact (z : W.Hidden position) (i : Fin copies)
    (a : Incident (BottomRepeat.wide G₀ copies) c → Fin (copies*H₀) → Bool)
    (x : ∀ p : Attached (BottomRepeat.wide G₀ copies) c, Fin (copies*width₀ p.val) → Bool) :
    W.seedTags (Gadget := Gadget) position z c (fun e k => a e (finProdFinEquiv (i,k)))
      (argumentWords N₀ cell₀ width₀ order lane₀ (W.seedLane_aligned position) c (fun p k => x p (finProdFinEquiv (i,k)))) ≠ 0 ↔
      publicPad N₀ cell₀ position pack₀ width₀ order channelID groupID c
        (scalarSlice (H := H₀) (src := fun e : (Fin q → Deck (depth+2)) × Direction q => e.1)
          (dst := fun e => e.1*step q (depth+2) e.2) N₀ cell₀ position width₀ order channelID groupID c copies (input₀ a x) i) ∧
      finePass N₀ cell₀ edgeID portID c (fun v => W.routedRules position report v.val) ((guessedWords N₀ cell₀ c edgeID).symm (z c))
        (scalarFine N₀ cell₀ position pack₀ width₀ order lane₀ (W.seedLane_aligned position) edgeID portID channelID groupID c copies (input₀ a x) i) := by
  apply (W.seed_alive (Gadget := Gadget) position report z c _ _).trans
  apply and_congr
  · exact (copy_publicPad N₀ cell₀ position pack₀ width₀ order lane₀ (W.seedLane_aligned position) channelID groupID c copies i a x).symm
  · have hu := copy_supplied_pull N₀ cell₀ position pack₀ width₀ order lane₀ (W.seedLane_aligned position) edgeID portID
      channelID groupID c copies i a x
    have hf := finePass_cellRead N₀ cell₀ position pack₀ z edgeID portID c (W.routedRules position report)
      (fun e k => a e (finProdFinEquiv (i,k))) (argumentWords N₀ cell₀ width₀ order lane₀ (W.seedLane_aligned position) c
        (fun p k => x p (finProdFinEquiv (i,k))))
    exact hf.symm.trans (Iff.of_eq (congrArg (finePass N₀ cell₀ edgeID portID c (fun v => W.routedRules position report v.val)
      ((guessedWords N₀ cell₀ c edgeID).symm (z c))) hu.symm))

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalBottomBundleAlive
section
/-! # Survival of the original physically grouped tile on its independent copies -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Tracked

open Crossing Packing.Inherited

/-- Transport of a local table when just the external attachment map is rewritten. -/
theorem cast_attach_read {D exp : ℕ} {Team Param Gadget P : Type} [Fintype Team] [Fintype Param]
    {bits : P → ℕ} (N : Network D P bits) (f : P → N.Site) (eq : N.attach=f)
    (t : Tracked Team Param Gadget exp N) (v : N.Site)
    (a : ∀ e : Incident N v, Fin (N.width e.val) → Bool)
    (x : ∀ p : {p : P // f p=v}, Fin (bits p.val) → Bool) :
    (t.castLayout (M:={N with attach:=f}) (by subst f; rfl)).tags v a x =
      t.tags v a (fun p => x ⟨p.val,(congrFun eq p.val).symm.trans p.property⟩) := by
  subst f
  rfl

end Diagonal.CellEntries.Tracked

namespace Packing.DeckGrid.WiredWitness

open Crossing Inherited GridBoxes GridPlacement BottomGridBank CellAddresses Cover TeamContraction
open Diagonal.CellEntries Diagonal.ExternalSew ParseBatch.Prewire
open scoped BigOperators Classical

set_option maxHeartbeats 1800000
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {Gadget : Type} (c : Fin q → Deck (depth+2)) {copies : ℕ}

/-- Use the finite-site equality of the actual routed seed table. -/
noncomputable local instance seedDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation "width₀" => fun _ : Fin (GridHosts.tileCount q depth) => GridHosts.inputBlockWidth r n q depth
local notation "lane₀" => GridHosts.wiredLane G (GridHosts.tileCount q depth) Fintype.card_pos
local notation "G₀" => W.seedGrouped position
local notation "N₀" => W.routedFine position
local notation "cell₀" => cell position W.route
local notation "H₀" => seedChannelWidth n r q depth

/-- A genuine bundled table is nonzero exactly when every copy passes on
its original private fine wires and the addressed slices of the actual supplied word. -/
theorem bundle_alive_compact (z : Fin copies → W.Hidden position)
    (a : Incident (BottomRepeat.wide G₀ copies) c → Fin (copies*H₀) → Bool)
    (x : ∀ p : Attached (BottomRepeat.wide G₀ copies) c, Fin (copies*width₀ p.val) → Bool) :
    (W.bundle (Gadget := Gadget) position copies z).tags c a x ≠ 0 ↔
      ∀ i : Fin copies, W.seedTags (Gadget := Gadget) position (z i) c (fun e k => a e (finProdFinEquiv (i,k)))
        (argumentWords N₀ cell₀ width₀ order lane₀ (W.seedLane_aligned position) c (fun p k => x p (finProdFinEquiv (i,k)))) ≠ 0 := by
  let attached := (wiredGrid G q depth order position).attach
  have attach_eq : (W.seedGrid position).attach=attached :=
    funext fun p => (W.seedLane_aligned position p).symm
  let part := fun i : Fin copies => (W.seed (Gadget := Gadget) position (z i)).tags c
    (fun e k => a e (finProdFinEquiv (i,k)))
    (fun p _ => x ⟨(lane₀ p.val).1,(GridHosts.wired_aligned G q depth order position p.val).trans p.property⟩
      (finProdFinEquiv (i,(lane₀ p.val).2)))
  change (∏ i, part i) ≠ 0 ↔ _
  simp only [Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const]
  apply forall_congr' fun i => ?_
  apply Iff.of_eq
  apply congrArg (· ≠ 0)
  exact Tracked.cast_attach_read (W.seedGrid position) attached attach_eq
    ⟨W.seedTags (Gadget := Gadget) position (z i),W.seedWords position (z i)⟩ c _ _

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSeedSignFree
section
/-! # The initial physical verifier batch stores only positive factors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes GridPlacement BottomGridBank BottomReports Inherited Cover TeamContraction
open Diagonal.CellEntries Diagonal.ExternalSew ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin s) (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2))

/-- All private factors emitted by the prewired original seed bank at a genuine
Cayley cell, for any copy count, have a positive local observation. -/
theorem seedBorn_signFree (copies : ℕ) :
    (W.seedBorn position code siteID edgeID portID channelID groupID c copies).SignFree := by
  apply born_signFree

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankFreshScalarBound
section
/-! # A common numerical word bound at every actual birth in a crossing round -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep Shortening.SeedIntervals Shortening.StaticRows InheritedProfile
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The fixed identity determines the coefficient, and the numerical birth
bound grows linearly in the expanded tile load and the old bin population. -/
theorem birthScalarLimit_le (M B : ℕ) :
    birthScalarLimit e M B ≤ (birthWordCoefficient e + 8)*(BankCharges.bound e+1)*(M+B+1) := by
  unfold birthScalarLimit birthCapacity
  ring_nf
  omega

/-- The count of any old bin fits the public old edge count times its largest
width, including all the live old cables when empty rows are retained. -/
theorem population_le_edge_budget {P : Type*} {S : Type} {bits : P → ℕ} (N : Network D P bits)
    (bin : N.Edge → Option S) (a : S) {E W : ℕ}
    (he : Fintype.card N.Edge ≤ E) (hw : ∀ i, N.width i ≤ W) : count N bin a ≤ E*W := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (f := N.width) (g := fun _ => W) (fun i _ => hw i)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
  exact (population_le_total N bin a).trans (hs.trans (Nat.mul_le_mul_right W he))

variable [NeZero D] {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    {T : Type*} (tile : (output e p bin perm positive first q).layout.Site → T) (prior payload : p.layout.Site → ℕ)
    (M : ℕ) (cap : BirthTileCap e p bin perm positive first q tile prior payload M) (hm : 0 < m)
    (a : S) {ns ne np : ℕ} (siteID : (output e p bin perm positive first q).layout.Site ↪ Fin ns)
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (binName : S → ℕ) (position : e.Entry → ℕ) (B : ℕ) (pool : ∀ s, count p.layout bin s ≤ B)

include cap hm pool in
/-- The concrete replay can use a single uniform scalar bound on the origin,
every terminal and every paid site actually inserted by the round. -/
theorem roundSites_fresh_scalarBound (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)
    (v : TemplateSite e) :
    (roundSites e p bin perm positive first q binName position siteID edgeID portID old cuts (.inr ⟨a,v⟩)).ScalarBound
      (birthScalarLimit e M B) := by
  rcases v with _ | t | ⟨i,v⟩
  · exact origin_scalarBound e p bin perm positive first q tile prior payload M cap hm a siteID edgeID portID B
  · exact terminal_scalarBound e p bin perm positive first q tile prior payload M cap a siteID edgeID portID binName B pool hm t
  · exact paid_scalarBound e p bin perm positive first q tile prior payload M cap hm a i v edgeID portID position B

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankLocalPopulation
section
/-! # Local old-bin populations from the true output tile capacities

Each assigned old cable is counted at its source. The sewn layout retains
the full width there, distributed over the actual bands and hooks. The
measured old midpoint places every such source in a bounded neighborhood
of the bin's tile. This also bounds the old ordinal of an empty hook row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.SeedIntervals Shortening.CombiningStep Epoch InheritedBank
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
local notation3 "G" => (output e p bin perm positive first q).layout

/-- Every bit of the original bin is present at one of its retained source
incidences in the chosen region, including loops and cables split across bands. -/
theorem population_le_sewn_region (prior payload : (G).Site → ℕ) (test : (G).Site → Prop) (a : S)
    (hsrc : ∀ z, bin z = some a → test (.inl (p.layout.src z))) :
    count p.layout bin a ≤ localRecords G true prior payload test := by
  classical
  let sourceMass (v : p.layout.Site) := ∑ z, if bin z = some a ∧ p.layout.src z = v then p.layout.width z else 0
  have partition : (∑ v, sourceMass v) = count p.layout bin a := by
    rw [count_eq_sum]
    unfold sourceMass
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    by_cases h : bin z = some a <;> simp [h]
  let charge (v : (G).Site) := localRecords G true prior payload (· = v)
  have hsource (v : p.layout.Site) : sourceMass v ≤ if test (.inl v) then charge (.inl v) else 0 := by
    by_cases ht : test (.inl v)
    · rw [ite_eq_left ht]
      have hinc : sourceMass v ≤ incidentWidth p.layout v := by
        unfold sourceMass incidentWidth
        rw [←Finset.sum_subtype (s := Finset.univ.filter (fun z : p.layout.Edge =>
          p.layout.src z = v ∨ p.layout.dst z = v)) (p := fun z => p.layout.src z = v ∨ p.layout.dst z = v)
          (fun z => by simp) p.layout.width, Finset.sum_filter]
        apply Finset.sum_le_sum
        intro z _
        split_ifs <;> simp_all
      apply hinc.trans ((output_incidentWidth_le e p bin perm positive first q v).trans _)
      have hi := payload_incoming_le G prior payload (.inl v) (· = .inl v) rfl
      exact ((Nat.le_add_right _ _).trans_eq (incoming_eq_widths G (.inl v)).symm).trans
        ((Nat.le_add_left _ _).trans hi)
    · rw [ite_eq_right ht]
      apply Nat.le_zero.mpr
      apply Finset.sum_eq_zero
      intro z _
      split
      · next hz => exact False.elim (ht (hz.2 ▸ hsrc z hz.1))
      · rfl
  let region := Finset.univ.filter test
  have repr : (fun z => id z ∈ region) = test := by funext z; simp [region]
  have hr := localRecords_near G true prior payload id region
  rw [repr] at hr
  calc count p.layout bin a = ∑ v, sourceMass v := partition.symm
       _ ≤ ∑ v, if test (.inl v) then charge (.inl v) else 0 := Finset.sum_le_sum (fun v _ => hsource v)
       _ ≤ ∑ z : (G).Site, if test z then charge z else 0 :=
         Finset.sum_le_sum_of_injOn (fun v : p.layout.Site => (Sum.inl v : (G).Site)) Sum.inl_injective.injOn
           (fun _ _ => Finset.mem_univ _) (fun _ _ => le_rfl) (fun _ _ _ => Nat.zero_le _)
       _ = ∑ z ∈ region, localRecords G true prior payload (fun w => id w = z) := by simp only [region,Finset.sum_filter,charge,id_eq]
       _ = localRecords G true prior payload test := hr.symm

end Packing.Inherited

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Shortening Shortening.CombiningStep Shortening.SeedIntervals Shortening.StaticRows
  Epoch Packing Packing.Inherited Packing.InheritedProfile

open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {I B : Type} [Fintype I] [Fintype B]

/-- The neighbor count is fixed before all depths and all measured stages.
The conclusion bounds the original, pre-clipping bin population by the
*output* tile's physical expanded cap. -/
theorem measured_population_cap (h : ℝ) : ∃ V : ℕ, ∀ {k d d' : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (hk : 0 < k) (child : Fin k → PlacedPack D P bits K I d) (s : Stage m B d' child)
    {ν u v : ℝ} (_measure : s.Measurements hk h ν u v) (q : s.Index e)
    (prior payload : s.input.layout.Site → ℕ) (M : ℕ),
    BirthTileCap e s.input s.label s.perm s.orient (0,false) q
      (fun z => productTileName d' ((s.result e q).site z)) prior payload M →
    ∀ a, count s.input.layout s.label a ≤ V*M := by
  obtain ⟨V,hV⟩ := nearby_tiles (I := I) (ρ := h)
  refine ⟨V,?_⟩
  intro k d d' P _ bits hk child s ν u v measure q prior payload M cap a
  obtain ⟨near,hcard,hnear⟩ := hV d'
  let G := (s.result e q).pack.layout
  let tile (z : G.Site) := productTileName d' ((s.result e q).site z)
  let old : G.Site → ℕ := Sum.elim prior (fun _ => 0)
  let pay : G.Site → ℕ := Sum.elim payload (fun z => bankUses e (blocks s.input.layout s.label s.perm m z.1) (q z.1).val z.2)
  have sources (c : s.input.layout.Edge) (hc : s.label c = some a) : tile (.inl (s.input.layout.src c)) ∈ near a.1 := by
    obtain ⟨_,ht,hd⟩ := measure.midpoint c a hc
    have hlen := s.placed.bin_length c a hc
    have fit := (measure.fits.1 a).2
    have close : dist (s.placed.old (s.input.layout.src c)) (measure.oldMid c) ≤ h := by
      rw [dist_comm]
      linarith only [hd,hlen,fit]
    exact ht ▸ hnear _ _ close
  have hr := population_le_sewn_region e s.input s.label s.perm s.orient (0,false) q old pay (fun z => tile z ∈ near a.1) a sources
  apply (hr.trans_eq (localRecords_near G true old pay tile (near a.1))).trans
  have bound := Finset.sum_le_sum (s := near a.1) (fun t _ => cap t)
  exact bound.trans (by simpa using Nat.mul_le_mul_right M (hcard a.1))

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedPlacementBoxes
section
/-! # Relative one-copy factors in all physically generated site programs

Bottom staging replaces weighted unary tests by relative truth tables and
explicit incidence checks. Paid births use a gadget table, and selector
births have an empty one-copy list. Retention adds only compressed equalities.
These constructors justify leaving all private table bytes in place when
the actual site programs are relocated into the merged cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse Crossing Shortening Shortening.StaticRows Shortening.CombiningStep

/-- Every table in this persistent site uses only factor-relative addresses. -/
def Site.RelativeBoxes (s : Site) : Prop :=
  ∀ fs ∈ s.boxes, ∀ f ∈ fs, ∀ off, f.shift off = f

/-- Relative stored factors supply the relocation law for every visited copy and local entry. -/
theorem Site.RelativeBoxes.reachable {s : Site} (h : s.RelativeBoxes) (off : ℕ) :
    ∀ o ∈ s.directory.occurrences, o.factor.shift off = o.factor := by
  intro o ho
  obtain ⟨r,_,hread⟩ := List.mem_flatMap.mp ho
  cases r with
  | box id base copies stride =>
    change o ∈ (List.range copies).flatMap (fun i => (s.boxes.getD id []).map
      (fun f => (⟨f,base+i*stride,i⟩ : Occurrence))) at hread
    obtain ⟨_,_,hin⟩ := List.mem_flatMap.mp hread
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hin
    by_cases hi : id < s.boxes.length
    · rw [List.getD_eq_getElem s.boxes [] hi] at hf
      exact h _ (List.getElem_mem hi) f hf off
    · rw [List.getD_eq_default s.boxes [] (Nat.le_of_not_gt hi)] at hf
      cases hf
  | _ => cases hread

/-- Moving an existing site through another cut layer reuses its original relative factors. -/
theorem Site.RelativeBoxes.retain {s : Site} (h : s.RelativeBoxes) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).RelativeBoxes := h

/-- The sparse birth constructors preserve the relative-address property across each selected round. -/
theorem roundSites_relative {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool)
    (first : Fin D × Bool) (q : Counts e p bin perm) (binName : S → ℕ) (position : e.Entry → ℕ)
    {ns ne np : ℕ} (siteID : (output e p bin perm positive first q).layout.Site ↪ Fin ns)
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice) (rel : ∀ v, (old v).RelativeBoxes)
    (v : (output e p bin perm positive first q).layout.Site) :
    (roundSites e p bin perm positive first q binName position siteID edgeID portID old cuts v).RelativeBoxes := by
  change SiteShape e p S at v
  rcases v with v|⟨a,(_|t|⟨i,v⟩)⟩
  · exact rel v
  · intro fs hf; cases hf
  · intro fs hf; cases hf
  · intro fs hf f hmem off
    change fs ∈ [[PaidBox.tableFactor e position i v]] at hf
    obtain rfl := List.mem_singleton.mp hf
    obtain rfl := List.mem_singleton.mp hmem
    rfl

end Packing.Inherited

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes Inherited
open scoped Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ u : {u : N.Site // cell u = v}, Rule N u.val)

/-- Every bottom birth uses only relative factor tables after staging all weighted sources. -/
theorem born_relative (copies capFine capReport : ℕ) :
    (born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
      copies capFine capReport).RelativeBoxes := by
  intro fs hfs f hf off
  obtain rfl := List.mem_singleton.mp hfs
  exact stored_shift N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v
    rules capFine capReport off f hf

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedMergedPacket
section
/-! # Field read of the fully merged site packet at its actual physical assignment

Sites are sorted by sparse public site ID. Their one-copy lists are concatenated
in that order; each site's first box is exactly the length of the preceding
lists. The packet contains the physical records and compressed incidence ties.
A finite-field power scan against its genuine reported bits therefore reads the
product of the true local field factors for this assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Placement

open CellSparse CellAddresses Crossing
open scoped Classical

variable {D M np ns : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
    {C : Type} (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin M)
    (portID : P ↪ Fin np) (state : N.Site → Site)

abbrev Owned := {v : N.Site // cell v = c}

/-- Owned fine sites in ascending sparse row-ID order. -/
noncomputable def orderedSites : List (Owned N cell c) :=
  let id : Owned N cell c ↪ Fin ns := (Function.Embedding.subtype _).trans siteID
  let _ := LinearOrder.lift' id id.injective
  Finset.univ.sort

private theorem allSites (v : Owned N cell c) : v ∈ orderedSites N cell c siteID := by
  simp [orderedSites]

/-- The box table actually stored for this cell. -/
noncomputable def cellBoxes := (orderedSites N cell c siteID).flatMap (fun u => (state u.val).boxes)

/-- First box ordinal of a fine site in the merged cell. -/
noncomputable def boxBase (v : N.Site) : ℕ :=
  let sites := orderedSites N cell c siteID
  if h : cell v = c then ((sites.take (sites.idxOf ⟨v,h⟩)).flatMap (fun u => (state u.val).boxes)).length else 0

private theorem boxes_split (v : Owned N cell c) :
    ∃ pre post : List (List Factor), pre.length = boxBase N cell c siteID state v.val ∧
      cellBoxes N cell c siteID state = pre ++ (state v.val).boxes ++ post := by
  let vs := orderedSites N cell c siteID
  let j := vs.idxOf v
  have hj : j < vs.length := List.idxOf_lt_length_iff.mpr (allSites N cell c siteID v)
  let fs := fun u : Owned N cell c => (state u.val).boxes
  refine ⟨(vs.take j).flatMap fs,(vs.drop (j+1)).flatMap fs,?_,?_⟩
  · rw [boxBase,dite_eq_left v.property]
  · have eq := List.take_append_drop j vs
    rw [List.drop_eq_getElem_cons hj,show vs[j] = v from List.getElem_idxOf hj] at eq
    change vs.flatMap fs = (vs.take j).flatMap fs ++ fs v ++ (vs.drop (j+1)).flatMap fs
    simpa only [List.flatMap_append,List.flatMap_cons,List.append_assoc] using (congrArg (List.flatMap fs) eq.symm)

/-- Every locally stored box ordinal lies inside the physical cell table. -/
theorem boxBase_fits (v : Owned N cell c) :
    boxBase N cell c siteID state v.val + (state v.val).boxes.length ≤ (cellBoxes N cell c siteID state).length := by
  obtain ⟨pre,post,h,eq⟩ := boxes_split N cell c siteID state v
  rw [←h,eq,List.length_append,List.length_append]
  omega

/-- Reading an actual rebased ordinal retrieves its original private table bytes. -/
theorem boxBase_read (v : Owned N cell c) (j : ℕ) (hj : j < (state v.val).boxes.length) :
    (cellBoxes N cell c siteID state).getD (boxBase N cell c siteID state v.val+j) [] = (state v.val).boxes.getD j [] := by
  obtain ⟨pre,post,h,eq⟩ := boxes_split N cell c siteID state v
  rw [←h,eq,List.append_assoc,List.getD_append_right _ _ _ _ (Nat.le_add_right ..),Nat.add_sub_cancel_left,
    List.getD_append _ _ _ _ hj]

variable [Fintype P]

/-- The concrete per-cell directory containing all live site rows, one-copy boxes and report addresses. -/
noncomputable def packet (reports : List (List ℕ)) : Directory :=
  Directory.mergeSites (orderedSites N cell c siteID) (fun v => (state v.val).boxes)
    (siteRows N cell c siteID edgeID portID state (boxBase N cell c siteID state)) reports

variable (hs : ∀ v, (state v).incoming = incoming N v) (loc : ∀ v, (state v).Local)
    (schema : ∀ v, (state v).Schema) (relative : ∀ v, (state v).RelativeBoxes)
    {K : Type*} [Field K] [Fintype K]
    (g : Fin (guessedSize N cell c) → Bool) (a : Fin (siteSize N cell c (fun v => (state v).size)) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool)

noncomputable abbrev full (tail : List Bool) := lookup (bank N cell c (fun v => (state v).size) g a x ++ tail)

include hs loc schema relative in
/-- The emitted packet, with arbitrary trailing report operands, reads the true product
of physical site contributions exactly when the aggregate count bits match. -/
theorem checked_packet (reports : List (List ℕ)) (values : Fin reports.length → K) (tail : List Bool) :
    let D := packet N cell c siteID edgeID portID state reports
    let b := full N cell c state g a x tail
    MergeField.checked D b values = if MergeField.Matches D b then
      ∏ v : Owned N cell c, siteFactor N cell c siteID edgeID portID state (fun _ => fieldWeight (FieldPowers.entry values))
        (cellBoxes N cell c siteID state) (boxBase N cell c siteID state) g x v a else 0 := by
  dsimp only
  let sites := orderedSites N cell c siteID
  let base := boxBase N cell c siteID state
  let merged := cellBoxes N cell c siteID state
  let val := FieldPowers.entry values
  let fac := fun v : Owned N cell c => siteFactor N cell c siteID edgeID portID state (fun _ => fieldWeight val) merged base g x v a
  have eq := MergeField.checked_merge sites (fun v => (state v.val).boxes)
    (siteRows N cell c siteID edgeID portID state base) reports (full N cell c state g a x tail) values
  refine eq.trans (if_congr Iff.rfl ?_ rfl)
  have parts : (sites.map (fun v => MergeField.guarded val
        ⟨merged,siteRows N cell c siteID edgeID portID state base v,[]⟩ (full N cell c state g a x tail))).prod =
      (sites.map fac).prod := by
    apply congrArg List.prod
    apply List.map_congr_left
    intro v _
    exact guarded_siteRows N cell c siteID edgeID portID state hs g a x val merged base loc
      (fun u r hr => (schema u r hr).1) (boxBase_fits N cell c siteID state) (boxBase_read N cell c siteID state)
      (fun u => (relative u.val).reachable _) v tail
  refine parts.trans ?_
  have nodup : sites.Nodup := by apply Finset.sort_nodup
  have whole : sites.toFinset = Finset.univ := by apply Finset.sort_toFinset
  exact (List.prod_toFinset fac nodup).symm.trans (congrArg (Finset.prod · fac) whole)

include hs loc schema relative in
/-- At the uniquely installed physical staging tape, the actual packet reads all earlier
private choices, preserving each rejection, sign and paid-entry value in the merged product. -/
theorem checked_install (reports : List (List ℕ)) (values : Fin reports.length → K) (tail : List Bool)
    (work : Work N cell c state) :
    let D := packet N cell c siteID edgeID portID state reports
    let a := install N cell c siteID edgeID portID state hs g x work
    let b := full N cell c state g a x tail
    MergeField.checked D b values = if MergeField.Matches D b then
      ∏ v : Owned N cell c, ((state v.val).observe (Inherited.bits (work v)
        (canonical N cell c edgeID portID v g x ∘ Fin.cast (hs v.val)))).elim 0 (fieldWeight (FieldPowers.entry values))
      else 0 := by
  dsimp only
  let a := install N cell c siteID edgeID portID state hs g x work
  let val := FieldPowers.entry values
  refine (checked_packet N cell c siteID edgeID portID state hs loc schema relative g a x reports values tail).trans
    (if_congr Iff.rfl (Finset.prod_congr rfl (fun v _ => ?_)) rfl)
  exact siteFactor_install N cell c siteID edgeID portID state hs g x (fun _ => fieldWeight val)
    (cellBoxes N cell c siteID state) (boxBase N cell c siteID state) loc (fun u r hr => (schema u r hr).1)
    (boxBase_fits N cell c siteID state) (boxBase_read N cell c siteID state)
    (fun u => (relative u.val).reachable _) work v

include hs loc schema relative in
/-- Every full slab tape outside the unique installed image contributes zero, for
arbitrary declared count words and even when its private factor reads succeed. -/
theorem checked_uninstalled (reports : List (List ℕ)) (values : Fin reports.length → K) (tail : List Bool)
    (bad : install N cell c siteID edgeID portID state hs g x (extract N cell c siteID state a) ≠ a) :
    MergeField.checked (packet N cell c siteID edgeID portID state reports) (full N cell c state g a x tail) values = 0 := by
  have missing := mt (install_iff N cell c siteID edgeID portID state hs g x (cellBoxes N cell c siteID state) a).mp bad
  obtain ⟨v,hv⟩ := not_forall.mp missing
  rw [checked_packet N cell c siteID edgeID portID state hs loc schema relative g a x reports values tail]
  split
  · apply Finset.prod_eq_zero (Finset.mem_univ v)
    unfold siteFactor
    rw [ite_eq_right hv]
  · rfl

end Packing.Inherited.Placement

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedMergedEnds
section
/-! # Merged cell readback on the independently opened cube endpoints

The external vector orders the source end, destination end and exterior
port lanes of this cell. Combining it with the true raw work choice gives
the sparse private contribution on the original network, even when the two
opened packet ends differ. The installed physical tape uses the forced
incidence words, and the checker reads its count operands on that tape.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Placement

open CellSparse CellAddresses Crossing Cube.Physical Cube.Physical.NativeAssignments
open scoped Classical

variable {D M np ns : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {C : Type} [DecidableEq C] (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin ns)
    (edgeID : N.Edge ↪ Fin M) (portID : P ↪ Fin np) (state : N.Site → Site)

variable (ports : Ports bits) (ends : Bool → LiveBit N cell → Bool)

noncomputable def delivered (u : Supplied N cell c) : Fin (suppliedWidth N cell c u) → Bool :=
  match u with
  | .inl e => fun j => ends (decide (cell (N.src e.val.val) ≠ c)) ⟨e.val,j⟩
  | .inr p => ports p.val

/-- Flatten all independently delivered cable endpoints and external ports into the cell's supplied order. -/
noncomputable def endSupply : Fin (suppliedSize N cell c) → Bool :=
  (suppliedWords N cell c edgeID portID).symm (delivered N cell c ports ends)

/-- The per-cell raw vector comprises the original internal cables and only the prior site work bits. -/
abbrev RawWork := ∀ c, Fin (externalBase N cell c (fun u => (state u).work)) → Bool

variable (raw : RawWork N cell state)

noncomputable abbrev wires (v : C) := privateWires N cell (fun u => (state u).work) v (raw v)

/-- The original shared internal cable values extracted at the exact finite cell addresses. -/
noncomputable def insideOfRaw (v : C) : N.InsideAssignment cell v := guessedWords N cell v edgeID (wires N cell state raw v)

/-- All original per-site choices from the raw work part of this cell. -/
noncomputable def workOfRaw : Work N cell c state :=
  siteWords N cell c siteID (fun u => (state u).work)
    (privateStaging N cell (fun u => (state u).work) c (raw c))

theorem supplied_at (u : Supplied N cell c) (j : Fin (suppliedWidth N cell c u)) :
    endSupply N cell c edgeID portID ports ends (suppliedOrdinal N cell c edgeID portID u j) =
      delivered N cell c ports ends u j :=
  congrFun (congrFun ((suppliedWords N cell c edgeID portID).apply_symm_apply (delivered N cell c ports ends)) u) j

theorem wire_ends (v : {v : N.Site // cell v = c}) (e : Incident N v.val) (j : Fin (N.width e.val)) :
    (wire N cell c edgeID portID v e j).elim (wires N cell state raw c) (endSupply N cell c edgeID portID ports ends) =
      siteWord N cell v.val e (insideOfRaw N cell edgeID state raw) ends j := by
  by_cases hc : cell (N.src e.val) = cell (N.dst e.val)
  · have hsrc : cell (N.src e.val) = c := by
      rcases e.property with h|h
      · exact (congrArg cell h).trans v.property
      · exact hc.trans ((congrArg cell h).trans v.property)
    have transport (f : N.Edge) (c' : C) (h : cell (N.src f) = c') (same : cell (N.src f) = cell (N.dst f)) (k : Fin (N.width f)) :
        insideOfRaw N cell edgeID state raw c' ⟨f,h,same.symm.trans h⟩ k =
        insideOfRaw N cell edgeID state raw (cell (N.src f)) ⟨f,rfl,same.symm⟩ k := by subst c'; rfl
    simp only [wire,siteWord,dite_eq_left hc]
    exact transport e.val c hsrc hc j
  · have dir : cell (N.src e.val) ≠ c ↔ N.src e.val ≠ v.val := by
      constructor
      · intro h he; exact h ((congrArg cell he).trans v.property)
      · intro h he
        rcases e.property with hit|hit
        · exact h hit
        · exact hc (he.trans ((congrArg cell hit).trans v.property).symm)
    simp only [wire,siteWord,dite_eq_right hc,Sum.elim_inr]
    have hr := supplied_at N cell c edgeID portID ports ends (.inl ⟨⟨e.val,hc⟩,
      e.property.imp (fun h => (congrArg cell h).trans v.property) (fun h => (congrArg cell h).trans v.property)⟩) j
    exact hr.trans (congrArg (fun b => ends b ⟨⟨e.val,hc⟩,j⟩) (Bool.decide_congr dir))

/-- The true packed local input vector agrees with the original site's independent
source/destination read at every incidence ordinal. -/
theorem canonical_ends (v : {v : N.Site // cell v = c}) :
    canonical N cell c edgeID portID v (wires N cell state raw c) (endSupply N cell c edgeID portID ports ends) =
    inputWords N edgeID portID v.val (fun e => siteWord N cell v.val e (insideOfRaw N cell edgeID state raw) ends)
      (fun p => ports p.val) := by
  unfold canonical
  congr 1
  · funext e j
    exact wire_ends N cell c edgeID portID state ports ends raw v e j
  · funext p j
    exact supplied_at N cell c edgeID portID ports ends (.inr ⟨p.val,(congrArg cell p.property).trans v.property⟩) j

variable {K : Type*} [Field K] [Fintype K] (hs : ∀ v, (state v).incoming = incoming N v)
    (loc : ∀ v, (state v).Local) (schema : ∀ v, (state v).Schema) (relative : ∀ v, (state v).RelativeBoxes)

include loc schema relative in
/-- Full signed packet/scanner result on the installed version of every actual raw work
tape, with independently routed cube ends and the real supplied exterior port bits. -/
theorem checked_raw (reports : List (List ℕ)) (values : Fin reports.length → K) (tail : List Bool) :
    let g := wires N cell state raw c
    let x := endSupply N cell c edgeID portID ports ends
    let work := workOfRaw N cell c siteID state raw
    let a := install N cell c siteID edgeID portID state hs g x work
    let b := lookup (bank N cell c (fun v => (state v).size) g a x ++ tail)
    let D := packet N cell c siteID edgeID portID state reports
    MergeField.checked D b values = if MergeField.Matches D b then
      ∏ v : {v : N.Site // cell v = c},
        ((state v.val).observe (Inherited.bits (work v) (fun j => inputWords N edgeID portID v.val
          (fun e => siteWord N cell v.val e (insideOfRaw N cell edgeID state raw) ends)
          (fun p => ports p.val) (Fin.cast (hs v.val) j)))).elim 0 (fieldWeight (FieldPowers.entry values))
      else 0 := by
  intro g x work a b D
  have eq := checked_install N cell c siteID edgeID portID state hs loc schema relative g x reports values tail work
  refine eq.trans (if_congr Iff.rfl (Finset.prod_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun v _ => ?_)) rfl)
  have h := canonical_ends N cell c edgeID portID state ports ends raw v
  exact congrArg (fun f : Fin (incoming N v.val) → Bool =>
    ((state v.val).observe (Inherited.bits (work v) (f ∘ Fin.cast (hs v.val)))).elim 0 (fieldWeight (FieldPowers.entry values))) h

end Packing.Inherited.Placement

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalOwnedCellProduct
section
/-! # The true raw field weight as the product over the owned private cells

Once the checked shared and local packet payloads are fixed, each host cell
uses only its own flat private vector. Its incoming lanes read its own end
of each delivered crossing, together with its actual supplied public ports.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldSiteDirectory

open Crossing Packing Packing.Inherited Packing.CellAddresses BorderVNP.Cube
open Cube.Physical Cube.Physical.NativeAssignments Cube.Scatter.Assignment
open scoped BigOperators Classical

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

variable {D m teams : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] {T : N.Tables F} (S : FieldSiteDirectory N T) (L : FieldPacketPlan N F)
  (siteID : N.Site ↪ Fin m)
  (owners : (Packet L.dimension L.alphabet L.blocks → Selector L.dimension L.alternatives L.copies) →
    Fin L.alphabet → Fin teams)

abbrev Route := Routed (b := L.bitWidth) (s := L.supply) owners

/-- The independently routed bits, which have the same values for every
choice of private inside wires and sparse work tapes. -/
def cubeInputs (q : Route L owners) :
    CubeTerm (Packet L.dimension L.alphabet L.blocks) (SingleSlot L.dimension L.alphabet L.blocks (L.copies*L.bitWidth))
      L.dimension L.bitWidth L.copies L.alternatives L.supply D :=
  let u := q.1
  let z := (payloadEquiv (D := D) (b := L.bitWidth) (s := L.supply) u).symm
    (lookup q.2)
  (z.1,z.2.1,⟨u,z.2.2⟩)

/-- Source and destination end values read by the true incidence serializer. -/
def routedEnds (q : Route L owners) (side : Bool) (bit : LiveBit N L.cell) : Bool :=
  let z := cubeInputs L owners q
  readEnd z.1 z.2.1 side (L.slot bit)

/-- A true raw assignment identifies its original sparse work words and
originally shared local wires without reconstructing any other cell. -/
theorem routed_read (q : Route L owners) (raw : S.FlatWork L) :
    S.routedRawEquiv L siteID owners (q,raw) =
      (S.workOfFlat L siteID raw,
        (Placement.insideOfRaw N L.cell S.edgeID S.site raw,cubeInputs L owners q)) := rfl

/-- The factor of one physical host cell at its flat vector and delivered ends. -/
noncomputable def rawCell (x : Ports bits) (q : Route L owners) (c : L.Cell)
    (g : Fin (externalBase N L.cell c S.workWidth) → Bool) : F :=
  let inner := privateWires N L.cell S.workWidth c g
  let incoming := Placement.endSupply N L.cell c S.edgeID S.portID x (routedEnds L owners q)
  let works := siteWords N L.cell c siteID S.workWidth (privateStaging N L.cell S.workWidth c g)
  ∏ v : {v : N.Site // L.cell v = c},
    ((S.site v.val).observe (Inherited.bits (works v)
      ((Placement.canonical N L.cell c S.edgeID S.portID v inner incoming) ∘ Fin.cast (S.incoming v.val)))).elim 0
        (fieldWeight S.values)

/-- Unused slot ends are checked exactly in the locations opened by the
selected packet layout. -/
def pinsPass (q : Route L owners) : Prop :=
  let z := cubeInputs L owners q
  ∀ a ∉ Set.range L.slot, readEnd z.1 z.2.1 false a = false ∧ readEnd z.1 z.2.1 true a = false

/-- At a fixed public packet and private routing choice, the full sparse
host factorizes into independent physical owned-cell operands and the cube scalars. -/
theorem pathValue_eq_cells (x : Ports bits) (q : Route L owners) (raw : S.FlatWork L) :
    let a := S.routedRawEquiv L siteID owners (q,raw)
    S.pathValue L x a.2 a.1 =
      (if pinsPass L owners q then ∏ c, S.rawCell L siteID owners x q c (raw c) else 0) *
        cubeTermWeight L.table (fun _ _ => 1) (cubeInputs L owners q) := by
  intro a
  dsimp only [a]
  rw [S.routed_read L siteID owners q raw]
  unfold pathValue hostValue
  congr 1
  dsimp only
  unfold pinsPass
  split_ifs with ok
  · rw [← Fintype.prod_fiberwise L.cell (fun v => S.siteValue L x
      (Placement.insideOfRaw N L.cell S.edgeID S.site raw,cubeInputs L owners q) v (S.workOfFlat L siteID raw v))]
    apply Finset.prod_congr rfl
    intro c _
    unfold rawCell
    apply Finset.prod_congr (Finset.ext fun _ => by simp)
    intro v _
    have word := Placement.canonical_ends N L.cell c S.edgeID S.portID S.site x (routedEnds L owners q) raw v
    have work := S.workOfFlat_cell L siteID raw c v
    unfold siteValue input
    rw [work]
    exact congrArg (fun f => ((S.site v.val).observe (Inherited.bits
      (siteWords N L.cell c siteID S.workWidth (privateStaging N L.cell S.workWidth c (raw c)) v)
      (f ∘ Fin.cast (S.incoming v.val)))).elim 0 (fieldWeight S.values)) word.symm
  · rfl

/-- The cells' native private computations can sum independently once
their received payloads have been fixed. -/
theorem sum_flat_cells (x : Ports bits) (q : Route L owners) :
    (∑ raw : S.FlatWork L, let a := S.routedRawEquiv L siteID owners (q,raw)
      S.pathValue L x a.2 a.1) =
      (if pinsPass L owners q then ∏ c, ∑ g, S.rawCell L siteID owners x q c g else 0) *
        cubeTermWeight L.table (fun _ _ => 1) (cubeInputs L owners q) := by
  simp_rw [S.pathValue_eq_cells L siteID owners x q]
  rw [← Finset.sum_mul]
  by_cases ok : pinsPass L owners q
  · simp only [ite_eq_left ok]
    rw [Fintype.prod_sum]
  · simp only [ite_eq_right ok,Finset.sum_const_zero]

end FiniteDiagonal.FieldSiteDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorMergedSite
section
/-! # The actual merged finite cell packet and its bit-major field reports -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Merged

open VPVNP Crossing Packing Packing.CellAddresses Packing.Inherited CellSparse
open FiniteDiagonal.CellTrace RoutingISA RoutingISA.CompactMachine
open scoped BigOperators Classical

variable {D M np ns : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  {C : Type} (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin ns)
  (edgeID : N.Edge ↪ Fin M) (portID : P ↪ Fin np) (state : N.Site → Site)

/-- The actual physical owned-cell table treated as one inherited site. Its
private extent contains the real within-cell wires and all fully staged
work slabs, and its external extent contains just the delivered endpoints. -/
noncomputable def site : Site :=
  let D := Placement.packet N cell c siteID edgeID portID state []
  ⟨externalBase N cell c (fun v => (state v).size),suppliedSize N cell c,D.boxes,[D.records]⟩

/-- The synthetic site's directory is exactly the real rebased and merged
geometry packet before supplying its finite scalar-report addresses. -/
theorem directory_eq :
    (site N cell c siteID edgeID portID state).directory =
      Placement.packet N cell c siteID edgeID portID state [] := by
  simp [site,Site.directory,Site.rows,Placement.packet,Directory.mergeSites]

/-- Attaching the chronological bit-major report metadata does not change
any inherited box byte or private wire interval. -/
theorem report_directory (scalars digits : ℕ) :
    PackedSite.directory (site N cell c siteID edgeID portID state) scalars digits =
      Placement.packet N cell c siteID edgeID portID state
        (Reports.fields (site N cell c siteID edgeID portID state).size scalars digits) := by
  unfold PackedSite.directory
  rw [directory_eq]
  rfl

section
variable {F : Type*} [Field F] [Fintype F] (s : Site) (digits : ℕ)

/-- The actual compact native validator inputs, including the chronological
bit-major scalar report after the original delivered fields. -/
noncomputable def validator (x : Fin s.incoming → Bool) (report : Fin (Fintype.card F) → Fin digits → Bool) : CellInput :=
  ⟨PackedSite.directory s (Fintype.card F) digits,s.work,PackedSite.external s x report⟩

/-- The actual field product read by the fixed scalar routine from this
particular matrix of count bits. -/
noncomputable def reportScalar (report : Fin (Fintype.card F) → Fin digits → Bool) : F :=
  ∏ v, (Fintype.equivFin F).symm v ^ FieldPowers.digits (List.ofFn (report v))

/-- Summing the signed validator times the real scalar-return value over
all physical reports restores exactly the original site's full value. -/
theorem sum_validator (locality : s.Local) (x : Fin s.incoming → Bool)
    (range : ∀ (g : Fin s.work → Bool) obs, s.observe (Inherited.bits g x) = some obs → ∀ j ∈ obs.filterMap Prod.snd, j < Fintype.card F)
    (fit : ∀ (g : Fin s.work → Bool) obs, s.observe (Inherited.bits g x) = some obs → (obs.filterMap Prod.snd).length < 2^digits) :
    (∑ report : Fin (Fintype.card F) → Fin digits → Bool,
      ((validator s digits x report).weight : F) * reportScalar digits report) =
      s.value (fieldWeight (FieldPowers.entry (Fintype.equivFin F).symm)) x := by
  change (∑ report : Fin (Fintype.card F) → Fin digits → Bool,
    ((∑ g : Fin s.work → Bool, (PackedSite.directory s (Fintype.card F) digits).weight
      (lookup (List.ofFn g ++ PackedSite.external s x report)) : ℤ) : F) * reportScalar digits report) = _
  simp only [Int.cast_sum,Finset.sum_mul,reportScalar]
  rw [Finset.sum_comm]
  have eq := PackedSite.site_field (F := F) s (digits := digits) locality x range fit
  simpa only [Compact.assignmentTails_sum] using eq

end
end FiniteEvaluator.Merged

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalPublicTerms
section
/-! # Contracting the independent private work in each received public term

Once the epoch, selector words and the delivered and co-located payloads
are fixed, the finite-field validator and scalar calls can sum each cell's
private work independently. The selected scalar table entries at cube
vertices are then read in the actual team visit order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube Cube.Physical Cube.Scatter.Assignment Physical.NativeAssignments
open FiniteEvaluator.CubeVisits
open scoped BigOperators Classical

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
  (V : FieldRawLayout L S)

/-- The checked words at the interface between routed data preparation
and the independent owned-cell private computations. -/
abbrev Public (R : ℕ) :=
  {z : Routed.Words L.dimension L.alphabet (Fin (R+1)) // Routed.Accepts L.bitWidth L.supply (V.owners R) z}

/-- Recovered selected packets and physically routed bits for a public word. -/
noncomputable def readPublic (R : ℕ) (z : V.Public R) := (Routed.wordsEquiv (V.owners R) L.bitWidth L.supply).symm z

/-- The assigned public factor after summing all genuine private cell work. -/
noncomputable def publicValue (R : ℕ) (x : Ports bits) (z : V.Public R) : F :=
  let q := V.readPublic R z
  (if FieldSiteDirectory.pinsPass L (V.owners R) q then
    ∏ c, ∑ g, S.rawCell L V.siteID (V.owners R) x q c g else 0) *
      cubeTermWeight L.table (fun _ _ => 1) (FieldSiteDirectory.cubeInputs L (V.owners R) q)

/-- Full scalar contraction over only the public and delivered choices,
with all signed and field-valued local work summed in its own physical cell. -/
theorem value_eq_public (R : ℕ) (x : Ports bits) :
    let e := Routed.wordsEquiv (V.owners R) L.bitWidth L.supply
    letI := Fintype.ofEquiv _ e
    N.value T x = ∑ z : V.Public R, V.publicValue R x z := by
  intro e
  let : Fintype (V.Public R) := Fintype.ofEquiv _ e
  rw [S.value_eq_raw_sum L V.siteID (V.owners R) x,Fintype.sum_prod_type]
  refine Eq.trans ?_ (e.symm.sum_comp (fun q =>
    (if FieldSiteDirectory.pinsPass L (V.owners R) q then
      ∏ c, ∑ g, S.rawCell L V.siteID (V.owners R) x q c g else 0) *
        cubeTermWeight L.table (fun _ _ => 1) (FieldSiteDirectory.cubeInputs L (V.owners R) q))).symm
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro q _
  exact S.sum_flat_cells L V.siteID (V.owners R) x q

/-- The true owner of a host cell at the physically chosen coordinate. -/
noncomputable def cellOwner (R : ℕ) (z : V.Public R) (c : L.Cell) : Fin (R+1) :=
  let q := V.readPublic R z
  V.owners R q.1 (L.label c (chosen L.bitWidth L.supply q.1))

/-- Product of the contracted host cells and all cube scalar visits of one
team, in the actual owned-vertex enumeration. -/
noncomputable def ownedPublicValue (R : ℕ) (entry : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
    (x : Ports bits) (z : V.Public R) (u : Fin (R+1)) : F :=
  let q := V.readPublic R z
  let a := FieldSiteDirectory.cubeInputs L (V.owners R) q
  let visits := teamList (chosen L.bitWidth L.supply q.1) L.blocks (V.owners R q.1) u
  (∏ c : {c : L.Cell // V.cellOwner R z c = u}, ∑ g, S.rawCell L V.siteID (V.owners R) x q c.val g) *
    ∏ j : Fin visits.length, selected entry a visits[j]

/-- Every physical team contributes its host cells and cube vertices once
at the selected public word. Any failing unused-bit test contributes zero. -/
theorem public_eq_owned (R : ℕ) (entry : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
    (same : ∀ p, L.table p = entry) (x : Ports bits) (z : V.Public R) :
    V.publicValue R x z =
      if FieldSiteDirectory.pinsPass L (V.owners R) (V.readPublic R z) then
        ∏ u, V.ownedPublicValue R entry x z u else 0 := by
  let q := V.readPublic R z
  let a := FieldSiteDirectory.cubeInputs L (V.owners R) q
  unfold publicValue
  dsimp only
  split_ifs with hp
  · simp only [ownedPublicValue,Finset.prod_mul_distrib]
    apply congrArg₂ (· * ·)
    · exact (Fintype.prod_fiberwise (V.cellOwner R z) (fun c => ∑ g, S.rawCell L V.siteID (V.owners R) x q c g)).symm
    · have ht : L.table = fun _ => entry := funext same
      rw [ht]
      exact (cube_product (chosen L.bitWidth L.supply q.1) (V.owners R q.1) entry a).symm
  · exact zero_mul _

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI
end
end
end
