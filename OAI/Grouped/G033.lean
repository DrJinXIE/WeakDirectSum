module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Grouped.G012
public import OAI.Grouped.G019
public import OAI.Grouped.G006
public import OAI.Grouped.G011
public import OAI.Grouped.G024
public import OAI.Grouped.G001
public import OAI.Grouped.G017
public import OAI.Grouped.G014
public import OAI.Fused.B0324
public import OAI.Grouped.G030
public import OAI.Compact.P015
public import OAI.Grouped.G026
public import OAI.Grouped.G016
public import OAI.Grouped.G008
public import OAI.Grouped.G025
public import OAI.Compact.P031
public import OAI.Grouped.G009
public import OAI.Compact.P027
public import OAI.Fused.B0076x4
public import OAI.Fused.B0321x0
public import OAI.Fused.B0325
public import OAI.Grouped.G021
public import OAI.Fused.B0320x1

@[expose] public section

-- CLEAN MODULE OAI.Compact.P049
section


-- ORIGINAL MODULE OAI.Fused.B0268x1
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalFinePack
section
/-! # Returning from grouped external words to the original public bits

A grouped network reads only the lanes assigned to its original ports. Passing its
tables through the fine view therefore recovers their tensor on every setting of
the width-one ports, including layouts with unused lanes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FineView

open Crossing CellEntries

variable {D : ℕ} {P A : Type} (N : Network D P (fun _ => 1)) (width : A → ℕ)
  (lane : P ↪ Σ a, Fin (width a)) (owner : A → N.Site)
  (aligned : ∀ p, owner (lane p).1 = N.attach p)

/-- Restricting the zero extension to its named lanes recovers every original bit. -/
theorem readExternal_extend (x : Ports (fun _ : P => 1)) :
    Network.readExternal width lane (extend lane x) = x := by
  funext p i
  obtain rfl := Subsingleton.elim i 0
  exact extend_lane lane x p

/-- Grouping the public ports and exposing their fine lanes again preserves the
original contraction for arbitrary local tables and public inputs. -/
theorem value_after_pack {K : Type*} [CommSemiring K] (table : N.Tables K)
    (x : Ports (fun _ : P => 1)) :
    (layout (N.packExternal width owner) lane).value
      (tables _ lane (N.externalTables width lane owner aligned table)) x = N.value table x := by
  rw [value, Network.value_packExternal, readExternal_extend]

variable {Team Param Gadget : Type*} [Fintype Team] [Fintype Param] {b : ℕ}

/-- The same round trip preserves the polynomial tensor of a tracked term for every
interpretation of the gadgets and every fine input. -/
theorem tracked_tensor_after_pack {K : Type*} [CommSemiring K]
    (t : Tracked Team Param Gadget b N) (values : Gadget → K) (x : Ports (fun _ : P => 1)) :
    ((tracked (N.packExternal width owner) lane (t.packExternal width lane owner aligned)).valued
      values).tensor x = (t.valued values).tensor x := by
  rw [tracked_tensor]
  change (t.valued values).tensor (Network.readExternal width lane (extend lane x)) = _
  rw [readExternal_extend]

end Diagonal.ExternalSew.FineView

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalGroupedCopies
section
/-! # Independent private choices inside each repeated input tile -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Tracked

open Crossing
open scoped Classical BigOperators

variable {D copies exp : ℕ} {Team Param Gadget P A H : Type}
    [Fintype Team] [Fintype Param] [Fintype H]
    {bits : P → ℕ} {N M : Network D P bits}

/-- Install named tables on a public directory proved to be the same network. -/
def castLayout (eqn : N = M) (t : Tracked Team Param Gadget exp N) :
    Tracked Team Param Gadget exp M := eqn ▸ t

/-- Installation through equality of the directory preserves all local reads. -/
theorem castLayout_tensor {E : Type*} [CommSemiring E] (eqn : N = M) (t : Tracked Team Param Gadget exp N)
    (values : Gadget → E) (x : Ports bits) :
    ((t.castLayout eqn).valued values).tensor x = (t.valued values).tensor x := by cases eqn; rfl

variable {N : Network D P (fun _ => 1)} (width : A → ℕ) (lane : P ↪ Σ a, Fin (width a)) (owner : A → N.Site)
    (aligned : ∀ p, owner (lane p).1 = N.attach p)
    (base : H → Tracked Team Param Gadget exp N)

/-- Each bottom copy has its own fine private assignment. The public directory
groups its lanes with all other copies belonging to the same physical tile. -/
noncomputable def groupedCopies (hidden : Fin copies → H) :
    Tracked (Fin copies × Team) Param Gadget exp (N.groupedRepeat width owner copies) :=
  let tags := fun i => (base (hidden i)).tags
  let pack : Tracked (Fin copies × Team) Param Gadget exp (N.repeatGrid copies) :=
    ⟨repeatedTags tags,PowerWords.repeated tags (fun i => (base (hidden i)).words)⟩
  pack.packExternal _ (Network.repeatLane width lane copies) owner (fun p => aligned p.2)

/-- Summation over the independent private bits inside one bundle gives the
product of the original single-copy contractions at the addressed lane words. -/
theorem sum_groupedCopies {E : Type*} [CommSemiring E] (values : Gadget → E)
    (x : Ports (fun a => copies*width a)) :
    (∑ z : Fin copies → H, ((groupedCopies width lane owner aligned base z).valued values).tensor x) =
      ∏ i : Fin copies, ∑ z : H, ((base z).valued values).tensor (fun p _ =>
        let a := Network.repeatLane width lane copies (i,p)
        x a.1 a.2) := by
  rw [Fintype.prod_sum]
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro z _
  exact value_repeatedTags (fun i => (base (z i)).tags) values
    (Network.readExternal _ (Network.repeatLane width lane copies) x)

end Diagonal.CellEntries.Tracked

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.FiniteEvaluatorTrace
section


/-! # The field product of the assembled word evaluator

The fetched program counter identifies the actual routine even when two private
opcodes read identical words and have identical signed outcomes. Recording those
identifiers during the native trace makes field-valued sequence composition exact.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA TeamRAM FieldProcessor
open scoped BigOperators

variable {w p a r k : ℕ} {Q Γ : Type} {m g : ℕ} {F : Type*} [Field F]

/-- A marked event retains the resolved private routine identifier; ordinary
word operations and signs have no identifier. -/
abbrev Mark (a w : ℕ) := Option (Fin a) × TeamRAM.Event w

/-- The routine identifier actually selected by the current register bank. -/
def privateID : TeamOpcode.Exit p r a → Option (Fin a)
  | .call j .. => some j
  | _ => none

/-- Read an exact chronological instruction trace with the fetched private ID
attached to each event. The source machine determines each next PC. -/
def trace (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (mac : TeamOpcode.Macros w a) :
    TeamOpcode.State w p r → List (TeamRAM.Event w) → List (Mark a w)
  | _, [] => []
  | s, e :: es => match (P.fetch pub mac s).advance e.choices e.old with
    | none => []
    | some (z,_) => (privateID (TeamOpcode.prepare P pub s).1,e) :: trace P pub mac z es

/-- Field scalar of the actual selected routine on the true read words and
binary choices, or the ordinary signed field factor of a native operation. -/
noncomputable def value (lib : Fin a → TeamSite.Macro Q Γ m g) (ret : Returns Q Γ F m a) (fuel : ℕ) (x : Mark a w) : F :=
  match x.1 with
  | some j => (returned (lib j) (ret j) fuel x.2).getD 0
  | none => (x.2.sign.value : F)

variable {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w} {mac : TeamOpcode.Macros w a}

/-- Trace attachment commutes with concatenation from the native machine's
actual intermediate control and memory. -/
theorem trace_append {s mem es z mz} (walk : NativePrefix (P.fetch pub mac) s mem es z mz) (rest : List (TeamRAM.Event w)) :
    trace P pub mac s (es++rest) = trace P pub mac s es ++ trace P pub mac z rest := by
  induction walk with
  | nil => rfl
  | cons _ step _ ih => simp only [List.cons_append,trace,step,ih]

/-- The field path product in the assembled program equals the chronological
product of its resolved marks on any native prefix, including a zero private return. -/
theorem trace_value (lib : Fin a → TeamSite.Macro Q Γ m g) (ret : Returns Q Γ F m a) (fuel : ℕ) {s mem es z mz}
    (h : NativePrefix (P.fetch pub (TeamSiteEvents.macros lib fuel)) s mem es z mz) :
    pathProduct P pub lib ret fuel s es = ((trace P pub (TeamSiteEvents.macros lib fuel) s es).map (value lib ret fuel)).prod := by
  induction h with
  | nil => rfl
  | @cons s mem action bits next sg rest z mz _ step _ ih =>
    simp only [pathProduct,foldEvents,trace,step,List.map_cons,List.prod_cons] at ih ⊢
    rw [ih]
    cases tag : (TeamOpcode.prepare P pub s).1 <;> rfl

/-- Forgetting the IDs of a real marked trace recovers every original event. -/
theorem trace_events {s mem es z mz} (h : NativePrefix (P.fetch pub mac) s mem es z mz) :
    (trace P pub mac s es).map Prod.snd = es := by
  induction h with
  | nil => rfl
  | cons _ step _ ih => simp only [trace,step,List.map_cons,ih]

def burstAction : TeamTranscript.Action (Word w) → Bool
  | .burst .. => true
  | .ordinary .. => false

/-- Whether a real physical event reads a private burst, including length zero. -/
def burst (e : TeamRAM.Event w) : Bool := burstAction e.action

private theorem native_ordinary (a : CallAction w (PrivateRAM.LogConfig w p r)) {x : TeamTranscript.Action (Word w)}
    (ok : (TeamOpcode.nativeAction a).action = some x) : burstAction x = false := by
  cases a with
  | finish z => cases z <;> contradiction
  | reject => contradiction
  | _ => obtain rfl := Option.some.inj ok; rfl

/-- Every actual burst mark has exactly its fetched routine ID. This includes
zero-length private reads, which ordinary charge-based filters would omit. -/
theorem trace_bursts {s mem es z mz} (h : NativePrefix (P.fetch pub mac) s mem es z mz) :
    ∀ x ∈ trace P pub mac s es, x.1.isSome = burst x.2 := by
  induction h with
  | nil => simp [trace]
  | @cons s mem act bs next sg rest z mz action step _ ih =>
    rw [trace,step]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · let e : TeamRAM.Event w := ⟨act,previous mem act,bs,sg⟩
      change (privateID (TeamOpcode.prepare P pub s).1).isSome = burst e
      rw [← TeamOpcode.prepare_action] at action
      cases tag : (TeamOpcode.prepare P pub s).1 with
      | native cb =>
        rw [tag] at action
        exact (native_ordinary (cb.action (TeamOpcode.prepare P pub s).2) action).symm
      | sign b pc =>
        rw [tag] at action
        have eq := Option.some.inj action
        change TeamTranscript.Action.ordinary none = act at eq
        simp only [burst,burstAction,e,← eq,privateID,Option.isSome_none]
      | call j addr len pc =>
        rw [tag] at action
        simp only [TeamOpcode.Exit.action,Instr.action] at action
        split at action <;> try contradiction
        have eq := Option.some.inj action
        simp only [burst,burstAction,e,← eq,privateID,Option.isSome_some]
    · exact ih x hx

end FiniteEvaluator

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.FiniteEvaluatorLink
section


/-! # Relocating chronological field traces within the assembled evaluator

A normal return carries a fixed marked event history in every table containing
its actual instruction rows. The continuation may be the next stage or a loop test.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA TeamRAM

variable {w p : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- The private identifiers occurring in a structured source fragment. -/
def uses (j : Macro) : Code → Bool
  | .call i .. => decide (i=j)
  | .seq a b | .ifEq _ _ a b | .ifLt _ _ a b | .choose a b => uses j a || uses j b
  | .whileLt _ _ a => uses j a
  | _ => false

/-- One chronological list of marked events read by every linked occurrence of the
fragment, and its actual private opcodes occur in the fragment's finite code. -/
structure Spelling (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (c : Code) (s : Bank w)
    (es : List (TeamRAM.Event w)) (xs : List (Mark 8 w)) : Prop where
  linked : ∀ (main : Code) (lab : ℕ → Fin (main.slots+1)) start finish, Contains main.row lab start finish c →
    trace main.program pub mac ⟨lab start,s⟩ es = xs
  ids : ∀ j e, (some j,e) ∈ xs → uses j c = true

/-- Actual native endpoint of a fragment in a containing structured table. -/
theorem linkedPrefix {c s mem es z mz} (run : Runs pub mac c s mem es z mz) {main : Code}
    {lab : ℕ → Fin (main.slots+1)} {start finish} (h : Contains main.row lab start finish c) :
    NativePrefix (main.program.fetch pub mac) ⟨lab start,s⟩ mem es ⟨lab finish,z⟩ mz := by
  simpa only [show fetch main.row pub mac = main.program.fetch pub mac from funext (fetch_row main pub mac)] using run.nativePrefix main.row lab h

/-- Both actual code intervals of a sequence. -/
theorem seq_intervals {main a b : Code} {lab : ℕ → Fin (main.slots+1)} {start finish}
    (h : Contains main.row lab start finish (.seq a b)) :
    Contains main.row lab start (start+a.slots) a ∧ Contains main.row lab (start+a.slots) finish b := by
  constructor <;> intro i hi hj
  · rw [h i hi (by simp only [Code.slots]; omega)]; simp [Code.emit,hj]
  · rw [h i (by omega) (by simp only [Code.slots]; omega)]; simp [Code.emit,not_lt.mpr hi]

private theorem tag_native (P : TeamOpcode.Program p 64 32 8) (pub : Arg → Word w) (pc : Fin p) (bank : Bank w)
    (h : P.tag pc = .native) : privateID (TeamOpcode.prepare P pub ⟨pc,bank⟩).1 = none := by
  simp only [TeamOpcode.prepare,h]
  split <;> rfl

private def atomID : Code → Option Macro
  | .call j .. => some j
  | _ => none

private theorem atomSpelling {c s mem action next sg bs} (hc : c.isAtom=true)
    (ha : (c.atom pub mac s).action = some action)
    (step : (c.atom pub mac s).advance bs (previous mem action) = some (next,sg)) :
    let e : TeamRAM.Event w := ⟨action,previous mem action,bs,sg⟩
    Spelling pub mac c s [e] [(atomID c,e)] := by
  intro e
  constructor
  · intro main lab start finish H
    have op := (fetch_entry H pub mac s).trans (fetch_atom lab start start finish c hc pub mac s)
    rw [fetch_row] at op
    have idEq : privateID (TeamOpcode.prepare main.program pub ⟨lab start,s⟩).1 = atomID c := by
      have tag : main.program.tag (lab start) = (c.emit lab start start finish).2 :=
        congrArg Prod.snd (H start le_rfl (Nat.lt_add_of_pos_right c.slots_pos))
      cases c <;> try contradiction
      all_goals simp only [Code.emit] at tag
      all_goals first
        | exact tag_native main.program pub (lab start) s tag
        | (simp only [TeamOpcode.prepare,tag,privateID,atomID])
    simp only [trace,e,op,resume_advance,step,Option.map_some,idEq]
  · intro j z hz
    have eq := congrArg Prod.fst (List.mem_singleton.mp hz)
    change some j = atomID c at eq
    cases c <;> try contradiction
    simp [atomID] at eq
    simp [uses,eq]

inductive Fork where
  | eq (x y : Reg)
  | lt (x y : Reg)
  | guess (bit : Bool)

def Fork.code : Fork → Code → Code → Code
  | .eq x y => .ifEq x y
  | .lt x y => .ifLt x y
  | .guess _ => .choose

def Fork.bit (s : Bank w) : Fork → Bool
  | .eq x y => decide (s x = s y)
  | .lt x y => decide (s x < s y)
  | .guess b => b

def Fork.event : Fork → TeamRAM.Event w
  | .eq .. | .lt .. => tick w
  | .guess b => choiceTick w b

theorem forkSpelling (f : Fork) (a b : Code) {s es xs}
    (child : Spelling pub mac (if f.bit s then a else b) s es xs) :
    Spelling pub mac (f.code a b) s (f.event::es) ((none,f.event)::xs) := by
  constructor
  · intro main lab start finish H
    let dest := if f.bit s then start+1 else start+1+a.slots
    have part : Contains main.row lab dest finish (if f.bit s then a else b) := by
      dsimp only [dest]
      split
      · apply H.forkLeft (b := b) (by cases f <;> rfl)
        intro i hlo hhi; cases f <;> simp only [Fork.code,Code.emit,ite_eq_right (Nat.ne_of_gt hlo),ite_eq_left hhi]
      · apply H.forkRight (a := a) (by cases f <;> rfl)
        intro i hlo hhi; cases f <;> simp only [Fork.code,Code.emit,ite_eq_right (Nat.ne_of_gt hlo),ite_eq_right (not_lt.mpr hhi)]
    have op := fetch_entry H pub mac s
    rw [fetch_row] at op
    have idEq : privateID (TeamOpcode.prepare main.program pub ⟨lab start,s⟩).1 = none := by
      apply tag_native
      have tag := congrArg Prod.snd (H start le_rfl (Nat.lt_add_of_pos_right (f.code a b).slots_pos))
      cases f <;> simpa only [Fork.code,Code.program,Code.emit,ite_true] using tag
    have step : (main.program.fetch pub mac ⟨lab start,s⟩).advance (f.event (w := w)).choices f.event.old =
        some (⟨lab dest,s⟩,.plus) := by
      rw [op]
      cases f <;> simp only [Fork.code,Fork.event,Code.emit,ite_true,fetch_jumpEq,fetch_jumpLt,fetch_choose,Instr.advance,tick,choiceTick,dest,Fork.bit,decide_eq_true_eq]
      all_goals split <;> simp_all
    simp only [trace,step,idEq,child.linked main lab dest finish part]
  · intro j e he
    rcases List.mem_cons.mp he with he | he
    · cases he
    · have idOk := child.ids j e he
      cases f <;> simp only [Fork.code,uses] <;> split at idOk <;> simp [idOk]

private theorem loopChild {main a : Code} {x y : Reg} {lab : ℕ → Fin (main.slots+1)} {start finish}
    (h : Contains main.row lab start finish (.whileLt x y a)) : Contains main.row lab (start+1) start a := by
  intro i hlo hhi
  rw [h i (by omega) (by simp only [Code.slots]; omega)]
  simp only [Code.emit,ite_eq_right (by omega : i≠start)]

private theorem loopHead {main a : Code} {x y : Reg} {lab : ℕ → Fin (main.slots+1)} {start finish}
    (h : Contains main.row lab start finish (.whileLt x y a)) (s : Bank w) (rest : List (TeamRAM.Event w)) :
    trace main.program pub mac ⟨lab start,s⟩ (tick w :: rest) =
      (none,tick w)::trace main.program pub mac ⟨if s x<s y then lab (start+1) else lab finish,s⟩ rest := by
  have op := fetch_entry h pub mac s
  rw [fetch_row] at op
  have tag : main.program.tag (lab start) = .native := by
    have hi := congrArg Prod.snd (h start le_rfl (Nat.lt_add_of_pos_right (Code.whileLt x y a).slots_pos))
    simpa only [Code.program,Code.emit,ite_true] using hi
  simp only [trace,tick,op,Code.emit,ite_true,fetch_jumpLt,Instr.advance,tag_native main.program pub (lab start) s tag]

/-- All actual instruction fetches in any linked occurrence of the run have
the same chronological words, branch scripts and routine identifiers. -/
theorem spelling {c s mem es z mz} (h : Runs pub mac c s mem es z mz) :
    ∃ xs, Spelling pub mac c s es xs := by
  induction h with
  | atom hc ha step => exact ⟨_,atomSpelling hc ha step⟩
  | seq first second ih1 ih2 =>
    obtain ⟨xs,hx⟩ := ih1
    obtain ⟨ys,hy⟩ := ih2
    refine ⟨xs++ys,⟨?_,?_⟩⟩
    · intro main lab start finish H
      obtain ⟨left,right⟩ := seq_intervals H
      rw [trace_append (linkedPrefix first left),hx.linked _ _ _ _ left,hy.linked _ _ _ _ right]
    · intro j e he
      exact (List.mem_append.mp he).elim (fun h => by simp [uses,hx.ids _ _ h]) (fun h => by simp [uses,hy.ids _ _ h])
  | @ifEq x y a b s _ _ _ _ _ ih =>
    obtain ⟨xs,hx⟩ := ih
    exact ⟨_,forkSpelling (.eq x y) a b (by simpa only [Fork.bit,decide_eq_true_eq] using hx)⟩
  | @ifLt x y a b s _ _ _ _ _ ih =>
    obtain ⟨xs,hx⟩ := ih
    exact ⟨_,forkSpelling (.lt x y) a b (by simpa only [Fork.bit,decide_eq_true_eq] using hx)⟩
  | @choose a b s _ _ _ _ bit _ ih =>
    obtain ⟨xs,hx⟩ := ih
    exact ⟨_,forkSpelling (.guess bit) a b hx⟩
  | whileDone guard =>
    exact ⟨[(none,tick w)],⟨fun _ _ _ _ H => by rw [loopHead H]; rfl,fun _ _ h => by simp at h⟩⟩
  | whileStep guard first tail ih1 ih2 =>
    obtain ⟨xs,hx⟩ := ih1
    obtain ⟨ys,hy⟩ := ih2
    refine ⟨(none,tick w)::(xs++ys),⟨?_,?_⟩⟩
    · intro main lab start finish H
      have body := loopChild H
      rw [loopHead H,ite_eq_left guard,trace_append (linkedPrefix first body),hx.linked _ _ _ _ body,hy.linked _ _ _ _ H]
    · intro j e he
      rcases List.mem_cons.mp he with h | h
      · cases h
      · exact (List.mem_append.mp h).elim (hx.ids _ _) (hy.ids _ _)

end FiniteEvaluator

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0272x2
section


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorSequence
section
/-! # Composing finite-field returns of the real emitted program

The two field products on the right are read from the standalone program
counters. The product on the left is read from the assembled program counters
after each private instruction has been relocated.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA TeamRAM FieldProcessor
open scoped BigOperators

variable {w m g : ℕ} {Q Γ : Type} {F : Type*} [Field F]

/-- The self-linkage labels of one concrete finite table. -/
def label (c : Code) (i : ℕ) : Fin (c.slots+1) := ⟨min i c.slots, by omega⟩

/-- Every opcode of a standalone source block occupies its actual emitted row. -/
theorem selfContains (c : Code) : Contains c.row (label c) 0 c.slots c := by
  intro i _ hi
  have hlt : i<c.slots := by omega
  simp [label,Code.row,min_eq_left hlt.le,hlt]
  rfl

/-- All genuine returns of a linked fragment retain the same resolved private IDs
and ordered events as execution starting at its own program counter zero. -/
theorem linked_trace {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {c s mem es t mt}
    (run : Runs pub mac c s mem es t mt) (main : Code) (lab : ℕ → Fin (main.slots+1)) {start finish}
    (H : Contains main.row lab start finish c) :
    trace main.program pub mac ⟨lab start,s⟩ es = trace c.program pub mac ⟨0,s⟩ es := by
  obtain ⟨xs,hx⟩ := spelling run
  have own := hx.linked c (label c) 0 c.slots (selfContains c)
  rw [show label c 0=0 by ext; simp [label]] at own
  exact (hx.linked main lab start finish H).trans own.symm

variable (pub : Arg → Word w) (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : FieldProcessor.Returns Q Γ F m 8) (fuel : ℕ)

/-- Field product over the actual standalone instruction fetches of a fragment. -/
noncomputable def weight (c : Code) (s : Bank w) (es : List (TeamRAM.Event w)) : F :=
  pathProduct c.program pub lib ret fuel ⟨0,s⟩ es

/-- The exact field weight of a fragment survives linkage into an enclosing machine. -/
theorem linked_weight {c s mem es t mt} (run : Runs pub (TeamSiteEvents.macros lib fuel) c s mem es t mt)
    (main : Code) (lab : ℕ → Fin (main.slots+1)) {start finish} (H : Contains main.row lab start finish c) :
    pathProduct main.program pub lib ret fuel ⟨lab start,s⟩ es = weight pub lib ret fuel c s es := by
  rw [trace_value lib ret fuel (linkedPrefix run H),linked_trace run main lab H]
  exact (trace_value lib ret fuel (DiagonalResidueRAM.at_last run)).symm

/-- Genuine consecutive fragments multiply even when their private routines
have different field return functions, share the same words, or return zero. -/
theorem weight_seq {a b s mem es t mt fs z mz}
    (r : Runs pub (TeamSiteEvents.macros lib fuel) a s mem es t mt)
    (q : Runs pub (TeamSiteEvents.macros lib fuel) b t mt fs z mz) :
    weight pub lib ret fuel (.seq a b) s (es++fs) =
      weight pub lib ret fuel a s es * weight pub lib ret fuel b t fs := by
  let c := Code.seq a b
  obtain ⟨left,right⟩ := seq_intervals (selfContains c)
  have atZero : label c 0=0 := by ext; simp [label]
  rw [weight,trace_value lib ret fuel (DiagonalResidueRAM.at_last (r.seq q)),← atZero,
    trace_append (linkedPrefix r left),linked_trace r c (label c) left,linked_trace q c (label c) right,
    List.map_append,List.prod_append]
  exact congrArg₂ (· * ·) (trace_value lib ret fuel (DiagonalResidueRAM.at_last r)).symm
    (trace_value lib ret fuel (DiagonalResidueRAM.at_last q)).symm

/-- Exact dependent field-valued sum over physical return histories of a sequence.
Each second-stage return is indexed in the true bank and memory left by the first. -/
theorem sum_seq (a b : Code) (s : Bank w) (mem : Memory w)
    [Fintype (Evaluator.Returns a pub (TeamSiteEvents.macros lib fuel) s mem)]
    [∀ x : Evaluator.Returns a pub (TeamSiteEvents.macros lib fuel) s mem,
      Fintype (Evaluator.Returns b pub (TeamSiteEvents.macros lib fuel) x.val.2.1 x.val.2.2)]
    [Fintype (Evaluator.Returns (.seq a b) pub (TeamSiteEvents.macros lib fuel) s mem)] :
    (∑ x : Evaluator.Returns (.seq a b) pub (TeamSiteEvents.macros lib fuel) s mem,
      weight pub lib ret fuel (.seq a b) s x.val.1) =
    ∑ x : Evaluator.Returns a pub (TeamSiteEvents.macros lib fuel) s mem,
      ∑ y : Evaluator.Returns b pub (TeamSiteEvents.macros lib fuel) x.val.2.1 x.val.2.2,
        weight pub lib ret fuel a s x.val.1 * weight pub lib ret fuel b x.val.2.1 y.val.1 := by
  classical
  rw [← (Evaluator.seqReturnEquiv a b pub (TeamSiteEvents.macros lib fuel) s mem).sum_comp,Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => weight_seq pub lib ret fuel x.property y.property

end FiniteEvaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorStatic
section
/-! # The fetched field factors of a single-routine evaluator stage -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA FieldProcessor TeamRAM

variable {w m g : ℕ} {Q Γ : Type} {F : Type*} [Field F]

/-- The field factor of one native event when all private instructions in the
stage call the indicated routine. Every ordinary event retains its own sign. -/
noncomputable def atID (j : Macro) (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : Returns Q Γ F m 8)
    (fuel : ℕ) (e : TeamRAM.Event w) : F :=
  if burst e then (returned (lib j) (ret j) fuel e).getD 0 else (e.sign.value : F)

/-- Read every native field factor from the true routine, whose identity is
verified from the actual compiled control flow of the stage. -/
theorem weight_atID (j : Macro) (pub : Arg → Word w) (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : Returns Q Γ F m 8)
    (fuel : ℕ) {c s mem es z mz} (run : Runs pub (TeamSiteEvents.macros lib fuel) c s mem es z mz)
    (only : ∀ i, uses i c = true → i=j) :
    weight pub lib ret fuel c s es = (es.map (atID j lib ret fuel)).prod := by
  obtain ⟨xs,hx⟩ := spelling run
  have own := hx.linked c (label c) 0 c.slots (selfContains c)
  rw [show label c 0 = 0 by ext; simp [label]] at own
  have h := DiagonalResidueRAM.at_last run
  have agree := trace_bursts h
  have events := trace_events h
  rw [own] at agree events
  rw [weight,trace_value lib ret fuel h,own,← events,List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  rintro ⟨id,e⟩ he
  have hb := agree _ he
  cases id with
  | none =>
    change false = burst e at hb
    simp [atID,value,hb.symm]
  | some i =>
    have id := only i (hx.ids i e he)
    change true = burst e at hb
    simp [atID,value,id,hb.symm]

/-- When all ordinary operations are positive, the product is the product of the
true private returns, including private calls with zero input words. -/
theorem positive_weight (j : Macro) (pub : Arg → Word w) (lib : Fin 8 → TeamSite.Macro Q Γ m g)
    (ret : Returns Q Γ F m 8) (fuel : ℕ) {c s mem es z mz}
    (run : Runs pub (TeamSiteEvents.macros lib fuel) c s mem es z mz)
    (only : ∀ i, uses i c = true → i=j) (clean : ∀ e ∈ es, e.sign = .plus) :
    weight pub lib ret fuel c s es = ((es.filter burst).map (fun e => (returned (lib j) (ret j) fuel e).getD 0)).prod := by
  rw [weight_atID j pub lib ret fuel run only]
  clear run only
  induction es with
  | nil => rfl
  | cons e es ih =>
    have hp := clean e List.mem_cons_self
    have rest := ih (fun v hv => clean v (List.mem_cons_of_mem _ hv))
    cases hb : burst e <;> simp [hb,atID,hp,Sign.value,rest]

end FiniteEvaluator

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.FiniteEvaluatorSigned
section


/-! # Signed private validation inside the combined finite-field library -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM TeamRAM TeamSite TeamPrivateFragment TeamPrivateTape TeamPrivateValue FieldProcessor
open FiniteScalarLibrary

variable {w m g a : ℕ} {Q Γ : Type} {F : Type*} [Field F]

/-- Give an existing signed routine its native signed field scalar at every actual
successful terminal. Its signed zero event corresponds to a rejecting private halt. -/
def signedReturn : FieldSelect.Return Q Γ F m := fun _ _ b => signed b 1

private theorem trackSigned {d : ℕ} (T : Table Q d) (f : ℕ) (q : Q) (ts : Fin d → Track) (bs : List Bool) :
    (trackReturn T (fun _ _ b => signed b (1:F)) f q ts bs).getD 0 =
      ((TeamPrivateCall.evaluate T f q ts bs).map (fun x => ((TeamPrivateCall.sign x.1).value : F))).getD 0 := by
  induction f generalizing q ts bs with
  | zero => rfl
  | succ f ih =>
    cases h : T q (heads ts) with
    | halt ok neg => cases bs <;> cases ok <;> cases neg <;> simp [trackReturn,TeamPrivateCall.evaluate,h,signed,TeamPrivateCall.sign,Sign.value]
    | one => simpa only [trackReturn,TeamPrivateCall.evaluate,h] using ih _ _ _
    | two =>
      cases bs with
      | nil => simp [trackReturn,TeamPrivateCall.evaluate,h]
      | cons b bs => simpa only [trackReturn,TeamPrivateCall.evaluate,h] using ih _ _ _

/-- Every genuine signed private event, including an absorbed zero, has the same
weight when the terminal scalar is interpreted in the finite-field evaluator. -/
theorem signed_return (M : TeamSite.Macro Q Γ m g) (fuel : ℕ) (e : TeamRAM.Event w)
    (h : M.eval fuel e.old e.choices = some e.sign) :
    (returned M (signedReturn (F := F)) fuel e).getD 0 = (e.sign.value : F) := by
  unfold returned
  rw [← trackReturn_eq]
  change (trackReturn (trackTable M.alphabet M.table) (fun _ _ b => signed b (1:F)) fuel M.start (M.initial e.old) e.choices).getD 0 = _
  rw [trackSigned]
  have applied := congrArg (fun x : Option Sign => (x.map (fun z => (z.value:F))).getD 0) h
  simpa only [TeamSite.Macro.eval,Option.map_map,Function.comp_def,Option.map_some,Option.getD_some] using applied

/-- Every original private identifier remains a true signed weight in the combined
library on its fetched finite-field trajectory. -/
theorem combined_signed [Fintype F] (lib : Fin 8 → TeamSite.Macro Q (Option Bool) m AlphabetWidth)
    (fuel : ℕ) (j : Fin 8) (hj : j≠1) (e : TeamRAM.Event w) (h : (combine F lib j).eval fuel e.old e.choices = some e.sign) :
    (returned (combine F lib j) (returns F lib (fun _ => signedReturn) j) fuel e).getD 0 = (e.sign.value:F) := by
  rw [original_return F lib _ j hj]
  rw [original_eval F lib j hj] at h
  exact signed_return (lib j) fuel e h

end FiniteEvaluator

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0346
section


-- SOURCE OAI.Computability.BorderVNP.PackedCableTriples
section
/-! # Exporting the three cable words for the cube chooser

The source and destination cells come from the batched lookup of the actual site
pointers. The last word is the compressed width. Empty and cell-internal cables
produce the canonical zero triple. Thus neither can add nodes to a cell's incidence
list, and surviving edges retain their stable physical edge order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CableTriples

open Crossing CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)


open scoped Classical

variable {s m n C d k w b : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

abbrev Work (σ : Type*) (m n k : ℕ) := σ ⊕ (End m n × Fin k)
def label (e : Fin m) (left : Bool) (j : Fin k) : Expr (Work σ m n k) :=
  .input (.inr (.inl (if left then .inl e else .inr e),j))
def width (e : Fin m) (j : Fin w) : Expr (Work σ m n k) := .input (.inl (F.edgeWidth e j))

def live (e : Fin m) : Expr (Work σ m n k) :=
  ((OAI.Computability.BorderVNP.ParseRecords.eqWord (label e true) (label e false)).not).and ((OAI.Computability.BorderVNP.ParseRecords.eqWord (width F e) (fun _ => .const false)).not)

def pad {a b : ℕ} {ι : Type*} (h : a ≤ b) (xs : Fin a → Expr ι) : Fin b → Expr ι :=
  fun j => extend (.const false) xs (b-a) (Fin.cast (by omega) j)

theorem pad_value {a b : ℕ} {ι : Type*} (h : a ≤ b) (xs : Fin a → Expr ι) (x : ι → Bool) :
    wordValue x (pad h xs) = wordValue x xs := by
  have castValue (v : ℕ) (eq : b = a+v) :
      wordValue x (fun j : Fin b => extend (.const false) xs v (Fin.cast eq j)) = wordValue x xs := by
    subst b
    have eq := extend_map (fun e : Expr ι => e.eval x) (.const false) xs v
    change value ((fun e : Expr ι => e.eval x) ∘ extend (.const false) xs v) = _
    rw [eq]
    exact extend_value _ _
  exact castValue (b-a) (by omega)

theorem pad_size {a b : ℕ} {ι : Type*} (h : a ≤ b) (xs : Fin a → Expr ι)
    (hs : ∀ j, (xs j).size = 1) (j : Fin b) : (pad h xs j).size = 1 := by
  have eq := extend_map (fun e : Expr ι => e.size) (.const false) xs (b-a)
  have one : (fun e : Expr ι => e.size) ∘ xs = fun _ => 1 := funext hs
  rw [one] at eq
  have all (v : ℕ) (j : Fin (a+v)) : extend 1 (fun _ : Fin a => (1 : ℕ)) v j = 1 := by
    induction v with
    | zero => rfl
    | succ v ih => exact Fin.cases rfl ih j
  exact (congrFun eq _).trans (all ..)

def column (hk : k ≤ b) (hw : w ≤ b) (i : Fin m) (c : Fin 3) : Fin b → Expr (Work σ m n k) :=
  if c = 0 then pad hk (label i true) else if c = 1 then pad hk (label i false) else pad hw (width F i)

def masked (hk : k ≤ b) (hw : w ≤ b) (p : (Fin m × Fin 3) × Fin b) : Expr (Work σ m n k) :=
  (live F p.1.1).and (column F hk hw p.1.1 p.1.2 p.2)

/-- The exported rows form a contiguous, row-major array of triples. -/
noncomputable def frame (hk : k ≤ b) (hw : w ≤ b) : Frame σ (Fin (m*3) × Fin b) :=
  ((labels F).withInput.step (masked F hk hw)).select fun ij => (finProdFinEquiv.symm ij.1,ij.2)

/-- Word offset in the flat cable array. -/
def index (i : Fin m) (c : Fin 3) : Fin (m*3) := finProdFinEquiv (i,c)

/-- Cable word offset is three times the stable row plus its column. -/
theorem index_val (i : Fin m) (c : Fin 3) : (index i c).val = i.val*3+c.val := by
  change c.val+3*i.val = _
  omega

/-- Decode the numerical triple from the genuine physical cell lookup and width column. -/
noncomputable def row (x : σ → Bool) (i : Fin m) : Cube.LabelIndex.Cable :=
  let a := data F x
  let l := a.loc (.inl (.inl i))
  let r := a.loc (.inl (.inr i))
  if l = r ∨ a.edge i = 0 then ⟨0,0,0⟩ else ⟨l,r,a.edge i⟩

/-- Interpret each of the three output words in the native ABI. -/
def get (r : Cube.LabelIndex.Cable) (c : Fin 3) := if c=0 then r.src else if c=1 then r.dst else r.width

private theorem zero_value : ∀ a, value (fun _ : Fin a => false) = 0
  | 0 => rfl
  | a+1 => by simp [value,zero_value a]

/-- Every output word has the value specified by the original cable directory. -/
theorem frame_value (hk : k ≤ b) (hw : w ≤ b) (x : σ → Bool) (i : Fin m) (c : Fin 3) :
    value (fun j => (frame F hk hw).eval x (index i c,j)) = get (row F x i) c := by
  let y := (labels F).withInput.eval x
  let a := data F x
  have hl : wordValue y (label i true) = a.loc (.inl (.inl i)) := by
    simp [y,a,wordValue,label,StatementCircuit.Expr.eval,data]
  have hr : wordValue y (label i false) = a.loc (.inl (.inr i)) := by
    simp [y,a,wordValue,label,StatementCircuit.Expr.eval,data]
  have he : wordValue y (width F i) = a.edge i := by
    simp [y,a,wordValue,width,StatementCircuit.Expr.eval,data,Function.comp_def]
  have hz : wordValue y (fun _ : Fin w => .const false) = 0 := zero_value w
  have flag : (live F i).eval y = true ↔ ¬ (a.loc (.inl (.inl i)) = a.loc (.inl (.inr i)) ∨ a.edge i = 0) := by
    simp only [live,StatementCircuit.Expr.eval,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
      OAI.Computability.BorderVNP.ParseRecords.eqWord_eval,hl,hr,he,hz,not_or]
  simp only [frame,Frame.select_eval,index,Equiv.symm_apply_apply,Frame.step_eval,masked,
    StatementCircuit.Expr.eval]
  change value (fun j => (live F i).eval y && (column F hk hw i c j).eval y) = get (row F x i) c
  by_cases h : a.loc (.inl (.inl i)) = a.loc (.inl (.inr i)) ∨ a.edge i = 0
  · have hfalse := Bool.eq_false_iff.mpr (fun ht => flag.mp ht h)
    simp only [hfalse,Bool.false_and,zero_value]
    have rowEq : row F x i = ⟨0,0,0⟩ := ite_eq_left h
    simp [rowEq,get]
  · rw [show (live F i).eval y = true from flag.mpr h]
    have rowEq : row F x i = ⟨a.loc (.inl (.inl i)),a.loc (.inl (.inr i)),a.edge i⟩ := ite_eq_right h
    simp only [Bool.true_and,rowEq]
    change wordValue y (column F hk hw i c) = _
    fin_cases c <;> simp [column,get,pad_value,hl,hr,he]

/-- The export is linear in the number of sparse rows, times the word arithmetic
widths. The only nonlocal step is the shared batched endpoint lookup. -/
theorem frame_size (hk : k ≤ b) (hw : w ≤ b) :
    (frame F hk hw).size ≤ labelBound s m n d k + (m*3)*b*(30*k+30*w+11) := by
  have hs (i : Fin m) : (live F i).size ≤ 30*k+30*w+9 := by
    have a := OAI.Computability.BorderVNP.ParseRecords.eqWord_size (label (σ:=σ) (k:=k) (n:=n) i true) (label i false) (fun _ => le_rfl) (fun _ => le_rfl)
    have b := OAI.Computability.BorderVNP.ParseRecords.eqWord_size (width F i) (fun _ => .const false) (fun _ => le_rfl) (fun _ => le_rfl)
    simp only [live,StatementCircuit.Expr.size]; omega
  have bound (p : (Fin m × Fin 3) × Fin b) : (masked F hk hw p).size ≤ 30*k+30*w+11 := by
    have hcol : (column F hk hw p.1.1 p.1.2 p.2).size = 1 := by
      unfold column
      split <;> first | apply pad_size _ _ (fun _ => rfl) | (split <;> apply pad_size _ _ (fun _ => rfl))
    simp only [masked,StatementCircuit.Expr.size,hcol]
    have := hs p.1.1
    omega
  have hh := Frame.step_size_le (labels F).withInput (masked F hk hw) _ bound
  simp only [Frame.withInput_size,Fintype.card_prod,Fintype.card_fin] at hh
  exact hh.trans (Nat.add_le_add_right (labels_size F) _)

end Packing.CableTriples

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedCablePhysical
section
/-! # Cable triples on the final adaptive network

Each surviving nonlocal cable uses the physical ordinal of its edge in the
public sparse layout. Every other slot is exactly the zero triple, including
same-cell edges and unoccupied ordinals. Cell numbers in these tables are the
public ordinals consumed by the native cube chooser.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CableTriples

open Crossing CellAddressCircuit CellAddressPhysical Cube.LabelIndex Function

open scoped Classical

variable {D s m n C d k w : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ) {x : σ → Bool}

/-- The embedding keeps each surviving cable in the original physical edge order. -/
def wireOrd : N.CrossingEdge cell ↪ Fin m := (Embedding.subtype _).trans edgeID

/-- All three words for an occupied sparse slot on the actual network. -/
theorem row_edge (h : Represents N cell aux siteID edgeID portID F x)
    (code : ∀ c, (F.cells c).val = c.val) (e : N.Edge) :
    row F x (edgeID e) = if cell (N.src e) = cell (N.dst e) ∨ N.width e = 0 then ⟨0,0,0⟩
      else ⟨(cell (N.src e)).val,(cell (N.dst e)).val,N.width e⟩ := by
  have he : (data F x).edge (edgeID e) = N.width e := h.edge e
  simp only [row,srcKey N cell aux siteID edgeID portID F h,dstKey N cell aux siteID edgeID portID F h,
    he,code,Fin.val_inj]

/-- A positive-width crossing row supplies the true endpoints and compressed width. -/
theorem row_crossing (h : Represents N cell aux siteID edgeID portID F x)
    (code : ∀ c, (F.cells c).val = c.val) (e : N.CrossingEdge cell) :
    row F x (wireOrd N cell edgeID e) = if N.width e.val = 0 then ⟨0,0,0⟩
      else ⟨(cell (N.src e.val)).val,(cell (N.dst e.val)).val,N.width e.val⟩ := by
  simpa only [wireOrd,Embedding.trans_apply,Embedding.subtype_apply,e.property,false_or] using
    row_edge N cell aux siteID edgeID portID F h code e.val

/-- Vacant slots have zero width irrespective of the unresolved site pointer. -/
theorem row_hole (h : Represents N cell aux siteID edgeID portID F x)
    (i : Fin m) (hi : i ∉ Set.range edgeID) : row F x i = ⟨0,0,0⟩ := by
  exact ite_eq_left (Or.inr (h.edgeHole i hi))

/-- Every slot outside the crossing-edge embedding has three zero words. -/
theorem row_unused (h : Represents N cell aux siteID edgeID portID F x)
    (code : ∀ c, (F.cells c).val = c.val) (i : Fin m) (hi : i ∉ Set.range (wireOrd N cell edgeID)) :
    row F x i = ⟨0,0,0⟩ := by
  by_cases occupied : i ∈ Set.range edgeID
  · obtain ⟨e,rfl⟩ := occupied
    have same : cell (N.src e) = cell (N.dst e) := by
      by_contra ne
      exact hi ⟨⟨e,ne⟩,rfl⟩
    rw [row_edge N cell aux siteID edgeID portID F h code,ite_eq_left (Or.inl same)]
  · exact row_hole N cell aux siteID edgeID portID F h i occupied

/-- Every sparse cable row names legal cells, including the zero sentinel. -/
theorem row_endpoints (h : Represents N cell aux siteID edgeID portID F x)
    (code : ∀ c, (F.cells c).val = c.val) (pos : 0 < C) (i : Fin m) :
    (row F x i).src < C ∧ (row F x i).dst < C := by
  by_cases occupied : i ∈ Set.range edgeID
  · obtain ⟨e,rfl⟩ := occupied
    rw [row_edge N cell aux siteID edgeID portID F h code]
    split
    · exact ⟨pos,pos⟩
    · exact ⟨(cell _).isLt,(cell _).isLt⟩
  · rw [row_hole N cell aux siteID edgeID portID F h i occupied]
    exact ⟨pos,pos⟩

end Packing.CableTriples

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedCableColumns
section
/-! # Native public cable and delivery columns

Geometry emits three consecutive words per sparse cable. The subsequent
compacting writer installs seven consecutive words per nonempty delivery.
The cable array survives the disjoint delivery stores.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CableTriples

open Cube.LabelIndex CellAddressCircuit ParseBatchSort RoutingISA VPVNP.BurstRAM DiagonalResidueRAM

variable {s m n C d k w b W : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

/-- Decoding the native geometry outputs yields the same triple as the endpoint lookup. -/
theorem cableAt_outputs (hk : k ≤ b) (hw : w ≤ b) (outFit : b ≤ W) (x : σ → Bool)
    (l : Cube.LabelIndex.Layout) (mz : Memory W)
    (outputs : ∀ a : Fin (m*3), mz (l.cables+a.val) = word W (value fun j => (frame F hk hw).eval x (a,j)))
    (i : Fin m) : cableAt l (readings mz) i = row F x i := by
  have col (c : Fin 3) : readings mz (l.cables+i.val*3+c.val) = get (row F x i) c := by
    have raw := outputs (index i c)
    rw [index_val,frame_value] at raw
    have hfit := (value_lt (fun j => (frame F hk hw).eval x (index i c,j))).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) outFit)
    rw [frame_value] at hfit
    change (mz (l.cables+i.val*3+c.val)).val = _
    rw [← Nat.add_assoc] at raw
    exact (congrArg Fin.val raw).trans (word_val _ _ hfit)
  have a := col 0
  have b := col 1
  have c := col 2
  cases r : row F x i with
  | mk v u t =>
    rw [r] at a b c
    change Cube.LabelIndex.Cable.mk _ _ _ = _
    congr 1

/-- The complete geometry output is unchanged at an address outside the compact data writes. -/
theorem published_outside (mz : Memory W) (head base : ℕ) (rows : List Directory.Row)
    (a : ℕ) (different : a ≠ head+9) (outside : a < base ∨ base+7*rows.length ≤ a) :
    Directory.ISA.publish mz head base rows a = mz a := by
  rw [Directory.ISA.publish,Function.update_of_ne different,Directory.ISA.putWords_outside]
  simpa only [Directory.ISA.encodeRows_length] using outside

/-- Cable columns are immutable during publication of the separate delivery directory. -/
theorem cableAt_publish (mz : Memory W) (head : ℕ) (l : Cube.LabelIndex.Layout) (rows : List Directory.Row)
    (header : head+9 < l.cables)
    (separate : l.cables+l.cableCount*3 ≤ l.deliveries ∨ l.deliveries+7*rows.length ≤ l.cables)
    (i : Fin l.cableCount) :
    cableAt l (readings (Directory.ISA.publish mz head l.deliveries rows)) i = cableAt l (readings mz) i := by
  have col (j : Fin 3) : Directory.ISA.publish mz head l.deliveries rows (l.cables+i.val*3+j.val) =
      mz (l.cables+i.val*3+j.val) := by
    have := i.isLt
    have := j.isLt
    exact published_outside mz head l.deliveries rows _ (by omega) (by omega)
  change Cube.LabelIndex.Cable.mk _ _ _ = Cube.LabelIndex.Cable.mk _ _ _
  have hs := congrArg Fin.val (col 0)
  have hd := congrArg Fin.val (col 1)
  have hw := congrArg Fin.val (col 2)
  congr 1

/-- The chooser reads exactly the receiving cell and width of each nonempty delivery. -/
theorem deliveryAt_publish (mz : Memory W) (head : ℕ) (l : Cube.LabelIndex.Layout) (rows : List Directory.Row)
    (before : head+9 < l.deliveries) (i : Fin rows.length) (fits : ∀ a ∈ rows[i.val].words, a < 2^W) :
    deliveryAt l (readings (Directory.ISA.publish mz head l.deliveries rows)) i =
      (rows[i.val].cell,rows[i.val].width) :=
  congrArg (fun r : Directory.Row => (r.cell,r.width)) (Transmission.DataWriter.demandAt_published mz head l.deliveries rows before i fits)

/-- For a nonempty data row, its destination lies in the finite cell table because
a real lane recovers a private description or an original team/site key. -/
theorem delivery_cell_lt (D : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (bound : D.DestinationBounds)
    (legal : ∀ key, (D.keyPlacement pp lp key).1 < C) (i : Fin (D.directory pp lp).length) :
    (D.directory pp lp)[i.val].cell < C := by
  have pos : 0 < (D.directory pp lp)[i.val].width := ((D.mem_directory_iff pp lp _).mp
    (List.getElem_mem i.isLt)).choose_spec.2.2
  let bit : D.PopulatedBit pp lp := ⟨i,⟨0,pos⟩⟩
  let raw := D.rawBit pp lp bit
  have eq := (D.destinationKey_placement pp lp bound raw).1
  have actual := congrArg Directory.Row.cell (D.populatedRow pp lp i)
  exact (actual.trans eq) ▸ legal _

end Packing.CableTriples

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelProducerVolumes
section
/-! # Exact traffic volumes of the sparse cable and delivery producers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CableTriples

open Crossing CellAddressCircuit CellAddressPhysical Cube.LabelIndex
open scoped BigOperators Classical

/-- Even the *raw* width sum of all reserved slots counts only physical cables
between distinct final cells. Holes and absorbed rows have actual width word zero. -/
theorem raw_width_sum {D s m n C d k w : ℕ} {P : Type*} {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
    (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ) {x : σ → Bool}
    (h : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val) :
    (∑ i, (row F x i).width) = ∑ e : N.CrossingEdge cell, N.width e.val := by
  let E := wireOrd N cell edgeID
  symm
  apply Fintype.sum_of_injective E E.injective
  · intro i hi
    rw [row_unused N cell aux siteID edgeID portID F h code i hi]
  · intro e
    rw [row_crossing N cell aux siteID edgeID portID F h code e]
    split <;> simp_all

end Packing.CableTriples

namespace Packing.Directory

open scoped BigOperators

/-- Every nonempty candidate is sourced at an actual team. In the private region
this follows from intersection with the allocated concatenation of processor tails. -/
theorem Layout.populated_team (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (hp : 0 < d.processors) (hf : 0 < d.fields)
    (fits : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2))
    {r : Row} (mem : r ∈ d.directory pp lp) : r.team < d.teams := by
  obtain ⟨i,hi,rfl,positive⟩ := (d.mem_directory_iff pp lp r).mp mem
  by_cases priv : i < 2*d.entries
  · simp only [Layout.row,ite_eq_left priv] at positive ⊢
    let j := i/2
    let tail := d.literal/2
    let start := j*d.description
    let k := i%2
    let p := slice start d.description tail k
    change 0 < p.2 at positive
    have hit := (mem_slice_iff start d.description tail k p.1).mp
      ⟨le_rfl,Nat.lt_add_of_pos_right positive⟩
    change _ ∧ p.1 < start+d.description ∧ _ ≤ p.1 ∧ _ at hit
    have a : j < d.entries := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)
    have h := (Nat.mul_le_mul_right d.description a).trans fits
    have upto : start+d.description ≤ d.teams*d.processors*tail := by
      simpa only [start,tail,Nat.succ_mul] using h
    have mul : (start/tail+k)*tail < (d.teams*d.processors)*tail := hit.2.2.1.trans_lt (hit.2.1.trans_le upto)
    exact (Nat.div_lt_iff_lt_mul hp).mpr (Nat.lt_of_mul_lt_mul_right mul)
  · simp only [Layout.row,ite_eq_right priv,Layout.liveRow]
    let pieces := d.literal/d.block+2
    have pos : 0 < pieces := Nat.zero_lt_succ _
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    apply (Nat.div_lt_iff_lt_mul hf).mpr
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    unfold candidates at hi
    dsimp [pieces]
    omega

theorem list_get_sum {α : Type*} (xs : List α) (f : α → ℕ) :
    (xs.map f).sum = ∑ i, f (xs.get i) := by
  conv_lhs => rw [← List.ofFn_get xs,List.map_ofFn,List.sum_ofFn]
  rfl

/-- All delivered widths, summed across both optional fields and every compact
row, are bounded by the manuscript's total source volume. -/
theorem Layout.populated_width (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (hp : 0 < d.processors) (hf : 0 < d.fields) (hb : 0 < d.block)
    (fits : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2)) :
    ((d.directory pp lp).map Row.width).sum ≤ d.teams*((d.fields+1)*(d.processors*d.literal)) := by
  let rows := d.directory pp lp
  have splitRow (i : Fin rows.length) :
      (∑ t : Fin d.teams, if (rows.get i).team = t.val then (rows.get i).width else 0) = (rows.get i).width := by
    let t : Fin d.teams := ⟨(rows.get i).team,d.populated_team pp lp hp hf fits (List.get_mem ..)⟩
    change (∑ u : Fin d.teams, if t.val = u.val then (rows.get i).width else 0) = _
    simp only [Fin.val_inj,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  have team (t : Fin d.teams) :
      (∑ i : Fin rows.length, if (rows.get i).team = t.val then (rows.get i).width else 0) ≤
        (d.fields+1)*(d.processors*d.literal) := by
    simpa only [list_get_sum] using d.populated_outgoing pp lp t.val hp hf hb
  rw [list_get_sum]
  change (∑ i : Fin rows.length, (rows.get i).width) ≤ _
  calc
    _ = ∑ i : Fin rows.length, ∑ t : Fin d.teams, if (rows.get i).team = t.val then (rows.get i).width else 0 :=
      Finset.sum_congr rfl (fun i _ => (splitRow i).symm)
    _ = _ := Finset.sum_comm
    _ ≤ ∑ _t : Fin d.teams, (d.fields+1)*(d.processors*d.literal) := Finset.sum_le_sum (fun t _ => team t)
    _ = _ := by simp

end Packing.Directory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedCableMeans
section
/-! # Packing labels computed from the produced native arrays

The router's complete traffic array consists of one original edge ordinal per
sparse cable and exactly the positive delivery intervals. Native publication
preserves the geometry words. Hence the chooser on the resulting memory uses
the directed cable and data loads of the actual final network.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CableTriples

open Crossing BorderVNP.Cube Cube.Physical Cube.LabelIndex CellAddressCircuit CellAddressPhysical
open ParseBatchSort RoutingISA VPVNP.BurstRAM DiagonalResidueRAM Function

variable {D s n d k w b W : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (l : LabelIndex.Layout) (cell : N.Site → Fin l.cells) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin l.cableCount) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s l.cableCount n l.cells d k w σ) {x : σ → Bool}

/-- For the real geometry and compact directory outputs, the native sparse arrays
supply legal endpoints and the exact row placement for the physical chooser. -/
theorem published_placement (hk : k ≤ b) (hw : w ≤ b) (wordFit : b ≤ W)
    (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
    (cells : 0 < l.cells) (mz : Memory W) (head : ℕ)
    (geom : ∀ i : Fin (l.cableCount*3), mz (l.cables+i.val) = word W (value fun j => (frame F hk hw).eval x (i,j)))
    (dir : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (bound : dir.DestinationBounds)
    (legal : ∀ key, (dir.keyPlacement pp lp key).1 < l.cells) (count : (dir.directory pp lp).length = l.deliveryCount)
    (header : head+9 < l.cables) (before : head+9 < l.deliveries)
    (separate : l.cables+l.cableCount*3 ≤ l.deliveries ∨ l.deliveries+7*l.deliveryCount ≤ l.cables)
    (fits : ∀ i : Fin (dir.directory pp lp).length, ∀ a ∈ (dir.directory pp lp)[i.val].words, a < 2^W) :
    let rows := dir.directory pp lp
    let mem := readings (Directory.ISA.publish mz head l.deliveries rows)
    let recv (i : Fin rows.length) := (⟨rows[i.val].cell,delivery_cell_lt dir pp lp bound legal i⟩ : Fin l.cells)
    let size (i : Fin rows.length) := rows[i.val].width
    ∃ ep : Endpoints l mem,
      MeanChoice.RowPlacement (networkRows N cell recv size) (fromTables l mem ep) (Equiv.refl _)
        ((wireOrd N cell edgeID).sumMap (finCongr count).toEmbedding) := by
  intro rows mem recv size
  have hc (i : Fin l.cableCount) : cableAt l mem i = row F x i :=
    (cableAt_publish mz head l rows header (by simpa only [rows,count] using separate) i).trans
      (cableAt_outputs F hk hw wordFit x l mz geom i)
  have hd (i : Fin rows.length) : deliveryAt l mem i = (rows[i.val].cell,rows[i.val].width) :=
    deliveryAt_publish mz head l rows before i (fits i)
  have ep : Endpoints l mem := by
    constructor
    · intro i hi
      rw [hc ⟨i,hi⟩]
      exact row_endpoints N cell aux siteID edgeID portID F net code cells _
    · intro i hi
      let j : Fin rows.length := ⟨i,by simpa only [rows,count] using hi⟩
      rw [hd j]
      exact delivery_cell_lt dir pp lp bound legal j
  refine ⟨ep,placement_of_columns N cell recv size l mem ep (Equiv.refl _) (wireOrd N cell edgeID)
    (finCongr count).toEmbedding ?_ ?_ ?_ ?_⟩
  · intro e
    dsimp only
    rw [hc,row_crossing N cell aux siteID edgeID portID F net code]
    split
    · exact Or.inr ⟨rfl,by assumption⟩
    · exact Or.inl ⟨rfl,rfl,rfl⟩
  · intro i
    exact Or.inl ⟨congrArg Prod.fst (hd i),congrArg Prod.snd (hd i)⟩
  · intro i hi
    rw [hc,row_unused N cell aux siteID edgeID portID F net code i hi]
    rfl
  · intro i hi
    exact (hi ((finCongr count).surjective i)).elim

end Packing.CableTriples

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeGroupDirectoryVolume
section
/-! # Incoming width in the published seven-word delivery directory

The group-weight pass reads the width at offset six in each compact row. These
widths account for the private tail and up to two live literal fields.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CableTriples

open Cube.LabelIndex RoutingISA VPVNP.BurstRAM
open scoped BigOperators

/-- Summing the actual width column over the published row count recovers the
total width of the compact list. -/
theorem published_deliveryWidth_eq {W : ℕ} (l : Cube.LabelIndex.Layout) (m : Memory W)
    (rows : List Directory.Row) (head : ℕ) (count : l.deliveryCount = rows.length)
    (before : head + 9 < l.deliveries)
    (fits : ∀ i : Fin rows.length, ∀ a ∈ rows[i.val].words, a < 2 ^ W) :
    let pub := Directory.ISA.publish m head l.deliveries rows
    (∑ j : Fin l.deliveryCount, (deliveryAt l (readings pub) j.val).2) =
      (rows.map Directory.Row.width).sum := by
  intro pub
  rw [count]
  have datum (i : Fin rows.length) : (deliveryAt l (readings pub) i.val).2 = (rows.get i).width :=
    congrArg Prod.snd (deliveryAt_publish m head l rows before i (fits i))
  simp only [datum]
  conv_rhs => rw [← List.ofFn_get rows, List.map_ofFn, List.sum_ofFn]
  rfl

/-- All incoming deliveries in the seven-word directory fit three literal
fields per processor when the live-field count is at most two. -/
theorem published_deliveryWidth_le {W : ℕ} (l : Cube.LabelIndex.Layout) (m : Memory W)
    (src : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (head : ℕ)
    (hp : 0 < src.processors) (hf : 0 < src.fields) (hb : 0 < src.block) (fields : src.fields ≤ 2)
    (tails : src.entries * src.description ≤ src.teams * src.processors * (src.literal / 2))
    (count : l.deliveryCount = (src.directory pp lp).length) (before : head + 9 < l.deliveries)
    (fits : ∀ i : Fin (src.directory pp lp).length,
      ∀ a ∈ (src.directory pp lp)[i.val].words, a < 2 ^ W) :
    let pub := Directory.ISA.publish m head l.deliveries (src.directory pp lp)
    (∑ j : Fin l.deliveryCount, (deliveryAt l (readings pub) j.val).2) ≤
      3 * src.teams * src.processors * src.literal := by
  intro pub
  calc
    _ = _ := published_deliveryWidth_eq l m (src.directory pp lp) head count before fits
    _ ≤ src.teams * ((src.fields + 1) * (src.processors * src.literal)) :=
      src.populated_width pp lp hp hf hb tails
    _ ≤ src.teams * (3 * (src.processors * src.literal)) := by
      gcongr
      omega
    _ = _ := by ring

end Packing.CableTriples

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDirectoryRowFields
section
/-! # Word range of the seven fields of every populated delivery row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

/-- The fitted ends of the source arrays and the occupied receiving intervals
bound every word actually emitted in the compact directory. -/
theorem Layout.populated_words_fit_of_slabs (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (bounds : d.DestinationBounds) (fields : 0 < d.fields)
    (tails : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2))
    {W : ℕ} (teamsFit : d.teams ≤ 2^W) (procFit : d.processors ≤ 2^W)
    (fieldFit : d.fields ≤ 2^W) (literalFit : d.literal < 2^W)
    (cellFit : ∀ key, (d.keyPlacement pp lp key).1 < 2^W)
    (endFit : ∀ key, (d.keyPlacement pp lp key).2 + d.keyWidth key ≤ 2^W)
    (i : Fin (d.directory pp lp).length) :
    ∀ a ∈ (d.directory pp lp)[i.val].words, a < 2^W := by
  let r := (d.directory pp lp)[i.val]
  have mem : r ∈ d.directory pp lp := List.getElem_mem i.isLt
  obtain ⟨j,hj,row,pos⟩ := (d.mem_directory_iff pp lp r).mp mem
  have team := (d.populated_team pp lp bounds.processors fields tails mem).trans_le teamsFit
  have ⟨proc,last⟩ := d.populated_source_bounds pp lp mem bounds.processors
    (e := r.width-1) (by omega)
  have procWord := proc.trans_le procFit
  have field : r.field < d.fields := by
    rw [← row]
    by_cases p : j < 2*d.entries
    · simpa only [Layout.row,p,ite_true,Layout.privateRow] using fields
    · simp only [Layout.row,p,ite_false,Layout.liveRow]
      exact Nat.mod_lt _ fields
  have fieldWord := field.trans_le fieldFit
  let b : d.CandidateBit pp lp := ⟨⟨j,hj⟩,⟨0,by change 0 < (d.row pp lp j).width; rwa [row]⟩⟩
  let x := d.destinationKey pp lp bounds b
  obtain ⟨hc,hs⟩ := d.destinationKey_placement pp lp bounds b
  change (d.row pp lp j).cell = (d.keyPlacement pp lp x.1).1 at hc
  change (d.row pp lp j).slot + 0 = (d.keyPlacement pp lp x.1).2 + x.2.val at hs
  rw [row] at hc hs
  have cellWord := hc ▸ cellFit x.1
  have slotWord := (Nat.add_lt_add_left x.2.isLt (d.keyPlacement pp lp x.1).2).trans_le (endFit x.1)
  change ∀ a ∈ r.words, a < 2^W
  intro a ha
  simp only [Row.words,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with h|h|h|h|h|h|h <;> omega

/-- The polynomial room used by the native candidate loop also bounds the compact
output words. Placement offsets are inspected only at true private and live entries. -/
private theorem polynomial_fit (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (bounds : d.DestinationBounds) (fields : 0 < d.fields)
    (tails : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2))
    {W cells pb lb extent : ℕ} (cellsFit : cells ≤ 2^W)
    (legal : ∀ key, (d.keyPlacement pp lp key).1 < cells)
    (occupied : ∀ k, (d.keyPlacement pp lp k).2 ≤ extent)
    (room : ISA.wordBound (ISA.placementBound d pb lb extent) < 2^W)
    (i : Fin (d.directory pp lp).length) :
    ∀ a ∈ (d.directory pp lp)[i.val].words, a < 2^W := by
  let B := ISA.placementBound d pb lb extent
  have scalar : B < 2^W := by
    apply lt_of_le_of_lt _ room
    change B ≤ 32*(B+1)^4
    nlinarith [Nat.zero_le (B^4), Nat.zero_le (B^3), Nat.zero_le (B^2)]
  have teamsPos : 0 < d.teams := Nat.zero_lt_of_lt
    (d.populated_team pp lp bounds.processors fields tails (List.getElem_mem i.isLt))
  have tp : d.teams ≤ d.teams*d.processors :=
    Nat.le_mul_of_pos_right d.teams bounds.processors
  have pt : d.processors ≤ d.teams*d.processors :=
    Nat.le_mul_of_pos_left d.processors teamsPos
  have both : d.teams*d.processors ≤ d.teams*d.processors*d.fields :=
    Nat.le_mul_of_pos_right _ fields
  have allFields : d.fields ≤ d.teams*d.processors*d.fields :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos teamsPos bounds.processors)
  have pieces : d.teams*d.processors*d.fields ≤ d.candidates :=
    (Nat.le_mul_of_pos_right _ (show 0 < d.literal/d.block+2 from Nat.zero_lt_succ _)).trans (Nat.le_add_left ..)
  have candidates : d.candidates ≤ B := by dsimp [B,ISA.placementBound]; omega
  have literal : d.literal ≤ B := by dsimp [B,ISA.placementBound]; omega
  apply d.populated_words_fit_of_slabs pp lp bounds fields tails
    (tp.trans (both.trans (pieces.trans (candidates.trans scalar.le))))
    (pt.trans (both.trans (pieces.trans (candidates.trans scalar.le))))
    (allFields.trans (pieces.trans (candidates.trans scalar.le))) (literal.trans_lt scalar)
    (fun k => (legal k).trans_le cellsFit) _ i
  intro k
  apply le_trans _ scalar.le
  have offset := occupied k
  cases k <;> dsimp only [Layout.keyWidth] <;> dsimp only [B,ISA.placementBound] <;> omega

/-- The polynomial room used by the native candidate loop also bounds the compact
output words. Placement offsets are inspected only at true private and live entries. -/
theorem Layout.populated_words_fit (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (bounds : d.DestinationBounds) (fields : 0 < d.fields)
    (tails : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2))
    {W cells pb lb extent : ℕ} (cellsFit : cells ≤ 2^W)
    (legal : ∀ key, (d.keyPlacement pp lp key).1 < cells)
    (privateRoom : ∀ j < d.entries, (pp j).2 ≤ extent)
    (liveRoom : ∀ a < d.teams*d.sites, (lp a).2 ≤ extent)
    (room : ISA.wordBound (ISA.placementBound d pb lb extent) < 2^W)
    (i : Fin (d.directory pp lp).length) :
    ∀ a ∈ (d.directory pp lp)[i.val].words, a < 2^W :=
  polynomial_fit d pp lp bounds fields tails cellsFit legal (fun key => by
    cases key with
    | inl j => exact privateRoom j.val j.isLt
    | inr pair =>
      obtain ⟨t,s⟩ := pair
      have lim := Nat.mul_le_mul_right d.sites t.isLt
      rw [Nat.succ_mul] at lim
      have hsite := s.isLt
      exact liveRoom (t.val*d.sites+s.val) (by omega)) room i

/-- In the physical bank image, both the row owner and its occupied offset follow
from the placement certificate and the actual per-cell size of the supplied data. -/
theorem BankPlacement.populated_words_fit {d : Layout} {pp lp : ℕ → ℕ × ℕ}
    {A : Type*} [Fintype A] {cells : ℕ} {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (place : BankPlacement d pp lp A cell id width)
    (bounds : d.DestinationBounds) (fields : 0 < d.fields)
    (tails : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2))
    {W pb lb extent : ℕ} (cellsFit : cells ≤ 2^W)
    (size : ∀ c, DataSlabs.size cell width c ≤ extent)
    (room : ISA.wordBound (ISA.placementBound d pb lb extent) < 2^W)
    (i : Fin (d.directory pp lp).length) :
    ∀ a ∈ (d.directory pp lp)[i.val].words, a < 2^W :=
  polynomial_fit d pp lp bounds fields tails cellsFit
    (fun k => by rw [place.entry k]; exact (cell (place.key k)).isLt)
    (fun k => by
      rw [place.entry k]
      exact (Nat.le_add_right ..).trans ((DataSlabs.base_end_le cell id width (place.key k)).trans (size _)))
    room i

end Packing.Directory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelPublishedVolume
section
/-! # Reading the physical traffic volume after both sparse tables are published -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CableTriples

open Crossing CellAddressCircuit CellAddressPhysical ParseBatchSort RoutingISA VPVNP.BurstRAM
open Cube.LabelIndex DiagonalResidueRAM
open scoped BigOperators Classical

/-- The three-word geometry output and the seven-word compact directory carry at
most the physical intercell wire volume plus the total delivery capacity. -/
theorem published_inputWidth {D s n C d k w b W : ℕ} (l : Cube.LabelIndex.Layout)
    {P : Type} {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin C) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin l.cableCount) (portID : P ↪ Fin n)
    {σ : Type*} [Fintype σ] (F : Fields s l.cableCount n C d k w σ) (x : σ → Bool)
    (physical : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
    (hk : k ≤ b) (hw : w ≤ b) (wide : b ≤ W) (m : Memory W)
    (outputs : ∀ a : Fin (l.cableCount*3), m (l.cables+a.val) =
      word W (value fun j => (frame F hk hw).eval x (a,j)))
    (src : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (head : ℕ)
    (hp : 0 < src.processors) (hf : 0 < src.fields) (hb : 0 < src.block)
    (tails : src.entries*src.description ≤ src.teams*src.processors*(src.literal/2))
    (count : l.deliveryCount = (src.directory pp lp).length) (before : head+9 < l.deliveries)
    (hframe : head+9 < l.cables)
    (separate : l.cables+l.cableCount*3 ≤ l.deliveries ∨ l.deliveries+7*l.deliveryCount ≤ l.cables)
    (fits : ∀ i : Fin (src.directory pp lp).length, ∀ a ∈ (src.directory pp lp)[i.val].words, a < 2^W) :
    let rows := src.directory pp lp
    let pub := Directory.ISA.publish m head l.deliveries rows
    inputWidth l (readings pub) ≤ Diagonal.ExternalSew.intercellWidth N cell +
      src.teams*((src.fields+1)*(src.processors*src.literal)) := by
  intro rows pub
  change l.deliveryCount = rows.length at count
  have cables (i : Fin l.cableCount) : cableAt l (readings pub) i = row F x i :=
    (cableAt_publish m head l rows hframe (by simpa only [← count] using separate) i).trans
      (cableAt_outputs F hk hw wide x l m outputs i)
  have sumc : sumWidth (Cube.LabelIndex.Cable.width ∘ cableAt l (readings pub)) l.cableCount =
      Diagonal.ExternalSew.intercellWidth N cell := by
    rw [sumWidth_eq_fin]
    simp only [Function.comp_apply,cables,raw_width_sum N cell aux siteID edgeID portID F physical code]
    unfold Diagonal.ExternalSew.intercellWidth Shortening.testedWidth
    apply Fintype.sum_of_injective (fun e : N.CrossingEdge cell => e.val) Subtype.val_injective
    · intro e he
      have h : ¬ cell (N.src e) ≠ cell (N.dst e) := fun hc => he ⟨⟨e,hc⟩,rfl⟩
      simp [h]
    · intro e
      simp [e.property]
  have datum (i : Fin rows.length) : (deliveryAt l (readings pub) i).2 = (rows.get i).width :=
    congrArg Prod.snd (deliveryAt_publish m head l rows before i (fits i))
  have sumd : sumWidth (Prod.snd ∘ deliveryAt l (readings pub)) l.deliveryCount = (rows.map Directory.Row.width).sum := by
    rw [count,sumWidth_eq_fin]
    change (∑ i : Fin rows.length, (deliveryAt l (readings pub) i).2) = _
    simp only [datum]
    conv_rhs => rw [← List.ofFn_get rows,List.map_ofFn,List.sum_ofFn]
    rfl
  unfold inputWidth
  rw [sumc,sumd]
  exact Nat.add_le_add_left (src.populated_width pp lp hp hf hb tails) _

end Packing.CableTriples

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentRowsPublishedStream
section
/-! # The public fragment scans consume the genuinely published seven-word rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM Packing Diagonal.ExternalSew.Fragments
open DiagonalResidueRAM (word_val)

/-- Reading all counted seven-word records after publication gives the original
chronological directory, including empty and unused rows. -/
theorem rows_from_published {w : ℕ} (old : Memory w) (head base : ℕ) (D : Directory.Layout)
    (pp lp : ℕ → ℕ × ℕ) (m : ℕ → ℕ) (original : readings old (head+8)=base) (apart : head+9<base)
    (room : (D.directory pp lp).length<2^w)
    (fit : ∀ i : Fin (D.directory pp lp).length, ∀ x ∈ (D.directory pp lp)[i.val].words, x<2^w) :
    let rows := D.directory pp lp
    let published := readings (Directory.ISA.publish old head base rows)
    let f := Layout.fromFrame head m
    m (head+8)=published (head+8) → m (head+9)=published (head+9) →
    (∀ a, base≤a → a<base+7*rows.length → m a=published a) →
    (List.range f.count).map (f.row m)=rows := by
  intro rows published f ptr count keep
  have samePtr := CableTriples.published_outside old head base rows (head+8) (by omega) (.inl (by omega))
  have baseEq : f.deliveries=base := ptr.trans ((congrArg Fin.val samePtr).trans original)
  have lenEq : f.count=rows.length := count.trans
    ((congrArg Fin.val (Directory.ISA.publish_read old head base rows apart).1).trans (word_val _ _ room))
  have demand (i : Fin rows.length) : f.row m i.val=rows[i.val] := by
    have atCol (k : ℕ) (hk : k<7) : m (base+7*i.val+k)=published (base+7*i.val+k) :=
      keep _ (by omega) (by have := i.isLt; omega)
    have first : m (base+7*i.val)=published (base+7*i.val) := atCol 0 (by decide)
    change Transmission.DataWriter.demandAt m (f.deliveries+7*i.val)=_
    rw [baseEq]
    have same : Transmission.DataWriter.demandAt m (base+7*i.val)=
        Transmission.DataWriter.demandAt published (base+7*i.val) := by
      simp only [Transmission.DataWriter.demandAt,first,atCol 1 (by decide),atCol 2 (by decide),
        atCol 3 (by decide),atCol 4 (by decide),atCol 5 (by decide),atCol 6 (by decide)]
    exact same.trans (Nat.mul_comm i.val 7 ▸ Transmission.DataWriter.demandAt_published old head base rows apart i (fit i))
  apply List.ext_getElem
  · simp [lenEq]
  · intro i hi hj
    simpa using demand ⟨i,hj⟩


/-- Later stages may change the cube banks while preserving the two directory frame
fields and the populated seven-word interval. The fragment emitter then reads exactly
the original chronological placement list, including when that list is empty. -/
theorem stream_from_published {w : ℕ} (old : Memory w) (head base : ℕ) (D : Directory.Layout)
    (pp lp : ℕ → ℕ × ℕ) (m : ℕ → ℕ) (original : readings old (head+8)=base) (apart : head+9<base)
    (room : (D.directory pp lp).length<2^w)
    (fit : ∀ i : Fin (D.directory pp lp).length, ∀ x ∈ (D.directory pp lp)[i.val].words, x<2^w) :
    let rows := D.directory pp lp
    let published := readings (Directory.ISA.publish old head base rows)
    let f := Layout.fromFrame head m
    m (head+8)=published (head+8) → m (head+9)=published (head+9) →
    (∀ a, base≤a → a<base+7*rows.length → m a=published a) →
    f.stream m=Diagonal.ExternalSew.Fragments.stream f.host m (fun c => m (f.supplied+c)) rows := by
  intro rows published f ptr count keep
  exact congrArg (Diagonal.ExternalSew.Fragments.stream f.host m (fun c => m (f.supplied+c)))
    (rows_from_published old head base D pp lp m original apart room fit ptr count keep)

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSuppliedOffsets
section
/-! # Actual supplied offsets and sizes for the routing directory

A second batched lookup resolves each endpoint's private-region end from its
current cell label. Subtraction computes a relative supplied-slot address for
every cable end and every grouped external port. The per-cell count is the
difference of the supplied and private end markers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SuppliedOffsets

open Crossing PackedHistogram ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressViews
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

open scoped Classical

variable {s m n C d k w : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

abbrev Joint (s m n C k w : ℕ) := (View s m n C × Fin w) ⊕ (End m n × Fin k)
abbrev Pins (s m n C k w : ℕ) := Joint s m n C k w ⊕ (End m n × Fin w)

noncomputable def joint : Frame σ (Joint s m n C k w) := parallelFrame (CellAddressViews.frame F) (labels F)

def marker (r : Fin 3) (c : Fin C) (j : Fin w) : Expr (Joint s m n C k w) :=
  .input (.inl (.inr (.inr (r,c)),j))

def query (e : End m n) (j : Fin k) : Expr (Joint s m n C k w) := .input (.inr (e,j))

noncomputable def fetch (codes : Fin C ↪ Fin (2^k)) :
    Frame (Joint s m n C k w) (End m n × Fin w) :=
  PackedLookup.lookup (layout (Fin C) (End m n)) codes (marker 1) query

noncomputable def prepared : Frame σ (Pins s m n C k w) :=
  ((fetch F.cells).withInput).subst (joint F)

/-- Output numbers are endpoint-relative slots followed by per-cell supplied sizes. -/
abbrev Result (m n C : ℕ) := End m n ⊕ Fin C

def operand (i : Result m n C) : Fin w ⊕ Fin w → Expr (Pins s m n C k w)
  | .inl j => .input (.inl (.inl (i.elim Sum.inl (fun c => .inr (.inr (2,c))),j)))
  | .inr j => .input (i.elim (fun e => .inr (e,j)) (fun c => .inl (.inl (.inr (.inr (1,c)),j))))

def relative (i : Result m n C × Fin w) : Expr (Pins s m n C k w) :=
  plugExpr (operand i.1) (OAI.Computability.BorderVNP.Packing.Word.formula w Word.Op.sub i.2)

/-- Fixed shared Boolean program for every requested supplied slot and cell size. -/
noncomputable def frame : Frame σ (Result m n C × Fin w) := (prepared F).step relative

private theorem difference (x : σ → Bool) (i : Result m n C) :
    let y := (prepared F).eval x
    let z (a : Fin w ⊕ Fin w) := (operand i a).eval y
    value (fun j => (frame F).eval x (i,j)) = value (z ∘ Sum.inl) - value (z ∘ Sum.inr) := by
  intro y z
  simp only [frame,Frame.step_eval,relative,plugExpr_eval]
  exact OAI.Computability.BorderVNP.Packing.Word.eval_formula w Word.Op.sub z ((Nat.sub_le ..).trans_lt (value_lt _))

/-- The public relative offset uses precisely the private-end marker of the
owner resolved by the physical site-pointer lookup. -/
theorem endpoint_value (x : σ → Bool) (e : End m n) (c : Fin C)
    (owner : (data F x).loc e = (F.cells c).val) :
    value (fun j => (frame F).eval x (.inl e,j)) = suppliedSlot F x c (.inl e) 0 := by
  have addr : wordValue ((joint F).eval x) (query e) = (F.cells c).val := by
    simpa [joint,query,wordValue,StatementCircuit.Expr.eval,data] using owner
  have selected := PackedLookup.lookup_value (layout (Fin C) (End m n)) F.cells
    (marker (s:=s) (w:=w) 1) query ((joint F).eval x) e c addr
  rw [difference]
  simp only [Function.comp_def,operand,Sum.elim_inl,StatementCircuit.Expr.eval,
    prepared,Frame.subst_eval,Frame.withInput_eval_inl,Frame.withInput_eval_inr,
    joint,parallelFrame_eval_inl,suppliedSlot,Nat.add_zero]
  apply congrArg (_ - ·)
  simpa only [fetch,wordValue,marker,StatementCircuit.Expr.eval,joint,parallelFrame_eval_inl] using selected

/-- The size of a cell's supplied bank uses its exact two exported markers. -/
theorem size_value (x : σ → Bool) (c : Fin C) :
    value (fun j => (frame F).eval x (.inr c,j)) =
      value (fun j => (CellAddressViews.frame F).eval x (.inr (.inr (2,c)),j)) -
      value (fun j => (CellAddressViews.frame F).eval x (.inr (.inr (1,c)),j)) := by
  rw [difference]
  simp [operand,StatementCircuit.Expr.eval,Function.comp_def,prepared,joint]

/-- Sparse lookup and fixed-width subtraction are linear in padded row count
times a polynomial in the encoded address and offset widths. -/
theorem frame_size :
    let z := Nat.clog 2 (C+((m+m)+n))
    (frame F).size ≤ (CellAddressViews.frame F).size+(labels F).size+
      2^z*((k+1+w)+((w+z)+1+k)+z^2*(24*((w+z)+1+k)+1)+w*(60*k+16*w+33)+z^2*(24*(w+z)+1))+
      (((m+m)+n)+C)*w*(100*(w+1)) := by
  intro z
  have sub (i : Result m n C × Fin w) : (relative (s:=s) (k:=k) i).size ≤ 100*(w+1) := by
    have tiny (j : Fin w ⊕ Fin w) : (operand (s:=s) (k:=k) i.1 j).size ≤ 1 := by cases j <;> exact le_rfl
    exact (plugExpr_size _ _ (by decide : 1 ≤ 1) tiny).trans (by simpa using OAI.Computability.BorderVNP.Packing.Word.formula_size w Word.Op.sub i.2)
  have q := queries_size (layout (Fin C) (End m n)) (fun u => fixed (F.cells u))
    (marker (s:=s) (w:=w) 1) (query (m:=m) (n:=n)) 1 (by decide)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  have h := Frame.step_size_le (prepared F) relative _ sub
  simp only [Result,End,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,prepared,Frame.subst_size,
    Frame.withInput_size,joint,parallelFrame_size,fetch,PackedLookup.lookup] at h
  simp only [End,Fintype.card_fin,Fintype.card_sum,Nat.mul_one] at q
  change (frame F).size ≤ _ at h
  dsimp only [z]
  omega

end Packing.SuppliedOffsets

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSuppliedOffsetPhysical
section
/-! # The supplied offsets at true crossing ends and grouped ports -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SuppliedOffsets

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical CellAddressViews ParseBatchSort

open scoped Classical

variable {D s m n C d k w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)
variable {x : σ → Bool} (h : Represents N cell aux siteID edgeID portID F x)
variable (fit : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)

include h fit

/-- Source-relative address plus lane is the true supplied wire index in the source's cell. -/
theorem source_lane (e : N.CrossingEdge cell) (i : Fin (N.width e.val)) :
    let c := cell (N.src e.val)
    value (fun j => (frame F).eval x (.inl (.inl (.inl (edgeID e.val))),j))+i.val =
      (suppliedOrdinal N cell c edgeID portID (.inl ⟨e,.inl rfl⟩) i).val := by
  intro c
  rw [endpoint_value F x _ c (srcKey N cell aux siteID edgeID portID F h _)]
  let zero : Fin (N.width e.val) := ⟨0,Nat.zero_lt_of_lt i.isLt⟩
  have eq := source_slot N cell aux siteID edgeID portID F h fit e zero
  change suppliedSlot F x c _ 0 = _ at eq
  rw [eq]
  rfl

/-- Destination-relative address plus lane is the true supplied wire index in its own cell. -/
theorem dest_lane (e : N.CrossingEdge cell) (i : Fin (N.width e.val)) :
    let c := cell (N.dst e.val)
    value (fun j => (frame F).eval x (.inl (.inl (.inr (edgeID e.val))),j))+i.val =
      (suppliedOrdinal N cell c edgeID portID (.inl ⟨e,.inr rfl⟩) i).val := by
  intro c
  rw [endpoint_value F x _ c (dstKey N cell aux siteID edgeID portID F h _)]
  let zero : Fin (N.width e.val) := ⟨0,Nat.zero_lt_of_lt i.isLt⟩
  have eq := dest_slot N cell aux siteID edgeID portID F h fit e zero
  change suppliedSlot F x c _ 0 = _ at eq
  rw [eq]
  rfl

/-- The slot at an external port is its typed bank prefix even when its width is zero. -/
theorem port_base (p : P) :
    let c := cell (N.attach p)
    value (fun j => (frame F).eval x (.inl (.inr (portID p)),j)) =
      CellSlabs.start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) (.inr ⟨p,rfl⟩) := by
  intro c
  rw [endpoint_value F x _ c (portKey N cell aux siteID edgeID portID F h _),suppliedSlot,
    port_value N cell aux siteID edgeID portID F h fit,marker_value N cell aux siteID edgeID portID F h fit]
  simp [portBase,externalBase,c]
  unfold CellSlabs.start
  congr 2; exact Subsingleton.elim _ _

/-- The output consumed by the private-description prefix pass is the real complete
size of the supplied bank in the chosen cell. -/
theorem cell_size (c : Fin C) :
    value (fun j => (frame F).eval x (.inr c,j)) = suppliedSize N cell c := by
  rw [size_value F x c,marker_value N cell aux siteID edgeID portID F h fit,
    marker_value N cell aux siteID edgeID portID F h fit]
  simp

end Packing.SuppliedOffsets

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalFragmentCableOrder
section
/-! # Physical ordering of the two crossing-end passes inside each supplied bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.CellAddresses


open scoped Classical

variable {D C m n : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- Source in pass zero or destination in pass one of an actual crossing wire. -/
def endpointCell (side : Bool) (e : N.CrossingEdge cell) : Fin C :=
  if side then cell (N.dst e.val) else cell (N.src e.val)

/-- The actual supplied-word index in the indicated receiving cell. -/
def endpointWord (c : Fin C) (side : Bool) (e : N.CrossingEdge cell)
    (here : endpointCell N cell side e = c) : Supplied N cell c :=
  .inl ⟨e,by cases side; exact Or.inl here; exact Or.inr here⟩

/-- Physical start of the word in the compact supplied slab of its endpoint's cell. -/
noncomputable def endpointRow [Fintype P] (side : Bool) (e : N.CrossingEdge cell) : ℕ :=
  let c := endpointCell N cell side e
  CellSlabs.start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c)
    (endpointWord N cell c side e rfl)

/-- The ordinal entering the slab prefix scan is exactly the sparse cable ID,
shifted by the whole source rectangle for a destination. -/
theorem endpointWord_id (c : Fin C) (side : Bool) (e : N.CrossingEdge cell)
    (here : endpointCell N cell side e = c) :
    suppliedRow N cell c edgeID portID (endpointWord N cell c side e here) =
      (if side then m else 0) + (edgeID e.val).val := by
  subst c
  cases side
  · let c := cell (N.src e.val)
    let b : Boundary N cell c := ⟨e,Or.inl rfl⟩
    have select : endRow N cell c edgeID b = .inl (edgeID e.val) := by simp [endRow,b,c]
    change (finSumFinEquiv (endRow N cell c edgeID b)).val = 0+(edgeID e.val).val
    rw [select,finSumFinEquiv_apply_left,Fin.val_castAdd,Nat.zero_add]
  · let c := cell (N.dst e.val)
    let b : Boundary N cell c := ⟨e,Or.inr rfl⟩
    have select : endRow N cell c edgeID b = .inr (edgeID e.val) := by simp [endRow,b,c,e.property]
    change (finSumFinEquiv (endRow N cell c edgeID b)).val = m+(edgeID e.val).val
    rw [select,finSumFinEquiv_apply_right,Fin.val_natAdd]

variable [Fintype P]

/-- Any proved common cell can be used to compare these dependent slab starts. -/
theorem endpointRow_at (c : Fin C) (side : Bool) (e : N.CrossingEdge cell)
    (here : endpointCell N cell side e = c) :
    endpointRow N cell edgeID portID side e =
      CellSlabs.start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c)
        (endpointWord N cell c side e here) := by subst c; rfl

/-- Two ordered physical endpoint row numbers give disjoint supplied intervals. -/
theorem endpointRow_le (a b : Bool) (e f : N.CrossingEdge cell)
    (same : endpointCell N cell a e = endpointCell N cell b f)
    (lt : (if a then m else 0)+(edgeID e.val).val < (if b then m else 0)+(edgeID f.val).val) :
    endpointRow N cell edgeID portID a e + N.width e.val ≤ endpointRow N cell edgeID portID b f := by
  let c := endpointCell N cell b f
  let first := endpointWord N cell c a e same
  let last := endpointWord N cell c b f rfl
  have order : suppliedRow N cell c edgeID portID first < suppliedRow N cell c edgeID portID last := by
    rw [endpointWord_id,endpointWord_id]
    exact lt
  rw [endpointRow_at N cell edgeID portID c a e same]
  exact OAI.Computability.BorderVNP.Packing.CellSlabs.end_le_start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) order

/-- All source rows in a cell precede all destination rows in that cell. -/
theorem endpoint_source_before_dest (e f : N.CrossingEdge cell)
    (same : endpointCell N cell false e = endpointCell N cell true f) :
    endpointRow N cell edgeID portID false e + N.width e.val ≤ endpointRow N cell edgeID portID true f := by
  apply endpointRow_le N cell edgeID portID false true e f same
  simpa only [Bool.false_eq_true,ite_false,ite_true,Nat.zero_add] using
    (edgeID e.val).isLt.trans_le (Nat.le_add_right m (edgeID f.val).val)

/-- The entire cable word lies inside the actual supplied bank of its receiving cell. -/
theorem endpointRow_fits (side : Bool) (e : N.CrossingEdge cell) :
    endpointRow N cell edgeID portID side e + N.width e.val ≤ suppliedSize N cell (endpointCell N cell side e) := by
  let c := endpointCell N cell side e
  let u := endpointWord N cell c side e rfl
  have h := CellSlabs.end_le_capacity (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) u
  refine h.trans_eq ?_
  unfold suppliedSize
  apply Finset.sum_congr _ (fun _ _ => rfl)
  exact congrArg (@Fintype.elems _) (Subsingleton.elim _ _)

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewFieldRows
section
/-! # Semantic exterior rows in the Boolean fields of the final pack -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FieldExport

open Crossing Packing.CellAddressCircuit Packing.CellAddressPhysical ParseBatchSort
open scoped Classical

/-- Positive block width, the two-probe property, and capacity of the initial site directory. -/
structure Params.Valid (p : Params) : Prop where
  /-- The site block is nonempty. -/
  block : 0 < p.g
  /-- A site block meets at most two exterior fields. -/
  small : p.g ≤ p.link
  /-- All processor slots fit the initial site blocks. -/
  room : p.processors*(2*p.literal+p.R*p.link) ≤ p.sites*p.g

/-- The physical nonempty exterior wires. -/
abbrev Params.Wires (p : Params) := Cables p.R p.processors p.literal p.link p.g

/-- Stable injection of true physical wires into the entire four-slot rectangle. -/
def Params.ordinal (p : Params) (h : p.Valid) : p.Wires ↪ Fin p.slots :=
  (⟨FourSlot.index p.sites h.block (by omega) h.room,
    FourSlot.index_injective p.sites h.block h.small (by omega) h.room⟩ :
    p.Wires ↪ Fin (p.R+1) × Fin p.sites × (Bool×Bool)).trans (FourSlot.slotOrdinal _ _).toEmbedding

/-- The three exterior fields at the true wire's stable sparse ordinal are
its low and high host names and its complete field interval width. -/
theorem Params.ordinal_fields (p : Params) (h : p.Valid) (name : ℕ → ℕ → ℕ) (c : p.Wires) :
    let i := p.ordinal h c
    p.pointer name i false = name c.1.1.val.1.val c.2.val.1 ∧
      p.pointer name i true = name c.1.1.val.2.val c.2.val.2 ∧ p.width i = cableWidth c := by
  have fit : p.literal+p.R*p.link ≤ 2*p.literal+p.R*p.link := by omega
  have key : p.key (p.ordinal h c) = FourSlot.index p.sites h.block fit h.room c :=
    (FourSlot.slotOrdinal _ _).symm_apply_apply _
  dsimp only
  simp only [Params.pointer,Params.width,Params.record,key,FourSlot.index,
    FourSlot.row_index c h.block h.small fit,Bool.false_eq_true,ite_false,ite_true]
  exact ⟨trivial,trivial,trivial⟩

/-- A reserved ordinal outside the physical wire image has zero width in the
actual Boolean columns, independently of its natural clipped arithmetic. -/
theorem Params.width_unused (p : Params) (h : p.Valid) (j : Fin p.slots)
    (unused : j ∉ Set.range (p.ordinal h)) : p.width j = 0 := by
  have live : (p.record j).live ≠ true := by
    intro isLive
    obtain ⟨c,he⟩ := (FourSlot.row_live_iff h.block h.small (by omega) h.room (p.key j)).mp isLive
    apply unused
    refine ⟨c,?_⟩
    apply (FourSlot.slotOrdinal _ _).symm.injective
    exact ((FourSlot.slotOrdinal _ _).symm_apply_apply _).trans he
  simp [Params.width,live]

/-- Physical embedding of the union of old cables and sewn exterior cables. -/
def mergedEdges {old : ℕ} {E : Type*} (p : Params) (h : p.Valid) (prev : E ↪ Fin old) :
    (E ⊕ p.Wires) ↪ Fin (old+p.slots) :=
  (prev.sumMap (p.ordinal h)).trans finSumFinEquiv.toEmbedding

/-- Every old or new slot not hit by the combined embedding is a hole on its own side. -/
theorem merged_hole {old : ℕ} {E : Type*} (p : Params) (h : p.Valid) (prev : E ↪ Fin old)
    (i : Fin (old+p.slots)) (hi : i ∉ Set.range (mergedEdges p h prev)) :
    match finSumFinEquiv.symm i with
    | .inl j => j ∉ Set.range prev
    | .inr j => j ∉ Set.range (p.ordinal h) := by
  rcases eq : finSumFinEquiv.symm i with j|j
  · rintro ⟨e,rfl⟩
    exact hi ⟨.inl e,finSumFinEquiv.symm_apply_eq.mp eq |>.symm⟩
  · rintro ⟨e,rfl⟩
    exact hi ⟨.inr e,finSumFinEquiv.symm_apply_eq.mp eq |>.symm⟩

end Diagonal.ExternalSew.FieldExport

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewFieldImage
section
/-! # Physical field representation after exterior sewing and free-port grouping -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FieldExport

open Crossing Packing.CellAddressCircuit Packing.CellAddressPhysical ParseBatchSort RoutingISA
open scoped Classical

/-- Site and internal-cable columns of a sparse pack, independent of how its
external slots are grouped or subsequently sewn. -/
structure CoreColumns {D s m n C d k w : ℕ} {P : Type*} {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m)
    {σ : Type*} (F : Fields s m n C d k w σ) (x : σ → Bool) : Prop where
  /-- Original site placement words. -/
  owner : ∀ v, value (x ∘ F.owner (siteID v)) = (F.cells (cell v)).val
  /-- Old source pointers. -/
  src : ∀ e, value (x ∘ F.ptr (.inl (.inl (edgeID e)))) = (F.sites (siteID (N.src e))).val
  /-- Old destination pointers. -/
  dst : ∀ e, value (x ∘ F.ptr (.inl (.inr (edgeID e)))) = (F.sites (siteID (N.dst e))).val
  /-- Cable width register in each occupied row. -/
  edge : ∀ e, value (x ∘ F.edgeWidth (edgeID e)) = N.width e
  /-- Staging width at each site. -/
  stage : ∀ v, value (x ∘ F.auxWidth (siteID v)) = aux v
  /-- No cable lanes in a vacant old row. -/
  edgeHole : ∀ i ∉ Set.range edgeID, value (x ∘ F.edgeWidth i) = 0
  /-- No staging words in an absent site row. -/
  stageHole : ∀ i ∉ Set.range siteID, value (x ∘ F.auxWidth i) = 0

/-- A previously verified placement supplies all the surviving sparse columns. -/
theorem CoreColumns.of_represents {D s m n C d k w : ℕ} {P : Type*} {bits : P → ℕ}
    {N : Network D P bits} {cell : N.Site → Fin C} {aux : N.Site → ℕ} {siteID : N.Site ↪ Fin s}
    {edgeID : N.Edge ↪ Fin m} {portID : P ↪ Fin n} {σ : Type*} {F : Fields s m n C d k w σ}
    {x : σ → Bool} (h : Represents N cell aux siteID edgeID portID F x) :
    CoreColumns N cell aux siteID edgeID F x :=
  ⟨h.owner,h.src,h.dst,h.edge,h.stage,h.edgeHole,h.stageHole⟩

/-- The actual layout underlying `BlockHosts.grouped`, with one free block per
team and site and the union of old and true exterior cables. -/
noncomputable abbrev finalLayout {D : ℕ} (p : Params) {P : Type} {N : Network D P (fun _ => 1)}
    {phys : PublicPort p.R p.processors p.literal p.link ≃ P} (h : BlockHosts N phys p.g) :=
  h.bundle.layout.packExternal (fun _ : FreeBlock p.R p.sites => p.g) h.groupOwner

private theorem input_value {σ : Type*} [Fintype σ] (x : σ → Bool) {b : ℕ} (pins : Fin b → σ) :
    value ((constants σ).eval x ∘ (fun j => .inl (pins j))) = value (x ∘ pins) := by
  rw [constants_eval]; rfl

/-- Exact sparse field representation of the sewn terminal pack. Old branch-dependent
columns are read from the incoming frame. The exterior row names depend only on the
retained original block hosts; the same site and edge ordinal maps can feed the prefix
scan, the cable triples and the cell evaluator. -/
theorem sewn_represents {D s old n C d k w : ℕ} (p : Params) (hp : p.Valid)
    {P : Type} {N : Network D P (fun _ => 1)} {phys : PublicPort p.R p.processors p.literal p.link ≃ P}
    (h : BlockHosts N phys p.g) (cell : N.Site → Fin C) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin old)
    {σ : Type*} [Fintype σ] (F : Fields s old n C d k w σ) (x : σ → Bool)
    (core : CoreColumns N cell aux siteID edgeID F x) (name : ℕ → ℕ → ℕ)
    (host : ∀ (u : Fin (p.R+1)) i, i < p.sites → name u.val i = (F.sites (siteID (h.host (u,i)))).val)
    (word : p.g < 2^w) :
    Packing.CellAddressPhysical.Represents (finalLayout p h) cell aux siteID (mergedEdges p hp edgeID)
      finProdFinEquiv.toEmbedding (fields F p name) ((constants σ).eval x) := by
  have bound (c : p.Wires) (side : Bool) :=
    fieldBlock_lt p.literal (2*p.literal+p.R*p.link) p.link p.g p.sites hp.block
      (show p.literal+p.R*p.link ≤ 2*p.literal+p.R*p.link by omega) hp.room c side
  have keyLow (c : p.Wires) : name c.1.1.val.1.val c.2.val.1 =
      (F.sites (siteID (h.bundle.endpoint c false))).val :=
    host c.1.1.val.1 c.2.val.1 (bound c false)
  have keyHigh (c : p.Wires) : name c.1.1.val.2.val c.2.val.2 =
      (F.sites (siteID (h.bundle.endpoint c true))).val :=
    host c.1.1.val.2 c.2.val.2 (bound c true)
  constructor
  · intro v; exact (input_value x _).trans (core.owner v)
  · rintro (e|c)
    · change value ((constants σ).eval x ∘ (fields F p name).ptr (.inl (.inl (finSumFinEquiv (.inl (edgeID e)))))) = (F.sites (siteID (N.src e))).val
      simp only [fields,Equiv.symm_apply_apply,Sum.elim_inl]
      exact (input_value x _).trans (core.src e)
    · change value ((constants σ).eval x ∘ (fields F p name).ptr (.inl (.inl (finSumFinEquiv (.inr (p.ordinal hp c)))))) = (F.sites (siteID (h.bundle.endpoint c false))).val
      simp only [fields,Equiv.symm_apply_apply,Sum.elim_inr,(p.ordinal_fields hp name c).1,keyLow]
      exact constPins_value x d _ (F.sites _).isLt
  · rintro (e|c)
    · change value ((constants σ).eval x ∘ (fields F p name).ptr (.inl (.inr (finSumFinEquiv (.inl (edgeID e)))))) = (F.sites (siteID (N.dst e))).val
      simp only [fields,Equiv.symm_apply_apply,Sum.elim_inl]
      exact (input_value x _).trans (core.dst e)
    · change value ((constants σ).eval x ∘ (fields F p name).ptr (.inl (.inr (finSumFinEquiv (.inr (p.ordinal hp c)))))) = (F.sites (siteID (h.bundle.endpoint c true))).val
      simp only [fields,Equiv.symm_apply_apply,Sum.elim_inr,(p.ordinal_fields hp name c).2.1,keyHigh]
      exact constPins_value x d _ (F.sites _).isLt
  · intro a
    change value ((constants σ).eval x ∘ (fields F p name).ptr (.inr (finProdFinEquiv a))) =
      (F.sites (siteID (h.groupOwner a))).val
    simp only [fields,Equiv.symm_apply_apply,host a.1 a.2.val a.2.isLt]
    exact constPins_value x d _ (F.sites _).isLt
  · rintro (e|c)
    · change value ((constants σ).eval x ∘ (fields F p name).edgeWidth (finSumFinEquiv (.inl (edgeID e)))) = N.width e
      simp only [fields,Equiv.symm_apply_apply,Sum.elim_inl]
      exact (input_value x _).trans (core.edge e)
    · change value ((constants σ).eval x ∘ (fields F p name).edgeWidth (finSumFinEquiv (.inr (p.ordinal hp c)))) = cableWidth c
      simp only [fields,Equiv.symm_apply_apply,Sum.elim_inr,(p.ordinal_fields hp name c).2.2]
      exact constPins_value x w _ ((pieceWidth_le _ _ hp.block c).trans_lt word)
  · intro v; exact (input_value x _).trans (core.stage v)
  · intro _; exact constPins_value x _ _ word
  · intro i hole
    have inactive := merged_hole p hp edgeID i hole
    rcases key : (finSumFinEquiv.symm i : Fin old ⊕ Fin p.slots) with j|j
    · simp only [key] at inactive
      simp only [fields,key,Sum.elim_inl,input_value]
      exact core.edgeHole j inactive
    · simp only [key] at inactive
      simp only [fields,key,Sum.elim_inr,p.width_unused hp j inactive]
      exact constPins_value x _ _ (Nat.two_pow_pos _)
  · intro i hole; exact (input_value x _).trans (core.stageHole i hole)
  · intro i hole; exact (hole ⟨finProdFinEquiv.symm i,finProdFinEquiv.apply_symm_apply i⟩).elim

end Diagonal.ExternalSew.FieldExport

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewFieldFrame
section
/-! # Composition of the public sewn fields with the retained-history Boolean frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FieldExport

open Crossing Packing.CellAddressCircuit Packing.CellAddressPhysical VPVNP.VerifierNetwork

/-- Exposing fine lanes for the contraction retains every *internal* sparse field.
No fine-lane directory is created or read. -/
theorem CoreColumns.fine {D s old n C d k w : ℕ} {A P : Type} {width : A → ℕ}
    {L : Network D A width} (lane : P ↪ Σ a, Fin (width a)) {cell : L.Site → Fin C} {aux : L.Site → ℕ}
    {siteID : L.Site ↪ Fin s} {edgeID : L.Edge ↪ Fin old} {σ : Type*} {F : Fields s old n C d k w σ}
    {x : σ → Bool} (h : CoreColumns L cell aux siteID edgeID F x) :
    CoreColumns (FineView.layout L lane) cell aux siteID edgeID F x :=
  ⟨h.owner,h.src,h.dst,h.edge,h.stage,h.edgeHole,h.stageHole⟩

/-- Add the sewn-field pins to a true public history frame. The dynamic internal
data is shared, and only two additional constant Boolean gates are needed. -/
noncomputable def withSewnFields {σ γ : Type*} [Fintype σ] [Fintype γ]
    (source : Frame γ σ) : Frame γ (σ ⊕ Bool) := (constants σ).subst source

/-- The composed gate count charges the entire prior public history. -/
theorem withSewnFields_size {σ γ : Type*} [Fintype σ] [Fintype γ] (source : Frame γ σ) :
    (withSewnFields source).size ≤ source.size+2 := by
  rw [withSewnFields,Frame.subst_size]
  exact Nat.add_le_add_left (constants_size _) _

/-- From the original compressed pack's already checked sparse field representation,
the composite public Boolean frame represents the actual physically sewn and
grouped network, with the exact same internal gate sharing and physical slot order. -/
theorem frame_represents {D s old n C d k w : ℕ} (p : Params) (hp : p.Valid)
    {A P : Type} {bits : A → ℕ} (L : Network D A bits) (lane : P ↪ Σ a, Fin (bits a))
    {phys : PublicPort p.R p.processors p.literal p.link ≃ P}
    (h : BlockHosts (FineView.layout L lane) phys p.g) (cell : L.Site → Fin C) (aux : L.Site → ℕ)
    (siteID : L.Site ↪ Fin s) (edgeID : L.Edge ↪ Fin old) (portID : A ↪ Fin n)
    {σ γ : Type*} [Fintype σ] [Fintype γ] (F : Fields s old n C d k w σ) (source : Frame γ σ) (y : γ → Bool)
    (checked : Represents L cell aux siteID edgeID portID F (source.eval y)) (name : ℕ → ℕ → ℕ)
    (host : ∀ (u : Fin (p.R+1)) i, i < p.sites → name u.val i = (F.sites (siteID (h.host (u,i)))).val)
    (word : p.g < 2^w) :
    Represents (finalLayout p h) cell aux siteID (mergedEdges p hp edgeID)
      finProdFinEquiv.toEmbedding (fields F p name) ((withSewnFields source).eval y) := by
  have vals : (withSewnFields source).eval y = (constants σ).eval (source.eval y) :=
    funext fun i => Frame.subst_eval _ _ y i
  rw [vals]
  exact sewn_represents p hp h cell aux siteID edgeID F _ ((CoreColumns.of_represents checked).fine lane)
    name host word

end Diagonal.ExternalSew.FieldExport

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewStoredRow
section
/-! # Stored endpoint rows of the sewn and grouped layout

Each occupied exterior interval has the same global ordinal in the appended
arithmetic directory and in the exported Boolean field table. The decoded
team and block are the low endpoint, and the live row's partner and remote
block are the high endpoint of that very cable.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FieldExport

open Crossing
open scoped Classical

variable (p : Params) (hp : p.Valid) {E : Type*} {old : ℕ} (previous : E ↪ Fin old)

/-- The new cable ID in the physical scan is the same global ordinal used
by the arithmetic four-slot reader after the old reserved rectangle. -/
theorem merged_pieceOrdinal (c : p.Wires) :
    mergedEdges p hp previous (.inr c) =
      FourSlot.pieceOrdinal old p.sites hp.block hp.small
        (show p.literal+p.R*p.link ≤ 2*p.literal+p.R*p.link by omega) hp.room c := rfl

/-- Splitting the global physical ID selects the appended field at the
real cable's local directory ordinal. -/
theorem merged_pieceSlot (c : p.Wires) :
    finSumFinEquiv.symm (mergedEdges p hp previous (.inr c)) = Sum.inr (p.ordinal hp c) :=
  finSumFinEquiv.symm_apply_apply (Sum.inr (p.ordinal hp c) : Fin old ⊕ Fin p.slots)

/-- Arithmetic decoding of the global ID agrees with the physical low team,
its site block, and the two selected probes. -/
theorem merged_pieceDecode (c : p.Wires) :
    let idx := (mergedEdges p hp previous (.inr c)).val-old
    idx/4/p.sites = c.1.1.val.1.val ∧ idx/4%p.sites = c.2.val.1 ∧
      idx%4/2 = (FourSlot.rightProbe c).toNat ∧ idx%4%2 = (FourSlot.nextBlock c).toNat :=
  FourSlot.appendedSlot_decode old _ _ _ _

/-- The Boolean row at the cable's true ID, including the decoded remote
partner block and the physical first offset inside the shared field. -/
theorem Params.record_ordinal (c : p.Wires) :
    p.record (p.ordinal hp c) =
      ⟨true,c.1.2.val,(fieldRank c.1.1 false).val,c.1.1.val.2.val,c.2.val.2,
        (pieceBounds _ _ c).1,cableWidth c⟩ := by
  have key : p.key (p.ordinal hp c) = FourSlot.index p.sites hp.block (by omega) hp.room c :=
    (FourSlot.slotOrdinal _ _).symm_apply_apply _
  unfold Params.record
  rw [key]
  exact FourSlot.row_index c hp.block hp.small (by omega)

/-- Every unoccupied exterior directory row has canonical zero pointers and
width, even if its arithmetic probe computes nonzero candidate fields. -/
theorem Params.empty_fields (name : ℕ → ℕ → ℕ) (j : Fin p.slots)
    (unused : j ∉ Set.range (p.ordinal hp)) :
    (p.record j).live = false ∧ p.pointer name j false = 0 ∧
      p.pointer name j true = 0 ∧ p.width j = 0 := by
  have live : (p.record j).live = false := by
    cases h : (p.record j).live with
    | false => rfl
    | true =>
      obtain ⟨c,hc⟩ := (FourSlot.row_live_iff hp.block hp.small (by omega) hp.room (p.key j)).mp h
      exact False.elim (unused ⟨c,(FourSlot.slotOrdinal _ _).symm.injective
        (((FourSlot.slotOrdinal _ _).symm_apply_apply _).trans hc)⟩)
  simp [live,Params.pointer,Params.width]

variable {D : ℕ} {P : Type} {N : Network D P (fun _ => 1)}
    {phys : PublicPort p.R p.processors p.literal p.link ≃ P} (h : BlockHosts N phys p.g)

/-- The decoded source and destination addresses name the two actual retained
hosts in the grouped network, and the stored width is its physical cable width. -/
theorem endpoint_fields (c : p.Wires) :
    let j := p.ordinal hp c
    let row := p.record j
    ∃ partner : Fin (p.R+1), partner.val = row.partner ∧
      (finalLayout p h).src (.inr c) = h.host ((p.key j).1,(p.key j).2.1.val) ∧
      (finalLayout p h).dst (.inr c) = h.host (partner,row.remote) ∧
      (finalLayout p h).width (.inr c) = p.width j := by
  let j := p.ordinal hp c
  have key : p.key j = FourSlot.index p.sites hp.block (by omega) hp.room c :=
    (FourSlot.slotOrdinal _ _).symm_apply_apply _
  dsimp only
  refine ⟨c.1.1.val.2,?_,?_,?_,?_⟩
  · exact (congrArg FourSlot.Row.partner (p.record_ordinal hp c)).symm
  · rw [show p.key (p.ordinal hp c) = _ from key]
    rfl
  · exact congrArg (fun row : FourSlot.Row => h.host (c.1.1.val.2,row.remote)) (p.record_ordinal hp c).symm
  · exact (p.ordinal_fields hp (fun _ _ => 0) c).2.2.symm

end Diagonal.ExternalSew.FieldExport

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0338
section


-- SOURCE OAI.Computability.BorderVNP.PackedGridPadding
section
/-! # Private zero factors for unused directed cable lanes

Padding is stored in the one-copy private site box. Each unused incident lane gets one
Boolean factor, at both endpoints of the public cable. This realizes the actual
`ChannelPacking.ZeroPad` constraint without exposing any private used-width field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPadding

open Crossing CellSparse
open scoped Classical
variable {D H : ℕ} {P Q : Type} {bits : P → ℕ} [Fintype Q] {N : Network D P bits}
variable {src dst : Q → N.Site} (packing : N.ChannelPacking src dst H) (v : N.Site)

/-- All local public cable bits, prior to dropping the privately used addresses. -/
abbrev LocalLane := {q : Q // src q = v ∨ dst q = v} × Fin H

/-- A padding test is needed precisely for a lane that carries no fine wire bit. -/
def unused (l : LocalLane (H := H) (src := src) (dst := dst) v) : Prop :=
  (l.1.val,l.2) ∉ Set.range packing.address

/-- Store a unary truth-table guard for the bit zero. -/
def zeroFactor (addr : ℕ) : Factor := .truth [addr] [true,false]

/-- The unary truth-table guard accepts exactly a false bit at its actual address. -/
theorem observe_zero (addr : ℕ) (bank : ℕ → Bool) (off copy : ℕ) :
    (zeroFactor addr).observe bank off copy = if bank (off+addr) then none else some (false,none) := by
  cases h : bank (off+addr) <;> simp [zeroFactor,Factor.observe,word,h]

/-- The privately stored padding portion of a single site's box. Only the bit
addresses, not the original fine wire directory, need to be read by the checker. -/
noncomputable def factors (addr : LocalLane (H := H) (src := src) (dst := dst) v → ℕ) : List Factor :=
  ((Finset.univ.filter (unused packing v)).toList).map (fun l => zeroFactor (addr l))

/-- The concrete list of initial padding factors succeeds exactly when all unused bits
on all incident public cable words are zero. -/
theorem factors_pass (addr : LocalLane (H := H) (src := src) (dst := dst) v → ℕ)
    (a : {q : Q // src q = v ∨ dst q = v} → Fin H → Bool)
    (bank : ℕ → Bool) (off copy : ℕ)
    (reads : ∀ l, bank (off+addr l) = a l.1 l.2) :
    ((factors packing v addr).all (fun f => (f.observe bank off copy).isSome)) = true ↔
      ∀ q, packing.ZeroPad q.val (a q) := by
  simp only [List.all_eq_true, factors,List.mem_map,forall_exists_index,and_imp,Finset.mem_toList,
    Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h q i hi
    have hh := h _ (q,i) hi rfl
    rw [observe_zero,reads] at hh
    cases hz : a q i <;> simp_all
  · rintro h _ l hu rfl
    rw [observe_zero,reads,h l.1 l.2 hu]
    rfl

/-- A sparse padding list requires at most one factor per local bit; every copy reuses
this list. A loop's two endpoint occurrences may share the same zero condition. -/
theorem factors_length_le (addr : LocalLane (H := H) (src := src) (dst := dst) v → ℕ) :
    (factors packing v addr).length ≤ Fintype.card {q : Q // src q = v ∨ dst q = v} * H := by
  unfold factors
  rw [List.length_map,Finset.length_toList]
  exact Finset.card_filter_le .. |>.trans_eq (by simp [LocalLane])

/-- The packed grid's local tensor is exactly the result of checking the private
zero factors before reading the original table on its fine subwords. -/
theorem tables_eq {R : Type*} [CommSemiring R] (t : N.Tables R)
    (addr : LocalLane (H := H) (src := src) (dst := dst) v → ℕ)
    (a : {q : Q // src q = v ∨ dst q = v} → Fin H → Bool)
    (x : ∀ p : {p : P // N.attach p = v}, Fin (bits p.val) → Bool)
    (bank : ℕ → Bool) (off copy : ℕ) (reads : ∀ l, bank (off+addr l) = a l.1 l.2) :
    packing.tables t v a x =
      if (factors packing v addr).all (fun f => (f.observe bank off copy).isSome) then
        Diagonal.CellEntries.unpackFactor packing t v a x else 0 := by
  have h := factors_pass packing v addr a bank off copy reads
  by_cases hp : ∀ q, packing.ZeroPad q.val (a q) <;>
    simp [Network.ChannelPacking.tables,Diagonal.CellEntries.unpackFactor,h,hp]

end Packing.GridPadding

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridPaddingBudget
section
/-! # Static charge and sparse packet fields for private neighbor padding -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPadding

open Crossing CellSparse Finset
open scoped Classical
variable {D H : ℕ} {P Q : Type} {bits : P → ℕ} [Fintype Q] {N : Network D P bits}
variable {src dst : Q → N.Site} (packing : N.ChannelPacking src dst H) (v : N.Site)
variable (addr : LocalLane (H := H) (src := src) (dst := dst) v → ℕ)

/-- Padding uses a single one-bit truth table. Its scalar packet and static comparison
matrix both have length six. -/
theorem zeroFactor_size (i : ℕ) : (Packet.factor (zeroFactor i)).length = 6 ∧
    (zeroFactor i).staticMass = 6 := ⟨rfl,rfl⟩

/-- The only nonconstant raw field of a zero factor is its actual relative lane address. -/
theorem zeroFactor_fields {U i : ℕ} (h2 : 2 ≤ U) (hi : i ≤ U) :
    Packet.FactorFields (zeroFactor i) U := by
  simp [Packet.FactorFields,zeroFactor,Factor.FieldBound,Factor.TableBound,hi,h2]
  omega

/-- Every stored padding factor meets the bound when its privately stored lane address
does. This statement concerns the actual appended factor list. -/
theorem factors_fields {U : ℕ} (h2 : 2 ≤ U) (ha : ∀ l, addr l ≤ U) :
    ∀ f ∈ factors packing v addr, Packet.FactorFields f U := by
  rintro f hf
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp hf
  exact zeroFactor_fields h2 (ha l)

/-- Summing the actual scalar word lengths and static matrix masses over the stored
padding tests gives six times their number in either metric. -/
theorem factors_cost :
    ((factors packing v addr).map (fun f => (Packet.factor f).length)).sum =
        6*(factors packing v addr).length ∧
      ((factors packing v addr).map Factor.staticMass).sum = 6*(factors packing v addr).length := by
  unfold factors
  generalize (univ.filter (unused packing v)).toList = ls
  induction ls with
  | nil => simp
  | cons l ls ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,(zeroFactor_size _).1,
      (zeroFactor_size _).2,ih.1,ih.2,Nat.mul_succ]
    omega

/-- An actual Cayley cell sees no more than one outgoing and one incoming bit word
per generator. The private padding list costs at most that many full cable widths. -/
theorem cayley_ends {G J : Type} [Group G] [Fintype G] [Fintype J] (step : J → G) (g : G) :
    Fintype.card {q : G × J // q.1 = g ∨ q.1 * step q.2 = g} ≤ 2 * Fintype.card J := by
  simp only [Fintype.card_subtype,card_eq_sum_ones,sum_filter]
  apply le_trans (b := ∑ q : G × J, ((if q.1 = g then 1 else 0)+(if q.1*step q.2 = g then 1 else 0)))
  · apply sum_le_sum
    intro q _
    by_cases h : q.1 = g <;> by_cases h' : q.1*step q.2 = g <;> simp [h,h']
  rw [sum_add_distrib,Fintype.sum_prod_type_right,Fintype.sum_prod_type_right]
  have ht (j : J) : (∑ x : G, if x*step j = g then 1 else 0) = 1 := by
    calc
      _ = ∑ x : G, if x = g then 1 else 0 :=
        Equiv.sum_comp (Equiv.mulRight (step j)) (fun x => if x = g then 1 else 0)
      _ = _ := by simp
  simp [ht, two_mul]

end Packing.GridPadding

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomGridBank
section
/-! # The private one-copy wiring of the padded bottom box

The private fine-circuit lanes retain their original order inside a fixed
capacity. The canonical public incidence words occupy the next interval.
Stored two-bit tables tie every fine supplied bit to its actual grouped
exterior lane or to its private lane of a public cable. Private zero tables
fix the unused part of the fine storage and all unused public cable lanes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ne np qe qa : ℕ} (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)

/-- The actual one-copy public host with its grouped exterior intervals. -/
noncomputable abbrev grouped : Network D A width := ((N.cellNetwork cell position).uniformGrid src dst H).packExternal width owner

/-- The actual fine supplied bit and its within-word index. -/
abbrev FineInput := Σ u : Supplied N cell v, Fin (suppliedWidth N cell v u)

/-- Read each fine supplied bit at its true channel lane or external slot. -/
noncomputable def publicLane :
    FineInput N cell v → InputLane (grouped (H := H) (src := src) (dst := dst) N cell position width owner) v
  | ⟨.inl e,k⟩ =>
    .inl ⟨⟨pack.channel e.val,e.property.imp ((pack.src_eq e.val).trans) ((pack.dst_eq e.val).trans)⟩,
      (pack.address ⟨e.val,k⟩).2⟩
  | ⟨.inr p,_⟩ => .inr ⟨⟨(lane p.val).1,(aligned p.val).trans p.property⟩,(lane p.val).2⟩

/-- Translate the compact fine supplied order to the actual public grouped order. -/
noncomputable def publicIndex (k : Fin (suppliedSize N cell v)) :
    Fin (incoming (grouped (H := H) (src := src) (dst := dst) N cell position width owner) v) :=
  sourceOrder (grouped (H := H) (src := src) (dst := dst) N cell position width owner) channelID groupID v (publicLane N cell position pack width owner lane aligned v
    ((CellSlabs.ordinal (suppliedRow N cell v edgeID portID) (suppliedWidth N cell v)).symm k))

/-- At a named fine input, the relocation reads the actual packed lane. -/
theorem publicIndex_supplied (u : Supplied N cell v) (k : Fin (suppliedWidth N cell v u)) :
    publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID v
      (suppliedOrdinal N cell v edgeID portID u k) =
    sourceOrder (grouped (H := H) (src := src) (dst := dst) N cell position width owner) channelID groupID v (publicLane N cell position pack width owner lane aligned v ⟨u,k⟩) := by
  simp only [publicIndex,suppliedOrdinal,Equiv.symm_apply_apply]

/-- Private fine-to-public copies are described only once, independently of the
number of copies in this bottom bundle. -/
noncomputable def fineTies (capFine : ℕ) : List Factor :=
  List.ofFn fun k : Fin (suppliedSize N cell v) =>
    compareUse (guessedSize N cell v+k.val)
      (capFine+(publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID v k).val)

/-- The private address list realizes exactly the pullback from the public grouped
words to the compact fine input, at the current physical copy's offset. -/
theorem fineTies_pass (capFine off copy : ℕ) (bank : ℕ → Bool) :
    ((fineTies N cell position pack width owner lane aligned edgeID portID channelID groupID v capFine).all
      (fun f => (f.observe bank off copy).isSome)) = true ↔
      ∀ k : Fin (suppliedSize N cell v), bank (off+(guessedSize N cell v+k.val)) =
        bank (off+(capFine+(publicIndex N cell position pack width owner lane aligned
          edgeID portID channelID groupID v k).val)) := by
  simp only [fineTies,List.all_eq_true,List.forall_mem_ofFn_iff,
    compareUse_observe]
  constructor
  · intro h k
    by_contra! hn
    simpa [hn] using h k
  · intro h k
    simp [h k]

/-- Private one-bit truth factors for the unused fine-storage suffix. -/
def fineZeros (used capFine : ℕ) : List Factor :=
  (List.range (capFine-used)).map (fun k => GridPadding.zeroFactor (used+k))

/-- A padded fine-storage suffix has exactly one allowed bit at every address. -/
theorem fineZeros_pass (used capFine off copy : ℕ) (bank : ℕ → Bool) :
    ((fineZeros used capFine).all (fun f => (f.observe bank off copy).isSome)) = true ↔
      ∀ k < capFine-used, bank (off+(used+k)) = false := by
  simp only [fineZeros,List.all_eq_true,List.forall_mem_map,List.mem_range,
    GridPadding.observe_zero]
  constructor
  · intro h k hk
    cases he : bank (off+(used+k)) <;> simp_all
  · intro h k hk
    simp [h k hk]

/-- Local cable padding reads the same full grid word as the public repeat ties. -/
noncomputable def channelAddress (capFine : ℕ)
    (z : GridPadding.LocalLane (N := N.cellNetwork cell position) (H := H) (src := src) (dst := dst) v) : ℕ :=
  capFine + (sourceOrder (grouped (H := H) (src := src) (dst := dst) N cell position width owner)
    channelID groupID v (.inl ⟨z.1,z.2⟩)).val

/-- The actual additional private rows: fine-to-public ties, storage zeroes and
unused channel bits. None of these checks receives a weighted source index. -/
noncomputable def wiring (capFine : ℕ) : List Factor :=
  fineTies N cell position pack width owner lane aligned edgeID portID channelID groupID v capFine ++
    fineZeros (GridBoxes.stride N cell v) capFine ++
    GridPadding.factors pack v (channelAddress (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v capFine)

/-- Staging addresses assigned to weighted sources are independent of all private
copy and zero rows added to realize the physical padded grid. -/
theorem wiring_tags (capFine : ℕ) :
    (wiring N cell position pack width owner lane aligned edgeID portID channelID groupID v capFine).filterMap
      factorTag = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro f hf
  simp only [wiring,List.mem_append,fineTies,List.mem_ofFn,fineZeros,List.mem_map,GridPadding.factors] at hf
  rcases hf with ((⟨k,rfl⟩ | ⟨k,_,rfl⟩) | ⟨k,_,rfl⟩) <;> rfl

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomBankWitness
section
/-! # Free original wire choices and forced auxiliary bits at the bottom

Each copy's free private assignment consists precisely of its original
within-cell wires. Once the public incidence words and compact use guesses
are supplied, every other bit of the work slab is determined. The explicit
bijection permits summing the private guesses in the physical order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open scoped Classical

/-- Public and private lengths of one bottom copy. -/
structure Slab where
  /-- Actual private fine wire bits. -/
  guessed : ℕ
  /-- Actual fine external bits (crossing edges and live argument bits). -/
  supplied : ℕ
  /-- Public capacity for both of these regions. -/
  capFine : ℕ
  /-- Full public cable and grouped-port incidence bits per copy. -/
  incoming : ℕ
  /-- Number of private weighted sources. -/
  used : ℕ
  /-- Fixed number of report staging lanes per copy. -/
  capReport : ℕ
  /-- The actual private topology fits the common fine-bit reservation. -/
  fineFits : guessed+supplied ≤ capFine
  /-- The immutable sidecar fits the common report reservation. -/
  reportFits : used ≤ capReport

/-- One-copy storage used before the report staging interval. -/
def Slab.orig (s : Slab) := s.capFine+s.incoming

/-- The physical stride for every copy of the original site's immutable private box. -/
def Slab.stride (s : Slab) := bottomStride s.orig s.capReport

/-- Old fine guesses, old supplied values, zero padding, public incidence, and
reported unary uses in the actual order of the padded private work slab. -/
def Slab.complete (s : Slab) (guess : Fin s.guessed → Bool) (supplied : Fin s.supplied → Bool)
    (input : Fin s.incoming → Bool) (use : Fin s.used → Bool) (k : Fin s.stride) : Bool :=
  if h : k.val < s.guessed then guess ⟨k,h⟩
  else if h : k.val < s.guessed+s.supplied then supplied ⟨k.val-s.guessed,by omega⟩
  else if h : k.val < s.capFine then false
  else if h : k.val < s.capFine+s.incoming then input ⟨k.val-s.capFine,by omega⟩
  else if h : k.val < s.capFine+s.incoming+s.used then use ⟨k.val-(s.capFine+s.incoming),by omega⟩
  else false

/-- Read an independent fine wire choice directly from its physical copy. -/
def Slab.extractGuess (s : Slab) (bank : Fin s.stride → Bool) (j : Fin s.guessed) : Bool :=
  bank ⟨j.val,by have := s.fineFits; have := j.isLt; simp only [stride,orig,bottomStride]; omega⟩

/-- The forced region begins exactly after the original fine wire guesses. -/
def Slab.Forced (s : Slab) (supplied : Fin s.supplied → Bool) (input : Fin s.incoming → Bool)
    (use : Fin s.used → Bool) (bank : Fin s.stride → Bool) : Prop :=
  ∀ k : Fin s.stride, s.guessed ≤ k.val →
    bank k = s.complete (fun _ => false) supplied input use k

/-- The added forced lanes cannot change any of the free original fine bits. -/
@[simp] theorem Slab.extract_complete (s : Slab) (g : Fin s.guessed → Bool) (u i r) :
    s.extractGuess (s.complete g u i r) = g := by
  funext k
  simp only [extractGuess,complete,k.isLt,dite_true]

/-- The genuine auxiliary assignments form one copy of the original fine guess space. -/
def Slab.guessEquiv (s : Slab) (u : Fin s.supplied → Bool) (i : Fin s.incoming → Bool)
    (r : Fin s.used → Bool) : (Fin s.guessed → Bool) ≃ {b : Fin s.stride → Bool // s.Forced u i r b} where
  toFun g := ⟨s.complete g u i r,fun k hk => by simp [complete,Nat.not_lt.mpr hk]⟩
  invFun b := s.extractGuess b.val
  left_inv g := s.extract_complete g u i r
  right_inv b := by
    apply Subtype.ext
    funext k
    by_cases h : k.val < s.guessed
    · simp only [complete,h,dite_true,extractGuess]
    · rw [b.property k (Nat.le_of_not_lt h)]
      simp [complete,h]

/-- The inputs appearing in the physical equalities, separately from all padding. -/
def Slab.Lanes (s : Slab) (u : Fin s.supplied → Bool) (i : Fin s.incoming → Bool)
    (r : Fin s.used → Bool) (bank : Fin s.stride → Bool) : Prop :=
  (∀ (k : Fin s.stride) (j : Fin s.supplied), k.val = s.guessed+j.val → bank k = u j) ∧
  (∀ k : Fin s.stride, s.guessed+s.supplied ≤ k.val → k.val < s.capFine → bank k = false) ∧
  (∀ (k : Fin s.stride) (j : Fin s.incoming), k.val = s.capFine+j.val → bank k = i j) ∧
  (∀ (k : Fin s.stride) (j : Fin s.used), k.val = s.orig+j.val → bank k = r j) ∧
  ∀ k : Fin s.stride, s.orig+s.used ≤ k.val → bank k = false

/-- Satisfaction of the actual five address ranges is equivalent to having the
unique extension of one's own free fine-wire guess. -/
theorem Slab.forced_iff_lanes (s : Slab) (u i r) (bank : Fin s.stride → Bool) :
    s.Forced u i r bank ↔ s.Lanes u i r bank := by
  have hfit := s.fineFits
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro k j hk
      have hj := j.isLt
      have hn : ¬ k.val < s.guessed := by omega
      have hy : k.val < s.guessed+s.supplied := by omega
      simp only [h k (by omega),complete,hn,dite_false,hy,dite_true]
      congr 1
      exact Fin.ext (by dsimp only; omega)
    · intro k hl hr
      simp [h k (by omega),complete,Nat.not_lt.mpr (by omega : s.guessed ≤ k.val),Nat.not_lt.mpr hl,hr]
    · intro k j hk
      have hj := j.isLt
      simp only [h k (by omega),complete,Nat.not_lt.mpr (by omega : s.guessed ≤ k.val),
        Nat.not_lt.mpr (by omega : s.guessed+s.supplied ≤ k.val),Nat.not_lt.mpr (by omega : s.capFine ≤ k.val),
        dite_false,dite_eq_left (by omega : k.val < s.capFine+s.incoming)]
      congr 1
      exact Fin.ext (by dsimp only; omega)
    · intro k j hk
      dsimp only [orig] at hk
      have hj := j.isLt
      simp only [h k (by omega),complete,Nat.not_lt.mpr (by omega : s.guessed ≤ k.val),
        Nat.not_lt.mpr (by omega : s.guessed+s.supplied ≤ k.val),Nat.not_lt.mpr (by omega : s.capFine ≤ k.val),
        Nat.not_lt.mpr (by omega : s.capFine+s.incoming ≤ k.val),dite_false,
        dite_eq_left (by omega : k.val < s.capFine+s.incoming+s.used)]
      congr 1
      exact Fin.ext (by dsimp only; omega)
    · intro k hk
      dsimp only [orig] at hk
      simp [h k (by omega),complete,Nat.not_lt.mpr (by omega : s.guessed ≤ k.val),
        Nat.not_lt.mpr (by omega : s.guessed+s.supplied ≤ k.val),Nat.not_lt.mpr (by omega : s.capFine ≤ k.val),
        Nat.not_lt.mpr (by omega : s.capFine+s.incoming ≤ k.val),Nat.not_lt.mpr hk]
  · rintro ⟨hu,hz,hi,hr,ht⟩ k hk
    unfold complete
    split
    · omega
    split
    · exact hu _ _ (by dsimp only; omega)
    split
    · exact hz _ (by omega) (by assumption)
    split
    · exact hi _ _ (by dsimp only; omega)
    split
    · exact hr _ _ (by dsimp only [orig]; omega)
    · exact ht _ (by dsimp only [orig]; omega)

/-- One free fine guess per copy is equivalent to the physical work slab conditioned
on the exact supplied and reported values. -/
noncomputable def Slab.bundleGuessEquiv (s : Slab) (b : ℕ)
    (u : Fin b → Fin s.supplied → Bool) (i : Fin b → Fin s.incoming → Bool) (r : Fin b → Fin s.used → Bool) :
    (Fin b → Fin s.guessed → Bool) ≃
      {bank : Fin (b*s.stride) → Bool // ∀ c : Fin b, s.Lanes (u c) (i c) (r c)
        (fun j => bank (finProdFinEquiv (c,j)))} where
  toFun g := ⟨fun k => s.complete (g (finProdFinEquiv.symm k).1) (u (finProdFinEquiv.symm k).1)
    (i (finProdFinEquiv.symm k).1) (r (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2,by
    intro c
    simp only [Equiv.symm_apply_apply]
    exact (s.forced_iff_lanes ..).mp ((s.guessEquiv (u c) (i c) (r c)) (g c)).property⟩
  invFun bank c := s.extractGuess (fun j => bank.val (finProdFinEquiv (c,j)))
  left_inv g := by
    funext c
    simp only [Equiv.symm_apply_apply,extract_complete]
  right_inv bank := by
    apply Subtype.ext
    funext k
    obtain ⟨⟨c,j⟩,rfl⟩ := finProdFinEquiv.surjective k
    simp only [Equiv.symm_apply_apply]
    let row : {z // s.Forced (u c) (i c) (r c) z} :=
      ⟨fun t => bank.val (finProdFinEquiv (c,t)), (s.forced_iff_lanes ..).mpr (bank.property c)⟩
    exact congrFun (congrArg Subtype.val ((s.guessEquiv (u c) (i c) (r c)).apply_symm_apply row)) j

end Packing.BottomReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomBankLanes
section
/-! # Physical reading criteria for the forced part of a padded private slab -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

/-- The actual equalities on a copy's five address intervals. All the bit
addresses are relative to the start of that copy. -/
def Slab.Checks (s : Slab) (read : ℕ → Bool) (u : Fin s.supplied → Bool)
    (x : Fin s.incoming → Bool) (use : Fin s.used → Bool) : Prop :=
  (∀ k : Fin s.supplied, read (s.guessed+k.val) = u k) ∧
  (∀ k < s.capFine-(s.guessed+s.supplied), read (s.guessed+s.supplied+k) = false) ∧
  (∀ k : Fin s.incoming, read (s.capFine+k.val) = x k) ∧
  (∀ k : Fin s.used, read (s.orig+k.val) = use k) ∧
  ∀ k < s.capReport-s.used, read (s.orig+s.used+k) = false

/-- Physical prefix, input and padding checks are equivalent to the typed lane
condition of the complete work-bank bijection, including empty ranges. -/
theorem Slab.checks_iff (s : Slab) (read : ℕ → Bool) (u x use) :
    s.Checks read u x use ↔ s.Lanes u x use (fun k => read k.val) := by
  have hf := s.fineFits
  have hr := s.reportFits
  have he : s.stride = s.orig+s.capReport := rfl
  have ho : s.orig = s.capFine+s.incoming := rfl
  constructor
  · rintro ⟨hu,hz,hx,hm,hp⟩
    refine ⟨fun k j hk => (congrArg read hk).trans (hu j),?_,fun k j hk => (congrArg read hk).trans (hx j),fun k j hk => (congrArg read hk).trans (hm j),?_⟩
    · intro k h1 h2
      have hz' := hz (k.val-(s.guessed+s.supplied)) (by omega)
      simpa only [Nat.add_sub_of_le h1] using hz'
    · intro k h1
      have hk := k.isLt
      have hp' := hp (k.val-(s.orig+s.used)) (by omega)
      simpa only [Nat.add_sub_of_le h1] using hp'
  · rintro ⟨hu,hz,hx,hm,hp⟩
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro j
      exact hu ⟨s.guessed+j.val,by have := j.isLt; omega⟩ j rfl
    · intro k hk
      exact hz ⟨s.guessed+s.supplied+k,by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
    · intro j
      exact hx ⟨s.capFine+j.val,by have := j.isLt; omega⟩ j rfl
    · intro j
      exact hm ⟨s.orig+j.val,by have := j.isLt; omega⟩ j rfl
    · intro k hk
      exact hp ⟨s.orig+s.used+k,by omega⟩ (by dsimp only; omega)

/-- The genuine initial wire guesses biject with work assignments passing all
physical address constraints. Each represented copy still has independent wires. -/
noncomputable def Slab.checkedGuessEquiv (s : Slab) (b : ℕ) (u : Fin b → Fin s.supplied → Bool)
    (x : Fin b → Fin s.incoming → Bool) (use : Fin b → Fin s.used → Bool) :
    (Fin b → Fin s.guessed → Bool) ≃
      {bank : Fin (b*s.stride) → Bool // ∀ c : Fin b, s.Checks
        (fun j => if h : j < s.stride then bank (finProdFinEquiv (c,⟨j,h⟩)) else false) (u c) (x c) (use c)} :=
  (s.bundleGuessEquiv b u x use).trans (Equiv.subtypeEquivRight (fun bank => by
    apply forall_congr'
    intro c
    rw [s.checks_iff]
    simp only [Fin.is_lt,dite_true,Fin.eta]))

end Packing.BottomReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridFineCapacity
section
/-! # Public per-copy capacity for the initial site's private bank

Each guessed internal or supplied crossing wire has at least one real endpoint at
the cell. A supplied external bit has its own attached vertex. Their combined compact
length is at most three times the number of retained trivalent vertices. Public block
capacities and the fixed route congestion bound therefore suffice for every copy.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPlacement

open Crossing CellAddresses Finset
open scoped Classical

variable {D : ℕ} {P : Type} [Fintype P] (N : Network D P (fun _ => 1))
variable {C : Type} (cell : N.Site → C) (c : C)

private abbrev Endpoint := P ⊕ N.Edge × Bool

private def endpoint : Endpoint N → N.Site :=
  Sum.elim N.attach (fun eb => if eb.2 then N.dst eb.1 else N.src eb.1)

private noncomputable def endpointAt :
    N.InsideEdge cell c ⊕ Supplied N cell c → {e : Endpoint N // cell (endpoint N e) = c}
  | .inl e => ⟨.inr (e.val,false),e.property.1⟩
  | .inr (.inl e) =>
    if hs : cell (N.src e.val.val) = c then ⟨.inr (e.val.val,false),hs⟩
    else ⟨.inr (e.val.val,true),e.property.resolve_left hs⟩
  | .inr (.inr p) => ⟨.inl p.val,p.property⟩

omit [Fintype P] in
private theorem endpointAt_inj : Function.Injective (endpointAt N cell c) := by
  let key : Endpoint N → P ⊕ N.Edge := Sum.elim Sum.inl (fun e => Sum.inr e.1)
  have hk (z : N.InsideEdge cell c ⊕ Supplied N cell c) :
      key (endpointAt N cell c z).val = (match z with
        | .inl e => .inr e.val
        | .inr (.inl e) => .inr e.val.val
        | .inr (.inr p) => .inl p.val) := by
    rcases z with z | (z | z)
    · rfl
    · by_cases hs : cell (N.src z.val.val) = c <;> simp [endpointAt,hs,key]
    · rfl
  rintro (a | (a | a)) (b | (b | b)) h <;> have he := congrArg (key ∘ Subtype.val) h <;>
    simp only [Function.comp_apply,hk,Sum.inr.injEq,Sum.inl.injEq,reduceCtorEq] at he ⊢
  · exact Subtype.ext he
  · exact False.elim (b.val.property (he ▸ a.property.1.trans a.property.2.symm))
  · exact False.elim (a.val.property (he.symm ▸ b.property.1.trans b.property.2.symm))
  · exact Subtype.ext (Subtype.ext he)
  · exact Subtype.ext he

/-- The fine cell bank stores each guessed and supplied bit at most once per actual
incident endpoint. Thus every trivalent routed cell fits into three words per fine site. -/
theorem stride_le_sites (tri : N.Trivalent) :
    GridBoxes.stride N cell c ≤ 3 * Fintype.card {v : N.Site // cell v = c} := by
  let S := univ.filter fun v => cell v = c
  have hu (p : Supplied N cell c) : suppliedWidth N cell c p = 1 := by
    rcases p with e | p
    · exact tri.1 _
    · rfl
  have hsize : GridBoxes.stride N cell c = Fintype.card (N.InsideEdge cell c ⊕ Supplied N cell c) := by
    simp only [GridBoxes.stride,guessedSize,suppliedSize,tri.1,hu,sum_const,card_univ,nsmul_eq_mul,
      mul_one,Fintype.card_sum,Nat.cast_id]
  rw [hsize]
  apply (Fintype.card_le_of_injective _ (endpointAt_inj N cell c)).trans
  have hf := sum_card_fiberwise_eq_card_filter (univ : Finset (Endpoint N)) S (endpoint N)
  simp only [S,mem_filter,mem_univ,true_and] at hf
  rw [Fintype.card_subtype,← hf]
  have hdeg (v : N.Site) : (univ.filter fun e => endpoint N e = v).card ≤ 3 := tri.2 v
  calc
    _ ≤ ∑ _v ∈ S, 3 := sum_le_sum fun v _ => hdeg v
    _ = _ := by simp [S,Fintype.card_subtype,Nat.mul_comm]

variable {G J : Type} [Group G] [Fintype G] {step : J → G} {invStep : ∀ j, ∃ i, step i = (step j)⁻¹}
    {n : ℕ} (input : P ≃ Fin n) (inject : Function.Injective N.attach)
    (order : Fin (Fintype.card G) ≃ G) (slots : ℕ) (fit : n ≤ slots) {s h : ℕ}
    (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (r : Routed N (N.slotPlace input inject order slots fit) step invStep
      (endpointBudget slots s (Fintype.card G)) h)

/-- Uniform public upper bound on the number of actual retained vertices, also an
upper bound on the number of named unary positions in this one-copy cell. -/
def siteCapacity (V slots s h : ℕ) := blockWidth slots V + blockWidth s V +
  (8*(endpointBudget slots s V)*(h+1) + Nat.clog 2 V)

omit [Fintype P] in
/-- Ordered initial placement and all private route choices meet the same integral cap. -/
theorem routed_capacity (hv : Fintype.card N.Site ≤ s) (g : G) :
    Fintype.card {v : (N.subdivide (wireRoutes position r)).Site // GridPlacement.cell position r v = g} ≤
      siteCapacity (Fintype.card G) slots s h := by
  rw [routed_site_count]
  apply Nat.add_le_add (occupancy_slots N input inject order slots fit hv g) (r.visits g)

/-- The complete live per-copy bank fits in this public capacity before private staging
or reported-use suffixes are attached. -/
theorem routed_stride (tri : N.Trivalent) (hv : Fintype.card N.Site ≤ s) (g : G) :
    GridBoxes.stride (N.subdivide (wireRoutes position r)) (GridPlacement.cell position r) g ≤
      3*siteCapacity (Fintype.card G) slots s h :=
  (stride_le_sites _ _ g (N.trivalent_subdivide tri _)).trans (Nat.mul_le_mul_left 3
    (routed_capacity N input inject order slots fit position r hv g))

end Packing.GridPlacement

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalGridHosts
section
/-! # Bottom attachment hosts in the actual prewired processor grid

The public input is the processor-major prefix of the full slot envelope.
Its quotient by the grid block width selects the actual deck tile, and
its remainder selects the lane. Bottom copies share that tile but retain
separate lane slices. Different outer groups have separate copies of the tile.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.GridHosts

open Cover Crossing Packing Packing.DeckGrid TeamContraction ParseBatch.Prewire

/-- Total lookup of an ordinal in the actual tile order. Out-of-range addresses
select the first tile, including for a block with no occupied input slots. -/
def baseHost {S : Type} [Fintype S] [Nonempty S] (order : Fin (Fintype.card S) ≃ S)
    (i : ℕ) : S :=
  if h : i < Fintype.card S then order ⟨i,h⟩ else order ⟨0,Fintype.card_pos⟩

/-- An actual tile number is read directly from the given physical ordering. -/
theorem baseHost_val {S : Type} [Fintype S] [Nonempty S]
    (order : Fin (Fintype.card S) ≃ S) (i : Fin (Fintype.card S)) :
    baseHost order i.val = order i := by simp [baseHost]

variable {R r t pins link inner n : ℕ} {Edge : Type}
    (G : Wiring R r t pins link inner n Edge)

/-- The live processor rows fit inside the full paper slot envelope. -/
theorem publicRoom : r * publicWidth G ≤ r*n :=
  Nat.mul_le_mul_left r ((Nat.le_add_right (publicWidth G) inner).trans G.fits)

/-- The processor ordinals fit into the actual rounded number of tile words. -/
theorem gridRoom {V : ℕ} (hV : 0 < V) :
    r * publicWidth G ≤ V * blockWidth (r*n) V :=
  (publicRoom G).trans ((ceilDiv_le_iff_le_mul hV).mp le_rfl)

/-- The exact live-slot embedding of one processor array into the actual grid
words, including all the unused lanes at the end of the full slot envelope. -/
def wiredLane (V : ℕ) (hV : 0 < V) :
    (Fin r × Fin (publicWidth G)) ↪ (Σ _ : Fin V, Fin (blockWidth (r*n) V)) :=
  ((finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb (publicRoom G))).trans
    (leafSlot hV (r*n))).trans (Equiv.sigmaEquivProd _ _).symm.toEmbedding

/-- The selected tile and lane are the Euclidean quotient and remainder of
the processor's ordinal, using the full envelope width. -/
theorem wiredLane_coordinates {V : ℕ} (hV : 0 < V) (p : Fin r × Fin (publicWidth G)) :
    let a := wiredLane G V hV p
    a.1.val = (finProdFinEquiv p).val / blockWidth (r*n) V ∧
      a.2.val = (finProdFinEquiv p).val % blockWidth (r*n) V := ⟨rfl,rfl⟩

variable {D : ℕ} (q depth : ℕ)
    (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- The installed input port of the actual wired deck grid is at the tile
containing its live ordinal. -/
theorem wired_attach (p : Fin r × Fin (publicWidth G)) :
    (wiredGrid G q depth order position).attach p =
      baseHost order ((finProdFinEquiv p).val / blockWidth (r*n) (Fintype.card (Fin q → Deck (depth+2)))) :=
  (baseHost_val order (wiredLane G _ Fintype.card_pos p).1).symm

/-- The actual owner used when packing the input into one word per deck tile. -/
theorem wired_aligned (p : Fin r × Fin (publicWidth G)) :
    order (wiredLane G _ Fintype.card_pos p).1 = (wiredGrid G q depth order position).attach p := rfl

/-- Every bottom copy uses the same original tile for a processor ordinal. -/
theorem repeat_attach (copies : ℕ) (i : Fin copies) (p : Fin r × Fin (publicWidth G)) :
    ((wiredGrid G q depth order position).repeatGrid copies).attach (i,p) =
      baseHost order ((finProdFinEquiv p).val / blockWidth (r*n) (Fintype.card (Fin q → Deck (depth+2)))) :=
  wired_attach G q depth order position p

/-- Packing repeated inputs puts each real bit in the corresponding copy slice of its
original tile, exactly as in the forward external packing operation. -/
theorem repeat_lane (copies : ℕ) (i : Fin copies) (p : Fin r × Fin (publicWidth G)) :
    let V := Fintype.card (Fin q → Deck (depth+2))
    let g := blockWidth (r*n) V
    let a := Network.repeatLane (fun _ : Fin V => g) (wiredLane G V Fintype.card_pos) copies (i,p)
    order a.1 = ((wiredGrid G q depth order position).repeatGrid copies).attach (i,p) ∧
      a.2.val = i.val*g + (finProdFinEquiv p).val%g := by
  refine ⟨rfl,?_⟩
  let V := Fintype.card (Fin q → Deck (depth+2))
  change (finProdFinEquiv p).val % blockWidth (r*n) V + blockWidth (r*n) V * i.val =
    i.val * blockWidth (r*n) V + (finProdFinEquiv p).val % blockWidth (r*n) V
  ac_rfl

/-- Split a team into its outer pack and bottom copy in physical row-major order. -/
def teamBlocks (groups copies : ℕ) (h : groups*copies = R+1) :
    Fin (R+1) ≃ Fin groups × Fin copies :=
  (finCongr h.symm).trans finProdFinEquiv.symm

/-- The two public team coordinates are exactly the quotient and remainder. -/
theorem teamBlocks_coordinates (groups copies : ℕ) (h : groups*copies = R+1) (u : Fin (R+1)) :
    ((teamBlocks groups copies h u).1.val, (teamBlocks groups copies h u).2.val) =
      (u.val / copies,u.val % copies) := rfl

/-- In the initial parallel array the team-major index selects one outer grid.
Within that grid the bottom copy has the processor's physical block host. -/
theorem parallel_attach (groups copies : ℕ) (h : groups*copies = R+1)
    (u : Fin (R+1)) (p : Fin r × Fin (publicWidth G)) :
    let M := (wiredGrid G q depth order position).repeatGrid copies
    let z := teamBlocks groups copies h u
    (Network.parallel (fun _ : Fin groups => M)).attach (z.1,(z.2,p)) =
      ⟨z.1,baseHost (S := Fin q → Deck (depth+2)) order ((finProdFinEquiv p).val / blockWidth (r*n) (Fintype.card (Fin q → Deck (depth+2))))⟩ :=
  congrArg (Sigma.mk (teamBlocks groups copies h u).1) (repeat_attach G q depth order position copies _ p)

def groupAddress (groups V W : ℕ) :
    Fin groups × (Σ _ : Fin V, Fin W) ≃ (Σ _ : Fin groups × Fin V, Fin W) where
  toFun a := ⟨(a.1,a.2.1),a.2.2⟩
  invFun a := (a.1.1,⟨a.1.2,a.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The real team, processor and bit input embedded in the public words of
the entire flat array of grouped bottom packs. -/
def groupedLane (V : ℕ) (hV : 0 < V) (groups copies : ℕ) (h : groups*copies = R+1) :
    PublicPort R r (G.program.length+t) link ↪
      (Σ _ : Fin groups × Fin V, Fin (copies * blockWidth (r*n) V)) :=
  let row := Fin r × Fin (publicWidth G)
  let lanes := Network.repeatLane (fun _ : Fin V => blockWidth (r*n) V) (wiredLane G V hV) copies
  ((((teamBlocks groups copies h).prodCongr (Equiv.refl row)).trans
    (Equiv.prodAssoc (Fin groups) (Fin copies) row)).toEmbedding.trans
    ((Function.Embedding.refl _).prodMap lanes)).trans (groupAddress groups V _).toEmbedding

/-- The physical grouped address records the outer team group, the true tile
ordinal and the bottom copy's slice followed by the original lane. -/
theorem groupedLane_coordinates {V : ℕ} (hV : 0 < V) (groups copies : ℕ)
    (h : groups*copies = R+1) (p : PublicPort R r (G.program.length+t) link) :
    let a := groupedLane G V hV groups copies h p
    let g := blockWidth (r*n) V
    a.1.1.val = p.1.val / copies ∧ a.1.2.val = (teamOrdinal p).val / g ∧
      a.2.val = p.1.val % copies * g + (teamOrdinal p).val % g := by
  refine ⟨rfl,rfl,?_⟩
  change (teamOrdinal p).val % blockWidth (r*n) V + blockWidth (r*n) V * (p.1.val % copies) =
    p.1.val % copies * blockWidth (r*n) V + (teamOrdinal p).val % blockWidth (r*n) V
  ac_rfl

/-- The actual parallel grouped networks attach the address of each real
public lane to its outer pack and its original deck tile. -/
theorem grouped_attach (groups copies : ℕ) (h : groups*copies = R+1)
    (p : PublicPort R r (G.program.length+t) link) :
    let V := Fintype.card (Fin q → Deck (depth+2))
    let N := (wiredGrid G q depth order position).groupedRepeat (fun _ : Fin V => blockWidth (r*n) V) order copies
    let a := groupedLane G V Fintype.card_pos groups copies h p
    (Network.parallel (fun _ : Fin groups => N)).attach a.1 =
      ⟨(teamBlocks groups copies h p.1).1,baseHost (S := Fin q → Deck (depth+2)) order
        ((teamOrdinal p).val / blockWidth (r*n) V)⟩ :=
  parallel_attach G q depth order position groups copies h p.1 p.2

end Diagonal.ExternalSew.GridHosts

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalGridInput
section
/-! # The real input read by each packed bottom copy

A global assignment is extended once to the physical array of grouped tile words.
Selecting an outer pack and a bottom slice recovers the original team's fine input,
including its literal, shared exterior and pin fields.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.GridHosts

open Crossing Packing TeamContraction ParseBatch.Prewire

variable {R r t pins link inner n V : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (hV : 0 < V) (groups copies : ℕ) (h : groups*copies = R+1)

/-- Encoding an outer group and a bottom copy recovers the very same grouped
word and lane used by the copy's native external reader. -/
theorem groupedLane_copy (u : Fin groups) (i : Fin copies) (p : Fin r × Fin (publicWidth G)) :
    let a := Network.repeatLane (fun _ : Fin V => blockWidth (r*n) V) (wiredLane G V hV) copies (i,p)
    groupedLane G V hV groups copies h ((teamBlocks groups copies h).symm (u,i),p) =
      ⟨(u,a.1),a.2⟩ := by
  let e := teamBlocks groups copies h
  let f (t : Fin groups × Fin copies) :=
    let a := Network.repeatLane (fun _ : Fin V => blockWidth (r*n) V) (wiredLane G V hV) copies (t.2,p)
    (⟨(t.1,a.1),a.2⟩ : (Σ _ : Fin groups × Fin V, Fin (copies*blockWidth (r*n) V)))
  exact congrArg f (e.apply_symm_apply (u,i))

/-- Reading any bottom pack after extending the whole physical input recovers
the individual bits assigned to the teams in that pack. -/
theorem grouped_read (x : Ports (fun _ : PublicPort R r (G.program.length+t) link => 1))
    (u : Fin groups) (i : Fin copies) (p : Fin r × Fin (publicWidth G)) :
    let g := blockWidth (r*n) V
    let z := FineView.extend (groupedLane G V hV groups copies h) x
    Network.readExternal (fun _ : Fin V => copies*g)
      (Network.repeatLane (fun _ : Fin V => g) (wiredLane G V hV) copies)
      (fun a => z (u,a)) (i,p) 0 = x ((teamBlocks groups copies h).symm (u,i),p) 0 := by
  let a := Network.repeatLane (fun _ : Fin V => blockWidth (r*n) V) (wiredLane G V hV) copies (i,p)
  let z := FineView.extend (groupedLane G V hV groups copies h) x
  let bit (y : Σ _ : Fin groups × Fin V, Fin (copies*blockWidth (r*n) V)) := z y.1 y.2
  change bit ⟨(u,a.1),a.2⟩ = _
  rw [← groupedLane_copy G hV groups copies h u i p]
  exact FineView.extend_lane _ x _

/-- The copy selected by an outer pack and bottom-slice number sees precisely
the true prewired processor bit on the given shared exterior assignment and pin. -/
theorem grouped_publicBits (pin : Fin pins → Bool) (ext : Exterior R r link → Bool)
    (u : Fin groups) (i : Fin copies) (p : Fin r × Fin (publicWidth G)) :
    let g := blockWidth (r*n) V
    let z := FineView.extend (groupedLane G V hV groups copies h)
      (fun p _ => publicBits G p.1 pin ext p.2)
    Network.readExternal (fun _ : Fin V => copies*g)
      (Network.repeatLane (fun _ : Fin V => g) (wiredLane G V hV) copies)
      (fun a => z (u,a)) (i,p) 0 = publicBits G ((teamBlocks groups copies h).symm (u,i)) pin ext p :=
  grouped_read G hV groups copies h _ u i p

end Diagonal.ExternalSew.GridHosts

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalGridBlockHosts
section
/-! # Sewing the exterior fields at the retained hosts of the real bottom grids

The original host is determined by the team group and the block ordinal in
the public deck order. A shortening history's retained-site map gives the
final attachment of every port, even when several teams share a bottom box.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.GridHosts

open Cover Crossing Packing Packing.DeckGrid TeamContraction ParseBatch CellEntries
open scoped Classical BigOperators

variable {R r t pins link inner n D : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (q depth : ℕ) (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (groups copies : ℕ) (h : groups*copies = R+1)

/-- Number of original tiles in a bottom deck grid. -/
noncomputable abbrev tileCount (q depth : ℕ) := Fintype.card (Fin q → Deck (depth+2))

/-- Original integral processor block width for a bottom grid. -/
noncomputable abbrev inputBlockWidth (r n q depth : ℕ) := blockWidth (r*n) (tileCount q depth)

/-- The actual parallel array of repeated bottom wired grids with one
copy-sliced word per physical tile. -/
noncomputable abbrev groupedBottom :=
  Network.parallel fun _ : Fin groups =>
    (wiredGrid G q depth order position).groupedRepeat
      (fun _ : Fin (tileCount q depth) => inputBlockWidth r n q depth) order copies

variable (L : Network D (Fin groups × Fin (tileCount q depth)) (fun _ => copies * inputBlockWidth r n q depth))
    (retain : Retains (groupedBottom G q depth order position groups copies) L)

/-- The exterior blocks of a compressed grouped pack are hosted at the images
of their actual bottom grid tiles under the history's retained-site map. -/
noncomputable def blockHosts
    (retain : Retains (groupedBottom G q depth order position groups copies) L) :
    BlockHosts (R := R) (r := r) (w := G.program.length+t) (link := link)
      (FineView.layout L (groupedLane G (tileCount q depth) Fintype.card_pos groups copies h))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (inputBlockWidth r n q depth) := by
  refine ⟨fun z => retain.site ⟨(teamBlocks groups copies h z.1).1,
    baseHost (S := Fin q → Deck (depth+2)) order z.2⟩,?_⟩
  intro p
  change L.attach (groupedLane G (tileCount q depth) Fintype.card_pos groups copies h p).1 = _
  rw [retain.attach]
  have hp : rawBlock (w := G.program.length+t) (link := link) (inputBlockWidth r n q depth) p =
      (p.1,(teamOrdinal p).val / inputBlockWidth r n q depth) := by
    rw [teamOrdinal_val]
    rfl
  rw [hp]
  exact congrArg retain.site (grouped_attach G q depth order position groups copies h p)

/-- Sewing the real exterior intervals of the retained network contracts
each global exterior assignment once in the grouped polynomial tensor. -/
theorem compressed_tensor {Team Param Gadget K : Type*} [Fintype Team] [Fintype Param]
    [CommSemiring K] {b : ℕ} (t0 : Tracked Team Param Gadget b L) (values : Gadget → K)
    (pin : Fin pins → Bool) :
    let lane := groupedLane G (tileCount q depth) Fintype.card_pos groups copies h
    let hosts := blockHosts G q depth order position groups copies h L retain
    ((hosts.bundle.tracked (FineView.tracked L lane t0)).valued values).tensor
      (fun p _ => freeBits G pin p) =
      ∑ ext : Exterior R r link → Bool, (t0.valued values).tensor
        (FineView.extend lane (fun p _ => Prewire.publicBits G p.1 pin ext p.2)) := by
  dsimp only
  exact physical_tracked G (blockHosts G q depth order position groups copies h L retain)
    (FineView.tracked L _ t0) values pin

end Diagonal.ExternalSew.GridHosts

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewFactory
section
/-! # Exterior sewing for a physical packing factory

The public factory fixes the exact history index and final layout. Two
properties of its geometry enter this construction: the actual site map
retaining each input attachment, and the sum of its tagged terms over those
same attained histories. Cable order within an epoch can therefore be
chosen by the factory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Adaptive Packing Packing.PhysicalEpochs Packing.DeckGrid
open CellEntries TeamContraction ParseBatch
open scoped BigOperators Classical

variable {D : ℕ} {K E : Type} [Field K] [Field E] (F : Factory D K)
    {R r t pins link inner n : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes gridDepth : ℕ)
    (order : Fin (GridHosts.tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2)))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {start T copies : ℕ} (deep : F.floor+1+F.drop*T ≤ start) (count : F.fan^T*copies = R+1)
    (bottom : F.State (fun _ : Fin (GridHosts.tileCount axes gridDepth) =>
      copies*GridHosts.inputBlockWidth r n axes gridDepth) start 0)
    (installed : bottom.pack.layout = (wiredGrid G axes gridDepth order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth)
      order copies)

/-- The retained input vertices in each actual flattened output of the public factory. -/
abbrev FactoryHosts :=
  ∀ q : (F.histories deep bottom T).Index,
    Retains (parallelPacks (fun _ : Fin (F.fan^T) => bottom.pack)).layout
      (flattenPack T ((F.histories deep bottom T).term q).pack).layout

variable (hosts : FactoryHosts F axes gridDepth deep bottom)
    {Team Owners Param Gadget Hidden : Type}
    [Fintype Team] [Fintype Owners] [Fintype Param] [Fintype Hidden] {exp : ℕ}
    (tags : ∀ (q : (F.histories deep bottom T).Index) (_ : Fin (F.fan^T) → Hidden),
      Tracked Owners Param Gadget exp ((F.histories deep bottom T).term q).pack.layout)

/-- The actual grouped network and its private tables for one public history
and one array of private bottom choices. All exterior wires connect the
stored hosts of the original ordered processor fields. -/
noncomputable def factorySewnTerm (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth)
    (q : (F.histories deep bottom T).Index) (z : Fin (F.fan^T) → Hidden) :=
  let L := (flattenPack T ((F.histories deep bottom T).term q).pack).layout
  let retained := (Retains.parallel (fun _ : Fin (F.fan^T) => Retains.ofEq installed.symm)).trans (hosts q)
  let h := GridHosts.blockHosts G axes gridDepth order position (F.fan^T) copies count L retained
  let lane := GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth) Fintype.card_pos (F.fan^T) copies count
  h.grouped hg (GridHosts.gridRoom G Fintype.card_pos) (FineView.tracked L lane (tags q z).flat)

/-- The physical processor words of this particular grouped exterior assignment. -/
noncomputable def factoryInputs (pin : Fin pins → Bool) (ext : Exterior R r link → Bool) :=
  FineView.extend (GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth)
    Fintype.card_pos (F.fan^T) copies count) (fun p _ => Prewire.publicBits G p.1 pin ext p.2)

/-- Each bottom copy reads the original team and processor at the actual
grid lane under either physical factory. -/
theorem factoryInputs_read (pin : Fin pins → Bool) (ext : Exterior R r link → Bool)
    (i : Fin (F.fan^T)) (c : Fin copies) (v : Fin r × Fin (Prewire.publicWidth G)) :
    let V := GridHosts.tileCount axes gridDepth
    let g := GridHosts.inputBlockWidth r n axes gridDepth
    let lane := Network.repeatLane (fun _ : Fin V => g) (GridHosts.wiredLane G V Fintype.card_pos) copies (c,v)
    factoryInputs F G axes gridDepth count pin ext (i,lane.1) lane.2 =
      Prewire.publicBits G ((GridHosts.teamBlocks (F.fan^T) copies count).symm (i,c)) pin ext v :=
  GridHosts.grouped_publicBits G Fintype.card_pos (F.fan^T) copies count pin ext i c v

set_option maxHeartbeats 2000000 in
/-- A factory's own tagged history expansion remains exact after connecting
the physical shared exterior bits and supplying the delivered literals and
pin. Both sides use the original layout and the same public histograms. -/
theorem sum_factory_sewn (base : Hidden → Tracked Team Param Gadget exp bottom.pack.layout)
    (values : Gadget → E)
    (expansion : ∀ x : Ports (fun _ : Fin (F.fan^T) × Fin (GridHosts.tileCount axes gridDepth) =>
        copies*GridHosts.inputBlockWidth r n axes gridDepth),
      (∏ i, ∑ z : Hidden, ((base z).valued values).tensor (fun p => x (i,p))) =
        ∑ q : (F.histories deep bottom T).Index, ∑ z : Fin (F.fan^T) → Hidden,
          ((tags q z).flat.valued values).tensor x)
    (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth) (pin : Fin pins → Bool)
    (bank : Ports (fun _ : FreeBlock R (GridHosts.tileCount axes gridDepth) =>
      GridHosts.inputBlockWidth r n axes gridDepth))
    (delivered : ∀ p, let a := freeLane hg (GridHosts.gridRoom G Fintype.card_pos) p
      bank a.1 a.2 = freeBits G pin p) :
    (∑ ext : Exterior R r link → Bool, ∏ i : Fin (F.fan^T), ∑ z : Hidden,
      ((base z).valued values).tensor (fun p => factoryInputs F G axes gridDepth count pin ext (i,p))) =
    ∑ q : (F.histories deep bottom T).Index, ∑ z : Fin (F.fan^T) → Hidden,
      ((factorySewnTerm F G axes gridDepth order position deep count bottom installed hosts tags hg q z).valued values).tensor bank := by
  let H := F.histories deep bottom T
  let input := factoryInputs F G axes gridDepth count pin
  let term := fun (q : H.Index) (z : Fin (F.fan^T) → Hidden) (ext : Exterior R r link → Bool) =>
    ((tags q z).flat.valued values).tensor (input ext)
  calc
    _ = ∑ ext, ∑ q : H.Index, ∑ z : Fin (F.fan^T) → Hidden, term q z ext :=
      Finset.sum_congr rfl fun ext _ => expansion (input ext)
    _ = ∑ q : H.Index, ∑ z : Fin (F.fan^T) → Hidden, ∑ ext, term q z ext := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro z _
      let L := (flattenPack T (H.term q).pack).layout
      let retained := (Retains.parallel (fun _ : Fin (F.fan^T) => Retains.ofEq installed.symm)).trans (hosts q)
      let h := GridHosts.blockHosts G axes gridDepth order position (F.fan^T) copies count L retained
      let lane := GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth) Fintype.card_pos (F.fan^T) copies count
      exact (physical_grouped G h hg (GridHosts.gridRoom G Fintype.card_pos)
        (FineView.tracked L lane (tags q z).flat) values pin bank delivered).symm

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewGroupedBudget
section
/-! # Per-cell sewing costs on the actual group of repeated bottom grids -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.GridHosts

open Cover Crossing Shortening Packing Packing.DeckGrid TeamContraction
open scoped Classical BigOperators

variable {R r t pins link inner n D : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (q depth : ℕ) (order : Fin (tileCount q depth) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (groups copies : ℕ) (count : groups*copies = R+1)
    (L : Network D (Fin groups × Fin (tileCount q depth)) (fun _ => copies*inputBlockWidth r n q depth))
    (ret : Retains (groupedBottom G q depth order position groups copies) L)

/-- The repeated teams in one bottom bundle use the original grouped
port of that bundle and tile at the true compressed vertex. -/
theorem groupOwner_eq (a : FreeBlock R (tileCount q depth)) :
    (blockHosts G q depth order position groups copies count L ret).groupOwner a =
      L.attach ((teamBlocks groups copies count a.1).1,a.2) := by
  rw [ret.attach]
  change ret.site ⟨_,baseHost (S := Fin q → Deck (depth+2)) order a.2.val⟩ = ret.site ⟨_,order a.2⟩
  rw [baseHost_val]

variable (h : BlockHosts (R := R) (r := r) (w := G.program.length+t) (link := link)
    (FineView.layout L (groupedLane G (tileCount q depth) Fintype.card_pos groups copies count))
    (Equiv.refl (PublicPort R r (G.program.length+t) link)) (inputBlockWidth r n q depth))
    (owner : ∀ a : FreeBlock R (tileCount q depth),
      h.groupOwner a = L.attach ((teamBlocks groups copies count a.1).1,a.2))

include owner in
private theorem sum_owners (k : ℕ) (test : L.Site → Prop) :
    testedWidth (fun _ : FreeBlock R (tileCount q depth) => k)
      (fun a => test (h.groupOwner a)) =
      testedWidth (fun _ : Fin groups × Fin (tileCount q depth) => copies*k) (fun a => test (L.attach a)) := by
  let Y := Fin groups × Fin (tileCount q depth)
  let pair := (teamBlocks groups copies count).trans (Equiv.prodComm _ _)
  let eqv : FreeBlock R (tileCount q depth) ≃ Fin copies × Y :=
    (pair.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)
  let f := fun a : Y => if test (L.attach a) then k else 0
  unfold testedWidth
  calc
    _ = ∑ z : Fin copies × Y, f z.2 := by
      apply Fintype.sum_equiv eqv
      intro a
      change (if test (h.groupOwner a) then k else 0) = f (eqv a).2
      rw [owner a]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      change (∑ _ : Fin copies, ∑ a : Y, f a) = _
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      by_cases hp : test (L.attach a) <;> simp [f,hp]

include owner in
/-- On a chosen final cell, charge all exterior cable ends and all literal
and pin groups against the true grouped input ports retained in that cell.
No counted address represents a different original team. -/
theorem grouped_records_of_owner (hg : 0 < inputBlockWidth r n q depth) (small : inputBlockWidth r n q depth ≤ link)
    (expanded : Bool) (prior payload : L.Site → ℕ) (test : L.Site → Prop) :
    localRecords (h.bundle.freeGroups h.groupOwner : Network D (FreeBlock R (tileCount q depth))
      (fun _ => inputBlockWidth r n q depth)) expanded prior payload test ≤
      (if expanded then 7 else 5*copies) * localRecords L expanded prior payload test := by
  let g := inputBlockWidth r n q depth
  let room := gridRoom G (V := tileCount q depth) Fintype.card_pos
  have hbound := h.grouped_cell hg small room expanded prior payload test
  refine hbound.trans ?_
  rw [sum_owners G q depth groups copies count L h owner]
  let factor := if expanded then 7 else 5*copies
  have hc : 0 < copies := by
    by_contra! hx
    have : copies = 0 := by omega
    simp [this] at count
  have hf : 1 ≤ factor := by
    cases expanded <;> simp [factor]
    omega
  have hbox : boxCableRecords L expanded prior payload test ≤ factor * boxCableRecords L expanded prior payload test :=
    Nat.le_mul_of_pos_left _ hf
  change boxCableRecords L expanded prior payload test + _ ≤ factor *
    (boxCableRecords L expanded prior payload test +
      testedWidth (fun _ : Fin groups × Fin (tileCount q depth) => recordCost expanded (copies*g))
        (fun a => test (L.attach a)))
  rw [Nat.mul_add factor (boxCableRecords L expanded prior payload test) _]
  apply Nat.add_le_add hbox
  unfold testedWidth
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : test (L.attach a)
  · simp only [ite_eq_left ha]
    cases expanded
    · simp [factor,recordCost]
      omega
    · change copies * (5+2*g) ≤ 7*(1+copies*g)
      have hn : copies ≤ copies*g := Nat.le_mul_of_pos_right _ hg
      nlinarith
  · simp [ha]

/-- Specialization to the block hosts retained from the original repeated bottom grids. -/
theorem grouped_records (hg : 0 < inputBlockWidth r n q depth) (small : inputBlockWidth r n q depth ≤ link)
    (expanded : Bool) (prior payload : L.Site → ℕ) (test : L.Site → Prop) :
    let h := blockHosts G q depth order position groups copies count L ret
    localRecords (h.bundle.freeGroups h.groupOwner : Network D (FreeBlock R (tileCount q depth))
      (fun _ => inputBlockWidth r n q depth)) expanded prior payload test ≤
      (if expanded then 7 else 5*copies) * localRecords L expanded prior payload test :=
  grouped_records_of_owner G q depth groups copies count L _ (groupOwner_eq G q depth order position groups copies count L ret)
    hg small expanded prior payload test

/-- Closing the physical exterior links adds at most the total per-team
incidence budget to the intercell width of the actual compressed pack. -/
theorem grouped_intercell_increment_of_hosts {Cell : Type*} (cell : L.Site → Cell) (X₀ : ℕ)
    (exterior : r*R*link ≤ X₀) :
    intercellWidth (h.bundle.freeGroups h.groupOwner : Network D (FreeBlock R (tileCount q depth))
      (fun _ => inputBlockWidth r n q depth)) cell ≤ intercellWidth L cell + (R+1)*X₀ := by
  let w := G.program.length+t
  let g := inputBlockWidth r n q depth
  have full : 2*(∑ c : Cables R r w link g, cableWidth c) = (R+1)*(r*R*link) :=
    twice_physical_width (R := R) (r := r) w (2*w+R*link) link g
  have cap := Nat.mul_le_mul_left (R+1) exterior
  have sumBound : (∑ c : Cables R r w link g, cableWidth c) ≤ (R+1)*X₀ := by omega
  exact (h.bundle.intercell_le cell).trans (Nat.add_le_add_left sumBound _)

/-- Width increment for the block hosts retained from the original repeated bottom grids. -/
theorem grouped_intercell_increment {Cell : Type*} (cell : L.Site → Cell) (X₀ : ℕ)
    (exterior : r*R*link ≤ X₀) :
    let h := blockHosts G q depth order position groups copies count L ret
    intercellWidth (h.bundle.freeGroups h.groupOwner : Network D (FreeBlock R (tileCount q depth))
      (fun _ => inputBlockWidth r n q depth)) cell ≤ intercellWidth L cell + (R+1)*X₀ :=
  grouped_intercell_increment_of_hosts G q depth groups copies count L _ cell X₀ exterior

/-- The final compact free words use the same original cables and actual
sewn interval edges as the cube input. Every added crossing between cells
is paid for by the physical exterior incidence budget. -/
theorem grouped_intercell {Cell : Type*} (cell : L.Site → Cell) (X₀ : ℕ)
    (inside : intercellWidth L cell ≤ (R+1)*X₀) (exterior : r*R*link ≤ X₀) :
    let h := blockHosts G q depth order position groups copies count L ret
    intercellWidth (h.bundle.freeGroups h.groupOwner : Network D (FreeBlock R (tileCount q depth))
      (fun _ => inputBlockWidth r n q depth)) cell ≤ 2*(R+1)*X₀ := by
  let h := blockHosts G q depth order position groups copies count L ret
  exact Bundle.physical_intercell_le (G.program.length+t) (2*(G.program.length+t)+R*link) link
    (inputBlockWidth r n q depth) h.bundle cell X₀ inside exterior

end Diagonal.ExternalSew.GridHosts

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewResourceScale
section
/-! # Absorbing the post-sew local records in the physical §7.3 budgets -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open TeamScales Packing Filter

/-- Even charging all previous public records once for each copy in the
bottom group fits the required public-record exponent. -/
theorem eventually_public_sewn {α τ C : ℝ} (hα : α < 1/1000) (hτ : 0 ≤ τ) (hC : 1 ≤ C)
    (growth : τ*Real.logb 2 C ≤ α/10) (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ n : ℕ in atTop, 5*(width n α : ℝ)*(A*C^(epochs τ n)*width n α) ≤ width n (1/100) := by
  have goal := eventually_le_rounded_width (show α/10+α+α < 1/100 by linarith)
    (by norm_num) (by norm_num : (0:ℝ) < 1) (5*A)
  filter_upwards [goal,eventually_ge_atTop 1] with n hn hn1
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn1)
  have he := epoch_growth_le hC hn1 hτ growth
  have hw : (width n α : ℝ) ≤ (n : ℝ)^α := Nat.floor_le (Real.rpow_nonneg hn0.le _)
  calc
    _ = (5*A)*(C^(epochs τ n)*(width n α : ℝ)*(width n α : ℝ)) := by ring
    _ ≤ (5*A)*((n : ℝ)^(α/10)*(n : ℝ)^α*(n : ℝ)^α) := by gcongr
    _ = (5*A)*(n : ℝ)^(α/10+α+α) := by rw [Real.rpow_add hn0,Real.rpow_add hn0]
    _ ≤ _ := by simpa only [one_mul] using hn

/-- On the same processor-length regime, the final cost factors for public
and expanded records preserve both rounded thresholds of Proposition 7.2. -/
theorem eventually_sewn_resources {α τ C : ℝ} {K : ℕ} (hα : α < 1/1000) (hτ : 0 < τ)
    (ht : τ < α/100) (hk : 1 ≤ K) (hteam : τ*Real.logb 2 K ≤ α)
    (hC : 1 ≤ C) (growth : τ*Real.logb 2 C ≤ α/10) (d : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop,
      ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n : ℝ)^ω) →
      ∀ (oldPublic oldExpanded : ℕ),
      (oldPublic : ℝ) ≤ A*C^(epochs τ n)*width n α →
      (oldExpanded : ℝ) ≤ A*C^(epochs τ n)*width n α*(n : ℝ)^(1/10+τ/20)*(logWidth r n : ℝ)^d →
      5*width n α*oldPublic ≤ width n (1/100) ∧ 7*oldExpanded ≤ width n (1/5) := by
  obtain ⟨ω,hω,resource⟩ := eventually_sparse_resources hα hτ ht hk hteam hC growth d
  refine ⟨ω,hω,fun A hA => ?_⟩
  filter_upwards [resource (7*A) (by positivity),eventually_public_sewn hα hτ.le hC growth A hA] with n hmass hpub
  intro r hr room pub mass hp hm
  constructor
  · exact_mod_cast (calc
      5*(width n α : ℝ)*(pub : ℝ) ≤ 5*(width n α : ℝ)*(A*C^(epochs τ n)*width n α) := by gcongr
      _ ≤ _ := hpub)
  · exact_mod_cast (calc
      7*(mass : ℝ) ≤ 7*(A*C^(epochs τ n)*width n α*(n : ℝ)^(1/10+τ/20)*(logWidth r n : ℝ)^d) := by gcongr
      _ = _ := by ring
      _ ≤ (width n (1/5) : ℝ) := (hmass r hr room).1)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSchedulePrivateBudget
section
/-! # The complete private cell evaluation within the common machine window

The input contains the original table directory and exterior assignment. Its
measured native execution fits the two physical limits and sums to the true
cell weight. The same choice of batch exponent admits the field installations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales CellSparse RoutingISA CompactMachine
open scoped BigOperators
universe u

/-- The complete finite typed cell driver at this batch and processor length,
from original-format and scalar-width bounds on the supplied directory. -/
def PrivateCellBudgetAt (A T B j H R k n r : ℕ) : Prop :=
  ∀ M E w U : ℕ, M ≤ width n (1/5) → E ≤ width n (1/4) → 0 < w → w ≤ n →
    ∀ c : CellInput, c.external.length ≤ E → c.directory.StaticBounds A M →
    c.directory.CompactFields c.privateWires (4*(M+E+1)^3) →
    c.directory.records.length ≤ 4*(M+E+1)^3 → c.directory.reportedCounts.length ≤ 4*(M+E+1)^3 →
    Packet.storedMass c.directory ≤ A*(M+1)^2 → Packet.RawFields c.directory c.privateWires U →
    U.size+1 ≤ B*(logWidth r n+1)^j → (∀ rec ∈ c.directory.records, (Packet.record rec).length ≤ H) →
    (∀ fs ∈ c.directory.boxes, ∀ f ∈ fs, f.TableBound T) →
    (∀ bs ∈ c.directory.reportedCounts, bs.length ≤ R*(logWidth r n+1)^k) → c.directory.ProfileWidths →
    (CompactFrame.pack w (Packet.input c.directory c.privateWires c.external)).length ≤ width n (1/2) ∧
    TypedBatch.cellClock w c ≤ n^25 ∧
      ∑ o ∈ choices TypedBatch.cellDriver n (CompactFrame.pack w (Packet.input c.directory c.privateWires c.external)),
        o.2.value = c.weight

/-- Choose the batch exponent once for all four machine bounds and the real
signed private cell contraction. Only the fixed input-format constants precede it. -/
theorem exists_machineBudget_with_private {α τ : ℝ} (hα : 0 < α) (ha : α < 1/1000) (hτ : 0 < τ)
    (ht : τ < α/100) (E d A T B j H R k : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ MachineBudget.{u} α τ E d A B j ω ∧
      AdmissibleRange ω (PrivateCellBudgetAt A T B j H R k) := by
  obtain ⟨v,hv,machine⟩ := exists_machineBudget.{u} hα ha hτ ht E d A B j
  obtain ⟨w,hw,privateCell⟩ := TypedBatch.eventually_private_cell A T B j H R k
  have cell : AdmissibleRange w (PrivateCellBudgetAt A T B j H R k) := by
    filter_upwards [privateCell] with n check
    intro r hr room M E' word U hm he hword hlen
    exact check r M E' word U hr room hm he hword hlen
  exact ⟨min v w,lt_min hv hw,machine.shrink (min_le_left ..),cell.shrink (min_le_right ..)⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeTypedRows
section
/-! # Live typed source rows for the positive private cell calls -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CompactMachine CellDispatch CellMacro.Generator BorderVNP.Cube

variable {w n : ℕ}

/-- Actual source at a typed task entry. The physical packet bits and logical cell inputs
are separate, so a private routine can restore the omitted zero exterior lanes. -/
structure TypedRowsAt (gen : Fragment IO) (n : ℕ) (pub : Arg → Word w) (m : Memory w) where
  /-- First word of the seven-word compact owned-task table. -/
  table : ℕ
  /-- Number of occupied rows written for this team. -/
  count : ℕ
  /-- Native source descriptor, destination and call pointer of each owned task. -/
  tasks : ℕ → TypedBatch.Task
  /-- Logical sparse cell statement addressed by each global directory row. -/
  cells : ℕ → CellInput
  /-- Physical argument bits staged for each global directory row. -/
  payload : ℕ → List Bool
  /-- Representable live frame and exact seven-word directory fields. -/
  frame : (pub 0).val+90 < 2^w
  width : (m ((pub 0).val+30)).val=w
  base : (m ((pub 0).val+89)).val=table
  len : (m ((pub 0).val+90)).val=count
  space : table+7*count ≤ 2^w
  /-- Disjoint task and payload regions, with all live words present on the true memory. -/
  allocated : TypedBatch.Allocated w table count tasks
  stored : ∀ i < count, (tasks i).Stored m table i ∧ (tasks i).cell.Stored m
  taskRoom : ∀ i < count, (tasks i).callRow+2 < 2^w ∧ (tasks i).cell.Room w
  control : TypedBatch.ControlLayout pub m tasks count
  directory : let f := Frame.ofMemory pub m
    f.base+3*f.count ≤ 2^w
  /-- The actual compact words and their verified private execution after publication. -/
  packed : PackedRows (Frame.ofMemory pub m) (TypedBatch.written m tasks count) gen n payload
    (fun i => (cells i).stmt.expand [])

variable {gen : Fragment IO} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}

/-- Replay the final real entry to identify its exact output, and transfer the packed rows,
owners, frame, and directory extent to that output. -/
theorem TypedRowsAt.returned (rows : TypedRowsAt gen n pub m) (r : Returns TypedBatch.entry pub mac s m) :
    ∃ C : GeneratedCells gen n pub r.val.2.2, C.cell = rows.cells ∧ C.payload = rows.payload ∧
      let f := Frame.ofMemory pub r.val.2.2
      f.base+3*f.count ≤ 2^w := by
  obtain ⟨es,t,run,_,_⟩ := TypedBatch.entry_run pub mac s m rows.tasks rows.frame rows.width rows.base rows.len
    rows.space rows.allocated rows.stored rows.taskRoom
  have output := (r.property.unique_of_deterministic (by decide) run).2.2
  rw [output]
  refine ⟨⟨rows.cells,rows.payload,?_⟩,rfl,rfl,?_⟩
  · rw [rows.control.survives.1]
    exact rows.packed
  · rw [rows.control.survives.1]
    exact rows.directory

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeSparseContinuation
section
/-! # The positive native continuation with physical sparse exterior packets -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM CellSparse CellDispatch

/-- Build the true typed source used by the positive branch from stored seven-word
tasks and the private sparse-exterior routine. Each physical burst contains the
supplied intervals and reports. The semantic cell reads the restored zero-filled
logical coordinates throughout its original signed instruction stream. -/
noncomputable def TypedRowsAt.ofSparseRows {w n table count : ℕ} (pub : Arg → Word w) (m : Memory w)
    (tasks : ℕ → TypedBatch.Task) (D : ℕ → Directory) (privateWires : ℕ → ℕ) (external : ℕ → SparseExterior.Field)
    (frame : (pub 0).val+90 < 2^w) (width : (m ((pub 0).val+30)).val=w)
    (base : (m ((pub 0).val+89)).val=table) (len : (m ((pub 0).val+90)).val=count) (space : table+7*count ≤ 2^w)
    (allocated : TypedBatch.Allocated w table count tasks)
    (stored : ∀ i < count, (tasks i).Stored m table i ∧ (tasks i).cell.Stored m)
    (taskRoom : ∀ i < count, (tasks i).callRow+2 < 2^w ∧ (tasks i).cell.Room w)
    (control : TypedBatch.ControlLayout pub m tasks count)
    (directory : let f := Frame.ofMemory pub m
      f.base+3*f.count ≤ 2^w)
    (placed : TypedBatch.PlacedRows pub m tasks count n (fun i => ⟨D i,privateWires i,(external i).bytes⟩))
    (valid : ∀ i < (Frame.ofMemory pub m).count, (m ((Frame.ofMemory pub m).address i)).val=(Frame.ofMemory pub m).team →
      (D i).ProfileWidths ∧ SparseExterior.clock w (D i) (privateWires i) (external i) ≤ n^25) :
    TypedRowsAt SparseExterior.driver n pub m where
  table := table
  count := count
  tasks := tasks
  cells i := ⟨D i,privateWires i,(external i).values⟩
  payload i := Packet.input (D i) (privateWires i) (external i).bytes
  frame := frame
  width := width
  base := base
  len := len
  space := space
  allocated := allocated
  stored := stored
  taskRoom := taskRoom
  control := control
  directory := directory
  packed := SparseExterior.packedRows D privateWires external (by
    by_contra! z
    have wz : w=0 := by omega
    have top : 90 < 2^w := by omega
    rw [wz,pow_zero] at top
    omega) placed allocated (fun i hi => (taskRoom i hi).2) control valid

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCellWeight
section
/-! # Actual signed-cell and field-scalar weights in the emitted team program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA TeamRAM FieldProcessor FiniteScalarLibrary

variable {w p r k a m g : ℕ} {Q Γ : Type} {F : Type*} [Field F] [Fintype F]

/-- A real private mark was admitted at that exact identifier with the stated old
words, complete private choices and the sign recorded by the RAM. -/
theorem trace_valid {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w} {mac : TeamOpcode.Macros w a}
    {s mem es z mz} (h : NativePrefix (P.fetch pub mac) s mem es z mz) :
    ∀ j e, (some j,e) ∈ trace P pub mac s es → mac j e.old e.choices = some e.sign := by
  induction h with
  | nil => simp [trace]
  | @cons s mem act bs next sg rest z mz action step _ ih =>
    rw [trace,step]
    intro j e he
    rcases List.mem_cons.mp he with he | he
    · obtain ⟨id,rfl⟩ := Prod.mk.inj he
      rw [← TeamOpcode.prepare_action] at step
      cases tag : (TeamOpcode.prepare P pub s).1 with
      | native | sign => rw [tag] at id; contradiction
      | call i addr len pc =>
        rw [tag] at id step
        have e : j=i := Option.some.inj id
        subst j
        simp only [TeamOpcode.Exit.action,Instr.advance] at step
        split at step <;> try contradiction
        obtain ⟨z,hz,heq⟩ := Option.map_eq_some_iff.mp step
        exact hz.trans (congrArg some (congrArg Prod.snd heq))
    · exact ih j e he

/-- On a stage that never fetches the new scalar opcode, the actual combined
processor returns the original signed history interpreted in the finite field. -/
theorem old_weight (pub : Arg → Word w) (lib : Fin 8 → TeamSite.Macro Q (Option Bool) m AlphabetWidth)
    (fuel : ℕ) {c s mem es z mz} (run : Runs pub (TeamSiteEvents.macros (combine F lib) fuel) c s mem es z mz)
    (old : uses 1 c = false) :
    weight pub (combine F lib) (returns F lib (fun _ => signedReturn)) fuel c s es = (TeamContraction.pathWeight es : F) := by
  obtain ⟨xs,hx⟩ := spelling run
  have own := hx.linked c (label c) 0 c.slots (selfContains c)
  rw [show label c 0 = 0 by ext; simp [label]] at own
  have prefixRun := DiagonalResidueRAM.at_last run
  have good := trace_valid prefixRun
  have events := trace_events prefixRun
  rw [own] at good events
  rw [weight,trace_value _ _ _ prefixRun,own,← events,TeamContraction.pathWeight,Int.cast_list_prod,List.map_map,List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  rintro ⟨id,e⟩ he
  cases id with
  | none => rfl
  | some j =>
    have hj : j≠1 := by rintro rfl; have := hx.ids 1 e he; rw [old] at this; contradiction
    exact combined_signed lib fuel j hj e (good j e he)

/-- All scalar-stage bursts really fetch slot one and multiply precisely the
reported field return list. The comparison of marked lists includes length-zero
private reads and the deterministic packing and address instructions. -/
theorem scalar_weight (pub : Arg → Word w) (lib : Fin 8 → TeamSite.Macro Q (Option Bool) m AlphabetWidth)
    (old : Returns Q (Option Bool) F m 8) (fuel : ℕ) {s mem es z mz}
    (run : Runs pub (TeamSiteEvents.macros (combine F lib) fuel) FiniteScalarBatch.code s mem es z mz)
    (reported : List F)
    (reads : (FiniteScalarBatch.bursts es).map (returned (combine F lib 1) (returns F lib old 1) fuel) = reported.map some)
    (clean : ∀ e ∈ es, e.sign=.plus) :
    weight pub (combine F lib) (returns F lib old) fuel FiniteScalarBatch.code s es = reported.prod := by
  have id : ∀ i, uses i FiniteScalarBatch.code=true → i=1 := by decide
  rw [positive_weight 1 pub _ _ fuel run id clean]
  have flags : (burst (w := w)) = FiniteScalarBatch.isBurst := by
    funext e; rcases e with ⟨act,old,bits,sg⟩; cases act <;> rfl
  rw [flags]
  have factors := congrArg (List.map (fun x : Option F => x.getD 0)) reads
  apply congrArg List.prod
  simp only [FiniteScalarBatch.bursts,List.map_map,Function.comp_def,Option.getD_some] at factors
  exact factors.trans (List.map_id reported)

/-- The concrete validator and scalar stage coexist in the actual literal library.
Every compiled native path has exactly the original signed validator weight
multiplied by the genuine field returns of its own scalar suffix. -/
theorem cells_weight (pub : Arg → Word w) (lib : Fin 8 → TeamSite.Macro Q (Option Bool) m AlphabetWidth)
    (fuel : ℕ) {s mem es t mt fs z mz}
    (validator : Runs pub (TeamSiteEvents.macros (combine F lib) fuel) TypedBatch.runCells s mem es t mt)
    (scalar : Runs pub (TeamSiteEvents.macros (combine F lib) fuel) FiniteScalarBatch.code t mt fs z mz)
    (reported : List F)
    (reads : (FiniteScalarBatch.bursts fs).map (returned (combine F lib 1) (returns F lib (fun _ => signedReturn) 1) fuel) = reported.map some)
    (clean : ∀ e ∈ fs, e.sign=.plus) :
    weight pub (combine F lib) (returns F lib (fun _ => signedReturn)) fuel (.seq TypedBatch.runCells FiniteScalarBatch.code) s (es++fs) =
      (TeamContraction.pathWeight es : F) * reported.prod := by
  rw [weight_seq pub _ _ fuel validator scalar,old_weight pub lib fuel validator (by decide),
    scalar_weight pub lib _ fuel scalar reported reads clean]

/-- Installing the concrete sparse validator in its literal slot zero still
agrees with the combined field library at every runtime identifier. -/
theorem install_combined (F : Type*) [Field F] [Fintype F] (gen : CellMacro.Generator.Fragment CellMacro.Generator.IO) (n : ℕ) :
    let lib := combine F (CompactMachine.siteLibrary gen)
    let mac := TeamSiteEvents.macros (w := w) lib (CompactMachine.nativeClock n)
    CompactMachine.install gen n mac = mac := by
  intro lib mac
  funext j
  by_cases hj : j=0
  · subst j
    rw [CompactMachine.install,Function.update_self]
    funext vs bs
    change _ = (combine F (CompactMachine.siteLibrary gen) 0).eval (CompactMachine.nativeClock n) vs bs
    rw [original_eval _ _ _ (by decide)]
    exact (CompactMachine.siteMacro_eval gen n vs bs).symm
  · rw [CompactMachine.install,Function.update_of_ne hj]

end FiniteEvaluator

end BorderVNP
end Computability
end OAI
end
end
end

-- CLEAN MODULE OAI.Fused.B0339
section


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeScan
section
/-! # Finite-field scalar calls on the owned cube vertices

The native scan reads the vertex count from frame word 46 and the start of the
stored scalar column from frame word 71. Each iteration supplies a single
consecutive memory word to private routine one.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeScan

open VPVNP.BurstRAM RoutingISA RoutingISA.CellDispatch


/-- Load the owned vertex count and scalar pointer, and initialize the row counter. -/
def setup : Code := .block [readFrame 42 62 63 46,readFrame 41 62 63 71,.constant 43 0,.constant 47 1]

/-- Each successful private return advances both the pointer and the row counter. -/
def body : Code := .block [.call 1 41 47,.binary .add 41 41 47,.binary .add 43 43 47]

/-- Fixed code of the scalar scan over the local vertex column. -/
def code : Code := .seq setup (.whileLt 43 42 body)

/-- The private event at address `a` records the actual previous memory word. -/
def event {w : ℕ} (m : Memory w) (a : ℕ) : TeamRAM.Event w :=
  FiniteScalarCall.event a [m a]

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- The cursor at the terminating guard may wrap when the column fills the
word address space. Every address supplied to the routine is in range. -/
private def Ready (base count i : ℕ) (s : Bank w) : Prop :=
  (s 41).val = (base+i) % 2^w ∧ (s 42).val=count ∧ (s 43).val=i ∧ (s 47).val=1

private theorem setup_run {base count : ℕ} (s : Bank w) (m : Memory w)
    (frame : (pub 0).val+71 < 2^w) (num : (m ((pub 0).val+46)).val=count)
    (ptr : (m ((pub 0).val+71)).val=base) :
    ∃ es t, Runs pub mac setup s m es t m ∧ traceCost es ≤ setup.slots ∧ Ready base count 0 t := by
  have safe : setup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [setup,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,readings]
    have pos : w ≠ 0 := by rintro rfl; simp at frame
    omega
  obtain ⟨es,t,r,c,hr⟩ := setup.runReadOnly pub mac m s safe
  refine ⟨es,t,r,c,?_⟩
  change readings t 41 = _ ∧ readings t 42 = _ ∧ readings t 43 = _ ∧ readings t 47 = _
  have fit : base < 2^w := ptr ▸ (m ((pub 0).val+71)).isLt
  rw [hr]
  simp (config := {decide := true}) [setup,readFrame,Code.block,Code.evalNat,addressOp,readings,num,ptr,Nat.mod_eq_of_lt fit]

private theorem body_run {base count i : ℕ} (s : Bank w) (m : Memory w) (ready : Ready base count i s)
    (lt : i<count) (space : base+count ≤ 2^w)
    (scalar : ∀ bs, mac 1 [m (base+i)] bs = if bs.isEmpty then some .plus else none) :
    let es := [event m (base+i),tick w,tick w]
    ∃ t, Runs pub mac body s m es t m ∧ Ready base count (i+1) t ∧
      ∀ fs z mz, Runs pub mac body s m fs z mz → fs=es ∧ z=t ∧ mz=m := by
  intro es
  obtain ⟨ptr,num,idx,one⟩ := ready
  rw [Nat.mod_eq_of_lt (by omega)] at ptr
  have read : TeamRAM.previous m (.burst (base+i) 1) = [m (base+i)] := rfl
  have call : Runs pub mac (.call 1 41 47) s m [event m (base+i)] s m := by
    rw [private_iff]
    dsimp only
    rw [ptr,one,read]
    exact ⟨by omega,rfl,rfl,([], .plus),by simpa only [List.isEmpty_nil,ite_true] using scalar [],rfl⟩
  let u := Function.update s (41 : Reg) (PrivateRAM.BinaryOp.add.eval (s 41) (s 47))
  let t := Function.update u (43 : Reg) (PrivateRAM.BinaryOp.add.eval (u 43) (u 47))
  have a : Runs pub mac (.binary .add 41 41 47) s m [tick w] u m := .localStep _ rfl rfl
  have b : Runs pub mac (.binary .add 43 43 47) u m [tick w] t m := .localStep _ rfl rfl
  refine ⟨t,call.seq (a.seq b),?_,?_⟩
  · have limit := num ▸ (s 42).isLt
    simp (config := {decide := true}) [Ready,u,t,PrivateRAM.BinaryOp.eval,Fin.val_add,
      ptr,num,idx,one,Nat.mod_eq_of_lt (by omega : i+1 < 2^w),Nat.add_assoc]
  · intro fs z mz r
    obtain ⟨v,mv,gs,hs,rfl,first,rest⟩ := Runs.seq_iff.mp r
    obtain ⟨_,rfl,rfl,o,path,rfl⟩ := private_iff.mp first
    rw [ptr,one,read,scalar] at path
    obtain ⟨choices,sign⟩ : o.1=[] ∧ o.2=.plus := by cases h : o.1 <;> simp_all
    obtain ⟨rfl,rfl,rfl⟩ := (a.seq b).unique_of_deterministic (by decide) rest
    rw [ptr,one,read,choices,sign]
    exact ⟨rfl,rfl,rfl⟩

private theorem loop {base count : ℕ} (m : Memory w) (space : base+count ≤ 2^w)
    (scalar : ∀ i<count, ∀ bs, mac 1 [m (base+i)] bs = if bs.isEmpty then some .plus else none)
    (i : ℕ) (hi : i≤count) (s : Bank w) (ready : Ready base count i s) :
    ∃ es t, Runs pub mac (.whileLt 43 42 body) s m es t m ∧ traceCost es = 5*(count-i)+1 ∧
      FiniteScalarBatch.bursts es = (List.range' i (count-i)).map (fun j => event m (base+j)) ∧
      (∀ e ∈ es, e.choices=[] ∧ e.sign=.plus) ∧
      ∀ fs z mz, Runs pub mac (.whileLt 43 42 body) s m fs z mz → fs=es ∧ z=t ∧ mz=m := by
  have num := ready.2.1
  have idx := ready.2.2.1
  by_cases done : i=count
  · rw [done]
    have guard : ¬ s 43 < s 42 := show ¬ (s 43).val < (s 42).val by omega
    refine ⟨_,s,.whileDone guard,?_,?_,?_,fun _ _ _ r => while_last r guard⟩
    · simp only [Nat.sub_self,Nat.mul_zero,Nat.zero_add]; rfl
    · simp [FiniteScalarBatch.bursts,FiniteScalarBatch.isBurst,tick]
    · simp [tick]
  · have lt : i<count := by omega
    have guard : s 43 < s 42 := show (s 43).val < (s 42).val by omega
    obtain ⟨u,first,next,unique⟩ := body_run (pub:=pub) s m ready lt space (scalar i lt)
    obtain ⟨ys,t,rest,cost,bursts,clean,only⟩ := loop m space scalar (i+1) lt u next
    refine ⟨_,t,.whileStep guard first rest,?_,?_,?_,?_⟩
    · change 1+(2+(1+(1+traceCost ys))) = _
      omega
    · have h : count-i = (count-(i+1))+1 := by omega
      change event m (base+i) :: FiniteScalarBatch.bursts ys = _
      rw [bursts,h,List.range'_succ,List.map_cons]
    · intro e he
      simp only [List.cons_append,List.nil_append,List.mem_cons] at he
      rcases he with rfl | rfl | rfl | rfl | h
      all_goals first | exact ⟨rfl,rfl⟩ | exact clean _ h
    · intro fs z mz r
      obtain ⟨gs,b,mb,zs,rfl,step,tailRun⟩ := while_next r guard
      obtain ⟨rfl,rfl,rfl⟩ := unique _ _ _ step
      obtain ⟨rfl,rfl,rfl⟩ := only _ _ _ tailRun
      exact ⟨rfl,rfl,rfl⟩
termination_by count-i

/-- All returning runs have the same trace, terminal bank, and original memory.
Their ordered bursts call routine one on exactly the stored local scalar words.
The charge is at most ten setup ticks, five ticks per word, and one final guard. -/
theorem run {base count : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (frame : (pub 0).val+71 < 2^w)
    (num : (m ((pub 0).val+46)).val=count) (ptr : (m ((pub 0).val+71)).val=base)
    (space : base+count ≤ 2^w)
    (scalar : ∀ i<count, ∀ bs, mac 1 [m (base+i)] bs = if bs.isEmpty then some .plus else none) :
    ∃ es t, Runs pub mac code s m es t m ∧ traceCost es ≤ setup.slots+5*count+1 ∧
      FiniteScalarBatch.bursts es = (List.range count).map (fun i => event m (base+i)) ∧
      (∀ e ∈ es, e.choices=[] ∧ e.sign=.plus) ∧
      ∀ fs z mz, Runs pub mac code s m fs z mz → fs=es ∧ z=t ∧ mz=m := by
  obtain ⟨gs,u,first,setupCost,ready⟩ := setup_run (mac:=mac) s m frame num ptr
  obtain ⟨ys,t,rest,cost,bursts,clean,only⟩ := loop (pub:=pub) m space scalar 0 (Nat.zero_le _) u ready
  refine ⟨_,t,first.seq rest,?_,?_,?_,?_⟩
  · rw [show traceCost (gs++ys) = traceCost gs+traceCost ys from VPVNP.RAMBuckets.cost_append ..]
    omega
  · have empty := OAI.Computability.BorderVNP.RoutingISA.FiniteScalarBatch.noBursts first (by decide)
    change FiniteScalarBatch.bursts (gs++ys) = _
    rw [show FiniteScalarBatch.bursts (gs++ys) = FiniteScalarBatch.bursts gs++FiniteScalarBatch.bursts ys from List.filter_append ..,
      empty,List.nil_append,bursts]
    simp [List.range_eq_range']
  · exact fun e h => (List.mem_append.mp h).elim (first.unsigned_events (by decide) e) (clean e)
  · intro fs z mz r
    obtain ⟨v,mv,ts,ss,rfl,init,last⟩ := Runs.seq_iff.mp r
    obtain ⟨rfl,rfl,rfl⟩ := first.unique_of_deterministic (by decide) init
    obtain ⟨rfl,rfl,rfl⟩ := only _ _ _ last
    exact ⟨rfl,rfl,rfl⟩

/-- Every native instruction of the scan respects a cap of one extra word. -/
theorem burst_bound {m : Memory w} {base count : ℕ} {es : List (TeamRAM.Event w)}
    (calls : FiniteScalarBatch.bursts es = (List.range count).map (fun i => event m (base+i))) :
    ∀ e ∈ es, e.action.extra ≤ 1 := by
  intro e he
  cases ha : e.action with
  | ordinary => exact Nat.zero_le 1
  | burst a n =>
    have h : e ∈ FiniteScalarBatch.bursts es :=
      List.mem_filter.mpr ⟨he,by simp [FiniteScalarBatch.isBurst,ha]⟩
    rw [calls] at h
    obtain ⟨i,_,hi⟩ := List.mem_map.mp h
    rw [← hi] at ha
    cases ha
    exact le_rfl

end FiniteEvaluator.CubeScan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteProfileArena
section
/-! # Contiguous wide startup allocation for the finite-field history reader

The finite bootstrap copies the entire serialized preamble and its 81 extension words.
One processor can hold multiple copied bits. The pin banks follow the copied exterior
header and the guarded history interpreter starts above both banks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.ProfileArena

open VPVNP BurstRAM TeamContraction ProcessorSlots Routing RoutingISA RoutingISA.Pins
open GeometryAdvice PackedHistoryCircuit

variable {R r t d link inner n W : ℕ} {Edge : Type}
variable (G : Wiring R r t d link inner n Edge) (L : WireLayout (R+1) r link)

/-- Physical layout of the input, scalar frame, wide dense copy, common header and pin banks. -/
def arena (pre : List (Word W)) : StartupArena :=
  ⟨R+1,r,G.program.length+t,link,L.header,(pre.length+81)*W⟩

/-- Bootstrap stripe descriptor pointing into the dense copy immediately after the frame. -/
def advice (A : StartupArena) (start : ℕ) : AdviceLayout := ⟨start,A.copied,A.dense⟩

variable (pre : List (Word W)) (ext : Fin 81 → Word W) (ref : Fin d → Bool)
local notation "A" => arena G L pre
local notation "lit" => G.program.length+t

/-- The exact scalar tuple read by the finite field program. The finite reference base
is the start of the preamble. -/
def operands (start : ℕ) (u : Fin (R+1)) : PacketOperands :=
  operandsAtSite G u (A).ibase (A).hbase (A).dense (A).frame L.header (A).broadcastBase
    (advice A start) (⟨pre,ext,ref⟩ : ReferencePacket W d)

/-- Static checks for the physical boot, copied profile, and pin sweep. -/
structure Placed (B : PacketOperands) (reserve stop : ℕ) : Prop where
  scalar : B.Fits W
  broadcast : B.broadcast.Fits W B.frameBase
  count : B.advice.count = (pre.length+81)*W
  bootRoom : B.advice.offset + FiniteBoot.width B.advice.count r ≤ B.layout.literal
  extension : ExtendedFrame.Fits W B.frameBase B.advice.dst pre.length
  frameEnd : B.frameBase+112 ≤ B.broadcastBase
  profileEnd : B.broadcastBase+1+reserve ≤ (A).next
  stopFits : stop < 2^W
  inputClear : PinClear B.layout 0 (B.layout.processors*B.layout.stride)
  frameClear : PinClear B.layout B.frameBase 112
  headerClear : PinClear B.layout B.broadcastBase B.header
  pinWidth : B.layout.width ≤ B.layout.count
  loopFit : LoopFits W B.layout

set_option maxRecDepth 3000 in
/-- All addresses and scalar operands follow from a single upper address ceiling.
The bound on the bootstrap copy is its rounded width in the real literal. -/
theorem placed (start reserve stop : ℕ) (u : Fin (R+1)) (header : 1+reserve ≤ L.header)
    (boot : start+FiniteBoot.width (A).copied r ≤ lit) (pins : d ≤ r*lit)
    (below : (A).next ≤ stop) (ceiling : stop < 2^W) :
    Placed G L pre (operands G L pre ext ref start u) reserve stop := by
  let B := operands G L pre ext ref start u
  have three := L.three
  let edge : Routing.Block (R+1) := ⟨(⟨0,by omega⟩,⟨1,by omega⟩),Nat.zero_lt_one⟩
  have blockFit : L.header ≤ link*r := by have := L.fits edge; rw [Nat.mul_comm]; omega
  have positive : 0<L.header := by omega
  have procs : 0<r := Nat.pos_of_mul_pos_left (positive.trans_le blockFit)
  have peers : 0<link := Nat.pos_of_mul_pos_right (positive.trans_le blockFit)
  have litPos : 0<lit := by have : 0 < FiniteBoot.width (A).copied r := Nat.zero_lt_succ _; omega
  have large : (A).frame+112+(A).copied+L.header+2*(A).count < 2^W := by
    have last := below.trans_lt ceiling
    change (A).frame+112+(A).copied+L.header+(A).count+(A).count < 2^W at last
    omega
  have wordPos : 0<W := by
    by_contra! hz
    have zero : W=0 := by omega
    have wall : 112 < 2^W := by omega
    rw [zero,pow_zero] at wall
    omega
  have copied : (A).copied = (pre.length+81)*W := rfl
  have entries : pre.length ≤ (A).copied := copied ▸ (Nat.le_add_right pre.length 81).trans (Nat.le_mul_of_pos_right _ wordPos)
  have stride : B.layout.stride = (A).stride := by change lit+R*link+lit = 2*lit+((R+1)-1)*link; simp; omega
  have frame : B.layout.processors*B.layout.stride = (A).frame := by rw [stride]; rfl
  have strideLe : (A).stride ≤ (A).frame := Nat.le_mul_of_pos_left _ procs
  have litLe : lit ≤ (A).stride := by change lit ≤ 2*lit+((R+1)-1)*link; omega
  have teamLe : R+1 ≤ (A).stride := by
    have := Nat.le_mul_of_pos_right R peers
    change R+1 ≤ 2*lit+((R+1)-1)*link; simp; omega
  have linkLe : link ≤ (A).stride := by
    have := Nat.le_mul_of_pos_left link (by omega : 0<R)
    change link ≤ 2*lit+((R+1)-1)*link; simp; omega
  have processors : r ≤ (A).count := Nat.le_mul_of_pos_right _ litPos
  have pin : d ≤ (A).count := pins
  have ib : (A).ibase = (A).frame+112+(A).copied+L.header := rfl
  have hb : (A).hbase = (A).ibase+(A).count := rfl
  have next : (A).next = (A).hbase+(A).count := rfl
  have broad : (A).broadcastBase = (A).frame+112+(A).copied := rfl
  change Placed G L pre B reserve stop
  refine ⟨?_,?_,rfl,boot,?_,?_,?_,ceiling,?_,?_,?_,pin,?_⟩
  · intro x hx
    change x ∈ [(A).frame,u.val,R+1,r,lit,link,L.header,(A).ibase,(A).hbase,d,(A).dense,(A).broadcastBase,
      start,(A).copied,(A).dense,pre.length,W] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    have own := u.isLt
    have hw : W<2^W := Nat.lt_two_pow_self
    have dense : (A).dense=(A).frame+112 := rfl
    rcases hx with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq <;> subst x <;> omega
  · exact ⟨three,u.isLt,procs,peers,positive,blockFit,le_rfl,
      by change (A).frame+31 ≤ (A).broadcastBase; omega,
      by change (A).broadcastBase+L.header < 2^W; omega⟩
  · refine ⟨by change (A).frame+112 < 2^W; omega,le_rfl,?_⟩
    change (A).frame+112+pre.length*W+81*W < 2^W
    have : pre.length*W+81*W=(A).copied := by rw [copied,Nat.add_mul]
    omega
  · change (A).frame+112 ≤ (A).broadcastBase; omega
  · change (A).broadcastBase+1+reserve ≤ (A).next; omega
  · unfold PinClear
    rw [frame]
    exact ⟨Or.inl (by change 0+(A).frame ≤ (A).ibase; omega),Or.inl (by change 0+(A).frame ≤ (A).hbase; omega)⟩
  · exact ⟨Or.inl (by change (A).frame+112 ≤ (A).ibase; omega),Or.inl (by change (A).frame+112 ≤ (A).hbase; omega)⟩
  · exact ⟨Or.inl (by change (A).broadcastBase+L.header ≤ (A).ibase; omega),
      Or.inl (by change (A).broadcastBase+L.header ≤ (A).hbase; omega)⟩
  · refine ⟨litPos,fun i hi => (livePinAddress_lt B.layout hi).trans_le ?_,?_,?_⟩
    · rw [frame]; omega
    · intro i hi; change i<(A).count at hi; change (A).ibase+i < 2^W; omega
    · intro i hi _; change i<(A).count at hi; change (A).hbase+i < 2^W; omega

/-- The two actual serialized stripes and the data half-tail occupy disjoint ranges in
the field literal. The geometry width uses the true packet bit count. -/
theorem stripes (D : Packing.Directory.Layout) (start free reserve k o b : ℕ) (u : Fin (R+1))
    (hr : 1≤r) (size : start+free=D.literal) (litEq : D.literal=lit)
    (boot : start+FiniteBoot.width (A).copied r ≤ lit/4)
    (geometry : lit/4+GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve k o b*W) r ≤ lit-lit/2) :
    let ell := GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve k o b*W) r
    let f := (operands G L pre ext ref start u).broadcast
    JointRoom D start free (FiniteBoot.bootStripe (advice A start) f (pre.length+81))
      (Allocation.stripe (A).next reserve k o b (lit/4) ell) ∧
      0<ell ∧ lit/4+ell≤lit ∧ GeometryOutput.packetCount reserve k o b*W ≤ r*ell := by
  intro ell f
  refine ⟨⟨size,le_rfl,boot,?_⟩,Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..),?_,
    GeometryAdviceRate.stripe_capacity _ hr⟩
  · rw [litEq]; exact geometry
  · exact geometry.trans (Nat.sub_le ..)

end FiniteDiagonal.ProfileArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryGeometryInput
section
/-! # Geometry operands obtained from the booted site and the copied physical header

The public queries begin immediately after the mode bit. The circuit program comes from the
second literal stripe, and the remaining operand words come from the extension of the chosen
reader packet. This connects the actual startup memory to the multi-output circuit evaluator.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader
open GeometryAdvice GeometryFrameEncoding DiagonalResidueRAM

/-- Physical word addresses of the varying public profile pins. -/
def profileSources (f : BroadcastFrame) {reserve : ℕ} (i : Fin reserve) := f.dst+1+i.val

private theorem installed_resident {w : ℕ} (m : Memory w) (base : ℕ) (fs : Fin 81 → Word w)
    (fields : ∀ i, m (base+31+i.val) = fs i) : ExtendedFrame.installed m base fs = m := by
  funext addr
  by_cases h : base+31 ≤ addr ∧ addr < base+112
  · let i : Fin 81 := ⟨addr-(base+31),by omega⟩
    have eq : base+31+i.val = addr := by dsimp [i]; omega
    rw [← eq,ExtendedFrame.installed_at,fields]
  · exact ExtendedFrame.installed_outside m base fs addr (by omega)

/-- The ordinary boot layout and the public stripe reader use the same physical processor
count, literal width, and distance between successive processors. -/
theorem packet_dimensions {L : Pins.Layout} {f : BroadcastFrame} {A : AdviceLayout} {k w : ℕ}
    {pub : Arg → ℕ} {mem : ℕ → ℕ} (h : PacketFrame L f A k w pub mem) :
    L.processors = f.processors ∧ L.literal = f.literal ∧ L.stride = f.stride := by
  obtain ⟨_,teams,procs,literal,link,_,_⟩ := h.broadcast
  refine ⟨h.pins.processors.symm.trans procs,h.pins.literal.symm.trans literal,?_⟩
  rw [Pins.Layout.stride,Pins.Layout.offset,← h.pins.literal,literal,← h.pins.teams,teams,← h.pins.link,link,
    BroadcastFrame.stride]; omega

/-- The copied evaluation prefix and jointly programmed literal supply all the native
geometry inputs on their actual addresses. The geometry can use arbitrary initialized
or uninitialized values in all of its scratch regions. -/
theorem profile_geometry_input {w reserve o b d teams tallyDim : ℕ} {L : Pins.Layout}
    (P : Pins.ProcessorFields L) (f : BroadcastFrame) (A : AdviceLayout) (rp : ReferencePacket w d)
    (pub : Arg → Word w) (m : Memory w) (word : Fin reserve → Bool)
    (declarations : List Bool) (tally extra : ℕ) (claims : Fin teams → Fin tallyDim → ℕ)
    (post : ProfileOperands P f A rp pub (padded (evaluation (List.ofFn word++declarations) tally claims) extra) m)
    (D : Packing.Directory.Layout) (head free team : ℕ) (boot : Stripe) (bootBits : List Bool)
    (strings : Fin D.entries → Fin D.description → Bool) (t : Table (Fin reserve ⊕ Fin 0) o b)
    (fresh off ell : ℕ) (old : Fin 81 → Word w) (fit : f.Fits w (pub 0).val) :
    let st := Allocation.stripe fresh reserve t.size o b off ell
    let dest := Allocation.output fresh reserve t.size o b w
    let packed := Allocation.packed fresh reserve t.size o b w
    let src := profileSources (reserve := reserve) f
    let bits := serialized (packet (w := w) fresh packed t src)
    let fs := Allocation.fields old fresh reserve t.size o b off ell
    JointImage D head free boot st bootBits bits strings team P → rp.extension = fs →
    (pub 0).val+112 ≤ f.dst → f.dst+1+reserve ≤ fresh → b ≤ w → 0 < ell →
    off+ell ≤ f.literal → GeometryOutput.packetCount reserve t.size o b*w ≤ f.processors*ell →
    Allocation.stop fresh reserve t.size o b w < 2^w →
    st.Fits f w (pub 0).val ∧ GeometryOutput.Placement pub dest fresh packed st.dense src t ∧
      PhysicalInput pub m f st L P dest fresh packed src t word := by
  intro st dest packed src bits fs image ext past before width positive literal cap room
  have dims := packet_dimensions post.frame
  have clear (i : Fin reserve) : (pub 0).val+112 ≤ src i := by change _ ≤ f.dst+1+i.val; omega
  have srcBefore (i : Fin reserve) : src i < fresh := by have := i.isLt; change f.dst+1+i.val < _; omega
  have frame : (pub 0).val+112 ≤ fresh := by omega
  have stripe := Allocation.stripe_fits pub fresh off ell f t frame positive literal cap room
  have place := Allocation.placement pub fresh t src frame srcBefore width room
  have keep := image.stripe_install_eq false st bits (by simp) positive (by
    dsimp only [bits]; rw [serialized_length,packet_length,dims.1]; exact cap)
  have fields (i : Fin 81) : m ((pub 0).val+31+i.val) = fs i := (post.extension i).trans (congrFun ext i)
  have fixed := installed_resident m (pub 0).val fs fields
  have litword : f.literal < 2^w := post.frame.broadcast.2.2.2.1 ▸ (m ((pub 0).val+3)).isLt
  have read (i : Fin reserve) : m (src i) = wordBit w (word i) :=
    profile_word_at_padded word declarations claims post.header i
  have h := Allocation.physicalInput pub m old fresh off ell f L P src t word dims post.frame.broadcast fit
    srcBefore (fun i => Or.inr (clear i)) read (by omega) (by omega) room
  have input : (st.install P bits).ContainsInput m := keep.symm ▸ post.input
  exact ⟨stripe,place,fixed ▸ h input⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryGeometryExecute
section
/-! # Executing the guarded history and its public row emitter on the real geometry table

The program's active inputs are the profile words delivered by the common header. A returning
trace produces the emitter's actual rows. Every unassigned profile suffix bit and the recursive
validity flag are checked by the gate interpreter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction ProcessorSlots JointHeader GeometryAdvice GeometryFrameEncoding
open VerifierNetwork DiagonalResidueRAM

/-- A successful geometry trace, with its address readback, full clock, untouched lower
memory, and unique sequence of physical choices. -/
structure GeometryReturn {w o : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (bank : Bank w) (m : Memory w) (fresh dest clock : ℕ) (output : Fin o → ℕ)
    (trace : List (TeamRAM.Event w)) (after : Bank w) (result : Memory w) : Prop where
  /-- Full fixed native table execution. -/
  run : Runs pub mac reconstruct bank m trace after result
  /-- True ordinary ticks, including stripe delivery and output-word packing. -/
  time : traceCost trace ≤ clock
  /-- Each output address holds the integer value of the selected frame bits. -/
  words : ∀ i, readings result (dest+i.val) = output i
  /-- All earlier allocated words survive. -/
  preserved : ∀ a < fresh, result a = m a
  /-- Ordinary one-tick events with no local choices and total sign positive. -/
  effects : traceCost trace = trace.length ∧ signedWeight trace = 1 ∧ trace.flatMap TeamRAM.Event.choices = []
  /-- The interpreter's chronological trace and its per-event choice lists are unique. -/
  unique : ∀ bits fs, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,bank⟩ m bits = some fs ↔
    fs = trace ∧ bits = trace.map TeamRAM.Event.choices

variable {σ S V : Type*} [Fintype σ] [Fintype S] [Fintype V]
variable {active reserve o b w : ℕ}

/-- The shared geometry input table, selected once before any profile word is received. -/
noncomputable def geometryTable (history : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active)
    (fit : active ≤ reserve) (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : σ → Bool) :=
  GeometryFrameEncoding.compile (exportRows history order fit emit) (profilePins x)

/-- Word array produced by the original row emitter on the true terminal state and all the
physical public pins. -/
noncomputable def emittedWords (history : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active)
    (fit : active ≤ reserve) (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : σ → Bool)
    (word : Fin reserve → Bool) (i : Fin o) : ℕ :=
  ParseBatchSort.value (fun j => emit.eval (Sum.elim (Sum.elim x word)
    (fun v => history.eval (Sum.elim x (readProfile order fit word)) (.inl v))) (i,j))

set_option maxRecDepth 4000 in
/-- Actual public execution iff the active history is valid and all reserved tail words are
zero. The caller's inputs are exactly the boot result and the jointly assigned literal from
its chosen reader site. No populated circuit valuation or decoded table is supplied. -/
theorem checked_geometry_runs {d teams tallyDim : ℕ} {L : Pins.Layout}
    (history : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active) (fit : active ≤ reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : σ → Bool)
    (P : Pins.ProcessorFields L) (f : BroadcastFrame) (A : AdviceLayout) (rp : ReferencePacket w d)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) (m : Memory w)
    (word : Fin reserve → Bool) (declarations : List Bool) (tally extra : ℕ) (claims : Fin teams → Fin tallyDim → ℕ)
    (post : ProfileOperands P f A rp pub (padded (evaluation (List.ofFn word++declarations) tally claims) extra) m)
    (D : Packing.Directory.Layout) (head free team : ℕ) (boot : Stripe) (bootBits : List Bool)
    (strings : Fin D.entries → Fin D.description → Bool) (fresh off ell : ℕ) (old : Fin 81 → Word w)
    (froom : f.Fits w (pub 0).val) :
    let t := geometryTable history order fit emit x
    let st := Allocation.stripe fresh reserve t.size o b off ell
    let packed := Allocation.packed fresh reserve t.size o b w
    let bits := serialized (packet (w := w) fresh packed t (profileSources f))
    let fs := Allocation.fields old fresh reserve t.size o b off ell
    let ok := validProfile order fit (fun g => history.eval (Sum.elim x g) (.inr ()) = true) word
    JointImage D head free boot st bootBits bits strings team P → rp.extension = fs →
    (pub 0).val+112 ≤ f.dst → f.dst+1+reserve ≤ fresh → b ≤ w → 0 < ell →
    off+ell ≤ f.literal → GeometryOutput.packetCount reserve t.size o b*w ≤ f.processors*ell →
    Allocation.stop fresh reserve t.size o b w < 2^w →
      ((∃ es guesses, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,bank⟩ m guesses = some es) ↔ ok) ∧
      (ok → ∃ es after result, GeometryReturn pub mac bank m fresh (Allocation.dest fresh reserve t.size o b)
        (GeometryAdviceRate.ticks t.size reserve o b w) (emittedWords history order fit emit x word) es after result) := by
  intro t st packed bits fs ok im ext hp hs bw hw lit cap room
  let l := Allocation.output fresh reserve t.size o b w
  let src := profileSources (reserve := reserve) f
  let g := exportRows history order fit emit
  let pins := profilePins (reserve := reserve) x
  let val := Sum.elim x word
  obtain ⟨space,place,input⟩ := profile_geometry_input P f A rp pub m word declarations tally extra claims post
    D head free team boot bootBits strings t fresh off ell old froom im ext hp hs bw hw lit cap room
  have result := frame_execute pub mac bank m f st L P l fresh packed src g pins word froom space place input
  rw [show (fun i => (pins i).elim (Sum.elim word Fin.elim0) id) = val from profilePins_eval x word] at result
  have guard := exportRows_valid history order fit emit x word
  refine ⟨result.1.trans guard,fun valid => ?_⟩
  have hv : g.eval val (.inr ()) = true := guard.mpr valid
  obtain ⟨es,after,out,run,time,words,uniq⟩ := result.2 hv
  have passing : GeometryOutput.validBit t (Sum.elim word Fin.elim0) = true :=
    (GeometryOutput.compiled_valid g pins _).trans ((profilePins_eval x word).symm ▸ hv)
  obtain ⟨ds,z,other,run',_,choices,image⟩ := reconstruct_runs pub mac bank m f st L P l fresh packed src t word
    froom space place input passing
  obtain rfl := ((uniq _ ds).mp run'.execute).1
  obtain ⟨_,rfl,rfl⟩ := run.eq_of_shared_events run' (tail := []) (tail' := []) rfl
  have plain := plain_return reconstruct (by decide) run
  refine ⟨_,_,_,run,time,?_,?_,⟨plain.1,plain.2,choices⟩,uniq⟩
  · intro i
    have eq : (fun j => g.eval val (.inl (i,j))) = _ := funext (fun j => exportRows_bit history order fit emit x word (i,j))
    change (out (l.dest+i.val)).val = _
    rw [words i,eq]
    exact word_val w _ ((ParseBatchSort.value_lt _).trans_le (Nat.pow_le_pow_right (by decide) bw))
  · intro addr h
    have below : addr < l.temp ∧ addr < l.dest ∧ addr < packed ∧ addr < st.dense := by
      dsimp [l,packed,st,Allocation.output,Allocation.packed,Allocation.dense,Allocation.dest,Allocation.temp,Allocation.stripe]; omega
    exact (image.outside addr (Or.inl h) (Or.inl below.2.2.1) (Or.inl below.1) (Or.inl below.2.1)).trans
      (st.image_outside m (Or.inl below.2.2.2))

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryGeometryRate
section
/-! # The copied profile, its physical row outputs and all five scratch regions

The charged gate list includes the true history circuit, the sparse emitter and the test
of the unused broadcast bits. The same uniform polylogarithmic bound that pays for the
native reader pays for the complete address reservation above the chosen startup arena.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM VerifierNetwork TeamContraction TeamScales GeometryAdvice GeometryAdviceRate Filter

/-- When native words and output fields are nonempty, four copies of the literal packet bit
length pay for every scratch word from the first gate valuation to the final end sentinel. -/
theorem geometry_stop_packet (fresh u k o b w : ℕ) (hb : 1 ≤ b) (hw : 1 ≤ w) :
    Allocation.stop fresh u k o b w ≤ fresh + 4*(packetWords k u o b*w) := by
  have outputs : o ≤ o*b := Nat.le_mul_of_pos_right _ hb
  have copies : packetWords k u o b ≤ packetWords k u o b*w := Nat.le_mul_of_pos_right _ hw
  unfold Allocation.stop Allocation.packed Allocation.dense Allocation.dest Allocation.temp GeometryOutput.packetCount
  unfold packetWords at copies ⊢; omega

/-- A geometry charge below the rounded physical clock uses at most one further batch of
`r*n` memory addresses, uniformly in the public circuit and number of processors. -/
theorem eventually_geometry_addresses {γ : ℝ} (gap : γ < 1) : ∀ᶠ n : ℕ in atTop,
    ∀ (r fresh k u o b W : ℕ), 1 ≤ b → 1 ≤ W →
    ticks k u o b W+packetWords k u o b*W ≤ r*width n γ →
    Allocation.stop fresh u k o b W ≤ fresh+r*n := by
  filter_upwards [eventually_rpow_gap gap 4] with n bound
  intro r fresh k u o b W hb hw charged
  have floor : (width n γ : ℝ) ≤ (n : ℝ)^γ := Nat.floor_le (by positivity)
  have scale : 4*width n γ ≤ n := by
    apply (Nat.cast_le (α := ℝ)).mp
    simp only [Nat.cast_mul,Nat.cast_ofNat,Real.rpow_one] at bound ⊢
    exact (mul_le_mul_of_nonneg_left floor (by norm_num : (0:ℝ) ≤ 4)).trans bound
  calc
    _ ≤ fresh+4*(packetWords k u o b*W) := geometry_stop_packet fresh u k o b W hb hw
    _ ≤ fresh+4*(r*width n γ) := by omega
    _ = fresh+r*(4*width n γ) := by ring
    _ ≤ _ := by gcongr


/-- Reserve the demand directory before the first geometry valuation. Its half of the
`r*n` allowance and the rounded geometry packet fit in the same native address interval. -/
theorem eventually_reserved_geometry {γ : ℝ} (gap : γ < 1) : ∀ᶠ n : ℕ in atTop,
    ∀ (r base reserve k u o b W : ℕ), 2*reserve ≤ r*n → 1 ≤ b → 1 ≤ W →
    packetWords k u o b*W ≤ r*width n γ → Allocation.stop (base+reserve) u k o b W ≤ base+r*n := by
  filter_upwards [eventually_rpow_gap gap 8] with n bound
  intro r base reserve k u o b W reserved hb hw charge
  have floor : (width n γ : ℝ) ≤ (n : ℝ)^γ := Nat.floor_le (by positivity)
  have scale : 8*width n γ ≤ n := by
    apply (Nat.cast_le (α := ℝ)).mp
    simp only [Nat.cast_mul,Nat.cast_ofNat,Real.rpow_one] at bound ⊢
    exact (mul_le_mul_of_nonneg_left floor (by norm_num : (0:ℝ) ≤ 8)).trans bound
  have half : 8*(packetWords k u o b*W) ≤ r*n := calc
    _ ≤ 8*(r*width n γ) := Nat.mul_le_mul_left _ charge
    _ = r*(8*width n γ) := by ring
    _ ≤ _ := Nat.mul_le_mul_left r scale
  have stop := geometry_stop_packet (base+reserve) u k o b W hb hw
  omega

/-- The actual compiled profile table fits its public stripe and the free memory above
startup, while all interpreted gate, bit and output passes are charged at the 0.95 exponent.
The charge counts the concrete Boolean gates and all physical input and output bits. -/
theorem eventually_profile_geometry (D E : ℕ) {α : ℝ} (hα : (95/100:ℝ) < 1-α/3) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      ∀ (p : UniversalMachine.Program) (args regs : ℕ), ∀ᶠ n : ℕ in atTop,
      ∀ {X Y V : Type*} [Fintype X] [Fintype Y] [Fintype V], ∀ {active reserve o b : ℕ} (r W fresh : ℕ)
      (history : Frame (X ⊕ Y) (V ⊕ Unit)) (order : Y ≃ Fin active) (fit : active ≤ reserve)
      (emit : Frame ((X ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : X → Bool),
      1 ≤ r → (r:ℝ) ≤ 2^((n:ℝ)^ω) → 1 ≤ b → 1 ≤ W →
      ((history.size+emit.size+3*(reserve-active)+3+reserve+o*b : ℕ):ℝ) ≤
        A*r*(n:ℝ)^(93/100:ℝ)*(logWidth r n:ℝ)^D → (W:ℝ) ≤ B*(logWidth r n:ℝ)^E →
      let t := geometryTable history order fit emit x
      let bits := packetWords t.size reserve o b*W
      ticks t.size reserve o b W+bits ≤ r*width n (95/100:ℝ) ∧
      Allocation.stop fresh reserve t.size o b W ≤ fresh+r*n ∧
      entryLiteral p (W+1) n (ProcessorSlots.prefixCapacity r args regs W n+1) < literal α n/4 ∧
      bits ≤ r*stripeWidth bits r ∧ stripeWidth bits r ≤ literal α n/8 ∧
      literal α n/4+stripeWidth bits r ≤ literal α n-literal α n/2 := by
  obtain ⟨ω,hω,budget⟩ := eventually_fits D E hα
  refine ⟨ω,hω,fun A B hA hB p args regs => ?_⟩
  filter_upwards [budget A B hA hB p args regs,eventually_geometry_addresses (by norm_num : (95/100:ℝ)<1)] with n pay room
  intro X Y V _ _ _ active reserve o b r W fresh history order fit emit x hr small hb hw size word t bits
  have charge := pay r (history.size+emit.size+3*(reserve-active)+3) t.size reserve o b W hr small hb
    (exportRows_size history order fit emit x) size word
  exact ⟨charge.1,room r fresh t.size reserve o b W hb hw charge.1,charge.2⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryPinGeometry
section
/-! # Every substituted pin choice reaches the geometry table with its real copied profile

The native evaluation branch performs its finite pin guess before interpreting the history.
All its returns are indexed by the actual guessed bits. The geometry trace following any such
return is unique if its public history is valid and is absent otherwise.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction ProcessorSlots JointHeader GeometryAdvice GeometryFrameEncoding VerifierNetwork

/-- The setup words and pointer bounds for the history circuit's actual physical installation.
These depend on the public circuit and fixed allocation, independently of the trial profile. -/
structure ProfileAllocation {reserve o b w d : ℕ} {L : Pins.Layout} (P : Pins.ProcessorFields L)
    (f : BroadcastFrame) (rp : ReferencePacket w d) (pub : Arg → Word w)
    (D : Packing.Directory.Layout) (head free team : ℕ) (boot : Stripe) (bootBits : List Bool)
    (strings : Fin D.entries → Fin D.description → Bool) (t : Table (Fin reserve ⊕ Fin 0) o b)
    (fresh off ell : ℕ) (old : Fin 81 → Word w) : Prop where
  /-- The input processors hold the actual serialized geometry packet and private site strings. -/
  image : JointImage D head free boot (Allocation.stripe fresh reserve t.size o b off ell) bootBits
    (serialized (packet (w := w) fresh (Allocation.packed fresh reserve t.size o b w) t (profileSources f))) strings team P
  /-- The chosen reference packet carries the physical geometry operands. -/
  extension : rp.extension = Allocation.fields old fresh reserve t.size o b off ell
  /-- Logical broadcast and processor input ranges fit the machine word. -/
  broadcast : f.Fits w (pub 0).val
  /-- The copied header follows all ordinary and extended frame fields. -/
  headerAfter : (pub 0).val+112 ≤ f.dst
  /-- The copied profile finishes before the five geometry working regions. -/
  profileEnd : f.dst+1+reserve ≤ fresh
  /-- An emitted word fits. -/
  width : b ≤ w
  /-- The deinterleaver uses positive width. -/
  positive : 0 < ell
  /-- The physical stripe fits each literal. -/
  literal : off+ell ≤ f.literal
  /-- The serialized geometry packet fits all stripes. -/
  capacity : GeometryOutput.packetCount reserve t.size o b*w ≤ f.processors*ell
  /-- The last allocated geometry word and its sentinel fit. -/
  stop : Allocation.stop fresh reserve t.size o b w < 2^w

variable {σ S V : Type*} [Fintype σ] [Fintype S] [Fintype V] {active reserve o b w : ℕ}

/-- All the native index-guess returns, with the exact geometry acceptance criterion,
complete trace and public words after each one. -/
theorem pin_geometry_runs {d teams tallyDim : ℕ} {L : Pins.Layout}
    (history : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active) (fit : active ≤ reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : σ → Bool)
    (P : Pins.ProcessorFields L) (f : BroadcastFrame) (A : AdviceLayout) (rp : ReferencePacket w d)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) (m : Memory w)
    (word : Fin reserve → Bool) (declarations : List Bool) (tally extra : ℕ) (claims : Fin teams → Fin tallyDim → ℕ)
    (post : ProfileOperands P f A rp pub (padded (evaluation (List.ofFn word++declarations) tally claims) extra) m)
    (D : Packing.Directory.Layout) (head free team : ℕ) (boot : Stripe) (bootBits : List Bool)
    (strings : Fin D.entries → Fin D.description → Bool) (fresh off ell : ℕ) (old : Fin 81 → Word w) :
    let t := geometryTable history order fit emit x
    let ok := validProfile order fit (fun g => history.eval (Sum.elim x g) (.inr ()) = true) word
    ProfileAllocation P f rp pub D head free team boot bootBits strings t fresh off ell old →
    PinClear L 0 P.header.length → PinClear L (pub 0).val 112 →
    PinClear L f.dst (padded (evaluation (List.ofFn word++declarations) tally claims) extra).length →
    L.width ≤ L.count → Pins.LoopFits w L →
    ∃ pins : (Fin L.guessWidth → Bool) ≃ Pins.Return pub mac bank m,
    (∀ g, (pins g).val.2.2 = Pins.preparedMemory L (Pins.extendGuess g) m L.count) ∧ ∀ g,
      let h := pins g
      h.val.1.flatMap TeamRAM.Event.choices = List.ofFn g ∧ traceCost h.val.1 ≤ pinSetup.slots + 17*L.count+1 ∧
      ((∃ es choices, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,h.val.2.1⟩ h.val.2.2 choices = some es) ↔ ok) ∧
      (ok → ∃ es after result, GeometryReturn pub mac h.val.2.1 h.val.2.2 fresh (Allocation.dest fresh reserve t.size o b)
        (GeometryAdviceRate.ticks t.size reserve o b w) (emittedWords history order fit emit x word) es after result) := by
  intro t ok alloc ci cf ch width loops
  obtain ⟨dims,lit,stride⟩ := packet_dimensions post.frame
  have ff := alloc.broadcast
  have fs := ff.frame
  have fe := ff.out
  have fn := ff.input
  have nt := ff.three
  have hp := ff.procs
  have hstr : L.stride < 2^w := by rw [stride]; have := Nat.le_mul_of_pos_left f.stride hp; omega
  have ht : 0 < L.teams := by
    have he := post.frame.pins.teams.symm.trans post.frame.broadcast.2.1; omega
  have hc : L.count < 2^w := by
    change L.processors*L.literal < 2^w
    have lb : f.literal ≤ f.stride := by unfold BroadcastFrame.stride; omega
    rw [dims,lit]; exact (Nat.mul_le_mul_left _ lb).trans_lt (by omega)
  obtain ⟨pins,eff⟩ := Pins.preparePins_exact L pub mac m bank post.frame.pins (by change (pub 0).val+24 < _; omega)
    ht hstr hc width loops
  refine ⟨pins,fun g => (eff g).2.2.2.2,fun g => ?_⟩
  have h := eff g
  have copied := post.prepared (Pins.extendGuess g) ci cf ch
  rw [← h.2.2.2.2] at copied
  have run := checked_geometry_runs history order fit emit x P f A rp pub mac (pins g).val.2.1 (pins g).val.2.2
    word declarations tally extra claims copied D head free team boot bootBits strings fresh off ell old alloc.broadcast
    alloc.image alloc.extension alloc.headerAfter alloc.profileEnd alloc.width alloc.positive alloc.literal alloc.capacity alloc.stop
  exact ⟨h.1,h.2.1,run⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalFreePreparation
section
/-! # Recovering the one substituted index across all native team routes

The first team supplies the substitution choices. Every other team's
returned setup clamps its whole second field. The protected input range
survives geometry, directory compilation, data and pair writers, and
the native scheduler before being sent to its final grouped locations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing TeamContraction RoutingISA RoutingISA.Transmission RoutingISA.Pins
open VPVNP.BurstRAM
open scoped Classical

variable {R r t pins link inner n w : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (ib hb sb : Fin (R+1) → ℕ)
local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)

/-- Every actual returning family of pin initializers has one common
substitution, read from the lead team's true private choices. -/
theorem returned_substitution (pub : Fin (R+1) → Arg → Word w)
    (mac : Fin (R+1) → TeamOpcode.Macros w 8) (m : Fin (R+1) → Memory w)
    (s : Fin (R+1) → Bank w)
    (frame : ∀ u, Pins.Frame (PL u) (readings (pub u)) (readings (m u)))
    (frameFit : ∀ u, (pub u 0).val+24 < 2^w)
    (strideFit : ∀ u, (PL u).stride < 2^w) (countFit : ∀ u, (PL u).count < 2^w)
    (indexFit : pins ≤ r*(G.program.length+t)) (fits : ∀ u, LoopFits w (PL u))
    (separated : ∀ u, Separated (PL u)) (z : ∀ u, Pins.Return (pub u) (mac u) (s u) (m u)) :
    ∃ bits : Fin pins → Bool, (z 0).val.1.flatMap TeamRAM.Event.choices = List.ofFn bits ∧
      ∀ u, SubstitutionAt (PL u) (extendGuess bits) (z u).val.2.2 := by
  choose chosen choices image using fun u => substitution_of_return (PL u) (pub u) (mac u) (m u)
    (s u) (frame u) (frameFit u) (Nat.succ_pos _) (strideFit u) (countFit u) indexFit
    (fits u) (separated u) (z u) (z u).val.2.2 (fun _ _ => rfl)
  refine ⟨chosen 0,choices 0,?_⟩
  intro u
  by_cases hu : u = 0
  · subst u
    exact image 0
  · intro x hx
    have ha : ¬ (PL u).active x := fun ha => hu (Fin.ext ha.1)
    simpa only [ite_eq_right ha] using image u x hx

/-- Compiling the seven-word delivery directory protects the frozen index
strictly above the frame count and below the first emitted raw row. -/
theorem substitution_directory {P : Pins.Layout} {guess : ℕ → Bool} {m : Memory w}
    (h : SubstitutionAt P guess m) (frame base : ℕ) (rows : List Packing.Directory.Row)
    (low : frame+9 < P.ibase) (high : P.ibase+P.count ≤ base) :
    SubstitutionAt P guess (Packing.Directory.ISA.publish m frame base rows) := by
  intro x hx
  have start : P.ibase+x < base := by omega
  rw [Packing.Directory.ISA.publish,Function.update_of_ne (by omega : P.ibase+x ≠ frame+9)]
  rw [Packing.Directory.ISA.putWords_outside _ _ _ _ (Or.inl start)]
  exact h x hx

/-- The physical geometry interpreter also leaves the entire frozen pin
array in place when its allocated scratch starts above the pin frame. -/
theorem substitution_geometry {P : Pins.Layout} {guess : ℕ → Bool} {m after : Memory w}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s final : Bank w}
    {fresh dest clock o : ℕ} {out : Fin o → ℕ} {trace : List (TeamRAM.Event w)}
    (h : SubstitutionAt P guess m)
    (run : PackedHistoryCircuit.GeometryReturn pub mac s m fresh dest clock out trace final after)
    (upper : P.ibase+P.count ≤ fresh) : SubstitutionAt P guess after := by
  intro x hx
  rw [run.preserved _ (by omega)]
  exact h x hx

/-- Rewriting the private original-site placement changes only the slot
columns and per-cell counters. Frozen pins below both arrays survive. -/
theorem substitution_privatePlacement {P : Pins.Layout} {guess : ℕ → Bool} {m after : Memory w}
    (h : SubstitutionAt P guess m) (l : PrivatePlacement.Layout) {j : ℕ}
    (image : l.Image (readings m) j (readings after))
    (raw : P.ibase+P.count ≤ l.raw) (scratch : P.ibase+P.count ≤ l.scratch) :
    SubstitutionAt P guess after := by
  intro x hx
  apply Fin.ext
  have keep := image.outside (P.ibase+x) (fun k _ => by omega) (Or.inl (by omega))
  exact keep.trans (congrArg Fin.val (h x hx))

variable {G ib hb sb}
    {inputPin : Fin pins → Bool} {ext : Exterior R r link → Bool} {wire : Routing.WireLayout (R+1) r link}
    {V g entries desc : ℕ} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory w}
local notation "dir" => freeDirectory R r (G.program.length+t) link V g entries desc
local notation "Delivery" => ReturnedDelivery G inputPin ext wire dir pp lp owner origin stride H PL

/-- Actual shared-table emission and the scheduler image in the received
histories transport the frozen index to the memories used by the senders.
No byte equality at the receiving cell enters the numbered row formula. -/
theorem delivered_after_writers {I : Type*} (codec : PinCodec I pins) (delivery : Delivery)
    (hg : 0 < g) (room : r*(2*(G.program.length+t)+R*link) ≤ V*g)
    {bits : Fin pins → Bool} {i : I} (decoded : codec.decode bits = some i)
    (m : Fin (R+1) → Memory w) (sub : ∀ u, SubstitutionAt (PL u) (extendGuess bits) (m u))
    (emit : Fin (R+1) → DataWriter.Layout) (group : Fin (R+1) → Cube.SharedRows.Layout)
    (pub : Fin (R+1) → Arg → Word w)
    (shared : ∀ u, (group u).Emitted (readings (DataWriter.publish (emit u) (pub u) (m u))) (delivery.before u))
    (frame : ∀ u, (group u).frame = (pub u 0).val) (records : ∀ u, (group u).records = (emit u).output)
    (ordered : delivery.table.Ordered) (output : ∀ u, delivery.table.records = (emit u).output)
    (low : ∀ u, (pub u 0).val+13 < ib u) (high : ∀ u, ib u+(PL u).count ≤ (emit u).output)
    (z : FreePort R r (G.program.length+t)) :
    let a := freeLane hg room z
    receivedBank lp owner origin stride H a.1 a.2 = freeBits G (codec.encode i) z := by
  apply received_free_bank codec delivery hg room decoded _ z
  intro u
  exact (sub u).through_writers (emit u) (pub u) (shared u) (frame u) (records u)
    (delivery.image u) ordered (output u) (low u) (high u)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalFreeCanonical
section
/-! # The actual received free arguments on a fully assigned sewn path

A signed evaluation can use the same named input bank on every history
of a given raw substitution. The bijection leaves all assigned bits
in place and preserves the original cell factors and selected powers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing CellEntries TeamContraction RoutingISA RoutingISA.Transmission RoutingISA.Pins
open VPVNP.BurstRAM BorderVNP.Cube
open scoped Classical

variable {R r t pins link inner n w V g : ℕ} {Edge : Type} {G : Wiring R r t pins link inner n Edge}
    (hg : 0 < g) (room : r*(2*(G.program.length+t)+R*link) ≤ V*g)

/-- History-independent Boolean input, with zero on unused grouped lanes. -/
noncomputable def canonicalBank (bits : Fin pins → Bool) : Ports (fun _ : FreeBlock R V => g) :=
  fillFree hg room (freeBits G bits) fun _ => false

/-- The bank used in the numbered row reads the true literal and the raw
substitution at every live input lane. -/
theorem canonical_read (bits : Fin pins → Bool) (z : FreePort R r (G.program.length+t)) :
    let a := freeLane hg room z
    canonicalBank (G := G) hg room bits a.1 a.2 = freeBits G bits z :=
  fillFree_read hg room (freeBits G bits) (fun _ => false) z

variable {inputPin : Fin pins → Bool} {ext : Exterior R r link → Bool} {wire : Routing.WireLayout (R+1) r link}
    {entries desc : ℕ} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory w} {ib hb sb : Fin (R+1) → ℕ}
    (delivery : ReturnedDelivery G inputPin ext wire (freeDirectory R r (G.program.length+t) link V g entries desc)
      pp lp owner origin stride H (fun u => G.pinLayout u (ib u) (hb u) (sb u)))
    (bits : Fin pins → Bool)
    (subst : ∀ u, SubstitutionAt (G.pinLayout u (ib u) (hb u) (sb u)) (extendGuess bits) (H u).initial)

local notation "actual" => receivedBank (V := V) (g := g) lp owner origin stride H
local notation "fixedBank" => canonicalBank (G := G) hg room bits

include delivery subst in
/-- Every participating receiver buffer agrees with the fixed named input
bank on the coordinates used by the compressed box tables. -/
theorem received_used (z : FreePort R r (G.program.length+t)) :
    let a := freeLane hg room z
    actual a.1 a.2 = fixedBank a.1 a.2 :=
  (received_raw_bank delivery hg room bits subst z).trans (canonical_read hg room bits z).symm

variable {D B cn cd b ht K s : ℕ} {P Team Param Gadget : Type} [Fintype Team] [Fintype Param]
    {N : Network D P (fun _ => 1)} {physical : PublicPort R r (G.program.length+t) link ≃ P}
    (hosts : BlockHosts N physical g) (t0 : Tracked Team Param Gadget B N)
    (packet : PacketPlacement (D := D) (P := FreeBlock R V) (bits := fun _ => g) Team cn cd b ht K
      (hosts.bundle.freeGroups hosts.groupOwner))
    (pos : TableEntry cn b ht K s → Gadget)

/-- Each passing assignment on the actual local memories contributes one
assignment on the same dense history and canonical substituted inputs. -/
noncomputable def receivedPassingEquiv :
    packet.Passing (hosts.grouped hg room t0) actual pos ≃ packet.Passing (hosts.grouped hg room t0) fixedBank pos :=
  groupedPassingEquiv (N := hosts.bundle.layout) _ (freeLane hg room) hosts.groupOwner
    (hosts.groupAligned hg room) (hosts.bundle.tracked t0) actual fixedBank
    (received_used hg room delivery bits subst) packet pos

/-- The canonical assignment records the very same unary bits and all
the same local scalar multiplicities as the actual receiver assignment. -/
theorem receivedPassing_tally (a : packet.Passing (hosts.grouped hg room t0) actual pos) :
    packet.tally (hosts.grouped hg room t0) fixedBank pos
        (receivedPassingEquiv hg room delivery bits subst hosts t0 packet pos a) =
      packet.tally (hosts.grouped hg room t0) actual pos a :=
  grouped_passing_tally (N := hosts.bundle.layout) _ (freeLane hg room) hosts.groupOwner
    (hosts.groupAligned hg room) (hosts.bundle.tracked t0) actual fixedBank
    (received_used hg room delivery bits subst) packet pos a

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryGeometryPaths
section
/-! # Chronological returns of the real pin and profile prefix

On an invalid broadcast the whole prefix has no return. For a valid broadcast every pin choice
has exactly one continuation through the geometry evaluator, with the stated words and time.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA GeometryAdvice DiagonalResidueRAM
open RoutingISA.Evaluator

variable {w k o : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {bank : Bank w} {mem : Memory w}

/-- The complete prefix on the evaluation branch after the common header is selected. -/
def pinGeometry : Code := .seq preparePins reconstruct

private theorem GeometryReturn.eq_return {fresh dest clock : ℕ} {out : Fin o → ℕ} {es after result}
    (h : GeometryReturn pub mac bank mem fresh dest clock out es after result)
    (y : Returns reconstruct pub mac bank mem) : y.val = (es,after,result) := by
  have he : y.val.1 = es := ((h.unique _ _).mp y.property.execute).1
  obtain ⟨_,hr,hm⟩ := y.property.eq_of_shared_events h.run (tail := []) (tail' := []) (by simpa using he)
  exact Prod.ext he (Prod.ext hr hm)

/-- Complete chronological equivalence through the pin-preparation and geometry stages, with
bit choices preserved and the unchanged-lower-memory property measured relative to the pin
memory for the same real private choice. -/
theorem pinGeometry_paths (pins : (Fin k → Bool) ≃ Pins.Return pub mac bank mem)
    (ok : Prop) (fresh dest pinTime clock : ℕ) (out : Fin o → ℕ)
    (steps : ∀ g, let h := pins g
      h.val.1.flatMap TeamRAM.Event.choices = List.ofFn g ∧ traceCost h.val.1 ≤ pinTime ∧
      ((∃ es choices, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,h.val.2.1⟩ h.val.2.2 choices = some es) ↔ ok) ∧
      (ok → ∃ es after result, GeometryReturn pub mac h.val.2.1 h.val.2.2 fresh dest clock out es after result)) :
    (Nonempty (Returns pinGeometry pub mac bank mem) ↔ ok) ∧
      (ok → ∃ E : (Fin k → Bool) ≃ Returns pinGeometry pub mac bank mem, ∀ g,
        (E g).val.1.flatMap TeamRAM.Event.choices = List.ofFn g ∧ traceCost (E g).val.1 ≤ pinTime+clock ∧
        signedWeight (E g).val.1 = 1 ∧ (∀ i, readings (E g).val.2.2 (dest+i.val) = out i) ∧
        ∀ a < fresh, (E g).val.2.2 a = (pins g).val.2.2 a) := by
  classical
  let split := seqReturnEquiv preparePins reconstruct pub mac bank mem
  have accepted (y : Returns pinGeometry pub mac bank mem) : ok := by
    let z := split.symm y
    let g := pins.symm z.1
    have eq : pins g = z.1 := pins.apply_symm_apply _
    have test := (steps g).2.2.1
    rw [eq] at test
    exact test.mp ⟨z.2.val.1,_,z.2.property.execute⟩
  have build (pass : ok) : ∃ E : (Fin k → Bool) ≃ Returns pinGeometry pub mac bank mem, ∀ g,
        (E g).val.1.flatMap TeamRAM.Event.choices = List.ofFn g ∧ traceCost (E g).val.1 ≤ pinTime+clock ∧
        signedWeight (E g).val.1 = 1 ∧ (∀ i, readings (E g).val.2.2 (dest+i.val) = out i) ∧
        ∀ a < fresh, (E g).val.2.2 a = (pins g).val.2.2 a := by
    choose es b m h using fun g => (steps g).2.2.2 pass
    let extend (g : Fin k → Bool) : Returns pinGeometry pub mac bank mem :=
      split ⟨pins g,⟨(es g,b g,m g),(h g).run⟩⟩
    have inj : Function.Injective extend := by
      intro g j eq
      apply pins.injective
      exact congrArg Sigma.fst (split.injective eq)
    have sur : Function.Surjective extend := by
      intro y
      obtain ⟨⟨p,y'⟩,rfl⟩ := split.surjective y
      obtain ⟨g,rfl⟩ := pins.surjective p
      exact ⟨g,congrArg (fun u => split ⟨pins g,u⟩) (Subtype.ext ((h g).eq_return y').symm)⟩
    refine ⟨Equiv.ofBijective extend ⟨inj,sur⟩,fun g => ?_⟩
    have effect := (h g).effects
    have pp := Pins.preparePins_positive (pins g).property
    have plus : signedWeight (pins g).val.1 = 1 := by
      apply List.prod_eq_one
      simp only [List.mem_map]
      rintro _ ⟨a,ha,rfl⟩; simp [pp a ha,TeamRAM.Sign.value]
    change ((pins g).val.1++es g).flatMap TeamRAM.Event.choices = _ ∧ traceCost ((pins g).val.1++es g) ≤ _ ∧
      signedWeight ((pins g).val.1++es g) = 1 ∧ _
    rw [List.flatMap_append,(steps g).1,effect.2.2,List.append_nil,show traceCost ((pins g).val.1++es g) = _ from VPVNP.RAMBuckets.cost_append ..]
    refine ⟨rfl,Nat.add_le_add (steps g).2.1 (h g).time,?_,(h g).words,(h g).preserved⟩
    simpa only [signedWeight,List.map_append,List.prod_append,one_mul] using congrArg₂ (·*·) plus effect.2.1
  exact ⟨⟨fun ⟨y⟩ => accepted y,fun pass => ⟨(build pass).choose (fun _ => false)⟩⟩,build⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryReservedExecute
section
/-! # Executing a concretely supplied table at its reserved geometry addresses

The profile directory stores the supplied AND/NOT program. The public decoder
reads its actual guard and all its output references. This formulation accepts
a table padded to a fixed gate ceiling without recomputing any addresses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction ProcessorSlots JointHeader GeometryAdvice GeometryFrameEncoding
open VerifierNetwork DiagonalResidueRAM

variable {reserve o b w : ℕ}

/-- The values of all the gate references actually gathered after executing a
native multi-output table on its public profile. -/
def nativeTableWords (t : Table (Fin reserve ⊕ Fin 0) o b) (word : Fin reserve → Bool) (i : Fin o) : ℕ :=
  let x := Sum.elim word Fin.elim0
  ParseBatchSort.value fun j => (t.bit i j).read id x (t.program.run x)

set_option maxRecDepth 4000 in
/-- Read the true jointly installed table, return exactly its rows, and preserve
all lower input banks. Rejected profiles have no returning path. -/
theorem checked_profile_table_runs {d teams tallyDim : ℕ} {L : Pins.Layout}
    (t : Table (Fin reserve ⊕ Fin 0) o b) (P : Pins.ProcessorFields L)
    (f : BroadcastFrame) (A : AdviceLayout) (rp : ReferencePacket w d)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) (m : Memory w)
    (word : Fin reserve → Bool) (declarations : List Bool) (tally extra : ℕ) (claims : Fin teams → Fin tallyDim → ℕ)
    (post : ProfileOperands P f A rp pub (padded (evaluation (List.ofFn word++declarations) tally claims) extra) m)
    (D : Packing.Directory.Layout) (head free team : ℕ) (boot : Stripe) (bootBits : List Bool)
    (strings : Fin D.entries → Fin D.description → Bool) (fresh off ell : ℕ) (old : Fin 81 → Word w)
    (alloc : ProfileAllocation P f rp pub D head free team boot bootBits strings t fresh off ell old) :
    let ok := GeometryOutput.validBit t (Sum.elim word Fin.elim0)=true
    ((∃ es guesses, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,bank⟩ m guesses = some es) ↔ ok) ∧
      (ok → ∃ es after result, GeometryReturn pub mac bank m fresh (Allocation.dest fresh reserve t.size o b)
        (GeometryAdviceRate.ticks t.size reserve o b w) (nativeTableWords t word) es after result) := by
  let st := Allocation.stripe fresh reserve t.size o b off ell
  let l := Allocation.output fresh reserve t.size o b w
  let packed := Allocation.packed fresh reserve t.size o b w
  let src := profileSources (reserve := reserve) f
  obtain ⟨space,place,input⟩ := profile_geometry_input P f A rp pub m word declarations tally extra claims post
    D head free team boot bootBits strings t fresh off ell old alloc.broadcast alloc.image alloc.extension
    alloc.headerAfter alloc.profileEnd alloc.width alloc.positive alloc.literal alloc.capacity alloc.stop
  have valid := reconstruct_runs pub mac bank m f st L P l fresh packed src t word alloc.broadcast space place input
  have bad := @reconstruct_invalid _ _ _ _ pub mac bank m f st L P l fresh packed src t word alloc.broadcast space place input
  intro ok
  constructor
  · constructor
    · rintro ⟨es,bs,h⟩
      by_contra invalid
      have no : GeometryOutput.validBit t (Sum.elim word Fin.elim0)=false := Bool.eq_false_iff.mpr invalid
      obtain ⟨⟨z,mz,r⟩,_⟩ := (Code.execute_iff_runs (by decide : reconstruct.withoutAccept=true)).mp h
      exact bad no r
    · intro good
      obtain ⟨es,z,mz,run,_,_,_⟩ := valid good
      exact ⟨es,_,run.execute⟩
  · intro good
    obtain ⟨es,z,mz,run,time,choices,image⟩ := valid good
    have plain := plain_return reconstruct (by decide) run
    refine ⟨es,z,mz,run,?_,?_,?_,⟨plain.1,plain.2,choices⟩,?_⟩
    · simpa only [cost,GeometryOutput.stagedTicks,GeometryOutput.packetCount,
        GeometryAdviceRate.ticks,GeometryAdviceRate.packetWords,Nat.add_assoc] using time
    · intro i
      exact (congrArg Fin.val (image.words i)).trans (word_val w _ ((ParseBatchSort.value_lt _).trans_le
        (Nat.pow_le_pow_right (by decide) alloc.width)))
    · intro a below
      have low : a<l.temp ∧ a<l.dest ∧ a<packed ∧ a<st.dense := by
        dsimp [l,packed,st,Allocation.output,Allocation.packed,Allocation.dense,Allocation.dest,Allocation.temp,Allocation.stripe]
        omega
      exact (image.outside a (Or.inl below) (Or.inl low.2.2.1) (Or.inl low.1) (Or.inl low.2.1)).trans
        (st.image_outside m (Or.inl low.2.2.2))
    · intro bs fs
      rw [Code.execute_iff_runs (by decide : reconstruct.withoutAccept=true)]
      constructor
      · rintro ⟨⟨_,_,other⟩,order⟩
        obtain ⟨rfl,_,_⟩ := unique_returns (c:=reconstruct) (by decide) run other
          (tail:=fs.flatMap TeamRAM.Event.choices) (tail':=[]) (by rw [choices]; simp)
        exact ⟨rfl,order.symm⟩
      · rintro ⟨rfl,rfl⟩
        exact ⟨⟨z,mz,run⟩,rfl⟩

variable {σ S V : Type*} [Fintype σ] [Fintype S] [Fintype V] {active : ℕ}
    (hist : Frame (σ ⊕ S) (V ⊕ Unit)) (ord : S ≃ Fin active) (fit : active≤reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : σ → Bool)

/-- Fixed-address table used by the physical profile evaluator. -/
noncomputable def reservedGeometryTable (ceiling : ℕ) := (geometryTable hist ord fit emit x).reserve ceiling

/-- The original lowered table has the recursive guard and the emitter's
actual numerical outputs on the given broadcast. -/
theorem geometry_semantics (word : Fin reserve → Bool) :
    let t := geometryTable hist ord fit emit x
    (GeometryOutput.validBit t (Sum.elim word Fin.elim0)=true ↔ validProfile ord fit
      (fun g => hist.eval (Sum.elim x g) (.inr ())=true) word) ∧
      nativeTableWords t word=emittedWords hist ord fit emit x word := by
  intro t
  constructor
  · change GeometryOutput.validBit (GeometryFrameEncoding.compile _ _) _=true ↔ _
    rw [GeometryOutput.compiled_valid,profilePins_eval]
    exact exportRows_valid hist ord fit emit x word
  · funext i
    unfold nativeTableWords
    apply congrArg ParseBatchSort.value
    funext j
    exact (bit_eval (exportRows hist ord fit emit) (profilePins x) i j (Sum.elim word Fin.elim0)).trans
      ((profilePins_eval x word).symm ▸ exportRows_bit hist ord fit emit x word (i,j))

/-- The reserved table retains the actual geometry guard and the true original
emitter words for every possible physical broadcast. -/
theorem reserved_semantics (ceiling : ℕ) (word : Fin reserve → Bool) :
    let t := reservedGeometryTable hist ord fit emit x ceiling
    (GeometryOutput.validBit t (Sum.elim word Fin.elim0)=true ↔ validProfile ord fit
      (fun g => hist.eval (Sum.elim x g) (.inr ())=true) word) ∧
      nativeTableWords t word=emittedWords hist ord fit emit x word := by
  intro t
  obtain ⟨guard,rows⟩ := geometry_semantics hist ord fit emit x word
  constructor
  · rw [show GeometryOutput.validBit t (Sum.elim word Fin.elim0)=_ from (geometryTable hist ord fit emit x).reserve_valid ..]
    exact guard
  · apply Eq.trans _ rows
    funext i
    unfold nativeTableWords
    apply congrArg ParseBatchSort.value
    exact funext fun j => (geometryTable hist ord fit emit x).reserve_bit ceiling _ i j

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryGeometryBranch
section
/-! # Native profile acceptance and output for each actual outer pack history

The bounded-state verifier checks the original dependent history index on its reachable
subsystem. The copied word is a bijective code for that index. For this word the native pin
and geometry prefix has exactly one path per substituted-index guess, and its outputs are
computed from a representation of the original terminal pack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots JointHeader GeometryAdvice
open VerifierNetwork DiagonalResidueRAM Packing Shortening.Adaptive

/-- Accepted chronological paths and their precise physical geometry outputs. -/
structure ProfilePaths {w o : ℕ} (body : Code) (k : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (bank : Bank w) (mem : Memory w) (ok : Prop) (time dest : ℕ) (words : Fin o → ℕ)
    (resident : (Fin k → Bool) → Memory w → Prop := fun _ _ => True) : Prop where
  /-- All malformed words reject, and all valid words have a returning execution. -/
  passes : Nonempty (Returns body pub mac bank mem) ↔ ok
  /-- For a valid word all histories are indexed by their actual fresh private pin bits. -/
  outputs : ok → ∃ E : (Fin k → Bool) ≃ Returns body pub mac bank mem, ∀ g,
    (E g).val.1.flatMap TeamRAM.Event.choices = List.ofFn g ∧ traceCost (E g).val.1 ≤ time ∧
    signedWeight (E g).val.1 = 1 ∧ ∀ i, readings (E g).val.2.2 (dest+i.val) = words i

  /-- The actual terminal memory has the specified resident data for the very same private choice. -/
  memory (z : Returns body pub mac bank mem) (g : Fin k → Bool) :
    z.val.1.flatMap TeamRAM.Event.choices = List.ofFn g → resident g z.val.2.2

variable {σ S V : Type*} [Fintype σ] [Fintype S] [Fintype V] {active reserve o b w : ℕ}

/-- Apply the concrete pin preparation, true joint-input reads and fixed native geometry
table to the actual copied profile word. -/
theorem profile_paths {d teams tallyDim : ℕ} {L : Pins.Layout}
    (history : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active) (fit : active ≤ reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : σ → Bool)
    (P : Pins.ProcessorFields L) (f : BroadcastFrame) (A : AdviceLayout) (rp : ReferencePacket w d)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) (m : Memory w)
    (word : Fin reserve → Bool) (declarations : List Bool) (tally extra : ℕ) (claims : Fin teams → Fin tallyDim → ℕ)
    (post : ProfileOperands P f A rp pub (padded (evaluation (List.ofFn word++declarations) tally claims) extra) m)
    (D : Packing.Directory.Layout) (head free team : ℕ) (boot : Stripe) (bootBits : List Bool)
    (strings : Fin D.entries → Fin D.description → Bool) (fresh off ell : ℕ) (old : Fin 81 → Word w) :
    let t := geometryTable history order fit emit x
    let ok := validProfile order fit (fun g => history.eval (Sum.elim x g) (.inr ()) = true) word
    ProfileAllocation P f rp pub D head free team boot bootBits strings t fresh off ell old →
    PinClear L 0 P.header.length → PinClear L (pub 0).val 112 →
    PinClear L f.dst (padded (evaluation (List.ofFn word++declarations) tally claims) extra).length →
    L.width ≤ L.count → Pins.LoopFits w L →
    ProfilePaths pinGeometry L.guessWidth pub mac bank m ok
      ((pinSetup.slots+17*L.count+1)+GeometryAdviceRate.ticks t.size reserve o b w)
      (Allocation.dest fresh reserve t.size o b) (emittedWords history order fit emit x word)
      (fun g after => ∀ i < fresh, after i = Pins.preparedMemory L (Pins.extendGuess g) m L.count i) := by
  intro t ok alloc ci cf ch width loops
  obtain ⟨pins,pinMem,run⟩ := pin_geometry_runs history order fit emit x P f A rp pub mac bank m word declarations tally extra
    claims post D head free team boot bootBits strings fresh off ell old alloc ci cf ch width loops
  obtain ⟨accept,paths⟩ := pinGeometry_paths pins ok fresh (Allocation.dest fresh reserve t.size o b)
    (pinSetup.slots+17*L.count+1) (GeometryAdviceRate.ticks t.size reserve o b w)
    (emittedWords history order fit emit x word) run
  refine ⟨accept,fun valid => ?_,fun z g zg => ?_⟩
  · obtain ⟨E,hE⟩ := paths valid
    exact ⟨E,fun g => ⟨(hE g).1,(hE g).2.1,(hE g).2.2.1,(hE g).2.2.2.1⟩⟩
  · obtain ⟨E,hE⟩ := paths (accept.mp ⟨z⟩)
    obtain ⟨b,rfl⟩ := E.surjective z
    obtain rfl : b = g := List.ofFn_injective ((hE b).1.symm.trans zg)
    exact fun i hi => ((hE b).2.2.2.2 i hi).trans (congrFun (pinMem b) i)

variable {K T : ℕ} {A : ℕ → Type*} {W G : ℕ → Type} [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]

/-- Genuine physical pack histories are exactly the public words on which the native table
returns. Its written rows are evaluated on a state representing that history's true pack
and integral routes. The correspondence separates choices even when two final packs agree. -/
theorem bounded_history_paths (epoch : ∀ j, (Fin K → A j) → ProfileSum (A (j+1)))
    (good : ∀ j, A j → Prop) (closed : Capacity.Closed (outerSystem T epoch) good)
    (leaf : {a // good 0 a}) (C : Codec (Capacity.restrict (outerSystem T epoch) good closed) G)
    (rep : Represents A W) (steps : Steps K T W G) (correct : LocalCorrect C (fun j z a => rep j z a.val) steps)
    (bottom : Frame σ (W 0)) (x : σ → Bool) (base : rep 0 (bottom.eval x) leaf.val)
    (width : ℕ → ℕ) (order : ∀ j, G j ≃ Fin (width j)) (fit : broadcastWidth K width T ≤ reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ W T) (Fin o × Fin b))
    (body : Code) (k : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) (mem : Memory w)
    (time dest : ℕ) (word : Fin reserve → Bool) {resident : (Fin k → Bool) → Memory w → Prop} :
    let f := compile steps T le_rfl (repeatLeaf K bottom T)
    let ord := broadcastOrder K width order T
    let ok := validProfile ord fit (fun g => f.eval (Sum.elim x g) (.inr ()) = true) word
    let checked := acceptedOuterBounded epoch good closed leaf C rep steps correct bottom x base
    let E := acceptedBroadcastOfEquiv ord fit _ checked
    ProfilePaths body k pub mac bank mem ok time dest (emittedWords f ord fit emit x word) resident →
    (Nonempty (Returns body pub mac bank mem) ↔ ∃! q, (E q).val = word) ∧
    ∀ q, (E q).val = word → ∃ z : W T → Bool, rep T z ((packHistory leaf.val epoch T).term q) ∧
      ∃ R : (Fin k → Bool) ≃ Returns body pub mac bank mem, ∀ g,
        (R g).val.1.flatMap TeamRAM.Event.choices = List.ofFn g ∧ traceCost (R g).val.1 ≤ time ∧
        signedWeight (R g).val.1 = 1 ∧ ∀ i : Fin o, readings (R g).val.2.2 (dest+i.val) =
          ParseBatchSort.value (fun j => emit.eval (Sum.elim (Sum.elim x word) z) (i,j)) := by
  intro f ord ok checked E paths
  have iffWord : ok ↔ ∃! q, (E q).val = word := by
    constructor
    · intro h
      let q := E.symm ⟨word,h⟩
      have eq := congrArg Subtype.val (E.apply_symm_apply ⟨word,h⟩)
      exact ⟨q,eq,fun r hr => E.injective (Subtype.ext (hr.trans eq.symm))⟩
    · rintro ⟨q,h,_⟩
      dsimp only [ok]; rw [← h]; exact (E q).property
  refine ⟨paths.passes.trans iffWord,fun q eq => ?_⟩
  let y := readProfile ord fit word
  let z := output steps T le_rfl (repeatLeaf K bottom T) x y
  have rd : y = (checked q).val := by
    change readProfile ord fit word = _
    rw [← eq]
    exact readProfile_of_broadcast ord fit _ checked q
  have state : rep T z ((packHistory leaf.val epoch T).term q) := by
    dsimp only [z]; rw [rd]; exact acceptedOuterBounded_state epoch good closed leaf C rep steps correct bottom x base q
  have pass : ok := by dsimp only [ok]; rw [← eq]; exact (E q).property
  exact ⟨z,state,paths.outputs pass⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryProfileWithin
section
/-! # Ordinary events and field weight of the native history prefix

The pin chooser consumes one private bit at a branch. Its two arms and the public
history interpreter use ordinary memory accesses. This controls individual events
as well as the accumulated time and applies to every return of the prefix.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction TeamRAM

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem ordinary_choices {S : Type*} (i : Instr w S) {p bs vs z sign}
    (action : i.action = some (.ordinary p)) (step : i.advance bs vs = some (z,sign)) :
    bs.length ≤ 1 := by
  rcases bs with _ | ⟨b,_ | ⟨b',bs⟩⟩
  · exact Nat.zero_le _
  · exact le_rfl
  · cases i <;> first | contradiction | simp_all [Instr.action]

private theorem positive_events {c : Code} {s m es z mz} (r : Runs pub mac c s m es z mz)
    (positive : c.positive = true) :
    ∀ e ∈ es, (∃ probe, e.action = .ordinary probe) ∧ e.choices.length ≤ 1 := by
  induction r with
  | @atom c s m a t sign bits hc ha hs =>
    have det : c.deterministic = true := by
      cases c <;> first | rfl | contradiction
    let atom := Runs.atom hc ha hs
    intro e he
    obtain rfl := List.mem_singleton.mp he
    obtain ⟨probe,hp⟩ := FiniteDiagonal.ordinary_of_deterministic atom det _ (List.mem_singleton_self _)
    change a = .ordinary probe at hp
    exact ⟨⟨probe,hp⟩,ordinary_choices _ (ha.trans (congrArg some hp)) hs⟩
  | seq _ _ ih ih' =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp positive
    exact fun e he => (List.mem_append.mp he).elim (ih ha e) (ih' hb e)
  | ifEq _ ih | ifLt _ ih | choose _ _ ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp positive
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨⟨none,rfl⟩,by first | exact Nat.zero_le _ | exact le_rfl⟩
    · exact ih (by split <;> assumption) e he
  | whileDone =>
    intro e he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨⟨none,rfl⟩,Nat.zero_le _⟩
  | whileStep _ _ _ ih ih' =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨⟨none,rfl⟩,Nat.zero_le _⟩
    · exact (List.mem_append.mp he).elim (ih positive e) (ih' positive e)

set_option maxRecDepth 4000 in
/-- Every returning pin and profile trace has ordinary one-tick positive events
and at most one private choice at each event. -/
theorem pinGeometry_trace {s m es z mz} (r : Runs pub mac pinGeometry s m es z mz) :
    traceCost es = es.length ∧ ∀ e ∈ es, (∃ probe, e.action = .ordinary probe) ∧
      e.action.extra = 0 ∧ e.choices.length ≤ 1 ∧ e.sign = .plus := by
  have good : pinGeometry.positive = true := by decide
  refine ⟨(DiagonalResidueRAM.plain_return pinGeometry (by decide) r).1,?_⟩
  intro e he
  obtain ⟨⟨pr,hp⟩,bit⟩ := positive_events r good e he
  exact ⟨⟨pr,hp⟩,by simp [hp,TeamTranscript.Action.extra],bit,r.positive good e he⟩

/-- The measured trace charge suffices for the native path's tick, burst and private
clock guards. -/
theorem pinGeometry_within {s m es z mz t} (r : Runs pub mac pinGeometry s m es z mz)
    (cost : traceCost es ≤ t) : Within t 0 1 es :=
  ⟨cost,fun e he => ((pinGeometry_trace r).2 e he).2.1.le,
    fun e he => ((pinGeometry_trace r).2 e he).2.2.1⟩

/-- At the actual processor entry the profile prefix has field weight one, for every
field and every library of private return functions. -/
theorem pinGeometry_pathProduct {Q Γ : Type} {F : Type*} [Field F] {m g : ℕ}
    (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : FieldProcessor.Returns Q Γ F m 8) (fuel : ℕ)
    {s mem es z mz} (r : Runs pub (TeamSiteEvents.macros lib fuel) pinGeometry s mem es z mz) :
    FieldProcessor.pathProduct pinGeometry.program pub lib ret fuel ⟨0,s⟩ es = 1 :=
  FiniteDiagonal.pathProduct_ordinary_positive _ _ _ _ _ _ _ (execute_spec r.execute).1
    (fun e he => ((pinGeometry_trace r).2 e he).1)
    (fun e he => ((pinGeometry_trace r).2 e he).2.2.2)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryBootPaths
section
/-! # Attaching the common-header and branch instructions to the geometry returns -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots JointHeader DiagonalResidueRAM

/-- The actual contiguous startup arena protects the input, the 112 frame words and the
entire common header from the subsequent substituted and live-copy writes. -/
theorem arena_pin_clear {w d : ℕ} (arena : StartupArena) (u : Fin arena.teams) (off : ℕ)
    (packet : ReferencePacket w d) :
    let L := (arena.operands u off packet).layout
    PinClear L 0 (L.processors*L.stride) ∧ PinClear L arena.frame 112 ∧
      PinClear L arena.broadcastBase arena.header := by
  intro L
  have str : L.stride = arena.stride := by
    change arena.literal+(arena.teams-1)*arena.link+arena.literal = 2*arena.literal+(arena.teams-1)*arena.link
    omega
  have iv : L.ibase = arena.frame+112+arena.copied+arena.header := rfl
  have hv : L.hbase = arena.frame+112+arena.copied+arena.header+arena.count := rfl
  have total : L.processors*L.stride = arena.frame := by rw [str]; rfl
  have bcast : arena.broadcastBase = arena.frame+112+arena.copied := rfl
  simp only [PinClear,total,bcast,iv,hv]; omega

/-- The physical startup, copy, positive branch-word probe and conditional jump extend the
actual returning evaluation paths bijectively. They leave the returned words intact and add
their own measured number of ticks plus the two dispatch instructions. -/
theorem ProfilePaths.with_startup {w o k time dest : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {bank : Bank w} {mem : Memory w} {body : Code} {ok : Prop} {words : Fin o → ℕ} {resident : (Fin k → Bool) → Memory w → Prop}
    (f : BroadcastFrame) {trace ready saved} (boot : Runs pub mac bootHeader bank mem trace ready saved)
    (stable : f.Stable (readings ready)) (mode : (saved f.dst).val ≠ 0)
    (inside : ProfilePaths body k pub mac (Function.update ready 10 (saved f.dst)) saved ok time dest words resident) :
    ProfilePaths (withStartup body) k pub mac bank mem ok (traceCost trace+2+time) dest words resident := by
  obtain ⟨u,mu,pre,header,events,start,read⟩ := Runs.seq_iff.mp boot
  let dispatch := dispatchPrefix f saved pre header
  have effects := dispatchPrefix_effects f start read
  have code : selected f body saved = body := ite_eq_right mode
  have eqv : ∃ e : Returns (selected f body saved) pub mac (Function.update ready 10 (saved f.dst)) saved ≃
      Returns (withStartup body) pub mac bank mem, ∀ z, (e z).val = (dispatch++z.val.1,z.val.2) :=
    ⟨startupReturnEquiv f body start read stable, startupReturnEquiv_val f body start read stable⟩
  rw [code] at eqv
  obtain ⟨ext,added⟩ := eqv
  have timeD : traceCost dispatch ≤ traceCost trace+2 := by
    rw [events,Transmission.cost_append,start.deterministic_cost (by decide),read.deterministic_cost (by decide)]
    exact effects.1.cost
  have bitsD : dispatch.flatMap TeamRAM.Event.choices = [] :=
    List.flatMap_eq_nil_iff.mpr fun e he => List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (effects.1.choices e he))
  refine ⟨ext.nonempty_congr.symm.trans inside.passes,?_,?_⟩
  · intro accepted
    obtain ⟨E,eff⟩ := inside.outputs accepted
    refine ⟨E.trans ext,fun g => ?_⟩
    simp only [Equiv.trans_apply,added,List.flatMap_append,bitsD,List.nil_append,Transmission.cost_append]
    have sign : signedWeight (dispatch++(E g).val.1) = 1 := by
      have plus : signedWeight dispatch = 1 := effects.2
      simpa only [signedWeight,List.map_append,List.prod_append,one_mul] using congrArg₂ (·*·) plus (eff g).2.2.1
    exact ⟨(eff g).1,Nat.add_le_add timeD (eff g).2.1,sign,(eff g).2.2.2⟩
  · intro path g choices
    obtain ⟨z,rfl⟩ := ext.surjective path
    rw [added,List.flatMap_append,bitsD,List.nil_append] at choices
    rw [added]; exact inside.memory z g choices

/-- Enlarge a verified runtime bound while retaining the same complete history equivalence. -/
theorem ProfilePaths.mono {w o k time later dest : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {bank : Bank w} {mem : Memory w} {body : Code} {ok : Prop} {words : Fin o → ℕ} {resident : (Fin k → Bool) → Memory w → Prop}
    (p : ProfilePaths body k pub mac bank mem ok time dest words resident) (h : time ≤ later) :
    ProfilePaths body k pub mac bank mem ok later dest words resident := by
  refine ⟨p.passes,fun good => ?_,p.memory⟩
  obtain ⟨E,hr⟩ := p.outputs good
  exact ⟨E,fun g => ⟨(hr g).1,((hr g).2.1).trans h,(hr g).2.2⟩⟩

/-- Project the physical resident-memory assertion to a form used by the subsequent stages. -/
theorem ProfilePaths.map_memory {w o k time dest : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {bank : Bank w} {mem : Memory w} {body : Code} {ok : Prop} {words : Fin o → ℕ}
    {source target : (Fin k → Bool) → Memory w → Prop}
    (p : ProfilePaths body k pub mac bank mem ok time dest words source) (h : ∀ g m, source g m → target g m) :
    ProfilePaths body k pub mac bank mem ok time dest words target :=
  ⟨p.passes,p.outputs,fun z g bits => h g _ (p.memory z g bits)⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryReservedPaths
section
/-! # Actual pin-to-geometry entry at a fixed circuit reservation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction ProcessorSlots JointHeader GeometryAdvice GeometryFrameEncoding
open VerifierNetwork RoutingISA.Evaluator

variable {reserve o b w : ℕ}

/-- Every actual substituted pin return runs the explicitly supplied geometry
table on the copied public broadcast. -/
theorem pin_geometry_table_runs {d teams tallyDim : ℕ} {L : Pins.Layout}
    (t : Table (Fin reserve ⊕ Fin 0) o b)
    (P : Pins.ProcessorFields L) (f : BroadcastFrame) (A : AdviceLayout) (rp : ReferencePacket w d)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) (m : Memory w)
    (word : Fin reserve → Bool) (declarations : List Bool) (tally extra : ℕ) (claims : Fin teams → Fin tallyDim → ℕ)
    (post : ProfileOperands P f A rp pub (padded (evaluation (List.ofFn word++declarations) tally claims) extra) m)
    (D : Packing.Directory.Layout) (head free team : ℕ) (boot : Stripe) (bootBits : List Bool)
    (strings : Fin D.entries → Fin D.description → Bool) (fresh off ell : ℕ) (old : Fin 81 → Word w) :
    let ok := GeometryOutput.validBit t (Sum.elim word Fin.elim0) = true
    ProfileAllocation P f rp pub D head free team boot bootBits strings t fresh off ell old →
    PinClear L 0 P.header.length → PinClear L (pub 0).val 112 →
    PinClear L f.dst (padded (evaluation (List.ofFn word++declarations) tally claims) extra).length →
    L.width ≤ L.count → Pins.LoopFits w L →
    ∃ pins : (Fin L.guessWidth → Bool) ≃ Pins.Return pub mac bank m,
    (∀ g, (pins g).val.2.2 = Pins.preparedMemory L (Pins.extendGuess g) m L.count) ∧ ∀ g,
      let h := pins g
      h.val.1.flatMap TeamRAM.Event.choices = List.ofFn g ∧ traceCost h.val.1 ≤ pinSetup.slots + 17*L.count+1 ∧
      ((∃ es choices, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,h.val.2.1⟩ h.val.2.2 choices = some es) ↔ ok) ∧
      (ok → ∃ es after result, GeometryReturn pub mac h.val.2.1 h.val.2.2 fresh (Allocation.dest fresh reserve t.size o b)
        (GeometryAdviceRate.ticks t.size reserve o b w) (nativeTableWords t word) es after result) := by
  intro ok alloc ci cf ch width loops
  obtain ⟨dims,lit,stride⟩ := packet_dimensions post.frame
  have ff := alloc.broadcast
  have fs := ff.frame
  have fe := ff.out
  have fn := ff.input
  have nt := ff.three
  have hp := ff.procs
  have hstr : L.stride < 2^w := by rw [stride]; have := Nat.le_mul_of_pos_left f.stride hp; omega
  have ht : 0 < L.teams := by
    have he := post.frame.pins.teams.symm.trans post.frame.broadcast.2.1; omega
  have hc : L.count < 2^w := by
    change L.processors*L.literal < 2^w
    have lb : f.literal ≤ f.stride := by unfold BroadcastFrame.stride; omega
    rw [dims,lit]; exact (Nat.mul_le_mul_left _ lb).trans_lt (by omega)
  obtain ⟨pins,eff⟩ := Pins.preparePins_exact L pub mac m bank post.frame.pins (by change (pub 0).val+24 < _; omega)
    ht hstr hc width loops
  refine ⟨pins,fun g => (eff g).2.2.2.2,fun g => ?_⟩
  have h := eff g
  have copied := post.prepared (Pins.extendGuess g) ci cf ch
  rw [← h.2.2.2.2] at copied
  have run := checked_profile_table_runs t P f A rp pub mac (pins g).val.2.1 (pins g).val.2.2
    word declarations tally extra claims copied D head free team boot bootBits strings fresh off ell old alloc
  exact ⟨h.1,h.2.1,run⟩

/-- Read the explicitly supplied table through the complete native pin and
geometry path, with its actual private choices and lower-memory image. -/
theorem profile_paths_table {d teams tallyDim : ℕ} {L : Pins.Layout}
    (t : Table (Fin reserve ⊕ Fin 0) o b)
    (P : Pins.ProcessorFields L) (f : BroadcastFrame) (A : AdviceLayout) (rp : ReferencePacket w d)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) (m : Memory w)
    (word : Fin reserve → Bool) (declarations : List Bool) (tally extra : ℕ) (claims : Fin teams → Fin tallyDim → ℕ)
    (post : ProfileOperands P f A rp pub (padded (evaluation (List.ofFn word++declarations) tally claims) extra) m)
    (D : Packing.Directory.Layout) (head free team : ℕ) (boot : Stripe) (bootBits : List Bool)
    (strings : Fin D.entries → Fin D.description → Bool) (fresh off ell : ℕ) (old : Fin 81 → Word w) :
    let ok := GeometryOutput.validBit t (Sum.elim word Fin.elim0)=true
    ProfileAllocation P f rp pub D head free team boot bootBits strings t fresh off ell old →
    PinClear L 0 P.header.length → PinClear L (pub 0).val 112 →
    PinClear L f.dst (padded (evaluation (List.ofFn word++declarations) tally claims) extra).length →
    L.width ≤ L.count → Pins.LoopFits w L →
    ProfilePaths pinGeometry L.guessWidth pub mac bank m ok
      ((pinSetup.slots+17*L.count+1)+GeometryAdviceRate.ticks t.size reserve o b w)
      (Allocation.dest fresh reserve t.size o b) (nativeTableWords t word)
      (fun g after => ∀ i < fresh, after i = Pins.preparedMemory L (Pins.extendGuess g) m L.count i) := by
  intro ok alloc ci cf ch width loops
  obtain ⟨pins,pinMem,run₀⟩ := pin_geometry_table_runs t P f A rp pub mac bank m word declarations tally extra
    claims post D head free team boot bootBits strings fresh off ell old alloc ci cf ch width loops
  obtain ⟨accept,paths⟩ := pinGeometry_paths pins ok fresh (Allocation.dest fresh reserve t.size o b)
    (pinSetup.slots+17*L.count+1) (GeometryAdviceRate.ticks t.size reserve o b w)
    (nativeTableWords t word) run₀
  refine ⟨accept,fun valid => ?_,fun z g zg => ?_⟩
  · obtain ⟨E,hE⟩ := paths valid
    exact ⟨E,fun g => ⟨(hE g).1,(hE g).2.1,(hE g).2.2.1,(hE g).2.2.2.1⟩⟩
  · obtain ⟨E,hE⟩ := paths (accept.mp ⟨z⟩)
    obtain ⟨b,rfl⟩ := E.surjective z
    obtain rfl : b = g := List.ofFn_injective ((hE b).1.symm.trans zg)
    exact fun i hi => ((hE b).2.2.2.2 i hi).trans (congrFun (pinMem b) i)

variable {σ S V : Type*} [Fintype σ] [Fintype S] [Fintype V] {active reserve o b w : ℕ}

/-- The fixed gate ceiling determines the physical word bases even when the
packet circuit contains those absolute addresses. Acceptance, original rows,
sign, choices and untouched memory follow through the real pin and geometry
entry point on exactly the original branch. -/
theorem profile_paths_reserved {d teams tallyDim : ℕ} {L : Pins.Layout}
    (history : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active) (fit : active ≤ reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : σ → Bool)
    (ceiling : ℕ) (gateRoom : (geometryTable history order fit emit x).size ≤ ceiling)
    (P : Pins.ProcessorFields L) (f : BroadcastFrame) (A : AdviceLayout) (rp : ReferencePacket w d)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) (m : Memory w)
    (word : Fin reserve → Bool) (declarations : List Bool) (tally extra : ℕ) (claims : Fin teams → Fin tallyDim → ℕ)
    (post : ProfileOperands P f A rp pub (padded (evaluation (List.ofFn word++declarations) tally claims) extra) m)
    (D : Packing.Directory.Layout) (head free team : ℕ) (boot : Stripe) (bootBits : List Bool)
    (strings : Fin D.entries → Fin D.description → Bool) (fresh off ell : ℕ) (old : Fin 81 → Word w) :
    let t := reservedGeometryTable history order fit emit x ceiling
    let ok := validProfile order fit (fun g => history.eval (Sum.elim x g) (.inr ()) = true) word
    ProfileAllocation P f rp pub D head free team boot bootBits strings t fresh off ell old →
    PinClear L 0 P.header.length → PinClear L (pub 0).val 112 →
    PinClear L f.dst (padded (evaluation (List.ofFn word++declarations) tally claims) extra).length →
    L.width ≤ L.count → Pins.LoopFits w L →
    ProfilePaths pinGeometry L.guessWidth pub mac bank m ok
      ((pinSetup.slots+17*L.count+1)+GeometryAdviceRate.ticks ceiling reserve o b w)
      (Allocation.dest fresh reserve ceiling o b) (emittedWords history order fit emit x word)
      (fun g after => ∀ i < fresh, after i = Pins.preparedMemory L (Pins.extendGuess g) m L.count i) := by
  intro t ok alloc ci cf ch width loops
  have size : t.size=ceiling := (geometryTable history order fit emit x).reserve_size ceiling gateRoom
  obtain ⟨guard,words⟩ := reserved_semantics history order fit emit x ceiling word
  change (GeometryOutput.validBit t (Sum.elim word Fin.elim0)=true ↔ ok) at guard
  change nativeTableWords t word=emittedWords history order fit emit x word at words
  simpa only [size,guard,words] using profile_paths_table t P f A rp pub mac bank m word declarations tally extra claims
    post D head free team boot bootBits strings fresh off ell old alloc ci cf ch width loops

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryEvaluation
section
/-! # The adaptive history prefix inside the assembled signed evaluator

Split the real evaluation table after its guarded geometry reader, before the private
placement and directory passes. Every successful chronological path runs a history prefix
followed by a continuation on exactly the memory and register bank left by that prefix.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM TeamContraction RoutingISA RoutingISA.Evaluator GeometryAdvice


variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- All actual remaining signed instructions after the adaptive pack geometry is available. -/
def afterGeometry (placement groups arguments occurrences : Code) : Code :=
  .block [placement,Packing.Directory.ISA.program,groups,route,arguments,callOwnedCells,occurrences,
    DiagonalTallyRAM.complete,leadEntry]

private theorem evaluation_split (placement groups arguments occurrences : Code) {s m es t mt} :
    Runs pub mac (evaluate (.seq reconstruct placement) groups arguments occurrences) s m es t mt ↔
      Runs pub mac (.seq pinGeometry (afterGeometry placement groups arguments occurrences)) s m es t mt := by
  let tail := Code.block [Packing.Directory.ISA.program,groups,route,arguments,callOwnedCells,occurrences,
    DiagonalTallyRAM.complete,leadEntry]
  change Runs _ _ (.seq preparePins (.seq (.seq reconstruct placement) tail)) _ _ _ _ _ ↔
    Runs _ _ (.seq (.seq preparePins reconstruct) (.seq placement tail)) _ _ _ _ _
  have rewire {z mz gs} : Runs pub mac (.seq (.seq reconstruct placement) tail) z mz gs t mt ↔
      Runs pub mac (.seq reconstruct (.seq placement tail)) z mz gs t mt := seq_assoc.symm
  rw [← seq_assoc]
  simp only [Runs.seq_iff (a := preparePins),rewire]

/-- After the canonical nonzero evaluation tag, a physical startup run is characterized by
its actual dispatch events followed by a run of the selected body with the copied header. -/
theorem evaluation_startup_iff (f : BroadcastFrame) (body : Code) {s m pre z mz head ready saved es t mt}
    (start : Runs pub mac unitStartup s m pre z mz) (copy : Runs pub mac readBroadcast z mz head ready saved)
    (stable : f.Stable (readings ready)) (mode : (saved f.dst).val ≠ 0) :
    Runs pub mac (withStartup body) s m es t mt ↔
      ∃ gs, es = dispatchPrefix f saved pre head++gs ∧
        Runs pub mac body (Function.update ready 10 (saved f.dst)) saved gs t mt := by
  have select : selected f body saved = body := ite_eq_right mode
  have extend : ∃ E : Returns (selected f body saved) pub mac (Function.update ready 10 (saved f.dst)) saved ≃
      Returns (withStartup body) pub mac s m, ∀ v, (E v).val = (dispatchPrefix f saved pre head++v.val.1,v.val.2) :=
    ⟨startupReturnEquiv f body start copy stable,startupReturnEquiv_val f body start copy stable⟩
  rw [select] at extend
  obtain ⟨E,eq⟩ := extend
  constructor
  · intro h
    obtain ⟨v,hv⟩ := E.surjective ⟨(es,t,mt),h⟩
    have joined := (eq v).symm.trans (congrArg Subtype.val hv)
    obtain ⟨events,state⟩ := Prod.mk.inj joined
    refine ⟨v.val.1,events.symm,?_⟩
    obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp state; exact v.property
  · rintro ⟨gs,rfl,go⟩
    let v : Returns body pub mac (Function.update ready 10 (saved f.dst)) saved := ⟨(gs,t,mt),go⟩
    have run := (E v).property
    rw [eq v] at run; exact run

/-- Every true evaluator run in evaluation mode splits after the history reader. The
chronological trace is an exact concatenation; the remaining instructions receive the true
prefix's register bank and memory, including its physical row outputs. -/
theorem evaluation_geometry_iff (f : BroadcastFrame) (placement groups arguments occurrences : Code)
    {s m boot ready saved es t mt} (initial : Runs pub mac JointHeader.bootHeader s m boot ready saved)
    (stable : f.Stable (readings ready)) (mode : (saved f.dst).val ≠ 0) :
    Runs pub mac (assemble ExtendedFrame.install (.seq reconstruct placement) groups arguments occurrences) s m es t mt ↔
      ∃ y : Returns (withStartup pinGeometry) pub mac s m, ∃ gs, es = y.val.1++gs ∧
        Runs pub mac (afterGeometry placement groups arguments occurrences) y.val.2.1 y.val.2.2 gs t mt := by
  obtain ⟨z,mz,pre,head,_,start,copy⟩ := Runs.seq_iff.mp initial
  rw [← withStartup_evaluate,evaluation_startup_iff f _ start copy stable mode]
  constructor
  · rintro ⟨bs,rfl,go⟩
    obtain ⟨a,ma,fs,gs,rfl,front,last⟩ := Runs.seq_iff.mp ((evaluation_split placement groups arguments occurrences).mp go)
    have prefixRun := (evaluation_startup_iff f pinGeometry start copy stable mode).mpr ⟨fs,rfl,front⟩
    exact ⟨⟨(_,a,ma),prefixRun⟩,gs,(List.append_assoc ..).symm,last⟩
  · rintro ⟨y,gs,rfl,last⟩
    obtain ⟨fs,joined,first⟩ := (evaluation_startup_iff f pinGeometry start copy stable mode).mp y.property
    exact ⟨fs++gs,by rw [joined,List.append_assoc],(evaluation_split placement groups arguments occurrences).mpr (first.seq last)⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAEvalClock
section
/-! # Applying the team clock to the linked native passes

The core runs in the explicitly checked routing allowance. Public descriptors
are charged at the public-work scale plus the label/owner tables; local packet,
cell and entry work is charged at the exterior scale times a fixed polynomial
in the address length. The resulting cap has one threshold independent of
the batch size and of the contents of the directories.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open Filter TeamScales

/-- Public descriptor/geometry work at the chosen alphabet size. -/
noncomputable def publicWork (a : ℕ) (α : ℝ) (r n R : ℕ) : ℝ :=
  r*(n:ℝ)^(19/20:ℝ) + ((Routing.labelCount a α n:ℝ)+R)^10

/-- Per-team individual bit work and the finite-dimensional tables, with
their polynomial word-length overhead as in (8.3). -/
noncomputable def localWork (a D : ℕ) (α ξ : ℝ) (r n R : ℕ) : ℝ :=
  ((exterior ξ r n:ℝ) + ((Routing.labelCount a α n:ℝ)+R)^10) * (logWidth r n:ℝ)^D

/-- Once the public record and local bit counts of an evaluator have been
bounded at their respective scales, its measured core and both kinds of work
fit the actual rounded tick limit, uniformly over the stretched-exponential
range of processors. -/
theorem eventually_eval_clock (a D : ℕ) (ha : 1 ≤ a) {α ξ : ℝ} (hα : 0 ≤ α)
    (small : α*(a:ℝ)<1/10^6) (hξ : 0 < ξ) (hξ' : ξ<1/25) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      ∀ᶠ n : ℕ in atTop, ∀ r R N core publicSteps localSteps : ℕ, 1 ≤ r → 1 ≤ R →
        (r:ℝ) ≤ 2^((n:ℝ)^ω) → (R:ℝ) ≤ (n:ℝ)^(2*α) →
        core ≤ 2048*(exterior ξ r n+(R+1)^3+N+r+1) →
        (N:ℝ) ≤ A*publicWork a α r n R →
        (publicSteps:ℝ) ≤ B*publicWork a α r n R →
        (localSteps:ℝ) ≤ B*localWork a D α ξ r n R →
        core+publicSteps+localSteps ≤ ticks ξ r n := by
  obtain ⟨ω,hω,rate⟩ := Routing.eventually_team_ticks a D ha hα small hξ hξ'
  refine ⟨ω,hω,?_⟩
  intro A B hA hB
  let C := 2048*(11+A)+2*B
  have hC : 0 ≤ C := by dsimp [C]; positivity
  filter_upwards [rate C hC,eventually_ge_atTop 1] with n bound hn
  intro r R N core pubN locN hr hR batch teams hcore hrows hp hl
  let X : ℝ := exterior ξ r n
  let z : ℝ := Routing.labelCount a α n
  let g : ℝ := (z+R)^10
  let b : ℝ := r*(n:ℝ)^(19/20:ℝ)
  let p : ℝ := (logWidth r n:ℝ)^D
  let E : ℝ := b+(X+g)*p
  have npos : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have rpos : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have Rpos : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  have zpos : 0 ≤ z := by dsimp [z]; positivity
  have Xpos : 0 ≤ X := by dsimp [X]; positivity
  have gpos : 0 ≤ g := by dsimp [g]; positivity
  have bR : (r:ℝ) ≤ b := by
    exact (mul_one (r:ℝ)) ▸ mul_le_mul_of_nonneg_left (Real.one_le_rpow npos (by norm_num : 0 ≤ (19/20:ℝ))) (by positivity)
  have ppos : 1 ≤ p := by
    apply one_le_pow₀
    exact_mod_cast (GeometryAdviceRate.indexWidths hr hn).1
  have gX : X+g ≤ (X+g)*p := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ppos (show 0 ≤ X+g by positivity)
  have bpos := rpos.trans bR
  have rb : (r:ℝ) ≤ E := by dsimp [E]; linarith
  have one : 1 ≤ E := rpos.trans rb
  have xb : X ≤ E := by dsimp [E]; linarith
  have gb : g ≤ E := by dsimp [E]; linarith
  have cubes : ((R:ℝ)+1)^3 ≤ 8*g := by
    have c : (R:ℝ)+1 ≤ 2*(z+R) := by linarith
    have a := pow_le_pow_left₀ (by positivity) c 3
    have hi := pow_le_pow_right₀ (show 1 ≤ z+(R:ℝ) by linarith) (show 3 ≤ 10 by decide)
    dsimp [g]
    nlinarith only [a,hi]
  have publicLe : publicWork a α r n R ≤ E := by change b+g ≤ b+(X+g)*p; linarith
  have localLe : localWork a D α ξ r n R ≤ E := by change (X+g)*p ≤ b+(X+g)*p; linarith
  have nr := hrows.trans (mul_le_mul_of_nonneg_left publicLe hA)
  have pp := hp.trans (mul_le_mul_of_nonneg_left publicLe hB)
  have ll := hl.trans (mul_le_mul_of_nonneg_left localLe hB)
  have hc : (core:ℝ) ≤ 2048*(X+((R:ℝ)+1)^3+N+r+1) := by dsimp [X]; exact_mod_cast hcore
  have finish := bound r R hr batch teams
  change C*E < (r:ℝ)*(n:ℝ)^(1-ξ/2) at finish
  apply Nat.le_floor
  push_cast
  apply le_trans _ finish.le
  dsimp only [C]
  linarith only [hc,xb,cubes,gb,nr,rb,one,pp,ll]

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end
end
