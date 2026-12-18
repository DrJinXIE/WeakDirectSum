module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Grouped.G010
public import OAI.Compact.P032
public import OAI.Fused.B0022
public import Mathlib.Data.Nat.Bits
public import OAI.Fused.B0023
public import OAI.Compact.P019
public import OAI.Compact.P004
public import Mathlib.Data.List.GetD
public import OAI.Grouped.G009
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Data.List.TakeDrop
public import OAI.Grouped.G006
public import OAI.Grouped.G015
public import OAI.Compact.P031
public import Mathlib.Data.Nat.ModEq

@[expose] public section

-- CLEAN MODULE OAI.Compact.P043
section


-- ORIGINAL MODULE OAI.Fused.B0235x0
section


-- SOURCE OAI.Computability.BorderVNP.CellLeafRead
section
/-! # Emitting fixed instructions and indexed reads on the reversed bytecode stack

The fixed case consumes the instruction bits in their original order. For a
computed read offset, the generator privately decodes its binary magnitude,
then emits the instruction tag, the unary offset, and the terminating zero.
Neither emitter traverses any bytecode accumulated before the call.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open VPVNP.RAMTape RationalHitting.StackLanguage

def reverseOnto {K : Type} (src dst : K) : Fragment K :=
  Fragment.plain (Structured.lower (reverse src dst))

private theorem reverseOnto_run {K : Type} [DecidableEq K] {src dst : K} (hd : src ≠ dst)
    (s : Stacks K) :
    ∃ t ≤ 4*(s src).length+2, (reverseOnto src dst).Runs t s
      (Function.update (Function.update s src []) dst ((s src).reverse ++ s dst)) := by
  obtain ⟨t, ht, hr⟩ := Structured.run (eval_reverse hd s)
  exact ⟨t, by omega, Fragment.runs_plain hr⟩

/-- Copy an entire literal instruction from the row to the reversed output stream. -/
def fixedLeaf : Fragment IO := reverseOnto .row .out

/-- The time for a literal instruction depends only on the number of bits emitted. -/
theorem fixedLeaf_run (bits env out : List Bool) :
    ∃ t ≤ 4*bits.length+2, fixedLeaf.Runs t (io bits env out) (io [] env (bits.reverse ++ out)) := by
  obtain ⟨t, ht, hr⟩ := reverseOnto_run (src := IO.row) (dst := IO.out) (by decide) (io bits env out)
  refine ⟨t, ht, ?_⟩
  unfold fixedLeaf
  convert hr using 1
  funext j
  cases j <;> simp [io]

abbrev Ports := IO ⊕ Unit
abbrev rowPort : Ports := .inl .row
abbrev outPort : Ports := .inl .out
abbrev countPort : Ports := .inr ()

private def state (r e o c : List Bool) : Stacks Ports :=
  Sum.elim (io r e o) fun _ => c

private theorem setRow (r e o c x : List Bool) :
    Function.update (state r e o c) rowPort x = state x e o c := by
  funext i
  rcases i with j | ⟨⟩
  · cases j <;> simp [state, io, rowPort]
  · simp [state, rowPort]

private theorem setCount (r e o c x : List Bool) :
    Function.update (state r e o c) countPort x = state r e o x := by
  funext i
  rcases i with j | ⟨⟩ <;> simp [state, countPort]

private theorem setOut (r e o c x : List Bool) :
    Function.update (state r e o c) outPort x = state r e x c := by
  funext i
  rcases i with j | ⟨⟩
  · cases j <;> simp [state, io, outPort]
  · simp [state, outPort]

def pushOut (b : Bool) : Fragment Ports :=
  Fragment.plain (.ofRoutine (Routine.push outPort b))

private theorem pushOut_run (b : Bool) (r e o c : List Bool) :
    (pushOut b).Runs 1 (state r e o c) (state r e (b::o) c) := by
  have h := Routine.runs_push outPort b (state r e o c)
  rw [setOut] at h
  exact Fragment.runs_plain h

def readHeader : Fragment Ports :=
  (pushOut true).seq ((pushOut true).seq (pushOut false))

private theorem readHeader_run (r e o c : List Bool) :
    readHeader.Runs 3 (state r e o c) (state r e (false::true::true::o) c) :=
  Fragment.runs_seq _ _ (pushOut_run true ..) (Fragment.runs_seq _ _ (pushOut_run true ..) (pushOut_run false ..))

def emitRead : Fragment IO :=
  ((loopBound rowPort countPort).seq (readHeader.seq ((reverseOnto countPort outPort).seq (pushOut false)))).hide

private theorem emitRead_run (k : ℕ) (e o : List Bool) :
    ∃ t ≤ (7*k+8)*k.bits.length+4*k+9, emitRead.Runs t (io k.bits e o)
      (io [] e ((Op.read k).bits.reverse ++ o)) := by
  obtain ⟨a, ha, hdecode⟩ := loopBound_run (src := rowPort) (dst := countPort) (by decide)
    (state k.bits e o []) k rfl rfl
  rw [setRow, setCount] at hdecode
  let tag := false :: true :: true :: o
  obtain ⟨b, hb, htransfer⟩ := reverseOnto_run (src := countPort) (dst := outPort) (by decide)
    (state [] e tag (List.replicate k true))
  rw [setCount, setOut] at htransfer
  change b ≤ 4*(List.replicate k true).length+2 at hb
  rw [List.length_replicate] at hb
  change (reverseOnto countPort outPort).Runs b _ (state [] e ((List.replicate k true).reverse ++ tag) []) at htransfer
  rw [List.reverse_replicate] at htransfer
  have hlast := pushOut_run false [] e (List.replicate k true ++ tag) []
  have eqBits : false :: (List.replicate k true ++ tag) = (Op.read k).bits.reverse ++ o := by
    simp [Op.bits, tag, List.append_assoc]
  rw [eqBits] at hlast
  refine ⟨a+(3+(b+1)), by omega, Fragment.runs_hide ?_⟩
  exact Fragment.runs_seq _ _ hdecode (Fragment.runs_seq _ _ (readHeader_run ..)
    (Fragment.runs_seq _ _ htransfer hlast))

/-- Evaluate the address from the row and emit one unary-offset read instruction. -/
def readLeaf (evaluator : Fragment IO) : Fragment IO := evaluator.seq emitRead

/-- An indexed read pays for evaluating the address, decoding it to unary and
emitting that many markers. Its enclosing environment is preserved. -/
theorem readLeaf_run (evaluator : Fragment IO) (payload env out : List Bool) (k : ℕ) {te : ℕ}
    (he : evaluator.Runs te (io payload env out) (io k.bits env out)) :
    ∃ t ≤ te+(7*k+8)*k.bits.length+4*k+9, (readLeaf evaluator).Runs t
      (io payload env out) (io [] env ((Op.read k).bits.reverse ++ out)) := by
  obtain ⟨b, hb, hr⟩ := emitRead_run k env out
  exact ⟨te+b, by omega, Fragment.runs_seq _ _ he hr⟩

end CellMacro.Generator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellProfileDepth
section
/-! # Fixed interpreter depths for the complete profile descriptor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Profile

open Prefix
open CellMacro.Address (depth)

theorem wordIs_fitsAddr (as : List NatExpr) (j d : ℕ) (h : ∀ a ∈ as, depth a+1 ≤ d) :
    (wordIs as j).FitsAddr d := by
  induction as generalizing j with
  | nil => trivial
  | cons a as ih =>
    refine ⟨(Term.equal_fitsAddr ..).mpr ⟨h _ List.mem_cons_self,trivial⟩,
      ih _ (fun a ha => h _ (.tail _ ha))⟩

/-- A match uses the fixed-depth port formula with one stack-offset adjustment. -/
theorem selectTerm_fitsAddr (off : ℕ) (p : Port) (w t : ℕ) (i : NatExpr) {d : ℕ}
    (hd : depth i+5 ≤ d) : (selectTerm off p w t i).FitsAddr d := by
  apply wordIs_fitsAddr
  intro a ha
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp ha
  simp [portExpr,Port.expr,depth]; omega

private theorem rangeGen_fitsDepth (off copies : ℕ) (s : Port) (w t : ℕ) :
    (rangeGen off copies s w t).FitsDepth 8 3 := by
  refine ⟨by decide,by simp [depth],Term.guard_fitsDepth _ (Term.any_fitsAddr _ _ ?_) _⟩
  intro f hf
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hf
  exact selectTerm_fitsAddr _ _ _ _ _ (by decide)

private theorem termGen_fitsDepth (base off copies : ℕ) (s : Port) (w t adv : ℕ) :
    (termGen base off copies s w t adv).FitsDepth 8 3 := by
  constructor
  · exact generator_fitsDepth _ _ _ _ (by decide) (selectTerm_fitsAddr _ _ _ _ _ (by decide)) (by decide)
  · apply Term.guard_fitsDepth
    split <;> simp [Term.FitsAddr,flagTerm,depth]

private theorem routeGen_fitsDepth (base off copies : ℕ) (s : Port) (w terms : ℕ) (r : Route) :
    (routeGen base off copies s w terms r).FitsDepth 8 3 := by
  refine ⟨Term.guard_fitsDepth (.lit _) trivial _,by decide,by simp [depth],by decide,by simp [depth],by decide,by simp [depth],?_⟩
  apply Term.guard_fitsDepth
  simp only [laneTest,Term.implies,Term.FitsAddr,Term.equal_fitsAddr]
  refine ⟨⟨selectTerm_fitsAddr _ _ _ _ _ (by decide),?_⟩,?_,?_⟩ <;>
    simp [flagTerm,Term.FitsAddr,depth,portExpr,Port.expr]

/-- Three lexical branch/loop levels and eight arithmetic levels suffice for every
profile, regardless of the histogram, route count, repeated copies and wire offsets. -/
theorem profileGen_fitsDepth (base off copies : ℕ) (s : Port) (w : ℕ) (hist : List ℕ)
    (routes : List Route) : (profileGen base off copies s w hist routes).FitsDepth 8 3 := by
  refine ⟨rangeGen_fitsDepth .., sequence_fitsDepth _ ?_, sequence_fitsDepth _ ?_⟩
  · intro x hx; obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
    exact termGen_fitsDepth ..
  · intro x hx; obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
    exact routeGen_fitsDepth ..

end CellSparse.Profile

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellRecordGuardsDepth
section
/-! # A fixed generator depth for all public directory records

The number of descriptors and the number of copies per cable may grow. The
generator's lexical and arithmetic depth remain bounded at three and eight.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro.Address (depth)

/-- The two scratch-management loops require just one control level;
neither wraps the profile checker in another loop. -/
theorem localFlags_fitsDepth {d h : ℕ} (len : ℕ) (s : Stmt) (hs : s.FitsDepth d h) (hh : 0 < h) :
    (localFlags len s).FitsDepth d h := by
  simpa only [localFlags, Stmt.FitsDepth, depth, Nat.zero_le, true_and, and_true, hh] using hs

/-- A single record has uniform depth for the fixed cell decoder. -/
theorem recordGuard_fitsDepth (boxes : List (List Factor)) (r : Record) :
    (recordGuard boxes r).FitsDepth 8 3 := by
  cases r with
  | zero c l p =>
    refine ⟨by decide, by simp [depth], by decide, by simp [depth], Term.guard_fitsDepth _ ?_ _⟩
    simp [Term.FitsAddr, Port.expr, depth]
  | equal c l p q =>
    refine ⟨by decide, by simp [depth], by decide, by simp [depth], Term.guard_fitsDepth _ ?_ _⟩
    simp [Term.equal_fitsAddr, Term.FitsAddr, Port.expr, depth]
  | profile c p w hist routes =>
    exact localFlags_fitsDepth _ _ (Profile.profileGen_fitsDepth ..) (by decide)
  | box id base copies stride => exact Term.guard_fitsDepth (.lit _) trivial _

/-- Sequential composition of arbitrarily many public records preserves the
fixed decoder depths, including each profile's flag initialization and disposal. -/
theorem Directory.recordGuards_fitsDepth (D : Directory) :
    D.recordGuards.FitsDepth 8 3 := by
  apply sequence_fitsDepth
  intro s hs
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hs
  exact recordGuard_fitsDepth D.boxes r

end CellSparse

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0235x1
section


-- SOURCE OAI.Computability.BorderVNP.CellBoxDepth
section
/-! # Address and control depths of repeated one-copy tables -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro.Address (depth)


private theorem rowTest_fitsAddr {α : Type} (off : NatExpr) (w : List ℕ) (p : α → Bool)
    (rows : List α) {d : ℕ} (hd : depth off + 2 ≤ d) :
    (rowTest (tableWires off w) p rows).FitsAddr d := by
  apply Term.any_fitsAddr
  intro t ht
  obtain ⟨z, _, hz⟩ := List.mem_filterMap.mp ht
  split at hz <;> simp_all only [Option.some.injEq, reduceCtorEq]
  subst t
  apply Profile.wordIs_fitsAddr
  intro a ha
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
  simp [depth]; omega

/-- All reads of a factor's presence test have bounded arithmetic depth. -/
theorem factorPass_fitsAddr (off copy : NatExpr) (f : Factor) {d : ℕ}
    (ho : depth off + 2 ≤ d) (hc : depth copy + 4 ≤ d) : (factorPass off copy f).FitsAddr d := by
  cases f with
  | truth w r => exact rowTest_fitsAddr off w id r ho
  | sign w r => exact rowTest_fitsAddr off w (fun _ => true) r ho
  | gadget w r => exact rowTest_fitsAddr off w (fun _ => true) r ho
  | unary i p =>
    rw [factorPass, Term.equal_fitsAddr]
    simp [Term.FitsAddr, Port.expr, depth]; omega

/-- The sign test has the same wire addressing as the presence test. -/
theorem factorSign_fitsAddr (off : NatExpr) (f : Factor) {d : ℕ} (ho : depth off + 2 ≤ d) :
    (factorSign off f).FitsAddr d := by
  cases f <;> first | exact rowTest_fitsAddr _ _ _ _ ho | trivial

/-- Testing a gadget position requires only two additional address-expression levels. -/
theorem factorSelect_fitsAddr (off : NatExpr) (id : ℕ) (f : Factor) {d : ℕ} (ho : depth off + 2 ≤ d) :
    (factorSelect off id f).FitsAddr d := by
  cases f with
  | gadget w r => exact rowTest_fitsAddr off w (fun a => decide (a = id)) r ho
  | _ => trivial

/-- The range check uses the same address depth as the identifier test. -/
theorem rangeTerm_fitsAddr (limit : ℕ) (off : NatExpr) (f : Factor) {d : ℕ} (ho : depth off + 2 ≤ d) :
    (rangeTerm limit off f).FitsAddr d := by
  cases f <;> first | exact rowTest_fitsAddr _ _ _ _ ho | trivial

private theorem fragment_depth (b : BoxBlock) (start : ℕ) (body : FactorBody) {d h : ℕ}
    (hh : 0 < h)
    (hb : ∀ f j off i, depth j ≤ 3 → depth off ≤ 2 → depth i = 0 →
      (body f j off i).FitsDepth d (h-1)) : (b.fragment start body).FitsDepth d h := by
  refine ⟨hh, Nat.zero_le _, sequence_fitsDepth _ ?_⟩
  intro s hs
  obtain ⟨fj, _, rfl⟩ := List.mem_map.mp hs
  exact hb _ _ _ _ (by simp [depth]) (by simp [depth]) rfl

/-- A public box descriptor adds one loop, its generated offset has depth two, and its
global row index has depth three. Sequences of such blocks require no additional levels. -/
theorem sweep_fitsDepth (body : FactorBody) (blocks : List BoxBlock) (start : ℕ) {d h : ℕ}
    (hh : 0 < h)
    (hb : ∀ f j off i, depth j ≤ 3 → depth off ≤ 2 → depth i = 0 →
      (body f j off i).FitsDepth d (h-1)) : (sweep body blocks start).FitsDepth d h := by
  induction blocks generalizing start with
  | nil => trivial
  | cons b bs ih => exact ⟨fragment_depth b start body hh hb, ih _⟩

/-- The full signed factor sweep fits the fixed generator. -/
theorem factorSweep_fitsDepth (D : Directory) (aux : ℕ) :
    (sweep (factorBody aux) D.blocks 0).FitsDepth 8 3 := by
  apply sweep_fitsDepth _ _ _ (by decide)
  intro f j off i _ hoff hi
  let a := NatExpr.add (.lit aux) off
  have ha : depth a + 2 ≤ 8 := by simp [a, depth]; omega
  exact ⟨Term.guard_fitsDepth _ (factorPass_fitsAddr a i (f.shift aux) ha (by omega)) _,
    Term.emit_fitsDepth _ (factorSign_fitsAddr a (f.shift aux) ha) _ _, trivial⟩

/-- A private range guard consumes just the box loop, independently of table dimensions. -/
theorem Directory.rangeGuard_fitsDepth (D : Directory) : D.rangeGuard.FitsDepth 8 3 := by
  apply sweep_fitsDepth _ _ _ (by decide)
  intro f _ off _ _ hoff _
  exact Term.guard_fitsDepth _ (rangeTerm_fitsAddr _ off f (by omega)) _

/-- Box-copy traversal plus the count-row loop and comparison fit the decoder's three levels. -/
theorem Gadget.steps_fitsDepth (D : Directory) (cap aux id : ℕ) :
    (sweep (stepBody cap aux id) D.blocks 0).FitsDepth 8 3 := by
  apply sweep_fitsDepth _ _ _ (by decide)
  intro f j off i hj hoff _
  apply Prefix.stepGen_fitsDepth _ _ _ _ (by omega) _ (by decide)
  apply factorSelect_fitsAddr
  simp [depth]
  omega

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellRecordGuardsSize
section
/-! # Size of the public generator for all sparse record guards

The generator syntax lists each descriptor once. Scratch flags, copy loops
and lane loops affect the sizes of binary fields without replicating the
descriptor in the public stream.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Static nodes needed to add two scoped scratch-management loops. -/
theorem mass_localFlags (len : ℕ) (s : Stmt) : (localFlags len s).mass = 12 + s.mass := by
  simp [localFlags, Stmt.mass, NatExpr.mass]; omega

/-- A public record's static description bound. The numerical copy and lane
multiplicities affect only the binary fields in the emitted command. -/
def Record.guardMassBound : Record → ℕ
  | .profile _ _ w hist routes => 12 + 10000*(w+1)*(hist.length+routes.length+1)
  | _ => 1024

/-- A record's generator uses only the bounded static template above. -/
theorem recordGuard_mass_le (boxes : List (List Factor)) (r : Record) :
    (recordGuard boxes r).mass ≤ r.guardMassBound := by
  cases r with
  | zero c l p =>
    let t := (Term.wire (p.expr (.index 1) (.index 0))).not
    have h := t.guard_mass_le
    change 2+(2+t.guard.mass) ≤ 1024
    have ht : t.mass = 11 := rfl
    omega
  | equal c l p q =>
    let t := (Term.wire (p.expr (.index 1) (.index 0))).equal (.wire (q.expr (.index 1) (.index 0)))
    have h := t.guard_mass_le
    change 2+(2+t.guard.mass) ≤ 1024
    have ht : t.mass = 45 := rfl
    omega
  | profile c p w hist routes =>
    rw [recordGuard, profileRow, mass_localFlags]
    exact Nat.add_le_add_left (Profile.profileGen_mass_le ..) _
  | box id base copies stride =>
    change 3 ≤ 1024
    decide

/-- The serialized descriptor stream is linear in the total number of static
record nodes times the binary digit length of the largest numeric field. -/
theorem Directory.recordGuards_code_le (D : Directory) :
    D.recordGuards.code.length ≤
      (D.records.length + (D.records.map Record.guardMassBound).sum + 1) *
        (2*D.recordGuards.field.size+10) := by
  apply (Stmt.code_length_le _).trans
  apply Nat.mul_le_mul_right
  rw [Directory.recordGuards, mass_sequence, List.length_map, List.map_map]
  have h (rs : List Record) :
      (rs.map (Stmt.mass ∘ recordGuard D.boxes)).sum ≤ (rs.map Record.guardMassBound).sum := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      exact Nat.add_le_add (recordGuard_mass_le D.boxes r) ih
  exact Nat.add_le_add_right (Nat.add_le_add_left (h D.records) _) _

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellDirectoryRecords
section
/-! # Static syntax of the public wiring records -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Nodes for the public wiring and profile rows, counting each static row once. -/
def Directory.recordMass (D : Directory) : ℕ :=
  D.records.length + (D.records.map Record.guardMassBound).sum + 1

/-- The numeric iteration counts do not multiply the syntax of a wiring row. -/
theorem Directory.recordGuards_mass_le (D : Directory) : D.recordGuards.mass ≤ D.recordMass := by
  rw [recordGuards, mass_sequence, List.length_map, List.map_map]
  have h (rs : List Record) :
      (rs.map (Stmt.mass ∘ recordGuard D.boxes)).sum ≤ (rs.map Record.guardMassBound).sum := by
    induction rs with
    | nil => rfl
    | cons r rs ih => exact Nat.add_le_add (recordGuard_mass_le D.boxes r) ih
  exact Nat.add_le_add_right (Nat.add_le_add_left (h _) _) _

/-- Scoping temporary guesses adds only the count of allocated flags to the numeric fields. -/
theorem field_localFlags (len : ℕ) (s : Stmt) :
    (localFlags len s).field = max len s.field := by
  simp [localFlags, Stmt.field, NatExpr.field, max_comm]

theorem portFields {M B : ℕ} {p : Port} (hp : Profile.PortBound M p)
    (hM : M ≤ B) (hB : 1 ≤ B) : (p.expr (.index 1) (.index 0)).field ≤ B := by
  rcases hp with ⟨hb,hc,hl⟩
  simp only [Port.expr, NatExpr.field, max_le_iff]
  omega

/-- The largest wiring literal comes either from a bounded public port or from the
locally allocated prefix rectangle for a histogram. -/
theorem recordGuard_field_le (boxes : List (List Factor)) (r : Record) {M : ℕ}
    (hr : r.GuardBound M) : (recordGuard boxes r).field ≤ 100*(M+2)^3+1 := by
  let B := 100*(M+2)^3+1
  have hB : M+10 ≤ B := by dsimp [B]; nlinarith [Nat.zero_le (M^2), Nat.zero_le (M^3)]
  change _ ≤ B
  cases r with
  | zero c l p =>
    obtain ⟨hc,hl,hp⟩ := hr
    apply max_le (hc.trans (by omega)) (max_le (hl.trans (by omega)) (Term.guard_field_le _ ?_ ?_))
    · exact portFields hp (by omega) (by omega)
    · change 2 ≤ B; omega
  | equal c l p q =>
    obtain ⟨hc,hl,hp,hq⟩ := hr
    apply max_le (hc.trans (by omega)) (max_le (hl.trans (by omega)) (Term.guard_field_le _ ?_ ?_))
    · rw [Term.fields_equal]
      exact ⟨portFields hp (by omega) (by omega), portFields hq (by omega) (by omega)⟩
    · change 9 ≤ B; omega
  | box id base c stride => exact Nat.zero_le _
  | profile c p w hist routes =>
    obtain ⟨hc,hw,hh,_,hs,hr⟩ := hr
    have hn : Profile.auxSize c hist.length ≤ (M+1)^3 := by
      change hist.length*((c+1)*(c+1)) ≤ _
      calc
        _ ≤ (M+1)*((M+1)*(M+1)) := by gcongr; omega
        _ = _ := by ring
    rw [recordGuard,profileRow,field_localFlags]
    apply max_le (hn.trans ?_) (Profile.profileGen_field_le (Nat.zero_le _) hn hc hw hh hs hr)
    nlinarith [Nat.zero_le (M^2), Nat.zero_le (M^3)]

/-- All wiring rows obey a common cubic literal bound. -/
theorem Directory.recordGuards_field_le (D : Directory) {M : ℕ} (h : ∀ r ∈ D.records, r.GuardBound M) :
    D.recordGuards.field ≤ 100*(M+2)^3+1 := by
  apply field_sequence_le
  intro s hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
  exact recordGuard_field_le _ _ (h _ hr)

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellDirectoryDepth
section
/-! # A single bounded-depth decoder for complete cell programs

Local subtotal flags and copy loops reuse the same control levels. The
outer private-wire guessing loop ends before any checking begins.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro.Address (depth)

private theorem allFits (l : List Term) (d : ℕ) (h : ∀ t ∈ l, t.FitsAddr d) :
    (Term.all l).FitsAddr d := by
  induction l with
  | nil => trivial
  | cons t ts ih => exact ⟨h t List.mem_cons_self, ih (fun u hu => h u (.tail _ hu))⟩

/-- Comparing the announced binary subtotal to the selected final count
uses a loop followed by one bounded conditional. -/
theorem finishCount_fitsDepth (base off cap : ℕ) (bits : List ℕ) :
    (finishCount base off cap bits).FitsDepth 8 3 := by
  have hflag : (Prefix.flagTerm base cap (.lit cap) (.index 0)).FitsAddr 8 := by
    simp [Prefix.flagTerm, Term.FitsAddr, depth]
  have hbits : (digitChecks off bits (.index 0)).FitsAddr 8 := by
    apply allFits
    intro t ht
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp ht
    simp [Term.equal_fitsAddr, Term.FitsAddr, depth]
  refine ⟨by decide, by simp [depth], by decide, by simp [depth], Term.guard_fitsDepth _ ?_ _,
    Term.guard_fitsDepth (Term.not _) hflag _⟩
  exact ⟨hflag,hbits⟩

/-- Each subtotal row uses the same finite-depth decoder as the original
signed and Boolean factor scans, independently of its copy count. -/
theorem Gadget.row_fitsDepth (D : Directory) (id : ℕ) (bits : List ℕ) :
    (Gadget.row D id bits).FitsDepth 8 3 := by
  apply localFlags_fitsDepth _ _ _ (by decide)
  exact ⟨Prefix.initGen_fitsDepth 0 D.visitCount 8 3 (by decide) (by decide),
    Gadget.steps_fitsDepth D _ _ id, finishCount_fitsDepth 0 _ _ bits⟩

/-- Full program depth bound, covering physical wire guesses, public records,
the signed factor sweep, range tests, and every announced gadget subtotal. -/
theorem Directory.program_fitsDepth (D : Directory) (privateWires : ℕ) :
    (D.program privateWires).FitsDepth 8 3 := by
  refine ⟨⟨by decide, by simp [depth], trivial⟩, D.recordGuards_fitsDepth,
    factorSweep_fitsDepth D 0, D.rangeGuard_fitsDepth, sequence_fitsDepth _ ?_⟩
  intro s hs
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp hs
  exact Gadget.row_fitsDepth D z.2 z.1

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellGadgetRowsCompact
section
/-! # Static descriptor costs for the reported subtotals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

namespace Gadget

/-- The one-hot rectangle and its copy loops remain symbolic; a subtotal row has one
static box scan plus a linear number of nodes in the binary output width. -/
theorem row_mass_le (D : Directory) (id : ℕ) (bits : List ℕ) {S : ℕ}
    (h : (sweep (stepBody D.visitCount ((D.visitCount+1)^2) id) D.blocks 0).mass ≤ S) :
    (row D id bits).mass ≤ S + 999*(bits.length+1) := by
  rw [row,mass_localFlags]
  have hi := Prefix.initGen_mass_le 0 D.visitCount
  have hf := finishCount_mass_le 0 ((D.visitCount+1)^2) D.visitCount bits
  simp only [checker,Stmt.mass,← pow_two]
  omega

private theorem init_field {cap B : ℕ} (hc : cap+1 ≤ B) (hB : 2 ≤ B) :
    (Prefix.initGen 0 cap).field ≤ B := by
  let t := Prefix.flagTerm 0 cap (.lit 0) (.index 0)
  have h : t.Fields B := by simp [t,Prefix.flagTerm,Term.Fields,NatExpr.field,hc]
  change max (cap+1) (max (max 0 0) (max t.guard.field t.not.guard.field)) ≤ B
  apply max_le hc (max_le (by simp) ?_)
  exact max_le (Term.guard_field_le _ h (by change 1 ≤ B; omega)) (Term.guard_field_le _ h hB)

/-- Field widths for a single subtotal scan, including the quadratic flag offset. -/
theorem row_field_le (D : Directory) (id : ℕ) (bits : List ℕ) {M : ℕ}
    (hc : D.visitCount ≤ M) (hb : bits.length ≤ M) (ha : ∀ a ∈ bits, a ≤ M)
    (hscan : (sweep (stepBody D.visitCount ((D.visitCount+1)^2) id) D.blocks 0).field ≤ 10000*(M+2)^3) :
    (row D id bits).field ≤ 10000*(M+2)^3 := by
  let B := 10000*(M+2)^3
  have hdim : 16*M+20+(M+1)^2 ≤ B := by
    dsimp [B]; nlinarith [Nat.zero_le (M^2),Nat.zero_le (M^3)]
  have haux : (D.visitCount+1)^2 ≤ (M+1)^2 := by gcongr
  rw [row,field_localFlags]
  simp only [checker,Stmt.field,← pow_two]
  apply max_le (haux.trans (by omega)) (max_le (init_field (by omega) (by omega)) (max_le hscan ?_))
  exact finishCount_field_le 0 _ _ _ (Nat.zero_le _) (by omega) (fun a h => by have := ha a h; omega) (by omega)

end Gadget

/-- Total number of digits explicitly named in all binary gadget reports. -/
def Directory.reportWidth (D : Directory) : ℕ := (D.reportedCounts.map List.length).sum

private theorem sum_zip_le {α : Type} (xs : List α) (f : α × ℕ → ℕ) (w : α → ℕ)
    (S : ℕ) (h : ∀ z ∈ xs.zipIdx, f z ≤ S + 999*(w z.1+1)) :
    (xs.zipIdx.map f).sum ≤ xs.length*S + 999*((xs.map w).sum + xs.length) := by
  have hh (ys : List (α × ℕ)) (hf : ∀ z ∈ ys, f z ≤ S+999*(w z.1+1)) :
      (ys.map f).sum ≤ ys.length*S + 999*((ys.map (w ∘ Prod.fst)).sum + ys.length) := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      have h₁ := hf y List.mem_cons_self
      have h₂ := ih (fun z hz => hf z (.tail _ hz))
      simp only [List.map_cons,List.sum_cons,Function.comp_apply,List.length_cons]
      rw [Nat.succ_mul ys.length S]
      omega
  have eq : xs.zipIdx.map (w ∘ Prod.fst) = xs.map w := by rw [← List.map_map,List.zipIdx_map_fst]
  simpa only [List.length_zipIdx,eq] using hh _ h

/-- Each ID incurs one static scan; the final comparisons also account for the
sum of the named report widths, without padding them to the maximum width. -/
theorem Directory.subtotalGuards_mass_le (D : Directory) (S : ℕ)
    (h : ∀ id, (sweep (Gadget.stepBody D.visitCount ((D.visitCount+1)^2) id) D.blocks 0).mass ≤ S) :
    D.subtotalGuards.mass ≤ D.reportedCounts.length*S + 1000*(D.reportWidth + D.reportedCounts.length+1) := by
  rw [subtotalGuards,mass_sequence,List.length_map,List.length_zipIdx,List.map_map]
  have bound := sum_zip_le D.reportedCounts (fun z => (Gadget.row D z.2 z.1).mass) List.length S
    (fun z _ => Gadget.row_mass_le D z.2 z.1 (h z.2))
  change _ ≤ _ + 1000*((D.reportedCounts.map List.length).sum + D.reportedCounts.length+1)
  exact (Nat.add_le_add_right (Nat.add_le_add_left bound _) _).trans (by omega)

/-- All report rows use the same numeric scale as their one-copy factor scans. -/
theorem Directory.subtotalGuards_field_le (D : Directory) {M : ℕ} (hc : D.visitCount ≤ M)
    (hb : ∀ bits ∈ D.reportedCounts, bits.length ≤ M ∧ ∀ a ∈ bits, a ≤ M)
    (hscan : ∀ id, (sweep (Gadget.stepBody D.visitCount ((D.visitCount+1)^2) id) D.blocks 0).field ≤
      10000*(M+2)^3) : D.subtotalGuards.field ≤ 10000*(M+2)^3 := by
  apply field_sequence_le
  intro t ht
  obtain ⟨⟨bits,id⟩,hi,rfl⟩ := List.mem_map.mp ht
  obtain ⟨hl,ha⟩ := hb bits (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hi))
  exact Gadget.row_field_le _ _ _ hc hl ha (hscan id)

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellDirectoryCompact
section
/-! # Static description size of the complete sparse cell validator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- One static site-box sweep. Only the one-copy tables and per-block headers enter
this quantity. The private copy multiplicity is stored as a single literal. -/
def Directory.boxMass (D : Directory) : ℕ := sweepMass (fun f => 10000*f.staticMass) D.blocks

/-- One range scan, one scan per reported gadget ID, and their binary count digits. -/
def Directory.gadgetMass (D : Directory) : ℕ :=
  (D.reportedCounts.length+1)*D.boxMass + 1000*(D.reportWidth+D.reportedCounts.length+1)

/-- Static nodes in the complete validator, including private-wire guessing, all
public wiring guards, the signed factor checks, and all reported subtotal checks. -/
theorem Directory.program_mass_le (D : Directory) (p : ℕ) :
    (D.program p).mass ≤ D.recordMass + D.boxMass + D.gadgetMass + 10 := by
  have hf : (sweep (factorBody 0) D.blocks 0).mass ≤ D.boxMass :=
    sweep_mass_le _ _ _ _ (fun _ _ f _ idx off copy _ ho hi => factorBody_mass_le 0 f idx off copy ho hi)
  have hr : D.rangeGuard.mass ≤ D.boxMass :=
    sweep_mass_le _ _ _ _ (fun _ _ f _ _ off _ _ ho _ => rangeBody_mass_le D.reportedCounts.length f off ho)
  have ht := D.subtotalGuards_mass_le D.boxMass (fun id => sweep_mass_le _ _ _ _
    (fun _ _ f _ idx off copy hj ho _ => Gadget.stepBody_mass_le _ _ id f idx off copy hj ho))
  have hp := D.recordGuards_mass_le
  simp only [program,checkAssignment,countGuards,Stmt.mass,NatExpr.mass,gadgetMass]
  rw [Nat.succ_mul D.reportedCounts.length D.boxMass]
  omega

/-- Source-level numeric restrictions on the complete sparse directory. Bounds on
table arities and row counts control generated Boolean temporary addresses. -/
structure Directory.CompactFields (D : Directory) (p M : ℕ) : Prop where
  /-- Number of initial private wire guesses. -/
  privateWires : p ≤ M
  /-- End of the global occurrence index range for the sparse box traversal. -/
  visits : D.visitCount ≤ M
  /-- Numeric data of public zero, equality and profile descriptors. -/
  records : ∀ r ∈ D.records, r.GuardBound M
  /-- Numeric fields on each resolved one-copy box and its local factor tables. -/
  boxes : ∀ b ∈ D.blocks, b.HeaderBound M ∧ ∀ f ∈ b.factors, f.FieldBound M
  /-- Each binary report has at most the stated number of digits and its wire
  addresses are within the supplied numeric scale. -/
  reports : ∀ bits ∈ D.reportedCounts, bits.length ≤ M ∧ ∀ a ∈ bits, a ≤ M

/-- Each literal in the complete generator is polynomially bounded by the physical
directory parameters, including fields introduced by the private flag rectangles. -/
theorem Directory.program_field_le (D : Directory) (p : ℕ) {M : ℕ} (h : D.CompactFields p M) :
    (D.program p).field ≤ 10000*(M+2)^3 := by
  let B := 10000*(M+2)^3
  have hM : M ≤ B := by dsimp [B]; nlinarith [Nat.zero_le (M^2),Nat.zero_le (M^3)]
  have hbox := fun b hb => (h.boxes b hb).1
  have visit : 0+(D.blocks.map fun b => b.copies*b.factors.length).sum ≤ M := by simpa only [Nat.zero_add,Directory.visitCount] using h.visits
  have hf := sweep_field_le D.blocks (factorBody 0) 0 hM visit hbox
    (fun b hb f hf idx off copy _ ho hi => factorBody_field_le 0 f idx off copy ((h.boxes b hb).2 _ hf)
      (Nat.zero_le _) ho hi)
  have hr : D.rangeGuard.field ≤ B := sweep_field_le _ _ _ hM visit hbox
    (fun b hb f hf _ off _ _ ho _ => rangeBody_field_le D.reportedCounts.length f off ((h.boxes b hb).2 _ hf) ho)
  have ht := D.subtotalGuards_field_le h.visits h.reports (fun id => sweep_field_le _ _ _ hM visit hbox
    (fun b hb f hf idx off copy hj ho _ => Gadget.stepBody_field_le _ _ id f idx off copy ((h.boxes b hb).2 _ hf)
      h.visits (by gcongr; exact h.visits) hj ho))
  have hrec := D.recordGuards_field_le h.records
  have hsmall : 100*(M+2)^3+1 ≤ B := by
    dsimp [B]; nlinarith [Nat.zero_le (M^2), Nat.zero_le (M^3)]
  exact max_le (max_le (h.privateWires.trans hM) (Nat.zero_le _))
    (max_le (hrec.trans hsmall) (max_le hf (max_le hr ht)))

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellDirectoryBudget
section
/-! # Execution budget of the complete signed cell validator

Source-level bounds on the actual directory fields imply bounds on all addresses
reached by private copies. The resulting degree-ten clock accounts for wire
guesses, every local scratch rectangle, all checks and the signed factor sweep.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

/-- Compact directory fields bound all addresses of all expanded factor occurrences,
including copies of a repeated box and outer reported-use wires. -/
theorem Directory.CompactFields.boxBounds {D : Directory} {p M : ℕ} (h : D.CompactFields p M) :
    D.BoxBounds M (4*(M+1)^3) := by
  intro o ho
  rw [← D.blocks_visits] at ho
  obtain ⟨b,hb,ho⟩ := List.mem_flatMap.mp ho
  obtain ⟨i,hi,ho'⟩ := List.mem_flatMap.mp ho
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ho'
  obtain ⟨hbase,hstride,hcopies,_⟩ := (h.boxes b hb).1
  have hiM := (List.mem_range.mp hi).le.trans hcopies
  obtain ⟨ht,hf'⟩ := (h.boxes b hb).2 f hf
  refine ⟨ht,?_⟩
  have addr (x : ℕ) (hx : x ≤ M) : b.base + i*b.stride + x ≤ 4*(M+1)^3 := by
    calc
      _ ≤ M + M*M + M := by gcongr
      _ ≤ _ := by nlinarith only [Nat.zero_le M,Nat.zero_le (M^2),Nat.zero_le (M^3)]
  cases f with
  | truth ws rs | sign ws rs | gadget ws rs => exact fun w hw => addr w (hf' w hw)
  | unary w port =>
    obtain ⟨hw,hpb,hpc,_⟩ := hf'
    refine ⟨addr w hw,?_⟩
    calc
      _ = port.base + i*port.copyStride := by simp [Port.atBit]
      _ ≤ M + M*M := by gcongr
      _ ≤ _ := by nlinarith only [Nat.zero_le M,Nat.zero_le (M^2),Nat.zero_le (M^3)]

/-- Complete private binary instruction-stream length for the actual generated
program, in terms of the compact field, descriptor-count and subtotal-count bounds. -/
theorem Directory.program_work_polynomial (D : Directory) (p : ℕ) (env : List ℕ) (M : ℕ)
    (h : D.CompactFields p M) (hr : D.records.length ≤ M) (hg : D.reportedCounts.length ≤ M) :
    work (D.program p) env ≤ 30000*(M+2)^10 := by
  let A := 4*(M+1)^3
  have hM : M ≤ A := by dsimp [A]; nlinarith only [Nat.zero_le M,Nat.zero_le (M^2),Nat.zero_le (M^3)]
  have hguess : work (.loop (.lit p) (.fixed .guess)) env = 2*p := by
    simp [work_loop,NatExpr.eval,Op.bits,List.map_const',Nat.mul_comm]
  have hw := D.recordGuards_work_le env M h.records
  have hb := h.boxBounds
  have hf := factorSweep_work_le D 0 env hb
  have hrg := D.rangeGuard_work_le env hb
  have hs := D.subtotalGuards_work_polynomial env hb h.visits hg le_rfl (fun bits hbits =>
    ⟨(h.reports bits hbits).1, fun b hbit => ((h.reports bits hbits).2 b hbit).trans hM⟩)
  simp only [Directory.program,Directory.checkAssignment,Directory.countGuards,work_seq,hguess]
  calc
    _ ≤ 2*M + (M*(16000*(M+2)^9) +
          (M*(2*guardCost A (factorNodeBound M)) + (M*guardCost A (factorNodeBound M) + 5000*(M+2)^8))) := by
      apply Nat.add_le_add (Nat.mul_le_mul_left _ h.privateWires)
      apply Nat.add_le_add (hw.trans (Nat.mul_le_mul_right _ hr))
      apply Nat.add_le_add (by simpa [A] using hf.trans (Nat.mul_le_mul_right _ h.visits))
      exact Nat.add_le_add (hrg.trans (Nat.mul_le_mul_right _ h.visits)) hs
    _ ≤ _ := by
      dsimp [guardCost,factorNodeBound,A]
      nlinarith only [Nat.zero_le M,Nat.zero_le (M^2),Nat.zero_le (M^3),Nat.zero_le (M^4),Nat.zero_le (M^5),
        Nat.zero_le (M^6),Nat.zero_le (M^7),Nat.zero_le (M^8),Nat.zero_le (M^9),Nat.zero_le (M^10)]

/-- Every execution branch of the decoded private cell program has this polynomial
clock, including the unary read offsets and terminal fetch. -/
theorem Directory.program_budget_polynomial (D : Directory) (p : ℕ) (env : List ℕ) (M : ℕ)
    (h : D.CompactFields p M) (hr : D.records.length ≤ M) (hg : D.reportedCounts.length ≤ M) :
    budget ((D.program p).expand env) ≤ 150000*(M+2)^10 + 2 := by
  apply (budget_le _).trans
  change 5 * work (D.program p) env + 2 ≤ _
  rw [show 150000 = 5*30000 by decide, Nat.mul_assoc]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (D.program_work_polynomial p env M h hr hg)) _

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellDirectoryWire
section
/-! # Typed sparse packets at the team-to-private boundary

Lists are prefixed by their numbers of entries. All natural fields are binary
records. Box contents occur once in the directory, independent of the number
of times or copies in which a box is visited. External wire values occupy a
separate private input stack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

/-- Length followed by the concatenation of the elements' word sequences. -/
def fieldList {α : Type} (enc : α → List ℕ) (xs : List α) : List ℕ :=
  xs.length :: xs.flatMap enc

/-- Three word fields for a possibly strided assignment-bank port. -/
def port (p : Port) : List ℕ := [p.base,p.copyStride,p.laneStride]

/-- One profile route uses two scalar fields and two ports. -/
def route (r : Route) : List ℕ := [r.term,r.lanes] ++ port r.original ++ port r.compact

/-- One length-prefixed vector of scalar words. -/
def vector (xs : List ℕ) : List ℕ := xs.length :: xs

/-- Tagged representation of one private factor, including its one-copy table. -/
def factor : Factor → List ℕ
  | .truth ws rs => [0] ++ vector ws ++ vector (rs.map Bool.toNat)
  | .sign ws rs => [1] ++ vector ws ++ vector (rs.map Bool.toNat)
  | .gadget ws rs => [2] ++ vector ws ++ vector rs
  | .unary i p => [3,i] ++ port p

/-- Tagged representation of a public sparse record. -/
def record : Record → List ℕ
  | .zero c l p => [0,c,l] ++ port p
  | .equal c l p q => [1,c,l] ++ port p ++ port q
  | .box id base c stride => [2,id,base,c,stride]
  | .profile c p w hist rs => [3,c] ++ port p ++ [w] ++ vector hist ++ fieldList route rs

/-- Complete compact word input to the private evaluator. -/
def words (D : Directory) (privateWires : ℕ) : List ℕ :=
  [privateWires] ++ fieldList (fieldList factor) D.boxes ++ fieldList record D.records ++
    fieldList vector D.reportedCounts

/-- Actual bit framing consumed by the private stack machine. -/
def bits (D : Directory) (privateWires : ℕ) : List Bool :=
  CellMacro.Generator.records ((words D privateWires).map Nat.bits)

/-- The single packed burst delimits the typed packet and leaves external
assignment bits in their physical stack order. -/
def input (D : Directory) (privateWires : ℕ) (external : List Bool) : List Bool :=
  RationalHitting.StackLanguage.codeWord (bits D privateWires) ++ external

/-- A word parser may consume a prefix and return the untouched suffix. -/
abbrev Parser (α : Type) := List ℕ → Option (α × List ℕ)

/-- Read a scalar from the stream. -/
def scalar : Parser ℕ
  | [] => none
  | x::xs => some (x,xs)

/-- Run an element parser exactly the indicated number of times. -/
def many {α : Type} (p : Parser α) : ℕ → Parser (List α)
  | 0, xs => some ([],xs)
  | n+1, xs => do
    let (a,xs) ← p xs
    let (as,xs) ← many p n xs
    return (a::as,xs)

/-- Parse a length-prefixed list without consuming following fields. -/
def list {α : Type} (p : Parser α) : Parser (List α) := fun xs => do
  let (n,xs) ← scalar xs
  many p n xs

private theorem many_append {α : Type} (enc : α → List ℕ) (p : Parser α)
    (h : ∀ a rest, p (enc a ++ rest) = some (a,rest)) (as : List α) (rest : List ℕ) :
    many p as.length (as.flatMap enc ++ rest) = some (as,rest) := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [many, List.append_assoc, h, ih]

/-- Exact prefix/suffix behavior of a framed list parser. -/
theorem list_append {α : Type} (enc : α → List ℕ) (p : Parser α)
    (h : ∀ a rest, p (enc a ++ rest) = some (a,rest)) (as : List α) (rest : List ℕ) :
    list p (fieldList enc as ++ rest) = some (as,rest) := by
  simpa [list,fieldList,scalar] using many_append enc p h as rest

private theorem vector_append (xs rest : List ℕ) :
    list scalar (vector xs ++ rest) = some (xs,rest) := by
  simpa [fieldList,vector] using list_append (fun a : ℕ => [a]) scalar (fun _ _ => rfl) xs rest

/-- Decode a three-word port. -/
def readPort : Parser Port
  | a::b::c::xs => some (⟨a,b,c⟩,xs)
  | _ => none

private theorem port_append (p : Port) (rest : List ℕ) : readPort (port p ++ rest) = some (p,rest) := rfl

/-- Decode both ports and scalar fields of a route. -/
def readRoute : Parser Route
  | t::l::xs => do
    let (p,xs) ← readPort xs
    let (q,xs) ← readPort xs
    return (⟨t,l,p,q⟩,xs)
  | _ => none

private theorem route_append (r : Route) (rest : List ℕ) : readRoute (route r ++ rest) = some (r,rest) := by
  simp [readRoute, route, List.append_assoc, port_append]

def booleans (xs : List ℕ) : Option (List Bool) :=
  xs.mapM fun x => if x = 0 then some false else if x = 1 then some true else none

private theorem booleans_map (xs : List Bool) : booleans (xs.map Bool.toNat) = some xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [booleans] at ih ⊢ <;> rw [ih] <;> rfl

/-- Reject unknown factor tags and Boolean rows with non-Boolean scalar words. -/
def readFactor : Parser Factor
  | 0::xs => do
    let (ws,xs) ← list scalar xs
    let (rs,xs) ← list scalar xs
    return (.truth ws (← booleans rs),xs)
  | 1::xs => do
    let (ws,xs) ← list scalar xs
    let (rs,xs) ← list scalar xs
    return (.sign ws (← booleans rs),xs)
  | 2::xs => do
    let (ws,xs) ← list scalar xs
    let (rs,xs) ← list scalar xs
    return (.gadget ws rs,xs)
  | 3::i::xs => do
    let (p,xs) ← readPort xs
    return (.unary i p,xs)
  | _ => none

private theorem factor_append (f : Factor) (rest : List ℕ) : readFactor (factor f ++ rest) = some (f,rest) := by
  cases f <;> simp [readFactor,factor,List.append_assoc,vector_append,booleans_map,port_append]

/-- Decode a sparse record and retain all following words. -/
def readRecord : Parser Record
  | 0::c::l::xs => do
    let (p,xs) ← readPort xs
    return (.zero c l p,xs)
  | 1::c::l::xs => do
    let (p,xs) ← readPort xs
    let (q,xs) ← readPort xs
    return (.equal c l p q,xs)
  | 2::id::base::c::stride::xs => some (.box id base c stride,xs)
  | 3::c::xs => do
    let (p,xs) ← readPort xs
    let (w,xs) ← scalar xs
    let (hist,xs) ← list scalar xs
    let (rs,xs) ← list readRoute xs
    return (.profile c p w hist rs,xs)
  | _ => none

theorem record_append (r : Record) (rest : List ℕ) : readRecord (record r ++ rest) = some (r,rest) := by
  cases r <;> simp [readRecord,record,List.append_assoc,port_append,scalar,vector_append,list_append route _ route_append]

/-- Decode the public row stream, private one-copy descriptions, and reported
subtotal addresses. A well-formed packet has no trailing words. -/
def parse : List ℕ → Option (ℕ × Directory) := fun xs => do
  let (priv,xs) ← scalar xs
  let (boxes,xs) ← list (list readFactor) xs
  let (rs,xs) ← list readRecord xs
  let (reports,xs) ← list (list scalar) xs
  if xs.isEmpty then return (priv,⟨boxes,rs,reports⟩) else none

/-- The parser recovers the complete original directory, with all offsets and multiplicities. -/
theorem parse_words (D : Directory) (priv : ℕ) : parse (words D priv) = some (priv,D) := by
  have hbox := list_append factor readFactor factor_append
  have h1 := list_append (fieldList factor) (list readFactor) hbox D.boxes
  have h2 := list_append record readRecord record_append D.records
  have h3 := list_append vector (list scalar) vector_append D.reportedCounts []
  simp [parse,words,List.append_assoc,scalar,h1,h2] at *
  exact h3 ▸ rfl

end CellSparse.Packet

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketFields
section
/-! # Numerical fields actually sent in a sparse private cell packet

The typed input stores full source data, including histogram values and gadget identifiers
that can disappear when their Boolean tests are compiled.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

/-- Raw factor data include every gadget ID in the stored local table. -/
def FactorFields (f : Factor) (U : ℕ) : Prop :=
  f.FieldBound U ∧ match f with
    | .gadget _ ids => ∀ id ∈ ids, id ≤ U
    | _ => True

/-- Raw records retain all advertised histogram integers and all four fields of every
box reference, even if the corresponding guard performs only a presence test. -/
def RecordFields (r : Record) (U : ℕ) : Prop :=
  r.GuardBound U ∧ match r with
    | .profile _ _ _ hist _ => ∀ count ∈ hist, count ≤ U
    | .box id base copies stride => id ≤ U ∧ base ≤ U ∧ copies ≤ U ∧ stride ≤ U
    | _ => True

/-- Bounds on scalar values and list prefixes of the *stored* directory. The box
conditions quantify over the entire private directory, including unreferenced tables. -/
structure RawFields (D : Directory) (p U : ℕ) : Prop where
  /-- Initial number of internal wire guesses. -/
  privateWires : p ≤ U
  /-- Length prefixes on the three top-level lists. -/
  lengths : D.boxes.length ≤ U ∧ D.records.length ≤ U ∧ D.reportedCounts.length ≤ U
  /-- Per-box factor count, key addresses, row IDs and original port fields. -/
  boxes : ∀ fs ∈ D.boxes, fs.length ≤ U ∧ ∀ f ∈ fs, FactorFields f U
  /-- Every original public record, including its count and range literals. -/
  records : ∀ r ∈ D.records, RecordFields r U
  /-- Width prefix and addresses of each reported binary word. -/
  reports : ∀ bs ∈ D.reportedCounts, bs.length ≤ U ∧ ∀ b ∈ bs, b ≤ U

abbrev Small (U : ℕ) (xs : List ℕ) : Prop := ∀ x ∈ xs, x ≤ max 3 U

private theorem small_cons {x U : ℕ} {xs : List ℕ} (hx : x ≤ max 3 U) (h : Small U xs) :
    Small U (x::xs) := by
  intro y hy; rcases List.mem_cons.mp hy with rfl | hy
  · exact hx
  · exact h y hy

private theorem small_append {U : ℕ} {xs ys : List ℕ} (h : Small U xs) (g : Small U ys) :
    Small U (xs++ys) := by
  intro x hx; rcases List.mem_append.mp hx with hx|hx
  · exact h x hx
  · exact g x hx

theorem small_list {α : Type} {U : ℕ} (f : α → List ℕ) (xs : List α)
    (hlen : xs.length ≤ U) (h : ∀ x ∈ xs, Small U (f x)) : Small U (fieldList f xs) := by
  apply small_cons (hlen.trans (le_max_right ..))
  intro i hi
  obtain ⟨x,hx,hi⟩ := List.mem_flatMap.mp hi
  exact h x hx i hi

private theorem small_vector {xs : List ℕ} {U : ℕ}
    (hl : xs.length ≤ U) (hs : Small U xs) : Small U (vector xs) :=
  small_cons (hl.trans (le_max_right ..)) hs

private theorem port_fields {p : Port} {U : ℕ} (hp : Profile.PortBound U p) : Small U (port p) := by
  rcases hp with ⟨hb,hc,hl⟩
  intro x hx
  simp only [port,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl <;> omega

theorem factor_fields (f : Factor) {U : ℕ} (h : FactorFields f U) : Small U (factor f) := by
  cases f with
  | truth ws rs | sign ws rs =>
    obtain ⟨⟨⟨hw,hr⟩,hws⟩,_⟩ := h
    apply small_append (small_append (by intro x hx; simp at hx; omega)
      (small_vector hw (fun i hi => (hws i hi).trans (le_max_right ..))))
    apply small_vector (by simpa using hr)
    intro i hi
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hi
    cases b with
    | false => exact (show 0 ≤ max 3 U from Nat.zero_le _)
    | true => exact (show 1 ≤ max 3 U by omega)
  | gadget ws ids =>
    obtain ⟨⟨⟨hw,hr⟩,hws⟩,hids⟩ := h
    exact small_append (small_append (by intro x hx; simp at hx; omega)
      (small_vector hw (fun i hi => (hws i hi).trans (le_max_right ..))))
      (small_vector hr (fun i hi => (hids i hi).trans (le_max_right ..)))
  | unary w p =>
    obtain ⟨⟨_,hw,hp⟩,_⟩ := h
    apply small_append _ (port_fields hp)
    intro x hx; simp at hx; omega

theorem record_fields (r : Record) {U : ℕ} (h : RecordFields r U) : Small U (record r) := by
  cases r with
  | zero c l p =>
    obtain ⟨⟨hc,hl,hp⟩,_⟩ := h
    exact small_append (by intro x hx; simp at hx; omega) (port_fields hp)
  | equal c l p q =>
    obtain ⟨⟨hc,hl,hp,hq⟩,_⟩ := h
    exact small_append (small_append (by intro x hx; simp at hx; omega) (port_fields hp)) (port_fields hq)
  | box id base c stride =>
    obtain ⟨_,hi,hb,hc,hs⟩ := h
    intro x hx; simp [record] at hx; omega
  | profile c p w hist rs =>
    obtain ⟨⟨hc,hw,hh,hr,hp,hrs⟩,hvalues⟩ := h
    apply small_append (small_append (small_append (small_append ?_ (port_fields hp)) ?_) ?_) ?_
    · intro x hx; simp at hx; omega
    · intro x hx; simp at hx; omega
    · exact small_vector hh (fun i hi => (hvalues i hi).trans (le_max_right ..))
    · apply small_list _ _ hr
      intro rt ht
      obtain ⟨ht,hl,ho,hc⟩ := hrs rt ht
      apply small_append (small_append ?_ (port_fields ho)) (port_fields hc)
      intro x hx; simp at hx; omega

/-- Every transported scalar is bounded by the numeric data scale or the fixed tag 3. -/
theorem words_bounded (D : Directory) (p : ℕ) {U : ℕ} (h : RawFields D p U) :
    ∀ x ∈ words D p, x ≤ max 3 U := by
  apply small_append (small_append (small_append ?_ ?_) ?_) ?_
  · intro x hx; simp at hx; have := h.privateWires; omega
  · apply small_list _ _ h.lengths.1
    intro fs hs
    obtain ⟨hl,hf⟩ := h.boxes fs hs
    exact small_list _ _ hl (fun f hmem => factor_fields f (hf f hmem))
  · exact small_list _ _ h.lengths.2.1 (fun r hr => record_fields r (h.records r hr))
  · apply small_list _ _ h.lengths.2.2
    intro bs hb
    obtain ⟨hl,ha⟩ := h.reports bs hb
    exact small_vector hl (fun x hx => (ha x hx).trans (le_max_right ..))

end CellSparse.Packet

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketReader
section
/-! # Finite-stack readers of literal cell-packet prefixes

Each reader consumes its own prefix and appends its canonical output in reverse order on an
independent stack. Three counter stacks suffice for the nested length-prefixed lists in the
packet. The running-time bound charges only the consumed prefix. An enclosing reader can keep
its loop count live across every child call.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Native

open ExactQuantumFactoring.BitStackProgram
open RationalHitting.StackLanguage (codeWord)

/-- Public input, reverse output, three word-processing registers, and bounded nesting slots. -/
inductive Register where
  | input | output | control | digits | scratch | counter (k : Fin 3)
  deriving DecidableEq, Fintype

/-- Canonical state at a reader boundary. The caller owns the unused counter stacks. -/
def bank (src out : List Bool) (ct : Fin 3 → List Bool) : Store Register
  | .input => src
  | .output => out
  | .counter k => ct k
  | _ => []

/-- Actual per-field bit serialization, preserving the marker and binary terminator. -/
def wire (ns : List ℕ) := CellMacro.Generator.records (ns.map Nat.bits)

@[simp] theorem wire_nil : wire [] = [] := rfl

@[simp] theorem wire_cons (n : ℕ) (ns : List ℕ) :
    wire (n::ns) = true :: (codeWord n.bits ++ wire ns) := rfl

@[simp] theorem wire_append (ns ms : List ℕ) : wire (ns++ms) = wire ns ++ wire ms := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [ih, List.append_assoc]

/-- A program on fixed finite stacks; the declared counter slots are its only additional
clean-register requirements. The output accumulator and unread suffix may have any length. -/
structure Reader {α : Type} (src dst : α → List Bool) (clean : Finset (Fin 3)) where
  /-- Static finite program. -/
  program : Program Register
  /-- Absolute factor in its quadratic prefix-length clock. -/
  scale : ℕ
  /-- Exact operational behavior on any correctly serialized prefix. -/
  runs (a : α) (rest out : List Bool) (ct : Fin 3 → List Bool) (h : ∀ k ∈ clean, ct k = []) :
    ∃ c ≤ scale * ((src a).length+1)^2,
      Runs program (bank (src a ++ rest) out ct) (bank rest ((dst a).reverse ++ out) ct) c

namespace Reader

variable {α β : Type} {src dst src' dst' : α → List Bool} {K L : Finset (Fin 3)}

/-- Transport both physical encodings by pointwise equality. -/
def castCode (p : Reader src dst K) (hs : ∀ a, src a = src' a) (hd : ∀ a, dst a = dst' a) :
    Reader src' dst' K :=
  ⟨p.program,p.scale,fun a rest out ct h => by simpa only [← hs a, ← hd a] using p.runs a rest out ct h⟩

/-- Use a verified physical routine on a component of a structured payload. -/
def on (p : Reader src dst K) (f : β → α) : Reader (src ∘ f) (dst ∘ f) K :=
  ⟨p.program,p.scale,fun b => p.runs (f b)⟩

/-- Two consecutive prefix readers emit their outputs in chronological order. -/
def followed (p : Reader src dst K) (q : Reader src' dst' L) :
    Reader (fun a => src a ++ src' a) (fun a => dst a ++ dst' a) (K ∪ L) where
  program := .seq p.program q.program
  scale := p.scale+q.scale
  runs a rest out ct h := by
    obtain ⟨u,hu,ru⟩ := p.runs a (src' a ++ rest) out ct (fun k hk => h k (Finset.mem_union_left _ hk))
    obtain ⟨v,hv,rv⟩ := q.runs a rest ((dst a).reverse ++ out) ct (fun k hk => h k (Finset.mem_union_right _ hk))
    refine ⟨v+u,?_,?_⟩
    · simp only [List.length_append, Nat.add_mul]
      have hp := Nat.mul_le_mul_left p.scale (Nat.pow_le_pow_left (show (src a).length+1 ≤ (src a).length+(src' a).length+1 by omega) 2)
      have hq := Nat.mul_le_mul_left q.scale (Nat.pow_le_pow_left (show (src' a).length+1 ≤ (src a).length+(src' a).length+1 by omega) 2)
      omega
    · simpa only [List.append_assoc, List.reverse_append] using Runs.seq ru rv

/-- Emit a finite constant while leaving the input untouched. -/
def literal (w : List Bool) : Reader (fun _ : α => []) (fun _ => w) ∅ where
  program := pushWord .output w.reverse
  scale := w.length+1
  runs a rest out ct _ := by
    refine ⟨w.length+1,by simp,?_⟩
    have hr := pushWord_runs Register.output w.reverse (bank rest out ct)
    have he : Function.update (bank rest out ct) Register.output (w.reverse ++ out) = bank rest (w.reverse ++ out) ct := by
      funext k; cases k <;> rfl
    simpa only [List.nil_append, List.length_reverse, he, bank] using hr

/-- Strengthening the clean-counter precondition reuses the identical program and clock. -/
def reserve (p : Reader src dst K) (h : K ⊆ L) : Reader src dst L :=
  ⟨p.program,p.scale,fun a rest out ct hc => p.runs a rest out ct (fun k hk => hc k (h hk))⟩

end Reader

/-- A static expansion of each output symbol; a product or list frame adds one quote layer. -/
abbrev Emit := Bool → List Bool

/-- Push one CQF quote layer inside the current output-bit expansion. -/
def underQuote (emit : Emit) (b : Bool) : List Bool := emit true ++ emit b

/-- Translate the first component of a CQF pair and its delimiter at the parent quote depth. -/
theorem flatMap_quote (emit : Emit) (w : List Bool) :
    (quoteBits w).flatMap emit = w.flatMap (underQuote emit) ++ emit false := by
  induction w with
  | nil => simp
  | cons b bs ih => simp [ih, underQuote, List.append_assoc]

/-- Complete records as a list of nonempty prefixes have at least one bit per element. -/
theorem length_le_flat {α : Type} (src : α → List Bool) (xs : List α)
    (hp : ∀ x, 0 < (src x).length) : xs.length ≤ (xs.flatMap src).length := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    have := hp a
    omega

end CellSparse.Packet.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellDirectoryTyped
section
/-! # Internal typed representation for the fixed private packet translator

A canonical packet is decoded once from its public transport framing. Finite
stack procedures use tagged sums for constructors and self-delimiting pairs
and lists for their variable data. None of these internal tags are additional
public advice.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Typed

open ExactQuantumFactoring.BitStackProgram

/-- Encodings of repeated scalar fields and Boolean table entries. -/
abbrev naturals := listCode Nat.bits
/-- Boolean table entry list encoding. -/
abbrev booleans := listCode Procedure.boolCode

/-- Internal triple for a port. -/
def portFields (p : Port) : ℕ × ℕ × ℕ := (p.base,p.copyStride,p.laneStride)

/-- Bit-stack tuple encoding of the physical port. -/
def port (p : Port) := prodCode Nat.bits (prodCode Nat.bits Nat.bits) (portFields p)

/-- Internal tuple for a profile route. -/
def routeFields (r : Route) : ℕ × ℕ × Port × Port := (r.term,r.lanes,r.original,r.compact)

/-- Bit-stack tuple encoding of a compact route. -/
def route (r : Route) := prodCode Nat.bits (prodCode Nat.bits (prodCode port port)) (routeFields r)

/-- Right-associated tagged union of the four private factor payloads. -/
abbrev FactorFields := (List ℕ × List Bool) ⊕ (List ℕ × List Bool) ⊕ (List ℕ × List ℕ) ⊕ (ℕ × Port)

/-- Tags for Boolean, sign, gadget, and unary-position factors, respectively. -/
def factorFields : Factor → FactorFields
  | .truth ws rs => .inl (ws,rs)
  | .sign ws rs => .inr (.inl (ws,rs))
  | .gadget ws rs => .inr (.inr (.inl (ws,rs)))
  | .unary i p => .inr (.inr (.inr (i,p)))

/-- Bit-stack encoding used for a private one-copy factor. -/
def factor (f : Factor) := sumCode (prodCode naturals booleans) (sumCode (prodCode naturals booleans)
  (sumCode (prodCode naturals naturals) (prodCode Nat.bits port))) (factorFields f)

/-- Right-associated tagged union of the four sparse public record payloads. -/
abbrev RecordFields := (ℕ × ℕ × Port) ⊕ (ℕ × ℕ × Port × Port) ⊕ (ℕ × ℕ × ℕ × ℕ) ⊕
  (ℕ × Port × ℕ × List ℕ × List Route)

/-- Tags for zero, equality, site-box, and profile records, respectively. -/
def recordFields : Record → RecordFields
  | .zero c l p => .inl (c,l,p)
  | .equal c l p q => .inr (.inl (c,l,p,q))
  | .box id base c stride => .inr (.inr (.inl (id,base,c,stride)))
  | .profile c p w h rs => .inr (.inr (.inr (c,p,w,h,rs)))

/-- Bit-stack encoding of an individual public sparse record. -/
def record (r : Record) := sumCode (prodCode Nat.bits (prodCode Nat.bits port))
  (sumCode (prodCode Nat.bits (prodCode Nat.bits (prodCode port port)))
    (sumCode (prodCode Nat.bits (prodCode Nat.bits (prodCode Nat.bits Nat.bits)))
      (prodCode Nat.bits (prodCode port (prodCode Nat.bits (prodCode naturals (listCode route))))))) (recordFields r)

/-- Typed encoding of the boxes, records and reported subtotal bit addresses. -/
def directory (D : Directory) := prodCode (listCode (listCode factor))
  (prodCode (listCode record) (listCode naturals)) (D.boxes,D.records,D.reportedCounts)

/-- Internal typed input for the physical private validator compiler. -/
def input : ℕ × Directory → List Bool := prodCode Nat.bits directory

end CellSparse.Packet.Typed

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridBoxFactors
section
/-! # Private one-copy factors for the initial cells

Boolean rows and selected unary uses are read directly from the fine site's wire lanes.
Each lane points into the concatenation of the cell's private guessed wires and its
supplied boundary/port bits. Copy visits reuse one stored factor at the advertised stride.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse CellAddresses
open scoped Classical
variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (c : C)
variable {m n : ℕ} (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- The private guessed slab followed by the cell's supplied arguments. -/
noncomputable def stride := guessedSize N cell c + suppliedSize N cell c

/-- An individual fine input has one actual relative address within this cell copy. -/
noncomputable def lane (v : {v : N.Site // cell v = c}) :
    CellBox.Lane N v.val → Fin (stride N cell c)
  | .inl ⟨e,k⟩ => finSumFinEquiv (wire N cell c edgeID portID v e k)
  | .inr ⟨p,k⟩ => finSumFinEquiv (.inr (port N cell c edgeID portID v p k))

/-- The bank of a cell copy is obtained by concatenation, so that a shared internal
wire always reads the same bit at its two endpoints. -/
noncomputable def copyBits (g : Fin (guessedSize N cell c) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool) (i : Fin (stride N cell c)) : Bool :=
  (finSumFinEquiv.symm i).elim g x

/-- A Boolean check is a local table. A unary factor tests its actual selected wire
against the use bit supplied for this copy in the external report. -/
inductive Rule (N : Network D P bits) (v : N.Site) where
  | truth (table : (CellBox.Lane N v → Bool) → Bool)
  | unary (selected : CellBox.Lane N v) (report : Port)

/-- Truth-table rows in little-endian lane order, with the empty-input row included. -/
noncomputable def boolRows {L : Type} {d : ℕ} (order : L ≃ Fin d) (f : (L → Bool) → Bool) : List Bool :=
  List.ofFn fun k : Fin (2^d) => f (fun l => finTwoEquiv (finFunctionFinEquiv.symm k (order l)))

/-- Actual private factor passed to the sparse cell reader. The source order and
relative addresses are fixed independently of the copy count. -/
noncomputable def ruleFactor (v : {v : N.Site // cell v = c})
    (order : CellBox.Lane N v.val ≃ Fin (Fintype.card (CellBox.Lane N v.val))) :
    Rule N v.val → Factor
  | .truth f => .truth (List.ofFn fun i => (lane N cell c edgeID portID v (order.symm i)).val)
      (boolRows order f)
  | .unary l report => .unary (lane N cell c edgeID portID v l).val report

/-- Truth of the private factor on an actual assignment at the given offset and copy. -/
noncomputable def accepts (v : {v : N.Site // cell v = c}) (bank : ℕ → Bool) (off copy : ℕ) :
    Rule N v.val → Bool
  | .truth f => f (fun l => bank (off+(lane N cell c edgeID portID v l).val))
  | .unary l report => bank (off+(lane N cell c edgeID portID v l).val) == bank (report.atBit copy 0)

/-- The local sparse reader passes exactly the specified Boolean table or unary use
check at the physical addresses. Such initial factors have neither a sign nor a gadget ID. -/
theorem observe_rule (v : {v : N.Site // cell v = c})
    (order : CellBox.Lane N v.val ≃ Fin (Fintype.card (CellBox.Lane N v.val)))
    (a : Rule N v.val) (bank : ℕ → Bool) (off copy : ℕ) :
    (ruleFactor N cell c edgeID portID v order a).observe bank off copy =
      if accepts N cell c edgeID portID v bank off copy a then some (false,none) else none := by
  cases a with
  | unary l report => simp [ruleFactor,Factor.observe,accepts]
  | truth f =>
    let addr (i) := (lane N cell c edgeID portID v (order.symm i)).val
    let bs (i) := finTwoEquiv.symm (bank (off+addr i))
    let row := finFunctionFinEquiv bs
    have hw : word bank ((List.ofFn addr).map (off + ·)) = row.val := by
      rw [List.map_ofFn]
      exact CellSparse.word_ofFn _ _
    have hf : (boolRows order f)[row.val]? = some (f fun l => bank (off+(lane N cell c edgeID portID v l).val)) := by
      rw [List.getElem?_eq_getElem (by simpa only [boolRows,List.length_ofFn] using row.isLt)]
      simp only [boolRows,List.getElem_ofFn,Fin.eta,row,bs,addr,Equiv.symm_apply_apply,Equiv.apply_symm_apply]
    change (if (boolRows order f)[word bank ((List.ofFn addr).map (off + ·))]? = some true
      then some (false,none) else none) = _
    rw [hw,hf]
    cases hb : f (fun l => bank (off+(lane N cell c edgeID portID v l).val)) <;> simp [accepts,hb]

/-- The serialized one-copy factor uses at most fourteen scalar words at degree three.
Unary uses need one relative wire address and the three fields of the report port. -/
theorem factor_words_le (v : {v : N.Site // cell v = c})
    (order : CellBox.Lane N v.val ≃ Fin (Fintype.card (CellBox.Lane N v.val)))
    (degree : Fintype.card (CellBox.Lane N v.val) ≤ 3) (a : Rule N v.val) :
    (Packet.factor (ruleFactor N cell c edgeID portID v order a)).length ≤ 14 := by
  cases a with
  | unary => simp [Packet.factor,Packet.port,ruleFactor]
  | truth =>
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) degree
    simp only [Packet.factor,Packet.vector,ruleFactor,boolRows,List.length_append,List.length_cons,
      List.length_nil,List.length_map,List.length_ofFn]
    omega

end Packing.GridBoxes

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellDirectoryBoxRebase
section
/-! # Relocating site-local box references into the merged cell directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Move the box ordinal into its cell-wide interval. All physical wire addresses,
copy counts, strides, selector data and route descriptions stay on the same rows. -/
def Record.rebaseBox (offset : ℕ) : Record → Record
  | .box id base copies stride => .box (offset+id) base copies stride
  | r => r

/-- Every reference made by this row belongs to the given box directory. -/
def Record.BoxRefFits (r : Record) (len : ℕ) : Prop :=
  match r with
  | .box id .. => id < len
  | _ => True

/-- Prefix relocation maps each valid local ordinal into the enlarged directory. -/
theorem Record.rebaseBox_refFits (r : Record) {offset n total : ℕ} (h : r.BoxRefFits n)
    (span : offset+n ≤ total) : (r.rebaseBox offset).BoxRefFits total := by
  cases r <;> simp_all [rebaseBox,BoxRefFits]; omega

/-- The public guard's structural weight is independent of the numerical box ordinal. -/
theorem Record.rebaseBox_guardMassBound (r : Record) (offset : ℕ) :
    (r.rebaseBox offset).guardMassBound = r.guardMassBound := by cases r <;> rfl

/-- At a common numeric field scale, valid local ordinals remain within range after
prefix relocation. The other scalar and list fields retain their original bounds. -/
theorem Packet.recordFields_rebaseBox (r : Record) {offset n U : ℕ} (h : RecordFields r U)
    (href : r.BoxRefFits n) (span : offset+n ≤ U+1) : RecordFields (r.rebaseBox offset) U := by
  cases r with
  | box id base copies stride =>
    obtain ⟨_,_,hb,hc,hs⟩ := h
    change id < n at href
    exact ⟨trivial, by omega, hb, hc, hs⟩
  | _ => exact h

/-- Rebase all rows of one site against the common box table. -/
def Directory.rebaseBoxes (D : Directory) (merged : List (List Factor)) (offset : ℕ) : Directory :=
  ⟨merged,D.records.map (Record.rebaseBox offset),D.reportedCounts⟩

/-- Relocated ordinals select the original one-copy factors, including in a directory
assembled by an arbitrary stable site scan. The factor sweeps therefore retain their
physical bases, multiplicities, strides, local order, and signed table contents. -/
theorem Directory.blocks_rebaseBoxes_of_getD (D : Directory) (merged : List (List Factor)) (offset : ℕ)
    (h : ∀ r ∈ D.records, r.BoxRefFits D.boxes.length)
    (get : ∀ i < D.boxes.length, merged.getD (offset+i) [] = D.boxes.getD i []) :
    (D.rebaseBoxes merged offset).blocks = D.blocks := by
  simp only [rebaseBoxes,blocks,List.filterMap_map]
  apply List.filterMap_congr
  intro r hr
  cases r with
  | box id base copies stride =>
    have eq := get id (h _ hr)
    change some (⟨base,copies,stride,merged.getD (offset+id) []⟩ : BoxBlock) =
      some ⟨base,copies,stride,D.boxes.getD id []⟩
    rw [eq]
  | _ => rfl

/-- Every local block is resolved identically after inserting earlier and later
sites into the cell packet. The ordinal offset is exactly the preceding list length. -/
theorem Directory.blocks_rebaseBox (D : Directory) (pre post : List (List Factor))
    (h : ∀ r ∈ D.records, r.BoxRefFits D.boxes.length) :
    (D.rebaseBoxes (pre ++ D.boxes ++ post) pre.length).blocks = D.blocks := by
  apply D.blocks_rebaseBoxes_of_getD _ _ h
  intro i hi
  rw [List.append_assoc,List.getD_append_right _ _ _ _ (Nat.le_add_right ..),
    Nat.add_sub_cancel_left,List.getD_append _ _ _ _ hi]

/-- The list of public record validity checks before and after relocation agrees on
every physical bank. A valid reference still denotes an actual directory entry. -/
theorem Directory.records_valid_rebaseBoxes (D : Directory) (merged : List (List Factor)) (offset : ℕ)
    (bank : ℕ → Bool) (h : ∀ r ∈ D.records, r.BoxRefFits D.boxes.length)
    (span : offset+D.boxes.length ≤ merged.length) :
    (∀ r ∈ (D.rebaseBoxes merged offset).records, r.Valid merged bank) ↔
      ∀ r ∈ D.records, r.Valid D.boxes bank := by
  have hr (r : Record) (hm : r ∈ D.records) : (r.rebaseBox offset).Valid merged bank ↔ r.Valid D.boxes bank := by
    cases r with
    | box id base copies stride =>
      have hi : id < D.boxes.length := h _ hm
      change offset+id < merged.length ↔ id < D.boxes.length
      omega
    | _ => rfl
  constructor
  · intro yes r hm; exact (hr r hm).mp (yes _ (List.mem_map.mpr ⟨r,hm,rfl⟩))
  · intro yes r hm
    change r ∈ D.records.map (Record.rebaseBox offset) at hm
    obtain ⟨orig,horig,rfl⟩ := List.mem_map.mp hm
    exact (hr orig horig).mpr (yes orig horig)

/-- The site contribution to the signed cell weight is invariant under genuine
prefix rebasing, with identical incoming physical bits and advertised subtotals. -/
theorem Directory.weight_rebaseBox (D : Directory) (pre post : List (List Factor)) (bank : ℕ → Bool)
    (h : ∀ r ∈ D.records, r.BoxRefFits D.boxes.length) :
    (D.rebaseBoxes (pre ++ D.boxes ++ post) pre.length).weight bank = D.weight bank := by
  let E := D.rebaseBoxes (pre ++ D.boxes ++ post) pre.length
  have ho : E.occurrences = D.occurrences := by
    rw [← E.blocks_visits,← D.blocks_visits]
    exact congrArg (List.flatMap BoxBlock.visits) (D.blocks_rebaseBox pre post h)
  have hv := D.records_valid_rebaseBoxes (pre ++ D.boxes ++ post) pre.length bank h (by simp)
  change E.weight bank = D.weight bank
  unfold Directory.weight Directory.observations
  rw [ho]
  change (∀ r ∈ E.records, r.Valid E.boxes bank) ↔ _ at hv
  cases D.occurrences.mapM (fun occ => occ.factor.observe bank occ.offset occ.copy) with
  | none => rfl
  | some obs =>
    dsimp only
    by_cases cond : (∀ r ∈ D.records, r.Valid D.boxes bank) ∧ countsValid bank D.reportedCounts obs
    · have yes : (∀ r ∈ E.records, r.Valid E.boxes bank) ∧ countsValid bank E.reportedCounts obs :=
        ⟨hv.mpr cond.1,cond.2⟩
      rw [ite_eq_left yes, ite_eq_left cond]
    · have no : ¬ ((∀ r ∈ E.records, r.Valid E.boxes bank) ∧ countsValid bank E.reportedCounts obs) :=
        fun yes => cond ⟨hv.mp yes.1,yes.2⟩
      rw [ite_eq_right no, ite_eq_right cond]

end CellSparse

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0240
section


-- SOURCE OAI.Computability.BorderVNP.RoutingISANativeTags
section
/-! # Recognizing native opcode tables of parametrized assembly fragments -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- Syntactic test for a program containing only native tags, allowing both alternatives of
a binary guess and excluding the separate sign and private-call tags. -/
def Code.nativeOnly : Code → Bool
  | .call .. | .sign .. => false
  | .seq a b | .choose a b | .ifLt _ _ a b | .ifEq _ _ a b => a.nativeOnly && b.nativeOnly
  | .whileLt _ _ a => a.nativeOnly
  | _ => true

/-- Every unsigned choice-free program consists of native tags. -/
theorem Code.nativeOnly_of_unsigned (c : Code) (h : c.unsigned = true) : c.nativeOnly = true := by
  induction c <;> simp_all [Code.unsigned,Code.nativeOnly,Bool.and_eq_true]

private theorem emit_tag (c : Code) (ok : c.nativeOnly = true) {p : ℕ} (lab : ℕ → Fin p) (pc a b : ℕ) :
    (c.emit lab pc a b).2 = .native := by
  induction c generalizing a b with
  | seq l r ih ih' | ifEq _ _ l r ih ih' | ifLt _ _ l r ih ih' | choose l r ih ih' =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ok
    simp only [Code.emit]
    repeat' split
    all_goals first | rfl | exact ih hl .. | exact ih' hr ..
  | whileLt _ _ body ih =>
    simp only [Code.emit]
    split
    · rfl
    · exact ih ok ..
  | _ => first | rfl | contradiction

/-- Every emitted PC, including the fall-through halt, has the ordinary native tag. -/
theorem Code.program_tag_native (c : Code) (ok : c.nativeOnly = true) (pc : Fin (c.slots+1)) :
    c.program.tag pc = .native := by
  change (c.row pc).2 = _
  rw [Code.row]
  split
  · exact emit_tag c ok ..
  · rfl

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.LabelIndexRow
section
/-! # Physical word calculations for each row of the sparse chooser directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA VPVNP.BurstRAM

/-- All addresses and cumulative values actually used by a row fit the physical word. -/
def Phase.room (p : Phase) (l : Layout) (w i : ℕ) (a : Acc) : Prop :=
  let B := 2^w
  match p with
  | .clear => l.heads+i < B ∧ l.data+i < B
  | .cable =>
    let b := l.cables+i*3
    b+2 < B ∧ l.heads+a.mem b < B ∧ l.heads+a.mem (b+1) < B ∧
      l.nodes+(i*2+1)*4+3 < B ∧ i*2+2 < B ∧ a.cableTotal+a.mem (b+2) < B
  | .delivery =>
    let b := l.deliveries+i*7
    let dest := l.data+a.mem (b+4)
    b+6 < B ∧ dest < B ∧ a.mem dest+a.mem (b+6) < B ∧ a.dataTotal+a.mem (b+6) < B
  | .cableBins => l.cableMean+i < B
  | .dataBins => l.dataMean+i < B ∧ a.dataTotal*l.labels < B

set_option maxHeartbeats 4000000 in
/-- The native row preserves the cursor and configuration, and implements the
linked insertion, width aggregation or bin write exactly. -/
theorem Phase.row_eval (p : Phase) (l : Layout) (a : Acc) (z : NatState) (pub : Arg → ℕ)
    (i : ℕ) (h : Ready l a z) (hc : z.reg 20 = i) :
    let t := p.row.fixedEval pub z
    Ready l (p.step l i a) t ∧ t.reg 20 = i := by
  obtain ⟨params,ct,dt,mem⟩ := h
  constructor
  · constructor
    · intro j hj
      exact (Code.fixedEval_protected _ _ _ (lo := 18) (by cases p <;> decide) _ hj).trans (params j hj)
    · cases p <;>
        simp (config := { decide := true }) [Phase.step, Phase.row, insertNode, push, Code.block,
          Code.fixedEval,Code.evalNat,addressOp,params,Layout.param,ct,dt,mem,hc,Nat.add_assoc]; split <;> simp_all
  · cases p <;> simp (config := { decide := true }) [Phase.row, insertNode, Code.block,Code.fixedEval,Code.evalNat,hc]; split <;> simp_all

set_option maxHeartbeats 4000000 in
/-- The natural address and volume bounds imply every primitive operation of the row
is valid on the actual finite word bank. -/
theorem Phase.row_safe (p : Phase) (l : Layout) (w i : ℕ) (a : Acc) (z : NatState)
    (pub : Arg → ℕ) (h : Ready l a z) (hc : z.reg 20 = i) (bounds : p.room l w i a) :
    p.row.fixedSafe w pub z := by
  obtain ⟨params,ct,dt,mem⟩ := h
  cases p <;>
    simp (config := { decide := true }) [Phase.row,insertNode,Code.block, Code.fixedSafe,
      Code.fixedEval, Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,
      params,Layout.param,ct,dt,mem,hc,Nat.add_assoc] <;>
    simp [Phase.room,Nat.add_assoc] at bounds <;> omega

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.LabelIndexRuns
section
/-! # Exact memory image and time of the compressed label-index initialization -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA VPVNP.BurstRAM

private theorem frame_eval (d : Reg) (f : Word 8) (pub : Arg → ℕ) (z : NatState) :
    (readFrame d 62 63 f).fixedEval pub z = ⟨Function.update (Function.update
      (Function.update z.reg 63 f.val) 62 (pub 0+f.val)) d (z.mem (pub 0+f.val)),z.mem⟩ := by
  simp (config := { decide := true }) [readFrame, Code.block,Code.fixedEval,Code.evalNat,addressOp,
    Function.update_comm (show (62 : Reg) ≠ 63 by decide)]

private theorem frame_safe (d : Reg) (f : Word 8) (pub : Arg → ℕ) (z : NatState) (w : ℕ)
    (h : pub 0+f.val < 2^w) : (readFrame d 62 63 f).fixedSafe w pub z := by
  simp (config := { decide := true }) [readFrame, Code.block,Code.fixedSafe,Code.fixedEval,
    Code.safeReadOnly,Code.evalNat,addressOpFits]
  omega

set_option maxHeartbeats 4000000 in
/-- Configuration is obtained from the public words without altering memory. -/
theorem setup_runs {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (hf : (pub 0).val+56 < 2^w)
    (hz : let l := layout (pub 0).val (readings m); l.labels*l.labels < 2^w) :
    BoundedRun pub macros setup s m setup.slots
      (Ready (layout (pub 0).val (readings m)) ⟨readings m,0,0⟩) := by
  let z := NatState.ofWords s m
  have safe (d : Reg) (f : Word 8) (z' : NatState) (h : f.val ≤ 56) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z' := frame_safe d f _ z' w (by
    change (pub 0).val+f.val < 2^w; omega)
  apply (setup.runFixed pub macros s m ?_).mono le_rfl
  · rintro _ rfl
    constructor
    · rintro ⟨j,hj⟩ hj'
      change j < 18 at hj'
      interval_cases j <;>
        simp (config := { decide := true }) [setup,Code.block,Code.fixedEval,frame_eval,Code.evalNat,
          addressOp,layout,Layout.param,NatState.ofWords,readings]
    · simp (config := { decide := true }) [setup,Code.block,Code.fixedEval,frame_eval,Code.evalNat,
          NatState.ofWords]
  · change setup.fixedSafe w (readings pub) z
    change readings m ((pub 0).val+56)*readings m ((pub 0).val+56) < 2^w at hz
    simp (config := { decide := true }) [setup,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOpFits,frame_eval,safe,z,NatState.ofWords,readings]
    exact ⟨fun he => by subst w; simp at hf, by omega, by omega, by omega, by omega, hz⟩

/-- Bound register of the physical pass holds precisely its number of rows. -/
theorem Phase.bound_eq (p : Phase) {l : Layout} {a : Acc} {z : NatState}
    (h : Ready l a z) : z.reg p.boundReg = p.count l := by
  cases p <;> exact h.1 _ (by decide)

/-- One tick for each guard and advance, the row slots, and two ticks at the ends. -/
def Phase.ticks (p : Phase) (l : Layout) := p.count l*(p.row.slots+2)+2

/-- Under natural address and volume bounds, the physical counted pass has exactly
the specified memory and volumes at its last iteration. -/
theorem Phase.scan_runs {w : ℕ} (p : Phase) (l : Layout) (a : Acc) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (h : Ready l a (.ofWords s m)) (fit : ∀ i < p.count l, p.room l w i (p.prefix l a i)) :
    BoundedRun pub macros p.scan s m (p.ticks l) (Ready l (p.prefix l a (p.count l))) := by
  let P (i : ℕ) (z : NatState) := Ready l (p.prefix l a i) z ∧ z.reg 20 = i
  let body := Code.seq p.row (.binary .add 20 20 1)
  have hr (i : ℕ) (z : NatState) (hp : P i z) :
      z.reg 20 = i ∧ z.reg p.boundReg = p.count l := ⟨hp.2,p.bound_eq hp.1⟩
  have bound : p.count l < 2^w := (p.bound_eq h) ▸ (s p.boundReg).isLt
  have step (i : ℕ) (hi : i < p.count l) (u : Bank w) (mu : Memory w)
      (hu : P i (.ofWords u mu)) : BoundedRun pub macros body u mu (p.row.slots+1) (P (i+1)) := by
    have row := p.row_eval l _ _ (readings pub) i hu.1 hu.2
    let t := p.row.fixedEval (readings pub) (.ofWords u mu)
    change Ready l _ t ∧ t.reg 20 = i at row
    have one : t.reg 1 = 1 := row.1.1 1 (by decide)
    have safe : body.fixedSafe w (readings pub) (.ofWords u mu) :=
      ⟨p.row_safe l w i _ _ _ hu.1 hu.2 (fit i hi), show t.reg 20+t.reg 1 < 2^w by rw [row.2,one]; omega⟩
    apply (body.runFixed pub macros u mu safe).mono le_rfl
    rintro y rfl
    refine ⟨⟨?_,?_,?_,row.1.2.2.2⟩,?_⟩
    · intro j hj
      exact (Function.update_of_ne (show j ≠ (20:Reg) by intro eq; subst j; exact (by decide : ¬ (20 : Reg).val < 18) hj) ..).trans (row.1.1 j hj)
    · exact row.1.2.1
    · exact row.1.2.2.1
    · change (Function.update t.reg 20 (t.reg 20+t.reg 1)) 20 = _
      simp [row.2,one]
  have init := (Code.constant 20 0).runFixed pub macros s m (by
    change (0 : Word 8).val < 2^w; simp)
  have run := init.seq (b := .whileLt 20 p.boundReg body)
    (t := (p.count l-0)*((p.row.slots+1)+1)+1) (Q := P (p.count l)) (fun u mu hu =>
      run_counted_loop pub macros 20 p.boundReg body _ _ P hr step 0 (Nat.zero_le _) u mu (by
        rw [hu]
        refine ⟨⟨?_,?_,?_,h.2.2.2⟩,?_⟩
        · intro j hj
          exact (Function.update_of_ne (show j ≠ (20:Reg) by intro eq; subst j; exact (by decide : ¬ (20 : Reg).val < 18) hj) ..).trans (h.1 j hj)
        · exact h.2.1
        · exact h.2.2.1
        · rfl))
  exact run.mono (by unfold Phase.ticks; change 1+_ ≤ _; simp only [Nat.sub_zero, Nat.add_assoc, show 1 + 1 = (2 : ℕ) by decide]; omega) fun _ hp => hp.1

/-- Concrete address and cumulative width conditions in all five passes. -/
def room (l : Layout) (w : ℕ) (m : ℕ → ℕ) : Prop :=
  let a : Acc := ⟨m,0,0⟩
  let b := Phase.clear.prefix l a l.cells
  let c := Phase.cable.prefix l b l.cableCount
  let d := Phase.delivery.prefix l c l.deliveryCount
  let e := Phase.cableBins.prefix l d (l.labels*l.labels)
  (∀ i < l.cells, Phase.clear.room l w i (Phase.prefix .clear l a i)) ∧
    (∀ i < l.cableCount, Phase.cable.room l w i (Phase.prefix .cable l b i)) ∧
    (∀ i < l.deliveryCount, Phase.delivery.room l w i (Phase.prefix .delivery l c i)) ∧
    (∀ i < l.labels*l.labels, Phase.cableBins.room l w i (Phase.prefix .cableBins l d i)) ∧
    (∀ i < l.labels, Phase.dataBins.room l w i (Phase.prefix .dataBins l e i))

/-- The complete native initialization takes linear time in the descriptors, cells
and mean bins, regardless of the bit width represented by any one descriptor. -/
theorem program_runs {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) :
    let l := layout (pub 0).val (readings m)
    (pub 0).val+56 < 2^w → l.labels*l.labels < 2^w → room l w (readings m) →
    BoundedRun pub macros program s m
      (setup.slots + (Phase.clear.ticks l + (Phase.cable.ticks l + (Phase.delivery.ticks l +
        (Phase.cableBins.ticks l + Phase.dataBins.ticks l)))))
      (Ready l (image l (readings m))) := by
  intro l hf hz fit
  obtain ⟨h0,h1,h2,h3,h4⟩ := fit
  exact (setup_runs pub macros s m hf hz).seq fun u mu hu =>
    (Phase.clear.scan_runs l _ pub macros u mu hu h0).seq fun v mv hv =>
    (Phase.cable.scan_runs l _ pub macros v mv hv h1).seq fun t mt ht =>
    (Phase.delivery.scan_runs l _ pub macros t mt ht h2).seq fun z mz hh =>
    (Phase.cableBins.scan_runs l _ pub macros z mz hh h3).seq fun k mk hk =>
    Phase.dataBins.scan_runs l _ pub macros k mk hk h4

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.LabelIndexChains
section
/-! # Exact incident lists in the compressed chooser directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA.LabelTrial

/-- Contents of a linked list with all its nodes in the allocated prefix. -/
def Linked (m : ℕ → ℕ) (base bound ptr : ℕ) : List Incident → Prop
  | [] => ptr = 0
  | e :: es =>
    0 < ptr ∧ ptr ≤ bound ∧ m (nodeAddr base ptr+1) = e.dir ∧
      m (nodeAddr base ptr+2) = e.other ∧ m (nodeAddr base ptr+3) = e.width ∧
      Linked m base bound (m (nodeAddr base ptr)) es

/-- A prefix-bounded list is a valid input to the chooser's physical traversal. -/
theorem Linked.chain {m base bound ptr es} (h : Linked m base bound ptr es) :
    Chain m base ptr es := by
  induction es generalizing ptr with
  | nil => exact h ▸ Chain.nil
  | cons e es ih => exact .cons h.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 (ih h.2.2.2.2.2)

/-- Agreement on all previously allocated node words preserves a list when the
allocated prefix grows. -/
theorem Linked.copy {m m' base bound bound' ptr es} (h : Linked m base bound ptr es)
    (grow : bound ≤ bound') (same : ∀ x, base ≤ x → x < base+4*bound → m' x = m x) :
    Linked m' base bound' ptr es := by
  induction es generalizing ptr with
  | nil => exact h
  | cons e es ih =>
    obtain ⟨live,room,dir,other,width,tail⟩ := h
    have he : ∀ j ≤ 3, m' (nodeAddr base ptr+j) = m (nodeAddr base ptr+j) := by
      intro j hj; apply same <;> unfold nodeAddr <;> omega
    exact ⟨live,room.trans grow,(he 1 (by decide)).trans dir,(he 2 (by decide)).trans other,
      (he 3 (by decide)).trans width,by rw [show m' (nodeAddr base ptr) = _ from he 0 (by decide)]; exact ih tail⟩

/-- A node insertion touches only its four words and its cell's head. -/
theorem push_outside (m : ℕ → ℕ) (h b n c dir o w x : ℕ)
    (off : x ≠ h+c) (skip : x < b+n*4 ∨ b+n*4+3 < x) :
    push m h b n c dir o w x = m x := by
  simp only [push,Function.update_of_ne off,Function.update_of_ne (show x ≠ b+n*4+3 by omega),
    Function.update_of_ne (show x ≠ b+n*4+2 by omega),Function.update_of_ne (show x ≠ b+n*4+1 by omega),
    Function.update_of_ne (show x ≠ b+n*4 by omega)]

/-- Prepending one row extends exactly the appropriate cell list and leaves all
other lists intact. This accounts for the orientation and the one-based links. -/
theorem push_lists {m : ℕ → ℕ} {heads base n cells c : ℕ} (e : Incident)
    {lists : ℕ → List Incident} (old : ∀ k < cells, Linked m base n (m (heads+k)) (lists k))
    (sep : heads+cells ≤ base) (hc : c < cells) (k : ℕ) (hk : k < cells) :
    let m' := push m heads base n c e.dir e.other e.width
    Linked m' base (n+1) (m' (heads+k)) (if k = c then e :: lists k else lists k) := by
  intro m'
  have same : ∀ x, base ≤ x → x < base+4*n → m' x = m x := by
    intro x hx hy; apply push_outside <;> omega
  have prev := (old k hk).copy (Nat.le_succ n) same
  by_cases eq : k = c
  · subst k
    have hb : nodeAddr base (n+1) = base+n*4 := by simp [nodeAddr,Nat.mul_comm]
    have head : m' (heads+c) = n+1 := by simp [m',push]
    rw [ite_eq_left rfl,head]
    change 0 < n+1 ∧ n+1 ≤ n+1 ∧ _
    simp only [hb]
    refine ⟨Nat.zero_lt_succ _,le_rfl,?_,?_,?_,?_⟩
    all_goals simp [m',push,Function.update,
      show base+n*4 ≠ heads+c by omega,show base+n*4+1 ≠ heads+c by omega,
      show base+n*4+2 ≠ heads+c by omega,show base+n*4+3 ≠ heads+c by omega] at *
    exact prev
  · have off : m' (heads+k) = m (heads+k) := by apply push_outside <;> omega
    simpa only [ite_eq_right eq,off] using prev

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.LabelIndexImage
section
/-! # Contents of the incidence and data directories reconstructed from public rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA.LabelTrial

/-- The chooser's input table describes one oriented cable per public row. -/
structure Cable where
  /-- Source cell in the public order. -/
  src : ℕ
  /-- Destination cell in the public order. -/
  dst : ℕ
  /-- Bit width of the compressed cable. -/
  width : ℕ

/-- The three words of a processed cable. -/
def cableAt (l : Layout) (m : ℕ → ℕ) (i : ℕ) : Cable :=
  let b := l.cables+i*3
  ⟨m b,m (b+1),m (b+2)⟩

/-- Destination cell and interval width in the original seven-word delivery. -/
def deliveryAt (l : Layout) (m : ℕ → ℕ) (i : ℕ) : ℕ × ℕ :=
  let b := l.deliveries+i*7
  (m (b+4),m (b+6))

/-- A live row contributes one node per endpoint; absorbed cables are skipped. -/
def Cable.prepend (e : Cable) (c : ℕ) (xs : List Incident) : List Incident :=
  if e.src = e.dst then xs else
    let ys := if c = e.src then ⟨0,e.dst,e.width⟩ :: xs else xs
    if c = e.dst then ⟨1,e.src,e.width⟩ :: ys else ys

/-- Reverse cable order at each cell, as obtained by linked prepend. -/
def incidents (rows : ℕ → Cable) (c : ℕ) : ℕ → List Incident
  | 0 => []
  | i+1 => (rows i).prepend c (incidents rows c i)

/-- Summed width of a descriptor prefix, before any division into bits. -/
def sumWidth (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => sumWidth f i + f i

/-- Live cable volume, excluding same-cell rows already absorbed. -/
def liveWidth (r : Cable) := if r.src = r.dst then 0 else r.width

/-- Allocation of disjoint output intervals after both public input tables. -/
structure Allocated (l : Layout) : Prop where
  /-- Cable input finishes before chooser scratch. -/
  cables : l.cables+l.cableCount*3 ≤ l.heads
  /-- Data input finishes before chooser scratch. -/
  deliveries : l.deliveries+l.deliveryCount*7 ≤ l.heads
  /-- End of the per-cell heads. -/
  heads : l.heads+l.cells ≤ l.nodes
  /-- End of the paired four-word incidence nodes. -/
  nodes : l.nodes+l.cableCount*8 ≤ l.data
  /-- End of the per-cell demand words. -/
  data : l.data+l.cells ≤ l.cableMean
  /-- End of the directed-pair mean table. -/
  cableMean : l.cableMean+l.labels*l.labels ≤ l.dataMean

/-- Valid cell ordinals in the actual descriptors. -/
structure Endpoints (l : Layout) (m : ℕ → ℕ) : Prop where
  /-- Both endpoints of every cable row belong to the layout. -/
  cables : ∀ i < l.cableCount, (cableAt l m i).src < l.cells ∧ (cableAt l m i).dst < l.cells
  /-- Each delivery addresses one of the cells. -/
  deliveries : ∀ i < l.deliveryCount, (deliveryAt l m i).1 < l.cells

/-- The two source tables agree with the unmodified input. -/
def Inputs (l : Layout) (before mem : ℕ → ℕ) : Prop :=
  ∀ k < l.heads, mem k = before k

/-- The three decoded cable columns survive all scratch writes. -/
theorem Inputs.cable {l : Layout} {m t : ℕ → ℕ} (h : Inputs l m t) (al : Allocated l)
    {i : ℕ} (hi : i < l.cableCount) : cableAt l t i = cableAt l m i := by
  dsimp only [cableAt]
  have b := al.cables
  rw [h _ (by omega),h _ (by omega),h _ (by omega)]

/-- The two delivery columns used for aggregation survive all scratch writes. -/
theorem Inputs.delivery {l : Layout} {m t : ℕ → ℕ} (h : Inputs l m t) (al : Allocated l)
    {i : ℕ} (hi : i < l.deliveryCount) : deliveryAt l t i = deliveryAt l m i := by
  dsimp only [deliveryAt]
  have b := al.deliveries
  rw [h _ (by omega),h _ (by omega)]

/-- State of the directory after clearing a prefix of cells, processing cable and
delivery prefixes, and filling prefixes of the two mean arrays. -/
structure View (l : Layout) (m : ℕ → ℕ) (a : Acc) (cells cables deliveries pairs bins : ℕ) : Prop where
  /-- Unmodified source region. -/
  input : Inputs l m a.mem
  /-- The list at each initialized head has the specified incident rows. -/
  lists : ∀ c < cells, Linked a.mem l.nodes (2*cables) (a.mem (l.heads+c))
    (incidents (cableAt l m) c cables)
  /-- Total deliveries to each initialized cell. -/
  data : ∀ c < cells, a.mem (l.data+c) = sumWidth
    (fun i => if (deliveryAt l m i).1 = c then (deliveryAt l m i).2 else 0) deliveries
  /-- Original total of live cable widths. -/
  cableTotal : a.cableTotal = sumWidth (liveWidth ∘ cableAt l m) cables
  /-- Original total of delivery widths. -/
  dataTotal : a.dataTotal = sumWidth (Prod.snd ∘ deliveryAt l m) deliveries
  /-- Initialized cable bins scaled by the common denominator. -/
  pairs : ∀ k < pairs, a.mem (l.cableMean+k) = a.cableTotal
  /-- Initialized data bins scaled by the common denominator. -/
  bins : ∀ k < bins, a.mem (l.dataMean+k) = a.dataTotal*l.labels

/-- Empty directories satisfy all prefix claims before initialization. -/
theorem View.empty (l : Layout) (m : ℕ → ℕ) : View l m ⟨m,0,0⟩ 0 0 0 0 0 :=
  ⟨fun _ _ => rfl,by simp,by simp,rfl,rfl,by simp,by simp⟩

/-- Zeroing both words of the next cell initializes its head and its data demand. -/
theorem View.clear {l m a i} (v : View l m a i 0 0 0 0) (al : Allocated l) (hi : i < l.cells) :
    View l m (Phase.clear.step l i a) (i+1) 0 0 0 0 := by
  have sep := al.heads
  have nn := al.nodes
  constructor
  · intro k hk
    simpa only [Phase.step,Function.update_of_ne (show k ≠ l.data+i by omega),
      Function.update_of_ne (show k ≠ l.heads+i by omega)] using v.input k hk
  · intro k hk
    change Function.update (Function.update a.mem (l.heads+i) 0) (l.data+i) 0 (l.heads+k) = 0
    rw [Function.update_of_ne (by omega)]
    by_cases eq : k = i
    · simp [eq]
    · rw [Function.update_of_ne (by omega)]
      exact v.lists k (by omega)
  · intro k hk
    change Function.update (Function.update a.mem (l.heads+i) 0) (l.data+i) 0 (l.data+k) = 0
    by_cases eq : k = i
    · simp [eq]
    · rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
      exact v.data k (by omega)
  · exact v.cableTotal
  · exact v.dataTotal
  · simp
  · simp

private theorem view_push_input {l : Layout} {m t : ℕ → ℕ} (h : Inputs l m t)
    (al : Allocated l) (c n : ℕ) (e : Incident) :
    Inputs l m (push t l.heads l.nodes n c e.dir e.other e.width) := by
  intro k hk
  have sep := al.heads
  exact (push_outside _ _ _ _ _ _ _ _ _ (by omega) (Or.inl (by omega))).trans (h k hk)

/-- One live cable is added to exactly its two cells in the correct orientations.
An absorbed cable leaves the lists and volumes intact. -/
theorem View.cable {l m a i} (v : View l m a l.cells i 0 0 0)
    (al : Allocated l) (ep : Endpoints l m) (hi : i < l.cableCount) :
    View l m (Phase.cable.step l i a) l.cells (i+1) 0 0 0 := by
  let e := cableAt l m i
  have same := v.input.cable al hi
  have s : a.mem (l.cables+i*3) = e.src := congrArg Cable.src same
  have d : a.mem (l.cables+i*3+1) = e.dst := congrArg Cable.dst same
  have w : a.mem (l.cables+i*3+2) = e.width := congrArg Cable.width same
  have endpoints := ep.cables i hi
  change e.src < l.cells ∧ e.dst < l.cells at endpoints
  by_cases eq : e.src = e.dst
  · simp only [Phase.step,s,d,ite_eq_left eq]
    refine ⟨v.input,?_,v.data,?_,v.dataTotal,by simp,by simp⟩
    · intro c hc
      simp only [incidents,Cable.prepend,show cableAt l m i = e from rfl,ite_eq_left eq]
      exact (v.lists c hc).copy (by omega) (fun _ _ _ => rfl)
    · simpa only [sumWidth,Function.comp_apply,show cableAt l m i = e from rfl,liveWidth,ite_eq_left eq,Nat.add_zero] using v.cableTotal
  · let m1 := push a.mem l.heads l.nodes (i*2) e.src 0 e.dst e.width
    let m2 := push m1 l.heads l.nodes (i*2+1) e.dst 1 e.src e.width
    simp only [Phase.step,s,d,w,ite_eq_right eq]
    refine ⟨view_push_input (view_push_input v.input al e.src (i*2) ⟨0,e.dst,e.width⟩)
      al e.dst (i*2+1) ⟨1,e.src,e.width⟩,?_,?_,?_,v.dataTotal,by simp,by simp⟩
    · let ls c := incidents (cableAt l m) c i
      have old : ∀ k < l.cells, Linked a.mem l.nodes (i*2) (a.mem (l.heads+k)) (ls k) := by
        simpa only [Nat.mul_comm i 2] using v.lists
      let e1 : Incident := ⟨0,e.dst,e.width⟩
      let e2 : Incident := ⟨1,e.src,e.width⟩
      have added := push_lists e1 old al.heads endpoints.1
      intro c hc
      have twice := push_lists e2 added al.heads endpoints.2 c hc
      simpa only [incidents,Cable.prepend,show cableAt l m i = e from rfl,ite_eq_right eq,
        show 2*(i+1) = i*2+1+1 by omega] using twice
    · intro c hc
      have hh := al.heads
      have nn := al.nodes
      have outside1 : m1 (l.data+c) = a.mem (l.data+c) := by apply push_outside <;> omega
      have outside2 : m2 (l.data+c) = m1 (l.data+c) := by apply push_outside <;> omega
      exact outside2.trans (outside1.trans (v.data c hc))
    · simp only [sumWidth,Function.comp_apply,show cableAt l m i = e from rfl,liveWidth,
        ite_eq_right eq,v.cableTotal]

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.LabelIndexVolumes
section
/-! # The per-cell demands and the initial scaled means of the native chooser -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA.LabelTrial

/-- Writing beyond all heads and allocated nodes preserves their lists. -/
private theorem lists_above {l m a i d j k} (v : View l m a l.cells i d j k)
    (al : Allocated l) (hi : i ≤ l.cableCount) {addr : ℕ} (ha : l.data ≤ addr) (value c : ℕ)
    (hc : c < l.cells) :
    let mem := Function.update a.mem addr value
    Linked mem l.nodes (2*i) (mem (l.heads+c)) (incidents (cableAt l m) c i) := by
  have nn := al.nodes
  have hh := al.heads
  dsimp only
  rw [Function.update_of_ne (by omega)]
  apply (v.lists c hc).copy le_rfl
  intro x _ hx
  apply Function.update_of_ne
  omega

/-- Each delivery's width is added exactly once to its cell and the total. -/
theorem View.delivery {l m a i} (v : View l m a l.cells l.cableCount i 0 0)
    (al : Allocated l) (ep : Endpoints l m) (hi : i < l.deliveryCount) :
    View l m (Phase.delivery.step l i a) l.cells l.cableCount (i+1) 0 0 := by
  let d := deliveryAt l m i
  have he := v.input.delivery al hi
  have dest : a.mem (l.deliveries+i*7+4) = d.1 := congrArg Prod.fst he
  have width : a.mem (l.deliveries+i*7+6) = d.2 := congrArg Prod.snd he
  have hc : d.1 < l.cells := ep.deliveries i hi
  have hh := al.heads
  have hn := al.nodes
  simp only [Phase.step,dest,width]
  constructor
  · intro x hx
    exact (Function.update_of_ne (show x ≠ l.data+d.1 by omega) ..).trans (v.input x hx)
  · exact fun c hc' => lists_above v al le_rfl (Nat.le_add_right ..) _ c hc'
  · intro c hc'
    simp only [sumWidth,show deliveryAt l m i = d from rfl]
    by_cases eq : d.1 = c
    · simp [eq,v.data c hc']
    · rw [ite_eq_right eq,Nat.add_zero,Function.update_of_ne (by omega)]
      exact v.data c hc'
  · exact v.cableTotal
  · simp only [sumWidth,Function.comp_apply,v.dataTotal]
    rfl
  · simp
  · simp

/-- Filling the next cable mean bin writes the original total as its numerator.
All cell demands and previously filled bins survive. -/
theorem View.cableBin {l m a i} (v : View l m a l.cells l.cableCount l.deliveryCount i 0)
    (al : Allocated l) : View l m (Phase.cableBins.step l i a)
      l.cells l.cableCount l.deliveryCount (i+1) 0 := by
  have hh := al.heads
  have hn := al.nodes
  have hd := al.data
  constructor
  · intro x hx
    exact (Function.update_of_ne (show x ≠ l.cableMean+i by omega) ..).trans (v.input x hx)
  · exact fun c hc => lists_above v al le_rfl (by omega) _ c hc
  · intro c hc
    exact (Function.update_of_ne (show l.data+c ≠ l.cableMean+i by omega) ..).trans (v.data c hc)
  · exact v.cableTotal
  · exact v.dataTotal
  · intro k hk
    by_cases eq : k = i
    · simp [eq,Phase.step]
    · exact (Function.update_of_ne (show l.cableMean+k ≠ l.cableMean+i by omega) ..).trans (v.pairs k (by omega))
  · simp

/-- Every data mean initially has numerator `Z * total` when scaled by `Z²`. -/
theorem View.dataBin {l m a i} (v : View l m a l.cells l.cableCount l.deliveryCount (l.labels*l.labels) i)
    (al : Allocated l) : View l m (Phase.dataBins.step l i a)
      l.cells l.cableCount l.deliveryCount (l.labels*l.labels) (i+1) := by
  have hh := al.heads
  have hn := al.nodes
  have hd := al.data
  have hb := al.cableMean
  constructor
  · intro x hx
    exact (Function.update_of_ne (show x ≠ l.dataMean+i by omega) ..).trans (v.input x hx)
  · exact fun c hc => lists_above v al le_rfl (by omega) _ c hc
  · intro c hc
    exact (Function.update_of_ne (show l.data+c ≠ l.dataMean+i by omega) ..).trans (v.data c hc)
  · exact v.cableTotal
  · exact v.dataTotal
  · intro k hk
    exact (Function.update_of_ne (show l.cableMean+k ≠ l.dataMean+i by omega) ..).trans (v.pairs k hk)
  · intro k hk
    by_cases eq : k = i
    · simp [eq,Phase.step]
    · exact (Function.update_of_ne (show l.dataMean+k ≠ l.dataMean+i by omega) ..).trans (v.bins k (by omega))

/-- Propagate an indexed invariant through an arbitrary prefix of a directory pass. -/
theorem Phase.prefix_view (p : Phase) (l : Layout) (a : Acc) (V : ℕ → Acc → Prop)
    (init : V 0 a) (step : ∀ i < p.count l, ∀ b, V i b → V (i+1) (p.step l i b))
    {j : ℕ} (hj : j ≤ p.count l) : V j (p.prefix l a j) := by
  induction j with
  | zero => exact init
  | succ j ih => exact step j hj _ (ih (Nat.le_of_succ_le hj))

/-- All list, width and scaled mean words in the final natural image match the
original cable and data rows, including tables with no cells or rows. -/
theorem image_view (l : Layout) (m : ℕ → ℕ) (al : Allocated l) (ep : Endpoints l m) :
    View l m (image l m) l.cells l.cableCount l.deliveryCount (l.labels*l.labels) l.labels := by
  let a : Acc := ⟨m,0,0⟩
  have v0 := Phase.clear.prefix_view l a (fun i b => View l m b i 0 0 0 0) (View.empty l m)
    (fun _ hi _ v => v.clear al hi) le_rfl
  have v1 := Phase.cable.prefix_view l _ (fun i b => View l m b l.cells i 0 0 0) v0
    (fun _ hi _ v => v.cable al ep hi) le_rfl
  have v2 := Phase.delivery.prefix_view l _ (fun i b => View l m b l.cells l.cableCount i 0 0) v1
    (fun _ hi _ v => v.delivery al ep hi) le_rfl
  have v3 := Phase.cableBins.prefix_view l _ (fun i b => View l m b l.cells l.cableCount l.deliveryCount i 0)
    v2 (fun _ _ _ v => v.cableBin al) le_rfl
  exact Phase.dataBins.prefix_view l _ (fun i b => View l m b l.cells l.cableCount l.deliveryCount (l.labels*l.labels) i)
    v3 (fun _ _ _ v => v.dataBin al) le_rfl

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.LabelIndexAllocation
section
/-! # Physical label-index initialization from disjoint arrays and total width bounds -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA VPVNP.BurstRAM

/-- Widening a prefix and its nonnegative weights can only increase its volume. -/
theorem sumWidth_le {f g : ℕ → ℕ} {i j : ℕ} (hij : i ≤ j) (h : ∀ k < j, f k ≤ g k) :
    sumWidth f i ≤ sumWidth g j := by
  induction j generalizing i with
  | zero =>
    have eq : i = 0 := by omega
    simp [eq,sumWidth]
  | succ j ih =>
    by_cases eq : i = j+1
    · subst i
      exact Nat.add_le_add (ih le_rfl (fun k hk => h k (by omega))) (h j (by omega))
    · exact (ih (by omega) (fun k hk => h k (by omega))).trans (Nat.le_add_right ..)

/-- Physical word bounds on the allocated directory and the two aggregate input volumes. -/
structure Fits (l : Layout) (w : ℕ) (m : ℕ → ℕ) : Prop where
  /-- Address of the end of the final allocated array. -/
  addresses : l.dataMean+l.labels ≤ 2^w
  /-- Sum of cable widths including any absorbed row. -/
  cableWidth : sumWidth (Cable.width ∘ cableAt l m) l.cableCount < 2^w
  /-- Sum of all delivery widths. -/
  dataWidth : sumWidth (Prod.snd ∘ deliveryAt l m) l.deliveryCount < 2^w
  /-- Largest scaled initial demand. -/
  dataScaled : sumWidth (Prod.snd ∘ deliveryAt l m) l.deliveryCount*l.labels < 2^w

/-- The declared array allocations and input volumes bound every intermediate
address, subtotal and scaled mean, without any execution-dependent assumption. -/
theorem room_of_fits (l : Layout) (m : ℕ → ℕ) (w : ℕ) (al : Allocated l)
    (ep : Endpoints l m) (fit : Fits l w m) : room l w m := by
  let a : Acc := ⟨m,0,0⟩
  have v0 (i : ℕ) (hi : i ≤ l.cells) := Phase.clear.prefix_view l a (fun j b => View l m b j 0 0 0 0)
    (View.empty l m) (fun _ hj _ v => v.clear al hj) hi
  have v1 (i : ℕ) (hi : i ≤ l.cableCount) := Phase.cable.prefix_view l _
    (fun j b => View l m b l.cells j 0 0 0) (v0 _ le_rfl) (fun _ hj _ v => v.cable al ep hj) hi
  have v2 (i : ℕ) (hi : i ≤ l.deliveryCount) := Phase.delivery.prefix_view l _
    (fun j b => View l m b l.cells l.cableCount j 0 0) (v1 _ le_rfl)
    (fun _ hj _ v => v.delivery al ep hj) hi
  have v3 := Phase.cableBins.prefix_view l _ (fun i b => View l m b l.cells l.cableCount l.deliveryCount i 0)
    (v2 _ le_rfl) (fun _ _ _ v => v.cableBin al) le_rfl
  have v4 (i : ℕ) (hi : i ≤ l.labels) := Phase.dataBins.prefix_view l _
    (fun j b => View l m b l.cells l.cableCount l.deliveryCount (l.labels*l.labels) j)
    v3 (fun _ _ _ v => v.dataBin al) hi
  obtain ⟨ac,ad,ah,an,aData,ab⟩ := al
  have endBound := fit.addresses
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i hi
    exact ⟨by omega,by omega⟩
  · intro i hi
    let e := cableAt l m i
    have v := v1 i hi.le
    have same := v.input.cable ⟨ac,ad,ah,an,aData,ab⟩ hi
    have hs := congrArg Cable.src same
    have hd := congrArg Cable.dst same
    have hw := congrArg Cable.width same
    have ends := ep.cables i hi
    change e.src < l.cells ∧ e.dst < l.cells at ends
    let b := Phase.cable.prefix l (Phase.clear.prefix l a l.cells) i
    change b.mem (l.cables+i*3) = e.src at hs
    change b.mem (l.cables+i*3+1) = e.dst at hd
    change b.mem (l.cables+i*3+2) = e.width at hw
    have low := sumWidth_le (f := liveWidth ∘ cableAt l m) (g := Cable.width ∘ cableAt l m)
      (i := i) le_rfl (fun _ _ => by simp only [Function.comp_apply,liveWidth]; split <;> omega)
    have high := (sumWidth_le (f := Cable.width ∘ cableAt l m) hi (fun _ _ => le_rfl)).trans_lt fit.cableWidth
    change sumWidth (Cable.width ∘ cableAt l m) i+e.width < 2^w at high
    refine ⟨by omega,?_,?_,by omega,by omega,?_⟩
    · rw [hs]; omega
    · rw [hd]; omega
    · rw [v.cableTotal,hw]; omega
  · intro i hi
    let d := deliveryAt l m i
    have v := v2 i hi.le
    have same := v.input.delivery ⟨ac,ad,ah,an,aData,ab⟩ hi
    have hd := congrArg Prod.fst same
    have hw := congrArg Prod.snd same
    let b := Phase.delivery.prefix l (Phase.cable.prefix l (Phase.clear.prefix l a l.cells) l.cableCount) i
    change b.mem (l.deliveries+i*7+4) = d.1 at hd
    change b.mem (l.deliveries+i*7+6) = d.2 at hw
    have hc : d.1 < l.cells := ep.deliveries i hi
    have low := sumWidth_le (f := fun j => if (deliveryAt l m j).1 = d.1 then (deliveryAt l m j).2 else 0)
      (g := Prod.snd ∘ deliveryAt l m) (i := i) le_rfl (fun _ _ => by simp only [Function.comp_apply]; split <;> omega)
    have high := (sumWidth_le (f := Prod.snd ∘ deliveryAt l m) hi (fun _ _ => le_rfl)).trans_lt fit.dataWidth
    change sumWidth (Prod.snd ∘ deliveryAt l m) i+d.2 < 2^w at high
    refine ⟨by omega,?_,?_,?_⟩
    · rw [hd]; omega
    · rw [hd,hw,v.data _ hc]; omega
    · rw [hw,v.dataTotal]; exact high
  · intro i hi
    change l.cableMean+i < 2^w
    omega
  · intro i hi
    have v := v4 i hi.le
    exact ⟨by omega,v.dataTotal ▸ fit.dataScaled⟩

/-- From the actual frame and input rows, the physical program produces both
oriented linked lists, aggregate cell demands, and scaled initial moments with
a linear native tick bound. -/
theorem initializeDirectory {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) :
    let l := layout (pub 0).val (readings m)
    (pub 0).val+56 < 2^w → l.labels*l.labels < 2^w → Allocated l → Endpoints l (readings m) →
    Fits l w (readings m) →
    BoundedRun pub macros program s m
      (setup.slots + (Phase.clear.ticks l + (Phase.cable.ticks l + (Phase.delivery.ticks l +
        (Phase.cableBins.ticks l + Phase.dataBins.ticks l)))))
      (fun z => let a : Acc := ⟨z.mem,z.reg 18,z.reg 19⟩
        View l (readings m) a l.cells l.cableCount l.deliveryCount (l.labels*l.labels) l.labels) := by
  intro l hf hz al ep fit
  apply (program_runs pub macros s m hf hz (room_of_fits l _ w al ep fit)).mono le_rfl
  intro z h
  have eq : Acc.mk z.mem (z.reg 18) (z.reg 19) = image l (readings m) := by
    rw [h.2.2.2,h.2.1,h.2.2.1]
  rw [eq]
  exact image_view l _ al ep

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelTraffic
section
/-! # Traffic rows and initial cache decoded from public memory

A row whose endpoints coincide was absorbed into its cell. It has zero live width in the
balancing calculation. This convention also represents empty slots in the public array.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open MeanChoice RoutingISA.LabelTrial Finset
open scoped BigOperators

/-- Interpret a physical cable triple on the actual finite set of cells. -/
def Cable.traffic {n : ℕ} (e : Cable) (hs : e.src < n) (hd : e.dst < n) : Traffic (Fin n) :=
  .cable ⟨e.src,hs⟩ ⟨e.dst,hd⟩ (liveWidth e)

/-- The complete oriented traffic table, read from three-word cable and seven-word delivery rows. -/
def fromTables (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) :
    Fin l.cableCount ⊕ Fin l.deliveryCount → Traffic (Fin l.cells)
  | .inl i => (cableAt l m i).traffic (ep.cables i i.isLt).1 (ep.cables i i.isLt).2
  | .inr i => .delivery ⟨(deliveryAt l m i).1,ep.deliveries i i.isLt⟩ (deliveryAt l m i).2

/-- Prefix totals sum exactly the consecutive public ordinals. -/
theorem sumWidth_eq_fin (f : ℕ → ℕ) (n : ℕ) : sumWidth f n = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp [sumWidth]
  | succ n ih => rw [sumWidth,ih,Fin.sum_univ_castSucc]; rfl

/-- Initialization writes the cache for the empty set of assigned cells at every cable bin. -/
theorem empty_cable_cache (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) {z : ℕ}
    (x : Fin l.cells → Fin (z+1)) (u v : Fin (z+1)) :
    cache (fromTables l m ep) ∅ x (.inl (u,v)) = sumWidth (liveWidth ∘ cableAt l m) l.cableCount := by
  simp [cache,Fintype.sum_sum_type,fromTables,Cable.traffic,rowNat,factor,sumWidth_eq_fin]

/-- Initialization uses the common denominator `Z²` also for each single-ended delivery bin. -/
theorem empty_data_cache (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) {z : ℕ}
    (x : Fin l.cells → Fin (z+1)) (u : Fin (z+1)) :
    cache (fromTables l m ep) ∅ x (.inr u) = sumWidth (Prod.snd ∘ deliveryAt l m) l.deliveryCount*(z+1) := by
  simp [cache,Fintype.sum_sum_type,fromTables,Cable.traffic,rowNat,factor,sumWidth_eq_fin,Finset.sum_mul]

/-- The full volume used in the word bound counts exactly the live cable widths and incoming data. -/
theorem totalWidth_tables (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) :
    totalWidth (fromTables l m ep) = sumWidth (liveWidth ∘ cableAt l m) l.cableCount +
      sumWidth (Prod.snd ∘ deliveryAt l m) l.deliveryCount := by
  simp only [totalWidth,Fintype.sum_sum_type,fromTables,Cable.traffic,Traffic.width,sumWidth_eq_fin,Function.comp_apply]

/-- The contribution of one live triple at its source or destination. -/
def Cable.atCell (e : Cable) (c : ℕ) (f : Incident → ℕ) : ℕ :=
  if e.src = e.dst then 0 else
    (if c = e.src then f ⟨0,e.dst,e.width⟩ else 0) +
    (if c = e.dst then f ⟨1,e.src,e.width⟩ else 0)

private theorem Cable.prepend_sum (e : Cable) (c : ℕ) (xs : List Incident) (f : Incident → ℕ) :
    ((e.prepend c xs).map f).sum = (xs.map f).sum+e.atCell c f := by
  unfold prepend atCell
  split_ifs <;> simp_all [Nat.add_comm,Nat.add_assoc]

/-- Summing the actual linked rows is identical to summing the relevant incident contribution
from the original public triples, including missing and same-cell rows. -/
theorem incidents_sum (rows : ℕ → Cable) (c n : ℕ) (f : Incident → ℕ) :
    ((incidents rows c n).map f).sum = ∑ i : Fin n, (rows i).atCell c f := by
  induction n with
  | zero => simp [incidents]
  | succ n ih => rw [incidents,Cable.prepend_sum,ih,Fin.sum_univ_castSucc]; rfl

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeMeanPhysicalTables
section
/-! # The sparse public cable and delivery tables return the physical packing labels

The chooser reads the source and destination cell words and the width from each cable
triple. Each delivery contributes its destination and width from the seven-word row.
Slot placement may leave holes or rows for cables absorbed into one cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open MeanChoice LabelIndex Crossing Finset

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable (N : Network D P bits) (cell : N.Site → Cell)
variable {A : Type*} [Fintype A] (recv : A → Cell) (dataWidth : A → ℕ)

/-- Descriptor rows before public numbering and padding. Every live wire and
delivered datum represents its actual number of unit bits. -/
abbrev networkRows :=
  trafficRows (crossSrc N cell) (crossDst N cell) recv (crossWidth N cell) dataWidth

/-- A native label scan starts with the cache decoded from the original traffic tables. -/
def tableCodes (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) (z : ℕ) : Fin l.cells → Fin (z+1) :=
  scanNat (fromTables l m ep) (List.finRange l.cells) ∅ (fun _ => 0) (cache (fromTables l m ep) ∅ (fun _ => 0))

omit [Fintype Cell] [DecidableEq Cell] [Fintype A] in
/-- The row and column conditions on the actual input that suffice for transporting the
physical load calculation. Zero-width rows may name any valid dummy endpoints. -/
theorem placement_of_columns (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m)
    (cells : Cell ≃ Fin l.cells) (edgeOrd : N.CrossingEdge cell ↪ Fin l.cableCount) (dataOrd : A ↪ Fin l.deliveryCount)
    (hc : ∀ e, let t := cableAt l m (edgeOrd e)
      (t.src = (cells (crossSrc N cell e)).val ∧ t.dst = (cells (crossDst N cell e)).val ∧ t.width = crossWidth N cell e) ∨
      (liveWidth t = 0 ∧ crossWidth N cell e = 0))
    (ha : ∀ a, let t := deliveryAt l m (dataOrd a)
      (t.1 = (cells (recv a)).val ∧ t.2 = dataWidth a) ∨ (t.2 = 0 ∧ dataWidth a = 0))
    (ec : ∀ i ∉ Set.range edgeOrd, liveWidth (cableAt l m i) = 0)
    (dc : ∀ i ∉ Set.range dataOrd, (deliveryAt l m i).2 = 0) :
    RowPlacement (networkRows N cell recv dataWidth) (fromTables l m ep) cells (edgeOrd.sumMap dataOrd) := by
  constructor
  · rintro (e|a)
    · let t := cableAt l m (edgeOrd e)
      rcases hc e with ⟨hs,hd,hw⟩ | hz
      · left
        have hdiff : t.src ≠ t.dst := by
          intro h
          exact e.property (cells.injective (Fin.ext (hs.symm.trans (h.trans hd))))
        change Traffic.cable ⟨t.src,_⟩ ⟨t.dst,_⟩ (liveWidth t) =
          Traffic.cable (cells (crossSrc N cell e)) (cells (crossDst N cell e)) (crossWidth N cell e)
        rw [liveWidth,ite_eq_right hdiff,hw]
        exact congrArg₂ (fun a b => Traffic.cable a b (crossWidth N cell e)) (Fin.ext hs) (Fin.ext hd)
      · exact Or.inr hz
    · rcases ha a with ⟨hr,hw⟩ | hz
      · left
        change Traffic.delivery ⟨(deliveryAt l m (dataOrd a)).1,_⟩ (deliveryAt l m (dataOrd a)).2 =
          Traffic.delivery (cells (recv a)) (dataWidth a)
        exact congrArg₂ Traffic.delivery (Fin.ext hr) hw
      · exact Or.inr hz
  · rintro (i|j) h
    · exact ec i (fun ⟨e,he⟩ => h ⟨.inl e,congrArg Sum.inl he⟩)
    · exact dc j (fun ⟨a,ha⟩ => h ⟨.inr a,congrArg Sum.inr ha⟩)

/-- Visiting the actual cells in increasing public ordinal order yields their original
physical packing codes, including sparse arrays and absorbed edges. -/
theorem tableCodes_eq_meanPackedCodes (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m)
    (cells : Cell ≃ Fin l.cells) {edgeOrd : N.CrossingEdge cell ↪ Fin l.cableCount} {dataOrd : A ↪ Fin l.deliveryCount}
    (p : RowPlacement (networkRows N cell recv dataWidth) (fromTables l m ep) cells (edgeOrd.sumMap dataOrd)) (z : ℕ) :
    tableCodes l m ep z = meanPackedCodes N cell recv dataWidth ((List.finRange l.cells).map cells.symm) z ∘ cells.symm := by
  let cs := (List.finRange l.cells).map cells.symm
  have order : cs.map cells = List.finRange l.cells := by simp [cs,List.map_map,Function.comp_def]
  have h := p.scan cs ∅ (fun _ => (0 : Fin (z+1)))
  rw [order,map_empty] at h
  have hf := scanNat_eq_follow (crossSrc N cell) (crossDst N cell) recv (crossWidth N cell) dataWidth
    (fun e => e.property) cs ∅ (fun _ => (0 : Fin (z+1)))
  change tableCodes l m ep z = (scanNat (networkRows N cell recv dataWidth) cs ∅ (fun _ => 0)
    (cache (networkRows N cell recv dataWidth) ∅ (fun _ => 0))) ∘ cells.symm at h
  rw [hf] at h
  exact h

/-- Decoding an output symbol from the physical arrays produces the same product label
used for the directed packet bins. -/
theorem decoded_tableCodes (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m)
    (cells : Cell ≃ Fin l.cells) {edgeOrd : N.CrossingEdge cell ↪ Fin l.cableCount} {dataOrd : A ↪ Fin l.deliveryCount}
    (p : RowPlacement (networkRows N cell recv dataWidth) (fromTables l m ep) cells (edgeOrd.sumMap dataOrd))
    (n d : ℕ) (hd : 0 < d) (c : Cell) :
    decodeProduct n d hd (tableCodes l m ep (d^(n+1)-1) (cells c)) =
      meanPackedLabel N cell recv dataWidth ((List.finRange l.cells).map cells.symm) n d hd c := by
  rw [tableCodes_eq_meanPackedCodes N cell recv dataWidth l m ep cells p]
  simp [meanPackedLabel]

/-- The two simultaneous load bounds for the labels decoded directly from the original public
arrays, with zero slots and ascending public cell order. -/
theorem tableCodes_balanced (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m)
    (cells : Cell ≃ Fin l.cells) {edgeOrd : N.CrossingEdge cell ↪ Fin l.cableCount} {dataOrd : A ↪ Fin l.deliveryCount}
    (p : RowPlacement (networkRows N cell recv dataWidth) (fromTables l m ep) cells (edgeOrd.sumMap dataOrd))
    (n d : ℕ) (hd : 0 < d) {W : ℝ} {M : ℕ} (h : PackedLabelBudget N cell recv dataWidth W M (d^(n+1))) :
    let label := fun c => decodeProduct n d hd (tableCodes l m ep (d^(n+1)-1) (cells c))
    (∀ u v, Balancing.load (Balancing.cable (fun b : LiveBit N cell => crossSrc N cell b.1)
      (fun b : LiveBit N cell => crossDst N cell b.1) u v) label ≤ 4*W/(d^(n+1) : ℕ)^2) ∧
    ∀ u, Balancing.load (Balancing.datum (fun b : Balancing.Bits dataWidth => recv b.1) u) label ≤ 4*W/(d^(n+1) : ℕ) := by
  intro label
  let cs := (List.finRange l.cells).map cells.symm
  have eq : label = meanPackedLabel N cell recv dataWidth cs n d hd :=
    funext (decoded_tableCodes N cell recv dataWidth l m ep cells p n d hd)
  have hd' : cs.Nodup := List.Nodup.map cells.symm.injective (List.nodup_finRange l.cells)
  have hc' : cs.toFinset = univ := by
    ext c
    simp [cs,List.mem_map]
    exact cells.symm.surjective c
  rw [eq]
  exact meanPackedLoads N cell recv dataWidth cs hd' hc' n d hd h

end Cube.Physical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelStageScan
section
/-! # The ascending RAM stages return the sparse scan's physical packing codes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open _root_.OAI.Computability.BorderVNP.Cube Cube.MeanChoice

variable {n : ℕ} {I : Type*} [Fintype I]

/-- The forward ordinal loop and the list-based recursive sparse scan have the same
result at their normal end, including the case of an empty set of cells. -/
theorem stage_eq_scanNat (rows : I → Traffic (Fin n)) (z : ℕ) :
    stage rows z n = scanNat rows (List.finRange n) ∅ (fun _ => 0) (cache rows ∅ (fun _ => 0)) := by
  let rest (k : ℕ) := scanNat rows ((List.finRange n).drop k) (cellsBefore n k)
    (stage rows z k) (cache rows (cellsBefore n k) (stage rows z k))
  have step (k : ℕ) (h : k < n) : rest k = rest (k+1) := by
    let c : Fin n := ⟨k,h⟩
    have split : (List.finRange n).drop k = c :: (List.finRange n).drop (k+1) := by
      have len : k < (List.finRange n).length := by simpa using h
      have front : (List.finRange n)[k] = c := List.getElem_finRange len
      exact (List.cons_getElem_drop_succ (h := len)).symm.trans
        (congrArg (fun a => a :: (List.finRange n).drop (k+1)) front)
    have fresh : c ∉ cellsBefore n k := by simp [c,cellsBefore]
    dsimp only [rest]
    rw [split,scanNat,ite_eq_right fresh,stage,dite_eq_left h,cellsBefore_succ h]
    simp only [scoreNat,commit_cache]
    rfl
  have all (k : ℕ) (h : k ≤ n) : rest 0 = rest k := by
    induction k with
    | zero => rfl
    | succ k ih => exact (ih (by omega)).trans (step k (by omega))
  have h := all n le_rfl
  have done : (List.finRange n).drop n = [] := List.drop_eq_nil_iff.mpr (by simp)
  simpa [rest,done,cellsBefore,scanNat,stage] using h.symm

/-- Applied to the actual decoded traffic arrays, the last native ordinal stage is the
input used by the physical balanced-label calculation. -/
theorem stage_tables (l : Cube.LabelIndex.Layout) (m : ℕ → ℕ) (ep : Cube.LabelIndex.Endpoints l m) (z : ℕ) :
    stage (Cube.LabelIndex.fromTables l m ep) z l.cells = Cube.Physical.tableCodes l m ep z :=
  stage_eq_scanNat _ _

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelISAScan
section
/-! # Scanning only the cables incident at the cell being assigned

Registers 26 and 27 sum the conditional numerators before and after one label trial.
The pointer guard stops on the actual zero link in memory. No counter ranges over all
the cables in the grid.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Current cell, candidate, ordered bin and two directory bases. -/
structure Query where
  /-- Alphabet size. -/
  Z : ℕ
  /-- Cell being assigned. -/
  cell : ℕ
  /-- Candidate label. -/
  cand : ℕ
  /-- Source bin. -/
  src : ℕ
  /-- Destination bin. -/
  dst : ℕ
  /-- Labels array address. -/
  labels : ℕ
  /-- Incidence-node array address. -/
  nodes : ℕ

/-- The physical parameters that are common to every cable in a bin. -/
def Query.loaded (q : Query) (z : NatState) := z.reg 0 = q.Z ∧ z.reg 1 = q.cell ∧
  z.reg 2 = q.cand ∧ z.reg 3 = q.src ∧ z.reg 4 = q.dst ∧ z.reg 20 = 1 ∧
  z.reg 21 = q.labels ∧ z.reg 23 = 0 ∧ z.reg 29 = q.nodes ∧ z.reg 30 = 4

/-- The two incident contributions read from the label of the opposite endpoint. -/
def Query.weights (q : Query) (m : ℕ → ℕ) (e : Incident) : ℕ × ℕ :=
  let otherBin := if e.dir = 0 then q.dst else q.src
  let ownBin := if e.dir = 0 then q.src else q.dst
  let old := edgeBefore q.Z q.cell e.other (m (q.labels+e.other)) otherBin e.width
  (old, edgeAfter q.Z q.cand ownBin old)

/-- Bounds for each visited row address and its indirectly read label. -/
def Query.room (q : Query) (w : ℕ) (m : ℕ → ℕ) : ℕ → List Incident → Prop
  | _, [] => True
  | ptr, e :: es => nodeAddr q.nodes ptr + 3 < 2^w ∧ q.labels+e.other < 2^w ∧
      e.width * q.Z^2 < 2^w ∧ q.room w m (m (nodeAddr q.nodes ptr)) es

/-- The two sums of all rows in this incident list. -/
def Query.sums (q : Query) (m : ℕ → ℕ) (es : List Incident) : ℕ × ℕ :=
  ((es.map (fun e => (q.weights m e).1)).sum, (es.map (fun e => (q.weights m e).2)).sum)

/-- Add both contributions returned by the single-row kernel. -/
def addWeights : Code := .seq (.binary .add 26 26 9) (.binary .add 27 27 10)

/-- Read, evaluate, and add one actual incidence node. -/
def scanStep : Code := .seq readNode (.seq edgeContrib addWeights)

/-- Follow physical successor links to the first null pointer. -/
def scan : Code := .whileLt 23 24 scanStep

private theorem stable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m tr t mt} (r : Runs pub macros c s m tr t mt) (q : Query)
    (h : q.loaded (.ofWords s m))
    (keep : ∀ k ∈ ([0,1,2,3,4,20,21,23,29,30] : List Reg), c.keeps k = true) :
    q.loaded (.ofWords t mt) := by
  rcases h with ⟨h₀,h₁,h₂,h₃,h₄,h₂₀,h₂₁,h₂₃,h₂₉,h₃₀⟩
  unfold Query.loaded NatState.ofWords readings at *
  simp only [r.keepsReg (keep 0 (by decide)),r.keepsReg (keep 1 (by decide)),
    r.keepsReg (keep 2 (by decide)),r.keepsReg (keep 3 (by decide)),
    r.keepsReg (keep 4 (by decide)),r.keepsReg (keep 20 (by decide)),r.keepsReg (keep 21 (by decide)),
    r.keepsReg (keep 23 (by decide)),r.keepsReg (keep 29 (by decide)),r.keepsReg (keep 30 (by decide))]
  exact ⟨h₀,h₁,h₂,h₃,h₄,h₂₀,h₂₁,h₂₃,h₂₉,h₃₀⟩

private theorem cost_append {w : ℕ} (a b : List (TeamRAM.Event w)) :
    traceCost (a++b) = traceCost a + traceCost b := VPVNP.RAMBuckets.cost_append ..

private theorem same_memory {w : ℕ} {a b : Memory w} (h : readings a = readings b) : a = b := by
  funext k; exact Fin.ext (congrFun h k)

private theorem row_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (q : Query) (hz : 0 < q.Z) (s : Bank w) (m : Memory w) (h : q.loaded (.ofWords s m))
    (e : Incident) (ptr : ℕ) (hp : (s 24).val = ptr) (live : 0 < ptr)
    (dir : readings m (nodeAddr q.nodes ptr+1) = e.dir)
    (other : readings m (nodeAddr q.nodes ptr+2) = e.other)
    (width : readings m (nodeAddr q.nodes ptr+3) = e.width)
    (room : nodeAddr q.nodes ptr + 3 < 2^w) (lab : q.labels+e.other < 2^w)
    (mass : e.width*q.Z^2 < 2^w)
    (lo : (s 26).val + (q.weights (readings m) e).1 < 2^w)
    (hi : (s 27).val + (q.weights (readings m) e).2 < 2^w) :
    ∃ tr t, Runs pub macros scanStep s m tr t m ∧ traceCost tr ≤ 23 ∧
      q.loaded (.ofWords t m) ∧ (t 24).val = readings m (nodeAddr q.nodes ptr) ∧
      (t 26).val = (s 26).val + (q.weights (readings m) e).1 ∧
      (t 27).val = (s 27).val + (q.weights (readings m) e).2 := by
  let z := NatState.ofWords s m
  have hzload : q.loaded z := h
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₂₀,h₂₁,_,h₂₉,h₃₀⟩ := hzload
  change z.mem _ = _ at dir other width
  have hptr : z.reg 24 = ptr := hp
  have safe := readNode_safe w (readings pub) z h₂₀ h₃₀ (hptr ▸ live)
    (by simpa only [h₂₉,hptr] using room) (by simpa only [h₂₁,h₂₉,hptr,other] using lab)
  obtain ⟨gs,b,mb,read,rcost,he⟩ := readNode.runFixed pub macros s m safe
  obtain ⟨next,hd,ho,hw,hl,hm,_⟩ := readNode_eval (readings pub) z h₂₀ h₃₀
  rw [← he] at next hd ho hw hl hm
  have me : mb = m := same_memory hm
  subst mb
  rw [h₂₉,hptr] at next hd ho hw hl
  rw [h₂₁,other] at hl
  rw [dir] at hd
  rw [other] at ho
  rw [width] at hw
  have hb := stable read q h (by decide)
  obtain ⟨b₀,b₁,b₂,b₃,b₄,_⟩ := hb
  obtain ⟨u,edge,old,new,_⟩ := edgeContrib_run (pub := pub) (macros := macros) (m := m) b
    (by change 0 < (NatState.ofWords b m).reg 0; simpa only [b₀] using hz)
    (by change (NatState.ofWords b m).reg 8 * (NatState.ofWords b m).reg 0 ^ 2 < _; simpa only [hw,b₀] using mass)
  change (b 0).val = _ at b₀
  change (b 1).val = _ at b₁
  change (b 2).val = _ at b₂
  change (b 3).val = _ at b₃
  change (b 4).val = _ at b₄
  change (b 5).val = _ at hd
  change (b 6).val = _ at ho
  change (b 7).val = _ at hl
  change (b 8).val = _ at hw
  change (b 24).val = _ at next
  simp only [b₀,b₁,b₂,b₃,b₄,hd,ho,hl,hw] at old new
  have a : (u 9).val = (q.weights (readings m) e).1 := old
  have d : (u 10).val = (q.weights (readings m) e).2 := new
  have e26 : u 26 = s 26 := (edge.keepsReg (by decide)).trans (read.keepsReg (by decide))
  have e27 : u 27 = s 27 := (edge.keepsReg (by decide)).trans (read.keepsReg (by decide))
  have usafe : addWeights.fixedSafe w (readings pub) (.ofWords u m) := by
    simpa [addWeights, Code.fixedSafe, Code.fixedEval, Code.safeReadOnly, Code.evalNat,
      addressOpFits, NatState.ofWords, readings, Function.update, a,d,e26,e27] using And.intro lo hi
  obtain ⟨fs,t,mt,add,acost,ae⟩ := addWeights.runFixed pub macros u m usafe
  have mt' : mt = m := same_memory (congrArg NatState.mem ae)
  subst mt
  have values : (t 26).val = (s 26).val + (q.weights (readings m) e).1 ∧
      (t 27).val = (s 27).val + (q.weights (readings m) e).2 := by
    have eqr := congrArg NatState.reg ae
    simpa [addWeights, Code.fixedEval, Code.evalNat, addressOp, NatState.ofWords, readings,
      Function.update, a,d,e26,e27] using And.intro (congrFun eqr 26) (congrFun eqr 27)
  have rr : Runs pub macros scanStep s m _ t m := read.seq (edge.seq add)
  have ce := edge.deterministic_cost edgeContrib_deterministic
  simp only [List.length_replicate] at ce
  refine ⟨_,t,rr,?_,stable rr q h (by decide),?_,values⟩
  ·
    rw [cost_append,cost_append]
    change traceCost gs ≤ 12 at rcost
    change traceCost fs ≤ 2 at acost
    omega
  · rw [add.keepsReg (k := 24) (by decide),edge.keepsReg (k := 24) (by decide)]
    exact next

/-- The actual loop returns the sum of the old and new scaled contributions in
registers 26 and 27. Each visited node costs at most 24 ticks including its guard. -/
theorem scan_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (q : Query) (hz : 0 < q.Z) (s : Bank w) (m : Memory w) (h : q.loaded (.ofWords s m))
    {ptr : ℕ} {es : List Incident} (hp : (s 24).val = ptr)
    (chain : Chain (readings m) q.nodes ptr es) (room : q.room w (readings m) ptr es)
    (lo : (s 26).val + (q.sums (readings m) es).1 < 2^w)
    (hi : (s 27).val + (q.sums (readings m) es).2 < 2^w) :
    ∃ tr t, Runs pub macros scan s m tr t m ∧ traceCost tr ≤ 24*es.length+1 ∧
      (t 26).val = (s 26).val + (q.sums (readings m) es).1 ∧
      (t 27).val = (s 27).val + (q.sums (readings m) es).2 := by
  induction chain generalizing s with
  | nil =>
    have hz' := h.2.2.2.2.2.2.2.1
    exact ⟨_,s,.whileDone (show ¬ (s 23).val < (s 24).val by omega),by change 1 ≤ 24*0+1; decide,
      by simp [Query.sums], by simp [Query.sums]⟩
  | @cons ptr e es live hd ho hw _ ih =>
    rcases room with ⟨hr,hl,hm,rest⟩
    have sums : q.sums (readings m) (e::es) =
      ((q.weights (readings m) e).1+(q.sums (readings m) es).1,
       (q.weights (readings m) e).2+(q.sums (readings m) es).2) := by simp [Query.sums]
    rw [sums] at lo hi ⊢
    obtain ⟨gs,b,run,cost,loaded,next,old,new⟩ := row_run pub macros q hz s m h e ptr hp
      live hd ho hw hr hl hm (by omega) (by omega)
    obtain ⟨fs,t,tail,tc,t₁,t₂⟩ := ih b loaded next rest (by omega) (by omega)
    have zero : (s 23).val = 0 := h.2.2.2.2.2.2.2.1
    refine ⟨_,t,.whileStep (show (s 23).val < (s 24).val by omega) run tail,?_,by omega,by omega⟩
    change 1+traceCost (gs++fs) ≤ _
    rw [cost_append,List.length_cons,Nat.mul_succ]
    omega

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelISABins
section
/-! # Fixed ISA calculation of a cable or delivery bin in §8.1

Ordered cable bins occupy the first `Z²` positions in row-major order. The next
`Z` positions hold the delivery bins. Every numerator, including delivery, has
the common denominator `Z²`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM

/-- Dimensions and the six arrays used during the trial and commit passes. -/
structure Frame where
  /-- Alphabet size. -/
  Z : ℕ
  /-- Number of cells in public order. -/
  cells : ℕ
  /-- Output label array. -/
  labels : ℕ
  /-- One-based heads of the incident lists. -/
  heads : ℕ
  /-- Four-word incidence nodes. -/
  nodes : ℕ
  /-- Total delivery width per cell. -/
  demands : ℕ
  /-- Scaled ordered cable-bin means. -/
  cables : ℕ
  /-- Scaled delivery-bin means. -/
  data : ℕ

/-- Load the sparse layout already constructed in the public frame. -/
def Frame.decode (b : ℕ) (m : ℕ → ℕ) : Frame :=
  ⟨m (b+56),m (b+11),m (b+48),m (b+49),m (b+50),m (b+51),m (b+52),m (b+53)⟩

/-- The common 13 parameters preserved by all trials. -/
def params : List Reg := [0,19,20,21,23,28,29,30,34,35,36,38,39]

/-- Value of a fixed parameter register. -/
def Frame.param (p : Frame) : ℕ → ℕ
  | 0 => p.Z | 19 => p.cells | 20 => 1 | 21 => p.labels | 23 => 0
  | 28 => p.heads | 29 => p.nodes | 30 => 4 | 34 => p.demands | 35 => p.cables
  | 36 => p.data | 38 => p.Z^2 | 39 => p.Z^2+p.Z | _ => 0

/-- The common layout is in the physical register bank. -/
def Frame.loaded (p : Frame) (z : NatState) := ∀ k ∈ params, z.reg k = p.param k.val

/-- Register 37 ranges over all bins for the particular cell and label in 1 and 2. -/
def Frame.ready (p : Frame) (c v i : ℕ) (z : NatState) := p.loaded z ∧
  z.reg 1 = c ∧ z.reg 2 = v ∧ z.reg 37 = i

/-- Physical cache address for one bin ordinal. -/
def Frame.cacheAddr (p : Frame) (i : ℕ) := if i < p.Z^2 then p.cables+i else p.data+(i-p.Z^2)

/-- Cable query associated to a row-major bin. -/
def Frame.query (p : Frame) (c v i : ℕ) : Query :=
  ⟨p.Z,c,v,i/p.Z,i%p.Z,p.labels,p.nodes⟩

/-- Total contribution of the incident rows before and after assigning this label. -/
def Frame.incident (p : Frame) (c v i : ℕ) (m : ℕ → ℕ) (es : List Incident) : ℕ × ℕ :=
  if i < p.Z^2 then (p.query c v i).sums m es else
    let old := m (p.demands+c)*p.Z
    (old, if v = i-p.Z^2 then old*p.Z else 0)

/-- The linked list has this physical image, the probes are in address space,
and the scaled incident masses fit the selected word width. -/
def Frame.room (p : Frame) (w c v i : ℕ) (m : ℕ → ℕ) (es : List Incident) : Prop :=
  0 < p.Z ∧ p.cacheAddr i < 2^w ∧
  (if i < p.Z^2 then
     let q := p.query c v i
     let ptr := m (p.heads+c)
     p.heads+c < 2^w ∧ Chain m p.nodes ptr es ∧ q.room w m ptr es ∧
       (q.sums m es).1 < 2^w ∧ (q.sums m es).2 < 2^w
   else p.demands+c < 2^w ∧ m (p.demands+c)*p.Z^2 < 2^w)

/-- Compute both indices, fetch the head, and clear the incident sum registers. -/
def cableStart : Code := .block [.binary .div 3 37 0, .binary .mod 4 37 0,
  .binary .add 31 35 37, .binary .add 25 28 1, .load 24 25, .copy 26 23, .copy 27 23]

/-- A data bin needs one aggregated data word and no traversal. -/
def dataBin : Code := .block [.binary .sub 3 37 38, .binary .add 31 36 3,
  .binary .add 25 34 1, .load 26 25, .binary .mul 26 26 0,
  .ifEq 2 3 (.binary .mul 27 26 0) (.copy 27 23)]

/-- Obtain a true cache address and the two sums of its incident contributions. -/
def binContrib : Code := .ifLt 37 38 (.seq cableStart scan) dataBin

/-- The per-bin scan is deterministic and read-only. -/
theorem binContrib_deterministic : binContrib.deterministic = true := by decide

/-- Parameters and the surrounding loop cursors survive each bin. -/
theorem binContrib_keeps : ∀ k ∈ params ++ [1,2,16,17,18,37], binContrib.keeps k = true := by decide

private theorem cable_start (p : Frame) (w c v i : ℕ) (z : NatState) (pub : Arg → ℕ)
    (h : p.ready c v i z) (hz : 0 < p.Z) (hc : i < p.Z^2)
    (addr : p.cacheAddr i < 2^w) (head : p.heads+c < 2^w) :
    let t := cableStart.fixedEval pub z
    cableStart.fixedSafe w pub z ∧ (p.query c v i).loaded t ∧ t.reg 31 = p.cacheAddr i ∧
      t.reg 24 = z.mem (p.heads+c) ∧ t.reg 26 = 0 ∧ t.reg 27 = 0 ∧ t.mem = z.mem := by
  obtain ⟨l,h₁,h₂,h₃₇⟩ := h
  have h₀ := l 0 (by decide)
  have h₂₀ := l 20 (by decide)
  have h₂₁ := l 21 (by decide)
  have h₂₃ := l 23 (by decide)
  have h₂₈ := l 28 (by decide)
  have h₂₉ := l 29 (by decide)
  have h₃₀ := l 30 (by decide)
  have h₃₅ := l 35 (by decide)
  simp [Frame.param] at h₀ h₂₀ h₂₁ h₂₃ h₂₈ h₂₉ h₃₀ h₃₅
  simp [Frame.cacheAddr,hc] at addr
  simp [cableStart, Code.block, Code.fixedSafe, Code.fixedEval, Code.evalNat, Code.safeReadOnly,
    addressOp, addressOpFits, Function.update, Frame.query, Frame.cacheAddr, Query.loaded,
    h₀,h₁,h₂,h₂₀,h₂₁,h₂₃,h₂₈,h₂₉,h₃₀,h₃₅,h₃₇,hz,hc,head,addr]

private theorem data_bin (p : Frame) (w c v i : ℕ) (z : NatState) (pub : Arg → ℕ)
    (h : p.ready c v i z) (hz : 0 < p.Z) (hc : ¬ i < p.Z^2) (es : List Incident)
    (addr : p.cacheAddr i < 2^w) (dat : p.demands+c < 2^w)
    (fit : z.mem (p.demands+c)*p.Z^2 < 2^w) :
    let t := dataBin.fixedEval pub z
    dataBin.fixedSafe w pub z ∧ t.reg 31 = p.cacheAddr i ∧ t.reg 26 = (p.incident c v i z.mem es).1 ∧
      t.reg 27 = (p.incident c v i z.mem es).2 ∧ t.mem = z.mem := by
  obtain ⟨l,h₁,h₂,h₃₇⟩ := h
  have h₀ := l 0 (by decide)
  have h₂₃ := l 23 (by decide)
  have h₃₄ := l 34 (by decide)
  have h₃₆ := l 36 (by decide)
  have h₃₈ := l 38 (by decide)
  simp [Frame.param] at h₀ h₂₃ h₃₄ h₃₆ h₃₈
  simp [Frame.cacheAddr,hc] at addr
  rw [pow_two, ← Nat.mul_assoc] at fit
  have partFit := (Nat.le_mul_of_pos_right _ hz).trans_lt fit
  by_cases hv : v = i - p.Z^2 <;>
    simp [dataBin, Code.block, Code.fixedSafe, Code.fixedEval, Code.evalNat, Code.safeReadOnly,
      addressOp, addressOpFits, Function.update, Frame.incident,Frame.cacheAddr,
      h₀,h₁,h₂,h₂₃,h₃₄,h₃₆,h₃₇,h₃₈,hc,hv,le_of_not_gt hc,addr,dat,partFit,fit]

/-- One complete physical bin calculation returns both scaled sums and the correct
cache address. Its only nonconstant work is a walk along this cell's incidence list. -/
theorem binContrib_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (p : Frame) (c v i : ℕ) (s : Bank w) (m : Memory w) (es : List Incident)
    (ready : p.ready c v i (.ofWords s m)) (room : p.room w c v i (readings m) es) :
    ∃ tr t, Runs pub macros binContrib s m tr t m ∧ traceCost tr ≤ 24*es.length+12 ∧
      (t 31).val = p.cacheAddr i ∧ (t 26).val = (p.incident c v i (readings m) es).1 ∧
      (t 27).val = (p.incident c v i (readings m) es).2 := by
  obtain ⟨hz,addr,space⟩ := room
  have h₃₇ : (s 37).val = i := ready.2.2.2
  have h₃₈ : (s 38).val = p.Z^2 := ready.1 38 (by decide)
  by_cases hc : i < p.Z^2
  · have guard : s 37 < s 38 := show (s 37).val < (s 38).val by omega
    simp only [hc,ite_true] at space
    obtain ⟨head,chain,fit,lo,hi⟩ := space
    obtain ⟨safe,qload,h31,ptr,h26,h27,hm⟩ := cable_start p w c v i _ (readings pub) ready hz hc addr head
    obtain ⟨gs,b,mb,start,cs,he⟩ := cableStart.runFixed pub macros s m safe
    rw [← he] at qload h31 ptr h26 h27 hm
    have hmem : mb = m := funext fun k => Fin.ext (congrFun hm k)
    subst mb
    change (b 26).val = 0 at h26
    change (b 27).val = 0 at h27
    obtain ⟨fs,t,run,cost,a,d⟩ := scan_run pub macros (p.query c v i) hz b m qload ptr chain fit
      (by simpa [h26] using lo) (by simpa [h27] using hi)
    refine ⟨_,t,.ifLt (by simpa [guard] using start.seq run),?_,?_,?_,?_⟩
    · change 1 + traceCost (gs++fs) ≤ _
      rw [show traceCost (gs++fs) = traceCost gs + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
      change traceCost gs ≤ 7 at cs
      omega
    · rw [run.keepsReg (k := 31) (by decide)]; exact h31
    · simpa [Frame.incident,hc,h26] using a
    · simpa [Frame.incident,hc,h27] using d
  · have guard : ¬ s 37 < s 38 := show ¬ (s 37).val < (s 38).val by omega
    simp only [hc,ite_false] at space
    obtain ⟨safe,h31,h26,h27,hm⟩ := data_bin p w c v i _ (readings pub) ready hz hc es addr space.1 space.2
    obtain ⟨gs,t,mt,run,cost,he⟩ := dataBin.runFixed pub macros s m safe
    rw [← he] at h31 h26 h27 hm
    have hmem : mt = m := funext fun k => Fin.ext (congrFun hm k)
    subst mt
    refine ⟨_,t,.ifLt (by simpa [guard] using run),?_,h31,h26,h27⟩
    change 1 + traceCost gs ≤ _
    change traceCost gs ≤ 8 at cost
    omega

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelTrafficRead
section
/-! # Reading the incident bin subtotals from the actual label directory

The native edge test consults an opposite cell's stored label precisely when it precedes the
current cell. Incoming data uses its aggregated cell word. The following identities account
for every affected row, in either cable orientation, with the common `Z²` denominator.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open _root_.OAI.Computability.BorderVNP.Cube Cube.MeanChoice Cube.LabelIndex Finset
open scoped BigOperators

variable {n z : ℕ}

private def side (after : Bool) (ab : ℕ × ℕ) := if after then ab.2 else ab.1

private def oneQuery (c : Fin n) (v u t : Fin (z+1)) (lab nodes : ℕ) : Query :=
  ⟨z+1,c.val,v.val,u.val,t.val,lab,nodes⟩

private theorem one_weight (s : Finset (Fin n)) (x : Fin n → Fin (z+1)) (c o : Fin n)
    (v u t : Fin (z+1)) (lab nodes dir w : ℕ) (m : ℕ → ℕ) (hc : c ∉ s) (ho : o ≠ c)
    (prior : o ∈ s ↔ o < c) (read : o < c → m (lab+o.val) = (x o).val) (after : Bool) :
    side after ((oneQuery c v u t lab nodes).weights m ⟨dir,o.val,w⟩) =
      rowNat (if after then insert c s else s) (if after then Function.update x c v else x)
        (.inl (u,t)) (orientedCable dir c o w) := by
  have h := edgeContrib_rows s x c o v u t dir w hc ho prior
  have old : edgeBefore (z+1) c.val o.val (m (lab+o.val)) (if dir = 0 then t.val else u.val) w =
      edgeBefore (z+1) c.val o.val (x o).val (if dir = 0 then t.val else u.val) w := by
    by_cases hp : o < c
    · rw [read hp]
    · simp only [edgeBefore,(show ¬o.val < c.val from hp),ite_false]
  cases after
  · simpa only [side,Bool.false_eq_true,ite_false,Query.weights,oneQuery,old] using h.1
  · simpa only [side,ite_true,Query.weights,oneQuery,old] using h.2

private theorem one_atCell (e : Cable) (hs : e.src < n) (hd : e.dst < n) (c : Fin n)
    (s : Finset (Fin n)) (x : Fin n → Fin (z+1)) (v u t : Fin (z+1)) (lab nodes : ℕ) (m : ℕ → ℕ)
    (prior : ∀ o, o ∈ s ↔ o < c) (read : ∀ o : Fin n, o < c → m (lab+o.val) = (x o).val)
    (after : Bool) :
    e.atCell c.val (fun i => side after ((oneQuery c v u t lab nodes).weights m i)) =
      if touches c (e.traffic hs hd) then
        rowNat (if after then insert c s else s) (if after then Function.update x c v else x)
          (.inl (u,t)) (e.traffic hs hd) else 0 := by
  let a : Fin n := ⟨e.src,hs⟩
  let b : Fin n := ⟨e.dst,hd⟩
  have hc : c ∉ s := (prior c).not.mpr (lt_irrefl c)
  by_cases hsame : e.src = e.dst
  · simp [Cable.atCell,Cable.traffic,liveWidth,hsame,rowNat]
  by_cases ha : a = c
  · subst c
    have hb : b ≠ a := fun h => hsame (congrArg Fin.val h).symm
    have h := one_weight s x a b v u t lab nodes 0 e.width m hc hb (prior b) (read b) after
    simpa [Cable.atCell,Cable.traffic,liveWidth,orientedCable,touches,a,b,hsame] using h
  by_cases hb : b = c
  · subst c
    have h := one_weight s x b a v u t lab nodes 1 e.width m hc ha (prior a) (read a) after
    simpa [Cable.atCell,Cable.traffic,liveWidth,orientedCable,touches,a,b,hsame,Ne.symm hsame] using h
  · have ha' : c.val ≠ e.src := fun h => ha (Fin.ext h.symm)
    have hb' : c.val ≠ e.dst := fun h => hb (Fin.ext h.symm)
    simp [Cable.atCell,hsame,ha',hb',Cable.traffic,touches,Fin.ext_iff,Ne.symm ha',Ne.symm hb']

private theorem cable_side (l : Layout) (before : ℕ → ℕ) (ep : Endpoints l before) (m : ℕ → ℕ)
    (c : Fin l.cells) (s : Finset (Fin l.cells)) (x : Fin l.cells → Fin (z+1)) (v u t : Fin (z+1))
    (lab nodes : ℕ) (prior : ∀ o, o ∈ s ↔ o < c)
    (read : ∀ o : Fin l.cells, o < c → m (lab+o.val) = (x o).val) (after : Bool) :
    ((incidents (cableAt l before) c.val l.cableCount).map
      (fun i => side after ((oneQuery c v u t lab nodes).weights m i))).sum =
      incidentSum (fromTables l before ep) c (if after then insert c s else s)
        (if after then Function.update x c v else x) (.inl (u,t)) := by
  rw [incidents_sum,incidentSum,sum_filter,Fintype.sum_sum_type]
  conv_rhs => rhs; equals 0 =>
    apply sum_eq_zero
    intro j _
    split_ifs <;> rfl
  rw [add_zero]
  apply sum_congr rfl
  intro i _
  exact one_atCell (cableAt l before i) (ep.cables i i.isLt).1
    (ep.cables i i.isLt).2 c s x v u t lab nodes m prior read after

/-- Old and new cable subtotals from the actual indexed incident list. -/
theorem cable_subtotals (l : Layout) (before : ℕ → ℕ) (ep : Endpoints l before) (m : ℕ → ℕ)
    (c : Fin l.cells) (s : Finset (Fin l.cells)) (x : Fin l.cells → Fin (z+1)) (v u t : Fin (z+1))
    (lab nodes : ℕ) (prior : ∀ o, o ∈ s ↔ o < c)
    (read : ∀ o : Fin l.cells, o < c → m (lab+o.val) = (x o).val) :
    (Query.mk (z+1) c.val v.val u.val t.val lab nodes).sums m (incidents (cableAt l before) c.val l.cableCount) =
      (incidentSum (fromTables l before ep) c s x (.inl (u,t)),
       incidentSum (fromTables l before ep) c (insert c s) (Function.update x c v) (.inl (u,t))) := by
  apply Prod.ext
  · exact cable_side l before ep m c s x v u t lab nodes prior read false
  · exact cable_side l before ep m c s x v u t lab nodes prior read true

/-- The summed delivery rows in one bin use exactly the per-cell data word written during indexing. -/
theorem data_subtotal (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) (c : Fin l.cells)
    (s : Finset (Fin l.cells)) (x : Fin l.cells → Fin (z+1)) (u : Fin (z+1)) :
    incidentSum (fromTables l m ep) c s x (.inr u) =
      sumWidth (fun i => if (deliveryAt l m i).1 = c.val then (deliveryAt l m i).2 else 0) l.deliveryCount *
        (z+1)*factor s x c u := by
  rw [incidentSum,Finset.sum_filter,Fintype.sum_sum_type]
  conv_lhs => lhs; equals 0 =>
    apply sum_eq_zero
    intro i _
    split_ifs <;> rfl
  rw [zero_add,sumWidth_eq_fin,Finset.sum_mul,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  let a : Fin l.cells := ⟨(deliveryAt l m i).1,ep.deliveries i i.isLt⟩
  change (if a = c then (deliveryAt l m i).2*(z+1)*factor s x a u else 0) = _
  by_cases h : a = c
  · have e := congrArg Fin.val h
    change (deliveryAt l m i).1 = c.val at e
    rw [h,ite_eq_left rfl,ite_eq_left e]
  · have e : (deliveryAt l m i).1 ≠ c.val := fun eq => h (Fin.ext eq)
    rw [ite_eq_right h,ite_eq_right e]; simp

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.LabelIndexTrialRoom
section
/-! # Space and width bounds for all linked scans of the sparse directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA.LabelTrial

/-- Scoring and committing consume exactly the arrays constructed by initialization. -/
def Layout.trialFrame (l : Layout) (labels : ℕ) : Frame :=
  ⟨l.labels,l.cells,labels,l.heads,l.nodes,l.data,l.cableMean,l.dataMean⟩

/-- The frame decoders for the constructor and consumer agree definitionally. -/
theorem trialFrame_decode (b : ℕ) (m : ℕ → ℕ) :
    (layout b m).trialFrame (m (b+48)) = Frame.decode b m := rfl

/-- Every opposite endpoint in the scan is a cell and the sum of the widths at
a cell is bounded by the sum of the original cable widths. -/
theorem incidents_bounded (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) (c : ℕ)
    {j : ℕ} (hj : j ≤ l.cableCount) :
    let es := incidents (cableAt l m) c j
    (∀ e ∈ es, e.other < l.cells) ∧ (es.map Incident.width).sum ≤ sumWidth (Cable.width ∘ cableAt l m) j := by
  induction j with
  | zero => simp [incidents,sumWidth]
  | succ j ih =>
    have old := ih (Nat.le_of_succ_le hj)
    have ⟨hs,hd⟩ := ep.cables j hj
    dsimp only at old ⊢
    by_cases eq : (cableAt l m j).src = (cableAt l m j).dst
    · simp only [incidents,Cable.prepend,ite_eq_left eq,sumWidth,Function.comp_apply]
      exact ⟨old.1,old.2.trans (Nat.le_add_right ..)⟩
    · by_cases src : c = (cableAt l m j).src <;> by_cases dst : c = (cableAt l m j).dst
      · exact (eq (src.symm.trans dst)).elim
      · simp only [incidents,Cable.prepend,ite_eq_right eq,ite_eq_left src,ite_eq_right dst,
          List.forall_mem_cons,List.map_cons,List.sum_cons,sumWidth,Function.comp_apply]
        exact ⟨⟨hd,old.1⟩,by omega⟩
      · simp only [incidents,Cable.prepend,ite_eq_right eq,ite_eq_right src,ite_eq_left dst,
          List.forall_mem_cons,List.map_cons,List.sum_cons,sumWidth,Function.comp_apply]
        exact ⟨⟨hs,old.1⟩,by omega⟩
      · simp only [incidents,Cable.prepend,ite_eq_right eq,ite_eq_right src,ite_eq_right dst,sumWidth]
        exact ⟨old.1,old.2.trans (Nat.le_add_right ..)⟩

private theorem weight_bounds (q : Query) (m : ℕ → ℕ) (e : Incident) (hz : 0 < q.Z) :
    (q.weights m e).1 ≤ e.width*q.Z^2 ∧ (q.weights m e).2 ≤ e.width*q.Z^2 := by
  let f := if e.dir = 0 then q.dst else q.src
  let old := edgeBefore q.Z q.cell e.other (m (q.labels+e.other)) f e.width
  have lo : old ≤ e.width*q.Z := by
    dsimp [old,edgeBefore]
    split
    · split <;> first | exact Nat.zero_le _ | exact le_rfl
    · exact Nat.le_mul_of_pos_right _ hz
  have bigger := Nat.le_mul_of_pos_right (e.width*q.Z) hz
  rw [pow_two, ← Nat.mul_assoc]
  refine ⟨lo.trans bigger,?_⟩
  change edgeAfter q.Z q.cand _ old ≤ _
  unfold edgeAfter
  split_ifs <;> first | exact Nat.mul_le_mul_right _ lo | exact Nat.zero_le _

/-- Every prefix and full incidence sum fits once the width sum scaled by `Z²` fits. -/
theorem sums_le (q : Query) (m : ℕ → ℕ) (es : List Incident) (hz : 0 < q.Z) :
    (q.sums m es).1 ≤ (es.map Incident.width).sum*q.Z^2 ∧
    (q.sums m es).2 ≤ (es.map Incident.width).sum*q.Z^2 := by
  induction es with
  | nil => simp [Query.sums]
  | cons e es ih =>
    simp only [Query.sums,List.map_cons,List.sum_cons,Nat.add_mul] at ih ⊢
    have both := weight_bounds q m e hz
    exact ⟨Nat.add_le_add both.1 ih.1,Nat.add_le_add both.2 ih.2⟩

/-- All native probes and row products along a linked list fit the allocated word. -/
theorem Linked.queryRoom {m : ℕ → ℕ} (q : Query) {bound ptr : ℕ} {es : List Incident}
    (h : Linked m q.nodes bound ptr es) (w cells : ℕ) (nodes : q.nodes+4*bound ≤ 2^w)
    (labels : q.labels+cells ≤ 2^w) (other : ∀ e ∈ es, e.other < cells)
    (width : (es.map Incident.width).sum*q.Z^2 < 2^w) : q.room w m ptr es := by
  induction es generalizing ptr with
  | nil => trivial
  | cons e es ih =>
    have own := other e (by simp)
    have cap := h.2.1
    have live := h.1
    simp only [List.map_cons,List.sum_cons,Nat.add_mul] at width
    refine ⟨?_,by omega,by omega,ih h.2.2.2.2.2 (fun b hb => other b (by simp [hb])) (by omega)⟩
    unfold nodeAddr; omega

/-- Across arbitrary trials and commits the label and mean words can change.
Agreement on the heads, linked nodes and per-cell delivery widths is sufficient
for all remaining address and overflow guards. -/
theorem frame_room {l : Layout} {m : ℕ → ℕ} {a : Acc}
    (view : View l m a l.cells l.cableCount l.deliveryCount (l.labels*l.labels) l.labels)
    (al : Allocated l) (ep : Endpoints l m) (t : ℕ → ℕ) (labelBase w c v i : ℕ)
    (hz : 0 < l.labels) (hc : c < l.cells) (hi : i < l.labels^2+l.labels)
    (heads : t (l.heads+c) = a.mem (l.heads+c))
    (nodes : ∀ x, l.nodes ≤ x → x < l.nodes+8*l.cableCount → t x = a.mem x)
    (data : t (l.data+c) = a.mem (l.data+c)) (addr : l.dataMean+l.labels ≤ 2^w)
    (labs : labelBase+l.cells ≤ 2^w)
    (cw : sumWidth (Cable.width ∘ cableAt l m) l.cableCount*l.labels^2 < 2^w)
    (dw : sumWidth (Prod.snd ∘ deliveryAt l m) l.deliveryCount*l.labels^2 < 2^w) :
    (l.trialFrame labelBase).room w c v i t (incidents (cableAt l m) c l.cableCount) := by
  let es := incidents (cableAt l m) c l.cableCount
  have hh := al.heads
  have hn := al.nodes
  have hd := al.data
  have hb := al.cableMean
  have link : Linked t l.nodes (2*l.cableCount) (t (l.heads+c)) es := by
    rw [heads]; exact (view.lists c hc).copy le_rfl (fun x hx hy => nodes x hx (by omega))
  obtain ⟨other,widths⟩ := incidents_bounded l m ep c le_rfl
  have mass := (Nat.mul_le_mul_right (l.labels^2) widths).trans_lt cw
  have de := view.data c hc
  have demand := sumWidth_le (f := fun j => if (deliveryAt l m j).1 = c then (deliveryAt l m j).2 else 0)
    (g := Prod.snd ∘ deliveryAt l m) (i := l.deliveryCount) le_rfl
    (fun _ _ => by simp only [Function.comp_apply]; split <;> omega)
  let p := l.trialFrame labelBase
  let q := p.query c v i
  change p.room w c v i t es
  have square : l.labels*l.labels = l.labels^2 := (pow_two _).symm
  refine ⟨hz,?_,?_⟩
  · change (if i < l.labels^2 then l.cableMean+i else l.dataMean+(i-l.labels^2)) < 2^w
    split <;> omega
  · change if i < l.labels^2 then l.heads+c < 2^w ∧ Chain t l.nodes (t (l.heads+c)) es ∧
      q.room w t (t (l.heads+c)) es ∧ (q.sums t es).1 < 2^w ∧ (q.sums t es).2 < 2^w
      else l.data+c < 2^w ∧ t (l.data+c)*l.labels^2 < 2^w
    split
    · have sum := sums_le q t es hz
      exact ⟨by omega,link.chain,link.queryRoom q w l.cells (show l.nodes+4*(2*l.cableCount) ≤ 2^w by omega)
        labs other mass,sum.1.trans_lt mass,sum.2.trans_lt mass⟩
    · rw [data,de]
      exact ⟨by omega,(Nat.mul_le_mul_right _ demand).trans_lt dw⟩

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamNativeLayout
section
/-! # Memory intervals of the sparse group assignment pass -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamNative

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Public counts and the three array base addresses. There are `r+1` teams. -/
structure Layout where
  /-- Team count minus one. -/
  r : ℕ
  /-- Number of symbol groups in the selected coordinate. -/
  groups : ℕ
  /-- Input joint weight of each group. -/
  weights : ℕ
  /-- Writable total for each team. -/
  totals : ℕ
  /-- Writable selected team for each group. -/
  owners : ℕ

/-- Register values kept throughout the two counted loops. -/
structure Layout.Ready (l : Layout) (z : NatState) : Prop where
  zeroReg : z.reg 0 = 0
  oneReg : z.reg 1 = 1
  teamCount : z.reg 3 = l.r+1
  groupCount : z.reg 4 = l.groups
  weightBase : z.reg 5 = l.weights
  totalBase : z.reg 6 = l.totals
  ownerBase : z.reg 7 = l.owners

/-- Equalities on the fixed low registers preserve the public layout. -/
theorem Layout.Ready.congr {l : Layout} {a b : NatState} (h : l.Ready a)
    (he : ∀ j : Reg, j.val < 8 → b.reg j = a.reg j) : l.Ready b :=
  ⟨(he 0 (by decide)).trans h.zeroReg,(he 1 (by decide)).trans h.oneReg,
    (he 3 (by decide)).trans h.teamCount,(he 4 (by decide)).trans h.groupCount,
    (he 5 (by decide)).trans h.weightBase,(he 6 (by decide)).trans h.totalBase,
    (he 7 (by decide)).trans h.ownerBase⟩

/-- Actual word bounds and separation of the input and output intervals. -/
structure Layout.Allocated (l : Layout) (w : ℕ) : Prop where
  weightsFit : ∀ i < l.groups, l.weights+i < 2^w
  totalsFit : ∀ j : Fin (l.r+1), l.totals+j.val < 2^w
  ownersFit : ∀ i < l.groups, l.owners+i < 2^w
  weightsTotals : ∀ i < l.groups, ∀ j : Fin (l.r+1), l.weights+i ≠ l.totals+j.val
  weightsOwners : ∀ i < l.groups, ∀ k < l.groups, l.weights+i ≠ l.owners+k
  ownersTotals : ∀ i < l.groups, ∀ j : Fin (l.r+1), l.owners+i ≠ l.totals+j.val

/-- Memory outside the two writable intervals retains every original word. -/
def Layout.Preserves (l : Layout) (orig mem : ℕ → ℕ) : Prop :=
  ∀ a, (∀ j : Fin (l.r+1), a ≠ l.totals+j.val) → (∀ i < l.groups, a ≠ l.owners+i) →
    mem a = orig a

/-- Prefix semantics of the native group pass. -/
structure Tables (l : Layout) (ws orig : ℕ → ℕ) (k : ℕ) (mem : ℕ → ℕ) : Prop where
  totals : ∀ j : Fin (l.r+1), mem (l.totals+j.val) = loads l.r ws k j
  owners : ∀ i < k, mem (l.owners+i) = (owner l.r ws i).val
  other : l.Preserves orig mem

/-- Two writes of the native commit step, to the owner cell and then the total. -/
def commitWords (l : Layout) (ws : ℕ → ℕ) (k : ℕ) (mem : ℕ → ℕ) : ℕ → ℕ :=
  let j := owner l.r ws k
  Function.update (Function.update mem (l.owners+k) j.val)
    (l.totals+j.val) (loads l.r ws k j + ws k)

/-- The native two-store commit realizes the next prefix of the greedy assignment. -/
theorem Tables.commit {l : Layout} {ws orig mem : ℕ → ℕ} {w k : ℕ}
    (t : Tables l ws orig k mem) (al : l.Allocated w) (hk : k < l.groups) :
    Tables l ws orig (k+1) (commitWords l ws k mem) := by
  let j := owner l.r ws k
  constructor
  · intro i
    by_cases h : i = j
    · subst i
      simp [commitWords, loads, owner, j]
    · have ht : l.totals+i.val ≠ l.totals+j.val := by
        intro he
        exact h (Fin.ext (Nat.add_left_cancel he))
      have hw := (al.ownersTotals k hk i).symm
      change Function.update (Function.update mem (l.owners+k) j.val)
        (l.totals+j.val) (loads l.r ws k j + ws k) (l.totals+i.val) =
        Function.update (loads l.r ws k) j (loads l.r ws k j + ws k) i
      rw [Function.update_of_ne ht, Function.update_of_ne hw, Function.update_of_ne h]
      exact t.totals i
  · intro i hi
    have ht := al.ownersTotals i (by omega) j
    rw [commitWords,Function.update_of_ne ht]
    by_cases he : i = k
    · subst i
      simp
    · rw [Function.update_of_ne (show l.owners+i ≠ l.owners+k by omega)]
      exact t.owners i (by omega)
  · intro a ht ho
    rw [commitWords,Function.update_of_ne (ht j),Function.update_of_ne (ho k hk)]
    exact t.other a ht ho

end Cube.TeamNative

end BorderVNP
end Computability
end OAI
end
end
end

-- CLEAN MODULE OAI.Fused.B0236x1
section


-- SOURCE OAI.Computability.BorderVNP.RoutingISACompactWriteModel
section
/-! # Fixed native instructions for packing a private descriptor

The caller supplies the machine width, source base, payload length and destination base
in registers two through five. Each pair of payload instructions emits a one marker
followed by the actual Boolean word read from the source. Register nine accumulates
the current word, with register ten holding its next binary place value. The final store
writes the partially filled word containing the mandatory zero terminator.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactWrite

/-- Zero the cursor and accumulator and initialize the binary place and word address. -/
def setup : Code := .block [.constant 0 0, .constant 1 1, .copy 6 0, .copy 7 5,
  .copy 8 0, .copy 9 0, .copy 10 1]

/-- Write a completed word, advance the output address and reset the binary place. -/
def flush : Code := .block [.store 7 9, .binary .add 7 7 1, .copy 8 0, .copy 9 0, .copy 10 1]

/-- Append a bit to the current little-endian word. Only the last bit triggers a store. -/
def emit (bit : Reg) : Code := .block [.ifEq bit 0 .nop (.binary .add 9 9 10),
  .binary .add 8 8 1, .ifEq 8 2 flush (.binary .add 10 10 10)]

/-- Read and check a Boolean payload word, emit the marker and digit, and advance the input cursor. -/
def step : Code := .block [.binary .add 12 3 6, .load 11 12,
  .ifEq 11 0 .nop (requireEq 11 1), emit 1, emit 11, .binary .add 6 6 1]

/-- The packed descriptor writer, including the single store for the terminator and padding. -/
def writer : Code := .seq setup (.seq (.whileLt 6 4 step) (.store 7 9))

/-- Original memory outside the completed prefix, target word values inside it. -/
def image (words original : ℕ → ℕ) (dst k a : ℕ) : ℕ :=
  if dst ≤ a ∧ a-dst < k then words (a-dst) else original a

/-- The numerical accumulator and actual memory image after emitting exactly `j` bits. -/
structure At (w dst : ℕ) (words original : ℕ → ℕ) (j : ℕ) (z : NatState) : Prop where
  /-- Current output address. -/
  address : z.reg 7 = dst+j/w
  /-- Bits filled in the current word. -/
  used : z.reg 8 = j%w
  /-- Low-order bits already written into the accumulator. -/
  value : z.reg 9 = words (j/w) % 2^(j%w)
  /-- Place value of the next bit in the current word. -/
  place : z.reg 10 = 2^(j%w)
  /-- Exact completed-word prefix and unchanged remainder of memory. -/
  memory : z.mem = image words original dst (j/w)

/-- Register values retained across all iterations of the payload scan. -/
structure Ready (w src n dst i : ℕ) (z : NatState) : Prop where
  /-- Zero. -/
  zero : z.reg 0 = 0
  /-- One. -/
  one : z.reg 1 = 1
  /-- Machine word width. -/
  width : z.reg 2 = w
  /-- Input base. -/
  source : z.reg 3 = src
  /-- Input word count. -/
  length : z.reg 4 = n
  /-- Output base. -/
  destination : z.reg 5 = dst
  /-- Current input index. -/
  index : z.reg 6 = i

end RoutingISA.CompactWrite

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACompactWriteStep
section
/-! # Safe native emission of a single packed bit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactWrite

open VPVNP.BurstRAM

/-- Storing the next completed word extends the exact output prefix by one. -/
theorem image_succ (words original : ℕ → ℕ) (dst k : ℕ) :
    Function.update (image words original dst k) (dst+k) (words k) = image words original dst (k+1) := by
  funext a
  by_cases h : a = dst+k
  · subst a
    simp [image]
  · rw [Function.update_of_ne h]
    unfold image
    split_ifs <;> first | rfl | omega

private theorem low_succ (x p : ℕ) : x % 2^(p+1) =
    if x.testBit p then x % 2^p + 2^p else x % 2^p := by
  rw [pow_succ, Nat.mod_mul, Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : x / 2^p % 2 = 1
  · simp [h]
  · have h0 : x / 2^p % 2 = 0 := by omega
    simp [h0]

private def put (d : Reg) : Code := .ifEq d 0 .nop (.binary .add 9 9 10)
def next : Code := .seq (.binary .add 8 8 1) (.ifEq 8 2 flush (.binary .add 10 10 10))

/-- Append a bit read from the declared register. The register bank and memory agree with
the next bit position of the true target word; a full word is stored and the place resets. -/
theorem emit_run {w src n dst i j : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s : Bank w} {m : Memory w} (d : Reg) (words original : ℕ → ℕ)
    (hw : 0 < w) (wordFit : words (j/w) < 2^w) (room : dst + (j+1)/w < 2^w)
    (h : Ready w src n dst i (.ofWords s m)) (before : At w dst words original j (.ofWords s m))
    (digit : (s d).val = ((words (j/w)).testBit (j%w)).toNat) :
    BoundedRun pub macros (emit d) s m (emit d).slots (fun z =>
      Ready w src n dst i z ∧ At w dst words original (j+1) z ∧ z.reg 11 = (s 11).val) := by
  let z := NatState.ofWords s m
  let env := readings pub
  let p := j%w
  let q := j/w
  let x := words q
  let u : NatState := ⟨Function.update z.reg 9 (x % 2^(p+1)), z.mem⟩
  have hbit : z.reg d = (x.testBit p).toNat := digit
  have hwidth : w < 2^w := h.width.symm.trans_lt (s 2).isLt
  have hp : p < w := Nat.mod_lt j hw
  have hlo : x % 2^p + 2^p < 2^w := by
    have hm := Nat.mod_lt x (Nat.two_pow_pos p)
    have he := Nat.pow_le_pow_right (by decide : 0 < 2) (show p+1 ≤ w by omega)
    rw [pow_succ] at he
    omega
  have v : z.reg 9 = x % 2^p := before.value
  have pl : z.reg 10 = 2^p := before.place
  have hz : z.reg 0 = 0 := h.zero
  have prep : (put d).fixedSafe w env z ∧ (put d).fixedEval env z = u := by
    cases hb : x.testBit p with
    | false =>
      have low : x % 2^(p+1) = x % 2^p := by rw [low_succ, hb]; rfl
      simp [put, Code.fixedSafe, Code.fixedEval, Code.safeReadOnly, Code.evalNat,
        hbit, hb, hz, u, low, ← v, Function.update_eq_self]
    | true =>
      have low : x % 2^(p+1) = x % 2^p + 2^p := by rw [low_succ, hb]; rfl
      simp [put, Code.fixedSafe, Code.fixedEval, Code.safeReadOnly, Code.evalNat,
        hbit, hb, hz, u, low, v, pl, addressOp, addressOpFits, hlo]
  have ur (k : Reg) (hk : k ≠ 9) : u.reg k = z.reg k := Function.update_of_ne hk ..
  have up : u.reg 8 = p := (ur 8 (by decide)).trans before.used
  have uq : u.reg 7 = dst+q := (ur 7 (by decide)).trans before.address
  have u1 : u.reg 1 = 1 := (ur 1 (by decide)).trans h.one
  have u0 : u.reg 0 = 0 := (ur 0 (by decide)).trans h.zero
  have uw : u.reg 2 = w := (ur 2 (by decide)).trans h.width
  have upow : u.reg 10 = 2^p := (ur 10 (by decide)).trans pl
  have uv : u.reg 9 = x % 2^(p+1) := by simp [u]
  have um : u.mem = image words original dst q := before.memory
  have hinc : p+1 < 2^w := by omega
  let y := next.fixedEval env u
  have finish : next.fixedSafe w env u ∧ At w dst words original (j+1) y := by
    by_cases last : p+1 = w
    · have mr : (j+1)%w = 0 := by rw [← Nat.mod_add_mod j w 1, show j%w+1 = w from last, Nat.mod_self]
      have qr : (j+1)/w = q+1 := Nat.succ_div_of_mod_eq_zero mr
      have full : words q % 2^w = words q := Nat.mod_eq_of_lt wordFit
      have addrFit : dst+q+1 < 2^w := by rw [qr] at room; omega
      constructor
      · simp (config := {decide := true}) [next, flush, Code.block, Code.fixedSafe, Code.fixedEval,
          Code.safeReadOnly, Code.evalNat, addressOp, addressOpFits, up, u1, uw, uq, last, addrFit, hwidth]
      · constructor <;> simp (config := {decide := true}) [y, next, flush, Code.block, Code.fixedEval,
          Code.evalNat, addressOp, up, u1, u0, uw, uq, uv, um, mr, qr, last, full, Nat.add_assoc, x, image_succ, Nat.mod_one]
    · have hp' : p+1 < w := by omega
      have mr : (j+1)%w = p+1 := by
        rw [← Nat.mod_add_mod j w 1, Nat.mod_eq_of_lt hp']
      have qr : (j+1)/w = q := Nat.succ_div_of_mod_ne_zero (by rw [mr]; omega)
      have grow : 2^p+2^p < 2^w := by
        have hh := Nat.pow_lt_pow_right (by decide : 1 < 2) hp'
        rw [pow_succ] at hh
        omega
      constructor
      · simp (config := {decide := true}) [next, Code.fixedSafe, Code.fixedEval,
          Code.safeReadOnly, Code.evalNat, addressOp, addressOpFits, up, u1, uw, upow, last, hinc, grow]
      · constructor <;> simp (config := {decide := true}) [y, next, Code.fixedEval, Code.evalNat,
          addressOp, up, u1, uw, uq, uv, um, mr, qr, upow, last, pow_succ, Nat.mul_two, x]
  have safe : (emit d).fixedSafe w env z := by
    change (put d).fixedSafe w env z ∧ next.fixedSafe w env ((put d).fixedEval env z)
    exact ⟨prep.1,prep.2 ▸ finish.1⟩
  apply (Code.runFixed (emit d) pub macros s m safe).mono le_rfl
  rintro _ rfl
  have protect (k : Reg) (hk : k.val < 7) :
      ((emit d).fixedEval env z).reg k = z.reg k :=
    (emit d).fixedEval_protected env z (lo := 7) (by rfl) k hk
  refine ⟨⟨(protect 0 (by decide)).trans h.zero, (protect 1 (by decide)).trans h.one,
    (protect 2 (by decide)).trans h.width, (protect 3 (by decide)).trans h.source,
    (protect 4 (by decide)).trans h.length, (protect 5 (by decide)).trans h.destination,
    (protect 6 (by decide)).trans h.index⟩,?_,?_⟩
  · change At w dst words original (j+1) (next.fixedEval env ((put d).fixedEval env z))
    rw [prep.2]
    exact finish.2
  · change (next.fixedEval env ((put d).fixedEval env z)).reg 11 = (s 11).val
    rw [prep.2]
    have keep : u.reg 11 = (s 11).val := ur 11 (by decide)
    by_cases last : p+1=w <;>
      simp (config := {decide := true}) [next, flush, Code.block, Code.fixedEval, Code.evalNat,
        addressOp, up, u1, uw, last, keep]

end RoutingISA.CompactWrite

end BorderVNP
end Computability
end OAI
end
end

-- CLEAN MODULE OAI.Compact.P045
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.RoutingISACompactWriteLoop
section


/-!
# Reading a payload word and writing its two framed bits

The native iteration checks that the word read from shared memory is a Boolean
digit, emits a tag and that digit, and advances its source index. Disjoint
source and output intervals keep earlier stores from changing the next read.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactWrite

open VPVNP.BurstRAM

/-- Natural values of the target packed words, extended by zero. -/
def targetWords (w : ℕ) (xs : List Bool) (k : ℕ) : ℕ := (((CompactFrame.pack w xs)[k]?).getD 0).val

/-- One Boolean-valued source word for each payload digit, in input order. -/
def Source {w : ℕ} (original : Memory w) (src : ℕ) (xs : List Bool) : Prop :=
  ∀ i (hi : i < xs.length), (original (src+i)).val = xs[i].toNat

/-- The half-open source and destination intervals are separated in either order. -/
def Disjoint (src n dst count : ℕ) : Prop := src+n ≤ dst ∨ dst+count ≤ src

private def readDigit : List Code :=
  [.binary .add 12 3 6, .load 11 12, .ifEq 11 0 .nop (requireEq 11 1)]

private def writeDigit : List Code := [emit 1, emit 11, .binary .add 6 6 1]

private theorem read_run {w src dst i : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s : Bank w} {m : Memory w} (xs : List Bool) (original : Memory w) (hw : 0 < w)
    (hi : i < xs.length) (source : Source original src xs)
    (separate : Disjoint src xs.length dst (CompactFrame.pack w xs).length)
    (srcFit : src+xs.length ≤ 2^w) (h : Ready w src xs.length dst i (.ofWords s m))
    (a : At w dst (targetWords w xs) (readings original) (2*i) (.ofWords s m)) :
    BoundedRun pub macros (.block readDigit) s m (Code.block readDigit).slots (fun z =>
      Ready w src xs.length dst i z ∧ At w dst (targetWords w xs) (readings original) (2*i) z ∧
        z.reg 11 = xs[i].toNat) := by
  let z := NatState.ofWords s m
  let env := readings pub
  have fit : src+i < 2^w := by omega
  have outside : ¬ (dst ≤ src+i ∧ src+i-dst < (2*i)/w) := by
    have bound := CompactFrame.word_in_range hw xs (2*i) (by omega)
    rcases separate with left | right <;> omega
  have bit : z.mem (src+i) = xs[i].toNat := by
    change (NatState.ofWords s m).mem (src+i) = _
    rw [a.memory, image, ite_eq_right outside]
    exact source i hi
  have hz : z.reg 0 = 0 := h.zero
  have ho : z.reg 1 = 1 := h.one
  have hs : z.reg 3 = src := h.source
  have hi' : z.reg 6 = i := h.index
  let result : NatState := ⟨Function.update (Function.update z.reg 12 (src+i)) 11 xs[i].toNat, z.mem⟩
  have spec : (Code.block readDigit).fixedSafe w env z ∧ (Code.block readDigit).fixedEval env z = result := by
    cases hb : xs[i] <;> simp (config := {decide := true}) [readDigit, Code.block, requireEq,
      Code.fixedSafe, Code.fixedEval, Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp,
      hz, ho, hs, hi', fit, bit, hb, result]
  apply (Code.runFixed (.block readDigit) pub macros s m spec.1).mono le_rfl
  rintro _ rfl
  change Ready w src xs.length dst i ((Code.block readDigit).fixedEval env z) ∧ _
  rw [spec.2]
  constructor
  · constructor <;> simp (config := {decide := true}) [result, h.zero, h.one, h.width, h.source,
      h.length, h.destination, h.index, z]
  · constructor
    · constructor <;> simp (config := {decide := true}) [result, z, a.address, a.used, a.value, a.place, a.memory]
    · simp [result]

private theorem increment_run {w src n dst i j : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s : Bank w} {m : Memory w} (words original : ℕ → ℕ) (more : i < n)
    (h : Ready w src n dst i (.ofWords s m)) (a : At w dst words original j (.ofWords s m)) :
    BoundedRun pub macros (.binary .add 6 6 1) s m (Code.binary .add 6 6 1).slots
      (fun z => Ready w src n dst (i+1) z ∧ At w dst words original j z) := by
  have fit := h.length.symm.trans_lt (s 4).isLt
  have safe : (Code.binary .add 6 6 1).fixedSafe w (readings pub) (.ofWords s m) := by
    change (NatState.ofWords s m).reg 6 + (NatState.ofWords s m).reg 1 < 2^w
    rw [h.index, h.one]
    omega
  apply (Code.runFixed _ pub macros s m safe).mono le_rfl
  rintro _ rfl
  constructor
  · constructor <;> simp (config := {decide := true}) [Code.fixedEval, Code.evalNat, addressOp,
      h.zero, h.one, h.width, h.source, h.length, h.destination, h.index]
  · constructor <;> simp (config := {decide := true}) [Code.fixedEval, Code.evalNat,
      a.address, a.used, a.value, a.place, a.memory]

/-- One physical loop iteration reads a genuine source digit and emits its
presence tag followed by its value. The exact packed-word prefix and register
invariants advance by two bits and one input word. -/
theorem step_run {w src dst i : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s : Bank w} {m : Memory w} (xs : List Bool) (original : Memory w)
    (hw : 0 < w) (hi : i < xs.length) (source : Source original src xs)
    (separate : Disjoint src xs.length dst (CompactFrame.pack w xs).length)
    (srcFit : src+xs.length ≤ 2^w) (dstFit : dst+(CompactFrame.pack w xs).length ≤ 2^w)
    (h : Ready w src xs.length dst i (.ofWords s m))
    (a : At w dst (targetWords w xs) (readings original) (2*i) (.ofWords s m)) :
    BoundedRun pub macros step s m step.slots (fun z =>
      Ready w src xs.length dst (i+1) z ∧ At w dst (targetWords w xs) (readings original) (2*(i+1)) z) := by
  let words := targetWords w xs
  have fits (k : ℕ) : words k < 2^w := (((CompactFrame.pack w xs)[k]?).getD 0).isLt
  have room (j : ℕ) (hj : j ≤ 2*xs.length) : dst+j/w < 2^w := by
    have bound := CompactFrame.word_in_range hw xs j hj
    omega
  have bits (j : ℕ) : (words (j/w)).testBit (j%w) = CompactFrame.letter xs j :=
    CompactFrame.atWord_bit hw xs j
  let read := read_run (pub := pub) (macros := macros) xs original hw hi source separate srcFit h a
  have next (u : Bank w) (mu : Memory w) (hu : Ready w src xs.length dst i (.ofWords u mu))
      (au : At w dst words (readings original) (2*i) (.ofWords u mu)) (data : (u 11).val = xs[i].toNat) :
      BoundedRun pub macros (.block writeDigit) u mu (Code.block writeDigit).slots (fun z =>
        Ready w src xs.length dst (i+1) z ∧ At w dst words (readings original) (2*(i+1)) z) := by
    have tag : (u 1).val = ((words ((2*i)/w)).testBit ((2*i)%w)).toNat := by
      rw [bits, CompactFrame.letter_tag xs hi]
      exact hu.one
    apply (emit_run (pub := pub) (macros := macros) 1 words _ hw (fits _) (room _ (by omega)) hu au tag).seq
    rintro v mv ⟨hv, av, saved⟩
    have digit : (v 11).val = ((words ((2*i+1)/w)).testBit ((2*i+1)%w)).toNat := by
      rw [bits, CompactFrame.letter_data xs hi]
      exact saved.trans data
    apply (emit_run (pub := pub) (macros := macros) 11 words _ hw (fits _) (room _ (by omega)) hv av digit).seq
    rintro b mb ⟨hb, ab, _⟩
    rw [show 2*(i+1) = 2*i+1+1 by omega]
    exact increment_run words _ hi hb ab
  obtain ⟨es, t, mt, run, bound, post⟩ := read.seq (fun u mu hr => next u mu hr.1 hr.2.1 hr.2.2)
  exact ⟨es, t, mt, (Runs.block_append_iff (a := readDigit) (b := writeDigit) (by decide) (by decide)).2 run,
    bound, post⟩

end RoutingISA.CompactWrite

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0255x3
section


-- SOURCE OAI.Computability.BorderVNP.RoutingISACompactWrite
section
/-!
# Native compact descriptor writer

The counted loop packs the payload into consecutive little-endian words. One
final store supplies the zero terminator and padding, including the case where
the payload ends exactly on a word boundary.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactWrite

open VPVNP.BurstRAM Packing.Directory.ISA

variable {w src dst : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

private theorem setup_run (s : Bank w) (m : Memory w) (N : ℕ) (words : ℕ → ℕ)
    (hw : 0 < w) (width : readings s 2 = w) (source : readings s 3 = src)
    (length : readings s 4 = N) (destination : readings s 5 = dst) :
    BoundedRun pub macros setup s m setup.slots (fun z =>
      Ready w src N dst 0 z ∧ At w dst words (readings m) 0 z) := by
  have one : 1 < 2^w := Nat.one_lt_two_pow hw.ne'
  have safe : setup.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [setup, Code.block, Code.fixedSafe, Code.safeReadOnly, one]
  apply (setup.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  constructor <;> constructor <;>
    simp (config := {decide := true}) [setup, Code.block, Code.fixedEval, Code.evalNat,
      NatState.ofWords, width, source, length, destination]
  · omega
  · funext a
    simp [image]

private theorem image_eq_putWords (m : Memory w) (xs : List (Word w)) (dst : ℕ) :
    image (fun i => (xs[i]?.getD 0).val) (readings m) dst xs.length =
      readings (putWords m dst xs) := by
  funext a
  by_cases ha : dst ≤ a ∧ a-dst < xs.length
  · let i : Fin xs.length := ⟨a-dst, ha.2⟩
    have eq : dst + i.val = a := Nat.add_sub_of_le ha.1
    have hv := putWords_read m dst xs i
    rw [eq] at hv
    simp [image, readings, ha, hv, i]
  · simp [image, ha, readings, putWords_outside m dst a xs (by omega)]

private theorem finish_run (xs : List Bool) (original : Memory w) (hw : 0 < w)
    (s : Bank w) (m : Memory w)
    (h : At w dst (targetWords w xs) (readings original) (2*xs.length) (.ofWords s m)) :
    BoundedRun pub macros (.store 7 9) s m 1
      (fun z => z.mem = readings (putWords original dst (CompactFrame.pack w xs)) ∧
        z.reg 7 = dst + (2*xs.length)/w) := by
  let j := 2*xs.length
  have full : targetWords w xs (j/w) % 2^(j%w) = targetWords w xs (j/w) :=
    CompactFrame.last_partial hw xs
  have len : j/w+1 = (CompactFrame.pack w xs).length := by
    rw [CompactFrame.length_pack, ← CompactFrame.wordCount, CompactFrame.wordCount_terminator hw]
  apply ((Code.store 7 9).runFixed pub macros s m trivial).mono le_rfl
  rintro _ rfl
  refine ⟨?_,h.address⟩
  change Function.update (NatState.ofWords s m).mem ((NatState.ofWords s m).reg 7)
    ((NatState.ofWords s m).reg 9) = _
  rw [h.memory, h.address, h.value, full, image_succ, len]
  exact image_eq_putWords ..

/-- Starting from the four caller registers, the complete physical program writes
the exact packed descriptor and preserves every other address. -/
theorem writer_run_cursor (s : Bank w) (m : Memory w) (xs : List Bool) (hw : 0 < w)
    (width : readings s 2 = w) (base : readings s 3 = src) (length : readings s 4 = xs.length)
    (destination : readings s 5 = dst) (source : Source m src xs)
    (separate : Disjoint src xs.length dst (CompactFrame.pack w xs).length)
    (srcFit : src+xs.length ≤ 2^w) (dstFit : dst+(CompactFrame.pack w xs).length ≤ 2^w) :
    BoundedRun pub macros writer s m (setup.slots + (step.slots+1)*xs.length + 2)
      (fun z => z.mem = readings (putWords m dst (CompactFrame.pack w xs)) ∧
        z.reg 7 = dst + (2*xs.length)/w) := by
  let I (i : ℕ) (z : NatState) :=
    Ready w src xs.length dst i z ∧ At w dst (targetWords w xs) (readings m) (2*i) z
  have start : BoundedRun pub macros setup s m setup.slots (I 0) := by
    simpa only [I, Nat.mul_zero] using
      setup_run (pub := pub) (macros := macros) s m xs.length (targetWords w xs) hw width base length destination
  have each (i : ℕ) (hi : i < xs.length) (u : Bank w) (mu : Memory w) (h : I i (.ofWords u mu)) :=
    step_run (pub := pub) (macros := macros) xs m hw hi source separate srcFit dstFit h.1 h.2
  have loop (u : Bank w) (mu : Memory w) (h : I 0 (.ofWords u mu)) :=
    run_counted_loop pub macros 6 4 step xs.length step.slots I
      (fun _ _ h => ⟨h.1.index,h.1.length⟩) each 0 (Nat.zero_le _) u mu h
  have run := start.seq fun u mu h => (loop u mu h).seq fun t mt ht =>
    finish_run xs m hw t mt ht.2
  exact run.mono (by rw [Nat.sub_zero, Nat.mul_comm xs.length]; omega) (fun _ h => h)

/-- The packed-word memory after running the complete physical writer. -/
theorem writer_run (s : Bank w) (m : Memory w) (xs : List Bool) (hw : 0 < w)
    (width : readings s 2 = w) (base : readings s 3 = src) (length : readings s 4 = xs.length)
    (destination : readings s 5 = dst) (source : Source m src xs)
    (separate : Disjoint src xs.length dst (CompactFrame.pack w xs).length)
    (srcFit : src+xs.length ≤ 2^w) (dstFit : dst+(CompactFrame.pack w xs).length ≤ 2^w) :
    BoundedRun pub macros writer s m (setup.slots + (step.slots+1)*xs.length + 2)
      (fun z => z.mem = readings (putWords m dst (CompactFrame.pack w xs))) := by
  exact (writer_run_cursor s m xs hw width base length destination source separate srcFit dstFit).mono le_rfl
    (fun _ h => h.1)

/-- The actual returned word memory is the chronological store of the packed array. -/
theorem writer_runs (s : Bank w) (m : Memory w) (xs : List Bool) (hw : 0 < w)
    (width : readings s 2 = w) (base : readings s 3 = src) (length : readings s 4 = xs.length)
    (destination : readings s 5 = dst) (source : Source m src xs)
    (separate : Disjoint src xs.length dst (CompactFrame.pack w xs).length)
    (srcFit : src+xs.length ≤ 2^w) (dstFit : dst+(CompactFrame.pack w xs).length ≤ 2^w) :
    ∃ es t, Runs pub macros writer s m es t (putWords m dst (CompactFrame.pack w xs)) ∧
      traceCost es ≤ setup.slots + (step.slots+1)*xs.length + 2 := by
  obtain ⟨es,t,mt,run,cost,mem⟩ :=
    writer_run (pub := pub) (macros := macros) s m xs hw width base length destination source separate srcFit dstFit
  have exactMemory : mt = putWords m dst (CompactFrame.pack w xs) :=
    funext fun i => Fin.ext (congrFun mem i)
  exact ⟨es,t,exactMemory ▸ run,cost⟩

end RoutingISA.CompactWrite

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACompactWriteBurst
section
/-! # Fetching the packed descriptor written by the outer RAM

A directory entry names the first written word and the actual compact word count.
When its pointer and length fields are separate from the output interval, both
survive the stores and the native burst delivers exactly the new descriptor words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactWrite

open VPVNP.BurstRAM CellDispatch Packing.Directory.ISA

variable {w : ℕ}

/-- A contiguous native read of a word interval recovers the data written into that interval. -/
theorem previous_putWords (m : Memory w) (dst : ℕ) (xs : List (Word w)) :
    TeamRAM.previous (putWords m dst xs) (.burst dst xs.length) = xs := by
  change List.ofFn (fun j : Fin xs.length => putWords m dst xs (dst+j.val)) = xs
  simp_rw [putWords_read]
  exact List.ofFn_getElem ..

/-- The actual physical argument read of the specified directory row yields the canonical
packed payload. Only the pointer and word count need to be outside the write interval. -/
theorem row_burst_written (f : Frame) (m : Memory w) (i dst : ℕ) (xs : List Bool)
    (pointer : (m (f.address i+1)).val = dst)
    (count : (m (f.address i+2)).val = (CompactFrame.pack w xs).length)
    (apart : ∀ a ∈ [f.address i+1, f.address i+2], a < dst ∨ dst+(CompactFrame.pack w xs).length ≤ a) :
    let mt := putWords m dst (CompactFrame.pack w xs)
    TeamRAM.previous mt (f.burst mt i) = CompactFrame.pack w xs := by
  dsimp only
  rw [Frame.burst, putWords_outside _ _ _ _ (apart _ (by simp)),
    putWords_outside _ _ _ _ (apart _ (by simp)), pointer, count, previous_putWords]

/-- A live writer execution prepares the argument consumed by the actual indexed cell
call, keeping the public frame and the row's recorded owner intact. -/
theorem writer_row {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {src dst : ℕ}
    (s : Bank w) (m : Memory w) (xs : List Bool) (hw : 0 < w)
    (width : readings s 2 = w) (base : readings s 3 = src) (length : readings s 4 = xs.length)
    (destination : readings s 5 = dst) (source : Source m src xs)
    (separate : Disjoint src xs.length dst (CompactFrame.pack w xs).length)
    (srcFit : src+xs.length ≤ 2^w) (dstFit : dst+(CompactFrame.pack w xs).length ≤ 2^w)
    (i : ℕ) (pointer : (m ((Frame.ofMemory pub m).address i+1)).val = dst)
    (count : (m ((Frame.ofMemory pub m).address i+2)).val = (CompactFrame.pack w xs).length)
    (apart : ∀ a ∈ [(pub 0).val,(pub 0).val+14,(pub 0).val+15,(Frame.ofMemory pub m).address i,
      (Frame.ofMemory pub m).address i+1,(Frame.ofMemory pub m).address i+2],
      a < dst ∨ dst+(CompactFrame.pack w xs).length ≤ a) :
    ∃ es t mt, Runs pub macros writer s m es t mt ∧
      traceCost es ≤ setup.slots+(step.slots+1)*xs.length+2 ∧
      Frame.ofMemory pub mt = Frame.ofMemory pub m ∧
      mt ((Frame.ofMemory pub mt).address i) = m ((Frame.ofMemory pub m).address i) ∧
      TeamRAM.previous mt ((Frame.ofMemory pub mt).burst mt i) = CompactFrame.pack w xs := by
  let f := Frame.ofMemory pub m
  let mt := putWords m dst (CompactFrame.pack w xs)
  have stay (a : ℕ) (ha : a ∈ [(pub 0).val,(pub 0).val+14,(pub 0).val+15,
      f.address i,f.address i+1,f.address i+2]) : mt a = m a :=
    putWords_outside _ _ _ _ (apart a ha)
  have frame : Frame.ofMemory pub mt = f := by
    unfold f Frame.ofMemory
    rw [stay _ (by simp), stay _ (by simp), stay _ (by simp)]
  obtain ⟨es,t,run,cost⟩ := writer_runs (pub := pub) (macros := macros) s m xs hw width
    base length destination source separate srcFit dstFit
  refine ⟨es,t,mt,run,cost,frame,?_,?_⟩
  · rw [frame]
    exact stay _ (by simp)
  · rw [frame]
    apply row_burst_written f m i dst xs pointer count
    intro a ha
    exact apart a (by simpa only [List.mem_cons,List.mem_nil_iff,or_false] using
      (Or.inr (Or.inr (Or.inr (Or.inr ha)))))

end RoutingISA.CompactWrite

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketEncodeModel
section
/-! # Native encoding of the natural-word sparse directory

The source is a consecutive interval of machine words. Register 14 addresses the next
source word, 15 is its exclusive end, and 20 addresses the next output digit. The
generator reads a one record marker, zero-tagged little-endian digits, and a one
terminator per word. The optional enclosing word adds a zero tag to every emitted
packet bit. All loops and memory operations are physical team instructions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacketEncode

open RationalHitting.StackLanguage

/-- Sparse bitstream consumed by the generator's record scanner. -/
def packet (words : List ℕ) : List Bool := CellMacro.Generator.records (words.map Nat.bits)

/-- An enclosing self-delimiting field inserts a zero before every payload bit. -/
def tags (enclosed : Bool) (bs : List Bool) : List Bool :=
  if enclosed then pairWord bs else bs

@[simp] theorem tags_nil (enclosed : Bool) : tags enclosed [] = [] := by cases enclosed <;> rfl

@[simp] theorem tags_append (enclosed : Bool) (xs ys : List Bool) :
    tags enclosed (xs ++ ys) = tags enclosed xs ++ tags enclosed ys := by cases enclosed <;> simp [tags]

/-- The optional outer framing multiplies the number of scratch cells by at most two. -/
theorem tags_length (enclosed : Bool) (bs : List Bool) :
    (tags enclosed bs).length = (if enclosed then 2 else 1)*bs.length := by
  cases enclosed
  · simp [tags]
  · have h := codeWord_length bs
    rw [codeWord_pair, List.length_append] at h
    simp only [tags, ite_true]
    simpa using (by simp at h; omega : (pairWord bs).length = 2*bs.length)

/-- One complete sparse record consists of its iteration marker and framed scalar. -/
theorem packet_cons (a : ℕ) (rest : List ℕ) :
    packet (a::rest) = [true] ++ pairWord a.bits ++ [true] ++ packet rest := by
  simp [packet, CellMacro.Generator.records, codeWord_pair]

/-- Each scalar in a physical source occupies at most twice the machine width plus two bits. -/
theorem packet_length_le {w : ℕ} (xs : List ℕ) (h : ∀ a ∈ xs, a < 2^w) :
    (packet xs).length ≤ xs.length*(2*w+2) := by
  induction xs with
  | nil => simp [packet, CellMacro.Generator.records]
  | cons a xs ih =>
    have ha := Nat.size_le.mpr (h a List.mem_cons_self)
    rw [← Nat.size_eq_bits_len] at ha
    have ht := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    change (true :: (codeWord a.bits ++ packet xs)).length ≤ _
    simp only [List.length_cons, List.length_append, codeWord_length]
    rw [Nat.add_mul, one_mul]
    omega

/-- Chronological stores of Boolean-valued machine words in shared memory. -/
def putDigits (m : ℕ → ℕ) (dst : ℕ) : List Bool → ℕ → ℕ
  | [] => m
  | b :: bs => putDigits (Function.update m dst b.toNat) (dst+1) bs

/-- Consecutive runs of the writer concatenate their bitstreams. -/
theorem putDigits_append (m : ℕ → ℕ) (dst : ℕ) (xs ys : List Bool) :
    putDigits m dst (xs++ys) = putDigits (putDigits m dst xs) (dst+xs.length) ys := by
  induction xs generalizing m dst with
  | nil => simp [putDigits]
  | cons b xs ih => simp only [List.cons_append, putDigits, List.length_cons, ih]; congr 1; omega

/-- The encoder preserves every address outside its output interval. -/
theorem putDigits_outside (m : ℕ → ℕ) (dst j : ℕ) (bs : List Bool)
    (outside : j < dst ∨ dst+bs.length ≤ j) : putDigits m dst bs j = m j := by
  induction bs generalizing m dst with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons] at outside
    rw [putDigits, ih _ _ (by omega), Function.update_of_ne (by omega : j ≠ dst)]

/-- The output interval reads back the original Boolean digits in order. -/
theorem putDigits_read (m : ℕ → ℕ) (dst : ℕ) (bs : List Bool) (i : Fin bs.length) :
    putDigits m dst bs (dst+i) = bs[i].toNat := by
  induction bs generalizing m dst with
  | nil => exact i.elim0
  | cons b bs ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [Fin.val_zero, Nat.add_zero, putDigits]
      rw [putDigits_outside _ _ _ _ (Or.inl (by omega)), Function.update_self]
      rfl
    · simp only [Fin.val_succ, putDigits]
      simpa [Nat.add_assoc, Nat.add_comm 1] using ih (Function.update m dst b.toNat) (dst+1) k

/-- The source, temporary quotient and remainder, and destination cursors are the only
registers changed after the constants have been initialized. -/
def Fixed (start finish : Reg → ℕ) : Prop :=
  ∀ j, j ≠ 14 → j ≠ 16 → j ≠ 17 → j ≠ 20 → finish j = start j

/-- Values of the three arithmetic constants used in the loop. -/
def Constants (r : Reg → ℕ) : Prop := r 0 = 0 ∧ r 1 = 1 ∧ r 18 = 2

/-- Protected constants survive one or more writer steps. -/
theorem Fixed.constants {r t : Reg → ℕ} (h : Fixed r t) (c : Constants r) : Constants t :=
  ⟨(h 0 (by decide) (by decide) (by decide) (by decide)).trans c.1,
    (h 1 (by decide) (by decide) (by decide) (by decide)).trans c.2.1,
    (h 18 (by decide) (by decide) (by decide) (by decide)).trans c.2.2⟩

/-- Register preservation across successive native code fragments. -/
theorem Fixed.trans {r t u : Reg → ℕ} (h : Fixed r t) (g : Fixed t u) : Fixed r u :=
  fun j a b c d => (g j a b c d).trans (h j a b c d)

/-- Emit one bit into the unpacked scratch interval, optionally prefixing a zero tag. -/
def emit (enclosed : Bool) (r : Reg) : Code :=
  let write (v : Reg) : Code := .seq (.store 20 v) (.binary .add 20 20 1)
  if enclosed then .seq (write 0) (write r) else write r

/-- One native binary division and two writes of a tagged little-endian digit. -/
def digit (enclosed : Bool) : Code := .seq (.block [.binary .mod 17 16 18, .binary .div 16 16 18])
  (.seq (emit enclosed 0) (emit enclosed 17))

/-- Consume one source word and surround its tagged digits with the generator's two markers. -/
def record (enclosed : Bool) : Code :=
  .seq (.block [.load 16 14, .binary .add 14 14 1]) (.seq (emit enclosed 1)
    (.seq (.whileLt 0 16 (digit enclosed)) (emit enclosed 1)))

/-- Stream the entire source interval using a fixed finite instruction sequence. -/
def encoder (enclosed : Bool) : Code := .whileLt 14 15 (record enclosed)

end RoutingISA.CellPacketEncode

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketChunk
section
/-!
# Public address descriptors for sparse private-cell packets

A public descriptor carries a source address and a length field. For public natural
words this is a word count. For a private site the length field is the fixed width of
the binary length header in the delivered opaque slice. Only the physical payload tells
the team how many private bits to copy. Copy multiplicities stay inside the private
packet's strided records.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open CellPacketEncode

/-- One compact packet source and its mathematical interpretation. The public directory
contains `descriptor`, which omits the private body and its length. -/
inductive Chunk
  | words (base : ℕ) (xs : List ℕ)
  | box (base headerWidth : ℕ) (payload : List Bool)

/-- The sparse packet bits contributed by a single input range. -/
def Chunk.bits : Chunk → List Bool
  | .words _ xs => packet xs
  | .box _ _ bs => bs

/-- A fixed three-word public descriptor. Private payload size is read from the opaque
header at runtime. -/
def Chunk.descriptor : Chunk → List ℕ
  | .words a xs => [0,a,xs.length]
  | .box a h _ => [1,a,h]

/-- Actual source representation in shared memory, independently of any destination
or other packet fields. An opaque box begins with its little-endian length header. -/
def Chunk.Stored (mem : ℕ → ℕ) : Chunk → Prop
  | .words a xs => ∀ i : Fin xs.length, mem (a+i.val) = xs[i.val]
  | .box a h bs => bs.length < 2^h ∧
      (∀ i : Fin h, mem (a+i.val) = (bs.length.testBit i.val).toNat) ∧
      ∀ i : Fin bs.length, mem (a+h+i.val) = bs[i].toNat

/-- Exclusive end of all physically consumed input data for a chunk. -/
def Chunk.endSource : Chunk → ℕ
  | .words a xs => a+xs.length
  | .box a h bs => a+h+bs.length

/-- Charge in the sparse loop, depending on actual public word count and private bytes
but independent of every represented repetition count. -/
def Chunk.work (w : ℕ) : Chunk → ℕ
  | .words _ xs => 60*(xs.length+1)*(w+1)
  | .box _ h bs => 60*(h+bs.length+1)

/-- Words for the array scanned by the outer fixed program. -/
def descriptors (cs : List Chunk) : List ℕ := cs.flatMap Chunk.descriptor

/-- An array of descriptors has three words for each sparse chunk. -/
theorem descriptors_length (cs : List Chunk) : (descriptors cs).length = 3*cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => cases c <;> simp [descriptors, Chunk.descriptor] at ih ⊢ <;> omega

/-- A contiguous list of natural words at its actual shared-memory addresses. -/
def WordsAt (mem : ℕ → ℕ) (base : ℕ) (xs : List ℕ) : Prop :=
  ∀ i : Fin xs.length, mem (base+i.val) = xs[i.val]

/-- Reading the leading portion of a contiguous array of actual words. -/
theorem WordsAt.left {mem : ℕ → ℕ} {a : ℕ} {xs ys : List ℕ} (h : WordsAt mem a (xs++ys)) :
    WordsAt mem a xs := by
  intro i
  simpa only [List.getElem_append_left i.isLt] using h ⟨i.val,by simp; omega⟩

/-- The remaining words begin immediately after the leading portion. -/
theorem WordsAt.right {mem : ℕ → ℕ} {a : ℕ} {xs ys : List ℕ} (h : WordsAt mem a (xs++ys)) :
    WordsAt mem (a+xs.length) ys := by
  intro i
  simpa only [Nat.add_assoc, List.getElem_append_right (by omega : xs.length ≤ xs.length+i.val),
    Nat.add_sub_cancel_left] using h ⟨xs.length+i.val, by simp⟩

/-- Writing scratch bits after a reserved source range leaves the entire chunk readable. -/
theorem Chunk.Stored.putDigits {m : ℕ → ℕ} {c : Chunk} (h : c.Stored m)
    {a : ℕ} (apart : c.endSource ≤ a) (bs : List Bool) : c.Stored (putDigits m a bs) := by
  cases c with
  | words x xs =>
    intro i
    rw [putDigits_outside _ _ _ _ (Or.inl (by change x+xs.length ≤ a at apart; have := i.isLt; omega))]
    exact h i
  | box x hd ys =>
    change x+hd+ys.length ≤ a at apart
    refine ⟨h.1, fun i => ?_, fun i => ?_⟩
    · rw [putDigits_outside _ _ _ _ (Or.inl (by have := i.isLt; omega))]
      exact h.2.1 i
    · rw [putDigits_outside _ _ _ _ (Or.inl (by have := i.isLt; omega))]
      exact h.2.2 i

end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketEncodeDigit
section
/-! # Physical execution of the sparse integer digit writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacketEncode

open VPVNP.BurstRAM RationalHitting.StackLanguage

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- The digit writer changes only register 20 and fills consecutive scratch addresses. -/
structure Written (start : NatState) (bs : List Bool) (finish : NatState) : Prop where
  /-- Every other register is preserved. -/
  regs : ∀ j, j ≠ 20 → finish.reg j = start.reg j
  /-- Cursor immediately past the encoded digits. -/
  cursor : finish.reg 20 = start.reg 20 + bs.length
  /-- Chronological writes of the digits. -/
  mem : finish.mem = putDigits start.mem (start.reg 20) bs

/-- Consecutive digit writes preserve all other registers and concatenate their outputs. -/
theorem Written.append {s t z : NatState} {xs ys : List Bool}
    (a : Written s xs t) (b : Written t ys z) : Written s (xs++ys) z :=
  ⟨fun j hj => (b.regs j hj).trans (a.regs j hj),
    by rw [b.cursor,a.cursor,List.length_append,Nat.add_assoc],
    by rw [putDigits_append, ← a.mem, ← a.cursor, b.mem]⟩

private theorem single_run (s : Bank w) (m : Memory w) (r : Reg) (b : Bool)
    (value : readings s r = b.toNat) (one : readings s 1 = 1)
    (fit : readings s 20 + 1 < 2^w) :
    BoundedRun pub macros (emit false r) s m 2 (Written (.ofWords s m) [b]) := by
  let z := NatState.ofWords s m
  have safe : (emit false r).fixedSafe w (readings pub) z := by
    simpa [emit, Code.fixedSafe, Code.fixedEval, Code.safeReadOnly, addressOpFits, z, NatState.ofWords,
      one] using fit
  apply ((emit false r).runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  refine ⟨fun j hj => ?_,?_,?_⟩ <;>
    simp_all [emit, Code.fixedEval, Code.evalNat, addressOp, NatState.ofWords, putDigits]

/-- Each emitted logical digit has either one or two actual stores. -/
theorem emit_run (e : Bool) (s : Bank w) (m : Memory w) (r : Reg) (hr : r ≠ 20) (b : Bool)
    (value : readings s r = b.toNat) (c : Constants (readings s))
    (fit : readings s 20 + (tags e [b]).length < 2^w) :
    BoundedRun pub macros (emit e r) s m 4 (Written (.ofWords s m) (tags e [b])) := by
  cases e with
  | false =>
    exact (single_run s m r b value c.2.1 fit).mono (by decide) fun _ h => h
  | true =>
    change readings s 20 + 2 < 2^w at fit
    have first := single_run (pub := pub) (macros := macros) s m 0 false c.1 c.2.1 (by omega)
    apply first.seq (b := emit false r) (t := 2)
    intro t mt h
    have cursor : readings t 20 = readings s 20+1 := h.cursor
    have next := single_run (pub := pub) (macros := macros) t mt r b
      ((h.regs r hr).trans value) ((h.regs 1 (by decide)).trans c.2.1) (by omega)
    exact next.mono le_rfl fun _ h' => h.append h'

private theorem divide_run (s : Bank w) (m : Memory w) (a : ℕ) (hv : readings s 16 = a)
    (two : readings s 18 = 2) :
    BoundedRun pub macros (.block [.binary .mod 17 16 18, .binary .div 16 16 18]) s m 2
      (fun z => z.reg 16 = a/2 ∧ z.reg 17 = a.bodd.toNat ∧
        (∀ j, j ≠ 16 → j ≠ 17 → z.reg j = readings s j) ∧ z.mem = readings m) := by
  let block := Code.block [.binary .mod 17 16 18, .binary .div 16 16 18]
  have safe : block.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [block, Code.block, Code.fixedSafe, Code.safeReadOnly,
      Code.fixedEval, Code.evalNat, addressOpFits, NatState.ofWords, two]
  apply (block.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  simp (config := {decide := true}) [block, Code.block, Code.fixedEval, Code.evalNat, addressOp,
    NatState.ofWords, hv, two, Nat.mod_two_of_bodd]
  intro j h16 h17
  simp [h16,h17]

/-- One native division step emits a zero tag and the least significant bit. -/
theorem digit_run (e : Bool) (s : Bank w) (m : Memory w) (a : ℕ)
    (c : Constants (readings s)) (hv : readings s 16 = a)
    (fit : readings s 20 + (tags e [false,a.bodd]).length < 2^w) :
    BoundedRun pub macros (digit e) s m 10 (fun z =>
      z.reg 16 = a/2 ∧ (∀ j, j ≠ 16 → j ≠ 17 → j ≠ 20 → z.reg j = readings s j) ∧
      z.reg 20 = readings s 20 + (tags e [false,a.bodd]).length ∧
      z.mem = putDigits (readings m) (readings s 20) (tags e [false,a.bodd])) := by
  rw [show [false,a.bodd] = [false] ++ [a.bodd] by rfl, tags_append, List.length_append] at fit
  apply (divide_run (pub := pub) (macros := macros) s m a hv c.2.2).seq (b := .seq (emit e 0) (emit e 17)) (t := 8)
  rintro t mt ⟨quotient,remainder,regs,mem⟩
  have ct : Constants (readings t) :=
    ⟨(regs 0 (by decide) (by decide)).trans c.1, (regs 1 (by decide) (by decide)).trans c.2.1,
      (regs 18 (by decide) (by decide)).trans c.2.2⟩
  have cursor : readings t 20 = readings s 20 := regs 20 (by decide) (by decide)
  apply (emit_run (pub := pub) (macros := macros) e t mt 0 (by decide) false ct.1 ct (by omega)).seq (b := emit e 17) (t := 4)
  intro u mu h
  have cu := Fixed.constants (fun j _ _ _ hj => h.regs j hj) ct
  have curu : readings u 20 = readings t 20 + (tags e [false]).length := h.cursor
  apply (emit_run (pub := pub) (macros := macros) e u mu 17 (by decide) a.bodd
    ((h.regs 17 (by decide)).trans remainder) cu (by omega)).mono le_rfl
  intro z g
  have total := h.append g
  rw [← tags_append] at total
  exact ⟨(total.regs 16 (by decide)).trans quotient,
    fun j ha hb hc => (total.regs j hc).trans (regs j ha hb),
    total.cursor.trans (congrArg (· + _) cursor),
    total.mem.trans (by change putDigits (readings mt) (readings t 20) _ = _; rw [cursor]; exact congrArg (fun f => putDigits f _ _) mem)⟩

end RoutingISA.CellPacketEncode

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketCopy
section
/-! # Native copies of bit slices into the private-call packet

The opaque-field mode writes a zero tag before every bit. The external-input mode
writes the bits themselves. The enclosing encoder appends the opaque-field terminator
using the same destination cursor. Source and output may occur in either address order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacketCopy

open VPVNP.BurstRAM CellPacketEncode

/-- Load and advance the input cursor, then write one raw or zero-prefixed bit. -/
def step (framed : Bool) : Code :=
  .seq (.block [.load 16 14, .binary .add 14 14 1]) (emit framed 16)

/-- Scan the half-open interval in registers 14 and 15. -/
def copy (framed : Bool) : Code := .whileLt 14 15 (step framed)

/-- End marker for an opaque field, emitted at the same cursor as its data. -/
def appendOne : Code := emit false 1

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Append the one-bit terminator in two ordinary instructions. -/
theorem appendOne_run (s : Bank w) (m : Memory w) (c : Constants (readings s))
    (fit : readings s 20 + 1 < 2^w) :
    BoundedRun pub macros appendOne s m 2 (Written (.ofWords s m) [true]) := by
  have safe : appendOne.fixedSafe w (readings pub) (.ofWords s m) := by
    simpa [appendOne, emit, Code.fixedSafe, Code.fixedEval, Code.safeReadOnly, addressOpFits,
      NatState.ofWords, c.2.1] using fit
  apply (appendOne.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  refine ⟨fun j hj => ?_, ?_, ?_⟩ <;>
    simp_all [appendOne, emit, Code.fixedEval, Code.evalNat, addressOp, NatState.ofWords, putDigits, c.2.1]

private theorem step_run (e : Bool) (s : Bank w) (m : Memory w) (b : Bool)
    (c : Constants (readings s)) (value : readings m (readings s 14) = b.toNat)
    (srcFit : readings s 14 + 1 < 2^w) (dstFit : readings s 20 + (tags e [b]).length < 2^w) :
    BoundedRun pub macros (step e) s m 6 (fun z => Fixed (readings s) z.reg ∧
      z.reg 14 = readings s 14 + 1 ∧ z.reg 20 = readings s 20 + (tags e [b]).length ∧
      z.mem = putDigits (readings m) (readings s 20) (tags e [b])) := by
  let fetch := Code.block [.load 16 14, .binary .add 14 14 1]
  have safe : fetch.fixedSafe w (readings pub) (.ofWords s m) := by
    simpa (config := {decide := true}) [fetch, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.safeReadOnly, Code.evalNat, addressOpFits, NatState.ofWords, c.2.1] using srcFit
  apply (fetch.runFixed pub macros s m safe).seq (t := 4)
  intro t mt he
  have ht := congrArg NatState.reg he
  have hmem := congrArg NatState.mem he
  change readings mt = readings m at hmem
  have regs (j : Reg) (ha : j ≠ 14) (hb : j ≠ 16) : readings t j = readings s j := by
    simpa [fetch, Code.block, Code.fixedEval, Code.evalNat, ha, hb, NatState.ofWords] using congrFun ht j
  have hs : readings t 14 = readings s 14 + 1 := by
    simpa (config := {decide := true}) [fetch, Code.block, Code.fixedEval, Code.evalNat,
      addressOp, NatState.ofWords, c.2.1] using congrFun ht 14
  have hb : readings t 16 = b.toNat := by
    simpa (config := {decide := true}) [fetch, Code.block, Code.fixedEval, Code.evalNat,
      NatState.ofWords, value] using congrFun ht 16
  have hd := regs 20 (by decide) (by decide)
  have hfixed : Fixed (readings s) (readings t) := fun j a b _ _ => regs j a b
  apply (emit_run (pub := pub) (macros := macros) e t mt 16 (by decide) b hb
    (hfixed.constants c) (by rwa [hd])).mono le_rfl
  intro z hz
  exact ⟨fun j a b _ d => (hz.regs j d).trans (regs j a b),
    (hz.regs 14 (by decide)).trans hs, hz.cursor.trans (congrArg (· + _) hd),
    hz.mem.trans (by change putDigits (readings mt) (readings t 20) _ = _; rw [hd,hmem])⟩

/-- The actual copy fills its entire output interval with the requested digits, advances both
cursors to their exclusive ends, and preserves the protected register bank. -/
theorem copy_run (e : Bool) (s : Bank w) (m : Memory w) (xs : List Bool)
    (c : Constants (readings s)) (stop : readings s 15 = readings s 14 + xs.length)
    (source : ∀ i : Fin xs.length, readings m (readings s 14 + i.val) = xs[i].toNat)
    (apart : readings s 14 + xs.length ≤ readings s 20 ∨ readings s 20 + (tags e xs).length ≤ readings s 14)
    (fit : readings s 20 + (tags e xs).length < 2^w) :
    BoundedRun pub macros (copy e) s m (7*xs.length+1) (fun z => Fixed (readings s) z.reg ∧
      z.reg 14 = readings s 15 ∧ z.reg 20 = readings s 20 + (tags e xs).length ∧
      z.mem = putDigits (readings m) (readings s 20) (tags e xs)) := by
  induction xs generalizing s m with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at stop
    refine ⟨_,s,m,.whileDone (show ¬ (s 14).val < (s 15).val from not_lt_of_ge stop.le),le_rfl,
      fun _ _ _ _ _ => rfl, stop.symm, ?_, ?_⟩ <;> simp [NatState.ofWords, putDigits]
  | cons b xs ih =>
    have splitTags : tags e (b::xs) = tags e [b] ++ tags e xs := tags_append e [b] xs
    simp only [splitTags, List.length_append] at fit apart ⊢
    simp only [List.length_cons] at stop apart
    have srcBound : readings s 15 < 2^w := (s 15).isLt
    have head : readings m (readings s 14) = b.toNat := by simpa using source ⟨0,by simp⟩
    obtain ⟨es,t,mt,first,hcost,fixed,hs,hd,hm⟩ :=
      step_run (pub := pub) (macros := macros) e s m b c head (by omega) (by omega)
    change readings t 14 = readings s 14 + 1 at hs
    change readings t 20 = readings s 20 + (tags e [b]).length at hd
    change readings mt = putDigits (readings m) (readings s 20) (tags e [b]) at hm
    have he : readings t 15 = readings s 15 := fixed 15 (by decide) (by decide) (by decide) (by decide)
    have tail (i : Fin xs.length) : readings mt (readings t 14 + i.val) = xs[i].toNat := by
      have hi := i.isLt
      rw [hm, putDigits_outside _ _ _ _ (by rcases apart with h|h <;> omega), hs,
        Nat.add_assoc, Nat.add_comm 1 i.val]
      exact source i.succ
    obtain ⟨fs,z,mz,last,hcost',fixed',hs',hd',hm'⟩ := ih t mt (fixed.constants c)
      (by omega) tail (by rcases apart with h|h <;> omega) (by omega)
    refine ⟨_,z,mz,.whileStep (show (s 14).val < (s 15).val from (show readings s 14 < readings s 15 by omega))
      first last, ?_, fixed.trans fixed', hs'.trans he, ?_, ?_⟩
    · change 1 + traceCost (es ++ fs) ≤ 7*(xs.length+1)+1
      rw [show traceCost (es ++ fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
      omega
    · change readings z 20 = readings t 20 + (tags e xs).length at hd'
      change readings z 20 = _
      omega
    · rw [putDigits_append, ← hd, ← hm]; exact hm'

/-- The natural-state postcondition is also an exact equality of physical word memories. -/
theorem putWords_of_putDigits {m m' : Memory w} (dst : ℕ) (bs : List Bool) (positive : 1 < 2^w)
    (h : readings m' = putDigits (readings m) dst bs) :
    m' = Packing.Directory.ISA.putWords m dst (bs.map fun b => DiagonalResidueRAM.word w b.toNat) := by
  suffices aux : ∀ (m : Memory w) (dst : ℕ),
      readings (Packing.Directory.ISA.putWords m dst (bs.map fun b => DiagonalResidueRAM.word w b.toNat)) =
      putDigits (readings m) dst bs by
    funext j; exact Fin.ext (congrFun (h.trans (aux m dst).symm) j)
  clear h m m' dst
  induction bs with
  | nil => exact fun _ _ => rfl
  | cons b bs ih =>
    intro m dst
    simp only [List.map_cons, Packing.Directory.ISA.putWords, putDigits, ih]
    congr 1
    funext j
    by_cases hj : j = dst
    · subst j; simp only [readings, Function.update_self]
      exact DiagonalResidueRAM.word_val _ _ (by cases b <;> simp_all)
    · simp [readings, hj]

end RoutingISA.CellPacketCopy

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketEncodeInner
section
/-! # Binary length and physical loop execution for one sparse integer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacketEncode

open VPVNP.BurstRAM RationalHitting.StackLanguage

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- A false native loop guard accounts for exactly one tick and preserves the state. -/
theorem loop_done {x y : Reg} {body : Code} {s : Bank w} {m : Memory w} {P : NatState → Prop}
    (guard : ¬ s x < s y) (h : P (.ofWords s m)) :
    BoundedRun pub macros (.whileLt x y body) s m 1 P :=
  ⟨_,s,m,Runs.whileDone guard,le_rfl,h⟩

/-- A true guard adds one tick to the body and remaining loop execution. -/
theorem loop_step {x y : Reg} {body : Code} {s : Bank w} {m : Memory w} {d f : ℕ}
    {P Q : NatState → Prop} (guard : s x < s y) (first : BoundedRun pub macros body s m d P)
    (rest : ∀ t mt, P (.ofWords t mt) → BoundedRun pub macros (.whileLt x y body) t mt f Q) :
    BoundedRun pub macros (.whileLt x y body) s m (1+d+f) Q := by
  obtain ⟨es,t,mt,r,hr,h⟩ := first
  obtain ⟨fs,u,mu,g,hg,k⟩ := rest t mt h
  refine ⟨_,u,mu,Runs.whileStep guard r g,?_,k⟩
  change 1+traceCost (es++fs) ≤ _
  rw [show traceCost (es++fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
  omega

/-- Execution of the inner loop consumes precisely the canonical little-endian binary
expansion. In particular zero emits no digits. -/
theorem inner_run (e : Bool) (a : ℕ) (s : Bank w) (m : Memory w)
    (c : Constants (readings s)) (hv : readings s 16 = a)
    (fit : readings s 20 + (tags e (pairWord a.bits)).length < 2^w) :
    BoundedRun pub macros (.whileLt 0 16 (digit e)) s m (11*a.bits.length+1) (fun z =>
      (∀ j, j ≠ 16 → j ≠ 17 → j ≠ 20 → z.reg j = readings s j) ∧
      z.reg 20 = readings s 20 + (tags e (pairWord a.bits)).length ∧
      z.mem = putDigits (readings m) (readings s 20) (tags e (pairWord a.bits))) := by
  induction a using Nat.binaryRec' generalizing s m with
  | zero =>
    simp only [Nat.zero_bits, List.length_nil, Nat.mul_zero, Nat.zero_add,
      pairWord_nil, tags_nil, Nat.add_zero, putDigits]
    exact loop_done (show ¬readings s 0 < readings s 16 by rw [c.1,hv]; omega)
      ⟨fun _ _ _ _ => rfl,rfl,rfl⟩
  | bit b a normal ih =>
    let first := tags e [false,b]
    let tail := tags e (pairWord a.bits)
    have bits := Nat.bits_append_bit a b normal
    have split : tags e (pairWord (Nat.bit b a).bits) = first++tail := by
      rw [bits, pairWord_cons, show false :: b :: pairWord a.bits = [false,b] ++ pairWord a.bits by rfl,
        tags_append]
    have pos : 0 < Nat.bit b a := by
      cases b <;> simp [Nat.bit_val] at normal ⊢; omega
    have guard : s 0 < s 16 := show readings s 0 < readings s 16 by rw [c.1,hv]; exact pos
    rw [split, List.length_append] at fit
    have d := digit_run (pub := pub) (macros := macros) e s m (Nat.bit b a) c hv
      (by rw [Nat.bodd_bit]; change readings s 20+first.length < 2^w; omega)
    rw [Nat.bodd_bit, Nat.bit_div_two] at d
    have tailRun (t : Bank w) (mt : Memory w) (hq : readings t 16 = a)
        (hr : ∀ j, j ≠ 16 → j ≠ 17 → j ≠ 20 → readings t j = readings s j)
        (hc : readings t 20 = readings s 20+first.length)
        (hm : readings mt = putDigits (readings m) (readings s 20) first) :=
      ih t mt ((show Fixed (readings s) (readings t) from fun j _ => hr j).constants c) hq
        (by change readings t 20 + tail.length < 2^w; omega)
    apply (loop_step (f := 11*a.bits.length+1) guard d (Q := fun z =>
      (∀ j, j ≠ 16 → j ≠ 17 → j ≠ 20 → z.reg j = readings s j) ∧
      z.reg 20 = readings s 20 + (first++tail).length ∧
      z.mem = putDigits (readings m) (readings s 20) (first++tail)) ?_).mono
    · rw [bits,List.length_cons,Nat.mul_add]; omega
    · intro z h
      simpa only [split] using h
    · rintro t mt ⟨hq,hr,hc,hm⟩
      apply (tailRun t mt hq hr hc hm).mono le_rfl
      rintro z ⟨regs,cursor,mem⟩
      change readings t 20 = readings s 20+first.length at hc
      change readings mt = putDigits (readings m) (readings s 20) first at hm
      exact ⟨fun j a' b' c' => (regs j a' b' c').trans (hr j a' b' c'),
        by rw [cursor,hc,List.length_append,Nat.add_assoc],
        by rw [putDigits_append, ← hm, ← hc, mem]⟩

end RoutingISA.CellPacketEncode

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketEncodeRecord
section
/-! # One physical source load and one complete generator record -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacketEncode

open VPVNP.BurstRAM RationalHitting.StackLanguage

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Observable effect of consuming a number of source words and emitting their digits. -/
structure Effect (start : NatState) (count : ℕ) (bits : List Bool) (finish : NatState) : Prop where
  /-- Scratch and cursor registers alone can change. -/
  fixed : Fixed start.reg finish.reg
  /-- Number of source words consumed. -/
  source : finish.reg 14 = start.reg 14 + count
  /-- Output cursor after the encoded digits. -/
  destination : finish.reg 20 = start.reg 20 + bits.length
  /-- Full output memory image. -/
  memory : finish.mem = putDigits start.mem (start.reg 20) bits

/-- Word consumption and digit writes compose in their chronological order. -/
theorem Effect.append {s t z : NatState} {a b : ℕ} {xs ys : List Bool}
    (f : Effect s a xs t) (g : Effect t b ys z) : Effect s (a+b) (xs++ys) z :=
  ⟨f.fixed.trans g.fixed, by rw [g.source,f.source,Nat.add_assoc],
    by rw [g.destination,f.destination,List.length_append,Nat.add_assoc],
    by rw [putDigits_append, ← f.memory, ← f.destination, g.memory]⟩

/-- Writing a bit does not consume a source word. -/
theorem Written.effect {s t : NatState} {xs : List Bool} (h : Written s xs t) : Effect s 0 xs t :=
  ⟨fun j _ _ _ d => h.regs j d, (h.regs 14 (by decide)).trans (Nat.add_zero _).symm,
    h.cursor,h.mem⟩

private theorem load_run (s : Bank w) (m : Memory w) (a : ℕ)
    (src : readings m (readings s 14) = a) (c : Constants (readings s))
    (fit : readings s 14 + 1 < 2^w) :
    BoundedRun pub macros (.block [.load 16 14, .binary .add 14 14 1]) s m 2
      (fun z => Effect (.ofWords s m) 1 [] z ∧ z.reg 16 = a) := by
  let block := Code.block [.load 16 14, .binary .add 14 14 1]
  have safe : block.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [block, Code.block, Code.fixedSafe, Code.safeReadOnly,
      Code.fixedEval, Code.evalNat, addressOpFits, NatState.ofWords, c.2.1, fit]
  apply (block.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  constructor
  · constructor
    · intro j a' b' _ _
      simp [block, Code.block, Code.fixedEval, Code.evalNat, a',b']
    all_goals simp (config := {decide := true}) [block, Code.block, Code.fixedEval, Code.evalNat,
      addressOp, NatState.ofWords, putDigits,c.2.1]
  · simp (config := {decide := true}) [block, Code.block, Code.fixedEval, Code.evalNat, NatState.ofWords, src]

/-- Exact output of a single record, including its iteration marker and scalar terminator. -/
def recordBits (e : Bool) (a : ℕ) := tags e [true] ++ tags e (pairWord a.bits) ++ tags e [true]

/-- The list scanner concatenates precisely the chunks emitted by this loop. -/
theorem packet_chunk (e : Bool) (a : ℕ) (xs : List ℕ) :
    tags e (packet (a::xs)) = recordBits e a ++ tags e (packet xs) := by
  simp only [packet_cons, tags_append, recordBits]

/-- The complete word body, including its shared-memory source load, fits the linear bit budget. -/
theorem record_run (e : Bool) (s : Bank w) (m : Memory w) (a : ℕ)
    (src : readings m (readings s 14) = a) (c : Constants (readings s))
    (srcFit : readings s 14 + 1 < 2^w)
    (dstFit : readings s 20 + (recordBits e a).length < 2^w) :
    BoundedRun pub macros (record e) s m (11*a.bits.length+11)
      (Effect (.ofWords s m) 1 (recordBits e a)) := by
  let marker := tags e [true]
  let body := tags e (pairWord a.bits)
  let count := 11*a.bits.length+1
  change readings s 20 + ((marker ++ body) ++ marker).length < 2^w at dstFit
  simp only [List.length_append] at dstFit
  have load := load_run (pub := pub) (macros := macros) s m a src c srcFit
  have run := load.seq (b := .seq (emit e 1) (.seq (.whileLt 0 16 (digit e)) (emit e 1)))
    (t := 4+(count+4)) (Q := Effect (.ofWords s m) 1 (recordBits e a)) (by
      rintro t mt ⟨f,hv⟩
      have ct := f.fixed.constants c
      have cur : readings t 20 = readings s 20 := by simpa [NatState.ofWords] using f.destination
      apply (emit_run (pub := pub) (macros := macros) e t mt 1 (by decide) true ct.2.1 ct
        (by change readings t 20 + marker.length < 2^w; omega)).seq
        (b := .seq (.whileLt 0 16 (digit e)) (emit e 1)) (t := count+4)
      intro u mu head
      have cu := head.effect.fixed.constants ct
      have cur' : readings u 20 = readings t 20+marker.length := head.cursor
      apply (inner_run (pub := pub) (macros := macros) e a u mu cu ((head.regs 16 (by decide)).trans hv)
        (by change readings u 20+body.length < 2^w; omega)).seq (b := emit e 1) (t := 4)
      rintro v mv ⟨regs,cv,memory⟩
      have inner : Effect (.ofWords u mu) 0 body (.ofWords v mv) :=
        ⟨fun j _ => regs j, (regs 14 (by decide) (by decide) (by decide)).trans (Nat.add_zero _).symm,cv,memory⟩
      have c' := inner.fixed.constants cu
      change readings v 20 = readings u 20 + body.length at cv
      apply (emit_run (pub := pub) (macros := macros) e v mv 1 (by decide) true c'.2.1 c'
        (by change readings v 20 + marker.length < 2^w; omega)).mono le_rfl
      intro z final
      simpa only [List.nil_append, Nat.add_zero, recordBits] using
        (((f.append head.effect).append inner).append final.effect))
  exact run.mono (by dsimp [count]; omega) (fun _ h => h)

end RoutingISA.CellPacketEncode

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.RoutingISAFiniteScalarCall
section


/-! # A native second call on the checked finite-field subtotal suffix

The ordinary writer reads the subtotal bits at the true source address. Its final
cursor names the word with the terminator; the RAM subtracts the output base and
adds one to supply the actual packed count to fixed routine one.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FiniteScalarCall

open VPVNP.BurstRAM Packing.Directory.ISA CellDispatch

variable {w src dst : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Recover the true packed length from the last store address and the retained base. -/
def count : Code := .block [.binary .sub 15 7 5, .constant 1 1, .binary .add 15 15 1]

/-- Both the packer and the arithmetic precede the field-returning private call. -/
def prepare : Code := .seq CompactWrite.writer count

/-- Execute the finite-field scalar routine on the true contiguous packed subtotal suffix. -/
def code : Code := .seq prepare (.call 1 5 15)

/-- Exact native event of the deterministic scalar routine, in chronological word order. -/
def event (dst : ℕ) (words : List (Word w)) : TeamRAM.Event w := ⟨.burst dst words.length,words,[],.plus⟩

/-- The native outer writer and cursor arithmetic supply the true output operands. -/
theorem prepare_run (s : Bank w) (m : Memory w) (bits : List Bool) (hw : 0 < w)
    (width : readings s 2 = w) (base : readings s 3 = src) (len : readings s 4 = bits.length)
    (dest : readings s 5 = dst) (source : CompactWrite.Source m src bits)
    (separate : CompactWrite.Disjoint src bits.length dst (CompactFrame.pack w bits).length)
    (srcFit : src+bits.length ≤ 2^w) (dstFit : dst+(CompactFrame.pack w bits).length ≤ 2^w)
    (countFit : (CompactFrame.pack w bits).length < 2^w) :
    let words := CompactFrame.pack w bits
    let mem := putWords m dst words
    ∃ es t, Runs pub macros prepare s m es t mem ∧
      traceCost es ≤ CompactWrite.setup.slots+(CompactWrite.step.slots+1)*bits.length+2+count.slots ∧
      (t 5).val=dst ∧ (t 15).val=words.length := by
  intro words mem
  obtain ⟨fs,u,mu,pack,cost,memEq,cur⟩ := CompactWrite.writer_run_cursor (pub:=pub) (macros:=macros)
    s m bits hw width base len dest source separate srcFit dstFit
  have hm : mu = mem := funext fun a => Fin.ext (congrFun memEq a)
  subst mu
  have dest' : readings u 5 = dst := (congrArg Fin.val (pack.keepsReg (by decide : CompactWrite.writer.keeps 5 = true))).trans dest
  have clen : words.length = (2*bits.length)/w+1 := by
    rw [show words = CompactFrame.pack w bits from rfl,CompactFrame.length_pack,←CompactFrame.wordCount,
      CompactFrame.wordCount_terminator hw]
  have bound : (2*bits.length)/w+1 < 2^w := clen ▸ countFit
  change readings u 7 = dst + (2*bits.length)/w at cur
  have safe : count.safeReadOnly w (readings pub) (readings mem) (readings u) := by
    simp (config := {decide := true}) [count,Code.block,Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,cur,dest']
    omega
  obtain ⟨ys,t,next,hc,hr⟩ := count.runReadOnly pub macros mem u safe
  refine ⟨_,t,pack.seq next,?_,?_,?_⟩
  · rw [show traceCost (fs++ys) = traceCost fs + traceCost ys from VPVNP.RAMBuckets.cost_append ..]
    omega
  · exact (congrArg Fin.val (next.keepsReg (by decide : count.keeps 5=true))).trans dest'
  · change readings t 15 = words.length
    rw [hr,clen]
    simp (config := {decide := true}) [count,Code.block,Code.evalNat,addressOp,cur,dest']

/-- The complete native scalar call has exactly one successful trace, independently of
the value of the field element. Its final event reads precisely the newly packed words. -/
theorem run (s : Bank w) (m : Memory w) (bits : List Bool) (hw : 0 < w)
    (width : readings s 2 = w) (base : readings s 3 = src) (len : readings s 4 = bits.length)
    (dest : readings s 5 = dst) (source : CompactWrite.Source m src bits)
    (separate : CompactWrite.Disjoint src bits.length dst (CompactFrame.pack w bits).length)
    (srcFit : src+bits.length ≤ 2^w) (dstFit : dst+(CompactFrame.pack w bits).length ≤ 2^w)
    (countFit : (CompactFrame.pack w bits).length < 2^w)
    (scalar : ∀ bs, macros 1 (CompactFrame.pack w bits) bs = if bs.isEmpty then some .plus else none) :
    let words := CompactFrame.pack w bits
    let mem := putWords m dst words
    ∃ pre t, Runs pub macros prepare s m pre t mem ∧ Runs pub macros code s m (pre++[event dst words]) t mem ∧
      traceCost (pre++[event dst words]) ≤ CompactWrite.setup.slots+(CompactWrite.step.slots+1)*bits.length+
        2+count.slots+1+words.length ∧
      ∀ es u mu, Runs pub macros code s m es u mu → es=pre++[event dst words] ∧ u=t ∧ mu=mem := by
  intro words mem
  obtain ⟨pre,t,prep,cost,pointer,size⟩ := prepare_run (pub:=pub) (macros:=macros)
    s m bits hw width base len dest source separate srcFit dstFit countFit
  change (t 15).val = words.length at size
  change Runs pub macros prepare s m pre t mem at prep
  have read : TeamRAM.previous mem (.burst dst words.length) = words := CompactWrite.previous_putWords ..
  have called : Runs pub macros (.call 1 5 15) t mem [event dst words] t mem := by
    rw [private_iff]
    dsimp only
    rw [pointer,size,read]
    exact ⟨dstFit,rfl,rfl,([], .plus),by simpa only [List.isEmpty_nil,ite_true] using scalar [],rfl⟩
  refine ⟨pre,t,prep,prep.seq called,?_,?_⟩
  · rw [show traceCost (pre++[event dst words]) = traceCost pre + traceCost [event dst words] from VPVNP.RAMBuckets.cost_append ..]
    change traceCost pre + (1 + words.length + 0) ≤ _
    omega
  · intro es u mu r
    obtain ⟨v,mv,gs,fs,rfl,first,last⟩ := Runs.seq_iff.mp r
    obtain ⟨rfl,rfl,rfl⟩ := prep.unique_of_deterministic (by decide) first
    obtain ⟨_,rfl,rfl,o,path,rfl⟩ := private_iff.mp last
    rw [pointer,size,read,scalar] at path
    obtain ⟨choices,sign⟩ : o.1=[] ∧ o.2=.plus := by
      cases h : o.1 <;> simp_all
    rw [pointer,size,read,choices,sign]
    exact ⟨rfl,rfl,rfl⟩

end RoutingISA.FiniteScalarCall

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0220x0
section


-- SOURCE OAI.Computability.BorderVNP.FiniteScalarMacro
section
/-! # Native field output from binary multiplicity reports

A single symbol tape scans little-endian exponents for the fixed list of field
elements. Each exponent digit is preceded by a one bit and each exponent ends
with a zero bit. The finite control squares its current base and accumulates
the product. Thus a single deterministic team private call can return the
field value even outside its prime subfield.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldScalar

open TeamPrivateTape TeamPrivateValue
open scoped BigOperators

/-- Control label for dispatching a fixed field position or scanning its exponent. -/
inductive State (k : ℕ) where
  | visit (remaining : Fin (k+1)) (acc : Fin k)
  | tag (idx base acc : Fin k)
  | bit (idx base acc : Fin k)
  deriving DecidableEq, Fintype

variable (F : Type*) [Field F] [Fintype F]
/-- An ordinal in the fixed enumeration of the coefficient field. -/
abbrev Index (F : Type*) [Fintype F] := Fin (Fintype.card F)
noncomputable abbrev index (v : F) : Index F := Fintype.equivFin F v
noncomputable abbrev val (i : Index F) : F := (Fintype.equivFin F).symm i

def step (next : State (Fintype.card F)) (sym : Fin 1 → Option Bool) (right : Bool) :
    TapeChoice (State (Fintype.card F)) (Option Bool) 1 :=
  .one ⟨next,sym,fun _ => if right then some true else none⟩

/-- The finite native symbol table, with no private guesses. -/
noncomputable def table : TapeTable (State (Fintype.card F)) (Option Bool) 1
  | .visit j a, sym => if h : j.val = 0 then .halt true false else
      let i : Index F := ⟨j.val-1,by have := j.isLt; omega⟩
      step F (.tag i i a) sym false
  | .tag i b a, sym => match sym 0 with
    | none => .halt false false
    | some false => step F (.visit i.castSucc a) sym true
    | some true => step F (.bit i b a) sym true
  | .bit i b a, sym => match sym 0 with
    | none => .halt false false
    | some use => step F (.tag i (index F ((val F b)^2))
        (if use then index F (val F a * val F b) else a)) sym true

/-- Only a successful end of the field-position loop returns its accumulated scalar. -/
noncomputable def output : FieldSelect.Return (State (Fintype.card F)) (Option Bool) F 1
  | .visit _ a, _, _ => val F a
  | _, _, _ => 0

/-- The common fixed team private routine, with one input tape and three symbol tracks. -/
noncomputable def routine : TeamSite.Macro (State (Fintype.card F)) (Option Bool) 1 (Fintype.card (Option Bool)) :=
  ⟨Alphabet.ofFintype none,some,0,table F,.visit (Fin.last _) (index F 1)⟩

/-- Delimit all the digits of a single exponent; the resulting bits can be
concatenated and padded to whole addressed RAM words. -/
def encode : List Bool → List Bool
  | [] => [false]
  | b :: bs => true :: b :: encode bs

/-- Exactly two payload bits per digit and one end marker. -/
theorem encode_length (bs : List Bool) : (encode bs).length = 2*bs.length+1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [encode,ih]; omega

/-- Tape contents at the current input head. All already-scanned cells stay behind it. -/
private def view (left : List (Option Bool)) (xs : List Bool) : Fin 1 → SymbolTape (Option Bool) :=
  fun _ => ⟨left,(xs.map some).head?.getD none,(xs.map some).tail⟩

omit [Field F] in
private theorem stay_view (q : State (Fintype.card F)) (left : List (Option Bool)) (xs : List Bool) :
    (⟨q,fun i => (view left xs i).head,fun _ => none⟩ : TapeCommand _ _ _).apply none (view left xs) =
      view left xs := rfl

private theorem read_value (i : Index F) (bs extra : List Bool) (left : List (Option Bool))
    (a b : F) (fuel : ℕ) (choices : List Bool) :
    FieldSelect.nativeReturn (table F) none (output F) (2*bs.length+1+fuel) (.tag i (index F b) (index F a))
      (view left (encode bs ++ extra)) choices =
    FieldSelect.nativeReturn (table F) none (output F) fuel (.visit i.castSucc (index F (a*b^FieldPowers.digits bs)))
      (view ((encode bs).reverse.map some ++ left) extra) choices := by
  induction bs generalizing a b left with
  | nil =>
    rw [show 2*List.length ([] : List Bool)+1+fuel = fuel+1 by simp; omega]
    simp only [encode,List.cons_append,List.nil_append,FieldSelect.nativeReturn,table,view,step,List.map_cons,
      List.head?_cons,Option.getD_some,ite_true,FieldPowers.digits,pow_zero,mul_one,List.reverse_cons,
      List.reverse_nil,List.map_nil,List.nil_append]
    rfl
  | cons use bs ih =>
    rw [show 2*(use::bs).length+1+fuel = (2*bs.length+1+fuel)+1+1 by simp; omega]
    simp only [encode,List.cons_append,FieldSelect.nativeReturn,table,step,view,List.map_cons,List.head?_cons,
      Option.getD_some,ite_true,Equiv.symm_apply_apply]
    change FieldSelect.nativeReturn (table F) none (output F) (2*bs.length+1+fuel) (.tag i (index F (b^2)) (if use then index F (a*b) else index F a))
      (view (some use::some true::left) (encode bs++extra)) choices = _
    have power : (if use then a*b else a)*(b^2)^FieldPowers.digits bs = a*b^FieldPowers.digits (use::bs) := by
      cases use <;> simp [FieldPowers.digits,pow_add,pow_mul,mul_assoc]
    have lab : (if use then index F (a*b) else index F a) = index F (if use then a*b else a) := by cases use <;> rfl
    rw [lab,ih,power]
    simp only [List.reverse_cons,List.map_append,List.append_assoc]
    rfl

/-- Data and exact native time for a finite prefix of the field-position loop,
enumerated from the highest numbered position down. -/
def packet (counts : Index F → List Bool) : (j : ℕ) → j ≤ Fintype.card F → List Bool
  | 0, _ => []
  | j+1, h => encode (counts ⟨j,by omega⟩) ++ packet counts j (by omega)

private theorem visit_value (counts : Index F → List Bool) (j : ℕ) (hj : j ≤ Fintype.card F)
    (left : List (Option Bool)) (pad : List Bool) (a : F) (slack : ℕ) (choices : List Bool) :
    FieldSelect.nativeReturn (table F) none (output F) ((packet F counts j hj).length+j+1+slack)
      (.visit ⟨j,by omega⟩ (index F a)) (view left (packet F counts j hj ++ pad)) choices =
      if choices.isEmpty then some (a * ∏ i : Fin j, val F (i.castLE hj)^FieldPowers.digits (counts (i.castLE hj))) else none := by
  induction j generalizing a left with
  | zero =>
    simp only [packet,List.length_nil,zero_add,List.nil_append]
    rw [show 1+slack=slack+1 by omega]
    simp [FieldSelect.nativeReturn,table,output,index,val]
  | succ j ih =>
    let i : Index F := ⟨j,by omega⟩
    let prev : j ≤ Fintype.card F := by omega
    let bs := counts i
    let rest := packet F counts j prev
    let fuel := rest.length+j+1+slack
    change FieldSelect.nativeReturn (table F) none (output F) ((encode bs ++ rest).length+(j+1)+1+slack)
      (.visit i.succ (index F a)) (view left ((encode bs ++ rest)++pad)) choices = _
    rw [show (encode bs++rest).length+(j+1)+1+slack = (2*bs.length+1+fuel)+1 by rw [List.length_append,encode_length]; dsimp [fuel]; omega]
    simp only [FieldSelect.nativeReturn,table,Fin.val_succ,Nat.succ_ne_zero,dite_false,Nat.add_sub_cancel,
      step,Bool.false_eq_true,ite_false,stay_view,List.append_assoc,Fin.eta]
    rw [show i = index F (val F i) from ((Fintype.equivFin F).apply_symm_apply i).symm] at ⊢
    rw [read_value]
    simp only [index,val,Equiv.apply_symm_apply]
    change FieldSelect.nativeReturn (table F) none (output F) ((packet F counts j prev).length+j+1+slack)
      (.visit ⟨j,by omega⟩ (index F (a*val F i^FieldPowers.digits bs))) (view _ (packet F counts j prev++pad)) choices = _
    rw [ih,Fin.prod_univ_castSucc]
    by_cases hh : choices.isEmpty
    · simp only [hh,ite_true,Option.some.injEq]
      let z := ∏ k : Fin j, val F (k.castLE prev)^FieldPowers.digits (counts (k.castLE prev))
      change a * val F i ^ FieldPowers.digits bs * z = a * (z * val F i ^ FieldPowers.digits bs)
      rw [mul_assoc,mul_comm (val F i^FieldPowers.digits bs) z]
    · simp [hh]

/-- On its literal, whole-word-padded private input the field routine has one
choice string and returns the true product, in time linear in the payload. -/
theorem native_value (counts : Index F → List Bool) (pad : List Bool) (slack : ℕ) (choices : List Bool) :
    let raw := packet F counts (Fintype.card F) le_rfl
    FieldSelect.nativeReturn (routine F).table (routine F).alphabet.blank (output F)
      (raw.length+Fintype.card F+1+slack) (routine F).start (input none some 0 (raw++pad)) choices =
      if choices.isEmpty then some (∏ i, val F i ^ FieldPowers.digits (counts i)) else none := by
  intro raw
  have he : input none some (0 : Fin 1) (raw++pad) = view [] (raw++pad) := by
    funext i
    have hi : i=0 := Subsingleton.elim ..
    simp [input,view,hi]
  rw [he]
  have h := visit_value F counts (Fintype.card F) le_rfl [] pad 1 slack choices
  have idx : (⟨Fintype.card F,by omega⟩ : Fin (Fintype.card F+1)) = Fin.last _ := Fin.ext rfl
  rw [idx] at h
  simpa only [routine,Alphabet.ofFintype,raw,one_mul,Fin.castLE_refl] using h

/-- Number of class dispatch steps still possible. Each non-dispatch step
consumes one input bit or stops immediately at the blank. -/
def remaining {k : ℕ} : State k → ℕ
  | .visit j _ => j.val
  | .tag i _ _ | .bit i _ _ => i.val

private theorem bounded_view (fuel : ℕ) (q : State (Fintype.card F))
    (left : List (Option Bool)) (xs : List Bool) (budget : xs.length + remaining q < fuel) :
    TapeStops (table F) none fuel q (view left xs) := by
  induction fuel generalizing q left xs with
  | zero => omega
  | succ fuel ih =>
    cases q with
    | visit j a =>
      by_cases h : j.val = 0
      · simp [TapeStops,table,h]
      · simp only [TapeStops,table,h,dite_false,step,Bool.false_eq_true,ite_false,stay_view]
        apply ih
        simp only [remaining] at budget ⊢
        omega
    | tag i b a =>
      cases xs with
      | nil => simp [TapeStops,table,view]
      | cons x xs =>
        cases x <;> simp only [TapeStops,table,view,List.map_cons,List.head?_cons,Option.getD_some,
          step,ite_true] <;> apply ih _ (some _::left) xs <;> simp only [List.length_cons,remaining,Fin.val_castSucc] at budget ⊢ <;> omega
    | bit i b a =>
      cases xs with
      | nil => simp [TapeStops,table,view]
      | cons x xs =>
        simp only [TapeStops,table,view,List.map_cons,List.head?_cons,Option.getD_some,step,ite_true]
        apply ih _ (some x::left) xs
        simp only [List.length_cons,remaining] at budget ⊢
        omega

/-- Every raw input burst, including a malformed exponent record, halts within
one transition per input bit plus a fixed number of class dispatches. -/
theorem bounded {w : ℕ} (vs : List (VPVNP.BurstRAM.Word w)) (fuel : ℕ)
    (fits : (TeamPrivateCall.inputBits vs).length + Fintype.card F < fuel) :
    (routine F).bounded fuel vs := by
  let xs := TeamPrivateCall.inputBits vs
  have he : input none some (0 : Fin 1) xs = view [] xs := by
    funext i
    have hi : i=0 := Subsingleton.elim ..
    simp [input,view,hi]
  change TapeStops (table F) none fuel (.visit (Fin.last _) (index F 1)) (input none some 0 xs)
  rw [he]
  exact bounded_view F fuel _ [] xs fits

omit [Field F] in
/-- If every reported scalar count has the same bit width, the entire encoded
argument length is linear in that width at fixed field, even with zero scalars. -/
theorem packet_length (counts : Index F → List Bool) (w : ℕ) (h : ∀ i, (counts i).length = w) :
    ∀ j (hj : j ≤ Fintype.card F), (packet F counts j hj).length = j*(2*w+1) := by
  intro j
  induction j with
  | zero => intro _; simp [packet]
  | succ j ih => intro hj; rw [packet,List.length_append,encode_length,h,ih]; ring

end FieldScalar

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamSiteEvents
section
/-! # Exact choice streams for the signed processor's instruction events

The physical processor guesses a previous word from high bit to low bit. It consumes
all consecutive old words before taking an instruction or private routine's own
choices. The decoder below realizes this order, including for zero-length bursts
and zero-weight private halts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteEvents

open VPVNP RAMTape BurstRAM TeamSiteChoices TeamPrivateTape

variable {Q Γ : Type} {w p r a m g d : ℕ}

/-- Whether a finite list is the initial segment consumed from the given supply. -/
def Prefix (s : Supply) (bs : List Bool) : Prop := takeBits s bs.length = bs

theorem prefix_nil (s : Supply) : Prefix s [] := rfl

@[simp] theorem prefix_cons_iff (s : Supply) (b : Bool) (bs : List Bool) :
    Prefix s (b::bs) ↔ s 0 = b ∧ Prefix (drop s 1) bs := by
  simp only [Prefix, List.length_cons, prefix_succ, List.cons.injEq]

/-- Split the branch supply at the end of an encoded segment. -/
theorem prefix_append (s : Supply) (x y : List Bool) :
    Prefix s (x ++ y) ↔ Prefix s x ∧ Prefix (drop s x.length) y := by
  simp only [Prefix, List.length_append, prefix_add]
  exact ⟨fun h => List.append_inj h (prefix_length s _), fun ⟨hx,hy⟩ => congrArg₂ List.append hx hy⟩

/-- Decode one fixed-width word in the actual order of the nondeterministic rows. -/
def readWord (w : ℕ) (s : Supply) : Word w :=
  ⟨TapeWord.value (takeBits s w).reverse, by
    simpa only [List.length_reverse, prefix_length] using TapeWord.value_lt (takeBits s w).reverse⟩

@[simp] theorem readWord_bits (s : Supply) :
    (wordBits (readWord w s)).reverse = takeBits s w := by
  have eq : wordBits (readWord w s) = (takeBits s w).reverse := TapeWord.eq_of_length_value
    (by simp) (TapeWord.value_wordBits _)
  simp [eq]

/-- Decode a consecutive sequence of probe guesses, including the empty sequence. -/
def readWords (w : ℕ) : ℕ → Supply → List (Word w)
  | 0, _ => []
  | q+1, s => readWord w s :: readWords w q (drop s w)

@[simp] theorem readWords_length (s : Supply) (q : ℕ) : (readWords w q s).length = q := by
  induction q generalizing s <;> simp [readWords, *]

/-- Each word occupies exactly its advertised width on the physical branch stream. -/
theorem choices_length (vs : List (Word w)) : (TeamBurstProbe.choices vs).length = vs.length*w := by
  induction vs with
  | nil => simp [TeamBurstProbe.choices]
  | cons v vs ih =>
    change ((wordBits v).reverse ++ TeamBurstProbe.choices vs).length = (vs.length+1)*w
    simp only [List.length_append, List.length_reverse, length_wordBits, ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Reading words consumes exactly the physical guess prefix. -/
theorem readWords_prefix (s : Supply) (q : ℕ) : Prefix s (TeamBurstProbe.choices (readWords w q s)) := by
  induction q generalizing s with
  | zero => rfl
  | succ q ih =>
    rw [readWords, TeamBurstProbe.choices, List.flatMap_cons, prefix_append]
    constructor
    · simp only [Prefix, readWord_bits, prefix_length]
    · change Prefix (drop s (wordBits (readWord w s)).reverse.length) (TeamBurstProbe.choices _)
      simpa only [List.length_reverse, length_wordBits] using ih (drop s w)

/-- A well-sized list of claimed words is uniquely determined by its encoded prefix. -/
theorem readWords_eq (s : Supply) (vs : List (Word w)) (h : Prefix s (TeamBurstProbe.choices vs)) :
    readWords w vs.length s = vs := by
  induction vs generalizing s with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨head, tail⟩ := (prefix_append s (wordBits v).reverse (TeamBurstProbe.choices vs)).mp h
    have bits : (wordBits (readWord w s)).reverse = (wordBits v).reverse := by
      simpa only [readWord_bits, Prefix, List.length_reverse, length_wordBits] using head
    have eq : readWord w s = v := by
      apply Fin.ext
      simpa only [List.reverse_reverse, TapeWord.value_wordBits] using
        congrArg TapeWord.value (congrArg List.reverse bits)
    rw [List.length_cons, readWords, eq, ih (drop s w) (by simpa only [List.length_reverse, length_wordBits] using tail)]

/-- Run a private table on a supply, collecting only the bits at actual choice rows. -/
def readPrivate (P : Table Q d) : ℕ → Q → (Fin d → Track) → Supply →
    Option (List Bool × Option Bool × (Fin d → Track))
  | 0, _, _, _ => none
  | fuel+1, q, t, s => match P q (heads t) with
    | .halt accept neg => some ([], if accept then some neg else none, t)
    | .one c => readPrivate P fuel c.next (c.apply t) s
    | .two l r =>
      let b := s 0
      let c := if b then r else l
      (readPrivate P fuel c.next (c.apply t) (drop s 1)).map (fun z => (b :: z.1, z.2))

/-- The supply evaluator follows exactly the finite native path, with no surplus
or missing choice allowed. This also covers rejecting private halts. -/
theorem readPrivate_iff (P : Table Q d) (fuel : ℕ) (q : Q) (t : Fin d → Track)
    (s : Supply) (bs : List Bool) (out : Option Bool) (u : Fin d → Track) :
    readPrivate P fuel q t s = some (bs,out,u) ↔
      TeamPrivateCall.evaluate P fuel q t bs = some (out,u) ∧ Prefix s bs := by
  induction fuel generalizing q t bs s with
  | zero => simp [readPrivate, TeamPrivateCall.evaluate]
  | succ fuel ih =>
    cases h : P q (heads t) with
    | halt acc neg =>
      cases bs <;> simp [readPrivate, TeamPrivateCall.evaluate, h, prefix_nil]
    | one c => simpa [readPrivate, TeamPrivateCall.evaluate, h] using ih c.next (c.apply t) s bs
    | two l r =>
      cases bs with
      | nil => simp [readPrivate, TeamPrivateCall.evaluate, h, Option.map_eq_some_iff]
      | cons b bs =>
        by_cases hb : s 0 = b
        · simp only [readPrivate, TeamPrivateCall.evaluate, h, hb, prefix_cons_iff, true_and]
          rw [Option.map_eq_some_iff]
          constructor
          · rintro ⟨⟨cs,z,v⟩, he, heq⟩
            obtain ⟨rfl,rfl,rfl⟩ : cs = bs ∧ z = out ∧ v = u := by simpa using heq
            exact (ih ..).mp he
          · intro he; exact ⟨(bs,out,u), (ih ..).mpr he, rfl⟩
        · simp [readPrivate, TeamPrivateCall.evaluate, h, hb, Option.map_eq_some_iff]

/-- The native signed macros appearing in the instruction model. -/
noncomputable def macros (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel : ℕ) : TeamOpcode.Macros w a :=
  fun j => (lib j).eval fuel

/-- Instruction-level branch prefix after reading every guessed word. -/
noncomputable def branches (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel : ℕ)
    (out : TeamOpcode.Exit p r a) (vs : List (Word w)) (s : Supply) : Option (List Bool) :=
  match out with
  | .native (.choose ..) => some [s 0]
  | .call j .. =>
    let M := lib j
    (readPrivate (trackTable M.alphabet M.table) fuel M.start (M.initial vs) s).map Prod.fst
  | _ => some []

/-- Number of old-word guesses required by a fetched action. -/
def probes : TeamTranscript.Action (Word w) → ℕ
  | .ordinary none => 0
  | .ordinary (some _) => 1
  | .burst _ q => q

/-- A generated event and its successor architectural state. -/
structure Next (w p r : ℕ) where
  /-- Full external action, claimed previous words, native choices and returned sign. -/
  event : TeamRAM.Event w
  /-- Architectural continuation selected by this instruction. -/
  state : TeamOpcode.State w p r

/-- Concatenate the processor's word-guess choices and the instruction's native choices. -/
def Next.bits (z : Next w p r) := TeamBurstProbe.choices z.event.old ++ z.event.choices

/-- Decode the actual signed RAM event on a branch supply. The cap and address range
are checked before any guess. Native halts and invalid instructions have no event. -/
noncomputable def generate (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel cap : ℕ)
    (bank : PrivateRAM.LogConfig w p r) (out : TeamOpcode.Exit p r a) (s : Supply) : Option (Next w p r) := do
  let i := out.action (macros lib fuel) bank
  let act ← i.action
  guard (act.extra ≤ cap)
  let vs := readWords w (probes act) s
  let bs ← branches lib fuel out vs (drop s (probes act * w))
  let (next, sign) ← i.advance bs vs
  return ⟨⟨act, vs, bs, sign⟩, next⟩


/-- The external action fixes the number of old words of every enabled transition. -/
theorem old_length {S : Type*} {i : TeamRAM.Instr w S} {act bs vs t sg}
    (action : i.action = some act) (adv : i.advance bs vs = some (t, sg)) :
    vs.length = probes act := by
  cases i with
  | accept | reject => contradiction
  | localStep | choose | load | store =>
    obtain rfl := Option.some.inj action
    rcases vs with _ | ⟨v, _ | ⟨u,vs⟩⟩ <;> rcases bs with _ | ⟨b, _ | ⟨c,bs⟩⟩ <;>
      first | rfl | contradiction
  | call addr q run next =>
    by_cases h : addr.val+q ≤ 2^w
    · obtain rfl : TeamTranscript.Action.burst addr.val q = act := by simpa [TeamRAM.Instr.action,h] using action
      by_contra hq
      change vs.length ≠ q at hq
      simp [TeamRAM.Instr.advance, hq] at adv
    · simp [TeamRAM.Instr.action,h] at action

private theorem private_branches_iff (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel : ℕ)
    (j : Fin a) (addr len : Fin r) (pc : Fin p) (vs : List (Word w)) (s : Supply) (bs : List Bool) :
    branches lib fuel (.call j addr len pc) vs s = some bs ↔
      (∃ sign, (lib j).eval fuel vs bs = some sign) ∧ Prefix s bs := by
  change ((readPrivate _ _ _ _ _).map Prod.fst = some _) ↔ _
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨cs,out,u⟩, hr, rfl⟩
    obtain ⟨he,hp⟩ := (readPrivate_iff ..).mp hr
    exact ⟨⟨TeamPrivateCall.sign out, by simp [TeamSite.Macro.eval,he]⟩,hp⟩
  · rintro ⟨⟨sign, he⟩, hp⟩
    obtain ⟨⟨out,u⟩,hr,_⟩ := Option.map_eq_some_iff.mp he
    exact ⟨(bs,out,u), (readPrivate_iff ..).mpr ⟨hr,hp⟩,rfl⟩

private theorem branches_prefix (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel : ℕ)
    (out : TeamOpcode.Exit p r a) (vs : List (Word w)) (s : Supply) (bs : List Bool)
    (h : branches lib fuel out vs s = some bs) : Prefix s bs := by
  cases out with
  | sign => obtain rfl := Option.some.inj h; rfl
  | call j addr len pc => exact ((private_branches_iff ..).mp h).2
  | native cb =>
    cases cb <;> obtain rfl := Option.some.inj h <;> rfl

private theorem branches_of_advance (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel : ℕ)
    (bank : PrivateRAM.LogConfig w p r) (out : TeamOpcode.Exit p r a) (vs : List (Word w))
    (s : Supply) (bs : List Bool) {t sg}
    (ha : (out.action (macros lib fuel) bank).advance bs vs = some (t,sg))
    (hp : Prefix s bs) : branches lib fuel out vs s = some bs := by
  cases out with
  | call j addr len pc =>
    apply (private_branches_iff ..).mpr
    change (if vs.length = _ then ((lib j).eval fuel vs bs).map _ else none) = some (t,sg) at ha
    split at ha
    · obtain ⟨z,he,_⟩ := Option.map_eq_some_iff.mp ha
      exact ⟨⟨z,he⟩,hp⟩
    · contradiction
  | sign =>
    cases bs <;> first | rfl | contradiction
  | native cb =>
    cases cb with
    | choose =>
      rcases bs with _ | ⟨b, _ | ⟨c,bs⟩⟩
      · contradiction
      · change some [s 0] = some [b]
        rw [(prefix_cons_iff ..).mp hp |>.1]
      · contradiction
    | next | read | write | accept | reject | returnState =>
      cases bs <;> first | rfl | contradiction

/-- A successful event follows the fetched transition and the exact physical choice
prefix. Conversely each event with those properties is the decoder's unique result. -/
theorem generate_iff (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel cap : ℕ)
    (bank : PrivateRAM.LogConfig w p r) (out : TeamOpcode.Exit p r a) (s : Supply) (z : Next w p r) :
    generate lib fuel cap bank out s = some z ↔
      (out.action (macros lib fuel) bank).action = some z.event.action ∧
      (out.action (macros lib fuel) bank).advance z.event.choices z.event.old = some (z.state,z.event.sign) ∧
      z.event.action.extra ≤ cap ∧ Prefix s z.bits := by
  constructor
  · intro hg
    simp only [generate, bind, Option.bind_eq_some_iff] at hg
    obtain ⟨act,ha,u,guardOk,bs,hb,⟨t,sg⟩,hn,hz⟩ := hg
    have hc : act.extra ≤ cap := by by_contra h; simp [h] at guardOk
    obtain rfl := Option.some.inj hz
    refine ⟨ha,hn,hc,(prefix_append ..).mpr ⟨readWords_prefix ..,?_⟩⟩
    simpa only [choices_length, readWords_length] using branches_prefix lib fuel out _ _ bs hb
  · rintro ⟨ha,hn,hc,hp⟩
    obtain ⟨hw,hb⟩ := (prefix_append ..).mp hp
    have hl := old_length ha hn
    have hv : readWords w (probes z.event.action) s = z.event.old := hl ▸ readWords_eq s z.event.old hw
    have hb' := branches_of_advance lib fuel bank out z.event.old
      (drop s (probes z.event.action * w)) z.event.choices hn (by simpa only [choices_length, hl] using hb)
    rcases z with ⟨⟨act,vs,bs,sg⟩,t⟩
    simp only at ha hn hc hv hb'
    simp [generate, ha, hc, hv, hb', hn]

/-- Any locally valid event within the burst cap can be replayed with its own finite
choice list as a prefix; the extension contributes no extra choices. -/
theorem generate_extend (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel cap : ℕ)
    (bank : PrivateRAM.LogConfig w p r) (out : TeamOpcode.Exit p r a) (z : Next w p r)
    (act : (out.action (macros lib fuel) bank).action = some z.event.action)
    (adv : (out.action (macros lib fuel) bank).advance z.event.choices z.event.old = some (z.state,z.event.sign))
    (bounded : z.event.action.extra ≤ cap) :
    generate lib fuel cap bank out (extend z.bits) = some z :=
  (generate_iff ..).mpr ⟨act,adv,bounded,prefix_extend _⟩


/-- For an admissibly clocked private machine, a call produces an event on every
supply exactly when both its size and its address interval pass the physical checks. -/
theorem call_isSome_iff (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel cap : ℕ)
    (bank : PrivateRAM.LogConfig w p r) (j : Fin a) (addr len : Fin r) (pc : Fin p) (s : Supply)
    (bound : (bank.reg len).val ≤ cap → (bank.reg addr).val + (bank.reg len).val ≤ 2^w →
      (lib j).bounded fuel (readWords w (bank.reg len).val s)) :
    (generate lib fuel cap bank (.call j addr len pc) s).isSome ↔
      (bank.reg len).val ≤ cap ∧ (bank.reg addr).val + (bank.reg len).val ≤ 2^w := by
  let q := (bank.reg len).val
  let x := (bank.reg addr).val
  let vs := readWords w q s
  let rest := drop s (q*w)
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨ha,_,hc,_⟩ := (generate_iff ..).mp hz
    change (if x+q ≤ 2^w then some (.burst x q) else none) = some z.event.action at ha
    split at ha
    · rename_i valid
      rw [← Option.some.inj ha] at hc
      exact ⟨hc,valid⟩
    · contradiction
  · rintro ⟨hq,hx⟩
    obtain ⟨b,n,_,_,out,u,_,he⟩ := (lib j).prefix_run vs (bound hq hx) rest
    let bs := takeBits rest b
    let sg := TeamPrivateCall.sign out
    let event : TeamRAM.Event w := ⟨.burst x q,vs,bs,sg⟩
    refine ⟨⟨event, ⟨pc, bank.reg⟩⟩,(generate_iff ..).mpr ⟨?_,?_,hq,?_⟩⟩
    · change (if x+q ≤ 2^w then some (TeamTranscript.Action.burst (Word := Word w) x q) else none) = some (.burst x q)
      exact ite_eq_left hx
    · change (if vs.length = q then ((lib j).eval fuel vs bs).map _ else none) = _
      simp only [show vs.length = q from readWords_length .., ↓reduceIte]
      rw [show (lib j).eval fuel vs bs = some sg from he]; rfl
    · apply (prefix_append ..).mpr
      refine ⟨readWords_prefix ..,?_⟩
      change Prefix (drop s (TeamBurstProbe.choices vs).length) bs
      simp only [Prefix, bs, prefix_length, choices_length, vs, readWords_length, rest]

/-- An ordinary instruction produces an event precisely when it admits an external action;
invalid and terminal callbacks consume no event choices. -/
theorem native_isSome_iff (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel cap : ℕ)
    (bank : PrivateRAM.LogConfig w p r) (cb : ISA.Callback p r) (s : Supply) :
    (generate lib fuel cap bank (.native cb) s).isSome ↔
      ((TeamOpcode.Exit.native cb).action (macros lib fuel) bank).action.isSome := by
  cases cb <;> simp [generate, TeamOpcode.Exit.action, TeamOpcode.nativeAction, ISA.Callback.action,
    TeamRAM.Instr.action, TeamRAM.Instr.advance, TeamTranscript.Action.extra, probes, readWords, branches]

/-- Any reachable clocked macro gets an event whenever the fetched action exists and
its extra charge fits the cap. The test applies equally to every supplied choice stream. -/
theorem generate_isSome_iff (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel cap : ℕ)
    (bank : PrivateRAM.LogConfig w p r) (out : TeamOpcode.Exit p r a) (s : Supply)
    (bound : ∀ j vs, vs.length ≤ cap → (lib j).bounded fuel (vs : List (Word w))) :
    (generate lib fuel cap bank out s).isSome ↔
      ∃ act, (out.action (macros lib fuel) bank).action = some act ∧ act.extra ≤ cap := by
  cases out with
  | call j addr len pc =>
    rw [call_isSome_iff lib fuel cap bank j addr len pc s (fun h _ => bound _ _ (by simpa using h))]
    by_cases h : (bank.reg addr).val + (bank.reg len).val ≤ 2^w <;>
      simp [TeamOpcode.Exit.action, TeamRAM.Instr.action, TeamTranscript.Action.extra,h]
  | sign =>
    simp [generate, TeamOpcode.Exit.action, TeamRAM.Instr.action, TeamRAM.Instr.advance,
      TeamTranscript.Action.extra, probes, readWords, branches]
  | native cb =>
    rw [native_isSome_iff]
    cases cb <;> simp [TeamOpcode.Exit.action, TeamOpcode.nativeAction, ISA.Callback.action,
      TeamRAM.Instr.action, TeamTranscript.Action.extra]

end TeamSiteEvents

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamSiteWitness
section
/-! # Recovering the unique finite choice prefix from a physical terminal witness

The RAM can be followed on any infinite branch supply. The deterministic replay
of a finite site witness is unaffected by appending unused choices. Two terminal
witnesses which start on prefixes of the same supply therefore have exactly the
same consumed bits, physical time, control and final stacks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteWitness

open VPVNP.RAMTape TeamPrivateFragment TeamSiteChoices TeamSiteEvents
open TeamContraction.Replay (terminal_unique)

variable {K Q : Type} [DecidableEq K]

/-- Extending a choice list changes neither the instruction sequence nor any stack,
and the added bits all survive into the returned suffix. -/
theorem append_choices {C : StackCode K Q} {n q choices s t rest out}
    (h : StackRuns (replay C) n (q,choices) s (t,rest) out) (xs : List Bool) :
    StackRuns (replay C) n (q,choices++xs) s (t,rest++xs) out := by
  let labels (z : Q × List Bool) := (z.1, z.2++xs)
  have lifted := h.lift id Function.injective_id labels s (target := replay C) (by
    rintro ⟨q,bs⟩ hc
    rw [replay, replay]
    cases row : C q with
    | choose l r =>
      cases bs with
      | nil => simp [replay,row] at hc
      | cons b tail => simp only [labels,List.cons_append,StackOp.rename]
    | _ => simp [labels,StackOp.rename,Function.comp_def])
  have eq (v : Stacks K) : installStacks id s v = v := funext fun u => installStacks_at Function.injective_id ..
  simpa only [labels,eq] using lifted

private theorem extension (u : Supply) (xs : List Bool) (hp : Prefix u xs) {n : ℕ} (hn : xs.length ≤ n) :
    xs ++ takeBits (drop u xs.length) (n-xs.length) = takeBits u n := by
  rw [← show takeBits u xs.length = xs from hp, prefix_length, ← prefix_add]
  congr 1; omega

/-- Successful or rejecting genuine halts reached on one infinite choice supply consume
the same finite prefix. The outputs, actual elapsed time and entire banks agree. -/
theorem prefix_unique {C : StackCode K Q} (supply : Supply) {x y : List Bool}
    (hx : Prefix supply x) (hy : Prefix supply y) {q s q₁ s₁ q₂ s₂ m n a b}
    (rx : StackRuns (replay C) m (q,x) s (q₁,[]) s₁)
    (ry : StackRuns (replay C) n (q,y) s (q₂,[]) s₂) (h₁ : C q₁ = .halt a) (h₂ : C q₂ = .halt b) :
    x = y ∧ m = n ∧ q₁ = q₂ ∧ s₁ = s₂ := by
  let N := max x.length y.length
  let xx := takeBits (drop supply x.length) (N-x.length)
  let yy := takeBits (drop supply y.length) (N-y.length)
  have one := append_choices rx xx
  have two := append_choices ry yy
  rw [show x++xx = takeBits supply N from extension supply x hx (le_max_left ..)] at one
  rw [show y++yy = takeBits supply N from extension supply y hy (le_max_right ..)] at two
  have halt₁ : replay C (q₁, []++xx) = .halt a := by simp [replay, h₁, StackOp.rename]
  have halt₂ : replay C (q₂, []++yy) = .halt b := by simp [replay, h₂, StackOp.rename]
  obtain ⟨time, labels, bank⟩ := terminal_unique one two halt₁ halt₂
  obtain ⟨controls,suffix⟩ := Prod.mk.inj labels
  have hl := congrArg List.length suffix
  simp only [List.nil_append,xx,yy,prefix_length] at hl
  have len : x.length = y.length := by have h := le_max_left x.length y.length; have h' := le_max_right x.length y.length; dsimp [N] at hl; omega
  exact ⟨hx.symm.trans (len ▸ hy), time, controls, bank⟩

end TeamSiteWitness

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0236x0
section


-- SOURCE OAI.Computability.BorderVNP.RoutingISACompactNative
section
/-!
# The private multitape call on compact cell arguments

An installed routine receives precisely the fixed-width bits read by the burst.
Its finite table decodes their framing, runs the sparse generator, reverses its
output and executes the signed cell checks. The length parameter supplies the
published private clock. A malformed or overlong call contributes no extra path.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactMachine

open CellMacro.Generator VPVNP.BurstRAM TeamPrivateTape

/-- The real preparation machine uses the framed-input decoder before the fixed generator. -/
def frontend (generate : Fragment IO) : Fragment IO :=
  prepare (CompactFrame.decode IO.env IO.row) generate

/-- Total stack-clock allowance before simulating with two native transitions per step. -/
def stackClock (n : ℕ) := n^25 / 2

/-- Inclusive private transition limit, with a final fuel tick for observing halt. -/
def nativeClock (n : ℕ) := n^25+1

/-- Successful replay performs at most the paper's stated number of transitions. -/
theorem time_le_of_lt_nativeClock {n t : ℕ} (h : t < nativeClock n) : t ≤ n^25 := Nat.le_of_lt_succ h

/-- The fixed set of tape heads, including generator work stacks. -/
abbrev tapeCount (generate : Fragment IO) := Fintype.card (IO ⊕ (frontend generate).Scratch)

/-- Physical tape numbering of the finite private implementation. -/
noncomputable def tapePorts (generate : Fragment IO) := Fintype.equivFin (IO ⊕ (frontend generate).Scratch)

/-- Finite symbol-level tape table for the complete compact-input machine. -/
noncomputable def tapeTable (generate : Fragment IO) :=
  CellMacro.StackTape.table (tapePorts generate) (program (frontend generate)) (negative (frontend generate))

/-- Initial control of the compiled private routine. -/
def entry (generate : Fragment IO) : CellMacro.StackTape.Control (Label (frontend generate)) (tapeCount generate) :=
  .ready (.inl (frontend generate).body.body.entry)

/-- The runtime bit planes receive the actual concatenation of the burst's little-endian words. -/
noncomputable def inputTracks {w : ℕ} (generate : Fragment IO) (words : List (Word w)) :=
  tracks CellDispatch.PrivateCell.alphabet (input none some (tapePorts generate (.inl .env))
    (TeamPrivateCall.inputBits words))

/-- Clocked replay on the actual private guesses, on the selected signed tape table. -/
noncomputable def execute {w : ℕ} (generate : Fragment IO) (n : ℕ) (words : List (Word w))
    (bits : List Bool) : Option TeamRAM.Sign :=
  (TeamPrivateCall.evaluate (trackTable CellDispatch.PrivateCell.alphabet (tapeTable generate))
    (nativeClock n) (entry generate) (inputTracks generate words) bits).map
    (fun p => TeamPrivateCall.sign p.1)

/-- Install the compact, clocked private cell machine at the directory dispatch entry point. -/
noncomputable def install {w : ℕ} (generate : Fragment IO) (n : ℕ)
    (routines : TeamOpcode.Macros w 8) : TeamOpcode.Macros w 8 :=
  Function.update routines 0 (execute generate n)

private theorem extend_stops {Q : Type} {k : ℕ} (P : Table Q k)
    {fuel more : ℕ} {q : Q} {t : Fin k → Track} (h : TeamPrivateValue.Stops P fuel q t)
    (le : fuel ≤ more) : TeamPrivateValue.Stops P more q t ∧ paths P more q t = paths P fuel q t := by
  induction fuel generalizing more q t with
  | zero => exact h.elim
  | succ f ih =>
    cases more with
    | zero => omega
    | succ g =>
      have fg : f ≤ g := Nat.le_of_succ_le_succ le
      cases op : P q (heads t) with
      | halt a b => simp [TeamPrivateValue.Stops,paths,op]
      | one c =>
        have h' := ih (q := c.next) (t := c.apply t) (by simpa only [TeamPrivateValue.Stops,op] using h) fg
        simpa only [TeamPrivateValue.Stops,paths,op] using h'
      | two l r =>
        obtain ⟨hl,hr⟩ : TeamPrivateValue.Stops P f l.next (l.apply t) ∧ TeamPrivateValue.Stops P f r.next (r.apply t) :=
          by simpa only [TeamPrivateValue.Stops,op] using h
        obtain ⟨sl,vl⟩ := ih hl fg
        obtain ⟨sr,vr⟩ := ih hr fg
        simp only [TeamPrivateValue.Stops,paths,op,sl,sr,vl,vr,and_self]

/-- Native signed evaluation of a packed sparse descriptor. The decoder's budget
depends only on the words read from the burst. Generator work, the private reverse
sweep and the signed instruction stream are charged against the native clock. -/
theorem packed_value {w : ℕ} (generate : Fragment IO) (n : ℕ) (hw : 0 < w)
    (payload : List Bool) (ops : List CellMacro.Op) {genCost : ℕ}
    (expand : generate.Runs genCost (io payload [] []) (io [] [] (CellMacro.stream ops).reverse))
    (time : 2 * (3*((CompactFrame.pack w payload).length*w) + genCost +
      (2*(CellMacro.stream ops).length+1) + CellMacro.budget ops) ≤ n^25) :
    let table := trackTable CellDispatch.PrivateCell.alphabet (tapeTable generate)
    let startTracks := inputTracks generate (CompactFrame.pack w payload)
    TeamPrivateValue.Stops table (nativeClock n) (entry generate) startTracks ∧
      paths table (nativeClock n) (entry generate) startTracks = CellMacro.value ops ⟨true,false⟩ [] := by
  let words := CompactFrame.pack w payload
  let wire := TeamPrivateCall.inputBits words
  let prep := frontend generate
  obtain ⟨a,ha,parsed⟩ := CompactFrame.decode_packed (src := IO.env) (dst := IO.row) (by decide) hw payload
    (io [] wire []) rfl rfl
  have image : Function.update (Function.update (io [] wire []) IO.env []) IO.row payload = io payload [] [] := by
    funext i; cases i <;> simp [io]
  rw [image] at parsed
  have r := prefix_run (CompactFrame.decode IO.env IO.row) generate parsed expand
  have lim : a + (genCost + (2*(CellMacro.stream ops).length+1)) + CellMacro.budget ops ≤ stackClock n := by
    unfold stackClock
    omega
  have stack := stack_value prep wire ops r lim
  let nativeInput := input (none : Option Bool) some (tapePorts generate (.inl .env)) wire
  have bank : CellMacro.StackTape.values (tapePorts generate) nativeInput = prep.bank (io [] wire []) := by
    rw [CellMacro.StackTape.values_input]
    funext p
    cases p with
    | inl i => cases i <;> simp [Fragment.bank,io]
    | inr j => simp [Fragment.bank]
  have sim := CellMacro.StackTape.simulation (tapePorts generate) (program prep) (negative prep)
    (stackClock n) (.inl prep.body.body.entry) nativeInput
  rw [bank] at sim
  have small := (TeamPrivateValue.track_stops_iff CellDispatch.PrivateCell.alphabet (tapeTable generate) _ (entry generate) nativeInput).2 (sim.1.2 stack.1)
  have extend := extend_stops _ small (show 2*stackClock n ≤ nativeClock n from (Nat.mul_div_le ..).trans (Nat.le_succ _))
  exact ⟨extend.1, extend.2.trans ((track_paths CellDispatch.PrivateCell.alphabet (tapeTable generate) _ (entry generate) nativeInput).trans
      (sim.2.trans stack.2))⟩

end RoutingISA.CompactMachine

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACompactDirectory
section
/-!
# Compact private computations in the signed directory contraction

The finite family of traces below is exactly the family accepted by the emitted
instruction table. On canonically packed cell descriptors the total signed multiplicity
of these traces equals the product of the local cell values.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactMachine

open CellMacro.Generator VPVNP.BurstRAM TeamPrivateTape CellDispatch

/-- Distinct clocked native outcomes of the full decoder, generator and interpreter. -/
noncomputable def choices {w : ℕ} (gen : Fragment IO) (n : ℕ) (words : List (Word w)) :
    Finset Outcome :=
  TeamPrivateCall.outcomes (trackTable PrivateCell.alphabet (tapeTable gen)) (nativeClock n)
    (entry gen) (inputTracks gen words)

/-- Membership is exact replay of the chosen private path by the installed macro. -/
theorem mem_choices {w : ℕ} (gen : Fragment IO) (n : ℕ) (routines : TeamOpcode.Macros w 8)
    (words : List (Word w)) (o : Outcome) :
    o ∈ choices gen n words ↔ install gen n routines 0 words o.1 = some o.2 := by
  rw [install, Function.update_self]
  exact TeamPrivateCall.mem_outcomes_iff ..

/-- The local signed multiplicity uses only the compact burst and equals its generated
private instruction value. No expanded instruction stream is supplied in the burst. -/
theorem sum_choices_packed {w : ℕ} (gen : Fragment IO) (n : ℕ) (hw : 0 < w)
    (payload : List Bool) (ops : List CellMacro.Op) {cost : ℕ}
    (compiled : gen.Runs cost (io payload [] []) (io [] [] (CellMacro.stream ops).reverse))
    (time : 2*(3*((CompactFrame.pack w payload).length*w)+cost+
      (2*(CellMacro.stream ops).length+1)+CellMacro.budget ops) ≤ n^25) :
    ∑ o ∈ choices gen n (CompactFrame.pack w payload), o.2.value = CellMacro.value ops ⟨true,false⟩ [] :=
  (TeamPrivateCall.sum_outcomes ..).trans (packed_value gen n hw payload ops compiled time).2

/-- Actual private argument layout, signed generator computation and legal machine budgets
for all cells belonging to this team. -/
structure PackedRows {w : ℕ} (f : Frame) (m : Memory w) (gen : Fragment IO) (n : ℕ)
    (payload : ℕ → List Bool) (ops : ℕ → List CellMacro.Op) : Prop where
  /-- The word width is positive. -/
  width : 0 < w
  /-- The burst of each owned row is contained in the RAM address space. -/
  span : ∀ i < f.count, (m (f.address i)).val = f.team →
    (m (f.address i+1)).val + (m (f.address i+2)).val ≤ 2^w
  /-- Each owned cell obeys the square-root cap on argument words. -/
  cap : ∀ i < f.count, (m (f.address i)).val = f.team →
    (m (f.address i+2)).val ≤ TeamScales.width n (1/2)
  /-- The live words fetched by the opcode are the canonical compact encoding. -/
  words : ∀ i < f.count, (m (f.address i)).val = f.team →
    TeamRAM.previous m (f.burst m i) = CompactFrame.pack w (payload i)
  /-- The fixed generator returns the complete instruction stream privately within its allowance. -/
  generate : ∀ i < f.count, (m (f.address i)).val = f.team → ∃ t,
    gen.Runs t (io (payload i) [] []) (io [] [] (CellMacro.stream (ops i)).reverse) ∧
    2*(3*((CompactFrame.pack w (payload i)).length*w)+t+
      (2*(CellMacro.stream (ops i)).length+1)+CellMacro.budget (ops i)) ≤ n^25

/-- The declared finite histories consist exactly of the accepting physical executions
using this compact multitape routine at directory entry zero. -/
theorem mem_native_histories {w : ℕ} (gen : Fragment IO) (n : ℕ) (routines : TeamOpcode.Macros w 8)
    {pub : Arg → Word w} {m : Memory w} {s : Bank w} (frameFit : (pub 0).val+15 < 2^w)
    (room : (Frame.ofMemory pub m).base+3*(Frame.ofMemory pub m).count ≤ 2^w)
    (es : List (TeamRAM.Event w)) :
    es ∈ (Frame.ofMemory pub m).histories pub m (choices gen n) ↔
      TeamRAM.execute (callOwnedCells.program.fetch pub (install gen n routines)) ⟨0,s⟩ m
        (es.map TeamRAM.Event.choices) = some es :=
  Frame.mem_histories (mem_choices gen n routines) frameFit room es

/-- Signed sum over all physically distinct directory histories, with every internal
private choice counted once and each unowned cell skipped. -/
theorem sum_directory {w : ℕ} {f : Frame} {m : Memory w} (pub : Arg → Word w)
    (gen : Fragment IO) (n : ℕ) {payload : ℕ → List Bool} {ops : ℕ → List CellMacro.Op}
    (rows : PackedRows f m gen n payload ops) :
    ∑ es ∈ f.histories pub m (choices gen n), (es.map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod =
      ((f.ownedRows m 0 f.count).map (fun i => CellMacro.value (ops i) ⟨true,false⟩ [])).prod := by
  let routines : TeamOpcode.Macros w 8 := fun _ _ _ => none
  rw [Frame.sum_histories (mem_choices gen n routines)]
  let value (i : ℕ) := CellMacro.value (ops i) ⟨true,false⟩ []
  have row (i : ℕ) (hi : i < f.count) :
      ∑ x ∈ f.rowOptions m (choices gen n) i, outcomeValue x =
        if (m (f.address i)).val = f.team then value i else 1 := by
    by_cases own : (m (f.address i)).val = f.team
    · obtain ⟨t,compiled,time⟩ := rows.generate i hi own
      simp only [Frame.rowOptions,own,ite_true, rows.span i hi own, Finset.sum_map, rows.words i hi own]
      exact sum_choices_packed gen n rows.width (payload i) (ops i) compiled time
    · simp [Frame.rowOptions,own,outcomeValue]
  have product (l : List ℕ) (h : ∀ i ∈ l, i < f.count) :
      (l.map (fun i => ∑ x ∈ f.rowOptions m (choices gen n) i, outcomeValue x)).prod =
      ((l.filter (fun i => decide ((m (f.address i)).val = f.team))).map value).prod := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, row i (h i List.mem_cons_self), ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]
      by_cases own : (m (f.address i)).val = f.team <;> simp [own]
  exact product (List.range' 0 f.count) (by simp)

end RoutingISA.CompactMachine

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACompactPath
section
/-!
# Replayable paths of the compact directory machine

An owner supplies the actual words of its directory burst. A result for those
words and a fixed choice string identifies one concrete path of the private
two-tape compiler, including its native time and final tapes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactMachine

open CellMacro.Generator CellDispatch TeamPrivateTape VPVNP.BurstRAM

variable {w : ℕ}

/-- A path of the private compiler on the tape dimensions of the installed generator. -/
abbrev CompilerPath (generate : Fragment IO) (w : ℕ) :=
  TeamPrivateClock.Path (CellMacro.StackTape.Control (Label (frontend generate)) (tapeCount generate))
    (Option Bool) (tapeCount generate) PrivateCell.symbolWidth w

/-- Exact machine, input and output fields required of a clocked path on a compact burst. -/
structure PathSpec (generate : Fragment IO) (n : ℕ) (words : List (Word w))
    (bits : List Bool) (s : TeamRAM.Sign) (p : CompilerPath generate w) : Prop where
  /-- The private tape symbols have the fixed blank/bit representation. -/
  alphabet : p.alphabet = PrivateCell.alphabet
  /-- Input words are loaded as binary digits. -/
  digit : p.digit = some
  /-- The decoder starts with the burst in the environment stack. -/
  inputTape : p.inputTape = tapePorts generate (.inl .env)
  /-- The fixed program contains the decoder, generator and signed evaluator. -/
  table : p.table = tapeTable generate
  /-- The first instruction enters the decoder. -/
  start : p.start = entry generate
  /-- The path is loaded from the live burst. -/
  inputWords : p.words = words
  /-- The run consumes the complete private choice string. -/
  choices : p.choices = bits
  /-- Rejecting halts have sign zero. -/
  sign : TeamPrivateCall.sign p.sign = s
  /-- One native clock tick remains for the final halt check. -/
  within : p.time < nativeClock n

private theorem spec_unique {generate : Fragment IO} {n words bits s}
    {a b : CompilerPath generate w} (ha : PathSpec generate n words bits s a)
    (hb : PathSpec generate n words bits s b) : a = b := by
  cases a with
  | mk aa ad ai atb ast aw an ab az au ar =>
    cases b with
    | mk ba bd bi btb bst bw bn bb bz bu br =>
      obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,_,_⟩ := ha
      obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,_,_⟩ := hb
      obtain ⟨rfl,rfl,rfl⟩ := CellDispatch.unique_run ar br
      rfl

/-- The machine returns a sign exactly when there is a unique replayable physical
path on the supplied burst, within the installed native clock. -/
theorem execute_iff_unique_path (generate : Fragment IO) (n : ℕ) (words : List (Word w))
    (bits : List Bool) (s : TeamRAM.Sign) :
    execute generate n words bits = some s ↔
      ∃! p : CompilerPath generate w, PathSpec generate n words bits s p := by
  constructor
  · intro result
    unfold execute at result
    cases ev : TeamPrivateCall.evaluate (trackTable PrivateCell.alphabet (tapeTable generate))
        (nativeClock n) (entry generate) (inputTracks generate words) bits with
    | none => simp [ev] at result
    | some o =>
      obtain ⟨z, u⟩ := o
      have hs : TeamPrivateCall.sign z = s := by simpa only [ev, Option.map_some, Option.some.injEq] using result
      obtain ⟨t, ht, r⟩ := TeamPrivateCall.evaluate_spec ev
      let p : CompilerPath generate w :=
        ⟨PrivateCell.alphabet, some, tapePorts generate (.inl .env), tapeTable generate, entry generate,
          words, t, bits, z, u, r⟩
      have h : PathSpec generate n words bits s p := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,hs,ht⟩
      exact ⟨p,h,fun q hq => spec_unique hq h⟩
  · rintro ⟨p,h,_⟩
    have run := p.run
    rw [h.alphabet, h.digit, h.inputTape, h.table, h.start, h.inputWords, h.choices] at run
    have ev := TeamPrivateCall.evaluate_of_run run h.within
    change TeamPrivateCall.evaluate _ _ _ (inputTracks generate words) bits = some _ at ev
    simp only [execute, ev, Option.map_some, h.sign]

/-- Admission of an owned directory result requires its address interval to fit and
determines a unique clocked path on the actual words at that address. -/
theorem valid_owner_iff_unique_path (generate : Fragment IO) (n : ℕ) (f : Frame)
    (m : Memory w) (routines : TeamOpcode.Macros w 8) (i : ℕ)
    (owner : (m (f.address i)).val = f.team) (o : Outcome) :
    f.Valid m (install generate n routines) i (some o) ↔
      (m (f.address i + 1)).val + (m (f.address i + 2)).val ≤ 2^w ∧
        ∃! p : CompilerPath generate w,
          PathSpec generate n (TeamRAM.previous m (f.burst m i)) o.1 o.2 p := by
  simp [Frame.Valid, owner, install, execute_iff_unique_path]

/-- Compiling a fitting burst uses at most a machine-dependent multiple of the
published twenty-fifth-power bound in elementary stack instructions. -/
theorem PathSpec.cost_le {generate : Fragment IO} {n words bits s}
    {p : CompilerPath generate w} (h : PathSpec generate n words bits s p)
    (hn : 1 ≤ n) (hw : w ≤ n) (hwords : words.length ≤ TeamScales.width n (1/2)) :
    p.cost ≤ TeamPrivateClock.coefficient (tapeCount generate) PrivateCell.symbolWidth * n^25 :=
  p.cost_le hn hw (h.inputWords ▸ hwords) (time_le_of_lt_nativeClock h.within)

end RoutingISA.CompactMachine

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeSiteMacro
section
/-! # Installing the actual finite cell translator in the signed processor library

The same fixed control, alphabet, input tape, transition table and entry determine
both the site's literal macro and the compact word-RAM call. The clock remains a
runtime parameter. On every certified packed row the physical symbol machine halts
on all branches within that clock.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactMachine

open VPVNP.BurstRAM CellMacro.Generator CellDispatch TeamPrivateTape

/-- Finite control of the private machine running the fixed compact cell generator. -/
abbrev SiteControl (gen : Fragment IO) := CellMacro.StackTape.Control (Label (frontend gen)) (tapeCount gen)

/-- The literal finite-alphabet, multitape private routine in the format consumed
by the signed universal processor. Its architecture does not depend on input length. -/
noncomputable def siteMacro (gen : Fragment IO) :
    TeamSite.Macro (SiteControl gen) (Option Bool) (tapeCount gen) PrivateCell.symbolWidth where
  alphabet := PrivateCell.alphabet
  digit := some
  inputTape := tapePorts gen (.inl .env)
  table := tapeTable gen
  start := entry gen

/-- In the signed evaluator only routine zero is fetched. All eight physical routine
slots may therefore contain the same fixed finite machine. -/
noncomputable def siteLibrary (gen : Fragment IO) :
    Fin 8 → TeamSite.Macro (SiteControl gen) (Option Bool) (tapeCount gen) PrivateCell.symbolWidth := fun _ => siteMacro gen

/-- The complete true burst input to the physical routine, for all word strings. -/
theorem siteMacro_initial {w : ℕ} (gen : Fragment IO) (words : List (Word w)) :
    (siteMacro gen).initial words = inputTracks gen words := rfl

/-- The native signed cell routine is exactly the literal site's evaluator at the
same fuel, including errors, rejected packets and unused choices. -/
theorem siteMacro_eval {w : ℕ} (gen : Fragment IO) (n : ℕ) (words : List (Word w)) (bits : List Bool) :
    (siteMacro gen).eval (nativeClock n) words bits = execute gen n words bits := rfl

/-- The genuine library read by the signed processor coincides at every instruction
slot with the installed compact macro evaluator. -/
theorem siteLibrary_installed {w : ℕ} (gen : Fragment IO) (n : ℕ) :
    TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n) =
      install gen n (TeamSiteEvents.macros (siteLibrary gen) (nativeClock n)) := by
  funext i
  by_cases h : i = 0
  · subst i
    rw [install,Function.update_self]
    rfl
  · rw [install,Function.update_of_ne h]

/-- Genuine packed private rows satisfy the physical site's all-branch stopping
predicate on the words fetched from that row, using its actual charged clock. -/
theorem siteMacro_bounded_row {w n : ℕ} (gen : Fragment IO) {f : Frame} {m : Memory w}
    {payload : ℕ → List Bool} {ops : ℕ → List CellMacro.Op} (rows : PackedRows f m gen n payload ops)
    {i : ℕ} (hi : i < f.count) (own : (m (f.address i)).val = f.team) :
    (siteMacro gen).bounded (nativeClock n) (TeamRAM.previous m (f.burst m i)) := by
  obtain ⟨t,r,time⟩ := rows.generate i hi own
  have stopped := (packed_value gen n rows.width (payload i) (ops i) r time).1
  rw [rows.words i hi own]
  exact (TeamPrivateValue.track_stops_iff _ _ _ _ _).mp stopped

end RoutingISA.CompactMachine

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACompactPacketSeed
section
/-! # Private initialization of the external values from a typed sparse packet

The actual external bits are kept in a private stack during translation of the
metadata. A fixed linear sweep prepares deterministic literal instructions for
the interpreter without transmitting those instructions on the burst.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactPacket

open CellMacro CellMacro.Generator VPVNP.RAMTape

/-- One additional private stack holds the typed packet and then the reversed boundary bits. -/
abbrev Port := IO ⊕ Unit

/-- State of the four exposed stacks during private packet preparation. -/
def bank (r e o spare : List Bool) : Stacks Port := Sum.elim (io r e o) (fun _ => spare)

/-- The bit stack decoded by the input loader. -/
abbrev row : Port := .inl .row
/-- Lexical environment or temporarily the translated command list. -/
abbrev env : Port := .inl .env
/-- The reversed stream under construction. -/
abbrev out : Port := .inl .out
/-- Temporary stack privately reused after translation. -/
abbrev scratch : Port := .inr ()

private theorem updateSpare (r e o z v : List Bool) : Function.update (bank r e o z) scratch v =
    bank r e o v := by funext k; cases k <;> simp [scratch,bank]
private theorem updateOut (r e o z v : List Bool) : Function.update (bank r e o z) out v =
    bank r e v z := by
  funext k; cases k with
  | inr u => simp [out,bank]
  | inl j => cases j <;> simp [out,bank,io]

def emitBit (b : Bool) := (Routine.push out false).followedBy (Routine.push out b)

/-- Emit the reverse binary stream for the remaining literal instructions, paying one pop
and two pushes per input bit. -/
def emitLiterals : FiniteRoutine Port := .ofRoutine
  (Routine.popLoop scratch (fun _ => true) (emitBit false) (emitBit true))

private theorem emitBit_run (b : Bool) (r e o z : List Bool) :
    (emitBit b).Runs 2 (bank r e o z) (bank r e (b::false::o) z) := by
  have h := Routine.runs_push out false (bank r e o z)
  rw [updateOut] at h
  have h' := Routine.runs_push out b (bank r e (false::o) z)
  rw [updateOut] at h'
  exact h.followedBy h'

private theorem emit_run (r e : List Bool) (z o : List Bool) :
    emitLiterals.Runs (3*z.length+1) (bank r e o z)
      (bank r e ((stream (z.map Op.literal)).reverse ++ o) []) := by
  induction z generalizing o with
  | nil => exact Routine.Runs.popLoop_empty scratch (fun _ => true) (emitBit false) (emitBit true) rfl
  | cons b z ih =>
    have h : (stream ((b::z).map Op.literal)).reverse ++ o =
        (stream (z.map Op.literal)).reverse ++ b::false::o := by
      simp [stream,Op.bits,List.append_assoc]
    rw [h,show 3*(b::z).length+1 = 1+2+(3*z.length+1) by simp; omega]
    apply Routine.Runs.popLoop_continue scratch (fun _ => true) (emitBit false) (emitBit true) (b := b) (hstack := rfl) (hrep := rfl) _ (ih _)
    rw [updateSpare]
    cases b <;> exact emitBit_run _ _ _ _ _

/-- Both source-order recovery and literal emission are local to the private machine. -/
def seed : Fragment Port := Fragment.plain
  ((VPVNP.EvaluatorRadixDivision.reverseOnto row scratch).followedBy emitLiterals)

/-- Seeding costs five private stack steps per real external bit plus two terminating pops. -/
theorem seed_run (ext description acc : List Bool) :
    seed.Runs (5*ext.length+2) (bank ext description acc [])
      (bank [] description ((stream (ext.reverse.map Op.literal)).reverse ++ acc) []) := by
  have rev := VPVNP.EvaluatorRadixDivision.reverseOnto_runs (src := row) (dst := scratch)
    (by decide) (bank ext description acc []) (bank [] description acc ext.reverse) rfl (by simp [bank,row,scratch,io])
    (by intro k a b; cases k with
        | inl j => cases j <;> simp_all [bank,row,io]
        | inr u => cases u; exact (b rfl).elim)
  have fill := emit_run [] description ext.reverse acc
  rw [List.length_reverse] at fill
  change (VPVNP.EvaluatorRadixDivision.reverseOnto row scratch).Runs (2*ext.length+1) _ _ at rev
  rw [show 5*ext.length+2 = (2*ext.length+1)+(3*ext.length+1) by omega]
  exact Fragment.runs_plain (rev.followedBy fill)

end RoutingISA.CompactPacket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketFinishCount
section
/-! # Computing a packed descriptor's burst length in fixed-width registers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open VPVNP.BurstRAM

private theorem length_pack_split {w : ℕ} (hw : 0 < w) (xs : List Bool) :
    (CompactFrame.pack w xs).length = xs.length / w + xs.length / w + 1 +
      (if xs.length % w < w - xs.length % w then 0 else 1) := by
  rw [CompactFrame.length_pack, show 2 * xs.length + 1 + w - 1 = xs.length + xs.length + w by omega,
    Nat.add_div_right _ hw]
  have rem := Nat.mod_lt xs.length hw
  by_cases carry : xs.length % w < w - xs.length % w
  · rw [ite_eq_left carry, Nat.add_div_eq_of_add_mod_lt (by omega : xs.length % w + xs.length % w < w)]
  · rw [ite_eq_right carry, Nat.add_div_eq_of_le_mod_add_mod (by omega : w ≤ xs.length % w + xs.length % w) hw]

/-- Count the framed words by doubling the quotient of the payload length and comparing
the remainder with its complement. The full framed bit length need never fit in a register. -/
def countBurst : Code := .block [.constant 1 1, .binary .div 15 4 2, .binary .mod 16 4 2,
  .binary .sub 17 2 16, .binary .add 15 15 15, .binary .add 15 15 1,
  .ifLt 16 17 .nop (.binary .add 15 15 1)]

/-- The native counter returns the packed length while preserving the burst base and memory.
Only the final length must fit, even if twice the original bit length overflows. -/
theorem countBurst_run {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    (s : Bank w) (m : Memory w) (payload : List Bool) (hw : 0 < w)
    (width : readings s 2 = w) (length : readings s 4 = payload.length)
    (fit : (CompactFrame.pack w payload).length < 2^w) :
    BoundedRun pub macros countBurst s m 9 (fun z =>
      z.reg 15 = (CompactFrame.pack w payload).length ∧ z.reg 5 = readings s 5 ∧ z.mem = readings m) := by
  rw [length_pack_split hw] at fit ⊢
  have one := Nat.one_lt_two_pow hw.ne'
  have rem := Nat.mod_lt payload.length hw
  by_cases carry : payload.length % w < w - payload.length % w <;>
    simp only [carry, ↓reduceIte, Nat.add_zero] at fit ⊢
  all_goals
    have safe : countBurst.fixedSafe w (readings pub) (.ofWords s m) := by
      simp (config := {decide := true}) [countBurst, Code.block, Code.fixedSafe, Code.fixedEval,
        Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp, NatState.ofWords, length, width, carry]
      omega
    apply (countBurst.runFixed pub macros s m safe).mono le_rfl
    rintro _ rfl
    simp (config := {decide := true}) [countBurst, Code.block, Code.fixedEval, Code.evalNat,
      addressOp, NatState.ofWords, length, width, carry]

end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI
end
end
end
