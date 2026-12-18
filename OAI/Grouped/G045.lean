module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Grouped.G037
public import OAI.Grouped.G015
public import OAI.Grouped.G029
public import OAI.Grouped.G034
public import OAI.Compact.P103
public import OAI.Grouped.G038
public import OAI.Grouped.G041
public import OAI.Grouped.G027
public import OAI.Grouped.G036
public import OAI.Compact.P064
public import OAI.Compact.P031
public import OAI.Grouped.G040
public import OAI.Fused.B0358
public import OAI.Grouped.G035
public import OAI.Grouped.G039

@[expose] public section

-- CLEAN MODULE OAI.Compact.P113
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedInheritedHookQuery
section


/-! # Batch lookup of matched block counts at immutable hook destinations

Every hook candidate uses its dynamic successor destination pointer. The
table keys are the stable seed-terminal site rows, and every lookup reads
the one multiplicity word of its owning seed. One sort/scan serves all rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedHook

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open InheritedProfile BankSite BankJoint ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped Classical

/-- One possible terminal hook per old cable, direction, and source/destination end. -/
abbrev Row (old D : ℕ) := Fin old × Fin D × Bool

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {S : Type} [Fintype S] {n old sites np C d h w : ℕ} (seed : S ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields (siteCapacity e sites n) (edgeCapacity e old n) np C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))

/-- The actual reserved successor edge row at the selected end of a matched band. -/
def candidate (r : Row old D) : Fin (edgeCapacity e old n) :=
  bandCandidate e n (if r.2.2 then 0 else 1) r.1 (some (r.2.1,true))

/-- Public destination-site key of an inserted terminal. -/
noncomputable def terminalIndex : S × (Fin D × Bool) ↪ Fin (2^d) where
  toFun t := F.sites (siteSlot e sites (seed t.1) (.inr (.inl t.2)))
  inj' := by
    rintro ⟨a,u⟩ ⟨b,v⟩ eqn
    have h := F.sites.injective eqn
    have h' := finProdFinEquiv.injective (Sum.inr.inj (finSumFinEquiv.injective h))
    exact Prod.ext (seed.injective (congrArg Prod.fst h'))
      (Sum.inl.inj (Sum.inr.inj ((Fintype.equivFin (TemplateSite e)).injective (congrArg Prod.snd h'))))

abbrev Input := σ ⊕ (S × Option (Fin e.count) × Fin w)

def table (t : S × (Fin D × Bool)) (j : Fin w) : Expr (Input (σ := σ) (S := S) e (w := w)) :=
  .input (.inr (t.1,none,j))

def query (r : Row old D) (j : Fin d) : Expr (Input (σ := σ) (S := S) e (w := w)) :=
  .input (.inl (F.ptr (.inl (.inr (candidate e (n := n) r))) j))

/-- A single fixed weighted lookup network serves the entire array of hook candidates. -/
noncomputable def matched : Frame σ (Row old D × Fin w) :=
  (PackedLookup.lookup (PackedHistogram.layout (S × (Fin D × Bool)) (Row old D))
    (terminalIndex e seed F) (table (σ := σ) (S := S) e) (query (S := S) e F)).subst counts.withInput

/-- The lookup cost is quasilinear in terminal/candidate count and polynomial in word lengths. -/
theorem matched_size :
    (matched e seed F counts).size ≤ counts.size + PackedDeckScore.queryCost
      (PackedDeckScore.batchBits (S × (Fin D × Bool)) (Row old D)) d w := by
  rw [matched,Frame.subst_size,Frame.withInput_size]
  apply Nat.add_le_add_left
  simpa only [PackedLookup.lookup,PackedDeckScore.queryCost,PackedDeckScore.batchBits,Nat.mul_one] using
    PackedHistogram.queries_size (PackedHistogram.layout (S × (Fin D × Bool)) (Row old D))
      (fun t => PackedHistogram.fixed ((terminalIndex e seed F) t)) (table (σ := σ) (S := S) e)
      (query (S := S) e F) 1 le_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)

/-- Bitwise lookup at any legal stable terminal pointer. -/
theorem matched_value (x : σ → Bool) (r : Row old D) (t : S × (Fin D × Bool))
    (h : value (x ∘ F.ptr (.inl (.inr (candidate e (n := n) r)))) = (terminalIndex e seed F t).val) :
    value (fun j => (matched e seed F counts).eval x (r,j)) =
      value (fun j => counts.eval x (t.1,none,j)) := by
  let y := counts.withInput.eval x
  have hx : wordValue y (query (S := S) e F r) = (terminalIndex e seed F t).val := by
    simpa [wordValue,query,StatementCircuit.Expr.eval,y,Function.comp_def] using h
  have hv := PackedLookup.lookup_value (PackedHistogram.layout (S × (Fin D × Bool)) (Row old D))
    (terminalIndex e seed F) (table (σ := σ) (S := S) e) (query (S := S) e F) y r t hx
  simpa [matched,wordValue,y,table,StatementCircuit.Expr.eval,Function.comp_def] using hv

variable [NeZero D] {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option S)
variable (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
noncomputable abbrev layoutForPackedInheritedHookQuery := (output e p bin perm positive first q).layout
variable (oldSite : p.layout.Site ↪ Fin sites) (oldEdge : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np)
variable (cell : (layoutForPackedInheritedHookQuery e p bin perm positive first q).Site → Fin C) (aux : (layoutForPackedInheritedHookQuery e p bin perm positive first q).Site → ℕ)

omit [Fintype P] in
/-- The public candidate read by this circuit is the exact sewn hook row, even on an empty band. -/
theorem candidate_hook (a : S) (i : Fin D) (z : {z : p.layout.Edge // bin z = some (perm i a)}) (src : Bool) :
    candidate e (n := n) (oldEdge z.val,i,src) =
      outputRows e p bin perm positive first q oldEdge seed (seedHook e p bin perm a i z src) := by
  let c := (prefixEdge p.layout bin perm m a i z).val
  let u := (partition p.layout bin perm m).includeEdge a c
  have hc := hook_candidate e p bin perm oldEdge seed u
  cases src
  · exact hc.2.symm
  · exact hc.1.symm

omit [Fintype P] in
/-- True terminal and matched count read from the actual physical hook's destination pointer. -/
theorem matched_hook {x : σ → Bool} (rep : Represents (layoutForPackedInheritedHookQuery e p bin perm positive first q) cell aux
    (siteRows e p oldSite seed) (outputRows e p bin perm positive first q oldEdge seed) portID F x)
    (a : S) (i : Fin D) (z : {z : p.layout.Edge // bin z = some (perm i a)}) (src : Bool) :
    let t := (i,if src then positive z.val else !(positive z.val))
    let r : Row old D := (oldEdge z.val,i,src)
    value (x ∘ F.ptr (.inl (.inr (candidate e (n := n) r)))) = (terminalIndex e seed F (a,t)).val ∧
      value (fun j => (matched e seed F counts).eval x (r,j)) =
        value (fun j => counts.eval x (a,none,j)) := by
  intro t r
  have hh := (hook_fields e p bin perm positive first q (fun _ => 0) a i z src).2.1
  have h := rep.dst (seedHook e p bin perm a i z src)
  rw [hh,← candidate_hook e seed p bin perm positive first q oldEdge] at h
  refine ⟨h,matched_value e seed F counts x r (a,t) h⟩

end Packing.InheritedHook

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedInheritedHookCode
section


/-! # Word template for a terminal-side clipped-hook record

One arithmetic record takes the looked-up matched count, a live interval's
ordinal and span, and its canonical virtual wire start. It is exactly the
compressed equality of the terminal's immutable sparse program. Empty spans
retain their encoded ordinal, while no bit is read at that ordinal.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedHook

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Crossing.Profile.Cell Inherited InheritedProfile BankSite BankJoint BankCircuit BankPacket CellSparse Word
open scoped Classical

/-- The four live numeric operands of one hook equality. -/
inductive Arg where | matched | span | ordinal | wire
  deriving DecidableEq

instance : Fintype Arg := ⟨{.matched,.span,.ordinal,.wire},by intro i; cases i <;> simp⟩

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The terminal original row's start per matched block. -/
noncomputable def originalScale := (Fintype.equivFin (Unit ⊕ Unit ⊕ Fin e.count) (.inr (.inl ()))).val *
  (Nat.clog 2 e.count+2*m)

/-- The generated record word tape for one candidate, with exact copy and lane strides. -/
noncomputable def code : RecordCode Arg :=
  let stage := WidthExpr.binary .add (PoolCircuit.scaleExpr .matched (originalScale e)) (.field .ordinal)
  let work := Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count+2*m)
  let cable := WidthExpr.binary .add (PoolCircuit.scaleExpr .matched work) (.field .wire)
  .equal (.const 1) (.field .span) ⟨stage,.const 0,.const 1⟩ ⟨cable,.const 0,.const 1⟩

/-- The compressed tag, copy and span fields and the two three-word ports occupy nine words. -/
theorem code_length : (code e).words.length = 9 := rfl

/-- Fixed straight-line node count for the nine payload fields. -/
noncomputable def nodes := ∑ j : Fin 9, ((code e).words[j.val]'(j.isLt.trans_eq (code_length e).symm)).nodes

/-- The two address additions are the only arithmetic which needs headroom beyond the four inputs. -/
theorem words_fit (w : ℕ) (x : Arg → ℕ) (h : ∀ i,x i < 2^w) (hone : 1 < 2^w)
    (hstage : originalScale e*x .matched+x .ordinal < 2^w)
    (hwire : Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count+2*m)*x .matched+x .wire < 2^w) :
    ∀ expr ∈ (code e).words,expr.Fits w x := by
  have hs := PoolCircuit.scale_fits w x .matched (originalScale e) (h _) (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hstage)
  have hc := PoolCircuit.scale_fits w x .matched (Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count+2*m))
    (h _) (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hwire)
  change ∀ expr ∈ ([WidthExpr.const 1,.const 1,.field .span,
    .binary .add (PoolCircuit.scaleExpr .matched (originalScale e)) (.field .ordinal),.const 0,.const 1,
    .binary .add (PoolCircuit.scaleExpr .matched (Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count+2*m)))
      (.field .wire),.const 0,.const 1] : List (WidthExpr Arg)),expr.Fits w x
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    WidthExpr.Fits,WidthExpr.eval,PoolCircuit.scale_eval,Op.apply]
  exact ⟨hone,hone,h _,⟨hs,h _,hstage⟩,Nat.two_pow_pos _,hone,⟨hc,h _,hwire⟩,Nat.two_pow_pos _,hone⟩

/-- The mathematical four-field row for a clipped hook whose physical destination owns the terminal. -/
def fields (j span ordinal wire : ℕ) : Arg → ℕ
  | .matched => j | .span => span | .ordinal => ordinal | .wire => wire

variable [NeZero D] {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
noncomputable abbrev layoutForPackedInheritedHookCode := (output e p bin perm positive first q).layout
variable (a : S) {ns ne np : ℕ} (siteID : (layoutForPackedInheritedHookCode e p bin perm positive first q).Site ↪ Fin ns)
variable (edgeID : (layoutForPackedInheritedHookCode e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (binName : S → ℕ) (d : Fin D) (z : {z : p.layout.Edge // bin z = some (perm d a)}) (src : Bool)
local notation3 "G₀" => layoutForPackedInheritedHookCode e p bin perm positive first q
local notation3 "j₀" => blocks p.layout bin perm m a
local notation3 "work₀" => workAt e p bin perm positive first q
local notation3 "edge₀" => seedHook e p bin perm a d z src

/-- At the actual live matched cable this word template decodes to the physical
terminal-side hook equality, including its original row ordinal and the true
incident word start. -/
theorem read_record :
    let desc := descriptor p.layout bin perm m binName z (some (d,true))
    let v := (G₀).dst edge₀
    let wire := wireStart G₀ edgeID portID v ⟨edge₀,.inr rfl⟩
    (code e).read (fields j₀ desc.span desc.ordinal wire) =
      terminalHook e p bin perm positive first q a id work₀ siteID edgeID portID binName d z src := by
  intro desc v wire
  let t := (d,if src then positive z.val else !(positive z.val))
  let node := seedSite e p bin perm positive first q a (.inr (.inl t))
  have hv : v = node := (hook_fields e p bin perm positive first q binName a d z src).2.1
  have off : CellAddresses.siteBase G₀ id v siteID work₀ ⟨v,rfl⟩ = 0 :=
    (congrArg (fun u => CellAddresses.siteBase G₀ id u siteID work₀ ⟨u,rfl⟩) hv).trans
      (profile_start e p bin perm positive first q a siteID (.inr t))
  have hn : ∀ u : Incident G₀ v, (G₀).src u.val ≠ (G₀).dst u.val :=
    hv.symm ▸ profile_noLoop e p bin perm positive first q a (.inr t)
  have hwire := singleton_wire G₀ v work₀ edgeID portID hn ⟨edge₀,.inr rfl⟩
  let L := terminalLayout j₀ m (q a).val
  have stride := terminalStride j₀ m (q a).val (profileCounts_total e _ q a)
  have base : (L.port (.inr (.inl ()))).base = originalScale e*j₀ := by
    simp only [L,BankLayout.port,stride,originalScale]
    ac_rfl
  have work : work₀ v = Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count+2*m)*j₀ := by
    rw [hv]
    change BankCharges.volume e j₀ (q a).val (.inr (.inl t)) = _
    simp only [BankCharges.volume,stride]
    ac_rfl
  simp only [code,RecordCode.read,PortCode.read,WidthExpr.eval,PoolCircuit.scale_eval,Op.apply,fields]
  change _ = Record.equal 1 desc.span
    (desc.terminalPort ⟨CellAddresses.siteBase G₀ id v siteID work₀ ⟨v,rfl⟩+(L.port (.inr (.inl ()))).base,0,1⟩)
    ⟨CellAddresses.wireBase G₀ id v edgeID portID work₀ ⟨v,rfl⟩ ⟨edge₀,.inr rfl⟩,0,1⟩
  rw [off,zero_add,base,hwire,work]
  simp [CutDescriptor.terminalPort,CutDescriptor.slice,wire]

end Packing.InheritedHook

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedInheritedHookFrame
section


/-! # Executing the full rectangular immutable hook packet

The matched-count join, the clipped interval words, and the destination wire
view are shared across all scalar operands. The public output includes the
successor occupancy bit, destination site address, and all nine words of the
actual sparse equality command.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedHook

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited InheritedProfile BankSite BankJoint BankCircuit BankPacket CellSparse Word
open ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {S : Type} [Fintype S] {n old sites np C d h w : ℕ} (seed : S ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields (siteCapacity e sites n) (edgeCapacity e old n) np C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))

/-- Shared numeric input vector of every potential clipped-hook packet. -/
noncomputable def operands : Frame σ (Row old D × Arg × Fin w) :=
  let joined := parallelFrame (matched e seed F counts) (parallelFrame cut (Views.frame F))
  joined.select fun (t : Row old D × Arg × Fin w) =>
    let r := t.1
    let j := t.2.2
    let b : Band D := some (r.2.1,true)
    match t.2.1 with
    | .matched => .inl (r,j)
    | .span => .inr (.inl ((r.1,b),.span,j))
    | .ordinal => .inr (.inl ((r.1,b),.ordinal,j))
    | .wire => .inr (.inr (.inl (.inl (.inr (candidate e (n := n) r))),j))

omit [NeZero D] in
/-- The live cut and virtual address passes occur once in the hook operand frame. -/
theorem operands_size : (operands e seed F counts cut).size =
    (matched e seed F counts).size+cut.size+(Views.frame F).size := by
  simp [operands,parallelFrame_size,Nat.add_assoc]

/-- One scalar expression in the nine-word native payload. -/
noncomputable def wordExpr (j : Fin 9) : WidthExpr Arg :=
  (code e).words[j.val]'(j.isLt.trans_eq (code_length e).symm)

omit [NeZero D] in
/-- Reading the nine expression values produces the native serialized equality in order. -/
theorem wordExpr_value (x : Arg → ℕ) (j : Fin 9) :
    (wordExpr e j).eval x = (Packet.record ((code e).read x))[j.val]?.getD 0 := by
  rw [← RecordCode.words_eval]
  simp [wordExpr,j.isLt.trans_eq (code_length e).symm]

/-- The enable bit, destination site pointer, and nine words of one live hook packet. -/
abbrev Column (d w : ℕ) := Unit ⊕ (Fin d ⊕ (Fin 9 × Fin w))

variable (occupied : Fin (edgeCapacity e old n) → σ)

omit [NeZero D] in
/-- Emit all hook packets for all live branches using one gate list chosen only
from the static input pins. Disabled candidates retain an explicit zero enable. -/
theorem exists_frame :
    ∃ f : Frame σ (Row old D × Column d w), f.size ≤ (operands e seed F counts cut).size+1+
      Fintype.card (Row old D)*(nodes e*(100*(w+1)^2)) ∧
    ∀ x r, f.eval x (r,.inl ()) = x (occupied (candidate e (n := n) r)) ∧
      (∀ j, f.eval x (r,.inr (.inl j)) = x (F.ptr (.inl (.inr (candidate e (n := n) r))) j)) ∧
      ∀ j : Fin 9, let input := fun i => value (fun l => (operands e seed F counts cut).eval x (r,i,l))
        (wordExpr e j).Fits w input →
          value (fun l => f.eval x (r,.inr (.inr (j,l)))) = (Packet.record ((code e).read input))[j.val]?.getD 0 := by
  let source := operands e seed F counts cut
  let leaf (t : Row old D × Fin 9) := ((wordExpr e t.2).frame w).subst
    (Frame.initial (fun i : Arg × Fin w => (t.1,i)))
  obtain ⟨joint,hs,he⟩ := exists_parallelFrames leaf
  let payload := joint.subst source
  let flags : Frame σ (Row old D × (Unit ⊕ Fin d)) := Frame.initial fun t => t.2.elim
    (fun _ => occupied (candidate e (n := n) t.1)) (fun j => F.ptr (.inl (.inr (candidate e (n := n) t.1))) j)
  let pins (t : Row old D × Column d w) : (Row old D × (Unit ⊕ Fin d)) ⊕ (Σ _ : Row old D × Fin 9, Fin w) :=
    match t.2 with
    | .inl u => .inl (t.1,.inl u)
    | .inr (.inl j) => .inl (t.1,.inr j)
    | .inr (.inr (k,j)) => .inr ⟨(t.1,k),j⟩
  let out := (parallelFrame flags payload).select pins
  refine ⟨out,?_,fun x r => ⟨?_,?_,?_⟩⟩
  · have hl (t : Row old D × Fin 9) : (leaf t).size ≤ (wordExpr e t.2).nodes*(100*(w+1)^2) := by
      simp only [leaf,Frame.subst_size,Frame.initial_size,zero_add]
      exact (wordExpr e t.2).frame_size w
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun t _ => hl t
    have hn : (∑ t : Row old D × Fin 9,(wordExpr e t.2).nodes*(100*(w+1)^2)) =
        Fintype.card (Row old D)*(nodes e*(100*(w+1)^2)) := by
      rw [Fintype.sum_prod_type]
      change (∑ _ : Row old D, ∑ j : Fin 9,(wordExpr e j).nodes*(100*(w+1)^2)) = _
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.sum_mul]
      rfl
    rw [hn] at hsum
    simp only [out,Frame.select_size,parallelFrame_size,flags,Frame.initial_size,payload,Frame.subst_size,zero_add,source]
    omega
  · simp [out,pins,flags]
  · intro j
    simp [out,pins,flags]
  · intro j input hfit
    let localBits := fun i : Arg × Fin w => source.eval x (r,i)
    have hv : (fun l => out.eval x (r,.inr (.inr (j,l)))) = ((wordExpr e j).frame w).eval localBits := by
      funext l
      simp [out,pins,payload,he,leaf,localBits]
      congr 1
      funext i
      simp
    rw [hv]
    exact ((wordExpr e j).frame_value w localBits hfit).trans (wordExpr_value e input j)

end Packing.InheritedHook

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedInheritedHookPhysical
section


/-! # The live immutable hook frame writes the physical terminal row

The stable query reads the selected seed count, the actual successor cable
base, and the old band's clipped ordinal. The word bound includes the full
bin count: an empty clipped band may encode an unused ordinal past the end
of its gathered word. The record remains a zero-span equality in that case.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedHook

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited InheritedProfile BankSite BankJoint BankCircuit BankPacket CellSparse Word
open ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open scoped Classical

private theorem ordinal_le_bin {D m : ℕ} [NeZero D] {P : Type*} {A : Type} {bits : P → ℕ} (N : Network D P bits)
    (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (names : A → ℕ) (a : A)
    (z : {z : N.Edge // bin z = some a}) (b : Band D) :
    (descriptor N bin perm m names z b).ordinal ≤ count N bin a := by
  let T := {z : N.Edge // bin z = some a}
  let w (u : T) := N.width u.val
  have total : count N bin a = ∑ u : T, w u := by
    simp only [SeedIntervals.count,BinBits,Fintype.card_sigma,Fintype.card_fin]
    rfl
  have one : (∑ u : T,if u = z then w z else 0) = w z := by
    simpa only [Finset.mem_univ,ite_true] using Finset.sum_ite_eq' (Finset.univ : Finset T) z (fun _ => w z)
  have he : cableOffset N bin a z.val + N.width z.val ≤ count N bin a := by
    rw [total]
    change (∑ u : T,if cableName N u.val < cableName N z.val then w u else 0) + w z ≤ _
    apply (congrArg (fun x => (∑ u : T,if cableName N u.val < cableName N z.val then w u else 0)+x) one.symm).le.trans
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro u _
    by_cases h : u = z
    · subst u
      simp
    · by_cases hl : cableName N u.val < cableName N z.val <;> simp [h,hl]
  let d := descriptor N bin perm m names z b
  have hl : d.localStart ≤ N.width z.val := Nat.min_le_left _ _
  change d.start + d.localStart - d.lo ≤ _
  exact (Nat.sub_le _ _).trans ((Nat.add_le_add_left hl d.start).trans he)

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {S : Type} [Fintype S] {n old sites np C d h w : ℕ} (seed : S ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields (siteCapacity e sites n) (edgeCapacity e old n) np C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w)) (occupied : Fin (edgeCapacity e old n) → σ)

/-- The fixed native hook program, including its enable and destination columns. -/
noncomputable def native := (exists_frame e seed F counts cut occupied).choose

omit [NeZero D] in
/-- Number of gates in the fixed hook frame, with the dynamic count join, cut pass,
virtual endpoint pass and arithmetic serialization all charged. -/
theorem native_size : (native e seed F counts cut occupied).size ≤ counts.size +
    PackedDeckScore.queryCost (PackedDeckScore.batchBits (S × (Fin D × Bool)) (Row old D)) d w +
    cut.size + (Views.frame F).size + 1 + Fintype.card (Row old D)*(nodes e*(100*(w+1)^2)) := by
  have hf := (exists_frame e seed F counts cut occupied).choose_spec.1
  have hsize := operands_size e seed F counts cut
  have hm := matched_size e seed F counts
  exact hf.trans (by omega)

omit [NeZero D] in
/-- The native program carries the successor's live enable verbatim, including empty live intervals. -/
theorem native_enabled (x : σ → Bool) (r : Row old D) :
    (native e seed F counts cut occupied).eval x (r,.inl ()) = x (occupied (candidate e (n := n) r)) :=
  ((exists_frame e seed F counts cut occupied).choose_spec.2 x r).1

variable {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option S)
variable (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
noncomputable abbrev layoutForPackedInheritedHookPhysical := (output e p bin perm positive first q).layout
variable (oldSite : p.layout.Site ↪ Fin sites) (oldEdge : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np)
variable (cell : (layoutForPackedInheritedHookPhysical e p bin perm positive first q).Site → Fin C) (aux : (layoutForPackedInheritedHookPhysical e p bin perm positive first q).Site → ℕ)
local notation3 "G₀" => layoutForPackedInheritedHookPhysical e p bin perm positive first q
local notation3 "sID" => siteRows e p oldSite seed
local notation3 "eID" => outputRows e p bin perm positive first q oldEdge seed
variable {x : σ → Bool} (rep : Represents (layoutForPackedInheritedHookPhysical e p bin perm positive first q) cell aux (siteRows e p oldSite seed)
  (outputRows e p bin perm positive first q oldEdge seed) portID F x)
variable (room : ∀ v, incoming (layoutForPackedInheritedHookPhysical e p bin perm positive first q) v < 2^w)
variable (names : S → ℕ) (a : S) (i : Fin D) (z : {z : p.layout.Edge // bin z = some (perm i a)}) (src : Bool)
local notation3 "r₀" => ((oldEdge z.val,i,src) : Row old D)
local notation3 "j₀" => blocks p.layout bin perm m a
local notation3 "desc₀" => descriptor p.layout bin perm m names z (some (i,true))
local notation3 "u₀" => seedHook e p bin perm a i z src
local notation3 "v₀" => (G₀).dst u₀
local notation3 "wire₀" => wireStart G₀ eID portID v₀ ⟨u₀,.inr rfl⟩
variable (hcount : value (fun j => counts.eval x (a,none,j)) = blocks p.layout bin perm m a)
variable (hcut : ∀ field, value (fun j => cut.eval x ((oldEdge z.val,some (i,true)),field,j)) =
  CutCircuit.Result.read (descriptor p.layout bin perm m names z (some (i,true))) field)

include rep room hcount hcut in
/-- The four source words of the native program are exactly the matched count, physical
span and ordinal, and destination incidence word start. -/
theorem operands_live (arg : Arg) :
    value (fun j => (operands e seed F counts cut).eval x (r₀,arg,j)) = fields j₀ (desc₀).span (desc₀).ordinal wire₀ arg := by
  cases arg with
  | matched =>
    simp only [operands,Frame.select_eval,parallelFrame_eval_inl]
    exact (matched_hook e seed F counts p bin perm positive first q oldSite oldEdge portID cell aux rep a i z src).2.trans hcount
  | span =>
    simp only [operands,Frame.select_eval,parallelFrame_eval_inr,parallelFrame_eval_inl]
    exact hcut .span
  | ordinal =>
    simp only [operands,Frame.select_eval,parallelFrame_eval_inr,parallelFrame_eval_inl]
    exact hcut .ordinal
  | wire =>
    simp only [operands,Frame.select_eval,parallelFrame_eval_inr]
    rw [candidate_hook e seed p bin perm positive first q oldEdge a i z src]
    exact Views.dest_value F G₀ cell aux sID eID portID rep room u₀

include rep room hcount hcut in
/-- Every occupied terminal hook candidate emits the native site address and exact
nine-word equality payload on the immutable branch, for both orientations. -/
theorem native_live (hone : 1 < 2^w)
    (fit : Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count+2*m)*j₀ +
      incoming G₀ v₀ + count p.layout bin (perm i a) < 2^w) :
    value (fun j => (native e seed F counts cut occupied).eval x (r₀,.inr (.inl j))) =
      (F.sites (sID v₀)).val ∧
    ∀ j : Fin 9, value (fun k => (native e seed F counts cut occupied).eval x (r₀,.inr (.inr (j,k)))) =
      (Packet.record (terminalHook e p bin perm positive first q a id (workAt e p bin perm positive first q)
        sID eID portID names i z src))[j.val]?.getD 0 := by
  obtain ⟨_,hp,hw⟩ := (exists_frame e seed F counts cut occupied).choose_spec.2 x r₀
  constructor
  · apply (congrArg value (funext hp)).trans
    rw [candidate_hook e seed p bin perm positive first q oldEdge a i z src]
    exact rep.dst u₀
  · intro j
    let input := fun arg => value (fun l => (operands e seed F counts cut).eval x (r₀,arg,l))
    let data := fields j₀ (desc₀).span (desc₀).ordinal wire₀
    have hd : input = data := funext (operands_live e seed F counts cut p bin perm positive first q
      oldSite oldEdge portID cell aux rep room names a i z src hcount hcut)
    have hdata (arg : Arg) : data arg < 2^w := (congrFun hd arg).symm.trans_lt (value_lt _)
    let cap := Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count+2*m)*j₀
    have hs : originalScale e*j₀ ≤ cap := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Fintype.equivFin (Unit ⊕ Unit ⊕ Fin e.count) (.inr (.inl ()))).isLt.le)
    have ho := ordinal_le_bin (m := m) p.layout bin perm names (perm i a) z (some (i,true))
    have hv : wire₀ ≤ incoming G₀ v₀ := (Nat.le_add_right _ _).trans (wireEnd_le G₀ eID portID _ _)
    have hstage : originalScale e * data .matched + data .ordinal < 2^w :=
      ((Nat.add_le_add hs ho).trans (Nat.add_le_add_right (Nat.le_add_right cap _) _)).trans_lt fit
    have hwire : Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count+2*m)*data .matched + data .wire < 2^w :=
      ((Nat.add_le_add_left hv cap).trans (Nat.le_add_right _ _)).trans_lt fit
    have hw' := hw j
    change (wordExpr e j).Fits w input → _ at hw'
    have safe : (wordExpr e j).Fits w data :=
      words_fit e w data hdata hone hstage hwire _ (List.getElem_mem (j.isLt.trans_eq (code_length e).symm))
    have hout := hw' (hd.symm ▸ safe)
    change value _ = (Packet.record ((code e).read input))[j.val]?.getD 0 at hout
    rw [hd,show (code e).read data = _ from read_record e p bin perm positive first q a sID eID portID names i z src] at hout
    exact hout

end Packing.InheritedHook

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedInheritedHookLive
section


/-! # Immutable terminal hook compilation on the actual saved dense pack

The shared public cut frame is fixed before its incoming layout is known.
Its span and ordinal words are those of the stored cable after reindexing
the physical layout by stable sparse cable number. These are precisely the
intervals used by the combining step and its terminal-site verifier.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedHook

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited InheritedProfile BankSite BankJoint BankPacket CellSparse DirectoryCircuit
open ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open scoped Classical

variable {D m old binBits w : ℕ} [NeZero D] {S : Type} [Fintype S] {σ : Type*} [Fintype σ]
variable (pop : PublicPopulation.Pins (Fin old) σ binBits w) (binCode : S ↪ Fin (2^binBits))
variable (perm : Fin D → Equiv.Perm S)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))

/-- The actual allocator's three public fields on every represented old input. -/
def ComputesCuts : Prop :=
  ∀ {P : Type} {bits : P → ℕ} (N : Network D P bits) (bin : N.Edge → Option S) (slot : N.Edge ↪ Fin old)
    (x : σ → Bool), PublicPopulation.Represents pop N bin slot binCode x →
      (∀ a, count N bin a < 2^w) → (∀ z, value (x ∘ pop.width (slot z)) = N.width z) →
      ∀ z b field, value (fun j => cut.eval x ((slot z,b),field,j)) =
        field.read (CutCircuit.liveDescriptor N slot bin perm m (fun a => (binCode a).val) z b)

/-- Existence and true gate budget of the one shared population, pool, and clipping pass.
The saved layout, charges, and all future profile branches follow this choice. -/
theorem exists_shared_cut (D m : ℕ) [NeZero D] (hm : 0 < m) :
    ∃ C exp : ℕ, ∀ (old binBits w : ℕ) {S : Type} {σ : Type*} [Fintype S] [Fintype σ]
      (pop : PublicPopulation.Pins (Fin old) σ binBits w) (binCode : S ↪ Fin (2^binBits))
      (perm : Fin D → Equiv.Perm S), ∃ cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w),
        cut.size ≤ (PublicPopulation.offsets pop).size +
          PoolCircuit.scatterCost (Fintype.card S) old D C exp binBits w +
          old*Fintype.card (Band D)*(48*w) + 1 + old*Fintype.card (Band D)*(3300*(w+1)^2) ∧
        ComputesCuts (m := m) pop binCode perm cut :=
  CutCircuit.live_cut_frames D m hm

variable {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {n sites np C d h : ℕ} (seed : S ↪ Fin n)
variable (F : Fields (siteCapacity e sites n) (edgeCapacity e old n) np C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))
variable (occupied : Fin (edgeCapacity e old n) → σ)
variable {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (slot : p.layout.Edge ↪ Fin old)
variable (bin : p.layout.Edge → Option S) (positive : p.layout.Edge → Bool) (first : Fin D × Bool)

noncomputable abbrev dense := densePack p slot
noncomputable abbrev which := CutCircuit.denseBin p.layout slot bin
noncomputable abbrev priorID := CutCircuit.denseRows p.layout slot
noncomputable abbrev orient := positive ∘ (Names.denseSlot p.layout slot).symm
variable (q : Counts e (dense p slot) (which p slot bin) perm)
noncomputable abbrev layoutForPackedInheritedHookLive := (output e (dense p slot) (which p slot bin) perm (orient p slot positive) first q).layout
variable (oldSite : (dense p slot).layout.Site ↪ Fin sites) (portID : P ↪ Fin np)
variable (cell : (layoutForPackedInheritedHookLive perm e p slot bin positive first q).Site → Fin C)
variable (aux : (layoutForPackedInheritedHookLive perm e p slot bin positive first q).Site → ℕ)

local notation3 "p₀" => dense p slot
local notation3 "b₀" => which p slot bin
local notation3 "old₀" => priorID p slot
local notation3 "or₀" => orient p slot positive
local notation3 "G₀" => layoutForPackedInheritedHookLive perm e p slot bin positive first q
local notation3 "sID" => siteRows e p₀ oldSite seed
local notation3 "eID" => outputRows e p₀ b₀ perm or₀ first q old₀ seed

/-- The chosen old live cable in the physically reordered bin, preserving its true slot. -/
noncomputable def savedCable (a : S) (i : Fin D) (z : {z : p.layout.Edge // bin z = some (perm i a)}) :
    {u : (p₀).layout.Edge // b₀ u = some (perm i a)} :=
  ⟨Names.denseSlot p.layout slot z.val,by simpa [which,CutCircuit.denseBin] using z.property⟩

/-- Exact nine-word physical output and owner of every eligible saved hook, using the
actual live population/interval frame and both directions of the original cable. -/
theorem native_saved (hc : ComputesCuts (m := m) pop binCode perm cut) (x : σ → Bool)
    (hpop : PublicPopulation.Represents pop p.layout bin slot binCode x) (htotal : ∀ a,count p.layout bin a < 2^w)
    (hwidth : ∀ z,value (x ∘ pop.width (slot z)) = p.layout.width z)
    (rep : Represents G₀ cell aux sID eID portID F x) (room : ∀ v,incoming G₀ v < 2^w)
    (a : S) (i : Fin D) (z : {z : p.layout.Edge // bin z = some (perm i a)}) (src : Bool) (hone : 1 < 2^w) :
    let z' := savedCable perm p slot bin a i z
    let edge := seedHook e p₀ b₀ perm a i z' src
    let j := blocks (p₀).layout b₀ perm m a
    let r : Row old D := (slot z.val,i,src)
    value (fun k => counts.eval x (a,none,k)) = j →
      Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count+2*m)*j +
        incoming G₀ ((G₀).dst edge) + count (p₀).layout b₀ (perm i a) < 2^w →
      value (fun k => (native e seed F counts cut occupied).eval x (r,.inr (.inl k))) = (F.sites (sID ((G₀).dst edge))).val ∧
        ∀ j : Fin 9, value (fun k => (native e seed F counts cut occupied).eval x (r,.inr (.inr (j,k)))) =
          (Packet.record (terminalHook e p₀ b₀ perm or₀ first q a id (workAt e p₀ b₀ perm or₀ first q)
            sID eID portID (fun a => (binCode a).val) i z' src))[j.val]?.getD 0 := by
  intro z' edge j r hcount fit
  have hslot : old₀ z'.val = slot z.val := by
    change slot ((Names.denseSlot p.layout slot).symm ((Names.denseSlot p.layout slot) z.val)) = _
    rw [Equiv.symm_apply_apply]
  have hf (col : CutCircuit.Result) : value (fun j => cut.eval x ((old₀ z'.val,some (i,true)),col,j)) =
      col.read (descriptor (p₀).layout b₀ perm m (fun a => (binCode a).val) z' (some (i,true))) := by
    rw [hslot]
    exact (hc p.layout bin slot x hpop htotal hwidth z.val (some (i,true)) col).trans
      (congrArg col.read (CutCircuit.live_charged p.layout slot bin perm m (fun a => (binCode a).val)
        z.val (perm i a) z.property (some (i,true))))
  have hz := native_live e seed F counts cut occupied p₀ b₀ perm or₀ first q oldSite old₀ portID cell aux rep room
    (fun a => (binCode a).val) a i z' src hcount hf hone fit
  have hr : (old₀ z'.val,i,src) = r := Prod.ext hslot rfl
  exact hr ▸ hz

end Packing.InheritedHook

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.W0034b
section


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenBottomSeed
section
/-! # The actual public frozen directory at the routed seed

The repeated box and its public incidence ties have the same static integers
for every hidden route choice and one-copy factor list. Their site and wire
names come solely from the finite directed deck grid. A loop contributes a
single incident cable row, and each tile has one attached grouped port.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Seed

open Crossing Cover DeckGrid CellSparse BottomRepeat BottomReports InheritedBank Diagonal.ExternalSew
open scoped Classical
variable {D q depth : ℕ} (n r : ℕ)
local notation "V₀" => Fin q → Deck (depth+2)
local notation "T₀" => GridHosts.tileCount q depth
/-- The same equality used to enumerate the deck-grid incidence subtypes. -/
noncomputable local instance publicDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
variable (order : Fin (GridHosts.tileCount q depth) ≃ (Fin q → Deck (depth+2)))
variable (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- The public padded Cayley grid with its unique grouped port on each tile.
Its definition does not take a verifier witness or a stored private table. -/
noncomputable abbrev layout : Network D (Fin T₀) (fun _ => GridHosts.inputBlockWidth r n q depth) where
  Site := V₀
  Edge := V₀ × Direction q
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src := Prod.fst
  dst e := e.1 * step q (depth+2) e.2
  width _ := seedChannelWidth n r q depth
  attach := order
  position v := (position v).val
  in_ball v := (position v).property

variable {qe qa : ℕ} (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe) (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (copies : ℕ)
local notation "G₀" => layout n r order position
local notation "S₀" => seedSiteCapacity n r q depth
local notation "K₀" => seedBoxCapacity n r q depth (Fintype.card (Direction q))

/-- True one-copy work stride of the public tile, including both padding areas. -/
noncomputable def stride (c : V₀) := bottomStride (3*S₀+incoming G₀ c) S₀

/-- The actual public birth directory, containing one five-field reference
and all nine-field ties in the evaluator's order. -/
noncomputable def rows (c : V₀) : List Record :=
  .box 0 0 copies (stride n r order position c) :: ties G₀ channels groups c copies (3*S₀) (stride n r order position c)

private theorem attached_card (c : V₀) : Fintype.card (Attached G₀ c) = 1 :=
  Fintype.card_eq_one_iff.mpr ⟨⟨order.symm c,order.apply_symm_apply _⟩,fun j => Subtype.ext
    (order.injective (j.property.trans (order.apply_symm_apply c).symm))⟩

/-- Exactly one record for the box, one for the grouped port, and one per
distinct incident directed channel. -/
theorem rows_length (c : V₀) :
    (rows n r order position channels groups copies c).length = 2+Fintype.card (Incident G₀ c) := by
  have ha := attached_card n r order position c
  simp only [rows,List.length_cons,ties_length,Row,Fintype.card_sum,ha]
  omega

/-- At most two incident records per direction; coincident endpoints share
one row of the real grid. -/
theorem rows_length_le (c : V₀) :
    (rows n r order position channels groups copies c).length ≤ 2+2*Fintype.card (Direction q) := by
  rw [rows_length]
  exact Nat.add_le_add_left (GridPadding.cayley_ends (step q (depth+2)) c) 2

/-- Exact scalar field count of an arbitrary stored birth row, including its opcode. -/
theorem row_fields (c : V₀) (u : Record) (hu : u ∈ rows n r order position channels groups copies c) :
    (marked u).length = 5 ∨ (marked u).length = 9 := by
  rcases List.mem_cons.mp hu with rfl | h
  · exact Or.inl rfl
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    exact Or.inr rfl

/-- Repetition scales the entire canonical incoming slab by the number of
copies, including local loops and zero-width inputs. -/
theorem incoming_wide (c : V₀) : incoming (wide G₀ copies) c = copies*incoming G₀ c := by
  rw [incoming_eq_widths,incoming_eq_widths,Nat.mul_add]
  unfold incidentWidth portWidth
  rw [Finset.mul_sum,Finset.mul_sum]

/-- The public stride fits the same cap paid by the real private site. -/
theorem stride_le (c : V₀) : stride n r order position c ≤ K₀ := by
  have ha := attached_card n r order position c
  have hi : Fintype.card (Incident G₀ c) ≤ 2*Fintype.card (Direction q) := GridPadding.cayley_ends _ c
  have inc : incoming G₀ c = Fintype.card (Incident G₀ c)*seedChannelWidth n r q depth+
      GridHosts.inputBlockWidth r n q depth := by
    rw [incoming_eq_widths]
    change (∑ _ : Incident G₀ c, seedChannelWidth n r q depth) +
      (∑ _ : Attached G₀ c,GridHosts.inputBlockWidth r n q depth) = _
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,ha,one_mul]
  have he := Nat.mul_le_mul_right (seedChannelWidth n r q depth) hi
  unfold stride bottomStride seedBoxCapacity
  rw [inc]
  omega

/-- Uniform largest stored scalar. It covers the single-copy stride and copy
multiplicity even when the expanded area of an empty bundle is zero. -/
noncomputable def scalarCap (n r q depth copies : ℕ) :=
  let K := seedBoxCapacity n r q depth (Fintype.card (Direction q))
  max 2 (max copies (max K (2*copies*K)))

/-- Every scalar actually present in this site's public frozen tape fits the
published uniform bound, including all bases of empty incidence rows. -/
theorem scalar_le (c : V₀) (u : Record) (hu : u ∈ rows n r order position channels groups copies c)
    (z : Kind × ℕ) (hz : z ∈ marked u) : z.2 ≤ scalarCap n r q depth copies := by
  let d := stride n r order position c
  let s := bornWith G₀ channels groups c copies (3*S₀) d []
  have h := bornWith_scalarBound G₀ channels groups c copies (3*S₀) d [] (Nat.le_add_right _ _)
  have hm : z ∈ s.markedWords := List.mem_flatMap.mpr ⟨u,by simpa [s,bornWith,Site.rows,rows,d] using hu,hz⟩
  have bound := h z hm
  change z.2 ≤ max 2 (max copies (max d (copies*d+incoming (wide G₀ copies) c))) at bound
  have hd := stride_le n r order position c
  have hinc : incoming G₀ c ≤ d := by unfold d stride bottomStride; omega
  rw [incoming_wide] at bound
  have h1 := Nat.mul_le_mul_left copies hd
  have h2 := Nat.mul_le_mul_left copies (hinc.trans hd)
  change z.2 ≤ max 2 (max copies (max K₀ (2*copies*K₀)))
  rw [Nat.mul_assoc]
  change d ≤ K₀ at hd
  change copies*d ≤ copies*K₀ at h1
  omega

local notation "rs₀" => rows n r order position channels groups copies
local notation "C₀" => scalarCap n r q depth copies

/-- A wider common production word can be used by the complete history frame. -/
theorem fits_of_width {width : ℕ} (room : C₀ < 2^width) : Bottom.Fits rs₀ width :=
  fun c u hu z hz => (scalar_le n r order position channels groups copies c u hu z hz).trans_lt room

/-- The binary size of the uniform scalar cap is a sufficient actual producer width. -/
theorem fits : Bottom.Fits rs₀ (C₀).size :=
  fits_of_width n r order position channels groups copies (Nat.lt_size_self _)

/-- Total number of real frozen birth records across the grid, including any
explicit disabled reservations supplied by the caller. -/
theorem row_slots (holes : ℕ) : Fintype.card (Bottom.Row rs₀ holes) ≤
    T₀*(2+2*Fintype.card (Direction q))+holes := by
  rw [Bottom.card_rows]
  apply Nat.add_le_add_right
  apply (Finset.sum_le_sum (fun c _ => rows_length_le n r order position channels groups copies c)).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id]

/-- The frozen scalar-bit directory stores at most nine words per real row.
Disabled reservations contribute no payload bits, for any width. -/
theorem payload_slots (holes width : ℕ) : Fintype.card (Bottom.Payload rs₀ holes width) ≤
    T₀*(2+2*Fintype.card (Direction q))*9*width := by
  rw [Bottom.card_payload]
  apply Nat.mul_le_mul_right
  rw [Fintype.sum_sum_type]
  simp only [Bottom.fields, List.length_nil,Finset.sum_const_zero,Nat.add_zero]
  have hh := Finset.sum_le_sum (s := Finset.univ)
    (fun (a : Σ c, Fin (rs₀ c).length) _ => show (marked (rs₀ a.1)[a.2.val]).length ≤ 9 from by
      have h := row_fields n r order position channels groups copies a.1 _ (List.getElem_mem a.2.isLt)
      omega)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at hh
  apply hh.trans
  apply Nat.mul_le_mul_right
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  simpa only [Bottom.card_rows,Nat.add_zero] using row_slots n r order position channels groups copies 0

/-- All emitted output pins of the real leaf frame, counting every live bit,
owner field, disabled slot, and immutable scalar bit. -/
theorem pin_count (holes width ownerWidth : ℕ) :
    Fintype.card (Pins (Bottom.Row rs₀ holes) (Bottom.Payload rs₀ holes width) ownerWidth) ≤
      (T₀*(2+2*Fintype.card (Direction q))+holes)*(1+ownerWidth)+
        T₀*(2+2*Fintype.card (Direction q))*9*width := by
  have eq : Fintype.card (Pins (Bottom.Row rs₀ holes) (Bottom.Payload rs₀ holes width) ownerWidth) =
      Fintype.card (Bottom.Row rs₀ holes)*(1+ownerWidth)+Fintype.card (Bottom.Payload rs₀ holes width) := by
    simp only [Pins,Fintype.card_sum,Fintype.card_prod,Fintype.card_unit,Fintype.card_fin]
  rw [eq]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (row_slots n r order position channels groups copies holes))
    (payload_slots n r order position channels groups copies holes width)

/-- Two shared constant gates suffice to produce all owners, active bits and
frozen scalar bits for the published bottom grid. -/
theorem frame_size {σ : Type*} [Fintype σ] (holes width : ℕ) {d : ℕ} (id : V₀ ↪ Fin (2^d)) :
    (Bottom.frame (σ := σ) rs₀ holes width id).size ≤ 2 := Bottom.frame_size ..

end Packing.Inherited.FrozenTape.Seed

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse Cover GridPlacement BottomReports BottomGridBank Inherited Inherited.FrozenTape
open Diagonal.ExternalSew ParseBatch ParseBatchVerifier Prewire TeamContraction VPVNP VPVNP.ParseGrammar
open scoped Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin s) (edges : (W.routedFine position).Edge ↪ Fin m)
    (ports : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (copies : ℕ)

local notation "site₀" => fun c => W.seedBorn position code sites edges ports channels groups c copies
local notation "rs₀" => Seed.rows n r order position channels groups copies
local notation "w₀" => Nat.size (Seed.scalarCap n r q depth copies)

/-- The native site's public history consists exactly of the static deck-grid
rows, with no dependence on its opaque one-copy description. -/
theorem seedBorn_frozen_rows (c : Fin q → Deck (depth+2)) :
    ((site₀) c).rows = rs₀ c := by
  simp only [seedBorn,born,Site.rows,List.reverse_singleton,List.flatten_cons,List.flatten_nil,
    List.append_nil,List.singleton_append]
  rfl

/-- The bottom leaf frame fits directly into a caller's wider common word
format and satisfies the complete frozen-directory image on that format. -/
theorem seedBorn_frozen_image_at_width {σ : Type*} [Fintype σ] {ownerWidth width : ℕ}
    (id : (Fin q → Deck (depth+2)) ↪ Fin (2^ownerWidth)) (holes : ℕ) (x : σ → Bool)
    (room : Seed.scalarCap n r q depth copies < 2^width) :
    (Bottom.schema rs₀ holes width).Image ((Bottom.frame rs₀ holes width id).eval x)
      (id.trans Fin.valEmbedding) (site₀) :=
  Bottom.image rs₀ holes width id (Seed.fits_of_width n r order position channels groups copies room)
    x (site₀) (W.seedBorn_frozen_rows position code sites edges ports channels groups copies)

/-- The shared Boolean constant frame emits the actual marked field words
and site owners of every physical bottom birth. -/
theorem seedBorn_frozen_image {σ : Type*} [Fintype σ] {ownerWidth : ℕ}
    (id : (Fin q → Deck (depth+2)) ↪ Fin (2^ownerWidth)) (holes : ℕ) (x : σ → Bool) :
    (Bottom.schema rs₀ holes w₀).Image ((Bottom.frame rs₀ holes w₀ id).eval x)
      (id.trans Fin.valEmbedding) (site₀) :=
  W.seedBorn_frozen_image_at_width position code sites edges ports channels groups copies id holes x
    (Nat.lt_size_self _)

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenOperands
section
/-! # Clipped intervals and histogram counts of the selected physical operand frame

The old population and pointer pins are aliases of one measured source
table. A common input frame can carry that table, the actual histogram
guess, the saved directory and prior frozen rows. The two real arithmetic
passes require only the table's published pins and the guess coordinates.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Cover Epoch Shortening Shortening.PublicDenseReceipt Shortening.SeedIntervals
open DirectoryCircuit PackedHistoryCircuit.Normalized ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

variable {D m M w : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {I A σ : Type} [Fintype I] [Fintype A] [Fintype σ] (O : Operands I A D M w)
variable (selectPin : O.Pin → σ) (guess : A → Fin e.count → Fin w → σ)

/-- The two compiled outputs on the shared native register assignment. -/
structure OperandPass where
  /-- Span, start and ordinal of each physical clipped cable band. -/
  cut : Frame σ ((Fin M × Band D) × CutCircuit.Result × Fin w)
  /-- The computed number of matched blocks and each guessed histogram count. -/
  counts : Frame σ (A × Option (Fin e.count) × Fin w)
  /-- This very clipping pass satisfies the shared terminal-hook contract. -/
  clips : InheritedHook.ComputesCuts (m := m) (mapPins selectPin O.pop) O.code O.perm cut
  /-- Count words read the measured bin and its assigned guessed input. -/
  histogram : ∀ {P : Type} {bits : P → ℕ} (N : Network D P bits) (bin : N.Edge → Option A)
    (slot : N.Edge ↪ Fin M) (x : σ → Bool), PublicPopulation.Represents (mapPins selectPin O.pop) N bin slot O.code x →
    (∀ a, count N bin a < 2^w) →
    (∀ a, value (fun j => counts.eval x (a,none,j)) = blocks N bin O.perm m a) ∧
      ∀ a u j, counts.eval x (a,some u,j) = x (guess a u j)

/-- Both true circuits have one common coefficient and degree fixed before the seed alphabet,
sparse row count, input pins and address width. The number of public sites does not enter
either of these source scans. -/
theorem exists_operandPass (hm : 0 < m) :
    ∃ G p : ℕ, ∀ {M w : ℕ} {I A σ : Type} [Fintype I] [Fintype A] [Fintype σ]
      (O : Operands I A D M w) (selectPin : O.Pin → σ) (guess : A → Fin e.count → Fin w → σ),
      ∃ run : OperandPass e O selectPin guess, ∀ L,
        1≤L → Nat.clog 2 (Fintype.card A+M)+O.keyBits+w+1 ≤ L → w+Nat.clog 2 (e.count+1)+1 ≤ L →
        run.cut.size+run.counts.size ≤ (M+Fintype.card A+1)*G*L^p := by
  obtain ⟨C,j,cuts⟩ := InheritedHook.exists_shared_cut D m hm
  obtain ⟨F,k,counts⟩ := histogram_frames e hm
  obtain ⟨G,p,budget⟩ := round_cost_polylog e C j F k 0 0
  refine ⟨G,p,?_⟩
  intro M w I A σ _ _ _ O selectPin guess
  let pop := mapPins selectPin O.pop
  obtain ⟨cut,cutSize,correct⟩ := cuts M O.keyBits w pop O.code O.perm
  obtain ⟨hc,countSize,read⟩ := counts M O.keyBits w pop O.code O.perm guess
  let result : OperandPass e O selectPin guess := ⟨cut,hc,correct,fun N bin slot x represented room => by
    obtain ⟨blocks',digits⟩ := read N bin slot x represented room
    exact ⟨fun a => by simpa only [blocks,CutCircuit.dense_count] using blocks' a,digits⟩⟩
  refine ⟨result,?_⟩
  intro L hL hkey hword
  have h := budget M 0 O.keyBits w 0 L pop O.code hL (by omega) hkey hword
  simp only [Nat.zero_add] at h
  apply le_trans _ h
  change cut.size + hc.size ≤ _
  unfold roundSourceCost
  omega

/-- The fixed coefficient of the two physical source scans. -/
noncomputable def passCoefficient (hm : 0 < m) := (exists_operandPass e hm).choose

/-- The fixed logarithmic degree of the two physical source scans. -/
noncomputable def passDegree (hm : 0 < m) := (exists_operandPass e hm).choose_spec.choose

/-- The actual clipping and histogram circuits selected once for these source and guess pins. -/
noncomputable def selectedPass (hm : 0 < m) : OperandPass e O selectPin guess :=
  ((exists_operandPass e hm).choose_spec.choose_spec O selectPin guess).choose

/-- Uniform size bound of the same two circuits returned by `selectedPass`. -/
theorem selectedPass_size (hm : 0 < m) {L : ℕ} (positive : 1≤L)
    (keys : Nat.clog 2 (Fintype.card A+M)+O.keyBits+w+1 ≤ L)
    (terms : w+Nat.clog 2 (e.count+1)+1 ≤ L) :
    (selectedPass e O selectPin guess hm).cut.size+(selectedPass e O selectPin guess hm).counts.size ≤
      (M+Fintype.card A+1)*passCoefficient e hm*L^(passDegree e hm) :=
  ((exists_operandPass e hm).choose_spec.choose_spec O selectPin guess).choose_spec L positive keys terms

variable {D' lev prior copies sites rows seeds w' : ℕ} [NeZero D']
variable {e' : PaidIdentity K D' m} {B Input Shared : Type} [Fintype B] [Fintype Input] [Fintype Shared]
variable {P : Type} {bits : P → ℕ} {child : Fin copies → PlacedPack D' P bits K (Cube D') prior}
variable {op : Operands Input ((Cube D' → Deck (lev+1)) × B) D' rows w'}
variable {pins : op.Pin → Shared} {histogramPins : ((Cube D' → Deck (lev+1)) × B) → Fin e'.count → Fin w' → Shared}
variable (run : OperandPass e' op pins histogramPins) (s : Stage m B lev child)
variable (old : (raw child).layout.Site ↪ Fin sites) (slot : (raw child).layout.Edge ↪ Fin rows)
variable (seed : ((Cube D' → Deck (lev+1)) × B) ≃ Fin seeds) (y : Input → Bool) (x : Shared → Bool)
variable (selected : op.OnStage e' s old slot seed y) (assigned : x ∘ pins = op.frame.eval y)

omit [NeZero D] in
include selected assigned in
/-- On the concrete selected stage, every cut row is the same span and ordinal
used by its original stable cable table. This includes all frozen cable widths. -/
theorem OperandPass.selected_cut (z : (raw child).layout.Edge) (b : Band D') (field : CutCircuit.Result) :
    value (fun j => run.cut.eval x ((slot z,b),field,j)) =
      field.read (CutCircuit.liveDescriptor (raw child).layout slot s.bin s.perm m (fun a => (op.code a).val) z b) := by
  obtain ⟨perm,_,ready⟩ := selected
  have lifted := ready_map e' pins op.pop op.col op.code seed (raw child) s.bin s.positive old slot _ x
    (assigned ▸ ready)
  have μ : 1 ≤ widthMultiplier e' := by unfold widthMultiplier; omega
  rw [perm]
  exact run.clips _ _ _ x lifted.population
    (fun a => (Nat.le_mul_of_pos_left _ μ).trans_lt (lifted.room a)) lifted.widths z b field

omit [NeZero D] in
include selected assigned in
/-- The selected histogram reads the true matched block total on this same
stage, alongside the unchanged source guess digits. -/
theorem OperandPass.selected_counts :
    (∀ a, value (fun j => run.counts.eval x (a,none,j)) = s.matched a) ∧
      ∀ a u j, run.counts.eval x (a,some u,j) = x (histogramPins a u j) := by
  obtain ⟨perm,_,ready⟩ := selected
  have lifted := ready_map e' pins op.pop op.col op.code seed (raw child) s.bin s.positive old slot _ x
    (assigned ▸ ready)
  have μ : 1 ≤ widthMultiplier e' := by unfold widthMultiplier; omega
  obtain ⟨hc,hh⟩ := run.histogram (raw child).layout s.bin slot x lifted.population
    (fun a => (Nat.le_mul_of_pos_left _ μ).trans_lt (lifted.room a))
  exact ⟨fun a => by simpa only [Stage.matched_eq,perm] using hc a,hh⟩

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedEnrichedEpochRecords
section
/-! # Physical records on the richer named processor state

The true machine keeps its incoming cable order, outgoing cable order and
auxiliary words throughout each inner history. Its stage measurements and
retained records apply to that exact geometric view of the named state.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SiteSchedule.EnrichedExecution

open Crossing Epoch Epoch.Round Cover Shortening Packing Catalog Adaptive
open scoped Classical
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    {A : ℕ → Type*} {view : S.GeometricView d P bits A} {F : S.EnrichedProgram d view}
    {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
    {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget} (run : EnrichedExecution F input route)
    (fields : ∀ i, RecordData (input i).layout)

/-- Input box fields transported to the very input installed at this leaf. -/
def inputFields (i : Fin (S.fanIn^S.rounds)) : RecordData (run.initialSites i).pack.layout :=
  cast (congrArg (fun p : Pack D P bits K => RecordData p.layout) (run.originalPack i).symm) (fields i)

/-- The corresponding initial local bounds hold at the real input cover depth. -/
theorem inputFields_bound (ex : Bool) (M : ℕ)
    (hm : ∀ i t, localRecords (input i).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (S.high d) ((route i).origin v) = t) ≤ M) :
    ∀ i t, @localRecords D (Port S.fanIn P 0) (portFintype (P := P)) (width bits S.fanIn 0)
      (run.initialSites i).pack.layout ex (run.inputFields fields i).prior (run.inputFields fields i).payload
      (fun v => reduceMove (S.level d 0) ((run.initialSites i).routes.origin v) = t) ≤ M := by
  intro i
  exact RecordData.transfer_site_cap (S.start_level d) (run.originalPack i) (run.originalRoutes i) (fields i) ex M
    (fun t => by
      have heq : (portFintype (P := P) (k := S.fanIn) (b := 0) : Fintype P) = ‹Fintype P› := Subsingleton.elim _ _
      change @localRecords D P (portFintype (P := P) (k := S.fanIn) (b := 0)) bits (input i).layout ex
        (fields i).prior (fields i).payload (fun v => reduceMove (S.high d) ((route i).origin v) = t) ≤ M
      rw [heq]; exact hm i t)

/-- The installed metadata in the selected output of this native histogram. -/
noncomputable def recordFields (names : F.SaveNames) (q : F.Hist run.flat) :
    RecordData (flattenPack S.rounds (F.terminal run.flat q).pack).layout :=
  let r := F.siteRecords names run.flat run.initialSites (run.inputFields fields) q
  ⟨r.prior,r.payload⟩

/-- Both modes of the local cap use the same named histories and the same
public terminal motions, including when child sidecar fields differ. -/
theorem recordCertificate (names : F.SaveNames)
    (cert : ∀ i c, (F.stage i c).RecordFactor e (S.source.pattern i).record) (ex : Bool) (M : ℕ)
    (hm : ∀ i t, localRecords (input i).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (S.high d) ((route i).origin v) = t) ≤ M) :
    ∀ q t, 1+localRecords (flattenPack S.rounds (F.terminal run.flat q).pack).layout ex
      (run.recordFields fields names q).prior (run.recordFields fields names q).payload
      (fun v => reduceMove (d+1) ((run.output.out q).routes.flatten.origin v) = t) ≤ S.recordFactor*(1+M) :=
  fun q t => F.siteRecords_bound names (fun i => (S.source.pattern i).record) cert
    run.flat run.initialSites (run.inputFields fields) ex M (run.inputFields_bound fields ex M hm) q (run.output.out q) t

end PackedHistoryCircuit.Normalized.SiteSchedule.EnrichedExecution

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryNormalizedBoundary
section
/-! # The admissible assigned boundary of the compiled site epochs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Catalog Adaptive PublicCapacity
open Shortening.PublicSegments Shortening.PublicRelative Shortening.PreparedBins
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- All boundary route columns at the actual outer depth, including holes and active moves. -/
noncomputable abbrev Pins (start : ℕ) (shape : ℕ → Shape) (w t : ℕ) :=
  RouteRows.Pins (allowedMoves (Cube D) S.budget) (Fintype.card (Cube D)) (depth S start t+1)
    (shape t).sites (shape t).edges w

variable {S} {start : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape} {w : ℕ}

/-- The actual assigned route columns and the expanded physical record cap on each tile.
The witness keeps the same prior and payload fields when this pack enters a subdivision. -/
structure Good (budget : ℕ → ℕ) (t : ℕ) (a : State S start P bits shape (Pins S start shape w) t) : Prop where
  ready : RouteRows.Ready (factorEnum D) a.pack a.route a.rows a.dummy a.words
  expanded : ∃ r : RecordData a.pack.layout, ∀ tile, localRecords a.pack.layout true r.prior r.payload
    (fun v => reduceMove (depth S start t) (a.route.origin v) = tile) ≤ budget t

variable {budget : ℕ → ℕ} {t T : ℕ} (deep : S.floor+1+S.drop*T ≤ start)
    (ht : t<T) (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)

/-- Actual incoming fields, at the starting level used in the inner site execution. -/
theorem inputFields :
    ∃ fields : ∀ i, RecordData (c i).val.pack.layout, ∀ i tile, localRecords (c i).val.pack.layout true
      (fields i).prior (fields i).payload
      (fun v => reduceMove (S.high (offset S start t)) ((routes deep ht c i).origin v) = tile) ≤ budget t := by
  choose fields within using fun i => (c i).property.expanded
  refine ⟨fields,fun i => ?_⟩
  let r := (c i).val.route
  let h := (levels S deep ht).2.2.symm
  exact RecordData.transfer_site_cap h.symm rfl (reindexRoutes_heq h r) (fields i) true (budget t) (within i)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryNormalizedTransport
section
/-! # Exact boundary rows at equal congruence depths and rectangles -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Adaptive PublicCapacity

variable {q w a b : ℕ} {inner outer : Shape}

/-- Read the same route column after rewriting its depth and rectangle. -/
def returnedPin {Move : Type*} (hlev : a = b) (hshape : outer = inner) :
    RouteRows.Pins Move q (b+1) outer.sites outer.edges w →
    RouteRows.Pins Move q (a+1) inner.sites inner.edges w := by
  subst b; subst outer; exact id

variable {D : ℕ} {P I : Type} [Fintype I] {K : Type*} {bits : P → ℕ} {p : Pack D P bits K} {L : ℝ}

/-- Keep every real row number when the scheduled rectangle is rewritten. -/
def returnedRows (hshape : outer = inner) (rows : Rows inner p.layout) : Rows outer p.layout := hshape ▸ rows

/-- Keep the physical dummy endpoint attached to each vacant scheduled row. -/
def returnedDummy (hshape : outer = inner) (dummy : Fin inner.edges → p.layout.Site) :
    Fin outer.edges → p.layout.Site := hshape ▸ dummy

/-- The transported wires encode exactly the transported integral routes and
row directory, including dummy endpoints and the winning motion. -/
theorem returnedReady (enum : Fin q ≃ I) {route : SiteRoutes p I a L}
    {rows : Rows inner p.layout} {dummy : Fin inner.edges → p.layout.Site}
    {z : RouteRows.Pins (allowedMoves I L) q (a+1) inner.sites inner.edges w → Bool}
    (hlev : a = b) (hshape : outer = inner) (ready : RouteRows.Ready enum p route rows dummy z) :
    RouteRows.Ready enum p (reindexRoutes hlev route) (returnedRows hshape rows)
      (returnedDummy hshape dummy) (z ∘ returnedPin hlev hshape) := by
  subst b; subst outer; exact ready

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryNormalizedGridRoutes
section
/-! # Physical routes of the grouped initial deck grid -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover BorderVNP.Epoch Shortening Packing Packing.PhysicalEpochs Packing.DeckGrid
open Diagonal.ExternalSew TeamContraction Shortening.PreparedBins Shortening.PublicCapacity
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {R r t pins link inner n : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (d : ℕ)

variable (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) (copies : ℕ)
local notation "axes" => Fintype.card (Cube D)
local notation "N" => seedBundle G axes d order position copies

/-- Each grouped seed tile and directed channel retains its numbered deck-grid coordinates. -/
noncomputable def seedGeometry : GridShape N axes (d+1) :=
  ⟨Equiv.refl _,Equiv.refl _,fun _ => rfl,fun _ => rfl⟩

local notation "geom" => seedGeometry G d order position copies

/-- The integral lifts of the numbered tiles and the schedule's allowed generator on each
nonlocal directed channel. Grouping the external word retains this physical placement. -/
noncomputable def seedRoutes (table : (N).Tables K) : SiteRoutes (Pack.mk N table) (Cube D) (d+1) S.budget where
  origin := (geom).origin (factorEnum D).symm
  active a := decide ((geom).vertex ((N).src a) ≠ (geom).vertex ((N).dst a))
  step a ha := by
    refine ⟨liftDirection (factorEnum D) a.2,S.generators _ ?_ ?_⟩
    · intro one
      have reduced : DeckGrid.step axes (d+2) a.2 = 1 := by
        funext j
        have h := liftDirection_reduce (factorEnum D) a.2 (d+2) ((factorEnum D) j)
        simpa [one] using h.symm
      have h := of_decide_eq_true ha
      change a.1 ≠ a.1 * DeckGrid.step axes (d+2) a.2 at h
      exact h (by rw [reduced,mul_one])
    · intro i
      by_cases hi : (factorEnum D).symm i = a.2.1
      · right; simpa only [liftDirection,ite_eq_left hi] using a.2.2.property
      · left; simp only [liftDirection,ite_eq_right hi]
  aligned a _ := by
    rw [(geom).origin_reduction,(geom).origin_reduction]
    funext i
    change a.1 ((factorEnum D).symm i) * DeckGrid.step axes (d+2) a.2 ((factorEnum D).symm i) =
      a.1 ((factorEnum D).symm i) * (liftDirection (factorEnum D) a.2 i : Deck (d+2))
    rw [liftDirection_reduce]

/-- The reduced site on every stored route is the original grouped tile in the cube's factor order. -/
theorem seed_origin (table : (N).Tables K) (v : (N).Site) :
    reduceMove (d+1) ((seedRoutes S G d order position copies table).origin v) = GridShape.coordinate (factorEnum D).symm v :=
  (geom).origin_reduction (factorEnum D).symm v

/-- The actual seed has the same nonlocal widths and incidence potential as the physical grid
used by the decay estimates. The weight is independent of the choice of representation. -/
theorem seed_potential (F : Factory D K) (table : (N).Tables K) (weight : ℝ) :
    (seedRoutes S G d order position copies table).potential weight = ((geom).routes (factorEnum D).symm F table).potential weight := rfl

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI
end
end
end

-- CLEAN MODULE OAI.Compact.P111
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedInheritedProfileLocal
section


/-! # Intrinsic locality of born origin and terminal sites

The full public records at a new profile site use only its finite work and
input area. They produce an empty observation list on acceptance, since these
sites have no paid factors. This establishes the locality invariant needed to
carry these blocks through subsequent interval layers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Crossing.Profile.Cell Inherited BankSite BankJoint BankCircuit BankPacket CellSparse
open scoped Classical

/-- A site with an empty private box directory returns only its record validity bit. -/
theorem observe_empty_boxes (s : Site) (empty : s.boxes = []) (f : ℕ → Bool) :
    s.observe f = if ∀ r ∈ s.rows,r.Valid [] f then some [] else none := by
  have ho : s.directory.occurrences = [] := by
    simp only [Site.directory,Directory.occurrences,empty]
    apply List.flatMap_eq_nil_iff.mpr
    intro r _
    cases r <;> simp
  have hobs : s.directory.observations f = some [] := by simp [Directory.observations,ho]
  simp [Site.observe,empty,hobs]

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm) (a : S)
noncomputable abbrev layoutForPackedInheritedProfileLocal := (output e p bin perm positive first q).layout
variable {ns ne np : ℕ} (siteID : (layoutForPackedInheritedProfileLocal e p bin perm positive first q).Site ↪ Fin ns)
variable (edgeID : (layoutForPackedInheritedProfileLocal e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
local notation3 "G₀" => layoutForPackedInheritedProfileLocal e p bin perm positive first q
local notation3 "j₀" => blocks p.layout bin perm m a
local notation3 "v₀" => seedSite e p bin perm positive first q a
local notation3 "work₀" => workAt e p bin perm positive first q
local notation3 "raw₀" => raw e p bin perm positive first q a siteID edgeID portID
local notation3 "orig₀" => originSite e p bin perm positive first q a siteID edgeID portID

/-- The origin's single block remains a local site program on arbitrary bank functions. -/
theorem origin_local : (orig₀).Local := by
  intro f g h
  let x := originWords e raw₀
  have hx : localHeader x = headerWord m (fun i => i.elim j₀ (q a).val) := rfl
  have ho : x none = 0 := profile_start e p bin perm positive first q a siteID (.inl ())
  have hr := origin_congr m j₀ (q a).val x hx [] f g first
    (fun k => by rw [ho,zero_add]; exact h _ (k.isLt.trans_le (Nat.le_add_right (orig₀).work _)))
    (fun t i k => h _ (origin_room e p bin perm positive first q a siteID edgeID portID t i k))
  have ht : (∀ r ∈ (orig₀).rows,r.Valid [] f) ↔ ∀ r ∈ (orig₀).rows,r.Valid [] g := by
    simp only [Site.rows,originSite,List.reverse_cons,List.reverse_nil,List.nil_append,List.flatten_cons,
      List.flatten_nil,List.append_nil]
    exact hr
  rw [observe_empty_boxes _ rfl,observe_empty_boxes _ rfl]
  by_cases hv : ∀ r ∈ (orig₀).rows,r.Valid [] f
  · rw [ite_eq_left hv,ite_eq_left (ht.mp hv)]
  · rw [ite_eq_right hv,ite_eq_right (mt ht.mpr hv)]

variable (binName : S → ℕ)
local notation3 "term₀" => terminalSite e p bin perm positive first q a siteID edgeID portID binName

/-- A new terminal's header, feeders, padding, and all incoming clipped hooks
use only the finite intrinsic bank, for arbitrary choices of its staged input. -/
theorem terminal_local (t : Fin D × Bool) : (term₀ t).Local := by
  intro f g h
  let x := terminalWords e raw₀ t
  have hx : localHeader x = headerWord m (fun i => i.elim j₀ (q a).val) := rfl
  have ho : x none = 0 := profile_start e p bin perm positive first q a siteID (.inr t)
  have hr := terminal_congr m j₀ (q a).val x hx [] f g (profileCounts_total e _ q a)
    (fun k => by rw [ho,zero_add]; exact h _ (k.isLt.trans_le (Nat.le_add_right (term₀ t).work _)))
    (fun i k => h _ (terminal_spoke_room e p bin perm positive first q a siteID edgeID portID binName t i k))
    (fun u i k => h _ (terminal_feeder_room e p bin perm positive first q a siteID edgeID portID binName t u i k))
  have hh : (∀ r ∈ hookRows e p bin perm positive first q a siteID edgeID portID binName t,r.Valid [] f) ↔
      ∀ r ∈ hookRows e p bin perm positive first q a siteID edgeID portID binName t,r.Valid [] g := by
    simp only [hookRows,List.forall_mem_map]
    apply forall_congr'; intro z
    apply imp_congr_right; intro _
    exact hook_local e p bin perm positive first q a siteID edgeID portID binName t z f g h
  have ht : (∀ r ∈ (term₀ t).rows,r.Valid [] f) ↔ ∀ r ∈ (term₀ t).rows,r.Valid [] g := by
    simp only [Site.rows,terminalSite,List.reverse_cons,List.reverse_nil,List.nil_append,List.flatten_cons,
      List.flatten_nil,List.append_nil,List.forall_mem_append]
    exact and_congr hr hh
  rw [observe_empty_boxes _ rfl,observe_empty_boxes _ rfl]
  by_cases hv : ∀ r ∈ (term₀ t).rows,r.Valid [] f
  · rw [ite_eq_left hv,ite_eq_left (ht.mp hv)]
  · rw [ite_eq_right hv,ite_eq_right (mt ht.mpr hv)]

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedSeedBirthMass
section


/-!
# Charging a complete private birth box and its public names separately

The public bank contains the box reference and its cable and port ties.
The expanded account also covers the immutable private table, its sweep
syntax and the actual repeat visits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse


/-- Separating the public rows from the private table and sweep mass keeps
every word and syntax node of the actual site program in the expanded count. -/
theorem Site.static_le_masses (s : Site) :
    s.staticNodes ≤ s.publicNodes + 6*Packet.storedMass s.directory + s.directory.boxMass + 1 := by
  have h := OAI.Computability.BorderVNP.CellSparse.Packet.boxes_words_le s.boxes
  unfold staticNodes publicNodes
  simp only [Packet.fieldList,List.length_cons,Packet.storedMass,Site.directory,
    Directory.tableNodes,Directory.boxMass,sweepMass] at *
  change _ ≤ _ at h
  change _ ≤ _ + (Directory.blockNodes s.directory.blocks+1) + 1
  dsimp only [Site.directory]
  omega

end Packing.Inherited

namespace Packing.BottomRepeat

open Crossing Inherited CellSparse
open scoped Classical

variable {D qe qa : ℕ} {A : Type} [Fintype A] {width : A → ℕ}
variable (N : Network D A width) (edges : N.Edge ↪ Fin qe) (ports : A ↪ Fin qa) (v : N.Site)
variable (copies capFine stride : ℕ) (box : List Factor)
local notation "s" => bornWith N edges ports v copies capFine stride box

/-- Actual public words, guards and opaque box name are bounded solely by
the number of grouped incidences, independent of the private table and stride. -/
theorem bornWith_publicNodes : (s).publicNodes ≤ 1036*(1+Fintype.card (Row N v)) := by
  have hc : (s).rows.length = 1+Fintype.card (Row N v) := by
    simp [Site.rows,bornWith,ties_length,Nat.add_comm]
  have hf : ((s).rows.flatMap Packet.record).length ≤ 9*(s).rows.length := by
    have words (z : Record) (hz : z ∈ (s).rows) : (Packet.record z).length ≤ 9 := by
      simp only [Site.rows,bornWith,List.reverse_singleton,List.flatten_cons,List.flatten_nil,
        List.append_nil,List.singleton_append,List.mem_cons] at hz
      rcases hz with rfl | hz
      · change 5 ≤ 9; decide
      · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
        rfl
    have aux (rs : List Record) (h : ∀ z ∈ rs, (Packet.record z).length ≤ 9) :
        (rs.flatMap Packet.record).length ≤ 9*rs.length := by
      induction rs with
      | nil => simp
      | cons r rs ih =>
        have hh := h r List.mem_cons_self
        have ht := ih fun u hu => h u (.tail _ hu)
        simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]; omega
    exact aux _ words
  have hm := bornWith_recordMass N edges ports v copies capFine stride box
  change Directory.recordNodes (s).rows + 1 = _ at hm
  change ((s).rows.flatMap Packet.record).length+1+Directory.recordNodes (s).rows+1 ≤ _
  omega

/-- The actual repeated work slab and expanded factor visits are both
bounded by the common capacity for the fine sites and the copy stride. -/
theorem bornWith_expandedLoad (cap : ℕ) (hstride : stride ≤ cap) (hbox : box.length ≤ cap) :
    (s).expandedLoad ≤ copies*(2*cap) := by
  unfold Site.expandedLoad
  rw [bornWith_visits]
  change copies*stride + copies*box.length ≤ _
  rw [← Nat.mul_add]
  apply Nat.mul_le_mul_left
  omega

/-- The one-copy static interpreter cost uses only public incidence rows and
the genuine trivalent factor table and sweep bounds. -/
theorem bornWith_static_charge (cap : ℕ)
    (stored : Packet.storedMass (s).directory ≤ 1+81*cap)
    (sweep : (s).directory.boxMass ≤ 5+810001*cap) :
    (s).staticNodes ≤ 1036*(1+Fintype.card (Row N v)) + 12 + 810487*cap := by
  have h := (s).static_le_masses
  have hp := bornWith_publicNodes N edges ports v copies capFine stride box
  omega

end Packing.BottomRepeat

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedInheritedProfileObserve
section


/-! # Intrinsic profile observations on every finite bank

At birth the complete native site returns its empty observation list exactly
when the guessed work equals the canonical padded word and the actual sewn
factor is one. The physical wires are read from the tail of the intrinsic bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Crossing.Profile.Cell Inherited BankSite BankJoint BankCircuit BankPacket CellSparse CellAddresses
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm) (a : S)
noncomputable abbrev layoutForPackedInheritedProfileObserve := (output e p bin perm positive first q).layout
variable {ns ne np : ℕ} (siteID : (layoutForPackedInheritedProfileObserve e p bin perm positive first q).Site ↪ Fin ns)
variable (edgeID : (layoutForPackedInheritedProfileObserve e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
local notation3 "G₀" => layoutForPackedInheritedProfileObserve e p bin perm positive first q
local notation3 "j₀" => blocks p.layout bin perm m a
local notation3 "v₀" => seedSite e p bin perm positive first q a
local notation3 "work₀" => workAt e p bin perm positive first q
local notation3 "orig₀" => originSite e p bin perm positive first q a siteID edgeID portID
local notation3 "pack₀" => output e p bin perm positive first q

/-- The unique intrinsic origin staging vector determined by the physical assignment. -/
noncomputable def originWork (y : (G₀).Assignment) : Fin ((orig₀).work) → Bool :=
  fun k => paddedBank (originLayout (Fin D × Bool) j₀ e.count)
    (fun u i l => finTwoEquiv (selectors e p bin perm positive first q a y u i l)) k.val

variable (ext : Ports bits) (bank : ℕ → Bool)

/-- The physical three-block origin semantics gives the native finite-bank observation. -/
theorem origin_observe :
    let v := v₀ (.inl ())
    let y := (cellView G₀ work₀ bank).wires edgeID portID v
    (orig₀).observe bank = if (fun k : Fin ((orig₀).work) => bank k.val) =
      originWork e p bin perm positive first q a siteID edgeID portID y ∧
      (G₀).read (pack₀).table y ext v = 1 then some [] else none := by
  intro v y
  let W := cellView G₀ work₀ bank
  have hl := origin_local e p bin perm positive first q a siteID edgeID portID bank (W.read v)
    (fun _ h => (view_read G₀ v work₀ bank h).symm)
  have h := physical_origin_iff e p bin perm positive first q a id work₀ siteID edgeID portID (fun _ => 0) W [] ext rfl
  dsimp only at h
  have hv : (∀ r ∈ (orig₀).rows,r.Valid [] (W.read v)) ↔
      (fun k : Fin ((orig₀).work) => bank k.val) = originWork e p bin perm positive first q a siteID edgeID portID y ∧
        (G₀).read (pack₀).table y ext v = 1 := by
    simp only [originSite,Site.rows,List.reverse_cons,List.reverse_nil,List.nil_append,List.flatten_cons,List.flatten_nil,
      List.append_nil]
    apply h.trans
    apply and_congr_left'
    have hk := view_stage G₀ v work₀ siteID (profile_empty e p bin perm positive first q a (.inl ())) bank
    constructor
    · intro hwork
      funext k
      exact (hk k).symm.trans (hwork k)
    · intro hwork k
      exact (hk k).trans (congrFun hwork k)
  rw [hl,observe_empty_boxes _ rfl]
  by_cases hc : ∀ r ∈ (orig₀).rows,r.Valid [] (W.read v)
  · rw [ite_eq_left hc,ite_eq_left (hv.mp hc)]
  · rw [ite_eq_right hc,ite_eq_right (mt hv.mpr hc)]

variable (binName : S → ℕ)
local notation3 "term₀" => terminalSite e p bin perm positive first q a siteID edgeID portID binName

/-- The true gathered hook word and the physical bank cables determine the terminal work vector. -/
noncomputable def terminalWork (t : Fin D × Bool) (y : (G₀).Assignment) : Fin ((term₀ t).work) → Bool :=
  fun k => paddedBank (terminalLayout j₀ m (q a).val)
    (terminalData (q a).val (selectors e p bin perm positive first q a y t)
      (feederBlocks e p bin perm positive first q a y t)
      ((bundle p.layout bin perm m positive a).gather (cuts e p bin perm positive first q a y) t)) k.val

/-- The intrinsic terminal checks exactly its unique work vector and sewn physical factor. -/
theorem terminal_observe (t : Fin D × Bool) :
    let v := v₀ (.inr (.inl t))
    let y := (cellView G₀ work₀ bank).wires edgeID portID v
    (term₀ t).observe bank = if (fun k : Fin ((term₀ t).work) => bank k.val) =
      terminalWork e p bin perm positive first q a siteID edgeID portID binName t y ∧
      (G₀).read (pack₀).table y ext v = 1 then some [] else none := by
  intro v y
  let W := cellView G₀ work₀ bank
  have hl := terminal_local e p bin perm positive first q a siteID edgeID portID binName t bank (W.read v)
    (fun _ h => (view_read G₀ v work₀ bank h).symm)
  have h := physical_terminal_iff e p bin perm positive first q a id work₀ siteID edgeID portID (fun _ => 0) W []
    ext binName (fun _ => 0) t rfl
  dsimp only at h
  have hv : (∀ r ∈ (term₀ t).rows,r.Valid [] (W.read v)) ↔
      (fun k : Fin ((term₀ t).work) => bank k.val) = terminalWork e p bin perm positive first q a siteID edgeID portID binName t y ∧
        (G₀).read (pack₀).table y ext v = 1 := by
    simp only [terminalSite,Site.rows,List.reverse_cons,List.reverse_nil,List.nil_append,List.flatten_cons,List.flatten_nil,
      List.append_nil,List.forall_mem_append]
    rw [hookRows_valid_iff e p bin perm positive first q a siteID edgeID portID binName (fun _ => 0)]
    apply h.trans
    apply and_congr_left'
    have hk := view_stage G₀ v work₀ siteID (profile_empty e p bin perm positive first q a (.inr t)) bank
    constructor
    · intro hwork
      funext k
      exact (hk k).symm.trans (hwork k)
    · intro hwork k
      exact (hk k).trans (congrFun hwork k)
  rw [hl,observe_empty_boxes _ rfl]
  by_cases hc : ∀ r ∈ (term₀ t).rows,r.Valid [] (W.read v)
  · rw [ite_eq_left hc,ite_eq_left (hv.mp hc)]
  · rw [ite_eq_right hc,ite_eq_right (mt hv.mpr hc)]

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedInheritedProfileValue
section


/-! # Summing the intrinsic work at newly born profile sites

The physical wire assignment is independent of the work guess. Exactly its
canonical padded work vector can contribute, with one empty observation list
when the field factor is one. Thus each native site realizes its original
physical origin or terminal table on all incident cable and exterior inputs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Crossing.Profile.Cell Inherited BankSite CellSparse

open scoped Classical

private theorem value_unique {R : Type*} [AddCommMonoid R] (s : Site) (weight : List (Bool × Option ℕ) → R)
    (input : Fin s.incoming → Bool) (target : Fin s.work → Bool) (good : Prop) [Decidable good]
    (h : ∀ g, s.observe (bits g input) = if g = target ∧ good then some [] else none) :
    s.value weight input = if good then weight [] else 0 := by
  unfold Site.value
  simp_rw [h]
  rw [Finset.sum_eq_single target]
  · by_cases hg : good <;> simp [hg]
  · intro x _ hx
    simp [hx]
  · simp

noncomputable def exterior {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits) (v : N.Site)
    (x : ∀ u : Attached N v, Fin (bits u.val) → Bool) : Ports bits :=
  fun u => if h : N.attach u = v then x ⟨u,h⟩ else fun _ => false

theorem read_inputs {D ne np : ℕ} {P : Type} {R : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np) (v : N.Site) (aux : N.Site → ℕ)
    (noloop : ∀ z : Incident N v, N.src z.val ≠ N.dst z.val) (g : Fin (aux v) → Bool)
    (z : ∀ c : Incident N v, Fin (N.width c.val) → Bool)
    (x : ∀ u : Attached N v, Fin (bits u.val) → Bool) (table : N.Tables R) :
    let bank := Inherited.bits g (inputWords N edgeID portID v z x)
    N.read table ((cellView N aux bank).wires edgeID portID v) (exterior N v x) v = table v z x := by
  intro bank
  apply congrArg₂ (table v)
  · funext c k
    exact (view_cable N v aux edgeID portID noloop bank c k).trans
      ((bits_right g _ _).trans (inputWords_wire N edgeID portID v z x c k))
  · funext u
    exact dite_eq_left u.property

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm) (a : S)
noncomputable abbrev layoutForPackedInheritedProfileValue := (output e p bin perm positive first q).layout
variable {ns ne np : ℕ} (siteID : (layoutForPackedInheritedProfileValue e p bin perm positive first q).Site ↪ Fin ns)
variable (edgeID : (layoutForPackedInheritedProfileValue e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
local notation3 "G₀" => layoutForPackedInheritedProfileValue e p bin perm positive first q
local notation3 "j₀" => blocks p.layout bin perm m a
local notation3 "v₀" => seedSite e p bin perm positive first q a
local notation3 "work₀" => workAt e p bin perm positive first q
local notation3 "orig₀" => originSite e p bin perm positive first q a siteID edgeID portID
local notation3 "pack₀" => output e p bin perm positive first q

variable {R : Type*} [AddCommMonoid R] (weight : List (Bool × Option ℕ) → R) (ext : Ports bits)

/-- The sum over all origin work vectors contributes one empty observation exactly
when the sewn factor is one. -/
theorem origin_value (input : Fin ((orig₀).incoming) → Bool) :
    let v := v₀ (.inl ())
    let y := (cellView G₀ work₀ (Inherited.bits (fun _ : Fin ((orig₀).work) => false) input)).wires edgeID portID v
    (orig₀).value weight input = if (G₀).read (pack₀).table y ext v = 1 then weight [] else 0 := by
  intro v y
  apply value_unique (target := originWork e p bin perm positive first q a siteID edgeID portID y)
  intro g
  let b := Inherited.bits g input
  have hw : (cellView G₀ work₀ b).wires edgeID portID v = y :=
    view_wires_eq G₀ v work₀ edgeID portID (profile_noLoop e p bin perm positive first q a (.inl ()))
      b _ (fun i => (bits_right g input i).trans (bits_right (fun _ => false) input i).symm)
  have h := origin_observe e p bin perm positive first q a siteID edgeID portID ext b
  dsimp only at h
  rw [hw,show (fun k : Fin ((orig₀).work) => b k.val) = g from funext (bits_left g input)] at h
  exact h

/-- With unit weight on the empty observation, the native origin realizes the true
field-valued site table for every assignment to its incident wires and ports. -/
theorem origin_models (weight : List (Bool × Option ℕ) → K) (hone : weight [] = 1) :
    (orig₀).Models G₀ edgeID portID (v₀ (.inl ())) rfl weight (pack₀).table := by
  intro z x
  let v := v₀ (.inl ())
  let input := inputWords G₀ edgeID portID v z x
  let b := Inherited.bits (fun _ : Fin ((orig₀).work) => false) input
  let y := (cellView G₀ work₀ b).wires edgeID portID v
  let ext := exterior G₀ v x
  have ht := read_inputs G₀ edgeID portID v work₀ (profile_noLoop e p bin perm positive first q a (.inl ()))
    (fun _ => false) z x (pack₀).table
  change (orig₀).value weight input = _
  rw [← ht]
  change (orig₀).value weight input = (G₀).read (pack₀).table y ext v
  have h := origin_value e p bin perm positive first q a siteID edgeID portID weight ext input
  apply h.trans
  change (if (G₀).read (pack₀).table y ext (.inr ⟨a,.inl ()⟩) = 1 then weight [] else 0) = (G₀).read (pack₀).table y ext (.inr ⟨a,.inl ()⟩)
  rw [hone,origin_factor e p bin perm positive first q a y ext]
  split_ifs <;> simp_all

variable (binName : S → ℕ)
local notation3 "term₀" => terminalSite e p bin perm positive first q a siteID edgeID portID binName

/-- The terminal sums exactly one private work assignment for a valid selector,
feeder and gathered word, including empty hooks and zero term multiplicities. -/
theorem terminal_value (t : Fin D × Bool) (input : Fin ((term₀ t).incoming) → Bool) :
    let v := v₀ (.inr (.inl t))
    let y := (cellView G₀ work₀ (Inherited.bits (fun _ : Fin ((term₀ t).work) => false) input)).wires edgeID portID v
    (term₀ t).value weight input = if (G₀).read (pack₀).table y ext v = 1 then weight [] else 0 := by
  intro v y
  apply value_unique (target := terminalWork e p bin perm positive first q a siteID edgeID portID binName t y)
  intro g
  let b := Inherited.bits g input
  have hw : (cellView G₀ work₀ b).wires edgeID portID v = y :=
    view_wires_eq G₀ v work₀ edgeID portID (profile_noLoop e p bin perm positive first q a (.inr t))
      b _ (fun i => (bits_right g input i).trans (bits_right (fun _ => false) input i).symm)
  have h := terminal_observe e p bin perm positive first q a siteID edgeID portID ext b binName t
  dsimp only at h
  rw [hw,show (fun k : Fin ((term₀ t).work) => b k.val) = g from funext (bits_left g input)] at h
  exact h

/-- The native terminal with all actual clipped hook rows realizes its sewn table
in the original field, preserving every physical external and cable assignment. -/
theorem terminal_models (t : Fin D × Bool) (weight : List (Bool × Option ℕ) → K) (hone : weight [] = 1) :
    (term₀ t).Models G₀ edgeID portID (v₀ (.inr (.inl t))) rfl weight (pack₀).table := by
  intro z x
  let v := v₀ (.inr (.inl t))
  let input := inputWords G₀ edgeID portID v z x
  let b := Inherited.bits (fun _ : Fin ((term₀ t).work) => false) input
  let y := (cellView G₀ work₀ b).wires edgeID portID v
  let ext := exterior G₀ v x
  have ht := read_inputs G₀ edgeID portID v work₀ (profile_noLoop e p bin perm positive first q a (.inr t))
    (fun _ => false) z x (pack₀).table
  change (term₀ t).value weight input = _
  rw [← ht]
  change (term₀ t).value weight input = (G₀).read (pack₀).table y ext v
  have h := terminal_value e p bin perm positive first q a siteID edgeID portID weight ext binName t input
  apply h.trans
  change (if (G₀).read (pack₀).table y ext (.inr ⟨a,.inr (.inl t)⟩) = 1 then weight [] else 0) = (G₀).read (pack₀).table y ext (.inr ⟨a,.inr (.inl t)⟩)
  rw [hone,terminal_factor e p bin perm positive first q a y ext t]
  split_ifs <;> simp_all

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.W0040
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalChosenSignedExtension
section
/-! # Actual boot operands shared by the cube and signed residue reader -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP.BurstRAM RoutingISA Branch Crossing TeamContraction TeamContraction.ProcessorSlots
open ResidueBox ResiduePins GeometryAdvice DiagonalResidueRAM PackedHistoryCircuit


variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField paid aux q k s ord}
variable {chart : AdvisedBranch R} [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
variable {teams r multBits tally w width : ℕ}
variable (reader : ChosenReader chart (teams+1) r multBits tally w width)
variable (l : SignedTaskArena.Layout) (A : StartupArena) (valuation entry totals raw team subtotal : ℕ)
    (old : Fin 81 → Word w) (fresh profile gates outputs bits off ell d n blocks b h t : ℕ)
local notation "signed" => l.extension raw team subtotal old
local notation "overlay" => fun v => CubeHeaderInstall.jointFields v fresh profile gates outputs bits off ell d n blocks b h t
local notation "initial" => CubeHeaderInstall.pinFields signed (Allocation.stop fresh profile gates outputs bits w)
  d (n+1) (h*b) blocks profile (Cube.Physical.declarationCap n d blocks b h t)
local notation "ext" => Allocation.fields initial fresh profile gates outputs bits off ell
local notation "packet" => reader.packetAt (ReaderPlacement.inArena A valuation entry totals ext)

/-- The actual stripe allocation and signed task directory define one reference
packet. On this packet the pinned cube fields have exactly the table used by
the cube checker and the residue reader has its required full extension. -/
theorem ChosenReader.signedStartup_packet :
    (packet).extension = overlay (l.cube.extension signed) ∧
    packet = reader.nativePacket valuation entry A.ibase A.hbase totals (l.extension raw team subtotal (overlay old)) := by
  constructor
  · rw [l.cube_extension_signed raw team subtotal old]
    rfl
  · exact congrArg (reader.nativePacket valuation entry A.ibase A.hbase totals)
      (l.extension_joint raw team subtotal old fresh profile gates outputs bits off ell d n blocks b h t)

/-- On every real post-boot memory the copied primary fields and common header
satisfy the cube checker and the same 81 words give all signed task controls. -/
theorem ChosenReader.signedStartup_boot {L : Pins.Layout}
    {F : Pins.ProcessorFields L} {f : BroadcastFrame} {loc : AdviceLayout}
    {pub : Arg → Word w} {header : List Bool} {reg : Bank w} {mem : Memory w}
    (boot : JointHeader.BootHeaderState F f loc packet pub header reg mem) :
    LocalRow.BootPins pub f (overlay (l.cube.extension signed)) header mem ∧
    ∀ j : Fin 81, mem ((pub 0).val+31+j.val) = l.extension raw team subtotal (overlay old) j := by
  have installed := reader.signedStartup_packet l A valuation entry totals raw team subtotal old
    fresh profile gates outputs bits off ell d n blocks b h t
  refine ⟨⟨boot.frame.broadcast.1,boot.frame.broadcast.2.1,boot.frame.broadcast.2.2.2.2.2.2,
    fun j => (boot.extension j).trans (congrFun installed.1 j),boot.header⟩,?_⟩
  intro j
  exact (boot.extension j).trans (congrArg (fun p => ReferencePacket.extension p j) installed.2)

/-- After the guessed pin writes and arbitrary successful geometry reconstruction,
the actual whole lower bank (including the residue advice), indexed cube operands
and signed tally operands still come from the one common boot. -/
theorem ChosenReader.signedStartup_afterGeometry {u : Fin A.teams} {adviceOffset : ℕ}
    {f : BroadcastFrame} {loc : AdviceLayout} {pub : Arg → Word w} {header : List Bool} {reg : Bank w}
    {F : Pins.ProcessorFields (A.operands u adviceOffset packet).layout}
    {before after : Memory w} (boot : JointHeader.BootHeaderState F f loc packet pub header reg before)
    (guess : ℕ → Bool) (sameFrame : (pub 0).val=A.frame)
    (copyEnd : f.dst+header.length ≤ A.ibase)
    (keep : ∀ i < A.next, after i = Pins.preparedMemory (A.operands u adviceOffset packet).layout guess before
      (A.operands u adviceOffset packet).layout.count i) :
    (∀ i < A.ibase, after i = before i) ∧
    LocalRow.BootPins pub f (overlay (l.cube.extension signed)) header after ∧
    ∀ j : Fin 81, after ((pub 0).val+31+j.val) = l.extension raw team subtotal (overlay old) j := by
  have clear : PinClear (A.operands u adviceOffset packet).layout 0 A.ibase := by
    refine ⟨Or.inl (Nat.zero_add _).le, Or.inl ?_⟩
    change 0+A.ibase ≤ A.ibase+A.count
    omega
  have low : ∀ i < A.ibase, after i = before i := by
    intro i hi
    have room : A.ibase ≤ A.next := by unfold StartupArena.next StartupArena.hbase; omega
    exact (keep i (hi.trans_le room)).trans (by simpa only [Nat.zero_add] using PinClear.read clear guess before i hi)
  have frameRoom : (pub 0).val+112 ≤ A.ibase := by
    rw [sameFrame]
    unfold StartupArena.ibase StartupArena.broadcastBase StartupArena.dense
    omega
  obtain ⟨pins,fields⟩ := reader.signedStartup_boot l A valuation entry totals raw team subtotal old
    fresh profile gates outputs bits off ell d n blocks b h t boot
  exact ⟨low,pins.below frameRoom copyEnd (fun i hi => congrArg Fin.val (low i hi)),fun j =>
    (low _ (by have := j.isLt; omega)).trans (fields j)⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedPublicationPins
section
/-! # The signed scheduler's genuine boot operands on the profile memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP.BurstRAM RoutingISA TeamContraction ProcessorSlots Packing
open RoutingISA.LocalRow RoutingOutputs


variable {w d : ℕ} (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d)
    {f : BroadcastFrame} {A : AdviceLayout} {F : Pins.ProcessorFields (a.operands u slot packet).layout}
    {pub : Arg → Word w} {z : Bank w} {saved actual : Memory w}
    {bits : List Bool} (guess : ℕ → Bool)
local notation "L" => PacketOperands.layout (a.operands u slot packet)

/-- A real positive startup preserves all public scalar fields and every bit
of its parsed header on the selected pin. This holds for arbitrary payload
and padding outside the common header. -/
theorem signed_profile_pins (frame : (pub 0).val=a.frame)
    (boot : JointHeader.BootHeaderState F f A packet pub bits z saved)
    (resident : ∀ j < a.next, actual j=Pins.preparedMemory L guess saved (L).count j)
    (dst : f.dst=a.broadcastBase) (length : bits.length=a.header) :
    BootPins pub f packet.extension bits actual := by
  have inputs := profileRouteInputs_of_boot a u slot packet frame boot resident
  have extension := (resident_frames a u slot packet guess frame boot resident).2
  refine ⟨inputs.broadcast.1,inputs.broadcast.2.1,inputs.broadcast.2.2.2.2.2.2,extension,?_⟩
  intro i
  have bound : a.broadcastBase+a.header ≤ a.next := by
    unfold StartupArena.next StartupArena.hbase StartupArena.ibase
    omega
  have fit : i.val < a.header := length ▸ i.isLt
  rw [dst]
  refine (resident _ (by omega)).trans ?_
  exact (PinClear.read (arena_pin_clear a u slot packet).2.2 guess saved i.val fit).trans (dst ▸ boot.header i)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalProfileGuardTags
section
/-! # Local tagged observation fiber for a profile selector or terminal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Packing.Inherited BankSite CellSparse Diagonal.CellEntries


open scoped Classical

/-- A field and a tagged table with the same Boolean indicator agree on success, and
the passing tagged indicator has zero scalar multiplicity at every position. -/
theorem guard_agrees {K Param Gadget : Type*} [Field K] (check : Prop) [Decidable check] :
    let f := if check then (1 : K) else 0
    let z := if check then (1 : Entry Param Gadget) else 0
    (f = 1 ↔ z ≠ 0) ∧ ∀ a, (counters z).2 a = 0 := by
  by_cases h : check <;> simp only [h,ite_true,ite_false,ne_eq,zero_ne_one,one_ne_zero,
    not_false_eq_true,not_true_eq_false,eq_self,iff_self,true_and]
  all_goals intro a; rfl

/-- Read a guard on the actual incident and exterior inputs. Its unique work vector
depends only on those inputs. Its successful native report is empty. -/
theorem guard_tag_read {D ne np : ℕ} {P K Param Gadget : Type} [Fintype P] [Field K]
    {bits : P → ℕ} (N : Network D P bits) (v : N.Site)
    (aux : N.Site → ℕ) (rows : N.Edge ↪ Fin ne) (ports : P ↪ Fin np)
    (site : Site) (work : site.work = aux v) (inc : site.incoming = incoming N v)
    (noLoop : ∀ z : Incident N v, N.src z.val ≠ N.dst z.val)
    (table : N.Tables K) (target : N.Assignment → Fin site.work → Bool)
    (observe : ∀ ext bank,
      let y := (cellView N aux bank).wires rows ports v
      site.observe bank = if (fun k : Fin site.work => bank k.val) = target y ∧
        N.read table y ext v = 1 then some [] else none)
    (z : ∀ c : Incident N v, Fin (N.width c.val) → Bool)
    (x : ∀ a : Attached N v, Fin (bits a.val) → Bool)
    (tag : Entry Param Gadget) (number : Gadget ↪ ℕ)
    (agree : (table v z x = 1 ↔ tag ≠ 0) ∧ ∀ a, (counters tag).2 a = 0) :
    Nonempty (site.TagRead (inputWords N rows ports v z x ∘ Fin.cast inc) (fun _ => True) tag number) := by
  let raw := inputWords N rows ports v z x
  let inp := raw ∘ Fin.cast inc
  let zero := fun _ : Fin (aux v) => false
  let base := Inherited.bits zero raw
  let y := (cellView N aux base).wires rows ports v
  let ext := exterior N v x
  have ht : N.read table y ext v = table v z x := read_inputs N rows ports v aux noLoop zero z x table
  refine ⟨⟨target y,[],trivial,?_,?_⟩⟩
  · intro g os _
    let b := Inherited.bits g inp
    have hw : (cellView N aux b).wires rows ports v = y := by
      apply view_wires_eq N v aux rows ports noLoop b base
      intro i
      calc
        b (aux v+i.val) = b (site.work+(Fin.cast inc.symm i).val) := congrArg b (by rw [work]; rfl)
        _ = inp (Fin.cast inc.symm i) := bits_right g inp _
        _ = raw i := rfl
        _ = base (aux v+i.val) := (bits_right zero raw i).symm
    have hg : (fun i : Fin site.work => b i.val) = g := funext (bits_left g inp)
    have h := observe ext b
    dsimp only at h
    rw [hw,hg,ht,agree.1] at h
    change site.observe b = some os ↔ _
    rw [h]
    by_cases ok : g = target y ∧ tag ≠ 0
    · simp [ok,eq_comm]
    · rw [ite_eq_right ok]
      simp only [reduceCtorEq,false_iff]
      tauto
  · intro _ a
    rw [agree.2 a]
    rfl

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteChosenPins
section
/-! # The chosen signed profile supplies the cube boot pins

The real profile path retains its own pin-prepared startup region. Its copied
header, all 81 literal extension words and ordinary packet frame thereby
supply the cube boot on the same returned memory and demand publication.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction ProcessorSlots Packing LocalRow

variable {w d k : ℕ} (start : StartupArena) (u : Fin start.teams) (slot : ℕ) (packet : ReferencePacket w d)
variable {F : Pins.ProcessorFields (start.operands u slot packet).layout} {f : BroadcastFrame} {A : AdviceLayout}
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {bits : List Bool} {bank : Bank w}
variable {initial profile : Memory w} {g : Fin k → Bool}

/-- The same returning path carries all physical startup operands through its
own signed substitutions and guarded geometry evaluation. -/
theorem BootResidence.profileOperands
    (path : BootResidence (F := F) start u slot packet f A pub mac bits initial bank g profile)
    (base : (pub 0).val = start.frame) (dst : f.dst = start.broadcastBase) (length : bits.length = start.header) :
    ProfileOperands F f A packet pub bits profile := by
  obtain ⟨_,_,saved,_,boot,resident⟩ := path
  obtain ⟨input,fr,_,_⟩ := routeInput_room start u slot packet F
  obtain ⟨inputClear,frameClear,copyClear⟩ := arena_pin_clear start u slot packet
  have prep := (ProfileOperands.from_boot boot).prepared (Pins.extendGuess g)
    (F.header_length ▸ inputClear) (base ▸ frameClear) (dst ▸ length ▸ copyClear)
  have copyRoom : f.dst+bits.length ≤ start.next := by
    rw [dst,length]
    unfold StartupArena.next StartupArena.hbase StartupArena.ibase
    omega
  refine ⟨fun j hj => (resident j (by omega)).trans (prep.input j hj),prep.frame.congr ?_,?_,?_⟩
  · intro i hi
    exact congrArg Fin.val (resident ((pub 0).val+i) (by omega))
  · intro i
    exact (resident _ (by have := i.isLt; omega)).trans (prep.extension i)
  · intro i
    exact (resident _ (by have := i.isLt; omega)).trans (prep.header i)

/-- The true reference packet reaches the subsequent public cube scheduler with
its extension intact and with the copied declaration still at its original
broadcast address. The compact rows use the native private and live placements. -/
theorem BootResidence.publishedPins {origin edges cells gap : ℕ} {placed : Memory w}
    (path : BootResidence (F := F) start u slot packet f A pub mac bits initial bank g profile)
    (base : (pub 0).val = start.frame) (dst : f.dst = start.broadcastBase) (length : bits.length = start.header)
    (D : Directory.Layout) (place : (RoutingOutputs.privateLayout start.frame origin edges cells
      D.entries D.description gap).Image (readings profile) D.entries (readings placed)) (room : start.next ≤ origin) :
    let tables := RoutingOutputs.bases origin edges cells D.entries
    let rows := D.directory (Directory.ISA.placement (readings placed) tables.privatePairs)
      (Directory.ISA.placement (readings placed) tables.livePairs)
    BootPins pub f packet.extension bits (Directory.ISA.publish placed start.frame start.next rows) := by
  intro tables rows
  have pins := BootPins.ofProfile (path.profileOperands start u slot packet base dst length) rfl
  have frame := (routeInput_room start u slot packet F).2.1
  have copied : f.dst+bits.length ≤ start.next := by
    rw [dst,length]
    unfold StartupArena.next StartupArena.hbase StartupArena.ibase
    omega
  have apart : (pub 0).val+9 < f.dst := by
    rw [base,dst]
    unfold StartupArena.broadcastBase StartupArena.dense
    omega
  rw [← base] at place ⊢
  exact pins.placedDirectory origin edges cells D.entries D.description gap start.next rows place
    (by omega) (copied.trans room) (base ▸ frame) copied (Or.inl apart)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryBankBirth
section
/-! # The common geometry templates of the installed crossing sites -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open BankPacket Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited InheritedBank InheritedProfile CellSparse Word
open scoped Classical

variable {D m ns ne np : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool)
    (first : Fin D × Bool) (q : Counts e p bin perm)
    (siteID : (output e p bin perm positive first q).layout.Site ↪ Fin ns)
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (binName : S → ℕ) (position : e.Entry → ℕ) (old : p.layout.Site → Site)
    (cuts : p.layout.Site → List Inherited.Slice)

local notation3 "rel(" s ")" => relativeRaw e p bin perm positive first q s edgeID portID
local notation3 "site(" s "," v ")" =>
  roundSites e p bin perm positive first q binName position siteID edgeID portID old cuts (.inr ⟨s,v⟩)

/-- After rewiring into the common frame, a profile site's birth block still
reads its true virtual singleton-cell input and its actual histogram words. -/
theorem profile_emitted (s : S) (r : Unit ⊕ (Fin D × Bool)) :
    emitted e first (rel(s)) (profileNode e r) =
      emitted e first (InheritedProfile.raw e p bin perm positive first q s siteID edgeID portID) (profileNode e r) := by
  have fields := relative_profile_words e p bin perm positive first q s edgeID portID siteID r
  unfold emitted
  rw [funext fields]

/-- All complete fixed-format seed records, with the extra terminal hook rows in
their actual per-terminal order. This is the physical successor site installed by
the combining step, including all its merged box ordinals and shifted bit slots. -/
theorem placed_birth (s : S) (v : TemplateSite e) (off idx : ℕ) :
    let x := Sum.elim (fun b => if b then idx else off) (word e (rel(s)))
    let hooks := match v with
      | .inr (.inl t) => hookRows e p bin perm positive first q s siteID edgeID portID binName t
      | _ => []
    (placedRowsCode e first v).map (RecordCode.read x) ++ hooks.map (fun r => (r.shift off).rebaseBox idx) =
      (site(s,v)).placedRows off idx := by
  intro x hooks
  rw [placedRowsCode_read]
  rcases v with ⟨⟩ | t | ⟨a,v⟩
  · have eqn := profile_emitted e p bin perm positive first q siteID edgeID portID s (.inl ())
    change emitted e first (rel(s)) (.inl ()) = _ at eqn
    rw [eqn]
    simp [hooks,roundSites,originSite,Site.placedRows,Site.rows,profileNode]
  · have eqn := profile_emitted e p bin perm positive first q siteID edgeID portID s (.inr t)
    change emitted e first (rel(s)) (.inr (.inl t)) = _ at eqn
    rw [eqn]
    simp [hooks,roundSites,terminalSite,Site.placedRows,Site.rows,profileNode]
  · rw [PaidSite.relative_emitted e p bin perm positive first q s a v edgeID portID position]
    simp [hooks,roundSites,Site.placedRows]

end Packing.BankJoint

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenTapeRound
section
/-! # A shortening node's complete immutable public tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open CellSparse Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open BankJoint InheritedBank InheritedProfile
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P A : Type} [Fintype P] {bits : P → ℕ} [Fintype A] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
variable (first : Fin D × Bool) (q : Counts e p bin perm) (binName : A → ℕ) (position : e.Entry → ℕ)
private noncomputable abbrev G := (output e p bin perm positive first q).layout
variable {ns ne np : ℕ} (siteID : (G e p bin perm positive first q).Site ↪ Fin ns)
variable (edgeID : (G e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)

/-- Existing history at a retained site. Seed sites start at the current stage. -/
def carriedRows : SiteShape e p A → List Record := Sum.elim (fun v => (old v).rows) (fun _ => [])

/-- New interval rows at the old endpoint, in the physical cut order. -/
def layerRows : SiteShape e p A → List Record :=
  Sum.elim (fun v => (cuts v).map (Slice.record (old v))) (fun _ => [])

/-- Main intrinsic row block of a newly inserted origin, terminal or paid site. -/
noncomputable def birthRows : SiteShape e p A → List Record :=
  Sum.elim (fun _ => []) (fun z => emitted e first (relativeRaw e p bin perm positive first q z.1 edgeID portID) z.2)

/-- A terminal's compact gathered-hook rows follow its main profile checks. -/
noncomputable def terminalRows : SiteShape e p A → List Record
  | .inr ⟨a,.inr (.inl t)⟩ => hookRows e p bin perm positive first q a siteID edgeID portID binName t
  | _ => []

local notation3 "tapes₀" => roundSites e p bin perm positive first q binName position siteID edgeID portID old cuts

/-- Every site in the genuine sewn branch has exactly these four chronological
blocks. Old choices, paid-box rows and the separate clipped terminal checks
retain their physical order. -/
theorem round_rows (v : SiteShape e p A) :
    carriedRows e p old v ++ (layerRows e p old cuts v ++
      (birthRows e p bin perm positive first q edgeID portID v ++
        terminalRows e p bin perm positive first q binName siteID edgeID portID v)) = (tapes₀ v).rows := by
  rcases v with v | ⟨a,⟨⟩ | t | ⟨b,v⟩⟩
  · simp [carriedRows,layerRows,birthRows,terminalRows,roundSites,Site.retain_rows]
  · have he := profile_emitted e p bin perm positive first q siteID edgeID portID a (.inl ())
    simpa [carriedRows,layerRows,birthRows,terminalRows,roundSites,originSite,Site.rows,profileNode] using he
  · have he := profile_emitted e p bin perm positive first q siteID edgeID portID a (.inr t)
    simpa [carriedRows,layerRows,birthRows,terminalRows,roundSites,terminalSite,Site.rows,profileNode] using
      congrArg (· ++ hookRows e p bin perm positive first q a siteID edgeID portID binName t) he
  · simpa [carriedRows,layerRows,birthRows,terminalRows,roundSites] using
      PaidSite.relative_emitted e p bin perm positive first q a b v edgeID portID position

section Joint

variable {R₀ R₁ R₂ R₃ B₀ B₁ B₂ B₃ σ : Type*} [Fintype σ]
variable [Fintype R₀] [Fintype R₁] [Fintype R₂] [Fintype R₃]
variable [Fintype B₀] [Fintype B₁] [Fintype B₂] [Fintype B₃]
variable (S₀ : Schema R₀ B₀) (S₁ : Schema R₁ B₁) (S₂ : Schema R₂ B₂) (S₃ : Schema R₃ B₃)
variable {d : ℕ} (f₀ : Frame σ (Pins R₀ B₀ d)) (f₁ : Frame σ (Pins R₁ B₁ d))
variable (f₂ : Frame σ (Pins R₂ B₂ d)) (f₃ : Frame σ (Pins R₃ B₃ d))

/-- Fixed schema of the carried, newly clipped, seed-main and terminal-hook arrays. -/
def nodeSchema := S₀.append (S₁.append (S₂.append S₃))

/-- Join the four real emitters on their common source table. This frame is independent
of the geometric branch and retains both presence and complete scalar payloads. -/
noncomputable def nodeFrame := appendFrame f₀ (appendFrame f₁ (appendFrame f₂ f₃))

/-- Each component gate list is charged once. Chronological wiring adds no gates. -/
theorem nodeFrame_size : (nodeFrame f₀ f₁ f₂ f₃).size = f₀.size + (f₁.size + (f₂.size+f₃.size)) := by
  simp only [nodeFrame,appendFrame_size]

/-- The owner keys of the public frame can be any common injection of the real sites.
Physical operand addresses still use the actual cable and site ordinals. -/
theorem node_image_key (key : SiteShape e p A ↪ ℕ) (x : σ → Bool)
    (h₀ : S₀.Section (f₀.eval x) key (carriedRows e p old))
    (h₁ : S₁.Section (f₁.eval x) key (layerRows e p old cuts))
    (h₂ : S₂.Section (f₂.eval x) key (birthRows e p bin perm positive first q edgeID portID))
    (h₃ : S₃.Section (f₃.eval x) key
      (terminalRows e p bin perm positive first q binName siteID edgeID portID)) :
    (nodeSchema S₀ S₁ S₂ S₃).Image ((nodeFrame f₀ f₁ f₂ f₃).eval x) key tapes₀ := by
  have z := appendFrame_section S₂ S₃ f₂ f₃ x key _ _ h₂ h₃
  have y := appendFrame_section S₁ (S₂.append S₃) f₁ (appendFrame f₂ f₃) x key _ _ h₁ z
  have whole := appendFrame_section S₀ (S₁.append (S₂.append S₃)) f₀ (appendFrame f₁ (appendFrame f₂ f₃)) x key _ _ h₀ y
  exact Schema.Section.image _ whole tapes₀ (round_rows e p bin perm positive first q binName position siteID edgeID portID old cuts)

/-- On the shared physical source, the four actual public sections form a complete
image of the persistent site programs on this histogram. -/
theorem node_image (x : σ → Bool)
    (h₀ : S₀.Section (f₀.eval x) (siteID.trans Fin.valEmbedding) (carriedRows e p old))
    (h₁ : S₁.Section (f₁.eval x) (siteID.trans Fin.valEmbedding) (layerRows e p old cuts))
    (h₂ : S₂.Section (f₂.eval x) (siteID.trans Fin.valEmbedding) (birthRows e p bin perm positive first q edgeID portID))
    (h₃ : S₃.Section (f₃.eval x) (siteID.trans Fin.valEmbedding)
      (terminalRows e p bin perm positive first q binName siteID edgeID portID)) :
    (nodeSchema S₀ S₁ S₂ S₃).Image ((nodeFrame f₀ f₁ f₂ f₃).eval x) (siteID.trans Fin.valEmbedding) tapes₀ :=
  node_image_key e p bin perm positive first q binName position siteID edgeID portID old cuts
    S₀ S₁ S₂ S₃ f₀ f₁ f₂ f₃ (siteID.trans Fin.valEmbedding) x h₀ h₁ h₂ h₃

end Joint

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankRoundModels
section
/-! # Exact local contraction for every installed site of a combining round

The public interval order determines the list of inherited equality checks.
Permuting that list preserves all observations and thus every weight, while
the profile and paid birth programs directly realize the new physical factors.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep
open InheritedProfile CellSparse
open scoped Classical

/-- Retaining the same cut rows in a different enumeration preserves every signed observation. -/
theorem Site.retain_observe_perm (s : Site) (n : ℕ) {a b : List Slice}
    (h : a.Perm b) (bank : ℕ → Bool) : (s.retain n a).observe bank = (s.retain n b).observe bank := by
  simp only [Site.observe_retain]
  congr 1
  exact propext (forall_congr' fun _ => imp_congr_left h.mem_iff)

/-- The contraction therefore survives reordering the newly emitted intrinsic interval list. -/
theorem Site.retain_value_perm {R : Type*} [AddCommMonoid R] (s : Site) (n : ℕ) {a b : List Slice}
    (h : a.Perm b) (weight : List (Bool × Option ℕ) → R) (input : Fin n → Bool) :
    (s.retain n a).value weight input = (s.retain n b).value weight input := by
  change (∑ g : Fin (s.work+s.incoming) → Bool, ((s.retain n a).observe (bits g input)).elim 0 weight) =
    ∑ g : Fin (s.work+s.incoming) → Bool, ((s.retain n b).observe (bits g input)).elim 0 weight
  exact Finset.sum_congr rfl fun g _ => congrArg (fun o => Option.elim o 0 weight) (s.retain_observe_perm n h (bits g input))

variable {D m ne ns np oe : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P S : Type} [Fintype P] [Fintype S] {bits : P → ℕ} (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (binName : S → ℕ) (position : e.Entry → ℕ) (oldID : p.layout.Edge ↪ Fin oe)
    (siteID : (output e p bin perm positive first q).layout.Site ↪ Fin ns)
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)
    (hin : ∀ v, (old v).incoming = incoming p.layout v) (loc : ∀ v, (old v).Local)
    (sorted : ∀ v, (cuts v).Perm (layerCuts e p bin perm binName positive first q v oldID edgeID portID))

local notation3 "G₀" => (output e p bin perm positive first q).layout
local notation3 "installed₀" => roundSites e p bin perm positive first q binName position siteID edgeID portID old cuts
local notation3 "size₀" => roundSites_incoming e p bin perm positive first q binName position siteID edgeID portID old cuts

include hin loc sorted in
/-- All installed sparse state is local to its finite work and input extents. -/
theorem roundSites_local (v : (G₀).Site) : (installed₀ v).Local := by
  change SiteShape e p S at v
  rcases v with v | ⟨a,(_ | t | ⟨i,v⟩)⟩
  · exact (old v).local_retain (loc v) (cuts v) _
      ((Layer.covers_perm (sorted v) (layer_covers e p bin perm binName positive first q v oldID edgeID portID)).castOld (hin v))
  · exact origin_local e p bin perm positive first q a siteID edgeID portID
  · exact terminal_local e p bin perm positive first q a siteID edgeID portID binName t
  · exact PaidSite.physical_local e p bin perm positive first q a i v edgeID portID position

variable (values : ℕ → K) (paid : ∀ i, values (position i) = e.entry i)
    (models : ∀ v, (old v).Models p.layout oldID portID v (hin v) (fieldWeight values) p.table)

include loc sorted paid models in
/-- Every retained and newly created site's actual program realizes exactly its
field-valued local factor after the full sum over its private auxiliary bits. -/
theorem roundSites_models (v : (G₀).Site) :
    (installed₀ v).Models G₀ edgeID portID v (size₀ v) (fieldWeight values) (output e p bin perm positive first q).table := by
  change SiteShape e p S at v
  rcases v with v | ⟨a,(_ | t | ⟨i,v⟩)⟩
  · intro z x
    exact ((old v).retain_value_perm (incoming G₀ (.inl v)) (sorted v) (fieldWeight values) _).trans
      (retained_models e p bin perm binName positive first q v oldID edgeID portID (old v) (hin v) (loc v)
        (fieldWeight values) (models v) z x)
  · exact origin_models e p bin perm positive first q a siteID edgeID portID (fieldWeight values) (by simp [fieldWeight])
  · exact terminal_models e p bin perm positive first q a siteID edgeID portID binName t (fieldWeight values) (by simp [fieldWeight])
  · exact PaidSite.models_birth e p bin perm positive first q a i v edgeID portID position values paid

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSeedBaseCaps
section
/-!
# Initial public and expanded site caps of the actual wired verifier

The original site has one public box name and a fixed number of grouped ties.
Its private descriptor, single stored factor sweep, replicated work slab and
replicated visits are all charged to the expanded account on the same tile.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover GridPlacement TeamScales Diagonal.ExternalSew

/-- Uniform bound on one plus the original public local record count. -/
def seedPublicBase (degree : ℕ) := 1036*(2*degree+2)+2*degree+4

/-- Uniform bound on one plus the original expanded local record count,
including the full private delivery charged once per repeated copy. -/
def baseMass (degree cap H copies dB : ℕ) :=
  seedPublicBase degree + 12 + 810487*cap + copies*(2*cap+dB+(2*degree+1)*H)

/-- The fixed geometric direction catalog determines one coefficient for both
initial caps, independently of the amount of private verifier data. -/
theorem baseMass_scale (n r q depth degree copies dB : ℕ) (hc : 0 < copies) :
    let A := seedPublicBase degree + 12 + 810489*(11+2*degree) + (2*degree+1) + 1
    let H := seedChannelWidth n r q depth
    seedPublicBase degree ≤ A*copies ∧
    baseMass degree (seedBoxCapacity n r q depth degree) H copies dB ≤ A*copies*(1+H+dB) := by
  intro A H
  have hk : seedBoxCapacity n r q depth degree ≤ (11+2*degree)*H := seedBoxCapacity_le ..
  let B := seedPublicBase degree+12
  have hB : B ≤ B*copies := Nat.le_mul_of_pos_right _ hc
  have hK : 810487*seedBoxCapacity n r q depth degree ≤ copies*(810487*((11+2*degree)*H)) :=
    (Nat.mul_le_mul_left 810487 hk).trans (Nat.le_mul_of_pos_left _ hc)
  have hw := Nat.mul_le_mul_left copies (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hk) dB) ((2*degree+1)*H))
  have hA : seedPublicBase degree ≤ A := by dsimp only [A]; omega
  refine ⟨hA.trans (Nat.le_mul_of_pos_right _ hc),?_⟩
  change B+810487*seedBoxCapacity n r q depth degree+copies*(2*seedBoxCapacity n r q depth degree+dB+(2*degree+1)*H) ≤ _
  apply (Nat.add_le_add (Nat.add_le_add hB hK) hw).trans
  let D := 810489*(11+2*degree)+(2*degree+1)
  have hBD : B ≤ A := by dsimp only [A,B]; omega
  have hDA : D ≤ A := by dsimp only [D,A]; omega
  have h1 : 1 ≤ A := by dsimp only [A]; omega
  calc
    _ = copies*(B+D*H+1*dB) := by dsimp only [D]; ring
    _ ≤ copies*(A+A*H+A*dB) := Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add hBD
      (Nat.mul_le_mul_right _ hDA)) (Nat.mul_le_mul_right _ h1))
    _ = A*copies*(1+H+dB) := by ring

end Packing.DeckGrid

namespace Packing.DeckGrid.WiredWitness

open Cover Crossing Diagonal.CellEntries TeamContraction GridPlacement Shortening Shortening.Adaptive
open Diagonal.ExternalSew GridBoxes BottomReports BottomGridBank Inherited Epoch Epoch.Round PhysicalEpochs
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical


variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (GridHosts.tileCount q depth) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- Use the same decision for product-deck equality in the routed grid and its incidence tests. -/
noncomputable local instance seedBaseDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation "V₀" => GridHosts.tileCount q depth
local notation "width₀" => fun _ : Fin V₀ => GridHosts.inputBlockWidth r n q depth
local notation "lane₀" => GridHosts.wiredLane G V₀ Fintype.card_pos
local notation "pack₀" => routedPacking position W.route (fun _ => le_rfl)
local notation "S₀" => seedSiteCapacity n r q depth
local notation "H₀" => seedChannelWidth n r q depth
local notation "deg" => Fintype.card (Direction q)
local notation "K₀" => seedBoxCapacity n r q depth deg

variable (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {ns ne np qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin ns)
    (edgeID : (W.routedFine position).Edge ↪ Fin ne) (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np)
    (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa)

local notation "site" => W.seedBorn position code siteID edgeID portID channelID groupID

set_option maxHeartbeats 1800000 in
/-- The genuine private birth program pays the fixed public row count and
the complete one-copy static and repeated dynamic cost on its original tile. -/
theorem seedBirth_metrics (c : Fin q → Deck (depth+2)) (copies : ℕ) :
    (site c copies).publicNodes ≤ 1036*(2*deg+2) ∧
    (site c copies).staticNodes ≤ 1036*(2*deg+2)+12+810487*K₀ ∧
    (site c copies).expandedLoad ≤ copies*(2*K₀) := by
  let fine := W.routedFine position
  let b := W.seedStored position code siteID edgeID portID channelID groupID c
  let stride := bottomStride (3*S₀+incoming (W.seedGrouped position) c) S₀
  let N := W.seedGrouped position
  let factors := fun v : {v : fine.Site // cell position W.route v=c} => W.routedRules position (sidecarReport code) v.val
  have hroom := W.seedBorn_room position c
  have hcount : Fintype.card (BottomRepeat.Row N c) ≤ 2*deg+1 := by
    have hinc : Fintype.card (Incident N c) ≤ 2*deg := GridPadding.cayley_ends (step q (depth+2)) c
    let eqv : Attached N c ≃ Unit := Equiv.ofBijective (fun _ => ()) ⟨by
      intro x y _
      apply Subtype.ext
      exact order.injective (x.property.trans y.property.symm),fun _ => ⟨⟨order.symm c,order.apply_symm_apply _⟩,rfl⟩⟩
    have hport : Fintype.card (Attached N c) = 1 := (Fintype.card_congr eqv).trans Fintype.card_unique
    change Fintype.card (Incident N c ⊕ Attached N c) ≤ _
    rw [Fintype.card_sum,hport]
    exact Nat.add_le_add_right hinc 1
  have hlen : b.length ≤ K₀ := (stored_length_le fine (cell position W.route) position pack₀ width₀ order lane₀
    (W.seedLane_aligned position) siteID edgeID portID channelID groupID c factors (3*S₀) S₀
    (W.seed_stride_le position c)).trans hroom
  have hh := born_charges fine (cell position W.route) position pack₀ width₀ order lane₀
    (W.seedLane_aligned position) siteID edgeID portID channelID groupID c factors (3*S₀) S₀ copies
    (W.seed_stride_le position c) (seedDegree W position)
  have hm := hh.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hroom) 1)
  have hs := hh.2.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hroom) 5)
  have bound := BottomRepeat.bornWith_static_charge N channelID groupID c copies (3*S₀) stride b K₀ hm hs
  have pub := BottomRepeat.bornWith_publicNodes N channelID groupID c copies (3*S₀) stride b
  have row : 1+Fintype.card (BottomRepeat.Row N c) ≤ 2*deg+2 := by omega
  refine ⟨pub.trans (Nat.mul_le_mul_left _ row),bound.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ row) _) _),?_⟩
  exact BottomRepeat.bornWith_expandedLoad N channelID groupID c copies (3*S₀) stride b K₀
    ((Nat.le_add_left _ _).trans hroom) hlen

variable (copies dB : ℕ)
local notation "N₀" => seedBundle G q depth order position copies

/-- The two physical accounting modes share the true birth program. The
sparse account omits delivered private tables, while the expanded one
charges every factor, sweep, work lane, visit and padded private bit. -/
noncomputable def seedFields (expanded : Bool) : RecordData N₀ :=
  ⟨fun v => if expanded then (site v copies).staticNodes else (site v copies).publicNodes,
    fun v => (site v copies).expandedLoad + copies*dB⟩

local notation "fields" => W.seedFields position code siteID edgeID portID channelID groupID copies dB

/-- Both local bounds at the original physical tile of each verifier birth
program. All unused channel positions have their true declared widths. -/
theorem seedFields_cell (c : Fin q → Deck (depth+2)) :
    1+localRecords N₀ false (fields false).prior (fields false).payload (fun v => v=c) ≤ seedPublicBase deg ∧
    1+localRecords N₀ true (fields true).prior (fields true).payload (fun v => v=c) ≤ baseMass deg K₀ H₀ copies dB := by
  have hm := W.seedBirth_metrics position code siteID edgeID portID channelID groupID c copies
  rw [seed_localRecords G q depth order position copies false,seed_localRecords G q depth order position copies true]
  simp only [seedFields,boxCost,recordCost,Bool.false_eq_true,ite_false,ite_true,add_zero]
  refine ⟨?_,?_⟩
  · dsimp only [seedPublicBase]
    omega
  · have hg := Nat.mul_le_mul_left copies (seed_capacity_le n r q depth).1
    have bound := Nat.add_le_add hm.2.1 hm.2.2
    dsimp only [baseMass,seedPublicBase]
    nlinarith only [bound,hg]

/-- The original route bank, using any integral lifts of the same numbered
tiles, satisfies the exact sparse and expanded geometric input caps. -/
theorem seedFields_siteCap {K : Type*} (table : (N₀).Tables K) {I : Type} [Fintype I] {L : ℝ}
    (route : SiteRoutes (Pack.mk N₀ table) I (depth+1) L)
    (coord : (Fin q → Deck (depth+2)) ≃ (I → Deck (depth+2)))
    (origins : ∀ v, reduceMove (depth+1) (route.origin v) = coord v) :
    SiteCap route (fields false) false (seedPublicBase deg) ∧
      SiteCap route (fields true) true (baseMass deg K₀ H₀ copies dB) := by
  have test (c : I → Deck (depth+2)) : (fun v => reduceMove (depth+1) (route.origin v) = c) =
      (fun v => v=coord.symm c) := by
    funext v; rw [origins]; exact propext coord.eq_symm_apply.symm
  constructor
  · intro c; rw [test c]
    exact (W.seedFields_cell position code siteID edgeID portID channelID groupID copies dB _).1
  · intro c; rw [test c]
    exact (W.seedFields_cell position code siteID edgeID portID channelID groupID copies dB _).2

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSeedSelectedCaps
section
/-!
# The two final cell thresholds for the actual initialized grid

The numeric bounds already include the full native birth table and the
length of its opaque bit payload. They apply simultaneously to every
processor count in the allowed range and every chosen initial cover level.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover CoverScale TeamScales Filter

/-- Both final thresholds and the input threshold with the published base
budgets substituted. The integral one-plus local-record counts are what
the geometric record recurrence propagates. -/
theorem eventually_seed_actual_caps {α τ : ℝ} (hα : 0 < α) (hα' : α < 1/1000) (hτ : 0 < τ)
    (ht : τ < α/100) {fan C : ℕ} (hfan : 1 ≤ fan) (hc : 1 ≤ C)
    (fanGrowth : τ*Real.logb 2 fan ≤ α) (growth : τ*Real.logb 2 C ≤ α/10)
    (q headerFactor : ℕ) [NeZero q] :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n:ℝ)^ω) →
      ∀ depth, depth+1 = initialDepth (Fin q) r n →
      let degree := Fintype.card (Direction q)
      let H := seedChannelWidth n r q depth
      let cap := seedBoxCapacity n r q depth degree
      let dB := seedDescriptionWidth n r q depth (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)
      let b := width n α
      let T := epochs τ n
      let B := baseMass degree cap H b dB
      5*b*(C^T*seedPublicBase degree) ≤ width n (1/100) ∧
        7*(C^T*B) ≤ width n (1/5) ∧ B ≤ width n (1/5) := by
  let deg := Fintype.card (Direction q)
  let A := seedPublicBase deg + 12 + 810489*(11+2*deg)+(2*deg+1)+1
  obtain ⟨ω,hω,h⟩ := eventually_seed_sewn_caps hα hα' hτ ht hfan hc fanGrowth growth q deg headerFactor A
  refine ⟨ω,hω,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with n hn hn1
  intro r hr hm depth hd degree H cap dB b T B
  have hpos : 0 < b := by
    change 1 ≤ ⌊(n:ℝ)^α⌋₊
    exact Nat.le_floor (by simpa using (Real.one_le_rpow (by exact_mod_cast hn1) hα.le))
  obtain ⟨hp,he⟩ := baseMass_scale n r q depth degree b dB hpos
  exact hn r hr hm depth hd _ _ hp he

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSeedInstalledCaps
section
/-! # Transport of the real birth fields to an installed grid -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Cover Crossing Diagonal.CellEntries TeamContraction GridPlacement Shortening Shortening.Adaptive
open Diagonal.ExternalSew GridBoxes BottomReports BottomGridBank Inherited Epoch Epoch.Round PhysicalEpochs
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (GridHosts.tileCount q depth) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- Use the same decision for product-deck equality in the routed grid and its incidence tests. -/
noncomputable local instance seedInstallDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation "H₀" => seedChannelWidth n r q depth
local notation "deg" => Fintype.card (Direction q)
local notation "K₀" => seedBoxCapacity n r q depth deg

variable (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {ns ne np qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin ns)
    (edgeID : (W.routedFine position).Edge ↪ Fin ne) (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np)
    (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa)


variable (copies dB : ℕ)
local notation "N₀" => seedBundle G q depth order position copies

local notation "fields" => W.seedFields position code siteID edgeID portID channelID groupID copies dB

variable {K : Type*} {p : Pack D (Fin (GridHosts.tileCount q depth)) (fun _ => copies*GridHosts.inputBlockWidth r n q depth) K}

/-- The true initialized fields on a pack whose installed physical layout is
the published grouped wired grid. -/
noncomputable def installedSeedFields (installed : p.layout = N₀) (expanded : Bool) : RecordData p.layout :=
  cast (congrArg RecordData installed.symm) (fields expanded)

/-- A stored input may use any equivalent numbering of the chosen deck
coordinates. Transport the real private birth fields to this physical
layout before propagating the geometric caps. -/
theorem installedSeed_cap {I : Type} [Fintype I] {lev : ℕ} {L : ℝ}
    (installed : p.layout = N₀) (route : SiteRoutes p I lev L)
    (coord : (Fin q → Deck (depth+2)) ≃ (I → Deck (lev+1)))
    (origins : ∀ v, reduceMove lev (route.origin v) = coord (cast (congrArg Crossing.Network.Site installed) v)) :
    SiteCap route (W.installedSeedFields position code siteID edgeID portID channelID groupID copies dB installed false)
      false (seedPublicBase deg) ∧
    SiteCap route (W.installedSeedFields position code siteID edgeID portID channelID groupID copies dB installed true)
      true (baseMass deg K₀ H₀ copies dB) := by
  cases p with
  | mk layout table =>
    change layout = N₀ at installed
    subst layout
    have test (c : I → Deck (lev+1)) :
        (fun v => reduceMove lev (route.origin v) = c) = (fun v => v=coord.symm c) := by
      funext v; rw [origins]; exact propext coord.eq_symm_apply.symm
    constructor
    · intro c; rw [test c]
      exact (W.seedFields_cell position code siteID edgeID portID channelID groupID copies dB _).1
    · intro c; rw [test c]
      exact (W.seedFields_cell position code siteID edgeID portID channelID groupID copies dB _).2

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkRound
section
/-! # Arithmetic widths of the actual selected sewing step

The previous full extents are the work fields of retained sites. Origin,
terminal and paid sites instead receive the intrinsic work of their accepted
histogram. The same fixed circuit works for every physical stage and every
selected branch in its rectangles.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep Shortening.SeedIntervals
open InheritedProfile BankJoint ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m s n ne np w : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {A : Type} [Fintype A] (seed : A ↪ Fin n)
variable {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option A)
variable (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool) (first : Fin D × Bool)
variable (q : Counts e p bin perm) (binName : A → ℕ) (position : e.Entry → ℕ)
variable (oldID : p.layout.Site ↪ Fin s)
local notation3 "G₀" => (output e p bin perm positive first q).layout
variable (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)

local notation3 "installed" => roundSites e p bin perm positive first q binName position (siteRows e p oldID seed)
  edgeID portID old cuts

/-- For every physical site, its program's literal work prefix is exactly the
routed previous extent or the template work computed from this histogram. -/
theorem installed_work (v : (G₀).Site) : (installed v).work =
    Sum.elim (fun t => (old t).size) (fun z => intrinsicWork e (blocks p.layout bin perm m z.1) (q z.1).val z.2) v := by
  rcases v with t | ⟨a,⟨⟩ | t | ⟨i,t⟩⟩
  · rfl
  · exact (work_profile e _ _ (profileCounts_total e _ q a) (.inl ())).symm
  · exact (work_profile e _ _ (profileCounts_total e _ q a) (.inr t)).symm
  · exact (PaidSite.raw_work e i t _ _).symm

variable {σ : Type*} [Fintype σ] (prev : Frame σ (Fin s × Fin w))
variable (counts : Frame σ (A × Option (Fin e.count) × Fin w))

/-- Construct the actual work table using only the previous extent words and
the current matched/profile count words. The gates precede every choice of
physical pack, saved histogram, cut ordering and installed site program. -/
theorem exists_round :
    ∃ f : Frame σ (Fin (siteCapacity e s n) × Fin w),
      f.size ≤ prev.size + counts.size + 2 + Fintype.card A * birthNodes e * (100*(w+1)^2) ∧
      ∀ {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option A)
        (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool) (first : Fin D × Bool)
        (q : Counts e p bin perm) (binName : A → ℕ) (position : e.Entry → ℕ) (oldID : p.layout.Site ↪ Fin s)
        {ne np : ℕ} (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)
        (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice) (x : σ → Bool),
        let state := roundSites e p bin perm positive first q binName position (siteRows e p oldID seed)
          edgeID portID old cuts
        Covers oldID (fun v => (old v).size) prev x →
        (∀ a i, value (fun j => counts.eval x (a,i,j)) = i.elim (blocks p.layout bin perm m a) (q a).val) →
        (∀ v, (state v).size < 2^w) → Covers (siteRows e p oldID seed) (fun v => (state v).work) f x := by
  obtain ⟨born,hs,hborn⟩ := exists_birth e counts
  refine ⟨route e seed prev born,?_,?_⟩
  · have h := route_size e seed prev born
    omega
  · intro P _ bits p bin perm positive first q binName position oldID ne np edgeID portID old cuts x state hp hc room
    let newWork (a : A) (v : TemplateSite e) := intrinsicWork e (blocks p.layout bin perm m a) (q a).val v
    have hwork (v) : (state v).work = Sum.elim (fun t => (old t).size) (fun z => newWork z.1 z.2) v :=
      installed_work e seed p bin perm positive first q binName position oldID edgeID portID old cuts v
    have hnew (a : A) (v : TemplateSite e) : value (fun j => born.eval x ((a,v),j)) = newWork a v := by
      have h := hborn x a v
      dsimp only [Function.comp_def] at h
      simp only [hc,Option.elim_none,Option.elim_some] at h
      apply h
      have hwork' := hwork (.inr ⟨a,v⟩)
      change (state (.inr ⟨a,v⟩)).work = newWork a v at hwork'
      exact hwork'.symm.trans_lt ((Nat.le_add_right _ _).trans_lt (room (.inr ⟨a,v⟩)))
    exact (funext hwork).symm ▸ route_covers e seed prev born p oldID x (fun t => (old t).size) newWork hp hnew

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end
end
end
