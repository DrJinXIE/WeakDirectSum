module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Grouped.G049
public import OAI.Grouped.G034
public import OAI.Grouped.G051
public import OAI.Grouped.G044
public import OAI.Compact.P103
public import OAI.Fused.B0376x0
public import OAI.Grouped.G025
public import OAI.Grouped.G048
public import OAI.Grouped.G001
public import OAI.Grouped.G027
public import OAI.Compact.P031
public import OAI.Grouped.G033
public import OAI.Grouped.G032
public import Mathlib.Data.Nat.Choose.Bounds
public import OAI.Grouped.G053
public import OAI.Grouped.G031
public import OAI.Grouped.G050
public import OAI.Grouped.G039
public import OAI.Grouped.G035
public import OAI.Grouped.G041
public import OAI.Grouped.G043
public import OAI.Grouped.G047
public import OAI.Fused.B0358
public import OAI.Grouped.G004
public import OAI.Grouped.G014
public import OAI.Fused.B0321x0
public import OAI.Grouped.G040

@[expose] public section

-- CLEAN MODULE OAI.Compact.P109
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedFinalTieFrame
section


/-! # Sparse final incidence bindings from the physical cell and site directories

The site prefix lookup reads the output of the same cell allocation scan that
provides the wire and port starts. Each live endpoint has one fixed record
slot, independently of the number of lanes in its word. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing CellAddressCircuit PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)



/-- Endpoint candidates, with the exterior ports following both sides of each cable. -/
abbrev Row (m np : ℕ) := Subdivision.Gates.Old m np

/-- Shared virtual starts, physical starts, and looked-up private work widths. -/
abbrev Front (σ : Type*) (s m np C w : ℕ) :=
  σ ⊕ ((CellAddressViews.View s m np s × Fin w) ⊕
    ((CellAddressViews.View s m np C × Fin w) ⊕ (End m np × Fin w)))

/-- The shared geometry and the physical site prefix selected by each endpoint. -/
abbrev Pins (σ : Type*) (s m np C w : ℕ) := Front σ s m np C w ⊕ (End m np × Fin w)

variable {s m np C d k w : ℕ} {σ : Type*} [Fintype σ]
    (F : Fields s m np C d k w σ) (work : Fin s → Fin w → σ)

/-- The two allocation scans and the endpoint lookup of the private work width. -/
noncomputable def front : Frame σ (Front σ s m np C w) :=
  (parallelFrame (Views.frame F) (parallelFrame (CellAddressViews.frame F) (Layer.prefixFrame F work))).withInput

/-- Read each endpoint's site prefix from the physical allocation scan. -/
noncomputable def sitePrefixes : Frame (Front σ s m np C w) (End m np × Fin w) :=
  PackedLookup.lookup (layout (Fin s) (End m np)) F.sites
    (fun v j => .input (.inr (.inr (.inl (.inr (.inl v),j))))) (fun u j => .input (.inl (F.ptr u j)))

/-- Raw and computed pins consumed by the row selector. -/
noncomputable def pins : Frame σ (Pins σ s m np C w) := (sitePrefixes F).withInput.subst (front F work)

variable (occupied : Fin m → σ) (portUsed : Fin np → Bool)

def ptr (u : End m np) (j : Fin d) : Expr (Pins σ s m np C w) := .input (.inl (.inl (F.ptr u j)))

def different (i : Fin m) : Expr (Pins σ s m np C w) :=
  .not (OAI.Computability.BorderVNP.ParseRecords.eqWord (ptr F (Layer.edgeEnd i true)) (ptr F (Layer.edgeEnd i false)))

def active : Row m np → Expr (Pins σ s m np C w)
  | .inl (i,true) => .input (.inl (.inl (occupied i)))
  | .inl (i,false) => .and (.input (.inl (.inl (occupied i)))) (different F i)
  | .inr p => .const (portUsed p)

/-- Source wires of the nine scalar field expressions. The cell prefix belongs
to the staged site side only. The canonical endpoint already has a cell address. -/
def operand (r : Row m np) (j : Fin w) : Layer.Arg → Expr (Pins σ s m np C w)
  | .work => .input (.inr (Subdivision.Gates.oldEnd r,j))
  | .oldBase => .input (.inl (.inr (.inr (.inr (Subdivision.Gates.oldEnd r,j)))))
  | .clip => .input (.inl (.inr (.inl (.inl (Subdivision.Gates.oldEnd r),j))))
  | .extent => .const false
  | .newBase => .input (.inl (.inr (.inr (.inl (.inl (Subdivision.Gates.oldEnd r),j)))))
  | .width => .input (.inl (.inl (r.elim (fun t => F.edgeWidth t.1 j) (fun p => F.portWidth p j))))

def select : Row m np × Layer.Column d w → Expr (Pins σ s m np C w)
  | (r,.inl ()) => active F occupied portUsed r
  | (r,.inr (.inl j)) => ptr F (Subdivision.Gates.oldEnd r) j
  | (r,.inr (.inr (a,j))) => operand F r j a

/-- Fixed final binding rows on the raw geometry, including actual live zero-width words. -/
noncomputable def inputs : Frame σ (Row m np × Layer.Column d w) :=
  (pins F work).step (select F occupied portUsed)

/-- Number of gates charged to the row selectors after computing both scans and lookups. -/
theorem inputs_size : (inputs F work occupied portUsed).size ≤
    (Views.frame F).size+((CellAddressViews.frame F).size+(Layer.prefixFrame F work).size)+
      (sitePrefixes F).size + (2*m+np)*(1+d+6*w)*(30*d+8) := by
  have hd (i : Fin m) : (different F i).size ≤ 30*d+4 := by
    have h := OAI.Computability.BorderVNP.ParseRecords.eqWord_size (ptr F (Layer.edgeEnd i true)) (ptr F (Layer.edgeEnd i false))
      (fun _ => le_rfl) (fun _ => le_rfl)
    simp only [different,StatementCircuit.Expr.size]; omega
  have hs (a : Row m np × Layer.Column d w) : (select F occupied portUsed a).size ≤ 30*d+8 := by
    rcases a with ⟨⟨i,side⟩ | p,c⟩
    all_goals rcases c with u | j | ⟨a,j⟩
    all_goals try cases u
    all_goals try first | cases side <;> cases a | cases side | cases a
    all_goals simp only [select,active,operand,ptr,StatementCircuit.Expr.size]
    all_goals first | omega | have h := hd i; omega
  have h := Frame.step_size_le (pins F work) (select F occupied portUsed) (30*d+8) hs
  have ha : Fintype.card Layer.Arg = 6 := by decide
  simp only [inputs,pins,Frame.subst_size,Frame.withInput_size,front,parallelFrame_size,Row,
    Subdivision.Gates.Old,Layer.Column,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,
    Fintype.card_bool,Fintype.card_unit,ha] at *
  simpa only [Nat.mul_comm m 2,Nat.add_assoc] using h

/-- The native enable test uses the true live flag and suppresses only a second endpoint of a loop. -/
theorem input_flag (x : σ → Bool) (r : Row m np) :
    (inputs F work occupied portUsed).eval x (r,.inl ()) = true ↔
    r.elim (fun p => x (occupied p.1) = true ∧ (p.2 = true ∨
      value (x ∘ F.ptr (Layer.edgeEnd p.1 true)) ≠ value (x ∘ F.ptr (Layer.edgeEnd p.1 false))))
      (fun p => portUsed p = true) := by
  have diff (i : Fin m) : (different F i).eval ((pins F work).eval x) = true ↔
      value (x ∘ F.ptr (Layer.edgeEnd i true)) ≠ value (x ∘ F.ptr (Layer.edgeEnd i false)) := by
    simp only [different,StatementCircuit.Expr.eval,Bool.not_eq_true',Bool.eq_false_iff,ne_eq]
    apply not_congr
    rw [OAI.Computability.BorderVNP.ParseRecords.eqWord_eval]; simp [wordValue,ptr,pins,front,StatementCircuit.Expr.eval,Function.comp_def]
  rcases r with ⟨i,side⟩ | p
  · have read : (pins F work).eval x (.inl (.inl (occupied i))) = x (occupied i) := by simp [pins,front]
    cases side <;> simp [inputs,select,active,StatementCircuit.Expr.eval,diff,read]
  · simp [inputs,select,active,StatementCircuit.Expr.eval]

/-- The owner field is the actual site pointer, retained for stable site-major ordering. -/
theorem input_owner (x : σ → Bool) (r : Row m np) :
    value (fun j => (inputs F work occupied portUsed).eval x (r,.inr (.inl j))) =
      value (x ∘ F.ptr (Subdivision.Gates.oldEnd r)) := by
  simp [inputs,select,ptr,pins,front,StatementCircuit.Expr.eval,Function.comp_def]

/-- Scalar operands before the final address additions. -/
noncomputable def args (x : σ → Bool) (r : Row m np) (a : Layer.Arg) : ℕ :=
  value (fun j => (inputs F work occupied portUsed).eval x (r,.inr (.inr (a,j))))

/-- The computed site prefix at a real endpoint reads the same physical scan as its canonical word. -/
theorem stage_read (x : σ → Bool) (r : Row m np) (v : Fin s)
    (hv : value (x ∘ F.ptr (Subdivision.Gates.oldEnd r)) = (F.sites v).val) :
    args F work occupied portUsed x r .work =
      value (fun j => (CellAddressViews.frame F).eval x (.inr (.inl v),j)) := by
  let u := Subdivision.Gates.oldEnd r
  have h := PackedLookup.lookup_value (layout (Fin s) (End m np)) F.sites
    (fun (v : Fin s) (j : Fin w) => StatementCircuit.Expr.input (.inr (.inr (.inl (.inr (.inl v),j)))))
    (fun u j => .input (.inl (F.ptr u j))) ((front F work).eval x) (Subdivision.Gates.oldEnd r) v
  have hp : wordValue ((front F work).eval x) (fun j => .input (.inl (F.ptr u j))) = (F.sites v).val := by
    simpa [front,wordValue,StatementCircuit.Expr.eval,Function.comp_def,u] using hv
  simpa only [args,inputs,Frame.step_eval,select,operand,StatementCircuit.Expr.eval,pins,Frame.subst_eval,
    Frame.withInput_eval_inr,sitePrefixes,wordValue,front,parallelFrame_eval_inr,parallelFrame_eval_inl] using h hp

/-- Reading the five remaining inputs uses the work lookup and the two shared
scans. No per-lane circuit appears in this row. -/
theorem other_reads (x : σ → Bool) (r : Row m np) :
    let a := args F work occupied portUsed x r
    let u := Subdivision.Gates.oldEnd r
    a .oldBase = value (fun j => (Layer.prefixFrame F work).eval x (u,j)) ∧
    a .clip = value (fun j => (Views.frame F).eval x (.inl u,j)) ∧
    a .extent = 0 ∧
    a .newBase = value (fun j => (CellAddressViews.frame F).eval x (.inl u,j)) ∧
    a .width = value (fun j => x (r.elim (fun t => F.edgeWidth t.1 j) (fun p => F.portWidth p j))) := by
  simp only [args,inputs,select,operand,pins,front,Frame.step_eval,Frame.subst_eval,
    StatementCircuit.Expr.eval,Frame.withInput_eval_inl,Frame.withInput_eval_inr,parallelFrame_eval_inl,
    parallelFrame_eval_inr,zero_value,true_and]

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.W0059
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalBottomSeedLaneRead
section
/-! # Recovering original fine input bits from the actual retained public input

The supplied region at a bottom site reads copy-major cable slices and the
grouped lane of every attached fine port. The transport from the canonical
public grid to the routed verifier preserves these individual coordinates.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.PowerInput

open Crossing

/-- Transport of a full input along an equality of layouts preserves the
assignment and the exterior values, up to their induced type equalities. -/
theorem cast_coordinates {D : ℕ} {P : Type} {bits : P → ℕ} {N M : Network D P bits}
    (h : N=M) (a : PowerInput M) :
    HEq (Eq.mpr (congrArg PowerInput h) a).edges a.edges ∧
      (Eq.mpr (congrArg PowerInput h) a).ports = a.ports := by
  subst M
  exact ⟨HEq.rfl,rfl⟩

end Diagonal.CellEntries.PowerInput

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse CellAddresses BottomGridBank BottomReports Inherited GridBoxes
open GridPlacement Cover TeamContraction ParseBatch ParseBatchVerifier Prewire
open VPVNP VPVNP.ParseGrammar Diagonal.CellEntries Diagonal.ExternalSew
open scoped Classical
set_option maxHeartbeats 1800000

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- The equality used by the routed seed's actual deck-grid table. -/
noncomputable local instance birthGridEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation "Tile₀" => (Fin q → Deck (depth+2))
local notation "tiles" => GridHosts.tileCount q depth
local notation "lane₀" => GridHosts.wiredLane G tiles Fintype.card_pos
local notation "width₀" => (fun _ : Fin tiles => GridHosts.inputBlockWidth r n q depth)
local notation "net₀" => W.routedFine position
local notation "owner₀" => cell position W.route
local notation "packing₀" => routedPacking position W.route (fun _ => le_rfl)
local notation "grouped₀" => W.seedGrouped position
local notation "wired₀" => wiredGrid G q depth order position

variable {copies : ℕ} (a : PowerInput ((wiredGrid G q depth order position).groupedRepeat
      (fun _ : Fin (Fintype.card (Fin q → Deck (depth+2))) => GridHosts.inputBlockWidth r n q depth) order copies)) (i : Fin copies)

/-- The true bottom-copy pullback gives the indicated slice of every old grid cable. -/
theorem seedCopyInput_edge (e : (W.seedGrid position).Edge) (j : Fin ((W.seedGrid position).width e)) :
    (W.seedCopyInput position a i).edges e j = a.edges e (finProdFinEquiv (i,j)) := by
  let old := PowerInput.groupedCopy (N := wired₀) width₀ lane₀ order i a
  have he : (W.seedCopyInput position a i).edges = old.edges :=
    eq_of_heq (PowerInput.cast_coordinates (W.seedGrid_eq position) old).1
  exact congrFun (congrFun he e) j

/-- The old fine exterior port recovers its numbered bit in the original
processor's grouped word, inside the selected copy. -/
theorem seedCopyInput_port (p : Fin r × Fin (publicWidth G)) (j : Fin 1) :
    (W.seedCopyInput position a i).ports p j =
      a.ports (lane₀ p).1 (finProdFinEquiv (i,(lane₀ p).2)) := by
  let old := PowerInput.groupedCopy (N := wired₀) width₀ lane₀ order i a
  exact congrFun (congrFun (PowerInput.cast_coordinates (W.seedGrid_eq position) old).2 p) j

variable {ne np qe qa : ℕ} (edges : (W.routedFine position).Edge ↪ Fin ne) (ports : (Fin r × Fin (publicWidth G)) ↪ Fin np)
    (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe) (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2))

/-- The native compact fine-supply vector, read from its original repeated
public site input, equals all of the true fine verifier's exposed wires and ports. -/
theorem seedCopyInput_fine :
    scalarFine net₀ owner₀ position packing₀ width₀ order lane₀ (W.seedLane_aligned position)
      edges ports channels groups c copies
      (inputWords (BottomRepeat.wide grouped₀ copies) channels groups c (fun e => a.edges e.val) (fun p => a.ports p.val)) i =
    (suppliedWords net₀ owner₀ c edges ports).symm (publicWords owner₀ position packing₀ c
      (fun e => (W.seedCopyInput position a i).edges e.val) (fun p => (W.seedCopyInput position a i).ports p.val)) := by
  have h := copy_supplied_pull net₀ owner₀ position packing₀ width₀ order lane₀ (W.seedLane_aligned position)
    edges ports channels groups c copies i (fun e => a.edges e.val) (fun p => a.ports p.val)
  refine h.trans (congrArg (suppliedWords net₀ owner₀ c edges ports).symm ?_)
  apply congrArg₂ (publicWords owner₀ position packing₀ c)
  · funext e j
    exact (W.seedCopyInput_edge position a i e.val j).symm
  · funext p j
    exact (W.seedCopyInput_port position a i p.val j).symm

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalBottomSeedCheckedWords
section
/-! # True supplied cable and exterior words of the original passing site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse CellAddresses BottomGridBank BottomReports Inherited GridBoxes
open GridPlacement Cover TeamContraction ParseBatch ParseBatchVerifier Prewire
open VPVNP VPVNP.ParseGrammar Diagonal.CellEntries Diagonal.ExternalSew

open scoped Classical
set_option maxHeartbeats 1600000

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)

/-- Equality of deck tiles in the original supplied-word checker. -/
noncomputable local instance checkedWordDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation "Tile₀" => (Fin q → Deck (depth+2))
local notation "tiles" => GridHosts.tileCount q depth
local notation "lane₀" => GridHosts.wiredLane G tiles Fintype.card_pos
local notation "width₀" => (fun _ : Fin tiles => GridHosts.inputBlockWidth r n q depth)
local notation "net₀" => W.routedFine position
local notation "owner₀" => cell position W.route
local notation "packing₀" => routedPacking position W.route (fun _ => le_rfl)
local notation "grouped₀" => W.seedGrouped position
local notation "wired₀" => wiredGrid G q depth order position
local notation "h₀" => seedChannelWidth n r q depth
variable {ns ne np qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : (Fin r × Fin (publicWidth G)) ↪ Fin np) (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2)) {copies : ℕ} (a : PowerInput ((wiredGrid G q depth order position).groupedRepeat
      (fun _ : Fin (Fintype.card (Fin q → Deck (depth+2))) => GridHosts.inputBlockWidth r n q depth) order copies))
    (birthBank : ℕ → Bool) (i : Fin copies)
local notation "slab" => W.seedSlab position code sites edges ports c
local notation "wide₀" => BottomRepeat.wide grouped₀ copies
local notation "slice₀" => copyInput (H := h₀) (src := fun a : Tile₀ × Direction q => Prod.fst a)
  (dst := fun a => Prod.fst a*step q (depth+2) (Prod.snd a)) net₀ owner₀ position width₀ order channels groups c
local notation "input₀" => inputWords wide₀ channels groups c (fun e => PowerInput.edges a (Subtype.val e)) (fun p => PowerInput.ports a (Subtype.val p))

local notation "wire₀" => channelRead (H := h₀) (src := fun a : Tile₀ × Direction q => Prod.fst a)
  (dst := fun a => Prod.fst a*step q (depth+2) (Prod.snd a)) net₀ owner₀ position width₀ order channels groups c
local notation "port₀" => argumentRead (H := h₀) (src := fun a : Tile₀ × Direction q => Prod.fst a)
  (dst := fun a => Prod.fst a*step q (depth+2) (Prod.snd a)) net₀ owner₀ position width₀ order lane₀
    (W.seedLane_aligned position) channels groups c

/-- The channel and argument words used by the physical original-box test
are exactly the mathematical seed's cable and exterior bits for this copy. -/
theorem seedCopyInput_checkerWords
    (suffix : ∀ j : Fin (incoming wide₀ c), birthBank (copies*(slab).stride+j.val) = input₀ j) :
    wire₀ (slice₀ copies (slab).stride birthBank i) = (fun e => (W.seedCopyInput position a i).edges e.val) ∧
    port₀ (slice₀ copies (slab).stride birthBank i) = (fun p => (W.seedCopyInput position a i).ports p.val) := by
  let narrow := scalarSlice (H := h₀) (src := fun a : Tile₀ × Direction q => Prod.fst a)
    (dst := fun a => Prod.fst a*step q (depth+2) (Prod.snd a)) net₀ owner₀ position width₀ order channels groups c copies input₀ i
  have eqn : slice₀ copies (slab).stride birthBank i = narrow := funext fun k => suffix _
  have words := OAI.Computability.BorderVNP.Packing.FiniteBottom.slice_words (H := h₀) (src := fun a : Tile₀ × Direction q => Prod.fst a)
    (dst := fun a => Prod.fst a*step q (depth+2) (Prod.snd a)) net₀ owner₀ position width₀ order channels groups c
    copies (fun e => a.edges e.val) (fun p => a.ports p.val) i
  rw [eqn]
  let cables := fun e : Incident grouped₀ c => fun j => a.edges e.val (finProdFinEquiv (i,j))
  let arguments := fun p : Attached grouped₀ c => fun j => a.ports p.val (finProdFinEquiv (i,j))
  constructor
  · funext e j
    exact (congrFun words _).trans ((inputWords_wire grouped₀ channels groups c cables arguments e j).trans
      (W.seedCopyInput_edge position a i e.val j).symm)
  · funext p j
    let u : Attached grouped₀ c := ⟨(lane₀ p.val).1,(W.seedLane_aligned position p.val).trans p.property⟩
    exact (congrFun words _).trans ((inputWords_port grouped₀ channels groups c cables arguments u (lane₀ p.val).2).trans
      (W.seedCopyInput_port position a i p.val j).symm)

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalBottomReportHost
section
/-! # The actual retained bottom host of a numbered unary occurrence -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Tracked

open Crossing

/-- A genuine equality of physical layouts transports each power-slot host
by the equality induced on site types. -/
theorem castLayout_power_site {D exp : ℕ} {P Team Param Gadget : Type} [Fintype Team] [Fintype Param]
    {bits : P → ℕ} {N M : Network D P bits} (h : N = M)
    (t : Tracked Team Param Gadget exp N) (w : PowerSlot Team Param exp) :
    (t.castLayout h).words.site w = Eq.mp (congrArg Network.Site h) (t.words.site w) := by
  subst M
  rfl

end Diagonal.CellEntries.Tracked

namespace Packing.DeckGrid.WiredWitness

open Crossing Diagonal.CellEntries Cover TeamContraction ParseBatch ParseBatchVerifier
open GridPlacement Prewire Diagonal.ExternalSew.GridHosts VPVNP VPVNP.ParseGrammar
open scoped Classical
set_option maxHeartbeats 1200000

variable {R r pins link n D q depth t inner g : ℕ} {Edge Gadget : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {state : Fin g}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- The grouped and repeated seed puts the chosen slot at its genuine original
routed fine cell, independently of the hidden wires, leaf and bundle copy. -/
theorem bundle_power_site {copies : ℕ} (z : Fin copies → W.Hidden position) (i : Fin copies)
    (u : WeightSites n g r d) :
    (W.bundle (Gadget := Gadget) position copies z).words.site ((i,()),u) = cell position W.route (W.routedPowerSite position u) := by
  let original := W.seedGrid_eq position
  let t : Tracked Unit _ Gadget _ (W.seedGrid position) := ⟨W.seedTags position (z i),W.seedWords position (z i)⟩
  exact (Tracked.castLayout_power_site original t ((),u)).trans rfl

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalJointSchedule
section
/-! # A simultaneous physical schedule for the border diagonal

The shortening and cube fix the rational scales. The common processor
exponent is reduced to meet all fixed-program bounds. The replication
and candidate-circuit exponents are chosen strictly inside that range.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Packing PackedHistoryCircuit.Normalized Cover Epoch TeamScales

universe u v

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}

theorem EpochScales.copy_rate {S : SiteSchedule e} {a extra : ℕ} (s : EpochScales S a extra) :
    (s.τ : ℝ)*Real.logb 2 (epochCopies S) ≤ (s.α : ℝ) := by
  have h := s.rate (epochCopies_pos S) (epochGrowth_bounds S extra).2.1
  have pos : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  linarith

/-- Exponents and uniform runtime estimates for the same normalized epoch
and fixed machine-size choices. The fourth and fifth integer parameters
bound the packet translator, independent of the later field chart. -/
structure JointSchedule {S : SiteSchedule e} {a extra : ℕ} (s : EpochScales S a extra)
    (E d Q A B j : ℕ) where
  /-- Largest admitted batch exponent. -/
  ω : ℝ
  /-- Exponent of the actual batch size. -/
  ρ : ℝ
  /-- Exponent of the candidate circuit size. -/
  σ : ℝ
  sigma_pos : 0 < σ
  sigma_rho : σ < ρ
  rho_omega : ρ < ω
  parse_gap : 3*ρ < (s.τ:ℝ)/20
  publicWork : WorkBudget s d Q ω
  geometry : GeometryBudget E d (epochCopies S) s.α s.τ ω
  program : ProgramBudget s.α s.τ E d ω
  machine : MachineBudget.{u} s.α s.τ E d A B j ω

/-- Choose the processor exponent after the fixed machine and history bounds
are known. Any additional fixed-program cutoff can be included in the same
choice. Neither stretched-exponential parameter has yet been selected. -/
theorem exists_jointSchedule {S : SiteSchedule e} {a extra : ℕ} (s : EpochScales S a extra)
    (ha : 1 ≤ a) (E d Q A B j : ℕ) {limit : ℝ} (hlimit : 0 < limit) :
    ∃ b : JointSchedule.{u} s E d Q A B j, b.ω ≤ limit := by
  have α0 : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have τ0 : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  obtain ⟨wm,hm,machine⟩ := exists_machineBudget.{u} α0 s.alpha_small τ0 s.tau_small E d A B j
  obtain ⟨wg,hg,geometry⟩ := exists_geometryBudget α0 s.alpha_small τ0 s.tau_small E d (epochCopies S)
  obtain ⟨wp,hp,work⟩ := exists_workBudget s ha d Q
  obtain ⟨wt,ht,program⟩ := exists_programBudget α0 s.alpha_small τ0 s.tau_small E d
  let ω := min limit (min wt (min wp (min wg wm)))
  have hω : 0 < ω := lt_min hlimit (lt_min ht (lt_min hp (lt_min hg hm)))
  let ρ := min ω ((s.τ:ℝ)/60)/2
  have hρ : 0 < ρ := by dsimp [ρ]; exact div_pos (lt_min hω (by positivity)) (by norm_num)
  have hρw : ρ < ω := by
    have h := min_le_left ω ((s.τ:ℝ)/60)
    dsimp [ρ]; linarith
  have gap : 3*ρ < (s.τ:ℝ)/20 := by
    have h := min_le_right ω ((s.τ:ℝ)/60)
    dsimp [ρ]; linarith
  have hus : ω ≤ min wt (min wp (min wg wm)) := min_le_right ..
  have hu := hus.trans (min_le_right ..)
  have hgm := hu.trans (min_le_right ..)
  exact ⟨⟨ω,ρ,ρ/2,by positivity,by linarith,hρw,gap,
    work.shrink (hu.trans (min_le_left ..)), geometry.shrink (hgm.trans (min_le_left ..)),
    program.shrink (hus.trans (min_le_left ..)),machine.shrink (hgm.trans (min_le_right ..))⟩,min_le_left ..⟩

variable {S : SiteSchedule e} {a extra : ℕ} {s : EpochScales S a extra} {E d Q A B j : ℕ}

/-- Use the actual evaluator's 64-register sorter edge type. The subtotal
and occurrence words share the chosen RAM word capacity. -/
noncomputable def JointSchedule.physical (b : JointSchedule.{u} s E d Q A B j) : StretchSchedule :=
  physicalSchedule b.sigma_pos b.sigma_rho (epochCopies S) (epochCopies_pos S)
    (by exact_mod_cast s.tau_pos.le) s.copy_rate (by linarith [s.alpha_small]) 64 (E+1) (E+1) (E+1)

/-- The source multiplicity and all machine widths agree on every positive input. -/
theorem JointSchedule.sizes (b : JointSchedule.{u} s E d Q A B j) {n : ℕ} (hn : 1 ≤ n) :
    let R := teams s.α s.τ (epochCopies S) n
    let w := logWidth (stretch b.ρ n) n^(E+1)
    b.physical.teamsPred n+1 = R ∧ b.physical.link n = link ((s.τ:ℝ)/5) R n ∧
    b.physical.word n = w ∧ b.physical.tally n = w ∧ b.physical.multBits n = w := by
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  apply physicalSchedule_teams
  · exact_mod_cast s.alpha_pos.le
  · exact hn

/-- Calibration precedes all hardware and length choices. The returned
normalized epoch runs on enriched public states, including complete-pin programs. -/
theorem exists_calibrated_scales (K : Type*) [Field K] (e : PaidIdentity F D m)
    (hm : 0 < m) (minimum extra : ℕ) :
    ∃ cube : FixedCube K, minimum ≤ cube.h*cube.b ∧
      ∃ S : SiteSchedule e, (∀ t ≥ S.floor, S.FitsLevels t ∧ S.HasLeaves t ∧ S.RunsEnriched.{v} t) ∧
        Nonempty (EpochScales S (cube.pred+1) extra) := by
  obtain ⟨cube,hc⟩ := exists_fixedCube K minimum
  obtain ⟨S,run⟩ := exists_enriched_executions.{v} e hm
  exact ⟨cube,hc,S,run,exists_epochScales S (cube.pred+1) extra (by omega)⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalJointLength
section
/-! # Simultaneous room on the actual stretched sequence of lengths

The rounded output offset is one below the terminal site depth. This
identifies each program's input cover with the preceding epoch's output.
The chart is selected only after the processor length and ground field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Cover Epoch Packing PackedHistoryCircuit.Normalized TeamScales
open VPVNP MvPolynomial Branch

universe u v

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
variable {S : SiteSchedule e} {a extra : ℕ} {s : EpochScales S a extra} {E d Q A B j : ℕ}

/-- The parse network fits at the largest admitted candidate size. The
geometric estimates use the exact rounded initial and terminal covers. -/
structure LengthBudget (b : JointSchedule.{u} s E d Q A B j) (cut n : ℕ) : Prop where
  replication : (n + stretch b.σ n + 2)^24 ≤ stretch b.ρ n
  parse : ((180000000*(n*stretch b.ρ n)*(Nat.clog 2 (2*n*stretch b.ρ n)+3)^3 : ℕ):ℝ) ≤
    volume s.τ (stretch b.ρ n) n
  teams : 3 ≤ b.physical.teamsPred n+1 ∧ (b.physical.teamsPred n+1:ℕ) ≤ (n:ℝ)^(2*(s.α:ℝ))
  cover : let r := stretch b.ρ n
    let start := CoverScale.initialDepth (Cube D) r n
    let finish := start-S.drop*epochs s.τ n
    S.floor+1 ≤ finish ∧ finish+S.drop*epochs s.τ n = start ∧
    (r:ℝ)*(n:ℝ)^(9/10:ℝ)/CoverScale.factor (Cube D) < CoverScale.sites (Cube D) start ∧
    (CoverScale.sites (Cube D) start:ℝ) ≤ (r:ℝ)*(n:ℝ)^(9/10:ℝ) ∧
    (r:ℝ)*(n:ℝ)^(9/10-(s.α:ℝ)/10)/CoverScale.factor (Cube D) < CoverScale.sites (Cube D) finish
  offsets : let start := CoverScale.initialDepth (Cube D) (stretch b.ρ n) n
    ∀ t < epochs s.τ n, ∃ low ≥ S.floor,
      low+1 = start-S.drop*(t+1) ∧ S.high low = start-S.drop*t
  levels : let start := CoverScale.initialDepth (Cube D) (stretch b.ρ n) n
    let word := fun i => (S.source.pattern i).word
    (∀ t i, Shortening.PublicCapacity.seedDepth word S.last start t i ≤ start+1) ∧
    ∀ t < epochs s.τ n, ∀ i, ∃ z : ℕ, 1 ≤ z ∧
      z+2*word i = Shortening.PublicCapacity.seedDepth word S.last start t i ∧
      cut ≤ z+2*word i+2*word i ∧
      z+2*word i+2*word i =
        Shortening.Adaptive.Levels.level word (Shortening.PublicCapacity.terminalDepth word S.last start t) S.last i.val+1
  localCall : PacketBudgetAt A B j n (stretch b.ρ n)
  logs : (logWidth (stretch b.ρ n) n:ℝ)^d ≤ (n:ℝ)^((s.τ:ℝ)/2000)

theorem JointSchedule.eventually_lengths (b : JointSchedule.{u} s E d Q A B j) (cut : ℕ) :
    ∀ᶠ n : ℕ in atTop, LengthBudget b cut n := by
  have α0 : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have τ0 : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have cov := s.rate (epochCoverLoss_pos S) (epochGrowth_bounds S extra).2.2.1
  have he : (s.τ:ℝ)*Real.logb 2 ((CoverScale.factor (Cube D):ℝ)^S.drop) ≤ (s.α:ℝ)/10 := by
    simpa only [epochCoverLoss,Nat.cast_pow] using cov
  have small : (s.α:ℝ)/10 < 9/10 := by linarith [s.alpha_small]
  have cover := CoverScale.eventually_depths (Cube D) S.drop S.floor τ0.le he small
  have seeds := Shortening.PublicCapacity.eventually_schedule_levels (fun i => (S.source.pattern i).word) S.last
    (Cube D) cut τ0.le he small
  filter_upwards [ParseBatchVerifier.eventually_replication b.sigma_pos b.sigma_rho,
    ParseBatchVerifier.eventually_parse_volume (b.sigma_pos.trans b.sigma_rho) b.parse_gap,
    eventually_many_teams α0 (s.τ:ℝ) (epochCopies_pos S) 3,cover,seeds,
    b.machine.packet.stretched b.rho_omega.le,b.machine.log.stretched b.rho_omega.le,
    eventually_ge_atTop 1] with n rep parse many sites ranges packet logs hn
  let r := stretch b.ρ n
  let start := CoverScale.initialDepth (Cube D) r n
  have hc := sites r (stretch_one ..)
  refine ⟨rep,parse,?_,hc,?_,ranges r (stretch_one ..),packet,logs⟩
  · rw [(b.sizes hn).1]
    exact ⟨many,teams_le (epochCopies_pos S) hn τ0.le s.copy_rate⟩
  · change ∀ t < epochs s.τ n, ∃ low ≥ S.floor,
      low+1 = start-S.drop*(t+1) ∧ S.high low = start-S.drop*t
    intro t ht
    let T := epochs s.τ n
    have cap : S.drop*T ≤ start := by
      have q : start-S.drop*T+S.drop*T=start := hc.2.1
      omega
    have ht' : t+1 ≤ T := ht
    have used := Nat.mul_le_mul_left S.drop ht'
    have floor : S.floor+1 ≤ start-S.drop*T := hc.1
    have hi : S.drop*(t+1) = S.drop*t+S.drop := Nat.mul_succ ..
    have hu : S.drop*t+S.drop ≤ start := hi ▸ used.trans cap
    have back : start-S.drop*(t+1)-1+1 = start-S.drop*(t+1) := by omega
    refine ⟨start-S.drop*(t+1)-1,by omega,by omega,?_⟩
    change (start-S.drop*(t+1)-1+1)+S.drop = start-S.drop*t
    rw [back,hi]
    omega

/-- Every rounded execution in this common range has its genuine calibrated
enriched state program, leaves and terminal bounds at the required absolute level. -/
theorem LengthBudget.epochs {b : JointSchedule.{u} s E d Q A B j} {cut n : ℕ}
    (h : LengthBudget b cut n)
    (run : ∀ z ≥ S.floor, S.FitsLevels z ∧ S.HasLeaves z ∧ S.RunsEnriched.{v} z) :
    let start := CoverScale.initialDepth (Cube D) (stretch b.ρ n) n
    ∀ t < TeamScales.epochs s.τ n, ∃ z, S.high z = start-S.drop*t ∧
      z+1 = start-S.drop*(t+1) ∧ S.FitsLevels z ∧ S.HasLeaves z ∧ S.RunsEnriched.{v} z := by
  intro start t ht
  obtain ⟨z,good,finish,initial⟩ := h.offsets t ht
  exact ⟨z,initial,finish,run z good⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalJointWords
section
/-! # Word capacities on the stretched schedule

All counts of polynomial size in the full batch and length, including the
public tallies and private entry multiplicities, fit the selected word power.
The actual sorter-port estimate bounds that word by the processor length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing PackedHistoryCircuit.Normalized

universe u

/-- A squared logarithmic word transports all fixed polynomials in the
combined input and batch size, with one threshold for every positive batch. -/
theorem eventually_polynomial_words (C d E : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      C*(r*n+1)^d < 2^((logWidth r n)^(E+2)) := by
  filter_upwards [eventually_ge_atTop (2^(C+d+2)),eventually_ge_atTop 1] with n threshold hn
  intro r hr
  let L := logWidth r n
  have logEq : L = Nat.clog 2 (2*n*r) := Shortening.PublicCapacity.public_logWidth n r
  have wide : 2^(C+d+2) ≤ 2*n*r :=
    threshold.trans ((show n ≤ 2*n by omega).trans (Nat.le_mul_of_pos_right _ hr))
  have lower : C+d+2 ≤ L := by
    rw [logEq,← Nat.clog_pow 2 (C+d+2) (by decide)]
    exact Nat.clog_mono_right 2 wide
  have rn : r*n+1 ≤ 2*n*r := by
    rw [Nat.mul_comm r n]
    nlinarith only [Nat.mul_pos hn hr]
  have field : r*n+1 ≤ 2^L := rn.trans (logEq ▸ Nat.le_pow_clog (by decide) _)
  have widen : d*L+2*L ≤ L^2 := by
    have h := Nat.mul_le_mul_right L (show d+2 ≤ L by omega)
    simpa only [Nat.add_mul,pow_two] using h
  have square : C+L*d < L^2 := by rw [Nat.mul_comm L d]; omega
  have width : L^2 ≤ L^(E+2) := Nat.pow_le_pow_right (by omega) (by omega)
  calc
    C*(r*n+1)^d ≤ 2^C*(2^L)^d :=
      Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left field _)
    _ = 2^(C+L*d) := by rw [pow_add,pow_mul]
    _ < 2^(L^(E+2)) := Nat.pow_lt_pow_right (by decide) (square.trans_le width)

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
variable {S : SiteSchedule e} {a extra : ℕ} {s : EpochScales S a extra} {E d Q A B j : ℕ}

/-- The machine, tally, and private-multiplicity words fit their fields and
the true processor ceiling simultaneously. -/
theorem JointSchedule.eventually_word_capacity (b : JointSchedule.{u} s (E+1) d Q A B j) (C k : ℕ) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let value := C*(r*n+1)^k
      logWidth r n ≤ b.physical.word n ∧ b.physical.word n ≤ n ∧
        value < 2^b.physical.word n ∧ value < 2^b.physical.tally n ∧
        value < 2^b.physical.multBits n := by
  filter_upwards [eventually_polynomial_words C k E,(b.machine.ports 1).stretched b.rho_omega.le,
    eventually_ge_atTop 1] with n words ports hn
  let r := stretch b.ρ n
  let L := logWidth r n
  have hr := stretch_one b.ρ n
  have hl : 1 ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from Shortening.PublicCapacity.public_logWidth n r]
    exact (show 1 ≤ Nat.clog 2 2 by decide).trans
      (Nat.clog_mono_right _ (by nlinarith only [Nat.mul_le_mul hn hr] : 2 ≤ 2*n*r))
  have cap : L^(E+2) ≤ n := by
    change 1*TeamContraction.Wires.innerWidth r 64 (L^(E+2)) _ (L^(E+2)+1) ≤ n at ports
    unfold TeamContraction.Wires.innerWidth at ports
    omega
  have fit := words r hr
  exact ⟨Nat.le_self_pow (by omega) _,cap,fit,fit,fit⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalJointPlacement
section
/-! # Simultaneous cell, cube-group and exterior budgets -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing PackedHistoryCircuit.Normalized TeamScales Packing Epoch
open VPVNP BurstRAM TeamContraction

universe u

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {G : PaidIdentity F D m}
variable {S : SiteSchedule G} {a extra : ℕ} {s : EpochScales S a extra} {E d Q A B j : ℕ}

/-- The same rational parameters meet the slack and traffic conditions used
for native label selection and cube-group enumeration. -/
theorem EpochScales.label_slack (s : EpochScales S a extra) :
    (s.τ:ℝ)/5 < (s.α:ℝ)/3 ∧
    24*(s.α:ℝ)*a+1/4 < 1-(s.τ:ℝ)/5 ∧ 8*(s.α:ℝ)*a < 1-(s.τ:ℝ)/5 := by
  have α0 : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have bounds := s.alpha_cube
  have hτ := s.tau_small
  have hs := s.alpha_small
  refine ⟨?_,?_,?_⟩ <;> nlinarith only [α0,bounds,hτ,hs]

/-- Word blocks at the exact input-cover volume fit the literal and exterior
links. Packet padding and loads fit for the actual cube block size. -/
theorem JointSchedule.eventually_placement {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s E d Q A B j) (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let V := CoverScale.sites (Cube D) (CoverScale.initialDepth (Cube D) r n)
      let ξ := (s.τ:ℝ)/5
      let l := Cube.alphabet s.α n
      let X := exterior ξ r n*R
      (∀ slots : ℕ, 0 < slots → slots ≤ r*n → let g := Packing.blockWidth slots V
        0 < g ∧ slots ≤ V*g ∧ g ≤ literal s.α n ∧ g ≤ b.physical.link n) ∧
      ((cube.pred+1:ℕ):ℝ)/l ≤ 1/10^6 ∧ 1024*(10*(M+1)+4)*R ≤ l ∧
      Cube.Physical.blocksFor X (cube.h*cube.b) (l^(cube.pred+1)) *
        (cube.h*cube.b)*(l^(cube.pred+1))^2 ≤ 5*X ∧
      ∀ z : ℕ, z ≤ 3*R*r*literal s.α n → 4096*z ≤ X := by
  have α0 : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have τ0 : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have cap := ExternalSew.eventually_block_fields (Cube D) α0 s.alpha_small τ0.le s.tau_small
    (epochCopies_pos S) s.copy_rate
  have cub := Cube.Physical.eventually_group_charge_room α0 s.label_slack.1 (cube.pred+1)
    (cube.h*cube.b) M cube.block_pos s.label_slack.2.2
  filter_upwards [cap,cub,b.eventually_lengths 0,eventually_ge_atTop 1] with n hb hc fits hn
  let r := stretch b.ρ n
  have hr := stretch_one b.ρ n
  have gr := hc r _ hr (by have := fits.teams.1; omega) fits.teams.2
  exact ⟨hb r hr,gr⟩

/-- A trusted timed or field-valued processor has the correct sorter geometry
and complete literal stream, while the final nonlocal width fits the budget.
All three conclusions refer to the same processor and team parameters. -/
theorem JointSchedule.eventually_program (b : JointSchedule.{u} s E d Q A B j)
    {pc μ g : ℕ} {Qstate Γ : Type} [Fintype Qstate]
    (P : TeamOpcode.Program pc 64 32 8) (lib : Fin 8 → TeamSite.Macro Qstate Γ μ g)
    (physical : UniversalMachine.Program) (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      FieldProcessor.Scale physical pc 64 32 s.α ((s.τ:ℝ)/5) r n (b.physical.teamsPred n)
        (b.physical.word n) (Wires.sortExponent (block ((s.τ:ℝ)/5) n)) ∧
      programStreamAt physical E d s.α C n r ∧
      nonlocalWidthAt s.τ d C S.error ε n r := by
  filter_upwards [(b.program.table P lib physical).stretched b.rho_omega.le,
    (b.program.stream C hC physical).stretched b.rho_omega.le,
    (b.program.nonlocalWidth C S.error ε hC S.error_pos.le hε).stretched b.rho_omega.le]
    with n geom stream nonlocalWidth
  exact ⟨geom _,stream,nonlocalWidth⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPhysicalSchedule
section
/-! # The fixed cube, calibrated epochs and physical program on one stretch schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing PackedHistoryCircuit.Normalized TeamScales VPVNP.BurstRAM

universe u v

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}

/-- Fix the prime-field cube, calibrated shortening and rational exponents.
The later integer overheads may depend on that calibration. All processor and
circuit exponents are fixed before any length, finite branch field or program
input is supplied. The selected schedule uses word power at least two. -/
theorem exists_physical_schedule (K : Type*) [Field K] (e : PaidIdentity F D m)
    (hm : 0 < m) (minimum : ℕ) :
    ∃ cube : FixedCube K, minimum ≤ cube.h*cube.b ∧
    ∃ S : SiteSchedule e, (∀ z ≥ S.floor, S.FitsLevels z ∧ S.HasLeaves z ∧ S.RunsEnriched.{v} z) ∧
    ∀ extra : ℕ, ∃ s : EpochScales S (cube.pred+1) extra,
    ∀ E d Q A T B j H R k : ℕ, ∀ limit : ℝ, 0 < limit →
    ∃ b : JointSchedule.{u} s (E+1) d Q A B j, b.ω ≤ limit ∧
      AdmissibleRange b.ω (PrivateCellBudgetAt A T B j H R k) ∧
      ∀ cut : ℕ, ∀ᶠ n : ℕ in atTop,
        LengthBudget b cut n ∧ PrivateCellBudgetAt A T B j H R k n (stretch b.ρ n) := by
  obtain ⟨cube,hc⟩ := exists_fixedCube K minimum
  obtain ⟨S,run⟩ := exists_enriched_executions.{v} e hm
  refine ⟨cube,hc,S,run,?_⟩
  intro extra
  obtain ⟨s⟩ := exists_epochScales S (cube.pred+1) extra (by omega)
  refine ⟨s,?_⟩
  intro E d Q A T B j H R k limit hlimit
  obtain ⟨v,hv,_,cell⟩ := exists_machineBudget_with_private.{u}
    (by exact_mod_cast s.alpha_pos) s.alpha_small (by exact_mod_cast s.tau_pos) s.tau_small
    (E+1) d A T B j H R k
  obtain ⟨b,hb⟩ := exists_jointSchedule.{u} s (by omega) (E+1) d Q A B j (lt_min hlimit hv)
  have fit := cell.shrink (hb.trans (min_le_right ..))
  exact ⟨b,hb.trans (min_le_left ..),fit,fun cut => (b.eventually_lengths cut).and (fit.stretched b.rho_omega.le)⟩

variable {S : SiteSchedule e} {a extra : ℕ} {s : EpochScales S a extra} {E d Q A B j : ℕ}

/-- The actual frame, record caps, program's complete routing clock, serialized
geometry, sorter lanes and validator fit at one length. The program and costs
precede the common threshold. The tested descriptor, private input and the
counts of its execution may vary afterward. -/
theorem JointSchedule.eventually_runs (b : JointSchedule.{u} s E d Q A B j) (cut c : ℕ)
    (P₁ P₂ : ℝ) (h₁ : 0 ≤ P₁) (h₂ : 0 ≤ P₂)
    {pc μ g : ℕ} {Qstate Γ : Type} [Fintype Qstate]
    (P : TeamOpcode.Program pc 64 32 8) (lib : Fin 8 → TeamSite.Macro Qstate Γ μ g) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let w := b.physical.word n
      LengthBudget b cut n ∧
      historyWorkAt S.fanIn S.rounds d Q s.α s.τ (epochGrowth S extra) P₁ n r ∧
      sewnWorkAt s.α s.τ (epochGrowth S extra) P₁ d n r ∧
      evaluatorWorkAt a d (epochCopies S) s.α s.τ P₁ P₂ n r ∧
      jointGeometryAt P lib E d (epochCopies S) s.α s.τ P₁ P₂ n r ∧
      c*TeamContraction.Wires.innerWidth r 64 w
        (TeamContraction.Wires.sortExponent (block ((s.τ:ℝ)/5) n)) (w+1) ≤ n :=
  (b.eventually_lengths cut).and (((b.publicWork.history P₁ h₁).stretched b.rho_omega.le).and
    (((b.publicWork.sewn P₁ h₁).stretched b.rho_omega.le).and
      (((b.publicWork.evaluator P₁ P₂ h₁ h₂).stretched b.rho_omega.le).and
        (((b.geometry P₁ P₂ h₁ h₂ P lib).stretched b.rho_omega.le).and
          ((b.machine.ports c).stretched b.rho_omega.le)))))

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenGridProcessors
section
/-! # One initial physical tile for every processor in the selected batch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover Packing Filter TeamScales Epoch PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {F : Type} [Field F] {e : PaidIdentity F D m} {S : SiteSchedule e}
    {a extra E degree Q A B j : ℕ} {s : EpochScales S a extra}

/-- The initial cover grows faster than its fixed single-level loss, so
after one common threshold the physical tile list covers the whole batch. -/
theorem JointSchedule.eventually_frozen_grid_processors (b : JointSchedule s E degree Q A B j) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      r ≤ ExternalSew.GridHosts.tileCount (Fintype.card (Cube D)) (CoverScale.initialDepth (Cube D) r n-1) := by
  filter_upwards [b.eventually_lengths 0,eventually_rpow_gap (by norm_num : (0:ℝ)<9/10) (CoverScale.factor (Cube D))]
    with n measured floor
  let r := stretch b.ρ n
  let start := CoverScale.initialDepth (Cube D) r n
  have positive : 0 < start := Nat.succ_pos _
  have tile : ExternalSew.GridHosts.tileCount (Fintype.card (Cube D)) (start-1) = CoverScale.sites (Cube D) start := by
    have h : start-1+2=start+1 := by omega
    simp only [ExternalSew.GridHosts.tileCount,CoverScale.sites,h,Fintype.card_fun,Fintype.card_fin]
  rw [Real.rpow_zero,mul_one] at floor
  have factorPos : (0:ℝ) < CoverScale.factor (Cube D) := by exact_mod_cast zero_lt_one.trans (CoverScale.one_lt_factor _)
  have lower : (r:ℝ) ≤ (CoverScale.sites (Cube D) start : ℝ) :=
    ((le_div_iff₀ factorPos).mpr (mul_le_mul_of_nonneg_left floor (by positivity))).trans measured.cover.2.2.1.le
  change r ≤ ExternalSew.GridHosts.tileCount _ (start-1)
  rw [tile]
  exact_mod_cast lower

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACubeArenaRate
section
/-! # Word width for the length-only cube and routing allocation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube BorderVNP.Cube.Tally Filter

variable {ι : Type*} {scale : ι → ℕ}

/-- A single exponent bounds the scalar on every length in the specified family. -/
def Poly (scale f : ι → ℕ) := ∃ e : ℕ, ∀ i, f i ≤ (scale i+2)^e

/-- Domination preserves a uniform polynomial bound. -/
theorem Poly.mono {f g : ι → ℕ} (h : Poly scale g) (hg : ∀ i, f i ≤ g i) : Poly scale f := by
  obtain ⟨e,he⟩ := h
  exact ⟨e,fun i ↦ (hg i).trans (he i)⟩

/-- Fixed integers are uniformly representable. -/
theorem Poly.const (k : ℕ) : Poly scale (fun _ ↦ k) :=
  ⟨k,fun i ↦ (Nat.lt_two_pow_self (n:=k)).le.trans (Nat.pow_le_pow_left (by omega) _)⟩

/-- Adding two address spans gives another uniformly polynomial span. -/
theorem Poly.add {f g : ι → ℕ} (hf : Poly scale f) (hg : Poly scale g) : Poly scale (fun i ↦ f i+g i) := by
  obtain ⟨e,he⟩ := hf
  obtain ⟨d,hd⟩ := hg
  refine ⟨max e d+1,fun i ↦ ?_⟩
  let B := scale i+2
  have bp : 0 < B := by dsimp [B]; omega
  have a : f i ≤ B^(max e d) := (he i).trans (Nat.pow_le_pow_right bp (le_max_left _ _))
  have b : g i ≤ B^(max e d) := (hd i).trans (Nat.pow_le_pow_right bp (le_max_right _ _))
  change _ ≤ B^(max e d+1)
  rw [pow_succ]
  calc _ ≤ B^(max e d)+B^(max e d) := Nat.add_le_add a b
       _ = B^(max e d)*2 := by omega
       _ ≤ _ := Nat.mul_le_mul_left _ (by dsimp [B]; omega)

/-- Array grids and fixed-width strides preserve uniform polynomial growth. -/
theorem Poly.mul {f g : ι → ℕ} (hf : Poly scale f) (hg : Poly scale g) : Poly scale (fun i ↦ f i*g i) := by
  obtain ⟨e,he⟩ := hf
  obtain ⟨d,hd⟩ := hg
  exact ⟨e+d,fun i ↦ (Nat.mul_le_mul (he i) (hd i)).trans_eq (pow_add ..).symm⟩

/-- The cube dimension is fixed before the length threshold. -/
theorem Poly.pow {f : ι → ℕ} (hf : Poly scale f) (k : ℕ) : Poly scale (fun i ↦ (f i)^k) := by
  obtain ⟨e,he⟩ := hf
  exact ⟨e*k,fun i ↦ (Nat.pow_le_pow_left (he i) k).trans_eq (pow_mul ..).symm⟩

/-- Scalar bounds on the public input sizes. The packet, singleton, pair-view,
owner, address, and receiving-cell allocations are computed from these. -/
structure LengthBounds (scale : ι → ℕ) (H : ι → CubeHeaderInstall.Inputs)
    (cells cables maxRows teams stride : ι → ℕ) : Prop where
  /-- High-water address of the preceding geometry computation. -/
  address : Poly scale (fun i ↦ (H i).header)
  /-- Coordinate alphabet size. -/
  symbols : Poly scale (fun i ↦ (H i).d)
  /-- Number of coordinate rows. -/
  axes : Poly scale (fun i ↦ (H i).a)
  /-- Padded block count. -/
  blocks : Poly scale (fun i ↦ (H i).blocks)
  /-- Maximum declared row word. -/
  cap : Poly scale (fun i ↦ (H i).cap)
  /-- Allocated final cell rows. -/
  cellCount : Poly scale cells
  /-- Public geometric cable capacity. -/
  cableCount : Poly scale cables
  /-- Capacity of the native transmission directory. -/
  rowCount : Poly scale maxRows
  /-- Number of teams. -/
  teamCount : Poly scale teams
  /-- Length-only upper bound on one receiving-cell address range. -/
  cellWidth : Poly scale stride

/-- Every one of the native arrays fits a single polynomial in the original
input and batch sizes, with exponent independent of the individual lengths. -/
theorem LengthBounds.arena (H : ι → CubeHeaderInstall.Inputs) (cells cables maxRows teams stride : ι → ℕ)
    (hbound : LengthBounds scale H cells cables maxRows teams stride) (n b h K s : ℕ) :
    Poly scale (fun i ↦ (⟨H i,n,b,h,K,s,cells i,cables i,maxRows i,teams i,stride i⟩ : Layout).stop) := by
  have choose : Poly scale (fun i ↦ (H i).d.choose 2) := (hbound.symbols.pow 2).mono (fun i ↦ Nat.choose_le_pow _ _)
  dsimp only [Layout.stop,Layout.cellBank,Layout.pairBase,TableLayout.reserveEnd,Layout.records,
    Layout.hostDirectory,Layout.pairDirectory,Layout.ownerBase,Layout.teamTotals,Layout.groupWeights,
    Layout.powerBase,Layout.ordinalBase,Layout.widthBase,Layout.dataMean,Layout.cableMean,Layout.demands,
    Layout.nodes,Layout.heads,Layout.publicBase,Layout.vertexBase,Layout.singleBank,Layout.packetEnd,
    CubeHeaderInstall.bankStop,CubeHeaderInstall.Inputs.packetBase,CubeHeaderInstall.Inputs.entries,
    Layout.vertexCap,Layout.alphabet,Physical.Owned.packetTrials,Layout.pairStride,CubeHeaderInstall.Inputs.volume]
  repeat' first
    | exact hbound.address | exact hbound.symbols | exact hbound.axes | exact hbound.blocks
    | exact hbound.cap | exact hbound.cellCount | exact hbound.cableCount | exact hbound.rowCount
    | exact hbound.teamCount | exact hbound.cellWidth | exact choose | exact Poly.const _
    | apply Poly.add | apply Poly.mul | apply Poly.pow

/-- A polynomially sized joint arena fits the paper's chosen logarithmic
hardware word, uniformly over all positive batch lengths. -/
theorem eventually_arena_word {L : ℕ × ℕ → Layout} (E : ℕ)
    (poly : Poly (fun p : ℕ × ℕ ↦ p.2*p.1) (fun p ↦ (L p).stop)) :
    ∀ᶠ t : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (L (t,r)).stop < 2^((TeamScales.logWidth r t)^(E+2)) := by
  obtain ⟨e,he⟩ := poly
  filter_upwards [Diagonal.eventually_polynomial_words (2^e) e E] with t word
  intro r hr
  have addr : (L (t,r)).stop ≤ (r*t+2)^e := he (t,r)
  have span : r*t+2 ≤ 2*(r*t+1) := by omega
  have bound := Nat.pow_le_pow_left span e
  rw [mul_pow] at bound
  exact (addr.trans bound).trans_lt (word r hr)

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACubeArenaGeometryRate
section
/-! # Polynomial word bounds for the actual cube header following geometry

The source scalars determine the secondary address and the declaration cap.
Bounding these derived quantities uses the geometry allocation and the actual
partition of padded bits into full packet incidences and singleton slots.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube BorderVNP.Cube.Physical CubeHeaderInstall

variable {ι : Type*} {scale : ι → ℕ}

/-- Both summands of the declaration cap are bounded by the ordered product
label pairs and their public padding widths. -/
theorem declarationCap_le (n d blocks b h s : ℕ) :
    declarationCap n d blocks b h s ≤
      (blocks*(d^(n+1))^2)*(h*s)+(d^(n+1))^2*(blocks*(h*b)) := by
  have packets := packet_count n d blocks 1
  simp only [padded,Nat.mul_one] at packets
  have packetBound := (Nat.le_mul_of_pos_right _ (pow_pos (by decide : 0 < 2) n)).trans packets
  have slots := Fintype.card_congr (splitSlot n d blocks (h*b))
  rw [Fintype.card_sum] at slots
  have singles : Fintype.card (SingleSlot n d blocks (h*b)) ≤ (d^(n+1))^2*(blocks*(h*b)) := calc
    _ ≤ Fintype.card (Slot n d blocks (h*b)) := (Nat.le_add_left _ _).trans_eq slots.symm
    _ = _ := by simp [Slot,Label,pow_two]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ packetBound) singles

/-- With the template fixed, the complete declaration cap grows polynomially
in the alphabet and the number of padded blocks. -/
theorem declarationCap_poly {d blocks : ι → ℕ} (n b h s : ℕ)
    (symbols : Poly scale d) (padding : Poly scale blocks) :
    Poly scale (fun i => declarationCap n (d i) (blocks i) b h s) := by
  have z := (symbols.pow (n+1)).pow 2
  exact (((padding.mul z).mul (Poly.const (h*s))).add
    (z.mul (padding.mul (Poly.const (h*b))))).mono (fun _ => declarationCap_le ..)

/-- The native arena size for the header actually installed at the geometry
sentinel is bounded by polynomials in the public length parameters. -/
theorem geometryArena_poly (n b h K s : ℕ)
    (fresh profile gates outputs width word d blocks cells cables rows teams stride : ι → ℕ)
    (hf : Poly scale fresh) (hp : Poly scale profile) (hg : Poly scale gates)
    (ho : Poly scale outputs) (hw : Poly scale width) (hword : Poly scale word)
    (hd : Poly scale d) (hb : Poly scale blocks) (hc : Poly scale cells)
    (hwire : Poly scale cables) (hr : Poly scale rows) (ht : Poly scale teams)
    (hs : Poly scale stride) :
    Poly scale (fun i =>
      (⟨geometryInputs (fresh i) (profile i) (gates i) (outputs i) (width i) (word i)
          (d i) n (blocks i) b h s,n,b,h,K,s,cells i,cables i,rows i,teams i,stride i⟩ : Layout).stop) := by
  apply LengthBounds.arena
  refine ⟨?_,hd,Poly.const (n+1),hb,declarationCap_poly n b h s hd hb,hc,hwire,hr,ht,hs⟩
  have base := ((Poly.const 8).add ((Poly.const 4).mul hg)).add ((Poly.const 2).mul hp)
  have output := ho.mul (hw.add (Poly.const 1))
  have workspace := (base.add output).mul (hword.add (Poly.const 2))
  exact (hf.add workspace).mono (fun _ => GeometryAdvice.Allocation.stop_le ..)

/-- The hardware word occurring in the geometry allocation is itself a
polynomially bounded scalar for every fixed logarithmic power. -/
theorem scheduleWord_poly (order batch : ι → ℕ) (E : ℕ) :
    Poly (fun i => batch i*order i) (fun i => (TeamScales.logWidth (batch i) (order i))^E) := by
  apply Poly.pow
  refine ⟨2,fun i => ?_⟩
  change TeamScales.logWidth (batch i) (order i) ≤ (batch i*order i+2)^2
  rw [Shortening.PublicCapacity.public_logWidth]
  have le : Nat.clog 2 (2*order i*batch i) ≤ 2*order i*batch i :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  calc
    _ ≤ 2*order i*batch i := le
    _ = 2*(batch i*order i) := by ring
    _ ≤ (batch i*order i+2)^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)

/-- Polynomially bounded words fit the selected logarithmic-power machine
simultaneously for every admissible instance of a sufficiently large length. -/
theorem Poly.eventually_word (order batch value : ι → ℕ) (E : ℕ)
    (space : Poly (fun i => batch i*order i) value) :
    ∃ N : ℕ, ∀ i, N ≤ order i → 1 ≤ batch i →
      value i < 2^((TeamScales.logWidth (batch i) (order i))^(E+2)) := by
  obtain ⟨e,he⟩ := space
  obtain ⟨N,word⟩ := Filter.eventually_atTop.mp (Diagonal.eventually_polynomial_words (2^e) e E)
  refine ⟨N,fun i orderLarge batchPos => ?_⟩
  have bound := Nat.pow_le_pow_left (show batch i*order i+2 ≤ 2*(batch i*order i+1) by omega) e
  rw [mul_pow] at bound
  exact ((he i).trans bound).trans_lt (word _ orderLarge _ batchPos)

/-- A single threshold works for every admissible geometric arena, including
multiple choices of geometry or batch at the same input length. -/
theorem eventually_geometry_word (order batch : ι → ℕ) (L : ι → Layout) (E : ℕ)
    (space : Poly (fun i => batch i*order i) (fun i => (L i).stop)) :
    ∃ N : ℕ, ∀ i, N ≤ order i → 1 ≤ batch i →
      (L i).stop < 2^((TeamScales.logWidth (batch i) (order i))^(E+2)) :=
  space.eventually_word order batch _ E

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.W0083
section


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedReaderChosen
section
/-! # The chosen lead team's typed chart entry on a genuine signed prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier
open DiagonalResidueRAM ResidueRates VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader
open RoutingISA.Evaluator CompactMachine CellMacro.Generator BorderVNP.Cube DiagonalTallyMaterialize
open scoped Classical BigOperators

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {R : CommonField G aux q k s ord} {chart : AdvisedBranch R}
    [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
    {T r mult w pin : ℕ} (reader : ChosenReader chart (T+1) r mult w w pin)

local notation "par" => pairedTableParameters (k+1) s
local notation "J" => G.Entry ⊕ ι
local notation "query" => Board.Physical par pin w J
local notation "guess" => Guess (Fin par) reader.gridRank (Nat.clog 2 R.p+1) (Nat.clog 2 R.p)
local notation "bits" => (par+2)*pin

/-- Build the typed chart receipt on the lead team's actual chosen finish,
starting at its real boot, its real pin choice and its checked operand rows.
Only the column sums are identified with the mathematical path tally: a
routing assignment can change which team carries an individual power bit. -/
noncomputable def readerImageOfPacketFinish {dim b h C z n sites t link inner length B : ℕ}
    {id : TableEntry dim b h C z → ℕ} {gen : Fragment IO} {Edge : Type}
    (S : PositiveTeam id gen n w) (p : S.Prefix) (ok : S.tallyReturns p)
    (l : SignedTaskArena.Layout) (A : StartupArena) (pdim : l.p.parameters=par)
    (gdim : Fintype.card J=l.p.report.gadgets) (teams : l.cube.teams=T+1)
    (raw subt : ℕ) (extension : Fin 81 → Word w) (W : Wiring T sites t bits link inner length Edge)
    (star : ℕ) (ext : Exterior T sites link → Bool) (row col : Fin bits → Bool)
    (f : BroadcastFrame) (off copied : ℕ) (hdr : List Bool)
    (os : List Operand) (rows : Fin (T+1) → Fin (par+Fintype.card J) → ℕ)
    (bank : Bank w) (selected : Memory w) (es : List (TeamRAM.Event w))
    (tally : Tally (Fin (T+1)) (Fin par) J B) :
    let u := Fintype.card query
    let v := Fintype.card guess
    let start := l.entry w u v reader.gates
    let packet := reader.nativePacket (l.valuation w) start A.ibase A.hbase l.tallyBits extension
    let pins := W.pinLayout 0 A.ibase A.hbase star
    let mac := install gen n S.routines
    let ar := l.after.arenaFor os.length raw (par+Fintype.card J) (T+1) 0 subt
    BootHeaderState (W.processorFields 0 col ext A.ibase A.hbase star) f ⟨off,copied,A.dense⟩
      packet S.pub hdr S.bank S.memory →
    (S.pins p.1).val.1.flatMap TeamRAM.Event.choices=List.ofFn row →
    S.pub 20=word w start → (S.pub 0).val=A.frame →
    pins.stride<2^w → sites*(W.program.length+t)<2^w → bits ≤ sites*(W.program.length+t) →
    Pins.LoopFits w pins → Pins.Separated pins →
    A.next ≤ l.cube.header.header → bits ≤ A.count → packet.entry.length*w ≤ A.copied →
    l.endAddress w u v reader.gates < 2^w → os.length ≤ l.after.bound.operands →
    ReaderKept A packet.entry.length bits S.memory (S.pins p.1).val.2.2 p.2.val.2.2 →
    Runs S.pub mac (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
      (cellBank S.pub mac p.2.val.2.1 p.2.val.2.2) p.2.val.2.2 es bank selected →
    (∀ a < l.after.start, a ≠ (S.pub 0).val+35 → selected a=p.2.val.2.2 a) →
    DiagonalTallyRAM.AlignedAllocationInput ar S.pub selected os (DiagonalTallyRAM.broadcast subt rows) l.after.descriptors →
    (∀ c, ar.localRow os c.val=rows 0 c) →
    (∀ i c,rows i c<2^subt) → (∀ c, ∑ i,rows i c<2^w) →
    (∀ c, (∑ i,rows i c)=∑ i, DiagonalTallyRAM.tallyRow (tally.numberScalars (Fintype.equivFin J)) i c) →
    ReaderImage reader S.pub (S.finish p ok).val.2.2 row col tally.exponents (fun x ↦ ∑ a : Fin (T+1),tally.counts a x) := by
  intro u v start packet pins mac ar loaded tape operand frame stride extent width loop separate
    geometry index advice endFit cap before prepared keep input counts small total columns
  have pk : packet.entry.length = 6+3*reader.gates+u := payload_length ..
  have room := l.reader_room A geometry index (pk ▸ advice) endFit
  have dimEq : l.dim=par+Fintype.card J := by rw [SignedTaskArena.Layout.dim,pdim,gdim]
  obtain ⟨retained,sums⟩ := S.reader_finish p ok l A packet.entry.length bits raw _ _ 0 subt os rows
    bank selected es dimEq teams prepared keep input counts small total frame advice index geometry cap before
  apply readerImageOfTypedPacketTally reader l A pdim gdim extension W star ext row col f off copied S.pub mac
    hdr S.bank S.memory (S.finish p ok).val.2.2 (S.pins p.1) tape tally loaded operand frame room.1
    stride extent width loop separate retained room.2.1 room.2.2.1 room.2.2.2 endFit
  intro c j hj
  rw [←columns]
  exact sums c j hj

/-- Specialization to the basic signed task extension. -/
noncomputable abbrev readerImageOfFinish {dim b h C z n sites t link inner length B : ℕ}
    {id : TableEntry dim b h C z → ℕ} {gen : Fragment IO} {Edge : Type}
    (S : PositiveTeam id gen n w) (p : S.Prefix) (ok : S.tallyReturns p)
    (l : SignedTaskArena.Layout) (A : StartupArena) (pdim : l.p.parameters=par)
    (gdim : Fintype.card J=l.p.report.gadgets) (teams : l.cube.teams=T+1)
    (raw subt : ℕ) (old : Fin 81 → Word w) :=
  readerImageOfPacketFinish (sites := sites) (t := t) (link := link) (inner := inner) (length := length)
    (B := B) (Edge := Edge) reader S p ok l A pdim gdim teams raw subt (l.extension raw 0 subt old)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFinalTiePhysical
section
/-! # Final binding operands on a real sparse terminal network

The represented terminal directory supplies both absolute starts of each
equality. Its actual staging lengths and the region-end markers give the
range of every address, including the end of an empty word. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing Shortening.PublicCapacity CellAddresses CellAddressCircuit CellAddressPhysical
open ParseBatchSort VPVNP.VerifierNetwork Subdivision.Gates

open scoped Classical

variable {D np C d k w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
    {s : Shape} (rows : Rows s N) (ports : P ↪ Fin np) (cell : N.Site → Fin C) (state : N.Site → Site)
    {σ : Type*} [Fintype σ] (F : Fields s.sites s.edges np C d k w σ)
    (work : Fin s.sites → Fin w → σ) (occupied : Fin s.edges → σ) (portUsed : Fin np → Bool)
    {x : σ → Bool}

local notation3 "aux" => fun u => (state u).size

variable (rep : Represents N cell (fun u => (state u).size) rows.site rows.edge ports F x)
    (fit : ∀ c, guessedSize N cell c + siteSize N cell c (fun u => (state u).size) + suppliedSize N cell c < 2^w)
    (hin : ∀ v, (state v).incoming = incoming N v)
    (hw : ∀ v, value (x ∘ work (rows.site v)) = (state v).work)
    (v : N.Site) (r : Placement.Row N v)
local notation3 "here" => (⟨v,rfl⟩ : {t : N.Site // cell t = cell v})
local notation3 "name" => nameOld rows ports v r
local notation3 "a" => args F work occupied portUsed x (nameOld rows ports v r)

omit [Fintype P] [Fintype σ] in
include rep in
/-- The public slot names its true site, with source-first interpretation on loops. -/
theorem named_owner : value (x ∘ F.ptr (oldEnd name)) = (F.sites (rows.site v)).val :=
  old_ptr rows ports F (Views.EndpointData.of_rep N F rows.site rows.edge ports rep) v r

omit [Fintype σ] in
include rep hin in
private theorem incoming_fit (u : N.Site) : incoming N u < 2^w := by
  have h : (state u).size < 2^w := (rep.stage u).symm.trans_lt (value_lt _)
  change (state u).work + (state u).incoming < 2^w at h
  rw [← hin u]; omega

include rep fit in
private theorem physical_read :
    value (fun j => (CellAddressViews.frame F).eval x (.inl (oldEnd name),j)) =
      Placement.physicalStart N cell (cell v) rows.edge ports state here r := by
  cases r with
  | inl e =>
    obtain ⟨e,incident⟩ := e
    by_cases hs : N.src e = v
    · subst v
      change value (fun j => (CellAddressViews.frame F).eval x (.inl (Layer.edgeEnd (rows.edge e)
        (decide (N.src e = N.src e))),j)) = _
      rw [decide_eq_true (rfl : N.src e = N.src e)]
      exact CellAddressViews.source_value N cell aux rows.site rows.edge ports F rep fit e
    · have hd := incident.resolve_left hs
      subst v
      change value (fun j => (CellAddressViews.frame F).eval x (.inl (Layer.edgeEnd (rows.edge e)
        (decide (N.src e = N.dst e))),j)) = _
      rw [decide_eq_false hs]
      exact CellAddressViews.dest_value N cell aux rows.site rows.edge ports F rep fit e
  | inr p =>
    obtain ⟨p,rfl⟩ := p
    exact CellAddressViews.port_value N cell aux rows.site rows.edge ports F rep fit p

include rep fit hin hw in
/-- The six public scalar operands contain both genuine cell addresses and the entire width. -/
theorem operands :
    a .work = siteBase N cell (cell v) rows.site aux here ∧
    a .oldBase = (state v).work ∧
    a .clip = Placement.localStart N rows.edge ports v r ∧
    a .extent = 0 ∧
    a .newBase = Placement.physicalStart N cell (cell v) rows.edge ports state here r ∧
    a .width = Placement.width N v r := by
  have ptr := named_owner rows ports cell state F rep v r
  obtain ⟨workAt,virtual,zero,physical,width⟩ := other_reads F work occupied portUsed x name
  have data := Views.EndpointData.of_rep N F rows.site rows.edge ports rep
  have localFit := incoming_fit rows ports cell state F rep hin
  refine ⟨(stage_read F work occupied portUsed x name (rows.site v) ptr).trans
    (CellAddressViews.site_value N cell aux rows.site rows.edge ports F rep fit v),
    workAt.trans ((Layer.prefix_value F work x _ _ ptr).trans (hw v)),virtual.trans ?_,zero,
    physical.trans (physical_read rows ports cell state F rep fit v r),width.trans ?_⟩
  · cases r with
    | inl e => exact Views.incident_value N F rows.site rows.edge ports data localFit v e
    | inr p => exact Views.attached_value N F rows.site rows.edge ports data localFit v p
  · cases r with
    | inl e => exact rep.edge e.val
    | inr p => exact rep.port p.val

include rep fit hin hw in
/-- No address relocation remains when this serialized row is appended to its owning site. -/
theorem command_eq :
    Layer.command a = Placement.tie N cell (cell v) rows.site rows.edge ports state here r := by
  obtain ⟨base,workAt,localAt,zero,physical,width⟩ :=
    operands rows ports cell state F work occupied portUsed rep fit hin hw v r
  simp only [Layer.command,base,workAt,localAt,zero,physical,width,zero_add,← Nat.add_assoc,Placement.tie]

include rep fit hin hw in
/-- The end of each occupied word fits the corresponding field of the serialized command. -/
theorem address_room :
    a .work + (a .oldBase+a .clip) < 2^w ∧ a .extent+a .newBase < 2^w := by
  obtain ⟨base,workAt,localAt,zero,physical,_⟩ :=
    operands rows ports cell state F work occupied portUsed rep fit hin hw v r
  have staged := Placement.stagedStart_end_le N cell (cell v) rows.site rows.edge ports state here (hin v) r
  have real := Placement.physicalStart_end_le N cell (cell v) rows.edge ports state here r
  have endFit := fit (cell v)
  dsimp only at staged real
  rw [base,workAt,localAt,zero,physical,zero_add]; omega

/-- One uniform compiled frame before the actual terminal network, placement and work widths
are known. It emits the actual nine absolute words on every represented branch. -/
theorem emit (one : 1 < 2^w) :
    ∃ f : Frame σ (Row s.edges np × (Unit ⊕ (Fin d ⊕ Fin 9 × Fin w))),
      f.size ≤ (inputs F work occupied portUsed).size + 1 + (2*s.edges+np)*(4500*(w+1)^2) ∧
      (∀ x r, f.eval x (r,.inl ()) = (inputs F work occupied portUsed).eval x (r,.inl ())) ∧
      (∀ x r j, f.eval x (r,.inr (.inl j)) = (inputs F work occupied portUsed).eval x (r,.inr (.inl j))) ∧
      ∀ (x : σ → Bool) {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
        (rows : Rows s N) (ports : P ↪ Fin np) (cell : N.Site → Fin C) (state : N.Site → Site),
      Represents N cell (fun u => (state u).size) rows.site rows.edge ports F x →
      (∀ c, guessedSize N cell c + siteSize N cell c (fun u => (state u).size) + suppliedSize N cell c < 2^w) →
      (∀ v, (state v).incoming = incoming N v) →
      (∀ v, value (x ∘ work (rows.site v)) = (state v).work) →
      ∀ v (r : Placement.Row N v),
        List.ofFn (fun i => (Layer.kind i,value (fun j => f.eval x (nameOld rows ports v r,.inr (.inr (i,j)))))) =
          marked (Placement.tie N cell (cell v) rows.site rows.edge ports state ⟨v,rfl⟩ r) := by
  obtain ⟨f,cost,active,owner,fields⟩ := Layer.emit d w (inputs F work occupied portUsed)
  refine ⟨f,?_,active,owner,?_⟩
  · simpa only [Row,Subdivision.Gates.Old,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
      Fintype.card_fin,Nat.mul_comm s.edges 2] using cost
  · intro x D P inst bits N rows ports cell state rep fit hin hw v r
    have room := address_room rows ports cell state F work occupied portUsed rep fit hin hw v r
    have cmd := command_eq rows ports cell state F work occupied portUsed rep fit hin hw v r
    exact (fields x (nameOld rows ports v r) one room.1 room.2).trans (congrArg marked cmd)

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFinalTieWork
section
/-! # Reading final work prefixes from the returned geometry itself

The terminal geometry publishes each full staging extent. Subtracting its
site's true incoming width recovers the work prefix for final ties directly
on those output pins, including sites with an empty private or incoming part.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing Shortening.PublicCapacity ParseBatchSort VPVNP.VerifierNetwork
open CellAddressCircuit CellAddressPhysical CellAddresses Word Subdivision.Gates
open scoped Classical

variable {s m np C d k w : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m np C d k w σ)

private noncomputable def workSource : Frame σ (Fin s × Bool × Fin w) :=
  (Views.frame F).withInput.select fun z =>
    if z.2.1 then .inr (.inr (.inr (2,z.1)),z.2.2) else .inl (F.auxWidth z.1 z.2.2)

/-- Recover all work widths from the full extents and virtual incidence markers on the same geometry. -/
theorem recover :
    ∃ f : Frame σ (Fin s × Fin w), f.size ≤ (Views.frame F).size+1+s*3*(100*(w+1)^2) ∧
      ∀ x i, value (fun j => f.eval x (i,j)) =
        value (x ∘ F.auxWidth i) - value (fun j => (Views.frame F).eval x (.inr (.inr (2,i)),j)) := by
  let expr : WidthExpr Bool := .binary .sub (.field false) (.field true)
  obtain ⟨f,hs,he⟩ := WorkWords.exists_words (workSource F) id (fun _ => expr)
  refine ⟨f,?_,?_⟩
  · simpa [workSource,expr,WidthExpr.nodes] using hs
  · intro x i
    let a := fun t => value (fun j => (workSource F).eval x (i,t,j))
    have ha : a false = value (x ∘ F.auxWidth i) := by simp [a,workSource,Function.comp_def]
    have hb : a true = value (fun j => (Views.frame F).eval x (.inr (.inr (2,i)),j)) := by simp [a,workSource]
    have fit : expr.Fits w a := ⟨value_lt _,value_lt _,(Nat.sub_le _ _).trans_lt (value_lt _)⟩
    have eval : expr.eval a = a false-a true := rfl
    exact (he x i fit).trans (eval.trans (congrArg₂ Nat.sub ha hb))

/-- Raw geometry pins retained beside the recovered site work words. -/
def retained : Fields s m np C d k w (σ ⊕ (Fin s × Fin w)) where
  sites := F.sites
  cells := F.cells
  owner u j := .inl (F.owner u j)
  ptr u j := .inl (F.ptr u j)
  edgeWidth u j := .inl (F.edgeWidth u j)
  auxWidth u j := .inl (F.auxWidth u j)
  portWidth u j := .inl (F.portWidth u j)

/-- The work-pin prefix leaves all geometry representations available in the same frame. -/
theorem retained_rep {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (aux : N.Site → ℕ) (sites : N.Site ↪ Fin s) (edges : N.Edge ↪ Fin m)
    (ports : P ↪ Fin np) (f : Frame σ (Fin s × Fin w)) (x : σ → Bool)
    (rep : Represents N cell aux sites edges ports F x) :
    Represents N cell aux sites edges ports (retained F) (f.withInput.eval x) := by
  constructor
  all_goals first
    | simpa only [retained,Function.comp_def,Frame.withInput_eval_inl] using rep.owner
    | simpa only [retained,Function.comp_def,Frame.withInput_eval_inl] using rep.src
    | simpa only [retained,Function.comp_def,Frame.withInput_eval_inl] using rep.dst
    | simpa only [retained,Function.comp_def,Frame.withInput_eval_inl] using rep.attach
    | simpa only [retained,Function.comp_def,Frame.withInput_eval_inl] using rep.edge
    | simpa only [retained,Function.comp_def,Frame.withInput_eval_inl] using rep.stage
    | simpa only [retained,Function.comp_def,Frame.withInput_eval_inl] using rep.port
    | simpa only [retained,Function.comp_def,Frame.withInput_eval_inl] using rep.edgeHole
    | simpa only [retained,Function.comp_def,Frame.withInput_eval_inl] using rep.stageHole
    | simpa only [retained,Function.comp_def,Frame.withInput_eval_inl] using rep.portHole

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (state : N.Site → Site)
    (sites : N.Site ↪ Fin s) (edges : N.Edge ↪ Fin m) (ports : P ↪ Fin np)
    {x : σ → Bool}

/-- On every represented final network the recovered prefix is the current program's exact work size. -/
theorem recover_value (rep : Represents N cell (fun u => (state u).size) sites edges ports F x)
    (hin : ∀ v, (state v).incoming = incoming N v)
    (f : Frame σ (Fin s × Fin w)) (hf : ∀ i, value (fun j => f.eval x (i,j)) =
      value (x ∘ F.auxWidth i)-value (fun j => (Views.frame F).eval x (.inr (.inr (2,i)),j))) :
    WorkWords.Covers sites (fun u => (state u).work) f x := by
  have h := Views.EndpointData.of_rep N F sites edges ports rep
  have fit (v : N.Site) : incoming N v < 2^w := by
    rw [← hin v]
    exact (Nat.le_add_left (state v).incoming (state v).work).trans_lt
      ((rep.stage v).symm.trans_lt (value_lt _))
  constructor
  · intro v
    rw [hf,rep.stage,Views.input_size N F sites edges ports h fit,← hin v,Site.size,Nat.add_sub_cancel]
  · intro i hi
    rw [hf,rep.stageHole i hi,Nat.zero_sub]

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFinalTieSewn
section
/-! # Live final binding slots on the actual sewn endpoint directory

Internal occupation comes from the returned route, independently of its
cable widths. The extra four-slot rectangle uses the same exterior probe as
the exported endpoint and width fields. Grouped exterior ports fill their
entire static rectangle. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing Shortening Shortening.PublicCapacity Cover Cover.AddressCircuit PackedHistoryCircuit
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical


/-- Occupied exterior probes are precisely the stable ordinals of true cables. -/
theorem exterior_present (p : Params) (hp : p.Valid) (i : Fin p.slots) :
    (p.record i).live = true ↔ i ∈ Set.range (p.ordinal hp) := by
  have row := FourSlot.row_live_iff hp.block hp.small (by omega : p.literal+p.R*p.link ≤ 2*p.literal+p.R*p.link)
    hp.room (p.key i)
  constructor
  · intro active
    obtain ⟨c,he⟩ := row.mp active
    refine ⟨c,(FourSlot.slotOrdinal _ _).symm.injective ?_⟩
    exact ((FourSlot.slotOrdinal _ _).symm_apply_apply _).trans he
  · rintro ⟨c,rfl⟩
    exact row.mpr ⟨c,((FourSlot.slotOrdinal _ _).symm_apply_apply _).symm⟩

/-- Fixed pin of each occupied endpoint of the combined terminal cable table. -/
def sewnPresent {old : ℕ} {σ : Type*} (p : Params) (occupied : Fin old → σ) (i : Fin (old+p.slots)) : σ ⊕ Bool :=
  (finSumFinEquiv.symm i).elim (fun j => .inl (occupied j)) (fun j => .inr (p.record j).live)

/-- The complete live incidence flag on the actual combined sparse fields. -/
theorem sewn_present {old : ℕ} {σ γ E : Type*} [Fintype σ] [Fintype γ] (p : Params) (hp : p.Valid)
    (edgeID : E ↪ Fin old) (occupied : Fin old → σ) (source : Frame γ σ) (x : γ → Bool)
    (h : ∀ i, source.eval x (occupied i) = true ↔ i ∈ Set.range edgeID) (i : Fin (old+p.slots)) :
    (withSewnFields source).eval x (sewnPresent p occupied i) = true ↔
      i ∈ Set.range (mergedEdges p hp edgeID) := by
  obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective i
  cases a with
  | inl j =>
    simp only [withSewnFields,Frame.subst_eval,constants_eval,sewnPresent,Equiv.symm_apply_apply,Sum.elim_inl,h]
    constructor
    · rintro ⟨e,rfl⟩; exact ⟨.inl e,rfl⟩
    · rintro ⟨e,he⟩
      cases e with
      | inl e => exact ⟨e,Sum.inl.inj (finSumFinEquiv.injective he)⟩
      | inr c =>
        have falseEq : (Sum.inr (p.ordinal hp c) : Fin old ⊕ Fin p.slots) = .inl j := finSumFinEquiv.injective he
        cases falseEq
  | inr j =>
    simp only [withSewnFields,Frame.subst_eval,constants_eval,sewnPresent,Equiv.symm_apply_apply,Sum.elim_inr,
      id_eq,exterior_present p hp]
    constructor
    · rintro ⟨c,rfl⟩; exact ⟨.inr c,rfl⟩
    · rintro ⟨e,he⟩
      cases e with
      | inr c => exact ⟨c,Sum.inr.inj (finSumFinEquiv.injective he)⟩
      | inl e =>
        have falseEq : (Sum.inl (edgeID e) : Fin old ⊕ Fin p.slots) = .inr j := finSumFinEquiv.injective he
        cases falseEq

/-- Every grouped exterior port has a live row, including its zero-use fiber. -/
theorem grouped_port_present (p : Params) (j : Fin ((p.R+1)*p.sites)) :
    (true = true) ↔ j ∈ Set.range (finProdFinEquiv.toEmbedding : FreeBlock p.R p.sites ↪ _) :=
  ⟨fun _ => ⟨finProdFinEquiv.symm j,finProdFinEquiv.apply_symm_apply j⟩,fun _ => rfl⟩

/-- Pin of the cable occupancy returned by the actual retained route computation. -/
def routePresent {q d V E w b : ℕ} {Move : Type*} (i : Fin E) : TerminalCells.Wires Move q d V E w b :=
  OAI.Computability.BorderVNP.PackedHistoryCircuit.TerminalCells.routed (.inl (i,.inl ()))

/-- The original occupancy bits remain available through the true terminal allocation frame. -/
theorem route_present {D q d w C b : ℕ} {P K σ : Type*} {I : Type} {bits : P → ℕ} [Fintype σ] [Fintype I]
    (enum : Fin q ≃ I) (number : (I → Deck (d+1)) ≃ Fin C) (cf : C ≤ 2^b)
    (N : Pack D P bits K) {L : ℝ} (r : SiteRoutes N I d L) {s : Shape}
    (rows : Rows s N.layout) (dummy : Fin s.edges → N.layout.Site)
    (route : Frame σ (RouteRows.Pins (allowedMoves I L) q (d+1) s.sites s.edges w))
    (aux : Frame σ (Fin s.sites × Fin w)) (x : σ → Bool)
    (ready : RouteRows.Ready enum N r rows dummy (route.eval x)) (i : Fin s.edges) :
    (TerminalCells.boundFrame enum number cf route aux).eval x (routePresent i) = true ↔ i ∈ Set.range rows.edge := by
  simpa only [TerminalCells.boundFrame,routePresent,OAI.Computability.BorderVNP.PackedHistoryCircuit.TerminalCells.routed,Frame.subst_eval,constants_eval,Sum.elim_inl,
    Frame.withInput_eval_inl,parallelFrame_eval_inl] using ready.present i

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnWireRoute
section
/-! # Retained cable fragments on a real routed terminal assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.WireFragments

open Crossing Shortening Shortening.PublicCapacity Cover PackedHistoryCircuit Inherited Inherited.WorkWords
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport VPVNP.VerifierNetwork
open scoped Classical

variable {D q d w C b n : ℕ} {A P K : Type} [Fintype A] {I : Type} [Fintype I] {bits : A → ℕ}
    (enum : Fin q ≃ I) (number : (I → Deck (d+1)) ≃ Fin C) (cf : C ≤ 2^b)
    (L : Pack D A bits K) {dist : ℝ} (r : SiteRoutes L I d dist) {s : Shape} (rows : Rows s L.layout)
    (dummy : Fin s.edges → L.layout.Site) (ports : A ↪ Fin n) (vf : s.sites ≤ 2^w)
    (hosts widths : Fin n → ℕ) {σ : Type} [Fintype σ]
    (route : Frame σ (RouteRows.Pins (allowedMoves I dist) q (d+1) s.sites s.edges w))
    (aux : Frame σ (Fin s.sites × Fin w)) (x : σ → Bool)
    (p : Params) (hp : p.Valid) (lane : P ↪ Σ a, Fin (bits a))
    {physical : PublicPort p.R p.processors p.literal p.link ≃ P}
    (h : BlockHosts (FineView.layout L.layout lane) physical p.g) (name : ℕ → ℕ → ℕ)
local notation3 (prettyPrint := false) "F" => TerminalCells.fields (Move:=allowedMoves I dist) (q:=q) (d:=d) (E:=s.edges) vf cf hosts widths
local notation3 (prettyPrint := false) "source" => TerminalCells.boundFrame enum number cf route aux
local notation3 (prettyPrint := false) "after" => withSewnFields source
local notation3 (prettyPrint := false) "wire" => sewnFrame F p name FinalTies.routePresent
local notation3 (prettyPrint := false) "cell" => fun v => number (reduceMove d (r.origin v))
local notation3 (prettyPrint := false) "part" => wireInterval L.layout lane h.bundle (fun _ : FreeBlock p.R p.sites => p.g)
  h.groupOwner rows.edge ports (mergedEdges p hp rows.edge) finProdFinEquiv.toEmbedding

/-- A true physical route directory supplies both endpoint scans, the cable
presence flags and the numerical site names needed by every retained-wire fragment. -/
theorem routed_siteRuns (ready : RouteRows.Ready enum L r rows dummy (route.eval x))
    (portAddr : ∀ z, hosts (ports z) = (rows.site (L.layout.attach z)).val)
    (portWidth : ∀ z, widths (ports z) = bits z) (portRoom : ∀ i, widths i < 2^w)
    (portHole : ∀ i ∉ Set.range ports, widths i=0) (amount : L.layout.Site → ℕ)
    (covered : WorkWords.Covers rows.site amount aux x)
    (host : ∀ (u : Fin (p.R+1)) i, i < p.sites → name u.val i = (rows.site (h.host (u,i))).val)
    (groupRoom : p.g < 2^w) (oldFit : ∀ v, incoming L.layout v < 2^w)
    (newFit : ∀ v, incoming (finalLayout p h) v < 2^w) (v : L.layout.Site) :
    (Fragment.siteRuns (rows.site v).val (Fragment.list ((wire).eval ((after).eval x)))).Perm
      (((Finset.univ.toList : List (Incident L.layout v)).map (part v)).filter (fun a => decide (0<a.width))) := by
  have checked := TerminalCells.route_represents enum number L r rows dummy ports vf cf hosts widths
    portAddr portWidth portRoom portHole route aux x ready amount covered.live covered.hole
  have post := frame_represents p hp L.layout lane h cell amount rows.site rows.edge ports F source x checked name host groupRoom
  have previous : (after).eval x ∘ Sum.inl = (source).eval x := by
    funext z; simp only [withSewnFields,Frame.subst_eval,constants_eval,Function.comp_apply,Sum.elim_inl]
  have data : Views.EndpointData L.layout F rows.site rows.edge ports ((after).eval x ∘ Sum.inl) := by
    rw [previous]
    exact Views.EndpointData.of_rep L.layout F rows.site rows.edge ports checked
  have used (i : Fin s.edges) : (after).eval x (.inl (FinalTies.routePresent i)) = true ↔ i ∈ Set.range rows.edge := by
    have read := congrFun previous (FinalTies.routePresent i)
    change (after).eval x (.inl (FinalTies.routePresent i)) = (source).eval x (FinalTies.routePresent i) at read
    rw [read]
    exact FinalTies.route_present enum number cf L r rows dummy route aux x ready i
  rw [List.filter_map]
  exact sewn_siteRuns L.layout rows.site rows.edge ports F p name FinalTies.routePresent hp lane h ((after).eval x)
    data (Views.EndpointData.of_rep _ _ _ _ _ post) oldFit newFit used v Finset.univ.toList
    Finset.univ.nodup_toList (fun z => by simp)

end Packing.SewnField.WireFragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnFragmentFields
section
/-! # Physical input shared by the two terminal interval directories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open Crossing Inherited CellAddressCircuit Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport

/-- Cable and port pointers on both sides of exterior sewing, evaluated on one actual
Boolean assignment. The incidence counts bound every singleton prefix sum. -/
structure FieldReads {D s m n C d k w : ℕ} {A P σ : Type} [Fintype A] {bits : A → ℕ}
    (L : Network D A bits) (p : Params) (hp : p.Valid) (lane : P ↪ Σ a, Fin (bits a))
    {physical : PublicPort p.R p.processors p.literal p.link ≃ P} (hosts : BlockHosts (FineView.layout L lane) physical p.g)
    (siteID : L.Site ↪ Fin s) (edgeID : L.Edge ↪ Fin m) (portID : A ↪ Fin n)
    (F : Fields s m n C d k w σ) (name : ℕ → ℕ → ℕ) (present : Fin m → σ) (word : σ ⊕ Bool → Bool)
    (extent : L.Site → ℕ) : Prop where
  /-- The constant false input of the combined source. -/
  zero : word (.inr false) = false
  /-- Genuine physical pointers and widths before sewing. -/
  before : Views.EndpointData L F siteID edgeID portID (word ∘ Sum.inl)
  /-- Genuine physical pointers and widths after sewing. -/
  after : Views.EndpointData (finalLayout p hosts) (FieldExport.fields F p name) siteID (mergedEdges p hp edgeID)
    finProdFinEquiv.toEmbedding word
  /-- All original incidence ranges fit in the selected word width. -/
  oldRoom : ∀ v, incoming L v < 2^w
  /-- All final incidence ranges fit in the selected word width. -/
  newRoom : ∀ v, incoming (finalLayout p hosts) v < 2^w
  /-- The whole old private site extent occupies the retained prefix of its new staging bank. -/
  retained : ∀ v, ParseBatchSort.value ((word ∘ Sum.inl) ∘ F.auxWidth (siteID v)) = extent v
  /-- The full post-sewing extent fits the same word width. -/
  stagedRoom : ∀ v, extent v + incoming (finalLayout p hosts) v < 2^w
  /-- A retained physical cable occupies exactly its original stable row. -/
  occupied : ∀ i, word (.inl (present i)) = true ↔ i ∈ Set.range edgeID

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorSignedRouteValue
section
/-! # Exact field contraction after the distributed routing return

The genuine installer and owned-group paths exhaust the private words over
the received common broadcast. Their local continuation clocks begin at the
actual returned memory. An unused slot with a nonzero end kills its whole
team product. On the remaining paths, the local validators and the scalar
calls compute the corresponding public word's field value.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout.SignedRouteReceipt

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter
open Padding.Banks NativeIntervals FiniteEvaluator RoutingISA VPVNP.BurstRAM
open scoped BigOperators Classical

set_option synthInstance.maxSize 4096
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable {V : FieldRawLayout L S} {R : ℕ} {raw : V.Raw R} {codec : Cells.Codec} (a : SignedRouteReceipt V R raw codec)

local notation "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "group" => V.owners R (Sigma.fst (Prod.fst raw))
local notation "enc" => nativeWordsEquiv L.bitWidth L.supply (Sigma.fst (Prod.fst raw)) axis group
local notation "Choice" => CubeTriple.Fiber (Sigma.snd (Prod.fst raw))
local notation "lib" => Cells.library F codec
local notation "ret" => Cells.terminals F codec
local notation "fuel" => CompactMachine.nativeClock (SignedRouteReceipt.length a)

/-- One genuine return of the installed field deck and owned-group traversal per team. -/
abbrev Returns := (u : Fin (R+1)) → Evaluator.Returns (CubeTriple.installGroups a.table)
  (a.pub u) a.macros (a.regs u) (a.original u)

/-- The returned physical history for a particular private assignment, including
the actual choice bits, charged local clock, signed input addresses and native bank words. -/
structure Reached (f : Choice) (paths : a.Returns) : Prop where
  trace : ∀ u, DiagonalResidueRAM.TraceOK (paths u).val.1 (((enc f.val).2 u).val) (paths u).val.1.length
  cost : ∀ u, traceCost (paths u).val.1 ≤ (CubeDeck.install a.table).slots+
    V.ownedTicks R raw a.header a.profile a.cells a.cables a.maxRows a.stride a.pub u
  prepared : ∀ u, CubePacket.Prepared (a.inputs f u) (a.pub u) (paths u).val.2.2
  sources : ∀ u, CubePacket.Sources (a.inputs f u) (a.signedArena.tasks u.val (readings (a.pub u) 0) (a.offsets u) (a.control u))
  views : ∀ u x, group (x.row axis).1=u →
    (V.bankData R (V.withPrivate R raw f) a.arena.header.packetBase a.arena.singleBank).Holds (paths u).val.2.2 x

variable (interval : NativeIntervals.Layout) (dir : ℕ → ℕ)
variable (paths : a.Returns)
local notation "ram" => fun u : Fin (R+1) => Prod.snd (Prod.snd (Subtype.val (paths u)))
local notation "pad" => fun u : Fin (R+1) => Padding.Layout.fromFrame (Fin.val (SignedRouteReceipt.pub a u 0)) (readings (ram u))

/-- Input words checked by the padding guards even on rejecting paths. They
are independent of the existence of a passing report or cell-call continuation. -/
structure PaddingReads where
  /-- Actual inputs of the four opening instructions at each team. -/
  stage : Fin (R+1) → OpenSuffix.Inputs
  ready : ∀ u, OpenSuffix.Ready (stage u) (a.pub u 0).val (readings (ram u)) a.w
  packets : ∀ u, (pad u).packets=a.arena.header.packetBase
  singles : ∀ u, (pad u).singles=a.arena.singleBank
  header : ∀ u, Padding.TailHeader axis group Fin.valEmbedding u (pad u) (readings (ram u))
    (fun j => dir (interval.widths+j)) L.blocks L.bitWidth L.copies L.alternatives L.supply

variable {row : Fin L.count ↪o Fin interval.count} {cells : L.Cell ↪ ℕ} {hz : L.alphabet^(L.dimension+1)=interval.alphabet}
variable {before : ℕ → ℕ}
variable (physical : PhysicalRows N L.cell interval before L.order row cells L.label (productCode L.dimension L.alphabet interval.alphabet hz))
variable (widths : interval.Image before interval.count dir)
variable (bank : Ports bits) (prep : Code)

local notation "assembled" => Code.seq (openCells (SignedRouteReceipt.table a)) (Code.seq prep privateReturns)

/-- Native per-team source records required only once every unused bit of the
recovered public assignment passes. The record carries the report-path
bijection, operand reads, call budgets and finite field labels. -/
noncomputable abbrev TeamPreparation (f : Choice) (u : Fin (R+1)) :=
  OwnedContinuation.PreparedTeam V R (V.withPrivate R raw f) bank (V.publicFiberEquiv R raw f).val u
    a.header a.profile a.cells a.cables a.maxRows a.stride a.table a.params codec prep (a.pub u)
    (paths u).val.2.1 (paths u).val.2.2 a.length (a.ticks u-traceCost (paths u).val.1) a.burst a.clock

include physical widths in
/-- The product at this reached native family is the public word's value,
including vanishing when a nonzero padded end fails at its responsible team. -/
theorem private_product (f : Choice) (reach : a.Reached f paths) (head : a.PaddingReads interval dir paths) (hw : 0<a.w)
    (passing : FieldSiteDirectory.pinsPass L (V.owners R) (V.withPrivate R raw f).1 →
      ∀ u, Nonempty (a.TeamPreparation paths bank prep f u)) :
    (∏ u, boundedWeight (a.pub u) lib ret fuel (OwnedContinuation.codeFor prep) (paths u).val.2.1 (paths u).val.2.2
      (a.ticks u-traceCost (paths u).val.1) a.burst a.clock)=V.publicValue R bank (V.publicFiberEquiv R raw f).val := by
  let next := V.withPrivate R raw f
  let z := (V.publicFiberEquiv R raw f).val
  have decode : V.readPublic R z=next.1 := V.readPublic_fiber R raw f
  have seen (u : Fin (R+1)) (v : View L.dimension L.alphabet L.blocks (L.copies*L.bitWidth))
      (owns : group (v.row axis).1=u) : (V.bankData R next (pad u).packets (pad u).singles).Holds (ram u) v := by
    rw [head.packets u,head.singles u]
    exact reach.views u v owns
  have guards := V.padding_valid_iff R next physical widths a.pub ram hw seen head.header
  rw [V.public_eq_owned R a.table a.fixed bank z,decode]
  by_cases ok : FieldSiteDirectory.pinsPass L (V.owners R) next.1
  · rw [ite_eq_left ok]
    apply Finset.prod_congr rfl
    intro u _
    obtain ⟨team⟩ := passing ok u
    exact team.passing_public a.fixed decode (reach.prepared u) ((guards.mpr ok) u)
  · rw [ite_eq_right ok]
    obtain ⟨u,fail⟩ := not_forall.mp (mt guards.mp ok)
    exact Finset.prod_eq_zero (Finset.mem_univ u) (OwnedContinuation.rejected_stage (F:=F) (a.pub u) a.length
      (paths u).val.2.1 (paths u).val.2.2 codec prep (head.stage u) (head.ready u) (a.ticks u-traceCost (paths u).val.1)
      a.burst a.clock fail)

/-- Reindex the complete reached history family by the accepted word fiber.
The attained prefix certifies the exact memory and residual clock at each team. -/
theorem sum_reached
    (localValue : ∀ f (h : a.Returns), a.Reached f h →
      (∏ u, boundedWeight (a.pub u) lib ret fuel (OwnedContinuation.codeFor prep) (h u).val.2.1 (h u).val.2.2
        (a.ticks u-traceCost (h u).val.1) a.burst a.clock)=V.publicValue R bank (V.publicFiberEquiv R raw f).val) :
    letI := Fintype.ofEquiv _ (V.publicFiberEquiv R raw)
    (∏ u, boundedWeight (a.pub u) lib ret fuel assembled (a.regs u) (a.original u) (a.ticks u) a.burst a.clock)=
      ∑ z : V.PublicFiber R raw, V.publicValue R bank z.val := by
  let := Fintype.ofEquiv _ (V.publicFiberEquiv R raw)
  obtain ⟨E,actual,value⟩ := a.product_stage prep
  rw [value]
  refine (Finset.sum_congr rfl fun f _ => ?_).trans ((V.publicFiberEquiv R raw).sum_comp (fun z => V.publicValue R bank z.val))
  have cut := (actual f).1
  exact localValue f (E f) ⟨fun u => (cut u).1,fun u => (cut u).2.1,fun u => (cut u).2.2.1,
    fun u => (cut u).2.2.2.1,fun u => (cut u).2.2.2.2⟩

include physical widths in
/-- The all-team field weight of the remaining actual native program is the
sum over exactly the checked public words with this declaration and these
transmitted common lists. The theorem applies to the executed preparation
code and its selected slot-zero decoder. -/
theorem value_stage (hw : 0<a.w)
    (padding : ∀ f (h : a.Returns), a.Reached f h → Nonempty (a.PaddingReads interval dir h))
    (passing : ∀ f (h : a.Returns), a.Reached f h → FieldSiteDirectory.pinsPass L (V.owners R) (V.withPrivate R raw f).1 →
      ∀ u, Nonempty (a.TeamPreparation h bank prep f u)) :
    letI := Fintype.ofEquiv _ (V.publicFiberEquiv R raw)
    (∏ u, boundedWeight (a.pub u) lib ret fuel assembled (a.regs u) (a.original u) (a.ticks u) a.burst a.clock)=
      ∑ z : V.PublicFiber R raw, V.publicValue R bank z.val := by
  apply a.sum_reached bank prep
  intro f h reached
  obtain ⟨head⟩ := padding f h reached
  exact a.private_product interval dir h physical widths bank prep f reached head hw (passing f h reached)

include physical widths in
/-- On the program's actual entry point the chosen cell decoder fixes its
preparation instructions. In particular, the sparse driver uses its native
fragment collection, bucketing and physical exterior encoder. -/
theorem value_for (hw : 0<a.w)
    (padding : ∀ f (h : a.Returns), a.Reached f h → Nonempty (a.PaddingReads interval dir h))
    (passing : ∀ f (h : a.Returns), a.Reached f h → FieldSiteDirectory.pinsPass L (V.owners R) (V.withPrivate R raw f).1 →
      ∀ u, Nonempty (a.TeamPreparation h bank (prepareTasksFor codec) f u)) :
    letI := Fintype.ofEquiv _ (V.publicFiberEquiv R raw)
    (∏ u, boundedWeight (a.pub u) lib ret fuel (.seq (openCells a.table) (.seq (prepareTasksFor codec) privateReturns))
      (a.regs u) (a.original u) (a.ticks u) a.burst a.clock)=∑ z : V.PublicFiber R raw, V.publicValue R bank z.val :=
  a.value_stage interval dir physical widths bank (prepareTasksFor codec) hw padding passing

end FiniteDiagonal.FieldRawLayout.SignedRouteReceipt

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorSignedRouteSplit
section
/-! # The owned-group traversal inside a returned field route

Splitting a returning installer and traversal at the instruction boundary
recovers the actual intermediate registers and memory. The installer makes
no private choices, so the traversal carries the entire private tape.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Tally RoutingISA VPVNP.BurstRAM

variable {Team F : Type*} [Fintype F] (ar : CubeArena.Layout)
variable (table : TableEntry ar.n ar.b ar.h ar.K ar.s → F)
variable {w : ℕ} {pub : Team → Arg → Word w} {mac : Team → TeamOpcode.Macros w 8}
variable {regs : Team → Bank w} {original : Team → Memory w}
variable (paths : ∀ u, Evaluator.Returns (installGroups table) (pub u) (mac u) (regs u) (original u))

structure SplitAt (u : Team) where
  middleRegs : Bank w
  mem : Memory w
  first : List (TeamRAM.Event w)
  last : List (TeamRAM.Event w)
  events : (paths u).val.1=first++last
  installed : Runs (pub u) (mac u) (CubeDeck.install table) (regs u) (original u) first middleRegs mem
  traversed : Runs (pub u) (mac u) (TeamRows.ownedGroups ar.n ar.b ar.h ar.K ar.s) middleRegs mem last
    (paths u).val.2.1 (paths u).val.2.2

noncomputable def splitAt (u : Team) : SplitAt ar table paths u := Classical.choice (by
  obtain ⟨s,m,es,fs,eq,first,last⟩ := Runs.seq_iff.mp (paths u).property
  exact ⟨⟨s,m,es,fs,eq,first,last⟩⟩)

/-- The returning owned traversals reached after the actual field installers.
The final registers and output RAM are the endpoints of the original programs. -/
noncomputable def splitTeams : TeamRows.Returns Team ar w where
  pub := pub
  macros := mac
  initialRegs u := (splitAt ar table paths u).middleRegs
  input u := (splitAt ar table paths u).mem
  events u := (splitAt ar table paths u).last
  finalRegs u := (paths u).val.2.1
  output u := (paths u).val.2.2
  path u := (splitAt ar table paths u).traversed

/-- The intermediate bank and RAM are reached by a real installer run. -/
theorem split_install (u : Team) : ∃ es, Runs (pub u) (mac u) (CubeDeck.install table) (regs u) (original u)
    es ((splitTeams ar table paths).initialRegs u) ((splitTeams ar table paths).input u) :=
  ⟨(splitAt ar table paths u).first,(splitAt ar table paths u).installed⟩

/-- Every private choice of the combined run belongs to the owned traversal. -/
theorem split_tape (u : Team) :
    (splitTeams ar table paths).tape ar u=(paths u).val.1.flatMap TeamRAM.Event.choices := by
  let cut := splitAt ar table paths u
  have empty : cut.first.flatMap TeamRAM.Event.choices=[] := List.flatMap_eq_nil_iff.mpr fun e he =>
    (cut.installed.unsigned_events (CubeConstants.install_unsigned (CubeDeck.entry table)).1 e he).1
  change cut.last.flatMap _=_
  rw [cut.events,List.flatMap_append,empty,List.nil_append]

end FiniteEvaluator.CubeTriple

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter DiagonalTallyPacketEmit FiniteEvaluator

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
variable {dir : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {delivery : ReturnedDelivery G pin ext wire dir pp lp owner origin stride H pins}
variable {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {F : Type*} [Fintype F]

/-- A returned writer and the source's scanner and installer words supply the physical
handoff at any declaration, including declarations with invalid common bit strings. -/
theorem SharedWriters.splitHandoff (writer : SharedWriters delivery g src) (ar : CubeArena.Layout)
    (decl : LengthDeclaration ar.n ar.header.d) (group : Fin ar.header.d → Fin (R+1))
    (table : TableEntry ar.n ar.b ar.h ar.K ar.s → F) (template : Frame) (count : ℕ)
    {mc : Fin (R+1) → TeamOpcode.Macros w 8}
    (paths : ∀ u, Evaluator.Returns (CubeTriple.installGroups table) (H u).pub (mc u)
      (H u).history.val.2.1 (H u).history.val.2.2) (model : ∀ u, (H u).macros=mc u)
    (banks : g.banks=ar.pairBase) (spacing : g.stride=ar.pairStride)
    (room : ∀ u, ar.ReplayRoom w (readings (H u).pub 0)) (tab : ∀ u, delivery.table=ar.table (readings (H u).pub 0) count)
    (frame : ∀ u, g.frame=readings (H u).pub 0)
    (scanner : ∀ u, ar.ScannerWords (readings (H u).pub 0) u.val decl.1.val (fun x => (group x).val)
      (readings (H u).pub) (src u) decl.2)
    (wide : CubeDeck.minimumWidth F ar.n ar.b ar.h ar.K ar.s ≤ w)
    (deck : CubeConstants.arenaEnd ar.stop (CubeDeck.entry table)<2^w)
    (fields : ∀ u, CubeConstants.Fields (CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s)
      (readings (H u).pub 0) (CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s) (src u)) :
    OwnedHandoff delivery g src ar decl group template (CubeDeck.entry table) count (CubeTriple.splitTeams ar table paths) := by
  refine ⟨fun _ => rfl,fun u => (model u).symm,banks,spacing,room,tab,frame,scanner,?_,?_,?_⟩
  · intro u
    have header := LocalRow.header_le_publicBase ar
    have separate := ar.separated
    have primary := (room u).primary
    exact CubeDeck.fits table template ar.stop (readings (H u).pub 0) (by omega) deck wide
  · intro u
    exact writer.returned_constant_fields ar (readings (H u).pub 0) count (tab u) (room u).primary
      (frame u) _ _ u (fields u)
  · intro u
    obtain ⟨es,run⟩ := CubeTriple.split_install ar table paths u
    exact ⟨es,(congrArg (fun macros => Runs (H u).pub macros (CubeDeck.install table)
      (H u).history.val.2.1 (H u).history.val.2.2 es ((CubeTriple.splitTeams ar table paths).initialRegs u)
      ((CubeTriple.splitTeams ar table paths).input u)) (model u)).mpr run⟩

end TeamContraction

namespace FiniteDiagonal.FieldRawLayout.SignedRouteReceipt

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.Tally
open FiniteEvaluator RoutingISA TeamContraction VPVNP.BurstRAM

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable {V : FieldRawLayout L S} {R : ℕ} {raw : V.Raw R} {codec : Cells.Codec} (a : SignedRouteReceipt V R raw codec)
variable (paths : a.Returns)

local notation "decl" => Assignment.Routed.trueDeclaration L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "group" => V.owners R (Sigma.fst (Prod.fst raw))

/-- Owned-group returns on the signed route's actual register and memory histories. -/
noncomputable abbrev split : TeamRows.Returns (Fin (R+1)) a.arena a.w :=
  CubeTriple.splitTeams a.arena a.table paths

/-- Splitting this signed route preserves each team's exact private choices. -/
theorem split_tape (u : Fin (R+1)) :
    (a.split paths).tape a.arena u=(paths u).val.1.flatMap TeamRAM.Event.choices :=
  CubeTriple.split_tape a.arena a.table paths u

set_option maxHeartbeats 1200000 in
/-- The physical delivery, four surviving installer pointers, and actual installer
returns provide the scanner handoff for the complete family of split team paths. -/
theorem split_handoff : OwnedHandoff a.delivery a.g a.src a.arena decl group
    (a.signedArena.lookupFrame 0) (CubeDeck.entry a.table) a.count (a.split paths) := by
  apply a.writer.splitHandoff a.arena decl group a.table (a.signedArena.lookupFrame 0) a.count paths
    a.model a.banks a.spacing a.room a.tab a.frame a.scanner a.wide _ (a.fields ·)
  let A := V.bankData R raw a.arena.header.packetBase a.arena.singleBank
  obtain ⟨_,ds,_,_,rf,ids,top⟩ := a.signedArena.lookup_rooms (count:=0) A rfl (Nat.zero_le _) (Nat.zero_le _)
    a.digits (a.room 0).primary a.word
  exact ds.trans_lt (by omega)

end FiniteDiagonal.FieldRawLayout.SignedRouteReceipt

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorSignedRouteInvalid
section
/-! # Rejection of a malformed received row family by the finite field evaluator

The header parser, minimum check and shared writer all refer to the advertised
declaration, before any assignment has been recovered. If the constant installers
and owned traversals subsequently return on every team, their chronological tapes
and physical row banks recover one assignment with those exact received words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open BorderVNP.Cube BorderVNP.Cube.Physical RoutingISA VPVNP.BurstRAM

/-- The actual parser and subsequent first-minimum return, together with the
locations, fitted arithmetic and decoded lengths of the advertised declaration. -/
structure DeclarationReturn {n d w : ℕ} (decl : LengthDeclaration n d) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) where
  /-- Physical locations and widths read by the declaration parser. -/
  layout : HeaderDecode.Layout
  /-- Registers immediately before decoding the copied public declaration. -/
  regs : Bank w
  /-- Shared memory after the static header was installed. -/
  input : Memory w
  /-- The decoder trace and its returned registers and shared RAM. -/
  decoded : Evaluator.Returns HeaderDecode.program pub mac regs input
  /-- The minimum check starts at the endpoint of this same decoder trace. -/
  minimum : Evaluator.Returns CubeLengths.minimum pub mac decoded.val.2.1 decoded.val.2.2
  fits : HeaderDecode.Fits layout w
  atFrame : HeaderDecode.AtFrame layout (readings pub) (readings input)
  primary : readings pub 0+63 < 2^w
  header : layout.header+12 < 2^w
  totalsRoom : layout.totals+layout.a ≤ 2^w
  separate : layout.dense+layout.entries ≤ layout.totals ∨ layout.totals+layout.a ≤ layout.dense
  sumRoom : layout.d*layout.d*layout.cap < 2^w
  radix : layout.d=d
  axes : layout.a=n+1
  bounds : CubeLengths.Fits w (readings pub) (readings decoded.val.2.2)
  claimed : (CubeLengths.layout (readings pub) (readings decoded.val.2.2)).claimed=layout.dense
  totals : (CubeLengths.layout (readings pub) (readings decoded.val.2.2)).totals=layout.totals
  coordinates : (CubeLengths.layout (readings pub) (readings decoded.val.2.2)).coordinates=layout.a
  chosen : (CubeLengths.layout (readings pub) (readings decoded.val.2.2)).chosen=decl.1.val
  stored : CubeLengths.StoredRows (readings decoded.val.2.2) layout.dense decl.2

end FiniteEvaluator

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter DiagonalTallyPacketEmit FiniteEvaluator

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
variable {dir : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin sendStride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}

/-- Source operands of the shared writer and field installer. Their addresses
and word bounds are independent of a subsequent all-team owned return. -/
structure SharedCubeSource (delivery : ReturnedDelivery G pin ext wire dir pp lp owner origin sendStride H pins)
    (g : SharedRows.Layout) (src : Fin (R+1) → ℕ → ℕ) (ar : CubeArena.Layout)
    (decl : LengthDeclaration ar.n ar.header.d) (group : Fin ar.header.d → Fin (R+1))
    {F : Type*} [Fintype F] (table : TableEntry ar.n ar.b ar.h ar.K ar.s → F) where
  /-- Reference team whose common row metadata the writer uses. -/
  anchor : Fin (R+1)
  /-- Placement of the field table, recipes, literals and result operands. -/
  template : Frame
  /-- Number of records in the public transmission table. -/
  count : ℕ
  symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group
  banks : g.banks=ar.pairBase
  spacing : g.stride=ar.pairStride
  room : ∀ u, ar.ReplayRoom w (readings (H u).pub 0)
  tab : ∀ u, delivery.table=ar.table (readings (H u).pub 0) count
  frame : ∀ u, g.frame=readings (H u).pub 0
  scanner : ∀ u, ar.ScannerWords (readings (H u).pub 0) u.val decl.1.val (fun x => (group x).val)
    (readings (H u).pub) (src u) decl.2
  wide : CubeDeck.minimumWidth F ar.n ar.b ar.h ar.K ar.s ≤ w
  deck : CubeConstants.arenaEnd ar.stop (CubeDeck.entry table)<2^w
  fields : ∀ u, CubeConstants.Fields (CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s)
    (readings (H u).pub 0) (CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s) (src u)

end TeamContraction

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter
open FiniteEvaluator RoutingISA RoutingISA.Transmission TeamContraction Routing
open VPVNP VPVNP.BurstRAM Diagonal.Layout
open scoped BigOperators Classical

set_option synthInstance.maxSize 4096
set_option maxRecDepth 6000

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R header profile cells cables maxRows stride : ℕ)
variable (decl : LengthDeclaration L.dimension L.alphabet) (group : Fin L.alphabet → Fin (R+1))
variable (table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
variable {r t d link inner n : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
variable {dir : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin sendStride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {delivery : ReturnedDelivery G pin ext wire dir pp lp owner origin sendStride H pins}
variable {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ}
local notation "ar" => planArena L R header profile cells cables maxRows stride
local notation "pub" => fun u : Fin (R+1) => TeamHistory.pub (H u)
local notation "regs" => fun u : Fin (R+1) => Prod.fst (Prod.snd (Subtype.val (TeamHistory.history (H u))))
local notation "ram" => fun u : Fin (R+1) => Prod.snd (Prod.snd (Subtype.val (TeamHistory.history (H u))))
local notation "seen" => ReturnedDelivery.receivedRows delivery g group

variable (writer : SharedWriters delivery g src) (source : SharedCubeSource delivery g src (planArena L R header profile cells cables maxRows stride) decl group table)
variable (check : DeclarationReturn decl (H source.anchor).pub (H source.anchor).macros)
variable (scheduled : group = declaredTeam (planArena L R header profile cells cables maxRows stride) decl L.label V.recv V.dataWidth R) (alternatives : 1 ≤ L.alternatives)

include writer source check scheduled alternatives in
/-- Every jointly returning field-deck installer and owned traversal recovers a
unique routed assignment on its actual split memory and chronological events. -/
theorem observed_of_route_returns {mc : Fin (R+1) → TeamOpcode.Macros w 8} (model : ∀ u, (H u).macros=mc u)
    (paths : ∀ u, Evaluator.Returns (CubeTriple.installGroups table) ((pub) u) (mc u) ((regs) u) ((ram) u)) :
    ∃! q, ObservedOwned ar decl group (CubeTriple.splitTeams ar table paths) (V.owners R) seen q := by
  have handoff := writer.splitHandoff ar decl group table source.template source.count paths model
    source.banks source.spacing source.room source.tab source.frame source.scanner source.wide source.deck source.fields
  have room := source.room source.anchor
  have blocks := Nat.pos_of_mul_pos_right room.payload
  have before := room.primary
  have space := LocalRow.space_of_arena ar w (readings (H source.anchor).pub 0) room.axes room.alphabet blocks
    (by omega) room.stopFit room.fixedFit room.positive
  exact (writer.recover_owned_family ar decl L.label V.recv V.dataWidth group (CubeTriple.splitTeams ar table paths)
    scheduled source.symbols handoff alternatives space.2.1.le space.2.2 check.layout check.decoded.property check.minimum.property
    check.fits check.atFrame check.primary check.header check.totalsRoom check.separate check.sumRoom check.radix check.axes
    check.bounds check.claimed check.totals check.coordinates check.chosen (check.claimed.symm ▸ check.stored)).1

include writer source check scheduled alternatives in
/-- Joint returns force membership of the literal delivered declaration and common
word lists in the range of the field network's received-word map. -/
theorem received_of_route_returns {mc : Fin (R+1) → TeamOpcode.Macros w 8} (model : ∀ u, (H u).macros=mc u)
    (paths : ∀ u, Evaluator.Returns (CubeTriple.installGroups table) ((pub) u) (mc u) ((regs) u) ((ram) u)) :
    (decl,seen) ∈ Set.range (V.receivedWords R) := by
  obtain ⟨q,obs,_⟩ := V.observed_of_route_returns R header profile cells cables maxRows stride decl group table
    writer source check scheduled alternatives model paths
  exact V.observed_received R header profile cells cables maxRows stride decl group seen _ obs

variable (length : ℕ) (codec : Cells.Codec) (prep : RoutingISA.Code)
variable (ticks : Fin (R+1) → ℕ) (burst clock : ℕ)
local notation "lib" => Cells.library F codec
local notation "ret" => Cells.terminals F codec
local notation "fuel" => CompactMachine.nativeClock length
local notation "mac" => TeamSiteEvents.macros (w:=w) lib fuel
local notation "assembled" => Code.seq (openCells table) (Code.seq prep privateReturns)

include writer source check scheduled alternatives in
/-- A physical route whose received pair is absent contributes zero to the
all-team product for every residual clock and private preparation program. -/
theorem malformed_route_zero (model : ∀ u, (H u).macros=mac) (invalid : (decl,seen) ∉ Set.range (V.receivedWords R)) :
    (∏ u, boundedWeight ((pub) u) lib ret fuel assembled ((regs) u) ((ram) u) (ticks u) burst clock)=0 := by
  apply V.invalid_received_zero R header profile cells cables maxRows stride decl group seen table length codec prep
    pub regs ram ticks burst clock _ invalid
  intro paths
  obtain ⟨q,obs,_⟩ := V.observed_of_route_returns R header profile cells cables maxRows stride decl group table
    writer source check scheduled alternatives model paths
  exact ⟨_,q,obs⟩

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorDeclarationReturn
section
/-! # Reading the declaration used by the finite field evaluator's route inverse

An actual return of the powers, static initializer, declaration parser and
first-minimum guard supplies the intermediate registers, row words and pointer
bounds for recovering the later all-team owned assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.DeclarationReturn

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open RoutingISA RoutingISA.CubeHeaderInstall RoutingISA.LocalRow TeamContraction.JointHeader

variable {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
variable (r : Bank w) (m : Memory w) (a : CubeArena.Layout) (saved : ℕ)
variable (geometry : List Bool) (claims : List (List Bool)) (pad : ℕ)
variable (word : Broadcast a.n a.header.d a.header.cap)

local notation "width" => selectorWidth (CubeArena.Layout.n a) (CubeArena.Layout.K a) (CubeArena.Layout.h a)
local notation "raw" => padded (TeamContraction.JointHeader.spelling (geometry++DeclarationBits.spelling word) claims) pad
local notation "dyn" => Inputs.decoder (CubeArena.Layout.header a) saved

/-- Construct the declaration recovery inputs from the physical compact stream,
the addressed pre-boot frame, and the actual powered decoder and minimum returns.
The coordinate and dense rows in the conclusion are the words from that stream. -/
theorem ofPublicBoot
    (loaded : a.header.Loaded (readings pub) (readings m)) (profile : a.header.profile=geometry.length)
    (bc : frameField (readings pub) (readings m) 61=a.h*a.b) (powers : frameField (readings pub) (readings m) 62=a.powerBase)
    (start : frameField (readings pub) (readings m) 25=saved) (copied : FlatAt m saved raw)
    (extent : saved+(raw).length ≤ a.header.header) (room : a.ReplayRoom w (readings pub 0))
    (run : Evaluator.Returns (.seq (publicBoot a.n width) CubeLengths.minimum) pub mac r m) :
    ∃ valid : declarationInRange word, Nonempty (DeclarationReturn
      (⟨⟨readCode (a.n+1) word.1,valid.1⟩,fun pair j => readCode (a.header.cap+1) (word.2 pair j)⟩ :
        LengthDeclaration a.n a.header.d) pub mac) := by
  obtain ⟨out,after,es,fs,_,boot,minimum⟩ := Runs.seq_iff.mp run.property
  obtain ⟨t,mt,gs,hs,_,pow,prepared⟩ := Runs.seq_iff.mp boot
  obtain ⟨u,mu,ds,js,_,installed,decoded⟩ := Runs.seq_iff.mp prepared
  let frame := readings pub 0
  have fit := staticFits_of_arena a w frame room.primary room.alphabet room.positive room.stopFit
  have decoderFit := decoderFits_of_copy a.header w a.n width frame saved geometry claims pad word
    room.axes profile extent fit
  have ⟨_,labelFit⟩ := bootScalars_of_arena a w room.alphabet (Nat.pos_of_mul_pos_right room.payload) room.stopFit
  have sumRoom := columnSum_room a w room.stopFit
  have ⟨valid,image⟩ := (publicBoot_run pub mac r m a saved geometry claims pad word loaded room.axes profile bc powers
    start copied room.primary extent room.alphabet room.stopFit labelFit fit decoderFit sumRoom).sound boot
  have rows : DecodedRows a (readings pub) saved word (readings m) (.ofWords out after) := image
  have fields := rows.minimumLayout a (readings pub) saved word (readings m) _ room.axes
  change CubeLengths.layout (readings pub) (readings after) = _ at fields
  obtain ⟨bank,sep,top⟩ := arenaExtents a
  have headLow : a.header.header+13 ≤ a.header.packetBase := by unfold Inputs.packetBase; omega
  have low := room.primary
  have high := room.stopFit
  change a.packetEnd+8+a.h ≤ a.powerBase at sep
  have powImage : readings mt=CubePowers.image a.header.d a.powerBase (a.n+1) (readings m) :=
    (((CubePowers.install_run pub mac r m a.header.d (a.n+1) a.powerBase loaded.d (loaded.a.trans room.axes)
      powers room.alphabet (by omega) (by omega) labelFit).asTest (by decide)).sound pow).2
  have same (j : ℕ) (hj : j<112) : frameField (readings pub) (readings mt) j = frameField (readings pub) (readings m) j := by
    rw [powImage]
    simp [frameField,CubePowers.image,show ¬ a.powerBase ≤ readings pub 0+j by omega]
  have source : a.header.Loaded (readings pub) (readings mt) :=
    ⟨(same 63 (by decide)).trans loaded.header,(same 59 (by decide)).trans loaded.d,
     (same 60 (by decide)).trans loaded.a,(same 109 (by decide)).trans loaded.blocks,
     (same 110 (by decide)).trans loaded.profile,(same 111 (by decide)).trans loaded.cap⟩
  have static : readings mu=a.header.image a.n width (readings mt) :=
    (((install_run pub mac t mt a.header source fit).asTest (install_deterministic ..)).sound installed).2
  have atFrame : HeaderDecode.AtFrame dyn (readings pub) (readings mu) :=
    static ▸ a.header.decoder_at a.n width saved (readings pub) (readings mt) source ((same 25 (by decide)).trans start) low
  have packet : a.header.header+13+2*a.header.entries+a.header.a < 2^w := fit.bank
  have sizes : CubeLengths.Fits w (readings pub) (readings after) := by
    refine ⟨by omega,?_,?_,?_,?_⟩
    · rw [show frameField (readings pub) (readings after) 63=a.header.header from rows.2.1.header]
      omega
    · rw [fields]; dsimp only; omega
    · rw [fields]; dsimp only; omega
    · rw [fields]; dsimp only; have := room.axes; omega
  refine ⟨valid,⟨⟨dyn,u,mu,⟨⟨js,out,after⟩,decoded⟩,⟨⟨fs,run.val.2⟩,minimum⟩,decoderFit,atFrame,by omega,?_,?_,?_,
    sumRoom,rfl,room.axes,sizes,congrArg CubeLengths.Layout.claimed fields,congrArg CubeLengths.Layout.totals fields,
    (congrArg CubeLengths.Layout.coordinates fields).trans room.axes.symm,congrArg CubeLengths.Layout.chosen fields,
    rows.2.2.2.2.2.1⟩⟩⟩
  · change a.header.header+12 < _; omega
  · exact packet.le
  · left
    change a.header.header+13+a.header.entries+a.header.entries ≤ a.header.header+13+2*a.header.entries
    omega


/-- At the genuine public writer entry, the physical joint pins and common
header copy supply the declaration checks for any returning schedule. The
label and interval passes retain the copy and primary operands before the
three powered decoder passes and first-minimum guard execute. -/
theorem ofWriterHistory
    (f : RoutingISA.BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell : ℕ)
    (pins : BootPins pub f (jointFields (a.extension old) fresh geometry.length gates outputs bitWidth off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) raw m)
    (shape : a.header=geometryInputs fresh geometry.length gates outputs bitWidth w a.header.d a.n a.header.blocks a.b a.h a.s)
    (extent : f.dst+(raw).length ≤ a.header.header) (room : a.ReplayRoom w (readings pub 0))
    (labelsFit : LabelPrefixFits (pub 0).val w (readings m))
    {es : List (TeamRAM.Event w)} {out : Bank w} {after : Memory w}
    (history : Evaluator.WriterHistory a.n width pub mac r m es out after) :
    ∃ valid : declarationInRange word, Nonempty (DeclarationReturn
      (⟨⟨readCode (a.n+1) word.1,valid.1⟩,fun pair j => readCode (a.header.cap+1) (word.2 pair j)⟩ :
        LengthDeclaration a.n a.header.d) pub mac) := by
  obtain ⟨s₁,m₁,_,_,_,labels,rest⟩ := Runs.seq_iff.mp history.prefixRun
  obtain ⟨s₂,m₂,_,_,_,intervals,rest⟩ := Runs.seq_iff.mp rest
  obtain ⟨_,_,_,_,_,powers,rest⟩ := Runs.seq_iff.mp rest
  obtain ⟨_,_,_,_,_,installed,rest⟩ := Runs.seq_iff.mp rest
  obtain ⟨_,_,_,_,_,decoded,rest⟩ := Runs.seq_iff.mp rest
  obtain ⟨_,_,_,_,_,minimum,_⟩ := Runs.seq_iff.mp rest
  have kept := (labelPrefix_preserved pub mac labelsFit (labels.seq intervals)).1
  have stop := room.stopFit
  have bounds := a.separated
  have base : readings m ((pub 0).val+48)=a.publicBase :=
    pins.arenaOperand a old fresh geometry.length gates outputs bitWidth off ell rfl (by omega)
  have before := header_le_publicBase a
  have middle := pins.below (room.primary.trans before) (extent.trans before)
    (fun addr inside => kept addr (base.symm ▸ inside))
  have fit := staticFits_of_arena a w (pub 0).val room.primary room.alphabet room.positive stop
  have bank : a.header.header+13+2*a.header.entries+a.header.a < 2^w := fit.bank
  have ⟨block,_⟩ := bootScalars_of_arena a w room.alphabet (Nat.pos_of_mul_pos_right room.payload) stop
  have len : geometry.length ≤ (raw).length := by simp only [TeamContraction.JointHeader.padded,TeamContraction.JointHeader.spelling,List.length_append,List.length_cons,List.length_replicate]; omega
  have power := (arenaExtents a).2.2
  obtain ⟨loaded,bc⟩ := resident_inputs pub m₂ (a.extension old) fresh geometry.length gates outputs bitWidth off ell
    a.header.d a.n a.header.blocks a.b a.h a.s middle.extension (shape ▸ fit) (by omega) block
  exact ofPublicBoot pub mac s₂ m₂ a f.dst geometry claims pad word (shape ▸ loaded) (congrArg Inputs.profile shape)
    bc (middle.arenaOperand a old fresh geometry.length gates outputs bitWidth off ell rfl (by omega))
    middle.saved middle.copy extent room ⟨⟨_,_,_⟩,(powers.seq (installed.seq decoded)).seq minimum⟩

end FiniteEvaluator.DeclarationReturn

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorSharedCubeSource
section
/-! # Finite-field cube operands at the real public writer and transmission

The checked group schedule and its two directory images locate every live
scanner word. The data writer preserves those words and publishes its own
count. The same history retains the field lookup pointers from the signed
reference packet, even when its common rows have yet to be validated.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM RoutingISA BorderVNP.Cube BorderVNP.Cube.Physical DiagonalTallyPacketEmit

/-- Public declaration, scanner and signed field operands at the input of
one team's common row writer, indexed by its true data record count. -/
structure SharedCubeWords (task : SignedTaskArena.Layout) {R : ℕ}
    (decl : LengthDeclaration task.cube.n task.cube.header.d) (group : Fin task.cube.header.d → Fin (R+1))
    (team : ℕ) (pub : Arg → ℕ) (src : ℕ → ℕ) (dataCount : ℕ) : Prop where
  symbols : SymbolFrame (task.cube.sharedRows (pub 0) decl.1.val dataCount) src task.cube.header.blocks
    task.cube.K task.cube.h decl group
  scanner : task.cube.ScannerWords (pub 0) team decl.1.val (fun x => (group x).val) pub src decl.2
  lookup : ∀ visits, LookupPointers (task.lookupFrame visits) task.after.ids (pub 0) src
  fields : ∀ f, CubeConstants.Fields
    (CubeConstants.inArena f task.cube.stop task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s)
    (pub 0) (CubeConstants.idBase task.cube.stop task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s) src

end TeamContraction

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally TeamContraction DiagonalTallyPacketEmit
open LocalRow PackedHistoryCircuit Transmission


variable {w R : ℕ} (task : SignedTaskArena.Layout) (old : Fin 81 → Word w) (D : Packing.Directory.Layout)
variable (origin edges cells raw team subtotal fresh profile gates outputs bits off ell : ℕ)
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {r t : Bank w} {m mt : Memory w}
variable {es : List (TeamRAM.Event w)} {frame : BroadcastFrame} {copy : List Bool} {pins : Pins.Layout}
variable {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)}
variable (decl : LengthDeclaration task.cube.n task.cube.header.d) (group : Fin task.cube.header.d → Fin (R+1))
local notation "width" => selectorWidth task.cube.n task.cube.K task.cube.h
local notation "ext" => signedProfileExtension task old D origin edges cells raw team subtotal fresh profile gates outputs bits off ell

/-- The true writer history on the signed packet supplies the scanner words,
the reference symbol frame, and all four field installer pointers on the
same intermediate memory just after the data records were emitted. -/
theorem WriterHistory.shared_cube_words (history : WriterHistory task.cube.n width pub mac r m es t mt)
    (emitted : ReturnedWriters task.cube D pp lp owner decl group pins history)
    (boot : BootPins pub frame ext copy m) (space : task.after.packed ≤ 2^w)
    (primary : (pub 0).val+112 ≤ task.cube.header.header) (axes : task.cube.header.a=task.cube.n+1)
    (controls who : ℕ) (input : ℕ → ℕ) {ticks : ℕ} {pass : Prop}
    (certificate : TestRun pub mac (.block (beforeWriters task.cube.n width)) r m ticks pass
      (fun z => WriterSources task.cube (pub 0).val controls who R decl group (readings pub) input (readings m) z.mem w)) :
    SharedCubeWords task decl group who (readings pub) (readings history.sharedInput) (D.directory pp lp).length := by
  have ready := emitted.emission.demand.ready
  have records := emitted.emission.demand.records
  have pointers f visits := history.signed_lookup_fields task old D origin edges cells raw team subtotal fresh profile gates
    outputs bits off ell f visits boot space primary controls R decl.1 input _ certificate ready records
  refine ⟨?_,?_,fun visits => (pointers (task.lookupFrame visits) visits).1,fun f => (pointers f 0).2⟩
  · rw [history.dataImage ready]
    exact emitted.emission.symbols
  · obtain ⟨scheduled,cellImage,scanner,cell,pair⟩ := ((certificate.sound history.prefixRun).2).2
    rw [history.dataImage ready]
    apply scanner.transfer axes primary
    intro addr low other
    exact public_image_word task.cube (readings scheduled) pub (task.cube.cellWriter (pub 0).val controls decl.1)
      (task.cube.pairWriter (pub 0).val) _ cellImage history.dataInput cell pair rfl rfl records addr low other

end RoutingISA.Evaluator

namespace TeamContraction.SharedCubeSource

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing BorderVNP.Cube BorderVNP.Cube.Physical
open FiniteEvaluator DiagonalTallyPacketEmit


variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {delivery : ReturnedDelivery G pin ext wire D pp lp owner origin stride H pins} {F : Type*} [Fintype F]

/-- Assemble the source of the route inverse from the individual writer images,
the calibrated public transmission table and the single signed allocation. -/
noncomputable def ofWriterWords (task : SignedTaskArena.Layout) (decl : LengthDeclaration task.cube.n task.cube.header.d)
    (group : Fin task.cube.header.d → Fin (R+1)) (table : TableEntry task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s → F)
    (ids : task.id=CubeDeck.entry table) (src : Fin (R+1) → ℕ → ℕ) (anchor : Fin (R+1)) (frame dataCount : ℕ)
    (common : ∀ u, readings (H u).pub 0=frame)
    (tab : delivery.table=task.cube.table frame (dataCount+task.cube.header.d.choose 2))
    (room : ∀ u, task.cube.ReplayRoom w (readings (H u).pub 0))
    (wide : CubeDeck.minimumWidth F task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s ≤ w)
    (space : task.after.packed ≤ 2^w)
    (words : ∀ u, SharedCubeWords task decl group u.val (readings (H u).pub) (src u) dataCount) :
    SharedCubeSource delivery (task.cube.sharedRows frame decl.1.val dataCount) src task.cube decl group table := by
  have deck : CubeConstants.arenaEnd task.cube.stop task.id < 2^w := by
    simpa only [CubeConstants.arenaEnd,CubeConstants.ids,List.length_ofFn] using OAI.Computability.BorderVNP.RoutingISA.SignedTaskArena.deck_room task space
  exact ⟨anchor,task.lookupFrame 0,dataCount+task.cube.header.d.choose 2,common anchor ▸ (words anchor).symbols,rfl,rfl,
    room,fun u => (common u).symm ▸ tab,fun u => (common u).symm,fun u => (words u).scanner,wide,
    ids ▸ deck,fun u => (words u).fields _⟩

end TeamContraction.SharedCubeSource

end BorderVNP
end Computability
end OAI
end
end
end

-- CLEAN MODULE OAI.Fused.W0075
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalJointPacketOccurrences
section
/-! # The global number of selected packet-vertex occurrences in the calibrated batch

Each vertex contributes at most one occurrence of a fixed gadget. The calibrated
physical packed-host volume bounds the number of vertices in all packets, including
packets belonging to other groups. This count fits the actual unsigned machine,
tally and private-multiplicity words simultaneously.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

/-- Each full packet has two vertices per unweighted padded incidence in its grouping
cut. Counting over all packets bounds the number of scalar occurrences globally. -/
theorem packet_vertex_card_le_padded (n d blocks width : ℕ) (hwidth : 0 < width) :
    Fintype.card (Packet n d blocks × Vertex (n+1)) ≤ 2*padded n d blocks width := by
  have count := packet_count n d blocks 1
  have weighted : padded n d blocks 1 ≤ padded n d blocks width := by
    unfold padded
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hwidth)
  rw [Fintype.card_prod,show Fintype.card (Vertex (n+1)) = 2^(n+1) by simp [Vertex,ZMod.card]]
  simpa only [Nat.mul_one,pow_succ,← Nat.mul_assoc,Nat.mul_comm 2] using
    Nat.mul_le_mul_right 2 (count.trans weighted)

/-- Rounding the true occupied volume to a uniform number of blocks is monotone
in the chosen total budget, including zero-sized allocations. -/
theorem blocksFor_mono {W X : ℝ} (le : W ≤ X) (width Z : ℕ) :
    blocksFor W width Z ≤ blocksFor X width Z :=
  Nat.ceil_mono (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left le (by norm_num)) (by positivity))

end Cube.Physical

namespace Diagonal

open Filter TeamScales Crossing PackedHistoryCircuit.Normalized _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical

universe u

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E d Q A B j : ℕ}

/-- At the actual §11.3 scales, the total number of possible packet-vertex
occurrences is at most `10*(r*n+1)^2`, and fits each of the three chosen words.
The native label budget is the product of the team count and the exterior volume. -/
theorem JointSchedule.eventually_packet_occurrences {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) d Q A B j) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let ξ := (s.τ:ℝ)/5
      let symbols := Cube.alphabet s.α n
      ∀ W : ℝ, W ≤ (R*exterior ξ r n : ℕ) →
        let blocks := blocksFor W (cube.h*cube.b) (symbols^(cube.pred+1))
        let count := Fintype.card (Packet cube.pred symbols blocks × Vertex (cube.pred+1))
        count ≤ 10*(r*n+1)^2 ∧ count < 2^b.physical.word n ∧
          count < 2^b.physical.tally n ∧ count < 2^b.physical.multBits n := by
  filter_upwards [b.eventually_placement cube 0,b.eventually_lengths 0,b.eventually_word_capacity 10 2,
    eventually_ge_atTop 1] with n placement lengths words hn
  intro r R ξ symbols W budget blocks count
  let Z := symbols ^ (cube.pred+1)
  let X := exterior ξ r n * R
  have room := placement.2.2.2.1
  change blocksFor (X:ℝ) (cube.h*cube.b) Z * (cube.h*cube.b) * Z^2 ≤ 5*X at room
  have mono : blocks ≤ blocksFor (X:ℝ) (cube.h*cube.b) Z := by
    apply blocksFor_mono
    simpa only [X,Nat.mul_comm R] using budget
  have pad : padded cube.pred (Cube.alphabet s.α n) blocks (cube.h*cube.b) ≤ 5*X :=
    (Nat.mul_le_mul_right (Z^2) (Nat.mul_le_mul_right (cube.h*cube.b) mono)).trans room
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have teams : R ≤ n := by
    have bound := lengths.teams.2
    have exp : 2*(s.α:ℝ) ≤ 1 := by linarith only [s.alpha_small]
    have tight := bound.trans (Real.rpow_le_rpow_of_exponent_le one exp)
    rw [Real.rpow_one] at tight
    exact_mod_cast tight
  have tau : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have xi : 0 ≤ ξ := div_nonneg tau.le (by norm_num)
  have lane : TeamScales.width n (1-ξ) ≤ n := by
    have exp : 1-ξ ≤ 1 := by linarith only [xi]
    have upper := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le one exp)
    simpa [TeamScales.width] using upper
  have hr := stretch_one b.ρ n
  have nn : n ≤ r*n+1 := (Nat.le_mul_of_pos_left n hr).trans (Nat.le_succ _)
  have exteriorBound : exterior ξ r n ≤ r*n+1 := (Nat.mul_le_mul_left r lane).trans (Nat.le_succ _)
  have total : X ≤ (r*n+1)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul exteriorBound (teams.trans nn)
  have bounded : count ≤ 10*(r*n+1)^2 := calc
    count ≤ 2*padded cube.pred (Cube.alphabet s.α n) blocks (cube.h*cube.b) :=
      packet_vertex_card_le_padded _ _ _ _ cube.block_pos
    _ ≤ 2*(5*X) := Nat.mul_le_mul_left 2 pad
    _ ≤ 10*(r*n+1)^2 := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left 10 total
  exact ⟨bounded,bounded.trans_lt words.2.2.1,bounded.trans_lt words.2.2.2.1,bounded.trans_lt words.2.2.2.2⟩

/-- Combine the calibrated global packet bound with the polynomial bound on the
expanded host records. This applies to each numbered path by its actual occurrence
inequality, and leaves the exponent and coefficients independent of the history. -/
theorem JointSchedule.eventually_payload_packet_capacity {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) d Q A B j) (C k : ℕ) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let ξ := (s.τ:ℝ)/5
      let symbols := Cube.alphabet s.α n
      ∀ W : ℝ, W ≤ (R*exterior ξ r n : ℕ) →
        let blocks := blocksFor W (cube.h*cube.b) (symbols^(cube.pred+1))
        ∀ payload count : ℕ, payload ≤ C*(r*n+1)^k →
          count ≤ payload+Fintype.card (Packet cube.pred symbols blocks × Vertex (cube.pred+1)) →
          count ≤ (C+10)*(r*n+1)^(max k 2) ∧ count < 2^b.physical.word n ∧
            count < 2^b.physical.tally n ∧ count < 2^b.physical.multBits n := by
  filter_upwards [b.eventually_packet_occurrences cube,b.eventually_word_capacity (C+10) (max k 2)] with n packet cap
  intro r R ξ symbols W budget blocks payload count host paths
  have grow (k' : ℕ) (hh : k' ≤ max k 2) : (r*n+1)^k' ≤ (r*n+1)^(max k 2) :=
    Nat.pow_le_pow_right (by omega) hh
  have cubeRoom := (packet W budget).1.trans (Nat.mul_le_mul_left 10 (grow 2 (le_max_right ..)))
  have hostRoom := host.trans (Nat.mul_le_mul_left C (grow k (le_max_left ..)))
  have bound := paths.trans (Nat.add_le_add hostRoom cubeRoom)
  rw [← Nat.add_mul] at bound
  exact ⟨bound,bound.trans_lt cap.2.2.1,bound.trans_lt cap.2.2.2.1,bound.trans_lt cap.2.2.2.2⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalChosenTallyCapacity
section
/-! # All numerical inputs of the native residue reader on the selected schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing PackedHistoryCircuit.Normalized Branch ResidueIndex ResidueBox
open _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BigOperators

universe u

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E d Q A B j : ℕ}

/-- Exact field widths required by the residue reader at one calibrated
length. The data are uniform over every subsequent matrix and path choice. -/
def ReaderTallyInputsAt {K : Type*} [Field K] (cube : FixedCube K)
    {scales : EpochScales S (cube.pred+1) extra}
    (b : JointSchedule.{u} scales (E+1) d Q A B j) (n : ℕ) : Prop :=
    ∀ k : ℕ, n = k+1 →
      let r := stretch b.ρ n
      let size := stretch b.σ n
      let R := b.physical.teamsPred n+1
      let h := pairedTableParameters (k+1) size
      let ξ := (scales.τ:ℝ)/5
      let symbols := Cube.alphabet scales.α n
      ∀ W : ℝ, W ≤ (R*exterior ξ r n : ℕ) →
      let blocks := blocksFor W (cube.h*cube.b) (symbols^(cube.pred+1))
      ∀ (Gadget : Type) (deg : ℕ)
        (t : Tally (Fin R) (Fin h) Gadget (Nat.clog 2 (r*(2*k+1)+1)))
        (payload : ℕ), payload ≤ (r*n+1)^2 →
        (∀ g, (∑ team, t.counts team g) ≤ payload + Fintype.card (Packet cube.pred symbols blocks × Vertex (cube.pred+1))) →
        Fits (radius (batchDegree R h r k) deg) (parameterShift t.exponents) ∧
        (∀ i, t.exponents i < 2^b.physical.tally n) ∧
        (∀ g, (∑ team, t.counts team g) < 2^b.physical.multBits n) ∧
        (∀ g, (∑ team, t.counts team g) < 2^b.physical.tally n)

/-- All parameter powers and scalar multiplicities on one complete assigned row
fit the actual chart and machine fields. The threshold precedes the field chart,
history, payload, pin, and the matrix reader. The measured host and packet counts
refer to this row's own terminal layout. -/
theorem JointSchedule.eventually_reader_tally_inputs {K : Type*} [Field K] (cube : FixedCube K)
    {scales : EpochScales S (cube.pred+1) extra}
    (b : JointSchedule.{u} scales (E+1) d Q A B j) :
    ∀ᶠ n : ℕ in atTop, ReaderTallyInputsAt cube b n := by
  filter_upwards [b.eventually_lengths 0,b.eventually_word_capacity 288 7,
    b.eventually_payload_packet_capacity cube 1 2,eventually_ge_atTop 1] with n length words capacity hn
  intro k eqn
  subst n
  intro r size R h ξ symbols W occupied blocks Gadget deg t payload measured multiplicities
  have hr := stretch_one b.ρ (k+1)
  have nn : k+1 ≤ r*(k+1)+1 := (Nat.le_mul_of_pos_left _ hr).trans (Nat.le_succ _)
  have sizeLe : size ≤ r := by
    have bound := length.replication
    have power := Nat.le_self_pow (by decide : (24:ℕ) ≠ 0) (k+1+size+2)
    exact (show size ≤ k+1+size+2 by omega).trans (power.trans bound)
  have teams : R ≤ k+1 := by
    have exp : 2*(scales.α:ℝ) ≤ 1 := by linarith only [scales.alpha_small]
    have one : 1 ≤ ((k+1:ℕ):ℝ) := by exact_mod_cast hn
    have tight := length.teams.2.trans (Real.rpow_le_rpow_of_exponent_le one exp)
    rw [Real.rpow_one] at tight
    exact_mod_cast tight
  have hs : size ≤ r*(k+1)+1 := sizeLe.trans ((Nat.le_mul_of_pos_right _ hn).trans (Nat.le_succ _))
  have cap (g : Gadget) := capacity W occupied payload (∑ team, t.counts team g)
    (by simpa only [one_mul] using measured) (multiplicities g)
  exact ⟨t.assigned_shift deg,t.assigned_power_lt hr (teams.trans nn) hs words.2.2.2.1,
    fun g => (cap g).2.2.2,fun g => (cap g).2.2.1⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCubeDeclarationRoom
section
/-! # Capacity of the cube declaration on the calibrated physical layout -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

/-- The public declaration bound, including its reserved singleton slots, is
at most a fixed multiple of the actual padded volume. -/
theorem declarationCap_le_padded (n d blocks b h s : ℕ) (pos : 0 < h*b) :
    declarationCap n d blocks b h s ≤ (h*s+1)*padded n d blocks (h*b) := by
  have room := RoutingISA.CubeArena.declarationCap_le n d blocks b h s
  have unweighted : blocks*(d^(n+1))^2 ≤ padded n d blocks (h*b) :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ pos)
  calc
    _ ≤ _ := room
    _ ≤ padded n d blocks (h*b)*(h*s) + (d^(n+1))^2*(blocks*(h*b)) :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ unweighted) _
    _ = _ := by unfold padded; ring

end Cube.Physical

namespace Diagonal

open Filter TeamScales Crossing PackedHistoryCircuit.Normalized _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical

universe u

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E d Q A B j : ℕ}

/-- The uniform block rounding used by the physical packet embedding gives
a polynomial bound on all padded slots and room for every declaration code,
including the exclusive endpoint used by the native word decoder. -/
theorem JointSchedule.eventually_declaration_room {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) d Q A B j) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let ξ := (s.τ:ℝ)/5
      let symbols := Cube.alphabet s.α n
      ∀ W : ℝ, W ≤ (R*exterior ξ r n : ℕ) →
        let blocks := blocksFor W (cube.h*cube.b) (symbols^(cube.pred+1))
        padded cube.pred symbols blocks (cube.h*cube.b) ≤ 5*(r*n+1)^2 ∧
          declarationCap cube.pred symbols blocks cube.b cube.h cube.width+1 < 2^b.physical.word n := by
  let C := (cube.h*cube.width+1)*5
  filter_upwards [b.eventually_placement cube 0,b.eventually_lengths 0,b.eventually_word_capacity (C+1) 2,
    eventually_ge_atTop 1] with n placement lengths words hn
  intro r R ξ symbols W budget blocks
  let Z := symbols^(cube.pred+1)
  let X := exterior ξ r n*R
  have room := placement.2.2.2.1
  change blocksFor (X:ℝ) (cube.h*cube.b) Z * (cube.h*cube.b) * Z^2 ≤ 5*X at room
  have mono : blocks ≤ blocksFor (X:ℝ) (cube.h*cube.b) Z := by
    apply blocksFor_mono
    simpa only [X,Nat.mul_comm R] using budget
  have pad : padded cube.pred symbols blocks (cube.h*cube.b) ≤ 5*X :=
    (Nat.mul_le_mul_right (Z^2) (Nat.mul_le_mul_right (cube.h*cube.b) mono)).trans room
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have teams : R ≤ n := by
    have upper := lengths.teams.2.trans (Real.rpow_le_rpow_of_exponent_le one
      (by linarith only [s.alpha_small] : 2*(s.α:ℝ) ≤ 1))
    rw [Real.rpow_one] at upper
    exact_mod_cast upper
  have τpos : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have lane : TeamScales.width n (1-ξ) ≤ n := by
    have exp : 1-ξ ≤ 1 := by dsimp only [ξ]; linarith only [τpos]
    have upper := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le one exp)
    simpa [TeamScales.width] using upper
  have nn : n ≤ r*n+1 := (Nat.le_mul_of_pos_left n (stretch_one b.ρ n)).trans (Nat.le_succ _)
  have total : X ≤ (r*n+1)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul ((Nat.mul_le_mul_left r lane).trans (Nat.le_succ _)) (teams.trans nn)
  have bits := pad.trans (Nat.mul_le_mul_left 5 total)
  have cap := (declarationCap_le_padded cube.pred symbols blocks cube.b cube.h cube.width cube.block_pos).trans
    (Nat.mul_le_mul_left _ bits)
  have cap' : declarationCap cube.pred symbols blocks cube.b cube.h cube.width ≤ C*(r*n+1)^2 := by
    simpa only [C,Nat.mul_assoc] using cap
  have positive : 1 ≤ (r*n+1)^2 := Nat.pow_pos (Nat.succ_pos _)
  refine ⟨bits,lt_of_le_of_lt ?_ words.2.2.1⟩
  simpa only [Nat.add_mul,Nat.one_mul] using Nat.add_le_add cap' positive

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalJointReader
section
/-! # The field chart, native reader and startup arena for the chosen schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial VPVNP BurstRAM TeamScales TeamContraction.ProcessorSlots Filter
open scoped Classical

universe u v

variable {D m : ℕ} [NeZero D] {F : Type v} [Field F] {G : PaidIdentity F D m}
variable {S : PackedHistoryCircuit.Normalized.SiteSchedule G}
variable {a extra : ℕ} {s : EpochScales S a extra} {E d Q A B j : ℕ}

/-- A single advice polynomial for all later ground fields, at the actual
number of teams, candidate size, batch and occurrence width. It covers all
the public words. Every fixed polynomial in the ceiling fits the batch. -/
theorem JointSchedule.reader_inputs (b : JointSchedule s E d Q A B j)
    {ι : Type} [Fintype ι] (aux : ι → F) (q : ℕ) [CharP F q] :
    ∃ f : ℕ → ℕ, PolynomiallyBounded f ∧
    (∀ C k : ℕ, ∀ᶠ n : ℕ in atTop, C*(f (adviceScale b.σ b.ρ n)+1)^k < stretch b.ρ n) ∧
    ∀ᶠ n : ℕ in atTop,
      let T := f (adviceScale b.σ b.ρ n)
      b.physical.word n ≤ T ∧ b.physical.tally n ≤ T ∧
      ∀ k, k+1 = n → ∀ ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)),
      ∀ (K : Type u) [Field K] [CharP K q],
        BorderApprox (k+1) (stretch b.σ n) (map (Int.castRingHom K) (Pstar (k+1))) →
        ∃ (R : CommonField G aux q k (stretch b.σ n) ord) (chart : AdvisedBranch R),
          ReaderInputs chart (b.physical.teamsPred n+1) (stretch b.ρ n) (b.physical.multBits n) T := by
  let amount n := b.physical.teamsPred n+1+b.physical.multBits n+b.physical.tally n+b.physical.word n
  obtain ⟨W,x,resource⟩ := b.physical.resources
  obtain ⟨f,hf,room,charts⟩ := eventually_reader_inputs.{u,v} q G aux b.sigma_pos b.sigma_rho amount resource
  refine ⟨f,hf,room,?_⟩
  filter_upwards [charts] with n hn
  obtain ⟨cap,supply⟩ := hn
  dsimp only [amount] at cap
  refine ⟨by omega,by omega,?_⟩
  intro k hk ord K fk char small
  exact supply k hk _ le_rfl _ (by dsimp only [amount]; omega) _ (by dsimp only [amount]; omega) ord K small

variable {ι : Type} [Fintype ι] {aux : ι → F} {q : ℕ}

set_option maxRecDepth 4000 in
/-- A length threshold precedes every actual finite-field chart and its
chosen reader. Its encoded star and program, scalar staging clock, subtotals,
and workspace fit on the same sequence as the rounded shortening and parse. -/
theorem JointSchedule.eventually_reader_room (b : JointSchedule s (E+1) d Q A B j)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k factor cut : ℕ)
    {pc μ g : ℕ} {Qstate Γ : Type} [Fintype Qstate]
    (P : TeamOpcode.Program pc 64 32 8) (lib : Fin 8 → TeamSite.Macro Qstate Γ μ g) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let T := f (adviceScale b.σ b.ρ n)
      let H := b.physical
      let W := H.word n
      let R := H.teamsPred n+1
      LengthBudget b cut n ∧
      ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField G aux q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart R r (H.multBits n) (H.tally n) W (T+6)),
        reader.charge ≤ c*(T+1)^k →
        (∀ base entry row col totals : ℕ, ∀ ext : Fin 81 → Word W,
          let packet := reader.nativePacket base entry row col totals ext
          factor*(packet.bits.length+jointBudget packet.bits.length W+reader.charge+1+
            R*((pairedTableParameters (l+1) size+Fintype.card (G.Entry ⊕ ι))*H.tally n)) < r) ∧
        ∀ (L : Routing.WireLayout R r (TeamScales.link ((s.τ:ℝ)/5) R n)) (depth : ℕ),
          0 < L.header → SiteGeometry P lib s.α ((s.τ:ℝ)/5) r n (H.teamsPred n) W depth →
          let arena := reader.startupArena (n := n) P lib (siteFree P lib s.α r W n)
            (TeamScales.link ((s.τ:ℝ)/5) R n) L.header
          reader.packetBitCount ≤ r ∧ arena.next < r*n ∧ arena.next+r*n < 2^W := by
  have α0 : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have τ0 : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have hx : 0 < (s.τ:ℝ)/5 := by positivity
  have hxa : (s.τ:ℝ)/5 ≤ (s.α:ℝ) := by linarith [s.tau_small]
  filter_upwards [b.eventually_lengths cut,b.eventually_word_capacity 1 1,
    b.physical.eventually_nativePackets (G := G) (aux := aux) (q := q) f hf c k factor,
    b.physical.eventually_chosenArena (G := G) (aux := aux) (q := q) f hf c k hx hxa P lib]
    with n hn word packet arena
  refine ⟨hn,?_⟩
  intro l size ord common chart prime alg reader charge
  refine ⟨packet chart reader charge,?_⟩
  intro L depth hdr geo
  exact arena chart reader charge L depth hdr geo word.1

set_option maxRecDepth 4000 in
/-- The selected reader's exact bit count and startup arena also fit for any
fixed physical program table, in particular the timed private interpreter.
Its literal length includes that table's actual encoded prefix. -/
theorem JointSchedule.eventually_physical_arena (b : JointSchedule s (E+1) d Q A B j)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k : ℕ)
    {pc μ g : ℕ} {Qstate Γ : Type} [Fintype Qstate]
    (P : TeamOpcode.Program pc 64 32 8) (lib : Fin 8 → TeamSite.Macro Qstate Γ μ g)
    (physical : UniversalMachine.Program) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let T := f (adviceScale b.σ b.ρ n)
      let W := b.physical.word n
      let R := b.physical.teamsPred n+1
      let link := b.physical.link n
      ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField G aux q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart R r (b.physical.multBits n) (b.physical.tally n) W (T+6)),
        reader.charge ≤ c*(T+1)^k → ∀ header ≤ r*link,
        let free := FieldProcessor.freeWidth physical s.α 32 64 r W n
        let arena : StartupArena := ⟨R,r,TeamContraction.entryLiteral physical (W+1) n
          (prefixCapacity r 32 64 W n+1+free),link,header,reader.packetBitCount⟩
        reader.packetBitCount ≤ r ∧ arena.next < r*n ∧ arena.next+r*n < 2^W := by
  have α0 : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have τ0 : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have hx : 0 < (s.τ:ℝ)/5 := by positivity
  have hxa : (s.τ:ℝ)/5 ≤ (s.α:ℝ) := by linarith [s.tau_small]
  filter_upwards [b.physical.eventually_nativePackets (G := G) (aux := aux) (q := q) f hf c k 1,
    (b.program.table P lib physical).stretched b.rho_omega.le,b.eventually_word_capacity 1 1,
    b.eventually_lengths 0,StartupArena.eventually_fits hx hxa,eventually_ge_atTop 1]
    with n pkt tables words sizes alloc hn
  intro r T W R link l size ord common chart prime alg reader charge header hheader free arena
  have geo := tables (b.physical.teamsPred n)
  have hfree : arena.literal = literal s.α n := geo.literalSize
  let loc : ReaderPlacement W := ⟨0,0,0,0,0,0,0,0,fun _ => 0⟩
  have hp := pkt chart reader charge 0 0 0 0 0 loc.extension
  change 1*((reader.packetAt loc).bits.length+_+_+1+_) < r at hp
  rw [one_mul,reader.packetAt_length] at hp
  have copied : reader.packetBitCount ≤ r := by omega
  have big := sizes.teams.1
  have pos : 1 ≤ block ((s.τ:ℝ)/5) n := by
    apply Nat.le_floor
    simpa only [Nat.cast_one] using Real.one_le_rpow (by exact_mod_cast hn : 1 ≤ (n:ℝ))
      (show 0 ≤ 1-(s.τ:ℝ)/5/3 by linarith [s.tau_small,s.alpha_small])
  have hlink : link = TeamScales.link ((s.τ:ℝ)/5) R n := by
    dsimp [link,R]
    rw [(b.sizes hn).1]
    rfl
  have hfit := alloc r R header reader.packetBitCount W (stretch_one ..) big
    (hlink ▸ hheader) (copied.trans (Nat.le_mul_of_pos_right _ pos)) words.1
  have eq : arena = (⟨R,r,literal s.α n,TeamScales.link ((s.τ:ℝ)/5) R n,
      header,reader.packetBitCount⟩ : StartupArena) := by
    change (⟨R,r,arena.literal,link,header,reader.packetBitCount⟩ : StartupArena) = _
    rw [hfree,hlink]
  exact ⟨copied,eq.symm ▸ hfit⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedProfileClock
section
/-! # The chosen reader and the reserved geometry circuit on the same team clock -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Branch Crossing VPVNP BurstRAM TeamScales TeamContraction TeamContraction.ProcessorSlots RoutingISA
open PackedHistoryCircuit.Normalized
open scoped Classical

universe u
variable {D m : ℕ} [NeZero D] {F : Type} [Field F] {e : PaidIdentity F D m} {S : SiteSchedule e}
    {a extra E dlog Q A B j : ℕ} {s : EpochScales S a extra}
    {ι : Type} [Fintype ι] {aux : ι → F} {q : ℕ}

private theorem eventually_exterior_ticks {ξ : ℝ} (positive : 0 < ξ) (factor : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, factor*exterior ξ r n ≤ ticks ξ r n := by
  filter_upwards [eventually_rpow_gap (show 1-ξ < 1-ξ/2 by linarith) factor] with n bound
  intro r
  apply Nat.le_floor
  have low := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) (1-ξ))
  change ((width n (1-ξ)):ℝ) ≤ _ at low
  simp only [exterior,Nat.cast_mul]
  calc
    _ = (r:ℝ)*((factor:ℝ)*(width n (1-ξ):ℝ)) := by ring
    _ ≤ (r:ℝ)*((factor:ℝ)*(n:ℝ)^(1-ξ)) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg r)

/-- Any fixed share of the team clock pays for the real signed reader boot,
all broadcast comparisons, the full team pin scan and the geometry interpreter.
The measured geometry time includes the reserved, physically lowered gates. -/
theorem JointSchedule.eventually_signed_profile_clock (b : JointSchedule.{u} s (E+1) dlog Q A B j)
    (adv : ℕ → ℕ) (poly : PolynomiallyBounded adv) (c k factor : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let W := b.physical.word n
      let R := b.physical.teamsPred n+1
      let T := adv (adviceScale b.σ b.ρ n)
      let ξ := (s.τ:ℝ)/5
      ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField e aux q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart R r (b.physical.multBits n) (b.physical.tally n) W (T+6)),
        reader.charge ≤ c*(T+1)^k →
        ∀ (loc : ReaderPlacement W) (f : BroadcastFrame) (frame geometry : ℕ), f.Fits W frame →
          f.processors = r → f.teams = R → f.link = link ξ R n →
          geometry ≤ r*width n (95/100:ℝ) →
          let p := reader.packetAt loc
          factor*(jointBudget p.bits.length W+f.readTicks+2+((pinSetup.slots+17*(r*literal s.α n)+1)+geometry)) ≤
            ticks ξ r n := by
  have hα : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have hτ : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have gap : (s.τ:ℝ)/5 < (s.α:ℝ)/3 := by linarith [s.tau_small]
  filter_upwards [b.physical.eventually_nativePackets (G := e) (aux := aux) (q := q) adv poly c k 1,
    eventually_literals_le gap 17,eventually_exterior_ticks (show 0 < (s.τ:ℝ)/5 by positivity) (500*factor),
    eventually_ge_atTop 1] with n packets lits time hn
  intro r W R T ξ l size ord common chart _ _ reader charge loc f frame geometry fit procs teams peer geo p
  have jp := packets chart reader charge loc.valuation loc.entry loc.row loc.column loc.totals loc.extension
  change 1*(p.bits.length+jointBudget p.bits.length W+_+1+_) < r at jp
  have read := f.readTicks_le_exterior fit ξ n (teams ▸ peer)
  rw [procs,teams] at read
  have positive : 0 < link ξ R n := peer ▸ fit.width
  have count : R ≤ width n (1-ξ) := (Nat.div_pos_iff.mp positive).2
  have hr : 1 ≤ r := stretch_one ..
  have xr : r ≤ exterior ξ r n := Nat.le_mul_of_pos_right _ (by have : 1 ≤ R := Nat.succ_pos _; omega)
  have xt : R ≤ exterior ξ r n := count.trans (Nat.le_mul_of_pos_left _ hr)
  have once : 17*(r*literal s.α n) ≤ exterior ξ r n := by rw [← Nat.mul_assoc]; exact lits r
  have wg : width n (95/100:ℝ) ≤ width n (1-ξ) := Nat.floor_mono
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1 ≤ (n:ℝ))
      (by dsimp only [ξ]; linarith [s.tau_small,s.alpha_small]))
  have gc : geometry ≤ exterior ξ r n := geo.trans (Nat.mul_le_mul_left r wg)
  have fixed : pinSetup.slots ≤ 100 := by decide
  have bound : jointBudget p.bits.length W+f.readTicks+2+((pinSetup.slots+17*(r*literal s.α n)+1)+geometry)
      ≤ 500*exterior ξ r n := by omega
  calc
    _ ≤ factor*(500*exterior ξ r n) := Nat.mul_le_mul_left factor bound
    _ = (500*factor)*exterior ξ r n := by ring
    _ ≤ _ := time r

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPhysicalRoomReader
section
/-! # The final reader and the unary source roster on the selected schedule

The selected board has one physical query bit per pin or subtotal digit and
one free input per finite-field guess. The packet bound also charges the
entire rectangular subtotal roster across all teams. This supplies a
length-only bound on all unary source slots even before choosing any path.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueEntryInput ResidueRates ResiduePins DiagonalResidueRAM
open VPVNP VPVNP.BurstRAM TeamScales TeamContraction.ProcessorSlots Filter
open scoped Classical

variable {F : Type*} [Field F] {D m : ℕ} {G : PaidIdentity F D m}
    {ι : Type} [Fintype ι] {aux : ι → F} {q l size : ℕ}
    {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField G aux q l size ord} {chart : AdvisedBranch common}
    [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]

variable {R r W pin : ℕ}

local notation "par" => pairedTableParameters (l+1) size
local notation "labels" => Fintype.card (G.Entry ⊕ ι)
local notation "query" => Board.Physical par pin W (G.Entry ⊕ ι)
local notation "guesses" reader => Guess (Fin par) (ChosenReader.gridRank reader)
  (Nat.clog 2 common.p+1) (Nat.clog 2 common.p)


/-- The combined physical input, private guess, gate and machine word counts
are bounded by the charge of this particular chosen board circuit. -/
theorem ChosenReader.dimensions_le_charge (reader : ChosenReader chart R r W W W pin) :
    Fintype.card query + Fintype.card (guesses reader) + reader.gates + W ≤ reader.charge := by
  let x : ReaderSizes := ⟨par,adviceGateBudget (2*(l+1)) l size,labels,W,pin,W,
    Module.finrank (ZMod common.p) chart.E,reader.gridRank,W,common.p,common.p^reader.power,
    chart.pinRadius R r,(common.p^reader.power-1)*chart.degreeSum,reader.gridCard⟩
  have u : Fintype.card query = x.publicBits := by simp [Board.Physical,ReaderSizes.publicBits,x]
  have v : Fintype.card (guesses reader) = x.guessBits := by
    simp [ReaderSizes.guessBits,ResidueEntryBudget.guessWidth,x]
  rw [u,v]
  change x.publicBits+x.guessBits+reader.gates+x.word ≤ x.stagedCharge reader.gates
  have square := Nat.le_self_pow (by decide : 2 ≠ 0) (x.publicBits+x.guessBits+reader.gates+x.word+1)
  dsimp only [ReaderSizes.stagedCharge]
  omega

/-- Bounds for the source records, actual scalar RAM dimensions and circuit
literal, expressed in one scale used by the signed arena. -/
structure ChosenReader.PhysicalRoom (reader : ChosenReader chart (R+1) r W W W pin) (ceiling : ℕ) : Prop where
  parameters : par ≤ ceiling
  gadgets : labels ≤ ceiling
  word : W ≤ ceiling
  queryBits : Fintype.card query ≤ ceiling
  choiceBits : Fintype.card (guesses reader) ≤ ceiling
  gates : reader.gates ≤ ceiling
  pinBits : (par+2)*pin ≤ ceiling
  packet : reader.packetBitCount ≤ ceiling
  exponentWidth : Nat.clog 2 (r*(2*l+1)+1) ≤ W
  powerSlots : (R+1)*(par*Nat.clog 2 (r*(2*l+1)+1)) ≤ ceiling

/-- The finite type of weighted occurrences is the real batch, parameter
and binary-digit product counted in the source roster. -/
theorem ChosenReader.PhysicalRoom.power_card {reader : ChosenReader chart (R+1) r W W W pin} {C : ℕ}
    (room : reader.PhysicalRoom C) :
    Fintype.card (CellEntries.PowerSlot (Fin (R+1)) (Fin par) (Nat.clog 2 (r*(2*l+1)+1))) ≤ C := by
  simpa only [CellEntries.PowerSlot,Fintype.card_prod,Fintype.card_fin] using room.powerSlots

variable [NeZero D] {S : PackedHistoryCircuit.Normalized.SiteSchedule G}
    {a extra E d Q A B j : ℕ} {s : EpochScales S a extra}

/-- A single length threshold gives the final signed allocator its linear
ceiling, uniformly before the field chart, scalar circuit, word operands,
and assigned term are chosen. The startup packet and the whole unary roster
in fact each fit within the batch itself. -/
theorem JointSchedule.eventually_reader_physical_room (b : JointSchedule s (E+1) d Q A B j)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ l, n = l+1 →
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let W := b.physical.word n
      let T := f (adviceScale b.σ b.ρ n)
      ∀ {size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField G aux q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart R r W W W (T+6)),
        reader.charge ≤ c*(T+1)^k →
          reader.PhysicalRoom (r*n+1) ∧ reader.packetBitCount < r ∧
          R*(pairedTableParameters (l+1) size*Nat.clog 2 (r*(2*l+1)+1)) < r := by
  filter_upwards [b.physical.eventually_nativePackets (G:=G) (aux:=aux) (q:=q) f hf c k 1,
    b.eventually_word_capacity 1 1] with n packets words
  intro l eqn
  subst n
  intro r R W T size ord common chart prime alg reader bound
  let h := pairedTableParameters (l+1) size
  let u := Fintype.card (Board.Physical h (T+6) W (G.Entry ⊕ ι))
  let width := Nat.clog 2 (r*(2*l+1)+1)
  let loc : ReaderPlacement W := ⟨0,0,0,0,0,0,0,0,fun _ => 0⟩
  have paid := packets chart reader bound 0 0 0 0 0 loc.extension
  change 1*((reader.packetAt loc).bits.length+_+reader.charge+1+R*((h+labels)*W)) < r at paid
  rw [one_mul,reader.packetAt_length] at paid
  have costs := reader.dimensions_le_charge
  have hr := stretch_one b.ρ (l+1)
  have rn : r ≤ r*(l+1)+1 := (Nat.le_mul_of_pos_right r (Nat.succ_pos l)).trans (Nat.le_succ _)
  have wpos : 0 < W := by
    have cap : 1*(r*(l+1)+1)^1 < 2^W := words.2.2.1
    by_contra! bad
    rw [show W=0 by omega] at cap
    simp at cap
  have hw : width ≤ W := by
    apply LE.le.trans _ words.1
    rw [Shortening.PublicCapacity.public_logWidth]
    apply Nat.clog_mono_right
    change r*(2*l+1)+1 ≤ 2*(l+1)*r
    have pos : 1 ≤ r := hr
    nlinarith only [pos]
  have rect : R*(h*width) ≤ R*((h+labels)*W) :=
    Nat.mul_le_mul_left R (Nat.mul_le_mul (Nat.le_add_right ..) hw)
  have slots : R*(h*width) < r := by omega
  have us : u = 2*((h+2)*(T+6))+(h+labels)*W := by simp [u]
  have dims : h+labels ≤ u := (Nat.le_mul_of_pos_right _ wpos).trans (us ▸ Nat.le_add_left ..)
  change u + _ + reader.gates + W ≤ reader.charge at costs
  refine ⟨⟨?_,?_,?_,show u ≤ _ by omega,?_,?_,show (h+2)*(T+6) ≤ _ by omega,?_,hw,slots.le.trans rn⟩,?_,slots⟩
  all_goals omega

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeTimedArenaSchedule
section
/-! # The selected residue reader's two native modes on the calibrated schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP BurstRAM TeamScales TeamContraction TeamContraction.ProcessorSlots
open Branch Crossing MvPolynomial RoutingISA RoutingISA.Evaluator TeamSite Filter
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {G : PaidIdentity F D m}
variable {S : PackedHistoryCircuit.Normalized.SiteSchedule G}
variable {a extra E d Q A B j : ℕ} {s : EpochScales S a extra}
variable {ι : Type} [Fintype ι] {aux : ι → F} {q : ℕ}

set_option maxRecDepth 4500 in
/-- On the true joint length sequence, the selected residue reader's packet and
the ordinary scalar bank fit on every team. Its sewn contraction therefore has
exactly the reference and positive evaluator terms, simultaneously for every chart,
placement of the remaining evaluator fields, private site descriptions and live pin. -/
theorem JointSchedule.eventually_chosen_packet_modes (b : JointSchedule s (E+1) d Q A B j)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k : ℕ)
    {Qstate Γ : Type} [Fintype Qstate] {μ g : ℕ} (eval : Code) (he : eval.withoutAccept = true)
    (lib : Fin 8 → Macro Qstate Γ μ g) (mark : Fin 8 → Γ) (distinct : ∀ i, (lib i).alphabet.blank ≠ mark i) :
    let P := (withStartup eval).program
    let physical := TimedProcessor.machine P lib mark
    let ξ := (s.τ:ℝ)/5
    ∀ᶠ t : ℕ in atTop, let n := t+1
      let r := stretch b.ρ n
      let H := b.physical
      let W := H.word n
      let R := H.teamsPred n
      let T := f (adviceScale b.σ b.ρ n)
      let e := Wires.sortExponent (block ξ n)
      ∃ geo : Scale physical ((withStartup eval).slots+1) 64 32 s.α ξ r n R W e,
      ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField G aux q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart (R+1) r (H.multBits n) (H.tally n) W (T+6)),
        reader.charge ≤ c*(T+1)^k → ∀ (L : Routing.WireLayout (R+1) r (H.link n)), 0 < L.header →
        let free := freeWidth physical s.α 32 64 r W n
        let arena := programArena physical R r W n free (link ξ (R+1) n) L.header reader.packetBitCount
        ∀ (valuation entry totals : Fin (R+1) → ℕ) (extension : Fin (R+1) → Fin 81 → Word W),
          AllocatedPacketModes eval lib mark geo L.header reader.packetBitCount
            (fun u => reader.packetAt (ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extension u))) := by
  intro P physical ξ
  have τpos : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have positive : 0 < ξ := by dsimp [ξ]; positivity
  have small : ξ ≤ 1 := by dsimp [ξ]; linarith [s.tau_small,s.alpha_small]
  have eta : 2*(s.α:ℝ) ≤ 1-ξ := by dsimp [ξ]; linarith [s.tau_small,s.alpha_small]
  filter_upwards [eventually_modes_of_geometry positive small eta eval he lib mark distinct,
    (tendsto_add_atTop_nat 1).eventually ((b.program.table P lib physical).stretched b.rho_omega.le),
    (tendsto_add_atTop_nat 1).eventually (b.eventually_lengths 0),
    (tendsto_add_atTop_nat 1).eventually (b.eventually_physical_arena (G:=G) (aux:=aux) (q:=q) f hf c k P lib physical)]
    with t modes tables sizes room
  intro n r H W R T e
  have hn : 1 ≤ n := Nat.succ_pos t
  have teamBound : R+1 ≤ width n (2*(s.α:ℝ)) := Nat.le_floor sizes.teams.2
  have linkEq : H.link n = link ξ (R+1) n := by
    dsimp only [H,R,ξ]
    rw [(b.sizes hn).1]
    rfl
  have geo : Scale physical ((withStartup eval).slots+1) 64 32 s.α ξ r n R W e := tables R
  have identity := modes s.α R r W e (stretch_one ..) teamBound geo
  refine ⟨geo,?_⟩
  intro l size ord common chart prime alg reader charge L hdr free arena valuation entry totals extension
  have three := L.three
  let edge : Routing.Block (R+1) := ⟨(⟨0,by omega⟩,⟨1,by omega⟩),Nat.zero_lt_one⟩
  have hcap : L.header ≤ r*H.link n := by have := L.fits edge; omega
  obtain ⟨copies,_,ceiling⟩ := room chart reader charge L.header hcap
  have allocated : arena.next+r*n < 2^W := by
    dsimp only [arena,programArena]
    rw [←linkEq]
    exact ceiling
  exact identity.allocated eval lib mark geo L.header reader.packetBitCount _
    three hdr (linkEq ▸ hcap) (fun u => (reader.packetAt_length _).le) copies
    ((Nat.le_add_right arena.next (r*n)).trans_lt allocated)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeTimedArenaChecks
section
/-! # Both modes and the complete malformed-exterior test for the selected reader -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP BurstRAM TeamScales TeamContraction TeamContraction.ProcessorSlots
open Branch Crossing MvPolynomial RoutingISA RoutingISA.Evaluator TeamSite Filter
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {G : PaidIdentity F D m}
variable {S : PackedHistoryCircuit.Normalized.SiteSchedule G}
variable {a extra E d Q A B j : ℕ} {s : EpochScales S a extra}
variable {ι : Type} [Fintype ι] {aux : ι → F} {q : ℕ}

set_option maxRecDepth 4500 in
/-- On the true joint length sequence, the selected residue reader's packet and
the ordinary scalar bank fit on every team. Its sewn contraction therefore has
exactly the reference and positive evaluator terms, simultaneously for every chart,
placement of the remaining evaluator fields, private site descriptions and live pin. -/
theorem JointSchedule.eventually_chosen_packet_checks (b : JointSchedule s (E+1) d Q A B j)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k : ℕ)
    {Qstate Γ : Type} [Fintype Qstate] {μ g : ℕ} (eval : Code) (he : eval.withoutAccept = true)
    (lib : Fin 8 → Macro Qstate Γ μ g) (mark : Fin 8 → Γ) (distinct : ∀ i, (lib i).alphabet.blank ≠ mark i) :
    let P := (withStartup eval).program
    let physical := TimedProcessor.machine P lib mark
    let ξ := (s.τ:ℝ)/5
    ∀ᶠ t : ℕ in atTop, let n := t+1
      let r := stretch b.ρ n
      let H := b.physical
      let W := H.word n
      let R := H.teamsPred n
      let T := f (adviceScale b.σ b.ρ n)
      let e := Wires.sortExponent (block ξ n)
      ∃ geo : Scale physical ((withStartup eval).slots+1) 64 32 s.α ξ r n R W e,
      ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField G aux q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart (R+1) r (H.multBits n) (H.tally n) W (T+6)),
        reader.charge ≤ c*(T+1)^k → ∀ (L : Routing.WireLayout (R+1) r (H.link n)), 0 < L.header →
        let free := freeWidth physical s.α 32 64 r W n
        let arena := programArena physical R r W n free (link ξ (R+1) n) L.header reader.packetBitCount
        ∀ (valuation entry totals : Fin (R+1) → ℕ) (extension : Fin (R+1) → Fin 81 → Word W),
          let pack := fun u => reader.packetAt (ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extension u))
          AllocatedPacketModes eval lib mark geo L.header reader.packetBitCount pack ∧
          AllocatedPacketReady eval lib mark geo L.header reader.packetBitCount pack ∧
          AllocatedPacketRejects eval lib mark geo L.header reader.packetBitCount pack := by
  intro P physical ξ
  have τpos : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have positive : 0 < ξ := by dsimp [ξ]; positivity
  have small : ξ ≤ 1 := by dsimp [ξ]; linarith [s.tau_small,s.alpha_small]
  have eta : 2*(s.α:ℝ) ≤ 1-ξ := by dsimp [ξ]; linarith [s.tau_small,s.alpha_small]
  filter_upwards [b.eventually_chosen_packet_modes (aux:=aux) (q:=q) f hf c k eval he lib mark distinct,
    (tendsto_add_atTop_nat 1).eventually (eventually_allocatedPacketReady eval lib mark positive small eta),
    (tendsto_add_atTop_nat 1).eventually (b.eventually_lengths 0),
    (tendsto_add_atTop_nat 1).eventually (b.eventually_physical_arena (G:=G) (aux:=aux) (q:=q) f hf c k P lib physical)]
    with t offered checks sizes room
  intro n r H W R T e
  have hn : 1 ≤ n := Nat.succ_pos t
  have linkEq : H.link n = link ξ (R+1) n := by
    dsimp only [H,R,ξ]
    rw [(b.sizes hn).1]
    rfl
  obtain ⟨geo,modes⟩ := offered
  refine ⟨geo,?_⟩
  intro l size ord common chart prime alg reader charge L hdr free arena valuation entry totals extension pack
  have identity := modes chart reader charge L hdr valuation entry totals extension
  have three := L.three
  let edge : Routing.Block (R+1) := ⟨(⟨0,by omega⟩,⟨1,by omega⟩),Nat.zero_lt_one⟩
  have hcap : L.header ≤ r*H.link n := by have := L.fits edge; omega
  obtain ⟨copies,_,ceiling⟩ := room chart reader charge L.header hcap
  have allocated : arena.next+r*n < 2^W := by
    dsimp only [arena,programArena]
    rw [←linkEq]
    exact ceiling
  have ready := checks geo L.header reader.packetBitCount pack three sizes.teams.2 hdr
    (linkEq ▸ hcap) (fun u => (reader.packetAt_length _).le) copies
    ((Nat.le_add_right arena.next (r*n)).trans_lt allocated)
  exact ⟨identity,ready,ready.rejects eval lib mark geo L.header reader.packetBitCount pack he⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeTimedReaderSites
section
/-! # The broadcast-mode identity on the chosen reader's joint literal itself -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamScales TeamSite
open Branch Crossing MvPolynomial TeamContraction TeamContraction.ProcessorSlots
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {common : CommonField paid aux q k s ord}
variable {chart : AdvisedBranch common} [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
variable {R r mult tally w pins n e m g : ℕ} {Q Γ : Type} [Fintype Q] {α ξ : ℝ}
variable (reader : ChosenReader chart (R+1) r mult tally w pins)
variable (eval : Code) (lib : Fin 8 → Macro Q Γ m g) (mark : Fin 8 → Γ)
local notation "P" => Code.program (withStartup eval)
local notation "physical" => TimedProcessor.machine P lib mark
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pins
local notation "l" => link ξ (R+1) n
local notation "a" => freeWidth physical α 32 64 r w n
local notation "off" => adviceOffsetWith physical r 32 64 w n
variable (geo : Scale (TimedProcessor.machine (withStartup eval).program lib mark) ((withStartup eval).slots+1) 64 32 α ξ r n R w e)
variable (L : Routing.WireLayout (R+1) r (link ξ (R+1) n))
local notation "arena" => reader.startupArenaWith (n:=n) (reg:=64) physical a l L.header
variable (valuation entry totals : Fin (R+1) → ℕ) (extension : Fin (R+1) → Fin 81 → Word w)
local notation "place" => fun u : Fin (R+1) => ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extension u)
local notation "pack" => fun u : Fin (R+1) => reader.packetAt (place u)
variable (D : Packing.Directory.Layout) (boot geom : GeometryAdvice.Stripe)
variable (bootBits geomBits : Fin (R+1) → List Bool) (strings : Fin D.entries → Fin D.description → Bool)

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1800000 in
/-- The site's actual startup data, including the two boot/geometry stripes and the
private half-literal of the stored directory, is the very wiring in the native mode sum. -/
theorem ChosenReader.sewn_startup_modes (modes : AllocatedPacketModes eval lib mark geo L.header reader.packetBitCount pack)
    (extra : Fin (R+1) → Arg → Word w) (regs : Fin (R+1) → Bank w)
    (advice : Fin (R+1) → Fin r → Bool) (free : Fin (R+1) → Fin r → Fin a → Bool)
    (pin : Fin indexWidth → Bool) :
    let S := TimedProcessor.scaleData P lib mark geo extra regs advice free
    let T := reader.startupSitesWith physical P S place geo.fits D boot geom bootBits geomBits strings L.header
    let G := wiringWith physical P T indexWidth l n e geo.fits
    let args := fun u => (arena).unitAddresses off (pack u)
    signedContraction G.slot pin =
      (if pin=(pack 0).reference then 1 else 0) +
      ∑ ext, ∏ u, positiveMaskedNativeValue G eval (TeamSiteEvents.macros lib (n^25+1))
        T.publicWords T.registers args pin (ticks ξ r n) (TeamScales.width n (1/2)) (n^25) ext u := by
  intro S T G args
  have banks : (fun u => (reader.siteOperandsWith physical P S place geo.fits L.header u).bank (extra u)) =
      fun u => ((arena).operands u off (pack u)).bank (extra u) := by
    funext u
    rw [reader.siteOperands_arenaWith physical P S geo.fits valuation entry totals extension L u]
  let pub := fun u => ((arena).operands u off (pack u)).bank (extra u)
  have publicEq : T.publicWords = pub := banks
  let chosen := TimedProcessor.scaleData P lib mark geo pub regs (fun _ _ => false) T.free
  have same : T = chosen.withPacket pack :=
    congrArg (fun words => { T with publicWords := words }) publicEq
  rw [show G = wiringWith physical P (chosen.withPacket pack) indexWidth l n e geo.fits from
    congrArg (fun data => wiringWith physical P data indexWidth l n e geo.fits) same,publicEq]
  exact modes extra regs T.free pin

set_option maxRecDepth 3500 in
/-- On precisely the same jointly installed site, every packet fits and its unit
time is charged. The positive product vanishes for each malformed exterior wire. -/
theorem ChosenReader.sewn_startup_checks
    (ready : AllocatedPacketReady eval lib mark geo L.header reader.packetBitCount pack)
    (rejects : AllocatedPacketRejects eval lib mark geo L.header reader.packetBitCount pack)
    (extra : Fin (R+1) → Arg → Word w) (regs : Fin (R+1) → Bank w)
    (advice : Fin (R+1) → Fin r → Bool) (free : Fin (R+1) → Fin r → Fin a → Bool) :
    let S := TimedProcessor.scaleData P lib mark geo extra regs advice free
    let T := reader.startupSitesWith physical P S place geo.fits D boot geom bootBits geomBits strings L.header
    let G := wiringWith physical P T indexWidth l n e geo.fits
    let args := fun u => (arena).unitAddresses off (pack u)
    (∀ u, let addr := args u
      addr.Fitted G u (pack u) (T.publicWords u) off ∧
      packetUnitBudget addr.advice.count w (G.transferFrame u addr.header addr.dst)
        (G.pinLayout u addr.ibase addr.hbase addr.starbase) ≤ T.limit.val) ∧
    ∀ (pin : Fin indexWidth → Bool) ext, ¬ PositiveExterior G args pin w ext →
      (∏ u, positiveMaskedNativeValue G eval (TeamSiteEvents.macros lib (n^25+1))
        T.publicWords T.registers args pin T.limit.val T.burst.val (n^25) ext u) = 0 := by
  intro S T G args
  have words : T.publicWords = fun u => ((arena).operands u off (pack u)).bank (extra u) := by
    funext u
    change (reader.siteOperandsWith physical P S place geo.fits L.header u).bank (extra u) = _
    rw [reader.siteOperands_arenaWith physical P S geo.fits valuation entry totals extension L u]
  refine ⟨?_,rejects T extra words rfl⟩
  intro u
  rw [words]
  exact ready T extra u

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFixedSignedSites
section
/-! # The single signed site table for a fixed shortening and prime-field cube -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP BurstRAM Branch Crossing TeamScales TeamContraction TeamContraction.ProcessorSlots
open RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine TeamSite Filter _root_.OAI.Computability.BorderVNP.Cube
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators

variable {D m : ℕ} {F K : Type*} [Field F] [Field K] (G : PaidIdentity F D m) (cube : FixedCube K)

local notation "entries" => TableEntry cube.pred cube.b cube.h cube.copies cube.width

/-- Number each scalar position in the shared reader's own coordinate order. -/
noncomputable def FixedCube.scalarNumber : G.Entry ⊕ entries ↪ ℕ :=
  (Fintype.equivFin (G.Entry ⊕ entries)).toEmbedding.trans Fin.valEmbedding

/-- Literal table of cube scalar IDs used by the native packet and tally operations. -/
noncomputable def FixedCube.cubeID (v : entries) : ℕ := cube.scalarNumber G (Sum.inr v)

/-- Original shortening and cube entries always address separate scalar words,
including when their field values are equal or vanish. -/
theorem FixedCube.paid_ne_cube (i : G.Entry) (v : entries) :
    cube.scalarNumber G (.inl i) ≠ cube.cubeID G v := by
  intro h
  have eq := (cube.scalarNumber G).injective h
  cases eq

/-- The universal machine's actual finite program. Its only private routine
restores the occupied external spans, translates the original directory and
executes its checks. Its physical timer covers every malformed input too.
This table is fixed before the length, possible border circuit, or field chart. -/
noncomputable def FixedCube.signedSiteProgram : UniversalMachine.Program :=
  TimedProcessor.machine (signedProgram (cube.cubeID G)).program
    (siteLibrary SparseExterior.driver) (fun _ => some false)

/-- Joint startup, address and exterior-rejection checks on a single length
for the actual sparse signed site program. -/
def SignedSitesAt [NeZero D]
    {S : PackedHistoryCircuit.Normalized.SiteSchedule G} {extra E d Q A B j : ℕ}
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule s (E+1) d Q A B j)
    (φ : K →+* F) (q : ℕ) (f : ℕ → ℕ) (c k n : ℕ) : Prop :=
    let eval := signedBody (cube.cubeID G)
    let lib := siteLibrary SparseExterior.driver
    let mark : Fin 8 → Option Bool := fun _ => some false
    let physical := cube.signedSiteProgram G
    let ξ := (s.τ:ℝ)/5
    let r := stretch b.ρ n
    let H := b.physical
    let W := H.word n
    let R := H.teamsPred n
    let T := f (adviceScale b.σ b.ρ n)
    let e := Wires.sortExponent (block ξ n)
    ∃ geo : Scale physical ((withStartup eval).slots+1) 64 32 s.α ξ r n R W e,
    ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
      {common : CommonField G (φ ∘ cube.table) q l size ord} (chart : AdvisedBranch common)
      [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
      (reader : ChosenReader chart (R+1) r (H.multBits n) (H.tally n) W (T+6)),
      reader.charge ≤ c*(T+1)^k → ∀ (L : Routing.WireLayout (R+1) r (H.link n)), 0 < L.header →
      let free := freeWidth physical s.α 32 64 r W n
      let arena := programArena physical R r W n free (link ξ (R+1) n) L.header reader.packetBitCount
      ∀ (valuation entry totals : Fin (R+1) → ℕ) (extension : Fin (R+1) → Fin 81 → Word W),
        let pack := fun u => reader.packetAt (ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extension u))
        AllocatedPacketModes eval lib mark geo L.header reader.packetBitCount pack ∧
        AllocatedPacketReady eval lib mark geo L.header reader.packetBitCount pack ∧
        AllocatedPacketRejects eval lib mark geo L.header reader.packetBitCount pack

set_option maxRecDepth 4500 in
/-- All sufficiently large lengths simultaneously support the genuine fixed
signed program, sparse private library and both checked startup modes.
The uniform cutoff precedes the common advice field and every later reader. -/
theorem JointSchedule.eventually_fixed_signed_sites [NeZero D]
    {S : PackedHistoryCircuit.Normalized.SiteSchedule G} {extra E d Q A B j : ℕ}
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule s (E+1) d Q A B j)
    (φ : K →+* F) (q : ℕ) (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k : ℕ) :
    ∀ᶠ t : ℕ in atTop, SignedSitesAt G cube b φ q f c k (t+1) := by
  exact b.eventually_chosen_packet_checks (G := G) (aux := φ ∘ cube.table) (q := q) f hf c k
    (signedBody (cube.cubeID G)) (signedBody_withoutAccept _) (siteLibrary SparseExterior.driver)
    (fun _ => some false) (fun _ => (by decide : (none : Option Bool) ≠ some false))

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedDeploymentBase
section
/-! # The signed processor's initial ordinary operands before any public profile -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP BurstRAM Crossing TeamScales TeamContraction TeamContraction.ProcessorSlots
open RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine TeamSite Packing.RoutingOutputs
open PackedHistoryCircuit
open FieldProcessor (Scale freeWidth)
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 4000

variable {D m : ℕ} {F K : Type} [Field F] [Field K] (paid : PaidIdentity F D m) (cube : FixedCube K)
    {n R r w ec : ℕ} {α ξ : ℝ}
    (geo : Scale (cube.signedSiteProgram paid) ((withStartup (signedBody (cube.cubeID paid))).slots+1)
      64 32 α ξ r n R w ec)
    (A : StartupArena) (task : SignedTaskArena.Layout) (origin inputs guesses gates : ℕ)
local notation "siteProgram" => Code.program (signedProgram (cube.cubeID paid))
local notation "lib" => siteLibrary SparseExterior.driver
local notation "clockMark" => fun _ : Fin 8 => some false

/-- Every team starts with the original fixed timed program, its true input
and gate ranges, empty registers, and the same reserved geometry output.
The startup literal subsequently supplies each team's field and reference packet. -/
noncomputable def FixedCube.signedTaskData :
    SiteData R r 64 32 w (freeWidth (cube.signedSiteProgram paid) α 32 64 r w n) :=
  TimedProcessor.scaleData siteProgram lib clockMark geo
    (fun _ => task.ordinary A origin 0 inputs guesses gates (fun _ => 0))
    (fun _ _ => 0) (fun _ _ => false) (fun _ _ _ => false)

local notation "data" => cube.signedTaskData paid geo A task origin inputs guesses gates
local notation "blank" => TimedProcessor.scaleData siteProgram lib clockMark geo
  (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => false) (fun _ _ _ => false)

/-- This is the signed task overlay used by the lead reader and private calls.
The time and private burst limits are the selected physical integers. -/
theorem FixedCube.signedTaskData_actual :
    data = SignedTaskArena.withOrdinary blank (fun _ => task) A (fun _ => origin) (fun _ => 0)
      (fun _ => inputs) (fun _ => guesses) (fun _ => gates) ∧
    (data).limit.val = ticks ξ r n ∧ (data).burst.val = TeamScales.width n (1/2:ℝ) :=
  ⟨rfl,rfl,rfl⟩

/-- The same ordinary boot operands select the actual geometry's cable array
and its demand stream, as well as the residue circuit's entry word. -/
theorem FixedCube.signedTaskData_publication (u : Fin (R+1)) :
    (data).publicWords u = core (withDemandBase
      (task.routeBank A.frame (fun j : Arg => if j = 20 then TeamTapeInputEmit.word w (task.entry w inputs guesses gates) else 0)) A.next)
      origin task.cube.cables task.cube.cells := by
  funext j
  fin_cases j <;> rfl

end Diagonal

end BorderVNP
end Computability
end OAI
end
end
