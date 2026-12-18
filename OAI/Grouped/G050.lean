module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Grouped.G049
public import OAI.Grouped.G034
public import OAI.Grouped.G047
public import OAI.Grouped.G037
public import OAI.Fused.B0376x0
public import OAI.Fused.W0057
public import OAI.Grouped.G048
public import OAI.Grouped.G029
public import OAI.Grouped.G046
public import OAI.Fused.B0320x1
public import OAI.Grouped.G038
public import OAI.Fused.W0019

@[expose] public section

-- CLEAN MODULE OAI.Compact.P110
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedSubdivisionGateSource
section


/-! # Boolean source operands for the actual sparse subdivision commands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)



/-- Physical widths, endpoint pointers, live flags and retained work-prefix lookups. -/
structure Fields (m np extra d d' w : ℕ) (σ : Type*) where
  /-- Cable widths, with zero in every unoccupied slot. -/
  edgeWidth : Fin m → Fin w → σ
  /-- Exterior widths, with zero in every unoccupied slot. -/
  portWidth : Fin np → Fin w → σ
  /-- Old endpoint owners, used to suppress the second record of a loop. -/
  oldPtr : End m np → Fin d → σ
  /-- Successor endpoint owners in the new site directory. -/
  newPtr : End ((extra+1)*m) np → Fin d' → σ
  /-- Actual old incidence starts, including the loop prefix. -/
  oldView : End m np → Fin w → σ
  /-- Actual new incidence starts. -/
  newView : End ((extra+1)*m) np → Fin w → σ
  /-- Live successor cable rows, including zero-width cables. -/
  present : Fin ((extra+1)*m) → σ
  /-- Work prefix returned by batched lookup on the old endpoint's site. -/
  work : End m np → Fin w → σ
  /-- Full old site extent returned by the same lookup. -/
  extent : End m np → Fin w → σ

variable {m np extra d d' w : ℕ} {σ : Type*} [Fintype σ] (F : Fields m np extra d d' w σ)

/-- Width wires of the old argument supplied by one retained candidate. -/
def widthPins : Old m np → Fin w → σ := Sum.elim (F.edgeWidth ∘ Prod.fst) F.portWidth

def positive (r : Old m np) : Expr σ :=
  .not (OAI.Computability.BorderVNP.ParseRecords.eqWord (fun j => .input (widthPins F r j)) (fun _ => .const false))

def distinct (i : Fin m) : Expr σ := .not (OAI.Computability.BorderVNP.ParseRecords.eqWord
  (fun j => .input (F.oldPtr (Layer.edgeEnd i true) j))
  (fun j => .input (F.oldPtr (Layer.edgeEnd i false) j)))

def enable : Row m np extra → Expr σ
  | .inl (.inl (i,false)) => .and (positive F (.inl (i,false))) (distinct F i)
  | .inl r => positive F r
  | .inr (e,j) => .input (F.present (hop e j.succ))

/-- The old cable's actual last reserved hop exists on a long route. -/
def long (x : σ → Bool) : Old m np → Bool
  | .inl (i,_) => x (F.present (hop i (Fin.last extra)))
  | .inr _ => false

def fetch {b : ℕ} (pins : End ((extra+1)*m) np → Fin b → σ)
    (r : Old m np) (j : Fin b) : Expr σ :=
  match r with
  | .inl (i,false) => mux (.input (F.present (hop i (Fin.last extra))))
      (.input (pins (oldTarget (.inl (i,false)) true) j)) (.input (pins (oldTarget (.inl (i,false)) false) j))
  | _ => .input (pins (oldTarget r false) j)

omit [Fintype σ] in
private theorem fetch_eval {b : ℕ} (pins : End ((extra+1)*m) np → Fin b → σ)
    (r : Old m np) (j : Fin b) (x : σ → Bool) :
    (fetch F pins r j).eval x = x (pins (oldTarget r (long F x r)) j) := by
  rcases r with ⟨i,side⟩ | p
  · cases side <;> cases h : x (F.present (hop i (Fin.last extra))) <;>
      simp [fetch,long,oldTarget,mux_eval,StatementCircuit.Expr.eval,h]
  · rfl

def args (row : Row m np extra) (j : Fin w) : Layer.Arg → Expr σ :=
  match row with
  | .inl r => fun
    | .work => .input (F.work (oldEnd r) j)
    | .extent => .input (F.extent (oldEnd r) j)
    | .clip => .const false
    | .oldBase => .input (F.oldView (oldEnd r) j)
    | .newBase => fetch F F.newView r j
    | .width => .input (widthPins F r j)
  | .inr (e,k) => fun
    | .work | .extent | .clip => .const false
    | .oldBase => .input (F.newView (relayLeft e k) j)
    | .newBase => .input (F.newView (relayRight e k) j)
    | .width => .input (F.edgeWidth e j)

def expr : Row m np extra × Layer.Column d' w → Expr σ
  | (r,.inl ()) => enable F r
  | (.inl r,.inr (.inl j)) => fetch F F.newPtr r j
  | (.inr (e,k),.inr (.inl j)) => .input (F.newPtr (relayLeft e k) j)
  | (r,.inr (.inr (a,j))) => args F r j a

/-- One sparse endpoint/relay operand row for each public rectangle position. -/
noncomputable def source : Frame σ (Row m np extra × Layer.Column d' w) := (Frame.initial id).step (expr F)

/-- The fixed rowwise selectors and width tests have linear word cost per output pin. -/
theorem source_size : (source F).size ≤
    Fintype.card (Row m np extra)*(1+d'+6*w)*(30*(d+w)+18) := by
  have hp (r : Old m np) : (positive F r).size ≤ 30*w+4 := by
    have h := OAI.Computability.BorderVNP.ParseRecords.eqWord_size (fun j => StatementCircuit.Expr.input (widthPins F r j))
      (fun _ => .const false) (fun _ => le_rfl) (fun _ => le_rfl)
    simp only [positive,StatementCircuit.Expr.size]; omega
  have hd (i : Fin m) : (distinct F i).size ≤ 30*d+4 := by
    have h := OAI.Computability.BorderVNP.ParseRecords.eqWord_size (fun j => StatementCircuit.Expr.input (F.oldPtr (Layer.edgeEnd i true) j))
      (fun j => .input (F.oldPtr (Layer.edgeEnd i false) j)) (fun _ => le_rfl) (fun _ => le_rfl)
    simp only [distinct,StatementCircuit.Expr.size]; omega
  have bound (i : Row m np extra × Layer.Column d' w) : (expr F i).size ≤ 30*(d+w)+18 := by
    rcases i with ⟨(⟨e,side⟩ | p) | ⟨e,k⟩,c⟩
    all_goals rcases c with u | j | ⟨a,j⟩
    all_goals try cases u
    all_goals try first | cases side <;> cases a | cases side | cases a
    all_goals simp only [expr,enable,args,fetch,mux,StatementCircuit.Expr.size]
    all_goals try (have hf := hp (.inl (e,false)); have ht := hp (.inl (e,true)); have he := hd e; omega)
    all_goals (have hh := hp (.inr p); omega)
  have h := Frame.step_size_le (Frame.initial (id : σ → σ)) (expr F) (30*(d+w)+18) bound
  have ha : Fintype.card Layer.Arg = 6 := by decide
  simpa only [source,Frame.initial_size,Nat.zero_add,Layer.Column,Fintype.card_prod,Fintype.card_sum,
    Fintype.card_unit,Fintype.card_fin,ha,Nat.add_assoc] using h

omit [Fintype σ] in
private theorem positive_eval (r : Old m np) (x : σ → Bool) :
    (positive F r).eval x = true ↔ 0 < value (x ∘ widthPins F r) := by
  have h := OAI.Computability.BorderVNP.ParseRecords.eqWord_eval (fun j => StatementCircuit.Expr.input (widthPins F r j)) (fun _ => .const false) x
  simp only [wordValue,StatementCircuit.Expr.eval,zero_value] at h
  simpa only [positive,StatementCircuit.Expr.eval,Bool.not_eq_true',Bool.eq_false_iff,Nat.pos_iff_ne_zero,Function.comp_def] using not_congr h

omit [Fintype σ] in
private theorem distinct_eval (e : Fin m) (x : σ → Bool) :
    (distinct F e).eval x = true ↔
      value (x ∘ F.oldPtr (Layer.edgeEnd e true)) ≠ value (x ∘ F.oldPtr (Layer.edgeEnd e false)) := by
  have h := OAI.Computability.BorderVNP.ParseRecords.eqWord_eval (fun j => StatementCircuit.Expr.input (F.oldPtr (Layer.edgeEnd e true) j))
    (fun j => .input (F.oldPtr (Layer.edgeEnd e false) j)) x
  simpa only [distinct,StatementCircuit.Expr.eval,Bool.not_eq_true',Bool.eq_false_iff,wordValue,
    Function.comp_def] using not_congr h

/-- Exact sparse row acceptance for any input bit assignment. -/
theorem source_enable (r : Row m np extra) (x : σ → Bool) :
    (source F).eval x (r,.inl ()) = true ↔ r.elim (fun z => 0 < value (x ∘ widthPins F z) ∧
      z.elim (fun p => p.2 = true ∨ value (x ∘ F.oldPtr (Layer.edgeEnd p.1 true)) ≠
        value (x ∘ F.oldPtr (Layer.edgeEnd p.1 false))) (fun _ => True))
      (fun p => x (F.present (hop p.1 p.2.succ)) = true) := by
  have ini : (Frame.initial (id : σ → σ)).eval x = x := funext fun i => Frame.initial_eval _ _ _
  rcases r with (⟨e,side⟩ | p) | ⟨e,k⟩
  · cases side <;> simp [source,expr,ini,enable,StatementCircuit.Expr.eval,positive_eval,distinct_eval]
  · simp [source,expr,ini,enable,positive_eval]
  · simp [source,expr,enable,StatementCircuit.Expr.eval]

/-- Pointer of the newly selected endpoint, or the true predecessor's relay destination. -/
def owner (x : σ → Bool) (r : Row m np extra) : ℕ :=
  value (x ∘ F.newPtr (r.elim (fun a => oldTarget a (long F x a)) (fun p => relayLeft p.1 p.2)))

/-- The actual returned ownership field agrees with the successor endpoint table. -/
theorem source_owner (r : Row m np extra) (x : σ → Bool) :
    value (fun j => (source F).eval x (r,.inr (.inl j))) = owner F x r := by
  have ini : (Frame.initial (id : σ → σ)).eval x = x := funext fun i => Frame.initial_eval _ _ _
  cases r with
  | inl r => simp [source,expr,ini,owner,fetch_eval,Function.comp_def]
  | inr z => rcases z with ⟨e,k⟩; simp [source,expr,owner,StatementCircuit.Expr.eval,Function.comp_def]

/-- The scalar operands of the actual equality command. Relays have zero work
and both words are already in their one-copy physical incidence array. -/
def values (x : σ → Bool) : Row m np extra → Layer.Arg → ℕ
  | .inl r,.work => value (x ∘ F.work (oldEnd r))
  | .inl r,.extent => value (x ∘ F.extent (oldEnd r))
  | .inl r,.oldBase => value (x ∘ F.oldView (oldEnd r))
  | .inl r,.newBase => value (x ∘ F.newView (oldTarget r (long F x r)))
  | .inl r,.width => value (x ∘ widthPins F r)
  | .inr (e,j),.oldBase => value (x ∘ F.newView (relayLeft e j))
  | .inr (e,j),.newBase => value (x ∘ F.newView (relayRight e j))
  | .inr (e,_),.width => value (x ∘ F.edgeWidth e)
  | _,_ => 0

/-- Every output operand bit belongs to its selected field, including the dynamic last hop. -/
theorem source_value (r : Row m np extra) (a : Layer.Arg) (x : σ → Bool) :
    value (fun j => (source F).eval x (r,.inr (.inr (a,j)))) = values F x r a := by
  have ini : (Frame.initial (id : σ → σ)).eval x = x := funext fun i => Frame.initial_eval _ _ _
  rcases r with r | ⟨e,k⟩ <;> cases a <;>
    simp [source,expr,ini,args,values,fetch_eval,StatementCircuit.Expr.eval,Function.comp_def,zero_value]

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedSubdivisionGateFields
section


/-! # Compiling subdivision commands from both genuine incidence address scans -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open Crossing CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork

variable {s m np extra C C' d d' k k' w : ℕ} {σ : Type*} [Fintype σ]
variable (old : CellAddressCircuit.Fields s m np C d k w σ)
variable (new : CellAddressCircuit.Fields (s+extra*m) ((extra+1)*m) np C' d' k' w σ)
variable (work extent : Fin s → Fin w → σ) (present : Fin ((extra+1)*m) → σ)

/-- All inputs and shared scan/lookup outputs, retained once for the complete rectangle. -/
abbrev Table (σ : Type*) (s m np extra w : ℕ) :=
  σ ⊕ ((CellAddressViews.View s m np s × Fin w) ⊕
    ((CellAddressViews.View (s+extra*m) ((extra+1)*m) np (s+extra*m) × Fin w) ⊕
      ((End m np × Fin w) ⊕ (End m np × Fin w))))

/-- Share both virtual singleton-cell incidence scans and the two work prefix lookups. -/
noncomputable def table : Frame σ (Table σ s m np extra w) :=
  (parallelFrame (Views.frame old) (parallelFrame (Views.frame new)
    (parallelFrame (Layer.prefixFrame old work) (Layer.prefixFrame old extent)))).withInput

/-- Input pins, output lanes of the old and new address scans, and work fields read at old ends. -/
def tableFields : Fields m np extra d d' w (Table σ s m np extra w) where
  edgeWidth i j := .inl (old.edgeWidth i j)
  portWidth i j := .inl (old.portWidth i j)
  oldPtr e j := .inl (old.ptr e j)
  newPtr e j := .inl (new.ptr e j)
  oldView e j := .inr (.inl (.inl e,j))
  newView e j := .inr (.inr (.inl (.inl e,j)))
  present i := .inl (present i)
  work e j := .inr (.inr (.inr (.inl (e,j))))
  extent e j := .inr (.inr (.inr (.inr (e,j))))

/-- Actual shared operand circuit on the raw public geometry words. -/
noncomputable def inputs : Frame σ (Row m np extra × Layer.Column d' w) :=
  (source (tableFields old new present)).subst (table old new work extent)

/-- Explicit additive charge of the two scans, two batched lookups, and sparse row selectors. -/
theorem inputs_size : (inputs old new work extent present).size ≤
    (Views.frame old).size+((Views.frame new).size+
      ((Layer.prefixFrame old work).size+(Layer.prefixFrame old extent).size))+
    Fintype.card (Row m np extra)*(1+d'+6*w)*(30*(d+w)+18) := by
  simpa [inputs,table,Frame.subst_size] using
    Nat.add_le_add_left (source_size (tableFields old new present)) (table old new work extent).size

/-- The returned equality rows contain all nine serialized words with their relocation
tags, their active bits, and the live endpoint's owner in the successor site directory. -/
theorem emit_subdivision :
    ∃ f : Frame σ (Row m np extra × (Unit ⊕ (Fin d' ⊕ Fin 9 × Fin w))),
      f.size ≤ (inputs old new work extent present).size+1+Fintype.card (Row m np extra)*(4500*(w+1)^2) ∧
      (∀ x r, f.eval x (r,.inl ()) = (inputs old new work extent present).eval x (r,.inl ())) ∧
      (∀ x r j, f.eval x (r,.inr (.inl j)) = (inputs old new work extent present).eval x (r,.inr (.inl j))) ∧
      ∀ (x : σ → Bool) (r : Row m np extra),
        let arg := values (tableFields old new present) ((table old new work extent).eval x) r
        1 < 2^w → arg .work+(arg .oldBase+arg .clip)<2^w → arg .extent+arg .newBase<2^w →
        List.ofFn (fun i => (Layer.kind i,value (fun j => f.eval x (r,.inr (.inr (i,j)))))) = marked (Layer.command arg) := by
  obtain ⟨f,hf,ha,ho,hw⟩ := Layer.emit d' w (inputs old new work extent present)
  refine ⟨f,hf,ha,ho,?_⟩
  intro x r arg h1 hl hr
  have he : (fun a => value (fun j => (inputs old new work extent present).eval x (r,.inr (.inr (a,j))))) = arg := by
    funext a
    simpa only [inputs,Frame.subst_eval] using source_value (tableFields old new present) r a
      ((table old new work extent).eval x)
  have fields := hw x r
  dsimp only at fields
  rw [he] at fields
  have v (a : Layer.Arg) : value (fun j => (inputs old new work extent present).eval x (r,.inr (.inr (a,j)))) = arg a := congrFun he a
  apply fields h1
  · simpa only [v] using hl
  · simpa only [v] using hr

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedCompilerFields
section


/-! # Shape and scalar bounds of an installed one-copy site table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing

/-- Both the fixed template shapes and the two numeric scales of the actual
one-copy tables are present in the final compiler input. -/
def Site.CompilerFields {D m : ℕ} {K : Type*} [Field K] (s : Site) (e : PaidIdentity K D m) (V U : ℕ) : Prop :=
  s.CompilerRows e ∧ s.SplitFields V U

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.W0058
section


-- SOURCE OAI.Computability.BorderVNP.PackedFinalCellFixedUse
section
/-! # Unique compact use payload of an actual merged physical cell

The owner list can be in any prescribed stable order. Each listed original
has its actual birth and retention proof, and therefore resolves to a checked
box in the pre-supplement directory. The resulting unique payload reads the
same original unary bits in the order consumed by the native reporter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Crossing CellSparse CellAddresses BottomReports

open scoped Classical

variable {D n m p : ℕ} {P J : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin n) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin p)
    (owner : Fin n → ℕ) (aligned : ∀ v, owner (siteID v) = cell v) (state : N.Site → Site)
    (c : ℕ) (reports : List (List ℕ)) (pre : List Bool) (sources : List J) (host : J → N.Site)
    (bundle : J → BottomReports.Bundle) (birth : J → Site)
    (belongs : ∀ j ∈ sources, cell (host j) = c)
    (original : ∀ j ∈ sources, (bundle j).Birth (birth j))
    (retained : ∀ j ∈ sources, Nonempty ((birth j).Retention (state (host j))))
    (start : ∀ j ∈ sources, (bundle j).header.boxBase =
      siteBase N cell (cell (host j)) siteID (fun v => (state v).size) ⟨host j,rfl⟩)
    (room : guessedSize N cell c + siteSize N cell c (fun v => (state v).size) ≤ pre.length)
    {os : List (Bool × Option ℕ)} (pass : (directory owner N cell siteID edgeID portID state c reports).guardedObservations
      (lookup pre) = some os)

include aligned belongs original retained start room pass in
/-- Each real source bundle inherits the passed original stages and private
zero padding from its own stable relocated box in the final directory. -/
theorem retained_use_cores : ∀ b ∈ sources.map bundle, b.CorePass pre := by
  intro b hb
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
  obtain ⟨ret⟩ := retained j hj
  have hc := belongs j hj
  exact (bundle j).corePass_of_retained N cell siteID edgeID portID owner state (host j) reports
    (birth j) (original j hj) ret ((OAI.Computability.BorderVNP.Packing.Inherited.Placement.mem_padded N cell (cell (host j)) siteID owner aligned (host j)).mpr rfl)
    (start j hj) pre (by simpa only [hc] using room) (by simpa only [hc] using pass)

include aligned belongs original retained start room pass in
/-- On the genuine checked prefix, the real supplemental rows select exactly
one use list for any fixed preceding count digits. -/
theorem retained_supplements_iff (counts uses : List Bool)
    (width : uses.length = ((sources.map bundle).map BottomReports.Bundle.useBits).sum) :
    (∀ row ∈ supplements (pre.length+counts.length) (sources.map bundle), row.Valid
      (directory owner N cell siteID edgeID portID state c reports).boxes (lookup (pre++counts++uses))) ↔
      uses=useTape pre (sources.map bundle) :=
  supplements_iff_useTape pre counts uses _ _ (retained_use_cores N cell siteID edgeID portID owner aligned
    state c reports pre sources host bundle birth belongs original retained start room pass) width

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSubdivisionGateNames
section
/-! # Public endpoint selectors of the subdivision writer

Each raw cable slot has a stripe of reserved hop IDs. Occupancy of the
last reserved hop distinguishes a full-length route from a direct cable.
At an original loop the old table reads the source hop. At a new equality
site the predecessor and successor use their destination and source views.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open Crossing Cover Shortening Shortening.PublicCapacity CellAddressCircuit PackedHistoryCircuit.RouteRows
open scoped Classical



variable {D np extra : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits} {s : Shape}
    (old : Rows s N) (routes : N.WireRoutes) (fit : ∀ e, routes.interior e ≤ extra)
local notation "G" => N.subdivide routes

private theorem hop_name (e : N.Edge) (k : Fin (routes.interior e+1)) :
    (old.subdivide routes extra fit).edge ⟨e,k⟩ = hop (old.edge e) (k.castLE (Nat.succ_le_succ (fit e))) := Fin.ext rfl

/-- Precisely the first through last actual hops are occupied, including hop zero
of a frozen cable. A hole in the old directory has an entirely empty stripe. -/
theorem hop_live_iff (u : Fin s.edges) (k : Fin (extra+1)) :
    hop u k ∈ Set.range (old.subdivide routes extra fit).edge ↔ ∃ e : N.Edge, old.edge e = u ∧ k.val ≤ routes.interior e := by
  constructor
  · rintro ⟨⟨e,j⟩,h⟩
    have eq := (edgeIndex _ _).injective ((hop_name old routes fit e j).symm.trans h)
    have hj : j.val = k.val := congrArg (fun t => t.2.val) eq
    exact ⟨e,congrArg Prod.fst eq,hj ▸ Nat.le_of_lt_succ j.isLt⟩
  · rintro ⟨e,rfl,hle⟩
    let j : Fin (routes.interior e+1) := ⟨k.val,Nat.lt_succ_of_le hle⟩
    exact ⟨⟨e,j⟩,(hop_name old routes fit e j).trans (congrArg (hop (old.edge e)) (Fin.ext rfl))⟩

/-- The gate for a relay checks its successor cable's occupancy. -/
theorem relay_live_iff (u : Fin s.edges) (j : Fin extra) :
    hop u j.succ ∈ Set.range (old.subdivide routes extra fit).edge ↔ ∃ e : N.Edge, old.edge e = u ∧ j.val < routes.interior e := by
  exact hop_live_iff old routes fit u j.succ

/-- On a real cable, the public final-hop bit measures whether the entire stripe is occupied. -/
theorem last_live_iff (e : N.Edge) :
    hop (old.edge e) (Fin.last extra) ∈ Set.range (old.subdivide routes extra fit).edge ↔ routes.interior e = extra := by
  rw [hop_live_iff]
  constructor
  · rintro ⟨a,he,hle⟩
    obtain rfl := old.edge.injective he
    exact Nat.le_antisymm (fit a) hle
  · intro h
    exact ⟨e,rfl,h.ge⟩

/-- The geodesic subdivision's number of inserted sites is either zero or the
entire public stripe width, including the case of a zero-width stripe. -/
theorem siteRoutes_length {K I : Type*} [Fintype I] {d : ℕ} {L : ℝ} {p : Pack D P bits K}
    (r : SiteRoutes p I d L) (h : ℝ) (e : p.layout.Edge) :
    (r.routes h).interior e = 0 ∨ (r.routes h).interior e = ⌈L/h⌉₊ := by
  by_cases ha : r.active e = true <;> simp [SiteRoutes.routes,ha]

/-- The retained cable row selects the very same end used by the intrinsic
canonical incidence view. This also covers an inactive cable with no interior sites. -/
theorem old_target_eq (v : N.Site) (e : Incident N v) (long : Bool)
    (shape : routes.interior e.val = 0 ∨ routes.interior e.val = extra)
    (present : long = true ↔ hop (old.edge e.val) (Fin.last extra) ∈ Set.range (old.subdivide routes extra fit).edge) :
    oldTarget (np := np) (.inl (old.edge e.val,decide (N.src e.val = v))) long =
      Layer.edgeEnd ((old.subdivide routes extra fit).edge (endpoint N routes v e).val)
        (decide ((G).src (endpoint N routes v e).val = .inl v)) := by
  have length : routes.interior e.val = if long then extra else 0 := by
    have both := present.trans (last_live_iff old routes fit e.val)
    cases long with
    | false => exact shape.resolve_right (fun h => Bool.false_ne_true (both.mpr h))
    | true => exact both.mp rfl
  by_cases hs : N.src e.val = v
  · have hnew : (G).src (endpoint N routes v e).val = .inl v := by simp [endpoint,hs,Network.subdivide]
    rw [decide_eq_true hnew,decide_eq_true hs]
    simp only [hs,oldTarget,ite_true,endpoint,dite_true]
    exact congrArg (fun r => Layer.edgeEnd (n := np) r true) (hop_name old routes fit e.val 0).symm
  · have hnew : (G).src (endpoint N routes v e).val ≠ .inl v := by
      rw [endpoint,dite_eq_right hs]
      intro h
      exact hs ((src_at_old N routes v _ _).mp h).2
    rw [decide_eq_false hnew,decide_eq_false hs]
    simp only [hs,oldTarget,ite_false,Bool.false_eq_true,endpoint,dite_false]
    rw [hop_name]
    apply congrArg (fun r => Layer.edgeEnd r false)
    apply congrArg (hop (old.edge e.val))
    apply Fin.ext
    cases long <;> exact length.symm

/-- Exterior arguments preserve their public names on the old and new sites. -/
theorem old_target_port (portID : P ↪ Fin np) (v : N.Site) (p : Attached N v) (long : Bool) :
    oldTarget (m := s.edges) (extra := extra) (.inr (portID p.val)) long =
      .inr (portID (attached N routes v p).val) := rfl

variable (j : (e : N.Edge) × Fin (routes.interior e))

/-- The relay's first word comes from the destination view of the predecessor hop. -/
theorem relay_left_eq :
    relayLeft (np := np) (old.edge j.1) (j.2.castLE (fit j.1)) =
      Layer.edgeEnd ((old.subdivide routes extra fit).edge (leftHop N routes j).val) (decide ((G).src (leftHop N routes j).val = .inr j)) := by
  have h : (G).src (leftHop N routes j).val ≠ .inr j := by
    intro he
    exact apart N routes j (Subtype.ext (from_relay N routes j _ _ he))
  rw [decide_eq_false h]
  exact congrArg (fun i => Layer.edgeEnd i false) (hop_name old routes fit j.1 j.2.castSucc).symm

/-- The relay's second word comes from the source view of the successor hop. -/
theorem relay_right_eq :
    relayRight (np := np) (old.edge j.1) (j.2.castLE (fit j.1)) =
      Layer.edgeEnd ((old.subdivide routes extra fit).edge (rightHop N routes j).val) (decide ((G).src (rightHop N routes j).val = .inr j)) := by
  have h : (G).src (rightHop N routes j).val = .inr j := by simp [rightHop,Network.subdivide]
  rw [decide_eq_true h]
  exact congrArg (fun i => Layer.edgeEnd i true) (hop_name old routes fit j.1 j.2.succ).symm

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSubdivisionGateActive
section
/-! # Exact live row names of the physical subdivision frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open Crossing Shortening Shortening.PublicCapacity ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D np extra : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
    {s : Shape} (old : Rows s N) (portID : P ↪ Fin np)

/-- Public slot of one old whole-word copy, using the unique source-side slot for an old loop. -/
noncomputable def nameOld (v : N.Site) : Placement.Row N v ↪ Old s.edges np where
  toFun
    | .inl z => .inl (old.edge z.val,decide (N.src z.val=v))
    | .inr p => .inr (portID p.val)
  inj' := by
    rintro (e | p) (f | q) h
    · exact congrArg Sum.inl (Subtype.ext (old.edge.injective (congrArg Prod.fst (Sum.inl.inj h))))
    · contradiction
    · contradiction
    · exact congrArg Sum.inr (Subtype.ext (portID.injective (Sum.inr.inj h)))

omit [Fintype P] in
/-- A present old endpoint candidate belongs to precisely its incident site. -/
theorem nameOld_site {v u : N.Site} (r : Placement.Row N v) (t : Placement.Row N u)
    (h : nameOld old portID v r = nameOld old portID u t) : v = u := by
  rcases r with e | p <;> rcases t with f | q
  · obtain ⟨he,side⟩ := Prod.mk.inj (Sum.inl.inj h)
    have eqn : e.val = f.val := old.edge.injective he
    by_cases hs : N.src e.val = v
    · have hu : N.src f.val = u := of_decide_eq_true (side.symm.trans (decide_eq_true hs))
      exact hs.symm.trans ((congrArg N.src eqn).trans hu)
    · have hu : N.src f.val ≠ u := of_decide_eq_false (side.symm.trans (decide_eq_false hs))
      exact (e.property.resolve_left hs).symm.trans ((congrArg N.dst eqn).trans (f.property.resolve_left hu))
  · contradiction
  · contradiction
  · exact p.property.symm.trans ((congrArg N.attach (portID.injective (Sum.inr.inj h))).trans q.property)

variable {C C' d d' k k' w : ℕ} {σ : Type*} [Fintype σ]
variable (oldF : CellAddressCircuit.Fields s.sites s.edges np C d k w σ)
variable (newF : CellAddressCircuit.Fields (s.sites+extra*s.edges) ((extra+1)*s.edges) np C' d' k' w σ)
variable (work extent : Fin s.sites → Fin w → σ) (present : Fin ((extra+1)*s.edges) → σ)
variable {x : σ → Bool} (oldData : Views.EndpointData N oldF old.site old.edge portID x)

local notation3 "input" => inputs oldF newF work extent present

private theorem active_old (r : Old s.edges np) :
    (input).eval x (.inl r,.inl ()) = true ↔
      r.elim (fun p => 0 < value (x ∘ oldF.edgeWidth p.1) ∧ (p.2=true ∨
        value (x ∘ oldF.ptr (Layer.edgeEnd p.1 true)) ≠ value (x ∘ oldF.ptr (Layer.edgeEnd p.1 false))))
        (fun p => 0 < value (x ∘ oldF.portWidth p)) := by
  rw [inputs,Frame.subst_eval,source_enable]
  cases r <;> simp [widthPins,tableFields,table,Function.comp_def]

include oldData in
/-- There are no spurious old commands. Every enabled candidate is the unique
stable name of a true nonempty old incidence, and every such incidence is enabled. -/
theorem old_enabled_iff (a : Old s.edges np) :
    (input).eval x (.inl a,.inl ()) = true ↔
      ∃ v, ∃ r : Placement.Row N v, 0 < Placement.width N v r ∧ nameOld old portID v r = a := by
  rw [active_old oldF newF work extent present]
  constructor
  · intro live
    rcases a with ⟨i,side⟩ | i
    · obtain ⟨hw,hs⟩ := live
      obtain ⟨e,rfl⟩ : i ∈ Set.range old.edge := by
        by_contra h
        exact (Nat.ne_of_gt hw) (oldData.edgeHole i h)
      have width : 0 < N.width e := (oldData.edge e) ▸ hw
      cases side with
      | true =>
        exact ⟨N.src e,.inl ⟨e,.inl rfl⟩,width,by change Sum.inl (old.edge e,decide (N.src e=N.src e)) = _; simp⟩
      | false =>
        have diff := hs.resolve_left (by simp)
        have ne : N.src e ≠ N.dst e := by
          intro same
          exact diff ((oldData.src e).trans ((congrArg (fun v => (oldF.sites (old.site v)).val) same).trans (oldData.dst e).symm))
        exact ⟨N.dst e,.inl ⟨e,.inr rfl⟩,width,by change Sum.inl (old.edge e,decide (N.src e=N.dst e)) = _; rw [decide_eq_false ne]⟩
    · obtain ⟨p,rfl⟩ : i ∈ Set.range portID := by
        by_contra h
        exact (Nat.ne_of_gt live) (oldData.portHole i h)
      refine ⟨N.attach p,.inr ⟨p,rfl⟩,?_,rfl⟩
      change 0 < value (x ∘ oldF.portWidth (portID p)) at live
      exact live.trans_eq (oldData.port p)
  · rintro ⟨v,(e|p),hw,rfl⟩
    · change 0 < value (x ∘ oldF.edgeWidth (old.edge e.val)) ∧ _
      refine ⟨(oldData.edge e.val).symm ▸ hw,?_⟩
      by_cases h : N.src e.val=v
      · exact Or.inl (decide_eq_true h)
      · refine Or.inr (fun eqn => h ?_)
        change value (x ∘ oldF.ptr (Layer.edgeEnd (old.edge e.val) true)) =
          value (x ∘ oldF.ptr (Layer.edgeEnd (old.edge e.val) false)) at eqn
        have same := (oldData.src e.val).symm.trans (eqn.trans (oldData.dst e.val))
        exact (old.site.injective (oldF.sites.injective (Fin.ext same))).trans (e.property.resolve_left h)
    · change 0 < value (x ∘ oldF.portWidth (portID p.val))
      exact hw.trans_eq (oldData.port p.val).symm

variable (route : N.WireRoutes) (fit : ∀ e, route.interior e ≤ extra)
variable (live : ∀ i, x (present i) = true ↔ i ∈ Set.range (old.subdivide route extra fit).edge)
omit [Fintype P] in
include live in
/-- Every occupied new equality site produces its single relay command, with no
row at an unused position of a short or entirely absent stripe. -/
theorem relay_enabled_iff (i : Fin s.edges) (j : Fin extra) :
    (input).eval x (.inr (i,j),.inl ()) = true ↔
      ∃ e, old.edge e = i ∧ j.val < route.interior e := by
  rw [inputs,Frame.subst_eval,source_enable]
  simp only [tableFields,table,Frame.withInput_eval_inl,Sum.elim_inr]
  exact (live (hop i j.succ)).trans (relay_live_iff old route fit i j)

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFinalTieActive
section
/-! # Active rows and real owners of the final incidence-binding table

Every present cable or port contributes a record even when its word width is zero.
Only the duplicated destination of a self-loop is suppressed. The physical owner
of each surviving record is its final site's pointer, before cell grouping.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing Shortening.PublicCapacity Subdivision CellAddressCircuit ParseBatchSort
open scoped Classical

variable {ns m np C d k w : ℕ} {σ : Type*} (F : CellAddressCircuit.Fields ns m np C d k w σ)
variable (occupied : Fin m → σ) (portUsed : Fin np → Bool)

/-- The final row enable test on the physical directory, independently of its width. -/
noncomputable def enabled (x : σ → Bool) : Subdivision.Gates.Old m np → Bool
  | .inl (e,side) => x (occupied e) && (side || decide
      (value (x ∘ F.ptr (Layer.edgeEnd e true)) ≠ value (x ∘ F.ptr (Layer.edgeEnd e false))))
  | .inr u => portUsed u

/-- The actual sparse site code that owns the final absolute binding record. -/
def owner (x : σ → Bool) (r : Subdivision.Gates.Old m np) : ℕ := value (x ∘ F.ptr (Subdivision.Gates.oldEnd r))

/-- Present, nonduplicated physical row with a particular final-site pointer. -/
noncomputable def atKey (x : σ → Bool) (key : ℕ) (r : Subdivision.Gates.Old m np) : Bool :=
  enabled F occupied portUsed x r && decide (owner F x r = key)

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
variable (rows : Rows ⟨ns,m⟩ N) (portID : P ↪ Fin np)
variable {x : σ → Bool} (data : Views.EndpointData N F rows.site rows.edge portID x)
variable (used : ∀ i, x (occupied i) = true ↔ i ∈ Set.range rows.edge)
variable (ports : ∀ i, portUsed i = true ↔ i ∈ Set.range portID)

include data in
/-- Every genuine physical row's owner bits are the actual final-site pointer. -/
theorem incidence_owner (v : N.Site) (r : Placement.Row N v) :
    owner F x (Subdivision.Gates.nameOld rows portID v r) = (F.sites (rows.site v)).val := by
  rcases r with e | p
  · change value (x ∘ F.ptr (Layer.edgeEnd (rows.edge e.val) (decide (N.src e.val=v)))) = _
    by_cases h : N.src e.val = v
    · rw [decide_eq_true h]
      exact (data.src e.val).trans (congrArg (fun u => (F.sites (rows.site u)).val) h)
    · rw [decide_eq_false h]
      exact (data.dst e.val).trans (congrArg (fun u => (F.sites (rows.site u)).val) (e.property.resolve_left h))
  · exact (data.attach p.val).trans (congrArg (fun u => (F.sites (rows.site u)).val) p.property)

include data used ports in
/-- True presence is exactly membership in the stable names of all real site incidences. -/
theorem enabled_iff (t : Subdivision.Gates.Old m np) :
    enabled F occupied portUsed x t = true ↔ ∃ v, ∃ r : Placement.Row N v, Subdivision.Gates.nameOld rows portID v r = t := by
  rcases t with ⟨i,side⟩ | i
  · simp only [enabled,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,used]
    constructor
    · rintro ⟨⟨e,rfl⟩,hs⟩
      cases side
      · have diff := hs.resolve_left (by decide)
        have ne : N.src e ≠ N.dst e := fun eqn =>
          diff ((data.src e).trans ((congrArg (fun v => (F.sites (rows.site v)).val) eqn).trans (data.dst e).symm))
        refine ⟨N.dst e,.inl ⟨e,.inr rfl⟩,?_⟩
        change Sum.inl (rows.edge e,decide (N.src e=N.dst e)) = _
        rw [decide_eq_false ne]
      · refine ⟨N.src e,.inl ⟨e,.inl rfl⟩,?_⟩
        change Sum.inl (rows.edge e,decide (N.src e=N.src e)) = _
        simp
    · rintro ⟨v,e | p,h⟩
      · change Sum.inl (rows.edge e.val,decide (N.src e.val=v)) = Sum.inl (i,side) at h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inl.inj h)
        refine ⟨⟨e.val,rfl⟩,?_⟩
        by_cases src : N.src e.val=v
        · exact .inl (decide_eq_true src)
        · refine .inr (fun eqn => src ?_)
          have same := (data.src e.val).symm.trans (eqn.trans (data.dst e.val))
          exact (rows.site.injective (F.sites.injective (Fin.ext same))).trans (e.property.resolve_left src)
      · cases h
  · change portUsed i = true ↔ _
    rw [ports]
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨N.attach u,.inr ⟨u,rfl⟩,rfl⟩
    · rintro ⟨v,e | p,h⟩
      · cases h
      · exact ⟨p.val,Sum.inr.inj h⟩

include data used ports in
/-- The stable physical owner test selects exactly the names incident to that site. -/
theorem atKey_iff (v : N.Site) (t : Subdivision.Gates.Old m np) :
    atKey F occupied portUsed x (F.sites (rows.site v)).val t = true ↔
      ∃ a, Subdivision.Gates.nameOld rows portID v a = t := by
  rw [atKey,Bool.and_eq_true,decide_eq_true_eq,enabled_iff F occupied portUsed rows portID data used ports]
  constructor
  · rintro ⟨⟨u,r,rfl⟩,key⟩
    obtain rfl := rows.site.injective (F.sites.injective (Fin.ext ((incidence_owner F rows portID data u r).symm.trans key)))
    exact ⟨r,rfl⟩
  · rintro ⟨r,rfl⟩
    exact ⟨⟨v,r,rfl⟩,incidence_owner F rows portID data v r⟩

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSubdivisionGatePhysical
section
/-! # Actual ownership and nine physical scalar fields of each live subdivision command -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open Crossing Shortening Shortening.PublicCapacity ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical


variable {D np extra C C' d d' k k' w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} {s : Shape} {σ : Type*} [Fintype σ]
variable (old : Rows s N) (route : N.WireRoutes) (fit : ∀ e, route.interior e ≤ extra)
variable (portID : P ↪ Fin np)
variable (oldF : CellAddressCircuit.Fields s.sites s.edges np C d k w σ)
variable (newF : CellAddressCircuit.Fields (s.sites+extra*s.edges) ((extra+1)*s.edges) np C' d' k' w σ)
variable (work extent : Fin s.sites → Fin w → σ) (present : Fin ((extra+1)*s.edges) → σ)
local notation3 "G" => N.subdivide route
local notation3 "rows" => old.subdivide route extra fit
variable {x : σ → Bool}
local notation3 "st" => (table oldF newF work extent).eval x
local notation3 "F" => tableFields oldF newF present
variable (prior : N.Site → Site)
variable (oldData : Views.EndpointData N oldF old.site old.edge portID x)
variable (newData : Views.EndpointData (N.subdivide route) newF (old.subdivide route extra fit).site
  (old.subdivide route extra fit).edge portID x)
variable (oldFit : ∀ v, incoming N v < 2^w) (newFit : ∀ v, incoming (N.subdivide route) v < 2^w)
variable (live : ∀ i, x (present i) = true ↔ i ∈ Set.range (old.subdivide route extra fit).edge)
variable (shape : ∀ e, route.interior e = 0 ∨ route.interior e = extra)
variable (hw : ∀ v, value (x ∘ work (old.site v)) = (prior v).work)
variable (he : ∀ v, value (x ∘ extent (old.site v)) = (prior v).size)

omit [Fintype σ] in
theorem ptr {S M n V a t u : ℕ} {T : Type*} {pbits : T → ℕ} (A : Network D T pbits)
    (f : CellAddressCircuit.Fields S M n V a t u σ) (sites : A.Site ↪ Fin S) (edges : A.Edge ↪ Fin M)
    (ports : T ↪ Fin n) (data : Views.EndpointData A f sites edges ports x) (v : A.Site) (z : Incident A v) :
    value (x ∘ f.ptr (Layer.edgeEnd (edges z.val) (decide (A.src z.val=v)))) = (f.sites (sites v)).val := by
  by_cases hs : A.src z.val=v
  · simpa [Layer.edgeEnd,hs] using data.src z.val
  · simpa [Layer.edgeEnd,hs,z.property.resolve_left hs] using data.dst z.val

omit [Fintype P] in
include live shape in
private theorem target (v : N.Site) (e : Incident N v) :
    oldTarget (nameOld old portID v (.inl e)) (long F st (nameOld old portID v (.inl e))) =
      Layer.edgeEnd ((rows).edge (endpoint N route v e).val) (decide ((G).src (endpoint N route v e).val = .inl v)) := by
  apply old_target_eq old route fit v e _ (shape e.val)
  change st (.inl (present (hop (old.edge e.val) (Fin.last extra)))) = true ↔ _
  simpa only [table,Frame.withInput_eval_inl] using live (hop (old.edge e.val) (Fin.last extra))

omit [Fintype P] [Fintype σ] in
include oldData in
theorem old_ptr (v : N.Site) (r : Placement.Row N v) :
    value (x ∘ oldF.ptr (oldEnd (nameOld old portID v r))) = (oldF.sites (old.site v)).val := by
  cases r with
  | inl e => exact ptr N oldF old.site old.edge portID oldData v e
  | inr p => exact (oldData.attach p.val).trans (congrArg (fun u => (oldF.sites (old.site u)).val) p.property)

private theorem oldViewRead (a : CellAddressCircuit.End s.edges np) :
    value (st ∘ (F).oldView a) = value (fun j => (Views.frame oldF).eval x (.inl a,j)) := by
  simp only [tableFields,table,Function.comp_def,Frame.withInput_eval_inr,parallelFrame_eval_inl]

private theorem newViewRead (a : CellAddressCircuit.End ((extra+1)*s.edges) np) :
    value (st ∘ (F).newView a) = value (fun j => (Views.frame newF).eval x (.inl a,j)) := by
  simp only [tableFields,table,Function.comp_def,Frame.withInput_eval_inr,parallelFrame_eval_inr,parallelFrame_eval_inl]

private theorem newPtrRead (a : CellAddressCircuit.End ((extra+1)*s.edges) np) :
    value (st ∘ (F).newPtr a) = value (x ∘ newF.ptr a) := by
  simp only [tableFields,table,Function.comp_def,Frame.withInput_eval_inl]

set_option maxHeartbeats 800000 in
omit [Fintype P] in
include oldData in
private theorem widthRead (v : N.Site) (r : Placement.Row N v) :
    value (st ∘ widthPins F (nameOld old portID v r)) = Placement.width N v r := by
  cases r with
  | inl e =>
    change value (st ∘ (F).edgeWidth (old.edge e.val)) = N.width e.val
    simpa only [tableFields,table,Frame.withInput_eval_inl,Function.comp_def] using oldData.edge e.val
  | inr p =>
    change value (st ∘ (F).portWidth (portID p.val)) = bits p.val
    simpa only [tableFields,table,Frame.withInput_eval_inl,Function.comp_def] using oldData.port p.val

set_option maxHeartbeats 1800000 in
include oldData newData oldFit newFit live shape hw he in
/-- The circuit's retained command is exactly the original site's sparse copy,
with the true work prefixes and chosen endpoint starts in its immutable local bank. -/
theorem old_command (v : N.Site) (r : Placement.Row N v) :
    Layer.command (values F st (.inl (nameOld old portID v r))) =
      (slice N route v old.edge (rows).edge portID r).record (prior v) := by
  let u := oldEnd (nameOld old portID v r)
  have addr := old_ptr old portID oldF oldData v r
  have workAt := (Layer.prefix_value oldF work x (old.site v) u addr).trans (hw v)
  have extentAt := (Layer.prefix_value oldF extent x (old.site v) u addr).trans (he v)
  have sizes : values F st (.inl (nameOld old portID v r)) .work = (prior v).work ∧
      values F st (.inl (nameOld old portID v r)) .extent = (prior v).size := by
    simpa only [values,tableFields,table,Function.comp_def,Frame.withInput_eval_inr,parallelFrame_eval_inr,
      parallelFrame_eval_inl,u] using And.intro workAt extentAt
  have oldAt : value (st ∘ (F).oldView (oldEnd (nameOld old portID v r))) =
      (slice N route v old.edge (rows).edge portID r).oldStart := by
    rw [oldViewRead]
    cases r with
    | inl e => exact Views.incident_value N oldF old.site old.edge portID oldData oldFit v e
    | inr p => exact Views.attached_value N oldF old.site old.edge portID oldData oldFit v p
  have newAt : value (st ∘ (F).newView (oldTarget (nameOld old portID v r) (long F st (nameOld old portID v r)))) =
      (slice N route v old.edge (rows).edge portID r).newStart := by
    rw [newViewRead]
    cases r with
    | inl e =>
      rw [target old route fit portID oldF newF work extent present live shape v e]
      exact Views.incident_value G newF (rows).site (rows).edge portID newData newFit (.inl v) (endpoint N route v e)
    | inr p => exact Views.attached_value G newF (rows).site (rows).edge portID newData newFit (.inl v) (attached N route v p)
  rw [Layer.command,sizes.1,sizes.2]
  simp only [values,add_zero,widthRead old portID oldF newF work extent present oldData,
    oldAt,newAt,Slice.record]
  rfl

set_option maxHeartbeats 800000 in
omit [Fintype P] in
include newData live shape in
/-- The owner of a retained command is the new directory code of its true retained site. -/
theorem old_owner (v : N.Site) (r : Placement.Row N v) :
    owner F st (.inl (nameOld old portID v r)) = (newF.sites ((rows).site (.inl v))).val := by
  change value (st ∘ (F).newPtr (oldTarget (nameOld old portID v r) (long F st (nameOld old portID v r)))) = _
  rw [newPtrRead]
  cases r with
  | inl z =>
    rw [target old route fit portID oldF newF work extent present live shape v z]
    exact ptr G newF (rows).site (rows).edge portID newData (.inl v) (endpoint N route v z)
  | inr p =>
    exact (newData.attach p.val).trans (congrArg (fun a => (newF.sites ((rows).site (.inl a))).val) p.property)

variable (j : (e : N.Edge) × Fin (route.interior e))
local notation3 "slot" => (Sum.inr (old.edge j.1,j.2.castLE (fit j.1)) : Row s.edges np extra)
omit [Fintype P] in
include newData in
/-- A relay is owned by the destination of its physical predecessor hop. -/
theorem relay_owner : owner F st slot = (newF.sites ((rows).site (.inr j))).val := by
  have ht := relay_left_eq (np := np) old route fit j
  simp only [owner,Sum.elim_inr,ht,tableFields,table,Function.comp_def,Frame.withInput_eval_inl]
  exact ptr G newF (rows).site (rows).edge portID newData (.inr j) (leftHop N route j)

include oldData newData newFit in
/-- Both strided port fields of the emitted relay row are the adjacent hop views.
Its one-copy program has no private prefix and no opaque factor. -/
theorem relay_command : Layer.command (values F st slot) = relayRecord N route (rows).edge portID j := by
  have hl := Views.incident_value G newF (rows).site (rows).edge portID newData newFit (.inr j) (leftHop N route j)
  have hr := Views.incident_value G newF (rows).site (rows).edge portID newData newFit (.inr j) (rightHop N route j)
  have wl : value (st ∘ (F).edgeWidth (old.edge j.1)) = N.width j.1 := by
    simpa only [tableFields,table,Function.comp_def,Frame.withInput_eval_inl] using oldData.edge j.1
  have left : value (st ∘ (F).newView (relayLeft (old.edge j.1) (j.2.castLE (fit j.1)))) =
      wireStart G (rows).edge portID (.inr j) (leftHop N route j) := by
    rw [newViewRead,relay_left_eq (np := np) old route fit j]; exact hl
  have right : value (st ∘ (F).newView (relayRight (old.edge j.1) (j.2.castLE (fit j.1)))) =
      wireStart G (rows).edge portID (.inr j) (rightHop N route j) := by
    rw [newViewRead,relay_right_eq (np := np) old route fit j]; exact hr
  simp only [Layer.command,values,add_zero,zero_add,wl,left,right]
  rfl

private def starts : CellSparse.Record → ℕ × ℕ
  | .equal _ _ l r => (l.base,r.base)
  | _ => (0,0)

include oldData newData oldFit newFit live shape hw he in
/-- Every encoded address at an original site fits its declared word as soon as
the whole installed slab does. No additional per-record range premise is needed. -/
theorem old_room (v : N.Site) (r : Placement.Row N v) (size : (prior v).incoming = incoming N v)
    (fits : (prior v).size + incoming G (.inl v) < 2^w) :
    let arg := values F st (.inl (nameOld old portID v r))
    arg .work+(arg .oldBase+arg .clip) < 2^w ∧ arg .extent+arg .newBase < 2^w := by
  intro arg
  have cmd := old_command old route fit portID oldF newF work extent present prior
    oldData newData oldFit newFit live shape hw he v r
  let sl := slice N route v old.edge (rows).edge portID r
  have bases : (arg .work+(arg .oldBase+arg .clip),arg .extent+arg .newBase) =
      ((prior v).work+sl.oldStart,(prior v).size+sl.newStart) := congrArg starts cmd
  have lim := limits N route v old.edge (rows).edge portID r
  have l : sl.oldStart ≤ (prior v).incoming := size.symm ▸ ((Nat.le_add_right ..).trans lim.1)
  have rr : sl.newStart ≤ incoming G (.inl v) := (Nat.le_add_right ..).trans lim.2
  exact ⟨(congrArg Prod.fst bases).trans_lt (((Nat.add_le_add_left l _).trans (Nat.le_add_right (prior v).size _)).trans_lt fits),
    (congrArg Prod.snd bases).trans_lt ((Nat.add_le_add_left rr _).trans_lt fits)⟩

include oldData newData newFit in
/-- At a relay both published addresses lie inside its actual incidence array. -/
theorem relay_room :
    let arg := values F st slot
    arg .work+(arg .oldBase+arg .clip) < 2^w ∧ arg .extent+arg .newBase < 2^w := by
  intro arg
  have cmd := relay_command old route fit portID oldF newF work extent present oldData newData newFit j
  have l := wireEnd_le G (rows).edge portID (.inr j) (leftHop N route j)
  have r := wireEnd_le G (rows).edge portID (.inr j) (rightHop N route j)
  have bases : (arg .work+(arg .oldBase+arg .clip),arg .extent+arg .newBase) =
      (wireStart G (rows).edge portID (.inr j) (leftHop N route j),
       wireStart G (rows).edge portID (.inr j) (rightHop N route j)) := congrArg starts cmd
  exact ⟨(congrArg Prod.fst bases).trans_lt (((Nat.le_add_right ..).trans l).trans_lt (newFit _)),
    (congrArg Prod.snd bases).trans_lt (((Nat.le_add_right ..).trans r).trans_lt (newFit _))⟩

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSubdivisionGateOrder
section
/-! # Physical row order of original endpoint copies and inserted equality relays -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open Crossing Shortening Shortening.PublicCapacity Placement
open scoped Classical

/-- First all cable-side candidates in old ID order, then ports, then the interior relay rectangle. -/
def ordinal {m np extra : ℕ} : Row m np extra ≃ Fin ((m*2+np)+m*extra) :=
  let side := ((Equiv.prodCongr (Equiv.refl (Fin m)) finTwoEquiv.symm).trans finProdFinEquiv)
  (((side.sumCongr (Equiv.refl (Fin np))).trans finSumFinEquiv).sumCongr finProdFinEquiv).trans finSumFinEquiv

/-- Source list in static physical rectangle order. -/
def selected {m np extra : ℕ} (keep : Row m np extra → Bool) : List (Row m np extra) :=
  ((List.finRange ((m*2+np)+m*extra)).filter fun i => keep (ordinal.symm i)).map ordinal.symm

variable {D np extra : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
    {s : Shape} (old : Rows s N) (portID : P ↪ Fin np)

/-- The publicly ordered nonempty old incidences, prior to encoding their strided copies. -/
noncomputable def oldRows (v : N.Site) : List (Placement.Row N v) :=
  (ordered N old.edge portID v).filter fun r => decide (0 < width N v r)

omit [Fintype P] in
theorem increasing (v : N.Site) (a b : Placement.Row N v)
    (h : rowID N old.edge portID v a < rowID N old.edge portID v b) :
    ordinal (extra:=extra) (.inl (nameOld old portID v a)) < ordinal (.inl (nameOld old portID v b)) := by
  rcases a with e|p <;> rcases b with f|q
  · change (old.edge e.val).val < (old.edge f.val).val at h
    change (finTwoEquiv.symm (decide (N.src e.val=v))).val+2*(old.edge e.val).val <
      (finTwoEquiv.symm (decide (N.src f.val=v))).val+2*(old.edge f.val).val
    have := (finTwoEquiv.symm (decide (N.src e.val=v))).isLt
    omega
  · change (finTwoEquiv.symm (decide (N.src e.val=v))).val+2*(old.edge e.val).val < s.edges*2+(portID q.val).val
    have := (old.edge e.val).isLt
    have := (finTwoEquiv.symm (decide (N.src e.val=v))).isLt
    omega
  · change s.edges+(portID p.val).val < (old.edge f.val).val at h
    have := (old.edge f.val).isLt
    omega
  · change s.edges+(portID p.val).val < s.edges+(portID q.val).val at h
    change s.edges*2+(portID p.val).val < s.edges*2+(portID q.val).val
    omega

theorem order_facts (v : N.Site) :
    (ordered N old.edge portID v).Nodup ∧
      (ordered N old.edge portID v).Pairwise (fun a b => rowID N old.edge portID v a < rowID N old.edge portID v b) ∧
      ∀ a : Placement.Row N v, a ∈ ordered N old.edge portID v := by
  let _ := LinearOrder.lift' (rowID N old.edge portID v) (rowID N old.edge portID v).injective
  exact ⟨Finset.sort_nodup ..,(Finset.sortedLT_sort (Finset.univ : Finset (Placement.Row N v))).pairwise,fun a => (Finset.mem_sort _).mpr (Finset.mem_univ a)⟩

/-- The finite source filter on a retained site gives the old endpoints in precisely
the stable sparse ID order used by its intrinsic copy program. -/
theorem selected_old (v : N.Site) (keep : Row s.edges np extra → Bool)
    (correct : ∀ t, keep t = true ↔ ∃ r : Placement.Row N v, 0 < width N v r ∧ .inl (nameOld old portID v r) = t) :
    selected keep = (oldRows old portID v).map (fun r => .inl (nameOld old portID v r)) := by
  let xs := (List.finRange ((s.edges*2+np)+s.edges*extra)).filter fun i => keep (ordinal.symm i)
  let ns := fun r : Placement.Row N v => (Sum.inl (nameOld old portID v r) : Row s.edges np extra)
  let f := ordinal ∘ ns
  obtain ⟨dup,order,all⟩ := order_facts old portID v
  have inject : Function.Injective f := fun _ _ h =>
    (nameOld old portID v).injective (Sum.inl.inj (ordinal.injective h))
  have mem (i) : i ∈ xs ↔ i ∈ (oldRows old portID v).map f := by
    simp only [xs,List.mem_filter,List.mem_finRange,true_and,correct,List.mem_map,oldRows,decide_eq_true_eq,all,true_and]
    constructor
    · rintro ⟨r,live,hr⟩
      exact ⟨r,live,(congrArg ordinal hr).trans (ordinal.apply_symm_apply i)⟩
    · rintro ⟨r,live,hr⟩
      exact ⟨r,live,((ordinal.symm_apply_apply (ns r)).symm.trans (congrArg ordinal.symm hr))⟩
  have perm := (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) ((dup.filter _).map inject)).mpr mem
  have first : (List.finRange ((s.edges*2+np)+s.edges*extra)).Pairwise (· ≤ ·) :=
    List.ofFn_id _ ▸ (monotone_id : Monotone (id : Fin ((s.edges*2+np)+s.edges*extra) → _)).sortedLE_ofFn.pairwise
  have last : ((oldRows old portID v).map f).Pairwise (· ≤ ·) :=
    List.Pairwise.map f (fun a b h => (increasing old portID v a b h).le) (order.filter _)
  have he : xs = (oldRows old portID v).map f := perm.eq_of_pairwise' (first.filter _) last
  change xs.map ordinal.symm = _
  rw [he,List.map_map]
  simp only [f,ns,Function.comp_def,Equiv.symm_apply_apply]

/-- A relay's unique marked candidate occupies one row independently of its two hop widths. -/
theorem selected_relay {m : ℕ} (keep : Row m np extra → Bool) (r : Row m np extra)
    (correct : ∀ t, keep t = true ↔ t = r) : selected keep = [r] := by
  let xs := (List.finRange ((m*2+np)+m*extra)).filter fun i => keep (ordinal.symm i)
  have mem (i) : i ∈ xs ↔ i ∈ [ordinal r] := by
    simp only [xs,List.mem_filter,List.mem_finRange,true_and,correct,List.mem_singleton]
    exact ordinal.symm_apply_eq
  have eqn := List.perm_singleton.mp
    ((List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (List.nodup_singleton _)).mpr mem)
  change xs.map ordinal.symm = _
  change xs = [ordinal r] at eqn
  rw [eqn]
  simp

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSubdivisionGateOwners
section
/-! # Stable physical source names at every original and inserted subdivision site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open Crossing Shortening Shortening.PublicCapacity ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D np extra C C' d d' k k' w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} {s : Shape} {σ : Type*} [Fintype σ]
variable (old : Rows s N) (route : N.WireRoutes) (fit : ∀ e, route.interior e ≤ extra)
variable (portID : P ↪ Fin np)
variable (oldF : CellAddressCircuit.Fields s.sites s.edges np C d k w σ)
variable (newF : CellAddressCircuit.Fields (s.sites+extra*s.edges) ((extra+1)*s.edges) np C' d' k' w σ)
variable (work extent : Fin s.sites → Fin w → σ) (present : Fin ((extra+1)*s.edges) → σ)
local notation3 "G" => N.subdivide route
local notation3 "rows" => old.subdivide route extra fit
variable {x : σ → Bool} (oldData : Views.EndpointData N oldF old.site old.edge portID x)
variable (newData : Views.EndpointData (N.subdivide route) newF (old.subdivide route extra fit).site (old.subdivide route extra fit).edge portID x)
variable (live : ∀ i, x (present i) = true ↔ i ∈ Set.range (old.subdivide route extra fit).edge)
variable (shape : ∀ e, route.interior e = 0 ∨ route.interior e = extra)
local notation3 "ins" => inputs oldF newF work extent present

/-- Fixed rectangle name of an actual interior hop equality. -/
def nameRelay (j : (e : N.Edge) × Fin (route.interior e)) : Row s.edges np extra :=
  .inr (old.edge j.1,j.2.castLE (fit j.1))

/-- The true rows installed at a given site after one physical subdivision. -/
def Candidate : (G).Site → Row s.edges np extra → Prop
  | .inl v,t => ∃ r : Placement.Row N v, 0 < Placement.width N v r ∧ .inl (nameOld old portID v r) = t
  | .inr j,t => t = nameRelay (np:=np) old route fit j

/-- Physical owner test applied to the same public enable and destination-pointer pins as the emitter. -/
noncomputable def selectedAt (siteKey : ℕ) (r : Row s.edges np extra) : Bool :=
  (ins).eval x (r,.inl ()) && decide (value (fun j => (ins).eval x (r,.inr (.inl j))) = siteKey)

include oldData live in
/-- Every enabled source names an actual command at an actual site of the chosen
subdivision, and every such command is enabled. -/
theorem active_iff (t : Row s.edges np extra) :
    (ins).eval x (t,.inl ()) = true ↔ ∃ v, Candidate old route fit portID v t := by
  rcases t with a | ⟨i,j⟩
  · rw [old_enabled_iff old portID oldF newF work extent present oldData]
    constructor
    · rintro ⟨v,r,hw,h⟩
      exact ⟨.inl v,r,hw,congrArg Sum.inl h⟩
    · rintro ⟨v | j,h⟩
      · obtain ⟨r,hw,he⟩ := h
        exact ⟨v,r,hw,Sum.inl.inj he⟩
      · cases h
  · rw [relay_enabled_iff old oldF newF work extent present route fit live]
    constructor
    · rintro ⟨e,rfl,hi⟩
      exact ⟨.inr ⟨e,⟨j.val,hi⟩⟩,rfl⟩
    · rintro ⟨v | u,h⟩
      · obtain ⟨_,_,he⟩ := h
        cases he
      · obtain ⟨e,ui⟩ := u
        change Sum.inr (i,j) = Sum.inr (old.edge e,ui.castLE (fit e)) at h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj h)
        exact ⟨e,rfl,ui.isLt⟩

omit [Fintype P] in
include newData live shape in
/-- Every eligible command carries its unique actual successor site's sparse code. -/
theorem candidate_owner (v : (G).Site) (t : Row s.edges np extra) (h : Candidate old route fit portID v t) :
    value (fun j => (ins).eval x (t,.inr (.inl j))) = (newF.sites ((rows).site v)).val := by
  simp only [inputs,Frame.subst_eval,source_owner]
  cases v with
  | inl a =>
    obtain ⟨r,_,rfl⟩ := h
    exact old_owner old route fit portID oldF newF work extent present newData live shape a r
  | inr j =>
    change t = nameRelay (np:=np) old route fit j at h
    rw [h]
    exact relay_owner old route fit portID oldF newF work extent present newData j

include oldData newData live shape in
/-- The enable bit and actual owner word select exactly the named commands at a site. -/
theorem selectedAt_iff (v : (G).Site) (t : Row s.edges np extra) :
    selectedAt oldF newF work extent present (x:=x) (newF.sites ((rows).site v)).val t = true ↔
      Candidate old route fit portID v t := by
  simp only [selectedAt,Bool.and_eq_true,decide_eq_true_eq]
  have gate := active_iff old route fit portID oldF newF work extent present oldData live t
  have own := candidate_owner old route fit portID oldF newF work extent present newData live shape
  constructor
  · rintro ⟨alive,key⟩
    obtain ⟨v',hc⟩ := gate.mp alive
    obtain rfl := (rows).site.injective (newF.sites.injective (Fin.ext ((own v' t hc).symm.trans key)))
    exact hc
  · intro hc
    exact ⟨gate.mpr ⟨v,hc⟩,own v t hc⟩

include oldData newData live shape in
/-- Stable filtering for each retained original site gives exactly its positive-width
endpoint and port copy rows, in its own canonical original table order. -/
theorem selectedAt_oldRows (v : N.Site) :
    selected (selectedAt oldF newF work extent present (x:=x) (newF.sites ((rows).site (.inl v))).val) =
      (oldRows old portID v).map (fun r => .inl (nameOld old portID v r)) :=
  selected_old old portID v _ (selectedAt_iff old route fit portID oldF newF work extent present
    oldData newData live shape (.inl v))

include oldData newData live shape in
/-- A relay receives exactly its own one physical command, even when the original
edge has zero width. -/
theorem selectedAt_relayRows (j : (e : N.Edge) × Fin (route.interior e)) :
    selected (selectedAt oldF newF work extent present (x:=x) (newF.sites ((rows).site (.inr j))).val) =
      [nameRelay old route fit j] :=
  selected_relay _ _ (selectedAt_iff old route fit portID oldF newF work extent present
    oldData newData live shape (.inr j))

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSubdivisionGateFrozen
section
/-! # Actual nine-field stable sections of the fixed subdivision row emitter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open Crossing Shortening Shortening.PublicCapacity ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical


variable {D np extra C C' d d' k k' w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} {s : Shape} {σ : Type*} [Fintype σ]
variable (old : Rows s N) (route : N.WireRoutes) (fit : ∀ e, route.interior e ≤ extra)
variable (portID : P ↪ Fin np)
variable (oldF : CellAddressCircuit.Fields s.sites s.edges np C d k w σ)
variable (newF : CellAddressCircuit.Fields (s.sites+extra*s.edges) ((extra+1)*s.edges) np C' d' k' w σ)
variable (work extent : Fin s.sites → Fin w → σ) (present : Fin ((extra+1)*s.edges) → σ)
local notation3 "G" => N.subdivide route
local notation3 "rows" => old.subdivide route extra fit
variable {x : σ → Bool}
local notation3 "st" => (table oldF newF work extent).eval x
local notation3 "F" => tableFields oldF newF present
variable (prior : N.Site → Site)
variable (oldData : Views.EndpointData N oldF old.site old.edge portID x)
variable (newData : Views.EndpointData (N.subdivide route) newF (old.subdivide route extra fit).site
  (old.subdivide route extra fit).edge portID x)
variable (oldFit : ∀ v, incoming N v < 2^w) (newFit : ∀ v, incoming (N.subdivide route) v < 2^w)
variable (live : ∀ i, x (present i) = true ↔ i ∈ Set.range (old.subdivide route extra fit).edge)
variable (shape : ∀ e, route.interior e = 0 ∨ route.interior e = extra)
variable (hw : ∀ v, value (x ∘ work (old.site v)) = (prior v).work)
variable (he : ∀ v, value (x ∘ extent (old.site v)) = (prior v).size)

/-- The fixed emitted Boolean program is chosen before any network instance,
routing data, or private state. -/
noncomputable def frozen : Frame σ (Row s.edges np extra × Layer.Output d' w) :=
  Classical.choose (emit_subdivision oldF newF work extent present)

/-- Gate charge of the frozen subdivision packet source. -/
theorem frozen_size : (frozen oldF newF work extent present).size ≤
    (inputs oldF newF work extent present).size+1+Fintype.card (Row s.edges np extra)*(4500*(w+1)^2) :=
  (Classical.choose_spec (emit_subdivision oldF newF work extent present)).1

local notation3 "out" => frozen oldF newF work extent present

/-- The actual stored candidate flag is the same gate used to eliminate duplicate loops and holes. -/
theorem frozen_enable (t : Row s.edges np extra) : (out).eval x (t,.inl ()) =
    (inputs oldF newF work extent present).eval x (t,.inl ()) :=
  (Classical.choose_spec (emit_subdivision oldF newF work extent present)).2.1 x t

/-- The complete owner word returned by the emitted program is the true successor-site pointer. -/
theorem frozen_owner (t : Row s.edges np extra) (j : Fin d') : (out).eval x (t,.inr (.inl j)) =
    (inputs oldF newF work extent present).eval x (t,.inr (.inl j)) :=
  (Classical.choose_spec (emit_subdivision oldF newF work extent present)).2.2.1 x t j

/-- The nine physical scalar fields and their relocation roles, in native packet order. -/
noncomputable def markedFields (f : Frame σ (Row s.edges np extra × Layer.Output d' w)) (x : σ → Bool)
    (r : Row s.edges np extra) :=
  List.ofFn (fun i => (Layer.kind i,value (fun j => f.eval x (r,.inr (.inr (i,j))))))

/-- Read the actual per-site section of complete commands from a frozen subdivision frame. -/
noncomputable def atSite (f : Frame σ (Row s.edges np extra × Layer.Output d' w)) (x : σ → Bool) (key : ℕ) :=
  (selected (fun r => f.eval x (r,.inl ()) && decide (value (fun j => f.eval x (r,.inr (.inl j))) = key))).map
    (markedFields f x)

include oldData newData oldFit newFit live shape hw he in
/-- Stable extraction for a retained site yields its actual endpoint-copy block, with
the original program's work prefix and the successor's site-local addresses. -/
theorem frozen_old (v : N.Site) (size : (prior v).incoming = incoming N v)
    (room : (prior v).size + incoming G (.inl v) < 2^w) (one : 1 < 2^w) :
    atSite (out) x (newF.sites ((rows).site (.inl v))).val =
      (cuts N route v old.edge (rows).edge portID).map (fun z => marked (z.record (prior v))) := by
  simp only [atSite,frozen_enable,frozen_owner]
  change (selected (selectedAt oldF newF work extent present (x:=x) _)).map _ = _
  rw [selectedAt_oldRows old route fit portID oldF newF work extent present oldData newData live shape]
  simp only [oldRows,cuts,List.map_map]
  apply List.map_congr_left
  intro r _
  have fit' := old_room old route fit portID oldF newF work extent present prior oldData newData oldFit newFit
    live shape hw he v r size room
  have h := (Classical.choose_spec (emit_subdivision oldF newF work extent present)).2.2.2 x
    (.inl (nameOld old portID v r)) one fit'.1 fit'.2
  have eqn := old_command old route fit portID oldF newF work extent present prior oldData newData oldFit newFit
    live shape hw he v r
  exact h.trans (congrArg marked eqn)

include oldData newData newFit live shape in
/-- A genuine inserted relay yields its single intrinsic predecessor/successor equality,
including its two concrete wire addresses, for the stored scalar rectangle. -/
theorem frozen_relay (j : (e : N.Edge) × Fin (route.interior e)) (one : 1 < 2^w) :
    atSite (out) x (newF.sites ((rows).site (.inr j))).val =
      [marked (relayRecord N route (rows).edge portID j)] := by
  simp only [atSite,frozen_enable,frozen_owner]
  change (selected (selectedAt oldF newF work extent present (x:=x) _)).map _ = _
  rw [selectedAt_relayRows old route fit portID oldF newF work extent present oldData newData live shape]
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true]
  have fit' := relay_room old route fit portID oldF newF work extent present oldData newData newFit j
  have h := (Classical.choose_spec (emit_subdivision oldF newF work extent present)).2.2.2 x
    (nameRelay old route fit j) one fit'.1 fit'.2
  exact h.trans (congrArg marked (relay_command old route fit portID oldF newF work extent present
    oldData newData newFit j))

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenSubdivisionTape
section
/-! # Exact immutable record block for physical cable subdivision -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open Crossing Shortening Shortening.PublicCapacity ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical


variable {D np extra C C' d d' k k' w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} {s : Shape} {σ : Type*} [Fintype σ]
variable (old : Rows s N) (route : N.WireRoutes) (fit : ∀ e, route.interior e ≤ extra)
variable (portID : P ↪ Fin np)
variable (oldF : CellAddressCircuit.Fields s.sites s.edges np C d k w σ)
variable (newF : CellAddressCircuit.Fields (s.sites+extra*s.edges) ((extra+1)*s.edges) np C' d' k' w σ)
variable (work extent : Fin s.sites → Fin w → σ) (present : Fin ((extra+1)*s.edges) → σ)
local notation3 "G" => N.subdivide route
local notation3 "rows" => old.subdivide route extra fit
variable {x : σ → Bool}
local notation3 "st" => (table oldF newF work extent).eval x
local notation3 "F" => tableFields oldF newF present
variable (prior : N.Site → Site)
variable (oldData : Views.EndpointData N oldF old.site old.edge portID x)
variable (newData : Views.EndpointData (N.subdivide route) newF (old.subdivide route extra fit).site
  (old.subdivide route extra fit).edge portID x)
variable (oldFit : ∀ v, incoming N v < 2^w) (newFit : ∀ v, incoming (N.subdivide route) v < 2^w)
variable (live : ∀ i, x (present i) = true ↔ i ∈ Set.range (old.subdivide route extra fit).edge)
variable (shape : ∀ e, route.interior e = 0 ∨ route.interior e = extra)
variable (hw : ∀ v, value (x ∘ work (old.site v)) = (prior v).work)
variable (he : ∀ v, value (x ∘ extent (old.site v)) = (prior v).size)

open FrozenTape

/-- Public scalar and row order of the complete subdivision rectangle. -/
def tapeSchema (m np extra w : ℕ) :
    Schema (Row m np extra) (Row m np extra × Fin 9 × Fin w) :=
  NineWords.schema ((List.finRange ((m*2+np)+m*extra)).map ordinal.symm) w

/-- The actual fixed circuit wired into a frozen tape for this stage. -/
noncomputable def tapeFrame :
    Frame σ (FrozenTape.Pins (Row s.edges np extra) (Row s.edges np extra × Fin 9 × Fin w) d') :=
  NineWords.adapt (frozen oldF newF work extent present)

/-- Relocation adds no gates to the original fixed nine-field emitter. -/
theorem tapeFrame_size : (tapeFrame oldF newF work extent present).size =
    (frozen oldF newF work extent present).size := NineWords.adapt_size _

/-- Intrinsic commands contributed by this stage, excluding the stored earlier layers. -/
noncomputable def addedRecords : (G).Site → List CellSparse.Record
  | .inl v => (cuts N route v old.edge (rows).edge portID).map (Slice.record (prior v))
  | .inr j => [relayRecord N route (rows).edge portID j]

include oldData newData oldFit newFit live shape hw he in
/-- The emitted subdivision block owns no spurious rows, and each site's frozen
record list is exactly the list actually installed at that site by the subdivided
private programs, including empty original lists and the single record at each relay. -/
theorem tapeBlock (size : ∀ v, (prior v).incoming = incoming N v)
    (room : ∀ v, (prior v).size + incoming G (.inl v) < 2^w) (one : 1 < 2^w) :
    (tapeSchema s.edges np extra w).Block ((tapeFrame oldF newF work extent present).eval x)
      (fun v => (newF.sites ((rows).site v)).val)
      (fun v => (addedRecords old route fit portID prior v).map marked) := by
  let f := frozen oldF newF work extent present
  constructor
  · intro t _ alive
    simp only [tapeFrame,NineWords.adapt,Frame.select_eval,NineWords.pin,frozen_enable] at alive
    obtain ⟨v,cv⟩ := (active_iff old route fit portID oldF newF work extent present oldData live t).mp alive
    refine ⟨v,?_⟩
    simp only [FrozenTape.owner,tapeFrame,NineWords.adapt,Frame.select_eval,NineWords.pin,frozen_owner]
    exact candidate_owner old route fit portID oldF newF work extent present newData live shape v t cv
  · intro v
    rw [tapeSchema,tapeFrame,NineWords.atSite,List.filter_map]
    change atSite f x (newF.sites ((rows).site v)).val = _
    cases v with
    | inl a =>
      simp only [addedRecords,List.map_map,Function.comp_def]
      exact frozen_old old route fit portID oldF newF work extent present prior oldData newData oldFit newFit
        live shape hw he a (size a) (room a) one
    | inr j =>
      exact frozen_relay old route fit portID oldF newF work extent present oldData newData newFit live shape j one

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenSubdivisionImage
section
/-! # Full private row history through physical subdivision

Original sites retain all earlier immutable records and append the chosen endpoint
copies. An inserted relay receives its one equality row. The shared Boolean tape
translates only the earlier owner keys and concatenates both source rectangles.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open Crossing Shortening Shortening.PublicCapacity ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical


variable {D np extra C C' d d' k k' w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} {s : Shape} {σ : Type*} [Fintype σ]
variable (old : Rows s N) (route : N.WireRoutes) (fit : ∀ e, route.interior e ≤ extra)
variable (portID : P ↪ Fin np)
variable (oldF : CellAddressCircuit.Fields s.sites s.edges np C d k w σ)
variable (newF : CellAddressCircuit.Fields (s.sites+extra*s.edges) ((extra+1)*s.edges) np C' d' k' w σ)
variable (work extent : Fin s.sites → Fin w → σ) (present : Fin ((extra+1)*s.edges) → σ)
local notation3 "G" => N.subdivide route
local notation3 "rows" => old.subdivide route extra fit
variable {x : σ → Bool}
local notation3 "st" => (table oldF newF work extent).eval x
local notation3 "F" => tableFields oldF newF present
variable (prior : Site.Programs N)
variable (oldData : Views.EndpointData N oldF old.site old.edge portID x)
variable (newData : Views.EndpointData (N.subdivide route) newF (old.subdivide route extra fit).site
  (old.subdivide route extra fit).edge portID x)
variable (oldFit : ∀ v, incoming N v < 2^w) (newFit : ∀ v, incoming (N.subdivide route) v < 2^w)
variable (live : ∀ i, x (present i) = true ↔ i ∈ Set.range (old.subdivide route extra fit).edge)
variable (shape : ∀ e, route.interior e = 0 ∨ route.interior e = extra)
variable (hw : ∀ v, value (x ∘ work (old.site v)) = (prior v).program.work)
variable (he : ∀ v, value (x ∘ extent (old.site v)) = (prior v).program.size)

open FrozenTape
variable {R B : Type*} [Fintype R] [Fintype B] (S : Schema R B) (previous : Frame σ (FrozenTape.Pins R B d))

/-- Actual successor codebook on the reserved prefix of original site rows. -/
noncomputable def retainedCodes : Fin s.sites ↪ Fin (2^d') := (Fin.castAddEmb (extra*s.edges)).trans newF.sites

/-- Translate old frozen owner keys to the true retained addresses and append new sparse words. -/
noncomputable def completeTape :=
  appendFrame ((FrozenTape.rekey oldF.sites (retainedCodes newF)).subst previous)
    (tapeFrame oldF newF work extent present)

omit [Fintype P] in
/-- The previous complete image, transported to the successor codes, occupies exactly
the old sites. No inserted relay receives an inherited record from this transport. -/
theorem carrySection (prior : N.Site → Site)
    (before : S.Image (previous.eval x) ((old.site.trans oldF.sites).trans Fin.valEmbedding) prior) :
    S.Section (((FrozenTape.rekey oldF.sites (retainedCodes newF)).subst previous).eval x)
      (((rows).site.trans newF.sites).trans Fin.valEmbedding)
      (Sum.elim (fun v => (prior v).rows) (fun _ => [])) := by
  let f := FrozenTape.rekey (R:=R) (B:=B) oldF.sites (retainedCodes newF)
  have original : S.Block (previous.eval x) (fun v => (oldF.sites (old.site v)).val)
      (fun v => (prior v).rows.map marked) := before.toSection _
  have translated := original.rekey S oldF.sites (retainedCodes newF)
  have codeEq (v : N.Site) : (retainedCodes newF (old.site v)).val = (newF.sites ((rows).site (.inl v))).val := rfl
  have ev : (f.subst previous).eval x = f.eval (previous.eval x) := funext fun i => Frame.subst_eval _ _ _ _
  change S.Section ((f.subst previous).eval x) _ _
  rw [ev]
  constructor
  · intro r hr en
    obtain ⟨v,kv⟩ := translated.owners r hr en
    exact ⟨.inl v,kv.trans (codeEq v)⟩
  · rintro (v | j)
    · exact translated.atSite v
    · apply translated.fresh S
      intro v eqn
      have h := ((rows).site.injective (newF.sites.injective (Fin.ext ((codeEq v).symm.trans eqn))))
      cases h

include oldData newData oldFit newFit live shape hw he in
/-- One fixed tape circuit exports the entire chronological, canonically marked
private row list for every site of the true subdivided network. -/
theorem completeTape_image
    (before : S.Image (previous.eval x) ((old.site.trans oldF.sites).trans Fin.valEmbedding)
      (fun v => (prior v).program))
    (room : ∀ v, (prior v).program.size + incoming G (.inl v) < 2^w) (one : 1 < 2^w) :
    (S.append (tapeSchema s.edges np extra w)).Image
      ((completeTape oldF newF work extent present previous).eval x)
      (((rows).site.trans newF.sites).trans Fin.valEmbedding)
      (fun v => (subdividePrivatePrograms N route old.edge (rows).edge portID prior v).program) := by
  let previousRows := Sum.elim (fun v => (prior v).program.rows) (fun _ : (e : N.Edge) × Fin (route.interior e) => [])
  let id := (((rows).site.trans newF.sites).trans Fin.valEmbedding)
  let stages := fun v => (prior v).program
  let fresh := addedRecords old route fit portID stages
  let rekeyed := (FrozenTape.rekey oldF.sites (retainedCodes newF)).subst previous
  have oldSection : S.Section (rekeyed.eval x) id previousRows :=
    carrySection old route fit oldF newF S previous stages before
  have newSection : (tapeSchema s.edges np extra w).Section ((tapeFrame oldF newF work extent present).eval x) id fresh :=
    tapeBlock old route fit portID oldF newF work extent present stages oldData newData oldFit newFit live shape hw he
      (fun v => (prior v).size) room one
  have h := appendFrame_section S (tapeSchema s.edges np extra w) rekeyed (tapeFrame oldF newF work extent present)
    x id previousRows fresh oldSection newSection
  apply h.image _ _
  rintro (v | j)
  · exact (Site.retain_rows (stages v) _ _).symm
  · rfl

/-- The complete tape charges the previous block, the one sparse owner-key translation,
and the subdivision's own nine-field frame, without expanding private factor entries. -/
theorem completeTape_size :
    (completeTape oldF newF work extent present previous).size =
      previous.size + (FrozenTape.rekey (R:=R) (B:=B) oldF.sites (retainedCodes newF)).size +
        (frozen oldF newF work extent present).size := by
  simp [completeTape,appendFrame_size,Frame.subst_size,tapeFrame_size]

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenFormats
section
/-! # Finite public row and field types of a cumulative frozen program

Each format includes the row and payload types of the physical gate frame.
The combined format is the very schema consumed by the node and subdivision
writers, with the same output coordinates and order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Shortening Shortening.PublicCapacity

/-- Static finite row and scalar-bit types together with their physical ordering and tags. -/
structure Format where
  /-- One named slot for each candidate public record. -/
  Rows : Type
  /-- The public scalar bits retained by the frame. -/
  Payload : Type
  /-- Enumeration of all reserved row slots. -/
  [rowsFinite : Fintype Rows]
  /-- Enumeration of all physical scalar pins. -/
  [payloadFinite : Fintype Payload]
  /-- Fixed record order, relocation tags, widths and payload coordinates. -/
  schema : Schema Rows Payload

attribute [instance] Format.rowsFinite Format.payloadFinite

namespace Format

/-- Package an already checked physical schema without changing its row or field types. -/
def ofSchema {R B : Type} [Fintype R] [Fintype B] (s : Schema R B) : Format := ⟨R,B,s⟩

/-- The public bottom tape, with actual birth records and any reserved empty slots. -/
noncomputable def bottom {V : Type} [Fintype V] (rows : V → List CellSparse.Record) (holes w : ℕ) : Format :=
  ofSchema (Bottom.schema rows holes w)

/-- A disjoint copy of every prior slot in each physical child rectangle. -/
def parallel (S : Format) (k : ℕ) : Format := ofSchema (S.schema.parallel k)

/-- Concatenate two chronological blocks using the real source-word tags. -/
def append (S T : Format) : Format := ofSchema (S.schema.append T.schema)

/-- The original endpoint and inserted relay rectangle at an outer boundary. -/
def subdivision (old np extra w : ℕ) : Format := ofSchema (Subdivision.Gates.tapeSchema old np extra w)

/-- The actual joined child tapes followed by retained intervals, new birth rows and terminal hooks.
The old edge capacity and port capacity are those of the joined network. -/
noncomputable def round {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m) (A : Type)
    [Fintype A] (k old np w : ℕ) (prior : Format) : Format :=
  ofSchema (Node.schema e (0,false) (A := A) (prior.schema.parallel k) old np w)

/-- State pins after saving the named geometry, both work-width words and the cumulative tape. -/
abbrev Output (S : Format) (geometry : Type) (sites w d : ℕ) :=
  (geometry ⊕ (Fin sites × Bool × Fin w)) ⊕ Pins S.Rows S.Payload d

/-- The output cost includes only actual raw geometry, both site width words,
one owner and enable field per reserved record, and the retained scalar bits. -/
theorem output_card (S : Format) (geometry : Type) [Fintype geometry] (sites w d : ℕ) :
    Fintype.card (S.Output geometry sites w d) =
      Fintype.card geometry + sites*(2*w) + (Fintype.card S.Rows*(1+d)+Fintype.card S.Payload) := by
  simp only [Output,Pins,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Fintype.card_unit]

end Format

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI
end
end
end

-- CLEAN MODULE OAI.Fused.W0071
section


-- SOURCE OAI.Computability.BorderVNP.FragmentDirectoryInputArena
section
/-! # The schedule clock's fragment inputs at the actual signed-arena addresses -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM

variable {w u v k ctl : ℕ} (pub : Arg → Word w) (m : Memory w) (a : SignedTaskArena.Layout)
local notation "head" => readings pub 0
local notation "mem" => readings m
local notation "f" => FragmentRows.Layout.fromFrame head mem

/-- Construct the argument stage's real fragment input from its post-report RAM.
The emitter's three scans determine the occupied row count. Its count store and
the signed arena's preserved scalar controls supply the bucketer's header. -/
noncomputable def FragmentDirectoryInput.ofArena (fit : (f).Fits w mem) (ptr : mem (head+92)=ctl)
    (words : ∀ i : Fin 37, mem (ctl+i.val)=a.controls i.val)
    (low : head+112 ≤ ctl) (below : ctl+37 ≤ a.fragments.quads)
    (cables : (f).host.count = a.cube.cables) (raw : mem (head+9) ≤ a.cube.maxRows)
    (cellCount : mem (head+11)=a.cube.cells) (high : a.endAddress w u v k < 2^w) :
    FragmentDirectoryInput pub m := by
  let info := FragmentArena.bucket_after_emitter a mem ptr words low below cables raw high
  refine ⟨f,a.fragments.bucket ((f).stream mem).length,ctl,rfl,fit,?_,rfl,cellCount.symm,
    info.1,info.2.1,info.2.2.1,info.2.2.2⟩
  change a.fragments.quads = mem (mem (head+92)+28)
  rw [ptr]
  exact (words ⟨28,by decide⟩).symm

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentDirectoryInputPublication
section
/-! # The argument clock input of a genuine routing geometry publication -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube Packing Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs
open GeometryAdvice

variable {W w J A s n d k D : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (pub : Arg → Word W) (m : Memory W)
    (a : SignedTaskArena.Layout) (N : Network D P bits) (cell : N.Site → Fin a.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin a.cube.cables) (portID : P ↪ Fin n)
    (F : Fields s a.cube.cables n a.cube.cells d k w σ) {x : σ → Bool}
    {old : Fin J → Fin s} {ports : Fin A → Fin n}
    (rep : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val=c.val)
    (fits : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (stride : ∀ c, suppliedSize N cell c ≤ a.cube.cellStride)
    (dir : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (raw profile gates words width tail : ℕ)

local notation "head" => readings pub 0
local notation "mem" => readings m
local notation "firstFree" => raw+7*dir.candidates
local notation "origin" => Allocation.dest firstFree profile gates words width
local notation "geoEnd" => Allocation.stop firstFree profile gates words width W
local notation "ctl" => controlsBase origin a.cube.cables a.cube.cells J A

include rep codes fits stride in
/-- The geometric representation, preserved native output columns and published
cell banks determine the entire argument-stage fragment input at the current
physical memory. Its dynamic row count comes from the compacted directory. -/
noncomputable def FragmentDirectoryInput.ofPublication {geo input scheduled written : ℕ → ℕ}
    {readerIn readerGuess readerGates teams : ℕ} (high : a.endAddress W readerIn readerGuess readerGates < 2^W)
    (cube : a.cube.header.header=geoEnd)
    (complete : a.cube.cables*3+(RoutingOutputs.count a.cube.cables a.cube.cells J A+
      ((a.cube.cells+(J+a.cube.cells))+(37+tail))) ≤ words)
    (header : Header head origin a.cube.cables a.cube.cells J mem)
    (ctrl : mem (head+92)=ctl) (controls : ∀ i : Fin 37, mem (ctl+i.val)=a.controls i.val)
    (base : head+112 ≤ raw) (rawAt : mem (head+8)=raw)
    (count : mem (head+9)=(dir.directory pp lp).length) (capacity : (dir.directory pp lp).length ≤ a.cube.maxRows)
    (host : mem (head+72)=a.cube.hostDirectory) (image : RoutingOutputs.Image F old ports x origin geo)
    (keep : ∀ z, origin ≤ z → z<origin+5*a.cube.cables+a.cube.cells → mem z=geo z)
    (axis : Fin (a.cube.n+1)) (assigned : CubeArena.DirectoryImage a.cube head ctl axis teams input scheduled written)
    (banks : ∀ c<a.cube.cells, mem (a.cube.hostDirectory+c*2+1) = written (a.cube.hostDirectory+c*2+1))
    (endpoints : LabelIndex.Endpoints (LabelIndex.layout head mem) mem) : FragmentDirectoryInput pub m := by
  have fitting := FragmentRows.fits_of_publication a N cell aux siteID edgeID portID F rep codes fits stride dir pp lp
    raw profile gates words width W tail high cube complete header ctrl (controls ⟨28,by decide⟩) base rawAt count
    capacity host image keep axis assigned banks endpoints
  have low : head+112 ≤ ctl := by
    dsimp only [controlsBase,bases,Allocation.dest,Allocation.temp]
    omega
  have geom := FragmentRows.controls_before_header (fresh := firstFree) (u := profile) (k := gates) (b := width) (w := W) complete
  have within : ctl+37 ≤ a.cube.header.header := cube ▸ geom
  have before := within.trans (FragmentRows.arena_order a).1
  exact ofArena pub m a fitting ctrl controls low before header.edges (count ▸ capacity) header.cells high

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalFragmentNativeWords
section
/-! # Sparse exterior sources in a genuine recovered owned-group execution -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open VPVNP BurstRAM Crossing TeamContraction RoutingISA RoutingISA.Transmission RoutingISA.Pins Routing
open Packing Packing.CellAddresses BorderVNP.Cube Cube.Physical Cube.Scatter Cube.NativeIntervals
open Cube.HostAddress Cube.HostScatter Cube.TeamRows Cube.Tally Scatter.Assignment
open Diagonal.Layout DiagonalTallyPacketEmit FiniteEvaluator

variable {R r t pins link inner n W V g entries desc D C m nP M : ℕ}
    {Edge : Type} {G : Wiring R r t pins link inner n Edge}
    {inputPin : Fin pins → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
    {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory W} {ib hb sb : Fin (R+1) → ℕ}
    {layout : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
    {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    {group : Fin ar.header.d → Fin (R+1)} {F : TeamRows.Returns (Fin (R+1)) ar W}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)
local notation "dir" => freeDirectory R r (G.program.length+t) link V g entries desc

variable {f : ReturnedDelivery G inputPin ext wire
    (freeDirectory R r (G.program.length+t) link V g entries desc) pp lp owner origin stride H
    (fun u => G.pinLayout u (ib u) (hb u) (sb u))}
    (writer : SharedWriters f layout src) (symbols : SymbolFrame layout (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f layout src ar decl group template id count F)
    {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows layout group) q)
    (N : Network D (FreeBlock R V) (fun _ => g)) (cell : N.Site → Fin C)
    (edgeID : N.Edge ↪ Fin m) (portID : FreeBlock R V ↪ Fin nP)
    {il : NativeIntervals.Layout} (ord : N.CrossingEdge cell ≃ Fin M) {row : Fin M ↪o Fin il.count}
    (label : Fin C → Label (ar.n+1) ar.header.d)
    {before scan : Fin (R+1) → ℕ → ℕ} {hz : ar.header.d^(ar.n+1) = il.alphabet}

set_option quotPrecheck false in
local notation "axis" => chosen ar.b ar.s q.1
local notation "host" => hostLayout F.pub F.output

variable (tab : HostTables (blocks := ar.header.blocks) (b := ar.b) (h := ar.h) (K := ar.K) (s := ar.s)
    N cell edgeID portID il ord row label (chosen ar.b ar.s q.1) group Fin.valEmbedding F.pub F.output origin stride before scan hz)
    (cap : ∀ u, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
      (crossWidth N cell ∘ ord.symm) u ≤ ar.header.blocks*(ar.h*ar.b))

set_option quotPrecheck false in
local notation "single" => fun x => lookup q.2 (.inl x)
set_option quotPrecheck false in
local notation "bitsAtEnd" => fun side j => readEnd single (demands q.2) side (packedSlotEmbedding N cell ord label ar.header.blocks (ar.h*ar.b) cap j)

include writer symbols handoff receipt tab in
/-- Every actual host destination contains the one recovered physical assignment's
endpoint bit or the program's true raw literal/substitution. The two ordered
fields need no input convention on their unused and padded lanes. -/
theorem native_source_words_at_inputs (hg : 0 < g) (room : r*(2*(G.program.length+t)+R*link) ≤ V*g)
    (place : LivePlacement N cell edgeID portID lp) (input : Fin pins → Bool)
    (subst : ∀ u, SubstitutionAt (PL u) (extendGuess input) (H u).initial)
    (assigned : ∀ z : FreePort R r (G.program.length+t),
      let c := cell (N.attach (freeLane hg room z).1)
      owner c.val=group (label c axis))
    (pointers : ∀ t, (host t).packets = ar.header.packetBase ∧ (host t).singles = ar.singleBank)
    (bank : origin = ar.cellBank) (step : stride = ar.cellStride) (cells : C ≤ ar.cells) :
    SourceWords N cell edgeID portID hg room lp origin stride (freeBits G input) bitsAtEnd
      (hostWords label axis group F.pub F.output) := by
  have packets : (fun t => (host t).packets) = fun _ => ar.header.packetBase := funext fun t => (pointers t).1
  have singles : (fun t => (host t).singles) = fun _ => ar.singleBank := funext fun t => (pointers t).2
  have banks : EndBanks axis group (fun t => (host t).packets) (fun t => (host t).singles)
      (fun t => readings (F.output t)) single (demands q.2) ar.K ar.s := by
    rw [packets,singles,←receipt.allocation]
    exact receipt.recovered.endBanks
  constructor
  · intro side e j
    exact host_crossing_word N cell edgeID portID il ord row label axis group Fin.valEmbedding F.pub F.output
      origin stride tab banks cap side e j
  · intro z a c
    let pos := laneAddress lp a
    let who := group (label c axis)
    let addr := origin+c.val*stride+pos.2
    have atCell : pos.1 = c.val := congrArg Prod.fst (place a.1)
    have atPos := placedOrdinal N cell edgeID portID place c ⟨a.1,rfl⟩ a.2
    change pos = _ at atPos
    have limit : pos.2 < suppliedSize N cell c := by rw [atPos]; exact Fin.isLt _
    have kept := host_prefix_free_lane N cell edgeID portID place (tab.cables who) origin stride
      (tab.bases who) tab.room (host who).count le_rfl a
    dsimp only at kept
    change (host who).prefix (readings (F.output who)) (host who).count
      (origin+pos.1*stride+pos.2) = readings (F.output who) (origin+pos.1*stride+pos.2) at kept
    rw [atCell] at kept
    have high : ar.publicBase ≤ origin := bank ▸ (ar.separated.2.2.2.1.trans (Nat.le_add_right ..))
    have below : addr < ar.stop := by
      change origin+c.val*stride+pos.2 < _
      rw [bank,step]
      exact FragmentRows.cell_address (c.isLt.trans_le cells) (step ▸ limit.trans_le (tab.room c))
    have old := writer.owned_delivery_word symbols handoff receipt who addr (by dsimp [addr]; omega) (.inl below)
    have field := received_free_word f hg room input subst z
    have posOwner : owner pos.1 = who := (congrArg owner atCell).trans (assigned z)
    dsimp only at field
    change (H (owner pos.1)).history.val.2.2 (origin+pos.1*stride+(lp (a.1.1.val*V+a.1.2.val)).2+a.2.val) =
      Fin.ofNat _ (freeBits G input z).toNat at field
    rw [posOwner,atCell,Nat.add_assoc] at field
    have word : (H who).history.val.2.2 addr = Fin.ofNat _ (freeBits G input z).toNat := field
    have lim : 1 < 2^W := Nat.one_lt_pow f.word.ne' (by decide)
    refine kept.trans ((congrArg Fin.val (old.trans word)).trans ?_)
    cases freeBits G input z <;> simp [Nat.mod_eq_of_lt lim]

include writer symbols handoff receipt tab in
/-- A global receiving schedule also supplies the lane-specific owner reads. -/
theorem native_source_words (hg : 0 < g) (room : r*(2*(G.program.length+t)+R*link) ≤ V*g)
    (place : LivePlacement N cell edgeID portID lp) (input : Fin pins → Bool)
    (subst : ∀ u, SubstitutionAt (PL u) (extendGuess input) (H u).initial)
    (assigned : ∀ c : Fin C, owner c.val = group (label c axis))
    (pointers : ∀ t, (host t).packets = ar.header.packetBase ∧ (host t).singles = ar.singleBank)
    (bank : origin = ar.cellBank) (step : stride = ar.cellStride) (cells : C ≤ ar.cells) :
    SourceWords N cell edgeID portID hg room lp origin stride (freeBits G input) bitsAtEnd
      (hostWords label axis group F.pub F.output) := by
  exact native_source_words_at_inputs writer symbols handoff receipt N cell edgeID portID ord label tab cap hg room place
    input subst (fun z => assigned (cell (N.attach (freeLane hg room z).1))) pointers bank step cells

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryCompilerRows
section
/-! # Fixed compiler rows through the actual selected private history

Every attained child carries its own executable private programs. A public
crossing stage installs their retained and fresh site programs, and the dense
save reorders the cables. Induction on the actual histogram trace carries the
fixed row bounds through both operations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited Shortening.CombiningStep
open Diagonal.ExternalSew Diagonal.CellEntries Epoch.Round
open scoped Classical
attribute [local instance] portFintype

variable {D m k d d' : ℕ} [NeZero D] {P I K B : Type} [Fintype P] [Fintype I] [Fintype B] [Field K]
    {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    (e : PaidIdentity K D m) (s : Stage m B d' child) (q : s.Index e)
    (old : ∀ j, Site.Programs (child j).pack.layout)
    {ns ne np : ℕ} (siteID : (s.result e q).pack.layout.Site ↪ Fin ns)
    (edgeID : (s.result e q).pack.layout.Edge ↪ Fin ne) (portID : (Fin k × P) ↪ Fin np)
    (seedName : ((I → Deck (d'+1)) × B) → ℕ) (position : e.Entry → ℕ)

namespace Stage

/-- Each private lineage exposes precisely the executable retained or born
site installed at its true host by the crossing stage. -/
theorem privatePrograms_program (v : (s.result e q).pack.layout.Site) :
    (s.privatePrograms e q old siteID edgeID portID seedName position v).program =
      roundSites e s.input s.label s.perm s.orient (0,false) q seedName position siteID edgeID portID
        (fun u => (old u.1 u.2).program)
        (fun u => Layer.orderedCuts s.input (CutCircuit.denseRows (raw child).layout s.slot) portID
          u e s.label s.perm seedName s.orient (0,false) q edgeID) v := by
  rcases v with oldV | fresh <;> rfl

set_option maxHeartbeats 1800000 in
/-- On each attained histogram, every current site is exactly the installed
site of the selected crossing, with the same fixed compiler bounds. -/
theorem privatePrograms_compilerRows (prior : ∀ j v, ((old j v).program).CompilerRows e)
    (v : (s.result e q).pack.layout.Site) :
    ((s.privatePrograms e q old siteID edgeID portID seedName position v).program).CompilerRows e := by
  rw [s.privatePrograms_program e q old siteID edgeID portID seedName position v]
  exact roundSites_compilerRows e s.input s.label s.perm s.orient (0,false) q seedName position
    siteID edgeID portID _ _ (fun u => prior u.1 u.2) v

/-- The local scalar address and global signed ID scales hold on each
selected installed one-copy table. -/
theorem privatePrograms_splitFields {V U : ℕ} (localSize : tableLimit e ≤ V)
    (globalIDs : ∀ z, position z ≤ U) (prior : ∀ j v, (old j v).program.SplitFields V U)
    (v : (s.result e q).pack.layout.Site) :
    (s.privatePrograms e q old siteID edgeID portID seedName position v).program.SplitFields V U := by
  rw [s.privatePrograms_program e q old siteID edgeID portID seedName position v]
  exact roundSites_splitFields e s.input s.label s.perm s.orient (0,false) q seedName position
    siteID edgeID portID _ _ localSize globalIDs (fun u => prior u.1 u.2) v

end Stage

namespace Program

variable {rounds : ℕ} {A : ℕ → Type*} {Bin : Fin rounds → Type} [∀ i, Fintype (Bin i)]
    {depth : ℕ → ℕ} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    {e} (F : Program (B := Bin) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)

omit [NeZero D] [Field K] in
private theorem carry_forall {E : ℕ} {P : Type} {b : P → ℕ} {fin fin' : Fintype P} {d : ℕ}
    (Q : Site → Prop) (p saved : PlacedPack D P b K I d) (edges : p.pack.layout.Edge ↪ Fin E)
    (h : saved = p.dense edges) (u : @Site.Programs D P fin b p.pack.layout) (good : ∀ v, Q (u v).program) :
    ∀ v, Q ((carryPrivatePrograms p saved edges h (fin' := fin') u v).program) := by
  subst saved
  exact good

set_option maxHeartbeats 1800000 in
/-- Reindexing the selected programs through the exact saved cable order
preserves any pointwise property of the executable site program. -/
theorem savePrivatePrograms_forall (Q : Site → Prop) (i : Fin rounds) (c : Fin k → A i.val)
    (q : (F.stage i c).Index e) (old : ∀ j, Site.Programs (view i.val (c j)).pack.layout)
    (step : ∀ v, Q (((F.stage i c).privatePrograms e q old (rows.sites i c q)
      (store.number i c q) (rows.ports (i.val+1)) (rows.seeds i) number v).program)) :
    ∀ v, Q ((F.savePrivatePrograms store rows number i c q old v).program) := by
  let st := F.stage i c
  let next := st.privatePrograms e q old (rows.sites i c q) (store.number i c q)
    (rows.ports (i.val+1)) (rows.seeds i) number
  exact carry_forall Q (st.result e q) (view (i.val+1) (F.advance i c q)) (store.number i c q)
    (store.stored i c q) next step

set_option maxHeartbeats 1800000 in
/-- A depth-indexed site invariant that holds at each selected private
transition holds on every replayed program. The induction follows the same
child and histogram indices as the native history. -/
theorem replayPrivatePrograms_induction (Q : ℕ → Site → Prop)
    (step : ∀ (i : Fin rounds) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
      (old : ∀ j, Site.Programs (view i.val (c j)).pack.layout),
      (∀ j v, Q i.val (old j v).program) → ∀ v,
      Q (i.val+1) (((F.stage i c).privatePrograms e q old (rows.sites i c q)
        (store.number i c q) (rows.ports (i.val+1)) (rows.seeds i) number v).program))
    (n : ℕ) (hn : n ≤ rounds) (a : Leaves k (A 0) n)
    (initial : Site.Programs (parallelLeaves (fun x => (view 0 x).pack) n a).layout)
    (bottom : ∀ v, Q 0 (initial v).program) (q : (F.system.histories n hn a).Index) :
    ∀ v, Q n ((F.replayPrivatePrograms store rows number n hn a initial q v).program) := by
  let good := fun (i : ℕ) (x : A i) (pr : Site.Programs (view i x).pack.layout) => ∀ v, Q i (pr v).program
  apply F.replayPrivatePrograms_invariant store rows number good
    (fun i c q old prior => F.savePrivatePrograms_forall store rows number (Q (i.val+1)) i c q old
      (step i c q old prior)) n hn a initial ?_ q
  clear q hn
  induction n with
  | zero => exact bottom
  | succ n ih =>
    intro j
    exact ih (a j) (subInitial (view := view) n a initial j) (fun v => bottom ⟨j,v⟩)

set_option maxHeartbeats 1800000 in
/-- At every actual attained state, the compiler receives the same fixed
per-record and per-factor bounds chosen from the paid identity, and its
selector widths remain valid. -/
theorem replayPrivatePrograms_compilerRows (n : ℕ) (hn : n ≤ rounds) (a : Leaves k (A 0) n)
    (initial : Site.Programs (parallelLeaves (fun x => (view 0 x).pack) n a).layout)
    (bottom : ∀ v, (initial v).program.CompilerRows e) (q : (F.system.histories n hn a).Index) :
    ∀ v, (F.replayPrivatePrograms store rows number n hn a initial q v).program.CompilerRows e :=
  F.replayPrivatePrograms_induction store rows number (fun _ s => s.CompilerRows e)
    (fun i c q old h => (F.stage i c).privatePrograms_compilerRows e q old (rows.sites i c q)
      (store.number i c q) (rows.ports (i.val+1)) (rows.seeds i) number h) n hn a initial bottom q

/-- The same true selected history carries the separate local scalar and
global ID scales. An ID's numeric value is independent of the dimension of
the factor table containing it. -/
theorem replayPrivatePrograms_splitFields {V U : ℕ} (localSize : tableLimit e ≤ V)
    (globalIDs : ∀ z, number z ≤ U) (n : ℕ) (hn : n ≤ rounds) (a : Leaves k (A 0) n)
    (initial : Site.Programs (parallelLeaves (fun x => (view 0 x).pack) n a).layout)
    (bottom : ∀ v, (initial v).program.SplitFields V U) (q : (F.system.histories n hn a).Index) :
    ∀ v, (F.replayPrivatePrograms store rows number n hn a initial q v).program.SplitFields V U :=
  F.replayPrivatePrograms_induction store rows number (fun _ s => s.SplitFields V U)
    (fun i c q old h => (F.stage i c).privatePrograms_splitFields e q old (rows.sites i c q)
      (store.number i c q) (rows.ports (i.val+1)) (rows.seeds i) number localSize globalIDs h) n hn a initial bottom q

end Program

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFlatCompilerRows
section
/-! # Compiler bounds of the flattened private programs returned by an epoch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Diagonal.ExternalSew Diagonal.CellEntries
open scoped Classical
attribute [local instance] portFintype

variable {D k : ℕ} {K : Type*} {P : Type} [Fintype P] {bits : P → ℕ} {X : Type*} (leaf : X → Pack D P bits K)

/-- Flattening the input site banks in row-major order preserves every
pointwise property of their current executable programs. -/
theorem nestedPrivatePrograms_forall (Q : Site → Prop) (n : ℕ) (flat : Fin (k^n) → X)
    (initial : ∀ i, Site.Programs (leaf (flat i)).layout) (h : ∀ i v, Q (initial i v).program) :
    ∀ v, Q ((nestedPrivatePrograms leaf n flat initial v).program) := by
  induction n with
  | zero => exact h 0
  | succ n ih =>
    rintro ⟨j,v⟩
    exact ih (fun z => flat (copyIndex k n (j,z))) (fun z => initial (copyIndex k n (j,z)))
      (fun z => h (copyIndex k n (j,z))) v

namespace Program

variable {m rounds : ℕ} [NeZero D] {K : Type} [Field K] {I : Type} [Fintype I]
    {A : ℕ → Type*} {B : Fin rounds → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)
    (flat : Fin (k^rounds) → A 0) (initial : ∀ i, Site.Programs (view 0 (flat i)).pack.layout) (q : F.Hist flat)

/-- All flattened output programs meet the fixed compiler row bounds of the
paid identity when the actual independent input banks do. -/
theorem flatPrivatePrograms_compilerRows (base : ∀ i v, (initial i v).program.CompilerRows e) :
    ∀ v, (F.flatPrivatePrograms store rows number flat initial q v).program.CompilerRows e :=
  F.replayPrivatePrograms_compilerRows store rows number rounds le_rfl (leavesEquiv k _ rounds flat)
    (nestedPrivatePrograms _ _ flat initial)
    (nestedPrivatePrograms_forall (fun x => (view 0 x).pack) (fun s => s.CompilerRows e) _ flat initial base) q

/-- Local scalar fields and global IDs retain their separate uniform scales
through the actual dense save and flattening at the end of the epoch. -/
theorem flatPrivatePrograms_splitFields {V U : ℕ} (localSize : tableLimit e ≤ V)
    (ids : ∀ z, number z ≤ U) (base : ∀ i v, (initial i v).program.SplitFields V U) :
    ∀ v, (F.flatPrivatePrograms store rows number flat initial q v).program.SplitFields V U :=
  F.replayPrivatePrograms_splitFields store rows number localSize ids rounds le_rfl (leavesEquiv k _ rounds flat)
    (nestedPrivatePrograms _ _ flat initial)
    (nestedPrivatePrograms_forall (fun x => (view 0 x).pack) (fun s => s.SplitFields V U) _ flat initial base) q

end Program

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistorySignFree
section
/-! # Sign-free private factors along the true selected histories

The crossing identity's scalar is read through its reported entry ID. No
negative local multiplier is introduced by retaining a source program,
installing a paid site, subdividing a cable, or flattening the selected banks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Crossing

variable {D m n np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (routes : N.WireRoutes) (oldID : N.Edge ↪ Fin m) (newID : (N.subdivide routes).Edge ↪ Fin n)
    (portID : P ↪ Fin np)

/-- The selected original sites retain their one-copy factors, and each new
hop is a pure equality with an empty factor list. -/
theorem subdividePrivatePrograms_signFree (prior : Site.Programs N) (h : ∀ v, (prior v).program.SignFree)
    (z : (N.subdivide routes).Site) :
    (subdividePrivatePrograms N routes oldID newID portID prior z).program.SignFree := by
  rcases z with v | j
  · exact h v
  · intro fs hs
    exact False.elim (List.not_mem_nil hs)

end Packing.Inherited.Subdivision

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited Shortening.CombiningStep
open Diagonal.ExternalSew Diagonal.CellEntries Epoch.Round
open scoped Classical
attribute [local instance] portFintype

variable {D m k d d' : ℕ} [NeZero D] {P I K B : Type} [Fintype P] [Fintype I] [Fintype B] [Field K]
    {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    (e : PaidIdentity K D m) (s : Stage m B d' child) (q : s.Index e)
    (old : ∀ j, Site.Programs (child j).pack.layout)
    {ns ne np : ℕ} (siteID : (s.result e q).pack.layout.Site ↪ Fin ns)
    (edgeID : (s.result e q).pack.layout.Edge ↪ Fin ne) (portID : (Fin k × P) ↪ Fin np)
    (seedName : ((I → Deck (d'+1)) × B) → ℕ) (position : e.Entry → ℕ)

namespace Stage

/-- At each retained or fresh site, the executable program on this attained
histogram uses only sign-free factors. -/
theorem privatePrograms_signFree (prior : ∀ j v, (old j v).program.SignFree)
    (v : (s.result e q).pack.layout.Site) :
    (s.privatePrograms e q old siteID edgeID portID seedName position v).program.SignFree := by
  rw [s.privatePrograms_program e q old siteID edgeID portID seedName position v]
  exact roundSites_signFree e s.input s.label s.perm s.orient (0,false) q seedName position
    siteID edgeID portID _ _ (fun u => prior u.1 u.2) v

end Stage

namespace Program

variable {rounds : ℕ} {A : ℕ → Type*} {Bin : Fin rounds → Type} [∀ i, Fintype (Bin i)]
    {depth : ℕ → ℕ} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    {e} (F : Program (B := Bin) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)

/-- Every site of the true selected dense replay preserves the absence of a
local sign factor from the original independent banks. -/
theorem replayPrivatePrograms_signFree (n : ℕ) (hn : n ≤ rounds) (a : Leaves k (A 0) n)
    (initial : Site.Programs (parallelLeaves (fun x => (view 0 x).pack) n a).layout)
    (bottom : ∀ v, (initial v).program.SignFree) (q : (F.system.histories n hn a).Index) :
    ∀ v, (F.replayPrivatePrograms store rows number n hn a initial q v).program.SignFree :=
  F.replayPrivatePrograms_induction store rows number (fun _ s => s.SignFree)
    (fun i c q old h => (F.stage i c).privatePrograms_signFree e q old (rows.sites i c q)
      (store.number i c q) (rows.ports (i.val+1)) (rows.seeds i) number h) n hn a initial bottom q

/-- Flattening the actual bank histories in their copy order retains sign-free
private factors at every returned site. -/
theorem flatPrivatePrograms_signFree (flat : Fin (k^rounds) → A 0)
    (initial : ∀ i, Site.Programs (view 0 (flat i)).pack.layout) (q : F.Hist flat)
    (base : ∀ i v, (initial i v).program.SignFree) :
    ∀ v, (F.flatPrivatePrograms store rows number flat initial q v).program.SignFree :=
  F.replayPrivatePrograms_signFree store rows number rounds le_rfl (leavesEquiv k _ rounds flat)
    (nestedPrivatePrograms _ _ flat initial)
    (nestedPrivatePrograms_forall (fun x => (view 0 x).pack) Site.SignFree _ flat initial base) q

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEnrichedNodeFrame
section
/-! # Compiling a scheduled node on the actual named child arrays

The dense-receipt circuit reads the canonical product tile and catalog fields
from the children's stored pins. Reindexing its outputs to the scheduled
successor rectangle preserves the gate count, the selected receipt, and the
accepted history words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourceTemplate

open Crossing Cover Cover.Frame Cover.AddressCircuit Epoch Hecke Packing Shortening Shortening.Adaptive
open Shortening.PublicRelative Shortening.PublicSegments Shortening.PublicDenseReceipt Shortening.PublicParallel
open Shortening.PreparedBins Shortening.StaticRows BankCircuit NamedKernel
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

universe u v
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m}
    {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ} (src : SourceTemplate e h H ν S)

/-- A single choice of compiler constants covers every scheduled depth and
rectangle. The circuit reads the supplied named predecessor words and returns
the scheduled-node semantics for all accepted histograms, with precisely the
native front-end and dense serializer gate bound. -/
theorem scheduledNode_frames (hm : 0 < m) :
    ∃ P₀ cut : ℕ, ∃ front : FrontCosts, ∃ C p F s : ℕ, 0 < P₀ ∧
      ∀ {P : Type} {bits : P → ℕ} (old lev d k : ℕ) (hold : old=lev+2*src.word)
        (_ : src.floor ≤ lev) (_ : 1 ≤ d) (_ : lev+1=d+2*src.word) (hk : 0<k)
        (_ : cut ≤ old+1) (V E V' E' seeds W w : ℕ) (S' : Finset (HyperbolicHost (Cube D)))
        (_ : S'=src.bins.successorSites src.word e)
        (_ : V'=siteCapacity e (k*V) seeds) (_ : E'=edgeCapacity e (k*E) seeds)
        (_ : ((Cube D → Deck (d+2*src.word)) × src.bins.Bin) ≃ Fin seeds),
        let vol := Fintype.card (Cube D → Deck (lev+1))
        let q := Fintype.card (Cube D)
        let data := Fintype.card (ProductSlots q (old+1) ⊕ ↥S)
        P₀ < 2^w → k*W < 2^w → packRunWidth vol P₀ k W ≤ w →
        k*V ≤ 2^w → seeds ≤ 2^w → V' ≤ 2^w → E' ≤ 2^w →
        Nat.clog 2 (DirectoryCircuit.widthMultiplier e*(k*W)+1) ≤ w →
        ∃ f : Frame ((Fin k × Pins S (old+1) V E w) ⊕ Words (Seed src.bins lev) e.count w)
          (Pins S' (lev+1) V' E' w ⊕ Unit),
          (∀ T l, k*E ≤ T → w ≤ Nat.clog 2 (T+1) → d+1 ≤ l →
            Nat.clog 2 (seeds+k*E)+(Nat.clog 2 (Fintype.card src.bins.Bin)+keyWidth q (d+2*src.word))+w+1 ≤ l →
            w+Nat.clog 2 (e.count+1)+1 ≤ l →
            f.size ≤ front.bound k V E w data (Fintype.card src.bins.types) q (lev+1) src.word vol T +
              SelectedNodeCost.backend (Fintype.card src.bins.Bin) ((sitePattern (n := src.word) src.bins).bins)
                q src.word C p F s k V E seeds d l) ∧
          NodeRun.{u,v} (P := P) (bits := bits) src hold hk S' W f := by
  obtain ⟨P₀,cut,front,C,p,F,s,hP,make⟩ := selectedOperands_frames src hm
  refine ⟨P₀,cut,front,C,p,F,s,hP,?_⟩
  intro P bits old lev d k hold floor hd level hk hcut V E V' E' seeds W w S' hs hv he seed
  subst old
  intro vol q data hden fits run fitsV fitsSeed fitsV' fitsE' hword
  let Data := ProductSlots q (lev+2*src.word+1) ⊕ ↥S
  let field := segmentField (factorEnum D) S (lev := lev+2*src.word) rfl
  have hw : W < 2^w := (Nat.le_mul_of_pos_left W hk).trans_lt fits
  obtain ⟨O,native,keySize,oldCost,cost,reads⟩ := make (P := P) (bits := bits) lev d k floor hd level hk (by omega)
    (Data := Data) V E seeds W w field seed hden hw run fitsV fitsSeed (hv ▸ fitsV') (he ▸ fitsE') hword
  obtain ⟨f,hsize,hsem⟩ := node_from_native.{u,v} (P := P) (bits := bits) src hm hk level seed
    hs hv he fits native O keySize oldCost (by
      intro Extra child prep ready cap
      exact reads (fun i => (child i).placed) (fun i => (child i).names.sites) (fun i => (child i).names.cables)
        (fun i => (child i).names.dummy) (fun z => (child z.1).words z.2) prep
        (fun i => (ready i).present) (fun i => (ready i).geometry) cap)
  refine ⟨f,?_,hsem⟩
  intro T l hE hW hD hL hG
  rw [hsize]
  exact cost T l hE hW hD hL hG

end PackedHistoryCircuit.Normalized.SourceTemplate

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEnrichedNodeEnvelope
section
/-! # Row and word budget for an actual scheduled node

The canonical payload uses three Boolean wires per quaternion position and one
tag per finite catalog element. This gives a fixed linear depth bound on its
width. The circuit cost includes its validity flag and all histogram inputs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourceTemplate

open Crossing Cover Cover.Frame Cover.AddressCircuit Epoch Hecke Packing Shortening Shortening.Adaptive
open Shortening.PublicRelative Shortening.PublicSegments Shortening.PublicDenseReceipt Shortening.PublicParallel
open Shortening.PreparedBins Shortening.StaticRows Shortening.PublicPopulation BankCircuit NamedKernel
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

universe u v
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m}
    {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ} (src : SourceTemplate e h H ν S)

/-- Gates, conjunction, and histogram words of a scheduled combining frame
have one row-volume factor times a fixed power of the logarithmic address
budget. The full named-state receipt is retained for the very same frame. -/
theorem scheduledNode_envelope (hm : 0 < m) :
    ∃ P₀ cut A p : ℕ, 0 < P₀ ∧
      ∀ {P : Type} {bits : P → ℕ} (old lev d k : ℕ) (hold : old=lev+2*src.word)
        (_ : src.floor ≤ lev) (_ : 1 ≤ d) (_ : lev+1=d+2*src.word) (hk : 0<k)
        (_ : cut ≤ old+1) (V E V' E' seeds W w : ℕ) (S' : Finset (HyperbolicHost (Cube D)))
        (_ : S'=src.bins.successorSites src.word e)
        (_ : V'=siteCapacity e (k*V) seeds) (_ : E'=edgeCapacity e (k*E) seeds)
        (_ : ((Cube D → Deck (d+2*src.word)) × src.bins.Bin) ≃ Fin seeds),
        let vol := Fintype.card (Cube D → Deck (lev+1))
        P₀ < 2^w → k*W < 2^w → packRunWidth vol P₀ k W ≤ w →
        k*V ≤ 2^w → seeds ≤ 2^w → V' ≤ 2^w → E' ≤ 2^w →
        Nat.clog 2 (DirectoryCircuit.widthMultiplier e*(k*W)+1) ≤ w →
        ∃ f : Frame ((Fin k × Pins S (old+1) V E w) ⊕ Words (Seed src.bins lev) e.count w)
          (Pins S' (lev+1) V' E' w ⊕ Unit),
          (∀ T, k*V ≤ T → k*E ≤ T → w ≤ Nat.clog 2 (T+1) →
            f.size+(2*k+4)+Fintype.card (Words (Seed src.bins lev) e.count w) ≤
              (k*V+2*(k*E)+k*(vol+1)+seeds+1)*A*(Nat.clog 2 (T+vol+2)+1)^p) ∧
          NodeRun.{u,v} (P := P) (bits := bits) src hold hk S' W f := by
  obtain ⟨P₀,cut,front,C,p,F,s,hP,make⟩ := scheduledNode_frames.{u,v} src hm
  let q := Fintype.card (Cube D)
  let bins := Fintype.card src.bins.Bin
  let bank := (sitePattern (n := src.word) src.bins).bins
  let G := 90*q+S.card
  obtain ⟨A,z,hcost⟩ := SelectedNodeCost.bound_le front (Fintype.card src.bins.types) bins bank
    e.count q src.word G 1 C p F s
  refine ⟨P₀,cut,A,z,hP,?_⟩
  intro P bits old lev d k hold floor hd level hk hcut V E V' E' seeds W w S' hs hv he seed vol den fits run fitV fitSeed fitV' fitE' hword
  obtain ⟨f,hf,hsem⟩ := make (P := P) (bits := bits) old lev d k hold floor hd level hk hcut
    V E V' E' seeds W w S' hs hv he seed den fits run fitV fitSeed fitV' fitE' hword
  refine ⟨f,?_,hsem⟩
  intro T hV hE hw
  let data := Fintype.card (ProductSlots q (old+1) ⊕ ↥S)
  have payload : data ≤ G*(lev+1+2*src.word+1)^1 := by
    have hr : S.card ≤ S.card*(old+2) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    simp only [data,ProductSlots,StackFrame.Slots,AddressCircuit.width,Fintype.card_sum,
      Fintype.card_prod,Fintype.card_fin,Fintype.card_option,Fintype.card_bool,Fintype.card_coe,G,pow_one]
    rw [show lev+1+2*src.word+1 = old+2 by omega]
    nlinarith only [hr]
  have hseed : Fintype.card (Seed src.bins lev) = seeds := by
    simpa only [Fintype.card_fin] using Fintype.card_congr ((seedLevel level).trans seed)
  have hvol : seeds = vol*bins := by simpa only [Seed,Fintype.card_prod] using hseed.symm
  have hwords : Fintype.card (Words (Seed src.bins lev) e.count w) = seeds*e.count*w := by
    simp only [Words,Fintype.card_prod,Fintype.card_fin,hseed,Nat.mul_assoc]
  obtain ⟨l,hd',hkey,hterms,hh⟩ := hcost k V E w data lev d vol T seeds hV hE hw
    (depth_le_clog_tiles (Cube D) (lev+1)) level payload hvol
  rw [hwords]
  exact (Nat.add_le_add_right (Nat.add_le_add_right (hf T l hE hw hd' hkey hterms) _) _).trans hh

end PackedHistoryCircuit.Normalized.SourceTemplate

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryOuterPrivateSites
section
/-! # Retained private work on every attained enriched outer history

A full epoch starts from the actual child edge directories, installs its
routed subdivisions, executes the chosen normalized histogram, and flattens
its returned ports. The outer recursion follows the machine's own branch
indices and provides the private site tapes on exactly its terminal state.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter

open Crossing Cover Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Diagonal.ExternalSew Diagonal.CellEntries PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 2500

universe u

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}

/-- Present the same stored site programs using another enumeration of the same finite ports. -/
noncomputable def changePrivateInstance {D : ℕ} {Q : Type} {widths : Q → ℕ} (N : Network D Q widths)
    {fin fin' : Fintype Q} (old : @Site.Programs D Q fin widths N) : @Site.Programs D Q fin' widths N :=
  fun v => (old v).castWidth (incoming_instances N v)

/-- Transport the entire program family along the stored equality of its layout. -/
def samePrivatePrograms {N M : Network D P bits} (h : N = M) (old : Site.Programs N) : Site.Programs M :=
  h ▸ old

/-- The private birth at the stored original host is unchanged by this layout equality. -/
theorem samePrivatePrograms_birth {N M : Network D P bits} (h : N = M) (old : Site.Programs N) (v : N.Site) :
    (samePrivatePrograms h old ((Retains.ofEq h).site v)).birth = (old v).birth := by
  subst M
  rfl

variable {m start T : ℕ} [NeZero D] {K : Type} [Field K]
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start}

namespace Epoch

variable {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (rows : E.F.SiteRows)
    (c : Fin (fan S) → Admissible good t) (old : ∀ i, Site.Programs (c i).val.pack.layout)

/-- Real initial subdivision of one child, including the true old/new cable and port rows. -/
noncomputable def installedPrivatePrograms (i : Fin (fan S)) : Site.Programs (E.view 0 ((E.run c).flat i)).pack.layout := by
  let run := E.run c
  let a := run.initialSites i
  let orig := congrArg Pack.layout (run.originalPack i).symm
  let saved := congrArg (fun p => p.pack.layout) a.realizes.symm
  let raw := RowTrace.sameRows orig (c i).val.rows
  let new := raw.siteRoutes a.routes S.radius
  let prior := samePrivatePrograms orig (old i)
  exact samePrivatePrograms saved (Subdivision.subdividePrivatePrograms a.pack.layout (a.routes.routes S.radius)
    raw.edge new.edge (rows.ports 0) (changePrivateInstance _ prior))

/-- The subdivision of the actual child still exposes the same original birth at its retained endpoint. -/
theorem installedPrivatePrograms_birth (i : Fin (fan S)) (v : (c i).val.pack.layout.Site) :
    (E.installedPrivatePrograms rows c old i
      ((enrichedInstalledHosts (E.run c).flat (E.run c).initialSites (E.run c).originalPack i).site v)).birth =
      (old i v).birth := by
  let run := E.run c
  let a := run.initialSites i
  let orig := congrArg Pack.layout (run.originalPack i).symm
  let saved := congrArg (fun p => p.pack.layout) a.realizes.symm
  let raw := RowTrace.sameRows orig (c i).val.rows
  let new := raw.siteRoutes a.routes S.radius
  let prior := samePrivatePrograms orig (old i)
  let atOld := (Retains.ofEq orig).site v
  let installed := Subdivision.subdividePrivatePrograms a.pack.layout (a.routes.routes S.radius)
    raw.edge new.edge (rows.ports 0) (changePrivateInstance _ prior)
  exact (samePrivatePrograms_birth saved installed (.inl atOld)).trans
    ((Subdivision.subdivide_birth a.pack.layout (a.routes.routes S.radius) atOld raw.edge new.edge (rows.ports 0) (changePrivateInstance _ prior)).trans
      (samePrivatePrograms_birth orig (old i) v))

/-- Executable private banks at the actual saved outer state produced by this histogram. -/
noncomputable def privatePrograms (number : e.Entry → ℕ) (q : E.F.Hist (E.run c).flat) :
    Site.Programs ((E.term c q).val.pack.layout) :=
  changePrivateInstance _ (E.F.flatPrivatePrograms E.saveNames rows number (E.run c).flat (E.installedPrivatePrograms rows c old) q)

/-- The child bank's birth is preserved at its actual final host after this entire epoch. -/
theorem privatePrograms_birth (number : e.Entry → ℕ) (q : E.F.Hist (E.run c).flat)
    (i : Fin (fan S)) (v : (c i).val.pack.layout.Site) :
    (E.privatePrograms rows c old number q ((enrichedEpochHosts (E.run c) E.saveNames q).site ⟨i,v⟩)).birth =
      (old i v).birth :=
  (E.F.flatPrivatePrograms_birth E.saveNames rows number (E.run c).flat (E.installedPrivatePrograms rows c old)
    q i _).trans (E.installedPrivatePrograms_birth rows c old i v)

end Epoch

namespace Machine

variable {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
    (M : Machine.{0,u} deep good V w) (rows : ∀ n hn, (M n hn).F.SiteRows) (number : e.Entry → ℕ)

/-- The complete physical program family emitted by one active outer step. -/
noncomputable def stepPrivatePrograms {n : ℕ} (hn : n<T) (c : Fin (fan S) → Admissible good n)
    (old : ∀ j, Site.Programs (c j).val.pack.layout) :
    ∀ q : (M.epoch n c).Index, Site.Programs ((M.epoch n c).term q).val.pack.layout := by
  unfold Machine.epoch
  rw [dite_eq_left hn]
  exact (M n hn).privatePrograms (rows n hn) c old number

/-- Every original child birth is retained on the host traced by this true outer step. -/
theorem stepPrivatePrograms_birth {n : ℕ} (hn : n<T) (c : Fin (fan S) → Admissible good n)
    (old : ∀ j, Site.Programs (c j).val.pack.layout) (q : (M.epoch n c).Index)
    (i : Fin (fan S)) (v : (c i).val.pack.layout.Site) :
    (M.stepPrivatePrograms rows number hn c old q ((enrichedStepHosts M hn c q).site ⟨i,v⟩)).birth =
      (old i v).birth := by
  let family (z : ProfileSum (Admissible good (n+1))) := (j : z.Index) → Site.Programs (z.term j).val.pack.layout
  let hosts (z : ProfileSum (Admissible good (n+1))) := (j : z.Index) →
    Retains (parallelPacks fun i => (c i).val.pack).layout (z.term j).val.pack.layout
  have carry {z y : ProfileSum (Admissible good (n+1))} (he : z = y) (f : family y) (g : hosts y)
      (h : ∀ j : y.Index, (f j ((g j).site ⟨i,v⟩)).birth = (old i v).birth) :
      ∀ j : z.Index, ((Eq.mpr (congrArg family he) f) j (((Eq.mpr (congrArg hosts he) g) j).site ⟨i,v⟩)).birth =
        (old i v).birth := by
    subst y
    exact h
  have he : M.epoch n c = (M n hn).choice c := dite_eq_left hn
  exact carry he ((M n hn).privatePrograms (rows n hn) c old number)
    (enrichedEpochHosts ((M n hn).run c) (M n hn).saveNames)
    (fun j => (M n hn).privatePrograms_birth (rows n hn) c old number j i v) q

variable (bottom : Admissible good 0) (base : Site.Programs bottom.val.pack.layout)

/-- Full recursive private bank of the actual attained outer history. -/
noncomputable def historyPrivatePrograms :
    (n : ℕ) → n ≤ T → (q : (packHistory bottom M.epoch n).Index) →
    Site.Programs ((packHistory bottom M.epoch n).term q).val.pack.layout
  | 0, _, _ => base
  | n+1, hn, q =>
    M.stepPrivatePrograms rows number (Nat.lt_of_succ_le hn)
      (fun j => (packHistory bottom M.epoch n).term (q.1 j))
      (fun j => historyPrivatePrograms n (Nat.le_of_succ_le hn) (q.1 j)) q.2

/-- At the actual host of every nested original site the complete outer history
preserves the intrinsic birth program of that site's original bottom copy. -/
theorem historyPrivatePrograms_birth (n : ℕ) (hn : n ≤ T) (q : (packHistory bottom M.epoch n).Index)
    (v : (parallelLeaves (fun _ : Unit => bottom.val.pack) n (leavesEquiv (fan S) Unit n fun _ => ())).layout.Site) :
    (M.historyPrivatePrograms rows number bottom base n hn q ((enrichedNestedHosts M bottom n hn q).site v)).birth =
      (base (originalNames (fun _ : Unit => bottom.val.pack) n (fun _ => ()) v).2).birth := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let hl := Nat.lt_of_succ_le hn
    let H := packHistory bottom M.epoch n
    let c := fun j : Fin (fan S) => H.term (q.1 j)
    let old := fun j : Fin (fan S) => M.historyPrivatePrograms rows number bottom base n hl.le (q.1 j)
    let atChild := (enrichedNestedHosts M bottom n hl.le (q.1 v.1)).site v.2
    exact (M.stepPrivatePrograms_birth rows number hl c old q.2 v.1 atChild).trans (ih hl.le (q.1 v.1) v.2)

variable (q : (packHistory bottom M.epoch T).Index)

/-- Executable site programs of the genuine flattened terminal network of the chosen outer history. -/
noncomputable def terminalPrivatePrograms :
    Site.Programs (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout := fun v =>
  (M.historyPrivatePrograms rows number bottom base T le_rfl q v).castWidth
    ((incoming_instances _ _).trans (Flat.incoming_eq T ((packHistory bottom M.epoch T).term q).val.pack v).symm)

/-- The retained bank at the row-major original leaf address has exactly its original
birth tape and observation fiber, through every intervening subdivision and histogram. -/
theorem terminalPrivatePrograms_birth (i : Fin ((fan S)^T)) (v : bottom.val.pack.layout.Site) :
    (M.terminalPrivatePrograms rows number bottom base q ((enrichedOuterHosts M bottom q).site ⟨i,v⟩)).birth =
      (base v).birth := by
  let orig := originalNames (k := fan S) (fun _ : Unit => bottom.val.pack) T (fun _ => ())
  let u := orig.symm ⟨i,v⟩
  have hb := M.historyPrivatePrograms_birth rows number bottom base T le_rfl q u
  exact hb.trans (congrArg (fun x : (parallelPacks fun _ : Fin ((fan S)^T) => bottom.val.pack).layout.Site =>
    (base x.2).birth) (orig.apply_symm_apply ⟨i,v⟩))

end Machine
end PackedHistoryCircuit.Normalized.EnrichedOuter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryBirthCases
section
/-! # The original or fixed-template source of every private birth box

Every saved output host is either a retained input host or was created by a
real subdivision or paid sewing step. A fresh relay, origin or terminal has
no factor box. A fresh paid host has precisely the singleton one-copy factor
of its designated site in the fixed paid identity.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Diagonal.ExternalSew Diagonal.CellEntries
open scoped Classical
attribute [local instance] portFintype
set_option maxHeartbeats 1600000
set_option maxRecDepth 2200

variable {D m : ℕ} {K : Type} [Field K] (e : PaidIdentity K D m) (number : e.Entry → ℕ)

/-- The complete list of boxes permitted at a newly born host of a physical step. -/
def FreshBoxes (s : Site) : Prop :=
  s.boxes = [] ∨ ∃ a : Fin e.count, ∃ v : (e.net a).Site, s.boxes = [[PaidBox.tableFactor e number a v]]

/-- The intrinsic program at a new host reads only its own finite bank.
Its factor list records whether the host contributes a paid table. -/
def FreshBirth (s : Site) : Prop := s.Local ∧ FreshBoxes e number s

variable {k d d' : ℕ} [NeZero D] {P I B : Type} [Fintype P] [Fintype I] [Fintype B]
    {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    (s : Stage m B d' child) (q : s.Index e) (old : ∀ j, Site.Programs (child j).pack.layout)
    {ns ne np : ℕ} (siteID : (s.result e q).pack.layout.Site ↪ Fin ns)
    (edgeID : (s.result e q).pack.layout.Edge ↪ Fin ne) (portID : (Fin k × P) ↪ Fin np)
    (seed : ((I → Deck (d'+1)) × B) → ℕ)

namespace Stage

/-- Classify every output site of one selected normalized crossing, before the second
cable sort. The returned old host is the real child at the indicated parallel address. -/
theorem privateBirthCases (v : (s.result e q).pack.layout.Site) :
    (∃ u, (normalizedStage e s q).site u = v) ∨
      FreshBirth e number (s.privatePrograms e q old siteID edgeID portID seed number v).birth := by
  rcases v with u | ⟨b,(_ | _ | ⟨a,v⟩)⟩
  · exact .inl ⟨u,rfl⟩
  · exact .inr ⟨InheritedProfile.origin_local e s.input s.label s.perm s.orient (0,false) q b siteID edgeID portID,.inl rfl⟩
  · exact .inr ⟨InheritedProfile.terminal_local e s.input s.label s.perm s.orient (0,false) q b siteID edgeID portID seed _,.inl rfl⟩
  · exact .inr ⟨PaidSite.physical_local e s.input s.label s.perm s.orient (0,false) q b a v edgeID portID number,
      .inr ⟨a,v,rfl⟩⟩

end Stage

namespace Program

variable {rounds : ℕ} {A : ℕ → Type*} {Bin : Fin rounds → Type} [∀ i, Fintype (Bin i)]
    {depth : ℕ → ℕ} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    {e} (F : Program (B := Bin) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)

/-- The second dense cable save transports the same classification to the state's
actual stable host. Its fresh boxes are still those of the selected public step. -/
theorem savePrivateBirthCases (i : Fin rounds) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
    (old : ∀ j, Site.Programs (view i.val (c j)).pack.layout)
    (v : (view (i.val+1) (F.advance i c q)).pack.layout.Site) :
    (∃ u, (F.siteStorage store i c q).site ((normalizedStage e (F.stage i c) q).site u) = v) ∨
      FreshBirth e number (F.savePrivatePrograms store rows number i c q old v).birth := by
  let st := F.stage i c
  let next := st.privatePrograms e q old (rows.sites i c q) (store.number i c q) (rows.ports (i.val+1)) (rows.seeds i) number
  obtain ⟨w,rfl⟩ := (F.siteStorage store i c q).site.surjective v
  rcases st.privateBirthCases e number q old _ _ _ _ w with ⟨u,he⟩ | h
  · exact .inl ⟨u,congrArg (F.siteStorage store i c q).site he⟩
  · exact .inr ((congrArg (FreshBirth e number)
      (carryPrivatePrograms_birth _ _ _ _ next w)).mpr h)

/-- Every actual normalized histogram site outside its retained original-host map
has an empty or fixed paid box table. -/
theorem replayPrivateBirthCases (n : ℕ) (hn : n ≤ rounds) (a : Leaves k (A 0) n)
    (initial : Site.Programs (parallelLeaves (fun x => (view 0 x).pack) n a).layout)
    (q : (F.system.histories n hn a).Index) (v : (view n (RowTrace.state F.system n hn a q)).pack.layout.Site) :
    (∃ u, (normalizedAncestry F (F.siteStorage store) n hn a q).site u = v) ∨
      FreshBirth e number (F.replayPrivatePrograms store rows number n hn a initial q v).birth := by
  induction n with
  | zero => exact .inl ⟨v,rfl⟩
  | succ n ih =>
    let hl := Nat.lt_of_succ_le hn
    let i : Fin rounds := ⟨n,hl⟩
    let c := fun j : Fin k => RowTrace.state F.system n hl.le (a j) (q.1 j)
    let children := fun j : Fin k => (parallelLeaves (fun x => (view 0 x).pack) n (a j)).layout
    let src (j : Fin k) (w : (children j).Site) := (initial ⟨j,w⟩).castWidth
      ((incoming_instances _ _).trans (Inherited.Parallel.incoming_eq children j w))
    let old := fun j : Fin k => F.replayPrivatePrograms store rows number n hl.le (a j) (src j) (q.1 j)
    rcases F.savePrivateBirthCases store rows number i c q.2 old v with ⟨⟨j,w⟩,rfl⟩ | h
    · rcases ih hl.le (a j) (src j) (q.1 j) w with ⟨u,rfl⟩ | h
      · exact .inl ⟨⟨j,u⟩,rfl⟩
      · exact .inr ((congrArg (FreshBirth e number) (F.savePrivatePrograms_birth store rows number i c q.2 old ⟨j,w⟩)).mpr h)
    · exact .inr h

/-- For a whole inner epoch with row-major flat original leaf addresses. -/
theorem flatPrivateBirthCases (flat : Fin (k^rounds) → A 0)
    (initial : ∀ i, Site.Programs (view 0 (flat i)).pack.layout) (q : F.Hist flat)
    (v : (flattenPack rounds (F.terminal flat q).pack).layout.Site) :
    (∃ u, (normalizedHosts F (namesStorage F store) flat q).site u = v) ∨
      FreshBirth e number (F.flatPrivatePrograms store rows number flat initial q v).birth := by
  let leaf := fun z => (view 0 z).pack
  let src := nestedPrivatePrograms leaf rounds flat initial
  rcases F.replayPrivateBirthCases store rows number rounds le_rfl (leavesEquiv k _ rounds flat) src q v with ⟨u,rfl⟩ | h
  · refine .inl ⟨originalNames leaf rounds flat u,?_⟩
    exact congrArg (normalizedAncestry F (F.siteStorage store) rounds le_rfl (leavesEquiv k _ rounds flat) q).site
      ((originalNames leaf rounds flat).symm_apply_apply u)
  · exact .inr h

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedOuterBirthCases
section
/-! # Complete birth-box classification at every host of the actual outer machine -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter

open Crossing Cover Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Diagonal.ExternalSew Diagonal.CellEntries PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2400000
set_option maxRecDepth 2500

universe u

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}

omit [Fintype P] in
private theorem sameHost_surj {N M : Network D P bits} (eq : N = M) : Function.Surjective (Retains.ofEq eq).site := by
  subst M
  exact fun x => ⟨x,rfl⟩

variable {m start T : ℕ} [NeZero D] {K : Type} [Field K]
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start}

namespace Epoch

variable {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (rows : E.F.SiteRows)
    (c : Fin (fan S) → Admissible good t) (old : ∀ i, Site.Programs (c i).val.pack.layout) (number : e.Entry → ℕ)

/-- Each newly inserted subdivision vertex has no box. Every other vertex is the retained
endpoint of one of the actual child's original hosts. -/
theorem installedPrivateBirthCases (i : Fin (fan S)) (v : (E.view 0 ((E.run c).flat i)).pack.layout.Site) :
    (∃ u, (enrichedInstalledHosts (E.run c).flat (E.run c).initialSites (E.run c).originalPack i).site u = v) ∨
      FreshBirth e number (E.installedPrivatePrograms rows c old i v).birth := by
  let run := E.run c
  let a := run.initialSites i
  let orig := congrArg Pack.layout (run.originalPack i).symm
  let saved := congrArg (fun p => p.pack.layout) a.realizes.symm
  let raw := RowTrace.sameRows orig (c i).val.rows
  let new := raw.siteRoutes a.routes S.radius
  let prior := samePrivatePrograms orig (old i)
  let installed := Subdivision.subdividePrivatePrograms a.pack.layout (a.routes.routes S.radius)
    raw.edge new.edge (rows.ports 0) (changePrivateInstance _ prior)
  obtain ⟨u,rfl⟩ := sameHost_surj saved v
  rcases u with u | relay
  · obtain ⟨w,rfl⟩ := sameHost_surj orig u
    exact .inl ⟨w,rfl⟩
  · apply Or.inr
    exact (congrArg (FreshBirth e number) (samePrivatePrograms_birth saved installed (.inr relay))).mpr
      ⟨Subdivision.relay_local a.pack.layout (a.routes.routes S.radius) new.edge (rows.ports 0) relay,.inl rfl⟩

/-- A complete selected inner epoch retains actual input hosts or starts a new
empty or paid template, including those arising from its initial subdivision. -/
theorem privateBirthCases (q : E.F.Hist (E.run c).flat) (v : ((E.term c q).val.pack).layout.Site) :
    (∃ u, (enrichedEpochHosts (E.run c) E.saveNames q).site u = v) ∨
      FreshBirth e number (E.privatePrograms rows c old number q v).birth := by
  rcases E.F.flatPrivateBirthCases E.saveNames rows number (E.run c).flat (E.installedPrivatePrograms rows c old) q v with
    ⟨⟨i,w⟩,rfl⟩ | h
  · rcases E.installedPrivateBirthCases rows c old number i w with ⟨u,rfl⟩ | h
    · exact .inl ⟨⟨i,u⟩,rfl⟩
    · exact .inr ((congrArg (FreshBirth e number) (E.F.flatPrivatePrograms_birth E.saveNames rows number
        (E.run c).flat (E.installedPrivatePrograms rows c old) q i w)).mpr h)
  · exact .inr h

end Epoch

namespace Machine

variable {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
    (M : Machine.{0,u} deep good V w) (rows : ∀ n hn, (M n hn).F.SiteRows) (number : e.Entry → ℕ)

/-- Classify the true outer profile index before recurring down its child addresses. -/
theorem stepPrivateBirthCases {n : ℕ} (hn : n<T) (c : Fin (fan S) → Admissible good n)
    (old : ∀ j, Site.Programs (c j).val.pack.layout) (q : (M.epoch n c).Index)
    (v : ((M.epoch n c).term q).val.pack.layout.Site) :
    (∃ u, (enrichedStepHosts M hn c q).site u = v) ∨
      FreshBirth e number (M.stepPrivatePrograms rows number hn c old q v).birth := by
  let family (z : ProfileSum (Admissible good (n+1))) := (j : z.Index) → Site.Programs (z.term j).val.pack.layout
  let hosts (z : ProfileSum (Admissible good (n+1))) := (j : z.Index) →
    Retains (parallelPacks fun i => (c i).val.pack).layout (z.term j).val.pack.layout
  have carry {z y : ProfileSum (Admissible good (n+1))} (he : z=y) (f : family y) (g : hosts y)
      (h : ∀ j v, (∃ u, (g j).site u = v) ∨ FreshBirth e number (f j v).birth) :
      ∀ j : z.Index, ∀ v, (∃ u, ((Eq.mpr (congrArg hosts he) g) j).site u = v) ∨
        FreshBirth e number ((Eq.mpr (congrArg family he) f) j v).birth := by
    subst y
    exact h
  have he : M.epoch n c = (M n hn).choice c := dite_eq_left hn
  exact carry he ((M n hn).privatePrograms (rows n hn) c old number)
    (enrichedEpochHosts ((M n hn).run c) (M n hn).saveNames)
    ((M n hn).privateBirthCases (rows n hn) c old number) q v

variable (bottom : Admissible good 0) (base : Site.Programs bottom.val.pack.layout)

/-- Every host of an attained outer history has an original bottom address or a
genuine empty or paid-identity birth box. -/
theorem historyPrivateBirthCases (n : ℕ) (hn : n ≤ T) (q : (packHistory bottom M.epoch n).Index)
    (v : ((packHistory bottom M.epoch n).term q).val.pack.layout.Site) :
    (∃ u, (enrichedNestedHosts M bottom n hn q).site u = v) ∨
      FreshBirth e number (M.historyPrivatePrograms rows number bottom base n hn q v).birth := by
  induction n with
  | zero => exact .inl ⟨v,rfl⟩
  | succ n ih =>
    let hl := Nat.lt_of_succ_le hn
    let H := packHistory bottom M.epoch n
    let c := fun j : Fin (fan S) => H.term (q.1 j)
    let old := fun j : Fin (fan S) => M.historyPrivatePrograms rows number bottom base n hl.le (q.1 j)
    rcases M.stepPrivateBirthCases rows number hl c old q.2 v with ⟨⟨j,w⟩,rfl⟩ | h
    · rcases ih hl.le (q.1 j) w with ⟨u,rfl⟩ | h
      · exact .inl ⟨⟨j,u⟩,rfl⟩
      · exact .inr ((congrArg (FreshBirth e number) (M.stepPrivatePrograms_birth rows number hl c old q.2 j w)).mpr h)
    · exact .inr h

/-- At any actual flattened host, either a unique row-major bottom source is retained
there, or its complete birth box list is empty or the singleton fixed paid template. -/
theorem terminalPrivateBirthInfo (q : (packHistory bottom M.epoch T).Index)
    (v : (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout.Site) :
    (∃ u, (enrichedOuterHosts M bottom q).site u = v) ∨
      FreshBirth e number (M.terminalPrivatePrograms rows number bottom base q v).birth := by
  rcases M.historyPrivateBirthCases rows number bottom base T le_rfl q v with ⟨u,rfl⟩ | h
  · let orig := originalNames (k := fan S) (fun _ : Unit => bottom.val.pack) T (fun _ => ())
    exact .inl ⟨orig u,congrArg (enrichedNestedHosts M bottom T le_rfl q).site (orig.symm_apply_apply u)⟩
  · exact .inr h

/-- Every terminal birth either retains a bottom site or has precisely the
factor list of a newly introduced relay or paid site. -/
theorem terminalPrivateBirthCases (q : (packHistory bottom M.epoch T).Index)
    (v : (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout.Site) :
    (∃ u, (enrichedOuterHosts M bottom q).site u = v) ∨
      FreshBoxes e number (M.terminalPrivatePrograms rows number bottom base q v).birth :=
  (M.terminalPrivateBirthInfo rows number bottom base q v).imp_right And.right

end Machine
end PackedHistoryCircuit.Normalized.EnrichedOuter

end BorderVNP
end Computability
end OAI
end
end
