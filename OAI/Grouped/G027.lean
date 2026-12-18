module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Grouped.G025
public import OAI.Grouped.G001
public import OAI.Grouped.G008
public import OAI.Grouped.G013
public import OAI.Grouped.G029
public import OAI.Compact.P015
public import OAI.Grouped.G028
public import OAI.Fused.B0076x4
public import OAI.Compact.P031
public import OAI.Grouped.G012
public import OAI.Grouped.G026
public import OAI.Grouped.G002
public import OAI.Fused.B0021
public import OAI.Grouped.G016
public import OAI.Compact.P005
public import OAI.Grouped.G034
public import OAI.Grouped.G030
public import OAI.Grouped.G010
public import OAI.Grouped.G032
public import OAI.Grouped.G017
public import OAI.Grouped.G033
public import OAI.Grouped.G009
public import OAI.Grouped.G023
public import OAI.Grouped.G020
public import OAI.Fused.B0324
public import OAI.Compact.P032
public import OAI.Fused.B0342x0
public import OAI.Fused.B0022
public import OAI.Grouped.G024
public import OAI.Grouped.G018
public import OAI.Fused.B0321x0
public import OAI.Compact.P051
public import OAI.Grouped.G021
public import OAI.Compact.P044
public import OAI.Fused.B0293x0
public import OAI.Grouped.G014

@[expose] public section

-- CLEAN MODULE OAI.Computability.BorderVNP.DiagonalFactoryReplay
section


/-! # Tagged replay on an arbitrary physical factory's own output indices -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.FactoryReplay

open Crossing Shortening Adaptive Packing Packing.PhysicalEpochs
open scoped BigOperators Classical

variable {D exp : ℕ} {K E Team Param Gadget P Hidden : Type}
    [Field K] [Field E] [Fintype Team] [Fintype Param] [Fintype P]
    {bits : P → ℕ} (F : Factory D K) {T start : ℕ} (deep : F.floor+1+F.drop*T ≤ start)

/-- Row-major enumeration of the original batches after these packing stages. -/
noncomputable local instance {n : ℕ} : Fintype (Port F.fan Team n) := Replay.batchFinite F.fan Team n

/-- Tagged output on the very same index returned by the geometric factory. -/
abbrev Emit := ∀ (t : ℕ) (ht : t < T) (child : Fin F.fan → F.State bits start t)
  (_tagged : ∀ i, Tracked (Port F.fan Team t) Param Gadget exp (child i).pack.layout)
  (j : Fin (F.output deep ht child).terms), Tracked (Port F.fan Team (t+1)) Param Gadget exp
    ((F.output deep ht child).pack j).layout

variable (emit : Emit (Team := Team) (Param := Param) (Gadget := Gadget) (exp := exp) (bits := bits) F deep)

def move {A : Type*} {V : A → Type*} {p q : ProfileSum A} (h : p = q)
    (terms : ∀ j : p.Index, V (p.term j)) : ∀ j : q.Index, V (q.term j) := h ▸ terms

theorem sum_move {A R : Type*} [AddCommMonoid R] {V : A → Type*} {p q : ProfileSum A}
    (h : p = q) (terms : ∀ j : p.Index, V (p.term j)) (eval : ∀ a, V a → R) :
    (∑ j, eval (q.term j) (move h terms j)) = ∑ j, eval (p.term j) (terms j) := by cases h; rfl

/-- Insert the tagged arithmetic terms at the corresponding factory node.
There are no public histories beyond the chosen terminal level. -/
noncomputable def advance : Outer.Advance (Team := Team) (Param := Param) (Gadget := Gadget) (b := exp)
    (fun _ (p : F.State bits start _) => p.pack.layout) (F.epoch deep) := by
  intro t child tagged
  let V := fun p : F.State bits start (t+1) => Tracked (Port F.fan Team (t+1)) Param Gadget exp p.pack.layout
  by_cases ht : t < T
  · exact move (V := V) (dite_eq_left ht : F.epoch deep t child = _).symm (emit t ht child tagged)
  · exact move (V := V) (dite_eq_right ht : F.epoch deep t child = _).symm (fun j : Empty => j.elim)

variable (values : Gadget → E)
    (correct : ∀ t ht child tagged x,
      (∏ i, ((tagged i).valued values).tensor (fun p => x (i,p))) =
      ∑ j, ((emit t ht child tagged j).valued values).tensor x)

include correct in
private theorem advance_sum (t : ℕ) (ht : t < T) (child : Fin F.fan → F.State bits start t)
    (tagged : ∀ i, Tracked (Port F.fan Team t) Param Gadget exp (child i).pack.layout)
    (x : Ports (width bits F.fan (t+1))) :
    (∏ i, ((tagged i).valued values).tensor (fun p => x (i,p))) =
      ∑ q, ((advance F deep emit t child tagged q).valued values).tensor x := by
  let V := fun p : F.State bits start (t+1) => Tracked (Port F.fan Team (t+1)) Param Gadget exp p.pack.layout
  let v := fun p (w : V p) => (w.valued values).tensor x
  refine (correct t ht child tagged x).trans ?_
  unfold advance
  rw [dite_eq_left ht]
  exact (sum_move (V := V) (dite_eq_left ht : F.epoch deep t child = _).symm (emit t ht child tagged) v).symm

variable [Fintype Hidden] (bottom : F.State bits start 0) (base : Hidden → Tracked Team Param Gadget exp bottom.pack.layout)

/-- The terminal tagged term before flattening, with its own private bottom assignments. -/
noncomputable def terminal (q : (F.histories deep bottom T).Index) (z : Fin (F.fan^T) → Hidden) :
    Tracked (Port F.fan Team T) Param Gadget exp ((F.histories deep bottom T).term q).pack.layout :=
  Outer.term (fun _ (p : F.State bits start _) => p.pack.layout) bottom (F.epoch deep) base
    (advance F deep emit) T z q

include correct in
/-- On the very histories and public layouts of the factory, with any actual
proved local arithmetic replay, independent private input choices can be
summed after the public histogram. -/
theorem terminal_sum (x : Ports (fun q : Fin (F.fan^T) × P => bits q.2)) :
    (∏ i, ∑ z : Hidden, ((base z).valued values).tensor (fun p => x (i,p))) =
      ∑ q, ∑ z, ((terminal F deep emit bottom base q z).flat.valued values).tensor x :=
  Outer.sum_private_and_public (fun _ (p : F.State bits start _) => p.pack.layout)
    bottom (F.epoch deep) base (advance F deep emit) values T
    (advance_sum F deep emit values correct) T le_rfl x

end Diagonal.CellEntries.FactoryReplay

end BorderVNP
end Computability
end OAI
end

-- CLEAN MODULE OAI.Compact.P078
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.CoverDeckInverseFrame
section


/-! # Inverting a dynamically selected product-deck key

The score uses pullback translation. Actual geometric posttranslation
therefore uses the inverse of the selected group element. For the norm-one
quaternion deck group, inversion conjugates the four coordinates, so its
gate cost is polynomial in the depth even before sharing it across rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open RationalHitting RationalHitting.StackLanguage BorderVNP.StackFrame
open VPVNP.VerifierNetwork (Frame)

private abbrev Input := {m : ℕ // 0 < m} × BinaryCoords

private def complement (m v : ℕ) := ((m : ℤ)-(v : ℤ)).natAbs % m

private def conjugateCoords (p : Input) : BinaryCoords :=
  let x := p.2
  (x.1,complement p.1 x.2.1,complement p.1 x.2.2.1,complement p.1 x.2.2.2)

private theorem conjugate_poly : Poly conjugateCoords := by
  have neg {f : Input → ℕ} (hf : Poly f) : Poly (fun p => complement p.1 (f p)) := by
    have h := Poly.natDifferenceAbs.comp ((Poly.subtypeVal _ |>.comp Poly.fst).pair hf)
    exact modularRemainder_poly.comp (h.pair Poly.fst)
  exact Poly.pair (by fun_prop) ((neg (by fun_prop)).pair
    ((neg (by fun_prop)).pair (neg (by fun_prop))))

private theorem complement_val {m : ℕ} [NeZero m] (v : ZMod m) :
    complement m v.val = (-v).val := by
  have hv := (ZMod.val_lt v).le
  have hd : (((m : ℤ) - (v.val : ℤ)).natAbs) = m-v.val := by
    rw [← Nat.cast_sub hv,Int.natAbs_natCast]
  rw [complement,hd,← ZMod.val_natCast,Nat.cast_sub hv,ZMod.natCast_self,zero_sub,ZMod.natCast_zmod_val]

private theorem conjugate_correct (l : ℕ) (x : Deck l) :
    conjugateCoords (⟨7^l,by positivity⟩,binaryCoords l (deckAddress l x).val) =
      binaryCoords l (deckAddress l x⁻¹).val := by
  obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective ((gamma l).subgroupOf (gamma 1)) x
  change conjugateCoords (_,binaryCoords l (reduce l v.val.val)) =
    binaryCoords l (reduce l (v.val⁻¹ : Orderˣ).val)
  rw [inverse_star v.val v.2.1]
  rcases v.val.val with ⟨s,i,j,k⟩
  simp [conjugateCoords,binaryCoords,reduce,QuaternionAlgebra.star_mk,complement_val]

/-- Modular conjugation computes the inverse deck address on the physical
coordinate bits with a polynomial number of gates in the cover depth. -/
theorem deckInverse_frames :
    ∃ C e : ℕ, ∀ l, ∃ f : Frame (Slots (width l)) (Slots (width l)),
      f.size ≤ C*(l+1)^e ∧ ∀ x : Deck l, f.eval (deckWires l x) = deckWires l x⁻¹ := by
  obtain ⟨p⟩ := conjugate_poly
  let wt : TimeBound := 40*TimeBound.variable
  obtain ⟨C,e,hce⟩ := procedureFrames p wt
  let bound : TimeBound := 3*wt + .const C*TimeBound.variable^e
  obtain ⟨D,z,_,_,hb⟩ := bound.growth
  refine ⟨D,z,?_⟩
  intro l
  let W := 40*(l+1)
  let pre := codeWord (7^l).bits
  let prep := prependFrame (width l) W pre
  let run := programFrame p.program p.input p.output W (p.bound.eval W)
  have hw : width l ≤ W := by dsimp [width,W]; omega
  let pick (j : Slots (width l)) : Slots W := (j.1.castLE hw,j.2)
  refine ⟨(run.subst prep).select pick, ?_, ?_⟩
  · have hs : run.size ≤ C*(l+1)^e := hce l
    have hh := hb (l+1) (by omega)
    simp only [bound,wt,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,
      TimeBound.eval_const,TimeBound.eval_variable,TimeBound.eval_pow] at hh
    simpa only [Frame.select_size,Frame.subst_size] using
      (Nat.add_le_add (prependFrame_size (width l) W pre) hs).trans hh
  · intro x
    let X := (deckAddress l x).val
    let src : Input := (⟨7^l,by positivity⟩,binaryCoords l X)
    obtain ⟨t,ht,he⟩ := p.correct src
    have hs : (code src).length+1 ≤ W := by
      change (pre ++ word l X).length+1 ≤ W
      have hx := word_length l X
      have hm := modulus_length l
      simp only [pre,List.length_append,codeWord_length,W,width] at hx ⊢
      omega
    have hv := programFrame_correct p.program p.input p.output he (W := W) (by omega)
      (ht.trans (p.bound.monotone hs))
    have hpre := prependFrame_correct (width l) W pre (word l X) (word_length ..)
    funext i
    change ((run.subst prep).select pick).eval (padded (width l) (word l X)) i = _
    rw [Frame.select_eval,Frame.subst_eval,hpre]
    have heval := congrFun hv (pick i)
    change _ = padded W (code (conjugateCoords src)) (pick i) at heval
    rw [show conjugateCoords src = binaryCoords l (deckAddress l x⁻¹).val from conjugate_correct l x] at heval
    exact heval

/-- Inverting the key output by the score circuit and exposing all physical
posttranslation wires takes one modular conjugation per surface factor. -/
theorem inverseKey_frames :
    ∃ C e : ℕ, ∀ q l, ∃ f : Frame (Fin (keyWidth q l)) (ProductSlots q l),
      f.size ≤ 1+q*C*(l+1)^e ∧ ∀ h : Fin q → Deck l, f.eval (keyWord q l h) = productWires l h⁻¹ := by
  obtain ⟨C,e,hC⟩ := deckInverse_frames
  refine ⟨C,e,?_⟩
  intro q l
  obtain ⟨inv,hs,he⟩ := hC l
  let input (i : Fin q) := Frame.initial (fun b => keySlots q l (i,b))
  let each (i : Fin q) := inv.subst (input i)
  obtain ⟨all,ha,hev⟩ := Crossing.exists_parallelFrames each
  refine ⟨all.select (fun j : ProductSlots q l => ⟨j.1,j.2⟩), ?_, ?_⟩
  · have hsize : all.size ≤ 1 + q*inv.size := by simpa [each,input] using ha
    exact hsize.trans (Nat.add_le_add_left (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left q hs) 1)
  · intro h
    funext ⟨i,b⟩
    have hi : (input i).eval (keyWord q l h) = deckWires l (h i) := funext fun _ => by simp [input]
    rw [Frame.select_eval,hev,Frame.subst_eval,hi,he]
    rfl

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0348ba
section


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryRouteRows
section
/-! # Public site-route rows passed between physical epochs

The move field is a finite relative table index. Addresses use actual deck
coordinates at the current level. Each physical cable, including a frozen
or zero-width one, keeps its own public occupancy bit and endpoint pointers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.PublicCapacity Crossing Cover Cover.AddressCircuit Epoch
open Shortening.PublicEndpoints Shortening.PublicSegments VPVNP.VerifierNetwork
open scoped Classical

/-- Per-cable occupancy and one-hot moves, followed by the charge mask, site
address bank, and stable endpoint and width columns. -/
abbrev Pins (Move : Type*) (q l V E w : ℕ) :=
  (Fin E × (Unit ⊕ Move)) ⊕ Raw (ProductSlots q l) V E w w

variable {D q d w : ℕ} {P : Type*} {K : Type*} {bits : P → ℕ} {I : Type*} [Fintype I] {L : ℝ}
    (enum : Fin q ≃ I) (p : Pack D P bits K) (r : SiteRoutes p I d L) {s : Shape}
    (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site)

/-- A public physical boundary represents the chosen integral motion of each
nonlocal cable and all stable names and pointers of the routed pack. -/
structure Ready (x : Pins (allowedMoves I L) q (d+1) s.sites s.edges w → Bool) : Prop where
  /-- Dynamic source, target and width values for all rows, including holes. -/
  names : PublicEndpoints.Represents p.layout row.site row.edge dummy (fun j => x (.inr (.inr j)))
  /-- The old site position supplies the reduced integral origin, in the specified factor order. -/
  origins : ∀ v j, x (.inr (.inr (.inl (row.site v,j)))) =
    productWires (d+1) (fun i => (r.origin v (enum i) : Deck (d+1))) j
  /-- Every original cable has its public row, including a real wire of width zero. -/
  present : ∀ i, x (.inl (i,.inl ())) = true ↔ i ∈ Set.range row.edge
  /-- The subdivision decision for each real cable is exactly the chosen site routing. -/
  active : ∀ e, x (.inr (.inl (row.edge e))) = r.active e
  /-- A vacant stripe receives no subdivisions. -/
  hole : ∀ i, i ∉ Set.range row.edge → x (.inr (.inl i)) = false
  /-- The finite move selector identifies the exact integral motion on each active cable. -/
  move : ∀ e (he : r.active e) t, x (.inl (row.edge e,.inr t)) = decide (t = r.step e he)

/-- A shared endpoint lookup, together with the original route row inputs. -/
noncomputable def endpoints (q d V E w : ℕ) (Move : Type*) [Fintype Move] (fit : V ≤ 2^w) :
    Frame (Pins Move q d V E w) (Pins Move q d V E w ⊕ ((Fin E × Bool) × ProductSlots q d)) :=
  (((PublicEndpoints.join (ProductSlots q d) w fit).select Sum.inr).subst
    (Frame.initial fun j => .inr (.inr j))).withInput

/-- The product address joined from the source (or target) of a physical cable. -/
theorem endpoints_origin {x : Pins (allowedMoves I L) q (d+1) s.sites s.edges w → Bool}
    (ready : Ready enum p r row dummy x) (fit : s.sites ≤ 2^w) (e : p.layout.Edge) (side : Bool) (j : ProductSlots q (d+1)) :
    (endpoints q (d+1) s.sites s.edges w (allowedMoves I L) fit).eval x (.inr ((row.edge e,side),j)) =
      productWires (d+1) (fun i => (r.origin (if side then p.layout.src e else p.layout.dst e) (enum i) : Deck (d+1))) j := by
  let vals := fun v : PublicEndpoints.Inputs (ProductSlots q (d+1)) s.sites s.edges w w => x (.inr (.inr v))
  have hx : (Frame.initial fun v : PublicEndpoints.Inputs (ProductSlots q (d+1)) s.sites s.edges w w =>
      (.inr (.inr v) : Pins (allowedMoves I L) q (d+1) s.sites s.edges w)).eval x = vals := funext fun _ => by simp [vals]
  have he := PublicEndpoints.join_occupied p.layout row.site row.edge dummy fit ready.names e
  simp only [endpoints,Frame.withInput_eval_inr,Frame.subst_eval,Frame.select_eval,hx]
  cases side
  · exact (he.2.1 j).trans (ready.origins _ j)
  · exact (he.1 j).trans (ready.origins _ j)

/-- Only the single sparse batched join is charged for the dynamic endpoint addresses. -/
theorem endpoints_size (q d V E w : ℕ) (Move : Type*) [Fintype Move] (fit : V ≤ 2^w) :
    (endpoints q d V E w Move fit).size ≤
      300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+w+Fintype.card (ProductSlots q d)+1)^3 := by
  simpa [endpoints] using PublicEndpoints.join_size (cables := E) (ProductSlots q d) w fit

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicBottomCapacity
section
/-!
# Bottom grid rows and the actual site moves at the start of an epoch

The repeated public grid keeps one site per product tile and one cable per
directed neighbor per tile. Repetition multiplies the cable width, without
adding any cable identifiers. For every nonlocal cable its public direction
gives an explicit allowed integral move with the recorded endpoints.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open Cover Epoch Crossing Packing DeckGrid GridPlacement
open scoped Classical

variable {q D z leaves copies s hops : ℕ} {P : Type} {bits : P → ℕ}

/-- The actual directed-neighbor public rectangle. -/
def gridShape (tiles directions : ℕ) : Shape := ⟨tiles,tiles*directions⟩

/-- The repeated bottom bundle has a fixed number of public rows per tile. -/
theorem grid_volume {tiles : ℕ} (ht : 1 ≤ tiles) (directions : ℕ) :
    (gridShape tiles directions).volume tiles ≤ (directions+3)*tiles := by
  simp only [gridShape,Shape.volume]
  nlinarith

variable (position : (Fin q → Deck (z+1)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
variable (input : P ≃ Fin leaves) (order : Fin (Fintype.card (Fin q → Deck (z+1))) ≃ (Fin q → Deck (z+1)))

/-- The public grid used for the repeated polynomial batch, with its literal
neighbor channels and per-channel binary widths. -/
noncomputable abbrev grid :=
  (GridPlacement.publicGrid position (DeckGrid.step q (z+1)) input order bits s hops).repeatGrid copies

/-- The physical bottom rows are identified by the given tile order, followed
by the public direction number within each tile. -/
noncomputable def gridRows : Rows (gridShape (Fintype.card (Fin q → Deck (z+1))) (Fintype.card (Direction q)))
    (grid position input order (bits := bits) (s := s) (hops := hops) (copies := copies)) where
  site := order.symm.toEmbedding
  edge := ((Equiv.prodCongr order.symm (Fintype.equivFin (Direction q))).trans finProdFinEquiv).toEmbedding

/-- The actual batch compiler uses the same stable rows for all copy counts. -/
noncomputable def batchGridRows {D q depth m r : ℕ} (copies : ℕ)
    (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) :
    Rows (gridShape (Fintype.card (Fin q → Deck (depth+2))) (Fintype.card (Direction q)))
      ((DeckGrid.batchGrid q depth m r order position).repeatGrid copies) :=
  gridRows position finProdFinEquiv order

variable {I : Type} [Fintype I] (enum : Fin q ≃ I)

/-- The integral lift of a public directed neighbor, in the physical factor ordering. -/
noncomputable def liftDirection (a : Direction q) : I → gamma 1 :=
  fun i => if enum.symm i = a.1 then ⟨a.2.val,routingGenerators_mem _ a.2.property⟩ else 1

omit [Fintype I] in
/-- Each integral letter reduces to its actual deck-grid channel. -/
theorem liftDirection_reduce (a : Direction q) (d : ℕ) (i : I) :
    (liftDirection enum a i : Deck d) = DeckGrid.step q d a (enum.symm i) := by
  by_cases h : enum.symm i = a.1 <;> simp [liftDirection,DeckGrid.step,productStep,h]

/-- All nonlocal public neighbor channels have genuine allowed integral moves.
The tile at their terminal endpoint is obtained by right multiplication. -/
noncomputable def gridRoutes {R : Type*} (table :
    (grid position input order (bits := bits) (s := s) (hops := hops) (copies := copies)).Tables R)
    {L : ℝ} (allows : ∀ a : I → gamma 1, a ≠ 1 → (∀ i, a i = 1 ∨ (a i).val ∈ routingGenerators) →
      a ∈ allowedMoves I L) : SiteRoutes (Pack.mk _ table) I z L := by
  let M := grid position input order (bits := bits) (s := s) (hops := hops) (copies := copies)
  let origin (v : M.Site) (i : I) := (v (enum.symm i)).out
  let active (e : M.Edge) := decide (DeckGrid.step q (z+1) e.2 ≠ 1)
  have lift (e : M.Edge) (ha : active e = true) : liftDirection enum e.2 ∈ allowedMoves I L := by
    apply allows
    · intro he
      have dne : DeckGrid.step q (z+1) e.2 ≠ 1 := of_decide_eq_true ha
      apply dne
      funext i
      have hi := liftDirection_reduce enum e.2 (z+1) (enum i)
      simpa [he] using hi.symm
    · intro i
      by_cases h : enum.symm i=e.2.1 <;> simp [liftDirection,h,e.2.2.property]
  refine ⟨origin,active,fun e he => ⟨_,lift e he⟩,?_⟩
  intro e he
  funext i
  change (↑(((e.1 * DeckGrid.step q (z+1) e.2) (enum.symm i)).out) : Deck (z+1)) =
    ↑((e.1 (enum.symm i)).out) * ↑(liftDirection enum e.2 i)
  rw [QuotientGroup.out_eq',QuotientGroup.out_eq',liftDirection_reduce]
  rfl

include enum in
/-- One catalog budget supplies these grid routes at every depth and for
arbitrary public widths and private site tables. -/
theorem exists_grid_budget (h : ℝ) : ∃ L > 0, ∀ {R : Type*}
    (table : (grid position input order (bits := bits) (s := s) (hops := hops) (copies := copies)).Tables R),
    ∃ r : SiteRoutes (Pack.mk _ table) I z L, ∀ c, r.active c = decide (DeckGrid.step q (z+1) c.2 ≠ 1) := by
  obtain ⟨L,hL,hgen,_⟩ := exists_move_budget (I := I) h
  exact ⟨L,hL,fun t => ⟨gridRoutes position input order enum t hgen,fun _ => rfl⟩⟩

end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicBottomFrame
section
/-!
# Initial public route rows of the repeated physical grid

All geometric coordinates, endpoint pointers, widths and integral neighbor
steps of the bottom public layout are fixed before the profile input. Two
shared Boolean constants supply the literal bits of this routed grid.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Packing Cover Cover.AddressCircuit Crossing Epoch Shortening Shortening.PublicCapacity
open Shortening.PublicEndpoints VPVNP.VerifierNetwork Diagonal.ExternalSew.FieldExport
open scoped Classical

variable {D q d w : ℕ} {P K I : Type*} {bits : P → ℕ} [Fintype I] {L : ℝ}
    (enum : Fin q ≃ I) (p : Pack D P bits K) (r : SiteRoutes p I d L)
    {s : Shape} (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site)

/-- A routed public layout can be installed at the bottom of the history by
two shared constant gates. All vacant route names stay inactive. -/
theorem ready_constant_frames (σ : Type*) [Fintype σ]
    (fit : s.sites ≤ 2^w) (small : ∀ e, p.layout.width e < 2^w) :
    ∃ f : Frame σ (Pins (allowedMoves I L) q (d+1) s.sites s.edges w),
      f.size ≤ 2 ∧ ∀ x, Ready enum p r row dummy (f.eval x) := by
  let org (v : p.layout.Site) := productWires (d+1) (fun i => (r.origin v (enum i) : Deck (d+1)))
  let data := Function.extend row.site org (fun _ _ => false)
  let names := layoutInput p.layout row.site row.edge dummy w w data
  let act := Function.extend row.edge r.active (fun _ => false)
  let chosen (e : p.layout.Edge) (t : allowedMoves I L) :=
    if he : r.active e then decide (t = r.step e he) else false
  let move := Function.extend row.edge chosen (fun _ _ => false)
  let fixed : Pins (allowedMoves I L) q (d+1) s.sites s.edges w → Bool :=
    Sum.elim (fun j => Sum.elim (fun _ => decide (j.1 ∈ Set.range row.edge)) (move j.1) j.2)
      (Sum.elim act names)
  let f := (constants σ).select fun j => Sum.inr (fixed j)
  refine ⟨f,by simpa [f] using constants_size σ,?_⟩
  intro x
  have eq : f.eval x = fixed := by
    funext j
    rw [show f.eval x j = (constants σ).eval x (Sum.inr (fixed j)) from Frame.select_eval _ _ _ _,constants_eval]
    rfl
  rw [eq]
  refine ⟨represents_layoutInput p.layout row.site row.edge dummy data fit small,?_,?_,?_,?_,?_⟩
  · intro v j
    change data (row.site v) j = org v j
    exact congrFun (row.site.injective.extend_apply org (fun _ _ => false) v) j
  · intro i
    change decide (i ∈ Set.range row.edge) = true ↔ i ∈ Set.range row.edge
    simp
  · intro e
    change act (row.edge e) = r.active e
    exact row.edge.injective.extend_apply r.active (fun _ => false) e
  · intro i hi
    change act i = false
    exact Function.extend_apply' r.active (fun _ => false) i hi
  · intro e he t
    change move (row.edge e) t = decide (t = r.step e he)
    exact (congrFun (row.edge.injective.extend_apply chosen (fun _ _ => false) e) t).trans (by simp only [chosen,dite_eq_left he])

variable {J : Type} [Fintype J] (coords : Fin q ≃ J)
variable {z leaves copies lanes hops : ℕ} {Port : Type} {width : Port → ℕ}
    (position : (Fin q → Deck (z+1)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (input : Port ≃ Fin leaves) (order : Fin (Fintype.card (Fin q → Deck (z+1))) ≃ (Fin q → Deck (z+1)))

/-- Bottom of the actual repeated product-cover grid, with its explicit
generator lifts, stable tile/direction names and arbitrary private factors. -/
theorem grid_constant_frames (σ : Type*) [Fintype σ] (table :
    (grid position input order (bits := width) (s := lanes) (hops := hops) (copies := copies)).Tables K)
    (allows : ∀ a : J → gamma 1, a ≠ 1 → (∀ i, a i=1 ∨ (a i).val ∈ routingGenerators) → a ∈ allowedMoves J L)
    (fit : Fintype.card (Fin q → Deck (z+1)) ≤ 2^w)
    (small : ∀ e, (grid position input order (bits := width) (s := lanes) (hops := hops) (copies := copies)).width e < 2^w) :
    let N := grid position input order (bits := width) (s := lanes) (hops := hops) (copies := copies)
    let shape := gridShape (Fintype.card (Fin q → Deck (z+1))) (Fintype.card (DeckGrid.Direction q))
    let names := gridRows position input order (bits := width) (s := lanes) (hops := hops) (copies := copies)
    let route := gridRoutes position input order coords table allows
    ∃ f : Frame σ (Pins (allowedMoves J L) q (z+1) shape.sites shape.edges w),
      f.size ≤ 2 ∧ ∀ x, Ready coords (Pack.mk N table) route names (fun _ => (1 : Fin q → Deck (z+1))) (f.eval x) := by
  intro N shape names route
  exact ready_constant_frames coords (Pack.mk N table) route names (fun _ => (1 : Fin q → Deck (z+1))) σ fit small


/-- The same two-gate initializer works simultaneously for every coefficient
type and private assignment on the given public bottom grid. -/
theorem uniform_grid_constant_frames (σ : Type*) [Fintype σ]
    (allows : ∀ a : J → gamma 1, a ≠ 1 → (∀ i, a i=1 ∨ (a i).val ∈ routingGenerators) → a ∈ allowedMoves J L)
    (fit : Fintype.card (Fin q → Deck (z+1)) ≤ 2^w)
    (small : ∀ e, (grid position input order (bits := width) (s := lanes) (hops := hops) (copies := copies)).width e < 2^w) :
    let N := grid position input order (bits := width) (s := lanes) (hops := hops) (copies := copies)
    let shape := gridShape (Fintype.card (Fin q → Deck (z+1))) (Fintype.card (DeckGrid.Direction q))
    let names := gridRows position input order (bits := width) (s := lanes) (hops := hops) (copies := copies)
    ∃ f : Frame σ (Pins (allowedMoves J L) q (z+1) shape.sites shape.edges w),
      f.size ≤ 2 ∧ ∀ (R : Type*) (table : N.Tables R) x,
        Ready coords (Pack.mk N table) (gridRoutes position input order coords table allows)
          names (fun _ => (1 : Fin q → Deck (z+1))) (f.eval x) := by
  intro N shape names
  let zero : N.Tables Unit := default
  obtain ⟨f,cost,ready⟩ := grid_constant_frames coords position input order σ zero allows fit small
  refine ⟨f,cost,?_⟩
  intro R table x
  obtain ⟨ports,orig,present,active,hole,move⟩ := ready x
  exact ⟨ports,orig,present,active,hole,move⟩

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.ShortenPublicPreBatch
section


/-!
# Assembling the actual pack-site inputs from selected motions and raw site rows

The one-hot choice is rewired by the fixed permutation of candidate numbers.
All old site and common translation wires are copied from the same raw geometry
and motion bank used by the histogram. Only the complete seed table needs
literal gates. Unoccupied old site names may contain arbitrary bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Epoch Catalog Cover Cover.AddressCircuit PublicSegments Crossing
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open scoped Classical

variable {D q : ℕ} {S : Finset (HyperbolicHost (Cube D))} {M Data : Type*} {A : Type}
variable [Fintype M] [Fintype Data]

/-- The actual producer input: one selected candidate and shift per pack,
plus the raw stable site and cable fields of the preceding geometry. -/
abbrev PreInput (M Data : Type*) (q l copies sites edges k w : ℕ) :=
  Motion M q l copies ⊕ Raw Data sites edges k w

/-- Fixed seed metadata for every reserved geometric address, including seeds
whose cable population is zero. -/
noncomputable def seedBits (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D) {l seeds : ℕ}
    (seed : A ≃ Fin seeds) (code : A → Fin pat.bins) (tile : A → Cube D → Deck l)
    (i : Fin seeds) : Fin pat.bins ⊕ ProductSlots q l → Bool :=
  Sum.elim (fun b => decide (b=code (seed.symm i))) (productWires l (tile (seed.symm i) ∘ enum))

/-- Wire interpretation of every prepared row column. No data-dependent
gather occurs at the old site rows. -/
noncomputable def preFields (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D) {d copies sites edges k w seeds : ℕ}
    (motion : M ≃ Fin pat.moves) (field : FieldBit (↥S) (Cube D) (d+2*pat.depth+2*pat.depth) → Data)
    (seed : A ≃ Fin seeds) (code : A → Fin pat.bins) (tile : A → Cube D → Deck (d+2*pat.depth))
    (x : PreInput M Data q (d+2*pat.depth) copies sites edges k w → Bool) :
    BatchPorts q pat S d copies sites seeds → Bool
  | .inl (i,.inl u) => x (.inl (i,.inl (motion.symm u)))
  | .inl (i,.inr j) => x (.inl (i,.inr j))
  | .inr (.inl (r,.inl t)) => x (.inr (.inr (.inl (r,field (.inl t)))))
  | .inr (.inl (r,.inr (i,j))) => x (.inr (.inr (.inl (r,field (.inr (enum i,j))))))
  | .inr (.inr (i,j)) => seedBits enum pat seed code tile i j

/-- Literal seed rows cost one gate per actual seed bit. Every copy bank and
every old site payload is forwarded by a wire. The same circuit accepts all
geometric branches at the chosen dimensions. -/
theorem preBatchPorts_frames (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D)
    (d copies sites edges k w : ℕ) (motion : M ≃ Fin pat.moves)
    (field : FieldBit (↥S) (Cube D) (d+2*pat.depth+2*pat.depth) → Data) {seeds : ℕ}
    (seed : A ≃ Fin seeds) (code : A → Fin pat.bins) (tile : A → Cube D → Deck (d+2*pat.depth)) :
    ∃ f : Frame (PreInput M Data q (d+2*pat.depth) copies sites edges k w) (BatchPorts q pat S d copies sites seeds),
      f.size ≤ seeds*(pat.bins+90*q*(d+2*pat.depth+1)) ∧
      ∀ x, f.eval x = preFields enum pat motion field seed code tile x := by
  let X := PreInput M Data q (d+2*pat.depth) copies sites edges k w
  let Y := Fin seeds × (Fin pat.bins ⊕ ProductSlots q (d+2*pat.depth))
  let lits (j : Y) : Expr X := .const (seedBits enum pat seed code tile j.1 j.2)
  let bank := (Frame.initial (id : X → X)).step lits
  let pin : BatchPorts q pat S d copies sites seeds → X ⊕ Y
    | .inl (i,.inl u) => .inl (.inl (i,.inl (motion.symm u)))
    | .inl (i,.inr j) => .inl (.inl (i,.inr j))
    | .inr (.inl (r,.inl t)) => .inl (.inr (.inr (.inl (r,field (.inl t)))))
    | .inr (.inl (r,.inr (i,j))) => .inl (.inr (.inr (.inl (r,field (.inr (enum i,j))))))
    | .inr (.inr j) => .inr j
  refine ⟨bank.withInput.select pin,?_,?_⟩
  · simp only [Frame.select_size,Frame.withInput_size]
    apply (Frame.step_size_le (Frame.initial id) lits 1 (fun _ => le_rfl)).trans_eq
    simp [Y,ProductSlots,StackFrame.Slots,OAI.Computability.BorderVNP.Cover.AddressCircuit.width]; ring_nf; simp
  · intro x
    funext j
    rcases j with ⟨i,u|u⟩ | ⟨r,t|⟨i,j⟩⟩ | ⟨s,j⟩ <;>
      simp only [Frame.select_eval,pin,Frame.withInput_eval_inl,Frame.withInput_eval_inr,bank,
        Frame.step_eval,lits,Expr.eval,preFields]

/-- Reading a genuine lifted site in the raw table supplies exactly the
normalized tag and modular carry used by the geometric row circuit. -/
theorem siteAtBits_lift {S : Finset (HyperbolicHost (Cube D))} {z : ℕ} (hz : 0 < z)
    (u : HyperbolicHost (Cube D)) (x : SurfaceHost (Cube D) z) (proj : productProjection z u = x)
    (hx : relativeAt z hz x ∈ S) (hu : normalize u ∈ S) :
    siteAtBits hz x hx = Sum.elim (fun t => decide (t=(⟨normalize u,hu⟩ : ↥S)))
      (fun j => deckWires z (carry u j.1 : Deck z) j.2) := by
  subst x
  cases z with
  | zero => omega
  | succ z => rfl

variable {P : Type*} {bits : P → ℕ} {K : Type*} [Field K] {m : ℕ} [NeZero D] [Fintype A]

omit [Fintype M] [Fintype Data] [Field K] [Fintype A] in
/-- At each occupied site the copied input wires are exactly its actual
selected motion, posttranslation, catalog tag and tile. At each seed the
literal bank names the geometric chart and its tile. -/
theorem preFields_reads [DecidableEq M] (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D)
    (N : Pack D P bits K) (bin : N.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    {d lev copies sites edges seeds k w : ℕ} (home : Fin sites → Fin copies)
    (g : CombiningStep.Placement (m := m) N bin perm (Cube D) (SurfaceHost (Cube D) (lev+1)))
    (a : PublicPlacement pat S N bin perm lev g) (old : N.layout.Site ↪ Fin sites) (seed : A ≃ Fin seeds)
    (motion : M ≃ Fin pat.moves) (field : FieldBit (↥S) (Cube D) (d+2*pat.depth+2*pat.depth) → Data)
    (pick : Fin copies → M) (shift : Fin copies → Cube D → Deck (d+2*pat.depth))
    (code : A → Fin pat.bins) (tile : A → Cube D → Deck (d+2*pat.depth))
    (raw : Raw Data sites edges k w → Bool) (hz : 0 < d+2*pat.depth+2*pat.depth)
    (pos : N.layout.Site → SurfaceHost (Cube D) (d+2*pat.depth+2*pat.depth))
    (valid : ∀ v, relativeAt _ hz (pos v) ∈ S) (proj : ∀ v, productProjection _ (a.oldLift v) = pos v)
    (payload : ∀ v j, raw (.inr (.inl (old v,field j))) = siteAtBits hz (pos v) (valid v) j)
    (chosen : ∀ v, motion (pick (home (old v))) = a.copyMotion v)
    (post : ∀ v i, shift (home (old v)) i = (a.oldDeck v i : Deck (d+2*pat.depth)))
    (hc : ∀ s, code s = a.code s) (ht : ∀ s i, tile s i = (a.deck s i : Deck (d+2*pat.depth))) :
    PlacementReads N bin perm enum pat S home g a old seed.toEmbedding
      (preFields enum pat motion field seed code tile (Sum.elim (motionWires enum pick shift) raw)) := by
  constructor
  · intro v
    have hp (t) := congrFun (siteAtBits_lift hz (a.oldLift v) (pos v) (proj v) (valid v) (a.oldType v)) t
    funext j
    rcases j with j | t | ⟨i,j⟩ | ⟨i,j⟩
    · change decide (motion.symm j = pick (home (old v))) = decide (j = a.copyMotion v)
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq,← chosen v,motion.symm_apply_eq]
    · exact (payload v (.inl t)).trans (hp (.inl t))
    · change deckWires _ (shift (home (old v)) (enum i)) j = _
      rw [post]
      rfl
    · exact (payload v (.inr (enum i,j))).trans (hp (.inr (enum i,j)))
  · intro s j
    rcases j with b | ⟨i,j⟩
    · change decide (b=code (seed.symm (seed s))) = decide (b=a.code s)
      rw [seed.symm_apply_apply,hc]
    · change deckWires _ (tile (seed.symm (seed s)) (enum i)) j = _
      rw [seed.symm_apply_apply,ht]
      rfl

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0350ba
section


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicSegmentBudget
section
/-!
# Sparse work bound for the public endpoint join and geometric reader

Each of the two endpoint requests per cable is paid for once. The normalized
point tag is a fixed catalog field, the quaternion tile words are linear in
the depth, and optional public payloads may add polynomially many address
bits. The gate bound stays linear in the padded site and cable capacities.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Cover.AddressCircuit Epoch Catalog PublicPopulation TeamScales Filter
open scoped Classical

/-- Exact number of wires holding a public catalogued position. -/
theorem card_fieldBit (T I : Type*) [Fintype T] [Fintype I] (l : ℕ) :
    Fintype.card (FieldBit T I l) = Fintype.card T + 90*Fintype.card I*(l+1) := by
  simp [FieldBit,StackFrame.Slots,AddressCircuit.width]
  ring

/-- The endpoint join and tag reader use linear work in the number of stored
rows up to a polynomial in the binary-field widths and congruence depth. -/
theorem readCost_polylog (A a T : ℕ) :
    ∃ C e : ℕ, ∀ V E k l data L : ℕ, 1 ≤ L → l+1 ≤ L →
      Nat.clog 2 (V+2*E)+k+data+1 ≤ L →
      300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+k+data+1)^3 + (1+E*(A*(l+1)^a+2*T+3)) ≤
        (V+E+1)*C*L^e := by
  refine ⟨600+A+2*T+4,max 3 a,?_⟩
  intro V E k l data L hL hdepth hword
  let N := V+E+1
  let p := max 3 a
  have lanes : V+2*E+1 ≤ 2*N := by dsimp [N]; omega
  have eN : E ≤ N := by dsimp [N]; omega
  have oneN : 1 ≤ N := by dsimp [N]; omega
  have one : 1 ≤ L^p := Nat.one_le_pow _ _ hL
  have hsort := Nat.mul_le_mul (Nat.mul_le_mul_left 300 lanes)
    ((Nat.pow_le_pow_left hword 3).trans (Nat.pow_le_pow_right hL (le_max_left 3 a)))
  have hrow := Nat.mul_le_mul eN (Nat.mul_le_mul_left A
    ((Nat.pow_le_pow_left hdepth a).trans (Nat.pow_le_pow_right hL (le_max_right 3 a))))
  have hpad : E*(2*T+3) ≤ N*(2*T+3)*L^p :=
    (Nat.mul_le_mul_right _ eN).trans (Nat.le_mul_of_pos_right _ one)
  have hone : 1 ≤ N*L^p := Nat.mul_pos oneN one
  change _ ≤ N*(600+A+2*T+4)*L^p
  nlinarith only [hsort,hrow,hpad,hone]

/-- The moved-row emission and full allocator histogram fit the same linear
row-volume bound as the public join. The sort term includes one query for
each legal tile and each relative bin. -/
theorem histogramCost_polylog (A a C c H b T bins : ℕ) :
    ∃ F e : ℕ, ∀ V E k d deep data tiles key w L : ℕ, 1 ≤ L → deep+1 ≤ L → d+1 ≤ L →
      Nat.clog 2 (V+2*E)+k+data+1 ≤ L →
      let v := E+tiles*bins
      let r := Nat.clog 2 bins
      Nat.clog 2 v+(r+key)+w+1 ≤ L →
      (300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+k+data+1)^3 + (1+E*(A*(deep+1)^a+2*T+3))) +
        ((1+E*(H*(d+1)^b)) + (1+E*(C*(d+1)^c) +
          (E*r*(2*bins+1)+2*(v+1)*laneCost (Nat.clog 2 v) (r+key) w))) ≤ (V+E+tiles+1)*F*L^e := by
  obtain ⟨F,e,read⟩ := readCost_polylog A a T
  let r := Nat.clog 2 bins
  let p := max (max e 3) (max b c)
  refine ⟨F+2+H+C+r*(2*bins+1)+400*(bins+1),p,?_⟩
  intro V E k d deep data tiles key w L hL hdeep hd hr v _ hw
  let N := V+E+tiles+1
  have en : E ≤ N := by dsimp [N]; omega
  have hbase : V+E+1 ≤ N := by dsimp [N]; omega
  have hn : 1 ≤ N := by dsimp [N]; omega
  have h1 := Nat.one_le_pow p L hL
  have hOne : 1 ≤ N*L^p := Nat.mul_pos hn h1
  have hpow (u : ℕ) (hu : u ≤ p) := Nat.pow_le_pow_right hL hu
  have hread := (read V E k deep data L hL hdeep hr).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_right F hbase) (hpow e (by dsimp [p]; omega)))
  have row (Q u : ℕ) (hu : u ≤ p) : E*(Q*(d+1)^u) ≤ N*Q*L^p := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul en (Nat.mul_le_mul_left Q ((Nat.pow_le_pow_left hd u).trans (hpow u hu)))
  have hH := row H b (by dsimp [p]; omega)
  have hC := row C c (by dsimp [p]; omega)
  have ht : E*r*(2*bins+1) ≤ N*(r*(2*bins+1))*L^p :=
    (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ en : E*r*(2*bins+1) ≤ N*(r*(2*bins+1))).trans
      (Nat.le_mul_of_pos_right _ h1)
  have vv : v+1 ≤ N*(bins+1) := by dsimp [v,N]; nlinarith
  have lc := (laneCost_le (Nat.clog 2 v) (r+key) w).trans
    (Nat.mul_le_mul_left 200 ((Nat.pow_le_pow_left hw 3).trans (hpow 3 (by dsimp [p]; omega))))
  have hs := Nat.mul_le_mul (Nat.mul_le_mul_left 2 vv) lc
  change _ ≤ N*(F+2+H+C+r*(2*bins+1)+400*(bins+1))*L^p
  nlinarith only [hread,hH,hC,ht,hs,hOne]

variable {D q : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
variable (enum : Fin q ≃ Cube D)

/-- A common threshold and work polynomial apply at every one of a finite
family of stages, even when the catalogs are recursively prepared. -/
theorem finite_reconstruction_cost {J : Type*} [Fintype J] (S : J → Finset (HyperbolicHost (Cube D)))
    (B : ∀ j, PreparedBins D (S j) h η) :
    ∃ cut C e : ℕ, ∀ j l (hl : 0 < l), cut ≤ l → ∀ (Data : Type*) [Fintype Data]
      (V E k w L : ℕ), V ≤ 2^k → 1 ≤ L → l+1 ≤ L →
      Nat.clog 2 (V+2*E)+k+Fintype.card Data+1 ≤ L →
      ∀ field : FieldBit (↥(S j)) (Cube D) l → Data,
      ∃ g, g.size ≤ (V+E+1)*C*L^e ∧ Reconstructs (B j) enum hl field (V := V) (E := E) (k := k) (w := w) g := by
  choose cut A a g using fun j => reconstruct_frames (B j) enum
  choose C e cost using fun j => readCost_polylog (A j) (a j) (Fintype.card (B j).types)
  refine ⟨Finset.univ.sup cut,Finset.univ.sup C,Finset.univ.sup e,?_⟩
  intro j l hl hcut Data inst V E k w L fit hL hd hw field
  obtain ⟨f,hf,sem⟩ := g j l hl ((Finset.le_sup (Finset.mem_univ j)).trans hcut) Data V E k w fit field
  exact ⟨f,hf.trans ((cost j V E k l (Fintype.card Data) L hL hd hw).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Finset.le_sup (Finset.mem_univ j)))
      (Nat.pow_le_pow_right hL (Finset.le_sup (Finset.mem_univ j))))),sem⟩

/-- The actual circuit fits the public reconstruction exponent over all teams
and epochs, under the sparse row caps and binary field widths. -/
theorem eventually_reconstruction_work {J : Type*} [Fintype J]
    (S : J → Finset (HyperbolicHost (Cube D))) (B : ∀ j, PreparedBins D (S j) h η)
    {α τ growth : ℝ} {fan : ℕ} (hα : α < 1/1000) (hτ : 0 < τ) (hτ' : τ < α/100)
    (hfan : 1 ≤ fan) (hteams : τ*Real.logb 2 fan ≤ α) (hg : 1 ≤ growth)
    (hsmall : τ*Real.logb 2 growth ≤ α/10) (u : ℕ) :
    ∃ cut : ℕ, ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A → ∀ Z : ℕ,
      ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n : ℝ)^ω) →
      ∀ j l (hl : 0 < l), cut ≤ l → ∀ (Data : Type*) [Fintype Data] (V E k w : ℕ),
        V ≤ 2^k → (V+E+1 : ℝ) ≤ A*(r*(n : ℝ)^(9/10 : ℝ))*(growth^epochs τ n * width n α) →
        l+1 ≤ Z*logWidth r n^u → Nat.clog 2 (V+2*E)+k+Fintype.card Data+1 ≤ Z*logWidth r n^u →
        ∀ field : FieldBit (↥(S j)) (Cube D) l → Data,
          ∃ g, Reconstructs (B j) enum hl field (V := V) (E := E) (k := k) (w := w) g ∧
            (epochs τ n : ℝ)*teams α τ fan n*g.size < r*(n : ℝ)^(93/100 : ℝ) := by
  obtain ⟨cut,C,e,frames⟩ := finite_reconstruction_cost enum S B
  obtain ⟨ω,hω,resources⟩ := Packing.eventually_sparse_resources hα hτ hτ' hfan hteams hg hsmall (u*e)
  refine ⟨cut,ω,hω,?_⟩
  intro A hA Z
  filter_upwards [resources 1 (by norm_num),resources (A*C*(Z:ℝ)^e) (by positivity)] with n hlocal htotal
  intro r hr hmax j l hl hcut Data inst V E k w fit hcap hd hw field
  let L := Z*logWidth r n^u
  obtain ⟨f,hs,sem⟩ := frames j l hl hcut Data V E k w L fit (by dsimp [L]; omega) hd hw field
  refine ⟨f,sem,?_⟩
  have hrw := (hlocal r hr hmax).2.1
  simp only [one_mul] at hrw
  have hvol : growth^epochs τ n*(width n α : ℝ) ≤ (n : ℝ)^(1/100 : ℝ) :=
    hrw.trans (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  have hsz : (f.size : ℝ) ≤ (V+E+1 : ℝ)*C*((Z : ℝ)*(logWidth r n : ℝ)^u)^e := by
    exact_mod_cast hs
  calc
    _ ≤ (epochs τ n : ℝ)*teams α τ fan n*((A*(r*(n : ℝ)^(9/10 : ℝ))*(n : ℝ)^(1/100 : ℝ))*C*
        ((Z : ℝ)*(logWidth r n : ℝ)^u)^e) := by
      have cap := hcap.trans (mul_le_mul_of_nonneg_left hvol (by positivity))
      gcongr
      exact hsz.trans (by gcongr)
    _ = (A*C*(Z : ℝ)^e)*(epochs τ n : ℝ)*teams α τ fan n*(r*(n : ℝ)^(9/10 : ℝ))*
        (n : ℝ)^(1/100 : ℝ)*(logWidth r n : ℝ)^(u*e) := by rw [mul_pow,←pow_mul]; ring
    _ < _ := (htotal r hr hmax).2.2

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicSegmentHistogram
section
/-!
# The exact moved histogram from the named geometric network

One public circuit reads the stable source/destination identifiers, recovers
actual shortest oriented types, applies the selected common whole-pack motions,
and returns the integer allocator population at every legal geometric seed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Cover.Frame Cover.AddressCircuit Epoch Catalog Crossing Packing PreparedBins PackMotions
open PublicPopulation Hecke
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D q n copies V E k w : ℕ} {Data M : Type*} [Fintype Data] [Fintype M] [DecidableEq M]
variable {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
variable (enum : Fin q ≃ Cube D) (perm : M → Equiv.Perm (Cube D))
variable (word : M → ProductSample (lattice 1) elliptic (Cube D) n)

private noncomputable def withMotion {l : ℕ}
    (g : Frame (Raw Data V E k w) (Classified Data (↥B.types) V E k w)) :
    Frame (Motion M q l copies ⊕ Raw Data V E k w)
      (Motion M q l copies ⊕ Classified Data (↥B.types) V E k w) :=
  parallelFrame (Frame.initial Sum.inl) (g.subst (Frame.initial Sum.inr))

omit [DecidableEq M] in
private theorem withMotion_eval {l : ℕ} (g : Frame (Raw Data V E k w) (Classified Data (↥B.types) V E k w))
    (b : Motion M q l copies → Bool) (x : Raw Data V E k w → Bool) :
    (withMotion B g).eval (Sum.elim b x) = Sum.elim b (g.eval x) := by
  have get : (Frame.initial (Sum.inr : Raw Data V E k w → Motion M q l copies ⊕ Raw Data V E k w)).eval
      (Sum.elim b x) = x := funext fun _ => by simp
  funext j
  cases j <;> simp [withMotion,Frame.subst_eval,get]

/-- Physical meaning of the live fields, moved bin addresses and bin counts
emitted by a stage. The joint lifts are chosen before the pack motion bank. -/
def HistogramRows {d : ℕ} (hd : 1 ≤ d)
    (field : FieldBit (↥S) (Cube D) (d+2*n+2*n) → Data) (home : Fin E → Fin copies)
    (f : Frame (Motion M q (d+2*n) copies ⊕ Raw Data V E k w)
      (Classified Data (↥B.types) V E k w ⊕
        ((Fin E × (ProductSlots q (d+2*n) ⊕ B.Bin)) ⊕ (((Cube D → Deck (d+2*n)) × B.Bin) × Fin w)))) : Prop :=
  ∀ {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
    (valid : ∀ i v, relativeAt _ (by omega) (sites i v) ∈ S)
    (charged : ∀ i, (input i).layout.Edge → Bool)
    (site : (parallelPacks input).layout.Site ↪ Fin V) (rows : (parallelPacks input).layout.Edge ↪ Fin E)
    (dummy : Fin E → (parallelPacks input).layout.Site) (x : Raw Data V E k w → Bool),
    (∀ e, home (rows e) = e.1) →
    PublicEndpoints.Represents (parallelPacks input).layout site rows dummy (x ∘ Sum.inr) →
    (∀ (v : (parallelPacks input).layout.Site) j, x (.inr (.inl (site v,field j))) =
      siteAtBits (by omega) (sites v.1 v.2) (valid _ _) j) →
    (∀ e : (parallelPacks input).layout.Edge, x (.inl (rows e)) = charged e.1 e.2) →
    (∀ i e, charged i e = true → dist (sites i ((input i).layout.src e))
      (sites i ((input i).layout.dst e)) ≤ 2*h) →
    let active := positiveMask input sites charged
    ∃ L : Labels B input active sites, ∀ (pick : Fin copies → M)
      (shift : Fin copies → Cube D → Deck (d+2*n)),
      let bin := jointTags B perm word input active sites L pick shift
      let run := f.eval (Sum.elim (motionWires enum pick shift) x)
      PhysicalReads B enum (by omega) field input active sites L rows (run ∘ Sum.inl) ∧
      (∀ cable : Active input active, ∃ v, bin ⟨cable.1,cable.2.val⟩ = some v ∧
        ∀ j, run (.inr (.inl (rows ⟨cable.1,cable.2.val⟩,j))) = PublicMovedBin.binWires B enum v j) ∧
      ((∀ z, SeedIntervals.count (parallelPacks input).layout bin z < 2^w) → ∀ z,
        ParseBatchSort.value (fun j => run (.inr (.inr (z,j)))) =
          SeedIntervals.count (parallelPacks input).layout bin z)

set_option maxHeartbeats 1200000 in
/-- Exact aggregate of selected bins, starting with the two actual endpoint IDs
and the site table rather than precomputed cable labels or bin populations. -/
theorem rawHistogram_frames :
    ∃ cut A a C c H b : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d), cut ≤ d+2*n+2*n →
      ∀ (Data : Type*) [Fintype Data] (V E k w copies : ℕ) (_ : V ≤ 2^k)
        (field : FieldBit (↥S) (Cube D) (d+2*n+2*n) → Data) (home : Fin E → Fin copies),
      ∃ f : Frame (Motion M q (d+2*n) copies ⊕ Raw Data V E k w)
        (Classified Data (↥B.types) V E k w ⊕
          ((Fin E × (ProductSlots q (d+2*n) ⊕ B.Bin)) ⊕ (((Cube D → Deck (d+2*n)) × B.Bin) × Fin w))),
        (let v := E + Fintype.card (Cube D → Deck (d+2*n))*Fintype.card B.Bin
         let r := Nat.clog 2 (Fintype.card B.Bin)
         f.size ≤ (300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+k+Fintype.card Data+1)^3 +
           (1+E*(A*(d+2*n+2*n+1)^a+2*Fintype.card B.types+3))) +
           ((1+E*(H*(d+1)^b))+(1+E*(C*(d+1)^c)+(E*r*(2*Fintype.card B.Bin+1)+
             2*(v+1)*laneCost (Nat.clog 2 v) (r+keyWidth q (d+2*n)) w)))) ∧
        HistogramRows B enum perm word hd field home f := by
  obtain ⟨cut,A,a,geom⟩ := reconstruct_frames B enum
  -- A single gate polynomial serves every input wire set and every padded row count.
  obtain ⟨C,c,moves⟩ := joint_frames B enum perm word
  obtain ⟨H,b,placed⟩ := jointRows_frames B enum perm word
  refine ⟨cut,A,a,C,c,H,b,?_⟩
  intro d hd hcut Data inst V E k w copies fit field home
  obtain ⟨g,gs,rg⟩ := geom _ (by omega) hcut Data V E k w fit field
  let pins := jointPins (V := V) (k := k) (w := w) B enum home field (M := M)
  obtain ⟨hist,hs,hm⟩ := moves d hd w copies pins
  obtain ⟨emit,em,he⟩ := placed d hd w copies pins
  let out := parallelFrame (Frame.initial Sum.inr) (parallelFrame emit hist)
  refine ⟨out.subst (withMotion B g),?_,?_⟩
  · simp only [out,Frame.subst_size,withMotion,parallelFrame_size,Frame.initial_size,zero_add]
    exact Nat.add_le_add gs (by simpa only [Fintype.card_fin] using Nat.add_le_add em hs)
  · intro P bits K input sites valid charged site rows dummy x owner names data mask short active
    obtain ⟨L,read⟩ := rg input sites valid charged site rows dummy x names data mask short
    refine ⟨L,?_⟩
    intro pick shift bin run
    let y := Sum.elim (motionWires enum pick shift) (g.eval x)
    have reads := jointReads_of_physical B enum home field input active sites L rows owner (g.eval x) hd read pick shift
    have state : run ∘ Sum.inl = g.eval x := by
      funext j
      simp [run,out,Frame.subst_eval,withMotion_eval]
    refine ⟨state.symm ▸ read,?_,?_⟩
    · intro cable
      obtain ⟨v,hv,encoded⟩ := he input active sites L rows pick shift y reads cable
      exact ⟨v,hv,fun j => by
        simpa only [run,Frame.subst_eval,withMotion_eval,out,parallelFrame_eval_inr,parallelFrame_eval_inl,y]
          using encoded j⟩
    · intro fits z
      have histOK := hm input active sites L rows pick shift y reads fits z
      simpa only [run,out,Frame.subst_eval,withMotion_eval,parallelFrame_eval_inr,y] using histOK

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicPaddedWords
section
/-!
# Public identifier and count widths for stable shortening rectangles

Expanded local records bound the total cable-bit population, including inactive
cables. A single binary word can hold every stable row identifier and every
possible multiplied seed count. The bit length is logarithmic in the processor
parameters throughout the complete public history.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open Cover Epoch Crossing TeamScales Filter Finset
open scoped Classical

/-- Summed expanded records pay for every bit of every old cable, including
cables which are presently uncharged. -/
theorem totalWidth_le_records {D : ℕ} {P T : Type*} [Fintype P] [Fintype T]
    {bits : P → ℕ} (N : Network D P bits) (tile : N.Site → T) (prior payload : N.Site → ℕ)
    (cap : ℕ) (hc : ∀ t, localRecords N true prior payload (fun v => tile v=t) ≤ cap) :
    (∑ e, N.width e) ≤ Fintype.card T * cap := by
  have all := localRecords_near N true prior payload tile Finset.univ
  simp only [Finset.mem_univ] at all
  have widths : (∑ e, N.width e) ≤ localRecords N true prior payload (fun _ => True) := by
    simp only [localRecords,testedWidth,recordCost,↓reduceIte]
    have here := Finset.sum_le_sum (s := Finset.univ) fun e _ => Nat.le_add_left (N.width e) 1
    omega
  exact widths.trans (all.le.trans (by simpa using Finset.sum_le_sum (s := Finset.univ) fun t _ => hc t))

/-- Word width sufficient for both stable endpoint/edge pointers and the
entire multiplied seed pool. -/
def wordSize (sites edges multiplier tiles expanded : ℕ) :=
  Nat.clog 2 (1+sites+edges+multiplier*(tiles*expanded))

theorem wordSize_fits (sites edges multiplier tiles expanded : ℕ) :
    sites ≤ 2^wordSize sites edges multiplier tiles expanded ∧
      edges ≤ 2^wordSize sites edges multiplier tiles expanded ∧
      multiplier*(tiles*expanded) < 2^wordSize sites edges multiplier tiles expanded := by
  have h := Nat.le_pow_clog (by decide : 1<2) (1+sites+edges+multiplier*(tiles*expanded))
  unfold wordSize
  omega

/-- The ordinary address logarithm of §7 equals the binary ceiling logarithm. -/
theorem public_logWidth (n r : ℕ) : logWidth r n = Nat.clog 2 (2*n*r) := by
  unfold logWidth
  rw [← Real.natCeil_logb_natCast]
  norm_cast

/-- With at most a fixed polynomial in the physical length and team size
worth of bits and names, the chosen word width is an explicit constant
multiple of the paper's ordinary address logarithm. -/
theorem wordSize_le_logWidth {n r sites edges multiplier tiles expanded : ℕ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hptr : sites+edges+1 ≤ 2*n*r)
    (htiles : tiles ≤ n*r) (hbits : expanded ≤ n) (hm : multiplier ≤ n) :
    wordSize sites edges multiplier tiles expanded ≤ 3*logWidth r n := by
  let U := 2*n*r
  have tilesU : tiles ≤ U := htiles.trans (by dsimp [U]; nlinarith)
  have hb : multiplier*(tiles*expanded) ≤ n*(U*n) := Nat.mul_le_mul hm (Nat.mul_le_mul tilesU hbits)
  have sup : 1+sites+edges+multiplier*(tiles*expanded) ≤ U^3 := by
    have un : 2*n ≤ U := by dsimp [U]; exact Nat.le_mul_of_pos_right _ hr
    have square : n*n + 1 ≤ U*U := by nlinarith [Nat.mul_le_mul un un]
    have use := Nat.mul_le_mul_left U square
    change sites+edges+1 ≤ U at hptr
    nlinarith only [hptr,hb,use]
  rw [public_logWidth]
  apply Nat.clog_le_of_le_pow
  change _ ≤ 2^(3*Nat.clog 2 U)
  rw [mul_comm 3 _,pow_mul]
  exact sup.trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) U) 3)

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The exact static rectangle cap throughout the history, in the form used
by the sparse compiler. Its multiplier includes the K children of every node. -/
theorem joinedRows_real_bound {fan : ℕ} (hf : 1 ≤ fan) (rounds extra V bins : ℕ)
    (seeds : ℕ → ℕ → ℕ) (hs : ∀ t j, seeds t j ≤ V*bins) (initial : Shape) {t T j : ℕ}
    (ht : t<T) (hj : j<rounds) (A : ℝ) (ha : 0 ≤ A) {n r : ℕ}
    (hinit : (initial.volume V : ℝ) ≤ A*(r*(n : ℝ)^(9/10 : ℝ))) {α : ℝ} (hw : 1 ≤ width n α) :
    let old := epochRows e fan rounds extra seeds initial t
    let rows := (combineRows e fan (seeds t) (old.subdivide extra) j).parallel fan
    (rows.volume V : ℝ) ≤ A*(r*(n : ℝ)^(9/10 : ℝ))*
      ((epochFactor e fan rounds extra bins : ℝ)^T * width n α) := by
  intro old rows
  have h : (rows.volume V : ℝ) ≤ (epochFactor e fan rounds extra bins : ℝ)^T * initial.volume V := by
    exact_mod_cast joinedRows_le e hf rounds extra V bins seeds hs initial ht hj
  apply h.trans
  have hW : 1 ≤ (width n α : ℝ) := by exact_mod_cast hw
  calc
    _ ≤ (epochFactor e fan rounds extra bins : ℝ)^T * (A*(r*(n : ℝ)^(9/10 : ℝ))) := by gcongr
    _ ≤ _ := by
      let vol := A*(r*(n : ℝ)^(9/10 : ℝ))
      let G := (epochFactor e fan rounds extra bins : ℝ)^T
      change G*vol ≤ vol*(G*(width n α : ℝ))
      calc
        G*vol ≤ (G*vol)*(width n α : ℝ) := le_mul_of_one_le_right (by dsimp [G,vol]; positivity) hW
        _ = _ := by ring

/-- For all large lengths and all team sizes, the true static row-name range
is at most the ordinary processor address range. The fixed extra constant
for the initial grid is absorbed before any team size is selected. -/
theorem eventually_row_names {fan : ℕ} (hf : 1 ≤ fan) (rounds extra bins : ℕ)
    {α τ : ℝ} (hα : α < 1/1000) (hτ : 0 ≤ τ)
    (hg : τ * Real.logb 2 (epochFactor e fan rounds extra bins) ≤ α/10) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, ∀ (V : ℕ) (seeds : ℕ → ℕ → ℕ) (initial : Shape),
      (∀ t j, seeds t j ≤ V*bins) →
      (initial.volume V : ℝ) ≤ A*(r*(n : ℝ)^(9/10 : ℝ)) →
      ∀ t < epochs τ n, ∀ j < rounds,
        let old := epochRows e fan rounds extra seeds initial t
        let rows := (combineRows e fan (seeds t) (old.subdivide extra) j).parallel fan
        rows.volume V ≤ r*n := by
  let G := epochFactor e fan rounds extra bins
  have tend := (tendsto_rpow_atTop (show 0 < (1/20:ℝ) by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1,tend.eventually_ge_atTop A] with n hn hA
  intro r V seeds initial hs hi t ht j hj old rows
  have cap : (rows.volume V : ℝ) ≤ (G : ℝ)^epochs τ n * initial.volume V := by
    exact_mod_cast joinedRows_le e hf rounds extra V bins seeds hs initial ht hj
  have hG := epoch_growth_le (by exact_mod_cast epochFactor_pos e hf rounds extra bins : 1 ≤ (G : ℝ)) hn hτ hg
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn'
  have he : (n : ℝ)^(α/10) ≤ (n : ℝ)^(1/20 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn' (by linarith)
  change A ≤ (n : ℝ)^(1/20 : ℝ) at hA
  have hcap := cap.trans (mul_le_mul (hG.trans he) hi (by positivity) (by positivity))
  have final : (rows.volume V : ℝ) ≤ (r : ℝ)*n := by
    apply hcap.trans
    calc
      _ ≤ (n : ℝ)^(1/20 : ℝ)*((n : ℝ)^(1/20 : ℝ)*(r*(n : ℝ)^(9/10 : ℝ))) := by gcongr
      _ = _ := by
        rw [show (n : ℝ)^(1/20 : ℝ)*((n : ℝ)^(1/20 : ℝ)*(r*(n : ℝ)^(9/10 : ℝ))) =
          r*((n : ℝ)^(1/20 : ℝ)*(n : ℝ)^(1/20 : ℝ)*(n : ℝ)^(9/10 : ℝ)) by ring,
          ←Real.rpow_add hn0,←Real.rpow_add hn0]
        norm_num
  exact_mod_cast final

end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicSegmentRoundWork
section
/-!
# Work of the finite sequence of public shortening rounds

The joint congruence threshold and gate polynomial are taken before the
level, the number of copies, and the profile-dependent public arrays. The
number of sites, cables, and tiles is the only linear factor. This includes
both the allocator's actual integer histogram and every moved cable address.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Cover.Frame Cover.AddressCircuit Epoch Catalog Hecke TeamScales Filter

variable {J : Type*} [Fintype J] {D q : ℕ} {h η : ℝ} (enum : Fin q ≃ Cube D)
variable (S : J → Finset (HyperbolicHost (Cube D))) (B : ∀ j, PreparedBins D (S j) h η)
variable {M : J → Type*} [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)]
variable (nWord : J → ℕ) (perm : ∀ j, M j → Equiv.Perm (Cube D))
variable (word : ∀ j, M j → ProductSample (lattice 1) elliptic (Cube D) (nWord j))

/-- Joint polynomial gate bound for any finite sequence of prepared catalogs. -/
theorem finite_histogram_frames :
    ∃ cut F p : ℕ, ∀ j (d : ℕ) (hd : 1 ≤ d), let l := d+2*nWord j
      let deep := l+2*nWord j
      let tiles := Fintype.card (Cube D → Deck l)
      let bins := Fintype.card (B j).Bin
      cut ≤ deep → ∀ (Data : Type*) [Fintype Data] (V E k w copies L : ℕ), V ≤ 2^k →
        1 ≤ L → deep+1 ≤ L → Nat.clog 2 (V+2*E)+k+Fintype.card Data+1 ≤ L →
        Nat.clog 2 (E+tiles*bins)+(Nat.clog 2 bins+keyWidth q l)+w+1 ≤ L →
        ∀ (field : FieldBit (↥(S j)) (Cube D) deep → Data) (home : Fin E → Fin copies),
        ∃ f, f.size ≤ (V+E+tiles+1)*F*L^p ∧
          HistogramRows (B j) enum (perm j) (word j) hd field home (V := V) (k := k) (w := w) f := by
  classical
  choose cut A a C c H b run using fun j => rawHistogram_frames (B j) enum (perm j) (word j)
  choose F p cost using fun j => histogramCost_polylog (A j) (a j) (C j) (c j) (H j) (b j)
    (Fintype.card (B j).types) (Fintype.card (B j).Bin)
  refine ⟨Finset.univ.sup cut,Finset.univ.sup F,Finset.univ.sup p,?_⟩
  intro j d hd l deep tiles bins hcut Data inst V E k w copies L fit hL hdeep hr hw field home
  obtain ⟨f,hf,sem⟩ := run j d hd ((Finset.le_sup (Finset.mem_univ j)).trans hcut)
    Data V E k w copies fit field home
  have hdl : d+1 ≤ L := (show d+1 ≤ deep+1 by dsimp [deep,l]; omega).trans hdeep
  have hs := cost j V E k d deep (Fintype.card Data) tiles (keyWidth q l) w L hL hdeep hdl hr hw
  refine ⟨f,hf.trans (hs.trans ?_),sem⟩
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Finset.le_sup (Finset.mem_univ j)))
    (Nat.pow_le_pow_right hL (Finset.le_sup (Finset.mem_univ j)))

/-- The public gate count, including epochs and teams, fits the exponent
of Proposition 7.2 under the physical descriptor, tile and word caps. -/
theorem eventually_histogram_work {α τ growth : ℝ} {fan : ℕ} (hα : α < 1/1000)
    (hτ : 0 < τ) (hτ' : τ < α/100) (hfan : 1 ≤ fan) (hteams : τ*Real.logb 2 fan ≤ α)
    (hg : 1 ≤ growth) (hsmall : τ*Real.logb 2 growth ≤ α/10) (u : ℕ) :
    ∃ cut : ℕ, ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A → ∀ Z : ℕ,
      ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n : ℝ)^ω) →
      ∀ j (d : ℕ) (hd : 1 ≤ d), let l := d+2*nWord j
        let deep := l+2*nWord j
        let tiles := Fintype.card (Cube D → Deck l)
        let bins := Fintype.card (B j).Bin
        let L := Z*logWidth r n^u
        cut ≤ deep → ∀ (Data : Type*) [Fintype Data] (V E k w copies : ℕ), V ≤ 2^k →
          (V+E+tiles+1 : ℝ) ≤ A*(r*(n : ℝ)^(9/10 : ℝ))*(growth^epochs τ n * TeamScales.width n α) →
          deep+1 ≤ L → Nat.clog 2 (V+2*E)+k+Fintype.card Data+1 ≤ L →
          Nat.clog 2 (E+tiles*bins)+(Nat.clog 2 bins+keyWidth q l)+w+1 ≤ L →
          ∀ (field : FieldBit (↥(S j)) (Cube D) deep → Data) (home : Fin E → Fin copies),
            ∃ f, HistogramRows (B j) enum (perm j) (word j) hd field home (V := V) (k := k) (w := w) f ∧
              (epochs τ n : ℝ)*teams α τ fan n*f.size < r*(n : ℝ)^(93/100 : ℝ) := by
  obtain ⟨cut,F,p,rows⟩ := finite_histogram_frames enum S B nWord perm word
  obtain ⟨ω,hω,resources⟩ := Packing.eventually_sparse_resources hα hτ hτ' hfan hteams hg hsmall (u*p)
  refine ⟨cut,ω,hω,?_⟩
  intro A hA Z
  filter_upwards [resources 1 (by norm_num), resources (A*F*(Z:ℝ)^p) (by positivity)] with n localCap budget
  intro r hr hmax j d hd l deep tiles bins L hcut Data inst V E k w copies fit hcap hdeep hrw hsw field home
  obtain ⟨f,hs,sem⟩ := rows j d hd hcut Data V E k w copies L fit (by omega) hdeep hrw hsw field home
  refine ⟨f,sem,?_⟩
  have hc := (localCap r hr hmax).2.1
  simp only [one_mul] at hc
  have vol : growth^epochs τ n*(TeamScales.width n α : ℝ) ≤ (n : ℝ)^(1/100 : ℝ) :=
    hc.trans (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  have size : (f.size : ℝ) ≤ (V+E+tiles+1 : ℝ)*F*((Z : ℝ)*(logWidth r n : ℝ)^u)^p := by
    exact_mod_cast hs
  calc
    _ ≤ (epochs τ n : ℝ)*teams α τ fan n*((A*(r*(n : ℝ)^(9/10 : ℝ))*(n : ℝ)^(1/100 : ℝ))*F*
        ((Z : ℝ)*(logWidth r n : ℝ)^u)^p) := by
      have cap := hcap.trans (mul_le_mul_of_nonneg_left vol (by positivity))
      gcongr
      exact size.trans (by gcongr)
    _ = (A*F*(Z : ℝ)^p)*(epochs τ n : ℝ)*teams α τ fan n*(r*(n : ℝ)^(9/10 : ℝ))*
        (n : ℝ)^(1/100 : ℝ)*(logWidth r n : ℝ)^(u*p) := by rw [mul_pow,←pow_mul]; ring
    _ < _ := (budget r hr hmax).2.2

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.ShortenPublicPreBatchSample
section


/-!
# Site reconstruction for the same selected geometric sample as the histogram

Use the actual permutation and Hecke words to index the finite pattern. The
forward deck translation multiplies all sites in that copy, and the seed
array enumerates the genuine product tile and relative chart bin. The site
table only reads occupied old slots.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Cover Cover.Frame Cover.AddressCircuit Hecke Epoch Catalog Framed Crossing CombiningStep Packing PackMotions
open PreparedBins PublicSegments
open scoped Classical

variable {D n m q copies d lev : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
variable (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
variable {M : Type} [DecidableEq M] (index : M ≃ PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)

/-- Relative site pattern used by this prepared segment catalog. -/
noncomputable abbrev sitePattern := publicPattern (fun t : B.types => t.val.radius) B.chart n

/-- The finite selector's candidate index in the site's canonical motion ordering. -/
noncomputable def candidateIndex : M ≃ Fin (sitePattern (n := n) B).moves :=
  index.trans (publicMoveCode (fun t : B.types => t.val.radius) B.chart n)

/-- Reading the selected candidate from the whole-pack sample uses the selector's own ordering. -/
noncomputable def sampledChoice {l : ℕ} (s : PackSample (lattice 1) elliptic (Cube D) l n) : M :=
  index.symm (s.1,s.2.1)

/-- Reindexing a quotient name changes only the expression for its integer depth. -/
def deckCast {a b : ℕ} (h : a=b) (x : Deck a) : Deck b := h ▸ x

private theorem deckCast_out {a b : ℕ} (h : a=b) (x : Deck a) :
    deckCast h x = (x.out : Deck b) := by
  cases h
  exact (QuotientGroup.out_eq' x).symm

private theorem projection_cast {I : Type} {a b : ℕ} (h : a=b) (x : HyperbolicHost I) :
    productProjection b x = levelCast h (productProjection a x) := by cases h; rfl

variable [NeZero D] {P : Type} {bits : P → ℕ} {K : Type*}
variable (input : Fin copies → Pack D P bits K)
variable (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (lev+1+2*n))
variable (active : ∀ i, (input i).layout.Edge → Bool) (L : Labels B input active sites)
variable (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) (lev+1) n)

set_option maxHeartbeats 1200000 in
/-- Site rows and histogram rows use the same labels and the same whole-pack
sample. Starting with only the actual raw site fields and selected motions,
the compiled preparation satisfies every occupied site and seed read of the
physical combining step. -/
theorem sampled_preFields_reads {V E k w seeds : ℕ} {Data : Type*} (hd : 1 ≤ d)
    (level : lev+1=d+2*n) (home : Fin V → Fin copies) (old : (parallelPacks input).layout.Site ↪ Fin V)
    (owner : ∀ v, home (old v) = v.1)
    (seed : ((Cube D → Deck (lev+1)) × B.Bin) ≃ Fin seeds)
    (field : FieldBit (↥S) (Cube D) (d+2*n+2*n) → Data) (raw : Raw Data V E k w → Bool)
    (lifts : ∀ i, (input i).layout.Site → HyperbolicHost (Cube D))
    (hlifts : ∀ i v, productProjection (lev+1+2*n) (lifts i v) = sites i v)
    (hmem : ∀ i v, normalize (lifts i v) ∈ S)
    (valid : ∀ (v : (parallelPacks input).layout.Site), relativeAt (d+2*n+2*n) (by omega)
      (levelCast (congrArg (·+2*n) level) (sites v.1 v.2)) ∈ S)
    (payload : ∀ (v : (parallelPacks input).layout.Site) j, raw (.inr (.inl (old v,field j))) =
      siteAtBits (by omega) (levelCast (congrArg (·+2*n) level) (sites v.1 v.2)) (valid v) j)
    (g : Placement (m := m) (parallelPacks input) (jointBin input (B.tag input active L.kind L.lift) ω)
      (CanonicalPlacement.perm (fun t : B.types => t.val.radius) B.chart) (Cube D) (SurfaceHost (Cube D) (lev+1)))
    (hold : g.old = movedOld input ω sites)
    (hchart : g.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart)
    (hproject : g.project = fun a => tileProject a.1) :
    let radius := fun t : B.types => t.val.radius
    let bin := jointBin input (B.tag input active L.kind L.lift) ω
    let perm := CanonicalPlacement.perm radius B.chart
    let pub := publicPlacementForBin radius B.chart input sites ω bin S lifts hlifts hmem g hold hchart hproject
    let choices := fun i => sampledChoice index (ω i)
    let shifts := fun i j => deckCast level ((ω i).2.2 j)
    let x := Sum.elim (motionWires enum choices shifts) raw
    PlacementReads (parallelPacks input) bin perm enum (sitePattern B) S home g pub old seed.toEmbedding
      (preFields enum (sitePattern B) (candidateIndex B index) field seed (seedCode radius B.chart n)
        (fun a i => deckCast level (a.1 i)) x) := by
  intro radius bin perm pub choices shifts x
  have lift (v : (parallelPacks input).layout.Site) : productProjection (d+2*n+2*n) (lifts v.1 v.2) =
      levelCast (congrArg (·+2*n) level) (sites v.1 v.2) := by
    rw [← hlifts v.1 v.2]
    exact projection_cast _ _
  apply preFields_reads enum (sitePattern B) (parallelPacks input) bin perm home g pub old seed
    (candidateIndex B index) field choices shifts _ _ raw (by change 0 < d+2*n+2*n; omega)
    (fun v => levelCast (congrArg (·+2*n) level) (sites v.1 v.2)) valid lift payload
  · intro v
    rw [owner]
    exact congrArg (publicMoveCode radius B.chart n) (index.apply_symm_apply ((ω v.1).1,(ω v.1).2.1))
  · intro v i
    rw [owner]
    exact deckCast_out level ((ω v.1).2.2 i)
  · intro s; rfl
  · intro s i
    exact deckCast_out level (s.1 i)

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedHistoryRectangles
section


/-! # Charging nested Boolean epochs at their real sparse site and cable rectangles -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Crossing Shortening.PublicCapacity Shortening.Adaptive Packing TeamScales Filter VPVNP.VerifierNetwork

variable {D m k b : ℕ} {K : Type*} [Field K] (paid : PaidIdentity K D m)

/-- The measured per-row work of a public node on its actual site/cable rectangle. -/
def rowWork (C V L exp : ℕ) (s : Shape) : ℕ := C * s.volume V * L^exp

/-- The actual gate and count-field bounds on the bottom, both boundaries of every
epoch, and every combined child tuple. They use the specified seed numbers at
each level and include the raw joined children in the inner node's rectangle. -/
structure RectangleWork {T : ℕ} {σ : Type} [Fintype σ] {O : ℕ → Type} {W G : ℕ → ℕ → Type}
    [∀ t, Fintype (O t)] [∀ t j, Fintype (W t j)] [∀ t j, Fintype (G t j)]
    (extra V L C exp : ℕ) (seeds : ℕ → ℕ → ℕ) (init : Shape) (f : Frame σ (O 0))
    (inner : ∀ t, t<T → Steps k b (W t) (G t))
    (pre : ∀ t, t<T → Frame (Fin (k^b) × O t) (Fin (k^b) × W t 0))
    (post : ∀ t, t<T → Frame ((Fin (k^b) × O t) ⊕ W t b) (O (t+1))) : Prop where
  /-- Fixed bottom bundle geometry. -/
  leaf : f.size+1 ≤ rowWork C V L exp init
  /-- Input subdivision reads this epoch's original site pack. -/
  start : ∀ t ht, (pre t ht).size ≤ rowWork C V L exp (epochRows paid k b extra seeds init t)
  /-- The seam motion uses the final sewn directory at this epoch. -/
  finish : ∀ t ht, (post t ht).size ≤ rowWork C V L exp (epochRows paid k b extra seeds init (t+1))
  /-- The actual gate count and literal count-field size of every internal round. -/
  round : ∀ t (ht : t<T) j (hj : j<b),
    let old := epochRows paid k b extra seeds init t
    let sub := (combineRows paid k (seeds t) (old.subdivide extra) j).parallel k
    (inner t ht j hj).size + (2*k+4) ≤ rowWork C V L exp sub ∧ Fintype.card (G t j) ≤ rowWork C V L exp sub

set_option maxHeartbeats 900000 in
/-- The entire realized rectangular epoch traversal, including its actual guess bank,
fits below exponent 0.92. The only size assumptions refer to individual public frames
and fields on the actual rectangles. The factor for reserved seeds and bands follows
from the concrete allocation recurrence. -/
theorem eventually_rectangular_history_92 {α τ : ℝ} (extra bins C exp Q : ℕ)
    (hα : α < 1/1000) (hτ : 0<τ) (hτ' : τ<α/100) (hk : 0<k)
    (hteams : τ*Real.logb 2 (k^b : ℕ) ≤ α)
    (growth : τ*Real.logb 2 (Shortening.PublicCapacity.epochFactor paid k b extra bins) ≤ α/10) :
    ∃ ω : ℝ, 0<ω ∧ ∀ A : ℝ, 0≤A → ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ) ≤ 2^((n:ℝ)^ω) →
      let T := epochs τ n
      ∀ (V : ℕ) (seeds : ℕ → ℕ → ℕ) (init : Shape),
        (∀ t j, seeds t j ≤ V*bins) → (init.volume V:ℝ) ≤ A*(r*(n:ℝ)^(9/10:ℝ)) →
      ∀ (σ : Type) [Fintype σ] (O : ℕ → Type) (W G : ℕ → ℕ → Type)
        [∀ t, Fintype (O t)] [∀ t j, Fintype (W t j)] [∀ t j, Fintype (G t j)]
        (f : Frame σ (O 0)) (inner : ∀ t, t<T → Steps k b (W t) (G t))
        (pre : ∀ t, t<T → Frame (Fin (k^b) × O t) (Fin (k^b) × W t 0))
        (post : ∀ t, t<T → Frame ((Fin (k^b) × O t) ⊕ W t b) (O (t+1))),
        RectangleWork paid extra V (logWidth r n) C exp seeds init f inner pre post →
        ((Q*(compile (nestedSteps inner pre post) T le_rfl (repeatLeaf (k^b) f T)).size +
          Fintype.card (Slot (k^b) (fun t => Slot k (G t) b) T) : ℕ) : ℝ) < r*(n:ℝ)^(92/100:ℝ) := by
  let g := Shortening.PublicCapacity.epochFactor paid k b extra bins
  have hg : 1≤g := epochFactor_pos paid hk b extra bins
  obtain ⟨ω,hω,work⟩ := eventually_nested_history_92 b exp Q hα hτ hτ' hk hteams
    (by exact_mod_cast hg : 1≤(g:ℝ)) growth
  refine ⟨ω,hω,fun A hA => ?_⟩
  filter_upwards [work (C*A) (by positivity), eventually_ge_atTop 1] with n hwork hn
  intro r hr hr' T V seeds init hseeds hinit σ _ O W G _ _ _ f inner pre post measured
  let L := logWidth r n
  let vol := g^T * init.volume V
  let M := C*vol*L^exp
  have hboundary (t : ℕ) (ht : t≤T) : (epochRows paid k b extra seeds init t).volume V ≤ vol :=
    (epochRows_le paid hk b extra V bins seeds hseeds init t).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hg ht))
  have hrow {s : Shape} (cap : s.volume V ≤ vol) : rowWork C V L exp s ≤ M :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cap)
  have hw : (1:ℝ) ≤ width n α := by
    have hα0 : 0≤α := by linarith
    have hnat : 1 ≤ width n α := Nat.le_floor (by simpa using Real.one_le_rpow (by exact_mod_cast hn : 1≤(n:ℝ)) hα0)
    exact_mod_cast hnat
  have cap : (M:ℝ) ≤ C*A*(r*(n:ℝ)^(9/10:ℝ))*((g:ℝ)^T*width n α)*(logWidth r n:ℝ)^exp := by
    dsimp [M,vol,L]
    push_cast
    calc
      _ ≤ (C:ℝ)*((g:ℝ)^T*(A*(r*(n:ℝ)^(9/10:ℝ))))*(logWidth r n:ℝ)^exp := by gcongr
      _ ≤ (C:ℝ)*((g:ℝ)^T*(A*(r*(n:ℝ)^(9/10:ℝ))))*(width n α:ℝ)*(logWidth r n:ℝ)^exp := by
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hw) (by positivity)
      _ = _ := by ring
  apply hwork r hr hr' M cap σ O W G f inner pre post
  · exact measured.leaf.trans (hrow (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega : 0<g))))
  · intro t ht
    exact ⟨(measured.start t ht).trans (hrow (hboundary t ht.le)),
      (measured.finish t ht).trans (hrow (hboundary (t+1) ht))⟩
  · intro t ht j hj
    exact (measured.round t ht j hj).1.trans (hrow (joinedRows_le paid hk b extra V bins seeds hseeds init ht hj))
  · intro t ht j hj
    exact (measured.round t ht j hj).2.trans (hrow (joinedRows_le paid hk b extra V bins seeds hseeds init ht hj))

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0362
section


-- SOURCE OAI.Computability.BorderVNP.CoverDeckPackState
section
/-!
# Updating both public banks after a deterministic pack motion

The finite candidate and its deck translation are chosen once. A sparse
batched read computes the translated counts and adds them to the prior
bank. The updated mean numerators use the same candidate distribution at
every level. Both banks can feed the following pack directly.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open PackedDeckCandidate
open VPVNP.VerifierNetwork (Frame)

/-- Stored physical counts and mean numerators between successive packs. -/
abbrev PriorPins (B : Type*) (q l w : ℕ) := (B × (Fin q → Deck l) × Fin w) ⊕ (B × Fin w)

/-- The motion-selection ports and the newly accumulated physical counts. -/
abbrev BankStatePins (B : Type*) (q l m w : ℕ) :=
  SelectionPins B q l m w ⊕ (B × (Fin q → Deck l) × Fin w)

/-- Direct wire to the new state bank for the next pack. -/
def nextPriorPin {B : Type*} {q l m w : ℕ} : PriorPins B q l w → BankStatePins B q l m w :=
  Sum.elim Sum.inr (fun p => .inl (.inl (.inl (.inl (.inr p)))))

/-- The selected physical motion and its exact accumulated histogram. -/
structure BankState {B : Type*} [Fintype B] {q l m w : ℕ} (P : ℕ) (prob : Fin m → ℚ)
    (x : PackedDeckCandidate.Input B (Fin q → Deck l) m w → Bool) (base : B → ℚ)
    (y : BankStatePins B q l m w → Bool) (j : Fin m) (h : Fin q → Deck l) : Prop where
  /-- All candidate flags, mean numerators, and the selected pullback address. -/
  selected : PackSelected P prob x base (y ∘ Sum.inl) j h
  /-- The histogram after physically moving rows by the inverse translation. -/
  accumulated : ∀ b g, ParseBatchSort.value (fun i => y (.inr (b,g,i))) =
    inputCounts x none b g + inputCounts x (some j) b (h*g)

/-- A sum of two output-linear gate bounds has the same single volume factor. -/
theorem addVolumeCost (v a b r s n : ℕ) (hn : 0 < n) :
    v*a*n^r + v*b*n^s ≤ v*(a+b)*n^(r+s) := by
  have hr := Nat.pow_le_pow_right hn (Nat.le_add_right r s)
  have hs := Nat.pow_le_pow_right hn (Nat.le_add_left s r)
  exact (Nat.add_le_add (Nat.mul_le_mul_left (v*a) hr) (Nat.mul_le_mul_left (v*b) hs)).trans_eq (by ring)

private theorem sum_fits {B : Type*} {q l m w P K A : ℕ}
    {x : PackedDeckCandidate.Input B (Fin q → Deck l) m w → Bool} {base : B → ℚ} (hP : 0 < P)
    (hx : PackInputFits q l m w P K A x base) : K+K < 2^w := by
  let n := Fintype.card (Fin q → Deck l)
  let D := P*n
  let L := A+P*(n*K)
  have hn : 1 ≤ n := Fintype.card_pos
  have hmass : K ≤ L := calc
    K = 1*K := (one_mul K).symm
    _ ≤ n*K := Nat.mul_le_mul_right K hn
    _ = 1*(n*K) := (one_mul _).symm
    _ ≤ P*(n*K) := Nat.mul_le_mul_right _ hP
    _ ≤ L := Nat.le_add_left _ _
  have hbig : K+L+3*D*n^2*K^2+2*n^2*L*K < 2^choiceBits n D K L := Nat.lt_log2_self
  exact (lt_of_le_of_lt (by omega : K+K ≤ K+L+3*D*n^2*K^2+2*n^2*L*K) hbig).trans_le
    (Nat.pow_le_pow_right (by decide) hx.width)

/-- Complete physical bank update after selection, with one full-cover
volume factor in its gate count. The probability denominator is independent
of the depth and count width. -/
theorem bankState_frames (B : Type) [Fintype B] (q m : ℕ) (prob : Fin m → ℚ)
    (hn : ∀ i, 0 ≤ prob i) (hsum : ∑ i, prob i = 1) :
    ∃ P D p : ℕ, 0 < P ∧ ∀ l w : ℕ, 1 ≤ l → P < 2^w →
      ∃ f : Frame (PackedDeckCandidate.Input B (Fin q → Deck l) m w) (BankStatePins B q l m w),
        f.size ≤ Fintype.card (Fin q → Deck l)*D*(l+w+1)^p ∧
        ∀ x base K A, PackInputFits q l m w P K A x base →
          ∃ j h, BankState P prob x base (f.eval x) j h := by
  obtain ⟨P,U,t,C,e,M,z,D₁,p₁,hP,makeSelect⟩ := packSelection_frames B q m prob hn hsum
  obtain ⟨D₂,p₂,compact⟩ := packCost_uniform B q m U t C e M z
  obtain ⟨D₃,p₃,makeUpdate⟩ := shiftBank_frames B q
  refine ⟨P,D₂+D₁+D₃,p₂+p₁+p₃,hP,?_⟩
  intro l w hl hw
  let v := Fintype.card (Fin q → Deck l)
  let n := l+w+1
  have hn' : 0 < n := by dsimp [n]; omega
  obtain ⟨sel,hs,hsel⟩ := makeSelect l w hl hw
  obtain ⟨upd,hu,hupd⟩ := makeUpdate l w
  let get : Frame (SelectionPins B q l m w) (CountBits B q l w ⊕ Fin (keyWidth q l)) :=
    Frame.initial (Sum.elim (fun a => .inl (.inr a)) Sum.inr)
  let f := (upd.subst get).withInput.subst sel
  refine ⟨f,?_,?_⟩
  · have h₁ := hs.trans ((Nat.add_le_add_right (compact l w) _).trans (addVolumeCost v D₂ D₁ p₂ p₁ n hn'))
    simpa [f,get,v,n] using (Nat.add_le_add h₁ hu).trans (addVolumeCost v (D₂+D₁) D₃ (p₂+p₁) p₃ n hn')
  · intro x base K A hx
    obtain ⟨j,h,chosen⟩ := hsel x base K A hx
    have first : f.eval x ∘ Sum.inl = sel.eval x := by funext a; simp [f]
    have raw : get.eval (sel.eval x) = Sum.elim (bankWord x j) (keyWord q l h) := by
      funext a
      cases a <;> simp [get,chosen.banks,chosen.key]
    refine ⟨j,h,⟨first.symm ▸ chosen,?_⟩⟩
    intro b g
    have row : (fun i => f.eval x (.inr (b,g,i))) =
        fun i => upd.eval (Sum.elim (bankWord x j) (keyWord q l h)) (b,g,i) := by
      funext i; simp [f,raw]
    rw [row,hupd]
    have cap := (Nat.add_le_add (hx.counts none b g) (hx.counts (some j) b (h*g))).trans_lt (sum_fits hP hx)
    exact Nat.mod_eq_of_lt cap

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverDeckPackSequence
section
/-!
# A sequence of public pack motions

The stage network reads the new candidates and the previous two banks.
Every stage retains the earlier finite-motion flags and pullback keys. One
initial false gate provides zero counts and numerators. Subsequent stages
add the cost of the stage once each.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open PackedDeckCandidate
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin

/-- Candidate count rows for all input packs. -/
abbrev PackTables (B : Type*) (q l m w K : ℕ) :=
  Fin K × Fin m × B × (Fin q → Deck l) × Fin w

/-- The latest banks and the finite-motion flags and pullback keys of all
already processed packs. -/
abbrev PackTracePins (B : Type*) (q l m w t : ℕ) :=
  PriorPins B q l w ⊕ (Fin t × (Fin m ⊕ Fin (keyWidth q l)))

/-- A chosen motion's ordinal and key inside a completed pack's output. -/
def motionPin {B : Type*} {q l m w : ℕ} : Fin m ⊕ Fin (keyWidth q l) → BankStatePins B q l m w :=
  Sum.elim (fun i => .inl (.inl (.inl (.inr i)))) (fun b => .inl (.inr b))

/-- Pin of the current stage input in the retained original table and prior
banks. Only the indicated pack's candidate rows are read. -/
def stagePin {B : Type*} {q l m w K : ℕ} (i : Fin K) :
    PackedDeckCandidate.Input B (Fin q → Deck l) m w → PackTables B q l m w K ⊕ PriorPins B q l w
  | .inl (none,p) => .inr (.inl p)
  | .inl (some c,p) => .inl (i,c,p)
  | .inr p => .inr (.inr p)

/-- Assemble the current stage's actual inputs from its finite candidates
and the running physical and mean banks. -/
def stageAssignment {B : Type*} {q l m w K : ℕ} (z : PackTables B q l m w K → Bool)
    (prior : PriorPins B q l w → Bool) (i : Fin K) : PackedDeckCandidate.Input B (Fin q → Deck l) m w → Bool :=
  Sum.elim z prior ∘ stagePin i

/-- Deterministic running banks, starting at zero. Out-of-range steps stop
reading candidate rows; the compiled run only uses the first K steps. -/
noncomputable def priorAt {B : Type*} [Fintype B] {q l m w K : ℕ}
    (step : Frame (PackedDeckCandidate.Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
    (z : PackTables B q l m w K → Bool) : ℕ → PriorPins B q l w → Bool
  | 0 => fun _ => false
  | r+1 => if hr : r < K then step.eval (stageAssignment z (priorAt step z r) ⟨r,hr⟩) ∘ nextPriorPin
           else priorAt step z r

/-- Complete physical state computed at one of the valid pack indices. -/
noncomputable def stateAt {B : Type*} [Fintype B] {q l m w K : ℕ}
    (step : Frame (PackedDeckCandidate.Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
    (z : PackTables B q l m w K → Bool) (i : Fin K) : BankStatePins B q l m w → Bool :=
  step.eval (stageAssignment z (priorAt step z i.val) i)

theorem priorAt_succ {B : Type*} [Fintype B] {q l m w K : ℕ}
    (step : Frame (PackedDeckCandidate.Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
    (z : PackTables B q l m w K → Bool) (i : Fin K) :
    priorAt step z (i.val+1) = stateAt step z i ∘ nextPriorPin := by simp [priorAt,stateAt,i.isLt]

/-- Expected values of the trace ports after a specified prefix. -/
noncomputable def traceAssignment {B : Type*} [Fintype B] {q l m w K r : ℕ}
    (step : Frame (PackedDeckCandidate.Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
    (z : PackTables B q l m w K → Bool) (hr : r ≤ K) : PackTracePins B q l m w r → Bool :=
  Sum.elim (priorAt step z r) fun p => stateAt step z (Fin.castLE hr p.1) (motionPin p.2)

/-- Compile the successive pack motions as one circuit, retaining all selected
flags and keys. The K input arrays remain shared between the layers. -/
theorem traceFrame {B : Type*} [Fintype B] {q l m w K : ℕ}
    (step : Frame (PackedDeckCandidate.Input B (Fin q → Deck l) m w) (BankStatePins B q l m w)) (r : ℕ) (hr : r ≤ K) :
    ∃ f : Frame (PackTables B q l m w K) (PackTracePins B q l m w r),
      f.size ≤ 1 + r*step.size ∧ ∀ z, f.eval z = traceAssignment step z hr := by
  induction r with
  | zero =>
    let gate := (Frame.initial (Empty.elim : Empty → PackTables B q l m w K)).step (fun _ : Unit => .const false)
    let f : Frame (PackTables B q l m w K) (PackTracePins B q l m w 0) := gate.select (fun _ => ())
    have hs := Frame.step_size_le (Frame.initial (Empty.elim : Empty → PackTables B q l m w K))
      (fun _ : Unit => .const false) 1 (fun _ => le_rfl)
    refine ⟨f,by simpa [f,gate] using hs,?_⟩
    intro z
    funext p
    rcases p with p | ⟨i,_⟩
    · simp [f,gate,traceAssignment,priorAt,StatementCircuit.Expr.eval]
    · exact i.elim0
  | succ r ih =>
    obtain ⟨old,hsize,hold⟩ := ih (by omega)
    let i : Fin K := ⟨r,by omega⟩
    let Mid := PackTables B q l m w K ⊕ PackTracePins B q l m w r
    let feed : Frame Mid (PackedDeckCandidate.Input B (Fin q → Deck l) m w) :=
      Frame.initial (fun p => (stagePin i p).elim Sum.inl (fun a => .inr (.inl a)))
    let run := (step.subst feed).withInput
    let route : PackTracePins B q l m w (r+1) → Mid ⊕ BankStatePins B q l m w :=
      Sum.elim (fun a => .inr (nextPriorPin a))
        (fun p => Fin.lastCases (.inr (motionPin p.2)) (fun j => .inl (.inr (.inr (j,p.2)))) p.1)
    let f := (run.select route).subst old.withInput
    refine ⟨f,?_,?_⟩
    · have hh : old.withInput.size = old.size := Frame.withInput_size old
      simpa [f,run,feed,hh,Nat.succ_mul,Nat.add_assoc] using Nat.add_le_add_right hsize step.size
    · intro z
      let mid := old.withInput.eval z
      have input : feed.eval mid = stageAssignment z (priorAt step z r) i := by
        funext p
        rcases p with ⟨_|c,p⟩ | p <;> simp [feed,mid,stageAssignment,stagePin,hold,traceAssignment]
      funext p
      rcases p with p | ⟨j,b⟩
      · change f.eval z (.inl p) = priorAt step z (r+1) p
        have hnext : priorAt step z (r+1) = stateAt step z i ∘ nextPriorPin := priorAt_succ step z i
        rw [hnext]
        simp [f,run,route,← show mid = old.withInput.eval z from rfl,input,stateAt,i]
      · induction j using Fin.lastCases with
        | last =>
          have hi : Fin.castLE hr (Fin.last r) = i := by apply Fin.ext; rfl
          simp [f,run,route,← show mid = old.withInput.eval z from rfl,input,traceAssignment,stateAt,hi]
        | cast j =>
          simp only [f,Frame.subst_eval,Frame.select_eval,run,route,Sum.elim_inr,Fin.lastCases_castSucc,
            Frame.withInput_eval_inl]
          exact (Frame.withInput_eval_inr old z (.inr (j,b))).trans (congrFun (hold z) (.inr (j,b)))

/-- The full compiled tower of pack choices and the verified one-pack
transition used at every stage. -/
theorem packSequence_frames (B : Type) [Fintype B] (q m : ℕ) (prob : Fin m → ℚ)
    (hn : ∀ i, 0 ≤ prob i) (hsum : ∑ i, prob i = 1) :
    ∃ P D p : ℕ, 0 < P ∧ ∀ K l w : ℕ, 1 ≤ l → P < 2^w →
      ∃ (step : Frame (PackedDeckCandidate.Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
        (f : Frame (PackTables B q l m w K) (PackTracePins B q l m w K)),
        f.size ≤ 1 + K*(Fintype.card (Fin q → Deck l)*D*(l+w+1)^p) ∧
        (∀ x base N A, PackInputFits q l m w P N A x base →
          ∃ j h, BankState P prob x base (step.eval x) j h) ∧
        ∀ z, f.eval z = traceAssignment step z (le_rfl : K ≤ K) := by
  obtain ⟨P,D,p,hP,make⟩ := bankState_frames B q m prob hn hsum
  refine ⟨P,D,p,hP,?_⟩
  intro K l w hl hw
  obtain ⟨step,hs,he⟩ := make l w hl hw
  obtain ⟨f,hf,htrace⟩ := traceFrame step K le_rfl
  exact ⟨step,f,hf.trans (Nat.add_le_add_left (Nat.mul_le_mul_left K hs) _),he,htrace⟩

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverDeckPackRunData
section
/-! # Numerical invariants of a running physical pack bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open VPVNP.VerifierNetwork (Frame)
open PackedDeckCandidate

/-- Actual input count for a candidate of one pack. -/
def tableCount {B : Type*} {q l m w K : ℕ} (z : PackTables B q l m w K → Bool)
    (i : Fin K) (j : Fin m) (b : B) (g : Fin q → Deck l) : ℕ :=
  ParseBatchSort.value fun s => z (i,j,b,g,s)

/-- Count at a physical tile after the indicated number of circuit steps. -/
noncomputable def bankAt {B : Type*} [Fintype B] {q l m w K : ℕ}
    (step : Frame (PackedDeckCandidate.Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
    (z : PackTables B q l m w K → Bool) (r : ℕ) (b : B) (g : Fin q → Deck l) : ℕ :=
  ParseBatchSort.value fun s => priorAt step z r (.inl (b,g,s))

/-- Cleared numerator of the running mean bank read from its actual circuit wires. -/
noncomputable def storedAt {B : Type*} [Fintype B] {q l m w K : ℕ}
    (step : Frame (PackedDeckCandidate.Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
    (z : PackTables B q l m w K → Bool) (r : ℕ) (b : B) : ℕ :=
  ParseBatchSort.value fun s => priorAt step z r (.inr (b,s))

/-- Sum of unconditional means of all packs already processed. -/
noncomputable def baseAt {B : Type*} {q l m w K : ℕ} (prob : Fin m → ℚ)
    (z : PackTables B q l m w K → Bool) : ℕ → B → ℚ
  | 0, _ => 0
  | r+1, b => baseAt prob z r b + if hr : r < K then
      PackedDeckMean.mean prob (tableCount z ⟨r,hr⟩) b 1 else 0

theorem baseAt_succ {B : Type*} {q l m w K : ℕ} (prob : Fin m → ℚ)
    (z : PackTables B q l m w K → Bool) (i : Fin K) (b : B) :
    baseAt prob z (i.val+1) b = baseAt prob z i.val b + PackedDeckMean.mean prob (tableCount z i) b 1 := by
  simp [baseAt,i.isLt]

/-- A convex average of counts bounded by H is bounded by H, even after
the independent uniform deck posttranslation. -/
theorem packMean_le {B J G : Type*} [Fintype J] [Fintype G] [Group G] (prob : J → ℚ)
    (hn : ∀ j, 0 ≤ prob j) (hs : ∑ j, prob j = 1) (C : J → B → G → ℕ) (H : ℕ)
    (hc : ∀ j b g, C j b g ≤ H) (b : B) (x : G) : PackedDeckMean.mean prob C b x ≤ H := by
  rw [PackedDeckMean.mean_eq]
  calc
    _ ≤ ∑ j, prob j * H := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      ((div_le_iff₀ (show (0:ℚ) < Fintype.card G by exact_mod_cast Fintype.card_pos)).mpr (by
        have h := Finset.sum_le_sum (s := Finset.univ) (fun g _ => hc j b g)
        have h' : ∑ g, C j b g ≤ H * Fintype.card G := by simpa [mul_comm] using h
        exact_mod_cast h')) (hn j)
    _ = H := by rw [← Finset.sum_mul,hs,one_mul]

/-- The cumulative rational mean is bounded by the number of processed
packs times the per-cell input bound. -/
theorem baseAt_le {B : Type*} {q l m w K : ℕ} (prob : Fin m → ℚ) (hn : ∀ j, 0 ≤ prob j)
    (hs : ∑ j, prob j = 1) (z : PackTables B q l m w K → Bool) (H : ℕ)
    (hc : ∀ i j b g, tableCount z i j b g ≤ H) (r : ℕ) (b : B) :
    baseAt prob z r b ≤ (r:ℚ)*H := by
  induction r with
  | zero => simp [baseAt]
  | succ r ih =>
    have h : (if hr : r < K then PackedDeckMean.mean prob (tableCount z ⟨r,hr⟩) b 1 else 0) ≤ H := by
      split
      · exact packMean_le prob hn hs _ H (hc _) b 1
      · positivity
    simpa [baseAt,add_mul] using add_le_add ih h

private theorem value_false (w : ℕ) : ParseBatchSort.value (fun _ : Fin w => false) = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simpa [ParseBatchSort.value] using ih

@[simp] theorem bankAt_zero {B : Type*} [Fintype B] {q l m w K : ℕ}
    (step : Frame (PackedDeckCandidate.Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
    (z : PackTables B q l m w K → Bool) (b : B) (g : Fin q → Deck l) :
    bankAt step z 0 b g = 0 := value_false w

@[simp] theorem storedAt_zero {B : Type*} [Fintype B] {q l m w K : ℕ}
    (step : Frame (PackedDeckCandidate.Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
    (z : PackTables B q l m w K → Bool) (b : B) : storedAt step z 0 b = 0 := value_false w

/-- Reading the count and mean banks of the next circuit stage is exactly
reading the new count and numerator ports of this stage. -/
theorem nextBank_eq {B : Type*} [Fintype B] {q l m w K : ℕ}
    (step : Frame (PackedDeckCandidate.Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
    (z : PackTables B q l m w K → Bool) (i : Fin K) :
    (∀ b g, bankAt step z (i.val+1) b g = ParseBatchSort.value (fun s => stateAt step z i (.inr (b,g,s)))) ∧
    (∀ b, storedAt step z (i.val+1) b =
      meanNumerator (fun a => stateAt step z i (.inl (.inl (.inl (.inl a))))) b) := by
  constructor <;> intros <;> simp [bankAt,storedAt,priorAt_succ,meanNumerator,nextPriorPin]

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenCompiledCandidateTables
section
/-! # Compiling all input packs' candidate population tables

Each candidate histogram uses the cable names reserved for its own pack.
The physical input wires are common, so every pack can read the retained
output of the same endpoint join. The total work sums the actual numbers
of reserved rows and charges one tile table per pack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.Frame Cover.AddressCircuit Epoch Crossing Packing PackMotions Hecke ParseBatchSort
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D q n m : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
    (perm : Fin m → Equiv.Perm (Cube D)) (word : Fin m → ProductSample (lattice 1) elliptic (Cube D) n)

private theorem sum_batch_budget {K : ℕ} (r : Fin K → ℕ) (V A W : ℕ) :
    ∑ i, (r i+V+1)*A*W = ((∑ i, r i)+K*(V+1))*A*W := by
  simp only [←Finset.sum_mul,Nat.add_assoc,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,Nat.mul_add]

set_option maxHeartbeats 1000000 in
/-- Literal candidate populations in the input bank of the full deck selection sequence. -/
theorem packTables_frames :
    ∃ A p : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d) (w copies : ℕ)
      {U : Fin copies → Type*} [∀ i, Fintype (U i)] {σ : Type*} [Fintype σ]
      (a : ∀ i, CandidatePins (↥B.types) (U i) σ q (d+2*n+2*n) w),
      ∃ f : Frame σ (PackTables B.Bin q (d+2*n) m w copies),
        (∀ T : ℕ, (∀ i, Fintype.card (U i) ≤ T) → w ≤ Nat.clog 2 (T+1) →
          let V := Fintype.card (Cube D → Deck (d+2*n))
          f.size ≤ 1 + ((∑ i, Fintype.card (U i))+copies*(V+1))*A*(Nat.clog 2 (T+V+2)+1)^p) ∧
        ∀ {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
          (active : ∀ i, (input i).layout.Edge → Bool)
          (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
          (L : PreparedBins.Labels B input active sites) (slot : ∀ i, (input i).layout.Edge ↪ U i) (x : σ → Bool),
          (∀ i, CandidateReads B enum (a i) input active sites L i (slot i) x hd) →
          let bin := fun i j => candidateTag B input active sites L i (perm j) (word j)
          (∀ i j b, SeedIntervals.count (input i).layout (bin i j) b < 2^w) →
          ∀ i j b (g : Fin q → Deck (d+2*n)),
            value (fun k => f.eval x (i,j,b,g,k)) =
              SeedIntervals.count (input i).layout (bin i j) (g ∘ enum.symm,b) := by
  obtain ⟨A,p,one⟩ := candidate_frames B enum perm word
  refine ⟨A,p,?_⟩
  intro d hd w copies U instU σ instσ a
  choose frame size he using fun i => one d hd w (a i)
  obtain ⟨all,hall,run⟩ := exists_parallelFrames frame
  refine ⟨all.select (fun z => ⟨z.1,z.2⟩), ?_, ?_⟩
  · intro T hT hw V
    have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => size i T (hT i) hw)
    rw [sum_batch_budget] at sum
    exact hall.trans (Nat.add_le_add_left sum 1)
  · intro P bits K input active sites L slot x reads bin fits i j b g
    simp only [Frame.select_eval,run]
    exact he i input active sites L i (slot i) x (reads i) (fits i) j b g

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicTraceMotion
section
/-!
# Recovering the shared forward motions from the concentration circuit

Each score trace reports one candidate and its pullback tile. The physical
site and histogram stages share the same inverse, computed once per pack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Cover Cover.Frame Cover.AddressCircuit Epoch PublicSegments Hecke PreparedBins
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

/-- Compile the forward translation bank for all packs, using exactly the
one-hot motion and pullback key emitted by the concentration trace. -/
theorem traceMotion_frames :
    ∃ C e : ℕ, ∀ {D q : ℕ} (enum : Fin q ≃ Cube D) (B : Type) [Fintype B]
      (l m w copies : ℕ),
      ∃ f : Frame (PackTracePins B q l m w copies) (Motion (Fin m) q l copies),
        f.size ≤ 1+copies*(1+q*C*(l+1)^e) ∧
        ∀ (x : PackTracePins B q l m w copies → Bool) (pick : Fin copies → Fin m)
          (pull : Fin copies → Fin q → Deck l),
          (∀ i j, x (.inr (i,.inl j)) = true ↔ j = pick i) →
          (∀ i j, x (.inr (i,.inr j)) = keyWord q l (pull i) j) →
          f.eval x = motionWires enum pick (fun i => (pull i ∘ enum.symm)⁻¹) := by
  obtain ⟨C,e,make⟩ := inverseKey_frames
  refine ⟨C,e,?_⟩
  intro D q enum B inst l m w copies
  let Src := PackTracePins B q l m w copies
  obtain ⟨inv,hs,he⟩ := make q l
  let pins (i : Fin copies) : Frame Src (Fin (keyWidth q l)) :=
    Frame.initial (fun j => .inr (i,.inr j))
  let each (i : Fin copies) := inv.subst (pins i)
  obtain ⟨all,hall,out⟩ := Crossing.exists_parallelFrames
    (out := fun _ : Fin copies => ProductSlots q l) each
  let route : Motion (Fin m) q l copies → Src ⊕ (Σ _ : Fin copies, ProductSlots q l)
    | (i,.inl j) => .inl (.inr (i,.inl j))
    | (i,.inr j) => .inr ⟨i,j⟩
  refine ⟨all.withInput.select route,?_,?_⟩
  · have hsum : all.size ≤ 1+copies*inv.size := by simpa [each,pins] using hall
    exact hsum.trans (Nat.add_le_add_left (Nat.mul_le_mul_left copies hs) 1)
  · intro x pick pull flag key
    have hkey (i : Fin copies) : (pins i).eval x = keyWord q l (pull i) := by
      funext j; simpa only [pins,Frame.initial_eval] using key i j
    funext z
    rcases z with ⟨i,j|⟨c,j⟩⟩
    · simp only [Frame.select_eval,route,Frame.withInput_eval_inl,motionWires,Sum.elim_inl]
      exact Bool.eq_iff_iff.mpr ((flag i j).trans decide_eq_true_iff.symm)
    · simp only [Frame.select_eval,route,Frame.withInput_eval_inr,out,each,Frame.subst_eval,hkey,he,
        motionWires,Sum.elim_inr,productWires,Pi.inv_apply,Function.comp_apply,Equiv.symm_apply_apply]

set_option maxHeartbeats 900000 in
/-- The selector indices and forward translations obtained from a physical
concentration witness coincide with the candidate and shifts consumed by
the canonical site pattern. -/
theorem deckSample_motionWires {D q l l' n m copies : ℕ} (enum : Fin q ≃ Cube D)
    (index : Fin m ≃ PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)
    (level : l=l') (pick : Fin copies → Fin m) (pull : Fin copies → Fin q → Deck l) :
    let ω := fun i => deckSample enum index (pick i,pull i)
    motionWires enum (fun i => sampledChoice index (ω i))
      (fun i j => deckCast level ((ω i).2.2 j)) =
      motionWires enum pick (fun i j => deckCast level ((pull i ∘ enum.symm)⁻¹ j)) := by
  cases level
  dsimp only
  have h (i : Fin copies) : sampledChoice index (deckSample enum index (pick i,pull i)) = pick i :=
    index.symm_apply_apply (pick i)
  simp_rw [h]
  rfl

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverDeckPackRunBounds
section
/-! # Capacity and mean invariants for all stages of the pack circuit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open PackedDeckCandidate
open VPVNP.VerifierNetwork (Frame)

variable {B : Type*} [Fintype B] {q l m w K P H : ℕ}

/-- One working width covers the entire sequence of K packs when all individual
candidate cells are bounded by H. -/
def packRunWidth (n P K H : ℕ) : ℕ :=
  choiceBits n (P*n) (K*H+H) ((P*n)*(K*H)+P*(n*(K*H+H)))

/-- The physically read and written bank-state specification of the compiled
stage. -/
def VerifiedPackStep (P : ℕ) (prob : Fin m → ℚ)
    (step : Frame (PackedDeckCandidate.Input B (Fin q → Deck l) m w) (BankStatePins B q l m w)) : Prop :=
  ∀ x base N A, PackInputFits q l m w P N A x base → ∃ j h, BankState P prob x base (step.eval x) j h

private theorem fitsAt (prob : Fin m → ℚ) (hn : ∀ j, 0 ≤ prob j) (hs : ∑ j, prob j = 1)
    (step : Frame (PackedDeckCandidate.Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
    (z : PackTables B q l m w K → Bool) (hc : ∀ i j b g, tableCount z i j b g ≤ H)
    (hw : packRunWidth (Fintype.card (Fin q → Deck l)) P K H ≤ w) (i : Fin K)
    (hc0 : ∀ b g, bankAt step z i.val b g ≤ i.val*H)
    (hT : ∀ b, ((P*Fintype.card (Fin q → Deck l) : ℕ) : ℚ)*baseAt prob z i.val b = storedAt step z i.val b) :
    PackInputFits q l m w P (K*H+H) ((P*Fintype.card (Fin q → Deck l))*(K*H))
      (stageAssignment z (priorAt step z i.val) i) (baseAt prob z i.val) := by
  let D := P*Fintype.card (Fin q → Deck l)
  refine ⟨hT,?_,?_,hw⟩
  · intro b
    change storedAt step z i.val b ≤ D*(K*H)
    have h₁ := baseAt_le prob hn hs z H hc i.val b
    have h₂ : (i.val : ℚ)*H ≤ (K : ℚ)*H :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i.isLt.le) (Nat.cast_nonneg _)
    have hh : (storedAt step z i.val b : ℚ) ≤ (D : ℚ)*((K:ℚ)*H) := by
      rw [← hT b]
      exact mul_le_mul_of_nonneg_left (h₁.trans h₂) (Nat.cast_nonneg D)
    exact_mod_cast hh
  · rintro (_|j) b g
    · exact (hc0 b g).trans ((Nat.mul_le_mul_right H i.isLt.le).trans (Nat.le_add_right _ _))
    · exact (hc i j b g).trans (Nat.le_add_left _ _)

/-- The two stored banks stay within range and contain the exact physical
counts and cleared expected means at every prefix. -/
theorem runBankBounds (prob : Fin m → ℚ) (hn : ∀ j, 0 ≤ prob j) (hs : ∑ j, prob j = 1)
    (step : Frame (PackedDeckCandidate.Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
    (verified : VerifiedPackStep P prob step) (z : PackTables B q l m w K → Bool)
    (hc : ∀ i j b g, tableCount z i j b g ≤ H)
    (hw : packRunWidth (Fintype.card (Fin q → Deck l)) P K H ≤ w) (r : ℕ) (hr : r ≤ K) :
    (∀ b g, bankAt step z r b g ≤ r*H) ∧
    ∀ b, ((P*Fintype.card (Fin q → Deck l) : ℕ) : ℚ)*baseAt prob z r b = storedAt step z r b := by
  induction r with
  | zero => simp [baseAt]
  | succ r ih =>
    let i : Fin K := ⟨r,by omega⟩
    obtain ⟨hcounts,hT⟩ := ih (by omega)
    obtain ⟨j,h,hstate⟩ := verified _ _ _ _ (fitsAt prob hn hs step z hc hw i hcounts hT)
    obtain ⟨nextCount,nextMean⟩ := nextBank_eq step z i
    constructor
    · intro b g
      have h₁ : bankAt step z (r+1) b g = bankAt step z r b g + tableCount z i j b (h*g) :=
        (nextCount b g).trans (hstate.accumulated b g)
      rw [h₁,Nat.succ_mul]
      exact Nat.add_le_add (hcounts b g) (hc i j b (h*g))
    · intro b
      change ((P*Fintype.card (Fin q → Deck l) : ℕ) : ℚ)*baseAt prob z (i.val+1) b = storedAt step z (i.val+1) b
      rw [baseAt_succ,nextMean]
      exact hstate.selected.updated b

/-- Each circuit stage has a genuine selected finite candidate and deck
translation, with no assumption about a future pack's choice. -/
theorem allStates (prob : Fin m → ℚ) (hn : ∀ j, 0 ≤ prob j) (hs : ∑ j, prob j = 1)
    (step : Frame (PackedDeckCandidate.Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
    (verified : VerifiedPackStep P prob step) (z : PackTables B q l m w K → Bool)
    (hc : ∀ i j b g, tableCount z i j b g ≤ H)
    (hw : packRunWidth (Fintype.card (Fin q → Deck l)) P K H ≤ w) (i : Fin K) :
    ∃ j h, BankState P prob (stageAssignment z (priorAt step z i.val) i) (baseAt prob z i.val)
      (stateAt step z i) j h := by
  obtain ⟨hcounts,hT⟩ := runBankBounds prob hn hs step verified z hc hw i.val i.isLt.le
  exact verified _ _ _ _ (fitsAt prob hn hs step z hc hw i hcounts hT)

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverDeckPackConcentration
section
/-!
# The normalized concentration bound for the compiled pack choices

The input provides all candidate physical counts. The Boolean output chooses
one motion and one deck key per pack and contains the final histogram and
mean numerator. Under the per-candidate second-moment bound, the choices
on these very wires achieve the normalized bound in equation (6.2).
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open PackedDeckCandidate PackedDeckEnergy

private theorem sum_updates {K : ℕ} (A : ℕ → ℕ) (f : Fin K → ℕ) (hz : A 0 = 0)
    (hs : ∀ i : Fin K, A (i.val+1) = A i.val + f i) : A K = ∑ i, f i := by
  let term t := if ht : t < K then f ⟨t,ht⟩ else 0
  have go (t : ℕ) (ht : t ≤ K) : A t = ∑ r ∈ Finset.range t, term r := by
    induction t with
    | zero => simp [hz]
    | succ t ih =>
      have h := hs ⟨t,ht⟩
      simpa [Finset.sum_range_succ,← ih (by omega),term,show t < K from ht] using h
  rw [go K le_rfl,← Fin.sum_univ_eq_sum_range term]
  exact Finset.sum_congr rfl fun i _ => by simp [term,i.isLt]

/-- Eq. (6.2) for the selected motions on the output wires of the actual
near-linear pack sequence. The circuit has fixed gate constants and a
fixed probability denominator across levels and count widths. -/
theorem packConcentration_frames (B : Type) [Fintype B] (q m : ℕ) (prob : Fin m → ℚ)
    (hn : ∀ j, 0 ≤ prob j) (hs : ∑ j, prob j = 1) :
    ∃ P D p : ℕ, 0 < P ∧ ∀ K l w : ℕ, 0 < K → 1 ≤ l → P < 2^w →
      ∃ f : VPVNP.VerifierNetwork.Frame (PackTables B q l m w K) (PackTracePins B q l m w K),
        f.size ≤ 1 + K*(Fintype.card (Fin q → Deck l)*D*(l+w+1)^p) ∧
        ∀ (z : PackTables B q l m w K → Bool) (H : ℕ),
          (∀ i j b g, tableCount z i j b g ≤ H) →
          packRunWidth (Fintype.card (Fin q → Deck l)) P K H ≤ w →
          ∃ (choice : Fin K → Fin m) (deck : Fin K → Fin q → Deck l),
            (∀ i j, f.eval z (.inr (i,.inl j)) = true ↔ j = choice i) ∧
            (∀ i b, f.eval z (.inr (i,.inr b)) = keyWord q l (deck i) b) ∧
            (∀ b g, ParseBatchSort.value (fun s => f.eval z (.inl (.inl (b,g,s)))) =
              ∑ i, tableCount z i (choice i) b (deck i*g)) ∧
            (∀ b, ((P*Fintype.card (Fin q → Deck l) : ℕ) : ℚ)*baseAt prob z K b =
              ParseBatchSort.value (fun s => f.eval z (.inl (.inr (b,s))))) ∧
            ∀ radius : ℝ, 0 ≤ radius →
              (∀ i j, (Fintype.card (Fin q → Deck l) : ℝ) *
                Epoch.binEnergy (fun a : (Fin q → Deck l) × B => (tableCount z i j a.2 a.1 : ℝ)) ≤ radius^2) →
              Real.sqrt (Fintype.card (Fin q → Deck l)) * Real.sqrt (Epoch.binEnergy
                (fun a : (Fin q → Deck l) × B =>
                  (∑ i, moved (tableCount z) i (choice i,deck i) a)/K -
                  (∑ i, Epoch.motionMean (motionWeight (fun _ => prob)) (moved (tableCount z)) i a)/K)) ≤
                radius / Real.sqrt K := by
  obtain ⟨P,D,p,hP,make⟩ := packSequence_frames B q m prob hn hs
  refine ⟨P,D,p,hP,?_⟩
  intro K l w hK hl hw
  obtain ⟨step,f,hsize,verified,trace⟩ := make K l w hl hw
  refine ⟨f,hsize,?_⟩
  intro z H hc hcap
  choose choice deck state using allStates prob hn hs step verified z hc hcap
  have updates (i : Fin K) (b : B) (g : Fin q → Deck l) : bankAt step z (i.val+1) b g =
      bankAt step z i.val b g + tableCount z i (choice i) b (deck i*g) :=
    ((nextBank_eq step z i).1 b g).trans ((state i).accumulated b g)
  have hstart (b : B) (g : Fin q → Deck l) : (bankAt step z 0 b g : ℚ) = baseAt prob z 0 b := by
    simp [baseAt]
  have picked (i : Fin K) : CoverDeck.increment
      (fun b g => (bankAt step z i.val b g : ℚ) - baseAt prob z i.val b)
      (fun b g => (tableCount z i (choice i) b g : ℚ)) (fun b => PackedDeckMean.mean prob (tableCount z i) b 1)
      (deck i) ≤ ∑ j, prob j * uniformScore (bankAt step z i.val) (tableCount z i j) (baseAt prob z i.val)
        (fun b => PackedDeckMean.mean prob (tableCount z i) b 1) := (state i).selected.increment_le
  have hT := (runBankBounds prob hn hs step verified z hc hcap K le_rfl).2
  refine ⟨choice,deck,?_,?_,?_,?_,?_⟩
  · intro i j
    rw [trace z]
    exact (state i).selected.flags j
  · intro i b
    rw [trace z]
    exact (state i).selected.key b
  · intro b g
    rw [trace z]
    exact sum_updates (fun t => bankAt step z t b g) _ (bankAt_zero step z b g) (fun i => updates i b g)
  · intro b
    rw [trace z]
    exact hT b
  · intro radius hr hbound
    have h := run_concentrated hK hr (fun _ => prob) (fun _ => hn) (fun _ => hs) (tableCount z)
      (bankAt step z) (baseAt prob z) choice deck hstart updates (baseAt_succ prob z) picked
      (fun i j => by simpa only [energy_cast_counts] using hbound i j)
    rw [normalized_array (fun _ => prob) (tableCount z) (bankAt step z) (baseAt prob z) choice deck
      hstart updates (baseAt_succ prob z)] at h
    exact h

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverDeckPackWidth
section
/-!
# A logarithmic count width for the physical pack selector

The entire sequence of comparisons fits in a word whose length is logarithmic
in the tile volume, candidate denominator, pack count, and raw cell bound.
The same width satisfies the upper-width condition of the sparse physical
histogram circuits after a polynomial increase in their size parameter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open PackedDeckCandidate

/-- A public working width depending only on numerical layout bounds. -/
def packWidth (n P k H : ℕ) := Nat.clog 2 ((n+P+k+H+2)^12)

private theorem maxCharge_lt (n P k H : ℕ) :
    let N := k*H+H
    let D := P*n
    let L := D*(k*H)+P*(n*N)
    N + L + 3*D*n^2*N^2 + 2*n^2*L*N < (n+P+k+H+2)^12 := by
  let s := n+P+k+H+2
  let N := k*H+H
  let D := P*n
  let L := D*(k*H)+P*(n*N)
  have hs : 2 ≤ s := by dsimp [s]; omega
  have hn : n ≤ s := by dsimp [s]; omega
  have hp : P ≤ s := by dsimp [s]; omega
  have hk : k+1 ≤ s := by dsimp [s]; omega
  have hh : H ≤ s := by dsimp [s]; omega
  have hN : N ≤ s^2 := by
    simpa [N,Nat.add_mul,pow_two] using Nat.mul_le_mul hk hh
  have hD : D ≤ s^2 := by simpa [D,pow_two] using Nat.mul_le_mul hp hn
  have hL : L ≤ 2*s^4 := by
    have h₁ := Nat.mul_le_mul hD ((Nat.le_add_right (k*H) H).trans hN)
    have h₂ := Nat.mul_le_mul hD hN
    calc
      L = D*(k*H)+D*N := by simp [L,D,Nat.mul_assoc]
      _ ≤ s^2*s^2+s^2*s^2 := Nat.add_le_add h₁ h₂
      _ = 2*s^4 := by rw [← pow_add,two_mul]
  have h₁ : 3*D*n^2*N^2 ≤ 3*s^8 := calc
    _ ≤ 3*s^2*s^2*(s^2)^2 := by gcongr
    _ = _ := by simp only [mul_assoc,← pow_mul,← pow_add]
  have h₂ : 2*n^2*L*N ≤ 4*s^8 := calc
    _ ≤ 2*s^2*(2*s^4)*s^2 := by gcongr
    _ = 4*(s^2*s^4*s^2) := by change _ = (2*2)*(s^2*s^4*s^2); ac_rfl
    _ = 4*s^8 := by rw [← pow_add,← pow_add]
  have h28 := Nat.pow_le_pow_right (show 0 < s by omega) (show 2 ≤ 8 by decide)
  have h48 := Nat.pow_le_pow_right (show 0 < s by omega) (show 4 ≤ 8 by decide)
  have hbase : 10 < s^4 := lt_of_lt_of_le (by decide : 10 < 2^4) (Nat.pow_le_pow_left hs 4)
  calc
    N+L+3*D*n^2*N^2+2*n^2*L*N ≤ 10*s^8 := by
      have hl := Nat.mul_le_mul_left 2 h48
      omega
    _ < s^4*s^8 := Nat.mul_lt_mul_of_pos_right hbase (pow_pos (by omega) _)
    _ = s^12 := (pow_add s 4 8).symm

/-- The denominator, raw counts, and every scalar in the compiled sequence
fit without truncation at the public width. -/
theorem packWidth_fits (n P k H : ℕ) :
    P < 2^packWidth n P k H ∧ H < 2^packWidth n P k H ∧ packRunWidth n P k H ≤ packWidth n P k H := by
  let s := n+P+k+H+2
  let w := packWidth n P k H
  have hs : 2 ≤ s := by dsimp [s]; omega
  have hp : s^12 ≤ 2^w := Nat.le_pow_clog (by decide) _
  have hbase : s ≤ s^12 := (pow_one s).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide : 1 ≤ 12))
  have hp' : P < 2^w := ((show P < s by dsimp [s]; omega).trans_le hbase).trans_le hp
  have hh : H < 2^w := ((show H < s by dsimp [s]; omega).trans_le hbase).trans_le hp
  refine ⟨hp',hh,?_⟩
  let N := k*H+H
  let D := P*n
  let L := D*(k*H)+P*(n*N)
  let M := N+L+3*D*n^2*N^2+2*n^2*L*N
  have hM : M < 2^w := (maxCharge_lt n P k H).trans_le hp
  change M.log2+1 ≤ w
  by_cases hz : M = 0
  · have hw : 0 < w := by
      by_contra! he
      have : w = 0 := by omega
      rw [this,pow_zero] at hp
      omega
    simpa [hz] using (show 1 ≤ w from hw)
  · exact (Nat.log2_lt hz).mpr hM

/-- The public word length is at most twelve times the logarithm of its
ordinary layout parameters. -/
theorem packWidth_le (n P k H : ℕ) : packWidth n P k H ≤ 12*Nat.clog 2 (n+P+k+H+2) := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  rw [mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) 12

/-- A common polynomial size parameter covers both physical rows and the
upper-width requirement of sparse histogram generation. -/
def packPadding (T n P k H : ℕ) := T+(n+P+k+H+2)^12

theorem packPadding_fits (T n P k H : ℕ) :
    T ≤ packPadding T n P k H ∧ packWidth n P k H ≤ Nat.clog 2 (packPadding T n P k H+1) := by
  refine ⟨Nat.le_add_right _ _,Nat.clog_mono_right _ ?_⟩
  dsimp [packPadding]
  omega

/-- The logarithm charged by the padded physical histogram stays logarithmic
in the original row count and layout parameters. -/
theorem packPadding_log (T n P k H : ℕ) :
    Nat.clog 2 (packPadding T n P k H+n+2) ≤ 13*Nat.clog 2 (T+n+P+k+H+3) := by
  let s := T+n+P+k+H+3
  have hs : 2 ≤ s := by dsimp [s]; omega
  have hbase : T+n+2 ≤ s := by dsimp [s]; omega
  have hp := Nat.pow_le_pow_left (show n+P+k+H+2 ≤ s by dsimp [s]; omega) 12
  have hlarge : s ≤ s^12 := (pow_one s).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide : 1 ≤ 12))
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  calc
    packPadding T n P k H+n+2 ≤ 2*s^12 := by dsimp [packPadding]; omega
    _ ≤ s*s^12 := Nat.mul_le_mul_right _ hs
    _ = s^13 := (pow_succ' s 12).symm
    _ ≤ 2^(13*Nat.clog 2 s) := by
      rw [mul_comm,pow_mul]
      exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) 13

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenCompiledSampleChoice
section
/-! # Equation (6.2) for the compiled choices of actual geometric pack samples -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Cover Cover.Frame Cover.AddressCircuit Hecke Crossing Epoch Packing PackMotions PackedDeckEnergy
open scoped Classical BorderVNP.Epoch.Cube

variable {D q n m : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
    (index : Fin m ≃ PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)

private theorem named_energy {l : ℕ} (F : (Cube D → Deck l) × B.Bin → ℝ) :
    binEnergy (fun a : (Fin q → Deck l) × B.Bin => F (a.1 ∘ enum.symm,a.2)) = binEnergy F :=
  Equiv.sum_comp ((enum.arrowCongr (Equiv.refl (Deck l))).prodCongr (Equiv.refl B.Bin)) (fun a => (F a)^2)

include enum in
private theorem card_names (l : ℕ) :
    Fintype.card (Fin q → Deck l) = Fintype.card (Cube D → Deck l) :=
  Fintype.card_congr (enum.arrowCongr (Equiv.refl (Deck l)))

/-- The finite candidate probabilities of the actual uniform speed permutation
and independent Hecke words, in the order of the physical count banks. -/
noncomputable def indexedProbability (j : Fin m) : ℚ :=
  PackedDeckMean.motionProbability (lattice 1) elliptic (index j)

/-- Normalized deviation at the physical names equals the deviation at the
canonical bit-key names, for the same choices and the true pack sample law. -/
theorem sampled_deviation_eq {copies l : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
    (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
    (kind : Active input active → B.types) (lift : Active input active → Cube D → gamma 1)
    (choice : Fin copies → Fin m) (deck : Fin copies → Fin q → Deck l) :
    let C := B.deckCounts input active kind lift enum index
    let tags := B.tag (d := l) (n := n) input active kind lift
    let ω := fun i => deckSample enum index (choice i,deck i)
    binEnergy (fun a => SeedIntervals.count (parallelPacks input).layout (jointBin input tags ω) a / copies -
      binMean input tags (sampleProb l n) a) =
    binEnergy (fun a : (Fin q → Deck l) × B.Bin => (∑ i, moved C i (choice i,deck i) a)/copies -
      (∑ i, motionMean (motionWeight (fun _ => indexedProbability index)) (moved C) i a)/copies) := by
  dsimp only
  rw [← named_energy B enum]
  apply congrArg binEnergy
  funext a
  rw [B.joint_deck_count input active kind lift enum index choice deck a.1 a.2,
    B.deck_binMean input active kind lift enum index a.1 a.2,Nat.cast_sum]
  rfl

/-- A fixed circuit family reads the actual unshifted candidate histograms
and selects forward geometric samples. Its choices achieve (6.2) for the
joint physical bins, at the same level-independent gate constants as the
deck computation. -/
theorem compiledSample_frames :
    ∃ P Dg p : ℕ, 0 < P ∧ ∀ copies l w : ℕ, 0 < copies → 1 ≤ l → P < 2^w →
      ∃ f : VPVNP.VerifierNetwork.Frame (PackTables B.Bin q l m w copies) (PackTracePins B.Bin q l m w copies),
        f.size ≤ 1+copies*(Fintype.card (Cube D → Deck l)*Dg*(l+w+1)^p) ∧
        ∀ {Port : Type} {bits : Port → ℕ} {K : Type*} (input : Fin copies → Pack D Port bits K)
          (active : ∀ i, (input i).layout.Edge → Bool) (kind : Active input active → B.types)
          (lift : Active input active → Cube D → gamma 1) (z : PackTables B.Bin q l m w copies → Bool)
          (H : ℕ), tableCount z = B.deckCounts input active kind lift enum index →
          (∀ i j b g, B.deckCounts (d := l) input active kind lift enum index i j b g ≤ H) →
          packRunWidth (Fintype.card (Cube D → Deck l)) P copies H ≤ w →
          ∃ (choice : Fin copies → Fin m) (deck : Fin copies → Fin q → Deck l),
            let tags := B.tag (d := l) (n := n) input active kind lift
            let ω := fun i => deckSample enum index (choice i,deck i)
            (∀ i j, f.eval z (.inr (i,.inl j)) = true ↔ j = choice i) ∧
            (∀ i b, f.eval z (.inr (i,.inr b)) = keyWord q l (deck i) b) ∧
            (∀ b g, ParseBatchSort.value (fun s => f.eval z (.inl (.inl (b,g,s)))) =
              SeedIntervals.count (parallelPacks input).layout (jointBin input tags ω) (g ∘ enum.symm,b)) ∧
            ∀ R : ℝ, 0 ≤ R →
              (∀ i j, (Fintype.card (Cube D → Deck l) : ℝ) * binEnergy (fun a =>
                (SeedIntervals.count (input i).layout (tags i ((index j).1,(index j).2,1)) a : ℝ)) ≤ R^2) →
              Real.sqrt (Fintype.card (Cube D → Deck l)) * Real.sqrt (binEnergy fun a =>
                SeedIntervals.count (parallelPacks input).layout (jointBin input tags ω) a / copies -
                binMean input tags (sampleProb l n) a) ≤ R / Real.sqrt copies := by
  let prob := indexedProbability index
  have hp (j) : 0 ≤ prob j := (PackedDeckMean.motionProbability_pos _ _ (index j)).le
  have hs : ∑ j, prob j = 1 := by
    obtain ⟨den,weights,hd,hs,_,he,_⟩ := PackedDeckMean.quaternion_candidate_numerators index
    have each (j : Fin m) : prob j = (weights j : ℚ)/den := he j
    simp_rw [each]
    rw [← Finset.sum_div,← Nat.cast_sum,hs,div_self (Nat.cast_ne_zero.mpr hd.ne')]
  obtain ⟨P,Dg,p,hP,make⟩ := packConcentration_frames B.Bin q m prob hp hs
  refine ⟨P,Dg,p,hP,?_⟩
  intro copies l w hk hl hw
  obtain ⟨f,hf,hout⟩ := make copies l w hk hl hw
  have hcard := card_names enum l
  refine ⟨f,by rwa [← hcard],?_⟩
  intro Port bits K input active kind lift z H hz hcounts hwidth
  obtain ⟨choice,deck,flags,keys,counts,_,bound⟩ := hout z H (by rwa [hz]) (by rwa [hcard])
  refine ⟨choice,deck,flags,keys,?_,?_⟩
  · intro b g
    rw [B.joint_deck_count input active kind lift enum index choice deck]
    simpa [hz] using counts b g
  · intro R hr hR
    have cap (i : Fin copies) (j : Fin m) : (Fintype.card (Fin q → Deck l) : ℝ) *
        binEnergy (fun a : (Fin q → Deck l) × B.Bin => (tableCount z i j a.2 a.1 : ℝ)) ≤ R^2 := by
      rw [hz,hcard]
      have hh := hR i j
      rw [← named_energy B enum] at hh
      exact hh
    have hbound := bound R hr cap
    rw [hz,hcard] at hbound
    rw [B.sampled_deviation_eq enum index input active kind lift choice deck]
    exact hbound

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenCompiledChildChoice
section
/-! # The compiled samples at the measured child midpoint radius -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Cover Cover.Frame Cover.AddressCircuit Hecke Crossing Epoch Packing PackMotions Framed
open scoped Classical BorderVNP.Epoch.Cube

variable {D q n m : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
    (index : Fin m ≃ PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)

set_option maxHeartbeats 1400000 in
/-- The physical samples chosen on the trace wires satisfy the exact
deviation hypothesis of the measured shortening step. Their radius constant
is chosen before the depth, fan-in, count width, and children. -/
theorem compiledChildSample_frames :
    ∃ N P C e : ℕ, 0 < P ∧ ∀ d k w : ℕ, 0 < d → ∀ hk : 0 < k, P < 2^w →
      ∃ f : VPVNP.VerifierNetwork.Frame (PackTables B.Bin q (d+1) m w k) (PackTracePins B.Bin q (d+1) m w k),
        f.size ≤ 1+k*(Fintype.card (Cube D → Deck (d+1))*C*(d+1+w+1)^e) ∧
        ∀ {Port : Type} {bits : Port → ℕ} {K : Type*} (child : Fin k → PlacedPack D Port bits K (Cube D) (d+2*n)),
          let input := fun i => (child i).pack
          let active := fun i => (child i).active
          ∀ (L : Labels B input active (childSites (d := d) (n := n) child)),
            (∀ i c, (child i).active c = true → dist ((child i).midpoint c) ((child i).site ((child i).pack.layout.src c)) ≤
              dist ((child i).site ((child i).pack.layout.src c)) ((child i).site ((child i).pack.layout.dst c))/2) →
            ∀ (z : PackTables B.Bin q (d+1) m w k → Bool) (H : ℕ),
              tableCount z = B.deckCounts input active L.kind L.lift enum index →
              (∀ i j b g, B.deckCounts (d := d+1) input active L.kind L.lift enum index i j b g ≤ H) →
              packRunWidth (Fintype.card (Cube D → Deck (d+1))) P k H ≤ w →
              ∃ (choice : Fin k → Fin m) (deck : Fin k → Fin q → Deck (d+1)),
                let tags := B.tag (d := d+1) (n := n) input active L.kind L.lift
                let ω := fun i => deckSample enum index (choice i,deck i)
                (∀ i j, f.eval z (.inr (i,.inl j)) = true ↔ j = choice i) ∧
                (∀ i b, f.eval z (.inr (i,.inr b)) = keyWord q (d+1) (deck i) b) ∧
                (∀ b g, ParseBatchSort.value (fun s => f.eval z (.inl (.inl (b,g,s)))) =
                  SeedIntervals.count (parallelPacks input).layout (jointBin input tags ω) (g ∘ enum.symm,b)) ∧
                Real.sqrt (Fintype.card (Cube D → Deck (d+1))) * Real.sqrt (binEnergy fun a =>
                  SeedIntervals.count (parallelPacks input).layout (jointBin input tags ω) a / k -
                  binMean input tags (sampleProb (d+1) n) a) ≤
                  (N : ℝ)*PlacedStep.childMaximum child hk / Real.sqrt k := by
  obtain ⟨N,energy⟩ := B.child_sample_energy n
  obtain ⟨P,C,e,hP,make⟩ := B.compiledSample_frames enum index
  refine ⟨N,P,C,e,hP,?_⟩
  intro d k w hd hk hw
  cases d with
  | zero => omega
  | succ d =>
    obtain ⟨f,hf,choose⟩ := make k (d+2) w hk (by omega) hw
    refine ⟨f,hf,?_⟩
    intro Port bits K child input active L hm z H hz hcounts hwidth
    obtain ⟨j,deck,flags,keys,counts,dev⟩ := choose input active L.kind L.lift z H hz hcounts hwidth
    let X := PlacedStep.childMaximum child hk
    have hX (i : Fin k) : (child i).concentration ≤ X := Finset.le_sup'
      (s := (Finset.univ : Finset (Fin k))) (fun i => (child i).concentration) (Finset.mem_univ i)
    have hX₀ : 0 ≤ X := ((child ⟨0,hk⟩).nonneg.2).trans (hX ⟨0,hk⟩)
    refine ⟨j,deck,flags,keys,counts,dev ((N : ℝ)*X) (mul_nonneg (Nat.cast_nonneg _) hX₀) ?_⟩
    intro i a
    exact (energy d child L hm i ((index a).1,(index a).2,1)).trans (pow_le_pow_left₀
      (mul_nonneg (Nat.cast_nonneg N) (child i).nonneg.2) (mul_le_mul_of_nonneg_left (hX i) (Nat.cast_nonneg N)) 2)

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicPopulationCandidatePhysicalTables
section
/-! # The deck selector's candidate tables on actual joined cables

All packs share one endpoint join. Partitioning stable row names by their
original owner counts every reserved row exactly once in the gate bound.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Cover.Frame Cover.AddressCircuit Epoch Crossing Packing PreparedBins PackMotions
open PublicPopulation ParseBatchSort Hecke
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D q n m : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
    (perm : Fin m → Equiv.Perm (Cube D)) (word : Fin m → ProductSample (lattice 1) elliptic (Cube D) n)

/-- The disjoint row fibers account for exactly the reserved cable names. -/
theorem candidateRows_card {E copies : ℕ} (home : Fin E → Fin copies) :
    ∑ i, Fintype.card {u // home u=i} = E := by
  simpa only [Fintype.card_sigma,Fintype.card_fin] using Fintype.card_congr (Equiv.sigmaFiberEquiv home)

set_option maxHeartbeats 1000000 in
/-- Every candidate in the selection table has the true width sum of its original pack.
The complete circuit precedes the physical labels and every execution of the selector. -/
theorem physicalPackTables_frames :
    ∃ A p : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d) {Data : Type*} [Fintype Data]
      (V E k w copies : ℕ) (home : Fin E → Fin copies)
      (field : FieldBit (↥S) (Cube D) (d+2*n+2*n) → Data),
      ∃ f : Frame (Classified Data (↥B.types) V E k w) (PackTables B.Bin q (d+2*n) m w copies),
        (∀ T : ℕ, E ≤ T → w ≤ Nat.clog 2 (T+1) →
          let vol := Fintype.card (Cube D → Deck (d+2*n))
          f.size ≤ 1 + (E+copies*(vol+1))*A*(Nat.clog 2 (T+vol+2)+1)^p) ∧
        ∀ {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
          (active : ∀ i, (input i).layout.Edge → Bool)
          (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
          (L : Labels B input active sites) (rows : (parallelPacks input).layout.Edge ↪ Fin E)
          (_ : ∀ e, home (rows e) = e.1) (x : Classified Data (↥B.types) V E k w → Bool),
          PhysicalReads B enum (by omega) field input active sites L rows x →
          let bin := fun i j => candidateTag B input active sites L i (perm j) (word j)
          (∀ i j b, SeedIntervals.count (input i).layout (bin i j) b < 2^w) →
          ∀ i j b (g : Fin q → Deck (d+2*n)),
            value (fun s => f.eval x (i,j,b,g,s)) =
              SeedIntervals.count (input i).layout (bin i j) (g ∘ enum.symm,b) := by
  obtain ⟨A,p,frames⟩ := packTables_frames B enum perm word
  refine ⟨A,p,?_⟩
  intro d hd Data instData V E k w copies home field
  let pins := fun i => candidatePins B enum (V := V) (k := k) (w := w) home i field
  obtain ⟨f,size,sem⟩ := frames d hd w copies pins
  refine ⟨f,?_,?_⟩
  · intro T hT hw vol
    have hr (i : Fin copies) : Fintype.card {u // home u=i} ≤ T := by
      exact (Fintype.card_subtype_le _).trans (by simpa only [Fintype.card_fin] using hT)
    simpa only [candidateRows_card] using size T hr hw
  · intro P bits K input active sites L rows owner x physical bin fits
    exact sem input active sites L (fun i => candidateSlot home i input rows owner) x
      (fun i => candidateReads_of_physical B enum home i field input rows owner active sites L x hd physical) fits

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenCompiledPhysicalSource
section
/-! # Calibrated-width candidate tables from classified physical cable records -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Cover.Frame Cover.AddressCircuit Epoch Crossing Packing PreparedBins PackMotions PublicPopulation Hecke
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

private noncomputable def nativeVolume (D l : ℕ) := Fintype.card (Cube D → Deck l)
private theorem nativeVolume_nat (D l : ℕ) : nativeVolume D l = Nat.card (Cube D → Deck l) :=
  Nat.card_eq_fintype_card.symm

open scoped BorderVNP.Epoch.Cube

private theorem nativeVolume_eq (D l : ℕ) : nativeVolume D l = Fintype.card (Cube D → Deck l) :=
  (nativeVolume_nat D l).trans Nat.card_eq_fintype_card

private theorem count_le_total {D : ℕ} {Port : Type*} {bits : Port → ℕ} (N : Network D Port bits)
    {Bin : Type} (tag : N.Edge → Option Bin) (b : Bin) : SeedIntervals.count N tag b ≤ ∑ e, N.width e := by
  rw [SeedIntervals.count_eq_sum]
  exact Finset.sum_le_sum fun _ _ => by split <;> omega

variable {D q n m : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
    (index : Fin m ≃ PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)

/-- The same physical candidate table works at every sufficiently wide word size. -/
theorem classifiedTablesAtWidth :
    ∃ A p : ℕ, ∀ (r l : ℕ) (hr : 1 ≤ r) (_ : l = r+2*n) (w copies : ℕ)
      {Data : Type*} [Fintype Data] (sites rows nameWidth : ℕ) (home : Fin rows → Fin copies)
      (field : FieldBit (↥S) (Cube D) (l+2*n) → Data),
      let vol := Fintype.card (Cube D → Deck l)
      ∃ f : Frame (Classified Data (↥B.types) sites rows nameWidth w) (PackTables B.Bin q l m w copies),
        (∀ T, rows ≤ T → w ≤ Nat.clog 2 (T+1) →
          f.size ≤ 1+(rows+copies*(vol+1))*A*(Nat.clog 2 (T+vol+2)+1)^p) ∧
        ∀ {Port : Type} {bits : Port → ℕ} {K : Type*} (input : Fin copies → Pack D Port bits K)
          (active : ∀ i, (input i).layout.Edge → Bool)
          (points : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (l+2*n))
          (L : Labels B input active points) (slot : (parallelPacks input).layout.Edge ↪ Fin rows)
          (_ : ∀ a, home (slot a) = a.1) (x : Classified Data (↥B.types) sites rows nameWidth w → Bool),
          PhysicalReads B enum (by omega) field input active points L slot x →
          ∀ H : ℕ, H < 2^w → (∀ i, (∑ a, (input i).layout.width a) ≤ H) →
          tableCount (f.eval x) = B.deckCounts input active L.kind L.lift enum index ∧
            ∀ i j b g, B.deckCounts (d := l) input active L.kind L.lift enum index i j b g ≤ H := by
  obtain ⟨A,p,tables⟩ := physicalPackTables_frames B enum (fun i => (index i).1) (fun i => (index i).2)
  refine ⟨A,p,?_⟩
  intro r l hr hl w copies Data instData sites rows nameWidth home field
  subst l
  intro vol
  obtain ⟨table,hs,he⟩ := tables r hr sites rows nameWidth w copies home field
  refine ⟨table,?_,?_⟩
  · intro T hrows hbits
    have h₁ : table.size ≤ 1+(rows+copies*(nativeVolume D (r+2*n)+1))*A*
        (Nat.clog 2 (T+nativeVolume D (r+2*n)+2)+1)^p := hs T hrows hbits
    rwa [nativeVolume_eq] at h₁
  · intro Port bits K input active points L slot own x reads H hH htotal
    have cap i j b : SeedIntervals.count (input i).layout
        (candidateTag B input active points L i (index j).1 (index j).2) b ≤ H :=
      (count_le_total (input i).layout _ _).trans (htotal i)
    constructor
    · funext i j b g
      exact he input active points L slot own x reads (fun i j b => (cap i j b).trans_lt hH) i j b g
    · intro i j b g
      exact cap i j (g ∘ enum.symm,b)

/-- Compute all candidate populations at the public score width. The physical
level is named separately from the depth used by the cleared motion program,
so the result also splices into a selector calibrated at a fixed depth offset. -/
theorem classifiedTablesAt :
    ∃ A p : ℕ, ∀ (r l : ℕ) (hr : 1 ≤ r) (_ : l = r+2*n) (P H copies : ℕ)
      {Data : Type*} [Fintype Data] (sites rows nameWidth : ℕ) (home : Fin rows → Fin copies)
      (field : FieldBit (↥S) (Cube D) (l+2*n) → Data),
      let vol := Fintype.card (Cube D → Deck l)
      let w := AddressCircuit.packWidth vol P copies H
      ∃ f : Frame (Classified Data (↥B.types) sites rows nameWidth w) (PackTables B.Bin q l m w copies),
        f.size ≤ 1+(rows+copies*(vol+1))*A*(Nat.clog 2 (packPadding rows vol P copies H+vol+2)+1)^p ∧
        ∀ {Port : Type} {bits : Port → ℕ} {K : Type*} (input : Fin copies → Pack D Port bits K)
          (active : ∀ i, (input i).layout.Edge → Bool)
          (points : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (l+2*n))
          (L : Labels B input active points) (slot : (parallelPacks input).layout.Edge ↪ Fin rows)
          (_ : ∀ a, home (slot a) = a.1) (x : Classified Data (↥B.types) sites rows nameWidth w → Bool),
          PhysicalReads B enum (by omega) field input active points L slot x →
          (∀ i, (∑ a, (input i).layout.width a) ≤ H) →
          tableCount (f.eval x) = B.deckCounts input active L.kind L.lift enum index ∧
            ∀ i j b g, B.deckCounts (d := l) input active L.kind L.lift enum index i j b g ≤ H := by
  obtain ⟨A,p,tables⟩ := classifiedTablesAtWidth B enum index
  refine ⟨A,p,?_⟩
  intro r l hr hl P H copies Data instData sites rows nameWidth home field vol w
  obtain ⟨table,hs,he⟩ := tables r l hr hl w copies sites rows nameWidth home field
  obtain ⟨hrows,hbits⟩ := packPadding_fits rows vol P copies H
  exact ⟨table,hs _ hrows hbits,fun input active points L slot own x reads htotal =>
    he input active points L slot own x reads H (packWidth_fits vol P copies H).2.1 htotal⟩

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicSelectorWord
section
/-!
# One public word for geometric counts and the conditional-choice scores

The charge comparisons square populations and multiply by the product-cover
volume. A fixed multiple of the common processor address width accommodates
these scores as well as the stable site and edge pointers. Its sorting pad
only enters the physical circuit size through its logarithm.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open TeamScales Cover.AddressCircuit

/-- The expanded per-tile record bound supplies the selector's maximum
candidate-cell count, including all currently uncharged physical cables. -/
theorem selector_count_bound {D : ℕ} {P Tile : Type*} [Fintype P] [Fintype Tile] {bits : P → ℕ}
    (N : Crossing.Network D P bits) (tile : N.Site → Tile) (prior payload : N.Site → ℕ) (cap n r : ℕ)
    (hc : ∀ t, localRecords N true prior payload (fun v => tile v=t) ≤ cap)
    (hv : Fintype.card Tile ≤ 2*n*r) (hl : cap ≤ 2*n*r) :
    (∑ e, N.width e) ≤ (2*n*r)^2 :=
  (totalWidth_le_records N tile prior payload cap hc).trans (by simpa [sq] using Nat.mul_le_mul hv hl)

/-- Numerical range of the actual candidate comparator, including its sorting
pad and the stable-row names passed through its public front end. -/
theorem selector_word_ranges (n r vol P fan H rows sites : ℕ)
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hvol : vol ≤ 2*n*r) (hp : P ≤ 2*n*r)
    (hk : fan ≤ 2*n*r) (hc : H ≤ (2*n*r)^2) (he : rows ≤ 2*n*r) (hv : sites ≤ 2*n*r) :
    let W := 60*logWidth r n
    let T := 2^W
    P < T ∧ H < T ∧ packRunWidth vol P fan H ≤ W ∧ rows ≤ T ∧ sites ≤ T ∧
      W ≤ Nat.clog 2 (T+1) ∧ Nat.clog 2 (T+vol+2)+1 ≤ W+3 := by
  intro W T
  let U := 2*n*r
  let L := logWidth r n
  have hU : 2 ≤ U := by dsimp [U]; nlinarith [Nat.mul_le_mul hn hr]
  have hu1 : 1 ≤ U := by omega
  have usq : U ≤ U^2 := by simpa [sq] using Nat.le_mul_of_pos_right U (by omega : 0 < U)
  have sCap : vol+P+fan+H+2 ≤ U^5 := by
    have five : 5 ≤ U^3 := (by decide : 5 ≤ (2:ℕ)^3).trans (Nat.pow_le_pow_left hU _)
    calc
      _ ≤ 5*U^2 := by change H ≤ U^2 at hc; omega
      _ ≤ U^3*U^2 := Nat.mul_le_mul_right _ five
      _ = _ := (pow_add U 3 2).symm
  have base : U ≤ 2^L := by
    rw [show L = Nat.clog 2 U from public_logWidth n r]
    exact Nat.le_pow_clog (by decide) _
  have logarithm : Nat.clog 2 (vol+P+fan+H+2) ≤ 5*L := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.mul_comm,pow_mul]
    exact sCap.trans (Nat.pow_le_pow_left base _)
  have pack : packWidth vol P fan H ≤ W :=
    (packWidth_le _ _ _ _).trans (by change 12*_ ≤ 60*L; omega)
  obtain ⟨pf,hf,run⟩ := packWidth_fits vol P fan H
  have lift : 2^packWidth vol P fan H ≤ T := Nat.pow_le_pow_right (by decide) pack
  have ulim : U ≤ T := base.trans (Nat.pow_le_pow_right (by decide) (by change L ≤ 60*L; omega))
  have pad : W ≤ Nat.clog 2 (T+1) :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mpr (Nat.lt_succ_self T) |>.le
  have depth : Nat.clog 2 (T+vol+2) ≤ W+2 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    change T+vol+2 ≤ T*4
    omega
  exact ⟨pf.trans_le lift,hf.trans_le lift,run.trans pack,he.trans ulim,hv.trans ulim,pad,by omega⟩

end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicWordRange
section
/-!
# The actual depth and sorting logarithms of a public stage

For stable row capacities bounded by the processor address range, the canonical
binary width holds every pointer and every multiplied population. The measured
congruence depth, product-address encoding, site catalog and optional pointer
bits then meet the common width hypotheses of the public histogram compiler.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open Cover Cover.AddressCircuit Epoch TeamScales PublicSegments PublicPopulation
open scoped Classical

/-- A checked population count from any bin is bounded by the expanded load
on the complete set of physical old sites. -/
theorem count_words {D : ℕ} {P T : Type*} {A : Type} [Fintype P] [Fintype T] {bits : P → ℕ}
    (N : Crossing.Network D P bits) (tile : N.Site → T) (prior payload : N.Site → ℕ) (cap μ V E : ℕ)
    (hc : ∀ t, localRecords N true prior payload (fun v => tile v=t) ≤ cap)
    (bin : N.Edge → Option A) (a : A) :
    μ * SeedIntervals.count N bin a < 2^wordSize V E μ (Fintype.card T) cap := by
  have total := totalWidth_le_records N tile prior payload cap hc
  have h : SeedIntervals.count N bin a ≤ ∑ e, N.width e := by
    rw [SeedIntervals.count_eq_sum]
    exact Finset.sum_le_sum fun e _ => by split <;> omega
  exact (Nat.mul_le_mul_left μ (h.trans total)).trans_lt (wordSize_fits V E μ (Fintype.card T) cap).2.2

/-- The sort width, high congruence input, and actual site data are simultaneously
at most a fixed multiple of log(2nr). `ptr` allows several width-sized pointer
columns to be carried in each physical site's public record. -/
theorem public_word_ranges (I : Type*) [Fintype I] [Nonempty I] (q tags bins nWord ptr : ℕ) (factor : ℕ := 3) :
    ∃ Z : ℕ, ∀ n r V E l w data, 1 ≤ n → 1 ≤ r →
      V+E+Fintype.card (I → Deck l)+1 ≤ r*n →
      w ≤ factor*logWidth r n →
      data ≤ tags+90*q*(l+2*nWord+1)+ptr*w →
      let W := Z*logWidth r n
      l+2*nWord+1 ≤ W ∧ Nat.clog 2 (V+2*E)+w+data+1 ≤ W ∧
        Nat.clog 2 (E+Fintype.card (I → Deck l)*bins)+(Nat.clog 2 bins+keyWidth q l)+w+1 ≤ W := by
  let Z := 20+factor+2*nWord+tags+90*q*(4+2*nWord)+factor*ptr+Nat.clog 2 (bins+1)+Nat.clog 2 bins+360*q
  refine ⟨Z,?_⟩
  intro n r V E l w data hn hr hrows hw hdata W
  let tiles := Fintype.card (I → Deck l)
  let L := logWidth r n
  have hL : 1 ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from public_logWidth n r]
    have hz : 2 ≤ 2*n*r := by nlinarith [Nat.mul_le_mul hn hr]
    exact (Nat.clog_mono_right 2 hz).trans' (by decide)
  have vr : V+E+tiles+1 ≤ 2*n*r := by
    change V+E+tiles+1 ≤ r*n at hrows
    nlinarith
  have index : Nat.clog 2 (V+2*E) ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from public_logWidth n r]
    apply Nat.clog_mono_right
    change V+E+tiles+1 ≤ r*n at hrows
    nlinarith
  have tileLog : Nat.clog 2 tiles ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from public_logWidth n r]
    exact Nat.clog_mono_right 2 (show tiles ≤ 2*n*r by omega)
  have depth := depth_le_clog_tiles I l
  change l ≤ Nat.clog 2 tiles+2 at depth
  have lL : l+1 ≤ 4*L := by omega
  have dn : l+2*nWord+1 ≤ (4+2*nWord)*L := by
    have := Nat.le_mul_of_pos_right (2*nWord) hL
    rw [Nat.add_mul]
    omega
  have dat : data ≤ (tags+90*q*(4+2*nWord)+factor*ptr)*L := by
    have old := Nat.mul_le_mul_left (90*q) dn
    have pointer := Nat.mul_le_mul_left ptr hw
    change w ≤ factor*L at hw
    change ptr*w ≤ ptr*(factor*L) at pointer
    have t := Nat.le_mul_of_pos_right tags hL
    nlinarith only [hdata,old,pointer,t]
  have sortLog : Nat.clog 2 (E+tiles*bins) ≤ Nat.clog 2 (bins+1)+L := by
    apply Nat.clog_le_of_le_pow
    have range : E+tiles*bins ≤ (bins+1)*(2*n*r) := by
      have ht : tiles ≤ 2*n*r := by omega
      nlinarith only [vr,Nat.mul_le_mul_left bins ht]
    rw [pow_add,show L = Nat.clog 2 (2*n*r) from public_logWidth n r]
    exact range.trans (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _))
  have kw : keyWidth q l ≤ 360*q*L := by
    change q*(30*(l+1)*3) ≤ _
    nlinarith only [Nat.mul_le_mul_left (90*q) lL]
  have logs := Nat.le_mul_of_pos_right (Nat.clog 2 (bins+1)) hL
  have binLog := Nat.le_mul_of_pos_right (Nat.clog 2 bins) hL
  change w ≤ factor*L at hw
  change _ ≤ Z*L ∧ _ ≤ Z*L ∧ _ ≤ Z*L
  change Nat.clog 2 (E+tiles*bins) ≤ _ at sortLog
  dsimp [Z]
  constructor
  · exact dn.trans (Nat.mul_le_mul_right L (by omega))
  constructor
  · calc
      _ ≤ L+factor*L+(tags+90*q*(4+2*nWord)+factor*ptr)*L+L := by omega
      _ = (tags+90*q*(4+2*nWord)+factor*ptr+factor+2)*L := by ring
      _ ≤ _ := Nat.mul_le_mul_right L (by omega)
  · change Nat.clog 2 (E+tiles*bins)+(Nat.clog 2 bins+keyWidth q l)+w+1 ≤ _
    calc
      _ ≤ (Nat.clog 2 (bins+1)*L+L)+(Nat.clog 2 bins*L+360*q*L)+factor*L+L := by omega
      _ = (Nat.clog 2 (bins+1)+Nat.clog 2 bins+360*q+factor+2)*L := by ring
      _ ≤ _ := Nat.mul_le_mul_right L (by omega)

/-- The same three-address word also holds both successor pointer arrays,
including the seed and band rectangles reserved at this very stage. -/
theorem successorPointers_fit {D m : ℕ} {K : Type*} [Field K] (e : Crossing.PaidIdentity K D m)
    (s : Shape) (V seeds bins r n : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hcap : s.volume V ≤ r*n) (hseeds : seeds ≤ V*bins) (hfixed : sewFactor e bins ≤ n) :
    StaticRows.siteCapacity e s.sites seeds ≤ 2^(3*logWidth r n) ∧
      StaticRows.edgeCapacity e s.edges seeds ≤ 2^(3*logWidth r n) := by
  let U := 2*n*r
  have hU : 1 ≤ U := by dsimp [U]; nlinarith [Nat.mul_le_mul hn hr]
  have hnu : n ≤ U := by dsimp [U]; nlinarith [Nat.mul_le_mul_left n hr]
  have hsu : s.volume V ≤ U := hcap.trans (by dsimp [U]; nlinarith)
  have cap : (s.sew e seeds).volume V ≤ U^2 :=
    (Shape.sew_volume e s bins V seeds hseeds).trans ((Nat.mul_le_mul (hfixed.trans hnu) hsu).trans_eq (sq U).symm)
  have cube : U^2 ≤ 2^(3*logWidth r n) := by
    rw [public_logWidth, mul_comm 3 _,pow_mul]
    exact (Nat.pow_le_pow_right hU (by decide : 2 ≤ 3)).trans
      (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) 3)
  have ht := cap.trans cube
  change StaticRows.siteCapacity e s.sites seeds + StaticRows.edgeCapacity e s.edges seeds + V + 1 ≤ _ at ht
  omega

end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryRectangleRange
section
/-! # Address and level range for every actual epoch rectangle -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Crossing Shortening.PublicCapacity Shortening.PublicPopulation Cover Packing TeamScales Filter
open scoped Classical

/-- At a physical cover of depth z the true level and the sort addresses fit the
same logarithmic bound at both ends of each epoch. The fixed offset accounts
for a bounded number of extra congruence levels in a relative motion table. -/
theorem boundary_width (I : Type*) [Fintype I] [Nonempty I] {r n z d w : ℕ}
    (s : Shape) (extra factor : ℕ) (hr : 1≤r) (hn : 1≤n)
    (hvol : s.volume (Fintype.card (I → Deck z)) ≤ r*n) (hd : d ≤ z+extra)
    (hw : w ≤ factor*logWidth r n) :
    d+w+Nat.clog 2 (s.sites+2*s.edges+1)+3 ≤ (factor+extra+7)*logWidth r n := by
  let L := logWidth r n
  have hl : 1≤L := by
    change 1 ≤ logWidth r n
    rw [public_logWidth]
    exact (Nat.clog_mono_right 2 (by nlinarith [Nat.mul_le_mul hn hr] : 2≤2*n*r)).trans' (by decide)
  change s.sites+s.edges+Fintype.card (I → Deck z)+1 ≤ r*n at hvol
  have hsort : Nat.clog 2 (s.sites+2*s.edges+1) ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from public_logWidth n r]
    exact Nat.clog_mono_right 2 (by nlinarith only [hvol])
  have htile : Nat.clog 2 (Fintype.card (I → Deck z)) ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from public_logWidth n r]
    exact Nat.clog_mono_right 2 (by nlinarith only [hvol])
  have hz := depth_le_clog_tiles I z
  have he := Nat.le_mul_of_pos_right extra hl
  change w ≤ factor*L at hw
  change _ ≤ (factor+extra+7)*L
  rw [Nat.add_mul,Nat.add_mul]
  omega

/-- The true maximal rectangle volume (including the final rounded boundary)
lies within the processor address range uniformly in r. -/
theorem eventually_rectangle_range {α τ : ℝ} {g : ℕ} (hα : α<1/1000) (hτ : 0≤τ)
    (hg : 1≤g) (hsmall : τ*Real.logb 2 g ≤ α/10) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (r initial : ℕ), (initial:ℝ) ≤ A*(r*(n:ℝ)^(9/10:ℝ)) →
      g^(epochs τ n)*initial ≤ r*n := by
  filter_upwards [eventually_ge_atTop 1,
    ((tendsto_rpow_atTop (by norm_num : 0<(1/20:ℝ))).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop A]
    with n hn hA
  intro r initial hi
  change A ≤ (n:ℝ)^(1/20:ℝ) at hA
  have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
  have h := epoch_growth_le (by exact_mod_cast hg : 1≤(g:ℝ)) hn hτ hsmall
  have hpow := h.trans (Real.rpow_le_rpow_of_exponent_le hn' (show α/10≤1/20 by linarith))
  have hc : ((g:ℝ)^epochs τ n)*(initial:ℝ) ≤ (r:ℝ)*n := by
    calc
      _ ≤ (n:ℝ)^(1/20:ℝ)*(A*(r*(n:ℝ)^(9/10:ℝ))) := mul_le_mul hpow hi (by positivity) (by positivity)
      _ ≤ (n:ℝ)^(1/20:ℝ)*((n:ℝ)^(1/20:ℝ)*(r*(n:ℝ)^(9/10:ℝ))) := by gcongr
      _ = r*((n:ℝ)^(1/20:ℝ)*(n:ℝ)^(1/20:ℝ)*(n:ℝ)^(9/10:ℝ)) := by ring
      _ = _ := by
        rw [← Real.rpow_add (zero_lt_one.trans_le hn'),← Real.rpow_add (zero_lt_one.trans_le hn')]
        norm_num
  exact_mod_cast hc

/-- The original repeated-width grid uses one physical site per cover tile.
The number of children appears in the tree; widening the repeated bottom
channels does not allocate extra grid sites or extra grid cables. -/
theorem eventually_grid_volume (I : Type*) [Fintype I] [Nonempty I] (dirs : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let V := Fintype.card (I → Deck (CoverScale.initialDepth I r n+1))
      ((gridShape V dirs).volume V : ℝ) ≤ ((dirs:ℝ)+3)*(r*(n:ℝ)^(9/10:ℝ)) := by
  have large := ((tendsto_rpow_atTop (show 0<(9/10:ℝ) by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (CoverScale.sites I 1 : ℝ)
  filter_upwards [large] with n hbase
  intro r hr V
  change (CoverScale.sites I 1 : ℝ) ≤ (n:ℝ)^(9/10:ℝ) at hbase
  have hr' : 1≤(r:ℝ) := by exact_mod_cast hr
  have scale := (CoverScale.initial_sites I (r := r) (n := n)
    (hbase.trans (le_mul_of_one_le_left (by positivity) hr'))).2
  have hV : (V:ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) := by simpa [CoverScale.sites,V,Fintype.card_fun] using scale
  have hn : 1 ≤ V := Fintype.card_pos
  have hshape : ((gridShape V dirs).volume V : ℝ) ≤ ((dirs:ℝ)+3)*V := by exact_mod_cast grid_volume hn dirs
  exact hshape.trans (mul_le_mul_of_nonneg_left hV (by positivity))

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDirectoryAddressWidth
section
/-! # Word width of the real native directory traversal

The public array bases lie in the allocated workspace. Private descriptions occupy
reserved processor tails, and the cell report address gap is at most quadratic in the
processor size. These bounds suffice at the logarithmic native word width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open TeamScales

private theorem rounded_le_length {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : a ≤ 1) : width n a ≤ n := by
  apply Nat.floor_le_of_le
  exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) ha).trans_eq (Real.rpow_one _)

/-- The scalar room, including every original placement offset and live lookup,
follows from the actual rounded field lengths, the reserved directory tails, and the
two public workspace base addresses. -/
theorem directory_slot_word_room {slots : ℕ} {n r pb lb gap W : ℕ} {α ξ : ℝ} (dir : Layout) (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hα : 0 ≤ α) (hξ : 0 ≤ ξ) (teams : dir.teams ≤ n) (proc : dir.processors = r)
    (fields : dir.fields ≤ 2) (lit : dir.literal = literal α n) (linkEq : dir.link = link ξ dir.teams n)
    (sites : r ≤ dir.sites) (cover : dir.sites ≤ r*n) (block : dir.block = Packing.blockWidth slots dir.sites)
    (posSlots : 0 < slots) (literalSlots : r*dir.literal ≤ slots) (slotCap : slots ≤ r*n)
    (desc : dir.description ≤ dir.literal/2) (entries : dir.entries ≤ dir.teams*dir.sites)
    (tails : dir.entries*dir.description ≤ dir.teams*r*(dir.literal/2))
    (bases : pb ≤ 2*r*n ∧ lb ≤ 2*r*n) (extra : gap ≤ n^2) (word : 16*(logWidth r n+2) ≤ W) :
    let extent := 3*(r*n)^2
    width n (1/5)+gap+dir.entries*dir.description ≤ extent ∧
      wordBound (placementBound dir pb lb extent) < 2^W := by
  intro extent
  let U := r*n
  have hu : 1 ≤ U := one_le_mul_of_one_le_of_one_le hr hn
  have nU : n ≤ U := Nat.le_mul_of_pos_left _ hr
  have u2 : U ≤ U^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ hu
  have n2 : n^2 ≤ U^2 := Nat.pow_le_pow_left nU _
  have literalBound : dir.literal ≤ n := lit ▸ rounded_le_length hn (by linarith : 1-α/3 ≤ 1)
  have descBound := desc.trans (Nat.div_le_self ..)
  have tailN := (Nat.div_le_self dir.literal 2).trans literalBound
  have linkBound : (dir.teams-1)*dir.link ≤ n := linkEq ▸
    (exterior_links_le ξ dir.teams n).trans (rounded_le_length hn (by linarith))
  have stride : dir.stride ≤ 3*U := by
    have h := Nat.mul_le_mul fields (literalBound.trans nU)
    change dir.fields*dir.literal+(dir.teams-1)*dir.link ≤ _
    omega
  have teamSites : dir.teams*dir.sites ≤ U^2 := by rw [sq]; exact Nat.mul_le_mul (teams.trans nU) cover
  have total : dir.entries*dir.description ≤ U^2 := by
    refine tails.trans ?_
    rw [Nat.mul_assoc,sq]
    exact Nat.mul_le_mul (teams.trans nU) (Nat.mul_le_mul_left r tailN)
  have sitesPos : 0 < dir.sites := hr.trans sites
  have blockBounds : 0 < dir.block ∧ dir.block ≤ U := by
    rw [block]
    have fits : slots ≤ dir.sites * Packing.blockWidth slots dir.sites := (ceilDiv_le_iff_le_mul sitesPos).mp le_rfl
    have pos : 0 < Packing.blockWidth slots dir.sites := by
      by_contra! h
      have : Packing.blockWidth slots dir.sites = 0 := by omega
      rw [this,Nat.mul_zero] at fits
      omega
    exact ⟨pos,(ceilDiv_le_iff_le_mul sitesPos).mpr (slotCap.trans (Nat.le_mul_of_pos_left _ sitesPos))⟩
  have candidate : dir.candidates ≤ 8*U^2 := by
    apply (dir.candidates_le blockBounds.1 fields ?_ (proc ▸ sites) entries).trans (Nat.mul_le_mul_left _ teamSites)
    rw [proc,block]
    exact literalSlots.trans ((ceilDiv_le_iff_le_mul sitesPos).mp le_rfl)
  have locals : width n (1/5)+gap+dir.entries*dir.description ≤ extent := by
    have wsmall := rounded_le_length hn (by norm_num : (1/5:ℝ) ≤ 1)
    change _ ≤ 3*U^2
    omega
  refine ⟨locals,?_⟩
  have bb : placementBound dir pb lb extent ≤ 32*U^2 := by
    dsimp only [placementBound]
    have hp : pb ≤ 2*U := by simpa only [U,Nat.mul_assoc] using bases.1
    have hl : lb ≤ 2*U := by simpa only [U,Nat.mul_assoc] using bases.2
    have ext : extent = 3*U^2 := rfl
    rw [ext]
    omega
  let L := logWidth r n
  have ul : U ≤ 2^L := by
    rw [show L = Nat.clog 2 (2*n*r) from Shortening.PublicCapacity.public_logWidth ..]
    exact (show U ≤ 2*n*r by dsimp [U]; nlinarith).trans (Nat.le_pow_clog (by decide) _)
  have small : placementBound dir pb lb extent < 2^(2*L+6) := by
    have square := Nat.pow_le_pow_left ul 2
    rw [←pow_mul,Nat.mul_comm L 2] at square
    rw [pow_add]
    norm_num
    have pos := Nat.two_pow_pos (2*L)
    omega
  exact placement_word_room small (by change 16*(L+2) ≤ W at word; omega)

/-- The full rectangular processor slot reservation also satisfies the native word bound. -/
theorem directory_word_room {n r pb lb gap W : ℕ} {α ξ : ℝ} (dir : Layout) (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hα : 0 ≤ α) (hξ : 0 ≤ ξ) (teams : dir.teams ≤ n) (proc : dir.processors = r)
    (fields : dir.fields ≤ 2) (lit : dir.literal = literal α n) (linkEq : dir.link = link ξ dir.teams n)
    (sites : r ≤ dir.sites) (cover : dir.sites ≤ r*n) (block : dir.block = Packing.blockWidth (r*n) dir.sites)
    (desc : dir.description ≤ dir.literal/2) (entries : dir.entries ≤ dir.teams*dir.sites)
    (tails : dir.entries*dir.description ≤ dir.teams*r*(dir.literal/2))
    (bases : pb ≤ 2*r*n ∧ lb ≤ 2*r*n) (extra : gap ≤ n^2) (word : 16*(logWidth r n+2) ≤ W) :
    let extent := 3*(r*n)^2
    width n (1/5)+gap+dir.entries*dir.description ≤ extent ∧
      wordBound (placementBound dir pb lb extent) < 2^W := by
  have hLit : dir.literal ≤ n := lit ▸ rounded_le_length hn (by linarith : 1-α/3 ≤ 1)
  exact directory_slot_word_room dir hn hr hα hξ teams proc fields lit linkEq sites cover block
    (Nat.mul_pos hr hn) (Nat.mul_le_mul_left r hLit) le_rfl desc entries tails bases extra word

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI
end
end
end

-- CLEAN MODULE OAI.Compact.P093
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.CubeTeamOwnedDiagonalRole
section


/-! # The complete native diagonal role on an authentic declaration

A repeated-symbol row draws its singleton bits from this team's private
tape. Its subsequent unsigned verifier reconstructs every coordinate of the
declared row. The protected inputs, scattered banks and all outer cursors
survive the two stages.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open Crossing Physical Physical.Owned Scatter Padding.Banks Tally
open RoutingISA RoutingISA.Owned RoutingISA.OwnedStages VPVNP.BurstRAM


variable {w n d blocks b h K s : ℕ} (A : Data n d blocks b h K s)

/-- The actual packets are below the tally descriptor and every real singleton
word is above it when the singleton bank starts after the descriptor and digits. -/
theorem checker_bank_protected (power header actual claimed frame : ℕ)
    (space : LocalRow.Space (⟨d,blocks,h*b,power,header,A.packetBase⟩ : OwnedRowSetup.Layout)
      w n b h K s frame actual claimed)
    (afterScratch : LocalRow.head (⟨d,blocks,h*b,power,header,A.packetBase⟩ : OwnedRowSetup.Layout)
      n b h K s+8+h ≤ A.singleBase) (x : ℕ) (hx : A.BankWord x) :
    LocalRow.Protected n h actual (LocalRow.head
      (⟨d,blocks,h*b,power,header,A.packetBase⟩ : OwnedRowSetup.Layout) n b h K s) x := by
  let l : OwnedRowSetup.Layout := ⟨d,blocks,h*b,power,header,A.packetBase⟩
  have lower : actual+(n+1) ≤ A.packetBase :=
    space.beforeClaim.trans ((Nat.le_add_right _ _).trans space.beforeBank)
  have bank : A.packetBase ≤ LocalRow.head l n b h K s := LocalRow.bank_le_head l n b h K s
  rcases hx with ⟨q,rfl⟩|⟨p,j,rfl⟩
  · have start : A.singleBase ≤ A.singleAddr q := by unfold Data.singleAddr; omega
    exact ⟨.inr (lower.trans (bank.trans ((Nat.le_add_right ..).trans
      ((Nat.le_add_right ..).trans (afterScratch.trans start))))),.inr (afterScratch.trans start)⟩
  · have start : A.packetBase ≤ A.packetAddr p := Nat.le_add_right ..
    have stop : A.packetAddr p+j.val < LocalRow.head l n b h K s := by
      rw [LocalRow.head_eq]
      exact (Nat.add_lt_add_left j.isLt _).trans_le (packet_end_le A p)
    exact ⟨.inr (lower.trans (start.trans (Nat.le_add_right ..))),.inl stop⟩

/-- The two native diagonal stages consume the exact local singleton tape,
write the authentic row into H[0], restore the caller's vertex and iteration
cursors, and agree with the true scatter on every physical bank address. -/
theorem diagonalRole_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (src : Set ℕ)
    (r : Bank w) (m : Memory w) (g : Fin d) (sel cross power header actual claimed : ℕ)
    (rows : Sym2 (Fin d) → Fin (n+1) → ℕ) :
    let l : OwnedRowSetup.Layout := ⟨d,blocks,h*b,power,header,A.packetBase⟩
    let D := A.single g g sel cross
    let desc := LocalRow.head l n b h K s
    let row := Sym2.mk g g
    let vals := subtotals itemRow (crossCount b s A.select) A.axis row
    let scattered := A.rowMem g g sel cross m
    Entry A.axis g g r → r 36 = DiagonalResidueRAM.word w sel → r 37 = DiagonalResidueRAM.word w cross →
    l.Loaded n (readings pub) (readings m) → OwnedStages.Protected l n (pub 0).val src →
    (pub 0).val+56 ∈ src → (pub 0).val+88 ∈ src →
    readings m ((pub 0).val+56) = d^(n+1) → readings m ((pub 0).val+88) = A.singleBase →
    SingleRoom w n d (blocks*(h*b)) (pub 0).val A.singleBase →
    (∀ (t : Fin (singlePairTrials n d)), D.selected t → ∀ j < blocks*(h*b),
      D.address t+j ∉ src ∧ D.address t+j < 2^w) →
    CheckImage l src n actual claimed rows m → passesLengths b s A.select (A.axis,rows) →
    LocalRow.Space l w n b h K s (readings pub 0) actual claimed →
    d^(n+1) ≤ 2^w → declarationCap n d blocks b h s < 2^w →
    desc+8+h ≤ A.singleBase → (∀ x ∈ src, LocalRow.Protected n h actual desc x) →
    TraceRun pub mac (diagonalRole n b h K s) r m (rowChoices D.selected D.localBits)
      (singleStageCost D + LocalRow.diagonalTicks n b h K s blocks A.axis g)
      (fun t mt => LocalRow.Return h actual desc (readings r) (readings scattered) vals (.ofWords t mt) ∧
        (∀ j : Fin (n+1), readings mt (actual+j.val) = rows row j) ∧
        (∀ x, A.BankWord x → mt x = scattered x) ∧ ∀ x ∈ src, mt x = m x) := by
  intro l D desc row vals scattered entry rs rc loaded protect fz fb zAt bankAt room dest image pass space labelFit capFit
    bankAfter sourceSafe
  have empty : D.crossingWords = [] := by simp only [D,Data.single,SingleRowData.crossingWords,ite_true]
  have prepared := D.preparedRow_of_streams src m (empty ▸ Resident.nil src m D.crossing) dest
  have eqMem : scattered = (D.before m (singlePairTrials n d)).2 := by
    simp only [scattered,Data.rowMem,dite_eq_right (lt_irrefl g),D]
  have keepSrc : ∀ x ∈ src, scattered x = m x := eqMem ▸ D.before_source m prepared _
  have im := image.transfer keepSrc
  have frame := protect.loaded loaded keepSrc
  have truth (j : Fin (n+1)) : vals j = rows row j := (pass.1 row j).symm
  have first := A.diagonalSide_run_words pub mac src r m g sel cross power header entry rs rc loaded space.frameFit
    prepared fz fb zAt bankAt room
  have next (u : Bank w) (mu : Memory w) (held : Keeps r u) (muEq : mu = scattered) :
      TraceRun pub mac (LocalRow.diagonalChecked n b h K s) u mu [] (LocalRow.diagonalTicks n b h K s blocks A.axis g)
        (fun t mt => LocalRow.Return h actual desc (readings r) (readings scattered) vals (.ofWords t mt) ∧
          (∀ j : Fin (n+1), readings mt (actual+j.val) = rows row j) ∧
          (∀ x, A.BankWord x → mt x = scattered x) ∧ ∀ x ∈ src, mt x = m x) := by
    subst mu
    have en := entry.keep held
    have ck := LocalRow.diagonalChecked_run pub mac u scattered l A.axis g b h K s actual claimed A.select rows
      frame im.actualAt im.claimedAt im.table space rfl labelFit capFit en.zero en.one en.axis en.left en.right
    apply (traceRun_unsigned (ck.complete truth) (LocalRow.diagonalChecked_unsigned n b h K s)).mono le_rfl
    intro t mt ret
    refine ⟨⟨ret.vertex.trans (congrArg Fin.val (held 7 (by decide))),
      ret.cursor.trans (congrArg Fin.val (held 22 (by decide))),
      ret.bound.trans (congrArg Fin.val (held 23 (by decide))),ret.row,ret.outside⟩,
      fun j => (ret.row j).trans (truth j),fun x hx => Fin.ext (ret.outside x ?_),fun x hx => ?_⟩
    · exact checker_bank_protected A power header actual claimed _ space bankAfter x hx
    · exact (Fin.ext (ret.outside x (sourceSafe x hx))).trans (keepSrc x hx)
  simpa only [diagonalRole,List.append_nil] using first.seq (fun u mu ret => next u mu ret.1 ret.2.2.2)

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0368x0
section


-- SOURCE OAI.Computability.BorderVNP.CubeTeamDeclarationReturn
section
/-! # Recovering the unique declaration from the distributed native verifiers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA Cube.Physical Cube.Physical.Owned Cube.Tally VPVNP.BurstRAM TeamRowPrepare

variable {Team : Type*} {w n d blocks b h K s : ℕ}

/-- Actual ordered-visit histories, their propagated memory state, and the owner cell read
by the dispatch instruction. These data are independent of the selector tuple. -/
structure DispatchScans (owner : Fin d → Team) (pub : Team → Arg → Word w)
    (mac : Team → TeamOpcode.Macros w 8) (n b h K s : ℕ) where
  /-- The actual row dispatcher layout on each team. -/
  scanLayout : Team → Layout
  /-- All teams scan the same alphabet. -/
  dimension : ∀ team, (scanLayout team).d = d
  /-- Memory invariant at a real ordered-pair cursor. -/
  resident : Team → ℕ → Word w → Memory w → Prop
  /-- Native row-by-row history obtained from each team return. -/
  history : ∀ team, ∃ r m rows es t mt, resident team 0 (r 7) m ∧
    ReturnedRows (pub team) (mac team) (scanLayout team) (strictRole n b h K s) (diagonalRole n b h K s)
      0 r m rows es t mt
  /-- The memory invariant survives every reached native visit, including skipped rows. -/
  advance : ∀ team {q r m es t mt}, q < (scanLayout team).d*(scanLayout team).d → resident team q (r 7) m →
    ReadyRow (scanLayout team) (readings m) q (.ofWords r m) →
    Visit (pub team) (mac team) (scanLayout team) (strictRole n b h K s) (diagonalRole n b h K s) q r m es t mt →
    resident team (q+1) (t 7) mt
  /-- On the team assigned the first symbol, the actual owner probe identifies that team. -/
  owns : ∀ (x y : Fin d) {v : Word w} (m : Memory w), resident (owner x) (finProdFinEquiv (x,y)).val v m →
    readings m ((scanLayout (owner x)).ownerBase+x.val) = (scanLayout (owner x)).teamID

/-- The reached check states for a shared selector tuple in real team traversals. The
supplied facts concern only the addressed frame, table and selector words. -/
structure CheckedScans (owner : Fin d → Team) (pub : Team → Arg → Word w)
    (mac : Team → TeamOpcode.Macros w 8) (decl : LengthDeclaration n d)
    (select : Packet n d blocks → Selector n K h) (b s : ℕ) extends DispatchScans owner pub mac n b h K s where
  /-- Addressed checker entry and stored selector words produced by an actual strict scatter.
  Only the lower owner's canonical orientation is used to recover a strict row. -/
  strict : ∀ (p : Symbols d) {r m gs u mu},
    resident (owner p.val.1) (finProdFinEquiv p.val).val (r 7) m →
    ReadyRow (scanLayout (owner p.val.1)) (readings m) (finProdFinEquiv p.val).val (.ofWords r m) →
    Runs (pub (owner p.val.1)) (mac (owner p.val.1)) (OwnedStages.strictSide n b h K s) r m gs u mu →
    ∃ v : CheckAddresses, CheckWords blocks b h K s v (pub (owner p.val.1)) decl p.val.1 p.val.2 u mu ∧
      ∀ z : {z : Packet n d blocks // z.1.1 decl.1 = p}, SelectorRead.Stored (readings mu)
        (v.bank+packetIndex z.val*bankWidth n b h K s) (select z.val)
  /-- Addressed checker entry produced by an actual repeated-symbol scatter. -/
  diagonal : ∀ (x : Fin d) {r m gs u mu}, resident (owner x) (finProdFinEquiv (x,x)).val (r 7) m →
    ReadyRow (scanLayout (owner x)) (readings m) (finProdFinEquiv (x,x)).val (.ofWords r m) →
    Runs (pub (owner x)) (mac (owner x)) (OwnedStages.diagonalSide n) r m gs u mu →
    ∃ v : CheckAddresses, CheckWords blocks b h K s v (pub (owner x)) decl x x u mu

variable {owner : Fin d → Team} {pub : Team → Arg → Word w} {mac : Team → TeamOpcode.Macros w 8}
    {decl : LengthDeclaration n d} {select : Packet n d blocks → Selector n K h}

/-- At the row's canonical owner, the diagonal and strict return paths both force the
advertised vector. This holds even when the strict pair has the same owner at both ends. -/
theorem CheckedScans.row_counts (runs : CheckedScans owner pub mac decl select b s)
    (labels : d^(n+1) ≤ 2^w) (packets : packetTrials n d blocks*(h*s) < 2^w)
    (cap : declarationCap n d blocks b h s < 2^w) :
    ∀ row j, decl.2 row j = subtotals itemRow (crossCount b s select) decl.1 row j := by
  have canonical (x y : Fin d) (order : x ≤ y) : ∀ j, decl.2 (Sym2.mk x y) j =
      subtotals itemRow (crossCount b s select) decl.1 (Sym2.mk x y) j := by
    let q := finProdFinEquiv (x,y)
    let team := owner x
    have shape := runs.dimension team
    obtain ⟨r,m,_,_,_,_,init,path⟩ := runs.history team
    obtain ⟨a,ma,ys,u,mu,resident,ready,visit⟩ := path.visit_at (runs.resident team) init
      (fun range hm ready visit => runs.advance team range hm ready visit) q.val (Nat.zero_le _) (by rw [shape]; exact q.isLt)
    have de : q.val / (runs.scanLayout team).d = x.val := by
      rw [shape]; exact congrArg (fun z : Fin d × Fin d => z.1.val) (finProdFinEquiv.symm_apply_apply (x,y))
    have re : q.val % (runs.scanLayout team).d = y.val := by
      rw [shape]; exact congrArg (fun z : Fin d × Fin d => z.2.val) (finProdFinEquiv.symm_apply_apply (x,y))
    have owns : readings ma ((runs.scanLayout team).ownerBase+q.val/(runs.scanLayout team).d) = (runs.scanLayout team).teamID :=
      de ▸ runs.owns x y ma resident
    cases visit with
    | skip miss => exact (miss owns).elim
    | offDiagonal _ different run =>
      have hxy : x < y := lt_of_le_of_ne order (fun eqn => different (de.trans ((congrArg Fin.val eqn).trans re.symm)))
      let pair : Symbols d := ⟨(x,y),hxy⟩
      exact strictRole_counts decl select pair run (fun scatter => runs.strict pair resident ready scatter) labels packets cap
    | onDiagonal _ same run =>
      have eqn : x = y := Fin.ext (de.symm.trans (same.trans re))
      subst y
      exact diagonalRole_counts decl select x run (fun scatter => runs.diagonal x resident ready scatter) labels cap
  intro row
  induction row using Sym2.inductionOn with
  | _ x y =>
    rcases le_total x y with hxy | hyx
    · exact canonical x y hxy
    · rw [Sym2.eq_swap (a := x) (b := y)]; exact canonical y x hyx

/-- All team checks and an actual public-minimum return force both the physical declaration
and every supplied total cell. The public scanner may be any team with the parsed table. -/
theorem CheckedScans.passes (runs : CheckedScans owner pub mac decl select b s)
    (labels : d^(n+1) ≤ 2^w) (packets : packetTrials n d blocks*(h*s) < 2^w)
    (cap : declarationCap n d blocks b h s < 2^w)
    {p : Arg → Word w} {mc : TeamOpcode.Macros w 8} {r : Bank w} {m : Memory w} {es t mt}
    (minRun : Runs p mc CubeLengths.publicMinimum r m es t mt) (fit : CubeLengths.Fits w (readings p) (readings m))
    (shape : (CubeLengths.layout (readings p) (readings m)).entries = d*d*(n+1))
    (dim : (CubeLengths.layout (readings p) (readings m)).coordinates = n+1)
    (index : (CubeLengths.layout (readings p) (readings m)).chosen = decl.1.val)
    (table : CubeLengths.StoredRows (readings m) (CubeLengths.layout (readings p) (readings m)).claimed decl.2) :
    passesLengths b s select decl ∧ ∀ j : Fin (n+1),
      readings m ((CubeLengths.layout (readings p) (readings m)).totals+j.val) = ∑ row, decl.2 row j := by
  obtain ⟨least,totals⟩ := publicMinimum_return decl minRun fit shape dim index table
  exact ⟨(rows_and_minimum_iff owner b s select decl).mp ⟨fun _ _ _ => runs.row_counts labels packets cap _,least⟩,totals⟩

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamRawDeclaration
section
/-! # Recovering one global selector tuple from real canonical-owner returns -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.CellDispatch Physical Physical.Owned Tally Scatter TeamRowPrepare VPVNP.BurstRAM

variable {Team : Type*} {w n d blocks b h K s : ℕ}

/-- On a strict row its public selector word identifies every physical selector at that row.
Assignments on other rows do not enter this equality. -/
theorem equal_selectors_at {i : Fin (n+1)} {sym : Symbols d} {u v : Packet n d blocks → Selector n K h}
    (eqn : commonSelectors u i sym = commonSelectors v i sym) (p : Packet n d blocks) (row : p.1.1 i = sym) :
    u p = v p := by
  have decoded := (commonSelectors_decode u i sym).symm.trans ((congrArg
    (decodeSelectors n K h (packetVisits blocks i sym).length) eqn).trans (commonSelectors_decode v i sym))
  exact List.map_inj_left.mp (Option.some.inj decoded) p ((mem_packetVisits ..).mpr row)

/-- Raw-prefix evidence on actual scatter returns. Each canonical owner supplies its own
selector witnesses and the corresponding physically stored words; no global tuple is given. -/
structure RawScans (owner : Fin d → Team) (pub : Team → Arg → Word w)
    (mac : Team → TeamOpcode.Macros w 8) (decl : LengthDeclaration n d) (raw : Symbols d → List Bool)
    (blocks b h K s : ℕ) extends DispatchScans owner pub mac n b h K s where
  /-- The actual lower-owner strict scatter observed the received selector prefix and left
  its decoded fields in the final packet bank. -/
  strict : ∀ (p : Symbols d) {r m gs u mu},
    resident (owner p.val.1) (finProdFinEquiv p.val).val (r 7) m →
    ReadyRow (scanLayout (owner p.val.1)) (readings m) (finProdFinEquiv p.val).val (.ofWords r m) →
    Runs (pub (owner p.val.1)) (mac (owner p.val.1)) (OwnedStages.strictSide n b h K s) r m gs u mu →
    ∃ v : CheckAddresses, CheckWords blocks b h K s v (pub (owner p.val.1)) decl p.val.1 p.val.2 u mu ∧
      ∃ localSelect : Packet n d blocks → Selector n K h, raw p = commonSelectors localSelect decl.1 p ∧
        ∀ z : {z : Packet n d blocks // z.1.1 decl.1 = p}, SelectorRead.Stored (readings mu)
          (v.bank+packetIndex z.val*bankWidth n b h K s) (localSelect z.val)
  /-- Repeated-symbol scatters restore the corresponding native checker inputs. -/
  diagonal : ∀ (x : Fin d) {r m gs u mu}, resident (owner x) (finProdFinEquiv (x,x)).val (r 7) m →
    ReadyRow (scanLayout (owner x)) (readings m) (finProdFinEquiv (x,x)).val (.ofWords r m) →
    Runs (pub (owner x)) (mac (owner x)) (OwnedStages.diagonalSide n) r m gs u mu →
    ∃ v : CheckAddresses, CheckWords blocks b h K s v (pub (owner x)) decl x x u mu

variable {owner : Fin d → Team} {pub : Team → Arg → Word w} {mac : Team → TeamOpcode.Macros w 8}
    {decl : LengthDeclaration n d} {raw : Symbols d → List Bool}

/-- The square scan actually entered the lower owner's strict role for every increasing
symbol pair. Inverting the role sequence extracts the scatter's real chronological prefix. -/
theorem DispatchScans.strict_visit (scans : DispatchScans owner pub mac n b h K s) (p : Symbols d) :
    let team := owner p.val.1
    let q := (finProdFinEquiv p.val).val
    ∃ r m es u mu, scans.resident team q (r 7) m ∧ ReadyRow (scans.scanLayout team) (readings m) q (.ofWords r m) ∧
      Runs (pub team) (mac team) (OwnedStages.strictSide n b h K s) r m es u mu := by
  intro team q
  obtain ⟨r,m,_,_,_,_,start,returned⟩ := scans.history team
  have inRange : q < (scans.scanLayout team).d*(scans.scanLayout team).d := by
    rw [scans.dimension]; exact (finProdFinEquiv p.val).isLt
  obtain ⟨v,mv,_,y,my,reachable,ready,visit⟩ := returned.visit_at (scans.resident team) start
    (fun range hm h v => scans.advance team range hm h v) q (Nat.zero_le _) inRange
  have left : q/(scans.scanLayout team).d = p.val.1.val := by
    rw [scans.dimension]; exact congrArg (fun a : Fin d × Fin d => a.1.val) (finProdFinEquiv.symm_apply_apply p.val)
  have right : q%(scans.scanLayout team).d = p.val.2.val := by
    rw [scans.dimension]; exact congrArg (fun a : Fin d × Fin d => a.2.val) (finProdFinEquiv.symm_apply_apply p.val)
  have owns := scans.owns p.val.1 p.val.2 mv reachable
  cases visit with
  | skip miss => exact (miss (left ▸ owns)).elim
  | onDiagonal _ same => exact ((ne_of_lt p.property) (Fin.ext (left.symm.trans (same.trans right)))).elim
  | offDiagonal _ _ run =>
    obtain ⟨es,u,mu,_,_,scatter,_⟩ := seq_split run
    exact ⟨v,mv,es,u,mu,reachable,ready,scatter⟩

/-- Native lower-owner returns give one unique global selector function. Its row prefixes
agree with the delivered words, and its values inhabit all the reached physical checker
banks, including after both singleton orientations and the vertex-directory stage. -/
theorem RawScans.recover (scans : RawScans owner pub mac decl raw blocks b h K s) :
    ∃! u : Packet n d blocks → Selector n K h,
      (∀ p : Symbols d, raw p = commonSelectors u decl.1 p) ∧ Nonempty (CheckedScans owner pub mac decl u b s) := by
  have valid (p : Symbols d) : (decodeSelectors n K h (packetVisits blocks decl.1 p).length (raw p)).isSome := by
    obtain ⟨_,_,_,_,_,resident,ready,run⟩ := scans.toDispatchScans.strict_visit p
    obtain ⟨_,_,localSelect,he,_⟩ := scans.strict p resident ready run
    rw [he,commonSelectors_decode]
    rfl
  obtain ⟨u,words,unique⟩ := (validPrefixes_iff_existsUnique decl.1 raw).mp valid
  refine ⟨u,⟨words,⟨{ toDispatchScans := scans.toDispatchScans, strict := ?_, diagonal := scans.diagonal }⟩⟩,
    fun v hv => unique v hv.1⟩
  intro p r m gs y my resident ready run
  obtain ⟨v,data,localSelect,he,stored⟩ := scans.strict p resident ready run
  exact ⟨v,data,fun z => equal_selectors_at (he.symm.trans (words p)) z.val z.property ▸ stored z⟩

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamScheduledMinimum
section
/-! # The minimum check on columns materialized by the signed evaluator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA Cube.Physical VPVNP.BurstRAM

/-- Exact columns in the actual output of the declaration parser. Every summand is the
word at the matching dense-array offset, including padding zeros. -/
theorem columns_of_decoded (dyn : HeaderDecode.Layout) (l : CubeLengths.Layout) (initial : ℕ → ℕ)
    (dense : l.claimed = dyn.dense) (target : l.totals = dyn.totals) (dim : l.coordinates = dyn.a)
    (separate : dyn.dense+dyn.entries ≤ dyn.totals ∨ dyn.totals+dyn.a ≤ dyn.dense) :
    CubeLengths.ColumnsAgree l (dyn.finalImage initial) (dyn.d*dyn.d) := by
  intro j hj
  have hj' : j < dyn.a := dim ▸ hj
  rw [target,dyn.finalTotal initial hj']
  unfold CubeLengths.columnPrefix
  rw [dim,dense]
  apply Finset.sum_congr rfl
  intro k hk
  apply (dyn.finalEntry initial ?_ separate).symm
  calc k*dyn.a+j < (k+1)*dyn.a := by rw [Nat.add_mul]; omega
       _ ≤ _ := Nat.mul_le_mul_right _ (Finset.mem_range.mp hk)

/-- Every schedule return of the header decoder and the following minimum check forces
all total words and the first minimum. The native decoder writes these sums itself. -/
theorem scheduledMinimum_return {w n d : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (decl : LengthDeclaration n d) (dyn : HeaderDecode.Layout) {r : Bank w} {m : Memory w}
    {es u mu fs t mt} (decode : Runs pub mac HeaderDecode.program r m es u mu)
    (minimum : Runs pub mac CubeLengths.minimum u mu fs t mt)
    (fits : HeaderDecode.Fits dyn w) (atFrame : HeaderDecode.AtFrame dyn (readings pub) (readings m))
    (primary : readings pub 0+63 < 2^w) (header : dyn.header+12 < 2^w) (totalsRoom : dyn.totals+dyn.a ≤ 2^w)
    (separate : dyn.dense+dyn.entries ≤ dyn.totals ∨ dyn.totals+dyn.a ≤ dyn.dense)
    (sumRoom : dyn.d*dyn.d*dyn.cap < 2^w) (radix : dyn.d = d) (axes : dyn.a = n+1) :
    let l := CubeLengths.layout (readings pub) (readings mu)
    CubeLengths.Fits w (readings pub) (readings mu) → l.claimed = dyn.dense → l.totals = dyn.totals →
      l.coordinates = dyn.a → l.chosen = decl.1.val → CubeLengths.StoredRows (readings mu) l.claimed decl.2 →
      decl.1 = firstMinimum (fun j => ∑ row, decl.2 row j) ∧
        ∀ j : Fin (n+1), readings mu (l.totals+j.val) = ∑ row, decl.2 row j := by
  intro l fit dense target dim index table
  have img : readings mu = dyn.finalImage (readings m) := ((HeaderDecode.program_run dyn r m fits atFrame
    primary header totalsRoom separate sumRoom).sound decode).2
  have columns : CubeLengths.ColumnsAgree l (readings mu) (d*d) := by
    rw [img,← radix]
    exact columns_of_decoded dyn l (readings m) dense target dim separate
  have least := ((CubeLengths.minimum_run (mac := mac) u mu fit).sound minimum).1
  exact ((CubeLengths.public_iff table (dim.trans axes) index).mp ⟨columns,least⟩).symm

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamOwnedRole
section
/-! # Executing and verifying one actual strict endpoint role -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.Owned RoutingISA.OwnedStages Physical Physical.Owned Tally Scatter VPVNP.BurstRAM

variable {w n d blocks b h K s : ℕ}

/-- Data recovered after the real scatter, vertex directory append and coordinate checks.
The intermediate memory witnesses the packet-bank writes used by the verifier. -/
structure StrictReturn (D : PacketRowData n d blocks b h K s) (A : SideData n d blocks b h)
    (src : Set ℕ) (actual : ℕ) (r : Bank w) (m : Memory w) (t : Bank w) (mt : Memory w) : Prop where
  /-- Both reserved ordinal registers retain their incoming values. -/
  cursors : readings t 22 = readings r 22 ∧ readings t 23 = readings r 23
  /-- The physical append cursor records the complete half-cube directory. -/
  vertex : readings t 7 = A.out+(2*blocks*(d.choose 2)^n)*(3*2^n)
  /-- Every read-only source for this or a later endpoint retains its actual word. -/
  source : ∀ a ∈ src, mt a = m a
  /-- Intermediate bank, terminal checker state and all protected memory words. -/
  stages : ∃ u mu, SideResult D A src r m u mu ∧
    LocalRow.Return h actual (LocalRow.head (layout D A.power A.header) n b h K s)
      (readings u) (readings mu)
      (subtotals itemRow (crossCount b s D.select) D.axis (Sym2.mk D.pair.val.1 D.pair.val.2))
      (.ofWords t mt)

/-- The actual strict endpoint stage consumes its genuine local choice stream and
passes the real row test for an authentic declaration. The selectors used in the
test come from the packet bank written by this very execution. -/
theorem strictRole_run {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {src : Set ℕ}
    (D : PacketRowData n d blocks b h K s) (A : SideData n d blocks b h) (r : Bank w) (m : Memory w)
    (ready : SideReady D A pub src r m) (actual claimed : ℕ) (rows : Sym2 (Fin d) → Fin (n+1) → ℕ)
    (input : CheckImage (layout D A.power A.header) src n actual claimed rows m)
    (space : LocalRow.Space (layout D A.power A.header) w n b h K s (readings pub 0) actual claimed)
    (labelsFit : d^(n+1) ≤ 2^w) (packetFit : packetTrials n d blocks*(h*s) < 2^w)
    (capFit : declarationCap n d blocks b h s < 2^w)
    (auth : passesLengths b s D.select (D.axis,rows))
    (directorySep : ∀ a ∈ src, a < A.out ∨ A.out+(2*blocks*(d.choose 2)^n)*(3*2^n) ≤ a)
    (checkSep : ∀ a ∈ src, LocalRow.Protected n h actual
      (LocalRow.head (layout D A.power A.header) n b h K s) a) :
    TraceRun pub mac (strictRole n b h K s) r m (rowChoices packetTrialValid D.choices)
      (sideCost D A + LocalRow.strictTicks n b h K s blocks D.axis D.pair)
      (StrictReturn D A src actual r m) := by
  let L := layout D A.power A.header
  have tail (u : Bank w) (mu : Memory w) (side : SideResult D A src r m u mu) :
      TraceRun pub mac (LocalRow.strictChecked n b h K s) u mu [] (LocalRow.strictTicks n b h K s blocks D.axis D.pair)
        (StrictReturn D A src actual r m) := by
    have keep (a : ℕ) (ha : a ∈ src) : mu a = m a := by
      rcases directorySep a ha with below | above
      · exact side.source a ha below
      · exact side.above a ha above
    have im := input.transfer keep
    have loaded := ready.protect.loaded ready.loaded keep
    have old (j : Reg) (hj : Control j) (hne : j ≠ 7) : readings u j = readings r j :=
      congrArg Fin.val (side.keep j hj hne)
    have stored (p : {p : Packet n d blocks // p.1.1 D.axis = D.pair}) :
        SelectorRead.Stored (readings mu) (L.bank + packetIndex p.val*bankWidth n b h K s) (D.select p.val) := by
      simpa only [L,layout,OwnedVertex.bankAt,ready.stride] using
        stored_after_strictSide ready side p.val p.property
    have checked := LocalRow.strictChecked_run pub mac u mu L D.axis D.pair b h K s actual claimed
      D.select rows loaded im.actualAt im.claimedAt im.table space rfl labelsFit packetFit capFit stored
      ((old 0 (by decide) (by decide)).trans ready.entry.zero)
      ((old 1 (by decide) (by decide)).trans ready.entry.one)
      ((old 4 (by decide) (by decide)).trans ready.entry.axis)
      ((old 14 (by decide) (by decide)).trans ready.entry.left)
      ((old 15 (by decide) (by decide)).trans ready.entry.right)
    have valid := checked.complete (fun j => (auth.1 (Sym2.mk D.pair.val.1 D.pair.val.2) j).symm)
    apply (traceRun_unsigned valid (LocalRow.strictChecked_unsigned n b h K s)).mono le_rfl
    intro t mt verified
    refine ⟨⟨verified.cursor.trans (old 22 (by decide) (by decide)),
      verified.bound.trans (old 23 (by decide) (by decide))⟩,verified.vertex.trans side.output,?_,u,mu,side,verified⟩
    intro a ha
    exact (Fin.ext (verified.outside a (checkSep a ha))).trans (keep a ha)
  simpa only [strictRole,List.append_nil] using (strictSide_run D A pub mac src r m ready).seq tail

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeTriple
section
/-! # The selected cube lookup triple produced by the actual strict-side emitter

Dense packet-trial rank and local half-cube rank are the two physical loop
indices. The selector ordinal comes from the packet's freshly scattered bits.
The vertex ordinal includes the orientation bit of the grouping coordinate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.Owned BorderVNP.Cube.Physical.VertexIndex
open BorderVNP.Cube.Tally BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open VPVNP.BurstRAM VPVNP.MotifBase RoutingISA RoutingISA.OwnedStages RoutingISA.OwnedVertex
open DiagonalTallyPacketEmit (Visit)
open scoped Classical

variable {n d blocks b h K s w : ℕ}

/-- A lookup visit with the packet's absolute bank address, genuine selected
term, vertex, attached demand words and incident supply words. -/
def visit (base stride : ℕ) (select : Packet n d blocks → Selector n K h)
    (demand : Packet n d blocks → Ends n → Fin (h*b) → Bool)
    (supply : (p : Packet n d blocks) → (e : Edge (n+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool)
    (pv : Packet n d blocks × Vertex (n+1)) : Visit n b h K s :=
  ⟨bankAt base stride pv.1,select pv.1,pv.2,demand pv.1,supply pv.1⟩

/-- Every three-word record in a chronological list of concrete visits. -/
def Stored (mem : ℕ → ℕ) (base : ℕ) (xs : List (Visit n b h K s)) : Prop :=
  ∀ i : Fin xs.length, (xs[i.val]).tripleAt mem (base+3*i.val)

/-- Protecting the addressed triple interval suffices for preserving every visit. -/
theorem Stored.preserve {x y : ℕ → ℕ} {base : ℕ} {xs : List (Visit n b h K s)} (records : Stored x base xs)
    (keep : ∀ a, base ≤ a → a < base+3*xs.length → y a=x a) : Stored y base xs := by
  intro i
  have idx := i.isLt
  obtain ⟨bank,sel,ver⟩ := records i
  exact ⟨(keep _ (by omega) (by omega)).trans bank,(keep _ (by omega) (by omega)).trans sel,
    (keep _ (by omega) (by omega)).trans ver⟩

/-- Adjacent directories concatenate in their native order. -/
theorem Stored.append {mem : ℕ → ℕ} {base : ℕ} {xs ys : List (Visit n b h K s)}
    (first : Stored mem base xs) (second : Stored mem (base+3*xs.length) ys) : Stored mem base (xs++ys) := by
  intro i
  by_cases left : i.val < xs.length
  · rw [List.getElem_append_left left]
    exact first ⟨_,left⟩
  · have bound : i.val < xs.length+ys.length := by simpa only [List.length_append] using i.isLt
    let j : Fin ys.length := ⟨i.val-xs.length,by omega⟩
    rw [List.getElem_append_right (by omega)]
    have addr : base+3*i.val=base+3*xs.length+3*j.val := by dsimp [j]; omega
    rw [addr]
    exact second j

variable (D : PacketRowData n d blocks b h K s) (A : SideData n d blocks b h)
variable {pub : Arg → Word w} {src : Set ℕ} {r t : Bank w} {m mt : Memory w}

local notation "reading" => visit D.base D.stride D.select D.demand D.supply

/-- The three words of the actual emitted record at a given dense rank match
all three fields requested by the vertex-table lookup. -/
theorem side_rank (ready : SideReady D A pub src r m) (result : SideResult D A src r m t mt)
    (i : Fin (CubeVisits.packets n d blocks*2^n)) :
    (reading (CubeVisits.atRank D.axis D.pair D.high blocks i)).tripleAt (readings mt) (A.out+3*i.val) := by
  obtain ⟨⟨pidx,j⟩,rfl⟩ := finProdFinEquiv.surjective i
  let trial := (densePacketEquiv D.axis D.pair).symm pidx
  let p := (packetRowEquiv D.axis D.pair trial).val
  let bank := bankAt D.base D.stride p
  let v := (owned p D.axis D.high j).val
  have positive : 1 < 2^w := by have := ready.singleFit.frameFit; omega
  have sel := (scattered_stored D A m positive ready.stride.ge ready.packetsBeforeSingletons p
    (packetRowEquiv D.axis D.pair trial).property).rank
  have index : selectedPrefix (blocks := blocks) D.axis D.pair trial.val.val = pidx.val :=
    (densePacketEquiv_val D.axis D.pair trial).symm.trans (congrArg Fin.val ((densePacketEquiv D.axis D.pair).apply_symm_apply pidx))
  have rank : (finProdFinEquiv (pidx,j)).val = pidx.val*2^n+j.val := by
    change j.val+2^n*pidx.val = _; ring
  have actual := rowImage_at D.axis D.pair D.high D.base D.stride (selectorWidth n K h) A.out
    (readings (scattered D A m)) trial.val trial.property j
  dsimp only at actual
  simp only [CubeVisits.atRank,Equiv.symm_apply_apply]
  change (reading (p,v)).tripleAt (readings mt) (A.out+3*(finProdFinEquiv (pidx,j)).val)
  rw [rank,result.image]
  rw [index] at actual
  exact ⟨actual.1,actual.2.1.trans sel,actual.2.2⟩

/-- The full half-cube directory written by one genuine strict-side native
return, including all real selectors, and including a possible empty packet row. -/
theorem side_stored (ready : SideReady D A pub src r m) (result : SideResult D A src r m t mt) :
    Stored (readings mt) A.out ((CubeVisits.row D.axis D.pair D.high blocks).map reading) := by
  intro i
  have hi : i.val < CubeVisits.packets n d blocks*2^n := by
    simpa only [List.length_map,CubeVisits.row,List.length_ofFn] using i.isLt
  simpa only [List.getElem_map,CubeVisits.row,List.getElem_ofFn] using side_rank D A ready result ⟨i.val,hi⟩

/-- The subsequent authentic declaration check preserves the directory. It
touches only its subtotal and temporary descriptor before the emitted records. -/
theorem strict_stored {actual : ℕ} (ready : SideReady D A pub src r m)
    (ret : StrictReturn D A src actual r m t mt)
    (subtotal : actual+(n+1) ≤ A.out) (scratch : LocalRow.head (layout D A.power A.header) n b h K s+8+h ≤ A.out) :
    Stored (readings mt) A.out ((CubeVisits.row D.axis D.pair D.high blocks).map reading) := by
  obtain ⟨u,mu,side,verified⟩ := ret.stages
  exact (side_stored D A ready side).preserve fun a lo _ =>
    verified.outside a ⟨.inr (subtotal.trans lo),.inr (scratch.trans lo)⟩

end FiniteEvaluator.CubeTriple

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamOwnedPositive
section
/-! # Event signs of the native owned-group traversal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA


private theorem mode_program_positive (xs : List Mode) : (program xs).positive = true := by
  have hc (a : Mode) : a.code.positive=true := by cases a <;> rfl
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [program,Code.positive,hc,ih,Bool.and_self]

private theorem scan_positive (key : Reg) (advance : Code) (ha : advance.positive=true)
    {k : ℕ} (branches : Fin k → Code) (hb : ∀ j,(branches j).positive=true) :
    (scan key advance branches).positive=true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [scan,Code.positive,hb,ha,ih (branches ∘ Fin.succ) (fun j ↦ hb j.succ),Bool.and_self]

private theorem lookup_positive (idx : Indexing) {k : ℕ} (branches : Fin k → Code)
    (hb : ∀ j,(branches j).positive=true) : (Indexing.lookup idx branches).positive=true := by
  have ha : (Indexing.advance idx).positive=true := by cases idx <;> rfl
  simp only [Indexing.lookup,Code.positive,scan_positive _ _ ha _ hb,Bool.and_self]

/-- Positive signs for every packet mode and selector dispatch branch. -/
theorem ownedPacket_positive (n b h K s : ℕ) : (ownedPacket n b h K s).positive=true := by
  have dp : (scatterPacket n b h K s).positive=true := by
    unfold scatterPacket dispatch
    apply lookup_positive
    intro k
    apply lookup_positive
    intro i
    simp only [ownerCode,Code.positive,mode_program_positive,Bool.and_self]
  simp only [ownedPacket,ownedPrefix,copySelectors,Code.positive,dp,mode_program_positive,
    show startPacket.positive=true by decide,show decodeOwner.positive=true by decide,Bool.and_self]

end Cube.Scatter

namespace Cube.TeamRows

open RoutingISA BorderVNP.Cube.Scatter


private theorem positive_of_unsigned {c : Code} (hc : c.unsigned = true) : c.positive = true := by
  induction c <;> simp_all [Code.unsigned,Code.positive]

/-- Every event of the compiled group traversal, including the local binary
guesses in its packet and singleton rows, has positive sign. -/
theorem ownedGroups_positive (n b h K s : ℕ) : (ownedGroups n b h K s).positive=true := by
  have pf (k : ℕ) : (Owned.packetFilter k).positive=true := by
    induction k with
    | zero => rfl
    | succ k ih => change (true && ((Owned.packetFilter k).positive && true))=true; rw [ih]; rfl
  have sf (k : ℕ) : (OAI.Computability.BorderVNP.RoutingISA.Owned.singleTail k).positive=true := by
    induction k with
    | zero => rfl
    | succ k ih => change (true && (true && (OAI.Computability.BorderVNP.RoutingISA.Owned.singleTail k).positive))=true; rw [ih]; rfl
  have pc : (Owned.packetCandidate n).positive=true := by
    change (true && (Owned.packetFilter n).positive) = true
    rw [pf]; rfl
  have sc : (Owned.singleCandidate n).positive=true := by
    change (true && (true && (OAI.Computability.BorderVNP.RoutingISA.Owned.singleTail n).positive)) = true
    rw [sf]; rfl
  have lit (x : ℕ) : (Constants.literal (Constants.digits x)).positive=true :=
    positive_of_unsigned (Constants.literal_unsigned _).1
  have pa : (OwnedRowSetup.parameters n b h K s).positive=true := by
    simp only [OwnedRowSetup.parameters,Code.block,Code.positive,lit,Bool.and_self]
  have ph (x : ℕ) : (LocalRow.pushLiteral x).positive=true := by
    simp only [LocalRow.pushLiteral,Code.positive,lit,show (LocalRow.push 58).positive=true by decide,Bool.and_self]
  simp only [ownedGroups,startVertices,finishVertices,scan,body,select,strictRole,diagonalRole,
    OwnedStages.strictSide,OwnedStages.diagonalSide,OwnedStages.strictScatter,OwnedStages.packetStage,
    OwnedStages.doubleStage,OwnedStages.singleStage,OwnedRowSetup.packet,OwnedVertex.vertexRow,
    Owned.rowLoop,LocalRow.strictChecked,LocalRow.diagonalChecked,LocalRow.setup,LocalRow.prime,LocalRow.metadata,
    DeclaredRow.strict,SingleTally.oriented,SingleTally.row,Code.block,Code.positive,pc,sc,pa,
    ownedPacket_positive,ph,Bool.and_self,Bool.and_true,Bool.true_and]
  rfl

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0367x2
section


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPaddingBanksPast
section
/-! # Direct chronological bank invariant on the actual returned native memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding.Banks

open Physical HostAddress TeamRows RoutingISA VPVNP.BurstRAM

variable {n blocks b h K s w : ℕ} {l : TeamRowPrepare.Layout} (A : Data n l.d blocks b h K s)

/-- Every owned local view strictly before the native cursor is resident in this memory. -/
def Data.Past (owner : Fin l.d → ℕ) (q : ℕ) (m : Memory w) : Prop :=
  ∀ x : View n l.d blocks (h*b), owner (x.row A.axis).1 = l.teamID →
    (finProdFinEquiv (x.row A.axis)).val < q → A.Holds m x

/-- Empty prefix, for any input memory. -/
theorem Data.past_zero (owner : Fin l.d → ℕ) (m : Memory w) : A.Past (l := l) owner 0 m :=
  fun _ _ h0 => (Nat.not_lt_zero _ h0).elim

/-- The actual returned memory of an owned row extends the invariant. Only the
bank-word readback of the just-executed role is used. Its scratch contents are arbitrary. -/
theorem Data.Past.step {A : Data n l.d blocks b h K s} {owner : Fin l.d → ℕ}
    {m mt : Memory w} (q : Fin (l.d*l.d)) (old : A.Past (l := l) owner q.val m)
    (sel cross : ℕ) (sep : A.Separate) (hw : 0 < w)
    (words : ∀ a, A.BankWord a → mt a = A.rowMem (pairAt l.d q).1 (pairAt l.d q).2 sel cross m a) :
    A.Past (l := l) owner (q.val+1) mt := by
  intro x owned passed
  apply A.holds_of_words words
  by_cases eq : (finProdFinEquiv (x.row A.axis)).val = q.val
  · have atRow : pairAt l.d q = x.row A.axis := by
      change finProdFinEquiv.symm q = _
      rw [← Fin.ext eq,Equiv.symm_apply_apply]
    rw [atRow]
    exact A.row_hits sep hw sel cross m x
  · exact A.row_keeps sep hw _ _ sel cross m x (old x owned (by omega))

/-- A foreign row cannot be the designated row of any owned view; its actual skip
therefore advances the cursor without a memory change. -/
theorem Data.Past.skip {A : Data n l.d blocks b h K s} {owner : Fin l.d → ℕ} {m : Memory w}
    (q : Fin (l.d*l.d)) (old : A.Past (l := l) owner q.val m) (foreign : owner (pairAt l.d q).1 ≠ l.teamID) :
    A.Past (l := l) owner (q.val+1) m := by
  intro x owned passed
  apply old x owned
  by_contra! h
  have eq : finProdFinEquiv (x.row A.axis) = q := Fin.ext (by omega)
  have atRow : pairAt l.d q = x.row A.axis := by change finProdFinEquiv.symm q = _; rw [← eq,Equiv.symm_apply_apply]
  exact foreign (atRow ▸ owned)

/-- At the final cursor, the actual memories carrying this invariant have all physical
endpoint words in the padding verifier's address convention. -/
theorem Data.endBanks_of_past {Team : Type*} (group : Fin l.d → Team) (number : Team → ℕ)
    (pack singles : Team → ℕ) (mem : Team → Memory w) (hw : 0 < w)
    (past : ∀ t, (A.atTeam pack singles t).Past (l := {l with teamID := number t})
      (number ∘ group) (l.d*l.d) (mem t)) :
    EndBanks A.axis group pack singles (fun t => readings (mem t)) (fun q => A.value q.1.val q.2) A.demand K s := by
  apply A.endBanks_of_views hw
  intro t x hit
  exact past t x (congrArg number hit) (finProdFinEquiv (x.row A.axis)).isLt

end Cube.Padding.Banks

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedRawDoubleStage
section
/-! # Two addressed singleton orientations on unvalidated crossing words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical.Owned Cube.Scatter VPVNP.BurstRAM Owned CellDispatch


variable {w n : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- An actual addressed singleton stage has the row's write confinement, preserves the
outer control bank, and does not move the routed selector cursor. -/
theorem singleStage_raw_frame (l : OwnedRowSetup.Layout) (D : SingleRowData n l.d (l.blocks*l.bc))
    (src : Set ℕ) {r : Bank w} {m : Memory w} {es t mt} (entry : Entry D.axis D.left D.right r)
    (loaded : l.Loaded n (readings pub) (readings m)) (fits : l.Fits w n (readings pub 0))
    (frameZ : (pub 0).val+56 ∈ src) (frameB : (pub 0).val+88 ∈ src)
    (zAt : readings m ((pub 0).val+56) = l.d^(n+1)) (bankAt : readings m ((pub 0).val+88) = D.bank)
    (room : SingleRoom w n l.d (l.blocks*l.bc) (pub 0).val D.bank)
    (protect : ∀ k : Fin (singlePairTrials n l.d), D.selected k → ∀ x ∈ src,
      x < D.address k ∨ D.address k+l.blocks*l.bc ≤ x)
    (path : Runs pub mac (singleStage n) r m es t mt) :
    Keeps r t ∧ t 36 = r 36 ∧ ∀ x ∈ src, mt x = m x := by
  obtain ⟨_,u,mu,_,_,setup,loop⟩ := seq_split path
  obtain ⟨ready,_,width,held,im⟩ := ((OwnedRowSetup.single_run pub mac r m l D.axis D.left D.right loaded fits
    entry.zero entry.one entry.axis entry.left entry.right).asTest (by decide) |>.sound setup).2
  have hm : mu = m := funext fun a => Fin.ext (congrFun im a)
  subst mu
  obtain ⟨low,old,sel⟩ := singleLoop_raw_frame D src u m ready width frameZ frameB zAt bankAt room protect loop
  exact ⟨keeps_setup_loop held low,sel.trans (Fin.ext (held _ (by decide))),old⟩

private theorem swap_return {r : Bank w} {m : Memory w} {es t mt} (path : Runs pub mac OwnedRowSetup.swap r m es t mt) :
    Reversed r t ∧ mt = m := by
  obtain ⟨_,_,_,canonical,_,_,post⟩ := swapTrace pub mac r m
  obtain ⟨_,rfl,rfl⟩ := canonical.unique_of_deterministic (by decide) path
  exact post

/-- Both singleton orientations and the two real swaps keep every separated selector or
source cell intact. This statement allows arbitrary values throughout the crossing stream. -/
theorem doubleStage_raw_frame (l : OwnedRowSetup.Layout) (A B : SingleRowData n l.d (l.blocks*l.bc))
    (src : Set ℕ) {r : Bank w} {m : Memory w} {es t mt} (entry : Entry A.axis A.left A.right r)
    (axis : B.axis = A.axis) (left : B.left = A.right) (right : B.right = A.left) (sameBank : B.bank = A.bank)
    (loaded : l.Loaded n (readings pub) (readings m)) (fits : l.Fits w n (readings pub 0))
    (pframe : Protected l n (pub 0).val src) (frameZ : (pub 0).val+56 ∈ src) (frameB : (pub 0).val+88 ∈ src)
    (zAt : readings m ((pub 0).val+56) = l.d^(n+1)) (bankAt : readings m ((pub 0).val+88) = A.bank)
    (room : SingleRoom w n l.d (l.blocks*l.bc) (pub 0).val A.bank)
    (protectA : ∀ k : Fin (singlePairTrials n l.d), A.selected k → ∀ x ∈ src,
      x < A.address k ∨ A.address k+l.blocks*l.bc ≤ x)
    (protectB : ∀ k : Fin (singlePairTrials n l.d), B.selected k → ∀ x ∈ src,
      x < B.address k ∨ B.address k+l.blocks*l.bc ≤ x)
    (path : Runs pub mac (doubleStage n) r m es t mt) : Keeps r t ∧ t 36 = r 36 ∧ ∀ x ∈ src, mt x = m x := by
  obtain ⟨_,a,ma,_,_,runA,afterA⟩ := seq_split path
  obtain ⟨_,c,mc,_,_,flipA,afterFlip⟩ := seq_split afterA
  obtain ⟨_,z,mz,_,_,runB,flipB⟩ := seq_split afterFlip
  obtain ⟨keepA,selA,oldA⟩ := singleStage_raw_frame l A src entry loaded fits frameZ frameB zAt bankAt room protectA runA
  obtain ⟨swapA,memA⟩ := swap_return flipA
  subst mc
  have eb : Entry B.axis B.left B.right c := axis ▸ left ▸ right ▸ reverseEntry (entry.keep keepA) swapA
  have zA := (congrArg Fin.val (oldA _ frameZ)).trans zAt
  have bA := (congrArg Fin.val (oldA _ frameB)).trans (bankAt.trans sameBank.symm)
  obtain ⟨keepB,selB,oldB⟩ := singleStage_raw_frame l B src eb (pframe.loaded loaded oldA) fits
    frameZ frameB zA bA (sameBank ▸ room) protectB runB
  obtain ⟨swapB,memB⟩ := swap_return flipB
  have controls := reverse_twice keepA swapA keepB swapB
  obtain ⟨_,_,stableA⟩ := swapA
  obtain ⟨_,_,stableB⟩ := swapB
  exact ⟨controls,
    (stableB 36 (by decide) (by decide) (by decide)).trans
      (selB.trans ((stableA 36 (by decide) (by decide) (by decide)).trans selA)),
    fun x hx => (congrFun memB x).trans ((oldB x hx).trans (oldA x hx))⟩

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedRawStrictTail
section
/-! # Selector-bank and source retention to the end of an arbitrary strict-side return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.Physical.Owned Cube.Scatter Cube.Tally VPVNP.BurstRAM Owned OwnedVertex

variable {w n d blocks b h K s : ℕ} (D : PacketRowData n d blocks b h K s) (A : SideData n d blocks b h)

/-- Geometric and word-size data for the singleton scatters and vertex output. The routed
crossing stream has no value or length precondition here. -/
structure RawTailRoom (pub : Arg → Word w) (src : Set ℕ) : Prop where
  /-- Stable packet stride. -/
  stride : D.stride = bankWidth n b h K s
  /-- Ordinary scalar and packet-loop word room. -/
  fit : PacketRoom (layout D A.power A.header) w n b h K s (pub 0).val
  /-- Word room for each actual singleton family. -/
  single : SingleRoom w n d (blocks*(h*b)) (pub 0).val A.bank
  /-- The physically addressed frame and power words are protected. -/
  frame : Protected (layout D A.power A.header) n (pub 0).val src
  /-- Both singleton lookup fields are protected. -/
  fields : (pub 0).val+56 ∈ src ∧ (pub 0).val+88 ∈ src
  /-- Singleton stores do not alias the protected source words. -/
  dest : ∀ u v : Label (n+1) d, ∀ j < blocks*(h*b),
    singleBase A.bank (d^(n+1)) (blocks*(h*b)) (finFunctionFinEquiv u).val (finFunctionFinEquiv v).val+j ∉ src
  /-- Packet slots precede all singleton writes. -/
  beforeSingle : D.base+(d*d)^(n+1)*2*blocks*D.stride ≤ A.bank
  /-- Packet slots precede all vertex writes. -/
  beforeVertices : D.base+(d*d)^(n+1)*2*blocks*D.stride ≤ A.out
  /-- Directory end fits a word. -/
  directory : A.out+(2*blocks*(d.choose 2)^n)*(3*2^n) < 2^w
  /-- Vertex-directory writes miss the designated source words. -/
  separated : ∀ x ∈ src, x < A.out ∨ A.out+(2*blocks*(d.choose 2)^n)*(3*2^n) ≤ x

/-- Arbitrary actual singleton and vertex returns retain the previously decoded selector
slots. Their input source words may have any values, and the crossing cursor may be anywhere. -/
theorem rawTail_return {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} (src : Set ℕ)
    {r : Bank w} {m : Memory w} {es u mu fs t mt}
    (entry : Entry D.axis D.pair.val.1 D.pair.val.2 r)
    (group : readings r 3 = (if D.high then D.pair.val.2 else D.pair.val.1).val)
    (output : readings r 7 = A.out) (loaded : (layout D A.power A.header).Loaded n (readings pub) (readings m))
    (zAt : readings m ((pub 0).val+56) = d^(n+1)) (bankAt : readings m ((pub 0).val+88) = A.bank)
    (room : RawTailRoom D A pub src)
    (stored : ∀ p : Packet n d blocks, p.1.1 D.axis = D.pair →
      SelectorRead.Stored (readings m) (OwnedVertex.bankAt D.base D.stride p) (D.select p))
    (doubleRun : Runs pub mac (doubleStage n) r m es u mu)
    (vertexRun : Runs pub mac (vertexStage n b h K s) u mu fs t mt) :
    (∀ j, Control j → j ≠ 7 → t j = r j) ∧ t 36 = r 36 ∧
      readings t 7 = A.out+(2*blocks*(d.choose 2)^n)*(3*2^n) ∧ (∀ x ∈ src, mt x = m x) ∧
      ∀ p : Packet n d blocks, p.1.1 D.axis = D.pair →
        SelectorRead.Stored (readings mt) (OwnedVertex.bankAt D.base D.stride p) (D.select p) := by
  let L := layout D A.power A.header
  let keepSet := src ∪ {x : ℕ | x < A.bank}
  let one := D.singletonRow D.pair.val.1 D.pair.val.2 A.bank 0 0 A.value
  let two := D.singletonRow D.pair.val.2 D.pair.val.1 A.bank 0 0 A.value
  have frame : Protected L n (pub 0).val keepSet := ⟨fun j hj => .inl (room.frame.fields j hj),
    ⟨.inl room.frame.secondary.1,.inl room.frame.secondary.2⟩,fun j hj => .inl (room.frame.powers j hj)⟩
  have sep (X : SingleRowData n d (blocks*(h*b))) (bank : X.bank = A.bank) (k : Fin (singlePairTrials n d))
      (x : ℕ) (hx : x ∈ keepSet) : x < X.address k ∨ X.address k+blocks*(h*b) ≤ x := by
    rcases hx with hs|low
    · by_contra! wrong
      have off : x-X.address k < blocks*(h*b) := by omega
      have ban := room.dest (X.pair k).1 (X.pair k).2 (x-X.address k) off
      rw [← bank] at ban
      change X.address k + (x-X.address k) ∉ src at ban
      rw [show X.address k+(x-X.address k) = x by omega] at ban
      exact ban hs
    · change x < A.bank at low
      exact .inl (low.trans_le (by simp [SingleRowData.address,singleBase,bank]))
  obtain ⟨controls,sel,retained⟩ := doubleStage_raw_frame L one two keepSet entry rfl rfl rfl rfl loaded
    room.fit.layout frame (.inl room.fields.1) (.inl room.fields.2) zAt bankAt room.single
    (fun k _ => sep one rfl k) (fun k _ => sep two rfl k) doubleRun
  have old (x : ℕ) (hx : x ∈ src) := retained x (.inl hx)
  have below (p : Packet n d blocks) (j : Fin (selectorWidth n K h)) :
      OwnedVertex.bankAt D.base D.stride p+j.val < D.base+(d*d)^(n+1)*2*blocks*D.stride := by
    have bound := (LocalRow.packetWord_between (l := L) (b := b) (s := s) p j).2
    rw [LocalRow.head_eq] at bound
    simpa only [L,layout,OwnedVertex.bankAt,room.stride] using bound
  have prefixRetained (p : Packet n d blocks) (row : p.1.1 D.axis = D.pair) :
      SelectorRead.Stored (readings mu) (OwnedVertex.bankAt D.base D.stride p) (D.select p) :=
    fun j => (congrArg Fin.val (retained _ (.inr ((below p j).trans_le room.beforeSingle)))).trans (stored p row j)
  have forward := vertexStage_run L D pub mac u mu A.out (entry.keep controls)
    ((congrArg Fin.val (controls 3 (by decide))).trans group) (room.frame.loaded loaded old) room.fit rfl room.stride
    ((congrArg Fin.val (controls 7 (by decide))).trans output) room.beforeVertices room.directory prefixRetained
  obtain ⟨_,_,_,native,_,_,rest,s36,_,cursor,image⟩ := forward
  obtain ⟨_,rfl,rfl⟩ := native.unique_of_deterministic (vertexStage_deterministic ..) vertexRun
  let N := packetTrials n d blocks
  have low := (rowImage_frame (blocks := blocks) D.axis D.pair D.high D.base D.stride (selectorWidth n K h) A.out (readings mu) N).2
  have high := rowImage_above (blocks := blocks) D.axis D.pair D.high D.base D.stride (selectorWidth n K h) A.out (readings mu) N
  dsimp only at high
  rw [rowImage_cursor,selectedPrefix_end] at high
  refine ⟨fun j hj h7 => (rest j hj h7).trans (controls j hj),s36.trans sel,cursor,?_,?_⟩
  · intro x hx
    have same := (room.separated x hx).elim (low x) (high x)
    exact (Fin.ext ((congrFun image x).trans same)).trans (old x hx)
  · intro p row j
    exact ((congrFun image _).trans (low _ ((below p j).trans_le room.beforeVertices))).trans (prefixRetained p row j)

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedStrictSideInverse
section
/-! # Inverting a full native strict side into its physical bits

Extend the actual finite chronological word to a tape. Its owned packet bits
give a physical realization with the same routed input streams. The resulting
native execution is unique all the way through both ordered singleton passes
and the final directory stores.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open _root_.OAI.Computability.BorderVNP.Cube Cube.Scatter Physical Physical.Owned Cube.Tally VPVNP.BurstRAM DiagonalResidueRAM Owned

variable {w n d blocks b h K s : ℕ}

/-- The entire strict-side traversal uses only ordinary register, memory and binary-choice instructions. -/
theorem strictSide_nativeOnly (n b h K s : ℕ) : (strictSide n b h K s).nativeOnly = true := by
  have setup := (OwnedRowSetup.packet n b h K s).nativeOnly_of_unsigned (OwnedRowSetup.packet_unsigned ..)
  have vertices := (OwnedVertex.vertexRow n).nativeOnly_of_unsigned (vertexRow_frame n).1
  have swap : OwnedRowSetup.swap.nativeOnly = true := by decide
  simp only [strictSide,strictScatter,packetStage,doubleStage,Code.nativeOnly,setup,
    PacketRowData.loop_nativeOnly,singleStage_nativeOnly,swap,vertices,Bool.and_self]

/-- All fetched PCs in the complete strict-side program carry the native opcode tag. -/
theorem strictSide_native (n b h K s : ℕ) : ∀ pc, (strictSide n b h K s).program.tag pc = .native :=
  Code.program_tag_native _ (strictSide_nativeOnly n b h K s)

variable (D : PacketRowData n d blocks b h K s) (A : SideData n d blocks b h)

/-- The complete public crossing list is invariant under changing private physical words. -/
theorem crossing_exterior (x z) (outside : D.KeepsExterior x z) :
    commonCrossings b D.axis D.pair D.select z (fun q => A.value q.1.val q.2) =
      commonCrossings b D.axis D.pair D.select D.supply (fun q => A.value q.1.val q.2) := by
  have packet (p : Packet n d blocks) : crossingStream b (D.select p) D.axis (z p) =
      crossingStream b (D.select p) D.axis (D.supply p) := by
    simp only [crossingStream_eq_keys]
    apply List.map_congr_left
    intro q _
    exact (outside p).2.2 (q.1,D.axis) q.2 (.inl rfl)
  simp only [commonCrossings,packet]

/-- Every true normal return produces the precise choices and memory of a physical
assignment agreeing with the incoming public words and the untouched side. -/
theorem strictSide_recover (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (src : Set ℕ)
    (r : Bank w) (m : Memory w) (ready : SideReady D A pub src r m)
    {es t mt} (run : Runs pub mac (strictSide n b h K s) r m es t mt) :
    ∃ x z, D.KeepsExterior x z ∧
      (∀ p, (D.body p).map Position.routed = ((D.withWords x z).body p).map Position.routed) ∧
      TraceOK es (rowChoices packetTrialValid (D.withWords x z).choices) es.length ∧
      traceCost es ≤ sideCost D A ∧ SideResult (D.withWords x z) A src r m t mt := by
  let bs := es.flatMap TeamRAM.Event.choices
  obtain ⟨x,z,outside,routed,tape⟩ := D.realize_tape (ChoiceTape.extend bs)
  let E := D.withWords x z
  have streams := crossing_exterior D A x z outside
  have inputs : SideReady E A pub src r m := {ready with crosses := streams ▸ ready.crosses}
  obtain ⟨fs,y,my,canon,tr,cost,post⟩ := strictSide_run E A pub mac src r m inputs
  obtain ⟨a,a',compat⟩ := ChoiceTape.compatible bs (ChoiceTape.offset D.privateWidth (packetTrials n d blocks))
  have agree := (congrArg (· ++ a) (tr.2.1.trans tape)).trans compat
  obtain ⟨rfl,rfl,rfl⟩ := unique_returns (strictSide_native n b h K s) canon run agree
  exact ⟨x,z,outside,routed,tr,cost,post⟩

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamPrivateKeysNative
section
/-! # Equality with the private tape of the actual symbol-row dispatcher

Each strict side consumes the packet row's private choices. Both singleton
orientations of a strict pair use the shared stream. The diagonal program
consumes the selected singleton digits. The outer dispatcher concatenates
these words exactly in the public square-counter order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

open Physical Physical.Owned Scatter RoutingISA.Owned

variable {n d blocks b h K s : ℕ} {Team : Type*} {select : Packet n d blocks → Selector n K h}
variable {i : Fin (n+1)} {owner : Fin d → Team}

/-- The ordinary row-data constructors receive the payload lookup of the actual
distributed assignment. The two physical bank addresses are supplied at entry. -/
def Scatter.Assignment.bankData (f : Assignment.Choices b s select i owner) (packetBase singleBase : ℕ) :
    Padding.Banks.Data n d blocks b h K s :=
  ⟨i,packetBase,singleBase,select,Assignment.demands f,Assignment.supplies f,
    SingleRowData.extendSlots (fun z => Assignment.lookup f (.inl z))⟩

/-- Private bits of the native role executed on this directed view, at its real
selector and crossing addresses. -/
def Padding.Banks.Data.privateRowBits (A : Padding.Banks.Data n d blocks b h K s)
    (v : Fin d × Fin d) (sel cross : ℕ) : List Bool :=
  if lo : v.1 < v.2 then rowChoices packetTrialValid (A.packet ⟨v,lo⟩ false sel cross).choices
  else if hi : v.2 < v.1 then rowChoices packetTrialValid (A.packet ⟨v.swap,hi⟩ true sel cross).choices
  else
    let D := A.single v.1 v.2 sel cross
    rowChoices D.selected D.localBits

/-- The strict packet stage consumes exactly its ordered key values. -/
theorem Scatter.Assignment.strictRow_bits (f : Assignment.Choices b s select i owner)
    (packetBase singleBase : ℕ) (pair : Symbols d) (high : Bool) (sel cross : ℕ) :
    rowChoices packetTrialValid ((Assignment.bankData f packetBase singleBase).packet pair high sel cross).choices =
      (strictPrivateKeys select i b s pair high).map (Assignment.lookup f) := by
  rw [PacketRowData.rowChoices_eq_visits,strictPrivateKeys,List.map_flatMap]
  apply List.flatMap_congr
  intro p _
  exact packetPrivateKeys_choices b s select i p high f

/-- Raw private bits on any directed view are obtained by reading its genuine
physical keys. All invalid packet and singleton trials contribute zero bits. -/
theorem Scatter.Assignment.privateRowBits_eq (f : Assignment.Choices b s select i owner)
    (packetBase singleBase : ℕ) (v : Fin d × Fin d) (sel cross : ℕ) :
    (Assignment.bankData f packetBase singleBase).privateRowBits v sel cross =
      (rowPrivateKeys select i b s v).map (Assignment.lookup f) := by
  unfold Padding.Banks.Data.privateRowBits rowPrivateKeys
  by_cases lo : v.1 < v.2
  · rw [dite_eq_left lo,dite_eq_left lo]
    exact Assignment.strictRow_bits f _ _ _ _ _ _
  rw [dite_eq_right lo,dite_eq_right lo]
  by_cases hi : v.2 < v.1
  · rw [dite_eq_left hi,dite_eq_left hi]
    exact Assignment.strictRow_bits f _ _ _ _ _ _
  rw [dite_eq_right hi,dite_eq_right hi,SingleRowData.rowChoices_eq_visits]
  have same : v.1 = v.2 := (le_of_not_gt hi).antisymm (le_of_not_gt lo)
  simp only [Padding.Banks.Data.single,Scatter.Assignment.bankData,same,ite_true,List.map_map]
  apply List.map_congr_left
  intro z _
  exact SingleRowData.extendSlots_apply (fun key => Assignment.lookup f (.inl key)) z

/-- The bit callback indexed by the native outer counter. Out-of-range values
are immaterial to the finite scan. -/
def Padding.Banks.Data.privateTapeAt (A : Padding.Banks.Data n d blocks b h K s)
    (l : TeamRowPrepare.Layout) (q : ℕ) : List Bool :=
  if hq : q < d*d then A.privateRowBits (TeamRows.pairAt d ⟨q,hq⟩) (l.view q) (l.crossing q) else []

private theorem range_val (m : ℕ) : List.range m = (List.finRange m).map Fin.val := by
  apply List.ext_getElem <;> simp

/-- The bijection's raw word for each actual team equals the precise trace-bit
sequence used by the ordinary dispatcher and its native packet/singleton roles. -/
theorem Scatter.nativeWordsEquiv_teamRows [DecidableEq Team] (code : Team ↪ ℕ)
    (f : Assignment.Choices b s select i owner) (team : Team) (l : TeamRowPrepare.Layout)
    (dimension : l.d = d) (id : l.teamID = code team) (packetBase singleBase : ℕ) :
    (((nativeWordsEquiv b s select i owner) f).2 team).val =
      TeamRows.choices l (TeamRows.wordOwner (code ∘ owner))
        ((Assignment.bankData f packetBase singleBase).privateTapeAt l) := by
  rw [nativeWordsEquiv_private,teamPrivateKeys,List.map_flatMap,TeamRows.choices,dimension,range_val,List.flatMap_map]
  apply List.flatMap_congr
  intro q _
  let v := finProdFinEquiv.symm q
  have hw : TeamRows.wordOwner (code ∘ owner) (q.val/d) = code (owner v.1) := by
    have h : q.val/d < d := v.1.isLt
    rw [TeamRows.wordOwner,dite_eq_left h]
    rfl
  have ht : (Assignment.bankData f packetBase singleBase).privateTapeAt l q.val =
      (rowPrivateKeys select i b s v).map (Assignment.lookup f) := by
    rw [Padding.Banks.Data.privateTapeAt,dite_eq_left q.isLt]
    exact Assignment.privateRowBits_eq f ..
  change (teamBlock b s select i owner team q).map (Assignment.lookup f) =
    if TeamRows.wordOwner (code ∘ owner) (q.val/d) = l.teamID then _ else []
  simp only [hw,id,code.injective.eq_iff]
  by_cases ho : owner v.1 = team
  · rw [ite_eq_left ho,ht]
    exact congrArg (List.map (Assignment.lookup f)) (ite_eq_left ho)
  · rw [ite_eq_right ho]
    change (if owner v.1 = team then _ else []).map _ = []
    rw [ite_eq_right ho,List.map_nil]

end Cube

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamPrivateKeysPath
section
/-! # Recovering the distributed cube assignment from all native team tapes

For fixed selectors, an arbitrary strict crossing suffix and arbitrary private
team tapes of their exact lengths have one joint physical realization. Repeating
this fiber equivalence over selectors yields a bijection on entire cube paths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Crossing Physical
open scoped Classical

variable {n d blocks b h K s : ℕ} {Team : Type*} [DecidableEq Team]
variable {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)} {owner : Fin d → Team}

/-- The common half of the complete native encoding uses exactly the actual
shared crossing streams of every strict unordered row. -/
theorem nativeWordsEquiv_shared (f : Assignment.Choices b s select i owner) (pair : Symbols d) :
    (((nativeWordsEquiv b s select i owner) f).1 pair).val =
      commonCrossings b i pair select (Assignment.supplies f) (fun z => Assignment.lookup f (.inl z)) :=
  choiceWordsEquiv_shared b s select i owner f pair

/-- Every choice of shared row words and chronological native team tapes of
the proper lengths has exactly one physical assignment on the routing fibers. -/
theorem existsUnique_dispatch_assignment (code : Team ↪ ℕ) (layouts : Team → TeamRowPrepare.Layout)
    (dimensions : ∀ t, (layouts t).d = d) (ids : ∀ t, (layouts t).teamID = code t)
    (packetBase singleBase : Team → ℕ) (common : StrictCrossWords b s select i)
    (localWords : TeamPrivateWords b s select i owner) :
    ∃! f : Assignment.Choices b s select i owner,
      (∀ pair, commonCrossings b i pair select (Assignment.supplies f) (fun z => Assignment.lookup f (.inl z)) =
        (common pair).val) ∧ ∀ t, TeamRows.choices (layouts t) (TeamRows.wordOwner (code ∘ owner))
          ((Assignment.bankData f (packetBase t) (singleBase t)).privateTapeAt (layouts t)) = (localWords t).val := by
  let e := nativeWordsEquiv b s select i owner
  have equiv (f : Assignment.Choices b s select i owner) :
      ((∀ pair, commonCrossings b i pair select (Assignment.supplies f) (fun z => Assignment.lookup f (.inl z)) =
        (common pair).val) ∧ ∀ t, TeamRows.choices (layouts t) (TeamRows.wordOwner (code ∘ owner))
        ((Assignment.bankData f (packetBase t) (singleBase t)).privateTapeAt (layouts t)) = (localWords t).val) ↔
      e f = (common,localWords) := by
    constructor
    · rintro ⟨shared,localEq⟩
      apply Prod.ext
      · funext pair
        exact Subtype.ext ((nativeWordsEquiv_shared f pair).trans (shared pair))
      · funext t
        exact Subtype.ext ((nativeWordsEquiv_teamRows code f t (layouts t) (dimensions t) (ids t)
          (packetBase t) (singleBase t)).trans (localEq t))
    · intro eq
      constructor
      · intro pair
        exact (nativeWordsEquiv_shared f pair).symm.trans (congrArg (fun x => (x.1 pair).val) eq)
      · intro t
        exact (nativeWordsEquiv_teamRows code f t (layouts t) (dimensions t) (ids t)
          (packetBase t) (singleBase t)).symm.trans (congrArg (fun x => (x.2 t).val) eq)
  exact ⟨e.symm (common,localWords),(equiv _).mpr (e.apply_symm_apply _),
    fun f hf => e.injective (((equiv f).mp hf).trans (e.apply_symm_apply _).symm)⟩

/-- Reindex the entire path: carry private host bits and selectors, then use the
actual common-row suffixes and arbitrary chronological words of the greedy
team owners for that selector tuple. -/
noncomputable def pathWordsEquiv {D : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type}
    (N : Network D P bits) (cell : N.Site → Cell) (n d blocks b h K s : ℕ)
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team) :
    Path N cell n d blocks b h K s ≃
      (∀ c, N.InsideAssignment cell c) ×
        ((u : Packet n d blocks → Selector n K h) ×
          StrictCrossWords b s u (chosen b s u) × TeamPrivateWords b s u (chosen b s u) (owners u)) :=
  (Assignment.adaptivePathEquiv N cell n d blocks b h K s owners).trans
    ((Equiv.refl _).prodCongr (Equiv.sigmaCongrRight fun u => nativeWordsEquiv b s u (chosen b s u) (owners u)))

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamOwnedDiagonalDispatch
section
/-! # The prepared equal-symbol callback in the real outer team scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open Crossing Physical Physical.Owned Scatter Padding.Banks Tally TeamRowSources
open RoutingISA RoutingISA.Owned RoutingISA.OwnedStages VPVNP.BurstRAM

variable {w n d blocks b h K s power vertexBase stop actual claimed : ℕ}
variable {A : Data n d blocks b h K s} {l : TeamRowPrepare.Layout}
variable {pub : Arg → Word w} {original m : Memory w} {rows : Sym2 (Fin d) → Fin (n+1) → ℕ}

/-- The returned native row prepare is sufficient to execute the entire diagonal
callback. Its private word is exactly the ordinary outer dispatcher's row tape,
and its cursor and loop bounds refer to that very iteration. -/
theorem diagonalRole_dispatch_framed (mac : TeamOpcode.Macros w 8) (seed : Seed A l power pub original)
    (alloc : Allocation A l power vertexBase stop w) (g : Fin d) (r : Bank w) (room : vertexBase ≤ stop)
    (same : ∀ j ∈ source l power n, m j = original j)
    (prep : TeamRowPrepare.ReadyRow l (readings m) (key (g,g)) (.ofWords r m))
    (input : CheckImage (rowLayout A l power) (source l power n) n actual claimed rows original)
    (auth : passesLengths b s A.select (A.axis,rows))
    (space : LocalRow.Space (rowLayout A l power) w n b h K s (readings pub 0) actual claimed)
    (labelsFit : d^(n+1) ≤ 2^w) (capFit : declarationCap n d blocks b h s < 2^w)
    (afterScratch : LocalRow.head (rowLayout A l power) n b h K s+8+h ≤ A.singleBase)
    (sourceSafe : ∀ x ∈ source l power n, LocalRow.Protected n h actual (LocalRow.head (rowLayout A l power) n b h K s) x) :
    let q := key (g,g)
    let D := A.single g g (l.view q) (l.crossing q)
    let scatter := A.rowMem g g (l.view q) (l.crossing q) m
    TraceRun pub mac (diagonalRole n b h K s) r m (A.privateTapeAt l q)
      (singleStageCost D + LocalRow.diagonalTicks n b h K s blocks A.axis g) (fun t mt =>
        (readings t 7 = readings r 7 ∧ readings t 22 = q ∧ readings t 23 = l.d*l.d ∧
        (∀ j : Fin (n+1), readings mt (actual+j.val) = rows (Sym2.mk g g) j) ∧
        (∀ x, A.BankWord x → mt x = scatter x) ∧ ∀ x ∈ source l power n, mt x = m x) ∧
        LocalRow.Return h actual (LocalRow.head (rowLayout A l power) n b h K s) (readings r) (readings scatter)
          (subtotals itemRow (crossCount b s A.select) A.axis (Sym2.mk g g)) (.ofWords t mt)) := by
  intro q D scatter
  have ready := diagonal_ready seed alloc g r room same prep
  have protect : OwnedStages.Protected (rowLayout A l power) n (pub 0).val (source l power n) := by
    change OwnedStages.Protected _ _ (readings pub 0) _
    rw [seed.frame]
    exact frame_protected
  have run := diagonalRole_run A pub mac (source l power n) r m g (l.view q) (l.crossing q) power l.header
    actual claimed rows ready.entry ready.selector ready.crossing ready.loaded protect ready.fields.1 ready.fields.2
    ready.labels ready.bank ready.room (fun t _ j hj => alloc.singleDest room (D.pair t).1 (D.pair t).2 hj)
    (input.transfer same) auth space labelsFit capFit afterScratch sourceSafe
  have klt : q < d*d := (finProdFinEquiv (g,g)).isLt
  have pair : pairAt d ⟨q,klt⟩ = (g,g) := finProdFinEquiv.symm_apply_apply (g,g)
  have tape : A.privateTapeAt l q = rowChoices D.selected D.localBits := by
    rw [Data.privateTapeAt,dite_eq_left klt,pair,Data.privateRowBits,dite_eq_right (lt_irrefl g),
      dite_eq_right (lt_irrefl g)]
  rw [tape]
  apply run.mono le_rfl
  rintro t mt ⟨checked,verified,banks,src⟩
  exact ⟨⟨checked.vertex,checked.cursor.trans prep.cursor,checked.bound.trans prep.bound,verified,banks,src⟩,checked⟩

/-- The private tape, loop cursors, checked row, bank update and retained immutable inputs of the actual diagonal callback. -/
theorem diagonalRole_dispatch (mac : TeamOpcode.Macros w 8) (seed : Seed A l power pub original)
    (alloc : Allocation A l power vertexBase stop w) (g : Fin d) (r : Bank w) (room : vertexBase ≤ stop)
    (same : ∀ j ∈ source l power n, m j = original j)
    (prep : TeamRowPrepare.ReadyRow l (readings m) (key (g,g)) (.ofWords r m))
    (input : CheckImage (rowLayout A l power) (source l power n) n actual claimed rows original)
    (auth : passesLengths b s A.select (A.axis,rows))
    (space : LocalRow.Space (rowLayout A l power) w n b h K s (readings pub 0) actual claimed)
    (labelsFit : d^(n+1) ≤ 2^w) (capFit : declarationCap n d blocks b h s < 2^w)
    (afterScratch : LocalRow.head (rowLayout A l power) n b h K s+8+h ≤ A.singleBase)
    (sourceSafe : ∀ x ∈ source l power n, LocalRow.Protected n h actual (LocalRow.head (rowLayout A l power) n b h K s) x) :
    let q := key (g,g)
    let D := A.single g g (l.view q) (l.crossing q)
    let scatter := A.rowMem g g (l.view q) (l.crossing q) m
    TraceRun pub mac (diagonalRole n b h K s) r m (A.privateTapeAt l q)
      (singleStageCost D + LocalRow.diagonalTicks n b h K s blocks A.axis g) (fun t mt =>
        readings t 7 = readings r 7 ∧ readings t 22 = q ∧ readings t 23 = l.d*l.d ∧
        (∀ j : Fin (n+1), readings mt (actual+j.val) = rows (Sym2.mk g g) j) ∧
        (∀ x, A.BankWord x → mt x = scatter x) ∧ ∀ x ∈ source l power n, mt x = m x) := by
  exact (diagonalRole_dispatch_framed mac seed alloc g r room same prep input auth space labelsFit capFit
    afterScratch sourceSafe).mono le_rfl (fun _ _ out => out.1)

/-- The row checker and singleton scatter preserve every old directory word
above the singleton reservation, including words outside the immutable input set. -/
theorem diagonalRole_directory {u t : Bank w} {mt : Memory w} (g : Fin d) (sel cross : ℕ)
    (alloc : Allocation A l power vertexBase stop w)
    (space : LocalRow.Space (rowLayout A l power) w n b h K s (readings pub 0) actual claimed)
    (afterScratch : LocalRow.head (rowLayout A l power) n b h K s+8+h ≤ A.singleBase)
    (ret : LocalRow.Return h actual (LocalRow.head (rowLayout A l power) n b h K s) (readings u)
      (readings (A.rowMem g g sel cross m)) (subtotals itemRow (crossCount b s A.select) A.axis (Sym2.mk g g))
      (.ofWords t mt)) {x : ℕ} (addr : vertexBase ≤ x) : mt x = m x := by
  let D := A.single g g sel cross
  have bank : actual+(n+1) ≤ (rowLayout A l power).bank :=
    space.beforeClaim.trans ((Nat.le_add_right ..).trans space.beforeBank)
  have desc := LocalRow.bank_le_head (rowLayout A l power) n b h K s
  have beyond := alloc.orderSingles.trans addr
  have base : A.singleBase ≤ x := (Nat.le_add_right ..).trans beyond
  have keep := ret.outside x ⟨.inr (by omega),.inr (afterScratch.trans base)⟩
  have changeMem : A.rowMem g g sel cross m x = m x := by
    rw [Data.rowMem,dite_eq_right (lt_irrefl g),dite_eq_right (lt_irrefl g)]
    exact D.final_outside m _ x (.inr beyond)
  exact (Fin.ext keep).trans changeMem

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamOwnedRun
section
/-! # Complete traversal and publication of the owned vertex directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.Owned VPVNP.BurstRAM

/-- Vertices written for a strict endpoint role in one ordered symbol row. -/
def strictVertices (n d blocks : ℕ) := (2*blocks*(d.choose 2)^n)*2^n

/-- The number of vertex records belonging to the first `q` endpoint views of
this team's public traversal. -/
def vertexPrefix (l : TeamRowPrepare.Layout) (owner : ℕ → ℕ) (n blocks q : ℕ) :=
  ∑ k ∈ Finset.range q, if owner (k/l.d) = l.teamID ∧ k/l.d ≠ k%l.d
    then strictVertices n l.d blocks else 0

/-- All counts and writes of the full owned-group evaluator, including initialization
from field 78 and publication of the computed vertex count in field 46. -/
theorem ownedGroups_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (n blocks b h K s : ℕ) (l : TeamRowPrepare.Layout) (owner cost : ℕ → ℕ)
    (bits : ℕ → List Bool) (I : ℕ → Memory w → Prop) (base : ℕ) (r : Bank w) (m : Memory w)
    (fit : l.Fits w) (hf : readings pub 0 = l.frame) (start : I 0 m)
    (inventory : ∀ q mu, I q mu → l.Fields (readings mu) ∧ readings mu (l.frame+78) = base ∧
      ∀ g < l.d, readings mu (l.ownerBase+g) = owner g)
    (skip : ∀ q < l.d*l.d, owner (q/l.d) ≠ l.teamID → ∀ mu, I q mu → I (q+1) mu)
    (visit : ∀ q < l.d*l.d, owner (q/l.d) = l.teamID → ∀ u mu, I q mu →
      readings u 7 = base+3*vertexPrefix l owner n blocks q →
      TeamRowPrepare.ReadyRow l (readings mu) q (.ofWords u mu) →
      TraceRun pub mac (if q/l.d = q%l.d then diagonalRole n b h K s else strictRole n b h K s)
        u mu (bits q) (cost q) (fun t mt =>
          I (q+1) mt ∧ readings t 7 = readings u 7 +
            (if q/l.d = q%l.d then 0 else 3*strictVertices n l.d blocks) ∧
            readings t 22 = q ∧ readings t 23 = l.d*l.d)) :
    let N := l.d*l.d
    let count := vertexPrefix l owner n blocks N
    TraceRun pub mac (ownedGroups n b h K s) r m (choices l owner bits) (4+(ticks l owner cost+11))
      (fun t mt => readings t 7 = base+3*count ∧
        ∃ pre : Memory w, I N pre ∧ mt = publishVertexCount pre l.frame count) := by
  let J (q : ℕ) (p : Word w) (mu : Memory w) :=
    I q mu ∧ p.val = base+3*vertexPrefix l owner n blocks q
  have frameFit : l.frame+78 < 2^w := by have := fit.frameFit; omega
  have ptr := (inventory 0 m start).2.1
  have init := startVertices_run pub mac r m l.frame base hf frameFit ptr
  have stage (u : Bank w) (mu : Memory w) (hu : readings u 7 = base ∧ mu = m) :
      TraceRun pub mac (scan (strictRole n b h K s) (diagonalRole n b h K s)) u mu
        (choices l owner bits) (ticks l owner cost) (fun t mt =>
          J (l.d*l.d) (t 7) mt ∧ readings t 22 = l.d*l.d ∧ readings t 23 = l.d*l.d) := by
    obtain ⟨hu,rfl⟩ := hu
    have initial : J 0 (u 7) mu := ⟨start,by simpa [vertexPrefix,readings] using hu⟩
    have publicWords q p mu' (hj : J q p mu') :
        l.Fields (readings mu') ∧ ∀ g < l.d, readings mu' (l.ownerBase+g) = owner g :=
      ⟨(inventory q mu' hj.1).1,(inventory q mu' hj.1).2.2⟩
    have miss (q : ℕ) (hq : q < l.d*l.d) (ho : owner (q/l.d) ≠ l.teamID) p mu' (hj : J q p mu') : J (q+1) p mu' := by
      refine ⟨skip q hq ho mu' hj.1,?_⟩
      simpa [vertexPrefix,Finset.sum_range_succ,ho] using hj.2
    have work (q : ℕ) (hq : q < l.d*l.d) (ho : owner (q/l.d) = l.teamID)
        (v : Bank w) (mv : Memory w) (hj : J q (v 7) mv)
        (ready : TeamRowPrepare.ReadyRow l (readings mv) q (.ofWords v mv)) :
        TraceRun pub mac (if q/l.d = q%l.d then diagonalRole n b h K s else strictRole n b h K s)
          v mv (bits q) (cost q) (Next l J q) := by
      apply (visit q hq ho v mv hj.1 hj.2 ready).mono le_rfl
      rintro z mz ⟨hi,h7,h22,h23⟩
      refine ⟨⟨hi,?_⟩,h22,h23⟩
      change readings z 7 = _
      have cur : readings v 7 = _ := hj.2
      by_cases hd : q/l.d = q%l.d <;>
        simp [h7,cur,vertexPrefix,Finset.sum_range_succ,ho,hd,Nat.mul_add,Nat.add_assoc]
    exact scan_run pub mac _ _ l owner cost bits J u mu fit hf initial publicWords miss work
  let N := l.d*l.d
  let count := vertexPrefix l owner n blocks N
  let post (t : Bank w) (mt : Memory w) := readings t 7 = base+3*count ∧
    ∃ pre : Memory w, I N pre ∧ mt = publishVertexCount pre l.frame count
  have next (u : Bank w) (mu : Memory w) (hu : readings u 7 = base ∧ mu = m) :=
    (stage u mu hu).seq (Q := post) (fun v mv hv =>
      (finishVertices_run pub mac v mv l.frame base count hf frameFit
        (inventory N mv hv.1.1).2.1 hv.1.2).mono le_rfl
          (fun t mt ht => ⟨ht.1.trans hv.1.2, mv,hv.1.1,ht.2⟩))
  simpa only [ownedGroups,Code.block,List.nil_append,List.append_nil,N,count,post]
    using init.seq next

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamOwnedPhysicalSetup
section
/-! # Physical input of the complete owned-group traversal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open Physical Physical.Owned Scatter Padding.Banks TeamRowSources Tally
open RoutingISA RoutingISA.Owned RoutingISA.OwnedStages VPVNP.BurstRAM

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout}

/-- The decoded inputs, address bounds and delivered buffers at the entrance of
the evaluator. The resident buffers are needed only for strict views owned by the team. -/
structure PhysicalSetup (A : Data n l.d blocks b h K s) (owner : Fin l.d → ℕ)
    (power base stop actual claimed : ℕ) (rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ)
    (pub : Arg → Word w) (m : Memory w) : Prop where
  seed : Seed A l power pub m
  allocation : Allocation A l power base stop w
  fits : l.Fits w
  fields : l.Fields (readings m)
  directory : readings m (l.frame+78) = base
  owners : ∀ g : Fin l.d, readings m (l.ownerBase+g.val) = owner g
  capacity : base+3*vertexPrefix l (wordOwner owner) n blocks (l.d*l.d) ≤ stop
  image : CheckImage (rowLayout A l power) (source l power n) n actual claimed rows m
  authentic : passesLengths b s A.select (A.axis,rows)
  checker : LocalRow.Space (rowLayout A l power) w n b h K s (readings pub 0) actual claimed
  labelsFit : l.d^(n+1) ≤ 2^w
  packetFit : packetTrials n l.d blocks*(h*s) < 2^w
  capFit : declarationCap n l.d blocks b h s < 2^w
  afterScratch : LocalRow.head (rowLayout A l power) n b h K s+8+h ≤ A.singleBase
  checkSafe : ∀ x ∈ source l power n, LocalRow.Protected n h actual (LocalRow.head (rowLayout A l power) n b h K s) x
  selectorWords : ∀ p : Symbols l.d, ∀ high : Bool, owner (oriented p high).1 = l.teamID →
    Resident (Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) m
      (l.view (key (oriented p high))) (commonSelectors A.select A.axis p)
  crossingWords : ∀ p : Symbols l.d, ∀ high : Bool, owner (oriented p high).1 = l.teamID →
    Resident (Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) m
      (l.view (key (oriented p high))+(commonSelectors A.select A.axis p).length)
      (commonCrossings b A.axis p A.select A.supply (fun z => A.value z.1.val z.2))

variable {A : Data n l.d blocks b h K s} {owner : Fin l.d → ℕ} {power base stop actual claimed : ℕ}
variable {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ} {pub : Arg → Word w} {m mu : Memory w}

private theorem secondary {j : ℕ} (hj : j < 13) : l.header+j ∈ source l power n :=
  Or.inr (Or.inl (Or.inl (Or.inr ⟨Nat.le_add_right ..,Nat.add_lt_add_left hj _⟩)))

/-- Each preparation reads the same physical inventory even after earlier scatter and checker stores. -/
theorem source_inventory (fields : l.Fields (readings m)) (directory : readings m (l.frame+78) = base)
    (owners : ∀ g : Fin l.d, readings m (l.ownerBase+g.val) = owner g)
    (same : ∀ a ∈ source l power n, mu a = m a) :
    l.Fields (readings mu) ∧ readings mu (l.frame+78) = base ∧
      ∀ g < l.d, readings mu (l.ownerBase+g) = wordOwner owner g := by
  have fr (j : ℕ) (hj : j < 112) : readings mu (l.frame+j) = readings m (l.frame+j) :=
    congrArg Fin.val (same _ (primary hj))
  have hd (j : ℕ) (hj : j < 13) : readings mu (l.header+j) = readings m (l.header+j) :=
    congrArg Fin.val (same _ (secondary hj))
  refine ⟨⟨(fr _ (by decide)).trans fields.team,(fr _ (by decide)).trans fields.symbols,
    (fr _ (by decide)).trans fields.declaration,(fr _ (by decide)).trans fields.owners,
    (fr _ (by decide)).trans fields.views,(fr _ (by decide)).trans fields.spacing,
    (hd _ (by decide)).trans fields.axis,(hd _ (by decide)).trans fields.selectors⟩,
    (fr _ (by decide)).trans directory,?_⟩
  intro g hg
  have mem : l.ownerBase+g ∈ source l power n := Or.inl (Or.inr ⟨Nat.le_add_right ..,Nat.add_lt_add_left hg _⟩)
  rw [wordOwner,dite_eq_left hg]
  exact (show readings mu (l.ownerBase+g) = readings m (l.ownerBase+g) from congrArg Fin.val (same _ mem)).trans
    (owners ⟨g,hg⟩)

/-- Inventory for the evaluator after the shared payload has been decoded. -/
theorem PhysicalSetup.inventory (P : PhysicalSetup A owner power base stop actual claimed rows pub m)
    (same : ∀ a ∈ source l power n, mu a = m a) :
    l.Fields (readings mu) ∧ readings mu (l.frame+78) = base ∧
      ∀ g < l.d, readings mu (l.ownerBase+g) = wordOwner owner g :=
  source_inventory P.fields P.directory P.owners same

/-- No prefix of the chronological traversal requires more vertex records than its completed run. -/
theorem vertexPrefix_mono (l : TeamRowPrepare.Layout) (owner : ℕ → ℕ) (n blocks : ℕ) :
    Monotone (vertexPrefix l owner n blocks) := by
  apply monotone_nat_of_le_succ
  intro q
  simp only [vertexPrefix,Finset.sum_range_succ]
  exact Nat.le_add_right ..

/-- The directory has room for the entire current strict view, including its last triple. -/
theorem strict_prefix_room (capacity : base+3*vertexPrefix l (wordOwner owner) n blocks (l.d*l.d) ≤ stop)
    (p : Symbols l.d) (high : Bool) (owned : owner (oriented p high).1 = l.teamID) :
    let q := key (oriented p high)
    base+3*vertexPrefix l (wordOwner owner) n blocks q+(2*blocks*(l.d.choose 2)^n)*(3*2^n) ≤ stop := by
  intro q
  have hq : q < l.d*l.d := (finProdFinEquiv (oriented p high)).isLt
  have digits := key_digits (oriented p high)
  have ine : (oriented p high).1.val ≠ (oriented p high).2.val := by
    cases high <;> simp only [oriented,Bool.false_eq_true,ite_false,ite_true,Prod.fst_swap,Prod.snd_swap]
    · exact fun h => p.property.ne (Fin.ext h)
    · exact fun h => p.property.ne' (Fin.ext h)
  have ok : wordOwner owner (q/l.d) = l.teamID := by
    rw [digits.1]
    simpa only [wordOwner,dite_eq_left (oriented p high).1.isLt] using owned
  have distinct : q/l.d ≠ q%l.d := by rw [digits.1,digits.2]; exact ine
  have bound := Nat.add_le_add_left (Nat.mul_le_mul_left 3
    (vertexPrefix_mono l (wordOwner owner) n blocks hq)) base
  have leq := bound.trans capacity
  rw [show vertexPrefix l (wordOwner owner) n blocks (q+1) =
    vertexPrefix l (wordOwner owner) n blocks q+strictVertices n l.d blocks by
      simp [vertexPrefix,Finset.sum_range_succ,ok,distinct]] at leq
  simpa only [strictVertices,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc,Nat.mul_comm,Nat.mul_left_comm] using leq

/-- Directory room at a strict row of an authentic physical assignment. -/
theorem PhysicalSetup.strictRoom (P : PhysicalSetup A owner power base stop actual claimed rows pub m)
    (p : Symbols l.d) (high : Bool) (owned : owner (oriented p high).1 = l.teamID) :
    let q := key (oriented p high)
    base+3*vertexPrefix l (wordOwner owner) n blocks q+(2*blocks*(l.d.choose 2)^n)*(3*2^n) ≤ stop :=
  strict_prefix_room P.capacity p high owned

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamOwnedPhysicalReadback
section
/-! # Owned input banks after publishing the vertex directory

The team traversal establishes each incident input in the memory returned
by its row program. The final store to frame field 46 is below both scatter
banks, so the published memory retains the established inputs and all other
public source words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open Physical Padding.Banks TeamRowSources RoutingISA VPVNP.BurstRAM

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout}
variable {A : Data n l.d blocks b h K s} {owner : Fin l.d → ℕ}
variable {power base stop actual claimed : ℕ} {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ}
variable {pub : Arg → Word w} {m pre mt : Memory w}

/-- A physical row return extends the bank invariant at its actual ordinal.
The allocation separates the two banks and the frame bound supplies a nonzero
machine word width. -/
theorem PhysicalSetup.past_step (P : PhysicalSetup A owner power base stop actual claimed rows pub m)
    (q : Fin (l.d*l.d)) (old : A.Past (l := l) owner q.val pre)
    (words : ∀ a, A.BankWord a →
      mt a = A.rowMem (pairAt l.d q).1 (pairAt l.d q).2 (l.view q.val) (l.crossing q.val) pre a) :
    A.Past (l := l) owner (q.val+1) mt := by
  have positive : 0 < w := by
    by_contra! zero
    have hz := Nat.eq_zero_of_le_zero zero
    have bound := P.fits.frameFit
    rw [hz] at bound
    simp at bound
  exact old.step q (l.view q.val) (l.crossing q.val)
    (A.separate_of_allocated P.allocation.orderPackets) positive words

private theorem afterFrame (P : PhysicalSetup A owner power base stop actual claimed rows pub m)
    (a : ℕ) (word : A.BankWord a) : l.frame+112 ≤ a := by
  rcases word with ⟨z,rfl⟩ | ⟨p,j,rfl⟩
  · have lo : A.packetBase ≤ A.singleBase := (Nat.le_add_right ..).trans P.allocation.orderPackets
    exact (P.allocation.frame.trans lo).trans
      (show A.singleBase ≤ A.singleAddr z from (Nat.le_add_right ..).trans (Nat.le_add_right ..))
  · have lo : A.packetBase ≤ A.packetAddr p := Nat.le_add_right ..
    exact (P.allocation.frame.trans lo).trans (Nat.le_add_right ..)

/-- Publishing the count preserves every reserved packet or singleton word. -/
theorem PhysicalSetup.publish_bankWord (P : PhysicalSetup A owner power base stop actual claimed rows pub m)
    (count a : ℕ) (word : A.BankWord a) :
    publishVertexCount pre l.frame count a = pre a := by
  apply publishVertexCount_other
  have lower := afterFrame P a word
  omega

/-- The actual count store preserves the established bank words at every prefix. -/
theorem PhysicalSetup.publish_past (P : PhysicalSetup A owner power base stop actual claimed rows pub m)
    {q : ℕ} (count : ℕ) (past : A.Past (l := l) owner q pre) :
    A.Past (l := l) owner q (publishVertexCount pre l.frame count) :=
  fun x owned passed => A.holds_of_words (P.publish_bankWord count) x (past x owned passed)

/-- After the last row and the count store, every physically owned endpoint
word or packet vertex can be read in the published memory. -/
theorem PhysicalSetup.publish_holds (P : PhysicalSetup A owner power base stop actual claimed rows pub m)
    (count : ℕ) (past : A.Past (l := l) owner (l.d*l.d) pre)
    (x : View n l.d blocks (h*b)) (owned : owner (x.row A.axis).1 = l.teamID) :
    A.Holds (publishVertexCount pre l.frame count) x :=
  P.publish_past count past x owned (finProdFinEquiv (x.row A.axis)).isLt

/-- Read back all owned physical inputs and the complete vertex count from
the actual returned memory. The other immutable words agree with entry memory. -/
theorem PhysicalSetup.publish_readback (P : PhysicalSetup A owner power base stop actual claimed rows pub m)
    (past : A.Past (l := l) owner (l.d*l.d) pre) (same : ∀ a ∈ source l power n, pre a = m a)
    (published : mt = publishVertexCount pre l.frame (vertexPrefix l (wordOwner owner) n blocks (l.d*l.d))) :
    (∀ x : View n l.d blocks (h*b), owner (x.row A.axis).1 = l.teamID → A.Holds mt x) ∧
    readings mt (l.frame+46) = vertexPrefix l (wordOwner owner) n blocks (l.d*l.d) ∧
    (∀ a ∈ source l power n, a ≠ l.frame+46 → mt a = m a) := by
  subst mt
  have countFit : vertexPrefix l (wordOwner owner) n blocks (l.d*l.d) < 2^w := by
    have cap := P.capacity
    have room := P.allocation.endFit
    omega
  exact ⟨P.publish_holds _ past,publishVertexCount_here pre l.frame _ countFit,
    fun a inside other => (publishVertexCount_other pre l.frame _ a other).trans (same a inside)⟩

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0381x0
section


-- SOURCE OAI.Computability.BorderVNP.CubeTeamVertexDirectoryFrame
section
/-! # Retention of earlier native vertex triples at strict and diagonal visits

The packet and singleton stores lie below the directory's starting address.
The subsequent checker touches only its local subtotal and descriptor regions.
At a strict visit the vertex append begins at the current cursor, so every
previous record remains available without including it in the routed source set.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.OwnedStages Physical Physical.Owned Scatter Padding.Banks Tally VPVNP.BurstRAM

variable {w n d blocks b h K s : ℕ}

/-- The concrete packet scatter and the two oriented singleton scatters all leave
addresses past the singleton allocation alone. -/
theorem scattered_after_singletons (D : PacketRowData n d blocks b h K s) (A : SideData n d blocks b h)
    (m : Memory w) (x : ℕ) (stride : bankWidth n b h K s ≤ D.stride)
    (pack : D.base+(d*d)^(n+1)*2*blocks*D.stride ≤ A.bank)
    (singles : A.bank+d^(n+1)*d^(n+1)*(blocks*(h*b)) ≤ x) : scattered D A m x = m x := by
  let st := D.before m (packetTrials n d blocks)
  let lo := D.singletonRow D.pair.val.1 D.pair.val.2 A.bank st.sel st.cross A.value
  let next := lo.before st.mem (singlePairTrials n d)
  let hi := D.singletonRow D.pair.val.2 D.pair.val.1 A.bank st.sel next.1 A.value
  change (hi.before next.2 _).2 x = _
  rw [hi.final_outside _ _ x (.inr singles)]
  change (lo.before st.mem _).2 x = _
  rw [lo.final_outside _ _ x (.inr singles)]
  apply D.before_invariant m (fun u => u x = m x) rfl _ _ le_rfl
  intro p _ z old
  apply (D.visit_outside p z x (.inr ?_)).trans old
  have endBound := Nat.mul_le_mul_right D.stride (LocalRow.index_lt p)
  rw [Nat.succ_mul] at endBound
  have upper := pack.trans ((Nat.le_add_right ..).trans singles)
  change D.base + packetIndex p*D.stride + bankWidth n b h K s ≤ x
  omega

/-- A word of an already emitted triple survives both the actual strict-side
scatter/append and the subsequent native declaration check. -/
theorem StrictReturn.directory_word {D : PacketRowData n d blocks b h K s} {A : SideData n d blocks b h}
    {pub : Arg → Word w} {src : Set ℕ} {actual : ℕ} {r t : Bank w} {m mt : Memory w}
    (ready : SideReady D A pub src r m) (ret : StrictReturn D A src actual r m t mt) (x : ℕ)
    (singles : A.bank+d^(n+1)*d^(n+1)*(blocks*(h*b)) ≤ x) (old : x < A.out)
    (subtotal : actual+(n+1) ≤ x) (scratch : LocalRow.head (layout D A.power A.header) n b h K s+8+h ≤ x) :
    mt x = m x := by
  obtain ⟨u,mu,side,check⟩ := ret.stages
  have eqCheck := check.outside x ⟨.inr subtotal,.inr scratch⟩
  have eqAppend := (OwnedVertex.rowImage_frame (blocks := blocks) D.axis D.pair D.high D.base D.stride
    (selectorWidth n K h) A.out (readings (scattered D A m)) (packetTrials n d blocks)).2 x old
  have eqScatter := scattered_after_singletons D A m x ready.stride.ge ready.packetsBeforeSingletons singles
  exact Fin.ext (eqCheck.trans (((congrFun side.image x).trans eqAppend).trans (congrArg Fin.val eqScatter)))

/-- On the allocated team frame every past triple is protected. The bound follows
from the native allocation and checker layout even for addresses outside the input source set. -/
theorem PhysicalSetup.strict_directory_word {l : TeamRowPrepare.Layout} {A : Data n l.d blocks b h K s}
    {owner : Fin l.d → ℕ} {power base stop actual claimed : ℕ}
    {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ} {pub : Arg → Word w} {original m mt : Memory w}
    {r t : Bank w} {src : Set ℕ} (P : PhysicalSetup A owner power base stop actual claimed rows pub original)
    (pair : Symbols l.d) (high : Bool) (sel cross out : ℕ)
    (ready : SideReady (A.packet pair high sel cross) (A.side power l.header out) pub src r m)
    (ret : StrictReturn (A.packet pair high sel cross) (A.side power l.header out) src actual r m t mt)
    {x : ℕ} (past : base ≤ x) (below : x < out) : mt x = m x := by
  have highBank := P.allocation.orderSingles.trans past
  have scratch := P.afterScratch.trans ((Nat.le_add_right ..).trans highBank)
  have subtotal : actual+(n+1) ≤ A.packetBase :=
    P.checker.beforeClaim.trans ((Nat.le_add_right ..).trans P.checker.beforeBank)
  have packet : A.packetBase ≤ LocalRow.head (TeamRowSources.rowLayout A l power) n b h K s :=
    LocalRow.bank_le_head (TeamRowSources.rowLayout A l power) n b h K s
  exact ret.directory_word ready x highBank below
    (subtotal.trans (packet.trans ((Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans scratch)))) scratch

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamOwnedDiagonalSound
section
/-! # Reading the actual private choices of an arbitrary returned diagonal role

Only the singleton scatter can draw private bits. Its actual chronological event
word determines the scattered bank even if it differs from the supplied witness.
The unsigned checker reads the declaration and preserves the recovered bank,
previous vertex records and the source words of later roles.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.Owned RoutingISA.OwnedStages Physical Physical.Owned Scatter Padding.Banks
open TeamRowSources VPVNP.BurstRAM DiagonalResidueRAM

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout}
variable {A : Data n l.d blocks b h K s} {owner : Fin l.d → ℕ} {power base stop actual claimed : ℕ}
variable {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {original m mt : Memory w} {r t : Bank w} {es : List (TeamRAM.Event w)}

/-- The complete return has precisely its recovered private singleton word. Its checker
proves the claimed row, retains the true bank and leaves every previous vertex address alone.
The argument uses only the decoded declaration and native readiness conditions. -/
theorem diagonal_role_recover (g : Fin l.d)
    (ready : DiagonalReady A l power g pub r m)
    (protection : OwnedStages.Protected (rowLayout A l power) n (pub 0).val (source l power n))
    (input : CheckImage (rowLayout A l power) (source l power n) n actual claimed rows m)
    (space : LocalRow.Space (rowLayout A l power) w n b h K s (readings pub 0) actual claimed)
    (labelsFit : l.d^(n+1) ≤ 2^w) (capFit : declarationCap n l.d blocks b h s < 2^w)
    (afterScratch : LocalRow.head (rowLayout A l power) n b h K s+8+h ≤ A.singleBase)
    (afterSingles : A.singleBase+l.d^(n+1)*l.d^(n+1)*(blocks*(h*b)) ≤ base)
    (checkSafe : ∀ x ∈ source l power n, LocalRow.Protected n h actual
      (LocalRow.head (rowLayout A l power) n b h K s) x)
    (run : Runs pub mac (diagonalRole n b h K s) r m es t mt) :
    let q := key (g,g)
    let D := A.single g g (l.view q) (l.crossing q)
    let E := D.withTape (ChoiceTape.extend (es.flatMap TeamRAM.Event.choices))
    TraceOK es (rowChoices E.selected E.localBits) es.length ∧
      readings t 7 = readings r 7 ∧ readings t 22 = readings r 22 ∧ readings t 23 = readings r 23 ∧
      (∀ j, subtotals itemRow (crossCount b s A.select) A.axis (Sym2.mk g g) j = rows (Sym2.mk g g) j) ∧
      (∀ x, A.BankWord x → mt x = (E.before m (singlePairTrials n l.d)).2 x) ∧
      (∀ x ∈ source l power n, mt x = m x) ∧ ∀ x ≥ base, mt x = m x := by
  intro q D E
  obtain ⟨gs,u,mu,hs,rfl,stage,checker⟩ := CellDispatch.seq_split run
  have unsigned := checker.unsigned_events (LocalRow.diagonalChecked_unsigned n b h K s)
  have quiet : TraceOK hs [] hs.length :=
    ⟨rfl,List.flatMap_eq_nil_iff.mpr fun e he => (unsigned e he).1,fun e he => (unsigned e he).2⟩
  have tape : (gs++hs).flatMap TeamRAM.Event.choices = gs.flatMap TeamRAM.Event.choices := by
    simp only [List.flatMap_append,quiet.2.1,List.append_nil]
  let L := rowLayout A l power
  let rowBits := gs.flatMap TeamRAM.Event.choices
  let recovered := D.withTape (ChoiceTape.extend rowBits)
  have identified : E = recovered := congrArg (fun bits => D.withTape (ChoiceTape.extend bits)) tape
  obtain ⟨trace,_,held,_,_,image⟩ := singleStage_recover pub mac L D (source l power n) r m
    ready.entry ready.selector ready.crossing ready.loaded ready.fit ready.prepared ready.fields.1 ready.fields.2
    ready.labels ready.bank ready.room.frameFit ready.room.keys ready.room.allocation stage
  change mu = (recovered.before m (singlePairTrials n l.d)).2 at image
  have prep : recovered.PreparedRow (source l power n) m := D.prepared_withTape _ m ready.prepared
  have keep x (hx : x ∈ source l power n) : mu x = m x :=
    (congrFun image x).trans (recovered.before_source m prep _ x hx)
  have im := input.transfer keep
  have en := ready.entry.keep held
  have checked := (LocalRow.diagonalChecked_run pub mac u mu L A.axis g b h K s actual claimed A.select rows
    (protection.loaded ready.loaded keep) im.actualAt im.claimedAt im.table space rfl labelsFit capFit
    en.zero en.one en.axis en.left en.right).sound checker
  obtain ⟨truth,ret⟩ := checked
  rw [identified]
  refine ⟨?_,ret.vertex.trans (congrArg Fin.val (held 7 (by decide))),
    ret.cursor.trans (congrArg Fin.val (held 22 (by decide))),
    ret.bound.trans (congrArg Fin.val (held 23 (by decide))),truth,?_,?_,?_⟩
  · have joined := trace.append quiet
    rw [List.append_nil] at joined
    refine ⟨rfl,joined.2.1.trans ?_,joined.2.2⟩
    congr! 1
  · intro x word
    exact (Fin.ext (ret.outside x (checker_bank_protected A power l.header actual claimed (readings pub 0)
      space afterScratch x word))).trans (congrFun image x)
  · intro x hx
    exact (Fin.ext (ret.outside x (checkSafe x hx))).trans (keep x hx)
  · intro x hx
    have above := afterSingles.trans hx
    have single : A.singleBase ≤ x := (Nat.le_add_right ..).trans above
    have low : actual+(n+1) ≤ L.bank :=
      space.beforeClaim.trans ((Nat.le_add_right ..).trans space.beforeBank)
    have head := LocalRow.bank_le_head L n b h K s
    have hi : LocalRow.head L n b h K s+8+h ≤ x := afterScratch.trans single
    have check := ret.outside x ⟨.inr (by omega),.inr hi⟩
    exact (Fin.ext check).trans ((congrFun image x).trans (recovered.final_outside m _ x (.inr above)))

/-- The physical setup and actual outer prepare supply all the operands for inverting
an arbitrary normal return, including the true grouping coordinate and public owner cursor. -/
theorem PhysicalSetup.diagonal_role_sound (P : PhysicalSetup A owner power base stop actual claimed rows pub original)
    (g : Fin l.d) (same : ∀ x ∈ source l power n, m x = original x)
    (prep : TeamRowPrepare.ReadyRow l (readings m) (key (g,g)) (.ofWords r m))
    (run : Runs pub mac (diagonalRole n b h K s) r m es t mt) :
    let q := key (g,g)
    let D := A.single g g (l.view q) (l.crossing q)
    let E := D.withTape (ChoiceTape.extend (es.flatMap TeamRAM.Event.choices))
    TraceOK es (rowChoices E.selected E.localBits) es.length ∧
      readings t 7 = readings r 7 ∧ readings t 22 = q ∧ readings t 23 = l.d*l.d ∧
      (∀ j, subtotals itemRow (crossCount b s A.select) A.axis (Sym2.mk g g) j = rows (Sym2.mk g g) j) ∧
      (∀ x, A.BankWord x → mt x = (E.before m (singlePairTrials n l.d)).2 x) ∧
      (∀ x ∈ source l power n, mt x = m x) ∧ ∀ x ≥ base, mt x = m x := by
  have before : base ≤ stop := (Nat.le_add_right ..).trans P.capacity
  have ready := diagonal_ready P.seed P.allocation g r before same prep
  have protect : OwnedStages.Protected (rowLayout A l power) n (pub 0).val (source l power n) := by
    change OwnedStages.Protected _ _ (readings pub 0) _
    rw [P.seed.frame]
    exact frame_protected
  obtain ⟨trace,vert,cur,bound,rest⟩ := diagonal_role_recover g ready protect (P.image.transfer same) P.checker
    P.labelsFit P.capFit P.afterScratch P.allocation.orderSingles P.checkSafe run
  exact ⟨trace,vert,cur.trans prep.cursor,bound.trans prep.bound,rest⟩

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamOwnedRoleCosts
section
/-! # Charging the row programs at their actual dispatch keys

The quotient and remainder of the native counter select an ordered endpoint
view. Its physical role allowance is exactly the sum used by the scatter,
vertex emission and declaration check on that side. The same keys occur in
the linear team clock and in its sum over ordered symbol pairs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.OwnedStages Physical Scatter Padding.Banks TeamRowSources TeamRowClock

variable {n d blocks b h K s : ℕ}

/-- Physical role allowance for the native outer row cursor, with zero outside
the allocated table of ordered pairs. -/
def physicalCostAt (l : TeamRowPrepare.Layout) (blocks b h K s : ℕ) (axis : Fin (n+1)) (q : ℕ) :=
  roleAt (physicalRoleTicks blocks b h K s axis : Fin l.d → Fin l.d → ℕ) q

/-- A valid outer cursor retrieves the two symbols of its finite product index. -/
theorem physicalCostAt_pair (l : TeamRowPrepare.Layout) (blocks b h K s : ℕ) (axis : Fin (n+1))
    (q : Fin (l.d*l.d)) :
    physicalCostAt l blocks b h K s axis q.val =
      physicalRoleTicks blocks b h K s axis (pairAt l.d q).1 (pairAt l.d q).2 := by
  simp only [physicalCostAt,roleAt,dite_eq_left q.isLt,Fin.eta,pairAt]

/-- The key of an oriented pair addresses its exact charged role. -/
theorem physicalCostAt_key (l : TeamRowPrepare.Layout) (blocks b h K s : ℕ) (axis : Fin (n+1))
    (alphabet : l.d = d) (p : Fin d × Fin d) :
    physicalCostAt l blocks b h K s axis (key p) = physicalRoleTicks blocks b h K s axis p.1 p.2 := by
  subst d
  exact roleAt_pair _ p.1 p.2

private theorem strict_check (i : Fin (n+1)) (pair : Symbols d) :
    strictCheckTicks i pair blocks b h K s = LocalRow.strictTicks n b h K s blocks i pair := by
  simp only [strictCheckTicks,LocalRow.strictTicks,show LocalRow.finish.slots = 5 from rfl,Nat.add_assoc]

private theorem diagonal_check (i : Fin (n+1)) (g : Fin d) :
    diagonalCheckTicks i g blocks b h K s = LocalRow.diagonalTicks n b h K s blocks i g := by
  simp only [diagonalCheckTicks,LocalRow.diagonalTicks,show LocalRow.finish.slots = 5 from rfl,Nat.add_assoc]

/-- Both possible endpoint orders of a strict row charge the physical packet,
the two singleton orientations, the directory pass and the strict checker. -/
theorem strictRole_ticks (D : PacketRowData n d blocks b h K s) (S : SideData n d blocks b h) :
    physicalRoleTicks blocks b h K s D.axis (oriented D.pair D.high).1 (oriented D.pair D.high).2 =
      sideCost D S + LocalRow.strictTicks n b h K s blocks D.axis D.pair := by
  let first := D.singletonRow D.pair.val.1 D.pair.val.2 S.bank 0 0 S.value
  let second := D.singletonRow D.pair.val.2 D.pair.val.1 S.bank 0 0 S.value
  have cost := strict_stage_cost (K := K) (s := s) D.axis D.pair first second
    ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
  dsimp only at cost
  rw [strict_check] at cost
  cases high : D.high
  · exact cost.1
  · exact cost.2

/-- On the actual directed key, the physical cost equals the allowance of
`strictRole_run` for the real packet and singleton bank data. -/
theorem physicalCostAt_strict (l : TeamRowPrepare.Layout) (A : Data n d blocks b h K s)
    (alphabet : l.d = d) (pair : Symbols d) (high : Bool) (sel cross power header out : ℕ) :
    physicalCostAt l blocks b h K s A.axis (key (oriented pair high)) =
      sideCost (A.packet pair high sel cross) (A.side power header out) +
        LocalRow.strictTicks n b h K s blocks A.axis pair := by
  rw [physicalCostAt_key l blocks b h K s A.axis alphabet]
  exact strictRole_ticks (A.packet pair high sel cross) (A.side power header out)

/-- A repeated-symbol dispatch key pays exactly one singleton pass and the
actual diagonal declaration checker. -/
theorem physicalCostAt_diagonal (l : TeamRowPrepare.Layout) (A : Data n d blocks b h K s)
    (alphabet : l.d = d) (g : Fin d) (sel cross : ℕ) :
    physicalCostAt l blocks b h K s A.axis (key (g,g)) =
      singleStageCost (A.single g g sel cross) + LocalRow.diagonalTicks n b h K s blocks A.axis g := by
  rw [physicalCostAt_key l blocks b h K s A.axis alphabet,← diagonal_check]
  exact diagonal_stage_cost _ _ _ rfl rfl rfl

/-- The linear native scan charges each role exactly when the physical owner
table assigns its first symbol to the team. Setup and the final guard occur once. -/
theorem ticks_physicalCostAt (l : TeamRowPrepare.Layout) (owner : ℕ → ℕ)
    (blocks b h K s : ℕ) (axis : Fin (n+1)) :
    ticks l owner (physicalCostAt l blocks b h K s axis) =
      TeamRowPrepare.setup.slots + teamClock (fun u : Fin l.d => owner u.val) l.teamID
        (TeamRowPrepare.prepare.slots+5) (physicalRoleTicks blocks b h K s axis) + 1 := by
  rw [ticks,linear_teamClock]
  simp only [physicalCostAt,roleAt_pair]

/-- Changing from the dispatch alphabet to the schedule's equal alphabet gives
the exact clock used by `checkedTeamTicks_le_sq` and its eventual exterior bound. -/
theorem ticks_at_scheduled_alphabet (l : TeamRowPrepare.Layout) (owner : ℕ → ℕ)
    (blocks b h K s : ℕ) (axis : Fin (n+1)) (alphabet : l.d = d) :
    ticks l owner (physicalCostAt l blocks b h K s axis) =
      ticks l owner (roleAt (physicalRoleTicks blocks b h K s axis : Fin d → Fin d → ℕ)) := by
  subst d
  rfl

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamOwnedPhysicalRoles
section
/-! # Genuine native role histories for every physical row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open Physical Physical.Owned Scatter Padding.Banks TeamRowSources Tally
open RoutingISA RoutingISA.Owned RoutingISA.OwnedStages VPVNP.BurstRAM

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout}

/-- The two possible verified native role histories on a directed symbol row. -/
inductive PhysicalStages (A : Data n l.d blocks b h K s) (power actual : ℕ)
    (pub : Arg → Word w) (r : Bank w) (m : Memory w) (t : Bank w) (mt : Memory w) :
    Fin l.d × Fin l.d → Prop
  | strict (p : Symbols l.d) (high : Bool) (out : ℕ)
      (ready : SideReady (A.packet p high (l.view (key (oriented p high))) (l.crossing (key (oriented p high))))
        (A.side power l.header out) pub (source l power n) r m)
      (result : StrictReturn (A.packet p high (l.view (key (oriented p high))) (l.crossing (key (oriented p high))))
        (A.side power l.header out) (source l power n) actual r m t mt) : PhysicalStages A power actual pub r m t mt
        (oriented p high)
  | diagonal (g : Fin l.d)
      (verified : LocalRow.Return h actual (LocalRow.head (rowLayout A l power) n b h K s)
        (readings r) (readings (A.rowMem g g (l.view (key (g,g))) (l.crossing (key (g,g))) m))
        (subtotals itemRow (crossCount b s A.select) A.axis (Sym2.mk g g)) (.ofWords t mt)) :
        PhysicalStages A power actual pub r m t mt (g,g)

/-- The native return carries the real bank writes, source preservation, all
three loop cursors, and the concrete scatter/checker stages. -/
structure PhysicalReturn (A : Data n l.d blocks b h K s) (power actual : ℕ)
    (pub : Arg → Word w) (v : Fin l.d × Fin l.d) (r : Bank w) (m : Memory w) (t : Bank w) (mt : Memory w) : Prop where
  vertex : readings t 7 = readings r 7 + (if v.1 = v.2 then 0 else 3*strictVertices n l.d blocks)
  cursor : readings t 22 = key v
  bound : readings t 23 = l.d*l.d
  sourceWords : ∀ x ∈ source l power n, mt x = m x
  bankWords : ∀ x, A.BankWord x → mt x = A.rowMem v.1 v.2 (l.view (key v)) (l.crossing (key v)) m x
  stages : PhysicalStages A power actual pub r m t mt v

variable {A : Data n l.d blocks b h K s} {owner : Fin l.d → ℕ} {power base stop actual claimed : ℕ}
variable {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ} {pub : Arg → Word w} {original m : Memory w}

private theorem strict_ne (p : Symbols l.d) (high : Bool) : (oriented p high).1 ≠ (oriented p high).2 := by
  cases high
  · exact p.property.ne
  · exact p.property.ne'

private theorem strictTape (A : Data n l.d blocks b h K s) (p : Symbols l.d) (high : Bool) :
    let v := oriented p high
    let q := key v
    A.privateTapeAt l q = rowChoices packetTrialValid (A.packet p high (l.view q) (l.crossing q)).choices := by
  intro v q
  have hq : q < l.d*l.d := (finProdFinEquiv v).isLt
  have pair : pairAt l.d ⟨q,hq⟩ = v := finProdFinEquiv.symm_apply_apply v
  rw [Data.privateTapeAt,dite_eq_left hq,pair,Data.privateRowBits]
  cases high
  · exact dite_eq_left p.property
  · simp only [v,oriented,ite_true,Prod.fst_swap,Prod.snd_swap,Prod.swap_swap,
      dite_eq_right (not_lt_of_ge p.property.le),dite_eq_left p.property]

private theorem strictBank (A : Data n l.d blocks b h K s) (p : Symbols l.d) (high : Bool)
    (sel cross : ℕ) (m : Memory w) :
    A.rowMem (oriented p high).1 (oriented p high).2 sel cross m = A.strictMem p high sel cross m := by
  cases high
  · exact dite_eq_left p.property
  · simp only [Data.rowMem,oriented,ite_true,Prod.fst_swap,Prod.snd_swap,
      dite_eq_right (not_lt_of_ge p.property.le),dite_eq_left p.property]

/-- Execute an authentic strict row starting from the actual prepared registers and resident delivered streams. -/
theorem PhysicalSetup.strictRun (P : PhysicalSetup A owner power base stop actual claimed rows pub original)
    (mac : TeamOpcode.Macros w 8) (p : Symbols l.d) (high : Bool) (owned : owner (oriented p high).1 = l.teamID)
    (r : Bank w) (same : ∀ x ∈ source l power n, m x = original x)
    (output : readings r 7 = base+3*vertexPrefix l (wordOwner owner) n blocks (key (oriented p high)))
    (prep : TeamRowPrepare.ReadyRow l (readings m) (key (oriented p high)) (.ofWords r m)) :
    let v := oriented p high
    let q := key v
    TraceRun pub mac (strictRole n b h K s) r m (A.privateTapeAt l q) (physicalCostAt l blocks b h K s A.axis q)
      (PhysicalReturn A power actual pub v r m) := by
  intro v q
  let out := base+3*vertexPrefix l (wordOwner owner) n blocks q
  have before : base ≤ out := Nat.le_add_right ..
  have room := P.strictRoom p high owned
  have ready := strict_ready P.seed P.allocation p high r out output before room same prep
    (P.selectorWords p high owned) (P.crossingWords p high owned)
  have dir (x : ℕ) (hx : x ∈ source l power n) : x < out ∨ out+(2*blocks*(l.d.choose 2)^n)*(3*2^n) ≤ x := by
    rcases P.allocation.outside hx with low | hi
    · have packet : A.packetBase ≤ A.singleBase := (Nat.le_add_right ..).trans P.allocation.orderPackets
      have single : A.singleBase ≤ base := (Nat.le_add_right ..).trans P.allocation.orderSingles
      exact Or.inl (low.trans_le (packet.trans (single.trans before)))
    · exact Or.inr (room.trans hi)
  have run := strictRole_run (mac := mac) (A.packet p high (l.view q) (l.crossing q)) (A.side power l.header out) r m ready
    actual claimed rows (P.image.transfer same) P.checker P.labelsFit P.packetFit P.capFit P.authentic dir P.checkSafe
  rw [strictTape A p high,physicalCostAt_strict l A rfl p high (l.view q) (l.crossing q) power l.header out]
  apply run.mono le_rfl
  intro t mt ht
  have vertex : readings t 7 = out+(2*blocks*(l.d.choose 2)^n)*(3*2^n) := ht.vertex
  obtain ⟨u,mu,side,verified⟩ := ht.stages
  refine ⟨?_,ht.cursors.1.trans prep.cursor,ht.cursors.2.trans prep.bound,ht.source,?_,.strict p high out ready ht⟩
  · rw [ite_eq_right (strict_ne p high),output,vertex]
    simp only [strictVertices,out,q,v,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  · intro x hx
    rw [strictBank A p high]
    exact (Fin.ext (verified.outside x (checker_bank_protected A power l.header actual claimed _
      P.checker P.afterScratch x hx))).trans (A.strictSide_words p high _ _ power l.header out ready side x hx)

/-- Execute the one-family diagonal callback, using the empty common crossing stream and the local private bits. -/
theorem PhysicalSetup.diagonalRun (P : PhysicalSetup A owner power base stop actual claimed rows pub original)
    (mac : TeamOpcode.Macros w 8) (g : Fin l.d) (r : Bank w) (same : ∀ x ∈ source l power n, m x = original x)
    (prep : TeamRowPrepare.ReadyRow l (readings m) (key (g,g)) (.ofWords r m)) :
    let q := key (g,g)
    TraceRun pub mac (diagonalRole n b h K s) r m (A.privateTapeAt l q) (physicalCostAt l blocks b h K s A.axis q)
      (PhysicalReturn A power actual pub (g,g) r m) := by
  intro q
  have room : base ≤ stop := (Nat.le_add_right ..).trans P.capacity
  have run := diagonalRole_dispatch_framed mac P.seed P.allocation g r room same prep P.image P.authentic
    P.checker P.labelsFit P.capFit P.afterScratch P.checkSafe
  rw [physicalCostAt_diagonal l A rfl g (l.view q) (l.crossing q)]
  apply run.mono le_rfl
  rintro t mt ⟨⟨vertex,cursor,bound,_,bank,src⟩,checked⟩
  exact ⟨by simpa only [ite_true,Nat.add_zero] using vertex,cursor,bound,src,bank,.diagonal g checked⟩

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamOwnedPhysicalRun
section
/-! # Native execution of every owned row and publication of the verified banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open Physical Physical.Owned Scatter Padding.Banks TeamRowSources Tally
open RoutingISA RoutingISA.Owned RoutingISA.OwnedStages VPVNP.BurstRAM

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout}
variable {A : Data n l.d blocks b h K s} {owner : Fin l.d → ℕ} {power base stop actual claimed : ℕ}
variable {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ} {pub : Arg → Word w} {original m : Memory w}

/-- Choose the physical role by the two actual symbols returned by the native preparation. -/
theorem PhysicalSetup.roleRun (P : PhysicalSetup A owner power base stop actual claimed rows pub original)
    (mac : TeamOpcode.Macros w 8) (v : Fin l.d × Fin l.d) (owned : owner v.1 = l.teamID)
    (r : Bank w) (same : ∀ x ∈ source l power n, m x = original x)
    (output : readings r 7 = base+3*vertexPrefix l (wordOwner owner) n blocks (key v))
    (prep : TeamRowPrepare.ReadyRow l (readings m) (key v) (.ofWords r m)) :
    TraceRun pub mac (if v.1 = v.2 then diagonalRole n b h K s else strictRole n b h K s) r m
      (A.privateTapeAt l (key v)) (physicalCostAt l blocks b h K s A.axis (key v))
      (PhysicalReturn A power actual pub v r m) := by
  rcases v with ⟨a,e⟩
  change TraceRun pub mac (if a = e then _ else _) _ _ _ _ _
  rcases lt_trichotomy a e with lo | eq | hi
  · rw [ite_eq_right lo.ne]
    exact P.strictRun mac ⟨(a,e),lo⟩ false owned r same output prep
  · subst e
    rw [ite_eq_left rfl]
    exact P.diagonalRun mac a r same prep
  · rw [ite_eq_right hi.ne']
    exact P.strictRun mac ⟨(e,a),hi⟩ true owned r same output prep

/-- Native completion carries the real vertex count, every local packet and singleton read,
and the preserved source words. The pre-publication memory is the genuine return of the row scan. -/
structure PhysicalCompletion (A : Data n l.d blocks b h K s) (owner : Fin l.d → ℕ)
    (power base : ℕ) (original : Memory w) (J : ℕ → Memory w → Prop) (t : Bank w) (mt : Memory w) : Prop where
  vertex : readings t 7 = base+3*vertexPrefix l (wordOwner owner) n blocks (l.d*l.d)
  views : ∀ x : View n l.d blocks (h*b), owner (x.row A.axis).1 = l.teamID → A.Holds mt x
  count : readings mt (l.frame+46) = vertexPrefix l (wordOwner owner) n blocks (l.d*l.d)
  sourceWords : ∀ a ∈ source l power n, a ≠ l.frame+46 → mt a = original a
  publication : ∃ pre : Memory w, J (l.d*l.d) pre ∧ mt = publishVertexCount pre l.frame
    (vertexPrefix l (wordOwner owner) n blocks (l.d*l.d))

/-- Execute the complete native program. An additional property of the returned memory
can be propagated by inspecting its genuine scatter and checker histories on each owned row. -/
theorem PhysicalSetup.physical_run_induction (P : PhysicalSetup A owner power base stop actual claimed rows pub original)
    (mac : TeamOpcode.Macros w 8) (r : Bank w) (J : ℕ → Memory w → Prop) (start : J 0 original)
    (skip : ∀ v : Fin l.d × Fin l.d, owner v.1 ≠ l.teamID → ∀ mu, J (key v) mu → J (key v+1) mu)
    (step : ∀ v : Fin l.d × Fin l.d, owner v.1 = l.teamID → ∀ u mu t mt,
      J (key v) mu → readings u 7 = base+3*vertexPrefix l (wordOwner owner) n blocks (key v) →
      PhysicalStages A power actual pub u mu t mt v → J (key v+1) mt) :
    TraceRun pub mac (ownedGroups n b h K s) r original (choices l (wordOwner owner) (A.privateTapeAt l))
      (4+(ticks l (wordOwner owner) (physicalCostAt l blocks b h K s A.axis)+11))
      (PhysicalCompletion A owner power base original J) := by
  let I (q : ℕ) (mu : Memory w) := (∀ a ∈ source l power n, mu a = original a) ∧ A.Past (l := l) owner q mu ∧ J q mu
  have first : I 0 original := ⟨fun _ _ => rfl,A.past_zero owner original,start⟩
  have inventory (q : ℕ) (mu : Memory w) (hi : I q mu) := P.inventory hi.1
  have pairKey (q : Fin (l.d*l.d)) : key (pairAt l.d q) = q.val :=
    congrArg Fin.val (finProdFinEquiv.apply_symm_apply q)
  have ownerEq (q : Fin (l.d*l.d)) : wordOwner owner (q.val/l.d) = owner (pairAt l.d q).1 := by
    have digit := (key_digits (pairAt l.d q)).1
    rw [pairKey q] at digit
    rw [digit,wordOwner,dite_eq_left (pairAt l.d q).1.isLt]
  have miss (q : ℕ) (hq : q < l.d*l.d) (ho : wordOwner owner (q/l.d) ≠ l.teamID)
      (mu : Memory w) (hi : I q mu) : I (q+1) mu := by
    let f : Fin (l.d*l.d) := ⟨q,hq⟩
    have foreign : owner (pairAt l.d f).1 ≠ l.teamID := (ownerEq f) ▸ ho
    have old : J (key (pairAt l.d f)) mu := (pairKey f).symm ▸ hi.2.2
    have vk : key (pairAt l.d f) = q := pairKey f
    exact ⟨hi.1,Data.Past.skip f hi.2.1 foreign,by simpa only [vk] using skip _ foreign mu old⟩
  have visit (q : ℕ) (hq : q < l.d*l.d) (ho : wordOwner owner (q/l.d) = l.teamID)
      (u : Bank w) (mu : Memory w) (hi : I q mu)
      (output : readings u 7 = base+3*vertexPrefix l (wordOwner owner) n blocks q)
      (prep : TeamRowPrepare.ReadyRow l (readings mu) q (.ofWords u mu)) :
      TraceRun pub mac (if q/l.d = q%l.d then diagonalRole n b h K s else strictRole n b h K s) u mu
        (A.privateTapeAt l q) (physicalCostAt l blocks b h K s A.axis q) (fun t mt =>
          I (q+1) mt ∧ readings t 7 = readings u 7+(if q/l.d = q%l.d then 0 else 3*strictVertices n l.d blocks) ∧
          readings t 22 = q ∧ readings t 23 = l.d*l.d) := by
    let f : Fin (l.d*l.d) := ⟨q,hq⟩
    let v := pairAt l.d f
    have vk : key v = q := pairKey f
    have owned : owner v.1 = l.teamID := (ownerEq f) ▸ ho
    have digits := key_digits v
    rw [vk] at digits
    have eq : (q/l.d = q%l.d) ↔ (v.1 = v.2) := by rw [digits.1,digits.2]; exact ⟨Fin.ext,congrArg Fin.val⟩
    have branch {α : Type} (x y : α) : (if q/l.d = q%l.d then x else y) = (if v.1 = v.2 then x else y) := by
      by_cases hd : q/l.d = q%l.d
      · simp only [ite_eq_left hd,ite_eq_left (eq.mp hd)]
      · simp only [ite_eq_right hd,ite_eq_right (fun hv => hd (eq.mpr hv))]
    have output' : readings u 7 = base+3*vertexPrefix l (wordOwner owner) n blocks (key v) := vk.symm ▸ output
    have run := P.roleRun mac v owned u hi.1 output' (vk.symm ▸ prep)
    rw [branch,branch]
    rw [vk] at run
    apply run.mono le_rfl
    intro t mt ret
    have next : A.Past (l := l) owner (q+1) mt := P.past_step f hi.2.1 (by simpa only [vk] using ret.bankWords)
    exact ⟨⟨fun x hx => (ret.sourceWords x hx).trans (hi.1 x hx),next,
      by simpa only [vk] using step v owned u mu t mt (vk.symm ▸ hi.2.2) output' ret.stages⟩,
      ret.vertex,ret.cursor.trans vk,ret.bound⟩
  have run := ownedGroups_run pub mac n blocks b h K s l (wordOwner owner) (physicalCostAt l blocks b h K s A.axis)
    (A.privateTapeAt l) I base r original P.fits P.seed.frame first inventory miss visit
  apply run.mono le_rfl
  rintro t mt ⟨vertex,pre,hi,published⟩
  obtain ⟨views,count,src⟩ := P.publish_readback hi.2.1 hi.1 published
  exact ⟨vertex,views,count,src,pre,hi.2.2,published⟩

/-- All owned row inputs are correct in the final returned memory of the assembled native evaluator. -/
theorem ownedGroups_physical_run (P : PhysicalSetup A owner power base stop actual claimed rows pub original)
    (mac : TeamOpcode.Macros w 8) (r : Bank w) :
    TraceRun pub mac (ownedGroups n b h K s) r original (choices l (wordOwner owner) (A.privateTapeAt l))
      (4+(ticks l (wordOwner owner) (physicalCostAt l blocks b h K s A.axis)+11))
      (PhysicalCompletion A owner power base original (fun _ _ => True)) :=
  P.physical_run_induction mac r (fun _ _ => True) trivial (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial)

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamOwnedReturn
section
/-! # Reconstructing the native group traversal and vertex publication

The row induction starts at the vertex pointer read from field 78 and visits
the actual branches in order. Each returning branch sees the vertex cursor for
its own prefix. The final store publishes the number of those vertex triples
in field 46.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.CellDispatch VPVNP.BurstRAM TeamRowPrepare

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- The exact four portions of a returning group program, including their
chronological events and the physical memory immediately before publication. -/
structure OwnedReturnTrace (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : Layout) (n b h K s : ℕ) (r : Bank w) (original : Memory w)
    (es : List (TeamRAM.Event w)) (t : Bank w) (mt : Memory w) where
  /-- Register bank after loading the directory pointer from frame field 78. -/
  initial : Bank w
  /-- Bank at ordinal zero after calculating the square row bound. -/
  scanStart : Bank w
  /-- Bank after the final ordered pair and the terminating loop guard. -/
  afterScan : Bank w
  /-- Complete memory image at entry to the count publication routine. -/
  pre : Memory w
  /-- Actual events of the initial pointer load. -/
  startEvents : List (TeamRAM.Event w)
  /-- Actual events of the row ordinal and bound initialization. -/
  setupEvents : List (TeamRAM.Event w)
  /-- One inner role history for each row ordinal, empty for an unowned row. -/
  rows : List (List (TeamRAM.Event w))
  /-- Complete row-loop trace, including preparation, dispatch, and cursor increments. -/
  rowEvents : List (TeamRAM.Event w)
  /-- Actual events computing and storing the final count in frame field 46. -/
  finishEvents : List (TeamRAM.Event w)
  start : Runs pub mac startVertices r original startEvents initial original
  setup : Runs pub mac TeamRowPrepare.setup initial original setupEvents scanStart original
  history : ReturnedRows pub mac l (strictRole n b h K s) (diagonalRole n b h K s)
    0 scanStart original rows rowEvents afterScan pre
  finish : Runs pub mac finishVertices afterScan pre finishEvents t mt
  chronology : es = startEvents ++ ((setupEvents ++ rowEvents) ++ finishEvents)

variable {l : Layout} {n blocks b h K s : ℕ} {r : Bank w} {original : Memory w}
variable {es : List (TeamRAM.Event w)} {t : Bank w} {mt : Memory w}

/-- Replay all four pieces of the recovered history. -/
theorem OwnedReturnTrace.runs (H : OwnedReturnTrace pub mac l n b h K s r original es t mt) :
    Runs pub mac (ownedGroups n b h K s) r original es t mt := by
  rw [H.chronology]
  exact H.start.seq ((H.setup.seq H.history.runs).seq H.finish)

/-- The private tape is the chronological concatenation of just the inner
role words. All events, including the final public count store, have positive sign. -/
theorem OwnedReturnTrace.traceOK (H : OwnedReturnTrace pub mac l n b h K s r original es t mt) :
    DiagonalResidueRAM.TraceOK es (H.rows.flatMap (List.flatMap TeamRAM.Event.choices)) es.length := by
  refine ⟨rfl,?_,H.runs.positive (ownedGroups_positive ..)⟩
  have zero {c : Code} {a ma fs z mz} (run : Runs pub mac c a ma fs z mz) (u : c.unsigned = true) :
      fs.flatMap TeamRAM.Event.choices = [] :=
    List.flatMap_eq_nil_iff.mpr fun e he => (run.unsigned_events u e he).1
  apply (congrArg (List.flatMap TeamRAM.Event.choices) H.chronology).trans
  simp only [List.flatMap_append,zero H.start (by decide),zero H.setup (by decide),zero H.finish (by decide),
    List.nil_append,List.append_nil,H.history.choices]

/-- Invert every actual return of the finite owned-group program. The
induction hypothesis may describe the entire private memory image and the
immutable deck. At each owned row the callback receives the true directory
cursor and a run of the concrete branch selected by the two symbols. -/
theorem ownedGroups_return_induction (n blocks b h K s : ℕ) (l : Layout) (owner : ℕ → ℕ)
    (I : ℕ → Memory w → Prop) (base : ℕ) (fit : l.Fits w) (frame : readings pub 0 = l.frame)
    (initial : I 0 original)
    (inventory : ∀ q mu, I q mu → l.Fields (readings mu) ∧ readings mu (l.frame+78) = base ∧
      ∀ g < l.d, readings mu (l.ownerBase+g) = owner g)
    (skip : ∀ q < l.d*l.d, owner (q/l.d) ≠ l.teamID → ∀ mu, I q mu → I (q+1) mu)
    (visit : ∀ q < l.d*l.d, owner (q/l.d) = l.teamID → ∀ u mu, I q mu →
      readings u 7 = base+3*vertexPrefix l owner n blocks q →
      ReadyRow l (readings mu) q (.ofWords u mu) → ∀ ys v mv,
      Runs pub mac (if q/l.d = q%l.d then diagonalRole n b h K s else strictRole n b h K s) u mu ys v mv →
      I (q+1) mv ∧ readings v 7 = readings u 7+(if q/l.d = q%l.d then 0 else 3*strictVertices n l.d blocks) ∧
        readings v 22 = q ∧ readings v 23 = l.d*l.d)
    (run : Runs pub mac (ownedGroups n b h K s) r original es t mt) :
    let N := l.d*l.d
    let count := vertexPrefix l owner n blocks N
    ∃ H : OwnedReturnTrace pub mac l n b h K s r original es t mt,
      readings H.scanStart 7 = base ∧ I N H.pre ∧ readings t 7 = base+3*count ∧
        mt = publishVertexCount H.pre l.frame count ∧ readings mt (l.frame+46) = count := by
  let J (q : ℕ) (v : Word w) (m : Memory w) := I q m ∧ v.val = base+3*vertexPrefix l owner n blocks q
  have room : l.frame+78 < 2^w := by have := fit.frameFit; omega
  have step {q : ℕ} {a : Bank w} {ma ys v mv} (hq : q < l.d*l.d) (hj : J q (a 7) ma)
      (rd : ReadyRow l (readings ma) q (.ofWords a ma))
      (actual : Visit pub mac l (strictRole n b h K s) (diagonalRole n b h K s) q a ma ys v mv) :
      Next l J q v mv := by
    have gd : q/l.d < l.d := (pairAt l.d ⟨q,hq⟩).1.isLt
    have word := (inventory q ma hj.1).2.2 _ gd
    cases actual with
    | skip miss =>
      have other : owner (q/l.d) ≠ l.teamID := word ▸ miss
      refine ⟨⟨skip q hq other ma hj.1,?_⟩,rd.cursor,rd.bound⟩
      simpa only [vertexPrefix,Finset.sum_range_succ,other,false_and,ite_false,Nat.add_zero] using hj.2
    | offDiagonal owned different role =>
      have own : owner (q/l.d) = l.teamID := word ▸ owned
      have hc := visit q hq own a ma hj.1 hj.2 rd _ _ _ (by simpa only [ite_eq_right different] using role)
      refine ⟨⟨hc.1,?_⟩,hc.2.2⟩
      change readings _ 7 = _
      have cursor : readings a 7 = _ := hj.2
      simp [hc.2.1,cursor,vertexPrefix,Finset.sum_range_succ,own,different,Nat.mul_add,Nat.add_assoc]
    | onDiagonal owned equal role =>
      have own : owner (q/l.d) = l.teamID := word ▸ owned
      have hc := visit q hq own a ma hj.1 hj.2 rd _ _ _ (by simpa only [ite_eq_left equal] using role)
      refine ⟨⟨hc.1,?_⟩,hc.2.2⟩
      change readings _ 7 = _
      have cursor : readings a 7 = _ := hj.2
      simp only [hc.2.1,cursor,vertexPrefix,Finset.sum_range_succ,equal,ne_self_iff_false,and_false,ite_false,
        ite_true,Nat.add_zero]
  obtain ⟨startEvents,init,mi,tail,rfl,start,rest⟩ := seq_split run
  obtain ⟨_,_,beginning,sameMem⟩ := startVertices_return frame room (inventory 0 original initial).2.1 start
  subst mi
  obtain ⟨scanEvents,afterScan,pre,finishEvents,rfl,scanRun,finishRun⟩ := seq_split rest
  have atZero : J 0 (init 7) original := ⟨initial,by simpa [vertexPrefix,readings] using beginning⟩
  obtain ⟨setupEvents,a,rows,rowEvents,rfl,setupRun,history,hj,_,_⟩ := scan_decode_indexed J fit frame
    (fun h => (inventory _ _ h.1).1) step atZero scanRun
  have countAt : readings afterScan 7 = _ := hj.2
  obtain ⟨_,_,same,published⟩ := finishVertices_return frame room (inventory _ pre hj.1).2.1 countAt finishRun
  have fits : vertexPrefix l owner n blocks (l.d*l.d) < 2^w := by
    have : readings afterScan 7 < 2^w := (afterScan 7).isLt
    omega
  refine ⟨⟨init,a,afterScan,pre,startEvents,setupEvents,rows,rowEvents,finishEvents,
    start,setupRun,history,finishRun,rfl⟩,(congrArg Fin.val (setupRun.keepsReg setup_keeps)).trans beginning,
    hj.1,same.trans countAt,published,?_⟩
  rw [published,publishVertexCount_here _ _ _ fits]

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeTripleFold
section
/-! # Complete chronological owned-vertex triple column

The prefix ends at precisely the physical cursor used by the native owned-group
program. A strict role appends its dense selected records, a diagonal role
preserves the existing column, and a foreign row performs no writes. Publication
of the resulting count preserves every completed record.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.TeamRows BorderVNP.Cube.Padding.Banks
open BorderVNP.Cube.Tally VPVNP.BurstRAM RoutingISA
open DiagonalTallyPacketEmit (Visit)
open scoped Classical

variable {w n d blocks b h K s : ℕ} {l : TeamRowPrepare.Layout}

/-- Emitted vertices from the first `q` positions of the native square-table loop. -/
noncomputable def visited (axis : Fin (n+1)) (blocks : ℕ) (owner : Fin d → ℕ) (team q : ℕ) :=
  ((List.finRange (d*d)).take q).flatMap (CubeVisits.teamRow axis blocks owner team)

private theorem prefix_step (axis : Fin (n+1)) (blocks : ℕ) (owner : Fin d → ℕ) (team : ℕ) (q : Fin (d*d)) :
    visited axis blocks owner team (q.val+1) = visited axis blocks owner team q.val ++ CubeVisits.teamRow axis blocks owner team q := by
  unfold visited
  rw [List.take_succ_eq_append_getElem (by simpa only [List.length_finRange] using q.isLt)]
  simp only [List.flatMap_append,List.getElem_finRange,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rfl

private theorem length_row (axis : Fin (n+1)) (blocks : ℕ) (i j : Fin d) :
    (CubeVisits.orderedRow axis blocks i j).length = if i=j then 0 else strictVertices n d blocks := by
  rcases lt_trichotomy i j with lo | rfl | hi
  · simp only [CubeVisits.orderedRow,dite_eq_left lo,ite_eq_right lo.ne,CubeVisits.row,List.length_ofFn]; rfl
  · simp only [CubeVisits.orderedRow,dite_eq_right (lt_irrefl i),List.length_nil,ite_true]
  · simp only [CubeVisits.orderedRow,dite_eq_right hi.not_gt,dite_eq_left hi,ite_eq_right hi.ne',CubeVisits.row,List.length_ofFn]; rfl

/-- The physical counter's prefix size is the actual number of entries in the
semantically ordered team directory, including both roles of a co-located pair. -/
theorem prefix_length (axis : Fin (n+1)) (blocks : ℕ) (owner : Fin l.d → ℕ) (q : ℕ) (bound : q ≤ l.d*l.d) :
    (visited axis blocks owner l.teamID q).length = vertexPrefix l (wordOwner owner) n blocks q := by
  induction q with
  | zero => simp [visited,vertexPrefix]
  | succ q ih =>
    let k : Fin (l.d*l.d) := ⟨q,bound⟩
    let p := pairAt l.d k
    rw [prefix_step axis blocks owner l.teamID k,List.length_append,ih (by omega)]
    have hx : wordOwner owner (q/l.d) = owner p.1 := by
      have lo : q/l.d < l.d := p.1.isLt
      simp only [wordOwner,lo,dite_true]; rfl
    have eq : q/l.d = q%l.d ↔ p.1=p.2 := by
      change p.1.val = p.2.val ↔ p.1 = p.2
      exact Fin.val_inj
    simp only [vertexPrefix,Finset.sum_range_succ,hx]
    change _ + (if owner p.1=l.teamID then CubeVisits.orderedRow axis blocks p.1 p.2 else []).length = _
    by_cases o : owner p.1=l.teamID <;> by_cases same : p.1=p.2 <;>
      simp [o,same,length_row,eq] <;> simp [CubeVisits.orderedRow]

variable (A : Data n l.d blocks b h K s)

local notation "reading" => visit A.packetBase (bankWidth n b h K s) A.select A.demand A.supply

/-- The physical triplets for all already visited owned vertices are resident
at the actual consecutive addresses of the team's output column. -/
def Past (owner : Fin l.d → ℕ) (base q : ℕ) (mem : Memory w) : Prop :=
  Stored (readings mem) base ((visited A.axis blocks owner l.teamID q).map reading)

theorem past_zero (owner : Fin l.d → ℕ) (base : ℕ) (mem : Memory w) : Past (l := l) A owner base 0 mem := by
  intro i
  exact Fin.elim0 (by simpa only [visited,List.take_zero,List.flatMap_nil,List.map_nil,List.length_nil] using i)

variable {A} {owner : Fin l.d → ℕ} {base : ℕ} {m mt : Memory w}

/-- The excluded foreign row contributes no slots. -/
theorem Past.skip (q : Fin (l.d*l.d)) (old : Past (l := l) A owner base q.val m)
    (miss : owner (pairAt l.d q).1 ≠ l.teamID) : Past (l := l) A owner base (q.val+1) m := by
  simpa only [Past,prefix_step,CubeVisits.teamRow,ite_eq_right miss,List.append_nil] using old

/-- An owned native role appends the physical column for its ordered row. -/
theorem Past.extend (q : Fin (l.d*l.d)) (old : Past (l := l) A owner base q.val m)
    (keep : ∀ a, base ≤ a → a < base+3*vertexPrefix l (wordOwner owner) n blocks q.val → mt a=m a)
    (appended : Stored (readings mt) (base+3*vertexPrefix l (wordOwner owner) n blocks q.val)
      ((CubeVisits.teamRow A.axis blocks owner l.teamID q).map reading)) : Past (l := l) A owner base (q.val+1) mt := by
  have count := prefix_length A.axis blocks owner q.val q.isLt.le
  unfold Past at old ⊢
  rw [prefix_step,List.map_append]
  apply Stored.append
  · apply old.preserve
    intro a lo hi
    simp only [List.length_map,count] at hi
    exact congrArg Fin.val (keep a lo hi)
  · simpa only [List.length_map,count] using appended

/-- A strict directed role appends the actual selected packet/vertex ranks
certified by `strict_stored`. -/
theorem Past.strict (q : Fin (l.d*l.d)) (old : Past (l := l) A owner base q.val m)
    (pair : Symbols l.d) (high : Bool) (atRole : pairAt l.d q = if high then pair.val.swap else pair.val)
    (own : owner (pairAt l.d q).1 = l.teamID)
    (keep : ∀ a, base ≤ a → a < base+3*vertexPrefix l (wordOwner owner) n blocks q.val → mt a=m a)
    (appended : Stored (readings mt) (base+3*vertexPrefix l (wordOwner owner) n blocks q.val)
      ((CubeVisits.row A.axis pair high blocks).map reading)) : Past (l := l) A owner base (q.val+1) mt := by
  apply old.extend q keep
  rw [CubeVisits.teamRow,ite_eq_left own,atRole]
  have lt := pair.property
  cases high
  · simpa only [Bool.false_eq_true,ite_false,CubeVisits.orderedRow,dite_eq_left lt] using appended
  · simpa only [ite_true,Prod.fst_swap,Prod.snd_swap,CubeVisits.orderedRow,dite_eq_right lt.not_gt,dite_eq_left lt] using appended

/-- A diagonal role keeps the already emitted records and appends no vertices. -/
theorem Past.diagonal (q : Fin (l.d*l.d)) (old : Past (l := l) A owner base q.val m)
    (same : (pairAt l.d q).1 = (pairAt l.d q).2)
    (keep : ∀ a, base ≤ a → a < base+3*vertexPrefix l (wordOwner owner) n blocks q.val → mt a=m a) :
    Past (l := l) A owner base (q.val+1) mt := by
  apply old.extend q keep
  intro i
  have empty : CubeVisits.teamRow A.axis blocks owner l.teamID q=[] := by
    dsimp only [CubeVisits.teamRow]
    split
    · simp only [CubeVisits.orderedRow,same,dite_eq_right (lt_irrefl _)]
    · rfl
  exact Fin.elim0 (by simpa only [empty,List.map_nil,List.length_nil] using i)

variable (A)

/-- After the true directory publication, frame word 46 is the length of the
owned semantic visit list, frame word 78 is its physical base, and every
published row has the exact three native words expected by the lookup. -/
theorem published (owner : Fin l.d → ℕ) (base : ℕ) (pre : Memory w) (r : Bank w)
    (past : Past (l := l) A owner base (l.d*l.d) pre)
    (ptr : readings pre (l.frame+78) = base) (frameBefore : l.frame+46 < base)
    (cursor : readings r 7 = base+3*vertexPrefix l (wordOwner owner) n blocks (l.d*l.d)) :
    let xs := CubeVisits.teamList A.axis blocks owner l.teamID
    let mt := publishVertexCount pre l.frame (vertexPrefix l (wordOwner owner) n blocks (l.d*l.d))
    readings mt (l.frame+46)=xs.length ∧ readings mt (l.frame+78)=base ∧
      ∀ i : Fin xs.length, (reading (xs.get i)).tripleAt (readings mt) (base+3*i.val) := by
  intro xs mt
  have full : visited A.axis blocks owner l.teamID (l.d*l.d)=xs := by
    simp only [visited,List.take_of_length_le (show (List.finRange (l.d*l.d)).length ≤ l.d*l.d by simp),xs,CubeVisits.teamList]
  have count := prefix_length A.axis blocks owner (l.d*l.d) le_rfl
  rw [full] at count
  have size : readings r 7 < 2^w := (r 7).isLt
  have fit : vertexPrefix l (wordOwner owner) n blocks (l.d*l.d) < 2^w := by omega
  refine ⟨(publishVertexCount_here _ _ _ fit).trans count.symm,
    (congrArg Fin.val (publishVertexCount_other _ _ _ _ (by omega))).trans ptr,?_⟩
  unfold Past at past
  rw [full] at past
  have final := past.preserve (y := readings mt) (fun a lo _ =>
    congrArg Fin.val (publishVertexCount_other _ _ _ _ (by omega)))
  intro i
  simpa only [List.getElem_map,List.get_eq_getElem] using final ⟨i.val,by simpa only [List.length_map] using i.isLt⟩

end FiniteEvaluator.CubeTriple

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeTripleStages
section
/-! # Directory progress at the genuine allocated row endpoints -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.TeamRows BorderVNP.Cube.Padding.Banks
open BorderVNP.Cube.TeamRowSources BorderVNP.Cube.Tally VPVNP.BurstRAM RoutingISA RoutingISA.OwnedStages

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout} {A : Data n l.d blocks b h K s}
variable {owner : Fin l.d → ℕ} {power base stop actual claimed : ℕ} {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ}
variable {pub : Arg → Word w} {original m mt : Memory w} {r t : Bank w}
variable (P : PhysicalSetup A owner power base stop actual claimed rows pub original)
include P

/-- Each concrete callback of the allocated scanner extends the full chronological
triple column. Separation from previous triples follows from the actual bank,
checker and cursor allocation and does not require them in the immutable inputs. -/
theorem stage (v : Fin l.d × Fin l.d) (owned : owner v.1 = l.teamID)
    (cursor : readings r 7 = base+3*vertexPrefix l (wordOwner owner) n blocks (key v))
    (old : Past (l := l) A owner base (key v) m)
    (done : PhysicalStages A power actual pub r m t mt v) : Past (l := l) A owner base (key v+1) mt := by
  cases done with
  | strict p high out ready result =>
    let q := finProdFinEquiv (oriented p high)
    have atPair : pairAt l.d q = oriented p high := finProdFinEquiv.symm_apply_apply _
    have actualCursor : out = base+3*vertexPrefix l (wordOwner owner) n blocks q.val :=
      ready.output.symm.trans cursor
    let D := A.packet p high (l.view q.val) (l.crossing q.val)
    let S := A.side power l.header out
    have subtotal : actual+(n+1) ≤ A.packetBase := P.checker.beforeClaim.trans ((Nat.le_add_right ..).trans P.checker.beforeBank)
    have packets : A.packetBase ≤ A.singleBase := (Nat.le_add_right ..).trans P.allocation.orderPackets
    have singles : A.singleBase ≤ base := (Nat.le_add_right ..).trans P.allocation.orderSingles
    have room : base ≤ out := actualCursor ▸ Nat.le_add_right ..
    apply old.strict q p high atPair (atPair ▸ owned)
    · intro x lo hi
      exact P.strict_directory_word p high _ _ out ready result lo (hi.trans_eq actualCursor.symm)
    · rw [← actualCursor]
      exact strict_stored D S ready result (subtotal.trans (packets.trans (singles.trans room)))
        (P.afterScratch.trans (singles.trans room))
  | diagonal g verified =>
    let q := finProdFinEquiv (g,g)
    have atPair : pairAt l.d q = (g,g) := finProdFinEquiv.symm_apply_apply _
    apply old.diagonal q (by rw [atPair])
    intro x lo _
    exact diagonalRole_directory g (l.view q.val) (l.crossing q.val) P.allocation P.checker P.afterScratch verified lo

/-- Every actual strict or diagonal callback keeps all words beyond the reserved
vertex column. A fixed deck placed there survives both scatters and the two
temporary arrays of the local declaration verifier. -/
theorem stage_above (v : Fin l.d × Fin l.d) (owned : owner v.1 = l.teamID)
    (cursor : readings r 7 = base+3*vertexPrefix l (wordOwner owner) n blocks (key v))
    (done : PhysicalStages A power actual pub r m t mt v) (a : ℕ) (upper : stop ≤ a) : mt a=m a := by
  have finalRoom : base ≤ stop := (Nat.le_add_right ..).trans P.capacity
  have singleRoom := P.allocation.orderSingles.trans (finalRoom.trans upper)
  have singles : A.singleBase ≤ a := (Nat.le_add_right ..).trans singleRoom
  have subtotal : actual+(n+1) ≤ A.packetBase := P.checker.beforeClaim.trans ((Nat.le_add_right ..).trans P.checker.beforeBank)
  have packets : A.packetBase ≤ A.singleBase := (Nat.le_add_right ..).trans P.allocation.orderPackets
  cases done with
  | strict p high out ready ret =>
    let q := key (oriented p high)
    let D := A.packet p high (l.view q) (l.crossing q)
    let S := A.side power l.header out
    have outEq : out=base+3*vertexPrefix l (wordOwner owner) n blocks q := ready.output.symm.trans cursor
    have ends : out+(2*blocks*(l.d.choose 2)^n)*(3*2^n) ≤ a := by
      rw [outEq]
      exact (P.strictRoom p high owned).trans upper
    obtain ⟨u,mu,side,check⟩ := ret.stages
    have above := OwnedVertex.rowImage_above (blocks := blocks) A.axis p high A.packetBase
      (bankWidth n b h K s) (selectorWidth n K h) out (readings (scattered D S m)) (Physical.Owned.packetTrials n l.d blocks)
    dsimp only at above
    rw [OwnedVertex.rowImage_cursor,OwnedVertex.selectedPrefix_end] at above
    have unchanged := scattered_after_singletons D S m a ready.stride.ge ready.packetsBeforeSingletons singleRoom
    exact Fin.ext ((check.outside a ⟨.inr (subtotal.trans (packets.trans singles)),.inr (P.afterScratch.trans singles)⟩).trans
      ((congrFun side.image a).trans ((above a ends).trans (congrArg Fin.val unchanged))))
  | diagonal g verified =>
    exact diagonalRole_directory g _ _ P.allocation P.checker P.afterScratch verified (finalRoom.trans upper)

/-- The machine-word count slot precedes the whole vertex directory in this
actual physical setup. -/
theorem frame_before : l.frame+46 < base := by
  have h₁ := P.allocation.frame
  have h₂ := P.allocation.orderPackets
  have h₃ := P.allocation.orderSingles
  omega

end FiniteEvaluator.CubeTriple

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0360
section


-- SOURCE OAI.Computability.BorderVNP.PackedRoutingWideFields
section
/-! # Publishing narrow history widths alongside wider geometry controls

The original route and private-program widths remain on the history's own
word wires. The geometry emitter can use a larger word for cell addresses,
task controls and packet offsets by connecting high-order bits to its
already available false input. Cell and site IDs keep their original keys.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddressCircuit

open Crossing CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork Diagonal.ExternalSew.FieldExport


variable {σ : Type*} {s m n C d k w b : ℕ} (F : Fields s m n C d k w σ)

/-- Zero-extend an unsigned MSB-first word by connecting existing pins. -/
def widthPins (h : w≤b) (zero : σ) (a : Fin w → σ) (j : Fin b) : σ :=
  extend zero a (b-w) (Fin.cast (by omega) j)

/-- The integer on the extended pins equals the original integer. -/
theorem widthPins_value (h : w≤b) (zero : σ) (a : Fin w → σ) (x : σ → Bool) (hz : x zero=false) :
    value (x ∘ widthPins h zero a) = value (x ∘ a) := by
  have atWidth (v : ℕ) (eq : b=w+v) :
      value (x ∘ fun j : Fin b => extend zero a v (Fin.cast eq j)) = value (x ∘ a) := by
    subst b
    change value (x ∘ extend zero a v) = _
    rw [extend_map,hz,extend_value]
  exact atWidth (b-w) (by omega)

/-- Width extension does not add gates to the public source. Site and cell
keys, pointers, and all attachment maps are forwarded directly. -/
def Fields.widenWidths (h : w≤b) (zero : σ) : Fields s m n C d k b σ :=
  { F with edgeWidth := fun e => widthPins h zero (F.edgeWidth e)
           auxWidth := fun v => widthPins h zero (F.auxWidth v)
           portWidth := fun p => widthPins h zero (F.portWidth p) }

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (aux : N.Site → ℕ) (site : N.Site ↪ Fin s) (edge : N.Edge ↪ Fin m) (port : P ↪ Fin n)
    [Fintype σ]

omit [Fintype σ] in
/-- The same true network, staging sizes and sparse holes are represented
at the chosen external geometry width, including every unused pointer row. -/
theorem widened_represents (h : w≤b) (zero : σ) (x : σ → Bool) (hz : x zero=false)
    (rep : Represents N cell aux site edge port F x) :
    Represents N cell aux site edge port (F.widenWidths h zero) x := by
  refine ⟨rep.owner,rep.src,rep.dst,rep.attach,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [Fields.widenWidths,widthPins_value h zero _ x hz]
  exacts [rep.edge,rep.stage,rep.port,rep.edgeHole,rep.stageHole,rep.portHole]

/-- The shared sewn source supplies the required false input automatically. -/
theorem sewn_widened_represents {γ : Type*} [Fintype γ] (B : Fields s m n C d k w (σ ⊕ Bool))
    (source : Frame γ σ) (y : γ → Bool) (h : w≤b)
    (rep : Represents N cell aux site edge port B ((withSewnFields source).eval y)) :
    Represents N cell aux site edge port (B.widenWidths h (.inr false)) ((withSewnFields source).eval y) := by
  apply widened_represents B N cell aux site edge port h (.inr false) _ _ rep
  simp only [withSewnFields,Frame.subst_eval,constants_eval,Sum.elim_inr,id_eq]

end Packing.CellAddressCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalGroupedHosts
section
/-! # Recovering a sewn block host from the actual grouped terminal port

In the flattened network the original bundle and tile still label a grouped
external port. Its attachment supplies the vertex for every real processor
lane in that block and for every exterior interval endpoint.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.GridHosts

open Crossing Packing TeamContraction FieldExport
open scoped Classical

variable {R r t pins link inner n D groups tiles copies : ℕ} {Edge : Type}
    (G : Wiring R r t pins link inner n Edge) (pos : 0<tiles) (count : groups*copies = R+1)
    (L : Network D (Fin groups × Fin tiles) (fun _ => copies*blockWidth (r*n) tiles))

/-- Use the actual grouped argument's attachment. An index outside the initial
rectangle reads the first tile, the same convention as the bottom deck grid. -/
def attachedHosts : BlockHosts (FineView.layout L (groupedLane G tiles pos groups copies count))
    (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) tiles) := by
  refine ⟨fun z => L.attach ((teamBlocks groups copies count z.1).1,if hi : z.2 < tiles then ⟨z.2,hi⟩ else ⟨0,pos⟩),?_⟩
  intro p
  let a := groupedLane G tiles pos groups copies count p
  let g := blockWidth (r*n) tiles
  have coords := groupedLane_coordinates G pos groups copies count p
  have index : (teamOrdinal p).val/g < tiles := coords.2.1 ▸ a.1.2.isLt
  change L.attach a.1 = _
  apply congrArg L.attach
  apply Prod.ext
  · rfl
  · apply Fin.ext
    have raw : (rawBlock g p).2 = (teamOrdinal p).val/g := by rw [teamOrdinal_val]; rfl
    rw [raw,dite_eq_left index]
    exact coords.2.1

/-- The static pointer name used for each original team and block. -/
def attachedName (offset : Fin groups → ℕ) (copies team block : ℕ) : ℕ :=
  if h : team/copies < groups then offset ⟨team/copies,h⟩+block else 0

/-- All exported block pointers name exactly the physical attachment, including
tiles with no live processor lane. -/
theorem attached_name {s : ℕ} (site : L.Site ↪ Fin s) (offset : Fin groups → ℕ)
    (origin : ∀ z : Fin groups × Fin tiles, (site (L.attach z)).val = offset z.1+z.2.val)
    (u : Fin (R+1)) (i : ℕ) (hi : i < tiles) :
    attachedName offset copies u.val i = (site ((attachedHosts G pos count L).host (u,i))).val := by
  let group := (teamBlocks groups copies count u).1
  have fit : u.val/copies < groups := group.isLt
  rw [attachedName,dite_eq_left fit]
  change _ = (site (L.attach (group,if h : i<tiles then ⟨i,h⟩ else ⟨0,pos⟩))).val
  rw [dite_eq_left hi]
  exact (origin (group,⟨i,hi⟩)).symm

/-- The attachment-defined table agrees with the physical grid constructor's
retained vertex map at each original block. -/
theorem attached_eq_retained {q d : ℕ}
    (order : Fin (tileCount q d) ≃ (Fin q → Cover.Deck (d+2)))
    (position : (Fin q → Cover.Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (N : Network D (Fin groups × Fin (tileCount q d)) (fun _ => copies*inputBlockWidth r n q d))
    (keep : Retains (groupedBottom G q d order position groups copies) N) (u : Fin (R+1)) (i : ℕ) :
    (attachedHosts G Fintype.card_pos count N).host (u,i) =
      (blockHosts G q d order position groups copies count N keep).host (u,i) := by
  let grp := (teamBlocks groups copies count u).1
  let v : Fin (tileCount q d) := if h : i < tileCount q d then ⟨i,h⟩ else ⟨0,Fintype.card_pos⟩
  have owner : order v = baseHost order i := by
    dsimp only [v,baseHost,tileCount]
    split <;> rfl
  exact (keep.attach (grp,v)).trans (congrArg (fun z => keep.site ⟨grp,z⟩) owner)

end Diagonal.ExternalSew.GridHosts

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankBoxPhysical
section
/-! # Actual cable bases of a sewn paid-term site

Each paid-site input row names either an original term edge or a feeder
from a physical terminal. Its public base is the shared internal or supplied
wire address of that cable in the owning cell. The resulting box reads the
same paid-table addresses as the actual sewn output factor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PaidPhysical

open Crossing Crossing.CellBox PaidBox CellSparse Shortening Shortening.CombiningStep Shortening.SeedIntervals

open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
  {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
  {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

noncomputable abbrev G := (output e p bin perm positive first q).layout

variable (s : A) (a : Fin e.count) (v : (e.net a).Site)

/-- The sewn site's name in the actual combining-step output. -/
def site : (G e p bin perm positive first q).Site := .inr ⟨s,.inr (.inr ⟨a,v⟩)⟩

/-- Incidence of a physical internal term cable or feeder at this bank site. -/
def cable (r : PaidBox.Bundle (e.net a) v) :
    {u : (G e p bin perm positive first q).Edge // (G e p bin perm positive first q).src u =
      site e p bin perm positive first q s a v ∨ (G e p bin perm positive first q).dst u =
        site e p bin perm positive first q s a v} := by
  rcases r with ⟨u,hu⟩ | ⟨u,hu⟩
  · refine ⟨.inr (.inr ⟨s,.inr (.inr ⟨a,u⟩)⟩), hu.imp ?_ ?_⟩ <;> exact congrArg (site e p bin perm positive first q s a)
  · exact ⟨.inr (.inr ⟨s,.inr (.inl (a,u))⟩),Or.inr (congrArg (site e p bin perm positive first q s a) hu)⟩

omit [Fintype P] in
theorem cable_width (r : PaidBox.Bundle (e.net a) v) :
    (G e p bin perm positive first q).width (cable e p bin perm positive first q s a v r).val =
      (q s).val a * bundleWidth (e.net a) v r := by cases r <;> rfl

/-- The actual profile-internal cable words as a restriction of the complete sewn assignment. -/
def profileWires (y : (G e p bin perm positive first q).Assignment) :
    (e.profile (blocks p.layout bin perm m s) (q s).val).Assignment :=
  fun u => y (.inr (.inr ⟨s,u⟩))

omit [Fintype P] in
/-- Exact local factor of the sewn pack, read directly at the old one-copy table addresses. -/
theorem site_read (y : (G e p bin perm positive first q).Assignment) (x : Ports bits) :
    (G e p bin perm positive first q).read (output e p bin perm positive first q).table y x
      (site e p bin perm positive first q s a v) =
    ∏ i : Fin ((q s).val a), e.entry (selectedEntry e a v (q s).val (profileWires e p bin perm positive first q s y) i) :=
  rfl

def oneLane (r : PaidBox.Bundle (e.net a) v) (k : Fin (bundleWidth (e.net a) v r)) :
    Lane (e.net a) v := Equiv.sumSigmaDistrib (fun r => Fin (bundleWidth (e.net a) v r)) ⟨r,k⟩

omit [NeZero D] in
theorem orderedLane (r : Fin (Fintype.card (PaidBox.Bundle (e.net a) v)))
    (k : Fin (widths (e.net a) v r)) :
    (laneOrder (e.net a) v).symm (finSigmaFinEquiv ⟨r,k⟩) =
      oneLane e a v ((Fintype.equivFin _).symm r) k := by
  let read (z : Σ t, Fin (widths (e.net a) v t)) := oneLane e a v ((Fintype.equivFin _).symm z.1) z.2
  exact congrArg read ((finSigmaFinEquiv (n := widths (e.net a) v)).symm_apply_apply ⟨r,k⟩)

omit [Fintype P] in
theorem readLane (y : (G e p bin perm positive first q).Assignment) (i : Fin ((q s).val a))
    (r : PaidBox.Bundle (e.net a) v) (k : Fin (bundleWidth (e.net a) v r)) :
    y (cable e p bin perm positive first q s a v r).val
      (Fin.cast (cable_width e p bin perm positive first q s a v r).symm (finProdFinEquiv (i,k))) =
    bankLanes e.net antipodalPosition (fun u => by obtain ⟨i,b⟩ := u; cases b <;> simp [antipodalPosition])
      (q s).val (profileWires e p bin perm positive first q s y) a v i (oneLane e a v r k) := by
  cases r <;> rfl

variable {C : Type} (cell : (G e p bin perm positive first q).Site → C)
  {edges ports sites : ℕ} (edgeID : (G e p bin perm positive first q).Edge ↪ Fin edges)
  (portID : P ↪ Fin ports) (aux : (G e p bin perm positive first q).Site → ℕ)

abbrev V := site e p bin perm positive first q s a v
abbrev c := cell (V e p bin perm positive first q s a v)

/-- Canonical cable-base column for the site's frozen public packet. -/
noncomputable def bases (r : Fin (Fintype.card (PaidBox.Bundle (e.net a) v))) : ℕ :=
  CellAddresses.wireBase (G e p bin perm positive first q) cell (c e p bin perm positive first q s a v cell)
    edgeID portID aux ⟨V e p bin perm positive first q s a v,rfl⟩
      (cable e p bin perm positive first q s a v ((Fintype.equivFin _).symm r))

/-- With the actual shared cable bases installed, every copied lane is the
one selected by the paid profile network on the cell's physical wire assignment. -/
theorem physical_data
    (g : Fin (CellAddresses.guessedSize (G e p bin perm positive first q) cell (c e p bin perm positive first q s a v cell)) → Bool)
    (z : Fin (CellAddresses.siteSize (G e p bin perm positive first q) cell (c e p bin perm positive first q s a v cell) aux) → Bool)
    (x : Fin (CellAddresses.suppliedSize (G e p bin perm positive first q) cell (c e p bin perm positive first q s a v cell)) → Bool)
    (i : Fin ((q s).val a)) (k : Fin (arity e a v)) :
    let G := G e p bin perm positive first q
    let c := cell (V e p bin perm positive first q s a v)
    let b := bases e p bin perm positive first q s a v cell edgeID portID aux
    let bank := lookup (CellAddresses.bank G cell c aux g z x)
    let y := CellAddresses.assignment G cell c edgeID portID g x
    PaidBinding.data (widths (e.net a) v) ((q s).val a) b bank i k =
      PaidBox.data e a v (q s).val (profileWires e p bin perm positive first q s y) i k := by
  dsimp only
  let G := G e p bin perm positive first q
  let u := V e p bin perm positive first q s a v
  let c := cell u
  let w := widths (e.net a) v
  let b := bases e p bin perm positive first q s a v cell edgeID portID aux
  let bank := lookup (CellAddresses.bank G cell c aux g z x)
  let y := CellAddresses.assignment G cell c edgeID portID g x
  obtain ⟨⟨r,k⟩,rfl⟩ := (finSigmaFinEquiv (n := w)).surjective k
  let u' := (Fintype.equivFin (PaidBox.Bundle (e.net a) v)).symm r
  let edge := cable e p bin perm positive first q s a v u'
  let lane := Fin.cast (cable_width e p bin perm positive first q s a v u').symm (finProdFinEquiv (i,k))
  have hv := CellAddresses.assignment_at G cell c edgeID portID aux g z x ⟨u,rfl⟩ edge lane
  have hpos : lane.val = i.val*w r+k.val := by simp [lane,u',w,widths,Nat.mul_comm,Nat.add_comm]
  change PaidBinding.data w ((q s).val a) b bank i (finSigmaFinEquiv ⟨r,k⟩) = _
  rw [PaidBinding.data,(finSigmaFinEquiv (n := w)).symm_apply_apply ⟨r,k⟩, PaidBox.data,orderedLane]
  exact (by simpa only [hpos,Nat.add_assoc,b,bases,bank,u',edge] using hv :
    bank (b r + i.val*w r+k.val) = y edge.val lane).trans
    (readLane e p bin perm positive first q s a v y i u' k)

local notation3 "G₀" => G e p bin perm positive first q
local notation3 "v₀" => V e p bin perm positive first q s a v
local notation3 "c₀" => cell v₀
local notation3 "copies₀" => Subtype.val (q s) a
local notation3 "bases₀" => bases e p bin perm positive first q s a v cell edgeID portID aux
local notation3 "widths₀" => widths (e.net a) v

variable (g : Fin (CellAddresses.guessedSize (G e p bin perm positive first q) cell (c e p bin perm positive first q s a v cell)) → Bool)
  (z : Fin (CellAddresses.siteSize (G e p bin perm positive first q) cell (c e p bin perm positive first q s a v cell) aux) → Bool)
  (x : Fin (CellAddresses.suppliedSize (G e p bin perm positive first q) cell (c e p bin perm positive first q s a v cell)) → Bool)

local notation3 "bank₀" => lookup (CellAddresses.bank G₀ cell c₀ aux g z x)
local notation3 "y₀" => CellAddresses.assignment G₀ cell c₀ edgeID portID g x
local notation3 "profile₀" => profileWires e p bin perm positive first q s y₀

private theorem entry_eq (i : Fin copies₀) :
    PaidBinding.entryAt copies₀ e a v bases₀ bank₀ i = selectedEntry e a v (q s).val profile₀ i := by
  let encode (b : Lane (e.net a) v → Bool) : e.Entry :=
    ⟨a,v,(fun u k => b (.inl ⟨u,k⟩)),(fun u k => b (.inr ⟨u,k⟩))⟩
  let incoming := fun l => PaidBinding.data widths₀ copies₀ bases₀ bank₀ i (laneOrder (e.net a) v l)
  let exactBits := bankLanes e.net antipodalPosition (fun u => by obtain ⟨j,b⟩ := u; cases b <;> simp [antipodalPosition])
    (q s).val profile₀ a v i
  change encode incoming = encode exactBits
  apply congrArg encode
  funext l
  have h := physical_data e p bin perm positive first q s a v cell edgeID portID aux g z x i
    (laneOrder (e.net a) v l)
  exact h.trans (congrArg exactBits ((laneOrder (e.net a) v).symm_apply_apply l))

private theorem canonical_eq :
    PaidBinding.canonical widths₀ copies₀ bases₀ bank₀ = siteBank e a v (q s).val profile₀ := by
  have hd := funext fun i => funext fun k =>
    physical_data e p bin perm positive first q s a v cell edgeID portID aux g z x i k
  unfold PaidBinding.canonical siteBank
  rw [hd]

variable (siteID : (G e p bin perm positive first q).Site ↪ Fin sites) (id : ℕ) (boxes : List (List Factor))
local notation3 "off₀" => CellAddresses.siteBase G₀ cell c₀ siteID aux ⟨v₀,rfl⟩
local notation3 "dir₀" => PaidBinding.fragment widths₀ copies₀ off₀ id bases₀ boxes

/-- The emitted merged segment accepts exactly the intended private site word. Its
canonical value depends solely on the shared guessed and supplied cables, so it
can be used directly in the unique-staging sum for the entire cell. -/
theorem staging_iff (hsize : aux v₀ = copies₀*arity e a v + copies₀*arity e a v) :
    (∀ r ∈ (dir₀).records, r.Valid boxes bank₀) ↔ id < boxes.length ∧
      ∀ k : Fin (aux v₀), CellAddresses.siteWords G₀ cell c₀ siteID aux z ⟨v₀,rfl⟩ k =
        siteBank e a v (q s).val profile₀ k.val := by
  change (∀ r ∈ (BankPacket.Paid.rows widths₀).map
    (BankPacket.RecordCode.read (PaidBinding.fields widths₀ copies₀ off₀ id bases₀)), r.Valid boxes bank₀) ↔ _
  rw [PaidBinding.valid_iff, canonical_eq e p bin perm positive first q s a v cell edgeID portID aux g z x]
  constructor
  · rintro ⟨hi,h⟩
    refine ⟨hi,fun k => ?_⟩
    exact (CellAddresses.site_at G₀ cell c₀ aux siteID g z x ⟨v₀,rfl⟩ k).symm.trans
      (h k.val (k.isLt.trans_le hsize.le))
  · rintro ⟨hi,h⟩
    refine ⟨hi,fun t ht => ?_⟩
    let k : Fin (aux v₀) := ⟨t,ht.trans_le hsize.symm.le⟩
    exact (CellAddresses.site_at G₀ cell c₀ aux siteID g z x ⟨v₀,rfl⟩ k).trans (h k)

/-- The actual merged-ID packet reads precisely the entries whose product is the
physical paid-term table of the sewn pack on this cell's wire assignment. -/
theorem observations_and_read (position : e.Entry → ℕ)
    (hbox : boxes.getD id [] = [tableFactor e position a v])
    (hvalid : ∀ r ∈ (dir₀).records, r.Valid boxes bank₀) (ports : Ports bits) :
    let entries := fun i => selectedEntry e a v (q s).val profile₀ i
    (dir₀).observations bank₀ = some (List.ofFn fun i => (false,some (position (entries i)))) ∧
    (G₀).read (output e p bin perm positive first q).table y₀ ports v₀ = ∏ i, e.entry (entries i) := by
  refine ⟨?_,site_read e p bin perm positive first q s a v y₀ ports⟩
  rw [PaidBinding.observations _ _ _ _ _ _ _ _ _ _ hbox hvalid]
  congr 2
  funext i
  rw [entry_eq e p bin perm positive first q s a v cell edgeID portID aux g z x i]

omit [NeZero D] in
/-- The slot supplied by the stable merged-ordinal frame resolves to the paid
factor when the fixed one-copy site directory is installed at that public row. -/
theorem box_lookup {S k w : ℕ} (position : e.Entry → ℕ) (input : BankBoxOrdinal.Input S k w → Bool)
    (owner : Fin S → ℕ) (table : Fin S → List (List Factor)) (site : Fin S)
    (ho : ∀ i, BankBoxOrdinal.ownerWord input i = owner i)
    (hc : ∀ i, BankBoxOrdinal.countWord input i = (table i).length)
    (room : ∀ c, (BankBoxOrdinal.table owner table c).length < 2^w)
    (paid : table site = [[tableFactor e position a v]]) :
    (BankBoxOrdinal.table owner table (owner site)).getD
      (ParseBatchSort.value (fun b => (BankBoxOrdinal.frame S k w).eval input (site,b))) [] =
        [tableFactor e position a v] := by
  let j : Fin (table site).length := ⟨0,by simp [paid]⟩
  have h := BankBoxOrdinal.frame_getD input owner table ho hc room site j []
  have hj : (table site).get j = [tableFactor e position a v] := by
    change (table site)[0]'j.isLt = _
    simp [paid]
  change (BankBoxOrdinal.table owner table (owner site)).getD
    (ParseBatchSort.value (fun b => (BankBoxOrdinal.frame S k w).eval input (site,b)) + 0) [] = _ at h
  rw [Nat.add_zero] at h
  exact h.trans hj

end Packing.PaidPhysical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankBoxTags
section
/-! # Exact paid-entry tags at a physical sewn site

The tagged polynomial-ring round carries an occurrence of the gadget label
of each selected one-copy matrix address. This is the same address that the
merged sparse box reports, irrespective of the value after specialization.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PaidPhysical

open Crossing Shortening Shortening.CombiningStep Shortening.SeedIntervals
open Diagonal.CellEntries
open scoped Classical

variable {D m : ℕ} [NeZero D] {E : Type*} [Field E] (e : PaidIdentity E D m)
    {P : Type*} {bits : P → ℕ} {Param Gadget : Type*} (src : Pack D P bits (Entry Param Gadget))
    (field : src.layout.Tables E) {A : Type} [Fintype A] (bin : src.layout.Edge → Option A)
    (perm : Fin D → Equiv.Perm A) (positive : src.layout.Edge → Bool) (first : Fin D × Bool)
    (q : ProfileCounts e (blocks src.layout bin perm m))

/-- The true factor in the tagged combining step at this paid site is the product of
the gadget events at the actual addresses reported by the sparse-box directory. -/
theorem tagged_read (position : e.Entry → Gadget) (s : A) (a : Fin e.count) (v : (e.net a).Site)
    (y : (roundTags src bin perm e position positive first q).layout.Assignment) (ports : Ports bits) :
    let p : Pack D P bits E := ⟨src.layout,field⟩
    let out := roundTags src bin perm e position positive first q
    out.layout.read out.table y ports (site e p bin perm positive first q s a v) =
      ∏ i : Fin ((q s).val a), gadget (Param := Param) (position (PaidBox.selectedEntry e a v (q s).val
        (profileWires e p bin perm positive first q s y) i)) := rfl

/-- Expanding the paid-site observation list never toggles the assignment sign. -/
theorem observed_sign {n : ℕ} (ids : Fin n → ℕ) :
    ((List.ofFn fun i => (false,some (ids i))).map Prod.fst).foldl Bool.xor false = false := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [List.ofFn_succ,List.map_cons,List.foldl_cons,Bool.xor_self] using ih (fun i => ids i.succ)

theorem observed_ids {n : ℕ} (ids : Fin n → ℕ) :
    (List.ofFn fun i => (false,some (ids i))).filterMap Prod.snd = List.ofFn ids := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.ofFn_succ,ih]

 in
/-- The natural-ID tally of the actual sparse gadget events is the gadget component
of the tagged product at each original position. An injective numbering permits the
paid entries to be merged with other kinds of gadgets in the shared count namespace. -/
theorem observed_count {Param Gadget : Type*} {n : ℕ} (pos : Fin n → Gadget) (number : Gadget ↪ ℕ)
    (g : Gadget) :
    ((List.ofFn fun i => (false,some (number (pos i)))).filterMap Prod.snd).count (number g) =
      (counters (∏ i, gadget (Param := Param) (pos i))).2 g := by
  classical
  rw [observed_ids, OAI.Computability.BorderVNP.ParseBatch.count_ofFn_sum, counters_prod (fun i => gadget (Param := Param) (pos i))
    (fun _ => WithZero.coe_ne_zero), counters_passed, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [gadget,counters_passed,Finsupp.single_apply,number.injective.eq_iff]

end Packing.PaidPhysical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankPaidInstall
section
/-! # The installed public directory supplies the actual paid-site fragment

The stable site row supplies the staging offset and merged box ID. For each
incident bundle the endpoint pass chooses an end belonging to the site,
including at a loop. Therefore the full serialized record list generated
by the public stage is the list verified by the private physical-site proof.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PaidPhysical

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep
open BankJoint CellAddressPhysical CellAddressCircuit CellAddresses ParseBatchSort VPVNP.VerifierNetwork

open scoped Classical

private theorem ownerBase {D edges ports : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {C : Type} (cell : N.Site → C) (edgeID : N.Edge ↪ Fin edges) (portID : P ↪ Fin ports)
    (aux : N.Site → ℕ) (v : N.Site) (z : {z : N.Edge // N.src z = v ∨ N.dst z = v})
    (name : N.Edge) (hn : z.val = name) (side : Bool) (h : (if side then N.src name else N.dst name) = v) :
    (if side then wireBase N cell (cell (N.src name)) edgeID portID aux ⟨N.src name,rfl⟩ ⟨name,.inl rfl⟩
      else wireBase N cell (cell (N.dst name)) edgeID portID aux ⟨N.dst name,rfl⟩ ⟨name,.inr rfl⟩) =
        wireBase N cell (cell v) edgeID portID aux ⟨v,rfl⟩ z := by
  subst name
  rcases z with ⟨z,hz⟩
  cases side <;> dsimp only [Bool.false_eq_true,ite_false,ite_true] at h ⊢ <;> subst v <;> rfl

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {S : Type} [Fintype S] (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

noncomputable abbrev N := (output e p bin perm positive first q).layout

variable {n s k u C d h w : ℕ} (oldSite : p.layout.Site ↪ Fin s) (oldEdge : p.layout.Edge ↪ Fin k)
    (seed : S ↪ Fin n) (portID : P ↪ Fin u) (cell : (N e p bin perm positive first q).Site → Fin C)
    (aux : (N e p bin perm positive first q).Site → ℕ)
    {σ : Type*} [Fintype σ] (F : Fields (siteCapacity e s n) (edgeCapacity e k n) u C d h w σ)
    (counts : Frame σ (S × Option (Fin e.count) × Fin w))
    (ids : Frame σ (Fin (siteCapacity e s n) × Fin w)) {x : σ → Bool}
    (rep : Represents (N e p bin perm positive first q) cell aux (siteRows e p oldSite seed)
      (outputRows e p bin perm positive first q oldEdge seed) portID F x)
    (fit : ∀ c, let G := N e p bin perm positive first q
      guessedSize G cell c + siteSize G cell c aux + suppliedSize G cell c < 2^w)

include rep fit in
/-- Each actual operand of the canonical paid-site cable-base array is the
corresponding output of the installed geometry/address frame. -/
theorem installed_paidBase (t : S) (a : Fin e.count) (v : (e.net a).Site)
    (r : Fin (Fintype.card (PaidBox.Bundle (e.net a) v))) :
    rawWord e seed s k counts (CellAddressViews.frame F) ids x t
      (.inr ⟨.inr (.inr ⟨a,v⟩),some (some r)⟩) =
      bases e p bin perm positive first q t a v cell (outputRows e p bin perm positive first q oldEdge seed) portID aux r := by
  let V : TemplateSite e := .inr (.inr ⟨a,v⟩)
  let G := N e p bin perm positive first q
  let here : G.Site := .inr ⟨t,V⟩
  let B := PaidBox.Bundle (e.net a) v
  let code (z : B) : TemplateEdge e × Bool := match z with
    | .inl z => (.inr (.inr ⟨a,z.val⟩),decide ((e.net a).src z.val = v))
    | .inr u => (.inr (.inl (a,u.val)),false)
  let z := (Fintype.equivFin B).symm r
  let E := cable e p bin perm positive first q t a v z
  have href : reference e V r = some (code z) := by
    change paidReference e a v z = some (code z)
    cases z <;> rfl
  have hz : E.val = .inr (.inr ⟨t,(code z).1⟩) := by change (cable _ _ _ _ _ _ _ _ _ _ z).val = _; cases z <;> rfl
  have hs := reference_site e p bin perm positive first q t V r (code z).1 (code z).2 href
  have he := installed_endpoint_value e p bin perm positive first q oldSite oldEdge seed portID cell aux F counts ids rep fit t V r
    (code z).1 (code z).2 href
  rw [install_value] at he
  rw [he]
  change (if (code z).2 then wireBase G cell _ _ portID aux _ _ else wireBase G cell _ _ portID aux _ _) = _
  exact ownerBase G cell (outputRows e p bin perm positive first q oldEdge seed) portID aux here E
    (.inr (.inr ⟨t,(code z).1⟩)) hz (code z).2 hs

include rep fit in
/-- The frozen public packet generator produces exactly the private paid fragment at
the site offset, box-ID frame output, public count word, and shared cable bases. -/
theorem emitted_fragment (t : S) (a : Fin e.count) (v : (e.net a).Site)
    (hc : value (fun b => counts.eval x (t,some a,b)) = (q t).val a)
    (boxes : List (List CellSparse.Factor)) :
    let G := N e p bin perm positive first q
    let V : TemplateSite e := .inr (.inr ⟨a,v⟩)
    let here : G.Site := .inr ⟨t,V⟩
    let raw := rawWord e seed s k counts (CellAddressViews.frame F) ids x t
    let off := siteBase G cell (cell here) (siteRows e p oldSite seed) aux ⟨here,rfl⟩
    let id := value (fun b => ids.eval x (siteSlot e s (seed t) V,b))
    let physical := bases e p bin perm positive first q t a v cell (outputRows e p bin perm positive first q oldEdge seed) portID aux
    emitted e first raw V = (PaidBinding.fragment (PaidBox.widths (e.net a) v) ((q t).val a) off id physical boxes).records := by
  intro G V here raw off id physical
  have hs := installed_site_value e p bin perm positive first q oldSite oldEdge seed portID cell aux F counts ids rep fit t V
  rw [install_value] at hs
  have fields : (fun i : Operands e V => word e raw (pin e V i)) =
      PaidBinding.fields (PaidBox.widths (e.net a) v) ((q t).val a) off id physical := by
    funext i
    rcases i with _ | _ | h | r
    · exact hs
    · rfl
    · exact congrArg (fun c => PaidBox.header (PaidBox.widths (e.net a) v) c h) hc
    · exact installed_paidBase e p bin perm positive first q oldSite oldEdge seed portID cell aux F counts ids rep fit t a v r
  change (BankPacket.Paid.rows _).map (BankPacket.RecordCode.read (fun i : Operands e V => word e raw (pin e V i))) = _
  rw [fields]
  rfl

end Packing.PaidPhysical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalMergedCellRead
section
/-! # Constructing a routed cell readout from its actual original site directories

A stable physical site order fixes the prefix used to relocate each local box ordinal.
The selected merged box is the same original table and therefore the same observation
at every copy. The resulting CellRead supplies the exact reported count operand used
by the native tally program.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open CellSparse
variable {Site : Type*} {count U : ℕ}

/-- Offset of a site's first box in the stable merged list of all original tables. -/
def boxOffset (order : Fin count ≃ Site) (source : Site → Directory) (v : Site) : ℕ :=
  (((List.ofFn order).take (order.symm v).val).flatMap fun j => (source j).boxes).length

private theorem split_site (order : Fin count ≃ Site) (v : Site) :
    List.ofFn order = (List.ofFn order).take (order.symm v).val ++ v ::
      (List.ofFn order).drop ((order.symm v).val+1) := by
  let i := order.symm v
  have hi : i.val < (List.ofFn order).length := by rw [List.length_ofFn]; exact i.isLt
  calc
    _ = (List.ofFn order).take i.val ++ (List.ofFn order).drop i.val := (List.take_append_drop ..).symm
    _ = _ := by rw [List.drop_eq_getElem_cons hi,List.getElem_ofFn]; simp [i]

/-- Reading a relocated local box ordinal in the physical merged table gives the
source site's original factors, at their original address within the site's box list. -/
theorem boxOffset_lookup (order : Fin count ≃ Site) (source : Site → Directory) (v : Site)
    (k : ℕ) (hk : k < (source v).boxes.length) :
    ((List.ofFn order).flatMap fun j => (source j).boxes).getD (boxOffset order source v+k) [] =
      (source v).boxes.getD k [] := by
  let before := ((List.ofFn order).take (order.symm v).val).flatMap fun j => (source j).boxes
  let after := ((List.ofFn order).drop ((order.symm v).val+1)).flatMap fun j => (source j).boxes
  have eq : (List.ofFn order).flatMap (fun j => (source j).boxes) = before ++ (source v).boxes ++ after := by
    conv_lhs => rw [split_site order v,List.flatMap_append,List.flatMap_cons]
    exact List.append_assoc .. |>.symm
  change ((List.ofFn order).flatMap fun j => (source j).boxes).getD (before.length+k) [] = _
  rw [eq,List.append_assoc,List.getD_append_right _ _ _ _ (Nat.le_add_right ..),
    Nat.add_sub_cancel_left,List.getD_append _ _ _ _ hk]

/-- Merge the per-site source tables and rows with all ordinal relocations calculated
from their actual order. The reported count words occur only once per whole cell. -/
def mergedReadDirectory (order : Fin count ≃ Site) (source : Site → Directory)
    (reports : Fin U → List ℕ) : Directory :=
  Directory.mergeSites (List.ofFn order) (fun j => (source j).boxes)
    (fun j => (source j).records.map (Record.rebaseBox (boxOffset order source j))) (List.ofFn reports)

/-- Original site readbacks construct the complete physical cell readout directly.
There is no assumed merged count or assumed equality of local versus merged box IDs. -/
def CellRead.ofMerged (order : Fin count ≃ Site) (source : Site → Directory)
    (reports : Fin U → List ℕ) (bank : ℕ → Bool) (observed : Site → List (Bool × Option ℕ))
    (localFit : ∀ v, ∀ r ∈ (source v).records, r.BoxRefFits (source v).boxes.length)
    (reads : ∀ v, (source v).observations bank = some (observed v))
    (passing : (mergedReadDirectory order source reports).weight bank ≠ 0)
    (zeroAddr : ℕ) (references : Fin U → ℕ) : CellRead Site U where
  count := count
  order := order
  directory := mergedReadDirectory order source reports
  bank := bank
  reportLength := List.length_ofFn
  observed := observed
  reads := Directory.mergeSites_observations (List.ofFn order) source (boxOffset order source)
    (List.ofFn reports) bank observed (fun v _ => localFit v)
    (fun v _ => boxOffset_lookup order source v) (fun v _ => reads v)
  pass := passing
  zeroAddr := zeroAddr
  references := references

/-- If the original site's factor consists of the paid-site reads, their physical
gadget frequencies coincide with its complete tagged product for every numbered ID. -/
theorem paid_readback {Param : Type*} {m : ℕ} (selected : Fin m → Fin U) (g : Fin U) :
    ((List.ofFn fun i => (false,some (selected i).val)).filterMap Prod.snd).count g.val =
      (Diagonal.CellEntries.counters (∏ i, Diagonal.CellEntries.gadget (Param := Param) (selected i))).2 g :=
  Packing.PaidPhysical.observed_count selected ⟨Fin.val,Fin.val_injective⟩ g

/-- For a successful merged call, the integer sign is the product of the physical
site signs. In particular the positive checks and scalar-position reads of the tagged
grid and paid sites leave the passing assignment weight equal to one. -/
theorem CellRead.weight_one {Site : Type*} {U : ℕ} (c : CellRead Site U)
    (positive : ∀ v, ((c.observed v).map Prod.fst).foldl Bool.xor false = false) :
    c.directory.weight c.bank = 1 := by
  have merged (sites : List Site) : ((sites.flatMap c.observed).map Prod.fst).foldl Bool.xor false = false := by
    induction sites with
    | nil => rfl
    | cons v vs ih => simp [List.flatMap_cons,positive,ih]
  have nonzero := c.pass
  unfold Directory.weight at nonzero ⊢
  rw [c.reads] at nonzero ⊢
  simp only [merged, Bool.false_eq_true, ite_false] at nonzero ⊢
  split <;> simp_all

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeCellProduct
section
/-! # Reindexing the native owned-cell products over all private assignments

On each team the actual address test decides which directory rows are called.
With a faithful ordinal for the cells and the common ownership data, multiplying
these row products visits each cell once. Expanding its checked signed private
sum then enumerates one complete assignment of all the cell-local wires.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM CompactMachine CellMacro CellSparse
open scoped BigOperators Classical

variable {w : ℕ} {Cell : Type*} [Fintype Cell]

private theorem prod_filter {A R : Type*} [CommMonoid R] (p : A → Bool) (f : A → R) (xs : List A) :
    ((xs.filter p).map f).prod = (xs.map fun i => if p i then f i else 1).prod := by
  induction xs with
  | nil => rfl
  | cons i xs ih => cases h : p i <;> simp [h,ih]

/-- The true native owned-row product can be read in any finite naming of the same cells.
The unowned rows are inspected but contribute the multiplicative unit. -/
theorem Frame.ownedRows_product (f : Frame) (m : Memory w) (order : Fin f.count ≃ Cell)
    (value : ℕ → ℤ) (owner : Cell → ℕ) (amount : Cell → ℤ)
    (ownerAt : ∀ i : Fin f.count, (m (f.address i.val)).val = owner (order i))
    (valueAt : ∀ i : Fin f.count, owner (order i) = f.team → value i.val = amount (order i)) :
    ((f.ownedRows m 0 f.count).map value).prod = ∏ c, if owner c = f.team then amount c else 1 := by
  rw [ownedRows,prod_filter]
  have rangeEq : List.range' 0 f.count = List.ofFn (fun i : Fin f.count => i.val) := by
    apply List.ext_getElem <;> simp
  rw [rangeEq,List.map_ofFn,List.prod_ofFn,←order.prod_comp (fun c => if owner c = f.team then amount c else 1)]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Function.comp_def,decide_eq_true_eq,ownerAt]
  split <;> first | rfl | exact valueAt _ ‹_›

/-- Multiplying the true row products on all teams gives precisely one factor for
each global cell. An unowned row can have arbitrary contents on that team. -/
theorem all_ownedRows_product {T : ℕ} (frames : Fin T → Frame) (mem : Fin T → Memory w)
    (order : ∀ t, Fin (frames t).count ≃ Cell) (owner : Cell → Fin T)
    (rows : Fin T → ℕ → CellInput) (cells : Cell → CellInput)
    (teamAt : ∀ t, (frames t).team = t.val)
    (ownerAt : ∀ t (i : Fin (frames t).count), ((mem t) ((frames t).address i.val)).val = (owner (order t i)).val)
    (cellAt : ∀ t (i : Fin (frames t).count), owner (order t i) = t → rows t i.val = cells (order t i)) :
    (∏ t : Fin T, (((frames t).ownedRows (mem t) 0 (frames t).count).map fun i => (rows t i).weight).prod) =
      ∏ c, (cells c).weight := by
  have row (t : Fin T) := (frames t).ownedRows_product (mem t) (order t) (fun i => (rows t i).weight)
    (fun c => (owner c).val) (fun c => (cells c).weight) (ownerAt t)
    (fun i eq => congrArg CellInput.weight (cellAt t i (Fin.ext (eq.trans (teamAt t)))))
  simp_rw [row,teamAt,←Fin.ext_iff]
  rw [Finset.prod_comm]
  simp

/-- The product of native cell call weights expands into one sum over all independent
private bit assignments. Each directory reads exactly those bits followed by its fixed
external data. -/
theorem all_ownedRows_private_sum {T : ℕ} (frames : Fin T → Frame) (mem : Fin T → Memory w)
    (order : ∀ t, Fin (frames t).count ≃ Cell) (owner : Cell → Fin T)
    (rows : Fin T → ℕ → CellInput) (cells : Cell → CellInput)
    (teamAt : ∀ t, (frames t).team = t.val)
    (ownerAt : ∀ t (i : Fin (frames t).count), ((mem t) ((frames t).address i.val)).val = (owner (order t i)).val)
    (cellAt : ∀ t (i : Fin (frames t).count), owner (order t i) = t → rows t i.val = cells (order t i)) :
    (∏ t : Fin T, (((frames t).ownedRows (mem t) 0 (frames t).count).map fun i => (rows t i).weight).prod) =
      ∑ z : (c : Cell) → Fin (cells c).privateWires → Bool,
        ∏ c, (cells c).directory.weight (lookup (List.ofFn (z c) ++ (cells c).external)) := by
  rw [all_ownedRows_product frames mem order owner rows cells teamAt ownerAt cellAt]
  simp only [CellInput.weight,Finset.prod_univ_sum,Fintype.piFinset_univ]

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalJointCellProducts
section
/-! # Expansion of the actual per-team preparations and owned sparse cell sums -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CellDispatch CompactMachine CellMacro.Generator
open scoped BigOperators Classical

variable {teams w n : ℕ} {gen : Fragment IO}
    {Prefix : Fin teams → Type} [∀ u, Fintype (Prefix u)]
    (pub : Fin teams → Arg → Word w) (mem : ∀ u, Prefix u → Memory w)
    (rows : ∀ u a, GeneratedCells gen n (pub u) (mem u a))

/-- Physical cell IDs for one tuple of completed preparations. Each team
sees its actual directory and executes exactly the rows of its own group. -/
structure JoinedCells (a : ∀ u, Prefix u) where
  /-- The cell names of this profile's attained network. -/
  Cell : Type
  [finite : Fintype Cell]
  /-- Native row enumeration at each team. -/
  order : ∀ u, Fin (Frame.ofMemory (pub u) (mem u (a u))).count ≃ Cell
  /-- Chosen owner of each cell, after the true selector-length declaration. -/
  owner : Cell → Fin teams
  /-- Exact sparse private cell input at its owning team. -/
  cells : Cell → CellInput
  /-- The stored team number equals the running team. -/
  teamAt : ∀ u, (Frame.ofMemory (pub u) (mem u (a u))).team = u.val
  /-- The native ownership test sees the actual group owner's number. -/
  ownerAt : ∀ u (i : Fin (Frame.ofMemory (pub u) (mem u (a u))).count),
    (mem u (a u) ((Frame.ofMemory (pub u) (mem u (a u))).address i.val)).val = (owner (order u i)).val
  /-- The physically supplied generated input on each owned row is this cell's input. -/
  cellAt : ∀ u (i : Fin (Frame.ofMemory (pub u) (mem u (a u))).count),
    owner (order u i) = u → (rows u (a u)).cell i.val = cells (order u i)

attribute [instance] JoinedCells.finite

section

variable {pub mem rows}

/-- The actual guessed interior bit vectors in every cell of this prepared
profile, in the order consumed by its generated sparse statement. -/
abbrev JoinedCells.Private {a : ∀ u, Prefix u} (J : JoinedCells pub mem rows a) :=
  (c : J.Cell) → Fin (J.cells c).privateWires → Bool

/-- Signed output of the private cell programs on those precise guessed
bits followed by the true external argument wires. -/
noncomputable def JoinedCells.privateWeight {a : ∀ u, Prefix u} (J : JoinedCells pub mem rows a)
    (z : J.Private) : ℤ :=
  ∏ c, (J.cells c).directory.weight (CellSparse.lookup (List.ofFn (z c) ++ (J.cells c).external))

end

/-- All true preparation rows and their private cell inputs can be summed
globally before evaluating the tally continuation. Each cell contributes
once regardless of the number of teams and of its current public owner. -/
theorem joint_private_sum (state : ∀ u, Prefix u → ℤ) (reader : ∀ u, Prefix u → ℤ)
    (joint : ∀ a : ∀ u, Prefix u, JoinedCells pub mem rows a) :
    (∏ u : Fin teams, ∑ a : Prefix u, state u a * ((rows u a).product * reader u a)) =
    ∑ a : ∀ u, Prefix u, ∑ z : (joint a).Private,
      (∏ u, state u (a u)) * (joint a).privateWeight z * (∏ u, reader u (a u)) := by
  rw [Fintype.prod_sum]
  apply Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _))
  intro a _
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib]
  let J := joint a
  have cell := all_ownedRows_private_sum (fun u => Frame.ofMemory (pub u) (mem u (a u)))
    (fun u => mem u (a u)) J.order J.owner (fun u => (rows u (a u)).cell) J.cells J.teamAt J.ownerAt J.cellAt
  change _ * ((∏ u, (rows u (a u)).product) * _) = _
  change (∏ u, (rows u (a u)).product) = ∑ z : J.Private, J.privateWeight z at cell
  rw [cell,← mul_assoc,Finset.mul_sum,Finset.sum_mul]

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalNativeAssignments
section
/-! # Reconstructing one physical cube path from routed payloads and staged private cell bits

A cell's flat private vector consists of internal cable lanes followed by the site's
staging slabs. Once the delivered exterior data and internal cables are known, the
passing staging checks fix each of the latter words. Combining this bijection with the
selector-dependent division of cube payloads leaves exactly one full assignment per path.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Cube.Scatter.Assignment
open scoped BigOperators Classical

variable {D m vMax : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type} (N : Network D P bits)
    (cell : N.Site → Cell) (edgeID : N.Edge ↪ Fin m) (siteID : N.Site ↪ Fin vMax) (aux : N.Site → ℕ)

/-- The internal-wire part of the actual flat choice vector of a cell. -/
noncomputable def privateWires (c : Cell) (raw : Fin (externalBase N cell c aux) → Bool) :
    Fin (guessedSize N cell c) → Bool := fun i => raw (Fin.castAdd (siteSize N cell c aux) i)

/-- The site-staging part of the same choice vector. -/
noncomputable def privateStaging (c : Cell) (raw : Fin (externalBase N cell c aux) → Bool) :
    Fin (siteSize N cell c aux) → Bool := fun i => raw (Fin.natAdd (guessedSize N cell c) i)

@[simp] theorem privateWires_append (c : Cell) (g : Fin (guessedSize N cell c) → Bool)
    (st : Fin (siteSize N cell c aux) → Bool) : privateWires N cell aux c (Fin.append g st) = g := by
  funext i
  exact Fin.append_left ..

@[simp] theorem privateStaging_append (c : Cell) (g : Fin (guessedSize N cell c) → Bool)
    (st : Fin (siteSize N cell c aux) → Bool) : privateStaging N cell aux c (Fin.append g st) = st := by
  funext i
  exact Fin.append_right ..

/-- Site staging words required for this fixed outside data and choice of internal wires. -/
abbrev Expected := (c : Cell) → (Fin (guessedSize N cell c) → Bool) →
  ∀ v : {v : N.Site // cell v = c}, Fin (aux v.val) → Bool

/-- The flat native private wires accepted by the site staging checks, before filtering
by the actual arithmetic and Boolean local table entries. -/
abbrev Staged (expected : Expected N cell aux) :=
  {raw : (c : Cell) → Fin (externalBase N cell c aux) → Bool // ∀ c,
    siteWords N cell c siteID aux (privateStaging N cell aux c (raw c)) =
      expected c (privateWires N cell aux c (raw c))}

/-- The staged physical private vectors and the internal edge assignments are in
bijection for this outside data. Both directions use the actual slab index maps. -/
noncomputable def insideEquiv (expected : Expected N cell aux) :
    Staged N cell siteID aux expected ≃ ((c : Cell) → N.InsideAssignment cell c) where
  toFun z c := guessedWords N cell c edgeID (privateWires N cell aux c (z.val c))
  invFun inside := ⟨fun c => let wire := (guessedWords N cell c edgeID).symm (inside c)
    Fin.append wire ((siteWords N cell c siteID aux).symm (expected c wire)),by
      intro c
      simp⟩
  left_inv z := by
    apply Subtype.ext
    funext c i
    simp only [Equiv.symm_apply_apply]
    have he := (siteWords N cell c siteID aux).symm_apply_eq.mpr (z.property c).symm
    cases i using Fin.addCases with
    | left i => simp [privateWires,Fin.append_left]
    | right i => rw [Fin.append_right,he]; rfl
  right_inv inside := by
    funext c
    simp

variable {n d blocks b h K s : ℕ} {Team : Type*} [DecidableEq Cell]
variable (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)

/-- The public cube selectors followed by the actual shared and team-private payload
indices. The assignment of symbols to teams can depend on the entire selector tuple. -/
abbrev Routed := (u : Packet n d blocks → Selector n K h) × Choices b s u (chosen b s u) (owners u)

/-- Physical chronological assignment space after fixing the outer epoch and bottom-grid
choices: routed packet data first, then one flat, correctly staged private vector per cell. -/
abbrev ChoicesWithCells (expected : Routed (b := b) (s := s) owners → Expected N cell aux) :=
  (q : Routed (b := b) (s := s) owners) × Staged N cell siteID aux (expected q)

/-- Every reconstructed physical path has exactly one set of routed choices and correctly
staged private cell bits, and conversely. The exterior term and team owners are read from
its own selectors. -/
noncomputable def pathEquiv (expected : Routed (b := b) (s := s) owners → Expected N cell aux) :
    ChoicesWithCells N cell siteID aux owners expected ≃ Path N cell n d blocks b h K s := by
  let e : ChoicesWithCells N cell siteID aux owners expected ≃
      AdaptiveDistributedPath N cell n d blocks b h K s owners :=
    { toFun z := (insideEquiv N cell edgeID siteID aux (expected z.1) z.2,z.1)
      invFun z := ⟨z.2,(insideEquiv N cell edgeID siteID aux (expected z.2)).symm z.1⟩
      left_inv := fun ⟨q,z⟩ => by simp
      right_inv := fun ⟨inside,q⟩ => by simp }
  exact e.trans (adaptivePathEquiv N cell n d blocks b h K s owners).symm

omit [DecidableEq Cell] in
/-- Reindex the signed sum on the actual staged-wire choice space by all physical
paths, carrying arbitrary further path-dependent tally or residue factors along. -/
theorem sum_paths {A : Type*} [AddCommMonoid A] (expected : Routed (b := b) (s := s) owners → Expected N cell aux)
    [Fintype (ChoicesWithCells N cell siteID aux owners expected)]
    [Fintype (Path N cell n d blocks b h K s)] (f : Path N cell n d blocks b h K s → A) :
    (∑ z : ChoicesWithCells N cell siteID aux owners expected,
      f (pathEquiv N cell edgeID siteID aux owners expected z)) = ∑ a, f a :=
  (pathEquiv N cell edgeID siteID aux owners expected).sum_comp f

variable {Hidden : Type*}

/-- The original bottom-grid choices are read from actual flat private vectors before
the remaining staging words are checked against the appropriate completion. -/
abbrev CheckedCells (expected : Hidden → Routed (b := b) (s := s) owners → Expected N cell aux)
    (extract : Routed (b := b) (s := s) owners → ((c : Cell) → Fin (externalBase N cell c aux) → Bool) → Hidden) :=
  (q : Routed (b := b) (s := s) owners) × {raw : (c : Cell) → Fin (externalBase N cell c aux) → Bool //
    ∀ c, siteWords N cell c siteID aux (privateStaging N cell aux c (raw c)) =
      expected (extract q raw) q c (privateWires N cell aux c (raw c))}

/-- Factoring out the independent bottom-grid witnesses is a bijection whenever their
bits can be recovered from the actual completed private slabs. Thus the native ordering
of selector, routed bits and private cell guesses yields one bottom witness and one
physical path, with no duplicate completions. -/
noncomputable def checkedPathEquiv
    (expected : Hidden → Routed (b := b) (s := s) owners → Expected N cell aux)
    (extract : Routed (b := b) (s := s) owners → ((c : Cell) → Fin (externalBase N cell c aux) → Bool) → Hidden)
    (recovered : ∀ q z (raw : Staged N cell siteID aux (expected z q)), extract q raw.val = z) :
    CheckedCells N cell siteID aux owners expected extract ≃ (Hidden × Path N cell n d blocks b h K s) := by
  let recover : CheckedCells N cell siteID aux owners expected extract ≃
      (Σ z, ChoicesWithCells N cell siteID aux owners (expected z)) :=
    { toFun := fun ⟨q,raw⟩ => ⟨extract q raw.val,q,raw.val,raw.property⟩
      invFun := fun ⟨z,q,raw⟩ => ⟨q,raw.val,by
        rw [recovered q z raw]
        exact raw.property⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨z,q,⟨raw,stage⟩⟩
        have eq : extract q raw = z := recovered q z ⟨raw,stage⟩
        subst z
        rfl }
  exact (recover.trans (Equiv.sigmaCongrRight fun z => pathEquiv N cell edgeID siteID aux owners (expected z))).trans
    (Equiv.sigmaEquivProd Hidden (Path N cell n d blocks b h K s))

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalBottomExtraction
section
/-! # Extracting bottom-grid private choices from true staged physical cell vectors

Each original bottom copy keeps its independent fine-wire bits at the front of its
private slab. The final stage may place many such copies at one host site. Their
addresses use the actual source offset, copy ordinal and one-copy stride.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports
open scoped Classical

variable {D m siteMax n d blocks b h K s : ℕ} {P : Type*} {bits : P → ℕ}
    {Cell : Type} [DecidableEq Cell] (N : Network D P bits) (cell : N.Site → Cell)
    (siteID : N.Site ↪ Fin siteMax) (aux : N.Site → ℕ)

/-- Location of a bottom bundle inside the retained auxiliary bank of an actual final site. -/
structure BottomLocation (slab : Slab) (copies : ℕ) where
  /-- Final host of the inherited original site. -/
  site : N.Site
  /-- First bit of the packed original copies in the site's final staging bank. -/
  offset : ℕ
  /-- All copies fit the declared site-local interval. -/
  fits : offset + copies*slab.stride ≤ aux site

variable {slab : Slab} {copies : ℕ}

/-- Physical site-local address of the selected original copy and one-copy bit. -/
def BottomLocation.lane (p : BottomLocation N aux slab copies) (i : Fin copies) (j : Fin slab.stride) :
    Fin (aux p.site) :=
  ⟨p.offset+(finProdFinEquiv (i,j)).val,(Nat.add_lt_add_left (finProdFinEquiv (i,j)).isLt _).trans_le p.fits⟩

/-- Read a complete original bottom copy from its true site slot in the flat private
vector of its current host cell. -/
noncomputable def BottomLocation.read (p : BottomLocation N aux slab copies)
    (raw : (c : Cell) → Fin (externalBase N cell c aux) → Bool) (i : Fin copies) : Fin slab.stride → Bool :=
  fun j => siteWords N cell (cell p.site) siteID aux
    (privateStaging N cell aux (cell p.site) (raw (cell p.site))) ⟨p.site,rfl⟩ (BottomLocation.lane N aux p i j)

variable {Team : Type*} {J : Type*} (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slabs : J → Slab) (mult : J → ℕ)

/-- The independent original within-cell wire choices in every bottom copy. -/
abbrev BottomChoices := (j : J) → Fin (mult j) → Fin (slabs j).guessed → Bool

variable (locations : ∀ _q : Routed (b := b) (s := s) owners, ∀ j, BottomLocation N aux (slabs j) (mult j))

/-- Decode every original fine-wire choice from the actual physical bank, independently
of any field values of the selected table entries. -/
noncomputable def extractBottom (q : Routed (b := b) (s := s) owners)
    (raw : (c : Cell) → Fin (externalBase N cell c aux) → Bool) : BottomChoices slabs mult :=
  fun j i => (slabs j).extractGuess (BottomLocation.read N cell siteID aux (locations q j) raw i)

variable (expected : BottomChoices slabs mult → Routed (b := b) (s := s) owners → Expected N cell aux)

/-- The inherited stage retains the one-copy original completion at the true location.
Only the non-guess fields can depend on the supplied data, input pins and use flags. -/
def BottomImages : Prop :=
  ∀ z q j i (g : Fin (guessedSize N cell (cell (locations q j).site)) → Bool),
    ∃ supplied incoming use, ∀ k,
      expected z q (cell (locations q j).site) g ⟨(locations q j).site,rfl⟩ (BottomLocation.lane N aux (locations q j) i k) =
        (slabs j).complete (z j i) supplied incoming use k

omit [DecidableEq Cell] in
/-- The actual decoder is a left inverse for the staged choices of every bottom bundle.
The rest of the current site bank may contain additional inherited data. -/
theorem recover_bottom (images : BottomImages N cell aux owners slabs mult locations expected)
    (q : Routed (b := b) (s := s) owners) (z : BottomChoices slabs mult)
    (raw : Staged N cell siteID aux (expected z q)) :
    extractBottom N cell siteID aux owners slabs mult locations q raw.val = z := by
  funext j i
  let p := locations q j
  let g := privateWires N cell aux (cell p.site) (raw.val (cell p.site))
  obtain ⟨u,x,r,body⟩ := images z q j i g
  have atSite := raw.property (cell p.site)
  have read : BottomLocation.read N cell siteID aux p raw.val i = (slabs j).complete (z j i) u x r := by
    funext k
    exact (congrFun (congrFun atSite ⟨p.site,rfl⟩) (BottomLocation.lane N aux p i k)).trans (body k)
  change (slabs j).extractGuess (BottomLocation.read N cell siteID aux p raw.val i) = z j i
  rw [read,Slab.extract_complete]

/-- Reindex native selectors, routed payloads and all complete private vectors by the
actual bottom-grid witnesses and cube path. No abstract decoder or assumed inverse
is required once the final site banks contain the true bottom-copy images. -/
noncomputable def bottomPathEquiv (edgeID : N.Edge ↪ Fin m)
    (images : BottomImages N cell aux owners slabs mult locations expected) :
    CheckedCells N cell siteID aux owners expected (extractBottom N cell siteID aux owners slabs mult locations) ≃
      (BottomChoices slabs mult × Path N cell n d blocks b h K s) :=
  checkedPathEquiv N cell edgeID siteID aux owners expected (extractBottom N cell siteID aux owners slabs mult locations)
    (recover_bottom N cell siteID aux owners slabs mult locations expected images)

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalBottomChoices
section
/-! # The true original parse-grid hidden choices in the native private bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellAddresses GridPlacement Cover TeamContraction ParseBatch.Prewire
open BorderVNP.Cube.Physical.NativeAssignments BottomReports
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- A leaf and original routed tile name the physical bottom slab inherited
by a final site. Each copy reads all private fine wires in that tile. -/
abbrev OriginalTile (leaves q depth : ℕ) := Fin leaves × (Fin q → Deck (depth+2))

variable {leaves copies rows : ℕ} (edgeID : (W.routedFine position).Edge ↪ Fin rows)
    (slabs : OriginalTile leaves q depth → Slab)
    (widths : ∀ j, (slabs j).guessed = guessedSize (W.routedFine position) (cell position W.route) j.2)

/-- The physical flat guessed prefix of one original tile is the named
wire assignment used by the routed private factor semantics. -/
noncomputable def tileGuesses (j : OriginalTile leaves q depth) :
    (Fin (slabs j).guessed → Bool) ≃ (W.routedFine position).InsideAssignment (cell position W.route) j.2 :=
  ((finCongr (widths j)).arrowCongr (Equiv.refl Bool)).trans
    (guessedWords (W.routedFine position) (cell position W.route) j.2 edgeID)

/-- Bijection from the original slabs extracted by the physical private
machine to exactly the independently conditioned fine bits in every batch.
The copy and tile indices are transposed but every named cable remains
at its genuine sparse row and within-word position. -/
noncomputable def bottomChoicesEquiv :
    BottomChoices slabs (fun _ => copies) ≃ (Fin leaves → Fin copies → W.Hidden position) where
  toFun z leaf copy tile := W.tileGuesses position edgeID slabs widths (leaf,tile) (z (leaf,tile) copy)
  invFun z j copy := (W.tileGuesses position edgeID slabs widths j).symm (z j.1 copy j.2)
  left_inv z := by funext j copy; exact (W.tileGuesses position edgeID slabs widths j).symm_apply_apply _
  right_inv z := by funext leaf copy tile; exact (W.tileGuesses position edgeID slabs widths _).apply_symm_apply _

/-- Reading back an original cell's private cable directly from the raw bank,
after cast of the declared guessed width. -/
theorem bottomChoicesEquiv_read (z : BottomChoices slabs (fun _ => copies))
    (leaf : Fin leaves) (copy : Fin copies) (tile : Fin q → Deck (depth+2)) :
    W.bottomChoicesEquiv position edgeID slabs widths z leaf copy tile =
      guessedWords (W.routedFine position) (cell position W.route) tile edgeID
        (fun j => z (leaf,tile) copy (Fin.cast (widths (leaf,tile)).symm j)) := rfl

end Packing.DeckGrid.WiredWitness

namespace Diagonal.CellEntries.PacketPlacement

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.NativeAssignments
open scoped Classical

variable {D cn cd cb ch cK cs exp : ℕ} {Team Param Gadget Hidden Native : Type}
    [Fintype Team] [Fintype Param] {P : Type} {bits : P → ℕ} {N : Network D P bits}
    (packet : PacketPlacement Team cn cd cb ch cK N) (tags : Hidden → Tracked Team Param Gadget exp N)
    (bank : Ports bits) (pos : TableEntry cn cb ch cK cs → Gadget)
    (decode : Native ≃ Hidden × Physical.Path N packet.cell cn cd packet.blocks cb ch cK cs)

/-- Filter exactly the real local tagged zero-one and padding guards after
reconstructing the original hidden assignments and final cube payloads.
The resulting fiber is the one inside the public row's Assigned.Path. -/
noncomputable def passingEquiv :
    {u : Native // pathTag N packet.cell packet.slot (tags (decode u).1).tags bank (fun _ => pos) (decode u).2 ≠ 0} ≃
      (Σ z : Hidden, packet.Passing (tags z) bank pos) := by
  let test := fun (x : Hidden × Physical.Path N packet.cell cn cd packet.blocks cb ch cK cs) =>
    pathTag N packet.cell packet.slot (tags x.1).tags bank (fun _ => pos) x.2 ≠ 0
  let fiber : {x // test x} ≃ (Σ z : Hidden, packet.Passing (tags z) bank pos) :=
    { toFun := fun x => ⟨x.val.1,x.val.2,x.property⟩
      invFun := fun v => ⟨(v.1,v.2.val),v.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Equiv.subtypeEquivOfSubtype (p := test) decode).trans fiber

end Diagonal.CellEntries.PacketPlacement

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomGridSite
section
/-! # The complete one-copy directory and public birth program of a bottom site

The original fine factors, relocation checks and both padding tests are private.
The site-local public layer consists of one repeat box and one interval tie per
incident public word. The weighted sidecar remains the filtered list of genuine
original factors even after all padding and relocation checks are inserted.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical

/-- Private one-copy report padding also fixes the unused lanes before the final
absolute use-link descriptors are added to the cell. -/
def reportZeros (orig used cap : ℕ) : List Factor :=
  (List.range (cap-used)).map (fun k => GridPadding.zeroFactor (orig+used+k))

/-- Before and after assembly with the final report links, the private padding gives
one possible bit at every unused relative report address. -/
theorem reportZeros_pass (orig used cap off copy : ℕ) (bank : ℕ → Bool) :
    ((reportZeros orig used cap).all (fun f => (f.observe bank off copy).isSome)) = true ↔
      ∀ k < cap-used, bank (off+(orig+used+k)) = false := by
  simp only [reportZeros,List.all_eq_true,List.forall_mem_map,List.mem_range,GridPadding.observe_zero]
  constructor
  · intro h k hk
    cases he : bank (off+(orig+used+k)) <;> simp_all
  · intro h k hk
    simp [h k hk]

/-- Every source in an arbitrary private box is listed at most once per factor. -/
theorem count_le_length (fs : List Factor) : count fs ≤ fs.length := by
  induction fs with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [count] <;> omega

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ u : {u : N.Site // cell u = v}, Rule N u.val)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "fs" => GridBoxes.factors N cell v siteID edgeID portID rules
local notation "wireChecks" => wiring N cell position pack width owner lane aligned edgeID portID channelID groupID v

/-- Actual integer bounds, including the two public capacities, for the cell's
physical work slab in each copy. -/
noncomputable def slab (capFine capReport : ℕ) (hf : GridBoxes.stride N cell v ≤ capFine)
    (hs : Fintype.card {u : N.Site // cell u = v} ≤ capReport) : Slab where
  guessed := guessedSize N cell v
  supplied := suppliedSize N cell v
  capFine := capFine
  incoming := incoming G v
  used := count fs
  capReport := capReport
  fineFits := hf
  reportFits := (count_le_length fs).trans (by simpa only [factors,List.length_map,siteList_length] using hs)

/-- One immutable private list for all copies of the box. -/
noncomputable def stored (capFine capReport : ℕ) : List Factor :=
  let orig := capFine+incoming G v
  stage orig fs ++ wireChecks capFine ++ reportZeros orig (count fs) capReport

private theorem stage_shift (off next : ℕ) (rows : List Factor) :
    ∀ f ∈ stage next rows, Factor.shift off f = f := by
  induction rows generalizing next with
  | nil => simp [stage]
  | cons r rows ih => cases r <;> exact List.forall_mem_cons.mpr ⟨rfl,ih _⟩

/-- All stored factors have only relative reads. Relocating the immutable
box to any final cell changes neither its bytes nor any source field. -/
theorem stored_shift (capFine capReport off : ℕ) :
    ∀ f ∈ stored N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v
      rules capFine capReport, Factor.shift off f = f := by
  simp only [stored,List.forall_mem_append]
  refine ⟨⟨stage_shift off _ fs,?_⟩,?_⟩
  · intro f hf
    have none := List.filterMap_eq_nil_iff.mp (wiring_tags N cell position pack width owner lane aligned
      edgeID portID channelID groupID v capFine) f hf
    cases f <;> simp_all [factorTag,Factor.shift]
  · intro f hf
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hf
    rfl

/-- The actual persistent bottom birth site, with one local work slab per copy.
The public layer has no information about the privately selected fine routes. -/
noncomputable def born (copies capFine capReport : ℕ) : Site :=
  let orig := capFine+incoming G v
  let stride := bottomStride orig capReport
  ⟨copies*stride, incoming (BottomRepeat.wide G copies) v,
    [stored N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules capFine capReport],
    [[.box 0 0 copies stride] ++ BottomRepeat.ties G channelID groupID v copies capFine stride]⟩

/-- At birth the complete public description uses only the single box record and
one row for each true cable or grouped port. -/
theorem born_rows (copies capFine capReport : ℕ) :
    (born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
      copies capFine capReport).rows.length = 1+Fintype.card (BottomRepeat.Row G v) := by
  simp only [born,Site.rows,List.reverse_singleton,List.flatten_cons,List.flatten_nil,
    List.append_nil,List.singleton_append,List.length_cons,BottomRepeat.ties_length]
  exact Nat.add_comm _ _

/-- The private evaluator visits exactly the immutable stored list at each actual
copy stride, once, with no extra occurrence coming from its public word ties. -/
theorem born_occurrences (copies capFine capReport : ℕ) :
    let s := born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID
      v rules copies capFine capReport
    let stride := bottomStride (capFine+incoming G v) capReport
    s.directory.occurrences = (List.range copies).flatMap (fun i =>
      (s.boxes[0]?.getD []).map fun f => (⟨f,i*stride,i⟩ : Occurrence)) := by
  intro s stride
  simp only [Directory.occurrences,Site.directory,s,Site.rows,born,List.reverse_singleton,List.flatten_cons,
    List.flatten_nil,List.append_nil,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.getD_eq_getElem?_getD,List.getElem?_cons_zero,Option.getD_some,Nat.zero_add]
  have discard {T : Type} (xs ys : List T) (h : ys = []) : xs ++ ys = xs := by simp [h]
  apply discard
  apply List.flatMap_eq_nil_iff.mpr
  intro r hr
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hr
  rfl

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomSelectedReports
section
/-! # Forced use choices before the external use links are added

The private one-copy staging compares each original selected wire with its
private report lane. Consequently the staged uses already have one value for
a fixed fine assignment. This local fact is independent of later placement
or the addresses chosen for external tally operands.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open Crossing CellSparse GridBoxes
open scoped Classical

/-- The original relative wire selected by each listed weighted source. -/
def selectedWires : List Factor → List ℕ
  | [] => []
  | .unary wire _ :: fs => wire :: selectedWires fs
  | _ :: fs => selectedWires fs

/-- Every actual source contributes exactly one selected wire address. -/
@[simp] theorem selectedWires_length (fs : List Factor) : (selectedWires fs).length = count fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [selectedWires,count,ih]

/-- All original factors other than the weighted report comparisons succeed. -/
def ordinaryReads (bank : ℕ → Bool) (off copy : ℕ) : List Factor → Prop
  | [] => True
  | .unary _ _ :: fs => ordinaryReads bank off copy fs
  | f :: fs => (f.observe bank off copy).isSome = true ∧ ordinaryReads bank off copy fs

/-- The original-box pass fixes every private staged use to the corresponding
selected fine wire. Each unmarked factor retains its own pass condition. -/
theorem stage_pass (bank : ℕ → Bool) (off copy next : ℕ) (fs : List Factor) :
    (∀ f ∈ stage next fs, (f.observe bank off copy).isSome = true) ↔
      ordinaryReads bank off copy fs ∧ ∀ t : Fin (count fs),
        bank (off+next+t.val) = bank (off+(selectedWires fs)[t.val]'(by simp)) := by
  induction fs generalizing next with
  | nil => simp [stage,ordinaryReads,count]
  | cons f fs ih =>
    cases f with
    | truth | sign | gadget => simp only [stage,List.forall_mem_cons,ordinaryReads,count,selectedWires,ih,and_assoc]
    | unary wire tag =>
      simp only [stage,List.forall_mem_cons,compareUse_observe,ih,ordinaryReads,count,selectedWires]
      constructor
      · rintro ⟨h,ho,ht⟩
        refine ⟨ho,?_⟩
        intro t
        refine Fin.cases ?_ (fun j => ?_) t
        · by_cases he : bank (off+wire) = bank (off+next)
          · simpa using he.symm
          · simp [he] at h
        · simpa only [Fin.val_succ,List.getElem_cons_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ht j
      · rintro ⟨ho,ht⟩
        have h := ht 0
        simp only [Fin.val_zero,List.getElem_cons_zero,Nat.add_zero] at h
        refine ⟨by simp [h],ho,?_⟩
        intro j
        simpa only [Fin.val_succ,List.getElem_cons_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ht j.succ

theorem selected_mem (fs : List Factor) (w : ℕ) (h : w ∈ selectedWires fs) :
    ∃ p, Factor.unary w p ∈ fs := by
  induction fs with
  | nil => simp [selectedWires] at h
  | cons f fs ih =>
    cases f with
    | truth | sign | gadget =>
      obtain ⟨p,hp⟩ := ih h
      exact ⟨p,List.mem_cons_of_mem _ hp⟩
    | unary wire tag =>
      rcases List.mem_cons.mp h with e | h
      · exact ⟨tag,e ▸ List.mem_cons_self⟩
      · obtain ⟨p,hp⟩ := ih h
        exact ⟨p,List.mem_cons_of_mem _ hp⟩

/-- The actual selected one-copy wire for the sidecar's named source rank. -/
noncomputable def selectedWire {D : ℕ} {P C : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → C) (v : C) {ns ne np : ℕ} (sites : N.Site ↪ Fin ns) (edges : N.Edge ↪ Fin ne)
    (ports : P ↪ Fin np) (rules : ∀ u : {u : N.Site // cell u = v}, Rule N u.val)
    (i : Fin (count (factors N cell v sites edges ports rules))) : Fin (GridBoxes.stride N cell v) := by
  let fs := factors N cell v sites edges ports rules
  let j : Fin (selectedWires fs).length := ⟨i,by simpa only [selectedWires_length] using i.isLt⟩
  refine ⟨(selectedWires fs)[j.val],?_⟩
  obtain ⟨p,hp⟩ := selected_mem fs _ (List.getElem_mem j.isLt)
  obtain ⟨u,_,hu⟩ := List.mem_map.mp hp
  cases hr : rules u with
  | truth t => simp only [hr,ruleFactor,reduceCtorEq] at hu
  | unary l a =>
    simp only [hr,ruleFactor,Factor.unary.injEq] at hu
    exact hu.1 ▸ (lane N cell v edges ports u l).isLt

private def ordinary (f : Factor) (bank : ℕ → Bool) (off copy : ℕ) : Prop :=
  match f with
  | .unary _ _ => True
  | _ => (f.observe bank off copy).isSome = true

private theorem ordinary_iff (fs : List Factor) (bank : ℕ → Bool) (off copy : ℕ) :
    ordinaryReads bank off copy fs ↔ ∀ f ∈ fs, ordinary f bank off copy := by
  induction fs with
  | nil => simp [ordinaryReads]
  | cons f fs ih => cases f <;> simp [ordinaryReads,ordinary,ih]

/-- For genuine fine-site boxes the ordinary part consists of the source paper's
Boolean gate checks. Weighted vertices impose only the selected-use comparison. -/
theorem ordinary_grid {D : ℕ} {P C : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → C) (c : C) {ne np ns : ℕ} (sites : N.Site ↪ Fin ns)
    (edges : N.Edge ↪ Fin ne) (ports : P ↪ Fin np) (rules : ∀ w : {u : N.Site // cell u = c}, Rule N w.val)
    (bank : ℕ → Bool) (off copy : ℕ) :
    ordinaryReads bank off copy (factors N cell c sites edges ports rules) ↔
      ∀ w, (rules w).base (fun l => bank (off+(lane N cell c edges ports w l).val)) = true := by
  rw [ordinary_iff]
  simp only [factors,List.forall_mem_map,mem_siteList,forall_true_left]
  apply forall_congr'
  intro w
  cases h : rules w with
  | truth t =>
    change ((ruleFactor N cell c edges ports w (Fintype.equivFin _) (.truth t)).observe bank off copy).isSome = true ↔ _
    rw [observe_rule,accepts_passes]
    cases ht : t (fun l => bank (off+(lane N cell c edges ports w l).val)) <;> simp [Rule.base,Rule.passes,ht]
  | unary => simp [ruleFactor,ordinary,Rule.base]

end Packing.BottomReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomBoxInterpreter
section
/-! # The complete local observation of a repeated bottom box

The original immutable factor list may consist of Boolean guards, selected
field positions or signed checks. All use the same one-copy wiring and repeat
layout. The cell reader tests every actual copy and each public incidence row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomRepeat

open Crossing CellSparse Inherited BottomReports
open scoped Classical

variable {D qe qa : ℕ} {A : Type} [Fintype A] {width : A → ℕ}
variable (N : Network D A width) (edges : N.Edge ↪ Fin qe) (ports : A ↪ Fin qa) (v : N.Site)

/-- An original site with one arbitrary, already staged immutable private box and
one public tie per grouped incidence word. The native box record always has ID zero. -/
noncomputable def bornWith (copies capFine stride : ℕ) (box : List Factor) : Site :=
  ⟨copies*stride,incoming (wide N copies) v,[box],
    [[.box 0 0 copies stride] ++ ties N edges ports v copies capFine stride]⟩

/-- The ordered factor occurrences in the actual private evaluator. -/
theorem bornWith_occurrences (copies capFine stride : ℕ) (box : List Factor) :
    (bornWith N edges ports v copies capFine stride box).directory.occurrences =
      (List.range copies).flatMap (fun i => box.map (fun f => (⟨f,i*stride,i⟩ : Occurrence))) := by
  simp only [Directory.occurrences,Site.directory,bornWith,Site.rows,List.reverse_singleton,List.flatten_cons,
    List.flatten_nil,List.append_nil,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.getD_eq_getElem?_getD,List.getElem?_cons_zero,Option.getD_some,Nat.zero_add]
  have discard {T : Type} (xs ys : List T) (h : ys = []) : xs++ys = xs := by simp [h]
  apply discard
  apply List.flatMap_eq_nil_iff.mpr
  intro r hr
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hr
  rfl

/-- This site's public pass condition consists precisely of its incidence ties. -/
theorem bornWith_rows_valid (copies capFine stride : ℕ) (box : List Factor) (bank : ℕ → Bool) :
    let s := bornWith N edges ports v copies capFine stride box
    (∀ r ∈ s.rows, r.Valid s.boxes bank) ↔ ∀ r ∈ ties N edges ports v copies capFine stride,
      r.Valid [box] bank := by
  simp only [bornWith,Site.rows,List.reverse_singleton,List.flatten_cons,List.flatten_nil,List.append_nil,
    List.singleton_append,List.forall_mem_cons,Record.Valid,List.length_cons,List.length_nil]
  simp



/-- The private program succeeds exactly when its physical public records and all
original factors at their actual copy offsets succeed. -/
theorem bornWith_accepts (copies capFine stride : ℕ) (box : List Factor) (bank : ℕ → Bool) :
    ((bornWith N edges ports v copies capFine stride box).observe bank).isSome = true ↔
      (∀ r ∈ ties N edges ports v copies capFine stride, r.Valid [box] bank) ∧
      ∀ i < copies, ∀ f ∈ box, (f.observe bank (i*stride) i).isSome = true := by
  let site := bornWith N edges ports v copies capFine stride box
  have pass := bornWith_rows_valid N edges ports v copies capFine stride box bank
  by_cases h : ∀ r ∈ site.rows, r.Valid site.boxes bank
  · rw [Site.observe,ite_eq_left h,Directory.observations,OAI.Computability.BorderVNP.Packing.GridBoxes.mapM_present,bornWith_occurrences,
      and_iff_right (pass.mp h)]
    simp only [List.mem_flatMap,List.mem_range,List.mem_map,forall_exists_index,and_imp]
    constructor
    · intro hh i hi f hf
      exact hh _ i hi f hf rfl
    · rintro hh _ i hi f hf rfl
      exact hh i hi f hf
  · rw [Site.observe,ite_eq_right h]
    simp only [Option.isSome_none,Bool.false_eq_true,false_iff,not_and]
    intro ht
    exact (h (pass.mpr ht)).elim

/-- A factor's whole data dependence is on relative lanes below the copy stride. -/
def FactorWithin (n : ℕ) : Factor → Prop
  | .truth ws _ | .sign ws _ | .gadget ws _ => ∀ k ∈ ws, k < n
  | .unary _ _ => False

private theorem word_agrees (x y : ℕ → Bool) (off : ℕ) (ws : List ℕ)
    (h : ∀ k ∈ ws, x (off+k) = y (off+k)) :
    word x (ws.map (off+·)) = word y (ws.map (off+·)) := by
  induction ws with
  | nil => rfl
  | cons k ks ih =>
    obtain ⟨hk,hks⟩ := List.forall_mem_cons.mp h
    simp [word,hk,ih hks]

/-- Two banks agreeing on the copy produce exactly the same observation, including
gadget identity and sign. -/
theorem factor_agrees (n : ℕ) (f : Factor) (hf : FactorWithin n f) (x y : ℕ → Bool) (off copy : ℕ)
    (h : ∀ k < n, x (off+k) = y (off+k)) : f.observe x off copy = f.observe y off copy := by
  cases f with
  | truth ws _ | sign ws _ | gadget ws _ =>
    simp only [Factor.observe,word_agrees x y off ws (fun k hk => h k (hf k hk))]
  | unary => exact hf.elim

end Packing.BottomRepeat

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSignFreeGrid
section
/-! # Positive sparse factors in the original physically routed grid -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse

/-- Every factor physically stored in this site's private boxes has positive sign. -/
def Site.SignFree (s : Site) : Prop := ∀ fs ∈ s.boxes, ∀ f ∈ fs, f.SignFree

/-- Retaining a site for a new cut changes its public wiring and preserves its factors. -/
theorem Site.SignFree.retain {s : Site} (hs : s.SignFree) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).SignFree := hs

end Packing.Inherited

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical

/-- Replacing each unary source factor with its physical staged-use equality preserves positive sign. -/
theorem stage_signFree (rows : List Factor) (n : ℕ) (h : ∀ f ∈ rows, f.SignFree) :
    ∀ f ∈ stage n rows, f.SignFree := by
  induction rows generalizing n with
  | nil => simp [stage]
  | cons f fs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp h
    cases f <;> simp only [stage,List.forall_mem_cons]
    all_goals exact ⟨head,ih _ tail⟩

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ u : {u : N.Site // cell u = v}, Rule N u.val)

/-- The real one-copy grid metadata has positive observations for source gates,
staged use equalities, both kinds of padded incidence, and unused report bits. -/
theorem stored_signFree (capFine capReport : ℕ) :
    ∀ f ∈ stored N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules capFine capReport,
      f.SignFree := by
  simp only [stored,wiring,List.forall_mem_append]
  refine ⟨⟨stage_signFree _ _ ?_,⟨⟨?_,?_⟩,?_⟩⟩,?_⟩
  · intro f hf
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hf
    cases rule : rules u <;> simp [ruleFactor,Factor.SignFree]
  · intro f hf
    obtain ⟨_,rfl⟩ := List.mem_ofFn.mp hf
    trivial
  all_goals
    intro f hf
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hf
    trivial

/-- All copies of the actual bottom grid bank use the same sign-free factor table. -/
theorem born_signFree (copies capFine capReport : ℕ) :
    (born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
      copies capFine capReport).SignFree := by
  change ∀ fs ∈ [stored N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules capFine capReport],
    ∀ f ∈ fs, f.SignFree
  rw [List.forall_mem_singleton]
  exact stored_signFree N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules capFine capReport

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTableBoundGrid
section
/-! # Uniform table bounds for the actual initial routed grid site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse

/-- Bound every stored factor in every actual one-copy site table. -/
def Site.TableBound (s : Site) (M : ℕ) : Prop := ∀ fs ∈ s.boxes, ∀ f ∈ fs, f.TableBound M

/-- Larger table bounds cover the same factor, without changing any of its rows or keys. -/
theorem factor_mono {f : Factor} {M T : ℕ} (h : f.TableBound M) (le : M ≤ T) : f.TableBound T := by
  cases f <;> simp only [Factor.TableBound] at * <;> exact ⟨h.1.trans le,h.2.trans le⟩

/-- Staging a site's old inputs adds only equality records and retains its one-copy tables. -/
theorem Site.TableBound.retain {s : Site} {M : ℕ} (h : s.TableBound M) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).TableBound M := h

end Packing.Inherited

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical

private theorem compare_bound (a b : ℕ) : (compareUse a b).TableBound 8 := by simp [compareUse,Factor.TableBound]
private theorem zero_bound (a : ℕ) : (GridPadding.zeroFactor a).TableBound 8 := by simp [GridPadding.zeroFactor,Factor.TableBound]

private theorem stage_bound (rows : List Factor) (n : ℕ) (h : ∀ f ∈ rows, f.TableBound 8) :
    ∀ f ∈ stage n rows, f.TableBound 8 := by
  induction rows generalizing n with
  | nil => simp [stage]
  | cons f fs ih =>
    obtain ⟨hf,ht⟩ := List.forall_mem_cons.mp h
    cases f <;> simp only [stage,List.forall_mem_cons]
    all_goals exact ⟨by first | exact hf | apply compare_bound,ih _ ht⟩

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ u : {u : N.Site // cell u = v}, Rule N u.val)

/-- Every factor in the actual repeated bottom-site box has at most eight rows and
key entries. This includes the source gates, both staged inputs of each weighted
unary, every padded incidence word and every unused report word. -/
theorem born_tableBound (copies capFine capReport : ℕ) (degree : ∀ u, Fintype.card (CellBox.Lane N u) ≤ 3) :
    (born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
      copies capFine capReport).TableBound 8 := by
  change ∀ fs ∈ [stored N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules capFine capReport], ∀ f ∈ fs, Factor.TableBound f 8
  rw [List.forall_mem_singleton]
  simp only [stored,wiring,List.forall_mem_append]
  refine ⟨⟨stage_bound _ _ ?_,⟨⟨?_,?_⟩,?_⟩⟩,?_⟩
  · intro f hf
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hf
    cases rule : rules u with
    | truth table =>
      simp only [ruleFactor,Factor.TableBound,boolRows,List.length_ofFn]
      exact ⟨(degree u.val).trans (by decide),Nat.pow_le_pow_right (by decide) (degree u.val)⟩
    | unary => trivial
  · intro f hf
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hf
    exact compare_bound _ _
  · intro f hf
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hf
    exact zero_bound _
  · intro f hf
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hf
    exact zero_bound _
  · intro f hf
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hf
    exact zero_bound _

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI
end
end
end

-- CLEAN MODULE OAI.Fused.W0008
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyAlign
section
/-! # Aligning the sparse records before the fixed-address residue query -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyMaterialize

/-- Frame word 34 initially names the length-only local subtotal bank. Move the record
start back by two words per actual operand. Subsequent allocation restores the fixed
subtotal pointer by adding exactly this runtime record length. -/
def alignTallies : Code := .block [readFrame 48 60 61 34,readFrame 49 60 61 35,
  .binary .add 49 49 49,.binary .sub 48 48 49,writeFrame 48 60 61 34]

/-- Native address alignment before materialization. All earlier input words apart from
the destination pointer remain available to the subsequent indirect reads. -/
theorem alignTallies_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (base count : ℕ) (hb : (m ((pub 0).val+34)).val=base)
    (hc : (m ((pub 0).val+35)).val=count) (room : (pub 0).val+35<2^w) (fit : 2*count ≤ base) :
    ∃ es t mt, Runs pub mac alignTallies s m es t mt ∧ traceCost es ≤ alignTallies.slots ∧
      readings mt=Function.update (readings m) ((pub 0).val+34) (base-2*count) ∧
      (∀ e∈es,e.choices=[] ∧ e.sign=.plus ∧ e.action.extra=0) := by
  let z := NatState.ofWords s m
  have bl : base<2^w := hb ▸ (m ((pub 0).val+34)).isLt
  have safe : alignTallies.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [alignTallies,readFrame,writeFrame,Code.block,Code.fixedSafe,
      Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,Function.update,
      NatState.ofWords,z,readings,hb,hc]; omega
  obtain ⟨es,t,mt,r,cost,eq⟩ := alignTallies.runFixed pub mac s m safe
  have e := congrArg NatState.mem eq
  refine ⟨es,t,mt,r,cost,?_,ordinary_run (by decide) r⟩
  simpa (config := {decide := true}) [alignTallies,readFrame,writeFrame,Code.block,Code.fixedEval,
    Code.evalNat,addressOp,Function.update,NatState.ofWords,z,readings,hb,hc,two_mul] using e

/-- The length-only local-bank endpoint replaces just the initial records pointer
of the same ordinary source frame. -/
def Arena.alignedSeed {w : ℕ} (a : Arena) (pub : Arg → Word w) (m : Memory w) (p : ℕ) : Prop :=
  ({a with fresh := a.fresh+2*a.count} : Arena).seed pub m p

/-- The single native pointer update supplies exactly the ordinary allocator's expected input. -/
theorem Arena.seed_after_align {w : ℕ} (a : Arena) (pub : Arg → Word w) (m mt : Memory w)
    (p : ℕ) (before : a.alignedSeed pub m p)
    (image : readings mt=Function.update (readings m) ((pub 0).val+34) a.fresh) : a.seed pub mt p := by
  obtain ⟨dim,_,count,raw,teams,team,width,ptr,hw⟩ := before
  have read (j : ℕ) : (mt ((pub 0).val+j)).val=(Function.update (readings m) ((pub 0).val+34) a.fresh)
      ((pub 0).val+j) := congrFun image _
  simp [Arena.seed,read,Function.update,readings,dim,count,raw,teams,team,width,ptr,hw]

end DiagonalTallyRAM

namespace DiagonalTallyAllocation

open DiagonalTallyRAM

/-- The true scatter-record interval ends at the fixed subtotal address on every history. -/
def AfterTasks.arenaFor (a : AfterTasks) (count raw dim teams team width : ℕ) : Arena :=
  ⟨a.localBase-2*count,raw,dim,count,teams,team,width⟩

/-- Every prior physically emitted descriptor precedes the dynamically aligned record array. -/
theorem AfterTasks.arena_lower (a : AfterTasks) {count : ℕ} (bound : count ≤ a.bound.operands)
    (raw dim teams team width : ℕ) :
    a.fresh ≤ (a.arenaFor count raw dim teams team width).fresh := by
  change a.fresh ≤ a.fresh+2*a.bound.operands-2*count
  omega

/-- The local subtotal and entry-reader addresses depend only on the public length parameters.
In particular every legal history with the same dimensions uses the identical Fourier query bank. -/
theorem AfterTasks.fixed_outputs (a : AfterTasks) {count : ℕ} (bound : count ≤ a.bound.operands)
    (raw dim teams team width w : ℕ) :
    let ar := a.arenaFor count raw dim teams team width
    ar.frame.localBase=a.localBase ∧ ar.frame.claims=a.localBase+dim ∧
      ar.frame.totals=a.localBase+dim+teams*dim+dim ∧
      (ar.bitFrame w).dst=a.localBase+dim+teams*dim+dim+dim+1 := by
  have hb : 2*count ≤ a.localBase := by unfold localBase; omega
  simp [arenaFor,Arena.frame,Arena.bitFrame,Nat.sub_add_cancel hb]

/-- The length-only upper endpoint supplies the complete arithmetic arena bound. -/
theorem AfterTasks.arena_fits (a : AfterTasks) {count raw dim teams team width w frame : ℕ}
    (countBound : count ≤ a.bound.operands) (dir : frame+45 ≤ a.fresh)
    (rawBefore : raw+teams*dim*width ≤ a.fresh)
    (endFit : a.localBase+dim+teams*dim+dim+dim+1+dim*w<2^w)
    (teamFit : team<teams) (teamsFit : teams<2^w) (widthFit : width ≤ w) (wpos : 0<w) :
    (a.arenaFor count raw dim teams team width).Fits w frame := by
  have lo := a.arena_lower countBound raw dim teams team width
  have out := (a.fixed_outputs countBound raw dim teams team width w).2.2.2
  exact ⟨dir.trans lo,rawBefore.trans lo,by rw [out]; exact endFit,teamFit,teamsFit,widthFit,wpos⟩

end DiagonalTallyAllocation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyAlignedEvaluation
section
/-! # Complete fixed-address evaluation on the actual sparse operand count -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyMaterialize


/-- Align the runtime record interval, initialize the fixed-address sums, and compute the
entire residue query at the length-only address installed in the entry-reader frame. -/
def alignedAllocateAndEvaluate : Code := .seq alignTallies allocateAndEvaluate

/-- Every operand still lies before a later fresh record boundary. -/
theorem supplied_mono {w : ℕ} (m : Memory w) {lo hi : ℕ} (hle : lo ≤ hi) (p : ℕ) (os : List Operand)
    (input : supplied m lo p os) : supplied m hi p os := by
  induction os generalizing p with
  | nil => trivial
  | cons o os ih =>
    obtain ⟨word,before,res,fit,tail⟩ := input
    exact ⟨word.trans hle,⟨before.1.trans_le hle,before.2.1.trans_le hle,before.2.2.1.trans hle,
      fun j hj => (before.2.2.2 j hj).trans_le hle⟩,res,fit,ih _ tail⟩

/-- The same genuine sparse input and broadcast produce the exact common query bits,
with the additional alignment update touching only the dedicated frame pointer. -/
theorem alignedAllocateAndEvaluate_natural_runs {w : ℕ} (a : Arena) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) (os : List Operand)
    (p : ℕ) (rows : Fin a.teams → Fin a.dim → ℕ)
    (seed : a.alignedSeed pub m p) (fit : a.Fits w (pub 0).val) (hdir : (pub 0).val+101<2^w)
    (ops : supplied m a.fresh p os)
    (opSep : ∀ q, operandReads p os q → outsidePointers (pub 0).val q ∧ q≠(pub 0).val+34)
    (rawSep : ∀ q, a.raw≤q → q<a.raw+(a.teams*a.dim)*a.width → outsidePointers (pub 0).val q ∧ q≠(pub 0).val+34)
    (count : os.length=a.count) (coords : ∀ o∈os,o.pair.1<a.dim)
    (bits : DiagonalTallyBits.WordsAt m a.raw (broadcast a.width rows))
    (localCounts : ∀ c, a.localRow os c.val=rows ⟨a.team,fit.team⟩ c)
    (rowFit : ∀ i c,rows i c<2^a.width) (sumFit : ∀ c, ∑ i, rows i c<2^w) :
    ∃ es t m', Runs pub mac alignedAllocateAndEvaluate s m es t m' ∧
      traceCost es ≤ alignTallies.slots+allocateTallies.slots+a.work w os ∧
      (∀ e∈es,e.choices=[] ∧ e.sign=.plus ∧ e.action.extra=0) ∧
      ∀ c : Fin a.dim, ∀ j<w, m' ((a.bitFrame w).dst+(c.val*w+j))=
        word w (((∑ i,rows i c).testBit j).toNat) := by
  obtain ⟨a₀,u,mu,r₀,c₀,img,trace₀⟩ := alignTallies_runs pub mac s m _ _ seed.2.1 seed.2.2.1
    (by omega) (Nat.le_add_left _ _)
  change readings mu=Function.update (readings m) ((pub 0).val+34) (a.fresh+2*a.count-2*a.count) at img
  rw [Nat.add_sub_cancel] at img
  have keep (j : ℕ) (hn : j≠(pub 0).val+34) : mu j=m j := by
    apply Fin.ext
    change readings mu j=readings m j
    rw [img,Function.update_of_ne hn]
  have raw' : DiagonalTallyBits.WordsAt mu a.raw (broadcast a.width rows) :=
    DiagonalTallyBits.words_congr m mu a.raw a.width _ bits (by
      intro b hb
      obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hb
      exact length_wordBits _) (by
      intro j hj hi
      simp only [broadcast,List.length_ofFn] at hi
      exact keep _ (rawSep _ hj hi).2)
  have ops' := supplied_unchanged m mu p a.fresh os ops (fun j hj => keep j (opSep j hj).2)
  obtain ⟨b,t,mt,r₁,c₁,tr₁,data⟩ := allocateAndEvaluate_natural_runs a pub mac u mu os p rows
    (a.seed_after_align pub m mu p seed img) fit hdir ops' (fun j hj => (opSep j hj).1)
    (fun j hj hi => (rawSep j hj hi).1) count coords raw' localCounts rowFit sumFit
  refine ⟨_,t,mt,r₀.seq r₁,?_,?_,data⟩
  · rw [show traceCost (a₀++b)=traceCost a₀+traceCost b from VPVNP.RAMBuckets.cost_append ..,Nat.add_assoc]
    exact Nat.add_le_add c₀ c₁
  · intro e he
    exact (List.mem_append.mp he).elim (trace₀ e) (tr₁ e)

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyAllocationRate
section
/-! # Polynomial address room for length-only residue query pointers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyAllocation

/-- One-past-last query bit produced for any legal count in the indicated dimensions. -/
def AfterTasks.endAddress (a : AfterTasks) (dim teams w : ℕ) :=
  a.localBase+dim+teams*dim+dim+dim+1+dim*w

/-- A fixed polynomial controls the entire post-task region including the right-aligned
sparse record bank, common subtotal arrays and all serialized Fourier query words. -/
theorem AfterTasks.endAddress_le (a : AfterTasks) {K dim teams w : ℕ}
    (hb : a.bound.Le K) (hd : dim ≤ 2*K) (ht : teams ≤ K) (hw : w ≤ K) :
    a.endAddress dim teams w ≤ a.start+64*(K+1)^3 := by
  have b := a.polynomial_room hb
  have td := Nat.mul_le_mul ht hd
  have dw := Nat.mul_le_mul hd hw
  have cg := Nat.mul_le_mul hb.cells hb.gadgets
  unfold endAddress localBase Bounds.operands
  nlinarith [hb.uses,hb.vertices]

/-- The allocation formulas separate the live geometry sources and the complete
per-cell counter, row and header banks from the later typed task windows. -/
theorem BeforeTasks.ordered (a : BeforeTasks) :
    a.tailWidths+a.bound.cells ≤ a.supplement ∧
    a.supplement+a.bound.cells*a.bound.supplementStride ≤ a.counters ∧
    a.counters+2*a.bound.cells ≤ a.merged ∧ a.merged+a.bound.cells ≤ a.four ∧
    a.four+4*a.bound.cells ≤ a.six ∧ a.six+6*a.bound.cells ≤ a.ranges ∧
    a.ranges+2*a.bound.cells ≤ a.bundleTable ∧ a.bundleTable+6*a.bound.bundles ≤ a.limit := by
  exact ⟨le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩

end DiagonalTallyAllocation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedAssembly
section
/-!
# Signed evaluation using the public rows, routed bits and owned cell tasks

The public part computes its labels from the actual delivered rows, installs
and decodes the true broadcast declaration, checks its least coordinate and
its load budget, and constructs all destination banks and routed lists.
The local part checks the real packet and singleton padding, writes the
original cable ends to the host cells, prepares their compact private tasks,
and reads only the accepted report and packet bits into the residue tally.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally

/-- Reconstruct the publicly encoded epoch and determine each private
description's concrete slot in its final receiving cell. -/
def epochPlacement : Code := .seq GeometryAdvice.reconstruct PrivatePlacement.program

/-- Complete public group scheduling, followed by the physical literal and
shared-range output tables consumed by `route`. The selector code width
and dimension are fixed parameters of the cube identity. -/
def scheduleGroups (n selectorBits : ℕ) : Code := .block [
  LabelIndex.directoryProgram, NativeIntervals.prepare, CubePowers.install,
  CubeHeaderInstall.install n selectorBits, HeaderDecode.program, CubeLengths.minimum,
  GroupWeights.checkedSchedule, CellBanks.install, PairDirectory.directory,
  Transmission.DataWriter.program, SharedRows.program]

/-- The native preparation before the last seven-word typed initializer. Every
true exterior, report, bucket and supplemental task operand is established here. -/
noncomputable def signedInputPrefix {n b h K s : ℕ} (id : TableEntry n b h K s → ℕ)
    (ownedGroups : Code) : List Code := [
  CubeConstants.install id, ownedGroups, Padding.verify, HostScatter.program, Packing.BundleDirectory.program,
  CellControlRows.program, DiagonalTallyCellReports.prepareCellReports, FragmentRows.program,
  FragmentBucket.program, TypedTaskBuilder.program, CellPacket.Supplement.Batch.entry,
  SparseExterior.prepare]

/-- Install the physical sparse inputs and publish the compact typed bursts for the
private calls. -/
noncomputable def signedInputs {n b h K s : ℕ} (id : TableEntry n b h K s → ℕ)
    (ownedGroups : Code) : Code := .block (signedInputPrefix id ownedGroups ++ [TypedBatch.entry])

/-- The typed initializer starts from exactly the state produced by the fragment,
supplement and sparse exterior writers. The split preserves every actual event. -/
theorem signedInputs_split {w n b h K s : ℕ} (id : TableEntry n b h K s → ℕ) (ownedGroups : Code)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {bank mem es z mz} :
    Runs pub mac (signedInputs id ownedGroups) bank mem es z mz ↔
      Runs pub mac (.seq (.block (signedInputPrefix id ownedGroups)) TypedBatch.entry) bank mem es z mz :=
  Runs.block_append_iff (a := signedInputPrefix id ownedGroups) (b := [TypedBatch.entry])
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)

/-- After the private calls, derive the actual cube position IDs, append
those increments, align the counters at a length-only address, allocate
the counter arrays, materialize all occurrences
and initialize the fresh counters. `evaluate` next runs the fixed tally
aggregation and invokes the matrix entry reader on team zero. -/
def signedOccurrences : Code := .block [
  DiagonalTallyPacketEmit.producePacketIDs, DiagonalTallyCubeSuffix.appendCubeOperands,
  DiagonalTallyRAM.alignTallies, DiagonalTallyRAM.allocateTallies, DiagonalTallyRAM.prepareTallies]

/-- Assemble the signed evaluator from its fixed cube format and the code
scanning assigned packet and singleton blocks on each owned group. -/
noncomputable def signedAssembly {n b h K s : ℕ} (id : TableEntry n b h K s → ℕ)
    (ownedGroups : Code) : Code :=
  assemble ExtendedFrame.install epochPlacement (scheduleGroups n (selectorWidth n K h))
    (signedInputs id ownedGroups) signedOccurrences

theorem header_returns (n bits : ℕ) : (CubeHeaderInstall.install n bits).withoutAccept = true := by
  have rep (op : VPVNP.BurstRAM.PrivateRAM.BinaryOp) (x y : Reg) (k : ℕ) :
      (CubeHeaderInstall.repeatOp op x y k).withoutAccept = true := by
    induction k <;> simp [CubeHeaderInstall.repeatOp,Code.withoutAccept, *]
  simp only [CubeHeaderInstall.install,CubeHeaderInstall.volumeCode,Code.withoutAccept,
    rep,show CubeHeaderInstall.setup.withoutAccept = true by decide,
    show HeaderInstall.width.withoutAccept = true by decide,
    show CubeHeaderInstall.nextWidth.withoutAccept = true by decide,
    show (Packing.Directory.ISA.pushWords CubeHeaderInstall.columns).withoutAccept = true by decide,Bool.and_self]

/-- The entire schedule returns to its caller on each admitted group table. -/
theorem scheduleGroups_returns (n bits : ℕ) : (scheduleGroups n bits).withoutAccept=true := by
  simp only [scheduleGroups,Code.block,Code.withoutAccept,header_returns,
    show LabelIndex.directoryProgram.withoutAccept=true by decide,
    show NativeIntervals.prepare.withoutAccept=true by decide,show CubePowers.install.withoutAccept=true by decide,
    show HeaderDecode.program.withoutAccept=true by decide,show CubeLengths.minimum.withoutAccept=true by decide,
    show GroupWeights.checkedSchedule.withoutAccept=true by decide,show CellBanks.install.withoutAccept=true by decide,
    show PairDirectory.directory.withoutAccept=true by decide,show Transmission.DataWriter.program.withoutAccept=true by decide,
    show SharedRows.program.withoutAccept=true by decide,Bool.and_self]

/-- The compact cell inputs and their reported counts are prepared before private dispatch. -/
theorem signedInputs_returns {n b h K s : ℕ} (id : TableEntry n b h K s → ℕ) {ownedGroups : Code}
  (hg : ownedGroups.withoutAccept = true) : (signedInputs id ownedGroups).withoutAccept=true := by
  simp only [signedInputs,signedInputPrefix,List.cons_append,List.nil_append,Code.block,Code.withoutAccept,(CubeConstants.install_unsigned id).2,hg,
    show Packing.BundleDirectory.program.withoutAccept=true by decide,
    show DiagonalTallyCellReports.prepareCellReports.withoutAccept=true by decide,
    show Padding.verify.withoutAccept=true by decide,show HostScatter.program.withoutAccept=true by decide,
    show CellControlRows.program.withoutAccept=true by decide,show TypedTaskBuilder.program.withoutAccept=true by decide,
    show CellPacket.Supplement.Batch.entry.withoutAccept=true by decide,show TypedBatch.entry.withoutAccept=true by decide,
    show FragmentRows.program.withoutAccept=true by decide,show FragmentBucket.program.withoutAccept=true by decide,
    show SparseExterior.prepare.withoutAccept=true by decide,
    Bool.and_self]

/-- The native table accepts at its final instruction exactly when all the
linked scans return normally on the actual memory and choice tape. -/
theorem signedAssembly_execute_iff {w n b h K s : ℕ} (id : TableEntry n b h K s → ℕ)
    {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {ownedGroups : Code}
    (hg : ownedGroups.withoutAccept=true) {bank : Bank w} {m bits es} :
    let c := signedAssembly id ownedGroups
    TeamRAM.execute (c.program.fetch pub macros) ⟨0,bank⟩ m bits = some es ↔
      (∃ t mt, Runs pub macros c bank m es t mt) ∧ es.map TeamRAM.Event.choices = bits := by
  exact execute_iff (by decide) (by decide) (scheduleGroups_returns ..) (signedInputs_returns id hg) (by decide)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedProgram
section
/-! # The fixed signed team program of Sections 8 and 11 -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA


private theorem mode_program_returns (xs : List Mode) : (program xs).withoutAccept = true := by
  have hc (a : Mode) : a.code.withoutAccept=true := by cases a <;> rfl
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [program,Code.withoutAccept,hc,ih,Bool.and_self]

private theorem scan_returns (key : Reg) (advance : Code) (ha : advance.withoutAccept=true)
    {k : ℕ} (branches : Fin k → Code) (hb : ∀ j,(branches j).withoutAccept=true) :
    (scan key advance branches).withoutAccept=true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [scan,Code.withoutAccept,hb,ha,ih (branches ∘ Fin.succ) (fun j ↦ hb j.succ),Bool.and_self]

private theorem lookup_returns (idx : Indexing) {k : ℕ} (branches : Fin k → Code)
    (hb : ∀ j,(branches j).withoutAccept=true) : (Indexing.lookup idx branches).withoutAccept=true := by
  have ha : (Indexing.advance idx).withoutAccept=true := by cases idx <;> rfl
  simp only [Indexing.lookup,Code.withoutAccept,scan_returns _ _ ha _ hb,Bool.and_self]

/-- Every compiled packet layout and the full selector dispatch return to the
enclosing group scan, including the final selector comparison. -/
theorem ownedPacket_returns (n b h K s : ℕ) : (ownedPacket n b h K s).withoutAccept=true := by
  have dp : (scatterPacket n b h K s).withoutAccept=true := by
    unfold scatterPacket dispatch
    apply lookup_returns
    intro k
    apply lookup_returns
    intro i
    simp only [ownerCode,Code.withoutAccept,mode_program_returns,Bool.and_self]
  simp only [ownedPacket,ownedPrefix,copySelectors,Code.withoutAccept,dp,mode_program_returns,
    show startPacket.withoutAccept=true by decide,show decodeOwner.withoutAccept=true by decide,Bool.and_self]

end Cube.Scatter

namespace Cube.TeamRows

open RoutingISA BorderVNP.Cube.Scatter


/-- The complete two-sided traversal contains only returning or rejecting
instructions, regardless of the dimension and the fixed finite cube tables. -/
theorem ownedGroups_returns (n b h K s : ℕ) : (ownedGroups n b h K s).withoutAccept=true := by
  have pf (k : ℕ) : (Owned.packetFilter k).withoutAccept=true := by
    induction k with
    | zero => rfl
    | succ k ih => change (true && ((Owned.packetFilter k).withoutAccept && true))=true; rw [ih]; rfl
  have sf (k : ℕ) : (OAI.Computability.BorderVNP.RoutingISA.Owned.singleTail k).withoutAccept=true := by
    induction k with
    | zero => rfl
    | succ k ih => change (true && (true && (OAI.Computability.BorderVNP.RoutingISA.Owned.singleTail k).withoutAccept))=true; rw [ih]; rfl
  have pc : (Owned.packetCandidate n).withoutAccept=true := by
    change (true && (Owned.packetFilter n).withoutAccept) = true
    rw [pf]; rfl
  have sc : (Owned.singleCandidate n).withoutAccept=true := by
    change (true && (true && (OAI.Computability.BorderVNP.RoutingISA.Owned.singleTail n).withoutAccept)) = true
    rw [sf]; rfl
  have lit (x : ℕ) : (Constants.literal (Constants.digits x)).withoutAccept=true :=
    (Constants.literal_unsigned _).2
  have pa : (OwnedRowSetup.parameters n b h K s).withoutAccept=true := by
    simp only [OwnedRowSetup.parameters,Code.block,Code.withoutAccept,lit,Bool.and_self]
  have ph (x : ℕ) : (LocalRow.pushLiteral x).withoutAccept=true := by
    simp only [LocalRow.pushLiteral,Code.withoutAccept,lit,show (LocalRow.push 58).withoutAccept=true by decide,Bool.and_self]
  simp only [ownedGroups,startVertices,finishVertices,scan,body,select,strictRole,diagonalRole,
    OwnedStages.strictSide,OwnedStages.diagonalSide,OwnedStages.strictScatter,OwnedStages.packetStage,
    OwnedStages.doubleStage,OwnedStages.singleStage,OwnedRowSetup.packet,OwnedVertex.vertexRow,
    Owned.rowLoop,LocalRow.strictChecked,LocalRow.diagonalChecked,LocalRow.setup,LocalRow.prime,LocalRow.metadata,
    DeclaredRow.strict,SingleTally.oriented,SingleTally.row,Code.block,Code.withoutAccept,pc,sc,pa,
    ownedPacket_returns,ph,Bool.and_self,Bool.and_true,Bool.true_and]
  rfl

end Cube.TeamRows

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally

/-- One fixed native signed team program for the given finite cube identity.
All tables depending on the input length are initialized from the ordinary
literal and broadcast streams or computed by its linked word instructions. -/
noncomputable def signedProgram {n b h K s : ℕ} (id : TableEntry n b h K s → ℕ) : Code :=
  signedAssembly id (TeamRows.ownedGroups n b h K s)

/-- Acceptance by the actual fetched word program is equivalent to a
normal return of the complete signed evaluator on the exact choice tape. -/
theorem signedProgram_execute_iff {w n b h K s : ℕ} (id : TableEntry n b h K s → ℕ)
    {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {bank : Bank w} {m bits es} :
    TeamRAM.execute ((signedProgram id).program.fetch pub macros) ⟨0,bank⟩ m bits = some es ↔
      (∃ t mt, Runs pub macros (signedProgram id) bank m es t mt) ∧ es.map TeamRAM.Event.choices=bits :=
  signedAssembly_execute_iff id (TeamRows.ownedGroups_returns ..)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeSignedTags
section
/-! # The actual evaluation body and its ordinary memory probes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open BorderVNP.Cube BorderVNP.Cube.Tally VPVNP.BurstRAM

/-- The genuine residue-evaluation branch inside the fixed signed processor program. -/
noncomputable def signedBody {n b h K s : ℕ} (id : TableEntry n b h K s → ℕ) : Code :=
  evaluate epochPlacement (scheduleGroups n (selectorWidth n K h))
    (signedInputs id (TeamRows.ownedGroups n b h K s)) signedOccurrences

/-- The three startup fragments, broadcast and tag selection contain exactly the signed body. -/
theorem withStartup_signedBody {n b h K s : ℕ} (id : TableEntry n b h K s → ℕ) :
    withStartup (signedBody id) = signedProgram id := rfl

/-- Acceptance occurs at the end of the whole fixed evaluation body. -/
theorem signedBody_withoutAccept {n b h K s : ℕ} (id : TableEntry n b h K s → ℕ) :
    (signedBody id).withoutAccept = true := by
  have input := signedInputs_returns id (TeamRows.ownedGroups_returns n b h K s)
  simp only [signedBody,evaluate,Code.block,Code.withoutAccept,scheduleGroups_returns,input,
    show preparePins.withoutAccept = true by decide,show epochPlacement.withoutAccept = true by decide,
    show Packing.Directory.ISA.program.withoutAccept = true by decide,show route.withoutAccept = true by decide,
    show callOwnedCells.withoutAccept = true by decide,show signedOccurrences.withoutAccept = true by decide,
    show DiagonalTallyRAM.complete.withoutAccept = true by decide,show leadEntry.withoutAccept = true by decide,
    Bool.and_self]

/-- Every reported cube ID, materialization, counter initialization and occurrence scan is deterministic. -/
theorem signedOccurrences_deterministic : signedOccurrences.deterministic = true := by decide

private theorem header_native (n bits : ℕ) : (CubeHeaderInstall.install n bits).nativeOnly = true := by
  have rep (op : PrivateRAM.BinaryOp) (x y : Reg) (k : ℕ) :
      (CubeHeaderInstall.repeatOp op x y k).nativeOnly = true := by
    induction k <;> simp [CubeHeaderInstall.repeatOp,Code.nativeOnly, *]
  simp only [CubeHeaderInstall.install,CubeHeaderInstall.volumeCode,Code.nativeOnly,rep,
    show CubeHeaderInstall.setup.nativeOnly=true by decide,show HeaderInstall.width.nativeOnly=true by decide,
    show CubeHeaderInstall.nextWidth.nativeOnly=true by decide,
    show (Packing.Directory.ISA.pushWords CubeHeaderInstall.columns).nativeOnly=true by decide,Bool.and_self]

theorem groups_native (n bits : ℕ) : (scheduleGroups n bits).nativeOnly = true := by
  simp only [scheduleGroups,Code.block,Code.nativeOnly,header_native,
    show LabelIndex.directoryProgram.nativeOnly = true by decide,show NativeIntervals.prepare.nativeOnly=true by decide,
    show CubePowers.install.nativeOnly=true by decide,show HeaderDecode.program.nativeOnly=true by decide,
    show CubeLengths.minimum.nativeOnly=true by decide,show GroupWeights.checkedSchedule.nativeOnly=true by decide,
    show CellBanks.install.nativeOnly=true by decide,show PairDirectory.directory.nativeOnly=true by decide,
    show Transmission.DataWriter.program.nativeOnly=true by decide,show SharedRows.program.nativeOnly=true by decide,
    Bool.and_self]

theorem owned_native (n b h K s : ℕ) : (TeamRows.ownedGroups n b h K s).nativeOnly = true := by
  have strict := (LocalRow.strictChecked n b h K s).nativeOnly_of_unsigned (LocalRow.strictChecked_unsigned ..)
  have diag := (LocalRow.diagonalChecked n b h K s).nativeOnly_of_unsigned (LocalRow.diagonalChecked_unsigned ..)
  simp only [TeamRows.ownedGroups,TeamRows.scan,TeamRows.body,TeamRows.select,TeamRows.strictRole,TeamRows.diagonalRole,
    Code.block,Code.nativeOnly,OwnedStages.strictSide_nativeOnly,OwnedStages.diagonalSide,OwnedStages.singleStage_nativeOnly,
    strict,diag,Bool.and_self,Bool.true_and]
  rfl

/-- All preparations, even the binary selector and routing guesses, use no private bursts.
The only such bursts in the signed evaluator occur in the subsequent cell dispatcher. -/
theorem signedPrepare_nativeOnly {n b h K s : ℕ} (id : TableEntry n b h K s → ℕ) :
    (prepareExpansion epochPlacement (scheduleGroups n (selectorWidth n K h))
      (signedInputs id (TeamRows.ownedGroups n b h K s))).nativeOnly = true := by
  have constants := (CubeConstants.install id).nativeOnly_of_unsigned (CubeConstants.install_unsigned id).1
  simp only [prepareExpansion,signedInputs,signedInputPrefix,List.cons_append,List.nil_append,Code.block,Code.nativeOnly,groups_native,constants,owned_native,
    show epochPlacement.nativeOnly = true by decide,show Packing.Directory.ISA.program.nativeOnly=true by decide,
    show route.nativeOnly=true by decide,show Padding.verify.nativeOnly=true by decide,
    show HostScatter.program.nativeOnly=true by decide,show Packing.BundleDirectory.program.nativeOnly=true by decide,
    show CellControlRows.program.nativeOnly=true by decide,show DiagonalTallyCellReports.prepareCellReports.nativeOnly=true by decide,
    show FragmentRows.program.nativeOnly=true by decide,show FragmentBucket.program.nativeOnly=true by decide,
    show TypedTaskBuilder.program.nativeOnly=true by decide,show CellPacket.Supplement.Batch.entry.nativeOnly=true by decide,
    show SparseExterior.prepare.nativeOnly=true by decide,
    show TypedBatch.entry.nativeOnly=true by decide,Bool.and_self]

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeSignedWindow
section
/-! # The residual clock of the actual signed evaluator

Preparation, the physical cell directory, tally completion and the matrix reader
are charged on their own returned traces. Their finite enumerations therefore retain
the real private spellings after the startup and common-tag ticks have been spent.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CellDispatch CompactMachine CellMacro.Generator
open BorderVNP.Cube BorderVNP.Cube.Tally
open scoped BigOperators Classical
variable {w dim box lanes selectors symbols : ℕ}
variable (id : TableEntry dim box lanes selectors symbols → ℕ)
variable (pub : Arg → Word w) (routines : TeamOpcode.Macros w 8) (gen : Fragment IO) (n : ℕ)
variable (s : Bank w) (m : Memory w)
local notation "mac" => install gen n routines
local notation "groups" => scheduleGroups dim (selectorWidth dim selectors lanes)
local notation "args" => signedInputs id (TeamRows.ownedGroups dim box lanes selectors symbols)
local notation "prepare" => prepareExpansion epochPlacement groups args
local notation "expand" => expansionBody epochPlacement groups args signedOccurrences
local notation "finish" => finishExpansion signedOccurrences
variable {k : ℕ} (pins : (Fin k → Bool) ≃ Pins.Return pub (install gen n routines) s m)
/-- Returning public and private-input preparation for one actual guessed column. -/
abbrev SignedPreps (b : Fin k → Bool) := Returns prepare pub mac (pins b).val.2.1 (pins b).val.2.2
local notation "preps" => SignedPreps id pub routines gen n s m pins
/-- Returning preparation, owned private cells and checked tally for one guessed column. -/
abbrev SignedExpansions (b : Fin k → Bool) := Returns expand pub mac (pins b).val.2.1 (pins b).val.2.2
local notation "expansions" => SignedExpansions id pub routines gen n s m pins

/-- Actual tick charges needed by the public preparation, the native cell calls, the occurrence
scan and the final reader. The cell charge is determined by its physical directory. -/
structure SignedStageWindow (used limit : ℕ) where
  /-- The physical allowance for all post-cell occurrence and tally scans. -/
  tallyTicks : ℕ
  /-- The physical allowance for the final team's reader, including its guard. -/
  readerTicks : ℕ
  /-- Startup and all ordinary and private phases fit the available logical clock. -/
  fitted : ∀ b (p : preps b), used+traceCost (pins b).val.1+traceCost p.val.1+
    privateDirectoryTicks pub p.val.2.2+tallyTicks+readerTicks ≤ limit
  /-- Charge of a returning actual tally stage on a true post-call image. -/
  tally : ∀ b (p : preps b) (c : Returns callOwnedCells pub mac p.val.2.1 p.val.2.2)
    (t : Returns finish pub mac c.val.2.1 c.val.2.2), traceCost t.val.1 ≤ tallyTicks
  /-- Charge of a returning actual lead/nonlead reader after the true expansion. -/
  reader : ∀ b (x : expansions b) (y : Returns leadEntry pub mac x.val.2.1 x.val.2.2),
    traceCost y.val.1 ≤ readerTicks

variable {used limit : ℕ} (A : SignedStageWindow id pub routines gen n s m pins used limit)

include A in
/-- The finite enumeration of true preparing prefixes includes those whose later checks reject. -/
theorem SignedStageWindow.preparationFinite (b : Fin k → Bool) : Finite (preps b) := by
  apply finiteReturns_of_within _ _ _ _ _ limit 0 1
  intro z
  have cost := A.fitted b z
  exact (z.property.nativeOnly_limits (signedPrepare_nativeOnly id)).mono (by omega) le_rfl le_rfl

/-- At the actual residual clock the signed evaluation program factors into the independently
guessed column, genuine packed owned cells and the checked residue reader. The bounded sum
itself supplies the finite indexing, without a global termination hypothesis on the program. -/
theorem signedBody_bounded_product (hn : 1 ≤ n) (burst : ℕ) (cap : TeamScales.width n (1/2) ≤ burst)
    (hf : (pub 0).val+15 < 2^w) (room : ∀ b (p : preps b), let f := Frame.ofMemory pub p.val.2.2
      f.base+3*f.count ≤ 2^w)
    (C : ∀ b (p : preps b), GeneratedCells gen n pub p.val.2.2) :
    let (b : Fin k → Bool) := @Fintype.ofFinite (preps b) (A.preparationFinite id pub routines gen n s m pins b)
    boundedValue (signedBody id) pub mac s m (limit-used) burst (n^25) =
      ∑ b : Fin k → Bool, ∑ p : preps b, pathWeight p.val.1 *
        ((C b p).product * tallyValue pub mac (cellBank pub mac p.val.2.1 p.val.2.2) p.val.2.2
          signedOccurrences signedOccurrences_deterministic) := by
  let (b : Fin k → Bool) := @Fintype.ofFinite (preps b) (A.preparationFinite id pub routines gen n s m pins b)
  have calls b (p : preps b) : Finite (Returns callOwnedCells pub mac p.val.2.1 p.val.2.2) :=
    Finite.of_equiv _ (cellHistoriesEquiv pub mac _ _ (mem_choices gen n routines) hf (room b p)).symm
  have tail b (p : preps b) (c : Returns callOwnedCells pub mac p.val.2.1 p.val.2.2) :
      Finite (Returns finish pub mac c.val.2.1 c.val.2.2) :=
    finiteReturns_of_within _ _ _ _ _ A.tallyTicks 0 1 fun z =>
      (z.property.nativeOnly_limits (by decide)).mono (A.tally b p c z) le_rfl le_rfl
  let (b : Fin k → Bool) := @Fintype.ofFinite (expansions b)
    (Finite.of_equiv _ (expansionReturnEquiv pub mac _ _ epochPlacement groups args signedOccurrences))
  let (b : Fin k → Bool) (x : expansions b) := @Fintype.ofFinite (Returns leadEntry pub mac x.val.2.1 x.val.2.2)
    (finiteReturns_of_within _ _ _ _ _ A.readerTicks 0 1 fun z =>
      (z.property.nativeOnly_limits (by decide)).mono (A.reader b x z) le_rfl le_rfl)
  let e := evaluateReturnEquiv pub mac epochPlacement groups args signedOccurrences s m pins
  let : Fintype (Returns (evaluate epochPlacement groups args signedOccurrences) pub mac s m) := Fintype.ofEquiv _ e
  have clock : 1 ≤ n^25 := Nat.one_le_pow _ _ hn
  have budget (z : Returns (signedBody id) pub mac s m) : Within (limit-used) burst (n^25) z.val.1 := by
    obtain ⟨⟨b,x,y⟩,rfl⟩ := e.surjective z
    change Within _ _ _ ((pins b).val.1 ++ (x.val.1 ++ y.val.1))
    have yr := (y.property.nativeOnly_limits (by decide)).mono (A.reader b x y) (Nat.zero_le burst) clock
    obtain ⟨⟨p,c,z⟩,rfl⟩ := (expansionReturnEquiv pub mac (pins b).val.2.1 (pins b).val.2.2
      epochPlacement groups args signedOccurrences).surjective x
    have pr := (p.property.nativeOnly_limits (signedPrepare_nativeOnly id)).mono le_rfl (Nat.zero_le burst) clock
    have cr := ((C b p).within routines hf (room b p) c).mono le_rfl cap le_rfl
    have zr := (z.property.nativeOnly_limits (by decide)).mono (A.tally b p c z) (Nat.zero_le burst) clock
    have pin := ((pins b).property.nativeOnly_limits (by decide)).mono le_rfl (Nat.zero_le burst) clock
    have fit := A.fitted b p
    exact (pin.append ((pr.append (cr.append zr)).append yr)).mono (by omega) le_rfl le_rfl
  exact (boundedValue_eq_sum (evaluate epochPlacement groups args signedOccurrences) pub mac s m (limit-used) burst (n^25) budget).trans (evaluate_packed_product pub routines s m gen n
    epochPlacement groups args signedOccurrences pins signedOccurrences_deterministic hf room C)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalJointPositiveProgram
section
/-! # Joint weighted preparations of the real positive signed evaluator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CellDispatch CompactMachine CellMacro.Generator BorderVNP.Cube

open scoped BigOperators Classical

variable {dim box lanes selectors symbols w : ℕ} (id : TableEntry dim box lanes selectors symbols → ℕ)
    (gen : Fragment IO) (n : ℕ)

/-- Concrete returning state after the packet boot on a team of the
positive branch, with the private-call and total budgets on that state. -/
structure PositiveTeam (w : ℕ) where
  /-- Public word registers fixed in the genuine processor header. -/
  pub : Arg → Word w
  /-- The fixed private routine table; slot zero executes the cell generator. -/
  routines : TeamOpcode.Macros w 8
  /-- Post-boot register file and the physically initialized shared memory. -/
  bank : Bank w
  /-- Shared memory at entry to the positive branch. -/
  memory : Memory w
  /-- Number of independent substituted bits on this team (zero off the lead team). -/
  guessWidth : ℕ
  /-- All and only genuine returns from the signed machine's pin preparation. -/
  pins : (Fin guessWidth → Bool) ≃ Pins.Return pub (install gen n routines) bank memory
  /-- Ticks already charged by the actual startup. -/
  used : ℕ
  /-- Initial native cutoff from the physical packet. -/
  limit : ℕ
  /-- Native burst allowance. -/
  burst : ℕ
  /-- Room for each actual bounded cell burst. -/
  burstFit : TeamScales.width n (1/2) ≤ burst
  /-- Addressability of the native cell-dispatch prefix. -/
  frameFit : (pub 0).val+15 < 2^w
  /-- Directory extent for every returning preparation. -/
  room : ∀ b (p : SignedPreps id pub routines gen n bank memory pins b),
    let f := Frame.ofMemory pub p.val.2.2
    f.base+3*f.count ≤ 2^w
  /-- Physically addressed sparse cell inputs and their genuine generator receipts. -/
  cells : ∀ b (p : SignedPreps id pub routines gen n bank memory pins b),
    GeneratedCells gen n pub p.val.2.2
  /-- Bounds for the actual preparation, private calls, deterministic tally and residue reader. -/
  window : SignedStageWindow id pub routines gen n bank memory pins used limit

namespace PositiveTeam

variable {id gen n} (S : PositiveTeam id gen n w)

/-- The substituted local pin guess and actual physical preparation return. -/
abbrev Prefix := Σ b : Fin S.guessWidth → Bool,
  SignedPreps id S.pub S.routines gen n S.bank S.memory S.pins b

/-- Finiteness follows from the charged public-stage runs, also on rejected
continuations, so the sum retains the whole true prefix domain. -/
noncomputable instance prefixFinite : Fintype S.Prefix := by
  letI (b : Fin S.guessWidth → Bool) := @Fintype.ofFinite _ (S.window.preparationFinite id S.pub S.routines
    gen n S.bank S.memory S.pins b)
  unfold Prefix
  infer_instance

/-- Memory produced by this actual prefix, including its materialized cell directory. -/
abbrev postMemory (p : S.Prefix) := p.2.val.2.2

/-- Genuine sparse private input contract for that preparation's own frame. -/
noncomputable abbrev generated (p : S.Prefix) := S.cells p.1 p.2

/-- Signed contribution of the exact native events preceding the private call. -/
def prefixWeight (p : S.Prefix) := pathWeight p.2.val.1

private theorem native_positive (c : Code) (native : c.nativeOnly = true) : c.positive = true := by
  induction c <;> simp_all [Code.nativeOnly,Code.positive,Bool.and_eq_true]

/-- The true preparation uses only ordinary bit choices and unsigned RAM
operations, so its entire chronological prefix contributes one. -/
theorem prefixWeight_one (p : S.Prefix) : S.prefixWeight p = 1 := by
  apply List.prod_eq_one
  intro v hv
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
  change TeamRAM.Sign.value a.sign = 1
  rw [(p.2.property.positive (native_positive _ (signedPrepare_nativeOnly id))) a ha]
  rfl

/-- Actual deterministic subtotal check followed by the lead-team matrix
entry count, or the other team's unit check. -/
noncomputable def readerWeight (p : S.Prefix) :=
  let mac := install gen n S.routines
  tallyValue S.pub mac (cellBank S.pub mac p.2.val.2.1 p.2.val.2.2) p.2.val.2.2
    signedOccurrences signedOccurrences_deterministic

/-- The bounded positive body factors through its actual local prefix,
independent owned cell calls and deterministic subtotal continuation. -/
theorem local_sum (hn : 1 ≤ n) :
    boundedValue (signedBody id) S.pub (install gen n S.routines) S.bank S.memory
      (S.limit-S.used) S.burst (n^25) =
      ∑ p : S.Prefix, S.prefixWeight p * ((S.generated p).product * S.readerWeight p) := by
  let (b : Fin S.guessWidth → Bool) := @Fintype.ofFinite _ (S.window.preparationFinite id S.pub S.routines
    gen n S.bank S.memory S.pins b)
  have source := signedBody_bounded_product id S.pub S.routines gen n S.bank S.memory S.pins S.window hn S.burst
    S.burstFit S.frameFit S.room S.cells
  refine source.trans ?_
  exact (Fintype.sum_sigma (fun p : S.Prefix => S.prefixWeight p * ((S.generated p).product * S.readerWeight p))).symm

end PositiveTeam

/-- Complete product on all agreeing positive-branch teams. The remaining
indices are true joint native prefixes and one independently guessed private
bit vector per actually owned cell. -/
theorem joint_positive_program {teams : ℕ} (hn : 1 ≤ n) (S : Fin teams → PositiveTeam id gen n w)
    (joint : ∀ a : (u : Fin teams) → (S u).Prefix,
      JoinedCells (fun u => (S u).pub) (fun u => (S u).postMemory) (fun u => (S u).generated) a) :
    (∏ u, boundedValue (signedBody id) (S u).pub (install gen n (S u).routines)
      (S u).bank (S u).memory ((S u).limit-(S u).used) (S u).burst (n^25)) =
      ∑ a : (u : Fin teams) → (S u).Prefix, ∑ z : (joint a).Private,
        (∏ u, (S u).prefixWeight (a u)) * (joint a).privateWeight z * (∏ u, (S u).readerWeight (a u)) := by
  refine (Finset.prod_congr rfl fun u _ => (S u).local_sum hn).trans ?_
  exact joint_private_sum (fun u => (S u).pub) (fun u => (S u).postMemory) (fun u => (S u).generated)
    (fun u => (S u).prefixWeight) (fun u => (S u).readerWeight) joint

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalJointAcceptedTerms
section
/-! # Accepting preparation and tally fibers of the genuine positive body -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CellDispatch CompactMachine CellMacro.Generator BorderVNP.Cube
open scoped BigOperators Classical

variable {dim box lanes selectors symbols w teams n : ℕ} {id : TableEntry dim box lanes selectors symbols → ℕ}
    {gen : Fragment IO} (S : Fin teams → PositiveTeam id gen n w)

/-- Whether the actual deterministic tally checks return on the prepared cell bank.
This condition precedes any lead-team field computation. -/
def PositiveTeam.tallyReturns (T : PositiveTeam id gen n w) (p : T.Prefix) : Prop :=
  Nonempty (Returns (finishExpansion signedOccurrences) T.pub (install gen n T.routines)
    (cellBank T.pub (install gen n T.routines) p.2.val.2.1 p.2.val.2.2) p.2.val.2.2)

/-- A rejected native tally has no continuation weight. -/
theorem PositiveTeam.readerWeight_reject (T : PositiveTeam id gen n w) (p : T.Prefix)
    (bad : ¬ T.tallyReturns p) : T.readerWeight p = 0 := by
  let mac := install gen n T.routines
  let bank := cellBank T.pub mac p.2.val.2.1 p.2.val.2.2
  let : IsEmpty (Returns (finishExpansion signedOccurrences) T.pub mac bank p.2.val.2.2) :=
    not_nonempty_iff.mp bad
  unfold PositiveTeam.readerWeight tallyValue
  exact Finset.sum_eq_zero fun x _ => isEmptyElim x

variable (joint : ∀ a : (u : Fin teams) → (S u).Prefix,
    JoinedCells (fun u => (S u).pub) (fun u => (S u).postMemory) (fun u => (S u).generated) a)

/-- A joint preparation and all physical private cell bits. Each prefix
already contains its actual local pin guess. -/
abbrev PositiveAssignment := (a : (u : Fin teams) → (S u).Prefix) × (joint a).Private

/-- The physical cell validations and each team's own completed native
subtotal checks are exactly the predicates defining this finite fiber. -/
def positivePass (a : PositiveAssignment S joint) : Prop :=
  (joint a.1).privateWeight a.2 ≠ 0 ∧ ∀ u, (S u).tallyReturns (a.1 u)

/-- The remaining local cell sign times the actual native residue continuation
on all teams. No reduction of the field value is needed to define acceptance. -/
noncomputable def positiveAssignmentWeight (a : PositiveAssignment S joint) : ℤ :=
  (joint a.1).privateWeight a.2 * ∏ u, (S u).readerWeight (a.1 u)

/-- The product of the bounded, agreeing evaluation bodies is the sum on
true passing native preparations and private cells. Real zero-valued residue
entries remain in the fiber. -/
theorem joint_accepted_sum (hn : 1 ≤ n) :
    (∏ u, boundedValue (signedBody id) (S u).pub (install gen n (S u).routines)
      (S u).bank (S u).memory ((S u).limit-(S u).used) (S u).burst (n^25)) =
      ∑ a : {a : PositiveAssignment S joint // positivePass S joint a}, positiveAssignmentWeight S joint a.val := by
  refine (joint_positive_program id gen n hn S joint).trans ?_
  simp only [PositiveTeam.prefixWeight_one,Finset.prod_const_one,one_mul]
  refine (Fintype.sum_sigma (fun a : PositiveAssignment S joint => positiveAssignmentWeight S joint a)).symm.trans ?_
  have no (a : {a : PositiveAssignment S joint // ¬ positivePass S joint a}) :
      positiveAssignmentWeight S joint a.val = 0 := by
    by_cases z : (joint a.val.1).privateWeight a.val.2 = 0
    · exact mul_eq_zero_of_left z _
    · have failure : ¬ ∀ u, (S u).tallyReturns (a.val.1 u) := fun h => a.property ⟨z,h⟩
      obtain ⟨u,hu⟩ := not_forall.mp failure
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ u) ((S u).readerWeight_reject _ hu))
  have h := Fintype.sum_subtype_add_sum_subtype (positivePass S joint) (positiveAssignmentWeight S joint)
  simpa only [no,Finset.sum_const_zero,add_zero] using h.symm

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeRootProduct
section
/-! # The positive common-tag branch on the actual physical signed processor input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM UniversalMachine RoutingISA RoutingISA.Pins RoutingISA.Evaluator RoutingISA.CompactMachine
open BorderVNP.Cube BorderVNP.Cube.Tally CellMacro.Generator
open scoped BigOperators Classical

variable {dim box lanes selectors symbols R r w a d : ℕ}
variable (physical : Program) (id : TableEntry dim box lanes selectors symbols → ℕ)
variable (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)

/-- On a common positive exterior tag, the fully initialized signed processor reduces at its
true remaining clock to the product of actual packed cell weights and the staged residue value.
The continuation has the copied common header, both live pin and reference banks, and all
81 extended words available for certifying its actual directory and phase charges. -/
theorem jointPacket_signed_productWith (link n e : ℕ) (fit : fitsWith physical 64 32 r w a R link n e)
    (u : Fin (R+1)) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (header dst ibase hbase starbase : ℕ) (pub : Arg → Word w) (s : Bank w) (A : AdviceLayout)
    (gen : Fragment IO) (limit burst : ℕ) (hn : 1 ≤ n) (cap : TeamScales.width n (1/2) ≤ burst) :
    let P := (signedProgram id).program
    let mac := TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let f := G.transferFrame u header dst
    let p := pack u
    let initial := processorMemory F w
    let value := nativeValue (processorMachine (signedProgram id) pub mac s F) limit burst (n^25)
    PacketFrame L f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val → ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffsetWith physical r 32 64 w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    readings initial (f.addr f.partner 0) ≠ 0 → jointBudget A.count w + f.readTicks+2 ≤ limit →
    f.Agrees (readings initial) → ∃ used b mb,
      used ≤ jointBudget A.count w + f.readTicks+2 ∧ F.ContainsInput mb ∧
      Frame L (readings pub) (readings mb) ∧
      (∀ j < header, readings mb (dst+j) = readings initial (f.addr f.partner j)) ∧
      (∃ booted, PacketFrame L f A p.entry.length w (readings pub) (readings booted) ∧
        (∀ i : Fin 81, booted ((pub 0).val+31+i.val) = p.extension i) ∧
        DiagonalTallyBits.WordsAt booted A.dst (p.entry.map wordBits) ∧
        (∀ i : Fin d, booted (starbase+i.val) = TeamTapeInputEmit.word w (p.reference i).toNat) ∧
        (∀ i : Fin 31, booted ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1))) ∧
        readings mb = f.copied (readings booted) f.header) ∧
      ∀ {k : ℕ} (pins : (Fin k → Bool) ≃ Pins.Return pub (install gen n mac) b mb)
        (window : SignedStageWindow id pub mac gen n b mb pins used limit),
        letI (i : Fin k → Bool) := @Fintype.ofFinite (SignedPreps id pub mac gen n b mb pins i)
          (window.preparationFinite id pub mac gen n b mb pins i)
        ∀ (C : ∀ i (prep : SignedPreps id pub mac gen n b mb pins i), GeneratedCells gen n pub prep.val.2.2),
        (pub 0).val+15 < 2^w →
        (∀ i (prep : SignedPreps id pub mac gen n b mb pins i), let frame := CellDispatch.Frame.ofMemory pub prep.val.2.2
          frame.base+3*frame.count ≤ 2^w) →
        value = ∑ i : Fin k → Bool, ∑ prep : SignedPreps id pub mac gen n b mb pins i,
          pathWeight prep.val.1 * ((C i prep).product * tallyValue pub (install gen n mac)
            (cellBank pub (install gen n mac) prep.val.2.1 prep.val.2.2) prep.val.2.2 signedOccurrences
            signedOccurrences_deterministic) := by
  intro P mac G L F f p initial value scalar physicalRoom advice extended offset count star tag time good
  have result := jointPacket_eval_valueCoreWith physical P S pack link n e fit u pin ext header dst ibase hbase starbase
    pub mac s A (signedBody id) (signedBody_withoutAccept id) limit burst (n^25) scalar physicalRoom advice
    extended offset count star tag time
  obtain ⟨used,b,mb,spent,input,frame,copy,boot,valueEq⟩ := result.2 good
  refine ⟨used,b,mb,spent,input,frame,copy,boot,?_⟩
  intro k pins window C hf room
  have macEq : mac = install gen n mac := siteLibrary_installed gen n
  apply valueEq.trans
  conv_lhs => arg 3; rw [macEq]
  exact signedBody_bounded_product id pub mac gen n b mb pins window hn burst cap hf room C

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalJoinedPrivateBank
section
/-! # The private bits and checked observations of the physically owned cells -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.JoinedCells

open VPVNP.BurstRAM TeamContraction CellDispatch CellMacro.Generator CellSparse
open scoped BigOperators Classical

variable {teams w n : ℕ} {gen : Fragment IO} {Prefix : Fin teams → Type}
    {pub : Fin teams → Arg → Word w} {mem : ∀ u, Prefix u → Memory w}
    {rows : ∀ u a, GeneratedCells gen n (pub u) (mem u a)} {pre : ∀ u, Prefix u}
    (J : JoinedCells pub mem rows pre)

/-- Identify the private bits of every issued native call with the actual
flat bank at the corresponding cell. The width includes both its internal
cables and the staged site words. -/
def bankEquiv {Cell : Type} (number : J.Cell ≃ Cell) (size : Cell → ℕ)
    (width : ∀ c, (J.cells c).privateWires = size (number c)) :
    J.Private ≃ ((c : Cell) → Fin (size c) → Bool) :=
  Equiv.piCongr number fun c => Equiv.arrowCongr (finCongr (width c)) (Equiv.refl Bool)

/-- Reading a transported bank digit gives the corresponding literal
private choice at its true cell and offset. -/
theorem bankEquiv_read {Cell : Type} (number : J.Cell ≃ Cell) (size : Cell → ℕ)
    (width : ∀ c, (J.cells c).privateWires = size (number c))
    (z : J.Private) (c : J.Cell) (i : Fin (J.cells c).privateWires) :
    J.bankEquiv number size width z (number c) (Fin.cast (width c) i) = z c i := by
  rw [bankEquiv,Equiv.piCongr_apply_apply]
  rfl

/-- The addressed physical word sequence presented to one signed sparse
checker, including the guessed private bank followed by the delivered
external data and its reported subtotals. -/
def bankAt (z : J.Private) (c : J.Cell) : ℕ → Bool :=
  lookup (List.ofFn (z c) ++ (J.cells c).external)

/-- Joint passing is exactly one successful guarded observation list
and truthful report for each actual cell. -/
theorem privateWeight_ne_zero_iff (free : ∀ c, (J.cells c).directory.SignFree) (z : J.Private) :
    J.privateWeight z ≠ 0 ↔ ∀ c, ∃ os, (J.cells c).directory.guardedObservations (J.bankAt z c) = some os ∧
      countsValid (J.bankAt z c) (J.cells c).directory.reportedCounts os := by
  unfold privateWeight
  rw [Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ,forall_const]
  apply forall_congr' fun c => ?_
  rw [(free c).weight_guarded]
  change (if _ then (1:ℤ) else 0) ≠ 0 ↔ _
  split_ifs with h <;> simp_all [bankAt]

/-- Every passing physical assignment has unit sign, regardless of the
field scalar identified by any one of its selected table positions. -/
theorem privateWeight_one (free : ∀ c, (J.cells c).directory.SignFree) (z : J.Private)
    (passed : J.privateWeight z ≠ 0) : J.privateWeight z = 1 := by
  have all := (J.privateWeight_ne_zero_iff free z).mp passed
  apply Finset.prod_eq_one
  intro c _
  exact ((free c).weight_guarded _).trans (ite_eq_left (all c))

end RoutingISA.Evaluator.JoinedCells

end BorderVNP
end Computability
end OAI
end
end
