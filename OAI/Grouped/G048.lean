module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Grouped.G037
public import OAI.Grouped.G012
public import OAI.Grouped.G027
public import OAI.Grouped.G042
public import OAI.Grouped.G039
public import OAI.Grouped.G036
public import OAI.Grouped.G040
public import OAI.Grouped.G032
public import OAI.Grouped.G010
public import OAI.Fused.B0312
public import OAI.Fused.W0019
public import OAI.Grouped.G035
public import OAI.Fused.B0324
public import OAI.Grouped.G041
public import OAI.Grouped.G033
public import OAI.Compact.P103
public import OAI.Grouped.G009
public import OAI.Grouped.G026
public import OAI.Grouped.G038
public import OAI.Fused.W0030
public import OAI.Grouped.G045
public import OAI.Compact.P002
public import OAI.Grouped.G008
public import OAI.Grouped.G029
public import OAI.Compact.P031
public import OAI.Grouped.G034
public import OAI.Fused.B0076x4
public import OAI.Grouped.G025
public import OAI.Grouped.G030
public import OAI.Grouped.G020
public import OAI.Grouped.G044
public import OAI.Fused.B0371x1b
public import Mathlib.Order.Preorder.Finite
public import OAI.Fused.W0038
public import OAI.Grouped.G001

@[expose] public section

-- CLEAN MODULE OAI.Compact.P095
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedHistorySubdivisionSites
section


/-! # All actual geometric site rows of the geodesically subdivided pack -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.PublicCapacity Shortening.PublicRelative Shortening.Catalog
open Crossing Cover Cover.AddressCircuit Epoch StackFrame RationalHitting
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {I : Type} [Fintype I] {q : ℕ} (enum : Fin q ≃ I) {L h : ℝ}

/-- A missing hop key denotes the original site. A present key identifies the
end of the preceding subdivision hop. -/
private noncomputable def template : Option (Hop I L h) → HyperbolicHost I
  | none => productOrigin I
  | some t => hopPosition t 1

set_option maxHeartbeats 1200000 in
/-- The entire next geometric site table comes from one shared lookup of the
source origins, followed by the finite move-template translation per reserved site.
Both the tile and the relative type are the canonical descriptors of the exact
placed pack used by the analytic shortening argument. -/
theorem subdivision_sites (hh : 0 < h) :
    let S := SiteRoutes.startingSites I L h
    let extra := ⌈L/h⌉₊
    ∃ C e : ℕ, ∀ (d : ℕ) (s : Shape) (w : ℕ) (fit : s.sites ≤ 2^w),
      ∃ f : Frame (Pins (allowedMoves I L) q (d+1) s.sites s.edges w)
        (Fin (s.subdivide extra).sites × (ProductSlots q (d+1) ⊕ ↥S)),
        f.size ≤ (endpoints q (d+1) s.sites s.edges w (allowedMoves I L) fit).size + 1 +
          (s.subdivide extra).sites*C*(d+2)^e ∧
        ∀ {D : ℕ} {P : Type} {K : Type*} [CommSemiring K] {bits : P → ℕ} (p : Pack D P bits K)
          (r : SiteRoutes p I d L) (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site) x,
          Ready enum p r row dummy x → ∀ v,
            (fun j => f.eval x ((row.siteRoutes r h).site v,j)) =
              quotientRow enum S d rfl ((r.initialPlacedPack hh).site v) := by
  intro S extra
  obtain ⟨U,u,points⟩ := translatedPoint_frames (M := Option (Hop I L h)) enum S
  let B : TimeBound := .const (Fintype.card (Option (Hop I L h))) + .const (90*q)*TimeBound.variable +
    .const U*TimeBound.variable^u
  obtain ⟨C,e,_,_,hb⟩ := B.growth
  refine ⟨C,e,?_⟩
  intro d s w fit
  let key := siteIndex s.sites s.edges extra
  obtain ⟨geo,hg,ev⟩ := points d template
  let geom (i : Fin (s.subdivide extra).sites) :=
    geo.subst (originFrame (w := w) (key.symm i))
  let endFrame := endpoints q (d+1) s.sites s.edges w (allowedMoves I L) fit
  obtain ⟨all,hs,he⟩ := exists_parallelFrames (out := fun _ : Fin (s.subdivide extra).sites => ProductSlots q (d+1) ⊕ ↥S) geom
  let f := (all.select fun ij : Fin (s.subdivide extra).sites × (ProductSlots q (d+1) ⊕ ↥S) => ⟨ij.1,ij.2⟩).subst endFrame
  refine ⟨f,?_,?_⟩
  · have hrow (i : Fin (s.subdivide extra).sites) : (geom i).size ≤ C*(d+2)^e := by
      have hw := originFrame_size (I := I) (q := q) (d := d) (w := w) (key.symm i)
      have hcard : Fintype.card (Option (Hop I L h) ⊕ ProductSlots q (d+1)) =
          Fintype.card (Option (Hop I L h)) + 90*q*(d+2) := by
        rw [Fintype.card_sum]; simp [ProductSlots,Slots,OAI.Computability.BorderVNP.Cover.AddressCircuit.width]; ring
      rw [hcard] at hw
      have h := hb (d+2) (by omega)
      simp only [B,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_pow,TimeBound.eval_variable,TimeBound.eval_const] at h
      simpa only [geom,Frame.subst_size] using (Nat.add_le_add hw hg).trans h
    have htotal := hs.trans (Nat.add_le_add_left (Finset.sum_le_sum (fun i _ => hrow i)) 1)
    simp only [f,Frame.subst_size,Frame.select_size]
    simpa [endFrame,Nat.mul_assoc,Nat.add_assoc] using Nat.add_le_add_left htotal endFrame.size
  · intro D P K _ bits p r row dummy x ready v
    have cell (i : Fin (s.subdivide extra).sites) (j : ProductSlots q (d+1) ⊕ ↥S) :
        f.eval x (i,j) = geo.eval ((originFrame (key.symm i)).eval (endFrame.eval x)) j := by
      simp only [f,Frame.subst_eval,Frame.select_eval,he,geom]
    rcases v with v | ⟨edge,j⟩
    · have hi : key.symm ((row.siteRoutes r h).site (.inl v)) = .inl (row.site v) := by
        have hk : (row.siteRoutes r h).site (.inl v) = key (.inl (row.site v)) := Fin.ext rfl
        exact (congrArg key.symm hk).trans (key.symm_apply_apply _)
      funext z
      rw [cell,hi,originFrame_old enum p r row dummy ready fit v]
      exact congrFun (ev none (r.origin v)) z
    · have ha : r.active edge := by
        by_contra hn
        have bound := j.isLt
        simp [SiteRoutes.routes,hn] at bound
      let j' : Fin extra := j.castLE (Rows.route_interior_le r h edge)
      have hi : key.symm ((row.siteRoutes r h).site (.inr ⟨edge,j⟩)) = .inr (row.edge edge,j') := by
        have hk : (row.siteRoutes r h).site (.inr ⟨edge,j⟩) = key (.inr (row.edge edge,j')) := Fin.ext rfl
        exact (congrArg key.symm hk).trans (key.symm_apply_apply _)
      let t : Hop I L h := (r.step edge ha,⟨j.val,r.hop_index ha j.castSucc⟩)
      funext z
      rw [cell,hi,originFrame_inner enum p r row dummy ready fit ha j']
      exact (congrFun (ev (some t) (r.origin (p.layout.src edge))) z).trans
        (congrArg (fun y => quotientRow enum S d rfl y z) (r.physical_equality ha j).symm)

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedHistorySubdivisionFrame
section


/-! # A complete public Boolean subdivision of the actual site-routed input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.PublicCapacity Shortening.PublicEndpoints Shortening.PublicRelative Shortening.PublicSegments
open Crossing Cover Cover.AddressCircuit Epoch Packing.Names
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

private def arrange {Y : Type*} {V E w : ℕ} :
    Fin E ⊕ Raw Y V E w w → (Fin V × Y) ⊕ (Fin E × CableBit w)
  | .inl i => .inr (i,.inl true)
  | .inr (.inl i) => .inr (i,.inl false)
  | .inr (.inr (.inl v)) => .inl v
  | .inr (.inr (.inr (i,b))) => .inr (i,.inr b)

/-- Chart and coordinate pins at the initial subdivision level. -/
noncomputable abbrev SiteFields (D q d : ℕ) (L h : ℝ) :=
  ProductSlots q (d+1) ⊕ ↥(SiteRoutes.startingSites (Cube D) L h)

variable {D q : ℕ} (enum : Fin q ≃ Cube D) {L h : ℝ}

set_option maxHeartbeats 1400000 in
/-- The first physical frame of a shortening epoch reconstructs the true equality
subdivision, including every live and padded endpoint, every cable width, the charge
mask, all finite relative chart labels and the modular coordinates of each site. -/
theorem subdivision_frame (hh : 0 < h) :
    ∃ C e : ℕ, ∀ (d : ℕ) (s : Shape) (w : ℕ), (s.subdivide ⌈L/h⌉₊).sites ≤ 2^w →
      ∃ f : Frame (Pins (allowedMoves (Cube D) L) q (d+1) s.sites s.edges w)
          (Fin (s.subdivide ⌈L/h⌉₊).edges ⊕ Raw (SiteFields D q d L h) (s.subdivide ⌈L/h⌉₊).sites (s.subdivide ⌈L/h⌉₊).edges w w),
        f.size ≤ 300*(s.sites+2*s.edges+1)*(Nat.clog 2 (s.sites+2*s.edges)+w+Fintype.card (ProductSlots q (d+1))+1)^3 +
          1 + (s.subdivide ⌈L/h⌉₊).sites*C*(d+2)^e + (s.subdivide ⌈L/h⌉₊).edges*(2+3*w)*8 ∧
        ∀ {P : Type} {K : Type*} [CommSemiring K] {bits : P → ℕ} (p : Pack D P bits K)
          (r : SiteRoutes p (Cube D) d L) (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site) (x : Pins (allowedMoves (Cube D) L) q (d+1) s.sites s.edges w → Bool),
          Ready enum p r row dummy x →
          let init := r.initialPlacedPack hh
          let placed := row.siteRoutes r h
          SegmentReady (SiteRoutes.startingSites (Cube D) L h) init.pack.layout placed.site placed.edge (stripeDummy p r row dummy) init.site
            (segmentField enum (SiteRoutes.startingSites (Cube D) L h) (lev := d) rfl) init.charged (f.eval x ∘ Sum.inr) ∧
          ∀ i, f.eval x (.inl i) = true ↔ i ∈ Set.range placed.edge := by
  let S := SiteRoutes.startingSites (Cube D) L h
  let extra := ⌈L/h⌉₊
  obtain ⟨C,e,sites⟩ := subdivision_sites (L := L) enum hh
  refine ⟨C,e,?_⟩
  intro d s w fit
  let next := s.subdivide extra
  let B := SiteFields D q d L h
  let move := allowedMoves (Cube D) L
  have hf : s.sites ≤ 2^w := (Nat.le_add_right s.sites (extra*s.edges)).trans fit
  obtain ⟨sf,hs,ev⟩ := sites d s w hf
  let cf := cableFrame move q (d+1) s.sites s.edges w extra
  let f := (parallelFrame sf cf).select (arrange (Y := B))
  refine ⟨f,?_,?_⟩
  · have hj := endpoints_size q (d+1) s.sites s.edges w move hf
    have hc := cableFrame_size move q (d+1) s.sites s.edges w extra
    have sz : f.size = sf.size + cf.size := by simp [f]
    exact sz.le.trans (Nat.add_le_add (hs.trans (Nat.add_le_add_right (Nat.add_le_add_right hj 1) _)) hc)
  · intro P K _ bits p r row dummy x ready init placed
    have flag (i : Fin next.edges) (side : Bool) :
        f.eval x (if side then .inl i else .inr (.inl i)) = cf.eval x (i,.inl side) := by
      cases side <;> simp [f,arrange]
    have col (i : Fin next.edges) (b : Fin w ⊕ Bool × Fin w) :
        f.eval x (.inr (.inr (.inr (i,b)))) = cf.eval x (i,.inr b) := by simp [f,arrange]
    have addr (i : Fin next.edges) (side : Bool) :
        address ((f.eval x ∘ Sum.inr) ∘ Sum.inr) i side =
          ParseBatchSort.value (fun b => cf.eval x (i,.inr (.inr (side,b)))) :=
      congrArg ParseBatchSort.value (funext fun b => col i (.inr (side,b)))
    have wt (i : Fin next.edges) :
        ParseBatchSort.value (fun b => f.eval x (.inr (.inr (.inr (i,.inl b))))) =
          ParseBatchSort.value (fun b => cf.eval x (i,.inr (.inl b))) :=
      congrArg ParseBatchSort.value (funext fun b => col i (.inl b))
    have site (i : Fin next.sites) (b : B) : f.eval x (.inr (.inr (.inl (i,b)))) = sf.eval x (i,b) := by
      simp [f,arrange]
    constructor
    · refine ⟨r.initial_site_catalog hh,?_,?_,?_,?_⟩
      · apply represents_of_rows
        · rintro ⟨a,j⟩
          let t := j.castLE (Nat.succ_le_succ (Rows.route_interior_le r h a))
          have hi : placed.edge ⟨a,j⟩ = edgeIndex s.edges extra (row.edge a,t) := live_edgeIndex p r row a j
          constructor
          · intro side
            apply (addr (placed.edge ⟨a,j⟩) side).trans
            have hcol := cableFrame_pointer x (row.edge a) t side
            rw [ready.active a] at hcol
            exact (congrArg (fun i => ParseBatchSort.value (fun b => cf.eval x (i,.inr (.inr (side,b))))) hi).trans
              (hcol.trans (physical_pointer enum p r row dummy ready fit a j side))
          · exact (wt (placed.edge ⟨a,j⟩)).trans (live_width enum p r row dummy ready a j)
        · intro i missing
          obtain ⟨⟨u,j⟩,rfl⟩ := (edgeIndex s.edges extra).surjective i
          have hempty := empty_stripe enum p r row dummy ready u j missing
          exact ⟨fun side => (addr _ side).trans (hempty.1 side),(wt _).trans hempty.2.1⟩
      · intro v j
        apply (site (placed.site v) (segmentField enum S rfl j)).trans
        exact (congrFun (ev p r row dummy x ready v) _).trans
          (congrFun (quotientRow_siteBits enum S rfl (init.site v) (r.initial_site_catalog hh v)) j)
      · rintro ⟨a,j⟩
        have hg := cableFrame_charge x (row.edge a) (j.castLE (Nat.succ_le_succ (Rows.route_interior_le r h a)))
        exact (flag (placed.edge ⟨a,j⟩) false).trans
          ((congrArg (fun z => cf.eval x (z,.inl false)) (live_edgeIndex p r row a j)).trans (hg.trans (ready.active a)))
      · intro i missing
        obtain ⟨⟨u,j⟩,rfl⟩ := (edgeIndex s.edges extra).surjective i
        exact (flag _ false).trans (empty_stripe enum p r row dummy ready u j missing).2.2
    · intro i
      obtain ⟨⟨u,j⟩,rfl⟩ := (edgeIndex s.edges extra).surjective i
      exact (Iff.of_eq (congrArg (· = true) (flag (edgeIndex s.edges extra (u,j)) true))).trans
        (stripe_present enum p r row dummy ready u j)

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.W0025a
section


-- SOURCE OAI.Computability.BorderVNP.PackedHistorySubdivisionBatch
section
/-! # Subdivided child directories at the input of a normalized epoch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.PublicCapacity Shortening.PublicRelative Shortening.PublicSegments
open Crossing Cover Cover.AddressCircuit Epoch Epoch.Round Packing Normalized
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D q : ℕ} (enum : Fin q ≃ Cube D) {L h : ℝ}

/-- The actual directory which the first checked stage reads at an epoch boundary. -/
noncomputable def initialDirectory {d : ℕ} {P : Type} {K : Type*} [CommSemiring K] {bits : P → ℕ}
    (p : Pack D P bits K) (r : SiteRoutes p (Cube D) d L) {s : Shape}
    (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site) (hh : 0<h) :
    Directory (r.initialPlacedPack hh) (s.subdivide ⌈L/h⌉₊).sites (s.subdivide ⌈L/h⌉₊).edges :=
  ⟨(row.siteRoutes r h).site,(row.siteRoutes r h).edge,stripeDummy p r row dummy⟩

/-- A static epoch input runs one copy of the concrete site-route subdivision for each child.
Every measured physical child supplies the exact charged/present directory expected by the
normalized shortening kernel. -/
theorem subdivision_batch (hh : 0<h) :
    ∃ C e : ℕ, ∀ (d copies : ℕ) (s : Shape) (w : ℕ), (s.subdivide ⌈L/h⌉₊).sites ≤ 2^w →
      ∃ f : Frame (Fin copies × Pins (allowedMoves (Cube D) L) q (d+1) s.sites s.edges w)
          (Fin copies × (Fin (s.subdivide ⌈L/h⌉₊).edges ⊕
            Raw (SiteFields D q d L h) (s.subdivide ⌈L/h⌉₊).sites (s.subdivide ⌈L/h⌉₊).edges w w)),
        f.size ≤ 1 + copies*(300*(s.sites+2*s.edges+1)*
          (Nat.clog 2 (s.sites+2*s.edges)+w+Fintype.card (ProductSlots q (d+1))+1)^3 +
          1 + (s.subdivide ⌈L/h⌉₊).sites*C*(d+2)^e + (s.subdivide ⌈L/h⌉₊).edges*(2+3*w)*8) ∧
        ∀ {P : Type} {K : Type*} [CommSemiring K] {bits : P → ℕ} (i : Fin copies) (p : Pack D P bits K)
          (r : SiteRoutes p (Cube D) d L) (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site) x,
          Ready enum p r row dummy (fun j => x (i,j)) →
          (initialDirectory p r row dummy hh).Reads (SiteRoutes.startingSites (Cube D) L h)
            (segmentField enum (SiteRoutes.startingSites (Cube D) L h) (lev := d) rfl) (fun j => f.eval x (i,j)) := by
  obtain ⟨C,e,rows⟩ := subdivision_frame (L := L) enum hh
  refine ⟨C,e,?_⟩
  intro d copies s w fit
  obtain ⟨one,hs,he⟩ := rows d s w fit
  let next := s.subdivide ⌈L/h⌉₊
  let X := Pins (allowedMoves (Cube D) L) q (d+1) s.sites s.edges w
  let Y := Fin next.edges ⊕ Raw (SiteFields D q d L h) next.sites next.edges w w
  let cell (i : Fin copies) := one.subst (Frame.initial (fun j : X => (i,j)))
  obtain ⟨all,ha,ea⟩ := exists_parallelFrames (out := fun _ : Fin copies => Y) cell
  let f := all.select (fun j : Fin copies × Y => ⟨j.1,j.2⟩)
  refine ⟨f,?_,?_⟩
  · have hv := ha.trans (Nat.add_le_add_left (Finset.sum_le_sum (fun (i : Fin copies) _ =>
        show (cell i).size ≤ _ by simpa [cell] using hs)) 1)
    simpa [f] using hv
  · intro P K _ bits i p r row dummy x ready
    have hx : (Frame.initial (fun j : X => (i,j))).eval x = fun j => x (i,j) := funext fun _ => by simp
    have ev : (fun j => f.eval x (i,j)) = one.eval (fun j => x (i,j)) := by
      funext j
      simp [f,ea,cell,hx]
    rw [ev]
    obtain ⟨geometry,present⟩ := he p r row dummy _ ready
    exact ⟨geometry,present⟩

/-- The routed input used by a normalized execution is the same original network and the
same integral move data passed to the public subdivision. Only its depth index is transported. -/
theorem actual_initial {D d j : ℕ} {P : Type} {K : Type*} [CommSemiring K] {bits : P → ℕ}
    (hh : 0<h) (z : PlacedPack D P bits K (Cube D) j) (init : InitialSites z L hh)
    (p : Pack D P bits K) (r : SiteRoutes p (Cube D) d L) (level : j=d)
    (pack : init.pack=p) (routes : HEq init.routes r) : HEq z (r.initialPlacedPack hh) := by
  subst d
  subst p
  have eq := eq_of_heq routes
  subst r
  exact heq_of_eq init.realizes

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistorySubdivisionCost
section
/-! # Sparse public cost of a whole physical epoch input boundary -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening.PublicCapacity Cover.AddressCircuit StackFrame

/-- The complete gate bound for all geodesic subdivisions is linear in the number
of reserved site and cable rows, with polynomial dependence on level and public
word length. Both the catalog and subdivision length are fixed before the inputs. -/
theorem subdivision_work_le (q extra A a copies : ℕ) :
    ∃ C e : ℕ, ∀ (d w : ℕ) (s : Shape),
      1+copies*(300*(s.sites+2*s.edges+1)*
        (Nat.clog 2 (s.sites+2*s.edges)+w+Fintype.card (ProductSlots q (d+1))+1)^3 +
        1+(s.subdivide extra).sites*A*(d+2)^a+(s.subdivide extra).edges*(2+3*w)*8) ≤
      C*(s.sites+s.edges+1)*(d+w+Nat.clog 2 (s.sites+2*s.edges+1)+3)^e := by
  let coeff := 600*(3+90*q)^3 + 1 + (2*extra+1)*A + (2*extra+1)*5*8
  let e := max 3 a
  refine ⟨1+copies*coeff,e,?_⟩
  intro d w s
  let N := s.sites+s.edges+1
  let W := d+w+Nat.clog 2 (s.sites+2*s.edges+1)+3
  have hW : 1≤W := by dsimp [W]; omega
  have hd : d+2 ≤ W := by dsimp [W]; omega
  have hw : w ≤ W := by dsimp [W]; omega
  have hcl : Nat.clog 2 (s.sites+2*s.edges) ≤ W :=
    (Nat.clog_mono_right 2 (Nat.le_succ _)).trans (by dsimp [W]; omega)
  have hfield : Fintype.card (ProductSlots q (d+1)) = 90*q*(d+2) := by simp [ProductSlots,Slots,width]; ring
  have hwires : Nat.clog 2 (s.sites+2*s.edges)+w+Fintype.card (ProductSlots q (d+1))+1 ≤ (3+90*q)*W := by
    rw [hfield,Nat.add_mul]
    have h := Nat.mul_le_mul_left (90*q) hd
    omega
  have vol := s.subdivide_volume extra 0
  have hvol : (s.subdivide extra).sites+(s.subdivide extra).edges+1 ≤ (2*extra+1)*N := by
    simpa only [Shape.volume,N,Nat.add_zero] using vol
  have hn : 1 ≤ N := by dsimp [N]; omega
  have hsites : (s.subdivide extra).sites ≤ (2*extra+1)*N := by omega
  have hedges : (s.subdivide extra).edges ≤ (2*extra+1)*N := by omega
  have haddr : s.sites+2*s.edges+1 ≤ 2*N := by dsimp [N]; omega
  have hpow : W^3 ≤ W^e := Nat.pow_le_pow_right hW (le_max_left ..)
  have hpowa : (d+2)^a ≤ W^e := (Nat.pow_le_pow_left hd a).trans (Nat.pow_le_pow_right hW (le_max_right ..))
  have hlinear : W ≤ W^e := (Nat.le_self_pow (by dsimp [e]; omega) W)
  have hcost : 2+3*w ≤ 5*W^e := by omega
  have hrow : 1 ≤ N*W^e := Nat.mul_pos hn (Nat.pow_pos hW)
  have hjoin : 300*(s.sites+2*s.edges+1)*(Nat.clog 2 (s.sites+2*s.edges)+w+Fintype.card (ProductSlots q (d+1))+1)^3 ≤
      600*(3+90*q)^3*N*W^e := by
    calc
      _ ≤ 300*(2*N)*(((3+90*q)*W)^3) := Nat.mul_le_mul (Nat.mul_le_mul_left _ haddr) (Nat.pow_le_pow_left hwires 3)
      _ = 600*(3+90*q)^3*N*W^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hpow
  have hsites' := Nat.mul_le_mul (Nat.mul_le_mul_right A hsites) hpowa
  have hedges' := Nat.mul_le_mul_right 8 (Nat.mul_le_mul hedges hcost)
  have hsum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hjoin hrow) hsites') hedges'
  calc
    _ ≤ N*W^e+copies*(600*(3+90*q)^3*N*W^e + N*W^e + ((2*extra+1)*N)*A*W^e + ((2*extra+1)*N)*(5*W^e)*8) :=
      Nat.add_le_add hrow (Nat.mul_le_mul_left copies hsum)
    _ = _ := by change _ = (1+copies*coeff)*N*W^e; dsimp [coeff]; ring

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryBoundaryBudget
section
/-! # Public costs at the actual input and output rectangles of a site epoch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.PublicCapacity Crossing Cover Packing TeamScales
open scoped Classical

/-- The logarithmic factors in both boundary compilers are bounded in the same
processor range. The constant includes the fixed multiplier of the machine word. -/
theorem boundary_rowWork (I : Type*) [Fintype I] [Nonempty I] {n r z d w : ℕ}
    (s : Shape) (factor C e : ℕ) (hr : 1 ≤ r) (hn : 1 ≤ n)
    (volume : s.volume (Fintype.card (I → Deck z)) ≤ r*n) (depth : d≤z)
    (word : w≤factor*logWidth r n) :
    C*(s.sites+s.edges+1)*(d+w+Nat.clog 2 (s.sites+2*s.edges+1)+3)^e ≤
      rowWork (C*(factor+7)^e) (Fintype.card (I → Deck z)) (logWidth r n) e s := by
  have h := boundary_width I (r:=r) (n:=n) (z:=z) (d:=d) (w:=w) s 0 factor hr hn volume (by simpa using depth) word
  have h' : d+w+Nat.clog 2 (s.sites+2*s.edges+1)+3 ≤ (factor+7)*logWidth r n := by simpa using h
  have hx : s.sites+s.edges+1 ≤ s.volume (Fintype.card (I → Deck z)) := by dsimp [Shape.volume]; omega
  calc
    _ ≤ C*s.volume (Fintype.card (I → Deck z))*((factor+7)*logWidth r n)^e :=
      Nat.mul_le_mul (Nat.mul_le_mul_left C hx) (Nat.pow_le_pow_left h' e)
    _ = _ := by unfold rowWork; rw [mul_pow]; ring

/-- Upper bounds on the costs emitted by the two boundary compiler theorems.
These numeric functions refer to the incoming and outgoing site/cable shapes,
so the size proof applies to the same gate lists used for semantic execution. -/
def startCost (q interiors A a copies depth w : ℕ) (s : Shape) : ℕ :=
  1+copies*(300*(s.sites+2*s.edges+1)*
    (Nat.clog 2 (s.sites+2*s.edges)+w+Fintype.card (Cover.AddressCircuit.ProductSlots q (depth+1))+1)^3 +
    1+(s.subdivide interiors).sites*A*(depth+2)^a+(s.subdivide interiors).edges*(2+3*w)*8)

/-- Cost of the finite minimizing motion circuit and its output route rows. -/
def finishCost (B b depth w : ℕ) (s : Shape) : ℕ :=
  (s.sites+s.edges+1)*B*(depth+w+Nat.clog 2 (s.sites+2*s.edges+1)+3)^b

/-- Uniform rate for the exact bounds of the two compiled boundary gate lists. -/
theorem boundary_costs (I : Type*) [Fintype I] [Nonempty I] (factor q interiors A a B b copies : ℕ) :
    ∃ C e, ∀ {n r z d w : ℕ} (s : Shape), 1 ≤ r → 1 ≤ n →
      s.volume (Fintype.card (I → Deck z)) ≤ r*n → d≤z → w≤factor*logWidth r n →
      startCost q interiors A a copies d w s ≤ rowWork C (Fintype.card (I → Deck z)) (logWidth r n) e s ∧
      finishCost B b d w s ≤ rowWork C (Fintype.card (I → Deck z)) (logWidth r n) e s := by
  obtain ⟨J,j,pre⟩ := RouteRows.subdivision_work_le q interiors A a copies
  refine ⟨J*(factor+7)^j+B*(factor+7)^b,max j b,?_⟩
  intro n r z d w s hr hn vol hd hw
  have hL : 1 ≤ logWidth r n := by
    rw [public_logWidth]
    exact (Nat.clog_mono_right 2 (by nlinarith [Nat.mul_le_mul hn hr] : 2 ≤ 2*n*r)).trans' (by decide)
  have lift {u U C' C : ℕ} (hu : u≤U) (hC : C'≤C) : rowWork C' (Fintype.card (I → Deck z)) (logWidth r n) u s ≤
      rowWork C (Fintype.card (I → Deck z)) (logWidth r n) U s :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ hC) (Nat.pow_le_pow_right hL hu)
  refine ⟨(pre d w s).trans ?_,?_⟩
  · exact (boundary_rowWork I s factor J j hr hn vol hd hw).trans (lift (le_max_left ..) (Nat.le_add_right ..))
  · unfold finishCost
    rw [Nat.mul_comm (s.sites+s.edges+1) B]
    exact (boundary_rowWork I s factor B b hr hn vol hd hw).trans (lift (le_max_right ..) (Nat.le_add_left ..))

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistorySubdivisionReceipt
section
/-! # Installing the computed initial rows in the enriched physical history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.PublicCapacity Shortening.PublicRelative Shortening.PublicSegments
open Crossing Cover Cover.AddressCircuit Epoch Epoch.Round Packing Normalized
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D q d j : ℕ} (enum : Fin q ≃ Cube D) {L h : ℝ} {P : Type} {bits : P → ℕ} {K : Type*} [CommSemiring K]

/-- Transport the computed subdivision directory to the exact leaf state of the geometric
execution. The underlying sparse row numbering, dummy sites, and bit assignment agree. -/
theorem initial_reads (hh : 0<h) (z : PlacedPack D P bits K (Cube D) j) (init : InitialSites z L hh)
    (p : Pack D P bits K) (r : SiteRoutes p (Cube D) d L) (level : j=d)
    (hp : init.pack=p) (hr : HEq init.routes r) {s : Shape} (row : Rows s p.layout)
    (dummy : Fin s.edges → p.layout.Site) {w : ℕ}
    (x : Fin (s.subdivide ⌈L/h⌉₊).edges ⊕ Raw (SiteFields D q d L h) (s.subdivide ⌈L/h⌉₊).sites
      (s.subdivide ⌈L/h⌉₊).edges w w → Bool)
    (read : (initialDirectory p r row dummy hh).Reads (SiteRoutes.startingSites (Cube D) L h)
      (segmentField enum (SiteRoutes.startingSites (Cube D) L h) (lev := d) rfl) x) :
    ∃ a : Directory z (s.subdivide ⌈L/h⌉₊).sites (s.subdivide ⌈L/h⌉₊).edges,
      HEq a (initialDirectory p r row dummy hh) ∧ a.Reads (SiteRoutes.startingSites (Cube D) L h)
        (segmentField enum (SiteRoutes.startingSites (Cube D) L h) (congrArg (·+1) level)) x := by
  subst d
  have h := eq_of_heq (actual_initial hh z init p r rfl hp hr)
  subst z
  exact ⟨_,HEq.rfl,read⟩

end PackedHistoryCircuit.RouteRows

namespace PackedHistoryCircuit.Normalized.SiteSchedule

open Shortening Shortening.PublicCapacity Shortening.PublicRelative Shortening.PublicSegments
open Crossing Cover Cover.AddressCircuit Epoch Epoch.Round Packing
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D m q d : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
    (S : SiteSchedule e) (enum : Fin q ≃ Cube D) (levels : S.FitsLevels d) (leaves : S.HasLeaves d)
    {P : Type} {bits : P → ℕ} (input : Fin (S.fanIn^S.rounds) → Pack D P bits K)
    (route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget) {s : Shape}
    (rows : ∀ i, Rows s (input i).layout) (dummy : ∀ i, Fin s.edges → (input i).layout.Site)
    {w : ℕ} {Aux : Type*} (aux : Fin (S.fanIn^S.rounds) → Aux)

include leaves in
/-- The initial named states of the genuine enriched traversal hold exactly the computed
Boolean row vectors, their actual physical directories, and the supplied retained metadata.
The original input tensor, integral route, and potential witnesses are the ones used
by the uniform site calibration. -/
theorem named_leaves
    (words : Fin (S.fanIn^S.rounds) → Fin (s.subdivide ⌈S.budget/S.radius⌉₊).edges ⊕
      Raw (RouteRows.SiteFields D q (S.high d) S.budget S.radius) (s.subdivide ⌈S.budget/S.radius⌉₊).sites
        (s.subdivide ⌈S.budget/S.radius⌉₊).edges w w → Bool)
    (reads : ∀ i, (RouteRows.initialDirectory (input i) (route i) (rows i) (dummy i) S.radius_pos).Reads
      (SiteRoutes.startingSites (Cube D) S.budget S.radius)
      (segmentField enum (SiteRoutes.startingSites (Cube D) S.budget S.radius) (lev := S.high d) rfl) (words i)) :
    let sites := s.subdivide ⌈S.budget/S.radius⌉₊
    let data := RouteRows.SiteFields D q (S.high d) S.budget S.radius
    ∃ flat : Fin (S.fanIn^S.rounds) → NamedState D P bits K (S.level d 0) sites.sites sites.edges
        (Fin sites.edges ⊕ Raw data sites.sites sites.edges w w) Aux,
    ∃ init : ∀ i, InitialSites (flat i).placed S.budget S.radius_pos,
      ∀ i, (init i).pack=input i ∧ (init i).routes.potential S.weight=(route i).potential S.weight ∧
        HEq (init i).routes (route i) ∧ (flat i).words = words i ∧ (flat i).payload = aux i ∧
        Catalog.PlacedAt (S.source.catalog 0) S.radius (flat i).placed ∧
        HEq (flat i).names (RouteRows.initialDirectory (input i) (route i) (rows i) (dummy i) S.radius_pos) ∧
        (flat i).names.Reads (SiteRoutes.startingSites (Cube D) S.budget S.radius)
          (segmentField enum (SiteRoutes.startingSites (Cube D) S.budget S.radius)
            (congrArg (·+1) levels.1)) (words i) := by
  intro sites data
  obtain ⟨states,init,hp,hcost,hr⟩ := leaves input route
  choose dirs he hrds using fun i => RouteRows.initial_reads enum S.radius_pos (states i).val (init i)
    (input i) (route i) levels.1 (hp i) (hr i) (rows i) (dummy i) (words i) (reads i)
  let flat (i : Fin (S.fanIn^S.rounds)) : NamedState D P bits K (S.level d 0) sites.sites sites.edges
      (Fin sites.edges ⊕ Raw data sites.sites sites.edges w w) Aux :=
    ⟨(states i).val,dirs i,words i,aux i⟩
  exact ⟨flat,init,fun i => ⟨hp i,hcost i,hr i,rfl,rfl,(states i).property,he i,hrds i⟩⟩

end PackedHistoryCircuit.Normalized.SiteSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSubdivisionOriginal
section
/-! # Observation fibers of a retained subdivided site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Crossing
open scoped Classical

variable {D m n np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (route : N.WireRoutes) (v : N.Site)
local notation "G" => N.subdivide route
variable (oldID : N.Edge ↪ Fin m) (newID : (N.subdivide route).Edge ↪ Fin n) (portID : P ↪ Fin np)

variable (wire : ∀ e : Incident (N.subdivide route) (.inl v), Fin ((N.subdivide route).width e.val) → Bool)
    (port : ∀ p : Attached (N.subdivide route) (.inl v), Fin (bits p.val) → Bool)

/-- Restrict arbitrary successor cable words to the endpoints selected by the original site. -/
noncomputable def oldWires (e : Incident N v) (j : Fin (N.width e.val)) : Bool :=
  if h : N.src e.val = v then wire ⟨⟨e.val,0⟩,Or.inl (congrArg Sum.inl h)⟩ j
  else wire ⟨⟨e.val,Fin.last _⟩,Or.inr (by simp [Network.subdivide,e.property.resolve_left h])⟩ j

/-- Restrict attached exterior ports to the same original words. -/
def oldPorts (p : Attached N v) := port (attached N route v p)

omit [Fintype P] in
private theorem wire_congr {a b : Incident G (.inl v)} {width : ℕ} (eqn : a=b)
    (ha : width=(G).width a.val) (hb : width=(G).width b.val) (j : Fin width) :
    wire a (Fin.cast ha j) = wire b (Fin.cast hb j) := by subst b; rfl

omit [Fintype P] in
private theorem endpoint_read (e : Incident N v) (j : Fin (N.width e.val)) :
    wire (endpoint N route v e) (Fin.cast (endpoint_width N route v e).symm j) = oldWires N route v wire e j := by
  by_cases h : N.src e.val = v
  · rw [oldWires,dite_eq_left h]
    let a : Incident G (.inl v) := ⟨⟨e.val,0⟩,.inl (congrArg Sum.inl h)⟩
    have eqn : endpoint N route v e = a := dite_eq_left h
    exact wire_congr N route v wire eqn (endpoint_width N route v e).symm rfl j
  · rw [oldWires,dite_eq_right h]
    let a : Incident G (.inl v) := ⟨⟨e.val,Fin.last _⟩,.inr (by simp [Network.subdivide,e.property.resolve_left h])⟩
    have eqn : endpoint N route v e = a := dite_eq_right h
    exact wire_congr N route v wire eqn (endpoint_width N route v e).symm rfl j

/-- The incidence-vector projection reads exactly the chosen first/last hop
and the original exterior ports at their canonical physical addresses. -/
theorem read_inputs :
    inputWords G newID portID (.inl v) wire port ∘ read N route v oldID newID portID =
      inputWords N oldID portID v (oldWires N route v wire) (oldPorts N route v port) := by
  funext k
  obtain ⟨a,rfl⟩ := (sourceOrder N oldID portID v).surjective k
  rcases a with ⟨e,j⟩ | ⟨p,j⟩ <;> simp only [Function.comp_apply,read,Equiv.symm_apply_apply,nextLane]
  · exact (inputWords_wire G newID portID (.inl v) wire port (endpoint N route v e) _).trans
      ((endpoint_read N route v wire e j).trans (inputWords_wire N oldID portID v _ _ e j).symm)
  · exact (inputWords_port G newID portID (.inl v) wire port (attached N route v p) j).trans
      (inputWords_port N oldID portID v (oldWires N route v wire) (oldPorts N route v port) p j).symm

omit [Fintype P] in
/-- Direct evaluation of the subdivision definition, including a loop returning
to a different final hop. Only the source copy of that loop feeds the original table. -/
theorem original_table {R : Type*} [Zero R] [One R] (t : N.Tables R) :
    N.subdivideTables route t (.inl v) wire port =
      t v (oldWires N route v wire) (oldPorts N route v port) := by
  apply congrArg₂ (t v) _ rfl
  funext e j
  by_cases h : N.src e.val = v <;> simp [oldWires,h]

/-- The actual sparse original-site program after endpoint subdivision. -/
noncomputable def originalProgram (s : Site) : Site :=
  s.retain (incoming G (.inl v)) (cuts N route v oldID newID portID)

/-- Extending a real previously installed history through the new endpoint layer. -/
noncomputable def originalRetention {birth s : Site} (past : birth.Retention s)
    (size : s.incoming = incoming N v) :
    birth.Retention (originalProgram N route v oldID newID portID s) :=
  .layer past _ (read N route v oldID newID portID ∘ Fin.cast size)
    ((covers N route v oldID newID portID).castOld size)

/-- Any fixed complete sequence of signed observations has precisely the same
private multiplicity when its chosen endpoint words are staged by the new rows. -/
noncomputable def originalFiber (s : Site) (size : s.incoming = incoming N v) (loc : s.Local)
    (obs : List (Bool × Option ℕ)) :
    s.Fiber (inputWords N oldID portID v (oldWires N route v wire) (oldPorts N route v port) ∘ Fin.cast size) obs ≃
      (originalProgram N route v oldID newID portID s).Fiber (inputWords G newID portID (.inl v) wire port) obs := by
  rw [←read_inputs N route v oldID newID portID wire port]
  exact retainFiberEquiv s loc _ (read N route v oldID newID portID ∘ Fin.cast size)
    ((covers N route v oldID newID portID).castOld size) _ obs

/-- The sparse private program realizes the paper's actual subdivided local table for
arbitrary entries in the original program and all supplied physical input assignments. -/
theorem original_models {R : Type*} [AddCommMonoid R] [One R] (t : N.Tables R)
    (s : Site) (size : s.incoming = incoming N v) (loc : s.Local) (weight : List (Bool × Option ℕ) → R)
    (model : s.Models N oldID portID v size weight t) :
    (originalProgram N route v oldID newID portID s).Models G newID portID (.inl v) rfl weight
      (N.subdivideTables route t) := by
  intro wire port
  change (s.retain _ _).value weight (inputWords G newID portID (.inl v) wire port) = _
  refine (value_retain s loc _ (read N route v oldID newID portID ∘ Fin.cast size)
    ((covers N route v oldID newID portID).castOld size) weight (inputWords G newID portID (.inl v) wire port)).trans ?_
  rw [original_table N route v wire port t,←model (oldWires N route v wire) (oldPorts N route v port)]
  apply congrArg (s.value weight)
  funext j
  exact congrFun (read_inputs N route v oldID newID portID wire port) (Fin.cast size j)

/-- The old private choices and every prior record occur once, followed by
at most one sparse endpoint tie per old cable or exterior port. -/
theorem original_resources (s : Site) :
    let t := originalProgram N route v oldID newID portID s
    t.work = s.size ∧ t.incoming = incoming G (.inl v) ∧ t.boxes = s.boxes ∧
      t.rows.length ≤ s.rows.length + (Fintype.card (Incident N v) + Fintype.card (Attached N v)) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  exact (s.retain_count ..).le.trans (Nat.add_le_add_left (cuts_count N route v oldID newID portID) _)

end Packing.Inherited.Subdivision

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedSubdivisionIncoming
section


/-! # Physical incidence bounds at retained sites after subdivision

A cable can occupy two endpoint rows of an original site precisely when both
ends meet that site and the route has interior relays. All attached exterior
words keep their widths and their names.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Crossing Placement
open scoped Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
    (routes : N.WireRoutes) (v : N.Site)
local notation "G" => N.subdivide routes

theorem src_at_old (e : N.Edge) (k : Fin (routes.interior e + 1)) :
    (G).src ⟨e,k⟩ = .inl v ↔ k = 0 ∧ N.src e = v := by
  induction k using Fin.cases with
  | zero => simp [Network.subdivide]
  | succ k => simp [Network.subdivide]

private theorem dst_at_old (e : N.Edge) (k : Fin (routes.interior e + 1)) :
    (G).dst ⟨e,k⟩ = .inl v ↔ k = Fin.last _ ∧ N.dst e = v := by
  induction k using Fin.lastCases with
  | last => simp [Network.subdivide]
  | cast k => simp [Network.subdivide, Fin.castSucc_ne_last]

theorem original_end (e : Incident G (.inl v)) :
    (e.val.2 = 0 ∧ N.src e.val.1 = v) ∨
    (e.val.2 = Fin.last _ ∧ N.dst e.val.1 = v) :=
  e.property.imp ((src_at_old N routes v _ _).mp) ((dst_at_old N routes v _ _).mp)

/-- Name an old-site cable row by the original cable and whether its hop is nonzero.
A route with no relays uses just the zero-hop slot even for a loop. -/
def hopRows : Incident G (.inl v) ↪ Incident N v × Bool where
  toFun e := (⟨e.val.1, (original_end N routes v e).imp And.right And.right⟩, decide (e.val.2 ≠ 0))
  inj' := by
    rintro ⟨⟨e,k⟩,he⟩ ⟨⟨f,l⟩,hf⟩ h
    have hbase : e = f := congrArg (fun z : Incident N v × Bool => z.1.val) h
    subst f
    have hside : decide (k ≠ 0) = decide (l ≠ 0) := congrArg Prod.snd h
    have hk := original_end N routes v ⟨⟨e,k⟩,he⟩
    have hl := original_end N routes v ⟨⟨e,l⟩,hf⟩
    change (k = 0 ∧ _) ∨ (k = _ ∧ _) at hk
    change (l = 0 ∧ _) ∨ (l = _ ∧ _) at hl
    have eq : k = l := by
      by_cases hz : k = 0
      · have : l = 0 := by simpa [hz] using hside.symm
        exact hz.trans this.symm
      · have : l ≠ 0 := by simpa [hz] using hside.symm
        exact (hk.resolve_left (fun t => hz t.1)).1.trans
          (hl.resolve_left (fun t => this t.1)).1.symm
    subst l
    rfl

/-- Exterior argument rows at a retained site are in bijection with the old rows. -/
def originalPorts : Attached G (.inl v) ≃ Attached N v where
  toFun p := ⟨p.val, Sum.inl.inj p.property⟩
  invFun p := attached N routes v p
  left_inv _ := rfl
  right_inv _ := rfl

/-- Each original cable pays for at most two physical rows of its original width. -/
theorem hop_weight_le (charge : N.Edge → ℕ) :
    (∑ e : Incident G (.inl v), charge e.val.1) ≤ 2 * ∑ e : Incident N v, charge e.val := by
  let f := hopRows N routes v
  calc
    _ ≤ ∑ t : Incident N v × Bool, charge t.1.val :=
      Finset.sum_le_sum_of_injOn f f.injective.injOn (Finset.subset_univ _) (fun _ _ => le_rfl)
        (fun _ _ _ => Nat.zero_le _)
    _ = _ := by simp [Fintype.sum_prod_type, Finset.mul_sum, two_mul]

variable [Fintype P]

/-- Count every incident physical cable and every attached port, including zero-width rows. -/
theorem original_row_count_le :
    Fintype.card (Incident G (.inl v)) + Fintype.card (Attached G (.inl v)) ≤
    2 * (Fintype.card (Incident N v) + Fintype.card (Attached N v)) := by
  have he := Fintype.card_le_of_injective _ (hopRows N routes v).injective
  rw [Fintype.card_prod,Fintype.card_bool] at he
  rw [Fintype.card_congr (originalPorts N routes v)]
  omega

/-- The new incoming bank charges at most twice the original site's incident bits. -/
theorem original_incoming_le : incoming G (.inl v) ≤ 2 * incoming N v := by
  rw [←sum_width G (.inl v), ←sum_width N v]
  simp only [Row,Fintype.sum_sum_type,Placement.width,Sum.elim_inl,Sum.elim_inr]
  have he := hop_weight_le N routes v N.width
  have hp : (∑ p : Attached G (.inl v), bits p.val) = ∑ p : Attached N v, bits p.val :=
    (originalPorts N routes v).sum_comp fun p => bits p.val
  change (∑ e : Incident G (.inl v), N.width e.val.1) + _ ≤ _
  rw [hp]
  omega

variable {m n np : ℕ} (oldID : N.Edge ↪ Fin m) (newID : (N.subdivide routes).Edge ↪ Fin n) (portID : P ↪ Fin np)

/-- Actual endpoint-retention programs grow by at most two copies of the old incoming bank.
Their record list adds at most one binding row per old cable or exterior word. -/
theorem original_program_budget (s : Site) :
    let t := originalProgram N routes v oldID newID portID s
    t.size ≤ s.size + 2 * incoming N v ∧
    t.rows.length ≤ s.rows.length + (Fintype.card (Incident N v) + Fintype.card (Attached N v)) := by
  have hr := original_resources N routes v oldID newID portID s
  exact ⟨Nat.add_le_add_left (original_incoming_le N routes v) s.size,hr.2.2.2⟩

/-- Subdivision retains every earlier private table and sweep. Its only static
increase is the serialization and guard cost of the selected whole-word ties. -/
theorem original_program_charges (s : Site) :
    let t := originalProgram N routes v oldID newID portID s
    t.staticNodes ≤ s.staticNodes + 1034 * (Fintype.card (Incident N v) + Fintype.card (Attached N v)) ∧
    t.expandedLoad = s.expandedLoad + s.incoming := by
  dsimp only [originalProgram]
  rw [s.staticNodes_retain, s.expandedLoad_retain]
  exact ⟨Nat.add_le_add_left (Nat.mul_le_mul_left _ (cuts_count N routes v oldID newID portID)) _,rfl⟩

end Packing.Inherited.Subdivision

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.W0033
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeSparseProtection
section
/-! # Physical separation for the sparse serializer's patched task and source rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open VPVNP.BurstRAM CellDispatch


variable (a : SignedTaskArena.Layout) (frame ctl count : ℕ) (owned : ℕ → Owned)
local notation "l" => batchLayout a frame ctl count

theorem output_windows
    (global : ∀ i < count, (owned i).global < a.fragments.cells)
    (width : ∀ i < count, (owned i).field.bytes.length ≤ a.fragments.stride) (i : ℕ) (hi : i < count) :
    a.fragments.external ≤ (owned i).dest l ∧ (owned i).dest l+(owned i).field.bytes.length ≤ a.fragments.counts ∧
    a.fragments.counts+(owned i).global < a.fragments.limit ∧ a.fragments.limit ≤ (l).tasks := by
  have pos := global i hi
  have size := width i hi
  have last := Nat.mul_le_mul_right a.fragments.stride (Nat.succ_le_of_lt pos)
  rw [Nat.succ_mul] at last
  obtain ⟨low,high⟩ := batch_regions a
  change a.fragments.external ≤ a.fragments.external+(owned i).global*a.fragments.stride ∧ _ ≤ a.fragments.counts ∧ _ < a.fragments.limit ∧ a.fragments.limit ≤ (a.tasks 0 0 0 0).tasks
  change _ ∧ a.fragments.external+(owned i).global*a.fragments.stride+(owned i).field.bytes.length ≤ a.fragments.counts ∧ _ ∧ _
  simp only [FragmentArena.Layout.counts,FragmentArena.Layout.limit] at low ⊢
  omega

/-- Immutable physical input addresses lie below the compact streams, between their
count bank and the typed task table, or beyond all patched task rows. -/
def inputRegion (a : SignedTaskArena.Layout) (count addr : ℕ) : Prop :=
  addr < a.fragments.external ∨
  (a.fragments.limit ≤ addr ∧ addr < (a.tasks 0 0 0 0).tasks) ∨
  (a.tasks 0 0 0 0).tasks+7*count ≤ addr

/-- Every sparse store avoids the complete designated input regions. -/
theorem inputRegion_outside
    (global : ∀ i < count, (owned i).global < a.fragments.cells)
    (width : ∀ i < count, (owned i).field.bytes.length ≤ a.fragments.stride)
    {i addr : ℕ} (hi : i < count) (region : inputRegion a count addr) :
    (owned i).Outside l i addr := by
  obtain ⟨lo,hi',top,tasks⟩ := output_windows a frame ctl count owned global width i hi
  have fc : a.fragments.external ≤ a.fragments.counts := by rw [FragmentArena.Layout.counts]; omega
  have cl : a.fragments.counts < a.fragments.limit := by rw [FragmentArena.Layout.limit]; omega
  change (_ ∨ _) ∧ addr≠(l).tasks+7*i+2 ∧ addr≠(l).tasks+7*i+3 ∧ addr≠a.fragments.counts+(owned i).global
  change addr < a.fragments.external ∨ (a.fragments.limit ≤ addr ∧ addr < (l).tasks) ∨ (l).tasks+7*count ≤ addr at region
  rcases region with lower | middle | upper <;> omega

/-- Distinct owned global ordinals place every compact byte in its own physical stride.
The two patched external words are the only stores in each real seven-word task row. -/
theorem protected_from_arena (original : ℕ → TypedBatch.Task)
    (global : ∀ i < count, (owned i).global < a.fragments.cells)
    (width : ∀ i < count, (owned i).field.bytes.length ≤ a.fragments.stride)
    (distinct : Function.Injective (fun i : Fin count => (owned i.val).global))
    (sources : ∀ i < count, ∀ addr, TypedSources (original i) addr → inputRegion a count addr) :
    Protected l owned original := by
  have W := output_windows a frame ctl count owned global width
  have cl : a.fragments.counts < a.fragments.limit := by rw [FragmentArena.Layout.limit]; omega
  have separate (i j : ℕ) (hi : i<count) (hj : j<count) (ne : j≠i) :
      (owned i).dest l+(owned i).field.bytes.length ≤ (owned j).dest l ∨
      (owned j).dest l+(owned j).field.bytes.length ≤ (owned i).dest l := by
    have different : (owned j).global ≠ (owned i).global := fun eq =>
      ne (congrArg Fin.val (distinct (show (fun z : Fin count => (owned z.val).global) ⟨j,hj⟩ =
        (fun z : Fin count => (owned z.val).global) ⟨i,hi⟩ from eq)))
    have earlier (x y : ℕ) (hx : x<count) (less : (owned x).global < (owned y).global) :
        (owned x).dest l+(owned x).field.bytes.length ≤ (owned y).dest l := by
      have hxw := width x hx
      have step := Nat.mul_le_mul_right a.fragments.stride (Nat.succ_le_of_lt less)
      rw [Nat.succ_mul] at step
      change a.fragments.external+(owned x).global*a.fragments.stride+(owned x).field.bytes.length ≤ a.fragments.external+(owned y).global*a.fragments.stride
      omega
    rcases lt_or_gt_of_ne different with first | second
    · exact Or.inr (earlier j i hj first)
    · exact Or.inl (earlier i j hi second)
  constructor
  case scalar =>
    intro i hi j hj k hk
    obtain ⟨_,upper,top,tasks⟩ := W j hj
    change (_ ∨ _) ∧ (l).tasks+7*i+k≠(l).tasks+7*j+2 ∧ (l).tasks+7*i+k≠(l).tasks+7*j+3 ∧ (l).tasks+7*i+k≠a.fragments.counts+(owned j).global
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega
  case bytes =>
    intro i hi k hk j hj ne
    obtain ⟨_,upper,_,tasks⟩ := W i hi
    have disjoint := separate i j hi hj ne
    change (_ ∨ _) ∧ _ ≠ (l).tasks+7*j+2 ∧ _ ≠ (l).tasks+7*j+3 ∧ _ ≠ a.fragments.counts+(owned j).global
    rcases disjoint with less | less <;> omega
  case self =>
    intro i hi k hk
    obtain ⟨_,upper,_,tasks⟩ := W i hi
    change _ ≠ (l).tasks+7*i+2 ∧ _ ≠ (l).tasks+7*i+3 ∧ _ ≠ a.fragments.counts+(owned i).global
    omega
  case counter =>
    intro i hi
    obtain ⟨_,_,top,tasks⟩ := W i hi
    change a.fragments.counts+(owned i).global ≠ (l).tasks+7*i+2 ∧ a.fragments.counts+(owned i).global ≠ (l).tasks+7*i+3
    omega
  case row =>
    intro i hi j hj ne k hk
    obtain ⟨_,upper,top,tasks⟩ := W j hj
    change (_ ∨ _) ∧ (l).tasks+7*i+k≠(l).tasks+7*j+2 ∧ (l).tasks+7*i+k≠(l).tasks+7*j+3 ∧ (l).tasks+7*i+k≠a.fragments.counts+(owned j).global
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl <;> omega
  case original =>
    intro i hi addr source j hj
    exact inputRegion_outside a frame ctl count owned global width hj (sources i hi addr source)

/-- Both the actual scalar frame and each three-word global call owner are outside all
sparse stores. The owner bank lies between the fragment arena and the seven-word tasks. -/
theorem frame_owners_outside (f : CellDispatch.Frame)
    (global : ∀ i < count, (owned i).global < a.fragments.cells)
    (width : ∀ i < count, (owned i).field.bytes.length ≤ a.fragments.stride)
    (early : frame+112 ≤ a.fragments.external) (calls : f.base=a.before.limit) (cells : f.count ≤ a.cube.cells) :
    (∀ i < count, ∀ j < 112, (owned i).Outside l i (frame+j)) ∧
    (∀ i < count, ∀ j < f.count, (owned i).Outside l i (f.address j)) := by
  have lower : a.fragments.limit ≤ a.before.limit := by
    rw [a.before.footprint]; change a.before.start ≤ _; omega
  refine ⟨fun i hi j hj => inputRegion_outside a frame ctl count owned global width hi (.inl (by omega)),?_⟩
  intro i hi j hj
  apply inputRegion_outside a frame ctl count owned global width hi
  apply Or.inr ∘ Or.inl
  change a.fragments.limit ≤ j*3+f.base ∧ j*3+f.base < a.before.limit+3*a.cube.cells
  omega

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeSparseOriginals
section
/-! # Genuine descriptor and private-body sources remain outside the RLE stores -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open VPVNP.BurstRAM CellPacket CellSparse CellSparse.Packet

/-- The original task's descriptor prefix, opaque boxes, geometry rows and reported
count words lie in the low source region. The patched merged count and supplemental
records live between the fragment output and the call table. These bounds prove the
entire read-footprint condition of the physical sparse serializer. -/
theorem supplemental_inputRegion {Site : Type} (a : SignedTaskArena.Layout) (count : ℕ)
    (o : Supplement.Batch.Owned Site)
    (prefixEnd : o.placed.descriptorBase+(CellPacket.descriptors (Supplement.prefixChunks o.placed)).length=o.layout.tail)
    (tailEnd : o.layout.tail+12 ≤ a.fragments.external)
    (inputs : ∀ c ∈ Supplement.prefixChunks o.placed, c.endSource ≤ a.fragments.external)
    (geometry : o.geometry+1+(o.placed.rows.flatMap record).length+(fieldList vector o.placed.reports).length ≤ a.fragments.external)
    (merged : a.fragments.limit ≤ o.layout.merged ∧ o.layout.merged+1 ≤ a.before.limit)
    (supplement : a.fragments.limit ≤ o.layout.supplement ∧ o.layout.supplement+(o.extra.flatMap record).length ≤ a.before.limit)
    {addr : ℕ} (source : TypedSources o.typed addr) : inputRegion a count addr := by
  have calls : a.before.limit ≤ (a.tasks 0 0 0 0).tasks := Nat.le_add_right _ _
  rcases source with ⟨_,hi⟩ | ⟨c,member,lo,hi⟩
  · change addr < o.placed.descriptorBase+3*(Supplement.prefixChunks o.placed++Supplement.tailChunks o.layout o.placed o.geometry o.extra).length at hi
    rw [CellPacket.descriptors_length] at prefixEnd
    rw [List.length_append,show (Supplement.tailChunks o.layout o.placed o.geometry o.extra).length=4 from rfl,Nat.mul_add] at hi
    exact Or.inl (by omega)
  · change c ∈ Supplement.prefixChunks o.placed++Supplement.tailChunks o.layout o.placed o.geometry o.extra at member
    rcases List.mem_append.mp member with first | last
    · exact Or.inl (hi.trans_le (inputs c first))
    · simp only [Supplement.tailChunks,List.mem_cons,List.not_mem_nil,or_false] at last
      rcases last with rfl | rfl | rfl | rfl <;> simp only [Chunk.base,Chunk.endSource,List.length_cons,List.length_nil] at lo hi
      · exact Or.inr (Or.inl ⟨merged.1.trans lo,hi.trans_le (merged.2.trans calls)⟩)
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl ⟨supplement.1.trans lo,hi.trans_le (supplement.2.trans calls)⟩)
      · exact Or.inl (by omega)

/-- Distinct compact global-cell ordinals and the actual original-site windows imply
every independent typed task pointer, descriptor and data chunk survives publication. -/
theorem protected_supplemented {Site : Type} (a : SignedTaskArena.Layout) (frame ctl count : ℕ)
    (owned : ℕ → Owned) (old : ℕ → Supplement.Batch.Owned Site)
    (global : ∀ i < count, (owned i).global < a.fragments.cells)
    (width : ∀ i < count, (owned i).field.bytes.length ≤ a.fragments.stride)
    (distinct : Function.Injective (fun i : Fin count => (owned i.val).global))
    (placed : ∀ i < count, let o := old i
      o.placed.descriptorBase+(CellPacket.descriptors (Supplement.prefixChunks o.placed)).length=o.layout.tail ∧
      o.layout.tail+12 ≤ a.fragments.external ∧
      (∀ c ∈ Supplement.prefixChunks o.placed, c.endSource ≤ a.fragments.external) ∧
      o.geometry+1+(o.placed.rows.flatMap record).length+(fieldList vector o.placed.reports).length ≤ a.fragments.external ∧
      (a.fragments.limit ≤ o.layout.merged ∧ o.layout.merged+1 ≤ a.before.limit) ∧
      (a.fragments.limit ≤ o.layout.supplement ∧ o.layout.supplement+(o.extra.flatMap record).length ≤ a.before.limit)) :
    Protected (batchLayout a frame ctl count) owned (fun i => (old i).typed) := by
  apply protected_from_arena a frame ctl count owned _ global width distinct
  intro i hi addr reads
  obtain ⟨first,last,boxes,geometry,merged,extra⟩ := placed i hi
  exact supplemental_inputRegion a count (old i) first last boxes geometry merged extra reads

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativePublishedWindow
section
/-! # The real geometric profile and demand-directory clock before routing -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP VPVNP.BurstRAM Crossing GeometryFrameEncoding GeometryAdvice Packing
open BorderVNP.Cube CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs


variable {w u o b : ℕ}

set_option maxRecDepth 4000 in
/-- A returning reconstruction has the charged true geometry result, including the
memory frame, even when its interpreter contains dormant free-input instructions. -/
theorem geometry_return_cost (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : BroadcastFrame) (a : Stripe) (L : Pins.Layout) (P : Pins.ProcessorFields L)
    (l : GeometryOutput.Layout) (base start : ℕ) (src : Fin u → ℕ)
    (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool) (fit : f.Fits w (pub 0).val)
    (space : a.Fits f w (pub 0).val) (layout : GeometryOutput.Placement pub l base start a.dense src t)
    (input : PhysicalInput pub m f a L P l base start src t x)
    (r : Returns reconstruct pub mac s m) :
    GeometryOutput.validBit t (Sum.elim x Fin.elim0)=true ∧
      traceCost r.val.1 ≤ GeometryAdviceRate.ticks t.size u o b w ∧
      GeometryOutput.Result (a.image f.stride m (a.words*w)) r.val.2.2 l base start t x := by
  have ok : GeometryOutput.validBit t (Sum.elim x Fin.elim0)=true := by
    by_contra failed
    exact reconstruct_invalid pub mac s m f a L P l base start src t x fit space layout input
      (Bool.eq_false_iff.mpr failed) r.property
  obtain ⟨es,z,mz,run,charge,empty,result⟩ := reconstruct_runs pub mac s m f a L P l base start src t x
    fit space layout input ok
  obtain ⟨events,_,memory⟩ := DiagonalResidueRAM.unique_returns (c := reconstruct) (by decide)
    run r.property (tail := r.val.1.flatMap TeamRAM.Event.choices) (tail' := []) (by simp [empty])
  rw [←events,←memory]
  refine ⟨ok,?_,result⟩
  simpa only [GeometryAdvice.cost,GeometryOutput.stagedTicks,GeometryOutput.packetCount,
    GeometryAdviceRate.ticks,GeometryAdviceRate.packetWords,Nat.add_assoc] using charge

theorem before_iff (dim bits : ℕ) {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es z mz} :
    Runs pub mac (beforeRoute epochPlacement (scheduleGroups dim bits)) s m es z mz ↔
      Runs pub mac (.seq reconstruct (.seq (.seq PrivatePlacement.program Directory.ISA.program)
        (scheduleGroups dim bits))) s m es z mz := by
  change Runs pub mac (.seq (.seq reconstruct PrivatePlacement.program) (.seq _ _)) s m es z mz ↔ _
  rw [←seq_assoc]
  simp only [Runs.seq_iff (a := reconstruct),seq_assoc]
  rfl

variable {D sites wires ports cells axes k digit : ℕ} {Port : Type*} [Fintype Port] {width : Port → ℕ}
variable {σ : Type*} [Fintype σ]

/-- Starting from the true profile circuit and the real network placements, every completed
before-route pass has the charged public clock. The third stage reads the directory produced
by the first two in the same memory, with the actual published seven-word rows. -/
theorem published_before_cost (dir : Directory.Layout) (N : Network D Port width) (cell : N.Site → Fin cells)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin sites) (edgeID : N.Edge ↪ Fin wires)
    (portID : Port ↪ Fin ports) (F : Fields sites wires ports cells axes k digit σ) {bits : σ → Bool}
    (net : Represents N cell aux siteID edgeID portID F bits) (code : ∀ c, (F.cells c).val = c.val)
    (wordFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^digit)
    (original : Fin dir.entries → N.Site) (live : Fin (dir.teams*dir.sites) → Port)
    (origin base gap extent : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (f : BroadcastFrame) (a : Stripe) (L : Pins.Layout) (P : Pins.ProcessorFields L)
    (g : GeometryOutput.Layout) (work start : ℕ) (src : Fin u → ℕ)
    (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool)
    (fit : f.Fits w (pub 0).val) (space : a.Fits f w (pub 0).val)
    (placed : GeometryOutput.Placement pub g work start a.dense src t)
    (input : PhysicalInput pub m f a L P g work start src t x)
    (bounds : dir.DestinationBounds) (teams : 0 < dir.teams) (fields : 0 < dir.fields)
    (siteCount : dir.processors ≤ dir.sites) (originals : dir.entries ≤ dir.teams*dir.sites)
    (capacity : ∀ c, suppliedSize N cell c+gap+dir.entries*dir.description ≤ extent)
    (before : (pub 0).val+92 < base) (reserve : base+7*dir.candidates ≤ origin)
    (room : let v := bases origin wires cells dir.entries
      Directory.ISA.wordBound (Directory.ISA.placementBound dir v.privatePairs v.livePairs extent) < 2^w)
    (emission : ∀ gm, GeometryOutput.Result (a.image f.stride m (a.words*w)) gm g work start t x →
      Image F (siteID ∘ original) (portID ∘ live) bits origin (readings gm) ∧
      Header (pub 0).val origin wires cells dir.entries (readings gm) ∧
      Directory.ISA.frameLayout (readings pub) (readings gm) = dir ∧
      frameField (readings pub) (readings gm) 8 = base ∧
      readings gm (readings gm ((pub 0).val+92)+8) = gap ∧ readings gm ((pub 0).val+92)+8 < 2^w)
    (z dim selectorBits : ℕ) (p : ScheduleClock.Placements)
    (group : ∀ gm mid v,
      GeometryOutput.Result (a.image f.stride m (a.words*w)) gm g work start t x →
      (privateLayout (pub 0).val origin wires cells dir.entries dir.description gap).Image
        (readings gm) dir.entries (readings mid) →
      let d := bases origin wires cells dir.entries
      let result := Directory.ISA.publish mid (pub 0).val base
        (dir.directory (Directory.ISA.placement (readings mid) d.privatePairs) (Directory.ISA.placement (readings mid) d.livePairs))
      ScheduleClock.AtEntries pub mac (ScheduleClock.passes pub mac z dim selectorBits result p) v result)
    (r : Returns (beforeRoute epochPlacement (scheduleGroups dim selectorBits)) pub mac s m) :
    ∃ gm mid : Memory w, GeometryOutput.Result (a.image f.stride m (a.words*w)) gm g work start t x ∧
      (privateLayout (pub 0).val origin wires cells dir.entries dir.description gap).Image
        (readings gm) dir.entries (readings mid) ∧
      let d := bases origin wires cells dir.entries
      let result := Directory.ISA.publish mid (pub 0).val base
        (dir.directory (Directory.ISA.placement (readings mid) d.privatePairs) (Directory.ISA.placement (readings mid) d.livePairs))
      let labels := LabelIndex.layout (pub 0).val (readings result)
      traceCost r.val.1 ≤ GeometryAdviceRate.ticks t.size u o b w +
        ScheduleClock.beforeDirectory dir.teams dir.sites dir.entries +
        ScheduleClock.descriptorTicks labels (readings result) z p.header.a p.groups p.teams +
        ScheduleClock.declarationTicks (p.header.decoder p.broadcast) dim selectorBits := by
  obtain ⟨v,gm,gs,rest,events,geometry,tail⟩ := Runs.seq_iff.mp ((before_iff dim selectorBits).mp r.property)
  obtain ⟨t₀,dm,ds,ss,rfl,directory,schedule⟩ := Runs.seq_iff.mp tail
  obtain ⟨_,cg,result⟩ := geometry_return_cost pub mac s m f a L P g work start src t x fit space placed input ⟨(gs,v,gm),geometry⟩
  obtain ⟨img,hdr,shape,dest,readGap,controlRoom⟩ := emission gm result
  obtain ⟨es,fs,z₀,t₁,mid,_,pref,_,run,ct,_⟩ := img.publish_directory dir N cell aux siteID edgeID portID F
    net code wordFit original live origin base gap extent pub mac v gm hdr shape dest readGap controlRoom
    before reserve bounds teams fields siteCount originals capacity room
  obtain ⟨events',bank',mem'⟩ := directory.unique_of_deterministic (by decide) run
  subst dm
  have sched := ScheduleClock.scheduleGroups_traceCost pub mac z dim selectorBits p (group gm mid t₀ result pref) schedule
  refine ⟨gm,mid,result,pref,?_⟩
  rw [events,events']
  change traceCost gs ≤ _ at cg
  have scan : traceCost (es++fs) ≤ ScheduleClock.beforeDirectory dir.teams dir.sites dir.entries := by
    simpa only [PackedHistoryCircuit.deliveryScanTicks,ScheduleClock.beforeDirectory,Nat.add_assoc] using ct
  simp only [traceCost,VPVNP.RAMBuckets.cost_append] at cg scan sched ⊢
  omega

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeCalibratedWindow
section
/-! # Residual clock from the calibrated §11 evaluator allowance -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CompactMachine CellMacro.Generator
open BorderVNP.Cube BorderVNP.Cube.Tally ScheduleClock

variable {dim box lanes selectors symbols w k : ℕ}
variable (id : TableEntry dim box lanes selectors symbols → ℕ)
variable (pub : Arg → Word w) (routines : TeamOpcode.Macros w 8) (gen : Fragment IO) (n : ℕ)
variable (s : Bank w) (m : Memory w)
variable (pins : (Fin k → Bool) ≃ Pins.Return pub (install gen n routines) s m)

/-- Use the physical complete allowance, with independent pre- and post-call cube charges.
The remaining arguments are the measured return bounds of the five native phases, at their
actual chronological boundaries. The resulting window feeds the signed product at the
processor's true residual clock. -/
def SignedStageWindow.ofPhaseAllowance
    (used limit core geometry fixed R V entries cells bundles desc decl cables cubeUnits F H
      publicWords powers exterior rectangle reader : ℕ)
    (bound : completeAllowance core geometry fixed R V entries cells bundles desc decl cables cubeUnits
      (2*F) H w publicWords powers exterior (rectangle+reader) ≤ limit) :=
  let c := phaseCharges core geometry fixed R V entries cells bundles desc decl cables cubeUnits F H w
    publicWords powers exterior rectangle reader
  SignedStageWindow.ofCharges id pub routines gen n s m pins used limit c.core c.before c.argumentsCalls c.finish c.reader
    ((sum_le_completeAllowance core geometry fixed R V entries cells bundles desc decl cables cubeUnits F H w
      publicWords powers exterior rectangle reader).trans bound)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOriginalRowDenseEpoch
section
/-! # Physical sparse row arrays on the sorted site factory's exact histograms -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.RowTrace

open Cover Crossing Shortening Adaptive Packing Epoch Epoch.Round CellEntries PublicCapacity
open PackedHistoryCircuit
open scoped Classical BorderVNP.Epoch.Cube

variable {D m d : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {M : Normalized.SiteMachine S d P bits}
    {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
    {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}
    (run : Normalized.SiteExecution S M input route)

omit [NeZero D] in
/-- The capacity of the site-only lookup is exactly the site component of
the public recurrence that also reserves the cable bands. -/
theorem capacities_eq (fan : ℕ) (seeds : ℕ → ℕ) (base : Shape) (n : ℕ) :
    capacities e fan base.sites seeds n = (combineRows e fan seeds base n).sites := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change StaticRows.siteCapacity e (fan*capacities e fan base.sites seeds n) (seeds n) =
      StaticRows.siteCapacity e (fan*(combineRows e fan seeds base n).sites) (seeds n)
    rw [ih]

variable {s : Shape}

/-- Actual rows of an installed leaf, including the equality sites inserted
by the dense site schedule's initial routes. -/
noncomputable def denseInstalledRows (i : Fin (S.fanIn^S.rounds)) (old : Rows s (input i).layout) :
    Rows (s.subdivide ⌈S.budget/S.radius⌉₊) (run.flat i).val.pack.layout := by
  let a := run.initialSites i
  let orig := sameRows (congrArg Pack.layout (run.originalPack i).symm) old
  exact sameRows (congrArg (fun p => p.pack.layout) a.realizes.symm) (orig.siteRoutes a.routes S.radius)

/-- Initial subdivision in the actual dense execution keeps an original
attachment's integer row. -/
theorem denseInstalledRows_attach (i : Fin (S.fanIn^S.rounds)) (old : Rows s (input i).layout) (p : P) :
    ((denseInstalledRows run i old).site ((run.flat i).val.pack.layout.attach p)).val =
      (old.site ((input i).layout.attach p)).val := by
  let a := run.initialSites i
  let orig := sameRows (congrArg Pack.layout (run.originalPack i).symm) old
  let sub := orig.siteRoutes a.routes S.radius
  refine (congrArg Fin.val (sameRows_attach (congrArg (fun p => p.pack.layout) a.realizes.symm) sub p)).trans ?_
  exact congrArg Fin.val (sameRows_attach (congrArg Pack.layout (run.originalPack i).symm) old p)

variable (base : Shape) (seeds : ℕ → ℕ)
    (seed : ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level d (i.val+1)+1)) × (S.source.asPath.pattern i).Bin) ↪ Fin (seeds i.val))

/-- The stable sparse edge IDs through both physical sorts of a normalized
stage. Old-band, hook and seed edges use the actual sorted allocator. -/
noncomputable def denseEdges :
    (n : ℕ) → (hn : n ≤ S.rounds) → (flat : Fin (S.fanIn^n) → S.State d P bits 0) →
    (∀ i, (flat i).val.pack.layout.Edge ↪ Fin base.edges) →
    (q : (M.F.system.histories n hn (leavesEquiv S.fanIn _ n flat)).Index) →
    (state M.F.system n hn (leavesEquiv S.fanIn _ n flat) q).val.pack.layout.Edge ↪
      Fin (combineRows e S.fanIn seeds base n).edges
  | 0, _, _, rows, _ => rows 0
  | n+1, hn, flat, rows, q => by
    let hl := Nat.lt_of_succ_le hn
    let i : Fin S.rounds := ⟨n,hl⟩
    let f := fun j : Fin S.fanIn => fun x => flat (copyIndex S.fanIn n (j,x))
    let c := fun j : Fin S.fanIn => state M.F.system n hl.le (leavesEquiv S.fanIn _ n (f j)) (q.1 j)
    let st := M.F.stage i c
    let old := PublicParallel.parallelName
      (fun j => denseEdges n hl.le (f j) (fun x => rows (copyIndex S.fanIn n (j,x))) (q.1 j))
    let actual := (Names.denseSlot (Normalized.raw fun j => (c j).val).layout st.slot).symm.toEmbedding.trans old
    let out := StaticRows.outputRows e st.input st.label st.perm st.orient (0,false) q.2 actual (seed i)
    let after := (M.after i c st q.2).number
    change (M.F.advance i c q.2).val.pack.layout.Edge ↪ _
    rw [M.stored i c q.2]
    exact (Names.denseSlot (st.result e q.2).pack.layout after).symm.toEmbedding.trans out

/-- The public site's exact row and the true cable's stable sparse ID at
every terminal histogram of the normalized site epoch. -/
noncomputable def denseEpochDirectory (rows : ∀ i, Rows base (input i).layout) (q : Fin run.expansion.terms) :
    Rows (combineRows e S.fanIn seeds (base.subdivide ⌈S.budget/S.radius⌉₊) S.rounds)
      (run.expansion.pack q).layout := by
  let sub := base.subdivide ⌈S.budget/S.radius⌉₊
  let initial := fun i => denseInstalledRows run i (rows i)
  let step := normalized e sub.sites seeds seed M.F (DenseSiteReplay.storage M)
  exact ⟨(historyRows step S.rounds le_rfl run.flat (fun i => (initial i).site) (run.enum q)).trans
    (finCongr (capacities_eq (e := e) S.fanIn seeds sub S.rounds)).toEmbedding,
    denseEdges (M := M) sub seeds seed S.rounds le_rfl run.flat (fun i => (initial i).edge) (run.enum q)⟩

/-- Every public port in the attained sorted epoch is at the original row
plus the predetermined offsets of its row-major leaf digits. -/
theorem denseEpochDirectory_attach (rows : ∀ i, Rows base (input i).layout) (q : Fin run.expansion.terms)
    (u : Fin (S.fanIn^S.rounds)) (p : P) :
    ((denseEpochDirectory run base seeds seed rows q).site ((run.expansion.pack q).layout.attach (u,p))).val =
      flatOffset (fun level j => j.val * capacities e S.fanIn
        (base.subdivide ⌈S.budget/S.radius⌉₊).sites seeds level) S.rounds u +
        ((rows u).site ((input u).layout.attach p)).val := by
  let sub := base.subdivide ⌈S.budget/S.radius⌉₊
  let initial := fun i => denseInstalledRows run i (rows i)
  let step := normalized e sub.sites seeds seed M.F (DenseSiteReplay.storage M)
  exact (flat_attach step S.rounds le_rfl run.flat (fun i => (initial i).site) (run.enum q) u p).trans
    (congrArg (_ + ·) (denseInstalledRows_attach run u (rows u) p))

end Diagonal.ExternalSew.RowTrace

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOriginalRowOuter
section
/-! # Fixed numeric host lookup through all outer sorted site epochs

The row allocated to an original public port is computed from the initial
site row and the leaf digits in each epoch's padded schedule. The complete
site and cable directories use the measured dense factory's own branch index.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.RowTrace

open Cover Crossing Shortening Adaptive Packing Packing.PhysicalEpochs Epoch Epoch.Round CellEntries PublicCapacity
open PackedHistoryCircuit
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)

/-- Actual seed rectangle size for a given outer level and inner round. -/
noncomputable def seedCount (start t n : ℕ) :=
  if hi : n < S.rounds then
    Fintype.card ((Cube D → Deck (S.level (start-S.drop*(t+1)-1) (n+1)+1)) ×
      (S.source.asPath.pattern ⟨n,hi⟩).Bin)
  else 0

/-- The seed names are fixed before the profile, in the full public rectangle. -/
noncomputable def seedNumber (start t : ℕ) (i : Fin S.rounds) :
    ((Cube D → Deck (S.level (start-S.drop*(t+1)-1) (i.val+1)+1)) ×
      (S.source.asPath.pattern i).Bin) ↪ Fin (seedCount S start t i.val) :=
  (Fintype.equivFin _).toEmbedding.trans (finCongr (by simp only [seedCount,dite_eq_left i.isLt])).toEmbedding

/-- The scheduled padded site and cable dimensions at an outer boundary. -/
noncomputable abbrev outerShape (start : ℕ) (initial : Shape) :=
  epochRows e S.fanIn S.rounds ⌈S.budget/S.radius⌉₊ (seedCount S start) initial

/-- Fixed child offset of a given outer epoch, computed from the inner child
digits and the same public row capacities used by the dense program. -/
noncomputable def outerOffset (start : ℕ) (initial : Shape) (t : ℕ) (u : Fin (S.fanIn^S.rounds)) :=
  let base := (outerShape S start initial t).subdivide ⌈S.budget/S.radius⌉₊
  flatOffset (fun j (i : Fin S.fanIn) => i.val*capacities e S.fanIn base.sites (seedCount S start t) j) S.rounds u

variable {S} (program : Factory.Dense.Programs S) {start T : ℕ}
    (deep : (Factory.ofDenseSchedule program).floor+1+(Factory.ofDenseSchedule program).drop*T ≤ start)
    (initial : Shape)

/-- The actual rows produced by one physical sorted epoch, together with its
numeric lookup for every supplied original port. -/
noncomputable def stageRows {t : ℕ} (ht : t < T)
    (c : Fin (Factory.ofDenseSchedule program).fan → (Factory.ofDenseSchedule program).State bits start t)
    (rows : ∀ j, Rows (outerShape S start initial t) (c j).pack.layout) :
    ∀ q : ((Factory.ofDenseSchedule program).epoch deep t c).Index,
      {s : Rows (outerShape S start initial (t+1))
          (((Factory.ofDenseSchedule program).epoch deep t c).term q).pack.layout //
        ∀ i p, (s.site ((((Factory.ofDenseSchedule program).epoch deep t c).term q).pack.layout.attach (i,p))).val =
          outerOffset S start initial t i + ((rows i).site ((c i).pack.layout.attach p)).val} := by
  unfold Factory.epoch
  rw [dite_eq_left ht]
  intro q
  let run := DenseTerminal.execution program deep ht c
  exact ⟨denseEpochDirectory run _ (seedCount S start t) (seedNumber S start t) rows q,
    denseEpochDirectory_attach run _ (seedCount S start t) (seedNumber S start t) rows q⟩

variable (bottom : (Factory.ofDenseSchedule program).State bits start 0)
    (rows : Rows initial bottom.pack.layout)

/-- Replay all selected sparse row embeddings along the actual outer history. -/
noncomputable def outerDirectory :
    (n : ℕ) → n ≤ T → (q : ((Factory.ofDenseSchedule program).histories deep bottom n).Index) →
    Rows (outerShape S start initial n) (((Factory.ofDenseSchedule program).histories deep bottom n).term q).pack.layout
  | 0, _, _ => rows
  | n+1, hn, q =>
    (stageRows program deep initial (Nat.lt_of_succ_le hn)
      (fun j => ((Factory.ofDenseSchedule program).histories deep bottom n).term (q.1 j))
      (fun j => outerDirectory n (Nat.le_of_succ_le hn) (q.1 j)) q.2).val

/-- Arithmetic evaluation of the original port row in the true attained
terminal directory. All quantities on the right precede the history index. -/
theorem outerDirectory_attach (n : ℕ) (hn : n ≤ T)
    (q : ((Factory.ofDenseSchedule program).histories deep bottom n).Index)
    (p : Port (Factory.ofDenseSchedule program).fan P n) :
    let F := Factory.ofDenseSchedule program
    let z := portEquiv F.fan P n p
    ((outerDirectory program deep initial bottom rows n hn q).site
      (((F.histories deep bottom n).term q).pack.layout.attach p)).val =
      flatOffset (outerOffset S start initial) n z.1 + (rows.site (bottom.pack.layout.attach z.2)).val := by
  induction n with
  | zero => exact (Nat.zero_add _).symm
  | succ n ih =>
    rcases p with ⟨i,p⟩
    let F := Factory.ofDenseSchedule program
    let H := F.histories deep bottom n
    let hl := Nat.lt_of_succ_le hn
    let c := fun j : Fin F.fan => H.term (q.1 j)
    let old := fun j : Fin F.fan => outerDirectory program deep initial bottom rows n hl.le (q.1 j)
    have he := (stageRows program deep initial hl c old q.2).property i p
    have hi := ih hl.le (q.1 i) p
    dsimp only at hi ⊢
    refine he.trans ((congrArg (outerOffset S start initial n i + ·) hi).trans ?_)
    let z := portEquiv F.fan P n p
    let f := outerOffset S start initial
    let leaf := (rows.site (bottom.pack.layout.attach z.2)).val
    change f n i + (flatOffset f n z.1 + leaf) = flatOffset f (n+1) (copyIndex F.fan n (i,z.1)) + leaf
    exact (Nat.add_assoc ..).symm.trans (congrArg (· + leaf) (flatOffset_succ f n i z.1).symm)

/-- The numeric ID of the retained original attachment can be computed
without reading a history bit. The left side follows the true compressed
host map and the real sparse row table for that history. -/
theorem retained_name (q : ((Factory.ofDenseSchedule program).histories deep bottom T).Index)
    (u : Fin ((Factory.ofDenseSchedule program).fan^T)) (p : P) :
    let host := denseOuterHosts program deep bottom q
    ((outerDirectory program deep initial bottom rows T le_rfl q).site (host.site ⟨u,bottom.pack.layout.attach p⟩)).val =
      flatOffset (outerOffset S start initial) T u + (rows.site (bottom.pack.layout.attach p)).val := by
  let F := Factory.ofDenseSchedule program
  let lookup (z : Fin (F.fan^T) × P) :=
    flatOffset (outerOffset S start initial) T z.1 + (rows.site (bottom.pack.layout.attach z.2)).val
  let host := denseOuterHosts program deep bottom q
  let dir := outerDirectory program deep initial bottom rows T le_rfl q
  exact (congrArg (fun v => (dir.site v).val) (host.attach (u,p)).symm).trans
    ((outerDirectory_attach program deep initial bottom rows T le_rfl q ((portEquiv F.fan P T).symm (u,p))).trans
      (congrArg lookup ((portEquiv F.fan P T).apply_symm_apply (u,p))))

end Diagonal.ExternalSew.RowTrace

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewNumericName
section
/-! # History-independent numeric site names in the exterior field writer

The team selects a bottom group by division by the copy count. The block number
is the original row in that group's deck enumeration. Each enclosing public
epoch adds the fixed offsets of its child rectangles. Encoding that sum with
the original site column gives the pointer bits of the actual sewn fields.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.RowTrace

open Cover Crossing Shortening Adaptive Packing Packing.PhysicalEpochs Packing.DeckGrid
open PackedHistoryCircuit Epoch Epoch.Round CellEntries PublicCapacity TeamContraction
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} (program : Factory.Dense.Programs S)
    {R r t pins link inner n : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes gridDepth : ℕ)
    (order : Fin (GridHosts.tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2)))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {start T copies : ℕ}
    (deep : (Factory.ofDenseSchedule program).floor+1+(Factory.ofDenseSchedule program).drop*T ≤ start)
    (count : (Factory.ofDenseSchedule program).fan^T*copies = R+1)

/-- The fixed reserved rectangles of the actual grouped deck grid. -/
noncomputable abbrev bottomShape (axes gridDepth : ℕ) :=
  gridShape (GridHosts.tileCount axes gridDepth) (Fintype.card (Direction axes))

/-- The actual grouped bottom grid uses the supplied tile order for its site
names and the tile/direction product for its cable names. -/
noncomputable def groupedGridRows (copies : ℕ) :
    Rows (bottomShape axes gridDepth) ((wiredGrid G axes gridDepth order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth) order copies) where
  site := order.symm.toEmbedding
  edge := ((Equiv.prodCongr order.symm (Fintype.equivFin (Direction axes))).trans finProdFinEquiv).toEmbedding

variable (bottom : (Factory.ofDenseSchedule program).State
    (fun _ : Fin (GridHosts.tileCount axes gridDepth) => copies*GridHosts.inputBlockWidth r n axes gridDepth) start 0)
    (installed : bottom.pack.layout = (wiredGrid G axes gridDepth order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth) order copies)

/-- The initial public row of a supplied tile is exactly its tile ordinal. -/
theorem bottom_row (i : Fin (GridHosts.tileCount axes gridDepth)) :
    (sameRows installed.symm (groupedGridRows G axes gridDepth order position copies)).site (bottom.pack.layout.attach i) = i :=
  (sameRows_attach installed.symm _ i).trans (order.symm_apply_apply i)

/-- The complete final site and cable row embeddings on a selected branch
above the actual installed deck grid. -/
noncomputable def gridDirectory (q : ((Factory.ofDenseSchedule program).histories deep bottom T).Index) :=
  outerDirectory program deep (bottomShape axes gridDepth) bottom
    (sameRows installed.symm (groupedGridRows G axes gridDepth order position copies)) T le_rfl q

/-- The concrete block-host map used by the normalized factory's sewn term. -/
noncomputable def gridHosts (q : ((Factory.ofDenseSchedule program).histories deep bottom T).Index) :=
  let F := Factory.ofDenseSchedule program
  let L := (flattenPack T ((F.histories deep bottom T).term q).pack).layout
  let retained := (Retains.parallel fun _ : Fin (F.fan^T) => Retains.ofEq installed.symm).trans
    (denseOuterHosts program deep bottom q)
  GridHosts.blockHosts G axes gridDepth order position (F.fan^T) copies count L retained

/-- The numeric row of every true original block host is computed from
the initial block ordinal and the fixed outer child digits, independently
of the selected motions and histograms. -/
theorem grid_host_row (q : ((Factory.ofDenseSchedule program).histories deep bottom T).Index)
    (u : Fin (R+1)) (i : Fin (GridHosts.tileCount axes gridDepth)) :
    ((gridDirectory program G axes gridDepth order position deep bottom installed q).site
      ((gridHosts program G axes gridDepth order position deep count bottom installed q).host (u,i.val))).val =
      flatOffset (outerOffset S start (bottomShape axes gridDepth)) T
        (GridHosts.teamBlocks ((Factory.ofDenseSchedule program).fan^T) copies count u).1 + i.val := by
  let F := Factory.ofDenseSchedule program
  let group := (GridHosts.teamBlocks (F.fan^T) copies count u).1
  let base := sameRows installed.symm (groupedGridRows G axes gridDepth order position copies)
  let ret := Retains.ofEq installed.symm
  let final := denseOuterHosts program deep bottom q
  let code := (gridDirectory program G axes gridDepth order position deep bottom installed q).site
  have hb : ret.site (GridHosts.baseHost (S := Fin axes → Deck (gridDepth+2)) order i.val) = bottom.pack.layout.attach i :=
    (congrArg ret.site (GridHosts.baseHost_val order i)).trans (ret.attach i).symm
  refine (congrArg (fun v => (code (final.site ⟨group,v⟩)).val) hb).trans ?_
  exact (retained_name program deep (bottomShape axes gridDepth) bottom base q group i).trans
    (congrArg (_ + ·) (congrArg Fin.val (bottom_row program G axes gridDepth order position bottom installed i)))

/-- The public integer code used by the exterior pointer columns. It has
no history argument. Indices beyond the address rectangles receive zero. -/
noncomputable def originalNumericName (S : Normalized.SiteSchedule e) (start T copies : ℕ)
    (initial : Shape) {d : ℕ} (codes : Fin (outerShape S start initial T).sites ↪ Fin (2^d))
    (team block : ℕ) : ℕ :=
  if hu : team/copies < (S.fanIn^S.rounds)^T then
    let row := flatOffset (outerOffset S start initial) T ⟨team/copies,hu⟩ + block
    if hr : row < (outerShape S start initial T).sites then (codes ⟨row,hr⟩).val else 0
  else 0

/-- Exact host-name agreement required by the Boolean sewn-field representation
on every original team and block. The site code table is fixed in advance. -/
theorem originalNumericName_host {d : ℕ} (codes :
    Fin (outerShape S start (bottomShape axes gridDepth) T).sites ↪ Fin (2^d))
    (q : ((Factory.ofDenseSchedule program).histories deep bottom T).Index)
    (u : Fin (R+1)) (i : ℕ) (hi : i < GridHosts.tileCount axes gridDepth) :
    originalNumericName S start T copies (bottomShape axes gridDepth) codes u.val i =
      (codes ((gridDirectory program G axes gridDepth order position deep bottom installed q).site
        ((gridHosts program G axes gridDepth order position deep count bottom installed q).host (u,i)))).val := by
  let F := Factory.ofDenseSchedule program
  let group := (GridHosts.teamBlocks (F.fan^T) copies count u).1
  let initial := bottomShape axes gridDepth
  let v := (gridDirectory program G axes gridDepth order position deep bottom installed q).site
    ((gridHosts program G axes gridDepth order position deep count bottom installed q).host (u,i))
  have hv : v.val = flatOffset (outerOffset S start initial) T group + i :=
    grid_host_row program G axes gridDepth order position deep count bottom installed q u ⟨i,hi⟩
  have hu : u.val/copies < (S.fanIn^S.rounds)^T := group.isLt
  have hr : flatOffset (outerOffset S start initial) T group+i < (outerShape S start initial T).sites :=
    hv ▸ v.isLt
  unfold originalNumericName
  rw [dite_eq_left hu]
  change (if h : flatOffset (outerOffset S start initial) T group+i < _ then
    (codes ⟨flatOffset (outerOffset S start initial) T group+i,h⟩).val else 0) = (codes v).val
  rw [dite_eq_left hr]
  exact congrArg (fun z => (codes z).val) (Fin.ext hv.symm)

end Diagonal.ExternalSew.RowTrace

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSeedLiteralMatrix
section
/-! # Original private descriptions on the row-major signed directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseTable

open VPVNP

/-- The label printed on a real private sidecar is its coordinate in the
numbered coefficient table of the live reader. -/
noncomputable def signedLiteralCode {k s : ℕ} (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) :
    GrammarLabel (Fin (k+1) × Bool) (State (Fin (k+1) × Bool) s) (k+1) ↪ ℕ :=
  (numberedLabelEquiv ord k s).toEmbedding.trans Fin.valEmbedding

theorem signedLiteralCode_bound {k s : ℕ} (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (p : GrammarLabel (Fin (k+1) × Bool) (State (Fin (k+1) × Bool) s) (k+1)) :
    signedLiteralCode ord p < Fintype.card (GrammarLabel (Fin (k+1) × Bool) (State (Fin (k+1) × Bool) s) (k+1)) := by
  rw [Fintype.card_congr (numberedLabelEquiv ord k s),Fintype.card_fin]
  exact (numberedLabelEquiv ord k s p).isLt

end ParseTable

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse Cover TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace
open Shortening.PublicCapacity
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar TeamScales
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner n Edge}
    {len : Fin n} {D axes d : ℕ} {ord : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    {state : Fin g} (W : WiredWitness G len D axes d ord state)
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np) (copies : ℕ)

local notation "tiles" => GridHosts.tileCount axes d
local notation "cap" => seedBoxCapacity n r axes d (Fintype.card (Direction axes))
local notation "body" => BottomGridBank.bodyBudget cap
local notation3 (prettyPrint := false) "channels" => (groupedGridRows G axes d ord pos copies).edge
local notation3 (prettyPrint := false) "groups" => (Equiv.refl (Fin tiles)).toEmbedding

/-- A private entry is indexed by the original outer batch and tile, each of
which contains a bundle of copies of the same immutable factor description. -/
noncomputable def seedLiteralMatrix (bundles H : ℕ) :
    Fin (bundles*tiles) → Fin (seedDescriptionWidth n r axes d H body) → Bool :=
  fun j => W.seedTape pos code sites edges ports channels groups (ord (finProdFinEquiv.symm j).2) H

/-- The live private factor list addressed by each original directory entry. -/
noncomputable def seedLiteralFactors (bundles : ℕ) (j : Fin (bundles*tiles)) :=
  W.seedStored pos code sites edges ports channels groups (ord (finProdFinEquiv.symm j).2)

variable {bundles factor hw : ℕ} (j : Fin (bundles*GridHosts.tileCount axes d)) (mem : BurstRAM.Memory hw) (slot : ℕ)

/-- Reading the reserved slot of this matrix returns the true factor body
and the exact ordered report labels, bit places and local addresses of the
original tile. The proof applies to every copy of the tile and every reader. -/
theorem seedLiteralMatrix_decoded (hr : 1 ≤ r) (hg : g ≤ r) (hf : 8 ≤ factor) (small : cap ≤ n)
    (lengthRoom : seedDescriptionWidth n r axes d (factor*logWidth r n) body ≤ n)
    (bounded : ∀ z, code z < Fintype.card (GrammarLabel (Fin n × Bool) (Fin g) n))
    (received : ∀ u : Fin (seedDescriptionWidth n r axes d (factor*logWidth r n) body),
      (mem (slot+u.val)).val = (W.seedLiteralMatrix pos code sites edges ports copies bundles (factor*logWidth r n) j u).toNat) :
    let H := factor*logWidth r n
    let c := ord (finProdFinEquiv.symm j).2
    let fs := W.seedLiteralFactors pos code sites edges ports copies bundles j
    let ps := W.seedPositions pos code sites edges ports c
    (RoutingISA.CellPacket.Chunk.box slot H (Packet.Source.boxBody fs)).Stored (fun a => (mem a).val) ∧
      DiagonalTallyBits.WordsAt mem (slot+H+body) (TallySidecar.words H ps) ∧
      (TallySidecar.words H ps).map TapeWord.value = TallySidecar.fields ps :=
  W.seedTape_decoded pos code sites edges ports channels groups _ mem slot hr hg hf small lengthRoom bounded received

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSeedLiteralReportRoom
section
/-! # Native report arithmetic on a delivered original signed descriptor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse Cover TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace
open Shortening.PublicCapacity
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar TeamScales
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner n Edge}
    {len : Fin n} {D axes d : ℕ} {ord : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    {state : Fin g} (W : WiredWitness G len D axes d ord state)
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np) (copies : ℕ)

local notation "tiles" => GridHosts.tileCount axes d
local notation "cap" => seedBoxCapacity n r axes d (Fintype.card (Direction axes))
local notation "body" => BottomGridBank.bodyBudget cap
local notation3 (prettyPrint := false) "channels" => (groupedGridRows G axes d ord pos copies).edge
local notation3 (prettyPrint := false) "groups" => (Equiv.refl (Fin tiles)).toEmbedding

open DiagonalTallyCellReports Inherited
local notation "oneCopy" => seedSiteCapacity n r axes d

/-- All original body bytes, report fields and staged lanes fit at their
physical origin. Only the assigned header and its retained absolute end
address are needed from placement. The choice of report uses is arbitrary. -/
theorem seedLiteralReport_siteRoom {bundles factor hw : ℕ} (j : Fin (bundles*tiles))
    (b : ReportBundle) (layout : ReportLayout)
    (hr : 1 ≤ r) (hg : g ≤ r) (hf : 8 ≤ factor) (small : cap ≤ n)
    (bounded : ∀ z, code z < Fintype.card (GrammarLabel (Fin n × Bool) (Fin g) n))
    (fieldWidth : layout.fieldWidth=factor*logWidth r n) (bodyWidth : layout.bodyCap=body)
    (bodyEq : b.factors=W.seedLiteralFactors pos code sites edges ports copies bundles j)
    (sidecar : b.positions=W.seedPositions pos code sites edges ports (ord (finProdFinEquiv.symm j).2))
    (capRoom : oneCopy ≤ b.header.cap)
    (origin : b.header.orig = 3*oneCopy+incoming (W.seedGrouped pos) (ord (finProdFinEquiv.symm j).2))
    (endAddr : b.header.boxBase+(b.header.orig+b.header.cap)<2^hw) :
    b.SiteRoom layout hw (seedDescriptionWidth n r axes d (factor*logWidth r n) body) := by
  let c := ord (finProdFinEquiv.symm j).2
  let start := 3*oneCopy+incoming (W.seedGrouped pos) c
  let ps := W.seedPositions pos code sites edges ports c
  have length : ps.length ≤ oneCopy := W.seedPositions_length pos code sites edges ports c
  have marked : b.positions.length ≤ b.header.cap := sidecar ▸ length.trans capRoom
  refine ⟨?_,?_,?_,marked,?_,?_⟩
  · rw [bodyEq,bodyWidth]
    exact W.seedBody_room pos code sites edges ports channels groups c
  · rw [fieldWidth,bodyWidth,sidecar]
    exact sidecar_room _ _ ps length
  · rw [fieldWidth,sidecar]
    exact W.seedPositions_fit pos code sites edges ports c hr hg hf small bounded
  · omega
  · intro i hi
    have hj : i < ps.length := by
      simpa only [sidecar] using hi
    have rel : (ps[i]).stagedReportRel=start+i :=
      (W.sidecarEquiv_fields pos code sites edges ports c start ⟨i,hj⟩).2.2
    have val : b.relative i=start+i := by
      unfold ReportBundle.relative
      rw [sidecar]
      change ((ps[i]?).map TallySidecar.Position.stagedReportRel).getD 0 = _
      rw [List.getElem?_eq_getElem hj]
      exact rel
    rw [val,← show b.header.orig = start from origin]
    omega

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedNativeReportMarkBounds
section
/-! # Actual parameter and exponent indices on every original report sidecar -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse Cover TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace
open Shortening.PublicCapacity
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar TeamScales
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner n Edge}
    {len : Fin n} {D axes d : ℕ} {ord : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    {state : Fin g} (W : WiredWitness G len D axes d ord state)
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np) (copies : ℕ)


/-- Genuine original sidecars name finite exponent places. A place fits in the
bit *index* of a machine word, as required for the dynamic decoder shift. -/
theorem seedReport_marks {w : ℕ} (c : Fin axes → Deck (d+2))
    (hr : 0<r) (word : logWidth r n ≤ w) (label : ∀ s, code s<2^w) :
    ∀ p∈W.seedPositions pos code sites edges ports c, p.parameter<2^w ∧ p.place<w := by
  intro p hp
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
  let start := 3*seedSiteCapacity n r axes d+Inherited.incoming (W.seedGrouped pos) c
  let j := W.sidecarEquiv pos code sites edges ports c start i
  obtain ⟨param,place,_⟩ := W.sidecarEquiv_fields pos code sites edges ports c start i
  have room : r*(2*len.val+1)+1 ≤ 2*n*r := by
    have slots : 2*len.val+2 ≤ 2*n := by have := len.isLt; omega
    nlinarith [Nat.mul_le_mul_left r slots]
  have limited : Nat.clog 2 (r*(2*len.val+1)+1) ≤ logWidth r n := by
    rw [public_logWidth]
    exact Nat.clog_mono_right _ room
  exact ⟨param.symm ▸ label j.val.1,place.symm ▸ j.val.2.isLt.trans_le (limited.trans word)⟩

end Packing.DeckGrid.WiredWitness

namespace DiagonalTallyCellReports.ReportDirectory

/-- The native filtering and stable grouping preserve the concrete bounds on
all parameter names and shift amounts, including empty source and cell rows. -/
theorem sourceCells_marks {J C w : ℕ} (l : ReportLayout) (home : Fin J → Fin C) (payload : Fin J → ReportBundle)
    (team : ℕ) (owner bank supplied wire : ℕ → ℕ) (digits : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)
    (fields : ∀ j, ∀ p∈(payload j).positions, p.parameter<2^w ∧ p.place<w) :
    ∀ c∈sourceCells l home payload team owner bank supplied wire digits,
    ∀ b∈c.bundles, ∀ p∈b.positions, p.parameter<2^w ∧ p.place<w := by
  intro c hc b hb
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
  change b ∈ (Packing.BundleDirectory.sourceRows home i).map payload at hb
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
  exact fields j

end DiagonalTallyCellReports.ReportDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEnrichedDenseSiteReplay
section
/-! # Field-specialized replay on the enriched public site machine

The branch states can contain an entire assigned public pin vector, its sparse
directory and auxiliary metadata. The replay follows the very program that reads
these states. Its indices are the actual stored histograms of that program.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedSiteReplay

open Crossing Shortening Cover Epoch Epoch.Round Adaptive Packing PackedHistoryCircuit.Normalized
open scoped Classical BigOperators BorderVNP.Epoch.Cube

attribute [local instance] portFintype

universe u

variable {D m d exp : ℕ} [NeZero D] {K E P Team Param Gadget : Type} [Field K] [Field E]
  [Fintype P] [Fintype Team] [Fintype Param] {bits : P → ℕ} {e : PaidIdentity K D m}
  {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {A : ℕ → Type u} {view : S.GeometricView d P bits A}
  {F : S.EnrichedProgram d view} {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
  {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}
  (run : PackedHistoryCircuit.Normalized.SiteSchedule.EnrichedExecution F input route)

/-- Transport leaf factors and unary positions from the original network through
the equality subdivision stored in this enriched public machine state. -/
noncomputable def installed (i : Fin (S.fanIn^S.rounds)) (t : Tracked Team Param Gadget exp (input i).layout) :
    Tracked Team Param Gadget exp (view 0 (run.flat i)).pack.layout := by
  let data := run.initialSites i
  let original := sameStorage (congrArg Pack.layout (run.originalPack i).symm)
  let out := sameStorage (congrArg (fun p => p.pack.layout) data.realizes.symm)
  exact out.tracked ((original.tracked t).subdivide (data.routes.routes S.radius))

/-- Reading the tagged values through the true subdivision gives the original
specialized tensor for each supplied free-port tuple. -/
theorem installed_tensor (i : Fin (S.fanIn^S.rounds)) (t : Tracked Team Param Gadget exp (input i).layout)
    (values : Gadget → E) (x : Ports bits) :
    ((installed run i t).valued values).tensor x = (t.valued values).tensor x := by
  let data := run.initialSites i
  let original := sameStorage (congrArg Pack.layout (run.originalPack i).symm)
  let out := sameStorage (congrArg (fun p => p.pack.layout) data.realizes.symm)
  exact (out.tracked_tensor _ values x).trans
    (((original.tracked t).subdivide_tensor (data.routes.routes S.radius) values x).trans
      (original.tracked_tensor t values x))

/-- The actual sparse output cable IDs determine the physical dense save on every
enriched transition. The extra data in a branch are retained by the true `F.advance`. -/
noncomputable def storage (save : F.SaveNames) : DenseReplay.Saved F :=
  fun i c q => by
    rw [save.stored i c q]
    exact Storage.dense _ (save.number i c q)

variable (save : F.SaveNames) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (t : ∀ i, Tracked Team Param Gadget exp (input i).layout)

/-- The specialized terminal on an actual enriched-history index, before any
ordinal conversion. The same index addresses the terminal motion and pin transcript. -/
noncomputable def term (q : F.Hist run.flat) :
    Tracked (Fin (S.fanIn^S.rounds) × Team) Param Gadget exp (flattenPack S.rounds (F.terminal run.flat q).pack).layout :=
  Replay.publicFlat F.system (fun n a => (view n a).pack.layout)
    (DenseReplay.move F y hy pos (storage save)) S.rounds le_rfl run.flat
    (fun i => installed run i (t i)) q

/-- The complete product of the supplied leaf values is obtained by summing over
the actual full enriched histories, with all public pin and directory data attached. -/
theorem sum_terms (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (x : Ports (fun z : Fin (S.fanIn^S.rounds) × P => bits z.2)) :
    (∏ i, ((t i).valued values).tensor (fun p => x (i,p))) =
      ∑ q, ((term run save y hy pos t q).valued values).tensor x := by
  let leaf := fun i => installed run i (t i)
  refine Eq.trans (Finset.prod_congr rfl fun i _ =>
    (installed_tensor run i (t i) values (fun p => x (i,p))).symm) ?_
  exact Replay.publicFlat_sum F.system (fun n a => (view n a).pack.layout)
    (DenseReplay.move F y hy pos (storage save)) values (DenseReplay.move_exact F y hy pos (storage save) values lookup)
    S.rounds le_rfl run.flat leaf x

/-- Access the same terminal at the enumerated output ordinal, for clients
which operate on the public flat expansion. -/
noncomputable def ordinal (j : Fin run.expansion.terms) :
    Tracked (Fin (S.fanIn^S.rounds) × Team) Param Gadget exp (run.expansion.pack j).layout :=
  term run save y hy pos t (run.enum j)

/-- The finite output numbering preserves the entire enriched replay sum. -/
theorem sum_ordinals (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (x : Ports (fun z : Fin (S.fanIn^S.rounds) × P => bits z.2)) :
    (∏ i, ((t i).valued values).tensor (fun p => x (i,p))) =
      ∑ j, ((ordinal run save y hy pos t j).valued values).tensor x :=
  (sum_terms run save y hy pos t values lookup x).trans
    (run.enum.sum_comp (fun q => ((term run save y hy pos t q).valued values).tensor x)).symm

end Diagonal.CellEntries.EnrichedSiteReplay

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.W0049
section


-- SOURCE OAI.Computability.BorderVNP.PackedSubdivisionRelay
section
/-! # Intrinsic private program of an inserted subdivision relay

An interior site reads only the two physical words on its predecessor and successor
hops. Its sole sparse record equates their lanes at the intrinsic incidence addresses.
A successful relay has one work assignment and contributes the empty observation list.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Crossing CellSparse
open scoped Classical


variable {D ne np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (routes : N.WireRoutes)
local notation "G" => N.subdivide routes
variable (edgeID : (N.subdivide routes).Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (j : (e : N.Edge) × Fin (routes.interior e))

/-- Incoming hop at an interior subdivision site. -/
def leftHop : Incident G (.inr j) := ⟨⟨j.1,j.2.castSucc⟩,.inr (by simp [Network.subdivide])⟩

/-- Outgoing hop at the same subdivision site. -/
def rightHop : Incident G (.inr j) := ⟨⟨j.1,j.2.succ⟩,.inl (by simp [Network.subdivide])⟩

noncomputable def first := wireStart G edgeID portID (.inr j) (leftHop N routes j)
noncomputable def second := wireStart G edgeID portID (.inr j) (rightHop N routes j)

/-- Single compressed equality row for all bits of both adjacent hop words. -/
noncomputable def relayRecord : Record :=
  .equal 1 (N.width j.1) ⟨first N routes edgeID portID j,0,1⟩ ⟨second N routes edgeID portID j,0,1⟩

/-- Relay at birth, with no work or opaque tables and one compressed equality command. -/
noncomputable def relaySite : Site :=
  ⟨0,incoming G (.inr j),[],[[relayRecord N routes edgeID portID j]]⟩

/-- Complete intrinsic lineage of a subdivision relay, prior to any further retention. -/
noncomputable def relayLineage : Site.Lineage (incoming G (.inr j)) :=
  Site.Lineage.start (relaySite N routes edgeID portID j) rfl

/-- One public row, zero private boxes, and zero work slots per inserted site. -/
theorem relay_counts :
    (relayLineage N routes edgeID portID j).program.rows.length = 1 ∧
    (relayLineage N routes edgeID portID j).program.boxes.length = 0 ∧
    (relayLineage N routes edgeID portID j).program.work = 0 := by exact ⟨rfl,rfl,rfl⟩

/-- The finite scalar bank passes exactly when the two addressed hop words agree. -/
theorem relay_valid (bank : ℕ → Bool) :
    (relayRecord N routes edgeID portID j).Valid [] bank ↔
      ∀ k : Fin (N.width j.1),
        bank (wireStart G edgeID portID (.inr j) (leftHop N routes j)+k.val) =
        bank (wireStart G edgeID portID (.inr j) (rightHop N routes j)+k.val) := by
  simp only [relayRecord,Record.Valid,equalValid,Port.atBit,mul_zero,add_zero,mul_one,first,second]
  exact ⟨fun h k => h 0 (by decide) k.val k.isLt,fun h _ _ k hk => h ⟨k,hk⟩⟩

/-- A successful equality check contributes the empty observation. -/
theorem relay_observe (bank : ℕ → Bool) :
    (relaySite N routes edgeID portID j).observe bank =
      if (relayRecord N routes edgeID portID j).Valid [] bank then some [] else none := by
  rw [InheritedProfile.observe_empty_boxes _ rfl]
  simp [relaySite,Site.rows]

/-- Every accessed lane lies inside the intrinsic relay bank. -/
theorem relay_local : (relaySite N routes edgeID portID j).Local := by
  intro f g agree
  have hf := wireEnd_le G edgeID portID (.inr j) (leftHop N routes j)
  have hs := wireEnd_le G edgeID portID (.inr j) (rightHop N routes j)
  change first N routes edgeID portID j + N.width j.1 ≤ incoming G (.inr j) at hf
  change second N routes edgeID portID j + N.width j.1 ≤ incoming G (.inr j) at hs
  have eqn : (relayRecord N routes edgeID portID j).Valid [] f ↔ (relayRecord N routes edgeID portID j).Valid [] g := by
    rw [relay_valid,relay_valid]
    apply forall_congr'
    intro k
    have a : f (first N routes edgeID portID j+k.val) = g (first N routes edgeID portID j+k.val) := by
      apply agree; change _ < 0+incoming G (.inr j); have := k.isLt; omega
    have b : f (second N routes edgeID portID j+k.val) = g (second N routes edgeID portID j+k.val) := by
      apply agree; change _ < 0+incoming G (.inr j); have := k.isLt; omega
    exact (congrArg₂ (·=·) a b).to_iff
  rw [relay_observe,relay_observe,propext eqn]

variable (z : ∀ h : Incident (N.subdivide routes) (.inr j), Fin ((N.subdivide routes).width h.val) → Bool)
variable (x : ∀ p : Attached (N.subdivide routes) (.inr j), Fin (bits p.val) → Bool)

/-- Intrinsic word validity coincides with the old tensor's exact physical equality
factor, with all zero-width cases included. -/
theorem relay_valid_inputs (work : Fin 0 → Bool) :
    (relayRecord N routes edgeID portID j).Valid []
        (Inherited.bits work (inputWords G edgeID portID (.inr j) z x)) ↔
      z (leftHop N routes j) = z (rightHop N routes j) := by
  let input := inputWords G edgeID portID (.inr j) z x
  have reads (h : Incident G (.inr j)) (k : Fin ((N.subdivide routes).width h.val)) :
      Inherited.bits work input (wireStart G edgeID portID (.inr j) h+k.val) = z h k := by
    let ord := sourceOrder G edgeID portID (.inr j) (.inl ⟨h,k⟩)
    rw [←wireOrdinal G edgeID portID (.inr j) h k]
    have a : Inherited.bits work input ord.val = input ord := by simpa only [zero_add] using bits_right work input ord
    exact a.trans (inputWords_wire G edgeID portID (.inr j) z x h k)
  rw [relay_valid]
  constructor
  · intro good
    funext k
    exact (reads (leftHop N routes j) k).symm.trans ((good k).trans (reads (rightHop N routes j) k))
  · intro same k
    exact (reads (leftHop N routes j) k).trans ((congrFun same k).trans (reads (rightHop N routes j) k).symm)

/-- Each successful observation fiber is inhabited precisely for the empty sequence
on equal physical hops. Its work type has exactly one element. -/
theorem relay_fiber_nonempty (obs : List (Bool × Option ℕ)) :
    Nonempty ((relaySite N routes edgeID portID j).Fiber (inputWords G edgeID portID (.inr j) z x) obs) ↔
      z (leftHop N routes j) = z (rightHop N routes j) ∧ obs = [] := by
  constructor
  · rintro ⟨g⟩
    have hg := g.property
    rw [relay_observe] at hg
    split at hg
    · exact ⟨(relay_valid_inputs N routes edgeID portID j z x g.val).mp (by assumption),(Option.some.inj hg).symm⟩
    · contradiction
  · rintro ⟨he,rfl⟩
    refine ⟨⟨fun i => Fin.elim0 i,?_⟩⟩
    rw [relay_observe]
    apply ite_eq_left
    exact (relay_valid_inputs N routes edgeID portID j z x _).mpr he

/-- The native relay table equals the physical subdivision table, for arbitrary
original entries and any weight assigning one to the empty observation. -/
theorem relay_models {R : Type*} [AddCommMonoid R] [One R] (weight : List (Bool × Option ℕ) → R)
    (one : weight [] = 1) (table : N.Tables R) :
    (relaySite N routes edgeID portID j).Models G edgeID portID (.inr j) rfl weight
      (N.subdivideTables routes table) := by
  intro a p
  let input := inputWords G edgeID portID (.inr j) a p
  have term (g : Fin 0 → Bool) : ((relaySite N routes edgeID portID j).observe (Inherited.bits g input)).elim 0 weight =
      if a (leftHop N routes j) = a (rightHop N routes j) then (1 : R) else 0 := by
    rw [relay_observe]
    change (if (relayRecord N routes edgeID portID j).Valid [] (Inherited.bits g (inputWords G edgeID portID (.inr j) a p))
        then some [] else none).elim 0 weight = _
    rw [propext (relay_valid_inputs N routes edgeID portID j a p g)]
    split <;> simp [one]
  change (∑ g : Fin 0 → Bool, ((relaySite N routes edgeID portID j).observe (Inherited.bits g input)).elim 0 weight) = _
  rw [Fintype.sum_unique]
  exact term _

end Packing.Inherited.Subdivision

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSubdivisionRelayCounts
section
/-! # Exact input and fiber cardinalities of an interior relay -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Crossing
open scoped Classical

variable {D ne np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (routes : N.WireRoutes)
local notation "G" => N.subdivide routes
variable (edgeID : (N.subdivide routes).Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (j : (e : N.Edge) × Fin (routes.interior e))

omit [Fintype P] in
theorem from_relay (e : N.Edge) (t : Fin (routes.interior e+1)) :
    (N.subdivide routes).src ⟨e,t⟩ = .inr j → (⟨e,t⟩ : (N.subdivide routes).Edge) = (rightHop N routes j).val := by
  induction t using Fin.cases with
  | zero => intro h; cases h
  | succ u =>
    intro h
    have eq : (⟨e,u⟩ : (e : N.Edge) × Fin (routes.interior e)) = j := Sum.inr.inj (by
      simpa only [Network.subdivide,Fin.cases_succ] using h)
    subst j
    rfl

omit [Fintype P] in
private theorem to_relay (e : N.Edge) (t : Fin (routes.interior e+1)) :
    (N.subdivide routes).dst ⟨e,t⟩ = .inr j → (⟨e,t⟩ : (N.subdivide routes).Edge) = (leftHop N routes j).val := by
  induction t using Fin.lastCases with
  | last => intro h; simp [Network.subdivide] at h
  | cast u =>
    intro h
    have eq : (⟨e,u⟩ : (e : N.Edge) × Fin (routes.interior e)) = j := Sum.inr.inj (by
      simpa only [Network.subdivide,Fin.lastCases_castSucc] using h)
    subst j
    rfl

omit [Fintype P] in
private theorem incident (h : Incident G (.inr j)) :
    h = leftHop N routes j ∨ h = rightHop N routes j := by
  rcases h.property with hs | hd
  · exact .inr (Subtype.ext (from_relay N routes j h.val.1 h.val.2 hs))
  · exact .inl (Subtype.ext (to_relay N routes j h.val.1 h.val.2 hd))

omit [Fintype P] in
theorem apart : leftHop N routes j ≠ rightHop N routes j := by
  intro same
  have h := congrArg (fun c : Incident G (.inr j) => c.val.2.val) same
  change j.2.val = j.2.val+1 at h
  omega

private def inputLane (h : Fin (N.width j.1) ⊕ Fin (N.width j.1)) : InputLane G (.inr j) :=
  h.elim (fun k => .inl ⟨leftHop N routes j,k⟩) (fun k => .inl ⟨rightHop N routes j,k⟩)

/-- An interior relay has exactly two incident width-w words and no attached ports,
even if the original routed edge is a self-loop. -/
theorem relay_incoming : incoming G (.inr j) = 2*N.width j.1 := by
  classical
  have bij : Function.Bijective (inputLane N routes j) := by
    constructor
    · rintro (a|a) (b|b) h
      · apply congrArg Sum.inl
        exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2
      · exact (apart N routes j (Sigma.mk.inj (Sum.inl.inj h)).1).elim
      · exact (apart N routes j (Sigma.mk.inj (Sum.inl.inj h)).1.symm).elim
      · apply congrArg Sum.inr
        exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2
    · rintro (⟨h,k⟩ | ⟨p,k⟩)
      · rcases incident N routes j h with rfl | rfl
        · exact ⟨.inl k,rfl⟩
        · exact ⟨.inr k,rfl⟩
      · cases p.property
  have card := Fintype.card_congr ((Equiv.ofBijective _ bij).trans (sourceOrder G (Fintype.equivFin _).toEmbedding (Fintype.equivFin _).toEmbedding (.inr j)))
  simp only [Fintype.card_sum,Fintype.card_fin] at card
  omega

/-- Count the work assignments in every fiber: one exactly for equal words and the
empty observation list, zero otherwise. -/
theorem relay_fiber_card (z : ∀ h : Incident G (.inr j), Fin ((N.subdivide routes).width h.val) → Bool)
    (x : ∀ p : Attached G (.inr j), Fin (bits p.val) → Bool) (obs : List (Bool × Option ℕ)) :
    Nat.card ((relaySite N routes edgeID portID j).Fiber (inputWords G edgeID portID (.inr j) z x) obs) =
      if z (leftHop N routes j) = z (rightHop N routes j) ∧ obs = [] then 1 else 0 := by
  let S := (relaySite N routes edgeID portID j).Fiber (inputWords G edgeID portID (.inr j) z x) obs
  have sub : Subsingleton S := by
    change Subsingleton {g : Fin 0 → Bool // _}
    infer_instance
  by_cases h : z (leftHop N routes j) = z (rightHop N routes j) ∧ obs = []
  · rw [ite_eq_left h]
    let _ : Nonempty S := (relay_fiber_nonempty N routes edgeID portID j z x obs).mpr h
    change Nat.card S = 1
    exact Nat.card_of_subsingleton (Classical.choice (inferInstance : Nonempty S))
  · rw [ite_eq_right h]
    let _ : IsEmpty S := not_nonempty_iff.mp (fun e => h ((relay_fiber_nonempty N routes edgeID portID j z x obs).mp e))
    change Nat.card S = 0
    exact Nat.card_of_isEmpty

end Packing.Inherited.Subdivision

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSubdivisionPrivatePrograms
section
/-! # Installing every physical private program of an equality-subdivided pack -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Crossing
open scoped Classical

variable {D m n np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (route : N.WireRoutes) (v : N.Site) (oldID : N.Edge ↪ Fin m)
    (newID : (N.subdivide route).Edge ↪ Fin n) (portID : P ↪ Fin np)

/-- Carry the earlier birth program and its complete observation fibers across the
actual first-hop, last-hop and exterior-port copies at this site. -/
noncomputable def originalLineage (prior : Site.Lineage (incoming N v)) :
    Site.Lineage (incoming (N.subdivide route) (.inl v)) :=
  ⟨prior.birth,originalProgram N route v oldID newID portID prior.program,
    originalRetention N route v oldID newID portID prior.retention prior.size,rfl⟩

/-- The subdivided pack installs the original endpoint programs at retained sites
and the one-row equality program at every actual intermediate hop. -/
noncomputable def subdividePrivatePrograms (prior : Site.Programs N) : Site.Programs (N.subdivide route)
  | .inl v => originalLineage N route v oldID newID portID (prior v)
  | .inr j => relayLineage N route newID portID j

/-- Every retained original site still points to its own original birth program. -/
theorem subdivide_birth (prior : Site.Programs N) :
    (subdividePrivatePrograms N route oldID newID portID prior (.inl v)).birth = (prior v).birth := rfl

/-- Both the inherited birth program and each new equality relay are local. -/
theorem subdivide_birth_local (prior : Site.Programs N) (locality : ∀ v, (prior v).birth.Local)
    (z : (N.subdivide route).Site) :
    (subdividePrivatePrograms N route oldID newID portID prior z).birth.Local := by
  rcases z with v | j
  · exact locality v
  · exact relay_local N route newID portID j

/-- Every new program models exactly its site in the genuine subdivided network,
including the signed and tagged observations of each retained prior program. -/
theorem subdivide_models {R : Type*} [AddCommMonoid R] [One R] (t : N.Tables R)
    (weight : List (Bool × Option ℕ) → R) (unit : weight [] = 1) (prior : Site.Programs N)
    (locality : ∀ v, (prior v).birth.Local)
    (models : ∀ v, (prior v).program.Models N oldID portID v (prior v).size weight t)
    (z : (N.subdivide route).Site) :
    let next := subdividePrivatePrograms N route oldID newID portID prior z
    next.program.Models (N.subdivide route) newID portID z next.size weight (N.subdivideTables route t) := by
  rcases z with v | j
  · exact original_models N route v oldID newID portID t (prior v).program (prior v).size
      ((prior v).retention.locality (locality v)) weight (models v)
  · exact relay_models N route newID portID j weight unit t

end Packing.Inherited.Subdivision

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSubdivisionCharges
section
/-! # Regional load of the actual private programs installed by subdivision

The geometric subdivision count reserves the prior program at every retained site
and one empty box at every relay. This bound also pays for the public equality rows
and the private work tapes used to implement these boxes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Cover Crossing Shortening InheritedBank CellAddresses
open scoped Classical

variable {D m n np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (routes : N.WireRoutes) (oldID : N.Edge ↪ Fin m)
    (newID : (N.subdivide routes).Edge ↪ Fin n) (portID : P ↪ Fin np)
local notation "G" => N.subdivide routes

set_option maxRecDepth 4096 in
/-- One serialized equality, its guard, and the two packet count prefixes. The
relay has neither private choices nor factor visits in its intrinsic program. -/
theorem relay_charges (j : (e : N.Edge) × Fin (routes.interior e)) :
    (relaySite N routes newID portID j).staticNodes = 1036 ∧
    (relaySite N routes newID portID j).expandedLoad = 0 := ⟨rfl,rfl⟩

theorem input_rows (ex : Bool) (prior payload : N.Site → ℕ) (v : N.Site) :
    Fintype.card (Incident N v) + Fintype.card (Attached N v) ≤
      localRecords N ex prior payload (fun u => u = v) := by
  let equiv : Incident N v ≃ {c : N.Edge // True ∧ (N.src c = v ∨ N.dst c = v)} :=
    Equiv.subtypeEquivRight fun _ => ⟨fun h => ⟨trivial,h⟩,And.right⟩
  rw [Fintype.card_congr equiv]
  have h := tieRows_le N ex prior payload (fun _ => True) v
  unfold tieRows at h
  convert! h using 1
  congr! 2

/-- The raw physical subdivision charge at an old site equals that of the
original site, counting both endpoint records of a loop. -/
theorem raw_records_original (ex : Bool) (prior payload : N.Site → ℕ) (v : N.Site) :
    localRecords G ex (Sum.elim prior (fun _ => 0)) (Sum.elim payload (fun _ => 0)) (fun u => u = .inl v) =
      localRecords N ex prior payload (fun u => u = v) := by
  let test : (G).Site → Prop := Sum.elim (fun u => u = v) (fun _ => False)
  have eq : test = fun u => u = .inl v := by
    funext u
    apply propext
    rcases u with u | j
    · exact ⟨congrArg Sum.inl, Sum.inl.inj⟩
    · exact ⟨False.elim,fun h => by cases h⟩
  rw [←eq]
  simpa [test] using subdivision_records_eq N routes ex prior payload test

/-- Uniform charge on any tile region of the actual installed endpoint and relay
programs. The constant covers the equality packet and guard and, in expanded
mode, the forced old incidence suffix. -/
theorem privatePrograms_load_le (old : Site.Programs N) (prior payload : N.Site → ℕ)
    (cap : ∀ v, (old v).program.staticNodes ≤ prior v ∧ (old v).program.expandedLoad ≤ payload v)
    (ex : Bool) (test : (G).Site → Prop) :
    let next := subdividePrivatePrograms N routes oldID newID portID old
    localRecords G ex (fun v => (next v).program.staticNodes) (fun v => (next v).program.expandedLoad) test ≤
      1040 * localRecords G ex (Sum.elim prior (fun _ => 0)) (Sum.elim payload (fun _ => 0)) test := by
  intro next
  let hist : (G).Site → ℕ := Sum.elim prior (fun _ => 0)
  let data : (G).Site → ℕ := Sum.elim payload (fun _ => 0)
  let pub := fun v => (next v).program.staticNodes
  let work := fun v => (next v).program.expandedLoad
  apply localRecords_of_singletons G ex hist data pub work
  intro v
  let M := localRecords G ex hist data (fun u => u = v)
  have hM : 1 ≤ M := one_le_siteRecords G ex hist data v
  have hx := exchange_site_records G ex hist data pub work v
  change _ + boxCost ex (hist v) (data v) = M + boxCost ex (pub v) (work v) at hx
  change _ ≤ 1040 * M
  rcases v with v | j
  · have hc := original_program_charges N routes v oldID newID portID (old v).program
    have hs : pub (.inl v) ≤ prior v + 1034 * (Fintype.card (Incident N v) + Fintype.card (Attached N v)) :=
      hc.1.trans (Nat.add_le_add_right (cap v).1 _)
    have he : work (.inl v) ≤ payload v + incoming N v := by
      change (originalProgram N routes v oldID newID portID (old v).program).expandedLoad ≤ _
      rw [hc.2, (old v).size]
      exact Nat.add_le_add_right (cap v).2 _
    have hm := raw_records_original N routes ex prior payload v
    change M = _ at hm
    have hr := (input_rows N ex prior payload v).trans hm.symm.le
    cases ex with
    | false =>
      change _ + (prior v + 1) = M + (pub (.inl v) + 1) at hx
      omega
    | true =>
      have hin : incoming N v ≤ M := (wireCapacity_le N id v prior payload).trans hm.symm.le
      change _ + (prior v + (1 + payload v)) = M + (pub (.inl v) + (1 + work (.inl v))) at hx
      omega
  · have hs : pub (.inr j) = 1036 := (relay_charges N routes newID portID j).1
    have he : work (.inr j) = 0 := (relay_charges N routes newID portID j).2
    cases ex with
    | false =>
      change _ + 1 = M + (pub (.inr j) + 1) at hx
      omega
    | true =>
      change _ + 1 = M + (pub (.inr j) + (1 + work (.inr j))) at hx
      omega

end Packing.Inherited.Subdivision

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkBoundary
section
/-! # Work words at the subdivision and parallel boundaries

Subdivision retains the whole previous extent at an original site and needs
OAI.Computability.BorderVNP.Packing.BankJoint.zero work at each inserted relay. Parallelization concatenates the child
rectangles by their permanent product numbering without adding arithmetic.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.PublicCapacity Shortening.PublicParallel ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

open scoped Classical

variable {σ : Type*} [Fintype σ] {s : Shape} {w : ℕ}

/-- Reuse the old width rectangle and route one shared OAI.Computability.BorderVNP.Packing.BankJoint.zero to every reserved
intermediate site. Unused old rows retain their previous OAI.Computability.BorderVNP.Packing.BankJoint.zero words. -/
noncomputable def subdivision (extra : ℕ) (prev : Frame σ (Fin s.sites × Fin w)) :
    Frame σ (Fin (s.subdivide extra).sites × Fin w) :=
  (parallelFrame prev OAI.Computability.BorderVNP.Packing.BankJoint.zero).select fun z =>
    match finSumFinEquiv.symm z.1 with
    | .inl i => .inl (i,z.2)
    | .inr _ => .inr ()

theorem subdivision_size (extra : ℕ) (prev : Frame σ (Fin s.sites × Fin w)) :
    (subdivision extra prev).size ≤ prev.size+1 := by
  simpa [subdivision] using Nat.add_le_add_left (OAI.Computability.BorderVNP.Packing.BankJoint.zero_size (σ := σ)) prev.size

/-- Both old and inserted physical programs have exactly the work in this
public table, including subdivisions with inactive or OAI.Computability.BorderVNP.Packing.BankJoint.zero-width cables. -/
theorem subdivision_covers {D np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (r : N.WireRoutes) (rows : Rows s N) (extra : ℕ)
    (fits : ∀ e, r.interior e ≤ extra) (ports : P ↪ Fin np) (prior : Site.Programs N)
    (prev : Frame σ (Fin s.sites × Fin w)) (x : σ → Bool)
    (hw : Covers rows.site (fun v => (prior v).program.size) prev x) :
    let next := rows.subdivide r extra fits
    let program := Subdivision.subdividePrivatePrograms N r rows.edge next.edge ports prior
    Covers next.site (fun v => (program v).program.work) (subdivision extra prev) x := by
  intro next program
  have old (i : Fin s.sites) (j : Fin w) :
      (subdivision extra prev).eval x (finSumFinEquiv (.inl i),j) = prev.eval x (i,j) := by
    simp only [subdivision,Frame.select_eval,Equiv.symm_apply_apply,parallelFrame_eval_inl]
  have fresh (i : Fin (extra*s.edges)) (j : Fin w) :
      (subdivision extra prev).eval x (finSumFinEquiv (.inr i),j) = false := by
    simp only [subdivision,Frame.select_eval,Equiv.symm_apply_apply,parallelFrame_eval_inr,OAI.Computability.BorderVNP.Packing.BankJoint.zero,
      Frame.step_eval,StatementCircuit.Expr.eval]
  constructor
  · rintro (v | j)
    · change value (fun j => (subdivision extra prev).eval x (finSumFinEquiv (.inl (rows.site v)),j)) =
        (prior v).program.size
      simpa only [old] using hw.live v
    · let i : Fin (extra*s.edges) := Fin.cast (Nat.mul_comm _ _) (flat (rows.edge j.1) (Fin.castLE (fits j.1) j.2))
      change value (fun k => (subdivision extra prev).eval x (finSumFinEquiv (.inr i),k)) = 0
      simpa only [fresh] using OAI.Computability.BorderVNP.Packing.BankJoint.false_word (w := w)
  · intro i hi
    obtain ⟨z,rfl⟩ := finSumFinEquiv.surjective i
    cases z with
    | inl j =>
      have hj : j ∉ Set.range rows.site := by rintro ⟨v,rfl⟩; exact hi ⟨.inl v,rfl⟩
      simpa only [old] using hw.hole j hj
    | inr j => simpa only [fresh] using OAI.Computability.BorderVNP.Packing.BankJoint.false_word (w := w)

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankInheritedDenseEpochs
section
/-! # Cumulative bank records on complete normalized physical epochs

The measured normalized machine supplies the record factor of each chosen
stage and both public cable orderings. Initial subdivision and final rounding
put its cumulative fields on the actual expansion ordinals and routed sites.
The same per-epoch factor then applies throughout the outer physical tree.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Shortening Epoch Epoch.Round Shortening.Adaptive Packing.InheritedBank
open scoped Classical Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}

/-- Fixed factor for the cumulative fields after a full normalized site epoch. -/
noncomputable def SiteSchedule.bankRecordFactor (S : SiteSchedule e) :=
  epochRecordFactor (Cube D) S.budget S.radius (fun i => loadMultiplier e*(S.source.pattern i).record*S.fanIn) S.finalCap

namespace SiteExecution

variable {S : SiteSchedule e} {d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {Mch : SiteMachine S d P bits}
  {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
  {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}
  (run : SiteExecution S Mch input route) (fields : ∀ i, RecordData (input i).layout)

/-- Cumulative fields at a given stored histogram over any subarray of the genuine input occurrences. -/
noncomputable def partialBankFields (n : ℕ) (hn : n ≤ S.rounds) (pick : Fin (S.fanIn^n) → Fin (S.fanIn^S.rounds))
    (q : Mch.F.FlatHist n hn (run.flat ∘ pick)) : RecordData (Mch.F.flatPack n hn (run.flat ∘ pick) q).pack.layout :=
  Mch.F.replayBankRecords Mch.saveNames n hn (run.flat ∘ pick)
    (fun i => (run.initialSites (pick i)).installedData (run.inputFields fields (pick i))) q

/-- Every chosen intermediate ordinal inherits the actual subdivided input cap, followed
by one normalized bank multiplier per selected stage. -/
theorem partialBankFields_bound (ex : Bool) (M : ℕ)
    (hm : ∀ i t, localRecords (input i).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (S.high d) ((route i).origin v) = t) ≤ M)
    (n : ℕ) (hn : n ≤ S.rounds) (pick : Fin (S.fanIn^n) → Fin (S.fanIn^S.rounds))
    (q : Mch.F.FlatHist n hn (run.flat ∘ pick)) :
    RecordsWithin (Mch.F.flatPack n hn (run.flat ∘ pick) q) (run.partialBankFields fields n hn pick q) ex
      ((1+∑ i, loadMultiplier e*(S.source.pattern i).record*S.fanIn)^n *
        ((1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius)))*(1+M))) := by
  have hin := run.inputFields_bound fields ex M hm
  let init := (1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius)))*(1+M)
  exact Mch.F.replayBankRecords_bound Mch.saveNames (fun i => (S.source.pattern i).record) Mch.records ex init
    (by dsimp [init]; positivity) n hn (run.flat ∘ pick)
    (fun i => (run.initialSites (pick i)).installedData (run.inputFields fields (pick i)))
    (fun i => (run.initialSites (pick i)).installedData_within _ ex M (hin (pick i))) q

/-- Cumulative fields of the normalized execution's original flattened summand. -/
noncomputable def expansionBankRecords (j : Fin run.expansion.terms) : RecordData (run.expansion.pack j).layout :=
  let result := run.partialBankFields fields S.rounds le_rfl id (run.enum j)
  ⟨result.prior,result.payload⟩

/-- The flat summand's original ordinal and actual terminal site motion obey the fixed
cumulative bank factor on each routed tile. -/
theorem expansionBankRecords_bound (ex : Bool) (M : ℕ)
    (hm : ∀ i t, localRecords (input i).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (S.high d) ((route i).origin v) = t) ≤ M) (j : Fin run.expansion.terms) (t) :
    1+localRecords (run.expansion.pack j).layout ex (run.expansionBankRecords fields j).prior
      (run.expansionBankRecords fields j).payload (fun v => reduceMove (d+1) ((run.expansion.routes j).origin v) = t) ≤
        S.bankRecordFactor*(1+M) := by
  let q := run.enum j
  let result := run.partialBankFields fields S.rounds le_rfl id q
  have replay := run.partialBankFields_bound fields ex M hm S.rounds le_rfl id q
  have rounded := flat_output_record_bound (Mch.F.terminal run.flat q) (run.out q) result ex (by positivity) replay t
  exact rounded.trans_eq (by unfold SiteSchedule.bankRecordFactor epochRecordFactor; ring)

end SiteExecution
end PackedHistoryCircuit.Normalized

namespace Packing.PhysicalEpochs.ExecutedRecords

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive
open scoped Classical

attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
variable (U : Factory.Dense.Programs S) {start T : ℕ} (deep : S.floor+1+S.drop*T ≤ start)

/-- Feed each normalized epoch's actual cumulative fields into the next epoch of the outer tree. -/
noncomputable def denseBankRecordStep (t : ℕ)
    (child : Fin (S.fanIn^S.rounds) → (Factory.ofDenseSchedule U).State bits start t)
    (data : ∀ i, RecordData (child i).pack.layout) :
    (Factory.ofDenseSchedule U).RecordStep child data ((Factory.ofDenseSchedule U).epoch deep t child) S.bankRecordFactor := by
  let F := Factory.ofDenseSchedule U
  by_cases ht : t < T
  · let input := fun i => (child i).pack
    let route := fun i => reindexRoutes (F.levels deep ht).2.2.symm (child i).route
    let actual := U.run _ (F.levels deep ht).1 _ _ input route
    let H := actual.expansion
    let Z : ProfileSum (F.State bits start (t+1)) :=
      ⟨Fin H.terms,inferInstance,fun j => ⟨H.pack j,reindexRoutes (F.levels deep ht).2.1 (H.routes j)⟩⟩
    rw [show F.epoch deep t child = Z from dite_eq_left ht]
    refine ⟨actual.expansionBankRecords data,?_⟩
    intro ex B hc j
    have hchild (i) := (cap_reindex (child i).route (F.levels deep ht).2.2.symm (data i) ex B).mpr (hc i)
    have hfan : 0 < F.fan := pow_pos S.positiveFanIn _
    have hpos := hchild ⟨0,hfan⟩ 1
    have hB : 1+(B-1) = B := by omega
    let tested (f : Fintype (Port F.fan P (t+1))) := @SiteCap D K _ _ f _ _ _ _
      (Z.term j).pack (Z.term j).route (actual.expansionBankRecords data j) ex (S.bankRecordFactor*B)
    apply (congrArg tested (Subsingleton.elim (portFintype (P := P) (k := F.fan) (b := t+1))
      (instFintypeProd (Fin F.fan) (Port F.fan P t)))).mpr
    apply (cap_reindex (H.routes j) (F.levels deep ht).2.1 _ ex _).mpr
    intro tile
    have bound := actual.expansionBankRecords_bound data ex (B-1) (fun i x => by
      apply Nat.le_sub_of_add_le
      rw [Nat.add_comm]
      exact hchild i x) j tile
    rwa [hB] at bound
  · let Z : ProfileSum (F.State bits start (t+1)) := ⟨Empty,inferInstance,Empty.elim⟩
    rw [show F.epoch deep t child = Z from dite_eq_right ht]
    exact ⟨fun j => Empty.elim j,fun _ _ _ j => Empty.elim j⟩

/-- The schedule's cumulative bank factor bounds every attained normalized outer history
at every routed site tile after any number of complete epochs. -/
theorem denseBankHistory_bound (bottom : (Factory.ofDenseSchedule U).State bits start 0)
    (base : RecordData bottom.pack.layout) (ex : Bool) (B : ℕ) (hbase : SiteCap bottom.route base ex B)
    (t : ℕ) (j : ((Factory.ofDenseSchedule U).histories deep bottom t).Index) :
    SiteCap (((Factory.ofDenseSchedule U).histories deep bottom t).term j).route
      ((Factory.ofDenseSchedule U).historyRecords deep (denseBankRecordStep U deep) bottom base t j) ex (S.bankRecordFactor^t*B) :=
  (Factory.ofDenseSchedule U).historyRecords_bound deep (denseBankRecordStep U deep) bottom base ex B hbase t j

end Packing.PhysicalEpochs.ExecutedRecords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankEpochFactors
section
/-! # Fixed record multipliers for an actual installed site epoch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Packing InheritedBank
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- One uniform factor for a complete outer epoch of genuinely stored public site programs. -/
noncomputable def SiteSchedule.publicProgramFactor := 1040*S.bankRecordFactor

/-- A partial sequence of inner stages and its initial subdivision fit the full
epoch factor, before the terminal route is applied. -/
theorem SiteSchedule.partialProgramFactor_le (n : ℕ) (hn : n≤S.rounds) (B : ℕ) :
    (1+∑ i, loadMultiplier e*(S.source.pattern i).record*S.fanIn)^n*
      (1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius)))*B) ≤
      S.publicProgramFactor*B := by
  let f := 1+∑ i, loadMultiplier e*(S.source.pattern i).record*S.fanIn
  let subdiv := 1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius))
  let b := 1040*subdiv*B
  have hf : 0 < f := Nat.add_pos_left (by decide : 0 < 1) _
  apply (Nat.mul_le_mul_right b (Nat.pow_le_pow_right hf hn)).trans
  apply (Nat.le_mul_of_pos_left (f^S.rounds*b) (show 0 < 1+S.finalCap by omega)).trans_eq
  change (1+S.finalCap)*(f^S.rounds*(1040*subdiv*B)) = 1040*((1+S.finalCap)*f^S.rounds*subdiv)*B
  ring

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEpochScales
section
/-! # Choosing the two epoch exponents for the calibrated public schedule

The record multiplier, cover loss, copy multiplicity, and sparse row multiplier
come from the same finite schedule. The choices accommodate any further fixed
growth factor of the public program before any input length is supplied.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing PackedHistoryCircuit.Normalized Packing Cover Epoch
open scoped Classical

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}

/-- The number of source copies combined by the complete epoch. -/
def epochCopies (S : SiteSchedule e) := S.fanIn ^ S.rounds

/-- The multiplicative loss of tile count from the actual congruence drop. -/
def epochCoverLoss (S : SiteSchedule e) := CoverScale.factor (Cube D) ^ S.drop

/-- The row expansion including subdivision stripes and all seed rectangles. -/
noncomputable def epochRowFactor (S : SiteSchedule e) :=
  Shortening.PublicCapacity.epochFactor e S.fanIn S.rounds ⌈S.budget / S.radius⌉₊
    (Finset.univ.sup fun i => Fintype.card (S.source.pattern i).bins.Bin)

/-- The product inside the logarithm in (7.1), enlarged to cover the public
rectangular arrays and an additional fixed program multiplier. -/
noncomputable def epochGrowth (S : SiteSchedule e) (extra : ℕ) :=
  max (2 * epochCopies S * epochCoverLoss S * (1+S.recordFactor))
    (max (epochRowFactor S) (max (S.bankRecordFactor+1) (extra+1)))

theorem epochCopies_pos (S : SiteSchedule e) : 1 ≤ epochCopies S :=
  Nat.one_le_pow _ _ S.positiveFanIn

theorem epochCoverLoss_pos (S : SiteSchedule e) : 1 ≤ epochCoverLoss S :=
  Nat.one_le_pow _ _ (CoverScale.one_lt_factor (Cube D)).le

theorem epochGrowth_bounds (S : SiteSchedule e) (extra : ℕ) :
    1 ≤ epochGrowth S extra ∧ epochCopies S ≤ epochGrowth S extra ∧
    epochCoverLoss S ≤ epochGrowth S extra ∧ S.recordFactor ≤ epochGrowth S extra ∧
    epochRowFactor S ≤ epochGrowth S extra ∧ extra ≤ epochGrowth S extra := by
  have hc := epochCopies_pos S
  have hq := epochCoverLoss_pos S
  have h1 : epochCopies S ≤ 2 * epochCopies S * epochCoverLoss S :=
    (show epochCopies S ≤ 2*epochCopies S by omega).trans (Nat.le_mul_of_pos_right _ hq)
  have h2 : epochCoverLoss S ≤ 2 * epochCopies S * epochCoverLoss S :=
    Nat.le_mul_of_pos_left _ (by omega)
  let M := 2 * epochCopies S * epochCoverLoss S * (1+S.recordFactor)
  have h3 : 2 * epochCopies S * epochCoverLoss S ≤ M :=
    Nat.le_mul_of_pos_right _ (by omega)
  have h4 : 1+S.recordFactor ≤ M := Nat.le_mul_of_pos_left _ (by omega)
  have h5 : M ≤ epochGrowth S extra := le_max_left ..
  have h6 : max (epochRowFactor S) (max (S.bankRecordFactor+1) (extra+1)) ≤ epochGrowth S extra := le_max_right ..
  omega

/-- Conditions on the rational parameters picked before the stretch exponents. -/
structure EpochScales (S : SiteSchedule e) (a extra : ℕ) where
  /-- Exponent of the initial pack multiplicity. -/
  α : ℚ
  /-- Epoch rate per binary logarithm of processor length. -/
  τ : ℚ
  alpha_pos : 0 < α
  alpha_cube : (α : ℝ) * a < 1 / 10^6
  alpha_small : (α : ℝ) < 1/1000
  tau_pos : 0 < τ
  tau_small : (τ : ℝ) < α/100
  growth : (τ : ℝ) * Real.logb 2 (epochGrowth S extra) < α/10

/-- All growth factors are chosen from the calibrated schedule before the
rational parameters. The cube dimension can be any previously chosen positive integer. -/
theorem exists_epochScales (S : SiteSchedule e) (a extra : ℕ) (ha : 1 ≤ a) :
    Nonempty (EpochScales S a extra) := by
  have hG : 1 ≤ (epochGrowth S extra : ℝ) := by exact_mod_cast (epochGrowth_bounds S extra).1
  obtain ⟨α,τ,ha0,ha1,ht0,ht1,hg⟩ := TeamScales.exists_epoch_scales a ha hG
  have harp : 0 < (α : ℝ) := by exact_mod_cast ha0
  have ar : 1 ≤ (a : ℝ) := by exact_mod_cast ha
  have ax : (α : ℝ) < (1/10)/(10^5*(a:ℝ)) := by
    have lifted := (Rat.cast_lt (K := ℝ)).mpr ha1
    push_cast at lifted
    exact lifted
  have ax' := (lt_div_iff₀ (show 0 < 10^5*(a:ℝ) by positivity)).mp ax
  have cube : (α : ℝ)*a < 1/10^6 := by linarith
  have small := mul_le_mul_of_nonneg_left ar harp.le
  exact ⟨⟨α,τ,ha0,cube,by linarith,ht0,by exact_mod_cast ht1,hg⟩⟩

/-- The same saving applies to every fixed positive subfactor of (7.1). -/
theorem EpochScales.rate {S : SiteSchedule e} {a extra : ℕ} (s : EpochScales S a extra)
    {c : ℕ} (hc : 1 ≤ c) (bound : c ≤ epochGrowth S extra) :
    (s.τ : ℝ)*Real.logb 2 c ≤ (s.α : ℝ)/10 := by
  have hτ : 0 ≤ (s.τ : ℝ) := by exact_mod_cast s.tau_pos.le
  have hlog := Real.logb_le_logb_of_le (by norm_num : 1 < (2:ℝ))
    (by exact_mod_cast (zero_lt_one.trans_le hc) : 0 < (c:ℝ))
    (by exact_mod_cast bound : (c:ℝ) ≤ epochGrowth S extra)
  exact (mul_le_mul_of_nonneg_left hlog hτ).trans s.growth.le

/-- The enlarged private descriptors carried by the dense bank construction
use the same saving as the original public records. -/
theorem EpochScales.bank_rate {S : SiteSchedule e} {a extra : ℕ} (s : EpochScales S a extra) :
    (s.τ:ℝ)*Real.logb 2 (S.bankRecordFactor+1 : ℕ) ≤ (s.α:ℝ)/10 := by
  apply s.rate (by omega)
  exact (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSelectedScheduleRanges
section
/-! # Public ranges for the actual selected combining stages

The starting rectangle belongs to the repeated bottom grid, whose repetition
increases widths. Every subdivision and all copies at each combining node
then determine the successor rectangle. The fixed source path gives the
literal number of seeds at every stage, including both the absolute tile
address and the relative bin. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Cover.AddressCircuit Epoch Packing Shortening PublicCapacity Diagonal TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- Largest number of relative bins in the fixed source path. -/
noncomputable def bins := Finset.univ.sup fun i => Fintype.card (S.source.pattern i).bins.Bin

/-- Subdivision capacity for a route at the site's prescribed move budget. -/
noncomputable def interiors := ⌈S.budget/S.radius⌉₊

/-- The depth on the scheduled path just before stage number j. -/
noncomputable def stageLevel (start t j : ℕ) :=
  let word := fun i => (S.source.pattern i).word
  Adaptive.Levels.level word (terminalDepth word S.last start t) S.last j

/-- Number of rows in the full seed-by-bin directory at a combining stage. -/
noncomputable def seedCount (start t j : ℕ) : ℕ :=
  if h : j<S.rounds then Fintype.card (Cube D → Deck (stageLevel S start t (j+1)+1)) *
    Fintype.card (S.source.pattern ⟨j,h⟩).bins.Bin else 0

/-- Initial reserved sites and cables of the repeated public grid. -/
noncomputable def bottom (start : ℕ) := gridShape (CoverScale.sites (Cube D) start)
  (Fintype.card (DeckGrid.Direction (Fintype.card (Cube D))))

/-- The exact geometry rectangle of one child at a public combining node. -/
noncomputable def before (start t j : ℕ) :=
  let seeds := seedCount S start
  let incoming := epochRows e S.fanIn S.rounds (interiors S) seeds (bottom (D := D) start) t
  combineRows e S.fanIn (seeds t) (incoming.subdivide (interiors S)) j

/-- The next public rectangle follows the literal template allocation. -/
theorem before_next (start t j : ℕ) : before S start t (j+1) =
    ((before S start t j).parallel S.fanIn).sew e (seedCount S start t j) := rfl

/-- The actual relative bin cardinal at every tile fits the fixed source maximum. -/
theorem seeds_le (start : ℕ) (levels : ∀ (t : ℕ) (j : Fin S.rounds), stageLevel S start t (j.val+1)+1 ≤ start+1)
    (t j : ℕ) : seedCount S start t j ≤ CoverScale.sites (Cube D) start * bins S := by
  by_cases h : j<S.rounds
  · simp only [seedCount,dite_eq_left h]
    exact Nat.mul_le_mul (tiles_mono (Cube D) (levels t ⟨j,h⟩)) (Finset.le_sup (f := fun i => Fintype.card (S.source.pattern i).bins.Bin) (Finset.mem_univ (⟨j,h⟩ : Fin S.rounds)))
  · simp [seedCount,h]

/-- All padded identifiers and words needed by a selected kernel at its
actual scheduled rectangle, with one processor word for both pointers and scores. -/
structure Ranges (r n start t : ℕ) (j : Fin S.rounds) (den cut : ℕ) : Prop where
  /-- Admissible auxiliary depth and selector cutoff. -/
  depth : ∃ d : ℕ, 1≤d ∧ stageLevel S start t (j.val+1)+1 = d+2*(S.source.pattern j).word ∧
    (S.source.pattern j).floor ≤ stageLevel S start t (j.val+1) ∧ cut ≤ stageLevel S start t j.val+1
  /-- The incoming level is exactly two prepared word lengths above the output level. -/
  step : stageLevel S start t j.val = stageLevel S start t (j.val+1)+2*(S.source.pattern j).word
  /-- Score denominators, counts, site rows, seed rows and the two successor name spaces fit. -/
  words :
    let vol := CoverScale.sites (Cube D) (stageLevel S start t (j.val+1))
    let sub := (before S start t j).parallel S.fanIn
    let next := before S start t (j.val+1)
    let W := (2*n*r)^2
    let w := 60*logWidth r n
    let T := 2^w
    den<T ∧ S.fanIn*W<T ∧ packRunWidth vol den S.fanIn W ≤ w ∧
      sub.sites ≤ T ∧ sub.edges ≤ T ∧ seedCount S start t j ≤ T ∧ next.sites ≤ T ∧ next.edges ≤ T ∧
      Nat.clog 2 (DirectoryCircuit.widthMultiplier e*(S.fanIn*W)+1) ≤ w ∧
      w ≤ Nat.clog 2 (T+1) ∧ Nat.clog 2 (T+vol+2)+1 ≤ 63*logWidth r n
  /-- The tile rectangle at this stage is a quotient of the original one. -/
  tiles : CoverScale.sites (Cube D) (stageLevel S start t (j.val+1)) ≤ CoverScale.sites (Cube D) start

/-- The complete selector range holds at every internal node of every epoch
for all sufficiently large lengths, uniformly over the processor count. -/
theorem eventually_ranges {a x : ℕ} (s : EpochScales S a x) (den cut : Fin S.rounds → ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      (∀ t j, seedCount S start t j ≤ CoverScale.sites (Cube D) start * bins S) ∧
      ∀ t < epochs s.τ n, ∀ j : Fin S.rounds, Ranges S r n start t j (den j) (cut j) := by
  let word := fun i => (S.source.pattern i).word
  let lim := Finset.univ.sup fun i => cut i + (S.source.pattern i).floor + 2*word i + 2
  let dirs := Fintype.card (DeckGrid.Direction (Fintype.card (Cube D)))
  have ht : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have cover := s.rate (epochCoverLoss_pos S) (epochGrowth_bounds S x).2.2.1
  have cover' : (s.τ:ℝ)*Real.logb 2 ((CoverScale.factor (Cube D):ℝ)^S.drop) ≤ (s.α:ℝ)/10 := by
    simpa only [epochCoverLoss,Nat.cast_pow] using cover
  have small : (s.α:ℝ)/10 < 9/10 := by linarith [s.alpha_small]
  have stages := eventually_schedule_levels word S.last (Cube D) lim ht.le cover' small
  have rowRate := s.rate (epochFactor_pos e S.positiveFanIn S.rounds (interiors S) (bins S))
    (epochGrowth_bounds S x).2.2.2.2.1
  let A : ℝ := dirs+3
  have rowNames := eventually_row_names e S.positiveFanIn S.rounds (interiors S) (bins S)
    s.alpha_small ht.le rowRate A
  have large := ((tendsto_rpow_atTop (show 0 < (9/10 : ℝ) by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (CoverScale.sites (Cube D) 1 : ℝ)
  filter_upwards [stages,rowNames,large,eventually_ge_atTop 1,
    eventually_ge_atTop (Finset.univ.sup den),eventually_ge_atTop (bins S),
    eventually_ge_atTop (DirectoryCircuit.widthMultiplier e),eventually_ge_atTop S.fanIn,
    eventually_ge_atTop (sewFactor e (bins S))] with n stage rows base hn hden hbins hmul hk hsew
  intro r hr start
  let V := CoverScale.sites (Cube D) start
  obtain ⟨shallow,depth⟩ := stage r hr
  have tile (t : ℕ) (j : Fin S.rounds) : CoverScale.sites (Cube D) (stageLevel S start t (j.val+1)) ≤ V :=
    tiles_mono (Cube D) (shallow t j)
  have hs := seeds_le S start shallow
  refine ⟨hs,fun t ht' j => ?_⟩
  let lev := stageLevel S start t (j.val+1)
  let sub := (before S start t j).parallel S.fanIn
  let U := 2*n*r
  let L := logWidth r n
  have hu : 2 ≤ U := by dsimp [U]; nlinarith [Nat.mul_le_mul hn hr]
  have hnu : n ≤ U := by dsimp [U]; nlinarith [Nat.mul_le_mul_left n hr]
  have hl : 1 ≤ L := by
    rw [show L = Nat.clog 2 U from public_logWidth n r]
    exact (by decide : 1 ≤ Nat.clog 2 2).trans (Nat.clog_mono_right 2 hu)
  have hnR : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  change (CoverScale.sites (Cube D) 1 : ℝ) ≤ (n:ℝ)^(9/10:ℝ) at base
  have scale := (CoverScale.initial_sites (Cube D) (r := r) (n := n)
    (base.trans (le_mul_of_one_le_left (by positivity) hnR))).2
  have initCap : ((bottom (D := D) start).volume V:ℝ) ≤ A*(r*(n:ℝ)^(9/10:ℝ)) := by
    have ini : ((bottom (D := D) start).volume V:ℝ) ≤ (dirs+3:ℝ)*V := by
      exact_mod_cast grid_volume (Fintype.card_pos : 1 ≤ V) dirs
    exact ini.trans (mul_le_mul_of_nonneg_left scale (by positivity))
  have rc : sub.volume V ≤ r*n := rows r V (seedCount S start) (bottom (D := D) start) hs initCap t ht' j.val j.isLt
  have rU : r*n ≤ U := by dsimp [U]; nlinarith
  have oldCap : sub.sites+sub.edges+V+1 ≤ U := (show sub.volume V ≤ U from rc.trans rU)
  have dcap := (Finset.le_sup (f := den) (Finset.mem_univ j)).trans (hden.trans hnu)
  let vol := CoverScale.sites (Cube D) lev
  have vcap := tile t j
  change vol ≤ V at vcap
  obtain ⟨dfit,_,run,edge,site,pad,log⟩ := selector_word_ranges n r vol (den j) S.fanIn (U^2)
    sub.edges sub.sites hn hr (by omega) dcap (hk.trans hnu) le_rfl (by omega) (by omega)
  have uPow : U ≤ 2^L := by rw [show L = Nat.clog 2 U from public_logWidth n r]; exact Nat.le_pow_clog (by decide) _
  have big : U^5 ≤ 2^(60*L) := by
    calc
      _ ≤ (2^L)^5 := Nat.pow_le_pow_left uPow _
      _ ≤ _ := by rw [←pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have score : DirectoryCircuit.widthMultiplier e * (S.fanIn*U^2)+1 ≤ 2^(60*L) := by
    have u4 : DirectoryCircuit.widthMultiplier e*(S.fanIn*U^2) ≤ U*(U*U^2) :=
      Nat.mul_le_mul (hmul.trans hnu) (Nat.mul_le_mul_right _ (hk.trans hnu))
    have inc : U^4+1 ≤ U^5 := by
      rw [show U^5=U^4*U by ring]
      have z := Nat.mul_le_mul_left (U^4) hu
      have p := Nat.one_le_pow 4 U (by omega)
      omega
    exact (Nat.succ_le_succ (u4.trans_eq (by ring))).trans (inc.trans big)
  have μ : 1 ≤ DirectoryCircuit.widthMultiplier e := by unfold DirectoryCircuit.widthMultiplier; omega
  have packed : S.fanIn*U^2 < 2^(60*L) := lt_of_lt_of_le
    (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ μ)) score
  have successor := successorPointers_fit e sub V (seedCount S start t j) (bins S) r n hn hr rc (hs t j) hsew
  have lift : 2^(3*L) ≤ 2^(60*L) := Nat.pow_le_pow_right (by decide) (by omega)
  have square : U*U ≤ U^5 := by rw [←sq]; exact Nat.pow_le_pow_right (by omega) (by decide : 2≤5)
  have seedFit : seedCount S start t j ≤ 2^(60*L) := (hs t j).trans
    ((Nat.mul_le_mul (by omega : V ≤ U) (hbins.trans hnu)).trans (square.trans big))
  change Nat.clog 2 (2^(60*L)+vol+2)+1 ≤ 60*L+3 at log
  have log63 := log.trans (by omega : 60*L+3 ≤ 63*L)
  have link := Adaptive.Levels.step word (terminalDepth word S.last start t) S.last j
  change stageLevel S start t j.val + 1 = lev+1+2*word j at link
  have step : stageLevel S start t j.val = lev+2*word j := by omega
  obtain ⟨d,hd,dl,hcut,_⟩ := depth t ht' j
  change d+2*word j = lev+1 at dl
  have floor := Finset.le_sup (f := fun i => cut i+(S.source.pattern i).floor+2*word i+2) (Finset.mem_univ j)
  change lim ≤ d+2*word j+2*word j at hcut
  change cut j+(S.source.pattern j).floor+2*word j+2 ≤ lim at floor
  exact ⟨⟨d,hd,dl.symm,by omega,by omega⟩,step,⟨dfit,packed,run,site,edge,seedFit,
    successor.1.trans lift,successor.2.trans lift,Nat.clog_le_of_le_pow score,pad,log63⟩,vcap⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalScheduleWorkBudget
section
/-! # Public, local and geometric work on one admissible range of processor sizes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing PackedHistoryCircuit PackedHistoryCircuit.Normalized Packing TeamScales Filter
open VPVNP.VerifierNetwork Shortening.Adaptive
open scoped Classical

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}

/-- Combined Boolean-frame and public-profile pin budget at the actual rounded height. -/
def historyWorkAt (k b d Q : ℕ) (α τ growth A : ℝ) (n r : ℕ) : Prop :=
  let T := epochs τ n
  let cap := A * (r * (n : ℝ)^(9/10 : ℝ)) * (growth^T * TeamScales.width n α) * (logWidth r n : ℝ)^d
  ∀ (σ : Type) [Fintype σ] (W G : ℕ → Type) [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]
    (step : Steps k (b*T) W G) (fs : Leaves k (Frame σ (W 0)) (b*T)) (L M U : ℕ),
    ((L+1 : ℕ) : ℝ) ≤ cap → (M : ℝ) ≤ cap → (U : ℝ) ≤ cap →
    everyLeaf (fun f : Frame σ (W 0) => f.size ≤ L) (b*T) fs →
    (∀ j (hj : j<b*T), (step j hj).size + (2*k+4) ≤ M) →
    (∀ j < b*T, Fintype.card (G j) ≤ U) →
    ((Q*(compile step (b*T) le_rfl fs).size + Fintype.card (Slot k G (b*T)) : ℕ) : ℝ) <
      r * (n : ℝ)^(92/100:ℝ)

/-- Per-cell caps after external sewing, with the pre-sewing record counts. -/
def sewnWorkAt (α τ C A : ℝ) (d n r : ℕ) : Prop :=
  ∀ pub expanded : ℕ,
    (pub : ℝ) ≤ A*C^(epochs τ n)*TeamScales.width n α →
    (expanded : ℝ) ≤ A*C^(epochs τ n)*TeamScales.width n α*(n : ℝ)^(1/10+τ/20)*(logWidth r n : ℝ)^d →
    5*TeamScales.width n α*pub ≤ TeamScales.width n (1/100) ∧ 7*expanded ≤ TeamScales.width n (1/5)

/-- The instruction count of the linked evaluator on the source number of teams. -/
def evaluatorWorkAt (a d copies : ℕ) (α τ A B : ℝ) (n r : ℕ) : Prop :=
  let R := teams α τ copies n
  ∀ N core publicSteps localSteps : ℕ,
    core ≤ 2048*(exterior (τ/5) r n+(R+1)^3+N+r+1) →
    (N:ℝ) ≤ A*RoutingISA.Evaluator.publicWork a α r n R →
    (publicSteps:ℝ) ≤ B*RoutingISA.Evaluator.publicWork a α r n R →
    (localSteps:ℝ) ≤ B*RoutingISA.Evaluator.localWork a d α (τ/5) r n R →
    core+publicSteps+localSteps ≤ ticks (τ/5) r n

/-- All three families of budgets hold for one admissible batch-size exponent,
which precedes the constants multiplying the measured costs. -/
structure WorkBudget {S : SiteSchedule e} {a extra : ℕ} (s : EpochScales S a extra)
    (d Q : ℕ) (ω : ℝ) : Prop where
  history : ∀ A : ℝ, 0 ≤ A → AdmissibleRange ω
    (historyWorkAt S.fanIn S.rounds d Q s.α s.τ (epochGrowth S extra) A)
  sewn : ∀ A : ℝ, 0 ≤ A → AdmissibleRange ω (sewnWorkAt s.α s.τ (epochGrowth S extra) A d)
  evaluator : ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
    AdmissibleRange ω (evaluatorWorkAt a d (epochCopies S) s.α s.τ A B)

theorem WorkBudget.shrink {S : SiteSchedule e} {a extra : ℕ} {s : EpochScales S a extra}
    {d Q : ℕ} {u v : ℝ} (budget : WorkBudget s d Q v) (le : u ≤ v) : WorkBudget s d Q u where
  history A ha := (budget.history A ha).shrink le
  sewn A ha := (budget.sewn A ha).shrink le
  evaluator A B ha hb := (budget.evaluator A B ha hb).shrink le

theorem exists_workBudget {S : SiteSchedule e} {a extra : ℕ} (s : EpochScales S a extra)
    (ha : 1 ≤ a) (d Q : ℕ) : ∃ ω : ℝ, 0 < ω ∧ WorkBudget s d Q ω := by
  have α0 : 0 < (s.α : ℝ) := by exact_mod_cast s.alpha_pos
  have τ0 : 0 < (s.τ : ℝ) := by exact_mod_cast s.tau_pos
  have αsmall := s.alpha_small
  have τsmall := s.tau_small
  have caps := epochGrowth_bounds S extra
  have hG : 1 ≤ (epochGrowth S extra : ℝ) := by exact_mod_cast caps.1
  have growth := s.rate (epochCopies_pos S) caps.2.1
  have hcopy : (s.τ : ℝ)*Real.logb 2 (epochCopies S) ≤ (s.α : ℝ) := by linarith
  obtain ⟨vh,hh,hist⟩ := eventually_compiled_history_92 S.rounds d Q αsmall τ0 τsmall
    S.positiveFanIn hcopy hG s.growth.le
  obtain ⟨vs,hs,sew⟩ := ExternalSew.eventually_sewn_resources αsmall τ0 τsmall
    (epochCopies_pos S) hcopy hG s.growth.le d
  obtain ⟨ve,he,exec⟩ := RoutingISA.Evaluator.eventually_eval_clock a d ha α0.le
    s.alpha_cube (by positivity : 0 < (s.τ : ℝ)/5) (by linarith : (s.τ : ℝ)/5 < 1/25)
  refine ⟨min vh (min vs ve), lt_min hh (lt_min hs he), ⟨?_,?_,?_⟩⟩
  · intro A hA
    exact (show AdmissibleRange vh _ from hist A hA).shrink (min_le_left ..)
  · intro A hA
    exact (show AdmissibleRange vs _ from sew A hA).shrink ((min_le_right ..).trans (min_le_left ..))
  · intro A B hA hB
    apply AdmissibleRange.shrink (v := ve) _ ((min_le_right ..).trans (min_le_right ..))
    filter_upwards [exec A B hA hB, eventually_many_teams α0 (s.τ:ℝ) (epochCopies_pos S) 1,
      eventually_ge_atTop 1] with n hn hR one
    intro r hr up N c pub loc hc hN hp hl
    exact hn r _ N c pub loc hr hR up (teams_le (epochCopies_pos S) one τ0.le hcopy) hc hN hp hl

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRouteHeaderCapacity
section
/-! # Joint header and link capacities on the chosen epoch schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing PackedHistoryCircuit.Normalized Filter

variable {D m a extra : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m} {S : SiteSchedule e}

/-- The chosen epoch exponents simultaneously bound the emitted headers and
guarantee that the actual data and shared incidences fit all native links. -/
theorem EpochScales.eventually_routed_headers (s : EpochScales S (a+1) extra) :
    ∀ᶠ n : ℕ in atTop, Cube.RouteRecords.HeaderFitsAt s.α a n ∧ Cube.RouteRecords.FitsLinksAt s.α ((s.τ:ℝ)/5) n := by
  have ha : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have ht : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  exact (Cube.RouteRecords.eventually_emitted_headers a ha (by linarith [s.alpha_small])).and
    (Cube.RouteRecords.eventually_leg_capacity_of_incidence (by positivity) (by linarith [s.tau_small]) (by linarith [s.tau_small,s.alpha_small]))

end Diagonal

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedBankSelectedWordRoom
section


/-! # Word room for the actual subdivided and stored banks at selected epochs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Shortening Packing Packing.CoverScale Packing.DeckGrid Diagonal TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The genuine full-program epoch multiplier is included in the common selected
scale by the published extra-factor budget. -/
theorem publicProgramFactor_rate {a x : ℕ} (s : EpochScales S a x) (reserved : S.publicProgramFactor ≤ x) :
    (s.τ : ℝ)*Real.logb 2 S.publicProgramFactor ≤ (s.α : ℝ)/10 := by
  have hpos : 0 < S.publicProgramFactor := by unfold SiteSchedule.publicProgramFactor SiteSchedule.bankRecordFactor Epoch.Round.epochRecordFactor; positivity
  exact s.rate hpos (reserved.trans (epochGrowth_bounds S x).2.2.2.2.2)

private theorem room_of_exponent {a x : ℕ} (s : EpochScales S a x) (β : ℝ) (ha : (s.α : ℝ) ≤ β) (small : β < 1/1000)
    (growth : (s.τ : ℝ)*Real.logb 2 S.publicProgramFactor ≤ β/10)
    (headerFactor : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n:ℝ)^ω) →
      ∀ d, d+1 = initialDepth (Fin (Fintype.card (Cube D))) r n →
      let q := Fintype.card (Cube D)
      let deg := Fintype.card (Direction q)
      let H := seedChannelWidth n r q d
      let cap := seedBoxCapacity n r q d deg
      let dB := seedDescriptionWidth n r q d (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)
      let b := width n (s.α : ℝ)
      let T := epochs (s.τ : ℝ) n
      let M := S.publicProgramFactor^T*baseMass deg cap H b dB
      5*b*(S.publicProgramFactor^T*seedPublicBase deg) ≤ TeamScales.width n (1/100) ∧
        7*M ≤ TeamScales.width n (1/5) ∧ 7*M < 2^(60*logWidth r n) := by
  let q := Fintype.card (Cube D)
  let _ : NeZero q := ⟨Fintype.card_pos.ne'⟩
  have hα : 0 < (s.α : ℝ) := by exact_mod_cast s.alpha_pos
  have hτ : 0 < (s.τ : ℝ) := by exact_mod_cast s.tau_pos
  have hc : 0 < S.publicProgramFactor := by unfold SiteSchedule.publicProgramFactor SiteSchedule.bankRecordFactor Epoch.Round.epochRecordFactor; positivity
  have fanRate := s.rate (epochCopies_pos S) (epochGrowth_bounds S x).2.1
  obtain ⟨ω,hω,actual⟩ := eventually_seed_actual_caps (hα.trans_le ha) small hτ (s.tau_small.trans_le (by linarith)) (epochCopies_pos S)
    hc (fanRate.trans (by linarith)) growth q headerFactor
  refine ⟨ω,hω,?_⟩
  filter_upwards [actual,eventually_ge_atTop 1] with n caps hn
  intro r hr maxR d hd q' deg H cap dB b T M
  obtain ⟨hp,he,_⟩ := caps r hr maxR d hd
  have copies : b ≤ width n β := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) ha)
  have mass : baseMass deg cap H b dB ≤ baseMass deg cap H (width n β) dB := Nat.add_le_add_left (Nat.mul_le_mul_right _ copies) _
  have smaller := (Nat.mul_le_mul_left 7 (Nat.mul_le_mul_left (S.publicProgramFactor^T) mass)).trans he
  refine ⟨(Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5 copies)).trans hp,smaller,smaller.trans_lt ?_⟩
  have rounded : TeamScales.width n (1/5) ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n) (by norm_num : (1/5:ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _))
  have bits := Nat.size_le.mp (CellMacro.Generator.size_le_logWidth n r hr)
  exact rounded.trans_lt (bits.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))

/-- The actual propagated expanded bank fits the native word, simultaneously
at every processor count and every selected cover level. The bound covers
twice any intermediate cap and three times the terminal directory cap. -/
theorem eventually_bank_word_room {a x : ℕ} (s : EpochScales S a x) (reserved : S.publicProgramFactor ≤ x)
    (headerFactor : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n:ℝ)^ω) →
      ∀ d, d+1 = initialDepth (Fin (Fintype.card (Cube D))) r n →
      let q := Fintype.card (Cube D)
      let deg := Fintype.card (Direction q)
      let H := seedChannelWidth n r q d
      let cap := seedBoxCapacity n r q d deg
      let dB := seedDescriptionWidth n r q d (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)
      let b := width n (s.α : ℝ)
      let T := epochs (s.τ : ℝ) n
      let M := S.publicProgramFactor^T*baseMass deg cap H b dB
      5*b*(S.publicProgramFactor^T*seedPublicBase deg) ≤ TeamScales.width n (1/100) ∧
        7*M ≤ TeamScales.width n (1/5) ∧ 7*M < 2^(60*logWidth r n) :=
  room_of_exponent S s _ le_rfl s.alpha_small (publicProgramFactor_rate S s reserved) headerFactor

/-- The complete per-epoch stored-program multiplier obeys the selected
growth bound, including the subdivision surcharge. -/
theorem calibrated_program_rate {a x : ℕ} (s : EpochScales S a x) :
    (s.τ : ℝ)*Real.logb 2 S.publicProgramFactor ≤ 3*(s.α : ℝ)/10 := by
  have hτ : 0 < (s.τ : ℝ) := by exact_mod_cast s.tau_pos
  have hb : 0 < S.bankRecordFactor := by unfold SiteSchedule.bankRecordFactor Epoch.Round.epochRecordFactor; positivity
  have bankLe := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (show (0 : ℝ) < S.bankRecordFactor by exact_mod_cast hb)
    (show (S.bankRecordFactor : ℝ) ≤ (S.bankRecordFactor+1 : ℕ) by exact_mod_cast Nat.le_succ S.bankRecordFactor)
  have bank := (mul_le_mul_of_nonneg_left bankLe hτ.le).trans s.bank_rate
  have c : Real.logb 2 1040 ≤ 11 := calc
    _ ≤ Real.logb 2 ((2 : ℝ)^11) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
    _ = 11 := by rw [Real.logb_pow]; norm_num
  calc
    (s.τ : ℝ)*Real.logb 2 S.publicProgramFactor =
        (s.τ : ℝ)*(Real.logb 2 1040+Real.logb 2 S.bankRecordFactor) := by
      rw [SiteSchedule.publicProgramFactor,Nat.cast_mul,Real.logb_mul (by norm_num) (by exact_mod_cast hb.ne')]
      norm_num
    _ ≤ (s.τ : ℝ)*11+(s.α : ℝ)/10 := by rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_left c hτ.le) bank
    _ ≤ 3*(s.α : ℝ)/10 := by linarith [s.tau_small]


/-- For every positive cube dimension the fixed subdivision multiplier contributes
less than eleven binary digits per epoch. An enlarged auxiliary exponent absorbs this term while preserving the
original seed multiplicity and the prescribed public and private thresholds. -/
theorem eventually_calibrated_bank_word_room {a x : ℕ} (s : EpochScales S a x) (dim : 1 ≤ a)
    (headerFactor : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n:ℝ)^ω) →
      ∀ d, d+1 = initialDepth (Fin (Fintype.card (Cube D))) r n →
      let q := Fintype.card (Cube D)
      let deg := Fintype.card (Direction q)
      let H := seedChannelWidth n r q d
      let cap := seedBoxCapacity n r q d deg
      let dB := seedDescriptionWidth n r q d (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)
      let b := width n (s.α : ℝ)
      let T := epochs (s.τ : ℝ) n
      let M := S.publicProgramFactor^T*baseMass deg cap H b dB
      5*b*(S.publicProgramFactor^T*seedPublicBase deg) ≤ TeamScales.width n (1/100) ∧
        7*M ≤ TeamScales.width n (1/5) ∧ 7*M < 2^(60*logWidth r n) := by
  have hα : 0 < (s.α : ℝ) := by exact_mod_cast s.alpha_pos
  have αcube := s.alpha_cube
  have adim := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ a by exact_mod_cast dim) hα.le
  exact room_of_exponent S s (3*(s.α : ℝ)) (by linarith) (by linarith) (calibrated_program_rate S s) headerFactor

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.W0048
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalPhysicalPassGuard
section
/-! # Native zero-padding and original site checks for a physical cube path -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal.CellEntries
open scoped Classical BigOperators

variable {n d blocks b h K s D : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type} {Param Gadget : Type*}
    [Fintype Cell] [DecidableEq Cell] (N : Network D P bits) (cell : N.Site → Cell)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (tags : N.Tables (Entry Param Gadget))
    (ports : Ports bits) (pos : Packet n d blocks → TableEntry n b h K s → Gadget)

/-- The two real endpoint pins on all padded physical slots, including
every unused slot of the common packet capacity. -/
def Path.Pins (a : Path N cell n d blocks b h K s) : Prop :=
  ∀ i ∉ Set.range slot, readEnd a.2.1 a.2.2.1 false i = false ∧ readEnd a.2.1 a.2.2.1 true i = false

/-- The physical path's tagged guard consists exactly of all native
padding pins and all original site checks. Each selected cube table
address is a passing scalar occurrence, irrespective of its field value. -/
theorem pathTag_nonzero_iff (a : Path N cell n d blocks b h K s) :
    pathTag N cell slot tags ports pos a ≠ 0 ↔ Path.Pins N cell slot a ∧
      ∀ v, tags v (pathEdges slot a v) (fun p => ports p.val) ≠ 0 := by
  unfold pathTag globalEntry
  have cubes : ∏ i, assignmentEntry (packetNetwork D b s (a.2.2.2.1 i))
      (packetTables (fun p => gadget (Param:=Param) (pos i p)) D (a.2.2.2.1 i))
      (a.2.2.2.2 i) (a.2.2.1 i) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Finset.prod_ne_zero_iff.mpr
    intro v _
    exact WithZero.coe_ne_zero
  rw [mul_ne_zero_iff]
  refine (and_iff_left cubes).trans ?_
  unfold host
  split_ifs with pad
  · change (∏ c, ∏ v : {v : N.Site // cell v=c}, _) ≠ 0 ↔ _
    constructor
    · intro nz
      refine ⟨pad,fun v => ?_⟩
      have hc := Finset.prod_ne_zero_iff.mp nz (cell v) (Finset.mem_univ _)
      exact Finset.prod_ne_zero_iff.mp hc ⟨v,rfl⟩ (Finset.mem_univ _)
    · rintro ⟨_,sites⟩
      exact Finset.prod_ne_zero_iff.mpr fun c _ => Finset.prod_ne_zero_iff.mpr fun v _ => sites v.val
  · exact ⟨fun h => (h rfl).elim,fun h => (pad h.1).elim⟩

end Cube.Physical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEnrichedLeafPayload
section
/-! # Scalar counts on the equality subdivisions actually installed by an enriched epoch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening Cover Epoch Epoch.Round Adaptive Packing


variable {D k exp : ℕ} {Team Param Gadget P : Type} [Fintype Team] [Fintype Param] {bits : P → ℕ}

/-- Cast both a tagged site and its actual record fields along the same equality
of layouts. The scalar charge is unchanged at the corresponding physical box. -/
theorem PayloadBound.sameLayout {α : Type*} (net : α → Network D P bits) {a b : α} (eq : a = b)
    (t : Tracked Team Param Gadget exp (net a)) (data : RecordData (net a))
    (h : PayloadBound t.tags data.payload) :
    PayloadBound ((sameStorage (congrArg net eq)).tracked t).tags
      (cast (congrArg (fun a => RecordData (net a)) eq) data).payload := by
  subst b
  exact h.stored (Storage.id _)

/-- The old site factors keep their own scalar payload. Every new equality
site has value zero or one and therefore carries zero scalar occurrences. -/
theorem PayloadBound.subdivision {N : Network D P bits} (t : Tracked Team Param Gadget exp N)
    (routes : N.WireRoutes) (data : RecordData N) (h : PayloadBound t.tags data.payload) :
    PayloadBound (t.subdivide routes).tags (Sum.elim data.payload (fun _ => 0)) := by
  classical
  intro v z x g
  rcases v with old | new
  · exact h old _ _ g
  · change (counters (if _ then 1 else (0 : Entry Param Gadget))).2 g ≤ 0
    split <;> rfl

namespace EnrichedSiteReplay

open PackedHistoryCircuit.Normalized

universe u

variable {m d : ℕ} [NeZero D] {K : Type} [Field K] [Fintype P]
  {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
  {A : ℕ → Type u} {view : S.GeometricView d P bits A} {F : S.EnrichedProgram d view}
  {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
  {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}
  (run : PackedHistoryCircuit.Normalized.SiteSchedule.EnrichedExecution F input route)

/-- The conditioned tag table and payload map travel through precisely the
same original-pack equality, geodesic equality subdivision and leaf-state save. -/
theorem installed_payloadBound (fields : ∀ i, RecordData (input i).layout)
    (i : Fin (S.fanIn^S.rounds)) (t : Tracked Team Param Gadget exp (input i).layout)
    (h : PayloadBound t.tags (fields i).payload) :
    PayloadBound (installed run i t).tags ((run.initialSites i).installedData (run.inputFields fields i)).payload := by
  let d := run.initialSites i
  let moved := (sameStorage (congrArg Pack.layout (run.originalPack i).symm)).tracked t
  let r := d.routes.routes S.radius
  have original := h.sameLayout (fun p : Pack D P bits K => p.layout) (run.originalPack i).symm t (fields i)
  have subdiv := original.subdivision moved r (run.inputFields fields i)
  let data : RecordData (d.pack.layout.subdivide r) :=
    ⟨Sum.elim (run.inputFields fields i).prior (fun _ => 0),Sum.elim (run.inputFields fields i).payload (fun _ => 0)⟩
  exact subdiv.sameLayout (fun p => p.pack.layout) d.realizes.symm (moved.subdivide r) data

end EnrichedSiteReplay
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEnrichedReplayPayload
section
/-! # Scalar occurrence budgets through actual enriched dense program histories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedSiteReplay

open Crossing Shortening Cover Epoch Epoch.Round Adaptive Packing PackedHistoryCircuit.Normalized
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u

variable {D m d exp : ℕ} [NeZero D] {K E P Team Param Gadget : Type} [Field K] [Field E]
  [Fintype P] [Fintype Team] [Fintype Param] {bits : P → ℕ} {e : PaidIdentity K D m}
  {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {A : ℕ → Type u}
  {view : S.GeometricView d P bits A} {F : S.EnrichedProgram d view}

omit [NeZero D] [Field K] in
private theorem save_payload {Q I : Type} [Fintype I] {n cap : ℕ} {widths : Q → ℕ}
    (p z : PlacedPack D Q widths K I n) (number : p.pack.layout.Edge ↪ Fin cap)
    (eq : z = p.dense number) (t : Tracked Team Param Gadget exp p.pack.layout)
    (r : RecordData p.pack.layout) (bound : PayloadBound t.tags r.payload) :
    let save : Storage p.pack.layout z.pack.layout := by rw [eq]; exact Storage.dense _ number
    PayloadBound (save.tracked t).tags
      (transferData eq.symm (⟨r.prior,r.payload⟩ : RecordData (p.dense number).pack.layout)).payload := by
  subst z
  exact bound.stored (Storage.dense _ number)

variable (save : F.SaveNames) (y : e.Entry → E)
  (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
    MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget)

omit [Fintype P] in
/-- Record fields and tagged entries are saved using the same physical dense
cable numbering and the same attained profile. -/
theorem move_payloadBound {j : ℕ} (hj : j < S.rounds) (c : Fin S.fanIn → A j)
    (tags : ∀ i, Tracked Team Param Gadget exp (view j (c i)).pack.layout)
    (r : ∀ i, RecordData (view j (c i)).pack.layout) (q : (F.stage ⟨j,hj⟩ c).Index e)
    (old : ∀ i, PayloadBound (tags i).tags (r i).payload) :
    PayloadBound (((storage save) ⟨j,hj⟩ c q).tracked
      (DenseReplay.stageOutput (F.stage ⟨j,hj⟩ c) tags e y hy pos q)).tags (F.saveData save ⟨j,hj⟩ c q r).payload := by
  let i : Fin S.rounds := ⟨j,hj⟩
  let s := F.stage i c
  let raw : RecordData (s.result e q).pack.layout :=
    ⟨s.resultPrior e q (fun h => (r h).prior),s.resultPayload e q (fun h => (r h).payload)⟩
  have stage := DenseReplay.stageOutput_payloadBound s tags e y hy pos q (fun h => (r h).payload) old
  exact save_payload (s.result e q) (view (j+1) (F.advance i c q)) (save.number i c q)
    (save.stored i c q) (DenseReplay.stageOutput s tags e y hy pos q) raw stage

/-- Enumerate the original team positions as in the nested tagged replay. -/
noncomputable local instance {n : ℕ} : Fintype (Port S.fanIn Team n) := Replay.batchFinite S.fanIn Team n

omit [Fintype P] in
/-- Through the complete nested tree, the conditioned specialized tags on every
actual stored history obey the very `F.replayRecords` payload at that history. -/
theorem replay_payloadBound (n : ℕ) (hn : n ≤ S.rounds) (flat : Fin (S.fanIn^n) → A 0)
    (tags : ∀ i, Tracked Team Param Gadget exp (view 0 (flat i)).pack.layout)
    (r : ∀ i, RecordData (view 0 (flat i)).pack.layout)
    (old : ∀ i, PayloadBound (tags i).tags (r i).payload) (q : F.FlatHist n hn flat) :
    PayloadBound (Replay.publicReplay F.system (fun j a => (view j a).pack.layout)
      (DenseReplay.move F y hy pos (storage save)) n hn _ (Replay.flatInputs _ n flat tags) q).tags
      (F.replayRecords save n hn flat r q).payload := by
  induction n with
  | zero => exact old 0
  | succ n ih =>
    let hj := Nat.lt_of_succ_le hn
    let sub (j : Fin S.fanIn) (x : Fin (S.fanIn^n)) := flat (copyIndex S.fanIn n (j,x))
    let c (j : Fin S.fanIn) := (F.system.layer n).state
      ((F.system.histories n hj.le (leavesEquiv S.fanIn _ n (sub j))).term (q.1 j))
    let tr (j : Fin S.fanIn) := Replay.publicReplay F.system (fun l a => (view l a).pack.layout)
      (DenseReplay.move F y hy pos (storage save)) n hj.le _
      (Replay.flatInputs _ n (sub j) (fun x => tags (copyIndex S.fanIn n (j,x)))) (q.1 j)
    let recs (j : Fin S.fanIn) := F.replayRecords save n hj.le (sub j) (fun x => r (copyIndex S.fanIn n (j,x))) (q.1 j)
    have bounds (j) : PayloadBound (tr j).tags (recs j).payload :=
      ih hj.le (sub j) (fun x => tags (copyIndex S.fanIn n (j,x))) (fun x => r (copyIndex S.fanIn n (j,x)))
        (fun x => old _) (q.1 j)
    exact move_payloadBound (F := F) save y hy pos hj c tr recs q.2 bounds

variable {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
  {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}
  (run : PackedHistoryCircuit.Normalized.SiteSchedule.EnrichedExecution F input route)

/-- Flattening the external port labels does not alter the scalar counts at an
internal site. The attained specialized site term is charged to its own stored
record map from the enriched program. -/
theorem term_payloadBound (t : ∀ i, Tracked Team Param Gadget exp (input i).layout)
    (r : ∀ i, RecordData (input i).layout) (old : ∀ i, PayloadBound (t i).tags (r i).payload)
    (q : F.Hist run.flat) :
    PayloadBound (term run save y hy pos t q).tags (run.recordFields r save q).payload := by
  have result := replay_payloadBound save y hy pos S.rounds le_rfl run.flat (fun i => installed run i (t i))
    (fun i => (run.initialSites i).installedData (run.inputFields r i)) (fun i => installed_payloadBound run r i (t i) (old i)) q
  exact fun v z x g => result v z _ g

end Diagonal.CellEntries.EnrichedSiteReplay

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalFragmentEndData
section
/-! # The true supplied bits indexed by the numeric fragment operands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.CellAddresses Packing.Inherited Cube.Physical


open scoped Classical

variable {D C m n : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (ports : Ports bits) (ends : Bool → LiveBit N cell → Bool)

/-- The total numeric reader used by the fragment producer agrees with the
typed final-cell operand on its actual cell and slot range. -/
noncomputable def endData (c k : ℕ) : Bool :=
  if hc : c<C then
    let v : Fin C := ⟨c,hc⟩
    if hk : k<suppliedSize N cell v then Placement.endSupply N cell v edgeID portID ports ends ⟨k,hk⟩ else false
  else false

theorem endData_at (c : Fin C) (k : Fin (suppliedSize N cell c)) :
    endData N cell edgeID portID ports ends c.val k.val = Placement.endSupply N cell c edgeID portID ports ends k := by
  simp [endData,c.isLt,k.isLt]

/-- The canonical endpoint value may differ at the two ends of a crossing. -/
theorem endData_endpoint (side : Bool) (e : N.CrossingEdge cell) (j : Fin (N.width e.val)) :
    endData N cell edgeID portID ports ends (endpointCell N cell side e).val
      (endpointRow N cell edgeID portID side e+j.val) = ends side ⟨e,j⟩ := by
  let c := endpointCell N cell side e
  let u := endpointWord N cell c side e rfl
  have h := OAI.Computability.BorderVNP.Packing.Inherited.Placement.supplied_at N cell c edgeID portID ports ends u j
  have off := ordinal_val N cell edgeID portID c u j
  change (suppliedOrdinal N cell c edgeID portID u j).val = endpointRow N cell edgeID portID side e+j.val at off
  rw [←off,endData_at,h]
  change ends (decide (cell (N.src e.val) ≠ endpointCell N cell side e)) ⟨e,j⟩ = ends side ⟨e,j⟩
  cases side <;> simp [endpointCell,e.property]

variable {R V g : ℕ} (G : Network D (FreeBlock R V) (fun _ => g)) (atCell : G.Site → Fin C)
    (ei : G.Edge ↪ Fin m) (pi : FreeBlock R V ↪ Fin n) {lp : ℕ → ℕ × ℕ}
    (place : LivePlacement G atCell ei pi lp)

include place in
/-- The receiver slot of a grouped word is the true typed evaluator ordinal. -/
theorem placedOrdinal (c : Fin C) (p : {p : FreeBlock R V // atCell (G.attach p) = c}) (j : Fin g) :
    laneAddress lp ⟨p.val,j⟩ = (c.val,(suppliedOrdinal G atCell c ei pi (.inr p) j).val) := by
  rcases p with ⟨p,h⟩
  subst c
  change ((lp _).1,(lp _).2+j.val) = _
  rw [place p]
  exact Prod.ext rfl (ordinal_val G atCell ei pi (atCell (G.attach p)) (.inr ⟨p,rfl⟩) j).symm

include place in
/-- The physical address of every grouped lane reads the indicated external bit. -/
theorem endData_group (input : Ports (fun _ : FreeBlock R V => g)) (routed : Bool → LiveBit G atCell → Bool)
    (a : Σ _ : FreeBlock R V, Fin g) :
    let pos := laneAddress lp a
    endData G atCell ei pi input routed pos.1 pos.2 = input a.1 a.2 := by
  rcases a with ⟨p,j⟩
  intro pos
  have addr := placedOrdinal G atCell ei pi place (atCell (G.attach p)) ⟨p,rfl⟩ j
  change endData _ _ _ _ _ _ (laneAddress lp ⟨p,j⟩).1 (laneAddress lp ⟨p,j⟩).2 = _
  rw [addr,endData_at]
  exact OAI.Computability.BorderVNP.Packing.Inherited.Placement.supplied_at G atCell (atCell (G.attach p)) ei pi input routed (.inr ⟨p,rfl⟩) j

/-- Every finite supplied index is a lane of exactly the type used by the
physical translator, independent of which finite enumeration is synthesized. -/
theorem suppliedOrdinal_surj {A : Type} (loc : N.Site → A) (c : A) (k : Fin (suppliedSize N loc c)) :
    ∃ (u : Supplied N loc c) (j : Fin (suppliedWidth N loc c u)), suppliedOrdinal N loc c edgeID portID u j = k := by
  let ord := CellSlabs.ordinal (suppliedRow N loc c edgeID portID) (suppliedWidth N loc c)
  exact ⟨(ord.symm k).1,(ord.symm k).2,ord.apply_symm_apply k⟩

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalFragmentValues
section
/-! # Full restored evaluator bank and report tail -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

/-- The decoder copies the original report suffix after restoring all logical slots. -/
theorem expand_append_tail (width : ℕ) (tail : List Bool) (pos : ℕ) (ss : List Span) :
    expand width tail pos ss = expand width [] pos ss ++ tail := by
  induction ss generalizing pos with
  | nil => simp [expand]
  | cons s ss ih => simp [expand,ih,List.append_assoc]

end RoutingISA.SparseExterior

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.Directory Packing.CellAddresses Packing.Inherited BorderVNP.Cube
open Cube.Physical RoutingISA.SparseExterior
open scoped Classical

variable {D R r w link V g C m n entries desc : ℕ} (N : Network D (FreeBlock R V) (fun _ => g))
    (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin m) (portID : FreeBlock R V ↪ Fin n)
    {l : HostScatter.Layout} {mem : ℕ → ℕ} (rows : CableRows N cell edgeID portID l mem)
    (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g) (pp lp : ℕ → ℕ × ℕ) (supplied : ℕ → ℕ)
    (place : LivePlacement N cell edgeID portID lp) (counts : ∀ c : Fin C, supplied c.val = suppliedSize N cell c)
    (privateAfter : ∀ j : Fin entries, supplied (pp j.val).1 ≤ (pp j.val).2)
    (input : FreePort R r w → Bool) (ends : Bool → LiveBit N cell → Bool)

local notation "bank" => fillFree hg room input (fun _ => false)
local notation "data" => endData N cell edgeID portID bank ends
local notation "dir" => freeDirectory R r w link V g entries desc
local notation "quads" => stream l mem supplied (Layout.directory dir pp lp)

include rows place counts privateAfter in
/-- At every typed ordinal, restored bits give the true evaluator's external
argument with distinct routed crossing ends and zero in unused grouped lanes. -/
theorem expand_endSupply_bit (c : Fin C) (tail : List Bool) (k : Fin (suppliedSize N cell c))
    (order : Ordered (supplied c.val) 0 (spans quads data c.val)) :
    (expand (supplied c.val) tail 0 (spans quads data c.val))[k.val]? =
      some (Placement.endSupply N cell c edgeID portID bank ends k) := by
  obtain ⟨u,j,rfl⟩ := suppliedOrdinal_surj N edgeID portID cell c k
  rw [← endData_at]
  rcases u with u | p
  · exact expand_boundary_lane_read rows supplied _ data c u j tail order
  · let a : Σ _ : FreeBlock R V, Fin g := ⟨p.val,j⟩
    let pos := laneAddress lp a
    let k := suppliedOrdinal N cell c edgeID portID (.inr p) j
    have addr := placedOrdinal N cell edgeID portID place c p j
    change laneAddress lp a = (c.val,k.val) at addr
    by_cases h : a ∈ Set.range (freeLane hg room)
    · obtain ⟨z,hz⟩ := h
      have read := expand_free_lane_read (entries := entries) (desc := desc) hg room pp lp supplied
        (live_base_fits N cell edgeID portID place supplied counts) l mem data z tail
      dsimp only at read
      rw [hz,addr] at read
      exact read order
    · have read := expand_unused_lane (desc := desc) N cell edgeID portID rows hg room pp lp place supplied
        counts privateAfter data tail a h
      dsimp only at read
      rw [addr] at read
      have b := endData_group N cell edgeID portID place bank ends a
      change (data) (laneAddress lp a).1 (laneAddress lp a).2 = (bank) a.1 a.2 at b
      rw [addr] at b
      have zero : (bank) a.1 a.2 = false := Function.extend_apply' _ _ _ h
      exact (read order).trans (congrArg some (b.trans zero).symm)

include rows place counts privateAfter in
/-- Exact payload seen by the private field evaluator after sparse decoding,
including its original full report tail. -/
theorem expand_endSupply (c : Fin C) (tail : List Bool)
    (order : Ordered (supplied c.val) 0 (spans quads data c.val)) :
    expand (supplied c.val) tail 0 (spans quads data c.val) =
      List.ofFn (Placement.endSupply N cell c edgeID portID bank ends) ++ tail := by
  rw [expand_append_tail]
  apply congrArg (· ++ tail)
  have hn := expand_length [] (spans quads data c.val) order
  simp only [Nat.zero_add,List.length_nil,Nat.add_zero] at hn
  replace hn := hn.trans (counts c)
  apply List.ext_getElem (by simpa only [List.length_ofFn] using hn)
  intro i hi hbound
  let j : Fin (suppliedSize N cell c) := ⟨i,hi.trans_eq hn⟩
  have h := expand_endSupply_bit (desc := desc) N cell edgeID portID rows hg room pp lp supplied place
    counts privateAfter input ends c [] j order
  exact (Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans h)).trans (List.getElem_ofFn ..).symm

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalFragmentSourceWords
section
/-! # Reading the actual sparse source operands in the receiving team's memory

The physical directory uses one absolute source pointer per interval. Crossing
bits at that pointer must be the selected end of the routed assignment; the
two free fields must be the actual substituted bit and programmed literal.
Each owner only reads the spans of its assigned cells.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.CellAddresses Packing.Directory BorderVNP.Cube Cube.Physical
open RoutingISA RoutingISA.SparseExterior VPVNP.BurstRAM
open scoped Classical

variable {D R r w link V g C m n : ℕ} (N : Network D (FreeBlock R V) (fun _ => g))
    (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin m) (portID : FreeBlock R V ↪ Fin n)
    (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g) (lp : ℕ → ℕ × ℕ)
    (origin stride : ℕ) (input : FreePort R r w → Bool) (ends : Bool → LiveBit N cell → Bool)

/-- Physical source-word readback at the actual owner of each cell. Only bits
present in the chronological fragment stream require a memory read. -/
structure SourceWords (mem : Fin C → ℕ → ℕ) : Prop where
  crossing : ∀ (side : Bool) (e : N.CrossingEdge cell) (j : Fin (N.width e.val)),
    let c := endpointCell N cell side e
    mem c (origin+c.val*stride+endpointRow N cell edgeID portID side e+j.val) = (ends side ⟨e,j⟩).toNat
  free : ∀ z : FreePort R r w,
    let a := freeLane hg room z
    let c := cell (N.attach a.1)
    mem c (origin+c.val*stride+(laneAddress lp a).2) = (input z).toNat

local notation "bank" => fillFree hg room input (fun _ => false)
local notation "data" => endData N cell edgeID portID bank ends

/-- Protected subsequent stores transport true source readbacks without
requiring any protected address in another team's memory. -/
theorem SourceWords.protected {before after : Fin C → ℕ → ℕ}
    (words : SourceWords N cell edgeID portID hg room lp origin stride input ends before)
    (placement : LivePlacement N cell edgeID portID lp)
    (keep : ∀ c, ∀ j < suppliedSize N cell c, after c (origin+c.val*stride+j) = before c (origin+c.val*stride+j)) :
    SourceWords N cell edgeID portID hg room lp origin stride input ends after := by
  constructor
  · intro side e j c
    let k := endpointRow N cell edgeID portID side e
    have hk : k+j.val < suppliedSize N cell c :=
      (Nat.add_lt_add_left j.isLt _).trans_le (endpointRow_fits N cell edgeID portID side e)
    have move := keep c (k+j.val) hk
    rw [←Nat.add_assoc] at move
    exact move.trans (words.crossing side e j)
  · intro z a c
    have addr := placedOrdinal N cell edgeID portID placement c ⟨a.1,rfl⟩ a.2
    have fit : (laneAddress lp a).2 < suppliedSize N cell c := by rw [addr]; exact Fin.isLt _
    exact (keep c _ fit).trans (words.free z)

variable {W entries desc : ℕ} (pp : ℕ → ℕ × ℕ) (supplied : ℕ → ℕ)
    (placement : LivePlacement N cell edgeID portID lp)
    (counts : ∀ c : Fin C, supplied c.val = suppliedSize N cell c)
    (privateAfter : ∀ j : Fin entries, supplied (pp j.val).1 ≤ (pp j.val).2)
    {l : HostScatter.Layout} {geo : ℕ → ℕ} (rows : CableRows N cell edgeID portID l geo)
    (bases : ∀ c : Fin C, geo (l.cells+2*c.val+1) = origin+c.val*stride)
    {actual : Fin C → Memory W}
    (words : SourceWords N cell edgeID portID hg room lp origin stride input ends (fun c => readings (actual c)))

local notation "dir" => freeDirectory R r w link V g entries desc
local notation "quads" => stream l geo supplied (Layout.directory dir pp lp)

include rows placement counts privateAfter bases words in
/-- Every physical source word in a selected cell's span list contains the
Boolean bit of that cell's canonical supplied evaluator operand. -/
theorem spans_source_reads (c : Fin C) : ∀ s ∈ spans quads data c.val, s.Reads (actual c) := by
  intro s mems
  obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mems
  obtain ⟨hit,own⟩ := List.mem_filter.mp mq
  have hc : q.cell = c.val := of_decide_eq_true own
  apply Quad.span_reads
  intro j
  have cross (side : Bool) (inPass : q ∈ (List.range l.count).filterMap (cable l geo side)) :
      (actual c (q.source+j.val)).val = ((data) q.cell (q.start+j.val)).toNat := by
    obtain ⟨k,hk,source⟩ := List.mem_filterMap.mp inPass
    obtain ⟨e,_,_,eq⟩ := (cable_some_iff rows (List.mem_range.mp hk) side q).mp source
    subst q
    let v := endpointCell N cell side e
    have name : v = c := Fin.ext hc
    subst c
    change readings (actual v) (geo (l.cells+2*v.val+1)+endpointRow N cell edgeID portID side e+j.val) =
      ((data) v.val (endpointRow N cell edgeID portID side e+j.val)).toNat
    rw [bases]
    exact (words.crossing side e j).trans (congrArg Bool.toNat (endData_endpoint N cell edgeID portID bank ends side e j).symm)
  rcases List.mem_append.mp hit with h | h
  · rcases List.mem_append.mp h with h | h
    · exact cross false h
    · exact cross true h
  · let base := fun c => geo (l.cells+2*c+1)
    have loc := (stream_located l geo supplied (Layout.directory dir pp lp) q (List.mem_append_right _ h)).2
    obtain ⟨z,address⟩ := (liveQuads_atBit_iff hg room pp lp supplied base privateAfter
      (live_base_fits N cell edgeID portID placement supplied counts) (q.atBit j)).mp
      ⟨q,(show q ∈ liveQuads (dir) pp lp supplied base from h),j,rfl⟩
    let a := freeLane hg room z
    let v := cell (N.attach a.1)
    have owner := congrArg Prod.fst address
    have disp := congrArg Prod.snd address
    change (lp (a.1.1.val*V+a.1.2.val)).1 = q.cell at owner
    change (laneAddress lp a).2 = q.start+j.val at disp
    have hv := congrArg Prod.fst (placement a.1)
    change (lp (a.1.1.val*V+a.1.2.val)).1 = v.val at hv
    have hcell := Fin.ext ((hv.symm.trans owner).trans hc)
    have atBit := endData_group N cell edgeID portID placement bank ends a
    rw [address] at atBit
    change (data) q.cell (q.start+j.val) = (bank) a.1 a.2 at atBit
    have bit := fillFree_read hg room input (fun _ => false) z
    change (bank) a.1 a.2 = input z at bit
    rw [atBit,bit,loc,hc,bases,Nat.add_assoc,←disp,←hcell]
    exact words.free z

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalFragmentPublishedReads
section
/-! # All sparse source reads of the actual native fragment emitter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open VPVNP.BurstRAM Crossing Packing Packing.Directory Packing.CellAddresses
open RoutingISA RoutingISA.SparseExterior Cube.Physical

variable {D R r w link V g m n C entries desc W : ℕ}
    (N : Network D (FreeBlock R V) (fun _ => g)) (cell : N.Site → Fin C)
    (edgeID : N.Edge ↪ Fin m) (portID : FreeBlock R V ↪ Fin n)
    (head base : ℕ) (old : Memory W) (geo : ℕ → ℕ) (actual : Fin C → Memory W)
    (hg : 0<g) (room : r*(2*w+R*link) ≤ V*g) (pp lp : ℕ → ℕ × ℕ)
    (origin stride : ℕ) (place : LivePlacement N cell edgeID portID lp)
    (input : FreePort R r w → Bool) (ends : Bool → LiveBit N cell → Bool)

local notation "f" => FragmentRows.Layout.fromFrame head geo
local notation "bank" => fillFree hg room input (fun _ => false)
local notation "data" => endData N cell edgeID portID bank ends
local notation "dir" => freeDirectory R r w link V g entries desc
local notation "published" => readings (Directory.ISA.publish old head base (Layout.directory dir pp lp))

include place in
/-- The canonical per-cell source operand proof for the exact stream read
by the actual native emitter from the published seven-word delivery directory. -/
theorem published_span_reads (c : Fin C)
    (rows : CableRows N cell edgeID portID (f).host geo)
    (counts : ∀ v : Fin C, geo ((f).supplied+v.val) = suppliedSize N cell v)
    (privateAfter : ∀ j : Fin entries, geo ((f).supplied+(pp j.val).1) ≤ (pp j.val).2)
    (bases : ∀ v : Fin C, geo ((f).host.cells+2*v.val+1) = origin+v.val*stride)
    (read : SourceWords N cell edgeID portID hg room lp origin stride input ends (fun v => readings (actual v)))
    (original : readings old (head+8)=base) (apart : head+9 < base)
    (rowRoom : ((dir).directory pp lp).length < 2^W)
    (words : ∀ i : Fin ((dir).directory pp lp).length, ∀ x ∈ ((dir).directory pp lp)[i.val].words, x<2^W)
    (ptr : geo (head+8)=published (head+8)) (num : geo (head+9)=published (head+9))
    (kept : ∀ addr, base ≤ addr → addr < base+7*((dir).directory pp lp).length → geo addr=published addr) :
    ∀ s ∈ spans ((f).stream geo) data c.val, s.Reads (actual c) := by
  rw [FragmentRows.stream_from_published old head base dir pp lp geo original apart rowRoom words ptr num kept]
  exact spans_source_reads N cell edgeID portID hg room lp origin stride input ends pp
    (fun v => geo ((f).supplied+v)) place counts privateAfter rows bases read c

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalFragmentHostWords
section
/-! # End-bank reads at the canonical supplied addresses of each native host owner -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.CellAddresses BorderVNP.Cube Cube.Physical Cube.NativeIntervals
open Cube.HostAddress Cube.HostScatter Cube.Tally VPVNP.MotifBase
open RoutingISA VPVNP.BurstRAM


variable {D C m n M dim d blocks b h K s W : ℕ} {P Team : Type} [Fintype P]
    {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin C)
    (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n) (il : NativeIntervals.Layout)
    (ord : N.CrossingEdge cell ≃ Fin M) (row : Fin M ↪o Fin il.count)
    (label : Fin C → Label (dim+1) d) (axis : Fin (dim+1)) (group : Fin d → Team) (num : Team ↪ ℕ)
    (pub : Team → Arg → Word W) (initial : Team → Memory W) (origin stride : ℕ)

/-- The native chooser, bin scan, cell owner and actual host cable rows used
by the source readback. There are no assumptions on the values at the written
crossing-word destinations. -/
structure HostTables (before scan : Team → ℕ → ℕ) (hz : d^(dim+1)=il.alphabet) : Prop where
  resident : ∀ t, ResidentRows (hostLayout pub initial t) il (before t) (scan t) (readings (initial t)) dim d blocks b h K s
  physical : ∀ t, PhysicalRows N cell il (before t) ord row Fin.valEmbedding label (productCode dim d il.alphabet hz)
  image : ∀ t, il.Image (before t) il.count (scan t)
  teamID : ∀ t, (hostLayout pub initial t).team = num t
  cellOwner : ∀ t c, readings (initial t) ((hostLayout pub initial t).cells+2*c.val) = num (group (label c axis))
  cables : ∀ t, CableRows N cell edgeID portID (hostLayout pub initial t) (readings (initial t))
  rowID : ∀ e, (row (ord e)).val = (edgeID e.val).val
  bases : ∀ t (c : Fin C), readings (initial t) ((hostLayout pub initial t).cells+2*c.val+1) = origin+c.val*stride
  room : ∀ c, suppliedSize N cell c ≤ stride

variable {before scan : Team → ℕ → ℕ} {hz : d^(dim+1)=il.alphabet}
    (tab : HostTables (blocks := blocks) (b := b) (h := h) (K := K) (s := s)
      N cell edgeID portID il ord row label axis group num pub initial origin stride before scan hz)
    {single : SingleSlot dim d blocks (h*b) → Bool} {ends : Packet dim d blocks → Ends dim → Fin (h*b) → Bool}
    (banks : EndBanks axis group (fun t => (hostLayout pub initial t).packets) (fun t => (hostLayout pub initial t).singles)
      (fun t => readings (initial t)) single ends K s)
    (cap : ∀ u, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
      (crossWidth N cell ∘ ord.symm) u ≤ blocks*(h*b))

/-- The per-cell natural-word memory after the native owner has scattered its
packet and singleton bits, before writing the compact bundle and control rows. -/
def hostWords (c : Fin C) : ℕ → ℕ :=
  let t := group (label c axis)
  let l := hostLayout pub initial t
  l.prefix (readings (initial t)) l.count

include tab banks in
/-- The actual owner's host image contains the selected `readEnd` of the physical
packet assignment at the correct directed supplied-word address. -/
theorem host_crossing_word (side : Bool) (e : N.CrossingEdge cell) (j : Fin (N.width e.val)) :
    let c := endpointCell N cell side e
    let slot := packedSlotEmbedding N cell ord label blocks (h*b) cap ⟨e,j⟩
    hostWords label axis group pub initial c (origin+c.val*stride+endpointRow N cell edgeID portID side e+j.val) =
      (readEnd single ends side slot).toNat := by
  intro c slot
  let t := group (label c axis)
  have owners : endOwner axis group side slot.1 = t := by
    have pair := (packedSlot_address N cell ord label blocks (h*b) cap e j).1
    change slot.1 = _ at pair
    unfold endOwner
    rw [pair]
    cases side <;> rfl
  let l := hostLayout pub initial t
  let u : Boundary N cell c := ⟨e,by cases side; exact Or.inl rfl; exact Or.inr rfl⟩
  have h := crossing_after_host (pub := pub) (initial := initial) (number := num) (cells := Fin.valEmbedding)
    cap e j side tab.resident tab.physical tab.image tab.teamID tab.cellOwner
    (fun t => separate_destinations (tab.cables t) origin stride (tab.bases t) tab.room) banks
  dsimp only at h
  change (hostLayout pub initial (endOwner axis group side slot.1)).prefix
    (readings (initial (endOwner axis group side slot.1))) (hostLayout pub initial (endOwner axis group side slot.1)).count
    ((hostLayout pub initial (endOwner axis group side slot.1)).dest (readings (initial (endOwner axis group side slot.1)))
      (row (ord e)).val side+j.val) = _ at h
  rw [owners] at h
  have dest := chosen_dest_lane (tab.cables t) ord row tab.rowID c u side rfl j
  rw [tab.bases t c] at dest
  have idx := ordinal_val N cell edgeID portID c (.inl u) j
  change (suppliedOrdinal N cell c edgeID portID (.inl u) j).val =
    endpointRow N cell edgeID portID side e+j.val at idx
  rw [idx,←Nat.add_assoc] at dest
  change l.prefix (readings (initial t)) l.count (l.dest (readings (initial t)) (row (ord e)).val side+j.val) = _ at h
  change l.prefix (readings (initial t)) l.count _ = _
  rw [←dest]
  exact h

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalFragmentCommonRows
section
/-! # The common physical rank of a crossing edge in every native team's scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

/-- Every increasing enumeration of the same physical addresses gives the
same dense rank to each occupied edge, including the empty rectangle. -/
theorem ordered_rows_unique {E : Type*} {M K : ℕ} (o p : E ≃ Fin M) (r s : Fin M ↪o Fin K)
    (atEdge : ∀ e, r (o e) = s (p e)) : o = p ∧ r = s := by
  let f := o.symm.trans p
  have atRank (i : Fin M) : r i = s (f i) := by simpa [f] using atEdge (o.symm i)
  have mono : StrictMono f := fun i j h => s.lt_iff_lt.mp ((atRank i).symm ▸ (atRank j).symm ▸ r.strictMono h)
  have same := mono.eq_id
  constructor
  · apply Equiv.ext
    intro e
    have hit := congrFun same (o e)
    simpa [f] using hit.symm
  · apply RelEmbedding.ext
    intro i
    simpa only [congrFun same i, id_eq] using atRank i

/-- Use one chosen increasing physical numbering in all team-specific native
host readbacks, preserving every team's individual intermediate memory. -/
theorem common_ordered_rows {E Team : Type*} [Fintype E] {K : ℕ} (addr : E ↪ Fin K)
    (check : Team → (E ≃ Fin (Fintype.card E)) → (Fin (Fintype.card E) ↪o Fin K) → Prop)
    (found : ∀ t, ∃ o r, (∀ e, r (o e) = addr e) ∧ check t o r) :
    ∃ o r, (∀ e, r (o e) = addr e) ∧ ∀ t, check t o r := by
  obtain ⟨o,r,hr⟩ := exists_ordered_rows addr
  refine ⟨o,r,hr,?_⟩
  intro t
  obtain ⟨p,s,hs,checked⟩ := found t
  obtain ⟨rfl,rfl⟩ := ordered_rows_unique o p r s fun e => (hr e).trans (hs e).symm
  exact checked

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalFragmentWidthAgreement
section
/-! # The same native pair-width column at every original team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

open Crossing Physical


/-- Each numeric word of the full native width rectangle is the address
of a true pair of product labels, including the zero-width bins. -/
theorem product_pair_exists {dim d z k : ℕ} (hz : d^(dim+1)=z) (hk : k<z^2) :
    ∃ u, pairCode (productCode dim d z hz) u = k := by
  let key : Fin (z*z) := ⟨k,by rwa [←pow_two]⟩
  let p : Fin z × Fin z := finProdFinEquiv.symm key
  let code : Label (dim+1) d ≃ Fin z := finFunctionFinEquiv.trans (finCongr hz)
  refine ⟨(code.symm p.1, code.symm p.2),?_⟩
  rw [pairCode_eq]
  change (finProdFinEquiv (code (code.symm p.1),code (code.symm p.2))).val = k
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  exact congrArg Fin.val (finProdFinEquiv.apply_symm_apply key)

/-- Two native scans with the same physical edge ranks and labels agree
throughout the complete numeric width array, even when their intermediate
memories and sparse row directories differ. -/
theorem PhysicalRows.same_widths {D M dim d : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type}
    {N : Network D P bits} {cell : N.Site → Cell} {l : Layout} {ord : N.CrossingEdge cell ≃ Fin M}
    {r s : Fin M ↪o Fin l.count} {ca cb : Cell ↪ ℕ} {label : Cell → Label (dim+1) d}
    {hz : d^(dim+1)=l.alphabet} {before before' after after' : ℕ → ℕ}
    (a : PhysicalRows N cell l before ord r ca label (productCode dim d l.alphabet hz))
    (b : PhysicalRows N cell l before' ord s cb label (productCode dim d l.alphabet hz))
    (im : l.Image before l.count after) (im' : l.Image before' l.count after')
    (k : ℕ) (hk : k<l.alphabet^2) : after (l.widths+k) = after' (l.widths+k) := by
  obtain ⟨u,rfl⟩ := product_pair_exists hz hk
  exact (a.image_load im u).trans (b.image_load im' u).symm

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeCellRoster
section
/-! # Physical ownership of the cell dispatch rows through private packet preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM Evaluator TypedTaskBuilder CellPacket.Supplement.Batch

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- The team and row count come from the live frame. Each first word of a
three-word call row holds the original placement's owner at that global ordinal. -/
structure OwnerTable (pub : Arg → Word w) (m : Memory w) (f : Frame) (owner : ℕ → ℕ) : Prop where
  /-- All three scalar fields of the native directory. -/
  frame : Frame.ofMemory pub m = f
  /-- Its physically stored owner column. -/
  atRow : ∀ i < f.count, readings m (f.address i) = owner i

variable {m mt : Memory w} {f : Frame} {owner : ℕ → ℕ}

/-- A writer preserving the three scalars and first word of each call row
preserves the entire owner table. -/
theorem OwnerTable.kept (old : OwnerTable pub m f owner)
    (fields : ∀ k ∈ [0,14,15], mt ((pub 0).val+k)=m ((pub 0).val+k))
    (keep : ∀ i < f.count, mt (f.address i)=m (f.address i)) : OwnerTable pub mt f owner := by
  constructor
  · rw [←old.frame]
    simp only [Frame.ofMemory,show mt (pub 0).val=m (pub 0).val from fields 0 (by decide),
      fields 14 (by decide),fields 15 (by decide)]
  · intro i hi
    change (mt (f.address i)).val=_
    rw [keep i hi]; exact old.atRow i hi

/-- The native seven-word task builder emits the true owner column, including
every row assigned to a different team and each cell with no private boxes. -/
theorem ownerTable_published (l : TypedTaskBuilder.Layout) (src : ℕ → ℕ)
    (fp : (pub 0).val=l.frame) (fields : l.Fields src) (room : l.Room src w)
    (image : readings m=l.published src) : OwnerTable pub m ⟨l.team,l.calls,l.cells⟩ (l.owner src) := by
  refine ⟨dispatch_frame l src pub m fp fields room image,?_⟩
  intro i hi
  have addr : (Frame.mk l.team l.calls l.cells).address i=l.call i := by
    simp [Frame.address,TypedTaskBuilder.Layout.call,Nat.add_comm,Nat.mul_comm]
  rw [addr,image,l.published_owner src room hi]

/-- Patching the four descriptor triples and merged count of each owned cell
retains the complete global dispatch directory. The native geometry's sorted
markers and the reserved merged-count interval give both write footprints. -/
theorem ownerTable_supplemented {Site : Type} (rows : CellControlRows.Layout) (src : ℕ → ℕ)
    (placed : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (fp : (pub 0).val=rows.frame) (fields : rows.toLayout.Fields src) (room : rows.toLayout.Room src w)
    (image : readings m=rows.toLayout.published src)
    (span : ∀ c < rows.cells, src (rows.sorted+rows.padded+(rows.stops+c))-src (rows.sorted+rows.padded+c)-1 =
      3*((placed c).parts.length+3))
    (low : rows.frame+16 ≤ rows.sorted ∧ rows.frame+16 ≤ rows.merged)
    (high : rows.sorted+rows.padded ≤ rows.calls ∧ rows.merged+rows.cells ≤ rows.calls) :
    let owned := produced rows src placed geom extra
    let count := rows.before src rows.cells
    OwnerTable pub (written m (fun i => (owned i).cell) count)
      ⟨rows.team,rows.calls,rows.cells⟩ (rows.owner src) := by
  intro owned count
  have original := ownerTable_published rows.toLayout src fp fields room image
  apply original.kept
  · intro k hk
    have small : k < 16 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; omega
    apply preserve m _ (i:=0) (Nat.zero_le count)
    intro j _ hj
    obtain ⟨merged,_,_,tail⟩ := SignedTaskArena.produced_addresses rows src placed geom extra room hj span
    change (owned j).layout.merged=rows.merged+_ at merged
    change rows.sorted ≤ (owned j).layout.tail at tail
    change _ ≠ (owned j).layout.merged ∧ (_ < (owned j).layout.tail ∨ _)
    rw [fp]; exact ⟨by omega,Or.inl (by omega)⟩
  · intro i _
    apply preserve m _ (i:=0) (Nat.zero_le count)
    intro j _ hj
    have bound := (global_spec rows.toLayout src hj).1
    obtain ⟨merged,_,endTail,_⟩ := SignedTaskArena.produced_addresses rows src placed geom extra room hj span
    change (owned j).layout.merged=rows.merged+_ at merged
    change (owned j).layout.tail+12 < rows.sorted+rows.padded at endTail
    change i*3+rows.calls ≠ (owned j).layout.merged ∧ (_ ∨ (owned j).layout.tail+12 ≤ i*3+rows.calls)
    exact ⟨by omega,Or.inr (by omega)⟩

/-- Every genuine sparse serializer return preserves the real call header and
owner words using its actual three write regions. -/
theorem OwnerTable.sparse (old : OwnerTable pub m f owner) (l : SparseExterior.Layout)
    (owned : ℕ → SparseExterior.Owned) (fp : (pub 0).val=l.frame) (loaded : l.Loaded (readings m))
    (frame : l.frame+92 < 2^w) (header : l.control+36 < 2^w)
    (initial : ∀ i < l.count, (owned i).Initial l i m)
    (safe : ∀ i < l.count, ∀ j < i, ∀ a, (owned i).Source l i a → (owned j).Outside l j a)
    (registers : ∀ i < l.count, ∀ k ∈ [0,14,15], (owned i).Outside l i (l.frame+k))
    (owners : ∀ i < l.count, ∀ j < f.count, (owned i).Outside l i (f.address j))
    {s : Bank w} (r : Returns SparseExterior.prepare pub mac s m) :
    OwnerTable pub r.val.2.2 f owner := by
  obtain ⟨es,t,next,run,_,effect,_⟩ := SparseExterior.prepare_run (pub:=pub) (mac:=mac) s m l owned fp
    loaded frame header initial safe
  have output := (r.property.unique_of_deterministic SparseExterior.ordinary.1 run).2.2
  rw [output]
  have keep (a : ℕ) (clear : ∀ j < l.count, (owned j).Outside l j a) : next a=m a := by
    apply Fin.ext
    change readings next a=readings m a
    rw [effect]
    exact SparseExterior.written_preserve l owned (readings m) (i:=0) (Nat.zero_le _) a fun j _ hj => clear j hj
  exact old.kept (fun k hk => keep _ (fp ▸ fun i hi => registers i hi k hk))
    (fun j hj => keep _ fun i hi => owners i hi j hj)

/-- The final real typed serializer leaves exactly the dispatch owner roster
given by the preceding physical writers. -/
theorem OwnerTable.typed {gen : CellMacro.Generator.Fragment CellMacro.Generator.IO} {n : ℕ}
    (old : OwnerTable pub m f owner) (rows : TypedRowsAt gen n pub m)
    {s : Bank w} (r : Returns TypedBatch.entry pub mac s m) : OwnerTable pub r.val.2.2 f owner := by
  obtain ⟨es,t,run,_,_⟩ := TypedBatch.entry_run pub mac s m rows.tasks rows.frame rows.width rows.base rows.len
    rows.space rows.allocated rows.stored rows.taskRoom
  rw [(r.property.unique_of_deterministic (by decide) run).2.2]
  obtain ⟨frame,keep⟩ := rows.control.survives
  rw [old.frame] at keep
  refine ⟨frame.trans old.frame,fun i hi => ?_⟩
  change (TypedBatch.written m rows.tasks rows.count (f.address i)).val=_
  rw [keep i hi]; exact old.atRow i hi

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI
end
end
end

-- CLEAN MODULE OAI.Compact.P125
section


-- ORIGINAL MODULE OAI.Fused.W0050
section


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryFlatPrivateSites
section
/-! # Full private programs on the actual flat ports of an enriched epoch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Diagonal.ExternalSew Diagonal.CellEntries
open scoped Classical
attribute [local instance] portFintype

variable {D k : ℕ} {K : Type*} {P : Type} [Fintype P] {bits : P → ℕ} {X : Type*} (leaf : X → Pack D P bits K)

/-- Present the initial private banks in the nested child order of the actual history. -/
noncomputable def nestedPrivatePrograms :
    (n : ℕ) → (flat : Fin (k^n) → X) → (∀ i, Site.Programs (leaf (flat i)).layout) →
    Site.Programs (parallelLeaves leaf n (leavesEquiv k _ n flat)).layout
  | 0, _, initial => fun v => (initial 0 v).castWidth (incoming_instances _ _)
  | n+1, flat, initial => fun ⟨j,v⟩ => by
    let sub := fun i : Fin k => fun z => flat (copyIndex k n (i,z))
    let children := fun i : Fin k => (parallelLeaves leaf n (leavesEquiv k _ n (sub i))).layout
    let prior := nestedPrivatePrograms n (sub j) (fun z => initial (copyIndex k n (j,z))) v
    exact prior.castWidth ((Inherited.Parallel.incoming_eq children j v).symm.trans (incoming_instances _ _))

/-- The nested original site names resolve to the original private bank of that flat leaf. -/
theorem nestedPrivatePrograms_birth (n : ℕ) (flat : Fin (k^n) → X)
    (initial : ∀ i, Site.Programs (leaf (flat i)).layout)
    (v : (parallelLeaves leaf n (leavesEquiv k _ n flat)).layout.Site) :
    let u := originalNames leaf n flat v
    (nestedPrivatePrograms leaf n flat initial v).birth = (initial u.1 u.2).birth := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases v with ⟨j,v⟩
    exact ih (fun z => flat (copyIndex k n (j,z))) (fun z => initial (copyIndex k n (j,z))) v

namespace Program

variable {m rounds : ℕ} [NeZero D] {K : Type} [Field K] {I : Type} [Fintype I]
    {A : ℕ → Type*} {B : Fin rounds → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)
    (flat : Fin (k^rounds) → A 0) (initial : ∀ i, Site.Programs (view 0 (flat i)).pack.layout) (q : F.Hist flat)

/-- The completed inner history's site programs, on the flattened ports of this output epoch. -/
noncomputable def flatPrivatePrograms : Site.Programs (flattenPack rounds (F.terminal flat q).pack).layout := by
  let src := nestedPrivatePrograms (fun z => (view 0 z).pack) rounds flat initial
  let final := F.replayPrivatePrograms store rows number rounds le_rfl (leavesEquiv k _ rounds flat) src q
  exact fun v => (final v).castWidth ((incoming_instances _ _).trans (Flat.incoming_eq rounds (F.terminal flat q).pack v).symm)

/-- The flat retained site of each original leaf still executes the private work fiber
of that leaf's very own birth program. -/
theorem flatPrivatePrograms_birth (j : Fin (k^rounds)) (v : (view 0 (flat j)).pack.layout.Site) :
    (F.flatPrivatePrograms store rows number flat initial q
      ((normalizedHosts F (namesStorage F store) flat q).site ⟨j,v⟩)).birth = (initial j v).birth := by
  let leaf := fun z => (view 0 z).pack
  let old := (originalNames leaf rounds flat).symm ⟨j,v⟩
  let src := nestedPrivatePrograms leaf rounds flat initial
  have saved : F.siteStorage store = namesStorage F store := rfl
  have h := F.replayPrivatePrograms_birth store rows number rounds le_rfl (leavesEquiv k _ rounds flat) src q old
  rw [saved] at h
  refine h.trans ?_
  have hb := nestedPrivatePrograms_birth leaf rounds flat initial old
  exact hb.trans (congrArg (fun u : (parallelPacks fun i => leaf (flat i)).layout.Site => (initial u.1 u.2).birth)
    ((originalNames leaf rounds flat).apply_symm_apply ⟨j,v⟩))

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryNormalizedReturn
section
/-! # The compiled terminal frame on the attained outer successor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Catalog Adaptive PublicCapacity
open Shortening.PublicSegments Shortening.PublicRelative Shortening.PreparedBins
open VPVNP.VerifierNetwork (Frame)
open scoped Classical
attribute [local instance] portFintype

universe u v

section Frame

variable {Move X Y Z : Type} [Fintype Move] [Fintype X] [Fintype Y] [Fintype Z] {q w a b : ℕ} {outer inner : Shape}
    (hlev : a=b) (hshape : outer=inner)
    (f : Frame Y (Z ⊕ RouteRows.Pins Move q (a+1) inner.sites inner.edges w))

/-- Use the attained inner state as the terminal frame's input and return all route columns
at their prescribed outer indices. -/
noncomputable def terminalPost : Frame (X ⊕ Y) (RouteRows.Pins Move q (b+1) outer.sites outer.edges w) :=
  (f.subst (Frame.initial Sum.inr)).select (Sum.inr ∘ returnedPin hlev hshape)

/-- Reindexing the output and retaining the terminal inputs adds no gates. -/
theorem terminalPost_size : (terminalPost (X := X) hlev hshape f).size = f.size := by
  simp [terminalPost]

/-- Every computed outer wire is the corresponding wire of the selected terminal frame. -/
theorem terminalPost_eval (x : X → Bool) (y : Y → Bool) :
    (terminalPost hlev hshape f).eval (Sum.elim x y) = f.eval y ∘ Sum.inr ∘ returnedPin hlev hshape := by
  have stored : (Frame.initial (Sum.inr : Y → X ⊕ Y)).eval (Sum.elim x y) = y := funext fun j => by simp
  funext i
  simp [terminalPost,stored]

end Frame

variable {D m : ℕ} [NeZero D] {K : Type v} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {start T t V E w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape} {budget : ℕ → ℕ}
    (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T)
    {A : ℕ → Type u} {view : S.GeometricView (offset S start t) (Port (fan S) P t) (width bits (fan S) t) A}
    {F : S.EnrichedProgram (offset S start t) view}
    {Data : Type} [Fintype Data]
    (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)
    (flat : Fin (fan S) → A 0) (words : A S.rounds → Terminal.Input Data V E w → Bool)

/-- The calibrated terminal pass, including its one-hot motion output. -/
noncomputable abbrev TerminalCircuit (S : SiteSchedule e) (Data : Type) [Fintype Data] (d V E w : ℕ) :=
  Frame (Terminal.Input Data V E w) (Terminal.Selected D S.motions ↥(allowedMoves (Cube D) S.budget)
    (Fintype.card (Cube D)) (d+2) V E w)

/-- The native execution and the exact assigned successor on each of its actual histories. -/
structure Returned
    (post : Frame ((Fin (fan S) × Pins S start shape w t) ⊕ Terminal.Input Data V E w)
      (Pins S start shape w (t+1)))
    (dir : ∀ a, Directory (view S.rounds a) V E) (hshape : shape (t+1) = ⟨V,E⟩) where
  /-- The enriched execution on the supplied child packs with their routes at the starting inner level. -/
  run : SiteSchedule.EnrichedExecution F (fun i => (c i).val.pack) (routes deep ht c)
  leaves : run.flat = flat
  /-- Site and cable row numbers of the flattened terminal pack for each attained histogram. -/
  rows : ∀ q : F.Hist run.flat, Rows (shape (t+1)) (flattenPack S.rounds (F.terminal run.flat q).pack).layout
  /-- Endpoint used for the dummy loop at each vacant cable row of the returned pack. -/
  dummy : ∀ q : F.Hist run.flat, Fin (shape (t+1)).edges → (flattenPack S.rounds (F.terminal run.flat q).pack).layout.Site
  rows_eq : ∀ q : F.Hist run.flat, rows q = returnedRows hshape
    (Terminal.boundaryRows (dir (run.root q))).flatten
  dummy_eq : ∀ q : F.Hist run.flat, dummy q = returnedDummy
    (p := flattenPack S.rounds (F.terminal run.flat q).pack) hshape (dir (run.root q)).dummy
  closed : ∀ q : F.Hist run.flat, Good budget (t+1) (State.mk
    (flattenPack S.rounds (F.terminal run.flat q).pack)
    (reindexRoutes (levels S deep ht).2.1 (run.output.out q).routes.flatten) (rows q) (dummy q)
    (post.eval (Sum.elim (childWords c) (words (run.root q)))))

private theorem returnedRows_site {D : ℕ} {K : Type*} {P : Type} {bits : P → ℕ} {p : Pack D P bits K}
    {inner outer : Shape} (hshape : outer = inner) (row : Rows inner p.layout) (v : p.layout.Site) :
    ((returnedRows (p := p) hshape row).site v).val = (row.site v).val := by
  subst outer
  rfl

section Attachment

variable {deep ht c flat words} {post} {dir} {hshape}

/-- The returned site number of each flat external port is the terminal state's stored
site number for the corresponding nested port. -/
theorem Returned.rows_attach (R : Returned (F := F) deep ht c flat words post dir hshape)
    (q : F.Hist R.run.flat) (z : Fin (fan S) × Port (fan S) P t) :
    ((R.rows q).site ((flattenPack S.rounds (F.terminal R.run.flat q).pack).layout.attach z)).val =
      ((dir (R.run.root q)).sites ((F.terminal R.run.flat q).pack.layout.attach
        ((portEquiv S.fanIn (Port (fan S) P t) S.rounds).symm z))).val := by
  rw [R.rows_eq q]
  exact returnedRows_site (p := flattenPack S.rounds (F.terminal R.run.flat q).pack) hshape
    (Terminal.boundaryRows (dir (R.run.root q))).flatten _

end Attachment

variable {field : FieldBit (↥(S.source.catalog S.rounds)) (Cube D) (S.level (offset S start t) S.rounds+1) → Data}

set_option maxHeartbeats 1500000 in
/-- Execute the calibrated terminal motion on the stored named words. Both the physical row
certificate and the expanded record budget refer to the output of this very histogram. -/
theorem returned_execution (hshape : shape (t+1) = ⟨V,E⟩)
    (f : TerminalCircuit S Data (offset S start t) V E w)
    (runs : S.RunsEnriched.{u,v} (offset S start t))
    (cert : S.TerminalFrame (factorEnum D) (offset S start t) V E w field f)
    (placed : ∀ a, PlacedAt (S.source.catalog S.rounds) S.radius (view S.rounds a))
    (measure : ∀ i a, Nonempty (Stage.Measurements (F.stage i a) S.positiveFanIn S.saving S.tolerance
      (S.source.pattern i).mean (S.source.pattern i).motion))
    (save : F.SaveNames) (records : ∀ i a, (F.stage i a).RecordFactor e (S.source.pattern i).record)
    (dir : ∀ a, Directory (view S.rounds a) V E)
    (reads : ∀ a, (dir a).Reads (S.source.catalog S.rounds) field (words a))
    (initial : ∀ i, InitialSites (view 0 (flat i)) S.budget S.radius_pos)
    (originalPack : ∀ i, (initial i).pack = (c i).val.pack)
    (originalRoutes : ∀ i, HEq (initial i).routes (routes deep ht c i))
    (originalPotential : ∀ i, (initial i).routes.potential S.weight = (routes deep ht c i).potential S.weight)
    (nextCap : S.recordFactor*(1+budget t) ≤ 1+budget (t+1)) :
    ∃ R : Returned (F := F) deep ht c flat words (terminalPost (levels S deep ht).2.1 hshape f) dir hshape,
      ∀ q τ, f.eval (words (R.run.root q)) (.inl τ) = decide (τ = R.run.selected q) := by
  let root := (flatChoice F.system flat).term
  obtain ⟨motion,out,minimum,returned⟩ := runs.withReturnedRows cert placed measure save flat initial
    (fun q => dir (root q)) (fun q => words (root q)) (fun q => reads (root q))
  let run : SiteSchedule.EnrichedExecution F (fun i => (c i).val.pack) (routes deep ht c) :=
    ⟨flat,initial,originalPack,originalRoutes,originalPotential,motion,minimum,out⟩
  let nativeRows (q : F.Hist flat) := (Terminal.boundaryRows (dir (root q))).flatten
  let nativeDummy (q : F.Hist flat) := (dir (root q)).dummy
  refine ⟨⟨run,rfl,fun q => returnedRows hshape (nativeRows q),
    fun q => returnedDummy (p := flattenPack S.rounds (F.terminal flat q).pack) hshape (nativeDummy q),
    fun _ => rfl,fun _ => rfl,?_⟩,fun q => (returned q).1⟩
  intro q
  refine ⟨?_,?_⟩
  · have ready := returnedReady (factorEnum D) (levels S deep ht).2.1 hshape (returned q).2
    rw [terminalPost_eval]
    exact ready
  · obtain ⟨fields,within⟩ := inputFields deep ht c
    let data := run.recordFields fields save q
    refine ⟨data,?_⟩
    have hcap := run.recordCertificate fields save records true (budget t) within q
    let route := (run.output.out q).routes.flatten
    change ∀ tile, @localRecords D _ (portFintype (k := fan S) (P := P) (b := t+1)) _
      (flattenPack S.rounds (F.terminal run.flat q).pack).layout true data.prior data.payload
      (fun v => reduceMove (depth S start (t+1)) ((reindexRoutes (levels S deep ht).2.1 route).origin v) = tile) ≤ budget (t+1)
    rw [show portFintype (k := fan S) (P := P) (b := t+1) = instFintypeProd (Fin (fan S)) (Port (fan S) P t)
      from Subsingleton.elim _ _]
    apply RecordData.transfer_site_cap (levels S deep ht).2.1.symm rfl
      (reindexRoutes_heq (levels S deep ht).2.1 route) data true (budget (t+1))
    intro tile
    have h := (hcap tile).trans nextCap
    exact Nat.le_of_add_le_add_left h

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedEnrichedHistoryRecords
section
/-! # Records in the selected history of the named processor machine

The metadata of the children follows their actual routed state, allocated
rows and public words. The parent transports it through exactly the chosen
normalized program on that tuple, using one schedule-dependent multiplier.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Adaptive PublicCapacity PhysicalEpochs
open scoped Classical BorderVNP.Epoch.Cube

attribute [local instance] portFintype

universe u

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
variable {start T : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape} {W : ℕ → Type}
variable [∀ t, Fintype (W t)] {deep : S.floor+1+S.drop*T ≤ start}
variable {good : ∀ t, State S start P bits shape W t → Prop}

/-- Metadata returned at each true histogram and its two physical tile cap
estimates. The record factor and the selected geometry refer to the same run. -/
structure ReturnedFields {t : ℕ} (c : Fin (fan S) → Admissible good t)
    (fields : ∀ i, RecordData (c i).val.pack.layout) (Z : ProfileSum (Admissible good (t+1))) where
  /-- Inherited data and newly installed profile records. -/
  field : ∀ j, RecordData (Z.term j).val.pack.layout
  /-- Both record modes use the same field maps on these branches. -/
  bound : ∀ ex B, (∀ i, SiteCap (c i).val.route (fields i) ex B) →
    ∀ j, SiteCap (Z.term j).val.route (field j) ex (S.recordFactor*B)

namespace Epoch

variable {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (c : Fin (fan S) → Admissible good t)

set_option maxHeartbeats 1200000 in
/-- Actual fields of every output of this one named epoch. The source may
distinguish copies with the same unlabelled tensor and different sidecars. -/
noncomputable def returnedFields (fields : ∀ i, RecordData (c i).val.pack.layout) :
    ReturnedFields c fields (E.choice c) := by
  let run := E.run c
  refine ⟨fun q => run.recordFields fields E.saveNames q,?_⟩
  intro ex B hc j
  have hchild (i) := (cap_reindex (c i).val.route (levels S deep ht).2.2.symm (fields i) ex B).mpr (hc i)
  have hfan : 0 < fan S := pow_pos S.positiveFanIn _
  have hpos := hchild ⟨0,hfan⟩ 1
  have hB : 1+(B-1) = B := by omega
  let state := (E.term c j).val
  let tested (f : Fintype (Port (fan S) P (t+1))) := @SiteCap D K _ _ f _ _ _ _
    state.pack state.route (run.recordFields fields E.saveNames j) ex (S.recordFactor*B)
  apply (congrArg tested (Subsingleton.elim (portFintype (P := P) (k := fan S) (b := t+1))
    (instFintypeProd (Fin (fan S)) (Port (fan S) P t)))).mpr
  apply (cap_reindex (run.output.out j).routes.flatten (levels S deep ht).2.1 _ ex _).mpr
  intro tile
  have bound := run.recordCertificate fields E.saveNames E.records ex (B-1) (fun i x => by
    apply Nat.le_sub_of_add_le
    rw [Nat.add_comm]
    exact hchild i x) j tile
  rwa [hB] at bound

end Epoch

namespace Machine

variable {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
variable (M : Machine.{_,u} deep good V w)

/-- Fields and cap for the actual branch index used by the outer profile tree. -/
noncomputable def nodeRecords (t : ℕ) (c : Fin (fan S) → Admissible good t)
    (fields : ∀ i, RecordData (c i).val.pack.layout) :
    ReturnedFields c fields (M.epoch t c) := by
  by_cases ht : t<T
  · rw [show M.epoch t c = (M t ht).choice c from dite_eq_left ht]
    exact (M t ht).returnedFields c fields
  · let empty : ProfileSum (Admissible good (t+1)) := ⟨Empty,inferInstance,Empty.elim⟩
    rw [show M.epoch t c = empty from dite_eq_right ht]
    exact ⟨fun j => Empty.elim j,fun _ _ _ j => Empty.elim j⟩

variable (bottom : Admissible good 0) (base : RecordData bottom.val.pack.layout)

/-- Recover the true accumulated box records from one selected complete
outer history, preserving the geometry and words of each chosen child. -/
noncomputable def historyFields : (t : ℕ) → (j : (packHistory bottom M.epoch t).Index) →
    RecordData ((packHistory bottom M.epoch t).term j).val.pack.layout
  | 0, _ => base
  | t+1, j => (M.nodeRecords t (fun i => (packHistory bottom M.epoch t).term (j.1 i))
      (fun i => historyFields t (j.1 i))).field j.2

/-- Both record modes at all selected terminal sites obey the iterated
factor times the initial tile cap. -/
theorem historyFields_bound (ex : Bool) (B : ℕ) (hbase : SiteCap bottom.val.route base ex B)
    (t : ℕ) (q : (packHistory bottom M.epoch t).Index) :
    SiteCap ((packHistory bottom M.epoch t).term q).val.route (M.historyFields bottom base t q) ex (S.recordFactor^t*B) := by
  induction t with
  | zero =>
    change SiteCap bottom.val.route base ex (S.recordFactor^0*B)
    simpa only [pow_zero,one_mul] using hbase
  | succ t ih =>
    rw [pow_succ',Nat.mul_assoc]
    unfold historyFields
    exact (M.nodeRecords t _ _).bound ex (S.recordFactor^t*B) (fun i => ih (q.1 i)) q.2

end Machine
end PackedHistoryCircuit.Normalized.EnrichedOuter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedEnrichedOriginalPayload
section
/-! # The original box payload at its terminal named site

The actual gate-selected outer history sends each original bundle and tile
to an injectively retained vertex. Its exact metadata survives there. This
connects per-site record caps to the private deliveries for the original
box descriptions, even with adaptive intermediate row directories.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Adaptive PublicCapacity PhysicalEpochs
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u

variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)]
    {w : ℕ → ℕ → ℕ} {good : ∀ t, EnrichedOuter.State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} (M : EnrichedOuter.Machine.{_,u} deep good V w)

omit [∀ t, Fintype (W t)] in
private theorem transportEnriched {t : ℕ} (child : Fin (fan S) → Admissible good t)
    (data : ∀ i, RecordData (child i).val.pack.layout) {Z Y : ProfileSum (Admissible good (t+1))} (eq : Z = Y)
    (step : ReturnedFields child data Y)
    (sites : ∀ j : Y.Index, Retains (parallelPacks fun i => (child i).val.pack).layout (Y.term j).val.pack.layout)
    (h : ∀ j i v, boxFields (step.field j) ((sites j).site ⟨i,v⟩) = boxFields (data i) v) :
    ∀ j : Z.Index, ∀ i v, boxFields (((congrArg (fun z => ReturnedFields child data z) eq).mpr step).field j)
      (((congrArg (fun (z : ProfileSum (Admissible good (t+1))) =>
        ∀ j : z.Index, Retains (parallelPacks fun i => (child i).val.pack).layout (z.term j).val.pack.layout) eq).mpr sites j).site ⟨i,v⟩) =
      boxFields (data i) v := by cases eq; exact h

/-- The enriched machine preserves the fields at each input vertex in the
chosen child tuple, including its actual before/after public row sorts. -/
theorem enrichedStep_fields (t : ℕ) (ht : t<T) (child : Fin (fan S) → Admissible good t)
    (data : ∀ i, RecordData (child i).val.pack.layout) :
    ∀ q : (M.epoch t child).Index, ∀ i v, boxFields ((M.nodeRecords t child data).field q)
      ((enrichedStepHosts M ht child q).site ⟨i,v⟩) = boxFields (data i) v := by
  simp only [EnrichedOuter.Machine.nodeRecords,enrichedStepHosts,EnrichedOuter.Machine.epoch,dite_eq_left ht]
  apply transportEnriched child data (dite_eq_left ht)
  intro q i v
  let E := M t ht
  let run := E.run child
  exact originalFields E.F E.saveNames run.flat run.initialSites run.originalPack data q i v

variable (bottom : Admissible good 0) (base : RecordData bottom.val.pack.layout)

set_option maxHeartbeats 1200000 in
/-- Both inherited record counts at the true terminal image of a nested
bottom vertex. -/
theorem enrichedNested_fields (t : ℕ) (ht : t ≤ T) (q : (packHistory bottom M.epoch t).Index)
    (v : (parallelLeaves (fun _ : Unit => bottom.val.pack) t
      (leavesEquiv (fan S) Unit t fun _ => ())).layout.Site) :
    let z := originalNames (fun _ : Unit => bottom.val.pack) t (fun _ => ()) v
    boxFields (M.historyFields bottom base t q) ((enrichedNestedHosts M bottom t ht q).site v) = boxFields base z.2 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rcases v with ⟨i,v⟩
    let H := packHistory bottom M.epoch t
    let c := fun i : Fin (fan S) => H.term (q.1 i)
    let r := fun i => M.historyFields bottom base t (q.1 i)
    let h := enrichedNestedHosts M bottom t (by omega) (q.1 i)
    exact (enrichedStep_fields M t (by omega) c r q.2 i (h.site v)).trans (ih (by omega) (q.1 i) v)

/-- Each physical description attached to an original bundle/site arrives
at a final site carrying the same private payload and prior descriptor count. -/
theorem enrichedOriginal_fields (q : (packHistory bottom M.epoch T).Index)
    (i : Fin ((fan S)^T)) (v : bottom.val.pack.layout.Site) :
    boxFields (M.historyFields bottom base T q) ((enrichedOuterHosts M bottom q).site ⟨i,v⟩) = boxFields base v := by
  let order := originalNames (fun _ : Unit => bottom.val.pack) T (fun _ : Fin ((fan S)^T) => ())
  let z : (parallelPacks (fun _ : Fin ((fan S)^T) => bottom.val.pack)).layout.Site := ⟨i,v⟩
  have he := enrichedNested_fields M bottom base T le_rfl q (order.symm z)
  change _ = boxFields base (order (order.symm z)).2 at he
  rw [order.apply_symm_apply] at he
  exact he

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedOriginalDescriptionRows
section
/-! # Row-major original description entries and their final physical payload

A private description has one public row for every pair of a bottom bundle
and an original tile. Euclidean quotient and remainder identify that pair.
Its terminal vertex is the actual retained host of the named execution.
Consequently the full padded description length is paid at this very vertex.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Adaptive PublicCapacity PhysicalEpochs
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

/-- The row-major description numbering of the original bundle/site array. -/
def descriptionOrder {D : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} (bottom : Pack D P bits K)
    (bundles sites entries : ℕ) (count : entries = bundles*sites) (order : Fin sites ≃ bottom.layout.Site) :
    Fin entries ≃ (parallelPacks fun _ : Fin bundles => bottom).layout.Site :=
  (finCongr count).trans (finProdFinEquiv.symm.trans
    (((Equiv.refl (Fin bundles)).prodCongr order).trans (Equiv.sigmaEquivProd (Fin bundles) bottom.layout.Site).symm))

/-- Quotient selects the bottom bundle; remainder selects its actual public
site number. -/
theorem descriptionOrder_coordinates {D : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} (bottom : Pack D P bits K)
    {bundles sites entries : ℕ} (count : entries = bundles*sites) (order : Fin sites ≃ bottom.layout.Site)
    (j : Fin entries) :
    let a := descriptionOrder bottom bundles sites entries count order j
    (a.1.val,(order.symm a.2).val) = (j.val/sites,j.val%sites) := by
  let a : Fin bundles × Fin sites := finProdFinEquiv.symm ((finCongr count) j)
  change (a.1.val,(order.symm (order a.2)).val) = _
  rw [order.symm_apply_apply]
  rfl

universe u
variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)]
    {w : ℕ → ℕ → ℕ} {good : ∀ t, EnrichedOuter.State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} (M : EnrichedOuter.Machine.{_,u} deep good V w) (bottom : Admissible good 0)
    (q : (packHistory bottom M.epoch T).Index)

/-- The physical receiving vertex of every real private description in the
native delivery directory. Distinct rows have distinct retained vertices. -/
noncomputable def originalDescriptionRows (dir : Directory.Layout) (count : dir.entries = (fan S)^T*dir.sites)
    (order : Fin dir.sites ≃ bottom.val.pack.layout.Site) :
    Fin dir.entries ↪ (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout.Site :=
  (descriptionOrder bottom.val.pack ((fan S)^T) dir.sites dir.entries count order).toEmbedding.trans
    (enrichedOuterHosts M bottom q).site

/-- The description-size hypothesis needed by the physical incoming-lane
bound, for the real row-major directory on this selected named history. -/
theorem originalDescriptionRows_payload (dir : Directory.Layout) (count : dir.entries = (fan S)^T*dir.sites)
    (order : Fin dir.sites ≃ bottom.val.pack.layout.Site) (base : RecordData bottom.val.pack.layout)
    (startBound : ∀ v, dir.description ≤ base.payload v) (j : Fin dir.entries) :
    dir.description ≤ (M.historyFields bottom base T q).payload
      (originalDescriptionRows M bottom q dir count order j) := by
  let a := descriptionOrder bottom.val.pack ((fan S)^T) dir.sites dir.entries count order j
  have h := congrArg Prod.snd (enrichedOriginal_fields M bottom base q a.1 a.2)
  exact (startBound a.2).trans h.ge

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewEnrichedLayout
section
/-! # Exterior cable layout on the histories returned by the enriched site machine -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Adaptive Packing Packing.DeckGrid
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open PublicCapacity CellEntries TeamContraction ParseBatch
open BorderVNP.Epoch.Round Packing.PhysicalEpochs
open scoped BigOperators Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u

variable {D m start T : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r t pins link inner n copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes gridDepth : ℕ) (order : Fin (GridHosts.tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2)))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {deep : S.floor+1+S.drop*T ≤ start} (count : (fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (GridHosts.tileCount axes gridDepth))
      (fun _ => copies*GridHosts.inputBlockWidth r n axes gridDepth) shape W j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid G axes gridDepth order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth)
      order copies)

/-- The original grid block hosts on the actual routed terminal of this
enriched histogram, before connecting the shared exterior wires. -/
noncomputable def enrichedBlockHosts (q : (packHistory bottom M.epoch T).Index) :=
  let L := (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout
  let retained := (Retains.parallel fun _ : Fin ((fan S)^T) => Retains.ofEq installed.symm).trans
    (enrichedOuterHosts M bottom q)
  GridHosts.blockHosts G axes gridDepth order position ((fan S)^T) copies count L retained

/-- The sewn physical layout with one grouped word per team and initial tile,
and one cable for each paired interval of its original partner fields. -/
noncomputable abbrev enrichedSewnLayout (q : (packHistory bottom M.epoch T).Index) :
    Network D (FreeBlock R (GridHosts.tileCount axes gridDepth)) (fun _ => GridHosts.inputBlockWidth r n axes gridDepth) :=
  let h := enrichedBlockHosts G axes gridDepth order position count M bottom installed q
  h.bundle.freeGroups h.groupOwner

/-- The grouped literal and pin word for a team is delivered to the
final routed tile of the corresponding original grid host. -/
theorem enrichedSewn_freeTile (q : (packHistory bottom M.epoch T).Index)
    (a : FreeBlock R (GridHosts.tileCount axes gridDepth)) :
    let state := ((packHistory bottom M.epoch T).term q).val
    reduceMove (depth S start T) (state.route.origin
      ((enrichedSewnLayout G axes gridDepth order position count M bottom installed q).attach a)) =
      enrichedOriginTile M bottom q (GridHosts.teamBlocks ((fan S)^T) copies count a.1).1
        (bottom.val.pack.layout.attach a.2) := by
  let state := ((packHistory bottom M.epoch T).term q).val
  let retained := (Retains.parallel fun _ : Fin ((fan S)^T) => Retains.ofEq installed.symm).trans
    (enrichedOuterHosts M bottom q)
  let L := (flattenPack T state.pack).layout
  have owner := GridHosts.groupOwner_eq G axes gridDepth order position ((fan S)^T) copies count L retained a
  exact (congrArg (fun v => reduceMove (depth S start T) (state.route.origin v)) owner).trans
    (enrichedOriginTile_attach M bottom q _ a.2).symm

/-- The additional cable width across any terminal cell partition is paid
for by the original exterior incidence budget. -/
theorem enrichedSewn_intercell {Cell : Type*} (q : (packHistory bottom M.epoch T).Index)
    (cell : ((packHistory bottom M.epoch T).term q).val.pack.layout.Site → Cell) (X₀ : ℕ)
    (exterior : r*R*link ≤ X₀) :
    intercellWidth (enrichedSewnLayout G axes gridDepth order position count M bottom installed q) cell ≤
      intercellWidth (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout cell + (R+1)*X₀ := by
  let retained := (Retains.parallel fun _ : Fin ((fan S)^T) => Retains.ofEq installed.symm).trans
    (enrichedOuterHosts M bottom q)
  exact GridHosts.grouped_intercell_increment G axes gridDepth order position ((fan S)^T) copies count _ retained
    cell X₀ exterior

/-- Record counts on the actual final hosts pay for all the new physical
exterior endpoints and grouped free words in either counting mode. -/
theorem enrichedSewn_records (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth)
    (small : GridHosts.inputBlockWidth r n axes gridDepth ≤ link)
    (q : (packHistory bottom M.epoch T).Index) (expanded : Bool)
    (fields : Epoch.Round.RecordData ((packHistory bottom M.epoch T).term q).val.pack.layout)
    (test : ((packHistory bottom M.epoch T).term q).val.pack.layout.Site → Prop) :
    localRecords (enrichedSewnLayout G axes gridDepth order position count M bottom installed q)
      expanded fields.prior fields.payload test ≤
      (if expanded then 7 else 5*copies) *
        localRecords (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout
          expanded fields.prior fields.payload test := by
  let retained := (Retains.parallel fun _ : Fin ((fan S)^T) => Retains.ofEq installed.symm).trans
    (enrichedOuterHosts M bottom q)
  exact GridHosts.grouped_records G axes gridDepth order position ((fan S)^T) copies count _ retained
    hg small expanded fields.prior fields.payload test

/-- Every final routed tile pays for its actual post-sew records from the
initial cap, with the measured schedule factor at each complete epoch. -/
theorem enrichedSewn_historyRecords (base : RecordData bottom.val.pack.layout) (expanded : Bool) (B : ℕ)
    (hbase : SiteCap bottom.val.route base expanded B) (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth)
    (small : GridHosts.inputBlockWidth r n axes gridDepth ≤ link) (q : (packHistory bottom M.epoch T).Index)
    (tile : Epoch.Cube D → Deck (depth S start T+1)) :
    let state := ((packHistory bottom M.epoch T).term q).val
    let fields := M.historyFields bottom base T q
    localRecords (enrichedSewnLayout G axes gridDepth order position count M bottom installed q)
      expanded fields.prior fields.payload (fun v => reduceMove (depth S start T) (state.route.origin v) = tile) ≤
        (if expanded then 7 else 5*copies)*(S.recordFactor^T*B) := by
  let state := ((packHistory bottom M.epoch T).term q).val
  let fields := M.historyFields bottom base T q
  let test (v : state.pack.layout.Site) := reduceMove (depth S start T) (state.route.origin v) = tile
  have sew := enrichedSewn_records G axes gridDepth order position count M bottom installed hg small q expanded fields test
  have flat := SiteRoutes.flatten_records state.pack expanded fields.prior fields.payload test
  have cap := M.historyFields_bound bottom base expanded B hbase T q tile
  change 1+localRecords state.pack.layout expanded fields.prior fields.payload test ≤ S.recordFactor^T*B at cap
  exact sew.trans (Nat.mul_le_mul_left _ (flat.le.trans ((Nat.le_add_left _ 1).trans cap)))

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalSignedHosts
section
/-! # Signed exterior block hosts on the actual native history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Adaptive Packing Packing.DeckGrid
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open PublicCapacity CellEntries TeamContraction ParseBatch
open scoped Classical BorderVNP.Epoch.Cube
universe u

variable {D m start T : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r t pins link inner n copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes gridDepth : ℕ) (order : Fin (GridHosts.tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2)))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {deep : S.floor+1+S.drop*T ≤ start} (count : (fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (GridHosts.tileCount axes gridDepth))
      (fun _ => copies*GridHosts.inputBlockWidth r n axes gridDepth) shape W j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid G axes gridDepth order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth) order copies)

/-- The block endpoints in the wire export are exactly the retained original
grid hosts used by the signed terminal contraction. -/
theorem enrichedBlockHosts_attached (q : (packHistory bottom M.epoch T).Index) :
    let L := (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout
    GridHosts.attachedHosts G Fintype.card_pos count L = enrichedBlockHosts G axes gridDepth order position count M bottom installed q := by
  intro L
  let retained := (Retains.parallel fun _ : Fin ((fan S)^T) => Retains.ofEq installed.symm).trans (enrichedOuterHosts M bottom q)
  have hosts := fun z : Fin (R+1) × ℕ => GridHosts.attached_eq_retained G count order position L retained z.1 z.2
  change ∀ z, (GridHosts.attachedHosts G Fintype.card_pos count L).host z =
    (enrichedBlockHosts G axes gridDepth order position count M bottom installed q).host z at hosts
  cases h₁ : GridHosts.attachedHosts G Fintype.card_pos count L with
  | mk first ok =>
    cases h₂ : enrichedBlockHosts G axes gridDepth order position count M bottom installed q with
    | mk second ok₂ =>
      rw [h₁,h₂] at hosts
      cases funext hosts
      rfl

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteCandidateSewHosts
section
/-! # Retained exterior-interval hosts for an arbitrary finite-field candidate

The channel padding of the bottom grid uses the volume of the proposed
trivalent network, including its actual prewiring overhead. Its public
input rows and attachment to the retained grid tiles agree with the shared
processor-slot layout independently of that channel capacity.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Adaptive Packing Packing.DeckGrid
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open PublicCapacity CellEntries TeamContraction ParseBatch FiniteDiagonal
open scoped BigOperators Classical BorderVNP.Epoch.Cube

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000
universe u

variable {D m start T : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r t pins link inner n copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes gridDepth : ℕ) (order : Fin (GridHosts.tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2)))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {deep : S.floor+1+S.drop*T ≤ start} (count : (fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (GridHosts.tileCount axes gridDepth))
      (fun _ => copies*GridHosts.inputBlockWidth r n axes gridDepth) shape W j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : Admissible good 0)
    (volume : ℕ)
    (installed : bottom.val.pack.layout = (FinitePrewire.fieldGrid G axes gridDepth order position volume).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth)
      order copies)


/-- The stored cable endpoints on a genuine selected terminal with the
finite candidate's own original channel capacity. -/
noncomputable def fieldBlockHosts (q : (packHistory bottom M.epoch T).Index) :
    let terminal := (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout
    let lane := GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth) Fintype.card_pos
      ((fan S)^T) copies count
    BlockHosts (R := R) (r := r) (w := G.program.length+t) (link := link)
      (FineView.layout terminal lane) (Equiv.refl (PublicPort R r (G.program.length+t) link))
      (GridHosts.inputBlockWidth r n axes gridDepth) := by
  intro terminal lane
  let groups := (fan S)^T
  let g := GridHosts.inputBlockWidth r n axes gridDepth
  let ret := (Retains.parallel fun _ : Fin groups => Retains.ofEq installed.symm).trans
    (enrichedOuterHosts M bottom q)
  refine ⟨fun z => ret.site ⟨(GridHosts.teamBlocks groups copies count z.1).1,
    GridHosts.baseHost (S := Fin axes → Deck (gridDepth+2)) order z.2⟩,?_⟩
  intro p
  change terminal.attach (lane p).1 = _
  rw [ret.attach]
  have hp : rawBlock (w := G.program.length+t) (link := link) g p =
      (p.1,(teamOrdinal p).val / g) := by
    rw [teamOrdinal_val]
    rfl
  rw [hp]
  exact congrArg ret.site (GridHosts.grouped_attach G axes gridDepth order position groups copies count p)

/-- The true sewn finite candidate terminal, using its own physical interval hosts. -/
noncomputable abbrev fieldSewnLayout (q : (packHistory bottom M.epoch T).Index) :
    Network D (FreeBlock R (GridHosts.tileCount axes gridDepth)) (fun _ => GridHosts.inputBlockWidth r n axes gridDepth) :=
  let h := fieldBlockHosts G axes gridDepth order position count M bottom volume installed q
  h.bundle.freeGroups h.groupOwner

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalSewnGrid
section
/-! # The scalar contraction on the actually sewn enriched terminal history

The stored partner-field intervals are real cables of each terminal.
The only supplied lanes of the final tensor are the literal and pin fields.
This sums the original exterior variables exactly once and then opens all
ordinary cube packet and private work indices on that sewn network.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Adaptive Packing Packing.DeckGrid
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open PublicCapacity CellEntries TeamContraction ParseBatch FiniteDiagonal
open scoped BigOperators Classical BorderVNP.Epoch.Cube

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

universe u

variable {D m start T : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r t pins link inner n copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes gridDepth : ℕ) (order : Fin (GridHosts.tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2)))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {deep : S.floor+1+S.drop*T ≤ start} (count : (fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (GridHosts.tileCount axes gridDepth))
      (fun _ => copies*GridHosts.inputBlockWidth r n axes gridDepth) shape W j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : Admissible good 0)
    (volume : ℕ)
    (installed : bottom.val.pack.layout = (FinitePrewire.fieldGrid G axes gridDepth order position volume).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth)
      order copies)

/-- Literal, pin, and shared exterior bits supplied to every bottom-grid
lane of the flattened pack, before connecting the original exterior intervals. -/
noncomputable def fieldGridInputs (pin : Fin pins → Bool) (ext : Exterior R r link → Bool) :=
  FineView.extend (GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth) Fintype.card_pos
    ((fan S)^T) copies count) (fun p _ => Prewire.publicBits G p.1 pin ext p.2)

/-- The scalar table at an actual terminal with all original exterior
intervals made into internal cables and the free leaves grouped at their
retained physical grid hosts. -/
noncomputable def sewnFieldTable (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth)
    (q : (packHistory bottom M.epoch T).Index) :
    (fieldSewnLayout G axes gridDepth order position count M bottom volume installed q).Tables K :=
  let H := packHistory bottom M.epoch T
  let N := flattenPack T (H.term q).val.pack
  let lane := GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth) Fintype.card_pos
    ((fan S)^T) copies count
  let hosts := fieldBlockHosts G axes gridDepth order position count M bottom volume installed q
  let room := GridHosts.gridRoom G (show 0 < GridHosts.tileCount axes gridDepth from Fintype.card_pos)
  hosts.bundle.layout.externalTables (fun _ : FreeBlock R (GridHosts.tileCount axes gridDepth) =>
    GridHosts.inputBlockWidth r n axes gridDepth) (freeLane hg room) hosts.groupOwner
    (hosts.groupAligned hg room) (hosts.bundle.tables (FineView.tables N.layout lane N.table))

/-- One true sewn terminal accounts for all original physical exterior wires
on its actual flattened pack, on the delivered original literal fields. -/
theorem sewnField_value (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth)
    (q : (packHistory bottom M.epoch T).Index) (pin : Fin pins → Bool)
    (bank : Ports (fun _ : FreeBlock R (GridHosts.tileCount axes gridDepth) =>
      GridHosts.inputBlockWidth r n axes gridDepth))
    (delivered : ∀ p, let a := freeLane hg (GridHosts.gridRoom G Fintype.card_pos) p
      bank a.1 a.2 = freeBits G pin p) :
    (fieldSewnLayout G axes gridDepth order position count M bottom volume installed q).value
        (sewnFieldTable G axes gridDepth order position count M bottom volume installed hg q) bank =
      ∑ ext : Exterior R r link → Bool,
        (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).tensor
          (fieldGridInputs G axes gridDepth count pin ext) := by
  let hosts := fieldBlockHosts G axes gridDepth order position count M bottom volume installed q
  let room := GridHosts.gridRoom G (show 0 < GridHosts.tileCount axes gridDepth from Fintype.card_pos)
  let N := flattenPack T ((packHistory bottom M.epoch T).term q).val.pack
  let lane := GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth) Fintype.card_pos
    ((fan S)^T) copies count
  let t₁ := FineView.tables N.layout lane N.table
  have read : Network.readExternal _ (freeLane hg room) bank = fun p _ => freeBits G pin p :=
    funext fun p => funext fun _ => delivered p
  have group := hosts.bundle.layout.value_packExternal (fun _ : FreeBlock R (GridHosts.tileCount axes gridDepth) =>
    GridHosts.inputBlockWidth r n axes gridDepth) (freeLane hg room) hosts.groupOwner
    (hosts.groupAligned hg room) (hosts.bundle.tables t₁) bank
  rw [read] at group
  refine (group.trans (physical_value G hosts t₁ pin)).trans ?_
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro ext _
  exact FineView.value N.layout lane N.table _

/-- The actual adaptive machine's selected scalar tensors after exterior sewing
sum to the proposed prewired batch on every exterior assignment. -/
theorem sum_field_sewn (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth) (pin : Fin pins → Bool)
    (bank : Ports (fun _ : FreeBlock R (GridHosts.tileCount axes gridDepth) =>
      GridHosts.inputBlockWidth r n axes gridDepth))
    (delivered : ∀ p, let a := freeLane hg (GridHosts.gridRoom G Fintype.card_pos) p
      bank a.1 a.2 = freeBits G pin p) :
    (∑ ext : Exterior R r link → Bool,
      (parallelPacks (fun _ : Fin ((fan S)^T) => bottom.val.pack)).tensor
        (fieldGridInputs G axes gridDepth count pin ext)) =
    ∑ q : (packHistory bottom M.epoch T).Index,
      (fieldSewnLayout G axes gridDepth order position count M bottom volume installed q).value
        (sewnFieldTable G axes gridDepth order position count M bottom volume installed hg q) bank := by
  simp_rw [sewnField_value G axes gridDepth order position count M bottom volume installed hg _ pin bank delivered]
  rw [Finset.sum_comm]
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro ext _
  exact M.repeated_tensor bottom T le_rfl (fieldGridInputs G axes gridDepth count pin ext)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewSeedBounds
section
/-!
# Exterior sewing with the true verifier birth metadata

The complete enriched history carries the initialized public or expanded
fields of the wired witness. Its physical exterior records are charged at
their actual final grid tiles.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Adaptive Packing Packing.DeckGrid
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open PublicCapacity CellEntries TeamContraction ParseBatch
open BorderVNP.Epoch.Round Packing.PhysicalEpochs
open scoped BigOperators Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u

variable {D m start T : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r t pins link inner n copies : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring R r t pins link inner n Edge)
    (axes gridDepth : ℕ) (order : Fin (GridHosts.tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2)))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {deep : S.floor+1+S.drop*T ≤ start} (count : (fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (GridHosts.tileCount axes gridDepth))
      (fun _ => copies*GridHosts.inputBlockWidth r n axes gridDepth) shape W j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid G axes gridDepth order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth)
      order copies)


variable {grammarStates : ℕ} {parseRoot : Fin n} {parseState : Fin grammarStates}
    (witness : WiredWitness G parseRoot D axes gridDepth order parseState)
    (code : VPVNP.GrammarLabel (Fin n × Bool) (Fin grammarStates) n ↪ ℕ)
    {ns ne np qe qa : ℕ} (siteID : (witness.routedFine position).Site ↪ Fin ns)
    (edgeID : (witness.routedFine position).Edge ↪ Fin ne)
    (portID : (Fin r × Fin (Prewire.publicWidth G)) ↪ Fin np)
    (channelID : ((Fin axes → Deck (gridDepth+2)) × Direction axes) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount axes gridDepth) ↪ Fin qa)
    (dB : ℕ)
    (coord : (Fin axes → Deck (gridDepth+2)) ≃ (Epoch.Cube D → Deck (depth S start 0+1)))
    (origins : ∀ v, reduceMove (depth S start 0) (bottom.val.route.origin v) =
      coord (cast (congrArg Network.Site installed) v))

local notation "seedData" => witness.installedSeedFields position code siteID edgeID portID channelID groupID copies dB installed
local notation "degree₀" => Fintype.card (Direction axes)
local notation "expanded₀" => baseMass degree₀ (seedBoxCapacity n r axes gridDepth degree₀)
  (seedChannelWidth n r axes gridDepth) copies dB

include origins in
set_option maxHeartbeats 1600000 in
/-- Exact bounds for every reachable enriched output histogram after adding
all physical exterior wires. Both modes track fields of the same real
birth boxes and of the same chosen sequence of shortening terms. -/
theorem enrichedSewn_seedBounds (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth)
    (small : GridHosts.inputBlockWidth r n axes gridDepth ≤ link) (i : (packHistory bottom M.epoch T).Index)
    (tile : Epoch.Cube D → Deck (depth S start T+1)) :
    let state := ((packHistory bottom M.epoch T).term i).val
    let records := fun ex => M.historyFields bottom (seedData ex) T i
    let load :=  fun ex => localRecords (enrichedSewnLayout G axes gridDepth order position count M bottom installed i)
      ex (records ex).prior (records ex).payload (fun v => reduceMove (depth S start T) (state.route.origin v) = tile)
    load false ≤ 5*copies*(S.recordFactor^T*seedPublicBase degree₀) ∧
      load true ≤ 7*(S.recordFactor^T*expanded₀) := by
  intro state records cost
  obtain ⟨hpub,hex⟩ := witness.installedSeed_cap position code siteID edgeID portID channelID groupID copies dB
    installed bottom.val.route coord origins
  let original := Fin (GridHosts.tileCount axes gridDepth)
  let localCap (ex : Bool) (B : ℕ) (f : Fintype original) :=
    @SiteCap D K original (Epoch.Cube D) f _ _ _ _ bottom.val.pack bottom.val.route (seedData ex) ex B
  have transfer (ex : Bool) (B : ℕ) (h : localCap ex B (Fin.fintype _)) :
      localCap ex B (portFintype (P := original) (k := fan S) (b := 0)) :=
    (congrArg (localCap ex B) (Subsingleton.elim _ _)).mpr h
  exact ⟨enrichedSewn_historyRecords G axes gridDepth order position count M bottom installed (seedData false) false
    (seedPublicBase degree₀) (transfer _ _ hpub) hg small i tile,
    enrichedSewn_historyRecords G axes gridDepth order position count M bottom installed (seedData true) true
      expanded₀ (transfer _ _ hex) hg small i tile⟩

include origins in
/-- The integral per-cell thresholds of Proposition 7.2 on this very same
sewn pack. The two numerical premises are supplied simultaneously by
`DeckGrid.eventually_seed_actual_caps` at the schedule's selected depth. -/
theorem enrichedSewn_seedThresholds (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth)
    (small : GridHosts.inputBlockWidth r n axes gridDepth ≤ link)
    (sparse : 5*copies*(S.recordFactor^T*seedPublicBase degree₀) ≤ TeamScales.width n (1/100))
    (expanded : 7*(S.recordFactor^T*expanded₀) ≤ TeamScales.width n (1/5))
    (i : (packHistory bottom M.epoch T).Index) (tile : Epoch.Cube D → Deck (depth S start T+1)) :
    let state := ((packHistory bottom M.epoch T).term i).val
    let records := fun ex => M.historyFields bottom (seedData ex) T i
    let load :=  fun ex => localRecords (enrichedSewnLayout G axes gridDepth order position count M bottom installed i)
      ex (records ex).prior (records ex).payload (fun v => reduceMove (depth S start T) (state.route.origin v) = tile)
    load false ≤ TeamScales.width n (1/100) ∧ load true ≤ TeamScales.width n (1/5) := by
  intro state records cost
  obtain ⟨hp,hm⟩ := enrichedSewn_seedBounds G axes gridDepth order position count M bottom installed witness
    code siteID edgeID portID channelID groupID dB coord origins hg small i tile
  exact ⟨hp.trans sparse,hm.trans expanded⟩

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalHistoryRows
section
/-! # The route directory of the actual accepted outer history

The transcript checked by the public geometry circuit fixes the stored
terminal state. Its flattened network, sparse row embeddings and reduced
site origins are therefore read at those very wires.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicCapacity Shortening.PreparedBins
open BorderVNP.Epoch BorderVNP.Epoch.Round Packing VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {P : Type} [Fintype P] {bits : P → ℕ} {start T w : ℕ} {shape : ℕ → Shape} {budget : ℕ → ℕ}
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {iw : ℕ → ℕ → ℕ}
    {deep : S.floor+1+S.drop*T ≤ start}

local notation "Bgood" => Boundary.Good (S:=S) (start:=start) (shape:=shape) (w:=w) (bits:=bits) budget
local notation "G" => Guess S start iw
variable (M : Machine deep (Boundary.Good (S:=S) (start:=start) (shape:=shape) (w:=w) (bits:=bits) budget) V iw) (leaf : Admissible (Boundary.Good (S:=S) (start:=start) (shape:=shape) (w:=w) (bits:=bits) budget) 0)
    {σ : Type} [Fintype σ] (bottom : Frame σ (Boundary.Pins S start shape w 0))
    (x : σ → Bool) (base : bottom.eval x = leaf.val.words)
local notation "leaves" => repeatLeaf (fan S) leaf T
local notation "tree" => repeatLeaf (fan S) bottom T

include base in
/-- The exact output and guard of the outer compiled circuit at an arbitrary
assigned profile. Its finite index is the true native dependent history. -/
theorem checked_words (g : Slot (fan S) G T → Bool) :
    (flag M.steps T le_rfl tree x g = true ↔ ∃ q, g = encode M.codec T le_rfl leaves q) ∧
    ∀ q, g = encode M.codec T le_rfl leaves q →
      output M.steps T le_rfl tree x g = (state (S:=M.system) T le_rfl leaves q).val.words := by
  have rep (n : ℕ) : LeafState (represents (good := Bgood)) x n (repeatLeaf (fan S) leaf n)
      (repeatLeaf (fan S) bottom n) := by
    induction n with
    | zero => exact base
    | succ n ih => exact fun _ => ih
  exact semantics M.codec (represents (good := Bgood)) M.steps M.correct T le_rfl leaves tree x (rep T) g

include base in
/-- Reading the flattened physical directory at the geometry-circuit output
for this native histogram, including true zero-width edges and empty rows. -/
theorem checked_routes (q : (M.system.histories T le_rfl leaves).Index) (g : Slot (fan S) G T → Bool)
    (selected : g = encode M.codec T le_rfl leaves q) :
    let s := (state (S:=M.system) T le_rfl leaves q).val
    flag M.steps T le_rfl tree x g = true ∧
      RouteRows.Ready (factorEnum D) (flattenPack T s.pack) s.route.flatten s.rows.flatten s.dummy
        (output M.steps T le_rfl tree x g) := by
  intro s
  have check := checked_words M leaf bottom x base g
  refine ⟨check.1.mpr ⟨q,selected⟩,?_⟩
  rw [check.2 q selected]
  exact (state (S:=M.system) T le_rfl leaves q).property.ready.flatten

end PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedTerminalHistoryFields
section


/-! # Routing fields on the selected public profile of the enriched machine

The terminal geometry pass reads the verified history once. It appends the
finite cell-catalog lookup and the auxiliary-size pass on the same saved
word vector. Stable grouped exterior pointers are fixed by the original
bottom rows' rectangular offsets.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicCapacity Shortening.PreparedBins
open BorderVNP.Epoch BorderVNP.Epoch.Round Packing VPVNP.VerifierNetwork TerminalCells Packing.Inherited.WorkWords
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {tiles pw start T w C b : ℕ} {shape : ℕ → Shape} {budget : ℕ → ℕ}
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {iw : ℕ → ℕ → ℕ}
    {deep : S.floor+1+S.drop*T ≤ start}

local notation "Bgood" => Boundary.Good (S:=S) (start:=start) (shape:=shape) (w:=w) (bits:=fun _ : Fin tiles => pw) budget
local notation "G" => Guess S start iw
local notation "W" => Boundary.Pins S start shape w T
variable (M : Machine deep (Boundary.Good (S:=S) (start:=start) (shape:=shape) (w:=w) (bits:=fun _ : Fin tiles => pw) budget) V iw) (leaf : Admissible (Boundary.Good (S:=S) (start:=start) (shape:=shape) (w:=w) (bits:=fun _ : Fin tiles => pw) budget) 0)
    {σ : Type} [Fintype σ] (bottom : Frame σ (Boundary.Pins S start shape w 0))
    (x : σ → Bool) (base : bottom.eval x = leaf.val.words)
local notation "leaves" => repeatLeaf (fan S) leaf T
local notation "tree" => repeatLeaf (fan S) bottom T
variable {τ : Type} [Fintype τ]
local notation "Γ" => τ ⊕ Boundary.Pins S start shape w T
local notation "routePins" => Frame.initial (Sum.inr : W → Γ)

include base in
/-- At every native accepted profile, this single fixed frame emits the true
pre-sewing physical fields on the history's own terminal layout. The two
side inputs describe the retained original names and the exact cumulative
staging widths in that same stored history. -/
theorem checked_fields (number : (Cube D → Deck (depth S start T+1)) ≃ Fin C)
    (vf : (shape T).sites ≤ 2^w) (cf : C ≤ 2^b) (width : pw < 2^w)
    (offset : Fin ((fan S)^T) → ℕ) (raw : τ → Bool) (aux : Frame Γ (Fin (shape T).sites × Fin w))
    (q : (M.system.histories T le_rfl leaves).Index) (g : Slot (fan S) G T → Bool)
    (selected : g = encode M.codec T le_rfl leaves q) :
    let s := (state (S:=M.system) T le_rfl leaves q).val
    let N := flattenPack T s.pack
    let y := Sum.elim raw (output M.steps T le_rfl tree x g)
    let F := TerminalCells.fields (Move:=allowedMoves (Cube D) S.budget) (q:=Fintype.card (Cube D))
      (d:=depth S start T) (E:=(shape T).edges) vf cf (groupRow (tiles:=tiles) offset) (fun _ => pw)
    let f := boundFrame (factorEnum D) number cf routePins aux
    (∀ z : Fin ((fan S)^T) × Fin tiles, offset z.1+z.2.val = (s.rows.site (N.layout.attach z)).val) →
    ∀ size : N.layout.Site → ℕ, Covers s.rows.site size aux y →
      flag M.steps T le_rfl tree x g = true ∧
      Packing.CellAddressPhysical.Represents N.layout (fun v => number (reduceMove (depth S start T) (s.route.origin v)))
        size s.rows.site s.rows.edge finProdFinEquiv.toEmbedding F (f.eval y) := by
  intro s N y F f host size covered
  have h := checked_routes M leaf bottom x base q g selected
  have eq : (routePins).eval y = output M.steps T le_rfl tree x g := by funext i; simp [y]
  refine ⟨h.1,route_represents (factorEnum D) number N s.route.flatten s.rows.flatten s.dummy
    finProdFinEquiv.toEmbedding vf cf (groupRow offset) (fun _ => pw)
    (fun z => (groupRow_pair offset z).trans (host z)) (fun _ => rfl) (fun _ => width) ?_
    routePins aux y (eq.symm ▸ h.2) size covered.live covered.hole⟩
  exact fun i hi => (hi ⟨finProdFinEquiv.symm i,finProdFinEquiv.apply_symm_apply i⟩).elim

end PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedTerminalSewnHistory
section


/-! # Sewn geometry arrays on the native accepted histogram

The row-major count broadcast, the current routed network and the native
array outputs all refer to one history. The edge rows include the stable
four-slot exterior intervals as well as the old compressed cables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicCapacity Shortening.PreparedBins
open BorderVNP.Epoch BorderVNP.Epoch.Round Packing TerminalCells Inherited.WorkWords
open VPVNP VPVNP.BurstRAM VPVNP.VerifierNetwork RoutingISA GeometryFrameEncoding DiagonalResidueRAM
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {tiles pw start T w C b : ℕ} {shape : ℕ → Shape} {budget : ℕ → ℕ}
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {iw : ℕ → ℕ → ℕ}
    {deep : S.floor+1+S.drop*T ≤ start}
variable (M : Machine deep (Boundary.Good (S:=S) (start:=start) (shape:=shape) (w:=w)
    (bits:=fun _ : Fin tiles => pw) budget) V iw)
    (leaf : Admissible (Boundary.Good (S:=S) (start:=start) (shape:=shape) (w:=w)
      (bits:=fun _ : Fin tiles => pw) budget) 0)
    {X : Type} [Fintype X] (bottom : VerifierNetwork.Frame X (Boundary.Pins S start shape w 0))
    (x : X → Bool) (base : bottom.eval x = leaf.val.words)
    {active reserve J o native : ℕ}
local notation "guessType" => Slot (fan S) (Guess S start iw) T
local notation "tree" => repeatLeaf (fan S) bottom T
local notation "leaves" => repeatLeaf (fan S) leaf T
local notation "Γ" => (X ⊕ Fin reserve) ⊕ Boundary.Pins S start shape w T
local notation "Z" => TerminalCells.Wires (allowedMoves (Cube D) S.budget) (Fintype.card (Cube D))
    (depth S start T) (Shape.sites (shape T)) (Shape.edges (shape T)) w b

include base in
/-- Exact correspondence of the mathematical sewn network with the physical
cable, delivery placement and cell-offset words at the end of the signed
processor's geometry phase. Its raw profile is the one read from the
reserved broadcast, including the canonical tail checked by the interpreter. -/
theorem checked_sewn_image (number : (Cube D → Deck (depth S start T+1)) ≃ Fin C)
    (vf : (shape T).sites ≤ 2^w) (cf : C ≤ 2^b) (width : pw < 2^w) (hb : b ≤ w) (hw : w ≤ native)
    (ord : guessType ≃ Fin active) (fit : active ≤ reserve) (word : Fin reserve → Bool)
    (offs : Fin ((fan S)^T) → ℕ) (aux : VerifierNetwork.Frame Γ (Fin (shape T).sites × Fin w))
    (q : (M.system.histories T le_rfl leaves).Index)
    (selected : readProfile ord fit word = encode M.codec T le_rfl leaves q)
    (p : Params) (hp : p.Valid) (gWidth : p.g < 2^w)
    {P : Type} (lane : P ↪ Σ _ : Fin ((fan S)^T) × Fin tiles, Fin pw)
    {phys : PublicPort p.R p.processors p.literal p.link ≃ P}
    (name : ℕ → ℕ → ℕ) (original : Fin J → Fin (shape T).sites)
    (rest : VerifierNetwork.Frame (Z ⊕ Bool) (Outputs o w))
    {pub : Arg → Word native} {mac : TeamOpcode.Macros native 8} {bank after : Bank native} {mem result : Memory native}
    {fresh dest clock : ℕ} {es : List (TeamRAM.Event native)} :
    let s := (state (S:=M.system) T le_rfl leaves q).val
    let N := (flattenPack T s.pack).layout
    let raw := Sum.elim x word
    let g := readProfile ord fit word
    let y := Sum.elim raw (output M.steps T le_rfl tree x g)
    let F := TerminalCells.fields (Move:=allowedMoves (Cube D) S.budget) (q:=Fintype.card (Cube D))
      (d:=depth S start T) (E:=(shape T).edges) vf cf (groupRow (tiles:=tiles) offs) (fun _ => pw)
    let source := boundFrame (factorEnum D) number cf (VerifierNetwork.Frame.initial Sum.inr) aux
    let B := FieldExport.fields F p name
    let newSource := withSewnFields source
    let emit := terminalEmitter B hb original id rest newSource
    let hist := compile M.steps T le_rfl tree
    (∀ z : Fin ((fan S)^T) × Fin tiles, offs z.1+z.2.val = (s.rows.site (N.attach z)).val) →
    ∀ (size : N.Site → ℕ), Covers s.rows.site size aux y →
    ∀ h : BlockHosts (FineView.layout N lane) phys p.g,
    (∀ (u : Fin (p.R+1)) i, i < p.sites → name u.val i = (F.sites (s.rows.site (h.host (u,i)))).val) →
    GeometryReturn pub mac bank mem fresh dest clock (emittedWords hist ord fit emit x word) es after result →
      Packing.CellAddressPhysical.Represents (finalLayout p h)
        (fun v => number (reduceMove (depth S start T) (s.route.origin v))) size
        s.rows.site (mergedEdges p hp s.rows.edge) finProdFinEquiv.toEmbedding B (newSource.eval y) ∧
      RoutingISA.Runs pub mac GeometryAdvice.reconstruct bank mem es after result ∧ traceCost es ≤ clock ∧
      RoutingOutputs.Image B original id (newSource.eval y) dest (readings result) ∧
      (∀ i : Fin o, result (dest+((shape T).edges+p.slots)*3+
        RoutingOutputs.count ((shape T).edges+p.slots) C J ((p.R+1)*p.sites)+i.val) =
        DiagonalResidueRAM.word native (ParseBatchSort.value fun j => rest.eval (newSource.eval y) (.inl (i,j)))) ∧
      ∀ a < fresh, result a = mem a := by
  intro s N raw g y F source B newSource emit hist originalNames size covered hosts hostNames run
  have checked := checked_fields M leaf bottom x base number vf cf width offs raw aux q g selected originalNames size covered
  have sewn := frame_represents p hp N lane hosts _ size s.rows.site s.rows.edge finProdFinEquiv.toEmbedding
    F source y checked.2 name hostNames gWidth
  exact ⟨sewn,GeometryReturn.routing_image hist ord fit B hb hw original id rest newSource x word run⟩

end PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

end BorderVNP
end Computability
end OAI
end
end
