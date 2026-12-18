module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Grouped.G008
public import OAI.Compact.P015
public import OAI.Compact.P025
public import OAI.Compact.P031
public import OAI.Fused.B0021
public import OAI.Grouped.G002
public import OAI.Grouped.G004
public import OAI.Grouped.G009

@[expose] public section

-- CLEAN MODULE OAI.Compact.P040
section


-- ORIGINAL MODULE OAI.Fused.B0244
section


-- SOURCE OAI.Computability.BorderVNP.ShortenProfileCatalog
section
/-!
# Catalogs for the output of an arbitrary actual combining step

Every histogram uses the same bank sites and terminal positions. A moved old
site and an inserted site therefore have relative types in a finite catalog
chosen before the input fan-in or profile multiplicities. The old site case
covers every retained local box, including ends of uncharged cables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Catalog

open Crossing Epoch Cover Cover.Frame Hecke Set CombiningStep
open scoped BigOperators Classical

variable {I : Type*} [Fintype I] {D m : ℕ} {K : Type*} [Field K]

/-- Sites of the common one-copy banks and control spokes, before any histogram is selected. -/
abbrev BankSite (e : PaidIdentity K D m) :=
  Unit ⊕ (Fin D × Bool) ⊕ Σ a, (e.net a).Site

/-- The histogram-independent position of a bank or terminal site. -/
noncomputable def bankPosition (e : PaidIdentity K D m) :
    BankSite e → EuclideanSpace ℝ (Fin D)
  | .inl _ => 0
  | .inr (.inl u) => antipodalPosition u
  | .inr (.inr ⟨a,v⟩) => (e.net a).position v

/-- Every physical profile site occupies its fixed bank position for every count tuple. -/
theorem profile_position (e : PaidIdentity K D m) (j : ℕ) (hist : Fin e.count → ℕ)
    (v : (e.profile j hist).Site) :
    (e.profile j hist).position v = bankPosition e (show BankSite e from v) := by
  change BankSite e at v
  rcases v with _ | _ | ⟨_,_⟩ <;> rfl

/-- A round's finite choices, prepared from the previous catalog. Chart
representatives use lifted base-tile coordinates; their tile address is separate. -/
structure Pattern (I : Type*) [Fintype I] (D : ℕ) where
  /-- Number of whole-pack motions in the finite frame list. -/
  moves : ℕ
  /-- Common congruence depth needed to clear all motion denominators. -/
  depth : ℕ
  /-- Permutation of surface factors for each motion. -/
  perm : Fin moves → Equiv.Perm I
  /-- Frame motion on each factor. -/
  matrix : Fin moves → I → SL
  /-- Each motion uses this fixed low residue window. -/
  clears : ∀ n i, Clears (matrix n i) depth
  /-- Number of relative bin representatives. -/
  bins : ℕ
  /-- Placement of the canonical crossing at a relative representative. -/
  chart : Fin bins → SeedChart I D

/-- Relative sites in every moved copy, obtained from the finite low frame tables. -/
noncomputable def Pattern.movedSites (p : Pattern I D) (S : Finset (HyperbolicHost I)) :
    Finset (HyperbolicHost I) :=
  let h := finite_moved_points p.perm p.matrix p.clears S.finite_toSet
  h.choose_spec.1.toFinset

/-- The low-window table covers every retained site after every possible deck translation. -/
theorem Pattern.mem_movedSites (p : Pattern I D) (S : Finset (HyperbolicHost I))
    (n : Fin p.moves) (x : HyperbolicHost I) (hx : normalize x ∈ S) (deck : I → gamma 1) :
    normalize (translatePoint deck (motion (p.perm n) (p.matrix n) x)) ∈ p.movedSites S := by
  let h := finite_moved_points p.perm p.matrix p.clears S.finite_toSet
  exact h.choose_spec.1.mem_toFinset.mpr (h.choose_spec.2 n x hx deck)

/-- Relative positions of all retained and inserted sites after one step.
Its parameters contain neither fan-in nor histogram counts. -/
noncomputable def Pattern.nextSites (p : Pattern I D) (e : PaidIdentity K D m) (S : Finset (HyperbolicHost I)) :
    Finset (HyperbolicHost I) :=
  p.movedSites S ∪ Finset.univ.image (fun t : Fin p.bins × BankSite e =>
    normalize ((p.chart t.1).atSite (bankPosition e t.2)))

/-- Prepare all successive relative site catalogs before selecting the fan-in.
The next motion and chart list can be chosen from the current catalog. -/
noncomputable def siteCatalogs (e : PaidIdentity K D m) (initial : Finset (HyperbolicHost I))
    (round : ℕ → Finset (HyperbolicHost I) → Pattern I D) : ℕ → Finset (HyperbolicHost I)
  | 0 => initial
  | n+1 =>
    let s := siteCatalogs e initial round n
    (round n s).nextSites e s

variable {P : Type*} {bits : P → ℕ} {A : Type} [Fintype A] [NeZero D]
variable (e : PaidIdentity K D m) (p : Pack D P bits K) (bin : p.layout.Edge → Option A)
variable (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool) (d : ℕ)

/-- The catalog applies to the concrete post-step quotient sites. Retained
old records are moved in their own copy; every joint histogram bank is
installed at the canonical representative of its seed's relative bin. -/
theorem actual_sites (pat : Pattern I D) (initial : Finset (HyperbolicHost I))
    (g : Placement (m := m) p bin perm I (SurfaceHost I (d+1)))
    (q : Counts e p bin perm)
    (copyMotion : p.layout.Site → Fin pat.moves) (oldLift : p.layout.Site → HyperbolicHost I)
    (oldDeck : p.layout.Site → I → gamma 1) (ho : ∀ v, normalize (oldLift v) ∈ initial)
    (hm : ∀ v, g.old v = productProjection (d+1) (translatePoint (oldDeck v)
      (motion (pat.perm (copyMotion v)) (pat.matrix (copyMotion v)) (oldLift v))))
    (code : A → Fin pat.bins) (chartEq : ∀ a, g.chart a = pat.chart (code a))
    (deck : A → I → gamma 1)
    (hp : ∀ a z, g.project a z = productProjection (d+1) (translatePoint (deck a) z)) :
    ∀ v : (physical p bin perm e positive q).Site,
      relative d (g.postSites p bin perm e positive q v) ∈ pat.nextSites e initial := by
  rintro (v | ⟨a,v⟩)
  · change relative d (g.old v) ∈ _
    erw [hm v,relative_projection]
    exact Finset.mem_union_left _ (pat.mem_movedSites initial _ _ (ho v) _)
  · change relative d (g.project a ((g.chart a).atSite
      ((e.profile (SeedIntervals.blocks p.layout bin perm m a) (q a).val).position v))) ∈ _
    erw [hp,relative_projection,normalize_translate,chartEq,profile_position e _ _ v]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(code a,(v : BankSite e)),Finset.mem_univ _,rfl⟩)

/-- The next segment catalog follows from the finite site list using bounded
relative carries. It represents actual distances even for winding quotient
graphs, by choosing one jointly lifted endpoint pair per charged edge. -/
theorem actual_segments (pat : Pattern I D) (initial : Finset (HyperbolicHost I)) (L : ℝ) :
    ∃ V : Set (SegmentType I), V.Finite ∧ ∀ {P : Type*} {bits : P → ℕ} {A : Type} [Fintype A]
      (p : Pack D P bits K) (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
      (positive : p.layout.Edge → Bool) (d : ℕ)
      (g : Placement (m := m) p bin perm I (SurfaceHost I (d+1))) (q : Counts e p bin perm),
      (∀ v, relative d (g.postSites p bin perm e positive q v) ∈ pat.nextSites e initial) →
      ∀ c : (physical p bin perm e positive q).Edge,
      let N := physical p bin perm e positive q
      let z := g.postSites p bin perm e positive q
      z (N.src c) ≠ z (N.dst c) → dist (z (N.src c)) (z (N.dst c)) ≤ L →
        ∃ s ∈ V, Realizes (z (N.src c)) (z (N.dst c)) s.ends := by
  obtain ⟨V,hV,h⟩ := finite_segments (pat.nextSites e initial).finite_toSet L
  refine ⟨V,hV,?_⟩
  intro P bits A _ p bin perm positive d g q hs c N z hne hlen
  exact h d _ _ (hs (N.src c)) (hs (N.dst c)) hne hlen

end Shortening.Catalog

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenCatalogBounds
section
/-!
# Uniform charged-wire types in the next round

Finite chart templates bound every inserted interior wire. A hook uses its
own old endpoint lift, so its length is bounded by the bin tolerance plus a
template distance. Retained charged wires keep their old length bound.
Consequently the finite catalog of relative segments contains every positive
charged output and has a positive minimum length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Epoch Cover Catalog Set
open scoped Classical

namespace AddressPartition

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits} {A : Type} [Fintype A]
variable {Q : Type*} [PseudoMetricSpace Q]

/-- Every charged wire in the sewn pack is a retained wire, a named hook,
or one of the profile's internal cables. Bounds on these three classes suffice. -/
theorem edge_bound (t : AddressPartition N A)
    (G : ∀ a, Network D (N.CutPorts (t.part a)) (N.cutWidths (t.part a)))
    (old : N.Site → Q) (sites : ∀ a, (G a).Site → Q) (charged : N.Edge → Bool) {L : ℝ}
    (hret : ∀ c, charged c = true → dist (old (N.src c)) (old (N.dst c)) ≤ L)
    (hhook : ∀ a k, dist (oldEndpoint N (t.part a) old k) (sites a ((G a).attach k)) ≤ L)
    (hint : ∀ a c, dist (sites a ((G a).src c)) (sites a ((G a).dst c)) ≤ L) :
    let out := (N.cut t.selected).sew (t.parallel G)
    let z : out.Site → Q := Sum.elim old (t.parallelSites G sites)
    ∀ c : out.Edge, profileCharges N t.selected (t.parallel G) charged c = true →
      dist (z (out.src c)) (z (out.dst c)) ≤ L := by
  intro out z c hc
  rcases c with k | c | ⟨a,c⟩
  · obtain ⟨⟨a,u⟩,rfl⟩ := t.portIndex.surjective k
    change dist (oldEndpoint N t.selected old (t.includePort a u))
      (t.parallelSites G sites ((t.parallel G).attach (t.includePort a u))) ≤ L
    rw [t.attach_include]
    cases u with
    | inl e => exact hhook a (.inl e)
    | inr e => exact hhook a (.inr e)
  · exact hret c.val hc
  · exact hint a c

end AddressPartition

namespace Catalog

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {I : Type*} [Fintype I]

/-- The finite catalog's radii are the actual half-lengths of its wires. -/
theorem SegmentType.distance_ends (v : SegmentType I) : dist v.ends.1 v.ends.2 = 2*v.radius := by
  unfold SegmentType.ends
  rw [(shiftTo_isometry v.center).dist_eq, dist_productLine, v.unit, mul_one]
  rw [show -v.radius-v.radius = -(2*v.radius) by ring,abs_neg,abs_of_nonneg (by linarith [v.positive])]

/-- A finite positive segment catalog gives a positive minimum for the next
step's bins, including the case in which there are no charged segments. -/
theorem minimum_length {V : Set (SegmentType I)} (hv : V.Finite) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ d (x y : SurfaceHost I (d+1)) v, v ∈ V → Realizes x y v.ends → μ ≤ dist x y := by
  let s := insert (1 : ℝ) (hv.toFinset.image fun v => 2*v.radius)
  have hn : s.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  refine ⟨s.min' hn,?_,?_⟩
  · have h := Finset.min'_mem s hn
    rcases Finset.mem_insert.mp h with h | h
    · rw [h]; norm_num
    · obtain ⟨v,_,h⟩ := Finset.mem_image.mp h
      rw [← h]; linarith only [v.positive]
  · intro d x y v h hxy
    obtain ⟨_,_,_,hd⟩ := hxy
    rw [← hd,v.distance_ends]
    exact Finset.min'_le _ _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (hv.mem_toFinset.mpr h)))

/-- Actual output widths do not affect the uniform geometric length bound.
Old endpoints may live in any quotient admitting the indicated local lifts. -/
theorem uniform_wire_length (e : PaidIdentity K D m) (pat : Pattern I D) (L δ : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ {Q : Type*} [PseudoMetricSpace Q] {P : Type*} {bits : P → ℕ}
      {A : Type} [Fintype A] (p : Pack D P bits K) (bin : p.layout.Edge → Option A)
      (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
      (g : CombiningStep.Placement (m := m) p bin perm I Q) (q : CombiningStep.Counts e p bin perm)
      (code : A → Fin pat.bins), (∀ a, g.chart a = pat.chart (code a)) →
      (∀ c, (bin c).isSome = true → dist (g.old (p.layout.src c)) (g.old (p.layout.dst c)) ≤ L) →
      (∀ a u, dist (g.lift a u) ((g.chart a).atTerminal ((SeedIntervals.bundle p.layout bin perm m positive a).terminal u)) ≤ δ) →
      ∀ c, CombiningStep.postMask p bin perm e positive q c = true →
        let N := CombiningStep.physical p bin perm e positive q
        let z := g.postSites p bin perm e positive q
        dist (z (N.src c)) (z (N.dst c)) ≤ R := by
  let inner := fun u : Fin pat.bins × BankSite e => (pat.chart u.1).atSite (bankPosition e u.2)
  let term := fun u : Fin pat.bins × (Fin D × Bool) => (pat.chart u.1).atTerminal u.2
  let window := (range inner) ∪ (range term)
  have hw : window.Finite := (finite_range inner).union (finite_range term)
  obtain ⟨C,hC⟩ := ((hw.prod hw).image (fun z => dist z.1 z.2)).bddAbove
  have bound {x y} (hx : x ∈ window) (hy : y ∈ window) : dist x y ≤ C := hC ⟨(x,y),⟨hx,hy⟩,rfl⟩
  let R := max (max 0 L) (max C (δ+C))
  have hR : 0 ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨R,hR,?_⟩
  intro Q _ P bits A _ p bin perm positive g q code hcharts hret hnear
  let t := SeedIntervals.partition p.layout bin perm m
  let b := SeedIntervals.bundle p.layout bin perm m positive
  let j := SeedIntervals.blocks p.layout bin perm m
  let G := seedNetwork e j (p := CombiningStep.pieces (m := m) p bin perm) t b q
  let up := fun a v => (g.chart a).atSite ((G a).position v)
  let down := fun a v => g.project a (up a v)
  have hin (a : A) (v : (G a).Site) : up a v ∈ window := by
    left
    exact ⟨(code a,(v : BankSite e)),congrArg₂ SeedChart.atSite (hcharts a).symm
      (profile_position e (j a) (q a).val v).symm⟩
  apply t.edge_bound G g.old down (fun c => (bin c.1).isSome)
  · intro c hc
    exact (hret _ hc).trans ((le_max_right _ _).trans (le_max_left _ _))
  · intro a k
    rw [← g.projects a k]
    refine (g.nonexpanding a _ _).trans ?_
    let mid := (g.chart a).atTerminal ((b a).terminal k)
    have hmid : mid ∈ window := Or.inr ⟨(code a,(b a).terminal k),
      congrArg (fun c : SeedChart I D => c.atTerminal ((b a).terminal k)) (hcharts a).symm⟩
    have hdist := dist_triangle (g.lift a k) mid (up a ((G a).attach k))
    exact (hdist.trans (add_le_add (hnear _ _) (bound hmid (hin _ _)))).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  · intro a c
    exact (g.nonexpanding a _ _).trans ((bound (hin a ((G a).src c)) (hin a ((G a).dst c))).trans
      ((le_max_left _ _).trans (le_max_right _ _)))

end Catalog
end Shortening

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenCatalogStep
section
/-!
# Preparing the next shortening round

The site's finite-type data, segment lengths, frames, and minimum positive
length are chosen from the previous catalog and its finite motions and
canonical crossings. They work for every pack size, every deep quotient,
and every histogram, including paths on which earlier selectors are cut.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Catalog

open Crossing Cover Epoch CombiningStep Set
open scoped Classical

variable {I : Type*} [Fintype I] {D m : ℕ} [NeZero D] {K : Type*} [Field K]
variable {P : Type*} {bits : P → ℕ} {A : Type} [Fintype A]

/-- Realization of the public finite motion and relative-bin table in a physical
combining step. Each old record and each new seed has its own tile address. -/
structure PublicPlacement (pat : Pattern I D) (initial : Finset (HyperbolicHost I))
    (p : Pack D P bits K) (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (d : ℕ) (g : Placement (m := m) p bin perm I (SurfaceHost I (d+1))) where
  /-- Index of the chosen motion of the copy containing the site. -/
  copyMotion : p.layout.Site → Fin pat.moves
  /-- A lift of the old site in its own copy's tile. -/
  oldLift : p.layout.Site → HyperbolicHost I
  /-- Extra post-motion deck translation of that copy. -/
  oldDeck : p.layout.Site → I → gamma 1
  /-- Every old site's relative position is already catalogued. -/
  oldType : ∀ v, normalize (oldLift v) ∈ initial
  /-- The public motion takes the old lifted site to the displayed quotient position. -/
  moved : ∀ v, g.old v = productProjection (d+1) (translatePoint (oldDeck v)
    (motion (pat.perm (copyMotion v)) (pat.matrix (copyMotion v)) (oldLift v)))
  /-- Relative seed address, after stripping the absolute tile index. -/
  code : A → Fin pat.bins
  /-- The lifted chart is the chart of the prepared relative seed address. -/
  chartEq : ∀ a, g.chart a = pat.chart (code a)
  /-- Absolute tile containing the seed representative. -/
  deck : A → I → gamma 1
  /-- Inserting sites uses exactly the specified deck shift and quotient projection. -/
  projects : ∀ a z, g.project a z = productProjection (d+1) (translatePoint (deck a) z)

/-- The successor catalog and its positive lower length cutoff hold uniformly
through every actual histogram branch. All data in the conclusion are chosen
before the quotient level, fan-in, site records and histogram counts. -/
theorem prepared_step (pat : Pattern I D) (initial : Finset (HyperbolicHost I)) (e : PaidIdentity K D m)
    (L h ν : ℝ) (hν : 0 ≤ ν) :
    ∃ R : ℝ, 0 ≤ R ∧ ∃ V : Set (SegmentType I), V.Finite ∧ ∃ μ : ℝ, 0 < μ ∧
      ∀ {P : Type*} {bits : P → ℕ} {A : Type} [Fintype A]
        (p : Pack D P bits K) (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
        (positive : p.layout.Edge → Bool) (d : ℕ)
        (g : Placement (m := m) p bin perm I (SurfaceHost I (d+1))),
        PublicPlacement pat initial p bin perm d g →
        (∀ c, (bin c).isSome = true → dist (g.old (p.layout.src c)) (g.old (p.layout.dst c)) ≤ L) →
        g.fits p bin perm positive h ν → ∀ q : Counts e p bin perm,
        let out := physical p bin perm e positive q
        let z := g.postSites p bin perm e positive q
        (∀ v : out.Site, relative d (z v) ∈ pat.nextSites e initial) ∧
        ∀ c : out.Edge, postMask p bin perm e positive q c = true →
          dist (z (out.src c)) (z (out.dst c)) ≤ R ∧
          (z (out.src c) ≠ z (out.dst c) → μ ≤ dist (z (out.src c)) (z (out.dst c)) ∧
            ∃ v ∈ V, Realizes (z (out.src c)) (z (out.dst c)) v.ends) := by
  obtain ⟨R,hR,wire⟩ := uniform_wire_length e pat L (ν/4*h)
  obtain ⟨V,hV,seg⟩ := finite_segments (pat.nextSites e initial).finite_toSet R
  obtain ⟨μ,hμ,hmin⟩ := minimum_length hV
  refine ⟨R,hR,V,hV,μ,hμ,?_⟩
  intro P bits A _ p bin perm positive d g data oldLen fits q out z
  have sites := actual_sites e p bin perm positive d pat initial g q data.copyMotion data.oldLift
    data.oldDeck data.oldType data.moved data.code data.chartEq data.deck data.projects
  have lengths := wire p bin perm positive g q data.code data.chartEq oldLen (fun a u =>
    (fits.2 a u).trans (mul_le_mul_of_nonneg_left (fits.1 a).2 (by positivity)))
  refine ⟨sites,?_⟩
  intro c hc
  have hlen := lengths c hc
  refine ⟨hlen,?_⟩
  intro hne
  obtain ⟨v,hv,hxy⟩ := seg d _ _ (sites (out.src c)) (sites (out.dst c)) hne hlen
  exact ⟨hmin d _ _ v hv hxy,v,hv,hxy⟩

end Shortening.Catalog

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenFramedPlacement
section
/-!
# A common pack motion acts on actual framed segment endpoints

A catalogued oriented cable has one midpoint frame in each factor, chosen
from its tangent direction, and one lift of its tile name. A pack sample
permutes the factors, applies the sampled Hecke words and then translates
by the sampled deck name. The geometry uses the same quotient frames and
relative chart as the bin probabilities.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Framed

open Cover BorderVNP.Cover.Frame Epoch Hecke Set UpperHalfPlane
open scoped Classical Matrix

variable {I : Type*} [Fintype I] {n d : ℕ}

/-- The component speeds of an oriented segment type. -/
noncomputable def speed (s : Catalog.SegmentType I) (i : I) : ℝ := ‖s.direction i‖

/-- The actual pre-motion frame for the endpoint chart, including its input tile lift. -/
noncomputable def sourceFrame (s : Catalog.SegmentType I) (b : I → gamma 1) (p : Equiv.Perm I) (i : I) : SL :=
  gammaSL 1 (b (p i)) * frameOfTangent (s.center (p i)) (s.direction (p i))

/-- The componentwise group elements of a single sampled Hecke word tuple. -/
noncomputable def wordMatrix (w : ProductSample (lattice 1) elliptic I n) (i : I) : SL :=
  Hecke.motion (step (lattice 1) elliptic) (w i).1.val (w i).2

omit [Fintype I] in
/-- All component words are cleared at the same depth, including the shorter words. -/
theorem wordMatrix_clears (w : ProductSample (lattice 1) elliptic I n) (i : I) :
    Clears (wordMatrix w i) n := (clears_motion _ _).mono (Nat.le_of_lt_succ (w i).1.isLt)

/-- Center tile before post-translation, using exactly the carry of the moved frame. -/
noncomputable def movedCarry (s : Catalog.SegmentType I) (b : I → gamma 1) (p : Equiv.Perm I)
    (w : ProductSample (lattice 1) elliptic I n) (i : I) : Deck d :=
  (frameCarry (wordMatrix w i * sourceFrame s b p i) : Deck d)

/-- The charted midpoint and direction used by the actual pack-sample bin test. -/
noncomputable def configuration (s : Catalog.SegmentType I) (b : I → gamma 1)
    (p : Equiv.Perm I) (w : ProductSample (lattice 1) elliptic I n) :
    HyperbolicHost I × PiLp 2 (fun _ : I => ℂ) :=
  segmentChart (speed s) p (productPoint (lattice 1) elliptic n (sourceFrame s b p) w)

/-- All represented centers lie in the product of the closed base Dirichlet tiles. -/
def window (I : Type*) : Set (HyperbolicHost I) := {x | ∀ i, x i ∈ dirichlet 1}

/-- The tie-resolved position window for relative frames, with boundary representatives
assigned before classifying cables by tile. -/
def relativeWindow (I : Type*) : Set (HyperbolicHost I) := {x | ∀ i, x i ∈ planeTile 0}

omit [Fintype I] in
/-- The Borel relative window lies in the common compact Dirichlet window. -/
theorem relativeWindow_subset : relativeWindow I ⊆ window I := fun _ hx i => (hx i).1

omit [Fintype I] in
/-- The common center window is compact. -/
theorem window_compact : IsCompact (window I) := by
  have hc := isCompact_univ_pi (fun _ : I => dirichlet_compact 1)
  convert hc.image (PiLp.continuous_toLp 2 (fun _ : I => ℍ)) using 1
  ext x
  constructor
  · intro hx
    exact ⟨WithLp.ofLp x,fun i _ => hx i,rfl⟩
  · rintro ⟨v,hv,rfl⟩ i
    exact hv i (mem_univ i)

/-- The actual center lies in the exact position tile in every factor. -/
theorem configuration_center (s : Catalog.SegmentType I) (b : I → gamma 1)
    (p : Equiv.Perm I) (w : ProductSample (lattice 1) elliptic I n) (i : I) :
    (configuration s b p w).1 i ∈ planeTile 0 :=
  relativeFrame_mem (wordMatrix w i * sourceFrame s b p i)

/-- The relative direction tested by the bins has exactly unit product norm. -/
theorem configuration_unit (s : Catalog.SegmentType I) (b : I → gamma 1)
    (p : Equiv.Perm I) (w : ProductSample (lattice 1) elliptic I n) :
    ‖(configuration s b p w).2‖ = 1 := by
  have he (i : I) : ‖(configuration s b p w).2 i‖ = ‖s.direction (p i)‖ := by
    change ‖‖s.direction (p i)‖ • ((positionAngle _).2 : ℂ)‖ = _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),Circle.norm_coe,mul_one]
  have eq : ‖(configuration s b p w).2‖^2 = ‖s.direction‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp_rw [he]
    exact Equiv.sum_comp p (fun j => ‖s.direction j‖^2)
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp eq).trans s.unit

omit [Fintype I] in
/-- The product of a deck post-translation and a sampled word is a valid surface motion. -/
theorem sample_clears (s : PackSample (lattice 1) elliptic I d n) (i : I) :
    Clears (gammaSL 1 (s.2.2 i).out * wordMatrix s.2.1 i) n := by
  simpa using (clears_lattice 1 (g := gammaSL 1 (s.2.2 i).out) ⟨_,rfl⟩).mul (wordMatrix_clears s.2.1 i)

/-- Apply the full sample, including its factor permutation and left post-translation,
to one point. The same function acts on every site of a pack. -/
noncomputable def sampleMove (s : PackSample (lattice 1) elliptic I d n) :
    SurfaceHost I (d+2*n) → SurfaceHost I d := productMotion d s.1 (sample_clears s)

omit [Fintype I] in
/-- Direct image on lifts before relative normalization, for use on retained sites. -/
theorem sampleMove_projection (s : PackSample (lattice 1) elliptic I d n) (x : HyperbolicHost I) :
    sampleMove s (productProjection _ x) =
      productProjection d (translatePoint (fun i => (s.2.2 i).out) (Catalog.motion s.1 (wordMatrix s.2.1) x)) := by
  ext1 i
  change projectPoint d ((gammaSL 1 (s.2.2 i).out * wordMatrix s.2.1 i) • x (s.1 i)) = _
  rw [mul_smul]; rfl

private theorem project_equal_reps (a b : gamma 1) (e : (a : Deck d) = b) (x : ℍ) :
    projectPoint d (gammaSL 1 a • x) = projectPoint d (gammaSL 1 b • x) := by
  have h := QuotientGroup.eq.mp e
  have h' : b.val * a.val⁻¹ ∈ gamma d := (gammaNormal d).mem_comm h
  apply Quotient.sound
  refine ⟨⟨b.val*a.val⁻¹,h'⟩,?_⟩
  change gammaSL 1 (b*a⁻¹) • (gammaSL 1 a • x) = _
  rw [map_mul,map_inv,mul_smul,inv_smul_smul]

/-- The integral representative used for installing a canonical site at a sampled
absolute tile. -/
noncomputable def deckRep (t : I → Deck d) (i : I) : gamma 1 := (t i).out

/-- Both signs of the whole moved geodesic are reconstructed by the actual relative
chart and a *single* absolute tile shift. This equality also holds at intermediate times. -/
theorem projects_line (s : Catalog.SegmentType I) (b : I → gamma 1)
    (sample : PackSample (lattice 1) elliptic I d n) (t : ℝ) :
    let conf := configuration s b sample.1 sample.2.1
    let tile := shiftedAddress sample.2.2 (movedCarry s b sample.1 sample.2.1)
    sampleMove sample (productProjection (d+2*n) (translatePoint b (shiftTo s.center (productLine s.direction t)))) =
      productProjection d (translatePoint (deckRep tile) (shiftTo conf.1 (productLine conf.2 t))) := by
  intro conf tile
  let p := sample.1
  let w := sample.2.1
  let f (i : I) := wordMatrix w i * sourceFrame s b p i
  let rel (i : I) := relativeFrame (f i)
  have hsrc := framePoint_ofTangent s.center s.direction t
  have hchart : framePoint (speed s ∘ p) rel t = shiftTo conf.1 (productLine conf.2 t) :=
    framePoint_chart _ (fun i => norm_nonneg _) rel t
  rw [← hsrc,← hchart]
  ext1 i
  let z := tangentLine 1 (t * speed s (p i))
  change projectPoint d ((gammaSL 1 (sample.2.2 i).out * wordMatrix w i) •
    (gammaSL 1 (b (p i)) • (frameOfTangent (s.center (p i)) (s.direction (p i)) • z))) =
    projectPoint d (gammaSL 1 (deckRep tile i) • (rel i • z))
  have eq : gammaSL 1 (frameCarry (f i)) * rel i = f i := carry_mul_relative _
  have he : (((sample.2.2 i).out * frameCarry (f i) : gamma 1) : Deck d) = deckRep tile i := by
    rw [QuotientGroup.mk_mul,QuotientGroup.out_eq']
    exact (QuotientGroup.out_eq' (tile i)).symm
  have rep := project_equal_reps _ _ he (rel i • z)
  calc
    _ = projectPoint d (gammaSL 1 (sample.2.2 i).out • (f i • z)) := by simp [f,sourceFrame,mul_smul]
    _ = projectPoint d (gammaSL 1 ((sample.2.2 i).out * frameCarry (f i)) • (rel i • z)) := by
      rw [map_mul,mul_smul (gammaSL 1 (sample.2.2 i).out) (gammaSL 1 (frameCarry (f i))) (rel i • z), ← mul_smul (gammaSL 1 (frameCarry (f i))) (rel i) z,eq]
    _ = _ := rep

end Shortening.Framed

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenFramedEndpoints
section
/-!
# Signed slots and true quotient lengths for sampled packs

The measured direction bin uses `true` for the negative end of the geodesic.
After decoding its tile shift and relative direction, both resulting points
are exactly the old slots moved by the whole-pack sample. On sufficiently
deep surfaces the common short length is preserved exactly.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Framed

open Cover BorderVNP.Cover.Frame Epoch Crossing Hecke Set
open scoped Classical

variable {D d n : ℕ} {I : Type*} [Fintype I]

omit [Fintype I] in
private theorem productLine_neg (v : PiLp 2 (fun _ : I => ℂ)) (t : ℝ) :
    productLine (-v) t = productLine v (-t) := by
  ext1 i
  change tangentLine (unitDirection (-(v i))) (t * ‖-(v i)‖) =
    tangentLine (unitDirection (v i)) ((-t)*‖v i‖)
  by_cases h : v i = 0
  · simp [h,tangentLine]
  · simp [tangentLine,unitDirection,h,neg_mul,smul_neg,neg_smul]

/-- Projection at the specified absolute output tile. -/
noncomputable def tileProject (t : I → Deck d) (x : HyperbolicHost I) : SurfaceHost I d :=
  productProjection d (translatePoint (deckRep t) x)

/-- Installing a lifted pattern cannot increase distances in the quotient. -/
theorem tileProject_nonexpanding (t : I → Deck d) (x y : HyperbolicHost I) :
    dist (tileProject t x) (tileProject t y) ≤ dist x y :=
  (productProjection_dist_le _ _ _).trans_eq ((translatePoint_isometry _).dist_eq _ _)

/-- The data supplied to the canonical placement construction for a moved cable. -/
noncomputable def record {S : Type} (s : Catalog.SegmentType (Cube D)) (kind : S)
    (b : Cube D → gamma 1) (sample : PackSample (lattice 1) elliptic (Cube D) d n) :
    CanonicalPlacement.Segment (Cube D → Deck d) S (relativeWindow (Cube D)) where
  tile := shiftedAddress sample.2.2 (movedCarry s b sample.1 sample.2.1)
  kind := kind
  center := (configuration s b sample.1 sample.2.1).1
  direction := (configuration s b sample.1 sample.2.1).2
  mem := configuration_center s b sample.1 sample.2.1
  norm := configuration_unit s b sample.1 sample.2.1

/-- The point read from either signed slot of the sampled segment is exactly
the point obtained by moving its corresponding input endpoint. -/
theorem projects {S : Type} (s : Catalog.SegmentType (Cube D)) (kind : S)
    (b : Cube D → gamma 1) (sample : PackSample (lattice 1) elliptic (Cube D) d n) (neg : Bool) :
    let y := record s kind b sample
    tileProject y.tile (endpoint y.center y.direction s.radius neg) =
      sampleMove sample (productProjection _ (translatePoint b (if neg then s.ends.1 else s.ends.2))) := by
  intro y
  cases neg with
  | false => exact (projects_line s b sample s.radius).symm
  | true =>
    change tileProject y.tile (shiftTo y.center (productLine (-y.direction) s.radius)) = _
    rw [productLine_neg]
    exact (projects_line s b sample (-s.radius)).symm

/-- On deep levels the actual distance between the moved quotient endpoints equals
the length measured in the lifted segment catalog, uniformly in every listed motion. -/
theorem eventually_length (R : ℝ) (hR : 0 ≤ R) :
    ∃ l, ∀ d ≥ l, ∀ n (s : Catalog.SegmentType I) (b : I → gamma 1)
      (sample : PackSample (lattice 1) elliptic I d n), 2*s.radius ≤ R →
      dist (sampleMove sample (productProjection _ (translatePoint b s.ends.1)))
        (sampleMove sample (productProjection _ (translatePoint b s.ends.2))) = 2*s.radius := by
  obtain ⟨l,hl⟩ := eventually_productProjection_isometry (I := I) R
  refine ⟨l,?_⟩
  intro d hd n s b sample hr
  let c := configuration s b sample.1 sample.2.1
  let a := deckRep (shiftedAddress sample.2.2 (movedCarry s b sample.1 sample.2.1))
  let pos (t : ℝ) := translatePoint a (shiftTo c.1 (productLine c.2 t))
  have hdist : dist (pos (-s.radius)) (pos s.radius) = 2*s.radius := by
    rw [show dist (pos (-s.radius)) (pos s.radius) =
      dist (productLine c.2 (-s.radius)) (productLine c.2 s.radius) by
        unfold pos; rw [(translatePoint_isometry a).dist_eq,(shiftTo_isometry c.1).dist_eq]]
    rw [dist_productLine,configuration_unit,mul_one,show -s.radius-s.radius = -(2*s.radius) by ring,
      abs_neg,abs_of_nonneg (by linarith [s.positive])]
  have hnear : pos s.radius ∈ Metric.closedBall (pos (-s.radius)) R := by
    change dist (pos s.radius) (pos (-s.radius)) ≤ R
    rw [dist_comm,hdist]; exact hr
  have hs := (hl d hd (pos (-s.radius))).dist_eq
    ⟨pos (-s.radius),Metric.mem_closedBall_self hR⟩ ⟨pos s.radius,hnear⟩
  change dist (productProjection d (pos (-s.radius))) (productProjection d (pos s.radius)) =
    dist (pos (-s.radius)) (pos s.radius) at hs
  change dist (sampleMove sample (productProjection _ (translatePoint b (shiftTo s.center (productLine s.direction (-s.radius))))))
    (sampleMove sample (productProjection _ (translatePoint b (shiftTo s.center (productLine s.direction s.radius))))) = _
  rw [projects_line,projects_line]
  exact hs.trans hdist

/-- Public numbering of the finite Hecke candidate list, prepared independently of the seed charts. -/
noncomputable def sampleNames (I : Type*) [Fintype I] (n : ℕ) :
    (Equiv.Perm I × ProductSample (lattice 1) elliptic I n) ≃
      Fin (Fintype.card (Equiv.Perm I × ProductSample (lattice 1) elliptic I n)) :=
  Fintype.equivFin _

/-- A finite catalog of moves used by the iteration depends only on the word cutoff
and the seed table, independently of the level at which the moves are applied. -/
noncomputable def samplePattern (I : Type*) [Fintype I] (D n bins : ℕ) (chart : Fin bins → SeedChart I D) :
    Catalog.Pattern I D := by
  classical
  let M := Equiv.Perm I × ProductSample (lattice 1) elliptic I n
  let e := sampleNames I n
  exact
    { moves := Fintype.card M
      depth := n
      perm := fun m => (e.symm m).1
      matrix := fun m => wordMatrix (e.symm m).2
      clears := fun m => wordMatrix_clears (e.symm m).2
      bins := bins
      chart := chart }

/-- Identify the catalog entry for the chosen permutation and words, leaving the
variable final deck translation outside the finite pattern. -/
theorem samplePattern_move (D bins : ℕ) (chart : Fin bins → SeedChart I D)
    (s : PackSample (lattice 1) elliptic I d n) :
    ∃ j : Fin (samplePattern I D n bins chart).moves, ∀ x : HyperbolicHost I,
      sampleMove s (productProjection _ x) = productProjection d
        (translatePoint (deckRep s.2.2) (Catalog.motion ((samplePattern I D n bins chart).perm j)
          ((samplePattern I D n bins chart).matrix j) x)) := by
  let e := sampleNames I n
  refine ⟨e (s.1,s.2.1),?_⟩
  intro x
  simp only [samplePattern,e,Equiv.symm_apply_apply]
  exact sampleMove_projection s x

end Shortening.Framed

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPreparedBins
section
/-!
# Preparing the short segment types and their canonical charts

For a fixed upper bound on all wire lengths, the relative sites determine a
finite list of types valid at every congruence level. We discard types longer
than the common upper bound before choosing a chart. This gives the same
positive scale throughout all the rounds of an epoch, including when the set
of relative sites changes after every profile replacement.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Epoch Cover Cover.Frame Hecke Set MeasureTheory Filter Packing
open scoped Topology Classical

variable {D : ℕ}

/-- The catalog radius measures exactly half of the distance between its two lifted endpoints. -/
theorem Catalog.SegmentType.dist_ends {I : Type*} [Fintype I] (s : Catalog.SegmentType I) :
    dist s.ends.1 s.ends.2 = 2*s.radius := by
  change dist (shiftTo s.center _) (shiftTo s.center _) = _
  rw [(shiftTo_isometry s.center).dist_eq,dist_productLine,s.unit,mul_one,
    show -s.radius-s.radius = -(2*s.radius) by ring,abs_neg,abs_of_nonneg (by linarith [s.positive])]

/-- Finite public geometric data chosen for one combining round. No field
coefficients, packet width, fan-in, cover level or profile histogram enter this list. -/
structure PreparedBins (D : ℕ) (S : Finset (HyperbolicHost (Cube D))) (h η : ℝ) where
  /-- Finite ordered type list. -/
  types : Finset (Catalog.SegmentType (Cube D))
  /-- One reserved public type provides an address for inactive cable descriptors. -/
  nonempty : types.Nonempty
  /-- Every prepared type is short at the common scale. -/
  short : ∀ t ∈ types, t.radius ≤ h
  /-- Every actual nonconstant cable of length at most `2h` appears at every level. -/
  represents : ∀ d (x y : SurfaceHost (Cube D) (d+1)),
    Catalog.relative d x ∈ S → Catalog.relative d y ∈ S → x ≠ y → dist x y ≤ 2*h →
    ∃ t ∈ types, Catalog.Realizes x y t.ends
  /-- The canonical chart at each prepared segment type. -/
  chart : ∀ t : types, BinChart D (Framed.relativeWindow (Cube D)) t.val.radius η
  /-- Even boundary representatives use the tie-resolved base tile. -/
  relative : ∀ t b, (chart t).center b ∈ Framed.relativeWindow (Cube D)
  /-- Every actual test is measurable, with Haar-null frontier. -/
  regular : ∀ (t : types) b, MeasurableSet ((chart t).code ⁻¹' {b}) ∧
    configurationLaw (productPositions (Cube D)) (Framed.speed t.val)
      (frontier ((chart t).code ⁻¹' {b})) = 0
  /-- Each signed direction action preserves the ideal bin masses. -/
  invariant : ∀ (t : types) j b,
    configurationLaw (productPositions (Cube D)) (Framed.speed t.val) ((chart t).code ⁻¹' {(chart t).perm j b}) =
    configurationLaw (productPositions (Cube D)) (Framed.speed t.val) ((chart t).code ⁻¹' {b})

/-- One common short scale works for every possible input catalog, even catalogs
arising from a different fan-in or an earlier stage in a physical epoch. -/
theorem exists_preparedBins {η : ℝ} (hη : 0 < η) :
    ∃ hMax > 0, ∀ h ∈ Ioc (0:ℝ) hMax, ∀ S : Finset (HyperbolicHost (Cube D)),
      Nonempty (PreparedBins D S h η) := by
  obtain ⟨hMax,hm,hbins⟩ := exists_binChart_subset (D := D) hη
  refine ⟨hMax,hm,?_⟩
  intro h hh S
  obtain ⟨V,hV,hcatalog⟩ := Catalog.finite_segments S.finite_toSet (2*h)
  let reserved : Catalog.SegmentType (Cube D) :=
    ⟨WithLp.toLp 2 (fun _ => UpperHalfPlane.I),PiLp.single 2 (fun _ => false) (1:ℂ),h,
      by rw [PiLp.norm_single,norm_one],hh.1⟩
  let V' := hV.toFinset.filter (fun t => t.radius ≤ h)
  let T := insert reserved V'
  have hshort (t) (ht : t ∈ T) : t.radius ≤ h := by
    rcases Finset.mem_insert.mp ht with he | he
    · subst t; exact le_rfl
    · exact (Finset.mem_filter.mp he).2
  let c₀ : HyperbolicHost (Cube D) := WithLp.toLp 2
    (fun _ => gammaSL 1 (toBaseTile UpperHalfPlane.I) • UpperHalfPlane.I)
  have hc₀ : c₀ ∈ Framed.relativeWindow (Cube D) := fun _ => toBaseTile_mem UpperHalfPlane.I
  have test (t : T) := hbins t.val.radius ⟨t.val.positive,(hshort t.val t.property).trans hh.2⟩
    (productPositions (Cube D)) (Framed.speed t.val) (Framed.window (Cube D)) Framed.window_compact
    (Framed.relativeWindow (Cube D)) Framed.relativeWindow_subset c₀ t.val.direction t.val.unit
  choose charts spec using test
  refine ⟨⟨T,Finset.insert_nonempty _ _,hshort,?_,charts,?_,fun t => (spec t).2.1,fun t => (spec t).2.2⟩⟩
  swap
  · intro t b
    rcases (spec t).1 b with hm | he
    · exact hm
    · simpa only [he] using hc₀
  intro d x y hx hy hne hxy
  obtain ⟨t,ht,hr⟩ := hcatalog d x y hx hy hne hxy
  have he := hr.choose_spec.2.2
  rw [t.dist_ends] at he
  exact ⟨t,Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hV.mem_toFinset.mpr ht,by linarith⟩),hr⟩

variable {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)

/-- The positive minimum length used to bound the midpoint bit concentration exists
also when the prepared catalog is empty. -/
theorem PreparedBins.exists_minLength : ∃ δ > 0, ∀ t : B.types, δ ≤ 2*t.val.radius := by
  by_cases hn : Nonempty B.types
  · let U := B.types.image (fun t => 2*t.radius)
    have hu : U.Nonempty := (show B.types.Nonempty from ⟨hn.some.val,hn.some.property⟩).image _
    refine ⟨U.min' hu,?_,fun t => Finset.min'_le _ _ (Finset.mem_image_of_mem _ t.property)⟩
    obtain ⟨t,_,he⟩ := Finset.mem_image.mp (U.min'_mem hu)
    rw [←he]; linarith [t.positive]
  · exact ⟨1,zero_lt_one,fun t => (hn ⟨t⟩).elim⟩

end Shortening

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenFramedPacks
section
/-!
# Canonical placement and actual bin tags of a parallel pack

The source catalog records both lifts of each active input cable, using one
common integral translation for the two ends. The same sampled motion is
applied to all sites of a copy. The resulting physical placement is indexed
by exactly the bins appearing in the rational Hecke and deck mean.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Framed

open Cover BorderVNP.Cover.Frame Hecke Epoch Crossing Packing PackMotions
open scoped Classical

variable {D copies d n : ℕ} {P S : Type} {bits : P → ℕ} {K : Type*}
    (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
    (kind : Active input active → S) (shape : Active input active → Catalog.SegmentType (Cube D))
    (b : Active input active → Cube D → gamma 1)
    (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) d n)

/-- Physical segment records for the disjoint union of all copies with their individually
chosen whole-pack motions. -/
noncomputable def parallelData (c : (parallelPacks input).layout.Edge) :
    Option (CanonicalPlacement.Segment (Cube D → Deck d) S (relativeWindow (Cube D))) :=
  if h : active c.1 c.2 then
    let w : Active input active := ⟨c.1,c.2,h⟩
    some (record (shape w) (kind w) (b w) (ω c.1))
  else none

/-- The canonical bin of each cable in the parallel network is the exact sampled
bin counted by the arithmetic Hecke/deck mean. -/
theorem parallel_bin (r : S → ℝ) {η : ℝ} (C : ∀ s, BinChart D (relativeWindow (Cube D)) (r s) η) :
    CanonicalPlacement.bin r C (parallelPacks input) (parallelData input active kind shape b ω) =
      jointBin input (sampledBin input active (speed ∘ shape)
        (fun w x => (⟨kind w,(C (kind w)).code x⟩ : Σ k, Fin (C k).bins))
        (fun w => sourceFrame (shape w) (b w)) (fun w => movedCarry (shape w) (b w))) ω := by
  funext c
  by_cases hc : active c.1 c.2
  · simp [CanonicalPlacement.bin,parallelData,jointBin,sampledBin,hc]
    rfl
  · simp [CanonicalPlacement.bin,parallelData,jointBin,sampledBin,hc]

/-- The selected pack samples applied to the original sites of the input copies. -/
noncomputable def movedOld (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n))
    (v : (parallelPacks input).layout.Site) : SurfaceHost (Cube D) d :=
  sampleMove (ω v.1) (sites v.1 v.2)

/-- On sufficiently deep covers the chart records of all copies realize the actual moved
sites and preserve true quotient lengths. The depth threshold is selected before the
motion words, deck labels, catalog, and network. -/
theorem parallel_realizes (R : ℝ) (hR : 0 ≤ R) :
    ∃ l, ∀ d ≥ l, ∀ n copies {P : Type} {bits : P → ℕ} (input : Fin copies → Pack D P bits K)
      (active : ∀ i, (input i).layout.Edge → Bool)
      (kind : Active input active → S) (shape : Active input active → Catalog.SegmentType (Cube D))
      (b : Active input active → Cube D → gamma 1) (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) d n)
      (r : S → ℝ) (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n)),
      (∀ w, (shape w).radius = r (kind w)) → (∀ w, 2*(shape w).radius ≤ R) →
      (∀ w : Active input active, productProjection _ (translatePoint (b w) (shape w).ends.1) =
        sites w.1 ((input w.1).layout.src w.2.val)) →
      (∀ w : Active input active, productProjection _ (translatePoint (b w) (shape w).ends.2) =
        sites w.1 ((input w.1).layout.dst w.2.val)) →
      CanonicalPlacement.Realizes r (parallelPacks input) (parallelData input active kind shape b ω)
        (movedOld input ω sites) (tileProject (d := d)) := by
  obtain ⟨l,hl⟩ := eventually_length (I := Cube D) R hR
  refine ⟨l,?_⟩
  intro d hd n copies P bits input active kind shape b ω r sites hk hr hs ht
  have get {c : (parallelPacks input).layout.Edge} {y}
      (hy : parallelData input active kind shape b ω c = some y) :
      ∃ h : active c.1 c.2, let w : Active input active := ⟨c.1,c.2,h⟩
        y = record (shape w) (kind w) (b w) (ω c.1) := by
    by_cases h : active c.1 c.2
    · exact ⟨h,(Option.some.inj (by simpa [parallelData,h] using hy)).symm⟩
    · simp [parallelData,h] at hy
  constructor
  · intro c y hy
    obtain ⟨h,rfl⟩ := get hy
    let w : Active input active := ⟨c.1,c.2,h⟩
    have he := projects (shape w) (kind w) (b w) (ω c.1) true
    simp only [ite_true] at he
    rw [hs w] at he
    change tileProject _ (endpoint _ _ (r (kind w)) true) = _
    rw [← hk w]
    exact he
  · intro c y hy
    obtain ⟨h,rfl⟩ := get hy
    let w : Active input active := ⟨c.1,c.2,h⟩
    have he := projects (shape w) (kind w) (b w) (ω c.1) false
    simp only [Bool.false_eq_true,ite_false] at he
    rw [ht w] at he
    change tileProject _ (endpoint _ _ (r (kind w)) false) = _
    rw [← hk w]
    exact he
  · intro c y hy
    obtain ⟨h,rfl⟩ := get hy
    let w : Active input active := ⟨c.1,c.2,h⟩
    have he := hl d hd n (shape w) (b w) (ω c.1) (hr w)
    rw [hs w,ht w,hk w] at he
    exact he

end Shortening.Framed

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenFramedPublicPlacement
section
/-!
# The sampled canonical placements implement the finite iteration pattern

The motion table is indexed by the permutation and Hecke words. The seed
table is indexed by the relative class and its bin. Neither table depends
on the output level, the number of input records, or the deck post-shift.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Framed

open Cover BorderVNP.Cover.Frame Hecke Epoch Crossing Packing PackMotions CombiningStep
open scoped Classical

variable {D n : ℕ} {S : Type} [Fintype S] (r : S → ℝ) {η : ℝ}
    (C : ∀ s, BinChart D (relativeWindow (Cube D)) (r s) η)

/-- Finite public pattern for one round of actual frame and canonical-bin motions. -/
noncomputable def publicPattern (n : ℕ) : Catalog.Pattern (Cube D) D := by
  let e := Fintype.equivFin ((s : S) × Fin (C s).bins)
  exact samplePattern (Cube D) D n _ (fun k => (C (e.symm k).1).seed (e.symm k).2)

/-- The canonical public motion number of a permutation and its component words. -/
noncomputable def publicMoveCode (n : ℕ) :
    (Equiv.Perm (Cube D) × ProductSample (lattice 1) elliptic (Cube D) n) ≃ Fin (publicPattern r C n).moves :=
  sampleNames (Cube D) n

/-- The motion at this number acts by the selected sample’s permutation. -/
theorem publicMoveCode_perm (u : Equiv.Perm (Cube D) × ProductSample (lattice 1) elliptic (Cube D) n) :
    (publicPattern r C n).perm (publicMoveCode r C n u) = u.1 := by
  exact congrArg Prod.fst ((sampleNames (Cube D) n).symm_apply_apply u)

/-- Its component matrices are exactly the words used in the sampled histogram. -/
theorem publicMoveCode_matrix (u : Equiv.Perm (Cube D) × ProductSample (lattice 1) elliptic (Cube D) n) :
    (publicPattern r C n).matrix (publicMoveCode r C n u) = wordMatrix u.2 := by
  exact congrArg (fun v => wordMatrix v.2) ((sampleNames (Cube D) n).symm_apply_apply u)

/-- The relative public seed name, with the absolute deck name removed. -/
noncomputable def seedCode (n : ℕ) {T : Type} (a : CanonicalPlacement.Address r C T) :
    Fin (publicPattern r C n).bins := Fintype.equivFin _ a.2

/-- The enumerated chart table is the canonical seed at this actual bin. -/
theorem publicPattern_chart {T : Type} (a : CanonicalPlacement.Address r C T) :
    (publicPattern r C n).chart (seedCode r C n a) = CanonicalPlacement.chart r C a := by
  let e := Fintype.equivFin ((s : S) × Fin (C s).bins)
  change (C (e.symm (e a.2)).1).seed (e.symm (e a.2)).2 = (C a.2.1).seed a.2.2
  rw [e.symm_apply_apply]

variable {copies d m : ℕ} [NeZero D] {P : Type} {bits : P → ℕ} {K : Type*} [Field K]
    (input : Fin copies → Pack D P bits K)
    (data : (parallelPacks input).layout.Edge → Option
      (CanonicalPlacement.Segment (Cube D → Deck (d+1)) S (relativeWindow (Cube D))))
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+1+2*n))
    (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) (d+1) n)

/-- Produce the public placement certificate needed by the catalog recursion, for any
physical placement built from the checked sampled sites and canonical seed projections. -/
noncomputable def publicPlacementForBin (bin : (parallelPacks input).layout.Edge →
    Option (CanonicalPlacement.Address r C (Cube D → Deck (d+1)))) (initial : Finset (HyperbolicHost (Cube D)))
    (lifts : ∀ i, (input i).layout.Site → HyperbolicHost (Cube D))
    (hlift : ∀ i v, productProjection (d+1+2*n) (lifts i v) = sites i v)
    (hcatalog : ∀ i v, Catalog.normalize (lifts i v) ∈ initial)
    (g : Placement (m := m) (parallelPacks input) bin
      (CanonicalPlacement.perm r C) (Cube D) (SurfaceHost (Cube D) (d+1)))
    (hold : g.old = movedOld input ω sites)
    (hchart : g.chart = CanonicalPlacement.chart r C)
    (hproject : g.project = fun a => tileProject a.1) :
    Catalog.PublicPlacement (publicPattern r C n) initial (parallelPacks input)
      bin (CanonicalPlacement.perm r C) d g := by
  exact
    { copyMotion := fun v => publicMoveCode r C n ((ω v.1).1,(ω v.1).2.1)
      oldLift := fun v => lifts v.1 v.2
      oldDeck := fun v => deckRep (ω v.1).2.2
      oldType := fun v => hcatalog v.1 v.2
      moved := fun v => by
        rw [hold]; change sampleMove (ω v.1) (sites v.1 v.2) = _
        rw [← hlift v.1 v.2]
        rw [publicMoveCode_perm,publicMoveCode_matrix]
        exact sampleMove_projection (ω v.1) (lifts v.1 v.2)
      code := seedCode r C n
      chartEq := fun a => hchart ▸ (publicPattern_chart r C a).symm
      deck := fun a => deckRep a.1
      projects := fun a z => by rw [hproject]; rfl }

/-- Produce the public placement certificate needed by the catalog recursion, for any
physical placement built from the checked sampled sites and canonical seed projections. -/
noncomputable def publicPlacement (initial : Finset (HyperbolicHost (Cube D)))
    (lifts : ∀ i, (input i).layout.Site → HyperbolicHost (Cube D))
    (hlift : ∀ i v, productProjection (d+1+2*n) (lifts i v) = sites i v)
    (hcatalog : ∀ i v, Catalog.normalize (lifts i v) ∈ initial)
    (g : Placement (m := m) (parallelPacks input) (CanonicalPlacement.bin r C (parallelPacks input) data)
      (CanonicalPlacement.perm r C) (Cube D) (SurfaceHost (Cube D) (d+1)))
    (hold : g.old = movedOld input ω sites)
    (hchart : g.chart = CanonicalPlacement.chart r C)
    (hproject : g.project = fun a => tileProject a.1) :
    Catalog.PublicPlacement (publicPattern r C n) initial (parallelPacks input)
      (CanonicalPlacement.bin r C (parallelPacks input) data) (CanonicalPlacement.perm r C) d g :=
  publicPlacementForBin r C input sites ω _ initial lifts hlift hcatalog g hold hchart hproject

/-- An actual quotient site always has a lift. -/
theorem exists_site_lift {I : Type*} (d : ℕ) (x : SurfaceHost I d) :
    ∃ z : HyperbolicHost I, productProjection d z = x := by
  let z : HyperbolicHost I := WithLp.toLp 2 fun i => (x i).out
  refine ⟨z,?_⟩
  ext1 i
  exact Quotient.out_eq (x i)

/-- An input site's relative membership supplies the lifted membership used by
`publicPlacement`, for a single simultaneous choice on all retained sites. -/
theorem exists_catalog_site_lifts {I V : Type*} (d : ℕ)
    (initial : Finset (HyperbolicHost I)) (x : V → SurfaceHost I (d+1))
    (h : ∀ v, Catalog.relative d (x v) ∈ initial) :
    ∃ z : V → HyperbolicHost I, (∀ v, productProjection (d+1) (z v) = x v) ∧
      ∀ v, Catalog.normalize (z v) ∈ initial := by
  choose z hz using fun v => exists_site_lift (d+1) (x v)
  exact ⟨z,hz,fun v => by rw [← Catalog.relative_projection d,hz]; exact h v⟩

end Shortening.Framed

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPreparedLabels
section
/-!
# Actual catalog labels, moved cable placement and mean coverage

Every positive short charged cable with endpoints in the current finite
relative site catalog has a common lift of its two endpoints. A single
sample moves all sites of each original pack. On sufficiently deep levels
the canonical charts then fit the physical sorted slots, and their sampled
bin means cover at least half the actual combined charged length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Crossing Epoch Cover Cover.Frame Hecke Framed Packing PackMotions CombiningStep Set Filter
open scoped Classical Topology

variable {D : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
variable (B : PreparedBins D S h η) {copies d n : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
variable (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
variable (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) d)

/-- The ordered relative segment and the integral tile lift of every actual active cable. -/
structure Labels where
  /-- The public index of the relative segment. -/
  kind : Active input active → B.types
  /-- One jointly chosen tile lift for both endpoints. -/
  lift : Active input active → Cube D → gamma 1
  src : ∀ w : Active input active, productProjection _ (translatePoint (lift w) (kind w).val.ends.1) =
    sites w.1 ((input w.1).layout.src w.2.val)
  dst : ∀ w : Active input active, productProjection _ (translatePoint (lift w) (kind w).val.ends.2) =
    sites w.1 ((input w.1).layout.dst w.2.val)
  length : ∀ w : Active input active,
    dist (sites w.1 ((input w.1).layout.src w.2.val)) (sites w.1 ((input w.1).layout.dst w.2.val)) =
      2*(kind w).val.radius

/-- The geometric catalog applies to every actual input pack in a combining step. -/
theorem exists_labels (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+1))
    (hc : ∀ i v, Catalog.relative d (sites i v) ∈ S)
    (hn : ∀ w : Active input active, sites w.1 ((input w.1).layout.src w.2.val) ≠
      sites w.1 ((input w.1).layout.dst w.2.val))
    (hs : ∀ w : Active input active, dist (sites w.1 ((input w.1).layout.src w.2.val))
      (sites w.1 ((input w.1).layout.dst w.2.val)) ≤ 2*h) : Nonempty (Labels B input active sites) := by
  have H (w : Active input active) := B.represents d _ _ (hc w.1 _) (hc w.1 _) (hn w) (hs w)
  choose t ht b hb using H
  exact ⟨⟨fun w => ⟨t w,ht w⟩, b,fun w => (hb w).1,fun w => (hb w).2.1,
    fun w => (hb w).2.2.symm.trans (t w).dist_ends⟩⟩

/-- The absolute address of a charted relative midpoint is its selected tile even on a seam. -/
theorem tileProject_address (t : Cube D → Deck (d+1)) (c : HyperbolicHost (Cube D))
    (hc : c ∈ relativeWindow (Cube D)) : productTileName d (tileProject t c) = t := by
  funext i
  change ((toBaseTile (gammaSL 1 (deckRep t i) • c i))⁻¹ : Deck (d+1)) = t i
  have he : toBaseTile (c i) = 1 := (existsUnique_mem_planeTile 0 (c i)).unique (toBaseTile_mem _)
    (by simpa using hc i)
  rw [toBaseTile_smul,he,one_mul,QuotientGroup.mk_inv,inv_inv]
  exact QuotientGroup.out_eq' _

/-- One test chart, indexed by the full relative type and its direction bin. -/
abbrev Bin := Σ t : B.types, Fin (B.chart t).bins

/-- Old segment length at each relative type. -/
def length (t : B.types) := 2*t.val.radius

/-- The tag function underlying the actual finite sample distribution. -/
noncomputable def tag (kind : Active input active → B.types) (b : Active input active → Cube D → gamma 1) :=
  sampledBin (depth := d) (n := n) input active
    (fun w => speed (kind w).val) (fun w x => (⟨kind w,(B.chart (kind w)).code x⟩ : B.Bin))
    (fun w => sourceFrame (kind w).val (b w)) (fun w => movedCarry (kind w).val (b w))

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicSegment
section
/-!
# Reading an oriented segment from its two public endpoint records

A single congruence level distinguishes all integral endpoint displacements in
the finite catalog. The two normalized site tags and the quotient of the low
tile addresses therefore identify a jointly lifted, distance-realizing segment.
This permits the geometric labels to be recovered after cables have been split
and sewn, when the stored records give only ordered site identifiers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Epoch Catalog PreparedBins PackMotions
open scoped Classical

variable {I : Type*} [Fintype I]

/-- Integral name of the tile containing a lifted point. -/
noncomputable def origin (x : HyperbolicHost I) : I → gamma 1 := (toTile x)⁻¹

/-- The integral tile displacement of the destination relative to the source. -/
noncomputable def displacement (s : SegmentType I) : I → gamma 1 :=
  (origin s.ends.1)⁻¹ * origin s.ends.2

omit [Fintype I] in
private theorem translate_comp (a b : I → gamma 1) (x : HyperbolicHost I) :
    translatePoint a (translatePoint b x) = translatePoint (a*b) x := by
  ext1 i
  change gammaSL 1 (a i) • (gammaSL 1 (b i) • x i) = gammaSL 1 (a i * b i) • x i
  rw [map_mul,mul_smul]

omit [Fintype I] in
private theorem origin_normalize (x : HyperbolicHost I) : translatePoint (origin x) (normalize x) = x := by
  ext1 i
  change gammaSL 1 ((toTile x i)⁻¹) • (gammaSL 1 (toTile x i) • x i) = x i
  rw [map_inv,inv_smul_smul]

/-- A fixed low residue determines every integral displacement in any given finite
table, including simultaneous displacement in all product factors. -/
theorem exists_separating_level {T : Type*} [Finite T] (v : T → I → gamma 1) :
    ∃ k, ∀ t u, (∀ i, (v t i : Deck k) = (v u i : Deck k)) → v t = v u := by
  let matrix (z : (T × T) × I) : Mat := split ((v z.1.1 z.2)⁻¹ * v z.1.2 z.2).val.val
  obtain ⟨k,hk⟩ := eventually_identity_on_compact (Set.finite_range matrix).isCompact
  refine ⟨k,fun t u h => funext fun i => ?_⟩
  let w := (v t i)⁻¹ * v u i
  have hw : (w : Deck k) = 1 := by
    change (↑((v t i)⁻¹ * v u i) : Deck k) = 1
    rw [QuotientGroup.mk_mul,QuotientGroup.mk_inv,h i,inv_mul_cancel]
  have hmem : w ∈ (gamma k).subgroupOf (gamma 1) := (QuotientGroup.eq_one_iff w).mp hw
  have he := hk k le_rfl ⟨w.val,hmem⟩ (Set.mem_range_self (f := matrix) ((t,u),i))
  exact inv_mul_eq_one.mp (Subtype.ext he : w = 1)

/-- The fixed low-level table key of an oriented catalog segment. -/
noncomputable def key (k : ℕ) (s : SegmentType I) :
    HyperbolicHost I × HyperbolicHost I × (I → Deck k) :=
  (normalize s.ends.1,normalize s.ends.2,fun i => (displacement s i : Deck k))

/-- Key computed on the public records of a source and a destination site. -/
noncomputable def endpointKey {k d : ℕ} (hk : k ≤ d+1) (x y : SurfaceHost I (d+1)) :
    HyperbolicHost I × HyperbolicHost I × (I → Deck k) :=
  (relative d x,relative d y,fun i => deckReduction hk ((productAddress d x i)⁻¹ * productAddress d y i))

omit [Fintype I] in
private theorem reduced_origin (d : ℕ) (x : HyperbolicHost I) :
    productAddress d (productProjection (d+1) x) = reduceMove d (origin x) := rfl

/-- A real shortest segment has the key read from its endpoints, for every low window. -/
theorem key_of_realizes {k d : ℕ} (hk : k ≤ d+1) {x y : SurfaceHost I (d+1)}
    {s : SegmentType I} (h : Realizes x y s.ends) : key k s = endpointKey hk x y := by
  rcases h with ⟨a,rfl,rfl,_⟩
  apply Prod.ext
  · simp [key,endpointKey,relative_projection,normalize_translate]
  apply Prod.ext
  · simp [key,endpointKey,relative_projection,normalize_translate]
  funext i
  change (displacement s i : Deck k) = deckReduction hk (_⁻¹ * _)
  rw [productAddress_translate,productAddress_translate,reduced_origin,reduced_origin]
  simp only [Pi.mul_apply]
  rw [show ((reduceMove d a i * reduceMove d (origin s.ends.1) i)⁻¹ *
    (reduceMove d a i * reduceMove d (origin s.ends.2) i)) =
    (reduceMove d (origin s.ends.1) i)⁻¹ * reduceMove d (origin s.ends.2) i by group]
  change (↑((origin s.ends.1 i)⁻¹ * origin s.ends.2 i) : Deck k) =
    deckReduction hk ((↑(origin s.ends.1 i) : Deck (d+1))⁻¹ * ↑(origin s.ends.2 i))
  rw [map_mul,map_inv,QuotientGroup.mk_mul,QuotientGroup.mk_inv]
  rfl

/-- Segments with the same full normalized endpoint data differ only by one
integral translation. Their orientation and length agree. -/
private theorem congruent_ends {s t : SegmentType I}
    (hl : normalize s.ends.1 = normalize t.ends.1) (hr : normalize s.ends.2 = normalize t.ends.2)
    (hm : displacement s = displacement t) :
    let b := origin t.ends.1 * (origin s.ends.1)⁻¹
    translatePoint b s.ends.1 = t.ends.1 ∧ translatePoint b s.ends.2 = t.ends.2 := by
  let b := origin t.ends.1 * (origin s.ends.1)⁻¹
  change translatePoint b s.ends.1 = t.ends.1 ∧ translatePoint b s.ends.2 = t.ends.2
  have ends {x y : HyperbolicHost I} (hn : normalize x = normalize y)
      (ha : b * origin x = origin y) : translatePoint b x = y := by
    calc
      _ = translatePoint b (translatePoint (origin x) (normalize x)) := by rw [origin_normalize]
      _ = translatePoint (origin y) (normalize y) := by rw [translate_comp,ha,hn]
      _ = y := origin_normalize y
  refine ⟨ends hl (by simp [b,mul_assoc]),ends hr ?_⟩
  change origin t.ends.1 * (origin s.ends.1)⁻¹ * origin s.ends.2 = origin t.ends.2
  rw [mul_assoc,show (origin s.ends.1)⁻¹ * origin s.ends.2 = displacement t from hm]
  simp [displacement]

variable {D : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)

/-- Finite table entry at a normalized endpoint and low-displacement key. -/
noncomputable def lookup (k : ℕ) (u : HyperbolicHost (Cube D) × HyperbolicHost (Cube D) ×
    (Cube D → Deck k)) : Option B.types :=
  if hm : ∃ s : B.types, key k s.val = u then some hm.choose else none

private theorem lookup_correct_of_separates (k : ℕ)
    (hk : ∀ t u : B.types, (∀ i, (displacement t.val i : Deck k) = (displacement u.val i : Deck k)) →
      displacement t.val = displacement u.val) {d : ℕ} (hkd : k ≤ d+1) (x y : SurfaceHost (Cube D) (d+1))
    (hx : relative d x ∈ S) (hy : relative d y ∈ S) (hne : x ≠ y) (hlen : dist x y ≤ 2*h) :
    ∃ t : B.types, lookup B k (endpointKey hkd x y) = some t ∧ Realizes x y t.val.ends := by
  obtain ⟨v,hv,hr⟩ := B.represents d x y hx hy hne hlen
  let t : B.types := ⟨v,hv⟩
  have kt : key k t.val = endpointKey hkd x y := key_of_realizes hkd hr
  have found : ∃ s : B.types, key k s.val = endpointKey hkd x y := ⟨t,kt⟩
  let s := found.choose
  have eq : key k s.val = key k t.val := found.choose_spec.trans kt.symm
  have hm := hk s t fun i => congrFun (congrArg (fun z => z.2.2) eq) i
  obtain ⟨hl,hd⟩ := congruent_ends (congrArg Prod.fst eq) (congrArg (fun z => z.2.1) eq) hm
  let b := origin t.val.ends.1 * (origin s.val.ends.1)⁻¹
  obtain ⟨a,ha,he,hlen⟩ := hr
  refine ⟨s,by simp [lookup,found,s],a*b,?_,?_,?_⟩
  · rw [← translate_comp,hl]; exact ha
  · rw [← translate_comp,hd]; exact he
  · exact ((translatePoint_isometry b).dist_eq _ _).symm.trans (by rw [hl,hd]; exact hlen)

/-- The same distinguishing window recognizes coincident endpoints and recovers
joint lifts of all positive-length short cables. Identity is included as an extra
candidate in the finite separation argument, even for an empty segment catalog. -/
theorem exists_total_lookup_level :
    ∃ k, ∀ {d : ℕ} (hk : k ≤ d+1),
      (∀ x : SurfaceHost (Cube D) (d+1), lookup B k (endpointKey hk x x) = none) ∧
      ∀ x y : SurfaceHost (Cube D) (d+1), relative d x ∈ S → relative d y ∈ S →
        x ≠ y → dist x y ≤ 2*h → ∃ t : B.types,
        lookup B k (endpointKey hk x y) = some t ∧ Realizes x y t.val.ends := by
  let move : Option B.types → Cube D → gamma 1 := fun t => t.elim 1 fun u => displacement u.val
  obtain ⟨k,sep⟩ := exists_separating_level move
  refine ⟨k,fun {d} hk => ⟨?_,lookup_correct_of_separates B k (fun t u => sep (some t) (some u)) hk⟩⟩
  intro x
  have empty : ¬ ∃ s : B.types, key k s.val = endpointKey hk x x := by
    rintro ⟨s,he⟩
    have hn : normalize s.val.ends.1 = normalize s.val.ends.2 :=
      (congrArg Prod.fst he).trans (congrArg (fun z => z.2.1) he).symm
    have hd : displacement s.val = 1 := sep (some s) none fun i => by
      simpa [move,key,endpointKey] using congrFun (congrArg (fun z => z.2.2) he) i
    have hi : origin s.val.ends.1 = origin s.val.ends.2 := inv_mul_eq_one.mp hd
    have hab : s.val.ends.1 = s.val.ends.2 := by
      calc
        _ = translatePoint (origin s.val.ends.1) (normalize s.val.ends.1) := (origin_normalize _).symm
        _ = translatePoint (origin s.val.ends.2) (normalize s.val.ends.2) := by rw [hi,hn]
        _ = _ := origin_normalize _
    have hz := s.val.dist_ends
    rw [hab,dist_self] at hz
    linarith [s.val.positive]
  simp [lookup,empty]

/-- Reading just two endpoint records recovers an actual joint lift of every
active cable at every depth above the single finite distinguishing window. -/
theorem exists_lookup_level :
    ∃ k, ∀ {d : ℕ} (hk : k ≤ d+1) (x y : SurfaceHost (Cube D) (d+1)),
      relative d x ∈ S → relative d y ∈ S → x ≠ y → dist x y ≤ 2*h →
      ∃ t : B.types, lookup B k (endpointKey hk x y) = some t ∧ Realizes x y t.val.ends := by
  obtain ⟨k,hk⟩ := exists_total_lookup_level B
  exact ⟨k,fun h => (hk h).2⟩

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochMotionEnergy
section
/-!
# Concentration of physical wire midpoints under one sampled pack motion

The move acts on the entire set of midpoints. Its tile fibers are uniformly
bounded by the covering degree and local path lifting. The simultaneous
factor permutation and deck posttranslation are included in the estimate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Framed

open Cover Cover.Frame Epoch Hecke Finset
open scoped Classical

variable {I E : Type} [Fintype I] [Fintype E]

/-- Moving a distribution of records across a bijective renaming of tiles
preserves its concentration exactly. -/
theorem relabel_tile_concentration {S T : Type*} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
    (e : S ≃ T) (a : E → S) (w : E → ℝ) :
    tileConcentration (tileMass (fun i => e (a i)) w) = tileConcentration (tileMass a w) := by
  classical
  have he (s : S) : tileMass (fun i => e (a i)) w (e s) = tileMass a w s := by simp [tileMass]
  unfold tileConcentration binEnergy
  rw [← Fintype.card_congr e, ← e.sum_comp (fun t => (tileMass (fun i => e (a i)) w t)^2)]
  simp_rw [he]

set_option maxHeartbeats 1200000 in
/-- Midpoint tile concentration of any single sampled motion, including its
component permutation and integral deck shifts. The multiplier depends on
the word depth and dimension, uniformly over all cover levels and inputs. -/
theorem sampleMove_nearby_tile_concentration (ρ : ℝ) (n : ℕ) :
    ∃ N : ℕ, ∀ d (s : PackSample (lattice 1) elliptic I (d+2) n)
      {E : Type} [Fintype E] (measured mid : E → SurfaceHost I (d+2+2*n)) (w : E → ℝ),
      (∀ i, 0 ≤ w i) → (∀ i, dist (measured i) (mid i) ≤ ρ) →
      tileConcentration (tileMass (fun i => productTileName (d+1) (sampleMove s (mid i))) w) ≤
        (N : ℝ) * tileConcentration (tileMass (fun i k => addressAt (d+2+2*n) (by omega) (measured i k)) w) := by
  classical
  obtain ⟨N,hN⟩ := rounding_load_bounds ρ n (Fintype.card I)
  refine ⟨N,?_⟩
  intro d s E _ measured mid w hw hdist
  let ι := (Fintype.equivFin I).symm
  let j := ι.trans s.1
  let before (i : E) (k : I) := addressAt (d+2+2*n) (by omega) (measured i k)
  let after (i : E) := productTileName (d+1) (sampleMove s (mid i))
  let center (i : E) (k : Fin (Fintype.card I)) := measured i (j k)
  let out := ι.symm.arrowCongr (Equiv.refl (Deck (d+2)))
  let inp := j.symm.arrowCongr (Equiv.refl (Deck (d+2+2*n)))
  let g (k : Fin (Fintype.card I)) := gammaSL 1 (s.2.2 (ι k)).out * wordMatrix s.2.1 (ι k)
  have hg (k) : Clears (g k) n := sample_clears s (ι k)
  have H := (hN d g hg w (fun z : E × Unit => w z.1) hw (fun z => ⟨hw z.1,le_rfl⟩)
    center (fun z k => mid z.1 (j k)) (fun z k => (PiLp.dist_apply_le _ _ (j k)).trans (hdist z.1))).2
  have H' : tileConcentration (tileMass (fun z : E × Unit => out (after z.1)) (fun z => w z.1)) ≤
      (N:ℝ) * Fintype.card Unit * tileConcentration (tileMass (fun i => inp (before i)) w) := H
  have hunit : tileMass (fun z : E × Unit => out (after z.1)) (fun z => w z.1) = tileMass (fun i => out (after i)) w := by
    funext t
    simp [tileMass,Fintype.sum_prod_type]
  rw [hunit] at H'
  calc
    _ = tileConcentration (tileMass (fun i => out (after i)) w) := (relabel_tile_concentration out after w).symm
    _ ≤ (N:ℝ) * Fintype.card Unit * tileConcentration (tileMass (fun i => inp (before i)) w) := H'
    _ = (N:ℝ) * tileConcentration (tileMass before w) := by
      simp only [Fintype.card_unique,Nat.cast_one,mul_one]
      exact congrArg ((N:ℝ) * ·) (relabel_tile_concentration inp before w)

/-- In particular this controls the concentration of the very same chosen
source midpoint before and after its pack motion. -/
theorem sampleMove_tile_concentration (n : ℕ) :
    ∃ N : ℕ, ∀ d (s : PackSample (lattice 1) elliptic I (d+2) n)
      {E : Type} [Fintype E] (mid : E → SurfaceHost I (d+2+2*n)) (w : E → ℝ), (∀ i, 0 ≤ w i) →
      tileConcentration (tileMass (fun i => productTileName (d+1) (sampleMove s (mid i))) w) ≤
        (N : ℝ) * tileConcentration (tileMass (fun i k => addressAt (d+2+2*n) (by omega) (mid i k)) w) := by
  obtain ⟨N,hN⟩ := sampleMove_nearby_tile_concentration (I := I) 0 n
  exact ⟨N,fun d s _ _ mid w hw => hN d s mid mid w hw (fun i => by simp)⟩

end Shortening.Framed

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenWireCap
section
/-!
# The small wire-length cap is invariant across shortening rounds

The distance between the spatial chart and the corresponding geodesic at
radius `r` is at most `r` times the tangent norm. Thus the endpoint hook
and each interior cable stay within the old cap `2h` whenever the canonical
half-lengths lie in `[0,h]`. This same scale can be fixed before the epoch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Epoch Catalog CombiningStep
open scoped Classical

variable {I : Type*} [Fintype I]

/-- At every nonnegative radius, the chart-to-geodesic discrepancy costs
at most the radius times the full product tangent norm. -/
theorem product_hook_le_radius {r : ℝ} (hr : 0 ≤ r) (v : PiLp 2 (fun _ : I => ℂ)) :
    dist (productChart (r • v)) (productLine v r) ≤ r * ‖v‖ := by
  rw [← sq_le_sq₀ dist_nonneg (mul_nonneg hr (norm_nonneg _)), host_dist_sq, mul_pow,
    PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_pow]
  apply pow_le_pow_left₀ dist_nonneg
  have hi : 0 ≤ r * ‖v i‖ := mul_nonneg hr (norm_nonneg _)
  have hpt : (r * ‖v i‖) • unitDirection (v i) = r • v i := by
    rw [mul_smul, norm_smul_unitDirection]
  change dist (tangentChart (r • v i)) (tangentLine (unitDirection (v i)) (r * ‖v i‖)) ≤ _
  rw [← hpt,tangentChart_hook _ (unitDirection_norm _) hi]
  exact sub_le_self _ (Real.arsinh_nonneg_iff.mpr hi)

variable {D : ℕ}

/-- Two sites in the Euclidean unit ball install at distance at most one
full original segment length. -/
theorem SeedChart.atSite_dist (c : SeedChart I D) (hr : 0 ≤ c.radius)
    {u v : EuclideanSpace ℝ (Fin D)} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    dist (c.atSite u) (c.atSite v) ≤ 2*c.radius := by
  unfold atSite
  rw [(shiftTo_isometry c.center).dist_eq]
  refine (productChart_dist_le _ _).trans ?_
  rw [dist_smul₀,c.axes.isometry.dist_eq,Real.norm_eq_abs,abs_of_nonneg hr]
  have hlen : dist u v ≤ 2 := (dist_le_norm_add_norm _ _).trans (by linarith)
  exact (mul_le_mul_of_nonneg_left hlen hr).trans_eq (mul_comm _ _)

/-- Bound the discrepancy at an actual physical terminal. -/
theorem SeedChart.atTerminal_dist (c : SeedChart I D) (hr : 0 ≤ c.radius) (u : Fin D × Bool) :
    dist (c.atTerminal u) (c.atSite (antipodalPosition u)) ≤ c.radius := by
  unfold atTerminal atSite
  rw [(shiftTo_isometry c.center).dist_eq,dist_comm]
  refine (product_hook_le_radius hr _).trans (mul_le_of_le_one_right hr ?_)
  rw [c.axes.norm_map]
  rcases u with ⟨i,b⟩
  cases b <;> simp [antipodalPosition]

variable [NeZero D] {m : ℕ} {K : Type*} [Field K] {P : Type*} {bits : P → ℕ}
variable {A : Type} [Fintype A] {Q : Type*} [PseudoMetricSpace Q]

/-- A single cap `2h` is preserved by every actual joint histogram. The
endpoint tolerance can always be narrowed to `min ν 1`, in which case the
hypothesis `η ≤ 4` holds independently of the paid identity. -/
theorem preserved_wire_cap (e : PaidIdentity K D m) (p : Pack D P bits K)
    (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
    (g : Placement (m := m) p bin perm I Q) {η h : ℝ} (hη : η ≤ 4)
    (fits : g.fits p bin perm positive h η)
    (hret : ∀ c, (bin c).isSome = true → dist (g.old (p.layout.src c)) (g.old (p.layout.dst c)) ≤ 2*h)
    (q : Counts e p bin perm) :
    ∀ c : (physical p bin perm e positive q).Edge, postMask p bin perm e positive q c = true →
      let N := physical p bin perm e positive q
      let z := g.postSites p bin perm e positive q
      dist (z (N.src c)) (z (N.dst c)) ≤ 2*h := by
  let t := SeedIntervals.partition p.layout bin perm m
  let b := SeedIntervals.bundle p.layout bin perm m positive
  let j := SeedIntervals.blocks p.layout bin perm m
  let G := seedNetwork e j (p := pieces (m := m) p bin perm) t b q
  let up := fun a v => (g.chart a).atSite ((G a).position v)
  let down := fun a v => g.project a (up a v)
  apply t.edge_bound G g.old down (fun c => (bin c.1).isSome)
  · intro c hc; exact hret _ hc
  · intro a u
    rw [← g.projects a u]
    refine (g.nonexpanding a _ _).trans ?_
    let c := g.chart a
    have hterm : (G a).position ((G a).attach u) = antipodalPosition ((b a).terminal u) :=
      e.profile_placedAt (j a) (q a).val ((b a).terminal u)
    change dist (g.lift a u) (c.atSite ((G a).position ((G a).attach u))) ≤ 2*h
    rw [hterm]
    have hnear := fits.2 a u
    have hh := c.atTerminal_dist (fits.1 a).1 ((b a).terminal u)
    have hfrac : (η/4) * c.radius ≤ c.radius :=
      mul_le_of_le_one_left (fits.1 a).1 (by linarith)
    exact (dist_triangle _ (c.atTerminal ((b a).terminal u)) _).trans
      ((add_le_add (hnear.trans hfrac) hh).trans (by linarith only [(fits.1 a).2]))
  · intro a x
    refine (g.nonexpanding a _ _).trans ?_
    exact ((g.chart a).atSite_dist (fits.1 a).1 ((G a).in_ball ((G a).src x)) ((G a).in_ball ((G a).dst x))).trans
      (mul_le_mul_of_nonneg_left (fits.1 a).2 (by norm_num))

omit [Field K] [Fintype A] in
/-- Tightening the bin and hook tolerances preserves all conditions for the
original savings. -/
theorem CombiningStep.Placement.fits_mono (p : Pack D P bits K) (bin : p.layout.Edge → Option A)
    (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
    (g : Placement (m := m) p bin perm I Q) {h h' ν ν' : ℝ}
    (hh : h ≤ h') (hν : ν ≤ ν') (fits : g.fits p bin perm positive h ν) :
    g.fits p bin perm positive h' ν' :=
  ⟨fun a => ⟨(fits.1 a).1, (fits.1 a).2.trans hh⟩, fun a u =>
    (fits.2 a u).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hν (by norm_num))
      (fits.1 a).1)⟩

end Shortening

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochSampleVariance
section
/-!
# The variance radius of the actual sampled bin counts

Splitting a tile count by relative direction, length and speed can only
decrease the sum of its squares. The absolute tile part of every sampled
active wire address equals the tile of its physically moved midpoint.
Thus the single-pack radius required by (6.2) is bounded by its old
midpoint concentration times the fixed motion-fiber constant.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Crossing Cover Cover.Frame Epoch Framed Hecke Packing PackMotions SeedIntervals Finset
open scoped Classical BorderVNP.Epoch.Cube


variable {D : ℕ} {P : Type} {bits : P → ℕ}

private theorem refined_tile_energy {T B : Type} [Fintype T] [DecidableEq T] [Fintype B]
    (N : Network D P bits) (mask : N.Edge → Bool) (tag : N.Edge → Option (T × B))
    (loc : {x : N.Edge // mask x = true} → T) (hm : ∀ x, (tag x).isSome = mask x)
    (ht : ∀ x : {x : N.Edge // mask x = true}, ∀ a, tag x.val = some a → loc x = a.1) :
    binEnergy (fun a => (count N tag a : ℝ)) ≤ binEnergy (tileMass loc (fun x => (N.width x.val : ℝ))) := by
  classical
  let f (t : T) (b : B) := (count N tag (t,b) : ℝ)
  have row (t : T) : (∑ b, f t b) = tileMass loc (fun x => (N.width x.val : ℝ)) t := by
    simp only [f,count_eq_sum,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]
    rw [sum_comm]
    let g (x : N.Edge) := ∑ b : B, if tag x = some (t,b) then (N.width x : ℝ) else 0
    change ∑ x, g x = _
    rw [← Fintype.sum_subtype_add_sum_subtype (fun x => mask x = true) g]
    have hz : (∑ x : {x : N.Edge // ¬mask x = true}, g x.val) = 0 := by
      apply sum_eq_zero
      intro x _
      have hn : tag x.val = none := by
        cases he : tag x.val with
        | none => rfl
        | some a => exact False.elim (x.property ((hm x.val).symm.trans (by simp [he])))
      simp [g,hn]
    rw [hz,add_zero]
    apply sum_congr rfl
    intro x _
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp ((hm x.val).trans x.property)
    rcases a with ⟨t',b'⟩
    by_cases h : t' = t <;> simp [g,ha,ht x _ ha,h]
  have hrow (t : T) : (∑ b, f t b ^ 2) ≤ (tileMass loc (fun x => (N.width x.val : ℝ)) t)^2 := by
    rw [← row,pow_two,sum_mul]
    apply sum_le_sum
    intro b _
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (single_le_sum (f := f t) (fun _ _ => Nat.cast_nonneg _) (mem_univ b))
      (Nat.cast_nonneg _)
  unfold binEnergy
  rw [Fintype.sum_prod_type]
  exact sum_le_sum fun t _ => hrow t

variable {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) {copies d n : ℕ} {K : Type*}
    (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
    (kind : Active input active → B.types) (lift : Active input active → Cube D → gamma 1)

/-- The particular midpoint carried by a catalogued active wire, in its source
quotient. Translating the whole lifted geodesic by the wire's common tile lift
preserves its midpoint and both oriented endpoints. -/
noncomputable def labelMidpoint (w : Active input active) : SurfaceHost (Cube D) d :=
  productProjection _ (translatePoint (lift w) (kind w).val.center)

private theorem shift_line_zero {I : Type*} (x : HyperbolicHost I) (v : PiLp 2 (fun _ : I => ℂ)) :
    shiftTo x (productLine v 0) = x := by
  refine (congrArg (shiftTo x) ?_).trans (shiftTo_chart_zero x)
  ext1 i
  change tangentLine (unitDirection (v i)) (0 * ‖v i‖) = tangentChart 0
  simp [tangentLine]

/-- The absolute component of the actual finite sample bin is exactly the
tile name of the moved midpoint, including for a center on a seam. -/
theorem sample_midpoint_tile (w : Active input active)
    (s : PackSample (lattice 1) elliptic (Cube D) (d+2) n) :
    productTileName (d+1) (sampleMove s (labelMidpoint (d := d+2+2*n) B input active kind lift w)) =
      shiftedAddress s.2.2 (movedCarry (kind w).val (lift w) s.1 s.2.1) := by
  let t := shiftedAddress s.2.2 (movedCarry (kind w).val (lift w) s.1 s.2.1)
  let conf := configuration (kind w).val (lift w) s.1 s.2.1
  have H := projects_line (kind w).val (lift w) s 0
  change sampleMove s (productProjection _ (translatePoint (lift w)
    (shiftTo (kind w).val.center (productLine (kind w).val.direction 0)))) =
    tileProject t (shiftTo conf.1 (productLine conf.2 0)) at H
  rw [shift_line_zero,shift_line_zero] at H
  exact (congrArg (productTileName (d+1)) H).trans
    (tileProject_address t conf.1 (configuration_center (kind w).val (lift w) s.1 s.2.1))

set_option maxHeartbeats 1200000 in
/-- Relative-bin counts refine the physical moved midpoint tile counts. -/
theorem tag_refines_midpoints (i : Fin copies) (s : PackSample (lattice 1) elliptic (Cube D) (d+2) n) :
    binEnergy (fun a => (count (input i).layout (B.tag (d := d+2) (n := n) input active kind lift i s) a : ℝ)) ≤
    binEnergy (tileMass (fun x : {x : (input i).layout.Edge // active i x = true} =>
      productTileName (d+1) (sampleMove s (labelMidpoint (d := d+2+2*n) B input active kind lift ⟨i,x⟩)))
      (fun x => ((input i).layout.width x.val : ℝ))) := by
  classical
  let E := {x : (input i).layout.Edge // active i x = true}
  let mid (x : E) := labelMidpoint (d := d+2+2*n) B input active kind lift ⟨i,x⟩
  let loc (x : E) := productTileName (d+1) (sampleMove s (mid x))
  let w (x : E) := ((input i).layout.width x.val : ℝ)
  let tag := B.tag (d := d+2) (n := n) input active kind lift i s
  have hm (x) : (tag x).isSome = active i x := by
    by_cases hx : active i x = true
    · simp [tag,PreparedBins.tag,sampledBin,hx]
    · simp [tag,PreparedBins.tag,sampledBin,Bool.eq_false_iff.mpr hx]
  have ht (x : E) (a) (ha : tag x.val = some a) : loc x = a.1 := by
    have hs := sample_midpoint_tile (d := d) (n := n) B input active kind lift ⟨i,x⟩ s
    have he := Option.some.inj (by simpa [tag,PreparedBins.tag,sampledBin,x.property] using ha)
    exact hs.trans (congrArg Prod.fst he)
  exact refined_tile_energy (input i).layout (active i) tag loc hm ht

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPreparedMidpoints
section
/-!
# Midpoint addresses for the actual prepared placements

The midpoint of a classified cable is the projection of its sampled chart
center in its own tile. The fitted placement preserves its endpoint distance,
so projection gives the required bound by half its true length. The same
tie-resolved tile test identifies the centers of the replacement seeds.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Crossing Epoch Cover Cover.Frame Hecke Framed Packing PackMotions CombiningStep Set
open scoped Classical

variable {D : ℕ} [NeZero D] {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) {copies d n m : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
    (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) ((d+1)+2*n))
    (L : Labels B input active sites)
    (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) (d+1) n)

omit [NeZero D] in
private theorem dist_center_src {c : HyperbolicHost (Cube D)} {v : Direction D ℂ} {r : ℝ}
    (hv : ‖v‖ = 1) (hr : 0 ≤ r) : dist c (endpoint c v r true) = r := by
  have hz : productLine (-v) 0 = productChart 0 := by
    ext1 i
    change tangentLine _ (0 * _) = tangentChart 0
    simp [tangentLine]
  calc
    _ = dist (shiftTo c (productLine (-v) 0)) (shiftTo c (productLine (-v) r)) := by
      rw [hz,shiftTo_chart_zero]; rfl
    _ = r := by rw [(shiftTo_isometry c).dist_eq,dist_productLine,zero_sub,abs_neg,abs_of_nonneg hr,norm_neg,hv,mul_one]

/-- The midpoint and address hypotheses of the two physical epoch bounds hold for
every sampled placement, with the same midpoint for its record and concentration counts. -/
theorem physical_midpoints :
    let mb := B.tag (d := d+1) (n := n) input active L.kind L.lift
    let bin := jointBin input mb ω
    let p := parallelPacks input
    let perm := CanonicalPlacement.perm (fun t : B.types => t.val.radius) B.chart (T := Cube D → Deck (d+1))
    ∀ (g : Placement (m := m) p bin perm (Cube D) (SurfaceHost (Cube D) (d+1))),
      g.old = movedOld input ω sites →
      g.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart →
      g.project = (fun a => tileProject a.1) →
      ∃ (oldMid : p.layout.Edge → SurfaceHost (Cube D) (d+1))
        (addr : p.layout.Edge → (Cube D → Deck (d+1)) × B.Bin),
        (∀ c a, bin c = some a → addr c = a ∧ a.1 = productTileName d (oldMid c) ∧
          dist (oldMid c) (g.old (p.layout.src c)) ≤ dist (g.old (p.layout.src c)) (g.old (p.layout.dst c))/2) ∧
        ∀ a, (perm 0 a).1 = productTileName d (g.project a (g.chart a).center) := by
  intro mb bin p perm g hold hchart hproject
  let shape := fun w : Active input active => (L.kind w).val
  let data := parallelData input active L.kind shape L.lift ω
  let r := fun t : B.types => t.val.radius
  have hbins : CanonicalPlacement.bin r B.chart p data = bin :=
    parallel_bin input active L.kind shape L.lift ω r B.chart
  let mid := fun c : p.layout.Edge => match data c with
    | some y => tileProject y.tile y.center
    | none => surfaceMidpoint (g.old (p.layout.src c)) (g.old (p.layout.dst c))
  let reserve : B.types := ⟨B.nonempty.choose,B.nonempty.choose_spec⟩
  let fallback : B.Bin := ⟨reserve,(B.chart reserve).code (reserve.val.center,reserve.val.direction)⟩
  let addr := fun c : p.layout.Edge => (bin c).getD (productTileName d (mid c),fallback)
  refine ⟨mid,addr,?_,?_⟩
  · intro c a ha
    refine ⟨by simp [addr,ha],?_⟩
    have he := congrFun hbins c
    rw [ha] at he
    change (data c).map (CanonicalPlacement.address r B.chart) = some a at he
    cases hd : data c with
    | none => simp [hd] at he
    | some y =>
      have hy : CanonicalPlacement.address r B.chart y = a := Option.some.inj (by simpa [hd] using he)
      subst a
      have hm : mid c = tileProject y.tile y.center := by simp [mid,hd]
      rw [hm]
      refine ⟨(tileProject_address y.tile y.center y.mem).symm,?_⟩
      have hs : tileProject y.tile (endpoint y.center y.direction (r y.kind) true) = g.old (p.layout.src c) := by
        by_cases hc : active c.1 c.2
        · let w : Active input active := ⟨c.1,c.2,hc⟩
          have hey : record (shape w) (L.kind w) (L.lift w) (ω c.1) = y :=
            Option.some.inj (by simpa [data,parallelData,hc,w] using hd)
          subst y
          rw [hold]
          have hproj := projects (shape w) (L.kind w) (L.lift w) (ω c.1) true
          simp only [ite_true] at hproj
          rw [L.src w] at hproj
          exact hproj
        · simp [data,parallelData,hc] at hd
      rw [g.bin_length _ _ ha,hchart,← hs]
      calc
        _ ≤ dist y.center (endpoint y.center y.direction (r y.kind) true) := tileProject_nonexpanding _ _ _
        _ = r y.kind := dist_center_src y.norm y.kind.val.positive.le
        _ = _ := by change r y.kind = 2*r y.kind/2; ring
  · intro a
    rw [hproject,hchart]
    exact (tileProject_address a.1 _ (B.relative a.2.1 a.2.2)).symm

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPreparedMean
section
/-!
# The norm of the sampled bin mean for prepared segment types

Uniform post-translation divides the total active width equally among tiles.
The shortest prepared length then bounds this width by the normalized
charged length. The resulting multiplier is fixed before the cover level,
the fan-in and the sampled motions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Crossing Epoch Cover Cover.Frame Hecke Framed Packing PackMotions Set Filter
open scoped Classical Topology BorderVNP.Epoch.Cube

variable {D : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
variable (B : PreparedBins D S h η) {copies d n : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
variable (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
variable (kind : Active input active → B.types) (b : Active input active → Cube D → gamma 1)

/-- Each tagged relative classifier fiber is either a regular bin of its type
or the empty set when the two public type indices differ. -/
theorem measurable_catalogCode (t : B.types) (u : B.Bin) :
    MeasurableSet ((fun x => (⟨t,(B.chart t).code x⟩ : B.Bin)) ⁻¹' {u}) := by
  rcases u with ⟨u,b⟩
  by_cases he : t = u
  · subst u
    simpa only [Set.preimage,mem_singleton_iff,Sigma.mk.inj_iff,heq_eq_eq,true_and] using (B.regular t b).1
  · have hf : (fun x => (⟨t,(B.chart t).code x⟩ : B.Bin)) ⁻¹' {⟨u,b⟩} = ∅ := by
      ext x
      simp [Sigma.ext_iff,he]
    rw [hf]; exact MeasurableSet.empty

set_option maxHeartbeats 600000 in
/-- The true mean norm bound for the chosen whole-pack sample, directly in terms
of the charged length of the actual measured union of input sites. -/
theorem tag_mean_norm {δ : ℝ} (hδ : 0 < δ) (hmin : ∀ t : B.types, δ ≤ B.length t)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n))
    (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) d n)
    (hl : ∀ w : Active input active, ∀ s : PackSample (lattice 1) elliptic (Cube D) d n,
      dist (sampleMove s (sites w.1 ((input w.1).layout.src w.2.val)))
        (sampleMove s (sites w.1 ((input w.1).layout.dst w.2.val))) = B.length (kind w)) :
    let mb := B.tag (d := d) (n := n) input active kind b
    Real.sqrt (Fintype.card (Cube D → Deck d)) * Real.sqrt (binEnergy (binMean input mb (sampleProb d n))) ≤
      δ⁻¹ * (chargedLength (parallelPacks input).layout (movedOld input ω sites)
        (fun c => (jointBin input mb ω c).isSome) / copies) := by
  intro mb
  have H := sampledBinMean_norm_le_chargedLength (I := Cube D) (B := B.Bin) (depth := d) (n := n) (Q := SurfaceHost (Cube D) d) input active (fun w => speed (kind w).val)
    (fun w x => (⟨kind w,(B.chart (kind w)).code x⟩ : B.Bin))
    (fun w => sourceFrame (kind w).val (b w)) (fun w => movedCarry (kind w).val (b w))
    (fun w => B.measurable_catalogCode (kind w))
    (fun i s v => sampleMove s (sites i v)) ω (fun w => B.length (kind w)) hδ (fun w => hmin (kind w)) hl
  dsimp only [mb,tag,movedOld]
  rw [inv_mul_eq_div]
  exact H

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0256
section


-- SOURCE OAI.Computability.BorderVNP.ShortenPhysicalTree
section
/-!
# Physical adaptive trees and their measured predecessor coordinates

The program at each finite stage acts on the actual K child packs. Its
state can also carry the public relative catalogs, layouts and capacity
proofs needed by the next stage. Reindexing a physical output is allowed
when it preserves its tensor, charged length and midpoint counts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Crossing Cover Epoch Packing PlacedStep
open scoped Classical

universe u

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {A : ℕ → Type u} {B : Fin b → Type} [∀ i, Fintype (B i)]
    {depth : ℕ → ℕ}

variable (e : PaidIdentity K D m)
variable (view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n))

/-- Actual histogram type above an indexed tuple of child states. Specifying
the finite bin instance here also fixes the template used in all saved rows. -/
def StepIndex (i : Fin b) (c : Fin k → A i.val)
    (s : PlacedStep m (B i) (depth (i.val+1)) (fun a => view i.val (c a))) :=
  PlacedStep.Index (B := B i) (P := Port k P i.val) (bits := width bits k i.val)
    (child := fun a => view i.val (c a)) s e

set_option maxHeartbeats 2000000 in
/-- The geometry and public state of an actual combining node. -/
structure Program where
  /-- The chosen physical step at each realized child tuple. -/
  step : ∀ (i : Fin b) (c : Fin k → A i.val), PlacedStep m (B i) (depth (i.val+1)) (fun a => view i.val (c a))
  /-- Save the new physical pack and its public relative information for the next step. -/
  advance : ∀ (i : Fin b) (c : Fin k → A i.val), StepIndex (B := B) e view i c (step i c) → A (i.val+1)
  /-- Storage, including any reindexing, preserves the actual tensor. -/
  tensor : ∀ (i : Fin b) (c : Fin k → A i.val) (q : StepIndex (B := B) e view i c (step i c)) (x : Ports (width bits k (i.val+1))),
    (view (i.val+1) (advance i c q)).pack.tensor x = (PlacedStep.result (child := fun a => view i.val (c a)) (B := B i) (step i c) e q).pack.tensor x
  /-- Storage preserves the charged length. -/
  length : ∀ (i : Fin b) (c : Fin k → A i.val) (q : StepIndex (B := B) e view i c (step i c)), (view (i.val+1) (advance i c q)).length = (PlacedStep.result (child := fun a => view i.val (c a)) (B := B i) (step i c) e q).length
  /-- Storage preserves the concentration of positive-length cable widths by tile. -/
  concentration : ∀ (i : Fin b) (c : Fin k → A i.val) (q : StepIndex (B := B) e view i c (step i c)), (view (i.val+1) (advance i c q)).concentration =
    (PlacedStep.result (child := fun a => view i.val (c a)) (B := B i) (step i c) e q).concentration

namespace Program

variable {e view} (F : Program (B := B) e view)

/-- The actual joint histogram is the index of each chosen successor. -/
noncomputable def system : System k b A where
  choose n hn c := ⟨(F.step ⟨n,hn⟩ c).Index e,inferInstance,F.advance ⟨n,hn⟩ c⟩

/-- Every node in the physical program computes the exact pointwise tensor
identity obtained by sorting intervals and applying the paid crossing. -/
theorem exact : F.system.Exact (fun n a => (view n a).pack) := by
  intro n hn c x
  let i : Fin b := ⟨n,hn⟩
  refine ((F.step i c).tensor_sum e x).trans ?_
  apply Finset.sum_congr _ (fun q _ => (F.tensor i c q x).symm)
  ext q
  constructor <;> intro _ <;> exact Finset.mem_univ _

/-- Every particular input tuple and its adaptive node histories satisfy the
pointwise expansion with all leaf ports retained. -/
theorem tensor_histories (n : ℕ) (hn : n ≤ b) (a : Leaves k (A 0) n) (x : Ports (width bits k n)) :
    (parallelLeaves (fun a => (view 0 a).pack) n a).tensor x =
      ∑ q, (view n ((F.system.layer n).state ((F.system.histories n hn a).term q))).pack.tensor x :=
  F.system.tensor_histories _ F.exact n hn a x

/-- Use the actual state coordinates and predecessor projections of the same
node histories that occur in the exact tensor expansion. -/
noncomputable def batch : Batch k := F.system.batch (fun n a => (view n a).length)
  (fun n a => (view n a).concentration)

/-- Both finite-stage inequalities propagate to the batch of the concrete
node histories. Here the input condition is precisely the measured physical
pair for each public histogram above the listed child states. -/
theorem stageBounds {hk : 0 < k} {r V : ℝ} {C : Fin b → ℝ}
    (rows : ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.step i c).Index e),
      let W := (∑ j, (view i.val (c j)).length) / k
      let X := childMaximum (fun j => view i.val (c j)) hk
      ((F.step i c).result e q).length / k ≤ r*W + C i * (Real.sqrt k)⁻¹ * X + C i * V ∧
      ((F.step i c).result e q).concentration / k ≤ C i * (W + (Real.sqrt k)⁻¹ * X)) :
    F.batch.StageBounds hk r V C := by
  intro i z
  let c := fun j => (F.system.layer i.val).state (z.1 j)
  let q : (F.step i c).Index e := z.2.2
  change (view (i.val+1) (F.advance i c q)).length / k ≤ _ ∧
    (view (i.val+1) (F.advance i c q)).concentration / k ≤ _
  rw [F.length i c q,F.concentration i c q]
  exact rows i c q

end Program
end Shortening.Adaptive

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPhysicalClosed
section
/-!
# Direct physical storage of every prepared histogram

When a finite pattern is preserved by every measured output, the placed
pack itself is the successor state. Its full layout and every local table
are retained definitionally. This supplies the direct program used when
replaying the public interval choices on arbitrary coefficient tables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive.Program

open Crossing

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}

/-- Subtype state of actual placed packs whose relative and resource
invariants have been established at this stage. -/
abbrev Prepared (good : ∀ n, PlacedPack D (Port k P n) (width bits k n) K I (depth n) → Prop)
    (n : ℕ) := {p // good n p}

/-- Build the physical program from the closure of the chosen stage
preparations under actual histogram successors. There is no reindexing
in this constructor. -/
noncomputable def ofClosed (e : PaidIdentity K D m)
    (good : ∀ n, PlacedPack D (Port k P n) (width bits k n) K I (depth n) → Prop)
    (step : ∀ (i : Fin b) (c : Fin k → Prepared good i.val),
      PlacedStep m (B i) (depth (i.val+1)) (fun j => (c j).val))
    (closed : ∀ (i : Fin b) (c : Fin k → Prepared good i.val) (q : (step i c).Index e),
      good (i.val+1) ((step i c).result e q)) :
    Program (B := B) e (fun n (p : Prepared good n) => p.val) where
  step := step
  advance i c q := ⟨(step i c).result e q,closed i c q⟩
  tensor _ _ _ _ := rfl
  length _ _ _ := rfl
  concentration _ _ _ := rfl

end Shortening.Adaptive.Program

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPhysicalEpoch
section
/-!
# Quantitative contraction on the actual physical histories of one epoch

The fixed crossing determines the saving and wire scale. The number of
rounds is chosen next. Each round may use its own relative bins, minimum
length and motion list. Only after these data are fixed are the site weight
and the fan-in chosen. Every attained public histogram over a given tuple
of original leaves satisfies the bound with the maximum cost of that tuple.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Crossing Cover Filter Topology PlacedStep
open scoped Classical

universe u

variable {I P : Type} [Fintype I] {D m : ℕ} [NeZero D] {K : Type*} [Field K]

/-- The normalized length and concentration of every actual adaptive history.
The initial coefficients L and A are independent of the number of rounds.
The measurements are on the chosen input motions, before any matching or
profile expansion, and the bound is on the installed output networks. -/
theorem exists_physical_epoch (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ h : ℝ, 0 < h ∧ ∀ (L A : ℝ), 0 ≤ L → 0 ≤ A → ∃ b : ℕ, 0 < b ∧
    ∀ (B : Fin b → Type) [∀ i, Fintype (B i)] (u v : Fin b → ℝ) (Cin Cout : ℝ),
    (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) → 0 ≤ Cin → 0 ≤ Cout →
    ∃ weight : ℝ, 0 < weight ∧ ∃ E : ℝ, 0 < E ∧ ∀ᶠ k : ℕ in atTop, ∃ hk : 0 < k,
    ∀ {P : Type} {bits : P → ℕ} {states : ℕ → Type u} (depth : ℕ → ℕ)
      (view : ∀ n, states n → PlacedPack D (Port k P n) (width bits k n) K I (depth n))
      (F : Program (B := B) e view) (M V : ℝ), 0 ≤ M → 0 ≤ V →
      (∀ i : Fin b, (Fintype.card (I → Deck (depth (i.val+1)+1)) : ℝ) ≤ V) →
      (∀ i c, Nonempty (Measurements (F.step i c) hk h ν (u i) (v i))) →
      ∀ a : Leaves k (states 0) b,
      allLeaves (fun z => (view 0 z).length ≤ M * L ∧ (view 0 z).concentration ≤ M * (Cin/weight)) b a →
      ∀ q : (F.system.histories b le_rfl a).Index,
        let p := view b ((F.system.layer b).state ((F.system.histories b le_rfl a).term q))
        (A*p.length + weight*Cout*p.concentration) / (k : ℝ)^b ≤ M/2 + E*V := by
  obtain ⟨ν,hν,h,hh,calibrate⟩ := measured_rows (I := I) e hm
  refine ⟨ν,hν,h,hh,?_⟩
  intro L A hL hA
  obtain ⟨b,hb,bound⟩ := exists_epoch_of_stage_bounds hν hL hA
  refine ⟨b,hb,?_⟩
  intro B _ u v Cin Cout hu hv hin hout
  choose C hC rows using fun i : Fin b => calibrate (B i) (u i) (v i) (hu i) (hv i)
  obtain ⟨weight,hw,E,hE,late⟩ := bound C Cin Cout hC hin hout
  refine ⟨weight,hw,E,hE,?_⟩
  filter_upwards [late] with k atK
  obtain ⟨hk,atK⟩ := atK
  refine ⟨hk,?_⟩
  intro P bits states depth view F M V hM hV htiles measure a ha q
  let W := fun n x => (view n x).length
  let X := fun n x => (view n x).concentration
  let test := fun z : states 0 => W 0 z ≤ M*L ∧ X 0 z ≤ M*(Cin/weight)
  let T := F.system.batchFrom W X test
  have stage := F.stageBounds (hk := hk) (C := C) (V := V)
    (r := max 0 (1-(ν/2)/2)) (fun i c q => rows i hk (fun j => view i.val (c j))
      (F.step i c) (measure i c).some V (htiles i) q)
  have restricted := F.system.stageBounds_batchFrom W X test stage
  let t := (F.system.histories b le_rfl a).term q
  let node : T.Packs b := ⟨t,F.system.fromInputs_histories test b le_rfl a ha q⟩
  exact atK T M V hM hV (fun j _ z => (view j ((F.system.layer j).state z.val)).nonneg)
    restricted (fun z => z.property) node

end Shortening.Adaptive

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenStageSchedule
section
/-!
# Preparing a finite chain of catalogs and choosing all quotient levels

The data of the next stage may depend on the current finite relative
catalog. The entire chain is fixed before the fan-in and initial packs.
Each chosen Hecke word length causes a drop of twice that length, including
the final motion back to sites. A single lower threshold on the initial
level guarantees every individual stage threshold and bounds all intermediate
product tile counts by the original count.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Cover Finset
open scoped Classical

universe u v

/-- Successive relative catalogs and the fixed preparation selected at
each of the finitely many rounds. -/
structure PreparedPath (b : ℕ) {S : Type u} (Step : S → Type v) (advance : ∀ s, Step s → S) where
  /-- The catalog at the input of each stage and at the final output. -/
  catalog : ℕ → S
  /-- The single fixed preparation for every attained branch at this stage. -/
  pattern : ∀ i : Fin b, Step (catalog i.val)
  /-- The successor catalog is exactly the one prepared by this step. -/
  next : ∀ i : Fin b, catalog (i.val+1) = advance (catalog i.val) (pattern i)

/-- Independent per-catalog existence selects a whole finite path before
any of the actual packs, levels, or profile choices are supplied. -/
theorem exists_prepared_path {S : Type u} (Step : S → Type v) (advance : ∀ s, Step s → S)
    (prepare : ∀ s, Nonempty (Step s)) (b : ℕ) (initial : S) :
    ∃ path : PreparedPath b Step advance, path.catalog 0 = initial := by
  let select := fun s => (prepare s).some
  let catalog (n : ℕ) : S := Nat.rec initial (fun _ s => advance s (select s)) n
  exact ⟨⟨catalog,fun i => select (catalog i.val),fun _ => rfl⟩,rfl⟩

namespace Levels

variable {b : ℕ} (word : Fin b → ℕ)

/-- Remaining intermediate cover drop at the input of stage j. -/
def remaining (j : ℕ) : ℕ := ∑ i : Fin b, if j ≤ i.val then 2*word i else 0

/-- Passing one prepared stage removes exactly its chosen twice-word-length drop. -/
theorem remaining_step (i : Fin b) : remaining word i.val = remaining word (i.val+1) + 2*word i := by
  unfold remaining
  calc
    _ = ∑ j : Fin b, ((if i.val+1 ≤ j.val then 2*word j else 0) + (if i = j then 2*word i else 0)) := by
      apply sum_congr rfl
      intro j _
      by_cases hij : i = j
      · subst j; simp
      · have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
        by_cases h : i.val ≤ j.val
        · simp [h,hij,show i.val+1 ≤ j.val by omega]
        · simp [h,hij,show ¬ i.val+1 ≤ j.val by omega]
    _ = _ := by rw [sum_add_distrib]; simp

/-- Intermediate depth indexed by the final rounded depth and the last
motion's word length. Surface packs use the quotient at one plus this depth. -/
def level (terminal last j : ℕ) : ℕ := terminal + 2*last + remaining word j

/-- Exact depth difference in the index used by PlacedPack. -/
theorem step_depth (terminal last : ℕ) (i : Fin b) :
    level word terminal last i.val = level word terminal last (i.val+1) + 2*word i := by
  unfold level
  rw [remaining_step]
  omega

/-- The exact input-output quotient equation for each finite stage. -/
theorem step (terminal last : ℕ) (i : Fin b) :
    level word terminal last i.val + 1 = (level word terminal last (i.val+1) + 1) + 2*word i := by
  unfold level
  rw [remaining_step]
  omega

/-- After all intermediate stages, precisely the final rounding drop remains. -/
theorem finish (terminal last : ℕ) : level word terminal last b = terminal + 2*last := by
  simp [level,remaining,show ∀ i : Fin b, ¬ b ≤ i.val from fun i => Nat.not_le.mpr i.isLt]

/-- Total drop, fixed by the preparation and including the final site motion. -/
def totalDrop (last : ℕ) : ℕ := 2*last + ∑ i, 2*word i

/-- At the initial pack the scheduled depth is the final depth plus the entire drop. -/
theorem start (terminal last : ℕ) : level word terminal last 0 = terminal + totalDrop word last := by
  simp [level,totalDrop,remaining,Nat.add_assoc]

/-- Every output level is at least the final rounded level. -/
theorem terminal_le (terminal last j : ℕ) : terminal ≤ level word terminal last j := by
  unfold level; omega

/-- Every intermediate level is at most the starting level. -/
theorem le_start (terminal last j : ℕ) : level word terminal last j ≤ level word terminal last 0 := by
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro i _
  simp only [Nat.zero_le,ite_true]
  split_ifs <;> omega

/-- The product quotient at each output level is a surjective image of the
starting one, so the same V controls the additive tile loss everywhere. -/
theorem tiles_le_start (I : Type*) [Fintype I] (terminal last j : ℕ) :
    Fintype.card (I → Deck (level word terminal last j + 1)) ≤
      Fintype.card (I → Deck (level word terminal last 0 + 1)) := by
  let hl := Nat.succ_le_succ (le_start word terminal last j)
  let f := fun (x : I → Deck (level word terminal last 0 + 1)) i => deckReduction hl (x i)
  exact Fintype.card_le_of_surjective f (Function.Surjective.piMap (fun _ => deckReduction_surjective hl))

/-- Given the starting level, one explicit threshold enforces all the chosen
output-depth floors and the final rounding floor at once. -/
theorem of_start (last lastFloor : ℕ) (floor : Fin b → ℕ) {high : ℕ}
    (hhigh : totalDrop word last + (lastFloor + ∑ i, floor i) ≤ high) :
    let terminal := high - totalDrop word last
    level word terminal last 0 = high ∧ lastFloor ≤ terminal ∧
    ∀ i : Fin b, floor i ≤ level word terminal last (i.val+1) := by
  intro terminal
  have hl : lastFloor + ∑ i, floor i ≤ terminal := by dsimp [terminal]; omega
  refine ⟨by rw [start]; dsimp [terminal]; omega,by omega,?_⟩
  intro i
  have hi : floor i ≤ ∑ i, floor i := single_le_sum (f := floor) (fun i _ => Nat.zero_le _) (mem_univ _)
  exact (show floor i ≤ terminal by omega).trans (terminal_le word _ _ _)

end Levels
end Shortening.Adaptive

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicScheduleLevels
section
/-!
# Congruence levels for every executed public histogram

An epoch's input depth is the preceding epoch's terminal depth. Within that
epoch the prepared word lengths determine each intermediate level, including
the two-word descent used by the executable segment and seed lookup.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open Adaptive Cover Packing TeamScales Filter
open scoped Classical

variable {rounds : ℕ} (word : Fin rounds → ℕ) (last : ℕ)

/-- Depth of the rounded site table after the indicated epoch. -/
def terminalDepth (start epoch : ℕ) :=
  start - Levels.totalDrop word last * (epoch+1)

/-- Congruence level of the seed directory at one combining node. -/
def seedDepth (start epoch : ℕ) (j : Fin rounds) :=
  Levels.level word (terminalDepth word last start epoch) last (j.val+1)+1

/-- At the actual rounded initial depth, all seed levels fit the initial
quotient. Every executed node has a positive auxiliary depth, satisfies its
fixed decoding cutoff, and uses the high input prescribed by the stage path. -/
theorem eventually_schedule_levels (I : Type*) [Fintype I] [Nonempty I] (cut : ℕ)
    {τ α : ℝ} (hτ : 0 ≤ τ)
    (hg : τ*Real.logb 2 ((CoverScale.factor I : ℝ)^Levels.totalDrop word last) ≤ α/10)
    (hα : α/10 < 9/10) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      let start := CoverScale.initialDepth I r n
      (∀ t j, seedDepth word last start t j ≤ start+1) ∧
      ∀ t < epochs τ n, ∀ j : Fin rounds,
        ∃ d : ℕ, 1 ≤ d ∧ d+2*word j = seedDepth word last start t j ∧
          cut ≤ d+2*word j+2*word j ∧
          d+2*word j+2*word j = Levels.level word (terminalDepth word last start t) last j.val+1 := by
  let loss := Levels.totalDrop word last
  let bound := max loss (cut+2*Finset.univ.sup word)
  filter_upwards [CoverScale.eventually_depths I loss bound hτ hg hα] with n depth
  intro r hr start
  obtain ⟨hfloor,hstart,_,_,_⟩ := depth r hr
  change bound+1 ≤ start-loss*epochs τ n at hfloor
  change (start-loss*epochs τ n)+loss*epochs τ n = start at hstart
  have hls : loss ≤ start := (le_max_left _ _ : loss ≤ bound).trans (by omega)
  constructor
  · intro t j
    have once : loss ≤ loss*(t+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos t)
    have boundHigh : terminalDepth word last start t+loss ≤ start := by
      change start-loss*(t+1)+loss ≤ start
      omega
    have atStart := Levels.le_start word (terminalDepth word last start t) last (j.val+1)
    rw [Levels.start] at atStart
    exact Nat.succ_le_succ (atStart.trans boundHigh)
  · intro t ht j
    have used := Nat.mul_le_mul_left loss (show t+1 ≤ epochs τ n by omega)
    have terminal : bound+1 ≤ terminalDepth word last start t := by
      change bound+1 ≤ start-loss*(t+1)
      omega
    have wordCap := Finset.le_sup (f := word) (Finset.mem_univ j)
    have floorCap : cut+2*word j ≤ bound :=
      (Nat.add_le_add_left (Nat.mul_le_mul_left 2 wordCap) cut).trans (le_max_right _ _)
    have low := Levels.terminal_le word (terminalDepth word last start t) last (j.val+1)
    have step := Levels.step word (terminalDepth word last start t) last j
    let s := seedDepth word last start t j
    change _ = s+2*word j at step
    have good : cut+2*word j+1 ≤ s := by
      change _ ≤ Levels.level word (terminalDepth word last start t) last (j.val+1)+1
      omega
    exact ⟨s-2*word j,by omega,by omega,by omega,by omega⟩

end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTaggedHistoryStorage
section
/-! # Saving tagged tables at adaptive shortening nodes

The public placement can renumber the occupied cable rows before the next
round reads them. The map on assignments records the actual bits at those
rows. It therefore transports arbitrary local tables, including both the
gadget counters and the selected unary power bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening Packing
open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ}

/-- An actual renumbering of a layout. Vacant slots may be present in the
saved array, provided a word assignment on the saved rows is uniquely
determined by its bits on the occupied rows. -/
structure Storage (N M : Network D P bits) where
  /-- The physical host address of every original site. -/
  site : N.Site ≃ M.Site
  /-- The occupied saved row for every original cable. -/
  edge : N.Edge ↪ M.Edge
  src : ∀ e, M.src (edge e) = site (N.src e)
  dst : ∀ e, M.dst (edge e) = site (N.dst e)
  width : ∀ e, M.width (edge e) = N.width e
  attach : ∀ p, M.attach p = site (N.attach p)
  position : ∀ v, M.position (site v) = N.position v
  /-- The complete original cable words determined by the saved rows. -/
  assignment : M.Assignment ≃ N.Assignment
  bit : ∀ (a : M.Assignment) e j, assignment a e j = a (edge e) (Fin.cast (width e).symm j)

namespace Storage

variable {N M L : Network D P bits}

/-- A node that retains the just-computed pack at its original addresses. -/
def id (N : Network D P bits) : Storage N N where
  site := Equiv.refl _
  edge := Function.Embedding.refl _
  src _ := rfl
  dst _ := rfl
  width _ := rfl
  attach _ := rfl
  position _ := rfl
  assignment := Equiv.refl _
  bit _ _ _ := rfl

/-- A bijective renumbering of the physical vertices and edges. The
assignment equivalence is derived from the cable permutation and widths. -/
def renumber (vertices : N.Site ≃ M.Site) (cables : N.Edge ≃ M.Edge)
    (source : ∀ e, M.src (cables e) = vertices (N.src e))
    (target : ∀ e, M.dst (cables e) = vertices (N.dst e))
    (width : ∀ e, M.width (cables e) = N.width e)
    (ports : ∀ p, M.attach p = vertices (N.attach p))
    (placed : ∀ v, M.position (vertices v) = N.position v) : Storage N M where
  site := vertices
  edge := cables.toEmbedding
  src := source
  dst := target
  width := width
  attach := ports
  position := placed
  assignment := (Equiv.piCongrLeft (fun e => Fin (M.width e) → Bool) cables).symm.trans
    (Equiv.piCongrRight fun e => (finCongr (width e)).arrowCongr (Equiv.refl Bool))
  bit _ _ _ := rfl

/-- Two successive renumberings compose on sites, physical cable addresses,
and the binary words read there. -/
def trans (s : Storage N M) (t : Storage M L) : Storage N L where
  site := s.site.trans t.site
  edge := s.edge.trans t.edge
  src e := (t.src _).trans (congrArg t.site (s.src e))
  dst e := (t.dst _).trans (congrArg t.site (s.dst e))
  width e := (t.width _).trans (s.width e)
  attach p := (t.attach p).trans (congrArg t.site (s.attach p))
  position v := (t.position _).trans (s.position v)
  assignment := t.assignment.trans s.assignment
  bit a e j := (s.bit _ e j).trans (t.bit a _ _)

/-- Save real cables in designated public rows, with zero-width dummy loops
in any remaining slots. -/
noncomputable def rows (N : Network D P bits) {r : ℕ}
    (number : N.Edge ↪ Fin r) (dummy : Fin r → N.Site) :
    Storage N (Names.layout N number dummy) where
  site := Equiv.refl _
  edge := ⟨Names.slot N number, fun {e f} h => number.injective (Fin.ext <|
    (Names.cableName_slot N number dummy e).symm.trans <|
      (congrArg (SeedIntervals.cableName (Names.layout N number dummy)) h).trans
        (Names.cableName_slot N number dummy f))⟩
  src := Names.src_slot N number dummy
  dst := Names.dst_slot N number dummy
  width := Names.width_slot N number dummy
  attach _ := rfl
  position _ := rfl
  assignment := Names.assignmentEquiv N number dummy
  bit _ _ _ := rfl

/-- The actual dense presentation ordered by its stable public row numbers. -/
noncomputable def dense (N : Network D P bits) {r : ℕ} (number : N.Edge ↪ Fin r) :
    Storage N (Names.denseLayout N number) :=
  rows N (Names.denseRank N number).toEmbedding (fun i => N.src ((Names.denseRank N number).symm i))

/-- A dense save uses exactly the allocator's occupied edge address. -/
theorem dense_edge (N : Network D P bits) {r : ℕ} (number : N.Edge ↪ Fin r) (e : N.Edge) :
    (dense N number).edge e = Names.denseSlot N number e := rfl

variable (s : Storage N M)

/-- Relabel each local incidence by the actual stored edge. Both endpoints
continue to read the same bit position. -/
def tables {R : Type*} (T : N.Tables R) : M.Tables R := fun v z x =>
  T (s.site.symm v)
    (fun e j => z ⟨s.edge e.val, e.property.imp
      (fun h => (s.src e.val).trans ((congrArg s.site h).trans (s.site.apply_symm_apply v)))
      (fun h => (s.dst e.val).trans ((congrArg s.site h).trans (s.site.apply_symm_apply v)))⟩
      (Fin.cast (s.width e.val).symm j))
    (fun p => x ⟨p.val, (s.attach p.val).trans
      ((congrArg s.site p.property).trans (s.site.apply_symm_apply v))⟩)

/-- The generic local transport is the packed row reader used by the
physical layout. -/
theorem tables_rows {R : Type*} (N : Network D P bits) {r : ℕ}
    (number : N.Edge ↪ Fin r) (dummy : Fin r → N.Site) (T : N.Tables R) :
    (rows N number dummy).tables T = Names.tables N number dummy T := rfl

/-- Pointwise interpretation commutes with renumbering, for arbitrary local
entries and any interpretation function. -/
theorem tables_map {R S : Type*} (f : R → S) (T : N.Tables R) :
    s.tables (fun v z x => f (T v z x)) = fun v z x => f (s.tables T v z x) := rfl

/-- Restricting a complete stored assignment reads the original site on
the corresponding old assignment. -/
theorem read {R : Type*} (T : N.Tables R) (a : M.Assignment) (x : Ports bits) (v : M.Site) :
    M.read (s.tables T) a x v = N.read T (s.assignment a) x (s.site.symm v) := by
  unfold Network.read tables
  congr 1
  funext e j
  exact (s.bit a e.val j).symm

/-- Tensor preservation for *every* family of local tables, with the same
external ports and the exact finite sum over cable words. -/
theorem value {R : Type*} [CommSemiring R] (T : N.Tables R) (x : Ports bits) :
    M.value (s.tables T) x = N.value T x := by
  unfold Network.value
  refine Fintype.sum_equiv s.assignment _ _ fun a => ?_
  exact Fintype.prod_equiv s.site.symm _ _ fun v => s.read T a x v

/-- Reading a stored power bit uses the renumbered host of that same
original unary factor. -/
def words {Team Param Gadget : Type*} [Fintype Team] [Fintype Param] {b : ℕ}
    {tags : N.Tables (Entry Param Gadget)} (w : PowerWords Team Param Gadget b N tags) :
    PowerWords Team Param Gadget b M (s.tables tags) where
  site i := s.site (w.site i)
  selected := s.tables w.selected
  located v _ _ i h := (congrArg s.site (w.located (s.site.symm v) _ _ i h)).trans
    (s.site.apply_symm_apply v)
  exact v _ _ := w.exact (s.site.symm v) _ _

/-- Renumbering the stored integer tags commutes with polynomial contraction
for all gadget values, including vanishing values. -/
theorem interpret_tensor {Param Gadget E : Type*} [Field E]
    (values : Gadget → E) (tags : N.Tables (Entry Param Gadget)) (x : Ports bits) :
    (interpretPack values ⟨M,s.tables tags⟩).tensor x = (interpretPack values ⟨N,tags⟩).tensor x :=
  s.value (fun v z p => interpret values (tags v z p)) x

section TrackedStorage

variable {P : Type} {bits : P → ℕ} {N M : Network D P bits} (s : Storage N M)
    {Team Param Gadget : Type*} [Fintype Team] [Fintype Param] {b : ℕ}

/-- Store the conditioned factors and the original unary positions together
on precisely the same saved layout. -/
def tracked (t : Tracked Team Param Gadget b N) : Tracked Team Param Gadget b M :=
  ⟨s.tables t.tags, s.words t.words⟩

/-- Every interpretation of a stored conditioned pack gives the original
contraction for each exterior bit assignment. -/
theorem tracked_tensor {E : Type*} [CommSemiring E] (t : Tracked Team Param Gadget b N)
    (values : Gadget → E) (x : Ports bits) :
    ((s.tracked t).valued values).tensor x = (t.valued values).tensor x :=
  s.value (fun v z p => interpret values (t.tags v z p)) x

end TrackedStorage
end Storage

universe u

open Shortening.Adaptive

variable {m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {A : ℕ → Type u} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}

/-- The explicit saved layout at every attained step of this adaptive program. -/
abbrev ProgramStorage (F : Adaptive.Program (B := B) e view) :=
  ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.step i c).Index e),
    Storage ((F.step i c).result e q).pack.layout (view (i.val+1) (F.advance i c q)).pack.layout

/-- Storing the direct result of every step needs only equality of the
physical layouts. All table and word preservation then follows from the
identity address map. -/
noncomputable def ProgramStorage.ofLayoutEq (F : Adaptive.Program (B := B) e view)
    (direct : ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.step i c).Index e),
      ((F.step i c).result e q).pack.layout = (view (i.val+1) (F.advance i c q)).pack.layout) :
    ProgramStorage F :=
  fun i c q => (direct i c q) ▸ Storage.id _

/-- The concrete closed geometric recursion stores each newly sewn pack
itself, hence transports every tag and every power bit by the identity. -/
noncomputable def ProgramStorage.ofClosed (e : PaidIdentity K D m)
    (good : ∀ n, PlacedPack D (Port k P n) (width bits k n) K I (depth n) → Prop)
    (step : ∀ (i : Fin b) (c : Fin k → Adaptive.Program.Prepared good i.val),
      PlacedStep m (B i) (depth (i.val+1)) (fun j => (c j).val))
    (closed : ∀ (i : Fin b) (c : Fin k → Adaptive.Program.Prepared good i.val)
      (q : (step i c).Index e), good (i.val+1) ((step i c).result e q)) :
    ProgramStorage (Adaptive.Program.ofClosed e good step closed) :=
  fun _ _ _ => Storage.id _

/-- Store a node by its dense live row order. The witness uses the actual
sparse cable numbers chosen at that node and only requires identifying the
resulting layout with the successor's physical layout. -/
noncomputable def ProgramStorage.ofDense (F : Adaptive.Program (B := B) e view)
    (size : ∀ (i : Fin b) (c : Fin k → A i.val), (F.step i c).Index e → ℕ)
    (number : ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.step i c).Index e),
      ((F.step i c).result e q).pack.layout.Edge ↪ Fin (size i c q))
    (saved : ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.step i c).Index e),
      Names.denseLayout ((F.step i c).result e q).pack.layout (number i c q) =
        (view (i.val+1) (F.advance i c q)).pack.layout) : ProgramStorage F :=
  fun i c q => (saved i c q) ▸ Storage.dense _ (number i c q)

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTaggedHistory
section
/-!
# Replaying a fixed physical adaptive history on independently conditioned leaves

The public system selects a joint profile from the child layouts. The private
leaf assignments and the power-word data change the table at each node only.
All sums below use the very same dependent histogram indices as the physical
program, including branches whose interpreted contribution happens to vanish.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Replay

open Crossing Shortening Adaptive Packing PlacedStep
open scoped BigOperators Classical

universe u

variable {k steps exp D m : ℕ} [NeZero D] {I P Team Param Gadget E : Type}
    [Fintype I] [Fintype Team] [Fintype Param] [Field E]
    {bits : P → ℕ} {A : ℕ → Type u} {B : Fin steps → Type} [∀ i, Fintype (B i)]
    {depth : ℕ → ℕ} {e : PaidIdentity E D m}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) E I (depth n)}

/-- The batch type of a node consists of the child index followed by its
previous batch type. Its enumeration matches the real parallel composition. -/
@[instance_reducible] def batchFinite (k : ℕ) (T : Type) [Fintype T] : (n : ℕ) → Fintype (Port k T n)
  | 0 => inferInstanceAs (Fintype T)
  | n+1 =>
    letI : Fintype (Port k T n) := batchFinite k T n
    inferInstanceAs (Fintype (Fin k × Port k T n))

/-- Row-major enumeration of the original batches after these packing stages. -/
local instance {n : ℕ} : Fintype (Port k Team n) := batchFinite k Team n

/-- Give each physical leaf its own fine private table, even when its public
layout and scalar field state coincide with those of another leaf. -/
def Inputs (leaf : A 0 → Network D P bits) (Team Param Gadget : Type)
    [Fintype Team] [Fintype Param] (exp : ℕ) :
    (n : ℕ) → Leaves k (A 0) n → Type
  | 0, a => Tracked Team Param Gadget exp (leaf a)
  | n+1, a => (i : Fin k) → Inputs leaf Team Param Gadget exp n (a i)

/-- Product of all conditioned original leaf tensors. -/
noncomputable def inputValue (leaf : A 0 → Network D P bits) (values : Gadget → E) :
    (n : ℕ) → (a : Leaves k (A 0) n) → Inputs leaf Team Param Gadget exp n a →
      Ports (width bits k n) → MvPolynomial Param E
  | 0, _, t, x => (t.valued values).tensor x
  | n+1, a, t, x => ∏ i, inputValue leaf values n (a i) (t i) (fun p => x (i,p))

variable (F : Adaptive.Program (B := B) e view) (save : ProgramStorage F) (pos : e.Entry → Gadget)

/-- Public state at the end of the given attained profile history. -/
noncomputable def state (n : ℕ) (hn : n ≤ steps) (a : Leaves k (A 0) n)
    (q : (F.system.histories n hn a).Index) : A n :=
  (F.system.layer n).state ((F.system.histories n hn a).term q)

set_option maxHeartbeats 1500000 in
/-- The tagged tables on the actual stored layout at the end of that history. -/
noncomputable def replay :
    (n : ℕ) → (hn : n ≤ steps) → (a : Leaves k (A 0) n) →
      Inputs (fun a => (view 0 a).pack.layout) Team Param Gadget exp n a →
      (q : (F.system.histories n hn a).Index) →
      Tracked (Port k Team n) Param Gadget exp (view n (state F n hn a q)).pack.layout
  | 0, _, _, t, _ => t
  | n+1, hn, a, t, q => by
    let hj : n < steps := Nat.lt_of_succ_le hn
    let i : Fin steps := ⟨n,hj⟩
    let c := fun j : Fin k => state F n hj.le (a j) (q.1 j)
    let input := fun j : Fin k => replay n hj.le (a j) (t j) (q.1 j)
    exact (save i c q.2).tracked (Tracked.output e pos (F.step i c) input q.2)

set_option maxHeartbeats 1800000 in
/-- The original product is the sum over the very same attained public
histories. Private fine assignments on different leaves remain distinct. -/
theorem sum_replay (values : Gadget → E) (lookup : ∀ i, values (pos i) = e.entry i)
    (n : ℕ) (hn : n ≤ steps) (a : Leaves k (A 0) n)
    (t : Inputs (fun a => (view 0 a).pack.layout) Team Param Gadget exp n a)
    (x : Ports (width bits k n)) :
    inputValue (fun a => (view 0 a).pack.layout) values n a t x =
      ∑ q, ((replay F save pos n hn a t q).valued values).tensor x := by
  induction n with
  | zero =>
    exact (Fintype.sum_unique (fun _ : PUnit => (t.valued values).tensor x)).symm
  | succ n ih =>
    let hj : n < steps := Nat.lt_of_succ_le hn
    let i : Fin steps := ⟨n,hj⟩
    let H := fun j : Fin k => F.system.histories n hj.le (a j)
    let childState := fun j (q : (H j).Index) => state F n hj.le (a j) q
    let childTag := fun j (q : (H j).Index) => replay F save pos n hj.le (a j) (t j) q
    change (∏ j, inputValue _ values n (a j) (t j) (fun p => x (j,p))) = _
    trans ∏ j : Fin k, ∑ h : (H j).Index, ((childTag j h).valued values).tensor (fun p => x (j,p))
    · apply Finset.prod_congr rfl
      intro j _
      exact ih hj.le (a j) (t j) (fun p => x (j,p))
    rw [Fintype.prod_sum]
    change _ = ∑ y : Σ c : ∀ j, (H j).Index, (F.step i (fun j => childState j (c j))).Index e,
      ((replay F save pos (n+1) hn a t y).valued values).tensor x
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro c _
    let child := fun j : Fin k => childState j (c j)
    let tags := fun j : Fin k => childTag j (c j)
    refine (Tracked.sum_output e pos (F.step i child) tags values lookup x).trans ?_
    apply Finset.sum_congr _ (fun q _ => (Storage.tracked_tensor (save i child q)
      (Tracked.output e pos (F.step i child) tags q) values x).symm)
    exact congrArg (@Fintype.elems ((F.step i child).Index e)) (Subsingleton.elim _ _)

end Diagonal.CellEntries.Replay

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPayloadBound
section
/-! # Scalar occurrence counts carried by the physical box records -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Packing
open scoped BigOperators Classical

variable {D : ℕ} {P Param Gadget : Type*} {bits : P → ℕ} {N M : Network D P bits}

/-- The physical expanded payload at this box accounts for every scalar
occurrence at any assignment of its local wires and external inputs. -/
def PayloadBound (tags : N.Tables (Entry Param Gadget)) (payload : N.Site → ℕ) : Prop :=
  ∀ v z x g, (counters (tags v z x)).2 g ≤ payload v

/-- Moving a box and its payload through the same actual storage bijection
preserves the occurrence bound for all local choices. -/
theorem PayloadBound.stored {tags : N.Tables (Entry Param Gadget)} {payload : N.Site → ℕ}
    (h : PayloadBound tags payload) (save : Storage N M) :
    PayloadBound (save.tables tags) (payload ∘ save.site.symm) := fun v _ _ g => h (save.site.symm v) _ _ g

/-- A tag table with no scalar entries fits the zero initial scalar payload. -/
theorem PayloadBound.of_zero (tags : N.Tables (Entry Param Gadget))
    (h : ∀ v z x, (counters (tags v z x)).2 = 0) : PayloadBound tags (fun _ => 0) := by
  intro v z x g
  rw [h]
  rfl

namespace PowerWords

variable {b : ℕ} {Team Extra : Type*} [Fintype Team] [Fintype Param] [Fintype Extra]
    {tags : N.Tables (Entry Param Gadget)} (words : PowerWords Team Param Gadget b N tags)
    (edges : PowerSites.LocalEdges N) (ports : PowerSites.LocalPorts N) (extra : Extra → Entry Param Gadget)
    (owner : N.Site ⊕ Extra → Team)

/-- Summing the owners' scalar subtotals counts every host box and each
additional cube site once, for any selector-dependent assignment of owners. -/
theorem counts_le_payload {payload : N.Site → ℕ} (h : PayloadBound tags payload)
    (single : ∀ i g, (counters (extra i)).2 g ≤ 1) (g : Gadget) :
    (∑ t, (words.localTally edges ports extra owner).counts t g) ≤
      (∑ v, payload v) + Fintype.card Extra := by
  let val := fun i : N.Site ⊕ Extra =>
    (counters (i.elim (fun v => tags v (edges v) (ports v)) extra)).2 g
  change (∑ t, ∑ i : {i : N.Site ⊕ Extra // owner i = t}, val i.val) ≤ _
  rw [Fintype.sum_fiberwise owner val,Fintype.sum_sum_type]
  apply Nat.add_le_add
  · exact Finset.sum_le_sum fun v _ => h v _ _ g
  · change (∑ i : Extra, (counters (extra i)).2 g) ≤ Fintype.card Extra
    calc
      _ ≤ ∑ _ : Extra, (1 : ℕ) := Finset.sum_le_sum fun i _ => single i g
      _ = _ := by simp

end PowerWords
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPublicReplay
section
/-! # Tagged replay of a prescribed public history

A tagged transition uses the profile index already chosen by the public
system. Its sum may be evaluated over a different field from the one that
was used to choose the layout. In particular, dense ordering of the incoming
cables can be incorporated into the transition itself.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Replay

open Crossing Shortening Adaptive Packing
open scoped BigOperators Classical

universe u

variable {k steps exp D : ℕ} {P Team Param Gadget E : Type}
    [Fintype Team] [Fintype Param] [Field E] {bits : P → ℕ}
    {A : ℕ → Type u} (S : System k steps A)
    (net : ∀ n, A n → Network D (Port k P n) (width bits k n))

/-- Enumerate the ordered batch of original team positions at this stage. -/
local instance publicReplayPortFinite {n : ℕ} : Fintype (Port k Team n) := batchFinite k Team n

/-- A transition on conditioned entries and power words over the chosen
public system. The result is stored on its actual successor layout. -/
def PublicTransition (Team Param Gadget : Type) [Fintype Team] [Fintype Param] (exp : ℕ) :=
  ∀ (n : ℕ) (hn : n < steps) (c : Fin k → A n),
    (∀ i, Tracked (Port k Team n) Param Gadget exp (net n (c i))) →
    (q : (S.choose n hn c).Index) →
      Tracked (Port k Team (n+1)) Param Gadget exp (net (n+1) ((S.choose n hn c).term q))

variable (move : PublicTransition S net Team Param Gadget exp)

/-- Tag the stored output using the original dependent sequence of public
profiles. Each leaf can have independently chosen private entries. -/
noncomputable def publicReplay :
    (n : ℕ) → (hn : n ≤ steps) → (a : Leaves k (A 0) n) →
      Inputs (net 0) Team Param Gadget exp n a →
      (q : (S.histories n hn a).Index) →
        Tracked (Port k Team n) Param Gadget exp (net n ((S.layer n).state ((S.histories n hn a).term q)))
  | 0, _, _, t, _ => t
  | n+1, hn, a, t, q =>
    let hj : n < steps := Nat.lt_of_succ_le hn
    let c := fun i : Fin k => (S.layer n).state ((S.histories n hj.le (a i)).term (q.1 i))
    move n hj c (fun i => publicReplay n hj.le (a i) (t i) (q.1 i)) q.2

/-- Exactness of the physical local transition after the scalar tables
have been interpreted in the chosen coefficient field. -/
def PublicTransition.Exact (values : Gadget → E) : Prop :=
  ∀ (n : ℕ) (hn : n < steps) (c : Fin k → A n)
    (tags : ∀ i, Tracked (Port k Team n) Param Gadget exp (net n (c i)))
    (x : Ports (width bits k (n+1))),
    (∏ i, ((tags i).valued values).tensor (fun p => x (i,p))) =
      ∑ q : (S.choose n hn c).Index, ((move n hn c tags q).valued values).tensor x

set_option maxHeartbeats 1800000 in
/-- The sum on the fixed public histories is the complete product of the
interpreted leaf tensors. All histories, including zero-weight terms, occur. -/
theorem sum_publicReplay (values : Gadget → E)
    (hmove : PublicTransition.Exact S net move values) (n : ℕ) (hn : n ≤ steps)
    (a : Leaves k (A 0) n) (t : Inputs (net 0) Team Param Gadget exp n a)
    (x : Ports (width bits k n)) :
    inputValue (net 0) values n a t x =
      ∑ q, ((publicReplay S net move n hn a t q).valued values).tensor x := by
  induction n with
  | zero => exact (Fintype.sum_unique (fun _ : PUnit => (t.valued values).tensor x)).symm
  | succ n ih =>
    let hj := Nat.lt_of_succ_le hn
    let H := fun j : Fin k => S.histories n hj.le (a j)
    let st := fun j (q : (H j).Index) => (S.layer n).state ((H j).term q)
    let tag := fun j (q : (H j).Index) => publicReplay S net move n hj.le (a j) (t j) q
    change (∏ j, inputValue _ values n (a j) (t j) (fun p => x (j,p))) = _
    trans ∏ j : Fin k, ∑ q : (H j).Index, ((tag j q).valued values).tensor (fun p => x (j,p))
    · apply Finset.prod_congr rfl
      intro j _
      exact ih hj.le (a j) (t j) (fun p => x (j,p))
    rw [Fintype.prod_sum]
    change _ = ∑ q : Σ c : ∀ j, (H j).Index, (S.choose n hj (fun j => st j (c j))).Index,
      ((publicReplay S net move (n+1) hn a t q).valued values).tensor x
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro c _
    exact hmove n hj (fun j => st j (c j)) (fun j => tag j (c j)) x

end Diagonal.CellEntries.Replay

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSpecializedStep
section
/-! # Tagged tables after specialization on fixed reference-field geometry

The selected bin, seed orientations, interval order and profile indices are
those already chosen by the geometric step over the reference field. The
finite-field entries are then read at their true positions in the joint
gadget table. This lets the geometric constants precede the prime used by
the diagonal argument in characteristic zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Tracked

open Crossing Shortening Packing PlacedStep
open scoped BigOperators Classical

set_option maxHeartbeats 2000000

variable {D m k l next exp : ℕ} [NeZero D] {P I B : Type} [Fintype I] [Fintype B]
    {bits : P → ℕ} {Team Param Gadget K E : Type*} [Fintype Team] [Fintype Param]
    [Field K] [Field E] (e : PaidIdentity K D m) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) {child : Fin k → PlacedPack D P bits K I l}
    (step : PlacedStep m B next child) (input : ∀ i, Tracked Team Param Gadget exp (child i).pack.layout)

/-- Apply the specialized profile identity at exactly the chosen public move.
The temporary scalar tables only fix the type of the geometry. The actual
private tags and original power words are supplied by `input`. -/
noncomputable def specializedOutput (q : step.Index e) :
    Tracked (Fin k × Team) Param Gadget exp (step.result e q).pack.layout :=
  output (e.specialize y hy) pos (step.retable fun _ _ _ _ => (0:E)) input q

/-- Over the selected scalar field, the reference-field histograms expand
the product exactly, including all choices whose weight specializes to zero. -/
theorem sum_specializedOutput (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (x : Ports fun z : Fin k × P => bits z.2) :
    (∏ i, ((input i).valued values).tensor (fun p => x (i,p))) =
      ∑ q : step.Index e, ((specializedOutput e y hy pos step input q).valued values).tensor x :=
  sum_output (e.specialize y hy) pos (step.retable fun _ _ _ _ => (0:E)) input values lookup x

end Diagonal.CellEntries.Tracked

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSpecializedHistory
section
/-! # Exact finite-field expansion over fixed reference-field histories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Replay

open Crossing Shortening Adaptive Packing PlacedStep
open scoped BigOperators Classical

set_option maxHeartbeats 2000000

universe u

variable {k steps exp D m : ℕ} [NeZero D] {I P Team Param Gadget K E : Type}
    [Fintype I] [Fintype Team] [Fintype Param] [Field K] [Field E]
    {bits : P → ℕ} {A : ℕ → Type u} {B : Fin steps → Type} [∀ i, Fintype (B i)]
    {depth : ℕ → ℕ} {e : PaidIdentity K D m}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}

/-- Enumerate the ordered batch of original team positions at this stage. -/
local instance specializedReplayPortFinite {n : ℕ} : Fintype (Port k Team n) := batchFinite k Team n

variable (F : Adaptive.Program (B := B) e view) (save : ProgramStorage F) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget)

/-- Reuse the actual successor storage bijection from the reference program
after applying its joint profile with the specialized crossing tables. -/
noncomputable def specializedMove :
    PublicTransition F.system (fun n a => (view n a).pack.layout) Team Param Gadget exp :=
  fun n hn c tags q =>
    (save ⟨n,hn⟩ c q).tracked (Tracked.specializedOutput e y hy pos (F.step ⟨n,hn⟩ c) tags q)

/-- All local sums are exact on the very same saved layouts and histograms. -/
theorem specializedMove_exact (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i) :
    PublicTransition.Exact F.system (fun n a => (view n a).pack.layout)
      (specializedMove (Team := Team) (Param := Param) (exp := exp) F save y hy pos) values := by
  intro n hn c tags x
  let i : Fin steps := ⟨n,hn⟩
  refine (Tracked.sum_specializedOutput e y hy pos (F.step i c) tags values lookup x).trans ?_
  apply Finset.sum_congr _ (fun q _ => (Storage.tracked_tensor (save i c q)
    (Tracked.specializedOutput e y hy pos (F.step i c) tags q) values x).symm)
  exact congrArg (@Fintype.elems ((F.step i c).Index e)) (Subsingleton.elim _ _)

/-- The tagged table for a complete history selected over the reference field. -/
noncomputable def specializedReplay (n : ℕ) (hn : n ≤ steps) (a : Leaves k (A 0) n)
    (t : Inputs (fun a => (view 0 a).pack.layout) Team Param Gadget exp n a)
    (q : (F.system.histories n hn a).Index) :
    Tracked (Port k Team n) Param Gadget exp (view n (state F n hn a q)).pack.layout :=
  publicReplay F.system _ (specializedMove F save y hy pos) n hn a t q

/-- Specialization may be chosen after the public program. The reference-field
geometric estimates and the finite-field tensor identity have identical
indices and preserve every private assignment and original power word. -/
theorem sum_specializedReplay (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (n : ℕ) (hn : n ≤ steps) (a : Leaves k (A 0) n)
    (t : Inputs (fun a => (view 0 a).pack.layout) Team Param Gadget exp n a)
    (x : Ports (width bits k n)) :
    inputValue (fun a => (view 0 a).pack.layout) values n a t x =
      ∑ q, ((specializedReplay F save y hy pos n hn a t q).valued values).tensor x :=
  sum_publicReplay F.system _ _ values (specializedMove_exact F save y hy pos values lookup) n hn a t x

end Diagonal.CellEntries.Replay

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalFineView
section
/-! # Reading the real public bits of a stored grouped network

Each real public bit names one lane of an attached word. The local table reads
that bit at the word's host and assigns false to every unnamed lane. All internal
cable assignments and all unary power owners remain at their original sites.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FineView

open Crossing CellEntries
open scoped Classical BigOperators

variable {D : ℕ} {A P : Type} {width : A → ℕ} (N : Network D A width)
    (lane : P ↪ Σ a, Fin (width a))

/-- Give each real lane a width-one port at the host of the containing word. -/
def layout : Network D P (fun _ => 1) where
  Site := N.Site
  Edge := N.Edge
  finiteSite := N.finiteSite
  finiteEdge := N.finiteEdge
  src := N.src
  dst := N.dst
  width := N.width
  attach p := N.attach (lane p).1
  position := N.position
  in_ball := N.in_ball

/-- Read a real bit with evidence of its location, clamping an unused lane to zero. -/
noncomputable def fill (s : Σ a, Fin (width a))
    (get : ∀ p : P, lane p = s → Bool) : Bool :=
  if h : ∃ p, lane p = s then get h.choose h.choose_spec else false

/-- Extend a fine input to all grouped words using the specified zero padding. -/
noncomputable def extend (x : Ports (fun _ : P => 1)) : Ports width :=
  fun a i => fill lane ⟨a,i⟩ (fun p _ => x p 0)

/-- Every real lane reads precisely the width-one bit assigned to its named port. -/
theorem extend_lane (x : Ports (fun _ : P => 1)) (p : P) :
    extend lane x (lane p).1 (lane p).2 = x p 0 := by
  have h : ∃ q, lane q = lane p := ⟨p,rfl⟩
  unfold extend fill
  rw [dite_eq_left h]
  exact congrArg (fun q => x q 0) (lane.injective h.choose_spec)

/-- A lane outside the embedding is clamped to the fixed padding bit. -/
theorem extend_unused (x : Ports (fun _ : P => 1)) (a : A) (i : Fin (width a))
    (h : ¬ ∃ p, lane p = ⟨a,i⟩) : extend lane x a i = false := by
  simp only [extend,fill,dite_eq_right h]

/-- Each old grouped table reads only the real slots owned by its host and the
fixed false values of the unnamed lanes of its words. -/
noncomputable def tables {K : Type*} (T : N.Tables K) : (layout N lane).Tables K :=
  fun v z x => T v z fun a i => fill lane ⟨a.val,i⟩ fun p hp =>
    x ⟨p,(congrArg (fun s : Σ a, Fin (width a) => N.attach s.1) hp).trans a.property⟩ 0

/-- Pointwise agreement for any internal cable assignment and every real input. -/
theorem read {K : Type*} (T : N.Tables K) (a : N.Assignment)
    (x : Ports (fun _ : P => 1)) (v : N.Site) :
    (layout N lane).read (tables N lane T) a x v = N.read T a (extend lane x) v := rfl

/-- The resulting tensor equals the grouped tensor at the actual zero extension. -/
theorem value {K : Type*} [CommSemiring K] (T : N.Tables K) (x : Ports (fun _ : P => 1)) :
    (layout N lane).value (tables N lane T) x = N.value T (extend lane x) := rfl

variable {Team Param Gadget : Type*} [Fintype Team] [Fintype Param] {b : ℕ}

/-- Every original unary power occurrence reads its local use bit through the
same port restriction as the interpreted entry at its owner. -/
noncomputable def words {tags : N.Tables (Entry Param Gadget)}
    (w : PowerWords Team Param Gadget b N tags) :
    PowerWords Team Param Gadget b (layout N lane) (tables N lane tags) where
  site := w.site
  selected := tables N lane w.selected
  located v _ _ i h := w.located v _ _ i h
  exact v _ _ := w.exact v _ _

/-- The fine-slot presentation of a stored tagged network and all its power words. -/
noncomputable def tracked (t : Tracked Team Param Gadget b N) :
    Tracked Team Param Gadget b (layout N lane) :=
  ⟨tables N lane t.tags, words N lane t.words⟩

/-- The polynomial tensor agrees for all gadget interpretations and arbitrary
literal, pin and exterior settings of the fine inputs. -/
theorem tracked_tensor {K : Type*} [CommSemiring K] (t : Tracked Team Param Gadget b N)
    (values : Gadget → K) (x : Ports (fun _ : P => 1)) :
    ((tracked N lane t).valued values).tensor x =
      (t.valued values).tensor (extend lane x) := rfl

end Diagonal.ExternalSew.FineView

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPhysicalAssignments
section
/-!
# Actual fully assigned terms of the packed substituted row

A passing path fixes the public pack history, one private assignment per
bottom copy, and the surviving cell, singleton and cube bits. The final
subtype only checks zero-one factors and padding. A chosen scalar table
position with field value zero is retained.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening MvPolynomial BorderVNP.Cube BorderVNP.Cube.Physical
open scoped BigOperators Classical

set_option synthInstance.maxSize 900

variable {D n d b h K s exp : ℕ} {Team Param Gadget E : Type}
    [Fintype Team] [Fintype Param] [Fintype Gadget] [Field E]
    {P : Type} {bits : P → ℕ}

/-- Public layout for the cube packets of one attained history. -/
structure PacketPlacement (Team : Type) (n d b h K : ℕ) (N : Network D P bits) where
  /-- Cell names on the final site cover. -/
  Cell : Type
  [finiteCell : Fintype Cell]
  [decCell : DecidableEq Cell]
  /-- Assignment of every true host vertex to its cell. -/
  cell : N.Site → Cell
  /-- Number of padded cube blocks per label pair. -/
  blocks : ℕ
  /-- The occupied crossing-bit positions. -/
  slot : LiveBit N cell ↪ Slot n d blocks (h*b)
  /-- Actual cell labels from the chosen public scan. -/
  label : Cell → Label (n+1) d
  /-- Team assigned to each symbol after the declared selector and crossing
  lengths fix the group weights. -/
  team : (Packet n d blocks → Selector n K h) → Fin d → Team

attribute [instance] PacketPlacement.finiteCell PacketPlacement.decCell

namespace PacketPlacement

/-- Select the true packed intervals using the deterministic conditional
mean label algorithm executed by the native public scan. -/
noncomputable def ofMean {Cell A : Type} [Fintype Cell] [DecidableEq Cell] [Fintype A]
    (N : Network D P bits) (cell : N.Site → Cell)
    (recv : A → Cell) (dataWidth : A → ℕ) {m : ℕ} (ord : N.CrossingEdge cell ≃ Fin m)
    (cs : List Cell) (hn : cs.Nodup) (hc : cs.toFinset = Finset.univ)
    (hd : 0 < d) (hb : 0 < h*b) {W : ℝ} {M : ℕ}
    (budget : PackedLabelBudget N cell recv dataWidth W M (d^(n+1)))
    (team : (Packet n d (blocksFor W (h*b) (d^(n+1))) → Selector n K h) → Fin d → Team) :
    PacketPlacement Team n d b h K N :=
  ⟨Cell,cell,blocksFor W (h*b) (d^(n+1)),
    meanPackedEmbedding N cell recv dataWidth ord cs hn hc n d hd hb budget,
    meanPackedLabel N cell recv dataWidth cs n d hd,team⟩

variable {N : Network D P bits} (packet : PacketPlacement Team n d b h K N)
    (t : Tracked Team Param Gadget exp N) (x : Ports bits)
    (pos : TableEntry n b h K s → Gadget)

/-- A complete assignment with its actual zero-one and padding checks. -/
abbrev Passing := {a : Physical.Path N packet.cell n d packet.blocks b h K s //
  pathTag N packet.cell packet.slot t.tags x (fun _ => pos) a ≠ 0}

/-- Enumerate the exact subset of assigned bits that pass the local tests. -/
@[instance_reducible] noncomputable def passingFintype : Fintype (packet.Passing t x pos) := by
  unfold Passing
  infer_instance

/-- Exactly the exponents and selected table multiplicities read on this path. -/
noncomputable def tally (a : packet.Passing t x pos) : Tally Team Param Gadget exp :=
  pathTally packet.slot t.tags x (fun _ => pos) t.words packet.label (packet.team a.val.2.2.2.1) a.val

/-- Conditional on the public history and private bottom choices, the final
network value is the sum of the monomials read on its passing cube paths. -/
theorem value_eq_passing (values : Gadget → E) (valid : ValidTables (values ∘ pos)) :
    (t.valued values).tensor x =
      ∑ a : packet.Passing t x pos, monomial (packet.tally t x pos a).exponents
        ((packet.tally t x pos a).coefficient values) := by
  let tag := pathTag N packet.cell packet.slot t.tags x (fun _ => pos)
  refine (value_eq_physical_paths N packet.cell packet.slot t.tags x (fun _ => pos) values
    (fun _ => valid)).trans ?_
  trans ∑ a ∈ Finset.univ.filter (fun a => tag a ≠ 0), interpret values (tag a)
  · apply (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro a _ ha
    have hz : tag a = 0 := by
      by_contra hn
      exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
    change interpret values (tag a) = 0
    rw [hz, map_zero]
  rw [Finset.sum_subtype (p := fun a => tag a ≠ 0) (Finset.univ.filter (fun a => tag a ≠ 0))
    (fun a => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])]
  exact Finset.sum_congr rfl fun a _ => interpret_path_tally packet.slot t.tags x (fun _ => pos)
    t.words packet.label (packet.team a.val.2.2.2.1) values a.val a.property

end PacketPlacement

namespace Assigned

variable {History Hidden Pin : Type} [Fintype History] [Fintype Hidden]
    {Port : History → Type} {width : (q : History) → Port q → ℕ}
    (N : (q : History) → Network D (Port q) (width q))
    (packet : ∀ q, PacketPlacement Team n d b h K (N q))
    (tags : ∀ q, Hidden → Tracked Team Param Gadget exp (N q))
    (pin : Pin → ∀ q, Ports (width q)) (pos : TableEntry n b h K s → Gadget)

/-- The index of one monomial occurrence in a complete substituted row.
Distinct paths remain distinct even when their gadget values coincide. -/
abbrev Path (i : Pin) := Σ q : History, Σ z : Hidden, (packet q).Passing (tags q z) (pin i q) pos

noncomputable instance pathFintype (i : Pin) : Fintype (Path N packet tags pin pos i) := by
  letI (q : History) (z : Hidden) : Fintype ((packet q).Passing (tags q z) (pin i q) pos) :=
    (packet q).passingFintype (tags q z) (pin i q) pos
  unfold Path
  infer_instance

/-- Read this actual row's term, still on the original parameter names. -/
noncomputable def term (i : Pin) (a : Path N packet tags pin pos i) : Tally Team Param Gadget exp :=
  (packet a.1).tally (tags a.1 a.2.1) (pin i a.1) pos a.2.2

/-- Actual terminal layouts, hidden choices and all passing bits form the
single finite path sum needed by the coefficient reader. -/
theorem sum_terms (values : Gadget → E) (valid : ValidTables (values ∘ pos)) (i : Pin) :
    (∑ q, ∑ z, ((tags q z).valued values).tensor (pin i q)) =
      ∑ a : Path N packet tags pin pos i, monomial (term N packet tags pin pos i a).exponents
        ((term N packet tags pin pos i a).coefficient values) := by
  let (q : History) (z : Hidden) : Fintype ((packet q).Passing (tags q z) (pin i q) pos) :=
    (packet q).passingFintype (tags q z) (pin i q) pos
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro q _
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun z _ => (packet q).value_eq_passing (tags q z) (pin i q) pos values valid

end Assigned
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalAssignedRows
section
/-! # Numbered rows read from the fully assigned compression terms -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Assigned

open Crossing MvPolynomial ParseTable BorderVNP.Cube
open scoped Classical BigOperators

variable {D n d b h K s exp k size : ℕ}
    {Team Team' Gadget E History Hidden Pin PhysicalPin Wire Proc : Type}
    [Fintype Team] [Fintype Team'] [Fintype Gadget] [Field E]
    [Fintype History] [Fintype Hidden] [Fintype Wire] [Fintype Proc]
    {Port : History → Type} {width : (q : History) → Port q → ℕ}
    (N : (q : History) → Network D (Port q) (width q))
    (packet : ∀ q, PacketPlacement Team n d b h K (N q))
    (tags : ∀ q, Hidden → Tracked Team (PairedParameters k size) Gadget exp (N q))
    (pin : Pin → ∀ q, Ports (width q)) (pos : TableEntry n b h K s → Gadget)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (teams : Team ≃ Team')

/-- The exponent and scalar multiplicity arrays of the numbered arithmetic
branch for this particular passing physical assignment. -/
noncomputable def numbered (i : Pin) (a : Path N packet tags pin pos i) :=
  (term N packet tags pin pos i a).renumber teams (numberedLabelEquiv ord k size)

/-- Substitute the exterior-sewn compression expansion into the numbered
parse row. The summation uses the actual accepting bit assignments, with
independent private bottom choices and all packet coordinates. -/
theorem numbered_row (layout : Proc → Fin (k+1) → InputSlot PhysicalPin Wire)
    (encode : Pin → PhysicalPin → Bool) (values : Gadget → E) (valid : ValidTables (values ∘ pos))
    (i : Pin) (sewn : substituted E k size layout (encode i) =
      ∑ q, ∑ z, ((tags q z).valued values).tensor (pin i q)) :
    numberedSubstituted E k size ord layout (encode i) =
      ∑ a : Path N packet tags pin pos i, monomial
        (numbered N packet tags pin pos ord teams i a).exponents
        ((numbered N packet tags pin pos ord teams i a).coefficient values) :=
  numbered_tally_expansion k size ord teams layout (encode i) values (term N packet tags pin pos i)
    (sewn.trans (sum_terms N packet tags pin pos values valid i))

end Diagonal.CellEntries.Assigned

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalInputCongr
section
/-! # Changing unused inputs on an assigned physical cube path -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal Diagonal.CellEntries
open scoped Classical

set_option synthInstance.maxSize 900

variable {D B n d b h K s : ℕ} {A Team Param Gadget : Type} {width : A → ℕ}
    [Fintype Team] [Fintype Param] [Fintype Gadget]
    {N : Network D A width} (t : Tracked Team Param Gadget B N)
    (packet : PacketPlacement Team n d b h K N) (pos : TableEntry n b h K s → Gadget)
    (x y : Ports width)
    (tags : ∀ v a, t.tags v a (fun p => x p.val) = t.tags v a (fun p => y p.val))
    (words : ∀ v a, t.words.selected v a (fun p => x p.val) = t.words.selected v a (fun p => y p.val))

omit [Fintype Gadget] in
include tags in
/-- Agreement at each actual local table preserves the complete path check. -/
theorem input_tag_congr (a : Path N packet.cell n d packet.blocks b h K s) :
    pathTag N packet.cell packet.slot t.tags x (fun _ => pos) a =
      pathTag N packet.cell packet.slot t.tags y (fun _ => pos) a := by
  have hh : host N packet.cell packet.slot t.tags x a.1 = host N packet.cell packet.slot t.tags y a.1 := by
    funext single ends
    simp only [host,cellTag,tags]
  simp only [pathTag,hh]

omit [Fintype Gadget] in
include tags words in
/-- Agreement on tagged local reads and their use words preserves the tally. -/
theorem input_tally_congr (a : Path N packet.cell n d packet.blocks b h K s) :
    pathTally packet.slot t.tags x (fun _ => pos) t.words packet.label (packet.team a.2.2.2.1) a =
      pathTally packet.slot t.tags y (fun _ => pos) t.words packet.label (packet.team a.2.2.2.1) a := by
  have hh : t.words.localUse (pathEdges packet.slot a) (fun _ p => x p.val) =
      t.words.localUse (pathEdges packet.slot a) (fun _ p => y p.val) := by
    funext team p j
    simp only [PowerWords.localUse,words]
  simp only [pathTally,PowerWords.localTally,tags,hh]

include tags in
/-- The equivalence on passing paths acts as the identity on their bits. -/
def inputPassingEquiv : packet.Passing t x pos ≃ packet.Passing t y pos :=
  Equiv.subtypeEquivRight fun a => by rw [input_tag_congr t packet pos x y tags a]

omit [Fintype Gadget] in
include words in
/-- Replacing the input leaves all reported counts of the passing path intact. -/
theorem inputPassingEquiv_tally (a : packet.Passing t x pos) :
    packet.tally t y pos (inputPassingEquiv t packet pos x y tags a) = packet.tally t x pos a :=
  (input_tally_congr t packet pos x y tags words a.val).symm

end Cube.Physical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridExternal
section
/-! # Public external port intervals for the bottom bundle

Fine external bits are injected into named lanes of a few public bundle ports. Unused
external lanes may be supplied arbitrarily. The topology, private tensor contraction
and selected unary use bits of the original network are all preserved on the live lanes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped Classical
variable {D : ℕ} {P A : Type} (N : Network D P (fun _ => 1)) (width : A → ℕ)
variable (lane : P ↪ (a : A) × Fin (width a)) (owner : A → N.Site)

/-- Public interval ports attached to their owning sites. The internal cables and boxes
of the physical network retain their actual indices. -/
abbrev packExternal : Network D A width where
  Site := N.Site
  Edge := N.Edge
  finiteSite := N.finiteSite
  finiteEdge := N.finiteEdge
  src := N.src
  dst := N.dst
  width := N.width
  attach := owner
  position := N.position
  in_ball := N.in_ball

/-- Recover the original fine bit assignments from their specified group and lane. -/
def readExternal (x : Ports width) : Ports (fun _ : P => 1) := fun p _ => x (lane p).1 (lane p).2

/-- A site may read each of its old external bits at its numbered location in a
public word owned by that same site. -/
def externalTables (aligned : ∀ p, owner (lane p).1 = N.attach p) {R : Type*} (t : N.Tables R) :
    (N.packExternal width owner).Tables R := fun v a x =>
  t v a (fun p _ => x ⟨(lane p.val).1,(aligned p.val).trans p.property⟩ (lane p.val).2)

/-- Exact value on all grouped external inputs. In particular, irrelevant positions
never contribute a multiplicity to the contraction. -/
theorem value_packExternal (aligned : ∀ p, owner (lane p).1 = N.attach p)
    {R : Type*} [CommSemiring R] (table : N.Tables R) (x : Ports width) :
    (N.packExternal width owner).value (N.externalTables width lane owner aligned table) x =
      N.value table (readExternal width lane x) := rfl

/-- Put copy-number slices side by side in each physical group word. -/
def externalCopyEquiv (b : ℕ) : Fin b × ((a : A) × Fin (width a)) ≃
    ((a : A) × Fin (b*width a)) where
  toFun p := ⟨p.2.1,finProdFinEquiv (p.1,p.2.2)⟩
  invFun p := ((finProdFinEquiv.symm p.2).1,⟨p.1,(finProdFinEquiv.symm p.2).2⟩)
  left_inv := by rintro ⟨i,a,k⟩; simp
  right_inv := by rintro ⟨a,k⟩; exact congrArg (Sigma.mk a) (finProdFinEquiv.apply_symm_apply k)

/-- Live fine ports in all copies are still injected, even with partially empty groups. -/
def repeatLane (b : ℕ) : Fin b × P ↪ ((a : A) × Fin (b*width a)) :=
  ((Function.Embedding.refl _).prodMap lane).trans (externalCopyEquiv width b).toEmbedding

/-- Grouping every copy into the same interval port yields one public external
descriptor of width `b*width a`, exactly like the `b` slices of each internal cable. -/
abbrev groupedRepeat (b : ℕ) : Network D A (fun a => b*width a) :=
  (N.repeatGrid b).packExternal (fun a => b*width a) owner

/-- The actual external descriptor charge at each site, with a single charge for each
interval rather than a charge per live bit. -/
theorem groupedRepeat_records [Fintype A] (b : ℕ) (expanded : Bool) (prior payload : N.Site → ℕ)
    (test : N.Site → Prop) :
    Shortening.localRecords (N.groupedRepeat width owner b) expanded prior payload test =
      Shortening.testedWidth (fun v => Shortening.boxCost expanded (prior v) (payload v)) test +
      Shortening.testedWidth (fun e => Shortening.recordCost expanded (b*N.width e)) (fun e => test (N.src e)) +
      Shortening.testedWidth (fun e => Shortening.recordCost expanded (b*N.width e)) (fun e => test (N.dst e)) +
      Shortening.testedWidth (fun a => Shortening.recordCost expanded (b*width a)) (fun a => test (owner a)) := rfl

/-- The bottom bundle computes independent tensor copies after their external lanes
are concatenated. Unused positions in any group word can have any values. -/
theorem value_groupedRepeat (aligned : ∀ p, owner (lane p).1 = N.attach p) (b : ℕ)
    {R : Type*} [CommSemiring R] (table : N.Tables R) (x : Ports (fun a => b*width a)) :
    (N.groupedRepeat width owner b).value
      ((N.repeatGrid b).externalTables _ (repeatLane width lane b) owner
        (fun p => aligned p.2) (N.repeatTables b table)) x =
      ∏ i : Fin b, N.value table (fun p _ => x (lane p).1 (finProdFinEquiv (i,(lane p).2))) :=
  N.value_repeatGrid b table (readExternal _ (repeatLane width lane b) x)

end Crossing.Network

namespace Diagonal.CellEntries

open Crossing
variable {D b : ℕ} {P A : Type} {N : Network D P (fun _ => 1)}
variable {Team Param Gadget : Type*} [Fintype Team] [Fintype Param]
variable (width : A → ℕ) (lane : P ↪ (a : A) × Fin (width a)) (owner : A → N.Site)
variable (aligned : ∀ p, owner (lane p).1 = N.attach p)

/-- External interval grouping only changes the argument reader of the same local
tables. Every selected power retains its original host site and fine bit value. -/
def PowerWords.packExternal {tags : N.Tables (Entry Param Gadget)}
    (words : PowerWords Team Param Gadget b N tags) :
    PowerWords Team Param Gadget b (N.packExternal width owner)
      (N.externalTables width lane owner aligned tags) where
  site := words.site
  selected := N.externalTables width lane owner aligned words.selected
  located := fun v a _ w hw => words.located v a _ w hw
  exact := fun v a _ => words.exact v a _

/-- Transport the tagged physical term with its original named uses to the interval
port layout. -/
def Tracked.packExternal (t : Tracked Team Param Gadget b N) :
    Tracked Team Param Gadget b (N.packExternal width owner) :=
  ⟨N.externalTables width lane owner aligned t.tags,t.words.packExternal width lane owner aligned⟩

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI
end
end
end

-- CLEAN MODULE OAI.Compact.P041
section


-- ORIGINAL MODULE OAI.Fused.B0259
section


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochPlacedVariance
section
/-!
# Variance controlled by the tracked concentration of each child pack

A catalog template can choose a different midpoint from the stored wire
record. Both lie within half the charged length of the same endpoint. This
allows the covering-fiber bound to use the stored midpoint concentration
on the input side, with a fixed enlargement of the neighborhood.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Cover Cover.Frame Crossing Epoch Framed Finset Hecke PackMotions
open scoped Classical BorderVNP.Epoch.Cube


variable {D copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
    {I : Type} [Fintype I]

/-- The tile norm over exactly the active edge subtype is the physical pack
concentration, for any Boolean implementation of its positive charge mask. -/
theorem PlacedPack.active_midpoint_concentration {d : ℕ} (p : PlacedPack D P bits K I d)
    (active : p.pack.layout.Edge → Bool)
    (ha : ∀ c, active c = true ↔ p.charged c = true ∧ p.site (p.pack.layout.src c) ≠ p.site (p.pack.layout.dst c)) :
    tileConcentration (tileMass (fun c : {c : p.pack.layout.Edge // active c = true} =>
      fun i => addressAt (d+1) (by omega) (p.midpoint c.val i)) (fun c => (p.pack.layout.width c.val : ℝ))) =
    p.concentration := by
  classical
  have he (t : I → Deck (d+1)) :
      (∑ c : {c : p.pack.layout.Edge // active c = true},
        if productTileName d (p.midpoint c.val) = t then (p.pack.layout.width c.val : ℝ) else 0) =
      (testedWidth p.pack.layout.width (p.occupies t) : ℝ) := by
    let f (c : p.pack.layout.Edge) := if p.occupies t c then (p.pack.layout.width c : ℝ) else 0
    change _ = ((∑ c, if p.occupies t c then p.pack.layout.width c else 0 : ℕ) : ℝ)
    push_cast
    change _ = ∑ c, f c
    rw [← Fintype.sum_subtype_add_sum_subtype (fun c => active c = true) f]
    have hz : (∑ c : {c : p.pack.layout.Edge // ¬ active c = true}, f c.val) = 0 := by
      apply sum_eq_zero
      intro c _
      exact ite_eq_right (fun h => c.property ((ha c.val).mpr ⟨h.1,h.2.1⟩))
    rw [hz,add_zero]
    apply sum_congr rfl
    intro c _
    have hc := (ha c.val).mp c.property
    simp [f,PlacedPack.occupies,hc.1,hc.2]
  unfold tileConcentration PlacedPack.concentration CombiningStep.tileNorm
  congr 2
  apply congrArg binEnergy
  funext t
  exact he t

namespace PreparedBins

variable {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η)

/-- The catalog midpoint is within the half-length of the first actual
endpoint after quotient projection, independently of any choice of geodesic. -/
theorem Labels.midpoint_src_le {d : ℕ} (input : Fin copies → Pack D P bits K)
    (active : ∀ i, (input i).layout.Edge → Bool) (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) d)
    (L : Labels B input active sites) (w : Active input active) :
    dist (labelMidpoint (d := d) B input active L.kind L.lift w)
      (sites w.1 ((input w.1).layout.src w.2.val)) ≤ (L.kind w).val.radius := by
  let s := (L.kind w).val
  have zero : productLine s.direction 0 = productChart 0 := by
    ext1 i
    change tangentLine (unitDirection (s.direction i)) (0 * ‖s.direction i‖) = tangentChart 0
    simp [tangentLine]
  have hc : shiftTo s.center (productLine s.direction 0) = s.center := (congrArg (shiftTo s.center) zero).trans (shiftTo_chart_zero _)
  have hd : dist s.center s.ends.1 = s.radius := by
    change dist s.center (shiftTo s.center (productLine s.direction (-s.radius))) = _
    calc
      _ = dist (shiftTo s.center (productLine s.direction 0)) (shiftTo s.center (productLine s.direction (-s.radius))) :=
        congrArg (fun z => dist z _) hc.symm
      _ = _ := by rw [(shiftTo_isometry _).dist_eq, dist_productLine, zero_sub,neg_neg,abs_of_pos s.positive,s.unit,mul_one]
  rw [←L.src w]
  exact (productProjection_dist_le _ _ _).trans_eq (((translatePoint_isometry _).dist_eq _ _).trans hd)

private theorem square_refined_bound {T A : Type*} [Fintype T] [Fintype A]
    (f : A → ℝ) (g : T → ℝ) (v : ℝ) (hr : binEnergy f ≤ binEnergy g) (hg : tileConcentration g ≤ v) :
    (Fintype.card T : ℝ) * binEnergy f ≤ v^2 := by
  have h : Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy f) ≤ v :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr) (Real.sqrt_nonneg _)).trans hg
  have hf : 0 ≤ binEnergy f := sum_nonneg fun _ _ => sq_nonneg _
  have hs := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) h 2
  rwa [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt hf] at hs

set_option maxHeartbeats 1200000 in
/-- The exact single-pack radius bound in the motion selection uses the
concentration of any actual stored midpoints of the child. Its constant
precedes the cover level, the pack family, the labels and all samples. -/
theorem tracked_sample_energy (n : ℕ) :
    ∃ N : ℕ, ∀ d {copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
      (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
      (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2+2*n))
      (L : Labels B input active sites)
      (tracked : Active input active → SurfaceHost (Cube D) (d+2+2*n)),
      (∀ w : Active input active, dist (tracked w) (sites w.1 ((input w.1).layout.src w.2.val)) ≤
        dist (sites w.1 ((input w.1).layout.src w.2.val)) (sites w.1 ((input w.1).layout.dst w.2.val))/2) →
      ∀ i (s : PackSample (lattice 1) elliptic (Cube D) (d+2) n),
      (Fintype.card (Cube D → Deck (d+2)) : ℝ) *
        binEnergy (fun a => (SeedIntervals.count (input i).layout (B.tag (d := d+2) (n := n) input active L.kind L.lift i s) a : ℝ)) ≤
      ((N:ℝ) * tileConcentration (tileMass (fun x : {x : (input i).layout.Edge // active i x = true} =>
        fun k => addressAt (d+2+2*n) (by omega) (tracked ⟨i,x⟩ k)) (fun x => ((input i).layout.width x.val : ℝ))))^2 := by
  classical
  obtain ⟨N,hN⟩ := sampleMove_nearby_tile_concentration (I := Cube D) (2*h) n
  refine ⟨N,?_⟩
  intro d copies P bits K input active sites L tracked ht i s
  let E := {x : (input i).layout.Edge // active i x = true}
  let mid (x : E) := labelMidpoint (d := d+2+2*n) B input active L.kind L.lift ⟨i,x⟩
  let weight (x : E) := ((input i).layout.width x.val : ℝ)
  let measure (x : E) := tracked ⟨i,x⟩
  have hd (x : E) : dist (measure x) (mid x) ≤ 2*h := by
    let w : Active input active := ⟨i,x⟩
    have hm := L.midpoint_src_le B input active sites w
    have hs := ht w
    rw [L.length w] at hs
    have hl := B.short (L.kind w).val (L.kind w).property
    have tr := dist_triangle (tracked w) (sites i ((input i).layout.src x.val)) (mid x)
    rw [dist_comm (sites i ((input i).layout.src x.val)) (mid x)] at tr
    linarith only [hm,hs,hl,tr]
  have HL := hN d s measure mid weight (fun _ => Nat.cast_nonneg _) hd
  have HR := tag_refines_midpoints (d := d) (n := n) B input active L.kind L.lift i s
  let tag := B.tag (d := d+2) (n := n) input active L.kind L.lift i s
  let mass := tileMass (fun x : E => productTileName (d+1) (sampleMove s (mid x))) weight
  exact square_refined_bound (fun a => (SeedIntervals.count (input i).layout tag a : ℝ)) mass _ HR HL

end PreparedBins

end Shortening

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPreparedChildren
section
/-!
# Charging and reindexing the actual children of a combining step

Coincident charged cables contribute zero length and do not enter the
midpoint census. They remain in the child layout. The slight reindexing of
the congruence level puts the same child sites at the domain of the chosen
whole-pack motion.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Epoch Cover Cover.Frame Hecke Framed Packing PackMotions CombiningStep
open scoped Classical

variable {I : Type} [Fintype I]

/-- Transport a product surface through an equality of integer level names. -/
def levelCast {d l : ℕ} (hd : d = l) (x : SurfaceHost I d) : SurfaceHost I l := hd ▸ x

/-- Such reindexing preserves all actual distances. -/
theorem levelCast_dist {d l : ℕ} (hd : d = l) (x y : SurfaceHost I d) :
    dist (levelCast hd x) (levelCast hd y) = dist x y := by cases hd; rfl

variable {D d n k m : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}

/-- Positive-length charged cables are the active wires for motion and direction bins. -/
noncomputable def PlacedPack.active (p : PlacedPack D P bits K I d) (e : p.pack.layout.Edge) : Bool :=
  p.charged e && decide (p.site (p.pack.layout.src e) ≠ p.site (p.pack.layout.dst e))

/-- An active cable is charged and has distinct endpoints. -/
theorem PlacedPack.active_iff (p : PlacedPack D P bits K I d) (e : p.pack.layout.Edge) :
    p.active e = true ↔ p.charged e = true ∧ p.site (p.pack.layout.src e) ≠ p.site (p.pack.layout.dst e) := by
  simp only [active,Bool.and_eq_true,decide_eq_true_eq]

namespace PreparedBins

variable {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
variable (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n))

/-- Sites of the child at the equal domain level of the whole-pack motion. -/
def childSites (i : Fin k) (v : (child i).pack.layout.Site) : SurfaceHost (Cube D) ((d+1)+2*n) :=
  levelCast (Nat.add_right_comm d (2*n) 1) ((child i).site v)

/-- Transporting the chosen labels does not change their type or their integral carry. -/
noncomputable def Labels.transport {a l : ℕ} {input : Fin k → Pack D P bits K}
    {active : ∀ i, (input i).layout.Edge → Bool} {sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) a}
    (L : Labels B input active sites) (hl : a = l) :
    Labels B input active (fun i v => levelCast hl (sites i v)) := by cases hl; exact L

/-- Every physically prepared child has actual integral lifts for its active cables. -/
theorem exists_childLabels
    (sitesMem : ∀ i v, Catalog.relative (d+2*n) ((child i).site v) ∈ S)
    (short : ∀ i e, (child i).charged e = true →
      dist ((child i).site ((child i).pack.layout.src e)) ((child i).site ((child i).pack.layout.dst e)) ≤ 2*h) :
    Nonempty (Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child)) := by
  obtain ⟨L⟩ := B.exists_labels (fun i => (child i).pack) (fun i => (child i).active) (fun i => (child i).site)
    sitesMem (fun w => ((child w.1).active_iff _ |>.mp w.2.property).2)
    (fun w => short w.1 w.2.val (((child w.1).active_iff _).mp w.2.property).1)
  exact ⟨L.transport _ (Nat.add_right_comm d (2*n) 1)⟩

variable [NeZero D]
variable (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
variable (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n)

/-- The physical step built on the actual sorted sample tags. -/
noncomputable def placedStep
    (g : Placement (m := m) (parallelPacks fun i => (child i).pack)
      (jointBin (fun i => (child i).pack)
        (B.tag (d := d+1) (n := n) (fun i => (child i).pack) (fun i => (child i).active) L.kind L.lift) ω)
      (CanonicalPlacement.perm (fun t : B.types => t.val.radius) B.chart) (Cube D) (SurfaceHost (Cube D) (d+1))) :
    PlacedStep m B.Bin d child := ⟨_,_,fun _ => true,g⟩

/-- Physical placement preserves length cablewise, including coincident and
inactive retained cables. The tag determines the correct listed radius. -/
theorem keeps_length
    (g : Placement (m := m) (parallelPacks fun i => (child i).pack)
      (jointBin (fun i => (child i).pack)
        (B.tag (d := d+1) (n := n) (fun i => (child i).pack) (fun i => (child i).active) L.kind L.lift) ω)
      (CanonicalPlacement.perm (fun t : B.types => t.val.radius) B.chart) (Cube D) (SurfaceHost (Cube D) (d+1)))
    (hchart : g.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart) :
    (B.placedStep child L ω g).KeepsLength := by
  intro i c
  let p := child i
  by_cases hc : p.active c = true
  · let w : Active (fun i => (child i).pack) (fun i => (child i).active) := ⟨i,c,hc⟩
    let a := sampleAddress (fun i => (child i).pack) (fun i => (child i).active) (fun w => speed (L.kind w).val)
      (fun w x => (⟨L.kind w,(B.chart (L.kind w)).code x⟩ : B.Bin))
      (fun w => sourceFrame (L.kind w).val (L.lift w)) (fun w => movedCarry (L.kind w).val (L.lift w))
      w (ω i)
    have hb : (B.placedStep child L ω g).bin ⟨i,c⟩ = some a := by
      change (if ht : p.active c then some _ else none) = _
      rw [dite_eq_left hc]
    simp only [hb, Option.isSome_some, ite_true]
    rw [ite_eq_left ((p.active_iff c).mp hc).1]
    have he := g.bin_length ⟨i,c⟩ a hb
    rw [hchart] at he
    have hold := L.length w
    rw [show dist (childSites child w.1 ((child w.1).pack.layout.src w.2.val))
        (childSites child w.1 ((child w.1).pack.layout.dst w.2.val)) = _ from levelCast_dist _ _ _] at hold
    exact he.trans hold.symm
  · have hb : (B.placedStep child L ω g).bin ⟨i,c⟩ = none := by
      change (if ht : p.active c then some _ else none) = _
      rw [dite_eq_right hc]
    simp only [hb, Option.isSome_none, Bool.false_eq_true, ite_false]
    by_cases hcharged : p.charged c = true
    · have he : p.site (p.pack.layout.src c) = p.site (p.pack.layout.dst c) := by
        by_contra hne; exact hc ((p.active_iff c).mpr ⟨hcharged,hne⟩)
      rw [ite_eq_left hcharged,he,dist_self]
    · rw [ite_eq_right hcharged]

end PreparedBins
end Shortening

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochChoosePlaced
section
/-! # One joint motion choice for the actual child packs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Cover Cover.Frame Crossing Epoch Framed Hecke PackMotions Packing
open scoped Classical BorderVNP.Epoch.Cube


variable {D : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)

/-- Transporting a chosen source midpoint to an equal level leaves the
measured tile concentration equal to that of the original placed pack. -/
theorem cast_active_midpoint_concentration {d l : ℕ} (hl : d+1 = l) (hlpos : 0 < l)
    {P : Type} {bits : P → ℕ} {K : Type*} (p : PlacedPack D P bits K (Cube D) d) :
    tileConcentration (tileMass (fun c : {c : p.pack.layout.Edge // p.active c = true} =>
      fun k => addressAt l hlpos (levelCast hl (p.midpoint c.val) k)) (fun c => (p.pack.layout.width c.val : ℝ))) =
      p.concentration := by
  subst l
  exact p.active_midpoint_concentration p.active p.active_iff

/-- The variance radius used to choose independent whole-pack motions is a
uniform constant times the actual stored midpoint norm of each child. -/
theorem child_sample_energy (n : ℕ) :
    ∃ N : ℕ, ∀ d {copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
      (child : Fin copies → PlacedPack D P bits K (Cube D) ((d+1)+2*n))
      (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites (d := d+1) (n := n) child)),
      (∀ i (c : (child i).pack.layout.Edge), (child i).active c = true →
        dist ((child i).midpoint c) ((child i).site ((child i).pack.layout.src c)) ≤
          dist ((child i).site ((child i).pack.layout.src c)) ((child i).site ((child i).pack.layout.dst c))/2) →
      ∀ i (s : PackSample (lattice 1) elliptic (Cube D) (d+2) n),
      (Fintype.card (Cube D → Deck (d+2)) : ℝ) * binEnergy (fun a =>
        (SeedIntervals.count (child i).pack.layout
          (B.tag (d := d+2) (n := n) (fun j => (child j).pack) (fun j => (child j).active) L.kind L.lift i s) a : ℝ)) ≤
        ((N:ℝ)*(child i).concentration)^2 := by
  obtain ⟨N,H⟩ := B.tracked_sample_energy n
  refine ⟨N,?_⟩
  intro d copies P bits K child L hm i s
  let input := fun i => (child i).pack
  let act := fun i => (child i).active
  let eq := Nat.add_right_comm (d+1) (2*n) 1
  let tracked (w : Active input act) := levelCast eq ((child w.1).midpoint w.2.val)
  have ht (w : Active input act) : dist (tracked w) (childSites (d := d+1) (n := n) child w.1
      ((input w.1).layout.src w.2.val)) ≤
      dist (childSites (d := d+1) (n := n) child w.1 ((input w.1).layout.src w.2.val))
      (childSites (d := d+1) (n := n) child w.1 ((input w.1).layout.dst w.2.val))/2 := by
    simpa only [tracked,childSites,levelCast_dist] using hm w.1 w.2.val w.2.property
  have HB := H d input act (childSites (d := d+1) (n := n) child) L tracked ht i s
  exact HB.trans_eq (congrArg (fun z : ℝ => ((N:ℝ)*z)^2)
    (cast_active_midpoint_concentration eq (by omega) (child i)))

/-- There is one physical sample for each entire child that satisfies the
scaled bin deviation of (6.2). The old child midpoint norms alone determine
the error, after fixing the word depth and the prepared catalog. -/
theorem choose_child_samples (n : ℕ) :
    ∃ N : ℕ, ∀ d {copies : ℕ} [NeZero copies] {P : Type} {bits : P → ℕ} {K : Type*}
      (child : Fin copies → PlacedPack D P bits K (Cube D) ((d+1)+2*n))
      (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites (d := d+1) (n := n) child)),
      (∀ i (c : (child i).pack.layout.Edge), (child i).active c = true →
        dist ((child i).midpoint c) ((child i).site ((child i).pack.layout.src c)) ≤
          dist ((child i).site ((child i).pack.layout.src c)) ((child i).site ((child i).pack.layout.dst c))/2) →
      ∀ X ≥ (0:ℝ), (∀ i, (child i).concentration ≤ X) →
      let input := fun i => (child i).pack
      let moved := B.tag (d := d+2) (n := n) input (fun i => (child i).active) L.kind L.lift
      ∃ ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) (d+2) n,
        Real.sqrt (Fintype.card (Cube D → Deck (d+2))) *
          Real.sqrt (binEnergy (fun a => SeedIntervals.count (parallelPacks input).layout (jointBin input moved ω) a / copies -
            binMean input moved (sampleProb (d+2) n) a)) ≤ ((N:ℝ)*X)/Real.sqrt copies := by
  obtain ⟨N,H⟩ := B.child_sample_energy n
  refine ⟨N,?_⟩
  intro d copies _ P bits K child L hm X hX hc input moved
  apply choose_motions input moved (sampleProb (d+2) n)
    (fun i s => ((sampleProb_probability (d+2) n i).1 s).le) (fun i => (sampleProb_probability _ _ i).2)
    (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hX)
  intro i s
  exact (H d child L hm i s).trans (pow_le_pow_left₀
    (mul_nonneg (Nat.cast_nonneg N) (child i).nonneg.2) (mul_le_mul_of_nonneg_left (hc i) (Nat.cast_nonneg N)) 2)

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenRetainedLoad
section
/-!
# Retained records of moved child packs

A common sampled permutation, word tuple and deck translation move all sites
of each child. Its public records, prior boxes and expanded payload reach
only boundedly many source tiles per destination tile. Disjoint union adds
the resulting child costs, including separate external port intervals.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Cover Cover.Frame Crossing Epoch Framed Hecke Packing Finset
open scoped Classical BorderVNP.Epoch.Cube

/-- Exact per-tile count of a disjoint parallel union, for any tile test on
its sites. Old boxes, both cable ends, and all external intervals are counted
in their own constituent. -/
theorem parallel_localRecords {D k : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {K : Type*}
    (input : Fin k → Pack D P bits K) (ex : Bool) (prior payload : ∀ i, (input i).layout.Site → ℕ)
    (test : ∀ i, (input i).layout.Site → Prop) :
    localRecords (parallelPacks input).layout ex (fun v => prior v.1 v.2) (fun v => payload v.1 v.2)
      (fun v => test v.1 v.2) = ∑ i, localRecords (input i).layout ex (prior i) (payload i) (test i) := by
  let box (v : Σ i, (input i).layout.Site) := if test v.1 v.2 then boxCost ex (prior v.1 v.2) (payload v.1 v.2) else 0
  let src (c : Σ i, (input i).layout.Edge) := if test c.1 ((input c.1).layout.src c.2) then
    recordCost ex ((input c.1).layout.width c.2) else 0
  let dst (c : Σ i, (input i).layout.Edge) := if test c.1 ((input c.1).layout.dst c.2) then
    recordCost ex ((input c.1).layout.width c.2) else 0
  let port (x : Fin k × P) := if test x.1 ((input x.1).layout.attach x.2) then recordCost ex (bits x.2) else 0
  change (∑ v, box v) + (∑ c, src c) + (∑ c, dst c) + (∑ x, port x) = _
  rw [Fintype.sum_sigma,Fintype.sum_sigma,Fintype.sum_sigma,Fintype.sum_prod_type]
  simp only [localRecords,testedWidth,sum_add_distrib]
  rfl

private theorem cast_local_cap {D l d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {K : Type*}
    {I : Type} [Fintype I] (p : PlacedPack D P bits K I d) (hl : d+1 = l) (hpos : 0 < l)
    (prior payload : p.pack.layout.Site → ℕ) (ex : Bool) (M : ℕ)
    (h : ∀ t, localRecords p.pack.layout ex prior payload (fun v => productTileName d (p.site v) = t) ≤ M) :
    ∀ t, localRecords p.pack.layout ex prior payload
      (fun v => (fun k => addressAt l hpos (levelCast hl (p.site v) k)) = t) ≤ M := by
  subst l; exact h

namespace PreparedBins

/-- Uniform per-tile cap after the selected motions of all children, before
splitting their cables. Both record modes use the very same physical motions,
with a linear factor in the number of children. -/
theorem moved_children_localRecords (D n : ℕ) :
    ∃ C : ℕ, ∀ d {k : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {K : Type*}
      (child : Fin k → PlacedPack D P bits K (Cube D) ((d+1)+2*n))
      (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+2) n)
      (prior payload : ∀ i, (child i).pack.layout.Site → ℕ) (ex : Bool) (M : ℕ),
      (∀ i t, localRecords (child i).pack.layout ex (prior i) (payload i)
        (fun v => productTileName ((d+1)+2*n) ((child i).site v) = t) ≤ M) →
      ∀ t, localRecords (parallelPacks fun i => (child i).pack).layout ex
        (fun v => prior v.1 v.2) (fun v => payload v.1 v.2)
        (fun v => productTileName (d+1) (movedOld (fun i => (child i).pack) ω
          (childSites (d := d+1) (n := n) child) v) = t) ≤ C*k*M := by
  obtain ⟨C,hC⟩ := final_round_record_bounds n (Cube D)
  refine ⟨C,?_⟩
  intro d k P _ bits K child ω prior payload ex M hc t
  let input := fun i => (child i).pack
  let x := childSites (d := d+1) (n := n) child
  let out (i : Fin k) (v : (input i).layout.Site) := productTileName (d+1) (sampleMove (ω i) (x i v)) = t
  have bound (i : Fin k) : localRecords (input i).layout ex (prior i) (payload i) (out i) ≤ C*M := by
    let s := ω i
    let g (j : Cube D) := gammaSL 1 (s.2.2 j).out * wordMatrix s.2.1 j
    let hg : ∀ j, Clears (g j) n := sample_clears s
    let y (v : (input i).layout.Site) : SurfaceHost (Cube D) (d+2+2*n) := WithLp.toLp 2 (fun j => x i v (s.1 j))
    have hold (u) : localRecords (input i).layout ex (prior i) (payload i)
        (fun v => (fun j => addressAt (d+2+2*n) (by omega) (y v j)) = u) ≤ M := by
      let a (v : (input i).layout.Site) (j : Cube D) := addressAt (d+2+2*n) (by omega) (x i v j)
      have test : (fun v => (fun j => a v (s.1 j)) = u) = fun v => a v = u ∘ s.1.symm := by
        funext v; apply propext
        constructor
        · intro he; funext j
          simpa [Function.comp_def] using congrFun he (s.1.symm j)
        · intro he; funext j
          simpa [Function.comp_def] using congrFun he (s.1 j)
      change localRecords _ _ _ _ (fun v => (fun j => a v (s.1 j)) = u) ≤ M
      rw [test]
      exact cast_local_cap (child i) (Nat.add_right_comm (d+1) (2*n) 1) (by omega) _ _ _ _ (hc i) _
    have H := hC d g hg (input i).layout y (prior i) (payload i) ex M hold t
    simp only [surfaceAddress_roundedSite] at H
    exact H
  calc
    _ = ∑ i, localRecords (input i).layout ex (prior i) (payload i) (out i) :=
      parallel_localRecords input ex prior payload out
    _ ≤ ∑ _i : Fin k, C*M := sum_le_sum fun i _ => bound i
    _ = _ := by simp [Nat.mul_left_comm,Nat.mul_assoc]

end PreparedBins

end Shortening

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenRetainedLoadStep
section
/-!
# Retained records of a chosen shortening step

The prior records and private payload are attached to the actual sites of the
histogram-selected output. The sewing bound uses all records of the moved input,
including both ends of uncharged cables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PlacedStep

open Crossing Cover Epoch SeedIntervals CombiningStep Packing
open scoped Classical

variable {D m d d' k : ℕ} [NeZero D] {K : Type*} [Field K] {I B P : Type}
    [Fintype I] [Fintype B] [Fintype P] {bits : P → ℕ}
    {child : Fin k → PlacedPack D P bits K I d} (s : PlacedStep m B d' child)
    (e : PaidIdentity K D m) (q : s.Index e)

/-- Prior records on retained input sites of this particular output histogram. -/
noncomputable def resultPrior (prior : ∀ i, (child i).pack.layout.Site → ℕ) :
    (s.result e q).pack.layout.Site → ℕ :=
  let p := parallelPacks fun i => (child i).pack
  sewnPrior e (blocks p.layout s.bin s.perm m) (p := pieces (m := m) p s.bin s.perm)
    (partition p.layout s.bin s.perm m) (bundle p.layout s.bin s.perm m s.positive) q
    (fun v => prior v.1 v.2)

/-- Retained private data and the new term-table uses in this output histogram. -/
noncomputable def resultPayload (payload : ∀ i, (child i).pack.layout.Site → ℕ) :
    (s.result e q).pack.layout.Site → ℕ :=
  let p := parallelPacks fun i => (child i).pack
  sewnPayload e (blocks p.layout s.bin s.perm m) (p := pieces (m := m) p s.bin s.perm)
    (partition p.layout s.bin s.perm m) (bundle p.layout s.bin s.perm m s.positive) q
    (fun v => payload v.1 v.2)

/-- Output cost in the actual tile containing each site, in descriptor or expanded mode. -/
noncomputable def resultLocalRecords (expanded : Bool)
    (prior payload : ∀ i, (child i).pack.layout.Site → ℕ) (o : I → Deck (d'+1)) : ℕ :=
  localRecords (s.result e q).pack.layout expanded (s.resultPrior e q prior) (s.resultPayload e q payload)
    (fun v => productTileName d' ((s.result e q).site v) = o)

/-- A fixed sewing constant controls the records of every chosen profile once the
tile cap on the moved disjoint union is known. The midpoint and center conditions
are exactly those satisfied by the prepared-bin placements. -/
theorem placed_result_localRecords (hm : 0 < m) (h ν : ℝ) (hh : 0 ≤ h) (hν : 0 ≤ ν) :
    ∃ C : ℕ, ∀ {d d' k : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
      (child : Fin k → PlacedPack D P bits K I d) (s : PlacedStep m B d' child),
      s.placed.fits _ s.bin s.perm s.positive h ν →
      ∀ oldMid : (parallelPacks fun i => (child i).pack).layout.Edge → SurfaceHost I (d'+1),
      (∀ c a, s.bin c = some a → a.1 = productTileName d' (oldMid c) ∧
        dist (oldMid c) (s.placed.old ((parallelPacks fun i => (child i).pack).layout.src c)) ≤
          dist (s.placed.old ((parallelPacks fun i => (child i).pack).layout.src c))
            (s.placed.old ((parallelPacks fun i => (child i).pack).layout.dst c)) / 2) →
      (∀ a, (s.perm 0 a).1 = productTileName d' (s.placed.project a (s.placed.chart a).center)) →
      ∀ (q : s.Index e) (expanded : Bool) (prior payload : ∀ i, (child i).pack.layout.Site → ℕ) (M : ℕ),
      (∀ o, localRecords (parallelPacks fun i => (child i).pack).layout expanded
        (fun v => prior v.1 v.2) (fun v => payload v.1 v.2) (fun v => productTileName d' (s.placed.old v) = o) ≤ M) →
      ∀ o, 1 + s.resultLocalRecords e q expanded prior payload o ≤ C * (1+M) := by
  obtain ⟨C,cap⟩ := physical_quotient_record_cap (I := I) (B := B) e hm h ν hh hν
  refine ⟨C,?_⟩
  intro d d' k P _ bits child s fits mid hmid hctr q ex prior payload M hmoved o
  exact cap d' _ s.bin s.perm s.positive s.placed fits mid hmid hctr q ex _ _ M hmoved o

end Shortening.PlacedStep

namespace Shortening.PreparedBins

open Crossing Epoch Cover Cover.Frame Hecke Framed PackMotions CombiningStep Packing
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K]
    {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
    (e : PaidIdentity K D m)

/-- Prepared labels and the chosen whole-pack samples discharge the midpoint and
center hypotheses for the record cap of every actual output histogram. -/
theorem placed_result_localRecords (hm : 0 < m) {ν : ℝ} (hh : 0 ≤ h) (hν : 0 ≤ ν) :
    ∃ C : ℕ, ∀ {d n k : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
      (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n)),
      let input := fun i => (child i).pack
      let active := fun i => (child i).active
      let sites := childSites child
      ∀ (L : Labels B input active sites) (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n)
        (g : Placement (m := m) (parallelPacks input) (jointBin input (B.tag input active L.kind L.lift) ω)
          (CanonicalPlacement.perm (fun t : B.types => t.val.radius) B.chart) (Cube D) (SurfaceHost (Cube D) (d+1))),
      g.old = movedOld input ω sites →
      g.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart →
      g.project = (fun a => tileProject a.1) →
      g.fits _ _ _ (fun _ => true) h ν →
      let step := B.placedStep child L ω g
      ∀ (q : step.Index e) (expanded : Bool) (prior payload : ∀ i, (child i).pack.layout.Site → ℕ) (M : ℕ),
      (∀ o, localRecords (parallelPacks input).layout expanded (fun v => prior v.1 v.2)
        (fun v => payload v.1 v.2) (fun v => productTileName d (movedOld input ω sites v) = o) ≤ M) →
      ∀ o, 1 + step.resultLocalRecords e q expanded prior payload o ≤ C * (1+M) := by
  obtain ⟨C,cap⟩ := PlacedStep.placed_result_localRecords (I := Cube D) (B := B.Bin) e hm h ν hh hν
  refine ⟨C,?_⟩
  intro d n k P _ bits child input active sites L ω g hold hchart hproject fits step q ex prior payload M hload o
  obtain ⟨mid,addr,hmid,hctr⟩ := B.physical_midpoints input active sites L ω g hold hchart hproject
  apply cap child step fits mid (fun c a hc => (hmid c a hc).2) hctr q ex prior payload M _ o
  intro t
  change localRecords (parallelPacks input).layout ex _ _ (fun v => productTileName d (g.old v) = t) ≤ M
  rw [hold]
  exact hload t

/-- The records of the actual chosen profile are bounded directly in terms of
the largest input tile load. The constant is fixed before the cover depth, the
fan-in, the input packs and all the sampled motions and histograms. -/
theorem result_localRecords_of_children (n : ℕ) (hm : 0 < m) {ν : ℝ} (hh : 0 ≤ h) (hν : 0 ≤ ν) :
    ∃ C : ℕ, ∀ d {k : ℕ} [NeZero k] {P : Type} [Fintype P] {bits : P → ℕ}
      (child : Fin k → PlacedPack D P bits K (Cube D) ((d+1)+2*n)),
      let input := fun i => (child i).pack
      let active := fun i => (child i).active
      let sites := childSites child
      ∀ (L : Labels B input active sites) (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+2) n)
        (g : Placement (m := m) (parallelPacks input) (jointBin input (B.tag input active L.kind L.lift) ω)
          (CanonicalPlacement.perm (fun t : B.types => t.val.radius) B.chart) (Cube D) (SurfaceHost (Cube D) (d+2))),
      g.old = movedOld input ω sites →
      g.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart →
      g.project = (fun a => tileProject a.1) →
      g.fits _ _ _ (fun _ => true) h ν →
      let step := B.placedStep child L ω g
      ∀ (q : step.Index e) (expanded : Bool) (prior payload : ∀ i, (child i).pack.layout.Site → ℕ) (M : ℕ),
      (∀ i t, localRecords (child i).pack.layout expanded (prior i) (payload i)
        (fun v => productTileName ((d+1)+2*n) ((child i).site v) = t) ≤ M) →
      ∀ o, 1 + step.resultLocalRecords e q expanded prior payload o ≤ C * k * (1+M) := by
  obtain ⟨C,cap⟩ := B.placed_result_localRecords e hm hh hν
  obtain ⟨N,move⟩ := moved_children_localRecords D n
  refine ⟨C*(1+N),?_⟩
  intro d k _ P _ bits child input active sites L ω g hold hchart hproject fits step q ex prior payload M hin o
  have moved := move d child ω prior payload ex M hin
  have bound := cap child L ω g hold hchart hproject fits q ex prior payload (N*k*M) moved o
  have hk : 1 ≤ k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hbase : 1 ≤ (1+N)*k := by simpa using Nat.mul_le_mul (show 1 ≤ 1+N by omega) hk
  have hinc : N*k ≤ (1+N)*k := Nat.mul_le_mul_right k (by omega)
  calc
    _ ≤ C * (1+N*k*M) := bound
    _ ≤ C * ((1+N)*k + (1+N)*k*M) :=
      Nat.mul_le_mul_left C (Nat.add_le_add hbase (Nat.mul_le_mul_right M hinc))
    _ = _ := by ring

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPreparedPlacement
section
/-!
# Mean coverage of the actual physically fitted parallel pack

The preparation controls every sufficiently deep cover and every whole-pack
sample. Physical slots are classified with exactly the same bins whose
finite-sample means enter the first quantitative shortening estimate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Crossing Epoch Cover Cover.Frame Hecke Framed Packing PackMotions CombiningStep Set Filter
open scoped Classical Topology BorderVNP.Epoch.Cube

variable {D : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
variable (B : PreparedBins D S h η) {copies d n : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
variable (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
variable (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) d)

variable [NeZero D]

set_option maxHeartbeats 900000 in
/-- A word cutoff is chosen for the prepared catalog and a depth cutoff for the short
scale. For every finite input at these levels, the exact sampled-bin partition gives
a fitted physical placement and half coverage by the true mean, simultaneously for
all whole-pack samples. -/
theorem eventually_fitted {ν : ℝ} (hh : 0 ≤ h) (hη : η ≤ ν/4) :
    ∀ᶠ n in atTop, ∃ l, ∀ d ≥ l, ∀ {copies m : ℕ} {P : Type} {bits : P → ℕ}
      (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
      (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) ((d+1)+2*n))
      (L : Labels B input active sites) (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) (d+1) n),
      let mb := B.tag (d := d+1) (n := n) input active L.kind L.lift
      let bin := jointBin input mb ω
      let perm := CanonicalPlacement.perm (fun t : B.types => t.val.radius) B.chart (T := Cube D → Deck (d+1))
      ∃ g : Placement (m := m) (parallelPacks input) bin perm (Cube D) (SurfaceHost (Cube D) (d+1)),
        g.old = movedOld input ω sites ∧
        g.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart ∧
        g.project = (fun a => tileProject a.1) ∧
        g.fits (parallelPacks input) bin perm (fun _ => true) h ν ∧
        (g.input (parallelPacks input) bin perm / copies) / 2 ≤ matchedLength perm (fun a => 2*(g.chart a).radius)
          (binMean input mb (sampleProb (d+1) n)) := by
  have mix := eventually_catalog_half (D := D) (I := Cube D) (fun t : B.types => speed t.val)
    B.length (fun t => (B.chart t).code) (fun t => (B.chart t).perm) (fun t b => (B.regular t b).1)
    (fun t b => (B.regular t b).2) B.invariant (fun t => mul_nonneg (by norm_num) t.val.positive.le)
  obtain ⟨l,hl⟩ := eventually_length (I := Cube D) (2*h) (by linarith)
  obtain ⟨lR,hR⟩ := parallel_realizes (D := D) (K := K) (S := B.types) (2*h) (by linarith)
  filter_upwards [mix] with n hn
  refine ⟨max l lR,?_⟩
  intro d hd copies m P bits input active sites L ω mb bin perm
  let r := fun t : B.types => t.val.radius
  let shape := fun w : Active input active => (L.kind w).val
  let data := parallelData input active L.kind shape L.lift ω
  let old := movedOld input ω sites
  let p := parallelPacks input
  have hs (w : Active input active) : productProjection _ (translatePoint (L.lift w) (shape w).ends.1) =
      sites w.1 ((input w.1).layout.src w.2.val) := by
    exact L.src w
  have ht (w : Active input active) : productProjection _ (translatePoint (L.lift w) (shape w).ends.2) =
      sites w.1 ((input w.1).layout.dst w.2.val) := by
    exact L.dst w
  have short (w : Active input active) : 2*(shape w).radius ≤ 2*h :=
    mul_le_mul_of_nonneg_left (B.short _ (L.kind w).property) (by norm_num)
  have lens (w : Active input active) (s : PackSample (lattice 1) elliptic (Cube D) (d+1) n) :
      dist (sampleMove s (sites w.1 ((input w.1).layout.src w.2.val)))
        (sampleMove s (sites w.1 ((input w.1).layout.dst w.2.val))) = B.length (L.kind w) := by
    rw [←hs w,←ht w]
    exact hl (d+1) (by omega) n _ _ _ (short w)
  have re := hR (d+1) (by omega) n copies input active L.kind shape L.lift ω r sites (fun _ => rfl) short hs ht
  have hbin : CanonicalPlacement.bin r B.chart p data = bin :=
    parallel_bin input active L.kind shape L.lift ω r B.chart
  have fitted := CanonicalPlacement.exists_placement (m := m) r B.chart p data old tileProject
    tileProject_nonexpanding re (fun t => ⟨t.val.positive.le,B.short _ t.property⟩) hη
  rw [hbin] at fitted
  obtain ⟨g,hg,hc,hp,hfit⟩ := fitted
  refine ⟨g,hg,hc,hp,hfit,?_⟩
  have he := hn input active L.kind (d+1) (fun w => sourceFrame (shape w) (L.lift w))
    (fun w => movedCarry (shape w) (L.lift w)) (fun i s v => sampleMove s (sites i v)) ω lens
  let mean := binMean input mb (sampleProb (d+1) n)
  let leng : (Cube D → Deck (d+1)) × B.Bin → ℝ := catalogLength B.length (d+1)
  change chargedLength p.layout old (fun c => (bin c).isSome) / copies / 2 ≤ matchedLength perm leng mean at he
  have leftEq : g.input p bin perm = chargedLength p.layout old (fun c => (bin c).isSome) :=
    congrArg (fun place => chargedLength p.layout place (fun c => (bin c).isSome)) hg
  have rightEq : (fun a => 2*(g.chart a).radius) = leng :=
    congrArg (fun chart : (Cube D → Deck (d+1)) × B.Bin → SeedChart (Cube D) D =>
      fun a => 2*(chart a).radius) hc
  exact (congrArg (fun x : ℝ => x / copies / 2) leftEq).le.trans
    (he.trans_eq (congrArg (fun f => matchedLength perm f mean) rightEq.symm))

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenMeasuredRound
section
/-!
# The measured physical combining round

For every sufficiently long finite motion table we fix a depth floor and
two constants before choosing the fan-in or the networks. We choose a
single motion of each actual child, realize the canonical crossing, and
supply the exact geometric and count measurements for both rows of (6.3).
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Crossing Epoch Cover Cover.Frame Hecke Framed Packing PackMotions CombiningStep Filter Set
open scoped Classical Topology BorderVNP.Epoch.Cube

variable {D : ℕ} [NeZero D] {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
variable (B : PreparedBins D S h η) {K : Type*}

/-- A physical certificate for any particular labeled sample satisfying (6.2).
This form accepts the labels and the motion choices of the public reconstruction. -/
theorem eventually_measured_samples {ν : ℝ} (hh : 0 ≤ h) (hη : η ≤ ν/4) :
    ∀ᶠ n in atTop, ∃ l : ℕ, ∃ u : ℝ, 0 ≤ u ∧ ∀ d ≥ l, ∀ {k m : ℕ} (hk : 0 < k)
      {P : Type} {bits : P → ℕ} (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n)),
      let input := fun i => (child i).pack
      let active := fun i => (child i).active
      let sites := childSites child
      ∀ (L : Labels B input active sites)
        (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n)
        (v : ℝ),
        Real.sqrt (Fintype.card (Cube D → Deck (d+1))) * Real.sqrt (binEnergy fun a =>
          SeedIntervals.count (parallelPacks input).layout (jointBin input (B.tag input active L.kind L.lift) ω) a / k -
          binMean input (B.tag (d := d+1) (n := n) input active L.kind L.lift) (sampleProb (d+1) n) a) ≤
          v * PlacedStep.childMaximum child hk / Real.sqrt k →
        ∃ (g : Placement (m := m) (parallelPacks input)
          (jointBin input (B.tag input active L.kind L.lift) ω)
          (CanonicalPlacement.perm (fun t : B.types => t.val.radius) B.chart)
          (Cube D) (SurfaceHost (Cube D) (d+1))),
        g.old = movedOld input ω sites ∧
        g.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart ∧
        g.project = (fun a => tileProject a.1) ∧
        Nonempty (PlacedStep.Measurements (B.placedStep child L ω g) hk h ν u v) := by
  obtain ⟨δ,hδ,hmin⟩ := B.exists_minLength
  obtain ⟨l₀,hsample⟩ := eventually_length (I := Cube D) (2*h) (by linarith)
  filter_upwards [B.eventually_fitted (K := K) hh hη] with n fitted
  obtain ⟨l₁,fit⟩ := fitted
  refine ⟨max l₀ l₁,δ⁻¹,(inv_pos.mpr hδ).le,?_⟩
  intro d hd k m hk P bits child input active sites L ω v dev
  obtain ⟨g,hold,hchart,hproject,hfits,half⟩ :=
    fit d (by omega) (m := m) input active sites L ω
  let step := B.placedStep child L ω g
  obtain ⟨oldMid,addr,midpoint,center⟩ := B.physical_midpoints input active sites L ω g hold hchart hproject
  have hlen (w : Active input active) (s : PackSample (lattice 1) elliptic (Cube D) (d+1) n) :
      dist (sampleMove s (sites w.1 ((input w.1).layout.src w.2.val)))
        (sampleMove s (sites w.1 ((input w.1).layout.dst w.2.val))) = B.length (L.kind w) := by
    rw [← L.src w,← L.dst w]
    exact hsample (d+1) (by omega) n _ _ _
      (mul_le_mul_of_nonneg_left (B.short _ (L.kind w).property) (by norm_num))
  have norm := B.tag_mean_norm input active L.kind L.lift hδ hmin sites ω hlen
  let mean := binMean input (B.tag (d := d+1) (n := n) input active L.kind L.lift) (sampleProb (d+1) n)
  have hi : g.input (parallelPacks input) step.bin step.perm =
      chargedLength (parallelPacks input).layout (movedOld input ω sites) (fun c => (step.bin c).isSome) :=
    congrArg (fun z => chargedLength (parallelPacks input).layout z (fun c => (step.bin c).isSome)) hold
  refine ⟨g,hold,hchart,hproject,⟨{
    mean := mean
    oldMid := oldMid
    addr := addr
    keeps := B.keeps_length child L ω g hchart
    fits := hfits
    midpoint := midpoint
    center := center
    half := half
    norm := ?_
    deviation := dev
  }⟩⟩
  exact norm.trans_eq (congrArg (fun z : ℝ => δ⁻¹*(z/k)) hi.symm)

/-- The fixed cutoffs and quantitative factors for a whole physical K-way step.
Each output is the concrete placement in the public prepared charts, and its
certified measurements refer to that very placement. -/
theorem eventually_measured {ν : ℝ} (hh : 0 ≤ h) (hη : η ≤ ν/4) :
    ∀ᶠ n in atTop, ∃ l : ℕ, ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ ∀ d ≥ l, ∀ {k m : ℕ} (hk : 0 < k)
      {P : Type} {bits : P → ℕ} (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n)),
      (∀ i w, Catalog.relative (d+2*n) ((child i).site w) ∈ S) →
      (∀ i c, (child i).charged c = true →
        dist ((child i).site ((child i).pack.layout.src c)) ((child i).site ((child i).pack.layout.dst c)) ≤ 2*h) →
      (∀ i c, (child i).active c = true →
        dist ((child i).midpoint c) ((child i).site ((child i).pack.layout.src c)) ≤
          dist ((child i).site ((child i).pack.layout.src c)) ((child i).site ((child i).pack.layout.dst c))/2) →
      let input := fun i => (child i).pack
      let active := fun i => (child i).active
      let sites := childSites child
      ∃ (L : Labels B input active sites)
        (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n)
        (g : Placement (m := m) (parallelPacks input)
          (jointBin input (B.tag input active L.kind L.lift) ω)
          (CanonicalPlacement.perm (fun t : B.types => t.val.radius) B.chart)
          (Cube D) (SurfaceHost (Cube D) (d+1))),
        g.old = movedOld input ω sites ∧
        g.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart ∧
        g.project = (fun a => tileProject a.1) ∧
        Nonempty (PlacedStep.Measurements (B.placedStep child L ω g) hk h ν u v) := by
  filter_upwards [B.eventually_measured_samples (K := K) hh hη] with n sample
  obtain ⟨l₁,u,hu,cert⟩ := sample
  obtain ⟨N,choose⟩ := B.choose_child_samples n
  refine ⟨max 1 l₁,u,N,hu,Nat.cast_nonneg _,?_⟩
  intro d hd k m hk P bits child hc hshort hmid input active sites
  cases d with
  | zero => omega
  | succ d =>
    have : NeZero k := ⟨Nat.ne_of_gt hk⟩
    obtain ⟨L⟩ := B.exists_childLabels child hc hshort
    let X := PlacedStep.childMaximum child hk
    have hX (i : Fin k) : (child i).concentration ≤ X := Finset.le_sup' (s := (Finset.univ : Finset (Fin k)))
      (fun i => (child i).concentration) (Finset.mem_univ i)
    obtain ⟨ω,dev⟩ := choose d child L hmid X (((child ⟨0,hk⟩).nonneg.2).trans (hX ⟨0,hk⟩)) hX
    exact ⟨L,ω,cert (d+1) (by omega) hk child L ω N dev⟩

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPreparedDeckTransport
section
/-!
# Exact deck transport for prepared geometric bin counts

A whole-pack motion sends its old tile to the tile obtained by left
multiplication by its deck translation. Reading a bank at the new tile
therefore uses the inverse translation on the old address. The same
identity identifies the rational circuit mean with the actual geometric
sample law, including the speed permutation and all the Hecke words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Cover Cover.Frame Hecke Crossing Epoch PackMotions Packing SeedIntervals PackedDeckMean PackedDeckEnergy
open scoped Classical BorderVNP.Epoch.Cube

variable {D d n copies q m : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
    {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
    (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
    (kind : Active input active → B.types) (lift : Active input active → Cube D → gamma 1)

/-- Count covariance under the left posttranslation in the actual sample tag. -/
theorem translated_count (i : Fin copies) (c : MotionCandidate (lattice 1) elliptic (Cube D) n)
    (t g : Cube D → Deck d) (b : B.Bin) :
    count (input i).layout (B.tag input active kind lift i (c.1,c.2,t)) (g,b) =
    count (input i).layout (B.tag input active kind lift i (c.1,c.2,1)) (t⁻¹*g,b) := by
  simp only [count_eq_sum]
  apply Finset.sum_congr rfl
  intro edge _
  by_cases ha : active i edge = true
  · simp [tag,sampledBin,ha,sampleAddress,shiftedAddress,Prod.ext_iff,eq_inv_mul_iff_mul_eq]
  · simp [tag,sampledBin,ha]

variable (enum : Fin q ≃ Cube D) (index : Fin m ≃ MotionCandidate (lattice 1) elliptic (Cube D) n)

/-- The finite array's actual candidate counts, before the deck pullback. -/
noncomputable def deckCounts (i : Fin copies) (j : Fin m) (b : B.Bin) (g : Fin q → Deck d) : ℕ :=
  count (input i).layout (B.tag input active kind lift i ((index j).1,(index j).2,1)) (g ∘ enum.symm,b)

/-- Turn the array's pullback into the corresponding forward physical posttranslation. -/
def deckSample (s : Fin m × (Fin q → Deck d)) : PackSample (lattice 1) elliptic (Cube D) d n :=
  ((index s.1).1,(index s.1).2,(s.2 ∘ enum.symm)⁻¹)

/-- Counts from the selected samples add up exactly to the updated circuit bank. -/
theorem joint_deck_count (choice : Fin copies → Fin m) (deck : Fin copies → Fin q → Deck d)
    (g : Fin q → Deck d) (b : B.Bin) :
    count (parallelPacks input).layout (jointBin input (B.tag input active kind lift)
      (fun i => deckSample enum index (choice i,deck i))) (g ∘ enum.symm,b) =
      ∑ i, B.deckCounts input active kind lift enum index i (choice i) b (deck i*g) := by
  rw [joint_count]
  apply Finset.sum_congr rfl
  intro i _
  have eq := B.translated_count input active kind lift i (index (choice i))
    ((deck i ∘ enum.symm)⁻¹) (g ∘ enum.symm) b
  rw [inv_inv] at eq
  exact eq

private theorem mean_reindex {J T G H : Type*} [Fintype J] [Group G] [Group H] [Fintype G] [Fintype H]
    (e : G ≃ H) (prob : J → ℚ) (C : J → T → H → ℕ) (b : T) (x : H) :
    mean prob C b x = mean prob (fun j t g => C j t (e g)) b 1 := by
  rw [mean_eq,mean_eq]
  apply Finset.sum_congr rfl
  intro j _
  rw [e.sum_comp (fun z => (C j b z : ℚ)),Fintype.card_congr e]

private theorem indexed_mean {I T : Type} [Fintype I] [inst : DecidableEq I]
    (label : Fin m ≃ MotionCandidate (lattice 1) elliptic I n)
    (C : Fin m → T → (I → Deck d) → ℕ) (b : T) (x : I → Deck d) :
    (∑ s : PackSample (lattice 1) elliptic I d n, packWeight (lattice 1) elliptic s *
      (C (label.symm (s.1,s.2.1)) b (s.2.2⁻¹*x) : ℚ)) =
      mean (fun j => motionProbability (lattice 1) elliptic (label j)) C b x := by
  have he : inst = fun _ _ => Classical.propDecidable _ := Subsingleton.elim _ _
  subst inst
  exact indexed_pack_mean_eq (lattice 1) elliptic label C b x

/-- The actual geometric bin mean, after reindexing the coordinate and candidate
sets, is the average of the circuit's real motion means. -/
theorem deck_binMean (g : Fin q → Deck d) (b : B.Bin) :
    binMean input (B.tag (d := d) (n := n) input active kind lift) (sampleProb d n) (g ∘ enum.symm,b) =
      (∑ i, motionMean (motionWeight (fun _ => fun j => motionProbability (lattice 1) elliptic (index j)))
        (moved (B.deckCounts input active kind lift enum index)) i (g,b)) / copies := by
  let C (i : Fin copies) (j : Fin m) (b : B.Bin) (x : Cube D → Deck d) :=
    count (input i).layout (B.tag input active kind lift i ((index j).1,(index j).2,1)) (x,b)
  let prob (j : Fin m) := motionProbability (lattice 1) elliptic (index j)
  let key := enum.arrowCongr (Equiv.refl (Deck d))
  unfold binMean
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have total : (∑ s : PackSample (lattice 1) elliptic (Cube D) d n,
      packWeight (lattice 1) elliptic s *
        (count (input i).layout (B.tag input active kind lift i s) (g ∘ enum.symm,b) : ℚ)) =
      mean prob (C i) b (g ∘ enum.symm) := by
    refine Eq.trans ?_ (indexed_mean index (C i) b (g ∘ enum.symm))
    apply Finset.sum_congr rfl
    rintro ⟨π,v,t⟩ _
    congr 2
    have hj := index.apply_symm_apply (π,v)
    simpa only [C,hj] using B.translated_count input active kind lift i (π,v) t (g ∘ enum.symm) b
  have changeKey := mean_reindex key prob (C i) b (g ∘ enum.symm)
  rw [changeKey] at total
  have realTotal := congrArg ((↑) : ℚ → ℝ) total
  simp only [Rat.cast_sum,Rat.cast_mul,Rat.cast_natCast] at realTotal
  exact realTotal.trans (mean_cast (fun _ => prob) (B.deckCounts input active kind lift enum index) i (g,b))

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenCatalogFixed
section
/-!
# A successor catalog at the fixed epoch cap

A charged input segment of length at most twice the chart scale produces
only charged segments obeying that very same cap. The finite successor
catalog and its positive minimum are selected uniformly at the fixed cap.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Catalog

open Crossing Cover Epoch CombiningStep Set
open scoped Classical

variable {I : Type*} [Fintype I] {D m : ℕ} [NeZero D] {K : Type*} [Field K]

/-- The successor catalog and its positive lower length cutoff hold uniformly
through every actual histogram branch. All data in the conclusion are chosen
before the quotient level, fan-in, site records and histogram counts. -/
theorem prepared_step_preserving_cap (pat : Pattern I D) (initial : Finset (HyperbolicHost I)) (e : PaidIdentity K D m)
    (h ν : ℝ) (hν : ν ≤ 4) :
    ∃ V : Set (SegmentType I), V.Finite ∧ ∃ μ : ℝ, 0 < μ ∧
      ∀ {P : Type*} {bits : P → ℕ} {A : Type} [Fintype A]
        (p : Pack D P bits K) (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
        (positive : p.layout.Edge → Bool) (d : ℕ)
        (g : Placement (m := m) p bin perm I (SurfaceHost I (d+1))),
        PublicPlacement pat initial p bin perm d g →
        (∀ c, (bin c).isSome = true → dist (g.old (p.layout.src c)) (g.old (p.layout.dst c)) ≤ 2*h) →
        g.fits p bin perm positive h ν → ∀ q : Counts e p bin perm,
        let out := physical p bin perm e positive q
        let z := g.postSites p bin perm e positive q
        (∀ v : out.Site, relative d (z v) ∈ pat.nextSites e initial) ∧
        ∀ c : out.Edge, postMask p bin perm e positive q c = true →
          dist (z (out.src c)) (z (out.dst c)) ≤ 2*h ∧
          (z (out.src c) ≠ z (out.dst c) → μ ≤ dist (z (out.src c)) (z (out.dst c)) ∧
            ∃ v ∈ V, Realizes (z (out.src c)) (z (out.dst c)) v.ends) := by
  obtain ⟨V,hV,seg⟩ := finite_segments (pat.nextSites e initial).finite_toSet (2*h)
  obtain ⟨μ,hμ,hmin⟩ := minimum_length hV
  refine ⟨V,hV,μ,hμ,?_⟩
  intro P bits A _ p bin perm positive d g data oldLen fits q out z
  have sites := actual_sites e p bin perm positive d pat initial g q data.copyMotion data.oldLift
    data.oldDeck data.oldType data.moved data.code data.chartEq data.deck data.projects
  have lengths := preserved_wire_cap e p bin perm positive g hν fits oldLen q
  refine ⟨sites,?_⟩
  intro c hc
  have hlen := lengths c hc
  refine ⟨hlen,?_⟩
  intro hne
  obtain ⟨v,hv,hxy⟩ := seg d _ _ (sites (out.src c)) (sites (out.dst c)) hne hlen
  exact ⟨hmin d _ _ v hv hxy,v,hv,hxy⟩

end Shortening.Catalog

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochRoundPlacedFinish
section
/-!
# Rounding the last physical node of a shortening epoch

The charge mask in the rounding estimate contains precisely the positive
charged segments, including all and only the midpoint records used by the
physical node. Every sewn output has the canonical quotient midpoints needed
by this identification.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PlacedPack

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch BorderVNP.Epoch.Round CombiningStep Finset
open scoped Classical

variable {D d : ℕ} {I : Type} [Fintype I] {P : Type} {R : Type*} {bits : P → ℕ} (p : PlacedPack D P bits R I d)

/-- Geometrically coincident edges have zero weighted length. -/
theorem positive_length : chargedLength p.pack.layout p.site p.active = p.length := by
  unfold chargedLength length
  apply sum_congr rfl
  intro e _
  by_cases h : p.site (p.pack.layout.src e) = p.site (p.pack.layout.dst e)
  · simp [active,h]
  · simp [active,h]

/-- The output midpoints are the quotient midpoints used by the rounding estimate. -/
def canonical : Prop := ∀ e, p.midpoint e = surfaceMidpoint
  (p.site (p.pack.layout.src e)) (p.site (p.pack.layout.dst e))

/-- The output charge mask and exact quotient midpoints identify the recurrence's X with the
tile concentration on which the final rounding estimate acts. -/
theorem final_coordinates {l : ℕ} (η : d+1 = l) (hc : p.canonical) :
    chargedLength p.pack.layout (levelCast η ∘ p.site) p.active = p.length ∧
    tileConcentration (midpointMass (by omega) (levelCast η ∘ p.site) p.active) = p.concentration := by
  subst l
  refine ⟨p.positive_length,?_⟩
  have h := p.active_midpoint_concentration p.active p.active_iff
  have hm (e : Wires p.pack p.active) : p.midpoint e.val =
      surfaceMidpoint (p.site (p.pack.layout.src e.val)) (p.site (p.pack.layout.dst e.val)) := hc e.val
  simp_rw [hm] at h
  convert! h using 1

end Shortening.PlacedPack

namespace Shortening.PlacedStep

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch
variable {D m k d d' : ℕ} {I : Type} [Fintype I] [NeZero D] {P B : Type} [Fintype B] {bits : P → ℕ} {K : Type*} [Field K]
    {child : Fin k → PlacedPack D P bits K I d} (s : PlacedStep m B d' child)
    (e : PaidIdentity K D m)

/-- The final physical node satisfies the midpoint convention on every attained histogram. -/
theorem result_canonical (i : s.Index e) : (s.result e i).canonical := fun _ => rfl

end Shortening.PlacedStep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPreparedCatalog
section
/-!
# The finite successor catalog of the sampled physical children

The next relative site set depends on the word cutoff, the canonical seed
charts and the paid identity. It is valid for every input pack and every
attained joint histogram at every level. All output wires satisfy the same
short-wire cap used to construct the input charts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Cover Cover.Frame Hecke Epoch Framed Crossing PackMotions CombiningStep Packing
open scoped Classical

variable {D m d n k : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
    {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)

/-- The prepared bins determine the relative sites for the following round before
the level, fan-in, children or selector values are specified. -/
noncomputable def successorSites (n : ℕ) (e : PaidIdentity K D m) : Finset (HyperbolicHost (Cube D)) :=
  (publicPattern (fun t : B.types => t.val.radius) B.chart n).nextSites e S

variable (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n))
    (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n)
    (g : Placement (m := m) (parallelPacks fun i => (child i).pack)
      (jointBin (fun i => (child i).pack)
        (B.tag (d := d+1) (n := n) (fun i => (child i).pack) (fun i => (child i).active) L.kind L.lift) ω)
      (CanonicalPlacement.perm (fun t : B.types => t.val.radius) B.chart) (Cube D) (SurfaceHost (Cube D) (d+1)))

private theorem cast_projection {I : Type} {a l : ℕ} (hl : a = l) (x : HyperbolicHost I) :
    levelCast hl (productProjection a x) = productProjection l x := by cases hl; rfl

private theorem result_bounds {a l k : ℕ} {I : Type} [Fintype I] [inst : DecidableEq I] {A : Type} [Fintype A]
    (children : Fin k → PlacedPack D P bits K I l)
    (s : PlacedStep m A a children) (e : PaidIdentity K D m) (q : s.Index e)
    (next : Finset (HyperbolicHost I)) (cap : ℝ) :
    let p := parallelPacks (fun i => (children i).pack)
    let N := physical p s.bin s.perm e s.positive q
    let site := s.placed.postSites p s.bin s.perm e s.positive q
    (∀ v : N.Site, Catalog.relative a (site v) ∈ next) →
    (∀ c : N.Edge, postMask p s.bin s.perm e s.positive q c = true →
      dist (site (N.src c)) (site (N.dst c)) ≤ cap) →
    let out := s.result e q
    (∀ v, Catalog.relative a (out.site v) ∈ next) ∧
      ∀ c, out.charged c = true → dist (out.site (out.pack.layout.src c)) (out.site (out.pack.layout.dst c)) ≤ cap := by
  have he : inst = (fun _ _ => Classical.propDecidable _) := Subsingleton.elim _ _
  subst inst
  intro p N site sites lens out
  dsimp only [out,PlacedStep.result,CombiningStep.output,seedOutput]
  dsimp only [site,N,p,physical,sewnProfile] at sites lens
  exact ⟨sites,lens⟩

set_option maxHeartbeats 1600000 in
/-- The finite catalog and fixed length cap of every physical output of the prepared step. -/
theorem result_catalog (e : PaidIdentity K D m)
    (sitesMem : ∀ i v, Catalog.relative (d+2*n) ((child i).site v) ∈ S)
    (hold : g.old = movedOld (fun i => (child i).pack) ω (childSites child))
    (hchart : g.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart)
    (hproject : g.project = fun a => tileProject a.1) {ν : ℝ} (hν : ν ≤ 4)
    (fits : g.fits _ _ _ (fun _ => true) h ν) (q : (B.placedStep child L ω g).Index e) :
    let out := (B.placedStep child L ω g).result e q
    (∀ v, Catalog.relative d (out.site v) ∈ B.successorSites n e) ∧
    ∀ c, out.charged c = true → dist (out.site (out.pack.layout.src c)) (out.site (out.pack.layout.dst c)) ≤ 2*h := by
  intro out
  let input := fun i => (child i).pack
  let step := B.placedStep child L ω g
  let r := fun t : B.types => t.val.radius
  let pat := publicPattern r B.chart n
  choose lifts hlifts hmem using fun i => exists_catalog_site_lifts (d+2*n) S ((child i).site) (sitesMem i)
  have hl (i) (v : (child i).pack.layout.Site) :
      productProjection ((d+1)+2*n) (lifts i v) = childSites child i v := by
    change _ = levelCast (Nat.add_right_comm d (2*n) 1) ((child i).site v)
    rw [← hlifts i v,cast_projection]
  let pub := publicPlacementForBin r B.chart input (childSites child) ω step.bin S lifts hl hmem g hold hchart hproject
  have sites := Catalog.actual_sites e (parallelPacks input) step.bin step.perm step.positive d pat S g q
    pub.copyMotion pub.oldLift pub.oldDeck pub.oldType pub.moved pub.code pub.chartEq pub.deck pub.projects
  have short (c : (parallelPacks input).layout.Edge) (hc : (step.bin c).isSome = true) :
      dist (g.old ((parallelPacks input).layout.src c)) (g.old ((parallelPacks input).layout.dst c)) ≤ 2*h := by
    cases hb : step.bin c with
    | none => simp [hb] at hc
    | some a =>
      rw [g.bin_length c a hb]
      exact mul_le_mul_of_nonneg_left (fits.1 a).2 (by norm_num)
  exact result_bounds child step e q (pat.nextSites e S) (2*h) sites
    (preserved_wire_cap e (parallelPacks input) step.bin step.perm step.positive g hν fits short q)

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochRoundCatalog
section
/-!
# A fixed terminal segment catalog determines a uniform return to sites

Preparation of the physical last step supplies finite lifted endpoint pairs
before the input fan-in or the cover depth is specified. Restricting this set
to its permitted lengths gives the finite length list for the site motion.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch.Round

open BorderVNP.Shortening BorderVNP.Shortening.Catalog BorderVNP.Cover BorderVNP.Cover.Frame
open BorderVNP.Crossing Finset
open scoped Classical

/-- Every positive charged segment has its actual length in the fixed terminal catalog. -/
def FitsCatalog {I : Type} [Fintype I] {D l : ℕ} {P : Type} {R : Type*} {bits : P → ℕ}
    (p : PlacedPack D P bits R I l) (V : Set (SegmentType I)) (h : ℝ) : Prop :=
  ∀ e : Wires p.pack p.active,
    dist (p.site (p.pack.layout.src e.val)) (p.site (p.pack.layout.dst e.val)) ≤ h ∧
    ∃ v ∈ V, Realizes (p.site (p.pack.layout.src e.val)) (p.site (p.pack.layout.dst e.val)) v.ends

/-- The result of moving one physical terminal pack and returning its vertices to sites.
The site data refer to the identical underlying algebraic pack. -/
structure SiteOutput {I : Type} [Fintype I] {D l : ℕ} {P : Type} [Fintype P] {R : Type*} {bits : P → ℕ}
    (p : PlacedPack D P bits R I l) (d : ℕ) (L A Cout : ℝ) (H : ℕ) where
  /-- Integral addresses and allowed nonlocal moves in the final site pack. -/
  routes : SiteRoutes p.pack I d L
  /-- Actual remaining site width. -/
  width_le : routes.nonlocalWidth ≤ A*p.length
  /-- Actual site incidence concentration. -/
  concentration_le : routes.incidenceConcentration ≤ Cout*p.concentration
  /-- Both modes of the record count under this very same realization. -/
  records_le : ∀ (ex : Bool) (prior payload : p.pack.layout.Site → ℕ) (M : ℕ),
    (∀ t, localRecords p.pack.layout ex prior payload (fun v => productAddress l (p.site v) = t) ≤ M) →
    ∀ t, localRecords p.pack.layout ex prior payload (fun v => reduceMove d (routes.origin v) = t) ≤ H*M

/-- The bounded terminal segment population furnished by the last step gives uniform
site bounds with the length coefficient and site budget fixed before the catalog. -/
theorem terminal_catalog_rounding : ∃ C ≥ (0:ℝ), ∀ (I : Type) [Fintype I] (h : ℝ), 4*h ≤ 1 →
    ∃ L > (0:ℝ), (∀ s : I → gamma 1, s ≠ 1 → (∀ i, s i = 1 ∨ (s i).val ∈ routingGenerators) →
      s ∈ allowedMoves I L) ∧
    ∀ (V : Set (SegmentType I)), V.Finite → ∃ (a H : ℕ) (Cout : ℝ), 0 ≤ Cout ∧
      ∀ {d l D : ℕ} (_η : l+1 = d+2+2*a) {P : Type} [Fintype P] {R : Type*} {bits : P → ℕ}
        (p : PlacedPack D P bits R I l), p.canonical → FitsCatalog p V h →
        Nonempty (SiteOutput p (d+1) L (Fintype.card I*C) Cout H) := by
  classical
  obtain ⟨C,hC,round⟩ := final_site_rounding
  refine ⟨C,hC,?_⟩
  intro I _ h h4
  obtain ⟨L,hL,hgen,prep⟩ := round I h
  refine ⟨L,hL,hgen,?_⟩
  intro V hV
  let S := {v : SegmentType I | v ∈ V ∧ dist v.ends.1 v.ends.2 ≤ h}
  have hS : S.Finite := hV.subset (fun _ hv => hv.1)
  let := hS.fintype
  let r (s : S) := dist s.val.ends.1 s.val.ends.2
  obtain ⟨a,m,N,H,u,hu,run⟩ := prep r (fun _ => dist_nonneg) (fun s => by linarith [s.property.2])
    (fun s => s.property.2)
  refine ⟨a,H,2*N,by positivity,?_⟩
  intro d l D η P _ R bits p hcanon hfit
  have htag (e : Wires p.pack p.active) : ∃ j : S,
      dist (levelCast η (p.site (p.pack.layout.src e.val))) (levelCast η (p.site (p.pack.layout.dst e.val))) = r j := by
    obtain ⟨hcap,v,hv,_,_,_,he⟩ := hfit e
    exact ⟨⟨v,hv,he.le.trans hcap⟩,(levelCast_dist η _ _).trans he.symm⟩
  choose tag ht using htag
  obtain ⟨_,s,_,_,hw,hx,hr⟩ := run d p.pack (levelCast η ∘ p.site) p.active tag ht
  obtain ⟨hW,hX⟩ := p.final_coordinates η hcanon
  rw [hW] at hw
  rw [hX] at hx
  refine ⟨⟨s,hw,hx,?_⟩⟩
  intro ex prior payload M hold t
  apply hr ex prior payload M _ t
  have htrans {n : ℕ} (eqn : l+1 = n) : ∀ s,
      localRecords p.pack.layout ex prior payload (fun v =>
        (fun k => addressAt n (by omega) (levelCast eqn (p.site v) k)) = s) ≤ M := by
    subst n; exact hold
  exact htrans η

end Epoch.Round

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochTerminalLoads
section
/-!
# Terminal incidence for every candidate motion

Both ends of a charged cable read the same retained mass. This estimate
applies to the candidate selected by minimizing nonlocal integer width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch.Round

open Cover Cover.Frame Shortening Finset
open scoped Classical

/-- Every cleared motion on the finite product satisfies the endpoint load bound,
including when the retained weights are chosen by testing the moved addresses. -/
theorem all_motion_loads (I : Type) [Fintype I] (ρ : ℝ) (a : ℕ) :
    ∃ N : ℕ, ∀ d (g : I → SL) (hg : ∀ i, Clears (g i) a)
      {W : Type} [Fintype W] (center : W → I → Surface (d+2+2*a))
      (ends : W × Bool → I → Surface (d+2+2*a)) (width keep : W → ℝ),
      (∀ j, 0 ≤ width j) → (∀ j, 0 ≤ keep j ∧ keep j ≤ width j) →
      (∀ b k, dist (center b.1 k) (ends b k) ≤ ρ) →
      let before (j : W) (i : I) := addressAt (d+2+2*a) (by omega) (center j i)
      let after (b : W × Bool) (i : I) := surfaceAddress (d+1) (surfaceMotion (hg i) (d+2) (ends b i))
      tileConcentration (tileMass after (fun b => keep b.1)) ≤
        2*N * tileConcentration (tileMass before width) := by
  classical
  let ι := (Fintype.equivFin I).symm
  obtain ⟨N,hN⟩ := rounding_load_bounds ρ a (Fintype.card I)
  refine ⟨N,?_⟩
  intro d g hg W _ center ends width keep hw hk hd before after
  let inp := ι.symm.arrowCongr (Equiv.refl (Deck (d+2+2*a)))
  let out := ι.symm.arrowCongr (Equiv.refl (Deck (d+2)))
  have H := (hN d (fun k => g (ι k)) (fun k => hg (ι k)) width (fun z : W × Bool => keep z.1)
    hw (fun z => hk z.1) (fun j k => center j (ι k)) (fun j k => ends j (ι k))
    (fun b k => hd b (ι k))).2
  change tileConcentration (tileMass (fun j => out (after j)) (fun b => keep b.1)) ≤
    N*Fintype.card Bool * tileConcentration (tileMass (fun j => inp (before j)) width) at H
  rw [Framed.relabel_tile_concentration out after,Framed.relabel_tile_concentration inp before] at H
  simpa only [Fintype.card_bool,Nat.cast_ofNat,mul_comm (N:ℝ) 2] using H

end Epoch.Round

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochTerminalMinimum
section
/-!
# Integer width minimization for the terminal motion

A finite table is calibrated from the allowed lengths. Minimizing the sum
of widths of charged cables whose moved addresses differ attains the width
estimate. The other estimates apply to every candidate in this table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch.Round

open Cover Cover.Frame Shortening Crossing Finset
open scoped Classical

variable {I : Type} [Fintype I] {D : ℕ} {P R : Type*} {bits : P → ℕ}

/-- Nonlocal integer width, calculated from the two tile names of each old cable. -/
noncomputable def terminalScore (p : Pack D P bits R) {d : ℕ}
    (moved : p.layout.Site → SurfaceHost I (d+1)) (ch : p.layout.Edge → Bool) : ℕ :=
  ∑ e, if ch e ∧ productAddress d (moved (p.layout.src e)) ≠
    productAddress d (moved (p.layout.dst e)) then p.layout.width e else 0

/-- The integer objective sums the same moved widths as the geometric averaging estimate. -/
theorem score_as_sum (p : Pack D P bits R) {d : ℕ}
    (moved : p.layout.Site → SurfaceHost I (d+1)) (ch : p.layout.Edge → Bool) :
    (terminalScore p moved ch : ℝ) = ∑ e : Wires p ch, (p.layout.width e.val : ℝ)*
      coordinateRoundingFailure d (fun i => moved (p.layout.src e.val) i)
        (fun i => moved (p.layout.dst e.val) i) := by
  let f (e : p.layout.Edge) : ℝ := if ch e ∧ productAddress d (moved (p.layout.src e)) ≠
    productAddress d (moved (p.layout.dst e)) then p.layout.width e else 0
  have hsum : (terminalScore p moved ch : ℝ) = ∑ e, f e := by
    simp only [terminalScore,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,f]
  rw [hsum,← Fintype.sum_subtype_add_sum_subtype (fun e => ch e = true) f]
  have hn : (∑ e : {e // ¬ch e = true}, f e.val) = 0 := sum_eq_zero (fun e _ => by simp [f,e.property])
  rw [hn,add_zero]
  apply sum_congr rfl
  intro e _
  rw [failure_address]
  by_cases h : productAddress d (moved (p.layout.src e.val)) = productAddress d (moved (p.layout.dst e.val))
  · simp [f,e.property,h]
  · simp [f,e.property,h]

/-- The fixed length-dependent table supports any global minimizer of the rounded
integer width. Tile labels and charge bits refer to the same minimizing candidate. -/
theorem final_site_minimum :
    ∃ C ≥ (0:ℝ), ∀ (I : Type) [Fintype I] (h : ℝ), ∃ L > (0:ℝ),
    (∀ s : I → gamma 1, s ≠ 1 → (∀ i, s i = 1 ∨ (s i).val ∈ routingGenerators) → s ∈ allowedMoves I L) ∧
    ∀ {T : Type} [Fintype T] (r : T → ℝ), (∀ j, 0 ≤ r j) → (∀ j, 4*r j ≤ 1) → (∀ j, r j ≤ h) →
    ∃ (a m N H : ℕ) (u : Fin m → SL) (hu : ∀ i, Clears (u i) a), Nonempty (I → Fin m) ∧
    ∀ d {D : ℕ} {P R : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits R)
      (pos : p.layout.Site → SurfaceHost I (d+2+2*a)) (ch : p.layout.Edge → Bool)
      (tag : Wires p ch → T),
      (∀ e : Wires p ch, dist (pos (p.layout.src e.val)) (pos (p.layout.dst e.val)) = r (tag e)) →
      let moved (τ : I → Fin m) (v : p.layout.Site) :=
        productMotion (d+2) (Equiv.refl _) (fun k => hu (τ k)) (pos v)
      ∀ σ, (∀ τ, terminalScore p (moved σ) ch ≤ terminalScore p (moved τ) ch) →
      ∃ s : SiteRoutes p I (d+1) L,
      (∀ v, reduceMove (d+1) (s.origin v) = productAddress (d+1) (moved σ v)) ∧
      (∀ e, s.active e ↔ ch e ∧ productAddress (d+1) (moved σ (p.layout.src e)) ≠
        productAddress (d+1) (moved σ (p.layout.dst e))) ∧
      s.nonlocalWidth ≤ Fintype.card I*C*chargedLength p.layout pos ch ∧
      s.incidenceConcentration ≤ 2*N*tileConcentration (midpointMass (by omega) pos ch) ∧
      ∀ (ex : Bool) (prior payload : p.layout.Site → ℕ) (M : ℕ),
        (∀ t, localRecords p.layout ex prior payload (fun v => (fun k =>
          addressAt (d+2+2*a) (by omega) (pos v k)) = t) ≤ M) →
        ∀ t, localRecords p.layout ex prior payload (fun v => reduceMove (d+1) (s.origin v) = t) ≤ H*M := by
  obtain ⟨C,hC,hchoose⟩ := finite_site_rounding_bounds
  refine ⟨C,hC,?_⟩
  intro I _ h
  obtain ⟨L,hL,hgen,hroutes⟩ := rounded_site_routes (I := I) h
  refine ⟨L,hL,hgen,?_⟩
  intro T _ r hr h4 hlen
  obtain ⟨a,m,u,hu,hn⟩ := hchoose r hr h4
  obtain ⟨_,select⟩ := hn (I := I) (max h 0)
  obtain ⟨N,hinc⟩ := all_motion_loads I (max h 0) a
  obtain ⟨H,hload⟩ := final_round_record_bounds a I
  have hn : Nonempty (I → Fin m) := by
    obtain ⟨σ,_⟩ := select 0 (W := Empty) Empty.elim (fun _ => 0) (fun _ => le_rfl)
      Empty.elim (fun b => b.1.elim) (fun j => nomatch j) (fun b => nomatch b.1)
    exact ⟨σ⟩
  refine ⟨a,m,N,H,u,hu,hn,?_⟩
  intro d D P R _ bits p pos ch tag he moved σ hmin
  let w (e : Wires p ch) := (p.layout.width e.val : ℝ)
  let center (e : Wires p ch) := surfaceMidpoint (pos (p.layout.src e.val)) (pos (p.layout.dst e.val))
  let ends (b : Wires p ch × Bool) := pos (endAt p.layout b.1.val b.2)
  have hab (e : Wires p ch) (k : I) : dist (ends (e,false) k) (ends (e,true) k) ≤ r (tag e) :=
    (PiLp.dist_apply_le _ _ k).trans_eq (he e)
  have hnear (b : Wires p ch × Bool) (k : I) : dist (center b.1 k) (ends b k) ≤ max h 0 := by
    apply (PiLp.dist_apply_le (center b.1) (ends b) k).trans
    obtain ⟨e,t⟩ := b
    have hh := hlen (tag e)
    have hm := surfaceMidpoint_dist (pos (p.layout.src e.val)) (pos (p.layout.dst e.val))
    rw [he e] at hm
    cases t
    · change dist _ (pos (p.layout.src e.val)) ≤ _
      rw [hm.1]; linarith [hr (tag e),le_max_left h 0]
    · change dist _ (pos (p.layout.dst e.val)) ≤ _
      rw [hm.2]; linarith [hr (tag e),le_max_left h 0]
  obtain ⟨τ,hw,_⟩ := select d tag w (fun _ => Nat.cast_nonneg _) (fun e k => center e k)
    (fun b k => ends b k) hab hnear
  have hshort (e : p.layout.Edge) (hc : ch e) : dist (moved σ (p.layout.src e)) (moved σ (p.layout.dst e)) ≤ h :=
    (productMotion_dist_le _ _ _ _ _).trans ((he ⟨e,hc⟩).le.trans (hlen (tag ⟨e,hc⟩)))
  obtain ⟨s,hs,hc,_⟩ := hroutes p (moved σ) ch hshort
  obtain ⟨hb,hx⟩ := final_wire_identities (moved σ) ch s hs hc
  let keep (e : Wires p ch) := w e * coordinateRoundingFailure (d+1)
    (fun k => moved σ (p.layout.src e.val) k) (fun k => moved σ (p.layout.dst e.val) k)
  have hkeep (e : Wires p ch) : 0 ≤ keep e ∧ keep e ≤ w e := by
    dsimp only [keep]; rw [failure_address]
    split <;> simp [w]
  have hi := hinc d (fun k => u (σ k)) (fun k => hu (σ k)) (fun e k => center e k)
    (fun b k => ends b k) w keep (fun _ => Nat.cast_nonneg _) hkeep hnear
  refine ⟨s,hs,hc,?_,?_,?_⟩
  · rw [hb,← score_as_sum p (moved σ) ch,← length_as_sum pos ch]
    have hle : (terminalScore p (moved σ) ch : ℝ) ≤ terminalScore p (moved τ) ch := by exact_mod_cast hmin τ
    apply hle.trans
    rw [score_as_sum]
    simpa only [← he,w,ends,endAt,Bool.false_eq_true,↓reduceIte,moved,productMotion,Equiv.refl_apply] using hw
  · unfold SiteRoutes.incidenceConcentration
    rw [hx]
    simp only [surfaceAddress_roundedSite]
    exact hi
  · intro ex prior payload M hM t
    simp only [hs]
    have hz := hload d (fun k => u (σ k)) (fun k => hu (σ k)) p.layout pos prior payload ex M hM t
    simp only [surfaceAddress_roundedSite] at hz
    exact hz

end Epoch.Round

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochTerminalChoice
section
/-!
# Public motion and route choices on the terminal catalog

The finite motion list is fixed before the cover level and before any pack
arrives. Every minimizer of the computable integer score yields a physical
site output. For a cable whose addresses differ, the move is the first
aligned move in the fixed allowed list.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open Shortening Crossing Finset
open scoped Classical

variable {D d : ℕ} {P R I : Type*} [Fintype I] {bits : P → ℕ} {L : ℝ} {p : Pack D P bits R}

/-- Candidate move indices that carry the source tile to the destination. -/
noncomputable def alignedIndices (L : ℝ) (d : ℕ) (x y : I → Deck (d+1)) :=
  univ.filter fun j : Fin (Fintype.card (allowedMoves I L)) =>
    y = x * reduceMove d ((Fintype.equivFin (allowedMoves I L)).symm j).val

/-- Canonical physical move names. Congruence levels with colliding candidates
resolve the tie by the fixed list order. -/
def FirstAligned (s : SiteRoutes p I d L) : Prop :=
  ∀ e he, ∀ j ∈ alignedIndices L d (reduceMove d (s.origin (p.layout.src e)))
    (reduceMove d (s.origin (p.layout.dst e))),
    Fintype.equivFin (allowedMoves I L) (s.step e he) ≤ j

/-- Reselect every active move by its public ordinal. Integral origins, active
flags and both tile histograms retain their original values. -/
noncomputable def firstRoutes (s : SiteRoutes p I d L) : SiteRoutes p I d L := by
  let candidates e := alignedIndices L d (reduceMove d (s.origin (p.layout.src e)))
    (reduceMove d (s.origin (p.layout.dst e)))
  have nonempty e (he : s.active e) : (candidates e).Nonempty := by
    refine ⟨Fintype.equivFin _ (s.step e he),?_⟩
    simpa only [candidates,alignedIndices,mem_filter,mem_univ,true_and,Equiv.symm_apply_apply]
      using s.aligned e he
  exact { origin := s.origin, active := s.active
          step := fun e he => (Fintype.equivFin _).symm ((candidates e).min' (nonempty e he))
          aligned := fun e he => (mem_filter.mp ((candidates e).min'_mem (nonempty e he))).2 }

/-- The chosen physical route has the least aligned public ordinal at each active cable. -/
theorem firstRoutes_first (s : SiteRoutes p I d L) : s.firstRoutes.FirstAligned := by
  intro e he j hj
  change Fintype.equivFin _ ((Fintype.equivFin _).symm _) ≤ j
  rw [Equiv.apply_symm_apply]
  exact Finset.min'_le _ _ hj

end Cover.SiteRoutes

namespace Epoch.Round

open Shortening Shortening.Catalog Cover Cover.Frame Crossing Finset
open scoped Classical

/-- Uniform physical realization by the minimizing motion and least aligned
move on every reached terminal pack. The coefficient and initial move budget
are chosen before the length catalog. -/
theorem terminal_catalog_minimum : ∃ C ≥ (0:ℝ), ∀ (I : Type) [Fintype I] (h : ℝ), 4*h ≤ 1 →
    ∃ L > (0:ℝ), (∀ s : I → gamma 1, s ≠ 1 → (∀ i, s i = 1 ∨ (s i).val ∈ routingGenerators) →
      s ∈ allowedMoves I L) ∧
    ∀ (V : Set (SegmentType I)), V.Finite →
    ∃ (a m H : ℕ) (Cout : ℝ) (u : Fin m → SL) (hu : ∀ i, Clears (u i) a),
      0 ≤ Cout ∧ Nonempty (I → Fin m) ∧
      ∀ {d l D : ℕ} (η : l+1 = d+2+2*a) {P : Type} [Fintype P] {R : Type*} {bits : P → ℕ}
        (p : PlacedPack D P bits R I l), p.canonical → FitsCatalog p V h →
        let moved (σ : I → Fin m) (v : p.pack.layout.Site) :=
          productMotion (d+2) (Equiv.refl _) (fun k => hu (σ k)) (levelCast η (p.site v))
        ∀ σ, (∀ τ, terminalScore p.pack (moved σ) p.active ≤ terminalScore p.pack (moved τ) p.active) →
        ∃ o : SiteOutput p (d+1) L (Fintype.card I*C) Cout H,
          (∀ v, reduceMove (d+1) (o.routes.origin v) = productAddress (d+1) (moved σ v)) ∧
          (∀ e, o.routes.active e ↔ p.active e ∧ productAddress (d+1) (moved σ (p.pack.layout.src e)) ≠
            productAddress (d+1) (moved σ (p.pack.layout.dst e))) ∧ o.routes.FirstAligned := by
  obtain ⟨C,hC,round⟩ := final_site_minimum
  refine ⟨C,hC,?_⟩
  intro I _ h h4
  obtain ⟨L,hL,hgen,prep⟩ := round I h
  refine ⟨L,hL,hgen,?_⟩
  intro V hV
  let S := {v : SegmentType I | v ∈ V ∧ dist v.ends.1 v.ends.2 ≤ h}
  let _ := (hV.subset (show S ⊆ V from fun _ hv => hv.1)).fintype
  let r (s : S) := dist s.val.ends.1 s.val.ends.2
  obtain ⟨a,m,N,H,u,hu,hm,run⟩ := prep r (fun _ => dist_nonneg) (fun s => by linarith [s.property.2])
    (fun s => s.property.2)
  refine ⟨a,m,H,2*N,u,hu,by positivity,hm,?_⟩
  intro d l D η P _ R bits p hcanon hfit moved σ hmin
  have htag (e : Wires p.pack p.active) : ∃ j : S,
      dist (levelCast η (p.site (p.pack.layout.src e.val))) (levelCast η (p.site (p.pack.layout.dst e.val))) = r j := by
    obtain ⟨hcap,v,hv,_,_,_,he⟩ := hfit e
    exact ⟨⟨v,hv,he.le.trans hcap⟩,(levelCast_dist η _ _).trans he.symm⟩
  choose tag ht using htag
  obtain ⟨s,hs,hch,hw,hx,hr⟩ := run d p.pack (levelCast η ∘ p.site) p.active tag ht σ hmin
  obtain ⟨hW,hX⟩ := p.final_coordinates η hcanon
  rw [hW] at hw
  rw [hX] at hx
  refine ⟨⟨s.firstRoutes,hw,hx,?_⟩,hs,hch,s.firstRoutes_first⟩
  intro ex prior payload M hold t
  apply hr ex prior payload M _ t
  have htrans {n : ℕ} (eqn : l+1 = n) : ∀ s,
      localRecords p.pack.layout ex prior payload (fun v =>
        (fun k => addressAt n (by omega) (levelCast eqn (p.site v) k)) = s) ≤ M := by
    subst n; exact hold
  exact htrans η

end Epoch.Round

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0270x6
section


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochRoundHistory
section
/-!
# The actual physical output at a public histogram

The history stores its computed state, which can reindex a pack. The final
motion acts directly on the network produced by the last combining step.
Its tensor and its measured costs agree with the stored state, and its
midpoints satisfy the canonical convention by construction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open BorderVNP.Packing BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch.Round Finset
open scoped Classical

/-- The maximum over the individual input sites of a flat K^b leaf array. -/
noncomputable def maximumLeaf {k b : ℕ} (hk : 0 < k) {A : Type*} (flat : Fin (k^b) → A)
    (cost : A → ℝ) := univ.sup' ⟨⟨0,pow_pos hk _⟩,mem_univ _⟩ (fun i => cost (flat i))

/-- Every physical input leaf is bounded by the maximum over this very tuple. -/
theorem leaf_le_maximum {k b : ℕ} (hk : 0 < k) {A : Type*} (flat : Fin (k^b) → A) (cost : A → ℝ)
    (i : Fin (k^b)) : cost (flat i) ≤ maximumLeaf hk flat cost := le_sup' (fun j => cost (flat j)) (mem_univ i)

/-- A pointwise bound on the original leaf array holds at every nested leaf of the program. -/
theorem allLeaves_of_flat {k : ℕ} {A : Type*} (test : A → Prop) (b : ℕ) (flat : Fin (k^b) → A)
    (hf : ∀ i, test (flat i)) : allLeaves test b (leavesEquiv k A b flat) := by
  induction b with
  | zero => exact hf 0
  | succ n ih => exact fun i => ih (fun j => flat (copyIndex k n (i,j))) (fun j => hf _)

namespace Program

variable {I : Type} [Fintype I] {k b D m : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
    {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Program (B := B) e view)

/-- Use the installed physical layout and local tables at the final physical node. -/
noncomputable def executed : (n : ℕ) → (F.system.layer n).Name →
    PlacedPack D (Port k P n) (width bits k n) K I (depth n)
  | 0, z => view 0 z
  | j+1, z => (F.step ⟨j,z.2.1.down⟩ (fun i => (F.system.layer j).state (z.1 i))).result e z.2.2

set_option maxHeartbeats 2000000 in
/-- All measured state coordinates and the tensor survive any reindexing at storage. -/
theorem executed_coordinates (n : ℕ) (z : (F.system.layer n).Name) :
    (F.executed n z).pack.tensor = (view n ((F.system.layer n).state z)).pack.tensor ∧
    (F.executed n z).length = (view n ((F.system.layer n).state z)).length ∧
    (F.executed n z).concentration = (view n ((F.system.layer n).state z)).concentration := by
  cases n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ j =>
    let i : Fin b := ⟨j,z.2.1.down⟩
    let c := fun a => (F.system.layer j).state (z.1 a)
    let x : (F.step i c).Index e := z.2.2
    exact ⟨funext (fun t => (F.tensor i c x t).symm),(F.length i c x).symm,(F.concentration i c x).symm⟩

/-- The actual output at every positive stage has the terminal midpoint convention. -/
theorem executed_canonical {n : ℕ} (hn : 0 < n) (z : (F.system.layer n).Name) : (F.executed n z).canonical := by
  cases n with
  | zero => omega
  | succ j => exact PlacedStep.result_canonical _ e _

/-- Attained terminal profiles for the original flat input tuple. -/
abbrev Hist (flat : Fin (k^b) → A 0) := (F.system.histories b le_rfl (leavesEquiv k (A 0) b flat)).Index

/-- Actual final placed network of an attained terminal profile. -/
noncomputable def terminal (flat : Fin (k^b) → A 0) (x : F.Hist flat) :=
  F.executed b ((F.system.histories b le_rfl (leavesEquiv k (A 0) b flat)).term x)

/-- Exact tensor expansion at the true final physical pack, with the original flat port ordering. -/
theorem terminal_tensor (flat : Fin (k^b) → A 0) (ports : Ports (fun z : Fin (k^b) × P => bits z.2)) :
    (parallelPacks (fun i => (view 0 (flat i)).pack)).tensor ports =
      ∑ x : F.Hist flat, (flattenPack b (F.terminal flat x).pack).tensor ports := by
  apply (F.system.tensor_flatHistories _ F.exact b le_rfl flat ports).trans
  apply sum_congr rfl
  intro x _
  rw [tensor_flattenPack,tensor_flattenPack]
  exact congrFun (F.executed_coordinates b ((F.system.histories b le_rfl (leavesEquiv k (A 0) b flat)).term x)).1.symm (nestedPorts bits k b ports)

end Program
end Shortening.Adaptive

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochRoundClosure
section
/-!
# Closing the one-epoch site estimate on actual physical histories

A fixed site budget and length-to-site coefficient are chosen before the
round count. A finite terminal template set, and the preparation constants
of those rounds, determine the common final motion list, site weight and
fan-in threshold. The resulting site potential is bounded on each attained
profile by half the largest of the original flat leaf potentials, plus the
tile-count term in (6.1). The exact tensor identity is on these same physical
layouts, with the original flat port ordering.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch.Round

open BorderVNP.Shortening BorderVNP.Shortening.Adaptive BorderVNP.Shortening.PlacedStep
open BorderVNP.Packing BorderVNP.Shortening.Catalog BorderVNP.Crossing BorderVNP.Cover Filter Topology Finset
open scoped Classical

universe u

/-- Finiteness of the actual recursively nested port list. -/
@[instance_reducible] noncomputable def portFintype {k b : ℕ} {P : Type} [Fintype P] : Fintype (Port k P b) :=
  Fintype.ofEquiv (Fin (k^b) × P) (portEquiv k P b).symm

attribute [local instance] portFintype

/-- A physical starting state generated by exact subdivision of an input site pack. -/
structure InitialSites {I : Type} [Fintype I] {D d : ℕ} {P : Type} {bits : P → ℕ} {R : Type*} [CommSemiring R]
    (p : PlacedPack D P bits R I d) (L : ℝ) {δ : ℝ} (hδ : 0 < δ) where
  /-- Original input algebraic pack. -/
  pack : Pack D P bits R
  /-- Site names and allowed moves of every active cable. -/
  routes : SiteRoutes pack I d L
  /-- The stored initial state is exactly its tensor-preserving subdivision. -/
  realizes : p = routes.initialPlacedPack hδ

/-- The flat tensor of all actual routed inputs agrees with the flat tensor of
their initial geodesic equality subdivisions. -/
theorem input_tensor {I : Type} [Fintype I] {D k b l : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} [CommSemiring K]
    {L δ : ℝ} {hδ : 0 < δ} (state : Fin (k^b) → PlacedPack D P bits K I l)
    (sites : ∀ a, InitialSites (state a) L hδ)
    (x : Ports (fun z : Fin (k^b) × P => bits z.2)) :
    (parallelPacks (fun i => (sites i).pack)).tensor x =
      (parallelPacks (fun i => (state i).pack)).tensor x := by
  calc
    _ = ∏ i, (sites i).pack.tensor (fun p => x (i,p)) := Network.parallel_value _ _ x
    _ = ∏ i, (state i).pack.tensor (fun p => x (i,p)) := by
      apply prod_congr rfl
      intro i _
      have hs := congrArg (fun z : PlacedPack D P bits K I l => z.pack.tensor) (sites i).realizes
      exact congrFun (((sites i).routes.tensor_subdivided δ).symm.trans hs.symm) _
    _ = _ := (Network.parallel_value _ _ x).symm

/-- The site conclusion of (6.1) on all concrete histograms. The remaining inputs are the
physical measurement witnesses of each prepared combining step and the finite terminal
segment catalog established on those very steps. -/
theorem actual_site_epoch {I : Type} [Fintype I] {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    (hm : 0 < m) :
    ∃ L > (0:ℝ), (∀ s : I → gamma 1, s ≠ 1 → (∀ i, s i = 1 ∨ (s i).val ∈ routingGenerators) →
      s ∈ allowedMoves I L) ∧
    ∃ ν > (0:ℝ), ∃ h > (0:ℝ), ∃ b : ℕ, 0 < b ∧
    ∀ {δ : ℝ} (hδ : 0 < δ) (templates : Set (SegmentType I)), templates.Finite →
    ∃ (a H : ℕ) (A Cout : ℝ),
    ∀ (B : Fin b → Type) [∀ i, Fintype (B i)] (u v : Fin b → ℝ), (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) →
    ∃ weight > (0:ℝ), ∃ E > (0:ℝ), ∀ᶠ k : ℕ in atTop, ∃ hk : 0 < k,
    ∀ {P : Type} [Fintype P] {bits : P → ℕ} {states : ℕ → Type u} (depth : ℕ → ℕ)
      (view : ∀ j, states j → PlacedPack D (Port k P j) (width bits k j) K I (depth j))
      (F : Program (B := B) e view)
      (V : ℝ), 0 ≤ V → (∀ i : Fin b, (Fintype.card (I → Deck (depth (i.val+1)+1)) : ℝ) ≤ V) →
      (∀ i c, Nonempty (Measurements (F.step i c) hk h ν (u i) (v i))) →
      ∀ (d : ℕ), depth b+1 = d+2+2*a → ∀ (flat : Fin (k^b) → states 0) (sites : ∀ i, InitialSites (view 0 (flat i)) L hδ),
      (∀ i : F.Hist flat, FitsCatalog (F.terminal flat i) templates (1/4)) →
      ∃ output : ∀ i : F.Hist flat, SiteOutput (F.terminal flat i) (d+1) L A Cout H,
        (∀ i, (output i).routes.potential weight / (k : ℝ)^b ≤
          maximumLeaf hk id (fun z => (sites z).routes.potential weight) / 2 + E*V) ∧
        ∀ x : Ports (fun z : Fin (k^b) × P => bits z.2),
          (parallelPacks (fun i => (sites i).pack)).tensor x =
            ∑ i : F.Hist flat, (flattenPack b (F.terminal flat i).pack).tensor x := by
  classical
  obtain ⟨C,hC,prepare⟩ := terminal_catalog_rounding
  obtain ⟨L,hL,hgen,final⟩ := prepare I (1/4) (by norm_num)
  obtain ⟨ν,hν,h,hh,scale⟩ := exists_physical_epoch (I := I) e hm
  obtain ⟨b,hb,epoch⟩ := scale L (Fintype.card I*C) hL.le (mul_nonneg (Nat.cast_nonneg (Fintype.card I)) hC)
  refine ⟨L,hL,hgen,ν,hν,h,hh,b,hb,?_⟩
  intro δ hδ templates hT
  obtain ⟨a,H,Cout,hout,finish⟩ := final templates hT
  refine ⟨a,H,Fintype.card I*C,Cout,?_⟩
  intro B _ u v hu hv
  obtain ⟨weight,hw,E,hE,event⟩ := epoch B u v (Fintype.card (Hop I L δ)) Cout hu hv (Nat.cast_nonneg _) hout
  refine ⟨weight,hw,E,hE,?_⟩
  filter_upwards [event] with k ek
  obtain ⟨hk,bound⟩ := ek
  refine ⟨hk,?_⟩
  intro P _ bits states depth view F V hV htiles hrows d hd flat sites fits
  let M := maximumLeaf hk id (fun z => (sites z).routes.potential weight)
  have hM : 0 ≤ M := by
    let i : Fin (k^b) := ⟨0,pow_pos hk _⟩
    obtain ⟨hn,hx⟩ := (sites i).routes.nonneg_width_concentration
    exact (add_nonneg hn (mul_nonneg hw.le hx)).trans (leaf_le_maximum hk id (fun z => (sites z).routes.potential weight) i)
  have start (i : Fin (k^b)) : (view 0 (flat i)).length ≤ M*L ∧ (view 0 (flat i)).concentration ≤
      M*(Fintype.card (Hop I L δ)/weight) := by
    rw [(sites i).realizes]
    exact ((sites i).routes.initial_placed_bounds hδ hL.le hw (leaf_le_maximum hk id (fun z => (sites z).routes.potential weight) i)).2
  let leaf := leavesEquiv k (states 0) b flat
  have est := bound depth view F M V hM hV htiles hrows leaf (allLeaves_of_flat _ b flat start)
  let output (i : F.Hist flat) : SiteOutput (F.terminal flat i) (d+1) L (Fintype.card I*C) Cout H := (finish hd (F.terminal flat i)
    (F.executed_canonical hb _) (fits i)).some
  refine ⟨output,?_,fun x => (input_tensor (fun j => view 0 (flat j)) sites x).trans (F.terminal_tensor flat x)⟩
  intro i
  obtain ⟨_,hW,hX⟩ := F.executed_coordinates b ((F.system.histories b le_rfl leaf).term i)
  apply le_trans _ (est i)
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold SiteRoutes.potential
  exact (add_le_add (output i).width_le (mul_le_mul_of_nonneg_left (output i).concentration_le hw.le)).trans_eq
    (by
      change Fintype.card I*C*(F.executed b _).length + weight*(Cout*(F.executed b _).concentration) = _
      rw [hW,hX]; ring)

end Epoch.Round

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFlatReplay
section
/-! # Flattening a replay on the physically installed terminal pack -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Replay

open Crossing Shortening Adaptive Packing PlacedStep
open scoped BigOperators Classical

universe u

variable {k steps exp D m : ℕ} [NeZero D] {I P Team Param Gadget E : Type}
    [Fintype I] [Fintype Team] [Fintype Param] [Field E]
    {bits : P → ℕ} {A : ℕ → Type u} {B : Fin steps → Type} [∀ i, Fintype (B i)]
    {depth : ℕ → ℕ} {e : PaidIdentity E D m}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) E I (depth n)}

/-- Finiteness of the physical leaf port set at every tree height. -/
local instance flatReplayBatchFinite {n : ℕ} : Fintype (Port k Team n) := batchFinite k Team n

/-- Reorder each flat leaf's independently chosen private table into the
ordered physical tree of the geometry. -/
def flatInputs (leaf : A 0 → Network D P bits) :
    (n : ℕ) → (a : Fin (k^n) → A 0) → (∀ j, Tracked Team Param Gadget exp (leaf (a j))) →
      Inputs leaf Team Param Gadget exp n (leavesEquiv k (A 0) n a)
  | 0, _, t => t 0
  | n+1, a, t => fun i => flatInputs leaf n (fun j => a (copyIndex k n (i,j)))
      (fun j => t (copyIndex k n (i,j)))

omit [NeZero D] in
/-- The flat leaf values are precisely the independent input product. -/
theorem flat_input_value (leaf : A 0 → Network D P bits) (values : Gadget → E)
    (n : ℕ) (a : Fin (k^n) → A 0) (t : ∀ j, Tracked Team Param Gadget exp (leaf (a j)))
    (x : Ports (fun q : Fin (k^n) × P => bits q.2)) :
    inputValue leaf values n (leavesEquiv k (A 0) n a) (flatInputs leaf n a t) (nestedPorts bits k n x) =
      ∏ i, ((t i).valued values).tensor (fun p => x (i,p)) := by
  induction n with
  | zero => exact (Fintype.prod_unique (fun i : Fin 1 => ((t i).valued values).tensor (fun p => x (i,p)))).symm
  | succ n ih =>
    let f := fun i : Fin (k^(n+1)) => ((t i).valued values).tensor (fun p => x (i,p))
    have he := (copyIndex k n).prod_comp f
    rw [Fintype.prod_prod_type] at he
    refine Eq.trans ?_ he
    exact Finset.prod_congr rfl fun i _ => ih (fun j => a (copyIndex k n (i,j)))
      (fun j => t (copyIndex k n (i,j))) (fun p => x (copyIndex k n (i,p.1),p.2))

variable (F : Adaptive.Program (B := B) e view) (save : ProgramStorage F) (pos : e.Entry → Gadget)

/-- Replay the last step before its storage renumbering. This is the pack on
which the terminal geometric width and incidence estimates are stated. -/
noncomputable def executedTag :
    (n : ℕ) → (hn : n ≤ steps) → (a : Leaves k (A 0) n) →
      Inputs (fun a => (view 0 a).pack.layout) Team Param Gadget exp n a →
      (q : (F.system.histories n hn a).Index) →
      Tracked (Port k Team n) Param Gadget exp (F.executed n ((F.system.histories n hn a).term q)).pack.layout
  | 0, _, _, t, _ => t
  | n+1, hn, a, t, q => by
    let hj := Nat.lt_of_succ_le hn
    let i : Fin steps := ⟨n,hj⟩
    let c := fun j : Fin k => state F n hj.le (a j) (q.1 j)
    exact Tracked.output e pos (F.step i c)
      (fun j => replay F save pos n hj.le (a j) (t j) (q.1 j)) q.2

/-- All earlier stages may use the physical storage adapter, and the last
stage can be read on its true unrenumbered terminal layout. -/
theorem executed_tensor (n : ℕ) (hn : n ≤ steps) (a : Leaves k (A 0) n)
    (t : Inputs (fun a => (view 0 a).pack.layout) Team Param Gadget exp n a)
    (q : (F.system.histories n hn a).Index) (values : Gadget → E) (x : Ports (width bits k n)) :
    ((replay F save pos n hn a t q).valued values).tensor x =
      ((executedTag F save pos n hn a t q).valued values).tensor x := by
  cases n with
  | zero => rfl
  | succ n =>
    let hj := Nat.lt_of_succ_le hn
    let i : Fin steps := ⟨n,hj⟩
    let c := fun j : Fin k => state F n hj.le (a j) (q.1 j)
    exact Storage.tracked_tensor (save i c q.2) _ values x

/-- The tagged terminal summand on the true final site pack, with row-major
batch labels and the identical public wires as the geometric bound. -/
noncomputable def terminal (a : Fin (k^steps) → A 0)
    (t : ∀ j, Tracked Team Param Gadget exp (view 0 (a j)).pack.layout) (q : F.Hist a) :
    Tracked (Fin (k^steps) × Team) Param Gadget exp (flattenPack steps (F.terminal a q).pack).layout := by
  let s := executedTag F save pos steps le_rfl (leavesEquiv k (A 0) steps a)
    (flatInputs _ steps a t) q
  exact ⟨s.flat.tags,s.flat.words.relabel (portEquiv k Team steps).symm⟩

/-- The full one-epoch parameter-ring expansion, with its real histogram
indices, true terminal layouts and all original batch labels. -/
theorem terminal_sum (values : Gadget → E) (lookup : ∀ i, values (pos i) = e.entry i)
    (a : Fin (k^steps) → A 0) (t : ∀ j, Tracked Team Param Gadget exp (view 0 (a j)).pack.layout)
    (x : Ports (fun q : Fin (k^steps) × P => bits q.2)) :
    (∏ i, ((t i).valued values).tensor (fun p => x (i,p))) =
      ∑ q : F.Hist a, ((terminal F save pos a t q).valued values).tensor x := by
  let leaf := fun a => (view 0 a).pack.layout
  let tree := leavesEquiv k (A 0) steps a
  let t' := flatInputs leaf steps a t
  refine (flat_input_value leaf values steps a t x).symm.trans ?_
  refine (sum_replay F save pos values lookup steps le_rfl tree t' (nestedPorts bits k steps x)).trans ?_
  apply Finset.sum_congr rfl
  intro q _
  exact executed_tensor F save pos steps le_rfl tree t' q values (nestedPorts bits k steps x)

end Diagonal.CellEntries.Replay

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewAncestry
section
/-! # Tracing the actual owner of an exterior port through the shortening history

At a parallel node the child number prefixes the saved host. Subdivision
and profile sewing keep each old host at the left summand of the site
type. Storage may then renumber it. These maps identify the host of every
original processor input on the unrenumbered terminal pack as well.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Packing Adaptive CellEntries
open scoped Classical

variable {D : ℕ} {P : Type} {bits : P → ℕ}

/-- The concrete map on original vertices together with the attachment
of every original external port in the retained network. -/
structure Retains (N M : Network D P bits) where
  /-- Address of an original vertex after the layout operation. -/
  site : N.Site ↪ M.Site
  attach : ∀ p, M.attach p = site (N.attach p)

namespace Retains

variable {N M L : Network D P bits}

/-- The original vertex and port addresses. -/
def id (N : Network D P bits) : Retains N N := ⟨.refl _, fun _ => rfl⟩

/-- Compose two stages of the address history. -/
def trans (s : Retains N M) (t : Retains M L) : Retains N L :=
  ⟨s.site.trans t.site,fun p => (t.attach p).trans (congrArg t.site (s.attach p))⟩

/-- The saved live-row layout carries its actual vertex renumbering. -/
def store (s : Storage N M) : Retains N M := ⟨s.site.toEmbedding,s.attach⟩

/-- Initial or inter-epoch geodesic subdivision keeps all old attachments. -/
def subdivide (N : Network D P bits) (routes : N.WireRoutes) : Retains N (N.subdivide routes) :=
  ⟨⟨Sum.inl, Sum.inl_injective⟩,fun _ => rfl⟩

/-- Parallel composition retains each child's address under its own copy number. -/
def parallel {k : ℕ} {N M : Fin k → Network D P bits} (r : ∀ i, Retains (N i) (M i)) :
    Retains (Network.parallel N) (Network.parallel M) :=
  ⟨(Function.Embedding.refl (Fin k)).sigmaMap (fun i => (r i).site),
    fun p => congrArg (Sigma.mk p.1) ((r p.1).attach p.2)⟩

variable {k m d d' : ℕ} [NeZero D] {I B : Type} [Fintype I] [Fintype B] {E : Type*} [Field E]
    (e : PaidIdentity E D m) {child : Fin k → PlacedPack D P bits E I d}

/-- All old external bits attach to the retained vertex in the actual
simultaneous split and profile sewing of the measured step. -/
noncomputable def step (s : PlacedStep m B d' child) (q : s.Index e) :
    Retains (parallelPacks (fun i => (child i).pack)).layout (s.result e q).pack.layout :=
  ⟨⟨Sum.inl,Sum.inl_injective⟩,fun _ => rfl⟩

end Retains

universe u

variable {k m steps : ℕ} [NeZero D] {I E : Type} [Fintype I] [Field E]
    {A : ℕ → Type u} {B : Fin steps → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity E D m}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) E I (depth n)}
    (F : Adaptive.Program (B := B) e view) (save : ProgramStorage F)

/-- Vertex ancestry on the actual stored state at every attained public history. -/
noncomputable def savedAncestry :
    (n : ℕ) → (hn : n ≤ steps) → (a : Leaves k (A 0) n) →
    (q : (F.system.histories n hn a).Index) →
    Retains (parallelLeaves (fun x => (view 0 x).pack) n a).layout (view n (Replay.state F n hn a q)).pack.layout
  | 0, _, _, _ => Retains.id _
  | n+1, hn, a, q => by
    let hj := Nat.lt_of_succ_le hn
    let i : Fin steps := ⟨n,hj⟩
    let c := fun j : Fin k => Replay.state F n hj.le (a j) (q.1 j)
    exact (Retains.parallel fun j => savedAncestry n hj.le (a j) (q.1 j)).trans
      ((Retains.step e (F.step i c) q.2).trans (Retains.store (save i c q.2)))

/-- The last step is read before its storage renumbering. Earlier steps
follow the attained saved rows. -/
noncomputable def executedAncestry :
    (n : ℕ) → (hn : n ≤ steps) → (a : Leaves k (A 0) n) →
    (q : (F.system.histories n hn a).Index) →
    Retains (parallelLeaves (fun x => (view 0 x).pack) n a).layout
      (F.executed n ((F.system.histories n hn a).term q)).pack.layout
  | 0, _, _, _ => Retains.id _
  | n+1, hn, a, q => by
    let hj := Nat.lt_of_succ_le hn
    let i : Fin steps := ⟨n,hj⟩
    let c := fun j : Fin k => Replay.state F n hj.le (a j) (q.1 j)
    exact (Retains.parallel fun j => savedAncestry F save n hj.le (a j) (q.1 j)).trans
      (Retains.step e (F.step i c) q.2)

/-- Flattening changes the public names of the ports in both networks;
the retained hosts have the same addresses. -/
def Retains.flat {R : Type*} {n : ℕ} {source target : Pack D (Port k P n) (width bits k n) R}
    (r : Retains source.layout target.layout) :
    Retains (flattenPack n source).layout (flattenPack n target).layout :=
  ⟨r.site,fun z => r.attach ((portEquiv k P n).symm z)⟩

/-- Terminal ancestry in the flat order of the original input array,
on the same physical output used by the geometric estimates. -/
noncomputable def terminalAncestry (a : Fin (k^steps) → A 0) (q : F.Hist a) :
    Retains (flattenPack steps (parallelLeaves (fun x => (view 0 x).pack) steps
      (leavesEquiv k (A 0) steps a))).layout (flattenPack steps (F.terminal a q).pack).layout :=
  (executedAncestry F save steps le_rfl (leavesEquiv k (A 0) steps a) q).flat

section FlatNames

variable {k : ℕ} {X R : Type*} (leaf : X → Pack D P bits R)

/-- The nested disjoint union of the initial sites has the same row-major
leaf numbers as the flat physical array. -/
def originalNames : (n : ℕ) → (flat : Fin (k^n) → X) →
    (parallelLeaves leaf n (leavesEquiv k X n flat)).layout.Site ≃
      (parallelPacks fun i => leaf (flat i)).layout.Site
  | 0, flat => (Equiv.uniqueSigma fun i : Fin 1 => (leaf (flat i)).layout.Site).symm
  | n+1, flat =>
    (Equiv.sigmaCongrRight fun i : Fin k => originalNames n (fun j => flat (copyIndex k n (i,j)))).trans
      (Equiv.sigmaAssocProd.symm.trans (Equiv.sigmaCongrLeft (β := fun i => (leaf (flat i)).layout.Site) (copyIndex k n)))

omit [NeZero D] in
/-- The nested parallel attachment maps to the original host of that flat
leaf, including when many different slots occupy the same vertex. -/
theorem originalNames_attach (n : ℕ) (flat : Fin (k^n) → X) (p : Port k P n) :
    originalNames leaf n flat ((parallelLeaves leaf n (leavesEquiv k X n flat)).layout.attach p) =
      (parallelPacks fun i => leaf (flat i)).layout.attach (portEquiv k P n p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases p with ⟨i,p⟩
    let a := fun j => flat (copyIndex k n (i,j))
    exact congrArg (fun z : (j : Fin (k^n)) × (leaf (a j)).layout.Site =>
      (⟨copyIndex k n (i,z.1),z.2⟩ : (parallelPacks fun l => leaf (flat l)).layout.Site))
      (ih a p)

/-- The site map from the original flat input packs to the identically
ordered public ports of the flattened tree. -/
def flatOriginal (n : ℕ) (flat : Fin (k^n) → X) :
    Retains (parallelPacks fun i => leaf (flat i)).layout
      (flattenPack n (parallelLeaves leaf n (leavesEquiv k X n flat))).layout where
  site := (originalNames leaf n flat).symm.toEmbedding
  attach z := by
    let eqv := originalNames leaf n flat
    apply eqv.injective
    change eqv ((parallelLeaves leaf n (leavesEquiv k X n flat)).layout.attach ((portEquiv k P n).symm z)) =
      eqv (eqv.symm ((parallelPacks fun i => leaf (flat i)).layout.attach z))
    rw [eqv.apply_symm_apply]
    exact (originalNames_attach leaf n flat _).trans (congrArg _ ((portEquiv k P n).apply_symm_apply z))

end FlatNames

/-- The final physical site map from the genuinely flat array of original
leaf packs to the measured terminal output of this exact history. -/
noncomputable def terminalHosts (a : Fin (k^steps) → A 0) (q : F.Hist a) :
    Retains (parallelPacks fun i => (view 0 (a i)).pack).layout
      (flattenPack steps (F.terminal a q).pack).layout :=
  (flatOriginal (fun x => (view 0 x).pack) steps a).trans (terminalAncestry F save a q)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0271x0
section


-- SOURCE OAI.Computability.BorderVNP.ShortenCatalogProgram
section
/-!
# From finitely prepared stage templates to the concrete physical program

The stage's relative sites, length cutoff, word length, quotient depth
threshold and concentration constants are fixed before its fan-in or input
packs. Its operation acts on the actual child networks. The canonical
histogram outputs are stored directly, including their tracked midpoints.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Cover Crossing Epoch CombiningStep PlacedStep
open scoped Classical

variable {D m k d : ℕ} {I P : Type} [Fintype I] {K : Type*} {bits : P → ℕ}

/-- The three geometric properties needed as inputs to the prepared
motion, signed-bin matching and concentration selection. -/
structure Catalog.PlacedAt (S : Finset (HyperbolicHost I)) (h : ℝ)
    (p : PlacedPack D P bits K I d) : Prop where
  /-- Every retained or inserted vertex is in a listed relative site class. -/
  sites : ∀ v, Catalog.relative d (p.site v) ∈ S
  /-- All charged cables satisfy the same fixed short scale. -/
  short : ∀ c, p.charged c = true → dist (p.site (p.pack.layout.src c)) (p.site (p.pack.layout.dst c)) ≤ 2*h
  /-- The tracked center of every active cable lies within half its endpoint distance of its source. -/
  midpoint : ∀ c, p.active c = true → dist (p.midpoint c) (p.site (p.pack.layout.src c)) ≤
    dist (p.site (p.pack.layout.src c)) (p.site (p.pack.layout.dst c)) / 2

variable [NeZero D] [Field K] {B : Type} [Fintype B] {child : Fin k → PlacedPack D P bits K I d} {out : ℕ}

/-- The successor catalog and unchanged short cap establish the full
preparation predicate on each actual output. Its tracked midpoint is
the quotient midpoint of these very endpoints. -/
theorem Catalog.PlacedAt.result (e : PaidIdentity K D m) (s : PlacedStep m B out child) (q : s.Index e)
    (next : Finset (HyperbolicHost I)) (h : ℝ)
    (hs : ∀ v, Catalog.relative out ((s.result e q).site v) ∈ next)
    (hl : ∀ c, (s.result e q).charged c = true →
      dist ((s.result e q).site ((s.result e q).pack.layout.src c))
        ((s.result e q).site ((s.result e q).pack.layout.dst c)) ≤ 2*h) :
    Catalog.PlacedAt next h (s.result e q) := by
  refine ⟨hs,hl,?_⟩
  intro c _
  let p := s.result e q
  exact (surfaceMidpoint_dist (p.site (p.pack.layout.src c)) (p.site (p.pack.layout.dst c))).1.le

namespace Adaptive

/-- A single uniform geometric preparation at a given finite catalog. Its
exact pack operation, both measured inputs and the next preparation are
available at every sufficiently deep quotient and every positive fan-in. -/
structure StageTemplate (e : PaidIdentity K D m) (I : Type) [Fintype I] (hCap hSaving ν : ℝ)
    (S : Finset (HyperbolicHost I)) where
  /-- Fixed relative addresses in one tile. -/
  Bin : Type
  /-- Enumeration of these addresses. -/
  [finite : Fintype Bin]
  /-- Relative-site catalog prepared for all possible joint output histograms. -/
  nextSites : Finset (HyperbolicHost I)
  /-- Chosen Hecke word length. -/
  word : ℕ
  /-- Lowest admissible output depth. -/
  floor : ℕ
  /-- Multiplier from minimum positive segment length. -/
  meanFactor : ℝ
  /-- Multiplier for the chosen independent whole-pack motions. -/
  motionFactor : ℝ
  /-- Both multipliers can be used in the stage calibration. -/
  nonneg : 0 ≤ meanFactor ∧ 0 ≤ motionFactor
  /-- Realize a geometric operation on these exact children, together with
  its measured motion data and closure on every attained histogram. -/
  run : ∀ (d : ℕ), floor ≤ d → ∀ {k : ℕ} (hk : 0 < k) {P : Type} {bits : P → ℕ}
    (child : Fin k → PlacedPack D P bits K I (d+2*word)),
    (∀ i, Catalog.PlacedAt S hCap (child i)) →
    ∃ s : PlacedStep m Bin d child, Nonempty (Measurements s hk hSaving ν meanFactor motionFactor) ∧
      ∀ q : s.Index e, Catalog.PlacedAt nextSites hCap (s.result e q)

attribute [instance] StageTemplate.finite

variable {hCap hSaving ν : ℝ} {e : PaidIdentity K D m} {S : Finset (HyperbolicHost I)}

/-- Use a stage on the actual scheduled input level by transporting along
the exact integer depth equation. -/
theorem StageTemplate.atLevel (t : StageTemplate e I hCap hSaving ν S) {old next : ℕ}
    (hlevel : old = next+2*t.word) (hfloor : t.floor ≤ next) (hk : 0 < k)
    (child : Fin k → PlacedPack D P bits K I old) (hchild : ∀ i, Catalog.PlacedAt S hCap (child i)) :
    ∃ s : PlacedStep m t.Bin next child, Nonempty (Measurements s hk hSaving ν t.meanFactor t.motionFactor) ∧
      ∀ q : s.Index e, Catalog.PlacedAt t.nextSites hCap (s.result e q) := by
  subst old
  exact t.run next hfloor hk child hchild

/-- The finite chain of chosen stage preparations. -/
abbrev StagePath (b : ℕ) (e : PaidIdentity K D m) (I : Type) [Fintype I] (hCap hSaving ν : ℝ) :=
  PreparedPath b (StageTemplate e I hCap hSaving ν) (fun _ t => t.nextSites)

variable {b : ℕ} (path : StagePath b e I hCap hSaving ν)

/-- Install one measured program directly on the stage states selected by
the prepared path. Every successor is the original physical result of
its chosen step. All thresholds hold simultaneously for this schedule. -/
theorem StagePath.exists_program (terminal last : ℕ) (hk : 0 < k)
    (hf : ∀ i : Fin b, (path.pattern i).floor ≤ Levels.level (fun j => (path.pattern j).word) terminal last (i.val+1)) :
    let levels := Levels.level (fun i => (path.pattern i).word) terminal last
    let good := fun n (p : PlacedPack D (Port k P n) (width bits k n) K I (levels n)) =>
      Catalog.PlacedAt (path.catalog n) hCap p
    ∃ F : Program (B := fun i => (path.pattern i).Bin) e (fun n (p : Program.Prepared good n) => p.val),
      (∀ i c, Nonempty (Measurements (F.step i c) hk hSaving ν (path.pattern i).meanFactor
        (path.pattern i).motionFactor)) ∧
      ∀ i c q, (F.advance i c q).val = (F.step i c).result e q := by
  intro levels good
  have H (i : Fin b) (c : Fin k → Program.Prepared good i.val) :=
    (path.pattern i).atLevel (Levels.step_depth (fun j => (path.pattern j).word) terminal last i)
      (hf i) hk (fun j => (c j).val) (fun j => (c j).property)
  choose step measure closed using H
  have ok (i : Fin b) (c : Fin k → Program.Prepared good i.val) (q : (step i c).Index e) :
      good (i.val+1) ((step i c).result e q) := by
    change Catalog.PlacedAt (path.catalog (i.val+1)) hCap _
    rw [path.next i]
    exact closed i c q
  exact ⟨Program.ofClosed e good step ok,measure,fun _ _ _ => rfl⟩

end Adaptive
end Shortening

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenCatalogEpoch
section
/-!
# One physical shortening epoch over a finite path of prepared catalogs

Once each finite relative catalog has a geometric stage preparation, no
step witness or physical program has to be supplied by the input packs.
The path, cumulative depth drop and stage coefficients are fixed before
the fan-in. The output bounds and exact public histories belong to a
single program installed on the actual leaves at the given deep level.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Crossing Cover Epoch Filter Topology PlacedStep
open scoped Classical

variable {I P : Type} [Fintype I] {D m k b : ℕ} [NeZero D] {K : Type*} [Field K]
    {bits : P → ℕ} {e : PaidIdentity K D m} {hCap hSaving ν : ℝ}

namespace StagePath

variable (path : StagePath b e I hCap hSaving ν)

/-- The actual cover depths of the entire prepared path starting at the
specified high level, including a last word reserved for the site motion. -/
def depths (last high : ℕ) : ℕ → ℕ :=
  let word := fun i => (path.pattern i).word
  Levels.level word (high - Levels.totalDrop word last) last

/-- A single high-level threshold checks every intermediate depth floor and
the chosen floor for the final site motion. -/
def threshold (last lastFloor : ℕ) : ℕ := Levels.totalDrop (fun i => (path.pattern i).word) last +
  (lastFloor + ∑ i, (path.pattern i).floor)

/-- Actual admissible public states on the chosen path of quotient levels. -/
abbrev State (P : Type) (bits : P → ℕ) (k last high j : ℕ) :=
  {p : PlacedPack D (Port k P j) (width bits k j) K I (path.depths last high j) //
    Catalog.PlacedAt (path.catalog j) hCap p}

/-- Every such deep input level admits one actual, measured, directly stored
program with all tile counts bounded by the original product tile count. -/
theorem program_at_start (last lastFloor high : ℕ) (hhigh : path.threshold last lastFloor ≤ high)
    (hk : 0 < k) :
    path.depths last high 0 = high ∧
    lastFloor ≤ high - Levels.totalDrop (fun i => (path.pattern i).word) last ∧
    (∀ j, Fintype.card (I → Deck (path.depths last high j+1)) ≤ Fintype.card (I → Deck (high+1))) ∧
    ∃ F : Program (B := fun i => (path.pattern i).Bin) e (fun n (p : path.State P bits k last high n) => p.val),
      (∀ i c, Nonempty (Measurements (F.step i c) hk hSaving ν (path.pattern i).meanFactor
        (path.pattern i).motionFactor)) ∧
      ∀ i c q, (F.advance i c q).val = (F.step i c).result e q := by
  let word := fun i => (path.pattern i).word
  let terminal := high - Levels.totalDrop word last
  obtain ⟨hstart,hlast,hfloor⟩ := Levels.of_start word last lastFloor (fun i => (path.pattern i).floor) hhigh
  refine ⟨hstart,hlast,fun j => ?_,path.exists_program terminal last hk hfloor⟩
  exact (Levels.tiles_le_start word I terminal last j).trans_eq (congrArg (fun n =>
    Fintype.card (I → Deck (n+1))) hstart)

end StagePath

/-- The quantitative epoch on arbitrary actual placed input leaves. Each
stage's input measurements and output catalog closure follow from a single
preparation selected for that relative catalog, before the integer fan-in
and absolute cover levels. No numerical step estimates are inputs. -/
theorem exists_catalog_epoch (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ hSaving : ℝ, 0 < hSaving ∧
    ∀ L A : ℝ, 0 ≤ L → 0 ≤ A → ∃ b : ℕ, 0 < b ∧
    ∀ (hCap : ℝ) (initial : Finset (HyperbolicHost I)),
    (∀ S, Nonempty (StageTemplate e I hCap hSaving ν S)) →
    ∃ path : StagePath b e I hCap hSaving ν, path.catalog 0 = initial ∧
    ∀ Cin Cout : ℝ, 0 ≤ Cin → 0 ≤ Cout →
    ∃ weight : ℝ, 0 < weight ∧ ∃ E : ℝ, 0 < E ∧ ∀ᶠ k : ℕ in atTop, ∃ _hk : 0 < k,
    ∀ {P : Type} {bits : P → ℕ} (last lastFloor high : ℕ), path.threshold last lastFloor ≤ high →
      ∃ F : Program (B := fun i => (path.pattern i).Bin) e (fun n (p : path.State P bits k last high n) => p.val),
        (∀ i c q, (F.advance i c q).val = (F.step i c).result e q) ∧
        ∀ (M : ℝ), 0 ≤ M → ∀ a : Leaves k (path.State P bits k last high 0) b,
          allLeaves (fun p => p.val.length ≤ M * L ∧ p.val.concentration ≤ M * (Cin/weight)) b a →
          ∀ q : (F.system.histories b le_rfl a).Index,
          let out := ((F.system.layer b).state ((F.system.histories b le_rfl a).term q)).val
          (A*out.length + weight*Cout*out.concentration) / (k : ℝ)^b ≤
            M/2 + E * Fintype.card (I → Deck (high+1)) := by
  obtain ⟨ν,hν,hSaving,hh,epoch⟩ := exists_physical_epoch (I := I) e hm
  refine ⟨ν,hν,hSaving,hh,?_⟩
  intro L A hL hA
  obtain ⟨b,hb,calibrate⟩ := epoch L A hL hA
  refine ⟨b,hb,?_⟩
  intro hCap initial prepare
  obtain ⟨path,hpath⟩ := exists_prepared_path (StageTemplate e I hCap hSaving ν)
    (fun _ t => t.nextSites) prepare b initial
  refine ⟨path,hpath,?_⟩
  intro Cin Cout hin hout
  obtain ⟨weight,hw,E,hE,event⟩ := calibrate (fun i => (path.pattern i).Bin)
    (fun i => (path.pattern i).meanFactor) (fun i => (path.pattern i).motionFactor) Cin Cout
    (fun i => (path.pattern i).nonneg.1) (fun i => (path.pattern i).nonneg.2) hin hout
  refine ⟨weight,hw,E,hE,?_⟩
  filter_upwards [event] with k h
  obtain ⟨hk,h⟩ := h
  refine ⟨hk,?_⟩
  intro P bits last lastFloor high hhigh
  obtain ⟨_,_,vol,F,measured,stored⟩ := StagePath.program_at_start (P := P) (bits := bits) path last lastFloor high hhigh hk
  refine ⟨F,stored,?_⟩
  intro M hM a ha q
  exact h (StagePath.depths path last high) (fun n (p : StagePath.State path P bits k last high n) => p.val)
    F M _ hM (Nat.cast_nonneg _) (fun i => by exact_mod_cast vol (i.val+1)) measured a ha q

end Shortening.Adaptive

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochRoundInputGeometry
section
/-!
# Finite relative catalogs of the exact starting subdivision

The relative site alphabet contains the origin and the catalog hop ends.
An oriented catalog segment and one common integral translation recover
both physical cable endpoints and their selected midpoint. At every
sufficiently deep level the cable has its exact positive catalog length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open BorderVNP.Shortening BorderVNP.Shortening.Catalog BorderVNP.Crossing BorderVNP.Epoch Finset
open scoped Classical

variable {I P : Type} [Fintype I] {D d : ℕ} {bits : P → ℕ} {R : Type*} [CommSemiring R]
  {L h : ℝ} {p : Pack D P bits R}

/-- Oriented segment type of one fixed catalog hop. -/
noncomputable def hopType (hh : 0 < h) (t : Hop I L h) : SegmentType I where
  center := (framedHop hh t).center
  direction := (framedHop hh t).direction
  unit := (framedHop hh t).unit
  radius := hopLength h t.1 / 2
  positive := half_pos (hopLength_bounds hh t.1).1

/-- The finite normalized site catalog, including all inserted equality sites. -/
noncomputable def startingSites (I : Type) [Fintype I] (L h : ℝ) : Finset (HyperbolicHost I) :=
  insert (normalize (productOrigin I)) (univ.image (fun t : Hop I L h => normalize (hopPosition t 1)))

/-- Site locations of the real starting network are in the fixed relative site alphabet. -/
theorem initial_site_catalog (s : SiteRoutes p I d L) (hh : 0 < h) (v : (s.initialPlacedPack hh).pack.layout.Site) :
    relative d ((s.initialPlacedPack hh).site v) ∈ startingSites I L h := by
  classical
  rcases v with v | ⟨e,j⟩
  · change relative d (productProjection _ (translatePoint _ (productOrigin I))) ∈ _
    rw [relative_projection,normalize_translate]
    exact mem_insert_self _ _
  · by_cases he : s.active e
    · change relative d (s.physical h (.inr ⟨e,j⟩)) ∈ _
      rw [s.physical_equality he,relative_projection,normalize_translate]
      exact mem_insert_of_mem (mem_image.mpr ⟨_,mem_univ _,rfl⟩)
    · have hj := j.isLt
      simp [routes,he] at hj

/-- One cutoff works for all depths, all inputs and all active subdivided cables. Each
entry identifies its two true endpoints and its true selected midpoint by a single
common tile translation, and realizes the exact catalog length. -/
theorem initial_framed_catalog (I : Type) [Fintype I] {L h : ℝ} (hh : 0 < h) :
    ∃ l, ∀ d, l ≤ d+1 → ∀ {D : ℕ} {P : Type} {bits : P → ℕ} {R : Type*} [CommSemiring R]
      {p : Pack D P bits R} (s : SiteRoutes p I d L),
      let initial := s.initialPlacedPack hh
      ∀ e : initial.pack.layout.Edge, initial.charged e = true →
      ∃ (t : Hop I L h) (a : I → gamma 1),
        productProjection (d+1) (translatePoint a (hopType hh t).ends.1) = initial.site (initial.pack.layout.src e) ∧
        productProjection (d+1) (translatePoint a (hopType hh t).ends.2) = initial.site (initial.pack.layout.dst e) ∧
        productProjection (d+1) (translatePoint a (hopType hh t).center) = initial.midpoint e ∧
        dist (initial.site (initial.pack.layout.src e)) (initial.site (initial.pack.layout.dst e)) =
          2*(hopType hh t).radius ∧ 2*(hopType hh t).radius ≤ h := by
  obtain ⟨l,hl⟩ := eventually_hop_length (I := I) (L := L) hh
  refine ⟨l,?_⟩
  intro d hd D P bits R _ p s initial e he
  rcases e with ⟨c,j⟩
  change s.active c = true at he
  let t : Hop I L h := (s.step c he,⟨j.val,s.hop_index he j⟩)
  let a := s.origin (p.layout.src c)
  have ha := s.physical_source he j
  have hb := s.physical_target he j
  have hleft : (hopType hh t).ends.1 = hopPosition t 0 := (framedHop hh t).first
  have hright : (hopType hh t).ends.2 = hopPosition t 1 := (framedHop hh t).last
  refine ⟨t,a,?_,?_,?_,?_,?_⟩
  · rw [hleft]; exact ha.symm
  · rw [hright]; exact hb.symm
  · change _ = if he' : s.active c then _ else _
    simp only [he,reduceDIte]
    rfl
  · change dist (s.physical h ((p.layout.subdivide (s.routes h)).src ⟨c,j⟩))
      (s.physical h ((p.layout.subdivide (s.routes h)).dst ⟨c,j⟩)) = 2*(hopType hh t).radius
    rw [ha,hb]
    exact (hl (d+1) hd a t).trans (by change _ = 2*(hopLength h t.1/2); ring)
  · change 2*(hopLength h t.1/2) ≤ h
    linarith [(hopLength_bounds hh t.1).2]

private theorem center_to_first (t : SegmentType I) : dist t.center t.ends.1 = t.radius := by
  have zero : productLine t.direction 0 = productChart 0 := by
    ext1 i
    change tangentLine (unitDirection (t.direction i)) (0 * ‖t.direction i‖) = tangentChart 0
    simp [tangentLine]
  have hc := (congrArg (shiftTo t.center) zero).trans (shiftTo_chart_zero _)
  calc
    _ = dist (shiftTo t.center (productLine t.direction 0))
        (shiftTo t.center (productLine t.direction (-t.radius))) := congrArg (fun x => dist x _) hc.symm
    _ = _ := by rw [(shiftTo_isometry _).dist_eq,dist_productLine,zero_sub,neg_neg,abs_of_pos t.positive,t.unit,mul_one]

/-- The physical input of the prepared epoch satisfies its full three-part catalog predicate
at every sufficiently deep level, uniformly in the starting site pack. -/
theorem initial_placedAt (I : Type) [Fintype I] {L h : ℝ} (hh : 0 < h) :
    ∃ floor, ∀ d, floor ≤ d+1 → ∀ {D : ℕ} {P : Type} {bits : P → ℕ} {R : Type*} [CommSemiring R]
      {p : Pack D P bits R} (s : SiteRoutes p I d L),
        PlacedAt (startingSites I L h) h (s.initialPlacedPack hh) := by
  obtain ⟨l,hl⟩ := initial_framed_catalog (L := L) I hh
  refine ⟨l,?_⟩
  intro d hd D P bits R _ p s
  refine ⟨s.initial_site_catalog hh,?_,?_⟩
  · intro e he
    obtain ⟨t,_,_,_,_,hdist,hlen⟩ := hl d hd s e he
    exact hdist.le.trans (hlen.trans (by linarith))
  · intro e he
    obtain ⟨t,a,hs,_,hm,hdist,_⟩ := hl d hd s e (((s.initialPlacedPack hh).active_iff _).mp he).1
    rw [hdist,← hm,← hs]
    apply (productProjection_dist_le _ _ _).trans
    rw [(translatePoint_isometry a).dist_eq,center_to_first]
    linarith

end Cover.SiteRoutes

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenActualTemplate
section
/-!
# Preparing the physical stage before choosing the epoch fan-in

The common radius is fixed before any round. Each current finite catalog
then determines a finite frame table, relative bins, a depth floor and the
next site catalog. The same stage operates on arbitrary admissible children,
and every histogram branch returns a new admissible placed pack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Epoch Cover Cover.Frame Framed Adaptive CombiningStep
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

omit [Field K] in
private theorem PlacedStep.Measurements.withFits {P I U : Type} [Fintype I] [Fintype U]
    {bits : P → ℕ} {k d d' : ℕ} {child : Fin k → PlacedPack D P bits K I d}
    {s : PlacedStep m U d' child} {hk : 0 < k} {h h' ν ν' u v : ℝ}
    (M : PlacedStep.Measurements s hk h ν u v) (hh : h ≤ h') (hn : ν ≤ ν') :
    Nonempty (PlacedStep.Measurements s hk h' ν' u v) :=
  ⟨{M with fits := s.placed.fits_mono _ _ _ _ hh hn M.fits}⟩

/-- One actual stage at the prepared scale. The physical preservation of the
relative site list and radius holds for every possible joint histogram. -/
theorem PreparedBins.stageTemplate {S : Finset (HyperbolicHost (Cube D))} {h H ν θ η : ℝ}
    (B : PreparedBins D S h η) (hh : 0 ≤ h) (hH : h ≤ H) (hθ : θ ≤ ν)
    (hsafe : θ ≤ 4) (hη : η ≤ θ/4) : Nonempty (StageTemplate e (Cube D) h H ν S) := by
  obtain ⟨n,l,u,v,hu,hv,run⟩ := (B.eventually_measured (K := K) hh hη).exists
  refine ⟨{
    Bin := B.Bin
    nextSites := B.successorSites n e
    word := n
    floor := l
    meanFactor := u
    motionFactor := v
    nonneg := ⟨hu,hv⟩
    run := ?_
  }⟩
  intro d hd k hk P bits child prep
  obtain ⟨L,ω,g,hold,hchart,hproject,⟨measure⟩⟩ := run d hd (m := m) hk child
    (fun i => (prep i).sites) (fun i => (prep i).short) (fun i => (prep i).midpoint)
  let step := B.placedStep child L ω g
  refine ⟨step,measure.withFits hH hθ,?_⟩
  intro q
  obtain ⟨s,c⟩ := B.result_catalog child L ω g e (fun i => (prep i).sites) hold hchart hproject hsafe measure.fits q
  exact Catalog.PlacedAt.result e step q _ _ s c

/-- Fix one positive radius cap, at most one eighth, simultaneously for every
catalog that might arise in any later round. This leaves the radius needed for
final site rounding, while the quantitative saving still uses its original scale. -/
theorem exists_stageTemplates {H ν : ℝ} (hH : 0 < H) (hν : 0 < ν) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1/8 ∧ ∀ S : Finset (HyperbolicHost (Cube D)),
      Nonempty (StageTemplate e (Cube D) h H ν S) := by
  let θ := min ν 1
  have hθ : 0 < θ := lt_min hν zero_lt_one
  let η := θ/4
  have hη : 0 < η := div_pos hθ (by norm_num)
  obtain ⟨h₀,hp,charts⟩ := exists_preparedBins (D := D) hη
  let h := min (min H h₀) (1/8)
  have pos : 0 < h := lt_min (lt_min hH hp) (by norm_num)
  have hs : h ≤ min H h₀ := min_le_left ..
  refine ⟨h,pos,min_le_right ..,?_⟩
  intro S
  obtain ⟨B⟩ := charts h ⟨pos,hs.trans (min_le_right ..)⟩ S
  exact B.stageTemplate e pos.le (hs.trans (min_le_left ..)) (min_le_left ..)
    ((min_le_right ν (1:ℝ)).trans (by norm_num)) le_rfl

end Shortening

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenCatalogCertificates
section
/-!
# Keeping additional certificates for the same selected physical operations

A sampled placement can prove both the motion measurements and a public
record update. The program below selects a single jointly certified
operation at every realized child tuple. Thus a capacity or public-row
estimate proved for those same placements remains available after all
adaptive histograms have been chosen.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Crossing Epoch PlacedStep
open scoped Classical

variable {D m k b : ℕ} [NeZero D] {I P : Type} [Fintype I] {K : Type*} [Field K]
    {bits : P → ℕ} {e : PaidIdentity K D m} {hCap hSaving ν : ℝ}

/-- Choose all finite templates together with their stronger stage
certificates before selecting a level or fan-in. The successor catalog
is the successor of the same certified template. -/
theorem exists_stage_path_with (b : ℕ) (initial : Finset (HyperbolicHost I))
    (certificate : ∀ S, StageTemplate e I hCap hSaving ν S → Prop)
    (prepare : ∀ S, ∃ t : StageTemplate e I hCap hSaving ν S, certificate S t) :
    ∃ path : StagePath b e I hCap hSaving ν, path.catalog 0 = initial ∧
      ∀ i, certificate (path.catalog i.val) (path.pattern i) := by
  let T := fun S => {t : StageTemplate e I hCap hSaving ν S // certificate S t}
  obtain ⟨p,hp⟩ := exists_prepared_path T (fun _ t => t.val.nextSites)
    (fun S => (prepare S).elim fun t ht => ⟨⟨t,ht⟩⟩) b initial
  exact ⟨⟨p.catalog,fun i => (p.pattern i).val,p.next⟩,hp,fun i => (p.pattern i).property⟩

namespace Program

variable {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}

/-- Choose and store one concrete step satisfying an arbitrary joint
certificate on the original child tuple. Every local coefficient table,
midpoint, and charged edge is the one from that chosen result. -/
theorem exists_with
    (good : ∀ n, PlacedPack D (Port k P n) (width bits k n) K I (depth n) → Prop)
    (certificate : ∀ (i : Fin b) (c : Fin k → Prepared good i.val),
      PlacedStep m (B i) (depth (i.val+1)) (fun j => (c j).val) → Prop)
    (select : ∀ (i : Fin b) (c : Fin k → Prepared good i.val),
      ∃ s : PlacedStep m (B i) (depth (i.val+1)) (fun j => (c j).val), certificate i c s ∧
        ∀ q : s.Index e, good (i.val+1) (s.result e q)) :
    ∃ F : Program (B := B) e (fun n (p : Prepared good n) => p.val),
      (∀ i c, certificate i c (F.step i c)) ∧
      ∀ i c q, (F.advance i c q).val = (F.step i c).result e q := by
  choose step cert closed using select
  exact ⟨ofClosed e good step closed,cert,fun _ _ _ => rfl⟩

end Program

namespace StagePath

variable (path : StagePath b e I hCap hSaving ν) (last high : ℕ)

set_option maxHeartbeats 800000 in
/-- Select one program carrying both the analytic measurements and any
additional public or resource certificate for the very same stage choices.
The additional selection premise is on a single physical operation per
child tuple, before the profile is chosen. -/
theorem exists_program_with (hk : 0 < k)
    (extra : ∀ (i : Fin b) (c : Fin k → path.State P bits k last high i.val),
      PlacedStep m (path.pattern i).Bin (path.depths last high (i.val+1)) (fun j => (c j).val) → Prop)
    (select : ∀ (i : Fin b) (c : Fin k → path.State P bits k last high i.val),
      ∃ s : PlacedStep m (path.pattern i).Bin (path.depths last high (i.val+1)) (fun j => (c j).val),
        Nonempty (Measurements s hk hSaving ν (path.pattern i).meanFactor (path.pattern i).motionFactor) ∧
        extra i c s ∧ ∀ q : s.Index e, Catalog.PlacedAt (path.catalog (i.val+1)) hCap (s.result e q)) :
    ∃ F : Program (B := fun i => (path.pattern i).Bin) e (fun n (p : path.State P bits k last high n) => p.val),
      (∀ i c, Nonempty (Measurements (F.step i c) hk hSaving ν (path.pattern i).meanFactor
        (path.pattern i).motionFactor)) ∧ (∀ i c, extra i c (F.step i c)) ∧
      ∀ i c q, (F.advance i c q).val = (F.step i c).result e q := by
  let good := fun n (p : PlacedPack D (Port k P n) (width bits k n) K I (path.depths last high n)) =>
    Catalog.PlacedAt (path.catalog n) hCap p
  let cert := fun (i : Fin b) (c : Fin k → Program.Prepared good i.val)
      (s : PlacedStep m (path.pattern i).Bin (path.depths last high (i.val+1)) (fun j => (c j).val)) =>
    Nonempty (Measurements s hk hSaving ν (path.pattern i).meanFactor (path.pattern i).motionFactor) ∧ extra i c s
  have pick (i : Fin b) (c : Fin k → Program.Prepared good i.val) :=
    (select i c).imp fun s hs => show cert i c s ∧ ∀ q : s.Index e, good (i.val+1) (s.result e q) from
      ⟨⟨hs.1,hs.2.1⟩,hs.2.2⟩
  obtain ⟨F,hF,hstore⟩ := Program.exists_with (B := fun i => (path.pattern i).Bin) good cert pick
  exact ⟨F,fun i c => (hF i c).1,fun i c => (hF i c).2,hstore⟩

end StagePath
end Shortening.Adaptive

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenStageRecords
section
/-!
# Keeping both physical record bounds on the selected stage path

The record bound quantifies over all prior records and private payloads
on the actual child sites and over both counting modes. One joint choice
of motion and placement supplies the analytic measurements, successor
catalog membership and physical record update for every histogram.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Cover Epoch Crossing Adaptive
open scoped Classical

variable {D m k b d d' : ℕ} [NeZero D] {K : Type*} [Field K] {I P B : Type} [Fintype I]
    [Fintype B] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}

/-- A uniform bound on descriptor count and expanded weight at every
output tile, for arbitrary input site data on this exact chosen step. -/
def PlacedStep.RecordFactor (s : PlacedStep m B d' child) (e : PaidIdentity K D m) (C : ℕ) : Prop :=
  ∀ [Fintype P] (q : s.Index e) (ex : Bool) (prior payload : ∀ i, (child i).pack.layout.Site → ℕ) (M : ℕ),
    (∀ i t, localRecords (child i).pack.layout ex (prior i) (payload i)
      (fun v => productTileName d ((child i).site v) = t) ≤ M) →
    ∀ o, 1 + s.resultLocalRecords e q ex prior payload o ≤ C*k*(1+M)

namespace Adaptive

variable {e : PaidIdentity K D m} {hCap hSaving ν : ℝ} {S : Finset (HyperbolicHost I)}

/-- A stage's jointly realizable record factor. All future table entries,
fan-ins, quotient levels, and histograms use the same C. -/
def StageTemplate.HasRecordFactor (t : StageTemplate e I hCap hSaving ν S) (C : ℕ) : Prop :=
  ∀ (d : ℕ), t.floor ≤ d → ∀ {k : ℕ} (hk : 0 < k) {P : Type} {bits : P → ℕ}
    (child : Fin k → PlacedPack D P bits K I (d+2*t.word)), (∀ i, Catalog.PlacedAt S hCap (child i)) →
    ∃ s : PlacedStep m t.Bin d child,
      Nonempty (PlacedStep.Measurements s hk hSaving ν t.meanFactor t.motionFactor) ∧
        s.RecordFactor e C ∧ ∀ q : s.Index e, Catalog.PlacedAt t.nextSites hCap (s.result e q)

/-- Transport the joint record and motion certificate along a scheduled level equality. -/
theorem StageTemplate.HasRecordFactor.atLevel {t : StageTemplate e I hCap hSaving ν S} {C : ℕ}
    (cert : t.HasRecordFactor C) {old next : ℕ} (heq : old = next+2*t.word) (hf : t.floor ≤ next)
    (hk : 0 < k) (child : Fin k → PlacedPack D P bits K I old) (valid : ∀ i, Catalog.PlacedAt S hCap (child i)) :
    ∃ s : PlacedStep m t.Bin next child,
      Nonempty (PlacedStep.Measurements s hk hSaving ν t.meanFactor t.motionFactor) ∧
        s.RecordFactor e C ∧ ∀ q : s.Index e, Catalog.PlacedAt t.nextSites hCap (s.result e q) := by
  subst old
  exact cert next hf hk child valid

/-- One actual program carries both its measurements and a uniform record
factor for each selected step. All stored sites, wires and payload slots
are the physical output of that same selected histogram. -/
theorem StagePath.program_at_start_records (path : StagePath b e I hCap hSaving ν)
    (C : Fin b → ℕ) (hc : ∀ i, (path.pattern i).HasRecordFactor (C i))
    (last lastFloor high : ℕ) (hh : path.threshold last lastFloor ≤ high) (hk : 0 < k) :
    ∃ F : Program (B := fun i => (path.pattern i).Bin) e (fun j (p : path.State P bits k last high j) => p.val),
      (∀ i c, Nonempty (PlacedStep.Measurements (F.step i c) hk hSaving ν
        (path.pattern i).meanFactor (path.pattern i).motionFactor)) ∧
      (∀ i c, (F.step i c).RecordFactor e (C i)) ∧
      ∀ i c q, (F.advance i c q).val = (F.step i c).result e q := by
  let word := fun i => (path.pattern i).word
  let terminal := high - Levels.totalDrop word last
  obtain ⟨_,_,floor⟩ := Levels.of_start word last lastFloor (fun i => (path.pattern i).floor) hh
  apply path.exists_program_with last high hk (fun i _ s => s.RecordFactor e (C i))
  intro i c
  obtain ⟨s,meas,records,closed⟩ := (hc i).atLevel (Levels.step_depth word terminal last i)
    (floor i) hk (fun j => (c j).val) (fun j => (c j).property)
  exact ⟨s,meas,records,fun q => path.next i ▸ closed q⟩

end Adaptive
end Shortening

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenActualRecordTemplate
section
/-!
# Actual measured stage preparations retaining the record certificate

The selected physical child labels, Hecke samples, canonical charts and
histogram network are shared by the length, concentration and record proofs.
Thus the same finite templates suffice for every tile depth, every positive
fan-in and every choice of input tables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Epoch Cover Cover.Frame Framed Adaptive CombiningStep
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

set_option maxHeartbeats 900000 in
/-- A prepared bin system supplies a jointly measured stage and a uniform
physical record factor. The source labels and motion of a child tuple are
chosen once for all histogram branches and all site payloads. -/
theorem PreparedBins.stageTemplate_records {S : Finset (HyperbolicHost (Cube D))} {h H ν θ η : ℝ}
    (B : PreparedBins D S h η) (hm : 0 < m) (hh : 0 ≤ h) (hH : h ≤ H) (ht : 0 ≤ θ)
    (hθ : θ ≤ ν) (hsafe : θ ≤ 4) (hη : η ≤ θ/4) :
    ∃ t : StageTemplate e (Cube D) h H ν S, ∃ C : ℕ, t.HasRecordFactor C := by
  obtain ⟨n,l,u,v,hu,hv,run⟩ := (B.eventually_measured (K := K) hh hη).exists
  obtain ⟨C,records⟩ := B.result_localRecords_of_children e n hm hh ht
  have joint (d : ℕ) (hd : max 1 l ≤ d) {k : ℕ} (hk : 0 < k) {P : Type} {bits : P → ℕ}
      (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n))
      (prep : ∀ i, Catalog.PlacedAt S h (child i)) :
      ∃ s : PlacedStep m B.Bin d child, Nonempty (PlacedStep.Measurements s hk H ν u v) ∧
        s.RecordFactor e C ∧ ∀ q : s.Index e, Catalog.PlacedAt (B.successorSites n e) h (s.result e q) := by
    cases d with
    | zero => omega
    | succ d =>
      let : NeZero k := ⟨Nat.ne_of_gt hk⟩
      obtain ⟨L,ω,g,hold,hchart,hproject,⟨measure⟩⟩ := run (d+1) ((le_max_right ..).trans hd) (m := m) hk child
        (fun i => (prep i).sites) (fun i => (prep i).short) (fun i => (prep i).midpoint)
      let s := B.placedStep child L ω g
      have wide : Nonempty (PlacedStep.Measurements s hk H ν u v) :=
        ⟨{measure with fits := s.placed.fits_mono _ s.bin s.perm s.positive hH hθ measure.fits}⟩
      refine ⟨s,wide,?_,?_⟩
      · intro fp
        exact records d child L ω g hold hchart hproject measure.fits
      · intro q
        obtain ⟨sites,cap⟩ := B.result_catalog child L ω g e (fun i => (prep i).sites)
          hold hchart hproject hsafe measure.fits q
        exact Catalog.PlacedAt.result e s q _ _ sites cap
  let t : StageTemplate e (Cube D) h H ν S := {
    Bin := B.Bin
    nextSites := B.successorSites n e
    word := n
    floor := max 1 l
    meanFactor := u
    motionFactor := v
    nonneg := ⟨hu,hv⟩
    run := fun d hd {_} hk {_ _} child prep => (joint d hd hk child prep).imp fun _ hs => ⟨hs.1,hs.2.2⟩ }
  exact ⟨t,C,joint⟩

/-- The common short scale works for every subsequent finite catalog, with
both measured rows and all physical records certified on one selected operation. -/
theorem exists_record_templates {H ν : ℝ} (hm : 0 < m) (hH : 0 < H) (hν : 0 < ν) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1/8 ∧ ∀ S : Finset (HyperbolicHost (Cube D)),
      ∃ t : StageTemplate e (Cube D) h H ν S, ∃ C : ℕ, t.HasRecordFactor C := by
  let θ := min ν 1
  have ht : 0 < θ := lt_min hν zero_lt_one
  let η := θ/4
  obtain ⟨h₀,hp,charts⟩ := exists_preparedBins (D := D) (show 0 < η from div_pos ht (by norm_num))
  let h := min (min H h₀) (1/8)
  have hh : 0 < h := lt_min (lt_min hH hp) (by norm_num)
  have small : h ≤ min H h₀ := min_le_left ..
  refine ⟨h,hh,min_le_right ..,?_⟩
  intro S
  obtain ⟨B⟩ := charts h ⟨hh,small.trans (min_le_right ..)⟩ S
  exact B.stageTemplate_records e hm hh.le (small.trans (min_le_left ..)) ht.le (min_le_left ..)
    ((min_le_right ν 1).trans (by norm_num)) le_rfl

/-- The entire relative site sequence and all its record constants are
chosen from the original catalog and finite number of rounds before
the fan-in, depth and physical leaf tuple. -/
theorem exists_record_path {H ν : ℝ} (hm : 0 < m) (hH : 0 < H) (hν : 0 < ν) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1/8 ∧ ∀ (b : ℕ) (initial : Finset (HyperbolicHost (Cube D))),
      ∃ path : StagePath b e (Cube D) h H ν, path.catalog 0 = initial ∧
      ∃ C : Fin b → ℕ, ∀ i, (path.pattern i).HasRecordFactor (C i) := by
  obtain ⟨h,hh,hshort,prep⟩ := exists_record_templates e hm hH hν
  refine ⟨h,hh,hshort,?_⟩
  intro b initial
  obtain ⟨path,hpath,hcert⟩ := exists_stage_path_with (e := e) b initial
    (fun _ t => ∃ C : ℕ, t.HasRecordFactor C) prep
  choose C hC using hcert
  exact ⟨path,hpath,C,hC⟩

end Shortening

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0286x10
section


-- SOURCE OAI.Computability.BorderVNP.ShortenSiteProgram
section
/-!
# Initial states and the terminal catalog of a prepared site epoch

Site inputs enter the actual K-ary program by geodesic equality subdivision.
The output at each attained history is the same placed pack stored in the
prepared program. Its relative sites and short charged lengths consequently
supply the final finite segment catalog needed for the rounding motion.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Crossing Cover Epoch Round Catalog Packing
open scoped Classical

variable {I P : Type} [Fintype I] {D m b k : ℕ} [NeZero D] {K : Type*} [Field K]
    {bits : P → ℕ} {e : PaidIdentity K D m} {h H ν L : ℝ}
    (path : StagePath b e I h H ν)

/-- Transporting the depth index retains the same site and move record. -/
def reindexRoutes {a z : ℕ} (he : a = z) {p : Pack D P bits K} (routes : SiteRoutes p I a L) : SiteRoutes p I z L :=
  he ▸ routes

omit [NeZero D] [Field K] in
/-- Reindexing does not alter the underlying actual routes or sites. -/
theorem reindexRoutes_heq {a z : ℕ} (he : a = z) {p : Pack D P bits K} (routes : SiteRoutes p I a L) :
    HEq (reindexRoutes he routes) routes := by cases he; rfl

omit [NeZero D] [Field K] in
/-- The initial site potential is invariant under this relabeling of the integer depth. -/
theorem reindexRoutes_potential {a z : ℕ} (he : a = z) {p : Pack D P bits K} (routes : SiteRoutes p I a L) (w : ℝ) :
    (reindexRoutes he routes).potential w = routes.potential w := by cases he; rfl

/-- Realize the zero stage by subdividing each input's actual valued pack.
The sites and their original costs are retained on this same leaf tuple. -/
theorem StagePath.initial_leaves (hh : 0 < h) :
    ∃ floor : ℕ, ∀ {k : ℕ} {P : Type} {bits : P → ℕ} (w : ℝ) last high, path.depths last high 0 = high → floor ≤ high+1 →
    path.catalog 0 = SiteRoutes.startingSites I L h →
    ∀ (input : Fin (k^b) → Pack D P bits K) (routes : ∀ i, SiteRoutes (input i) I high L),
      ∃ flat : Fin (k^b) → path.State P bits k last high 0,
      ∃ initial : ∀ i, InitialSites (flat i).val L hh,
        (∀ i, (initial i).pack = input i) ∧ (∀ i, (initial i).routes.potential w = (routes i).potential w) ∧
        (∀ i, HEq (initial i).routes (routes i)) := by
  obtain ⟨floor,init⟩ := SiteRoutes.initial_placedAt (L := L) I hh
  refine ⟨floor,?_⟩
  intro k P bits w last high hstart hfloor hc input routes
  let before := path.depths last high 0
  let r (i) : SiteRoutes (input i) I before L := reindexRoutes hstart.symm (routes i)
  let f (i) : path.State P bits k last high 0 := ⟨(r i).initialPlacedPack hh, by
    rw [hc]
    exact init before (hfloor.trans_eq (congrArg (·+1) hstart.symm)) (r i)⟩
  exact ⟨f,fun i => ⟨input i,r i,rfl⟩,fun _ => rfl,fun i => reindexRoutes_potential _ _ w,fun i => reindexRoutes_heq _ _⟩

/-- On a directly stored program the executed network is exactly the stored
network, including its site positions and charged midpoints. -/
theorem Program.executed_eq_state {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)]
    {depth : ℕ → ℕ} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Program (B := B) e view)
    (stored : ∀ i c q, view (i.val+1) (F.advance i c q) = (F.step i c).result e q)
    (n : ℕ) (z : (F.system.layer n).Name) : F.executed n z = view n ((F.system.layer n).state z) := by
  cases n with
  | zero => rfl
  | succ j => exact (stored ⟨j,z.2.1.down⟩ (fun i => (F.system.layer j).state (z.1 i)) z.2.2).symm

/-- The terminal relative catalog is selected before the fan-in, the absolute
levels, all leaf packs, and all their public histograms. -/
theorem StagePath.terminal_catalog (hh : 2*h ≤ 1/4) :
    ∃ V : Set (SegmentType I), V.Finite ∧
    ∀ {k : ℕ} {P : Type} {bits : P → ℕ} (last high : ℕ)
      (F : Program (B := fun i => (path.pattern i).Bin) e
        (fun n (p : path.State P bits k last high n) => p.val)),
      (∀ i c q, (F.advance i c q).val = (F.step i c).result e q) →
      ∀ (flat : Fin (k^b) → path.State P bits k last high 0) (i : F.Hist flat), FitsCatalog (F.terminal flat i) V (1/4) := by
  obtain ⟨V,hV,h⟩ := finite_segments (path.catalog b).finite_toSet (2*h)
  refine ⟨V,hV,?_⟩
  intro k P bits last high F stored flat i
  let z := (F.system.histories b le_rfl (leavesEquiv k (path.State P bits k last high 0) b flat)).term i
  let state := (F.system.layer b).state z
  have he : F.terminal flat i = state.val := F.executed_eq_state stored b z
  rw [he]
  have hs := state.property
  intro c
  obtain ⟨act,distinct⟩ := (state.val.active_iff c.val).mp c.property
  have short := hs.short _ act
  exact ⟨short.trans hh,h _ _ _ (hs.sites _) (hs.sites _) distinct short⟩

end Shortening.Adaptive

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochRoundFlatSites
section
/-!
# Flattening the external ports of an actual output at sites

The row-major port equivalence gives the ordinary site pack for the next
epoch. Its entire integral site routing, width and endpoint populations
are transported exactly. In the record count the only relabelled summands
are the external port descriptors.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open BorderVNP.Crossing BorderVNP.Epoch BorderVNP.Epoch.Round BorderVNP.Shortening BorderVNP.Shortening.Adaptive Finset
open scoped Classical

variable {I P : Type} [Fintype I] {D k b d : ℕ} {L : ℝ} {bits : P → ℕ} {R : Type*}
variable {p : Pack D (Port k P b) (width bits k b) R} (s : SiteRoutes p I d L)

/-- Integral routes on the ordinary flat external port list of this site pack. -/
noncomputable def flatten : SiteRoutes (flattenPack b p) I d L where
  origin := s.origin
  active := s.active
  step := s.step
  aligned := s.aligned

/-- Source and destination addresses and incident widths are the original ones. -/
theorem flatten_width_incidence :
    s.flatten.nonlocalWidth = s.nonlocalWidth ∧ s.flatten.incidence = s.incidence ∧
    s.flatten.incidenceConcentration = s.incidenceConcentration := ⟨rfl,rfl,rfl⟩

/-- Flattening the external labels preserves the exact site potential. -/
theorem flatten_potential (weight : ℝ) : s.flatten.potential weight = s.potential weight := rfl

/-- A free port labelled by its flat row-major index still attaches to the same site. -/
theorem flatten_port_site (z : Port k P b) :
    s.flatten.site ((flattenPack b p).layout.attach (portEquiv k P b z)) = s.site (p.layout.attach z) := by
  change s.site (p.layout.attach ((portEquiv k P b).symm ((portEquiv k P b) z))) = _
  rw [Equiv.symm_apply_apply]

/-- All descriptor and expanded record counts agree, even for an arbitrary set of sites. -/
theorem flatten_records [Fintype P] [Fintype (Port k P b)] (p : Pack D (Port k P b) (width bits k b) R)
    (ex : Bool) (prior payload : p.layout.Site → ℕ) (test : p.layout.Site → Prop) :
    localRecords (flattenPack b p).layout ex prior payload test = localRecords p.layout ex prior payload test := by
  classical
  unfold localRecords testedWidth
  apply congrArg₂ Nat.add rfl
  rw [← Equiv.sum_comp (portEquiv k P b) (fun z => if test ((flattenPack b p).layout.attach z)
    then recordCost ex (bits z.2) else 0)]
  apply sum_congr rfl
  intro z _
  change (if test (p.layout.attach ((portEquiv k P b).symm ((portEquiv k P b) z))) then
      recordCost ex (bits ((portEquiv k P b z).2)) else 0) = _
  rw [Equiv.symm_apply_apply,← width_portEquiv bits k b z]

end Cover.SiteRoutes

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochRoundRecordTree
section
/-!
# Per-tile public and expanded record bounds on an actual epoch

The same physical histories used for the tensor and site-potential estimate
carry the actual prior and payload records at each vertex. The fixed
subdivision factor, each of the finitely many measured-step factors, and the
final bounded motion give a uniform per-tile bound through the entire tree.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch.Round

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Shortening BorderVNP.Shortening.Adaptive Finset
open scoped Classical

attribute [local instance] portFintype

/-- Retained descriptor histories and extra expanded data associated with each physical box. -/
structure RecordData {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits) where
  /-- Number of earlier public descriptor records at this box. -/
  prior : N.Site → ℕ
  /-- Extra expanded data carried by this box. -/
  payload : N.Site → ℕ

/-- Reindexing the input level and the underlying pack transports a site-cap hypothesis
through the exact heterogeneous equality of the original integral route records. -/
theorem RecordData.transfer_site_cap {D d₁ d₂ : ℕ} {P I : Type} [Fintype P] [Fintype I]
    {K : Type*} {bits : P → ℕ} {L : ℝ} {p y : Pack D P bits K} {r₁ : SiteRoutes p I d₁ L}
    {r₂ : SiteRoutes y I d₂ L} (hd : d₁ = d₂) (hp : p = y) (hr : HEq r₁ r₂)
    (data : RecordData y.layout) (ex : Bool) (M : ℕ)
    (hm : ∀ t, localRecords y.layout ex data.prior data.payload (fun v => reduceMove d₂ (r₂.origin v) = t) ≤ M) :
    let stored := cast (congrArg (fun z : Pack D P bits K => RecordData z.layout) hp.symm) data
    ∀ t, localRecords p.layout ex stored.prior stored.payload (fun v => reduceMove d₁ (r₁.origin v) = t) ≤ M := by
  subst d₂; subst y
  obtain rfl := eq_of_heq hr
  exact hm

/-- The per-tile bound on one physical placed pack, including the additive unit. -/
def RecordsWithin {D d : ℕ} {P I : Type} [Fintype P] [Fintype I] {bits : P → ℕ} {R : Type*}
    (p : PlacedPack D P bits R I d) (data : RecordData p.pack.layout) (ex : Bool) (cap : ℕ) : Prop :=
  ∀ t, 1+localRecords p.pack.layout ex data.prior data.payload (fun v => productAddress d (p.site v) = t) ≤ cap

namespace InitialSites

variable {D d : ℕ} {P I : Type} [Fintype I] {R : Type*} [CommSemiring R] {bits : P → ℕ}
  {p : PlacedPack D P bits R I d} {L δ : ℝ} {hδ : 0 < δ}

/-- Subdivision retains the original vertex records and places zero extra records on each new equality box. -/
def installedData (s : InitialSites p L hδ) (data : RecordData s.pack.layout) : RecordData p.pack.layout :=
  cast (congrArg (fun z : PlacedPack D P bits R I d => RecordData z.pack.layout) s.realizes.symm)
    ⟨Sum.elim data.prior (fun _ => 0),Sum.elim data.payload (fun _ => 0)⟩

/-- Every retained input record remains controlled after the actual site subdivision. -/
theorem installedData_within [Fintype P] (s : InitialSites p L hδ) (data : RecordData s.pack.layout) (ex : Bool)
    (M : ℕ) (hM : ∀ t, localRecords s.pack.layout ex data.prior data.payload
      (fun v => reduceMove d (s.routes.origin v) = t) ≤ M) :
    RecordsWithin p (s.installedData data) ex
      ((1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L δ)))*(1+M)) := by
  rcases s with ⟨input,r,rfl⟩
  exact (r.initial_tensor_records (h := δ) data.prior data.payload).2 ex M hM

end InitialSites

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] [Fintype P] {bits : P → ℕ}
  {states : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
  {view : ∀ j, states j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}
  {e : PaidIdentity K D m} (F : Program (B := B) e view)

/-- The full record-bound induction, with the actual additive input unit, uniform over every
depth and every physical profile history above the specified original tuple. -/
theorem record_tree {L δ : ℝ} {hδ : 0 < δ} (flat : Fin (k^b) → states 0)
    (sites : ∀ i, InitialSites (view 0 (flat i)) L hδ)
    (input : ∀ i, RecordData (sites i).pack.layout)
    (data : ∀ j (z : (F.system.layer j).Name), RecordData (F.executed j z).pack.layout)
    (initial : ∀ i, data 0 (flat i) = (sites i).installedData (input i))
    (ex : Bool) (M : ℕ) (hM : ∀ i t, localRecords (sites i).pack.layout ex (input i).prior (input i).payload
      (fun v => reduceMove (depth 0) ((sites i).routes.origin v) = t) ≤ M)
    (C : Fin b → ℕ)
    (step : ∀ (j : Fin b) (z : (F.system.layer (j.val+1)).Name) (T : ℕ),
      (∀ i, RecordsWithin (F.executed j.val (z.1 i)) (data j.val (z.1 i)) ex T) →
      RecordsWithin (F.executed (j.val+1) z) (data (j.val+1) z) ex (C j*T)) :
    let A := 1+∑ i, C i
    let init := (1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L δ)))*(1+M)
    ∀ j ≤ b, ∀ z : (F.system.layer j).Name, F.system.fromInputs (fun a => a ∈ Set.range flat) j z →
      RecordsWithin (F.executed j z) (data j z) ex (A^j*init) := by
  intro A init j
  induction j with
  | zero =>
    intro _ z hz
    obtain ⟨i,rfl⟩ := hz
    rw [initial i,pow_zero,one_mul]
    exact (sites i).installedData_within (input i) ex M (hM i)
  | succ j ih =>
    intro hj z hz t
    let i : Fin b := ⟨j,by omega⟩
    have cap := step i z (A^j*init) (fun u => ih (by omega) (z.1 u) (hz u)) t
    have hci : C i ≤ A := (single_le_sum (f := C) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (Nat.le_add_left _ _)
    exact cap.trans ((Nat.mul_le_mul_right (A^j*init) hci).trans_eq (by ring))

omit [NeZero D] [Field K] in
/-- The same physical output, flattened to ordinary row-major free ports, satisfies the
per-tile bound after the final motion. This estimate works for every public or expanded
record field carried by the terminal tree. -/
theorem flat_output_record_bound {l d : ℕ} {L A Cout : ℝ} {H T : ℕ}
    (p : PlacedPack D (Port k P b) (width bits k b) K I l)
    (out : SiteOutput p d L A Cout H) (data : RecordData p.pack.layout) (ex : Bool)
    (hT : 0 < T) (cap : RecordsWithin p data ex T) :
    ∀ t, 1+localRecords (flattenPack b p.pack).layout ex data.prior data.payload
      (fun v => reduceMove d (out.routes.flatten.origin v) = t) ≤ (1+H)*T := by
  intro t
  have hflat := SiteRoutes.flatten_records p.pack ex data.prior data.payload
    (fun v => reduceMove d (out.routes.origin v) = t)
  have hb := out.records_le ex data.prior data.payload T (fun u => (Nat.le_add_left _ _).trans (cap u)) t
  calc
    _ = 1+localRecords p.pack.layout ex data.prior data.payload
        (fun v => reduceMove d (out.routes.origin v) = t) := by
      convert! congrArg (1+·) hflat using 1
    _ ≤ (1+H)*T := (Nat.add_le_add (show 1 ≤ T from hT) hb).trans_eq (by ring)

/-- The fixed factor for the entire site-to-site tree, for either mode of counting. -/
noncomputable def epochRecordFactor (I : Type) [Fintype I] (L δ : ℝ) {b : ℕ} (C : Fin b → ℕ) (H : ℕ) :=
  (1+H)*(1+∑ i, C i)^b*(1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L δ)))

/-- A single factor bounds the actual intermediate records and the actual records of every
flattened terminal site pack. It is independent of the original record cap and of the
input leaf tuple. -/
theorem epoch_record_bounds {d : ℕ} {L δ A Cout : ℝ} {H : ℕ} {hδ : 0 < δ} (flat : Fin (k^b) → states 0)
    (sites : ∀ i, InitialSites (view 0 (flat i)) L hδ)
    (input : ∀ i, RecordData (sites i).pack.layout)
    (data : ∀ j (z : (F.system.layer j).Name), RecordData (F.executed j z).pack.layout)
    (initial : ∀ i, data 0 (flat i) = (sites i).installedData (input i))
    (ex : Bool) (M : ℕ) (hM : ∀ i t, localRecords (sites i).pack.layout ex (input i).prior (input i).payload
      (fun v => reduceMove (depth 0) ((sites i).routes.origin v) = t) ≤ M)
    (C : Fin b → ℕ)
    (step : ∀ (j : Fin b) (z : (F.system.layer (j.val+1)).Name) (T : ℕ),
      (∀ i, RecordsWithin (F.executed j.val (z.1 i)) (data j.val (z.1 i)) ex T) →
      RecordsWithin (F.executed (j.val+1) z) (data (j.val+1) z) ex (C j*T))
    (out : ∀ i : F.Hist flat, SiteOutput (F.terminal flat i) d L A Cout H) :
    (∀ j ≤ b, ∀ z : (F.system.layer j).Name, F.system.fromInputs (fun a => a ∈ Set.range flat) j z →
      RecordsWithin (F.executed j z) (data j z) ex (epochRecordFactor I L δ C H*(1+M))) ∧
    ∀ i : F.Hist flat,
      let z := (F.system.histories b le_rfl (leavesEquiv k (states 0) b flat)).term i
      let r := data b z
      ∀ t, 1+localRecords (flattenPack b (F.terminal flat i).pack).layout ex r.prior r.payload
        (fun v => reduceMove d ((out i).routes.flatten.origin v) = t) ≤ epochRecordFactor I L δ C H*(1+M) := by
  let S := 1+∑ i, C i
  let init := (1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L δ)))*(1+M)
  have hall := record_tree F flat sites input data initial ex M hM C step
  have hS : 0 < S := Nat.add_pos_left (by decide) _
  constructor
  · intro j hj z hz t
    apply (hall j hj z hz t).trans
    calc
      S^j*init ≤ S^b*init := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hS hj)
      _ ≤ (1+H)*(S^b*init) := Nat.le_mul_of_pos_left _ (by omega)
      _ = _ := by unfold epochRecordFactor; dsimp only [S,init]; ring
  · intro i z r t
    have hz := F.system.fromInputs_histories (fun a => a ∈ Set.range flat) b le_rfl
      (leavesEquiv k (states 0) b flat) (allLeaves_of_flat _ b flat (fun j => ⟨j,rfl⟩)) i
    have hb := hall b le_rfl z hz
    have hT : 0 < S^b*init := Nat.mul_pos (pow_pos hS _) (by dsimp [init]; positivity)
    exact (flat_output_record_bound (F.terminal flat i) (out i) r ex hT hb t).trans_eq
      (by unfold epochRecordFactor; dsimp only [S,init]; ring)

end Epoch.Round

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenSiteExecution
section
/-!
# The execution underlying the physical site epoch

Keep the actual adaptive program, its measured steps and local record
bounds, the tensor-preserving input subdivisions, and the rounded terminal
histograms together. A single program at a given depth and external port
list acts on every possible tuple of input networks and site placements.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Cover Epoch Epoch.Round Adaptive Packing Catalog Filter
open scoped Classical Topology BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m b k : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ}

/-- The actual flat summands and site routes returned by a whole epoch on the
specified family of arbitrary valued input packs. -/
structure SiteExpansion {I P : Type} [Fintype I] {bits : P → ℕ} {k b inputDepth outputDepth : ℕ}
    (hk : 0 < k) (input : Fin (k^b) → Pack D P bits K) {L : ℝ}
    (route : ∀ i, SiteRoutes (input i) I inputDepth L) (weight E : ℝ) where
  /-- Number of attained complete joint histograms. -/
  terms : ℕ
  /-- The physical site packs indexed by the attained histograms. -/
  pack : Fin terms → Pack D (Fin (k^b) × P) (fun z => bits z.2) K
  /-- The actual surviving site moves at the lower level. -/
  routes : ∀ j, SiteRoutes (pack j) I outputDepth L
  /-- All entries of the original formal tensor are preserved. -/
  tensor : ∀ x, (parallelPacks input).tensor x = ∑ j, (pack j).tensor x
  /-- The width and incidence of every individual returned network obey (6.1). -/
  bound : ∀ j, (routes j).potential weight / (k:ℝ)^b ≤
    maximumLeaf (b := b) hk id (fun i => (route i).potential weight)/2 +
      E * Fintype.card (I → Deck (inputDepth+1))

/-- The physically selected program for this cover level and external slot list.
It is fixed before the tuple of input circuits and their field entries. -/
structure SiteMachine (path : StagePath b e (Cube D) h H ν) (C : Fin b → ℕ)
    (last high : ℕ) (hk : 0 < k) (P : Type) (bits : P → ℕ) where
  /-- Actual public histogram tree with the prepared site predicate at every node. -/
  F : Program (B := fun i => (path.pattern i).Bin) e (fun j (p : path.State P bits k last high j) => p.val)
  /-- Each chosen physical motion has its geometric and variance measurements. -/
  measured : ∀ i c, Nonempty (PlacedStep.Measurements (F.step i c) hk H ν
    (path.pattern i).meanFactor (path.pattern i).motionFactor)
  /-- The record factor applies to this same motion and all its actual profile outputs. -/
  records : ∀ i c, (F.step i c).RecordFactor e (C i)
  /-- A stored output is literally the sewn network on the selected branch. -/
  stored : ∀ i c q, (F.advance i c q).val = (F.step i c).result e q

variable {path : StagePath b e (Cube D) h H ν} {C : Fin b → ℕ} {last high : ℕ} {hk : 0 < k}
variable (machine : SiteMachine path C last high hk P bits)

/-- One actual input tuple, its equality subdivision, every true joint histogram,
and the final physical site move on that histogram. -/
structure SiteExecution [Fintype P] {low : ℕ} {L : ℝ}
    (hh : 0 < h) (input : Fin (k^b) → Pack D P bits K) (route : ∀ i, SiteRoutes (input i) (Cube D) high L)
    (weight E A Cout : ℝ) (cap : ℕ) where
  /-- The actual leaf states installed on the recursively nested external labels. -/
  flat : Fin (k^b) → path.State P bits k last high 0
  /-- Each stored leaf is the true geodesic equality subdivision of this routed network. -/
  initialSites : ∀ i, InitialSites (flat i).val L hh
  /-- Underlying algebraic input networks match the given tuple entry by entry. -/
  originalPack : ∀ i, (initialSites i).pack = input i
  /-- Reindexing the depth of the given sites preserves even their actual integral routing data. -/
  originalRoutes : ∀ i, HEq (initialSites i).routes (route i)
  /-- The selected site motion on each true terminal histogram before flattening. -/
  out : ∀ i : machine.F.Hist flat, SiteOutput (machine.F.terminal flat i) low L A Cout cap
  /-- Equation (6.1) for these very motions and terminal branches. -/
  bound : ∀ i, (out i).routes.potential weight / (k:ℝ)^b ≤
    maximumLeaf hk id (fun j => (route j).potential weight)/2 + E*Fintype.card (Cube D → Deck (high+1))
  /-- Equality on the original external port tuple, for the same histograms. -/
  tensor : ∀ x, (parallelPacks input).tensor x =
    ∑ i : machine.F.Hist flat, (flattenPack b (machine.F.terminal flat i).pack).tensor x

namespace SiteExecution

variable [Fintype P] {low : ℕ} {L weight E A Cout : ℝ} {cap : ℕ} {hh : 0 < h}
variable {input : Fin (k^b) → Pack D P bits K} {route : ∀ i, SiteRoutes (input i) (Cube D) high L}
variable {machine} (run : SiteExecution (low := low) machine hh input route weight E A Cout cap)

/-- Row-major finite enumeration of the actual adaptive histograms. -/
noncomputable def enum := (Fintype.equivFin (machine.F.Hist run.flat)).symm

/-- Forget the internal profiles while retaining the exact flat output packs and routes. -/
noncomputable def expansion : SiteExpansion (outputDepth := low) hk input route weight E where
  terms := Fintype.card (machine.F.Hist run.flat)
  pack j := flattenPack b (machine.F.terminal run.flat (run.enum j)).pack
  routes j := (run.out (run.enum j)).routes.flatten
  tensor x := (run.tensor x).trans (run.enum.sum_comp (fun i => (flattenPack b (machine.F.terminal run.flat i).pack).tensor x)).symm
  bound j := run.bound (run.enum j)

end SiteExecution

end Shortening

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochRoundTrackedRecords
section
/-!
# Installing actual records at every chosen histogram

Carry each box's inherited descriptor history and extra payload as part of
the physical state. Distinct occurrences of the same starting tensor may
carry different input records. The choice of physical step ignores these
extra fields and keeps the same measurement and record factor. Its successor
uses exactly the sewn record maps of that selected histogram.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch.Round

open BorderVNP.Shortening BorderVNP.Shortening.Adaptive BorderVNP.Cover BorderVNP.Crossing Finset
open scoped Classical

attribute [local instance] portFintype

variable {I P : Type} [Fintype I] {D d : ℕ} {K : Type*} {bits : P → ℕ}

/-- Transfer record fields when the physical pack is stored with an equal representation. -/
def transferData {p y : PlacedPack D P bits K I d} (h : p = y) (data : RecordData p.pack.layout) :
    RecordData y.pack.layout := h ▸ data

/-- A relabelling by pack equality preserves every record-cap test. -/
theorem recordsWithin_transfer [Fintype P] {p y : PlacedPack D P bits K I d} (h : p = y)
    (data : RecordData p.pack.layout) (ex : Bool) (T : ℕ) :
    RecordsWithin y (transferData h data) ex T ↔ RecordsWithin p data ex T := by cases h; rfl

end Epoch.Round

namespace Shortening.Adaptive.Program

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch BorderVNP.Epoch.Round Finset
open scoped Classical

attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] [Fintype P] {bits : P → ℕ}
  {states : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
  {view : ∀ j, states j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}
  {e : PaidIdentity K D m} (F : Program (B := B) e view)

/-- Literal storage of the computed physical result by the stage path. -/
def Direct : Prop := ∀ i c q, view (i.val+1) (F.advance i c q) = (F.step i c).result e q

/-- Refine each physical state by its actual retained public and expanded fields. -/
abbrev Tracked (view : ∀ j, states j → PlacedPack D (Port k P j) (width bits k j) K I (depth j))
    (j : ℕ) := Σ a : states j, RecordData (view j a).pack.layout

/-- The geometric view of a record-carrying state. -/
def trackedView (view : ∀ j, states j → PlacedPack D (Port k P j) (width bits k j) K I (depth j))
    (j : ℕ) (z : Tracked view j) := view j z.1

/-- For each chosen histogram, the new records are exactly the sewn prior and payload maps. -/
noncomputable def sewData (i : Fin b) (c : Fin k → Tracked view i.val) (q : (F.step i (fun j => (c j).1)).Index e) :
    RecordData ((F.step i (fun j => (c j).1)).result e q).pack.layout where
  prior := (F.step i (fun j => (c j).1)).resultPrior e q (fun j => (c j).2.prior)
  payload := (F.step i (fun j => (c j).1)).resultPayload e q (fun j => (c j).2.payload)

set_option maxHeartbeats 2000000 in
/-- The program that executes the very same measured steps and installs their sewn records. -/
noncomputable def withRecords (direct : F.Direct) : Program (B := B) e (trackedView view) where
  step i c := F.step i (fun j => (c j).1)
  advance i c q := ⟨F.advance i (fun j => (c j).1) q,
    transferData (direct i (fun j => (c j).1) q).symm (F.sewData i c q)⟩
  tensor i c q x := F.tensor i (fun j => (c j).1) q x
  length i c q := F.length i (fun j => (c j).1) q
  concentration i c q := F.concentration i (fun j => (c j).1) q

omit [Fintype P] in
/-- The additional data have no effect on the stored physical layout or local tensor. -/
theorem withRecords_direct (direct : F.Direct) : (F.withRecords direct).Direct :=
  fun i c q => direct i (fun j => (c j).1) q

/-- The actual record fields on the executed network at each reached history. -/
noncomputable def historyRecords (direct : F.Direct) (j : ℕ) (z : ((F.withRecords direct).system.layer j).Name) :
    RecordData ((F.withRecords direct).executed j z).pack.layout :=
  transferData ((F.withRecords direct).executed_eq_state (F.withRecords_direct direct) j z).symm
    (((F.withRecords direct).system.layer j).state z).2

set_option maxHeartbeats 2000000 in
/-- Each certified physical step gives the exact induction step on the installed records.
This applies to every initial record assignment and to both counting modes. -/
theorem historyRecords_step (direct : F.Direct) (hk : 0 < k) (C : Fin b → ℕ)
    (cert : ∀ i c, (F.step i c).RecordFactor e (C i)) (ex : Bool) (i : Fin b)
    (z : ((F.withRecords direct).system.layer (i.val+1)).Name) (T : ℕ)
    (hT : ∀ j, RecordsWithin ((F.withRecords direct).executed i.val (z.1 j))
      (F.historyRecords direct i.val (z.1 j)) ex T) :
    RecordsWithin ((F.withRecords direct).executed (i.val+1) z)
      (F.historyRecords direct (i.val+1) z) ex (C i*k*T) := by
  let G := F.withRecords direct
  let c (j : Fin k) := (G.system.layer i.val).state (z.1 j)
  let q : (F.step i (fun j => (c j).1)).Index e := z.2.2
  have hchild (j : Fin k) : RecordsWithin (view i.val (c j).1) (c j).2 ex T :=
    (recordsWithin_transfer _ _ _ _).mp (hT j)
  have hpos : 0 < T := (Nat.add_pos_left (by decide : 0 < 1) _).trans_le (hchild ⟨0,hk⟩ 1)
  have cap := cert i (fun j => (c j).1) q ex (fun j => (c j).2.prior) (fun j => (c j).2.payload) (T-1)
    (fun j t => by
      have ht := hchild j t
      have he : localRecords (view i.val (c j).1).pack.layout ex (c j).2.prior (c j).2.payload
          (fun v => productAddress (depth i.val) ((view i.val (c j).1).site v) = t) ≤ T-1 := by omega
      convert! he using 1)
  rw [show 1+(T-1) = T by omega] at cap
  apply (recordsWithin_transfer _ _ _ _).mpr
  change RecordsWithin (view (i.val+1) (F.advance i (fun j => (c j).1) q))
    (transferData (direct i (fun j => (c j).1) q).symm (F.sewData i c q)) ex _
  apply (recordsWithin_transfer _ _ _ _).mpr
  intro t
  have ht := cap t
  unfold PlacedStep.resultLocalRecords at ht
  dsimp only [sewData]
  let output := (F.step i (fun j => (c j).1)).result e q
  let counts (f : Fintype (Fin k × Port k P i.val)) := 1+@localRecords D _ f _ output.pack.layout ex
    (F.sewData i c q).prior (F.sewData i c q).payload (fun v => productTileName _ (output.site v) = t)
  have same := congrArg counts (Subsingleton.elim (portFintype (k := k) (P := P) (b := i.val+1))
    (instFintypeProd (Fin k) (Port k P i.val)))
  exact same.le.trans ht

end Shortening.Adaptive.Program

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenTotalPayload
section
/-! # Total scalar payload from the measured local record counts -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Finset
open scoped BigOperators Classical

variable {D : ℕ} {P T : Type*} [Fintype P] [Fintype T] {bits : P → ℕ}
    {N : Network D P bits}

/-- Each box's scalar payload is charged by the expanded records in its
actual host tile. The sum over the physical sites is at most the number of
tiles times the measured per-tile record ceiling. -/
theorem payload_sum_le_tiles (prior payload : N.Site → ℕ) (address : N.Site → T) (cap : ℕ)
    (measured : ∀ t, localRecords N true prior payload (fun v => address v = t) ≤ cap) :
    ∑ v, payload v ≤ Fintype.card T * cap := by
  classical
  have tile (t : T) : (∑ v : {v : N.Site // address v = t}, payload v.val) ≤ cap := by
    have boxes : testedWidth payload (fun v => address v = t) ≤
        testedWidth (fun v => boxCost true (prior v) (payload v)) (fun v => address v = t) := by
      unfold testedWidth
      apply Finset.sum_le_sum
      intro v _
      split
      · simp [boxCost, recordCost]
        omega
      · simp
    have loc := measured t
    unfold localRecords at loc
    have ht : testedWidth payload (fun v => address v = t) ≤ cap := by omega
    unfold testedWidth at ht
    rw [←Finset.sum_filter] at ht
    have eq := Finset.sum_subtype (F := inferInstance) (p := fun v : N.Site => address v = t)
      (Finset.univ.filter (fun v => address v = t)) (fun v => by simp) payload
    exact eq ▸ ht
  rw [←Fintype.sum_fiberwise address payload]
  calc
    _ ≤ ∑ _ : T, cap := Finset.sum_le_sum fun t _ => tile t
    _ = _ := by simp

end Shortening

end BorderVNP
end Computability
end OAI
end
end
end
