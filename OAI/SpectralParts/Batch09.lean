module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
-- Source sections preserved. Import the prerequisites for this group once.
public import OAI.SpectralParts.Batch08
public import OAI.SpectralParts.Batch05
public import OAI.SpectralParts.Batch06
public import OAI.SpectralParts.Batch01
public import Mathlib.Data.Nat.Log
public import OAI.SpectralParts.Batch02
public import OAI.SpectralParts.Batch07
public import Mathlib.Algebra.Algebra.ZMod

@[expose] public section

-- PART OAI.SpectralParts.P33
section


-- MODULE OAI.Fused.B0318
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.CurvatureBlowup.Blowup
section
/-!
# Infinitesimal rays of a Busemann convex space

The rescalings at the common source of finitely many segments all use the
same ultrafilter. On the resulting rays the equal-parameter distances are
linear, with slopes given by the infima of the original distance ratios.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace CurvatureBlowup

open HyperbolicObstruction Filter Topology Set

variable {X : Type*} [MetricSpace X]

/-- The original scale corresponding to magnification by `n + 1`. -/
def scale (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

abbrev ultrafilter := Ultrafilter.of (atTop : Filter ℕ)
abbrev Space (o : X) := Book.Blowup ultrafilter scale_pos o
abbrev Section (o : X) := Book.BlowupSection ultrafilter scale_pos o

private theorem tendsto_parameter (r : ℝ) :
    Tendsto (fun n : ℕ ↦ r / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  simpa only [mul_zero, mul_one_div] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul r

private theorem eventually_parameter {r : ℝ} (hr : 0 ≤ r) :
    ∀ᶠ n : ℕ in atTop, r / ((n : ℝ) + 1) ∈ Icc 0 1 := by
  filter_upwards [(tendsto_parameter r).eventually_lt_const zero_lt_one] with n hn
  exact ⟨div_nonneg hr (by positivity), hn.le⟩

def sectionOf {o x : X} {a : ℝ → X} (ha : IsSegment a o x) (r : ℝ) : Section o where
  val n := ⟨if r / ((n : ℝ) + 1) ∈ Icc (0 : ℝ) 1 then a (r / ((n : ℝ) + 1)) else o⟩
  bound := by
    refine ⟨max 0 r * dist o x, fun n ↦ ?_⟩
    rw [MetricScale.dist_eq]
    dsimp only
    split_ifs with hn
    · rw [ha.dist_from_source hn, scale, inv_inv, ← mul_assoc,
        mul_div_cancel₀ _ (by positivity : (n : ℝ) + 1 ≠ 0)]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
    · simp [mul_nonneg (le_max_left 0 r) dist_nonneg]

/-- The ray obtained by evaluating a segment at `r / (n+1)`. -/
def ray {o x : X} {a : ℝ → X} (ha : IsSegment a o x) (r : ℝ) : Space o :=
  MetricLimit.point (sectionOf ha r)

private theorem tendsto_dist {o x y : X} {a b : ℝ → X}
    (ha : IsSegment a o x) (hb : IsSegment b o y) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * dist (a (r / ((n : ℝ) + 1))) (b (t / ((n : ℝ) + 1))))
      (ultrafilter : Filter ℕ) (𝓝 (dist (ray ha r) (ray hb t))) := by
  apply (MetricLimit.tendsto_point_dist (sectionOf ha r) (sectionOf hb t)).congr'
  apply Filter.Eventually.filter_mono (Ultrafilter.of_le _)
  filter_upwards [eventually_parameter hr, eventually_parameter ht] with n hn hm
  change (scale n)⁻¹ * dist _ _ = _
  simp only [sectionOf, ite_eq_left hn, ite_eq_left hm, scale, inv_inv]

/-- All the rays based at one point have the same origin. -/
theorem ray_zero {o x y : X} {a b : ℝ → X} (ha : IsSegment a o x) (hb : IsSegment b o y) :
    ray ha 0 = ray hb 0 := by
  apply dist_eq_zero.mp
  apply tendsto_nhds_unique (tendsto_dist ha hb le_rfl le_rfl)
  simp only [zero_div, ha.1, hb.1, dist_self, mul_zero]
  exact tendsto_const_nhds

/-- The original segment speed is the constant speed of its limiting ray. -/
theorem dist_same {o x : X} {a : ℝ → X} (ha : IsSegment a o x) {r t : ℝ}
    (hr : 0 ≤ r) (ht : 0 ≤ t) :
    dist (ray ha r) (ray ha t) = |r - t| * dist o x := by
  apply tendsto_nhds_unique (tendsto_dist ha ha hr ht)
  apply tendsto_const_nhds.congr'
  apply Filter.Eventually.filter_mono (Ultrafilter.of_le _)
  filter_upwards [eventually_parameter hr, eventually_parameter ht] with n hn hm
  rw [ha.2.2 _ hn _ hm, ← sub_div, abs_div, abs_of_pos (by positivity : 0 < (n : ℝ) + 1),
    ← mul_assoc, mul_div_cancel₀ _ (by positivity : (n : ℝ) + 1 ≠ 0)]

/-- Equal-time separation laws on original segments persist on the full rays,
including the law for the two opposite halves of a segment. -/
theorem dist_opposite {o x y : X} {a b : ℝ → X}
    (ha : IsSegment a o x) (hb : IsSegment b o y) {c : ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, dist (a s) (b s) = s * c) {r : ℝ} (hr : 0 ≤ r) :
    dist (ray ha r) (ray hb r) = r * c := by
  apply tendsto_nhds_unique (tendsto_dist ha hb hr hr)
  apply tendsto_const_nhds.congr'
  apply Filter.Eventually.filter_mono (Ultrafilter.of_le _)
  filter_upwards [eventually_parameter hr] with n hn
  rw [h _ hn, ← mul_assoc, mul_div_cancel₀ _ (by positivity : (n : ℝ) + 1 ≠ 0)]

private theorem ratio_mono {o x y : X} {a b : ℝ → X} (hB : RadialBusemann X)
    (ha : IsSegment a o x) (hb : IsSegment b o y) :
    MonotoneOn (fun s ↦ dist (a s) (b s) / s) (Ioc (0 : ℝ) 1) := by
  intro s hs t ht hst
  have rest {u : X} {d : ℝ → X} (hd : IsSegment d o u) :
      IsSegment (fun v ↦ d (v*t)) o (d t) := by
    simpa only [mul_zero, zero_add, hd.1] using
      hd.reparam (by norm_num : (0 : ℝ) ∈ Icc 0 1) ⟨ht.1.le, ht.2⟩
  have h := hB o (a t) (b t) _ _ (rest ha) (rest hb) (s / t)
    ⟨div_nonneg hs.1.le ht.1.le, (div_le_one ht.1).mpr hst⟩
  simp only [div_mul_cancel₀ _ ht.1.ne'] at h
  apply (div_le_div_iff₀ hs.1 ht.1).mpr
  calc
    _ ≤ (s / t * dist (a t) (b t)) * t := mul_le_mul_of_nonneg_right h ht.1.le
    _ = _ := by field_simp [ht.1.ne']

/-- The infinitesimal separation slope is bounded by every positive-time
quotient of the original segments. -/
theorem dist_pair {o x y : X} {a b : ℝ → X} (hB : RadialBusemann X)
    (ha : IsSegment a o x) (hb : IsSegment b o y) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ dist x y ∧
      (∀ s ∈ Ioc (0 : ℝ) 1, c ≤ dist (a s) (b s) / s) ∧
      ∀ r : ℝ, 0 ≤ r → dist (ray ha r) (ray hb r) = r * c := by
  let f (s : ℝ) := dist (a s) (b s) / s
  let S := f '' Ioc (0 : ℝ) 1
  have h1 : (1 : ℝ) ∈ Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  have hmem {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) : f s ∈ S := mem_image_of_mem f hs
  have hne : S.Nonempty := ⟨_, hmem h1⟩
  have hlow : 0 ∈ lowerBounds S := by
    rintro _ ⟨s, hs, rfl⟩
    exact div_nonneg dist_nonneg hs.1.le
  have hinf {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) : sInf S ≤ f s :=
    csInf_le ⟨0, hlow⟩ (hmem hs)
  refine ⟨sInf S, le_csInf hne hlow, ?_, fun _ hs ↦ hinf hs, ?_⟩
  · simpa only [f, ha.2.1, hb.2.1, div_one] using hinf h1
  intro r hr
  rcases hr.eq_or_lt with rfl | hr
  · simp [ray_zero ha hb]
  have hp (n : ℕ) : 0 < r / ((n : ℝ) + 1) := div_pos hr (by positivity)
  have hev : ∀ᶠ n : ℕ in atTop, r / ((n : ℝ) + 1) ∈ Ioc (0 : ℝ) 1 := by
    filter_upwards [eventually_parameter hr.le] with n hn
    exact ⟨hp n, hn.2⟩
  have hf : Tendsto (fun n : ℕ ↦ f (r / ((n : ℝ) + 1))) atTop (𝓝 (sInf S)) := by
    apply tendsto_order.mpr
    constructor
    · intro l hl
      exact hev.mono (fun n hn ↦ hl.trans_le (hinf hn))
    · intro u hu
      obtain ⟨_, ⟨s, hs, rfl⟩, hsu⟩ := exists_lt_of_csInf_lt hne hu
      filter_upwards [hev, (tendsto_parameter r).eventually_lt_const hs.1] with n hn hns
      exact ((ratio_mono hB ha hb) hn hs hns.le).trans_lt hsu
  apply tendsto_nhds_unique (tendsto_dist ha hb hr.le hr.le)
  apply ((hf.const_mul r).mono_left (Ultrafilter.of_le _)).congr
  intro n
  dsimp [f]
  field_simp
end CurvatureBlowup

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.CurvatureBlowup.BlowupGeodesic
section
/-!
# Geodesics in the space of limiting rays

Coordinate segments between bounded representatives give constant-speed
segments between arbitrary points of the pointed metric ultralimit.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace CurvatureBlowup

open HyperbolicObstruction MetricLimit Filter Topology Set

variable {X : Type*} [MetricSpace X]

private theorem scaled_isGeodesic (g : IsGeodesic X) {r : ℝ} (hr : 0 < r) :
    IsGeodesic (MetricScale.Space r hr X) := by
  intro x y
  obtain ⟨γ, hγ⟩ := g x.val y.val
  refine ⟨fun t ↦ ⟨γ t⟩, MetricScale.Space.ext hγ.1, MetricScale.Space.ext hγ.2.1, ?_⟩
  intro s hs t ht
  change r * dist (γ s) (γ t) = |s - t| * (r * dist x.val y.val)
  rw [hγ.2.2 _ hs _ ht]
  ring

private theorem limit_isGeodesic {Z : ℕ → Type*} [∀ n, MetricSpace (Z n)]
    {o : ∀ n, Z n} {ω : Ultrafilter ℕ} (g : ∀ n, IsGeodesic (Z n)) :
    IsGeodesic (MetricLimit.Space (U := ω) (X := Z) (o := o)) := by
  intro x y
  obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk x
  obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk y
  choose γ hγ using fun n ↦ g n (x.val n) (y.val n)
  let sec (t : ℝ) : Bounded ω Z o := if ht : t ∈ Icc (0 : ℝ) 1 then
    ⟨fun n ↦ γ n t, by
      obtain ⟨R, hR⟩ := x.bound
      obtain ⟨S, hS⟩ := bounded_dist x y
      refine ⟨R + S, fun n ↦ (dist_triangle _ (x.val n) _).trans ?_⟩
      rw [(hγ n).dist_from_source ht]
      exact add_le_add (hR n) ((mul_le_of_le_one_left dist_nonneg ht.2).trans (hS n).2)⟩
    else x
  have hsec {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (n : ℕ) : (sec t).val n = γ n t := by
    simp only [sec, dite_eq_left ht]
  refine ⟨fun t ↦ point (sec t), ?_, ?_, ?_⟩
  · apply congrArg SeparationQuotient.mk
    exact Bounded.ext (funext fun n ↦ (hsec (by norm_num) n).trans (hγ n).1)
  · apply congrArg SeparationQuotient.mk
    exact Bounded.ext (funext fun n ↦ (hsec (by norm_num) n).trans (hγ n).2.1)
  · intro s hs t ht
    apply tendsto_nhds_unique (tendsto_point_dist _ _)
    apply ((tendsto_point_dist x y).const_mul |s-t|).congr
    intro n
    simp only [hsec hs, hsec ht, (hγ n).2.2 s hs t ht]

/-- The common ambient space of all limiting rays is geodesic. -/
theorem isGeodesic (g : IsGeodesic X) (o : X) : IsGeodesic (Space o) :=
  limit_isGeodesic (fun n ↦ scaled_isGeodesic g (inv_pos.mpr (scale_pos n)))

end CurvatureBlowup

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMapRelabel
section
/-! # Relabelling a rooted spherical map

Bijections of the vertex and edge names transport the whole map, including
the rotations induced by its ordered ports. In particular any finite spherical
map on arbitrary types has a representative in the finite sum.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace PortGraph

variable {V E W D : Type*}

/-- Restrict bijective vertex and edge names to the ports incident to a vertex. -/
def incidentEquiv {G : PortGraph V E} {H : PortGraph W D} (a : V ≃ W) (b : E ≃ D)
    (inc : ∀ e t, a (G.vertex e t) = H.vertex (b e) t) (v : V) :
    G.Port v ≃ H.Port (a v) where
  toFun p := ⟨(b p.val.1, p.val.2), (inc _ _).symm.trans (congrArg a p.property)⟩
  invFun p := ⟨(b.symm p.val.1, p.val.2), a.injective (by simpa only [inc, b.apply_symm_apply] using p.property)⟩
  left_inv p := Subtype.ext (Prod.ext (b.symm_apply_apply _) rfl)
  right_inv p := Subtype.ext (Prod.ext (b.apply_symm_apply _) rfl)

namespace RootedMap

variable [Fintype V] [Fintype E] [DecidableEq V]
variable [Fintype W] [Fintype D] [DecidableEq W]

omit [Fintype W] in
theorem slot_val_eq {G : PortGraph W D} (n : G.Numbering) {v w : W}
      (p : G.Port v) (q : G.Port w) (h : p.val = q.val) : (n v p).val = (n w q).val := by
    rcases p with ⟨p,rfl⟩
    rcases q with ⟨q,rfl⟩
    change p = q at h
    subst q
    rfl

namespace Iso

variable {M : RootedMap V E} {H : RootedMap W D} (f : M.Iso H)

abbrev portEquiv (v : V) : M.graph.Port v ≃ H.graph.Port (f.vertex v) :=
  incidentEquiv f.vertex f.edge f.incidence v

/-- A corresponding port retains its number. -/
theorem map_num (v : V) (p : M.graph.Port v) :
    (M.num v p).val = (H.num _ (f.portEquiv v p)).val := by
  rcases p with ⟨⟨e,t⟩,rfl⟩
  calc
    _ = H.portNumber (f.edge e) t := f.number e t
    _ = _ := slot_val_eq H.num ⟨_,rfl⟩ (f.portEquiv _ ⟨(e,t),rfl⟩) rfl
/-- The edge-name bijection commutes with cyclic successor on ports. -/
theorem turn (p : E × Bool) :
    (f.edge.prodCongr (Equiv.refl Bool)) (M.num.turn p) =
      H.num.turn ((f.edge.prodCongr (Equiv.refl Bool)) p) := by
  let v := M.graph.vertex p.1 p.2
  let q : M.graph.Port v := ⟨p,rfl⟩
  have hsucc : f.portEquiv v (M.num.successor v q) =
      H.num.successor _ (f.portEquiv v q) := by
    apply (H.num _).injective
    apply Fin.ext
    rw [← f.map_num, Numbering.successor, Numbering.successor]
    simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    exact rotate_eq (Fintype.card_congr (f.portEquiv v)) (f.map_num v q)
  have h := congrArg Subtype.val hsucc
  rw [M.num.turn_port q]
  exact h.trans (H.num.turn_port (f.portEquiv v q)).symm
where
  rotate_eq {n m : ℕ} (h : n = m) {i : Fin n} {j : Fin m} (hij : i.val = j.val) :
      (finRotate n i).val = (finRotate m j).val := by
    subst m
    rw [Fin.ext hij]

include f in
/-- An isomorphism intertwines both cross and turn, so it preserves genus. -/
theorem spherical_iff [DecidableEq E] [DecidableEq D] : M.Spherical ↔ H.Spherical := by
  apply HyperbolicObstruction.PictureSwitch.PictureMap.genusZero_equiv _ _
    (f.edge.prodCongr (Equiv.refl Bool))
  · intro p
    exact f.turn (cross p)
  · exact fun _ => rfl

end Iso

variable (M : RootedMap V E) (a : V ≃ W) (b : E ≃ D)

/-- Transport of the two endpoint functions along names. -/
def relabelGraph : PortGraph W D where
  tail d := a (M.graph.tail (b.symm d))
  head d := a (M.graph.head (b.symm d))

omit [Fintype W] [Fintype D] [DecidableEq W] in
theorem relabelGraph_vertex (d : D) (t : Bool) :
    (M.relabelGraph a b).vertex d t = a (M.graph.vertex (b.symm d) t) := by
  cases t <;> rfl

def originalPorts (w : W) : (M.relabelGraph a b).Port w ≃ M.graph.Port (a.symm w) :=
  incidentEquiv a.symm b.symm (by intro d t; rw [M.relabelGraph_vertex, a.symm_apply_apply]) w

/-- Give the relabelled ports their original consecutive numbers. -/
def relabel (M : RootedMap V E) (a : V ≃ W) (b : E ≃ D) : RootedMap W D where
  graph := M.relabelGraph a b
  root := a M.root
  num w := ((M.originalPorts a b w).trans (M.num _)).trans
    (finCongr (Fintype.card_congr (M.originalPorts a b w)).symm)
  degree w := (Fintype.card_congr (M.originalPorts a b w)).trans_le (M.degree _)
  connected w := by
    rw [← a.apply_symm_apply w]
    apply Relation.ReflTransGen.lift a _ _ _ (M.connected _)
    rintro x y ⟨e,t,rfl,rfl⟩
    exact ⟨b e,t,by simp [M.relabelGraph_vertex],by simp [M.relabelGraph_vertex]⟩

/-- Relabelling is a map isomorphism. -/
def relabelIso : M.Iso (M.relabel a b) where
  vertex := a
  edge := b
  incidence e t := by
    change _ = (M.relabelGraph a b).vertex _ _
    rw [M.relabelGraph_vertex, b.symm_apply_apply]
  root := rfl
  number e t := by
    change (M.num _ ⟨(e,t),rfl⟩).val =
      (M.num _ ((M.originalPorts a b _) ⟨(b e,t),rfl⟩)).val
    exact slot_val_eq M.num _ _ (Prod.ext (b.symm_apply_apply e).symm rfl)

/-- Every finite spherical map within the vertex cap has a named representative
in the quotient. The edge cap follows by counting the two ports of each wire. -/
def toRep [DecidableEq E] {N : ℕ} (hN : Fintype.card V ≤ N) (hs : M.Spherical) : MapRep N where
  vertexCount := ⟨_, Nat.lt_succ_of_le hN⟩
  edgeCount := ⟨_, Nat.lt_succ_of_le (PlanarCertSize.card_edges_le _ hN M.degree)⟩
  map := M.relabel (Fintype.equivFin V) (Fintype.equivFin E)
  spherical := (M.relabelIso _ _).spherical_iff.mp hs

/-- The presentation on integer names is isomorphic to the original map. -/
def toRepIso [DecidableEq E] {N : ℕ} (hN : Fintype.card V ≤ N) (hs : M.Spherical) :
    M.Iso (M.toRep hN hs).map := M.relabelIso _ _

/-- The isomorphism class of an arbitrary finite spherical map. -/
def toClass [DecidableEq E] {N : ℕ} (hN : Fintype.card V ≤ N) (hs : M.Spherical) : MapClass N :=
  Quotient.mk _ (M.toRep hN hs)

variable {M}
/-- Passing to the finite set of classes identifies precisely the isomorphic
maps, even when their vertex and edge types differ. -/
theorem toClass_eq_iff [DecidableEq E] [DecidableEq D] {H : RootedMap W D} {N : ℕ}
    (hM : Fintype.card V ≤ N) (sM : M.Spherical) (hH : Fintype.card W ≤ N) (sH : H.Spherical) :
    M.toClass hM sM = H.toClass hH sH ↔ Nonempty (M.Iso H) := by
  rw [toClass, toClass, MapClass.eq_iff_iso]
  constructor
  · rintro ⟨f⟩
    exact ⟨((M.toRepIso hM sM).trans f).trans (H.toRepIso hH sH).symm⟩
  · rintro ⟨f⟩
    exact ⟨((M.toRepIso hM sM).symm.trans f).trans (H.toRepIso hH sH)⟩

end RootedMap
end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.UniformDecorations.UniformDecorations
section
/-!
# Uniform local tables on numbered port graphs

A wire carries its tensor index and a header for each endpoint. Headers have
a fixed size independent of the graph. The local table sees only its root
flag and its ordered list of incident directions. The same collection of
tables therefore implements the decoration sum on every numbered map.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped BigOperators Classical
noncomputable section

namespace UniformDecorations

open PortGraph

abbrev Bits (w : ℕ) := Fin (2^w)
abbrev Tag := (θ : MapType) × Fin θ.degree.val
abbrev Address (w : ℕ) := (θ : MapType) × (Fin θ.degree.val → Bits w)
abbrev Tables (K : Type*) (w : ℕ) := (θ : MapType) → (Fin θ.degree.val → Bits w) → K

/-- A table can include a zero off the allowed range at each tensor port. -/
structure Spec (K : Type*) (s h : ℕ) where
  vertexOK : MapType → Bits h → Prop
  edgeOK : (Bits h × Tag) → (Bits h × Tag) → Prop
  tensor : (θ : MapType) → Bits h → (Fin θ.degree.val → Bits s) → K

/-- Type and port information occupies a fixed number of bits at each end. -/
@[irreducible] def tagWidth := Nat.clog 2 (Fintype.card Tag)

def width (s h : ℕ) := s + 2*h + 2*tagWidth

theorem card_mapType : Fintype.card MapType = 62 := by
  let e : MapType ≃ ((n : Fin 5) × Bool × (Fin n.val → Bool)) :=
    ⟨fun t => ⟨t.degree, t.root, t.direction⟩, fun ⟨n,r,f⟩ => ⟨n,r,f⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp [Fintype.card_prod, Fin.sum_univ_succ]

/-- The type and port identifiers need only eight bits per endpoint. -/
theorem tagWidth_eq : tagWidth = 8 := by
  let e : Tag ≃ ((n : Fin 5) × Bool × (Fin n.val → Bool) × Fin n.val) :=
    ⟨fun ⟨t,i⟩ => ⟨t.degree,t.root,t.direction,i⟩, fun ⟨n,r,f,i⟩ => ⟨⟨n,r,f⟩,i⟩,
      fun _ => rfl, fun _ => rfl⟩
  have hc : Fintype.card Tag = 196 := by
    rw [Fintype.card_congr e, Fintype.card_sigma]
    simp [Fintype.card_prod, Fin.sum_univ_succ]
  unfold tagWidth
  rw [hc]
  decide

theorem width_eq (s h : ℕ) : width s h = s + 2*h + 16 := by
  rw [width, tagWidth_eq]

abbrev Header (h : ℕ) := Bits h × Bits tagWidth

def encodeTag (t : Tag) : Bits tagWidth :=
  ((Fintype.equivFin Tag) t).castLE (by unfold tagWidth; exact Nat.le_pow_clog (by decide) _)

theorem encodeTag_injective : Function.Injective encodeTag := by
  intro t u ht
  apply (Fintype.equivFin Tag).injective
  exact Fin.castLE_injective _ ht

instance : Nonempty Tag := ⟨⟨⟨1, false, fun _ => false⟩, ⟨0, by decide⟩⟩⟩

def writeEnd {h : ℕ} (t : Bits h × Tag) : Header h := (t.1, encodeTag t.2)

def readEnd {h : ℕ} (x : Header h) : Bits h × Tag :=
  (x.1, Function.invFun encodeTag x.2)

@[simp] private theorem readEnd_writeEnd {h : ℕ} (t : Bits h × Tag) :
    readEnd (writeEnd t) = t := by
  simp [readEnd, writeEnd, Function.leftInverse_invFun encodeTag_injective t.2]

abbrev Record (s h : ℕ) := Bits s × Header h × Header h

def pack (s h : ℕ) : Record s h ≃ Bits (width s h) :=
  Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_prod, Fintype.card_fin, width]
    simp only [← pow_add]
    congr 1
    omega)

def own {α : Type*} (b : Bool) (t : α × α) := if b then t.2 else t.1

/-- Port slots in the type of a concrete vertex, in order. -/
structure View {V E : Type*} (G : PortGraph V E) where
  typeAt : V → MapType
  slot : (v : V) → G.Port v ≃ Fin (typeAt v).degree.val
  direction_slot : ∀ v (p : G.Port v), (typeAt v).direction (slot v p) = p.val.2

namespace View

variable {V E : Type*} {G : PortGraph V E} (M : View G)

def tag (e : E) (b : Bool) : Tag :=
  ⟨M.typeAt (G.vertex e b), M.slot _ ⟨(e,b),rfl⟩⟩

def endpoint {h : ℕ} (d : V → Bits h) (e : E) (b : Bool) : Bits h × Tag :=
  (d (G.vertex e b), M.tag e b)

def localize {K : Type*} {w : ℕ} (U : Tables K w) (v : V)
    (x : G.Port v → Bits w) : K :=
  U (M.typeAt v) (fun i => x ((M.slot v).symm i))

end View

namespace Spec

variable {K : Type*} {s h : ℕ} (S : Spec K s h)

def pass (θ : MapType) (d : Bits h) (x : Fin θ.degree.val → Record s h) : Prop :=
  S.vertexOK θ d ∧ ∀ i, own (θ.direction i) (x i).2 = writeEnd (d, ⟨θ,i⟩) ∧
    (θ.direction i = false → S.edgeOK (readEnd (x i).2.1) (readEnd (x i).2.2))

/-- The compiled entry uses just its own type and the fixed-width incident words. -/
def compiled [CommSemiring K] : Tables K (width s h) := fun θ a =>
  let x i := (pack s h).symm (a i)
  ∑ d, if S.pass θ d x then S.tensor θ d (fun i => (x i).1) else 0

variable {V E : Type*} {G : PortGraph V E} (M : View G)

/-- Tests on the original decorated graph. -/
def Valid (d : V → Bits h) : Prop :=
  (∀ v, S.vertexOK (M.typeAt v) (d v)) ∧
    ∀ e, S.edgeOK (M.endpoint d e false) (M.endpoint d e true)

private def headers (d : V → Bits h) (e : E) : Header h × Header h :=
  (writeEnd (M.endpoint d e false), writeEnd (M.endpoint d e true))

private def atSlot {α : Type*} (a : E → α) (v : V) (i : Fin (M.typeAt v).degree.val) : α :=
  a ((M.slot v).symm i).val.1

private theorem atSlot_port {α : Type*} (a : E → α) {v : V} (p : G.Port v) :
    atSlot M a v (M.slot v p) = a p.val.1 := by simp [atSlot]

private theorem endpoint_port (d : V → Bits h) (v : V) (p : G.Port v) :
    M.endpoint d p.val.1 p.val.2 = (d v, ⟨M.typeAt v, M.slot v p⟩) := by
  rcases p with ⟨⟨e,b⟩, rfl⟩
  rfl

private theorem all_pass (d : V → Bits h) (a : E → Record s h) :
    (∀ v, S.pass (M.typeAt v) (d v) (atSlot M a v)) ↔
      (∀ e, (a e).2 = headers M d e) ∧ S.Valid M d := by
  constructor
  · intro ok
    have ownEnd (e : E) (b : Bool) :
        own b (a e).2 = writeEnd (M.endpoint d e b) := by
      let p : G.Port (G.vertex e b) := ⟨(e,b),rfl⟩
      have hp := ((ok _).2 (M.slot _ p)).1
      rwa [M.direction_slot, atSlot_port] at hp
    have hh (e : E) : (a e).2 = headers M d e :=
      Prod.ext (ownEnd e false) (ownEnd e true)
    refine ⟨hh, fun v => (ok v).1, fun e => ?_⟩
    let p : G.Port (G.vertex e false) := ⟨(e,false),rfl⟩
    have hp := ((ok _).2 (M.slot _ p)).2
    rw [M.direction_slot, atSlot_port] at hp
    have he := hp rfl
    change S.edgeOK (readEnd (a e).2.1) (readEnd (a e).2.2) at he
    simpa only [hh, headers, readEnd_writeEnd] using he
  · rintro ⟨hh,hv,he⟩ v
    refine ⟨hv v, fun i => ?_⟩
    obtain ⟨p, rfl⟩ := (M.slot v).surjective i
    rw [M.direction_slot, atSlot_port, hh]
    constructor
    · rw [← endpoint_port M d v p]
      cases hb : p.val.2 <;> rfl
    · intro _
      simpa only [headers, readEnd_writeEnd] using he p.val.1

variable [CommSemiring K] [Fintype V] [Fintype E]

/-- The sum over vertex decorations and original tensor indices. -/
def decoratedContraction (d : V → Bits h) : K :=
  G.contraction (A := fun _ => Bits s) (fun v x => S.tensor (M.typeAt v) (d v) (fun i => x ((M.slot v).symm i)))

/-- Every globally consistent header is forced by the two chosen vertex
decorations, even if the two ends of the edge lie at the same vertex. -/
theorem contraction_compiled :
    G.contraction (A := fun _ => Bits (width s h)) (M.localize S.compiled) =
      ∑ d : V → Bits h, if S.Valid M d then S.decoratedContraction M d else 0 := by
  unfold PortGraph.contraction View.localize compiled
  simp_rw [Fintype.prod_sum, Fintype.prod_ite_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  let unpack (a : E → Bits (width s h)) (e : E) := (pack s h).symm (a e)
  change (∑ a : E → Bits (width s h),
    if ∀ v, S.pass _ (d v) (atSlot M (unpack a) v) then
      ∏ v, S.tensor _ (d v) (fun i => (atSlot M (unpack a) v i).1) else 0) = _
  simp_rw [S.all_pass]
  by_cases hv : S.Valid M d
  · simp only [hv, and_true, ite_true]
    symm
    let encode (a : E → Bits s) (e : E) := pack s h (a e, headers M d e)
    apply Fintype.sum_of_injective encode
    · apply Function.LeftInverse.injective (g := fun a e => (unpack a e).1)
      intro a
      funext e
      simp [unpack, encode]
    · intro a ha
      apply ite_eq_right
      intro hh
      apply ha
      refine ⟨fun e => (unpack a e).1, funext fun e => ?_⟩
      apply (pack s h).symm.injective
      simpa only [encode, Equiv.symm_apply_apply] using
        (Prod.ext rfl (hh e).symm : ((unpack a e).1, headers M d e) = unpack a e)
    · intro a
      simp [unpack, encode, atSlot, PortGraph.atVertex]
  · simp [hv]


/-- One formula sums the allowed entries over all decoration words. -/
theorem compiled_hasFormula {F I : Type*} [Field F]
    (P : Spec (MvPolynomial I F) s h) {W : ℕ} (hW : 1 ≤ W)
    (ht : ∀ θ d x, PlanarPatch.HasFormula W (P.tensor θ d x))
    (θ : MapType) (a : Fin θ.degree.val → Bits (width s h)) :
    PlanarPatch.HasFormula ((2^h+1)*W) (P.compiled θ a) := by
  apply PlanarPatch.HasFormula.finSum hW
  intro d
  dsimp only
  split
  · exact ht ..
  · simpa using (PlanarPatch.HasFormula.const (I := I) (0 : F)).mono hW

/-- A single circuit computes the complete collection of new tables. -/
theorem compile_family {F I : Type*} [Field F]
    (P : Spec (MvPolynomial I F) s h) {W : ℕ} (hW : 1 ≤ W)
    (ht : ∀ θ d x, PlanarPatch.HasFormula W (P.tensor θ d x)) :
    ∃ p : Arithmetic.RecursiveBlock.Family F I (Address (width s h)),
      (∀ j, familyPolynomial p j = P.compiled j.1 j.2) ∧
      p.cost ≤ Fintype.card (Address (width s h)) * ((2^h+1)*W) := by
  choose E hE hC using fun j : Address (width s h) => P.compiled_hasFormula hW ht j.1 j.2
  refine ⟨.expressions E, fun j => (familyPolynomial_expressions E j).trans (hE j), ?_⟩
  rw [Arithmetic.RecursiveBlock.Family.cost_expressions]
  calc
    _ ≤ ∑ _ : Address (width s h), (2^h+1)*W :=
      Finset.sum_le_sum fun j _ => (Nat.le_succ _).trans (hC j)
    _ = _ := by simp

end Spec

/-- Each type has at most four ports, including in the presence of loops. -/
theorem card_address_le (w : ℕ) :
    Fintype.card (Address w) ≤ Fintype.card MapType * 2^(4*w) := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : MapType, 2^(4*w) := by
      apply Finset.sum_le_sum
      intro θ _
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm w]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right w (by have := θ.degree.isLt; omega))
    _ = _ := by simp


/-- Each decorated port may have its own tensor index alphabet within the
common width. Padded entries are zero outside these alphabets. -/
structure RangedTensor (K : Type*) (s h : ℕ) where
  dim : Bits h × Tag → ℕ
  bound : ∀ z, dim z ≤ 2^s
  entry : (θ : MapType) → (d : Bits h) → ((i : Fin θ.degree.val) → Fin (dim (d,⟨θ,i⟩))) → K

namespace RangedTensor

variable {K V E : Type*} {G : PortGraph V E} {s h : ℕ}
  [CommSemiring K] (T : RangedTensor K s h) (M : View G) (d : V → Bits h)

def padded (θ : MapType) (z : Bits h) (a : Fin θ.degree.val → Bits s) : K :=
  if h : ∀ i, (a i).val < T.dim (z,⟨θ,i⟩) then T.entry θ z (fun i => ⟨_,h i⟩) else 0

/-- The tail and head must specify the same index range on a legal edge. -/
def Agree : Prop := ∀ e, T.dim (M.endpoint d e false) = T.dim (M.endpoint d e true)

def wireDim (e : E) := T.dim (M.endpoint d e false)

omit [CommSemiring K] in
private theorem dim_port (hh : T.Agree M d) (v : V) (p : G.Port v) :
    T.wireDim M d p.val.1 = T.dim (d v, ⟨M.typeAt v, M.slot v p⟩) := by
  rw [← Spec.endpoint_port M d v p]
  cases hb : p.val.2
  · rfl
  · exact hh _

/-- Zero-padding to width `s` gives the contraction on the actual edge
alphabets, with one summand per original assignment. -/
theorem contraction_padded [Fintype V] [Fintype E] (hh : T.Agree M d) :
    G.contraction (A := fun _ => Bits s) (fun v a =>
      T.padded (M.typeAt v) (d v) (fun i => a ((M.slot v).symm i))) =
    G.contraction (A := fun e => Fin (T.wireDim M d e)) (fun v a =>
      T.entry (M.typeAt v) (d v) (fun i =>
        let p := (M.slot v).symm i
        (a p).cast (by simpa [p] using T.dim_port M d hh v p))) := by
  let emb (a : (e : E) → Fin (T.wireDim M d e)) (e : E) : Bits s :=
    (a e).castLE (T.bound _)
  symm
  apply Fintype.sum_of_injective emb
  · intro a b hab
    exact funext fun e => Fin.ext (congrArg (fun x : Bits s => x.val) (congrFun hab e))
  · intro a ha
    have bad : ¬ ∀ e, (a e).val < T.wireDim M d e := by
      intro ok
      exact ha ⟨fun e => ⟨_,ok e⟩,rfl⟩
    obtain ⟨e,he⟩ := not_forall.mp bad
    let v := G.vertex e false
    let p : G.Port v := ⟨(e,false),rfl⟩
    apply Finset.prod_eq_zero (Finset.mem_univ v)
    apply dite_eq_right
    intro ok
    have hp := ok (M.slot v p)
    dsimp only at hp
    rw [(M.slot v).symm_apply_apply, ← T.dim_port M d hh v p] at hp
    exact he hp
  · intro a
    apply Finset.prod_congr rfl
    intro v _
    dsimp only
    unfold padded
    split
    next _ => rfl
    next hbad =>
      exfalso
      apply hbad
      intro i
      obtain ⟨p,rfl⟩ := (M.slot v).surjective i
      dsimp only
      rw [(M.slot v).symm_apply_apply, ← T.dim_port M d hh v p]
      exact (a p.val.1).isLt

end RangedTensor

section Maps

variable {V E W D : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  [Fintype W] [Fintype D] [DecidableEq W]
  {K : Type*} [CommSemiring K] {w : ℕ}

/-- Read the ordered ports and root flag of a rooted map. -/
def view (M : RootedMap V E) : View M.graph where
  typeAt := M.typeAt
  slot := M.num
  direction_slot v p := congrArg (fun q : M.graph.Port v => q.val.2) ((M.num v).symm_apply_apply p)

/-- Contraction with one table shared by all vertices of a type. -/
def eval (M : RootedMap V E) (U : Tables K w) : K :=
  M.graph.contraction (A := fun _ => Bits w) ((view M).localize U)

private theorem mapType_ext {θ τ : MapType}
    (hd : θ.degree.val = τ.degree.val) (hr : θ.root = τ.root)
    (hf : ∀ (i : Fin θ.degree.val) (j : Fin τ.degree.val), i.val = j.val →
      θ.direction i = τ.direction j) : θ = τ := by
  rcases θ with ⟨d,r,f⟩
  rcases τ with ⟨d',r',g⟩
  obtain rfl : d = d' := Fin.ext hd
  obtain rfl : r = r' := hr
  congr
  exact funext fun i => hf i i rfl

variable {M : RootedMap V E} {H : RootedMap W D}

private theorem slot_transport (f : M.Iso H) (v : V)
    (i : Fin (M.typeAt v).degree.val) (j : Fin (H.typeAt (f.vertex v)).degree.val)
    (he : i.val = j.val) :
    f.portEquiv v ((M.num v).symm i) = (H.num _).symm j := by
  change Fin (Fintype.card (M.graph.Port v)) at i
  change Fin (Fintype.card (H.graph.Port (f.vertex v))) at j
  apply (H.num _).injective
  apply Fin.ext
  rw [Equiv.apply_symm_apply, ← f.map_num, Equiv.apply_symm_apply]
  exact he

/-- Map isomorphisms preserve the type at every vertex. -/
theorem typeAt_iso (f : M.Iso H) (v : V) : M.typeAt v = H.typeAt (f.vertex v) := by
  apply mapType_ext
  · exact Fintype.card_congr (f.portEquiv v)
  · simp [RootedMap.typeAt, ← f.root]
  · intro i j he
    exact congrArg (fun p : H.graph.Port (f.vertex v) => p.val.2) (slot_transport f v i j he)

private theorem address_ext {w : ℕ} {θ τ : MapType} (hθ : θ = τ)
    {x : Fin θ.degree.val → Bits w} {y : Fin τ.degree.val → Bits w}
    (h : ∀ i j, i.val = j.val → x i = y j) : (⟨θ,x⟩ : Address w) = ⟨τ,y⟩ := by
  subst τ
  exact congrArg (Sigma.mk θ) (funext fun i => h i i rfl)

omit [CommSemiring K] in
/-- A local entry is preserved under simultaneous relabeling of wires and vertices. -/
theorem localize_iso (f : M.Iso H) (U : Tables K w) (a : E → Bits w) (v : V) :
    (view M).localize U v (M.graph.atVertex a v) =
      (view H).localize U (f.vertex v) (H.graph.atVertex (a ∘ f.edge.symm) _) := by
  apply congrArg (fun j : Address w => U j.1 j.2) (address_ext (typeAt_iso f v) ?_)
  intro i j he
  change a ((M.num v).symm i).val.1 = a (f.edge.symm ((H.num _).symm j).val.1)
  rw [← slot_transport f v i j he]
  exact congrArg a (f.edge.symm_apply_apply _).symm

/-- The contraction descends to rooted, oriented, numbered map classes. -/
theorem eval_iso (f : M.Iso H) (U : Tables K w) : eval M U = eval H U := by
  unfold eval PortGraph.contraction
  apply Fintype.sum_equiv (f.edge.arrowCongr (Equiv.refl (Bits w)))
  intro a
  exact Fintype.prod_equiv f.vertex _ _ (localize_iso f U a)

/-- A numbered, oriented port has the same type and slot in either presentation. -/
theorem tag_iso (f : M.Iso H) (e : E) (b : Bool) :
    (view M).tag e b = (view H).tag (f.edge e) b := by
  have tag_ext {θ τ : MapType} (hθ : θ = τ) {i : Fin θ.degree.val} {j : Fin τ.degree.val}
      (hi : i.val = j.val) : (⟨θ,i⟩ : Tag) = ⟨τ,j⟩ := by
    subst τ
    exact congrArg (Sigma.mk θ) (Fin.ext hi)
  exact tag_ext ((typeAt_iso f _).trans (congrArg H.typeAt (f.incidence e b))) (f.number e b)

omit [CommSemiring K] in
/-- Transport preserves both local and edge tests, including their endpoint order. -/
theorem Spec.valid_iso {s h : ℕ} (S : Spec K s h) (f : M.Iso H) (d : V → Bits h)
    (d' : W → Bits h) (hd : ∀ v, d' (f.vertex v) = d v) :
    S.Valid (view M) d ↔ S.Valid (view H) d' := by
  have ends (e : E) (b : Bool) :
      (view M).endpoint d e b = (view H).endpoint d' (f.edge e) b :=
    Prod.ext ((hd _).symm.trans (congrArg d' (f.incidence e b))) (tag_iso f _ _)
  constructor
  · rintro ⟨hv,he⟩
    constructor
    · intro v
      obtain ⟨v,rfl⟩ := f.vertex.surjective v
      change S.vertexOK (H.typeAt _) _
      rw [hd, ← typeAt_iso f]
      exact hv v
    · intro e
      obtain ⟨e,rfl⟩ := f.edge.surjective e
      rw [← ends, ← ends]
      exact he e
  · rintro ⟨hv,he⟩
    refine ⟨fun v => ?_, fun e => ?_⟩
    · change S.vertexOK (M.typeAt v) (d v)
      rw [← hd, typeAt_iso f]
      exact hv _
    · rw [ends, ends]
      exact he _

/-- Relabeling the decorations also preserves the underlying tensor contraction. -/
theorem Spec.decoratedContraction_iso {s h : ℕ} (S : Spec K s h) (f : M.Iso H)
    (d : V → Bits h) (d' : W → Bits h) (hd : ∀ v, d' (f.vertex v) = d v) :
    S.decoratedContraction (view M) d = S.decoratedContraction (view H) d' := by
  unfold Spec.decoratedContraction PortGraph.contraction
  apply Fintype.sum_equiv (f.edge.arrowCongr (Equiv.refl (Bits s)))
  intro a
  apply Fintype.prod_equiv f.vertex
  intro v
  dsimp only
  rw [hd]
  exact localize_iso f (fun θ => S.tensor θ (d v)) a v

/-- Evaluate one representative of an isomorphism class. -/
def classEval {N : ℕ} (C : MapClass N) (U : Tables K w) : K :=
  Quotient.liftOn C (fun G : MapRep N => eval G.map U)
    (fun _ _ ⟨f⟩ => eval_iso f U)

/-- The manuscript's sum over spherical map classes on at most `N` vertices. -/
def Z (N w : ℕ) (U : Tables K w) : K := ∑ c : MapClass N, classEval c U

@[simp] theorem classEval_mk {N : ℕ} (G : MapRep N) (U : Tables K w) :
    classEval (Quotient.mk (MapRep.isoSetoid N) G) U = eval G.map U := rfl

theorem classEval_out {N : ℕ} (c : MapClass N) (U : Tables K w) :
    classEval c U = eval c.out.map U := by
  rw [← classEval_mk c.out, Quotient.out_eq]

/-- The uniform code implements the sum over valid decorations of every
map class exactly once, with the same width and table for all classes. -/
theorem Spec.Z_compiled {s h : ℕ} (S : Spec K s h) (N : ℕ) :
    Z N (width s h) S.compiled =
      ∑ c : MapClass N, ∑ d, if S.Valid (view c.out.map) d then
        S.decoratedContraction (view c.out.map) d else 0 := by
  apply Finset.sum_congr rfl
  intro c _
  rw [classEval_out]
  convert! S.contraction_compiled (view c.out.map) using 2
  ext
  simp

end Maps

end UniformDecorations

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementReconstruction
section
/-! # The reconstructed assembly of a passing decorated map

The decoded occurrences, paired stubs, and chosen trees determine an actual
closed graph. Its vertices, edges and their numbered ends agree with the
decorated input. The same pairing can now be used to expand the occurrences
to their recorded old patches.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.ReplacementTemplate

open scoped Classical

variable {V E J I : Type} {T : J → ReplacementTemplate.{0,0,0}} {H : PortGraph V E}
    {num : H.FourPortNumbering} {slot : Numbering T} {z : V → Σ j, (T j).Role}
    {patchId : J → I} {oldEdge : (Σ j, (T j).Stub) → (Σ j, (T j).Stub) → Prop}
    (hv : ∀ v, VertexTest T num slot z v)
    (he : ∀ e, PairTest patchId oldEdge (readEnd hv e false) (readEnd hv e true))

/-- Occurrences carrying equal record identifiers cannot be joined by a cut
wire. Hence the decoded ends form a pairing between distinct occurrences. -/
def decodedPairing [Fintype E] : StubPairing (fun c : Copies (T := T) z ↦ (T c.1).Stub) where
  Wire := OutsideEdge hv
  ends := endsEquiv hv he
  cross e h := (stub_tests hv he e).1 (congrArg (fun c ↦ patchId c.1) h)

variable [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire]

/-- The prescribed component of an individual replacement occurrence. -/
def treePiece (c : Copies (T := T) z) : OpenPiece (T c.1).Stub where
  Vertex := (T c.1).Role
  Edge := (T c.1).Wire
  graph := (T c.1).graph
  attach := (T c.1).attach

variable [Fintype E]

/-- Reassemble all of the actual edges of the accepted smaller map: cut wires
are kept, and each internal edge is addressed by its occurrence and role. -/
def decodedEdge : E ≃ (decodedPairing hv he).Edge (treePiece (T := T) (z := z)) :=
  (edgePartition hv).symm.trans ((Equiv.refl _).sumCongr (wireEquiv hv he))

theorem decoded_incidence (e : E) (b : Bool) :
    vertexEquiv hv he (H.vertex e b) =
      ((decodedPairing hv he).assemble treePiece).vertex (decodedEdge hv he e) b := by
  obtain ⟨(q | q),rfl⟩ := (edgePartition hv).surjective e
  · have h : decodedEdge hv he (edgePartition hv (.inl q)) = Sum.inl q := by
      exact congrArg ((Equiv.refl _).sumCongr (wireEquiv hv he))
        ((edgePartition hv).symm_apply_apply (.inl q))
    rw [h]
    exact (stub_incidence hv he q b).trans
      ((decodedPairing hv he).vertex_exterior treePiece q b).symm
  · have h : decodedEdge hv he (edgePartition hv (.inr q)) = Sum.inr (wireEquiv hv he q) := by
      exact congrArg ((Equiv.refl _).sumCongr (wireEquiv hv he))
        ((edgePartition hv).symm_apply_apply (.inr q))
    rw [h]
    obtain h := wire_incidence hv he q b
    generalize hq : wireEquiv hv he q = x at *
    obtain ⟨c,d⟩ := x
    exact h.trans ((decodedPairing hv he).vertex_internal treePiece c d b).symm

/-- Expand each accepted local tree to its recorded old piece, reusing the
same external incidence at the original named stubs. No test for an old edge
depends on which internal tree role read the stub. -/
def expandedOld (old : ∀ j, OpenPiece (T j).Stub) :=
  (decodedPairing hv he).assemble (fun c ↦ old c.1)

omit [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire] in
theorem all_external_old_tests (e : (decodedPairing hv he).Wire) :
    oldEdge ⟨((decodedPairing hv he).ends (e,false)).1.1,((decodedPairing hv he).ends (e,false)).2⟩
      ⟨((decodedPairing hv he).ends (e,true)).1.1,((decodedPairing hv he).ends (e,true)).2⟩ :=
  (stub_tests hv he e).2

end PortGraph.ReplacementTemplate

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementExtraction
section
/-! # The original map recovered from its extracted records

The names of the two stubs of a cut wire are recovered from its two numbered
darts. Thus reassembly preserves both the original incidence and the original
port number, also for parallel edges and internal loops.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace PortGraph.PatchRecord
variable {V E A J : Type} [Fintype V] [Fintype E] [DecidableEq V] {K : ℕ}

/-- Nonempty bounded blocks indexed by an occurrence of each vertex. -/
structure Partition (V J : Type) [Fintype V] (K : ℕ) where
  part : V → J
  block : J → Finset V
  mem_block : ∀ j v, v ∈ block j ↔ part v = j
  nonempty : ∀ j, (block j).Nonempty
  bounded : ∀ j, (block j).card ≤ K

namespace Partition
variable (P : Partition V J K) (M : RootedMap V E) (z : V → A) (name : V ↪ ℕ)
include P

abbrev record (j : J) := extract M z (P.block j) name (P.nonempty j) (P.bounded j)
abbrev vertexAt (j : J) := slots (P.block j) name

omit [DecidableEq V] in
theorem owns (j : J) (i : Fin (P.block j).card) : P.part (P.vertexAt name j i) = j :=
  (P.mem_block j _).mp ((slotOrder (P.block j) name i).property)

omit [DecidableEq V] in
theorem slot_range (j : J) (v : V) : (∃ i, P.vertexAt name j i = v) ↔ P.part v = j :=
  (mem_slots_iff (P.block j) name v).trans (P.mem_block j v)

/-- The occurrence and its sorted vertex number give every original vertex
exactly once. -/
def oldVertex : vertices (P.record M z name) ≃ V :=
  Equiv.ofBijective (fun q => P.vertexAt name q.1 q.2) <| by
    constructor
    · rintro ⟨i,u⟩ ⟨j,v⟩ h
      change P.vertexAt name i u = P.vertexAt name j v at h
      obtain rfl : i = j := ((P.owns name i u).symm.trans (congrArg P.part h)).trans (P.owns name j v)
      exact congrArg (Sigma.mk i) ((P.vertexAt name i).injective h)
    · intro v
      obtain ⟨i,hi⟩ := (P.slot_range name (P.part v) v).mpr rfl
      exact ⟨⟨_,i⟩,hi⟩

abbrev oldDart (j : J) (p : (P.record M z name j).shape.Dart) : E × Bool :=
  actual M (P.vertexAt name j) p

theorem owner_dart (j : J) (p : (P.record M z name j).shape.Dart) :
    P.part (M.graph.vertex (P.oldDart M z name j p).1 (P.oldDart M z name j p).2) = j :=
  (congrArg P.part (actual_owner M _ p)).trans (P.owns name j p.1)

theorem isStub (j : J) (p : (P.record M z name j).shape.Dart) :
    (P.record M z name j).shape.opposite p = p ↔
    P.part (M.graph.vertex (P.oldDart M z name j p).1 (!(P.oldDart M z name j p).2)) ≠ j :=
  (extract_stub_iff M z (P.block j) name _ _ p).trans (not_congr (P.mem_block j _))

omit P [Fintype V] [Fintype E] [DecidableEq V] in
theorem cross_of_side (G : PortGraph V E) (p : V → J) (j : J) (q : E × Bool)
    (h : p (G.vertex q.1 (!q.2)) ≠ j) (ho : p (G.vertex q.1 q.2) = j) :
    p (G.tail q.1) ≠ p (G.head q.1) := by
  obtain ⟨e,(_|_)⟩ := q
  · exact fun eq => h (eq.symm.trans ho)
  · exact fun eq => h (eq.trans ho)

/-- Reading the two endpoints of the named cut edges amounts exactly to
listing all fixed ports of all canonical records. -/
def cutDarts : (Σ j, (P.record M z name j).shape.Stub) ≃ M.graph.CrossEdge P.part × Bool :=
  Equiv.ofBijective (fun ⟨j,s⟩ =>
    let q := P.oldDart M z name j s.val
    have h := (P.isStub M z name j s.val).mp s.property
    have ho := P.owner_dart M z name j s.val
    (⟨q.1,by
      exact cross_of_side M.graph P.part j q h ho⟩, q.2)) <| by
    constructor
    · rintro ⟨j,s⟩ ⟨k,t⟩ h
      have hd : P.oldDart M z name j s.val = P.oldDart M z name k t.val :=
        Prod.ext (congrArg (fun d => d.1.val) h) (congrArg (fun d : M.graph.CrossEdge P.part × Bool => d.2) h)
      obtain rfl : j = k := ((P.owner_dart M z name j s.val).symm.trans
        (congrArg (fun q : E × Bool => P.part (M.graph.vertex q.1 q.2)) hd)).trans (P.owner_dart M z name k t.val)
      exact congrArg (Sigma.mk j) (Subtype.ext (actual_injective M _ hd))
    · rintro ⟨e,b⟩
      let j := P.part (M.graph.vertex e.val b)
      obtain ⟨p,hp⟩ := (actual_range M (P.vertexAt name j) (e.val,b)).mpr ((P.slot_range name _ _).mpr rfl)
      have hs : (P.record M z name j).shape.opposite p = p := by
        apply (P.isStub M z name j p).mpr
        change P.part (M.graph.vertex (actual M _ p).1 (!(actual M _ p).2)) ≠ j
        rw [hp]
        cases b
        · exact e.property.symm
        · exact e.property
      exact ⟨⟨j,p,hs⟩,Prod.ext (Subtype.ext (congrArg Prod.fst hp)) (congrArg (fun d : E × Bool => d.2) hp)⟩

theorem cutDarts_read (j : J) (s : (P.record M z name j).shape.Stub) :
    ((P.cutDarts M z name ⟨j,s⟩).1.val,(P.cutDarts M z name ⟨j,s⟩).2) = P.oldDart M z name j s.val := rfl

theorem stubDart (q : M.graph.CrossEdge P.part × Bool) :
    P.oldDart M z name ((P.cutDarts M z name).symm q).1 ((P.cutDarts M z name).symm q).2.val =
      (q.1.val,q.2) :=
  (P.cutDarts_read M z name _ _).symm.trans
    (congrArg (fun d : M.graph.CrossEdge P.part × Bool => (d.1.val,d.2)) ((P.cutDarts M z name).apply_symm_apply q))

/-- Pair the actual old stubs along their original wires. -/
def pairing : StubPairing (fun j => (P.record M z name j).shape.Stub) where
  Wire := M.graph.CrossEdge P.part
  ends := (P.cutDarts M z name).symm
  cross e h := e.property <| by
    have ho (b : Bool) : P.part (M.graph.vertex e.val b) = ((P.cutDarts M z name).symm (e,b)).1 :=
      (congrArg (fun q : E × Bool => P.part (M.graph.vertex q.1 q.2)) (P.stubDart M z name (e,b))).symm.trans
        (P.owner_dart M z name _ _)
    exact ((ho false).trans h).trans (ho true).symm

theorem orient (e : (P.pairing M z name).Wire) (b : Bool) : ((P.pairing M z name).ends (e,b)).2.val.side = b :=
  congrArg Prod.snd (P.stubDart M z name (e,b))

/-- A record wire is exactly one internal old wire. -/
def wireEquiv (j : J) : (P.record M z name j).shape.Wire ≃ M.graph.PatchInternal P.part j :=
  Equiv.ofBijective (fun w =>
    let f := P.vertexAt name j
    let i := (Finset.card_pos.mpr (P.nonempty j))
    let h (b : Bool) := (congrArg P.part (wire_incidence M f z i (P.bounded j) w b)).trans (P.owns name j _)
    ⟨originalEdge M f z i (P.bounded j) w, h false, h true⟩) <| by
    constructor
    · intro u v h
      have hh := congrArg Subtype.val h
      change originalEdge M (P.vertexAt name j) z _ _ u = originalEdge M _ z _ _ v at hh
      apply Subtype.ext
      apply actual_injective M (P.vertexAt name j)
      exact (wire_darts M _ z _ _ u false).trans (by rw [hh]; exact (wire_darts M _ z _ _ v false).symm)
    · rintro ⟨e,ht,hh⟩
      obtain ⟨w,hw,_⟩ := existsUnique_wire M (P.vertexAt name j) z (Finset.card_pos.mpr (P.nonempty j))
        (P.bounded j) e ((P.slot_range name j _).mpr ht) ((P.slot_range name j _).mpr hh)
      exact ⟨w, Subtype.ext hw⟩

/-- After replacing each record's original internal edge names and each
cut wire by its actual old wire, all edges of the original map occur once. -/
def oldEdge : (P.pairing M z name).Edge (pieces (P.record M z name)) ≃ E :=
  ((Equiv.refl _).sumCongr (Equiv.sigmaCongrRight (P.wireEquiv M z name))).trans
    (M.graph.originalEdgeEquiv P.part)

/-- Reading a dart through its old vertex and slot returns its original
wire and side. -/
theorem read_wire (e : (P.pairing M z name).Edge (pieces (P.record M z name))) (b : Bool) :
    let d := namedDarts (P.record M z name) (P.pairing M z name) (e,b)
    P.oldDart M z name d.1.1 ⟨d.1.2,d.2⟩ = (P.oldEdge M z name e,b) := by
  rcases e with e | ⟨i,u⟩
  · exact P.stubDart M z name (e,b)
  · exact wire_darts M (P.vertexAt name i) z _ _ u b

theorem old_incidence (e : (P.pairing M z name).Edge (pieces (P.record M z name))) (b : Bool) :
    P.oldVertex M z name ((graph (P.record M z name) (P.pairing M z name)).vertex e b) =
      M.graph.vertex (P.oldEdge M z name e) b := by
  let d := namedDarts (P.record M z name) (P.pairing M z name) (e,b)
  rw [← namedDarts_owner (P.record M z name) (P.pairing M z name) (e,b)]
  exact (actual_owner M (P.vertexAt name d.1.1) ⟨d.1.2,d.2⟩).symm.trans
    (congrArg (fun q : E × Bool => M.graph.vertex q.1 q.2) (P.read_wire M z name e b))

variable [Fintype J]

def root := (P.oldVertex M z name).symm M.root

omit [Fintype J] in
theorem connected : (graph (P.record M z name) (P.pairing M z name)).ConnectedFrom (P.root M z name) := by
  let f := P.oldVertex M z name
  let g := P.oldEdge M z name
  intro v
  rw [← f.symm_apply_apply v]
  apply Relation.ReflTransGen.lift f.symm _ _ _ (M.connected _)
  rintro x y ⟨e,b,rfl,rfl⟩
  have hv (b : Bool) : f.symm (M.graph.vertex e b) =
      (graph (P.record M z name) (P.pairing M z name)).vertex (g.symm e) b := by
    apply f.injective
    rw [f.apply_symm_apply, P.old_incidence]
    exact congrArg (M.graph.vertex · b) (g.apply_symm_apply e).symm
  exact ⟨g.symm e,b,(hv b).symm,(hv (!b)).symm⟩

/-- Gluing all canonical old records recovers the original rooted, oriented,
port-numbered map. -/
def oldIso :
    (asMap (P.record M z name) (P.pairing M z name) (P.root M z name) (P.connected M z name)).Iso M where
  vertex := P.oldVertex M z name
  edge := P.oldEdge M z name
  incidence := P.old_incidence M z name
  root := (P.oldVertex M z name).apply_symm_apply _
  number e b := by
    let d := namedDarts (P.record M z name) (P.pairing M z name) (e,b)
    have hd := P.read_wire M z name e b
    have hs := actual_slot M (P.vertexAt name d.1.1) ⟨d.1.2,d.2⟩
    rw [asMap_portNumber]
    exact hs.symm.trans (congrArg (fun q : E × Bool => M.portNumber q.1 q.2) hd)

theorem oldIso_label (v) :
    labels (P.record M z name) v = z ((P.oldIso M z name).vertex v) := rfl

end Partition
end PortGraph.PatchRecord

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementOldRoot
section
/-! # Root and connectivity of the expanded old map

The unique mark on the smaller map identifies a single decoded tree occurrence.
In that copy, the saved old root flags identify one vertex. Connectivity of the
smaller map projects to the decoded occurrence graph and lifts through the
connected old records.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace PortGraph

namespace StubPairing

/-- Change only the local names of the boundary stubs. This allows the decoder
and the old record to present the very same stubs by equivalent finite types. -/
def renameStubs {C : Type} {S D : C → Type} (p : StubPairing S) (stub : ∀ c, S c ≃ D c) :
    StubPairing D where
  Wire := p.Wire
  ends := p.ends.trans (Equiv.sigmaCongrRight stub)
  cross := p.cross

end StubPairing

namespace ReplacementTemplate

variable {V E J I : Type} {T : J → ReplacementTemplate.{0,0,0}} {H : PortGraph V E}
    {num : H.FourPortNumbering} {slot : Numbering T} {z : V → Σ j, (T j).Role}
    {patchId : J → I} {oldEdge : (Σ j, (T j).Stub) → (Σ j, (T j).Stub) → Prop}
    (hv : ∀ v, VertexTest T num slot z v)
    (he : ∀ e, PairTest patchId oldEdge (readEnd hv e false) (readEnd hv e true))

section Connectivity
variable [Fintype E] [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire]

/-- The accepted smaller map connects all decoded occurrences. -/
theorem decoded_occurrences_connected (r : V) (hconn : H.ConnectedFrom r) :
    (decodedPairing hv he).occurrenceGraph.ConnectedFrom (vertexEquiv hv he r).1 := by
  apply (decodedPairing hv he).occurrence_connected (treePiece (T := T) (z := z)) _
    (fun c => ⟨(T c.1).root⟩)
  intro y
  obtain ⟨v,rfl⟩ := (vertexEquiv hv he).surjective y
  apply Relation.ReflTransGen.lift (vertexEquiv hv he) _ _ _ (hconn v)
  rintro a b ⟨e,k,rfl,rfl⟩
  exact ⟨decodedEdge hv he e,k,(decoded_incidence hv he e k).symm,(decoded_incidence hv he e (!k)).symm⟩

end Connectivity

variable {A : Type} {K : ℕ} (record : J → PatchRecord K A)

/-- At every copy of a record containing an old root, precisely its designated
tree role carries the new root flag. A record without an old root marks no role. -/
def recordMark (chosen : ∀ j, (T j).Role) (a : Σ j, (T j).Role) : Prop :=
  (∃ i, ((record a.1).shape.typeAt i).root = true) ∧ a.2 = chosen a.1

abbrev oldRecords (c : Copies (T := T) z) := record c.1

/-- The boundary pairing for expansion, with the original stub names. -/
def recordPairing [Fintype E] (stub : ∀ j, (T j).Stub ≃ (record j).shape.Stub) :
    StubPairing (fun c : Copies (T := T) z => (oldRecords record c).shape.Stub) :=
  (decodedPairing hv he).renameStubs (fun c => stub c.1)

private theorem connectedFrom_of_underlying {W D : Type*} (G : PortGraph W D)
    (h : (PlanarPatch.underlying G.tail G.head).Connected) (w : W) : G.ConnectedFrom w := by
  intro u
  have walk := (SimpleGraph.reachable_iff_reflTransGen w u).mp (h.preconnected w u)
  induction walk with
  | refl => exact .refl
  | tail _ hadj ih =>
    obtain ⟨_, e, ⟨ht,hh⟩ | ⟨hh,ht⟩⟩ := hadj
    · exact ih.tail ⟨e,false,ht,hh⟩
    · exact ih.tail ⟨e,true,ht,hh⟩

variable (chosen : ∀ j, (T j).Role) (r : V)
  (checked : ∀ v, recordMark record chosen (z v) ↔ v = r)

include checked in
private theorem marked_iff_at_decoded (x : (c : Copies (T := T) z) × (T c.1).Role) :
    recordMark record chosen ⟨x.1.1,x.2⟩ ↔ x = vertexEquiv hv he r := by
  obtain ⟨v,rfl⟩ := (vertexEquiv hv he).surjective x
  rw [vertexEquiv_role, checked, (vertexEquiv hv he).injective.eq_iff]

variable {L : Type*} {readName : A → ℕ} {id : A → L}
    {vertex : MapType → A → Prop} {edge : Fin 4 → Fin 4 → A → A → Prop}
    (valid : ∀ c : Copies (T := T) z, (record c.1).Valid readName id vertex edge)

include checked valid in
/-- The old root is recovered from the type test of the smaller root and the
at-most-one-root test on each old record. Its occurrence is the occurrence
of the smaller root, a fact used when lifting paths. -/
theorem exists_old_root :
    ∃ old : StubPairing.Vertex (fun c : Copies (T := T) z => (record c.1).toPiece),
      old.1 = (vertexEquiv hv he r).1 ∧
      ∀ v : StubPairing.Vertex (fun c : Copies (T := T) z => (record c.1).toPiece),
        ((record v.1.1).shape.typeAt v.2).root = true ↔ v = old := by
  let a := vertexEquiv hv he r
  have mark := (marked_iff_at_decoded hv he record chosen r checked a).mpr rfl
  obtain ⟨i, hi⟩ := mark.1
  refine ⟨⟨a.1,i⟩,rfl,?_⟩
  rintro ⟨c,k⟩
  refine ⟨fun hk => ?_, fun h => ?_⟩
  · have marked : recordMark record chosen ⟨c.1,chosen c.1⟩ := ⟨⟨k,hk⟩,rfl⟩
    have equal := (marked_iff_at_decoded hv he record chosen r checked ⟨c,chosen c.1⟩).mp marked
    obtain rfl : c = a.1 := congrArg Sigma.fst equal
    exact congrArg (Sigma.mk a.1) ((valid a.1).uniqueRoot k i hk hi)
  · exact h.symm ▸ hi

local instance (priority := high) : DecidableEq (Copies (T := T) z) := Classical.decEq _

variable (stub : ∀ j, (T j).Stub ≃ (record j).shape.Stub)

variable [Fintype E] [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire]

include checked valid in
/-- The decoded old graph has exactly one choice of root consistent with all
of the saved root flags, and all its vertices are connected to that root.
These are the two hypotheses consumed by `PatchRecord.asMap` and its type
and certificate checks. -/
theorem unique_old_root_connected (hconn : H.ConnectedFrom r) :
    ∃! old : StubPairing.Vertex (fun c : Copies (T := T) z => (record c.1).toPiece),
      ((recordPairing hv he record stub).assemble (fun c => (record c.1).toPiece)).ConnectedFrom old ∧
      ∀ v : StubPairing.Vertex (fun c : Copies (T := T) z => (record c.1).toPiece),
        ((record v.1.1).shape.typeAt v.2).root = decide (v = old) := by
  obtain ⟨⟨c,i⟩,hc,flag⟩ := exists_old_root hv he record chosen r checked valid
  let C := recordPairing hv he record stub
  change c = (vertexEquiv hv he r).1 at hc
  have hocc : C.occurrenceGraph.ConnectedFrom c := by
    rw [hc]
    exact decoded_occurrences_connected hv he r hconn
  have pieces (c : Copies (T := T) z) : ∃ v, (record c.1).toPiece.graph.ConnectedFrom v :=
    ⟨⟨0,(record c.1).shape.positive⟩,connectedFrom_of_underlying _ (valid c).connected _⟩
  refine ⟨⟨c,i⟩, ⟨C.assemble_connected _ i hocc pieces, fun v => ?_⟩, ?_⟩
  · exact Bool.eq_iff_iff.mpr ((flag v).trans decide_eq_true_iff.symm)
  · intro old hold
    apply (flag old).mp
    simp [hold.2 old]

/-- Replace the tree template stub name by the corresponding old recorded name. -/
def recordedStub (s : Σ j, (T j).Stub) : Σ j, (record j).shape.Stub :=
  ⟨s.1,stub s.1 s.2⟩

include checked in
/-- Expanding an accepted smaller map yields a rooted old map passing the saved
map-label verifier. The hypotheses relating the catalogue stubs to the old
ones are local direction and old edge tests. -/
theorem exists_passing_old_map [Fintype (Copies (T := T) z)]
    (hconn : H.ConnectedFrom r) (tests : MapLabelTests A)
    (oldValid : ∀ c : Copies (T := T) z, (record c.1).Valid readName id tests.vertex tests.edge)
    (directed : ∀ j (s : (T j).Stub), (stub j s).val.side = (T j).direction s)
    (oldCheck : ∀ a b, oldEdge a b →
      PatchRecord.stubTest record tests (recordedStub record stub a) (recordedStub record stub b)) :
    let R := oldRecords (z := z) record
    let C := recordPairing hv he record stub
    ∃ (old : PatchRecord.vertices R) (conn : (PatchRecord.graph R C).ConnectedFrom old),
      tests.Pass (PatchRecord.asMap R C old conn) (PatchRecord.labels R) ∧
        ∀ v, (PatchRecord.asMap R C old conn).typeAt v = (R v.1).shape.typeAt v.2 := by
  let R := oldRecords (z := z) record
  let C := recordPairing hv he record stub
  obtain ⟨old, ⟨conn, hr⟩, _⟩ :=
    unique_old_root_connected hv he record chosen r checked oldValid stub hconn
  have orient (e : C.Wire) (b : Bool) : (C.ends (e,b)).2.val.side = b := by
    let s := endsEquiv hv he (e,b)
    exact (directed s.1.1 s.2).trans (stub_direction hv he e b)
  refine ⟨old,conn,PatchRecord.asMap_pass R C orient old conn hr tests readName id oldValid ?_,
    PatchRecord.asMap_typeAt R C orient old conn hr⟩
  intro e
  exact oldCheck _ _ (all_external_old_tests hv he e)

end ReplacementTemplate
end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.PlanarPatchRecordIso
section
/-! # Equality of canonically sorted patch records -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.PatchRecord

variable {A : Type*} {K : ℕ}

/-- Sorted slots remove the freedom to rename vertices. The recorded type,
label and actual mate at each numbered port therefore determine the entire
record. The argument also applies when a compared pair of records has
a priori different dependent dart types. -/
theorem eq_of_congr (R S : PatchRecord K A) (v : R.shape.Vertex ≃ S.shape.Vertex)
    (hv : StrictMono v) (t : ∀ i, R.shape.typeAt i = S.shape.typeAt (v i))
    (l : ∀ i, R.label i = S.label (v i)) (d : R.shape.Dart → S.shape.Dart)
    (owner : ∀ p, (d p).1 = v p.1) (number : ∀ p, (d p).2.val = p.2.val)
    (opposite : ∀ p, d (R.shape.opposite p) = S.shape.opposite (d p)) : R = S := by
  rcases R with ⟨⟨n,hn,θ,o,_,_⟩,z⟩
  rcases S with ⟨⟨m,hm,θ',o',_,_⟩,z'⟩
  have hnm : n = m := Fin.ext (by simpa only [PatchShape.Vertex, Fintype.card_fin] using Fintype.card_congr v)
  subst m
  have hi : ∀ i, v i = i := congrFun hv.eq_id
  have ht : θ = θ' := funext fun i => (t i).trans (congrArg θ' (hi i))
  subst θ'
  have hd (p : PatchDart θ) : d p = p := by
    obtain ⟨i,j⟩ := p
    have h₁ := (owner ⟨i,j⟩).trans (hi i)
    have h₂ := number ⟨i,j⟩
    generalize hh : d ⟨i,j⟩ = q at h₁ h₂ ⊢
    obtain ⟨i',j'⟩ := q
    change i' = i at h₁
    subst i'
    exact congrArg (Sigma.mk i) (Fin.ext h₂)
  have hO : o = o' := Equiv.ext fun p => (hd (o p)).symm.trans ((opposite p).trans (congrArg o' (hd p)))
  have hZ : z = z' := funext fun i => (l i).trans (congrArg z' (hi i))
  subst o'
  subst z'
  rfl

variable {V E W D : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  [Fintype W] [Fintype D] [DecidableEq W]
  {M : RootedMap V E} {H : RootedMap W D}

/-- The incident vertex and its local number determine an oriented dart,
including in the presence of loops. -/
theorem dart_ext (M : RootedMap V E) (p q : E × Bool)
    (hv : M.graph.vertex p.1 p.2 = M.graph.vertex q.1 q.2)
    (hs : M.portNumber p.1 p.2 = M.portNumber q.1 q.2) : p = q :=
  port_ext ⟨p,rfl⟩ ⟨q,rfl⟩ hv hs
where
  port_ext {v w : V} (p : M.graph.Port v) (q : M.graph.Port w) (hv : v = w)
      (hs : (M.num _ p).val = (M.num _ q).val) : p.val = q.val := by
    subst w
    exact congrArg Subtype.val ((M.num _).injective (Fin.ext hs))

/-- Transport a record to another named presentation of the same labelled
patch. The two canonically sorted records agree literally. -/
theorem extract_iso (f : M.Iso H) {P : Finset V} {Q : Finset W}
    (hPQ : ∀ x, x ∈ P ↔ f.vertex x ∈ Q) (name : V ↪ ℕ) (name' : W ↪ ℕ)
    (hnm : ∀ x, name x = name' (f.vertex x)) (z : V → A) (z' : W → A)
    (hl : ∀ x, z x = z' (f.vertex x))
    (hp : P.Nonempty) (hpK : P.card ≤ K) (hq : Q.Nonempty) (hqK : Q.card ≤ K) :
    extract M z P name hp hpK = extract H z' Q name' hq hqK := by
  let s := slots P name
  let t := slots Q name'
  let v := (slotOrder P name).trans ((f.vertex.subtypeEquiv hPQ).trans (slotOrder Q name').symm)
  have ho (i) : t (v i) = f.vertex (s i) :=
    congrArg Subtype.val ((slotOrder Q name').apply_symm_apply _)
  have hm : StrictMono v := by
    intro i j hij
    apply (slotOrder_strict Q name').lt_iff_lt.mp
    change name' (t (v i)) < name' (t (v j))
    rw [ho,ho,← hnm,← hnm]
    exact slotOrder_strict P name hij
  have ht (i) : M.typeAt (s i) = H.typeAt (t (v i)) := (UniformDecorations.typeAt_iso f _).trans (congrArg H.typeAt (ho i).symm)
  let d : PatchDart (fun i => M.typeAt (s i)) ≃ PatchDart (fun i => H.typeAt (t i)) :=
    Equiv.sigmaCongr v (fun i => finCongr (congrArg (fun a : MapType => a.degree.val) (ht i)))
  let a := f.edge.prodCongr (Equiv.refl Bool)
  have ha (p) : actual H t (d p) = a (actual M s p) := by
    apply dart_ext H
    · exact (actual_owner H t (d p)).trans ((ho p.1).trans
        ((congrArg f.vertex (actual_owner M s p).symm).trans (f.incidence _ _)))
    · have h₁ := actual_slot H t (d p)
      have h₂ := actual_slot M s p
      exact h₁.trans (h₂.symm.trans (f.number _ _))
  have hcross (p) : a (cross p) = cross (a p) := rfl
  apply eq_of_congr _ _ v hm ht (fun i => (hl _).trans (congrArg z' (ho i).symm)) d (fun _ => rfl) (fun _ => rfl)
  intro p
  change PatchDart (fun i => M.typeAt (s i)) at p
  change d (partner M s p) = partner H t (d p)
  by_cases hp : partner M s p = p
  · rw [hp]
    apply Eq.symm
    apply (partner_fixed_iff H t _).mpr
    rintro ⟨q,hq⟩
    apply (partner_fixed_iff M s _).mp hp
    refine ⟨d.symm q, a.injective ?_⟩
    rw [← ha, d.apply_symm_apply, hcross, ← ha, hq]
  · apply Eq.symm
    apply partner_of_internal
    rw [ha, actual_partner M s hp, hcross, ← ha]

/-- Reading a labelled presentation of the internal pairs and stubs gives
the original record. The hypotheses refer to actual darts in the ambient map.
-/
theorem extract_presented (M : RootedMap V E) (z : V → A) (R : PatchRecord K A)
    (P : Finset V) (name : V ↪ ℕ) (hn : P.Nonempty) (hk : P.card ≤ K)
    (x : R.shape.Vertex ≃ ↥P) (sorted : StrictMono (fun i => name (x i).val))
    (types : ∀ i, M.typeAt (x i).val = R.shape.typeAt i)
    (labels : ∀ i, z (x i).val = R.label i) (port : R.shape.Dart → E × Bool)
    (owner : ∀ p, M.graph.vertex (port p).1 (port p).2 = (x p.1).val)
    (number : ∀ p, M.portNumber (port p).1 (port p).2 = p.2.val)
    (stub : ∀ p, R.shape.opposite p = p →
      M.graph.vertex (cross (port p)).1 (cross (port p)).2 ∉ P)
    (inside : ∀ p, R.shape.opposite p ≠ p → port (R.shape.opposite p) = cross (port p)) :
    extract M z P name hn hk = R := by
  let s := slots P name
  let v := x.trans (slotOrder P name).symm
  have ho (i) : s (v i) = (x i).val := congrArg Subtype.val ((slotOrder P name).apply_symm_apply _)
  have hm : StrictMono v := by
    intro i j hij
    apply (slotOrder_strict P name).lt_iff_lt.mp
    change name (s (v i)) < name (s (v j))
    rw [ho,ho]
    exact sorted hij
  have ht (i) : R.shape.typeAt i = M.typeAt (s (v i)) := (types i).symm.trans (congrArg M.typeAt (ho i).symm)
  let d : R.shape.Dart ≃ PatchDart (fun i => M.typeAt (s i)) :=
    Equiv.sigmaCongr v (fun i => finCongr (congrArg (fun a : MapType => a.degree.val) (ht i)))
  have ha (p) : actual M s (d p) = port p := dart_ext M _ _
    ((actual_owner M s (d p)).trans ((ho p.1).trans (owner p).symm))
    ((actual_slot M s (d p)).trans (number p).symm)
  symm
  apply eq_of_congr _ _ v hm ht (fun i => (labels i).symm.trans (congrArg z (ho i).symm))
    d (fun _ => rfl) (fun _ => rfl)
  intro p
  change d (R.shape.opposite p) = partner M s (d p)
  by_cases hp : R.shape.opposite p = p
  · rw [hp]
    apply Eq.symm
    apply (partner_fixed_iff M s _).mpr
    intro h
    apply stub p hp
    rw [← ha p]
    exact (mem_slots_iff P name _).mp ((actual_range M s _).mp h)
  · apply Eq.symm
    exact partner_of_internal M s ((ha _).trans ((inside _ hp).trans (congrArg cross (ha p).symm)))

end PortGraph.PatchRecord

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.DecoratedMapClass
section
/-!
# Decorations on isomorphism classes of rooted maps

A presentation can carry a decoration of its vertices, or a choice of one
list index per certified patch. Transport along numbered rooted isomorphisms
makes either kind of choice into a family over maps. Rigidity identifies
isomorphism classes of decorated presentations with actual choices on one
representative of each underlying class.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace DecoratedMaps

open PortGraph
open scoped Classical BigOperators

universe u v

/-- Decorations and their transport under a change of names of the map. -/
structure Family (N : ℕ) where
  Label : MapRep N → Type u
  move : {A B : MapRep N} → A.map.Iso B.map → Label A ≃ Label B
  move_refl : ∀ (A) (a : Label A), move (.refl A.map) a = a
  move_trans : ∀ {A B C : MapRep N} (f : A.map.Iso B.map) (g : B.map.Iso C.map) (a : Label A),
    move (f.trans g) a = move g (move f a)

namespace Family

variable {N : ℕ} (L : Family.{u} N)

/-- A fully decorated named map. -/
abbrev Rep := (A : MapRep N) × L.Label A

/-- A decoration on the chosen representative of a bare map class. -/
abbrev Choices := (c : MapClass N) × L.Label c.out

/-- A map isomorphism also has to carry the decoration to the other one. -/
def IsIso (a b : L.Rep) : Prop := ∃ f : a.1.map.Iso b.1.map, L.move f a.2 = b.2

protected theorem IsIso.refl (a : L.Rep) : L.IsIso a a :=
  ⟨.refl a.1.map, L.move_refl a.1 a.2⟩

protected theorem IsIso.symm {a b : L.Rep} : L.IsIso a b → L.IsIso b a := by
  rintro ⟨f, he⟩
  refine ⟨f.symm, ?_⟩
  rw [← he, ← L.move_trans, Subsingleton.elim (f.trans f.symm) (.refl _)]
  exact L.move_refl _ _

protected theorem IsIso.trans {a b c : L.Rep} : L.IsIso a b → L.IsIso b c → L.IsIso a c := by
  rintro ⟨f,hf⟩ ⟨g,hg⟩
  exact ⟨f.trans g, (L.move_trans f g _).trans ((congrArg _ hf).trans hg)⟩

def isoSetoid : Setoid L.Rep where
  r := L.IsIso
  iseqv := ⟨IsIso.refl L, IsIso.symm L, IsIso.trans L⟩

abbrev Class := Quotient L.isoSetoid

def classOf (a : L.Rep) : L.Class := Quotient.mk L.isoSetoid a

private def forget : L.Class → MapClass N := Quotient.lift
  (fun a : L.Rep => Quotient.mk (MapRep.isoSetoid N) a.1)
  (fun _ _ ⟨f,_⟩ => Quotient.sound ⟨f⟩)

def ofChoices (x : L.Choices) : L.Class := L.classOf ⟨x.1.out,x.2⟩

theorem ofChoices_injective : Function.Injective L.ofChoices := by
  rintro ⟨c,a⟩ ⟨d,b⟩ he
  have hc : c = d := by
    have := congrArg L.forget he
    change Quotient.mk (MapRep.isoSetoid N) c.out = Quotient.mk _ d.out at this
    simpa only [Quotient.out_eq] using this
  subst d
  obtain ⟨f,hf⟩ := (Quotient.exact he : L.IsIso ⟨c.out,a⟩ ⟨c.out,b⟩)
  have ef : f = .refl _ := Subsingleton.elim _ _
  rw [ef, L.move_refl] at hf
  exact congrArg (Sigma.mk c) hf

theorem ofChoices_surjective : Function.Surjective L.ofChoices := by
  intro q
  induction q using Quotient.inductionOn with
  | _ x =>
    let c := Quotient.mk (MapRep.isoSetoid N) x.1
    obtain ⟨f⟩ := (MapClass.eq_iff_iso c.out x.1).mp c.out_eq
    refine ⟨⟨c,L.move f.symm x.2⟩, Quotient.sound ⟨f,?_⟩⟩
    rw [← L.move_trans, Subsingleton.elim (f.symm.trans f) (.refl _)]
    exact L.move_refl _ _

/-- Rigidity leaves one separate summand for every possible decoration of the
chosen representative. Different list indices are distinct choices. -/
def choicesEquivClass : L.Choices ≃ L.Class :=
  Equiv.ofBijective L.ofChoices ⟨L.ofChoices_injective,L.ofChoices_surjective⟩

@[simp] theorem choicesEquivClass_apply (x : L.Choices) :
    L.choicesEquivClass x = L.classOf ⟨x.1.out,x.2⟩ := rfl

instance [∀ A, Fintype (L.Label A)] : Fintype L.Class :=
  Fintype.ofEquiv _ L.choicesEquivClass

/-- Summation over decorated isomorphism classes counts the labels of each
bare representative with multiplicity one. -/
theorem sum_valid_classes {K : Type*} [AddCommMonoid K] [∀ A, Fintype (L.Label A)]
    (weight : L.Class → K) :
    (∑ c : MapClass N, ∑ a : L.Label c.out, weight (L.classOf ⟨c.out,a⟩)) =
      ∑ x : L.Class, weight x := by
  rw [← Fintype.sum_sigma']
  exact L.choicesEquivClass.sum_comp weight

variable {N' : ℕ} (T : Family.{v} N')

/-- Inverse constructions on named presentations descend as soon as they
respect isomorphisms and their two composites have the required
decoration-preserving isomorphisms. -/
def equivOfIsoForwardInverse (forward : L.Rep → T.Rep) (reverse : T.Rep → L.Rep)
    (hf : ∀ a b, L.IsIso a b → T.IsIso (forward a) (forward b))
    (hr : ∀ a b, T.IsIso a b → L.IsIso (reverse a) (reverse b))
    (left : ∀ a, L.IsIso (reverse (forward a)) a)
    (right : ∀ b, T.IsIso (forward (reverse b)) b) :
    L.Class ≃ T.Class where
  toFun := Quotient.map forward hf
  invFun := Quotient.map reverse hr
  left_inv x := Quotient.inductionOn x (fun a => Quotient.sound (left a))
  right_inv y := Quotient.inductionOn y (fun b => Quotient.sound (right b))

/-- Reindex the actual finite sums over map classes and choices, using
pointwise contraction preservation on named presentations. -/
theorem sum_forward_reverse {K : Type*} [AddCommMonoid K]
    [∀ A, Fintype (L.Label A)] [∀ B, Fintype (T.Label B)]
    (forward : L.Rep → T.Rep) (reverse : T.Rep → L.Rep)
    (hf : ∀ a b, L.IsIso a b → T.IsIso (forward a) (forward b))
    (hr : ∀ a b, T.IsIso a b → L.IsIso (reverse a) (reverse b))
    (left : ∀ a, L.IsIso (reverse (forward a)) a)
    (right : ∀ b, T.IsIso (forward (reverse b)) b)
    (u : L.Class → K) (v : T.Class → K)
    (preserve : ∀ a, u (L.classOf a) = v (T.classOf (forward a))) :
    (∑ c : MapClass N, ∑ a : L.Label c.out, u (L.classOf ⟨c.out,a⟩)) =
    ∑ c : MapClass N', ∑ b : T.Label c.out, v (T.classOf ⟨c.out,b⟩) := by
  rw [L.sum_valid_classes, T.sum_valid_classes]
  apply Fintype.sum_equiv (L.equivOfIsoForwardInverse T forward reverse hf hr left right)
  intro x
  induction x using Quotient.inductionOn with
  | _ a => exact preserve a

end Family

open UniformDecorations

variable {K : Type*} {s h : ℕ}

/-- The concrete family of vertex decorations that pass the local tests.
The vertex numbering is transported along the map isomorphism. -/
def validFamily (S : Spec K s h) (N : ℕ) : Family N where
  Label A := {d : Fin A.vertexCount.val → Bits h // S.Valid (view A.map) d}
  move {A B} f :=
    { toFun d := ⟨d.val ∘ f.vertex.symm, (S.valid_iso f d.val _ (by simp)).mp d.property⟩
      invFun d := ⟨d.val ∘ f.vertex, (S.valid_iso f _ d.val (fun _ => rfl)).mpr d.property⟩
      left_inv := fun d => Subtype.ext (by funext v; simp)
      right_inv := fun d => Subtype.ext (by funext v; simp) }
  move_refl _ _ := rfl
  move_trans _ _ _ := rfl

instance (S : Spec K s h) (N : ℕ) (A : MapRep N) :
    Fintype ((validFamily S N).Label A) :=
  inferInstanceAs (Fintype {d : Fin A.vertexCount.val → Bits h // S.Valid (view A.map) d})

variable [CommSemiring K] (S : Spec K s h)

/-- The scalar attached to a decorated isomorphism class. -/
def weight {N : ℕ} : (validFamily S N).Class → K :=
  Quotient.lift (fun x : (validFamily S N).Rep =>
    S.decoratedContraction (view x.1.map) x.2.val) (by
      rintro a b ⟨f,hf⟩
      apply S.decoratedContraction_iso f
      intro v
      have := congrFun (congrArg Subtype.val hf) (f.vertex v)
      change (a.2.val ∘ f.vertex.symm) (f.vertex v) = b.2.val (f.vertex v) at this
      simpa using this.symm)

/-- The encoded table functional is exactly the sum over decorated map classes. -/
theorem Z_eq_sum_valid_classes (N : ℕ) :
    Z N (width s h) S.compiled = ∑ q : (validFamily S N).Class, weight S q := by
  rw [S.Z_compiled, ← Family.sum_valid_classes]
  apply Finset.sum_congr rfl
  intro c _
  symm
  let incl : (validFamily S N).Label c.out → (Fin c.out.vertexCount.val → Bits h) := Subtype.val
  apply Fintype.sum_of_injective incl Subtype.val_injective
  · intro d hd
    apply ite_eq_right
    exact fun hv => hd ⟨⟨d,hv⟩,rfl⟩
  · intro d
    change S.decoratedContraction (view c.out.map) d.val = _
    simp only [incl, d.property, ite_true]

end DecoratedMaps

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.MapLabelTestsIso
section
/-! # Invariance of local label tests under map isomorphisms -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace PortGraph.MapLabelTests

variable {A V E W D : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  [Fintype W] [Fintype D] [DecidableEq W]
  {M : RootedMap V E} {H : RootedMap W D}

/-- Transporting the vertex labels through a rooted map isomorphism preserves
the vertex tests and both ordered ports of every edge test. -/
theorem pass_iso (T : MapLabelTests A) (f : M.Iso H) (z : V → A) (z' : W → A)
    (same : ∀ v, z v = z' (f.vertex v)) : T.Pass M z ↔ T.Pass H z' := by
  have slot (e : E) (b : Bool) :
      M.slots _ ⟨(e,b),rfl⟩ = H.slots _ ⟨(f.edge e,b),rfl⟩ :=
    Fin.ext (f.number e b)
  have tail (e : E) : f.vertex (M.graph.tail e) = H.graph.tail (f.edge e) :=
    f.incidence e false
  have head (e : E) : f.vertex (M.graph.head e) = H.graph.head (f.edge e) :=
    f.incidence e true
  unfold Pass
  rw [← f.vertex.forall_congr_right, ← f.edge.forall_congr_right]
  simp only [UniformDecorations.typeAt_iso f, same, slot, tail, head]

end PortGraph.MapLabelTests

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0319
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.Comparison
section
/-! # The squared midpoint comparison from tangent sectors

On a Euclidean sector the squared distance from a point of one boundary ray to
a fixed point of the other is a quadratic polynomial. For opposite boundary rays the
triangle inequality forces a sign on the sum of the linear coefficients.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set HyperbolicObstruction

/-- The boundary distance formula in the Euclidean sector with edge speeds
`A`, `B` and equal-parameter separation speed `c`, including degenerate sectors. -/
def QuadraticRaySectors (X : Type*) [MetricSpace X] : Prop :=
  ∀ (a b : ℝ → X) (A B c : ℝ), a 0 = b 0 →
    (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → dist (a s) (a t) = |s - t| * A) →
    (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → dist (b s) (b t) = |s - t| * B) →
    (∀ t : ℝ, 0 ≤ t → dist (a t) (b t) = t * c) →
    ∀ T : ℝ, 0 < T → dist (a T) (b 1) ^ 2 =
      (T * A) ^ 2 + B ^ 2 + T * (c ^ 2 - A ^ 2 - B ^ 2)

/-- Opposite rays with Euclidean sectors obey squared midpoint comparison at scale one.
Squaring the triangle inequality first gives the sign without an angle or a division
by either of the ray speeds. -/
theorem midpoint_bound_of_opposite_sectors {Y : Type*} [MetricSpace Y]
    (a b : ℝ → Y) (z : Y) (A B c d : ℝ)
    (hab : ∀ T : ℝ, 0 < T → dist (a T) (b T) = 2 * T * A)
    (hac : ∀ T : ℝ, 0 < T → dist (a T) z ^ 2 =
      (T * A) ^ 2 + B ^ 2 + T * (c ^ 2 - A ^ 2 - B ^ 2))
    (hbc : ∀ T : ℝ, 0 < T → dist (b T) z ^ 2 =
      (T * A) ^ 2 + B ^ 2 + T * (d ^ 2 - A ^ 2 - B ^ 2)) :
    2 * A ^ 2 + 2 * B ^ 2 ≤ c ^ 2 + d ^ 2 := by
  by_contra! hfail
  let gap := 2 * A ^ 2 + 2 * B ^ 2 - (c ^ 2 + d ^ 2)
  have hgap : 0 < gap := by dsimp [gap]; linarith
  let T := 1 + 2 * B ^ 2 / gap
  have hT : 0 < T := by dsimp [T]; positivity
  have hlarge : T * gap = gap + 2 * B ^ 2 := by
    dsimp [T]
    rw [add_mul, one_mul, div_mul_cancel₀ _ hgap.ne']
  have htri := dist_triangle (a T) z (b T)
  have hsq := (sq_le_sq₀ (by positivity) (by positivity)).mpr htri
  rw [hab T hT, dist_comm z (b T)] at hsq
  have hs : (2 * T * A) ^ 2 ≤
      2 * (dist (a T) z ^ 2 + dist (b T) z ^ 2) := by
    nlinarith [sq_nonneg (dist (a T) z - dist (b T) z)]
  rw [hac T hT, hbc T hT] at hs
  dsimp only [gap] at hlarge
  nlinarith

variable {X : Type*} [MetricSpace X]

/-- Geodesics from a metric midpoint toward the two endpoints stay opposite. -/
theorem opposite_segment_separation {x y m : X} {a b : ℝ → X}
    (ha : IsSegment a m x) (hb : IsSegment b m y)
    (hm : dist m x + dist m y = dist x y) {s : ℝ} (hs : s ∈ Icc 0 1) :
    dist (a s) (b s) = s * dist x y := by
  have hax := ha.2.2 s hs 1 (by norm_num)
  have hby := hb.2.2 s hs 1 (by norm_num)
  rw [ha.2.1, abs_of_nonpos (sub_nonpos.mpr hs.2)] at hax
  rw [hb.2.1, abs_of_nonpos (sub_nonpos.mpr hs.2)] at hby
  have h := dist_triangle (a s) m (b s)
  rw [dist_comm (a s) m, ha.dist_from_source hs, hb.dist_from_source hs] at h
  have h' := dist_triangle4 x (a s) (b s) y
  rw [dist_comm x (a s), hax, hby] at h'
  rw [← hm]
  nlinarith

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SectorRays
section
/-! # Euclidean sectors spanned by rays of linear separation -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open HyperbolicObstruction Set

variable {X : Type*} [MetricSpace X]

/-- The pullback of ambient distance between points of the ray sector is a seminorm. -/
theorem sectorMap_ray_seminorm (g : IsGeodesic X) (hB : SectorBusemann X)
    {a b : ℝ → X} {A B c : ℝ}
    (ha : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → dist (a r) (a s) = |r-s| * A)
    (hb : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → dist (b r) (b s) = |r-s| * B)
    (hsep : ∀ r : ℝ, 0 ≤ r → dist (a r) (b r) = r*c) :
    ∃ N : Seminorm ℝ (ℝ × ℝ), ∀ p q, 0 ≤ p → 0 ≤ q →
      dist (sectorMap g a b p) (sectorMap g a b q) = N (p - q) := by
  let H := sectorMap g a b
  have hdom {p : ℝ × ℝ} (hp : 0 ≤ p) : p ∈ sectorDomain (Ici 0) :=
    ⟨hp.1, hp.2, add_nonneg hp.1 hp.2⟩
  have hfrac (p q : ℝ × ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) {t : ℝ} (ht : t ∈ Icc 0 1) :
      SectorFraction (H p) (H q) (H ((1-t) • p + t • q)) t := by
    change SectorFraction _ _ (sectorMap g a b _) _
    rw [sectorMap_affine g hB (convex_Ici (0 : ℝ))
      (fun r hr s hs ↦ ha r s hr hs) (fun r hr s hs ↦ hb r s hr hs)
      (fun r hr ↦ (hsep r hr).trans (mul_comm r c)) (hdom hp) (hdom hq) ht]
    exact sectorSegment_fraction g _ _ ht
  apply quadrant_seminorm_of_affine H
  · exact fun p q hp hq _ ht ↦ (hfrac p q hp hq ht).1
  · intro z p q hz hp hq t ht
    simpa using hB _ _ _ _ _ _ t ht (hfrac z p hz hp ht) (hfrac z q hz hq ht)

/-- Linear separation of two Busemann rays gives the Euclidean law of cosines
when every finitely realized normed space obeys spectral norm rigidity. -/
theorem quadraticRaySectors_of_normRigidity (g : IsGeodesic X)
    (hB : SectorBusemann X) (hX : SectorNormRigidity X) : QuadraticRaySectors X := by
  intro a b A B c ho ha hb hsep t ht
  let H := sectorMap g a b
  obtain ⟨N, hN⟩ := sectorMap_ray_seminorm g hB ha hb hsep
  change ∀ p q, 0 ≤ p → 0 ≤ q → dist (H p) (H q) = N (p-q) at hN
  have haxes (r : ℝ) (hr : 0 ≤ r) : H (r,0) = a r ∧ H (0,r) = b r :=
    sectorMap_axes g (D := Ici 0) (fun s hs ↦ (hsep s hs).trans (mul_comm s c)) hr hr
  have hzero : H 0 = a 0 := (haxes 0 le_rfl).1
  let e : ℝ × ℝ := (1,0)
  let f : ℝ × ℝ := (0,1)
  have he : 0 ≤ e := ⟨zero_le_one, le_rfl⟩
  have hf : 0 ≤ f := ⟨le_rfl, zero_le_one⟩
  have ha₁ : N e = A := by
    have hh := hN e 0 he le_rfl
    rw [sub_zero] at hh
    rw [←hh, (haxes 1 zero_le_one).1, hzero, ha 1 0 zero_le_one le_rfl]
    norm_num
  have hb₁ : N f = B := by
    have hh := hN f 0 hf le_rfl
    rw [sub_zero] at hh
    rw [←hh, (haxes 1 zero_le_one).2, hzero, ho, hb 1 0 zero_le_one le_rfl]
    norm_num
  have hc₁ : N (e-f) = c := by
    rw [← hN _ _ he hf, (haxes 1 zero_le_one).1, (haxes 1 zero_le_one).2, hsep 1 zero_le_one,
      one_mul]
  have hte : t • e = (t,0) := by simp [e]
  have hdiag := quadrant_seminorm_sq_of_rigidity hX H N hN e f t 1
  simp only [one_smul, one_pow, one_mul, mul_one] at hdiag
  rw [←hN _ _ (smul_nonneg ht.le he) hf, hte, (haxes t ht.le).1, (haxes 1 zero_le_one).2,
    ha₁, hb₁, hc₁] at hdiag
  simpa only [mul_pow] using hdiag

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentNamedForest
section
/-! # First return of the actual tree forest in named dart coordinates

Turning at the vertices and crossing all the internal wires follows the disk
boundary. Reading the named stubs along this orbit gives the cyclic permutation
of the original boundary list.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

namespace PlanarPatch.TrivalentTree
open PlanarSurgery

variable {K V S : Type*} {d : V → ℕ} {q : ℕ} (t : TrivalentTree K d q)

abbrev NamedEnd (S : Type*) := (t.InternalWire × Bool) ⊕ S

/-- Name the boundary stubs, preserving both darts of each internal edge. -/
def nameEnds (e : t.Stub ≃ S) : t.TreeEnd ≃ t.NamedEnd S := Equiv.sumCongr (.refl _) e

variable (h : [] ∈ t.branchAddresses) (e : t.Stub ≃ S)

/-- The vertex rotation in the original boundary names. -/
def namedTurn : Perm (t.NamedEnd S) := (t.nameEnds e).permCongr (t.positiveTurn h)

/-- The internal forest involution in the names of the closed occurrence. -/
def namedMate (S : Type*) : Perm (t.NamedEnd S) := Equiv.sumCongr PortGraph.cross (Equiv.refl S)

theorem nameEnds_turn (a : t.TreeEnd) :
    t.nameEnds e (t.positiveTurn h a) = t.namedTurn h e (t.nameEnds e a) := by simp [namedTurn]

theorem nameEnds_mate (a : t.TreeEnd) :
    t.nameEnds e (t.internalPairing a) = t.namedMate S (t.nameEnds e a) := by
  rcases a with ⟨w,b⟩ | s <;> rfl

theorem nameEnds_diskTurn (a : t.TreeEnd) :
    t.nameEnds e (t.diskTurn h a) = (t.namedTurn h e * t.namedMate S) (t.nameEnds e a) := by
  rw [diskTurn, mul_apply, mul_apply, nameEnds_turn, nameEnds_mate]

/-- The tree disk visits all occurrence darts in a single orbit. -/
theorem sameCycle_namedContour (a b : t.NamedEnd S) :
    (t.namedTurn h e * t.namedMate S).SameCycle a b := by
  obtain ⟨a,rfl⟩ := (t.nameEnds e).surjective a
  obtain ⟨b,rfl⟩ := (t.nameEnds e).surjective b
  exact semiconj_perm_sameCycle (t.nameEnds_diskTurn h e)
    ((t.diskWalk_isBoundary h).sameCycle (t.diskWalk_all h a) (t.diskWalk_all h b))

/-- Every contour reaches a named boundary stub, including the root output stub. -/
theorem covers_namedContour : Covers (t.namedTurn h e * t.namedMate S) (.inr : S ↪ t.NamedEnd S) :=
  fun a => ⟨e none, t.sameCycle_namedContour h e a _⟩

private def readNamed (a : t.NamedEnd S) : Option S := Sum.elim (fun _ => none) some a

private theorem readNamed_partialInv :
    Function.IsPartialInv (.inr : S ↪ t.NamedEnd S) (t.readNamed (S := S)) := by
  rintro s (p | s')
  · simp [readNamed]
  · simp [readNamed, eq_comm]

private theorem namedWord (out : V) (nd : (out :: t.labels).Nodup)
    (all : ∀ v, v ∈ out :: t.labels) :
    (((t.diskWalk h).map (t.nameEnds (t.stubNames out nd all))).filterMap t.readNamed) =
      out :: t.labels := by
  rw [← t.diskWalk_namedStubs h out nd all, List.map_filterMap, List.filterMap_map]
  congr 1
  funext a
  cases a <;> rfl

/-- First return to the named boundary runs through the output and then the
ordered input names, including the closing step back to the output. -/
theorem onStubs_namedContour [Fintype V] [DecidableEq V] (out : V)
    (nd : (out :: t.labels).Nodup) (all : ∀ v, v ∈ out :: t.labels) :
    let names := t.stubNames out nd all
    onStubs (t.namedTurn h names * t.namedMate V) .inr (t.covers_namedContour h names) =
      (out :: t.labels).formPerm := by
  let e := t.stubNames out nd all
  have hw := (t.diskWalk_isBoundary h).map (t.nameEnds e) (t.nameEnds e).injective (t.nameEnds_diskTurn h e)
  have hr := onStubs_boundary_of_read _ _ (t.covers_namedContour h e)
    t.readNamed (t.readNamed_partialInv (S := V)) hw
  rw [show (((t.diskWalk h).map (t.nameEnds e)).filterMap t.readNamed) = out :: t.labels from
    t.namedWord h out nd all] at hr
  apply Equiv.ext
  exact fun v => hr.turn v (all v)

/-- Every internal edge merges two successive vertex cycles. The final contour
has one cycle and the edge pairing moves two darts per merge. -/
theorem namedForest_euler [Fintype S] :
    2 * (cycles (t.namedTurn h e) - cycles (t.namedTurn h e * t.namedMate S)) =
      ((t.namedMate S).support.card : ℤ) := by
  have ht := (cycles_equiv _ _ (t.nameEnds e) (t.nameEnds_turn h e)).symm.trans
    (t.cycles_positiveTurn h)
  have hdisk := (t.diskWalk_isBoundary h).cycles_eq_one (t.diskWalk_all h)
    (List.ne_nil_of_mem (t.diskWalk_all h (.inr none)))
  have hc := (cycles_equiv _ _ (t.nameEnds e) (t.nameEnds_diskTurn h e)).symm.trans hdisk
  have hs (a : t.TreeEnd) :
      a ∈ t.internalPairing.support ↔ t.nameEnds e a ∈ (t.namedMate S).support := by
    simp only [mem_support, ← nameEnds_mate]
    exact (not_congr (t.nameEnds e).injective.eq_iff).symm
  have hcard := Fintype.card_congr ((t.nameEnds e).subtypeEquiv hs)
  simp only [Fintype.card_coe] at hcard
  have hr := t.card_internalWire_add_one h
  have hi := t.internalPairing_support_card
  omega

end PlanarPatch.TrivalentTree

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.TrivalentNumberedTurn
section
/-! # Vertex rotations of numbered trivalent pieces

The assembly's rotation depends only on the numbering of the local ports of
the occurrence. Substituting the output-left-right numbering yields the
positive turn of the named trivalent tree.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
open Equiv

namespace PortGraph

universe u
variable {S : Type u}

namespace OpenPiece
variable (O : OpenPiece S)

abbrev Ports (v : O.Vertex) := O.graph.Port v ⊕ {s // O.attach s = v}

/-- Gather the ports by owner in an open piece. -/
def localDarts : (Σ v, O.Ports v) ≃ ((O.Edge × Bool) ⊕ S) :=
  StubPairing.piecePorts (fun _ : PUnit.{u+1} => O) .unit

/-- A cycle through the numbered ports at each vertex of one open piece. -/
def slotTurn {n : O.Vertex → ℕ} (num : ∀ v, O.Ports v ≃ Fin (n v)) : Perm ((O.Edge × Bool) ⊕ S) :=
  O.localDarts.permCongr (Equiv.sigmaCongrRight fun v => (num v).symm.permCongr (finRotate _))

theorem slotTurn_port {n : O.Vertex → ℕ} (num : ∀ v, O.Ports v ≃ Fin (n v))
    (v : O.Vertex) (p : O.Ports v) :
    O.slotTurn num (O.localDarts ⟨v,p⟩) = O.localDarts ⟨v,(num v).symm (finRotate _ (num v p))⟩ := by
  simp [slotTurn]

private theorem rotate_cast {n m : ℕ} (h : n = m) (i : Fin n) :
    (finCongr h).symm (finRotate _ (finCongr h i)) = finRotate n i := by
  subst m
  rfl

/-- Replacing a slot count by an equal natural number preserves the turn. -/
theorem slotTurn_finCongr {n m : O.Vertex → ℕ} (num : ∀ v, O.Ports v ≃ Fin (n v))
    (hm : ∀ v, n v = m v) :
    O.slotTurn (fun v => (num v).trans (finCongr (hm v))) = O.slotTurn num := by
  ext a
  obtain ⟨⟨v,p⟩,rfl⟩ := O.localDarts.surjective a
  simp only [slotTurn_port, Equiv.trans_apply, Equiv.symm_trans_apply, rotate_cast]

end OpenPiece

/-- The assembly's occurrence rotation is the rotation of the single numbered piece. -/
theorem StubPairing.pieceTurn_eq_slotTurn {J : Type u} {T : J → Type u} [∀ j, Fintype (T j)]
    (P : ∀ j, OpenPiece (T j)) (num : StubPairing.PieceNumbering P) (j : J) :
    StubPairing.pieceTurn P num j = (P j).slotTurn (num j) := by
  have he : StubPairing.piecePorts P j = (P j).localDarts := by
    ext ⟨v,p⟩
    cases p <;> rfl
  unfold StubPairing.pieceTurn OpenPiece.slotTurn
  rw [he]

end PortGraph

namespace PlanarPatch.TrivalentTree

open PortGraph

variable {K V : Type*} {S : Type} {d : V → ℕ} {q : ℕ} (t : TrivalentTree K d q)
    (h : [] ∈ t.branchAddresses) (e : t.Stub ≃ S)

/-- The literal trivalent incidence piece with its boundary given original names. -/
def namedPiece : OpenPiece S where
  Vertex := t.Role
  Edge := t.InternalWire
  graph := t.internalGraph
  attach := t.attach h ∘ e.symm

private theorem namedPiece_localDarts (v : t.Role) (p : (t.namedPiece h e).Ports v) :
    (t.namedPiece h e).localDarts ⟨v,p⟩ = t.nameEnds e ((t.namedDartEquiv h e.symm v) p).val := by
  cases p with
  | inl p => rfl
  | inr p =>
    change Sum.inr p.val = Sum.inr (e (e.symm p.val))
    rw [e.apply_symm_apply]

/-- Turning to the successor of the numbered slot in the assembly is the
positive turn in the trivalent tree's named contour. -/
theorem slotTurn_eq_namedTurn :
    (t.namedPiece h e).slotTurn (t.namedSlotEquiv h e.symm) = t.namedTurn h e := by
  ext a
  obtain ⟨⟨v,p⟩,rfl⟩ := (t.namedPiece h e).localDarts.surjective a
  obtain ⟨i,rfl⟩ := (t.namedSlotEquiv h e.symm v).symm.surjective p
  let n : (v : (t.namedPiece h e).Vertex) → (t.namedPiece h e).Ports v ≃ Fin 3 :=
    t.namedSlotEquiv h e.symm
  change (t.namedPiece h e).slotTurn n ((t.namedPiece h e).localDarts ⟨v, (n v).symm i⟩) =
    t.namedTurn h e ((t.namedPiece h e).localDarts ⟨v, (n v).symm i⟩)
  rw [(t.namedPiece h e).slotTurn_port n v ((n v).symm i), Equiv.apply_symm_apply]
  rw [t.namedPiece_localDarts h e v ((n v).symm (finRotate _ i)),
    t.namedPiece_localDarts h e v ((n v).symm i), ← nameEnds_turn]
  exact congrArg (t.nameEnds e) (t.positiveTurn_namedSlot h e.symm v i).symm

end PlanarPatch.TrivalentTree

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.RecordContourSmallReturn
section
/-! # Boundary of the one-role replacement

Every dart of a direct term is an old named stub. Its vertex ports are numbered
in contour order, so one turn already reaches the next stub in the old word.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

namespace PortGraph.PatchShape
open ReplacementTemplate PlanarSurgery

variable {K : ℕ} (R : PatchShape K)

/-- The direct term turns through the named stubs in their old contour order. -/
def singleTurn : Perm ((Empty × Bool) ⊕ R.Stub) :=
  Equiv.sumCongr (.refl _) R.contourStubWord.formPerm

/-- Cross all internal wires in the one-role term. -/
def singleMate : Perm ((Empty × Bool) ⊕ R.Stub) :=
  Equiv.sumCongr PortGraph.cross (.refl _)

@[simp] theorem singleMate_eq_one : R.singleMate = 1 := by
  apply Equiv.ext
  rintro (⟨e,_⟩ | s)
  · exact e.elim
  · rfl

private theorem contourStubWord_successor (hc : R.InternallyConnected)
    (i : Fin (Fintype.card R.Stub)) :
    R.contourStubWord.formPerm (R.contourStubEquiv hc i) =
      R.contourStubEquiv hc (finRotate _ i) := by
  rw [R.contourStubWord_eq_ofFn hc, List.ofFn_eq_map,
    formPerm_map_apply _ (R.contourStubEquiv hc).injective,
    ← (finRange_boundary _).turn i (List.mem_finRange i)]

/-- The single role's actual local port numbering gives the stated boundary turn. -/
theorem singleTurn_numbered (hc : R.InternallyConnected) :
    ((singleRole (fun s : R.Stub => s.val.side)).piece).slotTurn
      (singleNumbering _ (R.contourStubEquiv hc).symm) = R.singleTurn := by
  let O := (singleRole (fun s : R.Stub => s.val.side)).piece
  let num : (v : O.Vertex) → O.Ports v ≃ Fin (Fintype.card R.Stub) :=
    singleNumbering (fun s : R.Stub => s.val.side) (R.contourStubEquiv hc).symm
  apply Equiv.ext
  intro d
  obtain ⟨⟨v,p⟩,rfl⟩ := O.localDarts.surjective d
  obtain ⟨i,rfl⟩ := (num v).symm.surjective p
  change O.slotTurn num (O.localDarts ⟨v,(num v).symm i⟩) = _
  rw [OpenPiece.slotTurn_port, Equiv.apply_symm_apply]
  exact congrArg Sum.inr (R.contourStubWord_successor hc i).symm

/-- The contour has one orbit whenever there are any darts. -/
theorem singleContour_sameCycle (hc : R.InternallyConnected) (x y : (Empty × Bool) ⊕ R.Stub) :
    (R.singleTurn * R.singleMate).SameCycle x y := by
  rw [singleMate_eq_one, mul_one]
  rcases x with ⟨e,_⟩ | x
  · exact e.elim
  rcases y with ⟨e,_⟩ | y
  · exact e.elim
  have hb : IsBoundary R.contourStubWord.formPerm R.contourStubWord :=
    ⟨R.contourStubWord_nodup, fun _ _ => rfl⟩
  exact semiconj_perm_sameCycle (j := Sum.inr) (fun _ => rfl)
    (hb.sameCycle (R.mem_contourStubWord hc x) (R.mem_contourStubWord hc y))

/-- The empty forest removes no vertex cycles and has no moved darts. -/
theorem singleContour_cost :
    2 * (cycles R.singleTurn - cycles (R.singleTurn * R.singleMate)) =
      (R.singleMate.support.card : ℤ) := by simp

/-- Every stub is marked, so this cover also handles the dartless direct term. -/
theorem singleContour_covers :
    Covers (R.singleTurn * R.singleMate) (.inr : R.Stub ↪ (Empty × Bool) ⊕ R.Stub) := by
  rintro (⟨e,_⟩ | s)
  · exact e.elim
  · exact ⟨s, .rfl⟩

/-- The first positive return word at a direct term agrees with the record. -/
theorem singleContour_onStubs
    (cover : Covers (R.singleTurn * R.singleMate) (.inr : R.Stub ↪ (Empty × Bool) ⊕ R.Stub)) :
    onStubs _ _ cover = R.contourStubWord.formPerm := by
  apply Equiv.ext
  intro s
  exact firstStub_mark _ _ cover (R.contourStubWord.formPerm s)

end PortGraph.PatchShape

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.RecordContourReturnForest
section
/-! # The record contour on the assembled piece's port names

Reading a port name identifies the internal wire pairing with the opposite
in the record. Relabeling the vertex and forest permutations therefore gives
the same boundary walk and cycle cost in the assembly coordinates.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

namespace PortGraph.PatchShape

variable {K : ℕ} (R : PatchShape K)

/-- The recorded port rotation in internal wire and stub coordinates. -/
def pieceContourTurn : Perm ((R.toPiece.Edge × Bool) ⊕ R.Stub) :=
  R.endEquiv.symm.permCongr R.contourTurn

/-- The retained internal wire pairing in the piece coordinates. -/
def pieceForest : Perm ((R.toPiece.Edge × Bool) ⊕ R.Stub) :=
  R.endEquiv.symm.permCongr (swaps R.contourForest)

@[simp] theorem endEquiv_pieceContourTurn (x : (R.toPiece.Edge × Bool) ⊕ R.Stub) :
    R.endEquiv (R.pieceContourTurn x) = R.contourTurn (R.endEquiv x) :=
  R.endEquiv.apply_symm_apply _

@[simp] theorem endEquiv_pieceForest (x : (R.toPiece.Edge × Bool) ⊕ R.Stub) :
    R.endEquiv (R.pieceForest x) = swaps R.contourForest (R.endEquiv x) :=
  R.endEquiv.apply_symm_apply _

@[simp] theorem endEquiv_pieceContour (x : (R.toPiece.Edge × Bool) ⊕ R.Stub) :
    R.endEquiv ((R.pieceContourTurn * R.pieceForest) x) = R.contourPerm (R.endEquiv x) := by
  simp only [mul_apply, endEquiv_pieceContourTurn, endEquiv_pieceForest, contourPerm]

theorem endEquiv_insideMate (x : (R.toPiece.Edge × Bool) ⊕ R.Stub) :
    R.endEquiv (Equiv.sumCongr PortGraph.cross (Equiv.refl _) x) = R.opposite (R.endEquiv x) := by
  rcases x with ⟨e,(_|_)⟩ | s
  · rfl
  · exact (R.involutive e.val).symm
  · exact s.property.symm

/-- In a family of assembled records, the right-hand alternative is the action
of `StubPairing.insideMate` for this occurrence. -/
theorem pieceForest_sub (x : (R.toPiece.Edge × Bool) ⊕ R.Stub) :
    R.pieceForest x = x ∨ R.pieceForest x = Equiv.sumCongr PortGraph.cross (Equiv.refl _) x := by
  rcases R.contourForest_sub (R.endEquiv x) with h | h
  · exact Or.inl (R.endEquiv.injective ((R.endEquiv_pieceForest x).trans h))
  · exact Or.inr (R.endEquiv.injective ((R.endEquiv_pieceForest x).trans
      (h.trans (R.endEquiv_insideMate x).symm)))

/-- The relabeling identifies the support with the same set of numbered ports. -/
theorem pieceForest_support_card :
    R.pieceForest.support.card = (swaps R.contourForest).support.card := by
  apply Finset.card_bij' (fun x _ => R.endEquiv x) (fun y _ => R.endEquiv.symm y)
  · intro x hx
    exact mem_support.mpr (fun h => mem_support.mp hx
      (R.endEquiv.injective ((R.endEquiv_pieceForest x).trans h)))
  · intro y hy
    refine mem_support.mpr (fun h => mem_support.mp hy ?_)
    simpa only [endEquiv_pieceForest, apply_symm_apply] using congrArg R.endEquiv h
  · exact fun x _ => R.endEquiv.symm_apply_apply x
  · exact fun y _ => R.endEquiv.apply_symm_apply y

/-- Merging vertex cycles into the piece contours costs half the forest support. -/
theorem pieceForest_cycle_cost :
    2 * (cycles R.pieceContourTurn - cycles (R.pieceContourTurn * R.pieceForest)) =
      (R.pieceForest.support.card : ℤ) := by
  rw [cycles_equiv _ _ R.endEquiv R.endEquiv_pieceContourTurn,
    cycles_equiv _ _ R.endEquiv R.endEquiv_pieceContour, R.pieceForest_support_card]
  exact R.contourForest_cycle_cost

end PortGraph.PatchShape

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.RecordContourReturn
section
/-! # First return of a numbered record in assembly coordinates

An assembly dart records its wire end or its stub name. Transporting the old
contour along that identification preserves its orientation. The literal first
return on the right summand is the cycle on the recorded list of stub names.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

namespace PortGraph.PatchShape

open PlanarSurgery
variable {K : ℕ} (R : PatchShape K)

theorem pieceContour_step (x : R.Dart) :
    R.endEquiv.symm (R.contourPerm x) = (R.pieceContourTurn * R.pieceForest) (R.endEquiv.symm x) := by
  simp [pieceContourTurn, pieceForest, contourPerm, Equiv.permCongr_apply, mul_apply]

/-- The assembled piece still has a single contour, with closing ports identified by name. -/
theorem pieceContour_sameCycle (hc : R.InternallyConnected) (x y : (R.Wire × Bool) ⊕ R.Stub) :
    (R.pieceContourTurn * R.pieceForest).SameCycle x y := by
  obtain ⟨a, rfl⟩ := R.endEquiv.symm.surjective x
  obtain ⟨b, rfl⟩ := R.endEquiv.symm.surjective y
  exact semiconj_perm_sameCycle R.pieceContour_step (R.contourPerm_sameCycle hc a b)

theorem pieceContour_covers (hc : R.InternallyConnected) (h : Nonempty R.Stub) :
    Covers (R.pieceContourTurn * R.pieceForest) Function.Embedding.inr :=
  fun x => ⟨h.some, R.pieceContour_sameCycle hc x _⟩

private theorem read_endEquiv (x : R.Dart) :
    ((R.endEquiv.symm x).getRight?).map Subtype.val = Option.guard (fun x => decide (R.opposite x = x)) x := by
  obtain ⟨z, rfl⟩ := R.endEquiv.surjective x
  rw [Equiv.symm_apply_apply]
  rcases z with ⟨e, (_ | _)⟩ | s
  · change none = Option.guard _ e.val
    simp [Option.guard, e.property.1]
  · change none = Option.guard _ (R.opposite e.val)
    have hne : R.opposite (R.opposite e.val) ≠ R.opposite e.val := by
      rw [R.involutive]
      exact e.property.1.symm
    simp [Option.guard, hne]
  · change some s.val = Option.guard _ s.val
    simp [Option.guard, s.property]

/-- Dropping the wire summand from the transported contour recovers the recorded names. -/
theorem pieceContour_read_word :
    (R.contourWord.map R.endEquiv.symm).filterMap Sum.getRight? = R.contourStubWord := by
  apply List.map_injective_iff.2 Subtype.val_injective
  rw [R.contourStubWord_values, List.filterMap_map, List.map_filterMap, ← List.filterMap_eq_filter]
  apply congrArg (fun f => List.filterMap f R.contourWord)
  funext x
  exact R.read_endEquiv x

/-- The positive first return on named stubs in the old assembled piece is
exactly the cyclic permutation of the canonical filtered word. -/
theorem pieceContour_onStubs (hc : R.InternallyConnected)
    (cover : Covers (R.pieceContourTurn * R.pieceForest) Function.Embedding.inr) :
    onStubs (R.pieceContourTurn * R.pieceForest) Function.Embedding.inr cover = R.contourStubWord.formPerm := by
  have h := R.contourWord_isBoundary.map _ R.endEquiv.symm.injective R.pieceContour_step
  have hr : Function.IsPartialInv (Sum.inr : R.Stub → (R.Wire × Bool) ⊕ R.Stub) Sum.getRight? := by
    intro s d
    exact Sum.getRight?_eq_some_iff.trans eq_comm
  have h' := onStubs_boundary_of_read _ Function.Embedding.inr cover _ hr h
  have hword := Eq.mp (congrArg (IsBoundary (onStubs _ _ cover)) R.pieceContour_read_word) h'
  exact Equiv.ext fun s => hword.turn _ (R.mem_contourStubWord hc s)

end PortGraph.PatchShape

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.OldAssemblyForest
section
/-! # The forest and stub order of the reconstructed old map

The rotation of the old numbered map agrees with the rotation read in each
record. Its forest consists of the wires retained by the recorded Kruskal
order. Thus its returns to the stubs use the recorded positive boundary word.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace PortGraph.PatchRecord

variable {J A : Type} {K : ℕ} (R : J → PatchRecord K A)
    (connected : ∀ j, (R j).shape.InternallyConnected)

/-- Disk contours obtained from the sorted old records and their internal wires. -/
def diskData : StubPairing.PieceDiskData (pieces R) where
  turn j := (R j).shape.pieceContourTurn
  forest j := (R j).shape.pieceForest
  subpair j := (R j).shape.pieceForest_sub
  oneBoundary j := (R j).shape.pieceContour_sameCycle (connected j)
  cost j := by
    have h := (R j).shape.pieceForest_cycle_cost
    simp only [HyperbolicObstruction.PictureSwitch.cycles_eq_card_classes] at h ⊢
    convert! h using 1
    congr 3
    exact Subsingleton.elim _ _

theorem diskData_stubTurn (live : ∀ j, Nonempty (R j).shape.Stub) (j : J) :
    (diskData R connected).stubTurn (pieces R) live j = (R j).shape.contourStubWord.formPerm :=
  (R j).shape.pieceContour_onStubs (connected j) _

variable (C : StubPairing (fun j => (R j).shape.Stub)) [Fintype J]
    (r : vertices R) (hc : (graph R C).ConnectedFrom r)

/-- The reconstructed old map uses these same local rotations, including at
the original ends of cut wires. -/
theorem diskData_asMap_turn (x : C.Edge (pieces R) × Bool) :
    C.dartEquiv (pieces R) ((asMap R C r hc).num.turn x) =
      Equiv.sigmaCongrRight (diskData R connected).turn (C.dartEquiv (pieces R) x) :=
  dartEquiv_asMap_turn R C r hc x

end PortGraph.PatchRecord

end

end SpectralBooks
end LinearAlgebra
end OAI
end
end
end

-- PART OAI.SpectralParts.P34
section


-- MODULE OAI.Fused.B0333
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.Midpoint
section
/-! # Midpoint comparison in a spectral geodesic space

The blow-up at a midpoint supplies opposite rays and a third ray. The quadratic
distance law on its two sectors gives the midpoint inequality. At equality the
two original equal-parameter separation ratios already attained their infima.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open HyperbolicObstruction Set CurvatureBlowup

variable {X : Type*} [MetricSpace X]

/-- The midpoint estimate and its equality case for three segments out of a
midpoint, using the quadratic sector law in its pointed blow-up. -/
theorem midpoint_comparison_of_quadratic_blowup
    (hB : RadialBusemann X) {m x y z : X} (hsec : QuadraticRaySectors (Space m))
    {a b w : ℝ → X} (ha : IsSegment a m x) (hb : IsSegment b m y) (hw : IsSegment w m z)
    (hmx : dist m x = dist x y / 2) (hmy : dist m y = dist x y / 2) :
    2 * dist z m ^ 2 + dist x y ^ 2 / 2 ≤ dist z x ^ 2 + dist z y ^ 2 ∧
    (2 * dist z m ^ 2 + dist x y ^ 2 / 2 = dist z x ^ 2 + dist z y ^ 2 →
      ∀ s ∈ Icc (0 : ℝ) 1,
        dist (a s) (w s) = s * dist x z ∧ dist (b s) (w s) = s * dist y z) := by
  obtain ⟨c, hc, hcx, hcr, hcw⟩ := dist_pair hB ha hw
  obtain ⟨d, hd, hdy, hdr, hdw⟩ := dist_pair hB hb hw
  have hop (T : ℝ) (hT : 0 < T) : dist (ray ha T) (ray hb T) = 2 * T * dist m x := by
    rw [dist_opposite ha hb (fun _ hs ↦ opposite_segment_separation ha hb (by linarith) hs) hT.le]
    rw [hmx]
    ring
  have poly {p : X} {r : ℝ → X} (hr : IsSegment r m p) {e : ℝ}
      (he : ∀ t, 0 ≤ t → dist (ray hr t) (ray hw t) = t * e) :=
    hsec (ray hr) (ray hw) (dist m p) (dist m z) e (ray_zero hr hw)
      (fun _ _ hs ht ↦ dist_same hr hs ht) (fun _ _ hs ht ↦ dist_same hw hs ht) he
  have hbpoly := poly hb hdw
  rw [show dist m y = dist m x by linarith] at hbpoly
  have hmid := midpoint_bound_of_opposite_sectors (ray ha) (ray hb) (ray hw 1)
    (dist m x) (dist m z) c d hop (poly ha hcw) hbpoly
  rw [hmx] at hmid
  rw [dist_comm z m, dist_comm z x, dist_comm z y]
  have hc₂ := (sq_le_sq₀ hc dist_nonneg).mpr hcx
  have hd₂ := (sq_le_sq₀ hd dist_nonneg).mpr hdy
  refine ⟨by linarith, ?_⟩
  intro heq s hs
  have hceq : c = dist x z := by nlinarith
  have hdeq : d = dist y z := by nlinarith
  subst c d
  rcases eq_or_lt_of_le hs.1 with rfl | hspos
  · simp [ha.1, hb.1, hw.1]
  · exact ⟨le_antisymm (hB m x z a w ha hw s hs)
        (by simpa [mul_comm] using (le_div_iff₀ hspos).mp (hcr s ⟨hspos, hs.2⟩)),
      le_antisymm (hB m y z b w hb hw s hs)
        (by simpa [mul_comm] using (le_div_iff₀ hspos).mp (hdr s ⟨hspos, hs.2⟩))⟩

/-- Quadratic sectors at every tangent midpoint give the CAT(0) inequality
on every whole geodesic segment. -/
theorem catZero_of_quadratic_blowups (g : IsGeodesic X) (hB : RadialBusemann X)
    (hsec : ∀ o : X, QuadraticRaySectors (Space o)) : CATZero X := by
  apply catZero_of_segment_midpoint g
  intro γ x y hγ z
  let m := γ (1 / 2)
  have ht : (1 / 2 : ℝ) ∈ Icc 0 1 := by norm_num
  have hmx : dist m x = dist x y / 2 := by
    rw [dist_comm]
    simpa [m, div_eq_mul_inv, mul_comm] using hγ.dist_from_source ht
  have hmy : dist m y = dist x y / 2 := by
    have h := hγ.2.2 _ ht 1 (by norm_num)
    rw [hγ.2.1] at h
    norm_num at h
    simpa [m, div_eq_mul_inv, mul_comm] using h
  obtain ⟨a, ha⟩ := g m x
  obtain ⟨b, hb⟩ := g m y
  obtain ⟨w, hw⟩ := g m z
  have h := (midpoint_comparison_of_quadratic_blowup hB (hsec m) ha hb hw hmx hmy).1
  change dist z m ^ 2 ≤ _
  linarith

end SpectralBooks
end LinearAlgebra
end OAI
end

-- SOURCE OAI.LinearAlgebra.SpectralBooks.Rigidity
section
/-! # From shifted crossing costs to spectral curvature

The shifted crossing bounds imply rigidity of the norm on every finite-dimensional
spectral normed patch. Applying rigidity to tangent sectors gives CAT(0) for
a geodesic spectral space satisfying Busemann comparison together with its blow-ups.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open HyperbolicObstruction

/-- The two crossed placements force the norm to come from a real inner product. -/
theorem ShiftedCrossingCost.innerProductSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (cost : ShiftedCrossingCost E) :
    Nonempty (InnerProductSpace ℝ E) := by
  cases subsingleton_or_nontrivial E with
  | inl h =>
    refine ⟨InnerProductSpace.ofNorm ℝ (fun a b ↦ ?_)⟩
    simp [Subsingleton.elim a 0, Subsingleton.elim b 0]
  | inr h =>
    apply innerProductSpace_of_dualBallParallelogramLe
    exact fun t u ht hu ↦ dualBall_crossingBound_of_smooth t u
      (fun _ _ _ _ hx hy hf hg ↦ cost.smooth_dual hx hy hf hg ht hu)

/-- A common start in Busemann's four-endpoint estimate gives radial contraction. -/
theorem SectorBusemann.radial {X : Type*} [MetricSpace X]
    (hB : SectorBusemann X) : RadialBusemann X := by
  intro o x y a b ha hb t ht
  have hf {p : X} {r : ℝ → X} (hr : IsSegment r o p) : SectorFraction o p (r t) t := by
    refine ⟨hr.dist_from_source ht, ?_⟩
    have hh := hr.2.2 t ht 1 (by norm_num)
    simpa [hr.2.1, abs_of_nonpos (sub_nonpos.mpr ht.2)] using hh
  simpa using hB o x o y (a t) (b t) t ht (hf ha) (hf hb)

variable {K X : Type*} [Field K] [MetricSpace X]

/-- A positively scaled realization of each finite configuration suffices for
norm rigidity in a spectral space, given the two-cut asymptotic price comparison. -/
theorem SpectralPlacementPrices.normRigidity_of_shiftedCost
    (P : SpectralPlacementPrices K X)
    (hc : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
      SpectralPlacementPrices K E → ShiftedCrossingCost E) : ScaledSectorNormRigidity X := by
  intro E _ _ _ h
  obtain ⟨Q⟩ := spectralPrices_of_finite_scaled_models h P
  exact (hc E Q).innerProductSpace

/-- Whole-segment comparison follows from the crossed-wire cost test in each normed
space and Busemann convexity both in the space and in its infinitesimal rescalings. -/
theorem SpectralPlacementPrices.catZero_of_shiftedCost (P : SpectralPlacementPrices K X)
    (g : IsGeodesic X) (hB : SectorBusemann X)
    (hB' : ∀ o : X, SectorBusemann (CurvatureBlowup.Space o))
    (hc : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
      SpectralPlacementPrices K E → ShiftedCrossingCost E) : CATZero X := by
  apply catZero_of_quadratic_blowups g hB.radial
  intro o
  apply quadraticRaySectors_of_normRigidity (CurvatureBlowup.isGeodesic g o) (hB' o)
  intro E _ _ _ hE
  let Q := Book.blowupSpectralPrices CurvatureBlowup.ultrafilter CurvatureBlowup.scale_pos o P
  obtain ⟨R⟩ := hE.spectralPrices Q
  exact (hc E R).innerProductSpace

end SpectralBooks
end LinearAlgebra
end OAI
end

-- SOURCE OAI.LinearAlgebra.SpectralBooks.SectorEquality
section
/-! # The equality case of the squared midpoint inequality -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open HyperbolicObstruction Set

variable {X : Type*} [MetricSpace X]

/-- The closed sector spanned by two segments of unit parameter length has
Euclidean distances, with all coefficients fixed by the distances at the vertices. -/
def EuclideanSegmentSector (g : IsGeodesic X) (a b : ℝ → X) (m x z : X) : Prop :=
  ∀ p ∈ sectorDomain (Icc 0 1), ∀ q ∈ sectorDomain (Icc 0 1),
    dist (sectorMap g a b p) (sectorMap g a b q) ^ 2 =
      (p.1-q.1)^2 * dist m x ^ 2 + (p.2-q.2)^2 * dist m z ^ 2 +
      (p.1-q.1)*(p.2-q.2)*(dist m x ^ 2 + dist m z ^ 2 - dist x z ^ 2)

/-- At equality in the squared midpoint inequality, both sectors between the
midpoint-to-endpoint segments and the segment to the third point are Euclidean.
The conclusion also covers zero-length and collinear sides. -/
theorem euclideanSegmentSectors_of_midpoint_equality (g : IsGeodesic X)
    (hB : SectorBusemann X) (hX : ScaledSectorNormRigidity X)
    {m x y z : X} (hsec : QuadraticRaySectors (CurvatureBlowup.Space m))
    {a b w : ℝ → X} (ha : IsSegment a m x) (hb : IsSegment b m y) (hw : IsSegment w m z)
    (hmx : dist m x = dist x y / 2) (hmy : dist m y = dist x y / 2)
    (hsharp : 2 * dist z m ^ 2 + dist x y ^ 2 / 2 = dist z x ^ 2 + dist z y ^ 2) :
    EuclideanSegmentSector g a w m x z ∧ EuclideanSegmentSector g b w m y z := by
  have h := (midpoint_comparison_of_quadratic_blowup hB.radial hsec ha hb hw hmx hmy).2 hsharp
  have oneSector {u : X} {r : ℝ → X} (hr : IsSegment r m u)
      (hsep : ∀ t ∈ Icc (0 : ℝ) 1, dist (r t) (w t) = t * dist u z) :
      EuclideanSegmentSector g r w m u z := by
    intro p hp q hq
    exact sectorMap_triangle_dist_sq g hB hX zero_lt_one hr.2.2 hw.2.2
      (fun t ht ↦ (hsep t ht).trans (mul_comm _ _)) hp hq
  exact ⟨oneSector ha fun t ht ↦ (h t ht).1, oneSector hb fun t ht ↦ (h t ht).2⟩

end SpectralBooks
end LinearAlgebra
end OAI
end

-- SOURCE OAI.LinearAlgebra.SpectralBooks.Curvature
section
/-! # Curvature of geodesic spectral spaces from the integral crossing identity -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open HyperbolicObstruction

variable {K X : Type*} [Field K] [MetricSpace X]

/-- The two rank bounds for the shifted crossing suffice for the whole CAT(0)
comparison in any geodesic space carrying spectral prices over the field. -/
theorem SpectralPlacementPrices.catZero_of_asymptoticFactorizations
    (P : SpectralPlacementPrices K X) (g : IsGeodesic X)
    (hc : ShiftedCrossing.AsymptoticFactorizations K) : CATZero X := by
  apply P.catZero_of_shiftedCost g P.sectorBusemann _
    (fun _ _ _ _ Q ↦ hc.shiftedCrossingCost Q)
  exact fun o ↦ (Book.blowupSpectralPrices CurvatureBlowup.ultrafilter CurvatureBlowup.scale_pos o
    P).sectorBusemann

/-- Entrywise stabilization of the integral fermion identity gives CAT(0) in
every characteristic, via integral matrix factorizations on the two cuts. -/
theorem SpectralPlacementPrices.catZero_of_truncatedIdentity
    (P : SpectralPlacementPrices K X) (g : IsGeodesic X)
    (hc : Fermion.TruncatedIdentity) : CATZero X :=
  P.catZero_of_asymptoticFactorizations g (Fermion.asymptoticFactorizations_of_truncated hc K)

end SpectralBooks
end LinearAlgebra
end OAI
end

-- SOURCE OAI.LinearAlgebra.SpectralBooks.SpectralAxisExtension
section
/-!
# Spectral axis extensions from curvature

The finite midpoint-extension theorem realizes each normalized point in one
complete geodesic spectral space. Curvature of that space suffices for
axis rigidity. Busemann convexity holds for its wires and for rescaled wires
in each blow-up, so the shifted crossing estimate supplies that curvature.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open SiteTensor HyperbolicObstruction

/-- The geodesic extension at scale one preserves the original normalized
point on every tensor on the marked sites. -/
theorem hasSpectralAxisExtensions_of_curvature (K : Type*) [Field K]
    (curv : ∀ (X : Type) [MetricSpace X] [CompleteSpace X], SpectralPlacementPrices K X →
      IsGeodesic X → CATZero X) (D : ℕ) : HasSpectralAxisExtensions.{0} K D := by
  intro φ
  obtain ⟨X, metric, P, y, hc, hg, _, hp⟩ :=
    SpectralPlacementPrices.realize_finite_point_geodesic φ 1 zero_le_one
  let := metric
  let := hc
  refine ⟨X, metric, curv X P hg, P, y, ?_⟩
  intro T _
  have hclass := ofRaw_eq_iff.mpr (Raw.group_id_equivalent T)
  simpa only [Function.comp_id, rawLogPrice, one_mul, hclass] using hp T id

/-- Shifted crossing costs force the curvature needed by every axis
extension. The same synchronized wire estimate applies in each blow-up. -/
theorem hasSpectralAxisExtensions_of_shiftedCost (K : Type*) [Field K]
    (cost : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
      SpectralPlacementPrices K E → ShiftedCrossingCost E)
    (D : ℕ) : HasSpectralAxisExtensions.{0} K D := by
  apply hasSpectralAxisExtensions_of_curvature
  intro X _ _ P hg
  apply P.catZero_of_shiftedCost hg P.sectorBusemann _ cost
  intro o
  exact (Book.blowupSpectralPrices CurvatureBlowup.ultrafilter CurvatureBlowup.scale_pos o P).sectorBusemann

universe u

/-- Reduction of the characteristic-wise conclusion to shifted crossing
cost, the Student test for spectral flats, and border stretch for profiled
shortenings. All finite-point extensions are constructed over the same field. -/
theorem characteristicAlternative_of_shiftedCost (K : Type*) [Field K] (p : ℕ) [CharP K p]
    (cost : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
      SpectralPlacementPrices K E → ShiftedCrossingCost E)
    (flatTest : ∀ D : ℕ, 2 ≤ D → Nonempty (SpectralPlacementPrices K (EuclideanSpace ℝ (Fin D))) →
      StudentMatrixTest K D)
    (borderStretch : ∀ D : ℕ, 2 ≤ D → Crossing.HasProfileShortening K D →
      ∃ ε : ℝ, 0 < ε ∧ SignedWitnessHardness K ε) : CharacteristicAlternative.{u} p :=
  characteristicAlternative_of_spectral_extensions K p
    (fun D _ => hasSpectralAxisExtensions_of_shiftedCost K cost D) flatTest borderStretch

end SpectralBooks
end LinearAlgebra
end OAI
end

-- SOURCE OAI.LinearAlgebra.SpectralBooks.Theorem
section
/-! # Shifted crossings, norm rigidity and spectral CAT(0) extensions -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open HyperbolicObstruction

namespace Fermion

/-- Integral shifted crossing identity on every finite state entry. -/
theorem truncatedIdentity : TruncatedIdentity :=
  truncatedIdentity_of_laurent laurentCrossingIdentity

/-- The integral factorization yields the two shifted crossing ranks over every field. -/
theorem asymptoticFactorizations (K : Type*) [Field K] : ShiftedCrossing.AsymptoticFactorizations K :=
  asymptoticFactorizations_of_truncated truncatedIdentity K

end Fermion

universe u
variable {K : Type*} [Field K] {X : Type u} [MetricSpace X]

/-- Realizing each finite subset of one nonempty open patch up to scale
forces the norm to be induced by an inner product (the manuscript's norm rigidity lemma). -/
theorem HasFiniteSpectralRealizationsOn.innerProductSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} (h : HasFiniteSpectralRealizationsOn K U) (hne : U.Nonempty) (ho : IsOpen U) :
    Nonempty (InnerProductSpace ℝ E) := by
  obtain ⟨Q⟩ := (h.univ_of_open hne ho).prices
  exact ((Fermion.asymptoticFactorizations K).shiftedCrossingCost Q).innerProductSpace

/-- Each finite-dimensional normed space whose finite configurations occur up to scale
in a spectral space has a norm induced by an inner product. -/
theorem SpectralPlacementPrices.normRigidity (P : SpectralPlacementPrices K X) :
    ScaledSectorNormRigidity X :=
  P.normRigidity_of_shiftedCost (fun _ _ _ _ Q ↦ (Fermion.asymptoticFactorizations K).shiftedCrossingCost Q)

/-- The squared midpoint inequality and its whole-segment CAT(0) consequence
hold in any geodesic spectral space over an arbitrary field. -/
theorem SpectralPlacementPrices.catZero (P : SpectralPlacementPrices K X) (g : IsGeodesic X) :
    CATZero X :=
  P.catZero_of_truncatedIdentity g Fermion.truncatedIdentity

/-- Equality in the squared midpoint inequality forces both sectors in the
original spectral space to have the distances of their Euclidean models. -/
theorem SpectralPlacementPrices.sectors_of_midpoint_equality (P : SpectralPlacementPrices K X)
    (g : IsGeodesic X) {m x y z : X} {a b w : ℝ → X}
    (ha : IsSegment a m x) (hb : IsSegment b m y) (hw : IsSegment w m z)
    (hmx : dist m x = dist x y / 2) (hmy : dist m y = dist x y / 2)
    (hsharp : 2 * dist z m ^ 2 + dist x y ^ 2 / 2 = dist z x ^ 2 + dist z y ^ 2) :
    EuclideanSegmentSector g a w m x z ∧ EuclideanSegmentSector g b w m y z := by
  let Q := Book.blowupSpectralPrices CurvatureBlowup.ultrafilter CurvatureBlowup.scale_pos m P
  apply euclideanSegmentSectors_of_midpoint_equality g P.sectorBusemann P.normRigidity _
    ha hb hw hmx hmy hsharp
  apply quadraticRaySectors_of_normRigidity (CurvatureBlowup.isGeodesic g m) Q.sectorBusemann
  intro E _ _ _ model
  obtain ⟨R⟩ := model.spectralPrices Q
  exact ((Fermion.asymptoticFactorizations K).shiftedCrossingCost R).innerProductSpace

/-- A spectral space has a complete CAT(0) extension preserving all its placement prices. -/
theorem SpectralPlacementPrices.exists_complete_catZero_extension (P : SpectralPlacementPrices K X) :
    ∃ (Y : Type u) (_ : MetricSpace Y) (Q : SpectralPlacementPrices K Y),
      Nonempty (PriceEmbedding P Q) ∧ CompleteSpace Y ∧ CATZero Y := by
  obtain ⟨Y, met, Q, e, hY, hg⟩ := P.exists_complete_geodesic_extension_unpointed
  exact ⟨Y, met, Q, e, hY, Q.catZero hg⟩

end SpectralBooks
end LinearAlgebra
end OAI
end

-- SOURCE OAI.LinearAlgebra.SpectralBooks.FinitePlaneCriterion
section
/-!
# The plane side of the spectral tree-or-plane alternative

The four-point defect is measured at an actual normalized point of the
finite-party tensor spectrum. Its complete geodesic realization is CAT(0).
The geometric non-tree implication produces a Euclidean spectral plane, and
the price of every fixed tensor is convex in the tuple of all its positions.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open SiteTensor

/-- A characteristic is on the plane side when some finite tensor spectrum in
that characteristic violates the four-point condition of a tree metric. -/
def HasNonTreeWireMetric (K : Type*) [Field K] : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J)
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (a b z w : J),
    let d := rawWireDistance φ 1
    max (d a z + d b w) (d a w + d b z) < d a b + d z w

/-- A single finite non-tree wire metric gives a jointly convex spectral
price system on the whole Euclidean plane, over its original field. -/
theorem exists_jointly_convex_spectral_plane {K : Type*} [Field K]
    (h : HasNonTreeWireMetric K) :
    ∃ P : SpectralPlacementPrices K (EuclideanSpace ℝ (Fin 2)),
      ∀ {I : Type} [Fintype I] (T : Raw.{0} I K), ConvexOn ℝ Set.univ (P.price T) := by
  obtain ⟨J, _, _, φ, a, b, z, w, hbad⟩ := h
  obtain ⟨Y, _, P, p, _, hg, hdist, _⟩ :=
    SpectralPlacementPrices.realize_finite_point_geodesic φ 1 zero_le_one
  obtain ⟨Q⟩ := spectralPlane_of_fourPointDefect P (P.catZero hg) (p a) (p b) (p z) (p w)
    (by simpa only [hdist] using hbad)
  exact ⟨Q, fun T ↦ Q.convexOn_price T⟩

end SpectralBooks
end LinearAlgebra
end OAI
end

-- SOURCE OAI.LinearAlgebra.SpectralBooks.TreeProfileShortening
section
/-! # Profile shortening in the tree case

The four corners of a unit square violate the tree four-point inequality.
The diagonal normalization transfers this strict inequality to a single
finite spectral point. Consequently the tree case lacks a spectral plane
and gives a profile shortening of the two-dimensional crossing.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open SiteTensor

noncomputable section

/-- A square of a spectral plane gives a finite non-tree wire metric over the same field. -/
theorem hasNonTreeWireMetric_of_spectralPlane {K : Type*} [Field K]
    (P : SpectralPlacementPrices K (EuclideanSpace ℝ (Fin 2))) : HasNonTreeWireMetric K := by
  let p : Fin 2 × Fin 2 ↪ EuclideanSpace ℝ (Fin 2) :=
    ⟨fun x ↦ WithLp.toLp 2 ![(x.1 : ℝ), (x.2 : ℝ)], by
      intro x y h
      apply Prod.ext <;> apply Fin.ext
      · have hx : (x.1 : ℝ) = (y.1 : ℝ) := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
        exact_mod_cast hx
      · have hx : (x.2 : ℝ) = (y.2 : ℝ) := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h
        exact_mod_cast hx⟩
  obtain ⟨φ, hpos, hprice⟩ := P.normalized_group p
  let c := P.price (Raw.diagonal (Fin 2 × Fin 2) K (Fin 2)) p
  have hc : 0 < c := hpos
  let W := Raw.diagonal (Fin 2) K (Fin 2)
  have hW : W.coeff ≠ 0 := by
    intro h
    have h0 := congrFun h (fun _ ↦ (0 : Fin 2))
    change (Raw.diagonal (Fin 2) K (Fin 2)).coeff (fun _ ↦ (0 : Fin 2)) = (0 : K) at h0
    rw [Raw.diagonal_coeff_at (0 : Fin 2)] at h0
    simp at h0
  have hdist (i j : Fin 2 × Fin 2) : c * rawWireDistance φ 1 i j = dist (p i) (p j) := by
    have h := (hprice ![i, j] W hW).symm.trans (P.wire (p ∘ ![i, j]))
    simpa only [rawWireDistance, rawLogPrice, one_mul, c, W, Function.comp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using h
  refine ⟨Fin 2 × Fin 2, inferInstance, inferInstance, φ, (0, 0), (1, 1), (0, 1), (1, 0), ?_⟩
  dsimp only
  apply (mul_lt_mul_iff_of_pos_left hc).mp
  rw [mul_max_of_nonneg _ _ hc.le]
  simp only [mul_add, hdist, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  have hx (i : Fin 2 × Fin 2) : (p i).ofLp 0 = (i.1 : ℝ) := rfl
  have hy (i : Fin 2 × Fin 2) : (p i).ofLp 1 = (i.2 : ℝ) := rfl
  norm_num [hx, hy, Real.dist_eq]
  nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num), Real.sqrt_nonneg 2]

/-- A field with exclusively tree wire metrics admits profile shortening in dimension two. -/
theorem hasProfileShortening_of_tree {K : Type*} [Field K] (tree : ¬ HasNonTreeWireMetric K) :
    Crossing.HasProfileShortening K 2 := by
  obtain ⟨m, hm, h⟩ := shortenedCrossing_of_no_flat K (D := 2) (by norm_num)
    (hasSpectralAxisExtensions_of_curvature K (fun _ _ _ P hg ↦ P.catZero hg) 2)
    (fun ⟨P⟩ ↦ tree (hasNonTreeWireMetric_of_spectralPlane P))
  exact h.hasProfileShortening (by norm_num) hm

end

end SpectralBooks
end LinearAlgebra
end OAI
end

-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteTensor.TreeFourPoint
section
/-! # The four-point condition for finite wire prices

A violation at a normalized point persists in its geodesic spectral
realization. Curvature then produces a spectral Euclidean plane.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SiteTensor

variable {K : Type*} [Field K] {I : Type} [Fintype I] [Nonempty I]

/-- On the tree side, the sum on the two crossing pairs is at most the
larger of the sums on the two side matchings. -/
theorem rawWireDistance_fourPoint_of_tree (tree : ¬ HasNonTreeWireMetric K)
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop)) (a b c d : I) :
    rawWireDistance φ 1 a c + rawWireDistance φ 1 b d ≤
      max (rawWireDistance φ 1 a b + rawWireDistance φ 1 c d)
          (rawWireDistance φ 1 a d + rawWireDistance φ 1 b c) := by
  apply le_of_not_gt
  intro h
  apply tree
  refine ⟨I, inferInstance, inferInstance, φ, a, c, b, d, ?_⟩
  simpa only [rawWireDistance_symm φ 1 c b] using h

/-- Over a field admitting no spectral Euclidean plane, the binary wire
distances of each finite normalized point satisfy the tree four-point inequality. -/
theorem rawWireDistance_fourPoint_of_no_plane
    (noPlane : ¬ Nonempty (SpectralPlacementPrices K (EuclideanSpace ℝ (Fin 2))))
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop)) (a b c d : I) :
    rawWireDistance φ 1 a c + rawWireDistance φ 1 b d ≤
      max (rawWireDistance φ 1 a b + rawWireDistance φ 1 c d)
          (rawWireDistance φ 1 a d + rawWireDistance φ 1 b c) := by
  exact rawWireDistance_fourPoint_of_tree
    (fun h ↦ noPlane ⟨(exists_jointly_convex_spectral_plane h).choose⟩) φ a b c d

/-- Absence of a spectral plane gives ordinary tree straightening of a packet
of parallel crossing bits, at every positive tolerance. -/
theorem exists_wire_packet_of_no_plane
    (noPlane : ¬ Nonempty (SpectralPlacementPrices K (EuclideanSpace ℝ (Fin 2))))
    (a b c d : I) {σ : ℝ} (hσ : 0 < σ) : HasWirePacket K a b c d σ :=
  exists_tree_wire_packet K a b c d
    (fun φ ↦ rawWireDistance_fourPoint_of_no_plane noPlane φ a b c d) hσ

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

-- SOURCE OAI.LinearAlgebra.SpectralBooks.WireMetricBaseChange
section
/-! # Characteristic invariance of the tree four-point condition

Restriction and extension of a spectral point preserve its entire matrix of
binary wire distances. In particular a witness over the algebraic closure of
the prime field gives a witness over each field of that characteristic.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open SiteTensor

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Pullback along the field map preserves every binary wire distance. -/
theorem rawWireDistance_pullbackSpectrum {J : Type} [Fintype J] [Nonempty J]
    (ψ : normalizedSpectrum (S := TensorClass.{0} J L) (· ≤ ·)) (c : ℝ) (s t : J) :
    rawWireDistance (pullbackSpectrum (algebraMap K L) ψ) c s t = rawWireDistance ψ c s t := by
  simp only [rawWireDistance, rawLogPrice, pullbackSpectrum_apply, mapScalars_ofRaw,
    Raw.mapScalars_group_diagonal]

/-- A non-tree witness exists over the extension precisely when one exists
over the ground field. Both directions keep the same finite set of sites. -/
theorem hasNonTreeWireMetric_baseChange (K L : Type*) [Field K] [Field L] [Algebra K L] :
    HasNonTreeWireMetric K ↔ HasNonTreeWireMetric L := by
  constructor
  · rintro ⟨J, _, _, φ, a, b, z, w, h⟩
    obtain ⟨ψ, hψ⟩ := exists_spectrum_mapScalars (K := L) φ
    have heq : pullbackSpectrum (algebraMap K L) ψ = φ := Subtype.ext (funext hψ)
    refine ⟨J, inferInstance, inferInstance, ψ, a, b, z, w, ?_⟩
    simpa only [← heq, rawWireDistance_pullbackSpectrum] using h
  · rintro ⟨J, _, _, ψ, a, b, z, w, h⟩
    refine ⟨J, inferInstance, inferInstance, pullbackSpectrum (algebraMap K L) ψ, a, b, z, w, ?_⟩
    simpa only [rawWireDistance_pullbackSpectrum] using h

/-- The tree four-point condition on normalized spectral points is a property
of the characteristic, including in characteristic zero. -/
theorem hasNonTreeWireMetric_iff_of_ringChar_eq {K L : Type*} [Field K] [Field L]
    (hchar : ringChar K = ringChar L) : HasNonTreeWireMetric K ↔ HasNonTreeWireMetric L := by
  by_cases hzero : ringChar K = 0
  · let : CharZero K := (CharP.ringChar_zero_iff_CharZero K).mp hzero
    let : CharZero L := (CharP.ringChar_zero_iff_CharZero L).mp (hchar.symm.trans hzero)
    exact (hasNonTreeWireMetric_baseChange ℚ K).symm.trans (hasNonTreeWireMetric_baseChange ℚ L)
  · let : Fact (ringChar K).Prime :=
      ⟨(CharP.char_is_prime_or_zero K (ringChar K)).resolve_right hzero⟩
    let : CharP L (ringChar K) := ringChar.eq_iff.mp hchar.symm
    let : Algebra (ZMod (ringChar K)) K := ZMod.algebra _ _
    let : Algebra (ZMod (ringChar K)) L := ZMod.algebra _ _
    exact (hasNonTreeWireMetric_baseChange (ZMod (ringChar K)) K).symm.trans
      (hasNonTreeWireMetric_baseChange (ZMod (ringChar K)) L)

end SpectralBooks
end LinearAlgebra
end OAI
end

-- SOURCE OAI.LinearAlgebra.SpectralBooks.ChordGraph.NoPlaneChordPacket
section
/-! # Uncrossing graph tensors over a field with no spectral plane -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace ChordGraph

open SiteTensor
open scoped BigOperators

variable {k : ℕ} (K : Type*) [Field K] [Nonempty (Fin k)] {a b c d : Fin k}

/-- Absence of a spectral plane supplies a graph uncrossing packet with
arbitrarily small overhead per bit. -/
theorem exists_chord_packet_of_no_plane
    (noPlane : ¬ Nonempty (SpectralPlacementPrices K (EuclideanSpace ℝ (Fin 2))))
    (hab : a < b) (hbc : b < c) (hcd : c < d) {σ : ℝ} (hσ : 0 < σ) :
    ∃ m : ℕ, 0 < m ∧ ∃ L : ℕ, (L : ℝ) ≤ (2 : ℝ) ^ (σ * m) ∧
      ∃ u v : Fin L → ℕ, (∀ l, u l + v l = m) ∧
        graphClass K (m • crossing hab hbc hcd) ≤
          ∑ l, graphClass K (u l • parallel hab hbc hcd + v l • nested hab hbc hcd) :=
  chord_packet_of_wire_packet K hab hbc hcd (exists_wire_packet_of_no_plane noPlane a b c d hσ)

end ChordGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

-- SOURCE OAI.LinearAlgebra.SpectralBooks.ChordGraph.ChordStraightening
section
/-!
# Straightening a graph of wires in cyclic order

Choose a packet width for each of the finitely many alternating quadruples.
While two crossing chords carry a packet, straighten it. The sum of the two
cyclic arc lengths' products, weighted by the bit widths, drops by at least
the packet width in each branch. Expanding the bounded-width remainder
costs a constant depending only on the number of sites and the tolerance.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped BigOperators Classical
noncomputable section

namespace ChordGraph

open SiteTensor

variable {k : ℕ} {K : Type*} [Field K] [Nonempty (Fin k)]

/-- Four distinct polygon vertices listed in cyclic order. -/
abbrev Quad (k : ℕ) :=
  {p : Fin k × Fin k × Fin k × Fin k // p.1 < p.2.1 ∧ p.2.1 < p.2.2.1 ∧ p.2.2.1 < p.2.2.2}

/-- The direct-sum class comparison for an arbitrary integer-width wiring.
The exponent has the specified slope for *every* graph, with an additive
constant independent of its widths. -/
theorem straighten_classes (hpacket : ∀ (q : Quad k) (σ : ℝ), 0 < σ →
      HasWirePacket K q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 σ)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℕ, ∀ g : Widths k, ∃ (L : ℕ) (terms : Fin L → Widths k),
      (L:ℝ) ≤ (2:ℝ)^(η * total g + C) ∧
      (∀ l, Noncrossing (terms l) ∧ ∀ i, load i (terms l) ≤ load i g) ∧
      graphClass K g ≤ ∑ l, graphClass K (terms l) := by
  classical
  let M : ℕ := k*k+1
  let σ := η / M
  have hM : (0:ℝ) < (M:ℝ) := by dsimp [M]; positivity
  have hσ : 0 < σ := div_pos hη hM
  choose m hm L hL u v huv hcomp using fun q : Quad k =>
    chord_packet_of_wire_packet K q.property.1 q.property.2.1 q.property.2.2 (hpacket q σ hσ)
  let B := ∑ q, m q
  let C := Fintype.card (Chord k) * B
  refine ⟨C, fun g => ?_⟩
  let bounded (y x : Widths k) := ∀ i, load i y ≤ load i x
  have expand (x : Widths k) :
      (∃ (L : ℕ) (t : Fin L → Widths k), (L:ℝ) ≤ (2:ℝ)^(C:ℝ) ∧
        (∀ j, Noncrossing (t j) ∧ bounded (t j) x) ∧ graphClass K x ≤ ∑ i, graphClass K (t i)) ∨
      (∃ d : ℕ, 0 < d ∧ ∃ (L : ℕ) (t : Fin L → Widths k), (L:ℝ) ≤ (2:ℝ)^(σ*d) ∧
        (∀ j, potential (t j) + d ≤ potential x ∧ bounded (t j) x) ∧
        graphClass K x ≤ ∑ i, graphClass K (t i)) := by
    by_cases done : ∀ {a b c d : Fin k} (hab : a < b) (hbc : b < c) (hcd : c < d),
        ¬(B ≤ x (edge a c (hab.trans hbc)) ∧ B ≤ x (edge b d (hbc.trans hcd)))
    · left
      obtain ⟨s,b,hx,hsmall,hgood,hload⟩ := split_of_no_large_crossing x B done
      refine ⟨2^total s, fun _ => b, ?_, fun _ => ⟨hgood, hload⟩, ?_⟩
      · rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
        exact pow_le_pow_right₀ (by norm_num) hsmall
      · rw [hx, graphClass_add]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
          Nat.cast_ofNat]
        apply mul_mono _ le_rfl
        simpa using graphClass_le K s
    · right
      push Not at done
      obtain ⟨a,b,c,d,hab,hbc,hcd,hac,hbd⟩ := done
      let q : Quad k := ⟨(a,b,c,d),hab,hbc,hcd⟩
      have hwidth : m q ≤ B := Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ q)
      obtain ⟨r, hr⟩ := exists_peel_crossing x hab hbc hcd (m q)
        (hwidth.trans hac) (hwidth.trans hbd)
      let child (j : Fin (L q)) := r + (u q j • parallel hab hbc hcd + v q j • nested hab hbc hcd)
      refine ⟨m q, hm q, L q, child, hL q, fun j => ⟨?_, ?_⟩, ?_⟩
      · have hu := Nat.mul_le_mul_left (u q j) (potential_parallel_lt_crossing hab hbc hcd)
        have hv := Nat.mul_le_mul_left (v q j) (potential_nested_lt_crossing hab hbc hcd)
        rw [hr]
        simp only [child, map_add, map_nsmul, nsmul_eq_mul]
        rw [← huv q j]
        nlinarith only [hu,hv]
      · intro i
        rw [hr]
        simp only [child, map_add, map_nsmul, nsmul_eq_mul, load_parallel_eq_crossing,
          load_nested_eq_crossing, ← huv q j]
        simp [add_mul]
      · rw [hr, graphClass_add]
        calc
          _ ≤ graphClass K r * ∑ j, graphClass K
              (u q j • parallel hab hbc hcd + v q j • nested hab hbc hcd) :=
            mul_mono le_rfl (hcomp q)
          _ = _ := by simp [Finset.mul_sum, child]
  obtain ⟨n, terms, hn, hgood, hc⟩ := straightening_count_of_steps (graphClass K) potential
    Noncrossing bounded (fun h g i => (h i).trans (g i)) hσ.le expand g
  refine ⟨n, terms, hn.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_), hgood, hc⟩
  apply add_le_add_left
  calc
    σ * (potential g : ℝ) ≤ σ * ((M:ℝ) * (total g:ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ hσ.le
      exact_mod_cast (potential_le_total g).trans (Nat.mul_le_mul_right (total g) (by dsimp [M]; omega))
    _ = _ := by dsimp [σ]; field_simp

/-- Apply the local restricting maps to obtain the actual ordinary coefficient
sum in any given representative. No local coordinate outside the polygon
may be changed jointly with another site. -/
theorem straighten_in_format (hpacket : ∀ (q : Quad k) (σ : ℝ), 0 < σ →
      HasWirePacket K q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 σ)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℕ, ∀ (g : Widths k) (R : Raw.{0} (Fin k) K), ofRaw R = graphClass K g →
      ∃ (L : ℕ) (terms : Fin L → Widths k) (z : Fin L → (∀ i, R.Leg i) → K),
        (L:ℝ) ≤ (2:ℝ)^(η * total g + C) ∧ R.coeff = ∑ l, z l ∧
        ∀ l, Noncrossing (terms l) ∧ (∀ i, load i (terms l) ≤ load i g) ∧
          ofRaw {R with coeff := z l} ≤ graphClass K (terms l) := by
  obtain ⟨C, hC⟩ := straighten_classes hpacket hη
  refine ⟨C, fun g R hR => ?_⟩
  obtain ⟨L, terms, hL, hterms, hsum⟩ := hC g
  obtain ⟨z, hz, hle⟩ := images_of_le_sum R _ (hR.le.trans hsum)
  exact ⟨L, terms, z, hL, hz, fun l => ⟨(hterms l).1, (hterms l).2, hle l⟩⟩

/-- Tree-side straightening over the ground field, stated with the actual
ordinary sum in the chosen local coordinate spaces. -/
theorem straighten_of_no_plane
    (noPlane : ¬ Nonempty (SpectralPlacementPrices K (EuclideanSpace ℝ (Fin 2)))) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℕ, ∀ (g : Widths k) (R : Raw.{0} (Fin k) K), ofRaw R = graphClass K g →
      ∃ (L : ℕ) (terms : Fin L → Widths k) (z : Fin L → (∀ i, R.Leg i) → K),
        (L:ℝ) ≤ (2:ℝ)^(η * total g + C) ∧ R.coeff = ∑ l, z l ∧
        ∀ l, Noncrossing (terms l) ∧ (∀ i, load i (terms l) ≤ load i g) ∧
          ofRaw {R with coeff := z l} ≤ graphClass K (terms l) :=
  straighten_in_format (fun q _ hσ =>
    exists_wire_packet_of_no_plane noPlane q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 hσ) hη

end ChordGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

-- SOURCE OAI.LinearAlgebra.SpectralBooks.BoundedPatchReplacementMaps
section
/-! # Uniform straightening maps for a bounded patch

The field matrices in a straightening identity are chosen before the entries of the
patch are supplied. Transposing a matrix into a corner table preserves its physical
label. The entries after transposition are linear formulas in the original entries.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

section

open SiteTensor

/-- Apply given local matrices by transposition at the table pairing. -/
theorem tablePairing_transpose {V F R : Type*} [Fintype V] [CommSemiring F] [CommSemiring R]
    (h : F →+* R) {A B : V → Type*} [∀ v, Fintype (A v)] [∀ v, Fintype (B v)]
    (Y : (∀ v, B v) → F) (X : (∀ v, A v) → F) (M : ∀ v, B v → A v → F)
    (hM : ∀ x, Y x = ∑ a, X a * ∏ i, M i (x i) (a i)) (U : ∀ v, B v → R) :
    tablePairing h Y U = tablePairing h X (fun v a => ∑ b, h (M v b a) * U v b) := by
  simp only [tablePairing, hM, map_sum, map_mul, map_prod, Finset.sum_mul, Fintype.prod_sum,
    Finset.prod_mul_distrib, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem tablePairing_sum {V T F R : Type*} [Fintype V] [Fintype T] [CommSemiring F] [CommSemiring R]
    (h : F →+* R) {A : V → Type*} [∀ v, Fintype (A v)] (z : T → (∀ v, A v) → F)
    (U : ∀ v, A v → R) : tablePairing h (∑ t, z t) U = ∑ t, tablePairing h (z t) U := by
  simp only [tablePairing, Finset.sum_apply, map_sum, Finset.sum_mul]
  exact Finset.sum_comm

namespace ChordGraph

/-- A common choice of maps for every specialization of the corner tables. The constant
in the term count is uniform over all polygon sizes up to `5*K`. -/
theorem bounded_patch_maps {F : Type*} [Field F]
    (noPlane : ¬ Nonempty (SpectralPlacementPrices F (EuclideanSpace ℝ (Fin 2))))
    (K : ℕ) (hK : 0 < K) :
    ∃ c : ℕ, ∀ (n : ℕ), n+1 ≤ 5*K → ∀ (w : ℕ) (g : Widths (n+1)), total g ≤ 4*K*w →
      ∀ (R : Raw.{0} (Fin (n+1)) F), ofRaw R = graphClass F g →
      ∀ S : Widths (n+1) → Raw.{0} (Fin (n+1)) F, (∀ a, ofRaw (S a) = graphClass F a) →
      ∃ (L : ℕ) (t : Fin L → Widths (n+1))
        (M : ∀ j i, R.Leg i → (S (t j)).Leg i → F),
        L ≤ 2^(w+c) ∧ (∀ j, Noncrossing (t j) ∧ ∀ i, load i (t j) ≤ load i g) ∧
        ∀ x, R.coeff x = ∑ j, ∑ a, (S (t j)).coeff a * ∏ i, M j i (x i) (a i) := by
  let η := 1 / (4 * (K : ℝ))
  have hη : 0 < η := by dsimp [η]; positivity
  choose C hC using fun n : ℕ => straighten_of_no_plane (k := n+1) noPlane hη
  let c := ∑ n ∈ Finset.range (5*K), C n
  refine ⟨c, fun n hn w g hg R hR S hS => ?_⟩
  obtain ⟨L,t,z,hL,hz,ht⟩ := hC n g R hR
  have hres (j : Fin L) : Crossing.IsRestriction (z j) (S (t j)).coeff := by
    apply (ofRaw_le_iff (X := {R with coeff := z j}) (Y := S (t j))).mp
    rw [hS]
    exact (ht j).2.2
  choose M hM using hres
  refine ⟨L,t,M,?_,fun j => ⟨(ht j).1,(ht j).2.1⟩,fun x => ?_⟩
  · have hC' : C n ≤ c := Finset.single_le_sum (f := C) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
    have hwidth : η * total g ≤ w := by
      dsimp only [η]
      rw [one_div, inv_mul_eq_div]
      apply (div_le_iff₀ (by positivity)).2
      have h : (total g : ℝ) ≤ 4 * (K : ℝ) * w := by exact_mod_cast hg
      linarith
    have bound := hL.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (add_le_add hwidth (by exact_mod_cast hC' : (C n : ℝ) ≤ c)))
    rw [← Nat.cast_add, Real.rpow_natCast] at bound
    exact_mod_cast bound
  · rw [hz, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    exact (hM j x).trans (Finset.sum_congr (by ext; simp) (fun _ _ => rfl))

end ChordGraph

namespace PlanarPatch

open MvPolynomial

theorem HasFormula.fintypeSum {F I A : Type*} [Field F] [Fintype A] {C : ℕ}
    {p : A → MvPolynomial I F} (hC : 1 ≤ C) (hp : ∀ a, HasFormula C (p a)) :
    HasFormula ((Fintype.card A + 1) * C) (∑ a, p a) := by
  let e := (Fintype.equivFin A).symm
  rw [← e.sum_comp p]
  exact HasFormula.finSum hC (fun i => hp (e i))

namespace CornerTable

/-- Apply the transpose of a local restriction while retaining a corner's free leg. -/
def transpose {R A B V : Type*} [CommSemiring R] [Fintype A] {d : V → ℕ}
    (U : CornerTable R d A) (M : A → B → R) : CornerTable R d B :=
  match U with
  | .scalar u => .scalar (fun b => ∑ a, M a b * u a)
  | .stub v u => .stub v (fun b r => ∑ a, M a b * u a r)

@[simp] theorem label_transpose {R A B V : Type*} [CommSemiring R] [Fintype A] {d : V → ℕ}
    (U : CornerTable R d A) (M : A → B → R) : (U.transpose M).label = U.label := by
  cases U <;> rfl

@[simp] theorem value_transpose {R A B V : Type*} [CommSemiring R] [Fintype A] {d : V → ℕ}
    (U : CornerTable R d A) (M : A → B → R) (x : ∀ v, Fin (d v)) (b : B) :
    (U.transpose M).value x b = ∑ a, M a b * U.value x a := by
  cases U <;> rfl

theorem transpose_formulaBound {F I A B V : Type*} [Field F] [Fintype A] {d : V → ℕ}
    (U : CornerTable (MvPolynomial I F) d A) (M : A → B → F) {W : ℕ} (hU : U.FormulaBound W) :
    (U.transpose (fun a b => C (M a b))).FormulaBound ((Fintype.card A + 1) * (1 + W)) := by
  cases U with
  | scalar u => exact fun _ => HasFormula.fintypeSum (by omega) (fun a => (HasFormula.const _).mul (hU a))
  | stub v u => exact fun _ c => HasFormula.fintypeSum (by omega) (fun a => (HasFormula.const _).mul (hU a c))

end CornerTable
end PlanarPatch
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

-- SOURCE OAI.LinearAlgebra.SpectralBooks.ChordGraph.BoundedPatchReplacement
section
/-! # Replacing a bounded polygon patch by an ordinary sum of ordered trees

The straightening matrices depend only on the coordinate wiring. The entries of
the corner tables can in particular be independent polynomial indeterminates.
One division-free arithmetic program computes every entry of every pruned tree.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

namespace ChordGraph

open SiteTensor PlanarPatch Arithmetic

private theorem transformed_cost (w : ℕ) : (2^(4*w)+1)*2+1 ≤ 2^(7*(w+1)) := by
  have h : 1 ≤ 2^(4*w) := Nat.one_le_pow _ _ (by decide)
  calc
    _ ≤ 2^(4*w)*2^3 := by omega
    _ = 2^(4*w+3) := (pow_add 2 _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- The uniform bound holds for all polynomial inputs in a finite local format
representing the wiring. The final polygon site carries the distinguished output
stub, and each of the other stubs appears in the polygon order. -/
theorem bounded_replacement_in_format {F : Type*} [Field F]
    (noPlane : ¬ Nonempty (SpectralPlacementPrices F (EuclideanSpace ℝ (Fin 2))))
    (K : ℕ) (hK : 0 < K) :
    ∃ c : ℕ, ∀ {n w : ℕ}, 0 < n → n+1 ≤ 5*K → ∀ (g : Widths (n+1)),
      total g ≤ 4*K*w → (∀ i, load i g ≤ 4*w) →
      ∀ R : Raw.{0} (Fin (n+1)) F, ofRaw R = graphClass F g →
      (∀ i, Fintype.card (R.Leg i) ≤ 2^(4*w)) →
      ∀ {V I : Type} {d : V → ℕ} (U : ∀ i, CornerTable (MvPolynomial I F) d (R.Leg i))
        (v : V), (U (Fin.last n)).label = some v →
      (∀ i b, (U i).label = some b → d b ≤ 2^(8*w)) → (∀ i, (U i).FormulaBound 1) →
      let labels := (List.finRange n).filterMap (fun i => (U i.castSucc).label)
      2 ≤ labels.length →
      ∃ (L : ℕ) (u : Fin L → TrivalentTree (MvPolynomial I F) d (d v)),
        L ≤ 2^(w+c) ∧
        (∀ j, (u j).labels = labels ∧ (u j).Bounded (2^(8*w)) ∧
          (u j).vertices + 2 = labels.length + 1) ∧
        (∀ j, (u j).FormulaBound (2^((20*(2*(5*K)+1)+7)*(w+1)))) ∧
        (∀ x, tablePairing MvPolynomial.C R.coeff (fun i => (U i).value x) =
          ∑ j, (u j).eval x (x v)) ∧
        ∃ (r : ℕ) (p : Program F I r) (out : (j : Fin L) → (u j).Entry → Fin r),
          (∀ j e, registerPolynomial p (out j e) = (u j).entry e) ∧
          p.cost ≤ 2^((c+1+5*K+24+20*(2*(5*K)+1)+7)*(w+1)) := by
  obtain ⟨c,hc⟩ := bounded_patch_maps noPlane K hK
  refine ⟨c,?_⟩
  intro n w hn hnk g hg hload R hR hcard V I d U v hv hlabel hform labels hlen
  obtain ⟨L,t,M,hL,hterms,heq⟩ := hc n hnk w g hg R hR (raw F) (ofRaw_raw F)
  let U' (j : Fin L) (i : Fin (n+1)) := (U i).transpose (fun b a => MvPolynomial.C (M j i b a))
  have hlabel' (j i) : (U' j i).label = (U i).label := CornerTable.label_transpose _ _
  have hf (j i) : (U' j i).FormulaBound ((2^(4*w)+1)*2) := by
    have h := (U i).transpose_formulaBound (M j i) (hform i)
    cases hU : U i with
    | scalar f =>
      simp only [U', hU, CornerTable.transpose, CornerTable.FormulaBound] at *
      exact fun b => (h b).mono (by gcongr; exact hcard i)
    | stub s f =>
      simp only [U', hU, CornerTable.transpose, CornerTable.FormulaBound] at *
      exact fun b o => (h b o).mono (by gcongr; exact hcard i)
  choose trees hlabels hb hh hf' heval using fun j => noncrossing_term_tree hn (t j)
    (hterms j).1 (fun i => ((hterms j).2 i).trans (hload i)) (U' j) v
    ((hlabel' j _).trans hv) (fun i b h => hlabel i b ((hlabel' j i).symm.trans h)) (hf j)
  have hl (j) : (trees j).labels = labels := by
    simpa only [hlabel', labels] using hlabels j
  have hln : labels.length ≤ n := by
    exact (List.length_filterMap_le _ _).trans_eq List.length_finRange
  obtain ⟨u,hu,hformulas,r,p,out,he,hcost⟩ := compile_pruned_patch_with_formulas (w := w) (D := 2^(8*w)) (C := (2^(4*w)+1)*2+1) (c := c) (a := 7) (H := 5*K)
    (n := 5*K) trees (by simpa only [Fintype.card_fin] using hL) le_rfl (Nat.le_add_left 1 _) (transformed_cost w) hb hf'
    (fun j => (hh j).trans (Nat.le_trans (Nat.le_succ n) hnk)) (fun j => (hl j).symm ▸ hlen)
    (fun j => by rw [hl]; exact hln.trans ((Nat.le_succ _).trans (hnk.trans (Nat.le_succ _))))
  refine ⟨L,u,hL,fun j => ⟨(hu j).1.trans (hl j),(hu j).2.1,by rw [(hu j).2.2.1, hl]⟩,
    hformulas,?_,r,p,out,he,hcost⟩
  let z (j : Fin L) (b : ∀ i, R.Leg i) :=
    ∑ a, (raw F (t j)).coeff a * ∏ i, M j i (b i) (a i)
  have hz : R.coeff = ∑ j, z j := by
    ext x
    rw [Finset.sum_apply]
    exact heq x
  intro x
  rw [hz, tablePairing_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [congrFun ((hu j).2.2.2 x) (x v), heval]
  rw [tablePairing_transpose MvPolynomial.C (z j) (raw F (t j)).coeff (M j) (fun _ => Finset.sum_congr (by ext; simp) (fun _ _ => rfl))]
  congr 1
  funext i a
  exact ((U i).value_transpose (fun b s => MvPolynomial.C (M j i b s)) x a).symm

end ChordGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

-- SOURCE OAI.LinearAlgebra.SpectralBooks.BoundedPatchReplacementSmall
section
/-! # Direct replacement of a bounded patch with at most three stubs

The open tensor itself is a single vertex table with the prescribed boundary
ports and no internal wires. A single arithmetic program computes its whole table.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

section

open PlanarPatch Arithmetic

private theorem prod_inputs {F I V : Type*} [Field F] [Fintype V]
    (p : V → MvPolynomial I F) (hp : ∀ v, HasFormula 1 (p v)) :
    HasFormula (Fintype.card V + 1) (∏ v, p v) := by
  have h (s : Finset V) : HasFormula (s.card + 1) (∏ v ∈ s, p v) := by
    induction s using Finset.induction_on with
    | empty => simpa using HasFormula.const (I := I) (1 : F)
    | insert a s ha ih =>
      simpa [ha, Nat.add_comm, Nat.add_left_comm] using (hp a).mul ih
  simpa using h Finset.univ

/-- Formula weight for a single entry of the direct contraction. -/
theorem PortGraph.small_stub_formula {V E B F I : Type*} [Fintype V] [Fintype E] [Field F]
    (G : PortGraph V E) (attach : B → V) (q : ℕ)
    (U : G.StubTable attach (Fin q) (MvPolynomial I F)) (hU : ∀ v a s, HasFormula 1 (U v a s))
    (x : B → Fin q) :
    HasFormula ((Fintype.card (E → Fin q) + 1) * (Fintype.card V + 1)) (G.openValue attach U x) :=
  HasFormula.fintypeSum (by omega) (fun y => prod_inputs _ (fun v => hU v _ _))

/-- When there are at most three stubs, the single table produced by direct contraction
is a tree of maximum degree three. The program takes the original entries as inputs. -/
theorem PortGraph.small_stub_program {V E B F I : Type*} [Fintype V] [Fintype E] [Fintype B]
    [Field F] (G : PortGraph V E) (attach : B → V) {K w : ℕ} (hK : Fintype.card V ≤ K)
    (hdeg : ∀ v, Fintype.card (G.Port v) + Fintype.card {b // attach b = v} ≤ 4)
    (hsmall : Fintype.card B ≤ 3)
    (U : G.StubTable attach (Fin (2^w)) (MvPolynomial I F)) (hU : ∀ v a s, HasFormula 1 (U v a s)) :
    ∃ (r : ℕ) (p : Program F I r) (out : (B → Fin (2^w)) → Fin r),
      (∀ x, registerPolynomial p (out x) = G.openValue attach U x) ∧
      p.cost ≤ 2^((5*K+5)*(w+1)) := by
  have he : Fintype.card E ≤ 4*K := by
    have h := (G.closed_size_bounds attach hK hdeg).2
    rw [Fintype.card_sum] at h
    omega
  have hf (x : B → Fin (2^w)) : HasFormula
      ((Fintype.card (E → Fin (2^w)) + 1) * (Fintype.card V + 1)) (G.openValue attach U x) := by
    exact G.small_stub_formula attach _ U hU x
  choose e hval hcost using hf
  let p := Expression.compileFamily e
  refine ⟨p.registers, p.program, p.output, fun x => (registerPolynomial_compileFamily e x).trans
    (hval x),?_⟩
  rw [p.cost_eq]
  calc
    _ ≤ ∑ _ : B → Fin (2^w), (Fintype.card (E → Fin (2^w)) + 1) * (Fintype.card V + 1) :=
      Finset.sum_le_sum (fun x _ => (Nat.le_succ _).trans (hcost x))
    _ = (2^w)^Fintype.card B * (((2^w)^Fintype.card E + 1) * (Fintype.card V+1)) := by simp
    _ ≤ (2^w)^3 * (((2^w)^(4*K) + 1) * (K+1)) := by gcongr
    _ ≤ 2^(w*3) * (2^(w*(4*K)+1) * 2^(K+1)) := by
      rw [← pow_mul, ← pow_mul, pow_succ 2 (w*(4*K))]
      gcongr
      · have := Nat.one_le_pow (w*(4*K)) 2 (by decide); omega
      · exact Nat.lt_two_pow_self.le
    _ ≤ _ := by
      rw [← pow_add, ← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      nlinarith

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0334aa
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.RecordReplacementOrder
section
/-! # Numbered old patch inputs and the stub names in polygon order -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.PatchShape

open UniformDecorations

variable {K : ℕ} (R : PatchShape K)

abbrev LocalPorts (v : R.Vertex) := R.toPiece.graph.Port v ⊕ {s : R.Stub // R.toPiece.attach s = v}

/-- Each numbered old port is either an internal paired port or its named boundary stub. -/
def slotEquiv (v : R.Vertex) : R.LocalPorts v ≃ Fin (R.typeAt v).degree.val := by
  let owner (u : (R.Wire × Bool) ⊕ R.Stub) := u.elim (fun p => R.toPiece.graph.vertex p.1 p.2) R.toPiece.attach
  let f : R.LocalPorts v ≃ {u // owner u = v} := (Equiv.subtypeSum (p:=fun u => owner u = v)).symm
  let g : {u // owner u = v} ≃ {p : R.Dart // p.1 = v} := R.endEquiv.subtypeEquiv (by
    rintro (⟨e,b⟩ | s)
    · cases b <;> rfl
    · rfl)
  exact (f.trans g).trans
    { toFun := fun ⟨⟨u,i⟩,h⟩ => Fin.cast (congrArg (fun j => (R.typeAt j).degree.val) h) i
      invFun := fun i => ⟨⟨v,i⟩,rfl⟩
      left_inv := by rintro ⟨⟨u,i⟩,rfl⟩; rfl
      right_inv := fun _ => rfl }

theorem total_degree (v : R.Vertex) :
    Fintype.card (R.toPiece.graph.Port v) + Fintype.card {s // R.toPiece.attach s = v} =
      (R.typeAt v).degree.val := by
  simpa only [LocalPorts, Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr (R.slotEquiv v)

theorem total_degree_le (v : R.Vertex) :
    Fintype.card (R.toPiece.graph.Port v) + Fintype.card {s // R.toPiece.attach s = v} ≤ 4 :=
  (R.total_degree v).le.trans (Nat.le_of_lt_succ (R.typeAt v).degree.isLt)

/-- Read a literal address in the old shared tables from the two parts of a
local state. Repeated occurrences of the same address use the same variable. -/
def oldAddress {w : ℕ} (v : R.Vertex) (x : R.toPiece.graph.Port v → Bits w)
    (y : {s // R.toPiece.attach s = v} → Bits w) : Address w :=
  ⟨R.typeAt v, Sum.elim x y ∘ (R.slotEquiv v).symm⟩

@[simp] theorem slotEquiv_internal_val {v : R.Vertex} (p : R.toPiece.graph.Port v) :
    (R.slotEquiv v (.inl p)).val = (R.read (.inl p.val)).2.val := by rfl

@[simp] theorem slotEquiv_stub_val {v : R.Vertex} (p : {s // R.toPiece.attach s = v}) :
    (R.slotEquiv v (.inr p)).val = p.val.val.2.val := by rfl

/-- Restrict shared old tables to the ports and boundary stubs saved in this record. -/
def oldTable {A : Type*} {w : ℕ} (U : Tables A w) :
    R.toPiece.graph.StubTable R.toPiece.attach (Bits w) A :=
  fun v a s => let j := R.oldAddress v a s; U j.1 j.2

def oldValue {A : Type*} [CommSemiring A] {w : ℕ} (U : Tables A w) (x : R.Stub → Bits w) : A :=
  R.toPiece.graph.openValue R.toPiece.attach (R.oldTable U) x

/-- The distinguished output is the last stub. Reading the remaining polygon
sites in order omits the ordinary vertices. -/
theorem labels_cons_root {V B : Type*} [Fintype B] {n : ℕ}
    (order : V ⊕ B ≃ Fin (n+1)) (out : B) (hroot : order (.inr out) = Fin.last n)
    {l : List B} (hl : l = (List.finRange n).filterMap (fun i => stubLabel order i.castSucc)) :
    (out :: l).Nodup ∧ ∀ s, s ∈ out :: l := by
  have full := stubOrder_complete order
  have last : stubLabel order (Fin.last n) = some out := by simp [← hroot, stubLabel]
  dsimp only at full
  rw [List.finRange_succ_last, List.filterMap_append, List.filterMap_map] at full
  have h : (l ++ [out]).Nodup ∧ ∀ s, s ∈ l ++ [out] := by
    simpa only [hl, Function.comp_def, List.filterMap_cons, last, List.filterMap_nil] using
      And.intro full.1 full.2.1
  exact ⟨List.perm_append_comm.nodup_iff.mp h.1,
    fun s => by simpa only [List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false, false_or, or_comm] using h.2 s⟩

end PortGraph.PatchShape

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.RecordReplacementTerm
section
/-! # Direct and trivalent terms in a patch record's tree list

The nonroot input labels and the distinguished output are read from the
record's actual spanning-tree contour. The coefficients use the shared old
table variables at the original width.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators
namespace PortGraph.PatchShape

open PlanarPatch UniformDecorations

variable {K : ℕ} (R : PatchShape K) (hc : R.InternallyConnected)

def contourSlots {b : ℕ} (h : Fintype.card R.Stub = b+1) : R.Stub ≃ Fin (b+1) :=
  (R.contourStubEquiv hc).symm.trans (finCongr h)

def entryExponent (K : ℕ) := max (5*K+5) (20*(2*(5*K)+1)+7)

/-- One genuine term selected by patch replacement. The direct term has one
role. The large term carries the actual pruned ordered tensor tree. -/
inductive RecordTerm (w : ℕ) (F : Type) [Field F]
  | direct (small : Fintype.card R.Stub ≤ 3)
  | pruned {b : ℕ} (total : Fintype.card R.Stub = b+1) (large : 3 ≤ b)
      (t : TrivalentTree (MvPolynomial (Address w) F) (fun _ : R.Stub => 2^w) (2^w))
      (labels : t.labels = (List.finRange b).map (fun i => (R.contourSlots hc total).symm i.castSucc))
      (bound : t.Bounded (2^(8*w)))
      (count : t.vertices + 2 = Fintype.card R.Stub)
      (cost : t.FormulaBound (2^(entryExponent K*(w+1))))

variable {R hc} {w : ℕ} {F : Type} [Field F]

/-- Read the direct or tree contraction on a legal tuple of original-width stubs. -/
def RecordTerm.value (u : R.RecordTerm hc w F) (x : R.Stub → Bits w) : MvPolynomial (Address w) F :=
  match u with
  | .direct _ => R.oldValue (fun θ y => MvPolynomial.X ⟨θ,y⟩) x
  | .pruned total _ t _ _ _ _ => t.eval x (x ((R.contourSlots hc total).symm (Fin.last _)))

end PortGraph.PatchShape

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementOldWeight
section
/-! # Factoring the old contraction into its canonical record tensors -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

namespace PortGraph.PatchRecord.Partition

open UniformDecorations
variable {V E A J B : Type} [Fintype V] [Fintype E] [DecidableEq V] [Fintype J] {K : ℕ}
variable (P : Partition V J K) (M : RootedMap V E) (z : V → A) (name : V ↪ ℕ)
variable {w : ℕ} (U : Tables B w)

private theorem dart_eq {n : ℕ} {θ : Fin n → MapType} {d t : PatchDart θ}
    (h : d.1 = t.1) (k : d.2.val = t.2.val) : d = t := by
  rcases d with ⟨v,b⟩
  rcases t with ⟨u,c⟩
  obtain rfl : v = u := h
  exact congrArg (Sigma.mk v) (Fin.ext k)

omit [Fintype J] in
private theorem internal_read (j : J) (i : (P.record M z name j).shape.Vertex)
    (d : (P.record M z name j).toPiece.graph.Port i) :
    let R := (P.record M z name j).shape
    R.read (.inl d.val) = ⟨i,R.slotEquiv i (.inl d)⟩ := by
  let R := (P.record M z name j).shape
  have hi : (R.read (.inl d.val)).1 = i := (R.read_internal_owner _ _).trans d.property
  exact dart_eq hi (R.slotEquiv_internal_val d).symm

omit [Fintype J] in
private theorem stub_read (j : J) (i : (P.record M z name j).shape.Vertex)
    (d : {t // (P.record M z name j).toPiece.attach t = i}) :
    let R := (P.record M z name j).shape
    d.val.val = ⟨i,R.slotEquiv i (.inr d)⟩ := by
  let R := (P.record M z name j).shape
  exact dart_eq d.property (R.slotEquiv_stub_val d).symm

omit [Fintype J] in
/-- On an actual edge assignment the old shared table reads the same word at
each slot as its copy in the canonical record. -/
theorem entry_oldTable (a : E → Bits w) (j : J) (i : (P.record M z name j).shape.Vertex) :
    (view M).localize U (P.vertexAt name j i) (M.graph.atVertex a _) =
      (P.record M z name j).shape.oldTable U i
        ((P.record M z name j).toPiece.graph.atVertex (fun e => a (P.wireEquiv M z name j e).val) i)
        (fun t => a ((P.cutDarts M z name ⟨j,t.val⟩).1.val)) := by
  let R := (P.record M z name j).shape
  apply congrArg (U (M.typeAt (P.vertexAt name j i)))
  funext k
  obtain ⟨(p | s),rfl⟩ := (R.slotEquiv i).surjective k
  · let f (t : R.Dart) := a (actual M (P.vertexAt name j) t).1
    change f ⟨i,R.slotEquiv i (.inl p)⟩ =
      Sum.elim _ _ ((R.slotEquiv i).symm (R.slotEquiv i (.inl p)))
    rw [Equiv.symm_apply_apply]
    have hp := congrArg (fun d : E × Bool => a d.1) (wire_darts M (P.vertexAt name j) z (Finset.card_pos.mpr (P.nonempty j)) (P.bounded j) p.val.1 p.val.2)
    exact (congrArg f (P.internal_read M z name j i p).symm).trans hp
  · let f (t : R.Dart) := a (actual M (P.vertexAt name j) t).1
    change f ⟨i,R.slotEquiv i (.inr s)⟩ =
      Sum.elim _ _ ((R.slotEquiv i).symm (R.slotEquiv i (.inr s)))
    rw [Equiv.symm_apply_apply]
    exact congrArg f (P.stub_read M z name j i s).symm

/-- Split a global assignment into one exterior choice per paired wire and
one separate assignment of internal wires per record. -/
def splitState :
    (E → Bits w) ≃ ((M.graph.CrossEdge P.part → Bits w) ×
      ((j : J) → (P.record M z name j).shape.toPiece.Edge → Bits w)) :=
  (((P.oldEdge M z name).symm.arrowCongr (Equiv.refl _)).trans
    (Equiv.sumPiEquivProdPi (fun _ => Bits w))).trans
      ((Equiv.refl _).prodCongr (Equiv.piCurry (fun _ _ => Bits w)))

set_option maxHeartbeats 500000 in
/-- The old map contraction is the state sum of the original record
coefficients contracted along the actual paired stubs. -/
theorem eval_eq_sum_records [CommSemiring B] :
    eval M U = ∑ x : M.graph.CrossEdge P.part → Bits w,
      ∏ j, (P.record M z name j).shape.oldValue U
        (fun s => x ((P.cutDarts M z name ⟨j,s⟩).1)) := by
  unfold eval contraction PatchShape.oldValue openValue
  simp_rw [Fintype.prod_sum]
  rw [← Fintype.sum_prod_type']
  let left (a : E → Bits w) := ∏ v, (view M).localize U v (M.graph.atVertex a v)
  let right (x : (M.graph.CrossEdge P.part → Bits w) ×
        ((i : J) → (P.record M z name i).shape.toPiece.Edge → Bits w)) :=
    ∏ i, ∏ v, (P.record M z name i).shape.oldTable U v
      ((P.record M z name i).toPiece.graph.atVertex (x.2 i) v)
      (fun t => x.1 ((P.cutDarts M z name ⟨i,t.val⟩).1))
  change (∑ a : E → Bits w, left a) = ∑ x, right x
  refine @Fintype.sum_equiv _ _ B ?_ ?_ inferInstance (P.splitState (w := w) M z name) left right ?_
  intro a
  let term (v : vertices (P.record M z name)) :=
    (P.record M z name v.1).shape.oldTable U v.2
      ((P.record M z name v.1).toPiece.graph.atVertex (fun e => a (P.wireEquiv M z name v.1 e).val) v.2)
      (fun t => a ((P.cutDarts M z name ⟨v.1,t.val⟩).1.val))
  refine Eq.trans ?_ (Fintype.prod_sigma term)
  refine Fintype.prod_equiv (P.oldVertex M z name).symm _ term ?_
  intro v
  obtain ⟨⟨j,i⟩,rfl⟩ := (P.oldVertex M z name).surjective v
  rw [Equiv.symm_apply_apply]
  exact P.entry_oldTable M z name U a j i

end PortGraph.PatchRecord.Partition

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.RecordReplacementTemplate
section
/-! # Numbered replacement templates for the terms of a patch record

Every term has the same old stub type and polarities. The direct term has
one role with the stubs numbered in boundary order. In a pruned term the
old stub names identify its output and input leaves, and the output, left,
and right positions of each branch determine its three port numbers.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.PatchShape.RecordTerm

open PlanarPatch UniformDecorations ReplacementTemplate

variable {K w : ℕ} {F : Type} [Field F] {R : PatchShape K} {hc : R.InternallyConnected}

section Pruned

variable {b : ℕ} (total : Fintype.card R.Stub = b+1)
  (large : 3 ≤ b)
  (t : TrivalentTree (MvPolynomial (Address w) F) (fun _ : R.Stub => 2^w) (2^w))
  (labels : t.labels = (List.finRange b).map (fun i => (R.contourSlots hc total).symm i.castSucc))

include labels large in
/-- A large term has at least two input leaves, hence its top is a branch. -/
theorem rootMem : [] ∈ t.branchAddresses := by
  apply t.root_mem_of_two_labels
  rw [labels, List.length_map, List.length_finRange]
  omega

include labels in
/-- Moving the final contour position to the front gives exactly the tree's
output followed by its ordered input labels. -/
theorem stubNames_complete :
    let out := (R.contourSlots hc total).symm (Fin.last b)
    (out :: t.labels).Nodup ∧ ∀ s, s ∈ out :: t.labels := by
  let e := R.contourSlots hc total
  change (e.symm (Fin.last b) :: t.labels).Nodup ∧ ∀ s, s ∈ e.symm (Fin.last b) :: t.labels
  rw [labels]
  constructor
  · apply List.nodup_cons.mpr
    refine ⟨?_, (List.nodup_finRange b).map (e.symm.injective.comp (Fin.castSucc_injective b))⟩
    rintro h
    obtain ⟨i,_,hi⟩ := List.mem_map.mp h
    exact Fin.castSucc_ne_last i (e.symm.injective hi)
  · intro s
    obtain ⟨i,rfl⟩ := e.symm.surjective s
    induction i using Fin.lastCases with
    | last => exact .head _
    | cast i => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)

/-- Read the tree stub bearing the given old stub name. -/
def stubEquiv : R.Stub ≃ t.Stub :=
  (t.stubNames ((R.contourSlots hc total).symm (Fin.last b))
    (stubNames_complete total t labels).1 (stubNames_complete total t labels).2).symm

@[simp] theorem stubEquiv_symm_output :
    (stubEquiv total t labels).symm none = (R.contourSlots hc total).symm (Fin.last b) := rfl

@[simp] theorem stubEquiv_symm_input (p : t.Leaf) :
    (stubEquiv total t labels).symm (some p) = t.leafName p := rfl

include labels in
/-- The move from last output to first output is a cyclic rotation of the
stub word, hence preserves its successor permutation. -/
theorem formPerm_labels :
    ((R.contourSlots hc total).symm (Fin.last b) :: t.labels).formPerm =
      R.contourStubWord.formPerm := by
  let out := (R.contourSlots hc total).symm (Fin.last b)
  have hw : R.contourStubWord = t.labels ++ [out] := by
    rw [labels, ← List.ofFn_eq_map]
    exact R.contourStubWord_eq_prefix_append_last hc total
  rw [hw]
  simpa [List.rotate_cons_succ] using
    (List.formPerm_rotate_one (out :: t.labels) (stubNames_complete total t labels).1).symm

end Pruned

variable (u : R.RecordTerm hc w F)

/-- The actual internal graph and the attachment of each old stub. -/
def piece : OpenPiece R.Stub :=
  match u with
  | .direct _ => (singleRole (fun s : R.Stub => s.val.side)).piece
  | .pruned total large t labels _ _ _ =>
    { Vertex := t.Role, Edge := t.InternalWire, graph := t.internalGraph,
      attach := t.attach (rootMem total large t labels) ∘ stubEquiv total t labels }

/-- The root role of the replacement tree. -/
def rootRole : u.piece.Vertex :=
  match u with
  | .direct _ => ()
  | .pruned total large t labels _ _ _ => ⟨[],rootMem total large t labels⟩

/-- Rooted internal wiring selected by the term. -/
def tree : RootedTreeData u.piece.graph u.rootRole :=
  match u with
  | .direct _ => (singleRole (fun s : R.Stub => s.val.side)).tree
  | .pruned total large t labels _ _ _ => t.rootedTreeData (rootMem total large t labels)

/-- The catalogue template retains the exact same old stub type and directions
on both branches of patch replacement. -/
def template : ReplacementTemplate.{0,0,0} where
  Role := u.piece.Vertex
  Wire := u.piece.Edge
  Stub := R.Stub
  graph := u.piece.graph
  root := u.rootRole
  tree := u.tree
  attach := u.piece.attach
  direction s := s.val.side

instance : Fintype u.template.Role := u.piece.vertexFintype
instance : Fintype u.template.Wire := u.piece.edgeFintype
instance : Fintype u.template.Stub := inferInstanceAs (Fintype R.Stub)

@[simp] theorem template_direction (s : R.Stub) : u.template.direction s = s.val.side := rfl

/-- The common degree of the roles of this term. -/
def arity : ℕ :=
  match u with
  | .direct _ => Fintype.card R.Stub
  | .pruned .. => 3

theorem arity_le_three : u.arity ≤ 3 := by
  cases u with
  | direct h => exact h
  | pruned => exact le_rfl

/-- Old contour order at a direct role, and output, left, right at a tree role. -/
def slotEquiv : (v : u.template.Role) → LocalPort u.template v ≃ Fin u.arity :=
  match u with
  | .direct _ => singleNumbering (fun s : R.Stub => s.val.side) (R.contourStubEquiv hc).symm
  | .pruned total large t labels _ _ _ =>
    t.namedSlotEquiv (rootMem total large t labels) (stubEquiv total t labels)

/-- The same numbering with the cardinality convention used to assemble a map. -/
def numbering (v : u.piece.Vertex) :
    LocalPort u.template v ≃ Fin (Fintype.card (LocalPort u.template v)) :=
  (u.slotEquiv v).trans (finCongr ((Fintype.card_congr (u.slotEquiv v)).trans (Fintype.card_fin _)).symm)

/-- The consecutive numbers at a role as slots in the four-position catalogue. -/
def slot (v : u.template.Role) : LocalPort u.template v ↪ Fin 4 :=
  (u.slotEquiv v).toEmbedding.trans (Fin.castLEEmb (u.arity_le_three.trans (by decide)))

/-- A replacement term with `b` stubs has exactly `max 1 (b-2)` vertices. -/
theorem roles_eq : Fintype.card u.template.Role = max 1 (Fintype.card R.Stub - 2) := by
  cases u with
  | direct h => exact single_role_count (fun s : R.Stub => s.val.side) h
  | pruned total large t labels bound count cost =>
    change Fintype.card t.Role = _
    rw [t.card_role]
    omega

/-- A patch with no boundary stub has one role and no internal wire. -/
theorem wires_zero_of_no_stubs (h : Fintype.card R.Stub = 0) :
    Fintype.card u.piece.Edge = 0 := by
  cases u with
  | direct small => exact Fintype.card_empty
  | pruned total => omega

theorem roles_le : Fintype.card u.template.Role ≤ max 1 (Fintype.card R.Stub) := by
  rw [u.roles_eq]
  omega

end PortGraph.PatchShape.RecordTerm

end

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0335
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementUniform
section
/-!
# Compiling the replacement tests into the uniform table

A decoration names the saved patch record, its list index and a role in that
tree. An edge test reads only the two endpoint headers of the uniform table.
The two role names and their port numbers identify the prescribed ends of the
replacement. The decoder consequently sees exactly the vertex and edge tests
used to reconstruct a replacement.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.ReplacementTemplate

open UniformDecorations

variable {J I : Type*} (T : J → ReplacementTemplate)

abbrev RoleLabel := (j : J) × (T j).Role

/-- The bounded role name is a fixed-width decoration. -/
def roleCode [Fintype (RoleLabel T)] {h : ℕ} (size : Fintype.card (RoleLabel T) ≤ 2^h) :
    RoleLabel T ↪ Bits h := (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb size)

def slot4 (θ : MapType) (i : Fin θ.degree.val) : Fin 4 :=
  i.castLE (Nat.le_of_lt_succ θ.degree.isLt)

/-- Consecutive port numbers, embedded in the four available slots. -/
def actualSlots {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E) :
    M.graph.FourPortNumbering := fun v => (M.num v).toEmbedding.trans (Fin.castLEEmb (M.degree v))

/-- The tests fixed by the finite catalogue. A tag consists of both an old
patch record and its position in that record's list. -/
structure LocalRules where
  slot : Numbering T
  patchId : J → I
  oldEdge : (Σ j, (T j).Stub) → (Σ j, (T j).Stub) → Prop
  recordOK : J → Prop
  marked : RoleLabel T → Prop

namespace LocalRules

variable {T} (R : LocalRules (I := I) T)

def Fits (θ : MapType) (a : RoleLabel T) : Prop :=
  ∀ (i : Fin 4) (b : Bool),
    (∃ k : Fin θ.degree.val, slot4 θ k = i ∧ θ.direction k = b) ↔
      ∃ u : RolePort T a, R.slot a u = i ∧ side T u.val = b

variable {s h : ℕ} (code : RoleLabel T ↪ Bits h)

/-- One type/slot header identifies an end from its role and numbered port. -/
def AtHeader (x : Bits h × Tag) (u : End T) : Prop :=
  code (owner T u) = x.1 ∧ endNumber R.slot u = slot4 x.2.1 x.2.2

/-- Entry at a named role, read in the port order of the uniform table. -/
def entry {K : Type*} [Zero K] (coefficient : (a : RoleLabel T) → (RolePort T a → Bits s) → K)
    (θ : MapType) (d : Bits h) (x : Fin θ.degree.val → Bits s) : K :=
  if ha : ∃ a, code a = d then
    let a := ha.choose
    if hn : ∀ u, (R.slot a u).val < θ.degree.val then
      coefficient a (fun u => x ⟨(R.slot a u).val,hn u⟩) else 0
  else 0

/-- The single, map-independent specification used on every compressed map. -/
def spec {K : Type*} [Zero K] (coefficient : (a : RoleLabel T) → (RolePort T a → Bits s) → K) :
    Spec K s h where
  vertexOK θ d := ∃ a, code a = d ∧ R.recordOK a.1 ∧ (R.marked a ↔ θ.root = true) ∧ R.Fits θ a
  edgeOK x y := ∃ u v, R.AtHeader code x u ∧ R.AtHeader code y v ∧ PairTest R.patchId R.oldEdge u v
  tensor := R.entry code coefficient

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)

private theorem fits_iff (z : V → RoleLabel T) (v : V) :
    R.Fits (M.typeAt v) (z v) ↔ VertexTest T (actualSlots M) R.slot z v := by
  have port (i : Fin 4) (b : Bool) :
      (∃ k : Fin (M.typeAt v).degree.val, slot4 _ k = i ∧ (M.typeAt v).direction k = b) ↔
      (∃ p : M.graph.Port v, actualSlots M v p = i ∧ p.val.2 = b) := by
    constructor
    · rintro ⟨k,hk,hb⟩
      refine ⟨(M.num v).symm k, ?_,hb⟩
      exact ((congrArg (slot4 (M.typeAt v)) ((M.num v).apply_symm_apply k))).trans hk
    · rintro ⟨p,hp,hb⟩
      refine ⟨M.num v p,hp,?_⟩
      exact ((view M).direction_slot v p).trans hb
  unfold Fits VertexTest
  simp only [port]

/-- The decoder's exact vertex, root and pairing checks for an actual map. -/
def Accepts (z : V → RoleLabel T) : Prop :=
  (∀ v, R.recordOK (z v).1) ∧ (∀ v, R.marked (z v) ↔ v = M.root) ∧
    ∃ hv : ∀ v, VertexTest T (actualSlots M) R.slot z v,
      ∀ e, PairTest R.patchId R.oldEdge (readEnd hv e false) (readEnd hv e true)

private theorem end_ext {u w : End T} (ho : owner T u = owner T w)
    (hn : endNumber R.slot u = endNumber R.slot w) : u = w := by
  have number {a : RoleLabel T} (p : End T) (hp : owner T p = a) :
      R.slot a ⟨p,hp⟩ = endNumber R.slot p := by subst a; rfl
  have he := (R.slot (owner T w)).injective ((number u ho).trans hn)
  exact congrArg Subtype.val he

private theorem header_iff (z : V → RoleLabel T)
    (hv : ∀ v, VertexTest T (actualSlots M) R.slot z v) (e : E) (b : Bool) (u : End T) :
    R.AtHeader code ((view M).endpoint (code ∘ z) e b) u ↔ u = readEnd hv e b := by
  have ownerEq := owner_readEnd hv e b
  have slotEq := number_readEnd hv e b
  constructor
  · rintro ⟨hc,hs⟩
    exact R.end_ext ((code.injective hc).trans ownerEq.symm) (hs.trans slotEq.symm)
  · rintro rfl
    exact ⟨congrArg code ownerEq,slotEq⟩

variable {K : Type*} [Zero K] (coefficient : (a : RoleLabel T) → (RolePort T a → Bits s) → K)

theorem valid_encoded_iff (z : V → RoleLabel T) :
    (R.spec code coefficient).Valid (view M) (code ∘ z) ↔ R.Accepts M z := by
  have vertex (v : V) :
      (R.spec code coefficient).vertexOK (M.typeAt v) (code (z v)) ↔
        R.recordOK (z v).1 ∧ (R.marked (z v) ↔ v = M.root) ∧
        VertexTest T (actualSlots M) R.slot z v := by
    change (∃ a, code a = code (z v) ∧ _) ↔ _
    have root : (M.typeAt v).root = true ↔ v = M.root := by simp [RootedMap.typeAt]
    simp only [EmbeddingLike.apply_eq_iff_eq, root]
    constructor
    · rintro ⟨_,rfl,hR,hM,hF⟩
      exact ⟨hR,hM,(R.fits_iff M z v).mp hF⟩
    · rintro ⟨hR,hM,hF⟩
      exact ⟨_,rfl,hR,hM,(R.fits_iff M z v).mpr hF⟩
  have edges (hv : ∀ v, VertexTest T (actualSlots M) R.slot z v) (e : E) :
      (R.spec code coefficient).edgeOK ((view M).endpoint (code ∘ z) e false)
        ((view M).endpoint (code ∘ z) e true) ↔
        PairTest R.patchId R.oldEdge (readEnd hv e false) (readEnd hv e true) := by
    change (∃ u v, R.AtHeader _ _ _ ∧ R.AtHeader _ _ _ ∧ _) ↔ _
    simp only [R.header_iff code M z hv]
    constructor
    · rintro ⟨_,_,rfl,rfl,hh⟩
      exact hh
    · intro hh
      exact ⟨_,_,rfl,rfl,hh⟩
  constructor
  · rintro ⟨hV,hE⟩
    have hs := fun v => (vertex v).mp (hV v)
    let hv := fun v => (hs v).2.2
    exact ⟨fun v => (hs v).1, fun v => (hs v).2.1, hv, fun e => (edges hv e).mp (hE e)⟩
  · rintro ⟨hR,hM,hv,he⟩
    exact ⟨fun v => (vertex v).mpr ⟨hR v,hM v,hv v⟩, fun e => (edges hv e).mpr (he e)⟩

/-- Acceptance rejects all unused words, and a passing word at every vertex
decodes to exactly one assignment of roles passing the decoder tests. -/
theorem valid_iff (d : V → Bits h) :
    (R.spec code coefficient).Valid (view M) d ↔
      ∃! z : V → RoleLabel T, code ∘ z = d ∧ R.Accepts M z := by
  constructor
  · intro ok
    choose z hc _ using ok.1
    have hd : code ∘ z = d := funext hc
    refine ⟨z,⟨hd,(R.valid_encoded_iff code M coefficient z).mp (hd ▸ ok)⟩,?_⟩
    exact fun z' hz' => funext fun v => code.injective (congrFun (hz'.1.trans hd.symm) v)
  · rintro ⟨z,⟨rfl,hz⟩,_⟩
    exact (R.valid_encoded_iff code M coefficient z).mpr hz

/-- On an occupied type, the local tensor receives each wire index at the
actual port corresponding to the prescribed role port. -/
theorem entry_at_role (z : V → RoleLabel T) (hv : ∀ v, VertexTest T (actualSlots M) R.slot z v)
    (v : V) (x : M.graph.Port v → Bits s) :
    (R.spec code coefficient).tensor (M.typeAt v) (code (z v))
      (fun i => x ((M.num v).symm i)) =
    coefficient (z v) (fun u => x ((Equiv.ofBijective _ (readPort_bijective hv v)).symm u)) := by
  have num (u : RolePort T (z v)) :
      R.slot (z v) u = actualSlots M v ((Equiv.ofBijective _ (readPort_bijective hv v)).symm u) := by
    let p := (Equiv.ofBijective _ (readPort_bijective hv v)).symm u
    have hp : readPort hv p = u := (Equiv.ofBijective _ (readPort_bijective hv v)).apply_symm_apply u
    exact (congrArg (R.slot _) hp.symm).trans (readPort_spec hv p).1
  simp only [spec]
  unfold entry
  split
  next h =>
    have hh := code.injective h.choose_spec
    dsimp only
    rw [hh]
    split
    next hn =>
      apply congrArg (coefficient (z v))
      funext u
      apply congrArg x
      apply (M.num v).injective
      exact ((M.num v).apply_symm_apply ⟨_,hn u⟩).trans (Fin.ext (congrArg (fun i : Fin 4 => i.val) (num u)))
    next hn =>
      exact False.elim (hn fun u => (congrArg (fun i : Fin 4 => i.val) (num u)) ▸ (M.num v _).isLt)
  next h => exact False.elim (h ⟨_,rfl⟩)

/-- The code identifies accepted role assignments bijectively with the passing
bit decorations. -/
def acceptedEquiv :
    {z : V → RoleLabel T // R.Accepts M z} ≃
      {d : V → Bits h // (R.spec code coefficient).Valid (view M) d} :=
  Equiv.ofBijective
    (fun z => ⟨code ∘ z.val, (R.valid_encoded_iff code M coefficient z.val).mpr z.property⟩)
    ⟨by
        intro z y he
        apply Subtype.ext
        exact funext fun v => code.injective (congrFun (congrArg Subtype.val he) v),
     by
        intro d
        obtain ⟨z,⟨hz,ha⟩,_⟩ := (R.valid_iff code M coefficient d.val).mp d.property
        exact ⟨⟨z,ha⟩,Subtype.ext hz⟩⟩

@[simp] theorem acceptedEquiv_val (z : {z : V → RoleLabel T // R.Accepts M z}) :
    (R.acceptedEquiv code M coefficient z).val = code ∘ z.val := rfl

section Contraction

variable {A : Type*} [CommSemiring A]
    (C : (a : RoleLabel T) → (RolePort T a → Bits s) → A)

/-- Original, role-indexed contraction on an accepted replacement. -/
def roleContraction (z : {z : V → RoleLabel T // R.Accepts M z}) : A :=
  let hv := z.property.2.2.choose
  M.graph.contraction (A := fun _ => Bits s) (fun v x =>
    C (z.val v) (fun u => x ((Equiv.ofBijective _ (readPort_bijective hv v)).symm u)))

theorem decoratedContraction_role (z : {z : V → RoleLabel T // R.Accepts M z}) :
    (R.spec code C).decoratedContraction (view M) (code ∘ z.val) = R.roleContraction M C z := by
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.prod_congr rfl
  intro v _
  exact R.entry_at_role code M C z.val z.property.2.2.choose v _

/-- The functional of the compressed uniform tables sums the contractions
of exactly the accepted role-labelled replacements. -/
theorem Z_eq_accepted [Fintype (RoleLabel T)] (N : ℕ) :
    Z N (width s h) (R.spec code C).compiled =
      ∑ c : MapClass N, ∑ z : {z // R.Accepts c.out.map z}, R.roleContraction c.out.map C z := by
  rw [DecoratedMaps.Z_eq_sum_valid_classes, ← DecoratedMaps.Family.sum_valid_classes]
  apply Finset.sum_congr rfl
  intro c _
  symm
  apply Fintype.sum_equiv (R.acceptedEquiv code c.out.map C)
  intro z
  exact (R.decoratedContraction_role code c.out.map C z).symm

include code C in
/-- Isomorphisms transport the decoded roles by relabeling vertices, with
the same checked record, list position, role number and mark. -/
theorem accepts_iso {W D : Type*} [Fintype W] [Fintype D] [DecidableEq W]
    {H : RootedMap W D} (f : M.Iso H) (z : V → RoleLabel T) (z' : W → RoleLabel T)
    (he : ∀ v, z' (f.vertex v) = z v) :
    R.Accepts M z ↔ R.Accepts H z' := by
  rw [← R.valid_encoded_iff code M C, ← R.valid_encoded_iff code H C]
  exact (R.spec code C).valid_iso f _ _ (fun v => congrArg code (he v))

/-- The class family for the reverse construction has actual tree roles as
labels. Its transport preserves every underlying role name. -/
def acceptedFamily (N : ℕ) : DecoratedMaps.Family N where
  Label A := {z // R.Accepts A.map z}
  move {A B} f :=
    { toFun z := ⟨z.val ∘ f.vertex.symm, (R.accepts_iso code A.map C f z.val _ (by simp)).mp z.property⟩
      invFun z := ⟨z.val ∘ f.vertex, (R.accepts_iso code A.map C f _ z.val (fun _ => rfl)).mpr z.property⟩
      left_inv := fun z => Subtype.ext (by funext v; simp)
      right_inv := fun z => Subtype.ext (by funext v; simp) }
  move_refl _ _ := rfl
  move_trans _ _ _ := rfl

instance [Fintype (RoleLabel T)] (N : ℕ) (A : MapRep N) :
    Fintype ((R.acceptedFamily code C N).Label A) :=
  inferInstanceAs (Fintype {z // R.Accepts A.map z})

/-- Original tensor contraction as a function on accepted labelled map classes. -/
def acceptedWeight {N : ℕ} : (R.acceptedFamily code C N).Class → A :=
  Quotient.lift (fun x : (R.acceptedFamily code C N).Rep => R.roleContraction x.1.map C x.2) (by
    rintro a b ⟨f,hf⟩
    refine (R.decoratedContraction_role code a.1.map C a.2).symm.trans
      (((R.spec code C).decoratedContraction_iso f _ _ ?_).trans
        (R.decoratedContraction_role code b.1.map C b.2))
    intro v
    have := congrFun (congrArg Subtype.val hf) (f.vertex v)
    change (a.2.val ∘ f.vertex.symm) (f.vertex v) = b.2.val (f.vertex v) at this
    exact congrArg code (by simpa using this.symm))

theorem Z_eq_role_classes [Fintype (RoleLabel T)] (N : ℕ) :
    Z N (width s h) (R.spec code C).compiled =
      ∑ q : (R.acceptedFamily code C N).Class, R.acceptedWeight code C q := by
  rw [R.Z_eq_accepted code C, ← DecoratedMaps.Family.sum_valid_classes]
  rfl

end Contraction

/-- Hardwiring the catalogue's role and slot tests preserves the weight
bound of the original local tensor entries. -/
theorem tensor_hasFormula {F X : Type*} [Field F] {W : ℕ} (hW : 1 ≤ W)
    (C : (a : RoleLabel T) → (RolePort T a → Bits s) → MvPolynomial X F)
    (hC : ∀ a x, PlanarPatch.HasFormula W (C a x)) (θ : MapType) (d : Bits h)
    (x : Fin θ.degree.val → Bits s) : PlanarPatch.HasFormula W ((R.spec code C).tensor θ d x) := by
  change PlanarPatch.HasFormula W (R.entry code C θ d x)
  unfold entry
  split
  · dsimp only
    split
    · exact hC ..
    · simpa using (PlanarPatch.HasFormula.const (I := X) (0 : F)).mono hW
  · simpa using (PlanarPatch.HasFormula.const (I := X) (0 : F)).mono hW

end LocalRules
end PortGraph.ReplacementTemplate

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementForwardMap
section
/-! # The rooted numbered map of a forward replacement

Number each assembled port by its position at its template role. The
local-to-global port equivalence preserves both internal darts and named
stubs. Consequently the forward decoration passes exactly the tests used
to read role tables, and its numbers are the numbers used by reconstruction.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.ReplacementTemplate.Forward

universe u
variable {O J I : Type u} {T : J → ReplacementTemplate.{u,u,u}}
    [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire] [∀ j, Fintype (T j).Stub]
    (tag : O ↪ J) (C : StubPairing (fun i => (T (tag i)).Stub))

/-- The consecutive numbering selected on every catalogue term, before
choosing the occurrences in a map. -/
abbrev PortOrder (T : J → ReplacementTemplate.{u,u,u})
    [∀ j, Fintype (T j).Wire] [∀ j, Fintype (T j).Stub] :=
  ∀ j (v : (T j).Role), LocalPort (T j) v ≃ Fin (Fintype.card (LocalPort (T j) v))

variable (num3 : PortOrder T) (degree : ∀ j v, Fintype.card (LocalPort (T j) v) ≤ 3)

/-- The four-slot lookup generated by the catalogue's consecutive numbers. -/
def slotOfOrders : Numbering T :=
  catalogueNumbering T fun a => (num3 a.1 a.2).toEmbedding.trans
    (Fin.castLEEmb ((degree a.1 a.2).trans (by decide : 3 ≤ 4)))

/-- Use the catalogue port orders in each selected occurrence. -/
def pieceNumbering : StubPairing.PieceNumbering (pieces (T := T) tag) :=
  fun i v => num3 (tag i) v

omit [∀ j, Fintype (T j).Stub] in
/-- Reading an actual port with the decoder's end names gives its internal
dart or named stub in the piece's local port equivalence. -/
theorem localPortEquiv_portRole (i : O) (v : (T (tag i)).Role) (p : (graph tag C).Port ⟨i,v⟩) :
    localPortEquiv T ⟨tag i,v⟩ (portRole tag C ⟨i,v⟩ p) =
      C.portEquiv (pieces (T := T) tag) i v p := by
  let P := pieces (T := T) tag
  let name : (Σ i, StubPairing.PieceDart P i) → End T
    | ⟨i,.inl (e,b)⟩ => .inl (⟨tag i,e⟩,b)
    | ⟨i,.inr s⟩ => .inr ⟨tag i,s⟩
  have hn (q : C.Edge P × Bool) : namedEnd tag C q = name (C.dartEquiv P q) := by
    rcases q with ⟨e | ⟨j,d⟩,b⟩ <;> rfl
  have readLocal (a : LocalPort (T (tag i)) v) :
      name ⟨i,StubPairing.piecePorts P i ⟨v,a⟩⟩ = (tagPort T (tag i) v a).val := by
    cases a <;> rfl
  have he : portRole tag C ⟨i,v⟩ p =
      (localPortEquiv T ⟨tag i,v⟩).symm (C.portEquiv P i v p) := by
    apply Subtype.ext
    exact (hn p.val).trans ((congrArg name (C.dartEquiv_port P i v p)).trans (readLocal _))
  exact (congrArg (localPortEquiv T ⟨tag i,v⟩) he).trans ((localPortEquiv T ⟨tag i,v⟩).apply_symm_apply _)

/-- The catalogue assembly rotation, using the incidence coordinates. -/
abbrev assemblyRotation [Fintype O] :=
  (C.assembleNumbering (pieces (T := T) tag) (pieceNumbering tag num3)).rotation

variable [Fintype O] [dec : DecidableEq (StubPairing.Vertex (pieces (T := T) tag))]
    (root : StubPairing.Vertex (pieces (T := T) tag))
    (reach : C.occurrenceGraph.ConnectedFrom root.1)

/-- The root is the marked role of the old root occurrence. The tree
structure of each catalogue term supplies its internal connectivity. -/
def asMap : RootedMap (StubPairing.Vertex (pieces (T := T) tag)) (C.Edge (pieces tag)) where
  graph := graph tag C
  root := root
  num := fun ⟨i,v⟩ => ((C.portEquiv (pieces tag) i v).trans (num3 (tag i) v)).trans
    (finCongr (Fintype.card_congr (C.portEquiv (pieces tag) i v)).symm)
  degree := fun ⟨i,v⟩ => (Fintype.card_congr (C.portEquiv (pieces tag) i v)).le.trans
    ((degree (tag i) v).trans (by decide))
  connected := C.assemble_connected (pieces tag) root.2 reach
    (fun i => ⟨(T (tag i)).root,(T (tag i)).tree.connected⟩)

local notation "M" => asMap tag C num3 degree root reach
local notation "L" => label (T := T) tag
local notation "slots" => slotOfOrders num3 degree

/-- The turn permutation is the one used by the assembly sphericity theorem,
independently of the implementation of vertex equality. -/
theorem asMap_turn : (M).num.turn = (assemblyRotation tag C num3).turn := by
  let fixed : DecidableEq (StubPairing.Vertex (pieces (T := T) tag)) :=
    @Sigma.instDecidableEqSigma O (fun i => (pieces (T := T) tag i).Vertex)
      (fun _ _ => Classical.propDecidable _) (fun _ _ _ => Classical.propDecidable _)
  obtain rfl : dec = fixed := Subsingleton.elim _ _
  rfl

theorem asMap_spherical [DecidableEq (C.Edge (pieces (T := T) tag))] (h : (assemblyRotation tag C num3).picture.GenusZero) :
    (M).Spherical := by
  have he : (M).num.rotation = assemblyRotation tag C num3 := by
    cases hrot : (M).num.rotation with
    | mk a ha =>
      cases hold : assemblyRotation tag C num3 with
      | mk b hb =>
        have ht := asMap_turn tag C num3 degree root reach
        change (M).num.rotation.turn = _ at ht
        rw [hrot,hold] at ht
        cases ht
        rfl
  change (M).num.rotation.picture.GenusZero
  rw [he]
  exact h

theorem asMap_slot_val (v : StubPairing.Vertex (pieces (T := T) tag)) (p : (graph tag C).Port v) :
    ((M).num v p).val = (slots _ (portRole tag C v p)).val := by
  obtain ⟨i,v⟩ := v
  change ((num3 (tag i) v) (C.portEquiv (pieces (T := T) tag) i v p)).val =
    ((num3 (tag i) v) (localPortEquiv T ⟨tag i,v⟩ (portRole tag C ⟨i,v⟩ p))).val
  exact congrArg (fun x : LocalPort (T (tag i)) v => (num3 (tag i) v x).val)
    (localPortEquiv_portRole tag C i v p).symm

theorem actualSlots_asMap : actualSlots (M) = numbering tag C slots := by
  funext v
  apply Function.Embedding.ext
  intro p
  exact Fin.ext (asMap_slot_val tag C num3 degree root reach v p)

/-- Both sides of every wire use the number of the actual named template end. -/
theorem asMap_portNumber (e : C.Edge (pieces (T := T) tag)) (b : Bool) :
    (M).portNumber e b = (endNumber slots (namedEnd tag C (e,b))).val := by
  let p : (graph tag C).Port ((graph tag C).vertex e b) := ⟨(e,b),rfl⟩
  have number {a : RoleLabel T} (u : RolePort T a) : slots a u = endNumber slots u.val := by
    obtain ⟨u,rfl⟩ := u
    rfl
  exact (asMap_slot_val tag C num3 degree root reach _ p).trans
    (congrArg Fin.val (number (portRole tag C _ p)))

/-- The concrete smaller map with its forward assignment of roles passes
the same vertex, root and paired-wire tests used by the uniform tables. -/
theorem asMap_accepts (R : LocalRules (I := I) T) (hslot : R.slot = slots)
    (records : ∀ i, R.recordOK (tag i)) (mark : ∀ v, R.marked (L v) ↔ v = root)
    (orient : ∀ e b, (T (tag (C.ends (e,b)).1)).direction (C.ends (e,b)).2 = b)
    (distinct : Function.Injective (R.patchId ∘ tag))
    (old : ∀ e : C.Wire, R.oldEdge (liftTag tag _ (C.ends (e,false))) (liftTag tag _ (C.ends (e,true)))) :
    R.Accepts (M) L := by
  refine ⟨fun v => records v.1,mark,?_⟩
  have eqNum : actualSlots (M) = numbering tag C R.slot := by rw [hslot,actualSlots_asMap]
  change ∃ hv : ∀ v, VertexTest T (actualSlots (M)) R.slot L v,
    ∀ e, PairTest R.patchId R.oldEdge (readEnd hv e false) (readEnd hv e true)
  rw [eqNum]
  exact ⟨vertexTests tag C R.slot orient,edgeTests tag C R.slot orient R.patchId R.oldEdge distinct old⟩

end PortGraph.ReplacementTemplate.Forward

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementSmallIso
section
/-! # Recovering the smaller decorated map up to rooted isomorphism

Changing the names of the occurrences preserves every tag, including the
chosen list index. The isomorphism uses the actual internal and exterior
wire bijections of the tree decoder.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.ReplacementTemplate

variable {J I O : Type} {T : J → ReplacementTemplate.{0,0,0}}
  [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire]
  {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {H : RootedMap V E}
  {slot : Numbering T} {z : V → RoleLabel T} {patchId : J → I}
  {oldEdge : (Σ j, (T j).Stub) → (Σ j, (T j).Stub) → Prop}
  (hv : ∀ v, VertexTest T (actualSlots H) slot z v)
  (he : ∀ e, PairTest patchId oldEdge (readEnd hv e false) (readEnd hv e true))

/-- Transport an object in any template family along equality of its tag. -/
def atTag (F : J → Type) {j k : J} (eq : j = k) : F j ≃ F k := Equiv.cast (congrArg F eq)

private theorem pack_atTag (F : J → Type) {j k : J} (eq : j = k) (v : F j) :
    (⟨k,atTag F eq v⟩ : Σ j,F j) = ⟨j,v⟩ := by subst k; rfl

variable (tag : O ↪ J) (C : StubPairing (fun i => (T (tag i)).Stub))
  (occ : Copies (T := T) z ≃ O) (tagEq : ∀ c, c.1 = tag (occ c))
  (extWire : OutsideEdge hv ≃ C.Wire)

/-- Preservation of the paired cuts retains the endpoint occurrence and its
old stub after changing the role and wire coordinates by tag equality. -/
abbrev Paired : Prop := ∀ (e : OutsideEdge hv) b,
  Equiv.sigmaCongr occ (fun c => atTag (fun j => (T j).Stub) (tagEq c)) (endsEquiv hv he (e,b)) =
    C.ends (extWire e,b)

variable (paired : Paired hv he tag C occ tagEq extWire)

/-- Re-index all the decoded pieces by any occurrence coordinates bearing
the same template tags and paired exterior ends. -/
def assemblyChange :
    StubPairing.AssemblyIso (decodedPairing hv he) C (treePiece (T := T) (z := z)) (Forward.pieces tag) where
  occ := occ
  vertex c := atTag (fun j => (T j).Role) (tagEq c)
  wire c := atTag (fun j => (T j).Wire) (tagEq c)
  stub c := atTag (fun j => (T j).Stub) (tagEq c)
  outsideWire := extWire
  incidence c e b := by
    have aux {j k : J} (h : j = k) (e : (T j).Wire) (b : Bool) :
        atTag (fun j => (T j).Role) h ((T j).graph.vertex e b) =
          (T k).graph.vertex (atTag (fun j => (T j).Wire) h e) b := by subst k; rfl
    exact aux (tagEq c) e b
  attach c s := by
    have aux {j k : J} (h : j = k) (s : (T j).Stub) :
        atTag (fun j => (T j).Role) h ((T j).attach s) =
          (T k).attach (atTag (fun j => (T j).Stub) h s) := by subst k; rfl
    exact aux (tagEq c) s
  ends := paired

local notation "changeMap" => assemblyChange hv he tag C occ tagEq extWire paired

/-- The actual smaller vertex goes to its role in the matching occurrence. -/
def smallVertices : V ≃ StubPairing.Vertex (Forward.pieces (T := T) tag) :=
  (vertexEquiv hv he).trans (changeMap).vertices

/-- All internal wires keep their wire role, and all exterior wires map by
the prescribed bijection of the two sets of cut edges. -/
def smallEdges : E ≃ C.Edge (Forward.pieces (T := T) tag) := (decodedEdge hv he).trans (changeMap).edges

local notation "sv" => smallVertices hv he tag C occ tagEq extWire paired
local notation "se" => smallEdges hv he tag C occ tagEq extWire paired

theorem smallLabel (v : V) : Forward.label tag (sv v) = z v :=
  (pack_atTag (fun i => (T i).Role) (tagEq (vertexEquiv hv he v).1) _).trans (vertexEquiv_role hv he v)

theorem smallIncidence (e : E) (b : Bool) :
    sv (H.graph.vertex e b) = (Forward.graph tag C).vertex (se e) b :=
  (congrArg (changeMap).vertices (decoded_incidence hv he e b)).trans ((changeMap).map_incidence _ _)

theorem smallEnd (e : E) (b : Bool) : Forward.namedEnd tag C (se e,b) = readEnd hv e b := by
  obtain ⟨(q|q),rfl⟩ := (edgePartition hv).surjective e
  · have hw : decodedEdge hv he (edgePartition hv (.inl q)) = Sum.inl q :=
      congrArg ((Equiv.refl _).sumCongr (wireEquiv hv he)) ((edgePartition hv).symm_apply_apply (.inl q))
    change Forward.namedEnd tag C ((changeMap).edges (decodedEdge hv he _),b) = readEnd hv q.val b
    rw [hw, readEnd_stub hv he q b]
    apply congrArg Sum.inr
    change Forward.liftTag tag (fun j => (T j).Stub) (C.ends (extWire q,b)) = _
    rw [← paired q b]
    exact pack_atTag (fun i => (T i).Stub) (tagEq (endsEquiv hv he (q,b)).1) _
  · have hw : decodedEdge hv he (edgePartition hv (.inr q)) = Sum.inr (wireEquiv hv he q) :=
      congrArg ((Equiv.refl _).sumCongr (wireEquiv hv he)) ((edgePartition hv).symm_apply_apply (.inr q))
    change Forward.namedEnd tag C ((changeMap).edges (decodedEdge hv he _),b) = readEnd hv q.val b
    rw [hw, readEnd_wire hv he q b]
    exact congrArg (fun x => Sum.inl (x,b)) (pack_atTag (fun i => (T i).Wire) (tagEq (wireEquiv hv he q).1) _)

variable [Fintype O] [DecidableEq (StubPairing.Vertex (Forward.pieces (T := T) tag))]
  (H' : RootedMap (StubPairing.Vertex (Forward.pieces (T := T) tag)) (C.Edge (Forward.pieces tag)))
  (src : H'.graph = Forward.graph tag C) (marked : RoleLabel T → Prop)
  (root : ∀ v, marked (z v) ↔ v = H.root)
  (root' : ∀ v, marked (Forward.label tag v) ↔ v = H'.root)
  (ports : ∀ e b, H'.portNumber e b = (endNumber slot (Forward.namedEnd tag C (e,b))).val)

/-- The forward replacement constructed on the recovered occurrences is
isomorphic to the smaller input, preserving the record, list position, and
role at each original vertex. -/
def smallIso : H.Iso H' where
  vertex := sv
  edge := se
  incidence e b := by rw [src]; exact smallIncidence hv he tag C occ tagEq extWire paired e b
  root := (root' _).mp ((smallLabel hv he tag C occ tagEq extWire paired H.root).symm ▸ (root _).mpr rfl)
  number e b := by
    rw [ports,smallEnd hv he tag C occ tagEq extWire paired]
    exact (congrArg Fin.val (number_readEnd hv e b)).symm

end PortGraph.ReplacementTemplate

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementAcceptedRep
section
/-! # An accepted replacement on its finite representative -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.ReplacementTemplate.LocalRules
open UniformDecorations
variable {J I B V E : Type} {T : J → ReplacementTemplate.{0,0,0}} (R : LocalRules (I := I) T)
    {s h N : ℕ} (code : RoleLabel T ↪ Bits h) [CommSemiring B]
    (coefficient : (a : RoleLabel T) → (RolePort T a → Bits s) → B)
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : RootedMap V E) (cap : Fintype.card V ≤ N) (hs : M.Spherical)
    (z : V → RoleLabel T) (hz : R.Accepts M z)

/-- Give the vertices and edges of the accepted replacement consecutive
integer names, carrying its uniquely determined role assignment along. -/
def acceptedRep : (R.acceptedFamily code coefficient N).Rep :=
  let f := M.toRepIso cap hs
  ⟨M.toRep cap hs, z ∘ f.vertex.symm,
    (R.accepts_iso code M coefficient f z _ (fun v => congrArg z (f.vertex.symm_apply_apply v))).mp hz⟩

@[simp] theorem acceptedRep_role (v : V) :
    (R.acceptedRep code coefficient M cap hs z hz).2.val ((M.toRepIso cap hs).vertex v) = z v :=
  congrArg z ((M.toRepIso cap hs).vertex.symm_apply_apply v)

theorem acceptedRep_weight :
    R.acceptedWeight code coefficient ((R.acceptedFamily code coefficient N).classOf
      (R.acceptedRep code coefficient M cap hs z hz)) = R.roleContraction M coefficient ⟨z,hz⟩ := by
  let f := M.toRepIso cap hs
  let a := R.acceptedRep code coefficient M cap hs z hz
  change R.roleContraction a.1.map coefficient a.2 = _
  refine (R.decoratedContraction_role code a.1.map coefficient a.2).symm.trans ?_
  refine Eq.trans ?_ (R.decoratedContraction_role code M coefficient ⟨z,hz⟩)
  symm
  apply (R.spec code coefficient).decoratedContraction_iso f
  exact fun v => congrArg code (R.acceptedRep_role code coefficient M cap hs z hz v)

/-- Replacing the finite presentation of an accepted labelled map gives the
same class. -/
theorem acceptedRep_iso {W D : Type} [Fintype W] [Fintype D] [DecidableEq W] [DecidableEq D]
    (H : RootedMap W D) (capH : Fintype.card W ≤ N) (sH : H.Spherical)
    (y : W → RoleLabel T) (hy : R.Accepts H y)
    (f : M.Iso H) (h : ∀ v, y (f.vertex v) = z v) :
    (R.acceptedFamily code coefficient N).IsIso (R.acceptedRep code coefficient M cap hs z hz)
      (R.acceptedRep code coefficient H capH sH y hy) := by
  let fM := M.toRepIso cap hs
  let fH := H.toRepIso capH sH
  let iso := (fM.symm.trans f).trans fH
  refine ⟨iso, Subtype.ext ?_⟩
  funext v
  obtain ⟨v,rfl⟩ := iso.vertex.surjective v
  change (z ∘ fM.vertex.symm) (iso.vertex.symm (iso.vertex v)) = (y ∘ fH.vertex.symm) (iso.vertex v)
  rw [iso.vertex.symm_apply_apply]
  change z (fM.vertex.symm v) = y (fH.vertex.symm (fH.vertex (f.vertex (fM.vertex.symm v))))
  rw [fH.vertex.symm_apply_apply, h]

end PortGraph.ReplacementTemplate.LocalRules

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementForwardTransport
section
/-! # Transport of a forward tree replacement under change of occurrence names

Matching the record and list index at each occurrence identifies every
internal role, wire and boundary stub. An isomorphism of the original
cut wires then transports the resulting numbered, role-labelled maps.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.ReplacementTemplate.Forward

variable {O O' J : Type} {T : J → ReplacementTemplate.{0,0,0}}
  [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire]
  {tag : O ↪ J} {tag' : O' ↪ J}
  {C : StubPairing (fun i => (T (tag i)).Stub)} {D : StubPairing (fun i => (T (tag' i)).Stub)}
  (occ : O ≃ O') (eqTag : ∀ i, tag i = tag' (occ i)) (outside : C.Wire ≃ D.Wire)

/-- All old cuts retain their orientation and their endpoint in each template. -/
abbrev KeepsEnds : Prop := ∀ e b,
  Equiv.sigmaCongr occ (fun i => atTag (fun j => (T j).Stub) (eqTag i)) (C.ends (e,b)) =
    D.ends (outside e,b)

variable (ends : KeepsEnds occ eqTag outside)

/-- Reindex the pieces of a forward replacement by equal catalogue tags. -/
def transportAssembly : StubPairing.AssemblyIso C D (pieces tag) (pieces tag') where
  occ := occ
  vertex i := atTag (fun j => (T j).Role) (eqTag i)
  wire i := atTag (fun j => (T j).Wire) (eqTag i)
  stub i := atTag (fun j => (T j).Stub) (eqTag i)
  outsideWire := outside
  incidence i e b := by
    have same {j k : J} (eq : j = k) (e : (T j).Wire) :
        atTag (fun j => (T j).Role) eq ((T j).graph.vertex e b) =
          (T k).graph.vertex (atTag (fun j => (T j).Wire) eq e) b := by subst k; rfl
    exact same (eqTag i) e
  attach i s := by
    have same {j k : J} (eq : j = k) (s : (T j).Stub) :
        atTag (fun j => (T j).Role) eq ((T j).attach s) =
          (T k).attach (atTag (fun j => (T j).Stub) eq s) := by subst k; rfl
    exact same (eqTag i) s
  ends := ends

private theorem pack_cast (F : J → Type) {j k : J} (h : j = k) (x : F j) :
    (⟨k,atTag F h x⟩ : Σ a, F a) = ⟨j,x⟩ := by subst k; rfl

local notation "A" => transportAssembly occ eqTag outside ends

/-- The entire role label is retained, including the selected list index. -/
theorem transport_label (v : StubPairing.Vertex (pieces (T := T) tag)) :
    label tag' ((A).vertices v) = label tag v :=
  pack_cast (fun j => (T j).Role) (eqTag v.1) v.2

/-- The dart at either side of a transported wire reads the same template end. -/
theorem transport_end (e : C.Edge (pieces (T := T) tag)) (b : Bool) :
    namedEnd tag' D ((A).edges e,b) = namedEnd tag C (e,b) := by
  rcases e with e | ⟨i,e⟩
  · change (Sum.inr (liftTag tag' (fun j => (T j).Stub) (D.ends (outside e,b))) : End T) =
      Sum.inr (liftTag tag (fun j => (T j).Stub) (C.ends (e,b)))
    rw [← ends e b]
    exact congrArg Sum.inr (pack_cast (fun j => (T j).Stub) (eqTag _) _)
  · exact congrArg (fun z => Sum.inl (z,b)) (pack_cast (fun j => (T j).Wire) (eqTag i) e)

variable [Fintype O] [Fintype O']
  [DecidableEq (StubPairing.Vertex (pieces (T := T) tag))]
  [DecidableEq (StubPairing.Vertex (pieces (T := T) tag'))]
  (M : RootedMap (StubPairing.Vertex (pieces (T := T) tag)) (C.Edge (pieces tag)))
  (H : RootedMap (StubPairing.Vertex (pieces (T := T) tag')) (D.Edge (pieces tag')))
  (src : M.graph = graph tag C) (dst : H.graph = graph tag' D)
  (marked : RoleLabel T → Prop)
  (root : ∀ v, marked (label tag v) ↔ v = M.root)
  (root' : ∀ v, marked (label tag' v) ↔ v = H.root)
  (slot : Numbering T)
  (ports : ∀ e b, M.portNumber e b = (endNumber slot (namedEnd tag C (e,b))).val)
  (ports' : ∀ e b, H.portNumber e b = (endNumber slot (namedEnd tag' D (e,b))).val)

/-- The distinguished root and consecutive port numbers are preserved. -/
def transportIso : M.Iso H :=
  (A).rootedIso M H src dst
    ((root' _).mp ((transport_label occ eqTag outside ends M.root).symm ▸ (root _).mpr rfl))
    (fun e b => (ports e b).trans (by rw [ports',transport_end occ eqTag outside ends]))

end PortGraph.ReplacementTemplate.Forward

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementRecordRecovery
section
/-! # Re-extraction recovers the literal patch record

After expanding any collection of patch records, sorting by the certified
names in each occurrence returns exactly the saved list. Every numbered
internal pair and every distinguished stub is recovered.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.PatchRecord

variable {J A : Type} {K : ℕ} (R : J → PatchRecord K A)
  (C : StubPairing (fun j => (R j).shape.Stub))

/-- The actual ambient dart of a recorded slot in an expanded occurrence. -/
def ambient (j : J) (p : (R j).shape.Dart) : C.Edge (pieces R) × Bool :=
  (namedDarts R C).symm ⟨⟨j,p.1⟩,p.2⟩

theorem ambient_owner (j : J) (p : (R j).shape.Dart) :
    (graph R C).vertex (ambient R C j p).1 (ambient R C j p).2 = ⟨j,p.1⟩ :=
  (namedDarts_owner R C _).symm.trans (congrArg Sigma.fst ((namedDarts R C).apply_symm_apply _))

theorem ambient_internal (j : J) (e : (R j).shape.Wire) (b : Bool) :
    ambient R C j ((R j).shape.read (.inl (e,b))) = (Sum.inr ⟨j,e⟩,b) := by
  apply (namedDarts R C).symm_apply_eq.mpr
  cases b <;> rfl

theorem ambient_stub (j : J) (s : (R j).shape.Stub) :
    ambient R C j s.val = (Sum.inl (C.ends.symm ⟨j,s⟩).1,(C.ends.symm ⟨j,s⟩).2) := by
  apply (namedDarts R C).symm_apply_eq.mpr
  let f (q : Σ i, (R i).shape.Stub) :
      Σ v : vertices R, Fin ((R v.1).shape.typeAt v.2).degree.val :=
    ⟨⟨q.1,q.2.val.1⟩,q.2.val.2⟩
  exact congrArg f (C.ends.apply_symm_apply ⟨j,s⟩).symm

theorem ambient_pair (j : J) (p : (R j).shape.Dart) (h : (R j).shape.opposite p ≠ p) :
    ambient R C j ((R j).shape.opposite p) = cross (ambient R C j p) := by
  obtain ⟨(⟨e,(_|_)⟩|s),rfl⟩ := (R j).shape.read_bijective.surjective p
  · exact (ambient_internal R C j e true).trans (congrArg cross (ambient_internal R C j e false)).symm
  · change ambient R C j ((R j).shape.opposite ((R j).shape.opposite e.val)) = _
    rw [(R j).shape.involutive]
    exact (ambient_internal R C j e false).trans (congrArg cross (ambient_internal R C j e true)).symm
  · exact False.elim (h s.property)

theorem ambient_stub_exits (j : J) (p : (R j).shape.Dart) (h : (R j).shape.opposite p = p) :
    ((graph R C).vertex (ambient R C j p).1 (!(ambient R C j p).2)).1 ≠ j := by
  let s : (R j).shape.Stub := ⟨p,h⟩
  have he := congrArg Sigma.fst (C.ends.apply_symm_apply ⟨j,s⟩)
  have hx (e : C.Wire) (b : Bool) : (C.ends (e,!b)).1 ≠ (C.ends (e,b)).1 := by
    cases b with
    | false => exact (C.cross e).symm
    | true => exact C.cross e
  have ha := ambient_stub R C j s
  change ambient R C j p = _ at ha
  rw [ha]
  let q := C.ends.symm ⟨j,s⟩
  change ((C.assemble (pieces R)).vertex (.inl q.1) (!q.2)).1 ≠ j
  rw [StubPairing.vertex_exterior]
  exact fun h' => hx q.1 q.2 (h'.trans he.symm)

variable [Fintype J]

/-- The vertices in one expanded occurrence, as an actual finite subset. -/
def occurrence (j : J) : Finset (vertices R) := Finset.univ.filter (fun v => v.1 = j)

@[simp] theorem mem_occurrence (j : J) (v : vertices R) : v ∈ occurrence R j ↔ v.1 = j := by
  simp [occurrence]

def occurrenceEquiv (j : J) : (R j).shape.Vertex ≃ ↥(occurrence R j) where
  toFun i := ⟨⟨j,i⟩,(mem_occurrence R j _).mpr rfl⟩
  invFun v := (mem_occurrence R j _).mp v.property ▸ v.val.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨i,v⟩,h⟩
    obtain rfl : i = j := (mem_occurrence R j _).mp h
    rfl

theorem occurrence_card (j : J) : (occurrence R j).card = (R j).shape.size.val := by
  simpa only [Fintype.card_coe, PatchShape.Vertex, Fintype.card_fin] using
    (Fintype.card_congr (occurrenceEquiv R j)).symm

theorem occurrence_nonempty (j : J) : (occurrence R j).Nonempty := Finset.card_pos.mp
  ((R j).shape.positive.trans_eq (occurrence_card R j).symm)

theorem occurrence_small (j : J) : (occurrence R j).card ≤ K :=
  (occurrence_card R j).trans_le (Nat.le_of_lt_succ (R j).shape.size.isLt)

variable (orient : ∀ (e : C.Wire) (b : Bool), (C.ends (e,b)).2.val.side = b)
  (r : vertices R) (hc : (graph R C).ConnectedFrom r)
  (hr : ∀ v : vertices R, ((R v.1).shape.typeAt v.2).root = decide (v = r))

include orient hr in
/-- The reverse construction followed by canonical extraction recovers each
record, including its full certificate fields, internal edge pairs, and stubs. -/
theorem extract_asMap (name : vertices R ↪ ℕ) (j : J)
    (sorted : StrictMono (fun i : (R j).shape.Vertex => name ⟨j,i⟩)) :
    extract (asMap R C r hc) (labels R) (occurrence R j) name
      (occurrence_nonempty R j) (occurrence_small R j) = R j := by
  apply extract_presented _ _ _ _ _ _ _ (occurrenceEquiv R j) sorted
    (fun i => asMap_typeAt R C orient r hc hr ⟨j,i⟩) (fun _ => rfl)
    (ambient R C j) (ambient_owner R C j)
  · intro p
    refine (asMap_portNumber R C r hc _ _).trans ?_
    exact congrArg (fun q => q.2.val) ((namedDarts R C).apply_symm_apply ⟨⟨j,p.1⟩,p.2⟩)
  · intro p h
    exact fun hin => ambient_stub_exits R C j p h ((mem_occurrence R j _).mp hin)
  · exact ambient_pair R C j

end PortGraph.PatchRecord

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementPairRecovery
section
/-! # Re-extraction preserves the exterior wire pairing

For an expansion indexed by its decoded occurrences, each cut end remains
the same sorted old slot, and re-extraction keeps the same two ends of every
exterior wire. This verifies equality of the pairing used by a second forward
replacement, after transporting stubs along the literal record equalities.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.PatchRecord

variable {A J : Type} {K : ℕ} (R : J → PatchRecord K A) [Fintype J]
  (C : StubPairing (fun j => (R j).shape.Stub))

/-- Every expanded occurrence is exactly one recovered old block. -/
def occurrencePartition : Partition (vertices R) J K where
  part := Sigma.fst
  block := occurrence R
  mem_block := mem_occurrence R
  nonempty := occurrence_nonempty R
  bounded := occurrence_small R

variable (r : vertices R) (hc : (graph R C).ConnectedFrom r) (name : vertices R ↪ ℕ)

/-- Renaming a stub by a literal equality of canonical records. -/
def castStub {U T : PatchRecord K A} (h : U = T) : U.shape.Stub ≃ T.shape.Stub :=
  Equiv.cast (congrArg (fun X : PatchRecord K A => X.shape.Stub) h)

private theorem castStub_label {U T : PatchRecord K A} (h : U = T) (s : U.shape.Stub) :
    T.label (castStub h s).val.1 = U.label s.val.1 := by subst T; rfl

private theorem castStub_slot {U T : PatchRecord K A} (h : U = T) (s : U.shape.Stub) :
    (castStub h s).val.2.val = s.val.2.val := by subst T; rfl

variable (saved : ∀ j, R j = (occurrencePartition R).record (asMap R C r hc) (labels R) name j) (readName : A → ℕ) (names : ∀ v, readName (labels R v) = name v)

include saved names in
theorem cast_stub_dart (j : J) (s : (R j).shape.Stub) :
    (occurrencePartition R).oldDart (asMap R C r hc) (labels R) name j (castStub (saved j) s).val = ambient R C j s.val := by
  let u := castStub (saved j) s
  let v := (occurrencePartition R).vertexAt name j u.val.1
  have hl : labels R v = (R j).label s.val.1 := castStub_label (saved j) s
  have ho : v = ⟨j,s.val.1⟩ := name.injective ((names v).symm.trans
    ((congrArg readName hl).trans (names ⟨j,s.val.1⟩)))
  apply dart_ext (asMap R C r hc)
  · exact (actual_owner (asMap R C r hc) ((occurrencePartition R).vertexAt name j) u.val).trans (ho.trans (ambient_owner R C j s.val).symm)
  · have hs : (asMap R C r hc).portNumber (ambient R C j s.val).1 (ambient R C j s.val).2 = s.val.2.val :=
      (asMap_portNumber R C r hc _ _).trans (congrArg (fun q => q.2.val)
        ((namedDarts R C).apply_symm_apply ⟨⟨j,s.val.1⟩,s.val.2⟩))
    exact (actual_slot (asMap R C r hc) ((occurrencePartition R).vertexAt name j) u.val).trans ((castStub_slot (saved j) s).trans hs.symm)

include saved names in
/-- Both oriented endpoints of a surviving cut edge remain its original
occurrence and old stub, without changing the list position carried separately
by that occurrence. -/
theorem pairing_recovered (e : C.Wire) (b : Bool) :
    (Equiv.sigmaCongrRight (fun j => castStub (saved j))) (C.ends (e,b)) =
      ((occurrencePartition R).pairing (asMap R C r hc) (labels R) name).ends (C.exteriorEquiv (pieces R) e,b) := by
  apply ((occurrencePartition R).cutDarts (asMap R C r hc) (labels R) name).eq_symm_apply.mpr
  let a := C.ends (e,b)
  let u := castStub (saved a.1) a.2
  have hd := cast_stub_dart R C r hc name saved readName names a.1 a.2
  have hs := ambient_stub R C a.1 a.2
  change ambient R C a.1 a.2.val = (Sum.inl (C.ends.symm a).1,(C.ends.symm a).2) at hs
  rw [show C.ends.symm a = (e,b) from C.ends.symm_apply_apply _] at hs
  have h := ((occurrencePartition R).cutDarts_read (asMap R C r hc) (labels R) name a.1 u).trans (hd.trans hs)
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun q : C.Edge (pieces R) × Bool => q.2) h)

end PortGraph.PatchRecord

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementOldIso
section
/-! # Reindexing an assembly of old records

An occurrence bijection carrying the saved records and paired boundary stubs
induces an isomorphism of the expanded numbered maps. The local vertex
coordinates, labels, and numbered ports are preserved.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.PatchRecord

variable {A J L : Type} {K : ℕ}

def castVertex {U V : PatchRecord K A} (h : U = V) : U.shape.Vertex ≃ V.shape.Vertex :=
  Equiv.cast (congrArg (fun X : PatchRecord K A => X.shape.Vertex) h)

def castWire {U V : PatchRecord K A} (h : U = V) : U.shape.Wire ≃ V.shape.Wire :=
  Equiv.cast (congrArg (fun X : PatchRecord K A => X.shape.Wire) h)

/-- Reindexing data for occurrences and for the surviving exterior wires. -/
structure Reindexing (R : J → PatchRecord K A) (S : L → PatchRecord K A)
    (P : StubPairing (fun j => (R j).shape.Stub)) (Q : StubPairing (fun i => (S i).shape.Stub)) where
  occ : J ≃ L
  saved : ∀ j, R j = S (occ j)
  wire : P.Wire ≃ Q.Wire
  ends : ∀ e b, Equiv.sigmaCongr occ (fun j => castStub (saved j)) (P.ends (e,b)) = Q.ends (wire e,b)

namespace Reindexing

variable {R : J → PatchRecord K A} {S : L → PatchRecord K A}
  {P : StubPairing (fun j => (R j).shape.Stub)} {Q : StubPairing (fun i => (S i).shape.Stub)}
  (d : Reindexing R S P Q)

theorem cast_incidence {U V : PatchRecord K A} (h : U = V) (e : U.shape.Wire) (b : Bool) :
    castVertex h (U.toPiece.graph.vertex e b) = V.toPiece.graph.vertex (castWire h e) b := by
  subst V
  rfl

theorem cast_attach {U V : PatchRecord K A} (h : U = V) (s : U.shape.Stub) :
    castVertex h (U.toPiece.attach s) = V.toPiece.attach (castStub h s) := by subst V; rfl

/-- The occurrence change of coordinates on all vertices, wires and stubs. -/
def assembly : StubPairing.AssemblyIso P Q (pieces R) (pieces S) where
  occ := d.occ
  vertex j := castVertex (d.saved j)
  wire j := castWire (d.saved j)
  stub j := castStub (d.saved j)
  outsideWire := d.wire
  incidence j := cast_incidence (d.saved j)
  attach j := cast_attach (d.saved j)
  ends := d.ends

theorem vertex_index (v : vertices R) : (d.assembly.vertices v).2.val = v.2.val := by
  have aux {U V : PatchRecord K A} (h : U = V) (i : U.shape.Vertex) : (castVertex h i).val = i.val := by
    subst V
    rfl
  exact aux (d.saved v.1) v.2

theorem labels (v : vertices R) : PatchRecord.labels R v = PatchRecord.labels S (d.assembly.vertices v) := by
  have aux {U V : PatchRecord K A} (h : U = V) (i : U.shape.Vertex) : U.label i = V.label (castVertex h i) := by
    subst V
    rfl
  exact aux (d.saved v.1) v.2

theorem vertex_type (v : vertices R) :
    (R v.1).shape.typeAt v.2 = (S (d.assembly.vertices v).1).shape.typeAt (d.assembly.vertices v).2 := by
  have aux {U V : PatchRecord K A} (h : U = V) (i : U.shape.Vertex) :
      U.shape.typeAt i = V.shape.typeAt (castVertex h i) := by subst V; rfl
  exact aux (d.saved v.1) v.2

theorem port_slot (e : P.Edge (pieces R)) (b : Bool) :
    (namedDarts R P (e,b)).2.val = (namedDarts S Q (d.assembly.edges e,b)).2.val := by
  rcases e with e | ⟨j,e⟩
  · have slot {U V : PatchRecord K A} (h : U = V) (s : U.shape.Stub) :
        s.val.2.val = (castStub h s).val.2.val := by subst V; rfl
    let number (t : Σ i, (S i).shape.Stub) := t.2.val.2.val
    exact (slot (d.saved _) (P.ends (e,b)).2).trans (congrArg number (d.ends e b))
  · have slot {U V : PatchRecord K A} (h : U = V) (x : U.shape.Wire) :
        (U.shape.read (.inl (x,b))).2.val = (V.shape.read (.inl (castWire h x,b))).2.val := by subst V; rfl
    exact slot (d.saved j) e

variable [Fintype J] [Fintype L] (r : vertices R) (s : vertices S)
  (conn : (graph R P).ConnectedFrom r) (conn' : (graph S Q).ConnectedFrom s)

/-- Agreement between saved and actual types identifies the two marked roots. -/
theorem root_of_types
    (types : ∀ v, (asMap R P r conn).typeAt v = (R v.1).shape.typeAt v.2)
    (types' : ∀ v, (asMap S Q s conn').typeAt v = (S v.1).shape.typeAt v.2) :
    d.assembly.vertices r = s := by
  have h := congrArg MapType.root (((types r).trans (d.vertex_type r)).trans (types' _).symm)
  change decide (r = r) = decide (d.assembly.vertices r = s) at h
  simpa using h.symm

/-- A change of occurrence names and exterior wire names yields an actual
rooted, oriented, port-number-preserving isomorphism of the old maps. -/
def iso (root : d.assembly.vertices r = s) :
    (asMap R P r conn).Iso (asMap S Q s conn') :=
  d.assembly.rootedIso _ _ rfl rfl root fun e b =>
    ((asMap_portNumber R P r conn e b).trans (d.port_slot e b)).trans
      (asMap_portNumber S Q s conn' _ b).symm

end Reindexing
end PortGraph.PatchRecord

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementPairIso
section
/-! # Transport of the canonical cut pairing to another map presentation -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.PatchRecord.Partition

variable {A V E W D J L : Type} {K : ℕ}
  [Fintype V] [Fintype E] [DecidableEq V] [Fintype W] [Fintype D] [DecidableEq W]
  (P : Partition V J K) (Q : Partition W L K) (M : RootedMap V E) (H : RootedMap W D)
  (f : M.Iso H) (occ : J ≃ L) (parts : ∀ v, Q.part (f.vertex v) = occ (P.part v))

/-- Changing presentation preserves cut wires, even if several cut wires
join the same two occurrences. -/
def cutEquiv : M.graph.CrossEdge P.part ≃ H.graph.CrossEdge Q.part :=
  f.edge.subtypeEquiv (by
    intro e
    change (P.part (M.graph.vertex e false) ≠ P.part (M.graph.vertex e true)) ↔
      Q.part (H.graph.vertex (f.edge e) false) ≠ Q.part (H.graph.vertex (f.edge e) true)
    rw [← f.incidence, ← f.incidence, parts, parts, occ.injective.ne_iff])

variable (z : V → A) (z' : W → A) (name : V ↪ ℕ) (name' : W ↪ ℕ)
  (readName : A → ℕ) (hn : ∀ w, readName (z' w) = name' w) (hl : ∀ v, z' (f.vertex v) = z v)
  (saved : ∀ j, P.record M z name j = Q.record H z' name' (occ j))

private theorem castStub_properties {R S : PatchRecord K A} (eq : R = S) (s : R.shape.Stub) :
    S.label (castStub eq s).val.1 = R.label s.val.1 ∧
      (castStub eq s).val.2.val = s.val.2.val := by subst S; exact ⟨rfl,rfl⟩

include saved hn hl in
theorem oldDart_iso (j : J) (s : (P.record M z name j).shape.Stub) :
    Q.oldDart H z' name' (occ j) (castStub (saved j) s).val =
      (f.edge.prodCongr (Equiv.refl Bool)) (P.oldDart M z name j s.val) := by
  let u := castStub (saved j) s
  let v := P.vertexAt name j s.val.1
  let w := Q.vertexAt name' (occ j) u.val.1
  have h := castStub_properties (saved j) s
  have hlabel : z' w = z v := h.1
  have hsite : w = f.vertex v := name'.injective (((hn w).symm.trans
    (congrArg readName (hlabel.trans (hl v).symm))).trans (hn _))
  let p := P.oldDart M z name j s.val
  apply dart_ext H
  · exact (actual_owner H _ u.val).trans (hsite.trans ((congrArg f.vertex
      (actual_owner M _ s.val).symm).trans (f.incidence p.1 p.2)))
  · exact (actual_slot H _ u.val).trans (h.2.trans ((actual_slot M _ s.val).symm.trans (f.number p.1 p.2)))

include saved hn hl in
/-- The extracted, directed pairing is natural for a change of numbered map
presentation, retaining the vertex-stub names determined by full labels. -/
theorem pairing_iso (e : (P.pairing M z name).Wire) (b : Bool) :
    Equiv.sigmaCongr occ (fun j => castStub (saved j)) ((P.pairing M z name).ends (e,b)) =
      (Q.pairing H z' name').ends (cutEquiv P Q M H f occ parts e,b) := by
  apply (Q.cutDarts H z' name').eq_symm_apply.mpr
  let a := (P.pairing M z name).ends (e,b)
  let u := castStub (saved a.1) a.2
  have hd := oldDart_iso P Q M H f occ z z' name name' readName hn hl saved a.1 a.2
  have he := P.stubDart M z name (e,b)
  have h := (Q.cutDarts_read H z' name' (occ a.1) u).trans (hd.trans
    (congrArg (f.edge.prodCongr (Equiv.refl Bool)) he))
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun q : D × Bool => q.2) h)

end PortGraph.PatchRecord.Partition

end

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.GridPin.GridPinCost
section
/-! # One-bit variable tables and the polynomial cost of initial pinning -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped BigOperators Classical
noncomputable section

namespace GridPin

open UniformDecorations PortGraph PlanarPatch

variable {m n : ℕ} {K : Type*} [Field K]

abbrev Vars (m n : ℕ) := (Fin m ⊕ Fin n) × Bool

/-- Read a one-bit word as an occupation bit. Only the two entrance tables
depend on the independent-set variables. -/
def bitTable (E : Fin m → Fin n → Prop) (v : Vertex m n)
    (x : (graph m n).Port v → Bits 1) : MvPolynomial (Vars m n) K :=
  table E (fun i b => MvPolynomial.X (Sum.inl i, b))
    (fun j b => MvPolynomial.X (Sum.inr j, b)) v (fun p => finTwoEquiv (x p))

/-- Every original local entry is a variable or a field constant. -/
theorem bitTable_hasFormula (E : Fin m → Fin n → Prop) (v : Vertex m n)
    (x : (graph m n).Port v → Bits 1) : HasFormula 1 (bitTable (K := K) E v x) := by
  rcases v with ⟨i,_|_⟩ | (⟨j,_|_⟩ | ⟨i,j⟩)
  · apply HasFormula.input
  · simpa [bitTable, table, entry] using (HasFormula.const (I:=Vars m n) (1 : K))
  · apply HasFormula.input
  · simpa [bitTable, table, entry] using (HasFormula.const (I:=Vars m n) (1 : K))
  · simp only [bitTable, table, entry, IndependentSetGrid.crossing]
    split
    · simpa using (HasFormula.const (I := Vars m n) (1 : K))
    · simpa using (HasFormula.const (I := Vars m n) (0 : K))

theorem contraction_bitTable (E : Fin m → Fin n → Prop) :
    (graph m n).contraction (A := fun _ => Bits 1) (bitTable (K := K) E) =
      IndependentSetGrid.polynomial E := by
  rw [← contraction_eq_polynomial (R:=K)]
  unfold PortGraph.contraction
  let : DecidableEq (Edge m n) := fun _ _ => Classical.propDecidable _
  apply Fintype.sum_equiv ((Equiv.refl (Edge m n)).arrowCongr finTwoEquiv)
  intro x
  rfl

/-- One absolute constant bounds both the input width and the logarithm of
the number of gates needed to construct every entry. -/
def pinConstant : ℕ := Nat.clog 2 (Fintype.card MapType) + 8*tagWidth + 20

theorem pinBounds {h N : ℕ} (hN : 0 < N) (hh : h ≤ Nat.clog 2 (2*N)) :
    0 < width 1 h ∧ width 1 h ≤ pinConstant * Nat.clog 2 (2*N) ∧
      Fintype.card (Address (width 1 h)) * (2^h+1) ≤ 2^(pinConstant * Nat.clog 2 (2*N)) := by
  let L := Nat.clog 2 (2*N)
  let t := Nat.clog 2 (Fintype.card MapType)
  have hL : 0 < L := Nat.clog_pos (by decide) (by omega)
  have hv : 2^h+1 ≤ 2^(h+1) := by rw [pow_succ]; have := Nat.two_pow_pos h; omega
  have ht : Fintype.card MapType ≤ 2^t := Nat.le_pow_clog (by decide) _
  have hfixed := Nat.le_mul_of_pos_right (t+8*tagWidth+5) hL
  have hExp : t + 4*(width 1 h) + (h+1) ≤ pinConstant*L := by
    change h ≤ L at hh
    change _ ≤ (t+8*tagWidth+20)*L
    unfold width
    ring_nf at hfixed ⊢
    omega
  refine ⟨by unfold width; omega, by change _ ≤ pinConstant*L; omega, ?_⟩
  calc
    _ ≤ (2^t*2^(4*width 1 h))*2^(h+1) :=
      Nat.mul_le_mul ((card_address_le _).trans (Nat.mul_le_mul_right _ ht)) hv
    _ = 2^(t + 4*(width 1 h) + (h+1)) := by simp [pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hExp

end GridPin

end

end SpectralBooks
end LinearAlgebra
end OAI
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.UniformDecorations.GridUniversalPolynomial
section
/-! # Universal map polynomials and the last compression round -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace UniformDecorations

open MvPolynomial PortGraph PlanarPatch Arithmetic Arithmetic.RecursiveBlock
open scoped BigOperators Classical

variable {F : Type*} [Field F]

/-- One independent scalar input for each address in the shared tables. -/
def Zpoly (N w : ℕ) : MvPolynomial (Address w) F := Z N w (fun θ x => X ⟨θ,x⟩)

/-- Substitution of the table entries commutes with the sum over map classes,
over all edge assignments and with every local product. -/
@[simp] theorem bind₁_Zpoly {I : Type*} {w : ℕ} (U : Address w → MvPolynomial I F) (N : ℕ) :
    bind₁ U (Zpoly N w) = Z N w (fun θ x => U ⟨θ,x⟩) := by
  simp only [Zpoly, Z, map_sum, classEval_out, eval, contraction, map_prod,
    View.localize, bind₁_X_right]

private theorem sum_formula {I L : Type*} [Fintype L] {W : ℕ} (hW : 1 ≤ W)
    (p : L → MvPolynomial I F) (hp : ∀ j, HasFormula W (p j)) :
    HasFormula ((Fintype.card L+1)*W) (∑ j, p j) := by
  let e := (Fintype.equivFin L).symm
  rw [← Equiv.sum_comp e p]
  exact HasFormula.finSum hW (fun j => hp (e j))

private theorem prod_formula {I : Type*} {n W : ℕ} (hW : 1 ≤ W)
    (p : Fin n → MvPolynomial I F) (hp : ∀ j, HasFormula W (p j)) :
    HasFormula ((n+1)*W) (∏ j, p j) := by
  induction n with
  | zero => simpa using (HasFormula.const (I := I) (1 : F)).mono hW
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    exact ((hp 0).mul (ih _ (fun i => hp i.succ))).mono (by nlinarith)

private theorem classEval_one_formula (w : ℕ) (M : MapClass 1) :
    HasFormula (2 * (2^(2*w) + 1))
      (classEval M (fun θ (x : Fin θ.degree.val → Bits w) => X (R := F) (⟨θ,x⟩ : Address w))) := by
  let r := M.out
  have hv : r.vertexCount.val ≤ 1 := Nat.le_of_lt_succ r.vertexCount.isLt
  have he : r.edgeCount.val ≤ 2 := Nat.le_of_lt_succ r.edgeCount.isLt
  let : DecidableEq (Fin r.edgeCount.val) := Classical.decEq _
  rw [classEval_out]
  unfold eval contraction
  apply (sum_formula (W := 2) (by decide) _ (fun x => ?_)).mono
  · change (Fintype.card (Fin r.edgeCount.val → Bits w) + 1) * 2 ≤ _
    simp only [Bits, Fintype.card_fun, Fintype.card_fin, ← pow_mul]
    have hle : 2 ^ (w * r.edgeCount.val) ≤ 2 ^ (2 * w) :=
      Nat.pow_le_pow_right (by decide) (by nlinarith only [Nat.mul_le_mul_left w he])
    omega
  · exact (prod_formula (W := 1) (by decide) _ (fun _ => HasFormula.input _)).mono (by omega)

/-- There are only constantly many one-vertex maps. A map with `N=1` has
at most two edges, including loops, so direct contraction has exponential
cost in the final table width. -/
theorem Zpoly_one_cost (w : ℕ) :
    polynomialProgramCost (Zpoly (F := F) 1 w) ≤
      2 ^ ((Fintype.card (MapClass 1) + 4) * (w+1)) := by
  obtain ⟨e, he, hc⟩ := sum_formula (F := F) (W := 2*(2^(2*w)+1)) (by exact Nat.mul_pos (by decide) (Nat.succ_pos _)) _ (classEval_one_formula w)
  let q := Family.expressions (fun _ : Unit => e)
  have hh := familyPolynomial_expressions (fun _ : Unit => e) ()
  change registerPolynomial q.program (q.output ()) = _ at hh
  have bound : polynomialProgramCost (Zpoly (F := F) 1 w) ≤ e.cost := by
    have h : registerPolynomial q.program (q.output ()) = Zpoly 1 w := hh.trans he
    have hh := polynomialProgramCost_le q.program (q.output ())
    rw [h] at hh
    change polynomialProgramCost _ ≤ q.cost at hh
    simpa [q, Family.cost_expressions] using hh
  apply (bound.trans ((Nat.le_succ _).trans hc)).trans
  let H := Fintype.card (MapClass 1)
  have h₁ : H+1 ≤ 2^H := Nat.lt_two_pow_self
  have h₂ : 2^(2*w)+1 ≤ 2^(2*w+1) := by rw [pow_succ]; have := Nat.two_pow_pos (2*w); omega
  calc
    (H+1)*(2*(2^(2*w)+1)) ≤ 2^H*(2*2^(2*w+1)) := by gcongr
    _ = 2^(H + (1 + (2*w+1))) := by simp only [pow_add, pow_one]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp [H]; nlinarith)

end UniformDecorations

end

end SpectralBooks
end LinearAlgebra
end OAI
end

-- MODULE OAI.Fused.B0334b
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.GridPin.GridPinUniformCover
section
/-! # Recognizing a numbered rooted map from local names

The vertex type checks the root mark and the number of incident ports. A wire
checks that its named endpoints and both port numbers describe a target wire.
These tests recover the unique rooted map isomorphism, including at loops.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace GridPin

open PortGraph
variable {V E W D : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  [Fintype W] [Fintype D] [DecidableEq W]
  {M : RootedMap V E} {H : RootedMap W D}

theorem portNumber_at (M : RootedMap V E) (v : V) (p : M.graph.Port v) :
    M.portNumber p.val.1 p.val.2 = (M.num v p).val := by
  rcases p with ⟨⟨e,b⟩,rfl⟩
  rfl

/-- Maps of vertex and edge names that match the local checks give a covering. -/
def coveringOfLocal (f : V → W) (g : E → D)
    (typeAt : ∀ v, M.typeAt v = H.typeAt (f v))
    (inc : ∀ e b, f (M.graph.vertex e b) = H.graph.vertex (g e) b)
    (num : ∀ e b, M.portNumber e b = H.portNumber (g e) b) :
    Covering M.graph H.graph where
  vertexName := f
  edgeName := g
  incidence := inc
  lift d b v hv := by
    let L (p : M.graph.Port v) : H.graph.Port (f v) :=
      ⟨(g p.val.1,p.val.2), (inc _ _).symm.trans (congrArg f p.property)⟩
    have hL (p : M.graph.Port v) : (M.num v p).val = (H.num (f v) (L p)).val :=
      (portNumber_at M v p).symm.trans ((num _ _).trans (portNumber_at H _ (L p)))
    have inj : Function.Injective L := fun p q h =>
      (M.num v).injective (Fin.ext ((hL p).trans ((congrArg (fun z => (H.num _ z).val) h).trans (hL q).symm)))
    have card : Fintype.card (M.graph.Port v) = Fintype.card (H.graph.Port (f v)) :=
      congrArg (fun θ : MapType => θ.degree.val) (typeAt v)
    have surj := ((Fintype.bijective_iff_injective_and_card L).mpr ⟨inj,card⟩).surjective
    obtain ⟨p,hp⟩ := surj ⟨(d,b),hv.symm⟩
    have hb : p.val.2 = b := congrArg (fun z : H.graph.Port (f v) => z.val.2) hp
    have he : g p.val.1 = d := congrArg (fun z : H.graph.Port (f v) => z.val.1) hp
    subst b
    refine ⟨p.val.1, ⟨p.property, he⟩, ?_⟩
    rintro e ⟨hv',he'⟩
    let q : M.graph.Port v := ⟨(e,p.val.2),hv'⟩
    have hq : L q = L p := Subtype.ext (Prod.ext (he'.trans he.symm) rfl)
    exact congrArg (fun z : M.graph.Port v => z.val.1) (inj hq)

/-- A successful local naming gives a map isomorphism with the given names. -/
def isoOfLocal (f : V → W) (g : E → D)
    (types : ∀ v, M.typeAt v = H.typeAt (f v))
    (inc : ∀ e b, f (M.graph.vertex e b) = H.graph.vertex (g e) b)
    (num : ∀ e b, M.portNumber e b = H.portNumber (g e) b) :
    M.Iso H := by
  let C := coveringOfLocal f g types inc num
  have root (v : V) : v = M.root ↔ f v = H.root := by
    have h := congrArg MapType.root (types v)
    simpa [RootedMap.typeAt] using h
  exact RootedMap.Iso.ofCovering C ((root _).mp rfl)
    ⟨M.root,(root _).mp rfl,fun v hv => (root v).mpr hv⟩ num

end GridPin

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GridPin.GridPinUniform
section
/-! # Pinning a finite map inside the universal spherical-map polynomial

A vertex guesses its name in a prescribed rooted map and checks its own type.
Each wire compares both endpoint names and both port numbers with a target wire.
The only surviving map class is the prescribed isomorphism class, with a unique
decoration. Its weight is exactly the contraction of the given named tables.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace GridPin

open UniformDecorations PortGraph

variable {V E W D K : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  [Fintype W] [Fintype D] [DecidableEq W]
  {s : ℕ}

/-- A target vertex name fits in the ceiling logarithm of the number of vertices. -/
def name (W : Type*) [Fintype W] : W ↪ Bits (Nat.clog 2 (Fintype.card W)) :=
  (Fintype.equivFin W).toEmbedding.trans (Fin.castLEEmb (Nat.le_pow_clog (by decide) _))

def readName (H : RootedMap W D) (d : Bits (Nat.clog 2 (Fintype.card W))) : W :=
  letI : Nonempty W := ⟨H.root⟩
  Function.invFun (name W) d

@[simp] private theorem readName_name (H : RootedMap W D) (v : W) :
    readName H (name W v) = v := by
  let : Nonempty W := ⟨H.root⟩
  exact Function.leftInverse_invFun (name W).injective v

variable (H : RootedMap W D)
  (T : (v : W) → (H.graph.Port v → Bits s) → K)

/-- The local name tests and the table indexed by the decoded vertex. -/
def pinSpec [Zero K] : Spec K s (Nat.clog 2 (Fintype.card W)) where
  vertexOK θ d := name W (readName H d) = d ∧ θ = H.typeAt (readName H d)
  edgeOK a b := ∃ e : D,
    readName H a.1 = H.graph.vertex e false ∧ a.2.2.val = H.portNumber e false ∧
    readName H b.1 = H.graph.vertex e true ∧ b.2.2.val = H.portNumber e true
  tensor θ d x :=
    let v := readName H d
    if h : (H.typeAt v).degree.val = θ.degree.val then
      T v (fun p => x ((H.num v p).cast h))
    else 0

/-- Looking up the named entry preserves any formula weight bound. -/
theorem pinSpec_tensor_hasFormula {I F : Type*} [Field F]
    (T : (v : W) → (H.graph.Port v → Bits s) → MvPolynomial I F)
    {B : ℕ} (hB : 1 ≤ B) (hT : ∀ v x, PlanarPatch.HasFormula B (T v x))
    (θ : MapType) (d : Bits (Nat.clog 2 (Fintype.card W))) (x : Fin θ.degree.val → Bits s) :
    PlanarPatch.HasFormula B ((pinSpec H T).tensor θ d x) := by
  dsimp only [pinSpec]
  split
  · exact hT ..
  · simpa using (PlanarPatch.HasFormula.const (I := I) (0 : F)).mono hB

variable [CommSemiring K]

private theorem valid_iff_iso (M : RootedMap V E) (d : V → Bits (Nat.clog 2 (Fintype.card W))) :
    (pinSpec H T).Valid (view M) d ↔ ∃ f : M.Iso H, ∀ v, d v = name W (f.vertex v) := by
  constructor
  · rintro ⟨hv,he⟩
    let f v := readName H (d v)
    have types (v : V) : M.typeAt v = H.typeAt (f v) := (hv v).2
    have edge (e : E) : ∃ e' : D, ∀ b, f (M.graph.vertex e b) = H.graph.vertex e' b ∧
        M.portNumber e b = H.portNumber e' b := by
      obtain ⟨e', ht, hnt, hh, hnh⟩ := he e
      exact ⟨e', fun b => by cases b <;> first | exact ⟨ht,hnt⟩ | exact ⟨hh,hnh⟩⟩
    choose g hg using edge
    exact ⟨isoOfLocal f g types (fun e b => (hg e b).1) (fun e b => (hg e b).2),
      fun v => (hv v).1.symm⟩
  · rintro ⟨f, hd⟩
    constructor
    · intro v
      change name W (readName H (d v)) = d v ∧ M.typeAt v = H.typeAt (readName H (d v))
      rw [hd, readName_name]
      exact ⟨rfl,typeAt_iso f v⟩
    · intro e
      refine ⟨f.edge e, ?_, f.number e false, ?_, f.number e true⟩
      · change readName H (d (M.graph.vertex e false)) = _
        rw [hd, readName_name, f.incidence]
      · change readName H (d (M.graph.vertex e true)) = _
        rw [hd, readName_name, f.incidence]

private theorem pinSpec_tensor_name (v : W) (x : H.graph.Port v → Bits s) :
    (pinSpec H T).tensor (H.typeAt v) (name W v) (fun i => x ((H.num v).symm i)) = T v x := by
  exact atName _ v (readName_name H v) x
where
  atName (d : Bits (Nat.clog 2 (Fintype.card W))) (v : W) (h : readName H d = v)
      (x : H.graph.Port v → Bits s) :
      (pinSpec H T).tensor (H.typeAt v) d (fun i => x ((H.num v).symm i)) = T v x := by
    subst v
    simp [pinSpec]
    apply congrArg (T _)
    funext p
    exact congrArg x ((H.num _).symm_apply_apply p)

private theorem eval_pinSpec_self : eval H (pinSpec H T).compiled =
    H.graph.contraction (A := fun _ => Bits s) T := by
  have valid (d : W → Bits (Nat.clog 2 (Fintype.card W))) :
      (pinSpec H T).Valid (view H) d ↔ d = name W := by
    rw [valid_iff_iso]
    constructor
    · rintro ⟨f,hf⟩
      obtain rfl : f = .refl H := Subsingleton.elim _ _
      exact funext hf
    · rintro rfl
      exact ⟨.refl H, fun _ => rfl⟩
  unfold eval
  rw [Spec.contraction_compiled]
  simp only [valid, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  unfold Spec.decoratedContraction
  congr 1
  exact funext fun v => funext fun x => pinSpec_tensor_name H T v x

/-- In the sum over spherical map classes, only the prescribed map contributes.
Its unique valid decoration evaluates the original named contraction. -/
theorem Z_pinSpec [DecidableEq D] {N : ℕ} (hN : Fintype.card W ≤ N) (hs : H.Spherical) :
    Z N _ (pinSpec H T).compiled = H.graph.contraction (A := fun _ => Bits s) T := by
  classical
  let c := H.toClass hN hs
  unfold Z
  rw [Finset.sum_eq_single c]
  · change classEval (Quotient.mk _ (H.toRep hN hs)) _ = _
    rw [classEval_mk, ← eval_iso (H.toRepIso hN hs)]
    exact eval_pinSpec_self H T
  · intro a _ hne
    rw [classEval_out]
    unfold eval
    rw [Spec.contraction_compiled]
    apply Finset.sum_eq_zero
    intro d _
    apply ite_eq_right_iff.mpr
    intro hv
    exfalso
    obtain ⟨f,_⟩ := (valid_iff_iso H T _ _).mp hv
    apply hne
    rw [← Quotient.out_eq a]
    exact (MapClass.eq_iff_iso a.out _).mpr ⟨f.trans (H.toRepIso hN hs)⟩
  · simp

end GridPin

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GridPin.GridPinInitial
section
/-! # Initializing the map sum with a bipartite independent-set grid -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace GridPin

open UniformDecorations Arithmetic.RecursiveBlock

variable {K : Type*} [Field K]

/-- A single family of shared, type-indexed tables realizes a prescribed
spherical map. Its input tables may contain both variables and constants. -/
theorem pinCircuit {V D I : Type*} [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D]
    (H : PortGraph.RootedMap V D) {N : ℕ} (hc : Fintype.card V ≤ N) (hs : H.Spherical)
    (T : (v : V) → (H.graph.Port v → Bits 1) → MvPolynomial I K)
    (hT : ∀ v x, PlanarPatch.HasFormula 1 (T v x)) :
    ∃ W, 0 < W ∧ W ≤ pinConstant * Nat.clog 2 (2*N) ∧
      ∃ p : Family K I (Address W),
        p.cost ≤ 2^(pinConstant * Nat.clog 2 (2*N)) ∧
        H.graph.contraction (A:=fun _ => Bits 1) T =
          MvPolynomial.bind₁ (familyPolynomial p) (Zpoly N W) := by
  let h := Nat.clog 2 (Fintype.card V)
  let S := pinSpec H T
  have hN : 0 < N := (Fintype.card_pos_iff.mpr ⟨H.root⟩).trans_le hc
  have hh : h ≤ Nat.clog 2 (2*N) := Nat.clog_mono_right _ (hc.trans (by omega))
  obtain ⟨hwpos, hw, hcost⟩ := pinBounds hN hh
  obtain ⟨p, heval, hp⟩ := S.compile_family (W:=1) le_rfl
    (pinSpec_tensor_hasFormula H T le_rfl hT)
  refine ⟨width 1 h, hwpos, hw, p, ?_, ?_⟩
  · exact (by simpa only [mul_one] using hp : p.cost ≤ Fintype.card (Address (width 1 h)) * (2^h+1)).trans hcost
  · calc
      H.graph.contraction (A:=fun _ => Bits 1) T = Z N (width 1 h) S.compiled := (Z_pinSpec H T hc hs).symm
      _ = Z N (width 1 h) (fun θ a => familyPolynomial p ⟨θ,a⟩) := by
        apply congrArg (Z N (width 1 h))
        funext θ a
        exact (heval ⟨θ,a⟩).symm
      _ = _ := (bind₁_Zpoly (familyPolynomial p) N).symm

/-- For nonempty vertex classes one type-keyed table family pins the precise
independent-set polynomial in the map sum. The wire width is logarithmic in
the size of the grid and all entries are formed with polynomially many gates. -/
theorem initialPin {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (E : Fin m → Fin n → Prop) :
    let N := m*n + 2*(m+n)
    ∃ W, 0 < W ∧ W ≤ pinConstant * Nat.clog 2 (2*N) ∧
      ∃ p : Family K (Vars m n) (Address W),
        p.cost ≤ 2^(pinConstant * Nat.clog 2 (2*N)) ∧
        IndependentSetGrid.polynomial (R := K) E =
          MvPolynomial.bind₁ (familyPolynomial p) (Zpoly N W) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  obtain ⟨W, hpos, hw, p, hc, he⟩ := pinCircuit (rooted m n) (vertex_count _ _).le
    (spherical m n) (bitTable (K := K) E) (bitTable_hasFormula E)
  exact ⟨W, hpos, hw, p, hc, (contraction_bitTable E).symm.trans he⟩

end GridPin

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.UniformDecorations.GridRoundCircuit
section
/-! # Gate and width accounting for the uniform planar compression round -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace UniformDecorations

open Arithmetic Arithmetic.RecursiveBlock MvPolynomial PlanarPatch
open scoped BigOperators Classical NNReal

noncomputable section
variable {F : Type*} [Field F]

/-- The complete uniform table family, with its width and gate count after
edge decorations are packed. The original polynomial is an identity in the
table indeterminates at the old width. -/
theorem build_compression_round {n m w s h A B : ℕ} (hn : 0 < n) (hw : 0 < w)
    (S : Spec (MvPolynomial (Address w) F) s h) (hs : s ≤ 8*w)
    (hh : h ≤ w + A * Nat.clog 2 (2*n))
    (hform : ∀ θ d x, HasFormula (2^(B*(w+1))) (S.tensor θ d x))
    (heq : Zpoly n w = Z m (width s h) S.compiled) :
    let D := 2*A + 16
    let C := 49 + 4*D + A + B
    ∃ w' : ℕ, 0 < w' ∧ w' ≤ 10*w + C*Nat.clog 2 (2*n) ∧
      ∃ p : Family F (Address w) (Address w'),
        p.cost ≤ 2^(C*(w + Nat.clog 2 (2*n))) ∧
        Zpoly n w = bind₁ (familyPolynomial p) (Zpoly m w') := by
  let L := Nat.clog 2 (2*n)
  let D := 2*A+16
  let C := 49+4*D+A+B
  have hL : 1 ≤ L := Nat.clog_pos (by decide) (by omega)
  have hwidth : width s h ≤ 10*w + D*L := by
    rw [width_eq]
    change h ≤ w + A*L at hh
    dsimp [D]
    nlinarith
  obtain ⟨p, hp, hcost⟩ := S.compile_family (W := 2^(B*(w+1))) (Nat.one_le_pow _ _ (by decide)) hform
  refine ⟨width s h, by rw [width_eq]; omega, ?_, p, ?_, ?_⟩
  · have hDC : D ≤ C := by dsimp [C]; omega
    exact hwidth.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hDC) _)
  · have hcard := card_address_le (width s h)
    rw [card_mapType] at hcard
    have hc₁ : 62 ≤ (2:ℕ)^6 := by decide
    have hbit : 2^h+1 ≤ 2^(h+1) := by rw [pow_succ]; have := Nat.two_pow_pos h; omega
    have htotal := Nat.mul_le_mul (hcard.trans (Nat.mul_le_mul_right _ hc₁))
      (Nat.mul_le_mul_right (2^(B*(w+1))) hbit)
    apply hcost.trans (htotal.trans ?_)
    simp only [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    change h ≤ w + A*L at hh
    change _ ≤ C*(w+L)
    dsimp [C]
    nlinarith only [hwidth, hh, Nat.mul_le_mul_left B hL, hL, hw,
      Nat.zero_le (D*w), Nat.zero_le (A*w), Nat.zero_le (49*L)]
  · rw [heq, bind₁_Zpoly]
    apply congrArg (Z m (width s h))
    funext θ x
    exact (hp ⟨θ,x⟩).symm

/-- A compression round for the universal map polynomial at every scale
contradicts the Tree-case border lower bound on bipartite independent sets.
The base case and pinning circuits are included in this specialization. -/
theorem grid_contradiction_of_rounds [Infinite F]
    (rounds : ∀ a : ℕ, 2 ≤ a → ∃ C : ℕ, ∀ n w : ℕ, 1 < n → 0 < w →
      ∃ w' : ℕ, 0 < w' ∧ w' ≤ 10*w + C*Nat.clog 2 (2*n) ∧
      ∃ p : Family F (Address w) (Address w'), p.cost ≤ 2^(C*(w+Nat.clog 2 (2*n))) ∧
        Zpoly n w = bind₁ (familyPolynomial p) (Zpoly (max 1 (n/a)) w'))
    (m k : ℕ → ℕ) (E : ∀ n, Fin (m n) → Fin (k n) → Prop)
    (order : ∀ᶠ n : ℕ in Filter.atTop, m n + k n = n)
    {δ : ℝ} (hδ : 0 < δ)
    (lower : ∀ᶠ n : ℕ in Filter.atTop, DegreeBorderSizeAtLeast n ((2:ℝ)^((n:ℝ)^δ))
      (IndependentSetGrid.polynomial (R := F) (E n))) : False := by
  apply independentSetGrid_contradiction m k E order _ hδ lower
  intro a ha
  obtain ⟨C,hr⟩ := rounds a ha
  let D := max C (max GridPin.pinConstant (Fintype.card (PortGraph.MapClass 1)+4))
  have hCD : C ≤ D := le_max_left ..
  have hpD : GridPin.pinConstant ≤ D := (le_max_left ..).trans (le_max_right ..)
  have hbaseD : Fintype.card (PortGraph.MapClass 1)+4 ≤ D := (le_max_right ..).trans (le_max_right ..)
  let b := gridTableCompressionOfCircuits (Zpoly (F := F)) a D
    (fun w _ => (Zpoly_one_cost (F := F) w).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hbaseD)))
    (fun n w hn hw => by
      obtain ⟨w',hpos,hsize,p,hcost,hpoly⟩ := hr n w hn hw
      exact ⟨w', hpos, hsize.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hCD) _),
        p, hcost.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hCD)), hpoly⟩)
  refine ⟨b, ?_⟩
  filter_upwards [order, IndependentSetGrid.eventually_positive_classes m k E order hδ lower] with n ho hmk
  let N := m n*k n + 2*n
  have hN : 0 < N := by dsimp [N]; omega
  obtain ⟨W,hW,hs,p,hcost,heq⟩ := GridPin.initialPin (K := F) hmk.1 hmk.2 (E n)
  rw [ho] at hs hcost heq
  have hl : (Nat.clog 2 (2*N) : ℝ) ≤ max 1 (2 / Real.log 2) * Real.log (2*N) :=
    (clog_two_mul_le hN).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.log_nonneg
      (by
        have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
        linarith)))
  have hbit : ((GridPin.pinConstant * Nat.clog 2 (2*N) : ℕ) : ℝ) ≤
      D*max 1 (2 / Real.log 2)*Real.log (2*N) := by
    rw [Nat.cast_mul, mul_assoc]
    exact mul_le_mul (by exact_mod_cast hpD) hl (by positivity) (by positivity)
  obtain ⟨r,q,o,hq,hqcost⟩ := exists_program_of_cost (IndependentSetGrid.polynomial (R := F) (E n))
  refine ⟨W,hW,((Nat.cast_le (α := ℝ)).mpr hs).trans hbit,r,q,o,
    hq.trans (IndependentSetGrid.contraction_eq_polynomial (E n)).symm, ?_⟩
  rw [hqcost, heq]
  have h := (Nat.cast_le (α := ℝ)).mpr (polynomialProgramCost_bind_le p (Zpoly N W))
  rw [Nat.cast_add] at h
  apply h.trans (add_le_add_left ?_ _)
  have hp := (Nat.cast_le (α := ℝ)).mpr hcost
  rw [Nat.cast_pow, ← Real.rpow_natCast] at hp
  exact hp.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hbit)

end
end UniformDecorations

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.UniformDecorations.GridAllFamilies
section
/-! # Planar compression and pinning for every bipartite graph family

A grid with two nonempty vertex classes uses the pinned map polynomial. When a
class is empty its exact product of linear forms satisfies the same gate budget.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
namespace UniformDecorations

open Arithmetic Arithmetic.RecursiveBlock MvPolynomial Filter
open scoped Classical

variable {F : Type*} [Field F]

private theorem grid_pin_cost {m k : ℕ} (E : Fin m → Fin k → Prop) (hsize : 0 < m+k) :
    let N := m*k + 2*(m+k)
    let bits := GridPin.pinConstant * Nat.clog 2 (2*N)
    ∃ W : ℕ, 0 < W ∧ W ≤ bits ∧
      polynomialProgramCost (IndependentSetGrid.polynomial (R := F) E) ≤
        2^bits + polynomialProgramCost (Zpoly (F := F) N W) := by
  let N := m*k + 2*(m+k)
  by_cases h : 0 < m ∧ 0 < k
  · obtain ⟨W,pos,width,p,cost,identity⟩ := GridPin.initialPin (K := F) h.1 h.2 E
    refine ⟨W,pos,width,?_⟩
    rw [identity]
    exact (polynomialProgramCost_bind_le p _).trans (Nat.add_le_add_right cost _)
  · have he (i : Fin m) (j : Fin k) : ¬ E i j :=
      (h ⟨Nat.zero_lt_of_lt i.isLt, Nat.zero_lt_of_lt j.isLt⟩).elim
    have hN : 0 < N := by dsimp [N]; omega
    have hlog : 0 < Nat.clog 2 (2*N) := Nat.clog_pos (by decide) (by omega)
    have hc : 0 < GridPin.pinConstant := by unfold GridPin.pinConstant; omega
    have hbits : Nat.clog 2 (2*N) ≤ GridPin.pinConstant * Nat.clog 2 (2*N) :=
      Nat.le_mul_of_pos_left _ hc
    refine ⟨1,by decide,hlog.trans_le hbits,?_⟩
    apply (IndependentSetGrid.programCost_edgeless (F := F) he).trans
    calc
      2*(m+k) ≤ 2*N := by dsimp [N]; omega
      _ ≤ 2^(Nat.clog 2 (2*N)) := Nat.le_pow_clog (by decide) _
      _ ≤ 2^(GridPin.pinConstant * Nat.clog 2 (2*N)) := Nat.pow_le_pow_right (by decide) hbits
      _ ≤ _ := Nat.le_add_right _ _

/-- A typed compression circuit at every scale supplies the compression and
pinning premise of `independentSetGrid_contradiction` for any graph family. -/
theorem grid_compress_of_rounds
    (rounds : ∀ a : ℕ, 2 ≤ a → ∃ C : ℕ, ∀ n w : ℕ, 1 < n → 0 < w →
      ∃ w' : ℕ, 0 < w' ∧ w' ≤ 10*w + C*Nat.clog 2 (2*n) ∧
      ∃ p : Family F (Address w) (Address w'), p.cost ≤ 2^(C*(w+Nat.clog 2 (2*n))) ∧
        Zpoly n w = bind₁ (familyPolynomial p) (Zpoly (max 1 (n/a)) w'))
    (m k : ℕ → ℕ) (E : ∀ n, Fin (m n) → Fin (k n) → Prop)
    (order : ∀ᶠ n : ℕ in atTop, m n + k n = n) :
    ∀ a : ℕ, 2 ≤ a → ∃ b : GridTableCompression a,
      ∀ᶠ n : ℕ in atTop, ∃ W : ℕ, 0 < W ∧
        (W:ℝ) ≤ b.widthConstant * Real.log (2 * ((m n * k n + 2*n : ℕ):ℝ)) ∧
        ∃ (r : ℕ) (p : Program F ((Fin (m n) ⊕ Fin (k n)) × Bool) r) (o : Fin r),
          registerPolynomial p o = IndependentSetGrid.contraction (E n)
            (fun i s => X (Sum.inl i,s)) (fun _ _ => 1)
            (fun j s => X (Sum.inr j,s)) (fun _ _ => 1) ∧
          (p.cost : ℝ) ≤ (2:ℝ)^(b.pinConstant * Real.log (2 * ((m n * k n + 2*n : ℕ):ℝ))) +
            b.cost (m n * k n + 2*n) W := by
  intro a ha
  obtain ⟨C,hr⟩ := rounds a ha
  let D := max C (max GridPin.pinConstant (Fintype.card (PortGraph.MapClass 1)+4))
  have hCD : C ≤ D := le_max_left ..
  have hpD : GridPin.pinConstant ≤ D := (le_max_left ..).trans (le_max_right ..)
  have hbaseD : Fintype.card (PortGraph.MapClass 1)+4 ≤ D := (le_max_right ..).trans (le_max_right ..)
  let b := gridTableCompressionOfCircuits (Zpoly (F := F)) a D
    (fun w _ => (Zpoly_one_cost (F := F) w).trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hbaseD)))
    (fun n w hn hw => by
      obtain ⟨w',hpos,hsize,p,hcost,hpoly⟩ := hr n w hn hw
      exact ⟨w', hpos, hsize.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hCD) _),
        p, hcost.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hCD)), hpoly⟩)
  refine ⟨b, ?_⟩
  filter_upwards [order,eventually_gt_atTop 0] with n ho hn
  let N := m n*k n + 2*n
  have hN : 0 < N := by dsimp [N]; omega
  obtain ⟨W,hW,hs,hcost⟩ := grid_pin_cost (F := F) (E n) (by omega)
  rw [ho] at hs hcost
  have hl : (Nat.clog 2 (2*N) : ℝ) ≤ max 1 (2 / Real.log 2) * Real.log (2*N) :=
    (clog_two_mul_le hN).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.log_nonneg
      (by have : (1:ℝ) ≤ N := by exact_mod_cast hN
          linarith)))
  have hbit : ((GridPin.pinConstant * Nat.clog 2 (2*N) : ℕ) : ℝ) ≤
      D*max 1 (2 / Real.log 2)*Real.log (2*N) := by
    rw [Nat.cast_mul, mul_assoc]
    exact mul_le_mul (by exact_mod_cast hpD) hl (by positivity) (by positivity)
  obtain ⟨r,q,o,hq,hqc⟩ := exists_program_of_cost (IndependentSetGrid.polynomial (R := F) (E n))
  refine ⟨W,hW,((Nat.cast_le (α := ℝ)).mpr hs).trans hbit,r,q,o,
    hq.trans (IndependentSetGrid.contraction_eq_polynomial (E n)).symm, ?_⟩
  rw [hqc]
  have hc := (Nat.cast_le (α := ℝ)).mpr hcost
  rw [Nat.cast_add, Nat.cast_pow, ← Real.rpow_natCast] at hc
  exact hc.trans (add_le_add_left (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hbit) _)

end UniformDecorations

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementChoices
section
/-! # Canonical old records and choices of replacement terms

The full passing label at each vertex is unique. Its reported patch identifier
indexes the occurrences, and its preorder name orders the slots of each old
record. Transport of a choice preserves both the record and the list position.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.ReplacementChoices

open MapLabels

/-- The uniform tests on old maps at one cutoff and vertex cap. -/
structure System (N K : ℕ) (ε : ℝ) : Prop where
  encoding : Nonempty (Label N K ↪ (Fin ((80*5^(2*K+2))*Nat.clog 2 (2*N)) → Bool))
  member : ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : RootedMap V E) (z : V → Label N K), (tests N K ε).Pass M z →
      Fintype.card V ≤ N ∧ M.Spherical
  unique : ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : RootedMap V E), Fintype.card V ≤ N → M.Spherical → ∃! z, (tests N K ε).Pass M z
  partition_checks : ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : RootedMap V E) (z : V → Label N K), (tests N K ε).Pass M z →
      Function.Injective (fun v => vertexName (z v)) ∧
      (∀ v, PlanarPatch.Connected M.graph.tail M.graph.head (RootedMap.patchFiber (fun x => patchName (z x)) v) ∧
        (RootedMap.patchFiber (fun x => patchName (z x)) v).card ≤ K) ∧
      ((Finset.univ.filter (fun e : E => patchName (z (M.graph.tail e)) ≠
        patchName (z (M.graph.head e)))).card : ℝ) ≤ ε * Fintype.card V

/-- The cutoff is common to every vertex cap and every summand. -/
theorem exists_systems (ε : ℝ) (hε : 0 < ε) :
    ∃ K, ∀ N, 1 ≤ N → System N K ε := by
  obtain ⟨K,hK⟩ := map_labels.{0,0} ε hε
  refine ⟨K, fun N hN => ?_⟩
  obtain ⟨enc,check⟩ := hK N hN
  exact ⟨enc, fun M z hz => (check _ _ M).1.mp ⟨z,hz⟩,
    fun M => (check _ _ M).2.1, fun M => (check _ _ M).2.2⟩

/-- A record indexing the replacement catalogue has passed every internal test. -/
abbrev Checked (N K : ℕ) (ε : ℝ) :=
  {R : PatchRecord K (Label N K) //
    R.Valid vertexName patchName (tests N K ε).vertex (tests N K ε).edge}

namespace System

variable {N K : ℕ} {ε : ℝ} (C : System N K ε) (M : MapRep N)

theorem cap : Fintype.card (Fin M.vertexCount.val) ≤ N := by
  simpa using Nat.le_of_lt_succ M.vertexCount.isLt

/-- Canonical full labelling of a member of the old map family. -/
def label : Fin M.vertexCount.val → Label N K := (C.unique M.map (cap M) M.spherical).choose

theorem pass : (tests N K ε).Pass M.map (C.label M) :=
  (C.unique M.map (cap M) M.spherical).choose_spec.1

theorem eq_label {z} (hz : (tests N K ε).Pass M.map z) : z = C.label M :=
  (C.unique M.map (cap M) M.spherical).choose_spec.2 z hz

def name : Fin M.vertexCount.val ↪ ℕ :=
  ⟨fun v => vertexName (C.label M v), (C.partition_checks M.map _ (C.pass M)).1⟩

/-- Only patch identifiers actually reported by the old vertices occur. -/
abbrev Occ := ↥(Finset.univ.image (fun v => patchName (C.label M v)))

def part (v : Fin M.vertexCount.val) : C.Occ M :=
  ⟨patchName (C.label M v), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

def block (j : C.Occ M) : Finset (Fin M.vertexCount.val) :=
  Finset.univ.filter (fun v => patchName (C.label M v) = j.val)

theorem mem_block (j : C.Occ M) (v) : v ∈ C.block M j ↔ C.part M v = j := by
  simp [block, part, Subtype.ext_iff]

theorem part_surjective : Function.Surjective (C.part M) := by
  intro j
  obtain ⟨v,_,hv⟩ := Finset.mem_image.mp j.property
  exact ⟨v,Subtype.ext hv⟩

theorem nonempty (j : C.Occ M) : (C.block M j).Nonempty := by
  obtain ⟨v,hv⟩ := C.part_surjective M j
  exact ⟨v,(C.mem_block M j v).mpr hv⟩

theorem block_part (v) : C.block M (C.part M v) =
    RootedMap.patchFiber (fun x => patchName (C.label M x)) v := rfl

theorem connected (j : C.Occ M) :
    PlanarPatch.Connected M.map.graph.tail M.map.graph.head (C.block M j) := by
  obtain ⟨v,rfl⟩ := C.part_surjective M j
  exact ((C.partition_checks M.map _ (C.pass M)).2.1 v).1

theorem bounded (j : C.Occ M) : (C.block M j).card ≤ K := by
  obtain ⟨v,rfl⟩ := C.part_surjective M j
  exact ((C.partition_checks M.map _ (C.pass M)).2.1 v).2

/-- Each crossing edge is counted once, regardless of the multiplicity of
edges between its two patches. -/
theorem cut_budget :
    (Fintype.card (M.map.graph.CrossEdge (C.part M)) : ℝ) ≤ ε * Fintype.card (Fin M.vertexCount.val) := by
  have h := (C.partition_checks M.map _ (C.pass M)).2.2
  simpa [CrossEdge, Fintype.card_subtype, part, Subtype.ext_iff] using h

/-- The old record with certified labels on its sorted original vertex slots. -/
def record (j : C.Occ M) : PatchRecord K (Label N K) :=
  PatchRecord.extract M.map (C.label M) (C.block M j) (C.name M) (C.nonempty M j) (C.bounded M j)

theorem record_valid (j : C.Occ M) :
    (C.record M j).Valid vertexName patchName (tests N K ε).vertex (tests N K ε).edge := by
  apply PatchRecord.extract_valid M.map (C.label M) _ (C.pass M) _ (C.connected M j)
    _ _ _ _ (fun _ => rfl)
  intro v hv w hw
  exact ((Finset.mem_filter.mp hv).2).trans (Finset.mem_filter.mp hw).2.symm

def checked (j : C.Occ M) : Checked N K ε := ⟨C.record M j,C.record_valid M j⟩

/-- The patch name stored at any slot is the occurrence identifier. -/
theorem record_patch (j : C.Occ M) (i : (C.record M j).shape.Vertex) :
    patchName ((C.record M j).label i) = j.val :=
  (Finset.mem_filter.mp (PatchRecord.slotOrder (C.block M j) (C.name M) i).property).2

/-- A passing labelling on any presentation of this map is its canonical
labelling read through the isomorphism. -/
theorem label_iso_of_pass {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    {H : RootedMap V E} (f : H.Iso M.map) (z : V → Label N K) (hz : (tests N K ε).Pass H z)
    (v : V) : z v = C.label M (f.vertex v) := by
  let z' := z ∘ f.vertex.symm
  have pull (v) : z v = z' (f.vertex v) := by simp [z']
  have pass' := ((tests N K ε).pass_iso f z z' pull).mp hz
  exact (pull v).trans (congrFun (C.eq_label M pass') (f.vertex v))

variable {M} {H : MapRep N}

theorem label_iso (f : M.map.Iso H.map) (v) : C.label M v = C.label H (f.vertex v) :=
  C.label_iso_of_pass H f _ (C.pass M) v

/-- A relabelling preserves the actual natural-number patch identifiers. -/
def occEquiv (f : M.map.Iso H.map) : C.Occ M ≃ C.Occ H where
  toFun j := ⟨j.val, by
    obtain ⟨v,_,hv⟩ := Finset.mem_image.mp j.property
    exact Finset.mem_image.mpr ⟨f.vertex v, Finset.mem_univ _, (congrArg patchName (C.label_iso f v).symm).trans hv⟩⟩
  invFun j := ⟨j.val, by
    obtain ⟨w,_,hw⟩ := Finset.mem_image.mp j.property
    exact Finset.mem_image.mpr ⟨f.vertex.symm w, Finset.mem_univ _, (congrArg patchName (C.label_iso f.symm w).symm).trans hw⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem part_iso (f : M.map.Iso H.map) (v) :
    C.occEquiv f (C.part M v) = C.part H (f.vertex v) :=
  Subtype.ext (congrArg patchName (C.label_iso f v))

theorem block_iso (f : M.map.Iso H.map) (j : C.Occ M) (v) :
    v ∈ C.block M j ↔ f.vertex v ∈ C.block H (C.occEquiv f j) := by
  rw [C.mem_block, C.mem_block, ← C.part_iso f v]
  exact (C.occEquiv f).injective.eq_iff.symm

theorem record_iso (f : M.map.Iso H.map) (j : C.Occ M) :
    C.record M j = C.record H (C.occEquiv f j) :=
  PatchRecord.extract_iso f (C.block_iso f j) (C.name M) (C.name H)
    (fun v => congrArg vertexName (C.label_iso f v)) _ _ (C.label_iso f) _ _ _ _

theorem checked_iso (f : M.map.Iso H.map) (j : C.Occ M) :
    C.checked M j = C.checked H (C.occEquiv f j) := Subtype.ext (C.record_iso f j)

end System
end PortGraph.ReplacementChoices

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementChoiceFamily
section
/-! # Term choices on isomorphism classes of certified maps -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.ReplacementChoices.System

universe u

variable {N K : ℕ} {ε : ℝ} (C : System N K ε) (Term : Checked N K ε → Type u)
  {A B : MapRep N}

def moveChoices (f : A.map.Iso B.map)
    (a : ∀ j, Term (C.checked A j)) (j : C.Occ B) : Term (C.checked B j) :=
  cast (congrArg Term (C.checked_iso f ((C.occEquiv f).symm j)))
    (a ((C.occEquiv f).symm j))

/-- Each occurrence chooses one term from the catalogue for its checked record. -/
def family : DecoratedMaps.Family N where
  Label M := ∀ j, Term (C.checked M j)
  move f :=
    { toFun := C.moveChoices Term f
      invFun := C.moveChoices Term f.symm
      left_inv a := by funext j; simp only [moveChoices, cast_cast]; rfl
      right_inv a := by funext j; simp only [moveChoices, cast_cast]; rfl }
  move_refl A a := by funext j; rfl
  move_trans f g a := by
    funext j
    change C.moveChoices Term (f.trans g) a j = C.moveChoices Term g (C.moveChoices Term f a) j
    simp only [moveChoices, cast_cast]
    rfl

instance (M : MapRep N) [∀ R, Fintype (Term R)] : Fintype ((C.family Term).Label M) :=
  inferInstanceAs (Fintype (∀ j, Term (C.checked M j)))

/-- The transported choice is the same term at the corresponding occurrence. -/
theorem family_move_apply (f : A.map.Iso B.map) (a : (C.family Term).Label A) (j : C.Occ A) :
    HEq ((C.family Term).move f a (C.occEquiv f j)) (a j) :=
  cast_heq _ _

/-- The checked record and its chosen term are preserved as a dependent pair. -/
theorem family_move_sigma (f : A.map.Iso B.map) (a : (C.family Term).Label A) (j : C.Occ A) :
    (⟨C.checked B (C.occEquiv f j), (C.family Term).move f a (C.occEquiv f j)⟩ : Σ R, Term R) =
      ⟨C.checked A j, a j⟩ :=
  Sigma.ext (C.checked_iso f j).symm (C.family_move_apply Term f a j)

end PortGraph.ReplacementChoices.System

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementChoicePartition
section
/-! # Pairing the canonical record occurrences of an old map -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace PortGraph.ReplacementChoices.System

open scoped BigOperators Classical
open UniformDecorations PatchRecord

variable {N K : ℕ} {ε : ℝ} (C : System N K ε) (M : MapRep N)

/-- The partition used by the old certificate, with the occurrences indexed
by their reported integer identifiers. -/
def partition : Partition (Fin M.vertexCount.val) (C.Occ M) K :=
  ⟨C.part M, C.block M, C.mem_block M, C.nonempty M, C.bounded M⟩

/-- Pair the checked records along the original cut edges of the old map. -/
abbrev pairing : StubPairing (fun j => (C.record M j).shape.Stub) :=
  (C.partition M).pairing M.map (C.label M) (C.name M)

variable {w : ℕ} {B : Type} [CommSemiring B]
    (Term : Checked N K ε → Type) (val : (R : Checked N K ε) → Term R → (R.val.shape.Stub → Bits w) → B)

/-- The selected open tensors, still contracted over the old-width exterior
variables. Different list indices contribute separately. -/
def choiceValue (choice : (C.family Term).Label M) : B :=
  ∑ x : (C.pairing M).Wire → Bits w, ∏ j,
    val (C.checked M j) (choice j) (fun s => x (((C.pairing M).ends.symm ⟨j,s⟩).1))

end PortGraph.ReplacementChoices.System

end

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0344
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.BoundedPatchReplacementOpen
section
/-! # The patch replacement theorem on the original open incidence graph -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

namespace PortGraph

open SiteTensor ChordGraph PlanarPatch Arithmetic

variable {V E B : Type} [Fintype E] [Fintype V] [Fintype B]

/-- One independent variable for each entry of an original local table. -/
abbrev PatchEntry (G : PortGraph V E) (attach : B → V) (q : ℕ) :=
  (v : V) × (G.Port v → Fin q) × ({b // attach b = v} → Fin q)

def inputTable (G : PortGraph V E) (attach : B → V) (q : ℕ) (F : Type*) [Field F] :
    G.StubTable attach (Fin q) (MvPolynomial (G.PatchEntry attach q) F) :=
  fun v a s => MvPolynomial.X ⟨v,a,s⟩

omit [Fintype B] in
/-- Specialize the independent input entries to any tables over a commutative
algebra. The enumeration of internal assignments is unchanged. -/
theorem specialize_inputTable (G : PortGraph V E) (attach : B → V) (q : ℕ)
    {F R : Type*} [Field F] [CommSemiring R] (h : F →+* R) (u : G.StubTable attach (Fin q) R)
    (x : B → Fin q) :
    MvPolynomial.eval₂Hom h (fun e : G.PatchEntry attach q => u e.1 e.2.1 e.2.2)
      (G.openValue attach (G.inputTable attach q F) x) = G.openValue attach u x := by
  simp [openValue, inputTable]

private theorem card_le_transport {α : Type*} {f g : Fintype α} {N : ℕ}
    (h : @Fintype.card α f ≤ N) : @Fintype.card α g ≤ N := by
  cases Subsingleton.elim f g
  exact h

private theorem contraction_eq_raw_pairing {J D : Type} [Fintype J] [Fintype D]
    {F R : Type*} [Field F] [CommSemiring R] (h : F →+* R)
    (H : PortGraph J D) (A : D → Type) [∀ e, Fintype (A e)]
    (U : ∀ j, (H.rawWiring F A).Leg j → R) :
    H.contraction (A := A) U = tablePairing h (H.rawWiring F A).coeff U := by
  unfold rawWiring at U ⊢
  dsimp only at U ⊢
  rw [contraction_eq_wiring]
  unfold tablePairing
  apply Finset.sum_congr (by ext; simp)
  intro a _
  congr 1
  unfold wiring
  split <;> simp

set_option maxHeartbeats 1200000 in
/-- The large-stub case of patch replacement. The closure uses an arbitrary polygon
numbering with the prescribed boundary order, ending at the designated root.
The symbolic trees and the program for their entries depend only on this numbering,
the original incidence map, and the ground field. -/
theorem large_stub_replacement {F : Type*} [Field F]
    (noPlane : ¬ Nonempty (SpectralPlacementPrices F (EuclideanSpace ℝ (Fin 2))))
    (K : ℕ) (hK : 0 < K) :
    ∃ c : ℕ, ∀ {V E B : Type} [Fintype E] [Fintype V] [Fintype B] (G : PortGraph V E) (attach : B → V) (w n : ℕ)
      (order : V ⊕ B ≃ Fin (n+1)) (b : B), order (.inr b) = Fin.last n →
      Fintype.card V ≤ K → (∀ v, Fintype.card (G.Port v) + Fintype.card {s // attach s = v} ≤ 4) →
      4 ≤ Fintype.card B →
      ∃ (L : ℕ) (u : Fin L → TrivalentTree (MvPolynomial (G.PatchEntry attach (2^w)) F)
        (fun _ : B => 2^w) (2^w)),
        L ≤ 2^(w+c) ∧
        (∀ j, (u j).labels = (List.finRange n).filterMap (fun i => stubLabel order i.castSucc) ∧
          (u j).Bounded (2^(8*w)) ∧ (u j).vertices + 2 = Fintype.card B) ∧
        (∀ j, (u j).FormulaBound (2^((20*(2*(5*K)+1)+7)*(w+1)))) ∧
        (∀ x, G.openValue attach (G.inputTable attach (2^w) F) x = ∑ j, (u j).eval x (x b)) ∧
        ∃ (r : ℕ) (p : Program F (G.PatchEntry attach (2^w)) r) (out : (j : Fin L) → (u j).Entry → Fin r),
          (∀ j e, registerPolynomial p (out j e) = (u j).entry e) ∧
          p.cost ≤ 2^((c+1+5*K+24+20*(2*(5*K)+1)+7)*(w+1)) := by
  obtain ⟨c,hc⟩ := bounded_replacement_in_format noPlane K hK
  refine ⟨c,?_⟩
  intro V E B _ _ _ G attach w n order b hroot hVK hdeg hlarge
  let H := G.closeStubs attach order
  let g := H.chordWidths (fun _ => w)
  let A := fun _ : E ⊕ B => Fin (2^w)
  let R := H.rawWiring F A
  let table := G.inputTable attach (2^w) F
  let U : ∀ i, CornerTable (MvPolynomial (G.PatchEntry attach (2^w)) F) (fun _ : B => 2^w) (R.Leg i) :=
    G.closedCorners attach order table
  obtain ⟨hv,he⟩ := G.closed_size_bounds attach hVK hdeg
  have hverts := Fintype.card_congr order
  rw [Fintype.card_fin] at hverts
  have hsum : total g ≤ 4*K*w := (H.total_chordWidths_le _).trans (by simpa using Nat.mul_le_mul_right w he)
  have hdeg' (i) : Fintype.card (H.Port i) ≤ 4 :=
    card_le_transport (G.closed_degree_le attach order hdeg i)
  have hload i : load i g ≤ 4*w := (H.load_chordWidths_le _ i).trans
    (by simpa using Nat.mul_le_mul_right w (hdeg' i))
  have hstate i : Fintype.card (R.Leg i) ≤ 2^(4*w) := by
    have h : Fintype.card (H.Port i → Fin (2^w)) ≤ 2^(4*w) := by
      rw [Fintype.card_fun, Fintype.card_fin, ← pow_mul, mul_comm]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right w (hdeg' i))
    exact card_le_transport h
  have hUF (i) : (U i).FormulaBound 1 :=
    G.closedCorners_formula attach order table (fun v a s => HasFormula.input _) i
  have hUlabel (i) : (U i).label = stubLabel order i := G.closedCorners_label attach order table i
  have hlab : (List.finRange n).filterMap (fun i => (U i.castSucc).label) =
      (List.finRange n).filterMap (fun i => stubLabel order i.castSucc) := by simp only [hUlabel]
  have hlen := nonroot_stub_count order hroot
  have hn : 0 < n := by rw [Fintype.card_sum] at hverts; omega
  obtain ⟨L,u,hL,hu,hform,hval,r,p,out,hp,hcost⟩ := hc hn (hverts ▸ hv) g hsum hload R
    (H.ofRaw_rawWiring_eq_graphClass F _) hstate U b
    (by rw [hUlabel, ← hroot]; simp [stubLabel])
    (fun _ _ _ => Nat.pow_le_pow_right (by decide) (by omega : w ≤ 8*w)) hUF
    (by rw [hlab]; omega)
  refine ⟨L,u,hL,fun j => ⟨?_,(hu j).2.1,?_⟩,hform,?_,r,p,out,hp,hcost⟩
  · simpa only [hlab] using (hu j).1
  · have hj := (hu j).2.2
    simpa only [hlab, hlen] using hj
  · intro x
    rw [G.openValue_eq_closed attach order table x]
    refine Eq.trans ?_ (hval x)
    exact contraction_eq_raw_pairing MvPolynomial.C H A (fun i => (U i).value x)

end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.BoundedPatchReplacementPrescribed
section
/-! # Patch replacement with a prescribed cyclic order on the named stubs -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

namespace PortGraph

open PlanarPatch Arithmetic

/-- A cut of the prescribed cyclic order lists the stubs in `Fin (b+1)`, with
the last one serving as the root. The wiring alone determines the list of
trees. Their symbolic identity specializes to every assignment of patch entries
over every commutative ground-field algebra. -/
theorem ordered_patch_replacement {F : Type*} [Field F]
    (noPlane : ¬ Nonempty (SpectralPlacementPrices F (EuclideanSpace ℝ (Fin 2))))
    (K : ℕ) (hK : 0 < K) :
    ∃ c : ℕ, ∀ {V E B : Type} [Fintype E] [Fintype V] [Fintype B]
      (G : PortGraph V E) (attach : B → V) (w b : ℕ) (stubs : B ≃ Fin (b+1)),
      Fintype.card V ≤ K → (∀ v, Fintype.card (G.Port v) + Fintype.card {s // attach s = v} ≤ 4) →
      3 ≤ b →
      ∃ (L : ℕ) (u : Fin L → TrivalentTree (MvPolynomial (G.PatchEntry attach (2^w)) F)
        (fun _ : B => 2^w) (2^w)), L ≤ 2^(w+c) ∧
        (∀ j, (u j).labels = (List.finRange b).map (fun i => stubs.symm i.castSucc) ∧
          (u j).Bounded (2^(8*w)) ∧ (u j).vertices + 2 = Fintype.card B) ∧
        (∀ j, (u j).FormulaBound (2^((20*(2*(5*K)+1)+7)*(w+1)))) ∧
        (∀ {R : Type*} [CommSemiring R] (h : F →+* R) (T : G.StubTable attach (Fin (2^w)) R)
          (x : B → Fin (2^w)), G.openValue attach T x =
            ∑ j, ((u j).map (MvPolynomial.eval₂Hom h (fun e : G.PatchEntry attach (2^w) =>
              T e.1 e.2.1 e.2.2))).eval x (x (stubs.symm (Fin.last b)))) ∧
        ∃ (r : ℕ) (p : Program F (G.PatchEntry attach (2^w)) r) (out : (j : Fin L) → (u j).Entry → Fin r),
          (∀ j e, registerPolynomial p (out j e) = (u j).entry e) ∧
          p.cost ≤ 2^((c+1+5*K+24+20*(2*(5*K)+1)+7)*(w+1)) := by
  obtain ⟨c,hc⟩ := large_stub_replacement noPlane K hK
  refine ⟨c,?_⟩
  intro V E B _ _ _ G attach w b stubs hv hd hlarge
  let old := Fintype.equivFin V
  let order := polygonOrder old stubs
  have hb : Fintype.card B = b+1 := (Fintype.card_congr stubs).trans (Fintype.card_fin _)
  obtain ⟨L,u,hL,hu,hw,hval,hprog⟩ := hc G attach w (Fintype.card V + b) order
    (stubs.symm (Fin.last b)) (polygonOrder_root old stubs) hv hd (by omega)
  refine ⟨L,u,hL,fun j => ⟨(hu j).1.trans (polygonOrder_stubs old stubs),(hu j).2⟩,
    hw,?_,hprog⟩
  intro R _ h T x
  let f := MvPolynomial.eval₂Hom h (fun e : G.PatchEntry attach (2^w) => T e.1 e.2.1 e.2.2)
  calc
    _ = f (G.openValue attach (G.inputTable attach (2^w) F) x) :=
      (G.specialize_inputTable attach _ h T x).symm
    _ = ∑ j, f ((u j).eval x (x (stubs.symm (Fin.last b)))) := by rw [hval, map_sum]
    _ = _ := Finset.sum_congr rfl (fun j _ => ((u j).eval_map f _ _).symm)

end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.RecordReplacementSmall
section
/-! # The one-role patch coefficient and its circuit

The coefficient of the unique role is the entire old patch evaluated at the
named boundary tuple. The common word width can exceed the old stub width.
Out-of-range tuples read a zero entry from the same batch circuit.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators
namespace PortGraph.ReplacementTemplate

open PlanarPatch Arithmetic

variable {B : Type} (direction : B → Bool) {q D : ℕ} {R : Type*}

/-- A boundary tuple in the common wire alphabet selects an old entry exactly
when all its coordinates lie in the old alphabet. -/
def padStubs [Zero R] (U : (B → Fin q) → R) (x : B → Fin D) : R :=
  if h : ∀ b, (x b).val < q then U (fun b => ⟨(x b).val,h b⟩) else 0

@[simp] theorem padStubs_castLE [Zero R] (hq : q ≤ D) (U : (B → Fin q) → R)
    (x : B → Fin q) : padStubs U (fun b => (x b).castLE hq) = U x := by
  exact dite_eq_left (fun b => (x b).isLt)

/-- The coefficient on the numbered ports at the single role. -/
def singleCoefficient [Zero R] (U : (B → Fin q) → R) (v : Unit)
    (a : LocalPort (singleRole direction) v → Fin D) : R :=
  padStubs U (fun b => a ((singlePortEquiv direction v).symm b))

/-- The same coefficient with separate arguments for internal and boundary ports,
as required by open contraction. -/
def singleTable [Zero R] (U : (B → Fin q) → R) :
    (singleRole direction).graph.StubTable (singleRole direction).attach (Fin D) R :=
  fun v a s => singleCoefficient direction U v (Sum.elim a s)

/-- Summing over the empty internal wiring and multiplying over the single
role evaluates its table at the given stub tuple. -/
theorem single_openValue [CommSemiring R] (U : (B → Fin q) → R) (x : B → Fin D) :
    (singleRole direction).graph.openValue (singleRole direction).attach
      (singleTable direction U) x = padStubs U x := by
  change (∑ _y : Empty → Fin D, ∏ _v : Unit, padStubs U x) = padStubs U x
  simp

/-- At embedded boundary indices, replacing the old patch by the one-role
template preserves its open contraction over any commutative semiring. -/
theorem single_openValue_old {V E : Type*} [Fintype V] [Fintype E] [CommSemiring R]
    (G : PortGraph V E) (attach : B → V) (U : G.StubTable attach (Fin q) R)
    (hq : q ≤ D) (x : B → Fin q) :
    (singleRole direction).graph.openValue (singleRole direction).attach
      (singleTable direction (G.openValue attach U)) (fun b => (x b).castLE hq) =
      G.openValue attach U x :=
  (single_openValue direction (G.openValue attach U) (fun b => (x b).castLE hq)).trans
    (padStubs_castLE hq _ x)

variable {V E F I : Type*} [Fintype V] [Fintype E] [Field F]
  (G : PortGraph V E) (attach : B → V)

/-- Every padded coefficient comes from the direct open-tensor formula or
from the constant zero formula. -/
theorem singleCoefficient_hasFormula (U : G.StubTable attach (Fin q) (MvPolynomial I F))
    (hU : ∀ v a s, HasFormula 1 (U v a s)) (v : Unit)
    (a : LocalPort (singleRole direction) v → Fin D) :
    HasFormula ((Fintype.card (E → Fin q) + 1) * (Fintype.card V + 1))
      (singleCoefficient direction (G.openValue attach U) v a) := by
  unfold singleCoefficient padStubs
  split
  · exact G.small_stub_formula attach q U hU _
  · exact (show HasFormula 1 (0 : MvPolynomial I F) by simpa using HasFormula.const (I := I) (0 : F)).mono
      (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))

/-- A common exponential bound on every role coefficient for patches of at
most `K` vertices and degree at most four. -/
theorem singleCoefficient_hasFormula_bound [Fintype B] {K w : ℕ}
    (hK : Fintype.card V ≤ K)
    (hdeg : ∀ v, Fintype.card (G.Port v) + Fintype.card {b // attach b = v} ≤ 4)
    (U : G.StubTable attach (Fin (2^w)) (MvPolynomial I F))
    (hU : ∀ v a s, HasFormula 1 (U v a s)) (v : Unit)
    (a : LocalPort (singleRole direction) v → Fin D) :
    HasFormula (2^((5*K+5)*(w+1))) (singleCoefficient direction (G.openValue attach U) v a) := by
  apply (singleCoefficient_hasFormula direction G attach U hU v a).mono
  have he : Fintype.card E ≤ 4*K := by
    have h := (G.closed_size_bounds attach hK hdeg).2
    rw [Fintype.card_sum] at h
    omega
  have hr : 2^(w*(4*K))+1 ≤ 2^(w*(4*K)+1) := by
    rw [pow_succ]; have := Nat.two_pow_pos (w*(4*K)); omega
  calc
    _ = (2^(w*Fintype.card E)+1) * (Fintype.card V+1) := by simp [pow_mul]
    _ ≤ 2^(w*(4*K)+1) * 2^(K+1) := Nat.mul_le_mul
      ((Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left w he)) 1).trans hr)
      ((Nat.succ_le_succ hK).trans Nat.lt_two_pow_self.le)
    _ ≤ _ := by rw [← pow_add]; apply Nat.pow_le_pow_right (by decide); nlinarith

/-- One program computes the role coefficient at every padded input. Reusing
the old batch circuit requires only a constant register for illegal tuples. -/
theorem singleCoefficient_program [Fintype B] {K w : ℕ} (hK : Fintype.card V ≤ K)
    (hdeg : ∀ v, Fintype.card (G.Port v) + Fintype.card {b // attach b = v} ≤ 4)
    (hsmall : Fintype.card B ≤ 3)
    (U : G.StubTable attach (Fin (2^w)) (MvPolynomial I F))
    (hU : ∀ v a s, HasFormula 1 (U v a s)) :
    ∃ (r : ℕ) (P : Program F I r)
      (out : (v : Unit) → (LocalPort (singleRole direction) v → Fin D) → Fin r),
      (∀ v a, registerPolynomial P (out v a) =
        singleCoefficient direction (G.openValue attach U) v a) ∧
      P.cost ≤ 2^((5*K+5)*(w+1)) := by
  obtain ⟨r,P,o,hp,hc⟩ := G.small_stub_program attach hK hdeg hsmall U hU
  let x (v : Unit) (a : LocalPort (singleRole direction) v → Fin D) (b : B) :=
    a ((singlePortEquiv direction v).symm b)
  let out (v : Unit) (a : LocalPort (singleRole direction) v → Fin D) : Fin (r+1) :=
    if h : ∀ b, (x v a b).val < 2^w then (o (fun b => ⟨_,h b⟩)).succ else 0
  refine ⟨r+1,P.step (.constant 0),out,?_,?_⟩
  · intro v a
    change registerPolynomial _ (out v a) = padStubs _ (x v a)
    unfold out padStubs
    split
    · exact hp _
    · simp [gatePolynomial]
  · simpa [Program.cost_step, Gate.cost] using hc

end PortGraph.ReplacementTemplate

end

end SpectralBooks
end LinearAlgebra
end OAI
end

-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementNewWeight
section
/-! # Factoring the accepted forward replacement weight along its paired stubs -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

namespace PortGraph.ReplacementTemplate

open UniformDecorations

variable {O J I A : Type} {T : J → ReplacementTemplate.{0,0,0}}
  [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire] {s : ℕ}

/-- The single role table, reading internal and exterior incidences separately. -/
def roleTable (C : (a : RoleLabel T) → (RolePort T a → Bits s) → A) (j : J) :
    (T j).graph.StubTable (T j).attach (Bits s) A :=
  fun v y b => C ⟨j,v⟩ (Sum.elim y b ∘ localPortEquiv T ⟨j,v⟩)

/-- Lift local internal/stub tables to the uniform tagged-port address used
by the smaller tensor table. -/
def roleCoefficient (U : (j : J) → (T j).graph.StubTable (T j).attach (Bits s) A) :
    (a : RoleLabel T) → (RolePort T a → Bits s) → A :=
  fun a x => U a.1 a.2 (fun p => x ((localPortEquiv T a).symm (.inl p)))
    (fun b => x ((localPortEquiv T a).symm (.inr b)))

omit [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire] in
@[simp] theorem roleTable_roleCoefficient
    (U : (j : J) → (T j).graph.StubTable (T j).attach (Bits s) A) (j : J) :
    roleTable (roleCoefficient U) j = U j := by
  funext v y b
  simp only [roleTable, roleCoefficient, Function.comp_apply, Equiv.apply_symm_apply,
    Sum.elim_inl, Sum.elim_inr]

namespace Forward

variable (tag : O ↪ J) (P : StubPairing (fun i => (T (tag i)).Stub))
local notation "G" => graph tag P
local notation "L" => label (T := T) tag

private def insidePort (i : O) {v : (T (tag i)).Role} (p : (T (tag i)).graph.Port v) :
    (G).Port ⟨i,v⟩ :=
  ⟨(.inr ⟨i,p.1.1⟩,p.1.2), (P.vertex_internal (pieces (T := T) tag) i p.1.1 p.1.2).trans
    (congrArg (Sigma.mk i) p.2)⟩

private def outsidePort (i : O) {v : (T (tag i)).Role} (b : {s // (T (tag i)).attach s = v}) :
    (G).Port ⟨i,v⟩ :=
  let d := P.ends.symm ⟨i,b.1⟩
  ⟨(.inl d.1,d.2), by
    rw [StubPairing.vertex_exterior]
    unfold StubPairing.outside
    change (fun s : Σ j, (T (tag j)).Stub => (⟨s.1,(T (tag s.1)).attach s.2⟩ :
      StubPairing.Vertex (pieces (T := T) tag))) (P.ends (P.ends.symm ⟨i,b.1⟩)) = _
    rw [Equiv.apply_symm_apply]
    exact congrArg (Sigma.mk i) b.2⟩

private theorem read_outsidePort (i : O) {v : (T (tag i)).Role} (b : {s // (T (tag i)).attach s = v}) :
    portRole tag P ⟨i,v⟩ (outsidePort tag P i b) = tagPort T (tag i) v (.inr b) := by
  apply Subtype.ext
  change Sum.inr (liftTag tag (fun j => (T j).Stub) (P.ends (P.ends.symm ⟨i,b.1⟩))) = _
  rw [Equiv.apply_symm_apply]
  rfl

private def splitWireValues (D : Type) :
    (P.Edge (pieces (T := T) tag) → D) ≃ ((P.Wire → D) × ((i : O) → (T (tag i)).Wire → D)) :=
  (Equiv.sumArrowEquivProdArrow _ _ D).trans
    ((Equiv.refl _).prodCongr (Equiv.piCurry (fun _ _ => D)))

/-- The exact product of open weights on a forward assembly. An entry of an
exterior wire is shared by the two saved stub endpoints. -/
theorem contraction_eq_openValues [Fintype O] [CommSemiring A]
    (C : (a : RoleLabel T) → (RolePort T a → Bits s) → A)
    (read : (v : StubPairing.Vertex (pieces (T := T) tag)) → (G).Port v ≃ RolePort T (L v))
    (hread : ∀ v p, read v p = portRole tag P v p) :
    (G).contraction (A := fun _ => Bits s) (fun v a => C (L v) (a ∘ (read v).symm)) =
      ∑ x : P.Wire → Bits s, ∏ i : O, (T (tag i)).graph.openValue (T (tag i)).attach
        (roleTable C (tag i)) (fun b => x (P.ends.symm ⟨i,b⟩).1) := by
  unfold contraction openValue
  simp_rw [Fintype.prod_sum]
  rw [← Fintype.sum_prod_type']
  let eqv := splitWireValues tag P (Bits s)
  refine Finset.sum_nbij' eqv eqv.symm (fun _ _ => by simp) (fun _ _ => by simp)
    (fun a _ => eqv.symm_apply_apply a) (fun x _ => eqv.apply_symm_apply x) ?_
  intro a _
  rw [Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro v _
  apply congrArg (C ⟨tag i,v⟩)
  funext p
  obtain ⟨p,rfl⟩ := (localPortEquiv T ⟨tag i,v⟩).symm.surjective p
  simp only [Function.comp_apply, Equiv.apply_symm_apply]
  cases p with
  | inl d =>
    have he : (read ⟨i,v⟩).symm (tagPort T (tag i) v (.inl d)) = insidePort tag P i d :=
      (read ⟨i,v⟩).symm_apply_eq.mpr (hread ⟨i,v⟩ (insidePort tag P i d)).symm
    exact congrArg ((G).atVertex a ⟨i,v⟩) he
  | inr b =>
    have he : (read ⟨i,v⟩).symm (tagPort T (tag i) v (.inr b)) = outsidePort tag P i b :=
      (read ⟨i,v⟩).symm_apply_eq.mpr
        ((hread ⟨i,v⟩ _).trans (read_outsidePort tag P i b)).symm
    exact congrArg ((G).atVertex a ⟨i,v⟩) he

variable [Fintype O] [DecidableEq (StubPairing.Vertex (pieces (T := T) tag))]

/-- Read the accepted uniform-table weight on the actual rooted map assembled
from these pieces. The sole condition on its port order says that its numbering
is the one transported from the catalogue templates. -/
theorem roleContraction_eq_openValues [CommSemiring A] (R : LocalRules (I := I) T)
    (C : (a : RoleLabel T) → (RolePort T a → Bits s) → A)
    (root : StubPairing.Vertex (pieces (T := T) tag)) (num : (G).Numbering)
    (degree : ∀ v, Fintype.card ((G).Port v) ≤ 4) (connected : (G).ConnectedFrom root)
    (slot : ∀ v p, (num v p).val = (R.slot _ (portRole tag P v p)).val) :
    let M : RootedMap _ _ := ⟨G,root,num,degree,connected⟩
    ∀ hz : R.Accepts M L, R.roleContraction M C ⟨L,hz⟩ =
      ∑ x : P.Wire → Bits s, ∏ i : O, (T (tag i)).graph.openValue (T (tag i)).attach
        (roleTable C (tag i)) (fun b => x (P.ends.symm ⟨i,b⟩).1) := by
  intro M hz
  let hv := hz.2.2.choose
  apply contraction_eq_openValues tag P C (fun v => Equiv.ofBijective _ (readPort_bijective hv v))
  intro v p
  apply (R.slot (L v)).injective
  exact (readPort_spec hv p).1.trans (Fin.ext (slot v p))

omit [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire] in
private theorem slot_eq_endNumber (slot : Numbering T) {a : RoleLabel T} (p : RolePort T a) :
    slot a p = endNumber slot p.val := by rcases p with ⟨p,rfl⟩; rfl

/-- In terms of a named representative, its incidence and the recorded numbers
of the paired ends are sufficient to identify the open-factor expansion. -/
theorem mapWeight_eq_openValues [CommSemiring A] (R : LocalRules (I := I) T)
    (C : (a : RoleLabel T) → (RolePort T a → Bits s) → A)
    (M : RootedMap (StubPairing.Vertex (pieces (T := T) tag)) (P.Edge (pieces (T := T) tag)))
    (src : M.graph = G)
    (ports : ∀ e b, M.portNumber e b = (endNumber R.slot (namedEnd tag P (e,b))).val)
    (hz : R.Accepts M L) : R.roleContraction M C ⟨L,hz⟩ =
      ∑ x : P.Wire → Bits s, ∏ i : O, (T (tag i)).graph.openValue (T (tag i)).attach
        (roleTable C (tag i)) (fun b => x (P.ends.symm ⟨i,b⟩).1) := by
  obtain ⟨g,root,num,degree,connected⟩ := M
  change g = G at src
  subst g
  refine roleContraction_eq_openValues tag P R C root num degree connected ?_ hz
  rintro _ ⟨⟨e,b⟩,rfl⟩
  rw [slot_eq_endNumber]
  exact ports e b

/-- The same weight over the original alphabet, using the actual zero support
and the actual open tensors computed by the selected tree terms. -/
theorem mapWeight_eq_oldWidthValues [CommSemiring A] (R : LocalRules (I := I) T)
    (C : (a : RoleLabel T) → (RolePort T a → Bits s) → A)
    (M : RootedMap (StubPairing.Vertex (pieces (T := T) tag)) (P.Edge (pieces (T := T) tag)))
    (src : M.graph = G)
    (ports : ∀ e b, M.portNumber e b = (endNumber R.slot (namedEnd tag P (e,b))).val)
    (hz : R.Accepts M L) {q : ℕ} (hq : q ≤ 2^s)
    (term : (i : O) → ((T (tag i)).Stub → Fin q) → A)
    (hzero : ∀ i y b, q ≤ (y b).val → (T (tag i)).graph.openValue (T (tag i)).attach
      (roleTable C (tag i)) y = 0)
    (hlegal : ∀ i x, (T (tag i)).graph.openValue (T (tag i)).attach (roleTable C (tag i))
      (fun b => (x b).castLE hq) = term i x) :
    R.roleContraction M C ⟨L,hz⟩ =
      ∑ x : P.Wire → Fin q, ∏ i, term i (fun b => x (P.ends.symm ⟨i,b⟩).1) :=
  (mapWeight_eq_openValues tag P R C M src ports hz).trans
    (P.sum_boundary_eq_original hq _ term hzero hlegal)

/-- Apply the padding identity supplied by every record term's
`openValue_all`. The result is indexed by the old exterior wire states. -/
theorem mapWeight_of_paddedTerms [CommSemiring A] (R : LocalRules (I := I) T)
    (C : (a : RoleLabel T) → (RolePort T a → Bits s) → A)
    (M : RootedMap (StubPairing.Vertex (pieces (T := T) tag)) (P.Edge (pieces (T := T) tag)))
    (src : M.graph = G)
    (ports : ∀ e b, M.portNumber e b = (endNumber R.slot (namedEnd tag P (e,b))).val)
    (hz : R.Accepts M L) {q : ℕ} (hq : q ≤ 2^s)
    (term : (i : O) → ((T (tag i)).Stub → Fin q) → A)
    (hpad : ∀ i y, (T (tag i)).graph.openValue (T (tag i)).attach (roleTable C (tag i)) y =
      padStubs (term i) y) :
    R.roleContraction M C ⟨L,hz⟩ =
      ∑ x : P.Wire → Fin q, ∏ i, term i (fun b => x (P.ends.symm ⟨i,b⟩).1) := by
  apply mapWeight_eq_oldWidthValues tag P R C M src ports hz hq term
  · intro i y b hb
    rw [hpad]
    exact dite_eq_right (fun h => (h b).not_ge hb)
  · intro i x
    rw [hpad, padStubs_castLE]

end Forward
end PortGraph.ReplacementTemplate

end

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.PortGraph.RecordReplacementDisk
section
/-! # The disk certificate of each actual replacement term

The local rotation comes from the template's numbered ports and the forest
uses every internal edge of the selected tree. The first return to named
stubs is precisely the old record's contour in either branch.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
set_option maxHeartbeats 400000
namespace PortGraph.PatchShape.RecordTerm

open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch PlanarSurgery
open PlanarPatch UniformDecorations ReplacementTemplate

variable {K w : ℕ} {F : Type} [Field F] {R : PatchShape K} {hc : R.InternallyConnected}
  (u : R.RecordTerm hc w F)

abbrev Dart := (u.piece.Edge × Bool) ⊕ R.Stub

/-- Rotation at the numbered ports of the actual selected term. -/
def turn : Perm u.Dart := u.piece.slotTurn u.slotEquiv

/-- All internal wires of the replacement tree are retained in its disk. -/
def mate : Perm u.Dart := Equiv.sumCongr PortGraph.cross (Equiv.refl _)

private theorem turn_direct (small : Fintype.card R.Stub ≤ 3) :
    (direct (hc := hc) (w := w) (F := F) small).turn = R.singleTurn := R.singleTurn_numbered hc

private theorem turn_pruned {b : ℕ} (total : Fintype.card R.Stub = b+1) (large : 3 ≤ b)
    (t : TrivalentTree (MvPolynomial (UniformDecorations.Address w) F) (fun _ : R.Stub => 2^w) (2^w))
    (labels : t.labels = (List.finRange b).map (fun i => (R.contourSlots hc total).symm i.castSucc))
    (bd n c) :
    (pruned total large t labels bd n c).turn =
      t.namedTurn (rootMem total large t labels) (stubEquiv total t labels).symm :=
  t.slotTurn_eq_namedTurn (rootMem total large t labels) (stubEquiv total t labels).symm

/-- Cutting through every internal edge leaves just one boundary cycle. -/
theorem contour_sameCycle (a b : u.Dart) : (u.turn * u.mate).SameCycle a b := by
  cases u with
  | direct small =>
    rw [turn_direct]
    exact R.singleContour_sameCycle hc a b
  | pruned total large t labels bd n c =>
    rw [turn_pruned]
    exact t.sameCycle_namedContour _ _ a b

theorem transportCost {A : Type*} {d₁ d₂ : DecidableEq A} {f₁ f₂ : Fintype A}
    {p q : Perm A}
    (h : 2 * (@cycles A d₁ f₁ p - @cycles A d₁ f₁ (p*q)) = ((@Equiv.Perm.support A d₁ f₁ q).card : ℤ)) :
    2 * (@cycles A d₂ f₂ p - @cycles A d₂ f₂ (p*q)) = ((@Equiv.Perm.support A d₂ f₂ q).card : ℤ) := by
  obtain rfl : d₁ = d₂ := Subsingleton.elim _ _
  obtain rfl : f₁ = f₂ := Subsingleton.elim _ _
  exact h

/-- Euler cost of the full replacement tree, counting both ends of each wire. -/
theorem contour_cost :
    2 * (cycles u.turn - cycles (u.turn * u.mate)) = (u.mate.support.card : ℤ) := by
  cases u with
  | direct small =>
    rw [turn_direct]
    exact transportCost R.singleContour_cost
  | pruned total large t labels bd n c =>
    rw [turn_pruned]
    exact transportCost (t.namedForest_euler (rootMem total large t labels) (stubEquiv total t labels).symm)

/-- Deleting the internal darts from the disk boundary keeps exactly the
canonical cyclic word of the old patch. -/
theorem contour_onStubs (cover : Covers (u.turn * u.mate) (.inr : R.Stub ↪ u.Dart)) :
    onStubs _ _ cover = R.contourStubWord.formPerm := by
  cases u with
  | direct small =>
    revert cover
    rw [turn_direct]
    intro cover
    exact R.singleContour_onStubs cover
  | pruned total large t labels bd n c =>
    revert cover
    rw [turn_pruned]
    intro cover
    exact (t.onStubs_namedContour (rootMem total large t labels) _
      (stubNames_complete total t labels).1 (stubNames_complete total t labels).2).trans
        (formPerm_labels total t labels)

section Family

variable {J : Type} {S : J → PatchShape K} {conn : ∀ j, (S j).InternallyConnected}
  (U : ∀ j, (S j).RecordTerm (conn j) w F)

/-- A mixed family of genuine replacement terms has the assembled disk certificate. -/
def pieceDiskData : StubPairing.PieceDiskData (fun j => (U j).piece) where
  turn j := (U j).turn
  forest j := (U j).mate
  subpair _ _ := Or.inr rfl
  oneBoundary j := (U j).contour_sameCycle
  cost j := transportCost (U j).contour_cost

/-- The certificate's local turn agrees with the actual piece numbering. -/
theorem pieceTurn_eq (j : J) :
    StubPairing.pieceTurn (fun j => (U j).piece) (fun j => (U j).numbering) j =
      (pieceDiskData U).turn j :=
  (StubPairing.pieceTurn_eq_slotTurn (fun i => (U i).piece) (fun i => (U i).numbering) j).trans
    ((U j).piece.slotTurn_finCongr (U j).slotEquiv _)

/-- Returning to a live patch's boundary recovers the old record order. -/
theorem pieceDiskData_stubTurn (live : ∀ j, Nonempty (S j).Stub) (j : J) :
    (pieceDiskData U).stubTurn _ live j = (S j).contourStubWord.formPerm :=
  (U j).contour_onStubs _

end Family
end PortGraph.PatchShape.RecordTerm

end

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- PART OAI.SpectralParts.P35
section


-- MODULE OAI.Fused.B0351
section
set_option maxHeartbeats 1200000

-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementRecoverChoices
section
/-! # Recovering the choices of a certified representative

After the saved records have been expanded, the old verifier gives each
vertex its canonical label. Each copy of a record then indexes exactly one
canonical patch, and the sorted checked record at that patch recovers every
saved field. The chosen replacement term can thus be read on the ordinary
finite representative of the expanded map.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.ReplacementChoices

open MapLabels

namespace Checked

variable {N K : ℕ} {ε : ℝ} (R : Checked N K ε)

/-- The common identifier in the record, read at its first vertex. -/
def patchId : ℕ := patchName (R.val.label ⟨0, R.val.shape.positive⟩)

theorem patchName_eq (i : R.val.shape.Vertex) : patchName (R.val.label i) = R.patchId :=
  R.property.commonPatch _ _

end Checked

namespace System

universe u
variable {N K : ℕ} {ε : ℝ} (C : System N K ε) {J : Type}
  (R : J → Checked N K ε)

abbrev records (j : J) := (R j).val

/-- Precise occurrence, label and record equalities for the recovered
representative, expressed on the original vertices before relabelling. -/
structure Recovered (H : MapRep N) (fV : PatchRecord.vertices (records R) → Fin H.vertexCount.val) where
  occ : J ≃ C.Occ H
  part : ∀ v, C.part H (fV v) = occ v.1
  checked : ∀ j, C.checked H (occ j) = R j
  label : ∀ v, PatchRecord.labels (records R) v = C.label H (fV v)

namespace Recovered

variable {C R} {H : MapRep N} {fV} (d : C.Recovered R H fV)

include d in
theorem name (v) : vertexName (PatchRecord.labels (records R) v) = C.name H (fV v) :=
  congrArg vertexName (d.label v)

/-- Install the actual saved term at every occurrence of the recovered map. -/
def choices (Term : Checked N K ε → Type u) (t : ∀ j, Term (R j)) : (C.family Term).Label H :=
  fun k => cast (congrArg Term (by rw [← d.checked, d.occ.apply_symm_apply])) (t (d.occ.symm k))

theorem choices_sigma (Term : Checked N K ε → Type u) (t : ∀ j, Term (R j)) (j : J) :
    (⟨C.checked H (d.occ j), d.choices Term t (d.occ j)⟩ : Σ Q, Term Q) = ⟨R j,t j⟩ := by
  apply Sigma.ext (d.checked j)
  exact (cast_heq _ _).trans (by rw [d.occ.symm_apply_apply])

end Recovered

variable [Fintype J] (P : StubPairing (fun j => (R j).val.shape.Stub))
  (r : PatchRecord.vertices (records R)) (hc : (PatchRecord.graph (records R) P).ConnectedFrom r)

abbrev oldMap := PatchRecord.asMap (records R) P r hc

variable (orient : ∀ e b, (P.ends (e,b)).2.val.side = b)
  (types : ∀ v, (oldMap R P r hc).typeAt v = (R v.1).val.shape.typeAt v.2)
  (pass : (tests N K ε).Pass (oldMap R P r hc) (PatchRecord.labels (records R)))
  (boundary : ∀ e, (R (P.ends (e,false)).1).patchId ≠ (R (P.ends (e,true)).1).patchId)

set_option maxHeartbeats 1600000 in
include orient types pass boundary in
/-- Re-reading the certified map on any isomorphic representative identifies
all of the decoded occurrences and their checked old records. -/
def recover (H : MapRep N) (f : (oldMap R P r hc).Iso H.map) : C.Recovered R H f.vertex := by
  let z := PatchRecord.labels (records R)
  let M := oldMap R P r hc
  have hz (v) : z v = C.label H (f.vertex v) := C.label_iso_of_pass H f z pass v
  have saved (v : PatchRecord.vertices (records R)) : patchName (z v) = (R v.1).patchId :=
    (R v.1).patchName_eq v.2
  have witness (j : J) : Nonempty (PatchRecord.pieces (records R) j).Vertex :=
    ⟨⟨0, (R j).val.shape.positive⟩⟩
  have checks := C.partition_checks M z pass
  have inj : Function.Injective (fun j => (R j).patchId) :=
    P.patchId_injective (PatchRecord.pieces (records R)) _ boundary _ saved (fun v => by
      have fiber : StubPairing.idFiber (PatchRecord.pieces (records R)) (fun x => patchName (z x)) v =
          RootedMap.patchFiber (fun x => patchName (z x)) v := by
        ext x
        simp [StubPairing.idFiber, RootedMap.patchFiber]
      rw [fiber]
      exact (checks.2.1 v).1) witness
  let chooseOcc (j : J) := C.part H (f.vertex ⟨j,(witness j).some⟩)
  have id_eq (v : PatchRecord.vertices (records R)) :
      (C.part H (f.vertex v)).val = (R v.1).patchId := (congrArg patchName (hz v).symm).trans (saved v)
  have choose_id (j : J) : (chooseOcc j).val = (R j).patchId := id_eq ⟨j,_⟩
  have part (v : PatchRecord.vertices (records R)) : C.part H (f.vertex v) = chooseOcc v.1 :=
    Subtype.ext ((id_eq v).trans (choose_id v.1).symm)
  let occ := Equiv.ofBijective chooseOcc <| by
    constructor
    · intro j k h
      exact inj (((choose_id j).symm.trans (congrArg Subtype.val h)).trans (choose_id k))
    · intro k
      obtain ⟨w,rfl⟩ := C.part_surjective H k
      obtain ⟨v,rfl⟩ := f.vertex.surjective w
      exact ⟨v.1, (part v).symm⟩
  refine ⟨occ,part,?_,hz⟩
  intro j
  apply Subtype.ext
  let nm : PatchRecord.vertices (records R) ↪ ℕ := ⟨fun v => vertexName (z v),checks.1⟩
  have flags (v : PatchRecord.vertices (records R)) :
      ((R v.1).val.shape.typeAt v.2).root = decide (v = r) := congrArg MapType.root (types v).symm
  have orig := PatchRecord.extract_asMap (records R) P orient r hc flags nm j (R j).property.sorted
  have block (v) : v ∈ PatchRecord.occurrence (records R) j ↔ f.vertex v ∈ C.block H (occ j) := by
    rw [PatchRecord.mem_occurrence, C.mem_block, part v]
    exact occ.injective.eq_iff.symm
  have he := PatchRecord.extract_iso f block nm (C.name H) (fun v => congrArg vertexName (hz v))
    z _ hz (PatchRecord.occurrence_nonempty _ j) (PatchRecord.occurrence_small _ j) (C.nonempty H _) (C.bounded H _)
  exact he.symm.trans orig

include orient types pass boundary in
/-- The old verifier supplies the cap and sphericity needed to put the actual
expanded map into the finite class sum. -/
def recoverToRep :
    let M := oldMap R P r hc
    let hm := C.member M _ pass
    C.Recovered R (M.toRep hm.1 hm.2) (M.toRepIso hm.1 hm.2).vertex :=
  C.recover R P r hc orient types pass boundary _ _

end System
end PortGraph.ReplacementChoices

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementDecodedChoices
section
/-! # Recovering the chosen old terms from the smaller map

The local root, port, and edge checks on the decorated replacement recover
a passing old map. Its occurrence coordinates assign each advertised term
to the corresponding canonical patch of the old representative.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.ReplacementTemplate

open ReplacementChoices MapLabels

universe u

variable {N K : ℕ} {ε : ℝ} (C : System N K ε)
  {I : Type} (R : I → Checked N K ε) [Fintype I]
  (P : StubPairing (fun i => (R i).val.shape.Stub))

local notation "records" => (Subtype.val ∘ R)

/-- Data recovered on the old expansion, in the original occurrence coordinates. -/
structure DecodedChoices where
  root : PatchRecord.vertices records
  connected : (PatchRecord.graph records P).ConnectedFrom root
  types : ∀ v, (PatchRecord.asMap records P root connected).typeAt v = (R v.1).val.shape.typeAt v.2
  pass : (tests N K ε).Pass (PatchRecord.asMap records P root connected) (PatchRecord.labels records)
  recovered :
    let M := PatchRecord.asMap records P root connected
    let hm := C.member M _ pass
    C.Recovered R (M.toRep hm.1 hm.2) (M.toRepIso hm.1 hm.2).vertex

namespace DecodedChoices

variable {C R P} (d : DecodedChoices C R P)

/-- The finite representative of the decoded old map. -/
def toRep : MapRep N :=
  let M := PatchRecord.asMap records P d.root d.connected
  let hm := C.member M _ d.pass
  M.toRep hm.1 hm.2

/-- The old representative with the particular term chosen in each smaller tree. -/
def decorated (Term : Checked N K ε → Type u) (t : ∀ i, Term (R i)) : (C.family Term).Rep :=
  ⟨d.toRep, d.recovered.choices Term t⟩

/-- Reading a term on the representative recovers its advertised catalogue entry. -/
theorem decorated_sigma (Term : Checked N K ε → Type u) (t : ∀ i, Term (R i)) (i : I) :
    (⟨C.checked d.toRep (d.recovered.occ i), (d.decorated Term t).2 (d.recovered.occ i)⟩ :
      Σ Q, Term Q) = ⟨R i,t i⟩ :=
  d.recovered.choices_sigma Term t i

end DecodedChoices

section Decoder

variable {V E J : Type} {T : J → ReplacementTemplate.{0,0,0}} {H : PortGraph V E}
  {num : H.FourPortNumbering} {slot : Numbering T} {z : V → Σ j, (T j).Role}
  (tagRecord : J → Checked N K ε) {oldEdge : (Σ j, (T j).Stub) → (Σ j, (T j).Stub) → Prop}
  (hv : ∀ v, VertexTest T num slot z v)
  (he : ∀ e, PairTest (fun j => (tagRecord j).patchId) oldEdge (readEnd hv e false) (readEnd hv e true))
  [Fintype E] [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire] [Fintype (Copies (T := T) z)]
  (chosen : ∀ j, (T j).Role) (r : V)
  (rootCheck : ∀ v, recordMark (fun j => (tagRecord j).val) chosen (z v) ↔ v = r)
  (stub : ∀ j, (T j).Stub ≃ (tagRecord j).val.shape.Stub)
  (directed : ∀ j s, (stub j s).val.side = (T j).direction s)
  (oldCheck : ∀ a b, oldEdge a b → PatchRecord.stubTest (fun j => (tagRecord j).val) (tests N K ε)
    (recordedStub _ stub a) (recordedStub _ stub b))

include rootCheck directed oldCheck in
/-- The accepted smaller map determines an old map and the correspondence
between its canonical records and the advertised records on decoded tree copies. -/
def decodedChoices (conn : H.ConnectedFrom r) :
    DecodedChoices C (fun c : Copies (T := T) z => tagRecord c.1)
      (recordPairing hv he (fun j => (tagRecord j).val) stub) := by
  apply Classical.choice
  let Q := fun c : Copies (T := T) z => tagRecord c.1
  let P := recordPairing hv he (fun j => (tagRecord j).val) stub
  obtain ⟨old,hconn,pass,types⟩ := exists_passing_old_map hv he (fun j => (tagRecord j).val)
    chosen r rootCheck stub conn (tests N K ε) (fun c => (tagRecord c.1).property) directed oldCheck
  have orient (e : P.Wire) (b : Bool) : (P.ends (e,b)).2.val.side = b :=
    (directed _ _).trans (stub_direction hv he e b)
  have boundary (e : P.Wire) : (Q (P.ends (e,false)).1).patchId ≠ (Q (P.ends (e,true)).1).patchId :=
    (stub_tests hv he e).1
  exact ⟨⟨old,hconn,types,pass,C.recoverToRep Q P old hconn orient types pass boundary⟩⟩

end Decoder

end PortGraph.ReplacementTemplate

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementRecoveredIso
section
/-! # Comparing the recovered old decorated maps

The patch identifier is a field of the checked record. Thus matching the saved
record also matches its unique occurrence on the recovered representative.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace PortGraph.ReplacementChoices.System

universe u

variable {N K : ℕ} {ε : ℝ} (C : System N K ε) {M H : MapRep N}

theorem checked_patchId (j : C.Occ M) : (C.checked M j).patchId = j.val :=
  C.record_patch M j _

theorem checked_injective : Function.Injective (C.checked M) := by
  intro j k h
  apply Subtype.ext
  exact ((C.checked_patchId j).symm.trans (congrArg Checked.patchId h)).trans (C.checked_patchId k)

/-- Equality of the transported record-term pairs at every occurrence suffices
for equality of the entire transported choice assignment. -/
theorem choice_iso_of_sigma (Term : Checked N K ε → Type u) (f : M.map.Iso H.map)
    (a : (C.family Term).Label M) (b : (C.family Term).Label H)
    (same : ∀ j, (⟨C.checked H (C.occEquiv f j), b (C.occEquiv f j)⟩ : Σ Q, Term Q) =
      ⟨C.checked M j, a j⟩) :
    (C.family Term).IsIso ⟨M,a⟩ ⟨H,b⟩ := by
  refine ⟨f,funext fun k => ?_⟩
  obtain ⟨j,rfl⟩ := (C.occEquiv f).surjective k
  exact (Sigma.mk.inj_iff.mp ((C.family_move_sigma Term f a j).trans (same j).symm)).2.eq

namespace Recovered

variable {C} {J : Type} {R : J → Checked N K ε} {fV}
  (d : C.Recovered R M fV) (Term : Checked N K ε → Type u) (t : ∀ j, Term (R j))

/-- The decoded choices agree with a given old summand as soon as the bare
maps are isomorphic and every saved term matches its advertised occurrence. -/
theorem isIso_of_terms (f : M.map.Iso H.map) (a : (C.family Term).Label H)
    (occ : J → C.Occ H)
    (terms : ∀ j, (⟨C.checked H (occ j), a (occ j)⟩ : Σ Q, Term Q) = ⟨R j,t j⟩) :
    (C.family Term).IsIso ⟨M,d.choices Term t⟩ ⟨H,a⟩ := by
  apply C.choice_iso_of_sigma Term f
  intro k
  obtain ⟨j,rfl⟩ := d.occ.surjective k
  have he : C.occEquiv f (d.occ j) = occ j := C.checked_injective
    (((C.checked_iso f _).symm.trans (d.checked j)).trans (congrArg Sigma.fst (terms j)).symm)
  rw [he]
  exact (terms j).trans (d.choices_sigma Term t j).symm

/-- Two recovered representatives of the same old data define isomorphic
old choices whenever their numbered bare maps are isomorphic. -/
theorem isIso {gV} (d' : C.Recovered R H gV) (f : M.map.Iso H.map) :
    (C.family Term).IsIso ⟨M,d.choices Term t⟩ ⟨H,d'.choices Term t⟩ :=
  d.isIso_of_terms Term t f _ d'.occ (d'.choices_sigma Term t)

end Recovered
end PortGraph.ReplacementChoices.System

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementRecoveredPairing
section
/-! # Exterior wires of the recovered certified map -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.ReplacementChoices.System.Recovered

open PatchRecord
variable {N K : ℕ} {ε : ℝ} {J : Type} [Fintype J] {C : System N K ε}
  {R : J → Checked N K ε} (P : StubPairing (fun j => (R j).val.shape.Stub))
  (r : vertices (fun j => (R j).val)) (hc : (graph (fun j => (R j).val) P).ConnectedFrom r)
  {H : MapRep N} (f : (asMap (fun j => (R j).val) P r hc).Iso H.map)
  (d : C.Recovered R H f.vertex)

/-- The partition of the target presentation as used in the cut pairing. -/
abbrev partition (C : System N K ε) (H : MapRep N) :
    Partition (Fin H.vertexCount.val) (C.Occ H) K :=
  ⟨C.part H,C.block H,C.mem_block H,C.nonempty H,C.bounded H⟩

/-- The expansion's outside wires become exactly the cut wires in the finite
old representative, in the same orientation. -/
def exterior : P.Wire ≃ H.map.graph.CrossEdge (C.part H) :=
  (P.exteriorEquiv (pieces (fun j => (R j).val))).trans
    (Partition.cutEquiv (occurrencePartition (fun j => (R j).val)) (partition C H)
      _ _ f d.occ d.part)

private theorem castFields {A : Type} {R S : PatchRecord K A} (eq : R = S) (s : R.shape.Stub) :
    S.label (castStub eq s).val.1 = R.label s.val.1 ∧
    (castStub eq s).val.2.val = s.val.2.val := by subst S; exact ⟨rfl,rfl⟩

include f d in
/-- Read the transported saved stub on the global dart set of the old
representative. Its incident vertex name and local number agree with the
original assembled dart. -/
theorem stub_dart (j : J) (s : (R j).val.shape.Stub) :
    (partition C H).oldDart H.map (C.label H) (C.name H) (d.occ j)
        (castStub (congrArg Subtype.val (d.checked j).symm) s).val =
      (f.edge.prodCongr (Equiv.refl Bool)) (ambient (fun j => (R j).val) P j s.val) := by
  let u := castStub (congrArg Subtype.val (d.checked j).symm) s
  let v := (partition C H).vertexAt (C.name H) (d.occ j) u.val.1
  let q := ambient (fun j => (R j).val) P j s.val
  have h := castFields (congrArg Subtype.val (d.checked j).symm) s
  have hz : C.label H v = (R j).val.label s.val.1 := h.1
  have ho : v = f.vertex ⟨j,s.val.1⟩ := (C.name H).injective
    ((congrArg MapLabels.vertexName hz).trans (d.name ⟨j,s.val.1⟩))
  apply dart_ext H.map
  · exact (actual_owner H.map _ u.val).trans (ho.trans ((congrArg f.vertex
      (ambient_owner (fun j => (R j).val) P j s.val).symm).trans (f.incidence q.1 q.2)))
  · have hs : (asMap (fun j => (R j).val) P r hc).portNumber q.1 q.2 = s.val.2.val :=
      (asMap_portNumber (fun j => (R j).val) P r hc _ _).trans (congrArg (fun w => w.2.val)
        ((namedDarts (fun j => (R j).val) P).apply_symm_apply ⟨⟨j,s.val.1⟩,s.val.2⟩))
    exact (actual_slot H.map _ u.val).trans (h.2.trans (hs.symm.trans (f.number q.1 q.2)))

/-- The actual compiler pairing of the recovered certified representative,
at both ends of each cut wire. -/
theorem pairing (e : P.Wire) (b : Bool) :
    Equiv.sigmaCongr d.occ (fun j => castStub (congrArg Subtype.val (d.checked j).symm))
        (P.ends (e,b)) =
      ((partition C H).pairing H.map (C.label H) (C.name H)).ends (exterior P r hc f d e,b) := by
  apply ((partition C H).cutDarts H.map (C.label H) (C.name H)).eq_symm_apply.mpr
  let a := P.ends (e,b)
  let u := castStub (congrArg Subtype.val (d.checked a.1).symm) a.2
  have hd := stub_dart P r hc f d a.1 a.2
  have hs := ambient_stub (fun j => (R j).val) P a.1 a.2
  change ambient (fun j => (R j).val) P a.1 a.2.val = (Sum.inl (P.ends.symm a).1,(P.ends.symm a).2) at hs
  rw [show P.ends.symm a = (e,b) from P.ends.symm_apply_apply _] at hs
  have h := ((partition C H).cutDarts_read H.map (C.label H) (C.name H) (d.occ a.1) u).trans
    (hd.trans (congrArg (f.edge.prodCongr (Equiv.refl Bool)) hs))
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun q : Fin H.edgeCount.val × Bool => q.2) h)

end PortGraph.ReplacementChoices.System.Recovered

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementChoiceTag
section
/-! # Forward occurrence tags and their boundary pairing -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph

namespace ReplacementChoices.System

variable {N K : ℕ} {ε : ℝ} (C : System N K ε) (Term : Checked N K ε → Type)
  {H : MapRep N} (t : (C.family Term).Label H)

/-- A concrete forward tag is the checked record and its chosen term index.
The identifier in every full old label distinguishes occurrences. -/
def choiceTag : C.Occ H ↪ Σ R, Term R where
  toFun j := ⟨C.checked H j,t j⟩
  inj' := by
    intro i j h
    apply Subtype.ext
    exact ((C.record_patch H i _).symm.trans (congrArg (fun a : Σ Q, Term Q => a.1.patchId) h)).trans
      (C.record_patch H j _)

variable (T : (Σ R, Term R) → ReplacementTemplate.{0,0,0})
  (stub : ∀ j, (T j).Stub ≃ j.1.val.shape.Stub)

/-- The concrete old pairing on the template stubs. Only the per-template
stub equivalence is applied; the wire set and its direction remain literal. -/
def choicePairing : StubPairing (fun j => (T (C.choiceTag Term t j)).Stub) :=
  (C.pairing H).renameStubs (fun j => (stub (C.choiceTag Term t j)).symm)

end ReplacementChoices.System

end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementLeftRoundTrip
section
/-! # Decoding a forward replacement recovers the chosen old summand

The forward occurrence and exterior-wire bijections identify the re-expanded
old record assembly with the one extracted from the original map. Each
recovered record carries the same term index as its original occurrence.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.ReplacementChoices.System

open ReplacementTemplate

variable {N K : ℕ} {ε : ℝ} (C : System N K ε) {M : MapRep N}
  (Term : Checked N K ε → Type) (choice : (C.family Term).Label M)
  (T : (Σ R, Term R) → ReplacementTemplate.{0,0,0})
  [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire]
  (stub : ∀ j, (T j).Stub ≃ j.1.val.shape.Stub) (slot : ReplacementTemplate.Numbering T)

local notation "tag" => C.choiceTag Term choice
local notation "newPair" => C.choicePairing Term choice T stub
local notation "roles" => Forward.label (T := T) tag
local notation "copies" => Copies (T := T) roles

variable (orient : ∀ (e : (C.choicePairing Term choice T stub).Wire) (b : Bool),
  (T (C.choiceTag Term choice ((C.choicePairing Term choice T stub).ends (e,b)).1)).direction ((C.choicePairing Term choice T stub).ends (e,b)).2 = b)
  (old : (Σ j, (T j).Stub) → (Σ j, (T j).Stub) → Prop)
  (old_pass : ∀ e : (C.choicePairing Term choice T stub).Wire,
    old (Forward.liftTag (C.choiceTag Term choice) _ ((C.choicePairing Term choice T stub).ends (e,false))) (Forward.liftTag (C.choiceTag Term choice) _ ((C.choicePairing Term choice T stub).ends (e,true))))

theorem distinct_choiceTag :
    Function.Injective ((fun j : Σ R, Term R => j.1.patchId) ∘ tag) := by
  intro j k h
  exact Subtype.ext (((C.checked_patchId j).symm.trans h).trans (C.checked_patchId k))

local notation "validV" => Forward.vertexTests tag newPair slot orient
local notation "validE" => Forward.edgeTests tag newPair slot orient (Checked.patchId ∘ Sigma.fst) old
  (distinct_choiceTag C Term choice) old_pass
abbrev forwardDecodedPair := recordPairing validV validE (fun j => Subtype.val (Sigma.fst j)) stub

local notation "decodedPair" => forwardDecodedPair C Term choice T stub slot orient old old_pass

/-- The actual boundary pairing of the old expansion agrees with that of the
original certified map, including the two conversions through the template stubs. -/
def forwardOldReindex :
    PatchRecord.Reindexing (C.record M) (fun c : copies => c.1.1.val) (C.pairing M) decodedPair where
  occ := Forward.occurrences tag
  saved _ := rfl
  wire := Forward.exterior tag newPair slot orient
  ends e b := by
    let convertEnds := Equiv.sigmaCongrRight (fun c : copies => stub c.1)
    have h := Forward.ends_roundTrip tag newPair slot orient (Checked.patchId ∘ Sigma.fst) old
      (distinct_choiceTag C Term choice) old_pass e b
    refine Eq.trans ?_ (congrArg convertEnds h).symm
    let s := (C.pairing M).ends (e,b)
    change (⟨Forward.occurrences tag s.1,s.2⟩ : Σ c : copies, c.1.1.val.shape.Stub) =
      ⟨Forward.occurrences tag s.1,stub (tag s.1) ((stub (tag s.1)).symm s.2)⟩
    exact congrArg (Sigma.mk (Forward.occurrences (T := T) tag s.1)) ((stub (tag s.1)).apply_symm_apply s.2).symm

variable [Fintype (Copies (T := T) (Forward.label (T := T) (C.choiceTag Term choice)))]

/-- Decoding the forward role assignment gives the original decorated old
map up to rooted numbered isomorphism, with the same term at every occurrence. -/
theorem forward_left_roundTrip
    (d : DecodedChoices C (fun c : copies => c.1.1) decodedPair) :
    (C.family Term).IsIso (d.decorated Term (fun c => c.1.2)) ⟨M,choice⟩ := by
  let : DecidableEq (C.Occ M) := Classical.decEq _
  let : DecidableEq copies := Classical.decEq _
  let a := C.forwardOldReindex Term choice T stub slot orient old old_pass
  let p := C.partition M
  let glue := p.oldIso M.map (C.label M) (C.name M)
  let r := p.root M.map (C.label M) (C.name M)
  let conn := p.connected M.map (C.label M) (C.name M)
  have types (v : PatchRecord.vertices (C.record M)) :
      (PatchRecord.asMap (C.record M) (C.pairing M) r conn).typeAt v = (C.record M v.1).shape.typeAt v.2 :=
    UniformDecorations.typeAt_iso glue v
  let root := a.root_of_types r d.root conn d.connected types d.types
  let assembled := a.iso r d.root conn d.connected root
  let expMap := PatchRecord.asMap (fun c : copies => c.1.1.val) decodedPair d.root d.connected
  let hm := C.member expMap _ d.pass
  let f := ((expMap.toRepIso hm.1 hm.2).symm.trans assembled.symm).trans glue
  apply d.recovered.isIso_of_terms Term (fun c => c.1.2) f choice
    (Forward.occurrences (T := T) tag).symm
  intro c
  obtain ⟨j,rfl⟩ := (Forward.occurrences (T := T) tag).surjective c
  rfl

include orient old_pass in
/-- The same round trip for any presentation of the forward slot numbering
and any witnesses of its local checks. -/
theorem forward_left_roundTrip_of_slots
    (num : (Forward.graph tag newPair).FourPortNumbering)
    (hnum : num = Forward.numbering tag newPair slot)
    (hv : ∀ v, VertexTest T num slot roles v)
    (he : ∀ e, PairTest (Checked.patchId ∘ Sigma.fst) old (readEnd hv e false) (readEnd hv e true))
    (d : DecodedChoices C (fun c : copies => c.1.1)
      (recordPairing hv he (fun j => Subtype.val (Sigma.fst j)) stub)) :
    (C.family Term).IsIso (d.decorated Term (fun c => c.1.2)) ⟨M,choice⟩ := by
  subst num
  exact C.forward_left_roundTrip Term choice T stub slot orient old old_pass d

end PortGraph.ReplacementChoices.System

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementDecoderIso
section
/-! # Transporting the decoder along an isomorphism of passing smaller maps

A role and its port number determine the named end at every dart. Hence an
isomorphism of the smaller decorated maps identifies the exterior edges.
The old verifier makes the saved record on each copy unique. Consequently
the named paired stubs match, and gluing the recovered records gives
isomorphic old maps with the same term choices.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.ReplacementTemplate

open ReplacementChoices
universe u
variable {J V E W D : Type} {T : J → ReplacementTemplate.{0,0,0}}
  {G : PortGraph V E} {G' : PortGraph W D} {num : G.FourPortNumbering} {num' : G'.FourPortNumbering}
  {z : V → RoleLabel T} {z' : W → RoleLabel T}

/-- Coordinate change of the numbered smaller graphs carrying their role labels. -/
structure DecoderIso (num : G.FourPortNumbering) (num' : G'.FourPortNumbering)
    (z : V → RoleLabel T) (z' : W → RoleLabel T) where
  vertex : V ≃ W
  edge : E ≃ D
  incidence : ∀ e b, vertex (G.vertex e b) = G'.vertex (edge e) b
  slot : ∀ e b, num _ ⟨(e,b),rfl⟩ = num' _ ⟨(edge e,b),rfl⟩
  role : ∀ v, z v = z' (vertex v)

namespace DecoderIso

def ofIso [Fintype V] [Fintype E] [DecidableEq V] [Fintype W] [Fintype D] [DecidableEq W]
    {H : RootedMap V E} {H' : RootedMap W D} (f : H.Iso H') (same : ∀ v, z v = z' (f.vertex v)) :
    DecoderIso (actualSlots H) (actualSlots H') z z' :=
  ⟨f.vertex,f.edge,f.incidence,fun e b => Fin.ext (f.number e b),same⟩

variable (F : DecoderIso num num' z z') {slots : Numbering T}
  (hv : ∀ v, VertexTest T num slots z v) (hv' : ∀ v, VertexTest T num' slots z' v)

private theorem namedEnd_ext {a b : End T} (h : owner T a = owner T b)
    (hn : endNumber slots a = endNumber slots b) : a = b := by
  have eqnum {w : RoleLabel T} (p : End T) (hp : owner T p = w) :
      slots w ⟨p,hp⟩ = endNumber slots p := by subst w; rfl
  exact congrArg Subtype.val ((slots _).injective ((eqnum a h).trans hn))

theorem readEnd_eq (e : E) (b : Bool) : readEnd hv e b = readEnd hv' (F.edge e) b := by
  apply namedEnd_ext
    ((owner_readEnd hv e b).trans (((F.role _).trans (congrArg z' (F.incidence e b))).trans
      (owner_readEnd hv' _ b).symm))
  exact (number_readEnd hv e b).trans ((F.slot e b).trans (number_readEnd hv' _ b).symm)

def exterior : OutsideEdge hv ≃ OutsideEdge hv' :=
  F.edge.subtypeEquiv (fun e => by simp only [← F.readEnd_eq hv hv' e false])

/-- Root-role vertices give the occurrence equivalence independently of the
particular proofs that the tests pass. -/
def copies : Copies z ≃ Copies z' :=
  Equiv.sigmaCongrRight fun j => F.vertex.subtypeEquiv (fun v => by rw [F.role v])

variable {N K : ℕ} {ε : ℝ} {C : System N K ε} {R : J → Checked N K ε}
  {old : (Σ j, (T j).Stub) → (Σ j, (T j).Stub) → Prop}
  (he : ∀ e, PairTest (fun j => (R j).patchId) old (readEnd hv e false) (readEnd hv e true))
  (he' : ∀ e, PairTest (fun j => (R j).patchId) old (readEnd hv' e false) (readEnd hv' e true))
  [Fintype E] [Fintype D] [Fintype (Copies z)] [Fintype (Copies z')]
  (stub : ∀ j, (T j).Stub ≃ (R j).val.shape.Stub)


/-- On a decoded old map, two occurrences cannot advertise the same tag. -/
def copyTag (d : DecodedChoices C (fun c : Copies z' => R c.1) (recordPairing hv' he' (Subtype.val ∘ R) stub)) : Copies z' ↪ J :=
  ⟨Sigma.fst, fun {a b} h => d.recovered.occ.injective (C.checked_injective
    (((d.recovered.checked a).trans (congrArg R h)).trans (d.recovered.checked b).symm))⟩

variable (d' : DecodedChoices C (fun c : Copies z' => R c.1) (recordPairing hv' he' (Subtype.val ∘ R) stub))

/-- The boundary matching of the two actual old expansions is carried to the
same paired recorded stubs by the bijection of exterior edges. -/
def reindex : PatchRecord.Reindexing (fun c : Copies z => (R c.1).val)
    (fun c : Copies z' => (R c.1).val) (recordPairing hv he (Subtype.val ∘ R) stub) (recordPairing hv' he' (Subtype.val ∘ R) stub) where
  occ := F.copies
  saved _ := rfl
  wire := F.exterior hv hv'
  ends e b := by
    let tag := copyTag hv' he' stub d'
    apply (Forward.liftTag tag (fun j => (R j).val.shape.Stub)).injective
    let fam (s : Σ j, (T j).Stub) : Σ j, (R j).val.shape.Stub := ⟨s.1,stub s.1 s.2⟩
    have h := (readEnd_stub hv he e b).symm.trans ((F.readEnd_eq hv hv' e.val b).trans
      (readEnd_stub hv' he' (F.exterior hv hv' e) b))
    exact congrArg fam (Sum.inr.inj h)

variable (d : DecodedChoices C (fun c : Copies z => R c.1) (recordPairing hv he (Subtype.val ∘ R) stub))

local instance (priority := high) {X : Type} {y : X → RoleLabel T} : DecidableEq (Copies y) := Classical.decEq _

def oldIso : d.toRep.map.Iso d'.toRep.map :=
  let q := F.reindex hv hv' he he' stub d'
  let m := PatchRecord.asMap _ _ d.root d.connected
  let m' := PatchRecord.asMap _ _ d'.root d'.connected
  let mem := C.member m _ d.pass
  let mem' := C.member m' _ d'.pass
  ((m.toRepIso mem.1 mem.2).symm.trans (q.iso _ _ _ _ (q.root_of_types _ _ _ _ d.types d'.types))).trans
    (m'.toRepIso mem'.1 mem'.2)

include F in
/-- The reverse construction respects isomorphism of smaller decorated maps,
including changes of presentation to finite integer names. -/
theorem decorated_iso (Term : Checked N K ε → Type u) (t : ∀ j, Term (R j)) :
    (C.family Term).IsIso (d.decorated Term (fun c => t c.1)) (d'.decorated Term (fun c => t c.1)) :=
  d.recovered.isIso_of_terms Term _ (F.oldIso hv hv' he he' stub d' d) _
    (fun c => d'.recovered.occ (F.copies c)) (fun c => d'.decorated_sigma Term (fun k => t k.1) (F.copies c))

end DecoderIso
end PortGraph.ReplacementTemplate

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementChosenPairing
section
/-! # The recovered list positions and their forward boundary pairing -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph

namespace ReplacementTemplate.DecodedChoices

open ReplacementChoices
variable {N K : ℕ} {ε : ℝ} {C : System N K ε} (Term : Checked N K ε → Type)
section Expanded
variable {O : Type} [Fintype O] {R : O → Checked N K ε}
  {P : StubPairing (fun j => (R j).val.shape.Stub)} (d : DecodedChoices C R P)

abbrev originalIso :=
  let M := PatchRecord.asMap (Subtype.val ∘ R) P d.root d.connected
  let hm := C.member M _ d.pass
  M.toRepIso hm.1 hm.2

def cutWires : P.Wire ≃ (C.pairing d.toRep).Wire :=
  d.recovered.exterior P d.root d.connected d.originalIso

theorem cutEnds (e : P.Wire) (b : Bool) :
    Equiv.sigmaCongr d.recovered.occ (fun j => PatchRecord.castStub (congrArg Subtype.val (d.recovered.checked j).symm))
        (P.ends (e,b)) = (C.pairing d.toRep).ends (d.cutWires e,b) :=
  d.recovered.pairing P d.root d.connected d.originalIso e b

end Expanded

abbrev TermTag := Σ Q, Term Q
variable {T : TermTag Term → ReplacementTemplate.{0,0,0}}
  {V E I : Type} [Fintype V] [Fintype E] [DecidableEq V] {H : RootedMap V E}
  {slot : Numbering T} {z : V → RoleLabel T} {patchId : TermTag Term → I}
  {oldEdge : (Σ j, (T j).Stub) → (Σ j, (T j).Stub) → Prop}
  (hv : ∀ v, VertexTest T (actualSlots H) slot z v)
  (he : ∀ e, PairTest patchId oldEdge (readEnd hv e false) (readEnd hv e true))
  [Fintype (Copies (T := T) z)]
  (stub : ∀ j, (T j).Stub ≃ j.1.val.shape.Stub)

abbrev checkedRecords (c : Copies (T := T) z) := c.1.1
abbrev rawRecord (a : TermTag Term) := a.1.val
abbrev oldPair := recordPairing hv he (rawRecord Term) stub

variable (d : DecodedChoices C (checkedRecords (T := T) (z := z)) (oldPair Term hv he stub))

/-- The term decoration recovered at the representative. -/
abbrev savedChoice := (d.decorated Term (fun c => c.1.2)).2

/-- The complete checked record and actual term index at each recovered
occurrence equal the smaller graph's original tag. -/
theorem savedTag (c : Copies (T := T) z) :
    c.1 = (C.choiceTag Term (savedChoice Term hv he stub d)) (d.recovered.occ c) :=
  (d.decorated_sigma Term (fun i => i.1.2) c).symm

/-- Re-index surviving cuts by the actual old representative's wires. -/
def savedExterior : OutsideEdge hv ≃
    (C.choicePairing Term (savedChoice Term hv he stub d) T stub).Wire :=
  d.cutWires

private theorem cast_end {a b : TermTag Term} (h : a = b) (hR : a.1.val = b.1.val)
    (s : (T a).Stub) :
    atTag (fun j => (T j).Stub) h s = (stub b).symm (PatchRecord.castStub hR (stub a s)) := by
  subst b
  exact ((stub a).symm_apply_apply s).symm

/-- The concrete forward pairing on the re-extracted old representative
satisfies the boundary agreement needed for the smaller-map round trip. -/
theorem savedPaired : Paired hv he (C.choiceTag Term (savedChoice Term hv he stub d))
    (C.choicePairing Term (savedChoice Term hv he stub d) T stub) d.recovered.occ
    (savedTag Term hv he stub d) (savedExterior Term hv he stub d) := by
  intro e b
  let a := endsEquiv hv he (e,b)
  let tag := C.choiceTag Term (savedChoice Term hv he stub d)
  let convertEnds := Equiv.sigmaCongrRight (fun j => (stub (tag j)).symm)
  have h := d.cutEnds e b
  refine Eq.trans ?_ (congrArg convertEnds h)
  change (⟨d.recovered.occ a.1,_⟩ : Σ i, (T (tag i)).Stub) = ⟨d.recovered.occ a.1,_⟩
  exact congrArg (Sigma.mk _) (cast_end Term stub (savedTag Term hv he stub d a.1) _ a.2)

end ReplacementTemplate.DecodedChoices
end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementRightRoundTrip
section
/-! # The reverse-then-forward round trip on the smaller map

The ambient map is decoded at its actual vertex and edge names. Replacing the
recovered old representative uses its canonical labelled patches, its actual
cut wires, and its saved term indices. The resulting equivalence preserves
the root, every port number, and the full decoration.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.ReplacementTemplate

namespace DecodedChoices
open ReplacementChoices

variable {N K : ℕ} {ε : ℝ} {C : System N K ε} (Term : Checked N K ε → Type)
  {T : TermTag Term → ReplacementTemplate.{0,0,0}}
  [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire] [∀ j, Fintype (T j).Stub]
  {V E I : Type} [Fintype V] [Fintype E] [DecidableEq V] {H : RootedMap V E}
  {z : V → RoleLabel T} {patchId : TermTag Term → I}
  {oldEdge : (Σ j, (T j).Stub) → (Σ j, (T j).Stub) → Prop}
  (num3 : Forward.PortOrder T) (degree : ∀ j v, Fintype.card (LocalPort (T j) v) ≤ 3)
  (hv : ∀ v, VertexTest T (actualSlots H) (Forward.slotOfOrders num3 degree) z v)
  (he : ∀ e, PairTest patchId oldEdge (readEnd hv e false) (readEnd hv e true))
  [Fintype (Copies (T := T) z)]
  (stub : ∀ j, (T j).Stub ≃ j.1.val.shape.Stub)
  (d : DecodedChoices C (fun c : Copies (T := T) z => c.1.1)
    (recordPairing hv he (fun a => a.1.val) stub))

local instance (priority := high) : DecidableEq (C.Occ (d.decorated Term (fun c => c.1.2)).1) := Classical.decEq _

variable (root : StubPairing.Vertex (Forward.pieces (T := T) (C.choiceTag Term (savedChoice Term hv he stub d))))
  (reach : ((C.choicePairing Term (savedChoice Term hv he stub d) T stub)).occurrenceGraph.ConnectedFrom root.1) (mark : RoleLabel T → Prop)
  (markSrc : ∀ v, mark (z v) ↔ v = H.root) (markFwd : ∀ v, mark (Forward.label (C.choiceTag Term (savedChoice Term hv he stub d)) v) ↔ v = root)

/-- Reverse decoding and forward replacement on the canonical old
representative return a rooted map isomorphic to the actual smaller input. -/
def rightIso : H.Iso (Forward.asMap (C.choiceTag Term (savedChoice Term hv he stub d)) (C.choicePairing Term (savedChoice Term hv he stub d) T stub) num3 degree root reach) :=
  smallIso hv he (C.choiceTag Term (savedChoice Term hv he stub d)) (C.choicePairing Term (savedChoice Term hv he stub d) T stub) d.recovered.occ (savedTag Term hv he stub d)
    (savedExterior Term hv he stub d) (savedPaired Term hv he stub d) _
    rfl mark markSrc markFwd (Forward.asMap_portNumber (C.choiceTag Term (savedChoice Term hv he stub d)) (C.choicePairing Term (savedChoice Term hv he stub d) T stub) num3 degree root reach)

/-- The isomorphism preserves even the term index at each role. Distinct
indices giving equal tensors are still separately labelled summands. -/
theorem rightIso_label (v : V) :
    Forward.label (C.choiceTag Term (savedChoice Term hv he stub d)) ((rightIso Term num3 degree hv he stub d root reach mark markSrc markFwd).vertex v) = z v :=
  smallLabel hv he (C.choiceTag Term (savedChoice Term hv he stub d)) (C.choicePairing Term (savedChoice Term hv he stub d) T stub) d.recovered.occ (savedTag Term hv he stub d)
    (savedExterior Term hv he stub d) (savedPaired Term hv he stub d) v

end DecodedChoices

namespace LocalRules

open UniformDecorations
variable {J I : Type} {T : J → ReplacementTemplate.{0,0,0}} (R : LocalRules (I := I) T)
  {s h : ℕ} (code : RoleLabel T ↪ Bits h) {A : Type} [CommSemiring A]
  (value : (a : RoleLabel T) → (RolePort T a → Bits s) → A)
  {N : ℕ} {X Y : (R.acceptedFamily code value N).Rep}

/-- A rooted map isomorphism preserving each role gives equality of the
accepted decorated summands. -/
theorem class_eq_of_roles (f : X.1.map.Iso Y.1.map) (labels : ∀ v, Y.2.val (f.vertex v) = X.2.val v) :
    (R.acceptedFamily code value N).classOf X = (R.acceptedFamily code value N).classOf Y := by
  apply Quotient.sound
  refine ⟨f,Subtype.ext (funext fun v => ?_)⟩
  exact ((labels (f.vertex.symm v)).symm.trans (congrArg Y.2.val (f.vertex.apply_symm_apply v)))

/-- Normalize a returned role-labelled map to its integer presentation.
An isomorphism back to the initial representative also respects its
transported role decoration. -/
theorem acceptedRep_isIso {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : RootedMap V E) (cap : Fintype.card V ≤ N) (hs : M.Spherical)
    (z : V → RoleLabel T) (ok : R.Accepts M z) (q : (R.acceptedFamily code value N).Rep)
    (f : q.1.map.Iso M) (roles : ∀ v, z (f.vertex v) = q.2.val v) :
    (R.acceptedFamily code value N).IsIso (R.acceptedRep code value M cap hs z ok) q := by
  let g := M.toRepIso cap hs
  refine ⟨(f.trans g).symm,Subtype.ext ?_⟩
  funext v
  change (R.acceptedRep code value M cap hs z ok).2.val (g.vertex (f.vertex v)) = q.2.val v
  exact (R.acceptedRep_role code value M cap hs z ok (f.vertex v)).trans (roles v)

end LocalRules
end PortGraph.ReplacementTemplate

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementChoicePairingIso
section
/-! # Naturality of the cut pairing of checked old records -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace PortGraph.ReplacementChoices.System

open PatchRecord ReplacementTemplate

variable {N K : ℕ} {ε : ℝ} (C : System N K ε) {M H : MapRep N} (f : M.map.Iso H.map)

/-- The original map isomorphism restricts to a bijection of the cut wires. -/
def crossEdgeEquiv : (C.pairing M).Wire ≃ (C.pairing H).Wire :=
  Partition.cutEquiv (C.partition M) (C.partition H) M.map H.map f (C.occEquiv f)
    (fun v => (C.part_iso f v).symm)

/-- Both ends of each cut edge are the same numbered stubs of the same
checked records after the change of presentation. -/
theorem pairing_iso (e : (C.pairing M).Wire) (b : Bool) :
    Equiv.sigmaCongr (C.occEquiv f)
      (fun j => atTag (fun r : Checked N K ε => r.val.shape.Stub) (C.checked_iso f j))
      ((C.pairing M).ends (e,b)) = (C.pairing H).ends (C.crossEdgeEquiv f e,b) :=
  Partition.pairing_iso (C.partition M) (C.partition H) M.map H.map f (C.occEquiv f)
    (fun v => (C.part_iso f v).symm) (C.label M) (C.label H) (C.name M) (C.name H)
    MapLabels.vertexName (fun _ => rfl) (fun v => (C.label_iso f v).symm) (C.record_iso f) e b

end PortGraph.ReplacementChoices.System

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementChoiceWeights
section
/-! # Summing the actual term indices chosen on each old map -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace PortGraph.ReplacementChoices.System

open scoped BigOperators Classical
open UniformDecorations PatchRecord

variable {N K : ℕ} {ε : ℝ} (C : System N K ε) (M : MapRep N)

variable {w : ℕ} {B : Type} [CommSemiring B]
    (Term : Checked N K ε → Type) (val : (R : Checked N K ε) → Term R → (R.val.shape.Stub → Bits w) → B)

variable [∀ R, Fintype (Term R)] (U : Tables B w)
    (localSum : ∀ (R : Checked N K ε) x, R.val.shape.oldValue U x = ∑ t, val R t x)

private theorem univ_congr {X : Type*} (i j : Fintype X) : @Finset.univ X i = @Finset.univ X j :=
  congrArg (fun k => @Finset.univ X k) (Subsingleton.elim i j)

include localSum in
/-- Multilinearity expands the entire old map into its actual choices of
one term on each canonical patch. -/
theorem eval_eq_sum_choices :
    eval M.map U = ∑ t : (C.family Term).Label M, C.choiceValue M Term val t := by
  let atStub (x : (C.pairing M).Wire → Bits w) (j : C.Occ M) (s : (C.record M j).shape.Stub) :=
    x (((C.pairing M).ends.symm ⟨j,s⟩).1)
  have factor : eval M.map U = ∑ x : (C.pairing M).Wire → Bits w,
      ∏ j, (C.record M j).shape.oldValue U (atStub x j) := by
    refine ((C.partition M).eval_eq_sum_records M.map (C.label M) (C.name M) U).trans ?_
    apply Finset.sum_congr (univ_congr _ _)
    intro x _
    rfl
  rw [factor]
  unfold choiceValue
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  refine Eq.trans ?_ (Fintype.prod_sum (fun j t => val (C.checked M j) t (atStub x j)))
  exact Finset.prod_congr rfl (fun j _ => localSum (C.checked M j) _)

include localSum in
/-- The old map-sum is indexed by a rooted isomorphism class and one actual
catalogue index on each of its certified occurrences. -/
theorem Z_eq_sum_choices :
    Z N w U = ∑ q : (C.family Term).Choices, C.choiceValue q.1.out Term val q.2 := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro m _
  rw [classEval_out]
  exact C.eval_eq_sum_choices m.out Term val U localSum

end PortGraph.ReplacementChoices.System

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.CheckedRoleHeader
section
/-! # Encoding roles from the checked record catalogue -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace PortGraph.ReplacementChoices

open UniformDecorations ReplacementTemplate
open scoped Classical

/-- A fixed exponent bounds all old record shapes and the full certificates
on their vertices. It depends only on the maximum patch size. -/
def recordExponent (K : ℕ) := Nat.clog 2 (Fintype.card (PatchShape K)) +
    80 * 5^(2*K+2) * K

theorem card_checked_le {n : ℕ} (hn : 0 < n) (K : ℕ) (ε : ℝ) :
    Fintype.card (Checked n K ε) ≤ (2*n)^recordExponent K :=
  (Fintype.card_subtype_le _).trans (PatchRecord.full_card_le hn K)

/-- The same header alphabet accommodates every checked record, list entry,
and numbered tree vertex in a round, with one copy of the width `w`. -/
theorem checked_role_card {n K w c b : ℕ} {ε : ℝ} (hn : 0 < n) (L : Checked n K ε → ℕ)
    (hL : ∀ r, L r ≤ 2^(w+c)) (T : ((r : Checked n K ε) × Fin (L r)) → ReplacementTemplate.{0,0,0})
    [∀ j, Fintype (T j).Role] (hroles : ∀ j, Fintype.card (T j).Role ≤ b) :
    Fintype.card (RoleLabel T) ≤ 2^(w + (recordExponent K+c+b)*Nat.clog 2 (2*n)) :=
  card_replacement_roles hn (card_checked_le hn K ε) L hL _ hroles

end PortGraph.ReplacementChoices

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementCircuit
section
/-! # One arithmetic circuit for every output of a replacement round -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace PortGraph.ReplacementChoices

open UniformDecorations ReplacementTemplate PlanarPatch Arithmetic.RecursiveBlock MvPolynomial
open scoped Classical

/-- A uniform positive cutoff exists, also for the one-patch case where the
only compressed vertex is an isolated root. -/
theorem exists_positive_systems (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, 0 < K ∧ ∀ n : ℕ, 0 < n → System n K ε := by
  obtain ⟨K, h⟩ := exists_systems ε hε
  let M := GridPin.rooted 0 0
  have hsize : Fintype.card (GridPin.Vertex 1 1) ≤ 5 := by rw [GridPin.vertex_count]
  obtain ⟨z, hz, _⟩ := (h 5 (by decide)).unique M hsize (GridPin.spherical 0 0)
  have hbound := ((h 5 (by decide)).partition_checks M z hz).2.1 M.root
  have hm : M.root ∈ RootedMap.patchFiber (fun x => MapLabels.patchName (z x)) M.root := by
    simp [RootedMap.patchFiber]
  exact ⟨K, (Finset.card_pos.mpr ⟨_,hm⟩).trans_le hbound.2, h⟩

/-- The constants used in the one-round gate/width bound depend only on
the patch cutoff, the straightening list overhead, the number of roles per
term, and the exponent bounding local table expressions. -/
def roundConstant (K c b B : ℕ) :=
  let A := recordExponent K+c+b
  49 + 4*(2*A+16) + A + B

/-- Compile the reconstructed map's local formulas once. The identity in
the hypothesis is the weighted sum over accepted decorated map classes.
It is converted into an exact polynomial identity after substituting the
compiled registers into the next universal polynomial. -/
theorem circuit_of_role_classes {F : Type*} [Field F] {K a n w c b B : ℕ} {ε : ℝ}
    (hn : 0 < n) (hw : 0 < w)
    (L : Checked n K ε → ℕ) (hL : ∀ r, L r ≤ 2^(w+c))
    (T : ((r : Checked n K ε) × Fin (L r)) → ReplacementTemplate.{0,0,0})
    [∀ j, Fintype (T j).Role] (hr : ∀ j, Fintype.card (T j).Role ≤ b)
    (R : LocalRules (I := ℕ) T)
    (value : (v : RoleLabel T) → (RolePort T v → Bits (8*w)) → MvPolynomial (Address w) F)
    (hform : ∀ v x, HasFormula (2^(B*(w+1))) (value v x))
    (identity : let code := roleCode T (checked_role_card hn L hL T hr)
      Zpoly n w = ∑ x : (R.acceptedFamily code value (max 1 (n/a))).Class,
        R.acceptedWeight code value x) :
    ∃ w' : ℕ, 0 < w' ∧ w' ≤ 10*w + roundConstant K c b B * Nat.clog 2 (2*n) ∧
      ∃ p : Family F (Address w) (Address w'), p.cost ≤ 2^(roundConstant K c b B*(w + Nat.clog 2 (2*n))) ∧
        Zpoly n w = bind₁ (familyPolynomial p) (Zpoly (max 1 (n/a)) w') := by
  let A := recordExponent K + c + b
  let code := roleCode T (checked_role_card hn L hL T hr)
  have heq := R.Z_eq_role_classes code value (max 1 (n/a))
  exact build_compression_round (A := A) (B := B) hn hw (R.spec code value) le_rfl le_rfl
    (R.tensor_hasFormula code (Nat.one_le_pow _ _ (by decide)) value hform) (identity.trans heq.symm)

end PortGraph.ReplacementChoices

end

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0352
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.RecordReplacementList
section
/-! # The record-indexed list of planar replacements

The canonical spanning-tree contour determines all boundary indices. The
symbolic patch program uses one variable per old vertex table entry. Renaming
these variables to the addresses of the shared tables preserves formula weight.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

namespace PortGraph.PatchShape

open PlanarPatch Arithmetic UniformDecorations MvPolynomial

private theorem hasFormula_relabel {F I J : Type*} [Field F] (f : I → J) {C : ℕ}
    {p : MvPolynomial I F} (hp : HasFormula C p) :
    HasFormula C (eval₂Hom MvPolynomial.C (fun i => X (f i)) p) := by
  obtain ⟨e,rfl,hc⟩ := hp
  have go (t : Expression F I) : ∃ t' : Expression F J, expressionPolynomial t' =
      eval₂Hom MvPolynomial.C (fun i => X (f i)) (expressionPolynomial t) ∧ t'.cost = t.cost := by
    induction t with
    | constant c => exact ⟨.constant c, by simp only [expressionPolynomial, eval₂Hom_C],rfl⟩
    | input i => exact ⟨.input (f i), by simp only [expressionPolynomial, eval₂Hom_X'],rfl⟩
    | add l r il ir =>
      obtain ⟨a,ha,ca⟩ := il
      obtain ⟨b,hb,cb⟩ := ir
      exact ⟨.add a b, by simp only [expressionPolynomial, map_add, ha, hb],
        by simp [Expression.cost, ca, cb]⟩
    | sub l r il ir =>
      obtain ⟨a,ha,ca⟩ := il
      obtain ⟨b,hb,cb⟩ := ir
      exact ⟨.sub a b, by simp only [expressionPolynomial, map_sub, ha, hb],
        by simp [Expression.cost, ca, cb]⟩
    | mul l r il ir =>
      obtain ⟨a,ha,ca⟩ := il
      obtain ⟨b,hb,cb⟩ := ir
      exact ⟨.mul a b, by simp only [expressionPolynomial, map_mul, ha, hb],
        by simp [Expression.cost, ca, cb]⟩
  obtain ⟨u,hu,hcost⟩ := go e
  exact ⟨u,hu, hcost ▸ hc⟩

private theorem tree_formula_map {F I J V : Type*} [Field F] {d : V → ℕ}
    (f : I → J) {q C : ℕ} (t : TrivalentTree (MvPolynomial I F) d q) (hf : t.FormulaBound C) :
    (t.map (eval₂Hom MvPolynomial.C (fun i => X (f i)))).FormulaBound C := by
  induction t with
  | port => exact fun e => nomatch e
  | branch B l r hl hr =>
    rintro (⟨i,a,b⟩ | (e | e))
    · exact hasFormula_relabel f (hf (.inl (i,a,b)))
    · exact hl (fun e => hf (.inr (.inl e))) e
    · exact hr (fun e => hf (.inr (.inr e))) e

/-- The same list-length constant works for every valid shape and every old
width. In the direct case the list has precisely one element, even on the
scalar patch. List indices remain distinguishable if two tree tensors agree. -/
theorem recordCatalogue {F : Type} [Field F]
    (noPlane : ¬ Nonempty (SpectralPlacementPrices F (EuclideanSpace ℝ (Fin 2))))
    (K : ℕ) (hK : 0 < K) :
    ∃ c : ℕ, ∀ (R : PatchShape K) (hc : R.InternallyConnected) (w : ℕ),
      ∃ (L : ℕ) (u : Fin L → R.RecordTerm hc w F), L ≤ 2^(w+c) ∧
        ∀ x, R.oldValue (fun θ a => X ⟨θ,a⟩) x = ∑ j, (u j).value x := by
  obtain ⟨c,hc⟩ := ordered_patch_replacement noPlane K hK
  refine ⟨c,?_⟩
  intro R hconn w
  by_cases small : Fintype.card R.Stub ≤ 3
  · refine ⟨1, fun _ => .direct small, Nat.one_le_pow _ _ (by decide), ?_⟩
    intro x
    simp [RecordTerm.value]
  let b := Fintype.card R.Stub - 1
  have card : Fintype.card R.Stub = b+1 := by dsimp [b]; omega
  let e := R.contourSlots hconn card
  let G := R.toPiece.graph
  let A := R.toPiece.attach
  obtain ⟨L,trees,hL,ht,hf,he,-⟩ := hc G A w b e (by
    change Fintype.card (Fin R.size.val) ≤ K
    simpa using Nat.le_of_lt_succ R.size.isLt) R.total_degree_le (by omega)
  let addr (i : G.PatchEntry A (2^w)) := R.oldAddress i.1 i.2.1 i.2.2
  let U (θ : MapType) (a : Fin θ.degree.val → Bits w) : MvPolynomial (Address w) F := X ⟨θ,a⟩
  let φ := eval₂Hom MvPolynomial.C (fun i => X (R := F) (addr i))
  let u (j : Fin L) : R.RecordTerm hconn w F :=
    .pruned card (by omega) ((trees j).map φ) (by simpa using (ht j).1)
      (by simpa using (ht j).2.1) (by simpa using (ht j).2.2)
      (fun e => ((tree_formula_map addr _ (hf j)) e).mono (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_right _ (Nat.le_max_right ..))))
  exact ⟨L,u,hL,fun x => he MvPolynomial.C (R.oldTable U) x⟩

end PortGraph.PatchShape

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.RecordReplacementCoefficient
section
/-! # Padded local tables on the tree selected by a patch record -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

namespace PortGraph.PatchShape.RecordTerm

open PlanarPatch UniformDecorations ReplacementTemplate

variable {K w : ℕ} {F : Type} [Field F] {R : PatchShape K} {hc : R.InternallyConnected}
  (u : R.RecordTerm hc w F)

/-- The same old address has the same formal variable in every record. -/
abbrev worldTable (F : Type) [Field F] (w : ℕ) : Tables (MvPolynomial (Address w) F) w :=
  fun θ a => MvPolynomial.X ⟨θ,a⟩

/-- Actual ternary coefficients, or the direct patch table, with all indices
in the new common alphabet. Each stub still uses the original width. -/
def localTable : u.piece.graph.StubTable u.piece.attach (Bits (8*w)) (MvPolynomial (Address w) F) :=
  match u with
  | .direct _ => singleTable (fun s : R.Stub => s.val.side) (R.oldValue (worldTable F w))
  | .pruned total large t hl _ _ _ => t.namedTable (rootMem total large t hl)
      (2^(8*w)) (2^w) (stubEquiv total t hl)

/-- This bound holds separately at each numbered role and each padded tuple. -/
theorem localTable_hasFormula (v a s) : HasFormula (2^(entryExponent K*(w+1))) (u.localTable v a s) := by
  cases u with
  | direct small =>
    apply (singleCoefficient_hasFormula_bound _ R.toPiece.graph R.toPiece.attach
      (K:=K) (w:=w) (by
        change Fintype.card (Fin R.size.val) ≤ K
        simpa only [Fintype.card_fin] using Nat.le_of_lt_succ R.size.isLt)
      R.total_degree_le (R.oldTable (worldTable F w)) (fun _ _ _ => HasFormula.input _) _ _).mono
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.le_max_left ..))
  | pruned total large t hl _ _ cost =>
    exact t.hasFormula_namedTable _ _ _ _ (Nat.one_le_pow _ _ (by decide)) cost v a s

/-- Every entry with an out-of-range original stub vanishes. -/
theorem localTable_stub_lt {v a s} (hn : u.localTable v a s ≠ 0) (p) : (s p).val < 2^w := by
  cases u with
  | direct small =>
    rcases v with ⟨⟩
    change padStubs _ _ ≠ 0 at hn
    by_contra! h
    apply hn
    apply dite_eq_right
    intro all
    exact (all p.val).not_ge h
  | pruned total large t hl _ _ _ => exact t.namedTable_stub_lt _ _ _ _ hn p

/-- The open contraction of this numbered template at a legal old boundary
tuple is precisely its selected summand of the straightening identity. -/
theorem openValue_cast (x : R.Stub → Bits w) :
    u.piece.graph.openValue u.piece.attach u.localTable
      (fun s => (x s).castLE (Nat.pow_le_pow_right (by decide) (by omega : w ≤ 8*w))) =
      u.value x := by
  cases u with
  | direct small =>
    exact single_openValue_old _ R.toPiece.graph R.toPiece.attach (R.oldTable (worldTable F w)) _ x
  | pruned total large t hl hb _ _ =>
    exact TrivalentTree.openValue_namedTable _ t _ _ hb _
      (stubNames_complete total t hl).1 (stubNames_complete total t hl).2 x _

/-- The equality of open tensors includes padded tuples that the old network
does not sum. A single illegal boundary value kills that summand. -/
theorem openValue_all (x : R.Stub → Bits (8*w)) :
    u.piece.graph.openValue u.piece.attach u.localTable x = padStubs u.value x := by
  by_cases good : ∀ s, (x s).val < 2^w
  · let y (s : R.Stub) : Bits w := ⟨(x s).val,good s⟩
    rw [padStubs, dite_eq_left good]
    exact u.openValue_cast y
  · rw [padStubs, dite_eq_right good]
    obtain ⟨s,hs⟩ := Classical.not_forall.mp good
    unfold openValue
    apply Finset.sum_eq_zero
    intro y _
    apply Finset.prod_eq_zero (Finset.mem_univ (u.piece.attach s))
    by_contra hne
    exact hs (u.localTable_stub_lt hne ⟨s,rfl⟩)

end PortGraph.PatchShape.RecordTerm

end

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.PortGraph.RecordReplacementSpherical
section
/-! # The spherical map obtained from a choice of actual replacement terms

The common interpatch wires retain both of their ends. Direct patches and
pruned triangulation trees use their prescribed local numbering. The chosen role
in the occurrence of the old root witnesses connectivity of the replacement.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.PatchRecord

open Equiv
open StubPairing

variable {J F A : Type} [Field F] [Fintype J] {K w : ℕ} (R : J → PatchRecord K A)
    (conn : ∀ i, (R i).shape.InternallyConnected) (C : StubPairing fun i => (R i).shape.Stub)
    (U : ∀ i, (R i).shape.RecordTerm (conn i) w F)
    (r : vertices R) (hr : (graph R C).ConnectedFrom r)

omit [Fintype J] in
private theorem piece_inhabited (i : J) : Nonempty ((pieces R i).Vertex) :=
  ⟨⟨0,(R i).shape.positive⟩⟩

/-- Every choice of the direct or pruned term in each old record produces
a spherical map with its actual assembled numbering. -/
theorem replacement_spherical (hs : (asMap R C r hr).Spherical) :
    (C.assembleNumbering (fun i => (U i).piece)
      (fun i => (U i).numbering)).rotation.picture.GenusZero := by
  let P := pieces R
  let Q := fun i => (U i).piece
  let num := C.assembleNumbering Q (fun i => (U i).numbering)
  let s : Vertex Q := ⟨r.1,(U r.1).rootRole⟩
  have hocc := C.occurrence_connected (pieces R) hr (piece_inhabited R)
  have hconn : (C.assemble Q).ConnectedFrom s :=
    C.assemble_connected Q ((U r.1).rootRole) hocc (fun i => ⟨(U i).rootRole, (U i).tree.connected⟩)
  let B := PatchShape.RecordTerm.pieceDiskData U
  have ht (x : C.Edge Q × Bool) : C.dartEquiv Q (num.turn x) =
      Equiv.sigmaCongrRight B.turn (C.dartEquiv Q x) := by
    have hlocal : pieceTurn Q (fun i => (U i).numbering) = B.turn :=
      funext (PatchShape.RecordTerm.pieceTurn_eq U)
    exact (C.dartEquiv_assemble_turn Q (fun i => (U i).numbering) x).trans
      (congrArg (fun t : ∀ i, Equiv.Perm (PieceDart Q i) => Equiv.sigmaCongrRight t (C.dartEquiv Q x)) hlocal)
  apply C.spherical_replacement P Q (asMap R C r hr).num num (diskData R conn) B
    (diskData_asMap_turn R conn C r hr) ht r s hr hconn (piece_inhabited R) rfl _ hs
  intro live i
  exact (diskData_stubTurn R conn live i).trans
    (PatchShape.RecordTerm.pieceDiskData_stubTurn U live i).symm

end PortGraph.PatchRecord

end

end SpectralBooks
end LinearAlgebra
end OAI
end

-- MODULE OAI.Fused.B0359
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.RecordReplacementCatalogue
section
/-! # Shared template catalogue, root flags and table entries of one round -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators
namespace PortGraph

open UniformDecorations ReplacementTemplate

/-- Lists of numbered replacement terms attached to connected, bounded record shapes.
The indexing retains every summand even when its entries coincide with another one. -/
structure ShapeCatalogue (F : Type) [Field F] (K w c : ℕ) where
  length (R : PatchShape K) (hc : R.InternallyConnected) : ℕ
  term (R : PatchShape K) (hc : R.InternallyConnected) :
    Fin (length R hc) → R.RecordTerm hc w F
  length_le (R : PatchShape K) (hc : R.InternallyConnected) : length R hc ≤ 2^(w+c)
  sum_value (R : PatchShape K) (hc : R.InternallyConnected) (x : R.Stub → Bits w) :
    R.oldValue (PatchShape.RecordTerm.worldTable F w) x = ∑ i, (term R hc i).value x

namespace ShapeCatalogue

/-- The constant in the list-length bound is uniform over the old width and record. -/
theorem nonempty_of_noPlane {F : Type} [Field F]
    (h : ¬ Nonempty (SpectralPlacementPrices F (EuclideanSpace ℝ (Fin 2))))
    {K : ℕ} (hK : 0 < K) :
    ∃ c : ℕ, ∀ w, Nonempty (ShapeCatalogue F K w c) := by
  obtain ⟨c,run⟩ := PatchShape.recordCatalogue h K hK
  refine ⟨c,fun w => ?_⟩
  choose L u bound value using fun R hconn => run R hconn w
  exact ⟨⟨L,u,bound,value⟩⟩

open ReplacementChoices
variable {F : Type} [Field F] {K w c N : ℕ} {ε : ℝ} (C : ShapeCatalogue F K w c)

abbrev Index (r : Checked N K ε) := Fin (C.length r.val.shape r.property.connected)
abbrev Tag (N : ℕ) (ε : ℝ) := (r : Checked N K ε) × C.Index r

abbrev selected (j : C.Tag N ε) := C.term j.1.val.shape j.1.property.connected j.2
abbrev templates (j : C.Tag N ε) := (C.selected j).template

def roleSlot (a : RoleLabel (C.templates (N:=N) (ε:=ε))) :=
  (localPortEquiv C.templates a).toEmbedding.trans ((C.selected a.1).slot a.2)

/-- Only the copy of a template's root role can carry the old patch's root flag. -/
def marked (a : RoleLabel (C.templates (N:=N) (ε:=ε))) : Prop :=
  a.2 = (C.templates a.1).root ∧ ∃ v, (a.1.1.val.shape.typeAt v).root = true

/-- The old record predicates have already been checked in the dependent tag type.
External pairs test the original numbered stubs and their complete certificates. -/
def rules (N : ℕ) (ε : ℝ) : LocalRules (I:=ℕ) (C.templates (N:=N) (ε:=ε)) where
  slot := C.roleSlot
  patchId j := j.1.patchId
  oldEdge := PatchRecord.stubTest (fun j : C.Tag N ε => j.1.val) (MapLabels.tests N K ε)
  recordOK _ := True
  marked := C.marked

/-- Read the named ternary or direct table on the ports of one catalogue role. -/
def coefficient (a : RoleLabel (C.templates (N:=N) (ε:=ε))) (x : RolePort C.templates a → Bits (8*w)) :
    MvPolynomial (Address w) F :=
  let e := (localPortEquiv C.templates a).symm
  (C.selected a.1).localTable a.2 (fun p => x (e (.inl p))) (fun s => x (e (.inr s)))

theorem coefficient_hasFormula (a : RoleLabel (C.templates (N:=N) (ε:=ε))) (x) :
    PlanarPatch.HasFormula (2^(PatchShape.entryExponent K*(w+1))) (C.coefficient a x) :=
  (C.selected a.1).localTable_hasFormula ..

/-- For the whole common alphabet, summing over the selected numbered terms
gives the old record's tensor extended by zero outside its original stub width. -/
theorem sum_openValue (r : Checked N K ε) (x : r.val.shape.Stub → Bits (8*w)) :
    padStubs (r.val.shape.oldValue (PatchShape.RecordTerm.worldTable F w)) x =
      ∑ i : C.Index r, let t := C.selected ⟨r,i⟩
        t.piece.graph.openValue t.piece.attach t.localTable x := by
  simp only [PatchShape.RecordTerm.openValue_all]
  unfold padStubs
  split
  · exact C.sum_value _ _ _
  · simp

end ShapeCatalogue
end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.RecordReplacementCatalogueSlots
section
/-! # Agreement of the forward and local port tests on the record catalogue -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.ShapeCatalogue

open ReplacementTemplate

variable {F : Type} [Field F] {K w c N : ℕ} {ε : ℝ} (C : ShapeCatalogue F K w c)

/-- Consecutive port numbers at each role of the chosen tree term. -/
def portOrder : Forward.PortOrder (C.templates (N:=N) (ε:=ε)) :=
  fun j v => (C.selected j).numbering v

theorem degree (j : C.Tag N ε) (v : (C.templates j).Role) :
    Fintype.card (LocalPort (C.templates j) v) ≤ 3 :=
  ((Fintype.card_congr ((C.selected j).slotEquiv v)).trans (Fintype.card_fin _)).le.trans
    (C.selected j).arity_le_three

/-- The role encoder and the locally checked four-slot lookup use identical
numbers for every incidence, including each end of a parallel edge or loop. -/
theorem rules_slot :
    (C.rules N ε).slot = Forward.slotOfOrders (T:=C.templates) C.portOrder C.degree := by
  funext a
  apply Function.Embedding.ext
  intro p
  apply Fin.ext
  rfl

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI
end

-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.RecordReplacementReverse
section
/-! # The reverse map for the checked replacement catalogue

Every passing assignment of catalogue roles gives a certified old
representative and its term indices. This operation descends to isomorphism
classes of the smaller rooted maps.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.ShapeCatalogue

open ReplacementChoices ReplacementTemplate UniformDecorations

variable {F : Type} [Field F] {N K w c : ℕ} {ε : ℝ} (C : ShapeCatalogue F K w c)
  (sys : System N K ε)

section Map
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)
  (z : V → RoleLabel (C.templates (N:=N) (ε:=ε))) (ok : (C.rules N ε).Accepts M z)

/-- The decoded expansion for an actual passing smaller map, including its
old root, old verifier, and saved records in canonical order. -/
def decode :
    DecodedChoices sys (fun d : Copies z => d.1.1)
      (recordPairing ok.2.2.choose ok.2.2.choose_spec (fun j => j.1.val) (fun _ => Equiv.refl _)) := by
  apply decodedChoices sys (fun j : C.Tag N ε => j.1) ok.2.2.choose ok.2.2.choose_spec
    (fun j => (C.templates j).root) M.root _ (fun _ => Equiv.refl _) (fun _ _ => rfl)
    (fun _ _ h => h) M.connected
  intro v
  exact and_comm.trans (ok.2.1 v)

end Map

/-- Decode a representative in the smaller role-decorated family into an old
summand with a term position attached to each canonical occurrence. -/
def reverse {h : ℕ} (code : RoleLabel (C.templates (N:=N) (ε:=ε)) ↪ Bits h) {S : ℕ}
    (q : ((C.rules N ε).acceptedFamily code C.coefficient S).Rep) :
    (sys.family C.Index).Rep :=
  (C.decode sys q.1.map q.2.val q.2.property).decorated C.Index (fun d => d.1.2)

section Naturality
variable {V E W D : Type} [Fintype V] [Fintype E] [DecidableEq V]
  [Fintype W] [Fintype D] [DecidableEq W] {M : RootedMap V E} {H : RootedMap W D}
  {z : V → RoleLabel (C.templates (N:=N) (ε:=ε))} {z' : W → RoleLabel C.templates}

/-- Relabelling a passing smaller map preserves the old decorated summand
that the catalogue decodes. -/
theorem decode_iso (f : M.Iso H) (same : ∀ v, z v = z' (f.vertex v))
    (ok : (C.rules N ε).Accepts M z) (ok' : (C.rules N ε).Accepts H z') :
    (sys.family C.Index).IsIso ((C.decode sys M z ok).decorated C.Index (fun d => d.1.2))
      ((C.decode sys H z' ok').decorated C.Index (fun d => d.1.2)) :=
  (DecoderIso.ofIso f same).decorated_iso ok.2.2.choose ok'.2.2.choose ok.2.2.choose_spec ok'.2.2.choose_spec
    (fun _ => Equiv.refl _) (C.decode sys H z' ok') (C.decode sys M z ok) C.Index Sigma.snd

/-- Passing to consecutive integer names before decoding gives the same
decorated old summand. -/
theorem reverse_acceptedRep [DecidableEq E] {S h : ℕ}
    (code : RoleLabel (C.templates (N:=N) (ε:=ε)) ↪ Bits h)
    (cap : Fintype.card V ≤ S) (hs : M.Spherical) (ok : (C.rules N ε).Accepts M z) :
    (sys.family C.Index).IsIso
      (C.reverse sys code ((C.rules N ε).acceptedRep code C.coefficient M cap hs z ok))
      ((C.decode sys M z ok).decorated C.Index (fun d => d.1.2)) := by
  let q := (C.rules N ε).acceptedRep code C.coefficient M cap hs z ok
  apply DecoratedMaps.Family.IsIso.symm (sys.family C.Index)
  exact C.decode_iso sys (M.toRepIso cap hs)
    (fun v => ((C.rules N ε).acceptedRep_role code C.coefficient M cap hs z ok v).symm) ok q.2.property

end Naturality

theorem reverse_respects {h : ℕ} (code : RoleLabel (C.templates (N:=N) (ε:=ε)) ↪ Bits h)
    {S : ℕ} (p q : ((C.rules N ε).acceptedFamily code C.coefficient S).Rep)
    (pq : ((C.rules N ε).acceptedFamily code C.coefficient S).IsIso p q) :
    (sys.family C.Index).IsIso (C.reverse sys code p) (C.reverse sys code q) := by
  obtain ⟨f,hf⟩ := pq
  apply C.decode_iso sys f _ p.2.property q.2.property
  intro v
  have h := congrFun (congrArg Subtype.val hf) (f.vertex v)
  change (p.2.val ∘ f.vertex.symm) (f.vertex v) = q.2.val (f.vertex v) at h
  simpa using h

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI
end

-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementCatalogueCircuit
section
/-! # The shared table circuit attached to a catalogue of actual record terms -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators
namespace PortGraph.ShapeCatalogue

open UniformDecorations ReplacementTemplate ReplacementChoices Arithmetic.RecursiveBlock MvPolynomial

variable {F : Type} [Field F] {K n w c a : ℕ} {ε : ℝ}
  (C : ShapeCatalogue F K w c)

/-- The degree-four bound on each slot of a bounded patch gives a uniform
number of identifiers for the vertices of each replacement term. -/
theorem role_bound (j : C.Tag n ε) : Fintype.card (C.templates j).Role ≤ max 1 (4*K) := by
  let R := j.1.val.shape
  apply (C.selected j).roles_le.trans
  apply max_le_max_left
  apply (Fintype.card_le_of_injective (fun s : R.Stub => s.val) Subtype.val_injective).trans
  change Fintype.card (Σ v, Fin (R.typeAt v).degree.val) ≤ 4*K
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  calc
    _ ≤ ∑ _ : Fin R.size.val, 4 :=
      Finset.sum_le_sum (fun v _ => Nat.le_of_lt_succ (R.typeAt v).degree.isLt)
    _ = 4 * R.size.val := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_of_lt_succ R.size.isLt)

abbrev listLength (r : Checked n K ε) := C.length r.val.shape r.property.connected

theorem listLength_le (r : Checked n K ε) : C.listLength r ≤ 2^(w+c) :=
  C.length_le _ _

/-- A single fixed-width code for every possible checked record, list index and role
at old cap `n`. Its data length uses one copy of the old width. -/
def encodeRole (n : ℕ) (hn : 0 < n) (ε : ℝ) :
    RoleLabel (C.templates (N := n) (ε := ε)) ↪
      Fin (2^(w+(recordExponent K+c+max 1 (4*K))*Nat.clog 2 (2*n))) :=
  roleCode C.templates (checked_role_card hn C.listLength C.listLength_le C.templates C.role_bound)

/-- The polynomial mass over these accepted decorated maps compiles to
one arithmetic circuit computing every entry of the smaller map's table. -/
theorem circuit (hn : 0 < n) (hw : 0 < w)
    (mass : Zpoly n w =
      ∑ q : ((C.rules n ε).acceptedFamily (C.encodeRole n hn ε) C.coefficient (max 1 (n/a))).Class,
        (C.rules n ε).acceptedWeight (C.encodeRole n hn ε) C.coefficient q) :
    let d := roundConstant K c (max 1 (4*K)) (PatchShape.entryExponent K)
    ∃ w', 0 < w' ∧ w' ≤ 10*w+d*Nat.clog 2 (2*n) ∧
      ∃ p : Family F (Address w) (Address w'), p.cost ≤ 2^(d*(w + Nat.clog 2 (2*n))) ∧
        Zpoly n w = bind₁ (familyPolynomial p) (Zpoly (max 1 (n/a)) w') :=
  circuit_of_role_classes hn hw C.listLength C.listLength_le C.templates C.role_bound
    (C.rules n ε) C.coefficient C.coefficient_hasFormula mass

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI
end

-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementRoundForward
section
/-! # Forward map for a catalogue choice on a certified representative

Choose one entry of the bounded tree catalogue at every canonical patch.
The two ends of each exterior wire retain the original vertex labels, slots,
and polarities. The occurrence of the old root marks its tree root role.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.ShapeCatalogue

open ReplacementTemplate ReplacementChoices

variable {F : Type} [Field F] {N K w c : ℕ} {ε : ℝ}
    (C : ShapeCatalogue F K w c) (S : System N K ε) (M : MapRep N)
    (t : (S.family C.Index).Label M)

abbrev forwardTag := S.choiceTag C.Index t

abbrev forwardPairing := S.choicePairing C.Index t C.templates (fun _ => Equiv.refl _)

abbrev forwardPieces := Forward.pieces (T := C.templates) (C.forwardTag S M t)

abbrev forwardLabel := Forward.label (T := C.templates) (C.forwardTag S M t)

/-- The tree root of the unique occurrence containing the old marked vertex. -/
def forwardRoot : StubPairing.Vertex (C.forwardPieces S M t) :=
  ⟨S.part M M.map.root,(C.templates (C.forwardTag S M t (S.part M M.map.root))).root⟩

local notation "pair" => C.forwardPairing S M t
local notation "tag" => C.forwardTag S M t

/-- The end of a retained cut wire lands in the occurrence of its old vertex. -/
theorem forward_end_occ (e : (pair).Wire) (b : Bool) :
    ((pair).ends (e,b)).1 = S.part M (M.map.graph.vertex e.val b) := by
  let P := S.partition M
  have hd := P.stubDart M.map (S.label M) (S.name M) (e,b)
  let d := (P.cutDarts M.map (S.label M) (S.name M)).symm (e,b)
  exact (P.owner_dart M.map (S.label M) (S.name M) d.1 d.2.val).symm.trans
    (congrArg (fun q : Fin M.edgeCount.val × Bool => S.part M (M.map.graph.vertex q.1 q.2)) hd)

theorem forward_reach : (pair).occurrenceGraph.ConnectedFrom (C.forwardRoot S M t).1 := by
  have eqGraph : (pair).occurrenceGraph = (M.map.graph.boundaryPairing (S.part M)).occurrenceGraph := by
    apply congrArg₂ PortGraph.mk
    · exact funext (fun e => C.forward_end_occ S M t e false)
    · exact funext (fun e => C.forward_end_occ S M t e true)
  rw [eqGraph]
  exact M.map.graph.boundaryPairing_connected (S.part M) (S.part_surjective M) M.map.connected

/-- The numbered replacement of a single old map and a complete choice of
tree-list indices, using the original cut wires and marked occurrence. -/
def forwardMap :=
  Forward.asMap tag pair C.portOrder C.degree (C.forwardRoot S M t) (C.forward_reach S M t)

theorem forward_portNumber (e : (pair).Edge (C.forwardPieces S M t)) (b : Bool) :
    (C.forwardMap S M t).portNumber e b = (endNumber (C.rules N ε).slot (Forward.namedEnd tag pair (e,b))).val := by
  rw [C.rules_slot]
  exact Forward.asMap_portNumber tag pair C.portOrder C.degree _ _ e b

private theorem record_root_iff (i : S.Occ M) :
    (∃ v, ((S.record M i).shape.typeAt v).root = true) ↔ i = S.part M M.map.root := by
  have eqSlot : (∃ v, ((S.record M i).shape.typeAt v).root = true) ↔
      ∃ v, PatchRecord.slots (S.block M i) (S.name M) v = M.map.root := by
    apply exists_congr
    intro v
    exact decide_eq_true_iff
  rw [eqSlot,PatchRecord.mem_slots_iff,S.mem_block]
  exact eq_comm

theorem forward_marked (v : StubPairing.Vertex (C.forwardPieces S M t)) :
    (C.rules N ε).marked (C.forwardLabel S M t v) ↔ v = (C.forwardMap S M t).root := by
  obtain ⟨i,v⟩ := v
  change (v = _ ∧ ∃ k, ((S.record M i).shape.typeAt k).root = true) ↔
    (⟨i,v⟩ : StubPairing.Vertex (C.forwardPieces S M t)) = C.forwardRoot S M t
  rw [record_root_iff]
  constructor
  · rintro ⟨hv,rfl⟩
    exact congrArg (Sigma.mk _) hv
  · intro he
    obtain rfl : i = S.part M M.map.root := congrArg Sigma.fst he
    exact ⟨(Sigma.mk.inj_iff.mp he).2.eq,rfl⟩

theorem forward_orient (e : (pair).Wire) (b : Bool) :
    (C.templates (tag ((pair).ends (e,b)).1)).direction ((pair).ends (e,b)).2 = b :=
  (S.partition M).orient M.map (S.label M) (S.name M) e b

theorem forward_identifiers : Function.Injective ((C.rules N ε).patchId ∘ tag) := by
  intro i j h
  apply Subtype.ext
  exact ((S.record_patch M i _).symm.trans h).trans (S.record_patch M j _)

/-- The labels and port numbers on a retained wire are precisely the two
old certificate values and the old slot at each of its endpoints. -/
theorem forward_oldEdge (e : (pair).Wire) :
    (C.rules N ε).oldEdge (Forward.liftTag tag _ ((pair).ends (e,false)))
      (Forward.liftTag tag _ ((pair).ends (e,true))) := by
  let P := S.partition M
  let j (b : Bool) := ((pair).ends (e,b)).1
  let d (b : Bool) := ((pair).ends (e,b)).2.val
  have hd (b : Bool) : P.oldDart M.map (S.label M) (S.name M) (j b) (d b) = (e.val,b) :=
    P.stubDart M.map (S.label M) (S.name M) _
  have owner (b : Bool) : P.vertexAt (S.name M) (j b) (d b).1 = M.map.graph.vertex e.val b :=
    (PatchRecord.actual_owner M.map _ (d b)).symm.trans
      (congrArg (fun q => M.map.graph.vertex q.1 q.2) (hd b))
  have number (b : Bool) : (d b).2.val = (M.map.slots _ ⟨(e.val,b),rfl⟩).val :=
    (PatchRecord.actual_slot M.map _ (d b)).symm.trans
      (congrArg (fun q => (M.map.slots _ ⟨q,rfl⟩).val) (hd b))
  change (MapLabels.tests N K ε).edge ((d false).2.castLE _) ((d true).2.castLE _)
    (S.label M (P.vertexAt (S.name M) (j false) (d false).1))
    (S.label M (P.vertexAt (S.name M) (j true) (d true).1))
  convert (S.pass M).2 e.val using 1
  · exact Fin.ext (number false)
  · exact Fin.ext (number true)
  · exact congrArg (S.label M) (owner false)
  · exact congrArg (S.label M) (owner true)

set_option maxHeartbeats 1200000 in
/-- Every forward choice passes the catalogue's actual small-map decoder. -/
theorem forward_accepts : (C.rules N ε).Accepts (C.forwardMap S M t) (C.forwardLabel S M t) :=
  Forward.asMap_accepts tag pair C.portOrder C.degree _ _ _ C.rules_slot
    (fun _ => trivial) (C.forward_marked S M t) (C.forward_orient S M t)
    (C.forward_identifiers S M t) (C.forward_oldEdge S M t)

/-- In the concrete catalogue the stub names of each term are already the
stub names of the old record. -/
theorem forwardPairing_eq : C.forwardPairing S M t = S.pairing M := by
  rfl

/-- The separated cut budget gives the exact vertex bound for one round. -/
theorem forward_cap {a : ℕ} (ha : 0 < a) (hε : ε = 1 / (2 * (a : ℝ))) :
    Fintype.card (StubPairing.Vertex (C.forwardPieces S M t)) ≤ max 1 (N/a) := by
  apply (pair).card_assemble_le_of_cut_budget (C.forwardPieces S M t) ha
    (show Fintype.card (Fin M.vertexCount.val) ≤ N by simpa using Nat.le_of_lt_succ M.vertexCount.isLt)
    (C.forward_reach S M t) (fun j => (C.selected (tag j)).roles_le)
  let e : (pair).Wire ≃ M.map.graph.CrossEdge (S.part M) := Equiv.refl _
  rw [← hε, Fintype.card_congr e]
  exact S.cut_budget M

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI
end

-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementRoundTransport
section
/-! # Isomorphism invariance of the actual chosen tree replacement -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.ShapeCatalogue

open ReplacementTemplate ReplacementChoices UniformDecorations
variable {F : Type} [Field F] {N K w c : ℕ} {ε : ℝ}
  (C : ShapeCatalogue F K w c) (S : System N K ε) {M H : MapRep N}
  (t : (S.family C.Index).Label M) (u : (S.family C.Index).Label H)
  (f : M.map.Iso H.map) (move : (S.family C.Index).move f t = u)

include move
set_option maxHeartbeats 1600000

/-- Both the checked record and its list position agree at matched occurrences. -/
theorem forward_tag_iso (i : S.Occ M) :
    C.forwardTag S M t i = C.forwardTag S H u (S.occEquiv f i) := by
  subst u
  exact (S.family_move_sigma C.Index f t i).symm

/-- The old cut pairing transports through the equal record and list tags. -/
theorem forward_pairing_iso :
    Forward.KeepsEnds (T := C.templates) (C := C.forwardPairing S M t) (D := C.forwardPairing S H u)
      (S.occEquiv f) (C.forward_tag_iso S t u f move) (S.crossEdgeEquiv f) := by
  intro e b
  exact S.pairing_iso f e b

/-- Renaming an old map gives a rooted, numbered isomorphism of its two
actual replacements for any transported choice of list positions. -/
def forwardIso : (C.forwardMap S M t).Iso (C.forwardMap S H u) :=
  Forward.transportIso (T := C.templates) (tag := C.forwardTag S M t) (tag' := C.forwardTag S H u)
    (C := C.forwardPairing S M t) (D := C.forwardPairing S H u) (S.occEquiv f) (C.forward_tag_iso S t u f move) (S.crossEdgeEquiv f)
    (C.forward_pairing_iso S t u f move) (C.forwardMap S M t) (C.forwardMap S H u) rfl rfl (C.rules N ε).marked
    (C.forward_marked S M t) (C.forward_marked S H u) (C.rules N ε).slot
    (C.forward_portNumber S M t) (C.forward_portNumber S H u)

theorem forwardIso_role (v : StubPairing.Vertex (C.forwardPieces S M t)) :
    C.forwardLabel S H u ((C.forwardIso S t u f move).vertex v) = C.forwardLabel S M t v :=
  Forward.transport_label (S.occEquiv f) (C.forward_tag_iso S t u f move) (S.crossEdgeEquiv f)
    (C.forward_pairing_iso S t u f move) v

/-- Normalizing the two accepted labelled replacement maps to finite
vertex and edge names preserves their equality up to isomorphism. -/
theorem forward_accepted_iso {N' h : ℕ} (code : RoleLabel (C.templates (N:=N) (ε:=ε)) ↪ Bits h)
    (capM : Fintype.card (StubPairing.Vertex (C.forwardPieces S M t)) ≤ N')
    (capH : Fintype.card (StubPairing.Vertex (C.forwardPieces S H u)) ≤ N')
    (sphereM : (C.forwardMap S M t).Spherical) (sphereH : (C.forwardMap S H u).Spherical) :
    ((C.rules N ε).acceptedFamily code C.coefficient N').IsIso
      ((C.rules N ε).acceptedRep code C.coefficient _ capM sphereM _ (C.forward_accepts S M t))
      ((C.rules N ε).acceptedRep code C.coefficient _ capH sphereH _ (C.forward_accepts S H u)) :=
  (C.rules N ε).acceptedRep_iso code C.coefficient _ capM sphereM _ (C.forward_accepts S M t)
    _ capH sphereH _ (C.forward_accepts S H u) (C.forwardIso S t u f move) (C.forwardIso_role S t u f move)

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI
end

-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementRoundSpherical
section
/-! # Sphericity of the concrete forward map -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.ShapeCatalogue

open ReplacementTemplate ReplacementChoices
variable {F : Type} [Field F] {N K w c : ℕ} {ε : ℝ}
    (C : ShapeCatalogue F K w c) (S : System N K ε) (M : MapRep N)
    (t : (S.family C.Index).Label M)

local notation "tag" => C.forwardTag S M t
local notation "pair" => C.forwardPairing S M t

section
local instance (priority := high) : DecidableEq (S.Occ M) := Classical.decEq _

private theorem replacement_genus :
    ((S.pairing M).assembleNumbering (fun i => (C.selected (tag i)).piece)
      (fun i => (C.selected (tag i)).numbering)).rotation.picture.GenusZero := by
  let P := S.partition M
  let U := fun i : S.Occ M => C.selected (tag i)
  have hs := ((P.oldIso M.map (S.label M) (S.name M)).spherical_iff).mpr M.spherical
  exact PatchRecord.replacement_spherical (S.record M) (fun i => (S.record_valid M i).connected)
    (S.pairing M) U (P.root M.map (S.label M) (S.name M)) (P.connected M.map (S.label M) (S.name M)) hs

private theorem rotations_eq :
    Forward.assemblyRotation tag pair C.portOrder =
      ((S.pairing M).assembleNumbering (fun i => (C.selected (tag i)).piece)
        (fun i => (C.selected (tag i)).numbering)).rotation := by
  rfl

private theorem forward_assembly_genus : (Forward.assemblyRotation tag pair C.portOrder).picture.GenusZero := by
  rw [rotations_eq]
  exact replacement_genus C S M t

end

set_option maxHeartbeats 1000000 in
/-- Every actual choice of terms gives a spherical smaller map. -/
theorem forward_spherical : (C.forwardMap S M t).Spherical := by
  have hg := forward_assembly_genus C S M t
  have ha : (Forward.assemblyRotation tag pair C.portOrder).picture.GenusZero := by
    simpa only [HyperbolicObstruction.PictureSwitch.PictureMap.GenusZero,
      HyperbolicObstruction.PictureSwitch.PictureMap.euler,
      HyperbolicObstruction.PictureSwitch.cycles_eq_card_classes, ← Nat.card_eq_fintype_card] using hg
  exact Forward.asMap_spherical tag pair C.portOrder C.degree (C.forwardRoot S M t)
    (C.forward_reach S M t) ha

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI
end

-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.RecordReplacementRightIso
section
/-! # The concrete catalogue's right inverse on role-decorated map classes -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.ShapeCatalogue
open ReplacementChoices ReplacementTemplate UniformDecorations

variable {F : Type} [Field F] {N K w c : ℕ} {ε : ℝ} (C : ShapeCatalogue F K w c)
  (S : System N K ε) {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  (H : RootedMap V E) (z : V → RoleLabel (C.templates (N:=N) (ε:=ε))) (ok : (C.rules N ε).Accepts H z)

abbrev saved := (C.decode S H z ok).decorated C.Index (fun d => d.1.2)

set_option maxHeartbeats 1600000 in
/-- Every vertex of the smaller input corresponds to its original catalogue
tag and numbered role after decoding and forward replacement. -/
def rightMapIso : H.Iso (C.forwardMap S (saved C S H z ok).1 (saved C S H z ok).2) :=
  let d := C.decode S H z ok
  let stub := fun j : C.Tag N ε => Equiv.refl j.1.val.shape.Stub
  let vv := ok.2.2.choose
  let ee := ok.2.2.choose_spec
  let t := saved C S H z ok
  smallIso (T := C.templates) (H := H) (slot := (C.rules N ε).slot) (z := z) vv ee (C.forwardTag S t.1 t.2) (C.forwardPairing S t.1 t.2) d.recovered.occ
    (DecodedChoices.savedTag C.Index vv ee stub d) (DecodedChoices.savedExterior C.Index vv ee stub d)
    (DecodedChoices.savedPaired C.Index vv ee stub d) (C.forwardMap S t.1 t.2) rfl (C.rules N ε).marked ok.2.1
    (C.forward_marked S t.1 t.2) (C.forward_portNumber S t.1 t.2)

set_option maxHeartbeats 1600000 in
theorem rightMapIso_label (v : V) :
    C.forwardLabel S (saved C S H z ok).1 (saved C S H z ok).2 ((C.rightMapIso S H z ok).vertex v) = z v :=
  let d := C.decode S H z ok
  let stub := fun j : C.Tag N ε => Equiv.refl j.1.val.shape.Stub
  let vv := ok.2.2.choose
  let ee := ok.2.2.choose_spec
  let t := saved C S H z ok
  smallLabel (T := C.templates) (H := H) (slot := (C.rules N ε).slot) (z := z) vv ee (C.forwardTag S t.1 t.2) (C.forwardPairing S t.1 t.2) d.recovered.occ
    (DecodedChoices.savedTag C.Index vv ee stub d) (DecodedChoices.savedExterior C.Index vv ee stub d)
    (DecodedChoices.savedPaired C.Index vv ee stub d) v

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI
end

-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.RecordReplacementWeight
section
/-! # Weight of the concrete replacement selected on an old map -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

namespace PortGraph.ShapeCatalogue

open ReplacementChoices ReplacementTemplate UniformDecorations

variable {N K w c : ℕ} {ε : ℝ} {F : Type} [Field F] (C : ShapeCatalogue F K w c)

/-- Restricting the uniform catalogue coefficient to one template recovers
its local tables, for the direct term and for every pruned trivalent tree. -/
theorem roleTable_coefficient (j : C.Tag N ε) :
    roleTable C.coefficient j = (C.selected j).localTable :=
  roleTable_roleCoefficient (T := C.templates) (fun j => (C.selected j).localTable) j

/-- The old-width value of one position in the checked record's list. -/
abbrev termValue (r : Checked N K ε) (i : C.Index r) := (C.selected ⟨r,i⟩).value

variable (S : System N K ε) (M : MapRep N) (v : (S.family C.Index).Label M)

local notation "tg" => S.choiceTag C.Index v
local notation "templatesForMap" => C.templates (N:=N) (ε:=ε)
local notation "pieces" => Forward.pieces (T := templatesForMap) tg

/-- On the smaller assembly of the chosen records and indices, its accepted
class weight is exactly the chosen summand of the old-map expansion. No
boundary terms from the larger common alphabet remain. -/
theorem mapWeight_eq_choiceValue
    [DecidableEq (StubPairing.Vertex pieces)]
    (H : RootedMap (StubPairing.Vertex pieces) ((S.pairing M).Edge pieces))
    (src : H.graph = Forward.graph (T := templatesForMap) tg (S.pairing M))
    (ports : ∀ e b, H.portNumber e b =
      (endNumber (C.rules N ε).slot (Forward.namedEnd (T := templatesForMap) tg (S.pairing M) (e,b))).val)
    (pass : (C.rules N ε).Accepts H (Forward.label (T := templatesForMap) tg)) :
    (C.rules N ε).roleContraction H C.coefficient ⟨Forward.label tg,pass⟩ =
      S.choiceValue M C.Index C.termValue v := by
  apply Forward.mapWeight_of_paddedTerms (T := templatesForMap) tg (S.pairing M) (C.rules N ε) C.coefficient
    H src ports pass (Nat.pow_le_pow_right (by decide) (by omega : w ≤ 8*w))
    (fun i => C.termValue (S.checked M i) (v i))
  intro i x
  exact (congrArg (fun U => (C.templates (tg i)).graph.openValue (C.templates (tg i)).attach U x)
    (C.roleTable_coefficient (tg i))).trans ((C.selected (tg i)).openValue_all x)

set_option maxHeartbeats 1000000 in
/-- The accepted, numbered, rooted forward representative has the selected
old weight for every choice of an actual term in every canonical record. -/
theorem forwardWeight_eq_choiceValue :
    (C.rules N ε).roleContraction (C.forwardMap S M v) C.coefficient
      ⟨C.forwardLabel S M v,C.forward_accepts S M v⟩ = S.choiceValue M C.Index C.termValue v :=
  C.mapWeight_eq_choiceValue S M v (C.forwardMap S M v) rfl
    (C.forward_portNumber S M v) (C.forward_accepts S M v)

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI
end

-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementRoundMap
section
/-! # The certified map produced by a round of replacement -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.ShapeCatalogue

open ReplacementChoices ReplacementTemplate UniformDecorations
variable {F : Type} [Field F] {N K w c : ℕ} {ε : ℝ} (C : ShapeCatalogue F K w c)
    (S : System N K ε) (M : MapRep N) (t : (S.family C.Index).Label M)

variable {a h : ℕ} (ha : 0 < a) (hε : ε = 1 / (2 * (a : ℝ)))
  (code : RoleLabel (C.templates (N:=N) (ε:=ε)) ↪ Bits h)

/-- Forward replacement as a finite representative of the decorated smaller
map, with every term index encoded in its role. -/
def forwardRep (q : (S.family C.Index).Rep) :
    ((C.rules N ε).acceptedFamily code C.coefficient (max 1 (N/a))).Rep :=
  (C.rules N ε).acceptedRep code C.coefficient (C.forwardMap S q.1 q.2)
    (C.forward_cap S q.1 q.2 ha hε) (C.forward_spherical S q.1 q.2)
    (C.forwardLabel S q.1 q.2) (C.forward_accepts S q.1 q.2)

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI
end

-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.RecordReplacementLeft
section
/-! # The old-map composite for the uniform replacement catalogue -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.ShapeCatalogue

open ReplacementChoices ReplacementTemplate UniformDecorations

variable {F : Type} [Field F] {N K w c : ℕ} {ε : ℝ} (C : ShapeCatalogue F K w c)
  (S : System N K ε) (M : MapRep N) (choice : (S.family C.Index).Label M)

set_option maxHeartbeats 1800000 in
/-- Before relabelling, re-expanding the chosen trees restores the original
map with precisely its original term indices. -/
theorem decode_forward :
    let m := C.forwardMap S M choice
    let z := C.forwardLabel S M choice
    let d := C.decode S m z (C.forward_accepts S M choice)
    (S.family C.Index).IsIso (d.decorated C.Index (fun i => i.1.2)) ⟨M,choice⟩ := by
  let m := C.forwardMap S M choice
  let ok := C.forward_accepts S M choice
  have numbers : actualSlots m = Forward.numbering (C.forwardTag S M choice)
      (C.forwardPairing S M choice) (C.rules N ε).slot := by
    rw [C.rules_slot]
    exact Forward.actualSlots_asMap ..
  exact S.forward_left_roundTrip_of_slots C.Index choice C.templates (fun _ => Equiv.refl _)
    (C.rules N ε).slot (C.forward_orient S M choice) (C.rules N ε).oldEdge (C.forward_oldEdge S M choice)
    (actualSlots m) numbers ok.2.2.choose ok.2.2.choose_spec (C.decode S m _ ok)

set_option maxHeartbeats 1800000 in
/-- The composite of the concrete forward and reverse maps is the identity
on the old decorated classes. -/
theorem reverse_forward {a h : ℕ} (ha : 0 < a) (hε : ε = 1 / (2 * (a : ℝ)))
    (code : RoleLabel (C.templates (N:=N) (ε:=ε)) ↪ Bits h) (q : (S.family C.Index).Rep) :
    (S.family C.Index).IsIso (C.reverse S code (C.forwardRep S ha hε code q)) q := by
  exact DecoratedMaps.Family.IsIso.trans _ (C.reverse_acceptedRep S code
    (C.forward_cap S q.1 q.2 ha hε) (C.forward_spherical S q.1 q.2) (C.forward_accepts S q.1 q.2))
    (C.decode_forward S q.1 q.2)

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI
end

-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.RecordReplacementRight
section
/-! # The right inverse on accepted finite map representatives -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.ShapeCatalogue
open ReplacementChoices ReplacementTemplate UniformDecorations

variable {F : Type} [Field F] {N K w c : ℕ} {ε : ℝ} (C : ShapeCatalogue F K w c)
  (S : System N K ε)

variable {a h : ℕ} (ha : 0 < a) (hε : ε = 1 / (2 * (a : ℝ)))
  (code : RoleLabel (C.templates (N:=N) (ε:=ε)) ↪ Bits h)

/-- Reverse-then-forward is the identity on the actual accepted family up to
a rooted, port-numbered, role-preserving isomorphism of finite representatives. -/
theorem right_inverse (q : ((C.rules N ε).acceptedFamily code C.coefficient (max 1 (N/a))).Rep) :
    ((C.rules N ε).acceptedFamily code C.coefficient (max 1 (N/a))).IsIso
      (C.forwardRep S ha hε code (C.reverse S code q)) q :=
  let t := C.reverse S code q
  (C.rules N ε).acceptedRep_isIso code C.coefficient (C.forwardMap S t.1 t.2)
    (C.forward_cap S t.1 t.2 ha hε) (C.forward_spherical S t.1 t.2)
    (C.forwardLabel S t.1 t.2) (C.forward_accepts S t.1 t.2) q
    (C.rightMapIso S q.1.map q.2.val q.2.property) (C.rightMapIso_label S q.1.map q.2.val q.2.property)

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI
end

-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementRoundRespects
section
/-! # The forward replacement respects decorated map classes -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.ShapeCatalogue

open ReplacementTemplate ReplacementChoices UniformDecorations
variable {F : Type} [Field F] {N K w c a h : ℕ} {ε : ℝ}
    (C : ShapeCatalogue F K w c) (S : System N K ε) (ha : 0 < a)
    (hε : ε = 1 / (2 * (a : ℝ))) (code : RoleLabel (C.templates (N:=N) (ε:=ε)) ↪ Bits h)

/-- Each rooted, numbered map isomorphism transporting the old term choices
preserves the full set of encoded labels on the resulting smaller maps. -/
theorem forward_respects (x y : (S.family C.Index).Rep) (hxy : (S.family C.Index).IsIso x y) :
    ((C.rules N ε).acceptedFamily code C.coefficient (max 1 (N/a))).IsIso
      (C.forwardRep S ha hε code x) (C.forwardRep S ha hε code y) := by
  obtain ⟨f,move⟩ := hxy
  exact C.forward_accepted_iso S x.2 y.2 f move code _ _ _ _

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI
end

-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementRoundIdentity
section
/-! # The replacement identity for the universal spherical-map polynomial

A term is counted once for each list position on each canonical patch of
the old map. Reversing a passing decoration, with its numbered half-edges,
gives the inverse on rooted isomorphism classes.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped BigOperators Classical

namespace PortGraph.ShapeCatalogue
open ReplacementTemplate ReplacementChoices UniformDecorations

variable {F : Type} [Field F] {N K w c a h : ℕ} {ε : ℝ}
    (C : ShapeCatalogue F K w c) (S : System N K ε) (ha : 0 < a)
    (hε : ε = 1 / (2 * (a : ℝ))) (code : RoleLabel (C.templates (N:=N) (ε:=ε)) ↪ Bits h)

/-- One actual, passing decorated map up to numbered rooted isomorphism for
each old map up to isomorphism equipped with its chosen term indices. -/
def classEquiv : (S.family C.Index).Class ≃
    ((C.rules N ε).acceptedFamily code C.coefficient (max 1 (N/a))).Class :=
  (S.family C.Index).equivOfIsoForwardInverse _
    (C.forwardRep S ha hε code) (C.reverse S code) (C.forward_respects S ha hε code)
    (C.reverse_respects S code) (C.reverse_forward S ha hε code) (C.right_inverse S ha hε code)

include S ha hε in
/-- Exact one-round equality on independent indeterminates representing all
entries in the old tables. It works in arbitrary field characteristic. -/
theorem Zpoly_eq_acceptedWeight :
    Zpoly N w = ∑ x : ((C.rules N ε).acceptedFamily code C.coefficient (max 1 (N/a))).Class,
      (C.rules N ε).acceptedWeight code C.coefficient x := by
  have expanded := S.Z_eq_sum_choices C.Index C.termValue (PatchShape.RecordTerm.worldTable F w)
    (fun r x => C.sum_value r.val.shape r.property.connected x)
  refine expanded.trans ?_
  let e := (S.family C.Index).choicesEquivClass.trans (C.classEquiv S ha hε code)
  refine Fintype.sum_equiv e _ _ ?_
  intro q
  let x : (S.family C.Index).Rep := ⟨q.1.out,q.2⟩
  change _ = (C.rules N ε).acceptedWeight code C.coefficient
    (((C.rules N ε).acceptedFamily code C.coefficient (max 1 (N/a))).classOf
      (C.forwardRep S ha hε code x))
  symm
  refine ((C.rules N ε).acceptedRep_weight code C.coefficient (C.forwardMap S x.1 x.2)
    (C.forward_cap S x.1 x.2 ha hε) (C.forward_spherical S x.1 x.2)
    (C.forwardLabel S x.1 x.2) (C.forward_accepts S x.1 x.2)).trans ?_
  exact C.forwardWeight_eq_choiceValue S x.1 x.2

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI
end

-- SOURCE OAI.LinearAlgebra.SpectralBooks.TreeGridCompression
section
/-! # Uniform planar compression and the independent-set obstruction to the tree case

One patch cutoff and one list overhead work for all map orders and all
old widths at the chosen reduction factor. The joint arithmetic program
therefore gives the actual one-step recurrence for all universal tables.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
section

open PortGraph PortGraph.ReplacementChoices Arithmetic.RecursiveBlock MvPolynomial
open UniformDecorations Arithmetic Filter
open scoped Classical

variable {F : Type} [Field F]

/-- Under the tree hypothesis, the polynomial for all connected spherical
maps with at most `n` vertices is obtained by substituting one computed
table into the polynomial with cap `max 1 (n/a)`. -/
theorem uniform_rounds_of_tree (tree : ¬ HasNonTreeWireMetric F)
    (a : ℕ) (ha : 2 ≤ a) :
    ∃ D : ℕ, ∀ n w : ℕ, 1 < n → 0 < w →
      ∃ w' : ℕ, 0 < w' ∧ w' ≤ 10*w+D*Nat.clog 2 (2*n) ∧
      ∃ p : Family F (Address w) (Address w'), p.cost ≤ 2^(D*(w+Nat.clog 2 (2*n))) ∧
        Zpoly n w = bind₁ (familyPolynomial p) (Zpoly (max 1 (n/a)) w') := by
  have ha' : 0 < a := by omega
  let ε : ℝ := 1 / (2 * (a : ℝ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨K,hK,sys⟩ := exists_positive_systems ε hε
  have noPlane : ¬ Nonempty (SpectralPlacementPrices F (EuclideanSpace ℝ (Fin 2))) :=
    fun ⟨P⟩ => tree (hasNonTreeWireMetric_of_spectralPlane P)
  obtain ⟨c,cat⟩ := ShapeCatalogue.nonempty_of_noPlane noPlane hK
  refine ⟨roundConstant K c (max 1 (4*K)) (PatchShape.entryExponent K),?_⟩
  intro n w hn hw
  have hn' : 0 < n := by omega
  obtain ⟨C⟩ := cat w
  exact C.circuit hn' hw (C.Zpoly_eq_acceptedWeight (sys n hn') ha' rfl (C.encodeRole n hn' ε))

/-- The numeric recurrence uses the minimum circuit cost of the concrete
universal polynomial at every order and width. -/
theorem gridTableCompression_of_tree (tree : ¬ HasNonTreeWireMetric F)
    (a : ℕ) (ha : 2 ≤ a) :
    ∃ b : GridTableCompression a, ∀ n w, b.cost n w = polynomialProgramCost (Zpoly (F:=F) n w) := by
  obtain ⟨C,hr⟩ := uniform_rounds_of_tree tree a ha
  let D := max C (Fintype.card (MapClass 1)+4)
  refine ⟨gridTableCompressionOfCircuits (Zpoly (F:=F)) a D ?_ ?_,fun _ _ => rfl⟩
  · intro w _
    exact (Zpoly_one_cost w).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (le_max_right ..)))
  · intro n w hn hw
    obtain ⟨v,hv,hsize,p,hcost,h⟩ := hr n w hn hw
    have hCD : C ≤ D := le_max_left ..
    exact ⟨v,hv,hsize.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hCD) _),
      p,hcost.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hCD)),h⟩

/-- Every bipartite graph family of growing order has pinned circuits with the
width and gate bounds of uniform compression in the tree case. -/
theorem grid_compress_of_tree (tree : ¬ HasNonTreeWireMetric F)
    (m k : ℕ → ℕ) (E : ∀ n, Fin (m n) → Fin (k n) → Prop)
    (order : ∀ᶠ n : ℕ in atTop, m n + k n = n) :
    ∀ a : ℕ, 2 ≤ a → ∃ b : GridTableCompression a,
      ∀ᶠ n : ℕ in atTop, ∃ W : ℕ, 0 < W ∧
        (W:ℝ) ≤ b.widthConstant * Real.log (2 * ((m n * k n + 2*n : ℕ):ℝ)) ∧
        ∃ (r : ℕ) (p : Program F ((Fin (m n) ⊕ Fin (k n)) × Bool) r) (o : Fin r),
          registerPolynomial p o = IndependentSetGrid.contraction (E n)
            (fun i s => X (Sum.inl i,s)) (fun _ _ => 1)
            (fun j s => X (Sum.inr j,s)) (fun _ _ => 1) ∧
          (p.cost : ℝ) ≤ (2:ℝ)^(b.pinConstant * Real.log (2 * ((m n * k n + 2*n : ℕ):ℝ))) +
            b.cost (m n * k n + 2*n) W :=
  grid_compress_of_rounds (uniform_rounds_of_tree tree) m k E order

/-- A stretched-exponentially hard subcubic bipartite graph family forces a
finite tensor spectrum to violate the four-point tree inequality. -/
theorem hasNonTreeWireMetric_of_hardSubcubicGrids [Infinite F]
    {δ : ℝ} (hδ : 0 < δ) (hard : HardSubcubicGrids F δ) : HasNonTreeWireMetric F := by
  by_contra tree
  obtain ⟨G,hG⟩ := hard
  let m := fun n => (G n).m
  let k := fun n => (G n).k
  let edge := fun n => (G n).edge
  have order : ∀ᶠ n : ℕ in atTop, m n + k n = n := Eventually.of_forall (fun n => (G n).order)
  exact independentSetGrid_contradiction m k edge order (grid_compress_of_tree tree m k edge order) hδ hG

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

-- SOURCE OAI.LinearAlgebra.SpectralBooks.BorderStretchConsequences
section
/-! # The matrix theorems from the companion border-stretch lemma

In the tree case, the two-dimensional crossing can be shortened. Border
stretch makes one family of subcubic bipartite independent-set grids hard,
while planar compression gives small exact programs for those same grids.
The contradiction yields a finite non-tree witness in the reference field.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

/-- A small algebraically closed reference field exists for every characteristic. -/
theorem exists_algebraicallyClosed_reference {p : ℕ} (hp : p.Prime ∨ p = 0) :
    ∃ (K : Type) (_ : Field K), IsAlgClosed K ∧ CharP K p := by
  rcases hp with hp | rfl
  · let : Fact p.Prime := ⟨hp⟩
    exact ⟨AlgebraicClosure (ZMod p), inferInstance, inferInstance, inferInstance⟩
  · exact ⟨AlgebraicClosure ℚ, inferInstance, inferInstance, inferInstance⟩

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.CompanionGeometry
section
/-! # The non-tree metric from profile shortening and hard grids -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Filter HyperbolicObstruction

/-- A two-dimensional profile shortening forces a hard subcubic grid in the tree case.
Tree compression then supplies a non-tree spectral metric. -/
theorem hasNonTreeWireMetric_of_profile_grid_stretch (K : Type) [Field K] [Infinite K]
    (stretch : Crossing.HasProfileShortening K 2 → ∃ δ : ℝ, 0 < δ ∧ HardSubcubicGrids K δ) :
    HasNonTreeWireMetric K := by
  by_contra tree
  obtain ⟨δ, pos, hard⟩ := stretch (hasProfileShortening_of_tree tree)
  exact tree (hasNonTreeWireMetric_of_hardSubcubicGrids pos hard)

end SpectralBooks
end LinearAlgebra
end OAI
end
end
