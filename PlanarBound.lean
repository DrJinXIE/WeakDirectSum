module

public import CrossingStatement
public import OAI.LinearAlgebra.SpectralBooks.EveryField

@[expose] public section

/-
Jin Xie (@DrJinXIE), 2026. Developed with OpenAI Codex (GPT-6).
Original contributions under the Apache License 2.0.
-/

namespace Geo
abbrev Site := ℝ × ℝ

def OnCircle (u : Site) : Prop := u.1^2 + u.2^2 = 1

noncomputable def separation (u v : Site) : ℝ :=
  Real.sqrt ((u.1 - v.1)^2 + (u.2 - v.2)^2)

noncomputable def pairing (u v : Site) : ℝ := u.1*v.1 + u.2*v.2

noncomputable def hub (e : ℝ) (p : Site) : Site := (e*p.1, e*p.2)
lemma separation_neg (u x : Site) : separation (-u) (-x) = separation u x := by
  unfold separation
  congr 1
  change (-u.1 - -x.1)^2 + (-u.2 - -x.2)^2 = _
  ring

lemma separation_hubs (e : ℝ) (he : 0 ≤ e) {p : Site} (hp : OnCircle p) :
    separation (hub e p) (-(hub e p)) = 2*e := by
  unfold OnCircle at hp
  have h : (e*p.1 - -(e*p.1))^2 + (e*p.2 - -(e*p.2))^2 = (2*e)^2 := by
    linear_combination 4*e^2*hp
  change Real.sqrt ((e*p.1 - -(e*p.1))^2 + (e*p.2 - -(e*p.2))^2) = _
  rw [h, Real.sqrt_sq (by positivity)]

lemma separation_le (e : ℝ) {u p : Site} (hu : OnCircle u) (hp : OnCircle p) :
    separation u (hub e p) ≤ 1 - e*pairing u p + e^2/2 := by
  unfold OnCircle at hu hp
  have h : (separation u (hub e p))^2 = 1 - 2*e*pairing u p + e^2 := by
    unfold separation pairing
    rw [Real.sq_sqrt (by positivity)]
    change (u.1 - e*p.1)^2 + (u.2 - e*p.2)^2 = _
    linear_combination hu + e^2*hp
  linarith only [h, sq_nonneg (separation u (hub e p) - 1)]

structure Eight (I J K L : Type) where
  a : I
  b : I
  c : J
  d : J
  e : K
  f : K
  g : L
  h : L

abbrev Places := Eight Site Site Site Site
abbrev Array8 (I J K L : Type) := Eight I J K L → ℂ

variable {I J K L : Type}

/-- Values can depend only on the indices at the specified point. -/
def LocalAt (s : Places) (p : Site) (T : Array8 I J K L) : Prop :=
  ∀ u v, (s.a = p → u.a = v.a) → (s.b = p → u.b = v.b) →
    (s.c = p → u.c = v.c) → (s.d = p → u.d = v.d) →
    (s.e = p → u.e = v.e) → (s.f = p → u.f = v.f) →
    (s.g = p → u.g = v.g) → (s.h = p → u.h = v.h) → T u = T v

def paired [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L] :
    Array8 I J K L :=
  fun i => if i.a = i.b ∧ i.c = i.d ∧ i.e = i.f ∧ i.g = i.h then 1 else 0

def CircleSites (s : Places) : Prop :=
  OnCircle s.a ∧ OnCircle s.b ∧ OnCircle s.c ∧ OnCircle s.d ∧
  OnCircle s.e ∧ OnCircle s.f ∧ OnCircle s.g ∧ OnCircle s.h

/-- Independent pairs of equal labels, a binary sum, transport of the individual
indices and a shared finite label for two local maps. -/
def PortPrices : Prop :=
  ∀ (I J K L : Type) [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [Nonempty I] [Nonempty J] [Nonempty K] [Nonempty L]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L],
    let a := Real.logb 2 (Fintype.card I)
    let b := Real.logb 2 (Fintype.card J)
    let c := Real.logb 2 (Fintype.card K)
    let d := Real.logb 2 (Fintype.card L)
    ∃ H : Places → Array8 I J K L → ℝ,
      (∀ s, H s 0 = 0) ∧
      (∀ s, H s paired =
        separation s.a s.b * a + separation s.c s.d * b +
        separation s.e s.f * c + separation s.g s.h * d) ∧
      (∀ s, CircleSites s → ∀ U V, H s (U + V) ≤ max (H s U) (H s V) + 8) ∧
      (∀ s t T, H s T ≤ H t T +
        (separation s.a t.a + separation s.b t.b) * a +
        (separation s.c t.c + separation s.d t.d) * b +
        (separation s.e t.e + separation s.f t.f) * c +
        (separation s.g t.g + separation s.h t.h) * d) ∧
      (∀ s p q (r : ℕ), 0 < r → ∀ U V : Fin r → Array8 I J K L,
        (∀ i, LocalAt s p (U i)) → (∀ i, LocalAt s q (V i)) →
        H s (fun j => ∑ i, U i j * V i j) ≤ separation p q * Real.logb 2 r)

lemma onCircle_neg {u : Site} (hu : OnCircle u) : OnCircle (-u) := by
  change (-u.1)^2 + (-u.2)^2 = 1
  simpa only [neg_sq] using (show u.1^2 + u.2^2 = 1 from hu)

lemma antipodes {u : Site} (hu : OnCircle u) : separation u (-u) = 2 := by
  simpa [hub] using separation_hubs 1 (by norm_num) hu


end Geo

namespace Geo

/-- Only the first two pairs carry a nontrivial index in a rectangular crossing. -/
noncomputable def crossPrice (m n l : ℝ) (u v x : Site) : ℝ :=
  separation x (-x) * l +
  (separation u x + separation (-u) (-x)) * m +
  (separation v x + separation (-v) (-x)) * n

set_option maxHeartbeats 1200000 in
lemma crossing_of_ports (prices : PortPrices)
    {t w r : ℕ} (ht : 0 < t) (hw : 0 < w) (hr : 0 < r) (hc : Crossing t w r)
    (u v x y : Site) (hu : OnCircle u) (hv : OnCircle v) :
    let m := Real.logb 2 t
    let n := Real.logb 2 w
    let l := Real.logb 2 r
    2*(m+n) ≤ max (crossPrice m n l u v x) (crossPrice m n l (-u) v y) + 8 := by
  let : NeZero t := ⟨ht.ne'⟩
  let : NeZero w := ⟨hw.ne'⟩
  obtain ⟨E, F, P, Q, h⟩ := hc
  let Z := Eight (Fin t) (Fin w) (Fin 1) (Fin 1)
  obtain ⟨H, -, hwires, hadd, hmove, htwo⟩ :=
    prices (Fin t) (Fin w) (Fin 1) (Fin 1)
  simp only [Fintype.card_fin, Nat.cast_one, Real.logb_one, mul_zero, add_zero] at hwires hmove
  let s : Places := ⟨u, -u, v, -v, u, -u, v, -v⟩
  let sx : Places := ⟨x, -x, x, -x, x, -x, x, -x⟩
  let sy : Places := ⟨-y, y, y, -y, -y, y, y, -y⟩
  let U (l : Fin r) (j : Z) := E l j.a j.c
  let V (l : Fin r) (j : Z) := P j.d l j.b
  let W (l : Fin r) (j : Z) := F l j.b j.c
  let T (l : Fin r) (j : Z) := Q j.d l j.a
  let X : Z → ℂ := fun j => ∑ l, U l j * V l j
  let Y : Z → ℂ := fun j => ∑ l, W l j * T l j
  have he : (paired : Z → ℂ) = X + Y := by
    funext j
    have hj := h j.d j.b j.a j.c
    simp only [Pi.add_apply, X, Y, U, V, W, T]
    simp only [mul_comm] at hj
    rw [← hj]
    simp [paired, Subsingleton.elim j.e j.f, Subsingleton.elim j.g j.h, and_comm, eq_comm]
  have hx : H sx X ≤ separation x (-x) * Real.logb 2 r := by
    apply htwo sx x (-x) r hr U V
    · intro l i j ha _ hc' _ _ _ _ _
      simp only [U, ha rfl, hc' rfl]
    · intro l i j _ hb _ hd _ _ _ _
      simp only [V, hb rfl, hd rfl]
  have hy : H sy Y ≤ separation y (-y) * Real.logb 2 r := by
    apply htwo sy y (-y) r hr W T
    · intro l i j _ hb hc' _ _ _ _ _
      simp only [W, hb rfl, hc' rfl]
    · intro l i j ha _ _ hd _ _ _ _
      simp only [T, ha rfl, hd rfl]
  have hs : CircleSites s :=
    ⟨hu,onCircle_neg hu,hv,onCircle_neg hv,hu,onCircle_neg hu,hv,onCircle_neg hv⟩
  have hl : H s (X + Y) = 2 * (Real.logb 2 t + Real.logb 2 w) := by
    rw [← he, hwires]
    simp only [s, antipodes hu, antipodes hv]
    ring
  dsimp only
  rw [← hl]
  refine (hadd s hs X Y).trans (add_le_add_left (max_le_max ?_ ?_) 8)
  · apply (hmove s sx X).trans
    simp only [s, sx, crossPrice]
    linarith only [hx]
  · apply (hmove s sy Y).trans
    simp only [s, sy, crossPrice, neg_neg]
    linarith only [hy]

lemma crossPrice_lt {u v p : Site} (hu : OnCircle u) (hv : OnCircle v)
    (hp : OnCircle p) (halign : 80 * pairing u p + 39 * pairing v p = 89)
    {s l : ℝ} (hs : 100000 ≤ s) (hl : l ≤ 84*s) :
    crossPrice (80*s) (39*s) l u v (hub (1/100) p) < 2*(80*s+39*s) - 8 := by
  unfold crossPrice
  simp only [separation_neg, separation_hubs (1/100) (by norm_num) hp]
  have hs' : 0 ≤ s := by linarith only [hs]
  linarith only [hs, hl, mul_le_mul_of_nonneg_right (separation_le (1/100) hu hp) hs',
    mul_le_mul_of_nonneg_right (separation_le (1/100) hv hp) hs',
    congrArg (fun a => s*a) halign]

theorem rectangular_cost (prices : PortPrices) (k r : ℕ) (hk : 2 ≤ k)
    (hs : 100000 ≤ Real.logb 2 k) (hr : 0 < r) (H : Crossing (k^80) (k^39) r) :
    k^84 < r := by
  have hk' : 0 < k := by omega
  let u : Site := (1,0)
  let v : Site := (0,1)
  let p : Site := (80/89,39/89)
  let z : Site := (-80/89,39/89)
  have hu : OnCircle u := by norm_num [OnCircle,u]
  have hv : OnCircle v := by norm_num [OnCircle,v]
  have hp : OnCircle p := by norm_num [OnCircle,p]
  have hz : OnCircle z := by norm_num [OnCircle,z]
  have ha : 80 * pairing u p + 39 * pairing v p = 89 := by norm_num [pairing,u,v,p]
  have hb : 80 * pairing (-u) z + 39 * pairing v z = 89 := by norm_num [pairing,u,v,z]
  have h : 84 * Real.logb 2 k < Real.logb 2 r := by
    by_contra! hl
    have ht := crossing_of_ports prices (by positivity) (by positivity) hr H
      u v (hub (1/100) p) (hub (1/100) z) hu hv
    simp only [Nat.cast_pow, Real.logb_pow] at ht
    norm_num at ht
    exact (not_lt.mpr ht) (by
      rw [← lt_sub_iff_add_lt]
      exact max_lt (crossPrice_lt hu hv hp ha hs hl)
        (crossPrice_lt (onCircle_neg hu) hv hz hb hs hl))
  suffices hh : (k:ℝ)^84 < (r:ℝ) by exact_mod_cast hh
  apply (Real.logb_lt_logb_iff (b := 2) (by norm_num) (by positivity) (by positivity)).mp
  rw [Real.logb_pow]
  norm_num
  exact h

end Geo

namespace Geo
lemma large_log : ∃ B : ℕ, ∀ k ≥ B, 100000 ≤ Real.logb 2 (k : ℝ) := by
  obtain ⟨B,hB⟩ := exists_nat_ge ((2:ℝ) ^ (100000:ℕ))
  refine ⟨B,?_⟩
  intro k hk
  have hp : 0 < (2:ℝ)^(100000:ℕ) := pow_pos (by norm_num) _
  have h : (2:ℝ)^(100000:ℕ) ≤ k := hB.trans (by exact_mod_cast hk)
  have hl := Real.logb_le_logb_of_le (b:=2) (by norm_num) hp h
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hl
  simpa only [mul_one,Nat.cast_ofNat] using hl


theorem crossing_of_prices (P : PortPrices) : CrossingBound := by
  obtain ⟨N,hN⟩ := large_log
  refine ⟨max 2 N,?_⟩
  intro k hk r hr H
  exact rectangular_cost P k r (by omega) (hN k (by omega)) hr H

end Geo
/- ---------- EightSlots ---------- -/
section
namespace Geo

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

noncomputable section
abbrev Plane2 := EuclideanSpace ℝ (Fin 2)
abbrev Slot := ((Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2))

def pt (u : Site) : Plane2 := !₂[u.1,u.2]

lemma pt_distance (u v : Site) : dist (pt u) (pt v) = separation u v := by
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, pt, separation, Real.dist_eq]

lemma pt_circle {x : Site} (hx : OnCircle x) : dist (pt x) 0 ≤ 1 := by
  have he : pt (0,0) = 0 := by ext i; fin_cases i <;> simp [pt]
  rw [← he, pt_distance]
  simp [separation,show x.1 ^ 2 + x.2 ^ 2 = 1 from hx]

def positions (s : Places) : Slot → Plane2 :=
  Sum.elim (Sum.elim ![pt s.a,pt s.b] ![pt s.c,pt s.d])
    (Sum.elim ![pt s.e,pt s.f] ![pt s.g,pt s.h])

lemma pos_circle {s : Places} (hc : CircleSites s) : ∀ i, dist (positions s i) 0 ≤ 1 := by
  rcases hc with ⟨ha,hb,hc,hd,he,hf,hg,hh⟩
  rintro ((i|i)|(i|i)) <;> fin_cases i <;> apply pt_circle <;> assumption

abbrev lens (I J K L : Type) : Slot → Type :=
  Sum.elim (Sum.elim (fun _ => I) (fun _ => J)) (Sum.elim (fun _ => K) (fun _ => L))

variable {I J K L : Type}

def unpack (x : ∀ i, lens I J K L i) : Eight I J K L :=
  ⟨x (.inl (.inl 0)), x (.inl (.inl 1)), x (.inl (.inr 0)), x (.inl (.inr 1)),
   x (.inr (.inl 0)), x (.inr (.inl 1)), x (.inr (.inr 0)), x (.inr (.inr 1))⟩

lemma depends_here (s : Places) (p : Site) (U : Array8 I J K L) (H : LocalAt s p U)
    (x y : ∀ i, lens I J K L i) (h : ∀ i, positions s i = pt p → x i = y i) :
    U (unpack x) = U (unpack y) := by
  apply H
  · intro e; exact h (.inl (.inl 0)) (congrArg pt e)
  · intro e; exact h (.inl (.inl 1)) (congrArg pt e)
  · intro e; exact h (.inl (.inr 0)) (congrArg pt e)
  · intro e; exact h (.inl (.inr 1)) (congrArg pt e)
  · intro e; exact h (.inr (.inl 0)) (congrArg pt e)
  · intro e; exact h (.inr (.inl 1)) (congrArg pt e)
  · intro e; exact h (.inr (.inr 0)) (congrArg pt e)
  · intro e; exact h (.inr (.inr 1)) (congrArg pt e)

variable [Fintype I] [Fintype J] [Fintype K] [Fintype L]

instance instLens (i : Slot) : Fintype (lens I J K L i) := by
  rcases i with ((i|i)|(i|i))
  · exact inferInstanceAs (Fintype I)
  · exact inferInstanceAs (Fintype J)
  · exact inferInstanceAs (Fintype K)
  · exact inferInstanceAs (Fintype L)

def asRaw (T : Array8 I J K L) : Raw.{0} Slot ℂ :=
  ⟨lens I J K L,instLens,fun i => T (unpack i)⟩

lemma port_move (P : SpectralPlacementPrices ℂ Plane2) (s t : Places)
    (T : Array8 I J K L) :
    P.price (asRaw T) (positions s) ≤ P.price (asRaw T) (positions t) +
        (separation s.a t.a + separation s.b t.b) * Real.logb 2 (Fintype.card I) +
        (separation s.c t.c + separation s.d t.d) * Real.logb 2 (Fintype.card J) +
        (separation s.e t.e + separation s.f t.f) * Real.logb 2 (Fintype.card K) +
        (separation s.g t.g + separation s.h t.h) * Real.logb 2 (Fintype.card L) := by
  have hh := P.transport (asRaw T) (positions s) (positions t)
  rw [Real.dist_eq] at hh
  have h := (le_abs_self _).trans hh
  simp only [Fintype.sum_sum_type,Fin.sum_univ_two] at h
  have d (a b : Site) := pt_distance a b
  simp only [asRaw,positions,Sum.elim_inl,Sum.elim_inr,Matrix.cons_val_zero,
    Matrix.cons_val_one,d,lens] at h
  rw [sub_le_iff_le_add'] at h
  simp only [add_mul,add_assoc] at h ⊢
  exact h

end
end Geo
end

/- ---------- HubReal ---------- -/
section
namespace Geo

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

/-- A wire may have unused auxiliary sites. The two endpoint maps are allowed
to act at the same site. -/
lemma hub_restricts {I J : Type} [Fintype I] [Fintype J] {r : ℕ}
    (σ : I → J) (loc : Fin 2 → J) (T : Raw.{0} I ℂ) (x₀ : ∀ i, T.Leg i)
    (U V : Fin r → ((i : I) → T.Leg i) → ℂ)
    (hu : ∀ l x y, (∀ i, σ i = loc 0 → x i = y i) → U l x = U l y)
    (hv : ∀ l x y, (∀ i, σ i = loc 1 → x i = y i) → V l x = V l y)
    (ht : ∀ x, T.coeff x = ∑ l, U l x * V l x) :
    (T.group σ).Restricts ((Raw.diagonal (Fin 2) ℂ (Fin r)).group loc) := by
  classical
  let W := (Raw.diagonal (Fin 2) ℂ (Fin r)).group loc
  let term (l : Fin r) (j : J) : W.Leg j := fun _ => l
  have hterm : W.coeff = Crossing.basisTensor term := by
    funext y
    change (∑ l : Fin r, if (fun k => y (loc k) ⟨k,rfl⟩) = (fun _ => l)
               then (1 : ℂ) else 0) = ∑ l, if y = term l then 1 else 0
    refine Finset.sum_congr rfl fun l _ => ?_
    have he : (fun k => y (loc k) ⟨k,rfl⟩) = (fun _ => l) ↔ y = term l := by
      constructor
      · intro h
        funext j k
        rcases k with ⟨k, rfl⟩
        exact congrFun h k
      · rintro rfl
        rfl
    simp only [he]
  change Crossing.IsRestriction (T.group σ).coeff W.coeff
  rw [hterm, Crossing.restriction_basisTensor_iff]
  let fill (j : J) (b : (T.group σ).Leg j) (i : I) : T.Leg i :=
    if h : σ i = j then b ⟨i,h⟩ else x₀ i
  let MU (j : J) (b : (T.group σ).Leg j) (a : W.Leg j) : ℂ :=
    if h : loc 0 = j then U (a ⟨0,h⟩) (fill j b) else 1
  let MV (j : J) (b : (T.group σ).Leg j) (a : W.Leg j) : ℂ :=
    if h : loc 1 = j then V (a ⟨1,h⟩) (fill j b) else 1
  refine ⟨fun j b a => MU j b a * MV j b a, fun x => ?_⟩
  let y (i : I) := x (σ i) ⟨i,rfl⟩
  have hf (j : J) (i : I) (hi : σ i = j) : y i = fill j (x j) i := by
    subst j
    simp [fill, y]
  change T.coeff y = _
  rw [ht]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.prod_mul_distrib]
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [Finset.prod_eq_single (loc 0)]
    · simp only [MU, dite_eq_left rfl]
      exact hu l _ _ (hf _)
    · intro j _ hj
      simp [MU, Ne.symm hj]
    · simp
  · rw [Finset.prod_eq_single (loc 1)]
    · simp only [MV, dite_eq_left rfl]
      exact hv l _ _ (hf _)
    · intro j _ hj
      simp [MV, Ne.symm hj]
    · simp

lemma hub_binary_ne : (Raw.diagonal (Fin 2) ℂ (Fin 2)).coeff ≠ 0 := by
  classical
  intro hzero
  have h := congrFun hzero (fun _ => (0 : Fin 2))
  have he (a : Fin 2) : (fun _ : Fin 2 => (0 : Fin 2)) = (fun _ => a) ↔ 0 = a :=
    ⟨fun h => congrFun h 0, by rintro rfl; rfl⟩
  change (Raw.diagonal (Fin 2) ℂ (Fin 2)).coeff (fun _ => (0 : Fin 2)) = (0 : ℂ) at h
  simp [Raw.diagonal, he] at h

/-- A decomposition with one rank label can be generated at two hubs, even
when some legs are unused by both maps or the tensor is zero. -/
theorem two_hub {I : Type} [Fintype I] {r : ℕ}
    (P : SpectralPlacementPrices ℂ (EuclideanSpace ℝ (Fin 2)))
    (s : I → EuclideanSpace ℝ (Fin 2)) (p q : EuclideanSpace ℝ (Fin 2)) (T : Raw.{0} I ℂ)
    (U V : Fin r → ((i : I) → T.Leg i) → ℂ) (hr : 0 < r)
    (hu : ∀ l x y, (∀ i, s i = p → x i = y i) → U l x = U l y)
    (hv : ∀ l x y, (∀ i, s i = q → x i = y i) → V l x = V l y)
    (ht : ∀ x, T.coeff x = ∑ l, U l x * V l x) :
    P.price T s ≤ dist p q * Real.logb 2 r := by
  classical
  by_cases hT : T.coeff = 0
  · rw [P.zero_tensor T hT]
    exact mul_nonneg dist_nonneg (Real.logb_nonneg (by norm_num) (by exact_mod_cast hr))
  obtain ⟨x₀, _⟩ : ∃ x, T.coeff x ≠ 0 := by
    by_contra! h
    exact hT (funext h)
  obtain ⟨a,b,hab⟩ := exists_pair_ne (EuclideanSpace ℝ (Fin 2))
  let sites := insert p (insert q (insert a (insert b (Finset.univ.image s))))
  let : Nontrivial (↥sites) :=
    ⟨⟨⟨a, by simp [sites]⟩, ⟨b, by simp [sites]⟩, fun h => hab (congrArg Subtype.val h)⟩⟩
  let : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  let e : (↥sites) ↪ EuclideanSpace ℝ (Fin 2) := ⟨Subtype.val, Subtype.val_injective⟩
  let σ : I → (↥sites) := fun i => ⟨s i, by simp [sites]⟩
  let loc : Fin 2 → (↥sites) := ![⟨p, by simp [sites]⟩, ⟨q, by simp [sites]⟩]
  have hres := hub_restricts σ loc T x₀ U V
    (fun l x y h => hu l x y (fun i hi => h i (Subtype.ext hi)))
    (fun l x y h => hv l x y (fun i hi => h i (Subtype.ext hi))) ht
  obtain ⟨φ, hc, hn⟩ := P.normalized_group e
  let c := P.price (Raw.diagonal (↥sites) ℂ (Fin 2)) e
  have hd : rawLogPrice φ c ((Raw.diagonal (Fin 2) ℂ (Fin 2)).group loc) = dist p q :=
    (hn loc _ hub_binary_ne).symm.trans (P.wire (e ∘ loc))
  have h := rawLogPrice_mono φ hc.le hres
  rw [rawLogPrice_group_diagonal, Fintype.card_fin, hd] at h
  exact (hn σ T hT).trans_le h

end Geo
end

/- ---------- AddReal ---------- -/
section
namespace Geo

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

/-- The two-summand inequality on fixed index spaces. -/
lemma log_price_add {I : Type} [Fintype I] [Nonempty I]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I ℂ → _ → Prop))
    {c : ℝ} (hc : 0 ≤ c) {A : I → Type} [∀ i, Fintype (A i)]
    (U V : ((i : I) → A i) → ℂ) :
    rawLogPrice φ c ⟨A, inferInstance, U + V⟩ ≤
      max (rawLogPrice φ c ⟨A, inferInstance, U⟩)
        (rawLogPrice φ c ⟨A, inferInstance, V⟩) + c := by
  by_cases hz : U + V = 0
  · rw [rawLogPrice_zero φ c _ hz]
    exact add_nonneg ((rawLogPrice_nonneg φ hc _).trans (le_max_left _ _)) hc
  let T : Fin 2 → ((i : I) → A i) → ℂ := ![U,V]
  have hs : ∑ j, T j = U + V := Fin.sum_univ_two T
  obtain ⟨j, _, hj⟩ := ordinary_sum_logb_le φ T (by rwa [hs]) hc
  rw [hs, Fintype.card_fin, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num), mul_one] at hj
  refine hj.trans (add_le_add_left ?_ _)
  fin_cases j
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- The binary diagonal can be sent from the origin to the occupied sites. -/
lemma diag_price_le (P : SpectralPlacementPrices ℂ (EuclideanSpace ℝ (Fin 2)))
    {J : Type} [Fintype J] (x : J → EuclideanSpace ℝ (Fin 2))
    (hx : ∀ j, dist (x j) 0 ≤ 1) (hj : Fintype.card J ≤ 8) :
    P.price (Raw.diagonal J ℂ (Fin 2)) x ≤ 8 := by
  have ht := P.transport (Raw.diagonal J ℂ (Fin 2)) x (fun _ => 0)
  rw [P.collapsed, Real.dist_eq, sub_zero] at ht
  calc
    _ ≤ _ := (le_abs_self _).trans ht
    _ ≤ ∑ _j : J, (1 : ℝ) := by
      refine Finset.sum_le_sum fun j _ => ?_
      simpa [Raw.diagonal, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using hx j
    _ ≤ 8 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact_mod_cast hj

/-- Ordinary sums cost at most eight additional bits for eight unit-ball positions.
Indices sharing a position are grouped before applying the normalization. -/
theorem price_add (P : SpectralPlacementPrices ℂ (EuclideanSpace ℝ (Fin 2)))
    {I : Type} [Fintype I] (s : I → EuclideanSpace ℝ (Fin 2))
    (hs : ∀ i, dist (s i) 0 ≤ 1) (hi : Fintype.card I = 8)
    {A : I → Type} [∀ i, Fintype (A i)] (U V : ((i : I) → A i) → ℂ) :
    P.price ⟨A, inferInstance, U + V⟩ s ≤
      max (P.price ⟨A, inferInstance, U⟩ s) (P.price ⟨A, inferInstance, V⟩ s) + 8 := by
  classical
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  let σ := Set.rangeFactorization s
  let x : Set.range s ↪ EuclideanSpace ℝ (Fin 2) := ⟨Subtype.val, Subtype.val_injective⟩
  rcases subsingleton_or_nontrivial (Set.range s) with h | h
  · obtain ⟨i⟩ := ‹Nonempty I›
    have he : s = fun _ => s i := funext fun j =>
      congrArg (fun a => x a) (Subsingleton.elim (σ j) (σ i))
    rw [he, P.collapsed, P.collapsed, P.collapsed]
    norm_num
  have hx (j : Set.range s) : dist (x j) 0 ≤ 1 := by
    rcases j with ⟨_, i, rfl⟩
    exact hs i
  have hd := diag_price_le P x hx ((Fintype.card_range_le s).trans_eq hi)
  obtain ⟨φ, hc, hh⟩ := P.normalized_group x
  let ψ := groupSpectralPoint σ Set.rangeFactorization_surjective φ
  let c := P.price (Raw.diagonal (Set.range s) ℂ (Fin 2)) x
  have he (T : Raw.{0} I ℂ) : P.price T s = rawLogPrice ψ c T := by
    by_cases hz : T.coeff = 0
    · rw [P.zero_tensor _ hz, rawLogPrice_zero _ _ _ hz]
    exact hh σ T hz
  rw [he, he, he]
  exact (log_price_add ψ hc.le U V).trans (add_le_add_right hd _)

end Geo
end

/- ---------- WiresReal ---------- -/
section
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

namespace Geo
noncomputable section

/-- Extra unoccupied sites allow the same normalization even in the collapsed case. -/
lemma cover_places {A X : Type} [Fintype A] [Nontrivial X] (x : A → X) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nontrivial J) (y : J ↪ X) (σ : A → J), x = y ∘ σ := by
  classical
  obtain ⟨p, q, hpq⟩ := exists_pair_ne X
  let s := insert p (insert q (Finset.univ.image x))
  have h : Nontrivial ↥s :=
    ⟨⟨⟨p, by simp [s]⟩, ⟨q, by simp [s]⟩, fun he => hpq (congrArg Subtype.val he)⟩⟩
  exact ⟨↥s, inferInstance, h, ⟨Subtype.val, Subtype.val_injective⟩,
    fun i => ⟨x i, by simp [s]⟩, rfl⟩

def wsplit {A B : Type} (X : Raw.{0} A ℂ) (Y : Raw.{0} B ℂ) : Raw.{0} (A ⊕ B) ℂ where
  Leg := Sum.elim X.Leg Y.Leg
  finiteLeg := fun i => match i with
    | .inl a => X.finiteLeg a
    | .inr b => Y.finiteLeg b
  coeff := fun x => X.coeff (fun i => x (.inl i)) * Y.coeff (fun j => x (.inr j))

lemma wsplit_ne {A B : Type} (X : Raw.{0} A ℂ) (Y : Raw.{0} B ℂ)
    (hx : X.coeff ≠ 0) (hy : Y.coeff ≠ 0) : (wsplit X Y).coeff ≠ 0 := by
  obtain ⟨u, hu⟩ := Function.ne_iff.mp hx
  obtain ⟨v, hv⟩ := Function.ne_iff.mp hy
  let z : ∀ i, (wsplit X Y).Leg i := fun i => match i with
    | .inl a => u a
    | .inr b => v b
  intro e
  exact mul_ne_zero (show X.coeff u ≠ 0 from hu) (show Y.coeff v ≠ 0 from hv) (congrFun e z)

lemma wsplit_group {A B J : Type} [Fintype A] [Fintype B] [Fintype J] [Nonempty J]
    (X : Raw.{0} A ℂ) (Y : Raw.{0} B ℂ) (σ : A ⊕ B → J) :
    ofRaw ((wsplit X Y).group σ) =
      ofRaw ((X.group (σ ∘ Sum.inl)).mul (Y.group (σ ∘ Sum.inr))) := by
  let S := (wsplit X Y).group σ
  let U := X.group (σ ∘ Sum.inl)
  let V := Y.group (σ ∘ Sum.inr)
  let fst (j : J) (x : S.Leg j) : U.Leg j := fun t => x ⟨.inl t.1, t.2⟩
  let snd (j : J) (x : S.Leg j) : V.Leg j := fun t => x ⟨.inr t.1, t.2⟩
  let join (j : J) (x : U.Leg j × V.Leg j) : S.Leg j := fun t => match t with
    | ⟨.inl a,h⟩ => x.1 ⟨a,h⟩
    | ⟨.inr b,h⟩ => x.2 ⟨b,h⟩
  let e (j : J) : S.Leg j ≃ (U.mul V).Leg j := {
    toFun := fun x => (fst j x, snd j x)
    invFun := join j
    left_inv := by
      intro x
      funext ⟨k,h⟩
      cases k <;> rfl
    right_inv := by
      intro y
      apply Prod.ext <;> funext ⟨k,h⟩ <;> rfl }
  exact ofRaw_eq_iff.mpr (Raw.reindex_equivalent e (by intro x; rfl))

lemma wsplit_price {A B Z : Type} [Fintype A] [Fintype B] [MetricSpace Z] [Nontrivial Z]
    (P : SpectralPlacementPrices ℂ Z) (X : Raw.{0} A ℂ) (Y : Raw.{0} B ℂ)
    (hx : X.coeff ≠ 0) (hy : Y.coeff ≠ 0) (x : A ⊕ B → Z) :
    P.price (wsplit X Y) x =
      P.price X (x ∘ Sum.inl) + P.price Y (x ∘ Sum.inr) := by
  obtain ⟨J, hJ, hnJ, y, σ, rfl⟩ := cover_places x
  obtain ⟨φ, _, hp⟩ := P.normalized_group y
  change P.price _ (y ∘ σ) =
    P.price X (y ∘ (σ ∘ Sum.inl)) + P.price Y (y ∘ (σ ∘ Sum.inr))
  rw [hp σ _ (wsplit_ne X Y hx hy), hp _ X hx, hp _ Y hy, wsplit_group]
  exact rawLogPrice_mul φ _ _ _
    ((X.group_ne_zero_iff _).mpr hx) ((Y.group_ne_zero_iff _).mpr hy)

lemma wire_coeff (I : Type) [Fintype I] [DecidableEq I] (x : Fin 2 → I) :
    (Raw.diagonal (Fin 2) ℂ I).coeff x = if x 0 = x 1 then 1 else 0 := by
  rw [Raw.diagonal_coeff_at (K := ℂ) (1 : Fin 2) x]
  congr 1
  exact propext ⟨fun h => h 0, fun h i => by fin_cases i <;> first | exact h | rfl⟩

lemma wire_ne (I : Type) [Fintype I] [Nonempty I] :
    (Raw.diagonal (Fin 2) ℂ I).coeff ≠ 0 := by
  classical
  intro he
  let i := Classical.arbitrary I
  have e := congrFun he (fun _ => i)
  change (Raw.diagonal (Fin 2) ℂ I).coeff (fun _ => i) = (0 : ℂ) at e
  simp [wire_coeff] at e

lemma wire_price {Z : Type} [MetricSpace Z] [Nontrivial Z]
    (P : SpectralPlacementPrices ℂ Z) (I : Type) [Fintype I] [Nonempty I] (x : Fin 2 → Z) :
    P.price (Raw.diagonal (Fin 2) ℂ I) x = dist (x 0) (x 1) * Real.logb 2 (Fintype.card I) := by
  rw [← P.wire x]
  obtain ⟨J, hJ, hnJ, y, σ, rfl⟩ := cover_places x
  obtain ⟨φ, _, hp⟩ := P.normalized_group y
  rw [hp σ _ (wire_ne I), hp σ _ (wire_ne (Fin 2))]
  exact rawLogPrice_group_diagonal φ σ _ (α := I)

def fourWires (I J K L : Type) [Fintype I] [Fintype J] [Fintype K] [Fintype L] :
    Raw.{0} ((Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2)) ℂ :=
  wsplit (wsplit (Raw.diagonal (Fin 2) ℂ I) (Raw.diagonal (Fin 2) ℂ J))
    (wsplit (Raw.diagonal (Fin 2) ℂ K) (Raw.diagonal (Fin 2) ℂ L))

lemma fourWires_price (P : SpectralPlacementPrices ℂ (EuclideanSpace ℝ (Fin 2)))
    (I J K L : Type) [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [Nonempty I] [Nonempty J] [Nonempty K] [Nonempty L]
    (x : ((Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2)) → EuclideanSpace ℝ (Fin 2)) :
    P.price (fourWires I J K L) x =
      dist (x (.inl (.inl 0))) (x (.inl (.inl 1))) * Real.logb 2 (Fintype.card I) +
      dist (x (.inl (.inr 0))) (x (.inl (.inr 1))) * Real.logb 2 (Fintype.card J) +
      dist (x (.inr (.inl 0))) (x (.inr (.inl 1))) * Real.logb 2 (Fintype.card K) +
      dist (x (.inr (.inr 0))) (x (.inr (.inr 1))) * Real.logb 2 (Fintype.card L) := by
  unfold fourWires
  rw [wsplit_price P _ _ (wsplit_ne _ _ (wire_ne I) (wire_ne J))
    (wsplit_ne _ _ (wire_ne K) (wire_ne L)), wsplit_price P _ _ (wire_ne I) (wire_ne J),
    wsplit_price P _ _ (wire_ne K) (wire_ne L)]
  simp only [wire_price, Function.comp_apply, add_assoc]

end
end Geo
end

/- ---------- PlaneLink ---------- -/
section
/-! Adapters for the actual upstream structures (ported to Lean 4.33.1).
Neither of the two deep existence/theorem inputs is postulated globally.
-/

namespace Geo
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

lemma raw_eq {I : Type} {A : I → Type} (f g : ∀ i, Fintype (A i))
    (T U : ((i : I) → A i) → ℂ) (h : ∀ x, T x = U x) :
    (⟨A,f,T⟩ : Raw.{0} I ℂ) = ⟨A,g,U⟩ := by
  rw [funext h,Subsingleton.elim f g]

lemma wire_eight {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
    (a : Fin 2 → I) (b : Fin 2 → J) (c : Fin 2 → K) (d : Fin 2 → L) :
    (if a 0 = a 1 ∧ b 0 = b 1 ∧ c 0 = c 1 ∧ d 0 = d 1 then (1:ℂ) else 0) =
    ((Raw.diagonal (Fin 2) ℂ I).coeff a * (Raw.diagonal (Fin 2) ℂ J).coeff b) *
    ((Raw.diagonal (Fin 2) ℂ K).coeff c * (Raw.diagonal (Fin 2) ℂ L).coeff d) := by
  rw [Geo.wire_coeff I,Geo.wire_coeff J,Geo.wire_coeff K,Geo.wire_coeff L]
  by_cases h : a 0 = a 1 <;> by_cases i : b 0 = b 1 <;>
    by_cases j : c 0 = c 1 <;> by_cases l : d 0 = d 1 <;> simp [h,i,j,l]

set_option maxHeartbeats 1400000 in
lemma raw_paired (I J K L : Type) [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L] :
    asRaw (paired : Array8 I J K L) = fourWires I J K L := by
  apply raw_eq (A:=lens I J K L)
  intro x
  exact wire_eight (I:=I) (J:=J) (K:=K) (L:=L)
    (fun i => x (.inl (.inl i))) (fun i => x (.inl (.inr i)))
    (fun i => x (.inr (.inl i))) (fun i => x (.inr (.inr i)))

theorem ports_of_plane (P : SpectralPlacementPrices ℂ Plane2) : PortPrices := by
  intro I J K L _ _ _ _ _ _ _ _ _ _ _ _
  refine ⟨fun s T => P.price (asRaw T) (positions s),?_,?_,?_,?_,?_⟩
  · intro s
    exact P.zero_tensor (asRaw (0 : Array8 I J K L)) rfl (positions s)
  · intro s
    change P.price (asRaw (paired : Array8 I J K L)) (positions s) = _
    rw [raw_paired I J K L,fourWires_price]
    simp only [positions,Sum.elim_inl,Sum.elim_inr,Matrix.cons_val_zero,
      Matrix.cons_val_one,pt_distance]
  · intro s hc U V
    exact price_add P (positions s) (pos_circle hc)
      (by simp [Slot]) (A := lens I J K L)
      (fun x => U (unpack x)) (fun x => V (unpack x))
  · exact port_move P
  · intro s p q r hr U V hu hv
    rw [← pt_distance]
    exact two_hub P (positions s) (pt p) (pt q)
      (asRaw (fun j => ∑ i, U i j * V i j))
      (fun l x => U l (unpack x)) (fun l x => V l (unpack x)) hr
      (fun l => depends_here s p (U l) (hu l))
      (fun l => depends_here s q (V l) (hv l)) (fun _ => rfl)

end Geo
end


namespace Geo
open OAI.LinearAlgebra.SpectralBooks

theorem bound_from_plane (P : SpectralPlacementPrices ℂ Plane2) : CrossingBound :=
  crossing_of_prices (ports_of_plane P)

/-- The geometric input for the tensor argument. No direct-sum statement is imported. -/
theorem proven_crossing : CrossingBound := by
  obtain ⟨plane, _⟩ := matrix_spectral_plane ℂ
  exact bound_from_plane plane

end Geo
