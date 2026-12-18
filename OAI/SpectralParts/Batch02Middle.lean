module
-- Split at an original section boundary. See NOTICE and audit/line-limits.md.
public import OAI.SpectralParts.Batch02First

@[expose] public section
-- PART OAI.SpectralParts.P04
section


-- MODULE OAI.Fused.B0008
section
-- SOURCE OAI.Geometry.HyperbolicGroups.Budget
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction
namespace SparsePattern
open scoped BigOperators

/-- Independent table entry types, with their coordinate supports and critical costs.
The table model of Sections 2 and 4 is a concrete instance. -/
structure Pattern (F R : Type*) [Fintype F] [Fintype R] where
  support : R → Finset F
  cost : R → ℤ
  nonneg : ∀ r, 0 ≤ cost r

variable {F R : Type*} [Fintype F] [Fintype R] [DecidableEq F]

namespace Pattern

def exponent (P : Pattern F R) (W : Finset F) : ℤ :=
  W.card - ∑ r, if P.support r ⊆ W then P.cost r else 0

lemma exponent_submodular (P : Pattern F R) (S T : Finset F) :
    P.exponent (S ∪ T) + P.exponent (S ∩ T) ≤ P.exponent S + P.exponent T := by
  classical
  have hcost : (∑ r, if P.support r ⊆ S then P.cost r else 0) +
      (∑ r, if P.support r ⊆ T then P.cost r else 0) ≤
      (∑ r, if P.support r ⊆ S ∪ T then P.cost r else 0) +
      (∑ r, if P.support r ⊆ S ∩ T then P.cost r else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro r _
    by_cases hS : P.support r ⊆ S <;> by_cases hT : P.support r ⊆ T
    · simp [hS, hT, Finset.subset_union_left.trans' hS, Finset.subset_inter hS hT]
    · have hu : P.support r ⊆ S ∪ T := hS.trans Finset.subset_union_left
      have hi : ¬P.support r ⊆ S ∩ T := fun h => hT (h.trans Finset.inter_subset_right)
      simp [hS, hT, hu, hi]
    · have hu : P.support r ⊆ S ∪ T := hT.trans Finset.subset_union_right
      have hi : ¬P.support r ⊆ S ∩ T := fun h => hS (h.trans Finset.inter_subset_left)
      simp [hS, hT, hu, hi]
    · have hi : ¬P.support r ⊆ S ∩ T := fun h => hS (h.trans Finset.inter_subset_left)
      simp only [hS, hT, hi, ite_false, add_zero]
      split_ifs <;> simp [P.nonneg]
  have hc : ((S ∪ T).card : ℤ) + (S ∩ T).card = S.card + T.card := by
    exact_mod_cast Finset.card_union_add_card_inter S T
  unfold exponent
  linarith

lemma exponent_eq_card (P : Pattern F R) (I : Finset F)
    (hI : ∀ r, ¬P.support r ⊆ I) : P.exponent I = I.card := by
  simp [exponent, hI]

/-- The maximal critical closure in Section 4. The conclusions retain a full
unit integer margin, not merely strictness. -/
theorem critical_closure (P : Pattern F R) (I : Finset F) (e : F)
    (he : e ∉ I) (hI : P.exponent I = I.card)
    (hbudget : ∀ W, I ⊆ W → (I.card : ℤ) ≤ P.exponent W)
    (htest : ∀ W, insert e I ⊆ W → ((insert e I).card : ℤ) ≤ P.exponent W) :
    ∃ U : Finset F, I ⊆ U ∧ P.exponent U = I.card ∧ e ∉ U ∧
      ∀ V : Finset F, V.Nonempty → Disjoint V U →
        1 ≤ P.exponent (U ∪ V) - P.exponent U := by
  classical
  let B : Finset (Finset F) := Finset.univ.filter (fun U => I ⊆ U ∧ P.exponent U = I.card)
  have hmem : I ∈ B := by simp [B, hI]
  obtain ⟨U, hU, hmax⟩ := B.exists_max_image Finset.card ⟨I, hmem⟩
  have hU' : I ⊆ U ∧ P.exponent U = I.card := (Finset.mem_filter.mp hU).2
  refine ⟨U, hU'.1, hU'.2, ?_, ?_⟩
  · intro heU
    have hh := htest U (Finset.insert_subset heU hU'.1)
    rw [Finset.card_insert_of_notMem he, Nat.cast_add, Nat.cast_one, hU'.2] at hh
    omega
  · intro V hV hd
    have hsub : I ⊆ U ∪ V := hU'.1.trans Finset.subset_union_left
    have hb := hbudget (U ∪ V) hsub
    have hne : P.exponent (U ∪ V) ≠ (I.card : ℤ) := by
      intro heq
      have hm : U ∪ V ∈ B := by simp [B, hsub, heq]
      have hm' := hmax (U ∪ V) hm
      have hc : (U ∪ V).card = U.card + V.card :=
        Finset.card_union_of_disjoint hd.symm
      have hv := Finset.card_pos.mpr hV
      omega
    rw [hU'.2]
    omega

end Pattern
end SparsePattern


end HyperbolicObstruction
end
end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.StarBudget
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction
namespace SparsePattern.Pattern
open scoped BigOperators
variable {F R B : Type*} [Fintype F] [Fintype R] [Fintype B] [DecidableEq F]
  (P : SparsePattern.Pattern F R)

/-- Cost of the unconditioned entries of one star branch supported in A∪V. -/
def branchCost (U A V : Finset F) : ℤ :=
  ∑ r, if P.support r ⊆ A ∪ V ∧ ¬P.support r ⊆ U then P.cost r else 0

/-- Exact critical exponent of a star-coordinate subset. Central coordinates
are counted once, and outside coordinates separately in each branch. -/
def starExponent (U A : Finset F) (V : B → Finset F) : ℤ :=
  P.exponent A + ∑ j, ((V j).card - P.branchCost U A (V j))

lemma branchCost_mono {U A A' V : Finset F} (hA : A ⊆ A') :
    P.branchCost U A V ≤ P.branchCost U A' V := by
  classical
  apply Finset.sum_le_sum
  intro r _
  by_cases h : P.support r ⊆ A ∪ V ∧ ¬P.support r ⊆ U
  · have h' : P.support r ⊆ A' ∪ V ∧ ¬P.support r ⊆ U :=
      ⟨h.1.trans (Finset.union_subset_union_left hA), h.2⟩
    simp [h, h']
  · simp only [h, ↓reduceIte]
    split_ifs <;> simp [P.nonneg]

lemma increment_eq {U V : Finset F} (hd : Disjoint U V) :
    P.exponent (U ∪ V) - P.exponent U = (V.card : ℤ) - P.branchCost U U V := by
  classical
  have hc : ((U ∪ V).card : ℤ) = U.card + V.card := by
    exact_mod_cast Finset.card_union_of_disjoint hd
  have he : (∑ r, if P.support r ⊆ U ∪ V then P.cost r else 0) =
      (∑ r, if P.support r ⊆ U then P.cost r else 0) + P.branchCost U U V := by
    rw [branchCost, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hu : P.support r ⊆ U
    · simp [hu, hu.trans Finset.subset_union_left]
    · simp [hu]
  unfold exponent
  rw [hc, he]
  ring

lemma starExponent_lower {U A : Finset F} {V : B → Finset F} (hA : A ⊆ U)
    (hd : ∀ j, Disjoint U (V j)) :
    P.exponent A + ∑ j, (P.exponent (U ∪ V j) - P.exponent U) ≤ P.starExponent U A V := by
  unfold starExponent
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro j _
  rw [P.increment_eq (hd j)]
  exact sub_le_sub_left (P.branchCost_mono hA) _

lemma branchCost_empty {U V : Finset F} (hd : Disjoint U V)
    (hne : ∀ r, (P.support r).Nonempty) :
    P.branchCost U ∅ V = ∑ r, if P.support r ⊆ V then P.cost r else 0 := by
  classical
  apply Finset.sum_congr rfl
  intro r _
  simp only [Finset.empty_union]
  by_cases hv : P.support r ⊆ V
  · have hu : ¬P.support r ⊆ U := by
      intro hu
      obtain ⟨x,hx⟩ := hne r
      exact Finset.disjoint_left.mp hd (hu hx) (hv hx)
    simp [hv, hu]
  · simp [hv]

lemma starExponent_empty {U : Finset F} {V : B → Finset F}
    (hd : ∀ j, Disjoint U (V j)) (hne : ∀ r, (P.support r).Nonempty) :
    P.starExponent U ∅ V = ∑ j, P.exponent (V j) := by
  have hp : P.exponent ∅ = 0 := by
    unfold exponent
    simp only [Finset.card_empty, Nat.cast_zero, Finset.subset_empty]
    have ht (r : R) : P.support r ≠ ∅ := Finset.nonempty_iff_ne_empty.mp (hne r)
    simp [ht]
  unfold starExponent
  rw [hp, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  rw [P.branchCost_empty (hd j) hne]
  rfl

/-- Extension overlaps retain at least one full integer of critical margin. -/
lemma extension_margin {U : Finset F} {V : B → Finset F}
    (hd : ∀ j, Disjoint U (V j)) (ha : ∃ j, (V j).Nonempty)
    (gap : ∀ W, W.Nonempty → Disjoint U W → 1 ≤ P.exponent (U ∪ W) - P.exponent U) :
    1 ≤ ∑ j, ((V j).card - P.branchCost U U (V j)) := by
  classical
  have hnon (j : B) : 0 ≤ (V j).card - P.branchCost U U (V j) := by
    rw [← P.increment_eq (hd j)]
    by_cases hv : (V j).Nonempty
    · exact (gap _ hv (hd j)).trans' (by norm_num)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hv, Finset.union_empty, sub_self]
  obtain ⟨j,hj⟩ := ha
  have hh := gap _ hj (hd j)
  rw [P.increment_eq (hd j)] at hh
  exact hh.trans (Finset.single_le_sum (fun i _ => hnon i) (Finset.mem_univ j))

/-- The leaf overlap margin, including the separate A=∅ case. The `active`
assumption records that W is a union of supports of shared entries, rather than
an arbitrary nonempty collection of coordinates. -/
theorem leaf_margin {U A : Finset F} {V : B → Finset F} {e : F}
    (hA : A ⊆ U) (hd : ∀ j, Disjoint U (V j))
    (budget : ∀ W : Finset F, (min 2 W.card : ℕ) ≤ P.exponent W)
    (supports : ∀ r, 3 ≤ (P.support r).card)
    (gap : ∀ W, W.Nonempty → Disjoint U W → 1 ≤ P.exponent (U ∪ W) - P.exponent U)
    (active : A = ∅ → (∃ j, (V j).Nonempty) ∧ ∀ j, (V j).Nonempty → 3 ≤ (V j).card) :
    1 ≤ P.starExponent U A V - ∑ j, if e ∈ V j then (1 : ℤ) else 0 := by
  classical
  by_cases hA0 : A = ∅
  · subst A
    have hne : ∀ r, (P.support r).Nonempty := fun r => Finset.card_pos.mp (by have := supports r; omega)
    rw [P.starExponent_empty hd hne, ← Finset.sum_sub_distrib]
    obtain ⟨⟨j,hj⟩, hv⟩ := active rfl
    have hlo (i : B) : 0 ≤ P.exponent (V i) - (if e ∈ V i then 1 else 0) := by
      have hh := budget (V i)
      by_cases hi : (V i).Nonempty
      · have hc := hv i hi
        have hm : min 2 (V i).card = 2 := by omega
        rw [hm] at hh
        split_ifs <;> omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hi] at hh ⊢
        simp only [Finset.notMem_empty, ↓reduceIte, sub_zero]
        simpa using hh
    have hc := hv j hj
    have hh := budget (V j)
    have hm : min 2 (V j).card = 2 := by omega
    rw [hm] at hh
    have hone : 1 ≤ P.exponent (V j) - (if e ∈ V j then 1 else 0) := by split_ifs <;> omega
    exact hone.trans (Finset.single_le_sum (fun i _ => hlo i) (Finset.mem_univ j))
  · have hcard : 0 < A.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA0)
    have hb := budget A
    have hone : 1 ≤ P.exponent A := by omega
    have hi (j : B) : (if e ∈ V j then (1 : ℤ) else 0) ≤
        P.exponent (U ∪ V j) - P.exponent U := by
      by_cases hv : (V j).Nonempty
      · have hh := gap _ hv (hd j)
        split_ifs <;> omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hv]
        simp
    have hs := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hi j)
    have hl := P.starExponent_lower hA hd
    omega

end SparsePattern.Pattern
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.Candidate
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace BernoulliCandidates
variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq A]

/-- A convenient subset of the actual fieldwise-injective candidates consists
of globally injective free values avoiding every pinned letter. This is only a
lower bound; the actual candidate set does not prohibit cross-field coincidences. -/
lemma card_lower_of_embeddings (C : Finset (V → A)) (B : Finset A)
    (hC : ∀ f : V ↪ {a : A // a ∉ B}, (fun v => (f v).val) ∈ C) :
    ((Fintype.card A - B.card).descFactorial (Fintype.card V)) ≤ C.card := by
  classical
  have hi : Function.Injective (fun f : V ↪ {a : A // a ∉ B} =>
      (⟨fun v => (f v).val, hC f⟩ : C)) := by
    intro f g h
    apply DFunLike.ext
    intro v
    exact Subtype.ext (congrFun (congrArg Subtype.val h) v)
  have hh := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_embedding_eq] at hh
  have hb : Fintype.card {a : A // a ∉ B} = Fintype.card A - B.card := by
    simp
  simpa only [hb, Fintype.card_coe] using hh

lemma real_descFactorial_lower (N b v : ℕ) (h : 2 * (b + v) ≤ N) :
    ((N : ℝ) / 2) ^ v ≤ ((N - b).descFactorial v : ℝ) := by
  have hb : b ≤ N := by omega
  have hnv : v ≤ N - b + 1 := by omega
  have hs : (N : ℝ) / 2 ≤ (N - b + 1 - v : ℕ) := by
    rw [Nat.cast_sub hnv, Nat.cast_add, Nat.cast_sub hb]
    push_cast
    have h' : (2 : ℝ) * (b + v) ≤ N := by exact_mod_cast h
    linarith
  exact (pow_le_pow_left₀ (by positivity) hs v).trans
    (by exact_mod_cast (N - b).pow_sub_le_descFactorial v)

lemma card_lower_half (C : Finset (V → A)) (B : Finset A)
    (hC : ∀ f : V ↪ {a : A // a ∉ B}, (fun v => (f v).val) ∈ C)
    (h : 2 * (B.card + Fintype.card V) ≤ Fintype.card A) :
    ((Fintype.card A : ℝ) / 2) ^ Fintype.card V ≤ C.card := by
  exact (real_descFactorial_lower _ _ _ h).trans
    (by exact_mod_cast card_lower_of_embeddings C B hC)

end BernoulliCandidates
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.Pinned
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace PinnedAssignments
variable {W F A : Type*} [Fintype W] [Fintype A]
  [DecidableEq W] [DecidableEq F] [DecidableEq A]

abbrev Free (P : Finset W) := {v : W // v ∉ P}

def extend (P : Finset W) (ξ : W → A) (σ : Free P → A) (v : W) : A :=
  if h : v ∈ P then ξ v else σ ⟨v,h⟩

omit [Fintype W] [Fintype A] [DecidableEq A] in
@[simp] lemma extend_free (P : Finset W) (ξ : W → A) (σ : Free P → A) (v : Free P) :
    extend P ξ σ v.val = σ v := by simp [extend,v.property]

omit [Fintype W] [Fintype A] [DecidableEq A] in
@[simp] lemma extend_pin (P : Finset W) (ξ : W → A) (σ : Free P → A) (v : W) (h : v ∈ P) :
    extend P ξ σ v = ξ v := by simp [extend,h]

def support (P E : Finset W) : Finset (Free P) := Finset.univ.filter (fun v => v.val ∈ E)

@[simp] lemma mem_support (P E : Finset W) (v : Free P) : v ∈ support P E ↔ v.val ∈ E := by
  simp [support]

lemma card_support (P E : Finset W) : (support P E).card = (E \ P).card := by
  classical
  let e : (support P E) ≃ ↥(E \ P) :=
    { toFun := fun v => ⟨v.val.val,Finset.mem_sdiff.mpr ⟨(mem_support _ _ _).mp v.property,v.val.property⟩⟩
      invFun := fun v => ⟨⟨v.val,(Finset.mem_sdiff.mp v.property).2⟩,
        (mem_support _ _ _).mpr (Finset.mem_sdiff.mp v.property).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_coe] using Fintype.card_congr e

lemma support_biUnion {S : Type*} [DecidableEq S] (P : Finset W)
    (J : Finset S) (E : S → Finset W) :
    J.biUnion (fun s => support P (E s)) = support P (J.biUnion E) := by
  ext v
  simp

/-- Injectivity is imposed separately on each coordinate field, not globally. -/
def Fieldwise (tag : W → F) (σ : W → A) : Prop :=
  ∀ v w, tag v = tag w → σ v = σ w → v = w

instance (tag : W → F) (σ : W → A) : Decidable (Fieldwise tag σ) :=
  inferInstanceAs (Decidable (∀ v w, tag v = tag w → σ v = σ w → v = w))

def PinFieldwise (tag : W → F) (P : Finset W) (ξ : W → A) : Prop :=
  ∀ v ∈ P, ∀ w ∈ P, tag v = tag w → ξ v = ξ w → v = w

def candidates (tag : W → F) (P : Finset W) (ξ : W → A) : Finset (Free P → A) :=
  Finset.univ.filter (fun σ => Fieldwise tag (extend P ξ σ))

lemma embedding_mem (tag : W → F) (P : Finset W) (ξ : W → A)
    (hξ : PinFieldwise tag P ξ)
    (f : Free P ↪ {a : A // a ∉ P.image ξ}) :
    (fun v => (f v).val) ∈ candidates tag P ξ := by
  classical
  simp only [candidates, Finset.mem_filter, Finset.mem_univ, true_and]
  intro v w ht he
  by_cases hv : v ∈ P <;> by_cases hw : w ∈ P
  · exact hξ v hv w hw ht (by simpa [extend,hv,hw] using he)
  · have hh : ξ v = (f ⟨w,hw⟩).val := by simpa [extend,hv,hw] using he
    exact False.elim ((f ⟨w,hw⟩).property (hh ▸ Finset.mem_image_of_mem ξ hv))
  · have hh : (f ⟨v,hv⟩).val = ξ w := by simpa [extend,hv,hw] using he
    exact False.elim ((f ⟨v,hv⟩).property (hh.symm ▸ Finset.mem_image_of_mem ξ hw))
  · have hh : f ⟨v,hv⟩ = f ⟨w,hw⟩ := Subtype.ext (by simpa [extend,hv,hw] using he)
    exact congrArg Subtype.val (f.injective hh)

lemma candidates_lower (tag : W → F) (P : Finset W) (ξ : W → A)
    (hξ : PinFieldwise tag P ξ) (hN : 4 * Fintype.card W ≤ Fintype.card A) :
    ((Fintype.card A : ℝ) / 2) ^ Fintype.card (Free P) ≤ (candidates tag P ξ).card := by
  apply BernoulliCandidates.card_lower_half _ (P.image ξ) (embedding_mem tag P ξ hξ)
  have h₁ := Finset.card_image_le (s := P) (f := ξ)
  have h₂ := Finset.card_le_univ P
  have h₃ := Fintype.card_subtype_le (fun v : W => v ∉ P)
  change Fintype.card (Free P) ≤ Fintype.card W at h₃
  omega

omit [Fintype A] [DecidableEq W] [DecidableEq F] [DecidableEq A] in
lemma permutations (tag : W → F) (P : Finset W) (ξ ζ : W → A)
    (hξ : PinFieldwise tag P ξ) (hζ : PinFieldwise tag P ζ) :
    ∃ π : F → Equiv.Perm A, ∀ v ∈ P, π (tag v) (ξ v) = ζ v := by
  classical
  have h (f : F) : ∃ π : Equiv.Perm A, ∀ v : {v : P // tag v.val = f},
      π (ξ v.val.val) = ζ v.val.val := by
    apply Equiv.Perm.exists_extending_pair
    · intro v w he
      apply Subtype.ext
      apply Subtype.ext
      exact hξ _ v.val.property _ w.val.property (v.property.trans w.property.symm) he
    · intro v w he
      apply Subtype.ext
      apply Subtype.ext
      exact hζ _ v.val.property _ w.val.property (v.property.trans w.property.symm) he
  choose π hπ using h
  exact ⟨π,fun v hv => hπ (tag v) ⟨⟨v,hv⟩,rfl⟩⟩

lemma card_candidates_eq (tag : W → F) (P : Finset W) (ξ ζ : W → A)
    (hξ : PinFieldwise tag P ξ) (hζ : PinFieldwise tag P ζ) :
    (candidates tag P ξ).card = (candidates tag P ζ).card := by
  classical
  obtain ⟨π,hπ⟩ := permutations tag P ξ ζ hξ hζ
  let e : (Free P → A) ≃ (Free P → A) := Equiv.piCongrRight (fun v => π (tag v.val))
  have hext (σ : Free P → A) (v : W) : extend P ζ (e σ) v = π (tag v) (extend P ξ σ v) := by
    by_cases hv : v ∈ P
    · simp [extend,hv,hπ v hv]
    · simp [extend,hv,e]
  have hm (σ : Free P → A) : e σ ∈ candidates tag P ζ ↔ σ ∈ candidates tag P ξ := by
    simp only [candidates, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h v w ht hvw
      apply h v w ht
      simp only [hext, ht, hvw]
    · intro h v w ht hvw
      rw [hext,hext,ht] at hvw
      exact h v w ht ((π (tag w)).injective hvw)
  let ec : (candidates tag P ξ) ≃ (candidates tag P ζ) :=
    { toFun := fun σ => ⟨e σ.val,(hm σ.val).mpr σ.property⟩
      invFun := fun τ => ⟨e.symm τ.val,(hm (e.symm τ.val)).mp (by simp [τ.property])⟩
      left_inv := fun σ => Subtype.ext (e.symm_apply_apply σ.val)
      right_inv := fun τ => Subtype.ext (e.apply_symm_apply τ.val) }
  simpa only [Fintype.card_coe] using Fintype.card_congr ec

end PinnedAssignments


end HyperbolicObstruction
end
end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PermSwitch
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
variable {D : Type*} [DecidableEq D]

/-- Cutting a cyclic vertex-link immediately before two distinct corners
splits it into exactly the displayed two cyclic lists. Singleton cycles are
retained: they are genuine vertex instances, even though their permutation
is the identity. -/
theorem split_list (a b : D) (l m : List D)
    (h : (a :: l ++ b :: m).Nodup) :
    swap a b * (a :: l ++ b :: m).formPerm =
      (a :: l).formPerm * (b :: m).formPerm := by
  induction l generalizing a with
  | nil => simp [List.formPerm_cons_cons,← mul_assoc]
  | cons x l ih =>
    have hab : a ≠ b := by
      intro he; exact (List.nodup_cons.mp h).1 (by simp [he])
    have hxb : x ≠ b := by
      have hx := (List.nodup_cons.mp (List.nodup_cons.mp h).2).1
      intro he; exact hx (by simp [he])
    have hs : swap a b * swap a x = swap a x * swap x b := by
      ext z
      simp [swap_apply_def]
      split_ifs <;> subst_vars <;> simp_all
    change swap a b * (a :: x :: (l ++ b :: m)).formPerm = _
    have hi := ih x (List.nodup_cons.mp h).2
    simp only [List.cons_append] at hi
    rw [List.formPerm_cons_cons, ← mul_assoc, hs, mul_assoc, hi,
      ← mul_assoc, ← List.formPerm_cons_cons]

section Finite
variable [Fintype D]

/-- Number of darts minus number of vertex cycles, including singleton cycles.
The integer form avoids artificial truncated-subtraction side conditions. -/
def defect (p : Perm D) : ℤ := p.support.card - p.cycleType.card

def cycles (p : Perm D) : ℤ := Fintype.card D - defect p

lemma defect_disjoint {p q : Perm D} (h : p.Disjoint q) :
    defect (p * q) = defect p + defect q := by
  simp only [defect,h.card_support_mul,h.cycleType_mul,Multiset.card_add,Nat.cast_add]
  ring

lemma defect_list (a : D) (l : List D) (h : (a :: l).Nodup) :
    defect (a :: l).formPerm = l.length := by
  cases l with
  | nil => simp [defect]
  | cons b l =>
    have hl : 2 ≤ (a :: b :: l).length := by simp
    have hc := List.isCycle_formPerm h hl
    have hs := List.support_formPerm_of_nodup (a :: b :: l) h (by
      intro x he; have := congrArg List.length he; simp at this)
    rw [defect,hc.cycleType,hs,List.toFinset_card_of_nodup h]
    simp

omit [Fintype D] in
lemma disjoint_lists (l m : List D) (h : l.Disjoint m) :
    l.formPerm.Disjoint m.formPerm := by
  apply disjoint_iff_eq_or_eq.mpr
  intro x
  by_cases hx : x ∈ l
  · right
    exact List.formPerm_apply_of_notMem (fun hm => h hx hm)
  · exact Or.inl (List.formPerm_apply_of_notMem hx)

lemma defect_split_list (a b : D) (l m : List D)
    (h : (a :: l ++ b :: m).Nodup) :
    defect (swap a b * (a :: l ++ b :: m).formPerm) + 1 =
      defect (a :: l ++ b :: m).formPerm := by
  have hs : ((a::l) ++ (b::m)).Nodup := h
  have hd : (a::l).Disjoint (b::m) := by
    intro x hx hm
    exact (List.nodup_append.mp hs).2.2 x hx x hm rfl
  rw [split_list a b l m h,defect_disjoint (disjoint_lists _ _ hd),
    defect_list a l hs.of_append_left,defect_list b m hs.of_append_right]
  have ho := defect_list a (l ++ b :: m) (by simpa only [List.cons_append] using h)
  simp only [List.cons_append] at ⊢
  rw [ho]
  simp only [List.length_append,List.length_cons,Nat.cast_add,Nat.cast_one]
  ring

lemma remainder_disjoint (p : Perm D) (a : D) :
    (p.cycleOf a).Disjoint ((p.cycleOf a)⁻¹ * p) := by
  apply disjoint_iff_eq_or_eq.mpr
  intro x
  by_cases hx : p.SameCycle a x
  · right
    have he : p.cycleOf a x = p x := by simp [cycleOf_apply,hx]
    change (p.cycleOf a).symm (p x) = x
    rw [← he]
    exact (p.cycleOf a).symm_apply_apply x
  · left
    simp [cycleOf_apply,hx]

/-- A transposition between two corners of one vertex splits that vertex.
This includes the extremal cut creating one or two valence-one vertices. -/
theorem cycles_split (p : Perm D) {a b : D} (hab : a ≠ b)
    (hsame : p.SameCycle a b) : cycles (swap a b * p) = cycles p + 1 := by
  have ha : a ∈ p.support := by
    apply mem_support.mpr
    intro h
    exact hab (hsame.eq_of_left h)
  have hb : b ∈ p.toList a := mem_toList_iff.mpr ⟨hsame,ha⟩
  obtain ⟨l,hl⟩ : ∃ l, p.toList a = a :: l := by
    have hn := p.length_toList_pos_of_mem_support a ha
    cases ht : p.toList a with
    | nil => simp [ht] at hn
    | cons x l =>
      have hx := p.toList_getElem_zero a ha
      simp only [ht,List.getElem_cons_zero] at hx
      exact ⟨l,by simp only [hx]⟩
  have hbl : b ∈ l := by simpa only [hl,List.mem_cons,hab.symm,false_or] using hb
  obtain ⟨l₁,l₂,he⟩ := List.mem_iff_append.mp hbl
  subst l
  have hc : p.cycleOf a = (a :: l₁ ++ b :: l₂).formPerm := by
    rw [← p.formPerm_toList a,hl]
    rfl
  have hn : (a :: l₁ ++ b :: l₂).Nodup := by
    have := p.nodup_toList a
    simpa only [hl,List.cons_append] using this
  have hd := remainder_disjoint p a
  have hh : (swap a b).Disjoint ((p.cycleOf a)⁻¹ * p) := by
    apply disjoint_iff_eq_or_eq.mpr
    intro x
    by_cases hx : x = a ∨ x = b
    · right
      have hxm : x ∈ (p.cycleOf a).support := by
        rcases hx with rfl | rfl
        · exact mem_support_cycleOf_iff.mpr ⟨SameCycle.rfl,ha⟩
        · exact mem_support_cycleOf_iff.mpr ⟨hsame,ha⟩
      exact (disjoint_iff_eq_or_eq.mp hd x).resolve_left (mem_support.mp hxm)
    · left
      exact swap_apply_of_ne_of_ne (by tauto) (by tauto)
  have hnew := hh.mul_left hd
  have hfac : p.cycleOf a * ((p.cycleOf a)⁻¹ * p) = p := by group
  have heq : swap a b * p = (swap a b * p.cycleOf a) * ((p.cycleOf a)⁻¹ * p) := by
    rw [mul_assoc,hfac]
  have ho := defect_disjoint hd
  have hs := defect_split_list a b l₁ l₂ hn
  rw [← hc] at hs
  rw [hfac] at ho
  unfold cycles
  rw [heq,defect_disjoint hnew]
  omega

/-- A cut between two different vertex cycles joins them. The finite
intersection argument handles fixed points without excluding empty links. -/
lemma sameCycle_after_swap (p : Perm D) {a b : D}
    (h : ¬ p.SameCycle a b) : (swap a b * p).SameCycle a b := by
  by_contra hn
  let q := swap a b * p
  have hab : a ≠ b := fun he => h (he.sameCycle p)
  have hp : ∀ x, p.SameCycle a x ∧ q.SameCycle a x →
      p x ≠ a ∧ p x ≠ b ∧ q x = p x := by
    intro x hx
    have hb : p x ≠ b := fun he => h (he ▸ hx.1.apply_right)
    have ha : p x ≠ a := by
      intro he
      have hh := hx.2.apply_right
      have heq : q x = b := by simp [q,mul_apply,he]
      rw [heq] at hh
      exact hn hh
    exact ⟨ha,hb,by simp [q,mul_apply,swap_apply_of_ne_of_ne ha hb]⟩
  let U := {x : D // p.SameCycle a x ∧ q.SameCycle a x}
  let f : U → U := fun x => ⟨p x.val, x.property.1.apply_right,
    by rw [← (hp x.val x.property).2.2]; exact x.property.2.apply_right⟩
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    exact p.injective (congrArg Subtype.val he)
  have hsurj : Function.Surjective f := Finite.surjective_of_injective hf
  obtain ⟨x,hx⟩ := hsurj ⟨a,SameCycle.rfl,SameCycle.rfl⟩
  exact (hp x.val x.property).1 (congrArg Subtype.val hx)

theorem cycles_merge (p : Perm D) {a b : D}
    (h : ¬ p.SameCycle a b) : cycles (swap a b * p) + 1 = cycles p := by
  have hab : a ≠ b := fun he => h (he.sameCycle p)
  have hs := cycles_split (swap a b * p) hab (sameCycle_after_swap p h)
  simpa only [← mul_assoc,swap_mul_self,one_mul] using hs.symm

/-- Right multiplication cuts the outgoing ends instead of the incoming ends. -/
theorem cycles_split_right (p : Perm D) {a b : D} (hab : a ≠ b)
    (h : p.SameCycle a b) : cycles (p * swap a b) = cycles p + 1 := by
  rw [mul_swap_eq_swap_mul]
  exact cycles_split p (p.injective.ne hab) (h.apply_left.apply_right)

theorem cycles_merge_right (p : Perm D) {a b : D}
    (h : ¬ p.SameCycle a b) : cycles (p * swap a b) + 1 = cycles p := by
  rw [mul_swap_eq_swap_mul]
  apply cycles_merge
  simpa only [sameCycle_apply_left,sameCycle_apply_right] using h

lemma cycles_eq_fixed_add (p : Perm D) :
    cycles p = Fintype.card (Function.fixedPoints p) + p.cycleType.card := by
  have hs : p.support.card ≤ Fintype.card D := p.support.card_le_univ
  rw [Equiv.Perm.card_fixedPoints,p.sum_cycleType]
  simp only [cycles,defect,Nat.cast_sub hs]
  ring

omit [DecidableEq D] in
/-- Agreement on a whole old cycle determines the new cycle, in both
 directions. Finiteness is used only to replace integer powers by naturals. -/
lemma sameCycle_agree (p q : Perm D) (x : D)
    (h : ∀ y, p.SameCycle x y → q y = p y) (y : D) :
    q.SameCycle x y ↔ p.SameCycle x y := by
  have hp : ∀ n : ℕ, (q ^ n) x = (p ^ n) x := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      simp only [pow_succ',mul_apply,ih]
      exact h _ (SameCycle.rfl.pow_right)
  constructor <;> intro he
  · obtain ⟨n,hn⟩ := he.exists_nat_pow_eq
    exact ⟨n,by simpa only [zpow_natCast,hp n] using hn⟩
  · obtain ⟨n,hn⟩ := he.exists_nat_pow_eq
    exact ⟨n,by simpa only [zpow_natCast,hp n] using hn⟩

lemma sameCycle_right_swap_away (p : Perm D) {a b x y : D}
    (ha : ¬ p.SameCycle x a) (hb : ¬ p.SameCycle x b) :
    (p * swap a b).SameCycle x y ↔ p.SameCycle x y := by
  apply sameCycle_agree
  intro z hz
  have hza : z ≠ a := fun he => ha (he ▸ hz)
  have hzb : z ≠ b := fun he => hb (he ▸ hz)
  simp only [mul_apply,swap_apply_of_ne_of_ne hza hzb]

lemma notSameCycle_after_split (p : Perm D) {a b : D} (hab : a ≠ b)
    (h : p.SameCycle a b) : ¬ (swap a b * p).SameCycle a b := by
  intro hn
  have h1 := cycles_split p hab h
  have h2 := cycles_split (swap a b * p) hab hn
  simp only [← mul_assoc,swap_mul_self,one_mul] at h2
  omega

end Finite
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PictureMap
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
variable {D : Type*}

/-- Oriented polygonal side-pairings (darts are individually indexed sides).
`face` turns around each polygon; `edge` pairs sides with opposite orientation.
Vertices are the cycles of `face * edge`, so no abstract vertex incidences or
Euler changes are supplied as hypotheses. -/
structure PictureMap (D : Type*) where
  face : Perm D
  edge : Perm D
  edge_sq : edge * edge = 1
  edge_ne : ∀ d, edge d ≠ d

namespace PictureMap
variable (M : PictureMap D)

def vertex : Perm D := M.face * M.edge

lemma edge_edge (x : D) : M.edge (M.edge x) = x := by
  have h := congrArg (fun p : Perm D => p x) M.edge_sq
  exact h

variable [DecidableEq D]

/-- Crosswise re-pairing of the two specified outgoing sides. All original
face cycles (hence all original corners and their maps) are unchanged. -/
def switch (a b : D) : PictureMap D where
  face := M.face
  edge := swap a b * M.edge * swap a b
  edge_sq := by
    calc
      _ = swap a b * M.edge * (swap a b * swap a b) * M.edge * swap a b := by group
      _ = swap a b * (M.edge * M.edge) * swap a b := by rw [swap_mul_self,mul_one,mul_assoc (swap a b) M.edge M.edge]
      _ = 1 := by rw [M.edge_sq]; simp
  edge_ne := by
    intro d he
    have hh := congrArg (swap a b) he
    have hz : M.edge (swap a b d) = swap a b d := by
      simpa only [mul_apply,swap_apply_self] using hh
    exact M.edge_ne _ hz

@[simp] lemma switch_face (a b : D) : (M.switch a b).face = M.face := rfl

lemma vertex_switch (a b : D) :
    (M.switch a b).vertex =
      M.vertex * swap (M.edge a) (M.edge b) * swap a b := by
  have he : M.edge * swap (M.edge a) (M.edge b) = swap a b * M.edge := by
    rw [mul_swap_eq_swap_mul,M.edge_edge,M.edge_edge]
  simp only [vertex,switch]
  rw [mul_assoc M.face M.edge,he]
  group

section Finite
variable [Fintype D]

def euler : ℤ := cycles M.vertex + cycles M.face - (Fintype.card D : ℤ) / 2

/-- Exact vertex count under the radial switch in the manuscript. The two
far vertices are either joined, or each original link is split. -/
theorem switch_vertices (a b : D) (hab : a ≠ b)
    (hv : M.vertex.SameCycle a b)
    (hfar₁ : ¬ M.vertex.SameCycle a (M.edge a))
    (hfar₂ : ¬ M.vertex.SameCycle a (M.edge b)) :
    cycles (M.switch a b).vertex = cycles M.vertex +
      if M.vertex.SameCycle (M.edge a) (M.edge b) then 2 else 0 := by
  rw [vertex_switch]
  have hn : (M.vertex * swap (M.edge a) (M.edge b)).SameCycle a b :=
    (sameCycle_right_swap_away M.vertex hfar₁ hfar₂).mpr hv
  rw [cycles_split_right _ hab hn]
  by_cases he : M.vertex.SameCycle (M.edge a) (M.edge b)
  · rw [ite_eq_left he,cycles_split_right _ (M.edge.injective.ne hab) he]
    ring
  · rw [ite_eq_right he]
    have hh := cycles_merge_right M.vertex he
    omega

/-- No appeal to a drawing is used for the Euler change; all faces and edges
are retained, while the exact vertex-cycle computation gives the change. -/
theorem switch_euler (a b : D) (hab : a ≠ b)
    (hv : M.vertex.SameCycle a b)
    (hfar₁ : ¬ M.vertex.SameCycle a (M.edge a))
    (hfar₂ : ¬ M.vertex.SameCycle a (M.edge b)) :
    (M.switch a b).euler = M.euler +
      if M.vertex.SameCycle (M.edge a) (M.edge b) then 2 else 0 := by
  simp only [euler,switch_face,M.switch_vertices a b hab hv hfar₁ hfar₂]
  ring

end Finite
end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.CycleCount
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
variable {D : Type*} [DecidableEq D] [Fintype D]

abbrev VertexClasses (p : Perm D) := Quotient (SameCycle.setoid p)
abbrev Classifier (p : Perm D) := Function.fixedPoints p ⊕ p.cycleFactorsFinset

def classify (p : Perm D) (d : D) : Classifier p :=
  if h : p d = d then .inl ⟨d,h⟩ else
    .inr ⟨p.cycleOf d,cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr h)⟩

lemma classify_eq_iff (p : Perm D) (a b : D) :
    classify p a = classify p b ↔ p.SameCycle a b := by
  by_cases ha : p a = a
  · constructor
    · intro he
      by_cases hb : p b = b
      · simp only [classify,dite_eq_left ha,dite_eq_left hb,Sum.inl.injEq] at he
        exact (congrArg Subtype.val he).sameCycle p
      · simp only [classify,dite_eq_left ha,dite_eq_right hb,Sum.inl_ne_inr] at he
    · intro he
      have hab := he.eq_of_left ha
      rw [hab]
  · constructor
    · intro he
      by_cases hb : p b = b
      · simp only [classify,dite_eq_right ha,dite_eq_left hb,Sum.inr_ne_inl] at he
      · simp only [classify,dite_eq_right ha,dite_eq_right hb,Sum.inr.injEq,Subtype.mk.injEq] at he
        exact (sameCycle_iff_cycleOf_eq_of_mem_support (mem_support.mpr ha) (mem_support.mpr hb)).mpr he
    · intro he
      have hb : p b ≠ b := fun hb => ha (he.apply_eq_self_iff.mpr hb)
      simp only [classify,dite_eq_right ha,dite_eq_right hb,Sum.inr.injEq,Subtype.mk.injEq]
      exact he.cycleOf_eq

def classifierMap (p : Perm D) : VertexClasses p → Classifier p :=
  Quotient.lift (classify p) (fun a b h => (classify_eq_iff p a b).mpr h)

lemma classifierMap_bijective (p : Perm D) : Function.Bijective (classifierMap p) := by
  constructor
  · intro a b
    induction a,b using Quotient.inductionOn₂ with
    | h a b =>
      intro he
      exact Quotient.sound ((classify_eq_iff p a b).mp he)
  · intro z
    cases z with
    | inl x =>
      refine ⟨Quotient.mk _ x.val,?_⟩
      change classify p x.val = Sum.inl x
      have hx : p x.val = x.val := x.property
      simp only [classify,dite_eq_left hx]
    | inr c =>
      obtain ⟨x,hx⟩ := (mem_cycleFactorsFinset_iff.mp c.property).1.nonempty_support
      have hp : p x ≠ x := mem_support.mp ((mem_cycleFactorsFinset_support_le c.property) hx)
      refine ⟨Quotient.mk _ x,?_⟩
      change classify p x = Sum.inr c
      simp only [classify,dite_eq_right hp,Sum.inr.injEq]
      apply Subtype.ext
      exact ((eq_cycleOf_of_mem_cycleFactorsFinset_iff p c c.property x).mpr hx).symm

/-- The numerical cycle count used in the Euler computation equals the actual
finite quotient of side corners by vertex-link connectivity. -/
theorem cycles_eq_card_classes (p : Perm D) :
    cycles p = Nat.card (VertexClasses p) := by
  classical
  let := Fintype.ofFinite (VertexClasses p)
  rw [Nat.card_eq_fintype_card]
  have hc := Fintype.card_congr (Equiv.ofBijective (classifierMap p) (classifierMap_bijective p))
  rw [hc,Fintype.card_sum,Fintype.card_coe,cycles_eq_fixed_add]
  simp [cycleType]

end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PolygonSphere
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable

variable {D B : Type*}

lemma card_quotient_of_classifier (s : Setoid D) (j : D → B)
    (h : ∀ x y, s x y ↔ j x = j y) (hs : Function.Surjective j) :
    Nat.card (Quotient s) = Nat.card B := by
  have he : s = Setoid.ker j := by ext x y; exact h x y
  rw [he]
  exact Nat.card_congr (Setoid.quotientKerEquivOfSurjective j hs)

lemma cycles_of_classifier [DecidableEq D] [Fintype D] [Fintype B]
    (f : Perm D) (j : D → B) (h : ∀ x y, f.SameCycle x y ↔ j x = j y)
    (hs : Function.Surjective j) : cycles f = Fintype.card B := by
  rw [cycles_eq_card_classes,card_quotient_of_classifier (SameCycle.setoid f) j h hs,Nat.card_eq_fintype_card]


end HyperbolicObstruction.PictureSwitch
end
end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PictureContact
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {X : Type*} [Fintype X] (P : PictureMap X)
variable (selected raw : X → Prop) (hraw : ∀ x, raw (P.edge x) ↔ raw x)

abbrev SelectedSide := {x : X // raw x ∧ selected x}
abbrev InternalSide := {x : X // raw x ∧ selected x ∧ selected (P.edge x)}
abbrev BoundarySide := {x : X // raw x ∧ selected x ∧ ¬selected (P.edge x)}
def number (_P : PictureMap X) (x : X) : Fin (Fintype.card X) := Fintype.equivFin X x
abbrev Contact := {x : X // raw x ∧ selected x ∧ selected (P.edge x) ∧
  P.number x < P.number (P.edge x)}

lemma number_ne (x : X) : P.number x ≠ P.number (P.edge x) := by
  intro h
  exact P.edge_ne x ((Fintype.equivFin X).injective h).symm

def contactSide : P.Contact selected raw ⊕ P.Contact selected raw → P.InternalSide selected raw
  | .inl x => ⟨x.val,x.property.1,x.property.2.1,x.property.2.2.1⟩
  | .inr x => ⟨P.edge x.val,(hraw x.val).mpr x.property.1,x.property.2.2.1,by
      rw [P.edge_edge]; exact x.property.2.1⟩

lemma contactSide_injective : Function.Injective (P.contactSide selected raw hraw) := by
  intro x y he
  have hv := congrArg Subtype.val he
  rcases x with x | x <;> rcases y with y | y <;> dsimp only [contactSide] at hv
  · exact congrArg Sum.inl (Subtype.ext hv)
  · change x.val = P.edge y.val at hv
    have h1 := x.property.2.2.2
    rw [hv,P.edge_edge] at h1
    exact False.elim (not_lt_of_ge (le_of_lt y.property.2.2.2) h1)
  · change P.edge x.val = y.val at hv
    have h1 := y.property.2.2.2
    rw [← hv,P.edge_edge] at h1
    exact False.elim (not_lt_of_ge (le_of_lt x.property.2.2.2) h1)
  · exact congrArg Sum.inr (Subtype.ext (P.edge.injective hv))

lemma contactSide_surjective : Function.Surjective (P.contactSide selected raw hraw) := by
  intro y
  by_cases hh : P.number y.val < P.number (P.edge y.val)
  · exact ⟨.inl ⟨y.val,y.property.1,y.property.2.1,y.property.2.2,hh⟩,rfl⟩
  · have hg : P.number (P.edge y.val) < P.number y.val :=
      lt_of_le_of_ne (le_of_not_gt hh) (P.number_ne y.val).symm
    refine ⟨.inr ⟨P.edge y.val,(hraw y.val).mpr y.property.1,y.property.2.2,?_,?_⟩,?_⟩
    · rw [P.edge_edge]; exact y.property.2.1
    · rw [P.edge_edge]; exact hg
    · apply Subtype.ext; exact P.edge_edge y.val

include hraw in
lemma internal_card : Fintype.card (P.InternalSide selected raw) =
    2 * Fintype.card (P.Contact selected raw) := by
  have h := Fintype.card_congr (Equiv.ofBijective _
    ⟨P.contactSide_injective selected raw hraw,P.contactSide_surjective selected raw hraw⟩)
  simpa only [Fintype.card_sum,two_mul] using h.symm

def boundaryInternalSide : P.BoundarySide selected raw ⊕ P.InternalSide selected raw →
    SelectedSide selected raw
  | .inl x => ⟨x.val,x.property.1,x.property.2.1⟩
  | .inr x => ⟨x.val,x.property.1,x.property.2.1⟩

omit [Fintype X] in
lemma boundaryInternalSide_bijective : Function.Bijective (P.boundaryInternalSide selected raw) := by
  constructor
  · intro x y he
    have hv := congrArg Subtype.val he
    rcases x with x | x <;> rcases y with y | y <;> dsimp only [boundaryInternalSide] at hv
    · exact congrArg Sum.inl (Subtype.ext hv)
    · exact False.elim (x.property.2.2 (by rw [hv]; exact y.property.2.2))
    · exact False.elim (y.property.2.2 (by rw [← hv]; exact x.property.2.2))
    · exact congrArg Sum.inr (Subtype.ext hv)
  · intro x
    by_cases h : selected (P.edge x.val)
    · exact ⟨.inr ⟨x.val,x.property.1,x.property.2,h⟩,rfl⟩
    · exact ⟨.inl ⟨x.val,x.property.1,x.property.2,h⟩,rfl⟩

include hraw in
/-- Exact side counting for an arbitrary selection of faces: each kept
internal pairing uses two selected sides, each boundary side one. -/
theorem boundary_contacts_eq : Fintype.card (P.BoundarySide selected raw) +
    2 * Fintype.card (P.Contact selected raw) = Fintype.card (SelectedSide selected raw) := by
  rw [← P.internal_card selected raw hraw,← Fintype.card_sum]
  exact Fintype.card_congr (Equiv.ofBijective _ (P.boundaryInternalSide_bijective selected raw))

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PictureVertexBoundary
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {X : Type*} (P : PictureMap X)
variable (apex selected : X → Bool) (radial : X → Prop)
variable (hface : ∀ x, selected (P.face x) = selected x)
  (hvertex : ∀ x, apex (P.vertex⁻¹ x) = apex x)
  (hrev : ∀ x, apex x = true → apex (P.edge x) = false)
  (hradial : ∀ x, apex x = true → radial x)
  (hedge : ∀ x, radial (P.edge x) ↔ radial x)

abbrev VertexTransition := {x : X // apex x = true ∧ selected x ≠ selected (P.vertex⁻¹ x)}

def transitionSide (x : P.VertexTransition apex selected) : X :=
  if selected x.val then P.edge (P.vertex⁻¹ x.val) else P.vertex⁻¹ x.val

lemma edge_previous_face (x : X) : P.face (P.edge (P.vertex⁻¹ x)) = x := by
  exact P.vertex.apply_symm_apply x

include hface in
lemma transition_previous_selected (x : X) : selected (P.edge (P.vertex⁻¹ x)) = selected x := by
  rw [← hface (P.edge (P.vertex⁻¹ x)),P.edge_previous_face]

include hface hvertex hradial hedge in
lemma transitionSide_properties (x : P.VertexTransition apex selected) :
    radial (P.transitionSide apex selected x) ∧
      selected (P.transitionSide apex selected x) = true ∧
      selected (P.edge (P.transitionSide apex selected x)) ≠ true := by
  have ha : apex (P.vertex⁻¹ x.val) = true := (hvertex _).trans x.property.1
  have hr : radial (P.vertex⁻¹ x.val) := hradial _ ha
  have he := P.transition_previous_selected selected hface x.val
  have hn := x.property.2
  unfold transitionSide
  cases hs : selected x.val with
  | true =>
    simp only [ite_true]
    refine ⟨(hedge _).mpr hr,he.trans hs,?_⟩
    rw [P.edge_edge]
    exact fun h => hn (hs.trans h.symm)
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    have hy : selected (P.vertex⁻¹ x.val) = true := by
      cases hh : selected (P.vertex⁻¹ x.val)
      · exact False.elim (hn (hs.trans hh.symm))
      · rfl
    exact ⟨hr,hy,by rw [he,hs]; decide⟩

include hvertex hrev in
lemma transitionSide_recover (x : P.VertexTransition apex selected) :
    (if apex (P.transitionSide apex selected x) then P.transitionSide apex selected x
      else P.edge (P.transitionSide apex selected x)) = P.vertex⁻¹ x.val := by
  have ha : apex (P.vertex⁻¹ x.val) = true := (hvertex _).trans x.property.1
  have hb := hrev _ ha
  unfold transitionSide
  cases selected x.val <;> simp only [Bool.false_eq_true,ite_true,ite_false,ha,hb,P.edge_edge]

include hvertex hrev in
lemma transitionSide_injective : Function.Injective (P.transitionSide apex selected) := by
  intro x y he
  have h := congrArg (fun z => if apex z then z else P.edge z) he
  rw [P.transitionSide_recover apex selected hvertex hrev,
    P.transitionSide_recover apex selected hvertex hrev] at h
  exact Subtype.ext ((P.vertex⁻¹).injective h)

variable [Fintype X]

include hface hvertex hrev hradial hedge in
/-- Every change of selection at an apex link charges a distinct actual
radial boundary side. The two orientations are handled by the unique apex end. -/
theorem vertex_transitions_le_boundary : Fintype.card (P.VertexTransition apex selected) ≤
    Fintype.card (P.BoundarySide (fun x => selected x = true) radial) := by
  let g : P.VertexTransition apex selected → P.BoundarySide (fun x => selected x = true) radial :=
    fun x => ⟨P.transitionSide apex selected x,
      P.transitionSide_properties apex selected radial hface hvertex hradial hedge x⟩
  apply Fintype.card_le_of_injective g
  intro x y h
  exact P.transitionSide_injective apex selected hvertex hrev (congrArg Subtype.val h)

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PicturePartition
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u v w z k t r
variable {X I F : Type*} [Fintype X] [Fintype I] [Fintype F]

/-- Oriented side copies cut by a partition. Parallel contacts and self-contacts
remain literal side copies; no underlying-simple-graph collapse is made. -/
abbrev CutSide (P : PictureMap X) (part : X → I) := {x : X // part x ≠ part (P.edge x)}
instance (P : PictureMap X) (part : X → I) : Fintype (CutSide P part) := Fintype.ofFinite _
abbrev CutContact (P : PictureMap X) (part : X → I) :=
  {x : X // part x ≠ part (P.edge x) ∧ P.number x < P.number (P.edge x)}
instance (P : PictureMap X) (part : X → I) : Fintype (CutContact P part) := Fintype.ofFinite _

abbrev PartBoundary (P : PictureMap X) (part : X → I) (i : I) :=
  {x : X // part x = i ∧ part (P.edge x) ≠ i}
instance (P : PictureMap X) (part : X → I) (i : I) : Fintype (PartBoundary P part i) := Fintype.ofFinite _

lemma sum_part_boundary (P : PictureMap X) (part : X → I) :
    (∑ i, Fintype.card (PartBoundary P part i)) = Fintype.card (CutSide P part) := by
  rw [← Fintype.card_sigma]
  apply Fintype.card_congr
  exact {
    toFun := fun p => ⟨p.2.val,fun h => p.2.property.2 (h.symm.trans p.2.property.1)⟩
    invFun := fun x => ⟨part x.val,x.val,rfl,Ne.symm x.property⟩
    left_inv := by rintro ⟨i,x,hx,he⟩; cases hx; rfl
    right_inv := fun _ => rfl }

omit [Fintype I] in
lemma cut_sides_twice (P : PictureMap X) (part : X → I) :
    Fintype.card (CutSide P part) = 2 * Fintype.card (CutContact P part) := by
  let raw := fun x => part x ≠ part (P.edge x)
  have hr : ∀ x, raw (P.edge x) ↔ raw x := by intro x; dsimp only [raw]; rw [P.edge_edge]; exact ne_comm
  have hh := P.boundary_contacts_eq (fun _ => True) raw hr
  have : IsEmpty (P.BoundarySide (fun _ => True) raw) := ⟨fun x => x.property.2.2 trivial⟩
  simp only [Fintype.card_of_isEmpty,Nat.zero_add] at hh
  have h1 : Fintype.card (PictureMap.SelectedSide (fun _ => True) raw) = Fintype.card (CutSide P part) := by
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight (fun _ => by simp only [and_true,raw])
  have h2 : Fintype.card (P.Contact (fun _ => True) raw) = Fintype.card (CutContact P part) := by
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight (fun _ => by dsimp only [raw]; simp only [true_and])
  simp only [← Nat.card_eq_fintype_card] at h1 h2 hh ⊢
  rw [h1,h2] at hh
  omega

lemma sum_part_sizes (part : F → I) :
    (∑ i, Fintype.card {x : F // part x = i}) = Fintype.card F := by
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv part)

end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.ContactCapacity
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
attribute [local instance] Classical.propDecidable
variable {X Y : Type*} [Fintype X] (P : PictureMap X)
variable (selected raw : X → Prop) (hraw : ∀ x, raw (P.edge x) ↔ raw x)
variable (position : X → Y) (p : Y)

abbrev IncidentContact := {e : P.Contact selected raw // position e.val = p ∨ position (P.edge e.val) = p}
abbrev PositionSide := {x : SelectedSide selected raw // position x.val = p}

def contactEnd (e : P.IncidentContact selected raw position p) :
    P.Contact selected raw ⊕ P.Contact selected raw :=
  if position e.val.val = p then .inl e.val else .inr e.val

lemma contactEnd_position (e : P.IncidentContact selected raw position p) :
    position (P.contactSide selected raw hraw (P.contactEnd selected raw position p e)).val = p := by
  unfold contactEnd
  split_ifs with h
  · exact h
  · exact e.property.resolve_left h

lemma contactEnd_injective : Function.Injective (P.contactEnd selected raw position p) := by
  intro e f h
  have hh := congrArg (Sum.elim id id) h
  simp only [contactEnd,apply_ite,Sum.elim_inl,Sum.elim_inr,id_eq,ite_self] at hh
  exact Subtype.ext hh

include hraw in
/-- Contacts charge actual side copies injectively, even if the contact graph
has cycles or parallel edges. This is not a forest assumption. -/
theorem contact_capacity : Fintype.card (P.IncidentContact selected raw position p) ≤
    Fintype.card (PositionSide selected raw position p) := by
  let g : P.IncidentContact selected raw position p → PositionSide selected raw position p := fun e =>
    ⟨⟨(P.contactSide selected raw hraw (P.contactEnd selected raw position p e)).val,
      (P.contactSide selected raw hraw (P.contactEnd selected raw position p e)).property.1,
      (P.contactSide selected raw hraw (P.contactEnd selected raw position p e)).property.2.1⟩,
      P.contactEnd_position selected raw hraw position p e⟩
  apply Fintype.card_le_of_injective g
  intro e f h
  apply P.contactEnd_injective selected raw position p
  apply P.contactSide_injective selected raw hraw
  apply Subtype.ext
  exact congrArg (fun x : PositionSide selected raw position p => x.val.val) h

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.RelativePartition
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I]
variable (P : PictureMap X) (active : X → Prop) (part : X → I)

/-- One side of a selected INTERIOR fragment. The complement includes the
protected outside, even when its arbitrary partition label agrees. -/
abbrev RelativePartBoundary (i : I) :=
  {x : X // active x ∧ part x = i ∧ ¬ (active (P.edge x) ∧ part (P.edge x) = i)}
instance (i : I) : Fintype (RelativePartBoundary P active part i) := Fintype.ofFinite _

abbrev OutsideContact := {x : X // active x ∧ ¬ active (P.edge x)}
instance : Fintype (OutsideContact P active) := Fintype.ofFinite _

abbrev RelativeCutContact := {x : X // active x ∧ active (P.edge x) ∧
  part x ≠ part (P.edge x) ∧ P.number x < P.number (P.edge x)}
instance : Fintype (RelativeCutContact P active part) := Fintype.ofFinite _

omit [DecidableEq X] in
/-- Exact relative boundary accounting, retaining loops and parallel contacts:
outside contacts occur once, contacts cut between interior parts twice. -/
theorem sum_relative_part_boundary :
    (∑ i, Fintype.card (RelativePartBoundary P active part i)) =
      Fintype.card (OutsideContact P active) +
        2 * Fintype.card (RelativeCutContact P active part) := by
  let raw : X → Prop := fun x => ¬ active x ∨ ¬ active (P.edge x) ∨ part x ≠ part (P.edge x)
  have hr : ∀ x, raw (P.edge x) ↔ raw x := by
    intro x
    dsimp only [raw]
    rw [P.edge_edge]
    tauto
  have h := P.boundary_contacts_eq active raw hr
  have hS : (∑ i, Fintype.card (RelativePartBoundary P active part i)) =
      Fintype.card (PictureMap.SelectedSide active raw) := by
    rw [← Fintype.card_sigma]
    apply Fintype.card_congr
    exact {
      toFun := fun p => ⟨p.2.val,by
        have hx := p.2.property
        dsimp only [raw]
        refine ⟨Or.inr ?_,hx.1⟩
        by_cases he : active (P.edge p.2.val)
        · right
          intro hp
          exact hx.2.2 ⟨he,hp.symm.trans hx.2.1⟩
        · exact Or.inl he⟩
      invFun := fun x => ⟨part x.val,x.val,x.property.2,rfl,by
        have hx := x.property
        dsimp only [raw] at hx
        tauto⟩
      left_inv := by rintro ⟨i,x,hx,hi,he⟩; cases hi; rfl
      right_inv := fun _ => rfl }
  have hB : Fintype.card (P.BoundarySide active raw) =
      Fintype.card (OutsideContact P active) := by
    apply Fintype.card_congr
    apply Equiv.subtypeEquivRight
    intro x
    dsimp only [raw]
    tauto
  have hC : Fintype.card (P.Contact active raw) =
      Fintype.card (RelativeCutContact P active part) := by
    apply Fintype.card_congr
    apply Equiv.subtypeEquivRight
    intro x
    dsimp only [raw]
    tauto
  simp only [← Nat.card_eq_fintype_card] at hS hB hC h ⊢
  rw [hS,← hB,← hC]
  exact h.symm

/-- Contacts from the interior to an enumerated outside are bounded by its
literal length. Outside-to-outside free boundary folds are NOT counted. -/
theorem outside_contacts_le_length (xs : List X)
    (ha : ∀ x, active x ↔ x ∉ xs) :
    Fintype.card (OutsideContact P active) ≤ xs.length := by
  let j : OutsideContact P active → {x : X // x ∈ xs} := fun x =>
    ⟨P.edge x.val,by
      have hh := x.property.2
      rw [ha] at hh
      exact Classical.not_not.mp hh⟩
  have hj : Function.Injective j := by
    intro x y he
    apply Subtype.ext
    exact P.edge.injective (congrArg Subtype.val he)
  have hh := Fintype.card_le_of_injective j hj
  have hc : Fintype.card {x : X // x ∈ xs} = xs.toFinset.card :=
    Fintype.card_of_subtype xs.toFinset (by intro x; exact List.mem_toFinset)
  rw [hc] at hh
  exact hh.trans (List.toFinset_card_le xs)

/-- Source03's summation bound on a disk, before any separator existence or
small-fragment estimate is used. This is a literal finite-side identity. -/
theorem sum_relative_boundary_le (xs : List X)
    (ha : ∀ x, active x ↔ x ∉ xs) :
    (∑ i, Fintype.card (RelativePartBoundary P active part i)) ≤
      xs.length + 2 * Fintype.card (RelativeCutContact P active part) := by
  rw [sum_relative_part_boundary]
  exact Nat.add_le_add_right (outside_contacts_le_length P active xs ha) _

end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.SetoidGlue
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
attribute [local instance] Classical.propDecidable

/-- Identifying two classes, without making any other identifications. -/
def glue {D : Type*} (s : Setoid D) (a b : D) : Setoid D := by
  classical
  exact Setoid.ker (fun x => if (Quotient.mk s x : Quotient s) = Quotient.mk s b
    then Quotient.mk s a else Quotient.mk s x)

variable {D : Type*} (s : Setoid D) (a b : D)

lemma glue_iff (x y : D) : glue s a b x y ↔
    (if s x b then (Quotient.mk s a : Quotient s) else Quotient.mk s x) =
    (if s y b then (Quotient.mk s a : Quotient s) else Quotient.mk s y) := by
  classical
  change ((if (Quotient.mk s x : Quotient s) = Quotient.mk s b then Quotient.mk s a else Quotient.mk s x) =
    (if (Quotient.mk s y : Quotient s) = Quotient.mk s b then Quotient.mk s a else Quotient.mk s y)) ↔ _
  simp only [Quotient.eq]

lemma le_glue : s ≤ glue s a b := by
  classical
  intro x y h
  rw [glue_iff]
  have ee : (Quotient.mk s x : Quotient s) = Quotient.mk s y := Quotient.sound h
  have hh : s x b ↔ s y b := ⟨fun hx => s.trans' (s.symm' h) hx,fun hy => s.trans' h hy⟩
  simp only [hh,ee]

lemma glue_pair : glue s a b a b := by
  classical
  rw [glue_iff]
  simp

lemma glue_le {t : Setoid D} (hs : s ≤ t) (hab : t a b) : glue s a b ≤ t := by
  classical
  intro x y h
  rw [glue_iff] at h
  split_ifs at h with hx hy hy
  · exact t.trans' (hs hx) (t.symm' (hs hy))
  · exact t.trans' (t.trans' (hs hx) (t.symm' hab)) (hs (Quotient.exact h))
  · exact t.trans' (t.trans' (hs (Quotient.exact h)) hab) (t.symm' (hs hy))
  · exact hs (Quotient.exact h)

lemma glue_eq_of_rel (h : s a b) : glue s a b = s :=
  le_antisymm (glue_le s a b le_rfl h) (le_glue s a b)

lemma glue_monotone {t : Setoid D} (h : s ≤ t) : glue s a b ≤ glue t a b :=
  glue_le s a b (h.trans (le_glue t a b)) (glue_pair t a b)

section Finite
variable [Finite D]

/-- Exactly one component is lost when previously distinct classes are glued. -/
theorem card_glue_of_not_rel (h : ¬ s a b) :
    Nat.card (Quotient (glue s a b)) + 1 = Nat.card (Quotient s) := by
  classical
  let qa : Quotient s := Quotient.mk s a
  let qb : Quotient s := Quotient.mk s b
  have hn : qa ≠ qb := fun he => h (Quotient.exact he)
  let f : D → {q : Quotient s // q ≠ qb} := fun x =>
    ⟨if (Quotient.mk s x : Quotient s) = qb then qa else Quotient.mk s x,
      by split_ifs with hx <;> assumption⟩
  have hf : Function.Surjective f := by
    rintro ⟨q,hq⟩
    obtain ⟨x,rfl⟩ := Quotient.mk_surjective q
    refine ⟨x,Subtype.ext ?_⟩
    exact ite_eq_right hq
  have hk : Setoid.ker f = glue s a b := by
    ext x y
    change (f x = f y) ↔ ((if (Quotient.mk s x : Quotient s) = qb then qa else Quotient.mk s x) =
      (if (Quotient.mk s y : Quotient s) = qb then qa else Quotient.mk s y))
    simp only [f,Subtype.mk.injEq]
  have hc := Nat.card_congr (Setoid.quotientKerEquivOfSurjective f hf)
  rw [hk] at hc
  rw [hc]
  let := Fintype.ofFinite (Quotient s)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_subtype_compl]
  have hpos : 0 < Fintype.card (Quotient s) := Fintype.card_pos_iff.mpr ⟨qa⟩
  simp only [Fintype.card_unique]
  omega

/-- A uniformly phrased count, including the already-related case. -/
theorem card_glue : (Nat.card (Quotient (glue s a b)) : ℤ) =
    Nat.card (Quotient s) - if s a b then 0 else 1 := by
  classical
  by_cases h : s a b
  · rw [glue_eq_of_rel s a b h,ite_eq_left h,sub_zero]
  · rw [ite_eq_right h]
    have hc := card_glue_of_not_rel s a b h
    omega

end Finite
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PermEuler
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]

omit [DecidableEq D] in
lemma sameCycle_le_of_apply {p : Perm D} {s : Setoid D}
    (h : ∀ x, s x (p x)) : SameCycle.setoid p ≤ s := by
  intro a b hab
  obtain ⟨n,rfl⟩ := hab.exists_nat_pow_eq
  clear hab
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply]
    exact s.trans' ih (h _)

lemma sameCycle_swap_le {s : Setoid D} {a b : D} (h : s a b) :
    SameCycle.setoid (swap a b) ≤ s := by
  apply sameCycle_le_of_apply
  intro x
  by_cases ha : x = a
  · subst x; simpa using h
  by_cases hb : x = b
  · subst x; simpa using s.symm' h
  · simp [swap_apply_of_ne_of_ne ha hb]

omit [DecidableEq D] in
lemma sameCycle_mul_le {s : Setoid D} {p q : Perm D}
    (hp : SameCycle.setoid p ≤ s) (hq : SameCycle.setoid q ≤ s) :
    SameCycle.setoid (p*q) ≤ s := by
  apply sameCycle_le_of_apply
  intro x
  exact s.trans' (hq (SameCycle.rfl.apply_right)) (hp (SameCycle.rfl.apply_right))

lemma sameCycle_glue {p : Perm D} {s : Setoid D} (h : SameCycle.setoid p ≤ s) (a b : D) :
    SameCycle.setoid (p * swap a b) ≤ glue s a b :=
  sameCycle_mul_le (h.trans (le_glue s a b)) (sameCycle_swap_le (glue_pair s a b))

/-- The Euler potential increases by at most one on adjoining a paired side.
If the side joins different components, the face cycles merge and the bound
is an equality. This is the combinatorial source of the genus inequality. -/
lemma potential_step {p : Perm D} {s : Setoid D} (h : SameCycle.setoid p ≤ s)
    (a b : D) :
    cycles (p * swap a b) - 2 * (Nat.card (Quotient (glue s a b)) : ℤ) ≤
      cycles p - 2 * (Nat.card (Quotient s) : ℤ) + 1 := by
  rw [card_glue]
  by_cases hs : s a b
  · rw [ite_eq_left hs,sub_zero]
    by_cases hab : a = b
    · subst b
      have he : swap a a = (1 : Perm D) := swap_self a
      rw [he,mul_one]
      omega
    by_cases hp : p.SameCycle a b
    · rw [cycles_split_right p hab hp]
      omega
    · have hc := cycles_merge_right p hp
      omega
  · rw [ite_eq_right hs]
    have hp : ¬ p.SameCycle a b := fun hp => hs (h hp)
    have hc := cycles_merge_right p hp
    omega

/-- Components after adjoining a finite list of side pairings. -/
def joins (s : Setoid D) : List (D × D) → Setoid D
  | [] => s
  | (a,b)::l => joins (glue s a b) l

def swaps (l : List (D × D)) : Perm D := (l.map (fun ab => swap ab.1 ab.2)).prod

omit [DecidableEq D] [Fintype D] in
lemma le_joins (s : Setoid D) (l : List (D × D)) : s ≤ joins s l := by
  induction l generalizing s with
  | nil => exact le_rfl
  | cons ab l ih => exact (le_glue s ab.1 ab.2).trans (ih _)

omit [DecidableEq D] [Fintype D] in
lemma joins_le (s t : Setoid D) (l : List (D × D)) (hs : s ≤ t)
    (hl : ∀ ab ∈ l, t ab.1 ab.2) : joins s l ≤ t := by
  induction l generalizing s with
  | nil => exact hs
  | cons ab l ih =>
    exact ih _ (glue_le s ab.1 ab.2 hs (hl ab (by simp)))
      (fun cd hc => hl cd (by simp [hc]))

lemma sameCycle_joins {p : Perm D} {s : Setoid D} (h : SameCycle.setoid p ≤ s)
    (l : List (D × D)) : SameCycle.setoid (p * swaps l) ≤ joins s l := by
  induction l generalizing p s with
  | nil => simpa [swaps,joins] using h
  | cons ab l ih =>
    simpa [swaps,joins,← mul_assoc] using ih (sameCycle_glue h ab.1 ab.2)

/-- The full finite combinatorial Euler inequality before identifying the
final components with a particular surface. -/
theorem potential_list {p : Perm D} {s : Setoid D} (h : SameCycle.setoid p ≤ s)
    (l : List (D × D)) :
    cycles (p * swaps l) - 2 * (Nat.card (Quotient (joins s l)) : ℤ) ≤
      cycles p - 2 * (Nat.card (Quotient s) : ℤ) + l.length := by
  induction l generalizing p s with
  | nil => simp [swaps,joins]
  | cons ab l ih =>
    have hh := ih (sameCycle_glue h ab.1 ab.2)
    have hs := potential_step h ab.1 ab.2
    simp only [swaps,List.map_cons,List.prod_cons,← mul_assoc,joins] at *
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    omega

end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.ColoredApex
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]

omit [DecidableEq D] [Fintype D] in
lemma sameCycle_subtypePerm_iff {P : D → Prop} (p : Perm D)
    (hp : ∀ x, P (p x) ↔ P x) (a b : Subtype P) :
    (p.subtypePerm hp).SameCycle a b ↔ p.SameCycle a.val b.val := by
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨n,?_⟩
    have h := congrArg Subtype.val hn
    simpa only [subtypePerm_zpow,subtypePerm_apply] using h
  · rintro ⟨n,hn⟩
    refine ⟨n,?_⟩
    apply Subtype.ext
    simpa only [subtypePerm_zpow,subtypePerm_apply] using hn

namespace PictureMap
variable (c : D → Bool) (M : PictureMap D)

def apexCount : ℕ := Nat.card (Quotient ((SameCycle.setoid M.vertex).comap
  (Subtype.val : {x : D // c x = true} → D)))

def apexPerm (h : ∀ x, c (M.vertex x) = c x) : Perm {x : D // c x = true} :=
  M.vertex.subtypePerm (fun x => by rw [h x])

lemma apexCount_eq (h : ∀ x, c (M.vertex x) = c x) :
    (M.apexCount c : ℤ) = cycles (M.apexPerm c h) := by
  rw [cycles_eq_card_classes]
  congr 1
  apply Nat.card_congr
  exact Quotient.congrRight (fun a b => (sameCycle_subtypePerm_iff M.vertex _ a b).symm)

omit [DecidableEq D] in
lemma color_of_sameCycle (h : ∀ x, c (M.vertex x) = c x) {a b : D}
    (hab : M.vertex.SameCycle a b) : c a = c b := by
  exact (sameCycle_le_of_apply (s := Setoid.ker c) (fun x => (h x).symm)) hab

omit [DecidableEq D] in
lemma radial_far {a b : D} (h : ∀ x, c (M.vertex x) = c x)
    (ha : c a = true) (hb : c (M.edge b) = false) :
    ¬ M.vertex.SameCycle a (M.edge b) := by
  intro he
  have hc := M.color_of_sameCycle c h he
  rw [ha,hb] at hc
  exact Bool.noConfusion hc

omit [Fintype D] in
lemma switch_color (h : ∀ x, c (M.vertex x) = c x) {a b : D}
    (hab : c a = c b) (hfar : c (M.edge a) = c (M.edge b)) :
    ∀ x, c ((M.switch a b).vertex x) = c x := by
  intro x
  rw [M.vertex_switch]
  simp only [mul_apply,h,Equiv.apply_swap_eq_self hfar,Equiv.apply_swap_eq_self hab]

omit [Fintype D] in
lemma apexPerm_switch (h : ∀ x, c (M.vertex x) = c x) {a b : D}
    (ha : c a = true) (hb : c b = true)
    (hfa : c (M.edge a) = false) (hfb : c (M.edge b) = false) :
    (M.switch a b).apexPerm c (M.switch_color c h (ha.trans hb.symm) (hfa.trans hfb.symm)) =
      M.apexPerm c h * swap (⟨a,ha⟩ : {x : D // c x = true}) ⟨b,hb⟩ := by
  ext x
  simp only [apexPerm,subtypePerm_apply,mul_apply]
  rw [M.vertex_switch]
  simp only [mul_apply]
  have hv : (swap (⟨a,ha⟩ : {x : D // c x = true}) ⟨b,hb⟩ x).val = swap a b x.val :=
    (Subtype.val_injective.swap_apply ⟨a,ha⟩ ⟨b,hb⟩ x).symm
  rw [hv]
  have hc : c (swap a b x.val) = true := by
    rw [Equiv.apply_swap_eq_self (ha.trans hb.symm)]
    exact x.property
  have hna : swap a b x.val ≠ M.edge a := by
    intro he; rw [he,hfa] at hc; exact Bool.noConfusion hc
  have hnb : swap a b x.val ≠ M.edge b := by
    intro he; rw [he,hfb] at hc; exact Bool.noConfusion hc
  rw [swap_apply_of_ne_of_ne hna hnb]

/-- The termination measure counts actual apex vertex instances, rather than
all vertices: at each repeated radial-label switch this increases by one. -/
theorem switch_apexCount (h : ∀ x, c (M.vertex x) = c x) {a b : D}
    (hne : a ≠ b) (hv : M.vertex.SameCycle a b)
    (ha : c a = true) (hb : c b = true)
    (hfa : c (M.edge a) = false) (hfb : c (M.edge b) = false) :
    (M.switch a b).apexCount c = M.apexCount c + 1 := by
  have hc : ∀ x, c ((M.switch a b).vertex x) = c x :=
    M.switch_color c h (ha.trans hb.symm) (hfa.trans hfb.symm)
  have hs : (M.apexPerm c h).SameCycle ⟨a,ha⟩ ⟨b,hb⟩ :=
    (sameCycle_subtypePerm_iff M.vertex _ _ _).mpr hv
  have hn : (⟨a,ha⟩ : {x : D // c x = true}) ≠ ⟨b,hb⟩ :=
    fun he => hne (congrArg Subtype.val he)
  have he := cycles_split_right (M.apexPerm c h) hn hs
  rw [← M.apexPerm_switch c h ha hb hfa hfb] at he
  rw [← (M.switch a b).apexCount_eq c hc,← M.apexCount_eq c h] at he
  omega

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end
end

-- MODULE OAI.Fused.B0011
section
-- SOURCE OAI.Geometry.HyperbolicGroups.InvolutionPairs
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
variable {D : Type*} [DecidableEq D]

lemma involution_swap_sq (p : Perm D) (hp : p * p = 1) (a : D) :
    (swap a (p a) * p) * (swap a (p a) * p) = 1 := by
  have haa : p (p a) = a := congrArg (fun q : Perm D => q a) hp
  have hc : p * swap a (p a) = swap a (p a) * p := by
    rw [mul_swap_eq_swap_mul,haa,swap_comm (p a) a]
  calc
    _ = swap a (p a) * (p * swap a (p a)) * p := by group
    _ = swap a (p a) * (swap a (p a) * p) * p := by rw [hc]
    _ = 1 := by rw [← mul_assoc,swap_mul_self,one_mul,hp]

variable [Fintype D]

lemma involution_swap_support (p : Perm D) (hp : p * p = 1) (a : D) :
    (swap a (p a) * p).support = p.support \ {a,p a} := by
  have hh : ∀ x, p (p x) = x := fun x => congrArg (fun q : Perm D => q x) hp
  ext x
  by_cases ha : x = a
  · subst x; simp
  by_cases hb : x = p a
  · subst x; simp [hh]
  have hpa : p x ≠ a := fun he => hb (by rw [← hh x,he])
  have hpb : p x ≠ p a := p.injective.ne ha
  simp [mem_support,mul_apply,swap_apply_of_ne_of_ne hpa hpb,ha,hb]

lemma involution_swap_card (p : Perm D) (hp : p * p = 1) {a : D} (ha : p a ≠ a) :
    (swap a (p a) * p).support.card + 2 = p.support.card := by
  rw [involution_swap_support p hp]
  have hs : ({a,p a} : Finset D) ⊆ p.support := by
    intro x hx
    rcases Finset.mem_insert.mp hx with hx | hx
    · subst x; exact mem_support.mpr ha
    · have he := Finset.mem_singleton.mp hx
      subst x
      have hh : p (p a) = a := congrArg (fun q : Perm D => q a) hp
      exact mem_support.mpr (by rw [hh]; exact ha.symm)
  have hc := Finset.card_sdiff_add_card_eq_card hs
  simpa [ha,ha.symm] using hc

/-- Every finite involution is a product of its actual paired points, with
exactly half the support cardinal many transpositions. -/
theorem involution_pairs (p : Perm D) (hp : p * p = 1) :
    ∃ l : List (D × D),
      (l.map (fun ab => swap ab.1 ab.2)).prod = p ∧
      2 * l.length = p.support.card ∧
      ∀ ab ∈ l, ab.1 ≠ ab.2 ∧ p ab.1 = ab.2 := by
  generalize hn : p.support.card = n
  induction n using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    by_cases he : p = 1
    · subst p
      exact ⟨[],by simp,by simpa using hn,by simp⟩
    obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr (fun hh => he (support_eq_empty_iff.mp hh))
    have hpa : p a ≠ a := mem_support.mp ha
    let q := swap a (p a) * p
    have hq : q * q = 1 := involution_swap_sq p hp a
    have hlt : q.support.card < n := by
      rw [← hn]
      exact card_support_swap_mul hpa
    obtain ⟨l,hl,hcard,hpairs⟩ := ih q.support.card hlt q hq rfl
    refine ⟨(a,p a)::l,?_,?_,?_⟩
    · simp only [List.map_cons,List.prod_cons]
      rw [hl]
      simp [q,← mul_assoc]
    · have hc := involution_swap_card p hp hpa
      simp only [List.length_cons]
      dsimp only [q] at hcard
      omega
    · intro ab hab
      rcases List.mem_cons.mp hab with rfl | hab
      · exact ⟨hpa.symm,rfl⟩
      obtain ⟨hnab,heab⟩ := hpairs ab hab
      have hmem : ab.1 ∈ q.support := mem_support.mpr (by rw [heab]; exact hnab.symm)
      have houtside : ab.1 ≠ a ∧ ab.1 ≠ p a := by
        change ab.1 ∈ (swap a (p a) * p).support at hmem
        rw [involution_swap_support p hp] at hmem
        simpa only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,not_or] using (Finset.mem_sdiff.mp hmem).2
      have hpp : p (p ab.1) = ab.1 := congrArg (fun q : Perm D => q ab.1) hp
      have hza : p ab.1 ≠ a := fun he => houtside.2 (by rw [← hpp,he])
      have hzb : p ab.1 ≠ p a := p.injective.ne houtside.1
      exact ⟨hnab,by simpa [q,mul_apply,swap_apply_of_ne_of_ne hza hzb] using heab⟩

end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.SetoidRestrict
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv
attribute [local instance] Classical.propDecidable
variable {D : Type*}

/-- Restricting an equivalence relation to an invariant part and its complement
partitions its actual quotient, not merely its representatives. -/
theorem card_quotient_split [Finite D] (s : Setoid D) (P : D → Prop)
    (hP : ∀ {x y}, s x y → (P x ↔ P y)) :
    Nat.card (Quotient s) =
      Nat.card (Quotient (s.comap (Subtype.val : Subtype P → D))) +
      Nat.card (Quotient (s.comap (Subtype.val : {x : D // ¬ P x} → D))) := by
  classical
  let qP : Quotient s → Prop := Quotient.lift P (fun _ _ h => propext (hP h))
  let e₁ := Equiv.subtypeQuotientEquivQuotientSubtype P (s₁ := s)
    (s₂ := s.comap Subtype.val) qP (fun _ => Iff.rfl) (fun _ _ => Iff.rfl)
  let e₂ := Equiv.subtypeQuotientEquivQuotientSubtype (fun x => ¬ P x) (s₁ := s)
    (s₂ := s.comap Subtype.val) (fun q => ¬ qP q) (fun _ => Iff.rfl) (fun _ _ => Iff.rfl)
  have hc := Nat.card_congr (Equiv.Set.sumCompl {q : Quotient s | qP q})
  rw [Nat.card_sum] at hc
  rw [← Nat.card_congr e₁,← Nat.card_congr e₂]
  exact hc.symm

/-- For invariant subsets, taking the join of equivalence relations commutes
with restriction. The invariant hypothesis is essential. -/
theorem comap_sup_of_invariant (r s : Setoid D) (P : D → Prop)
    (hr : ∀ {x y}, r x y → (P x ↔ P y))
    (hs : ∀ {x y}, s x y → (P x ↔ P y)) :
    (r ⊔ s).comap (Subtype.val : Subtype P → D) =
      r.comap Subtype.val ⊔ s.comap Subtype.val := by
  classical
  let t : Setoid (Subtype P) := r.comap Subtype.val ⊔ s.comap Subtype.val
  let f : D → Option (Quotient t) := fun x => if h : P x then some (Quotient.mk t ⟨x,h⟩) else none
  have hf : ∀ (u : Setoid D), (∀ {x y}, u x y → (P x ↔ P y)) →
      u.comap (Subtype.val : Subtype P → D) ≤ t → u ≤ Setoid.ker f := by
    intro u hu ht x y hxy
    change f x = f y
    by_cases hx : P x
    · have hy := (hu hxy).mp hx
      simp only [f,dite_eq_left hx,dite_eq_left hy]
      exact congrArg some (Quotient.sound (ht hxy))
    · have hy : ¬ P y := fun hy => hx ((hu hxy).mpr hy)
      simp only [f,dite_eq_right hx,dite_eq_right hy]
  have hjoin : r ⊔ s ≤ Setoid.ker f := sup_le (hf r hr le_sup_left) (hf s hs le_sup_right)
  apply le_antisymm
  · intro x y hxy
    have he := hjoin hxy
    change f x.val = f y.val at he
    simp only [f,dite_eq_left x.property,dite_eq_left y.property,Option.some.injEq] at he
    exact Quotient.exact he
  · apply sup_le
    · intro x y hxy; exact (le_sup_left : r ≤ r ⊔ s) hxy
    · intro x y hxy; exact (le_sup_right : s ≤ r ⊔ s) hxy

end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.QuotientSum
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv
attribute [local instance] Classical.propDecidable
variable {D A : Type*}

/-- Exact class decomposition under an invariant predicate. -/
def quotientSplitEquiv (s : Setoid D) (P : D → Prop)
    (hP : ∀ {x y}, s x y → (P x ↔ P y)) :
    Quotient (s.comap (Subtype.val : Subtype P → D)) ⊕
      Quotient (s.comap (Subtype.val : {x : D // ¬ P x} → D)) ≃ Quotient s := by
  classical
  let qP : Quotient s → Prop := Quotient.lift P (fun _ _ h => propext (hP h))
  let e₁ := Equiv.subtypeQuotientEquivQuotientSubtype P (s₁ := s)
    (s₂ := s.comap Subtype.val) qP (fun _ => Iff.rfl) (fun _ _ => Iff.rfl)
  let e₂ := Equiv.subtypeQuotientEquivQuotientSubtype (fun x => ¬ P x) (s₁ := s)
    (s₂ := s.comap Subtype.val) (fun q => ¬ qP q) (fun _ => Iff.rfl) (fun _ _ => Iff.rfl)
  exact (e₁.symm.sumCongr e₂.symm).trans (Equiv.sumCompl qP)

@[simp] lemma quotientSplitEquiv_inl (s : Setoid D) (P : D → Prop)
    (hP : ∀ {x y}, s x y → (P x ↔ P y)) (x : Subtype P) :
    quotientSplitEquiv s P hP (Sum.inl (Quotient.mk _ x)) = Quotient.mk s x.val := rfl

@[simp] lemma quotientSplitEquiv_inr (s : Setoid D) (P : D → Prop)
    (hP : ∀ {x y}, s x y → (P x ↔ P y)) (x : {x : D // ¬ P x}) :
    quotientSplitEquiv s P hP (Sum.inr (Quotient.mk _ x)) = Quotient.mk s x.val := rfl

variable [Fintype D] [AddCommMonoid A]

/-- Sum of a weight ONCE per actual equivalence class. -/
def classSum (s : Setoid D) (w : D → A) (hw : s ≤ Setoid.ker w) : A := by
  classical
  exact ∑ q : Quotient s, Quotient.lift w (fun _ _ h => hw h) q

/-- Restriction partitions the exact sum of class weights. -/
theorem classSum_split (s : Setoid D) (w : D → A) (hw : s ≤ Setoid.ker w)
    (P : D → Prop) (hP : ∀ {x y}, s x y → (P x ↔ P y)) :
    classSum s w hw =
      classSum (s.comap (Subtype.val : Subtype P → D)) (w ∘ Subtype.val) (fun _ _ h => hw h) +
      classSum (s.comap (Subtype.val : {x : D // ¬ P x} → D)) (w ∘ Subtype.val) (fun _ _ h => hw h) := by
  classical
  let e := quotientSplitEquiv s P hP
  let v : Quotient s → A := Quotient.lift w (fun _ _ h => hw h)
  let v₁ : Quotient (s.comap (Subtype.val : Subtype P → D)) → A :=
    Quotient.lift (w ∘ Subtype.val) (fun _ _ h => hw h)
  let v₂ : Quotient (s.comap (Subtype.val : {x : D // ¬ P x} → D)) → A :=
    Quotient.lift (w ∘ Subtype.val) (fun _ _ h => hw h)
  have he : ∀ x, Sum.elim v₁ v₂ x = v (e x) := by
    intro x
    cases x with
    | inl x => induction x using Quotient.inductionOn; rfl
    | inr x => induction x using Quotient.inductionOn; rfl
  have hh := Fintype.sum_equiv e (Sum.elim v₁ v₂) v he
  rw [Fintype.sum_sum_type] at hh
  exact hh.symm

end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.WordDisk
section
namespace OAI

section
section


/-! Algebraic van Kampen existence, with actual words and area-counted local
moves (not a finiteness or isoperimetric assumption). Free cancellation has
zero cost; each orientation of a listed relator disk has cost one. -/
noncomputable section
namespace HyperbolicObstruction.WordPictures

variable {A : Type*}
abbrev Word (A : Type*) := List (A × Bool)

inductive Move (R : Set (Word A)) : Word A → Word A → ℕ → Prop
  | free {u v} : FreeGroup.Red.Step u v → Move R u v 0
  | face (l r w) (h : w ∈ R) : Move R (l ++ w ++ r) (l ++ r) 1
  | reverseFace (l r w) (h : w ∈ R) :
      Move R (l ++ FreeGroup.invRev w ++ r) (l ++ r) 1

inductive Homotopy (R : Set (Word A)) : Word A → Word A → ℕ → Prop
  | refl (w) : Homotopy R w w 0
  | move {u v n} : Move R u v n → Homotopy R u v n
  | symm {u v n} : Homotopy R u v n → Homotopy R v u n
  | trans {u v w m n} : Homotopy R u v m → Homotopy R v w n → Homotopy R u w (m+n)

namespace Move
variable {R : Set (Word A)} {u v : Word A} {n : ℕ}
lemma contextual (h : Move R u v n) (l r : Word A) :
    Move R (l ++ u ++ r) (l ++ v ++ r) n := by
  cases h with
  | free h => exact free (h.append_left.append_right)
  | face l' r' w h => simpa only [List.append_assoc] using face (l++l') (r'++r) w h
  | reverseFace l' r' w h =>
      simpa only [List.append_assoc] using reverseFace (l++l') (r'++r) w h

lemma reverse (h : Move R u v n) : Move R (FreeGroup.invRev u) (FreeGroup.invRev v) n := by
  cases h with
  | free h => exact free h.invRev
  | face l r w h =>
    simpa only [FreeGroup.invRev_append,List.append_assoc] using
      reverseFace (FreeGroup.invRev r) (FreeGroup.invRev l) w h
  | reverseFace l r w h =>
    simpa only [FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc] using
      face (FreeGroup.invRev r) (FreeGroup.invRev l) w h
end Move

namespace Homotopy
variable {R : Set (Word A)} {u v w : Word A} {n : ℕ}
lemma contextual (h : Homotopy R u v n) (l r : Word A) :
    Homotopy R (l ++ u ++ r) (l ++ v ++ r) n := by
  induction h with
  | refl => exact refl _
  | move h => exact move (h.contextual l r)
  | symm h ih => exact ih.symm
  | trans h h' ih ih' => exact ih.trans ih'
lemma reverse (h : Homotopy R u v n) :
    Homotopy R (FreeGroup.invRev u) (FreeGroup.invRev v) n := by
  induction h with
  | refl => exact refl _
  | move h => exact move h.reverse
  | symm h ih => exact ih.symm
  | trans h h' ih ih' => exact ih.trans ih'

lemma of_reduction (h : FreeGroup.Red u v) : Homotopy R u v 0 := by
  induction h with
  | refl => exact refl _
  | tail h h' ih => simpa using ih.trans (move (.free h'))

/-- Equality in the free group uses only free folds, not a face relator. -/
lemma free (h : FreeGroup.mk u = FreeGroup.mk v) : Homotopy R u v 0 := by
  obtain ⟨z,hz,hz'⟩ := FreeGroup.Red.exact.mp h
  simpa using (of_reduction hz).trans (of_reduction hz').symm

lemma append {m : ℕ} (h : Homotopy R u v n) (h' : Homotopy R w [] m) :
    Homotopy R (u++w) v (n+m) := by
  have h1 : Homotopy R (u++w) (v++w) n := by
    simpa using h.contextual [] w
  have h2 : Homotopy R (v++w) v m := by
    simpa using h'.contextual v []
  exact h1.trans h2

lemma append_null {v : Word A} {m : ℕ} (h : Homotopy R u [] n)
    (h' : Homotopy R v [] m) : Homotopy R (u++v) [] (n+m) := h.append h'

lemma conjugate (h : Homotopy R u [] n) (q : Word A) :
    Homotopy R (q++u++FreeGroup.invRev q) [] n := by
  have h1 : Homotopy R (q++u++FreeGroup.invRev q) (q++FreeGroup.invRev q) n := by
    simpa using h.contextual q (FreeGroup.invRev q)
  have h2 : Homotopy R (q++FreeGroup.invRev q) [] 0 := free (by
    rw [← FreeGroup.mul_mk,← FreeGroup.inv_mk,← FreeGroup.one_eq_mk,mul_inv_cancel])
  simpa using h1.trans h2
end Homotopy

/-- Freely represented words admitting a finite disk construction. -/
def nullSubgroup (R : Set (Word A)) : Subgroup (FreeGroup A) where
  carrier := {g | ∃ w, FreeGroup.mk w = g ∧ ∃ n, Homotopy R w [] n}
  one_mem' := ⟨[],rfl,0,.refl _⟩
  mul_mem' := by
    rintro _ _ ⟨u,rfl,m,hu⟩ ⟨v,rfl,n,hv⟩
    exact ⟨u++v,rfl,m+n,hu.append_null hv⟩
  inv_mem' := by
    rintro _ ⟨u,rfl,n,hu⟩
    exact ⟨FreeGroup.invRev u,rfl,n,by simpa using hu.reverse⟩

instance (R : Set (Word A)) : (nullSubgroup R).Normal where
  conj_mem := by
    rintro _ ⟨u,rfl,n,hu⟩ g
    obtain ⟨q,rfl⟩ := Quot.exists_rep g
    exact ⟨q++u++FreeGroup.invRev q,rfl,n,hu.conjugate q⟩

lemma relators_in_null (R : Set (Word A)) : FreeGroup.mk '' R ⊆ nullSubgroup R := by
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨w,rfl,1,by simpa using (Homotopy.move (Move.face [] [] w hw))⟩

/-- Null words in the ordinary presented group have a finite area-counted
word disk. No boundedness, reducedness or planarity premise is required. -/
theorem existence {R : Set (Word A)} (w : Word A)
    (h : PresentedGroup.mk (FreeGroup.mk '' R) (FreeGroup.mk w) = 1) :
    ∃ n, Homotopy R w [] n := by
  have hg := PresentedGroup.mk_eq_one_iff.mp h
  have hh := (Subgroup.normalClosure_le_normal (relators_in_null R)) hg
  obtain ⟨v,he,n,hv⟩ := hh
  exact ⟨n,by simpa using (Homotopy.free he.symm).trans hv⟩

lemma move_sound {R : Set (Word A)} {u v : Word A} {n : ℕ} (h : Move R u v n) :
    PresentedGroup.mk (FreeGroup.mk '' R) (FreeGroup.mk u) =
      PresentedGroup.mk (FreeGroup.mk '' R) (FreeGroup.mk v) := by
  let f := PresentedGroup.mk (FreeGroup.mk '' R)
  cases h with
  | free h => exact congrArg f (Quot.sound h)
  | face l r w h =>
    have hw : f (FreeGroup.mk w) = 1 := PresentedGroup.one_of_mem ⟨w,h,rfl⟩
    change f _ = f _
    simp only [← FreeGroup.mul_mk,map_mul,hw,mul_one]
  | reverseFace l r w h =>
    have hw : f (FreeGroup.mk w) = 1 := PresentedGroup.one_of_mem ⟨w,h,rfl⟩
    change f _ = f _
    simp only [← FreeGroup.mul_mk,← FreeGroup.inv_mk,map_mul,map_inv,hw,inv_one,mul_one]

lemma sound {R : Set (Word A)} {u v : Word A} {n : ℕ} (h : Homotopy R u v n) :
    PresentedGroup.mk (FreeGroup.mk '' R) (FreeGroup.mk u) =
      PresentedGroup.mk (FreeGroup.mk '' R) (FreeGroup.mk v) := by
  induction h with
  | refl => rfl
  | move h => exact move_sound h
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'

end HyperbolicObstruction.WordPictures
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.WordSubstitution
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.WordPictures
variable {A B : Type*}
variable (c : A × Bool → Word B) (hc : ∀ e, c (e.1,!e.2) = FreeGroup.invRev (c e))

include hc

lemma substitute_reverse (z : Word A) :
    (FreeGroup.invRev z).flatMap c = FreeGroup.invRev (z.flatMap c) := by
  induction z with
  | nil => rfl
  | cons e z ih =>
    rw [FreeGroup.invRev_cons,List.flatMap_append,ih,List.flatMap_cons,FreeGroup.invRev_append]
    congr 1
    change c (e.1,!e.2) ++ [] = FreeGroup.invRev (c e)
    simpa only [List.append_nil] using hc e

lemma substitute_free_step {z t : Word A} (h : FreeGroup.Red.Step z t) :
    FreeGroup.mk (z.flatMap c) = FreeGroup.mk (t.flatMap c) := by
  cases h with
  | @not l r x b =>
    simp only [List.flatMap_append,List.flatMap_cons]
    rw [hc (x,b)]
    simp only [← FreeGroup.mul_mk,← FreeGroup.inv_mk]
    group

namespace Move
variable {R : Set (Word A)} {S : Set (Word B)} {C k : ℕ}
variable (hR : ∀ z ∈ R, ∃ a ≤ C, Homotopy S (z.flatMap c) [] a)
include hR

lemma substitute {z t : Word A} (h : Move R z t k) :
    ∃ a ≤ C * k, Homotopy S (z.flatMap c) (t.flatMap c) a := by
  cases h with
  | free h => exact ⟨0,by simp,Homotopy.free (substitute_free_step c hc h)⟩
  | face l r z hz =>
    obtain ⟨a,ha,hh⟩ := hR z hz
    refine ⟨a,by simpa using ha,?_⟩
    simpa only [List.flatMap_append,List.append_nil] using hh.contextual (l.flatMap c) (r.flatMap c)
  | reverseFace l r z hz =>
    obtain ⟨a,ha,hh⟩ := hR z hz
    refine ⟨a,by simpa using ha,?_⟩
    simpa only [List.flatMap_append,substitute_reverse c hc,FreeGroup.invRev_empty,List.append_nil] using
      hh.reverse.contextual (l.flatMap c) (r.flatMap c)
end Move

namespace Homotopy
variable {R : Set (Word A)} {S : Set (Word B)} {C k : ℕ}
variable (hR : ∀ z ∈ R, ∃ a ≤ C, Homotopy S (z.flatMap c) [] a)
include hR

/-- Quantitative substitution of proved literal relator disks. All contexts,
free folds, reverse relators and intermediate words are retained. -/
theorem substitute {z t : Word A} (h : Homotopy R z t k) :
    ∃ a ≤ C * k, Homotopy S (z.flatMap c) (t.flatMap c) a := by
  induction h with
  | refl => exact ⟨0,by simp,Homotopy.refl _⟩
  | move h => exact h.substitute c hc hR
  | symm h ih => obtain ⟨a,ha,hh⟩ := ih; exact ⟨a,ha,hh.symm⟩
  | trans h h' ih ih' =>
    obtain ⟨a,ha,hh⟩ := ih
    obtain ⟨b,hb,hh'⟩ := ih'
    exact ⟨a+b,by rw [Nat.mul_add]; exact Nat.add_le_add ha hb,hh.trans hh'⟩
end Homotopy
end HyperbolicObstruction.WordPictures
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.CycleDecomposition
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.ConeWalks
open SimpleGraph
variable {V A : Type*} {G : SimpleGraph V} [AddCommGroup A]

def chain (c : G.Dart → A) {u v : V} (p : G.Walk u v) : A := (p.darts.map c).sum
@[simp] lemma chain_nil (c : G.Dart → A) (u : V) : chain c (.nil : G.Walk u u) = 0 := rfl
@[simp] lemma chain_cons (c : G.Dart → A) {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    chain c (.cons h p) = c ⟨(u,v),h⟩ + chain c p := rfl
@[simp] lemma chain_append (c : G.Dart → A) {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    chain c (p.append q) = chain c p + chain c q := by simp [chain]

/-- A simple loop with its actual base vertex and edge traversals. -/
abbrev Circuit (G : SimpleGraph V) := Σ a : V, {p : G.Walk a a // p.IsCycle}
def perimeter (cs : List (Circuit G)) : ℕ := (cs.map (fun c => c.2.val.length)).sum
def total (c : G.Dart → A) (cs : List (Circuit G)) : A := (cs.map (fun q => chain c q.2.val)).sum
@[simp] lemma perimeter_nil : perimeter ([] : List (Circuit G)) = 0 := rfl
@[simp] lemma perimeter_cons (q : Circuit G) (cs : List (Circuit G)) :
    perimeter (q::cs) = q.2.val.length + perimeter cs := rfl
@[simp] lemma total_nil (c : G.Dart → A) : total c [] = 0 := rfl
@[simp] lemma total_cons (c : G.Dart → A) (q : Circuit G) (cs : List (Circuit G)) :
    total c (q::cs) = chain c q.2.val + total c cs := rfl

lemma short_loop_chain (c : G.Dart → A) (hc : ∀ d, c d.symm = -c d)
    {u v : V} (h : G.Adj u v) (p : G.Walk v u) (hp : p.length + 1 < 3) :
    chain c (.cons h p) = 0 := by
  cases p with
  | nil => exact (h.ne rfl).elim
  | @cons v w u h' p =>
    have hp0 : p.length = 0 := by simp only [Walk.length_cons] at hp; omega
    have hn := Walk.length_eq_zero_iff.mp hp0
    cases hn
    have hh := hc ⟨(u,v),h⟩
    simpa only [chain_cons,chain_nil,add_zero,hh,add_neg_cancel] using
      (show c ⟨(u,v),h⟩ + c ⟨(v,u),h'⟩ = 0 by
        rw [show c ⟨(v,u),h'⟩ = -c ⟨(u,v),h⟩ from hh,add_neg_cancel])

/-- Loop erasure WITH the removed simple circuits retained, preserving the
exact signed edge chain. This is stronger than existence of an elementary
cycle and does not discard a nonzero cellular chain. -/
theorem decompose_walk (c : G.Dart → A) (hc : ∀ d, c d.symm = -c d)
    {u v : V} (p : G.Walk u v) :
    ∃ (q : G.Walk u v) (cs : List (Circuit G)), q.IsPath ∧
      chain c p = chain c q + total c cs ∧ q.length + perimeter cs ≤ p.length := by
  classical
  induction p with
  | nil => exact ⟨.nil,[],Walk.IsPath.nil,by simp,by simp⟩
  | @cons u v w h p ih =>
    obtain ⟨q,cs,hq,he,hl⟩ := ih
    by_cases hu : u ∈ q.support
    · let a := q.takeUntil u hu
      let b := q.dropUntil u hu
      have hab : a.append b = q := q.take_spec hu
      have ha : a.IsPath := hq.takeUntil hu
      have hb : b.IsPath := hq.dropUntil hu
      have hlab : a.length + b.length = q.length := by rw [← Walk.length_append,hab]
      have heab : chain c a + chain c b = chain c q := by rw [← chain_append,hab]
      by_cases hlen : 3 ≤ a.length + 1
      · have hcy : (Walk.cons h a).IsCycle := by
          apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
          exact ⟨by simpa using ha,hlen⟩
        refine ⟨b,⟨u,⟨Walk.cons h a,hcy⟩⟩::cs,hb,?_,?_⟩
        · simp only [chain_cons,total_cons]
          rw [he,← heab]
          abel
        · simp only [perimeter_cons,Walk.length_cons]
          omega
      · have hz := short_loop_chain c hc h a (by omega)
        refine ⟨b,cs,hb,?_,?_⟩
        · rw [chain_cons,he,← heab]
          have hz' : c ⟨(u,v),h⟩ + chain c a = 0 := hz
          calc
            _ = (c ⟨(u,v),h⟩ + chain c a) + (chain c b + total c cs) := by abel
            _ = _ := by rw [hz',zero_add]
        · simp only [Walk.length_cons]
          omega
    · refine ⟨.cons h q,cs,hq.cons hu,?_,?_⟩
      · simp only [chain_cons,he,add_assoc]
      · simp only [Walk.length_cons]
        omega

/-- Every closed macro walk splits into simple cycles and cancelling
backtracks, with exact signed cone chain and nonincreasing total perimeter. -/
theorem decompose_closed (c : G.Dart → A) (hc : ∀ d, c d.symm = -c d)
    {u : V} (p : G.Walk u u) :
    ∃ cs : List (Circuit G), chain c p = total c cs ∧ perimeter cs ≤ p.length := by
  obtain ⟨q,cs,hq,he,hl⟩ := decompose_walk c hc p
  have hn := Walk.isPath_iff_nil.mp hq
  cases hn
  exact ⟨cs,by simpa using he,by simpa using hl⟩

end HyperbolicObstruction.ConeWalks
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.GraphGroupWalk
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.GraphGroupWalk
open SimpleGraph
variable {V H : Type*} {G : SimpleGraph V} [Group H]

def eval (c : G.Dart → H) {u v : V} (p : G.Walk u v) : H := (p.darts.map c).prod
@[simp] lemma eval_nil (c : G.Dart → H) (u : V) : eval c (.nil : G.Walk u u) = 1 := rfl
@[simp] lemma eval_cons (c : G.Dart → H) {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    eval c (.cons h p) = c ⟨(u,v),h⟩ * eval c p := rfl
@[simp] lemma eval_append (c : G.Dart → H) {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    eval c (p.append q) = eval c p * eval c q := by simp [eval]

lemma short_loop_eval (c : G.Dart → H) (hc : ∀ d, c d.symm = (c d)⁻¹)
    {u v : V} (h : G.Adj u v) (p : G.Walk v u) (hp : p.length + 1 < 3) :
    eval c (.cons h p) = 1 := by
  cases p with
  | nil => exact (h.ne rfl).elim
  | @cons v w u h' p =>
    have hp0 : p.length = 0 := by simp only [Walk.length_cons] at hp; omega
    have hn := Walk.length_eq_zero_iff.mp hp0
    cases hn
    have hh := hc ⟨(u,v),h⟩
    simp only [eval_cons,eval_nil,mul_one]
    rw [show c ⟨(v,u),h'⟩ = (c ⟨(u,v),h⟩)⁻¹ from hh,mul_inv_cancel]

/-- Noncommutative loop erasure. Killing all elementary cycles suffices;
commutativity, a commutator relation, or graph connectedness is not assumed. -/
theorem reduce_to_path (c : G.Dart → H) (hc : ∀ d, c d.symm = (c d)⁻¹)
    (hcycle : ∀ (u : V) (p : G.Walk u u), p.IsCycle → eval c p = 1)
    {u v : V} (p : G.Walk u v) :
    ∃ q : G.Walk u v, q.IsPath ∧ eval c p = eval c q := by
  classical
  induction p with
  | nil => exact ⟨.nil,Walk.IsPath.nil,rfl⟩
  | @cons u v w h p ih =>
    obtain ⟨q,hq,he⟩ := ih
    by_cases hu : u ∈ q.support
    · let a := q.takeUntil u hu
      let b := q.dropUntil u hu
      have hab : a.append b = q := q.take_spec hu
      have ha : a.IsPath := hq.takeUntil hu
      have hb : b.IsPath := hq.dropUntil hu
      have heab : eval c a * eval c b = eval c q := by rw [← eval_append,hab]
      have hz : eval c (Walk.cons h a) = 1 := by
        by_cases hlen : 3 ≤ a.length + 1
        · apply hcycle
          apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
          exact ⟨by simpa using ha,hlen⟩
        · exact short_loop_eval c hc h a (by omega)
      refine ⟨b,hb,?_⟩
      rw [eval_cons,he,← heab,← mul_assoc]
      change eval c (Walk.cons h a) * eval c b = eval c b
      rw [hz,one_mul]
    · exact ⟨.cons h q,hq.cons hu,by simp only [eval_cons,he]⟩

theorem closed_eval_one (c : G.Dart → H) (hc : ∀ d, c d.symm = (c d)⁻¹)
    (hcycle : ∀ (u : V) (p : G.Walk u u), p.IsCycle → eval c p = 1)
    {u : V} (p : G.Walk u u) : eval c p = 1 := by
  obtain ⟨q,hq,he⟩ := reduce_to_path c hc hcycle p
  have hn := Walk.isPath_iff_nil.mp hq
  cases hn
  exact he

lemma eval_reverse (c : G.Dart → H) (hc : ∀ d, c d.symm = (c d)⁻¹)
    {u v : V} (p : G.Walk u v) : eval c p.reverse = (eval c p)⁻¹ := by
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
    rw [Walk.reverse_cons,eval_append,ih]
    simp only [eval_cons,eval_nil,mul_one,mul_inv_rev]
    rw [show c ⟨(v,u),h.symm⟩ = (c ⟨(u,v),h⟩)⁻¹ from hc ⟨(u,v),h⟩]

/-- Route potentials under elementary-cycle relations. Only the chosen
routes, not a spanning-tree axiom, are needed. -/
theorem route_edge (c : G.Dart → H) (hc : ∀ d, c d.symm = (c d)⁻¹)
    (hcycle : ∀ (u : V) (p : G.Walk u u), p.IsCycle → eval c p = 1)
    {r u v : V} (p : G.Walk r u) (q : G.Walk r v) (h : G.Adj u v) :
    eval c p * c ⟨(u,v),h⟩ = eval c q := by
  have hz := closed_eval_one c hc hcycle (p.append ((Walk.cons h Walk.nil).append q.reverse))
  simp only [eval_append,eval_cons,eval_nil,mul_one,eval_reverse c hc] at hz
  exact mul_inv_eq_one.mp (by simpa only [mul_assoc] using hz)

end HyperbolicObstruction.GraphGroupWalk
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.GraphWordFilling
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.GraphWordFilling
open SimpleGraph WordPictures
variable {V A : Type*} {G : SimpleGraph V}

def word (r : G.Dart → A × Bool) {u v : V} (p : G.Walk u v) : Word A := p.darts.map r
@[simp] lemma word_nil (r : G.Dart → A × Bool) (v : V) : word r (.nil : G.Walk v v) = [] := rfl
@[simp] lemma word_cons (r : G.Dart → A × Bool) {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    word r (.cons h p) = r ⟨(u,v),h⟩ :: word r p := rfl
@[simp] lemma word_append (r : G.Dart → A × Bool) {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) : word r (p.append q) = word r p ++ word r q := by
  simp [word]
@[simp] lemma word_length (r : G.Dart → A × Bool) {u v : V} (p : G.Walk u v) :
    (word r p).length = p.length := by simp [word]

lemma short_filling (r : G.Dart → A × Bool)
    (hr : ∀ e, r e.symm = ((r e).1,!(r e).2)) (R : Set (Word A))
    {u v : V} (h : G.Adj u v) (p : G.Walk v u) (hp : p.length + 1 < 3) :
    Homotopy R (word r (.cons h p)) [] 0 := by
  apply Homotopy.free
  have hv : ∀ e : G.Dart, FreeGroup.mk [r e.symm] = (FreeGroup.mk [r e])⁻¹ := by
    intro e
    rw [hr]
    rfl
  have hh := GraphGroupWalk.short_loop_eval (fun e => FreeGroup.mk [r e]) hv h p hp
  have he {a b : V} (q : G.Walk a b) :
      FreeGroup.mk (word r q) = GraphGroupWalk.eval (fun e => FreeGroup.mk [r e]) q := by
    induction q with
    | nil => rfl
    | cons h q ih =>
      change FreeGroup.mk ([r ⟨_,h⟩] ++ word r q) = _
      rw [← FreeGroup.mul_mk,ih]
      rfl
  exact (he _).trans hh

/-- Quantitative noncommutative loop erasure. Each deleted elementary cycle
costs one, and each backtrack costs zero. The residual path pays for its own
length; no relator injection or distinct-letter assumption is needed. -/
theorem path_filling (r : G.Dart → A × Bool)
    (hr : ∀ e, r e.symm = ((r e).1,!(r e).2)) (R : Set (Word A))
    (hR : ∀ (u : V) (p : G.Walk u u), p.IsCycle → word r p ∈ R)
    {u v : V} (p : G.Walk u v) :
    ∃ (q : G.Walk u v) (a : ℕ), q.IsPath ∧
      Homotopy R (word r p) (word r q) a ∧ a + q.length ≤ p.length := by
  classical
  induction p with
  | nil => exact ⟨.nil,0,Walk.IsPath.nil,WordPictures.Homotopy.refl _,by simp⟩
  | @cons u v w h p ih =>
    obtain ⟨q,a,hq,he,ha⟩ := ih
    have he' : Homotopy R (word r (.cons h p)) (word r (.cons h q)) a := by
      simpa only [List.nil_append,List.append_nil,List.singleton_append,word_cons] using
        he.contextual [r ⟨(u,v),h⟩] []
    by_cases hu : u ∈ q.support
    · let s := q.takeUntil u hu
      let t := q.dropUntil u hu
      have hst : s.append t = q := q.take_spec hu
      have hs : s.IsPath := hq.takeUntil hu
      have ht : t.IsPath := hq.dropUntil hu
      have hlen : s.length + t.length = q.length := by rw [← Walk.length_append,hst]
      obtain ⟨k,hk,hklen⟩ : ∃ k, Homotopy R (word r (.cons h s)) [] k ∧ k ≤ s.length + 1 := by
        by_cases hl : 3 ≤ s.length + 1
        · have hc : (Walk.cons h s).IsCycle :=
            Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨by simpa using hs,hl⟩
          refine ⟨1,?_,by omega⟩
          simpa only [List.nil_append,List.append_nil] using
            (Homotopy.move (Move.face [] [] _ (hR _ _ hc)))
        · exact ⟨0,short_filling r hr R h s (by omega),by omega⟩
      have hkt : Homotopy R (word r (.cons h q)) (word r t) k := by
        have hh := hk.contextual [] (word r t)
        simpa only [List.nil_append,← word_append,Walk.cons_append,hst] using hh
      refine ⟨t,a+k,ht,he'.trans hkt,?_⟩
      simp only [Walk.length_cons]
      omega
    · refine ⟨.cons h q,a,hq.cons hu,he',?_⟩
      simp only [Walk.length_cons]
      omega

/-- A closed graph walk of length L
has a disk derivation over its simple cycles using at most L relator disks. -/
theorem closed_filling (r : G.Dart → A × Bool)
    (hr : ∀ e, r e.symm = ((r e).1,!(r e).2)) (R : Set (Word A))
    (hR : ∀ (u : V) (p : G.Walk u u), p.IsCycle → word r p ∈ R)
    {u : V} (p : G.Walk u u) :
    ∃ a ≤ p.length, Homotopy R (word r p) [] a := by
  obtain ⟨q,a,hq,hh,ha⟩ := path_filling r hr R hR p
  have hn := Walk.isPath_iff_nil.mp hq
  cases hn
  exact ⟨a,by simpa using ha,hh⟩

end HyperbolicObstruction.GraphWordFilling
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.GraphSubstitution
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.GraphWordFilling
open SimpleGraph
variable {V W A : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

lemma word_reverse (r : G.Dart → A × Bool)
    (hr : ∀ e, r e.symm = ((r e).1,!(r e).2)) {u v : V} (p : G.Walk u v) :
    word r p.reverse = FreeGroup.invRev (word r p) := by
  simp only [word,Walk.darts_reverse,List.map_reverse,List.map_map,FreeGroup.invRev]
  congr 1
  apply List.map_congr_left
  intro e he
  exact hr e

/-- Replace each oriented edge by a prescribed genuine edge-path. Endpoints
are enforced in the type, thereby preserving closedness exactly. -/
def expand (f : V → W) (r : ∀ {u v}, G.Adj u v → H.Walk (f u) (f v)) :
    {u v : V} → G.Walk u v → H.Walk (f u) (f v)
  | _,_,.nil => .nil
  | _,_,.cons h p => (r h).append (expand f r p)

lemma expand_length (f : V → W) (r : ∀ {u v}, G.Adj u v → H.Walk (f u) (f v))
    (L : ℕ) (hr : ∀ {u v} (h : G.Adj u v), (r h).length ≤ L)
    {u v : V} (p : G.Walk u v) : (expand f r p).length ≤ L * p.length := by
  induction p with
  | nil => simp [expand]
  | cons h p ih =>
    simp only [expand,Walk.length_append,Walk.length_cons,Nat.mul_add,Nat.mul_one]
    exact (Nat.add_le_add (hr h) ih).trans_eq (Nat.add_comm _ _)

lemma expand_word (f : V → W) (r : ∀ {u v}, G.Adj u v → H.Walk (f u) (f v))
    (l : H.Dart → A × Bool) {u v : V} (p : G.Walk u v) :
    word l (expand f r p) = p.darts.flatMap (fun e => word l (r e.adj)) := by
  induction p with
  | nil => rfl
  | cons h p ih => simp only [expand,word_append,ih,Walk.darts_cons,List.flatMap_cons]

end HyperbolicObstruction.GraphWordFilling
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.GraphSeparatorTransfer
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open SimpleGraph
attribute [local instance] Classical.propDecidable
variable {V W : Type*} [DecidableEq W]

lemma preconnected_image (G : SimpleGraph V) (H : SimpleGraph W) (f : G →g H)
    (U : Finset V) (hc : (G.induce (U : Set V)).Preconnected) :
    (H.induce (U.image f : Set W)).Preconnected := by
  let g : G.induce (U : Set V) →g H.induce (U.image f : Set W) := {
    toFun := fun v => ⟨f v,Finset.mem_image.mpr ⟨v,v.property,rfl⟩⟩
    map_rel' := fun h => f.map_adj h }
  apply hc.map g
  intro w
  obtain ⟨v,hv,he⟩ := Finset.mem_image.mp w.property
  exact ⟨⟨v,hv⟩,Subtype.ext he⟩

/-- Stability of the actual component-separator conclusion under an
injective graph homomorphism; separator vertices outside the given carrier
are not charged. -/
theorem component_separator_pullback (G : SimpleGraph V) (H : SimpleGraph W)
    (f : G →g H) (hinj : Function.Injective f) (c : ℕ)
    (hH : ∀ U : Finset W, ∃ S : Finset W, S ⊆ U ∧ S.card ≤ c*Nat.sqrt U.card ∧
      ∀ A : Finset W, A ⊆ U → Disjoint A S →
        (H.induce (A : Set W)).Preconnected → 2*A.card ≤ U.card)
    (U : Finset V) :
    ∃ S : Finset V, S ⊆ U ∧ S.card ≤ c*Nat.sqrt U.card ∧
      ∀ A : Finset V, A ⊆ U → Disjoint A S →
        (G.induce (A : Set V)).Preconnected → 2*A.card ≤ U.card := by
  classical
  obtain ⟨S,hSU,hSc,hsep⟩ := hH (U.image f)
  let S' := U.filter (fun v => f v ∈ S)
  have he : S'.image f = S := by
    apply Finset.Subset.antisymm
    · intro w hw
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
      exact (Finset.mem_filter.mp hv).2
    · intro w hw
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (hSU hw)
      exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨hv,hw⟩,rfl⟩
  have hcS : S'.card = S.card := (Finset.card_image_of_injective S' hinj).symm.trans (congrArg Finset.card he)
  have hcU := Finset.card_image_of_injective U hinj
  refine ⟨S',Finset.filter_subset _ _,?_,?_⟩
  · rw [hcS]
    simpa only [hcU] using hSc
  · intro A hAU hAS hconn
    have hh := hsep (A.image f) (Finset.image_mono f hAU) (by
      apply Finset.disjoint_left.mpr
      intro w hw hwS
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
      exact Finset.disjoint_left.mp hAS hv (Finset.mem_filter.mpr ⟨hAU hv,hwS⟩))
      (preconnected_image G H f A hconn)
    simpa only [Finset.card_image_of_injective _ hinj] using hh

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.CyclicLink
section
namespace OAI

section
section


/-! Finite cyclic-link counting used at the literal fan apices.  No planarity,
normal-form, or diagram conclusions are postulated here. -/
noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace FanLink

inductive State
  | absent | triangle | other | dominant
  deriving DecidableEq

namespace State

def active : State → Bool
  | absent => false
  | _ => true

def d : State → ℕ
  | dominant => 1
  | _ => 0

def n : State → ℕ
  | other => 1
  | _ => 0

def f : State → ℕ
  | triangle => 1
  | _ => 0

def turn : State → ℕ
  | other | dominant => 1
  | _ => 0

def bit (b : Bool) : ℕ := if b then 1 else 0

def boundary (a b : State) : ℕ := if a.active = b.active then 0 else 1

lemma endpoint_bound (a b : State) (L : Bool)
    (h : ¬ (a = dominant ∧ b = dominant)) :
    d a + d b ≤ n a + n b + f a * bit L + f b * bit L +
      turn a * bit (!L) + turn b * bit (!L) + boundary a b := by
  cases a <;> cases b <;> cases L <;>
    simp_all [d,n,f,turn,bit,boundary,active]

lemma fan_partition (s : State) (L R : Bool)
    (h : s = triangle → L ≠ R) :
    f s * bit L + f s * bit R = f s := by
  cases s <;> cases L <;> cases R <;> simp_all [f,bit]

end State
open State

variable {V : Type*} [Fintype V]

def D (s : V → State) : ℕ := ∑ i, (s i).d
def N (s : V → State) : ℕ := ∑ i, (s i).n
def Q (s : V → State) : ℕ := ∑ i, (s i).f
def P (next : Equiv.Perm V) (s : V → State) (line : V → Bool) : ℕ :=
  ∑ i, (s i).turn * (bit (!(line i)) + bit (!(line (next i))))
def B (next : Equiv.Perm V) (s : V → State) : ℕ :=
  ∑ i, State.boundary (s i) (s (next i))

/-- Direct endpoint charging proves the dominant-turn bound. A selected
triangle has one line endpoint. A nonline endpoint of a top turn incurs its
exceptional loose-side payment. No two dominant turns share a radial side.
This works even before the five-step bound and allows any selection of steps. -/
theorem dominant_endpoint_bound (next : Equiv.Perm V) (s : V → State) (line : V → Bool)
    (hcancel : ∀ i, ¬ (s i = dominant ∧ s (next i) = dominant))
    (hbip : ∀ i, s i = triangle → line i ≠ line (next i)) :
    2 * D s ≤ 2 * N s + Q s + P next s line + B next s := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => endpoint_bound (s i) (s (next i)) (line (next i)) (hcancel i))
  have hfan : (∑ i, (s i).f * bit (line i)) +
      (∑ i, (s i).f * bit (line (next i))) = Q s := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => fan_partition _ _ _ (hbip i))
  have hpay : (∑ i, (s i).turn * bit (!(line i))) +
      (∑ i, (s i).turn * bit (!(line (next i)))) = P next s line := by
    simp only [P,Nat.mul_add,Finset.sum_add_distrib]
  simp only [Finset.sum_add_distrib] at h
  rw [Equiv.sum_comp next (fun i => (s i).d),
    Equiv.sum_comp next (fun i => (s i).n),
    Equiv.sum_comp next (fun i => (s i).f * bit (line i)),
    Equiv.sum_comp next (fun i => (s i).turn * bit (!(line i)))] at h
  dsimp [D,N,B] at *
  omega

/-- One connected cyclic order, including the one-element cycle. -/
def IsCyclic (next : Equiv.Perm V) : Prop :=
  ∀ i j, ∃ k : ℕ, (next ^ k) i = j

def enter (a b : Bool) : ℕ := if a = false ∧ b = true then 1 else 0
def leave (a b : Bool) : ℕ := if a = true ∧ b = false then 1 else 0

lemma transition_balance (a b : Bool) : bit a + enter a b = bit b + leave a b := by
  cases a <;> cases b <;> decide

lemma transition_split (a b : State) :
    boundary a b = enter a.active b.active + leave a.active b.active := by
  cases a <;> cases b <;> decide

lemma total_balance (next : Equiv.Perm V) (sel : V → Bool) :
    (∑ i, enter (sel i) (sel (next i))) = ∑ i, leave (sel i) (sel (next i)) := by
  have h := congrArg (fun f : V → ℕ => ∑ i, f i)
    (funext (fun i => transition_balance (sel i) (sel (next i))))
  simp only [Finset.sum_add_distrib] at h
  rw [Equiv.sum_comp next (fun i => bit (sel i))] at h
  omega

lemma boundary_eq_twice (next : Equiv.Perm V) (s : V → State) :
    B next s = 2 * ∑ i, leave (s i).active (s (next i)).active := by
  simp only [B,transition_split,Finset.sum_add_distrib,total_balance,two_mul]

lemma boundary_le_four (next : Equiv.Perm V) (s : V → State)
    (hcard : Fintype.card V ≤ 5) : B next s ≤ 4 := by
  have ha : (∑ i, leave (s i).active (s (next i)).active) ≤ ∑ i, bit (s i).active := by
    apply Finset.sum_le_sum
    intro i _
    cases h : (s i).active <;> cases h' : (s (next i)).active <;> decide
  have hb : (∑ i, enter (s i).active (s (next i)).active) ≤ ∑ i, bit (!(s i).active) := by
    apply Finset.sum_le_sum
    intro i _
    cases h : (s i).active <;> cases h' : (s (next i)).active <;> decide
  have hab : (∑ i, bit (s i).active) + (∑ i, bit (!(s i).active)) = Fintype.card V := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _ : V, 1 := Finset.sum_congr rfl (fun i _ => by cases (s i).active <;> decide)
      _ = _ := by simp
  rw [total_balance] at hb
  rw [boundary_eq_twice]
  omega

lemma selected_of_no_leave (next : Equiv.Perm V) (sel : V → Bool)
    (hz : (∑ i, leave (sel i) (sel (next i))) = 0) {i : V} (hi : sel i = true) :
    sel (next i) = true := by
  have hz' : leave (sel i) (sel (next i)) = 0 :=
    (Finset.sum_eq_zero_iff.mp hz) i (Finset.mem_univ _)
  cases h : sel (next i)
  · simp [leave,hi,h] at hz'
  · rfl

lemma partial_boundary (next : Equiv.Perm V) (hc : IsCyclic next) (s : V → State)
    (ha : ∃ i, (s i).active = true) (hb : ∃ j, (s j).active = false) :
    2 ≤ B next s := by
  rw [boundary_eq_twice]
  suffices 0 < ∑ i, leave (s i).active (s (next i)).active by omega
  by_contra! hz
  have hz' : (∑ i, leave (s i).active (s (next i)).active) = 0 := Nat.eq_zero_of_le_zero hz
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  obtain ⟨k,hk⟩ := hc i j
  have hi' : ∀ k : ℕ, (s ((next^k) i)).active = true := by
    intro k
    induction k with
    | zero => simpa using hi
    | succ k ih =>
      simpa [pow_succ',Equiv.Perm.mul_apply] using selected_of_no_leave next (fun i => (s i).active) hz' ih
  have := hi' k
  rw [hk,hj] at this
  cases this

/-- Source's four-unit error for a represented partial link of at most five
steps, derived from endpoint charging and actual cyclic transitions. -/
theorem dominant_partial_bound (next : Equiv.Perm V) (s : V → State) (line : V → Bool)
    (hcancel : ∀ i, ¬ (s i = dominant ∧ s (next i) = dominant))
    (hbip : ∀ i, s i = triangle → line i ≠ line (next i))
    (hcard : Fintype.card V ≤ 5) :
    2 * D s ≤ 2 * N s + Q s + P next s line + 4 := by
  exact (dominant_endpoint_bound next s line hcancel hbip).trans
    (Nat.add_le_add_left (boundary_le_four next s hcard) _)

lemma boundary_full (next : Equiv.Perm V) (s : V → State)
    (h : ∀ i, (s i).active = true) : B next s = 0 := by
  simp [B,boundary,h]

end FanLink
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.LinkApex
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction.FanLink
open State
variable {V : Type*} [Fintype V]

def T (s : V → State) : ℕ := ∑ i, (s i).turn

def allDominant : State → State
  | .other => .dominant
  | a => a

lemma turn_eq (a : State) : a.turn = a.d + a.n := by cases a <;> rfl
lemma T_eq (s : V → State) : T s = D s + N s := by
  simp only [T,turn_eq,Finset.sum_add_distrib,D,N]
lemma D_allDominant (s : V → State) : D (allDominant ∘ s) = T s := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply]
  cases s i <;> rfl
lemma N_allDominant (s : V → State) : N (allDominant ∘ s) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  simp only [Function.comp_apply]
  cases s i <;> rfl
lemma Q_allDominant (s : V → State) : Q (allDominant ∘ s) = Q s := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply]
  cases s i <;> rfl
lemma P_allDominant (next : Equiv.Perm V) (s : V → State) (line : V → Bool) :
    P next (allDominant ∘ s) line = P next s line := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply]
  cases s i <;> rfl
lemma active_allDominant (a : State) : (allDominant a).active = a.active := by
  cases a <;> rfl

lemma two_turns_le (s : V → State) {i j : V} (hne : i ≠ j)
    (hi : (s i).turn = 1) (hj : (s j).turn = 1) : 2 ≤ T s := by
  classical
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (show ({i,j} : Finset V) ⊆ Finset.univ from Finset.subset_univ _)
    (fun i _ _ => Nat.zero_le ((s i).turn))
  simpa [T,hne,hi,hj] using h

/-- A full triangle-only normalized fan link has at least four steps. The
normality condition rules out immediate reversal of the same indexed triangle;
the fan's bipartition rules out odd circuits. -/
lemma triangle_only_four (next : Equiv.Perm V) (line : V → Bool) [Nonempty V]
    (hbip : ∀ i, line i ≠ line (next i))
    (hback : ∀ i, next (next i) ≠ i) : 4 ≤ Fintype.card V := by
  classical
  obtain ⟨i⟩ := ‹Nonempty V›
  have h01 : i ≠ next i := fun h => hbip i (congrArg line h)
  have h12 : next i ≠ next (next i) := fun h => hbip (next i) (congrArg line h)
  have h02 : i ≠ next (next i) := (hback i).symm
  have hcard : 3 ≤ Fintype.card V := by
    have h := Finset.card_le_card (show ({i,next i,next (next i)} : Finset V) ⊆ Finset.univ from
      Finset.subset_univ _)
    simpa [h01,h12,h02] using h
  have parity : 2 * (∑ i, bit (line i)) = Fintype.card V := by
    have hh : (∑ i, (bit (line i) + bit (line (next i)))) = ∑ _ : V, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i _
      have hi := hbip i
      cases he : line i <;> cases he' : line (next i) <;> simp_all [bit]
    simp only [Finset.sum_add_distrib] at hh
    rw [Equiv.sum_comp next (fun i => bit (line i))] at hh
    simpa [two_mul] using hh
  omega

/-- The full-link inequality in the r-dominant case.
The assumptions are only the ordinary indexed-side normality and the fan's
bipartition, not a pre-assumed apex or isoperimetric inequality. -/
theorem full_instance_bound (next : Equiv.Perm V) (s : V → State) (line : V → Bool)
    [Nonempty V] (hfull : ∀ i, (s i).active = true)
    (hfix : ∀ i, next i ≠ i)
    (hbip : ∀ i, s i = triangle → line i ≠ line (next i))
    (hback : ∀ i, s i = triangle → s (next i) = triangle → next (next i) ≠ i) :
    (4 : ℝ) - 2 * T s ≤ (Q s : ℝ) + P next s line := by
  rcases Nat.lt_trichotomy (T s) 1 with ht | ht | ht
  · have ht0 : T s = 0 := by omega
    have htri : ∀ i, s i = triangle := by
      intro i
      have hi : (s i).turn = 0 := (Finset.sum_eq_zero_iff.mp ht0) i (Finset.mem_univ _)
      have ha := hfull i
      cases he : s i <;> simp_all [State.turn,State.active]
    have hh := triangle_only_four next line (fun i => hbip i (htri i))
      (fun i => hback i (htri i) (htri (next i)))
    have hq : Q s = Fintype.card V := by simp [Q,htri,State.f]
    rw [ht0,hq]
    have hq' : (4:ℝ) ≤ Fintype.card V := by exact_mod_cast hh
    have hp : (0:ℝ) ≤ P next s line := Nat.cast_nonneg _
    linarith
  · have hcancel : ∀ i, ¬ (allDominant (s i) = dominant ∧
        allDominant (s (next i)) = dominant) := by
      intro i ⟨hi,hj⟩
      have hai : (s i).turn = 1 := by cases he : s i <;> simp_all [allDominant,State.turn]
      have haj : (s (next i)).turn = 1 := by cases he : s (next i) <;> simp_all [allDominant,State.turn]
      have hh := two_turns_le s (hfix i).symm hai haj
      omega
    have hbip' : ∀ i, (allDominant ∘ s) i = triangle → line i ≠ line (next i) := by
      intro i hi
      apply hbip i
      cases he : s i <;> simp_all [allDominant]
    have hh := dominant_endpoint_bound next (allDominant ∘ s) line hcancel hbip'
    rw [D_allDominant,N_allDominant,Q_allDominant,P_allDominant,
      boundary_full next (allDominant ∘ s) (fun i => (active_allDominant _).trans (hfull i)),ht] at hh
    have hh' : (2:ℝ) ≤ (Q s:ℝ) + P next s line := by exact_mod_cast (by simpa using hh : 2 ≤ Q s + P next s line)
    rw [ht]
    norm_num
    exact hh'
  · have hh : (2:ℝ) ≤ (T s:ℝ) := by exact_mod_cast (show 2 ≤ T s by omega)
    have hq : (0:ℝ) ≤ Q s := Nat.cast_nonneg _
    have hp : (0:ℝ) ≤ P next s line := Nat.cast_nonneg _
    linarith

end HyperbolicObstruction.FanLink
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.FanApex
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction.FanLink
open State

inductive Mark (F : Type*)
  | absent | triangle | top (f : F)
  deriving DecidableEq

namespace Mark
variable {F O : Type*}
def plain : Mark F → State
  | absent => .absent
  | triangle => .triangle
  | top _ => .dominant

def color [DecidableEq O] (occ : F → O) (a : O) : Mark F → State
  | absent => .absent
  | triangle => .triangle
  | top f => if occ f = a then .dominant else .other

lemma color_active [DecidableEq O] (occ : F → O) (a : O) (m : Mark F) :
    (m.color occ a).active = m.plain.active := by
  cases m with
  | absent => rfl
  | triangle => rfl
  | top f => by_cases h : occ f = a <;> simp [color,plain,State.active,h]
lemma color_f [DecidableEq O] (occ : F → O) (a : O) (m : Mark F) :
    (m.color occ a).f = m.plain.f := by
  cases m with
  | absent => rfl
  | triangle => rfl
  | top f => by_cases h : occ f = a <;> simp [color,plain,State.f,h]
lemma color_turn [DecidableEq O] (occ : F → O) (a : O) (m : Mark F) :
    (m.color occ a).turn = m.plain.turn := by
  cases m with
  | absent => rfl
  | triangle => rfl
  | top f => by_cases h : occ f = a <;> simp [color,plain,State.turn,h]
end Mark

/-- Combinatorial data at ONE fan occurrence in a fragment of a normalized
picture. `S` indexes all selected top faces whose occurrence has this fan slot,
including top faces that do not actually turn at this fan. The injectivity
condition is that a simple macro polygon turns at a fan at most once. -/
structure FanData (r S o : ℕ) where
  n : Fin r → ℕ
  next : (z : Fin r) → Equiv.Perm (Fin (n z))
  cyclic : ∀ z, IsCyclic (next z)
  mark : (z : Fin r) → Fin (n z) → Mark (Fin S)
  line : (z : Fin r) → Fin (n z) → Bool
  occurrence : Fin S → Fin o
  represented : ∀ z, ∃ i, mark z i ≠ .absent
  card_le : ∀ z, n z ≤ 5
  no_fixed : ∀ z i, next z i ≠ i
  bipartite : ∀ z i, mark z i = .triangle → line z i ≠ line z (next z i)
  no_backtrack : ∀ z i, mark z i = .triangle → mark z (next z i) = .triangle →
    next z (next z i) ≠ i
  no_same_side : ∀ z i f g, mark z i = .top f → mark z (next z i) = .top g →
    occurrence f ≠ occurrence g
  unique_turn : ∀ (p q : Σ z, Fin (n z)) f,
    mark p.1 p.2 = .top f → mark q.1 q.2 = .top f → p = q

namespace FanData
variable {r S o : ℕ} (L : FanData r S o)

def state (z : Fin r) := Mark.plain ∘ L.mark z
def colored (a : Fin o) (z : Fin r) := Mark.color L.occurrence a ∘ L.mark z

def triangles : ℕ := ∑ z, Q (L.state z)
def turns : ℕ := ∑ z, T (L.state z)
def payments : ℕ := ∑ z, P (L.next z) (L.state z) (L.line z)
def boundary : ℕ := ∑ z, B (L.next z) (L.state z)
def isPartial (z : Fin r) : Prop := ∃ i, L.mark z i = .absent
instance partialDecidable (z : Fin r) : Decidable (L.isPartial z) := inferInstanceAs (Decidable (∃ i, L.mark z i = .absent))
def partialCount : ℕ := ∑ z, if L.isPartial z then 1 else 0

def multiplicity (a : Fin o) : ℕ := Fintype.card {f : Fin S // L.occurrence f = a}
def maxMultiplicity : ℕ := Finset.univ.sup L.multiplicity
def weight : ℕ := max r L.maxMultiplicity

lemma count_le (R : Fin S → Prop) [DecidablePred R] :
    (∑ z, ∑ i, match L.mark z i with
      | .top f => if R f then (1:ℕ) else 0
      | _ => 0) ≤ Fintype.card {f : Fin S // R f} := by
  classical
  let Idx := {p : Σ z, Fin (L.n z) // ∃ f, L.mark p.1 p.2 = .top f ∧ R f}
  let g : Idx → {f : Fin S // R f} := fun p =>
    ⟨p.property.choose,p.property.choose_spec.2⟩
  have hg : Function.Injective g := by
    intro p q hpq
    apply Subtype.ext
    apply L.unique_turn p.val q.val p.property.choose p.property.choose_spec.1
    have hval := congrArg Subtype.val hpq
    change p.property.choose = q.property.choose at hval
    rw [hval]
    exact q.property.choose_spec.1
  have h := Fintype.card_le_of_injective g hg
  have hcard : Fintype.card Idx = (∑ z, ∑ i, match L.mark z i with
      | .top f => if R f then (1:ℕ) else 0
      | _ => 0) := by
    rw [show Fintype.card Idx = _ from Fintype.card_subtype _]
    have hh := Finset.sum_boole (R := ℕ)
      (fun p : Σ z, Fin (L.n z) => ∃ f, L.mark p.1 p.2 = .top f ∧ R f) Finset.univ
    simp only [Nat.cast_id] at hh
    rw [← hh,Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro i _
    cases L.mark z i <;> simp
  rwa [hcard] at h

lemma turns_le : L.turns ≤ S := by
  have h := L.count_le (fun _ => True)
  simp only [Fintype.card_subtype_true,Fintype.card_fin,ite_true] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro i _
  cases he : L.mark z i <;> simp [state,Mark.plain,State.turn,he]

lemma color_counts (a : Fin o) :
    (∑ z, D (L.colored a z)) + (∑ z, N (L.colored a z)) = L.turns := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  rw [← T_eq]
  apply Finset.sum_congr rfl
  intro i _
  exact Mark.color_turn _ _ _

lemma other_count_le (a : Fin o) : (∑ z, N (L.colored a z)) ≤ S - L.multiplicity a := by
  have h := L.count_le (fun f => L.occurrence f ≠ a)
  rw [Fintype.card_subtype_compl,Fintype.card_fin] at h
  convert h using 1
  · apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro i _
    cases he : L.mark z i with
    | absent => simp [colored,Mark.color,State.n,he]
    | triangle => simp [colored,Mark.color,State.n,he]
    | top f => by_cases hf : L.occurrence f = a <;> simp [colored,Mark.color,State.n,he,hf]
  · rfl

lemma multiplicity_le (a : Fin o) : L.multiplicity a ≤ S := by
  simpa [multiplicity] using (Fintype.card_le_of_injective
    (Subtype.val : {f : Fin S // L.occurrence f = a} → Fin S) Subtype.val_injective)

lemma color_Q (a : Fin o) (z : Fin r) : Q (L.colored a z) = Q (L.state z) := by
  apply Finset.sum_congr rfl
  intro i _
  exact Mark.color_f _ _ _
lemma color_P (a : Fin o) (z : Fin r) :
    P (L.next z) (L.colored a z) (L.line z) = P (L.next z) (L.state z) (L.line z) := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [colored,state,Function.comp_apply,Mark.color_turn]
lemma color_B (a : Fin o) (z : Fin r) :
    B (L.next z) (L.colored a z) = B (L.next z) (L.state z) := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [State.boundary,colored,state,Function.comp_apply,Mark.color_active]
  rfl

lemma state_full (z : Fin r) (h : ¬ L.isPartial z) : ∀ i, (L.state z i).active = true := by
  intro i
  have hi : L.mark z i ≠ .absent := fun hi => h ⟨i,hi⟩
  cases he : L.mark z i <;> simp_all [state,Mark.plain,State.active]

lemma boundary_le (z : Fin r) :
    B (L.next z) (L.state z) ≤ 4 * (if L.isPartial z then 1 else 0) := by
  split_ifs with hp
  · simpa using boundary_le_four (L.next z) (L.state z) (by simpa using L.card_le z)
  · rw [boundary_full _ _ (L.state_full z hp)]

lemma partial_le_boundary : 2 * L.partialCount ≤ L.boundary := by
  have h : ∀ z, 2 * (if L.isPartial z then 1 else 0) ≤ B (L.next z) (L.state z) := by
    intro z
    split_ifs with hp
    · obtain ⟨j,hj⟩ := hp
      obtain ⟨i,hi⟩ := L.represented z
      apply partial_boundary (L.next z) (L.cyclic z) (L.state z)
      · refine ⟨i,?_⟩
        cases he : L.mark z i <;> simp_all [state,Mark.plain,State.active]
      · exact ⟨j,by simp [state,hj,Mark.plain,State.active]⟩
    · simp
  simpa only [partialCount,boundary,Finset.mul_sum] using Finset.sum_le_sum (s := Finset.univ) (fun z _ => h z)

lemma one_instance_bound (z : Fin r) :
    (4:ℝ) - 2 * T (L.state z) ≤ (Q (L.state z):ℝ) + P (L.next z) (L.state z) (L.line z) +
      4 * (if L.isPartial z then 1 else 0) := by
  by_cases hp : L.isPartial z
  · simp only [hp,ite_true,mul_one]
    have ht : (0:ℝ) ≤ T (L.state z) := Nat.cast_nonneg _
    have hq : (0:ℝ) ≤ Q (L.state z) := Nat.cast_nonneg _
    have hp : (0:ℝ) ≤ P (L.next z) (L.state z) (L.line z) := Nat.cast_nonneg _
    linarith
  · simp only [hp,ite_false,mul_zero,add_zero]
    obtain ⟨i,_⟩ := L.represented z
    let : Nonempty (Fin (L.n z)) := ⟨i⟩
    apply full_instance_bound (L.next z) (L.state z) (L.line z) (L.state_full z hp) (L.no_fixed z)
    · intro i hi
      apply L.bipartite z i
      cases he : L.mark z i <;> simp_all [state,Mark.plain]
    · intro i hi hj
      apply L.no_backtrack z i
      · cases he : L.mark z i <;> simp_all [state,Mark.plain]
      · cases he : L.mark z (L.next z i) <;> simp_all [state,Mark.plain]

lemma r_case_bound :
    (4:ℝ) * r - 2 * L.turns ≤ (L.triangles:ℝ) + L.payments + 4 * L.partialCount := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun z _ => L.one_instance_bound z)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have hj : (∑ z : Fin r, if L.isPartial z then (1:ℝ) else 0) = (L.partialCount : ℝ) := by
    simp [partialCount]
  simp only [hj] at h
  simpa [turns,triangles,payments,Nat.cast_sum,mul_comm] using h

lemma dominant_bound (a : Fin o) :
    2 * (∑ z, D (L.colored a z)) ≤ 2 * (∑ z, N (L.colored a z)) +
      L.triangles + L.payments + 4 * L.partialCount := by
  have h : ∀ z, 2 * D (L.colored a z) ≤ 2 * N (L.colored a z) + Q (L.state z) +
      P (L.next z) (L.state z) (L.line z) + 4 * (if L.isPartial z then 1 else 0) := by
    intro z
    have hc : ∀ i, ¬ (L.colored a z i = dominant ∧ L.colored a z (L.next z i) = dominant) := by
      intro i ⟨hi,hj⟩
      obtain ⟨f,hf,hfa⟩ : ∃ f, L.mark z i = .top f ∧ L.occurrence f = a := by
        cases he : L.mark z i <;> simp_all [colored,Mark.color]
      obtain ⟨g,hg,hga⟩ : ∃ g, L.mark z (L.next z i) = .top g ∧ L.occurrence g = a := by
        cases he : L.mark z (L.next z i) <;> simp_all [colored,Mark.color]
      exact L.no_same_side z i f g hf hg (hfa.trans hga.symm)
    have hb : ∀ i, L.colored a z i = triangle → L.line z i ≠ L.line z (L.next z i) := by
      intro i hi
      apply L.bipartite z i
      cases he : L.mark z i with
      | absent => simp_all [colored,Mark.color]
      | triangle => rfl
      | top f => by_cases hf : L.occurrence f = a <;> simp_all [colored,Mark.color]
    have hh := dominant_endpoint_bound (L.next z) (L.colored a z) (L.line z) hc hb
    rw [L.color_Q a z,L.color_P a z,L.color_B a z] at hh
    exact hh.trans (Nat.add_le_add_left (L.boundary_le z) _)
  simpa only [triangles,payments,partialCount,Finset.sum_add_distrib,← Finset.mul_sum]
    using Finset.sum_le_sum (s := Finset.univ) (fun z _ => h z)

/-- Full source per-fan apex inequality, including omission of the fan by some
selected top faces and shared dominant occurrences. It follows from the actual
cyclic-link/side conditions and the simple-polygon injection above. -/
theorem apex_bound :
    (L.turns:ℝ) + 2 * ((L.weight:ℝ) - S) ≤
      ((L.triangles:ℝ) + L.payments) / 2 + 2 * L.partialCount := by
  by_cases hm : L.maxMultiplicity ≤ r
  · have hw : L.weight = r := max_eq_left hm
    rw [hw]
    have ht : (L.turns:ℝ) ≤ S := by exact_mod_cast L.turns_le
    have hh := L.r_case_bound
    linarith
  · have hm' : r < L.maxMultiplicity := lt_of_not_ge hm
    have ho : 0 < o := by
      by_contra! ho
      have ho' : o = 0 := Nat.eq_zero_of_le_zero ho
      subst o
      simp [maxMultiplicity] at hm'
    have hne : (Finset.univ : Finset (Fin o)).Nonempty := ⟨⟨0,ho⟩,Finset.mem_univ _⟩
    obtain ⟨a,_,ha⟩ := Finset.exists_mem_eq_sup Finset.univ hne L.multiplicity
    have hw : L.weight = L.multiplicity a := (max_eq_right (le_of_lt hm')).trans ha
    rw [hw]
    have hn := L.other_count_le a
    have hmS := L.multiplicity_le a
    have hn' : ((∑ z, N (L.colored a z)):ℝ) ≤ (S:ℝ) - L.multiplicity a := by
      have hh : (((∑ z, N (L.colored a z)) + L.multiplicity a : ℕ):ℝ) ≤ S := by
        exact_mod_cast (show (∑ z, N (L.colored a z)) + L.multiplicity a ≤ S by omega)
      push_cast at hh
      linarith
    have hc : ((∑ z, D (L.colored a z)):ℝ) + (∑ z, N (L.colored a z)) = L.turns := by
      exact_mod_cast L.color_counts a
    have hd : 2 * ((∑ z, D (L.colored a z)):ℝ) ≤ 2 * ((∑ z, N (L.colored a z)):ℝ) +
        L.triangles + L.payments + 4 * L.partialCount := by exact_mod_cast L.dominant_bound a
    push_cast at hn' hc hd ⊢
    linarith

lemma triangles_le : L.triangles ≤ 5 * L.weight := by
  have h : ∀ z, Q (L.state z) ≤ 5 := by
    intro z
    calc
      _ ≤ ∑ _ : Fin (L.n z), 1 := by
        apply Finset.sum_le_sum
        intro i _
        cases L.state z i <;> decide
      _ = L.n z := by simp
      _ ≤ 5 := L.card_le z
  have hh : L.triangles ≤ 5*r := by
    simpa [triangles,mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun z _ => h z)
  exact hh.trans (Nat.mul_le_mul_left 5 (le_max_left _ _))

end FanData
end HyperbolicObstruction.FanLink
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.FiniteFanData
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.FanLink
open Equiv
namespace Mark
variable {F G : Type*}
def map (e : F ≃ G) : Mark F → Mark G
  | absent => absent
  | triangle => triangle
  | top f => top (e f)
@[simp] lemma map_absent (e : F ≃ G) (m : Mark F) : map e m = absent ↔ m = absent := by cases m <;> simp [map]
@[simp] lemma map_triangle (e : F ≃ G) (m : Mark F) : map e m = triangle ↔ m = triangle := by cases m <;> simp [map]
@[simp] lemma map_top (e : F ≃ G) (m : Mark F) (g : G) : map e m = top g ↔ m = top (e.symm g) := by
  cases m <;> simp [map,Equiv.eq_symm_apply]
end Mark

/-- The same local finite-link data, with natural geometric index types.
`toFin` is only a change of finite coordinates, not an additional assumption. -/
structure IndexedFanData (I F O : Type*) (L : I → Type*) [Fintype I] [Fintype F] [Fintype O]
    [∀ z, Fintype (L z)] where
  next : (z : I) → Equiv.Perm (L z)
  cyclic : ∀ z, IsCyclic (next z)
  mark : (z : I) → L z → Mark F
  line : (z : I) → L z → Bool
  occurrence : F → O
  represented : ∀ z, ∃ i, mark z i ≠ .absent
  card_le : ∀ z, Fintype.card (L z) ≤ 5
  no_fixed : ∀ z i, next z i ≠ i
  bipartite : ∀ z i, mark z i = .triangle → line z i ≠ line z (next z i)
  no_backtrack : ∀ z i, mark z i = .triangle → mark z (next z i) = .triangle → next z (next z i) ≠ i
  no_same_side : ∀ z i f g, mark z i = .top f → mark z (next z i) = .top g → occurrence f ≠ occurrence g
  unique_turn : ∀ (p q : Σ z, L z) f, mark p.1 p.2 = .top f → mark q.1 q.2 = .top f → p = q

namespace IndexedFanData
variable {I F O : Type*} {L : I → Type*} [Fintype I] [Fintype F] [Fintype O]
  [∀ z, Fintype (L z)] (D : IndexedFanData I F O L)

def numberLink (_D : IndexedFanData I F O L) (z : Fin (Fintype.card I)) : ℕ := Fintype.card (L ((Fintype.equivFin I).symm z))

def linkEquiv (z : Fin (Fintype.card I)) :
    L ((Fintype.equivFin I).symm z) ≃ Fin (D.numberLink z) := Fintype.equivFin _

def nextFin (z : Fin (Fintype.card I)) : Equiv.Perm (Fin (D.numberLink z)) :=
  (D.linkEquiv z).permCongr (D.next ((Fintype.equivFin I).symm z))

lemma nextFin_symm (z : Fin (Fintype.card I)) (i : Fin (D.numberLink z)) :
    (D.linkEquiv z).symm (D.nextFin z i) =
      D.next ((Fintype.equivFin I).symm z) ((D.linkEquiv z).symm i) := by
  simp [nextFin,Equiv.permCongr_apply]

lemma nextFin_cyclic (z : Fin (Fintype.card I)) : IsCyclic (D.nextFin z) := by
  intro i j
  obtain ⟨k,hk⟩ := D.cyclic ((Fintype.equivFin I).symm z)
    ((D.linkEquiv z).symm i) ((D.linkEquiv z).symm j)
  refine ⟨k,?_⟩
  have he : D.nextFin z ^ k = (D.linkEquiv z).permCongr
      (D.next ((Fintype.equivFin I).symm z) ^ k) :=
    (map_pow (D.linkEquiv z).permCongrHom _ _).symm
  rw [he,Equiv.permCongr_apply,hk,Equiv.apply_symm_apply]

def markFin (z : Fin (Fintype.card I)) (i : Fin (D.numberLink z)) : Mark (Fin (Fintype.card F)) :=
  Mark.map (Fintype.equivFin F) (D.mark ((Fintype.equivFin I).symm z) ((D.linkEquiv z).symm i))

def decode : (Σ z, Fin (D.numberLink z)) → Σ z, L z := fun p =>
  ⟨(Fintype.equivFin I).symm p.1,(D.linkEquiv p.1).symm p.2⟩

lemma decode_injective : Function.Injective D.decode := by
  intro p q h
  have hz : p.1 = q.1 := (Fintype.equivFin I).symm.injective (congrArg Sigma.fst h)
  rcases p with ⟨z,i⟩; rcases q with ⟨y,j⟩
  dsimp at hz
  subst y
  have h' := Sigma.mk.inj h
  have hij : i = j := (D.linkEquiv z).symm.injective (eq_of_heq h'.2)
  subst j
  rfl

/-- Transport to the already proved finite-coordinate fan inequality. -/
def toFin : FanData (Fintype.card I) (Fintype.card F) (Fintype.card O) where
  n := D.numberLink
  next := D.nextFin
  cyclic := D.nextFin_cyclic
  mark := D.markFin
  line := fun z i => D.line ((Fintype.equivFin I).symm z) ((D.linkEquiv z).symm i)
  occurrence := fun f => Fintype.equivFin O (D.occurrence ((Fintype.equivFin F).symm f))
  represented := by
    intro z
    obtain ⟨x,hx⟩ := D.represented ((Fintype.equivFin I).symm z)
    refine ⟨D.linkEquiv z x,?_⟩
    simpa only [markFin,ne_eq,Mark.map_absent,Equiv.symm_apply_apply] using hx
  card_le := fun z => D.card_le _
  no_fixed := by
    intro z i h
    have hh := congrArg (D.linkEquiv z).symm h
    rw [D.nextFin_symm] at hh
    exact D.no_fixed _ _ hh
  bipartite := by
    intro z i h
    simp only [markFin,Mark.map_triangle] at h
    simpa only [D.nextFin_symm] using D.bipartite _ _ h
  no_backtrack := by
    intro z i hi hj he
    simp only [markFin,Mark.map_triangle,D.nextFin_symm] at hi hj
    have hh := congrArg (D.linkEquiv z).symm he
    simp only [D.nextFin_symm] at hh
    exact D.no_backtrack _ _ hi hj hh
  no_same_side := by
    intro z i f g hf hg he
    simp only [markFin,Mark.map_top,D.nextFin_symm] at hf hg
    exact D.no_same_side _ _ _ _ hf hg ((Fintype.equivFin O).injective he)
  unique_turn := by
    intro p q f hp hq
    simp only [markFin,Mark.map_top] at hp hq
    exact D.decode_injective (D.unique_turn (D.decode p) (D.decode q) _ hp hq)

end IndexedFanData
end HyperbolicObstruction.FanLink
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.FiniteMassTransfer
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
attribute [local instance] Classical.propDecidable
variable {A B : Type*} [Fintype A]

/-- Push a nonnegative mass along an actual finite map. -/
def pushMass (f : A → B) (weight : A → ℝ) (b : B) : ℝ :=
  ∑ a : A, if f a = b then weight a else 0

lemma pushMass_nonneg (f : A → B) (weight : A → ℝ) (hw : ∀ a, 0 ≤ weight a) :
    ∀ b, 0 ≤ pushMass f weight b := by
  classical
  intro b
  apply Finset.sum_nonneg
  intro a _
  split_ifs
  · exact hw a
  · exact le_rfl

lemma pushMass_total [Fintype B] (f : A → B) (weight : A → ℝ) :
    ∑ b : B, pushMass f weight b = ∑ a : A, weight a := by
  classical
  unfold pushMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp [eq_comm]

lemma pushMass_sum (f : A → B) (weight : A → ℝ) (C : Finset B) :
    ∑ b ∈ C, pushMass f weight b =
      ∑ a ∈ Finset.univ.filter (fun a => f a ∈ C), weight a := by
  classical
  unfold pushMass
  rw [Finset.sum_comm,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  simp [eq_comm]

/-- If the image of a set lies in one dual component, its primal mass is
bounded by that component's pushed-forward mass, with no injectivity of
the assignment assumed or needed. -/
theorem mass_le_pushMass (f : A → B) (weight : A → ℝ) (hw : ∀ a, 0 ≤ weight a)
    (U : Finset A) (C : Finset B) (hUC : ∀ a ∈ U, f a ∈ C) :
    ∑ a ∈ U, weight a ≤ ∑ b ∈ C, pushMass f weight b := by
  classical
  rw [pushMass_sum]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hUC a ha⟩
  · exact fun a _ _ => hw a

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI
end
end
end

-- PART OAI.SpectralParts.P05
section


-- MODULE OAI.Fused.B0027
section
-- SOURCE OAI.Geometry.HyperbolicGroups.WeightedCoincidence
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace Coincidence

variable {V C E : Type*} [Fintype V] [DecidableEq C]

/-- Coincidence rank on an actual subset of field positions. -/
def rankOn (c : V → C) (s : Finset V) : ℕ := s.card - (s.image c).card

/-- A maximum-weight representative of each nonempty unsigned class. -/
def maxRepresentative (c : V → C) (w : V → ℕ) (v : V) : V :=
  Classical.choose (Finset.exists_max_image (Finset.univ.filter (fun x => c x = c v)) w
    (by exact ⟨v,by simp⟩))

lemma maxRepresentative_mem (c : V → C) (w : V → ℕ) (v : V) :
    c (maxRepresentative c w v) = c v := by
  have h := (Classical.choose_spec (Finset.exists_max_image
    (Finset.univ.filter (fun x => c x = c v)) w (by exact ⟨v,by simp⟩))).1
  exact (Finset.mem_filter.mp h).2

lemma le_maxRepresentative (c : V → C) (w : V → ℕ) (v : V) :
    w v ≤ w (maxRepresentative c w v) := by
  exact (Classical.choose_spec (Finset.exists_max_image
    (Finset.univ.filter (fun x => c x = c v)) w (by exact ⟨v,by simp⟩))).2 v (by simp)

lemma maxRepresentative_eq (c : V → C) (w : V → ℕ) {u v : V} (h : c u = c v) :
    maxRepresentative c w u = maxRepresentative c w v := by
  unfold maxRepresentative
  congr 2
  ext x
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  rw [h]

lemma maxRepresentative_idem (c : V → C) (w : V → ℕ) (v : V) :
    maxRepresentative c w (maxRepresentative c w v) = maxRepresentative c w v :=
  maxRepresentative_eq c w (maxRepresentative_mem c w v)

variable [DecidableEq V]

/-- The representative/nonrepresentative partition computes rank at every
level. A maximal position remains selected whenever any class member does. -/
lemma rank_level (c : V → C) (w : V → ℕ) (j : ℕ) :
    rankOn c (Finset.univ.filter (fun v => j < w v)) =
      (Finset.univ.filter (fun v => j < w v ∧ v ≠ maxRepresentative c w v)).card := by
  let s : Finset V := Finset.univ.filter (fun v => j < w v)
  let t := s.filter (fun v => v = maxRepresentative c w v)
  have ht : s.image c = t.image c := by
    ext a
    constructor
    · intro ha
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
      refine Finset.mem_image.mpr ⟨maxRepresentative c w v,?_,maxRepresentative_mem c w v⟩
      simp only [t,Finset.mem_filter,s,Finset.mem_univ,true_and]
      exact ⟨lt_of_lt_of_le (Finset.mem_filter.mp hv).2 (le_maxRepresentative c w v),
        (maxRepresentative_idem c w v).symm⟩
    · intro ha
      obtain ⟨v,hv,hv'⟩ := Finset.mem_image.mp ha
      exact Finset.mem_image.mpr ⟨v,(Finset.mem_filter.mp hv).1,hv'⟩
  have hi : Set.InjOn c t := by
    intro u hu v hv hc
    rw [(Finset.mem_filter.mp hu).2,(Finset.mem_filter.mp hv).2]
    exact maxRepresentative_eq c w hc
  have hh := Finset.card_filter_add_card_filter_not
    (s := s) (p := fun v => v = maxRepresentative c w v)
  change s.card - (s.image c).card = _
  rw [ht,Finset.card_image_of_injOn hi]
  have hfilter : s.filter (fun v => ¬v = maxRepresentative c w v) =
      Finset.univ.filter (fun v => j < w v ∧ v ≠ maxRepresentative c w v) := by
    ext v
    simp [s]
  change t.card + _ = s.card at hh
  rw [hfilter] at hh
  omega

omit [Fintype V] [DecidableEq V] in
lemma layer_cake (s : Finset V) (w : V → ℕ) (K : ℕ) (hK : ∀ v ∈ s, w v ≤ K) :
    ∑ j ∈ Finset.range K, (s.filter (fun v => j < w v)).card = ∑ v ∈ s, w v := by
  simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v hv
  have hf : (Finset.range K).filter (fun j => j < w v) = Finset.range (w v) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range]
    have hh := hK v hv
    omega
  rw [← Finset.sum_filter,hf]
  simp

/-- Exact integer layer-cake identity. -/
theorem sum_rank_levels (c : V → C) (w : V → ℕ) (K : ℕ) (hK : ∀ v, w v ≤ K) :
    ∑ j ∈ Finset.range K, rankOn c (Finset.univ.filter (fun v => j < w v)) =
      ∑ v ∈ Finset.univ.filter (fun v => v ≠ maxRepresentative c w v), w v := by
  simp_rw [rank_level]
  have he (j : ℕ) : Finset.univ.filter (fun v => j < w v ∧ v ≠ maxRepresentative c w v) =
      (Finset.univ.filter (fun v => v ≠ maxRepresentative c w v)).filter (fun v => j < w v) := by
    ext v
    simp [and_comm]
  simp_rw [he]
  exact layer_cake _ w K (fun v _ => hK v)

/-- Each letter contact is charged to an endpoint other than the class maximum.
This uses actual side capacities, not a forest assumption on the contact graph. -/
def contactCharge (c : V → C) (w : V → ℕ) (l r : E → V) (e : E) : V :=
  if l e = maxRepresentative c w (l e) then r e else l e

lemma contactCharge_endpoint (c : V → C) (w : V → ℕ) (l r : E → V) (e : E) :
    contactCharge c w l r e = l e ∨ contactCharge c w l r e = r e := by
  unfold contactCharge
  split_ifs <;> simp

lemma contactCharge_not_max (c : V → C) (w : V → ℕ) (l r : E → V)
    (hneq : ∀ e, l e ≠ r e) (hc : ∀ e, c (l e) = c (r e)) (e : E) :
    contactCharge c w l r e ≠ maxRepresentative c w (contactCharge c w l r e) := by
  unfold contactCharge
  split_ifs with h
  · intro h'
    apply hneq e
    exact h.trans ((maxRepresentative_eq c w (hc e)).trans h'.symm)
  · exact h

variable [Fintype E]

/-- The contact bound, valid for arbitrary cycles, multiple edges and repeats
of cell copies. Normality is precisely the inequality of the two field indices. -/
theorem contacts_le_weighted_rank (c : V → C) (w : V → ℕ) (l r : E → V)
    (hneq : ∀ e, l e ≠ r e) (hc : ∀ e, c (l e) = c (r e))
    (hcap : ∀ v, (Finset.univ.filter (fun e => l e = v ∨ r e = v)).card ≤ w v)
    (K : ℕ) (hK : ∀ v, w v ≤ K) :
    Fintype.card E ≤ ∑ j ∈ Finset.range K,
      rankOn c (Finset.univ.filter (fun v => j < w v)) := by
  rw [sum_rank_levels c w K hK]
  let f := contactCharge c w l r
  let s := Finset.univ.filter (fun v => v ≠ maxRepresentative c w v)
  have hf (e : E) : f e ∈ s := by
    simp only [s,Finset.mem_filter,Finset.mem_univ,true_and]
    exact contactCharge_not_max c w l r hneq hc e
  have hcard : Fintype.card E = ∑ v ∈ s, (Finset.univ.filter (fun e => f e = v)).card := by
    simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
    rw [Finset.sum_comm]
    simp [hf]
  rw [hcard]
  apply Finset.sum_le_sum
  intro v hv
  apply le_trans (Finset.card_le_card ?_) (hcap v)
  intro e he
  have hh := (Finset.mem_filter.mp he).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(contactCharge_endpoint c w l r e).imp
    (fun h => h.symm.trans hh) (fun h => h.symm.trans hh)⟩

end Coincidence
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.TreeCentroid
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open Finset
variable {V : Type*} [Fintype V]

/-- The side of an oriented tree edge towards its second endpoint. -/
def treeBranch (G : SimpleGraph V) (v w : V) : Finset V :=
  Finset.univ.filter (fun x => G.dist x w < G.dist x v)

/-- A finite weighted tree has a centroid: each branch at the selected vertex
has at most half the total weight. This is a genuine weighted-tree theorem,
not a planar-separator assumption. -/
theorem weighted_tree_centroid (G : SimpleGraph V) (hG : G.IsTree) (weight : V → ℝ) :
    ∃ v : V, ∀ w : V, G.Adj v w →
      2 * ∑ x ∈ treeBranch G v w, weight x ≤ ∑ x : V, weight x := by
  let potential : V → ℝ := fun v => ∑ x : V, weight x * G.dist x v
  have : Nonempty V := hG.connected.nonempty
  obtain ⟨v, _, hmin⟩ := Finset.exists_min_image Finset.univ potential Finset.univ_nonempty
  refine ⟨v,?_⟩
  intro w hadj
  have hid : potential w + 2 * ∑ x ∈ treeBranch G v w, weight x =
      potential v + ∑ x : V, weight x := by
    unfold potential treeBranch
    rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rcases hG.dist_eq_dist_add_one_of_adj x hadj with h | h
    · have hx : G.dist x w < G.dist x v := by omega
      rw [ite_eq_left hx,h,Nat.cast_add,Nat.cast_one]
      ring
    · have hx : ¬G.dist x w < G.dist x v := by omega
      rw [ite_eq_right hx,h,Nat.cast_add,Nat.cast_one]
      ring
  have hle := hmin w (Finset.mem_univ w)
  linarith

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.TreeCentroidCut
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open Finset SimpleGraph
variable {V : Type*}

lemma tree_path_length_eq_dist {G : SimpleGraph V} (hG : G.IsTree) {x y : V}
    (p : G.Walk x y) (hp : p.IsPath) : p.length = G.dist x y := by
  obtain ⟨q,hq,hql⟩ := hG.connected.exists_path_of_dist x y
  have heq := hG.isAcyclic.subsingleton_path x y |>.elim ⟨p,hp⟩ ⟨q,hq⟩
  have hwalk : p = q := congrArg Subtype.val heq
  rwa [hwalk]

variable [Fintype V] [DecidableEq V]

lemma treeBranch_of_avoiding_walk {G : SimpleGraph V} (hG : G.IsTree) {v w x : V}
    (hadj : G.Adj v w) (p : G.Walk x w) (havoid : v ∉ p.support) :
    x ∈ treeBranch G v w := by
  let q := p.bypass
  have hq : q.IsPath := p.bypass_isPath
  have hv : v ∉ q.support := fun h => havoid (p.support_bypass_subset_support h)
  obtain ⟨r,hr,hrl⟩ := hG.connected.exists_path_of_dist x v
  have hw : w ∈ r.support :=
    hG.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hr hq hadj hv
  have hid := hG.isAcyclic.path_concat hq hr hadj.symm hw
  have hql := tree_path_length_eq_dist hG q hq
  rw [hid,Walk.length_concat,hql] at hrl
  simp only [treeBranch,Finset.mem_filter,Finset.mem_univ,true_and]
  omega

/-- The weighted centroid really separates the tree: every connected set
remaining after removing it has at most half the total weight. All weights
are on actual vertices and no combinatorial separation is hypothesized. -/
theorem weighted_tree_vertex_separator (G : SimpleGraph V) (hG : G.IsTree)
    (weight : V → ℝ) (hw : ∀ x, 0 ≤ weight x) :
    ∃ v : V, ∀ S : Finset V, v ∉ S → (G.induce (S : Set V)).Preconnected →
      2 * ∑ x ∈ S, weight x ≤ ∑ x : V, weight x := by
  obtain ⟨v,hv⟩ := weighted_tree_centroid G hG weight
  refine ⟨v,?_⟩
  intro S hvS hconn
  by_cases hS : S.Nonempty
  · obtain ⟨x,hx⟩ := hS
    obtain ⟨p,hp,_⟩ := hG.connected.exists_path_of_dist v x
    cases p with
    | nil => exact (hvS hx).elim
    | @cons v w x hadj q =>
      have havoid : v ∉ q.support := by
        have hnodup := hp.support_nodup
        exact (List.nodup_cons.mp (by simpa only [Walk.support_cons] using hnodup)).1
      have hsub : S ⊆ treeBranch G v w := by
        intro y hy
        obtain ⟨r⟩ := hconn ⟨y,hy⟩ ⟨x,hx⟩
        let r' := r.map (SimpleGraph.Embedding.induce (S : Set V)).toHom
        have hr' : v ∉ r'.support := by
          intro h
          rw [Walk.support_map] at h
          obtain ⟨z,_,hz⟩ := List.mem_map.mp h
          exact hvS (hz ▸ z.property)
        apply treeBranch_of_avoiding_walk hG hadj (r'.append q.reverse)
        intro h
        have hh := (Walk.mem_support_append_iff r' q.reverse).mp h
        rcases hh with hh | hh
        · exact hr' hh
        · exact havoid (by simpa using hh)
      exact le_trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hw x)) (by norm_num)) (hv w hadj)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp only [Finset.sum_empty,mul_zero]
    exact Finset.sum_nonneg (fun x _ => hw x)

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.TreeCentroidComponents
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
attribute [local instance] Classical.propDecidable
open SimpleGraph
variable {V : Type*}

lemma deleteIncidence_reachable_center_iff (G : SimpleGraph V) (v w : V) :
    (G.deleteIncidenceSet v).Reachable v w ↔ v = w := by
  constructor
  · rintro ⟨p⟩
    cases p with
    | nil => rfl
    | cons h p => exact ((deleteIncidenceSet_adj.mp h).2.1 rfl).elim
  · rintro rfl; exact .rfl

lemma deleteIncidence_center_component_iff (G : SimpleGraph V) (v w : V) :
    (G.deleteIncidenceSet v).connectedComponentMk w =
      (G.deleteIncidenceSet v).connectedComponentMk v ↔ w = v := by
  constructor
  · intro h
    exact ((deleteIncidence_reachable_center_iff G v w).mp
      (ConnectedComponent.exact h.symm)).symm
  · rintro rfl; rfl

variable [Fintype V] [DecidableEq V]

/-- Actual components after deleting a weighted tree centroid carry at most
half the total mass. The isolated centroid component is explicitly excluded. -/
theorem weighted_tree_component_separator (G : SimpleGraph V) (hG : G.IsTree)
    (weight : V → ℝ) (hw : ∀ x, 0 ≤ weight x) :
    ∃ v : V, ∀ C : (G.deleteIncidenceSet v).ConnectedComponent,
      C ≠ (G.deleteIncidenceSet v).connectedComponentMk v →
      2 * ∑ x ∈ C.supp.toFinset, weight x ≤ ∑ x : V, weight x := by
  classical
  obtain ⟨v,hv⟩ := weighted_tree_vertex_separator G hG weight hw
  refine ⟨v,?_⟩
  intro C hC
  have hnot : v ∉ C.supp := fun h => hC h.symm
  apply hv C.supp.toFinset
  · simpa only [Set.mem_toFinset] using hnot
  · have hc := C.connected_toSimpleGraph.preconnected
    change ((G.deleteIncidenceSet v).induce C.supp).Preconnected at hc
    rw [G.induce_deleteIncidenceSet_of_notMem hnot] at hc
    have he : (C.supp.toFinset : Set V) = C.supp := Set.coe_toFinset C.supp
    rw [he]
    exact hc

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.TreeHull
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open SimpleGraph
variable {V : Type*} [DecidableEq V]

lemma tree_closer_neighbor_mem_path {G : SimpleGraph V} (hG : G.IsTree)
    {r v w : V} (p : G.Walk r v) (hp : p.IsPath) (hadj : G.Adj v w)
    (hd : G.dist r w < G.dist r v) : w ∈ p.support := by
  by_contra hw
  obtain ⟨q,hq,hql⟩ := hG.connected.exists_path_of_dist r w
  have hv := hG.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hq hp hadj.symm hw
  have heq := hG.isAcyclic.path_concat hp hq hadj hv
  have hpl := tree_path_length_eq_dist hG p hp
  rw [heq,Walk.length_concat,hpl] at hql
  omega

lemma tree_closer_neighbor_unique {G : SimpleGraph V} (hG : G.IsTree)
    {r v a b : V} (ha : G.Adj v a) (hb : G.Adj v b)
    (hda : G.dist r a < G.dist r v) (hdb : G.dist r b < G.dist r v) : a = b := by
  obtain ⟨p,hp,_⟩ := hG.connected.exists_path_of_dist r v
  exact (hG.isAcyclic.eq_penultimate_of_adj_end hp ha
    (tree_closer_neighbor_mem_path hG p hp ha hda)).trans
      (hG.isAcyclic.eq_penultimate_of_adj_end hp hb
        (tree_closer_neighbor_mem_path hG p hp hb hdb)).symm

/-- Root closure is the exact property satisfied by a union of root paths.
It says every predecessor of a protected vertex is protected. -/
def RootClosed (G : SimpleGraph V) (root : V) (S : Set V) : Prop :=
  ∀ v ∈ S, ∀ w, G.Adj v w → G.dist root w < G.dist root v → w ∈ S

variable [Fintype V]

/-- Any finite boundary supported on a tree must lie in a root-closed hull
of its possible ends. The hypothesis outside the hull asks for two DISTINCT
boundary neighbors; the proof uses a furthest unprotected boundary vertex.
This is a tree theorem, not a planar separator assumed by an interface. -/
theorem tree_boundary_in_hull {G : SimpleGraph V} (hG : G.IsTree)
    (root : V) (S : Set V) (hS : RootClosed G root S) (B : V → Prop)
    (hB : ∀ v, B v → v ∉ S → ∃ a b, a ≠ b ∧ G.Adj v a ∧ G.Adj v b ∧ B a ∧ B b) :
    ∀ v, B v → v ∈ S := by
  classical
  by_contra h
  push Not at h
  obtain ⟨v,hv,hvS⟩ := h
  let U := Finset.univ.filter (fun x => B x ∧ x ∉ S)
  have hU : U.Nonempty := ⟨v,by simp only [U,Finset.mem_filter,Finset.mem_univ,true_and]; exact ⟨hv,hvS⟩⟩
  obtain ⟨x,hx,hmax⟩ := Finset.exists_max_image U (G.dist root) hU
  have hxB : B x ∧ x ∉ S := by simpa only [U,Finset.mem_filter,Finset.mem_univ,true_and] using hx
  obtain ⟨a,b,hab,ha,hb,haB,hbB⟩ := hB x hxB.1 hxB.2
  have hdown : ∀ y, G.Adj x y → B y → G.dist root y < G.dist root x := by
    intro y hxy hyB
    rcases hG.dist_eq_dist_add_one_of_adj root hxy with hd | hd
    · omega
    · have hyS : y ∉ S := by
        intro hy
        exact hxB.2 (hS y hy x hxy.symm (by omega))
      have hyU : y ∈ U := by
        simp only [U,Finset.mem_filter,Finset.mem_univ,true_and]
        exact ⟨hyB,hyS⟩
      have hm := hmax y hyU
      omega
  exact hab (tree_closer_neighbor_unique hG ha hb (hdown a ha haB) (hdown b hb hbB))

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.TreePathHull
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open SimpleGraph
variable {V : Type*}

/-- The unique actual tree path; uniqueness is proved, not assumed by a
surrogate tree structure. The distance-minimizing library witness fixes it. -/
def rootedTreePath (G : SimpleGraph V) (hG : G.IsTree) (r a : V) : G.Walk r a :=
  (hG.connected.exists_path_of_dist r a).choose

lemma rootedTreePath_isPath (G : SimpleGraph V) (hG : G.IsTree) (r a : V) :
    (rootedTreePath G hG r a).IsPath :=
  (hG.connected.exists_path_of_dist r a).choose_spec.1

lemma rootedTreePath_length (G : SimpleGraph V) (hG : G.IsTree) (r a : V) :
    (rootedTreePath G hG r a).length = G.dist r a :=
  (hG.connected.exists_path_of_dist r a).choose_spec.2

variable [DecidableEq V]

/-- Union of the root paths to a finite collection of terminals. -/
def treePathHull (G : SimpleGraph V) (hG : G.IsTree) (r : V) (A : Finset V) : Finset V :=
  A.biUnion (fun a => (rootedTreePath G hG r a).support.toFinset)

lemma mem_treePathHull {G : SimpleGraph V} {hG : G.IsTree} {r v : V} {A : Finset V} :
    v ∈ treePathHull G hG r A ↔ ∃ a ∈ A, v ∈ (rootedTreePath G hG r a).support := by
  simp only [treePathHull,Finset.mem_biUnion,List.mem_toFinset]

lemma subset_treePathHull (G : SimpleGraph V) (hG : G.IsTree) (r : V) (A : Finset V) :
    A ⊆ treePathHull G hG r A := by
  intro a ha
  exact mem_treePathHull.mpr ⟨a,ha,(rootedTreePath G hG r a).end_mem_support⟩

lemma treePathHull_rootClosed (G : SimpleGraph V) (hG : G.IsTree) (r : V) (A : Finset V) :
    RootClosed G r (treePathHull G hG r A : Set V) := by
  intro v hv w hvw hd
  obtain ⟨a,ha,hva⟩ := mem_treePathHull.mp hv
  let p := rootedTreePath G hG r a
  have hp : p.IsPath := rootedTreePath_isPath G hG r a
  have hw : w ∈ (p.takeUntil v hva).support :=
    tree_closer_neighbor_mem_path hG (p.takeUntil v hva) (hp.takeUntil hva) hvw hd
  exact mem_treePathHull.mpr ⟨a,ha,p.support_takeUntil_subset_support hva hw⟩

/-- The bounded-radius part of the planar-separator size estimate. A face
with at most three distinct corners contributes at most 3*(radius+1)
vertices to its rooted path hull. No bound on the number of other vertices
or on the tree's valence is imposed. -/
theorem treePathHull_card_le (G : SimpleGraph V) (hG : G.IsTree) (r : V) (A : Finset V)
    (R : ℕ) (hR : ∀ a ∈ A, G.dist r a ≤ R) :
    (treePathHull G hG r A).card ≤ A.card * (R+1) := by
  calc
    (treePathHull G hG r A).card ≤ ∑ a ∈ A, (rootedTreePath G hG r a).support.toFinset.card :=
      Finset.card_biUnion_le
    _ ≤ ∑ a ∈ A, (R+1) := by
      apply Finset.sum_le_sum
      intro a ha
      have hh := (rootedTreePath G hG r a).support.toFinset_card_le
      rw [Walk.length_support,rootedTreePath_length] at hh
      exact hh.trans (Nat.add_le_add_right (hR a ha) 1)
    _ = A.card * (R+1) := by simp

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.TreePathIntDepth
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open SimpleGraph
variable {V : Type*} [DecidableEq V]

lemma rootedTreePath_depth_injOn (G : SimpleGraph V) (hG : G.IsTree) (r a : V) :
    Set.InjOn (fun v => G.dist r v) ((rootedTreePath G hG r a).support.toFinset : Set V) := by
  intro v hv w hw he
  have hv' := List.mem_toFinset.mp hv
  have hw' := List.mem_toFinset.mp hw
  have hvget := (rootedTreePath G hG r a).getVert_length_takeUntil hv'
  have hwget := (rootedTreePath G hG r a).getVert_length_takeUntil hw'
  rw [tree_path_length_eq_dist hG _ ((rootedTreePath_isPath G hG r a).takeUntil hv')] at hvget
  rw [tree_path_length_eq_dist hG _ ((rootedTreePath_isPath G hG r a).takeUntil hw')] at hwget
  exact hvget.symm.trans ((congrArg (rootedTreePath G hG r a).getVert he).trans hwget)

lemma tree_path_intBand_card_le (G : SimpleGraph V) (hG : G.IsTree) (r a : V) (L H : ℤ) :
    ((rootedTreePath G hG r a).support.toFinset.filter
      (fun v => L ≤ (G.dist r v : ℤ) ∧ (G.dist r v : ℤ) ≤ H)).card ≤ (H-L+1).toNat := by
  classical
  calc
    _ ≤ (Finset.Icc L H).card := by
      apply Finset.card_le_card_of_injOn (fun v => (G.dist r v : ℤ))
      · intro v hv
        exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hv).2
      · intro v hv w hw he
        apply rootedTreePath_depth_injOn G hG r a
          (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hw).1
        change (G.dist r v : ℤ) = (G.dist r w : ℤ) at he
        exact_mod_cast he
    _ = (H-L+1).toNat := by rw [Int.card_Icc]; congr 1; omega

/-- Integer-level version including empty negative BFS levels. -/
theorem treePathHull_intBand_card_le (G : SimpleGraph V) (hG : G.IsTree)
    (r : V) (A : Finset V) (L H : ℤ) :
    ((treePathHull G hG r A).filter
      (fun v => L ≤ (G.dist r v : ℤ) ∧ (G.dist r v : ℤ) ≤ H)).card ≤ A.card*(H-L+1).toNat := by
  classical
  have he : (treePathHull G hG r A).filter
      (fun v => L ≤ (G.dist r v : ℤ) ∧ (G.dist r v : ℤ) ≤ H) =
      A.biUnion (fun a => (rootedTreePath G hG r a).support.toFinset.filter
        (fun v => L ≤ (G.dist r v : ℤ) ∧ (G.dist r v : ℤ) ≤ H)) := by
    ext v
    simp only [Finset.mem_filter,mem_treePathHull,Finset.mem_biUnion,List.mem_toFinset]
    aesop
  rw [he]
  calc
    _ ≤ ∑ a ∈ A, ((rootedTreePath G hG r a).support.toFinset.filter
      (fun v => L ≤ (G.dist r v : ℤ) ∧ (G.dist r v : ℤ) ≤ H)).card := Finset.card_biUnion_le
    _ ≤ ∑ a ∈ A, (H-L+1).toNat :=
      Finset.sum_le_sum (fun a _ => tree_path_intBand_card_le G hG r a L H)
    _ = A.card*(H-L+1).toNat := by simp

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.SeparatorRecursion
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction.PlanarRecursion
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite partition with a recorded set of removed separator vertices.
Edges between distinct labels must meet that set. This is only the recursive
combinatorial stage; no planar separator is supplied by this definition. -/
structure CutPartition (G : SimpleGraph V) (U : Finset V) (K : ℕ) where
  label : V → ℕ
  removed : Finset V
  removed_subset : removed ⊆ U
  small : ∀ i, (U.filter (fun x => label x = i)).card ≤ K
  edge_const : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → x ∉ removed → y ∉ removed → label x = label y

namespace CutPartition
variable {G : SimpleGraph V} {U : Finset V} {K : ℕ}

def trivial (h : U.card ≤ K) : CutPartition G U K where
  label := fun _ => 0
  removed := ∅
  removed_subset := Finset.empty_subset _
  small := fun i => (Finset.card_le_card (Finset.filter_subset _ _)).trans h
  edge_const := by intros; rfl

end CutPartition

def region (U : Finset V) (t : V → Fin 3) (i : Fin 3) := U.filter (fun x => t x = i)

omit [Fintype V] [DecidableEq V] in
lemma mem_region {U : Finset V} {t : V → Fin 3} {i : Fin 3} {x : V} :
    x ∈ region U t i ↔ x ∈ U ∧ t x = i := Finset.mem_filter

def vertexNumber (x : V) : ℕ := (Fintype.equivFin V x).val

omit [DecidableEq V] in
lemma vertexNumber_injective : Function.Injective (vertexNumber (V := V)) :=
  fun _ _ h => (Fintype.equivFin V).injective (Fin.ext h)

def coloredLabel (t : V → Fin 3) (p q : V → ℕ) (x : V) : ℕ :=
  if t x = 0 then 3 * vertexNumber x else if t x = 1 then 3 * p x + 1 else 3 * q x + 2

omit [DecidableEq V] in
lemma coloredLabel_mod (t : V → Fin 3) (p q : V → ℕ) (x : V) :
    coloredLabel t p q x % 3 = (t x).val := by
  have hx := (t x).isLt
  have h0 : t x = 0 ↔ (t x).val = 0 := Fin.ext_iff
  have h1 : t x = 1 ↔ (t x).val = 1 := Fin.ext_iff
  simp only [coloredLabel]
  split_ifs <;> omega

omit [DecidableEq V] in
lemma coloredLabel_tag {t : V → Fin 3} {p q : V → ℕ} {x y : V}
    (h : coloredLabel t p q x = coloredLabel t p q y) : t x = t y := by
  apply Fin.ext
  rw [← coloredLabel_mod t p q x,← coloredLabel_mod t p q y,h]

omit [DecidableEq V] in
lemma coloredLabel_zero {t : V → Fin 3} {p q : V → ℕ} {x y : V}
    (hx : t x = 0) (h : coloredLabel t p q x = coloredLabel t p q y) : x = y := by
  have hy : t y = 0 := (coloredLabel_tag h).symm.trans hx
  simp only [coloredLabel,hx,hy,ite_true] at h
  exact vertexNumber_injective (by omega)

omit [DecidableEq V] in
lemma coloredLabel_one {t : V → Fin 3} {p q : V → ℕ} {x y : V}
    (hx : t x = 1) (h : coloredLabel t p q x = coloredLabel t p q y) : p x = p y := by
  have hy : t y = 1 := (coloredLabel_tag h).symm.trans hx
  norm_num [coloredLabel,hx,hy] at h
  omega

omit [DecidableEq V] in
lemma coloredLabel_two {t : V → Fin 3} {p q : V → ℕ} {x y : V}
    (hx : t x = 2) (h : coloredLabel t p q x = coloredLabel t p q y) : q x = q y := by
  have hy : t y = 2 := (coloredLabel_tag h).symm.trans hx
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [coloredLabel,hx,hy,h20,h21,ite_false] at h
  omega

omit [Fintype V] [DecidableEq V] in
/-- The three literal regions partition the carrier. -/
lemma region_card (U : Finset V) (t : V → Fin 3) :
    (region U t 0).card + (region U t 1).card + (region U t 2).card = U.card := by
  have h := Finset.sum_card_fiberwise_eq_card_filter U (Finset.univ : Finset (Fin 3)) t
  simp only [Finset.mem_univ,Finset.filter_true] at h
  simpa only [Fin.sum_univ_three,region] using h

lemma tag_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

namespace CutPartition
variable {G : SimpleGraph V} {U : Finset V} {K : ℕ} (t : V → Fin 3)
variable (P : CutPartition G (region U t 1) K) (Q : CutPartition G (region U t 2) K)

omit [DecidableEq V] in
lemma merge_small (hK : 0 < K) (i : ℕ) :
    (U.filter (fun x => coloredLabel t P.label Q.label x = i)).card ≤ K := by
  let F := U.filter (fun x => coloredLabel t P.label Q.label x = i)
  by_cases hF : F.Nonempty
  · obtain ⟨x,hxF⟩ := hF
    obtain ⟨hxU,hxi⟩ := Finset.mem_filter.mp hxF
    rcases tag_cases (t x) with hx | hx | hx
    · have hsub : F ⊆ {x} := by
        intro y hy
        obtain ⟨hyU,hyi⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_singleton.mpr (coloredLabel_zero hx (hxi.trans hyi.symm)).symm
      exact (Finset.card_le_card hsub).trans (by simpa only [Finset.card_singleton] using (show 1 ≤ K by omega))
    · apply (Finset.card_le_card (show F ⊆ (region U t 1).filter (fun y => P.label y = P.label x) from ?_)).trans (P.small _)
      intro y hy
      obtain ⟨hyU,hyi⟩ := Finset.mem_filter.mp hy
      have hxy := hxi.trans hyi.symm
      exact Finset.mem_filter.mpr ⟨mem_region.mpr ⟨hyU,(coloredLabel_tag hxy).symm.trans hx⟩,
        (coloredLabel_one hx hxy).symm⟩
    · apply (Finset.card_le_card (show F ⊆ (region U t 2).filter (fun y => Q.label y = Q.label x) from ?_)).trans (Q.small _)
      intro y hy
      obtain ⟨hyU,hyi⟩ := Finset.mem_filter.mp hy
      have hxy := hxi.trans hyi.symm
      exact Finset.mem_filter.mpr ⟨mem_region.mpr ⟨hyU,(coloredLabel_tag hxy).symm.trans hx⟩,
        (coloredLabel_two hx hxy).symm⟩
  · have he := Finset.not_nonempty_iff_eq_empty.mp hF
    change F.card ≤ K
    rw [he,Finset.card_empty]
    exact Nat.zero_le _

/-- One literal recursive step: every separator vertex becomes a singleton,
while the two nonadjacent sides retain their recursively constructed parts. -/
def merge (hK : 0 < K)
    (hsep : ∀ x ∈ region U t 1, ∀ y ∈ region U t 2, ¬ G.Adj x y) :
    CutPartition G U K where
  label := coloredLabel t P.label Q.label
  removed := region U t 0 ∪ P.removed ∪ Q.removed
  removed_subset := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp hx with hx | hx
      · exact (mem_region.mp hx).1
      · exact (mem_region.mp (P.removed_subset hx)).1
    · exact (mem_region.mp (Q.removed_subset hx)).1
  small := merge_small t P Q hK
  edge_const := by
    intro x hxU y hyU hxy hxR hyR
    have hxr : x ∉ region U t 0 ∧ x ∉ P.removed ∧ x ∉ Q.removed := by
      simpa only [Finset.mem_union,not_or,and_assoc] using hxR
    have hyr : y ∉ region U t 0 ∧ y ∉ P.removed ∧ y ∉ Q.removed := by
      simpa only [Finset.mem_union,not_or,and_assoc] using hyR
    have hx0 : t x ≠ 0 := fun h => hxr.1 (mem_region.mpr ⟨hxU,h⟩)
    have hy0 : t y ≠ 0 := fun h => hyr.1 (mem_region.mpr ⟨hyU,h⟩)
    rcases (tag_cases (t x)).resolve_left hx0 with hx | hx
    <;> rcases (tag_cases (t y)).resolve_left hy0 with hy | hy
    · have h := P.edge_const x (mem_region.mpr ⟨hxU,hx⟩) y (mem_region.mpr ⟨hyU,hy⟩) hxy hxr.2.1 hyr.2.1
      simp [coloredLabel,hx,hy,h]
    · exact (hsep x (mem_region.mpr ⟨hxU,hx⟩) y (mem_region.mpr ⟨hyU,hy⟩) hxy).elim
    · exact (hsep y (mem_region.mpr ⟨hyU,hy⟩) x (mem_region.mpr ⟨hxU,hx⟩) hxy.symm).elim
    · have h := Q.edge_const x (mem_region.mpr ⟨hxU,hx⟩) y (mem_region.mpr ⟨hyU,hy⟩) hxy hxr.2.2 hyr.2.2
      have h20 : (2 : Fin 3) ≠ 0 := by decide
      have h21 : (2 : Fin 3) ≠ 1 := by decide
      simp only [coloredLabel,hx,hy,h20,h21,ite_false,h]

lemma merge_removed_card (hK : 0 < K)
    (hsep : ∀ x ∈ region U t 1, ∀ y ∈ region U t 2, ¬ G.Adj x y) :
    (merge t P Q hK hsep).removed.card ≤
      (region U t 0).card + P.removed.card + Q.removed.card := by
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)

end CutPartition
end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.SeparatorBudget
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion

/-- A charging potential for the recursive separator construction. The
constant is deliberately inessential: only existence of K is required. -/
def budget (c K n : ℝ) : ℝ := 16 * c * n / Real.sqrt K - 8 * c * Real.sqrt n

lemma budget_nonneg {c K n : ℝ} (hc : 0 ≤ c) (hK : 0 < K)
    (hn : 0 ≤ n) (hlow : K ≤ 4 * n) : 0 ≤ budget c K n := by
  have hk := Real.sqrt_pos.2 hK
  have hx := Real.sqrt_nonneg n
  have hks := Real.sq_sqrt hK.le
  have hxs := Real.sq_sqrt hn
  have hbound : Real.sqrt K ≤ 2 * Real.sqrt n := by nlinarith
  have hprod : Real.sqrt n * Real.sqrt K ≤ 2 * n := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg n) (sub_nonneg.mpr hbound)]
  have hmul := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 8*c by positivity)
  unfold budget
  apply sub_nonneg.mpr
  apply (le_div_iff₀ hk).mpr
  nlinarith

lemma sqrt_split_gain {n s a b : ℝ} (hn : 0 ≤ n) (ha : n/4 ≤ a) (hb : n/4 ≤ b)
    (hs : s ≤ n/12) (hsum : s+a+b=n) :
    (9/8 : ℝ) * Real.sqrt n ≤ Real.sqrt a + Real.sqrt b := by
  have ha0 : 0 ≤ a := le_trans (by positivity) ha
  have hb0 : 0 ≤ b := le_trans (by positivity) hb
  have hx := Real.sqrt_nonneg a
  have hy := Real.sqrt_nonneg b
  have hz := Real.sqrt_nonneg n
  have hxs := Real.sq_sqrt ha0
  have hys := Real.sq_sqrt hb0
  have hzs := Real.sq_sqrt hn
  have hzx : Real.sqrt n / 2 ≤ Real.sqrt a := by nlinarith
  have hzy : Real.sqrt n / 2 ≤ Real.sqrt b := by nlinarith
  have hp := mul_le_mul hzx hzy (by positivity : 0 ≤ Real.sqrt n / 2) hx
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith

lemma split_numeric {c K n s a b : ℝ} (hc : 0 ≤ c) (hn : 0 ≤ n)
    (hK : 144*c^2 ≤ K) (hKn : K ≤ n) (hsep : s ≤ c * Real.sqrt n)
    (hsum : s+a+b=n) (ha : 3*a ≤ 2*n) (hb : 3*b ≤ 2*n) :
    s ≤ n/12 ∧ n/4 ≤ a ∧ n/4 ≤ b := by
  have hz := Real.sqrt_nonneg n
  have hzs := Real.sq_sqrt hn
  have hzc : 12*c ≤ Real.sqrt n := by
    apply (mul_self_le_mul_self_iff (mul_nonneg (by norm_num) hc) hz).mpr
    nlinarith
  have hs : s ≤ n/12 := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg n) (sub_nonneg.mpr hzc)]
  exact ⟨hs,by linarith,by linarith⟩

lemma budget_step {c K n s a b : ℝ} (hc : 0 ≤ c) (hK : 0 < K) (hn : 0 ≤ n)
    (hs0 : 0 ≤ s) (ha : n/4 ≤ a) (hb : n/4 ≤ b)
    (hs : s ≤ n/12) (hsep : s ≤ c * Real.sqrt n) (hsum : s+a+b=n) :
    s + budget c K a + budget c K b ≤ budget c K n := by
  have hg := sqrt_split_gain hn ha hb hs hsum
  have hp : s ≤ 8*c*(Real.sqrt a+Real.sqrt b-Real.sqrt n) := by
    have hh := mul_le_mul_of_nonneg_left hg (show 0 ≤ 8*c by positivity)
    nlinarith
  have hnon : 0 ≤ 16*c*s/Real.sqrt K := by positivity
  have hid : s + budget c K a + budget c K b = budget c K n +
      (s-8*c*(Real.sqrt a+Real.sqrt b-Real.sqrt n)-16*c*s/Real.sqrt K) := by
    unfold budget
    rw [← hsum]
    ring
  rw [hid]
  linarith

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.SeparatorDecomposition
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Balanced vertex separators of size at most the square-root bound. -/
def HasBalancedSeparators (G : SimpleGraph V) (c : ℝ) : Prop :=
  ∀ U : Finset V, ∃ t : V → Fin 3,
    ((region U t 0).card : ℝ) ≤ c * Real.sqrt U.card ∧
    3 * (region U t 1).card ≤ 2 * U.card ∧
    3 * (region U t 2).card ≤ 2 * U.card ∧
    ∀ x ∈ region U t 1, ∀ y ∈ region U t 2, ¬G.Adj x y

/-- Recursive charging for finite parts and removed vertices using balanced
separators and a finite cutoff. -/
theorem partition_of_balanced_separators {G : SimpleGraph V} {c : ℝ} (hc : 0 ≤ c)
    (hsep : HasBalancedSeparators G c) (K : ℕ) (hK : 0 < K)
    (hcap : 144*c^2 ≤ (K : ℝ)) (U : Finset V) :
    ∃ P : CutPartition G U K, (P.removed.card : ℝ) ≤ 16*c*U.card/Real.sqrt K := by
  have strong : ∀ n : ℕ, ∀ W : Finset V, W.card = n → (K : ℝ) ≤ 4*(n : ℝ) →
      ∃ P : CutPartition G W K, (P.removed.card : ℝ) ≤ budget c K n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro W hW hlow
      subst n
      by_cases hsmall : W.card ≤ K
      · refine ⟨CutPartition.trivial hsmall,?_⟩
        simpa only [CutPartition.trivial,Finset.card_empty,Nat.cast_zero] using
          (budget_nonneg hc (by exact_mod_cast hK) (by positivity) hlow)
      · have hlarge : K < W.card := Nat.lt_of_not_ge hsmall
        obtain ⟨t,hs,ha,hb,hnoedge⟩ := hsep W
        have hsum : ((region W t 0).card : ℝ) + (region W t 1).card +
            (region W t 2).card = W.card := by exact_mod_cast region_card W t
        have hnum := split_numeric hc (show 0 ≤ (W.card : ℝ) by positivity) hcap
          (show (K : ℝ) ≤ W.card by exact_mod_cast hlarge.le) hs hsum
          (show (3 : ℝ)*(region W t 1).card ≤ 2*W.card by exact_mod_cast ha)
          (show (3 : ℝ)*(region W t 2).card ≤ 2*W.card by exact_mod_cast hb)
        have ha_lt : (region W t 1).card < W.card := by omega
        have hb_lt : (region W t 2).card < W.card := by omega
        have hKr : (K : ℝ) ≤ W.card := by exact_mod_cast hlarge.le
        have ha_low : (K : ℝ) ≤ 4*((region W t 1).card : ℝ) := by linarith [hnum.2.1]
        have hb_low : (K : ℝ) ≤ 4*((region W t 2).card : ℝ) := by linarith [hnum.2.2]
        obtain ⟨P,hP⟩ := ih _ ha_lt (region W t 1) rfl ha_low
        obtain ⟨Q,hQ⟩ := ih _ hb_lt (region W t 2) rfl hb_low
        refine ⟨P.merge t Q hK hnoedge,?_⟩
        have hcount : ((P.merge t Q hK hnoedge).removed.card : ℝ) ≤
            (region W t 0).card + (P.removed.card : ℝ) + Q.removed.card := by
          exact_mod_cast CutPartition.merge_removed_card t P Q hK hnoedge
        have hstep := budget_step hc (show (0 : ℝ) < K by exact_mod_cast hK)
          (show 0 ≤ (W.card : ℝ) by positivity)
          (show 0 ≤ ((region W t 0).card : ℝ) by positivity)
          hnum.2.1 hnum.2.2 hnum.1 hs hsum
        linarith
  by_cases hsmall : U.card ≤ K
  · refine ⟨CutPartition.trivial hsmall,?_⟩
    simp only [CutPartition.trivial,Finset.card_empty,Nat.cast_zero]
    positivity
  · have hlarge : K < U.card := Nat.lt_of_not_ge hsmall
    have hlow : (K : ℝ) ≤ 4*(U.card : ℝ) := by
      have hh : (K : ℝ) ≤ U.card := by exact_mod_cast hlarge.le
      linarith [show 0 ≤ (U.card : ℝ) by positivity]
    obtain ⟨P,hP⟩ := strong U.card U rfl hlow
    refine ⟨P,hP.trans ?_⟩
    unfold budget
    exact sub_le_self _ (by positivity)

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.SeparatorCutoff
section
namespace OAI

section
section


noncomputable section
universe vertexUniverse
namespace HyperbolicObstruction.PlanarRecursion

lemma exists_separator_cutoff (c d eta : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (heta : 0 < eta) :
    ∃ K : ℕ, 0 < K ∧ 144*c^2 ≤ (K : ℝ) ∧ d*(16*c/Real.sqrt K) ≤ eta := by
  let r := 16*c*d/eta
  obtain ⟨K,hK⟩ := exists_nat_gt (max (144*c^2) (max 1 (r^2)))
  have hcap : 144*c^2 ≤ (K : ℝ) := le_trans (le_max_left _ _) hK.le
  have hpos : (1 : ℝ) < K := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hK
  have hk : 0 < K := by exact_mod_cast (lt_trans (by norm_num : (0 : ℝ) < 1) hpos)
  have hsq : r^2 ≤ (K : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hK.le
  have hroot : r ≤ Real.sqrt K := by
    exact (Real.le_sqrt (by dsimp [r]; positivity) (by positivity)).mpr hsq
  have hh := mul_le_mul_of_nonneg_right hroot heta.le
  have hid : r*eta = 16*c*d := by dsimp only [r]; field_simp
  rw [hid] at hh
  refine ⟨K,hk,hcap,?_⟩
  calc
    d*(16*c/Real.sqrt K) = (16*c*d)/Real.sqrt K := by ring
    _ ≤ eta := (div_le_iff₀ (Real.sqrt_pos.2 (by exact_mod_cast hk))).mpr (by nlinarith)

/-- Uniform recursive partition theorem from balanced separators. The cutoff is
chosen before the finite vertex type, graph, and all recursive subproblems. -/
theorem uniform_bounded_partition (c d eta : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (heta : 0 < eta) :
    ∃ K : ℕ, 0 < K ∧ ∀ (V : Type vertexUniverse) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      HasBalancedSeparators G c → ∀ U : Finset V,
      ∃ P : CutPartition G U K, d*(P.removed.card : ℝ) ≤ eta*U.card := by
  obtain ⟨K,hK,hcap,hcoef⟩ := exists_separator_cutoff c d eta hc hd heta
  refine ⟨K,hK,?_⟩
  intro V _ _ G hsep U
  obtain ⟨P,hP⟩ := partition_of_balanced_separators hc hsep K hK hcap U
  refine ⟨P,?_⟩
  calc
    d*(P.removed.card : ℝ) ≤ d*(16*c*U.card/Real.sqrt K) := mul_le_mul_of_nonneg_left hP hd
    _ = (d*(16*c/Real.sqrt K))*U.card := by ring
    _ ≤ eta*U.card := mul_le_mul_of_nonneg_right hcoef (by positivity)

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.FinitePolyhedron
section
namespace OAI

section


/-! Literal barycentric realizations of finite abstract complexes. No abstract
CW or homotopy replacement is used in the definitions. -/
noncomputable section
open scoped Topology
namespace HyperbolicObstruction.FinitePolyhedron
variable {V : Type*} [Fintype V]

def simplex (s : Finset V) : Set (V → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧ ∀ i, i ∉ s → x i = 0}

def carrierSet (K : AbstractSimplicialComplex V) : Set (V → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧
    ∃ s ∈ K.faces, ∀ i, i ∉ s → x i = 0}

abbrev Carrier (K : AbstractSimplicialComplex V) := carrierSet K

lemma simplex_convex (s : Finset V) : Convex ℝ (simplex s) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ←Finset.mul_sum, hx.2.1, hy.2.1, mul_one, hab]
  · intro i hi
    simp [hx.2.2 i hi, hy.2.2 i hi]

lemma simplex_closed (s : Finset V) : IsClosed (simplex s) := by
  change IsClosed ({point : V → ℝ | ∀ index, 0 ≤ point index} ∩
    ({point : V → ℝ | (∑ index, point index) = 1} ∩
      {point : V → ℝ | ∀ index, index ∉ s → point index = 0}))
  apply IsClosed.inter
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun index =>
      isClosed_le continuous_const (continuous_apply index)
  · apply IsClosed.inter
    · exact isClosed_eq (by fun_prop) continuous_const
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun index => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply index) continuous_const

lemma simplex_compact (s : Finset V) : IsCompact (simplex s) := by
  refine (isCompact_Icc : IsCompact (Set.Icc (0 : V → ℝ) 1)).of_isClosed_subset
    (simplex_closed s) ?_
  intro point hpoint
  refine ⟨hpoint.1, fun index => ?_⟩
  calc
    point index ≤ ∑ other, point other :=
      Finset.single_le_sum (fun other _ => hpoint.1 other) (Finset.mem_univ index)
    _ = 1 := hpoint.2.1

lemma carrierSet_eq_union (K : AbstractSimplicialComplex V) :
    carrierSet K = ⋃ s ∈ K.faces, simplex s := by
  ext x
  simp only [carrierSet, Set.mem_ofPred_eq, Set.mem_iUnion, simplex]
  exact ⟨fun ⟨h0,h1,s,hs,hx⟩ => ⟨s,hs,h0,h1,hx⟩,
    fun ⟨s,hs,h0,h1,hx⟩ => ⟨h0,h1,s,hs,hx⟩⟩

lemma carrierSet_compact (K : AbstractSimplicialComplex V) : IsCompact (carrierSet K) := by
  rw [carrierSet_eq_union]
  exact Set.toFinite K.faces |>.isCompact_biUnion (fun s _ => simplex_compact s)

instance (K : AbstractSimplicialComplex V) : CompactSpace (Carrier K) :=
  isCompact_iff_compactSpace.mp (carrierSet_compact K)

def vertex (K : AbstractSimplicialComplex V) (v : V) : Carrier K := by
  classical
  exact ⟨Pi.single v 1, by
    refine ⟨?_, ?_, {v}, K.singleton_mem v, ?_⟩
    · intro i
      simp only [Pi.single_apply]
      split_ifs <;> norm_num
    · simp
    · intro i hi
      simp only [Finset.mem_singleton] at hi
      simp [hi]⟩

lemma vertex_mem_simplex (K : AbstractSimplicialComplex V) {s : Finset V} {v : V} (hv : v ∈ s) :
    (vertex K v).val ∈ simplex s := by
  refine ⟨(vertex K v).property.1, (vertex K v).property.2.1, ?_⟩
  intro i hi
  have hne : i ≠ v := by rintro rfl; exact hi hv
  simp [vertex, hne]

lemma simplex_subset_carrier (K : AbstractSimplicialComplex V) {s : Finset V} (hs : s ∈ K.faces) :
    simplex s ⊆ carrierSet K :=
  fun _ hx => ⟨hx.1,hx.2.1,s,hs,hx.2.2⟩

lemma joined_of_simplex (K : AbstractSimplicialComplex V) {s : Finset V} (hs : s ∈ K.faces)
    (x y : Carrier K) (hx : x.val ∈ simplex s) (hy : y.val ∈ simplex s) : Joined x y := by
  exact (((simplex_convex s).isPathConnected ⟨x.val,hx⟩).joinedIn x.val hx y.val hy).mono
    (simplex_subset_carrier K hs) |>.joined_subtype

lemma vertex_joined_of_edge [DecidableEq V] (K : AbstractSimplicialComplex V) {a b : V}
    (hab : {a,b} ∈ K.faces) : Joined (vertex K a) (vertex K b) :=
  joined_of_simplex K hab _ _ (vertex_mem_simplex K (by simp)) (vertex_mem_simplex K (by simp))

lemma exists_joined_vertex (K : AbstractSimplicialComplex V) (x : Carrier K) :
    ∃ v : V, Joined x (vertex K v) := by
  obtain ⟨s,hs,hx⟩ := x.property.2.2
  obtain ⟨v,hv⟩ := (K.isRelLowerSet_faces hs).1
  exact ⟨v,joined_of_simplex K hs x _ ⟨x.property.1,x.property.2.1,hx⟩ (vertex_mem_simplex K hv)⟩

lemma pathConnected_of_vertex_connected (K : AbstractSimplicialComplex V) (v : V)
    (h : ∀ w, Joined (vertex K v) (vertex K w)) : PathConnectedSpace (Carrier K) := by
  refine ⟨⟨vertex K v⟩, fun x y => ?_⟩
  obtain ⟨a,ha⟩ := exists_joined_vertex K x
  obtain ⟨b,hb⟩ := exists_joined_vertex K y
  exact ha.trans ((h a).symm.trans ((h b).trans hb.symm))

end HyperbolicObstruction.FinitePolyhedron
end
end

section

end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.FinitePolyhedronLocal
section
namespace OAI

/-! Finite barycentric carriers are strongly locally contractible. The
contracting neighborhoods retain every positive coordinate of their center,
so straight contraction never crosses a missing simplex. -/
noncomputable section

open scoped Topology
open Set
namespace HyperbolicObstruction.FinitePolyhedron
variable {V : Type*} [Fintype V] (K : AbstractSimplicialComplex V)

def wideStar (x : Carrier K) : Set (V → ℝ) :=
  {y | ∀ i, 0 < x.val i → 0 < y i}

lemma wideStar_open (x : Carrier K) : IsOpen (wideStar K x) := by
  have he : wideStar K x = ⋂ i : V, {y : V → ℝ | 0 < x.val i → 0 < y i} := by
    ext y; simp [wideStar]
  rw [he]
  apply isOpen_iInter_of_finite
  intro i
  by_cases hi : 0 < x.val i
  · simpa only [hi, true_implies] using isOpen_lt continuous_const (continuous_apply i)
  · simp [hi]

lemma self_mem_wideStar (x : Carrier K) : x.val ∈ wideStar K x := fun _ hi => hi

lemma supported_on_face (x : Carrier K) {y : V → ℝ} (hy : y ∈ wideStar K x)
    {s : Finset V} (hs : ∀ i, i ∉ s → y i = 0) : x.val ∈ simplex s := by
  refine ⟨x.property.1, x.property.2.1, ?_⟩
  intro i hi
  have hn : ¬ 0 < x.val i := by
    intro h
    have hp := hy i h
    rw [hs i hi] at hp
    exact lt_irrefl _ hp
  exact le_antisymm (not_lt.mp hn) (x.property.1 i)

lemma wideStar_starConvex (x : Carrier K) :
    StarConvex ℝ x.val (carrierSet K ∩ wideStar K x) := by
  rintro y ⟨hy,hxy⟩ a b ha hb hab
  obtain ⟨s,hs,hys⟩ := hy.2.2
  have hx := supported_on_face K x hxy hys
  have hi := simplex_convex s hx ⟨hy.1,hy.2.1,hys⟩ ha hb hab
  refine ⟨simplex_subset_carrier K hs hi,?_⟩
  intro i hxi
  change 0 < a * x.val i + b * y i
  have hyi := hxy i hxi
  by_cases hap : a = 0
  · have hb1 : b = 1 := by linarith
    simpa [hap,hb1] using hyi
  · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha (Ne.symm hap)) hxi) (mul_nonneg hb hyi.le)

/-- Intersection of a straight-contraction star with an arbitrarily small
ambient ball. -/
def smallStar (x : Carrier K) (ε : ℝ) : Set (Carrier K) :=
  {y | y.val ∈ wideStar K x ∧ dist y x < ε}

def smallStarAmbient (x : Carrier K) (ε : ℝ) : Set (V → ℝ) :=
  (carrierSet K ∩ wideStar K x) ∩ Metric.ball x.val ε

lemma smallStarAmbient_starConvex (x : Carrier K) {ε : ℝ} (hε : 0 < ε) :
    StarConvex ℝ x.val (smallStarAmbient K x ε) :=
  (wideStar_starConvex K x).inter ((convex_ball x.val ε).starConvex (Metric.mem_ball_self hε))

lemma smallStarAmbient_mem (x : Carrier K) {ε : ℝ} (hε : 0 < ε) :
    x.val ∈ smallStarAmbient K x ε :=
  ⟨⟨x.property,self_mem_wideStar K x⟩,Metric.mem_ball_self hε⟩

/-- Flatten the two subtypes without changing their subspace topology. -/
def smallStarHomeomorph (x : Carrier K) (ε : ℝ) :
    smallStar K x ε ≃ₜ smallStarAmbient K x ε where
  toFun y := ⟨y.val.val,⟨y.val.property,y.property.1⟩,y.property.2⟩
  invFun y := ⟨⟨y.val,y.property.1.1⟩,y.property.1.2,y.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

lemma smallStar_contractible (x : Carrier K) {ε : ℝ} (hε : 0 < ε) :
    ContractibleSpace (smallStar K x ε) := by
  have : ContractibleSpace (smallStarAmbient K x ε) :=
    (smallStarAmbient_starConvex K x hε).contractibleSpace ⟨x.val,smallStarAmbient_mem K x hε⟩
  exact (smallStarHomeomorph K x ε).contractibleSpace

lemma smallStar_nhds (x : Carrier K) {ε : ℝ} (hε : 0 < ε) :
    smallStar K x ε ∈ 𝓝 x := by
  apply IsOpen.mem_nhds
  · exact ((wideStar_open K x).preimage continuous_subtype_val).inter Metric.isOpen_ball
  · exact ⟨self_mem_wideStar K x,by simpa using hε⟩

instance stronglyLocallyContractible : StronglyLocallyContractibleSpace (Carrier K) where
  contractible_basis x := by
    rw [Filter.hasBasis_self]
    intro U hU
    obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hU
    exact ⟨smallStar K x ε,smallStar_nhds K x hε,smallStar_contractible K x hε,
      fun y hy => hsub hy.2⟩

end HyperbolicObstruction.FinitePolyhedron
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.FinitePolyhedronVoltage
section
namespace OAI

/-! A literal flat principal covering of a barycentric polyhedron, obtained
from edge voltages satisfying exactly the two-dimensional face relations.
The topology is Mathlib's fiber-bundle gluing topology, not the product.
This construction does not assert that the cover is simply connected. -/
noncomputable section

open scoped Topology
open Set
namespace HyperbolicObstruction.FinitePolyhedron
variable {V : Type*} [Fintype V] (K : AbstractSimplicialComplex V)

/-- The open star of a vertex in the actual barycentric realization. -/
def openStar (v : V) : Set (Carrier K) := {x | 0 < x.val v}

lemma openStar_isOpen (v : V) : IsOpen (openStar K v) :=
  isOpen_lt continuous_const ((continuous_apply v).comp continuous_subtype_val)

lemma exists_positive (x : Carrier K) : ∃ v, 0 < x.val v := by
  by_contra! h
  have hz : ∀ v, x.val v = 0 := fun v => le_antisymm (h v) (x.property.1 v)
  have hh := x.property.2.1
  simp only [hz,Finset.sum_const_zero] at hh
  norm_num at hh

variable [DecidableEq V]

lemma face_of_positive (x : Carrier K) {s : Finset V} (hs : s.Nonempty)
    (hpos : ∀ v ∈ s, 0 < x.val v) : s ∈ K.faces := by
  obtain ⟨t,ht,hxt⟩ := x.property.2.2
  refine (K.isRelLowerSet_faces ht).2 ?_ hs
  intro v hv
  by_contra hn
  have hp := hpos v hv
  rw [hxt v hn] at hp
  exact lt_irrefl _ hp

lemma triangle_of_positive (x : Carrier K) {a b c : V}
    (ha : 0 < x.val a) (hb : 0 < x.val b) (hc : 0 < x.val c) :
    {a,b,c} ∈ K.faces := by
  apply face_of_positive K x (by simp)
  intro v hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl <;> assumption

variable (G : Type*) [Group G]

/-- An edge-voltage cocycle. Values off the edge set are immaterial. -/
structure Voltage where
  value : V → V → G
  self : ∀ v, value v v = 1
  triangle : ∀ a b c, {a,b,c} ∈ K.faces → value a b * value b c = value a c

namespace Voltage
variable {K G} (v : Voltage K G)

omit [Fintype V] in
lemma reverse {a b : V} (h : {a,b} ∈ K.faces) : v.value b a = (v.value a b)⁻¹ := by
  have hh := v.triangle a b a (by
    have hf : ({a,b,a} : Finset V) = {a,b} := by ext z; simp; tauto
    rw [hf]; exact h)
  rw [v.self] at hh
  exact eq_inv_of_mul_eq_one_right hh

variable [TopologicalSpace G] [DiscreteTopology G]

/-- Charts retain the positive barycentric coordinate of their chosen vertex.
Multiplicative transition functions are locally constant, with the literal
triangular relation providing their cocycle identity. -/
def core : FiberBundleCore V (Carrier K) G where
  baseSet := openStar K
  isOpen_baseSet := openStar_isOpen K
  indexAt x := (exists_positive K x).choose
  mem_baseSet_at x := (exists_positive K x).choose_spec
  coordChange i j _ g := g * v.value i j
  coordChange_self i _ _ g := by rw [v.self,mul_one]
  continuousOn_coordChange i j :=
    ((continuous_of_discreteTopology : Continuous (fun g : G => g * v.value i j)).comp continuous_snd).continuousOn
  coordChange_comp i j k x hx g := by
    rw [mul_assoc,v.triangle i j k (triangle_of_positive K x hx.1.1 hx.1.2 hx.2)]

abbrev TotalSpace := v.core.TotalSpace
abbrev proj : v.TotalSpace → Carrier K := v.core.proj

lemma isCoveringMap : IsCoveringMap v.proj := FiberBundle.isCoveringMap

lemma proj_surjective : Function.Surjective v.proj := fun x => ⟨⟨x,(1 : G)⟩,rfl⟩

end Voltage
end HyperbolicObstruction.FinitePolyhedron
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.FinitePolygonModel
section
namespace OAI

/-! A finite simplicial model of a literal finite polygon incidence system.
All edges are split three times, and every boundary occurrence has its own
collar vertex. Thus loops, repeated boundary vertices and parallel edges are
not silently identified. The carrier/homotopy comparison is a later theorem. -/
noncomputable section

namespace HyperbolicObstruction.FinitePolygonModel
open FinitePolyhedron

structure Data (V E C : Type*) where
  size : C → ℕ
  positive : ∀ c, 0 < size c
  start : E × Bool → V
  side : (c : C) → Fin (size c) → E × Bool
  closed : ∀ c i, start (side c (finRotate (size c) i)) =
    start ((side c i).1, !(side c i).2)

namespace Data
variable {V E C : Type*}
variable (P : Data V E C)

abbrev Position := (c : C) × (Fin (P.size c) × Fin 3)
abbrev GraphVertex := V ⊕ (E × Bool)
abbrev Vertex := GraphVertex (V := V) (E := E) ⊕ (C ⊕ P.Position)

abbrev graph (v : GraphVertex (V := V) (E := E)) : P.Vertex := .inl v
abbrev old (v : V) : P.Vertex := P.graph (.inl v)
abbrev mid (e : E) (b : Bool) : P.Vertex := P.graph (.inr (e,b))
abbrev apex (c : C) : P.Vertex := .inr (.inl c)
abbrev outer (q : P.Position) : P.Vertex := .inr (.inr q)

def next (q : P.Position) : P.Position :=
  ⟨q.1, if h : q.2.2.val = 2 then (finRotate (P.size q.1) q.2.1,0)
    else (q.2.1,⟨q.2.2.val+1,by omega⟩)⟩

lemma next_ne (q : P.Position) : P.next q ≠ q := by
  rcases q with ⟨c,i,j⟩
  intro h
  have hh := congrArg (fun a : P.Position => a.2.2.val) h
  simp only [Data.next] at hh
  split_ifs at hh with hj
  · change (0 : ℕ) = j.val at hh
    omega
  · change j.val + 1 = j.val at hh
    omega

/-- Start of one of the three subdivided segments of a signed old edge. -/
def dartStart (e : E × Bool) (j : Fin 3) : P.Vertex :=
  if j.val = 0 then P.old (P.start e)
  else if j.val = 1 then P.mid e.1 e.2 else P.mid e.1 (!e.2)

def base (q : P.Position) : P.Vertex := P.dartStart (P.side q.1 q.2.1) q.2.2

variable [DecidableEq V] [DecidableEq E] [DecidableEq C]

/-- The three positive graph segments. -/
def graphFace (e : E) (j : Fin 3) : Finset P.Vertex :=
  if j.val = 0 then {P.old (P.start (e,true)),P.mid e true}
  else if j.val = 1 then {P.mid e true,P.mid e false}
  else {P.mid e false,P.old (P.start (e,false))}

/-- Two simplices in each mapping-cylinder rectangle and one cap simplex. -/
def collarFace (q : P.Position) (j : Fin 3) : Finset P.Vertex :=
  if j.val = 0 then {P.outer q,P.base q,P.base (P.next q)}
  else if j.val = 1 then {P.outer q,P.outer (P.next q),P.base (P.next q)}
  else {P.outer q,P.outer (P.next q),P.apex q.1}

abbrev Facet := (E × Fin 3) ⊕ (P.Position × Fin 3)
def facet : P.Facet → Finset P.Vertex
  | .inl e => P.graphFace e.1 e.2
  | .inr q => P.collarFace q.1 q.2

def complex : AbstractSimplicialComplex P.Vertex where
  faces := {s | s.Nonempty ∧ (s.card ≤ 1 ∨ ∃ f : P.Facet, s ⊆ P.facet f)}
  isRelLowerSet_faces := by
    rintro s ⟨hs,h⟩
    refine ⟨hs,fun t hts ht => ⟨ht,?_⟩⟩
    rcases h with h|⟨f,hf⟩
    · exact Or.inl ((Finset.card_le_card hts).trans h)
    · exact Or.inr ⟨f,hts.trans hf⟩
  singleton_mem := fun v => ⟨Finset.singleton_nonempty v,Or.inl (by simp)⟩

lemma facet_face (f : P.Facet) : P.facet f ∈ P.complex.faces := by
  refine ⟨?_,Or.inr ⟨f,Finset.Subset.refl _⟩⟩
  cases f with
  | inl e => dsimp [facet,graphFace]; split_ifs <;> simp
  | inr q => dsimp [facet,collarFace]; split_ifs <;> simp

lemma simplex_card_le_three {s : Finset P.Vertex} (hs : s ∈ P.complex.faces) : s.card ≤ 3 := by
  have ht (a b c : P.Vertex) : ({a,b,c} : Finset P.Vertex).card ≤ 3 :=
    (Finset.card_insert_le a {b,c}).trans (Nat.add_le_add_right Finset.card_le_two 1)
  rcases hs.2 with h|⟨f,hf⟩
  · omega
  · apply (Finset.card_le_card hf).trans
    cases f with
    | inl e => dsimp [facet,graphFace]; split_ifs <;> exact Finset.card_le_two.trans (by decide)
    | inr q => dsimp [facet,collarFace]; split_ifs <;> exact ht _ _ _

lemma edge_of_facet (f : P.Facet) {a b : P.Vertex} (ha : a ∈ P.facet f) (hb : b ∈ P.facet f) :
    {a,b} ∈ P.complex.faces := by
  refine ⟨by simp,Or.inr ⟨f,?_⟩⟩
  intro i hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl <;> assumption

variable [Fintype V] [Fintype E] [Fintype C]

lemma joined_of_facet (f : P.Facet) {a b : P.Vertex} (ha : a ∈ P.facet f) (hb : b ∈ P.facet f) :
    Joined (vertex P.complex a) (vertex P.complex b) :=
  vertex_joined_of_edge P.complex (P.edge_of_facet f ha hb)

lemma mid_joined_start (e : E) (b : Bool) :
    Joined (vertex P.complex (P.mid e b)) (vertex P.complex (P.old (P.start (e,b)))) := by
  cases b
  · exact P.joined_of_facet (.inl (e,2)) (by simp [facet,graphFace]) (by simp [facet,graphFace])
  · exact P.joined_of_facet (.inl (e,0)) (by simp [facet,graphFace]) (by simp [facet,graphFace])

lemma endpoints_joined (e : E) :
    Joined (vertex P.complex (P.old (P.start (e,true))))
      (vertex P.complex (P.old (P.start (e,false)))) :=
  (P.mid_joined_start e true).symm.trans
    ((P.joined_of_facet (.inl (e,1)) (by simp [facet,graphFace]) (by simp [facet,graphFace])).trans
      (P.mid_joined_start e false))

lemma outer_joined_base (q : P.Position) :
    Joined (vertex P.complex (P.outer q)) (vertex P.complex (P.base q)) :=
  P.joined_of_facet (.inr (q,0)) (by simp [facet,collarFace]) (by simp [facet,collarFace])

lemma apex_joined_outer (c : C) :
    Joined (vertex P.complex (P.apex c))
      (vertex P.complex (P.outer ⟨c,(⟨0,P.positive c⟩,0)⟩)) :=
  P.joined_of_facet (.inr (⟨c,(⟨0,P.positive c⟩,0)⟩,2))
    (by simp [facet,collarFace]) (by simp [facet,collarFace])

/-- Connectedness is reduced exactly to the old graph, not assumed for the
new carrier. -/
lemma pathConnected_of_graph (v : V)
    (h : ∀ w : V, Joined (vertex P.complex (P.old v)) (vertex P.complex (P.old w))) :
    PathConnectedSpace (Carrier P.complex) := by
  have hm : ∀ e b, Joined (vertex P.complex (P.old v)) (vertex P.complex (P.mid e b)) :=
    fun e b => (h (P.start (e,b))).trans (P.mid_joined_start e b).symm
  have hb : ∀ q, Joined (vertex P.complex (P.old v)) (vertex P.complex (P.base q)) := by
    intro q
    dsimp [base,dartStart]
    split_ifs
    · exact h _
    · exact hm _ _
    · exact hm _ _
  have ho : ∀ q, Joined (vertex P.complex (P.old v)) (vertex P.complex (P.outer q)) :=
    fun q => (hb q).trans (P.outer_joined_base q).symm
  apply pathConnected_of_vertex_connected P.complex (P.old v)
  rintro ((w|⟨e,b⟩)|(c|q))
  · exact h w
  · exact hm e b
  · exact (ho _).trans (P.apex_joined_outer c).symm
  · exact ho q

end Data
end HyperbolicObstruction.FinitePolygonModel
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.SimplexCoordinates
section
namespace OAI

section


/-! Explicit finite simplex coordinates, with the actual barycentric subspace
topology. No CW coordinate comparison is assumed. -/
noncomputable section
open scoped Topology
namespace HyperbolicObstruction.FinitePolyhedron
variable {V : Type*} [DecidableEq V] {n : ℕ}

def barycentric (e : Fin n → V) (z : Fin n → ℝ) : V → ℝ := fun j =>
  ∑ i, if e i = j then z i else 0

lemma barycentric_continuous (e : Fin n → V) : Continuous (barycentric e) := by
  apply continuous_pi
  intro j
  unfold barycentric
  apply continuous_finsetSum
  intro i hi
  split_ifs <;> fun_prop

lemma barycentric_at {e : Fin n → V} (he : Function.Injective e)
    (z : Fin n → ℝ) (i : Fin n) : barycentric e z (e i) = z i := by
  simp [barycentric,he.eq_iff]
lemma barycentric_off {e : Fin n → V} (z : Fin n → ℝ) {j : V}
    (hj : j ∉ Finset.univ.image e) : barycentric e z j = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro i hi
  exact ite_eq_right (fun h => hj (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,h⟩))

variable [Fintype V]

lemma barycentric_sum (e : Fin n → V) (z : Fin n → ℝ) :
    ∑ j, barycentric e z j = ∑ i, z i := by
  simp [barycentric,Finset.sum_comm]

lemma barycentric_mem (e : Fin n → V)
    (z : {weights : Fin n → ℝ // (∀ index, 0 ≤ weights index) ∧ ∑ index, weights index = 1}) :
    barycentric e z ∈ simplex (Finset.univ.image e) := by
  refine ⟨fun j => Finset.sum_nonneg (fun i hi => ?_),?_,?_⟩
  · split_ifs <;> first | exact z.property.1 i | exact le_refl 0
  · exact (barycentric_sum e z).trans z.property.2
  · exact fun j hj => barycentric_off z.val hj

lemma barycentric_read {e : Fin n → V} (he : Function.Injective e)
    (x : simplex (Finset.univ.image e)) :
    barycentric e (fun i => x.val (e i)) = x.val := by
  funext j
  by_cases hj : j ∈ Finset.univ.image e
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact barycentric_at he _ i
  · rw [barycentric_off _ hj,x.property.2.2 j hj]

/-- Canonical homeomorphism to a closed simplex with distinct vertices `e`. -/
def simplexCoordinates {e : Fin n → V} (he : Function.Injective e) :
    {weights : Fin n → ℝ // (∀ index, 0 ≤ weights index) ∧ ∑ index, weights index = 1} ≃ₜ
      simplex (Finset.univ.image e) where
  toFun z := ⟨barycentric e z,barycentric_mem e z⟩
  invFun x := ⟨fun i => x.val (e i),fun i => x.property.1 (e i),by
    rw [←barycentric_sum e (fun i => x.val (e i)),barycentric_read he x]
    exact x.property.2.1⟩
  left_inv z := by apply Subtype.ext; funext i; exact barycentric_at he z i
  right_inv x := Subtype.ext (barycentric_read he x)
  continuous_toFun := ((barycentric_continuous e).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => (continuous_apply (e i)).comp continuous_subtype_val

variable (K : AbstractSimplicialComplex V)
/-- The closed simplex in the carrier and its ambient barycentric subtype
carry exactly the same topology. -/
def closedSimplexHomeomorph {s : Finset V} (hs : s ∈ K.faces) :
    simplex s ≃ₜ {x : Carrier K // x.val ∈ simplex s} where
  toFun x := ⟨⟨x.val,simplex_subset_carrier K hs x.property⟩,x.property⟩
  invFun x := ⟨x.val.val,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

end HyperbolicObstruction.FinitePolyhedron
end
end

section

end

end OAI
end
end

-- MODULE OAI.Fused.B0029
section
-- SOURCE OAI.Geometry.HyperbolicGroups.BFSLevels
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
attribute [local instance] Classical.propDecidable
variable {V : Type*}

/-- A median BFS level, with both strict exterior sides at most half.
This applies to any specified vertex subset, not just the full graph. -/
theorem median_level (U : Finset V) (depth : V → ℕ) :
    ∃ m : ℕ, 2*(U.filter (fun v => depth v < m)).card ≤ U.card ∧
      2*(U.filter (fun v => m < depth v)).card ≤ U.card := by
  have hex : ∃ m : ℕ, U.card ≤ 2*(U.filter (fun v => depth v ≤ m)).card := by
    refine ⟨U.sup depth,?_⟩
    have he : U.filter (fun v => depth v ≤ U.sup depth) = U :=
      Finset.filter_eq_self.mpr (fun v hv => Finset.le_sup hv)
    rw [he]; omega
  let m := Nat.find hex
  have hm : U.card ≤ 2*(U.filter (fun v => depth v ≤ m)).card := Nat.find_spec hex
  refine ⟨m,?_,?_⟩
  · by_cases hz : m = 0
    · simp [hz]
    · have hmin := Nat.find_min hex (show m-1 < m by omega)
      have he : U.filter (fun v => depth v ≤ m-1) = U.filter (fun v => depth v < m) := by
        ext v
        simp only [Finset.mem_filter]
        have hmpos : 0 < m := Nat.pos_of_ne_zero hz
        rw [Nat.le_sub_one_iff_lt hmpos]
      rw [he] at hmin
      omega
  · have hh := U.card_filter_add_card_filter_not (fun v => depth v ≤ m)
    simp only [not_le] at hh
    omega

lemma sparse_level_in_interval (U : Finset V) (depth : V → ℤ) (l h : ℤ) (hlh : l ≤ h) :
    ∃ t ∈ Finset.Icc l h, (Finset.Icc l h).card * (U.filter (fun v => depth v = t)).card ≤ U.card := by
  classical
  obtain ⟨t,ht,hmin⟩ := Finset.exists_min_image (Finset.Icc l h)
    (fun t => (U.filter (fun v => depth v = t)).card) ⟨l,Finset.mem_Icc.mpr ⟨le_rfl,hlh⟩⟩
  refine ⟨t,ht,?_⟩
  calc
    _ = ∑ s ∈ Finset.Icc l h, (U.filter (fun v => depth v = t)).card := by simp
    _ ≤ ∑ s ∈ Finset.Icc l h, (U.filter (fun v => depth v = s)).card :=
      Finset.sum_le_sum (fun s hs => hmin s hs)
    _ = (U.filter (fun v => depth v ∈ Finset.Icc l h)).card :=
      Finset.sum_card_fiberwise_eq_card_filter U _ depth
    _ ≤ U.card := Finset.card_filter_le _ _

/-- Two sparse integer levels bracketing an arbitrary median. Negative
levels are permitted (their fibers are empty for graph distances), avoiding
an endpoint exception at the root. -/
theorem two_sparse_levels (U : Finset V) (depth : V → ℤ) (m : ℤ) (a : ℕ) :
    ∃ L H : ℤ, L ≤ m ∧ m ≤ H ∧ H-L ≤ 2*a ∧
      (a+1)*(U.filter (fun v => depth v = L)).card ≤ U.card ∧
      (a+1)*(U.filter (fun v => depth v = H)).card ≤ U.card := by
  have ha : (0 : ℤ) ≤ a := by positivity
  obtain ⟨L,hL,hLc⟩ := sparse_level_in_interval U depth (m-a) m (by omega)
  obtain ⟨H,hH,hHc⟩ := sparse_level_in_interval U depth m (m+a) (by omega)
  have hcardL : (Finset.Icc (m-(a : ℤ)) m).card = a+1 := by rw [Int.card_Icc]; omega
  have hcardH : (Finset.Icc m (m+(a : ℤ))).card = a+1 := by rw [Int.card_Icc]; omega
  rw [hcardL] at hLc
  rw [hcardH] at hHc
  have hLd := Finset.mem_Icc.mp hL
  have hHd := Finset.mem_Icc.mp hH
  exact ⟨L,H,hLd.2,hHd.1,by omega,hLc,hHc⟩

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.BFSTree
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open SimpleGraph
attribute [local instance] Classical.propDecidable
variable {V : Type*}

lemma exists_distance_parent (G : SimpleGraph V) (hG : G.Connected)
    (root v : V) (hv : v ≠ root) :
    ∃ w, G.Adj v w ∧ G.dist root w + 1 = G.dist root v := by
  obtain ⟨p,hp⟩ := hG.exists_walk_length_eq_dist v root
  cases p with
  | nil => exact (hv rfl).elim
  | @cons v w root h p =>
    refine ⟨w,h,?_⟩
    have hh := dist_le p
    have hd := h.diff_dist_adj (u := root)
    rw [G.dist_comm (u := w) (v := root)] at hh
    rw [G.dist_comm (u := v) (v := root)] at hp
    simp only [Walk.length_cons] at hp
    omega

variable [Fintype V]

/-- A literal shortest-path spanning tree of a finite connected graph.
Root distances are preserved exactly, not merely bounded by the number of
vertices. This is the radius-control input for the planar separator. -/
theorem exists_bfs_tree (G : SimpleGraph V) (hG : G.Connected) (root : V) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ ∀ v, T.dist root v = G.dist root v := by
  classical
  have : Nonempty V := ⟨root⟩
  let parent : V → V := fun v => if h : v = root then root else
    (exists_distance_parent G hG root v h).choose
  have hp : ∀ v, v ≠ root → G.Adj v (parent v) ∧
      G.dist root (parent v)+1 = G.dist root v := by
    intro v hv
    dsimp only [parent]
    rw [dite_eq_right hv]
    exact (exists_distance_parent G hG root v hv).choose_spec
  let T : SimpleGraph V := {
    Adj := fun v w => (v ≠ root ∧ parent v = w) ∨ (w ≠ root ∧ parent w = v)
    symm := ⟨by intro v w h; exact h.elim Or.inr Or.inl⟩
    loopless := ⟨by
      intro v h
      rcases h with ⟨hv,he⟩ | ⟨hv,he⟩ <;>
        exact (hp v hv).1.ne he.symm⟩ }
  have hle : T ≤ G := by
    intro v w h
    rcases h with ⟨hv,rfl⟩ | ⟨hw,rfl⟩
    · exact (hp v hv).1
    · exact (hp w hw).1.symm
  have hpaths : ∀ v, ∃ p : T.Walk v root, p.length = G.dist root v := by
    intro v
    generalize hn : G.dist root v = n
    induction n using Nat.strong_induction_on generalizing v with
    | ind n ih =>
      by_cases hv : v = root
      · subst v
        exact ⟨.nil,by simpa only [Walk.length_nil,SimpleGraph.dist_self] using hn⟩
      · have hd := (hp v hv).2
        obtain ⟨p,hp'⟩ := ih (G.dist root (parent v)) (by omega) (parent v) rfl
        exact ⟨p.cons (Or.inl ⟨hv,rfl⟩),by simp only [Walk.length_cons,hp']; omega⟩
  have hconn : T.Connected := by
    apply Connected.mk
    intro v w
    exact (show T.Reachable v root from ⟨(hpaths v).choose⟩).trans
      (show T.Reachable w root from ⟨(hpaths w).choose⟩).symm
  have hcard : Nat.card T.edgeSet + 1 ≤ Nat.card V := by
    let E := (Finset.univ.erase root).image (fun v => s(v,parent v))
    have hsub : T.edgeFinset ⊆ E := by
      intro e he
      induction e using Sym2.inductionOn with
      | hf v w =>
        have hadj : T.Adj v w := by simpa using he
        rcases hadj with ⟨hv,rfl⟩ | ⟨hw,rfl⟩
        · exact Finset.mem_image.mpr ⟨v,Finset.mem_erase.mpr ⟨hv,Finset.mem_univ _⟩,rfl⟩
        · exact Finset.mem_image.mpr ⟨w,Finset.mem_erase.mpr ⟨hw,Finset.mem_univ _⟩,Sym2.eq_swap⟩
    have hh := (Finset.card_le_card hsub).trans (Finset.card_image_le (s := Finset.univ.erase root)
      (f := fun v => s(v,parent v)))
    have he : (Finset.univ.erase root).card + 1 = Fintype.card V := by
      have hh : 0 < Fintype.card V := Fintype.card_pos
      simp only [Finset.card_erase_of_mem (Finset.mem_univ root),Finset.card_univ]
      omega
    rw [edgeFinset_card] at hh
    simp only [Nat.card_eq_fintype_card]
    omega
  have hT : T.IsTree := by
    apply isTree_iff_connected_and_card.mpr
    exact ⟨hconn,Nat.le_antisymm hcard hconn.card_vert_le_card_edgeSet_add_one⟩
  refine ⟨T,hle,hT,?_⟩
  intro v
  apply le_antisymm
  · obtain ⟨p,hp'⟩ := hpaths v
    simpa only [T.dist_comm (u := v) (v := root),hp'] using dist_le p
  · exact (hconn root v).dist_anti hle

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.ConnectedLevels
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open SimpleGraph
variable {V C : Type*}

lemma preconnected_color_constant (G : SimpleGraph V) (U : Set V)
    (hc : (G.induce U).Preconnected) (color : V → C)
    (hcolor : ∀ v ∈ U, ∀ w ∈ U, G.Adj v w → color v = color w) :
    ∀ v ∈ U, ∀ w ∈ U, color v = color w := by
  have hp : ∀ {v w : U}, (G.induce U).Walk v w → color v.val = color w.val := by
    intro v w p
    induction p with
    | nil => rfl
    | @cons v w u h p ih => exact (hcolor _ v.property _ w.property h).trans ih
  intro v hv w hw
  obtain ⟨p⟩ := hc ⟨v,hv⟩ ⟨w,hw⟩
  exact hp p

/-- A connected set avoiding an integer level cannot pass from below to
above it when adjacent depths differ by at most one. Isolated/empty
induced graphs are covered by Preconnected, with no global connectedness
or positivity assumption. -/
theorem connected_avoids_level (G : SimpleGraph V) (depth : V → ℤ)
    (hd : ∀ v w, G.Adj v w → depth v ≤ depth w+1 ∧ depth w ≤ depth v+1)
    (U : Set V) (hc : (G.induce U).Preconnected) (z : ℤ)
    (hz : ∀ v ∈ U, depth v ≠ z) :
    ∀ v ∈ U, ∀ w ∈ U, (depth v < z ↔ depth w < z) := by
  have hh := preconnected_color_constant G U hc (fun v => depth v < z) (by
    intro v hv w hw hadj
    apply propext
    have hvz := hz v hv
    have hwz := hz w hw
    have hdist := hd v w hadj
    omega)
  intro v hv w hw
  exact Iff.of_eq (hh v hv w hw)

lemma graph_dist_int_adj (G : SimpleGraph V) (r : V) :
    ∀ v w, G.Adj v w → (G.dist r v : ℤ) ≤ (G.dist r w : ℤ)+1 ∧
      (G.dist r w : ℤ) ≤ (G.dist r v : ℤ)+1 := by
  intro v w h
  have hh := h.diff_dist_adj (u := r)
  omega

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.AnnularSeparator
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open SimpleGraph
attribute [local instance] Classical.propDecidable
variable {V : Type*} [DecidableEq V]

/-- Truncate a root-path separator between two sparse BFS levels.  No
contraction, new embedding, or connectedness of the specified set is needed. -/
theorem annular_separator (G : SimpleGraph V) (U B : Finset V) (depth : V → ℤ)
    (hd : ∀ v w, G.Adj v w → depth v ≤ depth w+1 ∧ depth w ≤ depth v+1)
    (m L H : ℤ) (hLm : L ≤ m) (hmH : m ≤ H)
    (hbelow : 2*(U.filter (fun v => depth v < m)).card ≤ U.card)
    (habove : 2*(U.filter (fun v => m < depth v)).card ≤ U.card)
    (hB : ∀ W : Finset V, W ⊆ U → Disjoint W B →
      (G.induce (W : Set V)).Preconnected → 2*W.card ≤ U.card) :
    ∃ S : Finset V, S ⊆ U ∧
      S.card ≤ (U.filter (fun v => depth v = L)).card +
        (U.filter (fun v => depth v = H)).card +
        (B.filter (fun v => L ≤ depth v ∧ depth v ≤ H)).card ∧
      ∀ W : Finset V, W ⊆ U → Disjoint W S →
        (G.induce (W : Set V)).Preconnected → 2*W.card ≤ U.card := by
  classical
  let A := U.filter (fun v => depth v = L)
  let C := U.filter (fun v => depth v = H)
  let I := B.filter (fun v => L ≤ depth v ∧ depth v ≤ H)
  let S := (A ∪ C) ∪ (U ∩ I)
  have hSU : S ⊆ U := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · rcases Finset.mem_union.mp hv with hv | hv
      · exact (Finset.mem_filter.mp hv).1
      · exact (Finset.mem_filter.mp hv).1
    · exact (Finset.mem_inter.mp hv).1
  refine ⟨S,hSU,?_,?_⟩
  · calc
      S.card ≤ (A ∪ C).card + (U ∩ I).card := Finset.card_union_le _ _
      _ ≤ A.card+C.card+I.card := Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_le_card Finset.inter_subset_right)
  · intro W hWU hWS hc
    have hWL : ∀ v ∈ (W : Set V), depth v ≠ L := by
      intro v hv he
      apply Finset.disjoint_left.mp hWS hv
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hWU hv,he⟩))
    have hWH : ∀ v ∈ (W : Set V), depth v ≠ H := by
      intro v hv he
      apply Finset.disjoint_left.mp hWS hv
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hWU hv,he⟩))
    have hcl := connected_avoids_level G depth hd (W : Set V) hc L hWL
    have hch := connected_avoids_level G depth hd (W : Set V) hc H hWH
    by_cases he : W.Nonempty
    · obtain ⟨v,hv⟩ := he
      by_cases hvl : depth v < L
      · have hsub : W ⊆ U.filter (fun w => depth w < m) := by
          intro w hw
          have hwl := (hcl v hv w hw).mp hvl
          exact Finset.mem_filter.mpr ⟨hWU hw,lt_of_lt_of_le hwl hLm⟩
        exact (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)).trans hbelow
      · by_cases hvh : H < depth v
        · have hsub : W ⊆ U.filter (fun w => m < depth w) := by
            intro w hw
            have hwne := hWH w hw
            have hiff := hch v hv w hw
            exact Finset.mem_filter.mpr ⟨hWU hw,by omega⟩
          exact (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)).trans habove
        · apply hB W hWU _ hc
          apply Finset.disjoint_left.mpr
          intro w hw hwB
          have hwL := hWL w hw
          have hwH := hWH w hw
          have hvL := hWL v hv
          have hvH := hWH v hv
          have hliff := hcl v hv w hw
          have hhiff := hch v hv w hw
          have hband : L ≤ depth w ∧ depth w ≤ H := by omega
          apply Finset.disjoint_left.mp hWS hw
          exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hWU hw,
            Finset.mem_filter.mpr ⟨hwB,hband⟩⟩)
    · rw [Finset.not_nonempty_iff_eq_empty.mp he]
      simp

/-- Uniform sqrt-cardinality bound from one balanced root-path hull; the
hull may be arbitrarily large, provided each integer depth strip has k
vertices per level. -/
theorem sqrt_separator_of_banded_hull (G : SimpleGraph V) (U B : Finset V)
    (depth : V → ℕ) (k : ℕ)
    (hd : ∀ v w, G.Adj v w → (depth v : ℤ) ≤ (depth w : ℤ)+1 ∧
      (depth w : ℤ) ≤ (depth v : ℤ)+1)
    (hband : ∀ L H : ℤ, (B.filter (fun v => L ≤ (depth v : ℤ) ∧ (depth v : ℤ) ≤ H)).card ≤
      k*(H-L+1).toNat)
    (hB : ∀ W : Finset V, W ⊆ U → Disjoint W B →
      (G.induce (W : Set V)).Preconnected → 2*W.card ≤ U.card) :
    ∃ S : Finset V, S ⊆ U ∧ S.card ≤ (3*k+2)*Nat.sqrt U.card ∧
      ∀ W : Finset V, W ⊆ U → Disjoint W S →
        (G.induce (W : Set V)).Preconnected → 2*W.card ≤ U.card := by
  classical
  by_cases hU : U = ∅
  · subst U
    refine ⟨∅,Finset.Subset.refl _,by simp,?_⟩
    intro W hW _ _
    have : W = ∅ := Finset.subset_empty.mp hW
    simp [this]
  let a := Nat.sqrt U.card
  obtain ⟨m,hml,hmh⟩ := median_level U depth
  obtain ⟨L,H,hLm,hmH,hwidth,hLc,hHc⟩ := two_sparse_levels U (fun v => (depth v : ℤ)) m a
  have hml' : 2*(U.filter (fun v => (depth v : ℤ) < (m : ℤ))).card ≤ U.card := by
    simpa only [Nat.cast_lt] using hml
  have hmh' : 2*(U.filter (fun v => (m : ℤ) < (depth v : ℤ))).card ≤ U.card := by
    simpa only [Nat.cast_lt] using hmh
  obtain ⟨S,hSU,hSc,hsep⟩ := annular_separator G U B (fun v => (depth v : ℤ)) hd m L H hLm hmH hml' hmh' hB
  refine ⟨S,hSU,?_,hsep⟩
  have hroot : U.card < (a+1)*(a+1) := Nat.lt_succ_sqrt U.card
  have hLsmall : (U.filter (fun v => (depth v : ℤ) = L)).card ≤ a := by nlinarith
  have hHsmall : (U.filter (fun v => (depth v : ℤ) = H)).card ≤ a := by nlinarith
  have ha : 1 ≤ a := Nat.sqrt_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hU))
  have hwidth' : (H-L+1).toNat ≤ 2*a+1 := by omega
  have hh := (hband L H).trans (Nat.mul_le_mul_left k hwidth')
  nlinarith

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.SeparatorComponents
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open SimpleGraph
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- At most one original connected component can occupy more than half of
a specified carrier. Thus a uniform separator theorem for the actual
connected components extends with the SAME constant to disconnected graphs. -/
theorem component_separators_union (G : SimpleGraph V) (c : ℕ)
    (hcomp : ∀ C : G.ConnectedComponent, ∀ U : Finset C.supp,
      ∃ S : Finset C.supp, S ⊆ U ∧ S.card ≤ c*Nat.sqrt U.card ∧
        ∀ W : Finset C.supp, W ⊆ U → Disjoint W S →
          (C.toSimpleGraph.induce (W : Set C.supp)).Preconnected → 2*W.card ≤ U.card)
    (U : Finset V) :
    ∃ S : Finset V, S ⊆ U ∧ S.card ≤ c*Nat.sqrt U.card ∧
      ∀ W : Finset V, W ⊆ U → Disjoint W S →
        (G.induce (W : Set V)).Preconnected → 2*W.card ≤ U.card := by
  classical
  have hcolor (W : Finset V) (hc : (G.induce (W : Set V)).Preconnected) :
      ∀ v ∈ W, ∀ w ∈ W, G.connectedComponentMk v = G.connectedComponentMk w :=
    preconnected_color_constant G (W : Set V) hc G.connectedComponentMk
      (fun _ _ _ _ hadj => ConnectedComponent.sound hadj.reachable)
  by_cases hbig : ∃ C : G.ConnectedComponent, U.card < 2*(U.filter (fun v => G.connectedComponentMk v = C)).card
  · obtain ⟨C,hbig⟩ := hbig
    let UC : Finset C.supp := Finset.univ.filter (fun v => v.val ∈ U)
    have hUCimage : UC.image Subtype.val = U.filter (fun v => G.connectedComponentMk v = C) := by
      ext v
      simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,UC]
      constructor
      · rintro ⟨w,hw,rfl⟩
        exact ⟨hw,w.property⟩
      · intro hv
        exact ⟨⟨v,hv.2⟩,hv.1,rfl⟩
    have hUCcard : UC.card = (U.filter (fun v => G.connectedComponentMk v = C)).card := by
      rw [← hUCimage,Finset.card_image_of_injective _ Subtype.val_injective]
    have hUCle : UC.card ≤ U.card := hUCcard.trans_le (Finset.card_filter_le _ _)
    obtain ⟨SC,hSCU,hSCcard,hSCsep⟩ := hcomp C UC
    let S := SC.image Subtype.val
    have hSU : S ⊆ U := by
      intro v hv
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp (hSCU hw)).2
    refine ⟨S,hSU,?_,?_⟩
    · rw [Finset.card_image_of_injective _ Subtype.val_injective]
      exact hSCcard.trans (Nat.mul_le_mul_left c (Nat.sqrt_le_sqrt hUCle))
    · intro W hWU hWS hc
      by_cases hmeet : ∃ v ∈ W, G.connectedComponentMk v = C
      · obtain ⟨v,hv,hvC⟩ := hmeet
        have hall : ∀ w ∈ W, w ∈ C.supp := by
          intro w hw
          exact (hcolor W hc w hw v hv).trans hvC
        let WC : Finset C.supp := Finset.univ.filter (fun w => w.val ∈ W)
        have hWCimage : WC.image Subtype.val = W := by
          ext w
          simp only [Finset.mem_image,WC,Finset.mem_filter,Finset.mem_univ,true_and]
          constructor
          · rintro ⟨z,hz,rfl⟩; exact hz
          · intro hw; exact ⟨⟨w,hall w hw⟩,hw,rfl⟩
        have hWCcard : WC.card = W.card := by
          rw [← hWCimage,Finset.card_image_of_injective _ Subtype.val_injective]
        have hWCU : WC ⊆ UC := by
          intro w hw
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hWU (Finset.mem_filter.mp hw).2⟩
        have hWCdisj : Disjoint WC SC := by
          apply Finset.disjoint_left.mpr
          intro w hw hwS
          exact Finset.disjoint_left.mp hWS (Finset.mem_filter.mp hw).2
            (Finset.mem_image.mpr ⟨w,hwS,rfl⟩)
        have hWCconn : (C.toSimpleGraph.induce (WC : Set C.supp)).Preconnected := by
          let g : G.induce (W : Set V) →g C.toSimpleGraph.induce (WC : Set C.supp) := {
            toFun := fun w => ⟨⟨w.val,hall w.val w.property⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,w.property⟩⟩
            map_rel' := fun h => h }
          apply hc.map g
          intro w
          exact ⟨⟨w.val.val,(Finset.mem_filter.mp w.property).2⟩,Subtype.ext (Subtype.ext rfl)⟩
        have hh := hSCsep WC hWCU hWCdisj hWCconn
        rw [hWCcard] at hh
        exact hh.trans hUCle
      · have hdisj : Disjoint W (U.filter (fun v => G.connectedComponentMk v = C)) := by
          apply Finset.disjoint_left.mpr
          intro v hv hvC
          exact hmeet ⟨v,hv,(Finset.mem_filter.mp hvC).2⟩
        have hsub : W ∪ U.filter (fun v => G.connectedComponentMk v = C) ⊆ U :=
          Finset.union_subset hWU (Finset.filter_subset _ _)
        have hh := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj] at hh
        omega
  · refine ⟨∅,Finset.empty_subset _,by simp,?_⟩
    intro W hWU _ hc
    by_cases he : W.Nonempty
    · obtain ⟨v,hv⟩ := he
      have hsub : W ⊆ U.filter (fun w => G.connectedComponentMk w = G.connectedComponentMk v) := by
        intro w hw
        exact Finset.mem_filter.mpr ⟨hWU hw,hcolor W hc w hw v hv⟩
      have hh := Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)
      have hn := not_lt.mp (fun h => hbig ⟨G.connectedComponentMk v,h⟩)
      exact hh.trans hn
    · rw [Finset.not_nonempty_iff_eq_empty.mp he]
      simp

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.BalancedGrouping
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
attribute [local instance] Classical.propDecidable
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Group blocks of size at most half into two groups of size at most two
thirds. The total may be less than n because removed vertices are absent. -/
theorem balanced_grouping (w : I → ℕ) (n : ℕ) (htotal : ∑ i, w i ≤ n)
    (hblock : ∀ i, 2*w i ≤ n) :
    ∃ A : Finset I, 3*(∑ i ∈ A, w i) ≤ 2*n ∧ 3*(∑ i ∈ Aᶜ, w i) ≤ 2*n := by
  classical
  by_cases hsmall : 3*(∑ i, w i) ≤ 2*n
  · exact ⟨∅,by simp,by simpa using hsmall⟩
  by_cases hlarge : ∃ i, n ≤ 3*w i
  · obtain ⟨i,hi⟩ := hlarge
    refine ⟨{i},?_,?_⟩
    · simp only [Finset.sum_singleton]
      have hh := hblock i
      omega
    · have hs := Finset.sum_add_sum_compl ({i} : Finset I) w
      simp only [Finset.sum_singleton] at hs
      omega
  push Not at hlarge
  let P := (Finset.univ : Finset I).powerset.filter (fun A => n ≤ 3*(∑ i ∈ A, w i))
  have hP : P.Nonempty := ⟨Finset.univ,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),by omega⟩⟩
  obtain ⟨A,hAP,hmin⟩ := Finset.exists_min_image P Finset.card hP
  have hAn := (Finset.mem_filter.mp hAP).2
  have hAne : A.Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    simp only [he,Finset.sum_empty,mul_zero] at hAn
    omega
  obtain ⟨a,ha⟩ := hAne
  have hremove : 3*(∑ i ∈ A.erase a, w i) < n := by
    by_contra h
    have hm := hmin (A.erase a) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),by omega⟩)
    have hcard := Finset.card_erase_lt_of_mem ha
    omega
  have hs : w a + ∑ i ∈ A.erase a, w i = ∑ i ∈ A, w i := Finset.add_sum_erase A w ha
  have ha' := hlarge a
  have hcompl := Finset.sum_add_sum_compl A w
  exact ⟨A,by omega,by omega⟩

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PathInSet
section
namespace OAI

/-! Endpoint-preserving restrictions and homotopies inside a simply connected
subspace. Used to turn coordinate-star homotopies into actual path homotopies. -/
noncomputable section

open Set
namespace HyperbolicObstruction.PathInSet
variable {X : Type*} [TopologicalSpace X] {x y : X} (s : Set X)

def restrict (p : Path x y) (hx : x ∈ s) (hy : y ∈ s) (hp : ∀ t, p t ∈ s) :
    Path (⟨x,hx⟩ : s) ⟨y,hy⟩ where
  toFun t := ⟨p t,hp t⟩
  continuous_toFun := p.continuous.subtype_mk _
  source' := Subtype.ext p.source
  target' := Subtype.ext p.target

@[simp] lemma restrict_map (p : Path x y) (hx : x ∈ s) (hy : y ∈ s) (hp : ∀ t, p t ∈ s) :
    (restrict s p hx hy hp).map continuous_subtype_val = p := by ext; rfl

lemma homotopic [SimplyConnectedSpace s] (p q : Path x y)
    (hp : ∀ t, p t ∈ s) (hq : ∀ t, q t ∈ s) : p.Homotopic q := by
  have hx : x ∈ s := p.source ▸ hp 0
  have hy : y ∈ s := p.target ▸ hp 1
  have hh := SimplyConnectedSpace.paths_homotopic
    (restrict s p hx hy hp) (restrict s q hx hy hq)
  simpa using hh.map ⟨Subtype.val,continuous_subtype_val⟩

end HyperbolicObstruction.PathInSet
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PathLocalToGlobal
section
namespace OAI

/-! A finite-partition local-to-global principle for homotopy classes of actual
continuous paths. This will convert open-star control into edge generation. -/
noncomputable section

open Set
open scoped unitInterval
namespace HyperbolicObstruction.PathLocalToGlobal
variable {X : Type*} [TopologicalSpace X]
abbrev Q (x y : X) := Path.Homotopic.Quotient x y
variable (R : ∀ x y : X, Q x y → Prop)

lemma cast {x y x' y' : X} {p : Q x y} (hx : x' = x) (hy : y' = y)
    (h : R x y p) : R x' y' (p.cast hx hy) := by
  subst x'; subst y'; simpa using h

/-- No subdivision or simplicial approximation assumption is made: the
partition is obtained from compactness of the actual unit interval. -/
theorem of_open_cover {ι : Type*} (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (cover : ∀ x, ∃ i, x ∈ U i)
    (hrefl : ∀ x, R x x (.refl x))
    (htrans : ∀ {x y z} {p : Q x y} {q : Q y z}, R x y p → R y z q → R x z (p.trans q))
    (hlocal : ∀ i {x y} (p : Path x y), (∀ t, p t ∈ U i) → R x y (.mk p))
    {x y : X} (p : Path x y) : R x y (.mk p) := by
  obtain ⟨t,ht0,hmono,⟨N,hN⟩,ht⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (fun i => (hU i).preimage p.continuous)
      (show univ ⊆ ⋃ i, p ⁻¹' U i from by
        intro s _
        obtain ⟨i,hi⟩ := cover (p s)
        exact mem_iUnion.mpr ⟨i,hi⟩)
  have hall (n : ℕ) : R (p (t 0)) (p (t n)) (.mk (p.subpath (t 0) (t n))) := by
    induction n with
    | zero => simpa using hrefl (p (t 0))
    | succ n ih =>
      obtain ⟨i,hi⟩ := ht n
      have hs : ∀ s, p.subpath (t n) (t (n+1)) s ∈ U i := by
        intro s
        have hr := mem_range_self (f := p.subpath (t n) (t (n+1))) s
        rw [p.range_subpath_of_le _ _ (hmono (Nat.le_succ n))] at hr
        obtain ⟨r,hr,he⟩ := hr
        exact he ▸ hi hr
      have hh := htrans ih (hlocal i _ hs)
      have he : Path.Homotopic.Quotient.mk ((p.subpath (t 0) (t n)).trans (p.subpath (t n) (t (n+1)))) =
          Path.Homotopic.Quotient.mk (p.subpath (t 0) (t (n+1))) :=
        Path.Homotopic.Quotient.eq.mpr ⟨Path.Homotopy.subpathTransSubpath p _ _ _⟩
      exact he ▸ hh
  have hlast := hall N
  rw [ht0,hN N le_rfl,Path.subpath_zero_one] at hlast
  have hh := cast R p.source.symm p.target.symm hlast
  simpa using hh

end HyperbolicObstruction.PathLocalToGlobal
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PathHomotopyTopology
section
namespace OAI

section


/-! The genuine compact-open path space realizes relative homotopies as paths.
This is the two-dimensional path-space interface used for cellular obstructions. -/
noncomputable section
open scoped Topology unitInterval
namespace HyperbolicObstruction.PathHomotopyTopology
variable {X : Type*} [TopologicalSpace X] {a b : X} {p q : Path a b}

def fromHomotopy (H : p.Homotopy q) : Path p q where
  toFun := H.eval
  continuous_toFun := Path.continuous_uncurry_iff.mp H.continuous
  source' := H.eval_zero
  target' := H.eval_one

def toHomotopy (P : Path p q) : p.Homotopy q where
  toFun tx := P tx.1 tx.2
  continuous_toFun := Path.continuous_uncurry_iff.mpr P.continuous
  map_zero_left x := by simp
  map_one_left x := by simp
  prop' t x hx := by
    rcases hx with hx|hx
    · subst x; simp
    · simp only [Set.mem_singleton_iff] at hx
      subst x; simp

@[simp] lemma fromHomotopy_apply (H : p.Homotopy q) (t s : I) :
    fromHomotopy H t s = H (t,s) := rfl
@[simp] lemma toHomotopy_apply (P : Path p q) (t s : I) :
    toHomotopy P (t,s) = P t s := rfl

/-- No homotopy classes are collapsed by this change of representation. -/
def equiv : (p.Homotopy q) ≃ Path p q where
  toFun := fromHomotopy
  invFun := toHomotopy
  left_inv H := by ext tx; rfl
  right_inv P := by ext t s; rfl

lemma joined_iff_homotopic : Joined p q ↔ p.Homotopic q := by
  exact ⟨fun h => h.somePath |> toHomotopy |> Nonempty.intro,
    fun ⟨H⟩ => ⟨fromHomotopy H⟩⟩

end HyperbolicObstruction.PathHomotopyTopology
end
end

section

end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.SquarePathFilling
section
namespace OAI

section


/-! A literal square with prescribed boundary paths, constructed from a relative
path homotopy by an explicit compact quotient. -/
noncomputable section
open scoped Topology unitInterval
open Topology
namespace HyperbolicObstruction.SquarePathFilling

def low (s : I) : ℝ := max (2 * (s : ℝ) - 1) 0
def high (s : I) : ℝ := min (2 * (s : ℝ)) 1
lemma bounds (s : I) : 0 ≤ low s ∧ low s ≤ high s ∧ high s ≤ 1 := by
  have h0 := s.property.1
  have h1 := s.property.2
  unfold low high
  constructor
  · exact le_max_right _ _
  constructor
  · apply max_le <;> apply le_min <;> linarith
  · exact min_le_right _ _
lemma sum (s : I) : high s + low s = 2 * (s : ℝ) := by
  unfold high low
  by_cases h : (s : ℝ) ≤ 1/2
  · rw [min_eq_left (by linarith),max_eq_right (by linarith)]; ring
  · rw [min_eq_right (by linarith),max_eq_left (by linarith)]; ring
lemma gap_pos {s : I} (h0 : (0 : ℝ) < s) (h1 : (s : ℝ) < 1) : low s < high s := by
  unfold high low
  apply max_lt <;> apply lt_min <;> linarith
lemma low_continuous : Continuous low := by unfold low; fun_prop
lemma high_continuous : Continuous high := by unfold high; fun_prop

/-- Horizontal parameter selects a broken boundary path; vertical parameter
runs from its common source to its common target. -/
def quotient : C(I × I,I × I) where
  toFun ts :=
    (⟨(1 - (ts.1 : ℝ)) * high ts.2 + (ts.1 : ℝ) * low ts.2, by
      have ht0 := ts.1.property.1
      have ht1 := ts.1.property.2
      have hb := bounds ts.2
      constructor <;> nlinarith⟩,
     ⟨(1 - (ts.1 : ℝ)) * low ts.2 + (ts.1 : ℝ) * high ts.2, by
      have ht0 := ts.1.property.1
      have ht1 := ts.1.property.2
      have hb := bounds ts.2
      constructor <;> nlinarith⟩)
  continuous_toFun := by
    apply Continuous.prodMk <;> apply Continuous.subtype_mk
    · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (high_continuous.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).mul (low_continuous.comp continuous_snd))
    · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (low_continuous.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).mul (high_continuous.comp continuous_snd))

lemma quotient_sum (t s : I) :
    ((quotient (t,s)).1 : ℝ) + ((quotient (t,s)).2 : ℝ) = 2 * (s : ℝ) := by
  change (1-(t:ℝ))*high s+(t:ℝ)*low s+((1-(t:ℝ))*low s+(t:ℝ)*high s) = _
  nlinarith [sum s]

lemma quotient_fiber {t s t' s' : I} (h : quotient (t,s) = quotient (t',s')) :
    s = s' ∧ (t = t' ∨ s = 0 ∨ s = 1) := by
  have hsum : 2 * (s : ℝ) = 2 * (s' : ℝ) := by
    rw [←quotient_sum t s,←quotient_sum t' s',h]
  have hs : s = s' := Subtype.ext (by linarith)
  refine ⟨hs,?_⟩
  subst s'
  by_cases h0 : s = 0
  · exact Or.inr (Or.inl h0)
  by_cases h1 : s = 1
  · exact Or.inr (Or.inr h1)
  left
  have h0' : (0 : ℝ) < s := lt_of_le_of_ne s.property.1 (by
    intro he; exact h0 (Subtype.ext he.symm))
  have h1' : (s : ℝ) < 1 := lt_of_le_of_ne s.property.2 (by
    intro he; exact h1 (Subtype.ext he))
  have ht := congrArg (fun z : I × I => (z.2 : ℝ)) h
  change (1-(t:ℝ))*low s+(t:ℝ)*high s =
    (1-(t':ℝ))*low s+(t':ℝ)*high s at ht
  have hg := gap_pos h0' h1'
  apply Subtype.ext
  nlinarith

lemma quotient_surjective : Function.Surjective quotient := by
  rintro ⟨x,y⟩
  let s : I := ⟨((x : ℝ)+(y : ℝ))/2,by constructor <;>
    linarith [x.property.1,x.property.2,y.property.1,y.property.2]⟩
  have slo : low s ≤ (y : ℝ) := by
    dsimp [low,s]
    apply max_le <;> linarith [x.property.2,y.property.1]
  have shi : (y : ℝ) ≤ high s := by
    dsimp [high,s]
    apply le_min <;> linarith [x.property.1,y.property.2]
  by_cases hz : high s = low s
  · refine ⟨(0,s),?_⟩
    have hy : (y : ℝ) = low s := by linarith
    have hx : (x : ℝ) = low s := by
      have hh := sum s
      dsimp [s] at hh
      linarith
    apply Prod.ext <;> apply Subtype.ext <;> dsimp [quotient]
    · norm_num; linarith
    · norm_num; exact hy.symm
  · have hp : 0 < high s - low s := by
      have := (bounds s).2.1
      exact sub_pos.mpr (lt_of_le_of_ne this (Ne.symm hz))
    let t : I := ⟨((y : ℝ) - low s)/(high s - low s),by
      constructor
      · exact div_nonneg (sub_nonneg.mpr slo) hp.le
      · exact (div_le_one hp).mpr (by linarith)⟩
    have he : (t : ℝ) * (high s - low s) = (y : ℝ) - low s := by
      dsimp [t]
      exact div_mul_cancel₀ _ hp.ne'
    refine ⟨(t,s),?_⟩
    apply Prod.ext <;> apply Subtype.ext <;> dsimp [quotient]
    · have hh := sum s
      dsimp [s] at hh
      nlinarith
    · nlinarith

lemma quotient_isQuotientMap : IsQuotientMap quotient :=
  quotient.continuous.isClosedMap.isQuotientMap quotient.continuous quotient_surjective

variable {X : Type*} [TopologicalSpace X] {a b c d : X}
  {p : Path a b} {q : Path a c} {r : Path b d} {s : Path c d}

lemma homotopy_fiber (H : (p.trans r).Homotopy (q.trans s))
    {z z' : I × I} (h : quotient z = quotient z') : H z = H z' := by
  rcases z with ⟨t,v⟩
  rcases z' with ⟨t',v'⟩
  obtain ⟨rfl,hh⟩ := quotient_fiber h
  rcases hh with rfl|rfl|rfl <;> simp

/-- The actual square filling, with no extension assumption. -/
def fill (H : (p.trans r).Homotopy (q.trans s)) : C(I × I,X) where
  toFun z := H (quotient_surjective z).choose
  continuous_toFun := by
    apply quotient_isQuotientMap.continuous_iff.mpr
    have he : (fun z => H (quotient_surjective z).choose) ∘ quotient = H := by
      funext z
      exact homotopy_fiber H (quotient_surjective (quotient z)).choose_spec
    rw [he]
    exact H.continuous

lemma fill_quotient (H : (p.trans r).Homotopy (q.trans s)) (z : I × I) :
    fill H (quotient z) = H z :=
  homotopy_fiber H (quotient_surjective (quotient z)).choose_spec

def half (x : I) : I := ⟨(x:ℝ)/2,by constructor <;>
  linarith [x.property.1,x.property.2]⟩
def upper (x : I) : I := ⟨((x:ℝ)+1)/2,by constructor <;>
  linarith [x.property.1,x.property.2]⟩
lemma low_half (x : I) : low (half x) = 0 := by
  dsimp [low,half]; rw [max_eq_right (by linarith [x.property.2])]
lemma high_half (x : I) : high (half x) = (x:ℝ) := by
  dsimp [high,half]; rw [min_eq_left (by linarith [x.property.2])]; ring
lemma low_upper (x : I) : low (upper x) = (x:ℝ) := by
  dsimp [low,upper]; rw [max_eq_left (by linarith [x.property.1])]; ring
lemma high_upper (x : I) : high (upper x) = 1 := by
  dsimp [high,upper]; rw [min_eq_right (by linarith [x.property.1])]

lemma quotient_bottom (x : I) : quotient (0,half x) = (x,0) := by
  apply Prod.ext <;> apply Subtype.ext <;>
    simp [quotient,low_half,high_half]
lemma quotient_left (x : I) : quotient (1,half x) = (0,x) := by
  apply Prod.ext <;> apply Subtype.ext <;>
    simp [quotient,low_half,high_half]
lemma quotient_right (x : I) : quotient (0,upper x) = (1,x) := by
  apply Prod.ext <;> apply Subtype.ext <;>
    simp [quotient,low_upper,high_upper]
lemma quotient_top (x : I) : quotient (1,upper x) = (x,1) := by
  apply Prod.ext <;> apply Subtype.ext <;>
    simp [quotient,low_upper,high_upper]

lemma trans_half (p : Path a b) (r : Path b d) (x : I) :
    p.trans r (half x) = p x := by
  rw [←Path.extend_apply,Path.extend_trans_of_le_half p r (by
    change (x:ℝ)/2 ≤ 1/2; linarith [x.property.2])]
  have he : 2 * (half x : ℝ) = (x:ℝ) := by dsimp [half]; ring
  rw [he,Path.extend_apply]
lemma trans_upper (p : Path a b) (r : Path b d) (x : I) :
    p.trans r (upper x) = r x := by
  rw [←Path.extend_apply,Path.extend_trans_of_half_le p r (by
    change 1/2 ≤ ((x:ℝ)+1)/2; linarith [x.property.1])]
  have he : 2 * (upper x : ℝ) - 1 = (x:ℝ) := by dsimp [upper]; ring
  rw [he,Path.extend_apply]

@[simp] lemma fill_bottom (H : (p.trans r).Homotopy (q.trans s)) (x : I) :
    fill H (x,0) = p x := by
  rw [←quotient_bottom x,fill_quotient]
  simpa using trans_half p r x
@[simp] lemma fill_left (H : (p.trans r).Homotopy (q.trans s)) (x : I) :
    fill H (0,x) = q x := by
  rw [←quotient_left x,fill_quotient]
  simpa using trans_half q s x
@[simp] lemma fill_right (H : (p.trans r).Homotopy (q.trans s)) (x : I) :
    fill H (1,x) = r x := by
  rw [←quotient_right x,fill_quotient]
  simpa using trans_upper p r x
@[simp] lemma fill_top (H : (p.trans r).Homotopy (q.trans s)) (x : I) :
    fill H (x,1) = s x := by
  rw [←quotient_top x,fill_quotient]
  simpa using trans_upper q s x

end HyperbolicObstruction.SquarePathFilling
end
end

section

end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.EdgeContraction
section
namespace OAI

section


/-! In a genuinely simply connected space, individual graph edges contract
with arbitrary prescribed vertex tracks. -/
noncomputable section
open scoped Topology unitInterval
namespace HyperbolicObstruction.EdgeContraction
variable {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
  {a b z : X} (p : Path a b) (pa : Path a z) (pb : Path b z)

def square : C(I × I,X) := SquarePathFilling.fill
  (SimplyConnectedSpace.paths_homotopic (p.trans pb) (pa.trans (Path.refl z))).some

def contraction : C(I × I,X) := (square p pa pb).comp ⟨Prod.swap,continuous_swap⟩
@[simp] lemma contraction_initial (s : I) : contraction p pa pb (0,s) = p s :=
  SquarePathFilling.fill_bottom _ s
@[simp] lemma contraction_final (s : I) : contraction p pa pb (1,s) = z :=
  SquarePathFilling.fill_top _ s
@[simp] lemma contraction_left (t : I) : contraction p pa pb (t,0) = pa t :=
  SquarePathFilling.fill_left _ t
@[simp] lemma contraction_right (t : I) : contraction p pa pb (t,1) = pb t :=
  SquarePathFilling.fill_right _ t

end HyperbolicObstruction.EdgeContraction
end
end

section

end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.ParameterizedSquareFilling
section
namespace OAI

/-! Boundary-prescribed fillings depend continuously on parameters. This gives
literal square-prism extensions, rather than formal cellular coefficients. -/
noncomputable section

open scoped Topology unitInterval
open Topology
namespace HyperbolicObstruction.SquarePathFilling
variable {X : Type*} [TopologicalSpace X] {a b c d : X}
  {p : Path a b} {q : Path a c} {r : Path b d} {s : Path c d}

lemma quotient_zero (t : I) : quotient (t,0) = (0,0) := by
  apply Prod.ext <;> apply Subtype.ext <;> simp [quotient,low,high]
lemma quotient_one (t : I) : quotient (t,1) = (1,1) := by
  apply Prod.ext <;> apply Subtype.ext <;> norm_num [quotient,low,high]

/-- Recover the relative path homotopy from a genuine square having the
specified four boundary sides. -/
def unfill (f : C(I × I,X))
    (hb : ∀ x, f (x,0) = p x) (hl : ∀ x, f (0,x) = q x)
    (hr : ∀ x, f (1,x) = r x) (ht : ∀ x, f (x,1) = s x) :
    (p.trans r).Homotopy (q.trans s) where
  toContinuousMap := f.comp quotient
  map_zero_left x := by
    by_cases hx : (x:ℝ) ≤ 1/2
    · have hlow : low x = 0 := by unfold low; rw [max_eq_right (by linarith)]
      have hhigh : high x = 2*(x:ℝ) := by unfold high; rw [min_eq_left (by linarith)]
      have he : quotient (0,x) = (⟨2*(x:ℝ),by constructor <;> linarith [x.property.1]⟩,0) := by
        apply Prod.ext <;> apply Subtype.ext <;> simp [quotient,hlow,hhigh]
      change f (quotient (0,x)) = _
      rw [he,hb]
      change _ = p.trans r x
      rw [Path.trans_apply,dite_eq_left hx]
    · have hlow : low x = 2*(x:ℝ)-1 := by unfold low; rw [max_eq_left (by linarith)]
      have hhigh : high x = 1 := by unfold high; rw [min_eq_right (by linarith)]
      have he : quotient (0,x) = (1,⟨2*(x:ℝ)-1,by constructor <;> linarith [x.property.2]⟩) := by
        apply Prod.ext <;> apply Subtype.ext <;> simp [quotient,hlow,hhigh]
      change f (quotient (0,x)) = _
      rw [he,hr]
      change _ = p.trans r x
      rw [Path.trans_apply,dite_eq_right hx]
  map_one_left x := by
    by_cases hx : (x:ℝ) ≤ 1/2
    · have hlow : low x = 0 := by unfold low; rw [max_eq_right (by linarith)]
      have hhigh : high x = 2*(x:ℝ) := by unfold high; rw [min_eq_left (by linarith)]
      have he : quotient (1,x) = (0,⟨2*(x:ℝ),by constructor <;> linarith [x.property.1]⟩) := by
        apply Prod.ext <;> apply Subtype.ext <;> simp [quotient,hlow,hhigh]
      change f (quotient (1,x)) = _
      rw [he,hl]
      change _ = q.trans s x
      rw [Path.trans_apply,dite_eq_left hx]
    · have hlow : low x = 2*(x:ℝ)-1 := by unfold low; rw [max_eq_left (by linarith)]
      have hhigh : high x = 1 := by unfold high; rw [min_eq_right (by linarith)]
      have he : quotient (1,x) = (⟨2*(x:ℝ)-1,by constructor <;> linarith [x.property.2]⟩,1) := by
        apply Prod.ext <;> apply Subtype.ext <;> simp [quotient,hlow,hhigh]
      change f (quotient (1,x)) = _
      rw [he,ht]
      change _ = q.trans s x
      rw [Path.trans_apply,dite_eq_right hx]
  prop' t x hx := by
    rcases hx with rfl|hx
    · change f (quotient (t,0)) = _
      rw [quotient_zero,hb]; simp
    · simp only [Set.mem_singleton_iff] at hx
      subst x
      change f (quotient (t,1)) = _
      rw [quotient_one,hr]; simp

@[simp] lemma fill_unfill (f : C(I × I,X))
    (hb : ∀ x, f (x,0) = p x) (hl : ∀ x, f (0,x) = q x)
    (hr : ∀ x, f (1,x) = r x) (ht : ∀ x, f (x,1) = s x) :
    fill (unfill f hb hl hr ht) = f := by
  ext z
  obtain ⟨z,rfl⟩ := quotient_surjective z
  rw [fill_quotient]; rfl

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] [T2Space T]

/-- The product quotient is an actual compact closed quotient, ensuring
continuous families of fillings without a choice-continuity assumption. -/
def paramQuotient : C(T × (I × I),T × (I × I)) :=
  (ContinuousMap.id T).prodMap quotient
omit [CompactSpace T] [T2Space T] in
lemma paramQuotient_surjective : Function.Surjective (paramQuotient (T := T)) := by
  rintro ⟨t,z⟩
  obtain ⟨w,rfl⟩ := quotient_surjective z
  exact ⟨(t,w),rfl⟩
lemma paramQuotient_isQuotientMap : IsQuotientMap (paramQuotient (T := T)) :=
  paramQuotient.continuous.isClosedMap.isQuotientMap paramQuotient.continuous
    paramQuotient_surjective

variable (b : X)
omit [CompactSpace T] [T2Space T] in
lemma loopFamily_fiber (F : C(T × I,Path b b)) (t : T)
    {z z' : I × I} (h : quotient z = quotient z') : F (t,z.1) z.2 = F (t,z'.1) z'.2 := by
  rcases z with ⟨v,s⟩
  rcases z' with ⟨v',s'⟩
  obtain ⟨rfl,hh⟩ := quotient_fiber h
  rcases hh with rfl|rfl|rfl <;> simp

/-- A family of loop-space paths determines a family of actual square maps. -/
def paramFill (F : C(T × I,Path b b)) : C(T × (I × I),X) where
  toFun tz := F (tz.1,(quotient_surjective tz.2).choose.1)
    (quotient_surjective tz.2).choose.2
  continuous_toFun := by
    apply paramQuotient_isQuotientMap.continuous_iff.mpr
    have he : (fun tz : T × (I × I) => F (tz.1,(quotient_surjective tz.2).choose.1)
        (quotient_surjective tz.2).choose.2) ∘ paramQuotient =
        fun tz : T × (I × I) => F (tz.1,tz.2.1) tz.2.2 := by
      funext tz
      exact loopFamily_fiber b F tz.1 (quotient_surjective (quotient tz.2)).choose_spec
    rw [he]
    exact Path.continuous_uncurry_iff.mpr (F.continuous.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
      |>.comp (continuous_id.prodMk (continuous_snd.comp continuous_snd))

lemma paramFill_quotient (F : C(T × I,Path b b)) (t : T) (z : I × I) :
    paramFill b F (t,quotient z) = F (t,z.1) z.2 := by
  exact loopFamily_fiber b F t (quotient_surjective (quotient z)).choose_spec

end HyperbolicObstruction.SquarePathFilling
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.CubicalHomotopyExtension
section
namespace OAI

section


/-! Explicit prism retraction proving the cubical homotopy extension geometry.
All maps use the actual interval and product/subspace topologies. -/
noncomputable section
open scoped Topology unitInterval
namespace HyperbolicObstruction.CubicalHomotopyExtension
attribute [local instance] Classical.propDecidable
variable {N : Type*} [Fintype N]

def radius (x : N → I) : ℝ := 2 * ‖fun i => (x i : ℝ) - 1 / 2‖

lemma radius_continuous : Continuous (radius (N := N)) := by
  unfold radius
  fun_prop

lemma radius_nonneg (x : N → I) : 0 ≤ radius x := by
  unfold radius; positivity

lemma radius_le_one (x : N → I) : radius x ≤ 1 := by
  have hn : ‖fun i => (x i : ℝ) - 1 / 2‖ ≤ (1 / 2 : ℝ) := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [(x i).property.1,(x i).property.2]
  unfold radius
  linarith

lemma coord_le_radius (x : N → I) (i : N) : |(x i : ℝ) - 1/2| ≤ radius x / 2 := by
  have := norm_le_pi_norm (fun j => (x j : ℝ) - 1/2) i
  simpa [Real.norm_eq_abs,radius] using this

lemma radius_eq_one_iff (x : N → I) : radius x = 1 ↔ x ∈ Cube.boundary N := by
  constructor
  · intro h
    by_contra hx
    have hi : ∀ i, (0 : ℝ) < x i ∧ (x i : ℝ) < 1 := by
      intro i
      have h0 : x i ≠ 0 := fun h0 => hx ⟨i,Or.inl h0⟩
      have h1 : x i ≠ 1 := fun h1 => hx ⟨i,Or.inr h1⟩
      exact ⟨lt_of_le_of_ne (x i).property.1 (fun he => h0 (Subtype.ext he.symm)),
        lt_of_le_of_ne (x i).property.2 (fun he => h1 (Subtype.ext he))⟩
    have hn : ‖fun i => (x i : ℝ) - 1/2‖ < (1/2 : ℝ) := by
      rw [pi_norm_lt_iff (by norm_num)]
      intro i
      rw [Real.norm_eq_abs,abs_lt]
      constructor <;> linarith [(hi i).1,(hi i).2]
    unfold radius at h
    linarith
  · rintro ⟨i,hi|hi⟩
    · have hc := coord_le_radius x i
      rw [hi] at hc
      norm_num at hc
      exact le_antisymm (radius_le_one x) (by linarith)
    · have hc := coord_le_radius x i
      rw [hi] at hc
      norm_num at hc
      exact le_antisymm (radius_le_one x) (by linarith)

def denominator (tx : I × (N → I)) : ℝ := max (1 - (tx.1 : ℝ) / 2) (radius tx.2)

lemma denominator_ge_half (tx : I × (N → I)) : (1/2 : ℝ) ≤ denominator tx := by
  have := le_max_left (1 - (tx.1 : ℝ) / 2) (radius tx.2)
  unfold denominator
  linarith [tx.1.property.2]

lemma denominator_pos (tx : I × (N → I)) : 0 < denominator tx :=
  (by norm_num : (0 : ℝ) < 1/2).trans_le (denominator_ge_half tx)

lemma denominator_le_one (tx : I × (N → I)) : denominator tx ≤ 1 := by
  apply max_le
  · linarith [tx.1.property.1]
  · exact radius_le_one tx.2

lemma denominator_continuous : Continuous (denominator (N := N)) := by
  unfold denominator
  exact (continuous_const.sub ((continuous_subtype_val.comp continuous_fst).div_const 2)).max
    (radius_continuous.comp continuous_snd)

def retractTime (tx : I × (N → I)) : I :=
  ⟨2 - (2 - (tx.1 : ℝ)) / denominator tx, by
    have hp := denominator_pos tx
    have hl := le_max_left (1 - (tx.1 : ℝ) / 2) (radius tx.2)
    have hu := denominator_le_one tx
    have hdiv0 : (2 - (tx.1 : ℝ)) / denominator tx ≤ 2 :=
      (div_le_iff₀ hp).mpr (by dsimp [denominator]; linarith)
    have hdiv1 : 1 ≤ (2 - (tx.1 : ℝ)) / denominator tx :=
      (le_div_iff₀ hp).mpr (by linarith [tx.1.property.2])
    constructor <;> linarith⟩

def retractCube (tx : I × (N → I)) : N → I := fun i =>
  ⟨1/2 + ((tx.2 i : ℝ) - 1/2) / denominator tx, by
    have hp := denominator_pos tx
    have hc := coord_le_radius tx.2 i
    have hd : radius tx.2 ≤ denominator tx := le_max_right _ _
    have hi := abs_le.mp hc
    have hdiv0 : -(1/2 : ℝ) ≤ ((tx.2 i : ℝ) - 1/2) / denominator tx :=
      (le_div_iff₀ hp).mpr (by linarith [hi.1])
    have hdiv1 : ((tx.2 i : ℝ) - 1/2) / denominator tx ≤ (1/2 : ℝ) :=
      (div_le_iff₀ hp).mpr (by linarith [hi.2])
    constructor <;> linarith⟩

lemma retractTime_continuous : Continuous (retractTime (N := N)) := by
  apply Continuous.subtype_mk
  exact continuous_const.sub ((continuous_const.sub
    (continuous_subtype_val.comp continuous_fst)).div denominator_continuous
    (fun tx => (denominator_pos tx).ne'))

lemma retractCube_continuous : Continuous (retractCube (N := N)) := by
  apply continuous_pi
  intro i
  apply Continuous.subtype_mk
  exact continuous_const.add (((continuous_subtype_val.comp
    ((continuous_apply i).comp continuous_snd)).sub continuous_const).div denominator_continuous
    (fun tx => (denominator_pos tx).ne'))

lemma radius_retractCube (tx : I × (N → I)) :
    radius (retractCube tx) = radius tx.2 / denominator tx := by
  have he : (fun i => (retractCube tx i : ℝ) - 1/2) =
      (denominator tx)⁻¹ • (fun i => (tx.2 i : ℝ) - 1/2) := by
    funext i
    dsimp [retractCube]
    ring
  rw [radius,he,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (denominator_pos tx))]
  unfold radius
  ring

/-- The bottom of the prism together with all its vertical sides. -/
def bottomSides : Set (I × (N → I)) := {tx | tx.1 = 0 ∨ tx.2 ∈ Cube.boundary N}

lemma retraction_mem (tx : I × (N → I)) : (retractTime tx,retractCube tx) ∈ bottomSides := by
  by_cases h : radius tx.2 ≤ 1 - (tx.1 : ℝ) / 2
  · left
    apply Subtype.ext
    change 2 - (2 - (tx.1 : ℝ)) / denominator tx = 0
    have hd : denominator tx = 1 - (tx.1 : ℝ) / 2 := max_eq_left h
    have hn : denominator tx ≠ 0 := (denominator_pos tx).ne'
    field_simp
    rw [hd]
    ring
  · right
    apply (radius_eq_one_iff _).mp
    rw [radius_retractCube]
    have hd : denominator tx = radius tx.2 := max_eq_right (le_of_not_ge h)
    rw [←hd]
    exact div_self (denominator_pos tx).ne'

/-- Literal continuous retraction of the prism to bottom and sides. -/
def retraction : C(I × (N → I),bottomSides (N := N)) where
  toFun tx := ⟨(retractTime tx,retractCube tx),retraction_mem tx⟩
  continuous_toFun := (retractTime_continuous.prodMk retractCube_continuous).subtype_mk _

lemma denominator_eq_one {tx : I × (N → I)} (h : tx ∈ bottomSides) : denominator tx = 1 := by
  rcases h with h|h
  · unfold denominator
    rw [h]
    simpa using max_eq_left (radius_le_one tx.2)
  · unfold denominator
    rw [(radius_eq_one_iff _).mpr h]
    apply max_eq_right
    linarith [tx.1.property.1]

lemma retraction_fixed {tx : I × (N → I)} (h : tx ∈ bottomSides) : (retraction tx).val = tx := by
  apply Prod.ext
  · apply Subtype.ext
    change 2 - (2 - (tx.1 : ℝ)) / denominator tx = (tx.1 : ℝ)
    rw [denominator_eq_one h]
    ring
  · funext i
    apply Subtype.ext
    change 1/2 + ((tx.2 i : ℝ) - 1/2) / denominator tx = (tx.2 i : ℝ)
    rw [denominator_eq_one h]
    ring

variable {X : Type*} [TopologicalSpace X]

lemma boundary_isClosed : IsClosed (Cube.boundary N) := by
  have he : Cube.boundary N = radius ⁻¹' ({1} : Set ℝ) := by
    ext x
    exact (radius_eq_one_iff x).symm
  rw [he]
  exact isClosed_singleton.preimage radius_continuous

/-- Glue the prescribed initial map and boundary homotopy on the closed
bottom-and-sides subspace. -/
def sideGlueRaw (f : C(N → I,X)) (H : C(I × Cube.boundary N,X))
    (tx : I × (N → I)) : X :=
  if hx : tx.2 ∈ Cube.boundary N then H (tx.1,⟨tx.2,hx⟩) else f tx.2

omit [Fintype N] in
lemma sideGlueRaw_bottom (f : C(N → I,X)) (H : C(I × Cube.boundary N,X))
    (hH : ∀ x : Cube.boundary N, H (0,x) = f x) (x : N → I) :
    sideGlueRaw f H (0,x) = f x := by
  classical
  unfold sideGlueRaw
  split_ifs with hx
  · exact hH ⟨x,hx⟩
  · rfl

omit [Fintype N] in
lemma sideGlueRaw_side (f : C(N → I,X)) (H : C(I × Cube.boundary N,X))
    (t : I) (x : Cube.boundary N) : sideGlueRaw f H (t,x) = H (t,x) := by
  classical
  simp [sideGlueRaw,x.property]

lemma sideGlueRaw_continuousOn (f : C(N → I,X)) (H : C(I × Cube.boundary N,X))
    (hH : ∀ x : Cube.boundary N, H (0,x) = f x) :
    ContinuousOn (sideGlueRaw f H) (bottomSides (N := N)) := by
  classical
  have hb : ContinuousOn (sideGlueRaw f H) {tx | tx.1 = (0 : I)} := by
    apply (f.continuous.comp continuous_snd).continuousOn.congr
    intro tx htx
    rcases tx with ⟨t,x⟩
    change t = 0 at htx
    subst t
    exact sideGlueRaw_bottom f H hH x
  have hs : ContinuousOn (sideGlueRaw f H) {tx | tx.2 ∈ Cube.boundary N} := by
    rw [continuousOn_iff_continuous_domRestrict]
    let g : {tx : I × (N → I) | tx.2 ∈ Cube.boundary N} → I × Cube.boundary N :=
      fun tx => (tx.val.1,⟨tx.val.2,tx.property⟩)
    have hg : Continuous g :=
      (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    apply (H.continuous.comp hg).congr
    intro tx
    exact (sideGlueRaw_side f H tx.val.1 ⟨tx.val.2,tx.property⟩).symm
  exact hb.union_of_isClosed hs
    (isClosed_singleton.preimage continuous_fst)
    (boundary_isClosed.preimage continuous_snd)

def sideGlue (f : C(N → I,X)) (H : C(I × Cube.boundary N,X))
    (hH : ∀ x : Cube.boundary N, H (0,x) = f x) : C(bottomSides (N := N),X) :=
  ⟨(bottomSides (N := N)).domRestrict (sideGlueRaw f H),
    continuousOn_iff_continuous_domRestrict.mp (sideGlueRaw_continuousOn f H hH)⟩

/-- Genuine cubical homotopy extension, constructed by the explicit prism
retraction. No extension or cellular-approximation premise is used. -/
def extend (f : C(N → I,X)) (H : C(I × Cube.boundary N,X))
    (hH : ∀ x : Cube.boundary N, H (0,x) = f x) : C(I × (N → I),X) :=
  (sideGlue f H hH).comp retraction

lemma extend_bottom (f : C(N → I,X)) (H : C(I × Cube.boundary N,X))
    (hH : ∀ x : Cube.boundary N, H (0,x) = f x) (x : N → I) :
    extend f H hH (0,x) = f x := by
  change sideGlueRaw f H (retraction (0,x)).val = f x
  rw [retraction_fixed (Or.inl rfl)]
  exact sideGlueRaw_bottom f H hH x

lemma extend_side (f : C(N → I,X)) (H : C(I × Cube.boundary N,X))
    (hH : ∀ x : Cube.boundary N, H (0,x) = f x) (t : I) (x : Cube.boundary N) :
    extend f H hH (t,x) = H (t,x) := by
  change sideGlueRaw f H (retraction (t,x)).val = H (t,x)
  rw [retraction_fixed (Or.inr x.property)]
  exact sideGlueRaw_side f H t x

end HyperbolicObstruction.CubicalHomotopyExtension
end
end

section

end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.HSpaceFundamental
section
namespace OAI

/-! The actual fundamental group of an H-space is abelian. The proof uses the
relative unit homotopies, not an assumed pi-2 comparison theorem. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.HSpaceFundamental
open Path.Homotopic
variable {X : Type*} [TopologicalSpace X] [HSpace X]
local notation "e" => (HSpace.e : X)
local notation "m" => (HSpace.hmul : C(X × X,X))

def combine (p q : FundamentalGroup X e) : FundamentalGroup X e :=
  FundamentalGroup.fromPath
    (((Path.Homotopic.prod p.toPath q.toPath).map m).cast HSpace.hmul_e_e.symm HSpace.hmul_e_e.symm)

def combinePath (p q : Path e e) : Path e e :=
  ((p.prod q).map (HSpace.hmul : C(X × X,X)).continuous).cast HSpace.hmul_e_e.symm HSpace.hmul_e_e.symm
lemma combine_mk (p q : Path e e) :
    combine (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (combinePath p q)) := rfl

lemma combine_refl_right (p : Path e e) :
    (combinePath p (Path.refl e)).Homotopic p := by
  refine ⟨{ toFun := fun tx => HSpace.hmulE (tx.1,p tx.2)
            continuous_toFun := by fun_prop
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro t
    exact HSpace.hmulE.map_zero_left (p t)
  · intro t
    exact HSpace.hmulE.map_one_left (p t)
  · intro t s hs
    rcases hs with hs|hs
    · subst s
      exact ((congrArg (fun x => HSpace.hmulE (t, x)) p.source).trans
        ((HSpace.hmulE.prop t e (Set.mem_singleton e)).trans HSpace.hmul_e_e)).trans
        (combinePath p (Path.refl e)).source.symm
    · simp only [Set.mem_singleton_iff] at hs
      subst s
      exact ((congrArg (fun x => HSpace.hmulE (t, x)) p.target).trans
        ((HSpace.hmulE.prop t e (Set.mem_singleton e)).trans HSpace.hmul_e_e)).trans
        (combinePath p (Path.refl e)).target.symm

lemma combine_refl_left (p : Path e e) :
    (combinePath (Path.refl e) p).Homotopic p := by
  refine ⟨{ toFun := fun tx => HSpace.eHmul (tx.1,p tx.2)
            continuous_toFun := by fun_prop
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro t
    exact HSpace.eHmul.map_zero_left (p t)
  · intro t
    exact HSpace.eHmul.map_one_left (p t)
  · intro t s hs
    rcases hs with hs|hs
    · subst s
      exact ((congrArg (fun x => HSpace.eHmul (t, x)) p.source).trans
        ((HSpace.eHmul.prop t e (Set.mem_singleton e)).trans HSpace.hmul_e_e)).trans
        (combinePath (Path.refl e) p).source.symm
    · simp only [Set.mem_singleton_iff] at hs
      subst s
      exact ((congrArg (fun x => HSpace.eHmul (t, x)) p.target).trans
        ((HSpace.eHmul.prop t e (Set.mem_singleton e)).trans HSpace.hmul_e_e)).trans
        (combinePath (Path.refl e) p).target.symm

private theorem loop_ind {motive : FundamentalGroup X e → Prop}
    (mk : ∀ t : Path e e, motive (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk t)))
    (p : FundamentalGroup X e) : motive p :=
  Path.Homotopic.Quotient.ind (motive := fun q => motive (FundamentalGroup.fromPath q)) mk p.toPath

lemma combine_one_right (p : FundamentalGroup X e) : combine p 1 = p := by
  induction p using loop_ind with | mk p =>
  apply CategoryTheory.End.ext
  exact Path.Homotopic.Quotient.eq.mpr (combine_refl_right p)
lemma combine_one_left (p : FundamentalGroup X e) : combine 1 p = p := by
  induction p using loop_ind with | mk p =>
  apply CategoryTheory.End.ext
  exact Path.Homotopic.Quotient.eq.mpr (combine_refl_left p)

lemma combine_interchange (a b c d : FundamentalGroup X e) :
    combine (a * b) (c * d) = combine a c * combine b d := by
  induction a using loop_ind with | mk a =>
  induction b using loop_ind with | mk b =>
  induction c using loop_ind with | mk c =>
  induction d using loop_ind with | mk d =>
  apply CategoryTheory.End.ext
  apply congrArg (@Path.Homotopic.Quotient.mk X _ e e)
  ext t
  simp only [Path.cast_coe,Path.map_coe,Function.comp_apply,
    Path.prod_coe,Path.trans_apply]
  split_ifs <;> rfl

/-- The group multiplication is the original fundamental-group multiplication. -/
@[instance_reducible] def commGroup : CommGroup (FundamentalGroup X e) :=
  EckmannHilton.commGroup
    (show EckmannHilton.IsUnital (@combine X _ _) 1 from
      { left_id := combine_one_left, right_id := combine_one_right }) combine_interchange

lemma combine_eq_mul (p q : FundamentalGroup X e) : combine p q = p * q := by
  have hh := combine_interchange p 1 1 q
  simpa only [mul_one,one_mul,combine_one_left,combine_one_right] using hh

end HyperbolicObstruction.HSpaceFundamental
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.HSpacePathObstruction
section
namespace OAI

/-! The cellular obstruction and its exact change under edge corrections. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.HSpacePathObstruction
open Path.Homotopic
variable {Y : Type*} [TopologicalSpace Y] [HSpace Y]
local notation "e" => (HSpace.e : Y)
local notation "Q" => Path.Homotopic.Quotient.mk
local notation "m" => (HSpace.hmul : C(Y × Y,Y))

def pairToUnit {a b : Y} (p : Path a e) (q : Path b e) : Path (m (a,b)) e :=
  ((p.prod q).map (HSpace.hmul : C(Y × Y,Y)).continuous).cast rfl HSpace.hmul_e_e.symm

lemma pairToUnit_trans {a b : Y} (p : Path a e) (q : Path b e)
    (u v : Path e e) :
    pairToUnit (p.trans u) (q.trans v) =
      (pairToUnit p q).trans (HSpaceFundamental.combinePath u v) := by
  ext t
  simp only [pairToUnit,HSpaceFundamental.combinePath,Path.cast_coe,Path.map_coe,
    Function.comp_apply,Path.prod_coe,Path.trans_apply]
  split_ifs <;> rfl

def loopClass (p : Path e e) : FundamentalGroup Y e := FundamentalGroup.fromPath (Q p)

lemma loopClass_combine (u v : Path e e) :
    loopClass (HSpaceFundamental.combinePath u v) = loopClass u * loopClass v :=
  (HSpaceFundamental.combine_mk u v).symm.trans
    (HSpaceFundamental.combine_eq_mul (loopClass u) (loopClass v))

/-- Difference of two paths ending at the same basepoint. -/
def difference {a : Y} (p q : Path a e) : FundamentalGroup Y e :=
  FundamentalGroup.fromPath (Q (p.symm.trans q))

lemma difference_eq_one_iff {a : Y} (p q : Path a e) :
    difference p q = 1 ↔ p.Homotopic q := by
  constructor
  · intro h
    have hh := congrArg (fun z : FundamentalGroup Y e => (Q p).trans z.toPath) h
    change (Q p).trans ((Q p).symm.trans (Q q)) = (Q p).trans (.refl e) at hh
    rw [←Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans,Path.Homotopic.Quotient.trans_refl] at hh
    exact Path.Homotopic.symm (Path.Homotopic.Quotient.eq.mp hh)
  · intro h
    apply CategoryTheory.End.ext
    change (Q p).symm.trans (Q q) = Path.Homotopic.Quotient.refl e
    rw [←Path.Homotopic.Quotient.eq.mpr h,Path.Homotopic.Quotient.symm_trans]

lemma difference_trans {a : Y} (p q : Path a e) (u v : Path e e) :
    difference (p.trans u) (q.trans v) =
      loopClass v * difference p q * (loopClass u)⁻¹ := by
  apply CategoryTheory.End.ext
  change Q ((p.trans u).symm.trans (q.trans v)) =
    (Q u).symm.trans ((Q (p.symm.trans q)).trans (Q v))
  rw [Path.trans_symm]
  simp only [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]

variable {a b c d : Y}
/-- Obstruction for a face joining the products of its opposite pairs. -/
def obstruction (F : Path (m (a,b)) (m (c,d)))
    (pa : Path a e) (pb : Path b e) (pc : Path c e) (pd : Path d e) :
    FundamentalGroup Y e := difference (pairToUnit pa pb) (F.trans (pairToUnit pc pd))

lemma correction (F : Path (m (a,b)) (m (c,d)))
    (pa : Path a e) (pb : Path b e) (pc : Path c e) (pd : Path d e)
    (ua ub uc ud : Path e e) :
    obstruction F (pa.trans ua) (pb.trans ub) (pc.trans uc) (pd.trans ud) =
      (loopClass uc * loopClass ud) * obstruction F pa pb pc pd *
        (loopClass ua * loopClass ub)⁻¹ := by
  unfold obstruction
  rw [pairToUnit_trans,pairToUnit_trans]
  have ha : Q (F.trans ((pairToUnit pc pd).trans (HSpaceFundamental.combinePath uc ud))) =
      Q ((F.trans (pairToUnit pc pd)).trans (HSpaceFundamental.combinePath uc ud)) := by
    simp only [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.trans_assoc]
  change FundamentalGroup.fromPath (x := e) ((Q _).symm.trans (Q _)) = _
  rw [ha]
  change difference ((pairToUnit pa pb).trans (HSpaceFundamental.combinePath ua ub))
      ((F.trans (pairToUnit pc pd)).trans (HSpaceFundamental.combinePath uc ud)) = _
  rw [difference_trans,loopClass_combine,loopClass_combine]

/-- The face extends once the corrected obstruction is killed, with the actual
prescribed boundary paths retained. -/
lemma obstruction_vanishes_iff (F : Path (m (a,b)) (m (c,d)))
    (pa : Path a e) (pb : Path b e) (pc : Path c e) (pd : Path d e) :
    obstruction F pa pb pc pd = 1 ↔
      ((pairToUnit pa pb).trans (Path.refl e)).Homotopic (F.trans (pairToUnit pc pd)) := by
  rw [obstruction,difference_eq_one_iff]
  constructor
  · intro h
    exact (Path.Homotopic.trans_refl _).trans h
  · intro h
    exact (Path.Homotopic.trans_refl _).symm.trans h

end HyperbolicObstruction.HSpacePathObstruction
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.BasedSquareContraction
section
namespace OAI

/-! A vanishing actual pi-2 obstruction constructs a continuous square
contraction with four independently prescribed edge contractions. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.BasedSquareContraction
open HSpacePathObstruction
variable {X : Type*} [TopologicalSpace X] (b : X)
variable {p q r s : Path b b}
variable (f : C(I × I,X))
  (hb : ∀ x, f (x,0) = p x) (hl : ∀ x, f (0,x) = q x)
  (hr : ∀ x, f (1,x) = r x) (ht : ∀ x, f (x,1) = s x)

def facePath : Path (p.trans r) (q.trans s) :=
  PathHomotopyTopology.fromHomotopy (SquarePathFilling.unfill f hb hl hr ht)

variable (hp : Path p (Path.refl b)) (hq : Path q (Path.refl b)) (hr' : Path r (Path.refl b)) (hs : Path s (Path.refl b))

def faceObstruction : FundamentalGroup (Path b b) (Path.refl b) :=
  obstruction (facePath b f hb hl hr ht) hp hr' hq hs

variable (hz : faceObstruction b f hb hl hr ht hp hq hr' hs = 1)

def loopSquare : C(I × I,Path b b) :=
  SquarePathFilling.fill
    ((obstruction_vanishes_iff (facePath b f hb hl hr ht) hp hr' hq hs).mp hz).some

@[simp] lemma loopSquare_bottom (t : I) :
    loopSquare b f hb hl hr ht hp hq hr' hs hz (t,0) = (hp t).trans (hr' t) :=
  SquarePathFilling.fill_bottom _ t
@[simp] lemma loopSquare_top (t : I) :
    loopSquare b f hb hl hr ht hp hq hr' hs hz (t,1) = (hq t).trans (hs t) :=
  SquarePathFilling.fill_top _ t
@[simp] lemma loopSquare_left (t : I) :
    loopSquare b f hb hl hr ht hp hq hr' hs hz (0,t) = facePath b f hb hl hr ht t :=
  SquarePathFilling.fill_left _ t
@[simp] lemma loopSquare_right (t : I) :
    loopSquare b f hb hl hr ht hp hq hr' hs hz (1,t) = Path.refl b :=
  SquarePathFilling.fill_right _ t

/-- Literal face homotopy. Its domain is the actual closed square prism. -/
def contraction : C(I × (I × I),X) :=
  SquarePathFilling.paramFill b (loopSquare b f hb hl hr ht hp hq hr' hs hz)

@[simp] lemma contraction_initial (z : I × I) :
    contraction b f hb hl hr ht hp hq hr' hs hz (0,z) = f z := by
  obtain ⟨z,rfl⟩ := SquarePathFilling.quotient_surjective z
  unfold contraction
  rw [SquarePathFilling.paramFill_quotient,loopSquare_left]
  rfl
@[simp] lemma contraction_final (z : I × I) :
    contraction b f hb hl hr ht hp hq hr' hs hz (1,z) = b := by
  obtain ⟨z,rfl⟩ := SquarePathFilling.quotient_surjective z
  unfold contraction
  rw [SquarePathFilling.paramFill_quotient,loopSquare_right]
  rfl
@[simp] lemma contraction_bottom (t x : I) :
    contraction b f hb hl hr ht hp hq hr' hs hz (t,(x,0)) = hp t x := by
  unfold contraction
  rw [←SquarePathFilling.quotient_bottom x,SquarePathFilling.paramFill_quotient,loopSquare_bottom]
  exact SquarePathFilling.trans_half _ _ x
@[simp] lemma contraction_right (t x : I) :
    contraction b f hb hl hr ht hp hq hr' hs hz (t,(1,x)) = hr' t x := by
  unfold contraction
  rw [←SquarePathFilling.quotient_right x,SquarePathFilling.paramFill_quotient,loopSquare_bottom]
  exact SquarePathFilling.trans_upper _ _ x
@[simp] lemma contraction_left (t x : I) :
    contraction b f hb hl hr ht hp hq hr' hs hz (t,(0,x)) = hq t x := by
  unfold contraction
  rw [←SquarePathFilling.quotient_left x,SquarePathFilling.paramFill_quotient,loopSquare_top]
  exact SquarePathFilling.trans_half _ _ x
@[simp] lemma contraction_top (t x : I) :
    contraction b f hb hl hr ht hp hq hr' hs hz (t,(x,1)) = hs t x := by
  unfold contraction
  rw [←SquarePathFilling.quotient_top x,SquarePathFilling.paramFill_quotient,loopSquare_top]
  exact SquarePathFilling.trans_upper _ _ x

end HyperbolicObstruction.BasedSquareContraction
end

end OAI
end
end

-- MODULE OAI.Fused.B0030
section
-- SOURCE OAI.Geometry.HyperbolicGroups.IntegralCellularBoundary
section
namespace OAI

section


/-!
Integral chains for a polygon incidence system, with all lifted edges independent.
This is the algebraic cellular boundary needed for the source's cycle producer.
It does not identify these chains with a topological homology theory.
-/
noncomputable section
namespace HyperbolicObstruction
namespace IntegralIncidence

variable {E V G C : Type*} [Group G]

/-- Formal dart reversal. Loop edges and parallel indexed edges remain distinct. -/
def reverse (e : E × Bool) : E × Bool := (e.1, !e.2)

@[simp] theorem reverse_reverse (e : E × Bool) : reverse (reverse e) = e := by
  rcases e with ⟨e,b⟩; cases b <;> rfl

variable (start : E × Bool → V) (voltage : E × Bool → G)

def liftedStart (e : G × (E × Bool)) : G × V := (e.1, start e.2)
def liftedReverse (e : G × (E × Bool)) : G × (E × Bool) :=
  (e.1 * voltage e.2, reverse e.2)

variable (hv : ∀ e, voltage (reverse e) = (voltage e)⁻¹)

include hv in
@[simp] theorem liftedReverse_reverse (e : G × (E × Bool)) :
    liftedReverse voltage (liftedReverse voltage e) = e := by
  apply Prod.ext
  · simp [liftedReverse, hv]
  · exact reverse_reverse e.2

/-- Signed contribution of a lifted dart to the free integral edge module.
A negative dart is indexed at the start of its *positive* reverse. -/
def edgeChain (e : G × (E × Bool)) : (G × E) →₀ ℤ :=
  if e.2.2 then Finsupp.single (e.1,e.2.1) 1
  else -Finsupp.single (e.1 * voltage e.2,e.2.1) 1

include hv in
@[simp] theorem edgeChain_reverse (e : G × (E × Bool)) :
    edgeChain voltage (liftedReverse voltage e) = -edgeChain voltage e := by
  rcases e with ⟨g,e,b⟩
  have ht : voltage (e,false) = (voltage (e,true))⁻¹ := hv (e,true)
  cases b <;> simp [edgeChain,liftedReverse,reverse,ht]

/-- The boundary of a positive lifted edge. -/
def edgeBoundary (e : G × E) : (G × V) →₀ ℤ :=
  Finsupp.single (e.1 * voltage (e.2,true),start (e.2,false)) 1 -
    Finsupp.single (e.1,start (e.2,true)) 1

def d₁ : ((G × E) →₀ ℤ) →ₗ[ℤ] ((G × V) →₀ ℤ) :=
  Finsupp.linearCombination ℤ (edgeBoundary start voltage)

include hv in
lemma boundary_edgeChain (e : G × (E × Bool)) :
    d₁ start voltage (edgeChain voltage e) =
      Finsupp.single (liftedStart start (liftedReverse voltage e)) 1 -
        Finsupp.single (liftedStart start e) 1 := by
  rcases e with ⟨g,e,b⟩
  have hf : voltage (e,true) = (voltage (e,false))⁻¹ := hv (e,false)
  cases b <;>
    simp [d₁,edgeChain,edgeBoundary,liftedStart,liftedReverse,reverse,hf]

/-- An indexed polygonal attaching system, before topological realization. -/
structure Polygons (E V C : Type*) where
  start : E × Bool → V
  size : C → ℕ
  positive : ∀ c, 0 < size c
  side : (c : C) → Fin (size c) → E × Bool
  closed : ∀ c i, start (side c (finRotate _ i)) = start (reverse (side c i))

lemma group_prefix_rotate {G : Type*} [Group G] {m : ℕ} (p : Fin m → G)
    (hp : (List.ofFn p).prod = 1) (i : Fin m) :
    ((List.ofFn p).take ((finRotate m i).val)).prod =
      ((List.ofFn p).take i.val).prod * p i := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    have hs := List.prod_take_succ (List.ofFn p) i.val (by simpa only [List.length_ofFn] using i.isLt)
    have he : (List.ofFn p)[i.val] = p i := List.getElem_ofFn (by simpa only [List.length_ofFn] using i.isLt)
    rw [he] at hs
    by_cases hi : i = Fin.last m
    · subst i
      rw [finRotate_apply,Fin.val_add_one,ite_eq_left rfl]
      have hlen : (Fin.last m).val + 1 = (List.ofFn p).length := by simp only [Fin.val_last,List.length_ofFn]
      rw [hlen,List.take_length,hp] at hs
      simpa only [List.take_zero,List.prod_nil] using hs
    · rw [finRotate_apply,Fin.val_add_one,ite_eq_right hi]
      exact hs


end IntegralIncidence
end HyperbolicObstruction
end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.Polygons
section
namespace OAI

section
noncomputable section
namespace HyperbolicObstruction
namespace IntegralIncidence
variable {E V G C : Type*} [Group G]
variable (start : E × Bool → V) (voltage : E × Bool → G)
variable (hv : ∀ e, voltage (reverse e) = (voltage e)⁻¹)

namespace Polygons
variable (B : Polygons E V C)

/-- Basing a lift at the first boundary vertex fixes every corner lift. -/
def offset (c : C) (i : Fin (B.size c)) : G :=
  ((List.ofFn (fun j => voltage (B.side c j))).take i.val).prod

def liftedSide (c : G × C) (i : Fin (B.size c.2)) : G × (E × Bool) :=
  (c.1 * B.offset voltage c.2 i, B.side c.2 i)

def faceBoundary (c : G × C) : (G × E) →₀ ℤ :=
  ∑ i, edgeChain voltage (B.liftedSide voltage c i)

def d₂ : ((G × C) →₀ ℤ) →ₗ[ℤ] ((G × E) →₀ ℤ) :=
  Finsupp.linearCombination ℤ (B.faceBoundary voltage)

variable (hc : ∀ c, (List.ofFn (fun i => voltage (B.side c i))).prod = 1)

include hc in
lemma offset_next (c : C) (i : Fin (B.size c)) :
    B.offset voltage c (finRotate _ i) = B.offset voltage c i * voltage (B.side c i) :=
  group_prefix_rotate _ (hc c) i

include hc in
lemma liftedSide_closed (c : G × C) (i : Fin (B.size c.2)) :
    liftedStart B.start (B.liftedSide voltage c (finRotate _ i)) =
      liftedStart B.start (liftedReverse voltage (B.liftedSide voltage c i)) := by
  apply Prod.ext
  · exact (congrArg (c.1 * ·) (B.offset_next voltage hc c.2 i)).trans
      (mul_assoc _ _ _).symm
  · exact B.closed c.2 i

include hv hc in
lemma boundary_faceBoundary (c : G × C) :
    d₁ B.start voltage (B.faceBoundary voltage c) = 0 := by
  simp only [faceBoundary,map_sum,boundary_edgeChain _ _ hv]
  have he (i : Fin (B.size c.2)) := B.liftedSide_closed voltage hc c i
  simp_rw [← he]
  rw [Finset.sum_sub_distrib]
  have hsum := Equiv.sum_comp (finRotate (B.size c.2))
    (fun i => Finsupp.single (liftedStart B.start (B.liftedSide voltage c i)) (1 : ℤ))
  rw [hsum,sub_self]

include hv hc in
/-- The independently indexed lifted integral incidence is a chain complex. -/
theorem boundary_boundary (z : (G × C) →₀ ℤ) :
    d₁ B.start voltage (B.d₂ voltage z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add,hx,hy]
  | single c a =>
      simp only [d₂,Finsupp.linearCombination_single,map_smul]
      rw [B.boundary_faceBoundary voltage hv hc,smul_zero]

include hv hc in
lemma d₁_comp_d₂ : (d₁ B.start voltage).comp (B.d₂ voltage) = 0 := by
  apply LinearMap.ext
  intro z
  exact B.boundary_boundary voltage hv hc z

end Polygons
end IntegralIncidence
end HyperbolicObstruction
end
end

section

end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.ClosedCoverGluing
section
namespace OAI

section


/-! Literal continuous gluing on locally finite closed covers. This is used for
cell-by-cell homotopies; it does not assume cell extensions exist. -/
noncomputable section
open scoped Topology unitInterval
namespace HyperbolicObstruction.ClosedCoverGluing
variable {J X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  (S : J → Set X) (φ : ∀ j, C(S j,Y))
  (agree : ∀ i j x (hi : x ∈ S i) (hj : x ∈ S j), φ i ⟨x,hi⟩ = φ j ⟨x,hj⟩)
  (cover : ⋃ j, S j = Set.univ) (closed : ∀ j, IsClosed (S j))
  (finite : LocallyFinite S)

/-- Gluing is with the actual source topology, not a replacement quotient. -/
def glue : C(X,Y) where
  toFun := Set.liftCover S (fun j => φ j) agree cover
  continuous_toFun := by
    apply finite.continuous cover closed
    intro j
    rw [continuousOn_iff_continuous_domRestrict]
    have he : (S j).domRestrict (Set.liftCover S (fun j => φ j) agree cover) = φ j := by
      funext x
      exact Set.liftCover_coe x
    rw [he]
    exact (φ j).continuous

@[simp] lemma glue_apply (j : J) (x : S j) :
    glue S φ agree cover closed finite x = φ j x := by
  change Set.liftCover S (fun j => φ j) agree cover x = φ j x
  exact Set.liftCover_coe x

lemma glue_eq (j : J) (x : X) (hx : x ∈ S j) :
    glue S φ agree cover closed finite x = φ j ⟨x,hx⟩ :=
  glue_apply S φ agree cover closed finite j ⟨x,hx⟩

/-- A homotopy prescribed continuously on each closed cell glues once the
literal formulas coincide on intersections. -/
def gluePrism (H : ∀ j, C(I × S j,Y))
    (ha : ∀ i j (t : I) x (hi : x ∈ S i) (hj : x ∈ S j),
      H i (t,⟨x,hi⟩) = H j (t,⟨x,hj⟩)) : C(I × X,Y) := by
  let T : J → Set (I × X) := fun j => Prod.snd ⁻¹' S j
  let ψ : ∀ j, C(T j,Y) := fun j =>
    { toFun tx := H j (tx.val.1,⟨tx.val.2,tx.property⟩)
      continuous_toFun := (H j).continuous.comp
        ((continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _)) }
  have ht : ⋃ j, T j = Set.univ := by
    ext tx
    simpa only [Set.mem_iUnion,Set.mem_preimage,T,Set.mem_univ,iff_true] using
      Set.iUnion_eq_univ_iff.mp cover tx.2
  have hf : LocallyFinite T := finite.preimage_continuous continuous_snd
  exact glue T ψ (fun i j tx hi hj => ha i j tx.1 tx.2 hi hj) ht
    (fun j => (closed j).preimage continuous_snd) hf

lemma gluePrism_apply (H : ∀ j, C(I × S j,Y))
    (ha : ∀ i j (t : I) x (hi : x ∈ S i) (hj : x ∈ S j),
      H i (t,⟨x,hi⟩) = H j (t,⟨x,hj⟩)) (j : J) (t : I) (x : S j) :
    gluePrism S cover closed finite H ha (t,x) = H j (t,x) := by
  dsimp only [gluePrism]
  exact glue_eq _ _ _ _ _ _ j (t,(x : X)) x.property

end HyperbolicObstruction.ClosedCoverGluing
end
end

section

end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.CyclicTriangleBoundary
section
namespace OAI

section


/-! Integral boundary elimination for a collared fan triangulation of a
polygon. Independent lifted polygons may index `C`; there is no finite-cover
or coefficient-identification assumption. This is chain algebra, not a claim
of topological Hurewicz or cellular approximation. -/
noncomputable section
namespace HyperbolicObstruction.CyclicTriangleBoundary
attribute [local instance] Classical.propDecidable
variable {C A : Type*} (size : C → ℕ) (pos : ∀ c, 0 < size c)
abbrev Corner := (c : C) × Fin (size c)
abbrev Triangle := Corner size × Fin 3

def next (q : Corner size) : Corner size := ⟨q.1,finRotate _ q.2⟩
def first (c : C) : Triangle size := (⟨c,⟨0,pos c⟩⟩,0)
lemma first_injective : Function.Injective (first size pos) := by
  intro c d h
  exact congrArg (fun t : Triangle size => t.1.1) h

def collapse (z : Triangle size →₀ ℤ) : C →₀ ℤ :=
  Finsupp.comapDomain (first size pos) z (first_injective size pos).injOn

def expansionColumn (c : C) : Triangle size →₀ ℤ :=
  ∑ i : Fin (size c), ∑ j : Fin 3, Finsupp.single (⟨c,i⟩,j) 1

def expand : (C →₀ ℤ) →ₗ[ℤ] (Triangle size →₀ ℤ) :=
  Finsupp.linearCombination ℤ (expansionColumn size)

lemma expansionColumn_apply (c : C) (q : Corner size) (j : Fin 3) :
    expansionColumn size c (q,j) = if c = q.1 then 1 else 0 := by
  classical
  rcases q with ⟨d,i⟩
  by_cases h : c = d
  · subst d
    simp only [expansionColumn, Finsupp.finsetSum_apply, ite_true]
    change (∑ x : Fin (size c), ∑ k : Fin 3,
      (Finsupp.single ((⟨c,x⟩ : Corner size),k) (1 : ℤ)) (⟨c,i⟩,j)) = 1
    rw [Finset.sum_eq_single i]
    · simp [Finsupp.single_apply]
    · intro k hk hki
      simp [hki]
    · simp
  · simp only [expansionColumn,Finsupp.finsetSum_apply]
    have he (k : Fin (size c)) (l : Fin 3) : ((⟨c,k⟩ : Corner size),l) ≠ (⟨d,i⟩,j) :=
      fun hh => h (congrArg (fun t : Triangle size => t.1.1) hh)
    simp [he,h]

lemma expand_apply (x : C →₀ ℤ) (q : Corner size) (j : Fin 3) :
    expand size x (q,j) = x q.1 := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single c a =>
    simp only [expand,Finsupp.linearCombination_single,Finsupp.smul_apply,
      expansionColumn_apply,smul_eq_mul,Finsupp.single_apply]
    split_ifs <;> simp_all

lemma rotate_invariant_constant {m : ℕ} (hm : 0 < m) {B : Type*}
    (f : Fin m → B) (hf : ∀ i, f (finRotate m i) = f i) (i : Fin m) :
    f i = f ⟨0,hm⟩ := by
  cases m with
  | zero => omega
  | succ m =>
    induction i using Fin.induction with
    | zero => rfl
    | succ i hi =>
      have he : finRotate (m+1) i.castSucc = i.succ := by
        exact finRotate_of_lt i.isLt
      rw [←he,hf,hi]

/-- The three internal edge coordinates force every triangle in a lifted
polygon to have one common coefficient. -/
lemma expand_collapse (z : Triangle size →₀ ℤ)
    (diag : ∀ q, z (q,1) = z (q,0))
    (outer : ∀ q, z (q,2) = z (q,1))
    (radial : ∀ q, z (next size q,2) = z (q,2)) :
    expand size (collapse size pos z) = z := by
  apply Finsupp.ext
  rintro ⟨⟨c,i⟩,j⟩
  rw [expand_apply]
  change z (first size pos c) = z ((⟨c,i⟩ : Corner size),j)
  have hconstant := rotate_invariant_constant (pos c)
    (fun i => z ((⟨c,i⟩ : Corner size),2)) (fun i => radial ⟨c,i⟩) i
  have hj (q : Corner size) (k : Fin 3) : z (q,k) = z (q,2) := by
    fin_cases k
    · exact ((outer q).trans (diag q)).symm
    · exact (outer q).symm
    · rfl
  exact (hj _ 0).trans (hconstant.symm.trans (hj _ j).symm)

variable (edge : Corner size → A →₀ ℤ)

def polygonBoundary (c : C) : A →₀ ℤ := ∑ i, edge ⟨c,i⟩
def polygonD₂ : (C →₀ ℤ) →ₗ[ℤ] (A →₀ ℤ) :=
  Finsupp.linearCombination ℤ (polygonBoundary size edge)
def graphPart : (Triangle size →₀ ℤ) →ₗ[ℤ] (A →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun t => if t.2 = 0 then edge t.1 else 0)

lemma graphPart_expand (x : C →₀ ℤ) :
    graphPart size edge (expand size x) = polygonD₂ size edge x := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single c a =>
    simp [expand,Finsupp.linearCombination_single,expansionColumn,
      graphPart,map_sum,polygonD₂,polygonBoundary]

include pos in
/-- Full independent cycle elimination, not a scalar augmentation test. -/
lemma cycle_zero (hinj : Function.Injective (polygonD₂ size edge))
    (z : Triangle size →₀ ℤ)
    (graph : graphPart size edge z = 0)
    (diag : ∀ q, z (q,1) = z (q,0))
    (outer : ∀ q, z (q,2) = z (q,1))
    (radial : ∀ q, z (next size q,2) = z (q,2)) : z = 0 := by
  have hz := expand_collapse size pos z diag outer radial
  have hx : collapse size pos z = 0 := by
    apply hinj
    rw [map_zero,←graphPart_expand, hz,graph]
  rw [hx,map_zero] at hz
  exact hz.symm

/-- The previous boundary occurrence, within the same independent polygon. -/
def prev (q : Corner size) : Corner size := ⟨q.1,(finRotate _).symm q.2⟩

@[simp] lemma prev_next (q : Corner size) : prev size (next size q) = q := by
  rcases q with ⟨c,i⟩
  exact congrArg (fun j : Fin (size c) => (⟨c,j⟩ : Corner size))
    ((finRotate (size c)).symm_apply_apply i)
@[simp] lemma next_prev (q : Corner size) : next size (prev size q) = q := by
  rcases q with ⟨c,i⟩
  exact congrArg (fun j : Fin (size c) => (⟨c,j⟩ : Corner size))
    ((finRotate (size c)).apply_symm_apply i)

/-- Full oriented boundary in edge coordinates. The internal factors are,
respectively, radial, collar diagonal, outer and apex edges. Their indices
include the entire independent polygon index; no deck augmentation occurs.
The graph factor can itself be an arbitrary lifted-edge module. -/
def fullD₂ : (Triangle size →₀ ℤ) →ₗ[ℤ]
    ((A →₀ ℤ) × (Corner size → ℤ) × (Corner size → ℤ) ×
      (Corner size → ℤ) × (Corner size → ℤ)) where
  toFun z := (graphPart size edge z,
    (fun q => z (q,0) - z (prev size q,1)),
    (fun q => z (q,1) - z (q,0)),
    (fun q => z (q,2) - z (q,1)),
    (fun q => z (q,2) - z (prev size q,2)))
  map_add' z w := by
    ext <;> simp only [map_add,Finsupp.add_apply,Prod.fst_add,Prod.snd_add,Pi.add_apply] <;> ring
  map_smul' a z := by
    simp only [RingHom.id_apply]
    ext <;> simp [mul_sub]

include pos in
/-- Elimination of the actual collared-fan boundary equations. -/
lemma fullD₂_injective (hinj : Function.Injective (polygonD₂ size edge)) :
    Function.Injective (fullD₂ size edge) := by
  apply (LinearMap.ker_eq_bot).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro z hz
  have graph : graphPart size edge z = 0 := congrArg Prod.fst hz
  have diag (q) : z (q,1) = z (q,0) := by
    have h := congrArg (fun x => x.2.2.1 q) hz
    exact sub_eq_zero.mp h
  have outer (q) : z (q,2) = z (q,1) := by
    have h := congrArg (fun x => x.2.2.2.1 q) hz
    exact sub_eq_zero.mp h
  have radial (q) : z (next size q,2) = z (q,2) := by
    have h := congrArg (fun x => x.2.2.2.2 (next size q)) hz
    simpa only [fullD₂,LinearMap.coe_mk,AddHom.coe_mk,Prod.snd_zero,Pi.zero_apply,
      prev_next,sub_eq_zero] using h
  exact cycle_zero size pos edge hinj z graph diag outer radial

end HyperbolicObstruction.CyclicTriangleBoundary
end
end

section

end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.CyclicTriangleCochains
section
namespace OAI

section


/-! Explicit obstruction cochains for every individual collared-fan triangle. -/
noncomputable section
namespace HyperbolicObstruction.CyclicTriangleBoundary
attribute [local instance] Classical.propDecidable
variable {B : Type*} [AddCommGroup B]

def cyclePrimitive {m : ℕ} (f : Fin m → B) (i : Fin m) : B :=
  -(∑ j ∈ Finset.Iio i, f j)

lemma cyclePrimitive_difference {m : ℕ} (f : Fin m → B) (hf : ∑ i, f i = 0)
    (i : Fin m) : cyclePrimitive f i - cyclePrimitive f (finRotate m i) = f i := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    by_cases hi : i.val < m
    · have hn : (finRotate (m+1) i).val = i.val+1 := by
        simpa only using congrArg Fin.val (finRotate_of_lt hi)
      have he : Finset.Iio (finRotate (m+1) i) = insert i (Finset.Iio i) := by
        ext j
        simp only [Finset.mem_Iio,Finset.mem_insert,Fin.lt_def,Fin.ext_iff,hn]
        omega
      have hii : i ∉ Finset.Iio i := by simp
      simp only [cyclePrimitive,he,Finset.sum_insert hii]
      abel
    · have hil : i = Fin.last m := Fin.ext (by simp; omega)
      have he : Finset.univ = insert i (Finset.Iio i) := by
        ext j
        simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_Iio,Fin.lt_def,
          Fin.ext_iff,true_iff]
        have hj := j.isLt
        have hii := i.isLt
        omega
      have hh : f i + ∑ j ∈ Finset.Iio i, f j = 0 := by
        rw [he,Finset.sum_insert (by simp)] at hf
        exact hf
      have hz : finRotate (m+1) i = 0 := by rw [hil,finRotate_last]
      have he0 : Finset.Iio (0 : Fin (m+1)) = ∅ := by
        ext j; simp [Finset.mem_Iio]
      simp only [cyclePrimitive,hz,he0,Finset.sum_empty,neg_zero,sub_zero]
      exact (eq_neg_of_add_eq_zero_left hh).symm

variable {C E : Type*} (size : C → ℕ) (pos : ∀ c, 0 < size c)
  (edge : Corner size → E →₀ ℤ) (weight : Triangle size → B)
  (L : (E →₀ ℤ) →ₗ[ℤ] B)
  (hL : ∀ c, L (polygonBoundary size edge c) = ∑ i : Fin (size c), ∑ j : Fin 3, weight (⟨c,i⟩,j))

def triangleDiagonal (q : Corner size) : B := L (edge q) - weight (q,0)
def triangleOuter (q : Corner size) : B := triangleDiagonal size edge weight L q - weight (q,1)
def triangleIncrement (q : Corner size) : B :=
  weight (q,0) + weight (q,1) + weight (q,2) - L (edge q)
def triangleApex (q : Corner size) : B :=
  cyclePrimitive (fun i => triangleIncrement size edge weight L ⟨q.1,i⟩) q.2

include hL in
lemma triangleIncrement_sum (c : C) :
    ∑ i : Fin (size c), triangleIncrement size edge weight L ⟨c,i⟩ = 0 := by
  have hh := hL c
  simp only [polygonBoundary,map_sum] at hh
  simp only [triangleIncrement,Finset.sum_sub_distrib]
  rw [hh]
  apply sub_eq_zero.mpr
  apply Finset.sum_congr rfl
  intro i hi
  simp [Fin.sum_univ_succ,add_assoc]

include hL in
lemma triangleApex_difference (q : Corner size) :
    triangleApex size edge weight L q - triangleApex size edge weight L (next size q) =
      triangleIncrement size edge weight L q :=
  cyclePrimitive_difference _ (triangleIncrement_sum size edge weight L hL q.1) q.2

include hL in
/-- The literal oriented edge cochain has the given value on every triangle
boundary. Radial edges have zero value; all other edges are explicit. -/
theorem triangle_cochain_extension (q : Corner size) :
    L (edge q) - triangleDiagonal size edge weight L q = weight (q,0) ∧
    triangleDiagonal size edge weight L q - triangleOuter size edge weight L q = weight (q,1) ∧
    triangleOuter size edge weight L q + triangleApex size edge weight L q -
      triangleApex size edge weight L (next size q) = weight (q,2) := by
  constructor
  · simp only [triangleDiagonal]; abel
  constructor
  · simp only [triangleOuter]; abel
  · rw [add_sub_assoc,triangleApex_difference size edge weight L hL]
    simp only [triangleOuter,triangleDiagonal,triangleIncrement]
    abel

end HyperbolicObstruction.CyclicTriangleBoundary
end
end

section

end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.TriangleSquare
section
namespace OAI

section


/-! A literal closed triangle is the compact quotient of a square collapsing
only its upper edge. Continuous face homotopies therefore descend with their
three prescribed edge tracks. -/
noncomputable section
open scoped Topology unitInterval
open Topology
namespace HyperbolicObstruction.TriangleSquare
abbrev Triangle := { coords : Fin 3 → ℝ | (∀ index, 0 ≤ coords index) ∧ ∑ index, coords index = 1 }

lemma sum_coords (z : Triangle) : z.val 0 + z.val 1 + z.val 2 = 1 := by
  simpa [Fin.sum_univ_succ,add_assoc] using z.property.2
lemma coord_le_one (z : Triangle) (i : Fin 3) : z.val i ≤ 1 := by
  have h := sum_coords z
  have h0 := z.property.1 0
  have h1 := z.property.1 1
  have h2 := z.property.1 2
  fin_cases i <;> dsimp <;> linarith

instance : CompactSpace Triangle := by
  refine isCompact_iff_compactSpace.mp
    (IsCompact.of_isClosed_subset
      (isCompact_Icc : IsCompact (Set.Icc (0 : Fin 3 → ℝ) 1)) ?_ ?_)
  · change IsClosed ({ coords : Fin 3 → ℝ | ∀ index, 0 ≤ coords index } ∩
      { coords | ∑ index, coords index = 1 })
    apply IsClosed.inter
    · rw [Set.ofPred_forall]
      exact isClosed_iInter (fun index => isClosed_le continuous_const (continuous_apply index))
    · exact isClosed_eq (by fun_prop) continuous_const
  · intro coords property
    exact ⟨property.1, fun index => coord_le_one ⟨coords, property⟩ index⟩

def quotient : C(I × I,Triangle) where
  toFun z := ⟨![(1-(z.2:ℝ))*(1-(z.1:ℝ)),(1-(z.2:ℝ))*(z.1:ℝ),(z.2:ℝ)],by
    constructor
    · intro i; fin_cases i <;> dsimp
      · exact mul_nonneg (sub_nonneg.mpr z.2.property.2) (sub_nonneg.mpr z.1.property.2)
      · exact mul_nonneg (sub_nonneg.mpr z.2.property.2) z.1.property.1
      · exact z.2.property.1
    · simp [Fin.sum_univ_succ]; ring⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp <;> fun_prop

@[simp] lemma quotient_zero (x : I) : (quotient (x,0)).val = ![1-(x:ℝ),(x:ℝ),0] := by
  ext i; fin_cases i <;> simp [quotient]
@[simp] lemma quotient_left (y : I) : (quotient (0,y)).val = ![1-(y:ℝ),0,(y:ℝ)] := by
  ext i; fin_cases i <;> simp [quotient]
@[simp] lemma quotient_right (y : I) : (quotient (1,y)).val = ![0,1-(y:ℝ),(y:ℝ)] := by
  ext i; fin_cases i <;> simp [quotient]
@[simp] lemma quotient_one (x : I) : quotient (x,1) = quotient (0,1) := by
  apply Subtype.ext; ext i; fin_cases i <;> simp [quotient]

lemma quotient_surjective : Function.Surjective quotient := by
  intro z
  let y : I := ⟨z.val 2,z.property.1 2,coord_le_one z 2⟩
  have hs := sum_coords z
  by_cases hy : z.val 2 = 1
  · have hz0 : z.val 0 = 0 := by linarith [z.property.1 0,z.property.1 1]
    have hz1 : z.val 1 = 0 := by linarith [z.property.1 0,z.property.1 1]
    refine ⟨(0,1),?_⟩
    apply Subtype.ext; ext i; fin_cases i <;> simp [quotient,hz0,hz1,hy]
  · have hp : 0 < 1-z.val 2 := sub_pos.mpr (lt_of_le_of_ne (coord_le_one z 2) hy)
    let x : I := ⟨z.val 1/(1-z.val 2),div_nonneg (z.property.1 1) hp.le,
      (div_le_one hp).mpr (by linarith [z.property.1 0])⟩
    have hx : (1-z.val 2)*(x:ℝ) = z.val 1 := by
      dsimp [x]; field_simp
    refine ⟨(x,y),?_⟩
    apply Subtype.ext
    ext i; fin_cases i <;> dsimp [quotient,y]
    · nlinarith
    · exact hx

lemma quotient_fiber {z z' : I × I} (h : quotient z = quotient z') :
    z.2 = z'.2 ∧ (z.1 = z'.1 ∨ z.2 = 1) := by
  have hy : z.2 = z'.2 := Subtype.ext (congrArg (fun p : Triangle => p.val 2) h)
  refine ⟨hy,?_⟩
  by_cases h1 : z.2 = 1
  · exact Or.inr h1
  left
  have hh := congrArg (fun p : Triangle => p.val 1) h
  change (1-(z.2:ℝ))*(z.1:ℝ) = (1-(z'.2:ℝ))*(z'.1:ℝ) at hh
  rw [←hy] at hh
  apply Subtype.ext
  exact (mul_left_cancel₀ (by intro he; exact h1 (Subtype.ext (by change (z.2:ℝ) = 1; linarith)))) hh

lemma quotient_isQuotientMap : IsQuotientMap quotient :=
  quotient.continuous.isClosedMap.isQuotientMap quotient.continuous quotient_surjective

variable {T X : Type*} [TopologicalSpace T] [TopologicalSpace X]
def paramQuotient : C(T × (I × I),T × Triangle) := (ContinuousMap.id T).prodMap quotient
lemma paramQuotient_surjective : Function.Surjective (paramQuotient (T := T)) := by
  rintro ⟨t,z⟩
  obtain ⟨w,rfl⟩ := quotient_surjective z
  exact ⟨(t,w),rfl⟩
lemma paramQuotient_isQuotientMap [CompactSpace T] [T2Space T] :
    IsQuotientMap (paramQuotient (T := T)) :=
  paramQuotient.continuous.isClosedMap.isQuotientMap paramQuotient.continuous paramQuotient_surjective

variable (F : C(T × (I × I),X)) (ht : ∀ t x, F (t,(x,1)) = F (t,(0,1)))
include ht in
lemma fiber_constant (t : T) {z z' : I × I} (h : quotient z = quotient z') : F (t,z) = F (t,z') := by
  obtain ⟨hy,hx|h1⟩ := quotient_fiber h
  · exact congrArg F (Prod.ext rfl (Prod.ext hx hy))
  · have h1' : z'.2 = 1 := hy.symm.trans h1
    calc F (t,z) = F (t,(z.1,1)) := by rw [←h1]
         _ = F (t,(0,1)) := ht _ _
         _ = F (t,(z'.1,1)) := (ht _ _).symm
         _ = F (t,z') := by rw [←h1']

variable [CompactSpace T] [T2Space T]

def descend : C(T × Triangle,X) where
  toFun tz := F (tz.1,(quotient_surjective tz.2).choose)
  continuous_toFun := by
    apply paramQuotient_isQuotientMap.continuous_iff.mpr
    convert F.continuous using 1
    funext tz
    exact fiber_constant F ht tz.1 (quotient_surjective (quotient tz.2)).choose_spec

@[simp] lemma descend_quotient (t : T) (z : I × I) : descend F ht (t,quotient z) = F (t,z) :=
  fiber_constant F ht t (quotient_surjective (quotient z)).choose_spec

end HyperbolicObstruction.TriangleSquare
end
end

section

end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.TriangleSquareFurther
section
namespace OAI

noncomputable section

open scoped Topology unitInterval

namespace HyperbolicObstruction.TriangleSquare

lemma eq_bottom_of_zero (z : Triangle) (hz : z.val 2 = 0) :
    z = quotient (⟨z.val 1,z.property.1 1,coord_le_one z 1⟩,0) := by
  have hh := sum_coords z
  apply Subtype.ext
  rw [quotient_zero]
  apply funext; intro i; fin_cases i <;> dsimp
  all_goals first | exact hz | linarith
lemma eq_left_of_zero (z : Triangle) (hz : z.val 1 = 0) :
    z = quotient (0,⟨z.val 2,z.property.1 2,coord_le_one z 2⟩) := by
  have hh := sum_coords z
  apply Subtype.ext
  rw [quotient_left]
  apply funext; intro i; fin_cases i <;> dsimp
  all_goals first | exact hz | linarith
lemma eq_right_of_zero (z : Triangle) (hz : z.val 0 = 0) :
    z = quotient (1,⟨z.val 2,z.property.1 2,coord_le_one z 2⟩) := by
  have hh := sum_coords z
  apply Subtype.ext
  rw [quotient_right]
  apply funext; intro i; fin_cases i <;> dsimp
  all_goals first | exact hz | linarith

end HyperbolicObstruction.TriangleSquare
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.FiniteFlatFacets
section
namespace OAI

section


noncomputable section
namespace HyperbolicObstruction
variable {V G : Type*} [DecidableEq V] [Group G]
variable (f : V → V → G) (hs : ∀ a, f a a = 1)
  (hr : ∀ a b, f b a = (f a b)⁻¹)

include hs hr

lemma flat_three_potential {a b c : V} (h : f a b * f b c = f a c)
    {x y : V} (hx : x ∈ ({a,b,c} : Finset V)) (hy : y ∈ ({a,b,c} : Finset V)) :
    f x y = (f a x)⁻¹ * f a y := by
  have hbc : f b c = (f a b)⁻¹ * f a c := by rw [← h]; simp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with hx|hx|hx <;> rcases hy with hy|hy|hy <;> subst x <;> subst y
  · simp [hs]
  · simp [hs]
  · simp [hs]
  · simp [hs,hr a b]
  · simp [hs]
  · exact hbc
  · simp [hs,hr a c]
  · rw [hr b c,hbc,mul_inv_rev,inv_inv]
  · simp [hs]

lemma flat_three {a b c : V} (h : f a b * f b c = f a c)
    {x y z : V} (hx : x ∈ ({a,b,c} : Finset V)) (hy : y ∈ ({a,b,c} : Finset V))
    (hz : z ∈ ({a,b,c} : Finset V)) : f x y * f y z = f x z := by
  rw [flat_three_potential f hs hr h hx hy,flat_three_potential f hs hr h hy hz,
    flat_three_potential f hs hr h hx hz]
  simp [mul_assoc]

lemma flat_two {a b x y z : V} (hx : x ∈ ({a,b} : Finset V))
    (hy : y ∈ ({a,b} : Finset V)) (hz : z ∈ ({a,b} : Finset V)) :
    f x y * f y z = f x z := by
  exact flat_three f hs hr (a := a) (b := b) (c := b) (by simp [hs])
    (by simpa using hx) (by simpa using hy) (by simpa using hz)
end HyperbolicObstruction
end
end

section

end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PrismConcat
section
namespace OAI

section


/-! Continuous concatenation of literal prisms, with pointwise restriction
identities. No change in the endpoint maps is hidden by homotopy classes. -/
noncomputable section
open scoped Topology unitInterval
namespace HyperbolicObstruction.PrismConcat
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def endpoint (F : C(I × Y,X)) (t : I) : C(Y,X) := F.comp ⟨fun y => (t,y),by fun_prop⟩
def homotopy (F : C(I × Y,X)) : (endpoint F 0).Homotopy (endpoint F 1) where
  toContinuousMap := F
  map_zero_left _ := rfl
  map_one_left _ := rfl

def continuation (F G : C(I × Y,X)) (h : ∀ y, F (1,y) = G (0,y)) :
    (endpoint F 1).Homotopy (endpoint G 1) where
  toContinuousMap := G
  map_zero_left y := (h y).symm
  map_one_left _ := rfl

def concat (F G : C(I × Y,X)) (h : ∀ y, F (1,y) = G (0,y)) : C(I × Y,X) :=
  ((homotopy F).trans (continuation F G h)).toContinuousMap

lemma initial (F G : C(I × Y,X)) (h : ∀ y, F (1,y) = G (0,y)) (y : Y) :
    concat F G h (0,y) = F (0,y) := by
  unfold concat
  exact ContinuousMap.Homotopy.map_zero_left _ y
lemma final (F G : C(I × Y,X)) (h : ∀ y, F (1,y) = G (0,y)) (y : Y) :
    concat F G h (1,y) = G (1,y) := by
  unfold concat
  exact ContinuousMap.Homotopy.map_one_left _ y

lemma agree (F G : C(I × Y,X)) (h : ∀ y, F (1,y) = G (0,y))
    (F' G' : C(I × Z,X)) (h' : ∀ y, F' (1,y) = G' (0,y))
    (y : Y) (z : Z) (hF : ∀ t, F (t,y) = F' (t,z)) (hG : ∀ t, G (t,y) = G' (t,z)) (t : I) :
    concat F G h (t,y) = concat F' G' h' (t,z) := by
  unfold concat
  simp only [ContinuousMap.Homotopy.coe_toContinuousMap,ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact hF _
  · exact hG _

lemma constant_at (F G : C(I × Y,X)) (h : ∀ y, F (1,y) = G (0,y))
    (y : Y) (x : X) (hF : ∀ t, F (t,y) = x) (hG : ∀ t, G (t,y) = x) (t : I) :
    concat F G h (t,y) = x := by
  unfold concat
  simp only [ContinuousMap.Homotopy.coe_toContinuousMap,ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact hF _
  · exact hG _

end HyperbolicObstruction.PrismConcat
end
end

section

end

end OAI
end
end

-- MODULE OAI.Fused.B0046x2
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.IndependentSetCubic.IndependentSetSignedPath
section
/-! # The signed length-three paths in the cubic independent-set reduction

Summing the two internal occupation bits on a path forces equal endpoint
occupations. The negative sign for vacant endpoints occurs an even number
of times in each vertex chain.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace IndependentSetCubic
open scoped BigOperators Classical

abbrev Copies {V : Type*} (d : V → ℕ) := (v : V) × Fin (2 * d v + 1)
abbrev Links {V : Type*} (d : V → ℕ) := (v : V) × Fin (2 * d v)

variable {V R : Type*} {d : V → ℕ}

def prev (j : Links d) : Copies d := ⟨j.1, j.2.castSucc⟩
def nextCopy (j : Links d) : Copies d := ⟨j.1, j.2.succ⟩

def pathCompatible (a l r b : Bool) : Prop :=
  (a = true → l ≠ true) ∧ (l = true → r ≠ true) ∧ (r = true → b ≠ true)

variable [CommRing R]

def signWeight (b : Bool) : R := if b then -1 else 1

theorem signed_path (a b : Bool) :
    (∑ l : Bool, ∑ r : Bool, if pathCompatible a l r b then
      signWeight (R := R) l * signWeight r else 0) =
      if a = b then (if a then 1 else -1) else 0 := by
  cases a <;> cases b <;> simp [pathCompatible, signWeight]

private theorem contraction_at_copy [Fintype V] (c : Copies d → Bool) (v : R) :
    (∑ l : Links d → Bool, ∑ r : Links d → Bool,
      if ∀ j, pathCompatible (c (prev j)) (l j) (r j) (c (nextCopy j)) then
        v * (∏ j, signWeight (l j)) * ∏ j, signWeight (r j) else 0) =
    v * ∏ j : Links d, (if c (prev j) = c (nextCopy j) then
      (if c (prev j) then 1 else -1) else 0) := by
  let table (j : Links d) (a b : Bool) : R :=
    if pathCompatible (c (prev j)) a b (c (nextCopy j))
    then signWeight a * signWeight b else 0
  have factor (l r : Links d → Bool) :
      (if ∀ j, pathCompatible (c (prev j)) (l j) (r j) (c (nextCopy j)) then
        v * (∏ j, signWeight (l j)) * ∏ j, signWeight (r j) else 0) =
      v * ∏ j, table j (l j) (r j) := by
    by_cases h : ∀ j, pathCompatible (c (prev j)) (l j) (r j) (c (nextCopy j))
    · simp [table, h, Finset.prod_mul_distrib, mul_assoc]
    · obtain ⟨j, hj⟩ := not_forall.mp h
      rw [ite_eq_right h, Finset.prod_eq_zero (Finset.mem_univ j) (by simp [table, hj]), mul_zero]
  simp_rw [factor, ← Finset.mul_sum]
  congr 1
  calc
    _ = ∑ l : Links d → Bool, ∏ j, ∑ b : Bool, table j (l j) b := by
      apply Finset.sum_congr rfl
      intro l _
      exact (Fintype.prod_sum (fun j b => table j (l j) b)).symm
    _ = ∏ j : Links d, ∑ a : Bool, ∑ b : Bool, table j a b :=
      (Fintype.prod_sum (fun j a => ∑ b : Bool, table j a b)).symm
    _ = _ := Finset.prod_congr rfl fun j _ => signed_path _ _

/-- The signed internal vertices contract every even path chain to a single
bit, leaving an arbitrary remaining factor on the copies. -/
theorem contract_paths [Fintype V] (d : V → ℕ) (F : (Copies d → Bool) → R) :
    (∑ c : Copies d → Bool, ∑ l : Links d → Bool, ∑ r : Links d → Bool,
      if ∀ j, pathCompatible (c (prev j)) (l j) (r j) (c (nextCopy j)) then
        F c * (∏ j, signWeight (l j)) * ∏ j, signWeight (r j) else 0) =
    ∑ x : V → Bool, F (fun j => x j.1) := by
  simp_rw [contraction_at_copy]
  let fill (x : V → Bool) (j : Copies d) := x j.1
  symm
  apply Fintype.sum_of_injective fill
  · intro x y he
    funext v
    exact congrFun he ⟨v, 0⟩
  · intro c hc
    have hbad : ¬ ∀ j : Links d, c (prev j) = c (nextCopy j) := by
      intro hagree
      apply hc
      refine ⟨fun v => c ⟨v, 0⟩, ?_⟩
      funext ⟨v, i⟩
      exact Fin.inductionOn i rfl fun j ih => ih.trans (hagree ⟨v,j⟩)
    obtain ⟨j, hj⟩ := not_forall.mp hbad
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), mul_zero]
  · intro x
    simp only [fill, prev, nextCopy, ite_true]
    rw [Fintype.prod_sigma]
    have heven (v : V) : (∏ _i : Fin (2 * d v), if x v then (1 : R) else -1) = 1 := by
      cases hx : x v <;> simp [pow_mul]
    change _ = F (fun j => x j.1) * ∏ v : V, ∏ _i : Fin (2 * d v), if x v then (1 : R) else -1
    rw [Finset.prod_eq_one (fun i _ => heven i), mul_one]

end IndependentSetCubic

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.IndependentSetCubic.IndependentSetCubicPorts
section
/-! # Ports for the cubic independent-set reduction

Enumerating the incident ends at each vertex assigns every end to a different
copy in that vertex's chain.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace IndependentSetCubic

open scoped Classical BigOperators

variable {V E : Type*} {d : V → ℕ}

theorem prev_injective : Function.Injective (prev (d := d)) :=
  (Function.Embedding.sigmaMap (β := fun v => Fin (2 * d v)) (β' := fun v => Fin (2 * d v + 1))
    (Function.Embedding.refl V) (fun v => Fin.castSuccEmb (n := 2 * d v))).injective

theorem nextCopy_injective : Function.Injective (nextCopy (d := d)) :=
  (Function.Embedding.sigmaMap (β := fun v => Fin (2 * d v)) (β' := fun v => Fin (2 * d v + 1))
    (Function.Embedding.refl V) (fun v => Fin.succEmb (2 * d v))).injective

def flagVertex (l r : E → V) : E ⊕ E → V := Sum.elim l r

variable [Fintype E]

def incidenceDegree (l r : E → V) (v : V) : ℕ :=
  Fintype.card {p : E ⊕ E // flagVertex l r p = v}

/-- Number the ends at each vertex, then embed their numbers into its copy chain. -/
def port (l r : E → V) : E ⊕ E ↪ Copies (incidenceDegree l r) :=
  (Equiv.sigmaFiberEquiv (flagVertex l r)).symm.toEmbedding.trans <|
    Function.Embedding.sigmaMap (Function.Embedding.refl V) fun v =>
      (Fintype.equivFin {p : E ⊕ E // flagVertex l r p = v}).toEmbedding.trans
        (Fin.castLEEmb (show incidenceDegree l r v ≤ 2 * incidenceDegree l r v + 1 by omega))

@[simp] theorem port_fst (l r : E → V) (p : E ⊕ E) :
    (port l r p).1 = flagVertex l r p := rfl

theorem sum_incidenceDegree [Fintype V] (l r : E → V) :
    ∑ v, incidenceDegree l r v = 2 * Fintype.card E := by
  simpa [Fintype.card_sigma, Fintype.card_sum, two_mul, incidenceDegree] using
    Fintype.card_congr (Equiv.sigmaFiberEquiv (flagVertex l r))

theorem incidenceDegree_eq_card_incident (l r : E → V) (hloop : ∀ e, l e ≠ r e) (v : V) :
    incidenceDegree l r v = Fintype.card {e : E // l e = v ∨ r e = v} := by
  have hd : Disjoint (fun e => l e = v) (fun e => r e = v) := by
    intro t hl hr e he
    exact hloop e ((hl e he).trans (hr e he).symm)
  exact Fintype.card_congr (Equiv.subtypeSum.trans <| (subtypeOrEquiv _ _ hd).symm)

end IndependentSetCubic

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.IndependentSetCubic.IndependentSetCubicShape
section
/-! # The graph of degree at most three obtained by splitting every vertex -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace IndependentSetCubic
open scoped Classical BigOperators

variable {V E : Type*} [Fintype E] (l r : E → V)

abbrev Vertex := Copies (incidenceDegree l r) ⊕ (Links (incidenceDegree l r) ⊕ Links (incidenceDegree l r))
abbrev Edge := E ⊕ (Links (incidenceDegree l r) ⊕ (Links (incidenceDegree l r) ⊕ Links (incidenceDegree l r)))

/-- Keep the original edges at distinct ports and insert three edges on each link. -/
def left : Edge l r → Vertex l r :=
  Sum.elim (fun e => .inl (port l r (.inl e))) <|
    Sum.elim (fun j => .inl (prev j)) (Sum.elim (fun j => .inr (.inl j)) (fun j => .inr (.inr j)))

def right : Edge l r → Vertex l r :=
  Sum.elim (fun e => .inl (port l r (.inr e))) <|
    Sum.elim (fun j => .inr (.inl j)) (Sum.elim (fun j => .inr (.inr j)) (fun j => .inl (nextCopy j)))

theorem loopless (e : Edge l r) : left l r e ≠ right l r e := by
  rcases e with e | j | j | j <;> simp [left, right]

/-- Color the old edges and all middle edges alike. The two outer edges of each
link have their own colors. Incident edges have distinct colors. -/
private def color : Edge l r → Fin 3 :=
  Sum.elim (fun _ => 0) <| Sum.elim (fun _ => 1) <| Sum.elim (fun _ => 0) (fun _ => 2)

variable [Fintype V]

theorem degree_le_three (v : Vertex l r) :
    Fintype.card {e : Edge l r // left l r e = v ∨ right l r e = v} ≤ 3 := by
  let f (e : {e : Edge l r // left l r e = v ∨ right l r e = v}) := color l r e.1
  suffices hf : Function.Injective f by simpa using Fintype.card_le_of_injective f hf
  rintro ⟨a, ha⟩ ⟨b, hb⟩ h
  apply Subtype.ext
  change color l r a = color l r b at h
  rcases v with v | v | v <;> rcases a with a | a | a | a <;> rcases b with b | b | b | b <;>
    simp [color, left, right] at h ha hb ⊢
  all_goals first
    | exact prev_injective (ha.trans hb.symm)
    | exact nextCopy_injective (ha.trans hb.symm)
    | exact ha.trans hb.symm
    | rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      simpa using (port l r).injective (ha.trans hb.symm)

private theorem card_links : Fintype.card (Links (incidenceDegree l r)) = 4 * Fintype.card E := by
  simp only [Links, Fintype.card_sigma, Fintype.card_fin, ← Finset.mul_sum, sum_incidenceDegree]
  omega

private theorem card_copies : Fintype.card (Copies (incidenceDegree l r)) =
    Fintype.card V + 4 * Fintype.card E := by
  simp only [Copies, Fintype.card_sigma, Fintype.card_fin, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_incidenceDegree, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  omega

theorem card_vertex : Fintype.card (Vertex l r) = Fintype.card V + 12 * Fintype.card E := by
  simp only [Vertex, Fintype.card_sum, card_copies, card_links]
  omega

theorem card_edge : Fintype.card (Edge l r) = 13 * Fintype.card E := by
  simp only [Edge, Fintype.card_sum, card_links]
  omega

end IndependentSetCubic

end

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0277
section
-- SOURCE OAI.Computability.BorderVNP.TransferIntegerCNF
section
/-!
# An integral weighted CNF for the signed universal polynomial

A satisfying payload contains the input, its complementary bits, a private path,
the two sign-verifier gate transcripts, and the negative-output tag. The input and
complement select one variable per position. The tag contributes the integer
minus one. All other positions have weight one. Each nonzero path has exactly one
such payload, so the same clauses and indices work after arbitrary base change.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace SignedCNF

open VPVNP VPVNP.BooleanTranscript VPVNP.HardnessCNF MvPolynomial
open TranscriptCNF
open scoped Classical

variable {n : ℕ}

private abbrev Inputs (n : ℕ) := Fin n ⊕ Fin (n ^ 100)
private abbrev Slots (n : ℕ) :=
  Bool ⊕ Fin n ⊕ Fin n ⊕ Fin (n ^ 100) ⊕ Fin (SignedVerifier.size false n) ⊕
    Fin (SignedVerifier.size true n) ⊕ Unit
private noncomputable abbrev width (n : ℕ) := Fintype.card (Slots n)
private noncomputable def slots (n : ℕ) := Fintype.equivFin (Slots n)

private noncomputable def constSlot (n : ℕ) (b : Bool) := slots n (.inl b)
private noncomputable def wordSlot (n : ℕ) (i : Fin n) := slots n (.inr (.inl i))
private noncomputable def negatedSlot (n : ℕ) (i : Fin n) := slots n (.inr (.inr (.inl i)))
private noncomputable def guessSlot (n : ℕ) (i : Fin (n ^ 100)) := slots n (.inr (.inr (.inr (.inl i))))
private noncomputable def plusSlot (n : ℕ) (i : Fin (SignedVerifier.size false n)) :=
  slots n (.inr (.inr (.inr (.inr (.inl i)))))
private noncomputable def minusSlot (n : ℕ) (i : Fin (SignedVerifier.size true n)) :=
  slots n (.inr (.inr (.inr (.inr (.inr (.inl i))))))
private noncomputable def tag (n : ℕ) := slots n (.inr (.inr (.inr (.inr (.inr (.inr ()))))))
private noncomputable def inputs (n : ℕ) : Inputs n → Fin (width n) :=
  Sum.elim (wordSlot n) (guessSlot n)

private noncomputable def plusAddr (n : ℕ) :=
  address (constSlot n) (inputs n) (plusSlot n) (SignedVerifier.circuit false n).output
private noncomputable def minusAddr (n : ℕ) :=
  address (constSlot n) (inputs n) (minusSlot n) (SignedVerifier.circuit true n).output

private noncomputable def link {k : ℕ} (a b : Fin k) (pol : Bool) :=
  matchClauses a (fun _ : Unit => b) (fun _ => pol)

private theorem satisfies_link {k : ℕ} (a b : Fin k) (pol : Bool) (z : Fin k → Bool) :
    Satisfies (link a b pol) z ↔ z a = (if pol then z b else !(z b)) := by
  rw [link, satisfies_matchClauses]
  cases pol <;> cases z a <;> cases z b <;> simp

private def pins {k : ℕ} (a : Bool → Fin k) : CNF k := [[(a false, false)], [(a true, true)]]

private theorem satisfies_pins {k : ℕ} (a : Bool → Fin k) (z : Fin k → Bool) :
    Satisfies (pins a) z ↔ ∀ b, z (a b) = b := by
  simp only [pins, Satisfies, List.forall_mem_cons, List.exists_mem_cons_iff, List.not_mem_nil,
    false_and, exists_false, or_false, Bool.forall_bool]
  simp

private noncomputable def clauses (n : ℕ) : CNF (width n) :=
  pins (constSlot n) ++
  meetCNF (fun i => link (negatedSlot n i) (wordSlot n i) false) ++
  programClauses (constSlot n) (inputs n) (SignedVerifier.circuit false n).program (plusSlot n) ++
  programClauses (constSlot n) (inputs n) (SignedVerifier.circuit true n).program (minusSlot n) ++
  link (tag n) (minusAddr n) true ++ link (plusAddr n) (minusAddr n) false

private noncomputable def weight (n : ℕ) : Projection ℤ (Fin (width n)) (Fin n × Bool) :=
  fun i => match (slots n).symm i with
  | .inr (.inl j) => .inl (j,true)
  | .inr (.inr (.inl j)) => .inl (j,false)
  | .inr (.inr (.inr (.inr (.inr (.inr _))))) => .inr (-1)
  | _ => .inr 1

private noncomputable def fill (x : Fin n → Bool) (w : Fin (n ^ 100) → Bool) :
    Fin (width n) → Bool :=
  fun i => match (slots n).symm i with
  | .inl b => b
  | .inr (.inl j) => x j
  | .inr (.inr (.inl j)) => !(x j)
  | .inr (.inr (.inr (.inl j))) => w j
  | .inr (.inr (.inr (.inr (.inl j)))) => (SignedVerifier.circuit false n).program.run (Sum.elim x w) j
  | .inr (.inr (.inr (.inr (.inr (.inl j))))) =>
      (SignedVerifier.circuit true n).program.run (Sum.elim x w) j
  | .inr (.inr (.inr (.inr (.inr (.inr _))))) => (SignedVerifier.circuit true n).eval (Sum.elim x w)

private theorem readInputs (z : Fin (width n) → Bool) :
    z ∘ inputs n = Sum.elim (z ∘ wordSlot n) (z ∘ guessSlot n) := by
  funext j
  cases j <;> rfl

private theorem signs (x : Fin n → Bool) (w : Fin (n ^ 100) → Bool) :
    ((SignedVerifier.circuit false n).eval (Sum.elim x w) =
       !((SignedVerifier.circuit true n).eval (Sum.elim x w))) ↔ signedWitness x w ≠ 0 := by
  rw [SignedVerifier.circuit_eval, SignedVerifier.circuit_eval]
  rcases signedWitness_values x w with h | h | h <;> simp [h]

private theorem satisfies_clauses (z : Fin (width n) → Bool) :
    Satisfies (clauses n) z ↔
      z = fill (z ∘ wordSlot n) (z ∘ guessSlot n) ∧
      signedWitness (z ∘ wordSlot n) (z ∘ guessSlot n) ≠ 0 := by
  simp only [clauses, satisfies_append, satisfies_meetCNF, satisfies_pins, satisfies_link,
    Bool.false_eq_true, ite_false, ite_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨hc, hcopy⟩, hp⟩, hm⟩, htag⟩, he⟩
    have hp' := (satisfies_programClauses _ _ _ _ z hc).mp hp
    have hm' := (satisfies_programClauses _ _ _ _ z hc).mp hm
    have p : z (plusAddr n) = (SignedVerifier.circuit false n).eval (z ∘ inputs n) := by
      rw [plusAddr, address_read _ _ _ _ hc, hp']; rfl
    have m : z (minusAddr n) = (SignedVerifier.circuit true n).eval (z ∘ inputs n) := by
      rw [minusAddr, address_read _ _ _ _ hc, hm']; rfl
    rw [readInputs] at hp' hm' p m
    refine ⟨?_, (signs _ _).mp (by simpa only [← p, ← m] using he)⟩
    funext i
    obtain ⟨s, rfl⟩ := (slots n).surjective i
    rcases s with b | j | j | j | j | j | ⟨⟩ <;> simp only [fill, Equiv.symm_apply_apply]
    · exact hc b
    · rfl
    · exact hcopy j
    · rfl
    · exact congrFun hp' j
    · exact congrFun hm' j
    · exact htag.trans m
  · rintro ⟨hz, hs⟩
    let x := z ∘ wordSlot n
    let w := z ∘ guessSlot n
    have zslot (i : Slots n) := congrFun hz (slots n i)
    simp only [fill, Equiv.symm_apply_apply] at zslot
    have hc (b : Bool) : z (constSlot n b) = b := zslot (.inl b)
    have hp : z ∘ plusSlot n = (SignedVerifier.circuit false n).program.run (Sum.elim x w) :=
      funext fun j => zslot (.inr (.inr (.inr (.inr (.inl j)))))
    have hm : z ∘ minusSlot n = (SignedVerifier.circuit true n).program.run (Sum.elim x w) :=
      funext fun j => zslot (.inr (.inr (.inr (.inr (.inr (.inl j))))))
    have p : z (plusAddr n) = (SignedVerifier.circuit false n).eval (Sum.elim x w) := by
      rw [plusAddr, address_read _ _ _ _ hc, hp, readInputs]; rfl
    have m : z (minusAddr n) = (SignedVerifier.circuit true n).eval (Sum.elim x w) := by
      rw [minusAddr, address_read _ _ _ _ hc, hm, readInputs]; rfl
    refine ⟨⟨⟨⟨⟨hc, fun j => zslot (.inr (.inr (.inl j)))⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · apply (satisfies_programClauses _ _ _ _ z hc).mpr
      rwa [readInputs]
    · apply (satisfies_programClauses _ _ _ _ z hc).mpr
      rwa [readInputs]
    · rw [m]
      exact zslot (.inr (.inr (.inr (.inr (.inr (.inr ()))))))
    · rw [p,m]
      exact (signs _ _).mpr hs

private abbrev Path (n : ℕ) := (Fin n → Bool) × (Fin (n ^ 100) → Bool)

private noncomputable def pathEquiv (n : ℕ) :
    {v : Path n // signedWitness v.1 v.2 ≠ 0} ≃ {z // Satisfies (clauses n) z} where
  toFun v := ⟨fill v.val.1 v.val.2, (satisfies_clauses _).mpr (by
    have hx : fill v.val.1 v.val.2 ∘ wordSlot n = v.val.1 := by
      ext i; simp [fill, wordSlot]
    have hw : fill v.val.1 v.val.2 ∘ guessSlot n = v.val.2 := by
      ext i; simp [fill, guessSlot]
    rw [hx,hw]
    exact ⟨rfl, v.property⟩)⟩
  invFun z := ⟨(z.val ∘ wordSlot n, z.val ∘ guessSlot n), ((satisfies_clauses z.val).mp z.property).2⟩
  left_inv v := by
    apply Subtype.ext
    apply Prod.ext <;> funext i <;> simp [Function.comp_apply, fill, wordSlot, guessSlot]
  right_inv z := Subtype.ext ((satisfies_clauses z.val).mp z.property).1.symm

private theorem prod_fill (x : Fin n → Bool) (w : Fin (n ^ 100) → Bool) (hs : signedWitness x w ≠ 0) :
    (∏ i, if fill x w i then (weight n i).elim X C else 1) =
      C (signedWitness x w) * ∏ j, X (j,x j) := by
  rw [← (slots n).prod_comp (fun i => if fill x w i then (weight n i).elim X C else 1)]
  simp only [Fintype.prod_sum_type, fill, weight, Equiv.symm_apply_apply,
    Sum.elim_inl, Sum.elim_inr, map_one, ite_self, Finset.prod_const_one,
    Fintype.prod_unique, one_mul]
  have hpair : (∏ j : Fin n, if x j then X (j,true) else (1 : MvPolynomial (Fin n × Bool) ℤ)) *
      (∏ j : Fin n, if !(x j) then X (j,false) else 1) = ∏ j, X (j,x j) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    cases x j <;> simp
  rw [← hpair, SignedVerifier.circuit_eval]
  rcases signedWitness_values x w with h | h | h
  · exact False.elim (hs h)
  · simp [h]
  · simp [h, mul_comm]

private theorem sum_clauses (n : ℕ) :
    weightedCNF (clauses n) (fun i => (weight n i).elim X C) = Pstar n := by
  let f (v : Path n) : MvPolynomial (Fin n × Bool) ℤ :=
    C (signedWitness v.1 v.2) * ∏ j, X (j, v.1 j)
  rw [weightedCNF, ← Finset.sum_filter]
  rw [Finset.sum_subtype (p := Satisfies (clauses n)) _ (fun _ => by simp) _, ← (pathEquiv n).sum_comp]
  change (∑ v : {v : Path n // signedWitness v.1 v.2 ≠ 0},
    ∏ i, if fill v.val.1 v.val.2 i then (weight n i).elim X C else 1) = _
  simp_rw [fun (v : {v : Path n // signedWitness v.1 v.2 ≠ 0}) => prod_fill v.val.1 v.val.2 v.property]
  change (∑ v : {v : Path n // signedWitness v.1 v.2 ≠ 0}, f v.val) = _
  have hsum : (∑ v : {v : Path n // signedWitness v.1 v.2 ≠ 0}, f v.val) = ∑ v : Path n, f v := by
    rw [← Finset.sum_subtype (Finset.univ.filter (fun v : Path n => signedWitness v.1 v.2 ≠ 0))
      (fun _ => by simp) f]
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro v _ hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hv
    simp [f,hv]
  rw [hsum, Fintype.sum_prod_type, Pstar, pairedPolynomial]
  simp [f, signedCount_eq_sum_witnesses, Finset.sum_mul]

private theorem width_bound : PolynomiallyBounded width := by
  have hp := SignedVerifier.size_polynomiallyBounded false
  have hm := SignedVerifier.size_polynomiallyBounded true
  have hw := PolynomiallyBounded.id.pow 100
  apply ((PolynomiallyBounded.const 2).add (PolynomiallyBounded.id.add (PolynomiallyBounded.id.add
      (hw.add (hp.add (hm.add (.const 1))))))).of_le
  intro n
  simp [width, Slots]

private theorem clauses_bound : PolynomiallyBounded (fun n => literalCount (clauses n)) := by
  have hp := (PolynomiallyBounded.const 7).mul (SignedVerifier.size_polynomiallyBounded false)
  have hm := (PolynomiallyBounded.const 7).mul (SignedVerifier.size_polynomiallyBounded true)
  apply ((((((PolynomiallyBounded.const 2).add (PolynomiallyBounded.id.mul (.const 4))).add hp).add hm).add
    (.const 4)).add (.const 4)).of_le
  intro n
  have h₁ := literalCount_programClauses_le (constSlot n) (inputs n)
    (SignedVerifier.circuit false n).program (plusSlot n)
  have h₂ := literalCount_programClauses_le (constSlot n) (inputs n)
    (SignedVerifier.circuit true n).program (minusSlot n)
  have hlink (a b : Fin (width n)) (pol : Bool) : literalCount (link a b pol) = 4 := by
    simp [link, literalCount_matchClauses]
  have hmeet := literalCount_meetCNF_const (fun i => link (negatedSlot n i) (wordSlot n i) false) 4
    (fun i => hlink _ _ _)
  have hpin : literalCount (pins (constSlot n)) = 2 := rfl
  simp only [clauses, literalCount_append, hpin, hmeet, Fintype.card_fin, hlink]
  omega

end SignedCNF

section

open VPVNP VPVNP.HardnessCNF MvPolynomial SignedCNF

/-- The same Boolean formula uses only one, minus one, and individual paired variables
as unary weights. This restriction lets §13.3 realize its weights by signed-variable
matrix substitutions. -/
theorem signed_weightedCNF_units :
    ∃ (k : ℕ → ℕ) (φ : ∀ n, CNF (k n)) (weights : ∀ n, Projection ℤ (Fin (k n)) (Fin n × Bool)),
      PolynomiallyBounded k ∧ PolynomiallyBounded (fun n => literalCount (φ n)) ∧
      (∀ n i, weights n i = .inr 1 ∨ weights n i = .inr (-1) ∨ ∃ z, weights n i = .inl z) ∧
      ∀ n, weightedCNF (φ n) (fun i => (weights n i).elim X C) = Pstar n := by
  refine ⟨width, clauses, weight, width_bound, clauses_bound, ?_, sum_clauses⟩
  intro n i
  obtain ⟨s, rfl⟩ := (slots n).surjective i
  rcases s with b | j | j | j | j | j | ⟨⟩ <;> simp [weight]

/-- A single polynomial-size system of Boolean clauses gives equation (2.1) over
the integers. Its weights select variables and the scalar sign tag before any
coefficient-field choice. -/
theorem signed_weightedCNF :
    ∃ (k : ℕ → ℕ) (φ : ∀ n, CNF (k n)) (weights : ∀ n, Projection ℤ (Fin (k n)) (Fin n × Bool)),
      PolynomiallyBounded k ∧ PolynomiallyBounded (fun n => literalCount (φ n)) ∧
      ∀ n, weightedCNF (φ n) (fun i => (weights n i).elim X C) = Pstar n :=
  ⟨width, clauses, weight, width_bound, clauses_bound, sum_clauses⟩

end

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransferInteger
section
/-!
# Characteristic-independent projection orders for the signed witness

The same integer Boolean formula supplies the graph instances over every field.
For directed Hamiltonian cycles all coefficients are integral. For permanent
the equality gadget uses the inverse of two.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open VPVNP MvPolynomial

universe u

/-- The §12 projections use common source orders, each at least two so that
the one-vertex padding projections apply at every source index. -/
theorem uniform_matrix_projections_with_order :
    ∃ jHC jPer : ℕ → ℕ, PolynomiallyBounded jHC ∧ PolynomiallyBounded jPer ∧
      (∀ n, 2 ≤ jHC n ∧ 2 ≤ jPer n) ∧
      (∀ n (F : Type u) [Field F],
        ∃ ρ : Projection F (Fin (jHC n) × Fin (jHC n)) (Fin n × Bool),
          ρ.hom (hamiltonianCyclePolynomial F (jHC n)) = map (Int.castRingHom F) (Pstar n)) ∧
      (∀ n (F : Type u) [Field F] (q : ℕ) [CharP F q], q ≠ 2 →
        ∃ ρ : Projection F (Fin (jPer n) × Fin (jPer n)) (Fin n × Bool),
          ρ.hom (permanentPolynomial F (jPer n)) = map (Int.castRingHom F) (Pstar n)) := by
  obtain ⟨_, φ, w, hk, hl, he⟩ := signed_weightedCNF
  exact uniform_matrix_projections_of_weightedCNF Pstar φ w hk hl he

/-- Before fixing the field, one can fix a polynomially bounded source-order
function for each graph family. -/
theorem uniform_matrix_projections :
    ∃ jHC jPer : ℕ → ℕ, PolynomiallyBounded jHC ∧ PolynomiallyBounded jPer ∧
      (∀ n (F : Type u) [Field F],
        ∃ ρ : Projection F (Fin (jHC n) × Fin (jHC n)) (Fin n × Bool),
          ρ.hom (hamiltonianCyclePolynomial F (jHC n)) = map (Int.castRingHom F) (Pstar n)) ∧
      (∀ n (F : Type u) [Field F] (q : ℕ) [CharP F q], q ≠ 2 →
        ∃ ρ : Projection F (Fin (jPer n) × Fin (jPer n)) (Fin n × Bool),
          ρ.hom (permanentPolynomial F (jPer n)) = map (Int.castRingHom F) (Pstar n)) := by
  obtain ⟨j, t, hj, ht, _, h, p⟩ := uniform_matrix_projections_with_order.{u}
  exact ⟨j, t, hj, ht, h, p⟩

end BorderVNP
end Computability
end OAI
end
end

-- MODULE OAI.Geometry.IntegralFillings.Geometry.Comparison
section
namespace OAI

section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal
open Filter Set
open scoped Topology NNReal
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology ENNReal
open MeasureTheory Filter Set Metric
open scoped Topology Pointwise NNReal

namespace SharpIntegralFillings
universe u
section Geometry
variable (X : Type u) [MetricSpace X]

def IsCAT0 : Prop :=
  ∃ segment : X → X → ℝ → X,
    (∀ x y, segment x y 0 = x ∧ segment x y 1 = y) ∧
    (∀ x y s t, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      dist (segment x y s) (segment x y t) = |s - t| * dist x y) ∧
    (∀ o x y s t, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      dist (segment o x s) (segment o y t) ^ 2 ≤
        (s * dist o x - t * dist o y) ^ 2 +
          s * t * ((dist x y) ^ 2 - (dist o x - dist o y) ^ 2))

end Geometry

theorem IsCAT0.exists_squared_distance_convex
    {X : Type u} [MetricSpace X] (hX : IsCAT0 X) :
    ∃ segment : X → X → ℝ → X,
      (∀ x y, segment x y 0 = x ∧ segment x y 1 = y) ∧
      ∀ o y x t, t ∈ Icc (0 : ℝ) 1 →
        dist (segment o y t) x ^ 2 ≤
          (1 - t) * dist o x ^ 2 + t * dist y x ^ 2 -
            t * (1 - t) * dist o y ^ 2 := by
  obtain ⟨s, hs, _, hc⟩ := hX
  refine ⟨s, hs, ?_⟩
  intro o y x t ht
  have h := hc o y x t 1 ht (by simp)
  rw [(hs o x).2] at h
  convert h using 1
  ring

theorem IsCAT0.quadrilateral {X : Type u} [MetricSpace X] (hX : IsCAT0 X)
    (a b c d : X) :
    dist a c ^ 2 + dist b d ^ 2 ≤
      dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 := by
  obtain ⟨s, _, hs⟩ := hX.exists_squared_distance_convex
  have hb := hs a c b (1 / 2) (by norm_num)
  have hd := hs a c d (1 / 2) (by norm_num)
  have ht := dist_triangle b (s a c (1 / 2)) d
  have ht' : dist b d ^ 2 ≤
      (dist b (s a c (1 / 2)) + dist (s a c (1 / 2)) d) ^ 2 :=
    (sq_le_sq₀ dist_nonneg (add_nonneg dist_nonneg dist_nonneg)).mpr ht
  have hm := sq_nonneg (dist b (s a c (1 / 2)) - dist (s a c (1 / 2)) d)
  rw [dist_comm c b] at hb
  rw [dist_comm a d] at hd
  rw [dist_comm b (s a c (1 / 2))] at ht' hm
  nlinarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

end SharpIntegralFillings
end

end OAI
end
end

