module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Grouped.G034
public import OAI.Grouped.G012
public import OAI.Compact.P031
public import OAI.Grouped.G009
public import OAI.Grouped.G017
public import OAI.Compact.P015
public import OAI.Grouped.G027
public import OAI.Grouped.G030
public import OAI.Grouped.G033
public import OAI.Grouped.G015
public import OAI.Grouped.G025
public import OAI.Fused.B0364
public import OAI.Fused.B0342x0
public import OAI.Grouped.G029
public import OAI.Grouped.G011

@[expose] public section

-- CLEAN MODULE OAI.Computability.BorderVNP.DiagonalTaggedHistoryCatalog
section


/-! # Preserving a prepared catalog on the physical dense layout -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Catalog

open Cover Epoch

variable {D d r : ℕ} {P I : Type} [Fintype I] {bits : P → ℕ} {K : Type*}
    {S : Finset (HyperbolicHost I)} {h : ℝ} {p : PlacedPack D P bits K I d}

/-- Saving the live cable rows preserves catalog membership, the short
segment bound, and the chosen midpoint inequality at every active cable. -/
theorem PlacedAt.dense (hs : PlacedAt S h p) (number : p.pack.layout.Edge ↪ Fin r) :
    PlacedAt S h (p.dense number) where
  sites := hs.sites
  short c hc := by
    obtain ⟨a,rfl⟩ := (Packing.Names.denseSlot p.pack.layout number).surjective c
    rw [(p.dense_marks number a).1] at hc
    rw [(p.dense_endpoints number a).1, (p.dense_endpoints number a).2]
    exact hs.short a hc
  midpoint c hc := by
    obtain ⟨a,rfl⟩ := (Packing.Names.denseSlot p.pack.layout number).surjective c
    have ha := ((p.dense number).active_iff _).mp hc
    rw [(p.dense_marks number a).1, (p.dense_endpoints number a).1, (p.dense_endpoints number a).2] at ha
    rw [(p.dense_marks number a).2, (p.dense_endpoints number a).1, (p.dense_endpoints number a).2]
    exact hs.midpoint a ((p.active_iff a).mpr ha)

end Shortening.Catalog

end BorderVNP
end Computability
end OAI
end

-- CLEAN MODULE OAI.Compact.P099
section


-- ORIGINAL MODULE OAI.Fused.B0380x0
section


-- SOURCE OAI.Computability.BorderVNP.PackedBankInheritedCharges
section
/-! # Cumulative local resource charges of a chosen physical histogram

At a retained site we keep its prior syntax and private payload once and
reserve a slab for its old incident cable words and external ports. The
band ties use one equality per distinct live hook or retained cable at each
incident site. At a seed site we charge its frozen guard and box syntax, its
one-copy private table, and its multiplicity-dependent bank and visits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedBank

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep Shortening.SeedIntervals BankCharges
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Fixed contribution of a complete seed packet, its stored one-copy table,
its public record syntax and its resolved one-copy factor sweep. -/
noncomputable def staticLoad (first : Fin D × Bool) (v : TemplateSite e) :=
  wordCount e first v + guardNodes e first v + stored e v + sweepNodes e v

noncomputable def templateBound := ∑ u : Fin D × Bool, ∑ v : TemplateSite e, staticLoad e u v

private theorem staticLoad_le (first : Fin D × Bool) (v : TemplateSite e) :
    staticLoad e first v ≤ templateBound e :=
  (Finset.single_le_sum (fun i _ => Nat.zero_le (staticLoad e first i)) (Finset.mem_univ v)).trans
    (Finset.single_le_sum (fun u _ => Nat.zero_le (∑ i, staticLoad e u i)) (Finset.mem_univ first))

/-- Fixed per-epoch multiplier for all guard, table, staging and visit costs.
It is chosen before the field-valued packs, selected profile and tile test. -/
noncomputable def loadMultiplier := 1 + 1100 + templateBound e + (1 + BankCharges.bound e)

variable [NeZero D] {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
  {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

noncomputable abbrev G := (output e p bin perm positive first q).layout

/-- Only the retained and hook wires are joined to the prior or gathered bank.
On a cut self-loop the old table reads its source hook. The fixed profile-internal
cables already have ties in their frozen packets. -/
def gathered : (G e p bin perm positive first q).Site → (G e p bin perm positive first q).Edge → Prop
  | .inl old, .inl (.inr c) => p.layout.src c.val.1 ≠ old
  | _, .inl _ | _, .inr (.inl _) => True
  | _, .inr (.inr _) => False

/-- Every retained site inherits its previous static metadata once. Every
new site contributes its fixed table and packet. The tie allowance covers
one public equality guard and its serialized fields. -/
noncomputable def nextPrior (prior : p.layout.Site → ℕ) (v : (G e p bin perm positive first q).Site) :=
  Sum.elim prior (fun z : Σ _ : A, TemplateSite e => staticLoad e first z.2) v +
    1100 * tieRows (G e p bin perm positive first q) (gathered e p bin perm positive first q v) v

/-- Actual cumulative payload allowance. The prior site's area is carried
once. Its old cable and port words are staged once, and a new site's rectangular
bank and its expanded paid visits are charged at the selected multiplicity. -/
noncomputable def nextPayload (payload : p.layout.Site → ℕ) : (G e p bin perm positive first q).Site → ℕ
  | .inl old => payload old + (incidentWidth p.layout old + portWidth p.layout old)
  | .inr ⟨a,v⟩ => volume e (blocks p.layout bin perm m a) (q a).val v

private theorem oldSlab_le (prior payload : (G e p bin perm positive first q).Site → ℕ) (v : p.layout.Site) :
    incidentWidth p.layout v + portWidth p.layout v ≤
      localRecords (G e p bin perm positive first q) true prior payload (fun u => u = .inl v) := by
  let L := G e p bin perm positive first q
  let old : L.Site := .inl v
  have hw := output_incidentWidth_le e p bin perm positive first q v
  have hp := output_portWidth e p bin perm positive first q v
  apply (Nat.add_le_add hw hp.symm.le).trans
  have h := local_incidence_le L true prior payload old (fun _ => True) L.width bits
    (fun c => Nat.le_add_left _ 1) (fun t => Nat.le_add_left _ 1)
  let equiv : Inherited.Incident L old ≃ {c : L.Edge // True ∧ (L.src c = old ∨ L.dst c = old)} :=
    Equiv.subtypeEquivRight fun _ => ⟨fun hc => ⟨trivial,hc⟩,And.right⟩
  have he := Fintype.sum_equiv equiv (fun c => L.width c.val) (fun c => L.width c.val) (fun _ => rfl)
  refine (Nat.add_le_add_right he.le _).trans ?_
  convert! h using 1
  congr! 3

/-- Complete local history and payload on any region of an actual sewn output.
The right hand side uses the retained physical-record estimate for that very
histogram. In particular the multiplier is independent of the attained copy
counts, the number of sites and the cover level. -/
theorem output_load_le (ex : Bool) (prior payload : p.layout.Site → ℕ)
    (test : (G e p bin perm positive first q).Site → Prop) :
    localRecords (G e p bin perm positive first q) ex
        (nextPrior e p bin perm positive first q prior) (nextPayload e p bin perm positive first q payload) test ≤
      loadMultiplier e * localRecords (G e p bin perm positive first q) ex
        (Sum.elim prior (fun _ => 0))
        (Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2)) test := by
  let L := G e p bin perm positive first q
  let hist : L.Site → ℕ := Sum.elim prior (fun _ => 0)
  let pay : L.Site → ℕ := Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2)
  let newHist := nextPrior e p bin perm positive first q prior
  let newPay := nextPayload e p bin perm positive first q payload
  apply localRecords_of_singletons L ex hist pay newHist newPay
  intro v
  let M := localRecords L ex hist pay (fun u => u = v)
  have one : 1 ≤ M := one_le_siteRecords L ex hist pay v
  let rows := tieRows L (gathered e p bin perm positive first q v) v
  have row : rows ≤ M := tieRows_le L ex hist pay _ v
  have hrow := Nat.mul_le_mul_left 1100 row
  have hstatic := Nat.mul_le_mul_left (templateBound e) one
  rw [Nat.mul_one] at hstatic
  have hswap := exchange_site_records L ex hist pay newHist newPay v
  change _ + boxCost ex (hist v) (pay v) = M + boxCost ex (newHist v) (newPay v) at hswap
  change _ ≤ loadMultiplier e * M
  rw [loadMultiplier,Nat.add_mul,Nat.add_mul,Nat.add_mul,one_mul,Nat.add_mul,one_mul]
  rcases v with old | ⟨a,v⟩
  · cases ex with
    | false =>
      change _ + (prior old + 1) = M + (prior old + 1100*rows + 1) at hswap
      omega
    | true =>
      have hs : incidentWidth p.layout old + portWidth p.layout old ≤ M :=
        oldSlab_le e p bin perm positive first q hist pay old
      change _ + (prior old + (1+payload old)) =
        M + ((prior old+1100*rows)+(1+(payload old+(incidentWidth p.layout old+portWidth p.layout old)))) at hswap
      omega
  · have hs := staticLoad_le e first v
    cases ex with
    | false =>
      change _ + 1 = M + (staticLoad e first v+1100*rows+1) at hswap
      omega
    | true =>
      have ht := BankCharges.tile_le e p bin perm positive first q true prior payload
        (fun u => u = (.inr ⟨a,v⟩ : L.Site))
      have hv : sparse e v + volume e (blocks p.layout bin perm m a) (q a).val v ≤ BankCharges.bound e * M := by
        let site : L.Site := .inr ⟨a,v⟩
        let f := BankCharges.charge e p bin perm positive first q true
        have h := Finset.single_le_sum (fun z _ => Nat.zero_le (if z = site then f z else 0)) (Finset.mem_univ site)
        exact (by simpa only [testedWidth,ite_true] using h : f site ≤ testedWidth f (fun z => z = site)).trans ht
      change _ + (0+(1+bankUses e (blocks p.layout bin perm m a) (q a).val v)) =
        M + ((staticLoad e first v+1100*rows)+(1+volume e (blocks p.layout bin perm m a) (q a).val v)) at hswap
      omega

end Packing.InheritedBank

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankInheritedTieCount
section
/-! # Exact tie count at an inherited site of a selected crossing

Old incident cable–band pairs are in bijection with the live successor wires
read by the old table. A cut self-loop uses its source hook. Every attached
external port contributes one additional tie.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedBank

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep Shortening.SeedIntervals Inherited
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
  {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
  (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm) (v : p.layout.Site)

noncomputable abbrev L := (output e p bin perm positive first q).layout
noncomputable abbrev selected := (partition p.layout bin perm m).selected

/-- The live wire IDs tied to the inherited slab at this old site. -/
abbrev TiedWires := {c : (L e p bin perm positive first q).Edge //
  gathered e p bin perm positive first q (.inl v) c ∧
    ((L e p bin perm positive first q).src c = .inl v ∨ (L e p bin perm positive first q).dst c = .inl v)}

noncomputable def toTie (z : Incident p.layout v × Band D) :
    TiedWires e p bin perm positive first q v :=
  let wire := oldBandWire e p bin perm positive first q v z.1 z.2
  ⟨wire.val,by
    dsimp only [wire]
    unfold oldBandWire
    split
    · split
      · exact trivial
      · assumption
    · exact trivial,wire.property⟩

/-- Every distinct old cable–band pair names exactly one tied physical successor
wire at this site, including empty bands and the source side of a cut loop. -/
noncomputable def tiedWiresEquiv : (Incident p.layout v × Band D) ≃ TiedWires e p bin perm positive first q v := by
  apply Equiv.ofBijective (toTie e p bin perm positive first q v)
  constructor
  · intro s t h
    apply oldBandWire_injective e p bin perm positive first q v
    exact Subtype.ext (congrArg (fun z : TiedWires e p bin perm positive first q v => z.val) h)
  · rintro ⟨wire,hok,hat⟩
    rcases wire with (c | c) | c | z
    · have hs : p.layout.src c.val.1 = v := by
        rcases hat with hs | hd
        · exact Sum.inl.inj hs
        · cases hd
      refine ⟨(⟨c.val.1,Or.inl hs⟩,c.val.2),Subtype.ext ?_⟩
      have hmem : (c.val.1,c.val.2) ∈ selected (m := m) p bin perm := c.property
      simp only [toTie,oldBandWire,dite_eq_left hmem,dite_eq_left hs]
      rfl
    · have hd : p.layout.dst c.val.1 = v := by
        rcases hat with hd | h
        · exact Sum.inl.inj hd
        · cases h
      have hs : p.layout.src c.val.1 ≠ v := hok
      refine ⟨(⟨c.val.1,Or.inr hd⟩,c.val.2),Subtype.ext ?_⟩
      have hmem : (c.val.1,c.val.2) ∈ selected (m := m) p bin perm := c.property
      simp only [toTie,oldBandWire,dite_eq_left hmem,dite_eq_right hs]
      rfl
    · have hinc : p.layout.src c.val.1 = v ∨ p.layout.dst c.val.1 = v :=
        hat.imp Sum.inl.inj Sum.inl.inj
      refine ⟨(⟨c.val.1,hinc⟩,c.val.2),Subtype.ext ?_⟩
      have hmem : (c.val.1,c.val.2) ∉ selected (m := m) p bin perm := c.property
      simp only [toTie,oldBandWire,dite_eq_right hmem]
      rfl
    · exact False.elim hok

/-- Exact number of inherited band ties and external-port ties charged at the
old site, expressed in terms of its original local packet. -/
theorem old_tieRows [Fintype P] :
    tieRows (L e p bin perm positive first q) (gathered e p bin perm positive first q (.inl v)) (.inl v) =
      Fintype.card (Incident p.layout v) * Fintype.card (Band D) + Fintype.card {t : P // p.layout.attach t = v} := by
  let G := L e p bin perm positive first q
  let ports : {t : P // G.attach t = .inl v} ≃ {t : P // p.layout.attach t = v} :=
    Equiv.subtypeEquivRight fun _ => ⟨Sum.inl.inj,congrArg Sum.inl⟩
  have hw := Fintype.card_congr (tiedWiresEquiv e p bin perm positive first q v)
  rw [Fintype.card_prod] at hw
  exact congrArg₂ (· + ·) hw.symm (Fintype.card_congr ports)

end Packing.InheritedBank

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryDenseProgram
section
/-! # Adaptive physical histories with sorting before every cut

The system performs the actual dense-input step on every selected child
tuple. Saving the result under new sparse names is a distinct operation.
The tensor sum below retains the public histogram enumeration of this
two-sided use of stable cable rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Packing Shortening Shortening.Adaptive
open scoped Classical

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    (e : PaidIdentity K D m)
    (view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n))

/-- The physical choice type at a node, before storage in the adaptive state. -/
def Choice (i : Fin b) (c : Fin k → A i.val)
    (s : Stage m (B i) (depth (i.val+1)) (fun a => view i.val (c a))) := s.Index e

/-- The attained physical output before it is saved in the next state. -/
noncomputable def physicalOutput (i : Fin b) (c : Fin k → A i.val)
    (s : Stage m (B i) (depth (i.val+1)) (fun a => view i.val (c a)))
    (hist : Choice (B := B) e view i c s) :
    PlacedPack D (Port k P (i.val+1)) (width bits k (i.val+1)) K I (depth (i.val+1)) :=
  s.result e hist

/-- A finite-height state machine with dependent branch indices and a certified save. -/
structure StateProgram (A : ℕ → Type*) (k b : ℕ)
    (Action : ∀ (i : Fin b), (Fin k → A i.val) → Type*)
    (Index : ∀ i c, Action i c → Type*)
    (Saved : ∀ i c s, Index i c s → A (i.val+1) → Prop) where
  /-- The public operation for the given tuple of actual child states. -/
  stage : ∀ i c, Action i c
  /-- New state of each attained branch. -/
  advance : ∀ i c, Index i c (stage i c) → A (i.val+1)
  /-- Physical storage correctness on that branch. -/
  sound : ∀ i c q, Saved i c (stage i c) q (advance i c q)

/-- A stored pack has the tensor, charged length, and concentration of the actual output. -/
def Saved (i : Fin b) (c : Fin k → A i.val)
    (s : Stage m (B i) (depth (i.val+1)) (fun a => view i.val (c a)))
    (q : Choice (B := B) e view i c s) (x : A (i.val+1)) : Prop :=
  let y := physicalOutput (B := B) e view i c s q
  (∀ a, (view (i.val+1) x).pack.tensor a = y.pack.tensor a) ∧
    (view (i.val+1) x).length = y.length ∧ (view (i.val+1) x).concentration = y.concentration

/-- The finite-height adaptive state machine for physical cuts after input normalization. -/
abbrev Program := StateProgram A k b
  (fun (i : Fin b) (c : Fin k → A i.val) => Stage m (B i) (depth (i.val+1)) (fun a => view i.val (c a)))
  (Choice (B := B) e view) (Saved (B := B) e view)

namespace Program

variable {e view} (F : Program (B := B) e view)

/-- The saved state retains the physical successor tensor pointwise. -/
theorem tensor (i : Fin b) (c : Fin k → A i.val) (q : Choice (B := B) e view i c (F.stage i c)) :
    ∀ x, (view (i.val+1) (F.advance i c q)).pack.tensor x = ((F.stage i c).result e q).pack.tensor x :=
  (F.sound i c q).1

/-- The saved state retains the physical successor's charged length. -/
theorem length (i : Fin b) (c : Fin k → A i.val) (q : Choice (B := B) e view i c (F.stage i c)) :
    (view (i.val+1) (F.advance i c q)).length = ((F.stage i c).result e q).length :=
  (F.sound i c q).2.1

/-- The saved state retains the physical successor's midpoint concentration. -/
theorem concentration (i : Fin b) (c : Fin k → A i.val) (q : Choice (B := B) e view i c (F.stage i c)) :
    (view (i.val+1) (F.advance i c q)).concentration = ((F.stage i c).result e q).concentration :=
  (F.sound i c q).2.2

/-- Adaptive state transitions enumerate exactly the dense-input crossing choices. -/
noncomputable def system : System k b A where
  choose j hj c := ⟨(F.stage ⟨j,hj⟩ c).Index e,inferInstance,F.advance ⟨j,hj⟩ c⟩

/-- The step identity and the actual storage adapter prove the adaptive tensor invariant. -/
theorem exact : F.system.Exact (fun n a => (view n a).pack) := by
  intro j hj c x
  let i : Fin b := ⟨j,hj⟩
  apply ((F.stage i c).tensor_sum e x).trans
  exact Finset.sum_congr (congrArg (@Finset.univ ((F.stage i c).Index e)) (Subsingleton.elim _ _))
    fun q _ => (F.tensor i c q x).symm

/-- Reconstructing and summing every adaptive histogram on the sorted layouts computes
the tensor product of the original leaves with their original free ports. -/
theorem tensor_histories (n : ℕ) (hn : n ≤ b) (a : Leaves k (A 0) n) (x : Ports (width bits k n)) :
    (parallelLeaves (fun a => (view 0 a).pack) n a).tensor x =
      ∑ q, (view n ((F.system.layer n).state ((F.system.histories n hn a).term q))).pack.tensor x :=
  F.system.tensor_histories _ F.exact n hn a x

/-- Concrete sorted-layout program with an additional dense save of each attained output.
The second sort is purely a storage reindexing and does not change the first allocation. -/
noncomputable def ofDenseClosed
    (good : ∀ n, PlacedPack D (Port k P n) (width bits k n) K I (depth n) → Prop)
    (stage : ∀ (i : Fin b) (c : Fin k → Adaptive.Program.Prepared good i.val),
      Stage m (B i) (depth (i.val+1)) (fun a => (c a).val))
    (capacity : ∀ (i : Fin b) (c : Fin k → Adaptive.Program.Prepared good i.val), (stage i c).Index e → ℕ)
    (number : ∀ (i : Fin b) (c : Fin k → Adaptive.Program.Prepared good i.val) (q : (stage i c).Index e),
      ((stage i c).result e q).pack.layout.Edge ↪ Fin (capacity i c q))
    (closed : ∀ (i : Fin b) (c : Fin k → Adaptive.Program.Prepared good i.val) (q : (stage i c).Index e),
      good (i.val+1) (((stage i c).result e q).dense (number i c q))) :
    Program (B := B) e (fun n (a : Adaptive.Program.Prepared good n) => a.val) where
  stage := stage
  advance i c q := ⟨((stage i c).result e q).dense (number i c q),closed i c q⟩
  sound i c q := ⟨((stage i c).result e q).dense_tensor (number i c q),
    ((stage i c).result e q).dense_length (number i c q),
    ((stage i c).result e q).dense_concentration (number i c q)⟩

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryDenseCodec
section
/-! # Actual public histogram words on the sorted adaptive layouts -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open Cover Crossing Packing BankCircuit Shortening Shortening.Adaptive Physical
open scoped Classical

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Normalized.Program (B := B) e view) {w : ℕ → ℕ}

/-- Every sorted interval allocator can represent its matched block count in its public word. -/
def Fits (w : ℕ → ℕ) : Prop := ∀ i c a, (F.stage i c).matched a < 2^w i.val

/-- Counts measured before stable sorting suffice for the same word room. -/
theorem fits_of_counts (hm : 0 < m) (room : ∀ i c a, SeedIntervals.count
    (raw (fun j => view i.val (c j))).layout (F.stage i c).bin a < 2^w i.val) : F.Fits w := by
  intro i c a
  rw [Stage.matched_eq]
  exact (CombiningStep.blocks_le_donor _ _ _ hm a).trans_lt (room i c _)

/-- An accepted histogram on the sorted physical source names precisely one attained term. -/
noncomputable def indices (room : F.Fits w) (i : Fin b) (c : Fin k → A i.val) :
    {u : HistogramBits e (A := Seed I B depth i) (w i.val) // Accepted e (F.stage i c).matched u} ≃
      (F.system.choose i.val i.isLt c).Index :=
  branches e (F.stage i c).matched (room i c)

/-- The fixed-slot local encoder of the dense-before-cut system. -/
noncomputable def codec (room : F.Fits w) : Codec F.system (Pin I B depth e.count w) where
  word j h c q := (fields (B := B) (depth := depth) (I := I) (e := e) w ⟨j,h⟩).symm
    ((F.indices room ⟨j,h⟩ c).symm q).val
  injective j h c := (fields (B := B) (depth := depth) (I := I) (e := e) w ⟨j,h⟩).symm.injective.comp
    (Subtype.val_injective.comp (F.indices room ⟨j,h⟩ c).symm.injective)

/-- The static encoded count at every seed and identity term is the physical count used
by the selected replacement. This equality drives every successor serializer. -/
theorem word_count (room : F.Fits w) (i : Fin b) (c : Fin k → A i.val)
    (q : (F.system.choose i.val i.isLt c).Index) (a : Seed I B depth i) (t : Fin e.count) :
    (q a).val t = ParseBatchSort.value (fields (e := e) w i ((F.codec room).word i.val i.isLt c q) a t) := by
  let E := F.indices room i c
  let u := E.symm q
  have hq := branches_count e (F.stage i c).matched (room i c) u a t
  change (E u a).val t = _ at hq
  rw [show E u = q from E.apply_symm_apply q] at hq
  let f := fields (e := e) (B := B) (depth := depth) (I := I) w i
  change (q a).val t = ParseBatchSort.value (f (f.symm u.val) a t)
  rwa [f.apply_symm_apply]

/-- The exact image of the public count encoder is the predicate tested by the physical
bank circuit after the disjoint input cable rows are sorted. -/
theorem word_image (room : F.Fits w) (i : Fin b) (c : Fin k → A i.val) (g : Pin I B depth e.count w i.val → Bool) :
    (∃ q, g = (F.codec room).word i.val i.isLt c q) ↔
      Accepted e (F.stage i c).matched (fields (e := e) w i g) := by
  let E := F.indices room i c
  let f := fields (e := e) (B := B) (depth := depth) (I := I) w i
  constructor
  · rintro ⟨q,rfl⟩
    change Accepted e (F.stage i c).matched (f (f.symm (E.symm q).val))
    rw [f.apply_symm_apply]
    exact (E.symm q).property
  · intro h
    let u : {v // Accepted e (F.stage i c).matched v} := ⟨f g,h⟩
    refine ⟨E u,?_⟩
    change g = f.symm (E.symm (E u)).val
    rw [E.symm_apply_apply]
    exact (f.symm_apply_apply g).symm

/-- Local correctness of a checked physical pass is reduced to its real bank guard and
its physical row representation under the matching count values. No equality of layouts
from different interval orders is required. -/
theorem checked_local {W : ℕ → Type} [∀ j, Fintype (W j)] (room : F.Fits w)
    (rep : Represents A W) (steps : Steps k b W (Pin I B depth e.count w))
    (guard : ∀ (i : Fin b) (c : Fin k → A i.val) (y : Fin k → W i.val → Bool)
      (g : Pin I B depth e.count w i.val → Bool), (∀ j, rep i.val (y j) (c j)) →
      ((steps i.val i.isLt).eval (Sum.elim (fun p => y p.1 p.2) g) (.inr ()) = true ↔
        Accepted e (F.stage i c).matched (fields (e := e) w i g)))
    (rows : ∀ (i : Fin b) (c : Fin k → A i.val) (y : Fin k → W i.val → Bool)
      (g : Pin I B depth e.count w i.val → Bool) (q : (F.stage i c).Index e),
      (∀ j, rep i.val (y j) (c j)) →
      (∀ a t, (q a).val t = ParseBatchSort.value (fields (e := e) w i g a t)) →
      rep (i.val+1) ((steps i.val i.isLt).eval (Sum.elim (fun p => y p.1 p.2) g) ∘ Sum.inl)
        (F.advance i c q)) :
    LocalCorrect (F.codec room) rep steps where
  valid j h c y g hy := (guard ⟨j,h⟩ c y g hy).trans (F.word_image room ⟨j,h⟩ c g).symm
  next j h c y g q hy he := by
    subst g
    exact rows ⟨j,h⟩ c y _ q hy (F.word_count room ⟨j,h⟩ c q)

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenDenseEpoch
section
/-!
# The quantitative epoch for stable-order input sorting and physical storage

These are the actual histories of the publicly ordered allocator. Both
coordinates are taken on its true output networks, and the error term
uses the concentrations of those histories' K predecessor networks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Filter Topology Shortening Adaptive PlacedStep
open scoped Classical

universe u

variable {D m b k : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] {bits : P → ℕ}
variable {A : ℕ → Type u} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
variable {e : PaidIdentity K D m} {view : ∀ j, A j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}

namespace Program

variable (F : Program (B := B) e view)

/-- Physical length and concentration on the exact normalized histories. -/
noncomputable def batch : Batch k :=
  F.system.batch (fun j p => (view j p).length) (fun j p => (view j p).concentration)

/-- Each measured sorted child tuple and its actual saved histogram satisfy
the stage inequalities on the same node used in the tensor expansion. -/
theorem stageBounds {hk : 0 < k} {r V : ℝ} {C : Fin b → ℝ}
    (rows : ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e),
      let W := (∑ j, (view i.val (c j)).length) / k
      let X := childMaximum (fun j => view i.val (c j)) hk
      ((F.stage i c).result e q).length / k ≤ r*W + C i * (Real.sqrt k)⁻¹ * X + C i * V ∧
      ((F.stage i c).result e q).concentration / k ≤ C i * (W + (Real.sqrt k)⁻¹ * X)) :
    F.batch.StageBounds hk r V C := by
  intro i z
  let c := fun j => (F.system.layer i.val).state (z.1 j)
  let q : (F.stage i c).Index e := z.2.2
  change (view (i.val+1) (F.advance i c q)).length / k ≤ _ ∧
    (view (i.val+1) (F.advance i c q)).concentration / k ≤ _
  rw [F.length i c q,F.concentration i c q]
  exact rows i c q

end Program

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
      (∀ i c, Nonempty (Stage.Measurements (F.stage i c) hk h ν (u i) (v i))) →
      ∀ a : Leaves k (states 0) b,
      allLeaves (fun z => (view 0 z).length ≤ M * L ∧ (view 0 z).concentration ≤ M * (Cin/weight)) b a →
      ∀ q : (F.system.histories b le_rfl a).Index,
        let p := view b ((F.system.layer b).state ((F.system.histories b le_rfl a).term q))
        (A*p.length + weight*Cout*p.concentration) / (k : ℝ)^b ≤ M/2 + E*V := by
  obtain ⟨ν,hν,h,hh,calibrate⟩ := Stage.measured_rows (I := I) e hm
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
      (F.stage i c) (measure i c).some V (htiles i) q)
  have restricted := F.system.stageBounds_batchFrom W X test stage
  let t := (F.system.histories b le_rfl a).term q
  let node : T.Packs b := ⟨t,F.system.fromInputs_histories test b le_rfl a ha q⟩
  exact atK T M V hM hV (fun j _ z => (view j ((F.system.layer j).state z.val)).nonneg)
    restricted (fun z => z.property) node

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenDenseSiteHistory
section
/-!
# Exact terminal histograms after dense storage

A normalized program returns the publicly stored layout, with the same
external ports and valued tensor as the attained sorted crossing. Its
terminal history directly enumerates these stored networks. When storage
is a dense reindexing, their tracked midpoints remain canonical.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Cover Shortening Packing Adaptive
open scoped Classical

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] {bits : P → ℕ}
variable {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ} {e : PaidIdentity K D m}
variable {view : ∀ j, A j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}

omit [NeZero D] [Field K] in
/-- Saving the output in its sparse public slots preserves the canonical midpoint convention. -/
theorem canonical_dense {d rows : ℕ} (p : PlacedPack D P bits K I d)
    (slot : p.pack.layout.Edge ↪ Fin rows) (hc : p.canonical) : (p.dense slot).canonical := by
  intro e
  obtain ⟨x,rfl⟩ := (Names.denseSlot p.pack.layout slot).surjective e
  rw [(p.dense_marks slot x).2,(p.dense_endpoints slot x).1,(p.dense_endpoints slot x).2]
  exact hc x

namespace Program

variable (F : Program (B := B) e view)

/-- Histograms attained above this actual tuple of publicly ordered leaves. -/
abbrev Hist (flat : Fin (k^b) → A 0) := (F.system.histories b le_rfl (leavesEquiv k (A 0) b flat)).Index

/-- The terminal public state and its site placement, after the actual dense save. -/
noncomputable def terminal (flat : Fin (k^b) → A 0) (i : F.Hist flat) :=
  view b ((F.system.layer b).state ((F.system.histories b le_rfl (leavesEquiv k (A 0) b flat)).term i))

/-- All attained terminal layouts, flattened on the public free labels, preserve the full input tensor. -/
theorem terminal_tensor (flat : Fin (k^b) → A 0) (x : Ports fun z : Fin (k^b) × P => bits z.2) :
    (parallelPacks (fun i => (view 0 (flat i)).pack)).tensor x =
      ∑ i : F.Hist flat, (flattenPack b (F.terminal flat i).pack).tensor x :=
  F.system.tensor_flatHistories _ F.exact b le_rfl flat x

/-- A positive-stage saved state obtained by reindexing the selected sorted output
has the canonical midpoint used in the final rounded-width theorem. -/
theorem saved_canonical
    (slots : ∀ (j : Fin b) (c : Fin k → A j.val) (q : (F.stage j c).Index e),
      Σ r : ℕ, ((F.stage j c).result e q).pack.layout.Edge ↪ Fin r)
    (store : ∀ j c q, view (j.val+1) (F.advance j c q) =
      ((F.stage j c).result e q).dense (slots j c q).2)
    (j : Fin b) (c : Fin k → A j.val) (q : (F.stage j c).Index e) :
    (view (j.val+1) (F.advance j c q)).canonical := by
  exact (congrArg PlacedPack.canonical (store j c q)).mpr (canonical_dense _ _ (fun _ => rfl))

/-- Every attained final history has its canonical geometric midpoint if the last
state was saved by reindexing its true sorted profile. -/
theorem terminal_canonical (hb : 0 < b)
    (store : ∀ (j : Fin b) (c : Fin k → A j.val) (q : (F.stage j c).Index e),
      (view (j.val+1) (F.advance j c q)).canonical)
    (flat : Fin (k^b) → A 0) (i : F.Hist flat) : (F.terminal flat i).canonical := by
  cases b with
  | zero => omega
  | succ j =>
    let z := (F.system.histories (j+1) le_rfl (leavesEquiv k (A 0) (j+1) flat)).term i
    exact store ⟨j,z.2.1.down⟩ (fun a => (F.system.layer j).state (z.1 a)) z.2.2

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenDenseSiteCalibration
section
/-!
# Site potential and exact flat tensor on the publicly sorted histories

Calibrate the number of rounds before selecting their finite catalogs, and
the common fan-in after the catalogs and final motion multiplier are fixed.
The conclusion applies to any specified family of valid final site motions
on these very terminal networks. It can therefore use the motions computed
by the public rounding circuit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Epoch.Round Cover Shortening Adaptive Packing Catalog Filter
open scoped Classical Topology
attribute [local instance] portFintype

universe u

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {I : Type} [Fintype I]

/-- The site-to-site quantitative calibration on the dense public program.
Its width coefficient and initial move budget precede the height. Its error,
potential weight and fan-in follow the finite per-stage and final motion
constants. The bound uses the actual leaf maximum on the given input tuple. -/
theorem site_calibration (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ ν > (0:ℝ), ∃ H > (0:ℝ), ∀ L A : ℝ, 0 ≤ L → 0 ≤ A →
    ∃ b : ℕ, 0 < b ∧ ∀ {δ : ℝ} (hδ : 0 < δ) (B : Fin b → Type) [∀ i, Fintype (B i)]
      (u v : Fin b → ℝ) (Cout : ℝ), (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) → 0 ≤ Cout →
    ∃ weight > (0:ℝ), ∃ E > (0:ℝ), ∀ᶠ k : ℕ in atTop, ∃ hk : 0 < k,
    ∀ {P : Type} [Fintype P] {bits : P → ℕ} {states : ℕ → Type u} (depth : ℕ → ℕ)
      (view : ∀ j, states j → PlacedPack D (Port k P j) (width bits k j) K I (depth j))
      (F : Program (B := B) e view) (V : ℝ), 0 ≤ V →
      (∀ i : Fin b, (Fintype.card (I → Deck (depth (i.val+1)+1)) : ℝ) ≤ V) →
      (∀ i c, Nonempty (Stage.Measurements (F.stage i c) hk H ν (u i) (v i))) →
      ∀ (flat : Fin (k^b) → states 0) (sites : ∀ i, InitialSites (view 0 (flat i)) L hδ)
        {d cap : ℕ} (out : ∀ i : F.Hist flat, SiteOutput (F.terminal flat i) d L A Cout cap),
        (∀ i, (out i).routes.potential weight / (k : ℝ)^b ≤
          maximumLeaf hk id (fun j => (sites j).routes.potential weight)/2 + E*V) ∧
        ∀ x : Ports (fun z : Fin (k^b) × P => bits z.2),
          (parallelPacks (fun i => (sites i).pack)).tensor x =
            ∑ i : F.Hist flat, (flattenPack b (F.terminal flat i).pack).tensor x := by
  obtain ⟨ν,hν,H,hH,cal⟩ := exists_physical_epoch (I := I) e hm
  refine ⟨ν,hν,H,hH,?_⟩
  intro L A hL hA
  obtain ⟨b,hb,coeff⟩ := cal L A hL hA
  refine ⟨b,hb,?_⟩
  intro δ hδ B finite u v Cout hu hv hout
  obtain ⟨weight,hw,E,hE,late⟩ := coeff B u v (Fintype.card (Hop I L δ)) Cout hu hv (Nat.cast_nonneg _) hout
  refine ⟨weight,hw,E,hE,?_⟩
  filter_upwards [late] with k hk
  obtain ⟨hk,bound⟩ := hk
  refine ⟨hk,?_⟩
  intro P fp bits states depth view F V hV tiles measured flat sites d cap out
  let M := maximumLeaf hk id (fun j => (sites j).routes.potential weight)
  have hM : 0 ≤ M := by
    let i : Fin (k^b) := ⟨0,pow_pos hk _⟩
    obtain ⟨hn,hx⟩ := (sites i).routes.nonneg_width_concentration
    exact (add_nonneg hn (mul_nonneg hw.le hx)).trans (leaf_le_maximum hk id (fun j => (sites j).routes.potential weight) i)
  have initial (i : Fin (k^b)) : (view 0 (flat i)).length ≤ M*L ∧ (view 0 (flat i)).concentration ≤
      M*(Fintype.card (Hop I L δ)/weight) := by
    rw [(sites i).realizes]
    exact ((sites i).routes.initial_placed_bounds hδ hL hw (leaf_le_maximum hk id (fun j => (sites j).routes.potential weight) i)).2
  have est := bound depth view F M V hM hV tiles measured (leavesEquiv k (states 0) b flat)
    (allLeaves_of_flat _ b flat initial)
  refine ⟨?_,fun x => (input_tensor (fun j => view 0 (flat j)) sites x).trans (F.terminal_tensor flat x)⟩
  intro i
  apply le_trans _ (est i)
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold SiteRoutes.potential
  exact (add_le_add (out i).width_le (mul_le_mul_of_nonneg_left (out i).concentration_le hw.le)).trans_eq
    (by rw [mul_assoc]; rfl)

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenDenseTemplates
section
/-!
# Prepared geometry on the stable public cable order

Every possible sparse row embedding names the merged input before interval
allocation. A prepared stage returns its actual matched crossing, including
the given row capacity and names. The next relative catalog also survives
reindexing the attained output by the public storage directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Cover Shortening Packing Catalog
open scoped Classical

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K]
    {I P : Type} [Fintype I] {bits : P → ℕ} {e : PaidIdentity K D m}

/-- Finite geometric constants and motion tables at one publicly sorted stage. -/
structure StageTemplate (e : PaidIdentity K D m) (I : Type) [Fintype I] (hCap hSaving ν : ℝ)
    (S : Finset (HyperbolicHost I)) where
  /-- Relative bin names inside one tile. -/
  Bin : Type
  /-- All such names have a fixed finite enumeration. -/
  [finite : Fintype Bin]
  /-- The uniformly valid next list of relative sites. -/
  nextSites : Finset (HyperbolicHost I)
  /-- Hecke word cutoff for this round. -/
  word : ℕ
  /-- Lowest admissible output level. -/
  floor : ℕ
  /-- Bound for the normalized ideal bin mean. -/
  meanFactor : ℝ
  /-- Bound for the chosen whole-pack motion deviation. -/
  motionFactor : ℝ
  /-- Both quantitative coefficients are nonnegative. -/
  nonneg : 0 ≤ meanFactor ∧ 0 ≤ motionFactor
  /-- Realize the stage on any actual ordered input, with closure on every histogram. -/
  run : ∀ (d : ℕ), floor ≤ d → ∀ {k : ℕ} (hk : 0 < k) {P : Type} {bits : P → ℕ}
    (child : Fin k → PlacedPack D P bits K I (d+2*word)), (∀ i, PlacedAt S hCap (child i)) →
    ∀ (rows : ℕ) (slot : (raw child).layout.Edge ↪ Fin rows),
      ∃ s : Stage m Bin d child, s.rowCount = rows ∧ (∀ x, (s.slot x).val = (slot x).val) ∧
        Nonempty (Stage.Measurements s hk hSaving ν meanFactor motionFactor) ∧
        ∀ q : s.Index e, PlacedAt nextSites hCap (s.result e q)

attribute [instance] StageTemplate.finite

variable {hCap hSaving ν : ℝ}

/-- Ordered sequence of preparations, fixed before the fan-in and absolute level. -/
abbrev StagePath (b : ℕ) (e : PaidIdentity K D m) (I : Type) [Fintype I] (hCap hSaving ν : ℝ) :=
  Adaptive.PreparedPath b (StageTemplate e I hCap hSaving ν) (fun _ t => t.nextSites)

namespace StagePath

variable (path : StagePath b e I hCap hSaving ν)

/-- Cover level at stage j, including the final site-rounding drop. -/
def depth (last high j : ℕ) :=
  let word := fun i => (path.pattern i).word
  Adaptive.Levels.level word (high - Adaptive.Levels.totalDrop word last) last j

/-- A sufficient uniform starting depth for all rounds. -/
def threshold (last lastFloor : ℕ) :=
  Adaptive.Levels.totalDrop (fun i => (path.pattern i).word) last + (lastFloor + ∑ i, (path.pattern i).floor)

/-- The physical states, each accompanied by its prepared geometric validity. -/
abbrev State (P : Type) (bits : P → ℕ) (k last high j : ℕ) :=
  {p : PlacedPack D (Adaptive.Port k P j) (Adaptive.width bits k j) K I (path.depth last high j) //
    PlacedAt (path.catalog j) hCap p}

end StagePath

variable {d : ℕ} (p : PlacedPack D P bits K I d)

omit [NeZero D] [Field K] in
/-- Reindexing all cables at their public stored row preserves the geometric
input predicate, including every distinct charged midpoint and the common cap. -/
theorem placedAt_dense {S : Finset (HyperbolicHost I)} (hp : PlacedAt S hCap p)
    {rows : ℕ} (slot : p.pack.layout.Edge ↪ Fin rows) : PlacedAt S hCap (p.dense slot) := by
  let f := Names.denseSlot p.pack.layout slot
  refine ⟨hp.sites,?_,?_⟩
  · intro e he
    obtain ⟨x,rfl⟩ := f.surjective e
    have hs := p.dense_endpoints slot x
    have ha := (p.dense_marks slot x).1
    rw [hs.1,hs.2]
    exact hp.short x (ha ▸ he)
  · intro e he
    obtain ⟨x,rfl⟩ := f.surjective e
    have hs := p.dense_endpoints slot x
    have ha := p.dense_marks slot x
    obtain ⟨hc,hne⟩ := ((p.dense slot).active_iff _).mp he
    rw [hs.1,hs.2] at hne
    rw [ha.2,hs.1,hs.2]
    exact hp.midpoint x ((p.active_iff x).mpr ⟨ha.1 ▸ hc,hne⟩)

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenDensePath
section
/-!
# Installing a prepared program on the requested public row names

The input and saved-output directories supply their stable sparse row slots.
Any certificate carried by the selected measured stage, such as its exact
frame samples or a physical record bound, remains attached to that stage in
the program. All stored successor networks are the dense reindexing of the
particular profile reached in that public row order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Cover Shortening Packing Catalog
open scoped Classical

variable {D m b k : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {hCap hSaving ν : ℝ} {e : PaidIdentity K D m}

/-- A sparse public cable directory records the entire slot rectangle and the
stable occupied row of every real cable, including zero-width cables. -/
structure CableSlots {D : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} (p : Pack D P bits K) where
  /-- Total number of rows, including padding. -/
  rows : ℕ
  /-- The occupied row of each real cable. -/
  number : p.layout.Edge ↪ Fin rows

/-- Canonical finite slots when an external consumer does not prescribe a directory. -/
noncomputable def CableSlots.all {D : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} (p : Pack D P bits K) : CableSlots p :=
  ⟨Fintype.card p.layout.Edge,(Fintype.equivFin _).toEmbedding⟩

variable {S : Finset (HyperbolicHost I)}

/-- Move from the calculated input level of a stage to the level in its schedule. -/
theorem StageTemplate.atLevel (t : StageTemplate e I hCap hSaving ν S) {old next : ℕ}
    (he : old = next+2*t.word) (hf : t.floor ≤ next) (hk : 0 < k)
    (child : Fin k → PlacedPack D P bits K I old) (hc : ∀ i, PlacedAt S hCap (child i))
    (dir : CableSlots (raw child)) :
    ∃ s : Stage m t.Bin next child, s.rowCount = dir.rows ∧ (∀ x, (s.slot x).val = (dir.number x).val) ∧
      Nonempty (Stage.Measurements s hk hSaving ν t.meanFactor t.motionFactor) ∧
      ∀ q : s.Index e, PlacedAt t.nextSites hCap (s.result e q) := by
  subst old
  exact t.run next hf hk child hc dir.rows dir.number

namespace StagePath

variable (path : StagePath b e I hCap hSaving ν) (last high : ℕ)
variable (before : ∀ (i : Fin b) (c : Fin k → path.State P bits k last high i.val),
  CableSlots (raw (fun j => (c j).val)))
variable (after : ∀ (i : Fin b) (c : Fin k → path.State P bits k last high i.val)
  (s : Stage m (path.pattern i).Bin (path.depth last high (i.val+1)) (fun j => (c j).val))
  (q : s.Index e), CableSlots (s.result e q).pack)

/-- A program on the prepared levels and relative states of this exact path. -/
abbrev ProgramAt (P : Type) (bits : P → ℕ) (k last high : ℕ) :=
  Program (B := fun i => (path.pattern i).Bin) e (fun j (p : path.State P bits k last high j) => p.val)

set_option maxHeartbeats 1200000 in
/-- Install each selected measured stage along with any additional local
certificate. This chooses the stable input and storage directories before
reading the corresponding profile index. -/
theorem exists_program_with (hk : 0 < k)
    (cert : ∀ (i : Fin b) (c : Fin k → path.State P bits k last high i.val),
      Stage m (path.pattern i).Bin (path.depth last high (i.val+1)) (fun j => (c j).val) → Prop)
    (choose : ∀ (i : Fin b) (c : Fin k → path.State P bits k last high i.val),
      ∃ s : Stage m (path.pattern i).Bin (path.depth last high (i.val+1)) (fun j => (c j).val),
        s.rowCount = (before i c).rows ∧ (∀ x, (s.slot x).val = ((before i c).number x).val) ∧
        Nonempty (Stage.Measurements s hk hSaving ν (path.pattern i).meanFactor (path.pattern i).motionFactor) ∧
        cert i c s ∧ ∀ q : s.Index e, PlacedAt (path.pattern i).nextSites hCap (s.result e q)) :
    ∃ F : path.ProgramAt P bits k last high,
      (∀ i c, (F.stage i c).rowCount = (before i c).rows ∧ ∀ x, ((F.stage i c).slot x).val = ((before i c).number x).val) ∧
      (∀ i c, Nonempty (Stage.Measurements (F.stage i c) hk hSaving ν (path.pattern i).meanFactor (path.pattern i).motionFactor)) ∧
      (∀ i c, cert i c (F.stage i c)) ∧
      ∀ i c q, (F.advance i c q).val = ((F.stage i c).result e q).dense ((after i c (F.stage i c) q).number) := by
  choose s cap slot M extra closed using choose
  let good := fun j (p : PlacedPack D (Adaptive.Port k P j) (Adaptive.width bits k j) K I (path.depth last high j)) =>
    PlacedAt (path.catalog j) hCap p
  let size := fun i c q => (after i c (s i c) q).rows
  let number := fun i c q => (after i c (s i c) q).number
  have hc (i : Fin b) (c : Fin k → path.State P bits k last high i.val) (q : (s i c).Index e) :
      good (i.val+1) (((s i c).result e q).dense (number i c q)) := by
    change PlacedAt (path.catalog (i.val+1)) hCap _
    rw [path.next i]
    exact placedAt_dense _ (closed i c q) _
  exact ⟨Program.ofDenseClosed good s size number hc,fun i c => ⟨cap i c,slot i c⟩,M,extra,fun _ _ _ => rfl⟩

/-- A sufficient starting threshold supplies the calculated stage depths,
including the final site motion. -/
theorem levels_at_start (lastFloor : ℕ) (hh : path.threshold last lastFloor ≤ high) :
    path.depth last high 0 = high ∧
      lastFloor ≤ high - Adaptive.Levels.totalDrop (fun i => (path.pattern i).word) last ∧
      (∀ i : Fin b, (path.pattern i).floor ≤ path.depth last high (i.val+1)) ∧
      (∀ j, Fintype.card (I → Deck (path.depth last high j+1)) ≤ Fintype.card (I → Deck (high+1))) := by
  let w := fun i => (path.pattern i).word
  let l := high - Adaptive.Levels.totalDrop w last
  obtain ⟨hs,hl,hf⟩ := Adaptive.Levels.of_start w last lastFloor (fun i => (path.pattern i).floor) hh
  exact ⟨hs,hl,hf,fun j => (Adaptive.Levels.tiles_le_start w I l last j).trans_eq
    (congrArg (fun v => Fintype.card (I → Deck (v+1))) hs)⟩

end StagePath
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenDenseSiteInputs
section
/-!
# Initial site routes and terminal catalogs for publicly sorted epochs

The zero-stage state subdivides the given site route with its original
valued pack. Terminal catalog membership comes from the actually stored
successor, including the dense ordering of its saved cable directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.StagePath

open Crossing Cover Epoch Round Shortening Catalog Packing
open scoped Classical

variable {I : Type} [Fintype I] {D m b : ℕ} [NeZero D] {K : Type*} [Field K]
    {e : PaidIdentity K D m} {h H ν L : ℝ} (path : StagePath b e I h H ν)

/-- Each flat leaf of the sorted program starts at the given input pack and
site routes, with their exact original potential. -/
theorem initial_leaves (hh : 0 < h) :
    ∃ floor : ℕ, ∀ {k : ℕ} {P : Type} {bits : P → ℕ} (w : ℝ) last high,
    path.depth last high 0 = high → floor ≤ high+1 →
    path.catalog 0 = SiteRoutes.startingSites I L h →
    ∀ (input : Fin (k^b) → Pack D P bits K) (routes : ∀ i, SiteRoutes (input i) I high L),
      ∃ flat : Fin (k^b) → path.State P bits k last high 0,
      ∃ initial : ∀ i, InitialSites (flat i).val L hh,
        (∀ i, (initial i).pack = input i) ∧ (∀ i, (initial i).routes.potential w = (routes i).potential w) ∧
        ∀ i, HEq (initial i).routes (routes i) := by
  obtain ⟨floor,init⟩ := SiteRoutes.initial_placedAt (L := L) I hh
  refine ⟨floor,?_⟩
  intro k P bits w last high hstart hfloor hc input routes
  let before := path.depth last high 0
  let r (i) : SiteRoutes (input i) I before L := Adaptive.reindexRoutes hstart.symm (routes i)
  let f (i) : path.State P bits k last high 0 := ⟨(r i).initialPlacedPack hh,by
    rw [hc]
    exact init before (hfloor.trans_eq (congrArg (·+1) hstart.symm)) (r i)⟩
  exact ⟨f,fun i => ⟨input i,r i,rfl⟩,fun _ => rfl,fun i => Adaptive.reindexRoutes_potential _ _ w,
    fun i => Adaptive.reindexRoutes_heq _ _⟩

/-- The same finite segment catalog covers every attained stored terminal
state, uniformly before fan-in, absolute levels, input packs and histograms. -/
theorem terminal_catalog (hh : 2*h ≤ 1/4) :
    ∃ V : Set (SegmentType I), V.Finite ∧
      ∀ {k : ℕ} {P : Type} {bits : P → ℕ} (last high : ℕ)
        (F : path.ProgramAt P bits k last high)
        (flat : Fin (k^b) → path.State P bits k last high 0) (i : F.Hist flat),
        FitsCatalog (F.terminal flat i) V (1/4) := by
  obtain ⟨V,hV,h⟩ := finite_segments (path.catalog b).finite_toSet (2*h)
  refine ⟨V,hV,?_⟩
  intro k P bits last high F flat i
  let z := (F.system.histories b le_rfl (Adaptive.leavesEquiv k (path.State P bits k last high 0) b flat)).term i
  let state := (F.system.layer b).state z
  change FitsCatalog state.val V (1/4)
  intro c
  obtain ⟨act,distinct⟩ := (state.val.active_iff c.val).mp c.property
  have short := state.property.short _ act
  exact ⟨short.trans hh,h _ _ _ (state.property.sites _) (state.property.sites _) distinct short⟩

end PackedHistoryCircuit.Normalized.StagePath

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterTransmissionRouted
section
/-! # The complete native transmission and private tapes of a routed cube

The received data includes one checked declaration and the selector prefix
and crossing suffix of every strict row. Those prefixes fix the tuple of
selectors, hence also its greedy owners and the lengths of all their private
tapes. Every accepted collection of words has one routed physical assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.Assignment.Routed

open Physical Physical.NativeAssignments

variable {n d blocks b h K s : ℕ} {Team : Type*} [DecidableEq Team]
variable (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)

/-- The three physically observable components of a routed execution. -/
@[ext] structure Words (n d : ℕ) (Team : Type*) where
  /-- Public grouping coordinate and all claimed directional widths. -/
  declaration : LengthDeclaration n d
  /-- Each entire shared raw list, including its selector prefix. -/
  shared : Symbols d → List Bool
  /-- The private chronological bits of each executing team. -/
  tapes : Team → List Bool

/-- The true public lengths and least minimizing grouping coordinate of this selector tuple. -/
def trueDeclaration (b s : ℕ) (u : Packet n d blocks → Selector n K h) : LengthDeclaration n d :=
  (chosen b s u,subtotals itemRow (crossCount b s u) (chosen b s u))

/-- Encoding the full declaration, selector-bearing shared transmission and
all chronological team tapes of one routed assignment. -/
noncomputable def encode (q : NativeAssignments.Routed (b := b) (s := s) owners) : Words n d Team :=
  let i := chosen b s q.1
  let words := nativeWordsEquiv b s q.1 i (owners q.1) q.2
  ⟨trueDeclaration b s q.1,fun pair => commonSelectors q.1 i pair ++ (words.1 pair).val,
    fun t => (words.2 t).val⟩

/-- The mathematical payload read from the native declaration and full shared words. -/
def physicalShared (q : NativeAssignments.Routed (b := b) (s := s) owners) :
    DeclaredShared blocks b h K s (trueDeclaration b s q.1) :=
  ⟨⟨q.1,(passesLengths_iff ..).mpr rfl⟩,fun _ => rowCrossValue (supplies q.2) (fun z => lookup q.2 (.inl z))⟩

/-- Encoding uses exactly the physical selector and active crossing bits in every received row. -/
theorem encode_shared (q : NativeAssignments.Routed (b := b) (s := s) owners) :
    (encode owners q).shared = sharedWords (trueDeclaration b s q.1) (physicalShared owners q) := by
  funext pair
  exact congrArg (commonSelectors q.1 (chosen b s q.1) pair ++ ·)
    ((nativeWordsEquiv_shared q.2 pair).trans (commonCrossings_eq_keys ..))

/-- Checking the widths of the private words takes place after decoding the entire selector-bearing common input. -/
structure Accepts (b s : ℕ) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (words : Words n d Team) : Prop where
  /-- Native selector bounds, row lengths and declaration checks on all shared words. -/
  common : AcceptsShared blocks b h K s words.declaration words.shared
  /-- Actual private tape lengths in the dispatcher order of the unique decoded selectors. -/
  sizes : ∀ a : DeclaredShared blocks b h K s words.declaration, sharedWords words.declaration a = words.shared →
    ∀ t, (words.tapes t).length = (teamPrivateKeys b s a.1.val words.declaration.1 (owners a.1.val) t).length

/-- Physical encoding passes the real decoder and the team-tape length checks. -/
theorem encode_accepts (q : NativeAssignments.Routed (b := b) (s := s) owners) :
    Accepts b s owners (encode owners q) := by
  have he := encode_shared owners q
  have pass := sharedWords_accept _ (physicalShared owners q)
  constructor
  · exact he ▸ pass
  · intro a ha t
    have unique := (sharedWords_iff _ _).mp pass
    have eq := unique.unique (ha.trans he) (show sharedWords _ (physicalShared owners q) = _ from rfl)
    subst a
    exact (((nativeWordsEquiv b s q.1 (chosen b s q.1) (owners q.1)) q.2).2 t).property

theorem native_injective : Function.Injective (encode (b := b) (s := s) owners) := by
  rintro ⟨u,f⟩ ⟨v,g⟩ eq
  have hd : trueDeclaration b s u = trueDeclaration b s v := congrArg Words.declaration eq
  have hi := congrArg Prod.fst hd
  change chosen b s u = chosen b s v at hi
  have raw := congrArg Words.shared eq
  have prefixes (pair : Symbols d) : commonSelectors u (chosen b s u) pair = commonSelectors v (chosen b s u) pair := by
    let width := rowSelectorBits n d blocks K h (chosen b s u) (Sym2.mk pair.val.1 pair.val.2)
    have left : (commonSelectors u (chosen b s u) pair).length = width := commonSelectors_length ..
    have right : (commonSelectors v (chosen b s v) pair).length = width := by rw [← hi]; exact commonSelectors_length ..
    have bits := congrArg (List.take width) (congrFun raw pair)
    change (commonSelectors u (chosen b s u) pair ++ _).take width =
      (commonSelectors v (chosen b s v) pair ++ _).take width at bits
    have take {x y : List Bool} (hx : x.length = width) : (x++y).take width = x := hx ▸ List.take_append_length
    exact (take left).symm.trans (bits.trans ((take right).trans (congrArg (fun j => commonSelectors v j pair) hi.symm)))
  have uv := commonSelectors_injective (chosen b s u) prefixes
  subst v
  congr 1
  apply (nativeWordsEquiv b s u (chosen b s u) (owners u)).injective
  apply Prod.ext
  · funext pair
    apply Subtype.ext
    exact List.append_cancel_left (congrFun raw pair)
  · funext t
    exact Subtype.ext (congrFun (congrArg Words.tapes eq) t)

/-- A valid declaration with complete native lists and arbitrary proper-length
private tapes decodes to exactly one routed assignment, with the correct
selector-dependent owners even when both sides of a row are co-owned. -/
theorem accepts_iff_existsUnique (words : Words n d Team) :
    Accepts b s owners words ↔ ∃! q : NativeAssignments.Routed (b := b) (s := s) owners, encode owners q = words := by
  constructor
  · rcases words with ⟨decl,raw,tapes⟩
    intro ok
    obtain ⟨⟨⟨u,pass⟩,pay⟩,emit,_⟩ := (sharedWords_iff _ _).mp ok.common
    have canonical : decl = trueDeclaration b s u := (passesLengths_iff ..).mp pass
    subst decl
    let i := chosen b s u
    let cross : StrictCrossWords b s u i := fun p => rowCrossEquiv b s u i p (pay p)
    let localWords : TeamPrivateWords b s u i (owners u) :=
      fun t => ⟨tapes t,ok.sizes ⟨⟨u,pass⟩,pay⟩ emit t⟩
    let e := nativeWordsEquiv b s u i (owners u)
    let f := e.symm (cross,localWords)
    have ef : e f = (cross,localWords) := e.apply_symm_apply _
    have enc : encode owners (⟨u,f⟩ : NativeAssignments.Routed owners) =
        (⟨trueDeclaration b s u,raw,tapes⟩ : Words n d Team) := by
      apply Words.ext
      · rfl
      · funext p
        change commonSelectors u i p ++ ((e f).1 p).val = raw p
        rw [ef]
        exact congrFun emit p
      · funext t
        change ((e f).2 t).val = tapes t
        rw [ef]
    exact ⟨⟨u,f⟩,enc,fun q hq => native_injective owners (hq.trans enc.symm)⟩
  · rintro ⟨q,rfl,_⟩
    exact encode_accepts owners q

/-- Exact replacement of the routed first coordinate of the native cell evaluator
by the actual valid common transmissions and independent team tapes. -/
noncomputable def wordsEquiv (b s : ℕ) :
    NativeAssignments.Routed (b := b) (s := s) owners ≃ {z : Words n d Team // Accepts b s owners z} := by
  apply Equiv.ofBijective (fun q => ⟨encode owners q,encode_accepts owners q⟩)
  constructor
  · exact fun _ _ he => native_injective owners (congrArg Subtype.val he)
  · intro z
    obtain ⟨q,eq,_⟩ := (accepts_iff_existsUnique owners z.val).mp z.property
    exact ⟨q,Subtype.ext eq⟩

end Cube.Scatter.Assignment.Routed

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterTransmissionRoutedDispatch
section
/-! # Reading the complete routed transmission in the native callback order -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.Assignment.Routed

open Physical Physical.NativeAssignments

variable {n d blocks b h K s : ℕ} {Team : Type*} [DecidableEq Team]
variable (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
variable (code : Team ↪ ℕ) (layouts : Team → TeamRowPrepare.Layout) (packetBase singleBase : Team → ℕ)

/-- Chronological private word consumed by the native row dispatcher for this team. -/
def dispatchWord (q : NativeAssignments.Routed (b := b) (s := s) owners) (t : Team) : List Bool :=
  TeamRows.choices (layouts t) (TeamRows.wordOwner (code ∘ owners q.1))
    ((bankData q.2 (packetBase t) (singleBase t)).privateTapeAt (layouts t))

/-- The raw private part of the complete encoding equals the literal physical callback tape. -/
theorem encode_tapes (dims : ∀ t, (layouts t).d = d) (ids : ∀ t, (layouts t).teamID = code t)
    (q : NativeAssignments.Routed (b := b) (s := s) owners) :
    (encode owners q).tapes = dispatchWord owners code layouts packetBase singleBase q := by
  funext t
  exact nativeWordsEquiv_teamRows code q.2 t (layouts t) (dims t) (ids t) (packetBase t) (singleBase t)

/-- Literal observation of an execution at the common transmission and all private callback tapes. -/
def Realizes (q : NativeAssignments.Routed (b := b) (s := s) owners) (z : Words n d Team) : Prop :=
  trueDeclaration b s q.1 = z.declaration ∧
    sharedWords (trueDeclaration b s q.1) (physicalShared owners q) = z.shared ∧
    dispatchWord owners code layouts packetBase singleBase q = z.tapes

/-- Replacing the semantic coordinates by the exact row streams gives the same observable record. -/
theorem realizes_iff (dims : ∀ t, (layouts t).d = d) (ids : ∀ t, (layouts t).teamID = code t)
    (q : NativeAssignments.Routed (b := b) (s := s) owners) (z : Words n d Team) :
    Realizes owners code layouts packetBase singleBase q z ↔ encode owners q = z := by
  rw [Realizes,← encode_shared owners q,← encode_tapes owners code layouts packetBase singleBase dims ids q]
  change ((encode owners q).declaration = z.declaration ∧ _) ↔ _
  exact (Words.ext_iff (x := encode owners q) (y := z)).symm

/-- There is exactly one full routed assignment realizing the native shared
transmissions and actual private callbacks of a valid collection of tapes. -/
theorem accepts_iff_unique_dispatch (dims : ∀ t, (layouts t).d = d) (ids : ∀ t, (layouts t).teamID = code t)
    (z : Words n d Team) :
    Accepts b s owners z ↔ ∃! q, Realizes (b := b) (s := s) owners code layouts packetBase singleBase q z := by
  simp_rw [realizes_iff owners code layouts packetBase singleBase dims ids]
  exact accepts_iff_existsUnique owners z

/-- The inverse of the complete tape bijection gives the actual physical streams
and private callbacks and uniquely determines the routed evaluator input. -/
theorem recovered_dispatch (dims : ∀ t, (layouts t).d = d) (ids : ∀ t, (layouts t).teamID = code t)
    (z : {z : Words n d Team // Accepts b s owners z}) :
    let q := (wordsEquiv owners b s).symm z
    Realizes owners code layouts packetBase singleBase q z.val ∧
      ∀ q', Realizes owners code layouts packetBase singleBase q' z.val → q' = q := by
  intro q
  have eq : encode owners q = z.val := congrArg Subtype.val ((wordsEquiv owners b s).apply_symm_apply z)
  have ok := (realizes_iff owners code layouts packetBase singleBase dims ids q z.val).mpr eq
  exact ⟨ok,fun q' hq' => ((accepts_iff_unique_dispatch owners code layouts packetBase singleBase dims ids z.val).mp
    z.property).unique hq' ok⟩

/-- A raw broadcast whose decoded coordinate and dense rows supply a valid
transmission is the canonical binary broadcast of the recovered selectors. -/
theorem recovered_broadcast (z : {z : Words n d Team // Accepts b s owners z})
    (raw : Broadcast n d (declarationCap n d blocks b h s))
    (axis : readCode _ raw.1 = z.val.declaration.1.val)
    (rows : ∀ pair j, readCode _ (raw.2 pair j) = z.val.declaration.2 pair j) :
    let q := (wordsEquiv owners b s).symm z
    raw = broadcast b s q.1 := by
  intro q
  have eq : encode owners q = z.val := congrArg Subtype.val ((wordsEquiv owners b s).apply_symm_apply z)
  have decl : trueDeclaration b s q.1 = z.val.declaration := congrArg Words.declaration eq
  apply (passesBroadcast_iff ..).mp
  refine ⟨z.val.declaration.1,axis,?_⟩
  apply (passesLengths_iff ..).mpr
  change (z.val.declaration.1,fun pair j => readCode _ (raw.2 pair j)) = trueDeclaration b s q.1
  rw [decl]
  exact Prod.ext rfl (funext fun pair => funext (rows pair))

/-- A single decoded shared payload suffices to check the lengths of arbitrary
private tapes. Uniqueness of the common decoder transfers those lengths to
every possible witness in the definition of acceptance. -/
theorem accepts_of_decoded (z : Words n d Team) (a : DeclaredShared blocks b h K s z.declaration)
    (emits : sharedWords z.declaration a = z.shared)
    (sizes : ∀ t, (z.tapes t).length =
      (teamPrivateKeys b s a.1.val z.declaration.1 (owners a.1.val) t).length) : Accepts b s owners z := by
  have pass := emits ▸ sharedWords_accept z.declaration a
  refine ⟨pass,?_⟩
  intro a' emits' t
  have same := ((sharedWords_iff z.declaration z.shared).mp pass).unique emits' emits
  exact same ▸ sizes t

private theorem decoded_selector (q : NativeAssignments.Routed (b := b) (s := s) owners) {decl : LengthDeclaration n d}
    (a : DeclaredShared blocks b h K s decl) (declaration : decl = trueDeclaration b s q.1)
    (emits : sharedWords decl a = (encode owners q).shared) : a.1.val = q.1 := by
  subst decl
  have ok := sharedWords_accept _ (physicalShared owners q)
  have same := ((sharedWords_iff _ _).mp ok).unique (emits.trans (encode_shared owners q)) rfl
  exact congrArg (fun x => x.1.val) same

/-- An actual common decoder result and arbitrary proper-length private words
force exactly one complete routed assignment. Its selector tuple is precisely
the one decoded from the returned common RAM lists. -/
theorem unique_dispatch_of_decoded (dims : ∀ t, (layouts t).d = d) (ids : ∀ t, (layouts t).teamID = code t)
    (z : Words n d Team) (a : DeclaredShared blocks b h K s z.declaration)
    (emits : sharedWords z.declaration a = z.shared)
    (sizes : ∀ t, (z.tapes t).length =
      (teamPrivateKeys b s a.1.val z.declaration.1 (owners a.1.val) t).length) :
    ∃! q : NativeAssignments.Routed (b := b) (s := s) owners, q.1 = a.1.val ∧
      Realizes owners code layouts packetBase singleBase q z := by
  have ok := accepts_of_decoded owners z a emits sizes
  obtain ⟨q,real,unique⟩ := (accepts_iff_unique_dispatch owners code layouts packetBase singleBase dims ids z).mp ok
  have eq := (realizes_iff owners code layouts packetBase singleBase dims ids q z).mp real
  have sel := decoded_selector owners q a real.1.symm (emits.trans (congrArg Words.shared eq).symm)
  exact ⟨q,⟨sel.symm,real⟩,fun q' hq' => unique q' hq'.2⟩

end Cube.Scatter.Assignment.Routed

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFundedRawOwner
section
/-! # The registered owner on the exact routed declaration -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open BorderVNP.Cube Physical Scatter.Assignment

variable {n d blocks b h K s R cells : ℕ} {A : Type*} [Fintype A]
    {label : Fin cells → Label (n+1) d} {recv : A → Fin cells} {amount : A → ℕ}
    {decl : LengthDeclaration n d}

local notation3 (prettyPrint := false) "owns" =>
  greedyOwner (blocks:=blocks) (K:=K) (h:=h) R b s label recv amount

/-- Each original cell lies in the allocated range. The native owner selected
by its decoded label is the greedy owner of the routed selector's chosen axis
when the advertised declaration is the one spelled by that route. -/
theorem fundedOwnerOfRoute {q : NativeAssignments.Routed (b:=b) (s:=s) owns}
    (matched : (Routed.encode owns q).declaration=decl) (c : Fin cells) :
    (if hc : c.val<cells then
      TeamNative.owner R (declarationWeight blocks b K h decl label recv amount) (label ⟨c.val,hc⟩ decl.1).val
     else 0).val = (owns q.1 (label c (chosen b s q.1))).val := by
  simp only [dite_eq_left c.isLt,Fin.eta]
  have same : Routed.trueDeclaration b s q.1 = decl := matched
  exact (congrArg (fun d' : LengthDeclaration n d =>
    (TeamNative.owner R (declarationWeight blocks b K h d' label recv amount) (label c d'.1).val).val) same).symm

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0375x0
section


-- SOURCE OAI.Computability.BorderVNP.PackedBottomBoxLocality
section
/-! # Locality of the original repeated grid boxes

The public records access the private copy slabs and the following cable words.
Inside each immutable box, the original tests, selected-bit reports, relocation
checks and padding tests read relative lanes within the very same copy.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomRepeat

open Crossing Inherited CellSparse
open scoped Classical

variable {D qe qa : ℕ} {A : Type} [Fintype A] {width : A → ℕ}
variable (N : Network D A width) (edges : N.Edge ↪ Fin qe) (ports : A ↪ Fin qa) (v : N.Site)

theorem rowEnd (r : Row N v) :
    oneStart N edges ports v r + rowWidth N v r ≤ incoming N v := by
  cases r with
  | inl z => exact wireEnd_le N edges ports v z
  | inr z => exact portEnd_le N edges ports v z

theorem wideEnd (copies : ℕ) (r : Row N v) :
    wideStart N edges ports v copies r + copies * rowWidth N v r ≤ incoming (wide N copies) v := by
  cases r with
  | inl z => exact wireEnd_le (wide N copies) edges ports v z
  | inr z => exact portEnd_le (wide N copies) edges ports v z

private theorem copyBit_lt {copies stride i k : ℕ} (hi : i < copies) (hk : k < stride) :
    i*stride+k < copies*stride := by
  have h := Nat.mul_le_mul_right stride hi
  rw [Nat.succ_mul] at h
  omega

private theorem mapM_same {α β : Type} (xs : List α) (f g : α → Option β)
    (h : ∀ a ∈ xs, f a = g a) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.mapM_cons,h a List.mem_cons_self,ih fun b hb => h b (.tail _ hb)]

/-- Both sides of every strided incidence equality, and the complete ordered
list of observations from the repeated box, depend only on this site's bank. -/
theorem bornWith_local (copies capFine stride : ℕ) (box : List Factor)
    (fits : capFine + incoming N v ≤ stride) (localReads : ∀ f ∈ box, FactorWithin stride f) :
    (bornWith N edges ports v copies capFine stride box).Local := by
  let s := bornWith N edges ports v copies capFine stride box
  intro x y h
  have same (k) (hk : k < copies*stride+incoming (wide N copies) v) := h k hk
  have tiesEq : (∀ r ∈ s.rows,r.Valid s.boxes x) ↔ ∀ r ∈ s.rows,r.Valid s.boxes y := by
    have pass (b : ℕ → Bool) := (bornWith_rows_valid N edges ports v copies capFine stride box b).trans
      (ties_valid N edges ports v copies capFine stride [box] b)
    apply (pass x).trans
    apply Iff.trans _ (pass y).symm
    apply forall_congr'; intro r
    apply forall_congr'; intro i
    apply forall_congr'; intro k
    have he := rowEnd N edges ports v r
    have ha := copyBit_lt i.isLt (show capFine+oneStart N edges ports v r+k.val < stride by omega)
    have hw := wideEnd N edges ports v copies r
    have hb := copyBit_lt i.isLt k.isLt
    rw [same (i.val*stride+capFine+oneStart N edges ports v r+k.val) (by omega),
      same (copies*stride+wideStart N edges ports v copies r+i.val*rowWidth N v r+k.val) (by omega)]
  have obsEq : s.directory.observations x = s.directory.observations y := by
    unfold Directory.observations
    apply mapM_same
    intro occ ho
    rw [bornWith_occurrences] at ho
    obtain ⟨i,hi,hocc⟩ := List.mem_flatMap.mp ho
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hocc
    apply factor_agrees stride f (localReads f hf)
    intro k hk
    exact same _ ((copyBit_lt (List.mem_range.mp hi) hk).trans_le (Nat.le_add_right _ _))
  change s.observe x = s.observe y
  rw [Site.observe,Site.observe]
  by_cases hx : ∀ r ∈ s.rows,r.Valid s.boxes x
  · rw [ite_eq_left hx,ite_eq_left (tiesEq.mp hx),obsEq]
  · rw [ite_eq_right hx,ite_eq_right (mt tiesEq.mpr hx)]

/-- Relative reads below a smaller stride remain inside any containing stride. -/
theorem FactorWithin.mono {n m : ℕ} {f : Factor} (h : FactorWithin n f) (le : n ≤ m) :
    FactorWithin m f := by
  cases f with
  | truth | sign | gadget => exact fun k hk => (h k hk).trans_le le
  | unary => exact h.elim

end Packing.BottomRepeat

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports BottomRepeat Inherited
open scoped Classical

private theorem compare_within {n wire rel : ℕ} (hw : wire < n) (hr : rel < n) :
    FactorWithin n (compareUse wire rel) := by
  simp [FactorWithin,compareUse,hw,hr]

private theorem zero_within {n addr : ℕ} (h : addr < n) : FactorWithin n (GridPadding.zeroFactor addr) := by
  simp [FactorWithin,GridPadding.zeroFactor,h]

private theorem stage_within (n next : ℕ) (fs : List Factor) (room : next+count fs ≤ n)
    (fits : ∀ f ∈ fs, match f with | .unary wire _ => wire < n | _ => FactorWithin n f) :
    ∀ f ∈ stage next fs, FactorWithin n f := by
  induction fs generalizing next with
  | nil => simp [stage]
  | cons f fs ih =>
    obtain ⟨hhead,htail⟩ := List.forall_mem_cons.mp fits
    cases f with
    | unary wire tag =>
      simp only [count] at room
      exact List.forall_mem_cons.mpr ⟨compare_within hhead (by omega),ih _ (by omega) htail⟩
    | truth | sign | gadget =>
      exact List.forall_mem_cons.mpr ⟨hhead,ih _ room htail⟩

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ u : {u : N.Site // cell u = v}, Rule N u.val)
variable (capFine capReport : ℕ)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "fs" => GridBoxes.factors N cell v siteID edgeID portID rules
local notation "sz" => bottomStride (capFine+incoming G v) capReport
local notation "box" => stored N cell position pack width owner lane aligned siteID edgeID portID channelID
  groupID v rules capFine capReport

/-- The relocation and zero-padding checks alone use only the fine storage
and grouped inputs. A scalar bottom box can use this bound with no report slab. -/
theorem wiring_within (hf : GridBoxes.stride N cell v ≤ capFine) :
    ∀ f ∈ wiring N cell position pack width owner lane aligned edgeID portID channelID groupID v capFine,
      FactorWithin (capFine+incoming G v) f := by
  simp only [wiring,List.forall_mem_append]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro f h
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp h
    have hk := (publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID v k).isLt
    apply compare_within
    · exact (Nat.add_lt_add_left k.isLt _).trans_le (hf.trans (Nat.le_add_right _ _))
    · omega
  · intro f h
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
    have hlt := List.mem_range.mp hk
    apply zero_within
    omega
  · intro f h
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp h
    apply zero_within
    unfold channelAddress
    have hlt := (sourceOrder G channelID groupID v (.inl ⟨l.1,l.2⟩)).isLt
    omega

/-- Every actual immutable factor, including padding at privately unused
cable lanes, is relative and reads below the declared copy stride. -/
theorem stored_within (hf : GridBoxes.stride N cell v ≤ capFine) (hr : count fs ≤ capReport) :
    ∀ f ∈ box, FactorWithin sz f := by
  simp only [stored,List.forall_mem_append]
  have hspan : GridBoxes.stride N cell v ≤ sz := hf.trans (by unfold bottomStride; omega)
  refine ⟨⟨stage_within _ _ _ (by unfold bottomStride; omega) ?_,?_⟩,?_⟩
  · intro f h
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
    cases hru : rules u with
    | truth t =>
      change ∀ k ∈ List.ofFn (fun i => (GridBoxes.lane N cell v edgeID portID u
        ((Fintype.equivFin _).symm i)).val), k < sz
      intro k hk
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hk
      exact Fin.isLt _ |>.trans_le hspan
    | unary k tag => exact (GridBoxes.lane N cell v edgeID portID u k).isLt.trans_le hspan
  · intro f h
    exact (wiring_within N cell position pack width owner lane aligned edgeID portID channelID groupID
      v capFine hf f h).mono (Nat.le_add_right _ _)
  · intro f h
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
    have hlt := List.mem_range.mp hk
    apply zero_within
    unfold bottomStride
    omega

/-- The full program at a real routed bottom cell is an intrinsic local site
for every copy multiplicity, including an empty bundle. -/
theorem born_local (copies : ℕ) (hf : GridBoxes.stride N cell v ≤ capFine) (hr : count fs ≤ capReport) :
    (born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
      copies capFine capReport).Local :=
  bornWith_local G channelID groupID v copies capFine sz box (Nat.le_add_right _ _) <|
    stored_within N cell position pack width owner lane aligned siteID edgeID portID channelID groupID
      v rules capFine capReport hf hr

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomBoxCharges
section
/-! # The size of the complete original private grid box

Each fine site contributes one original factor. Relocation, zero padding and
report staging occupy linear space in the reserved copy slab. The one-copy
private packet is serialized only once. The visit count multiplies by the
number of actual copies.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomRepeat

open Crossing Inherited CellSparse
open scoped Classical

variable {D qe qa : ℕ} {A : Type} [Fintype A] {width : A → ℕ}
variable (N : Network D A width) (edges : N.Edge ↪ Fin qe) (ports : A ↪ Fin qa) (v : N.Site)
variable (copies capFine stride : ℕ) (box : List Factor)
local notation "s" => bornWith N edges ports v copies capFine stride box

/-- Only the public box reference creates a factor-sweep block. -/
theorem bornWith_blocks : (s).directory.blocks = [⟨0,copies,stride,box⟩] := by
  simp only [Site.directory,Site.rows,bornWith,List.reverse_singleton,List.flatten_cons,List.flatten_nil,
    List.append_nil,List.singleton_append,Directory.blocks,List.filterMap_cons,List.getD_eq_getElem?_getD,
    List.getElem?_cons_zero,Option.getD_some]
  congr 1
  apply List.filterMap_eq_nil_iff.mpr
  intro r hr
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hr
  rfl

/-- Every copy causes one visit to each factor, including all padding tests. -/
theorem bornWith_visits : (s).directory.visitCount = copies*box.length := by
  simp [Directory.visitCount,bornWith_blocks]

/-- One one-copy factor table and its header are stored for the whole bundle. -/
theorem bornWith_storedMass : Packet.storedMass (s).directory = 1+(box.map Factor.staticMass).sum := by
  simp [Packet.storedMass,Site.directory,bornWith]

/-- Exact sweep syntax mass of the sole repeat block. -/
theorem bornWith_boxMass : (s).directory.boxMass =
    5+box.length+(box.map (fun f => 10000*f.staticMass)).sum := by
  simp [Directory.boxMass,bornWith_blocks,sweepMass]
  omega

/-- The box reference and each real cable or port equality consume constant public syntax. -/
theorem bornWith_recordMass : (s).directory.recordMass = 1+1025*(1+Fintype.card (Row N v)) := by
  have hr : (ties N edges ports v copies capFine stride).map Record.guardMassBound =
      List.replicate (Fintype.card (Row N v)) 1024 := by
    simp [ties,List.map_map,Function.comp_def,tie,Record.guardMassBound]
  simp [Directory.recordMass,Site.directory,Site.rows,bornWith,Record.guardMassBound,hr,Nat.mul_add,Nat.mul_comm]
  omega

end Packing.BottomRepeat

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports BottomRepeat Inherited
open scoped Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ u : {u : N.Site // cell u = v}, Rule N u.val)
variable (capFine capReport : ℕ)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "sz" => bottomStride (capFine+incoming G v) capReport
local notation "box" => stored N cell position pack width owner lane aligned siteID edgeID portID channelID
  groupID v rules capFine capReport
local notation "sites" => Fintype.card {u : N.Site // cell u = v}
local notation "s" => born N cell position pack width owner lane aligned siteID edgeID portID channelID
  groupID v rules

include channelID groupID in
omit [Fintype P] in
theorem channelVolume :
    Fintype.card {q : Q // src q = v ∨ dst q = v} * H ≤ incoming G v := by
  let tag (l : GridPadding.LocalLane (N := N.cellNetwork cell position) (src := src) (dst := dst) (H := H) v) :
      InputLane G v := .inl ⟨l.1,l.2⟩
  have hinj : Function.Injective tag := by
    rintro ⟨q,i⟩ ⟨r,k⟩ e
    dsimp only [tag] at e
    cases Sum.inl.inj e
    rfl
  have h := Fintype.card_le_of_injective _ ((sourceOrder G channelID groupID v).injective.comp hinj)
  simpa only [GridPadding.LocalLane,Fintype.card_prod,Fintype.card_fin] using h

/-- Every fine site, including a selected source, occupies one factor. The
additional private rows fit within the copy capacity and its incident words. -/
theorem stored_length_le (hf : GridBoxes.stride N cell v ≤ capFine) :
    (box).length ≤ sites+sz := by
  have hp := (GridPadding.factors_length_le pack v
    (channelAddress (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v capFine)).trans
    (channelVolume N cell position width owner channelID groupID v)
  simp only [stored,wiring,List.length_append,stage_length,factors,List.length_map,siteList_length,
    fineTies,List.length_ofFn,fineZeros,List.length_range,reportZeros,bottomStride]
  change guessedSize N cell v + suppliedSize N cell v ≤ capFine at hf
  unfold GridBoxes.stride
  omega

private theorem stage_truth (next : ℕ) (rows : List Factor)
    (h : ∀ f ∈ rows, (∃ ws rs, f = .truth ws rs) ∨ ∃ i t, f = .unary i t) :
    ∀ f ∈ stage next rows, ∃ ws rs, f = .truth ws rs := by
  induction rows generalizing next with
  | nil => simp [stage]
  | cons f fs ih =>
    obtain ⟨hf,hs⟩ := List.forall_mem_cons.mp h
    rcases hf with ⟨ws,rs,rfl⟩ | ⟨i,t,rfl⟩
    · exact List.forall_mem_cons.mpr ⟨⟨ws,rs,rfl⟩,ih _ hs⟩
    · exact List.forall_mem_cons.mpr ⟨⟨_,_,rfl⟩,ih _ hs⟩

/-- Even the originally weighted source is represented here by a relative
Boolean comparison against its separately reported use bit. -/
theorem stored_truth : ∀ f ∈ box, ∃ ws rs, f = .truth ws rs := by
  simp only [stored,wiring,List.forall_mem_append]
  refine ⟨⟨stage_truth _ _ ?_,⟨⟨?_,?_⟩,?_⟩⟩,?_⟩
  · intro f hf
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hf
    cases h : rules u
    · exact Or.inl ⟨_,_,rfl⟩
    · exact Or.inr ⟨_,_,rfl⟩
  · intro f hf; obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hf; exact ⟨_,_,rfl⟩
  all_goals intro f hf; obtain ⟨k,_,rfl⟩ := List.mem_map.mp hf; exact ⟨_,_,rfl⟩

theorem bound_sum {α : Type} (xs : List α) (f : α → ℕ) (B : ℕ)
    (h : ∀ x ∈ xs, f x ≤ B) : (xs.map f).sum ≤ B*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hh := h x List.mem_cons_self
    have ht := ih fun a ha => h a (.tail _ ha)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

/-- Actual one-copy storage mass, expanded visit count, and private sweep mass,
charged to the same trivalent fine sites and their true work stride. -/
theorem born_charges (copies : ℕ) (hf : GridBoxes.stride N cell v ≤ capFine)
    (degree : ∀ u, Fintype.card (CellBox.Lane N u) ≤ 3) :
    let site := s copies capFine capReport
    Packet.storedMass site.directory ≤ 1+81*(sites+sz) ∧
      site.directory.boxMass ≤ 5+810001*(sites+sz) ∧ site.directory.visitCount ≤ copies*(sites+sz) := by
  have htable := born_tableBound N cell position pack width owner lane aligned siteID edgeID portID
    channelID groupID v rules copies capFine capReport degree
  have hl := stored_length_le N cell position pack width owner lane aligned siteID edgeID portID
    channelID groupID v rules capFine capReport hf
  have hmass (f) (h : f ∈ box) : f.staticMass ≤ 81 := by
    have ht := htable box List.mem_cons_self f h
    obtain ⟨ws,rs,rfl⟩ := stored_truth N cell position pack width owner lane aligned siteID edgeID
      portID channelID groupID v rules capFine capReport f h
    exact Nat.mul_le_mul (Nat.succ_le_succ ht.1) (Nat.succ_le_succ ht.2)
  have h1 := bound_sum box Factor.staticMass 81 hmass
  have h2 := bound_sum box (fun f => 10000*f.staticMass) 810000
    (fun f h => Nat.mul_le_mul_left 10000 (hmass f h))
  dsimp only
  change Packet.storedMass (bornWith G channelID groupID v copies capFine sz box).directory ≤ _ ∧ _
  rw [bornWith_storedMass]
  refine ⟨by omega,?_,?_⟩
  · change (bornWith G channelID groupID v copies capFine sz box).directory.boxMass ≤ _
    rw [bornWith_boxMass]
    omega
  · exact (bornWith_visits G channelID groupID v copies capFine sz box).le.trans (Nat.mul_le_mul_left _ hl)

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomBoxBits
section
/-! # The transmitted private bit string of an original grid site

The box body uses the actual scalar encoding consumed by the packet decoder.
All truth tables have bounded arity. All lane numbers are relative to one
copy, so neither the body nor the stored sidecar repeats with the bundle.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports BottomRepeat Inherited
open scoped Classical



/-- Public bit reservation for one box whose factor count and relative stride
are both at most the indicated capacity. -/
def bodyBudget (capacity : ℕ) : ℕ := (1+19*capacity)*(2*(max 8 capacity).size+2)

private theorem truth_words {ws : List ℕ} {rs : List Bool} (h : (Factor.truth ws rs).TableBound 8) :
    (Packet.factor (.truth ws rs)).length ≤ 19 := by
  obtain ⟨hw,hr⟩ := h
  simp [Packet.factor,Packet.vector]
  omega

private theorem body_words (fs : List Factor) (h : ∀ f ∈ fs,(Packet.factor f).length ≤ 19) :
    (Packet.fieldList Packet.factor fs).length ≤ 1+19*fs.length := by
  have hh : (fs.flatMap Packet.factor).length ≤ 19*fs.length := by
    induction fs with
    | nil => simp
    | cons f fs ih =>
      have hf := h f List.mem_cons_self
      have ht := ih fun a ha => h a (.tail _ ha)
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
      omega
  simp only [Packet.fieldList,List.length_cons]
  omega

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ u : {u : N.Site // cell u = v}, Rule N u.val)
variable (capFine capReport : ℕ)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "rows₀" => GridBoxes.factors N cell v siteID edgeID portID rules
local notation "sz" => bottomStride (capFine+incoming G v) capReport
local notation "box" => stored N cell position pack width owner lane aligned siteID edgeID portID channelID
  groupID v rules capFine capReport
local notation "sites" => Fintype.card {u : N.Site // cell u = v}


/-- Bound every actual key, table length, and scalar of the immutable one-copy
directory. The formerly weighted source tag is serialized in the sidecar. -/
theorem stored_factorFields (hf : GridBoxes.stride N cell v ≤ capFine) (hr : count rows₀ ≤ capReport)
    (degree : ∀ u, Fintype.card (CellBox.Lane N u) ≤ 3)
    : ∀ f ∈ box, Packet.FactorFields f (max 8 sz) := by
  have within := stored_within N cell position pack width owner lane aligned siteID edgeID portID
    channelID groupID v rules capFine capReport hf hr
  have tables := born_tableBound N cell position pack width owner lane aligned siteID edgeID portID
    channelID groupID v rules 0 capFine capReport degree
  intro f hm
  obtain ⟨ws,rs,rfl⟩ := stored_truth N cell position pack width owner lane aligned siteID edgeID
    portID channelID groupID v rules capFine capReport f hm
  have ht : (Factor.truth ws rs).TableBound 8 := tables box List.mem_cons_self _ hm
  have reads : ∀ k ∈ ws, k < sz := within (.truth ws rs) hm
  refine ⟨⟨⟨ht.1.trans (le_max_left ..),ht.2.trans (le_max_left ..)⟩,?_⟩,trivial⟩
  exact fun k hk => (reads k hk).le.trans (le_max_right ..)

/-- The true framed private body fits any public reservation derived from the
fine-site capacity plus the private per-copy stride. -/
theorem stored_body_bits (hf : GridBoxes.stride N cell v ≤ capFine) (hr : count rows₀ ≤ capReport)
    (degree : ∀ u, Fintype.card (CellBox.Lane N u) ≤ 3)
    (capacity : ℕ) (room : sites+sz ≤ capacity) :
    (Packet.Source.boxBody box).length ≤ bodyBudget capacity := by
  have hlen := (stored_length_le N cell position pack width owner lane aligned siteID edgeID portID
    channelID groupID v rules capFine capReport hf).trans room
  have htbl := born_tableBound N cell position pack width owner lane aligned siteID edgeID portID
    channelID groupID v rules 0 capFine capReport degree
  have hw := body_words box (fun f h => by
    obtain ⟨ws,rs,rfl⟩ := stored_truth N cell position pack width owner lane aligned siteID edgeID
      portID channelID groupID v rules capFine capReport f h
    exact truth_words (htbl box List.mem_cons_self _ h))
  have hfactors := stored_factorFields N cell position pack width owner lane aligned siteID edgeID
    portID channelID groupID v rules capFine capReport hf hr degree
  have fields := OAI.Computability.BorderVNP.CellSparse.Packet.small_list (U := max 8 capacity) Packet.factor box (hlen.trans (le_max_right ..))
    (fun f hm i hi => by
      have hh := OAI.Computability.BorderVNP.CellSparse.Packet.factor_fields f (hfactors f hm) i hi
      have hsz : sz ≤ capacity := (Nat.le_add_left _ _).trans room
      omega)
  apply (OAI.Computability.BorderVNP.CellSparse.Packet.scalar_records_le (Packet.fieldList Packet.factor box) (L := (max 8 capacity).size)
    (fun i hi => Nat.size_le_size (by have h := fields i hi; omega))).trans
  exact Nat.mul_le_mul_right _ (hw.trans (by omega))

/-- The actual site string with one fixed-width three-field sidecar entry per
weighted original factor has the promised width, independently of copy count. -/
theorem stored_description_bits (hf : GridBoxes.stride N cell v ≤ capFine) (hr : count rows₀ ≤ capReport)
    (degree : ∀ u, Fintype.card (CellBox.Lane N u) ≤ 3)
    (header capacity : ℕ) (room : sites+sz ≤ capacity) :
    header+(Packet.Source.boxBody box).length+
      (TallySidecar.bits header (positions (capFine+incoming G v) rows₀)).length ≤
      header+bodyBudget capacity+header*(1+3*capReport) :=
  TallySidecar.description_cap header (bodyBudget capacity) capReport _ _
    (stored_body_bits N cell position pack width owner lane aligned siteID edgeID portID channelID
      groupID v rules capFine capReport hf hr degree capacity room)
    (by simpa only [positions_length] using hr)

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomBoxValue
section
/-! # Summing the checked private guesses of a repeated original box

A private scalar factor reads a sign and an optional gadget position. The other
private rows and public incidence ties enforce the physical work layout. Once
these wiring checks pass, the free guesses are exactly the original fine wire
choices, independently in each copy.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

/-- The scalar attached to a single successful observation of the sparse evaluator. -/
def fieldEntry {K : Type*} [Field K] (values : ℕ → K) (obs : Bool × Option ℕ) : K :=
  (if obs.1 then -1 else 1) * obs.2.elim 1 values

/-- Multiplication of the individual signed entries implements the evaluator's
joint parity and product of selected scalars, including zero-valued scalars. -/
theorem fieldWeight_eq_prod {K : Type*} [Field K] (values : ℕ → K) (obs : List (Bool × Option ℕ)) :
    fieldWeight values obs = (obs.map (fieldEntry values)).prod := by
  induction obs with
  | nil => simp [fieldWeight]
  | cons o os ih =>
    rw [List.map_cons,List.prod_cons,← ih]
    have shift (b : Bool) : (os.map Prod.fst).foldl Bool.xor b =
        (b ^^ (os.map Prod.fst).foldl Bool.xor false) := by
      simpa only [Bool.xor_false] using
        (List.foldl_assoc (op := Bool.xor) (l := os.map Prod.fst) (a₁ := b) (a₂ := false))
    rcases o with ⟨b,g⟩
    cases b <;> cases g <;>
      cases h : (os.map Prod.fst).foldl Bool.xor false <;>
      simp [fieldWeight,fieldEntry,shift true,h]

end Packing.Inherited

namespace Packing.BottomRepeat

open Crossing CellSparse Inherited BottomReports
open scoped Classical

variable {R : Type*} [CommSemiring R]

theorem mapM_product {α β : Type*} (xs : List α) (read : α → Option β) (entry : β → R) :
    (xs.mapM read).elim 0 (fun os => (os.map entry).prod) =
      (xs.map (fun x => (read x).elim 0 entry)).prod := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    rw [List.map_cons,List.prod_cons,← ih]
    cases ha : read a <;> cases ht : as.mapM read <;>
      simp [List.mapM_cons,ha,ht,Option.pure_def]

/-- The product of the privately interpreted scalar factors for a single copy.
An absent row contributes zero. -/
def boxProduct (entry : (Bool × Option ℕ) → R) (fs : List Factor)
    (bank : ℕ → Bool) (stride c : ℕ) : R :=
  (fs.map (fun f => (f.observe bank (c*stride) c).elim 0 entry)).prod

variable {D qe qa : ℕ} {A : Type} [Fintype A] {width : A → ℕ}
variable (N : Network D A width) (edges : N.Edge ↪ Fin qe) (ports : A ↪ Fin qa) (v : N.Site)

/-- At any physical bank satisfying the public ties, the scalar read of the
actual private program is the product of the copy-local factor products. -/
theorem bornWith_product (copies capFine stride : ℕ) (box : List Factor)
    (bank : ℕ → Bool) (entry : (Bool × Option ℕ) → R)
    (ht : ∀ r ∈ ties N edges ports v copies capFine stride, r.Valid [box] bank) :
    ((bornWith N edges ports v copies capFine stride box).observe bank).elim 0
      (fun os => (os.map entry).prod) = ∏ c : Fin copies, boxProduct entry box bank stride c.val := by
  rw [Site.observe,ite_eq_left ((bornWith_rows_valid N edges ports v copies capFine stride box bank).mpr ht),
    Directory.observations,mapM_product,bornWith_occurrences]
  rw [List.map_flatMap,List.flatMap_def,List.prod_flatten]
  simp only [List.map_map,Function.comp_def]
  rw [Fin.prod_univ_def]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [boxProduct]

/-- Physical lane checks in all copies for a fixed choice of supplied inputs
and externally prescribed uses. -/
def WorkChecks (s : Slab) (copies : ℕ)
    (u : Fin copies → Fin s.supplied → Bool) (x : Fin copies → Fin s.incoming → Bool)
    (use : Fin copies → Fin s.used → Bool) (work : Fin (copies*s.stride) → Bool) : Prop :=
  ∀ c : Fin copies, s.Checks (fun j => if h : j < s.stride then work (finProdFinEquiv (c,⟨j,h⟩)) else false)
    (u c) (x c) (use c)

/-- The native bottom-site value reindexed by the original independent fine-wire
guesses. Public padding and the copy-local work checks come from the physical
wiring predicate. A wiring failure contributes zero even when all scalar factors
would otherwise have valid rows. -/
theorem bornWith_value_reindex (copies : ℕ) (s : Slab) (fs wiring : List Factor)
    (input : Fin (incoming (wide N copies) v) → Bool)
    (u : Fin copies → Fin s.supplied → Bool) (x : Fin copies → Fin s.incoming → Bool)
    (use : Fin copies → Fin s.used → Bool) (pad : Prop)
    (entry : (Bool × Option ℕ) → R)
    (neutral : ∀ f ∈ wiring, ∀ bank off copy o, f.observe bank off copy = some o → entry o = 1)
    (checked : ∀ work : Fin (copies*s.stride) → Bool,
      ((∀ r ∈ ties N edges ports v copies s.capFine s.stride,
        r.Valid [fs ++ wiring] (bits work input)) ∧ ∀ c : Fin copies, ∀ f ∈ wiring,
        (f.observe (bits work input) (c.val*s.stride) c.val).isSome = true) ↔
      WorkChecks s copies u x use work ∧ pad) :
    (bornWith N edges ports v copies s.capFine s.stride (fs ++ wiring)).value
      (fun os => (os.map entry).prod) input =
      if pad then ∑ g : Fin copies → Fin s.guessed → Bool,
        ∏ c : Fin copies, boxProduct entry fs
          (bits ((s.checkedGuessEquiv copies u x use g).val) input) s.stride c.val else 0 := by
  let site := bornWith N edges ports v copies s.capFine s.stride (fs ++ wiring)
  let P := WorkChecks s copies u x use
  let term := fun work : Fin (copies*s.stride) → Bool =>
    ∏ c : Fin copies, boxProduct entry fs (bits work input) s.stride c.val
  have point (work : Fin (copies*s.stride) → Bool) :
      (site.observe (bits work input)).elim 0 (fun os => (os.map entry).prod) =
      if P work ∧ pad then term work else 0 := by
    by_cases h : P work ∧ pad
    · obtain ⟨ht,hw⟩ := (checked work).mpr h
      rw [ite_eq_left h,bornWith_product N edges ports v copies s.capFine s.stride (fs ++ wiring)
        (bits work input) entry ht]
      apply Finset.prod_congr rfl
      intro c _
      simp only [boxProduct,List.map_append,List.prod_append]
      suffices h₁ : (wiring.map (fun f => (f.observe (bits work input) (c.val*s.stride) c.val).elim 0 entry)).prod = 1 by
        rw [h₁,mul_one]
      apply List.prod_eq_one
      intro y hy
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hy
      cases ho : f.observe (bits work input) (c.val*s.stride) c.val with
      | none => have bad := hw c f hf; simp [ho] at bad
      | some o => exact neutral f hf _ _ _ o ho
    · rw [ite_eq_right h]
      cases ho : site.observe (bits work input) with
      | none => rfl
      | some os =>
        have accepted : (site.observe (bits work input)).isSome = true := by rw [ho]; rfl
        have ha := (bornWith_accepts N edges ports v copies s.capFine s.stride
          (fs ++ wiring) (bits work input)).mp accepted
        exact (h ((checked work).mp ⟨ha.1,fun c f hf => ha.2 c.val c.isLt f (List.mem_append_right fs hf)⟩)).elim
  change (∑ work : Fin (copies*s.stride) → Bool,
    (site.observe (bits work input)).elim 0 (fun os => (os.map entry).prod)) = _
  simp_rw [point]
  by_cases hp : pad
  · simp only [hp,and_true,ite_true]
    rw [← Finset.sum_filter,Finset.sum_subtype (p := P) _ (fun _ => by simp) term]
    exact ((s.checkedGuessEquiv copies u x use).sum_comp (fun w => term w.val)).symm
  · simp [hp]

end Packing.BottomRepeat

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ne np qe qa : ℕ} (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)

/-- Every successful private fine tie, fine padding check or physical grid padding
check returns the positive sign and no gadget position. -/
theorem wiring_neutral (capFine : ℕ) (f : Factor)
    (hf : f ∈ wiring N cell position pack width owner lane aligned edgeID portID channelID groupID v capFine)
    (bank : ℕ → Bool) (off copy : ℕ) (o : Bool × Option ℕ) (ho : f.observe bank off copy = some o) :
    o = (false,none) := by
  simp only [wiring,List.mem_append,fineTies,List.mem_ofFn,fineZeros,List.mem_map,GridPadding.factors] at hf
  rcases hf with ((⟨k,rfl⟩ | ⟨k,_,rfl⟩) | ⟨k,_,rfl⟩)
  · rw [compareUse_observe] at ho
    split at ho <;> simp_all
  all_goals
    rw [GridPadding.observe_zero] at ho
    split at ho <;> simp_all

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteBottomGridFactors
section
/-! # Finite scalar table positions on the concrete fine grid slab

Each retained fine site stores the genuine finite field row IDs and the
physical within-cell guessed or supplied lane of every input bit. Zero is
a valid scalar entry, and a zero-input site still stores its one table row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.FiniteBottom

open Crossing CellSparse CellAddresses GridBoxes Inherited
open scoped BigOperators Classical

variable {D m n s : ℕ} {P C : Type} [Fintype P] {bits : P → ℕ}
  (N : Network D P bits) (cell : N.Site → C) (v : C)
  (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
  {F : Type*} [Field F] [Fintype F]

/-- Actual field scalar at an allocated finite table ID. -/
noncomputable def scalarValue (F : Type*) [Field F] [Fintype F] : ℕ → F :=
  FieldPowers.entry (Fintype.equivFin F).symm

/-- Encoding and reading a finite field element also recovers the value zero. -/
theorem scalarValue_code (a : F) : scalarValue F (Fintype.equivFin F a).val = a := by
  simp [scalarValue,FieldPowers.entry]

/-- Physical fine lanes in the exact order used by the little-endian row directory. -/
noncomputable def scalarAddresses (z : {i : N.Site // cell i = v}) : List ℕ :=
  List.ofFn fun i : Fin (Fintype.card (FieldDirectory.Lane N z.val)) =>
    (lane N cell v edgeID portID z ((Fintype.equivFin _).symm i)).val

/-- One immutable gadget factor for a fine site, storing the true field row IDs. -/
noncomputable def scalarFactor (T : N.Tables F) (z : {i : N.Site // cell i = v}) : Factor :=
  .gadget (scalarAddresses N cell v edgeID portID z) (FieldDirectory.rowIds N T z.val)

/-- The single-copy directory lists every retained fine site in physical site-name order. -/
noncomputable def scalarFactors (T : N.Tables F) : List Factor :=
  (siteList N cell v siteID).map (scalarFactor N cell v edgeID portID T)

omit [Field F] in
/-- Reading a sparse site selects exactly the row indexed by its current fine
lanes, at the supplied absolute offset and copy number. -/
theorem observe_scalarFactor (T : N.Tables F) (z : {i : N.Site // cell i = v})
    (bank : ℕ → Bool) (off copy : ℕ) :
    (scalarFactor N cell v edgeID portID T z).observe bank off copy =
      some (false,some (Fintype.equivFin F (CellBox.localRow N T z.val
        (fun l => bank (off+(lane N cell v edgeID portID z l).val)))).val) := by
  let wires := (scalarAddresses N cell v edgeID portID z).map (off+·)
  let j := word bank wires
  have len : wires.length = Fintype.card (FieldDirectory.Lane N z.val) := by
    simp [wires,scalarAddresses]
  have hj : j < 2^Fintype.card (FieldDirectory.Lane N z.val) := len ▸ word_bound bank wires
  have digit (l : FieldDirectory.Lane N z.val) :
      j.testBit (Fintype.equivFin (FieldDirectory.Lane N z.val) l).val =
        bank (off+(lane N cell v edgeID portID z l).val) := by
    have h := word_digit bank wires (Fintype.equivFin (FieldDirectory.Lane N z.val) l).val
      (len.symm ▸ (Fintype.equivFin _ l).isLt)
    simpa [wires,scalarAddresses,j] using h
  unfold scalarFactor Factor.observe
  change (FieldDirectory.rowIds N T z.val)[j]?.map _ = _
  rw [List.getElem?_eq_getElem (by simpa [FieldDirectory.rowIds] using hj)]
  simp only [FieldDirectory.rowIds,List.getElem_ofFn,Option.map_some,FieldDirectory.row,
    CellBox.localRow,digit]

omit [Field F] in
/-- The complete immutable scalar portion can never reject due to a missing field entry. -/
theorem scalarFactors_present (T : N.Tables F) (bank : ℕ → Bool) (off copy : ℕ) :
    ∀ f ∈ scalarFactors N cell v siteID edgeID portID T, (f.observe bank off copy).isSome = true := by
  intro f hf
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hf
  simp [observe_scalarFactor]

/-- Reading the encoded scalar at a copy's real bank position gives its original
table value on the concatenated fine guessed and supplied bits. -/
theorem read_scalarFactor (T : N.Tables F) (z : {i : N.Site // cell i = v}) (bank : ℕ → Bool) (off copy : ℕ)
    (g : Fin (guessedSize N cell v) → Bool) (x : Fin (suppliedSize N cell v) → Bool)
    (h : ∀ i : Fin (stride N cell v), bank (off+i.val) = copyBits N cell v g x i)
    (values : ℕ → F) (lookup : ∀ a : F, values (Fintype.equivFin F a).val = a) :
    ((scalarFactor N cell v edgeID portID T z).observe bank off copy).elim 0
      (fieldEntry values) =
      T z.val (fun e k => (wire N cell v edgeID portID z e k).elim g x)
        (fun p k => x (port N cell v edgeID portID z p k)) := by
  rw [observe_scalarFactor]
  simp only [fieldEntry, Bool.false_eq_true, ite_false, Option.elim_some, one_mul, lookup, CellBox.localRow]
  congr 1 <;> funext e k <;> rw [h] <;>
    simp only [GridBoxes.lane,copyBits,Equiv.symm_apply_apply,Sum.elim_inr]

omit [Fintype P] in
private theorem siteList_prod {Y : Type*} [CommMonoid Y] (f : {i : N.Site // cell i = v} → Y) :
    ((siteList N cell v siteID).map f).prod = ∏ i, f i := by
  let order := (Function.Embedding.subtype (fun i => cell i = v)).trans siteID
  let := LinearOrder.lift' order order.injective
  let e := (Fintype.orderIsoFinOfCardEq {i : N.Site // cell i = v} rfl).toEquiv
  change ((List.ofFn e).map f).prod = _
  rw [List.map_ofFn,List.prod_ofFn]
  exact e.prod_comp f

/-- Every fine site is visited once in the ordinary field product of an immutable copy. -/
theorem scalarFactors_product (T : N.Tables F) (bank : ℕ → Bool) (off copy : ℕ)
    (g : Fin (guessedSize N cell v) → Bool) (x : Fin (suppliedSize N cell v) → Bool)
    (h : ∀ i : Fin (stride N cell v), bank (off+i.val) = copyBits N cell v g x i)
    (values : ℕ → F) (lookup : ∀ a : F, values (Fintype.equivFin F a).val = a) :
    ((scalarFactors N cell v siteID edgeID portID T).map (fun f =>
      (f.observe bank off copy).elim 0 (fieldEntry values))).prod =
      CellAddresses.factor N cell v edgeID portID T g x := by
  rw [scalarFactors,List.map_map,siteList_prod]
  exact Finset.prod_congr rfl fun z _ => read_scalarFactor N cell v edgeID portID T z bank off copy g x h values lookup

end Packing.FiniteBottom

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomSiteForced
section
/-! # A passing original site has exactly its extracted fine wire assignment

The actual private truth tables supply the fine-to-public equalities and fine
padding tests. Public ties identify the copy-major staged inputs with the
true grouped cable and port slices. The supplemental rows identify the report
lanes with the compact external guesses. This derives the full work-slab
condition from the checked record interpreter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical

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
local notation "rows₀" => stored N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
local notation "s₀" => slab (H := H) (src := src) (dst := dst) N cell position width owner siteID edgeID portID v rules
local notation "birth" => born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
local notation "fineIndex" => publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID v

/-- Canonical single-copy public input read from the actual repeated cable or grouped
port in the current site's physical incidence suffix. -/
noncomputable def copyInput (copies stride : ℕ) (bank : ℕ → Bool) (i : Fin copies) (k : Fin (incoming G v)) : Bool :=
  bank (copies*stride+(sourceOrder (BottomRepeat.wide G copies) channelID groupID v
    (BottomRepeat.repeatInput G v copies i ((sourceOrder G channelID groupID v).symm k))).val)

local notation "slice₀" => copyInput (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v

/-- A real accepted original-box call satisfies every lane equation required by the
bijection from original fine wire guesses. The full private work-vector prefix and
current public suffix share the same site-local bank in this statement. -/
theorem accepted_checks (copies capFine capReport cursor : ℕ)
    (hf : GridBoxes.stride N cell v ≤ capFine) (hc : Fintype.card {u : N.Site // cell u = v} ≤ capReport)
    (bank : ℕ → Bool) (boxes : List (List Factor)) (i : Fin copies) :
    let s := s₀ capFine capReport hf hc
    let input := slice₀ copies s.stride bank i
    ((birth copies capFine capReport).observe bank).isSome = true →
    (∀ r ∈ reportRows 0 s.orig capReport copies cursor fs, r.Valid boxes bank) →
    s.Checks (fun k => bank (i.val*s.stride+k)) (fun k => input (fineIndex k)) input
      (fun k => bank (cursor+k.val*copies+i.val)) := by
  intro s input pass supplemental
  let raw := rows₀ capFine capReport
  have h := (BottomRepeat.bornWith_accepts G channelID groupID v copies capFine s.stride raw bank).mp pass
  have rowOK := h.2 i.val i.isLt
  have hs : s.stride = bottomStride s.orig capReport := rfl
  have sc : s.capFine = capFine := rfl
  have su : s.used = count fs := rfl
  have inputRead (j : Fin (incoming G v)) : bank (i.val*s.stride+capFine+j.val) = input j := by
    have hj := BottomRepeat.tie_reads G channelID groupID v copies capFine s.stride [raw] bank h.1 i
      ((sourceOrder G channelID groupID v).symm j)
    rw [(sourceOrder G channelID groupID v).apply_symm_apply] at hj
    exact hj
  have tiesOK : (fineTies N cell position pack width owner lane aligned edgeID portID channelID groupID v capFine).all
      (fun f => (f.observe bank (i.val*s.stride) i.val).isSome) = true := by
    apply List.all_eq_true.mpr
    intro f hm
    apply rowOK
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hm)))
  have zerosOK : (fineZeros (GridBoxes.stride N cell v) capFine).all
      (fun f => (f.observe bank (i.val*s.stride) i.val).isSome) = true := by
    apply List.all_eq_true.mpr
    intro f hm
    apply rowOK
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hm)))
  have hu := (fineTies_pass N cell position pack width owner lane aligned edgeID portID channelID groupID v
    capFine (i.val*s.stride) i.val bank).mp tiesOK
  have hz := (fineZeros_pass (GridBoxes.stride N cell v) capFine (i.val*s.stride) i.val bank).mp zerosOK
  have reports := (reportRows_valid bank boxes 0 s.orig capReport copies cursor fs s.reportFits).mp supplemental i.val i.isLt
  refine ⟨fun j => (hu j).trans (by simpa only [Nat.add_assoc] using inputRead (fineIndex j)),
    hz,fun j => by simpa only [sc,Nat.add_assoc] using inputRead j,?_,?_⟩
  · intro j
    have hj : j.val < count fs := j.isLt
    have hh := reports j.val (lt_of_lt_of_le hj s.reportFits)
    simpa only [hs,stageValue,ite_eq_left hj,Nat.zero_add,Nat.add_assoc] using hh
  · intro k hk
    have hc' : count fs ≤ capReport := s.reportFits
    have hk' : count fs+k < capReport := by change k < capReport-count fs at hk; omega
    have hh := reports (count fs+k) hk'
    simpa only [hs,su,stageValue,Nat.not_lt.mpr (Nat.le_add_right (count fs) k),ite_false,
      Nat.zero_add,Nat.add_assoc] using hh

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomScalarWiring
section
/-! # Canonical work assignments for original sites with field-valued factors

For scalar source boxes no weighted report region is needed. The same private
fine-to-public ties and padding factors still describe exactly the original
hidden wires and the true public grid padding predicate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ne np qe qa : ℕ} (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "ord" => sourceOrder G channelID groupID v
local notation "W" => wiring N cell position pack width owner lane aligned edgeID portID channelID groupID v
local notation "ft" => fineTies N cell position pack width owner lane aligned edgeID portID channelID groupID v
local notation "fineIndex" => publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID v
local notation "slice₀" => copyInput (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v

/-- Public original-box capacity in the scalar specialization. -/
noncomputable def scalarSlab (capFine : ℕ) (fit : GridBoxes.stride N cell v ≤ capFine) : Slab :=
  ⟨guessedSize N cell v,suppliedSize N cell v,capFine,incoming G v,0,0,fit,le_rfl⟩

local notation "s₀" => scalarSlab (src := src) (dst := dst) (H := H) N cell position width owner v

private theorem pairValue {m n : ℕ} (i : Fin m) (k : Fin n) :
    (finProdFinEquiv (i,k)).val = i.val*n+k.val := by change k.val+n*i.val = _; ac_rfl

omit [Fintype P] in
/-- The public repeated interval records pass exactly when the staged full-grid
incidence array equals every copy slice of the current grouped input. -/
theorem public_ties_iff (copies capFine stride : ℕ) (boxes : List (List Factor)) (bank : ℕ → Bool) :
    (∀ r ∈ BottomRepeat.ties G channelID groupID v copies capFine stride, r.Valid boxes bank) ↔
      ∀ i : Fin copies, ∀ j : Fin (incoming G v),
        bank (i.val*stride+capFine+j.val) = slice₀ copies stride bank i j := by
  constructor
  · intro hh i j
    have h := BottomRepeat.tie_reads G channelID groupID v copies capFine stride boxes bank hh i ((ord).symm j)
    rw [(ord).apply_symm_apply] at h
    exact h
  · intro h
    apply (BottomRepeat.ties_valid G channelID groupID v copies capFine stride boxes bank).mpr
    intro row i k
    rcases row with e | p
    · change Fin ((G).width e.val) at k
      have hh := h i (ord (.inl ⟨e,k⟩))
      simp only [copyInput,Equiv.symm_apply_apply,BottomRepeat.repeatInput,wireOrdinal G channelID groupID v e k,
        wireOrdinal (BottomRepeat.wide G copies) channelID groupID v e (finProdFinEquiv (i,k)),pairValue i k] at hh
      simpa only [BottomRepeat.oneStart,BottomRepeat.wideStart,BottomRepeat.rowWidth,Sum.elim_inl,Nat.add_assoc]
        using hh
    · change Fin (width p.val) at k
      have hh := h i (ord (.inr ⟨p,k⟩))
      simp only [copyInput,Equiv.symm_apply_apply,BottomRepeat.repeatInput,portOrdinal G channelID groupID v p k,
        portOrdinal (BottomRepeat.wide G copies) channelID groupID v p (finProdFinEquiv (i,k)),pairValue i k] at hh
      simpa only [BottomRepeat.oneStart,BottomRepeat.wideStart,BottomRepeat.rowWidth,Sum.elim_inr,Nat.add_assoc]
        using hh

/-- The exact public cable padding condition on a compact one-copy grouped input. -/
def publicPad (input : Fin (incoming G v) → Bool) : Prop :=
  ∀ q : {q : Q // src q = v ∨ dst q = v}, pack.ZeroPad q.val (fun k => input (ord (.inl ⟨q,k⟩)))

/-- The complete physical wiring and padding checks, with no report lanes, are
exactly the canonical hidden-wire extension and the channel padding test. -/
theorem nonreport_wiring_iff (copies capFine : ℕ) (fit : GridBoxes.stride N cell v ≤ capFine)
    (bank : ℕ → Bool) (boxes : List (List Factor)) :
    let s := s₀ capFine fit
    let input := slice₀ copies s.stride bank
    ( (∀ r ∈ BottomRepeat.ties G channelID groupID v copies capFine s.stride, r.Valid boxes bank) ∧
      ∀ i : Fin copies, ∀ f ∈ W capFine, (f.observe bank (i.val*s.stride) i.val).isSome = true) ↔
    ( (∀ i : Fin copies, s.Checks (fun j => bank (i.val*s.stride+j)) (fun k => input i (fineIndex k))
          (input i) Fin.elim0) ∧
      ∀ i : Fin copies, publicPad N cell position pack width owner channelID groupID v (input i)) := by
  intro s input
  let qAddr := channelAddress (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v capFine
  let Pad := GridPadding.factors pack v qAddr
  let Zero := fineZeros (GridBoxes.stride N cell v) capFine
  have pub := public_ties_iff (H := H) (src := src) (dst := dst) N cell position width owner channelID groupID
    v copies capFine s.stride boxes bank
  have sub (i : Fin copies) :
      (∀ f ∈ W capFine, (f.observe bank (i.val*s.stride) i.val).isSome = true) ↔
        ((ft capFine).all (fun f => (f.observe bank (i.val*s.stride) i.val).isSome) = true ∧
         Zero.all (fun f => (f.observe bank (i.val*s.stride) i.val).isSome) = true) ∧
         Pad.all (fun f => (f.observe bank (i.val*s.stride) i.val).isSome) = true := by
    simp only [wiring,List.forall_mem_append,List.all_eq_true,Zero,Pad,qAddr]
  have pd (i : Fin copies)
      (hpub : ∀ j : Fin (incoming G v), bank (i.val*s.stride+capFine+j.val) = input i j) :
      (Pad.all (fun f => (f.observe bank (i.val*s.stride) i.val).isSome)) = true ↔
        publicPad N cell position pack width owner channelID groupID v (input i) :=
    GridPadding.factors_pass pack v qAddr (fun q k => input i (ord (.inl ⟨q,k⟩))) bank (i.val*s.stride)
      i.val (fun l => by simpa only [qAddr,channelAddress,Nat.add_assoc] using hpub (ord (.inl ⟨l.1,l.2⟩)))
  rw [pub]
  constructor
  · rintro ⟨hp,hw⟩
    refine ⟨?_,fun i => (pd i (hp i)).mp ((sub i).mp (hw i)).2⟩
    intro i
    obtain ⟨⟨hu,hz⟩,_⟩ := (sub i).mp (hw i)
    have ft' := (fineTies_pass N cell position pack width owner lane aligned edgeID portID channelID groupID
      v capFine (i.val*s.stride) i.val bank).mp hu
    have hz' := (fineZeros_pass _ capFine (i.val*s.stride) i.val bank).mp hz
    refine ⟨fun k => (ft' k).trans (by simpa only [Nat.add_assoc] using hp i (fineIndex k)),hz',?_,
      fun j => Fin.elim0 j,fun k hk => (Nat.not_lt_zero k hk).elim⟩
    intro j
    change bank (i.val*s.stride+(capFine+j.val)) = input i j
    simpa only [Nat.add_assoc] using hp i j
  · rintro ⟨hc,hpad⟩
    have hp (i : Fin copies) (j : Fin (incoming G v)) : bank (i.val*s.stride+capFine+j.val) = input i j := by
      have hh := (hc i).2.2.1 j
      change bank (i.val*s.stride+(capFine+j.val)) = input i j at hh
      simpa only [Nat.add_assoc] using hh
    refine ⟨hp,?_⟩
    intro i
    apply (sub i).mpr
    refine ⟨⟨?_,(fineZeros_pass _ capFine (i.val*s.stride) i.val bank).mpr (hc i).2.1⟩,
      (pd i (hp i)).mpr (hpad i)⟩
    apply (fineTies_pass N cell position pack width owner lane aligned edgeID portID channelID groupID
      v capFine (i.val*s.stride) i.val bank).mpr
    intro j
    exact ((hc i).1 j).trans (by simpa only [Nat.add_assoc] using (hp i (fineIndex j)).symm)

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomScalarValue
section
/-! # Scalar contraction at a padded grouped bottom site

The two private padding ranges and the public incidence ties give a unique
extension of each tuple of fine wire guesses when the exterior grid padding
passes. The original scalar tables then read precisely their physical
fine-wire lanes in each copy.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical


variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ne np qe qa : ℕ} (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "W" => wiring N cell position pack width owner lane aligned edgeID portID channelID groupID v
local notation "fineIndex" => publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID v
local notation "slab₀" => scalarSlab (src := src) (dst := dst) (H := H) N cell position width owner v

/-- Read one copy's true incidence vector from the cable-major repeated public input. -/
noncomputable def scalarSlice (copies : ℕ) (input : Fin (incoming (BottomRepeat.wide G copies) v) → Bool)
    (i : Fin copies) (j : Fin (incoming G v)) : Bool :=
  input (sourceOrder (BottomRepeat.wide G copies) channelID groupID v
    (BottomRepeat.repeatInput G v copies i ((sourceOrder G channelID groupID v).symm j)))

local notation "slice₀" => scalarSlice (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v

/-- Pull back the true grouped input to the compact fine supplied lanes. -/
noncomputable def scalarFine (copies : ℕ) (input : Fin (incoming (BottomRepeat.wide G copies) v) → Bool)
    (i : Fin copies) (j : Fin (suppliedSize N cell v)) : Bool := slice₀ copies input i (fineIndex j)

local notation "fine₀" => scalarFine N cell position pack width owner lane aligned edgeID portID channelID groupID v

/-- The unique physical work prefix for a tuple of independent original fine-wire guesses. -/
noncomputable def scalarWork (copies capFine : ℕ) (fit : GridBoxes.stride N cell v ≤ capFine)
    (input : Fin (incoming (BottomRepeat.wide G copies) v) → Bool)
    (g : Fin copies → Fin (guessedSize N cell v) → Bool) :
    Fin (copies*(slab₀ capFine fit).stride) → Bool :=
  ((slab₀ capFine fit).checkedGuessEquiv copies (fine₀ copies input) (slice₀ copies input) (fun _ => Fin.elim0) g).val

local notation "work₀" => scalarWork N cell position pack width owner lane aligned edgeID portID channelID groupID v

private theorem pair_value {a b : ℕ} (i : Fin a) (j : Fin b) :
    (finProdFinEquiv (i,j)).val = i.val*b+j.val := by change j.val+b*i.val = _; ac_rfl

theorem work_bit {a b d : ℕ} (work : Fin (a*b) → Bool) (input : Fin d → Bool) (i : Fin a) (k : Fin b) :
    bits work input (i.val*b+k.val) = work (finProdFinEquiv (i,k)) := by
  rw [← pair_value i k]
  exact bits_left work input _

theorem checked_lane (s : Slab) (b : ℕ) (u : Fin b → Fin s.supplied → Bool)
    (x : Fin b → Fin s.incoming → Bool) (use : Fin b → Fin s.used → Bool)
    (g : Fin b → Fin s.guessed → Bool) (i : Fin b) (k : Fin s.stride) :
    ((s.checkedGuessEquiv b u x use g).val) (finProdFinEquiv (i,k)) =
      s.complete (g i) (u i) (x i) (use i) k := by
  change s.complete _ _ _ _ _ = _
  simp only [Equiv.symm_apply_apply]

/-- The actual physical fine-wire read on the canonical extended work bank equals
the one-copy fine assignment used by the source site's own local factors. -/
theorem scalarWork_fine (copies capFine : ℕ) (fit : GridBoxes.stride N cell v ≤ capFine)
    (input : Fin (incoming (BottomRepeat.wide G copies) v) → Bool)
    (g : Fin copies → Fin (guessedSize N cell v) → Bool) (i : Fin copies)
    (k : Fin (GridBoxes.stride N cell v)) :
    bits (work₀ copies capFine fit input g) input (i.val*(slab₀ capFine fit).stride+k.val) =
      copyBits N cell v (g i) (fine₀ copies input i) k := by
  let s := slab₀ capFine fit
  have hfit : GridBoxes.stride N cell v ≤ s.stride := by
    change _ ≤ (capFine+incoming G v)+0
    omega
  let j : Fin s.stride := ⟨k.val,k.isLt.trans_le hfit⟩
  rw [work_bit (work₀ copies capFine fit input g) input i j]
  refine (checked_lane s copies (fine₀ copies input) (slice₀ copies input) (fun _ => Fin.elim0) g i j).trans ?_
  obtain ⟨z,rfl⟩ := finSumFinEquiv.surjective k
  rcases z with a | b
  · simp only [copyBits,Equiv.symm_apply_apply,Sum.elim_inl]
    change (s.complete _ _ _ _ ⟨a.val,_⟩) = _
    have ha : a.val < s.guessed := a.isLt
    simp only [Slab.complete,dite_eq_left ha]
    rfl
  · simp only [copyBits,Equiv.symm_apply_apply,Sum.elim_inr]
    change s.complete _ _ _ _ ⟨s.guessed+b.val,_⟩ = _
    have hb : b.val < s.supplied := b.isLt
    simp only [Slab.complete,Nat.not_lt.mpr (Nat.le_add_right s.guessed b.val),dite_false,
      dite_eq_left (Nat.add_lt_add_left hb s.guessed),Nat.add_sub_cancel_left]
    rfl

/-- The physical scalar site, with one immutable fine table list and the real
fine ties, zeroes and public cable padding, computes the product over copies
summed over independent original wire guesses. -/
theorem scalarBox_value {R : Type*} [CommSemiring R] (copies capFine : ℕ) (fit : GridBoxes.stride N cell v ≤ capFine)
    (fs : List Factor) (entry : (Bool × Option ℕ) → R) (neutral : entry (false,none) = 1)
    (input : Fin (incoming (BottomRepeat.wide G copies) v) → Bool) :
    let s := slab₀ capFine fit
    (BottomRepeat.bornWith G channelID groupID v copies capFine s.stride (fs ++ W capFine)).value
      (fun os => (os.map entry).prod) input =
      if ∀ i, publicPad N cell position pack width owner channelID groupID v (slice₀ copies input i) then
        ∑ g : Fin copies → Fin (guessedSize N cell v) → Bool,
        ∏ c : Fin copies, BottomRepeat.boxProduct entry fs (bits (work₀ copies capFine fit input g) input) s.stride c.val
      else 0 := by
  intro s
  refine (BottomRepeat.bornWith_value_reindex G channelID groupID v copies s fs (W capFine) input
    (fine₀ copies input) (slice₀ copies input) (fun _ => Fin.elim0)
    (∀ i, publicPad N cell position pack width owner channelID groupID v (slice₀ copies input i))
    entry ?_ ?_).trans ?_
  · intro f hf bank off copy o ho
    rw [wiring_neutral N cell position pack width owner lane aligned edgeID portID channelID groupID v
      capFine f hf bank off copy o ho,neutral]
  · intro work
    have h := nonreport_wiring_iff N cell position pack width owner lane aligned edgeID portID channelID groupID v
      copies capFine fit (bits work input) [fs ++ W capFine]
    have hs : copyInput (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v
        copies s.stride (bits work input) = slice₀ copies input := by
      funext i k
      apply bits_right
    dsimp only at h
    rw [hs] at h
    apply h.trans
    apply and_congr_left
    intro _
    apply forall_congr'
    intro c
    let read₁ := fun j => bits work input (c.val*s.stride+j)
    let read₂ := fun j => if hk : j < s.stride then work (finProdFinEquiv (c,⟨j,hk⟩)) else false
    refine (s.checks_iff read₁ (fine₀ copies input c) (slice₀ copies input c) Fin.elim0).trans
      (Iff.trans ?_ (s.checks_iff read₂ (fine₀ copies input c) (slice₀ copies input c) Fin.elim0).symm)
    have he : (fun k : Fin s.stride => bits work input (c.val*s.stride+k.val)) =
        fun k => if hk : k.val < s.stride then work (finProdFinEquiv (c,⟨k.val,hk⟩)) else false := by
      funext k
      simp only [k.isLt,dite_true,Fin.eta]
      exact work_bit work input c k
    exact Iff.of_eq (congrArg (s.Lanes (fine₀ copies input c) (slice₀ copies input c) Fin.elim0) he)
  · split_ifs <;> rfl

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomReportAcceptance
section
/-! # Exact acceptance of an original weighted box and its report supplement

The local native reader and the sparse use links accept precisely the original
fine guards on the completed work assignment and the public channel zero tests.
This statement treats every false use and every unused lane explicitly.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical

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
local notation "ord" => sourceOrder G channelID groupID v
local notation "fs" => GridBoxes.factors N cell v siteID edgeID portID rules
local notation "rows₀" => stored N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
local notation "s₀" => slab (H := H) (src := src) (dst := dst) N cell position width owner siteID edgeID portID v rules
local notation "birth" => born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
local notation "fineIndex" => publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID v
local notation "slice₀" => copyInput (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v
local notation "padAddr" => channelAddress (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v
local notation "Pad" => publicPad N cell position pack width owner channelID groupID v

omit [Fintype C] in
private theorem namedPass (bank : ℕ → Bool) (boxes : List (List Factor)) (use : Port → Bool)
    (copies stride next cursor : ℕ) (i : Fin copies)
    (linksPass : ∀ r ∈ links 0 stride copies cursor (sidecar next fs), r.Valid boxes bank)
    (names : NamedAt bank use copies i.val cursor (sidecar next fs)) :
    (∀ f ∈ stage next fs, (f.observe bank (i.val*stride) i.val).isSome = true) ↔
      ∀ w : {u : N.Site // cell u = v}, (rules w).passes
        (fun l => bank (i.val*stride+(GridBoxes.lane N cell v edgeID portID w l).val)) use = true := by
  have hh := staged_grid_reads N cell v siteID edgeID portID rules bank boxes use 0 stride copies
    i.val next cursor i.isLt linksPass names
  simp only [Nat.zero_add] at hh
  let pred := fun (a : Option (Bool × Option ℕ)) => a.isSome = true
  have hp := congrArg (fun xs => ∀ x ∈ xs, pred x) hh
  simp only [List.forall_mem_map,pred,mem_siteList,forall_true_left] at hp
  rw [hp]
  apply forall_congr'
  intro w
  cases he : (rules w).passes (fun l => bank (i.val*stride+(GridBoxes.lane N cell v edgeID portID w l).val)) use <;>
    simp

/-- Reading the immutable staged factors at each physical offset is equivalent to
the intended original fine checks, provided the native use reports resolve the
actual names. All three classes of private wiring/padding factors are also tested. -/
theorem complete_acceptance (copies capFine capReport cursor : ℕ)
    (hf : GridBoxes.stride N cell v ≤ capFine) (hc : Fintype.card {u : N.Site // cell u = v} ≤ capReport)
    (bank : ℕ → Bool) (boxes : List (List Factor)) (use : Fin copies → Port → Bool) :
    let s := s₀ capFine capReport hf hc
    let input := slice₀ copies s.stride bank
    let supp := ∀ r ∈ reportRows 0 s.orig capReport copies cursor fs, r.Valid boxes bank
    (∀ i : Fin copies, NamedAt bank (use i) copies i.val cursor (sidecar s.orig fs)) →
    (( ((birth copies capFine capReport).observe bank).isSome = true ∧ supp) ↔
      ((∀ i : Fin copies, s.Checks (fun k => bank (i.val*s.stride+k))
        (fun k => input i (fineIndex k)) (input i) (fun k => bank (cursor+k.val*copies+i.val))) ∧
       (∀ i : Fin copies, Pad (input i)) ∧
       ∀ (i : Fin copies) (w : {u : N.Site // cell u = v}), (rules w).passes
         (fun l => bank (i.val*s.stride+(GridBoxes.lane N cell v edgeID portID w l).val)) (use i) = true)) := by
  intro s input supp names
  let box := rows₀ capFine capReport
  have hs : s.stride = bottomStride s.orig capReport := rfl
  have su : s.used = count fs := rfl
  have sc : s.capFine = capFine := rfl
  have hbase := BottomRepeat.bornWith_accepts G channelID groupID v copies capFine s.stride box bank
  have ht := public_ties_iff (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID
    v copies capFine s.stride [box] bank
  have hl (h : supp) : ∀ r ∈ links 0 s.stride copies cursor (sidecar s.orig fs), r.Valid boxes bank := by
    rw [hs]
    exact fun r hr => h r (List.mem_append_left _ hr)
  have hn (h : supp) (i : Fin copies) := namedPass N cell siteID edgeID portID v rules bank boxes (use i)
    copies s.stride s.orig cursor i (hl h) (names i)
  have pd (i : Fin copies)
      (hpub : ∀ j : Fin (incoming G v), bank (i.val*s.stride+capFine+j.val) = input i j) :
      (∀ f ∈ GridPadding.factors pack v (padAddr capFine), (f.observe bank (i.val*s.stride) i.val).isSome = true) ↔
        Pad (input i) := by
    rw [← List.all_eq_true]
    apply GridPadding.factors_pass
    intro l
    simpa only [channelAddress,Nat.add_assoc] using hpub (ord (.inl ⟨l.1,l.2⟩))
  constructor
  · rintro ⟨ok,h⟩
    have hb := hbase.mp ok
    have hp := ht.mp hb.1
    refine ⟨fun i => accepted_checks N cell position pack width owner lane aligned siteID edgeID portID
      channelID groupID v rules copies capFine capReport cursor hf hc bank boxes i ok h,?_,?_⟩
    · intro i
      apply (pd i (hp i)).mp
      intro f hm
      exact hb.2 i i.isLt f (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ hm)))
    · intro i
      apply (hn h i).mp
      intro f hm
      exact hb.2 i i.isLt f (List.mem_append_left _ (List.mem_append_left _ hm))
  · rintro ⟨checks,hpad,hfine⟩
    have hp (i : Fin copies) (j : Fin (incoming G v)) : bank (i.val*s.stride+capFine+j.val) = input i j := by
      simpa only [sc,Nat.add_assoc] using (checks i).2.2.1 j
    have h : supp := by
      apply (reportRows_valid bank boxes 0 s.orig capReport copies cursor fs s.reportFits).mpr
      intro i hi t htc
      by_cases hw : t < count fs
      · have hh := (checks ⟨i,hi⟩).2.2.2.1 ⟨t,hw⟩
        simpa only [stageValue,ite_eq_left hw,Nat.zero_add,hs,Nat.add_assoc] using hh
      · have htc' : t-count fs < capReport-count fs := by omega
        have hh := (checks ⟨i,hi⟩).2.2.2.2 (t-count fs) htc'
        have add : count fs+(t-count fs) = t := Nat.add_sub_of_le (Nat.le_of_not_lt hw)
        simpa only [stageValue,ite_eq_right hw,Nat.zero_add,hs,su,Nat.add_assoc,add] using hh
    refine ⟨hbase.mpr ⟨ht.mpr hp,?_⟩,h⟩
    intro i hi
    let c : Fin copies := ⟨i,hi⟩
    change ∀ f ∈ rows₀ capFine capReport, (f.observe bank (i*s.stride) i).isSome = true
    simp only [stored,wiring,List.forall_mem_append]
    refine ⟨⟨(hn h c).mpr (hfine c),⟨⟨?_,?_⟩,(pd c (hp c)).mpr (hpad c)⟩⟩,?_⟩
    · rw [← List.all_eq_true,fineTies_pass]
      intro j
      exact ((checks c).1 j).trans (by simpa only [Nat.add_assoc] using (hp c (fineIndex j)).symm)
    · rw [← List.all_eq_true,fineZeros_pass]
      exact (checks c).2.1
    · rw [← List.all_eq_true,reportZeros_pass]
      exact (checks c).2.2.2.2

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomPhysicalReads
section
/-! # Recovering the true conditioned fine-site inputs from a passing bottom box

The original fine-wire guesses occupy the first interval of each copy. The
remaining fine bits are the subwords selected by the concrete channel packing
and grouped external slot map. A verifier's named rule then reads exactly its
conditioned original table row, without interpreting a source name as a local
RAM address.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes Inherited Diagonal.CellEntries
open scoped Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ne np qe qa : ℕ} (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "ord" => sourceOrder G channelID groupID v
local notation "fineIndex" => publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID v

/-- Physical one-copy public channel word at the site's canonical incidence positions. -/
noncomputable def channelRead (input : Fin (incoming G v) → Bool)
    (q : {q : Q // src q = v ∨ dst q = v}) (k : Fin H) := input (ord (.inl ⟨q,k⟩))

/-- The live original port reads its actual lane in the site's grouped exterior word. -/
noncomputable def argumentRead (input : Fin (incoming G v) → Bool)
    (p : {p : P // cell (N.attach p) = v}) (_ : Fin 1) :=
  input (ord (.inr ⟨⟨(lane p.val).1,(aligned p.val).trans p.property⟩,(lane p.val).2⟩))

local notation "a₀" => channelRead (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v
local notation "x₀" => argumentRead (src := src) (dst := dst) (H := H) N cell position width owner lane aligned channelID groupID v

/-- The fine supplied vector on the physical grouped input is exactly the
canonical decoder of the subwords needed by the fine cell. -/
theorem supplied_decoder (input : Fin (incoming G v) → Bool) :
    (fun k => input (fineIndex k)) =
      (suppliedWords N cell v edgeID portID).symm
        (publicWords cell position pack v (a₀ input) (x₀ input)) := by
  apply (suppliedWords N cell v edgeID portID).injective
  rw [Equiv.apply_symm_apply]
  funext u k
  change input (fineIndex (suppliedOrdinal N cell v edgeID portID u k)) = _
  rw [publicIndex_supplied]
  cases u <;> rfl

/-- Exact fine prefix of the old physical word array, after recovering the
free internal wire vector and the forced external subwords. -/
theorem prefix_physical (input : Fin (incoming G v) → Bool) (hidden : ∀ u, N.InsideAssignment cell u)
    (bank : ℕ → Bool) (off : ℕ)
    (guess : ∀ k : Fin (guessedSize N cell v), bank (off+k.val) = ((guessedWords N cell v edgeID).symm (hidden v)) k)
    (supply : ∀ k : Fin (suppliedSize N cell v), bank (off+(guessedSize N cell v+k.val)) = input (fineIndex k)) :
    ∀ k : Fin (GridBoxes.stride N cell v), bank (off+k.val) =
      physicalBits cell position hidden pack edgeID portID v (a₀ input) (x₀ input) k := by
  intro k
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m := guessedSize N cell v) (n := suppliedSize N cell v)).surjective k
  cases j with
  | inl j =>
    simp only [physicalBits,copyBits,Equiv.symm_apply_apply,Sum.elim_inl]
    exact guess j
  | inr j =>
    simp only [physicalBits,copyBits,Equiv.symm_apply_apply,Sum.elim_inr]
    exact (supply j).trans (congrFun (supplied_decoder N cell position pack width owner lane aligned edgeID portID
      channelID groupID v input) j)

/-- Reading a named report from a source-major sidecar does not require any report
label to be a local RAM pointer. At each passing copy its original fine guard is
the genuine cell read for the extracted private wire assignment. -/
theorem named_guard_read (rules : ∀ u, Rule N u) (use : Port → Bool) (u : {u : N.Site // cell u = v})
    (input : Fin (incoming G v) → Bool) (hidden : ∀ c, N.InsideAssignment cell c)
    (bank : ℕ → Bool) (off : ℕ)
    (hread : ∀ k : Fin (GridBoxes.stride N cell v), bank (off+k.val) =
      physicalBits cell position hidden pack edgeID portID v (a₀ input) (x₀ input) k) :
    (rules u.val).passes (fun l => bank (off+(GridBoxes.lane N cell v edgeID portID u l).val)) use =
      cellRead cell position hidden pack (guard rules use) v u (a₀ input) (x₀ input) :=
  accepts_cellRead cell position hidden pack edgeID portID
    (fun u => .truth (fun r => (rules u).passes r use)) v u (a₀ input) (x₀ input) bank off 0 hread

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedBankInheritedSiteCharges
section


/-! # Charges of the actual retained site program

The site adds one flat nine-word equality and its guard for each emitted
interval. The retained program keeps its one-copy table, factor sweeps and
expanded visits. Its work area grows by the width of the previous incoming
words, in their original site-local order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep CellSparse InheritedBank
open scoped Classical

/-- Static word input, public guard nodes, stored one-copy table and resolved
one-copy sweeps of the actual site-local sparse directory. -/
def Site.staticNodes (s : Site) : ℕ :=
  (Packet.fieldList Packet.record s.rows).length +
    (Packet.fieldList (Packet.fieldList Packet.factor) s.boxes).length +
    Directory.recordNodes s.rows + Directory.tableNodes s.boxes + Directory.blockNodes s.directory.blocks

/-- Private site bits and individual visits of the expanded repeated boxes. -/
def Site.expandedLoad (s : Site) : ℕ := s.work + s.directory.visitCount

/-- The retained block list is literally the old one, with no extra lookups
from the newly appended wiring equalities. -/
theorem Site.retain_blocks (s : Site) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).directory.blocks = s.directory.blocks := by
  change Directory.resolvedRows s.boxes (s.retain n cuts).rows = Directory.resolvedRows s.boxes s.rows
  have hempty : Directory.resolvedRows s.boxes (cuts.map (Slice.record s)) = [] := by
    apply Directory.resolvedRows_wires
    intro r hr id base copies stride
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hr
    simp [Slice.record]
  rw [s.retain_rows,Directory.resolvedRows_append,hempty,List.append_nil]

private theorem tieWords (s : Site) (cuts : List Slice) :
    ((cuts.map (Slice.record s)).flatMap Packet.record).length = 9*cuts.length := by
  induction cuts with
  | nil => rfl
  | cons c cuts ih => simp [Slice.record,Packet.record,Packet.port,ih,Nat.mul_succ]

private theorem tieGuards (s : Site) (cuts : List Slice) :
    ((cuts.map (Slice.record s)).map Record.guardMassBound).sum = 1024*cuts.length := by
  induction cuts with
  | nil => rfl
  | cons c cuts ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,ih]
    change 1024 + 1024 * cuts.length = 1024 * cuts.length + 1024
    omega

/-- Each actual emitted tie costs nine serialized words and 1,025 guard nodes.
The original row count prefix and private table packet still occur once. -/
theorem Site.staticNodes_retain (s : Site) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).staticNodes = s.staticNodes + 1034*cuts.length := by
  simp only [staticNodes,s.retain_blocks,s.retain_rows,Directory.recordNodes,Packet.fieldList,
    List.length_cons,List.flatMap_append,List.length_append,List.length_map,List.map_append,List.sum_append,
    tieWords,tieGuards]
  simp only [Site.retain]
  omega

/-- Carrying the old complete bank and factor observations adds exactly the
previous input width to the cumulative expanded budget. -/
theorem Site.expandedLoad_retain (s : Site) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).expandedLoad = s.expandedLoad + s.incoming := by
  simp only [expandedLoad,Directory.visitCount_eq,s.retain_occurrences]
  change s.work + s.incoming + s.directory.occurrences.length = _
  omega

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  {ne np : ℕ} (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np) (v : N.Site)

/-- The physical incoming array has one lane for every distinct incident cable
bit and attached external bit; the virtual site's self-loops appear once. -/
theorem incoming_eq_widths :
    incoming N v = incidentWidth N v + portWidth N v := by
  let wire := (Fintype.equivFin N.Edge).toEmbedding
  let port := (Fintype.equivFin P).toEmbedding
  have h := Fintype.card_congr (sourceOrder N wire port v)
  rw [Fintype.card_fin] at h
  simpa only [InputLane,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,incidentWidth,portWidth]
    using h.symm

variable {m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m) (p : Pack D P bits K)
  {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
  (binName : A → ℕ) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

noncomputable abbrev layoutForPackedBankInheritedSiteCharges := (output e p bin perm positive first q).layout

variable (old : p.layout.Site) {next : ℕ} (oldID : p.layout.Edge ↪ Fin ne)
  (newID : (layoutForPackedBankInheritedSiteCharges e p bin perm positive first q).Edge ↪ Fin next)

/-- The actual cut-descriptor enumeration has the cardinal charged at its
owning physical site, including the retained self-loop convention. -/
theorem layerCuts_length :
    (layerCuts e p bin perm binName positive first q old oldID newID portID).length =
      tieRows (layoutForPackedBankInheritedSiteCharges e p bin perm positive first q) (gathered e p bin perm positive first q (.inl old)) (.inl old) := by
  rw [old_tieRows e p bin perm positive first q old]
  simp [layerCuts,LayerRow]

/-- The actual sparse site-local program installed at this inherited site fits
the same cumulative fields that are propagated by the typed adaptive history. -/
theorem Site.retain_charged (s : Site) (prior payload : p.layout.Site → ℕ)
    (hin : s.incoming = Inherited.incoming p.layout old) (hs : s.staticNodes ≤ prior old) (he : s.expandedLoad ≤ payload old) :
    let cuts := layerCuts e p bin perm binName positive first q old oldID newID portID
    let out := s.retain (Inherited.incoming (layoutForPackedBankInheritedSiteCharges e p bin perm positive first q) (.inl old)) cuts
    out.staticNodes ≤ nextPrior e p bin perm positive first q prior (.inl old) ∧
      out.expandedLoad ≤ nextPayload e p bin perm positive first q payload (.inl old) := by
  dsimp only
  rw [s.staticNodes_retain,s.expandedLoad_retain,layerCuts_length,hin,incoming_eq_widths p.layout old]
  dsimp only [nextPrior,Sum.elim_inl,nextPayload]
  exact ⟨Nat.add_le_add hs (Nat.mul_le_mul_right _ (by decide)),Nat.add_le_add_right he _⟩

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0375x1
section


-- SOURCE OAI.Computability.BorderVNP.PackedBottomDynamicGuess
section
/-! # Reindexing original boxes whose report bits depend on their fine wires

A report in an unlinked original site is forced by its selected fine bit.
Thus the complete work-bank bijection must allow the vector of prescribed
report bits to depend on the tuple of free fine guesses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open Inherited BottomRepeat
open scoped Classical



/-- Extract all independent fine guesses from their actual copies of a flat work bank. -/
def Slab.decodeWork (s : Slab) (b : ℕ) (work : Fin (b*s.stride) → Bool) (i : Fin b) : Fin s.guessed → Bool :=
  s.extractGuess (fun j => work (finProdFinEquiv (i,j)))

variable (s : Slab) (b : ℕ) (u : Fin b → Fin s.supplied → Bool) (x : Fin b → Fin s.incoming → Bool)
variable (uses : (Fin b → Fin s.guessed → Bool) → Fin b → Fin s.used → Bool)

/-- The physical checks with each report taken from the tuple of original wire
guesses decoded at the front of the corresponding private work slabs. -/
def Slab.DynamicChecks (work : Fin (b*s.stride) → Bool) : Prop :=
  WorkChecks s b u x (uses (s.decodeWork b work)) work

/-- Reading the guessed prefixes of a canonical completion recovers exactly its
original fine choices regardless of the prescribed reports. -/
theorem Slab.decode_checked (r : Fin b → Fin s.used → Bool) (g : Fin b → Fin s.guessed → Bool) :
    s.decodeWork b ((s.checkedGuessEquiv b u x r g).val) = g :=
  (s.checkedGuessEquiv b u x r).symm_apply_apply g

/-- Original fine choices biject with the physical work assignments satisfying
all the dependent copy reports, even when some selected bits are false. -/
noncomputable def Slab.dynamicGuessEquiv :
    (Fin b → Fin s.guessed → Bool) ≃ {work : Fin (b*s.stride) → Bool // s.DynamicChecks b u x uses work} where
  toFun g := ⟨(s.checkedGuessEquiv b u x (uses g) g).val,by
    rw [Slab.DynamicChecks,s.decode_checked]
    exact (s.checkedGuessEquiv b u x (uses g) g).property⟩
  invFun w := s.decodeWork b w.val
  left_inv g := s.decode_checked b u x (uses g) g
  right_inv w := by
    apply Subtype.ext
    let r := uses (s.decodeWork b w.val)
    let w' : {work // WorkChecks s b u x r work} := ⟨w.val,w.property⟩
    have eq := congrArg (fun w : {work // WorkChecks s b u x r work} => w.val)
      ((s.checkedGuessEquiv b u x r).apply_symm_apply w')
    exact eq

/-- On the exact fine-wire prefix, the private bank reads its decoded guess or
the corresponding supplied value. This needs only the supplied-lane part of
the copy checks and holds before determining any report bit. -/
theorem Slab.readFine {d : ℕ} (work : Fin (b*s.stride) → Bool) (input : Fin d → Bool) (i : Fin b)
    (supplied : Fin s.supplied → Bool)
    (hs : ∀ j : Fin s.supplied, bits work input (i.val*s.stride+(s.guessed+j.val)) = supplied j)
    (k : Fin (s.guessed+s.supplied)) :
    bits work input (i.val*s.stride+k.val) =
      (finSumFinEquiv.symm k).elim (s.decodeWork b work i) supplied := by
  obtain ⟨z,rfl⟩ := finSumFinEquiv.surjective k
  rcases z with a | j
  · simp only [finSumFinEquiv_symm_apply_castAdd,Sum.elim_inl,finSumFinEquiv_apply_left,Fin.val_castAdd]
    have hk : a.val < s.stride := by
      have hf := s.fineFits
      have ha := a.isLt
      change a.val < s.capFine+s.incoming+s.capReport
      omega
    exact OAI.Computability.BorderVNP.Packing.BottomGridBank.work_bit work input i ⟨a.val,hk⟩
  · simp only [finSumFinEquiv_symm_apply_natAdd,Sum.elim_inr,finSumFinEquiv_apply_right,Fin.val_natAdd]
    exact hs j

/-- The bounded work-bank criteria in the bijection coincide with the original
natural addresses of the private interpreter. -/
theorem Slab.workChecks_bits {d : ℕ} (work : Fin (b*s.stride) → Bool) (input : Fin d → Bool)
    (r : Fin b → Fin s.used → Bool) :
    WorkChecks s b u x r work ↔
      ∀ i : Fin b, s.Checks (fun j => bits work input (i.val*s.stride+j)) (u i) (x i) (r i) := by
  apply forall_congr'
  intro i
  rw [s.checks_iff,s.checks_iff]
  have he : (fun k : Fin s.stride => bits work input (i.val*s.stride+k.val)) =
      fun k : Fin s.stride => if hk : k.val < s.stride then work (finProdFinEquiv (i,⟨k.val,hk⟩)) else false := by
    funext k
    simp only [k.isLt,dite_true,Fin.eta]
    exact OAI.Computability.BorderVNP.Packing.BottomGridBank.work_bit work input i k
  rw [he]

end Packing.BottomReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankInheritedValue
section
/-! # Retaining the contraction of a nondeterministic private site

A site's value is the sum over its private choices. The new interval rows
determine exactly one copy of its old incident words for each successor
assignment, while the old private choices and their weights are preserved.
The reconstruction is expressed in the physical virtual-cell input order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep
open scoped Classical

variable {D ne np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np) (v : N.Site)

/-- Pack the actual old incident words and attached exterior ports in virtual-cell order. -/
noncomputable def inputWords (z : ∀ c : Incident N v, Fin (N.width c.val) → Bool)
    (x : ∀ u : Attached N v, Fin (bits u.val) → Bool) (k : Fin (incoming N v)) : Bool :=
  ((sourceOrder N edgeID portID v).symm k).elim (fun b => z b.1 b.2) (fun b => x b.1 b.2)

/-- The stored input vector returns the physical cable at its exact source ordinal. -/
theorem inputWords_wire (z : ∀ c : Incident N v, Fin (N.width c.val) → Bool)
    (x : ∀ u : Attached N v, Fin (bits u.val) → Bool) (c : Incident N v) (k : Fin (N.width c.val)) :
    inputWords N edgeID portID v z x (sourceOrder N edgeID portID v (.inl ⟨c,k⟩)) = z c k := by
  rw [inputWords,(sourceOrder N edgeID portID v).symm_apply_apply]; rfl

/-- The stored input vector returns the external port at its exact source ordinal. -/
theorem inputWords_port (z : ∀ c : Incident N v, Fin (N.width c.val) → Bool)
    (x : ∀ u : Attached N v, Fin (bits u.val) → Bool) (u : Attached N v) (k : Fin (bits u.val)) :
    inputWords N edgeID portID v z x (sourceOrder N edgeID portID v (.inr ⟨u,k⟩)) = x u k := by
  rw [inputWords,(sourceOrder N edgeID portID v).symm_apply_apply]; rfl

/-- A private program realizes the physical local table after summing all of its
old work bits for every cable and port input. -/
def Site.Models {R : Type*} [AddCommMonoid R] (s : Site) (hsize : s.incoming = Inherited.incoming N v)
    (weight : List (Bool × Option ℕ) → R) (table : N.Tables R) : Prop :=
  ∀ z x, s.value weight (fun k => inputWords N edgeID portID v z x (Fin.cast hsize k)) = table v z x

variable [NeZero D] {K : Type*} [Field K] {m : ℕ} (e : PaidIdentity K D m)
    (p : Pack D P bits K) {A : Type} [Fintype A] (bin : p.layout.Edge → Option A)
    (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool) (first : Fin D × Bool)
    (q : Counts e p bin perm)


/-- Once the concrete interval cover reads the physical successor bits, retaining
the older sparse state realizes the actual old-site entry of the sewn pack.
This includes arbitrary multiplicity of successful old private assignments. -/
theorem value_retain_read (v : p.layout.Site) (oldID : p.layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (s : Site) (hsize : s.incoming = incoming p.layout v) (locality : s.Local)
    (weight : List (Bool × Option ℕ) → K) (models : s.Models p.layout oldID portID v hsize weight p.table)
    {n : ℕ} (cuts : List Slice) (read : Fin s.incoming → Fin n) (cover : Covers s.incoming n cuts read)
    (input : Fin n → Bool) (y : (out e p bin perm positive first q).layout.Assignment)
    (x : Ports bits) (hread : ∀ k, input (read k) = inputWords p.layout oldID portID v
      (oldWireWords e p bin perm positive first q y v) (oldPortWords p x v) (Fin.cast hsize k)) :
    (s.retain n cuts).value weight input =
      (out e p bin perm positive first q).layout.read (out e p bin perm positive first q).table y x (.inl v) := by
  rw [value_retain s locality cuts read cover,old_table_read]
  exact (congrArg (s.value weight) (funext hread)).trans (models _ _)

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalCubeDirectories
section
/-! # Expanding the field-valued host into all actual sparse private work tapes

The independently opened endpoints supply each inherited site's incoming
lanes in the same order as the public geometry. Each site's tensor entry
is the sum of its field-weighted observations over all private work bits.
Distributing these sums retains every successful sign and selected scalar
ID, as well as zero-valued observations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open Crossing Packing Packing.Inherited BorderVNP.Cube.Physical
open scoped BigOperators Classical

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits} {F : Type*} [Field F]

/-- The inherited sparse directories realizing the actual field table of
one selected packed host. -/
structure FieldSiteDirectory (N : Network D P bits) (T : N.Tables F) where
  /-- Edge directory capacity. -/
  edgeCapacity : ℕ
  /-- External port directory capacity. -/
  portCapacity : ℕ
  /-- The actual numbered edge and port rows. -/
  edgeID : N.Edge ↪ Fin edgeCapacity
  /-- Public row number of each external port. -/
  portID : P ↪ Fin portCapacity
  /-- Sparse field site attached at each original position. -/
  site : N.Site → Inherited.Site
  /-- Every numbered scalar entry has a fixed field value. -/
  values : ℕ → F
  /-- Incident rows supply the precise width recorded at the site. -/
  incoming : ∀ v, (site v).incoming = Inherited.incoming N v
  /-- Field-valued site realizations, propagated through the genuine history. -/
  models : ∀ v, (site v).Models N edgeID portID v (incoming v) (fieldWeight values) T

namespace FieldSiteDirectory

variable {T : N.Tables F} (S : FieldSiteDirectory N T) (L : FieldPacketPlan N F)

/-- All private work bits of all inherited sparse sites, in their actual local lengths. -/
abbrev Work := ∀ v : N.Site, Fin (S.site v).work → Bool

/-- The incoming lanes, after the two packet endpoints have been opened. -/
noncomputable def input (x : Ports bits) (a : L.Path) (v : N.Site) :
    Fin (S.site v).incoming → Bool :=
  fun k => inputWords N S.edgeID S.portID v
    (fun i => siteWord N L.cell v i a.1 (fun dir j => readEnd a.2.1 a.2.2.1 dir (L.slot j)))
    (fun p => x p.val) (Fin.cast (S.incoming v) k)

/-- Actual scalar contribution of one site's parsed list of signs and table positions. -/
noncomputable def siteValue (x : Ports bits) (a : L.Path) (v : N.Site)
    (work : Fin (S.site v).work → Bool) : F :=
  ((S.site v).observe (Inherited.bits work (S.input L x a v))).elim 0 (fieldWeight S.values)

/-- The row validity tests and private factors are now all evaluated at
fixed bits, without contracting any hidden original or paid site. -/
noncomputable def hostValue (x : Ports bits) (a : L.Path) (work : S.Work) : F :=
  if ∀ z ∉ Set.range L.slot, readEnd a.2.1 a.2.2.1 false z = false ∧ readEnd a.2.1 a.2.2.1 true z = false then
    ∏ v, S.siteValue L x a v (work v)
  else 0

/-- Product of the fully opened host and cube on one complete assignment. -/
noncomputable def pathValue (x : Ports bits) (a : L.Path) (work : S.Work) : F :=
  S.hostValue L x a work * cubeTermWeight L.table (fun _ _ => 1) a.2

/-- Each host entry at independently supplied endpoint words has the full
sum over the real site work bits, including all bottom private choices. -/
theorem host_eq_sum (x : Ports bits) (a : L.Path) :
    L.scalarHost T x a.1 a.2.1 a.2.2.1 = ∑ work : S.Work, S.hostValue L x a work := by
  by_cases hp : ∀ z ∉ Set.range L.slot, readEnd a.2.1 a.2.2.1 false z = false ∧
      readEnd a.2.1 a.2.2.1 true z = false
  · simp only [FieldPacketPlan.scalarHost,hostValue,ite_eq_left hp]
    let read (v : N.Site) := T v
      (fun i => siteWord N L.cell v i a.1 (fun dir j => readEnd a.2.1 a.2.2.1 dir (L.slot j)))
      (fun p => x p.val)
    trans ∏ v, read v
    · exact Fintype.prod_fiberwise L.cell read
    · refine (Finset.prod_congr rfl (fun v _ => (S.models v _ _).symm)).trans ?_
      exact Fintype.prod_sum (S.siteValue L x a)
  · simp only [FieldPacketPlan.scalarHost,hostValue,ite_eq_right hp,Finset.sum_const_zero]

/-- At every full cube assignment, the true scalar weight is the sum of
the sparse physical table products on the fine work assignments. -/
theorem weight_eq_sum (x : Ports bits) (a : L.Path) :
    L.weight T x a = ∑ work : S.Work, S.pathValue L x a work := by
  rw [L.weight_eq_cubeTermWeight]
  simp only [pathValue,← Finset.sum_mul]
  simp only [cubeTermWeight,one_mul]
  rw [S.host_eq_sum L x a]

end FieldSiteDirectory
end FiniteDiagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedLayerRead
section
/-! # The layer projection reads the exact whole input words of the inherited table

The virtual-site source orders on the two generations enclose the concrete
band/port projection. Applying that projection to the current physical input
vector retrieves precisely the old table's incident cable and exterior words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep Shortening.SeedIntervals
open scoped Classical

variable {D m ne nf np : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)


variable (v : p.layout.Site) (oldID : p.layout.Edge ↪ Fin ne)
    (nextID : (G e p bin perm positive first q).Edge ↪ Fin nf) (portID : P ↪ Fin np)

/-- The concrete packed successor inputs at the retained site's current physical
address, using the actual cable assignment and the supplied free port words. -/
noncomputable def successorInput (y : (G e p bin perm positive first q).Assignment) (x : Ports bits) :
    Fin (incoming (G e p bin perm positive first q) (.inl v)) → Bool :=
  inputWords (G e p bin perm positive first q) nextID portID (.inl v) (fun u => y u.val) (fun u => x u.val)

/-- Reassembly of the old site's complete packed input by the actual physical layer map. -/
theorem layerRead_inputs (y : (G e p bin perm positive first q).Assignment) (x : Ports bits) :
    successorInput e p bin perm positive first q v nextID portID y x ∘
      layerRead e p bin perm positive first q v oldID nextID portID =
      inputWords p.layout oldID portID v (oldWireWords e p bin perm positive first q y v) (oldPortWords p x v) := by
  let G := G e p bin perm positive first q
  let O := sourceOrder p.layout oldID portID v
  let S := sourceOrder G nextID portID (.inl v)
  let z := fun u : Incident G (.inl v) => y u.val
  let t := fun u : Attached G (.inl v) => x u.val
  funext i
  obtain ⟨l,rfl⟩ := O.surjective i
  change inputWords G nextID portID (.inl v) z t
    (S (laneOfOld e p bin perm positive first q v (O.symm (O l)))) = _
  rw [O.symm_apply_apply]
  rcases l with ⟨u,k⟩ | ⟨u,k⟩
  · let b := (p.layout.bandIndex (label p.layout bin perm m) u.val).symm k
    change inputWords G nextID portID (.inl v) z t
      (S (.inl ⟨oldBandWire e p bin perm positive first q v u b.1,
        Fin.cast (oldBandWire_width e p bin perm positive first q v u b.1).symm b.2⟩)) = _
    let edge := oldBandWire e p bin perm positive first q v u b.1
    let index := Fin.cast (oldBandWire_width e p bin perm positive first q v u b.1).symm b.2
    exact (inputWords_wire G nextID portID (.inl v) z t edge index).trans
      ((oldBandWord_read e p bin perm positive first q y v u b.1 b.2).symm.trans
        (inputWords_wire p.layout oldID portID v (oldWireWords e p bin perm positive first q y v) (oldPortWords p x v) u k).symm)
  · change inputWords G nextID portID (.inl v) z t (S (.inr ⟨portOfOld e p bin perm positive first q v u,k⟩)) = _
    exact (inputWords_port G nextID portID (.inl v) z t (portOfOld e p bin perm positive first q v u) k).trans
      (inputWords_port p.layout oldID portID v (oldWireWords e p bin perm positive first q y v) (oldPortWords p x v) u k).symm

/-- Transfer a physical cover to a site state with the same certified input extent. -/
theorem Covers.castOld {a b n : ℕ} {cuts : List Slice} {read : Fin b → Fin n} (ha : a = b)
    (cover : Covers b n cuts read) : Covers a n cuts (read ∘ Fin.cast ha) := by
  subst a
  exact cover

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedInheritedDenseOrder
section


/-! # Virtual-site incidence order under a dense cable save

Compacting the occupied cable rows changes the type of an edge. Each live
edge keeps its original public ID, so the width preceding a loop, crossing
endpoint, or attached port stays the same. This holds for empty words as well.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing CellAddresses

open scoped Classical

variable {D M np : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
    (rows : N.Edge ↪ Fin M) (portID : P ↪ Fin np) (v : N.Site)

noncomputable abbrev incidenceLayoutOrder := Names.denseLayout N rows

theorem source (e : N.Edge) : (incidenceLayoutOrder N rows).src (Names.denseSlot N rows e) = N.src e :=
  Names.src_slot N _ _ e

theorem dest (e : N.Edge) : (incidenceLayoutOrder N rows).dst (Names.denseSlot N rows e) = N.dst e :=
  Names.dst_slot N _ _ e

/-- A compacted live edge carries every original lane. -/
theorem dense_width (e : N.Edge) : (Names.denseLayout N rows).width (Names.denseSlot N rows e) = N.width e :=
  Names.width_slot N _ _ e

/-- The bijection of live incidence rows, counting a loop only once. -/
noncomputable def denseIncident : Incident N v ≃ Incident (Names.denseLayout N rows) v :=
  (Names.denseSlot N rows).subtypeEquiv (fun e => by
    change (N.src e = v ∨ N.dst e = v) ↔ ((incidenceLayoutOrder N rows).src (Names.denseSlot N rows e) = v ∨ (incidenceLayoutOrder N rows).dst (Names.denseSlot N rows e) = v)
    rw [source,dest])

private noncomputable def inside : N.InsideEdge id v ≃ (incidenceLayoutOrder N rows).InsideEdge id v :=
  (Names.denseSlot N rows).subtypeEquiv (fun e => by
    change (N.src e = v ∧ N.dst e = v) ↔ ((incidenceLayoutOrder N rows).src (Names.denseSlot N rows e) = v ∧ (incidenceLayoutOrder N rows).dst (Names.denseSlot N rows e) = v)
    rw [source,dest])

private noncomputable def crossing : N.CrossingEdge id ≃ (incidenceLayoutOrder N rows).CrossingEdge id :=
  (Names.denseSlot N rows).subtypeEquiv (fun e => by
    change (N.src e ≠ N.dst e) ↔ (incidenceLayoutOrder N rows).src (Names.denseSlot N rows e) ≠ (incidenceLayoutOrder N rows).dst (Names.denseSlot N rows e)
    rw [source,dest])

private noncomputable def boundary : Boundary N id v ≃ Boundary (incidenceLayoutOrder N rows) id v :=
  (crossing N rows).subtypeEquiv (fun e => by
    change (N.src e.val = v ∨ N.dst e.val = v) ↔ ((incidenceLayoutOrder N rows).src (Names.denseSlot N rows e.val) = v ∨ (incidenceLayoutOrder N rows).dst (Names.denseSlot N rows e.val) = v)
    rw [source,dest])

private noncomputable def supplied : Supplied N id v ≃ Supplied (incidenceLayoutOrder N rows) id v :=
  Equiv.sumCongr (boundary N rows v) (Equiv.refl _)

private theorem supplied_width (u : Supplied N id v) :
    suppliedWidth (incidenceLayoutOrder N rows) id v (supplied N rows v u) = suppliedWidth N id v u := by
  rcases u with e|p
  · exact dense_width N rows e.val.val
  · rfl

private theorem publicID (e : N.Edge) : CutCircuit.denseRows N rows (Names.denseSlot N rows e) = rows e :=
  congrArg rows ((Names.denseSlot N rows).symm_apply_apply e)

private theorem supplied_row (u : Supplied N id v) :
    suppliedRow (incidenceLayoutOrder N rows) id v (CutCircuit.denseRows N rows) portID (supplied N rows v u) =
      suppliedRow N id v rows portID u := by
  rcases u with e|p
  · have he : endRow (incidenceLayoutOrder N rows) id v (CutCircuit.denseRows N rows) (boundary N rows v e) =
        endRow N id v rows e := by
      change (if (incidenceLayoutOrder N rows).src (Names.denseSlot N rows e.val.val) = v then
        Sum.inl (CutCircuit.denseRows N rows (Names.denseSlot N rows e.val.val)) else
        Sum.inr (CutCircuit.denseRows N rows (Names.denseSlot N rows e.val.val))) = _
      rw [source,publicID]
      rfl
    exact congrArg (fun k : Fin M ⊕ Fin M =>
      (finSumFinEquiv (Sum.inl (finSumFinEquiv k) : Fin (M+M) ⊕ Fin np)).val) he
  · rfl

private theorem guessed_size :
    guessedSize (incidenceLayoutOrder N rows) id v = guessedSize N id v := by
  unfold guessedSize
  rw [← (inside N rows v).sum_comp]
  exact Finset.sum_congr rfl (fun e _ => dense_width N rows e.val)

variable [Fintype P]

/-- The compacted virtual site has exactly its old incoming bit count. -/
theorem dense_incoming : incoming (Names.denseLayout N rows) v = incoming N v := by
  unfold incoming
  rw [guessed_size N rows v]
  congr 1
  unfold suppliedSize
  rw [← (supplied N rows v).sum_comp]
  exact Finset.sum_congr rfl (fun u _ => supplied_width N rows v u)

theorem start_equiv {A B : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (a : A ↪ ℕ) (b : B ↪ ℕ) (wa : A → ℕ) (wb : B → ℕ)
    (row : ∀ x, b (e x) = a x) (width : ∀ x, wb (e x) = wa x) (x : A) :
    CellSlabs.start b wb (e x) = CellSlabs.start a wa x := by
  unfold CellSlabs.start
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro y _
  rw [row x, row y, width y]

private theorem supplied_start (u : Supplied N id v) :
    CellSlabs.start (suppliedRow (incidenceLayoutOrder N rows) id v (CutCircuit.denseRows N rows) portID)
      (suppliedWidth (incidenceLayoutOrder N rows) id v) (supplied N rows v u) =
    CellSlabs.start (suppliedRow N id v rows portID) (suppliedWidth N id v) u :=
  start_equiv (supplied N rows v) _ _ _ _ (supplied_row N rows portID v) (supplied_width N rows v) u

omit [Fintype P] in
private theorem ext_base :
    externalBase (incidenceLayoutOrder N rows) id v (fun _ => 0) = externalBase N id v (fun _ => 0) := by
  simp [externalBase,siteSize,guessed_size N rows v]

/-- The start of a live cable, including a zero-width cable, is invariant under compacting. -/
theorem dense_wireStart (z : Incident N v) :
    wireStart (Names.denseLayout N rows) (CutCircuit.denseRows N rows) portID v (denseIncident N rows v z) =
      wireStart N rows portID v z := by
  unfold wireStart wireBase
  by_cases h : N.src z.val = N.dst z.val
  · have h' : id ((incidenceLayoutOrder N rows).src (denseIncident N rows v z).val) =
        id ((incidenceLayoutOrder N rows).dst (denseIncident N rows v z).val) := (source N rows z.val).trans (h.trans (dest N rows z.val).symm)
    rw [dite_eq_left h',dite_eq_left (show id (N.src z.val) = id (N.dst z.val) from h)]
    have both : N.src z.val = v ∧ N.dst z.val = v := by rcases z.property with hv|hv <;> simp_all
    exact start_equiv (inside N rows v) _ _ _ _ (fun e => congrArg Fin.val (publicID N rows e.val))
      (fun e => dense_width N rows e.val) ⟨z.val,both⟩
  · have h' : id ((incidenceLayoutOrder N rows).src (denseIncident N rows v z).val) ≠
        id ((incidenceLayoutOrder N rows).dst (denseIncident N rows v z).val) :=
        fun eqn => h ((source N rows z.val).symm.trans (eqn.trans (dest N rows z.val)))
    rw [dite_eq_right h',dite_eq_right (show id (N.src z.val) ≠ id (N.dst z.val) from h),ext_base N rows v]
    exact congrArg (_ + ·) (supplied_start N rows portID v (.inl ⟨⟨z.val,h⟩,z.property⟩))

/-- The start of each external port is invariant under compacting the cable array. -/
theorem dense_portStart (u : Attached N v) :
    portStart (Names.denseLayout N rows) (CutCircuit.denseRows N rows) portID v u =
      portStart N rows portID v u := by
  unfold portStart portBase
  rw [ext_base N rows v]
  exact congrArg (_ + ·) (supplied_start N rows portID v (.inr u))

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedInheritedDenseValue
section


/-! # The same private program models a densely saved site

The dense input vector and the original vector agree at every physical
ordinal. Consequently the stored site program, including its private
choices and weights, realizes the reindexed table on all input words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening DirectoryCircuit

variable {D M np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (rows : N.Edge ↪ Fin M) (portID : P ↪ Fin np) (v : N.Site)

noncomputable abbrev incidenceLayoutValue := Names.denseLayout N rows
noncomputable abbrev savedID := CutCircuit.denseRows N rows

/-- Each stored wire lane keeps its numerical ordinal in the full local input. -/
theorem dense_wireOrdinal (z : Incident N v) (k : Fin (N.width z.val)) :
    sourceOrder (incidenceLayoutValue N rows) (savedID N rows) portID v
      (.inl ⟨denseIncident N rows v z, Fin.cast (dense_width N rows z.val).symm k⟩) =
    Fin.cast (dense_incoming N rows v).symm (sourceOrder N rows portID v (.inl ⟨z,k⟩)) := by
  apply Fin.ext
  rw [Fin.val_cast,wireOrdinal,wireOrdinal,dense_wireStart]
  rfl

/-- Every lane of an exterior argument keeps its original full-input ordinal. -/
theorem dense_portOrdinal (u : Attached N v) (k : Fin (bits u.val)) :
    sourceOrder (incidenceLayoutValue N rows) (savedID N rows) portID v (.inr ⟨u,k⟩) =
      Fin.cast (dense_incoming N rows v).symm (sourceOrder N rows portID v (.inr ⟨u,k⟩)) := by
  apply Fin.ext
  rw [Fin.val_cast,portOrdinal,portOrdinal,dense_portStart]

/-- Reading a vector packed from the saved layout gives the old site's live words at every address. -/
theorem dense_inputWords
    (z : ∀ c : Incident (incidenceLayoutValue N rows) v, Fin ((incidenceLayoutValue N rows).width c.val) → Bool)
    (x : ∀ u : Attached N v, Fin (bits u.val) → Bool) (k : Fin (incoming N v)) :
    inputWords (incidenceLayoutValue N rows) (savedID N rows) portID v z x (Fin.cast (dense_incoming N rows v).symm k) =
      inputWords N rows portID v
        (liveWords N (Names.denseRank N rows).toEmbedding (fun i => N.src ((Names.denseRank N rows).symm i)) v z) x k := by
  obtain ⟨t,rfl⟩ := (sourceOrder N rows portID v).surjective k
  rcases t with ⟨c,k⟩ | ⟨u,k⟩
  · rw [←dense_wireOrdinal,inputWords_wire,inputWords_wire]
    rfl
  · rw [←dense_portOrdinal,inputWords_port,inputWords_port]

/-- Dense save reuses the old site's stored private program without modifying its records. -/
theorem Site.Models.densePack {R : Type*} [AddCommMonoid R] (p : Pack D P bits R)
    (rows : p.layout.Edge ↪ Fin M) (portID : P ↪ Fin np) (v : p.layout.Site)
    (s : Site) (hsize : s.incoming = Inherited.incoming p.layout v) (weight : List (Bool × Option ℕ) → R)
    (models : s.Models p.layout rows portID v hsize weight p.table) :
    let saved := DirectoryCircuit.densePack p rows
    s.Models saved.layout (CutCircuit.denseRows p.layout rows) portID v
      (hsize.trans (dense_incoming p.layout rows v).symm) weight saved.table := by
  dsimp only
  intro z x
  have hbits (k : Fin s.incoming) := dense_inputWords p.layout rows portID v z x (Fin.cast hsize k)
  exact (congrArg (s.value weight) (funext hbits)).trans (models _ _)

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end
end
