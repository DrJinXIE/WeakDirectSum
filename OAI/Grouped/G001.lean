module
-- Split at an original section boundary. See NOTICE and audit/line-limits.md.
public import OAI.Grouped.G001First

@[expose] public section
-- CLEAN MODULE OAI.Compact.P046
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.ParseBatchPrewire
section


/-! # Prewiring a team's query inputs before placing any of its vertices

The visible prefix is the literal, partner-ordered exterior and reserved pin
fields. Each following interior slot either reads its shared private variable
or is clamped to zero. Trailing padding is a constant in the Boolean verifier.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch.Prewire

open VPVNP BooleanTranscript TeamContraction
open scoped Classical

variable {R r t d link inner n : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)

/-- Number of public positions per processor in literal, exterior, pin order. -/
def publicWidth := 2*(G.program.length+t) + R*link

/-- Variable or zero-clamp assigned to every original query input before
fanout is built. The public ordinal is processor-major then field-major. -/
def source (j : Fin r) (i : Fin n) : ((Fin r × Fin (publicWidth G)) ⊕ Edge) ⊕ Bool :=
  if hv : i.val < publicWidth G then .inl (.inl (j,⟨i.val,hv⟩))
  else if hi : i.val-publicWidth G < inner then
    (G.interior j ⟨i.val-publicWidth G,hi⟩).elim (.inr false) (.inl ∘ .inr)
  else .inr false

/-- The visible values of the actual physical team, including the designated pin bits. -/
def publicBits (team : Fin (R+1)) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (u : Fin r × Fin (publicWidth G)) : Bool :=
  ((G.processorFields team pin ext 0 0 0).row u.1)[u.2.val]'(by
    rw [(G.processorFields team pin ext 0 0 0).row_length u.1]
    simpa [publicWidth,Wiring.pinLayout,RoutingISA.Pins.Layout.stride,RoutingISA.Pins.Layout.offset,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm, two_mul] using u.2.isLt)

/-- The rewired Boolean input recovers the signed processor word on every
combination of actual private links, global exterior links and pin. -/
theorem source_read (team : Fin (R+1)) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (privateBits : Edge → Bool) (j : Fin r) (i : Fin n) :
    (source G j i).elim (Sum.elim (publicBits G team pin ext) privateBits) id =
      G.word pin ext privateBits team j i := by
  let row := (G.processorFields team pin ext 0 0 0).row j
  have len : row.length = publicWidth G := by
    change ((G.processorFields team pin ext 0 0 0).row j).length = _
    rw [(G.processorFields team pin ext 0 0 0).row_length j]
    simp [publicWidth,Wiring.pinLayout,RoutingISA.Pins.Layout.stride,RoutingISA.Pins.Layout.offset]
    omega
  have h := G.word_processorFields team j pin ext privateBits 0 0 0
  change List.ofFn (G.word pin ext privateBits team j) = row ++ _ ++ _ at h
  have hi := congrArg (fun l : List Bool => l[i.val]?) h
  rw [List.getElem?_eq_getElem (by simp), List.getElem_ofFn] at hi
  change some (G.word pin ext privateBits team j i) = _ at hi
  by_cases hv : i.val < publicWidth G
  · simp only [source, dite_eq_left hv, Sum.elim_inl, publicBits]
    rw [List.getElem?_append_left (by simp only [List.length_append, len, List.length_ofFn]; omega),
      List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)] at hi
    exact (Option.some.inj hi).symm
  · by_cases he : i.val-publicWidth G < inner
    · simp only [source, dite_eq_right hv, dite_eq_left he]
      rw [List.getElem?_append_left (by simp only [List.length_append, len, List.length_ofFn]; omega),
        List.getElem?_append_right (by omega), len, List.getElem?_eq_getElem (by simpa using he),
        List.getElem_ofFn] at hi
      cases heq : G.interior j ⟨i.val-publicWidth G,he⟩ <;> simpa [heq] using (Option.some.inj hi).symm
    · simp only [source, dite_eq_right hv, dite_eq_right he, Sum.elim_inr, id_eq]
      rw [List.getElem?_append_right (by simp only [List.length_append, len, List.length_ofFn]; omega),
        List.length_append, len, List.length_ofFn, List.getElem?_eq_getElem (by
          simp only [List.length_replicate]
          change i.val - (publicWidth G+inner) < n-(publicWidth G+inner)
          have := i.isLt; omega), List.getElem_replicate] at hi
      exact (Option.some.inj hi).symm

variable {X Y W I : Type} {s : ℕ}

/-- Substitute variables or Boolean constants directly at the operands. No
gate is added, including when many processor inputs use the same interior wire. -/
def gates (f : Projection Bool X Y) : {s : ℕ} → BooleanTranscript.Program X s → BooleanTranscript.Program Y s
  | _, .nil => .nil
  | _, .snoc p (.and a b) => .snoc (gates f p) (.and (a.subst f id) (b.subst f id))
  | _, .snoc p (.not a) => .snoc (gates f p) (.not (a.subst f id))

/-- Rewire the designated result by the same input substitution as the gates. -/
def circuit (f : Projection Bool X Y) (c : BooleanTranscript.Circuit X s) : BooleanTranscript.Circuit Y s :=
  ⟨gates f c.program,c.output.subst f id⟩

private theorem read_ref (f : Projection Bool X Y) (a : Y → Bool) (w : Fin s → Bool) (v : Ref Bool X s) :
    (v.subst f id).read id a w = v.read id (fun i => (f i).elim a id) w := by
  cases v with
  | var i => cases h : f i <;> simp [Ref.read,Ref.subst,h]
  | const | gate => rfl

private theorem run_gates (f : Projection Bool X Y) (p : BooleanTranscript.Program X s) (a : Y → Bool) :
    (gates f p).run a = p.run (fun i => (f i).elim a id) := by
  induction p with
  | nil => rfl
  | snoc p g ih => cases g <;> simp [gates, BooleanTranscript.Program.run, BooleanTranscript.Gate.eval, ih, read_ref]

/-- Evaluation of the physical gate table uses the actual substituted bits. -/
theorem circuit_eval (f : Projection Bool X Y) (c : BooleanTranscript.Circuit X s) (a : Y → Bool) :
    (circuit f c).eval a = c.eval (fun i => (f i).elim a id) := by
  simp [circuit,BooleanTranscript.Circuit.eval,run_gates,read_ref]

/-- Move every interior wire to the private side of the verifier while keeping
each original parse and histogram guess independently named. -/
def projection (f : X → (Y ⊕ I) ⊕ Bool) : Projection Bool (X ⊕ W) (Y ⊕ (I ⊕ W))
  | .inr w => .inl (.inr (.inr w))
  | .inl x => (f x).elim (fun yi => .inl (yi.map id Sum.inl)) Sum.inr

end ParseBatch.Prewire

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0249x1
section


-- SOURCE OAI.Computability.BorderVNP.ParseBatchPrewireBudget
section
/-! # Bit volume of the interior-wired physical verifier -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch.Prewire

open VPVNP BooleanTranscript TeamContraction
open scoped Classical

variable {X Y I W J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype W] [Fintype J] {s : ℕ}

/-- Rewiring keeps all gate and weight sites. When private edge names and public
slots fit in the original input count, the physical bit volume can only decrease. -/
theorem rewire_volume (f : X → (Y ⊕ I) ⊕ Bool) (c : BooleanTranscript.Circuit (X ⊕ W) s)
    (w : J → W) (h : Fintype.card Y + Fintype.card I ≤ Fintype.card X) :
    (BooleanLayout.layout (circuit (projection f) c) (fun j => Sum.inr (w j))).network.bitVolume ≤
      (BooleanLayout.layout c w).network.bitVolume := by
  unfold Crossing.Network.bitVolume
  rw [Layout.volume_eq,Layout.volume_eq, Layout.uses_eq, Layout.uses_eq]
  simp only [BooleanLayout.layout, Layout.ofArguments, BooleanLayout.Hidden, Fintype.card_sum]
  omega

/-- The actual frame, boundary and comparator variables of one physical team
fit in its interior slot budget. No edge is introduced for a zero clamp. -/
theorem tape_edges_le (r k w e W : ℕ) (hr : 0 < r) :
    Fintype.card (Wires.Edge r k w e W) ≤ r * Wires.innerWidth r k w e W := by
  let d := Nat.clog 2 r
  have hc := (TeamSorting.padding_lt_twice hr).le
  change 2^d ≤ 2*r at hc
  have h₁ := Nat.mul_le_mul_right (Wires.frameWidth k w) (Nat.sub_le r 1)
  have h₂ := Nat.mul_le_mul_right (5*W) ((Nat.sub_le (2^d) 1).trans hc)
  have h₃ := Nat.mul_le_mul_left (RAMLayout.layerCount d)
    (Nat.mul_le_mul_right (RAMLayout.blockBits (2^e) W) hc)
  simp only [Wires.Edge, Wires.SortEdge, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin]
  change (r-1)*Wires.frameWidth k w +
    ((2^d-1)*(5*W) + Fintype.card (RAMLayout.Layer d)*(2^d*RAMLayout.blockBits (2^e) W)) ≤ _
  rw [Fintype.card_congr (RAMLayout.layerEquiv d), Fintype.card_fin]
  refine (Nat.add_le_add h₁ (Nat.add_le_add h₂ h₃)).trans ?_
  change r*Wires.frameWidth k w + (2*r*(5*W) + RAMLayout.layerCount d*(2*r*RAMLayout.blockBits (2^e) W)) ≤
    r*(2*Wires.frameWidth k w + 2*(10*W + TeamTapeInputRoute.comparisonSize d e W))
  simp only [RAMLayout.layerCount, RAMLayout.blockBits, TeamTapeInputRoute.comparisonSize]
  nlinarith [Nat.zero_le (r * Wires.frameWidth k w),
    Nat.zero_le ((d+1).choose 2 * r * 2^e * W), Nat.zero_le (r * W)]

/-- The original slot count covers the active public leaves and all shared
private variables before any routing, with the actual padded input width. -/
theorem card_public_private_le {R r t d link inner n : ℕ} {Edge : Type} [Fintype Edge]
    (G : Wiring R r t d link inner n Edge) (he : Fintype.card Edge ≤ r*inner) :
    Fintype.card (Fin r × Fin (publicWidth G)) + Fintype.card Edge ≤ Fintype.card (Fin r × Fin n) := by
  simp only [Fintype.card_prod,Fintype.card_fin]
  exact (Nat.add_le_add_left he _).trans ((Nat.mul_add ..).symm.le.trans
    (Nat.mul_le_mul_left r G.fits))

end ParseBatch.Prewire

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewPortReads
section
/-! # Reading the three public fields of a processor

The coordinates are the physical bit offsets in the prewired Boolean input.
Exterior partners are enumerated in the local order that skips the current team.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open TeamContraction ParseBatch

variable {R r t d link inner n : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
  (team : Fin (R+1)) (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (j : Fin r)

private theorem lookup (i : Fin (Prewire.publicWidth G)) :
    some (Prewire.publicBits G team pin ext (j,i)) =
      (((G.program ++ List.ofFn (G.literal team j)) ++
        List.ofFn (fun off : Fin (R*link) =>
          let kb := finProdFinEquiv.symm off
          ext (Layout.blockOf team (team.succAbove kb.1) (team.ne_succAbove kb.1), j, kb.2))) ++
        List.ofFn (fun a : Fin (G.program.length+t) => liveBit team pin (finProdFinEquiv (j,a)).val))[i.val]? := by
  let fields := G.processorFields team pin ext 0 0 0
  have hi : i.val < (fields.row j).length := by
    rw [fields.row_length j]
    simpa [Prewire.publicWidth, Wiring.pinLayout, RoutingISA.Pins.Layout.stride,
      RoutingISA.Pins.Layout.offset, two_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using i.isLt
  change some ((fields.row j)[i.val]'hi) = _
  rw [← List.getElem?_eq_getElem hi]
  apply congrArg (fun l : List Bool => l[i.val]?)
  change (((G.program ++ List.ofFn (G.literal team j)) ++
    (Layout.exteriorRows team j (assignments ext (fun _ (_ : Edge) => false))).flatten) ++ _) = _
  rw [Layout.flatten_exteriorRows team j _ pin]
  rfl

/-- The first field reads a bit of the processor's program followed by its literal tail. -/
theorem publicBits_literal (a : Fin (G.program.length+t)) :
    Prewire.publicBits G team pin ext (j, ⟨a.val, by
      unfold Prewire.publicWidth
      have := a.isLt
      omega⟩) =
      (G.program ++ List.ofFn (G.literal team j))[a.val]'(by simp) := by
  apply Option.some.inj
  rw [lookup]
  rw [List.getElem?_append_left (by simp only [List.length_append, List.length_ofFn]; omega),
    List.getElem?_append_left (by simp), List.getElem?_eq_getElem (by simp)]

private theorem exterior_lt (k : Fin R) (b : Fin link) : k.val*link+b.val < R*link := by
  simpa [finProdFinEquiv_apply_val, Nat.add_comm, Nat.mul_comm] using (finProdFinEquiv (k,b)).isLt

/-- A partner field reads the common exterior wire of the two teams at the same
processor and the same within-link bit. -/
theorem publicBits_exterior (k : Fin R) (b : Fin link) :
    Prewire.publicBits G team pin ext (j, ⟨G.program.length+t+(k.val*link+b.val), by
      unfold Prewire.publicWidth
      have := exterior_lt k b
      omega⟩) =
      ext (Layout.blockOf team (team.succAbove k) (team.ne_succAbove k), j, b) := by
  have hk := exterior_lt k b
  have pos : (finProdFinEquiv (k,b)).val = k.val*link+b.val := by
    simp only [finProdFinEquiv_apply_val]
    ac_rfl
  apply Option.some.inj
  rw [lookup, List.getElem?_append_left (by simp only [List.length_append, List.length_ofFn]; omega),
    List.getElem?_append_right (by simp only [List.length_append, List.length_ofFn]; omega)]
  simp only [List.length_append, List.length_ofFn, Nat.add_sub_cancel_left]
  rw [← pos, List.getElem?_eq_getElem (by
    simp only [List.length_ofFn]
    exact (finProdFinEquiv (k,b)).isLt), List.getElem_ofFn]
  simp only [Fin.eta, Equiv.symm_apply_apply]

/-- The final field reads the flat live-pin coordinate for this processor. -/
theorem publicBits_pin (a : Fin (G.program.length+t)) :
    Prewire.publicBits G team pin ext (j, ⟨G.program.length+t+R*link+a.val, by
      unfold Prewire.publicWidth
      have := a.isLt
      omega⟩) =
      liveBit team pin (finProdFinEquiv (j,a)).val := by
  apply Option.some.inj
  rw [lookup, List.getElem?_append_right (by simp only [List.length_append, List.length_ofFn]; omega)]
  simp only [List.length_append, List.length_ofFn, Nat.add_sub_cancel_left]
  rw [List.getElem?_eq_getElem (by simp), List.getElem_ofFn]

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchPrewireValue
section
/-! # Summation of the physical within-team variables before placement -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch.Prewire

open VPVNP BooleanTranscript
open scoped BigOperators Classical

variable {X Y I W J A : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype W] [Fintype J]
    [CommSemiring A] {s : ℕ} (f : X → (Y ⊕ I) ⊕ Bool) (c : BooleanTranscript.Circuit (X ⊕ W) s)
    (weighted : J → W) (weight : J → Bool → A)

/-- Free public slots, private team links and clamps assign each original query bit. -/
def readInput (y : Y → Bool) (privateBits : I → Bool) (x : X) : Bool :=
  (f x).elim (Sum.elim y privateBits) id

/-- The rewired physical network sums each interior wire assignment exactly once.
Repeated uses in the old query refer to the same bit of that assignment. -/
theorem rewire_value (y : Y → Bool) :
    let c' := circuit (projection f) c
    let w' : J → I ⊕ W := fun j => Sum.inr (weighted j)
    (BooleanLayout.layout c' w').network.value
      ((BooleanLayout.layout c' w').tables (BooleanLayout.factor c' weight)) (fun i _ => y i) =
    ∑ h : I → Bool, (BooleanLayout.layout c weighted).network.value
      ((BooleanLayout.layout c weighted).tables (BooleanLayout.factor c weight))
      (fun i _ => readInput f y h i) := by
  dsimp only
  rw [BooleanLayout.value_eq]
  simp_rw [BooleanLayout.value_eq]
  let term (p : (I → Bool) × (W → Bool)) :=
    if c.eval (Sum.elim (readInput f y p.1) p.2) then ∏ j, weight j (p.2 (weighted j)) else 0
  trans ∑ p, term p
  · apply Finset.sum_equiv (Equiv.sumArrowEquivProdArrow I W Bool) (fun _ => by simp)
    intro z _
    rw [circuit_eval]
    have he : (fun i : X ⊕ W => (projection f i).elim (Sum.elim y z) id) =
        Sum.elim (readInput f y (z ∘ Sum.inl)) (z ∘ Sum.inr) := by
      funext i
      rcases i with x | w
      · rcases h : f x with yi | b
        · rcases yi with y' | p <;> simp [projection,readInput,h]
        · simp [projection,readInput,h]
      · rfl
    rw [he]
    rfl
  · rw [Fintype.sum_prod_type]

end ParseBatch.Prewire

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewPorts
section
/-! # The literal, exterior and pin slots of a physical public port

A bit of an unordered exterior cable has two ends. The team at either end
reads it in the row for the same processor, at the skipped rank of the other
team. Literal and pin slots retain their individual processor addresses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open TeamContraction

/-- Each processor keeps two distinct fields of width `w`, for the literal
(left summand) and the additional pin input (right summand). -/
abbrev FreePort (R r w : ℕ) := Fin (R+1) × Fin r × (Fin w ⊕ Fin w)

/-- Team, processor and bit position of the physical public input. -/
abbrev PublicPort (R r w link : ℕ) := Fin (R+1) × Fin r × Fin (2*w+R*link)

abbrev RowField (R w link : ℕ) := Fin w ⊕ ((Fin R × Fin link) ⊕ Fin w)

def rowFieldEquiv (R w link : ℕ) : RowField R w link ≃ Fin (2*w+R*link) :=
  ((Equiv.sumCongr (Equiv.refl _)
    ((Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv)).trans
    finSumFinEquiv).trans (finCongr (by omega))

def portFields (R r w link : ℕ) :
    FreePort R r w ⊕ (Bool × Exterior R r link) ≃ Fin (R+1) × Fin r × RowField R w link where
  toFun
    | .inl (u,j,.inl a) => (u,j,.inl a)
    | .inl (u,j,.inr a) => (u,j,.inr (.inr a))
    | .inr (s,b,j,z) =>
      let ends := endpointEquiv R (s,b)
      (ends.1,j,.inr (.inl (ends.2,z)))
  invFun
    | (u,j,.inl a) => .inl (u,j,.inl a)
    | (u,j,.inr (.inr a)) => .inl (u,j,.inr a)
    | (u,j,.inr (.inl (k,z))) =>
      let ends := (endpointEquiv R).symm (u,k)
      .inr (ends.1,ends.2,j,z)
  left_inv := by
    rintro (⟨u,j,a | a⟩ | ⟨s,b,j,z⟩)
    · rfl
    · rfl
    · dsimp only
      simp
  right_inv := by
    rintro ⟨u,j,a | (⟨k,z⟩ | a)⟩
    · rfl
    · dsimp only
      simp
    · rfl

/-- Every public port is either a free literal/pin slot or one of the two
ordered ends of a bit of the original global exterior assignment. -/
def publicPortEquiv (R r w link : ℕ) :
    FreePort R r w ⊕ (Bool × Exterior R r link) ≃ PublicPort R r w link :=
  (portFields R r w link).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (rowFieldEquiv R w link)))

variable {R r w link : ℕ}

/-- Literal bits occupy the initial contiguous segment of a processor. -/
theorem publicPortEquiv_literal (u : Fin (R+1)) (j : Fin r) (a : Fin w) :
    publicPortEquiv R r w link (.inl (u,j,.inl a)) = (u,j,⟨a.val,by have := a.isLt; omega⟩) := rfl

/-- The additional pin field starts immediately after the partner fields. -/
theorem publicPortEquiv_pin (u : Fin (R+1)) (j : Fin r) (a : Fin w) :
    publicPortEquiv R r w link (.inl (u,j,.inr a)) =
      (u,j,⟨w+R*link+a.val,by have := a.isLt; omega⟩) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Fin.ext ?_))
  · rfl
  · rfl
  change w + (R*link+a.val) = w+R*link+a.val
  omega

/-- The two physical occurrences of an exterior bit share their processor
index and their offset within the partner field. -/
theorem publicPortEquiv_exterior (s : Bool) (b : Routing.Block (R+1)) (j : Fin r) (z : Fin link) :
    publicPortEquiv R r w link (.inr (s,b,j,z)) = (fieldTeam b s,j,
      ⟨w+((fieldRank b s).val*link+z.val),by
        have h := (finProdFinEquiv (fieldRank b s,z)).isLt
        change z.val + link*(fieldRank b s).val < R*link at h
        rw [Nat.mul_comm link, Nat.add_comm z.val] at h
        omega⟩) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Fin.ext ?_))
  · rfl
  · rfl
  change w + (z.val + link*(fieldRank b s).val) = w + ((fieldRank b s).val*link+z.val)
  rw [Nat.mul_comm link, Nat.add_comm z.val]

/-- Install the public bit partition in any stored presentation of the final
physical port set, preserving both the processor order and the exterior pairing. -/
def storedPortEquiv {P : Type} (physical : PublicPort R r w link ≃ P) :
    FreePort R r w ⊕ (Bool × Exterior R r link) ≃ P :=
  (publicPortEquiv R r w link).trans physical

variable {t d inner n : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)

/-- Read the literal or the live (possibly clamped) pin input before exterior sewing. -/
def freeBits (pin : Fin d → Bool) : FreePort R r (G.program.length+t) → Bool
  | (u,j,.inl a) => (G.program ++ List.ofFn (G.literal u j))[a.val]'(by simp)
  | (u,j,.inr a) => liveBit u pin (finProdFinEquiv (j,a)).val

/-- At every named end the prewired physical table reads the original
literal, pin or common exterior bit specified by the partition. -/
theorem publicBits_at (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (x : FreePort R r (G.program.length+t) ⊕ (Bool × Exterior R r link)) :
    let p := publicPortEquiv R r (G.program.length+t) link x
    ParseBatch.Prewire.publicBits G p.1 pin ext p.2 =
      Sum.elim (freeBits G pin) (fun e => ext e.2) x := by
  rcases x with ⟨u,j,a | a⟩ | ⟨s,b,j,z⟩
  · dsimp only
    rw [publicPortEquiv_literal]
    exact publicBits_literal G u pin ext j a
  · dsimp only
    rw [publicPortEquiv_pin]
    exact publicBits_pin G u pin ext j a
  · dsimp only
    rw [publicPortEquiv_exterior]
    calc
      _ = ext (Layout.blockOf (fieldTeam b s) ((fieldTeam b s).succAbove (fieldRank b s))
        ((fieldTeam b s).ne_succAbove (fieldRank b s)),j,z) :=
        publicBits_exterior G (fieldTeam b s) pin ext j (fieldRank b s) z
      _ = ext (b,j,z) := by simp only [succAbove_fieldRank, blockOf_fieldTeam]

/-- At every position in the whole physical row the inverse partition reads
the same bit as the processor's actual prewired input. -/
theorem publicBits_equiv (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (p : PublicPort R r (G.program.length+t) link) :
    ParseBatch.Prewire.publicBits G p.1 pin ext p.2 =
      Sum.elim (freeBits G pin) (fun e => ext e.2)
        ((publicPortEquiv R r (G.program.length+t) link).symm p) := by
  simpa only [Equiv.apply_symm_apply] using
    publicBits_at G pin ext ((publicPortEquiv R r (G.program.length+t) link).symm p)

/-- Reading through any saved numbering of the physical input ports preserves
the free fields and both occurrences of every globally shared exterior bit. -/
theorem publicBits_stored {P : Type} (physical : PublicPort R r (G.program.length+t) link ≃ P)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (p : P) :
    ParseBatch.Prewire.publicBits G (physical.symm p).1 pin ext (physical.symm p).2 =
      Sum.elim (freeBits G pin) (fun e => ext e.2) ((storedPortEquiv physical).symm p) :=
  publicBits_equiv G pin ext (physical.symm p)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalFreeGroups
section
/-! # The real literal and pin fields as one public word per team and grid tile

The coordinate includes the gap occupied by the exterior fields. The sparse
delivery writer and the unchanged local factors use the same position inside
the site's input word. Unused positions may take arbitrary values.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Packing.Directory Function

variable {R r w link V g : ℕ}

/-- One surviving input word per team and original site, in team-major order. -/
abbrev FreeBlock (R V : ℕ) := Fin (R+1) × Fin V

/-- Original public row and slot within the team, including exterior fields. -/
def teamOrdinal (p : PublicPort R r w link) : Fin (r*(2*w+R*link)) := finProdFinEquiv p.2

/-- The numerical slot in a team's processor array. -/
theorem teamOrdinal_val (p : PublicPort R r w link) :
    (teamOrdinal p).val = p.2.1.val*(2*w+R*link)+p.2.2.val := by
  simp only [teamOrdinal,finProdFinEquiv_apply_val]
  ac_rfl

/-- Split a team's original processor ordinals at the grid site block boundaries. -/
def publicLane (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g) :
    PublicPort R r w link ↪ Σ _ : FreeBlock R V, Fin g where
  toFun p :=
    let a := (teamOrdinal p).val
    ⟨(p.1,⟨a/g,(Nat.div_lt_iff_lt_mul hg).mpr ((teamOrdinal p).isLt.trans_le room)⟩),
      ⟨a%g,Nat.mod_lt _ hg⟩⟩
  inj' := by
    intro p q h
    have ht := congrArg (fun a : Σ _ : FreeBlock R V, Fin g => a.1.1) h
    have hs := congrArg (fun a : Σ _ : FreeBlock R V, Fin g => a.1.2.val*g+a.2.val) h
    change (teamOrdinal p).val/g*g+(teamOrdinal p).val%g =
      (teamOrdinal q).val/g*g+(teamOrdinal q).val%g at hs
    simp only [Nat.div_add_mod'] at hs
    exact Prod.ext ht (finProdFinEquiv.injective (Fin.ext hs))

/-- The literal and pin slots alone are injected into the same padded site words. -/
def freeLane (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g) :
    FreePort R r w ↪ Σ _ : FreeBlock R V, Fin g :=
  (Embedding.inl.trans (publicPortEquiv R r w link).toEmbedding).trans (publicLane hg room)

/-- The literal and the additional pin field select the physical offsets used by
the native placement writer. -/
def freeFieldOrdinal (p : Fin r) (f : Fin 2) (j : Fin w) (R link : ℕ) :=
  p.val*(2*w+R*link)+f.val*(w+R*link)+j.val

/-- The free port selected by the placement writer's field index. -/
def fromField (t : Fin (R+1)) (p : Fin r) (f : Fin 2) (j : Fin w) : FreePort R r w :=
  (t,p,if f=0 then .inl j else .inr j)

/-- The actual ordinal has the original processor offset, even when its site
contains both exterior and free fields. -/
theorem fromField_ordinal (t : Fin (R+1)) (p : Fin r) (f : Fin 2) (j : Fin w) (link : ℕ) :
    (teamOrdinal (publicPortEquiv R r w link (.inl (fromField t p f j)))).val =
      freeFieldOrdinal p f j R link := by
  rw [teamOrdinal_val]
  fin_cases f <;> simp [fromField,freeFieldOrdinal,publicPortEquiv_literal,publicPortEquiv_pin,Nat.add_assoc]

/-- Team, site and lane of either field, in the stable row-major storage order. -/
theorem freeLane_field (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)
    (t : Fin (R+1)) (p : Fin r) (f : Fin 2) (j : Fin w) :
    let a := freeLane hg room (fromField t p f j)
    a.1.1 = t ∧ a.1.2.val = freeFieldOrdinal p f j R link/g ∧ a.2.val = freeFieldOrdinal p f j R link%g := by
  refine ⟨?_,?_,?_⟩
  · change (publicPortEquiv R r w link (.inl (fromField t p f j))).1 = t
    fin_cases f <;> simp [fromField,publicPortEquiv_literal,publicPortEquiv_pin]
  · exact congrArg (· /g) (fromField_ordinal t p f j link)
  · exact congrArg (· %g) (fromField_ordinal t p f j link)

/-- Fill only the addressed free coordinates. The exterior and trailing padding lanes
retain their chosen initial values. -/
noncomputable def fillFree (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)
    (input : FreePort R r w → Bool) (unused : (Σ _ : FreeBlock R V, Fin g) → Bool) :
    Crossing.Ports (fun _ : FreeBlock R V => g) :=
  fun a j => Function.extend (freeLane hg room) input unused ⟨a,j⟩

/-- Restricting the grouped words recovers every individual literal and pin bit. -/
theorem fillFree_read (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)
    (input : FreePort R r w → Bool) (unused : (Σ _ : FreeBlock R V, Fin g) → Bool) (p : FreePort R r w) :
    let a := freeLane hg room p
    fillFree hg room input unused a.1 a.2 = input p :=
  (freeLane hg room).injective.extend_apply ..

/-- Directory dimensions of the two free fields, with one supplied word per original
team and site and the real processor spacing. -/
def freeDirectory (R r w link V g entries desc : ℕ) : Packing.Directory.Layout :=
  { teams := R+1, processors := r, literal := w, link := link, fields := 2, sites := V,
    block := g, entries := entries, description := desc }

/-- Every physical free lane belongs to an actual emitted delivery. The receiver
reads its group's cell-local base plus exactly the surviving lane number. -/
theorem freeLane_delivered (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g) (entries desc : ℕ)
    (pp lp : ℕ → ℕ × ℕ) (t : Fin (R+1)) (p : Fin r) (f : Fin 2) (j : Fin w) :
    let D := freeDirectory R r w link V g entries desc
    let a := freeLane hg room (fromField t p f j)
    let dest := lp (a.1.1.val*V+a.1.2.val)
    ∃ row ∈ D.directory pp lp, ∃ off < row.width, row.team = t.val ∧ row.processor = p.val ∧
      row.field = f.val ∧ row.offset+off = j.val ∧ row.cell = dest.1 ∧ row.slot+off = dest.2+a.2.val := by
  intro D a dest
  obtain ⟨team,site,lane⟩ := freeLane_field hg room t p f j
  change a.1.1 = t at team
  change a.1.2.val = _ at site
  change a.2.val = _ at lane
  dsimp only [dest]
  rw [team,site,lane]
  exact D.live_delivered pp lp t p f hg j

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0270x1
section


-- SOURCE OAI.Computability.BorderVNP.TransmissionSourceRegion
section
/-! # Every populated literal or pin source is in its initialized processor array -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

open BorderVNP.RoutingISA



private theorem live_offset (d : Layout) (lp : ℕ → ℕ × ℕ) (t p f k e : ℕ)
    (he : e < (d.liveRow lp t p f k).width) : (d.liveRow lp t p f k).offset + e < d.literal := by
  let a := p*d.stride+f*(d.literal+(d.teams-1)*d.link)
  let s := slice a d.literal d.block k
  change e < s.2 at he
  obtain ⟨_,hi,_,_⟩ := (mem_slice_iff a d.literal d.block k (s.1+e)).mp
    ⟨Nat.le_add_right ..,Nat.add_lt_add_left he _⟩
  change s.1+e < a+d.literal at hi
  change s.1-a+e < d.literal
  have h : a ≤ s.1 := le_max_left ..
  omega

/-- Compaction can remove empty slices, but every represented bit refers to a true
processor and to a fitted lane of its source field. -/
theorem Layout.populated_source_bounds (d : Layout) (pp lp : ℕ → ℕ × ℕ) {r : Row}
    (hr : r ∈ d.directory pp lp) (hp : 0 < d.processors) {e : ℕ} (he : e < r.width) :
    r.processor < d.processors ∧ r.offset+e < d.literal := by
  obtain ⟨i,_,rfl,_⟩ := (d.mem_directory_iff pp lp r).mp hr
  by_cases part : i < 2*d.entries <;> simp only [row,part,ite_true,ite_false] at he ⊢
  · exact ⟨Nat.mod_lt _ hp,(tail_field_bounds d pp _ _ _ he).2⟩
  · exact ⟨Nat.mod_lt _ hp,live_offset d lp _ _ _ _ _ he⟩

/-- Source-address protection requires just the ends of the processor input and
substitution arrays, uniformly in all populated data rows. -/
theorem Layout.source_below (d : Layout) (pp lp : ℕ → ℕ × ℕ) {r : Row}
    (hr : r ∈ d.directory pp lp) (hp : 0 < d.processors) {e : ℕ} (he : e < r.width)
    (L : Pins.Layout) (processors : d.processors = L.processors) (literal : d.literal = L.literal)
    (origin : ℕ) (input : L.processors*L.stride ≤ origin) (substitute : L.ibase+L.count ≤ origin) :
    r.sourceBase L + e < origin := by
  obtain ⟨pproc,off⟩ := d.populated_source_bounds pp lp hr hp he
  rw [processors] at pproc
  rw [literal] at off
  by_cases fld : r.field = 0
  · simpa [Row.sourceBase,fld,Nat.add_assoc] using (literal_address_lt L pproc off).trans_le input
  · have h : r.processor*L.literal+(r.offset+e) < L.count :=
      (Nat.add_lt_add_left off _).trans_le ((Nat.succ_mul _ _).symm ▸ Nat.mul_le_mul_right L.literal pproc)
    simpa [Row.sourceBase,fld,Nat.add_assoc] using (Nat.add_lt_add_left h L.ibase).trans_le substitute

end Packing.Directory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionBudget
section
/-! # Uniform time constants for reading public ranges and their incident bits -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- An unrelated team pays only the descriptor overhead; an incident team scans its width
once even if both endpoints are local. -/
def Range.incident (row : Range w) (team : Word w) : ℕ :=
  if team = row.teamA ∨ team = row.teamB then row.width.val else 0

/-- The longest single-bit handler, including the full addressed two-hop calculation,
fits in a fixed 256-slot budget. -/
theorem bitCode_budget (mode : Role) : mode.bitCode.slots+2 ≤ 256 := by cases mode <;> decide

/-- Executing the payload on one team costs a constant times its incident bit width. -/
theorem Range.teamCost_le (row : Range w) (team : Word w) : row.teamCost team ≤ 256*row.incident team := by
  by_cases h : team = row.teamA ∨ team = row.teamB
  · rw [Range.teamCost,Range.incident,ite_eq_left h]
    cases row.selected team with
    | none => exact Nat.zero_le _
    | some role =>
      cases role with
      | none => exact Nat.zero_le _
      | some mode =>
        exact (Nat.mul_le_mul_left _ (bitCode_budget mode)).trans_eq (Nat.mul_comm ..)
  · have ha : team ≠ row.teamA := fun he => h (.inl he)
    have hb : team ≠ row.teamB := fun he => h (.inr he)
    have hs : row.selected team =
        if row.kind = 0 then some none else if row.kind = 1 then some none else none := by
      change (if row.kind = 0 then
        (if team = row.teamA then (if row.teamA=row.teamB then some (some Role.sharedHere) else some (some Role.receiveA))
         else if team=row.teamB then some (some Role.receiveB) else some none) else
         if row.kind=1 then (if team=row.teamA then (if row.teamA=row.teamB then some (some Role.dataHere) else some (some Role.sendData))
          else if team=row.teamB then some (some Role.receiveB) else some none) else none) = _
      simp [ha,hb]
    rw [Range.teamCost,hs,Range.incident,ite_eq_right h]
    split <;> first | rfl | split <;> rfl

/-- The concrete bound used when inserting the transmission fragment into the team clock.
It is linear in the number of public records plus the incident bit width at this team. -/
theorem directory_tick_bound (rows : ℕ → Range w) (team : Word w) (count : ℕ) :
    setup.slots + (20+decision.depth)*count +
      (∑ i ∈ Finset.range count, (rows i).teamCost team) + 1 ≤
      256*(1+count+∑ i ∈ Finset.range count, (rows i).incident team) := by
  have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.range count) => (rows i).teamCost_le team)
  rw [← Finset.mul_sum] at h
  have hs : setup.slots + 1 ≤ 256 := by decide
  have hd : 20+decision.depth ≤ 256 := by decide
  have ht := Nat.mul_le_mul_right count hd
  omega

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0287x2
section


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometrySiteTail
section
/-! # Public ordinals bounding the merged record and report fields of a cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open CellSparse CellSparse.Packet


variable {C : ℕ} {S Orig : Type}

/-- Local offset of the record count after the two header words and all public boxes. -/
def Directory.tailStart (D : Directory S Orig C) (c : Fin C) : ℕ :=
  (select c (D.headers++D.boxRows)).length

/-- Length of the final public chunk (merged sparse records and report vectors). -/
def Directory.tailSize (D : Directory S Orig C) (c : Fin C) : ℕ :=
  (fieldList record (D.cellRecords c) ++ fieldList vector (D.reports c)).length

/-- The first word of the final public chunk is the cell's row count, and the
last is the final word of its nonempty report section. These are global ordinals
in different sections, but all intervening words of other cells are skipped by
the stable geometry sort. -/
def Directory.tailSpan (D : Directory S Orig C) (c : Fin C) :
    Span D.words c (D.tailStart c) (D.tailSize c) := by
  let counts := fun a : Fin C => [(D.cellRecords a).length]
  let reports := fun a : Fin C => fieldList vector (D.reports a)
  let preCount := D.headers ++ D.boxRows ++ siteRows id counts ((List.finRange C).take c.val)
  let postCount := siteRows id counts ((List.finRange C).drop (c.val+1)) ++ D.recordRows ++ D.reportRows
  let preReport := D.headers ++ D.boxRows ++ D.counts ++ D.recordRows ++
    siteRows id reports ((List.finRange C).take c.val)
  let postReport := siteRows id reports ((List.finRange C).drop (c.val+1))
  have hc : D.words = preCount++tag c (counts c)++postCount := by
    simp only [Directory.words,Directory.counts,finRange_split counts c,preCount,postCount,counts,List.append_assoc]
  have hr : D.words = preReport++tag c (reports c)++postReport := by
    simp only [Directory.words,Directory.reportRows,finRange_split reports c,preReport,postReport,reports,List.append_assoc]
  have cspan := span c preCount (counts c) postCount hc (by simp [counts])
  have rspan := span c preReport (reports c) postReport hr (by simp [reports,fieldList])
  have before : (select c preCount).length = D.tailStart c := by
    simp [preCount,Directory.tailStart,cell_prefix_empty]
  have records : select c D.recordRows = (D.cellRecords c).flatMap record := by
    simp [Directory.recordRows,Directory.cellRecords,select_sites,List.flatMap_assoc]
  have last : (select c preReport).length+(reports c).length-1 = D.tailStart c+D.tailSize c-1 := by
    simp only [preReport,select_append,cell_prefix_empty,List.append_nil,Directory.counts,select_cells,
      records,reports,Directory.tailStart,Directory.tailSize,List.length_append,List.length_nil,fieldList,List.length_cons]
    omega
  exact ⟨before ▸ cspan.first,last ▸ rspan.last⟩

end CellPacketGeometry.SiteWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSpecializedFlatReplay
section
/-! # Flat, field-specialized output on the chosen public histories

The last physical move is read on its unrenumbered output. Prior nodes may
store their edges in any prescribed order. The flat output ports and every
original power-word position use the same copy permutation as the reference
epoch. For public systems which include dense ordering in the transition
itself, the stored flat terminal is also available directly.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Replay
open Crossing Shortening Adaptive Packing PlacedStep
open scoped BigOperators Classical

universe u

variable {k steps exp D : ℕ} {P Team Param Gadget E : Type}
  [Fintype Team] [Fintype Param] [Field E] {bits : P → ℕ} {A : ℕ → Type u}

/-- Finiteness of the flat replay input ports, independent of the scalar field. -/
local instance specializedFlatBatchFinite {n : ℕ} : Fintype (Port k Team n) := batchFinite k Team n

/-- Flatten the ports of a network independently of any scalar table. -/
abbrev flatLayout (n : ℕ) (M : Network D (Port k P n) (width bits k n)) :=
  (flattenPack n (⟨M, fun _ _ _ => ()⟩ : Pack D _ _ Unit)).layout

variable (S : System k steps A) (net : ∀ n, A n → Network D (Port k P n) (width bits k n))
  (move : PublicTransition S net Team Param Gadget exp)

/-- Flatten a prescribed public system's actual stored terminal layout, preserving
the exact row-major leaf label on every unary power word. -/
noncomputable def publicFlat (n : ℕ) (hn : n ≤ steps) (a : Fin (k ^ n) → A 0)
    (t : ∀ j, Tracked Team Param Gadget exp (net 0 (a j)))
    (q : (S.histories n hn (leavesEquiv k _ n a)).Index) :
    Tracked (Fin (k ^ n) × Team) Param Gadget exp
      (flatLayout n (net n ((S.layer n).state ((S.histories n hn (leavesEquiv k _ n a)).term q)))) := by
  let s := publicReplay S net move n hn _ (flatInputs _ n a t) q
  exact ⟨s.flat.tags, s.flat.words.relabel (portEquiv k Team n).symm⟩

/-- The physical stored flat terminals of any exact public transition give the
full input product, even when the public choices and scalar evaluation live
over different fields. -/
theorem publicFlat_sum (values : Gadget → E) (exactMove : PublicTransition.Exact S net move values)
    (n : ℕ) (hn : n ≤ steps) (a : Fin (k ^ n) → A 0)
    (t : ∀ j, Tracked Team Param Gadget exp (net 0 (a j)))
    (x : Ports (fun q : Fin (k ^ n) × P => bits q.2)) :
    (∏ i, ((t i).valued values).tensor (fun p => x (i,p))) =
      ∑ q, ((publicFlat S net move n hn a t q).valued values).tensor x := by
  exact (flat_input_value (net 0) values n a t x).symm.trans
    (sum_publicReplay S net move values exactMove n hn _ (flatInputs _ n a t) (nestedPorts bits k n x))

variable {m : ℕ} [NeZero D] {I K : Type} [Fintype I] [Field K]
  {B : Fin steps → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ} {e : PaidIdentity K D m}
  {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
  (F : Adaptive.Program (B := B) e view) (save : ProgramStorage F) (y : e.Entry → E)
  (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
    MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget)

/-- Specialized private entries just before the storage permutation of the last
round, on the reference program's true geometric output layout. -/
noncomputable def specializedExecuted :
    (n : ℕ) → (hn : n ≤ steps) → (a : Leaves k (A 0) n) →
      Inputs (fun a => (view 0 a).pack.layout) Team Param Gadget exp n a →
      (q : (F.system.histories n hn a).Index) →
      Tracked (Port k Team n) Param Gadget exp (F.executed n ((F.system.histories n hn a).term q)).pack.layout
  | 0, _, _, t, _ => t
  | n+1, hn, a, t, q => by
    let hj := Nat.lt_of_succ_le hn
    let i : Fin steps := ⟨n,hj⟩
    let c := fun j : Fin k => state F n hj.le (a j) (q.1 j)
    exact Tracked.specializedOutput e y hy pos (F.step i c)
      (fun j => specializedReplay F save y hy pos n hj.le (a j) (t j) (q.1 j)) q.2

/-- The actually saved state and the actually executed final move have the same
conditioned tensor at every fixed profile, despite any cable renumbering. -/
theorem specializedExecuted_tensor (n : ℕ) (hn : n ≤ steps) (a : Leaves k (A 0) n)
    (t : Inputs (fun a => (view 0 a).pack.layout) Team Param Gadget exp n a)
    (q : (F.system.histories n hn a).Index) (values : Gadget → E) (x : Ports (width bits k n)) :
    ((specializedReplay F save y hy pos n hn a t q).valued values).tensor x =
      ((specializedExecuted F save y hy pos n hn a t q).valued values).tensor x := by
  cases n with
  | zero => rfl
  | succ n =>
    let hj := Nat.lt_of_succ_le hn
    let i : Fin steps := ⟨n,hj⟩
    let c := fun j : Fin k => state F n hj.le (a j) (q.1 j)
    exact Storage.tracked_tensor (save i c q.2) _ values x

/-- The specialized tagged terminal summand on the chosen physical histogram,
flattened with exactly the public epoch's row-major external port order. -/
noncomputable def specializedTerminal (a : Fin (k ^ steps) → A 0)
    (t : ∀ j, Tracked Team Param Gadget exp (view 0 (a j)).pack.layout) (q : F.Hist a) :
    Tracked (Fin (k ^ steps) × Team) Param Gadget exp (flattenPack steps (F.terminal a q).pack).layout := by
  let s := specializedExecuted F save y hy pos steps le_rfl (leavesEquiv k _ steps a) (flatInputs _ steps a t) q
  exact ⟨s.flat.tags, s.flat.words.relabel (portEquiv k Team steps).symm⟩

/-- Summing the specialized flat tensors over exactly the reference-field
histories preserves the entire formal polynomial on each external input. -/
theorem specializedTerminal_sum (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (a : Fin (k ^ steps) → A 0) (t : ∀ j, Tracked Team Param Gadget exp (view 0 (a j)).pack.layout)
    (x : Ports (fun q : Fin (k ^ steps) × P => bits q.2)) :
    (∏ i, ((t i).valued values).tensor (fun p => x (i,p))) =
      ∑ q : F.Hist a, ((specializedTerminal F save y hy pos a t q).valued values).tensor x := by
  let leaf := fun a => (view 0 a).pack.layout
  let tree := leavesEquiv k _ steps a
  let t' := flatInputs leaf steps a t
  refine (flat_input_value leaf values steps a t x).symm.trans ?_
  refine (sum_specializedReplay F save y hy pos values lookup steps le_rfl tree t' (nestedPorts bits k steps x)).trans ?_
  apply Finset.sum_congr rfl
  intro q _
  exact specializedExecuted_tensor F save y hy pos steps le_rfl tree t' q values (nestedPorts bits k steps x)

end Diagonal.CellEntries.Replay

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewPhysical
section
/-! # Sewing the actual partner fields on a compressed physical pack

An original processor input keeps its initial block number through the
history, although the host of that block moves and its sparse name may
change. A paired interval uses the two resulting stored vertices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening CellEntries TeamContraction ParseBatch
open scoped BigOperators Classical

variable {R r w link g D : ℕ} {P : Type}
    {N M : Network D P (fun _ => 1)} {physical : PublicPort R r w link ≃ P}

/-- The initial block of a fine public processor slot, in team-local order. -/
def rawBlock (g : ℕ) (p : PublicPort R r w link) : Fin (R+1) × ℕ :=
  (p.1, (p.2.1.val*(2*w+R*link) + p.2.2.val)/g)

/-- The real final vertex occupied by each original input block. -/
structure BlockHosts (N : Network D P (fun _ => 1)) (physical : PublicPort R r w link ≃ P) (g : ℕ) where
  /-- Vertex where the original team and block are read. -/
  host : Fin (R+1) × ℕ → N.Site
  attach : ∀ p, N.attach (physical p) = host (rawBlock g p)

/-- The initial block association persists under an actual retained-site map. -/
def BlockHosts.retained (h : BlockHosts N physical g) (s : Retains N M) : BlockHosts M physical g :=
  ⟨s.site ∘ h.host,fun p => (s.attach _).trans (congrArg s.site (h.attach p))⟩

/-- Actual live cable intervals, obtained by cutting each processor's
partner field at the site-block boundaries at both ends. -/
abbrev Cables (R r w link g : ℕ) :=
  Pieces (fieldStart (R := R) (r := r) w (2*w+R*link) link) g link

/-- Number of ordered bit positions in the physical cable interval. -/
abbrev cableWidth (c : Cables R r w link g) := pieceWidth _ _ c

/-- The exterior bit named by each physical cable and offset. -/
noncomputable def cableBits (R r w link g : ℕ) :
    (Σ c : Cables R r w link g, Fin (cableWidth c)) ≃ Exterior R r link :=
  (pieceBits _ g).trans (Equiv.prodAssoc _ _ _)

/-- This physical cable bit names the unordered team pair, the original
processor, and the increasing offset within that partner field. -/
theorem cableBits_at (c : Cables R r w link g) (j : Fin (cableWidth c)) :
    cableBits R r w link g ⟨c,j⟩ = (c.1.1,c.1.2,pieceOffset _ _ c j) := rfl

/-- The actual pairing at the terminal host, with literals and pins still free. -/
noncomputable def BlockHosts.bundle (h : BlockHosts N physical g) :
    Bundle N (FreePort R r w) (Cables R r w link g) cableWidth where
  ports := ((Equiv.sumCongr (Equiv.refl _) ((Equiv.refl Bool).prodCongr (cableBits R r w link g))).trans
    (publicPortEquiv R r w link)).trans physical
  endpoint c side := h.host (fieldBlock w (2*w+R*link) link g c side)
  atEnd c side j := by
    change N.attach (physical (publicPortEquiv R r w link
      (.inr (side,c.1.1,c.1.2,pieceOffset _ _ c j)))) = _
    rw [h.attach, publicPortEquiv_exterior, fieldBlock_bit w (2*w+R*link) link g c side j]
    simp only [rawBlock, Nat.add_assoc]

/-- Assigning the physical interval words is exactly assigning one Boolean
to each original exterior wire in the diagonal. -/
noncomputable def exteriorAssignments (R r w link g : ℕ) :
    (Exterior R r link → Bool) ≃ Ports (cableWidth (R := R) (r := r) (w := w) (link := link) (g := g)) :=
  ((cableBits R r w link g).symm.arrowCongr (Equiv.refl Bool)).trans
    (Equiv.piCurry fun _ _ => Bool)

/-- Each bit of the resulting interval word reads the same global wire
assignment as the two physical ends. -/
theorem exteriorAssignments_at (ext : Exterior R r link → Bool) (c : Cables R r w link g)
    (j : Fin (cableWidth c)) :
    exteriorAssignments R r w link g ext c j = ext (cableBits R r w link g ⟨c,j⟩) := rfl

variable {t d inner n : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    {physical : PublicPort R r (G.program.length+t) link ≃ P} (h : BlockHosts N physical g)

/-- The joined inputs, with the physical free literal and pin values, are
the actual prewired processor words at every public slot. -/
theorem physical_inputs (pin : Fin d → Bool) (ext : Exterior R r link → Bool) :
    h.bundle.joined (fun p _ => freeBits G pin p) (exteriorAssignments R r _ link g ext) =
      fun p _ => Prewire.publicBits G (physical.symm p).1 pin ext (physical.symm p).2 := by
  funext p j
  obtain ⟨s,rfl⟩ := h.bundle.ports.surjective p
  rw [Bundle.joined, Equiv.symm_apply_apply]
  let z := (Equiv.sumCongr (Equiv.refl (FreePort R r (G.program.length+t)))
    ((Equiv.refl Bool).prodCongr (cableBits R r (G.program.length+t) link g))) s
  change Bundle.slotValue _ _ s j =
    Prewire.publicBits G (physical.symm (physical (publicPortEquiv R r _ link z))).1 pin ext
      (physical.symm (physical (publicPortEquiv R r _ link z))).2
  rw [physical.symm_apply_apply, publicBits_at G pin ext z]
  cases s <;> rfl

/-- The contraction of this genuine post-sew network on the supplied
literals and pin equals the sum over the original physical exterior
variables, over any coefficient semiring. -/
theorem physical_value {S : Type*} [CommSemiring S] (T : N.Tables S) (pin : Fin d → Bool) :
    h.bundle.layout.value (h.bundle.tables T) (fun p _ => freeBits G pin p) =
      ∑ ext : Exterior R r link → Bool, N.value T
        (fun p _ => Prewire.publicBits G (physical.symm p).1 pin ext (physical.symm p).2) := by
  rw [h.bundle.value]
  let eqv := exteriorAssignments R r (G.program.length+t) link g
  apply Fintype.sum_equiv eqv.symm
  intro y
  exact congrArg (N.value T) ((congrArg (h.bundle.joined _) (eqv.apply_symm_apply y).symm).trans
    (physical_inputs G h pin (eqv.symm y)))

/-- The same physical sum retains the unary owners and the formal
parameter and gadget factors that the cube evaluator consumes. -/
theorem physical_tracked {Team Param Gadget E : Type*} [Fintype Team] [Fintype Param] [CommSemiring E]
    {b : ℕ} (t0 : Tracked Team Param Gadget b N) (values : Gadget → E) (pin : Fin d → Bool) :
    ((h.bundle.tracked t0).valued values).tensor (fun p _ => freeBits G pin p) =
      ∑ ext : Exterior R r link → Bool, (t0.valued values).tensor
        (fun p _ => Prewire.publicBits G (physical.symm p).1 pin ext (physical.symm p).2) :=
  physical_value G h (t0.valued values).table pin

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalTileLookup
section
/-! # Original fine input lane of a terminal team tile -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.TileRuns

open scoped Classical

variable {R r w link g : ℕ}

/-- Fine inputs after sewing, with both ends of a cable distinguished. -/
abbrev Slot (R r w link g : ℕ) :=
  FreePort R r w ⊕ (Bool × Σ c : Cables R r w link g, Fin (cableWidth c))

/-- Decode the public port of a free bit or a physical cable bit. -/
noncomputable def port (R r w link g : ℕ) : Slot R r w link g ≃ PublicPort R r w link :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.refl Bool).prodCongr (cableBits R r w link g))).trans
    (publicPortEquiv R r w link)

/-- The slot at a lane of a tile, including the unoccupied suffix of the final tile. -/
noncomputable def lookup (u : Fin (R+1)) (tile : ℕ) (j : Fin g) : Option (Slot R r w link g) :=
  if h : tile*g+j.val < r*(2*w+R*link) then
    some ((port R r w link g).symm (u,finProdFinEquiv.symm ⟨tile*g+j.val,h⟩)) else none

/-- An occupied lane is identified uniquely by its original team and ordinal. -/
theorem lookup_some (u : Fin (R+1)) (tile : ℕ) (j : Fin g) (a : Slot R r w link g) :
    lookup u tile j = some a ↔ (port R r w link g a).1 = u ∧
      (teamOrdinal (port R r w link g a)).val = tile*g+j.val := by
  unfold lookup
  split
  next h =>
    rw [Option.some.injEq,Equiv.symm_apply_eq]
    constructor
    · intro H
      rw [← H]
      exact ⟨rfl,congrArg Fin.val (finProdFinEquiv.apply_symm_apply _)⟩
    · rintro ⟨hu,hj⟩
      exact Prod.ext hu.symm (finProdFinEquiv.symm_apply_eq.mpr (Fin.ext hj.symm))
  next h =>
    constructor
    · intro H; cases H
    · rintro ⟨_,hj⟩
      exact (h (hj ▸ (teamOrdinal (port R r w link g a)).isLt)).elim

/-- Unoccupied lanes are exactly those after the processor array. -/
theorem lookup_none (u : Fin (R+1)) (tile : ℕ) (j : Fin g) :
    lookup (r := r) (w := w) (link := link) u tile j = none ↔ r*(2*w+R*link) ≤ tile*g+j.val := by
  unfold lookup
  split <;> simp_all

/-- A retained free lane has the same physical tile and within-tile offset. -/
theorem lookup_free_lane {V : ℕ} (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)
    (u : Fin (R+1)) (tile : Fin V) (j : Fin g) (f : FreePort R r w)
    (h : lookup (link := link) u tile.val j = some (.inl f)) :
    freeLane hg room f = ⟨(u,tile),j⟩ := by
  obtain ⟨hu,hj⟩ := (lookup_some ..).mp h
  change (publicPortEquiv R r w link (.inl f)).1 = u at hu
  change (teamOrdinal (publicPortEquiv R r w link (.inl f))).val = tile.val*g+j.val at hj
  let p := publicPortEquiv R r w link (.inl f)
  have div : (teamOrdinal p).val/g = tile.val := (Nat.div_eq_iff hg).mpr (by dsimp [p]; rw [hj]; have := j.isLt; omega)
  have rem : (teamOrdinal p).val%g = j.val := by
    have H := Nat.div_add_mod' (teamOrdinal p).val g
    rw [div] at H
    dsimp only [p] at H ⊢
    omega
  exact Sigma.ext (Prod.ext hu (Fin.ext div)) (heq_of_eq (Fin.ext rem))

/-- Absolute processor-array position of the first lane of this directed cable end. -/
def cableStart (s : Bool) (c : Cables R r w link g) :=
  c.1.2.val*(2*w+R*link)+w+(fieldRank c.1.1 s).val*link + (pieceBounds (fieldStart w (2*w+R*link) link) g c).1

/-- Cable bit ordinals form an affine interval in the original physical input. -/
theorem cable_ordinal (hg : 0 < g) (s : Bool) (c : Cables R r w link g) (j : Fin (cableWidth c)) :
    (teamOrdinal (port R r w link g (.inr (s,⟨c,j⟩)))).val = cableStart s c+j.val := by
  change (teamOrdinal (publicPortEquiv R r w link (.inr (s,c.1.1,c.1.2,pieceOffset _ _ c j)))).val = _
  rw [publicPortEquiv_exterior,teamOrdinal_val]
  dsimp only
  rw [pieceOffset_eq_start_add _ _ hg c j]
  change c.1.2.val*(2*w+R*link)+(w+((fieldRank c.1.1 s).val*link+_)) =
    c.1.2.val*(2*w+R*link)+w+(fieldRank c.1.1 s).val*link+_+j.val
  omega

/-- The team at a sewn cable end is the same original team at each lane. -/
theorem cable_team (s : Bool) (c : Cables R r w link g) (j : Fin (cableWidth c)) :
    (port R r w link g (.inr (s,⟨c,j⟩))).1 = fieldTeam c.1.1 s := by
  change (publicPortEquiv R r w link (.inr (s,c.1.1,c.1.2,pieceOffset _ _ c j))).1 = _
  rw [publicPortEquiv_exterior]

/-- A positive lookup belongs to the physical endpoint's tile. -/
theorem lookup_fieldBlock (u : Fin (R+1)) (tile : ℕ) (k : Fin g) (s : Bool) (c : Cables R r w link g)
    (j : Fin (cableWidth c)) (h : lookup u tile k = some (.inr (s,⟨c,j⟩))) :
    fieldBlock w (2*w+R*link) link g c s = (u,tile) := by
  have hg : 0 < g := Nat.zero_lt_of_lt k.isLt
  obtain ⟨hu,hj⟩ := (lookup_some ..).mp h
  rw [cable_team] at hu
  change (teamOrdinal (publicPortEquiv R r w link (.inr (s,c.1.1,c.1.2,pieceOffset _ _ c j)))).val = _ at hj
  rw [publicPortEquiv_exterior,teamOrdinal_val] at hj
  rw [fieldBlock_bit w (2*w+R*link) link g c s j]
  apply Prod.ext hu
  apply (Nat.div_eq_iff hg).mpr
  dsimp only at hj ⊢
  have := k.isLt
  omega

end Diagonal.ExternalSew.TileRuns

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalTileFree
section
/-! # Convexity of the free literal and pin lanes within one initial block -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.TileRuns

variable {R r w link g : ℕ}
local notation "stride" => 2*w+R*link

private theorem free_outside (f : FreePort R r w) (p : Fin r) :
    (teamOrdinal (port R r w link g (.inl f))).val < p.val*stride+w ∨
    p.val*stride+w+R*link ≤ (teamOrdinal (port R r w link g (.inl f))).val := by
  obtain ⟨u,t,z⟩ := f
  have before (h : t < p) : (t.val+1)*stride ≤ p.val*stride :=
    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt h)
  have after (h : p < t) : (p.val+1)*stride ≤ t.val*stride :=
    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt h)
  rcases z with z | z
  · change (teamOrdinal (publicPortEquiv R r w link (.inl (u,t,.inl z)))).val < _ ∨ _ ≤ (teamOrdinal (publicPortEquiv R r w link (.inl (u,t,.inl z)))).val
    rw [publicPortEquiv_literal,teamOrdinal_val]
    dsimp only
    have hz := z.isLt
    rcases lt_trichotomy t p with h | rfl | h
    · have hb := before h; rw [Nat.succ_mul] at hb; omega
    · omega
    · have hb := after h; rw [Nat.succ_mul] at hb; omega
  · change (teamOrdinal (publicPortEquiv R r w link (.inl (u,t,.inr z)))).val < _ ∨ _ ≤ (teamOrdinal (publicPortEquiv R r w link (.inl (u,t,.inr z)))).val
    rw [publicPortEquiv_pin,teamOrdinal_val]
    dsimp only
    have hz := z.isLt
    rcases lt_trichotomy t p with h | rfl | h
    · have hb := before h; rw [Nat.succ_mul] at hb; omega
    · omega
    · have hb := after h; rw [Nat.succ_mul] at hb; omega

private theorem cable_inside (s : Bool) (c : Cables R r w link g) (j : Fin (cableWidth c)) :
    let a := (teamOrdinal (port R r w link g (.inr (s,⟨c,j⟩)))).val
    c.1.2.val*stride+w ≤ a ∧ a < c.1.2.val*stride+w+R*link := by
  change _ ≤ (teamOrdinal (publicPortEquiv R r w link (.inr (s,c.1.1,c.1.2,pieceOffset _ _ c j)))).val ∧
    (teamOrdinal (publicPortEquiv R r w link (.inr (s,c.1.1,c.1.2,pieceOffset _ _ c j)))).val < _
  rw [publicPortEquiv_exterior,teamOrdinal_val]
  have rank := Nat.mul_le_mul_right link (Nat.succ_le_of_lt (fieldRank c.1.1 s).isLt)
  rw [Nat.succ_mul] at rank
  have hj := (pieceOffset _ _ c j).isLt
  dsimp only
  omega

/-- Literal and pin ranges form at most one free run inside a tile no wider than a partner field.
The pin suffix of one processor and the literal prefix of the next use consecutive free lanes. -/
theorem free_between (small : g ≤ link) (u : Fin (R+1)) (tile : ℕ) {i j k : Fin g} (hi : i ≤ j) (hk : j ≤ k)
    (a b : FreePort R r w)
    (ha : lookup (link := link) u tile i = some (.inl a)) (hb : lookup (link := link) u tile k = some (.inl b)) :
    ∃ f : FreePort R r w, lookup (link := link) u tile j = some (.inl f) := by
  obtain ⟨_,eA⟩ := (lookup_some ..).mp ha
  obtain ⟨_,eB⟩ := (lookup_some ..).mp hb
  have hi' : i.val ≤ j.val := hi
  have hk' : j.val ≤ k.val := hk
  cases H : lookup (r := r) (w := w) (link := link) u tile j with
  | none =>
    have h := (lookup_none ..).mp H
    have hB := (teamOrdinal (port R r w link g (.inl b))).isLt
    omega
  | some f =>
    rcases f with f | ⟨s,c,t⟩
    · exact ⟨f,rfl⟩
    obtain ⟨_,eT⟩ := (lookup_some ..).mp H
    obtain ⟨t₁,t₂⟩ := cable_inside s c t
    obtain left | left := free_outside (link := link) (g := g) a c.1.2 <;>
      obtain right | right := free_outside (link := link) (g := g) b c.1.2
    all_goals
      have hR := (fieldRank c.1.1 s).isLt
      have cap := Nat.mul_le_mul_right link (show 1 ≤ R by omega)
      rw [Nat.one_mul] at cap
      have fit := k.isLt
      omega

end Diagonal.ExternalSew.TileRuns

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalTileRuns
section
/-! # A bounded list of physical source intervals for one retained team tile

Each directed cable end is a positive affine range. The literal and pin lanes
form one free range, and the tail beyond the processor array is a zero range.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.TileRuns

open scoped Classical
variable {R r w link g : ℕ}

/-- Which source is used throughout one run in the original site word. -/
inductive Kind (R r w link g : ℕ)
  | zero
  | free
  | cable (side : Bool) (piece : Cables R r w link g)

/-- The genuine fine physical slot read at within-run offset `i`. Free slots use the old tile lane unchanged. -/
def Reads (u : Fin (R+1)) (tile : ℕ) (kind : Kind R r w link g) (i : ℕ) (k : Fin g) : Prop :=
  match kind with
  | .zero => lookup (r := r) (w := w) (link := link) u tile k = none
  | .free => ∃ f : FreePort R r w, lookup (link := link) u tile k = some (.inl f)
  | .cable side piece => ∃ j : Fin (cableWidth piece), j.val = i ∧
      lookup u tile k = some (.inr (side,⟨piece,j⟩))

/-- One affine or zero-clamped interval on a particular tile of the old input. -/
structure Run (R r w link g : ℕ) (u : Fin (R+1)) (tile : ℕ) where
  /-- First lane in the original grouped tile. -/
  first : ℕ
  /-- Number of consecutive original input lanes. -/
  width : ℕ
  /-- Physical source of this consecutive range. -/
  kind : Kind R r w link g
  /-- The exclusive end of the interval fits the original tile. -/
  fit : first+width ≤ g
  /-- Exact fine slot at every lane of the interval. -/
  read : ∀ i < width, ∀ k : Fin g, k.val = first+i → Reads u tile kind i k

local notation "stride" => 2*w+R*link
variable (u : Fin (R+1)) (tile : ℕ)

theorem cable_block (hg : 0 < g) (s : Bool) (c : Cables R r w link g) (j : Fin (cableWidth c))
    (hc : fieldBlock w stride link g c s = (u,tile)) :
    fieldTeam c.1.1 s = u ∧ tile*g ≤ cableStart s c+j.val ∧ cableStart s c+j.val < tile*g+g := by
  rw [fieldBlock_bit w stride link g c s j] at hc
  obtain ⟨ht,hb⟩ := Prod.mk.inj hc
  obtain ⟨hl,hr⟩ := (Nat.div_eq_iff hg).mp hb
  have he := pieceOffset_eq_start_add _ _ hg c j
  rw [he] at hl hr
  dsimp only [cableStart]
  exact ⟨ht,by omega,by omega⟩

noncomputable def cableRun (hg : 0 < g) (s : Bool) (c : Cables R r w link g)
    (hc : fieldBlock w stride link g c s = (u,tile)) : Run R r w link g u tile := by
  have pos : 0 < cableWidth c := pieceWidth_pos _ _ c
  let last : Fin (cableWidth c) := ⟨cableWidth c-1,by omega⟩
  have team := (cable_block u tile hg s c ⟨0,pos⟩ hc).1
  have first := (cable_block u tile hg s c ⟨0,pos⟩ hc).2.1
  have endFit := (cable_block u tile hg s c last hc).2.2
  simp only [Nat.add_zero] at first
  change cableStart s c+(cableWidth c-1) < tile*g+g at endFit
  refine ⟨cableStart s c-tile*g,cableWidth c,.cable s c,by omega,?_⟩
  intro i hi k hk
  refine ⟨⟨i,hi⟩,rfl,(lookup_some ..).mpr ⟨(cable_team s c _).trans team,?_⟩⟩
  rw [cable_ordinal hg]
  dsimp only
  omega

noncomputable def freeSet : Finset (Fin g) :=
  Finset.univ.filter (fun j => ∃ f : FreePort R r w, lookup (link := link) u tile j = some (.inl f))

theorem free_mem (j : Fin g) :
    j ∈ freeSet (r := r) (w := w) (link := link) u tile ↔
      ∃ f : FreePort R r w, lookup (link := link) u tile j = some (.inl f) := by simp [freeSet]

noncomputable def freeRun (small : g ≤ link) : Run R r w link g u tile := by
  let S := freeSet (r := r) (w := w) (link := link) (g := g) u tile
  by_cases pos : S.Nonempty
  · let lo := S.min' pos
    let hi := S.max' pos
    have sorted : lo.val ≤ hi.val := S.min'_le_max' pos
    have bound := hi.isLt
    refine ⟨lo.val,hi.val+1-lo.val,.free,by omega,?_⟩
    intro i fit k eqn
    obtain ⟨a,ha⟩ := (free_mem u tile lo).mp (S.min'_mem pos)
    obtain ⟨b,hb⟩ := (free_mem u tile hi).mp (S.max'_mem pos)
    exact free_between small u tile (show lo.val ≤ k.val by omega) (show k.val ≤ hi.val by omega) a b ha hb
  · exact ⟨0,0,.free,by omega,fun i hi => (Nat.not_lt_zero i hi).elim⟩

private theorem freeRun_covers (small : g ≤ link) (k : Fin g) (f : FreePort R r w)
    (h : lookup (link := link) u tile k = some (.inl f)) :
    let q := freeRun (r := r) (w := w) u tile small
    ∃ i < q.width, k.val = q.first+i := by
  let S := freeSet (r := r) (w := w) (link := link) (g := g) u tile
  have hm : k ∈ S := (free_mem u tile _).mpr ⟨f,h⟩
  have pos : S.Nonempty := ⟨k,hm⟩
  have lo : (S.min' pos).val ≤ k.val := S.min'_le k hm
  have hi : k.val ≤ (S.max' pos).val := S.le_max' k hm
  dsimp only [S] at pos lo hi
  simp only [freeRun,dite_eq_left pos]
  exact ⟨k.val-(S.min' pos).val,by dsimp only [S]; omega,by dsimp only [S]; omega⟩

def zeroRun : Run R r w link g u tile := by
  let a := min g (r*stride-tile*g)
  have fit : a ≤ g := min_le_left ..
  refine ⟨a,g-a,.zero,by omega,?_⟩
  intro i hi k hk
  apply (lookup_none ..).mpr
  dsimp only [a] at *
  omega

def ends := Finset.univ.filter fun x : Bool × Cables R r w link g => fieldBlock w stride link g x.2 x.1 = (u,tile)

/-- At most six intervals cover the whole initial tile, including a partially occupied last block. -/
noncomputable def runs (hg : 0 < g) (small : g ≤ link) : List (Run R r w link g u tile) :=
  let S := ends (r := r) (w := w) (link := link) (g := g) u tile
  zeroRun u tile :: freeRun u tile small :: S.attach.toList.map fun x =>
    cableRun u tile hg x.val.1 x.val.2 (by simpa only [S,ends,Finset.mem_filter,Finset.mem_univ,true_and] using x.property)

/-- At most four of the tile's six physical intervals are cable ends. -/
theorem runs_length (hg : 0 < g) (small : g ≤ link) :
    (runs (r := r) (w := w) u tile hg small).length ≤ 6 := by
  have bound := physical_ends_per_block (r := r) w stride link g (by omega) hg small u tile
  simp only [runs,List.length_cons,List.length_map,Finset.length_toList,Finset.card_attach]
  exact Nat.add_le_add_right (Nat.add_le_add_right bound 1) 1

/-- Every old tile lane belongs to a listed interval whose recorded source is its actual sewn input. -/
theorem runs_cover (hg : 0 < g) (small : g ≤ link) (k : Fin g) :
    ∃ q ∈ runs (r := r) (w := w) u tile hg small, ∃ i < q.width, k.val = q.first+i := by
  cases H : lookup (r := r) (w := w) (link := link) u tile k with
  | none =>
    have hn := (lookup_none ..).mp H
    refine ⟨zeroRun u tile,by simp [runs],k.val-(zeroRun (r := r) (w := w) (link := link) (g := g) u tile).first,?_,?_⟩
    all_goals dsimp only [zeroRun]; have := k.isLt; omega
  | some x =>
    rcases x with f | ⟨s,c,j⟩
    · exact ⟨freeRun u tile small,by simp [runs],freeRun_covers u tile small k f H⟩
    have hc := lookup_fieldBlock u tile k s c j H
    have member : (s,c) ∈ ends (r := r) (w := w) (link := link) (g := g) u tile := by simp [ends,hc]
    let x : ↥(ends (r := r) (w := w) (link := link) (g := g) u tile) := ⟨(s,c),member⟩
    refine ⟨cableRun u tile hg s c hc,?_,j.val,j.isLt,?_⟩
    · apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      apply List.mem_map.mpr
      exact ⟨x,by simp,rfl⟩
    · obtain ⟨_,hj⟩ := (lookup_some ..).mp H
      rw [cable_ordinal hg] at hj
      have first := (cable_block u tile hg s c ⟨0,pieceWidth_pos _ _ c⟩ hc).2.1
      change k.val = (cableStart s c-tile*g)+j.val
      simp only [Nat.add_zero] at first
      omega

/-- Each source kind occurs once, including the individual directed cable ends. -/
theorem runs_nodup_kind (hg : 0 < g) (small : g ≤ link) :
    ((runs (r := r) (w := w) u tile hg small).map Run.kind).Nodup := by
  let S := ends (r := r) (w := w) (link := link) (g := g) u tile
  let mark (x : ↥S) := Kind.cable (R := R) (r := r) (w := w) (link := link) (g := g) x.val.1 x.val.2
  have free : (freeRun (r := r) (w := w) u tile small).kind = .free := by
    by_cases h : (freeSet (r := r) (w := w) (link := link) (g := g) u tile).Nonempty <;> simp [freeRun,h]
  have eq : (runs (r := r) (w := w) u tile hg small).map Run.kind = .zero :: .free :: S.attach.toList.map mark := by
    simp only [runs,List.map_cons,List.map_map,free]
    rfl
  rw [eq,List.nodup_cons,List.nodup_cons]
  have inject : Function.Injective mark := by
    intro a b he
    obtain ⟨hs,hc⟩ := Kind.cable.inj he
    exact Subtype.ext (Prod.ext hs hc)
  refine ⟨?_,?_,S.attach.nodup_toList.map inject⟩ <;> simp [mark]


end Diagonal.ExternalSew.TileRuns

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalTileRows
section
/-! # Length-dependent frozen operands for reconstructing one grouped input tile

A previous group packs `copies` old teams into each of its ports. A retained free
interval uses the ordinary new team/tile port. A physical exterior interval uses
the actual appended cable ID and its genuine low or high endpoint.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.TileRuns

variable {R r w link g V : ℕ}

/-- The sparse directory coordinate needed by a site's interval record. -/
inductive Target
  /-- Pin the old range to zero. -/
  | zero
  /-- Copy an interval in an actual free port of the new network. -/
  | port (ordinal : ℕ)
  /-- Copy a range at the specified end of the appended cable. -/
  | wire (side : Bool) (ordinal : ℕ)
  deriving DecidableEq

/-- Numeric metadata for a single tile-copy range. All positions are relative to their respective port or edge. -/
structure CopyRow where
  /-- ID of the old grouped port in copy-group then tile order. -/
  oldPort : ℕ
  /-- Which original team within the grouped port. -/
  copy : ℕ
  /-- First original lane in the complete grouped port. -/
  oldOffset : ℕ
  /-- Number of consecutive original lanes reconstructed by this row. -/
  width : ℕ
  /-- Sparse port or wire coordinate in the sewn layout. -/
  target : Target
  /-- First lane within that new port or wire. -/
  newOffset : ℕ
  deriving DecidableEq

variable (u : Fin (R+1)) (tile : Fin V) (copies old : ℕ) (hg : 0 < g) (small : g ≤ link)
    (room : r*(2*w+R*link) ≤ V*g)

/-- Encode the physically named new cable or port in the frozen range descriptor. -/
def copyRow (q : Run R r w link g u tile.val) : CopyRow :=
  let tgt := match q.kind with
    | .zero => Target.zero
    | .free => Target.port (u.val*V+tile.val)
    | .cable s c => Target.wire s (FourSlot.pieceOrdinal old V hg small (by omega) room c).val
  let dst := match q.kind with
    | .free => q.first
    | _ => 0
  ⟨u.val/copies*V+tile.val,u.val%copies,u.val%copies*g+q.first,q.width,tgt,dst⟩

/-- The bounded frozen row list for one actual old group-port copy. -/
noncomputable def copyRows : List CopyRow :=
  (runs u tile.val hg small).map (copyRow u tile copies old hg small room)

/-- Six rows suffice even for a tile that straddles a processor boundary. -/
theorem copyRows_length : (copyRows u tile copies old hg small room).length ≤ 6 := by
  rw [copyRows,List.length_map]
  exact runs_length u tile.val hg small

/-- All encoded offsets fit the full port of the previous copy group. -/
theorem copyRow_oldFit (positive : 0 < copies) (q : Run R r w link g u tile.val) :
    let row := copyRow u tile copies old hg small room q
    row.oldOffset+row.width ≤ copies*g := by
  have fit := q.fit
  have bound := Nat.mul_le_mul_right g (Nat.succ_le_of_lt (Nat.mod_lt u.val positive))
  rw [Nat.succ_mul] at bound
  change u.val%copies*g+q.first+q.width ≤ copies*g
  omega

/-- The frozen free-port ordinal is the real port name and each offset is the authentic delivered lane. -/
theorem copyRow_free (q : Run R r w link g u tile.val) (h : q.kind = .free)
    (i : ℕ) (hi : i < q.width) (k : Fin g) (hk : k.val = q.first+i) :
    let row := copyRow u tile copies old hg small room q
    ∃ f : FreePort R r w, lookup (link := link) u tile.val k = some (.inl f) ∧
      freeLane hg room f = ⟨(u,tile),k⟩ ∧
      row.target = .port (finProdFinEquiv (u,tile)).val ∧ row.newOffset+i = k.val := by
  have read := q.read i hi k hk
  rw [h] at read
  obtain ⟨f,hf⟩ := read
  refine ⟨f,hf,lookup_free_lane hg room u tile k f hf,?_,?_⟩
  · simp only [copyRow,h,finProdFinEquiv_apply_val]
    congr 1
    ac_rfl
  · simpa only [copyRow,h] using hk.symm

/-- The appended sparse cable and its side identify the actual bit copied into the old grouped port. -/
theorem copyRow_cable (q : Run R r w link g u tile.val) (s : Bool) (c : Cables R r w link g)
    (h : q.kind = .cable s c) (i : ℕ) (hi : i < q.width) (k : Fin g) (hk : k.val = q.first+i) :
    let row := copyRow u tile copies old hg small room q
    ∃ j : Fin (cableWidth c), lookup u tile.val k = some (.inr (s,⟨c,j⟩)) ∧
      row.target = .wire s (FourSlot.pieceOrdinal old V hg small (by omega) room c).val ∧ row.newOffset+i=j.val := by
  have read := q.read i hi k hk
  rw [h] at read
  obtain ⟨j,hj,hj'⟩ := read
  exact ⟨j,hj',by simp [copyRow,h],by simp [copyRow,h,hj]⟩

/-- A zero-clamp descriptor only covers positions outside the genuine processor array. -/
theorem copyRow_zero (q : Run R r w link g u tile.val) (h : q.kind = .zero)
    (i : ℕ) (hi : i < q.width) (k : Fin g) (hk : k.val = q.first+i) :
    lookup (r := r) (w := w) (link := link) u tile.val k = none ∧ (copyRow u tile copies old hg small room q).target = .zero := by
  have read := q.read i hi k hk
  rw [h] at read
  exact ⟨read,by simp [copyRow,h]⟩

/-- The old copy-index and within-copy offset account for every original grouped input lane. -/
theorem copyRows_cover (k : Fin g) :
    ∃ q ∈ runs (r := r) (w := w) u tile.val hg small, ∃ row ∈ copyRows u tile copies old hg small room,
      row = copyRow u tile copies old hg small room q ∧ ∃ i < row.width,
        u.val%copies*g+k.val = row.oldOffset+i ∧ Reads u tile.val q.kind i k := by
  obtain ⟨q,mem,i,hi,eq⟩ := runs_cover (r := r) (w := w) u tile.val hg small k
  exact ⟨q,mem,_,List.mem_map.mpr ⟨q,mem,rfl⟩,rfl,i,hi,by change _ = _+q.first+i; omega,q.read i hi k eq⟩

end Diagonal.ExternalSew.TileRuns

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalTileDisjoint
section
/-! # Nonoverlap of the frozen positive old-word fragments within a retained tile -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.TileRuns

open scoped Classical
variable {R r w link g V : ℕ}

private def slotKind : Option (Slot R r w link g) → Kind R r w link g
  | none => .zero
  | some (.inl _) => .free
  | some (.inr (s,⟨c,_⟩)) => .cable s c

private theorem kind_read {u : Fin (R+1)} {tile : ℕ} {q : Kind R r w link g} {i : ℕ} {k : Fin g}
    (h : Reads u tile q i k) : slotKind (lookup u tile k) = q := by
  cases q with
  | zero => exact congrArg slotKind h
  | free => obtain ⟨f,e⟩ := h; exact congrArg slotKind e
  | cable s c => obtain ⟨j,_,e⟩ := h; exact congrArg slotKind e

variable (u : Fin (R+1)) (tile : Fin V) (copies old : ℕ) (hg : 0 < g) (small : g ≤ link)
    (room : r*(2*w+R*link) ≤ V*g)
local notation "rs" => runs (r := r) (w := w) u tile.val hg small

theorem disjoint_run {a b : Run R r w link g u tile.val} (ha : a ∈ rs) (hb : b ∈ rs)
    (ne : a ≠ b) (pa : 0 < a.width) (pb : 0 < b.width) :
    a.first+a.width ≤ b.first ∨ b.first+b.width ≤ a.first := by
  by_contra! overlap
  let j := max a.first b.first
  have ja : a.first ≤ j := le_max_left ..
  have jb : b.first ≤ j := le_max_right ..
  have ja' : j < a.first+a.width := max_lt (by omega) overlap.1
  have jb' : j < b.first+b.width := max_lt overlap.2 (by omega)
  let k : Fin g := ⟨j,ja'.trans_le a.fit⟩
  have eA := kind_read (a.read (j-a.first) (by omega) k (by change j = _; omega))
  have eB := kind_read (b.read (j-b.first) (by omega) k (by change j = _; omega))
  exact ne (List.inj_on_of_nodup_map (runs_nodup_kind u tile.val hg small) ha hb (eA.symm.trans eB))

/-- Only positive-length operands are sent to the public fragment sorter. -/
noncomputable def occupiedRows : List CopyRow :=
  ((rs).filter (fun q => 0 < q.width)).map (copyRow u tile copies old hg small room)

/-- Deleting empty clamp or free runs preserves the six-row capacity. -/
theorem occupiedRows_length : (occupiedRows u tile copies old hg small room).length ≤ 6 := by
  simp only [occupiedRows,List.length_map]
  exact (List.length_filter_le ..).trans (runs_length u tile.val hg small)

/-- All enabled range operands are positive. -/
theorem occupiedRows_positive {a : CopyRow} (h : a ∈ occupiedRows u tile copies old hg small room) :
    0 < a.width := by
  obtain ⟨q,mem,rfl⟩ := List.mem_map.mp h
  change 0 < q.width
  simpa only [decide_eq_true_eq] using (List.mem_filter.mp mem).2

/-- The authentic old-port ranges are disjoint in their frozen producer order, before sorting. -/
theorem occupiedRows_disjoint : (occupiedRows u tile copies old hg small room).Pairwise fun a b =>
    a.oldOffset+a.width ≤ b.oldOffset ∨ b.oldOffset+b.width ≤ a.oldOffset := by
  rw [occupiedRows,List.pairwise_map]
  have uniq := (runs_nodup_kind (r := r) (w := w) u tile.val hg small).of_map Run.kind
  have keep := uniq.filter (fun q => decide (0 < q.width))
  apply keep.imp_of_mem
  intro a b ha hb hn
  obtain ⟨am,ap⟩ := List.mem_filter.mp ha
  obtain ⟨bm,bp⟩ := List.mem_filter.mp hb
  have e := disjoint_run u tile hg small am bm hn (of_decide_eq_true ap) (of_decide_eq_true bp)
  change u.val%copies*g+a.first+a.width ≤ u.val%copies*g+b.first ∨
    u.val%copies*g+b.first+b.width ≤ u.val%copies*g+a.first
  omega

/-- Every original lane is retained after suppression of zero-width operands. -/
theorem occupiedRows_cover (k : Fin g) :
    ∃ q ∈ rs, ∃ row ∈ occupiedRows u tile copies old hg small room,
      row = copyRow u tile copies old hg small room q ∧ ∃ i < row.width,
        u.val%copies*g+k.val = row.oldOffset+i ∧ Reads u tile.val q.kind i k := by
  obtain ⟨q,hm,i,hi,hk⟩ := runs_cover (r := r) (w := w) u tile.val hg small k
  have positive : 0 < q.width := Nat.zero_lt_of_lt hi
  refine ⟨q,hm,_,List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨hm,decide_eq_true positive⟩,rfl⟩,rfl,i,hi,?_,q.read i hi k hk⟩
  change u.val%copies*g+k.val = u.val%copies*g+q.first+i
  omega

end Diagonal.ExternalSew.TileRuns

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalFreeNetwork
section
/-! # The physically sewn pack with one free argument word per team and grid site

The immutable original processor ordinals give the lanes. The attained shortening
history supplies the receiving host. Every power use and every coefficient are
retained after replacing the individual free leaves by their grouped argument words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing CellEntries
open scoped Classical BigOperators

variable {D R r w link V g : ℕ} {P Cable : Type} [Fintype Cable] {width : Cable → ℕ}
    {N : Network D P (fun _ => 1)} (B : Bundle N (FreePort R r w) Cable width)
    (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)

/-- Terminal grouped network in the physical team-major grid-site order. -/
abbrev Bundle.freeGroups (hosts : FreeBlock R V → N.Site) :=
  B.layout.packExternal (fun _ : FreeBlock R V => g) hosts

/-- A retained site carries precisely the same free processor bits as its original
grid-site interval. The paired exterior ends have already become cables. -/
theorem Bundle.free_aligned {N₀ : Network D P (fun _ => 1)} (ret : Retains N₀ N)
    (physical : PublicPort R r w link ≃ P) (hosts : FreeBlock R V → N₀.Site)
    (leaves : ∀ p, N₀.attach (physical p) = hosts (publicLane hg room p).1)
    (named : ∀ p, B.ports (.inl p) = physical (publicPortEquiv R r w link (.inl p))) :
    ∀ p, ret.site (hosts (freeLane hg room p).1) = B.layout.attach p := by
  intro p
  change ret.site (hosts (publicLane hg room (publicPortEquiv R r w link (.inl p))).1) = N.attach (B.ports (.inl p))
  rw [named,ret.attach,leaves]

/-- The native slot table may leave unaddressed exterior and tail lanes arbitrary.
Every supplied genuine bit has exactly its original selected value. -/
theorem readExternal_fill (input : FreePort R r w → Bool) (unused : (Σ _ : FreeBlock R V, Fin g) → Bool) :
    Network.readExternal (fun _ : FreeBlock R V => g) (freeLane hg room) (fillFree hg room input unused) =
      (fun p _ => input p) := by
  funext p _
  exact fillFree_read hg room input unused p

/-- Grouping the post-sewing argument rows preserves the full tracked tensor with
all of its named unary occurrences and the sum over the physical exterior cables. -/
theorem Bundle.grouped_tensor {Team Param Gadget E : Type*} [Fintype Team] [Fintype Param]
    [CommSemiring E] {b : ℕ} (t : Tracked Team Param Gadget b N) (values : Gadget → E)
    (hosts : FreeBlock R V → N.Site) (aligned : ∀ p, hosts (freeLane hg room p).1 = B.layout.attach p)
    (input : FreePort R r w → Bool) (unused : (Σ _ : FreeBlock R V, Fin g) → Bool) :
    ((((B.tracked t).packExternal (fun _ : FreeBlock R V => g) (freeLane hg room) hosts aligned).valued values).tensor
      (fillFree hg room input unused)) =
    ∑ y : Ports width, (t.valued values).tensor (B.joined (fun p _ => input p) y) := by
  have val := B.layout.value_packExternal (fun _ : FreeBlock R V => g) (freeLane hg room) hosts aligned
    ((B.tracked t).valued values).table (fillFree hg room input unused)
  rw [readExternal_fill hg room] at val
  exact val.trans (B.tracked_tensor t values _)

/-- One public argument descriptor per original team and grid site, irrespective
of the number of literal and pinned bits on that site. -/
theorem freeGroups_port_count (R V : ℕ) : Fintype.card (FreeBlock R V) = (R+1)*V := by simp [FreeBlock]

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalFreePhysical
section
/-! # Contraction at the actual grouped literal and pinned processor slots -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing CellEntries TeamContraction ParseBatch
open scoped Classical BigOperators

variable {R r w link V g D : ℕ} {P : Type} {N : Network D P (fun _ => 1)}
    {physical : PublicPort R r w link ≃ P} (h : BlockHosts N physical g)
    (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)

/-- Select the actual stored host of a named original grid block. -/
def BlockHosts.groupOwner (a : FreeBlock R V) : N.Site := h.host (a.1,a.2.val)

/-- The sewn network and the free slot packing use the same retained original
grid-block host at every literal and pin bit. -/
theorem BlockHosts.groupAligned (p : FreePort R r w) :
    h.groupOwner (freeLane hg room p).1 = h.bundle.layout.attach p := by
  let u := publicPortEquiv R r w link (.inl p)
  change h.host (u.1,(teamOrdinal u).val/g) = N.attach (physical u)
  rw [h.attach,teamOrdinal_val]
  rfl

/-- The fully sewn and grouped network retains every tracked use bit and tag. -/
noncomputable def BlockHosts.grouped {Team Param Gadget : Type*} [Fintype Team] [Fintype Param]
    {b : ℕ} (t : Tracked Team Param Gadget b N) :=
  (h.bundle.tracked t).packExternal (fun _ : FreeBlock R V => g) (freeLane hg room) h.groupOwner (h.groupAligned hg room)

variable {t d inner n : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    {physical : PublicPort R r (G.program.length+t) link ≃ P} (h : BlockHosts N physical g)
    (hg : 0 < g) (room : r*(2*(G.program.length+t)+R*link) ≤ V*g)

/-- Whatever bits the receiver stores in exterior gaps or padding, the contraction
reads exactly its actual free-field deliveries and sums over all real exterior wire
assignments. No branch depends on the contents of an unused lane. -/
theorem physical_grouped {Team Param Gadget E : Type*} [Fintype Team] [Fintype Param] [CommSemiring E]
    {b : ℕ} (t0 : Tracked Team Param Gadget b N) (values : Gadget → E) (pin : Fin d → Bool)
    (bank : Ports (fun _ : FreeBlock R V => g))
    (delivered : ∀ p, bank (freeLane hg room p).1 (freeLane hg room p).2 = freeBits G pin p) :
    ((h.grouped hg room t0).valued values).tensor bank =
      ∑ ext : Exterior R r link → Bool, (t0.valued values).tensor
        (fun p _ => Prewire.publicBits G (physical.symm p).1 pin ext (physical.symm p).2) := by
  have eq : Network.readExternal _ (freeLane hg room) bank = fun p _ => freeBits G pin p :=
    funext fun p => funext fun _ => delivered p
  have val := h.bundle.layout.value_packExternal (fun _ : FreeBlock R V => g) (freeLane hg room)
    h.groupOwner (h.groupAligned hg room) ((h.bundle.tracked t0).valued values).table bank
  rw [eq] at val
  exact val.trans (physical_tracked G h t0 values pin)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TransmissionSiteRoles
section


/-! # Real owner roles in the pinned processor literal and its wired interior stream -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM TeamTapeHandoff TeamSite.Processor

variable {r k reg w e a : ℕ}

/-- Physical endpoint flags from the processor ordinal. -/
def first (j : Fin r) : Bool := decide (j.val = 0)

/-- The right boundary of the real processor range. -/
def last (j : Fin r) : Bool := decide (j.val+1 = r)

/-- The first owner takes its incoming frame from its public literal. Other owners receive
the raw, unrestricted handoff from the preceding processor. -/
def ingress (start : Frame w reg) (int : Wires.Edge r reg w e (w+1) → Bool) (j : Fin r) : List Bool :=
  if j.val=0 then start.bits else Wires.frameInput (Wires.edgeEquiv int).1 true j

/-- Actual proposed outgoing frame, empty at the last processor. -/
def egress (int : Wires.Edge r reg w e (w+1) → Bool) (j : Fin r) : List Bool :=
  Wires.frameInput (Wires.edgeEquiv int).1 false j

/-- Remaining interior fields after both physical register messages have been consumed. -/
def sortTail (int : Wires.Edge r reg w e (w+1) → Bool) (j : Fin r) : List Bool :=
  TeamTapeInputRoute.ownerBits (Wires.edgeEquiv int).2 (Wires.primary j) (Wires.secondary j) ++
    List.replicate (Wires.innerWidth r reg w e (w+1) -
      (Wires.activeSlots j : List (Option (Wires.Edge r reg w e (w+1)))).length) false

/-- Each incoming frame has the true register bank width, regardless of the handoff bits. -/
theorem ingress_size (start : Frame w reg) (int : Wires.Edge r reg w e (w+1) → Bool) (j : Fin r) :
    (ingress start int j).length = TeamSite.Layout.frameSize reg w := by
  by_cases h : j.val = 0
  · simp [ingress,h,Frame.bits_length,TeamSite.Layout.frameSize]
  · simp [ingress,h,Wires.frameInput,Wires.frameIndex,show 0 < j.val by omega,
      TeamSite.Layout.frameSize,Wires.frameWidth]

/-- Every processor with a successor receives a full candidate outgoing frame. -/
theorem egress_size (int : Wires.Edge r reg w e (w+1) → Bool) (j : Fin r) (hl : last j = false) :
    (egress int j).length = TeamSite.Layout.frameSize reg w := by
  have h : j.val+1 < r := by
    have := j.isLt
    simp [last] at hl
    omega
  simp [egress,Wires.frameInput,Wires.frameIndex,h,TeamSite.Layout.frameSize,Wires.frameWidth]

/-- The final owner has no outgoing frame. -/
theorem egress_at_last (int : Wires.Edge r reg w e (w+1) → Bool) (j : Fin r) (hl : last j = true) :
    egress int j = [] := by
  have h : j.val+1 = r := of_decide_eq_true hl
  simp [egress,Wires.frameInput,Wires.frameIndex,h]

/-- The handoff decoder's role-dependent stream is exactly the wired contraction stream. -/
theorem ownerStream_roles (start : Frame w reg) (int : Wires.Edge r reg w e (w+1) → Bool) (j : Fin r) :
    ownerStream int j = incidentBytes (first j) (last j) (ingress start int j) (egress int j)
      (sortTail int j) := by
  by_cases hf : j.val = 0 <;> by_cases hl : j.val+1 = r <;>
    simp [ownerStream,incidentBytes,first,last,ingress,egress,sortTail,hf,hl,Wires.frameInput,
      Wires.frameIndex,List.append_assoc]
  all_goals rintro rfl; rfl

/-- The unconsumed literal after reading both endpoint flags and the optional first frame.
Its head carries the real metadata required by the owner sorter. -/
def metadataTail (pub : Fin k → Word w) (H limit burst : Word w) (start : Frame w reg)
    (j : Fin r) (e n : ℕ) (advice : Bool) (free : Fin a → Bool) : List Bool :=
  TeamTapeInputRoute.metadataBits n e (w+1) (Wires.primary j) (Wires.secondary j) ++
    List.replicate (prefixCapacity r k reg w n-(sitePrefix pub H limit burst start j e n).length) false ++
      [advice] ++ List.ofFn free

/-- The public loader and role decoder consume their actual contiguous bytes. -/
theorem payload_roles (pub : Fin k → Word w) (H limit burst : Word w) (start : Frame w reg)
    (j : Fin r) (e n : ℕ) (advice : Bool) (free : Fin a → Bool)
    (int : Wires.Edge r reg w e (w+1) → Bool) (tail : List Bool) :
    payload pub H limit burst start j e n advice free ++ tail =
      TeamPublicWords.bytes (TeamSite.Layout.parameters pub H limit burst) ++
        roleBytes (first j) (last j) (ingress start int j)
          (metadataTail pub H limit burst start j e n advice free ++ tail) := by
  by_cases h : j.val = 0 <;> simp [payload,sitePrefix,roleBytes,first,last,ingress,metadataTail,h,List.append_assoc]

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0300x5
section


-- SOURCE OAI.Computability.BorderVNP.ShortenExecutedEpoch
section
/-!
# Uniform parameters and actual histories of the site-to-site epoch

One prepared schedule includes the number of rounds, the fan-in, all
relative site catalogs, the word cutoffs and the local record factors.
After fixing a deep level and an external port list, one selected program
serves all inputs. The numeric and tensor conclusions also hold for any
other program on that same schedule carrying the specified measurements,
record bounds and literal storage equalities.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Cover Epoch Epoch.Round Adaptive Packing Catalog Filter
open scoped Classical Topology BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The finite geometric and quantitative constants of one whole epoch. -/
structure SiteSchedule where
  /-- Public site move budget. -/
  budget : ℝ
  positiveBudget : 0 < budget
  /-- This budget includes the fixed routing generators in each factor. -/
  generators : ∀ s : Cube D → gamma 1, s ≠ 1 → (∀ i, s i = 1 ∨ (s i).val ∈ routingGenerators) →
    s ∈ allowedMoves (Cube D) budget
  /-- Geodesic subdivision scale used throughout the epoch. -/
  radius : ℝ
  positiveRadius : 0 < radius
  smallRadius : radius ≤ 1/8
  /-- The chosen scale and tolerance in the crossing saving. -/
  savingScale : ℝ
  /-- Relative endpoint tolerance in the prepared charts. -/
  tolerance : ℝ
  /-- Number of K-way rounds and the common fan-in. -/
  rounds : ℕ
  positiveRounds : 0 < rounds
  /-- Number of child packs combined at each internal node. -/
  fanIn : ℕ
  atLeastTwo : 2 ≤ fanIn
  /-- The actual prepared relative catalog and motion table in each round. -/
  path : StagePath rounds e (Cube D) radius savingScale tolerance
  /-- Uniform per-child descriptor and expanded-load multipliers. -/
  factors : Fin rounds → ℕ
  /-- Word length reserved for final site rounding. -/
  last : ℕ
  /-- Final local record multiplier under that site motion. -/
  finalCap : ℕ
  /-- Multipliers for the final width and incidence concentration. -/
  finalWidth : ℝ
  /-- Factor for the final rounded incidence norm. -/
  finalConcentration : ℝ
  /-- Lower bound on the level at which the epoch may return its output. -/
  floor : ℕ
  /-- Potential weight and additive error per input tile. -/
  weight : ℝ
  positiveWeight : 0 < weight
  /-- Additive coefficient multiplying the number of input tiles. -/
  error : ℝ
  positiveError : 0 < error

namespace SiteSchedule

variable {e} (S : SiteSchedule e)

/-- A positive input count in each combining round. -/
theorem positiveFanIn : 0 < S.fanIn := Nat.lt_of_lt_of_le (by decide) S.atLeastTwo

/-- Total number of congruence levels used by this epoch. -/
def drop : ℕ := Levels.totalDrop (fun i => (S.path.pattern i).word) S.last

/-- The higher input level, given the lower output offset. -/
def inputLevel (d : ℕ) := d+1+S.drop

/-- The program type, fixed before specifying an actual input tuple. -/
abbrev Machine (d : ℕ) (P : Type) (bits : P → ℕ) :=
  SiteMachine S.path S.factors S.last (S.inputLevel d) S.positiveFanIn P bits

/-- The execution for the actual input tuple and this program, with its original and final site moves. -/
abbrev Execution {d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (M : S.Machine d P bits)
    (input : Fin (S.fanIn^S.rounds) → Pack D P bits K)
    (route : ∀ i, SiteRoutes (input i) (Cube D) (S.inputLevel d) S.budget) :=
  SiteExecution (low := d+1) M S.positiveRadius input route S.weight S.error
    S.finalWidth S.finalConcentration S.finalCap

end SiteSchedule

/-- Uniform existence of the actual site programs and complete executions.
The arbitrary-program clause lets public reconstruction use its particular
admissible chosen motions and record-bearing program on this schedule. -/
theorem exists_site_executions (hm : 0 < m) :
    ∃ S : SiteSchedule e, ∀ d ≥ S.floor, ∀ (P : Type) [Fintype P] (bits : P → ℕ),
      Nonempty (S.Machine d P bits) ∧ ∀ (M : S.Machine d P bits)
      (input : Fin (S.fanIn^S.rounds) → Pack D P bits K)
      (route : ∀ i, SiteRoutes (input i) (Cube D) (S.inputLevel d) S.budget),
        Nonempty (S.Execution M input route) := by
  let I := Cube D
  obtain ⟨L,hL,hgen,ν,hν,H,hH,b,hb,close⟩ := actual_site_epoch (I := I) e hm
  obtain ⟨h,hh,hshort,prepare⟩ := exists_record_path e hm hH hν
  let initial := SiteRoutes.startingSites I L h
  obtain ⟨path,hpath,C,hC⟩ := prepare b initial
  obtain ⟨V,hV,fits⟩ := path.terminal_catalog (by linarith)
  obtain ⟨a,R,A,Cout,calibrate⟩ := close hh V hV
  obtain ⟨weight,hw,E,hE,k0⟩ := calibrate (fun i => (path.pattern i).Bin)
    (fun i => (path.pattern i).meanFactor) (fun i => (path.pattern i).motionFactor)
    (fun i => (path.pattern i).nonneg.1) (fun i => (path.pattern i).nonneg.2)
  obtain ⟨k,⟨hk,round⟩,hk2⟩ := (k0.and (eventually_ge_atTop 2)).exists
  obtain ⟨startFloor,leaves⟩ := path.initial_leaves (L := L) hh
  let word := fun i => (path.pattern i).word
  let drop := Levels.totalDrop word a
  let floor := max startFloor (∑ i, (path.pattern i).floor)
  let S : SiteSchedule e := ⟨L,hL,hgen,h,hh,hshort,H,ν,b,hb,k,hk2,path,C,a,R,A,Cout,floor,weight,hw,E,hE⟩
  refine ⟨S,?_⟩
  intro d hd P inst bits
  let high := d+1+drop
  have hhigh : path.threshold a 1 ≤ high := by
    change drop + (1 + ∑ i, (path.pattern i).floor) ≤ d+1+drop
    have hf : (∑ i, (path.pattern i).floor) ≤ d := (le_max_right ..).trans hd
    omega
  obtain ⟨F,measured,records,stored⟩ :=
    path.program_at_start_records (P := P) (bits := bits) C hC a 1 high hhigh hk
  refine ⟨⟨⟨F,measured,records,stored⟩⟩,?_⟩
  intro M input route
  obtain ⟨hs,_,hfloor⟩ := Levels.of_start word a 1 (fun i => (path.pattern i).floor) hhigh
  obtain ⟨flat,initialSites,orig,oldCost,oldRoutes⟩ := leaves (k := k) (bits := bits) weight a high hs
    (by dsimp [high]; have := (le_max_left startFloor _).trans hd; omega) hpath input route
  have hfinal : path.depths a high b + 1 = d+2+2*a := by
    change Levels.level word (high-drop) a b + 1 = _
    rw [Levels.finish]; dsimp [high]; omega
  let depth := path.depths a high
  let view := fun n (p : path.State P bits k a high n) => p.val
  have vol (i : Fin b) : (Fintype.card (I → Deck (depth (i.val+1)+1)) : ℝ) ≤ Fintype.card (I → Deck (high+1)) := by
    have hn := Levels.tiles_le_start word I (high-drop) a (i.val+1)
    rw [hs] at hn
    exact_mod_cast hn
  obtain ⟨out,pot,expand⟩ := round depth view M.F (Fintype.card (I → Deck (high+1))) (Nat.cast_nonneg _)
    vol M.measured d hfinal flat initialSites (fits a high M.F M.stored flat)
  refine ⟨{
    flat := flat
    initialSites := initialSites
    originalPack := orig
    originalRoutes := oldRoutes
    out := out
    bound := ?_
    tensor := ?_
  }⟩
  · intro i
    have he := pot i
    rw [funext oldCost] at he
    exact he
  · intro x
    have he := expand x
    rw [funext orig] at he
    exact he

end Shortening

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSiteEpochs
section
/-!
# Repeated physical shortening at decreasing cover depths

Each outer node applies the same physical site-epoch construction to the
networks selected at its children. Its local choice is a valid histogram
of that particular run. The bottom pack may use the repeated-width public
grid and its exact private table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PhysicalEpochs

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Finset
open scoped Classical
attribute [local instance] portFintype

variable {D : ℕ} {K : Type*} [Field K]

/-- The tile count is independent of which finite enumeration of the product
deck was used by the physical epoch. -/
theorem card_eq_sites (I : Type*) [Fintype I] (d : ℕ) (f : Fintype (I → Deck (d+1))) :
    @Fintype.card _ f = CoverScale.sites I d := by
  unfold CoverScale.sites
  simp only [← Nat.card_eq_fintype_card]

/-- Fixed data of a physical shortening epoch, including the chosen joint
histogram expansion for every actual input on every sufficiently deep cover. -/
structure Factory (D : ℕ) (K : Type*) [Field K] where
  /-- Maximum length of an integral site move. -/
  L : ℝ
  /-- The site length bound is positive. -/
  hL : 0 < L
  /-- Single-coordinate public routing letters are allowed site moves. -/
  generators : ∀ s : Cube D → gamma 1, s ≠ 1 →
    (∀ i, s i = 1 ∨ (s i).val ∈ routingGenerators) → s ∈ allowedMoves (Cube D) L
  /-- Inner stages in one epoch. -/
  stages : ℕ
  /-- The epoch contains a positive number of stages. -/
  stages_pos : 0 < stages
  /-- Number of packs entering each inner combining step. -/
  k : ℕ
  /-- Each inner step combines at least two packs. -/
  k_two : 2 ≤ k
  /-- Congruence levels consumed by an entire epoch. -/
  drop : ℕ
  /-- Lower threshold for the output depth less one. -/
  floor : ℕ
  /-- Coefficient of site incidence in the potential. -/
  weight : ℝ
  /-- The coefficient of incidence is positive. -/
  weight_pos : 0 < weight
  /-- Additive loss per tile in (6.1). -/
  E : ℝ
  /-- The additive coefficient is positive. -/
  E_pos : 0 < E
  /-- The concrete physical summands on the flattened ports of this input. -/
  choose : ∀ d ≥ floor, ∀ {P : Type} [Fintype P] {bits : P → ℕ}
    (input : Fin (k^stages) → Pack D P bits K)
    (route : ∀ i, SiteRoutes (input i) (Cube D) (d+1+drop) L),
    SiteExpansion (outputDepth := d+1) (show 0 < k by omega) input route weight E

namespace Factory

/-- Use the specified machines, fixed independently of their child tuples,
and the actual executions of those machines. Every output and its enumeration
are definitionally the projection of this same execution. -/
noncomputable def ofSchedule [NeZero D] {m : ℕ} {e : PaidIdentity K D m} (S : SiteSchedule e)
    (machine : ∀ d ≥ S.floor, ∀ (P : Type) [Fintype P] (bits : P → ℕ), S.Machine d P bits)
    (run : ∀ d (hd : d ≥ S.floor) (P : Type) [Fintype P] (bits : P → ℕ)
      (input : Fin (S.fanIn^S.rounds) → Pack D P bits K)
      (route : ∀ i, SiteRoutes (input i) (Cube D) (S.inputLevel d) S.budget),
      S.Execution (machine d hd P bits) input route) : Factory D K where
  L := S.budget
  hL := S.positiveBudget
  generators := S.generators
  stages := S.rounds
  stages_pos := S.positiveRounds
  k := S.fanIn
  k_two := S.atLeastTwo
  drop := S.drop
  floor := S.floor
  weight := S.weight
  weight_pos := S.positiveWeight
  E := S.error
  E_pos := S.positiveError
  choose d hd _ _ _ input route := (run d hd _ _ input route).expansion

variable (F : Factory D K)

/-- Outer fan-in, fixed before the first pack. -/
abbrev fan := F.k ^ F.stages

/-- Physical depth after exactly this many completed epochs. -/
def depth (start t : ℕ) := start - F.drop*t

/-- An actual valued network and its integral site routes at this depth. -/
structure State {P : Type} (bits : P → ℕ) (start t : ℕ) where
  /-- A pack on all its original copy-indexed free slots. -/
  pack : Pack D (Port F.fan P t) (width bits F.fan t) K
  /-- Physical origin of every vertex and allowed move of every charged cable. -/
  route : SiteRoutes pack (Cube D) (F.depth start t) F.L

variable {P : Type} [Fintype P] {bits : P → ℕ} {start T : ℕ}
variable (deep : F.floor + 1 + F.drop*T ≤ start)

include deep in
/-- Consecutive routed levels agree with the exact level loss in the epoch. -/
theorem levels {t : ℕ} (ht : t < T) :
    let low := F.depth start (t+1) - 1
    F.floor ≤ low ∧ low + 1 = F.depth start (t+1) ∧
      low + 1 + F.drop = F.depth start t := by
  have ht' := Nat.mul_le_mul_left F.drop (Nat.succ_le_of_lt ht)
  dsimp [depth]
  rw [Nat.mul_succ] at ht' ⊢
  omega

/-- The expansion of this tuple, on the level required by the one-epoch theorem. -/
noncomputable def output {t : ℕ} (ht : t < T) (c : Fin F.fan → F.State bits start t) :=
  F.choose (F.depth start (t+1)-1) (F.levels deep ht).1 (fun i => (c i).pack)
    (fun i => reindexRoutes (F.levels deep ht).2.2.symm (c i).route)

/-- One node of the outer tree on its real histograms. Beyond the last level
there are no further choices. -/
noncomputable def epoch (t : ℕ) (c : Fin F.fan → F.State bits start t) :
    ProfileSum (F.State bits start (t+1)) :=
  if ht : t < T then
    let H := F.output deep ht c
    ⟨Fin H.terms,inferInstance,fun j => ⟨H.pack j,reindexRoutes (F.levels deep ht).2.1 (H.routes j)⟩⟩
  else ⟨Empty,inferInstance,Empty.elim⟩

/-- The complete dependent history retains all physical routes of the final branch. -/
noncomputable def histories (bottom : F.State bits start 0) (t : ℕ) :=
  packHistory bottom (F.epoch deep) t

private theorem epoch_tensor {t : ℕ} (ht : t < T) (c : Fin F.fan → F.State bits start t)
    (x : Ports (width bits F.fan (t+1))) :
    (parallelPacks fun i => (c i).pack).tensor x = ∑ j, ((F.epoch deep t c).term j).pack.tensor x := by
  let H := F.output deep ht c
  let Z : ProfileSum (F.State bits start (t+1)) :=
    ⟨Fin H.terms,inferInstance,fun j => ⟨H.pack j,reindexRoutes (F.levels deep ht).2.1 (H.routes j)⟩⟩
  have he : F.epoch deep t c = Z := dite_eq_left ht
  exact (H.tensor x).trans (congrArg (fun (s : ProfileSum (F.State bits start (t+1))) =>
    ∑ j : s.Index, (s.term j).pack.tensor x) he.symm)

/-- Independent copies of the bottom tensor on the nested free slots. The
bottom slots may each encode a whole interval shared across its copies. -/
def copies (original : Pack D P bits K) : (t : ℕ) → Pack D (Port F.fan P t) (width bits F.fan t) K
  | 0 => original
  | t+1 => parallelPacks (fun _ : Fin F.fan => copies original t)

/-- Summing the physically selected outputs gives the original product tensor
on every exterior bit assignment. The bottom tensor may be represented by a
single grid of repeated-width channels. -/
theorem histories_tensor (original : Pack D P bits K) (bottom : F.State bits start 0)
    (base : bottom.pack.tensor = original.tensor)
    (t : ℕ) (ht : t ≤ T) (x : Ports (width bits F.fan t)) :
    (F.copies original t).tensor x =
      ∑ j, ((F.histories deep bottom t).term j).pack.tensor x := by
  classical
  induction t with
  | zero =>
    change original.tensor x = ∑ _ : PUnit, bottom.pack.tensor x
    rw [Fintype.sum_unique, base]
  | succ t ih =>
    let H := F.histories deep bottom t
    let source := F.copies original t
    change (parallelPacks fun _ : Fin F.fan => source).tensor x = _
    rw [show (parallelPacks fun _ : Fin F.fan => source).tensor x =
      ∏ i : Fin F.fan, source.tensor (fun p => x (i,p)) from
      Network.parallel_value (fun _ : Fin F.fan => source.layout) (fun _ => source.table) x]
    trans ∏ i : Fin F.fan, ∑ j : H.Index, (H.term j).pack.tensor (fun p => x (i,p))
    · exact prod_congr rfl fun i _ => ih (by omega) (fun p => x (i,p))
    rw [Fintype.prod_sum]
    change _ = ∑ j : Σ c : Fin F.fan → H.Index, (F.epoch deep t fun i => H.term (c i)).Index, _
    rw [Fintype.sum_sigma]
    apply sum_congr rfl
    intro c _
    exact (Network.parallel_value (fun i => (H.term (c i)).pack.layout)
      (fun i => (H.term (c i)).pack.table) x).symm.trans
        (F.epoch_tensor deep (Nat.lt_of_succ_le ht) (fun i => H.term (c i)) x)

/-- The same sum holds after reconnecting the physical links, external pins
or any other exterior tensor. -/
theorem histories_sewn (original : Pack D P bits K) (bottom : F.State bits start 0)
    (base : bottom.pack.tensor = original.tensor)
    (t : ℕ) (ht : t ≤ T) {Q : Type*} {free : Q → ℕ}
    (outside : Network D (Q ⊕ Port F.fan P t) (Sum.elim free (width bits F.fan t)))
    (outer : outside.Tables K) (x : Ports free) :
    let source := F.copies original t
    let H := F.histories deep bottom t
    (outside.sew source.layout).value (outside.sewTables source.layout outer source.table) x =
      ∑ j, (outside.sew (H.term j).pack.layout).value
        (outside.sewTables (H.term j).pack.layout outer (H.term j).pack.table) x :=
  Network.value_sew_sum outside outer _ _ _ _ (F.histories_tensor deep original bottom base t ht) x

end Factory

/-- The paid crossing identity supplies one schedule and genuine physical
executions for every level, slot list and field-valued input tuple. -/
theorem nonempty_factory [NeZero D] {m : ℕ} (e : PaidIdentity K D m) (hm : 0 < m) :
    Nonempty (Factory D K) := by
  obtain ⟨S,h⟩ := exists_site_executions e hm
  let M (d : ℕ) (hd : d ≥ S.floor) (P : Type) [Fintype P] (bits : P → ℕ) :=
    (h d hd P bits).1.some
  exact ⟨Factory.ofSchedule S M (fun d hd P _ bits input route =>
    ((h d hd P bits).2 (M d hd P bits) input route).some)⟩

end Packing.PhysicalEpochs

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSiteGrid
section
/-! # Integral site routes and potential of the initial public neighbor grid

Only the grid channels crossing between distinct physical sites are charged.
The repeated-width grid is regular, so its endpoint concentration is bounded
by twice its total possible cable width. The construction uses the integral
routing generators present in the epoch schedule.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PhysicalEpochs

open Crossing Shortening Cover Epoch Finset
open scoped Classical

variable {D q d : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}

/-- The vertex and channel numbering of a public directed Cayley grid. This
description applies also after grouping its exterior slots into intervals. -/
structure GridShape (N : Network D P bits) (q d : ℕ) where
  /-- All physical vertices, indexed by the product deck. -/
  vertex : N.Site ≃ (Fin q → Deck (d+1))
  /-- One physical cable for every site and every direction. -/
  channel : N.Edge ≃ ((Fin q → Deck (d+1)) × DeckGrid.Direction q)
  /-- The site component of the channel is its source. -/
  source : ∀ e, vertex (N.src e) = (channel e).1
  /-- The target is the source translated by the public direction letter. -/
  target : ∀ e, vertex (N.dst e) = (channel e).1 * DeckGrid.step q (d+1) (channel e).2

namespace GridShape

/-- Reindexing the deck coordinates from the finite numbered grid to the cube. -/
def coordinate (ord : Cube D ≃ Fin q) : (Fin q → Deck (d+1)) ≃ (Cube D → Deck (d+1)) :=
  ord.symm.arrowCongr (Equiv.refl _)

noncomputable def representative (d : ℕ) (g : Deck (d+1)) : gamma 1 :=
  (QuotientGroup.mk'_surjective ((gamma (d+1)).subgroupOf (gamma 1)) g).choose

private theorem representative_eq (g : Deck (d+1)) : (representative d g : Deck (d+1)) = g :=
  (QuotientGroup.mk'_surjective ((gamma (d+1)).subgroupOf (gamma 1)) g).choose_spec

def letter (ord : Cube D ≃ Fin q) (j : DeckGrid.Direction q) : Cube D → gamma 1 :=
  fun i => if ord i = j.1 then ⟨j.2.val,routingGenerators_mem _ j.2.property⟩ else 1

theorem reduce_letter (ord : Cube D ≃ Fin q) (j : DeckGrid.Direction q) :
    reduceMove d (letter ord j) = coordinate ord (DeckGrid.step q (d+1) j) := by
  funext i
  by_cases hi : ord i = j.1 <;> simp [coordinate,reduceMove,letter,DeckGrid.step,productStep,hi]

variable {N : Network D P bits} (S : GridShape N q d) (ord : Cube D ≃ Fin q)
variable [Field K] (F : Factory D K) (table : N.Tables K)

/-- Integral lifts of every public grid vertex. Their reductions are the
numbered grid sites in the cube coordinate convention. -/
noncomputable def origin (v : N.Site) : Cube D → gamma 1 :=
  fun i => representative d (S.vertex v (ord i))

/-- Reducing a vertex lift recovers its exact public physical site. -/
theorem origin_reduction (v : N.Site) :
    reduceMove d (S.origin ord v) = coordinate ord (S.vertex v) :=
  funext fun i => representative_eq (S.vertex v (ord i))

/-- The actual bottom site pack for the public grid. Every nonlocal directed
cable is registered, including the padded ones with zero endpoint factors. -/
noncomputable def routesWith {L : ℝ} (allow : ∀ a : Cube D → gamma 1, a ≠ 1 →
    (∀ i, a i = 1 ∨ (a i).val ∈ routingGenerators) → a ∈ allowedMoves (Cube D) L) :
    SiteRoutes (Pack.mk N table) (Cube D) d L where
  origin := S.origin ord
  active e := decide (S.vertex (N.src e) ≠ S.vertex (N.dst e))
  step e he := by
    let j := (S.channel e).2
    refine ⟨letter ord j,allow _ ?_ ?_⟩
    · intro eq
      have red := reduce_letter (d := d) ord j
      rw [eq] at red
      have hj : DeckGrid.step q (d+1) j = 1 := by
        apply (coordinate ord).injective
        exact red.symm
      have h := of_decide_eq_true he
      apply h
      rw [S.source,S.target,show DeckGrid.step q (d+1) (S.channel e).2 = 1 from hj,mul_one]
    · intro i
      by_cases hi : ord i = j.1
      · exact Or.inr (by simp [letter,hi])
      · exact Or.inl (by simp [letter,hi])
  aligned e _ := by
    change reduceMove d (S.origin ord (N.dst e)) =
      reduceMove d (S.origin ord (N.src e)) * reduceMove d (letter ord (S.channel e).2)
    rw [S.origin_reduction,S.origin_reduction,S.source,S.target,reduce_letter]
    rfl

/-- Initial physical routes at the generator budget of this outer factory. -/
noncomputable def routes : SiteRoutes (Pack.mk N table) (Cube D) d F.L :=
  S.routesWith ord table F.generators

/-- In the actual routed grid a cable is charged precisely when it connects
distinct sites. -/
theorem active_iff (e : N.Edge) : (S.routes ord F table).active e ↔ N.src e ≠ N.dst e := by
  change decide (S.vertex (N.src e) ≠ S.vertex (N.dst e)) = true ↔ _
  simp

private theorem sum_active_le {V : Type*} [Fintype V] (act : V → Bool) (f : V → ℝ)
    (hf : ∀ e, 0 ≤ f e) : (∑ e : {e : V // act e}, f e) ≤ ∑ e : V, f e := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun e => act e = true) f]
  exact le_add_of_nonneg_right (sum_nonneg fun e _ => hf e)

omit [Field K] in
/-- With uniform width bound W, all sites have at most two ends of width W
per direction, counting both source and destination separately. -/
theorem incidence_le_of_reduction {L : ℝ} (s : SiteRoutes (Pack.mk N table) (Cube D) d L)
    (horigin : ∀ v, reduceMove d (s.origin v) = coordinate ord (S.vertex v)) {W : ℕ} (hwidth : ∀ e, N.width e ≤ W) (tile : Cube D → Deck (d+1)) :
    s.incidence tile ≤ 2 * Fintype.card (DeckGrid.Direction q) * (W : ℝ) := by
  let G := Fin q → Deck (d+1)
  let J := DeckGrid.Direction q
  let g := (coordinate ord).symm tile
  have end_le (endp : N.Edge → N.Site) (shift : J → Equiv.Perm G)
      (he : ∀ e, S.vertex (endp e) = shift (S.channel e).2 (S.channel e).1) :
      (∑ e : s.Active, if reduceMove d (s.origin (endp e.val)) = tile then (N.width e : ℝ) else 0) ≤
        Fintype.card J * (W : ℝ) := by
    let f (e : N.Edge) := if reduceMove d (s.origin (endp e)) = tile then (N.width e : ℝ) else 0
    have loc (e : N.Edge) : reduceMove d (s.origin (endp e)) = tile ↔
        shift (S.channel e).2 (S.channel e).1 = g := by
      rw [show reduceMove d (s.origin (endp e)) = coordinate ord (S.vertex (endp e)) from
        horigin _,he,← (coordinate ord).eq_symm_apply]
    calc
      _ ≤ ∑ e : N.Edge, f e := sum_active_le s.active f (fun e => by dsimp [f]; split <;> positivity)
      _ ≤ ∑ e : N.Edge, if shift (S.channel e).2 (S.channel e).1 = g then (W : ℝ) else 0 := by
        apply sum_le_sum
        intro e _
        dsimp only [f]
        by_cases h : shift (S.channel e).2 (S.channel e).1 = g
        · rw [ite_eq_left ((loc e).mpr h),ite_eq_left h]
          exact_mod_cast hwidth e
        · rw [ite_eq_right (fun eq => h ((loc e).mp eq)),ite_eq_right h]
      _ = ∑ e : G × J, if shift e.2 e.1 = g then (W : ℝ) else 0 :=
        S.channel.sum_comp (fun e => if shift e.2 e.1 = g then (W : ℝ) else 0)
      _ = _ := by
        rw [Fintype.sum_prod_type_right]
        have leg (j : J) : (∑ z : G, if shift j z = g then (W : ℝ) else 0) = W := by
          calc
            _ = ∑ z : G, if z = g then (W : ℝ) else 0 :=
              Equiv.sum_comp (shift j) (fun z => if z = g then (W : ℝ) else 0)
            _ = _ := by
              rw [sum_eq_single g]
              · exact ite_eq_left rfl
              · intro z _ hz; exact ite_eq_right hz
              · intro hg; exact False.elim (hg (mem_univ _))
        simp [leg]
  have hl := end_le N.src (fun _ => Equiv.refl G) S.source
  have hr := end_le N.dst (fun j => Equiv.mulRight (DeckGrid.step q (d+1) j)) S.target
  apply (add_le_add hl hr).trans_eq
  dsimp [J]
  ring

/-- Incidence of the grid using the schedule's chosen integral lifts. -/
theorem incidence_le {W : ℕ} (hwidth : ∀ e, N.width e ≤ W) (tile : Cube D → Deck (d+1)) :
    (S.routes ord F table).incidence tile ≤ 2 * Fintype.card (DeckGrid.Direction q) * (W : ℝ) := by
  exact S.incidence_le_of_reduction ord table _ (S.origin_reduction ord) hwidth tile

omit [Field K] in
set_option maxHeartbeats 1000000 in
/-- Nonlocal cable bits and weighted site concentration of the physical grid.
The bound includes all padded and repeated channels, independently of the
private equality/box factors installed at the vertices. -/
theorem potential_le_of_reduction {L weight : ℝ} (s : SiteRoutes (Pack.mk N table) (Cube D) d L)
    (horigin : ∀ v, reduceMove d (s.origin v) = coordinate ord (S.vertex v)) (hwgt : 0 ≤ weight)
    {W : ℕ} (hwidth : ∀ e, N.width e ≤ W) :
    s.potential weight ≤
      (1+2*weight) * CoverScale.sites (Cube D) d * Fintype.card (DeckGrid.Direction q) * (W : ℝ) := by
  let V := CoverScale.sites (Cube D) d
  let J := Fintype.card (DeckGrid.Direction q)
  let A := 2 * (J : ℝ) * W
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hbits : s.nonlocalWidth ≤ (V : ℝ)*J*W := by
    have hcard : Fintype.card N.Edge = V * J := by
      rw [Fintype.card_congr S.channel,Fintype.card_prod,Fintype.card_congr (coordinate (d := d) ord)]
      exact congrArg (· * J) (card_eq_sites (Cube D) d _)
    calc
      _ ≤ ∑ _ : N.Edge, (W : ℝ) := by
        apply sum_le_sum
        intro e _
        split
        · exact_mod_cast hwidth e
        · positivity
      _ = _ := by simp [hcard,mul_assoc]
  have hinc : s.incidenceConcentration ≤ V * A := by
    have bound (tiles : Fintype (Cube D → Deck (d+1))) :
        @tileConcentration _ tiles s.incidence ≤ (V : ℝ)*A := by
      let _ := tiles
      have he : @binEnergy _ tiles s.incidence ≤ (V : ℝ)*A^2 := by
        calc
          _ ≤ ∑ _ : Cube D → Deck (d+1), A^2 := by
            apply sum_le_sum
            intro tile _
            have h0 : 0 ≤ s.incidence tile := by
              unfold SiteRoutes.incidence
              apply add_nonneg <;> apply sum_nonneg <;> intro e _ <;> split <;> positivity
            exact pow_le_pow_left₀ h0 (S.incidence_le_of_reduction ord table s horigin hwidth tile) 2
          _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul,card_eq_sites (Cube D) d tiles]; rfl
      unfold tileConcentration
      rw [card_eq_sites (Cube D) d tiles]
      calc
        _ ≤ Real.sqrt V * Real.sqrt (V * A^2) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he) (Real.sqrt_nonneg _)
        _ = _ := by rw [Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_sq hA,← mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg _)]
    exact bound _
  have hw := mul_le_mul_of_nonneg_left hinc hwgt
  change s.nonlocalWidth + weight * s.incidenceConcentration ≤ _
  dsimp only [A] at hw
  change _ ≤ (1+2*weight) * V * J * W
  linarith only [hbits,hw]


/-- Potential of the public grid in the outer epoch factory. -/
theorem potential_le {W : ℕ} (hwidth : ∀ e, N.width e ≤ W) :
    (S.routes ord F table).potential F.weight ≤
      (1+2*F.weight) * CoverScale.sites (Cube D) d * Fintype.card (DeckGrid.Direction q) * (W : ℝ) := by
  exact S.potential_le_of_reduction ord table _ (S.origin_reduction ord) F.weight_pos.le hwidth

end GridShape
end Packing.PhysicalEpochs

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSiteDecay
section
/-!
# Physical cable width at the last epoch

The potential of a site-routed pack counts its actual nonlocal bits together
with its weighted endpoint concentration. Applying the recurrence to each
dependent selected history gives the uniform exterior budget at the depth
chosen from the team size.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PhysicalEpochs.Factory

open Shortening Shortening.Adaptive Cover Epoch Filter TeamScales Finset
open scoped Classical
attribute [local instance] Epoch.Round.portFintype

variable {D : ℕ} {K : Type*} [Field K] (F : Factory D K)
variable {P : Type} [Fintype P] {bits : P → ℕ} {start T : ℕ}
variable (deep : F.floor + 1 + F.drop*T ≤ start)

include deep in
private theorem volume_le {t : ℕ} (ht : t ≤ T) :
    CoverScale.sites (Cube D) (F.depth start t) ≤ CoverScale.sites (Cube D) start := by
  have hmul := Nat.mul_le_mul_left F.drop ht
  have hs : 1 ≤ F.depth start t := by
    unfold depth
    omega
  let d := F.depth start t
  have hadd : d + F.drop*t = start := by dsimp [d,depth]; omega
  conv_rhs => rw [← hadd,CoverScale.sites_add _ hs]
  apply Nat.le_mul_of_pos_left
  exact pow_pos (zero_lt_one.trans (CoverScale.one_lt_factor _)) _

set_option maxHeartbeats 1200000 in
/-- Dividing by the number of original copies allows the same scalar
recurrence to dominate every physical branch, including the incidence
contribution to its potential. The copy count at the bottom is independent
of the representation of the bottom external slots. -/
theorem normalized_bound {b : ℕ} (hb : 0 < b) (bottom : F.State bits start 0)
    (I : ℕ → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hbase : bottom.route.potential F.weight / b ≤ I 0)
    (hvol : F.E * CoverScale.sites (Cube D) start ≤ A)
    (hstep : ∀ t < T, I t / 2 + A ≤ I (t+1)) (t : ℕ)
    (q : (F.histories deep bottom t).Index) :
    ((F.histories deep bottom t).term q).route.potential F.weight / ((b : ℝ) * F.fan^t) ≤ I t := by
  let count (t : ℕ) : ℝ := b * (F.fan : ℝ)^t
  have hk : 0 < F.k := by have := F.k_two; omega
  have hfan : 0 < F.fan := pow_pos hk _
  have hc t : 1 ≤ count t :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hb)
      (one_le_pow₀ (by exact_mod_cast hfan))
  apply (div_le_iff₀ (zero_lt_one.trans_le (hc t))).mpr
  refine history_induction bottom (F.epoch deep) (fun n p => p.route.potential F.weight ≤ I n * count n) ?_ ?_ t q
  · simpa [count] using (div_le_iff₀ (show 0 < (b : ℝ) by exact_mod_cast hb)).mp hbase
  intro n child hchild
  by_cases ht : n < T
  · let H := F.output deep ht child
    let Z : ProfileSum (F.State bits start (n+1)) :=
      ⟨Fin H.terms,inferInstance,fun j => ⟨H.pack j,reindexRoutes (F.levels deep ht).2.1 (H.routes j)⟩⟩
    rw [show F.epoch deep n child = Z from dite_eq_left ht]
    intro j
    change (reindexRoutes _ (H.routes j)).potential F.weight ≤ _
    rw [reindexRoutes_potential]
    have he := H.bound j
    have hmax : maximumLeaf hk id
        (fun i => (reindexRoutes (F.levels deep ht).2.2.symm (child i).route).potential F.weight) ≤ I n * count n := by
      apply sup'_le
      intro i _
      exact (reindexRoutes_potential _ _ _).le.trans (hchild i)
    have hv (tiles : Fintype (Cube D → Deck (F.depth start (n+1)-1+1+F.drop+1))) :
        F.E * (@Fintype.card _ tiles : ℝ) ≤ A := by
      rw [card_eq_sites (Cube D) _ tiles]
      rw [(F.levels deep ht).2.2]
      apply le_trans _ hvol
      apply mul_le_mul_of_nonneg_left _ F.E_pos.le
      exact_mod_cast F.volume_le deep ht.le
    have hden : (F.k : ℝ)^F.stages = (F.fan : ℝ) := (Nat.cast_pow F.k F.stages).symm
    have hcst := le_mul_of_one_le_right hA (hc n)
    have hn := mul_le_mul_of_nonneg_right (hstep n ht) (zero_lt_one.trans_le (hc n)).le
    have hy : (H.routes j).potential F.weight / (F.fan : ℝ) ≤ I (n+1)*count n := by
      rw [← hden]
      apply he.trans
      apply (add_le_add (div_le_div_of_nonneg_right hmax (by norm_num : (0:ℝ) ≤ 2)) (hv _)).trans
      apply (add_le_add_right hcst _).trans
      convert hn using 1; ring
    calc
      _ ≤ (I (n+1)*count n) * (F.fan : ℝ) :=
        (div_le_iff₀ (by exact_mod_cast hfan)).mp hy
      _ = _ := by dsimp [count]; rw [pow_succ]; ring
  · let Z : ProfileSum (F.State bits start (n+1)) := ⟨Empty,inferInstance,Empty.elim⟩
    rw [show F.epoch deep n child = Z from dite_eq_right ht]
    exact fun q => Empty.elim q

private noncomputable def envelope (x A : ℝ) : ℕ → ℝ
  | 0 => x
  | t+1 => envelope x A t / 2 + A

/-- Little-o of the rounded exterior budget, simultaneously for all physical
histories and all positive batch sizes up to the prescribed stretched
exponential. The initial cost is measured on the very bottom bundle fed to
the first epoch. -/
theorem eventually_nonlocal_width {τ : ℝ} (hτ : 0 < τ) (hτ' : τ < 1/2) (u : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ (C ε : ℝ), 0 ≤ C → 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2 ^ ((n : ℝ) ^ ω) →
    ∀ {P : Type} [Fintype P] {bits : P → ℕ} {b start : ℕ} (_hb : 0 < b)
      (deep : F.floor + 1 + F.drop * epochs τ n ≤ start)
      (_hv : (CoverScale.sites (Cube D) start : ℝ) ≤ r * (n : ℝ) ^ (9/10 : ℝ))
      (bottom : F.State bits start 0),
      bottom.route.potential F.weight / b ≤ C * volume τ r n * (logWidth r n : ℝ)^u →
      ∀ q : (F.histories deep bottom (epochs τ n)).Index,
        ((F.histories deep bottom (epochs τ n)).term q).route.nonlocalWidth /
          ((b : ℝ) * F.fan ^ epochs τ n) ≤ ε * exterior (τ/5) r n := by
  obtain ⟨ω,hω,h⟩ := eventually_charged_width hτ hτ' u
  refine ⟨ω,hω,?_⟩
  intro C ε hC hε
  filter_upwards [h C F.E ε hC F.E_pos.le hε] with n hn
  intro r hr hr' P _ bits b start hb deep hv bottom hbot q
  let a := F.E * r * (n : ℝ)^(9/10 : ℝ)
  let f := envelope (bottom.route.potential F.weight / b) a
  have hv' : F.E * CoverScale.sites (Cube D) start ≤ a := by
    simpa only [a,mul_assoc] using mul_le_mul_of_nonneg_left hv F.E_pos.le
  have hh := F.normalized_bound deep hb bottom f (show 0 ≤ a by dsimp [a]; exact mul_nonneg (mul_nonneg F.E_pos.le (Nat.cast_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (le_refl _) hv' (fun _ _ => le_refl _) _ q
  have hcost := hn r hr hr' f hbot (fun _ _ => le_refl _)
  apply le_trans _ (hh.trans hcost)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact le_add_of_nonneg_right (mul_nonneg F.weight_pos.le
    ((F.histories deep bottom (epochs τ n)).term q).route.nonneg_width_concentration.2)

end Packing.PhysicalEpochs.Factory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewFactoryRetention
section
/-! # Iterating the site map of an actual packing factory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Adaptive Packing Packing.PhysicalEpochs

variable {D : ℕ} {P K : Type} [Fintype P] [Field K] {bits : P → ℕ}
    (F : Factory D K) {start T : ℕ} (deep : F.floor+1+F.drop*T ≤ start)

/-- Each actual local epoch retains the child boxes at the vertices of its
own chosen profile. Both a direct and an input-sorted crossing can supply
this address map. -/
abbrev FactoryStepHosts := ∀ (n : ℕ) (_ : n < T) (c : Fin F.fan → F.State bits start n)
    (q : (F.epoch deep n c).Index), Retains (parallelPacks fun i => (c i).pack).layout
      ((F.epoch deep n c).term q).pack.layout

variable (step : FactoryStepHosts (bits := bits) F deep) (bottom : F.State bits start 0)

/-- Compose the true per-epoch site maps on the nested history, prefixing
each branch by its own child number. -/
noncomputable def factoryNestedHosts :
    (n : ℕ) → (hn : n ≤ T) → (q : (F.histories deep bottom n).Index) →
    Retains (parallelLeaves (fun _ : Unit => bottom.pack) n (leavesEquiv F.fan Unit n fun _ => ())).layout
      ((F.histories deep bottom n).term q).pack.layout
  | 0, _, _ => Retains.id _
  | n+1, hn, q => by
    let H := F.histories deep bottom n
    let c := fun i : Fin F.fan => H.term (q.1 i)
    exact (Retains.parallel fun i => factoryNestedHosts n (Nat.le_of_succ_le hn) (q.1 i)).trans
      (step n (Nat.lt_of_succ_le hn) c q.2)

/-- Original vertex addresses for the true flattened outputs of the whole
factory, with the leaf number in the outer row-major order. -/
noncomputable def factoryOuterHosts (q : (F.histories deep bottom T).Index) :
    Retains (parallelPacks (fun _ : Fin (F.fan^T) => bottom.pack)).layout
      (flattenPack T ((F.histories deep bottom T).term q).pack).layout :=
  (flatOriginal (fun _ : Unit => bottom.pack) T (fun _ => ())).trans
    (factoryNestedHosts F deep step bottom T le_rfl q).flat

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSiteExecution
section
/-! # Actual site-to-site epochs acting on conditioned parameter polynomials -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening Cover Epoch Epoch.Round Adaptive Packing Catalog
open scoped Classical BigOperators BorderVNP.Epoch.Cube

def sameStorage {D : ℕ} {P : Type*} {bits : P → ℕ} {N M : Network D P bits}
    (eqn : N = M) : Storage N M := eqn ▸ Storage.id N

variable {D m rounds k : ℕ} [NeZero D] {E Team Param Gadget P : Type} [Field E]
    [Fintype Team] [Fintype Param] [Fintype P] {exp : ℕ} {bits : P → ℕ} {e : PaidIdentity E D m}
    {h H ν : ℝ} {path : StagePath rounds e (Cube D) h H ν} {C : Fin rounds → ℕ}
    {last high : ℕ} {hk : 0 < k} {machine : SiteMachine path C last high hk P bits}
    {low : ℕ} {L weight error A Cout : ℝ} {cap : ℕ} {hh : 0 < h}
    {input : Fin (k^rounds) → Pack D P bits E} {route : ∀ i, SiteRoutes (input i) (Cube D) high L}
    (run : SiteExecution (low := low) machine hh input route weight error A Cout cap)

namespace SiteReplay

/-- The leaf tags travel from the actual input pack, through its precise
subdivision, onto the prepared state selected by this site execution. -/
noncomputable def installed (i : Fin (k^rounds)) (t : Tracked Team Param Gadget exp (input i).layout) :
    Tracked Team Param Gadget exp (run.flat i).val.pack.layout := by
  let data := run.initialSites i
  let original := sameStorage (congrArg Pack.layout (run.originalPack i).symm)
  let stored := sameStorage (congrArg (fun p => p.pack.layout) data.realizes.symm)
  exact stored.tracked ((original.tracked t).subdivide (data.routes.routes h))

/-- The genuine equality factors add one assignment per carried wire word. -/
theorem installed_tensor {R : Type*} [CommSemiring R] (i : Fin (k^rounds)) (t : Tracked Team Param Gadget exp (input i).layout)
    (values : Gadget → R) (x : Ports bits) :
    ((installed run i t).valued values).tensor x = (t.valued values).tensor x := by
  let data := run.initialSites i
  let original := sameStorage (congrArg Pack.layout (run.originalPack i).symm)
  let stored := sameStorage (congrArg (fun p => p.pack.layout) data.realizes.symm)
  exact (stored.tracked_tensor _ values x).trans
    (((original.tracked t).subdivide_tensor (data.routes.routes h) values x).trans
      (original.tracked_tensor t values x))

/-- Direct storage in the site machine leaves all wire labels intact. -/
noncomputable def storage (machine : SiteMachine path C last high hk P bits) : ProgramStorage machine.F :=
  ProgramStorage.ofLayoutEq machine.F fun i c q =>
    congrArg (fun p => p.pack.layout) (machine.stored i c q).symm

variable (pos : e.Entry → Gadget) (t : ∀ i, Tracked Team Param Gadget exp (input i).layout)

/-- The actual flat output and its unary readback at the profile chosen by
the geometric execution's own enumeration. -/
noncomputable def term (j : Fin run.expansion.terms) :
    Tracked (Fin (k^rounds) × Team) Param Gadget exp (run.expansion.pack j).layout :=
  Replay.terminal machine.F (storage machine) pos run.flat
    (fun i => installed run i (t i)) (run.enum j)

/-- Every attained site epoch, including its equality subdivisions and
final rounding, acts on arbitrary conditioned source entries and preserves
their polynomial sum on the exact same physical networks as (6.1). -/
theorem sum_terms (values : Gadget → E) (lookup : ∀ i, values (pos i) = e.entry i)
    (x : Ports (fun p : Fin (k^rounds) × P => bits p.2)) :
    (∏ i, ((t i).valued values).tensor (fun p => x (i,p))) =
      ∑ j, ((term run pos t j).valued values).tensor x := by
  let leaf := fun i => installed run i (t i)
  refine Eq.trans (Finset.prod_congr rfl fun i _ => (installed_tensor run i (t i) values (fun p => x (i,p))).symm) ?_
  refine (Replay.terminal_sum machine.F (storage machine) pos values lookup run.flat leaf x).trans ?_
  exact (run.enum.sum_comp (fun q => ((Replay.terminal machine.F (storage machine) pos run.flat leaf q).valued values).tensor x)).symm

end SiteReplay
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewEpoch
section
/-! # Actual site-to-site execution retains every external attachment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Epoch Epoch.Round Adaptive Packing Catalog CellEntries
open scoped Classical BorderVNP.Epoch.Cube

variable {D : ℕ} {P : Type} {bits : P → ℕ}

/-- Identify two recorded presentations of the same physical layout. -/
def Retains.ofEq {N M : Network D P bits} (h : N = M) : Retains N M :=
  h ▸ Retains.id N

variable {m rounds k : ℕ} [NeZero D] {E : Type} [Field E] [Fintype P] {e : PaidIdentity E D m}
    {h H ν : ℝ} {path : StagePath rounds e (Cube D) h H ν} {C : Fin rounds → ℕ}
    {last high : ℕ} {hk : 0 < k} {machine : SiteMachine path C last high hk P bits}
    {low : ℕ} {L weight error A Cout : ℝ} {cap : ℕ} {hh : 0 < h}
    {input : Fin (k^rounds) → Pack D P bits E} {route : ∀ i, SiteRoutes (input i) (Cube D) high L}
    (run : SiteExecution (low := low) machine hh input route weight error A Cout cap)

/-- At installation each original host remains as the old endpoint of
the actual geodesic subdivision used by this site execution. -/
noncomputable def installedHosts (i : Fin (k^rounds)) :
    Retains (input i).layout (run.flat i).val.pack.layout := by
  let data := run.initialSites i
  let original := Retains.ofEq (congrArg Pack.layout (run.originalPack i).symm)
  let stored := Retains.ofEq (congrArg (fun p => p.pack.layout) data.realizes.symm)
  exact original.trans ((Retains.subdivide data.pack.layout (data.routes.routes h)).trans stored)

/-- Every output of the actual site epoch retains the original input
attachment at the row-major leaf number of the site machine. -/
noncomputable def epochHosts (j : Fin run.expansion.terms) :
    Retains (parallelPacks input).layout (run.expansion.pack j).layout :=
  (Retains.parallel (installedHosts run)).trans
    (terminalHosts machine.F (SiteReplay.storage machine) run.flat (run.enum j))

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewCellBudget
section
/-! # Records charged at the true final cells after exterior sewing

Different teams in one bottom bundle retain the same physical site. The
bounds below sum by the original team and block, allowing all their
images to coincide in the final cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Finset
open scoped BigOperators Classical

variable {D R r w link g V : ℕ} {P : Type} {N : Network D P (fun _ => 1)}
    {physical : PublicPort R r w link ≃ P} (h : BlockHosts N physical g)
    (hg : 0 < g) (small : g ≤ link) (room : r*(2*w+R*link) ≤ V*g)

private def originKey (c : Bool × Cables R r w link g) : FreeBlock R V :=
  let a := fieldBlock w (2*w+R*link) link g c.2 c.1
  (a.1,⟨a.2,fieldBlock_lt _ _ _ _ V hg (by omega) room c.2 c.1⟩)

private theorem originKey_iff (c : Bool × Cables R r w link g) (a : FreeBlock R V) :
    originKey hg room c = a ↔ fieldBlock w (2*w+R*link) link g c.2 c.1 = (a.1,a.2.val) := by
  constructor
  · rintro rfl
    rfl
  · intro he
    have ht : (fieldBlock w (2*w+R*link) link g c.2 c.1).1 = a.1 := congrArg Prod.fst he
    have hs : (fieldBlock w (2*w+R*link) link g c.2 c.1).2 = a.2.val := congrArg Prod.snd he
    exact Prod.ext ht (Fin.ext hs)

include small in
private theorem perBlock (a : FreeBlock R V) (expanded : Bool) :
    (∑ c : {x : Bool × Cables R r w link g // originKey hg room x = a},
      recordCost expanded (cableWidth c.val.2)) ≤ 4 + if expanded then g else 0 := by
  let pred := fun c : Bool × Cables R r w link g =>
    fieldBlock w (2*w+R*link) link g c.2 c.1 = (a.1,a.2.val)
  let eqv := Equiv.subtypeEquivRight (fun c => originKey_iff hg room c a)
  have reorder :
      (∑ c : {x : Bool × Cables R r w link g // originKey hg room x = a},
        recordCost expanded (cableWidth c.val.2)) =
      ∑ c : {x // pred x}, recordCost expanded (cableWidth c.val.2) :=
    Fintype.sum_equiv eqv _ _ (fun _ => rfl)
  have hc : Fintype.card {x // pred x} ≤ 4 := by
    simpa only [Fintype.card_subtype] using
      physical_ends_per_block (r := r) w (2*w+R*link) link g (by omega) hg small a.1 a.2.val
  have hw := physical_width_per_block (r := r) w (2*w+R*link) link g (by omega) hg a.1 a.2.val
  rw [reorder]
  cases expanded
  · change (∑ _ : {x // pred x}, (1 : ℕ)) ≤ 4+0
    simpa using hc
  · change (∑ c : {x // pred x}, (1+cableWidth c.val.2)) ≤ 4+g
    rw [sum_add_distrib,sum_const,card_univ,nsmul_one,Nat.cast_id]
    exact Nat.add_le_add hc hw

include hg small room in
/-- At an arbitrary set of final host vertices, charge the exterior
incidences to the original team and block of each end. -/
theorem BlockHosts.endRecords_cell (expanded : Bool) (test : N.Site → Prop) :
    h.bundle.endRecords expanded test ≤
      testedWidth (fun _ : FreeBlock R V => 4 + if expanded then g else 0)
        (fun a => test (h.groupOwner a)) := by
  let A := Bool × Cables R r w link g
  let key := originKey (R := R) (r := r) (w := w) (link := link) hg room
  let val := fun c : A => if test (h.bundle.endpoint c.2 c.1) then recordCost expanded (cableWidth c.2) else 0
  have atKey (c : A) : h.bundle.endpoint c.2 c.1 = h.groupOwner (key c) := rfl
  change (∑ c : A, val c) ≤ ∑ a : FreeBlock R V, if test (h.groupOwner a) then _ else 0
  rw [← Fintype.sum_fiberwise key val]
  apply Finset.sum_le_sum
  intro a _
  have same (x : {x : A // key x = a}) : h.bundle.endpoint x.val.2 x.val.1 = h.groupOwner a :=
    (atKey x.val).trans (congrArg h.groupOwner x.property)
  by_cases ha : test (h.groupOwner a)
  · simp only [val,same,ite_eq_left ha]
    exact perBlock hg small room a expanded
  · simp only [val,same,ite_eq_right ha,sum_const_zero,le_refl]

include hg small room in
/-- The true compact network costs the unchanged boxes and internal cables,
plus at most five public records and two blocks of bits for each retained
team and original site in the cell. -/
theorem BlockHosts.grouped_cell (expanded : Bool) (prior payload : N.Site → ℕ) (test : N.Site → Prop) :
    localRecords (h.bundle.freeGroups h.groupOwner : Network D (FreeBlock R V) (fun _ => g))
        expanded prior payload test ≤
      boxCableRecords N expanded prior payload test +
        testedWidth (fun _ : FreeBlock R V => 5 + if expanded then 2*g else 0)
          (fun a => test (h.groupOwner a)) := by
  have before := h.bundle.localRecords_layout expanded prior payload test
  let free := testedWidth (fun _ : FreePort R r w => recordCost expanded 1)
    (fun f => test (N.attach (h.bundle.ports (.inl f))))
  change boxCableRecords h.bundle.layout expanded prior payload test + free =
    boxCableRecords N expanded prior payload test + free + h.bundle.endRecords expanded test at before
  have boxes : boxCableRecords h.bundle.layout expanded prior payload test =
      boxCableRecords N expanded prior payload test + h.bundle.endRecords expanded test := by omega
  change boxCableRecords h.bundle.layout expanded prior payload test +
    testedWidth (fun _ : FreeBlock R V => recordCost expanded g) (fun a => test (h.groupOwner a)) ≤ _
  rw [boxes, Nat.add_assoc]
  apply Nat.add_le_add_left
  refine (Nat.add_le_add_right (h.endRecords_cell hg small room expanded test) _).trans ?_
  unfold testedWidth
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : test (h.groupOwner a) <;> cases expanded <;> simp [ha,recordCost]
  omega

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0294x2
section


-- SOURCE OAI.Computability.BorderVNP.CubeScatterTransmissionHeader
section
/-! # Recovering the unique common header from the native startup copies -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader

open VPVNP BurstRAM Diagonal.Layout RoutingISA Routing DiagonalResidueRAM


variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}

/-- An arbitrary return of the actual pre-scheduling header reader equates
the prefixes of every two incident physical blocks. -/
theorem incident_of_header_return (u : Fin (R+1)) (ib hb sb dst : ℕ) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (r : Bank w) (m : Memory w) (hw : 0 < w)
    (physical : (G.processorFields u pin ext ib hb sb).ContainsInput m)
    (frame : (G.transferFrame u L.header dst).At (readings pub) (readings m))
    (fit : (G.transferFrame u L.header dst).Fits w (pub 0).val)
    {es r' m'} (run : Runs pub mac readBroadcast r m es r' m') :
    ∀ b c : Block (R+1), Incident u b → Incident u c →
      (L.exteriorEquiv ext).broadcast b = (L.exteriorEquiv ext).broadcast c := by
  let f := G.transferFrame u L.header dst
  obtain ⟨ne,lt⟩ := f.partner_spec L.three
  let partner : Fin (R+1) := ⟨f.partner,lt⟩
  have hp : u ≠ partner := fun eq => ne (congrArg Fin.val eq.symm)
  have read (v : Fin (R+1)) (diff : u ≠ v) (i : Fin L.header) :
      readings m (f.addr v i.val) = ((L.exteriorEquiv ext).broadcast (blockOf u v diff) i).toNat :=
    G.read_message_header L u v diff pin ext ib hb sb m physical hw i
  have bits : f.ReferenceBits (readings m) := fun i hi => (read partner hp ⟨i,hi⟩).trans_lt (Bool.toNat_lt _)
  have ok := (readBroadcast_test f pub mac r m frame fit bits).sound run
  have each (v : Fin (R+1)) (diff : u ≠ v) (i : Fin L.header) :
      ((L.exteriorEquiv ext).broadcast (blockOf u v diff) i).toNat =
        ((L.exteriorEquiv ext).broadcast (blockOf u partner hp) i).toNat :=
    (read v diff i).symm.trans ((ok.1 v v.isLt (fun eq => diff (Fin.ext eq.symm)) i.val i.isLt).trans (read partner hp i))
  intro b c atB atC
  obtain ⟨v,hv,rfl⟩ := exists_partner atB
  obtain ⟨z,hz,rfl⟩ := exists_partner atC
  funext i
  exact (show Function.Injective Bool.toNat by decide) ((each v hv i).trans (each z hz i).symm)

/-- The observed header is the full physical prefix of a fixed unordered block. -/
def observed (L : WireLayout (R+1) r link) (ext : Exterior R r link → Bool) (fixed : Block (R+1)) : List Bool :=
  List.ofFn ((L.exteriorEquiv ext).broadcast fixed)

@[simp] theorem observed_length (L : WireLayout (R+1) r link) (ext : Exterior R r link → Bool) (fixed : Block (R+1)) :
    (observed L ext fixed).length = L.header := List.length_ofFn

/-- The observed list records the genuine broadcast function at the fixed block. -/
theorem observed_bits (L : WireLayout (R+1) r link) (ext : Exterior R r link → Bool) (fixed : Block (R+1)) :
    headerBits (observed L ext fixed) (observed_length ..) = (L.exteriorEquiv ext).broadcast fixed := by
  funext i
  simp only [headerBits,observed,List.getElem_ofFn]

/-- All returning native header copies store this one exact list in every team's
RAM, including the branch bit and every advertised coordinate. -/
theorem observed_of_returns (fixed : Block (R+1)) (ib hb sb dst : Fin (R+1) → ℕ)
    (pub : Fin (R+1) → Arg → Word w) (mac : Fin (R+1) → TeamOpcode.Macros w 8)
    (regs : Fin (R+1) → Bank w) (m : Fin (R+1) → Memory w) (hw : 0 < w)
    (physical : ∀ u, (G.processorFields u pin ext (ib u) (hb u) (sb u)).ContainsInput (m u))
    (frame : ∀ u, (G.transferFrame u L.header (dst u)).At (readings (pub u)) (readings (m u)))
    (fit : ∀ u, (G.transferFrame u L.header (dst u)).Fits w (pub u 0).val)
    (z : ∀ u, Evaluator.Returns readBroadcast (pub u) (mac u) (regs u) (m u)) :
    LocalBroadcast (L.exteriorEquiv ext).broadcast ∧
      ∀ u, FlatAt (z u).val.2.2 (dst u) (observed L ext fixed) := by
  have all : LocalBroadcast (L.exteriorEquiv ext).broadcast := fun u =>
    incident_of_header_return u (ib u) (hb u) (sb u) (dst u) (pub u) (mac u) (regs u) (m u) hw
      (physical u) (frame u) (fit u) (z u).property
  refine ⟨all,?_⟩
  intro u
  obtain ⟨es,bank,mem,canon,_,_,_,read⟩ := native_copy L G u pin ext (observed L ext fixed) (observed_length ..)
    (fun k => (broadcast_eq all k fixed).trans (observed_bits ..).symm)
    (ib u) (hb u) (sb u) (dst u) (pub u) (mac u) (regs u) (m u) hw (physical u) (frame u) (fit u)
  have same := (canon.unique_of_deterministic (by decide) (z u).property).2.2
  exact same ▸ flatAt_of_values hw mem (dst u) (observed L ext fixed) read

end TeamContraction.JointHeader

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteExteriorBootstrap
section
/-! # Starting the public schedule before its payload widths have been computed -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader

open Diagonal.Layout Routing

variable {R r link : ℕ}

/-- Physical exterior containing the supplied bits on the prefix of each block and zeros on the suffix. -/
def bootstrap (bits : List Bool) (x : Exterior R r link) : Bool :=
  bits[(finProdFinEquiv x.2).val]?.getD false

/-- The preliminary layout fits from the header bound alone. Its messages have no routed bits. -/
def headerOnly (bits : List Bool) (three : 2 < R+1) (room : bits.length ≤ r*link) : WireLayout (R+1) r link :=
  ⟨three,fun _ _ => 0,bits.length,fun b => by
    have empty (u v : Fin (R+1)) : legLoad three (fun _ _ => 0) u v = 0 := by
      unfold legLoad
      apply Finset.sum_eq_zero
      intro z _
      by_cases h : u=z <;> simp [demand,pairLoad,pairBits,h]
    simpa only [empty,Nat.add_zero] using room⟩

/-- Encoding an empty payload in any later computed layout recovers exactly the initial physical bits. -/
theorem exterior_zero (L : WireLayout (R+1) r link) (bits : List Bool) (len : bits.length=L.header) :
    exterior L bits len (fun _ _ _ => false) = bootstrap bits := by
  funext ⟨block,addr⟩
  obtain ⟨slot,rfl⟩ := (L.coordinates block).surjective addr
  change L.regionValues _ block ((L.coordinates block).symm (L.coordinates block slot)) =
    bits[(finProdFinEquiv (L.coordinates block slot)).val]?.getD false
  rw [Equiv.symm_apply_apply]
  have ordinal : finProdFinEquiv (L.coordinates block slot) = L.position block slot :=
    finProdFinEquiv.apply_symm_apply _
  simp only [ordinal]
  rcases slot with j | p | p | j
  · simp only [L.position_header]
    rw [List.getElem?_eq_getElem (by have := j.isLt; omega)]
    rfl
  · simp only [L.position_low]
    rw [List.getElem?_eq_none (by omega)]
    rfl
  · simp only [L.position_high]
    rw [List.getElem?_eq_none (by omega)]
    rfl
  · simp only [L.position_padding]
    rw [List.getElem?_eq_none (by omega)]
    rfl

/-- The bootstrap and the intended exterior present the same bit list to the native header copy. -/
theorem observed_exterior (L : WireLayout (R+1) r link) (bits : List Bool) (len : bits.length=L.header)
    (payload : Fin (R+1) → Fin (R+1) → ℕ → Bool) (block : Block (R+1)) :
    observed L (exterior L bits len payload) block = bits := by
  unfold observed
  rw [exterior_header]
  have list {H : ℕ} (h : bits.length=H) : List.ofFn (headerBits bits h)=bits := by
    subst H
    exact List.ofFn_getElem
  exact list len

/-- This startup uses only the shared header length and physical block capacity. -/
theorem bootstrap_observed (bits : List Bool) (three : 2 < R+1) (room : bits.length ≤ r*link) (block : Block (R+1)) :
    observed (headerOnly bits three room) (bootstrap bits) block = bits := by
  rw [← exterior_zero (headerOnly bits three room) bits rfl]
  exact observed_exterior _ _ _ _ _

end TeamContraction.JointHeader

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionTableAllocation
section
/-! # Deterministic physical placement of the routing tables

Reserve the arrays from a chosen base after the full boot frame, input and any earlier
scratch buffers. The public bases depend on the maximum number of rows, so a dynamically
emitted row count changes the loop extent without moving any later array.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- The order of the six native arrays, allowing gaps between them. -/
structure TableLayout.Ordered (l : TableLayout) : Prop where
  /-- All 31 boot fields precede the transmission records. -/
  frame : l.frame + 31 ≤ l.records
  /-- All seven-word records precede the square width table. -/
  records : l.records + 7*l.count ≤ l.widths
  /-- The width table precedes the cubic offset table. -/
  widths : l.widths + l.teams^2 ≤ l.offsets
  /-- The offset table precedes the oriented total table. -/
  offsets : l.offsets + l.teams^3 ≤ l.used
  /-- The oriented total table precedes the ordinal table. -/
  used : l.used + l.teams^2 ≤ l.ordinals

/-- Increasing half-open array intervals give all word-fit and separation
conditions required by the scheduler. -/
theorem TableLayout.Ordered.allocated {l : TableLayout} (ordered : l.Ordered)
    {w : ℕ} (teams : 2 < l.teams) (room : l.ordinals+l.count < 2^w) : l.Allocated w := by
  obtain ⟨frame,records,widths,offsets,used⟩ := ordered
  refine ⟨teams,by omega,?_,?_⟩
  · intro a
    cases a <;> simp only [TableLayout.base,TableLayout.length] <;> omega
  · intro a b i hn ha hb
    cases a <;> cases b <;> simp_all only [TableLayout.contains,TableLayout.base,TableLayout.length,
      ne_eq,not_true_eq_false] <;> omega

/-- Place the six routing arrays in their native order. The row count can be
chosen after the public record capacity and all directory pointers are fixed. -/
def TableLayout.reserve (frame records R maxRows count : ℕ) : TableLayout :=
  let widths := records + 7*maxRows
  let offsets := widths + R^2
  let used := offsets + R^3
  let ordinals := used + R^2
  ⟨frame,R,count,records,widths,offsets,used,ordinals⟩

/-- First address available for later payload or cell-input arrays. -/
def TableLayout.reserveEnd (records R maxRows : ℕ) : ℕ :=
  records + 8*maxRows + 2*R^2 + R^3

/-- Reserving from any base after the boot frame accommodates every emitted row count
up to the prescribed capacity. -/
theorem TableLayout.reserve_ordered {frame records R maxRows count : ℕ} (frameRoom : frame+31 ≤ records)
    (rows : count ≤ maxRows) : (TableLayout.reserve frame records R maxRows count).Ordered := by
  constructor <;> dsimp [TableLayout.reserve] <;> omega

/-- The fixed allocation's upper sentinel bounds the live ordinal array. -/
theorem TableLayout.reserve_extent {frame records R maxRows count : ℕ} (rows : count ≤ maxRows) :
    let l := TableLayout.reserve frame records R maxRows count
    l.ordinals+l.count ≤ TableLayout.reserveEnd records R maxRows := by
  dsimp [TableLayout.reserve,TableLayout.reserveEnd]
  omega

/-- A single fitted upper sentinel supplies every required address bound for the
concrete scheduler allocation. -/
theorem TableLayout.reserve_allocated {w frame records R maxRows count : ℕ} (teams : 2 < R)
    (frameRoom : frame+31 ≤ records) (rows : count ≤ maxRows)
    (room : TableLayout.reserveEnd records R maxRows < 2^w) :
    (TableLayout.reserve frame records R maxRows count).Allocated w :=
  (TableLayout.reserve_ordered frameRoom rows).allocated teams
    ((TableLayout.reserve_extent rows).trans_lt room)

/-- The same quartic word range used by the packed-directory writer covers this
allocation's final sentinel when the base, team count and record capacity fit the
public bound. -/
theorem TableLayout.reserveEnd_le_wordBound {records R maxRows B : ℕ}
    (base : records ≤ B) (teams : R ≤ B) (rows : maxRows ≤ B) :
    TableLayout.reserveEnd records R maxRows ≤ Packing.Directory.ISA.wordBound B := by
  calc
    _ ≤ B + 8*B + 2*B^2 + B^3 := by unfold TableLayout.reserveEnd; gcongr
    _ ≤ _ := by unfold Packing.Directory.ISA.wordBound; nlinarith [Nat.zero_le (B^4), Nat.zero_le (B^3)]

/-- All earlier memory, including any extended frame fields before the chosen record
base, survives construction of the scheduling tables. -/
theorem TableLayout.Image.before_records {l : TableLayout} {row : ℕ → TableRow} {before mem : ℕ → ℕ}
    (image : l.Image row before mem) (ordered : l.Ordered) {a : ℕ} (ha : a < l.records) :
    mem a = before a := by
  obtain ⟨_,rec,widths,off,used⟩ := ordered
  apply image.outside <;> simp only [TableLayout.contains,TableLayout.base,TableLayout.length] <;> omega

/-- The physical processor layout in the boot frame, including the header destination
in field 25, remains available in the post-scheduler memory. -/
theorem TableLayout.Image.broadcast_of_ordered {l : TableLayout} {row : ℕ → TableRow} {before mem : ℕ → ℕ}
    (image : l.Image row before mem) (ordered : l.Ordered) {pub : Arg → ℕ} (hf : pub 0 = l.frame)
    {f : BroadcastFrame} (initial : f.At pub before) : f.At pub mem := by
  have eq (i : ℕ) (hi : i < 31) : frameField pub mem i = frameField pub before i := by
    unfold frameField
    apply image.before_records ordered
    have := ordered.frame
    omega
  simpa only [BroadcastFrame.At, eq 0 (by decide), eq 1 (by decide), eq 2 (by decide), eq 3 (by decide),
    eq 4 (by decide), eq 5 (by decide), eq 25 (by decide)] using initial

/-- A row's destinations after the scheduling allocation are disjoint from the
physical descriptor and ordinal arrays at every intervening write. -/
theorem Transmission.Range.directorySeparated_of_ordered {w : ℕ} {l : TableLayout} (ordered : l.Ordered)
    (r : Transmission.Range w) (self : Word w)
    (dest : ∀ mode, r.selected self = some (some mode) → ∀ d ∈ mode.destinations,
      l.ordinals+l.count ≤ (r.bank self d).val ∧ (r.bank self d).val+r.width.val ≤ 2^w) :
    r.directorySeparated self l := by
  obtain ⟨_,rec,widths,off,used⟩ := ordered
  intro mode sel d hd
  obtain ⟨after,room⟩ := dest mode sel d hd
  refine ⟨room,fun a ha => Or.inl ?_⟩
  rcases ha with h | h <;> simp only [TableLayout.contains,TableLayout.base,TableLayout.length] at h <;> omega

/-- Placing destinations after the ordinal table separates them from the entire schedule:
the physical frame, all cubic offsets and both orientations of the totals. -/
theorem Transmission.Range.scheduleSeparated_of_ordered {w : ℕ} {l : TableLayout}
    {row : ℕ → TableRow} {before : ℕ → ℕ} {m : Memory w}
    (image : l.Image row before (readings m)) (ordered : l.Ordered)
    (pub : Arg → Word w) (hf : (pub 0).val = l.frame) (loaded : l.frameFields before)
    (r : Transmission.Range w) (self : Word w)
    (dest : ∀ mode, r.selected self = some (some mode) → ∀ d ∈ mode.destinations,
      l.ordinals+l.count ≤ (r.bank self d).val ∧ (r.bank self d).val+r.width.val ≤ 2^w) :
    r.scheduleSeparated self pub m l.teams := by
  have field (i : ℕ) (hi : i < 31) : frameField (readings pub) (readings m) i = before (l.frame+i) := by
    change readings m ((pub 0).val+i) = before (l.frame+i)
    rw [hf]
    exact image.before_records ordered (by have := ordered.frame; omega)
  apply r.scheduleSeparated_of_above
  intro mode sel d hd
  obtain ⟨after,room⟩ := dest mode sel d hd
  refine ⟨le_trans ?_ after,room⟩
  rw [Transmission.scheduleCeiling,field 17 (by decide),field 18 (by decide),
    loaded.2.2.2.2.1,loaded.2.2.2.2.2.1]
  change max ((pub 0).val+26) (max (l.offsets+l.teams^3) (l.used+l.teams^2)) ≤ l.ordinals+l.count
  obtain ⟨frame,rec,widths,off,used⟩ := ordered
  omega

end RoutingISA

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TransmissionSiteProcessor
section


/-! # Reaching the physical RAM block from the actual signed site input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RAMTape TeamSite TeamSite.Processor TeamTapeHandoff

variable {pc reg k routines m g R r w a : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

/-- The clock allowance for parsing and building the initialization pairs from a raw site. -/
def entryBudget (w n e size : ℕ) : ℕ :=
  46*n+19+(3*(w+1)+9*Nat.clog 2 (n+1)+7*(2^e)+4) +
    (10*(w+1)+20*(2^e)+13+TeamTapeInputEmit.budget (w+1) size)

omit [Fintype Q] in
set_option maxRecDepth 3000 in
/-- The fixed processor starts on the tape carrying the supplied physical interpreter.
At its first RAM block instruction, both the endpoint and its assigned sorter see their
correct inputs, including the true initial record buffer and unmodified handoffs. -/
theorem sitePreludeWith (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc reg k routines)
    (lib : Fin routines → Macro Q Γ m g) (S : SiteData R r reg k w a) (d link n e : ℕ) (fit : fitsWith physical reg k r w a R link n e) (hw : 0 < w)
    (hH : 2^e ≤ n) (u : Fin (R+1)) (j : Fin r) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (int : Wires.Edge r reg w e (w+1) → Bool)
    (ibase hbase starbase : ℕ) :
    let G := wiringWith physical P S d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    let data := F.row j
    let stride := entryStride physical (w+1) n (prefixCapacity r k reg w n+1+a) R link
    let base := j.val*stride
    let raw := List.ofFn (G.word pin ext int u j)
    let incoming := ingress (S.start P u) int j
    2*(base+data.length) ≤ 2^(w+1) → 2*data.length ≤ 4*(2^e) →
    ∃ t bank, t ≤ preludeTime (entryBudget w n e data.length) reg k w (last j) ∧
      StackRuns (Processor.code P lib) t Processor.start (StackCompiler.labeledInput Layout.input raw)
        (beginBlock (last j)) bank ∧
      bank ∘ endpoint ∘ Endpoint.startup = TeamLocalClock.Startup.input
        (S.publicWords u) S.block S.limit S.burst incoming ∧
      Work.Ready (by omega : 2 ≤ w+1) (2^e) (TeamTapeInputEmit.records (w+1) base data)
        (bank ∘ Layout.site) ∧
      RouteReady n (Wires.edgeEquiv int).2 (Wires.primary j) (Wires.secondary j) bank ∧
      bank .outgoing = egress int j ∧ bank .payload = [] ∧ bank .tmp = [] := by
  intro G F data stride base raw incoming room cap
  obtain ⟨ticks,out,clock,init,ready,incident,addr,peek,bits,high,scratch,bucket⟩ :=
    entryReadyWith physical P S d link n e fit hw hH u j pin ext int ibase hbase starbase room cap
  let pad := List.replicate (n-(stride+Wires.innerWidth r reg w e (w+1))) false
  let rest := (F.exterior j).flatten ++ F.pins j ++ ownerStream int j ++ pad
  let metadataRest := metadataTail (S.publicWords u) S.block S.limit S.burst (S.start P u) j e n
    (S.advice u j) (S.free u j) ++ rest
  have width : (out (.inr .start)).length = w+1 := by rw [addr,length_wordBits]
  have pubData : out (.inl (.peek .input)) =
      TeamPublicWords.bytes (Layout.parameters (S.publicWords u) S.block S.limit S.burst) ++
        roleBytes (first j) (last j) incoming metadataRest := by
    rw [peek]
    simpa only [rest,metadataRest,incoming,List.append_assoc] using
      payload_roles (S.publicWords u) S.block S.limit S.burst (S.start P u) j e n
        (S.advice u j) (S.free u j) int rest
  have linkData := incident.trans (ownerStream_roles (S.start P u) int j)
  let outgoing := egress int j
  let marks := List.replicate (Layout.frameSize reg w) true
  let bank := Bank.loaded (r := reg) (d := m*g) out (S.publicWords u) S.block S.limit S.burst
    metadataRest (sortTail int j) marks incoming (if last j then [] else outgoing)
  have prefixRun := prelude_run P lib raw out init (S.publicWords u) S.block S.limit S.burst (first j) (last j)
    incoming outgoing metadataRest (sortTail int j) width pubData linkData
      (ingress_size ..) (egress_size int j)
  refine ⟨preludeTime ticks reg k w (last j),bank,?_,prefixRun,Bank.startup_view ..,?_,?_,?_,rfl,rfl⟩
  · change ticks ≤ entryBudget w n e data.length at clock
    unfold preludeTime
    omega
  · apply Bank.workReady
    exact ready
  · apply Bank.routeReady
    · unfold metadataRest metadataTail
      simp only [List.append_assoc]
      exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
    · exact width
    · rw [bucket,List.length_replicate]
    · exact bits
    · exact high
    · exact scratch
  · change (if last j then [] else outgoing) = egress int j
    cases h : last j with
    | false => rfl
    | true => exact (egress_at_last int j h).symm

set_option maxRecDepth 3000 in
/-- The actual fixed signed machine starts with its unmodified contraction tape alone.
At its first RAM block instruction, both the endpoint and its assigned sorter see their
correct inputs, including the true initial record buffer and unmodified handoffs. -/
theorem sitePrelude (d link n e : ℕ) (fit : Fits P lib r w a R link n e) (hw : 0 < w)
    (hH : 2^e ≤ n) (u : Fin (R+1)) (j : Fin r) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (int : Wires.Edge r reg w e (w+1) → Bool)
    (ibase hbase starbase : ℕ) :
    let G := wiring P lib S d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    let data := F.row j
    let stride := entryStride (Processor.machine P lib) (w+1) n (prefixCapacity r k reg w n+1+a) R link
    let base := j.val*stride
    let raw := List.ofFn (G.word pin ext int u j)
    let incoming := ingress (S.start P u) int j
    2*(base+data.length) ≤ 2^(w+1) → 2*data.length ≤ 4*(2^e) →
    ∃ t bank, t ≤ preludeTime (entryBudget w n e data.length) reg k w (last j) ∧
      StackRuns (Processor.code P lib) t Processor.start (StackCompiler.labeledInput Layout.input raw)
        (beginBlock (last j)) bank ∧
      bank ∘ endpoint ∘ Endpoint.startup = TeamLocalClock.Startup.input
        (S.publicWords u) S.block S.limit S.burst incoming ∧
      Work.Ready (by omega : 2 ≤ w+1) (2^e) (TeamTapeInputEmit.records (w+1) base data)
        (bank ∘ Layout.site) ∧
      RouteReady n (Wires.edgeEquiv int).2 (Wires.primary j) (Wires.secondary j) bank ∧
      bank .outgoing = egress int j ∧ bank .payload = [] ∧ bank .tmp = [] :=
  sitePreludeWith (Processor.machine P lib) P lib S d link n e fit hw hH u j pin ext int ibase hbase starbase

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TransmissionJointLiteral
section


/-! # Joint placement of self-reading program, wide advice and private site descriptions

The processor's existing startup parser fixes every bit through the distributed advice
position. The remaining space up to the reserved half-tail carries two public stripes.
The half-tail contains only the concatenated original private site descriptions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM UniversalMachine TeamTapeHandoff RoutingISA RoutingISA.Pins
open Packing.Directory

variable {pc reg k routines m g R r w a d : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)

/-- The start of the free part of a complete processor literal, immediately following
the single fixed advice bit. -/
noncomputable def freeStart (r w n : ℕ) := adviceOffset P lib r w n+1

/-- The fixed processor's prefix (including its code) consumes this many physical
positions before the free bits are assigned. -/
theorem freeStart_eq (n : ℕ) :
    freeStart P lib r w n =
      entryLiteral (TeamSite.Processor.machine P lib) (w+1) n (prefixCapacity r k reg w n+1) := by
  simp only [freeStart,adviceOffset,entryLiteral,Nat.add_assoc]

variable (S : SiteData R r reg k w a)

/-- The complete physical row presents exactly the fixed startup fields followed by
all free bits. The split uses the machine's program encoding and actual parser widths. -/
theorem literal_split (link n e : ℕ) (fit : Fits P lib r w a R link n e) (u : Fin (R+1)) (j : Fin r)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ) :
    let G := wiring P lib S d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    ∃ pref : List Bool, pref.length = freeStart P lib r w n ∧ F.literal j = pref ++ List.ofFn (S.free u j) := by
  intro G F
  let pr := TeamSite.Processor.machine P lib
  let stride := entryStride pr (w+1) n (prefixCapacity r k reg w n+1+a) R link
  let interior := Wires.innerWidth r reg w e (w+1)
  let control := sitePrefix (S.publicWords u) S.block S.limit S.burst (S.start P u) j e n
  let first := programPrefix pr ++ TeamTapeInput.parameters (TeamTapeInput.digits n stride)
    (TeamTapeInput.digits n interior) ++ TeamTapeInput.Entry.setupBits (w+1) n (j.val*stride) (2^e)
  let cap := prefixCapacity r k reg w n
  refine ⟨first ++ control ++ List.replicate (cap-control.length) false ++ [S.advice u j], ?_, ?_⟩
  · have hc : control.length ≤ cap := sitePrefix_length_le ..
    simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil,first,
      TeamTapeInput.length_parameters,length_setupBits,freeStart,adviceOffset]
    dsimp only [cap,pr] at *
    unfold cutWidth
    omega
  · change programPrefix pr ++ List.ofFn (cutTail n stride interior
      (entryTail (w+1) n (j.val*stride) (2^e) (S.siteBits P n e u j))) = _
    rw [ofFn_cutTail,ofFn_entryTail,SiteData.siteBits,ofFn_payloadBits]
    simp only [first,control,cap,payload,List.append_assoc]

/-- An absolute offset within the free suffix is read back from exactly that bit
of the source function in the processor's wired literal. -/
theorem literal_free_get (link n e : ℕ) (fit : Fits P lib r w a R link n e)
    (u : Fin (R+1)) (j : Fin r) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (ibase hbase starbase : ℕ) (z : Fin a) :
    let F := (wiring P lib S d link n e fit).processorFields u pin ext ibase hbase starbase
    (F.literal j)[freeStart P lib r w n+z.val]? = some (S.free u j z) := by
  intro F
  obtain ⟨pref,hl,eq⟩ := literal_split P lib S link n e fit u j pin ext ibase hbase starbase
  calc
    _ = (pref ++ List.ofFn (S.free u j))[freeStart P lib r w n+z.val]? :=
      congrArg (fun xs : List Bool => xs[freeStart P lib r w n+z.val]?) eq
    _ = _ := by
      rw [← hl, List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
      simp

/-- Optional boot stripe before the shared geometry stripe. Its entries and the geometry
payload are serialized in row-major processor order. Each stripe is zero-padded. -/
def jointHead (boot geom : GeometryAdvice.Stripe) (bootBits geomBits : List Bool)
    (proc addr : ℕ) : Bool :=
  let piece (s : GeometryAdvice.Stripe) (xs : List Bool) :=
    if s.offset ≤ addr ∧ addr < s.offset+s.width then xs[proc*s.width+(addr-s.offset)]?.getD false
    else false
  if addr < geom.offset then piece boot bootBits else piece geom geomBits

/-- Pin the two advice stripes, H*, and every original site description at once.
The supplied site control data fixes only the native startup arguments and registers.
The free and distributed advice bits of the result are determined by the packets. -/
def SiteData.joint (S : SiteData R r reg k w a) (D : Packing.Directory.Layout)
    (start : ℕ) (pack : Fin (R+1) → ReferencePacket w d) (boot geom : GeometryAdvice.Stripe)
    (bootBits geomBits : Fin (R+1) → List Bool) (strings : Fin D.entries → Fin D.description → Bool) :
    SiteData R r reg k w a :=
  { S.withPacket pack with
    free := fun u p z =>
      D.literalBit (fun _ => jointHead boot geom (bootBits u) (geomBits u)) strings u.val p.val (start+z.val) }

/-- Reads in the reserved tail do not depend on the head's public packet. -/
theorem literalBit_tail (D : Packing.Directory.Layout) (head other : ℕ → ℕ → ℕ → Bool)
    (strings : Fin D.entries → Fin D.description → Bool) (team proc addr : ℕ)
    (h : D.literal-D.literal/2 ≤ addr) :
    D.literalBit head strings team proc addr = D.literalBit other strings team proc addr := by
  simp only [Layout.literalBit,ite_eq_right (not_lt_of_ge h)]

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TransmissionJointReads
section


/-! # Reads from the jointly installed physical processor input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins
open Packing.Directory

/-- The free suffix contains both public stripes and the private half-tail, in order. -/
structure JointRoom (D : Packing.Directory.Layout) (start a : ℕ) (boot geom : GeometryAdvice.Stripe) : Prop where
  /-- The actual padded literal has the directory width. -/
  literal : start+a = D.literal
  /-- Boot fields follow the parsed literal and its single distributed advice bit. -/
  bootStart : start ≤ boot.offset
  /-- The wider startup copy precedes the shared geometry description. -/
  bootEnd : boot.offset+boot.width ≤ geom.offset
  /-- All geometry bits precede the private half-tail. -/
  geomEnd : geom.offset+geom.width ≤ D.literal-D.literal/2

/-- The jointly assigned free bit in an arbitrary real processor-input layout.
Its hypotheses say how the chosen literal was constructed. They apply to both signed
and field-valued processor instruction tables. -/
structure JointImage (D : Packing.Directory.Layout) (start a : ℕ) (boot geom : GeometryAdvice.Stripe)
    (bootBits geomBits : List Bool) (strings : Fin D.entries → Fin D.description → Bool)
    (team : ℕ) {L : Pins.Layout} (F : Pins.ProcessorFields L) : Prop where
  /-- The ordered, disjoint physical regions. -/
  room : JointRoom D start a boot geom
  /-- All slots in the free suffix contain their constructed value. -/
  free (j : Fin L.processors) {addr : ℕ} (lo : start ≤ addr) (hi : addr < D.literal) :
    (F.literal j)[addr]? = some (D.literalBit (fun _ => jointHead boot geom bootBits geomBits)
      strings team j.val addr)

section Image
variable {D : Packing.Directory.Layout} {start a w team : ℕ} {boot geom : GeometryAdvice.Stripe}
    {bootBits geomBits : List Bool} {strings : Fin D.entries → Fin D.description → Bool}
    {L : Pins.Layout} {F : Pins.ProcessorFields L}

/-- The installed literal contains the serialized bit of either stripe at the true
processor index and remainder. This proof covers both copies using their actual
position relative to the two neighboring regions. -/
theorem JointImage.stripe_get (im : JointImage D start a boot geom bootBits geomBits strings team F) (first : Bool)
    (target : GeometryAdvice.Stripe) (xs : List Bool)
    (pick : if first then target = boot ∧ xs = bootBits else target = geom ∧ xs = geomBits)
    (pos : 0 < target.width) (cap : xs.length ≤ L.processors*target.width) (i : Fin xs.length) :
    let p : Fin L.processors := ⟨i.val/target.width,(Nat.div_lt_iff_lt_mul pos).mpr (i.isLt.trans_le cap)⟩
    (F.literal p)[target.offset+i.val%target.width]? = some xs[i.val] := by
  intro p
  have hr := Nat.mod_lt i.val pos
  have idx : p.val*target.width+(target.offset+i.val%target.width-target.offset) = i.val := by
    dsimp only [p]
    rw [Nat.add_sub_cancel_left,Nat.mul_comm,Nat.div_add_mod]
  have inSlot := (show target.offset ≤ target.offset+i.val%target.width ∧
    target.offset+i.val%target.width < target.offset+target.width from ⟨by omega,by omega⟩)
  have bs := im.room.bootStart
  have be := im.room.bootEnd
  have ge := im.room.geomEnd
  have ranges : start ≤ target.offset ∧ target.offset+target.width ≤ D.literal-D.literal/2 := by
    cases first <;> simp only [Bool.false_eq_true,ite_false,ite_true] at pick <;> rw [pick.1] <;> omega
  have inHead : target.offset+i.val%target.width < D.literal-D.literal/2 := by omega
  rw [im.free p
    (by omega) (by omega), D.literalBit_head _ _ _ _ _ inHead]
  cases first with
  | false =>
    change target = geom ∧ xs = geomBits at pick
    obtain ⟨rfl,rfl⟩ := pick
    simp only [jointHead,ite_eq_right (by omega : ¬target.offset+i.val%target.width < target.offset),
      ite_eq_left inSlot,idx,List.getElem?_eq_getElem i.isLt,Option.getD_some]
  | true =>
    change target = boot ∧ xs = bootBits at pick
    obtain ⟨rfl,rfl⟩ := pick
    simp only [jointHead,ite_eq_left (by omega : target.offset+i.val%target.width < geom.offset),
      ite_eq_left inSlot,idx,List.getElem?_eq_getElem i.isLt,Option.getD_some]

/-- The bytecode's striped-source address returns the requested actual bit, before any
writes to scratch. This uses the physically wired processor inputs. -/
theorem JointImage.stripe_read (im : JointImage D start a boot geom bootBits geomBits strings team F) (first : Bool)
    (target : GeometryAdvice.Stripe) (xs : List Bool)
    (pick : if first then target = boot ∧ xs = bootBits else target = geom ∧ xs = geomBits)
    (pos : 0 < target.width) (cap : xs.length ≤ L.processors*target.width) (i : Fin xs.length)
    (mem : Memory w) (input : F.ContainsInput mem) :
    mem (target.src L.stride i.val) = DiagonalResidueRAM.word w xs[i.val].toNat := by
  let p : Fin L.processors := ⟨i.val/target.width,(Nat.div_lt_iff_lt_mul pos).mpr (i.isLt.trans_le cap)⟩
  have bit := im.stripe_get first target xs pick pos cap i
  have existsBit : (F.literal p)[target.offset+i.val%target.width]? = some xs[i.val] := bit
  have hj : target.offset+i.val%target.width < L.literal := by
    rw [← F.literal_length p]
    exact List.getElem?_eq_some_iff.mp existsBit |>.choose
  have read := input.literal p ⟨_,hj⟩
  rw [GeometryAdvice.Stripe.src,Nat.add_assoc]
  exact read.trans (by simp only [TeamTapeInputEmit.headerWord,existsBit,Option.getD_some]; rfl)

end Image

variable {pc reg k routines m g R r w a d link n e : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a) (D : Packing.Directory.Layout) (pack : Fin (R+1) → ReferencePacket w d)
variable (boot geom : GeometryAdvice.Stripe) (bootBits geomBits : Fin (R+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)
variable (fit : Fits P lib r w a R link n e)
variable (u : Fin (R+1)) (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ib hb sb : ℕ)

local notation "start" => freeStart P lib r w n
local notation "sites" => S.joint D start pack boot geom bootBits geomBits strings
local notation "fields" => Wiring.processorFields (wiring P lib sites d link n e fit) u pin ext ib hb sb
local notation "region" => fun _ : ℕ => jointHead boot geom (bootBits u) (geomBits u)

/-- Every free physical word has the canonical bit, including the final zero-padded
processor in a stripe and the private half-tail. -/
theorem joint_free_at (room : JointRoom D start a boot geom) (j : Fin r) {addr : ℕ}
    (lo : start ≤ addr) (hi : addr < D.literal) :
    ((fields).literal j)[addr]? = some (D.literalBit region strings u.val j.val addr) := by
  have len := room.literal
  let z : Fin a := ⟨addr-start, by omega⟩
  have off : start+z.val = addr := by dsimp only [z]; omega
  have bit := literal_free_get P lib sites link n e fit u j pin ext ib hb sb z
  change ((fields).literal j)[start+z.val]? = some (D.literalBit region strings u.val j.val (start+z.val)) at bit
  rwa [off] at bit

/-- The actual installed signed processor has the joint image. -/
theorem signed_joint_image (room : JointRoom D start a boot geom) :
    JointImage D start a boot geom (bootBits u) (geomBits u) strings u.val (fields) :=
  ⟨room, fun j _ lo hi => joint_free_at P lib S D pack boot geom bootBits geomBits strings fit u pin ext ib hb sb room j lo hi⟩

/-- The installed literal contains the serialized bit of either stripe at the true
processor index and remainder. This proof covers both copies using their actual
position relative to the two neighboring regions. -/
theorem joint_stripe_get (room : JointRoom D start a boot geom) (first : Bool)
    (target : GeometryAdvice.Stripe) (xs : List Bool)
    (pick : if first then target = boot ∧ xs = bootBits u else target = geom ∧ xs = geomBits u)
    (pos : 0 < target.width) (cap : xs.length ≤ r*target.width) (i : Fin xs.length) :
    let p : Fin r := ⟨i.val/target.width,(Nat.div_lt_iff_lt_mul pos).mpr (i.isLt.trans_le cap)⟩
    ((fields).literal p)[target.offset+i.val%target.width]? = some xs[i.val] :=
  (signed_joint_image P lib S D pack boot geom bootBits geomBits strings fit u pin ext ib hb sb room).stripe_get
    first target xs pick pos cap i

/-- The bytecode's striped-source address returns the requested actual bit, before any
writes to scratch. This uses the physically wired processor inputs. -/
theorem joint_stripe_read (room : JointRoom D start a boot geom) (first : Bool)
    (target : GeometryAdvice.Stripe) (xs : List Bool)
    (pick : if first then target = boot ∧ xs = bootBits u else target = geom ∧ xs = geomBits u)
    (pos : 0 < target.width) (cap : xs.length ≤ r*target.width) (i : Fin xs.length)
    (mem : Memory w) (input : (fields).ContainsInput mem) :
    let L := (wiring P lib sites d link n e fit).pinLayout u ib hb sb
    mem (target.src L.stride i.val) = DiagonalResidueRAM.word w xs[i.val].toNat :=
  (signed_joint_image P lib S D pack boot geom bootBits geomBits strings fit u pin ext ib hb sb room).stripe_read
    first target xs pick pos cap i mem input

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TransmissionJointPrivate
section


/-! # The private site strings read back from the same physical processor literals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM RoutingISA RoutingISA.Pins

/-- The programmed literal's actual bit at the given team, processor and offset.
This includes the common code, control parameters and every distributed advice bit. -/
def Wiring.literalHead {R r t d link inner n : ℕ} {E : Type} (G : Wiring R r t d link inner n E)
    (u j i : ℕ) : Bool :=
  if h : u < R+1 ∧ j < r then (G.program ++ List.ofFn (G.literal ⟨u,h.1⟩ ⟨j,h.2⟩))[i]?.getD false
  else false

theorem literalRow_eq {R r t d link inner n : ℕ} {E : Type}
    (G : Wiring R r t d link inner n E) (D : Packing.Directory.Layout)
    (u : Fin (R+1)) (j : Fin r) (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ib hb sb : ℕ)
    (strings : Fin D.entries → Fin D.description → Bool) (F := G.processorFields u pin ext ib hb sb)
    (hf : F = G.processorFields u pin ext ib hb sb := by rfl) (len : (F.literal j).length = D.literal)
    (tail : ∀ i : Fin D.literal, D.literal-D.literal/2 ≤ i.val →
      (F.literal j)[i.val]? = some (D.literalBit G.literalHead strings u j i)) :
    F.literal j = List.ofFn (fun i : Fin D.literal => D.literalBit G.literalHead strings u j i) := by
  subst F
  let row := (G.processorFields u pin ext ib hb sb).literal j
  apply List.ext_getElem
  · exact len.trans List.length_ofFn.symm
  · intro i hi hj
    have inside : i < D.literal := len ▸ hi
    simp only [List.getElem_ofFn]
    by_cases head : i < D.literal-D.literal/2
    · rw [D.literalBit_head _ _ _ _ _ head]
      simp only [Wiring.literalHead,dite_eq_left (And.intro u.isLt j.isLt)]
      change row[i] = row[i]?.getD false
      rw [List.getElem?_eq_getElem hi,Option.getD_some]
    · have h := tail ⟨i,inside⟩ (Nat.le_of_not_gt head)
      simpa only [List.getElem?_eq_getElem hi,Option.some_inj] using h

namespace ProcessorSlots

variable {pc reg k routines m g R r w a d link n e : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a) (D : Packing.Directory.Layout) (pack : Fin (R+1) → ReferencePacket w d)
variable (boot geom : GeometryAdvice.Stripe) (bootBits geomBits : Fin (R+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)
variable (fit : Fits P lib r w a R link n e)
variable (pin : Fin d → Bool) (ext : Exterior R r link → Bool)

local notation "start" => freeStart P lib r w n
local notation "sites" => S.joint D start pack boot geom bootBits geomBits strings
local notation "wired" => wiring P lib sites d link n e fit

/-- Every word of the full self-reading literal coincides with the input expected by
the private-data directory. The head is the actual programmed literal, and every
reserved suffix bit is constructed from the original network's private descriptions. -/
theorem joint_literal_row (room : JointRoom D start a boot geom) (u : Fin (R+1)) (j : Fin r)
    (ib hb sb : ℕ) :
    ((wired).processorFields u pin ext ib hb sb).literal j =
      List.ofFn (fun i : Fin D.literal => D.literalBit (wired).literalHead strings u j i) := by
  let F := (wired).processorFields u pin ext ib hb sb
  obtain ⟨pref,len,eq⟩ := literal_split P lib sites link n e fit u j pin ext ib hb sb
  have lf : (F.literal j).length = D.literal := by
    change (((wired).processorFields u pin ext ib hb sb).literal j).length = _
    rw [eq,List.length_append,List.length_ofFn,len,room.literal]
  apply literalRow_eq (wired) D u j pin ext ib hb sb strings F rfl lf
  intro i before
  have hstart := room.bootStart
  have hboot := room.bootEnd
  have hgeo := room.geomEnd
  exact (joint_free_at P lib S D pack boot geom bootBits geomBits strings fit u pin ext ib hb sb
    room j (by omega : start ≤ i.val) i.isLt).trans
      (congrArg some (literalBit_tail D _ _ _ _ _ _ before))

/-- Original site bits occupy genuine populated delivery records on real source teams,
and are read verbatim after the substituted index has been prepared. The literals
are constructed jointly with the same two advice stripes and distributed H*. -/
theorem joint_private_source (room : JointRoom D start a boot geom) (teams : D.teams = R+1)
    (procs : D.processors = r) (pos : 0 < r) (tail : 0 < D.literal/2)
    (short : D.description ≤ D.literal/2) (capacity : D.entries*D.description ≤ D.teams*D.processors*(D.literal/2))
    (pp lp : ℕ → ℕ × ℕ) (entry : Fin D.entries) (b : Fin D.description)
    (ib hb sb : Fin (R+1) → ℕ) (guess : Fin (R+1) → ℕ → Bool) (mem : Fin (R+1) → Memory w)
    (loaded : ∀ u, ((wired).processorFields u pin ext (ib u) (hb u) (sb u)).ContainsInput (mem u))
    (scratch : ∀ u, let L := (wired).pinLayout u (ib u) (hb u) (sb u)
      L.processors*L.stride ≤ L.ibase ∧ L.processors*L.stride ≤ L.hbase) :
    ∃ row ∈ D.directory pp lp, ∃ j < row.width, ∃ u : Fin (R+1),
      row.team = u.val ∧ row.cell = (pp entry).1 ∧ row.slot+j = (pp entry).2+b.val ∧
        let L := (wired).pinLayout u (ib u) (hb u) (sb u)
        preparedMemory L (guess u) (mem u) L.count (row.sourceBase L+j) = Fin.ofNat _ (strings entry b).toNat := by
  obtain ⟨row,hm,j,hj,field,hu,hp,ho,hcell,hslot,hbit⟩ := D.private_literal_row pp lp (wired).literalHead strings entry b
    (procs ▸ pos) tail short capacity
  let u : Fin (R+1) := ⟨row.team, teams ▸ hu⟩
  let L := (wired).pinLayout u (ib u) (hb u) (sb u)
  let F := (wired).processorFields u pin ext (ib u) (hb u) (sb u)
  let q : Fin r := ⟨row.processor, procs ▸ hp⟩
  refine ⟨row,hm,j,hj,u,rfl,hcell,hslot,?_⟩
  have programmed := joint_literal_row P lib S D pack boot geom bootBits geomBits strings fit pin ext room u q
    (ib u) (hb u) (sb u)
  change F.literal q = _ at programmed
  have length : L.literal = D.literal := (F.literal_length q).symm.trans
    ((congrArg List.length programmed).trans List.length_ofFn)
  have read := row.literal_source L F (guess u) (mem u) (loaded u) j field q.isLt (length ▸ ho)
    (scratch u).1 (scratch u).2
  change preparedMemory L (guess u) (mem u) L.count (row.sourceBase L+j) = _
  rw [read]
  change TeamTapeInputEmit.headerWord w (F.literal q) (row.offset+j) = _
  rw [programmed]
  simp [TeamTapeInputEmit.headerWord, ho, u, q, hbit]

end ProcessorSlots
end TeamContraction

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0294x7
section


-- SOURCE OAI.Computability.BorderVNP.TransmissionJointInstall
section
/-! # Compatibility of the joint physical input with each native striped reader -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open RoutingISA RoutingISA.Pins

variable {D : Packing.Directory.Layout} {start a team : ℕ} {boot geom : GeometryAdvice.Stripe}
    {bootBits geomBits : List Bool} {strings : Fin D.entries → Fin D.description → Bool}
    {L : Pins.Layout} {F : Pins.ProcessorFields L}

/-- Installing the requested serialized public payload over the jointly constructed
processor fields recovers exactly the existing physical fields, including the other
stripe, the common program prefix and all private tail words. -/
theorem JointImage.stripe_install_eq (im : JointImage D start a boot geom bootBits geomBits strings team F)
    (first : Bool) (target : GeometryAdvice.Stripe) (xs : List Bool)
    (pick : if first then target = boot ∧ xs = bootBits else target = geom ∧ xs = geomBits)
    (pos : 0 < target.width) (cap : xs.length ≤ L.processors*target.width) :
    target.install F xs = F := by
  have keep (p : Fin L.processors) : target.literal xs p.val (F.literal p) = F.literal p := by
    apply List.ext_getElem
    · exact target.literal_length ..
    · intro j _ hj
      simp only [GeometryAdvice.Stripe.literal,List.getElem_ofFn]
      split
      next hit =>
        let t := j-target.offset
        have ht : t < target.width := by dsimp only [t]; omega
        let i : Fin xs.length := ⟨p.val*target.width+t, hit.2.2⟩
        have hp : i.val/target.width = p.val := by
          simp only [i,Nat.mul_comm p.val target.width,Nat.mul_add_div pos,Nat.div_eq_of_lt ht,Nat.add_zero]
        have hj' : target.offset+i.val%target.width = j := by
          dsimp only [i]
          rw [Nat.mul_comm p.val target.width,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt ht]
          dsimp only [t]; omega
        let p' : Fin L.processors := ⟨i.val/target.width,(Nat.div_lt_iff_lt_mul pos).mpr (i.isLt.trans_le cap)⟩
        have eq : p' = p := Fin.ext hp
        have read := im.stripe_get first target xs pick pos cap i
        change (F.literal p')[target.offset+i.val%target.width]? = some xs[i.val] at read
        rw [eq,hj',List.getElem?_eq_getElem hj,Option.some_inj] at read
        exact read.symm
      next => rfl
  cases F
  unfold GeometryAdvice.Stripe.install
  congr 1
  exact funext keep

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionSenderWords
section
/-! # Multiplicity and runtime after scheduling the transmission directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- The finite words indexed by the actual locally shared slots that pass every
remote source/link comparison. Intermediate memories are obtained by the canonical
decoder; the predicate contains no machine-run or permittedness hypotheses. -/
def SenderWords (rows : ℕ → Range w) (pub : Arg → Word w) (m : Memory w) :=
  let team := directoryFrame pub m 0
  let count := (directoryFrame pub m 13).val
  {b : Fin (choiceOffset rows team count) → Bool // ∀ i < count,
    (rows i).senderMatches team pub (tableMemory rows team pub m (decodeChoices rows team (List.ofFn b)) i)}

/-- The checked scheduler and destination allocations reduce the finite assignment
domain to the explicit physical sender comparisons. Each passing word has exactly
one history, realizes its decoded memory fold with positive signs, and pays only for
incident bits in addition to the public directory scan. -/
theorem scheduled_sender_equiv {f : BroadcastFrame} {width : Fin f.teams → Fin f.teams → ℕ}
    (rows : ℕ → Range w) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (a : Schedule f width pub m)
    (spans : ∀ i < (directoryFrame pub m 13).val, ScheduledRange f width (rows i))
    (kind : ∀ i < (directoryFrame pub m 13).val, (rows i).kind = 0 ∨ (rows i).kind = 1)
    (sep : ∀ i < (directoryFrame pub m 13).val,
      (rows i).scheduleSeparated (directoryFrame pub m 0) pub m f.teams)
    (sourceFit : ∀ i < (directoryFrame pub m 13).val,
      (rows i).selected (directoryFrame pub m 0) = some (some .sendData) →
        (rows i).source.val+(rows i).width.val ≤ 2^w)
    (table : ∀ bits : ℕ → ℕ → Bool, ∀ i < (directoryFrame pub m 13).val,
      rangeAt (tableMemory rows (directoryFrame pub m 0) pub m bits i)
        (cursorAt (directoryFrame pub m 12) 7 i) (cursorAt (directoryFrame pub m 20) 1 i) = rows i) :
    let team := directoryFrame pub m 0
    let count := (directoryFrame pub m 13).val
    ∃ E : SenderWords rows pub m ≃ TableReturn pub macros s m, ∀ b,
      (E b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b.val ∧
      (E b).val.2.2 = tableMemory rows team pub m (decodeChoices rows team (List.ofFn b.val)) count ∧
      traceCost (E b).val.1 ≤ 256*(1+count+∑ i ∈ Finset.range count, (rows i).incident team) ∧
      ∀ e ∈ (E b).val.1, e.sign = .plus := by
  let team := directoryFrame pub m 0
  let count := (directoryFrame pub m 13).val
  have ht : team.val = f.team := by simpa [team,directoryFrame,frameField,readings] using a.frame.1
  have hs := allTableArithmetic rows team a ht count spans sep
  have ok (b : SenderWords rows pub m) :
      ∀ i < count, (rows i).allowed team pub (tableMemory rows team pub m
        (decodeChoices rows team (List.ofFn b.val)) i) (decodeChoices rows team (List.ofFn b.val) i) :=
    fun i hi => (table_allowed_iff_senderMatches rows team a ht count spans kind sep sourceFit _ hi).mpr (b.property i hi)
  let H (b : Fin (choiceOffset rows team count) → Bool) := List.ofFn b
  have round (b : Fin (choiceOffset rows team count) → Bool) :
      tableChoiceBits rows team (decodeChoices rows team (H b)) count = H b :=
    tableChoiceBits_decodeChoices rows team (H b) List.length_ofFn
  let equiv : SenderWords rows pub m ≃ PermittedWords rows pub m := Equiv.subtypeEquivRight fun b => by
    constructor
    · intro matchBits
      exact ⟨decodeChoices rows team (H b), ok ⟨b,matchBits⟩, round b⟩
    · rintro ⟨bits,permit,stream⟩ i hi
      apply (table_allowed_iff_senderMatches rows team a ht count spans kind sep sourceFit _ hi).mp
      rw [← stream]
      exact (decodeChoices_allowed rows team pub m bits count i hi).mpr (permit i hi)
  obtain ⟨E, guesses⟩ := table_return_equiv rows pub macros m s table hs
  refine ⟨equiv.trans E, fun b => ?_⟩
  have stream := guesses (equiv b)
  change (E (equiv b)).val.1.flatMap TeamRAM.Event.choices = List.ofFn b.val at stream
  obtain ⟨mem,cost,signs⟩ := table_return_effects rows pub macros m s
    (decodeChoices rows team (H b.val)) (table _) (ok b) (E (equiv b)) (stream.trans (round b.val).symm)
  exact ⟨stream,mem,cost.trans (directory_tick_bound ..),signs⟩

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionImageReturns
section
/-! # Physical transmission histories for the actual scheduler image -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

/-- On the physical table constructed by the scheduler, returns of the complete
transmission program are in bijection with the locally guessed slot words whose
remote sends match the true source and link words. The scheduler image supplies
the directory reads and every endpoint address calculation. -/
theorem image_sender_equiv {w : ℕ} {l : TableLayout} {row : ℕ → TableRow}
    {before : ℕ → ℕ} {m : Memory w} (image : l.Image row before (readings m))
    (al : l.Allocated w) (rowsFit : l.RowsFit w row) (initial : l.recordsMatch row before)
    (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w)
    (hf : (pub 0).val = l.frame) (loaded : l.frameFields before)
    (f : BroadcastFrame) (frame : f.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (teams : f.teams = l.teams)
    (capacity : ∀ u v, f.header + Routing.legLoad al.teamCount (l.widthMatrix row) u v +
      Routing.legLoad al.teamCount (l.widthMatrix row) v u ≤ f.capacity)
    (directory : ∀ i < l.count,
      (tableRange l m i).directorySeparated (directoryFrame pub m 0) l)
    (sep : ∀ i < l.count,
      (tableRange l m i).scheduleSeparated (directoryFrame pub m 0) pub m f.teams)
    (sourceFit : ∀ i < l.count,
      (tableRange l m i).selected (directoryFrame pub m 0) = some (some .sendData) →
        (tableRange l m i).source.val+(tableRange l m i).width.val ≤ 2^w) :
    let team := directoryFrame pub m 0
    let rows := tableRange l m
    ∃ E : SenderWords rows pub m ≃ TableReturn pub macros s m, ∀ b,
      (E b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b.val ∧
      (E b).val.2.2 = tableMemory rows team pub m (decodeChoices rows team (List.ofFn b.val)) l.count ∧
      traceCost (E b).val.1 ≤ 256*(1+l.count+∑ i ∈ Finset.range l.count, (rows i).incident team) ∧
      ∀ e ∈ (E b).val.1, e.sign = .plus := by
  let rows := tableRange l m
  have count := image_count image al pub hf loaded
  have inside {i : ℕ} (hi : i < (directoryFrame pub m 13).val) : i < l.count := count ▸ hi
  have a := Schedule.of_table image al pub hf loaded f frame fit teams capacity
  have h := scheduled_sender_equiv rows pub macros m s a
    (fun _ hi => ScheduledRange.of_table image al rowsFit initial f teams (inside hi))
    (fun _ hi => tableRange_valid_kind image al rowsFit initial (inside hi))
    (fun i hi => sep i (inside hi)) (fun i hi => sourceFit i (inside hi))
    (image_directory image al pub hf loaded directory)
  simpa only [count] using h

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionSenderCount
section
/-! # Counting histories when the physical sender words are read-only -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM
open scoped Classical

variable {w : ℕ}

/-- A protected origin and exterior region make the acceptance of the sender comparisons
independent of the locally guessed slots. Hence either all fixed-width words return,
one history per word, or the physical source/link comparison rejects them all. -/
theorem senderWords_card {f : BroadcastFrame} (rows : ℕ → Range w) (pub : Arg → Word w)
    (m : Memory w) (frame : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (sep : ∀ i < (directoryFrame pub m 13).val, (rows i).scheduleSeparated (directoryFrame pub m 0) pub m f.teams)
    (peer : ∀ i < (directoryFrame pub m 13).val, (rows i).teamB.val < f.teams)
    (protectedReads : ∀ k < (directoryFrame pub m 13).val,
      (rows k).selected (directoryFrame pub m 0) = some (some .sendData) → ∀ j < (rows k).width.val,
        ∀ i < k, (rows i).protectsCell (directoryFrame pub m 0) ((rows k).source.val+j) ∧
          (rows i).protectsCell (directoryFrame pub m 0) ((rows k).senderAddress pub m j)) :
    let team := directoryFrame pub m 0
    let count := (directoryFrame pub m 13).val
    Nat.card (SenderWords rows pub m) =
      if ∀ i < count, (rows i).senderMatches team pub m then 2 ^ choiceOffset rows team count else 0 := by
  let team := directoryFrame pub m 0
  let count := (directoryFrame pub m 13).val
  let WordBits := Fin (choiceOffset rows team count) → Bool
  have ht : team.val = f.team := by simpa [team,directoryFrame,frameField,readings] using frame.1
  have iffCheck (b : WordBits) (i : ℕ) (hi : i < count) :
      (rows i).senderMatches team pub
        (tableMemory rows team pub m (decodeChoices rows team (List.ofFn b)) i) ↔
        (rows i).senderMatches team pub m :=
    table_senderMatches_stable rows team pub m _ i frame fit ht
      (fun j hj => sep j (hj.trans hi)) (peer i hi) (protectedReads i hi)
  dsimp only
  by_cases ok : ∀ i < count, (rows i).senderMatches team pub m
  · rw [ite_eq_left ok]
    let allWords : WordBits ≃ SenderWords rows pub m := {
      toFun := fun b => ⟨b, fun i hi => (iffCheck b i hi).mpr (ok i hi)⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    rw [← Nat.card_congr allWords, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_bool]
  · rw [ite_eq_right ok]
    exact Nat.card_eq_zero.mpr (.inl ⟨fun b => ok (fun i hi => (iffCheck b.val i hi).mp (b.property i hi))⟩)

/-- The same all-or-none count on native returning traces of the constructed schedule.
In the passing case every history has positive sign and its private slot assignment is
recorded exactly once by `image_sender_equiv`. -/
theorem image_return_card {l : TableLayout} {row : ℕ → TableRow}
    {before : ℕ → ℕ} {m : Memory w} (image : l.Image row before (readings m))
    (al : l.Allocated w) (rowsFit : l.RowsFit w row) (initial : l.recordsMatch row before)
    (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w)
    (hf : (pub 0).val = l.frame) (loaded : l.frameFields before)
    (f : BroadcastFrame) (frame : f.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (teams : f.teams = l.teams)
    (capacity : ∀ u v, f.header + Routing.legLoad al.teamCount (l.widthMatrix row) u v +
      Routing.legLoad al.teamCount (l.widthMatrix row) v u ≤ f.capacity)
    (directory : ∀ i < l.count, (tableRange l m i).directorySeparated (directoryFrame pub m 0) l)
    (sep : ∀ i < l.count, (tableRange l m i).scheduleSeparated (directoryFrame pub m 0) pub m f.teams)
    (sourceFit : ∀ i < l.count, (tableRange l m i).selected (directoryFrame pub m 0) = some (some .sendData) →
      (tableRange l m i).source.val+(tableRange l m i).width.val ≤ 2^w)
    (protectedReads : ∀ k < l.count,
      (tableRange l m k).selected (directoryFrame pub m 0) = some (some .sendData) →
      ∀ j < (tableRange l m k).width.val, ∀ i < k,
        (tableRange l m i).protectsCell (directoryFrame pub m 0) ((tableRange l m k).source.val+j) ∧
        (tableRange l m i).protectsCell (directoryFrame pub m 0) ((tableRange l m k).senderAddress pub m j)) :
    let team := directoryFrame pub m 0
    let rows := tableRange l m
    Nat.card (TableReturn pub macros s m) =
      if ∀ i < l.count, (rows i).senderMatches team pub m then 2 ^ choiceOffset rows team l.count else 0 := by
  obtain ⟨E, _⟩ := image_sender_equiv image al rowsFit initial pub macros s hf loaded f frame fit teams capacity
    directory sep sourceFit
  rw [← Nat.card_congr E]
  have count := image_count image al pub hf loaded
  have inside {i : ℕ} (hi : i < (directoryFrame pub m 13).val) : i < l.count := count ▸ hi
  simpa only [count] using senderWords_card (tableRange l m) pub m frame fit
    (fun i hi => sep i (inside hi))
    (fun _ hi => (ScheduledRange.of_table image al rowsFit initial f teams (inside hi)).second)
    (fun i hi => protectedReads i (inside hi))

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeRouteChecks
section
/-! # The padding and relay checks on the scheduler's actual table image

Both read-only checks consume the memory produced by the preceding interval and
offset passes. The word-level relay room follows from the two oriented leg lengths
and the allocated arrays.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM Transmission

variable {w : ℕ}

/-- On the allocated scheduling image the actual padding and relay scans have the
physical Boolean tests as their complete and sound conditions. Every return preserves
the complete external memory, including the received common broadcast. -/
theorem route_checks {l : TableLayout} {row : ℕ → TableRow} {before : ℕ → ℕ}
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : l.Image row before (readings m)) (al : l.Allocated w) (ordered : l.Ordered)
    (rowsFit : l.RowsFit w row) (hf : (pub 0).val = l.frame) (loaded : l.frameFields before)
    (f : BroadcastFrame) (im : f.At (readings pub) before) (fit : f.Fits w (pub 0).val)
    (teams : f.teams = l.teams)
    (capacity : ∀ u v, f.header + Routing.legLoad al.teamCount (l.widthMatrix row) u v +
      Routing.legLoad al.teamCount (l.widthMatrix row) v u ≤ f.capacity) :
    let width := tableWidth l row teams
    let len := fun x y => l.partnerLength row x f.team y
    NativeLinkCheck pub mac (.seq checkPadding checkRelays) s m
      (f.linkCheckTicks (headerSetup.slots+(readFrame 19 62 63 18).slots+1) paddingStartBlock.slots +
        relayCheckCost l.teams len)
      ((∀ v : Fin f.teams, v.val ≠ f.team → f.ZeroFrom (readings m) (f.usedPrefix fit width v) v) ∧
        RelayChecks l.teams len (readings pub) (readings m) f.team) := by
  intro width len
  have atFrame := image.broadcast_of_ordered ordered hf im
  have a := Schedule.of_table image al pub hf loaded f atFrame fit teams capacity
  have chk := checkPadding_schedule f pub mac s m atFrame fit width a.table a.pair a.capacity
  apply chk.seq
  intro t
  have fld (j : ℕ) (hj : j ≤ 20) : readings m (l.frame+j) = before (l.frame+j) :=
    image.before_records ordered (by have := ordered.frame; omega)
  have state : l.frameFields (readings m) := by
    simpa only [TableLayout.frameFields,fld 1 (by decide),fld 12 (by decide),fld 13 (by decide),
      fld 16 (by decide),fld 17 (by decide),fld 18 (by decide),fld 20 (by decide)] using loaded
  have relay := checkRelays_test pub mac al row t m rowsFit hf state atFrame.1 (fit.own.trans_eq teams)
    image.widths (image.relayRooms al (readings pub) hf loaded f atFrame fit capacity)
  have keep {z : Bank w} {mz : Memory w} (h : RelayState l (readings m) f.team l.teams (.ofWords z mz)) : mz = m :=
    funext fun i => Fin.ext (congrFun h.2.1 i)
  constructor
  · intro valid
    obtain ⟨es,z,mz,run,ct,post⟩ := relay.complete valid
    exact ⟨es,z,keep post ▸ run,ct⟩
  · intro es z mz run
    obtain ⟨valid,post⟩ := relay.sound run
    exact ⟨keep post,valid⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeRoute
section
/-! # All four native routing stages, including every locally guessed slot

The finite word program constructs its own scheduling tables, checks actual relay and
padding bits, then transmits the ranges. The complete path family retains the local
choice string, exact destination writes and its charged cost.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM Transmission Finset
open scoped BigOperators Classical

variable {w : ℕ}

/-- The deterministic table construction and both incident physical tests. -/
def routeBeforeTransmit : Code := .seq scheduleTable (.seq checkPadding checkRelays)

theorem route_iff {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s m es t mt} :
    Runs pub mac route s m es t mt ↔ Runs pub mac (.seq routeBeforeTransmit transmitRanges) s m es t mt :=
  Runs.block_append_iff (a := [scheduleTable,checkPadding,checkRelays]) (b := [transmitRanges])
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)

private noncomputable def joinRoute {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s m pre t mt}
    (setup : Runs pub mac routeBeforeTransmit s m pre t mt) :
    TableReturn pub mac t mt ≃ Returns route pub mac s m := by
  let f (p : TableReturn pub mac t mt) : Returns route pub mac s m :=
    ⟨(pre++p.val.1,p.val.2),route_iff.mpr (setup.seq p.property)⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b eq
    have same : (pre++a.val.1,a.val.2) = (pre++b.val.1,b.val.2) := congrArg Subtype.val eq
    obtain ⟨head,tail⟩ := Prod.mk.inj same
    exact Subtype.ext (Prod.ext (List.append_cancel_left head) tail)
  · rintro ⟨⟨es,z,mz⟩,r⟩
    obtain ⟨u,mu,hs,fs,rfl,first,rest⟩ := Runs.seq_iff.mp (route_iff.mp r)
    obtain ⟨rfl,rfl,rfl⟩ := setup.unique_of_deterministic (by decide) first
    exact ⟨⟨(fs,z,mz),rest⟩,rfl⟩

/-- Resource conditions on the actual decoded rows after scheduling. All destinations
are allocated beyond the scheduling arrays, and each sent range fits its source. -/
structure RouteRanges (l : TableLayout) (pub : Arg → Word w) (m : Memory w) : Prop where
  /-- The actually selected role writes only to a fitted destination beyond the ordinal array. -/
  destinations : ∀ i < l.count, let r := tableRange l m i
    let self := directoryFrame pub m 0
    ∀ mode, r.selected self = some (some mode) → ∀ d ∈ mode.destinations,
      l.ordinals+l.count ≤ (r.bank self d).val ∧ (r.bank self d).val+r.width.val ≤ 2^w
  /-- Source ranges fit their native word addresses. -/
  sources : ∀ i < l.count, let r := tableRange l m i
    r.selected (directoryFrame pub m 0) = some (some .sendData) → r.source.val+r.width.val ≤ 2^w

/-- The two actual checks on the resulting public routing image. -/
def routingChecks (l : TableLayout) (row : ℕ → TableRow) (f : BroadcastFrame) (pub : Arg → Word w)
    (fit : f.Fits w (pub 0).val) (teams : f.teams = l.teams) (m : Memory w) : Prop :=
  (∀ v : Fin f.teams, v.val ≠ f.team →
    f.ZeroFrom (readings m) (f.usedPrefix fit (tableWidth l row teams) v) v) ∧
    RelayChecks l.teams (fun x y => l.partnerLength row x f.team y) (readings pub) (readings m) f.team

/-- Complete route cost outside the transmission scan. The latter charges only incident
bits in addition to the row loop. -/
def routeSetupBudget (l : TableLayout) (row : ℕ → TableRow) (f : BroadcastFrame) : ℕ :=
  256*((l.teams+1)^3+l.count+1) +
    (f.linkCheckTicks (headerSetup.slots+(readFrame 19 62 63 18).slots+1) paddingStartBlock.slots +
      relayCheckCost l.teams (fun x y => l.partnerLength row x f.team y))

/-- End-to-end native routing on the true pre-scheduler memory. The word-level image is
computed by the real scheduler. Failure of either physical validation leaves no returns.
On a valid image there is one real complete return per passing sender/slot word, with
its exact decoded memory and its positive chronological contribution. -/
theorem route_image_returns (l : TableLayout) (row : ℕ → TableRow) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (al : l.Allocated w) (ordered : l.Ordered) (rowsFit : l.RowsFit w row)
    (hf : (pub 0).val = l.frame) (loaded : l.frameFields (readings m)) (initial : l.recordsMatch row (readings m))
    (f : BroadcastFrame) (im : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (teams : f.teams = l.teams)
    (capacity : ∀ u v, f.header + Routing.legLoad al.teamCount (l.widthMatrix row) u v +
      Routing.legLoad al.teamCount (l.widthMatrix row) v u ≤ f.capacity) :
    ∃ es t mt, Runs pub mac scheduleTable s m es t mt ∧ l.Image row (readings m) (readings mt) ∧
      (¬ routingChecks l row f pub fit teams mt → IsEmpty (Returns route pub mac s m)) ∧
      (routingChecks l row f pub fit teams mt → RouteRanges l pub mt →
        let rows := tableRange l mt
        let team := directoryFrame pub mt 0
        ∃ E : SenderWords rows pub mt ≃ Returns route pub mac s m, ∀ b,
          (E b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b.val ∧
          (E b).val.2.2 = tableMemory rows team pub mt (decodeChoices rows team (List.ofFn b.val)) l.count ∧
          traceCost (E b).val.1 ≤ routeSetupBudget l row f + 256*(1+l.count+∑ i ∈ range l.count, (rows i).incident team) ∧
          ∀ e ∈ (E b).val.1, e.sign = .plus) := by
  obtain ⟨es,t,mt,pre,ct,_,image⟩ := scheduleTable_image pub mac s m l row al rowsFit hf loaded initial
  change l.Image row (readings m) (readings mt) at image
  have check := route_checks pub mac t mt image al ordered rowsFit hf loaded f im fit teams capacity
  refine ⟨es,t,mt,pre,image,?_,?_⟩
  · intro bad
    constructor
    rintro ⟨⟨gs,q,mq⟩,r⟩
    obtain ⟨_,_,_,_,_,setup,_⟩ := Runs.seq_iff.mp (route_iff.mp r)
    obtain ⟨_,_,_,_,_,sched,checks⟩ := Runs.seq_iff.mp setup
    obtain ⟨_,rfl,rfl⟩ := pre.unique_of_deterministic (by decide) sched
    exact bad (check.sound checks).2
  · intro passed ranges rows team
    obtain ⟨gs,q,checked,cost⟩ := check.complete passed
    have done : Runs pub mac routeBeforeTransmit s m (es++gs) q mt := pre.seq checked
    obtain ⟨E,effects⟩ := image_sender_equiv image al rowsFit initial pub mac q hf loaded f
      (image.broadcast_of_ordered ordered hf im) fit teams capacity
      (fun i hi => Range.directorySeparated_of_ordered ordered _ _ (ranges.destinations i hi))
      (fun i hi => teams ▸ Range.scheduleSeparated_of_ordered image ordered pub hf loaded _ _ (ranges.destinations i hi))
      ranges.sources
    refine ⟨E.trans (joinRoute done),?_⟩
    intro b
    obtain ⟨hb,hm,hc,hp⟩ := effects b
    have eq : ((E.trans (joinRoute done)) b).val = ((es++gs)++(E b).val.1,(E b).val.2) := rfl
    have no : (es++gs).flatMap TeamRAM.Event.choices = [] := Pins.noChoices done (by decide)
    have pos := done.positive (by decide)
    rw [eq]
    refine ⟨?_,hm,?_,fun e he => (List.mem_append.mp he).elim (pos e) (hp e)⟩
    · change ((es++gs)++(E b).val.1).flatMap TeamRAM.Event.choices = _
      rw [List.flatMap_append,no,List.nil_append,hb]
    change traceCost ((es++gs)++(E b).val.1) ≤ _
    rw [Transmission.cost_append,Transmission.cost_append]
    exact Nat.add_le_add (Nat.add_le_add ct cost) hc

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0307x0
section


-- SOURCE OAI.Computability.BorderVNP.TransmissionHistoryReadback
section
/-! # The values seen by the cells after transmission

The scheduler correspondence associates each returning history with its unique
permitted local word. A remote delivery compares the source in the sender's prefix
memory with the physically routed link word. A remote shared interval has two
receiving endpoints. A co-located interval makes one guess for both writes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

/-- The inputs, native return and corresponding finite local choice word on one team.
The readback rules for two teams can thus use distinct memories and actual registers. -/
structure TeamHistory (w : ℕ) where
  /-- The directory popped by this team. -/
  rows : ℕ → Range w
  /-- Native public arguments. -/
  pub : Arg → Word w
  /-- Private routines of the surrounding processor. -/
  macros : TeamOpcode.Macros w 8
  /-- Memory at the start of transmission. -/
  initial : Memory w
  /-- Initial native registers. -/
  start : Bank w
  /-- The concrete returning trace, register bank and final memory. -/
  history : TableReturn pub macros start initial
  /-- The locally guessed word recovered from the return. -/
  word : SenderWords rows pub initial
  /-- The word is the return's actual chronological stream of guesses. -/
  stream : history.val.1.flatMap TeamRAM.Event.choices = List.ofFn word.val
  /-- The final memory is the checked directory fold. -/
  output : history.val.2.2 = tableMemory rows (directoryFrame pub initial 0) pub initial
    (decodeChoices rows (directoryFrame pub initial 0) (List.ofFn word.val)) (directoryFrame pub initial 13).val

namespace TeamHistory

variable {w : ℕ}

/-- Associate any native return with its word, using the checked scheduled equivalence
and its effect equations. In particular the equivalence may be the one supplied by
`image_sender_equiv` on the actual scheduler output. -/
def ofEquiv (rows : ℕ → Range w) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (E : SenderWords rows pub m ≃ TableReturn pub macros s m)
    (effects : ∀ b, (E b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b.val ∧
      (E b).val.2.2 = tableMemory rows (directoryFrame pub m 0) pub m
        (decodeChoices rows (directoryFrame pub m 0) (List.ofFn b.val)) (directoryFrame pub m 13).val)
    (z : TableReturn pub macros s m) : TeamHistory w where
  rows := rows
  pub := pub
  macros := macros
  initial := m
  start := s
  history := z
  word := E.symm z
  stream := by simpa using (effects (E.symm z)).1
  output := by simpa using (effects (E.symm z)).2

/-- The executing team as loaded from the physical frame. -/
abbrev team (h : TeamHistory w) := directoryFrame h.pub h.initial 0

/-- Number of rows the native loop actually scans. -/
abbrev count (h : TeamHistory w) := (directoryFrame h.pub h.initial 13).val

/-- Row and slot-indexed bits of the finite locally shared assignment. -/
abbrev bits (h : TeamHistory w) := decodeChoices h.rows h.team (List.ofFn h.word.val)

/-- Physical memory on entry to the indicated range. -/
abbrev before (h : TeamHistory w) (i : ℕ) := tableMemory h.rows h.team h.pub h.initial h.bits i

/-- The endpoint word at an actual bit-handling load, using the prefix memory after
all earlier rows and all earlier offsets of the current range. -/
def linkWord (h : TeamHistory w) (i : ℕ) (mode : Role) (peer : Reg) (j : ℕ) : Word w :=
  let mem := bitMemory h.rows h.team h.pub h.initial h.bits i mode j
  mem (endpointNat peer h.pub ((h.rows i).bitBank h.team j) mem)

/-- Read a consumer input in the actual final memory at its last addressed write. -/
theorem readback (h : TeamHistory w) {i mode j a}
    (write : LastWrite h.rows h.team h.count i mode j a) :
    h.history.val.2.2 a = mode.payload h.pub ((h.rows i).bitBank h.team j)
      (bitMemory h.rows h.team h.pub h.initial h.bits i mode j) (h.bits i j) := by
  rw [h.output]
  exact write.readback h.pub h.initial h.bits

/-- Local data delivery copies its live source directly to the final consumer slot. -/
theorem local_data (h : TeamHistory w) {i j a}
    (write : LastWrite h.rows h.team h.count i .dataHere j a) :
    let mem := bitMemory h.rows h.team h.pub h.initial h.bits i .dataHere j
    h.history.val.2.2 a = mem ((h.rows i).source + Fin.ofNat _ j).val :=
  h.readback write

/-- Both consumers of a co-located shared wire receive the one guessed bit at its
offset. The two destination addresses may coincide. -/
theorem local_shared (h : TeamHistory w) {i j a b}
    (left : LastWrite h.rows h.team h.count i .sharedHere j a)
    (right : LastWrite h.rows h.team h.count i .sharedHere j b) :
    h.history.val.2.2 a = (if h.bits i j then 1 else 0) ∧
      h.history.val.2.2 b = (if h.bits i j then 1 else 0) :=
  ⟨h.readback left, h.readback right⟩

/-- For a remote data row, the physical comparison on the sender forces equality
with its prescribed source. Equality of the two relay endpoints transfers the value
to the receiving cell's actual final slot. -/
theorem remote_data (sender receiver : TeamHistory w) {i j dst}
    (senderRow : i < sender.count) (senderBit : j < (sender.rows i).width.val)
    (sending : (sender.rows i).selected sender.team = some (some .sendData))
    (received : LastWrite receiver.rows receiver.team receiver.count i .receiveB j dst)
    (wire : sender.before i ((sender.rows i).senderAddress sender.pub (sender.before i) j) =
      receiver.linkWord i .receiveB 9 j) :
    receiver.history.val.2.2 dst = sender.before i ((sender.rows i).source.val+j) := by
  have check := sender.word.property i senderRow sending j senderBit
  calc
    _ = receiver.linkWord i .receiveB 9 j := receiver.readback received
    _ = _ := wire.symm.trans check.symm

/-- The two remote receiving cells of a shared wire read equal final inputs
when their true physical link words agree. -/
theorem remote_shared (left right : TeamHistory w) {i j a b}
    (toA : LastWrite left.rows left.team left.count i .receiveA j a)
    (toB : LastWrite right.rows right.team right.count i .receiveB j b)
    (wire : left.linkWord i .receiveA 10 j = right.linkWord i .receiveB 9 j) :
    left.history.val.2.2 a = right.history.val.2.2 b :=
  (left.readback toA).trans (wire.trans (right.readback toB).symm)

end TeamHistory
end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionAcrossHistory
section
/-! # Delivered words in returned native team histories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- A successful native relay scan checks both legs of every actual nonlocal descriptor
bit. The quotient is computed from the prefix ordinal in the scheduler output. -/
theorem TableLayout.Image.checked_record {l : TableLayout} {row : ℕ → TableRow}
    {before after : ℕ → ℕ} (im : l.Image row before after) {hR : 2 < l.teams}
    {u z : Fin l.teams} (hd : u ≠ z) {i k : ℕ} (hi : i < l.count) (hk : k < (row i).width)
    (ends : (row i).first = u.val ∧ (row i).second = z.val ∨
      (row i).first = z.val ∧ (row i).second = u.val)
    (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (checked : let v := Routing.relay hR hd (after (l.ordinals+i)+k)
      RelayChecks l.teams (fun x y ↦ l.partnerLength row x v y) pub mem v) :
    let j := after (l.ordinals+i)+k
    RelayWordAgrees pub mem u (Routing.relay hR hd j) z (j/(l.teams-2)) := by
  let j := after (l.ordinals+i)+k
  have hj : j < Routing.demand (l.widthMatrix row) u z := im.recordBit_lt_demand hd hi hk ends
  let bit : Routing.Hop hR (l.widthMatrix row) u (Routing.relay hR hd j) :=
    ⟨z, ⟨j, by simp [Routing.pairBits, hd, hj]⟩⟩
  exact ((relayChecks_iff_hops l row hR _ pub mem).mp checked) u bit

end RoutingISA

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission

variable {R r t d link inner n w header : ℕ} {Edge : Type}
variable {G : Wiring R r t d link inner n Edge} {pin : Fin d → Bool}
variable {ext : Exterior R r link → Bool} {width : Fin (R+1) → Fin (R+1) → ℕ}

/-- The physical peer and ordinal read by the handler on a receiver in register nine. -/
theorem receiver_regs (b : Range w) (team : Word w) (j : ℕ) (fit : j < 2^w) :
    (b.bitBank team j 9).val = b.teamA.val ∧
    (b.bitBank team j 15).val + (b.bitBank team j 16).val = b.ordinal.val+j := by
  simp only [Range.bitBank, Function.update_self, Function.update_of_ne (by decide : (9 : Reg) ≠ 16),
    Function.update_of_ne (by decide : (15 : Reg) ≠ 16), Fin.val_ofNat, Nat.mod_eq_of_lt fit]
  exact ⟨rfl, rfl⟩

/-- The physical peer and ordinal read by the handler on a sender or shared receiver
in register ten. -/
theorem sender_regs (a : Range w) (team : Word w) (j : ℕ) (fit : j < 2^w) :
    (a.bitBank team j 10).val = a.teamB.val ∧
    (a.bitBank team j 15).val + (a.bitBank team j 16).val = a.ordinal.val+j := by
  simp only [Range.bitBank, Function.update_self, Function.update_of_ne (by decide : (10 : Reg) ≠ 16),
    Function.update_of_ne (by decide : (15 : Reg) ≠ 16), Fin.val_ofNat, Nat.mod_eq_of_lt fit]
  exact ⟨rfl, rfl⟩

/-- The word in the returned remote consumer's final address equals the literal or
substituted pin word at the sender's original source address. The physical wire
equality follows from the relay test and shared exterior inputs. -/
theorem TransferBank.remote_data {u z : Fin (R+1)} (hd : u ≠ z)
    (sender receiver : TeamHistory w) {i j dst : ℕ}
    (row : i < sender.count) (slot : j < (sender.rows i).width.val)
    (sending : (sender.rows i).selected sender.team = some (some .sendData))
    (receiving : LastWrite receiver.rows receiver.team receiver.count i .receiveB j dst)
    (A : TransferBank G pin ext width w header u) (B : TransferBank G pin ext width w header z)
    (ap : A.pub = sender.pub) (am : A.mem = sender.before i)
    (bp : B.pub = receiver.pub)
    (bm : B.mem = bitMemory receiver.rows receiver.team receiver.pub receiver.initial receiver.bits i .receiveB j)
    (peerA : (sender.rows i).teamB.val = z.val) (peerB : (receiver.rows i).teamA.val = u.val)
    (ord : (sender.rows i).ordinal.val = (receiver.rows i).ordinal.val)
    {h : 2 < R+1} (bound : (sender.rows i).ordinal.val+j < Routing.demand width u z)
    (V : TransferBank G pin ext width w header (Routing.relay h hd ((sender.rows i).ordinal.val+j)))
    (checked : let k := (sender.rows i).ordinal.val+j
      RelayWordAgrees (readings V.pub) (readings V.mem) u (Routing.relay h hd k) z (k/(R+1-2))) :
    receiver.history.val.2.2 dst = sender.before i ((sender.rows i).source.val+j) := by
  have fit := slot.trans (sender.rows i).width.isLt
  have sa := sender_regs (sender.rows i) sender.team j fit
  have rb := receiver_regs (receiver.rows i) receiver.team j fit
  have wire := A.endpoint_eq hd B bound V checked 10 9 _ _ (sa.1.trans peerA) (rb.1.trans peerB)
    sa.2 (rb.2.trans (congrArg (·+j) ord.symm))
  rw [ap, am, bp, bm] at wire
  apply sender.remote_data receiver row slot sending receiving
  unfold TeamHistory.linkWord
  convert wire using 2
  rw [endpointNat_eq]
  simp only [Range.senderAddress, sa.1, sa.2]

/-- The two final consumer cells of a remote shared interval read the same physical
assignment after their relay has checked its two incident legs. -/
theorem TransferBank.remote_shared {u z : Fin (R+1)} (hd : u ≠ z)
    (left right : TeamHistory w) {i j a b : ℕ}
    (toA : LastWrite left.rows left.team left.count i .receiveA j a)
    (toB : LastWrite right.rows right.team right.count i .receiveB j b)
    (A : TransferBank G pin ext width w header u) (B : TransferBank G pin ext width w header z)
    (ap : A.pub = left.pub)
    (am : A.mem = bitMemory left.rows left.team left.pub left.initial left.bits i .receiveA j)
    (bp : B.pub = right.pub)
    (bm : B.mem = bitMemory right.rows right.team right.pub right.initial right.bits i .receiveB j)
    (peerA : (left.rows i).teamB.val = z.val) (peerB : (right.rows i).teamA.val = u.val)
    (ord : (left.rows i).ordinal.val = (right.rows i).ordinal.val)
    {h : 2 < R+1} (bound : (left.rows i).ordinal.val+j < Routing.demand width u z)
    (V : TransferBank G pin ext width w header (Routing.relay h hd ((left.rows i).ordinal.val+j)))
    (checked : let k := (left.rows i).ordinal.val+j
      RelayWordAgrees (readings V.pub) (readings V.mem) u (Routing.relay h hd k) z (k/(R+1-2))) :
    left.history.val.2.2 a = right.history.val.2.2 b := by
  have fit := toA.slot_lt.trans (left.rows i).width.isLt
  have sa := sender_regs (left.rows i) left.team j fit
  have rb := receiver_regs (right.rows i) right.team j fit
  have wire := A.endpoint_eq hd B bound V checked 10 9 _ _ (sa.1.trans peerA) (rb.1.trans peerB)
    sa.2 (rb.2.trans (congrArg (·+j) ord.symm))
  rw [ap, am, bp, bm] at wire
  exact left.remote_shared right toA toB wire

end TeamContraction

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0307x1
section


-- SOURCE OAI.Computability.BorderVNP.CellPacketDelivered
section
/-! # Original-site bits in the cell initializer's physical RAM

A native local copy or checked remote transmission is the last writer of a designated
consumer slot. Protecting the literal source against earlier writes connects that
consumer to the prepared processor inputs. The transmitted strings are the actual
one-copy factor encodings, including the private length headers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Source

open VPVNP.BurstRAM
open BorderVNP.RoutingISA
open BorderVNP.RoutingISA.Transmission
open BorderVNP.Packing.Directory (Layout Row)

/-- A concrete scheduled transfer, with a protected literal source and a last writer
at the destination. A remote transfer also checks the two real relay endpoints. -/
inductive Receipt {w : ℕ} : TeamHistory w → TeamHistory w → ℕ → ℕ → Prop
  | localCopy (h : TeamHistory w) (i j dst : ℕ)
      (write : LastWrite h.rows h.team h.count i .dataHere j dst)
      (room : (h.rows i).source.val + j < 2^w)
      (protect : ∀ k ≤ i, (h.rows k).protectsCell h.team ((h.rows i).source.val+j)) :
      Receipt h h ((h.rows i).source.val+j) dst
  | relay (sender receiver : TeamHistory w) (i j dst : ℕ)
      (row : i < sender.count) (offset : j < (sender.rows i).width.val)
      (sending : (sender.rows i).selected sender.team = some (some .sendData))
      (received : LastWrite receiver.rows receiver.team receiver.count i .receiveB j dst)
      (wire : sender.before i ((sender.rows i).senderAddress sender.pub (sender.before i) j) =
        receiver.linkWord i .receiveB 9 j)
      (protect : ∀ k < i, (sender.rows k).protectsCell sender.team ((sender.rows i).source.val+j)) :
      Receipt sender receiver ((sender.rows i).source.val+j) dst

/-- The checked slot contains exactly the original source word for either delivery role. -/
theorem Receipt.read {w : ℕ} {sender receiver : TeamHistory w} {src dst : ℕ}
    (receipt : Receipt sender receiver src dst) : receiver.history.val.2.2 dst = sender.initial src := by
  cases receipt
  case localCopy =>
    rename_i i j room protect write
    rw [sender.local_data write,Fin.val_add,Fin.val_ofNat,
      Nat.mod_eq_of_lt (write.slot_lt.trans (sender.rows i).width.isLt),Nat.mod_eq_of_lt room]
    unfold bitMemory
    rw [rangeMemory_eq_of_outside]
    · apply tableMemory_protected
      exact fun k hk => protect k hk.le
    · intro d hd
      have fit := (protect i le_rfl .dataHere write.selected d hd).1
      have := write.slot_lt
      omega
    · intro d hd
      have out := (protect i le_rfl .dataHere write.selected d hd).2
      have := write.slot_lt
      omega
  case relay =>
    rename_i i j row offset sending protect wire received
    rw [sender.remote_data receiver row offset sending received wire]
    exact tableMemory_protected sender.rows sender.team sender.pub sender.initial sender.bits i _ protect

/-- Readback of every original site from the actual team histories. The directory uses
the common padded description width. Each original bit has its own physical source
row and arrives at the slot of its cell, including when a site straddles two tails. -/
theorem delivered_strings {w : ℕ} (hw : 0 < w) (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (literalHead : ℕ → ℕ → ℕ → Bool) (strings : Fin d.entries → Fin d.description → Bool)
    (hp : 0 < d.processors) (ht : 0 < d.literal/2) (short : d.description ≤ d.literal/2)
    (fits : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2))
    (L : ℕ → Pins.Layout) (P : ∀ t, Pins.ProcessorFields (L t))
    (hlit : ∀ t, d.literal = (L t).literal) (hproc : ∀ t, d.processors = (L t).processors)
    (guess : ℕ → ℕ → Bool) (mem : ℕ → Memory w) (loaded : ∀ t, (P t).ContainsInput (mem t))
    (scratchI : ∀ t, (L t).processors*(L t).stride ≤ (L t).ibase)
    (scratchH : ∀ t, (L t).processors*(L t).stride ≤ (L t).hbase)
    (literals : ∀ t p, (P t).literal p = List.ofFn (fun i : Fin d.literal =>
      d.literalBit literalHead strings t p.val i.val))
    (history : ℕ → TeamHistory w) (owner cellBase : ℕ → ℕ)
    (initial : ∀ t, (history t).initial = Pins.preparedMemory (L t) (guess t) (mem t) (L t).count)
    (routes : ∀ r ∈ d.directory pp lp, r.team < d.teams → ∀ e < r.width,
      Receipt (history r.team) (history (owner r.cell)) (r.sourceBase (L r.team)+e)
        (cellBase r.cell+r.slot+e)) (j : Fin d.entries) :
    ∀ b : Fin d.description, readings (history (owner (pp j).1)).history.val.2.2
      (cellBase (pp j).1 + (pp j).2 + b.val) = (strings j b).toNat := by
  intro b
  obtain ⟨r,hr,e,he,team,cell,slot,source⟩ := d.private_source_word pp lp literalHead
    strings j b hp ht short fits L P hlit hproc guess mem loaded
    scratchI scratchH literals
  have route := (routes r hr team e he).read
  have right := congrFun (initial r.team) (r.sourceBase (L r.team)+e)
  have eqWord := route.trans (right.trans source)
  rw [cell,Nat.add_assoc,slot,← Nat.add_assoc] at eqWord
  have cap : 1 < 2^w := Nat.one_lt_pow hw.ne' (by decide)
  change ((history _).history.val.2.2 _).val = _
  rw [eqWord,Fin.val_ofNat,Nat.mod_eq_of_lt]
  cases strings j b <;> simp_all

/-- Original factor bytes in the physically received single-box reservation. -/
theorem delivered_sites {w : ℕ} (hw : 0 < w) (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (literalHead : ℕ → ℕ → ℕ → Bool) (width : ℕ) (fs : Fin d.entries → List Factor)
    (hp : 0 < d.processors) (ht : 0 < d.literal/2) (short : d.description ≤ d.literal/2)
    (fits : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2))
    (L : ℕ → Pins.Layout) (P : ∀ t, Pins.ProcessorFields (L t))
    (hlit : ∀ t, d.literal = (L t).literal) (hproc : ∀ t, d.processors = (L t).processors)
    (guess : ℕ → ℕ → Bool) (mem : ℕ → Memory w) (loaded : ∀ t, (P t).ContainsInput (mem t))
    (scratchI : ∀ t, (L t).processors*(L t).stride ≤ (L t).ibase)
    (scratchH : ∀ t, (L t).processors*(L t).stride ≤ (L t).hbase)
    (literals : ∀ t p, (P t).literal p = List.ofFn (fun i : Fin d.literal =>
      d.literalBit literalHead (fun j => siteString width (fs j)) t p.val i.val))
    (history : ℕ → TeamHistory w) (owner cellBase : ℕ → ℕ)
    (initial : ∀ t, (history t).initial = Pins.preparedMemory (L t) (guess t) (mem t) (L t).count)
    (routes : ∀ r ∈ d.directory pp lp, r.team < d.teams → ∀ e < r.width,
      Receipt (history r.team) (history (owner r.cell)) (r.sourceBase (L r.team)+e)
        (cellBase r.cell+r.slot+e)) (j : Fin d.entries) :
    Delivered (description := d.description) (readings (history (owner (pp j).1)).history.val.2.2)
      (cellBase (pp j).1 + (pp j).2) width (fs j) := by
  intro b _
  exact delivered_strings hw d pp lp literalHead (fun j => siteString width (fs j)) hp ht short fits
    L P hlit hproc guess mem loaded scratchI scratchH literals history owner cellBase initial routes j b

end CellSparse.Packet.Source

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketSiteTail
section
/-! # Disjoint one-copy box and tally regions of the original private string

The tally row list starts at a fixed public offset after the entire box reservation.
The native opaque packet copier and the weighted-unary scan never share a source
bit, even as the true body length varies.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Source

/-- The padded literal holds the box at the front and the separate unary-position
description at a fixed publicly known offset. -/
def siteWithTally {description : ℕ} (width capacity : ℕ) (fs : List Factor)
    (tally : List Bool) (b : Fin description) : Bool :=
  if b.val < width+capacity then siteString width fs b else (tally[b.val-(width+capacity)]?).getD false

/-- Receiving a site string with a tally section supplies the opaque chunk's exact
input precondition, as well as the real bit words for the separate tally reader. -/
theorem siteWithTally_read {description : ℕ} (mem : ℕ → ℕ) (slot width capacity : ℕ)
    (fs : List Factor) (tally : List Bool) (room : (boxBody fs).length ≤ capacity)
    (fits : width+capacity+tally.length ≤ description)
    (received : ∀ b : Fin description, mem (slot+b.val) = (siteWithTally width capacity fs tally b).toNat) :
    Delivered (description := description) mem slot width fs ∧
      ∀ i : Fin tally.length, mem (slot+(width+capacity)+i.val) = tally[i.val].toNat := by
  constructor
  · intro b hb
    have before : b.val < width+capacity := by simp only [siteData,List.length_append,List.length_ofFn] at hb; omega
    simpa [siteWithTally,before] using received b
  · intro i
    have h := received ⟨width+capacity+i.val,by have := i.isLt; omega⟩
    simp only [siteWithTally, Nat.not_lt.mpr (Nat.le_add_right _ _), ite_false,
      Nat.add_sub_cancel_left,List.getElem?_eq_getElem i.isLt,Option.getD_some] at h
    simpa only [Nat.add_assoc] using h

end CellSparse.Packet.Source

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallySidecar
section
/-!
# Compact immutable metadata for the unary powers at an original site

The sidecar begins after the reserved one-copy box body. It lists only weighted
positions, in that box's fixed order. The relative report lane is local to the original
box, while the absolute address of each occurrence is assigned by the actual bundle.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TallySidecar

open VPVNP.BurstRAM VPVNP.TapeWord DiagonalResidueRAM

/-- An original weighted position, with no field for a placement-dependent address. -/
structure Position where
  /-- Parameter number in the batch coefficient map. -/
  parameter : ℕ
  /-- Binary place of the corresponding unary power. -/
  place : ℕ
  /-- One-copy lane tied to the external use report by the cell's public equality record. -/
  stagedReportRel : ℕ
  deriving DecidableEq

/-- The three fixed-width metadata words for one original position. -/
def Position.fields (x : Position) : List ℕ := [x.parameter,x.place,x.stagedReportRel]

/-- The initial count is followed by the fixed three-word rows in source order. -/
def fields (ps : List Position) : List ℕ := ps.length :: ps.flatMap Position.fields

/-- Fixed-width least-significant-first words in the delivered string. -/
def words (H : ℕ) (ps : List Position) : List (List Bool) :=
  (fields ps).map fun k => wordBits (word H k)

/-- The literal sidecar that is placed after the common body reservation. -/
def bits (H : ℕ) (ps : List Position) : List Bool := (words H ps).flatten

/-- All fields fit in the declared site-word width. -/
def Fits (H : ℕ) (ps : List Position) : Prop := ∀ k∈fields ps, k<2^H

/-- Each stored metadata word decodes to exactly the original number. -/
theorem words_values (H : ℕ) (ps : List Position) (hf : Fits H ps) :
    (words H ps).map value = fields ps := by
  rw [words,List.map_map]
  apply List.map_congr_left (g := id) (l := fields ps) (by
    intro k hk
    simp [value_wordBits,word_val _ _ (hf k hk)]) |>.trans
  exact List.map_id _

theorem fields_length (ps : List Position) : (fields ps).length=1+3*ps.length := by
  have h : (ps.flatMap Position.fields).length=3*ps.length := by
    induction ps with
    | nil => rfl
    | cons x xs ih => simp [Position.fields,ih,Nat.mul_succ,Nat.add_comm]; omega
  simp [fields,h,Nat.add_comm]

/-- Exact delivery overhead for one site, including its empty-list encoding. -/
theorem bits_length (H : ℕ) (ps : List Position) : (bits H ps).length = H*(1+3*ps.length) := by
  simp [bits,words,List.length_flatten,List.map_map,Function.comp_def,List.map_const',
    fields_length,Nat.mul_comm]

/-- Reserving a common body capacity and a common bound on the number of marked
positions yields a finite fixed delivery width independent of the chosen profile. -/
theorem description_cap (H bodyCap maxMarked : ℕ) (body : List Bool) (ps : List Position)
    (hbody : body.length≤bodyCap) (hmarked : ps.length ≤ maxMarked) :
    H+body.length+(bits H ps).length ≤ H+bodyCap+H*(1+3*maxMarked) := by
  rw [bits_length]
  exact Nat.add_le_add (Nat.add_le_add_left hbody H) (Nat.mul_le_mul_left H (by omega))

private theorem bitsAt_of_values {w : ℕ} (m : Memory w) (p : ℕ) (xs : List Bool)
    (h : ∀ j, (hj : j<xs.length) → (m (p+j)).val=xs[j].toNat) : DiagonalTallyBits.BitsAt m p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨?_,ih (p+1) ?_⟩
    · have hh := h 0 (by simp)
      rw [Nat.add_zero] at hh
      exact hh
    intro j hj
    have a := h j.succ (by simpa using hj)
    rw [List.getElem_cons_succ] at a
    simpa only [Nat.add_assoc,Nat.add_comm 1 j] using a

/-- Reading a flat bit string as an ordered list of fields loses neither addresses nor bits. -/
theorem wordsAt_of_flat {w : ℕ} (m : Memory w) (p : ℕ) (xs : List (List Bool))
    (h : ∀ j, (hj : j<xs.flatten.length) → (m (p+j)).val=xs.flatten[j].toNat) :
    DiagonalTallyBits.WordsAt m p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons b bs ih =>
    simp only [List.flatten_cons,List.length_append] at h
    refine ⟨bitsAt_of_values m p b ?_,ih (p+b.length) ?_⟩
    · intro j hj
      have hh := h j (by omega)
      simpa [List.getElem_append_left hj] using hh
    · intro j hj
      have hh := h (b.length+j) (by omega)
      simpa [List.getElem_append_right (by omega : b.length ≤ b.length+j),Nat.add_assoc] using hh

/-- The genuine delivered site string supplies exactly these field words at its
profile-independent offset, while retaining the opaque box's original bytes. -/
theorem delivered_words {description w : ℕ} (m : Memory w) (slot H capacity : ℕ)
    (fs : List CellSparse.Factor) (ps : List Position)
    (hbox : (CellSparse.Packet.Source.boxBody fs).length≤capacity)
    (hsize : H+capacity+(bits H ps).length≤description)
    (received : ∀ j : Fin description, (m (slot+j.val)).val=
      (CellSparse.Packet.Source.siteWithTally H capacity fs (bits H ps) j).toNat) :
    DiagonalTallyBits.WordsAt m (slot+H+capacity) (words H ps) := by
  have tail := (CellSparse.Packet.Source.siteWithTally_read (fun a => (m a).val) slot H capacity fs
    (bits H ps) hbox hsize received).2
  apply wordsAt_of_flat
  intro j hj
  simpa only [bits,Nat.add_assoc] using tail ⟨j,hj⟩

end TallySidecar

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallySidecarDecode
section
/-! # Native decoding of the delivered weighted-site directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TallySidecar

open VPVNP.BurstRAM VPVNP.TapeWord RoutingISA DiagonalResidueRAM DiagonalTallyBits

/-- The first field is the number of marked positions. The raw start, width, and
packed destination are passed by the bundle traversal in registers 16, 17 and 20. -/
def headerSetup : Code := .block [.copy 50 16,.constant 51 1,.copy 52 17,.copy 53 20,.constant 63 1]

/-- Compute the number of subsequent fields by reading the actual packed count. -/
def rowsSetup : Code := .block [.load 51 20,.constant 58 3,.binary .mul 51 51 58]

/-- Decode the count, then the indicated number of three-field rows. -/
def decode : Code := .block [headerSetup,pack,rowsSetup,pack]

/-- Decoding the literal string writes exactly the packed count and metadata fields.
Every other register below 40 is available to the surrounding bundle traversal. -/
theorem decode_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (p d H : ℕ) (ps : List Position)
    (hp : (s 16).val=p) (hh : (s 17).val=H) (hd : (s 20).val=d)
    (hw : H ≤ w) (room : 3<2^w)
    (hfit : p+(1+3*ps.length)*H<2^w) (hdest : d+(1+3*ps.length)<2^w)
    (sep : p+(1+3*ps.length)*H ≤ d ∨ d+(1+3*ps.length) ≤ p)
    (valid : Fits H ps) (raw : WordsAt m p (words H ps)) :
    ∃ es t, Runs pub mac decode s m es t (outputMemory m d (words H ps)) ∧
      traceCost es ≤ headerSetup.slots + DiagonalTallyBits.ticks 1 H + rowsSetup.slots + DiagonalTallyBits.ticks (3*ps.length) H ∧
      (∀ j : Reg, j.val<40 → t j=s j) ∧ (t 53).val=d+1+3*ps.length := by
  let head := wordBits (word H ps.length)
  let rest := (ps.flatMap Position.fields).map (fun k => wordBits (word H k))
  have hwords : words H ps=head::rest := rfl
  have hlen : rest.length=3*ps.length := by
    have e := fields_length ps
    simp only [fields,List.length_cons] at e
    simp only [rest,List.length_map]
    omega
  have headLen : head.length=H := by simp [head]
  have allLen : ∀ b∈rest,b.length=H := by
    intro b hb
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hb
    simp
  have headVal : value head=ps.length := by
    simp [head,value_wordBits,word_val H ps.length (valid ps.length (by simp [fields]))]
  rw [hwords] at raw ⊢
  have raw₁ : WordsAt m p [head] := ⟨raw.1,trivial⟩
  have raw₂ : WordsAt m (p+H) rest := headLen ▸ raw.2
  have space₁ : p+H<2^w := by simp only [Nat.add_mul,Nat.one_mul] at hfit; omega
  have hwpos : w≠0 := by rintro rfl; simp at room
  have lowScratch (j : Reg) (hj : j.val<40) : j∉scratch := by
    intro hin
    have lb : ∀ x∈scratch, 40 ≤ x.val := by decide
    have := lb j hin
    omega
  have safe : headerSetup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp [headerSetup,Code.block,Code.safeReadOnly,hwpos]
  obtain ⟨a,s₁,r₁,c₁,e₁⟩ := headerSetup.runReadOnly pub mac m s safe
  have state₁ : (s₁ 50).val=p ∧ (s₁ 53).val=d ∧ (s₁ 51).val=1 ∧
      (s₁ 52).val=H ∧ (s₁ 63).val=1 := by
    change readings s₁ 50=p ∧ readings s₁ 53=d ∧ readings s₁ 51=1 ∧
      readings s₁ 52=H ∧ readings s₁ 63=1
    rw [e₁]
    simp [headerSetup,Code.block,Code.evalNat,readings,Function.update,hp,hh,hd]
  obtain ⟨sp,sd,sc,sw,sone⟩ := state₁
  have sep₁ : p+H ≤ d ∨ d+1 ≤ p := by simp only [Nat.add_mul,Nat.one_mul] at sep; omega
  obtain ⟨b,s₂,r₂,cb,pr₂,sp₂,sd₂⟩ := pack_runs pub mac s₁ m [head] sp sd sc sw sone hw
    (by simpa using headLen) (by simpa using space₁) (by simp; omega) (by simpa using sep₁) raw₁
  let m₂ := outputMemory m d [head]
  have val₂ : (m₂ d).val=ps.length := by
    have e := outputMemory_word_val m d [head] 0 (by simp) (by simpa using headLen.trans_le hw)
    simpa [headVal] using e
  have below₁ (j : Reg) (hj : j.val<40) : s₁ j=s j := Fin.ext ((congrFun e₁ j).trans
    (headerSetup.evalNat_protected _ _ _ (show headerSetup.protects 40 = true by decide) _ hj))
  have below₂ (j : Reg) (hj : j.val<40) : s₂ j=s j := (pr₂ j (lowScratch j hj)).trans (below₁ j hj)
  have d₂ : (s₂ 20).val=d := (congrArg Fin.val (below₂ 20 (by decide))).trans hd
  have safe₂ : rowsSetup.safeReadOnly w (readings pub) (readings m₂) (readings s₂) := by
    simp [rowsSetup,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,readings,
      addressOpFits,d₂,val₂]
    omega
  obtain ⟨c,s₃,r₃,c₃,e₃⟩ := rowsSetup.runReadOnly pub mac m₂ s₂ safe₂
  have state₃ : (s₃ 50).val=p+H ∧ (s₃ 53).val=d+1 ∧ (s₃ 51).val=rest.length ∧
      (s₃ 52).val=H ∧ (s₃ 63).val=1 := by
    have sw₂ := (congrArg Fin.val (pr₂ 52 (by decide))).trans sw
    have one₂ := (congrArg Fin.val (pr₂ 63 (by decide))).trans sone
    change readings s₃ 50=p+H ∧ readings s₃ 53=d+1 ∧ readings s₃ 51=rest.length ∧
      readings s₃ 52=H ∧ readings s₃ 63=1
    rw [e₃]
    simp [rowsSetup,Code.block,Code.evalNat,Function.update,readings,addressOp,d₂,val₂,hlen,
      sw₂,one₂, Nat.mul_comm] at ⊢
    simpa using And.intro sp₂ sd₂
  have sep₂ : p+H+rest.length*H ≤ d+1 ∨ d+1+rest.length ≤ p+H := by
    rw [hlen]
    simp only [Nat.add_mul,Nat.one_mul] at sep
    omega
  have raw' : WordsAt m₂ (p+H) rest := words_congr m m₂ (p+H) H rest raw₂ allLen (by
    intro j hj hlo
    apply outputMemory_outside
    rw [hlen] at hlo
    simp only [Nat.add_mul,Nat.one_mul] at sep
    simp; omega)
  obtain ⟨sp₃,sd₃,sc₃,sw₃,one₃⟩ := state₃
  obtain ⟨e,t,r₄,ce,pr₄,_,dt⟩ := pack_runs pub mac s₃ m₂ rest sp₃ sd₃ sc₃ sw₃ one₃ hw allLen
    (by rw [hlen]; simpa [Nat.add_mul,Nat.add_assoc] using hfit)
    (by rw [hlen]; omega) sep₂ raw'
  have run := r₁.seq (r₂.seq (r₃.seq r₄))
  refine ⟨_,t,run,?_,?_,by simpa only [hlen] using dt⟩
  · have cb' := (DiagonalTallyRAM.ordinary_cost (show DiagonalTallyRAM.ordinary pack=true by decide) r₂).trans cb.1
    have ce' := (DiagonalTallyRAM.ordinary_cost (show DiagonalTallyRAM.ordinary pack=true by decide) r₄).trans ce.1
    simp only [List.length_singleton,hlen] at cb' ce'
    unfold traceCost
    simp only [VPVNP.RAMBuckets.cost_append]
    change traceCost a+(traceCost b+(traceCost c+traceCost e)) ≤ _
    omega
  · intro j hj
    have outside := lowScratch j hj
    exact (pr₄ j outside).trans ((Fin.ext ((congrFun e₃ j).trans
      (rowsSetup.evalNat_protected _ _ _ (show rowsSetup.protects 40=true by decide) _ hj))).trans (below₂ j hj))

end TallySidecar

end BorderVNP
end Computability
end OAI
end
end
end

-- CLEAN MODULE OAI.Compact.P079
section


-- ORIGINAL MODULE OAI.Fused.B0314ba
section


-- SOURCE OAI.Computability.BorderVNP.PackedPoolCircuit
section
/-! # Computing simultaneous seed pool sizes

The incoming widths of the permuted direction bins determine the number of whole crossing
blocks available at a seed. This circuit computes the minimum, integer quotient and common
width on the same binary representation as the sparse histogram and clipping passes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PoolCircuit

open VPVNP.VerifierNetwork ParseBatchSort Word Shortening.SeedIntervals
open scoped Classical

private def minimumExpr {D : ℕ} [NeZero D] : List (Fin D) → WidthExpr (Fin D)
  | [] => .field 0
  | i :: rest => .binary .minimum (.field i) (minimumExpr rest)

private theorem minimum_lower {D : ℕ} [NeZero D] (x : Fin D → ℕ) (a : ℕ)
    (h : ∀ i, a ≤ x i) (is : List (Fin D)) : a ≤ (minimumExpr is).eval x := by
  induction is with
  | nil => exact h 0
  | cons i is ih => exact le_min (h i) ih

private theorem minimum_upper {D : ℕ} [NeZero D] (x : Fin D → ℕ) {i : Fin D}
    {is : List (Fin D)} (h : i ∈ is) : (minimumExpr is).eval x ≤ x i := by
  induction is with
  | nil => simp at h
  | cons j is ih =>
    rcases List.mem_cons.mp h with rfl | hi
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hi)

private theorem least_le {D : ℕ} [NeZero D] (x : Fin D → ℕ) (i : Fin D) :
    Epoch.leastCount x ≤ x i :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem x (Finset.mem_univ i))

private theorem least_attained {D : ℕ} [NeZero D] (x : Fin D → ℕ) :
    ∃ i, x i = Epoch.leastCount x := by
  classical
  obtain ⟨i, _, h⟩ := Finset.mem_image.mp
    (Finset.min'_mem _ (Finset.univ_nonempty.image x))
  exact ⟨i,h⟩

private theorem minimum_eq {D : ℕ} [NeZero D] (x : Fin D → ℕ) :
    (minimumExpr (List.finRange D)).eval x = Epoch.leastCount x := by
  obtain ⟨i,hi⟩ := least_attained x
  exact le_antisymm (hi ▸ minimum_upper x (List.mem_finRange i))
    (minimum_lower x _ (least_le x) _)

private theorem least_div {D : ℕ} [NeZero D] (x : Fin D → ℕ) (k : ℕ) :
    Epoch.leastCount (fun i => x i / k) = Epoch.leastCount x / k := by
  obtain ⟨i,hi⟩ := least_attained x
  obtain ⟨j,hj⟩ := least_attained (fun i => x i / k)
  exact le_antisymm (by simpa only [hi] using least_le (fun i => x i / k) i)
    (by rw [← hj]; exact Nat.div_le_div_right (least_le x j))

private theorem minimum_fits {D : ℕ} [NeZero D] (w : ℕ) (x : Fin D → ℕ)
    (h : ∀ i, x i < 2^w) (is : List (Fin D)) : (minimumExpr is).Fits w x := by
  induction is with
  | nil => exact h 0
  | cons i is ih => exact ⟨h i, ih, (min_le_left _ _).trans_lt (h i)⟩

/-- Public expression for multiplication by a fixed small layout constant. -/
def scaleExpr {I : Type*} (i : I) : ℕ → WidthExpr I
  | 0 => .const 0
  | k+1 => .binary .add (scaleExpr i k) (.field i)

/-- Scaling reads one field and returns its full natural multiple. -/
theorem scale_eval {I : Type*} (x : I → ℕ) (i : I) (k : ℕ) :
    (scaleExpr i k).eval x = k*x i := by
  induction k with
  | zero => simp [scaleExpr,WidthExpr.eval]
  | succ k ih => simp [scaleExpr,WidthExpr.eval,Op.apply,ih,Nat.succ_mul]

/-- Every intermediate multiple fits whenever the field and final product fit. -/
theorem scale_fits {I : Type*} (w : ℕ) (x : I → ℕ) (i : I) (k : ℕ)
    (h : x i < 2^w) (hk : k*x i < 2^w) : (scaleExpr i k).Fits w x := by
  induction k with
  | zero => exact Nat.two_pow_pos _
  | succ k ih =>
    rw [Nat.succ_mul] at hk
    exact ⟨ih (by omega), h, by simpa only [Op.apply, WidthExpr.eval, scale_eval] using hk⟩

/-- The first word is the actual profile multiplicity and the second is the width selected
in each direction. The polynomial depends only on the fixed crossing dimension and block
width. -/
theorem seed_frames (D m : ℕ) [NeZero D] (hm : 0 < m) :
    ∃ C e : ℕ, ∀ w, ∃ f : Frame (Fin D × Fin w) (Fin w ⊕ Fin w),
      f.size ≤ C*(w+1)^e ∧ ∀ x : Fin D × Fin w → Bool,
        let cnt := fun i => value (fun j => x (i,j))
        let b := Epoch.leastCount (fun i => cnt i / D) / m
        value (f.eval x ∘ Sum.inl) = b ∧ value (f.eval x ∘ Sum.inr) = b*m := by
  obtain ⟨c,e,hd⟩ := fixed_division_frames (D*m) (Nat.mul_pos (NeZero.pos _) hm)
  let q := minimumExpr (List.finRange D)
  let s := scaleExpr () m
  let constant := (q.nodes + s.nodes) * 100 + c
  refine ⟨constant, max 2 e, fun w => ?_⟩
  obtain ⟨div, hc, hv⟩ := hd w
  let mult := (s.frame w).subst (Frame.initial (fun i : Unit × Fin w => i.2))
  let both := Crossing.parallelFrame (Frame.initial (id : Fin w → Fin w)) mult
  let result := both.subst (div.subst (q.frame w))
  refine ⟨result, ?_, fun x => ?_⟩
  · simp only [result, Frame.subst_size, both, Crossing.parallelFrame_size, mult,
      Frame.initial_size, zero_add]

    have h₂ : (w+1)^2 ≤ (w+1)^(max 2 e) := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have he : (w+1)^e ≤ (w+1)^(max 2 e) := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have hq := (q.frame_size w).trans (Nat.mul_le_mul_left q.nodes (Nat.mul_le_mul_left 100 h₂))
    have hs := (s.frame_size w).trans (Nat.mul_le_mul_left s.nodes (Nat.mul_le_mul_left 100 h₂))
    have hdiv := hc.trans (Nat.mul_le_mul_left c he)
    dsimp [constant]
    nlinarith only [hq,hs,hdiv]
  · let cnt := fun i => value (fun j => x (i,j))
    let y := (div.subst (q.frame w)).eval x
    let b := Epoch.leastCount (fun i => cnt i / D) / m
    have hq : value ((q.frame w).eval x) = Epoch.leastCount cnt :=
      (q.frame_value w x (minimum_fits w cnt (fun i => value_lt _) _)).trans (minimum_eq cnt)
    have hy : value y = b := by
      have hfun : y = div.eval ((q.frame w).eval x) := funext fun j => Frame.subst_eval _ _ _ _
      rw [hfun,hv,hq]
      simp only [b,least_div,Nat.div_div_eq_div_mul]
    have hb : b*m < 2^w := (Nat.div_mul_le_self _ _).trans_lt
      ((least_le (fun i => cnt i / D) 0).trans_lt ((Nat.div_le_self _ _).trans_lt (value_lt _)))
    let z := fun i : Unit × Fin w => y i.2
    have hsz : s.Fits w (fun u => value (fun j => z (u,j))) :=
      scale_fits w _ () m (value_lt _) (by change m * value y < 2^w; rw [hy,Nat.mul_comm]; exact hb)
    have hleft : result.eval x ∘ Sum.inl = y := by
      funext j
      simp [result, both, y, Frame.subst_eval, Crossing.parallelFrame_eval_inl]
    have hright : result.eval x ∘ Sum.inr = (s.frame w).eval z := by
      funext j
      simp only [Function.comp_apply,result,Frame.subst_eval,both,Crossing.parallelFrame_eval_inr,
        mult]
      congr 1
      funext i
      simp [z,y]
    refine ⟨hleft ▸ hy, ?_⟩
    rw [hright, s.frame_value w z hsz, scale_eval]
    change m * value y = b*m
    rw [hy,Nat.mul_comm]

end Packing.PoolCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedPoolWords
section
/-! # The public bin directory for one simultaneous replacement

The prior scan supplies one binary population at every bin. Permuted counts are shared
between the computations of all direction pools, and each seed's block number and width
are retained once. Reading the width of the inverse seed permutation gives the prefix to
take at the corresponding direction of an old bin.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PoolCircuit

open VPVNP.VerifierNetwork ParseBatchSort Shortening.SeedIntervals
open scoped Classical

/-- Repeat a single Boolean fragment at a fixed array of input wire maps, sharing all
earlier gates and retaining each row of outputs. -/
theorem copies {I O σ A : Type*} [Fintype I] [Fintype O] [Fintype σ] [Fintype A]
    (f : Frame I O) (pins : A → I → σ) :
    ∃ joint : Frame σ (A × O), joint.size ≤ 1 + Fintype.card A * f.size ∧
      ∀ x a j, joint.eval x (a,j) = f.eval (x ∘ pins a) j := by
  let row (a : A) := f.subst (Frame.initial (pins a))
  obtain ⟨g,hg,he⟩ := Crossing.exists_parallelFrames row
  refine ⟨g.select (fun p => ⟨p.1,p.2⟩),?_,?_⟩
  · simpa [row] using hg
  · intro x a j
    rw [Frame.select_eval,he,Frame.subst_eval]
    congr 1
    funext i
    simp [Function.comp_apply]

/-- Count, direction-pool width, number of blocks, common seed width, and the selected
prefix for each direction in an old bin. -/
abbrev LocalWord (D : ℕ) := Fin 4 ⊕ Fin D

/-- Numerical values of the public words of the actual geometric allocator. -/
noncomputable def localWord {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ}
    (N : Crossing.Network D P bits) {A : Type} (bin : N.Edge → Option A)
    (perm : Fin D → Equiv.Perm A) (m : ℕ) (a : A) : LocalWord D → ℕ :=
  Sum.elim ![count N bin a, count N bin a / D, blocks N bin perm m a, common N bin perm m a]
    (take N bin perm m a)

/-- All bin records are computed by one DAG of linear size in the number of bins and
polynomial size in the binary word width. Every output denotes the actual geometric quantity. -/
theorem directory_frames (D m : ℕ) [NeZero D] (hm : 0 < m) :
    ∃ C e : ℕ, ∀ w {A : Type} [Fintype A] (perm : Fin D → Equiv.Perm A),
      ∃ f : Frame (A × Fin w) (A × LocalWord D × Fin w),
        f.size ≤ 2 + Fintype.card A * (C*(w+1)^e) ∧
        ∀ {P : Type*} {bits : P → ℕ} (N : Crossing.Network D P bits)
          (bin : N.Edge → Option A) (x : A × Fin w → Bool),
          (∀ a, value (fun j => x (a,j)) = count N bin a) →
          ∀ a f', value (fun j => f.eval x (a,f',j)) = localWord N bin perm m a f' := by
  obtain ⟨C,e, hs⟩ := seed_frames D m hm
  obtain ⟨C',e', hq⟩ := fixed_division_frames D (NeZero.pos _)
  refine ⟨C'+C,max e e',fun w A _ perm => ?_⟩
  obtain ⟨s,sc,se⟩ := hs w
  obtain ⟨d,dc,de⟩ := hq w
  obtain ⟨seeds,hsize,hseed⟩ := copies s (fun (a : A) (i : Fin D × Fin w) => (perm i.1 a,i.2))
  obtain ⟨pools,psize,hpool⟩ := copies d (fun (a : A) (j : Fin w) => (a,j))
  let raw := Crossing.parallelFrame (Frame.initial (id : A × Fin w → _))
    (Crossing.parallelFrame pools seeds)
  let pins : A × LocalWord D × Fin w → (A × Fin w) ⊕ ((A × Fin w) ⊕ (A × (Fin w ⊕ Fin w))) :=
    fun ⟨a,word,j⟩ => word.elim
      (fun k => ![Sum.inl (a,j), Sum.inr (.inl (a,j)),
        Sum.inr (.inr (a,.inl j)), Sum.inr (.inr (a,.inr j))] k)
      (fun i => Sum.inr (.inr ((perm i).symm a,.inr j)))
  refine ⟨raw.select pins,?_,?_⟩
  · have p : (w+1)^e ≤ (w+1)^(max e e') := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have p' : (w+1)^e' ≤ (w+1)^(max e e') := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have h1 := sc.trans (Nat.mul_le_mul_left C p)
    have h2 := dc.trans (Nat.mul_le_mul_left C' p')
    simp only [Frame.select_size,raw,Crossing.parallelFrame_size,Frame.initial_size,zero_add]
    calc
      _ ≤ (1 + Fintype.card A * (C' * (w+1)^(max e e'))) +
        (1 + Fintype.card A * (C * (w+1)^(max e e'))) :=
        Nat.add_le_add (psize.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h2) _))
          (hsize.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h1) _))
      _ = _ := by ring
  · intro P bits N bin x hx a k
    have hbs (a : A) :
        value (fun j => seeds.eval x (a,.inl j)) = blocks N bin perm m a ∧
        value (fun j => seeds.eval x (a,.inr j)) = common N bin perm m a := by
      simp only [hseed, Function.comp_def]
      simpa only [Function.comp_def,hx,blocks,common] using
        se (fun p => x (perm p.1 a,p.2))
    have hp (a : A) : value (fun j => pools.eval x (a,j)) = count N bin a / D := by
      simp only [hpool, Function.comp_def]
      simpa only [Function.comp_apply, hx] using de (fun j => x (a,j))
    cases k with
    | inr i =>
      simpa [pins,raw,localWord,take] using (hbs ((perm i).symm a)).2
    | inl i =>
      fin_cases i
      · simpa [pins,raw,localWord] using hx a
      · simpa [pins,raw,localWord] using hp a
      · simpa [pins,raw,localWord] using (hbs a).1
      · simpa [pins,raw,localWord] using (hbs a).2

end Packing.PoolCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankCircuit
section
/-! # Writing the public cable rectangle for each paid profile bank

Only the three cable-width formulas depend on the matched size and histogram.
The row number and both site names are fixed arithmetic addresses in the rectangles
reserved by the combining step. All four columns are emitted on the same Boolean frame.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCircuit

open Word ParseBatchSort VPVNP.VerifierNetwork Shortening Shortening.StaticRows

/-- The four word columns of a bank cable in the public directory. -/
inductive Column where
  | row | source | destination | width
  deriving DecidableEq

instance : Fintype Column :=
  ⟨{.row,.source,.destination,.width}, by intro c; cases c <;> simp⟩

variable {D m : ℕ} {K : Type*} [Field K] (e : Crossing.PaidIdentity K D m)

/-- Input field and fixed multiplier for a cable-width computation. The absent field
is the number of matched blocks; a present field is a particular histogram count. -/
def operand : TemplateEdge e → Option (Fin e.count) × ℕ
  | .inl _ => (none,Nat.clog 2 e.count)
  | .inr (.inl (a,_)) => (some a,m)
  | .inr (.inr ⟨a,z⟩) => (some a,(e.net a).width z)

variable {A : Type*} (seed : A → ℕ) (oldSites oldEdges : ℕ)

noncomputable def siteAddress (a : A) (v : TemplateSite e) : ℕ :=
  oldSites + ((Fintype.equivFin (TemplateSite e) v).val + Fintype.card (TemplateSite e) * seed a)

noncomputable def edgeAddress (a : A) (u : TemplateEdge e) : ℕ :=
  let r := oldEdges * (2*D+1)
  (r+r) + (r + ((Fintype.equivFin (TemplateEdge e) u).val + Fintype.card (TemplateEdge e)*seed a))

/-- The public name, endpoints and width of one bank edge. -/
noncomputable def read (a : A) (u : TemplateEdge e) (fields : Option (Fin e.count) → ℕ) : Column → ℕ
  | .row => edgeAddress e seed oldEdges a u
  | .source => siteAddress e seed oldSites a (templateSrc e u)
  | .destination => siteAddress e seed oldSites a (templateDst e u)
  | .width => templateWidth e (fields none) (fun t => fields (some t)) u

noncomputable def expression (a : A) (u : TemplateEdge e) : Column → WidthExpr (Option (Fin e.count))
  | .row => .const (edgeAddress e seed oldEdges a u)
  | .source => .const (siteAddress e seed oldSites a (templateSrc e u))
  | .destination => .const (siteAddress e seed oldSites a (templateDst e u))
  | .width => PoolCircuit.scaleExpr (operand e u).1 (operand e u).2

private theorem product_width (u : TemplateEdge e) (x : Option (Fin e.count) → ℕ) :
    (operand e u).2 * x (operand e u).1 = templateWidth e (x none) (fun t => x (some t)) u := by
  rcases u with _ | ⟨_,_⟩ | ⟨_,_⟩ <;> exact Nat.mul_comm _ _

private theorem expression_eval (a : A) (u : TemplateEdge e) (c : Column) (x : Option (Fin e.count) → ℕ) :
    (expression e seed oldSites oldEdges a u c).eval x = read e seed oldSites oldEdges a u x c := by
  cases c <;> first | rfl | exact (PoolCircuit.scale_eval _ _ _).trans (product_width e u x)

private theorem expression_fits (a : A) (u : TemplateEdge e) (c : Column) (w : ℕ)
    (x : Option (Fin e.count) → ℕ) (hx : ∀ i, x i < 2^w) (hc : read e seed oldSites oldEdges a u x c < 2^w) :
    (expression e seed oldSites oldEdges a u c).Fits w x := by
  cases c <;> first | exact hc | exact PoolCircuit.scale_fits w x _ _ (hx _) ((product_width e u x).trans_lt hc)

/-- Static bound for the arithmetic expression of each output column. -/
def nodeBudget (u : TemplateEdge e) : ℕ :=
  (PoolCircuit.scaleExpr (operand e u).1 (operand e u).2).nodes + 1

private theorem expression_nodes (a : A) (u : TemplateEdge e) (c : Column) :
    (expression e seed oldSites oldEdges a u c).nodes ≤ nodeBudget e u := by
  cases c <;> dsimp only [expression,nodeBudget,WidthExpr.nodes] <;> omega

/-- All seeds share the producing frame. Its gates are paid once, and the remaining
gate count is linear in the number of seeds and quadratic in the binary word width.
The coefficient is determined by the fixed paid identity. -/
theorem exists_bankFrame [Fintype A] {σ : Type*} [Fintype σ] (w : ℕ)
    (source : Frame σ (A × Option (Fin e.count) × Fin w)) :
    ∃ f : Frame σ (A × TemplateEdge e × Column × Fin w),
      f.size ≤ source.size + 1 + Fintype.card A *
        (4 * (∑ u : TemplateEdge e, nodeBudget e u) * (100*(w+1)^2)) ∧
      ∀ (x : σ → Bool) (a : A) (u : TemplateEdge e) (c : Column),
        let fields := fun i => value (fun j => source.eval x (a,i,j))
        read e seed oldSites oldEdges a u fields c < 2^w →
        value (fun j => f.eval x (a,u,c,j)) = read e seed oldSites oldEdges a u fields c := by
  classical
  let localFrame (t : A × TemplateEdge e × Column) :=
    ((expression e seed oldSites oldEdges t.1 t.2.1 t.2.2).frame w).subst
      (Frame.initial (fun i : Option (Fin e.count) × Fin w => (t.1,i)))
  obtain ⟨joint,hs,he⟩ := Crossing.exists_parallelFrames localFrame
  let pins (i : A × TemplateEdge e × Column × Fin w) : Σ _ : A × TemplateEdge e × Column, Fin w :=
    ⟨(i.1,i.2.1,i.2.2.1),i.2.2.2⟩
  refine ⟨(joint.select pins).subst source, ?_, ?_⟩
  · have hl (t : A × TemplateEdge e × Column) : (localFrame t).size ≤ nodeBudget e t.2.1 * (100*(w+1)^2) := by
      simp only [localFrame,Frame.subst_size,Frame.initial_size,zero_add]
      exact ((expression e seed oldSites oldEdges t.1 t.2.1 t.2.2).frame_size w).trans
        (Nat.mul_le_mul_right _ (expression_nodes e seed oldSites oldEdges _ _ _))
    have hcard : Fintype.card Column = 4 := by decide
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun t _ => hl t)
    have hreshape : (∑ t : A × TemplateEdge e × Column, nodeBudget e t.2.1 * (100*(w+1)^2)) =
        Fintype.card A * (4 * (∑ u : TemplateEdge e, nodeBudget e u) * (100*(w+1)^2)) := by
      simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,hcard,nsmul_eq_mul]
      rw [← Finset.mul_sum, ← Finset.sum_mul, Nat.mul_assoc 4]
      simp
    rw [hreshape] at hsum
    simp only [Frame.subst_size,Frame.select_size]
    exact (Nat.add_le_add_left (hs.trans (Nat.add_le_add_left hsum 1)) _).trans_eq (by omega)
  · intro x a u c fields h
    let z := fun i : Option (Fin e.count) × Fin w => source.eval x (a,i)
    have hf : (expression e seed oldSites oldEdges a u c).Fits w fields :=
      expression_fits e seed oldSites oldEdges a u c w fields (fun _ => value_lt _) h
    have hx : (fun j => ((joint.select pins).subst source).eval x (a,u,c,j)) =
        ((expression e seed oldSites oldEdges a u c).frame w).eval z := by
      funext j
      simp [Frame.subst_eval,pins,he,localFrame,z]
      congr 1
      funext i
      simp
    rw [hx]
    exact ((expression e seed oldSites oldEdges a u c).frame_value w z hf).trans
      (expression_eval e seed oldSites oldEdges a u c fields)

end Packing.BankCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankBoxWords
section
/-! # Emitting the address words of repeated paid boxes

The finite one-copy identity fixes the row and lane order. Each nonconstant
operand of a staging or box record is an affine function of its term's public
histogram word. A shared Boolean frame supplies the operands for every seed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PaidBox

open Crossing Crossing.CellBox CellSparse Word ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

/-- Copy count, box base, or one source/destination base of a strided equality. -/
abbrev Operand (d : ℕ) := Option (Option (Fin d × Bool))

variable {n : ℕ} (w : Fin n → ℕ)

def affine : Operand (∑ r, w r) → Option (ℕ × ℕ)
  | none => none
  | some none => some (∑ r, w r, 0)
  | some (some (k,false)) =>
    let b := (finSigmaFinEquiv (n := w)).symm k
    some (start w b.1, b.2.val)
  | some (some (k,true)) => some (∑ r, w r, k.val)

/-- Natural values serialized into one site's public record operands. -/
def header (copies : ℕ) (h : Operand (∑ r, w r)) : ℕ :=
  match affine w h with
  | none => copies
  | some (s,k) => s*copies+k

/-- Dynamic base and count words, including the inert operands for a zero-copy
box, are bounded by the one-copy arity and the physical repeated width. -/
theorem header_le (copies : ℕ) (h : Operand (∑ r,w r)) :
    header w copies h ≤ copies + copies*(∑ r,w r) + ∑ r,w r := by
  rcases h with _ | (_ | ⟨k,b⟩)
  · simp only [header,affine]; omega
  · simp [header,affine,Nat.mul_comm copies]; omega
  · let z := (finSigmaFinEquiv (n := w)).symm k
    have hz : start w z.1 + z.2.val = k.val :=
      (finSigmaFinEquiv_apply (n := w) z).symm.trans
        (congrArg Fin.val ((finSigmaFinEquiv (n := w)).apply_symm_apply k))
    have hk := k.isLt
    cases b with
    | false =>
      change start w z.1 * copies + z.2.val ≤ _
      have hp := Nat.mul_le_mul_right copies (show start w z.1 ≤ ∑ r,w r by omega)
      rw [Nat.mul_comm (∑ r,w r)] at hp
      omega
    | true =>
      change (∑ r,w r)*copies + k.val ≤ _
      rw [Nat.mul_comm (∑ r,w r)]
      omega

/-- Decode emitted fields to the public records. All remaining operands come from
the fixed one-copy site, including the local directory ID and the two strides. -/
def decode (get : Operand (∑ r, w r) → ℕ) : List Record :=
  (List.ofFn (fun k : Fin (∑ r, w r) =>
    let b := (finSigmaFinEquiv (n := w)).symm k
    Record.equal (get none) 1 ⟨get (some (some (k,false))),w b.1,1⟩
      ⟨get (some (some (k,true))),∑ r, w r,1⟩)) ++
    [.box 0 (get (some none)) (get none) (∑ r, w r)]

variable {K : Type*} [Field K] {D m : ℕ} (e : PaidIdentity K D m)

/-- The emitted operands recover the entire public record list of the paid-term site. -/
theorem decode_header (pos : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site) (copies : ℕ) :
    let w := widths (e.net a) v
    decode w (header w copies) = (siteDirectory e pos a v copies).records := by
  dsimp only
  simp only [decode,header,affine,siteDirectory,stageRecords,src,stagePort,arity]
  simp only [Nat.mul_comm copies, Nat.add_zero]

def code (h : Operand (∑ r, w r)) : WidthExpr Unit :=
  match affine w h with
  | none => .field ()
  | some (s,k) => .binary .add (PoolCircuit.scaleExpr () s) (.const k)

private theorem code_eval (x : Unit → ℕ) (h : Operand (∑ r, w r)) :
    (code w h).eval x = header w (x ()) h := by
  cases ha : affine w h with
  | none => simp [code,header,ha,WidthExpr.eval]
  | some sk => rcases sk with ⟨s,k⟩; simp [code,header,ha,WidthExpr.eval,PoolCircuit.scale_eval,Op.apply]

private theorem code_fits (B : ℕ) (x : Unit → ℕ) (h : Operand (∑ r, w r))
    (hx : x () < 2^B) (hh : header w (x ()) h < 2^B) : (code w h).Fits B x := by
  cases ha : affine w h with
  | none => simpa only [code,ha,WidthExpr.Fits] using hx
  | some sk =>
    rcases sk with ⟨s,k⟩
    simp only [header,ha] at hh
    simp only [code,ha,WidthExpr.Fits]
    refine ⟨PoolCircuit.scale_fits _ _ _ _ hx (by omega), by omega, ?_⟩
    simpa only [Op.apply,PoolCircuit.scale_eval,WidthExpr.eval] using hh

/-- The fixed site/operand pins for a single seed. -/
abbrev Pin := Σ a : Fin e.count, Σ v : (e.net a).Site, Operand (arity e a v)

noncomputable def pinCode (u : Pin e) : WidthExpr Unit := code (widths (e.net u.1) u.2.1) u.2.2

/-- Total expression size per seed, determined by the fixed one-copy identity alone. -/
noncomputable def nodeBound := ∑ u : Pin e, (pinCode e u).nodes

/-- One Boolean frame writes all dynamic operands of the internal paid sites.
The gate bound is linear in the number of seeds and quadratic in the word width. -/
theorem exists_frame {S σ : Type*} [Fintype S] [Fintype σ] (B : ℕ)
    (source : Frame σ (S × Fin e.count × Fin B)) :
    ∃ f : Frame σ (S × Pin e × Fin B),
      f.size ≤ source.size + 1 + Fintype.card S * (nodeBound e * (100*(B+1)^2)) ∧
      ∀ x s (u : Pin e),
        let c := value (fun j => source.eval x (s,u.1,j))
        let h := header (widths (e.net u.1) u.2.1) c u.2.2
        h < 2^B → value (fun j => f.eval x (s,u,j)) = h := by
  classical
  let leaf (t : S × Pin e) := ((pinCode e t.2).frame B).subst
    (Frame.initial fun i : Unit × Fin B => (t.1,t.2.1,i.2))
  obtain ⟨joint,hs,he⟩ := Crossing.exists_parallelFrames leaf
  let pins (i : S × Pin e × Fin B) : Σ _ : S × Pin e, Fin B := ⟨(i.1,i.2.1),i.2.2⟩
  refine ⟨(joint.select pins).subst source, ?_, ?_⟩
  · have hl (p : S × Pin e) : (leaf p).size ≤ (pinCode e p.2).nodes * (100*(B+1)^2) := by
      simp only [leaf,Frame.subst_size,Frame.initial_size,zero_add]
      exact (pinCode e p.2).frame_size B
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun t _ => hl t)
    have htotal : (∑ p : S × Pin e, (pinCode e p.2).nodes * (100*(B+1)^2)) =
        Fintype.card S * (nodeBound e * (100*(B+1)^2)) := by
      simp [Fintype.sum_prod_type,nodeBound,Finset.sum_mul]
    rw [htotal] at hsum
    simp only [Frame.subst_size,Frame.select_size]
    exact (Nat.add_le_add_left (hs.trans (Nat.add_le_add_left hsum 1)) _).trans_eq (by omega)
  · intro x s u
    dsimp only
    intro hfit
    let z := fun i : Unit × Fin B => source.eval x (s,u.1,i.2)
    have hv : (fun j => ((joint.select pins).subst source).eval x (s,u,j)) =
        ((pinCode e u).frame B).eval z := by
      funext j
      simp [Frame.subst_eval,pins,he,leaf,z]
      congr 1
      funext k
      simp
    rw [hv]
    exact ((pinCode e u).frame_value B z
      (code_fits _ _ _ u.2.2 (value_lt _) hfit)).trans (code_eval _ _ _)

end Packing.PaidBox

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0315x0
section


-- SOURCE OAI.Computability.BorderVNP.PackedHistogram
section
/-! # Deterministic simultaneous weighted bucket queries

The first sort orders by address and source/query tag. The running total is
then copied beside its unique original ordinal, and the second sort returns
it to that ordinal. This is valid for repeated requests and empty buckets.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

open ParseBatchLookup ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork

variable {b k w : ℕ}

theorem restore {σ : Type*} [Fintype σ] (f : Frame σ (Pins b (w+b))) (x : σ → Bool)
    (π : Equiv.Perm (Fin (2^b))) (v : Fin (2^b) → Fin w → Bool)
    (hw : ∀ i j, f.eval x (i,j) = prepend ((numberWords b).symm (π i)) (v i) j)
    (i : Fin (2^b)) (d : Fin w) :
    (phases b le_rfl f).eval x (i,lowPin b d) = v (π.symm i) d := by
  obtain ⟨τ, ht⟩ := phases_order f x
  have get (l j) : (phases b le_rfl f).eval x (l,j) =
      prepend ((numberWords b).symm (π (τ l))) (v (τ l)) j := (ht l j).trans (hw _ _)
  have hmono : Monotone fun l => π (τ l) := by
    intro l m hlm
    have h := Nat.div_le_div_right (c := 2^w) (phases_monotone f x hlm)
    simp only [get, ordinal_of_return, value_encode] at h
    exact h
  have hid := (hmono.strictMono_of_injective (π.injective.comp τ.injective)).eq_id
  have hτ : τ i = π.symm i := π.eq_symm_apply.mpr (congrFun hid i)
  simpa only [prepend_low, hτ] using get i (lowPin b d)

/-- Under a per-bin capacity bound, each query in the original row order receives the
sum of all source weights at its address. Addresses and values may depend on input bits. -/
theorem frame_value (x : Raw b k w → Bool)
    (zero : ∀ u, isQuery x u = true → weightValue x u = 0)
    (fits : ∀ a, bucket (keyValue x) (weightValue x) a < 2^w)
    (i : Fin (2^b)) (query : isQuery x i = true) :
    value (fun j => (frame b k w).eval x (i,j)) =
      bucket (keyValue x) (weightValue x) (keyValue x i) := by
  let first := phases b le_rfl (expanded b k w)
  let s := first.eval x
  obtain ⟨π, hπ⟩ := phases_order (expanded b k w) x
  have wire (l j) : s (l,j) = rawWord x (π l) j := (hπ l j).trans (expanded_eval x _ _)
  let ks := PackedScan.read s (addressWires b k w)
  let ws := PackedScan.read s (weightWires b k w)
  let flag := isQuery x ∘ π
  have key (l : Fin (2^b)) : ks l.val = keyValue x (π l) := by
    simp [ks, PackedScan.read, addressWires, Function.comp_def, wire, rawWord, keyValue]
  have weight (l : Fin (2^b)) : ws l.val = weightValue x (π l) := by
    simp [ws, PackedScan.read, weightWires, Function.comp_def, wire, rawWord, weightValue]
  have order : Monotone (fun l : Fin (2^b) => 2*ks l.val + (flag l).toNat) := by
    intro l m hlm
    have h := Nat.div_le_div_right (c := 2^(w+b)) (phases_monotone (expanded b k w) x hlm)
    change value (fun j => s (l,j)) / 2^(w+b) ≤ value (fun j => s (m,j)) / 2^(w+b) at h
    simpa only [wire, rawWord, record, bits_key, key, keyValue, flag, Function.comp_apply] using h
  have bins (a : ℕ) : bucket (fun l : Fin (2^b) => ks l.val) (fun l => ws l.val) a =
      bucket (keyValue x) (weightValue x) a := by
    simpa only [Function.comp_def, key, weight] using bucket_perm (keyValue x) (weightValue x) π a
  have hf (j : ℕ) (hj : j < 2^b) : PackedScan.segmentTotal ks ws j < 2^w := by
    let l : Fin (2^b) := ⟨j,hj⟩
    have h := segment_le_bucket ks ws (key_mono _ flag order) l
    rw [bins] at h
    exact lt_of_le_of_lt h (fits _)
  let v := fun l : Fin (2^b) => fun d : Fin w => (totals b k w).eval s (l,d)
  have ret (l j) : (returnRows b k w).eval x (l,j) =
      prepend ((numberWords b).symm (π l)) (v l) j := by
    rw [returnRows, Frame.subst_eval, returnBlock_eval]
    change prepend (fun d => s (l,ordinalPin k w d)) (v l) j = _
    simp only [wire, rawWord, record_ordinal]
  have returned (j : Fin w) : (frame b k w).eval x (i,j) = v (π.symm i) j := by
    rw [frame, Frame.select_eval]
    exact restore _ x π v ret i j
  simp only [returned]
  change value (fun d => (PackedScan.scan _ _ _).eval s (π.symm i,d)) = _
  rw [PackedScan.scan_value _ _ _ s hf (π.symm i)]
  change PackedScan.segmentTotal ks ws (π.symm i).val = _
  have hq : flag (π.symm i) = true := by simpa [flag] using query
  have hz (l : Fin (2^b)) (hl : flag l = true) : ws l.val = 0 := (weight l).trans (zero _ hl)
  rw [segment_eq_bucket ks ws flag order hz _ hq, bins, key, π.apply_symm_apply]

end PackedHistogram

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistogramQueries
section
/-! # Padded layout for arbitrary source rows and sparse query ordinals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

open ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {U Q P σ : Type*} {b k w : ℕ}

/-- Physical lanes are source rows, query rows, and zero-weight padding. -/
abbrev Rows (U Q P : Type*) := U ⊕ (Q ⊕ P)

/-- Canonical padding to the first power of two accommodating both batches. -/
noncomputable def layout (U Q : Type*) [Fintype U] [Fintype Q] :
    let n := Fintype.card U + Fintype.card Q
    let b := Nat.clog 2 n
    Fin (2^b) ≃ Rows U Q (Fin (2^b-n)) := by
  dsimp only
  apply Fintype.equivOfCardEq
  simp only [Rows, Fintype.card_sum, Fintype.card_fin]
  have := Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card U + Fintype.card Q)
  omega

/-- Above zero rows the padded size is strictly less than twice the source plus query count. -/
theorem layout_size (U Q : Type*) [Fintype U] [Fintype Q] (h : 0 < Fintype.card U + Fintype.card Q) :
    2^(Nat.clog 2 (Fintype.card U + Fintype.card Q)) < 2*(Fintype.card U + Fintype.card Q) :=
  TeamSorting.padding_lt_twice h

/-- Raw row formulas for the two sorts. Source and query tags are hardwired. -/
def encode (e : Fin (2^b) ≃ Rows U Q P) (ks : U → Fin k → Expr σ) (vs : U → Fin w → Expr σ)
    (qs : Q → Fin k → Expr σ) (p : Raw b k w) : Expr σ :=
  match e p.1, p.2 with
  | .inl u, .inl j => ks u j
  | .inl u, .inr (.inr j) => vs u j
  | .inr (.inl q), .inl j => qs q j
  | .inr (.inl _), .inr (.inl _) => .const true
  | _, _ => .const false

/-- The bits fed into the raw sort-and-scan network. -/
def assignment (e : Fin (2^b) ≃ Rows U Q P) (ks : U → Fin k → Expr σ) (vs : U → Fin w → Expr σ)
    (qs : Q → Fin k → Expr σ) (x : σ → Bool) (p : Raw b k w) : Bool :=
  (encode e ks vs qs p).eval x

private theorem zeroValue : ∀ w, value (fun _ : Fin w => false) = 0
  | 0 => rfl
  | w+1 => by simp [value, zeroValue w]

private theorem key_source (e : Fin (2^b) ≃ Rows U Q P) (ks : U → Fin k → Expr σ)
    (vs : U → Fin w → Expr σ) (qs : Q → Fin k → Expr σ) (x : σ → Bool) (u : U) :
    keyValue (assignment e ks vs qs x) (e.symm (.inl u)) = wordValue x (ks u) := by
  simp [keyValue, assignment, encode, wordValue]

private theorem key_query (e : Fin (2^b) ≃ Rows U Q P) (ks : U → Fin k → Expr σ)
    (vs : U → Fin w → Expr σ) (qs : Q → Fin k → Expr σ) (x : σ → Bool) (q : Q) :
    keyValue (assignment e ks vs qs x) (e.symm (.inr (.inl q))) = wordValue x (qs q) := by
  simp [keyValue, assignment, encode, wordValue]

private theorem value_source (e : Fin (2^b) ≃ Rows U Q P) (ks : U → Fin k → Expr σ)
    (vs : U → Fin w → Expr σ) (qs : Q → Fin k → Expr σ) (x : σ → Bool) (u : U) :
    weightValue (assignment e ks vs qs x) (e.symm (.inl u)) = wordValue x (vs u) := by
  simp [weightValue, assignment, encode, wordValue]

private theorem value_other (e : Fin (2^b) ≃ Rows U Q P) (ks : U → Fin k → Expr σ)
    (vs : U → Fin w → Expr σ) (qs : Q → Fin k → Expr σ) (x : σ → Bool) (o : Q ⊕ P) :
    weightValue (assignment e ks vs qs x) (e.symm (.inr o)) = 0 := by
  cases o <;> simp [weightValue, assignment, encode, StatementCircuit.Expr.eval, zeroValue]

variable [Fintype U] [Fintype Q] [Fintype P]

private theorem assignment_bucket (e : Fin (2^b) ≃ Rows U Q P) (ks : U → Fin k → Expr σ)
    (vs : U → Fin w → Expr σ) (qs : Q → Fin k → Expr σ) (x : σ → Bool) (a : ℕ) :
    bucket (keyValue (assignment e ks vs qs x)) (weightValue (assignment e ks vs qs x)) a =
      ∑ u, if wordValue x (ks u) = a then wordValue x (vs u) else 0 := by
  classical
  unfold bucket
  rw [← e.symm.sum_comp (fun i => if keyValue (assignment e ks vs qs x) i = a then
    weightValue (assignment e ks vs qs x) i else 0), Fintype.sum_sum_type]
  simp [key_source, value_source, value_other]

variable [Fintype σ]

/-- Batch weighted bucket queries from arbitrary field formulas. Substitution can feed the pins
from an earlier shared circuit. -/
noncomputable def queries (e : Fin (2^b) ≃ Rows U Q P) (ks : U → Fin k → Expr σ)
    (vs : U → Fin w → Expr σ) (qs : Q → Fin k → Expr σ) : Frame σ (Q × Fin w) :=
  ((frame b k w).subst ((Frame.initial id).step (encode e ks vs qs))).select
    fun qj => (e.symm (.inr (.inl qj.1)),qj.2)

/-- Every request reads exactly the sum of source rows at its key. -/
theorem queries_value (e : Fin (2^b) ≃ Rows U Q P) (ks : U → Fin k → Expr σ)
    (vs : U → Fin w → Expr σ) (qs : Q → Fin k → Expr σ) (x : σ → Bool)
    (fits : ∀ a, (∑ u, if wordValue x (ks u) = a then wordValue x (vs u) else 0) < 2^w) (q : Q) :
    value (fun j => (queries e ks vs qs).eval x (q,j)) =
      ∑ u, if wordValue x (ks u) = wordValue x (qs q) then wordValue x (vs u) else 0 := by
  let z := assignment e ks vs qs x
  have he : ((Frame.initial id).step (encode e ks vs qs)).eval x = z := by
    have hid : (Frame.initial (id : σ → σ)).eval x = x := funext fun i => Frame.initial_eval id x i
    funext p
    simp [z, assignment, hid]
  have hq : isQuery z (e.symm (.inr (.inl q))) = true := by simp [z, isQuery, assignment, encode, StatementCircuit.Expr.eval]
  have hz (l) (hl : isQuery z l = true) : weightValue z l = 0 := by
    obtain ⟨o,rfl⟩ := e.symm.surjective l
    rcases o with u | v
    · simp [z, isQuery, assignment, encode, StatementCircuit.Expr.eval] at hl
    · exact value_other _ _ _ _ _ v
  have hf a : bucket (keyValue z) (weightValue z) a < 2^w := (assignment_bucket _ _ _ _ _ _).trans_lt (fits a)
  simp only [queries, Frame.select_eval, Frame.subst_eval, he]
  rw [frame_value z hz hf _ hq, assignment_bucket, key_query]

omit [Fintype U] [Fintype P] in
/-- Charging at most D gates per raw address or payload bit preserves the near-linear gate count. -/
theorem queries_size (e : Fin (2^b) ≃ Rows U Q P) (ks : U → Fin k → Expr σ)
    (vs : U → Fin w → Expr σ) (qs : Q → Fin k → Expr σ) (D : ℕ) (hD : 1 ≤ D)
    (hk : ∀ u j, (ks u j).size ≤ D) (hv : ∀ u j, (vs u j).size ≤ D)
    (hq : ∀ q j, (qs q j).size ≤ D) :
    (queries e ks vs qs).size ≤ 2^b * ((k+1+w)*D + ((w+b)+1+k) +
      b^2*(24*((w+b)+1+k)+1) + w*(60*k+16*w+33) + b^2*(24*(w+b)+1)) := by
  have hb (p : Raw b k w) : (encode e ks vs qs p).size ≤ D := by
    rcases he : e p.1 with u | q | pad <;> rcases hp : p.2 with i | tag | j <;>
      simp [encode, he, hp, StatementCircuit.Expr.size, hD, hk, hv, hq]
  have hs := Frame.step_size_le (Frame.initial (id : σ → σ)) (encode e ks vs qs) D hb
  simp only [Raw, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit,
    Frame.initial_size, zero_add] at hs
  simp only [queries, Frame.select_size, Frame.subst_size]
  exact (Nat.add_le_add hs (frame_size b k w)).trans (by ring_nf; rfl)

end PackedHistogram

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0315x1
section


-- SOURCE OAI.Computability.BorderVNP.PackedStableOffsets
section
/-! # Stable weighted offsets restored to public row order

All source tags are zero. The expanded sort word therefore orders the address,
then the original ordinal, then the weight. Equal-address rows are strictly
ordered by the public ordinal. The exclusive scan is returned by a second sort.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram


namespace Stable

open ParseBatchLookup ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork

variable {b k w : ℕ}

/-- Public rows of address and weight bits, including zero-width unused rows. -/
abbrev Input (b k w : ℕ) := Fin (2^b) × (Fin k ⊕ Fin w)

/-- Read one unsorted address word. -/
def key (x : Input b k w → Bool) (i : Fin (2^b)) := value fun j => x (i,.inl j)

/-- Read one unsorted weight word. -/
def weight (x : Input b k w → Bool) (i : Fin (2^b)) := value fun j => x (i,.inr j)

def tagPin (p : Raw b k w) : Input b k w ⊕ Unit := match p.2 with
  | .inl j => .inl (p.1,.inl j)
  | .inr (.inl _) => .inr ()
  | .inr (.inr j) => .inl (p.1,.inr j)

noncomputable def source (b k w : ℕ) : Frame (Input b k w) (Raw b k w) :=
  (((Frame.initial id).step (fun _ : Unit => .const false)).withInput).select tagPin

theorem source_size (b k w : ℕ) : (source b k w).size ≤ 1 := by
  have hs := Frame.step_size_le (Frame.initial (id : Input b k w → _)) (fun _ : Unit => .const false) 1 (fun _ => le_rfl)
  simpa [source] using hs

noncomputable def first (b k w : ℕ) : Frame (Input b k w) (Expanded b k w) :=
  (phases b le_rfl (expanded b k w)).subst (source b k w)

noncomputable def totals (b k w : ℕ) : Frame (Expanded b k w) (Pins b w) :=
  PackedScan.offsetScan (addressWires b k w) (weightWires b k w) (2^b)

noncomputable def ret (b k w : ℕ) : Frame (Input b k w) (Pins b (w+b)) :=
  ((totals b k w).withInput.select (fun ij : Pins b (w+b) =>
    prepend (fun j => Sum.inl (ij.1,ordinalPin k w j)) (fun j => Sum.inr (ij.1,j)) ij.2)).subst (first b k w)

/-- The exclusive same-bin wire offsets, in the original ordinal order. -/
noncomputable def frame (b k w : ℕ) : Frame (Input b k w) (Pins b w) :=
  (phases b le_rfl (ret b k w)).select fun ij => (ij.1,lowPin b ij.2)

/-- Two shared Batcher sorts and one segmented scan. -/
theorem frame_size (b k w : ℕ) : (frame b k w).size ≤ 1 + 2^b *
    (((w+b)+1+k) + b^2*(24*((w+b)+1+k)+1) + w*(60*k+40*w+63) + b^2*(24*(w+b)+1)) := by
  have h₁ := expanded_size b k w
  have h₂ := phases_size b le_rfl (expanded b k w)
  have h₃ := PackedScan.offsetScan_size (addressWires b k w) (weightWires b k w) (2^b)
  have h₄ := phases_size b le_rfl (ret b k w)
  have h₅ := source_size b k w
  change (totals b k w).size ≤ _ at h₃
  simp only [ret, first, Frame.subst_size, Frame.select_size, Frame.withInput_size] at h₄
  simp only [frame, ret, first, Frame.select_size]
  nlinarith only [h₁,h₂,h₃,h₄,h₅]

noncomputable def code (x : Input b k w → Bool) (i : Fin (2^b)) :=
  record (fun j => x (i,.inl j)) false ((numberWords b).symm i) (fun j => x (i,.inr j))

theorem source_word (x : Input b k w → Bool) (i : Fin (2^b)) :
    rawWord ((source b k w).eval x) i = code x i := by
  simp [rawWord, source, code, isQuery, tagPin, BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval]

theorem code_rank (x : Input b k w → Bool) (i : Fin (2^b)) :
    value (code x i) / 2^w = 2*key x i*2^b+i.val := by
  have h : value (code x i) = 2^w * (2*key x i*2^b+i.val) + weight x i := by
    simp only [code, record, bits, value_prepend, value, Fin.cons_zero, Fin.cons_succ,
      Bool.toNat_false, zero_mul, zero_add, value_encode, key, weight, pow_succ, pow_add]
    ring
  have hw : weight x i < 2^w := value_lt _
  rw [h, Nat.mul_add_div (Nat.two_pow_pos w), Nat.div_eq_of_lt hw, Nat.add_zero]

theorem prefix_univ {n j : ℕ} (hj : j < n) (f : ℕ → ℕ) :
    (∑ i ∈ Finset.range j, f i) = ∑ i : Fin n, if i.val < j then f i.val else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < j then f i else 0), ← Finset.sum_filter]
  have he : (Finset.range n).filter (· < j) = Finset.range j := by ext k; simp; omega
  rw [he]

/-- All earlier rows with the same input-dependent key contribute their width, with multiplicity.
Rows of width zero may occupy arbitrary holes in the public ordinal table. -/
theorem frame_value (x : Input b k w → Bool)
    (fits : ∀ a, bucket (key x) (weight x) a < 2^w) (i : Fin (2^b)) :
    value (fun j => (frame b k w).eval x (i,j)) =
      ∑ u : Fin (2^b), if key x u = key x i ∧ u < i then weight x u else 0 := by
  let s := (first b k w).eval x
  let y := (source b k w).eval x
  obtain ⟨π,hπ⟩ := phases_order (expanded b k w) y
  have wire (u j) : s (u,j) = code x (π u) j := by
    rw [show s (u,j) = (phases b le_rfl (expanded b k w)).eval y (u,j) from Frame.subst_eval _ _ _ _,
      hπ, expanded_eval, source_word]
  let ks := PackedScan.read s (addressWires b k w)
  let ws := PackedScan.read s (weightWires b k w)
  have hk (u : Fin (2^b)) : ks u.val = key x (π u) := by
    simp [ks, PackedScan.read, addressWires, Function.comp_def, wire, code, key]
  have hw (u : Fin (2^b)) : ws u.val = weight x (π u) := by
    simp [ws, PackedScan.read, weightWires, Function.comp_def, wire, code, weight]
  have rank : Monotone fun u => 2*key x (π u)*2^b+(π u).val := by
    intro u v huv
    have hn := Nat.div_le_div_right (c := 2^w) (phases_monotone (expanded b k w) y huv)
    simpa only [hπ, expanded_eval, y, source_word, code_rank] using hn
  have mono : Monotone (fun u : Fin (2^b) => ks u.val) := by
    intro u v huv
    change ks u.val ≤ ks v.val
    rw [hk,hk]
    have h := rank huv
    change 2*key x (π u)*2^b+(π u).val ≤ 2*key x (π v)*2^b+(π v).val at h
    by_contra! hn
    have h' := Nat.mul_le_mul_right (2^b) (show 2*key x (π v)+1 ≤ 2*key x (π u) by omega)
    rw [Nat.succ_mul] at h'
    have := (π v).isLt
    omega
  have stable (u v : Fin (2^b)) (he : key x (π u) = key x (π v)) : u < v ↔ π u < π v := by
    have weak (l r : Fin (2^b)) (hl : l ≤ r) (eq : key x (π l) = key x (π r)) : π l ≤ π r := by
      have h := rank hl
      change 2*key x (π l)*2^b+(π l).val ≤ 2*key x (π r)*2^b+(π r).val at h
      rw [eq, Nat.add_le_add_iff_left] at h
      exact h
    exact ⟨fun h => lt_of_le_of_ne (weak u v h.le he) (π.injective.ne h.ne),
      fun h => lt_of_not_ge (fun h' => h.not_ge (weak v u h' he.symm))⟩
  have hfit (l : ℕ) (hl : l < 2^b) : PackedScan.segmentTotal ks ws l < 2^w := by
    let u : Fin (2^b) := ⟨l,hl⟩
    have h := segment_le_bucket ks ws mono u
    have bins (a : ℕ) : bucket (fun v : Fin (2^b) => ks v.val) (fun v => ws v.val) a =
        bucket (key x) (weight x) a := by simpa only [hk,hw,Function.comp_def] using bucket_perm (key x) (weight x) π a
    exact h.trans_lt ((bins _).trans_lt (fits _))
  let vals := fun l : Fin (2^b) => fun d : Fin w => (totals b k w).eval s (l,d)
  have retBits (l j) : (ret b k w).eval x (l,j) = prepend ((numberWords b).symm (π l)) (vals l) j := by
    simp only [ret, Frame.subst_eval, Frame.select_eval]
    have h := congrFun (prepend_map ((totals b k w).withInput.eval s)
      (fun d : Fin b => Sum.inl (l,ordinalPin k w d)) (fun d : Fin w => Sum.inr (l,d))) j
    simpa only [Function.comp_def, Frame.withInput_eval_inl, Frame.withInput_eval_inr, wire, code, record_ordinal] using h
  have returned j : (frame b k w).eval x (i,j) = vals (π.symm i) j := by
    rw [frame, Frame.select_eval]
    exact restore _ x π vals retBits i j
  simp only [returned]
  have hsrt (u v : ℕ) (hu : u ≤ v) (hv : v < 2^b) : ks u ≤ ks v :=
    mono (show (⟨u,by omega⟩ : Fin (2^b)) ≤ ⟨v,hv⟩ from hu)
  let l := π.symm i
  change value (fun d => (PackedScan.offsetScan _ _ _).eval s (l,d)) = _
  rw [PackedScan.offsetScan_value _ _ _ s hfit hsrt l]
  change (∑ j ∈ Finset.range l.val, if ks j = ks l.val then ws j else 0) = _
  rw [prefix_univ l.isLt, ← Equiv.sum_comp π (fun u => if key x u = key x i ∧ u < i then weight x u else 0)]
  apply Finset.sum_congr rfl
  intro u _
  have hl : π l = i := π.apply_symm_apply _
  simp only [hk, hw, ← hl]
  by_cases eq : key x (π u) = key x (π l)
  · simp [eq, show (u.val < l.val) ↔ π u < π l from stable u l eq]
  · simp [eq]

end Stable
end PackedHistogram

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedStableCableOffset
section
/-! # The stable scatter circuit returns the allocator's actual cable offset -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Names

open Crossing Shortening.SeedIntervals PackedHistogram ParseBatchSort
open scoped Classical

variable {D b k w : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (rows : N.Edge ↪ Fin (2^b)) {A : Type} (bin : N.Edge → Option A)

/-- Reordering a sparse descriptor array by its input-dependent bin and stable public row ID,
scanning it, and returning the offsets to public order computes the physical dense allocator.
Holes are free to carry any address bits and have zero width. -/
theorem stableOffset_eq_dense (x : Stable.Input b k w → Bool)
    (fits : ∀ a, bucket (Stable.key x) (Stable.weight x) a < 2^w)
    (width : ∀ e, Stable.weight x (rows e) = N.width e)
    (hole : ∀ u, u ∉ Set.range rows → Stable.weight x u = 0)
    (hkey : ∀ e f, Stable.key x (rows e) = Stable.key x (rows f) ↔ bin e = bin f)
    (e : N.Edge) (a : A) (hi : bin e = some a) :
    value (fun j => (Stable.frame b k w).eval x (rows e,j)) =
      cableOffset (denseLayout N rows) (bin ∘ (denseSlot N rows).symm) a (denseSlot N rows e) := by
  rw [Stable.frame_value x fits, denseOffset]
  symm
  apply Fintype.sum_of_injective rows rows.injective
  · intro u hu
    simp [hole u hu]
  · intro f
    simp only [width, hkey, hi]

end Packing.Names

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0315x2
section


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometrySort
section
/-! # Sorting geometry word rows by current cell and stable word ordinal

The forward sort carries each whole word to the appropriate cell section. The second
sort returns the sorted position to its original row. Start and end marker rows thus
expose their true addresses in the output without a search by the receiving team.
Both passes use the shared Batcher circuit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open PackedHistogram ParseBatchLookup ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open PackedHistogram.Stable (first source source_word code_rank source_size)



/-- One sorted payload array followed by the original-order array of position words. -/
abbrev Bank (b : ℕ) := Fin (2^b) ⊕ Fin (2^b)

noncomputable def position (w : ℕ) (i : ℕ) : Fin w → Bool :=
  (numberWords w).symm (Fin.ofNat (2^w) i)

def stampBits {b k w : ℕ} (i : Fin (2^b)) (pos : Fin w → Bool) :
    Fin (w+b) → Expr (Expanded b k w) :=
  prepend (fun j => .input (i,ordinalPin k w j)) (fun j => .const (pos j))

noncomputable def stamped (b k w : ℕ) : Frame (Expanded b k w) (Pins b (w+b)) :=
  (Frame.initial id).step fun ij => stampBits ij.1 (position w ij.1.val) ij.2

private theorem stamp_eval {b k w : ℕ} (x : Expanded b k w → Bool) (i : Fin (2^b)) (j : Fin (w+b)) :
    (stamped b k w).eval x (i,j) = prepend (fun l => x (i,ordinalPin k w l)) (position w i.val) j := by
  simp only [stamped,Frame.step_eval,stampBits]
  rw [show (Frame.initial (id : Expanded b k w → _)).eval x = x from funext fun v => Frame.initial_eval id x v]
  exact congrFun (prepend_map (fun e : Expr (Expanded b k w) => e.eval x)
    (fun l => .input (i,ordinalPin k w l)) (fun l => .const (position w i.val l))) j

noncomputable def inverse (b k w : ℕ) : Frame (Expanded b k w) (Pins b w) :=
  (phases b le_rfl (stamped b k w)).select fun ij => (ij.1,lowPin b ij.2)

/-- All payloads in ascending cell/ordinal order and all returned addresses share
a single execution of the first sort. -/
noncomputable def sortedFrame (b k w : ℕ) : Frame (Stable.Input b k w) (Bank b × Fin w) :=
  (((inverse b k w).withInput.select (fun p : Bank b × Fin w =>
    p.1.elim (fun i => .inl (i,weightPin k b p.2)) (fun i => .inr (i,p.2)))).subst (first b k w))

/-- The total overhead is linear in the number of physical words up to logarithmic
factors for the word widths and sorting depth. -/
theorem sortedFrame_size (b k w : ℕ) : (sortedFrame b k w).size ≤
    1 + 2^b * (((w+b)+1+k) + b^2*(24*((w+b)+1+k)+1) + (w+b) + b^2*(24*(w+b)+1)) := by
  have hh (i : Fin (2^b)) (j : Fin (w+b)) : (stampBits (k := k) i (position w i.val) j).size ≤ 1 := by
    let f (e : Expr (Expanded b k w)) := e.size
    have h := congrFun (prepend_map f (fun t => .input (i,ordinalPin k w t))
      (fun t => .const (position w i.val t))) j
    have eq : prepend (fun _ : Fin b => 1) (fun _ : Fin w => 1) = (fun _ => 1) := by
      have he := prepend_map (fun _ : Unit => (1 : ℕ)) (fun _ : Fin b => ()) (fun _ : Fin w => ())
      exact he.symm
    exact (h.trans (congrFun eq j)).le
  have hs := Frame.step_size_le (Frame.initial (id : Expanded b k w → _))
    (fun ij : Pins b (w+b) => stampBits ij.1 (position w ij.1.val) ij.2) 1 (fun ij => hh ij.1 ij.2)
  change (stamped b k w).size ≤ _ at hs
  simp only [Frame.initial_size, Pins,Fintype.card_prod,Fintype.card_fin,mul_one,zero_add] at hs
  have h₁ := expanded_size b k w
  have h₂ := phases_size b le_rfl (expanded b k w)
  have h₃ := phases_size b le_rfl (stamped b k w)
  have h₄ := source_size b k w
  simp only [sortedFrame, Frame.select_size,Frame.withInput_size,Frame.subst_size,inverse,first]
  nlinarith only [hs,h₁,h₂,h₃,h₄]

/-- The same permutation describes the ordered payloads and the returned marker
addresses. Equal cell keys retain original ordinal order. -/
theorem sortedFrame_values {b k w : ℕ} (x : Stable.Input b k w → Bool) (fit : 2^b ≤ 2^w) :
    ∃ π : Equiv.Perm (Fin (2^b)),
      Monotone (fun u => 2*Stable.key x (π u)*2^b+(π u).val) ∧
      (∀ u, value (fun j => (sortedFrame b k w).eval x (.inl u,j)) = Stable.weight x (π u)) ∧
      ∀ u, value (fun j => (sortedFrame b k w).eval x (.inr u,j)) = (π.symm u).val := by
  let y := (source b k w).eval x
  let s := (first b k w).eval x
  obtain ⟨π,hπ⟩ := phases_order (expanded b k w) y
  have wire (u j) : s (u,j) = Stable.code x (π u) j := by
    rw [show s (u,j) = (phases b le_rfl (expanded b k w)).eval y (u,j) from Frame.subst_eval _ _ _ _,
      hπ,expanded_eval,source_word]
  refine ⟨π,?_,?_,?_⟩
  · intro i j hij
    have hn := Nat.div_le_div_right (c := 2^w) (phases_monotone (expanded b k w) y hij)
    simpa only [hπ,expanded_eval,y,source_word,code_rank] using hn
  · intro u
    unfold Stable.weight
    apply congrArg value
    funext j
    simp only [sortedFrame,Frame.subst_eval,Frame.select_eval,Sum.elim_inl]
    change (inverse b k w).withInput.eval s (.inl (u,weightPin k b j)) = _
    rw [Frame.withInput_eval_inl,wire]
    simp [Stable.code]
  · intro u
    have bits (l j) : (stamped b k w).eval s (l,j) =
        prepend ((numberWords b).symm (π l)) (position w l.val) j := by
      rw [stamp_eval]
      simp only [wire,Stable.code,record_ordinal]
    have get (j : Fin w) : (sortedFrame b k w).eval x (.inr u,j) = position w (π.symm u).val j := by
      simp only [sortedFrame,Frame.subst_eval,Frame.select_eval,Sum.elim_inr]
      change (inverse b k w).withInput.eval s (.inr (u,j)) = _
      rw [Frame.withInput_eval_inr,inverse,Frame.select_eval]
      exact restore _ s π (fun i => position w i.val) bits u j
    simp only [get,position,value_encode,Fin.val_ofNat,Nat.mod_eq_of_lt ((π.symm u).isLt.trans_le fit)]

end CellPacketGeometry

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryRanges
section
/-! # Compact intervals of the public cell directory

Two rows at a cell key bracket its original word ordinals. Sorting all words globally
returns one contiguous interval between the two markers, in precisely the original
order within the cell. Zero-length sections have adjacent markers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open PackedHistogram ParseBatchSort

/-- Words between two source ordinals in their common cell. Other cells and padding
can appear anywhere in the raw rectangle. -/
def inside {n : ℕ} (key : Fin n → ℕ) (lo hi : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun i => decide (key i = key lo ∧ lo < i ∧ i < hi)

/-- Natural address of the indicated word after the left marker in the sorted table. -/
def innerIndex {n : ℕ} (lo hi : Fin n) (i : Fin (hi.val-lo.val-1)) : Fin n :=
  ⟨lo.val+1+i.val,by have := hi.isLt; have := i.isLt; omega⟩

theorem key_mono {b : ℕ} (key : Fin (2^b) → ℕ) (π : Equiv.Perm (Fin (2^b)))
    (hrank : Monotone fun i => 2*key (π i)*2^b+(π i).val) : Monotone (key ∘ π) := by
  intro i j hij
  have h := hrank hij
  change 2*key (π i)*2^b+(π i).val ≤ 2*key (π j)*2^b+(π j).val at h
  change key (π i) ≤ key (π j)
  by_contra! hbad
  have hh := Nat.mul_le_mul_right (2^b) (show 2*key (π j)+1 ≤ 2*key (π i) by omega)
  rw [Nat.succ_mul] at hh
  have := (π j).isLt
  omega

theorem key_stable {b : ℕ} (key : Fin (2^b) → ℕ) (π : Equiv.Perm (Fin (2^b)))
    (hrank : Monotone fun i => 2*key (π i)*2^b+(π i).val) {i j : Fin (2^b)}
    (eqn : key (π i) = key (π j)) : i < j ↔ π i < π j := by
  have weak (l r : Fin (2^b)) (hl : l ≤ r) (eq : key (π l) = key (π r)) : π l ≤ π r := by
    have h := hrank hl
    change 2*key (π l)*2^b+(π l).val ≤ 2*key (π r)*2^b+(π r).val at h
    rw [eq,Nat.add_le_add_iff_left] at h
    exact h
  exact ⟨fun h => lt_of_le_of_ne (weak i j h.le eqn) (π.injective.ne h.ne),
    fun h => lt_of_not_ge (fun hn => h.not_ge (weak j i hn eqn.symm))⟩

/-- In the actual sorted table, the rows between the returned marker positions are
exactly the cell's indicated raw words, with no holes and no change of order. -/
theorem inside_sorted {b : ℕ} (key : Fin (2^b) → ℕ) (π : Equiv.Perm (Fin (2^b)))
    (hrank : Monotone fun i => 2*key (π i)*2^b+(π i).val) (lo hi : Fin (2^b))
    (same : key lo = key hi) :
    List.ofFn (fun j => π (innerIndex (π.symm lo) (π.symm hi) j)) = inside key lo hi := by
  let l := π.symm lo
  let r := π.symm hi
  let pos := innerIndex l r
  let pick := π ∘ pos
  have left : π l = lo := π.apply_symm_apply lo
  have right : π r = hi := π.apply_symm_apply hi
  have eqKey (u : Fin (2^b)) (hu : l < u) (hv : u < r) : key (π u) = key lo := by
    have h₁ := key_mono key π hrank hu.le
    have h₂ := key_mono key π hrank hv.le
    change key (π l) ≤ key (π u) at h₁
    change key (π u) ≤ key (π r) at h₂
    rw [left] at h₁
    rw [right,← same] at h₂
    exact h₂.antisymm h₁
  have bounds (j : Fin (r.val-l.val-1)) : l < pos j ∧ pos j < r := by
    change l.val < l.val+1+j.val ∧ l.val+1+j.val < r.val
    have := j.isLt
    omega
  have strict : StrictMono pick := by
    intro i j h
    apply (key_stable key π hrank ((eqKey _ (bounds i).1 (bounds i).2).trans
      (eqKey _ (bounds j).1 (bounds j).2).symm)).mp
    change l.val+1+i.val < l.val+1+j.val
    omega
  have sameMem (u : Fin (2^b)) : u ∈ List.ofFn pick ↔ u ∈ inside key lo hi := by
    simp only [inside,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,List.mem_ofFn]
    constructor
    · rintro ⟨j,rfl⟩
      have bds := bounds j
      have hk := eqKey _ bds.1 bds.2
      refine ⟨hk,?_,?_⟩
      · rw [← left]
        exact (key_stable key π hrank (left ▸ hk.symm)).mp bds.1
      · rw [← right]
        exact (key_stable key π hrank (hk.trans (right ▸ same))).mp bds.2
    · rintro ⟨hk,hl,hr⟩
      let i := π.symm u
      have eqn : π i = u := π.apply_symm_apply _
      have a : l < i := (key_stable key π hrank (by rw [left,eqn,hk])).mpr (by rwa [left,eqn])
      have z : i < r := (key_stable key π hrank (by rw [eqn,right,hk,same])).mpr (by rwa [eqn,right])
      let j : Fin (r.val-l.val-1) := ⟨i.val-(l.val+1),by change l.val < i.val at a; change i.val < r.val at z; omega⟩
      have hp : pos j = i := Fin.ext (by change l.val+1+(i.val-(l.val+1)) = i.val; change l.val < i.val at a; omega)
      exact ⟨j,by simp [pick,hp,eqn]⟩
  have hp := (List.perm_ext_iff_of_nodup (List.nodup_ofFn_ofInjective strict.injective)
    ((List.nodup_finRange _).filter _)).mpr sameMem
  have mono : Monotone (id : Fin (2^b) → Fin (2^b)) := monotone_id
  exact hp.eq_of_pairwise' strict.monotone.sortedLE_ofFn.pairwise
    (List.Pairwise.filter _ (List.ofFn_id _ ▸ mono.sortedLE_ofFn.pairwise))

/-- Width read by subtracting the two sorted marker addresses and skipping the
left marker. -/
theorem interval_count {b : ℕ} (key : Fin (2^b) → ℕ) (π : Equiv.Perm (Fin (2^b)))
    (hrank : Monotone fun i => 2*key (π i)*2^b+(π i).val) (lo hi : Fin (2^b))
    (same : key lo = key hi) :
    (π.symm hi).val-(π.symm lo).val-1 = (inside key lo hi).length := by
  simpa only [List.length_ofFn] using congrArg List.length (inside_sorted key π hrank lo hi same)

end CellPacketGeometry

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0315x3
section


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryMarkers
section
/-! # Public marker and data rows in a power-of-two geometry rectangle

The start and end markers have fixed addresses, independently of the owners of
the intervening sparse rows. Padding receives a distinct key. The exact source
filter between a cell's markers contains precisely its live payload words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.Markers

open PackedHistogram ParseBatchSort


/-- Source rows before the key/ordinal Batcher sort. -/
inductive Row (C N : ℕ) where
  | start (cell : Fin C)
  | data (word : Fin N)
  | stop (cell : Fin C)
  | pad

/-- The order is all left markers, all public payload words in ordinal order,
all right markers, and the remaining holes of the power-of-two rectangle. -/
def row (C N i : ℕ) : Row C N :=
  if h₁ : i < C then .start ⟨i,h₁⟩
  else if h₂ : i-C < N then .data ⟨i-C,h₂⟩
  else if h₃ : i-(C+N) < C then .stop ⟨i-(C+N),h₃⟩ else .pad

/-- Marker keys are fixed, data keys come from the current public site locations,
and padding belongs to the spare bucket just above the real cells. -/
def key {C N : ℕ} (owner : Fin N → Fin C) : Row C N → ℕ
  | .start c | .stop c => c.val
  | .data j => (owner j).val
  | .pad => C

/-- Only data rows contribute public payload. The marker values themselves are
skipped by the native section-address calculation. -/
def word {C N : ℕ} (data : Fin N → ℕ) : Row C N → ℕ
  | .data j => data j
  | _ => 0

variable {C N b : ℕ} (fit : C+N+C ≤ 2^b)

/-- Hardwired source ordinal of the cell's left marker. -/
def start (c : Fin C) : Fin (2^b) := ⟨c.val,by have := c.isLt; omega⟩

/-- Hardwired source ordinal of the cell's right marker. -/
def stop (c : Fin C) : Fin (2^b) := ⟨C+N+c.val,by have := c.isLt; omega⟩

/-- Source ordinal of a physical payload word, independent of its cell. -/
def dataRow (j : Fin N) : Fin (2^b) := ⟨C+j.val,by have := j.isLt; omega⟩

@[simp] theorem row_start (c : Fin C) : row C N (start fit c).val = .start c := by simp [start,row,c.isLt]

@[simp] theorem row_stop (c : Fin C) : row C N (stop fit c).val = .stop c := by
  simp [stop,row,Nat.not_lt.mpr (by omega : C ≤ C+N+c.val),
    Nat.not_lt.mpr (by omega : N ≤ C+N+c.val-C),c.isLt]

@[simp] theorem row_data (j : Fin N) : row C N (dataRow fit j).val = .data j := by
  simp [dataRow,row,Nat.not_lt.mpr (Nat.le_add_right _ _),j.isLt]

/-- The compact source list for a cell, before translating any payload values. -/
theorem inside_rows (owner : Fin N → Fin C) (c : Fin C) :
    inside (fun i => key owner (row C N i.val)) (start fit c) (stop fit c) =
      ((List.finRange N).filter fun j => decide (owner j = c)).map (dataRow fit) := by
  let src := inside (fun i : Fin (2^b) => key owner (row C N i.val)) (start fit c) (stop fit c)
  let inCell := (List.finRange N).filter fun j => decide (owner j = c)
  have inj : Function.Injective (dataRow fit) := fun a z hz => Fin.ext (by
    have h := congrArg Fin.val hz; simp only [dataRow,Nat.add_right_inj] at h; exact h)
  have sortedFin (n : ℕ) : (List.finRange n).Pairwise (· ≤ ·) :=
    List.ofFn_id n ▸ (monotone_id : Monotone (id : Fin n → Fin n)).sortedLE_ofFn.pairwise
  have hpair : (inCell.map (dataRow fit)).Pairwise (· ≤ ·) := by
    apply List.Pairwise.map
    · intro i j hij
      exact Nat.add_le_add_left hij _
    · exact (sortedFin N).filter _
  have mem (i : Fin (2^b)) : i ∈ src ↔ i ∈ inCell.map (dataRow fit) := by
    simp only [src,inside,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,row_start,key,
      inCell,List.mem_map]
    constructor
    · rintro ⟨hkey,hl,hr⟩
      change c.val < i.val at hl
      change i.val < C+N+c.val at hr
      by_cases a : i.val < C
      · simp [row,a] at hkey; omega
      · by_cases z : i.val-C < N
        · let j : Fin N := ⟨i.val-C,z⟩
          have eqn : owner j = c := Fin.ext (by simpa [row,a,z,j] using hkey)
          exact ⟨j,eqn,Fin.ext (by change C+(i.val-C) = i.val; omega)⟩
        · have stopBound : i.val-(C+N) < C := by have := c.isLt; omega
          simp [row,a,z,stopBound] at hkey
          omega
    · rintro ⟨j,hj,rfl⟩
      simp only [row_data,Fin.val_inj]
      exact ⟨hj,by change c.val < C+j.val; have := c.isLt; omega,
        by change C+j.val < C+N+c.val; have := j.isLt; omega⟩
  have hp := (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _)
    (((List.nodup_finRange _).filter _).map inj)).mpr mem
  exact hp.eq_of_pairwise' ((sortedFin _).filter _) hpair

/-- Payloads inside the physical cell markers have exactly the filtered order of
the original sparse words. No reserved word of an unrelated cell is included. -/
theorem inside_words (owner : Fin N → Fin C) (data : Fin N → ℕ) (c : Fin C) :
    (inside (fun i => key owner (row C N i.val)) (start fit c) (stop fit c)).map
      (fun i => word data (row C N i.val)) =
    ((List.finRange N).filter fun j => decide (owner j = c)).map data := by
  rw [inside_rows, List.map_map]
  simp only [Function.comp_def,row_data,word]

/-- The real returned rank of a payload word is the start marker's rank plus one
and the word's ordinal among the cell's source rows. -/
theorem rank_payload (owner : Fin N → Fin C) (c : Fin C) (π : Equiv.Perm (Fin (2^b)))
    (ordered : Monotone fun i => 2*key owner (row C N (π i).val)*2^b+(π i).val)
    (j : Fin ((List.finRange N).filter (fun t => decide (owner t = c))).length) :
    (π.symm (dataRow fit (((List.finRange N).filter fun t => decide (owner t = c))[j.val]))).val =
      (π.symm (start fit c)).val+1+j.val := by
  let lo := start fit c
  let hi := stop fit c
  let keys := fun i : Fin (2^b) => key owner (row C N i.val)
  have equal : keys lo = keys hi := by simp [keys,lo,hi,key]
  have hs := (inside_sorted keys π ordered lo hi equal).trans (inside_rows fit owner c)
  have hcount := congrArg List.length hs
  simp only [List.length_ofFn,List.length_map] at hcount
  let pos : Fin ((π.symm hi).val-(π.symm lo).val-1) := ⟨j.val,hcount.symm ▸ j.isLt⟩
  have h := congrArg (fun xs : List (Fin (2^b)) => xs[j.val]?) hs
  simp only [List.getElem?_ofFn,List.getElem?_map,List.getElem?_eq_getElem j.isLt, Option.map_some] at h
  rw [dite_eq_left pos.isLt] at h
  have he := Option.some.inj h
  have hp := congrArg (fun v => (π.symm v).val) he.symm
  simpa [innerIndex,lo] using hp

/-- The returned position of a specified source word is the cell base plus the
number of preceding source words with the same cell key. -/
theorem rank_prefix (owner : Fin N → Fin C) (c : Fin C) (π : Equiv.Perm (Fin (2^b)))
    (ordered : Monotone fun i => 2*key owner (row C N (π i).val)*2^b+(π i).val)
    (i : Fin N) (belongs : owner i = c) :
    (π.symm (dataRow fit i)).val = (π.symm (start fit c)).val+1+
      (((List.finRange N).take i.val).filter fun t => decide (owner t = c)).length := by
  let xs := List.finRange N
  let f := fun t => decide (owner t = c)
  have h : xs.take i.val ++ i :: xs.drop (i.val+1) = xs := by
    have fit' : i.val < xs.length := by simp [xs]
    have eqn : xs[i.val] = i := by simp [xs]
    have split := List.drop_eq_getElem_cons fit'
    rw [eqn] at split
    rw [← split, List.take_append_drop]
  have split : (xs.take i.val).filter f ++ i :: (xs.drop (i.val+1)).filter f = xs.filter f := by
    simpa only [List.filter_append,List.filter_cons,show f i = true by simp [f,belongs],ite_true] using
      congrArg (List.filter f) h
  let n := ((xs.take i.val).filter f).length
  have bound : n < (xs.filter f).length := by rw [←split]; simp [n]
  have value : (xs.filter f)[n] = i := by
    have atN := congrArg (fun ls : List (Fin N) => ls[n]?) split
    rw [List.getElem?_eq_getElem bound] at atN
    simpa [n,List.getElem?_append_right] using atN.symm
  have pos := rank_payload fit owner c π ordered ⟨n,bound⟩
  change (π.symm (dataRow fit (xs.filter f)[n])).val = (π.symm (start fit c)).val+1+n at pos
  rwa [value] at pos

/-- The end marker follows the start marker even when a cell has no payload.
Consequently the exclusive end address is exactly the returned stop address. -/
theorem start_lt_stop (owner : Fin N → Fin C) (c : Fin C) (π : Equiv.Perm (Fin (2^b)))
    (ordered : Monotone fun i => 2*key owner (row C N (π i).val)*2^b+(π i).val) :
    π.symm (start fit c) < π.symm (stop fit c) := by
  apply (key_stable (fun i => key owner (row C N i.val)) π ordered (by simp [key])).mpr
  simp only [Equiv.apply_symm_apply]
  change c.val < C+N+c.val
  have := c.isLt
  omega

end CellPacketGeometry.Markers

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedLookup
section
/-! # Deterministic batched reads from a shared table

Each table address has one source row. The zero-weight request rows follow it
after sorting, so a source payload is propagated to every matching request.
The final sort restores every request to its original ordinal.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

open ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

/-- Hardwired big-endian encoding of a legal address. -/
noncomputable def fixed {σ : Type*} {k : ℕ} (a : Fin (2^k)) : Fin k → Expr σ :=
  fun j => .const ((numberWords k).symm a j)

@[simp] theorem fixed_value {σ : Type*} {k : ℕ} (x : σ → Bool) (a : Fin (2^k)) :
    wordValue x (fixed a) = a.val := value_encode a

end PackedHistogram

namespace PackedLookup

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork

variable {U Q P σ : Type*} [Fintype U] [Fintype Q] [Fintype P] [Fintype σ] {b k w : ℕ}

/-- Hardwire each table row's unique address and read an arbitrary sparse batch of query words. -/
noncomputable def lookup (e : Fin (2^b) ≃ Rows U Q P) (index : U ↪ Fin (2^k))
    (table : U → Fin w → Expr σ) (requests : Q → Fin k → Expr σ) : Frame σ (Q × Fin w) :=
  queries e (fun u => fixed (index u)) table requests

omit [Fintype Q] [Fintype P] [Fintype σ] in
private theorem singleton_sum (index : U ↪ Fin (2^k)) (table : U → Fin w → Expr σ)
    (x : σ → Bool) (u : U) :
    (∑ l, if (index l).val = (index u).val then wordValue x (table l) else 0) = wordValue x (table u) := by
  classical
  simp [Fin.val_inj, index.injective.eq_iff]

/-- A valid read returns the addressed table word exactly, independently of all other reads. -/
theorem lookup_value (e : Fin (2^b) ≃ Rows U Q P) (index : U ↪ Fin (2^k))
    (table : U → Fin w → Expr σ) (requests : Q → Fin k → Expr σ) (x : σ → Bool)
    (q : Q) (u : U) (address : wordValue x (requests q) = (index u).val) :
    value (fun j => (lookup e index table requests).eval x (q,j)) = wordValue x (table u) := by
  have fits (a : ℕ) : (∑ l, if wordValue x (fixed (index l)) = a then wordValue x (table l) else 0) < 2^w := by
    simp only [fixed_value]
    by_cases h : ∃ v, (index v).val = a
    · obtain ⟨v,rfl⟩ := h
      rw [singleton_sum]
      exact value_lt _
    · have hn (v) : (index v).val ≠ a := fun he => h ⟨v,he⟩
      simp [hn]
  rw [lookup, queries_value _ _ _ _ _ fits]
  simp only [fixed_value, address]
  exact singleton_sum index table x u

/-- The complete Boolean payload is recovered bitwise, including leading zeroes. -/
theorem lookup_bits (e : Fin (2^b) ≃ Rows U Q P) (index : U ↪ Fin (2^k))
    (table : U → Fin w → Expr σ) (requests : Q → Fin k → Expr σ) (x : σ → Bool)
    (q : Q) (u : U) (address : wordValue x (requests q) = (index u).val) (j : Fin w) :
    (lookup e index table requests).eval x (q,j) = (table u j).eval x :=
  congrFun (value_injective w (lookup_value e index table requests x q u address)) j

end PackedLookup

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistogramDeck
section
/-! # Circuit realizations of the deck fiber histograms

One hardwired query per residue reads its entire dynamic bin. Signed entries
are represented as the difference of two nonnegative channels.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

open ParseBatchSort VPVNP.VerifierNetwork

variable {G H P σ : Type*} [Fintype G] [Fintype H] [Fintype P] [Fintype σ] [DecidableEq H]
variable {b k w : ℕ}

/-- Hardwire one marker per residue and sum every source row in its bucket. -/
noncomputable def deck (e : Fin (2^b) ≃ Rows G H P) (index : H ↪ Fin (2^k))
    (keys : G → Fin k → Expr σ) (entries : G → Fin w → Expr σ) : Frame σ (H × Fin w) :=
  queries e keys entries (fun c => fixed (index c))

/-- Per-residue integer bounds suffice for the bit circuit, including dynamically computed bins. -/
theorem deck_value (e : Fin (2^b) ≃ Rows G H P) (index : H ↪ Fin (2^k))
    (keys : G → Fin k → Expr σ) (entries : G → Fin w → Expr σ) (x : σ → Bool) (π : G → H)
    (hkey : ∀ u, wordValue x (keys u) = (index (π u)).val)
    (fits : ∀ h, CoverDeck.histogram π (fun u => wordValue x (entries u)) h < 2^w) (c : H) :
    value (fun j => (deck e index keys entries).eval x (c,j)) =
      CoverDeck.histogram π (fun u => wordValue x (entries u)) c := by
  classical
  have eq (h : H) : (∑ u, if wordValue x (keys u) = (index h).val then wordValue x (entries u) else 0) =
      CoverDeck.histogram π (fun u => wordValue x (entries u)) h := by
    simp [CoverDeck.histogram, CoverDeck.fiber, Finset.sum_filter, hkey, Fin.val_inj, index.injective.eq_iff]
  have hf (a : ℕ) : (∑ u, if wordValue x (keys u) = a then wordValue x (entries u) else 0) < 2^w := by
    by_cases ha : ∃ h, (index h).val = a
    · obtain ⟨h,rfl⟩ := ha
      exact (eq h).trans_lt (fits h)
    · have hn (u) : wordValue x (keys u) ≠ a := fun he => ha ⟨π u, (hkey u).symm.trans he⟩
      simp [hn]
  rw [deck, queries_value _ _ _ _ _ hf, fixed_value, eq]

/-- The difference of the two computed channels gives the signed integer histogram in §5.3. -/
theorem deck_signed (e : Fin (2^b) ≃ Rows G H P) (index : H ↪ Fin (2^k))
    (keys : G → Fin k → Expr σ) (positive negative : G → Fin w → Expr σ) (x : σ → Bool)
    (π : G → H) (entry : G → ℤ) (hkey : ∀ u, wordValue x (keys u) = (index (π u)).val)
    (hentry : ∀ u, (wordValue x (positive u) : ℤ) - wordValue x (negative u) = entry u)
    (hp : ∀ h, CoverDeck.histogram π (fun u => wordValue x (positive u)) h < 2^w)
    (hn : ∀ h, CoverDeck.histogram π (fun u => wordValue x (negative u)) h < 2^w) (c : H) :
    (value (fun j => (deck e index keys positive).eval x (c,j)) : ℤ) -
      value (fun j => (deck e index keys negative).eval x (c,j)) = CoverDeck.histogram π entry c := by
  rw [deck_value e index keys positive x π hkey hp, deck_value e index keys negative x π hkey hn]
  simp only [CoverDeck.histogram, Nat.cast_sum, ← Finset.sum_sub_distrib, hentry]

end PackedHistogram

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDeckScoreSum
section
/-! # Shared full-width binary dot products for the conditional deck scores -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckScore

open PackedHistogram ParseBatchLookup ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {I σ : Type*} [Fintype I] [Fintype σ] {w : ℕ}

/-- The explicit per-batch gate count for direct source and request pins. -/
def queryCost (b k w : ℕ) : ℕ := 2^b * ((k+1+w) + ((w+b)+1+k) +
    b^2*(24*((w+b)+1+k)+1) + w*(60*k+16*w+33) + b^2*(24*(w+b)+1))

/-- Binary address width for a padded batch with these two kinds of rows. -/
def batchBits (U Q : Type*) [Fintype U] [Fintype Q] := Nat.clog 2 (Fintype.card U + Fintype.card Q)

/-- Width sufficient to sum every full-width unsigned product. -/
def sumBits (I : Type*) [Fintype I] (s : ℕ) := s + Nat.clog 2 (Fintype.card I + 1)

theorem zeros (k : ℕ) : value (fun _ : Fin k => false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [value] using ih

def extended (s : ℕ) (i : I) : Fin (sumBits I s) → Expr (I × Fin s) :=
  prepend (fun _ : Fin (Nat.clog 2 (Fintype.card I + 1)) => .const false) (fun j : Fin s => .input (i,j))

private theorem extended_value (s : ℕ) (i : I) (x : I × Fin s → Bool) :
    wordValue x (extended s i) = value (fun j => x (i,j)) := by
  have h := prepend_map (StatementCircuit.Expr.eval x)
    (fun _ : Fin (Nat.clog 2 (Fintype.card I + 1)) => (StatementCircuit.Expr.const false : Expr (I × Fin s)))
    (fun j : Fin s => StatementCircuit.Expr.input (i,j))
  exact (congrArg value h).trans (by simp [value_prepend, Function.comp_def, StatementCircuit.Expr.eval, zeros])

private theorem extended_size (s : ℕ) (i : I) (j : Fin (sumBits I s)) : (extended s i j).size = 1 := by
  let h := prepend_map StatementCircuit.Expr.size
    (fun _ : Fin (Nat.clog 2 (Fintype.card I + 1)) => (StatementCircuit.Expr.const false : Expr (I × Fin s)))
    (fun j : Fin s => StatementCircuit.Expr.input (i,j))
  have he := prepend_map (fun _ : Unit => (1:ℕ)) (fun _ : Fin (Nat.clog 2 (Fintype.card I+1)) => ())
    (fun _ : Fin s => ())
  exact congrFun (h.trans he.symm) j

/-- Sum all lanes in one circuit, with leading zero extension preventing overflow. -/
noncomputable def sumFrame (I : Type*) [Fintype I] (s : ℕ) :
    Frame (I × Fin s) (Fin (sumBits I s)) :=
  (queries (layout I Unit) (fun _ (j : Fin 0) => j.elim0) (extended s)
    (fun _ (j : Fin 0) => j.elim0)).select (fun j => ((),j))

theorem sumFrame_size (I : Type*) [Fintype I] (s : ℕ) :
    (sumFrame I s).size ≤ queryCost (batchBits I Unit) 0 (sumBits I s) := by
  simp only [sumFrame, Frame.select_size]
  simpa only [queryCost, batchBits, Nat.mul_one] using queries_size (layout I Unit)
    (fun _ (j : Fin 0) => j.elim0) (extended s) (fun _ (j : Fin 0) => j.elim0) 1 le_rfl
    (fun _ j => j.elim0) (fun i j => (extended_size s i j).le) (fun _ j => j.elim0)

/-- The summation circuit is exact for every input assignment. -/
theorem sumFrame_value (I : Type*) [Fintype I] (s : ℕ) (x : I × Fin s → Bool) :
    value ((sumFrame I s).eval x) = ∑ i, value (fun j => x (i,j)) := by
  have cap : (∑ i : I, value (fun j => x (i,j))) < 2^(sumBits I s) := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (value_lt (fun j => x (i,j))).le)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    apply h.trans_lt
    rw [sumBits, pow_add, Nat.mul_comm]
    exact Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_pow_clog (by decide : 1 < 2) _)) (Nat.two_pow_pos s)
  let keys := fun (_ : I) (j : Fin 0) => (j.elim0 : Expr (I × Fin s))
  let qs := fun (_ : Unit) (j : Fin 0) => (j.elim0 : Expr (I × Fin s))
  have hzero (f : Fin 0 → Expr (I × Fin s)) : wordValue x f = 0 := rfl
  have hfit (a : ℕ) : (∑ i, if wordValue x (keys i) = a then wordValue x (extended s i) else 0) < 2^(sumBits I s) := by
    by_cases ha : a = 0
    · simpa only [hzero, ha, ite_true, extended_value] using cap
    · simp [hzero, Ne.symm ha]
  have h := queries_value (layout I Unit) keys (extended s) qs x hfit ()
  have he : (sumFrame I s).eval x = fun j => (queries (layout I Unit) keys (extended s) qs).eval x ((),j) :=
    funext fun j => Frame.select_eval _ _ _ _
  rw [he, h]
  simp only [hzero, ite_true, extended_value]

/-- One independent full-width multiplication per lane, followed by the exact shared sum. -/
theorem dotFrames :
    ∃ C e : ℕ, ∀ (I : Type*) [Fintype I] (w : ℕ),
      ∃ f : Frame (I × (Fin w ⊕ Fin w)) (Fin (sumBits I (2*w))),
        f.size ≤ 1 + Fintype.card I*(C*(w+1)^e) + queryCost (batchBits I Unit) 0 (sumBits I (2*w)) ∧
        ∀ x, value (f.eval x) = ∑ i, value (fun j => x (i,.inl j)) * value (fun j => x (i,.inr j)) := by
  obtain ⟨C,e,mult⟩ := StackFrame.multiplicationFrames
  refine ⟨C,e,?_⟩
  intro I inst w
  obtain ⟨f,hf,he⟩ := mult w
  let row (i : I) : Frame (I × (Fin w ⊕ Fin w)) (Fin (2*w)) := f.subst (Frame.initial (fun j => (i,j)))
  obtain ⟨all,ha,hw⟩ := Crossing.exists_parallelFrames (out := fun _ : I => Fin (2*w)) row
  let product := all.select fun ij : I × Fin (2*w) => ⟨ij.1,ij.2⟩
  refine ⟨(sumFrame I (2*w)).subst product, ?_, ?_⟩
  · simp only [row, Frame.subst_size, Frame.initial_size, zero_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at ha
    simp only [Frame.subst_size, product, Frame.select_size]
    exact Nat.add_le_add (ha.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hf) _)) (sumFrame_size ..)
  · intro x
    have hval : ((sumFrame I (2*w)).subst product).eval x = (sumFrame I (2*w)).eval (product.eval x) :=
      funext fun j => Frame.subst_eval _ _ _ _
    rw [hval, sumFrame_value]
    apply Finset.sum_congr rfl
    intro i _
    have hz : (Frame.initial (fun j : Fin w ⊕ Fin w => (i,j))).eval x =
        Sum.elim (fun j => x (i,.inl j)) (fun j => x (i,.inr j)) := by
      funext j
      cases j <;> simp
    simpa only [product, Frame.select_eval, hw, row, Frame.subst_eval, hz] using
      he (fun j => x (i,.inl j)) (fun j => x (i,.inr j))

end PackedDeckScore

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDeckScore
section
/-! # Exact conditional-expectation score circuits at one deck refinement

The shifted addresses for a candidate are supplied by the deck multiplier on
the earlier shared frame. All tile rows are accessed through batched weighted
queries. Each relative bin and each of the boundedly many children costs one
pair of histogram batches and a linear number of binary multiplications.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckScore

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork CoverDeck
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {B G H : Type*} [Fintype B] [Fintype G] [Fintype H] [DecidableEq H]
variable {m k w : ℕ}

/-- Nonnegative prior and candidate counts, plus all translated residue addresses. -/
abbrev Input (B G H : Type*) (m k w : ℕ) :=
  (Bool × B × G × Fin w) ⊕ (Fin m × H × Fin k)

/-- Physical count in a bin before the translation is applied. -/
def counts (x : Input B G H m k w → Bool) (side : Bool) (t : B) (g : G) : ℕ :=
  value fun j => x (.inl (side,t,g,j))

/-- Numerical label of a translated residue, supplied by the deck multiplier. -/
def translated (x : Input B G H m k w → Bool) (i : Fin m) (v : H) : ℕ :=
  value fun j => x (.inr (i,v,j))

/-- Sufficient accumulator width for all translated dot products in a score. -/
abbrev scoreBits (B H : Type*) [Fintype B] [Fintype H] (w : ℕ) := sumBits (B × H) (2*w)

noncomputable def queryWord (index : H ↪ Fin (2^k)) (side : Bool) (i : Fin m) (v : H) :
    Fin k → Expr (Input B G H m k w) :=
  if side then fun j => .input (.inr (i,v,j)) else fixed (index v)

/-- The source labels and all unshifted query labels are hardwired. Shifted query labels
are input wires, so a variable candidate does not require a quadratic translation table. -/
noncomputable def part (π : G → H) (index : H ↪ Fin (2^k)) (side : Bool) (i : Fin m) (t : B) :
    Frame (Input B G H m k w) (H × Fin w) :=
  queries (layout G H) (fun g => fixed (index (π g))) (fun g j => .input (.inl (side,t,g,j))) (queryWord index side i)

omit [DecidableEq H] in
theorem part_size (π : G → H) (index : H ↪ Fin (2^k)) (side : Bool) (i : Fin m) (t : B) :
    (part (w := w) π index side i t).size ≤ queryCost (batchBits G H) k w := by
  apply (queries_size _ _ _ _ 1 le_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl) ?_).trans
  · simp [queryCost, batchBits]
  · intro h j
    cases side <;> exact le_rfl

/-- One translated or unshifted histogram, in the shared physical residue order. -/
theorem part_value [Mul H] (π : G → H) (index : H ↪ Fin (2^k)) (side : Bool) (i : Fin m) (t : B)
    (x : Input B G H m k w → Bool) (c : H)
    (haddr : ∀ v, translated x i v = (index (c*v)).val)
    (fits : ∀ v, histogram π (counts x side t) v < 2^w) (v : H) :
    value (fun j => (part π index side i t).eval x (v,j)) =
      histogram π (counts x side t) (if side then c*v else v) := by
  let vs (g : G) (j : Fin w) : Expr (Input B G H m k w) := .input (.inl (side,t,g,j))
  have src g : wordValue x (vs g) = counts x side t g := rfl
  have eq (h : H) : (∑ g, if (index (π g)).val = (index h).val then wordValue x (vs g) else 0) =
      histogram π (counts x side t) h := by
    simp [histogram, fiber, Finset.sum_filter, src, Fin.val_inj, index.injective.eq_iff]
  have hf (a : ℕ) : (∑ g, if wordValue x (fixed (index (π g))) = a then wordValue x (vs g) else 0) < 2^w := by
    simp only [fixed_value]
    by_cases h : ∃ v, (index v).val = a
    · obtain ⟨u,rfl⟩ := h
      exact (eq u).trans_lt (fits u)
    · have hn (g) : (index (π g)).val ≠ a := fun he => h ⟨π g,he⟩
      simp [hn]
  change value (fun j => (queries (layout G H) _ vs (queryWord index side i)).eval x (v,j)) = _
  rw [queries_value _ _ _ _ _ hf]
  have hq : wordValue x (queryWord index side i v) = (index (if side then c*v else v)).val := by
    cases side with
    | false => exact fixed_value x _
    | true => exact haddr v
  simp only [hq, fixed_value]
  exact eq _

/-- Explicit cost of one child: two histogram batches per relative bin, one binary
multiplication per residue and bin, and one wide shared sum. -/
def childCost (B G H : Type*) [Fintype B] [Fintype G] [Fintype H] (k w C e : ℕ) :=
  1 + (2*Fintype.card B)*queryCost (batchBits G H) k w +
    (1 + Fintype.card (B × H)*(C*(w+1)^e) + queryCost (batchBits (B × H) Unit) 0 (scoreBits B H w))

variable [Group G] [Group H]

/-- For all input-dependent children, compute their integer numerators in independent output
words. Child and residue address wires from an earlier frame can be spliced in once. -/
theorem exists_scores_uniform :
    ∃ C e : ℕ, ∀ (B : Type*) (G : Type*) (H : Type*)
      [Fintype B] [Fintype G] [Fintype H] [DecidableEq H] [Group G] [Group H] (m k w : ℕ) (π : G →* H) (index : H ↪ Fin (2^k)),
      ∃ f : Frame (Input B G H m k w) (Fin m × Fin (scoreBits B H w)),
        f.size ≤ 1 + m * childCost B G H k w C e ∧
        ∀ (x : Input B G H m k w → Bool) (child : Fin m → H),
          (∀ i v, translated x i v = (index (child i * v)).val) →
          (∀ side t v, histogram π (counts x side t) v < 2^w) →
          ∀ i, value (fun j => f.eval x (i,j)) = numerator π (counts x false) (counts x true) (child i) := by
  obtain ⟨C,e,dot⟩ := dotFrames
  refine ⟨C,e,?_⟩
  intro B G H instB instG instH decH groupG groupH m k w π index
  obtain ⟨d,hd,he⟩ := dot (B × H) w
  let hist (i : Fin m) (p : Bool × B) := part (w := w) (⇑π) index p.1 i p.2
  have hb (i : Fin m) := Crossing.exists_parallelFrames (out := fun _ : Bool × B => H × Fin w) (hist i)
  choose both hsize heval using hb
  let pick (p : (B × H) × (Fin w ⊕ Fin w)) : Σ _ : Bool × B, H × Fin w :=
    p.2.elim (fun j => ⟨(true,p.1.1),p.1.2,j⟩) (fun j => ⟨(false,p.1.1),p.1.2,j⟩)
  let one (i : Fin m) := d.subst ((both i).select pick)
  obtain ⟨all,hs,hv⟩ := Crossing.exists_parallelFrames (out := fun _ : Fin m => Fin (scoreBits B H w)) one
  refine ⟨all.select (fun p => ⟨p.1,p.2⟩), ?_, ?_⟩
  · have per (i : Fin m) : (one i).size ≤ childCost B G H k w C e := by
      have h := Finset.sum_le_sum (s := Finset.univ) (fun (p : Bool × B) _ => part_size (w := w) (⇑π) index p.1 i p.2)
      change (∑ p : Bool × B, (hist i p).size) ≤ _ at h
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_bool, Nat.cast_id] at h
      simp only [one, Frame.subst_size, Frame.select_size, childCost]
      exact Nat.add_le_add ((hsize i).trans (Nat.add_le_add_left h _)) hd
    have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => per i)
    simpa only [Frame.select_size, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] using
      hs.trans (Nat.add_le_add_left ht 1)
  · intro x child haddr fits i
    let z := ((both i).select pick).eval x
    have zout (j : Fin (scoreBits B H w)) : (all.select (fun p : Fin m × Fin (scoreBits B H w) => ⟨p.1,p.2⟩)).eval x (i,j) =
        d.eval z j := by simp only [Frame.select_eval, hv, one, Frame.subst_eval, z]
    simp only [zout, he, numerator, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro v _
    have left := part_value (⇑π) index true i t x (child i) (haddr i) (fits true t) v
    have right := part_value (⇑π) index false i t x (child i) (haddr i) (fits false t) v
    simp only [z, Frame.select_eval, pick, Sum.elim_inl, Sum.elim_inr, heval, hist]
    exact congrArg₂ Nat.mul left right

/-- Specialization of the universal cost constants to one tower level. -/
theorem exists_scores :
    ∃ C e : ℕ, ∀ (m k w : ℕ) (π : G →* H) (index : H ↪ Fin (2^k)),
      ∃ f : Frame (Input B G H m k w) (Fin m × Fin (scoreBits B H w)),
        f.size ≤ 1 + m * childCost B G H k w C e ∧
        ∀ (x : Input B G H m k w → Bool) (child : Fin m → H),
          (∀ i v, translated x i v = (index (child i * v)).val) →
          (∀ side t v, histogram π (counts x side t) v < 2^w) →
          ∀ i, value (fun j => f.eval x (i,j)) = numerator π (counts x false) (counts x true) (child i) := by
  obtain ⟨C,e,h⟩ := exists_scores_uniform
  exact ⟨C,e,h B G H⟩

end PackedDeckScore

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDeckCandidateWord
section
/-! # Fixed-width natural score expressions with shared binary multiplication

All operations compute their residues. Exact evaluation consequently requires
a capacity check only on the final result of the expression.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckCandidate.Word

open PackedHistogram ParseBatchLookup ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {σ I : Type*} [Fintype σ] [Fintype I] {w a : ℕ}

private theorem repack (v : Fin (w+a) → Bool) : prepend (v ∘ highPin w) (v ∘ lowPin a) = v := by
  induction a with
  | zero => rfl
  | succ a ih =>
    funext j
    refine Fin.cases rfl (fun i => ?_) j
    simpa [prepend, highPin, lowPin, Function.comp_def] using congrFun (ih (v ∘ Fin.succ)) i

/-- Discarding the high field computes reduction modulo the low word capacity. -/
theorem low_value (v : Fin (w+a) → Bool) :
    value (v ∘ lowPin a) = value v % 2^w := by
  have he := congrArg value (repack v)
  rw [value_prepend] at he
  rw [← he, Nat.mul_comm _ (2^w), Nat.mul_add_mod, Nat.mod_eq_of_lt (value_lt _)]

private theorem cast_value {s t : ℕ} (h : s=t) (v : Fin t → Bool) : value (v ∘ Fin.cast h) = value v := by
  subst t
  rfl

/-- Expose the low w bits of any sufficiently long word without adding a gate. -/
noncomputable def trim {s : ℕ} (h : w ≤ s) (f : Frame σ (Fin s)) : Frame σ (Fin w) :=
  f.select (Fin.cast (show w+(s-w)=s by omega) ∘ lowPin (s-w))

theorem trim_value {s : ℕ} (h : w ≤ s) (f : Frame σ (Fin s)) (x : σ → Bool) :
    value ((trim h f).eval x) = value (f.eval x) % 2^w := by
  let eq : w+(s-w)=s := by omega
  let v := f.eval x ∘ Fin.cast eq
  have hbit : (trim h f).eval x = v ∘ lowPin (s-w) := by
    funext j
    exact Frame.select_eval _ _ _ _
  rw [hbit, low_value, cast_value]

def addExpr (w : ℕ) : Fin w → Expr (Fin w ⊕ Fin w) :=
  addWord (fun j => .input (.inl j)) (fun j => .input (.inr j))

private theorem add_value (x : Fin w ⊕ Fin w → Bool) :
    wordValue x (addExpr w) = (value (x ∘ Sum.inl) + value (x ∘ Sum.inr)) % 2^w := by
  let a : Fin w → Expr (Fin w ⊕ Fin w) := fun j => .input (.inl j)
  let b : Fin w → Expr (Fin w ⊕ Fin w) := fun j => .input (.inr j)
  have h := sumWord_value_carry x false a b
  change ((carryWord false a b).eval x).toNat*2^w + wordValue x (addExpr w) =
    value (x ∘ Sum.inl) + value (x ∘ Sum.inr) + 0 at h
  rw [Nat.add_zero] at h
  rw [← h, Nat.mul_comm _ (2^w), Nat.mul_add_mod]
  exact (Nat.mod_eq_of_lt (value_lt _)).symm

/-- A fixed arithmetic score expression over natural-valued fields. -/
inductive Formula (I : Type*) where
  | var (i : I) | num (n : ℕ) | add (a b : Formula I) | mul (a b : Formula I)

namespace Formula

/-- Unbounded natural semantics of the score expression. -/
def eval (x : I → ℕ) : Formula I → ℕ
  | .var i => x i | .num n => n | .add a b => a.eval x + b.eval x | .mul a b => a.eval x * b.eval x

omit [Fintype I] in
/-- Reducing all field inputs before arithmetic preserves the final residue. -/
theorem eval_mod (p : Formula I) (x : I → ℕ) (m : ℕ) :
    p.eval (fun i => x i % m) % m = p.eval x % m := by
  induction p with
  | var i => simp [eval]
  | num n => rfl
  | add a b ha hb =>
    simp only [eval]
    rw [Nat.add_mod, ha, hb, ← Nat.add_mod]
  | mul a b ha hb =>
    simp only [eval]
    rw [Nat.mul_mod, ha, hb, ← Nat.mul_mod]

/-- Number of nodes in the fixed scalar score formula. -/
def nodes : Formula I → ℕ
  | .var _ | .num _ => 1 | .add a b | .mul a b => a.nodes + b.nodes + 1

/-- Compile one arithmetic expression using a full-width local binary multiplier. -/
noncomputable def compile (mul : Frame (Fin w ⊕ Fin w) (Fin (2*w))) : Formula I → Frame (I × Fin w) (Fin w)
  | .var i => Frame.initial (fun j => (i,j))
  | .num n => (Frame.initial id).step (fixed ⟨n%2^w, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)
  | .add a b => (Crossing.parallelFrame (a.compile mul) (b.compile mul)).step (addExpr w)
  | .mul a b => (trim (by omega : w ≤ 2*w) mul).subst (Crossing.parallelFrame (a.compile mul) (b.compile mul))

/-- The compiled expression gives the exact residue for every input, even if a subexpression overflows. -/
theorem compile_value (mul : Frame (Fin w ⊕ Fin w) (Fin (2*w)))
    (hm : ∀ x y, value (mul.eval (Sum.elim x y)) = value x * value y)
    (p : Formula I) (z : I × Fin w → Bool) :
    value ((p.compile mul).eval z) = p.eval (fun i => value (fun j => z (i,j))) % 2^w := by
  induction p with
  | var i =>
    have hz : (Frame.initial (fun j : Fin w => (i,j))).eval z = fun j => z (i,j) := funext (Frame.initial_eval _ _)
    simp [compile, hz, eval, Nat.mod_eq_of_lt (value_lt _)]
  | num n =>
    change value (fun j => ((Frame.initial id).step _).eval z j) = n%2^w
    simp only [Frame.step_eval, fixed, StatementCircuit.Expr.eval, ParseBatchCounts.value_encode]
  | add a b ha hb =>
    let t := (Crossing.parallelFrame (a.compile mul) (b.compile mul)).eval z
    have h := add_value t
    simp only [t, Function.comp_def, Crossing.parallelFrame_eval_inl, Crossing.parallelFrame_eval_inr, ha, hb] at h
    change value (fun j => ((Formula.add a b).compile mul).eval z j) = _
    simpa only [compile, Frame.step_eval, wordValue, eval, Nat.add_mod_mod, Nat.mod_add_mod] using h
  | mul a b ha hb =>
    let t := (Crossing.parallelFrame (a.compile mul) (b.compile mul)).eval z
    have he : t = Sum.elim ((a.compile mul).eval z) ((b.compile mul).eval z) := by
      funext j
      cases j <;> simp [t]
    have hz : ((Formula.mul a b).compile mul).eval z = (trim (by omega : w ≤ 2*w) mul).eval t :=
      funext fun j => Frame.subst_eval _ _ _ _
    rw [hz, trim_value, he, hm, ha, hb, Nat.mul_mod_mod, Nat.mod_mul_mod]
    rfl

/-- Word size times a local arithmetic cost bounds every node of a fixed expression. -/
theorem compile_size (mul : Frame (Fin w ⊕ Fin w) (Fin (2*w))) (p : Formula I) :
    (p.compile mul).size ≤ p.nodes * (mul.size + w*(16*w+22) + 1) := by
  induction p with
  | var i => simp [compile]
  | num n =>
    apply (Frame.step_size_le _ _ 1 (fun _ => le_rfl)).trans
    simp [nodes]
    nlinarith
  | add a b ha hb =>
    have h := Frame.step_size_le (Crossing.parallelFrame (a.compile mul) (b.compile mul)) (addExpr w) (16*w+22)
      (fun j => sumWord_size_le false _ _ 1 (fun _ => le_rfl) (fun _ => le_rfl) j)
    simp only [Crossing.parallelFrame_size, Fintype.card_fin] at h
    exact h.trans (by simp only [nodes, Nat.add_mul, Nat.one_mul]; omega)
  | mul a b ha hb =>
    simp only [compile, trim, Frame.subst_size, Frame.select_size, Crossing.parallelFrame_size, nodes, Nat.add_mul, Nat.one_mul]
    omega

end Formula
end PackedDeckCandidate.Word

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDeckCandidateCompare
section
/-! # Comparing signed numerators by cross-adding nonnegative score channels -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckCandidate

open ParseBatchSort ParseBatchVerifier VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {m s : ℕ}

/-- The positive and negative score words at each original candidate ordinal. -/
abbrev ScorePin (m s : ℕ) := Fin m × Bool × Fin s

/-- Value of a score channel. The false tag is positive and the true tag is negative. -/
def channel (x : ScorePin m s → Bool) (i : Fin m) (neg : Bool) : ℕ := value fun j => x (i,neg,j)

def field (i : Fin m) (neg : Bool) : Fin (s+1) → Expr (ScorePin m s) :=
  Fin.cons (.const false) (fun j => .input (i,neg,j))

private theorem field_value (x : ScorePin m s → Bool) (i : Fin m) (neg : Bool) :
    wordValue x (field i neg) = channel x i neg := by
  simp [wordValue, field, value, channel, StatementCircuit.Expr.eval]

private theorem field_size (i : Fin m) (neg : Bool) (j : Fin (s+1)) : (field i neg j).size = 1 := by
  exact Fin.cases rfl (fun _ => rfl) j

noncomputable def cross (m s : ℕ) : Frame (ScorePin m s) ((Fin m × Fin m) × Fin (s+1)) :=
  (Frame.initial id).step fun ijb => addWord (field ijb.1.1 false) (field ijb.1.2 true) ijb.2

private theorem cross_value (x : ScorePin m s → Bool) (i j : Fin m) :
    value (fun b => (cross m s).eval x ((i,j),b)) = channel x i false + channel x j true := by
  have hid : (Frame.initial (id : ScorePin m s → _)).eval x = x := funext (Frame.initial_eval id x)
  simp only [cross, Frame.step_eval, hid]
  change wordValue x (addWord _ _) = _
  have h₁ := value_lt (fun j : Fin s => x (i,false,j))
  have h₂ := value_lt (fun b : Fin s => x (j,true,b))
  rw [addWord_value, field_value, field_value]
  simp only [field_value, channel, pow_succ]
  omega

def before (i : Fin m) : Expr ((Fin m × Fin m) × Fin (s+1)) :=
  every fun j : Fin m => if j < i then .not (leExpr (fun k => ((j,i),k)) (fun k => ((i,j),k)))
    else leExpr (fun k => ((i,j),k)) (fun k => ((j,i),k))

/-- One-hot first minimum with exact comparisons of signed channels, including ties. -/
noncomputable def compare (m s : ℕ) : Frame (ScorePin m s) (Fin m) := (cross m s).step before

theorem compare_size (m s : ℕ) : (compare m s).size ≤
    m*m*(s+1)*(16*(s+1)+22) + m*((15*(s+1)+3)*m+1) := by
  have hs := Frame.step_size_le (Frame.initial (id : ScorePin m s → _))
    (fun ijb : (Fin m × Fin m) × Fin (s+1) => addWord (field ijb.1.1 false) (field ijb.1.2 true) ijb.2)
    (16*(s+1)+22) (fun ijb => sumWord_size_le false _ _ 1 (fun j => (field_size ..).le) (fun j => (field_size ..).le) ijb.2)
  change (cross m s).size ≤ _ at hs
  simp only [Frame.initial_size, zero_add, Fintype.card_fin, Fintype.card_prod] at hs
  have hb (i : Fin m) : (before (s := s) i).size ≤ (15*(s+1)+3)*m+1 := by
    apply every_size _ (15*(s+1)+2)
    intro j
    split <;> simp [StatementCircuit.Expr.size, leExpr_size]
  have hc := Frame.step_size_le (cross m s) before _ hb
  simpa only [compare, Fintype.card_fin] using hc.trans (Nat.add_le_add_right hs _)

/-- The hardware comparison agrees with the actual first minimum of any score function whose
weak order is that of the cross sums. -/
theorem compare_eval {S : Type*} [LinearOrder S] (x : ScorePin m s → Bool) (f : Fin m → S)
    (order : ∀ i j, channel x i false + channel x j true ≤ channel x j false + channel x i true ↔ f i ≤ f j)
    (i : Fin m) : (compare m s).eval x i = true ↔ (List.finRange m).argmin f = some i := by
  let z := (cross m s).eval x
  have val (i j : Fin m) : value (z ∘ (fun b => ((i,j),b))) = channel x i false + channel x j true := cross_value x i j
  have one (j : Fin m) : ((if j < i then StatementCircuit.Expr.not (leExpr (fun k => ((j,i),k)) (fun k => ((i,j),k)))
        else leExpr (fun k => ((i,j),k)) (fun k => ((j,i),k)))).eval z = true ↔
      if j < i then f i < f j else f i ≤ f j := by
    by_cases h : j < i <;> simp [h, StatementCircuit.Expr.eval, leExpr_eval, val, order]
  rw [compare, Frame.step_eval]
  change (before i).eval z = true ↔ _
  simp only [before, every_eval, one, List.argmin_eq_some_iff, List.mem_finRange, true_and,
    true_implies, List.idxOf_finRange]
  constructor
  · intro h
    constructor
    · intro j
      by_cases hji : j < i
      · exact (show f i < f j by simpa [hji] using h j).le
      · simpa [hji] using h j
    · intro j hj
      by_contra! hji
      have hlt : j < i := hji
      exact (not_lt_of_ge hj) (by simpa [hlt] using h j)
  · rintro ⟨hm,ht⟩ j
    by_cases hji : j < i
    · rw [ite_eq_left hji]
      exact lt_of_not_ge (fun h => hji.not_ge (ht j h))
    · simpa [hji] using hm j

end PackedDeckCandidate

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDeckCandidateMoments
section
/-! # Shared moment computations for the initial finite list of candidates -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckCandidate

open PackedDeckScore ParseBatchSort VPVNP.VerifierNetwork

variable {B G : Type*} [Fintype B] [Fintype G] {m w : ℕ}

/-- The prior array, one raw tile array per candidate, and the cleared binwise rational means. -/
abbrev Input (B G : Type*) (m w : ℕ) :=
  (Option (Fin m) × B × G × Fin w) ⊕ (B × Fin w)

/-- Read a count in the prior array or in one finite candidate's array. -/
def inputCounts (x : Input B G m w → Bool) (p : Option (Fin m)) (t : B) (g : G) : ℕ :=
  value fun j => x (.inl (p,t,g,j))

/-- Cleared numerator of the previously centered mean plus the current mean. -/
def meanNumerator (x : Input B G m w → Bool) (t : B) : ℕ := value fun j => x (.inr (t,j))

/-- The four scalar inputs to the per-bin score formula. -/
def moment (x : Input B G m w → Bool) (i : Fin m) (t : B) : Fin 4 → ℕ :=
  ![meanNumerator x t, ∑ g, inputCounts x none t g, ∑ g, inputCounts x (some i) t g,
    ∑ g, inputCounts x (some i) t g * inputCounts x (some i) t g]

/-- Explicit gates for the three wide aggregations in one bin. -/
def momentCost (G : Type*) [Fintype G] (w C e : ℕ) : ℕ :=
  2 + 2*queryCost (batchBits G Unit) 0 (sumBits G w) + Fintype.card G*(C*(w+1)^e) +
    queryCost (batchBits G Unit) 0 (sumBits G (2*w))

/-- One compiled frame returns all four moments, reduced to the installed working width. -/
theorem exists_moments :
    ∃ C e : ℕ, ∀ (B : Type*) (G : Type*) [Fintype B] [Fintype G] (m w : ℕ) (i : Fin m) (t : B),
      ∃ f : Frame (Input B G m w) (Fin 4 × Fin w), f.size ≤ momentCost G w C e ∧
        ∀ x l, value (fun j => f.eval x (l,j)) = moment x i t l % 2^w := by
  obtain ⟨C,e,hdot⟩ := dotFrames
  refine ⟨C,e,?_⟩
  intro B G instB instG m w i t
  obtain ⟨dot,hd,he⟩ := hdot G w
  have hw : w ≤ sumBits G w := by simp [sumBits]
  have hw₂ : w ≤ sumBits G (2*w) := by dsimp [sumBits]; omega
  let single (p : Option (Fin m)) : Frame (Input B G m w) (Fin w) :=
    (Word.trim hw (sumFrame G w)).subst
      (Frame.initial (fun gj => .inl (p,t,gj.1,gj.2)))
  let src (a : G × (Fin w ⊕ Fin w)) : Input B G m w := .inl (some i,t,a.1, a.2.elim id id)
  let square := (Word.trim hw₂ dot).subst (Frame.initial src)
  let direct : Frame (Input B G m w) (Fin w) := Frame.initial (fun j => .inr (t,j))
  let fs : Fin 4 → Frame (Input B G m w) (Fin w) := ![direct,single none,single (some i),square]
  obtain ⟨all,hs,hv⟩ := Crossing.exists_parallelFrames (out := fun _ : Fin 4 => Fin w) fs
  refine ⟨all.select (fun lj => ⟨lj.1,lj.2⟩), ?_, ?_⟩
  · simp only [Frame.select_size]
    apply hs.trans
    rw [Fin.sum_univ_four]
    change 1 + (direct.size + (single none).size + (single (some i)).size + square.size) ≤ _
    simp only [direct, single, square, Word.trim, Frame.subst_size, Frame.initial_size,
      Frame.select_size, zero_add, momentCost]
    have h := sumFrame_size G w
    omega
  · intro x l
    have sumval (p : Option (Fin m)) : value ((single p).eval x) = (∑ g, inputCounts x p t g) % 2^w := by
      let z := fun gj : G × Fin w => x (.inl (p,t,gj.1,gj.2))
      have hzin : (Frame.initial (fun gj : G × Fin w => Sum.inl (p,t,gj.1,gj.2))).eval x = z :=
        funext (Frame.initial_eval _ _)
      have hs' : (single p).eval x = (Word.trim hw (sumFrame G w)).eval z := by
        funext j
        simp only [single, Frame.subst_eval, hzin]
      rw [hs']
      exact (Word.trim_value hw (sumFrame G w) z).trans (congrArg (· % 2^w) (sumFrame_value G w z))
    have sqval : value (square.eval x) = (∑ g, inputCounts x (some i) t g * inputCounts x (some i) t g) % 2^w := by
      have hs' : square.eval x = (Word.trim hw₂ dot).eval
          ((Frame.initial src).eval x) := funext (Frame.subst_eval _ _ _)
      rw [hs', Word.trim_value, he]
      simp [Frame.initial_eval, src, inputCounts]
    simp only [Frame.select_eval, hv]
    fin_cases l
    · simpa [fs, direct, moment, meanNumerator] using (Nat.mod_eq_of_lt (value_lt (fun j => x (.inr (t,j))))).symm
    · exact sumval none
    · exact sumval (some i)
    · exact sqval

end PackedDeckCandidate

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDeckChoiceCircuit
section
/-! # First exact conditional minimum in a bounded list of translated candidates -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckChoice

open PackedDeckScore ParseBatchSort VPVNP.VerifierNetwork CoverDeck

variable {B G H : Type*} [Fintype B] [Fintype G] [Fintype H] [DecidableEq H] [Group G] [Group H]

/-- A real Boolean circuit produces the one-hot first minimizing child for the manuscript's
conditional score. The centered-array means can be arbitrary rational numbers per relative bin. -/
theorem exists_choices :
    ∃ C e : ℕ, ∀ (B : Type*) (G : Type*) (H : Type*)
      [Fintype B] [Fintype G] [Fintype H] [DecidableEq H] [Group G] [Group H]
      (m k w : ℕ) (π : G →* H) (_ : Function.Surjective π) (index : H ↪ Fin (2^k)),
      ∃ f : Frame (Input B G H m k w) (Fin m),
        f.size ≤ 1 + m*childCost B G H k w C e + m*((15*scoreBits B H w+3)*m+1) ∧
        ∀ (x : Input B G H m k w → Bool) (child : Fin m → H) (base mean : B → ℚ),
          (∀ i v, translated x i v = (index (child i * v)).val) →
          (∀ side t v, histogram π (counts x side t) v < 2^w) →
          ∀ i, f.eval x i = true ↔ (List.finRange m).argmin
            (fun j => conditionalScore π (fun t g => (counts x false t g : ℚ) - base t)
              (fun t g => (counts x true t g : ℚ)) mean (child j)) = some i := by
  obtain ⟨C,e,h⟩ := exists_scores_uniform
  refine ⟨C,e,?_⟩
  intro B G H instB instG instH decH groupG groupH m k w π hπ index
  obtain ⟨score,hs,he⟩ := h B G H m k w π index
  refine ⟨(firstMin m (scoreBits B H w)).subst score, ?_, ?_⟩
  · rw [Frame.subst_size]
    exact Nat.add_le_add hs (firstMin_size ..)
  · intro x child base mean haddr fits i
    rw [Frame.subst_eval, firstMin_eval]
    let a (j : Fin m) := numerator π (counts x false) (counts x true) (child j)
    let b (j : Fin m) := conditionalScore π (fun t g => (counts x false t g : ℚ) - base t)
        (fun t g => (counts x true t g : ℚ)) mean (child j)
    have ha : (fun l => value (fun d => score.eval x (l,d))) = a := funext (he x child haddr fits)
    rw [ha]
    change (List.finRange m).argmin a = some i ↔ (List.finRange m).argmin b = some i
    rw [argmin_congr a b (fun j l => (score_le_iff π hπ _ _ base mean (child j) (child l)).symm)]

omit [Fintype H] [DecidableEq H] [Group H] in
/-- Reading a flagged ordinal recovers exactly the selected child in the manuscript's list. -/
theorem chosen_child {m : ℕ} (child : Fin m → H) (s : H → ℚ) {i : Fin m}
    (h : (List.finRange m).argmin (s ∘ child) = some i) :
    chooseResidue s (List.ofFn child) = some (child i) := by
  simp only [chooseResidue, argmin_map, h, Option.map_some]

end PackedDeckChoice

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDeckScoreCost
section
/-! # Output-linear bit costs of one conditional deck digit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckScore

/-- Sorting-and-scan overhead is cubic in the index and record widths per physical lane. -/
theorem queryCost_le (b k w : ℕ) : queryCost b k w ≤ 2^b * (150*(b+k+w+1)^3) := by
  unfold queryCost
  apply Nat.mul_le_mul_left
  ring_nf
  omega

/-- Logarithmic batch widths together with the numerical input width control all score words. -/
def workBits (B G H : Type*) [Fintype B] [Fintype G] [Fintype H] (k w : ℕ) :=
  batchBits G H + batchBits (B × H) Unit + k + w + 1

private theorem padded_le (U Q : Type*) [Fintype U] [Fintype Q] :
    2^(batchBits U Q) ≤ 2*(Fintype.card U + Fintype.card Q + 1) := by
  by_cases h : 0 < Fintype.card U + Fintype.card Q
  · exact (PackedHistogram.layout_size U Q h).le.trans (by omega)
  · have hz : Fintype.card U + Fintype.card Q = 0 := by omega
    simp [batchBits, hz]

/-- A per-child estimate linear in the tile counts, up to a polynomial in the input word
width and the logarithms of the batch lengths. The factor involving the number of relative
bins is fixed throughout the product-cover tower. -/
theorem childCost_le (B G H : Type*) [Fintype B] [Fintype G] [Fintype H] (k w C e : ℕ) :
    childCost B G H k w C e ≤
      2 + 600*Fintype.card B*(Fintype.card G+Fintype.card H+1)*(workBits B G H k w)^3 +
      Fintype.card B*Fintype.card H*C*(w+1)^e +
      2400*(Fintype.card B*Fintype.card H+2)*(workBits B G H k w)^3 := by
  let b₁ := batchBits G H
  let b₂ := batchBits (B × H) Unit
  let L := workBits B G H k w
  have h₁ : b₁+k+w+1 ≤ L := by simp [b₁, L, workBits]
  have hwidth : scoreBits B H w = 2*w+b₂ := by simp [sumBits, batchBits, b₂]
  have h₂ : b₂+0+scoreBits B H w+1 ≤ 2*L := by rw [hwidth]; dsimp [L,workBits,b₂]; omega
  have q₁ : queryCost b₁ k w ≤ (2*(Fintype.card G + Fintype.card H + 1))*(150*L^3) :=
    (queryCost_le ..).trans (Nat.mul_le_mul (padded_le G H)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ _)))
  have q₂ : queryCost b₂ 0 (scoreBits B H w) ≤
      (2*(Fintype.card B*Fintype.card H+2))*(150*(2*L)^3) := by
    apply (queryCost_le ..).trans
    apply Nat.mul_le_mul _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₂ _))
    simpa only [Fintype.card_prod, Fintype.card_unit, Nat.add_assoc] using padded_le (B × H) Unit
  change 1 + (2*Fintype.card B)*queryCost b₁ k w +
    (1 + Fintype.card (B × H)*(C*(w+1)^e) + queryCost b₂ 0 (scoreBits B H w)) ≤ _
  calc
    _ ≤ 1 + (2*Fintype.card B)*((2*(Fintype.card G+Fintype.card H+1))*(150*L^3)) +
        (1 + Fintype.card (B × H)*(C*(w+1)^e) + (2*(Fintype.card B*Fintype.card H+2))*(150*(2*L)^3)) := by
      gcongr
    _ = _ := by simp only [Fintype.card_prod, L]; ring

end PackedDeckScore

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0330x0
section


-- SOURCE OAI.Computability.BorderVNP.CoverDeckDigitRead
section
/-! # Reading the selected child of a product-cover residue -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open VPVNP.VerifierNetwork (Frame)

/-- Read the ordinary child address whose flag is set. -/
noncomputable def readFlagged (m k : ℕ) : Frame ((Fin m × Fin k) ⊕ Fin m) (Fin k) :=
  (Frame.initial id).step fun b => PackedChoiceMux.read Sum.inr (fun j => .inl (j,b))

theorem readFlagged_size (m k : ℕ) : (readFlagged m k).size ≤ k*(4*m+1) := by
  unfold readFlagged
  exact (Frame.step_size_le _ _ (4*m+1) (fun _ => PackedChoiceMux.read_size _ _)).trans (by simp)

/-- A one-hot first-minimum flag selects precisely that row's wire value. -/
theorem readFlagged_eval (m k : ℕ) (x : (Fin m × Fin k) ⊕ Fin m → Bool) (j : Fin m)
    (h : ∀ i, x (.inr i) = true ↔ i = j) (b : Fin k) :
    (readFlagged m k).eval x b = x (.inl (j,b)) := by
  have hid : (Frame.initial id).eval x = x := funext (Frame.initial_eval id x)
  simpa [readFlagged,hid] using PackedChoiceMux.read_eval Sum.inr (fun i => Sum.inl (i,b)) x j h

/-- Gate bound for one complete digit, including the translated lookup keys,
two batched histograms per bin, the score comparisons, and the child read. -/
noncomputable def digitCost (B : Type*) [Fintype B] (q d l w U t C e : ℕ) : ℕ :=
  (childrenFrame q d).size + 1 + (childCount q d * (Fintype.card (Fin q → Deck (d+1)) * q)) *
      (3 * width (d+1) + U * (d+1+1)^t) +
    (1 + childCount q d * PackedDeckScore.childCost B (Fin q → Deck l) (Fin q → Deck (d+1))
        (keyWidth q (d+1)) w C e +
      childCount q d * ((15*PackedDeckScore.scoreBits B (Fin q → Deck (d+1)) w+3)*childCount q d+1)) +
    keyWidth q (d+1)*(4*childCount q d+1)

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverDeckDigitCost
section
/-!
# Bit costs of conditional digit selection on the product cover

The sparse key embedding bounds the logarithms in the histogram circuit.
Surjective reduction bounds each intermediate volume by the number of
full-depth product tiles. These two bounds give a single linear volume
factor for the entire search.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open PackedDeckScore

private abbrev Tiles (q l : ℕ) := Fin q → Deck l

private theorem card_mono (q : ℕ) {d l : ℕ} (h : d ≤ l) :
    Fintype.card (Tiles q d) ≤ Fintype.card (Tiles q l) :=
  Fintype.card_le_of_surjective _ (productReduction_surjective q h)

private theorem key_width (q : ℕ) {d l w : ℕ} (h : d ≤ l) :
    keyWidth q d ≤ (90*q)*(l+w+1) := by
  change q*(30*(d+1)*3) ≤ _
  calc
    _ = (90*q)*(d+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

private def widthFactor (b q : ℕ) := 270*q+b+5

private theorem digitWidths (B : Type*) [Fintype B] (q : ℕ) {d l : ℕ} (h : d ≤ l) (w : ℕ) :
    workBits B (Tiles q l) (Tiles q d) (keyWidth q d) w ≤
      widthFactor (Fintype.card B) q * (l+w+1) ∧
    scoreBits B (Tiles q d) w ≤ widthFactor (Fintype.card B) q * (l+w+1) := by
  let b := Fintype.card B
  let K := keyWidth q l
  let S := l+w+1
  have hG : Fintype.card (Tiles q l) ≤ 2^K := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ (productKey q l).injective
  have hH := (card_mono q h).trans hG
  have a : batchBits (Tiles q l) (Tiles q d) ≤ K+1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ]
    omega
  have b' : batchBits (B × Tiles q d) Unit ≤ b+K := by
    apply Nat.clog_le_of_le_pow
    rw [Fintype.card_prod,Fintype.card_unit,pow_add]
    change b * _ + 1 ≤ _
    calc
      _ ≤ b * 2^K + 2^K := Nat.add_le_add (Nat.mul_le_mul_left _ hH) Nat.one_le_two_pow
      _ = (b+1)*2^K := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ b.lt_two_pow_self
  have hl : K ≤ 90*q*S := key_width q (le_refl l)
  have hd : keyWidth q d ≤ 90*q*S := key_width q h
  have h270 : 270*q*S = 3*(90*q*S) := by ring
  have hw : w+1 ≤ S := by dsimp [S]; omega
  have hb : b ≤ b*S := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  change _ ≤ widthFactor b q * S ∧ _ ≤ widthFactor b q * S
  constructor
  · unfold workBits widthFactor
    rw [Nat.add_mul, Nat.add_mul]
    omega
  · have hs : scoreBits B (Tiles q d) w = 2*w+batchBits (B × Tiles q d) Unit := by
      simp [sumBits,batchBits]
    rw [hs]
    unfold widthFactor
    rw [Nat.add_mul, Nat.add_mul]
    omega

private def childFactor (b A C : ℕ) :=
  2 + 1800*b*A^3 + b*C + 2400*(b+2)*A^3

private theorem child_cost_bound (B : Type*) [Fintype B] (q : ℕ) {d l : ℕ} (h : d ≤ l)
    (w C e p : ℕ) (he : e ≤ p) (hp : 3 ≤ p) :
    childCost B (Tiles q l) (Tiles q d) (keyWidth q d) w C e ≤
      Fintype.card (Tiles q l) * childFactor (Fintype.card B) (widthFactor (Fintype.card B) q) C *
        (l+w+1)^p := by
  let V := Fintype.card (Tiles q l)
  let b := Fintype.card B
  let A := widthFactor b q
  let S := l+w+1
  let P := S^p
  have hV : 1 ≤ V := Fintype.card_pos
  have hP : 1 ≤ P := Nat.pow_pos (Nat.succ_pos _)
  have hH : Fintype.card (Tiles q d) ≤ V := card_mono q h
  have hc : Fintype.card (Tiles q l)+Fintype.card (Tiles q d)+1 ≤ 3*V := by
    change V+_+1 ≤ _; omega
  have hb : b*Fintype.card (Tiles q d)+2 ≤ (b+2)*V := by
    rw [add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hH) (by omega)
  have hx : workBits B (Tiles q l) (Tiles q d) (keyWidth q d) w ^3 ≤ A^3*P := by
    apply (Nat.pow_le_pow_left (digitWidths B q h w).1 3).trans
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hp)
  have hw : (w+1)^e ≤ P :=
    (Nat.pow_le_pow_left (show w+1 ≤ S by dsimp [S]; omega) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) he)
  have hvp : 1 ≤ V*P := Nat.mul_pos hV hP
  apply (childCost_le B (Tiles q l) (Tiles q d) _ w C e).trans
  calc
    _ ≤ 2*(V*P) + 600*b*(3*V)*(A^3*P) + b*V*C*P + 2400*((b+2)*V)*(A^3*P) := by
      change 2 + 600*b*_ * _ + b*_ * C * _ + 2400*(b*_+2)*_ ≤ _
      gcongr
      · omega
    _ = V * childFactor b A C * P := by unfold childFactor; ring

/-- All levels of the tower use a common gate bound linear in the full
product-cover volume and polynomial in the depth and numerical bit width. -/
theorem digitCost_uniform (B : Type*) [Fintype B] (q U t C e : ℕ) :
    ∃ D p : ℕ, ∀ l w d : ℕ, 1 ≤ d → d+1 ≤ l →
      digitCost B q d l w U t C e ≤ Fintype.card (Fin q → Deck l) * D * (l+w+1)^p := by
  let b := Fintype.card B
  let K := 90*q
  let M := 7^(3*q)
  let A := widthFactor b q
  let E := childFactor b A C
  let p := t+e+3
  let D := 3*K+1+5*M*K+1+M*q*(90+U)+(1+M*E+M*((15*A+3)*M+1))+K*(4*M+1)
  refine ⟨D,p,?_⟩
  intro l w d hd hl
  let V := Fintype.card (Tiles q l)
  let S := l+w+1
  let P := S^p
  have hV : 1 ≤ V := Fintype.card_pos
  have hS : 1 ≤ S := Nat.succ_pos _
  have hP : S ≤ P := by
    simpa only [pow_one] using Nat.pow_le_pow_right hS (show 1 ≤ p by dsimp [p]; omega)
  have h1 : 1 ≤ P := hS.trans hP
  have hVP : 1 ≤ V*P := Nat.mul_pos hV h1
  have hPV : P ≤ V*P := Nat.le_mul_of_pos_left _ hV
  have hH : Fintype.card (Tiles q (d+1)) ≤ V := card_mono q hl
  have hF : Fintype.card (Tiles q d) ≤ V := card_mono q (by omega)
  have hM : childCount q d ≤ M := childCount_le q d hd
  have hkd : keyWidth q d ≤ K*P :=
    (key_width q (show d ≤ l by omega)).trans (Nat.mul_le_mul_left _ hP)
  have hk : keyWidth q (d+1) ≤ K*P :=
    (key_width q hl).trans (Nat.mul_le_mul_left _ hP)
  have hku : keyWidth q (d+1) ≤ K*(V*P) := hk.trans (Nat.mul_le_mul_left _ hPV)
  have hW : width (d+1) ≤ 30*P :=
    Nat.mul_le_mul_left _ ((show d+1+1 ≤ S by dsimp [S]; omega).trans hP)
  have ht : (d+1+1)^t ≤ P :=
    (Nat.pow_le_pow_left (show d+1+1 ≤ S by dsimp [S]; omega) _).trans
      (Nat.pow_le_pow_right hS (show t ≤ p by dsimp [p]; omega))
  have hscore : scoreBits B (Tiles q (d+1)) w ≤ A*(V*P) :=
    (digitWidths B q hl w).2.trans (Nat.mul_le_mul_left _ (hP.trans hPV))
  have hchild : childCost B (Tiles q l) (Tiles q (d+1)) (keyWidth q (d+1)) w C e ≤ V*E*P :=
    child_cost_bound B q hl w C e p (by dsimp [p]; omega) (by dsimp [p]; omega)
  have hf : (childrenFrame q d).size ≤ V*(3*(K*P)+P)+(M*(K*P))*(V*4+V) := by
    apply (childrenFrame_size q d).trans
    gcongr
  unfold digitCost
  calc
    _ ≤ (V*(3*(K*P)+P)+(M*(K*P))*(V*4+V)) + (V*P) +
        (M*(V*q))*(3*(30*P)+U*P) +
        (V*P+M*(V*E*P)+M*((15*(A*(V*P))+3*(V*P))*M+(V*P))) +
        (K*(V*P))*(4*M+1) := by
      gcongr
      · omega
    _ = V*D*P := by unfold D; ring

/-- Summing the valid digit budgets through level `l` preserves one volume
factor, with one extra power of the common depth/bit-width bound. -/
theorem digitCost_sum (B : Type*) [Fintype B] (q U t C e : ℕ) :
    ∃ D p : ℕ, ∀ l w : ℕ,
      ∑ d ∈ (Finset.range l).filter (1 ≤ ·), digitCost B q d l w U t C e ≤
        Fintype.card (Fin q → Deck l) * D * (l+w+1)^p := by
  obtain ⟨D,p,h⟩ := digitCost_uniform B q U t C e
  refine ⟨D,p+1,?_⟩
  intro l w
  let budget := Fintype.card (Tiles q l) * D * (l+w+1)^p
  calc
    _ ≤ ∑ _d ∈ (Finset.range l).filter (1 ≤ ·), budget := by
      apply Finset.sum_le_sum
      intro d hd
      obtain ⟨hdl,hd⟩ := Finset.mem_filter.mp hd
      exact h l w d hd (Finset.mem_range.mp hdl)
    _ ≤ l * budget := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      apply Nat.mul_le_mul_right
      exact (Finset.card_filter_le ..).trans_eq (Finset.card_range _)
    _ ≤ (l+w+1)*budget := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by unfold budget; rw [pow_succ]; ring

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverDeckDigitFrames
section
/-!
# Boolean circuits for a complete conditional deck-digit choice

The only variable inputs are the two physical count arrays and the current
product tile. Relative-bin means cancel in the comparisons, so one circuit
works for all rational centering constants. Its output is the child chosen
by the exact rational routine in the manuscript.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open VPVNP.VerifierNetwork (Frame)

/-- Prior and candidate physical count arrays on the full cover. -/
abbrev CountBits (B : Type*) (q l w : ℕ) := Bool × B × (Fin q → Deck l) × Fin w

/-- A nonnegative bin count represented by ordinary most-significant-first wires. -/
def physicalCount {B : Type*} {q l w : ℕ} (z : CountBits B q l w → Bool)
    (s : Bool) (b : B) (g : Fin q → Deck l) : ℕ :=
  ParseBatchSort.value fun j => z (s,b,g,j)

/-- The complete deterministic digit circuit and its explicit gate bound,
uniform in the number of factors, full depth, digit position and word width. -/
theorem digit_frames :
    ∃ U t C e : ℕ, ∀ (B : Type) [Fintype B] (q d l w : ℕ) (hle : d+1 ≤ l),
      ∃ f : Frame (CountBits B q l w ⊕ Fin (keyWidth q d)) (Fin (keyWidth q (d+1))),
        f.size ≤ digitCost B q d l w U t C e ∧
        ∀ (z : CountBits B q l w → Bool) (u : Fin q → Deck d) (base mean : B → ℚ),
          (∀ s b, (∑ g, physicalCount z s b g) < 2^w) →
          ∃ v, CoverDeck.chooseResidue (CoverDeck.conditionalScore (productReduction q hle)
            (fun b g => (physicalCount z false b g : ℚ) - base b)
            (fun b g => (physicalCount z true b g : ℚ)) mean) (digitChildren q d u) = some v ∧
            f.eval (Sum.elim z (keyWord q d u)) = keyWord q (d+1) v := by
  obtain ⟨U,t,makeRequest⟩ := childRequests_frames
  obtain ⟨C,e,makeChoice⟩ := PackedDeckChoice.exists_choices
  refine ⟨U,t,C,e,?_⟩
  intro B instB q d l w hle
  let m := childCount q d
  let k := keyWidth q (d+1)
  let Raw := CountBits B q l w
  let Parent := Fin (keyWidth q d)
  let Children := Fin m × Fin k
  let Reads := Fin m × (Fin q → Deck (d+1)) × Fin k
  let Src := Raw ⊕ Parent
  let Mid := Src ⊕ (Children ⊕ Reads)
  let π := productReduction q hle
  obtain ⟨req,hr,child,translate⟩ := makeRequest q d
  obtain ⟨decide,hs,choice⟩ := makeChoice B (Fin q → Deck l) (Fin q → Deck (d+1))
    m k w π (productReduction_surjective q hle) (productKey q (d+1))
  let moved : Frame Src (Children ⊕ Reads) := req.subst (Frame.initial Sum.inr)
  let before : Frame Src Mid := moved.withInput
  let inputs : Frame Mid (Raw ⊕ Reads) :=
    Frame.initial (Sum.elim (fun b => .inl (.inl b)) (fun r => .inr (.inr r)))
  let view : Frame Mid (Children ⊕ Fin m) := (decide.subst inputs).withInput.select
    (Sum.elim (fun c => .inl (.inr (.inl c))) Sum.inr)
  let f := (readFlagged m k).subst (view.subst before)
  refine ⟨f,?_,?_⟩
  · have h := Nat.add_le_add (Nat.add_le_add hr hs) (readFlagged_size m k)
    have hb : before.size = req.size := (Frame.withInput_size moved).trans (by simp [moved])
    simpa [f,view,inputs,hb,digitCost,m,k] using h
  · intro z u base mean fits
    let kids := childAt q d u
    let a : Src → Bool := Sum.elim z (keyWord q d u)
    let ch : Children → Bool := fun p => keyWord q (d+1) (kids p.1) p.2
    let read : Reads → Bool := fun p => keyWord q (d+1) (kids p.1 * p.2.1) p.2.2
    let mid : Mid → Bool := Sum.elim a (Sum.elim ch read)
    let x : Raw ⊕ Reads → Bool := Sum.elim z read
    have hparent : (Frame.initial (Sum.inr : Parent → Src)).eval a = keyWord q d u := by
      funext b
      simp [a]
    have hmoved : moved.eval a = req.eval (keyWord q d u) := by
      funext p; simp only [moved,Frame.subst_eval,hparent]
    have hbefore : before.eval a = mid := by
      funext j
      rcases j with j | (j | j)
      · exact Frame.withInput_eval_inl moved a j
      · exact (Frame.withInput_eval_inr moved a (.inl j)).trans
          ((congrFun hmoved (.inl j)).trans (child u j.1 j.2))
      · exact (Frame.withInput_eval_inr moved a (.inr j)).trans
          ((congrFun hmoved (.inr j)).trans (translate u j.1 j.2.1 j.2.2))
    have hx : inputs.eval mid = x := by funext j; cases j <;> simp [inputs,mid,a,x]
    let score := CoverDeck.conditionalScore π
      (fun b g => (physicalCount z false b g : ℚ) - base b)
      (fun b g => (physicalCount z true b g : ℚ)) mean
    have haddr (i : Fin m) (v : Fin q → Deck (d+1)) :
        PackedDeckScore.translated x i v = (productKey q (d+1) (kids i * v)).val := rfl
    have hfit s b v : CoverDeck.histogram π (PackedDeckScore.counts x s b) v < 2^w :=
      (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans_lt (fits s b)
    have hflags (i : Fin m) : decide.eval x i = true ↔
        (List.finRange m).argmin (score ∘ kids) = some i :=
      choice x kids base mean haddr hfit i
    obtain ⟨j,hj⟩ : ∃ j, (List.finRange m).argmin (score ∘ kids) = some j := by
      cases h : (List.finRange m).argmin (score ∘ kids) with
      | some i => exact ⟨i,rfl⟩
      | none =>
        have hl := congrArg List.length (List.argmin_eq_none.mp h)
        have hp := childCount_pos q d
        simp [m] at hl
        omega
    refine ⟨kids j,?_,?_⟩
    · simpa only [kids,childAt_list] using PackedDeckChoice.chosen_child kids score hj
    · have winner (i : Fin m) : view.eval mid (.inr i) = true ↔ i = j := by
        simp only [view,Frame.select_eval,Sum.elim_inr,Frame.withInput_eval_inr,Frame.subst_eval,hx]
        rw [hflags i,hj,Option.some.injEq]
        exact eq_comm
      have selected (b : Fin k) : view.eval mid (.inl (j,b)) = keyWord q (d+1) (kids j) b := by
        simp [view,mid,ch]
      funext b
      simp only [f,Frame.subst_eval]
      change (readFlagged m k).eval ((view.subst before).eval a) b = _
      have hv : (view.subst before).eval a = view.eval mid := by
        funext i; simp [hbefore]
      rw [hv]
      exact (readFlagged_eval m k (view.eval mid) j winner b).trans (selected b)

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverDeckRefinementFrame
section
/-! # A near-linear circuit for the complete deck refinement

Starting from the unique level-one residue, successive digit circuits refine
the chosen product address. Each layer retains direct references to the two
original count arrays. The final address agrees with the deterministic
minimum-score choice and its squared-deviation increment meets the uniform
deck average.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open VPVNP.VerifierNetwork (Frame)

/-- Center the prior histogram by its fixed mean and read the candidate
histogram from its second, uncentered bank. -/
def centeredPrior {B : Type*} {q l w : ℕ} (z : CountBits B q l w → Bool) (base : B → ℚ)
    (b : B) (g : Fin q → Deck l) : ℚ := (physicalCount z false b g : ℚ) - base b

/-- The raw candidate bin counts as exact rationals. -/
def candidateCounts {B : Type*} {q l w : ℕ} (z : CountBits B q l w → Bool)
    (b : B) (g : Fin q → Deck l) : ℚ := physicalCount z true b g

/-- All the refinement steps share a single physical input. The chosen output
is exactly the canonical first-minimizing translation of the full tower. -/
theorem refinement_frames (B : Type) [Fintype B] (q : ℕ) :
    ∃ D p : ℕ, ∀ k w : ℕ,
      ∃ f : Frame (CountBits B q (1+k) w) (Fin (keyWidth q (1+k))),
      f.size ≤ Fintype.card (Fin q → Deck (1+k))*D*(1+k+w+1)^p ∧
      ∀ (z : CountBits B q (1+k) w → Bool) (base mean : B → ℚ),
        (∀ s b, (∑ g, physicalCount z s b g) < 2^w) →
        ∃ v, refineDigits q 1 (1+k) (centeredPrior z base) (candidateCounts z) mean 1 k le_rfl =
          some v ∧ f.eval z = keyWord q (1+k) v := by
  obtain ⟨U,t,C,e,hdigit⟩ := digit_frames
  obtain ⟨D,p,hcost⟩ := digitCost_uniform B q U t C e
  refine ⟨D+keyWidth q 1,p+1,?_⟩
  intro k w
  let l := 1+k
  let V := Fintype.card (Fin q → Deck l)
  let S := l+w+1
  let stepCost := V*D*S^p
  have build (j : ℕ) (hj : 1+j ≤ l) :
      ∃ f : Frame (CountBits B q l w) (Fin (keyWidth q (1+j))),
      f.size ≤ keyWidth q 1+j*stepCost ∧
      ∀ (z : CountBits B q l w → Bool) (base mean : B → ℚ),
        (∀ s b, (∑ g, physicalCount z s b g) < 2^w) →
        ∃ v, refineDigits q 1 l (centeredPrior z base) (candidateCounts z) mean 1 j hj = some v ∧
          f.eval z = keyWord q (1+j) v := by
    induction j with
    | zero =>
      let src := Frame.initial (Empty.elim : Empty → CountBits B q l w)
      let literal (b : Fin (keyWidth q 1)) :
          BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr Empty :=
        .const (keyWord q 1 1 b)
      refine ⟨src.step literal, ?_, ?_⟩
      · simpa [src] using Frame.step_size_le src literal 1 (fun _ => le_rfl)
      · intro z base mean _
        exact ⟨1,rfl,funext fun b => (Frame.step_eval src literal z b).trans rfl⟩
    | succ j ih =>
      obtain ⟨prev,hp,he⟩ := ih (by omega)
      obtain ⟨next,hn,he'⟩ := hdigit B q (1+j) l w hj
      refine ⟨next.subst prev.withInput, ?_, ?_⟩
      · have hnext : next.size ≤ stepCost := hn.trans (hcost l w (1+j) (by omega) hj)
        simpa only [Frame.subst_size,Frame.withInput_size,Nat.succ_mul,Nat.add_assoc] using
          Nat.add_le_add hp hnext
      · intro z base mean fits
        obtain ⟨u,hu,hu'⟩ := he z base mean fits
        obtain ⟨v,hv,hv'⟩ := he' z u base mean fits
        have hread : prev.withInput.eval z = Sum.elim z (keyWord q (1+j) u) := by
          funext i
          cases i <;> simp [hu']
        refine ⟨v, ?_, ?_⟩
        · rw [refineDigits,hu,Option.bind_some]
          exact hv
        · funext b
          rw [Frame.subst_eval,hread]
          exact congrFun hv' b
  obtain ⟨f,hf,he⟩ := build k le_rfl
  refine ⟨f, ?_, he⟩
  have hV : 1 ≤ V := Fintype.card_pos
  have hS : 1 ≤ S := Nat.succ_pos _
  have hk : k ≤ S := by dsimp [S,l]; omega
  have hroot : keyWidth q 1 ≤ V*(keyWidth q 1)*S^(p+1) :=
    (Nat.le_mul_of_pos_left _ hV).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hS))
  calc
    f.size ≤ keyWidth q 1 + k*stepCost := hf
    _ ≤ V*(keyWidth q 1)*S^(p+1) + S*stepCost :=
      Nat.add_le_add hroot (Nat.mul_le_mul_right stepCost hk)
    _ = V*(D+keyWidth q 1)*S^(p+1) := by dsimp only [stepCost]; rw [pow_succ]; ring

/-- A circuit whose size is linear in the volume up to a polynomial in depth
and word length outputs a translation meeting the unconditional squared-
deviation bound for the actual input counts, including arbitrary rational
centering constants. -/
theorem translationChoice_frames (B : Type) [Fintype B] (q : ℕ) :
    ∃ D p : ℕ, ∀ (l w : ℕ), 1 ≤ l →
      ∃ f : Frame (CountBits B q l w) (Fin (keyWidth q l)),
      f.size ≤ Fintype.card (Fin q → Deck l)*D*(l+w+1)^p ∧
      ∀ (z : CountBits B q l w → Bool) (base mean : B → ℚ),
        (∀ s b, (∑ g, physicalCount z s b g) < 2^w) →
        ∃ v : Fin q → Deck l, f.eval z = keyWord q l v ∧
          CoverDeck.increment (centeredPrior z base) (candidateCounts z) mean v ≤
            (∑ h, CoverDeck.increment (centeredPrior z base) (candidateCounts z) mean h) /
              Fintype.card (Fin q → Deck l) := by
  obtain ⟨D,p,make⟩ := refinement_frames B q
  refine ⟨D,p,?_⟩
  intro l w hl
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hl
  obtain ⟨f,hs,he⟩ := make k w
  refine ⟨f,hs,?_⟩
  intro z base mean fits
  obtain ⟨v,hv,hev⟩ := he z base mean fits
  obtain ⟨u,hu,havg⟩ := refineDigits_uniform q k (centeredPrior z base) (candidateCounts z) mean
  rw [hv,Option.some.injEq] at hu
  exact ⟨v,hev,hu.symm ▸ havg⟩

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedCellAddressCircuit
section
/-! # Physical cell address circuit

The endpoint pointers are resolved by a shared batched lookup in the public site
directory. A stable segmented prefix scan orders internal wires, site staging
storage, and supplied endpoints. Zero-width markers return the ends of all three
regions for every cell. The public row capacities are fixed across histories.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddressCircuit

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork Function
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

open scoped Classical

/-- All possible external incidences, ordered by source, destination, then port. -/
abbrev End (m n : ℕ) := (Fin m ⊕ Fin m) ⊕ Fin n

/-- Rows of the stable scan, including a zero-width total marker per cell after each region. -/
abbrev Row (s m n C : ℕ) := ((Fin m ⊕ Fin C) ⊕ (Fin s ⊕ Fin C)) ⊕ (End m n ⊕ Fin C)

/-- Number of slots before power-of-two padding. -/
def count (s m n C : ℕ) : ℕ := ((m+C)+(s+C))+(((m+m)+n)+C)

/-- Static physical order of the entire descriptor batch. -/
def order (s m n C : ℕ) : Row s m n C ≃ Fin (count s m n C) :=
  (((finSumFinEquiv.sumCongr finSumFinEquiv).trans finSumFinEquiv).sumCongr
    ((((finSumFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv).sumCongr
      (Equiv.refl _)).trans finSumFinEquiv)).trans finSumFinEquiv

/-- Public field pins. Site keys and total marker cell keys use static code maps. -/
structure Fields (s m n C d k w : ℕ) (σ : Type*) where
  /-- Hardwired public IDs of the site directory rows. -/
  sites : Fin s ↪ Fin (2^d)
  /-- Cell IDs in the returned total rows. -/
  cells : Fin C ↪ Fin (2^k)
  /-- Dynamic cell placement from the public site directory. -/
  owner : Fin s → Fin k → σ
  /-- Dynamic source, destination, or attachment site pointer. -/
  ptr : End m n → Fin d → σ
  /-- Current physical cable widths, zero for holes. -/
  edgeWidth : Fin m → Fin w → σ
  /-- Private staging length, zero for empty site slots. -/
  auxWidth : Fin s → Fin w → σ
  /-- Width of each argument bundle. -/
  portWidth : Fin n → Fin w → σ

variable {s m n C d k w : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

/-- One lookup resolves every physical cable and argument endpoint to a cell ID. -/
noncomputable def labels : Frame σ (End m n × Fin k) :=
  PackedLookup.lookup (layout (Fin s) (End m n)) F.sites
    (fun u j => .input (F.owner u j)) (fun e j => .input (F.ptr e j))

/-- If the pointer refers to a given public site, its resolved label is the cell word there. -/
theorem labels_value (x : σ → Bool) (e : End m n) (v : Fin s) (h : value (x ∘ F.ptr e) = (F.sites v).val) :
    value (fun j => (labels F).eval x (e,j)) = value (x ∘ F.owner v) :=
  PackedLookup.lookup_value _ _ _ _ x e v h

abbrev Work (σ : Type*) (m n k : ℕ) := σ ⊕ (End m n × Fin k)

def loc (e : End m n) (j : Fin k) : Expr (Work σ m n k) := .input (.inr (e,j))

def same (e : Fin m) : Expr (Work σ m n k) := ParseRecords.eqWord (loc (.inl (.inl e))) (loc (.inl (.inr e)))

noncomputable def key : Row s m n C → Fin k → Expr (Work σ m n k)
  | .inl (.inl (.inl e)) => loc (.inl (.inl e))
  | .inl (.inr (.inl v)) => fun j => .input (.inl (F.owner v j))
  | .inr (.inl e) => loc e
  | .inl (.inl (.inr c)) | .inl (.inr (.inr c)) | .inr (.inr c) => fixed (F.cells c)

def wt : Row s m n C → Fin w → Expr (Work σ m n k)
  | .inl (.inl (.inl e)), j => (same e).and (.input (.inl (F.edgeWidth e j)))
  | .inl (.inr (.inl v)), j => .input (.inl (F.auxWidth v j))
  | .inr (.inl (.inl (.inl e))), j | .inr (.inl (.inl (.inr e))), j =>
    (same e).not.and (.input (.inl (F.edgeWidth e j)))
  | .inr (.inl (.inr p)), j => .input (.inl (F.portWidth p j))
  | _, _ => .const false

/-- The dynamic public quantities consumed by the weighted scan. -/
structure Data (s m n : ℕ) where
  /-- Resolved endpoint cell IDs. -/
  loc : End m n → ℕ
  /-- Current cell for each site. -/
  owner : Fin s → ℕ
  /-- Active cable widths. -/
  edge : Fin m → ℕ
  /-- Staging region lengths. -/
  aux : Fin s → ℕ
  /-- Supplied argument widths. -/
  port : Fin n → ℕ

/-- Decode the actual input and resolved cell words. -/
noncomputable def data (x : σ → Bool) : Data s m n where
  loc e := value fun j => (labels F).eval x (e,j)
  owner v := value (x ∘ F.owner v)
  edge e := value (x ∘ F.edgeWidth e)
  aux v := value (x ∘ F.auxWidth v)
  port p := value (x ∘ F.portWidth p)

/-- Cell key attached to each scanned row. -/
def Data.address (a : Data s m n) (code : Fin C → ℕ) : Row s m n C → ℕ
  | .inl (.inl (.inl e)) => a.loc (.inl (.inl e))
  | .inl (.inr (.inl v)) => a.owner v
  | .inr (.inl e) => a.loc e
  | .inl (.inl (.inr c)) | .inl (.inr (.inr c)) | .inr (.inr c) => code c

/-- A wire contributes to the private prefix or to both crossing endpoint columns. -/
def Data.weight (a : Data s m n) : Row s m n C → ℕ
  | .inl (.inl (.inl e)) => if a.loc (.inl (.inl e)) = a.loc (.inl (.inr e)) then a.edge e else 0
  | .inl (.inr (.inl v)) => a.aux v
  | .inr (.inl (.inl (.inl e))) | .inr (.inl (.inl (.inr e))) =>
    if a.loc (.inl (.inl e)) = a.loc (.inl (.inr e)) then 0 else a.edge e
  | .inr (.inl (.inr p)) => a.port p
  | _ => 0

theorem zero_value : ∀ t, value (fun _ : Fin t => false) = 0
  | 0 => rfl
  | t+1 => by simp [value, zero_value t]

private theorem key_value (x : σ → Bool) (r : Row s m n C) :
    wordValue ((labels F).withInput.eval x) (key F r) = (data F x).address (fun c => (F.cells c).val) r := by
  rcases r with ((e|c)|(v|c)) | (e|c) <;> simp [key, Data.address, loc, wordValue,data,StatementCircuit.Expr.eval,fixed,Function.comp_def]

private theorem same_true (x : σ → Bool) (e : Fin m) :
    (same e).eval ((labels F).withInput.eval x) = true ↔
      (data F x).loc (.inl (.inl e)) = (data F x).loc (.inl (.inr e)) := by
  rw [same,ParseRecords.eqWord_eval]
  simp only [wordValue,loc,StatementCircuit.Expr.eval,Frame.withInput_eval_inr,data]

private theorem wt_value (x : σ → Bool) (r : Row s m n C) :
    wordValue ((labels F).withInput.eval x) (wt F r) = (data F x).weight r := by
  let y := (labels F).withInput.eval x
  have eqb (e : Fin m) :
      (same e).eval y = decide ((data F x).loc (.inl (.inl e)) = (data F x).loc (.inl (.inr e))) :=
    Bool.eq_iff_iff.mpr ((same_true F x e).trans decide_eq_true_iff.symm)
  have mask (b : Bool) (z : Fin w → Bool) : value (fun i => b && z i) = if b then value z else 0 := by
    cases b <;> simp [zero_value]
  rcases r with ((e|c)|(v|c)) | (((e|e)|p)|c)
  all_goals try (simp [wt,Data.weight,wordValue,StatementCircuit.Expr.eval,zero_value,data,Function.comp_def]; done)
  all_goals
    change wordValue y _ = _
    simp only [wt, Data.weight, wordValue, StatementCircuit.Expr.eval,eqb,mask]
    by_cases h : (data F x).loc (.inl (.inl e)) = (data F x).loc (.inl (.inr e)) <;>
      simp [h]
  all_goals simp [y,data,Function.comp_def]


abbrev B (s m n C : ℕ) := Nat.clog 2 (count s m n C)

/-- The ordinal of each real row after adding zero-width power-of-two padding. -/
def slot (r : Row s m n C) : Fin (2^B s m n C) :=
  Fin.castLE (Nat.le_pow_clog (by decide) _) (order s m n C r)

noncomputable def raw (ij : Stable.Input (B s m n C) k w) : Expr (Work σ m n k) :=
  if h : ij.1.val < count s m n C then
    let r := (order s m n C).symm ⟨ij.1.val,h⟩
    ij.2.elim (key F r) (wt F r)
  else .const false

noncomputable def source : Frame σ (Stable.Input (B s m n C) k w) :=
  (labels F).withInput.step (raw F)

/-- Full Boolean circuit producing absolute compact start addresses and all region endpoints. -/
noncomputable def frame : Frame σ (Row s m n C × Fin w) :=
  ((Stable.frame (B s m n C) k w).subst (source F)).select (fun rj => (slot rj.1,rj.2))

private theorem raw_key (x : σ → Bool) (r : Row s m n C) :
    Stable.key ((source F).eval x) (slot r) = (data F x).address (fun c => (F.cells c).val) r := by
  have hx := (order s m n C r).isLt
  simp only [Stable.key,source,Frame.step_eval,slot,raw,Fin.val_castLE,hx,dite_true,
    Fin.eta,Equiv.symm_apply_apply,Sum.elim_inl]
  exact key_value F x r

private theorem raw_wt (x : σ → Bool) (r : Row s m n C) :
    Stable.weight ((source F).eval x) (slot r) = (data F x).weight r := by
  have hx := (order s m n C r).isLt
  simp only [Stable.weight,source,Frame.step_eval,slot,raw,Fin.val_castLE,hx,dite_true,
    Fin.eta,Equiv.symm_apply_apply,Sum.elim_inr]
  exact wt_value F x r

private theorem sum_rows (x : σ → Bool) (pick : Fin (2^B s m n C) → Prop) [DecidablePred pick] :
    (∑ i, if pick i then Stable.weight ((source F).eval x) i else 0) =
      ∑ r : Row s m n C, if pick (slot r) then (data F x).weight r else 0 := by
  symm
  apply Fintype.sum_of_injective slot (fun _ _ h => (order s m n C).injective (Fin.ext (congrArg (fun u : Fin (2^B s m n C) => u.val) h)))
  · intro i hi
    have hn : ¬i.val < count s m n C := fun h => hi ⟨(order s m n C).symm ⟨i.val,h⟩,by
      apply Fin.ext; simp [slot]⟩
    simp [Stable.weight,source,raw,hn,StatementCircuit.Expr.eval,zero_value]
  · intro r
    rw [raw_wt]

/-- Each address word is the exact sum of earlier physical widths in that cell. -/
theorem frame_value (x : σ → Bool)
    (fit : ∀ v, (∑ r : Row s m n C, if (data F x).address (fun c => (F.cells c).val) r = v
      then (data F x).weight r else 0) < 2^w) (r : Row s m n C) :
    value (fun j => (frame F).eval x (r,j)) = ∑ t : Row s m n C,
      if (data F x).address (fun c => (F.cells c).val) t = (data F x).address (fun c => (F.cells c).val) r ∧
        order s m n C t < order s m n C r then (data F x).weight t else 0 := by
  let y := (source F).eval x
  have hf (v : ℕ) : bucket (Stable.key y) (Stable.weight y) v < 2^w := by
    unfold bucket
    rw [sum_rows F x (fun i => Stable.key y i = v)]
    simpa only [y,raw_key] using fit v
  simp only [frame,Frame.select_eval,Frame.subst_eval]
  rw [Stable.frame_value y hf, sum_rows F x (fun t => Stable.key y t = Stable.key y (slot r) ∧ t < slot r)]
  simp only [y,raw_key]
  rfl

end Packing.CellAddressCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedCellAddressPhysical
section
/-! # The batched address scan on the actual adaptive network

A positive-width row in the scan is either a real internal cable, one real site
staging slab, one crossing incidence, or one external port. Zero-width holes
and markers contribute no slots. Site ownership is read through the actual
sparse pointers of the public input, including pointers that change between epochs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddressPhysical

open Crossing CellAddressCircuit CellAddresses ParseBatchSort Function

open scoped Classical

variable {D s m n C d k w : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

/-- Sparse raw input fields for the given branch, with zero widths in all unused rows. -/
structure Represents (x : σ → Bool) : Prop where
  /-- A placed site stores its current cell. -/
  owner : ∀ v, value (x ∘ F.owner (siteID v)) = (F.cells (cell v)).val
  /-- Each live source pointer names the actual source. -/
  src : ∀ e, value (x ∘ F.ptr (.inl (.inl (edgeID e)))) = (F.sites (siteID (N.src e))).val
  /-- Each live destination pointer names the actual destination. -/
  dst : ∀ e, value (x ∘ F.ptr (.inl (.inr (edgeID e)))) = (F.sites (siteID (N.dst e))).val
  /-- A live port names the site to which it is attached. -/
  attach : ∀ p, value (x ∘ F.ptr (.inr (portID p))) = (F.sites (siteID (N.attach p))).val
  /-- The physical cable width register. -/
  edge : ∀ e, value (x ∘ F.edgeWidth (edgeID e)) = N.width e
  /-- The per-site staging width. -/
  stage : ∀ v, value (x ∘ F.auxWidth (siteID v)) = aux v
  /-- The port width register. -/
  port : ∀ p, value (x ∘ F.portWidth (portID p)) = bits p
  /-- Reserved cable holes have no live lanes. -/
  edgeHole : ∀ i, i ∉ Set.range edgeID → value (x ∘ F.edgeWidth i) = 0
  /-- Reserved site holes have no staging words. -/
  stageHole : ∀ i, i ∉ Set.range siteID → value (x ∘ F.auxWidth i) = 0
  /-- Reserved port holes have no supplied bits. -/
  portHole : ∀ i, i ∉ Set.range portID → value (x ∘ F.portWidth i) = 0

variable {x : σ → Bool}

theorem srcKey (h : Represents N cell aux siteID edgeID portID F x) (e : N.Edge) :
    (data F x).loc (.inl (.inl (edgeID e))) = (F.cells (cell (N.src e))).val :=
  (labels_value F x _ _ (h.src e)).trans (h.owner _)

theorem dstKey (h : Represents N cell aux siteID edgeID portID F x) (e : N.Edge) :
    (data F x).loc (.inl (.inr (edgeID e))) = (F.cells (cell (N.dst e))).val :=
  (labels_value F x _ _ (h.dst e)).trans (h.owner _)

theorem portKey (h : Represents N cell aux siteID edgeID portID F x) (p : P) :
    (data F x).loc (.inr (portID p)) = (F.cells (cell (N.attach p))).val :=
  (labels_value F x _ _ (h.attach p)).trans (h.owner _)

variable (c : Fin C)

/-- The three kinds of live local word, ordered by their region in the bank. -/
abbrev Local := (N.InsideEdge cell c ⊕ {v : N.Site // cell v = c}) ⊕ Supplied N cell c

/-- The physical bit width of a local row. -/
def localWidth : Local N cell c → ℕ :=
  Sum.elim (Sum.elim (fun e => N.width e.val) (fun v => aux v.val)) (suppliedWidth N cell c)

/-- Every local row occurs once in the static sparse address circuit. -/
noncomputable def localRow : Local N cell c ↪ Row s m n C :=
  (((((Embedding.subtype _).trans edgeID).trans Embedding.inl).sumMap
    (((Embedding.subtype _).trans siteID).trans Embedding.inl)).sumMap
    (((endRow N cell c edgeID).sumMap ((Embedding.subtype _).trans portID)).trans Embedding.inl))

omit [Fintype σ] in
private theorem code_ne {u v : Fin C} (hn : u ≠ v) : (F.cells u).val ≠ (F.cells v).val :=
  fun h => hn (F.cells.injective (Fin.ext h))

theorem sourceRow (e : Boundary N cell c) (hs : cell (N.src e.val.val) = c) :
    localRow N cell siteID edgeID portID c (.inr (.inl e)) = .inr (.inl (.inl (.inl (edgeID e.val.val)))) := by
  simp [localRow,endRow,hs]

theorem destRow (e : Boundary N cell c) (hs : cell (N.src e.val.val) ≠ c) :
    localRow N cell siteID edgeID portID c (.inr (.inl e)) = .inr (.inl (.inl (.inr (edgeID e.val.val)))) := by
  simp [localRow,endRow,hs]

theorem row_key_width (h : Represents N cell aux siteID edgeID portID F x) (u : Local N cell c) :
    (data F x).address (fun v => (F.cells v).val) (localRow N cell siteID edgeID portID c u) = (F.cells c).val ∧
    (data F x).weight (localRow N cell siteID edgeID portID c u) = localWidth N cell aux c u := by
  rcases u with (e|v) | (e|p)
  · change (data F x).loc (.inl (.inl (edgeID e.val))) = _ ∧
      (if (data F x).loc (.inl (.inl (edgeID e.val))) = (data F x).loc (.inl (.inr (edgeID e.val)))
        then (data F x).edge (edgeID e.val) else 0) = _
    rw [srcKey N cell aux siteID edgeID portID F h, dstKey N cell aux siteID edgeID portID F h,
      e.property.1,e.property.2,ite_eq_left rfl]
    exact ⟨rfl,h.edge _⟩
  · exact ⟨(h.owner _).trans (congrArg (fun t => (F.cells t).val) v.property),h.stage _⟩
  · rcases e.property with hs | hd
    · rw [sourceRow N cell siteID edgeID portID c e hs]
      simp only [Data.address,Data.weight,srcKey N cell aux siteID edgeID portID F h,
        dstKey N cell aux siteID edgeID portID F h,code_ne F e.val.property,ite_false]
      exact ⟨congrArg (fun t => (F.cells t).val) hs,h.edge _⟩
    · have hs : cell (N.src e.val.val) ≠ c := fun eqn => e.val.property (eqn.trans hd.symm)
      rw [destRow N cell siteID edgeID portID c e hs]
      simp only [Data.address,Data.weight,srcKey N cell aux siteID edgeID portID F h,
        dstKey N cell aux siteID edgeID portID F h,code_ne F e.val.property,ite_false]
      exact ⟨congrArg (fun t => (F.cells t).val) hd,h.edge _⟩
  · exact ⟨(portKey N cell aux siteID edgeID portID F h _).trans (congrArg (fun t => (F.cells t).val) p.property), h.port _⟩

private theorem covered (h : Represents N cell aux siteID edgeID portID F x) (t : Row s m n C)
    (ht : (data F x).weight t ≠ 0) : ∃ c, t ∈ Set.range (localRow N cell siteID edgeID portID c) := by
  rcases t with ((i|v)|(u|v)) | (((i|i)|p)|v)
  all_goals try (exact (ht rfl).elim)
  · have hr : i ∈ Set.range edgeID := by
      by_contra hn
      exact ht (by simp [Data.weight,show (data F x).edge i = 0 from h.edgeHole i hn])
    obtain ⟨e,rfl⟩ := hr
    by_cases eqn : cell (N.src e) = cell (N.dst e)
    · exact ⟨cell (N.src e),.inl (.inl ⟨e,rfl,eqn.symm⟩),rfl⟩
    · have hn := code_ne F eqn
      exact (ht (by simp [Data.weight,srcKey N cell aux siteID edgeID portID F h,
        dstKey N cell aux siteID edgeID portID F h,hn])).elim
  · have hr : u ∈ Set.range siteID := by
      by_contra hn
      exact ht (h.stageHole u hn)
    obtain ⟨v,rfl⟩ := hr
    exact ⟨cell v,.inl (.inr ⟨v,rfl⟩),rfl⟩
  · have hr : i ∈ Set.range edgeID := by
      by_contra hn
      exact ht (by simp [Data.weight,show (data F x).edge i = 0 from h.edgeHole i hn])
    obtain ⟨e,rfl⟩ := hr
    by_cases eqn : cell (N.src e) = cell (N.dst e)
    · exact (ht (by simp [Data.weight,srcKey N cell aux siteID edgeID portID F h,
        dstKey N cell aux siteID edgeID portID F h,eqn])).elim
    · refine ⟨cell (N.src e),.inr (.inl ⟨⟨e,eqn⟩,.inl rfl⟩),?_⟩
      simp [localRow,endRow]
  · have hr : i ∈ Set.range edgeID := by
      by_contra hn
      exact ht (by simp [Data.weight,show (data F x).edge i = 0 from h.edgeHole i hn])
    obtain ⟨e,rfl⟩ := hr
    by_cases eqn : cell (N.src e) = cell (N.dst e)
    · exact (ht (by simp [Data.weight,srcKey N cell aux siteID edgeID portID F h,
        dstKey N cell aux siteID edgeID portID F h,eqn])).elim
    · refine ⟨cell (N.dst e),.inr (.inl ⟨⟨e,eqn⟩,.inr rfl⟩),?_⟩
      simp [localRow,endRow,eqn]
  · have hr : p ∈ Set.range portID := by
      by_contra hn
      exact ht (h.portHole p hn)
    obtain ⟨p,rfl⟩ := hr
    exact ⟨cell (N.attach p),.inr (.inr ⟨p,rfl⟩),rfl⟩

variable [Fintype P]

/-- Reindex the circuit's positive-width rows in one cell by the actual network words there. -/
theorem physical_sum (h : Represents N cell aux siteID edgeID portID F x) (pick : Row s m n C → Prop)
    [DecidablePred pick] :
    (∑ r : Row s m n C, if (data F x).address (fun v => (F.cells v).val) r = (F.cells c).val ∧ pick r
      then (data F x).weight r else 0) =
    ∑ u : Local N cell c, if pick (localRow N cell siteID edgeID portID c u) then localWidth N cell aux c u else 0 := by
  symm
  let row := localRow N cell siteID edgeID portID c
  apply Fintype.sum_of_injective row row.injective
  · intro t hnot
    by_cases hz : (data F x).weight t = 0
    · simp [hz]
    obtain ⟨c',u,rfl⟩ := covered N cell aux siteID edgeID portID F h t hz
    have hne : c' ≠ c := fun he => by subst c'; exact hnot ⟨u,rfl⟩
    have hk := (row_key_width N cell aux siteID edgeID portID F c' h u).1
    simp [hk, code_ne F hne]
  · intro u
    obtain ⟨hk,hw⟩ := row_key_width N cell aux siteID edgeID portID F c h u
    simp [row,hk,hw]

/-- Total bit count in the compact cell stack, before any padding. -/
theorem sum_width : (∑ u : Local N cell c, localWidth N cell aux c u) =
    guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c := by
  simp only [guessedSize,siteSize,suppliedSize,Fintype.sum_sum_type,localWidth,Sum.elim_inl,Sum.elim_inr]
  congr 3 <;> exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)

/-- The actual scan computes the prefix of the compact physical bits in this cell.
Only the capacity of the actual live cell banks has to fit the machine word. -/
theorem physical_prefix (h : Represents N cell aux siteID edgeID portID F x)
    (fit : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)
    (r : Row s m n C) (hr : (data F x).address (fun v => (F.cells v).val) r = (F.cells c).val) :
    value (fun j => (frame F).eval x (r,j)) =
      ∑ u : Local N cell c, if order s m n C (localRow N cell siteID edgeID portID c u) < order s m n C r
        then localWidth N cell aux c u else 0 := by
  have hf (t : ℕ) : (∑ r : Row s m n C, if (data F x).address (fun v => (F.cells v).val) r = t
      then (data F x).weight r else 0) < 2^w := by
    by_cases hn : ∃ c, (F.cells c).val = t
    · obtain ⟨v,rfl⟩ := hn
      have heq := physical_sum N cell aux siteID edgeID portID F v h (fun _ => True)
      simp only [and_true,ite_true,sum_width] at heq
      rw [heq]
      exact fit v
    · have zero (r : Row s m n C) :
          (if (data F x).address (fun v => (F.cells v).val) r = t then (data F x).weight r else 0) = 0 := by
        by_cases hz : (data F x).weight r = 0
        · simp [hz]
        obtain ⟨v,u,rfl⟩ := covered N cell aux siteID edgeID portID F h r hz
        simp [(row_key_width N cell aux siteID edgeID portID F v h u).1,show (F.cells v).val ≠ t from fun hh => hn ⟨v,hh⟩]
      simp [zero]
  rw [frame_value F x hf,hr]
  exact physical_sum N cell aux siteID edgeID portID F c h (fun t => order s m n C t < order s m n C r)

end Packing.CellAddressPhysical

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedCellAddressCost
section


/-! # Gate bounds for batched physical cell address allocation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddressCircuit

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)



variable {s m n C d k w : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

/-- Gate count for the site-ID lookup in the cell-placement directory. -/
def labelBound (s m n d k : ℕ) :=
  let h := Nat.clog 2 (s+((m+m)+n))
  2^h * ((d+1+k) + ((k+h)+1+d) +
    h^2*(24*((k+h)+1+d)+1) + k*(60*d+16*k+33) + h^2*(24*(k+h)+1))

/-- Including the final address sort, scan, and permutation restoring row order. -/
def gateBound (s m n C d k w : ℕ) :=
  let b := Nat.clog 2 (count s m n C)
  labelBound s m n d k + 1 + 2^b * ((k+w)*(30*k+8) + ((w+b)+1+k) +
    b^2*(24*((w+b)+1+k)+1) + w*(60*k+40*w+63) + b^2*(24*(w+b)+1))

/-- Site lookup is linear in padded row count times a polynomial in the address widths. -/
theorem labels_size : (labels F).size ≤ labelBound s m n d k := by
  have h := queries_size (layout (Fin s) (End m n)) (fun u => fixed (F.sites u))
    (fun u j => .input (F.owner u j)) (fun e j => .input (F.ptr e j)) 1 (by decide)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  simpa only [labels,PackedLookup.lookup,labelBound,End,Fintype.card_sum,Fintype.card_fin,Nat.mul_one] using h

/-- The compiled circuit computes all offsets together within its linear-times-polylog budget. -/
theorem frame_size : (frame F).size ≤ gateBound s m n C d k w := by
  let b := Nat.clog 2 (count s m n C)
  have ke (r : Row s m n C) (j : Fin k) : (key F r j).size ≤ 1 := by
    rcases r with ((e|c)|(v|c))|(e|c) <;> exact le_rfl
  have se (e : Fin m) : (same (σ := σ) (n := n) (k := k) e).size ≤ 30*k+3 :=
    ParseRecords.eqWord_size _ _ (fun _ => le_rfl) (fun _ => le_rfl)
  have we (r : Row s m n C) (j : Fin w) : (wt F r j).size ≤ 30*k+8 := by
    rcases r with ((e|c)|(v|c))|(((e|e)|p)|c) <;> simp only [wt,StatementCircuit.Expr.size]
    all_goals first | omega | exact (by have := se e; omega)
  have raw_size (ij : Stable.Input b k w) : (raw F ij).size ≤ 30*k+8 := by
    unfold raw
    split
    · rcases ij with ⟨u,j|j⟩
      · exact (ke _ j).trans (by omega)
      · exact we _ j
    · change 1 ≤ 30*k+8
      omega
  have h := Frame.step_size_le (labels F).withInput (raw F) _ raw_size
  simp only [Stable.Input,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Frame.withInput_size] at h
  change (source F).size ≤ (labels F).size + 2^b*(k+w)*(30*k+8) at h
  rw [frame,Frame.select_size,Frame.subst_size]
  exact (Nat.add_le_add (h.trans (Nat.add_le_add_right (labels_size F) _)) (Stable.frame_size b k w)).trans
    (by dsimp only [gateBound,b]; ring_nf; rfl)

end Packing.CellAddressCircuit

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0330x1b
section


-- SOURCE OAI.Computability.BorderVNP.PackedCellAddressStarts
section
/-! # Public prefix words are the compact absolute bank addresses -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddressPhysical

open Crossing CellAddresses CellAddressCircuit ParseBatchSort Function

open scoped Classical

variable {D s m n C d k w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ) (c : Fin C)

omit [Fintype P] in
private theorem guessOrd (e : N.InsideEdge cell c) :
    (order s m n C (localRow N cell siteID edgeID portID c (.inl (.inl e)))).val = (edgeID e.val).val := rfl

omit [Fintype P] in
private theorem siteOrd (v : {v : N.Site // cell v = c}) :
    (order s m n C (localRow N cell siteID edgeID portID c (.inl (.inr v)))).val =
      (m+C)+(siteID v.val).val := rfl

omit [Fintype P] in
private theorem suppliedOrd (u : Supplied N cell c) :
    (order s m n C (localRow N cell siteID edgeID portID c (.inr u))).val =
      ((m+C)+(s+C)) + suppliedRow N cell c edgeID portID u := by cases u <;> rfl

/-- Canonical address of a private wire, site staging slab, or supplied word. -/
noncomputable def absolute : Local N cell c → ℕ :=
  Sum.elim (Sum.elim (CellSlabs.start (guessedRow N cell c edgeID) (fun e => N.width e.val))
    (siteBase N cell c siteID aux))
    (fun u => externalBase N cell c aux + CellSlabs.start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) u)

private theorem prefix_eq (r : Row s m n C) :
    (∑ u : Local N cell c, if order s m n C (localRow N cell siteID edgeID portID c u) < order s m n C r
      then localWidth N cell aux c u else 0) =
      (∑ e : N.InsideEdge cell c, if (edgeID e.val).val < (order s m n C r).val then N.width e.val else 0) +
      (∑ v : {v : N.Site // cell v = c}, if (m+C)+(siteID v.val).val < (order s m n C r).val then aux v.val else 0) +
      (∑ u : Supplied N cell c, if ((m+C)+(s+C))+suppliedRow N cell c edgeID portID u < (order s m n C r).val
        then suppliedWidth N cell c u else 0) := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [Fin.lt_def,guessOrd,siteOrd,suppliedOrd,localWidth,Sum.elim_inl,Sum.elim_inr]

private theorem prior (r : Row s m n C) {x : σ → Bool} (h : Represents N cell aux siteID edgeID portID F x)
    (fit : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)
    (hr : (data F x).address (fun v => (F.cells v).val) r = (F.cells c).val) :
    value (fun j => (frame F).eval x (r,j)) =
      (∑ e : N.InsideEdge cell c, if (edgeID e.val).val < (order s m n C r).val then N.width e.val else 0) +
      (∑ v : {v : N.Site // cell v = c}, if (m+C)+(siteID v.val).val < (order s m n C r).val then aux v.val else 0) +
      (∑ u : Supplied N cell c, if ((m+C)+(s+C))+suppliedRow N cell c edgeID portID u < (order s m n C r).val
        then suppliedWidth N cell c u else 0) :=
  (physical_prefix N cell aux siteID edgeID portID F c h fit r hr).trans (prefix_eq N cell aux siteID edgeID portID c r)

omit [Fintype P] in
private theorem supplyBound (u : Supplied N cell c) : suppliedRow N cell c edgeID portID u < (m+m)+n := by
  unfold suppliedRow
  exact Fin.isLt _

variable {x : σ → Bool} (h : Represents N cell aux siteID edgeID portID F x)
variable (fit : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)

include h fit in
/-- Every live physical wire, site and port receives its exact absolute bank start. -/
theorem frame_absolute (u : Local N cell c) :
    value (fun j => (frame F).eval x (localRow N cell siteID edgeID portID c u,j)) =
      absolute N cell aux siteID edgeID portID c u := by
  rw [prior N cell aux siteID edgeID portID F c _ h fit (row_key_width N cell aux siteID edgeID portID F c h u).1]
  rcases u with (e|v)|p
  · rw [guessOrd]
    have noSite (v : {v : N.Site // cell v = c}) : ¬(m+C)+(siteID v.val).val < (edgeID e.val).val := by
      have := (edgeID e.val).isLt; omega
    have noSup (u : Supplied N cell c) : ¬((m+C)+(s+C))+suppliedRow N cell c edgeID portID u < (edgeID e.val).val := by
      have := (edgeID e.val).isLt; omega
    simp only [noSite,noSup,ite_false,Finset.sum_const_zero,add_zero]
    rfl
  · rw [siteOrd]
    have old (e : N.InsideEdge cell c) : (edgeID e.val).val < (m+C)+(siteID v.val).val := by have := (edgeID e.val).isLt; omega
    have noSup (u : Supplied N cell c) : ¬((m+C)+(s+C))+suppliedRow N cell c edgeID portID u < (m+C)+(siteID v.val).val := by
      have := (siteID v.val).isLt; omega
    simp only [old,ite_true,noSup,ite_false,Finset.sum_const_zero,add_zero,Nat.add_lt_add_iff_left]
    change _ = guessedSize N cell c + _
    congr 1
    · exact congrArg (fun t => Finset.sum t _) (congrArg (@Finset.univ _) (Subsingleton.elim _ _))
    · unfold CellSlabs.start
      apply Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _))
      intro t _
      rfl
  · rw [suppliedOrd]
    have old (e : N.InsideEdge cell c) : (edgeID e.val).val < ((m+C)+(s+C))+suppliedRow N cell c edgeID portID p := by
      have := (edgeID e.val).isLt; omega
    have vs (v : {v : N.Site // cell v = c}) : (m+C)+(siteID v.val).val < ((m+C)+(s+C))+suppliedRow N cell c edgeID portID p := by
      have := (siteID v.val).isLt; omega
    simp only [old,vs,ite_true,Nat.add_lt_add_iff_left,absolute,Sum.elim_inr,externalBase,CellSlabs.start,siteSize,guessedSize]
    congr 3 <;> exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)

/-- Marker rows after the internal wires, after the private staging words, and after the supplied ports. -/
def marker : Fin 3 → Fin C → Row s m n C
  | 0, c => .inl (.inl (.inr c))
  | 1, c => .inl (.inr (.inr c))
  | 2, c => .inr (.inr c)

include h fit in
/-- The three returned region ends count actual live bits with no unused padding in the cell. -/
theorem frame_marker (j : Fin 3) :
    value (fun b => (frame F).eval x (marker j c,b)) =
      guessedSize N cell c + (if j = 0 then 0 else siteSize N cell c aux) +
        (if j = 2 then suppliedSize N cell c else 0) := by
  have hm : (data F x).address (fun v => (F.cells v).val) (marker (s := s) (m := m) (n := n) j c) = (F.cells c).val := by
    fin_cases j <;> rfl
  rw [prior N cell aux siteID edgeID portID F c _ h fit hm]
  fin_cases j
  · change (∑ e : N.InsideEdge cell c, if (edgeID e.val).val < m+c.val then N.width e.val else 0) +
      (∑ v : {v : N.Site // cell v = c}, if (m+C)+(siteID v.val).val < m+c.val then aux v.val else 0) +
      (∑ u : Supplied N cell c, if ((m+C)+(s+C))+suppliedRow N cell c edgeID portID u < m+c.val
        then suppliedWidth N cell c u else 0) = _
    have old (e : N.InsideEdge cell c) : (edgeID e.val).val < m+c.val := by have := (edgeID e.val).isLt; omega
    have vs (v : {v : N.Site // cell v = c}) : ¬(m+C)+(siteID v.val).val < m+c.val := by have := c.isLt; omega
    have us (u : Supplied N cell c) : ¬((m+C)+(s+C))+suppliedRow N cell c edgeID portID u < m+c.val := by have := c.isLt; omega
    simp [old,vs,us,guessedSize]
    congr 6; exact Subsingleton.elim _ _
  · let lim := (m+C)+(s+c.val)
    change (∑ e : N.InsideEdge cell c, if (edgeID e.val).val < lim then N.width e.val else 0) +
      (∑ v : {v : N.Site // cell v = c}, if (m+C)+(siteID v.val).val < lim then aux v.val else 0) +
      (∑ u : Supplied N cell c, if ((m+C)+(s+C))+suppliedRow N cell c edgeID portID u < lim
        then suppliedWidth N cell c u else 0) = _
    have old (e : N.InsideEdge cell c) : (edgeID e.val).val < lim := by dsimp [lim]; have := (edgeID e.val).isLt; omega
    have vs (v : {v : N.Site // cell v = c}) : (m+C)+(siteID v.val).val < lim := by dsimp [lim]; have := (siteID v.val).isLt; omega
    have us (u : Supplied N cell c) : ¬((m+C)+(s+C))+suppliedRow N cell c edgeID portID u < lim := by dsimp [lim]; have := c.isLt; omega
    simp [old,vs,us,guessedSize,siteSize]
    congr 6 <;> exact Subsingleton.elim _ _
  · let lim := ((m+C)+(s+C))+(((m+m)+n)+c.val)
    change (∑ e : N.InsideEdge cell c, if (edgeID e.val).val < lim then N.width e.val else 0) +
      (∑ v : {v : N.Site // cell v = c}, if (m+C)+(siteID v.val).val < lim then aux v.val else 0) +
      (∑ u : Supplied N cell c, if ((m+C)+(s+C))+suppliedRow N cell c edgeID portID u < lim
        then suppliedWidth N cell c u else 0) = _
    have old (e : N.InsideEdge cell c) : (edgeID e.val).val < lim := by dsimp [lim]; have := (edgeID e.val).isLt; omega
    have vs (v : {v : N.Site // cell v = c}) : (m+C)+(siteID v.val).val < lim := by dsimp [lim]; have := (siteID v.val).isLt; omega
    have us (u : Supplied N cell c) : ((m+C)+(s+C))+suppliedRow N cell c edgeID portID u < lim := by
      dsimp [lim]; have := supplyBound N cell edgeID portID c u; omega
    simp [old,vs,us,guessedSize,siteSize,suppliedSize]
    congr 6 <;> exact Subsingleton.elim _ _

end Packing.CellAddressPhysical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedCellAddressViews
section
/-! # Compiled site, port and wire views of the cell assignment bank

A private wire has a single start shared by both endpoints. A crossing wire
has one supplied start at each endpoint. The circuit chooses between these
cases from the resolved site cells, and exports the start in physical wire order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddressViews

open Crossing ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)


/-- Wire and port starts, then staging slab starts and the three per-cell region ends. -/
abbrev View (s m n C : ℕ) := End m n ⊕ (Fin s ⊕ (Fin 3 × Fin C))

abbrev Join (s m n C k w : ℕ) := (Row s m n C × Fin w) ⊕ (End m n × Fin k)

variable {s m n C d k w : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

noncomputable def joined : Frame σ (Join s m n C k w) :=
  parallelFrame (CellAddressCircuit.frame F) (labels F)

def equalCells (e : Fin m) : Expr (Join s m n C k w) :=
  ParseRecords.eqWord (fun j => .input (.inr (.inl (.inl e),j))) (fun j => .input (.inr (.inl (.inr e),j)))

def read (r : Row s m n C) (b : Fin w) : Expr (Join s m n C k w) := .input (.inl (r,b))

def endpoint (e : Fin m) (side : Fin m ⊕ Fin m) (b : Fin w) : Expr (Join s m n C k w) :=
  mux (equalCells e) (read (.inl (.inl (.inl e))) b) (read (.inr (.inl (.inl side))) b)

def select : View s m n C × Fin w → Expr (Join s m n C k w)
  | (.inl (.inl (.inl e)),b) => endpoint e (.inl e) b
  | (.inl (.inl (.inr e)),b) => endpoint e (.inr e) b
  | (.inl (.inr p),b) => read (.inr (.inl (.inr p))) b
  | (.inr (.inl v),b) => read (.inl (.inr (.inl v))) b
  | (.inr (.inr (region,c)),b) => read (marker region c) b

/-- The public output frame used to relocate the site-local sparse row records. -/
noncomputable def frame : Frame σ (View s m n C × Fin w) := (joined F).step select

/-- Actual scan row selected by the resolved endpoint labels. -/
def row (a : Data s m n) : View s m n C → Row s m n C
  | .inl (.inl (.inl e)) =>
    if a.loc (.inl (.inl e)) = a.loc (.inl (.inr e)) then .inl (.inl (.inl e)) else .inr (.inl (.inl (.inl e)))
  | .inl (.inl (.inr e)) =>
    if a.loc (.inl (.inl e)) = a.loc (.inl (.inr e)) then .inl (.inl (.inl e)) else .inr (.inl (.inl (.inr e)))
  | .inl (.inr p) => .inr (.inl (.inr p))
  | .inr (.inl v) => .inl (.inr (.inl v))
  | .inr (.inr (region,c)) => marker region c

/-- Every view returns the corresponding physical prefix, sharing internal addresses at both ends. -/
theorem frame_eval (x : σ → Bool) (v : View s m n C) (b : Fin w) :
    (frame F).eval x (v,b) = (CellAddressCircuit.frame F).eval x (row (data F x) v,b) := by
  have he (e : Fin m) :
      (equalCells e).eval ((joined F).eval x) = true ↔
        (data F x).loc (.inl (.inl e)) = (data F x).loc (.inl (.inr e)) := by
    rw [equalCells,ParseRecords.eqWord_eval]
    simp only [wordValue,StatementCircuit.Expr.eval,joined,parallelFrame_eval_inr,data]
  rcases v with ((e|e)|p)|(v|⟨r,c⟩)
  all_goals try (simp [frame,select,read,joined,row,StatementCircuit.Expr.eval]; done)
  all_goals
    simp only [frame,Frame.step_eval,select,endpoint,mux_eval,he,row]
    split <;> simp [*,read,joined,StatementCircuit.Expr.eval]

/-- Both joint frames, and one local word comparator and multiplexer per returned bit. -/
theorem frame_size :
    (frame F).size ≤ gateBound s m n C d k w + labelBound s m n d k +
      Fintype.card (View s m n C)*w*(60*k+16) := by
  have he (e : Fin m) : (equalCells (s := s) (n := n) (C := C) (k := k) (w := w) e).size ≤ 30*k+3 :=
    ParseRecords.eqWord_size _ _ (fun _ => le_rfl) (fun _ => le_rfl)
  have bound (ij : View s m n C × Fin w) : (select (k := k) ij).size ≤ 60*k+16 := by
    rcases ij with ⟨((e|e)|p)|(v|⟨r,c⟩),b⟩
    all_goals simp only [select,endpoint,mux,read,StatementCircuit.Expr.size]
    all_goals first | omega | exact (by have := he e; omega)
  have h := Frame.step_size_le (joined F) select _ bound
  simp only [joined,parallelFrame_size,Fintype.card_prod,Fintype.card_fin] at h
  exact h.trans (Nat.add_le_add_right (Nat.add_le_add (CellAddressCircuit.frame_size F) (labels_size F)) _)

end Packing.CellAddressViews

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedCellAddressOutputs
section
/-! # Checked canonical outputs of the sparse cell allocation program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddressViews

open Crossing CellAddresses CellAddressPhysical ParseBatchSort CellAddressCircuit

open scoped Classical

variable {D s m n C d k w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)
variable {x : σ → Bool} (h : Represents N cell aux siteID edgeID portID F x)
variable (fit : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)

include h fit

/-- The site-view column gives the beginning of the private staging slab in its current cell. -/
theorem site_value (v : N.Site) :
    value (fun j => (frame F).eval x (.inr (.inl (siteID v)),j)) =
      siteBase N cell (cell v) siteID aux ⟨v,rfl⟩ := by
  simp only [frame_eval,row]
  exact frame_absolute N cell aux siteID edgeID portID F (cell v) h fit (.inl (.inr ⟨v,rfl⟩))

/-- The port-view column gives the absolute position of its attached supplied word. -/
theorem port_value (p : P) :
    value (fun j => (frame F).eval x (.inl (.inr (portID p)),j)) =
      portBase N cell (cell (N.attach p)) edgeID portID aux ⟨N.attach p,rfl⟩ ⟨p,rfl⟩ := by
  simp only [frame_eval,row]
  apply (frame_absolute N cell aux siteID edgeID portID F (cell (N.attach p)) h fit (.inr (.inr ⟨p,rfl⟩))).trans
  simp only [absolute,Sum.elim_inr,portBase,CellSlabs.start]
  congr 2; exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)

/-- The source sees the unique private cable word or its own crossing endpoint. -/
theorem source_value (e : N.Edge) :
    value (fun j => (frame F).eval x (.inl (.inl (.inl (edgeID e))),j)) =
      wireBase N cell (cell (N.src e)) edgeID portID aux ⟨N.src e,rfl⟩ ⟨e,.inl rfl⟩ := by
  have he : (data F x).loc (.inl (.inl (edgeID e))) = (data F x).loc (.inl (.inr (edgeID e))) ↔
      cell (N.src e) = cell (N.dst e) := by
    rw [srcKey N cell aux siteID edgeID portID F h, dstKey N cell aux siteID edgeID portID F h,
      Fin.val_inj, F.cells.injective.eq_iff]
  simp only [frame_eval,row,he]
  by_cases hs : cell (N.src e) = cell (N.dst e)
  · simp only [wireBase,hs,dite_true,ite_true]
    apply (frame_absolute N cell aux siteID edgeID portID F _ h fit (.inl (.inl ⟨e,rfl,hs.symm⟩))).trans
    simp only [absolute,Sum.elim_inl,CellSlabs.start]
    exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)
  · let u : Boundary N cell (cell (N.src e)) := ⟨⟨e,hs⟩,.inl rfl⟩
    have f := frame_absolute N cell aux siteID edgeID portID F _ h fit (.inr (.inl u))
    rw [sourceRow N cell siteID edgeID portID _ u rfl] at f
    simp only [wireBase,hs,dite_false,ite_false]
    apply f.trans
    simp only [absolute,Sum.elim_inr,CellSlabs.start]
    congr 2; exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)

/-- The destination sees precisely the same compact private word in the internal case. -/
theorem dest_value (e : N.Edge) :
    value (fun j => (frame F).eval x (.inl (.inl (.inr (edgeID e))),j)) =
      wireBase N cell (cell (N.dst e)) edgeID portID aux ⟨N.dst e,rfl⟩ ⟨e,.inr rfl⟩ := by
  have he : (data F x).loc (.inl (.inl (edgeID e))) = (data F x).loc (.inl (.inr (edgeID e))) ↔
      cell (N.src e) = cell (N.dst e) := by
    rw [srcKey N cell aux siteID edgeID portID F h, dstKey N cell aux siteID edgeID portID F h,
      Fin.val_inj, F.cells.injective.eq_iff]
  simp only [frame_eval,row,he]
  by_cases hs : cell (N.src e) = cell (N.dst e)
  · simp only [wireBase,hs,dite_true,ite_true]
    apply (frame_absolute N cell aux siteID edgeID portID F _ h fit (.inl (.inl ⟨e,hs,rfl⟩))).trans
    simp only [absolute,Sum.elim_inl,CellSlabs.start]
    exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)
  · let u : Boundary N cell (cell (N.dst e)) := ⟨⟨e,hs⟩,.inr rfl⟩
    have f := frame_absolute N cell aux siteID edgeID portID F _ h fit (.inr (.inl u))
    rw [destRow N cell siteID edgeID portID _ u hs] at f
    simp only [wireBase,hs,dite_false,ite_false]
    apply f.trans
    simp only [absolute,Sum.elim_inr,CellSlabs.start]
    congr 2; exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)

/-- A returned marker is the exact compact end of its region. -/
theorem marker_value (c : Fin C) (i : Fin 3) :
    value (fun j => (frame F).eval x (.inr (.inr (i,c)),j)) =
      guessedSize N cell c + (if i = 0 then 0 else siteSize N cell c aux) +
        (if i = 2 then suppliedSize N cell c else 0) := by
  simp only [frame_eval,row]
  exact frame_marker N cell aux siteID edgeID portID F c h fit i

end Packing.CellAddressViews

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedCellAddressScatter
section
/-! # Supplied input buffer addresses of crossing and argument bits

The local macro prepends its guessed words to the supplied input buffer.
Subtracting the private end from a compiled absolute address gives the live
slot in the external buffer, including at width-one and zero-width boundaries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddresses

open Crossing
open scoped Classical

variable {D m n : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (c : C) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- Every bit of the supplied buffer belongs to exactly one crossing incidence or argument port. -/
theorem supplied_unique (i : Fin (suppliedSize N cell c)) :
    ∃! q : Σ u : Supplied N cell c, Fin (suppliedWidth N cell c u),
      suppliedOrdinal N cell c edgeID portID q.1 q.2 = i := by
  let f := CellSlabs.ordinal (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c)
  exact ⟨f.symm i, f.apply_symm_apply i, fun q h => f.injective (h.trans (f.apply_symm_apply i).symm)⟩

end Packing.CellAddresses

namespace Packing.CellAddressViews

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical ParseBatchSort
open scoped Classical

variable {D s m n C d k w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)
variable {x : σ → Bool} (h : Represents N cell aux siteID edgeID portID F x)
variable (fit : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)

/-- Compiled external input address after stripping the private prefix of its cell. -/
noncomputable def suppliedSlot (x : σ → Bool) (c : Fin C) (view : View s m n C) (lane : ℕ) : ℕ :=
  value (fun j => (frame F).eval x (view,j)) + lane -
    value (fun j => (frame F).eval x (.inr (.inr (1,c)),j))

include h fit

/-- Scattering a crossing word to its source cell fills exactly that incidence's external bits. -/
theorem source_slot (e : N.CrossingEdge cell) (i : Fin (N.width e.val)) :
    let c := cell (N.src e.val)
    suppliedSlot F x c (.inl (.inl (.inl (edgeID e.val)))) i.val =
      (suppliedOrdinal N cell c edgeID portID (.inl ⟨e,.inl rfl⟩) i).val := by
  intro c
  rw [suppliedSlot,source_value N cell aux siteID edgeID portID F h fit,
    marker_value N cell aux siteID edgeID portID F h fit]
  simp only [wireBase,e.property,dite_false,externalBase,show (1 : Fin 3) ≠ 0 by decide,
    show (1 : Fin 3) ≠ 2 by decide,ite_false,add_zero,c]
  rw [Nat.add_assoc,Nat.add_sub_cancel_left]
  rfl

/-- The destination has its own supplied slot, even when a source and a destination number coincide across cells. -/
theorem dest_slot (e : N.CrossingEdge cell) (i : Fin (N.width e.val)) :
    let c := cell (N.dst e.val)
    suppliedSlot F x c (.inl (.inl (.inr (edgeID e.val)))) i.val =
      (suppliedOrdinal N cell c edgeID portID (.inl ⟨e,.inr rfl⟩) i).val := by
  intro c
  rw [suppliedSlot,dest_value N cell aux siteID edgeID portID F h fit,
    marker_value N cell aux siteID edgeID portID F h fit]
  simp only [wireBase,e.property,dite_false,externalBase,show (1 : Fin 3) ≠ 0 by decide,
    show (1 : Fin 3) ≠ 2 by decide,ite_false,add_zero,c]
  rw [Nat.add_assoc,Nat.add_sub_cancel_left]
  rfl

/-- Every bit delivered to an external port lands at its exact typed position in the supplied buffer. -/
theorem port_slot (p : P) (i : Fin (bits p)) :
    let c := cell (N.attach p)
    suppliedSlot F x c (.inl (.inr (portID p))) i.val =
      (suppliedOrdinal N cell c edgeID portID (.inr ⟨p,rfl⟩) i).val := by
  intro c
  rw [suppliedSlot,port_value N cell aux siteID edgeID portID F h fit,
    marker_value N cell aux siteID edgeID portID F h fit]
  simp only [portBase,externalBase,show (1 : Fin 3) ≠ 0 by decide,
    show (1 : Fin 3) ≠ 2 by decide,ite_false,add_zero,c]
  rw [Nat.add_assoc,Nat.add_sub_cancel_left]
  rfl

end Packing.CellAddressViews

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedAddress
section
/-! # Executable site-local incidence address columns

Run the cell address circuit with the public site row as its own cell and with
zero staging widths. This reuses the actual endpoint pointers and width
registers and assigns only two additional constant gates.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Views

open Crossing CellAddresses ParseBatchCounts ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open CellAddressCircuit CellAddressPhysical CellAddressViews

open scoped Classical

variable {s m n C d k w : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

noncomputable def literals : Frame σ (σ ⊕ Bool) :=
  ((Frame.initial id).step fun b : Bool => .const b).withInput

/-- Reuse the true physical width and pointer fields, setting each virtual cell to its public site. -/
noncomputable def fields : Fields s m n s d d w (σ ⊕ Bool) where
  sites := F.sites
  cells := F.sites
  owner r j := .inr ((numberWords d).symm (F.sites r) j)
  ptr e j := .inl (F.ptr e j)
  edgeWidth e j := .inl (F.edgeWidth e j)
  auxWidth _ _ := .inr false
  portWidth p j := .inl (F.portWidth p j)

/-- Fixed circuit returning both wire ends, all ports and incoming totals in site-local coordinates. -/
noncomputable def frame : Frame σ (View s m n s × Fin w) :=
  (CellAddressViews.frame (fields F)).subst literals

/-- Two shared constant wires suffice in addition to the one-site-per-cell address pass. -/
theorem frame_size : (frame F).size ≤ 2 + gateBound s m n s d d w + labelBound s m n d d +
    Fintype.card (View s m n s)*w*(60*d+16) := by
  have hl := Frame.step_size_le (Frame.initial (id : σ → σ)) (fun b : Bool => .const b) 1 (fun _ => le_rfl)
  simp only [Frame.initial_size,Fintype.card_bool,zero_add,mul_one] at hl
  have hs := CellAddressViews.frame_size (fields F)
  simp only [frame,Frame.subst_size,literals,Frame.withInput_size]
  omega

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {x : σ → Bool} (h : Represents N cell aux siteID edgeID portID F x)
variable (fit : ∀ v, incoming N v < 2^w)

theorem eval_literals (x : σ → Bool) (i : σ ⊕ Bool) :
    literals.eval x i = i.elim x id := by
  rcases i with a | b <;> simp [literals,StatementCircuit.Expr.eval]

include h in
omit [Fintype P] in
private theorem represents :
    Represents N siteID (fun _ => 0) siteID edgeID portID (fields F) (literals.eval x) := by
  constructor
  · intro v
    simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inr,id_eq] using value_encode (F.sites (siteID v))
  · intro e; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.src e
  · intro e; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.dst e
  · intro p; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.attach p
  · intro e; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.edge e
  · intro v; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inr,id_eq] using zero_value w
  · intro p; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.port p
  · intro i hi; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.edgeHole i hi
  · intro i _; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inr,id_eq] using zero_value w
  · intro i hi; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.portHole i hi

include fit in
theorem capacity (c : Fin s) :
    guessedSize N siteID c + siteSize N siteID c (fun _ => 0) + suppliedSize N siteID c < 2^w := by
  simp only [siteSize,Finset.sum_const_zero,Nat.add_zero]
  by_cases hc : c ∈ Set.range siteID
  · rcases hc with ⟨v,rfl⟩
    rw [guessed_relabel,supplied_relabel]
    exact fit v
  · have hsite (v : N.Site) : siteID v ≠ c := fun h => hc ⟨v,h⟩
    let : IsEmpty (N.InsideEdge siteID c) := ⟨fun e => hsite _ e.property.1⟩
    let : IsEmpty (Supplied N siteID c) := ⟨fun u => by
      rcases u with e | p
      · exact e.property.elim (hsite _) (hsite _)
      · exact hsite _ p.property⟩
    simp [guessedSize,suppliedSize]

include h fit

/-- A source column reads the actual beginning of its incident word in the site's own slab. -/
theorem source_value (e : N.Edge) :
    value (fun j => (frame F).eval x (.inl (.inl (.inl (edgeID e))),j)) =
    wireStart N edgeID portID (N.src e) ⟨e,.inl rfl⟩ := by
  simp only [frame,Frame.subst_eval]
  exact (CellAddressViews.source_value N siteID (fun _ => 0) siteID edgeID portID (fields F)
    (represents F N cell aux siteID edgeID portID h) (capacity N siteID fit) e).trans
    (wire_relabel N siteID edgeID portID _ _)

/-- A destination column uses the same slot as the source on a self-loop. -/
theorem dest_value (e : N.Edge) :
    value (fun j => (frame F).eval x (.inl (.inl (.inr (edgeID e))),j)) =
    wireStart N edgeID portID (N.dst e) ⟨e,.inr rfl⟩ := by
  simp only [frame,Frame.subst_eval]
  exact (CellAddressViews.dest_value N siteID (fun _ => 0) siteID edgeID portID (fields F)
    (represents F N cell aux siteID edgeID portID h) (capacity N siteID fit) e).trans
    (wire_relabel N siteID edgeID portID _ _)

/-- Each exterior port has the stable start in its site's one-copy incidence array. -/
theorem port_value (p : P) :
    value (fun j => (frame F).eval x (.inl (.inr (portID p)),j)) =
    portStart N edgeID portID (N.attach p) ⟨p,rfl⟩ := by
  simp only [frame,Frame.subst_eval]
  exact (CellAddressViews.port_value N siteID (fun _ => 0) siteID edgeID portID (fields F)
    (represents F N cell aux siteID edgeID portID h) (capacity N siteID fit) p).trans
    (port_relabel N siteID edgeID portID _ _)

/-- Region two is the exact incident storage for a real site, including its attached ports. -/
theorem incoming_value (v : N.Site) :
    value (fun j => (frame F).eval x (.inr (.inr (2,siteID v)),j)) = incoming N v := by
  have hv := CellAddressViews.marker_value N siteID (fun _ => 0) siteID edgeID portID (fields F)
    (represents F N cell aux siteID edgeID portID h) (capacity N siteID fit) (siteID v) 2
  simpa [frame,incoming,siteSize,guessed_relabel,supplied_relabel] using hv

end Packing.Inherited.Views

end BorderVNP
end Computability
end OAI
end
end
end

-- CLEAN MODULE OAI.Computability.BorderVNP.DiagonalNativeHostGeometryTerm
section


/-! # Applying a returned writer to its recorded circuit geometry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term

/-- Apply the writer's geometry continuation with the widths and alphabet stored in its
field rectangle. The remaining operands include the placement and capacity of that writer. -/
elab (name := exactHostGeometry) "exactHostGeometry%" install:ident "hostFields%" rectangle:term:max
    "hostArguments%" "[" operands:term,* "]" : term => do
  let continuation ← elabTerm (← `(@$install)) none
  let fields ← elabTerm rectangle none
  let some shape ← whnfUntil (← inferType fields) ``Packing.CellAddressCircuit.Fields
    | throwError "expected the writer's circuit field rectangle"
  let indices := shape.getAppArgs
  unless indices.size == 8 do throwError "expected eight circuit field indices"
  let alphabet := indices[7]!
  let finite ← synthInstance (← mkAppM ``Fintype #[alphabet])
  let geometry := mkAppN continuation #[indices[4]!, indices[5]!, indices[6]!, alphabet, finite, fields]
  return mkAppN geometry (← operands.getElems.mapM fun term => elabTerm term none)

end Diagonal

end BorderVNP
end Computability
end OAI
end
