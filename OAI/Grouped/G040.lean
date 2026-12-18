module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Fused.B0324
public import OAI.Grouped.G027
public import OAI.Grouped.G033
public import OAI.Grouped.G032
public import OAI.Grouped.G030
public import OAI.Grouped.G034
public import OAI.Fused.B0358
public import OAI.Grouped.G016
public import OAI.Grouped.G021
public import OAI.Grouped.G018
public import OAI.Grouped.G026
public import OAI.Grouped.G039
public import OAI.Grouped.G024
public import OAI.Fused.B0342x1
public import OAI.Fused.B0364
public import OAI.Grouped.G023
public import OAI.Grouped.G035
public import OAI.Fused.B0325
public import OAI.Compact.P051
public import OAI.Grouped.G042
public import OAI.Fused.W0019
public import OAI.Fused.B0312

@[expose] public section

-- CLEAN MODULE OAI.Compact.P102
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.CubePhysicalAlignedClaims
section


/-! # Common tally claims at the length-only native output address

The runtime descriptor count determines the beginning of the temporary records.
The machine aligns frame word 34 there before running its real allocator. Every
accepting trace therefore checks the same original operand words and forces the
same global broadcast at the length-only entry query address.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM
open DiagonalTallyMaterialize (Operand supplied)



variable {w : ℕ}

/-- Data in the genuine pre-allocation memory used by the compiled subtotal allocator. -/
structure AlignedAllocationInput (a : Arena) (pub : Arg → Word w) (m : Memory w)
    (os : List Operand) (xs : List (List Bool)) (p : ℕ) : Prop where
  /-- The real source counts, width, team and allocation base. -/
  seed : a.alignedSeed pub m p
  /-- Actual arithmetic and scratch bounds. -/
  fit : a.Fits w (pub 0).val
  /-- The extended-frame fields are addressable. -/
  frameFit : (pub 0).val+101 < 2^w
  /-- Every descriptor has its actual stored coordinate, place and digit words. -/
  operands : supplied m a.fresh p os
  /-- The allocation does not overwrite any operand-source word. -/
  operandsDisjoint : ∀ q, operandReads p os q → outsidePointers (pub 0).val q ∧ q ≠ (pub 0).val+34
  /-- All common-broadcast source bits are preserved by allocation. -/
  broadcastDisjoint : ∀ q, a.raw≤q → q<a.raw+(a.teams*a.dim)*a.width → outsidePointers (pub 0).val q ∧ q ≠ (pub 0).val+34
  /-- The physical descriptor count matches its list. -/
  count : os.length = a.count
  /-- Each coordinate is in the tally array. -/
  coords : ∀ o∈os, o.pair.1 < a.dim
  /-- All local integer increments fit the machine words. -/
  sums : ∀ c<a.dim, a.localRow os c < 2^w
  /-- The common fields are actual words of the allocated input tape. -/
  raw : DiagonalTallyBits.WordsAt m a.raw xs
  /-- There is one field for every team and coordinate. -/
  number : xs.length = a.teams*a.dim
  /-- Each broadcast field has the chosen bit width. -/
  lengths : ∀ bs∈xs, bs.length = a.width

/-- The actual single-pointer write converts all the supplied pre-alignment evidence
into the ordinary allocator's input conditions on its genuine new memory. -/
theorem AlignedAllocationInput.after_align {a : Arena} {pub : Arg → Word w} {m mu : Memory w}
    {os : List Operand} {xs : List (List Bool)} {p : ℕ} (h : AlignedAllocationInput a pub m os xs p)
    (image : readings mu = Function.update (readings m) ((pub 0).val+34) a.fresh) :
    AllocationInput a pub mu os xs p := by
  have keep (j : ℕ) (hj : j ≠ (pub 0).val+34) : mu j = m j := by
    apply Fin.ext
    change readings mu j = readings m j
    rw [image,Function.update_of_ne hj]
  refine ⟨a.seed_after_align pub m mu p h.seed image,h.fit,h.frameFit,?_,
    fun j hj => (h.operandsDisjoint j hj).1,fun j h₁ h₂ => (h.broadcastDisjoint j h₁ h₂).1,
    h.count,h.coords,h.sums,?_,h.number,h.lengths⟩
  · exact supplied_unchanged m mu p a.fresh os h.operands (fun j hj => keep j (h.operandsDisjoint j hj).2)
  · apply DiagonalTallyBits.words_congr m mu a.raw a.width xs h.raw h.lengths
    intro j hlo hhi
    rw [h.number] at hhi
    exact keep j (h.broadcastDisjoint j hlo hhi).2

/-- Every accepting aligned native path checks the row of the actual team's natural
increments. The temporary record pointer comes from this path's true operand count. -/
theorem alignedAllocateAndEvaluate_sound (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (os : List Operand) (xs : List (List Bool)) (p : ℕ)
    (h : AlignedAllocationInput a pub m os xs p) {es t mt} (run : Runs pub mac alignedAllocateAndEvaluate s m es t mt) :
    ∀ c<a.dim, word w (a.localRow os c) = claimWord a.frame xs a.team c := by
  have room : (pub 0).val+35 < 2^w := (Nat.add_lt_add_left (by decide : 35<101) _).trans h.frameFit
  obtain ⟨_,u,mu,first,_,image,_⟩ := alignTallies_runs pub mac s m _ _ h.seed.2.1 h.seed.2.2.1 room
    (Nat.le_add_left _ _)
  change readings mu = Function.update (readings m) ((pub 0).val+34) (a.fresh+2*a.count-2*a.count) at image
  rw [Nat.add_sub_cancel] at image
  obtain ⟨v,mv,_,_,_,align,tail⟩ := Runs.seq_iff.mp run
  obtain ⟨_,eq,eqm⟩ := align.unique_of_deterministic (by decide) first
  subst v
  subst mv
  exact allocateAndEvaluate_sound a pub mac u mu os xs p (h.after_align image) tail

/-- A shared guess accepted by every actual allocator and subtotal program is exactly
the canonical encoding of their physical natural rows, bit for bit. -/
theorem broadcast_of_aligned_runs {R d width : ℕ} (rows : Fin R → Fin d → ℕ)
    (xs : List (List Bool)) (length : xs.length = R*d) (sizes : ∀ bs∈xs, bs.length = width)
    (widthFit : width ≤ w) (rowFit : ∀ i c, rows i c < 2^width) (arenas : Fin R → Arena)
    (pub : Fin R → Arg → Word w) (mac : Fin R → TeamOpcode.Macros w 8) (state : Fin R → Bank w)
    (mem : Fin R → Memory w) (os : Fin R → List Operand) (ptr : Fin R → ℕ)
    (dim : ∀ i, (arenas i).dim = d) (team : ∀ i, (arenas i).team = i.val)
    (source : ∀ i, AlignedAllocationInput (arenas i) (pub i) (mem i) (os i) xs (ptr i))
    (actual : ∀ i (c : Fin d), (arenas i).localRow (os i) c.val = rows i c)
    (returns : ∀ i, ∃ es t mt, Runs (pub i) (mac i) alignedAllocateAndEvaluate (state i) (mem i) es t mt) :
    xs = broadcast width rows := by
  apply force_field rows widthFit rowFit xs length sizes
  intro i j
  obtain ⟨es,t,mt,run⟩ := returns i
  have h := alignedAllocateAndEvaluate_sound (arenas i) (pub i) (mac i) (state i) (mem i) (os i) xs
    (ptr i) (source i) run j.val (j.isLt.trans_eq (dim i).symm)
  rw [team i,claimWord_fieldWord _ (dim i) xs i j,actual] at h
  exact h.symm

/-- Aligned evaluation and the actual native finish expansion preserve the entire chronological
event tape and final state, including the preliminary frame-pointer update. -/
theorem alignedAllocateAndEvaluate_iff_finish {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es t mt} :
    Runs pub mac alignedAllocateAndEvaluate s m es t mt ↔
      Runs pub mac (Evaluator.finishExpansion (.seq alignTallies (.seq allocateTallies prepareTallies))) s m es t mt := by
  constructor
  · intro r
    obtain ⟨_,_,first,_,rfl,align,other⟩ := Runs.seq_iff.mp r
    obtain ⟨_,_,middle,last,rfl,prepare,done⟩ := Runs.seq_iff.mp (allocateAndEvaluate_iff_finish.mp other)
    simpa only [Evaluator.finishExpansion,List.append_assoc] using (align.seq prepare).seq done
  · intro r
    obtain ⟨_,_,_,last,rfl,both,done⟩ := Runs.seq_iff.mp r
    obtain ⟨_,_,first,middle,rfl,align,prepare⟩ := Runs.seq_iff.mp both
    simpa only [alignedAllocateAndEvaluate,List.append_assoc] using align.seq
      (allocateAndEvaluate_iff_finish.mpr (prepare.seq done))

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.W0013
section


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClock
section
/-! # Physical clock of the public grouping passes of Section 8

All cable and delivery rows are charged, including the vacant rows in the
producer's rectangle. Only the compact declaration reader and its installer
depend on the binary word widths. The threshold for the entire grouping
stage is independent of the number of processors and of the stored words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open BorderVNP.Cube Filter TeamScales

/-- Charges for the descriptor scans in `scheduleGroups`, in native execution
order, excluding the two compact binary header passes. -/
def descriptorTicks (l : LabelIndex.Layout) (m : ℕ → ℕ) (z axes : ℕ)
    (g : GroupWeights.Layout) (t : TeamNative.Layout) :=
  LabelIndex.directoryTicks l z m +
    (NativeIntervals.setup.slots+(4*l.labels^2+2)+(2+l.cableCount*(NativeIntervals.cableStep.slots+1))) +
    (16+5*axes) +
    (CubeLengths.minSetup.slots+CubeLengths.pivot.slots+axes*(CubeLengths.minBody.slots+1)+2) +
    GroupWeights.checkedTicks g t + (CellBanks.setup.slots+l.cells*15+1) +
    (30+(l.labels*l.labels)*(24+27*axes)) +
    (Transmission.DataWriter.setup.slots+l.deliveryCount*(Transmission.DataWriter.step.slots+1)+5) +
    SharedRows.budget g.groups

/-- The native scalar header installer, compact field decoder and dense column
totals use these two binary widths of the physical header. -/
def declarationTicks (p : HeaderDecode.Layout) (dimension selectorBits : ℕ) :=
  (95+dimension+selectorBits+4*p.cw+4*p.rw) +
    (HeaderDecode.cost p+HeaderTotals.cost p.a (p.d*p.d))

/-- The entire descriptor charge is bounded at the original grid size. The
argument only needs the total number of reserved source rows, even when many
final cells are empty. -/
theorem descriptorTicks_le_envelope (l : LabelIndex.Layout) (m : ℕ → ℕ) (z a B V M : ℕ)
    (g : GroupWeights.Layout) (t : TeamNative.Layout) (hz : l.labels=z+1)
    (cells : g.cells=l.cells) (groups : t.groups=g.groups) (teams : t.r+1 ≤ g.groups)
    (alphabet : g.groups ≤ l.labels) (rows : 1+l.cells+l.cableCount+l.deliveryCount ≤ B*(V+1)*(M+1)) :
    descriptorTicks l m z a g t ≤ MeanChoice.scanEnvelope (2048*(a+1)*B) V M l.labels := by
  let N := 1+l.cells+l.cableCount+l.deliveryCount
  let P := (l.labels+1)^6
  let H := (a+1)*N*P
  have np : 1 ≤ N := by dsimp [N]; omega
  have pp : 1 ≤ P := pow_pos (Nat.zero_lt_succ _) _
  have base : N*P ≤ H := by dsimp [H]; rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _)
  have nH : N ≤ H := (Nat.le_mul_of_pos_right _ pp).trans base
  have pH : P ≤ H := (Nat.le_mul_of_pos_left _ np).trans base
  have sq : (l.labels+1)^2 ≤ P := Nat.pow_le_pow_right (Nat.zero_lt_succ _) (by decide)
  have cube : (l.labels+1)^3 ≤ P := Nat.pow_le_pow_right (Nat.zero_lt_succ _) (by decide)
  have lsq : l.labels*l.labels ≤ P := (Nat.mul_self_le_mul_self (Nat.le_succ _)).trans (by simpa only [pow_two] using sq)
  have gsq : g.groups*g.groups ≤ H := (Nat.mul_self_le_mul_self alphabet).trans (lsq.trans pH)
  have gteam : g.groups*(t.r+1) ≤ H := (Nat.mul_le_mul_left _ teams).trans gsq
  have gd : g.groups ≤ H := (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)).trans gteam
  have td := teams.trans gd
  have one := np.trans nH
  have ap : (a+1)*P ≤ H := by
    dsimp only [H]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ np)
  have aH : a ≤ H := (Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _ pp).trans ap)
  have pA : l.labels*l.labels*a ≤ H := by
    rw [Nat.mul_comm _ a]
    exact (Nat.mul_le_mul (Nat.le_succ _) lsq).trans ap
  have label := (LabelIndex.directoryTicks_le l m z hz).trans
    ((Nat.mul_le_mul_right _ (Nat.le_refl (600*N))).trans (Nat.mul_le_mul_left (600*N) cube))
  have labH : LabelIndex.directoryTicks l z m ≤ 600*H := by
    rw [Nat.mul_assoc] at label
    exact label.trans (Nat.mul_le_mul_left 600 base)
  have sh := SharedRows.budget_le g.groups
  change SharedRows.budget g.groups ≤ 91*(g.groups+1)^2 at sh
  have shH := sh.trans (Nat.mul_le_mul_left 91 ((Nat.pow_le_pow_left (Nat.succ_le_succ alphabet) 2).trans (sq.trans pH)))
  have lc : l.cells ≤ H := (show _ ≤ N by dsimp [N]; omega).trans nH
  have le : l.cableCount ≤ H := (show _ ≤ N by dsimp [N]; omega).trans nH
  have ld : l.deliveryCount ≤ H := (show _ ≤ N by dsimp [N]; omega).trans nH
  have ls := lsq.trans pH
  unfold descriptorTicks
  rw [GroupWeights.checkedTicks_eq _ _ groups,cells,pow_two]
  change LabelIndex.directoryTicks l z m + (28+(4*(l.labels*l.labels)+2)+(2+l.cableCount*23)) +
    (16+5*a)+(24+2+a*11+2)+
    (124+13*g.groups+21*(g.groups*g.groups)+13*l.cells+13*(t.r+1)+12*(g.groups*(t.r+1)))+
    (52+l.cells*15+1)+(30+(l.labels*l.labels)*(24+27*a))+(41+l.deliveryCount*43+5)+
    SharedRows.budget g.groups ≤ _
  have expand : (l.labels*l.labels)*(24+27*a) = 24*(l.labels*l.labels)+27*(l.labels*l.labels*a) := by ring
  rw [expand]
  calc
    _ ≤ 2048*H := by omega
    _ ≤ MeanChoice.scanEnvelope (2048*(a+1)*B) V M l.labels := by
      unfold H MeanChoice.scanEnvelope
      have h := Nat.mul_le_mul_left (2048*(a+1)) (Nat.mul_le_mul_right P rows)
      dsimp only [N,P]
      simpa only [Nat.mul_assoc] using h

/-- Binary work is linear in the installed field width and quadratic in the
symbol alphabet, including every lower-triangle padding cell. -/
theorem declarationTicks_le (p : HeaderDecode.Layout) (n bits w : ℕ) (hn : n ≤ p.a)
    (cw : p.cw ≤ w) (rw : p.rw ≤ w) :
    declarationTicks p n bits ≤ 256*(p.a+bits+1)*(p.d+1)^2*(w+1) := by
  change 95+n+bits+4*p.cw+4*p.rw+
    (77+(4+p.cw*12+1+3+(4+((p.d*p.d*p.a)*(3+(4+p.rw*12+1+3+1+1)+3+1)+1)))+
      (3+p.a*(7*(p.d*p.d)+7))) ≤ _
  calc
    _ ≤ 95+p.a+bits+4*w+4*w+
      (77+(4+w*12+1+3+(4+((p.d*p.d*p.a)*(3+(4+w*12+1+3+1+1)+3+1)+1)))+
        (3+p.a*(7*(p.d*p.d)+7))) := by gcongr
    _ ≤ _ := by
      simp only [pow_two]
      ring_nf
      omega

/-- Simultaneous public and word-dependent bounds. Each term is the sum of
actual native pass allowances. The public part uses the original tile and
reserved-row counts and the local part uses the width of the machine word. -/
theorem eventually_scheduleTicks {α ξ : ℝ} (hα : 0 < α) (a bits B C D : ℕ) (small : α*a < 1/10^6) :
    ∀ᶠ n : ℕ in atTop, ∀ (r R V M z w : ℕ) (l : LabelIndex.Layout) (m : ℕ → ℕ)
      (g : GroupWeights.Layout) (t : TeamNative.Layout) (p : HeaderDecode.Layout),
      1 ≤ r → 1 ≤ R → (V:ℝ) ≤ C*r*(n:ℝ)^(9/10:ℝ) → (M:ℝ) ≤ (n:ℝ)^(1/100:ℝ) →
      1+l.cells+l.cableCount+l.deliveryCount ≤ B*(V+1)*(M+1) →
      l.labels=Routing.labelCount a α n → l.labels=z+1 → g.cells=l.cells → t.groups=g.groups →
      t.r+1 ≤ g.groups → g.groups ≤ l.labels → p.d=g.groups → p.a=a →
      p.cw ≤ w → p.rw ≤ w → w ≤ logWidth r n ^ D →
      (descriptorTicks l m z a g t:ℝ) ≤ publicWork a α r n R ∧
      (declarationTicks p (a-1) bits:ℝ) ≤ (512*(a+bits+1):ℕ)*localWork a D α ξ r n R := by
  filter_upwards [MeanChoice.eventually_scanEnvelope hα a small (2048*(a+1)*B) C,eventually_ge_atTop 1] with n bound hn
  intro r R V M z w l m g t p hr hR Vcap Mcap rows Z hz cells groups teams alph d axes cw rw width
  constructor
  · have h := descriptorTicks_le_envelope l m z a B V M g t hz cells groups teams alph rows
    rw [Z] at h
    have cap := (Nat.cast_le (α:=ℝ)).mpr h |>.trans (bound r V M hr Vcap Mcap).le
    unfold publicWork
    norm_num1 at cap ⊢
    linarith [show 0 ≤ ((Routing.labelCount a α n:ℝ)+R)^10 by positivity]
  · have cap := declarationTicks_le p (a-1) bits w (by omega) cw rw
    let L := logWidth r n^D
    have lp : 1 ≤ L := Nat.one_le_pow _ _ (GeometryAdviceRate.indexWidths hr hn).1
    have wp : w+1 ≤ 2*L := by change w ≤ L at width; omega
    have dz : p.d+1 ≤ Routing.labelCount a α n+R := by omega
    have pos : 1 ≤ Routing.labelCount a α n+R := by omega
    have top := (Nat.pow_le_pow_left dz 2).trans (Nat.pow_le_pow_right pos (by decide : 2≤10))
    have b := cap.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ top) wp)
    rw [axes] at b
    have cast := (Nat.cast_le (α:=ℝ)).mpr b
    push_cast at cast ⊢
    unfold localWork
    dsimp only [L] at cast
    push_cast at cast
    nlinarith only [cast,show 0 ≤ ((512:ℝ)*(a+bits+1))*(exterior ξ r n:ℝ)*(logWidth r n:ℝ)^D by positivity]

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockRuns
section
/-! # Measured native grouping work on the actual boundary memories

The eleven boundary checks are the frame reads, representability and
non-aliasing premises of the individual word programs. A failed validation
has no returning run. Every returning execution with the indicated layout
satisfies the clock derived from the counted native loops.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube

/-- Concrete placements of the public arrays at their stages. -/
structure Placements where
  /-- Processed cable interval directory. -/
  intervals : NativeIntervals.Layout
  /-- Scalar data used to install the secondary header. -/
  header : CubeHeaderInstall.Inputs
  /-- Base of the copied broadcast. -/
  broadcast : ℕ
  /-- Address of the little-endian powers table. -/
  powers : ℕ
  /-- Histogram of local traffic by symbol. -/
  groups : GroupWeights.Layout
  /-- Owner and team load arrays. -/
  teams : TeamNative.Layout
  /-- True per-team exterior budget. -/
  exterior : ℕ
  /-- Computed two-word cell entries. -/
  banks : CellBanks.Layout
  /-- The full product-label pair directory. -/
  pairs : PairDirectory.Layout
  /-- Shared intervals appended to the data demand prefix. -/
  shared : SharedRows.Layout

theorem bounded_cost {w k : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} {post : NatState → Prop} (r : Runs pub mac c s m es t mt)
    (det : c.deterministic=true) (b : BoundedRun pub mac c s m k post) : traceCost es ≤ k := by
  obtain ⟨fs,u,mu,r',h,_⟩ := b
  obtain ⟨rfl,_,_⟩ := r'.unique_of_deterministic det r
  exact h

theorem checked_cost {w k : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} {ok : Prop} {post : NatState → Prop} (r : Runs pub mac c s m es t mt)
    (det : c.deterministic=true) (test : TestRun pub mac c s m k ok post) : traceCost es ≤ k :=
  bounded_cost r det (test.complete (test.sound r).1)

/-- A word fragment and its clock derived from raw operands at entry. -/
structure Pass {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) where
  /-- Native instructions. -/
  code : Code
  /-- Computed allowance. -/
  ticks : ℕ
  /-- Required addresses, field contents and representable values. -/
  ready : Memory w → Prop
  /-- Bound on every returning execution at a ready memory. -/
  measured : ∀ {s m es t mt}, ready m → Runs pub mac code s m es t mt → traceCost es ≤ ticks

variable {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)

/-- The actual frame satisfies each successive operand precondition on all
memories returned by the preceding fragments. -/
def AtEntries : List (Pass pub mac) → Bank w → Memory w → Prop
  | [], _, _ => True
  | p :: ps, s, m => p.ready m ∧ ∀ es t mt, Runs pub mac p.code s m es t mt → AtEntries ps t mt

private theorem block_cost (ps : List (Pass pub mac)) (nonempty : ps ≠ []) {s m es t mt}
    (ready : AtEntries pub mac ps s m) (run : Runs pub mac (.block (ps.map Pass.code)) s m es t mt) :
    traceCost es ≤ (ps.map Pass.ticks).sum := by
  induction ps generalizing s m es t mt with
  | nil => contradiction
  | cons p tail ih =>
    cases tail with
    | nil => simpa using p.measured ready.1 run
    | cons q qs =>
      obtain ⟨e,u,mu,f,rfl,first,rest⟩ := CellDispatch.seq_split run
      simpa only [traceCost,VPVNP.RAMBuckets.cost_append,List.map_cons,List.sum_cons] using
        Nat.add_le_add (p.measured ready.1 first) (ih (by simp) (ready.2 e u mu first) rest)

def labels (z : ℕ) (m₀ : Memory w) : Pass pub mac :=
  let base := (pub 0).val
  let old := readings m₀
  let l := LabelIndex.layout base old
  let lab := old (base+48)
  ⟨LabelIndex.directoryProgram,LabelIndex.directoryTicks l z old,fun m =>
    m=m₀ ∧ LabelIndex.Endpoints l old ∧ LabelIndex.Allocated l ∧ l.labels=z+1 ∧
    lab+l.cells ≤ l.heads ∧ base+56 < l.heads ∧ l.dataMean+l.labels ≤ 2^w ∧
    LabelIndex.wordEnvelope l.labels (LabelIndex.inputWidth l old) < 2^w,
    by
      rintro s m es t mt ⟨rfl,ep,alloc,sz,sep,frame,room,cap⟩ run
      obtain ⟨fs,u,mu,other,b,_⟩ := LabelIndex.native_table_codes pub mac z s m ep alloc sz sep frame room cap
      obtain ⟨rfl,_,_⟩ := other.unique_of_deterministic LabelIndex.directoryProgram_deterministic run
      exact b⟩

def intervals (l : LabelIndex.Layout) (p : Placements) : Pass pub mac :=
  let i := p.intervals
  ⟨NativeIntervals.prepare,NativeIntervals.setup.slots+(4*l.labels^2+2)+(2+l.cableCount*(NativeIntervals.cableStep.slots+1)),
    fun m => i.Fits w (readings m) ∧ (pub 0).val=i.frame ∧ i.Fields (readings m) ∧ i.alphabet=l.labels ∧ i.count=l.cableCount,
    by
      rintro s m es t mt ⟨fit,base,fields,z,rows⟩ run
      simpa only [← z,← rows] using bounded_cost run (by decide) (NativeIntervals.run_prepare pub mac i s m fit base fields)⟩

def powers (p : Placements) : Pass pub mac :=
  let d := p.header.d
  let a := p.header.a
  ⟨CubePowers.install,16+5*a,fun m =>
    readings m (readings pub 0+59)=d ∧ readings m (readings pub 0+60)=a ∧
    readings m (readings pub 0+62)=p.powers ∧ 1 ≤ d ∧ readings pub 0+62 < 2^w ∧ p.powers+a < 2^w ∧ d^a < 2^w,
    by
      rintro s m es t mt ⟨hd,ha,hb,positive,base,room,count⟩ run
      exact bounded_cost run (by decide) (CubePowers.install_run pub mac s m d a p.powers hd ha hb positive base room count)⟩

def installHeader (n bits : ℕ) (p : Placements) : Pass pub mac :=
  let h := p.header
  ⟨CubeHeaderInstall.install n bits,h.cost n bits,fun m => h.Loaded (readings pub) (readings m) ∧ h.Fits w n bits (readings pub 0),
    by
      rintro s m es t mt ⟨load,fit⟩ run
      exact bounded_cost run (CubeHeaderInstall.install_deterministic ..) (CubeHeaderInstall.install_run pub mac s m h load fit)⟩

def decodeHeader (p : Placements) : Pass pub mac :=
  let d := p.header.decoder p.broadcast
  ⟨HeaderDecode.program,HeaderDecode.cost d + HeaderTotals.cost d.a (d.d*d.d),fun m =>
    HeaderDecode.Fits d w ∧ HeaderDecode.AtFrame d (readings pub) (readings m) ∧
    readings pub 0+63 < 2^w ∧ d.header+12 < 2^w ∧ d.totals+d.a ≤ 2^w ∧
    (d.dense+d.entries ≤ d.totals ∨ d.totals+d.a ≤ d.dense) ∧ d.d*d.d*d.cap < 2^w,
    by
      rintro s m es t mt ⟨fit,fields,base,header,totals,apart,sumFits⟩ run
      exact checked_cost run (by decide) (HeaderDecode.program_run _ _ _ fit fields base header totals apart sumFits)⟩

def minimum (p : Placements) : Pass pub mac :=
  ⟨CubeLengths.minimum,CubeLengths.minSetup.slots+CubeLengths.pivot.slots+p.header.a*(CubeLengths.minBody.slots+1)+2,
    fun m => CubeLengths.Fits w (readings pub) (readings m) ∧
      (CubeLengths.layout (readings pub) (readings m)).coordinates=p.header.a,
    by
      rintro s m es t mt ⟨fit,axes⟩ run
      simpa only [axes] using checked_cost run (by decide) (CubeLengths.minimum_run s m fit)⟩

def assign (p : Placements) : Pass pub mac :=
  let g := p.groups
  let t := p.teams
  let X := p.exterior
  ⟨GroupWeights.checkedSchedule,GroupWeights.checkedTicks g t,fun m =>
    readings pub 0=g.frame ∧ GroupWeights.CheckedFrame g t (readings m) w X ∧
    ∑ i ∈ Finset.range g.groups,g.weight (readings m) i < 2^w,
    by
      rintro s m es u mu ⟨base,h,sumFits⟩ run
      let first := GroupWeights.run_schedule pub mac g t s m base h.fields h.setup h.fits h.allocated h.frameFit h.frame
        h.groups h.weights h.keepAssign sumFits
      let test := GroupWeights.checked_test pub mac g t s m X first _ rfl (base ▸ h.budgetFields)
        (base ▸ h.budgetFits) (base ▸ h.keepBudget)
      exact checked_cost run (by decide) test⟩

def cellBanks (l : LabelIndex.Layout) (p : Placements) : Pass pub mac :=
  let b := p.banks
  ⟨CellBanks.install,CellBanks.setup.slots+l.cells*15+1,fun m =>
    readings pub 0=b.frame ∧ b.Fields (readings m) ∧ b.Fits w ∧ b.cells=l.cells,
    by
      rintro s m es t mt ⟨base,fields,fit,cells⟩ run
      simpa only [cells] using bounded_cost run (by decide) (CellBanks.install_run pub mac b s m base fields fit)⟩

def pairs (l : LabelIndex.Layout) (p : Placements) : Pass pub mac :=
  let v := p.pairs
  ⟨PairDirectory.directory,30+l.labels*l.labels*(24+27*p.header.a),fun m =>
    v.Fits w ∧ (pub 0).val=v.frame ∧ v.Fields (readings m) ∧ v.Z=l.labels ∧ v.axes=p.header.a,
    by
      rintro s m es t mt ⟨fit,base,fields,z,axes⟩ run
      simpa only [PairDirectory.Layout.count,z,axes] using
        (PairDirectory.directory_image_of_run pub mac v fit base fields run).1⟩

def data (l : LabelIndex.Layout) : Pass pub mac :=
  ⟨Transmission.DataWriter.program,Transmission.DataWriter.setup.slots+l.deliveryCount*(Transmission.DataWriter.step.slots+1)+5,
    fun m => let d := Transmission.DataWriter.layout (readings pub) (readings m)
      (pub 0).val+72 < 2^w ∧ 0 < d.pins.teams ∧ d.pins.stride < 2^w ∧
      d.output+d.count*7 < 2^w ∧ Transmission.DataWriter.Separate d (readings m) ∧
      (∀ i < d.count, Transmission.DataWriter.RowFits w d (readings m) i) ∧ d.count=l.deliveryCount,
    by
      rintro s m es t mt ⟨base,teams,stride,endFit,apart,rowFit,count⟩ run
      obtain ⟨fs,u,other,b⟩ := Transmission.DataWriter.program_runs pub mac s m base teams stride endFit apart rowFit
      obtain ⟨rfl,_,_⟩ := other.unique_of_deterministic (by decide) run
      simpa only [count] using b⟩

def sharedRows (p : Placements) : Pass pub mac :=
  let x := p.shared
  ⟨SharedRows.program,SharedRows.budget p.groups.groups,fun m =>
    x.Fits w (readings m) ∧ (pub 0).val=x.frame ∧ x.Fields (readings m) ∧ x.groups=p.groups.groups,
    by
      rintro s m es t mt ⟨fit,base,fields,g⟩ run
      simpa only [g] using bounded_cost run (by decide) (SharedRows.run_program pub mac x s m fit base fields)⟩

/-- The native stage checks in the precise sequence of `scheduleGroups`. -/
def passes (z n bits : ℕ) (m : Memory w) (p : Placements) : List (Pass pub mac) :=
  let l := LabelIndex.layout (pub 0).val (readings m)
  [labels pub mac z m,intervals pub mac l p,powers pub mac p,installHeader pub mac n bits p,
    decodeHeader pub mac p,minimum pub mac p,assign pub mac p,cellBanks pub mac l p,pairs pub mac l p,
    data pub mac l,sharedRows pub mac p]

/-- Every returning execution incurs at most the sum of the two measured
components. The only hypotheses on the path are the public input, word-room
and layout predicates at each preceding fragment's output. -/
theorem scheduleGroups_traceCost (z n bits : ℕ) (p : Placements) {s m es t mt}
    (ready : AtEntries pub mac (passes pub mac z n bits m p) s m)
    (run : Runs pub mac (scheduleGroups n bits) s m es t mt) :
    let l := LabelIndex.layout (pub 0).val (readings m)
    traceCost es ≤ descriptorTicks l (readings m) z p.header.a p.groups p.teams +
      declarationTicks (p.header.decoder p.broadcast) n bits := by
  let ps := passes pub mac z n bits m p
  have charged := block_cost pub mac ps (by simp [ps,passes]) ready run
  apply charged.trans_eq
  simp only [ps,passes,labels,intervals,powers,installHeader,decodeHeader,minimum,assign,cellBanks,
    pairs,data,sharedRows,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
    descriptorTicks,declarationTicks,CubeHeaderInstall.Inputs.cost,CubeHeaderInstall.Inputs.decoder]
  ac_rfl

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockSparse
section
/-! # The physical sparse exterior directory clock

The fragment producer rereads both cable endpoints and the actual compacted
delivery directory. The stable bucket scans one quadruple per occupied span
and a header for each cell. Their combined clock is bounded by the descriptor
charge at the same row counts, including vacant cable and delivery rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube Diagonal.ExternalSew.Fragments

/-- The actual public fragment and bucket loop bounds. -/
def fragmentDirectoryTicks (f : FragmentRows.Layout) (m : ℕ → ℕ) :=
  256*(2*f.host.count+f.count+1)+(31+19*f.cells+38*(f.stream m).length)

/-- Each physical input row and occupied stream row fits a constant number
of the original descriptor scan's steps. -/
theorem fragmentDirectory_le (f : FragmentRows.Layout) (m : ℕ → ℕ)
    (l : LabelIndex.Layout) (before : ℕ → ℕ) (z a : ℕ) (g : GroupWeights.Layout) (t : TeamNative.Layout)
    (cables : f.host.count ≤ l.cableCount) (rows : f.count ≤ l.deliveryCount) (cells : f.cells ≤ l.cells) :
    fragmentDirectoryTicks f m ≤ 32*descriptorTicks l before z a g t := by
  have compact : (f.stream m).length ≤ 2*f.host.count+f.count := by
    simpa only [FragmentRows.Layout.stream,List.length_map,List.length_range] using
      stream_length f.host m (fun c => m (f.supplied+c)) ((List.range f.count).map (f.row m))
  unfold fragmentDirectoryTicks descriptorTicks
  change _ ≤ 32*(LabelIndex.directoryTicks l z before+
    (28+(4*l.labels^2+2)+(2+l.cableCount*23))+_+_+_+
    (CellBanks.setup.slots+l.cells*15+1)+_+(41+l.deliveryCount*43+5)+_)
  omega

/-- The two passes use the physically emitted quadruple bank. The tag of
each occupied row comes from that bank, and the second pass starts at the
exact memory produced by the first. -/
theorem fragmentDirectory_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (f : FragmentRows.Layout) (b : FragmentBucket.Layout) (ctl : ℕ)
    (layout : f=FragmentRows.Layout.fromFrame (readings pub 0) (readings m))
    (fit : f.Fits w (readings m)) (base : b.quads=f.quads) (rows : b.rows=(f.stream (readings m)).length)
    (cells : b.cells=f.cells) (room : b.Fits w)
    (header : b.Header (readings pub 0) ctl (f.image (readings m)))
    (frame : readings pub 0+92 < 2^w) (control : ctl+33 < 2^w) :
    BoundedRun pub mac (.seq FragmentRows.program FragmentBucket.program) s m (fragmentDirectoryTicks f (readings m))
      (fun _ => True) := by
  let tag := f.bucketTag fit b rows cells
  let fields := fun i => FragmentRows.fieldValue (f.bucketRow (readings m) b rows i)
  have first := FragmentRows.program_run pub mac s m f layout fit
  have finish (u : Bank w) (mu : Memory w) (image : readings mu=f.image (readings m)) :=
    FragmentBucket.program_runs pub mac u mu b tag fields (readings pub 0) ctl room
      (image ▸ f.bucket_input fit b base rows cells) rfl (image ▸ header) frame control
  apply (first.seq (Q:=fun _ => True) (t:=31+19*b.cells+38*b.rows)
    (fun u mu image => (finish u mu image).mono le_rfl (fun _ _ => True.intro))).mono
  · simp only [fragmentDirectoryTicks,cells,rows,le_refl]
  · exact fun _ _ => True.intro

/-- The charged event stream is the unique returned stream of both native passes. -/
theorem fragmentDirectory_return {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s m es t mt}
    {f : FragmentRows.Layout} (real : BoundedRun pub mac (.seq FragmentRows.program FragmentBucket.program) s m
      (fragmentDirectoryTicks f (readings m)) (fun _ => True))
    (run : Runs pub mac (.seq FragmentRows.program FragmentBucket.program) s m es t mt) :
    traceCost es ≤ fragmentDirectoryTicks f (readings m) := by
  obtain ⟨fs,u,mu,replay,cost,_⟩ := real
  exact (run.unique_of_deterministic (by decide) replay).1 ▸ cost

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockCube
section
/-! # Charging the local cube passes and the packet ID loop

The number of local gadget queries is the vertex count written by the
owned-group traversal. Each strict row emits at most one vertex per trial
scanned by that role. The sum over the executing team's owner fiber bounds
all ID, reference, and five-word increment writes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open BorderVNP.Cube Physical TeamRowClock Finset

private theorem strictVertices_le_trials (n d blocks : ℕ) :
    TeamRows.strictVertices n d blocks ≤ Physical.Owned.packetTrials n d blocks := by
  have bin : d.choose 2 * 2 ≤ d*d := by
    rw [Nat.choose_two_right]
    exact (Nat.div_mul_le_self ..).trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))
  calc
    TeamRows.strictVertices n d blocks = (d.choose 2*2)^n*2*blocks := by
      unfold TeamRows.strictVertices
      rw [mul_pow]
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 2 (Nat.pow_le_pow_left bin n))

private theorem trials_le_scan (n d blocks cb : ℕ) :
    Physical.Owned.packetTrials n d blocks ≤ packetScan n d blocks cb := by
  unfold packetScan
  have h := sum_le_sum (s := (univ : Finset (Fin (Physical.Owned.packetTrials n d blocks))))
    (fun i _ => show 1 ≤ 6*n+22+(if Physical.Owned.packetTrialValid i then cb else 1) by omega)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  exact h.trans (Nat.le_succ _)

/-- Number of physical triples emitted up to the end of the row scan. Its
local cost bound includes precisely the rows owned by the given team. -/
theorem vertexPrefix_le_roleTicks (dispatch : TeamRowPrepare.Layout) (owner : ℕ → ℕ)
    (n blocks b h K s : ℕ) {d : ℕ} (hd : dispatch.d=d) (axis : Fin (n+1)) :
    TeamRows.vertexPrefix dispatch owner n blocks (dispatch.d*dispatch.d) ≤
      TeamRows.ticks dispatch owner (roleAt
        (physicalRoleTicks blocks b h K s axis : Fin d → Fin d → ℕ)) := by
  subst d
  let role : Fin dispatch.d → Fin dispatch.d → ℕ := physicalRoleTicks blocks b h K s axis
  unfold TeamRows.vertexPrefix TeamRows.ticks
  apply le_trans _ (Nat.le_succ _)
  apply le_trans _ (Nat.le_add_left ..)
  apply sum_le_sum
  intro q hq
  by_cases own : owner (q/dispatch.d)=dispatch.teamID
  · by_cases eq : q/dispatch.d=q%dispatch.d
    · simp [eq]
    · simp only [own,true_and,ite_true,ite_eq_left eq]
      apply le_trans _ (Nat.le_add_left ..)
      let k : Fin (dispatch.d*dispatch.d) := ⟨q,mem_range.mp hq⟩
      have unequal : k.divNat ≠ k.modNat := by
        intro h
        exact eq (congrArg Fin.val h)
      change TeamRows.strictVertices n dispatch.d blocks ≤ roleAt role q
      simp only [roleAt,dite_eq_left (mem_range.mp hq),finProdFinEquiv_symm_apply,role,physicalRoleTicks,checkedRoleTicks]
      apply le_trans _ (Nat.le_add_left ..)
      change TeamRows.strictVertices n dispatch.d blocks ≤ vertexTicks n dispatch.d blocks K h k.divNat k.modNat
      rw [vertexTicks,ite_eq_right unequal]
      exact (strictVertices_le_trials ..).trans (trials_le_scan ..)
  · simp [own]

/-- Charges of the physical reference emitter, selected ID lookup and cube
suffix appender for the number of triples in the actual directory. -/
def packetIDTicks (count width : ℕ) :=
  (DiagonalTallyPacketEmit.setup.slots+DiagonalTallyPacket.setup.slots+4+
    count*(2*(DiagonalTallyPacketEmit.descStep.slots+1)+11)+(count*width)*(DiagonalTallyPacketEmit.refStep.slots+1+8)) +
  (DiagonalTallyCubeSuffix.setup.slots+count*(DiagonalTallyCubeSuffix.step.slots+1)+1+(writeFrame 15 62 63 35).slots)

/-- Numeric packet charges include every traversed binary input address. -/
theorem packetIDTicks_eq (count width : ℕ) : packetIDTicks count width = 109+(43+33*width)*count := by
  change (43+19+4+count*(2*(8+1)+11)+(count*width)*(24+1+8))+
    (38+count*(13+1)+1+4) = _
  ring

/-- Constant for a fixed packet format and argument width, uniform in all
alphabet, ownership, packet, and cable counts. -/
def cubeCoefficient (n b h K s width : ℕ) :=
  (44+33*width)*physicalCoefficient n b h K s+100000000

/-- Costs of owned row roles, padding, host scatter and the actual gadget-ID
and tally suffix loops, including the scalar instructions that align the residue
arena. Only the single scan of the public cable list is outside the team
raw volume and the square product-alphabet term. -/
theorem cubeTicks_le {g : GroupWeights.Layout} {t : TeamNative.Layout} {orig mem : ℕ → ℕ}
    {n blocks b K h : ℕ} {D : LengthDeclaration n g.groups}
    {A : Type*} [Fintype A] {label : Fin g.cells → Label (n+1) g.groups}
    {recv : A → Fin g.cells} {incoming : A → ℕ}
    (result : GroupWeights.ScheduleResult g t orig mem)
    (image : GroupWeights.PhysicalImage g orig blocks b K h D label recv incoming)
    (team : Fin (t.r+1)) (dispatch : TeamRowPrepare.Layout) (hd : dispatch.d=g.groups)
    (ht : dispatch.teamID=team.val) (X s width : ℕ) (positive : 0 < h*b) (alphabet : 0 < g.groups)
    (pass : (TeamBudget.Layout.mk (t.r+1) X t.totals).Passes mem)
    (pad : Padding.Layout) (padMem used : ℕ → ℕ)
    (tail : Padding.TailHeader D.1 (fun u : Fin g.groups => mem (t.owners+u.val))
      (Function.Embedding.refl ℕ) team.val pad padMem used blocks b h K s)
    (host : HostScatter.Layout) (hostMem : ℕ → ℕ) (hostTeam : host.team=team.val)
    (hostRows : host.ScheduledCables hostMem (blocks*(h*b)) D.1 (fun u : Fin g.groups => mem (t.owners+u.val))) :
    let owner (u : ℕ) := mem (t.owners+u)
    let count := TeamRows.vertexPrefix dispatch owner n blocks (dispatch.d*dispatch.d)
    let visits := TeamRows.ticks dispatch owner (roleAt (physicalRoleTicks blocks b h K s D.1 :
      Fin g.groups → Fin g.groups → ℕ))
    4+(visits+11)+pad.budget padMem+
      (HostScatter.setup.slots+HostScatter.traversalTicks host hostMem)+packetIDTicks count width+DiagonalTallyRAM.alignTallies.slots ≤
      82*host.count+cubeCoefficient n b h K s width*((g.groups^(n+1))^2+X+1) := by
  intro owner count visits
  let Z := (g.groups^(n+1))^2
  let C := physicalCoefficient n b h K s
  have rows : visits ≤ C*(Z+X) := checkedTeamTicks_le_sq result image team dispatch hd ht X s positive alphabet pass
  have vc : count ≤ visits := by
    exact vertexPrefix_le_roleTicks dispatch owner n blocks b h K s hd D.1
  have cap := (TeamBudget.Layout.le_teamLimit ⟨t.r+1,X,t.totals⟩ _).mp (pass.1 team.val team.isLt)
  have endpoints := host.incident_le_teamLimit hostMem result image team hostTeam hostRows X cap
  have raw := (ownedRaw_le_stored result image team).trans (pass.1 team.val team.isLt)
  have padBits := tail.assigned_le_raw
  have pt : pad.team = team.val := tail.site
  have bt : ∑ k ∈ range pad.count,(pad.assigned padMem k false+pad.assigned padMem k true) ≤
      2*(1000000*X/256) := by
    apply padBits.trans
    simpa only [Function.Embedding.refl_apply,pt,ownedRaw,TeamBudget.Layout.teamLimit,Nat.mul_comm X 1000000] using Nat.mul_le_mul_left 2 raw
  have pcount : pad.count = Z := by
    simp only [Padding.Layout.count,tail.alphabet.1,Z,pow_two]
  have fit : 1000000*X/256 ≤ 1000000*X := Nat.div_le_self ..
  have hpad : pad.budget padMem ≤ 66+130*Z+46000000*X := by
    change 64+2+pad.count*(2*64+2)+23*(∑ k ∈ range pad.count, _) ≤ _
    rw [← pcount]
    omega
  have hhost : HostScatter.setup.slots+HostScatter.traversalTicks host hostMem ≤
      68+82*host.count+44000000*X := by rw [HostScatter.program_ticks]; omega
  have vv := Nat.mul_le_mul_left (43+33*width) (vc.trans rows)
  rw [packetIDTicks_eq]
  have align : DiagonalTallyRAM.alignTallies.slots ≤ 32 := by decide
  change _ ≤ 82*host.count+((44+33*width)*C+100000000)*(Z+X+1)
  calc
    _ ≤ 4+(C*(Z+X)+11)+(66+130*Z+46000000*X)+(68+82*host.count+44000000*X)+
        (109+(43+33*width)*(C*(Z+X)))+32 := by gcongr
    _ ≤ _ := by ring_nf; omega

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockRate
section
/-! # Uniform physical grouping and cube clocks

The public cable sweep is charged to the same reserved cable rows as the
interval producer. The declaration and the owned vertex, padding, host and
query loops fit the word-dependent component of (8.3). All coefficients
and the threshold precede the batch, the frame, and the declaration.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open BorderVNP.Cube TeamScales Filter VPVNP.BurstRAM

/-- A host-side cable sweep uses at most four times the descriptor charge
because the directed interval pass already spends 23 ticks on each cable. -/
theorem cableSweep_le (l : LabelIndex.Layout) (m : ℕ → ℕ) (z a : ℕ)
    (g : GroupWeights.Layout) (t : TeamNative.Layout) :
    82*l.cableCount ≤ 4*descriptorTicks l m z a g t := by
  have h : 23*l.cableCount ≤ descriptorTicks l m z a g t := by
    unfold descriptorTicks
    change 23*l.cableCount ≤ LabelIndex.directoryTicks l z m+(28+(4*l.labels^2+2)+(2+l.cableCount*23))+_
      +_+_+_+_+_+_
    omega
  omega

/-- The concrete square-label and exterior volume allowance is absorbed by
the local-work scale. The final one covers an empty assignment to a team. -/
theorem cubeUnits_le_localWork {a D n r R : ℕ} {α ξ : ℝ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hR : 1 ≤ R) :
    ((Routing.labelCount a α n:ℝ)^2+(exterior ξ r n:ℝ)+1) ≤ 2*localWork a D α ξ r n R := by
  let Z : ℝ := Routing.labelCount a α n
  let X : ℝ := exterior ξ r n
  let L : ℝ := (logWidth r n:ℝ)^D
  have zp : 0 ≤ Z := by dsimp [Z]; positivity
  have xp : 0 ≤ X := by dsimp [X]; positivity
  have rp : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  have p : 1 ≤ Z+R := by linarith
  have ps := (pow_le_pow_left₀ zp (show Z ≤ Z+R by linarith) 2).trans
    (pow_le_pow_right₀ p (by decide : 2 ≤ 10))
  have q : 1 ≤ (Z+R)^10 := one_le_pow₀ p
  have lp : 1 ≤ L := one_le_pow₀ (by exact_mod_cast (GeometryAdviceRate.indexWidths hr hn).1)
  have b : X+(Z+R)^10 ≤ (X+(Z+R)^10)*L := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left lp (show 0 ≤ X+(Z+R)^10 by positivity)
  change Z^2+X+1 ≤ 2*((X+(Z+R)^10)*L)
  linarith only [ps,q,b,xp]

/-- Apply the producer's actual epoch multiplicity and degree rectangle to
all grouping and cube stages together. The frame-to-frame time estimate for
`scheduleGroups` and the row/ID/cable estimate share these two allowances. -/
theorem eventually_groupingAndCube {α ξ τ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ)
    (a bits B C D G K F : ℕ) (small : α*a < 1/10^6) (alphaCap : α ≤ 1/1000)
    (hG : 1 ≤ G) (hK : 1 ≤ K) (growth : τ*Real.logb 2 G ≤ α/10) (fan : τ*Real.logb 2 K ≤ α) :
    ∀ᶠ n : ℕ in atTop, ∀ (r R V z w : ℕ) (l : LabelIndex.Layout) (m : ℕ → ℕ)
      (g : GroupWeights.Layout) (t : TeamNative.Layout) (p : HeaderDecode.Layout),
      1 ≤ r → 1 ≤ R → (V:ℝ) ≤ C*r*(n:ℝ)^(9/10:ℝ) →
      1+l.cells+l.cableCount+l.deliveryCount ≤ B*(V+1)*(max (G^epochs τ n) (teams α τ K n)+1) →
      l.labels=Routing.labelCount a α n → l.labels=z+1 → g.cells=l.cells → t.groups=g.groups →
      t.r+1 ≤ g.groups → g.groups ≤ l.labels → p.d=g.groups → p.a=a →
      p.cw ≤ w → p.rw ≤ w → w ≤ logWidth r n ^ D →
      ((descriptorTicks l m z a g t+82*l.cableCount:ℕ):ℝ) ≤ 5*publicWork a α r n R ∧
      ((declarationTicks p (a-1) bits + F*(l.labels^2+exterior ξ r n+1):ℕ):ℝ) ≤
        ((512*(a+bits+1)+2*F:ℕ):ℝ)*localWork a D α ξ r n R := by
  filter_upwards [eventually_scheduleTicks (ξ:=ξ) hα a bits B C D small,eventually_ge_atTop 1] with n rate hn
  intro r R V z w l m g t p hr hR hV rows Z hz cells groups team groupCount d axes cw rw width
  have hM := LabelIndex.multiplicity_le hn hτ alphaCap hG hK growth fan
  obtain ⟨desc,decl⟩ := rate r R V _ z w l m g t p hr hR hV hM rows Z hz cells groups team groupCount d axes cw rw width
  have cables := Nat.cast_le (α:=ℝ) |>.mpr (cableSweep_le l m z a g t)
  have cube := mul_le_mul_of_nonneg_left (cubeUnits_le_localWork (a:=a) (D:=D) (α:=α) (ξ:=ξ) hn hr hR) (Nat.cast_nonneg F)
  rw [← Z] at cube
  push_cast at cables decl ⊢
  constructor <;> linarith only [desc,cables,decl,cube]

/-- The fetched grouping fragment on a well-placed physical frame satisfies
(8.3) uniformly, with the exact trace semantics of the signed assembly. -/
theorem eventually_scheduleGroups_trace {α ξ τ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ)
    (a bits B C D G K : ℕ) (small : α*a < 1/10^6) (alphaCap : α ≤ 1/1000)
    (hG : 1 ≤ G) (hK : 1 ≤ K) (growth : τ*Real.logb 2 G ≤ α/10) (fan : τ*Real.logb 2 K ≤ α) :
    ∀ᶠ n : ℕ in atTop, ∀ (r R V z w : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
      (p : Placements) (s t : Bank w) (m mt : Memory w) (es : List (TeamRAM.Event w)),
      let l := LabelIndex.layout (pub 0).val (readings m)
      let header := p.header.decoder p.broadcast
      1 ≤ r → 1 ≤ R → (V:ℝ) ≤ C*r*(n:ℝ)^(9/10:ℝ) →
      1+l.cells+l.cableCount+l.deliveryCount ≤ B*(V+1)*(max (G^epochs τ n) (teams α τ K n)+1) →
      l.labels=Routing.labelCount a α n → l.labels=z+1 → p.groups.cells=l.cells → p.teams.groups=p.groups.groups →
      p.teams.r+1 ≤ p.groups.groups → p.groups.groups ≤ l.labels → p.header.d=p.groups.groups → p.header.a=a →
      header.cw ≤ w → header.rw ≤ w → w ≤ logWidth r n ^ D →
      AtEntries pub mac (passes pub mac z (a-1) bits m p) s m →
      Runs pub mac (scheduleGroups (a-1) bits) s m es t mt →
      (traceCost es:ℝ) ≤ publicWork a α r n R+((512*(a+bits+1):ℕ):ℝ)*localWork a D α ξ r n R := by
  filter_upwards [eventually_scheduleTicks (ξ:=ξ) hα a bits B C D small,eventually_ge_atTop 1] with n rate hn
  intro r R V z w pub mac p s t m mt es l header hr hR hV rows Z hz cells groups team groupCount d axes cw rw width ready run
  have hM := LabelIndex.multiplicity_le hn hτ alphaCap hG hK growth fan
  obtain ⟨desc,decl⟩ := rate r R V _ z w l (readings m) p.groups p.teams header hr hR hV hM rows Z hz cells groups
    team groupCount d axes cw rw width
  have actual := Nat.cast_le (α:=ℝ) |>.mpr (scheduleGroups_traceCost pub mac z (a-1) bits p ready run)
  change (traceCost es:ℝ) ≤ ((descriptorTicks l (readings m) z p.header.a p.groups p.teams +
    declarationTicks header (a-1) bits:ℕ):ℝ) at actual
  rw [axes,Nat.cast_add] at actual
  exact actual.trans (add_le_add desc decl)

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockTally
section
/-! # Charging the aligned tally and final lead-team reader

Sparse work is counted on the physically emitted cell reports and owned
vertices. The remaining work processes the complete rectangular table of
team subtotals. Both that rectangle and the lead team's exact staged reader
fit one fixed polynomial in the chosen reader charge and the number of teams.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM DiagonalTallyRAM DiagonalTallyMaterialize DiagonalTallyCellReports
open ResidueRates DiagonalResidueRAM Filter

/-- Sparse, rectangular and fixed scalar charges of the complete aligned
arena. The count and the materializer's bit visits use the actual record list. -/
theorem alignedWork_le (a : Arena) {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor)
    (vertices : ℕ) (record : Fin vertices → Operand) (cube : ∀ j, (record j).digits.length=1)
    (pubWords powers w : ℕ) (countFields : cs.length*(l.gadgets+l.gadgets*l.countWidth) ≤ pubWords)
    (use : teamWeighted cs ≤ powers) (count : a.count=(cellOperands cs q ++ List.ofFn record).length)
    (width : a.width ≤ w) :
    let os := cellOperands cs q ++ List.ofFn record
    alignTallies.slots+allocateTallies.slots+a.work w os ≤
      64*(pubWords+powers+vertices)+512*(a.teams+1)*(a.dim+1)*(w+1) := by
  intro os
  have mat := materialize_charge cs q vertices record cube pubWords powers countFields use
  have simple : a.count ≤ pubWords+powers+vertices := by
    rw [count,List.length_append,List.length_ofFn,(actual_operand_sizes cs q).1]
    rw [Nat.mul_add] at countFields
    omega
  change 16+21*os.length+8*(os.map fun o => o.digits.length).sum+1 ≤ 16+1+21*pubWords+29*(powers+vertices) at mat
  change 14+49+(16+21*os.length+8*(os.map fun o => o.digits.length).sum+1+(11+4*a.dim+1)+
    (19+22+20+18+(13*a.count+3)+(8*(a.teams*a.dim)*(a.width+1)+8)+(6*a.dim+1)+((5*a.teams+8)*a.dim+1))+
    19+10*(a.dim*w)+1) ≤ _
  calc
    _ ≤ 14+49+(17+21*pubWords+29*(powers+vertices)+(11+4*a.dim+1)+
      (19+22+20+18+(13*(pubWords+powers+vertices)+3)+(8*(a.teams*a.dim)*(w+1)+8)+(6*a.dim+1)+
      ((5*a.teams+8)*a.dim+1))+19+10*(a.dim*w)+1) := by gcongr
    _ ≤ _ := by ring_nf; omega

/-- Aligned allocation and all tally stages execute on the emitted count/use
descriptors and vertex suffix. The serialized words are the exact natural
team sums. The sparse bound counts only occupied descriptors and bits. -/
theorem aligned_natural_run {w : ℕ} (a : Arena) {l : ReportLayout} (cs : List (ReportCell l))
    (q : ReportCursor) (vertices : ℕ) (record : Fin vertices → Operand) (cube : ∀ j, (record j).digits.length=1)
    (pubWords powers : ℕ) (countFields : cs.length*(l.gadgets+l.gadgets*l.countWidth) ≤ pubWords)
    (use : teamWeighted cs ≤ powers) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (ptr : ℕ) (rows : Fin a.teams → Fin a.dim → ℕ) :
    let os := cellOperands cs q ++ List.ofFn record
    a.alignedSeed pub m ptr → ∀ fit : a.Fits w (pub 0).val, (pub 0).val+101 < 2^w →
    supplied m a.fresh ptr os →
    (∀ j, operandReads ptr os j → outsidePointers (pub 0).val j ∧ j≠(pub 0).val+34) →
    (∀ j, a.raw≤j → j<a.raw+(a.teams*a.dim)*a.width → outsidePointers (pub 0).val j ∧ j≠(pub 0).val+34) →
    os.length=a.count → (∀ o∈os,o.pair.1<a.dim) →
    DiagonalTallyBits.WordsAt m a.raw (broadcast a.width rows) →
    (∀ c,a.localRow os c.val=rows ⟨a.team,fit.team⟩ c) →
    (∀ i c,rows i c<2^a.width) → (∀ c,∑ i, rows i c<2^w) →
    ∃ es t m', Runs pub mac alignedAllocateAndEvaluate s m es t m' ∧
      traceCost es ≤ 64*(pubWords+powers+vertices)+512*(a.teams+1)*(a.dim+1)*(w+1) ∧
      (∀ e∈es,e.choices=[] ∧ e.sign=.plus ∧ e.action.extra=0) ∧
      ∀ c : Fin a.dim, ∀ j<w, m' ((a.bitFrame w).dst+(c.val*w+j))=word w (((∑ i,rows i c).testBit j).toNat) := by
  intro os seed fit header ops opSep rawSep count coords bits localCounts rowFit sumFit
  obtain ⟨es,t,mt,run,cost,trace,out⟩ := alignedAllocateAndEvaluate_natural_runs a pub mac s m os ptr rows
    seed fit header ops opSep rawSep count coords bits localCounts rowFit sumFit
  exact ⟨es,t,mt,run,cost.trans (alignedWork_le a cs q vertices record cube pubWords powers w
    countFields use count.symm fit.width),trace,out⟩

/-- The exact lead-team staging and gate/guess scan fit the same charge as
the selected finite-field verifier. The other teams' seven instructions
fit the same upper bound. -/
theorem leadTicks_le (x : ReaderSizes) (k v : ℕ) (hv : v ≤ x.guessBits) :
    max 7 (6+(prepareTicks x.publicBits k x.word+ticks k v)) ≤ 7+x.stagedCharge k := by
  let B := x.publicBits+x.guessBits+k+x.word
  have h := staged_ticks_le (u:=x.publicBits) (k:=k) (v:=v) (w:=x.word) (B:=B)
    (by dsimp [B]; omega) (by dsimp [B]; omega) (by dsimp [B]; omega) (by dsimp [B]; omega)
  dsimp only [ReaderSizes.stagedCharge]
  dsimp only [B] at h
  omega

/-- For either physical team role, every returning actual lead fragment is
charged to its staged certificate. The word-room and source premises are
needed only for the reader invoked on team zero. -/
theorem lead_traceCost {w u v k : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (x : ReaderSizes) (hu : u=x.publicBits) (hw : w=x.word) (hv : v ≤ x.guessBits)
    (s : Bank w) (mem : Memory w) (base start dense : ℕ) (src : Fin u → ℕ)
    (c : VPVNP.BooleanTranscript.Circuit (Fin u ⊕ Fin v) k) (bits : Fin u → Bool)
    (zero : mem (pub 0).val = 0 → DiagonalResidueRAM.Layout base start dense src v k w ∧ (pub 0).val+30<2^w ∧
      packFrame pub mem dense start (6+3*k+u) ∧
      DiagonalTallyBits.WordsAt mem dense ((payload w base start c src).map wordBits) ∧
      ∀ i, mem (src i)=wordBit w (bits i))
    {es t mt} (run : Runs pub mac leadEntry s mem es t mt) : traceCost es ≤ 7+x.stagedCharge k := by
  have bound := leadTicks_le x k v hv
  by_cases h : mem (pub 0).val = 0
  · obtain ⟨L,frameFit,pack,advice,source⟩ := zero h
    obtain ⟨_,_,_,cost,_⟩ := lead_zero_ticks pub mac s mem base start dense src c bits L frameFit pack advice source h run
    rw [cost,hu,hw]
    exact (le_max_right ..).trans bound
  · rw [(lead_other_ticks h run).1]
    exact (le_max_left ..).trans bound

/-- Actual rectangular word work and the final reader fit one polynomial of
the stage certificate. The public pin and count input widths cover every
local coordinate when the transmitted subtotal has at least one bit. -/
theorem readerRectangle_le (x : ReaderSizes) (k R : ℕ) (tally : 1 ≤ x.tally) :
    512*(R+1)*(x.h+x.labels+1)*(x.word+1) + (7+x.stagedCharge k) ≤
      1024*(R+1)*(x.stagedCharge k+1)^2 := by
  let C := x.stagedCharge k
  have dim0 : x.h+x.labels ≤ (x.h+x.labels)*x.tally := Nat.le_mul_of_pos_right _ tally
  have dim : x.h+x.labels ≤ C := by dsimp only [C,ReaderSizes.stagedCharge,ReaderSizes.publicBits]; omega
  have word : x.word ≤ C := by
    have sq := Nat.le_self_pow (by decide : 2 ≠ 0) (x.publicBits+x.guessBits+k+x.word+1)
    dsimp only [C,ReaderSizes.stagedCharge]
    omega
  have rect : 512*(R+1)*(x.h+x.labels+1)*(x.word+1) ≤ 512*(R+1)*(C+1)^2 := by
    rw [pow_two,← Nat.mul_assoc]
    gcongr
  change _ + (7+C) ≤ 1024*(R+1)*(C+1)^2
  calc
    _ ≤ 512*(R+1)*(C+1)^2+(7+C) := Nat.add_le_add_right rect _
    _ ≤ _ := by ring_nf; omega

/-- The geometric stretch absorbs all dense native tally work and the
lead-team entry call uniformly over the later chosen chart and layout. -/
theorem eventually_readerRectangle {σ ρ : ℝ} (positive : 0 < σ) (gap : σ<ρ)
    (ceiling : ℕ → ℕ) (poly : VPVNP.PolynomiallyBounded ceiling) (A C E J : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (x : ReaderSizes) (k R : ℕ), let M := Diagonal.adviceScale σ ρ n
      R ≤ E*(M+1)^J → x.stagedCharge k ≤ A*(ceiling M+1)^C → 1 ≤ x.tally →
      512*(R+1)*(x.h+x.labels+1)*(x.word+1)+(7+x.stagedCharge k) < Diagonal.stretch ρ n := by
  let R (M : ℕ) := E*(M+1)^J
  let K (M : ℕ) := A*(ceiling M+1)^C
  let bound (M : ℕ) := 1024*(R M+1)*(K M+1)^2
  have r : VPVNP.PolynomiallyBounded R := (VPVNP.PolynomiallyBounded.const E).mul
    ((VPVNP.PolynomiallyBounded.id.add (.const 1)).pow J)
  have c : VPVNP.PolynomiallyBounded K := (VPVNP.PolynomiallyBounded.const A).mul ((poly.add (.const 1)).pow C)
  have b : VPVNP.PolynomiallyBounded bound := ((VPVNP.PolynomiallyBounded.const 1024).mul
    (r.add (.const 1))).mul ((c.add (.const 1)).pow 2)
  filter_upwards [Diagonal.polynomial_at_adviceScale_lt_batch positive gap b] with n room
  intro x k teams M teamSize entry tally
  apply (readerRectangle_le x k teams tally).trans_lt
  apply lt_of_le_of_lt _ room
  change _ ≤ 1024*(R M+1)*(K M+1)^2
  gcongr

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockTotal
section
/-! # Combined rounded team clock for the signed evaluator

The sparse public preparations are charged by the original tile rectangle
and the physical geometry output. The local preparations use the emitted
descriptors and each team's true incidence and power slots. The dense
residue work uses the chart's separate batch allowance.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open BorderVNP.Cube TeamScales Filter VPVNP CellPacketGeometry

/-- Exact ordinary allowances for private placement, demand generation,
six-word bottom bundle publication and the two owned task directory scans. -/
def directoryWork (R V entries cells bundles : ℕ) :=
  PrivatePlacement.setup.slots+entries*15+1+
    (Packing.Directory.ISA.setup.slots+(Packing.Directory.ISA.candidate.slots+19)*(8*(R*V))+8)+
    (Packing.BundleDirectory.setup.slots+16*cells+30*bundles+1)+
    (CellControlRows.setup.slots+cells*(CellControlRows.body.slots+1)+1+CellControlRows.finish.slots+
      (TypedTaskBuilder.setup.slots+cells*(TypedTaskBuilder.body.slots+1)+2))

/-- Only the reserved site/team rectangle and the actual geometry outputs
are scanned, including empty cells. -/
theorem directoryWork_le {R V entries cells bundles output : ℕ} (privateRows : entries ≤ R*V)
    (cellFit : cells ≤ output) (bundleFit : bundles ≤ output) :
    directoryWork R V entries cells bundles ≤ 1024*(R*V+output+1) := by
  have task := DiagonalTallyCellReports.header_task_charge cells
  unfold directoryWork
  change 37+entries*15+1+(67+(69+19)*(8*(R*V))+8)+(32+16*cells+30*bundles+1)+_ ≤ _
  omega

/-- The typed source rectangle and the bottom-bundle outputs are subarrays
of the true joint geometry emission. These charges come directly from its
stripe-read loop, regardless of the later contents of the words. -/
theorem geometrySubarrays_le {p d k u o b w : ℕ} (hw : 1 ≤ w) (hb : 1 ≤ b)
    (cells : Total p d ≤ o) :
    (w+1)*(2^p+2^d) ≤ GeometryAdviceRate.ticks k u o b w ∧ o ≤ GeometryAdviceRate.ticks k u o b w := by
  let words := GeometryAdviceRate.packetWords k u o b
  have out : o ≤ words := (Nat.le_mul_of_pos_right o hb).trans (by dsimp [words,GeometryAdviceRate.packetWords]; omega)
  have stripe : words*w ≤ GeometryAdviceRate.ticks k u o b w := by
    unfold GeometryAdviceRate.ticks
    change words*w ≤ GeometryAdvice.beginStripe.slots+words*w*(GeometryAdvice.copyStripeBit.slots+1)+1+_+_
    have factor : words*w ≤ words*w*(GeometryAdvice.copyStripeBit.slots+1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have rect : 2*(2^p+2^d) ≤ o := by
    have shape : Total p d=2*(2^p+2^d) := by dsimp [Total]; ring
    rwa [←shape]
  have rw := Nat.mul_le_mul_right w (rect.trans out)
  have rpos := Nat.le_mul_of_pos_right (2^p+2^d) hw
  have left : (w+1)*(2^p+2^d) ≤ 2*(2^p+2^d)*w := by nlinarith only [rpos]
  exact ⟨left.trans (rw.trans stripe),out.trans ((Nat.le_mul_of_pos_right _ hw).trans stripe)⟩

/-- A returning evaluation is charged by the real core, public group
allowances, source and task directories, team-local cube work, true sparse
cell preparations, and aligned subtotal/reader work. The fixed code size
covers the four literal cube tables. -/
def completeAllowance (core geometry fixed R V entries cells bundles desc decl cables
    cubeUnits formatCoefficient vertexCoefficient w publicWords powerSlots exterior dense : ℕ) :=
  core + geometry + fixed + directoryWork R V entries cells bundles + desc+decl + 32*desc +
    (82*cables+formatCoefficient*cubeUnits) +
    (5000*((w+1)*publicWords)+700000000*((w+1)*exterior)+500*powerSlots) +
    (64*(publicWords+powerSlots+vertexCoefficient*cubeUnits)+dense)

/-- Passing from the two measured work scales to the rounded native clock
also works for arbitrary interleavings of public and local instructions. -/
theorem eventually_mixedClock (a D : ℕ) (ha : 1 ≤ a) {α ξ : ℝ} (hα : 0 ≤ α)
    (small : α*a < 1/10^6) (hξ : 0 < ξ) (hξ' : ξ<1/25) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → ∀ᶠ n : ℕ in atTop, ∀ r R N core total : ℕ,
      1 ≤ r → 1 ≤ R → (r:ℝ) ≤ 2^((n:ℝ)^ω) → (R:ℝ) ≤ (n:ℝ)^(2*α) →
      core ≤ 2048*(exterior ξ r n+(R+1)^3+N+r+1) → (N:ℝ) ≤ A*publicWork a α r n R →
      (total:ℝ) ≤ core+B*(publicWork a α r n R+localWork a D α ξ r n R) → total ≤ ticks ξ r n := by
  obtain ⟨ω,positive,h⟩ := eventually_eval_clock a D ha hα small hξ hξ'
  refine ⟨ω,positive,?_⟩
  intro A B hA hB
  filter_upwards [h A (B+1) hA (by linarith),eventually_ge_atTop 1] with n bound hn
  intro r R N core total hr hR batch teams cCap rowCap cost
  let P := publicWork a α r n R
  let L := localWork a D α ξ r n R
  have rp : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have nz : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have base : 1 ≤ (r:ℝ)*(n:ℝ)^(19/20:ℝ) := one_le_mul_of_one_le_of_one_le rp (Real.one_le_rpow nz (by norm_num))
  have pp : 1 ≤ P := by dsimp [P,publicWork]; linarith [show 0 ≤ ((Routing.labelCount a α n:ℝ)+R)^10 by positivity]
  have Rpos : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  have table : 1 ≤ ((Routing.labelCount a α n:ℝ)+R)^10 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) (Routing.labelCount a α n)])
  have lp : 1 ≤ L := by
    apply one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α:=ℝ) (exterior ξ r n)])
      (one_le_pow₀ (by exact_mod_cast (GeometryAdviceRate.indexWidths hr hn).1))
  have ceil (x : ℝ) (hx : 1 ≤ x) : (⌈B*x⌉₊:ℝ) ≤ (B+1)*x := by
    have h0 := Nat.ceil_lt_add_one (mul_nonneg hB (zero_le_one.trans hx))
    linarith
  have c := bound r R N core ⌈B*P⌉₊ ⌈B*L⌉₊ hr hR batch teams cCap rowCap (ceil P pp) (ceil L lp)
  apply le_trans _ c
  have u := Nat.le_ceil (B*P)
  have v := Nat.le_ceil (B*L)
  change (total:ℝ) ≤ core+B*(P+L) at cost
  exact_mod_cast (show (total:ℝ) ≤ (core:ℝ)+(⌈B*P⌉₊:ℝ)+(⌈B*L⌉₊:ℝ) by linarith only [cost,u,v])

/-- Native allowances summed above fit the physical tick limit. The bound
on the geometry input counts concerns its gate/bit size; the time for the
physical interpreter is derived here. The dense count is bounded by
`eventually_readerRectangle` on the stretched §11 chart. -/
theorem eventually_completeAllowance (a D e bits B C fixed F H : ℕ) (ha : 1 ≤ a) (hD : 1 ≤ D)
    {α ξ τ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ) (small : α*a < 1/10^6) (alphaCap : α ≤ 1/1000)
    (hξ : 0 < ξ) (hξ' : ξ < 1/25) (G K : ℕ) (hG : 1 ≤ G) (hK : 1 ≤ K)
    (growth : τ*Real.logb 2 G ≤ α/10) (fan : τ*Real.logb 2 K ≤ α) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop,
      ∀ (r R V z w g k u o b p d entries cells bundles core dense powers : ℕ)
        (l : LabelIndex.Layout) (mem : ℕ → ℕ) (groups : GroupWeights.Layout) (t : TeamNative.Layout) (header : HeaderDecode.Layout),
      let M := max (G^epochs τ n) (teams α τ K n)
      let Z := Routing.labelCount a α n
      let X := exterior ξ r n
      1 ≤ r → 1 ≤ R → (r:ℝ) ≤ 2^((n:ℝ)^ω) → (R:ℝ) ≤ (n:ℝ)^(2*α) → R ≤ M →
      (V:ℝ) ≤ C*r*(n:ℝ)^(9/10:ℝ) → 1+l.cells+l.cableCount+l.deliveryCount ≤ B*(V+1)*(M+1) →
      l.labels=Z → l.labels=z+1 → groups.cells=l.cells → t.groups=groups.groups →
      t.r+1 ≤ groups.groups → groups.groups ≤ l.labels → header.d=groups.groups → header.a=a →
      header.cw ≤ w → header.rw ≤ w → 1 ≤ w → w ≤ logWidth r n^D →
      1 ≤ b → k ≤ 4*g → ((g+u+o*b:ℕ):ℝ) ≤ A*r*(n:ℝ)^(93/100:ℝ)*(logWidth r n:ℝ)^e →
      Total p d ≤ o → entries ≤ R*V → cells ≤ o → bundles ≤ o → powers ≤ r*logWidth r n → dense ≤ r →
      core ≤ 2048*(X+(R+1)^3+(l.deliveryCount+groups.groups.choose 2)+r+1) →
      completeAllowance core (GeometryAdviceRate.ticks k u o b w) fixed R V entries cells bundles
        (descriptorTicks l mem z a groups t) (declarationTicks header (a-1) bits) l.cableCount
        (Z^2+X+1) F H w (2^p+2^d) powers X dense ≤ ticks ξ r n := by
  obtain ⟨ω,hω,clock⟩ := eventually_mixedClock a D ha hα.le small hξ hξ'
  obtain ⟨δ,hδ,geo⟩ := GeometryAdviceRate.eventually_fits e D (α:=α) (by linarith)
  refine ⟨min ω δ,lt_min hω hδ,?_⟩
  intro A hA
  let C₀ : ℝ := 2000000000+fixed+512*(a+bits+1)+2*(F+64*H)
  have pos : 0 ≤ C₀ := by dsimp [C₀]; positivity
  filter_upwards [clock 2 C₀ (by norm_num) pos,geo A 1 hA zero_le_one UniversalMachine.emptyProgram 0 0,
    eventually_scheduleTicks (ξ:=ξ) hα a bits B C D small,MeanChoice.eventually_scanEnvelope hα a small 1 C,
    eventually_ge_atTop 1] with n rounded geometry schedule rectangle hn
  intro r R V z w g k u o b p d entries cells bundles core dense powers l mem groups t header M Z X hr hR batch teamGrowth RM
    Vcap rows ZZ hz gc tg rg gz gd ga cw rw hw word bw gates graph output privateRows cellFit bundleFit source entry coreCap
  have npos : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have rpos : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have Rpos : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  have smaller (v : ℝ) (ok : min ω δ ≤ v) : (r:ℝ) ≤ 2^((n:ℝ)^v) :=
    batch.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Real.rpow_le_rpow_of_exponent_le npos ok))
  let P := publicWork a α r n R
  let L := localWork a D α ξ r n R
  let geoT := GeometryAdviceRate.ticks k u o b w
  let desc := descriptorTicks l mem z a groups t
  let decl := declarationTicks header (a-1) bits
  let U := Z^2+X+1
  let Q := logWidth r n^D
  have MCap := LabelIndex.multiplicity_le hn hτ alphaCap hG hK growth fan
  obtain ⟨cd,ch⟩ := schedule r R V M z w l mem groups t header hr hR Vcap MCap rows ZZ hz gc tg rg gz gd ga cw rw word
  change (desc:ℝ) ≤ P at cd
  change (decl:ℝ) ≤ ((512*(a+bits+1):ℕ):ℝ)*L at ch
  have scalar : (w:ℝ) ≤ 1*(logWidth r n:ℝ)^D := by simpa using (Nat.cast_le (α:=ℝ)).mpr word
  have geot := (geometry r g k u o b w hr (smaller δ (min_le_right ..)) bw gates graph scalar).1
  have geomN : geoT ≤ r*width n (95/100:ℝ) := (Nat.le_add_right ..).trans geot
  have rp : (r:ℝ) ≤ r*(n:ℝ)^(19/20:ℝ) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.one_le_rpow npos (by norm_num : 0≤(19/20:ℝ))) (zero_le_one.trans rpos)
  have pubBase : (r:ℝ)*(n:ℝ)^(19/20:ℝ) ≤ P := by dsimp [P,publicWork]; linarith [show 0 ≤ ((Routing.labelCount a α n:ℝ)+R)^10 by positivity]
  have oneP := rpos.trans (rp.trans pubBase)
  have geomP : (geoT:ℝ) ≤ P := by
    have floor : (width n (95/100:ℝ):ℝ) ≤ (n:ℝ)^(19/20:ℝ) := by
      rw [show (95/100:ℝ)=19/20 by norm_num]; exact Nat.floor_le (by positivity)
    have gN := (Nat.cast_le (α:=ℝ)).mpr geomN
    rw [Nat.cast_mul] at gN
    exact gN.trans ((mul_le_mul_of_nonneg_left floor (Nat.cast_nonneg _)).trans pubBase)
  obtain ⟨geomSlots,out⟩ := geometrySubarrays_le (k:=k) (u:=u) hw bw output
  have slotsP : (((w+1)*(2^p+2^d):ℕ):ℝ) ≤ P := ((Nat.cast_le (α:=ℝ)).mpr geomSlots).trans geomP
  have outP := ((Nat.cast_le (α:=ℝ)).mpr out).trans geomP
  have rv : (R*V:ℕ) ≤ MeanChoice.scanEnvelope 1 V M (Routing.labelCount a α n) := by
    have fit := Nat.mul_le_mul (RM.trans (Nat.le_succ _)) (Nat.le_succ V)
    have pos₁ : 1 ≤ (Routing.labelCount a α n+1)^6 := pow_pos (Nat.zero_lt_succ _) _
    simp only [MeanChoice.scanEnvelope,one_mul]
    rw [Nat.mul_comm (V+1)]
    exact fit.trans (Nat.le_mul_of_pos_right _ pos₁)
  have prodP : ((R*V:ℕ):ℝ) ≤ P := ((Nat.cast_le (α:=ℝ)).mpr rv).trans ((rectangle r V M hr Vcap MCap).le.trans (by
    norm_num1; exact pubBase))
  have dirs := (Nat.cast_le (α:=ℝ)).mpr (directoryWork_le privateRows cellFit bundleFit)
  have cables := (Nat.cast_le (α:=ℝ)).mpr (cableSweep_le l mem z a groups t)
  have Ucap : (U:ℝ) ≤ 2*L := by simpa [U,Z,X,L] using cubeUnits_le_localWork (a:=a) (D:=D) (α:=α) (ξ:=ξ) hn hr hR
  have wp : 1 ≤ Q := Nat.one_le_pow _ _ (GeometryAdviceRate.indexWidths hr hn).1
  have widthBound : w+1 ≤ 2*Q := by change w≤Q at word; omega
  have xL : ((X*Q:ℕ):ℝ) ≤ L := by
    dsimp [Q,L,localWork,X]
    push_cast
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  have rX : r ≤ X := Nat.le_mul_of_pos_right r (Nat.le_floor (by simpa using Real.one_le_rpow npos (show 0≤1-ξ by linarith)))
  have powerL : (powers:ℝ) ≤ L := by
    have logQ := Nat.pow_le_pow_right (GeometryAdviceRate.indexWidths hr hn).1 hD
    rw [pow_one] at logQ
    exact ((Nat.cast_le (α:=ℝ)).mpr (source.trans (Nat.mul_le_mul rX logQ))).trans xL
  have wordX : (((w+1)*X:ℕ):ℝ) ≤ 2*L := by
    have bound : (w+1)*X ≤ 2*(X*Q) := by
      simpa [Nat.mul_assoc,Nat.mul_comm X Q] using Nat.mul_le_mul_right X widthBound
    calc
      _ ≤ 2*((X*Q:ℕ):ℝ) := by exact_mod_cast bound
      _ ≤ _ := mul_le_mul_of_nonneg_left xL (by norm_num)
  have denseP := ((Nat.cast_le (α:=ℝ)).mpr entry).trans (rp.trans pubBase)
  have pp := (Nat.cast_le (α:=ℝ)).mpr (Nat.le_mul_of_pos_left (2^p+2^d) (Nat.zero_lt_succ w))
  have pcap := pp.trans slotsP
  have hfix : (fixed:ℝ) ≤ fixed*P := by simpa using mul_le_mul_of_nonneg_left oneP (Nat.cast_nonneg fixed)
  have ncap : ((l.deliveryCount+groups.groups.choose 2:ℕ):ℝ) ≤ 2*P := by
    have data : l.deliveryCount ≤ desc := by dsimp [desc,descriptorTicks]; change _ ≤ _+(41+l.deliveryCount*43+5)+_; omega
    have sq : groups.groups.choose 2 ≤ l.labels^2 := by
      rw [Nat.choose_two_right,pow_two]
      exact (Nat.div_le_self ..).trans (Nat.mul_le_mul gz ((Nat.sub_le ..).trans gz))
    have sqP : (l.labels:ℝ)^2 ≤ P := by
      have zR : (l.labels:ℝ) ≤ (Z:ℝ)+R := by rw [ZZ]; exact le_add_of_nonneg_right (Nat.cast_nonneg _)
      have top := (pow_le_pow_left₀ (Nat.cast_nonneg _) zR 2).trans (pow_le_pow_right₀
        (show 1≤(Z:ℝ)+R by linarith [Nat.cast_nonneg (α:=ℝ) Z]) (by decide : 2≤10))
      exact top.trans (by dsimp [P,publicWork,Z]; linarith [show 0 ≤ (r:ℝ)*(n:ℝ)^(19/20:ℝ) by positivity])
    have d' := ((Nat.cast_le (α:=ℝ)).mpr data).trans cd
    have s' := (Nat.cast_le (α:=ℝ)).mpr sq
    push_cast at s' ⊢
    linarith
  apply rounded r R _ core _ hr hR (smaller ω (min_le_left ..)) teamGrowth coreCap ncap
  change (completeAllowance core geoT fixed R V entries cells bundles desc decl l.cableCount U F H w (2^p+2^d) powers X dense:ℝ) ≤
    core+C₀*(P+L)
  unfold completeAllowance
  have lx : 0 ≤ L := by dsimp [L,localWork]; positivity
  have px : 0 ≤ P := zero_le_one.trans oneP
  have scaled f := mul_le_mul_of_nonneg_left Ucap (Nat.cast_nonneg f)
  have addP : 0 ≤ ((F:ℝ)+64*H+512*(a+bits+1))*P := by positivity
  have addL : 0 ≤ (fixed:ℝ)*L := by positivity
  have fU := scaled F
  have hU := scaled H
  dsimp only [C₀]
  push_cast at dirs cables wordX slotsP ch prodP pcap ⊢
  nlinarith only [dirs,cables,wordX,slotsP,ch,prodP,pcap,outP,cd,geomP,denseP,powerL,fU,hU,hfix,oneP,px,lx,addP,addL,
    show 0 ≤ ((F:ℝ)+64*H)*P by positivity]

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockPhases
section
/-! # Quantitative phase boundaries of the signed team execution

The private call budget is paired with the argument directory producing
those calls. The packet lookup following the calls has a separate bound
from the owned-group scan that generated its vertex count. This separation
works also when the individual maxima occur on different signed paths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

/-- Length-only charges at the five boundaries of the signed evaluation
branch. The core covers the physical startup, branch, pins and routed data. -/
structure PhaseCharges where
  /-- Startup, pins, branch and route work combined. -/
  core : ℕ
  /-- Public geometry, demand directories and the grouping schedule. -/
  before : ℕ
  /-- Owned cube work, cell arguments, and the private call probes. -/
  argumentsCalls : ℕ
  /-- Post-call packet IDs and aligned tally work. -/
  finish : ℕ
  /-- Staged final matrix entry, including the lead-team test. -/
  reader : ℕ

/-- The initial placement and populated demand directory before routing. -/
def beforeDirectory (R V entries : ℕ) := PrivatePlacement.setup.slots+entries*15+1+
  (Packing.Directory.ISA.setup.slots+(Packing.Directory.ISA.candidate.slots+19)*(8*(R*V))+8)

/-- The six-word bundle, cell-control and typed-task directories after routing. -/
def argumentDirectory (cells bundles : ℕ) := Packing.BundleDirectory.setup.slots+16*cells+30*bundles+1+
  (CellControlRows.setup.slots+cells*(CellControlRows.body.slots+1)+1+CellControlRows.finish.slots+
    (TypedTaskBuilder.setup.slots+cells*(TypedTaskBuilder.body.slots+1)+2))

/-- The measured outer work of cell reports, supplemental placement, typed
packet staging and all private argument probes. -/
def cellWork (w publicWords powerSlots exterior : ℕ) :=
  5000*((w+1)*publicWords)+700000000*((w+1)*exterior)+500*powerSlots

/-- Split the finite allowances at the semantic cut points. Each of the
two independent cube windows can use its full fixed-format coefficient. -/
def phaseCharges (core geometry fixed R V entries cells bundles desc decl cables cubeUnits
    F H w publicWords powerSlots exterior rectangle reader : ℕ) : PhaseCharges :=
  ⟨core,geometry+beforeDirectory R V entries+desc+decl,
    fixed+argumentDirectory cells bundles+32*desc+(82*cables+F*cubeUnits)+cellWork w publicWords powerSlots exterior,
    F*cubeUnits+64*(publicWords+powerSlots+H*cubeUnits)+rectangle,reader⟩

/-- All windows fit the computed total bound, independently of which genuine
signed path attains each individual window. The factor two accounts for
charging both the pre-call cube loops and the later ID-emission window. -/
theorem sum_le_completeAllowance (core geometry fixed R V entries cells bundles desc decl cables cubeUnits
    F H w publicWords powerSlots exterior rectangle reader : ℕ) :
    let c := phaseCharges core geometry fixed R V entries cells bundles desc decl cables cubeUnits F H w
      publicWords powerSlots exterior rectangle reader
    c.core+c.before+c.argumentsCalls+c.finish+c.reader ≤
      completeAllowance core geometry fixed R V entries cells bundles desc decl cables cubeUnits (2*F) H w
        publicWords powerSlots exterior (rectangle+reader) := by
  dsimp [phaseCharges,completeAllowance,beforeDirectory,argumentDirectory,directoryWork,cellWork]
  exact le_of_eq (by ring)

/-- Once the group traversal has produced its real vertex count, the separate
ID and suffix budget fits the fixed-format local window regardless of the
number of public cable rows. -/
theorem packetID_window (n b h K s width vertices units : ℕ) (nonempty : 1 ≤ units)
    (visited : vertices ≤ BorderVNP.Cube.TeamRowClock.physicalCoefficient n b h K s * units) :
    packetIDTicks vertices width ≤ cubeCoefficient n b h K s width*units := by
  rw [packetIDTicks_eq]
  unfold cubeCoefficient
  have cost := Nat.mul_le_mul_left (43+33*width) visited
  have one := Nat.mul_le_mul_left 109 nonempty
  rw [mul_one] at one
  calc
    _ ≤ 109*units+(43+33*width)*(BorderVNP.Cube.TeamRowClock.physicalCoefficient n b h K s*units) :=
      Nat.add_le_add one cost
    _ ≤ _ := by ring_nf; omega

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end
end
end

-- CLEAN MODULE OAI.Compact.P104
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.CubePhysicalAlignedTally
section


/-! # The length-aligned native subtotal program serializes the physical path's monomial data

The native common prefix is expressed using current physical owners. After each local
row is checked, its column totals supply the original mathematical parameter powers and
gadget multiplicities at the exact little-endian addresses used by the residue reader.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open VPVNP.BurstRAM Crossing Diagonal Diagonal.CellEntries DiagonalTallyRAM
open DiagonalTallyMaterialize RoutingISA
open DiagonalResidueRAM (word)
open scoped BigOperators Classical

variable {n d blocks b h K s D B T H U w : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable {N : Network D P bits} {cell : N.Site → Cell}
variable (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (tags : N.Tables (Entry (Fin H) (Fin U)))
    (x : Ports bits) (pos : Packet n d blocks → TableEntry n b h K s → Fin U)
    (words : PowerWords (Fin T) (Fin H) (Fin U) B N tags)
    (label : Cell → Label (n+1) d) (team : Fin d → Fin T)
    (a : Path N cell n d blocks b h K s) (t : Fin T)
    (o : Orders tags words label team a t) (uses : PowerSlot (Fin T) (Fin H) B → UseRead)
    (cells : ∀ c : Cell, CellRead {v : N.Site // cell v = c} U)
    (packets : Packet n d blocks × Vertex (n+1) → PacketRead)

/-- Actual aligned RAM execution from the operand directory and physical broadcast. The low-to-high
word bits at the end are the totals of the physical path tally for this same assignment.
This remains valid when the selected gadget scalar is zero in the ambient field. -/
theorem aligned_path_tallies (arena : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (state : Bank w) (mem : Memory w) (ptr : ℕ) (hT : arena.teams = T) (dim : arena.dim = H+U)
    (own : arena.team = t.val)
    (useBit : ∀ i, (uses i).bit = words.localUse (pathEdges slot a) (fun _ p => x p.val) i.1 i.2.1 i.2.2)
    (siteID : ∀ c (v : {v : N.Site // cell v = c}) g,
      (((cells c).observed v).filterMap Prod.snd).count g.val =
        (counters (tags v.val (pathEdges slot a v.val) (fun p => x p.val))).2 g) :
    ∀ os : List Operand, (os.map Operand.pair).Perm
      ((operands tags pos words label team a t o uses cells packets).map Operand.pair) →
    let rows := fun (i : Fin arena.teams) (j : Fin arena.dim) =>
      physicalRow slot tags x pos words label team a (Fin.cast hT i) (Fin.cast dim j)
    arena.alignedSeed pub mem ptr → arena.Fits w (pub 0).val → (pub 0).val+101 < 2^w →
    supplied mem arena.fresh ptr os →
    (∀ q, operandReads ptr os q → outsidePointers (pub 0).val q ∧ q ≠ (pub 0).val+34) →
    (∀ q, arena.raw≤q → q<arena.raw+(arena.teams*arena.dim)*arena.width → outsidePointers (pub 0).val q ∧ q ≠ (pub 0).val+34) →
    arena.count = o.nUse + o.nCell*U + o.nVertex →
    DiagonalTallyBits.WordsAt mem arena.raw (OAI.Computability.BorderVNP.DiagonalTallyRAM.broadcast arena.width rows) →
    (∀ i c, rows i c < 2^arena.width) → (∀ c, ∑ i, rows i c < 2^w) →
    ∃ es z mz, Runs pub mac alignedAllocateAndEvaluate state mem es z mz ∧
      traceCost es ≤ alignTallies.slots+allocateTallies.slots + arena.work w os ∧
      (∀ e ∈ es, e.choices = [] ∧ e.sign = .plus ∧ e.action.extra = 0) ∧
      ∀ c : Fin (H+U), ∀ j<w, mz ((arena.bitFrame w).dst+(c.val*w+j)) =
        word w (((∑ i : Fin T, tallyRow (pathTally slot tags x pos words label team a) i c).testBit j).toNat) := by
  intro os perm rows seed fit dir ops sep raw count bits rowFit sumFit
  have localCounts (c : Fin arena.dim) : arena.localRow os c.val = rows ⟨arena.team,fit.team⟩ c := by
    have castTeam : Fin.cast hT ⟨arena.team,fit.team⟩ = t := Fin.ext own
    unfold rows
    rw [castTeam]
    exact (increment_pair_perm perm arena.frame.localBase c.val).trans
      (increment_eq_row slot tags x pos words label team a t o uses cells packets arena.frame.localBase
        (Fin.cast dim c) useBit siteID)
  obtain ⟨es,z,mz,run,cost,good,result⟩ := alignedAllocateAndEvaluate_natural_runs arena pub mac state mem os ptr rows
    seed fit dir ops sep raw ((by simpa only [List.length_map] using perm.length_eq : os.length =
      (operands tags pos words label team a t o uses cells packets).length).trans
      ((operands_length tags pos words label team a t o uses cells packets).trans count.symm))
    (fun op hm => by
      obtain ⟨other,ho,eq⟩ := List.mem_map.mp (perm.mem_iff.mp (List.mem_map.mpr ⟨op,hm,rfl⟩))
      rw [←eq,dim]
      exact operands_coordinates tags pos words label team a t o uses cells packets other ho)
    bits localCounts rowFit sumFit
  refine ⟨es,z,mz,run,cost,good,fun c j hj => ?_⟩
  have value := result (Fin.cast dim.symm c) j hj
  have eq : (∑ i, rows i (Fin.cast dim.symm c)) =
      ∑ i : Fin T, tallyRow (pathTally slot tags x pos words label team a) i c := by
    change (∑ i, physicalRow slot tags x pos words label team a ((finCongr hT) i) (Fin.cast dim (Fin.cast dim.symm c))) = _
    rw [Fin.cast_cast,Fin.cast_eq_self,(finCongr hT).sum_comp (fun i => physicalRow slot tags x pos words label team a i c),
      sum_physicalRow]
  exact value.trans (congrArg (fun z : ℕ => word w (z.testBit j).toNat) eq)

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.W0016
section


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedTaskArena
section
/-! # Length-only scalar choices for the owned cells and the residue-entry query

The three-word call directory, compact seven-word tasks, scratch and burst
windows lie above all original routed inputs. The materialized cell and cube
reports lie above those windows. The Fourier query uses the one length-only
address reached by the aligned tally computation on every accepted history.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally DiagonalTallyAllocation

/-- Remaining public geometry, finite report and compiled task dimensions. -/
structure Parameters where
  /-- Length-only upper bounds on report sites, bits, vertices and supplemental words. -/
  report : Bounds
  /-- Absolute sorted primary descriptor word base, reconstructed from the geometry. -/
  sorted : ℕ
  /-- Width of the primary descriptor sort. -/
  padded : ℕ
  /-- First stop marker of the primary descriptor sort. -/
  stops : ℕ
  /-- Absolute result bank of the marked bundle sort. -/
  bundlePayload : ℕ
  /-- Absolute inverse-rank bank of the marked bundle sort. -/
  bundleInverse : ℕ
  /-- Reserved use and count bits between supplied data and opaque originals. -/
  privateGap : ℕ
  /-- Scratch words reserved for each potential cell. -/
  scratchStride : ℕ
  /-- Burst words reserved for each potential cell. -/
  burstStride : ℕ
  /-- Width of each original-site scalar field. -/
  siteWidth : ℕ
  /-- Length-only upper bound on the opaque body of an original box. -/
  bodyCap : ℕ
  /-- Number of curve parameters preceding the gadget-count coordinates. -/
  parameters : ℕ

/-- The physical placement combines the cube, fixed signed table and sparse report bounds. -/
structure Layout where
  /-- Cube, shared routing and host-input allocation. -/
  cube : CubeArena.Layout
  /-- Position IDs in the fixed cube identity. -/
  id : TableEntry cube.n cube.b cube.h cube.K cube.s → ℕ
  /-- Report and geometry scalar dimensions. -/
  p : Parameters

/-- Reserve genuine cable and free-literal fragments, their stable bucket
and the compact external payloads below all typed windows. -/
noncomputable def Layout.fragments (l : Layout) : FragmentArena.Layout :=
  ⟨CubeConstants.arenaEnd l.cube.stop l.id,l.cube.cables,l.cube.maxRows,l.cube.cells,l.p.scratchStride⟩

/-- Before the owned-cell scan, allocate its true counters, supplemental outputs,
six- and four-word rows and original bundle ordinal tables. -/
noncomputable def Layout.before (l : Layout) : BeforeTasks :=
  ⟨l.fragments.limit,l.p.report⟩

/-- The sparse fragment and report ranges lie above all fixed cube operands. -/
theorem Layout.constants_le_before (l : Layout) : CubeConstants.arenaEnd l.cube.stop l.id ≤ l.before.start := by
  change l.fragments.start ≤ l.fragments.limit
  rw [l.fragments.footprint]
  omega

/-- Windows matching the native seven-word task producer. -/
noncomputable def Layout.tasks (l : Layout) (team frame offsets control : ℕ) : TypedTaskBuilder.Layout :=
  let empty : TypedTaskBuilder.Layout := {
    frame := frame, team := team, cells := l.cube.cells, cables := l.cube.cables,
    calls := 0, banks := l.cube.hostDirectory, offsets := offsets, tasks := 0, control := control,
    sorted := l.p.sorted, padded := l.p.padded, stops := l.p.stops, scratch := 0, bursts := 0,
    scratchStride := 0, burstStride := 0, tails := l.before.tailWidths }
  empty.windows l.before.limit l.p.scratchStride l.p.burstStride

/-- Runtime operand buffers start after every task scratch and burst interval. -/
noncomputable def Layout.after (l : Layout) : AfterTasks :=
  let t := l.tasks 0 0 0 0
  ⟨t.windowsEnd l.before.limit l.p.scratchStride l.p.burstStride,l.p.report⟩

/-- The exact 37 natural values emitted as constant geometry output columns. -/
noncomputable def Layout.controls (l : Layout) : ℕ → ℕ :=
  let t := l.tasks 0 0 0 0
  let core : ℕ → ℕ
    | 0 => l.p.sorted | 1 => l.p.padded | 2 => l.p.stops
    | 3 => t.scratch | 4 => t.bursts | 5 => t.scratchStride | 6 => t.burstStride
    | 8 => l.p.privateGap | 9 => l.cube.cellBank | 10 => l.cube.cellStride
    | 20 => l.p.bundlePayload | 21 => l.p.bundleInverse | _ => 0
  l.fragments.controls (l.after.controls l.p.siteWidth l.p.bodyCap (l.before.controls core))

/-- Coordinate dimension of the signed residue matrix query. -/
def Layout.dim (l : Layout) := l.p.parameters+l.p.report.gadgets

/-- This absolute source is encoded once in the supplied entry-reader circuit
and is valid for every realized operand count and cube selector choice. -/
noncomputable def Layout.tallyBits (l : Layout) :=
  l.after.localBase+l.dim+l.cube.teams*l.dim+l.dim+l.dim+1

/-- The source encoded in the literal packet equals the true native serializer’s
output, even though the realized number of report and cube records can vary. -/
theorem Layout.tallyBits_actual (l : Layout) {e : ℕ} (fit : e ≤ l.p.report.operands)
    (raw team width w : ℕ) :
    ((l.after.arenaFor e raw l.dim l.cube.teams team width).bitFrame w).dst=l.tallyBits :=
  (l.after.fixed_outputs fit raw l.dim l.cube.teams team width w).2.2.2

/-- Initial tally fields. The operand and vertex counts are subsequently set
by the native cell, cube and sparse suffix scans. -/
noncomputable def Layout.reportFields (l : Layout) (raw team subtotalWidth : ℕ) (old : ℕ → ℕ) : ℕ → ℕ :=
  let t := l.tasks 0 0 0 0
  let base : ℕ → ℕ
    | 33 => l.dim | 35 => 0 | 36 => raw | 38 => l.cube.teams | 39 => team | 40 => subtotalWidth
    | 46 => 0 | 89 => t.tasks | 90 => 0 | 95 => l.p.parameters | i => old i
  l.after.frameFields base

/-- True extended literal words for all lookup, receiving-cell, and tally
scalars, preserving the independently placed geometry and static cube header. -/
noncomputable def Layout.extension {w : ℕ} (l : Layout) (raw team subtotalWidth : ℕ)
    (old : Fin 81 → Word w) (j : Fin 81) : Word w :=
  let cube := l.cube.extension old
  let previous : ℕ → ℕ := fun k ↦ (cube ⟨min (k-31) 80,by omega⟩).val
  TeamTapeInputEmit.word w (l.reportFields raw team subtotalWidth previous (31+j.val))

/-- Ordinary operand entries 15 and 16 designate the true call and count
words while the existing contiguous routing-address operands are supplied
from the same cube arena. -/
noncomputable def Layout.bootOperand (l : Layout) (frame : ℕ) : ℕ → Option ℕ
  | 15 => some l.before.limit
  | 16 => some l.cube.cells
  | i => l.cube.bootOperand frame i

/-- Physical consumer directories agree on the bank, stride and supplemental
locations. These equalities also pin the two marked bundle-sort result bases. -/
theorem Layout.consumer_words (l : Layout) :
    l.controls 7=l.before.tailWidths ∧ l.controls 8=l.p.privateGap ∧
    l.controls 9=l.cube.cellBank ∧ l.controls 10=l.cube.cellStride ∧
    l.controls 17=l.before.six ∧ l.controls 18=l.before.ranges ∧ l.controls 19=l.before.bundleTable ∧
    l.controls 20=l.p.bundlePayload ∧ l.controls 21=l.p.bundleInverse ∧
    l.controls 25=l.after.packed ∧ l.controls 26=l.after.refs :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedReaderArena
section
/-! # Physical addresses of the row, column and tally operands of the chosen reader -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM DiagonalResidueRAM ResidueEntryInput TeamContraction.ProcessorSlots

/-- Place gate valuations immediately after all serialized tally digits. -/
noncomputable def Layout.valuation (l : Layout) (w : ℕ) := l.tallyBits+l.dim*w+1

/-- Start of the six header words, three words per gate, and the actual gather addresses. -/
noncomputable def Layout.entry (l : Layout) (w u v k : ℕ) := gateBase (l.valuation w) u v+k

/-- One-past high-water word of the entire signed computation. -/
noncomputable def Layout.endAddress (l : Layout) (w u v k : ℕ) :=
  l.entry w u v k+(6+3*k+u)

/-- The matrix circuit's advised addresses are the same real row and column
arrays as the raw pin preparation, and the fixed output of the aligned tally. -/
noncomputable def Layout.readerPlacement {w : ℕ} (l : Layout) (A : StartupArena) (u v k raw team subt : ℕ)
    (old : Fin 81 → Word w) : Diagonal.ReaderPlacement w :=
  Diagonal.ReaderPlacement.inArena A (l.valuation w) (l.entry w u v k) l.tallyBits
    (l.extension raw team subt old)

/-- All true gather addresses lie before the entry valuation bank, including
all full-width tally digits at their actual native stride. -/
theorem Layout.source_lt_valuation {J : Type*} [Fintype J] (l : Layout) {w pin row col : ℕ}
    (g : Fintype.card J=l.p.report.gadgets)
    (rows : row+(l.p.parameters+2)*pin ≤ l.tallyBits)
    (cols : col+(l.p.parameters+2)*pin ≤ l.tallyBits) (x : Board.Physical l.p.parameters pin w J) :
    sourceAddress row col l.tallyBits x < l.valuation w := by
  have bit (k : ℕ) (hk : k<l.dim) (j : Fin w) :
      l.tallyBits+k*w+j.val<l.valuation w := by
    have t := Nat.mul_le_mul_right w hk
    rw [Nat.succ_mul] at t
    have := j.isLt
    unfold valuation
    omega
  rcases x with ⟨side,j⟩ | ⟨i | t,j⟩
  · cases side <;> simp only [sourceAddress,ite_false,ite_true,Bool.false_eq_true,valuation] <;>
      have := j.isLt <;> omega
  · exact bit _ (by have := i.isLt; unfold dim; omega) j
  · apply bit
    have hi := (Fintype.equivFin J t).isLt
    unfold dim
    omega

/-- A single physical end bound and the actual delivered packet's lower
location give the complete native entry layout, including every source probe. -/
theorem Layout.reader_layout {J : Type*} [Fintype J] (l : Layout) {w pin row col dense v k : ℕ}
    (g : Fintype.card J=l.p.report.gadgets)
    (rows : row+(l.p.parameters+2)*pin ≤ l.tallyBits)
    (cols : col+(l.p.parameters+2)*pin ≤ l.tallyBits) :
    let u := Fintype.card (Board.Physical l.p.parameters pin w J)
    let src := fun i : Fin u ↦ sourceAddress row col l.tallyBits ((Fintype.equivFin _).symm i)
    dense+(6+3*k+u)*w ≤ l.tallyBits → l.endAddress w u v k < 2^w →
      DiagonalResidueRAM.Layout (l.valuation w) (l.entry w u v k) dense src v k w := by
  intro u src low high
  have vst : l.valuation w ≤ l.entry w u v k := by unfold entry gateBase; omega
  have cap : l.entry w u v k < 2^w := by unfold endAddress at high; omega
  have denseSt : dense+(6+3*k+u)*w ≤ l.entry w u v k := by
    apply low.trans
    exact (show l.tallyBits ≤ l.valuation w by unfold valuation; omega).trans vst
  have all (i : Fin u) : src i < l.valuation w := l.source_lt_valuation g rows cols _
  exact ⟨le_rfl,high,denseSt.trans_lt cap,.inl denseSt,fun i ↦ (all i).trans_le (vst.trans cap.le),
    fun i ↦ .inl (all i),fun i ↦ .inl ((all i).trans_le vst)⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedReaderSources
section
/-! # The residue-reader controls and both bit indices on physical startup paths -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM DiagonalResidueRAM TeamContraction TeamContraction.JointHeader
open TeamContraction.ProcessorSlots Pins

variable {w : ℕ}

private theorem word_of_value (x : Word w) {v : ℕ} (hx : x.val=v) : x=word w v := by
  subst v
  exact Fin.ext (by simp [word])

/-- The real booted packet and the actual ordinary entry pointer supply
exactly the four word operands consumed by the final reader. -/
theorem boot_controls {d : ℕ} {L : Pins.Layout} {F : ProcessorFields L}
    {f : BroadcastFrame} {A : AdviceLayout} {p : ReferencePacket w d} {pub : Arg → Word w}
    {hdr : List Bool} {st : Bank w} {m : Memory w} (loaded : BootHeaderState F f A p pub hdr st m)
    {start : ℕ} (operand : pub 20=word w start) :
    packFrame pub m A.dst start p.entry.length := by
  obtain ⟨hd,hc,hw⟩ := loaded.frame.extension
  exact ⟨word_of_value _ hd,(loaded.core 19).trans operand,word_of_value _ hc,word_of_value _ hw⟩

/-- Pointwise survival of the four scalar reads and all genuine packed bits
transports the actual staged circuit and its operands to the final memory. -/
theorem reader_packet_after {d : ℕ} {L : Pins.Layout} {F : ProcessorFields L} {f : BroadcastFrame}
    {A : AdviceLayout} {p : ReferencePacket w d} {pub : Arg → Word w} {hdr : List Bool} {st : Bank w}
    {boot out : Memory w} (loaded : BootHeaderState F f A p pub hdr st boot)
    {start : ℕ} (operand : pub 20=word w start)
    (fields : ∀ k ∈ ([19,28,29,30] : List ℕ), out ((pub 0).val+k) = boot ((pub 0).val+k))
    (bytes : ∀ j < p.entry.length*w, out (A.dst+j)=boot (A.dst+j)) :
    packFrame pub out A.dst start p.entry.length ∧
      DiagonalTallyBits.WordsAt out A.dst (p.entry.map wordBits) := by
  obtain ⟨hd,hs,hc,hw⟩ := boot_controls loaded operand
  refine ⟨⟨(fields 28 (by decide)).trans hd,(fields 19 (by decide)).trans hs,
    (fields 29 (by decide)).trans hc,(fields 30 (by decide)).trans hw⟩,?_⟩
  apply DiagonalTallyBits.words_congr boot out A.dst w (p.entry.map wordBits) loaded.entry
  · intro x hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
    exact length_wordBits v
  · intro j low high
    rw [List.length_map] at high
    have eq : A.dst+(j-A.dst)=j := by omega
    simpa only [eq] using bytes (j-A.dst) (by omega)

/-- Every physical return of the lead team's index preparation on its observed
guess tape contains both the guessed row and the independent live column. -/
theorem lead_pin_words {R r t d link inner n : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (pin guess : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (m : Memory w) (s : Bank w)
    (physical : (G.processorFields 0 pin ext ibase hbase starbase).ContainsInput m)
    (frame : Frame (G.pinLayout 0 ibase hbase starbase) (readings pub) (readings m))
    (hframe : readings pub 0+24 < 2^w) (hs : (G.pinLayout 0 ibase hbase starbase).stride < 2^w)
    (hc : r*(G.program.length+t)<2^w) (room : d≤r*(G.program.length+t))
    (fit : LoopFits w (G.pinLayout 0 ibase hbase starbase))
    (sep : Separated (G.pinLayout 0 ibase hbase starbase))
    (actual : Pins.Return pub mac s m) (guessed : actual.val.1.flatMap TeamRAM.Event.choices=List.ofFn guess) :
    (∀ j, actual.val.2.2 (ibase+j.val)=wordBit w (guess j)) ∧
      (∀ j, actual.val.2.2 (hbase+j.val)=wordBit w (pin j)) := by
  obtain ⟨es,z,mz,run,_,choices,sub,col⟩ := G.preparePinIndices 0 pin guess ext ibase hbase starbase
    pub mac m s physical frame hframe hs hc room fit sep
  let a : Pins.Return pub mac s m := ⟨⟨es,z,mz⟩,run⟩
  have same : actual=a := Pins.return_eq_of_stream (u:=[]) (v:=[]) (by
    change actual.val.1.flatMap TeamRAM.Event.choices++[] = es.flatMap TeamRAM.Event.choices++[]
    simpa only [List.append_nil,guessed,ite_true] using choices.symm)
  rw [same]
  refine ⟨fun j ↦ ?_,fun j ↦ col rfl j⟩
  simpa [a,liveBit,j.isLt,wordBit,TeamTapeInputEmit.word] using sub j.val (j.isLt.trans_le room)

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedFrame
section
/-! # Ordinary length-only operands of the complete signed evaluator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM TeamContraction.ProcessorSlots TeamContraction.JointHeader

/-- The preselected ordinary words for the seven-word demand and routing
directories, private calls, and physical residue-entry bank. All remaining
ordinary operands are initialized by the existing signed site-data encoder. -/
noncomputable def Layout.ordinary {w : ℕ} (l : Layout) (A : StartupArena)
    (cable plan u v k : ℕ) (old : Arg → Word w) (j : Arg) : Word w :=
  let own := l.bootOperand A.frame j.val
  let value := own.orElse fun _ => match j.val with
    | 7 => some cable | 8 => some l.cube.cables | 9 => some A.next | 10 => some 0
    | 11 => some plan | 12 => some l.cube.cells | 20 => some (l.entry w u v k) | _ => none
  value.elim (old j) (TeamTapeInputEmit.word w)

/-- The ordinary entry source in the actual packet-operand bank is its
length-only absolute address, and all three geometric and call pointers
agree with the genuine allocated output arrays. -/
theorem Layout.ordinary_receipts {w : ℕ} (l : Layout) (A : StartupArena) (B : PacketOperands)
    (cable plan u v k : ℕ) (old : Arg → Word w) :
    let pub := B.bank (l.ordinary A cable plan u v k old)
    pub 7 = TeamTapeInputEmit.word w cable ∧ pub 9=TeamTapeInputEmit.word w A.next ∧
      pub 13=TeamTapeInputEmit.word w l.cube.records ∧ pub 15=TeamTapeInputEmit.word w l.before.limit ∧
      pub 16=TeamTapeInputEmit.word w l.cube.cells ∧ pub 20=TeamTapeInputEmit.word w (l.entry w u v k) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The allocations installed by the two overlays agree on each extended
word outside the report-specific fields. -/
theorem Layout.report_other (l : Layout) (raw team subt : ℕ) (old : ℕ → ℕ) (i : ℕ)
    (other : i ∉ ([33,34,35,36,38,39,40,44,45,46,71,80,89,90,95] : List ℕ)) :
    l.reportFields raw team subt old i = old i := by
  simp only [reportFields,DiagonalTallyAllocation.AfterTasks.frameFields]
  split
  all_goals try exact (other (by decide)).elim
  split <;> first | exact (other (by decide)).elim | rfl

/-- A report-unclaimed word comes directly from the geometric cube overlay. -/
theorem Layout.extension_cube {w : ℕ} (l : Layout) (raw team subt : ℕ) (old : Fin 81 → Word w)
    (i : Fin 81) (report : 31+i.val ∉ ([33,34,35,36,38,39,40,44,45,46,71,80,89,90,95] : List ℕ)) :
    l.extension raw team subt old i = l.cube.extension old i := by
  let prev : ℕ → ℕ := fun k ↦ (l.cube.extension old ⟨min (k-31) 80,by omega⟩).val
  change TeamTapeInputEmit.word w (l.reportFields raw team subt prev (31+i.val)) = _
  rw [l.report_other raw team subt prev _ report]
  have idx : (⟨min (31+i.val-31) 80,by omega⟩ : Fin 81)=i := by
    apply Fin.ext
    have := i.isLt
    dsimp
    omega
  dsimp only [prev]
  rw [idx]
  exact Fin.ext (by simp [TeamTapeInputEmit.word])

/-- Physical words belonging to the geometry, header, or residue packet
survive both overlays. -/
theorem Layout.extension_other {w : ℕ} (l : Layout) (raw team subt : ℕ) (old : Fin 81 → Word w)
    (i : Fin 81) (cube : l.cube.operand (31+i.val)=none)
    (report : 31+i.val ∉ ([33,34,35,36,38,39,40,44,45,46,71,80,89,90,95] : List ℕ)) :
    l.extension raw team subt old i = old i :=
  (l.extension_cube raw team subt old i report).trans (l.cube.extension_other old i cube)

/-- Every genuine static cube operand surviving the report overlay has the
announced physical value on the installed 81-word startup. -/
theorem Layout.read_cube_operand {w : ℕ} (l : Layout) (raw team subt : ℕ) (old : Fin 81 → Word w)
    (m : ℕ → ℕ) (frame : ℕ)
    (resident : ∀ j : Fin 81,m (frame+31+j.val) = (l.extension raw team subt old j).val)
    {k x : ℕ} (bounds : 31 ≤ k ∧ k ≤ 111) (operand : l.cube.operand k=some x)
    (report : k ∉ ([33,34,35,36,38,39,40,44,45,46,71,80,89,90,95] : List ℕ)) (fit : x<2^w) :
    m (frame+k)=x := by
  let i : Fin 81 := ⟨k-31,by omega⟩
  have eq : 31+i.val=k := by dsimp [i]; omega
  have hr := resident i
  rw [Nat.add_assoc,eq,l.extension_cube raw team subt old i (eq ▸ report)] at hr
  simpa [CubeArena.Layout.extension,eq,operand,TeamTapeInputEmit.word,Nat.mod_eq_of_lt fit] using hr

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedStartupExtension
section
/-! # The same 81 startup words for the signed tasks, geometric packet and cube -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM TeamContraction.ProcessorSlots GeometryAdvice

variable {w : ℕ} (l : Layout) (raw team subtotal : ℕ) (old : Fin 81 → Word w)

/-- Every statically selected cube word is already installed in the signed task
frame. The other positions retain their actual signed and residue operands. -/
theorem Layout.cube_extension_signed :
    l.cube.extension (l.extension raw team subtotal old) = l.extension raw team subtotal old := by
  funext i
  by_cases selected : l.cube.operand (31+i.val) = none
  · exact l.cube.extension_other _ i selected
  · have separate : 31+i.val ∉ ([33,34,35,36,38,39,40,44,45,46,71,80,89,90,95] : List ℕ) := by
      intro h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> exact selected (by rw [h]; rfl)
    rw [l.extension_cube raw team subtotal old i separate]
    simp only [CubeArena.Layout.extension]
    cases h : l.cube.operand (31+i.val) with
    | none => exact (selected h).elim
    | some _ => rfl

private theorem sameWord (v : Word w) : TeamTapeInputEmit.word w v.val = v :=
  Fin.ext (Nat.mod_eq_of_lt v.isLt)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5000 in
/-- Writing the seven bootstrap scalars and eleven geometry words before or
after the signed task operands gives the identical literal read by the processor. -/
theorem Layout.extension_joint (fresh profile gates outputs width off ell d n blocks b h s : ℕ) :
    CubeHeaderInstall.jointFields (l.extension raw team subtotal old) fresh profile gates outputs width off ell d n blocks b h s =
      l.extension raw team subtotal (CubeHeaderInstall.jointFields old fresh profile gates outputs width off ell d n blocks b h s) := by
  funext i
  fin_cases i <;> first | rfl | exact (sameWord _).symm

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedSiteOperands
section
/-! # Placing the shared frame and fixed Fourier-entry pointer in actual signed site literals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM TeamContraction.ProcessorSlots

variable {R r reg w a d : ℕ}

/-- Initialize the non-startup public operand positions of every actual
processor, retaining its independently chosen program and starting state. -/
noncomputable def withOrdinary (S : SiteData R r reg 32 w a) (l : Fin (R+1) → Layout)
    (A : StartupArena) (cable plan u v gates : Fin (R+1) → ℕ) : SiteData R r reg 32 w a :=
  { S with publicWords := fun t ↦ (l t).ordinary A (cable t) (plan t) (u t) (v t) (gates t) (S.publicWords t) }

/-- In the real combined site installation the public bank still contains the
entry address chosen by the reader allocation and the complete routing and call
pointers. Installing private literals and the two separate advice stripes cannot
change any of these six public words. -/
theorem joint_ordinary (S : SiteData R r reg 32 w a) (l : Fin (R+1) → Layout)
    (A : StartupArena) (cable plan u v gates : Fin (R+1) → ℕ)
    (B : Fin (R+1) → PacketOperands) (D : Packing.Directory.Layout) (start : ℕ)
    (p : Fin (R+1) → ReferencePacket w d) (boot geom : GeometryAdvice.Stripe)
    (bootBits geomBits : Fin (R+1) → List Bool) (strings : Fin D.entries → Fin D.description → Bool)
    (t : Fin (R+1)) :
    let trueSites := ((withOrdinary S l A cable plan u v gates).withOperands B).joint D start p boot geom bootBits geomBits strings
    let pub := trueSites.publicWords t
    pub 7=TeamTapeInputEmit.word w (cable t) ∧ pub 9=TeamTapeInputEmit.word w A.next ∧
      pub 13=TeamTapeInputEmit.word w (l t).cube.records ∧ pub 15=TeamTapeInputEmit.word w (l t).before.limit ∧
      pub 16=TeamTapeInputEmit.word w (l t).cube.cells ∧ pub 20=TeamTapeInputEmit.word w ((l t).entry w (u t) (v t) (gates t)) :=
  (l t).ordinary_receipts A (B t) (cable t) (plan t) (u t) (v t) (gates t) (S.publicWords t)

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseExteriorNativeBatchArena
section
/-! # Independence of all sparse exterior writes in the genuine task arena -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open DiagonalTallyAllocation VPVNP.BurstRAM

/-- Actual task and six-word directories, together with the controller's
published fragment arenas and the run-time number of owned cells. -/
noncomputable def batchLayout (a : SignedTaskArena.Layout) (frame control count : ℕ) : Layout :=
  ⟨frame,control,count,(a.tasks 0 0 0 0).tasks,a.before.six,a.fragments.pairs,a.fragments.triples,
    a.fragments.external,a.fragments.stride,a.fragments.counts⟩

/-- Both the true compact six-word and seven-word source headers lie above
all sparse outputs. Each later task begins beyond every earlier task row. -/
theorem batch_regions (a : SignedTaskArena.Layout) :
    a.fragments.limit ≤ a.before.six ∧ a.before.six+6*a.p.report.cells ≤ (a.tasks 0 0 0 0).tasks := by
  constructor
  · dsimp only [SignedTaskArena.Layout.before,BeforeTasks.six,BeforeTasks.four,BeforeTasks.merged,
      BeforeTasks.counters,BeforeTasks.supplement,BeforeTasks.tailWidths]; omega
  · change a.before.six+6*a.before.bound.cells ≤ a.before.limit+3*a.cube.cells
    dsimp only [BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges]; omega

/-- The previously serialized compact fields, count words and task updates
are disjoint from the complete read footprint of each subsequent owned task. -/
theorem batch_independent (a : SignedTaskArena.Layout) (frame ctl count : ℕ) (owned : ℕ → Owned)
    (bounded : count ≤ a.p.report.cells) (global : ∀ i < count, (owned i).global<a.fragments.cells)
    (tables : ∀ i < count, (owned i).first+(owned i).field.spans.length≤a.fragments.capacity)
    (outputs : ∀ i < count, (owned i).field.bytes.length≤a.fragments.stride)
    (reports : ∀ i < count, (owned i).dense+(owned i).field.width+(owned i).field.tail.length≤a.fragments.start)
    (data : ∀ i < count, ∀ r ∈ (owned i).field.spans, r.source+r.bits.length≤a.fragments.start) :
    let l := batchLayout a frame ctl count
    ∀ i < count, ∀ j < i, ∀ addr, (owned i).Source l i addr → (owned j).Outside l j addr := by
  intro l i hi j hj addr source
  have hjc := hj.trans hi
  have gc := global i hi
  have gj := global j hjc
  have size := outputs j hjc
  have rowBound := Nat.mul_le_mul_left 3 (tables i hi)
  rw [Nat.mul_add] at rowBound
  have limit := batch_regions a
  have actual : (owned j).dest l=a.fragments.external+(owned j).global*a.fragments.stride := rfl
  have dstLow : a.fragments.external≤(owned j).dest l := by rw [actual]; omega
  have dstHigh : (owned j).dest l+(owned j).field.bytes.length≤a.fragments.counts := by
    have h := Nat.mul_le_mul_right a.fragments.stride (Nat.succ_le_of_lt gj)
    rw [Nat.succ_mul] at h
    rw [actual,FragmentArena.Layout.counts]; omega
  have high : a.fragments.counts+(owned j).global < a.fragments.limit := by
    rw [FragmentArena.Layout.limit]; omega
  have early : a.fragments.start≤a.fragments.external := by
    simp only [FragmentArena.Layout.external,FragmentArena.Layout.cursors,FragmentArena.Layout.triples,
      FragmentArena.Layout.pairs,FragmentArena.Layout.quads]; omega
  have middle : a.fragments.triples+3*a.fragments.capacity ≤ a.fragments.external := by
    simp only [FragmentArena.Layout.external,FragmentArena.Layout.cursors]; omega
  have pair : a.fragments.pairs+2*a.fragments.cells≤a.fragments.triples := le_rfl
  have later : a.fragments.external≤a.fragments.counts := by rw [FragmentArena.Layout.counts]; omega
  change (_ ∨ _) ∧ addr≠(a.tasks 0 0 0 0).tasks+7*j+2 ∧ addr≠(a.tasks 0 0 0 0).tasks+7*j+3 ∧
    addr≠a.fragments.counts+(owned j).global
  rcases source with keys | triples | report | ⟨r,mem,lower,upper⟩
  · simp only [Owned.addresses,List.mem_cons,List.not_mem_nil,or_false] at keys
    change addr=a.before.six+6*i ∨ addr=a.before.six+6*i+2 ∨ addr=(a.tasks 0 0 0 0).tasks+7*i+2 ∨
      addr=(a.tasks 0 0 0 0).tasks+7*i+3 ∨ addr=a.fragments.pairs+2*(owned i).global ∨
      addr=a.fragments.pairs+2*(owned i).global+1 at keys
    rcases keys with h|h|h|h|h|h <;> omega
  · change _ ∧ addr<a.fragments.triples+3*((owned i).first+(owned i).field.spans.length) at triples
    rw [Nat.mul_add] at triples
    omega
  · have := reports i hi; omega
  · have := data i hi r mem; omega

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRegisteredOwnerCoordinates
section
/-! # Native greedy owners on the registered planner coordinates -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open BorderVNP.Cube Cube.Physical

/-- The actual greedy owner remains the owner of the declared packet when
the emitter layout and its receiving cells are reindexed together. -/
theorem Layout.greedyOwner_reindex {T : Type*} [Fintype T] {R : ℕ} {physical planner : Layout}
    (same : physical=planner)
    (label : Fin physical.cube.cells → Cube.Label (physical.cube.n+1) physical.cube.header.d)
    (recv : T → Fin physical.cube.cells) (widths : T → ℕ)
    {owner : (Cube.Packet planner.cube.n planner.cube.header.d planner.cube.header.blocks →
        Cube.Selector planner.cube.n planner.cube.K planner.cube.h) → Fin planner.cube.header.d → Fin (R+1)}
    (auth : HEq owner (greedyOwner (blocks:=physical.cube.header.blocks) (K:=physical.cube.K) (h:=physical.cube.h)
      R physical.cube.b physical.cube.s label recv widths)) :
    owner=greedyOwner (blocks:=planner.cube.header.blocks) (K:=planner.cube.K) (h:=planner.cube.h)
      R planner.cube.b planner.cube.s
      (cast (congrArg (fun t : Layout => Fin t.cube.cells → Cube.Label (t.cube.n+1) t.cube.header.d) same) label)
      (cast (congrArg (fun t : Layout => T → Fin t.cube.cells) same) recv) widths := by
  subst planner
  exact eq_of_heq auth

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteProfileControls
section
/-! # Secondary cell-bank controls in the published demand directory

The geometry circuit emits the control vector past its original and live placement
tables. The private slot writer touches only earlier counters and slots. Compaction
writes into the demand workspace reserved before the geometry output. Thus the
bank and stride read through frame 92 are the selected task arena's actual words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM VerifierNetwork RoutingISA GeometryFrameEncoding DiagonalResidueRAM ParseBatchSort
open Packing Packing.RoutingOutputs Diagonal.ExternalSew.FieldExport

variable {W frame origin edges cells entries desc gap live next : ℕ} {before placed : Memory W}

/-- Every addressed secondary control survives private-slot assignment and publication
of the positive-width directory in its reserved interval before the geometry output. -/
theorem directoryPublished_control (rows : List Directory.Row)
    (place : (privateLayout frame origin edges cells entries desc gap).Image (readings before) entries (readings placed))
    (lower : frame+112 ≤ next) (room : next+7*rows.length ≤ origin) (j : ℕ) :
    let c := controlsBase origin edges cells entries live+j
    Directory.ISA.publish placed frame next rows c = before c := by
  intro c
  have large : origin ≤ c := by dsimp [c,controlsBase,bases]; omega
  rw [CableTriples.published_outside placed frame next rows c (by omega) (Or.inr (by omega))]
  apply Fin.ext
  apply place.outside
  · intro j' hj
    dsimp [c,controlsBase,privateLayout,bases]
    omega
  · right
    dsimp [c,controlsBase,privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied]
    omega

/-- The original indirect pointer and every physical control word at the actual
pre-schedule memory, including both cell-bank controls. -/
theorem directoryPublished_controls (D : Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (values : Fin 28 → ℕ) (lower : frame+112 ≤ next) (room : next+7*D.candidates ≤ origin)
    (place : (privateLayout frame origin edges cells D.entries D.description gap).Image
      (readings before) D.entries (readings placed))
    (pointer : readings before (frame+92) = controlsBase origin edges cells D.entries (D.teams*D.sites))
    (words : ∀ j : Fin 28, readings before (controlsBase origin edges cells D.entries (D.teams*D.sites)+j.val) = values j) :
    let mem := readings (Directory.ISA.publish placed frame next (D.directory pp lp))
    mem (frame+92) = controlsBase origin edges cells D.entries (D.teams*D.sites) ∧
      ∀ j : Fin 28, mem (mem (frame+92)+j.val) = values j := by
  intro mem
  have p := (congrArg Fin.val (directoryPublished_low (D.directory pp lp) place (by omega : next ≤ origin)
    (frame+92) (by omega) (by omega))).trans pointer
  change mem (frame+92) = controlsBase origin edges cells D.entries (D.teams*D.sites) at p
  refine ⟨p,fun j => ?_⟩
  rw [p]
  have size := Nat.mul_le_mul_left 7 (D.directory_length_le pp lp)
  exact (congrArg Fin.val (directoryPublished_control (live := D.teams*D.sites) (D.directory pp lp) place lower
    (by omega) j.val)).trans (words j)

/-- The selected task allocator supplies the actual finite words referenced by the
geometry control emitter. -/
noncomputable def taskControlVector (task : SignedTaskArena.Layout) (bits : ℕ)
    (fits : ∀ i : Fin 28, task.controls i.val < 2^bits) (i : Fin 28) : Fin (2^bits) :=
  ⟨task.controls i.val,fits i⟩

/-- With the real geometry evaluator's terminal words, the published directory exposes
frame 92 and its two cell-bank operands at their original physical addresses. -/
theorem profile_cellBank_controls {S Z : Type*} [Fintype S] [Fintype Z] {s n d k b o : ℕ}
    (D : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (task : SignedTaskArena.Layout)
    (fits : ∀ i : Fin 28, task.controls i.val < 2^b)
    (F : CellAddressCircuit.Fields s edges n cells d k b (S ⊕ Bool)) (hk : k ≤ b)
    (old : Fin D.entries → Fin s) (ports : Fin (D.teams*D.sites) → Fin n)
    (rest : VerifierNetwork.Frame (S ⊕ Bool) (Outputs o b)) (source : VerifierNetwork.Frame Z S) (input : Z → Bool)
    (width : b ≤ W) (lower : frame+112 ≤ next) (room : next+7*D.candidates ≤ origin)
    (place : (privateLayout frame origin edges cells D.entries D.description gap).Image
      (readings before) D.entries (readings placed))
    (pointer : readings before (frame+92) = controlsBase origin edges cells D.entries (D.teams*D.sites))
    (out : ∀ i, readings before (origin+i.val) =
      value (fun j => (controlEmitter F hk old ports rest source (taskControlVector task b fits)).eval input (i,j))) :
    let mem := readings (Directory.ISA.publish placed frame next (D.directory pp lp))
    let addr := controlsBase origin edges cells D.entries (D.teams*D.sites)
    mem (frame+92) = addr ∧ mem (addr+9) = task.cube.cellBank ∧ mem (addr+10) = task.cube.cellStride := by
  intro mem addr
  have words := (profile_controls F hk old ports rest source (taskControlVector task b fits) input origin before width out).2.2
  obtain ⟨ptr,read⟩ := directoryPublished_controls D pp lp (fun i => task.controls i.val) lower room place pointer words
  change ∀ i : Fin 28, mem (mem (frame+92)+i.val) = _ at read
  change mem (frame+92) = addr at ptr
  rw [ptr] at read
  exact ⟨ptr,(read 9).trans task.consumer_words.2.2.1,(read 10).trans task.consumer_words.2.2.2.1⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorSignedCubeAllocation
section
/-! # Field lookup addresses in the signed evaluator's physical allocation

Its task and lookup buffers follow the full compressed-fragment allocation,
the report metadata and the actual private task windows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks
open FiniteEvaluator VPVNP.BurstRAM DiagonalTallyAllocation DiagonalTallyPacketEmit


/-- The field lookup frame at the actual post-fragment task pointers. -/
noncomputable def Layout.lookupFrame (l : Layout) (count : ℕ) : Frame :=
  ⟨count,l.cube.vertexBase,l.cube.stop+2,l.after.lookupRefs,l.after.lookupRows,l.cube.stop,l.cube.stop+1,
    argumentWidth l.cube.n l.cube.b l.cube.h l.cube.K l.cube.s,Fintype.card (Vertex (l.cube.n+1))⟩

variable (l : Layout)

theorem lookup_order : l.cube.header.header ≤ l.cube.header.packetBase ∧
    l.cube.header.packetBase ≤ l.cube.packetEnd ∧ l.cube.packetEnd ≤ l.cube.vertexBase ∧
    l.cube.publicBase ≤ l.cube.stop ∧ l.cube.stop ≤ CubeConstants.arenaEnd l.cube.stop l.id ∧
    CubeConstants.arenaEnd l.cube.stop l.id ≤ l.before.limit ∧ l.before.limit ≤ l.after.start := by
  have parts := l.cube.separated
  have before : l.before.start ≤ l.before.limit := by rw [BeforeTasks.footprint]; omega
  refine ⟨?_,Nat.le_add_right ..,?_,parts.2.2.2.1.trans ((Nat.le_add_right ..).trans parts.2.2.2.2.2),
    ?_,l.constants_le_before.trans before,?_⟩
  · unfold CubeHeaderInstall.Inputs.packetBase; omega
  · apply le_trans _ parts.2.1
    unfold CubeArena.Layout.singleBank
    omega
  · unfold CubeConstants.arenaEnd CubeConstants.idBase; omega
  · dsimp only [Layout.after,TypedTaskBuilder.Layout.windowsEnd]; omega

/-- The live triples and all packet payloads are below the installed field deck. The
real fragment area, report metadata and private tasks then separate that deck from
the actual generated descriptor, reference and ID arrays. -/
theorem Layout.lookup_rooms {w base count : ℕ}
    (A : Data l.cube.n l.cube.header.d l.cube.header.blocks l.cube.b l.cube.h l.cube.K l.cube.s)
    (placed : A.packetBase = l.cube.header.packetBase) (tripleCap : count ≤ l.cube.vertexCap)
    (reportCap : count ≤ l.p.report.vertices) (digits : argumentWidth l.cube.n l.cube.b l.cube.h l.cube.K l.cube.s ≤ l.p.report.cubeWidth)
    (primary : base+112 ≤ l.cube.header.header) (fit : l.after.packed ≤ 2^w) :
    let f := l.lookupFrame count
    base+112 ≤ l.cube.stop ∧ CubeConstants.arenaEnd l.cube.stop l.id ≤ f.descriptors ∧
      f.triples+3*f.count ≤ f.descriptors ∧
      (∀ p, A.packetAddr p+bankWidth l.cube.n l.cube.b l.cube.h l.cube.K l.cube.s ≤ f.descriptors) ∧
      f.descriptors+2*f.count ≤ f.refs ∧ f.refs+f.count*f.width ≤ l.after.ids ∧ l.after.ids+f.count < 2^w := by
  intro f
  obtain ⟨head,pack,ends,pub,deck,limit,tasks⟩ := lookup_order l
  have high : l.cube.vertexBase+3*count ≤ l.cube.publicBase := Nat.add_le_add_left (Nat.mul_le_mul_left 3 tripleCap) _
  have verts : l.cube.vertexBase ≤ l.cube.publicBase := Nat.le_add_right ..
  have cap : count ≤ l.after.bound.vertices := reportCap
  have separate := l.after.lookup_separated cap
  have space : f.refs+count*f.width ≤ f.refs+count*l.after.bound.cubeWidth :=
    Nat.add_le_add_left (Nat.mul_le_mul_left count digits) _
  change base+112 ≤ l.cube.stop ∧ CubeConstants.arenaEnd l.cube.stop l.id ≤ l.after.start ∧
    l.cube.vertexBase+3*count ≤ l.after.start ∧ (∀ p, A.packetAddr p+_ ≤ l.after.start) ∧ _ ∧ _ ∧ _
  refine ⟨by omega,by omega,by omega,?_,separate.1,space.trans separate.2.1,separate.2.2.1.trans_le fit⟩
  intro p
  have bound := packet_end_le A p
  rw [placed] at bound
  change A.packetAddr p+_ ≤ l.cube.packetEnd at bound
  omega

/-- All lookup inputs precede the genuine signed team's call and task outputs. -/
theorem Layout.lookup_sources {count : ℕ} (team frame offsets control : ℕ)
    (A : Data l.cube.n l.cube.header.d l.cube.header.blocks l.cube.b l.cube.h l.cube.K l.cube.s)
    (placed : A.packetBase = l.cube.header.packetBase) (cap : count ≤ l.cube.vertexCap) :
    let t := l.tasks team frame offsets control
    let endDeck := CubeConstants.arenaEnd l.cube.stop l.id
    t.SourceRange l.cube.stop (endDeck-l.cube.stop) ∧ t.SourceRange l.cube.vertexBase (3*count) ∧
      ∀ p, t.SourceRange (A.packetAddr p) (bankWidth l.cube.n l.cube.b l.cube.h l.cube.K l.cube.s) := by
  intro t endDeck
  obtain ⟨_,_,ends,pub,deck,limit,_⟩ := lookup_order l
  have bound : l.cube.vertexBase+3*count ≤ l.cube.publicBase := Nat.add_le_add_left (Nat.mul_le_mul_left 3 cap) _
  have keep (base len : ℕ) (low : base+len ≤ l.before.limit) : t.SourceRange base len :=
    ⟨low.trans (by dsimp [t,Layout.tasks,TypedTaskBuilder.Layout.windows]; omega),.inl low⟩
  refine ⟨keep _ _ (by dsimp only [endDeck]; omega),keep _ _ (by omega),fun p => keep _ _ ?_⟩
  have packet := packet_end_le A p
  rw [placed] at packet
  change A.packetAddr p+_ ≤ l.cube.packetEnd at packet
  omega

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeOpenLayouts
section
/-! # Signed addresses of the two directory writers after the host scatter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open Packing DiagonalTallyAllocation FiniteEvaluator

variable (t : Layout)

/-- Pointers from signed controls 18–21 and the true frame bundle and cell counts. -/
noncomputable def Layout.bundleLayout (frame control bundles : ℕ) : BundleDirectory.Layout :=
  ⟨frame,control,t.cube.cells,bundles,t.before.ranges,t.before.bundleTable,t.p.bundlePayload,t.p.bundleInverse⟩

/-- Native per-owned-cell controls use the same geometry, receiving banks, and
report reservations as the subsequent signed task and scanner. -/
noncomputable def Layout.controlRows (team frame offsets control live ports : ℕ) : CellControlRows.Layout :=
  { t.tasks team frame offsets control with
    ports := ports, live := live, four := t.before.four, supplemental := t.before.supplement,
    stride := t.before.bound.supplementStride, counters := t.before.counters, merged := t.before.merged,
    reportWords := 1+t.before.bound.gadgets*(1+t.before.bound.countWidth), six := t.before.six,
    ranges := t.before.ranges }

/-- The bundle groups of the fixed native suffix follow the geometry sort's stable
source order, including empty cells. -/
noncomputable def Layout.openInputs (team frame offsets control live ports bundles b : ℕ)
    (owner : Fin bundles → Fin t.cube.cells) (header : Fin bundles → BottomReports.BundleHeader) : OpenSuffix.Inputs :=
  ⟨t.bundleLayout frame control bundles,BundleDirectory.groups owner header,2^b,
    t.controlRows team frame offsets control live ports⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.W0036
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyAllocatedSuffix
section
/-! # Complete materializer input after appending the owned cube vertices -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalTallyAllocation DiagonalTallyRAM DiagonalTallyMaterialize



variable {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}

/-- The allocated descriptor count pays exactly one per cell gadget and weighted copy. -/
theorem cellOperand_count_exact {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) :
    (cellOperands cs q).length=cs.length*l.gadgets+teamWeighted cs := by
  have end_ := (cells_fold_fields cs q).2.2
  rw [cellEnd_fold,cellEnd] at end_
  omega

theorem ReportAllocation.cellCount (h : ReportAllocation pre post banks l cs q) :
    (cellOperands cs q).length ≤ post.bound.cells*post.bound.gadgets+post.bound.uses := by
  have len : cs.length ≤ post.bound.cells := h.postCells ▸ h.owned_le
  rw [cellOperand_count_exact,h.gadgets]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ len) h.uses

/-- Every five-word descriptor of an owned vertex and every pointer it reaches lies
above the frame's tally pointers, including the slot-82 pointer to literal one. -/
theorem packet_reads_high (f : DiagonalTallyCubeSuffix.Frame)
    (dir trueAddr : ℕ) (ids : Fin f.count → ℕ) (p : ℕ)
    (idLo : dir+45 ≤ f.ids) (zeroLo : dir+45 ≤ f.zeroAddr) (oneLo : dir+45 ≤ trueAddr)
    (rowLo : dir+45 ≤ p) {a : ℕ} (read : operandReads p (f.packetOperands dir trueAddr ids) a) : dir+45 ≤ a := by
  have single {i : Fin f.count} {p' : ℕ} (pp : dir+45 ≤ p')
      (r : operandReads p' [packetOperand f.parameters (f.ids+i.val) f.zeroAddr (dir+82) trueAddr (ids i)] a) :
      dir+45 ≤ a := by
    simp only [operandReads,packetOperand,List.length_cons,List.length_nil,Nat.zero_add,List.mem_singleton,
      exists_eq_left,or_false] at r
    omega
  obtain ⟨i,r⟩ := reads_ofFn p a _ read
  exact single (by omega) r

/-- Read back the cell descriptors and the actual selected vertex IDs in the memory
returned by the native suffix program. Its terminal count fits the fixed alignment
reservation, and none of its source words is a frame pointer rewritten by allocation. -/
theorem ReportAllocation.fullSource {w : ℕ} (h : ReportAllocation pre post banks l cs q)
    (m mt : Memory w) (trueAddr : ℕ) {count : ℕ} (ids : Fin count → ℕ) (vertices : count ≤ post.bound.vertices)
    (zeroLo : banks.bankStart+banks.cells*banks.stride ≤ l.zeroAddr) (zeroHi : l.zeroAddr<pre.start)
    (oneLo : banks.bankStart ≤ trueAddr) (oneHi : trueAddr<pre.start)
    (old : DiagonalTallyMaterialize.supplied m (cellEnd cs q) q.descriptors (cellOperands cs q))
    (literalPtr : (m (l.frame+82)).val=trueAddr) (zeroValue : (m l.zeroAddr).val=0)
    (trueValue : (m trueAddr).val=1) (selected : ∀ i : Fin count,(m (post.ids+i.val)).val=ids i)
    (coordFit : ∀ i, l.parameters+ids i<2^w) (wpos : 0<w)
    (image : readings mt=(post.suffixFrame (cellOperands cs q).length count l.zeroAddr l.parameters).image
      l.frame (readings m)) :
    let cells := cellOperands cs q
    let f := post.suffixFrame cells.length count l.zeroAddr l.parameters
    let os := cells++f.packetOperands l.frame trueAddr ids
    DiagonalTallyMaterialize.supplied mt post.fresh post.descriptors os ∧
      (mt (l.frame+35)).val=os.length ∧ os.length ≤ post.bound.operands ∧
      ∀ a, operandReads post.descriptors os a → outsidePointers l.frame a ∧ a≠l.frame+34 := by
  intro cells f os
  have row : q.descriptors=post.descriptors := h.initial ▸ rfl
  have start : f.start=cellEnd cs q := by simp [f,cells,DiagonalTallyCubeSuffix.Frame.start,AfterTasks.suffixFrame,cellEnd,row]
  have old' : DiagonalTallyMaterialize.supplied m f.start f.descriptors cells := by
    rw [start]
    change DiagonalTallyMaterialize.supplied m (cellEnd cs q) post.descriptors (cellOperands cs q)
    rwa [← row]
  have bef := h.frameBefore
  have ext := h.bankBefore
  have limit : pre.start ≤ pre.limit := by rw [pre.footprint]; omega
  have middle := h.preBefore
  have dst : post.start ≤ f.ids := by
    simp only [f,AfterTasks.suffixFrame,AfterTasks.ids,AfterTasks.lookupRefs,AfterTasks.lookupRows]; omega
  have ⟨space,sep⟩ := post.suffix_room h.cellCount vertices l.zeroAddr l.parameters
  change f.start+5*count<post.fresh at space
  change f.ids+count<f.start at sep
  have noRead {a : ℕ} (read : operandReads f.descriptors cells a) : banks.bankStart ≤ a :=
    (h.read_extent zeroLo zeroHi (by simpa [f,AfterTasks.suffixFrame,row] using read)).1
  obtain ⟨source,countRead⟩ := f.supplied_after_append m mt l.frame post.fresh trueAddr cells ids image rfl old'
    (fun _ read => by have := noRead read; omega) (by omega) (by omega) sep.le
    (by change l.zeroAddr<f.start; omega) (by omega) (by change l.zeroAddr≠l.frame+35; omega) (by omega)
    literalPtr zeroValue trueValue selected space.le coordFit wpos
  refine ⟨source,?_,?_,?_⟩
  · simpa only [os,List.length_append] using countRead
  · simp only [os,DiagonalTallyCubeSuffix.Frame.packetOperands,List.length_append,List.length_ofFn]
    exact Nat.add_le_add h.cellCount vertices
  · intro a read
    rw [reads_append] at read
    have high : l.frame+45 ≤ a := by
      rcases read with first|packet
      · have := noRead first
        omega
      · apply packet_reads_high f l.frame trueAddr ids (post.descriptors+5*cells.length) (by omega)
          (by change l.frame+45 ≤ l.zeroAddr; omega) (by omega) _ packet
        change l.frame+45 ≤ f.start
        omega
    simp only [outsidePointers]
    omega

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallySelectedOperands
section
/-! # Native selection and materialization of all cell and cube operands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA BorderVNP.Cube BorderVNP.Cube.Tally DiagonalTallyAllocation DiagonalTallyMaterialize
open DiagonalTallyPacketEmit DiagonalTallyRAM

/-- Exact bound for the consecutive finite cube lookup and the five-word suffix writer. -/
def selectedOperandsTicks (count width : ℕ) :=
  DiagonalTallyPacketEmit.setup.slots+DiagonalTallyPacket.setup.slots+4+
    count*(2*(descStep.slots+1)+11)+(count*width)*(refStep.slots+1+8)+
    (DiagonalTallyCubeSuffix.setup.slots+count*(DiagonalTallyCubeSuffix.step.slots+1)+1+
      (writeFrame 15 62 63 35).slots)

/-- From the real packet bits and owned-vertex triples, execute both consecutive native
programs. The source supplied to the allocator now contains the IDs of those very
selected cube table entries. All previously routed common fields below the fresh
lookup area survive except the designated runtime count. -/
theorem ReportAllocation.selectedOperands {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    (a : ReportAllocation pre post banks l cs q) {w n b h K s count : ℕ} (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (bank : Bank w) (m : Memory w) (visits : Fin count → Visit n b h K s)
    (id : TableEntry n b h K s → ℕ) (D triples recipes trueAddr table : ℕ)
    (fp : (pub 0).val=l.frame) (vertices : count ≤ post.bound.vertices)
    (digits : argumentWidth n b h K s ≤ post.bound.cubeWidth)
    (zeroLo : banks.bankStart+banks.cells*banks.stride ≤ l.zeroAddr) (zeroHi : l.zeroAddr<pre.start)
    (oneLo : banks.bankStart ≤ trueAddr) (oneHi : trueAddr<pre.start)
    (old : DiagonalTallyMaterialize.supplied m (cellEnd cs q) q.descriptors (cellOperands cs q))
    (frameRoom : l.frame+101<post.start) (room : post.fresh<2^w)
    (h47 : (m (l.frame+47)).val=table) (tableFit : table+2^argumentWidth n b h K s ≤ post.start)
    (tableRead : ∀ k<2^argumentWidth n b h K s,(m (table+k)).val=idTable (selectorOrder n K h) (vertexOrder _) id k)
    (z : (m l.zeroAddr).val=0) (o : (m trueAddr).val=1)
    (banksAt : ∀ i,VertexAt m (visits i).base (visits i).selector (visits i).vertex (visits i).ends (visits i).supply)
    (sourceLo : ∀ i,∀ r∈recipe (visits i).selector (visits i).vertex b s,
      r.address (visits i).base l.zeroAddr trueAddr<post.start)
    (wordFit : ∀ i,l.parameters+id ((visits i).entry D)<2^w) :
    let packet := {(post.packetFrame count triples recipes l.zeroAddr trueAddr (Fintype.card (Vertex (n+1))))
      with width := argumentWidth n b h K s}
    let cells := cellOperands cs q
    let suffix := post.suffixFrame cells.length count l.zeroAddr l.parameters
    let os := cells++suffix.packetOperands l.frame trueAddr (fun i => id ((visits i).entry D))
    packet.resident (readings pub) (readings m) → packet.Fits (readings m) w l.frame →
    packet.recipeAt (readings m) n b h K s →
    (∀ i, (visits i).tripleAt (readings m) (triples+3*i.val)) →
    suffix.resident l.frame (readings m) →
    ∃ es t mt, Runs pub mac (.seq producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands) bank m es t mt ∧
      traceCost es ≤ selectedOperandsTicks count (argumentWidth n b h K s) ∧
      (∀ e∈es,e.choices=[] ∧ e.sign=.plus ∧ e.action.extra=0) ∧
      DiagonalTallyMaterialize.supplied mt post.fresh post.descriptors os ∧
      (mt (l.frame+35)).val=os.length ∧ os.length ≤ post.bound.operands ∧
      (∀ k,operandReads post.descriptors os k → outsidePointers l.frame k ∧ k≠l.frame+34) ∧
      ∀ k, k<post.start → k≠l.frame+35 → mt k=m k := by
  intro packet cells suffix os packetAt packetRoom recipeAt triplesAt suffixAt
  have ⟨_,gap,ids,packed,refs,desc⟩ := post.lookup_separated vertices
  have refRoom : post.lookupRefs+count*argumentWidth n b h K s ≤ post.ids :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left count digits) _).trans gap
  have lower : post.start ≤ post.ids := by simp only [AfterTasks.ids,AfterTasks.lookupRefs,AfterTasks.lookupRows]; omega
  have hw : 0<w := by
    by_contra! bad
    have eq : w=0 := by omega
    rw [eq,pow_zero] at room
    omega
  obtain ⟨first,u,mu,run₁,cost₁,selected,keep,tr₁⟩ := producePacketIDs_runs_separated pub mac bank m packet visits id
    table post.ids D packetAt (fp ▸ packetRoom) recipeAt triplesAt banksAt z o sourceLo (fp ▸ h47)
    (fp ▸ suffixAt.2.2.2.1) tableRead tableFit refRoom (by change post.ids+count<2^w; omega)
  have word (k : ℕ) (low : k<post.start) : readings mu k=readings m k :=
    congrArg Fin.val (keep k (.inl low))
  have suffixAt' : suffix.resident (pub 0).val (readings mu) := by
    rw [fp]
    simp only [DiagonalTallyCubeSuffix.Frame.resident,word _ (show l.frame+35<post.start by omega),
      word _ (show l.frame+46<post.start by omega),word _ (show l.frame+44<post.start by omega),
      word _ (show l.frame+71<post.start by omega),word _ (show l.frame+81<post.start by omega),
      word _ (show l.frame+95<post.start by omega)]
    exact suffixAt
  obtain ⟨bound,idSpace⟩ := post.suffix_room a.cellCount vertices l.zeroAddr l.parameters
  obtain ⟨last,t,mt,run₂,cost₂,image,tr₂⟩ := DiagonalTallyCubeSuffix.appendCubeOperands_runs suffix pub mac u mu
    suffixAt' (by rw [fp]; omega) (bound.trans room) (by change post.ids+count<2^w; omega)
  rw [fp] at image
  have prefit : pre.start ≤ post.start := by have := a.preBefore; rw [pre.footprint] at this; omega
  have ptr : (mu (l.frame+82)).val=trueAddr := by
    change readings mu (l.frame+82)=_
    rw [word _ (by omega)]
    have he := packetAt.2.2.2.2.2.2.1
    change (m ((pub 0).val+82)).val=trueAddr at he
    exact fp ▸ he
  have z' : (mu l.zeroAddr).val=0 := (word _ (by omega)).trans z
  have o' : (mu trueAddr).val=1 := (word _ (by omega)).trans o
  have old' := a.supplied_after_lookup m mu count zeroLo zeroHi old vertices keep
  obtain ⟨valid,total,capacity,sep⟩ := a.fullSource mu mt trueAddr (fun i => id ((visits i).entry D)) vertices
    zeroLo zeroHi oneLo oneHi old' ptr z' o' selected wordFit hw image
  refine ⟨first++last,t,mt,run₁.seq run₂,?_,?_,valid,total,capacity,sep,?_⟩
  · rw [show traceCost (first++last)=traceCost first+traceCost last from VPVNP.RAMBuckets.cost_append ..]
    exact Nat.add_le_add cost₁ cost₂
  · intro e he
    exact (List.mem_append.mp he).elim (tr₁ e) (tr₂ e)
  · intro k low off
    apply Fin.ext
    change readings mt k=readings m k
    rw [image,suffix.image_before _ _ _ off,word k low]
    change k<post.descriptors+5*cells.length
    omega

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallySignedFinish
section
/-! # The linked signed evaluator's actual post-cell execution and subtotal check -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyAllocation DiagonalTallyMaterialize
open DiagonalTallyCellReports


/-- The linked evaluator finishes the exact cube selection and operand program, then
runs the aligned subtotal calculation, with the same trace and final RAM state. -/
theorem signedFinish_split {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s m es t mt} :
    Runs pub mac (Evaluator.finishExpansion Evaluator.signedOccurrences) s m es t mt ↔
      Runs pub mac (.seq (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
        alignedAllocateAndEvaluate) s m es t mt := by
  let sel := [DiagonalTallyPacketEmit.producePacketIDs,DiagonalTallyCubeSuffix.appendCubeOperands]
  let work := [alignTallies,allocateTallies,prepareTallies]
  have split {x mx ys y my} :
      Runs pub mac Evaluator.signedOccurrences x mx ys y my ↔
        Runs pub mac (.seq (.block sel) (.block work)) x mx ys y my :=
    Runs.block_append_iff (a:=sel) (b:=work) (by decide) (by decide)
  change Runs pub mac (.seq Evaluator.signedOccurrences complete) s m es t mt ↔
    Runs pub mac (.seq (.block sel) alignedAllocateAndEvaluate) s m es t mt
  conv_lhs => rw [Runs.seq_iff]; simp only [split,← Runs.seq_iff]
  rw [← seq_assoc]
  simp only [Runs.seq_iff,alignedAllocateAndEvaluate_iff_finish,Evaluator.finishExpansion,work,Code.block]

/-- Length-only scalar seed prior to the lookup and suffix program. Their native
frame-35 update supplies the remaining realized count. -/
structure SelectedSeed {w : ℕ} (post : AfterTasks) (pub : Arg → Word w) (m : Memory w)
    (raw dim teams team width : ℕ) : Prop where
  /-- Physical dimension and static local-bank endpoint. -/
  dimensions : (m ((pub 0).val+33)).val=dim ∧ (m ((pub 0).val+34)).val=post.localBase
  /-- The common raw fields and native team word. -/
  common : (m ((pub 0).val+36)).val=raw ∧ (m ((pub 0).val+38)).val=teams ∧
    (m ((pub 0).val+39)).val=team ∧ (m ((pub 0).val+40)).val=width
  /-- Physical descriptor pointer and the uniform machine word width. -/
  words : (m ((pub 0).val+44)).val=post.descriptors ∧ (m ((pub 0).val+101)).val=w

/-- Build the actual allocator inputs at the end of selected cube ID generation and
operand writing, with every common bit retained from the physically supplied old
tape and every fresh-bank inequality derived from the fixed reservation. -/
theorem SelectedSeed.alignedInput {w : ℕ} (post : AfterTasks) (pub : Arg → Word w) (m mt : Memory w)
    (raw dim teams team width : ℕ) (os : List Operand) (xs : List (List Bool))
    (seed : SelectedSeed post pub m raw dim teams team width)
    (preserved : ∀ k,k<post.start → k≠(pub 0).val+35 → mt k=m k)
    (frame : (pub 0).val+101<post.start) (rawLo : (pub 0).val+45 ≤ raw)
    (rawHi : raw+(teams*dim)*width ≤ post.start)
    (room : post.localBase+dim+teams*dim+dim+dim+1+dim*w<2^w)
    (validTeam : team<teams) (fitTeams : teams<2^w) (widthFit : width ≤ w) (wpos : 0<w)
    (operands : supplied mt post.fresh post.descriptors os) (count : (mt ((pub 0).val+35)).val=os.length)
    (capacity : os.length ≤ post.bound.operands)
    (separated : ∀ k, operandReads post.descriptors os k → outsidePointers (pub 0).val k ∧ k≠(pub 0).val+34)
    (coords : ∀ o∈os,o.pair.1<dim)
    (sums : ∀ c<dim,(post.arenaFor os.length raw dim teams team width).localRow os c<2^w)
    (rawData : DiagonalTallyBits.WordsAt m raw xs) (length : xs.length=teams*dim) (sizes : ∀ b∈xs,b.length=width) :
    AlignedAllocationInput (post.arenaFor os.length raw dim teams team width) pub mt os xs post.descriptors := by
  have read (i : ℕ) (lo : i ≤ 101) (ne : i≠35) : mt ((pub 0).val+i)=m ((pub 0).val+i) :=
    preserved _ (by omega) (by omega)
  have before : post.start ≤ post.fresh := by
    rw [post.footprint]; omega
  have localBefore : post.fresh ≤ post.localBase := Nat.le_add_right ..
  have fit := post.arena_fits (frame:=(pub 0).val) (raw:=raw) (dim:=dim) (teams:=teams) (team:=team) (width:=width) (w:=w) capacity (by omega) (by omega) room validTeam fitTeams widthFit wpos
  refine ⟨post.aligned_seed pub mt raw dim teams team width os.length capacity ?_ ?_ count ?_ ?_ ?_ ?_ ?_ ?_,
    fit,by omega,supplied_mono _ (post.arena_lower capacity raw dim teams team width) _ _ operands,
    separated,?_,rfl,coords,sums,?_,length,sizes⟩
  · rw [read 33 (by decide) (by decide)]; exact seed.dimensions.1
  · rw [read 34 (by decide) (by decide)]; exact seed.dimensions.2
  · rw [read 36 (by decide) (by decide)]; exact seed.common.1
  · rw [read 38 (by decide) (by decide)]; exact seed.common.2.1
  · rw [read 39 (by decide) (by decide)]; exact seed.common.2.2.1
  · rw [read 40 (by decide) (by decide)]; exact seed.common.2.2.2
  · rw [read 44 (by decide) (by decide)]; exact seed.words.1
  · rw [read 101 (by decide) (by decide)]; exact seed.words.2
  · intro k lo _
    change raw ≤ k at lo
    unfold outsidePointers
    omega
  · apply DiagonalTallyBits.words_congr _ _ raw width _ rawData sizes
    intro k lo hi
    rw [length] at hi
    exact preserved k (by omega) (by omega)

/-- Every accepting linked native suffix verifies the actual row, even if the
common-claim tape was chosen arbitrarily. The initial selected-operand run is
unique on its original physical memory and contains no private guesses. -/
theorem signedFinish_sound {w : ℕ} (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s u : Bank w) (m mu : Memory w) (earlier : List (TeamRAM.Event w)) (os : List Operand) (xs : List (List Bool))
    (p : ℕ) (prepared : Runs pub mac (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
      s m earlier u mu) (input : AlignedAllocationInput a pub mu os xs p)
    {es t mt} (run : Runs pub mac (Evaluator.finishExpansion Evaluator.signedOccurrences) s m es t mt) :
    ∀ c<a.dim,word w (a.localRow os c)=claimWord a.frame xs a.team c := by
  obtain ⟨v,mv,_,_,_,ids,tail⟩ := Runs.seq_iff.mp (signedFinish_split.mp run)
  obtain ⟨_,rfl,rfl⟩ := ids.unique_of_deterministic (by decide) prepared
  exact alignedAllocateAndEvaluate_sound a pub mac _ _ os xs p input tail

/-- Conversely, the true broadcast produces every bit of the summed natural row at
the fixed physical query location in the evaluator's linked program. -/
theorem signedFinish_runs {w : ℕ} (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s u : Bank w) (m mu : Memory w) (earlier : List (TeamRAM.Event w)) (os : List Operand) (p budget : ℕ)
    (rows : Fin a.teams → Fin a.dim → ℕ)
    (prepared : Runs pub mac (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
      s m earlier u mu) (cost : traceCost earlier ≤ budget) (input : AlignedAllocationInput a pub mu os (broadcast a.width rows) p)
    (localCounts : ∀ c, a.localRow os c.val=rows ⟨a.team,input.fit.team⟩ c)
    (rowFit : ∀ i c,rows i c<2^a.width) (sumFit : ∀ c, ∑ i, rows i c<2^w) :
    ∃ es t mt,Runs pub mac (Evaluator.finishExpansion Evaluator.signedOccurrences) s m es t mt ∧
      traceCost es ≤ budget+(alignTallies.slots+allocateTallies.slots+a.work w os) ∧
      (∀ e∈es,e.choices=[] ∧ e.sign=.plus ∧ e.action.extra=0) ∧
      ∀ c : Fin a.dim,∀ j<w,mt ((a.bitFrame w).dst+(c.val*w+j))=word w (((∑ i,rows i c).testBit j).toNat) := by
  obtain ⟨last,t,mt,run,clock,_,output⟩ := alignedAllocateAndEvaluate_natural_runs a pub mac u mu os p rows
    input.seed input.fit input.frameFit input.operands input.operandsDisjoint input.broadcastDisjoint input.count input.coords
    input.raw localCounts rowFit sumFit
  have full := signedFinish_split.mpr (prepared.seq run)
  refine ⟨_,t,mt,full,?_,ordinary_run (by decide) full,output⟩
  rw [show traceCost (earlier++last)=traceCost earlier+traceCost last from VPVNP.RAMBuckets.cost_append ..]
  exact Nat.add_le_add cost clock

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedReaderKeepFinish
section
/-! # Reader fields survive the full aligned native subtotal calculation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyMaterialize




variable {w : ℕ}

private theorem serialize_before (dst : ℕ) (bits : ℕ → Bool) (m : Memory w) (i n x : ℕ) (low : x<dst) :
    DiagonalTallyUnpack.writeSlice dst bits m i n x=m x := by
  induction n generalizing m i with
  | zero => rfl
  | succ n ih => rw [DiagonalTallyUnpack.writeSlice,ih,Function.update_of_ne (by omega)]

/-- Materialization and all four tally passes preserve the whole lower region
of the genuine dynamic tally allocation, even on an arbitrary accepting claim. -/
theorem evaluateTallies_before_fresh (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (os : List Operand) (xs : List (List Bool)) (p : ℕ)
    (h : a.Source pub m os xs p) {es t mt} (run : Runs pub mac evaluateTallies s m es t mt) {x : ℕ}
    (low : x<a.fresh) : mt x=m x := by
  obtain ⟨u,mu,_,_,_,prepared,comp⟩ := Runs.seq_iff.mp run
  obtain ⟨_,v,prep,_⟩ := Arena.prepare_runs a pub mac s m os xs p h
  obtain ⟨_,rfl,rfl⟩ := prepared.unique_of_deterministic (by decide) prep
  let initial := a.initialized m os
  let g := a.bitFrame w
  let rs := os.map Operand.pair
  have hi := a.input pub m os xs p h.fits h.directory h.operands h.count h.coords h.sums h.raw h.number h.lengths
  have matched := complete_sound pub mac u initial a.frame rs xs hi comp
  obtain ⟨_,v,st,_,_⟩ := stage_runs pub mac u initial a.frame rs xs hi matched
  obtain ⟨v',mv,_,_,_,first,rest⟩ := Runs.seq_iff.mp comp
  obtain ⟨_,rfl,rfl⟩ := first.unique_of_deterministic (by decide) st
  let bank := resultBank a.frame rs xs initial
  have dir := a.finalFrame pub m os xs h.fits h.bitsDirectory hi
  have span := h.fits.dir
  have bound : (pub 0).val+43 < 2^w := by
    have z : a.fresh+2*a.count<2^w := h.fits.frameFit.2.2.1
    omega
  obtain ⟨_,q,load,_,hl,zero⟩ := serializeSetup_runs pub mac v' bank g a.dim dir h.fits.bitFit bound
  obtain ⟨_,z,unpacked,_,_,_⟩ := DiagonalTallyUnpack.unpack_runs pub mac g q bank 0 g.total h.fits.bitFit hl zero (Nat.zero_add _)
  obtain ⟨_,_,hm⟩ := rest.unique_of_deterministic (by decide) (load.seq unpacked)
  rw [hm,serialize_before]
  · change resultBank a.frame rs xs initial x = m x
    have l : x < a.frame.localBase := by change x < a.fresh+2*a.count; omega
    have c : x < a.frame.claims := by change x < a.fresh+2*a.count+a.dim; omega
    have t : x < a.frame.totals := by change x < a.fresh+2*a.count+a.dim+a.teams*a.dim+a.dim; omega
    rw [resultBank,total_outside _ _ _ _ _ _ (Or.inl (by simpa only [Nat.add_zero] using t)),
      DiagonalTallyBits.outputMemory_outside _ _ _ _ (Or.inl c),
      scatter_outside initial a.frame.localBase a.frame.dim x rs hi.coords (Or.inl l)]
    exact a.initialized_before m os x low
  · change x < a.fresh+2*a.count+a.dim+a.teams*a.dim+a.dim+a.dim+1; omega

/-- The dynamic aligner and allocator touch only their dedicated directory
words before the tally arena. The complete accepting suffix keeps every
other earlier word. -/
theorem aligned_before_fresh (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (os : List Operand) (xs : List (List Bool)) (p : ℕ)
    (h : AlignedAllocationInput a pub m os xs p) {es t mt} (run : Runs pub mac alignedAllocateAndEvaluate s m es t mt)
    {x : ℕ} (low : x<a.fresh) (away : outsidePointers (pub 0).val x) (ptr : x ≠ (pub 0).val+34) :
    mt x=m x := by
  obtain ⟨v,mv,_,_,_,align,tail⟩ := Runs.seq_iff.mp run
  obtain ⟨_,u,mu,first,_,image,_⟩ := alignTallies_runs pub mac s m _ _ h.seed.2.1 h.seed.2.2.1
    (by have := h.frameFit; omega) (Nat.le_add_left _ _)
  obtain ⟨_,rfl,rfl⟩ := align.unique_of_deterministic (by decide) first
  change readings mv=Function.update (readings m) ((pub 0).val+34) (a.fresh+2*a.count-2*a.count) at image
  rw [Nat.add_sub_cancel] at image
  have src := h.after_align image
  obtain ⟨q,mq,_,_,_,alloc,rest⟩ := Runs.seq_iff.mp tail
  obtain ⟨_,_,_,install,_,mem,dir,out,op⟩ := allocateTallies_runs a pub mac v mv p src.seed src.fit src.frameFit
  obtain ⟨_,rfl,rfl⟩ := alloc.unique_of_deterministic (by decide) install
  have data := a.source_after_allocation pub mv mq os xs p src.fit mem dir out op src.operands src.operandsDisjoint
    src.broadcastDisjoint src.count src.coords src.sums src.raw src.number src.lengths
  rw [evaluateTallies_before_fresh a pub mac q mq os xs p data rest low]
  apply Fin.ext
  change readings mq x = readings m x
  rw [mem,a.installed_outside _ _ _ _ away,image,Function.update_of_ne ptr]

/-- The selected-ID producer preserves all earlier words except its dynamic count.
Combined with aligned allocation and serialization, the actual signed suffix
preserves each of the four reader regions. -/
theorem signedFinish_readerKept (A : TeamContraction.ProcessorSlots.StartupArena)
    (entries pins : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (a : Arena) (s u : Bank w) (boot pinMem m mu : Memory w) (earlier : List (TeamRAM.Event w))
    (os : List Operand) (xs : List (List Bool)) (p cut : ℕ)
    (first : Runs pub mac (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
      s m earlier u mu) (selected : ∀ x < cut, x ≠ (pub 0).val+35 → mu x=m x)
    (input : AlignedAllocationInput a pub mu os xs p) {es t mt}
    (run : Runs pub mac (Evaluator.finishExpansion Evaluator.signedOccurrences) s m es t mt)
    (frame : (pub 0).val=A.frame) (packet : entries*w ≤ A.copied) (index : pins ≤ A.count)
    (safe : A.next ≤ cut ∧ A.next ≤ a.fresh) (before : ReaderKept A entries pins boot pinMem m) :
    ReaderKept A entries pins boot pinMem mt := by
  obtain ⟨q,mq,_,_,_,r,tail⟩ := Runs.seq_iff.mp (signedFinish_split.mp run)
  obtain ⟨_,rfl,rfl⟩ := r.unique_of_deterministic (by decide) first
  apply before.advance
  intro x hx
  have lo := hx.below packet index
  have ne (k : ℕ) (hk : k < 112) (other : k ∉ readerControls) : x ≠ (pub 0).val+k :=
    frame ▸ hx.ne_field hk other
  exact (aligned_before_fresh a pub mac q mq os xs p input tail (lo.trans_le safe.2)
    ⟨ne 32 (by decide) (by decide),ne 37 (by decide) (by decide),ne 41 (by decide) (by decide),
     ne 42 (by decide) (by decide),ne 43 (by decide) (by decide)⟩ (ne 34 (by decide) (by decide))).trans
    (selected _ (lo.trans_le safe.1) (ne 35 (by decide) (by decide)))

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalSignedFinish
section
/-! # Physical path exponents and scalar multiplicities in the linked signed evaluator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open VPVNP.BurstRAM Crossing Diagonal Diagonal.CellEntries DiagonalTallyRAM DiagonalTallyAllocation
open DiagonalTallyMaterialize DiagonalTallyCellReports RoutingISA DiagonalResidueRAM
open scoped BigOperators Classical

variable {l : ReportLayout} {n d blocks b h K s D B T w : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell] {N : Network D P bits} {cell : N.Site → Cell}
variable (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
    (tags : N.Tables (Entry (Fin l.parameters) (Fin l.gadgets))) (x : Ports bits)
    (pos : Packet n d blocks → TableEntry n b h K s → Fin l.gadgets)
    (words : PowerWords (Fin T) (Fin l.parameters) (Fin l.gadgets) B N tags)
    (label : Cell → Label (n+1) d) (team : Fin d → Fin T) (a : Path N cell n d blocks b h K s) (t : Fin T)
    (o : Orders tags words label team a t)
    (uses : PowerSlot (Fin T) (Fin l.parameters) B → UseRead)
    (cells : ∀ c : Cell, CellRead {v : N.Site // cell v = c} l.gadgets)
    (packets : Packet n d blocks × Vertex (n+1) → PacketRead)
    (reports : Cell → ReportCell l)

include packets in
/-- Starting with the real selected-ID and descriptor scan, the full post-cell stage
of the linked native evaluator writes the precise parameter powers and gadget counts
of this same path. Repeated selected IDs and zero-valued scalar positions contribute
their full multiplicity. The serialized output address is length-only. -/
theorem signedFinish_physical (post : AfterTasks) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (state bank : Bank w) (mem selected : Memory w) (es : List (TeamRAM.Event w))
    (q : ReportCursor) (raw width trueAddr budget : ℕ)
    (prepared : Runs pub mac (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
      state mem es bank selected) (clock : traceCost es ≤ budget)
    (seed : SelectedSeed post pub mem raw (l.parameters+l.gadgets) T t.val width)
    (kept : ∀ k,k<post.start → k≠(pub 0).val+35 → selected k=mem k)
    (frame : (pub 0).val+101<post.start) (rawLo : (pub 0).val+45 ≤ raw)
    (rawHi : raw+(T*(l.parameters+l.gadgets))*width ≤ post.start)
    (room : post.localBase+(l.parameters+l.gadgets)+T*(l.parameters+l.gadgets)+
      (l.parameters+l.gadgets)+(l.parameters+l.gadgets)+1+(l.parameters+l.gadgets)*w<2^w)
    (teamsFit : T<2^w) (widthFit : width ≤ w) (wpos : 0<w)
    (useBit : ∀ i, (uses i).bit=words.localUse (pathEdges slot a) (fun _ p => x p.val) i.1 i.2.1 i.2.2)
    (siteID : ∀ c (v : {v : N.Site // cell v=c}) g, (((cells c).observed v).filterMap Prod.snd).count g.val=
      (counters (tags v.val (pathEdges slot a v.val) (fun p => x p.val))).2 g)
    (source : UseOccurrence (teamReports tags words label team a t o reports) ≃
      {i // routedPowerOwner tags words label team a i=t})
    (align : ∀ u, let i := (source u).val
      occurrencePair (teamReports tags words label team a t o reports) u =
        (i.2.1.val,if (uses i).bit then 2^i.2.2.val else 0))
    (fields : ∀ c,(cells c).directory.reportedCounts =
      countFields ((reports c).privateWires+(reports c).supplied) l.gadgets l.countWidth)
    (digits : ∀ c g j,(reports c).counts g j=
      (cells c).bank ((reports c).privateWires+(reports c).supplied+g.val*l.countWidth+j.val)) :
    let cs := teamReports tags words label team a t o reports
    let earlier := cellOperands cs q
    let f := post.suffixFrame earlier.length o.nVertex l.zeroAddr l.parameters
    let ids := fun i => (pathPacketID pos a (o.vertices i).val).val
    let os := earlier++f.packetOperands (pub 0).val trueAddr ids
    let ar := post.arenaFor os.length raw (l.parameters+l.gadgets) T t.val width
    let rows := physicalRow slot tags x pos words label team a
    supplied selected post.fresh post.descriptors os → (selected ((pub 0).val+35)).val=os.length →
    os.length ≤ post.bound.operands →
    (∀ k,operandReads post.descriptors os k → outsidePointers (pub 0).val k ∧ k≠(pub 0).val+34) →
    DiagonalTallyBits.WordsAt mem raw (DiagonalTallyRAM.broadcast width rows) →
    (∀ i j,rows i j<2^width) → (∀ c, ∑ i,rows i c<2^w) →
    ∃ fs z mz, Runs pub mac (Evaluator.finishExpansion Evaluator.signedOccurrences) state mem fs z mz ∧
      traceCost fs ≤ budget+(alignTallies.slots+allocateTallies.slots+ar.work w os) ∧
      (∀ e∈fs,e.choices=[] ∧ e.sign=.plus ∧ e.action.extra=0) ∧
      ∀ c : Fin (l.parameters+l.gadgets),∀ j<w,
        mz (post.localBase+(l.parameters+l.gadgets)+T*(l.parameters+l.gadgets)+
          (l.parameters+l.gadgets)+(l.parameters+l.gadgets)+1+(c.val*w+j)) =
        word w (((∑ i : Fin T,tallyRow (pathTally slot tags x pos words label team a) i c).testBit j).toNat) := by
  intro cs earlier f ids os ar rows suppliedRows count cap sep rawBits rowFit sumFit
  let item (i : Fin o.nVertex) := packetOperand l.parameters (post.ids+i.val) l.zeroAddr ((pub 0).val+82) trueAddr (ids i)
  have perm : (os.map Operand.pair).Perm ((operands tags pos words label team a t o uses cells packets).map Operand.pair) :=
    emittedPairs_perm tags pos words label team a t o uses cells packets reports q item source align fields digits
      (fun _ => packetOperand_pair ..)
  have correct (c : Fin (l.parameters+l.gadgets)) : ar.localRow os c.val=rows t c :=
    (increment_pair_perm perm ar.frame.localBase c.val).trans
      (increment_eq_row slot tags x pos words label team a t o uses cells packets ar.frame.localBase c useBit siteID)
  have coords (op : Operand) (hm : op∈os) : op.pair.1<l.parameters+l.gadgets := by
    obtain ⟨other,ho,eq⟩ := List.mem_map.mp (perm.mem_iff.mp (List.mem_map.mpr ⟨op,hm,rfl⟩))
    rw [←eq]
    exact operands_coordinates tags pos words label team a t o uses cells packets other ho
  have sums (c : ℕ) (hc : c<l.parameters+l.gadgets) : ar.localRow os c<2^w :=
    (correct ⟨c,hc⟩) ▸ (rowFit t ⟨c,hc⟩).trans_le (Nat.pow_le_pow_right (by decide) widthFit)
  have input := seed.alignedInput post pub mem selected raw _ T t.val width os _ kept frame rawLo rawHi room
    t.isLt teamsFit widthFit wpos suppliedRows count cap sep coords sums rawBits (by simp [DiagonalTallyRAM.broadcast])
    (by intro bs hb; obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hb; exact length_wordBits _)
  obtain ⟨fs,z,mz,run,cost,positive,data⟩ := signedFinish_runs ar pub mac state bank mem selected es os
    post.descriptors budget rows prepared clock input (fun c => correct c) rowFit sumFit
  refine ⟨fs,z,mz,run,cost,positive,fun c j hj => ?_⟩
  have actual := data c j hj
  have dst : (ar.bitFrame w).dst = post.localBase+(l.parameters+l.gadgets)+T*(l.parameters+l.gadgets)+
      (l.parameters+l.gadgets)+(l.parameters+l.gadgets)+1 := (post.fixed_outputs cap raw _ T t.val width w).2.2.2
  rw [dst] at actual
  exact actual.trans (congrArg (fun u : ℕ => word w (u.testBit j).toNat)
    (sum_physicalRow slot tags x pos words label team a c))

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalSignedClaim
section
/-! # Inverting an arbitrary common claim at the physical signed native tail -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open VPVNP.BurstRAM Crossing Diagonal Diagonal.CellEntries DiagonalTallyRAM DiagonalTallyAllocation
open DiagonalTallyMaterialize DiagonalTallyCellReports RoutingISA
open scoped BigOperators Classical

variable {n d blocks b h K s D B T H U w : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable {N : Network D P bits} {cell : N.Site → Cell}
variable (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (tags : N.Tables (Entry (Fin H) (Fin U)))
    (x : Ports bits) (pos : Packet n d blocks → TableEntry n b h K s → Fin U)
    (words : PowerWords (Fin T) (Fin H) (Fin U) B N tags)
    (label : Cell → Label (n+1) d) (team : Fin d → Fin T) (a : Path N cell n d blocks b h K s) (t : Fin T)
    (o : Orders tags words label team a t) (uses : PowerSlot (Fin T) (Fin H) B → UseRead)
    (cells : ∀ c : Cell, CellRead {v : N.Site // cell v=c} U)
    (packets : Packet n d blocks × Vertex (n+1) → PacketRead)

/-- On an arbitrary returning selected-operand prefix, the checked cell and packet
observations recover the actual local row of the physical path. The common tape can
still contain any claimed bits. This provides the concrete allocator inputs for the
all-team inversion of the common broadcast. -/
theorem signedClaim_source (post : AfterTasks) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (state bank : Bank w) (mem selected : Memory w) (es : List (TeamRAM.Event w))
    (raw width : ℕ) (os : List Operand) (xs : List (List Bool))
    (prepared : Runs pub mac (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
      state mem es bank selected)
    (seed : SelectedSeed post pub mem raw (H+U) T t.val width)
    (kept : ∀ k,k<post.start → k≠(pub 0).val+35 → selected k=mem k)
    (frame : (pub 0).val+101<post.start) (rawLo : (pub 0).val+45 ≤ raw) (rawHi : raw+T*(H+U)*width ≤ post.start)
    (room : post.localBase+(H+U)+T*(H+U)+(H+U)+(H+U)+1+(H+U)*w<2^w)
    (teamsFit : T<2^w) (widthFit : width ≤ w) (wpos : 0<w)
    (suppliedRows : supplied selected post.fresh post.descriptors os) (count : (selected ((pub 0).val+35)).val=os.length)
    (capacity : os.length ≤ post.bound.operands)
    (sep : ∀ k,operandReads post.descriptors os k → outsidePointers (pub 0).val k ∧ k≠(pub 0).val+34)
    (rawBits : DiagonalTallyBits.WordsAt mem raw xs) (size : xs.length=T*(H+U)) (widths : ∀ v∈xs,v.length=width)
    (perm : (os.map Operand.pair).Perm ((operands tags pos words label team a t o uses cells packets).map Operand.pair))
    (useBit : ∀ i,(uses i).bit=words.localUse (pathEdges slot a) (fun _ p => x p.val) i.1 i.2.1 i.2.2)
    (siteID : ∀ c (v : {v : N.Site // cell v=c}) g, (((cells c).observed v).filterMap Prod.snd).count g.val=
      (counters (tags v.val (pathEdges slot a v.val) (fun p => x p.val))).2 g)
    (bounded : ∀ j,physicalRow slot tags x pos words label team a t j<2^w)
    {fs u mu} (returned : Runs pub mac (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
      state mem fs u mu) :
    let ar := post.arenaFor os.length raw (H+U) T t.val width
    AlignedAllocationInput ar pub mu os xs post.descriptors ∧
      ∀ c : Fin (H+U), ar.localRow os c.val=physicalRow slot tags x pos words label team a t c := by
  intro ar
  obtain ⟨_,_,same⟩ := returned.unique_of_deterministic (by decide) prepared
  rw [same]
  have actual (c : Fin (H+U)) : ar.localRow os c.val=physicalRow slot tags x pos words label team a t c :=
    (increment_pair_perm perm ar.frame.localBase c.val).trans
      (increment_eq_row slot tags x pos words label team a t o uses cells packets ar.frame.localBase c useBit siteID)
  refine ⟨seed.alignedInput post pub mem selected raw (H+U) T t.val width os xs kept frame rawLo rawHi room t.isLt
    teamsFit widthFit wpos suppliedRows count capacity sep ?_ (fun c hc => (actual ⟨c,hc⟩) ▸ bounded ⟨c,hc⟩) rawBits size widths,actual⟩
  intro op hm
  obtain ⟨other,ho,eq⟩ := List.mem_map.mp (perm.mem_iff.mp (List.mem_map.mpr ⟨op,hm,rfl⟩))
  rw [←eq]
  exact operands_coordinates tags pos words label team a t o uses cells packets other ho

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyAllocatedTaskSource
section
/-! # Persistent report operands through the actual signed-task allocation and calls -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM DiagonalTallyAllocation DiagonalTallyCellReports DiagonalTallyMaterialize
open CellPacket.Supplement.Batch TypedTaskBuilder

/-- The actual zero and one literal addresses are the first two words after the last
host bank. Both precede every pre-task header, counter and supplement. -/
theorem Layout.literal_bounds (a : Layout) :
    a.cube.cellBank+a.cube.cells*a.cube.cellStride=a.cube.stop ∧ a.cube.stop+1<a.before.start := by
  refine ⟨rfl,?_⟩
  apply lt_of_lt_of_le _ a.constants_le_before
  simp only [CubeConstants.arenaEnd,CubeConstants.idBase]
  omega

/-- The three-word global calls and seven-word compact tasks begin above the merged
counters. The last burst window ends exactly at the post-task partition. -/
theorem Layout.task_bounds (a : Layout) (team frame offsets control : ℕ) :
    let task := a.tasks team frame offsets control
    a.before.merged ≤ task.calls ∧ a.before.merged ≤ task.tasks ∧
      task.bursts+task.burstStride*task.cells=a.after.start ∧ task.frame=frame := by
  have e : a.before.merged ≤ a.before.limit := by
    simp only [BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges,BeforeTasks.six,BeforeTasks.four]; omega
  exact ⟨e,e.trans (Nat.le_add_right ..),rfl,rfl⟩

/-- The native producer's exclusive descriptor endpoint is the actual sorted stop
marker. Its four reserved triples start exactly twelve words earlier, and the
merged-count output is indexed by the same global cell as the true task row. -/
theorem produced_addresses {Site : Type} {w : ℕ} (rows : CellControlRows.Layout)
    (mem : ℕ → ℕ) (p : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (room : rows.toLayout.Room mem w) {i : ℕ} (hi : i < rows.before mem rows.cells)
    (span : ∀ c < rows.cells, mem (rows.sorted+rows.padded+(rows.stops+c))-mem (rows.sorted+rows.padded+c)-1 =
      3*((p c).parts.length+3)) :
    let c := globalCell rows.toLayout mem i
    let o := produced rows mem p geom extra i
    o.layout.merged=rows.merged+c ∧ o.layout.tail+12=rows.sorted+mem (rows.sorted+rows.padded+(rows.stops+c)) ∧
      o.layout.tail+12 < rows.sorted+rows.padded ∧ rows.sorted ≤ o.layout.tail := by
  intro c o
  have cn : c < rows.cells := (global_spec rows.toLayout mem hi).1
  have len := span c cn
  have atLeast : 1 ≤ (p c).parts.length := by simp [CellPacket.Placed.parts,CellSparse.Packet.Source.plan]
  have rank := (room.ranks c cn).2
  change mem (rows.sorted+rows.padded+(rows.stops+c)) < rows.padded at rank
  change rows.merged+c=rows.merged+c ∧
    rows.sorted+mem (rows.sorted+rows.padded+(rows.stops+c))-12+12=_ ∧
    rows.sorted+mem (rows.sorted+rows.padded+(rows.stops+c))-12+12<_ ∧
    rows.sorted ≤ rows.sorted+mem (rows.sorted+rows.padded+(rows.stops+c))-12
  omega

/-- The concrete producer's merged-count word and all twelve patched descriptor
words are outside the persistent cell operands. Frame 14 and 15 also survive both
prepasses, so the subsequent signed call run uses its real, bounded global directory. -/
theorem Layout.supplied_after_calls {w : ℕ} {Site : Type} (a : Layout) (team frame offsets control : ℕ)
    (banks : CellBanks.Layout) (rows : CellControlRows.Layout) (l : ReportLayout) (cs : List (ReportCell l)) (q : ReportCursor)
    (alloc : ReportAllocation a.before a.after banks l cs q) (taskLayout : rows.toLayout=a.tasks team frame offsets control)
    (reportFrame : l.frame=frame) (reportZero : l.zeroAddr=a.cube.stop)
    (bankStart : banks.bankStart=a.cube.cellBank) (bankCount : banks.cells=a.cube.cells)
    (bankStride : banks.stride=a.cube.cellStride) (merged : rows.merged=a.before.merged)
    (sortedLo : rows.frame+16 ≤ rows.sorted) (sortedHi : rows.sorted+rows.padded ≤ banks.bankStart)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (fp : (pub 0).val=rows.frame)
    (m m₁ : Memory w) (p : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (room : rows.toLayout.Room (readings m) w) (fields : rows.toLayout.Fields (readings m))
    (published : readings m₁=rows.toLayout.published (readings m))
    (span : ∀ c < rows.cells, readings m (rows.sorted+rows.padded+(rows.stops+c))-readings m (rows.sorted+rows.padded+c)-1 =
      3*((p c).parts.length+3))
    (old : supplied m (cellEnd cs q) q.descriptors (cellOperands cs q)) :
    let owned := produced rows (readings m) p geom extra
    let count := rows.before (readings m) rows.cells
    let patched := written m₁ (fun i => (owned i).cell) count
    let mt := TypedBatch.written patched (fun i => (owned i).typed) count
    rows.toLayout.Arenas (readings m) w (fun i => (owned i).typed) →
      ∀ {s es t mf}, Runs pub mac callOwnedCells s mt es t mf →
        supplied mf (cellEnd cs q) q.descriptors (cellOperands cs q) := by
  intro owned count patched mt ar s es t mf run
  have bounds := a.task_bounds team frame offsets control
  rw [←taskLayout] at bounds
  have frameEq : rows.frame=l.frame := bounds.2.2.2.trans reportFrame.symm
  have cellEq : rows.cells=a.cube.cells := by
    rw [taskLayout]
    rfl
  have below := a.literal_bounds
  have oldLo : banks.bankStart+banks.cells*banks.stride ≤ l.zeroAddr := by
    rw [reportZero,bankStart,bankCount,bankStride,below.1]
  have oldHi : l.zeroAddr<a.before.start := by rw [reportZero]; omega
  have head := alloc.frameBefore
  have bank := alloc.bankBefore
  have lower : a.before.start ≤ a.before.merged := by
    simp only [BeforeTasks.merged,BeforeTasks.counters,BeforeTasks.supplement,BeforeTasks.tailWidths]; omega
  have mergedEnd : a.before.merged+a.before.bound.cells ≤ a.before.limit := by
    simp only [BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges,BeforeTasks.six,BeforeTasks.four]; omega
  have post := alloc.preBefore
  have bankCells := alloc.bankCells
  have addresses (i : ℕ) (hi : i < count) := produced_addresses rows (readings m) p geom extra room hi span
  have fix (j : ℕ) (hj : j<16) : mt ((pub 0).val+j)=m₁ ((pub 0).val+j) := by
    let z := (pub 0).val+j
    have limit : z<rows.calls := by have h := room.outputs.1; change rows.frame+112 ≤ rows.calls at h; dsimp [z]; omega
    have scr : z<rows.scratch := by have h := ar.calls; change rows.calls+3*rows.cells ≤ rows.scratch at h; omega
    have hp : patched z=m₁ z := preserve m₁ _ (i:=0) (Nat.zero_le count) z (fun k _ hk => by
      obtain ⟨mrg,_,_,tail⟩ := addresses k hk
      change z≠(owned k).layout.merged ∧ (z<(owned k).layout.tail ∨ (owned k).layout.tail+12 ≤ z)
      change (owned k).layout.merged=rows.merged+_ at mrg
      change rows.sorted ≤ (owned k).layout.tail at tail
      rw [merged] at mrg
      dsimp only [z]
      omega)
    have ht : mt z=patched z := TypedBatch.preserve patched _ (i:=0) (Nat.zero_le count) z
      (fun k _ hk => TypedTaskBuilder.below rows.toLayout (readings m) ar hk scr (.inl limit))
    exact ht.trans hp
  have frameAfter : CellDispatch.Frame.ofMemory pub mt=CellDispatch.Frame.ofMemory pub m₁ := by
    simp only [CellDispatch.Frame.ofMemory,show mt (pub 0).val=m₁ (pub 0).val from fix 0 (by decide),
      fix 14 (by decide),fix 15 (by decide)]
  have actual := dispatch_frame rows.toLayout (readings m) pub m₁ fp fields room published
  have fr := room.frame
  have callRoom := room.calls
  refine alloc.supplied_after_calls pub mac m m₁ rows.toLayout owned oldLo oldHi old published ar
    bounds.1 bounds.2.1 bounds.2.2.1.le frameEq ?_ (by rw [fp]; omega) ?_ run
  · intro i hi
    obtain ⟨eqn,_,cap,_⟩ := addresses i hi
    have hc := (global_spec rows.toLayout (readings m) hi).1
    change globalCell rows.toLayout (readings m) i < rows.cells at hc
    change (owned i).layout.merged=rows.merged+globalCell rows.toLayout (readings m) i at eqn
    rw [merged] at eqn
    exact ⟨by omega,by omega,cap.le.trans sortedHi⟩
  · change (CellDispatch.Frame.ofMemory pub mt).base+3*(CellDispatch.Frame.ofMemory pub mt).count ≤ 2^w
    rw [frameAfter,actual]
    exact callRoom.le

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeSupplementWords
section
/-! # The delivered host and report bits through the typed producer and descriptor patches -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM CellPacket.Supplement.Batch TypedTaskBuilder

/-- Each raw word of the live host-bank interval, including its already written report
tail, survives both the seven-word task producer and the native supplemental patch loop.
The reserved descriptor positions lie below the host bank and the merged counters,
compact task table and call directory lie above it. -/
theorem supplement_cell_word {w : ℕ} {Site : Type} (rows : CellControlRows.Layout)
    (old next : Memory w) (placed : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ)
    (extra : ℕ → List CellSparse.Record) (room : rows.toLayout.Room (readings old) w)
    (image : readings next=rows.toLayout.published (readings old))
    (span : ∀ c < rows.cells, readings old (rows.sorted+rows.padded+(rows.stops+c))-readings old (rows.sorted+rows.padded+c)-1 =
      3*((placed c).parts.length+3))
    (bank stop : ℕ) (lo : rows.sorted+rows.padded ≤ bank ∧ rows.frame+91 ≤ bank)
    (hi : stop ≤ rows.merged ∧ stop ≤ rows.tasks ∧ stop ≤ rows.calls)
    {addr : ℕ} (mem : bank ≤ addr ∧ addr < stop) :
    let owned := produced rows (readings old) placed geom extra
    let count := rows.before (readings old) rows.cells
    written next (fun i => (owned i).cell) count addr = old addr := by
  intro owned count
  apply (preserve next _ (i:=0) (Nat.zero_le count) addr ?_).trans
  · apply Fin.ext
    change readings next addr = readings old addr
    rw [image,task_published_outside]
    change ¬((rows.tasks ≤ addr ∧ addr < _) ∨ (∃ c < rows.cells,addr=rows.calls+3*c) ∨ addr=rows.frame+90)
    rintro (⟨_,_⟩|⟨c,_,_⟩|_) <;> omega
  · intro i _ ix
    obtain ⟨merged,_,tail,_⟩ := produced_addresses rows (readings old) placed geom extra room ix span
    change (owned i).layout.merged=rows.merged+_ at merged
    change (owned i).layout.tail+12 < rows.sorted+rows.padded at tail
    change addr ≠ (owned i).layout.merged ∧ (_ ∨ (owned i).layout.tail+12 ≤ addr)
    exact ⟨by omega,Or.inr (by omega)⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockMergeRanges
section
/-! # Source protection for the native supplemental patches

Each compact task rewrites the final four descriptor triples of its own sorted
section and one merged count indexed by its global cell. The earlier public
words, opaque private boxes, report output, and seven-word task table occupy
separate ranges of the signed allocation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellPacket CellSparse CellSparse.Packet CellPacket.Supplement CellPacket.Supplement.Batch
open DiagonalTallyAllocation TypedTaskBuilder

/-- The addresses reserved by the pre-task arena for the supplemental records,
counters and four-word rows used by the descriptor patcher. -/
structure MergeArena (l : CellControlRows.Layout) : Prop where
  sorted : l.sorted+l.padded ≤ l.supplemental
  supplement : l.supplemental+l.stride*l.cells ≤ l.counters
  counters : l.counters+2*l.cells ≤ l.merged
  four : l.merged+l.cells ≤ l.four
  tasks : l.merged+l.cells ≤ l.tasks

/-- The allocated pre-task partition supplies these bounds even when an
owned cell uses its entire supplemental stride. -/
theorem MergeArena.of_before (l : CellControlRows.Layout) (pre : BeforeTasks)
    (cells : l.cells≤pre.bound.cells) (supplement : l.supplemental=pre.supplement)
    (stride : l.stride=pre.bound.supplementStride) (counts : l.counters=pre.counters)
    (merged : l.merged=pre.merged) (four : l.four=pre.four)
    (sort : l.sorted+l.padded ≤ pre.start) (tasks : pre.limit ≤ l.tasks) : MergeArena l := by
  obtain ⟨_,sup,cnt,mrg,fourEnd,sixEnd,rangesEnd,bundlesEnd⟩ := pre.ordered
  have start : pre.start ≤ pre.supplement := by simp [BeforeTasks.supplement,BeforeTasks.tailWidths]
  have prod := Nat.mul_le_mul_right pre.bound.supplementStride cells
  constructor <;> simp only [supplement,stride,counts,merged,four,Nat.mul_comm pre.bound.supplementStride]
  · exact sort.trans start
  · omega
  · omega
  · omega
  · omega

variable {Site : Type} {w : ℕ} (l : CellControlRows.Layout) (raw : ℕ → ℕ) (p : ℕ → Placed Site)
    (geom : ℕ → ℕ) (extra : ℕ → List Record)

set_option quotPrecheck false

local notation "os" => produced l raw p geom extra
local notation "count" => l.before raw l.cells
local notation "global" => globalCell l.toLayout raw

/-- Per-cell geometry and original private boxes occupy the public word bank or
the private input banks between the sorted descriptors and the report output.
The supplemental list consumes at most its allocated per-cell stride. -/
structure MergeSections (l : CellControlRows.Layout) (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record) : Prop where
  chunks : ∀ c < l.cells, ∀ u ∈ prefixChunks (p c), u.endSource ≤ l.sorted ∨
    l.sorted+l.padded ≤ u.base ∧ u.endSource ≤ l.supplemental
  geometry : ∀ c < l.cells, geom c+1+((p c).rows.flatMap record).length+(fieldList vector (p c).reports).length ≤ l.sorted
  supplement : ∀ c < l.cells, ((extra c).flatMap record).length ≤ l.stride

/-- Native owner order, stable inverse marker ranks, and the actual arena
intervals protect every address read before and after a supplemental patch. -/
theorem MergeRanges.of_sections (arena : MergeArena l) (sections : MergeSections l p geom extra)
    (room : l.toLayout.Room raw w)
    (span : ∀ c < l.cells, raw (l.sorted+l.padded+(l.stops+c))-raw (l.sorted+l.padded+c)-1 = 3*((p c).parts.length+3))
    (rankOrder : ∀ c c' : Fin l.cells, c<c' →
      raw (l.sorted+l.padded+(l.stops+c.val)) < raw (l.sorted+l.padded+c'.val))
    (ends : ∀ i < count, (os i).placed.descriptorBase+(CellPacket.descriptors (prefixChunks (os i).placed)).length=(os i).layout.tail) :
    MergeRanges os count l.tasks l.four := by
  have bounds (i : ℕ) (hi : i<count) := SignedTaskArena.produced_addresses l raw p geom extra room hi span
  have valid (i : ℕ) (hi : i<count) : global i<l.cells := (global_spec l.toLayout raw hi).1
  have sortedMerge : l.sorted+l.padded ≤ l.merged :=
    arena.sorted.trans ((Nat.le_add_right l.supplemental _).trans (arena.supplement.trans
      ((Nat.le_add_right l.counters _).trans arena.counters)))
  have low (k : ℕ) (hk : k<count) (a : ℕ) (ha : a<l.sorted) : (os k).cell.Outside a := by
    obtain ⟨mrg,_,_,lo⟩ := bounds k hk
    change a≠(os k).layout.merged ∧ (a<(os k).layout.tail ∨ (os k).layout.tail+12≤a)
    omega
  have gap (k : ℕ) (hk : k<count) (a : ℕ) (lo : l.sorted+l.padded≤a) (hi : a<l.merged) : (os k).cell.Outside a := by
    obtain ⟨mrg,_,stop,_⟩ := bounds k hk
    change a≠(os k).layout.merged ∧ (a<(os k).layout.tail ∨ (os k).layout.tail+12≤a)
    omega
  have high (k : ℕ) (hk : k<count) (a : ℕ) (ha : l.merged+l.cells≤a) : (os k).cell.Outside a := by
    obtain ⟨mrg,_,stop,_⟩ := bounds k hk
    have ck := valid k hk
    change a≠(os k).layout.merged ∧ (a<(os k).layout.tail ∨ (os k).layout.tail+12≤a)
    omega
  have separate {i k : ℕ} (ik : i<k) (hk : k<count) : (os i).layout.tail+12 ≤ (os k).placed.descriptorBase := by
    have hi := ik.trans hk
    have order := rankOrder ⟨global i,valid i hi⟩ ⟨global k,valid k hk⟩ (global_strict l.toLayout raw ik hk)
    change raw (l.sorted+l.padded+(l.stops+global i)) < raw (l.sorted+l.padded+global k) at order
    rw [(bounds i hi).2.1]
    change l.sorted+raw (l.sorted+l.padded+(l.stops+global i)) ≤ l.sorted+raw (l.sorted+l.padded+global k)+1
    omega
  have chunk {i k : ℕ} (hi : i<count) (hk : k<count) (u : Chunk) (hu : u ∈ prefixChunks (os i).placed)
      {a : ℕ} (ha : u.base≤a) (hb : a<u.endSource) : (os k).cell.Outside a := by
    obtain left | ⟨right,cap⟩ := sections.chunks (global i) (valid i hi) u hu
    · exact low k hk a (hb.trans_le left)
    · exact gap k hk a (right.trans ha) (hb.trans_le (cap.trans ((Nat.le_add_right _ _).trans
        (arena.supplement.trans ((Nat.le_add_right _ _).trans arena.counters)))))
  have supp {i k : ℕ} (hi : i<count) (hk : k<count) {a : ℕ} (ha : (os i).layout.supplement ≤ a)
      (hb : a < (os i).layout.supplement+((os i).extra.flatMap record).length) : (os k).cell.Outside a := by
    change l.supplemental+l.stride*global i ≤ a at ha
    change a<l.supplemental+l.stride*global i+((extra (global i)).flatMap record).length at hb
    have cap := sections.supplement (global i) (valid i hi)
    have room := Nat.mul_le_mul_left l.stride (valid i hi)
    rw [Nat.mul_succ] at room
    have start := arena.sorted
    have stop := arena.supplement
    have last := arena.counters
    apply gap k hk a <;> omega
  have geomEnd (i : ℕ) (hi : i<count) :
      (os i).geometry+1+((os i).placed.rows.flatMap record).length+(fieldList vector (os i).placed.reports).length ≤ l.sorted :=
    sections.geometry (global i) (valid i hi)
  have table (k : ℕ) (hk : k<count) (a : ℕ) (ha : l.tasks≤a) := high k hk a (arena.tasks.trans ha)
  constructor
  · intro i hi k hki a member
    have hk := hki.trans hi
    have sel := valid i hi
    have sep := separate hki hi
    have first := ends i hi
    have stop := (bounds i hi).2.2.1
    have mrg := (bounds k hk).1
    have g := geomEnd i hi
    have four := arena.four
    have cn := arena.counters
    have sp := arena.supplement
    have so := arena.sorted
    change a ∈ [l.tasks+7*i+1,l.four+4*i,l.four+4*i+1,l.four+4*i+2,l.four+4*i+3,
      (os i).layout.tail+1,(os i).layout.tail+2,(os i).geometry,l.counters+2*global i,l.counters+2*global i+1] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact table k hk _ (by omega)
    · exact high k hk _ (by omega)
    · exact high k hk _ (by omega)
    · exact high k hk _ (by omega)
    · exact high k hk _ (by omega)
    · change _ ≠ (os k).layout.merged ∧ (_ < (os k).layout.tail ∨ (os k).layout.tail+12 ≤ _)
      omega
    · change _ ≠ (os k).layout.merged ∧ (_ < (os k).layout.tail ∨ (os k).layout.tail+12 ≤ _)
      omega
    · exact low k hk _ (by omega)
    · exact gap k hk _ (by omega) (by omega)
    · exact gap k hk _ (by omega) (by omega)
  · intro i hi k hki a source
    have hk := hki.trans_lt hi
    obtain ⟨start,ha⟩ | ⟨u,member,lo,hi'⟩ | ⟨_,hg⟩ | ⟨lo,hs⟩ | ⟨lo,he⟩ := source
    · change a < (os i).placed.descriptorBase+(CellPacket.descriptors (prefixChunks (os i).placed)).length at ha
      rw [ends i hi] at ha
      have stop := (bounds i hi).2.2.1
      have mrg := (bounds k hk).1
      change a≠(os k).layout.merged ∧ (a<(os k).layout.tail ∨ (os k).layout.tail+12≤a)
      rcases hki.eq_or_lt with rfl|lt
      · omega
      · have between := separate lt hi
        change (os i).placed.descriptorBase ≤ a at start
        omega
    · exact chunk hi hk u member lo hi'
    · change a < (os i).geometry+(fieldList record (os i).placed.rows++fieldList vector (os i).placed.reports).length at hg
      simp only [fieldList,List.length_append,List.length_cons] at hg
      have h := geomEnd i hi
      simp only [fieldList,List.length_cons] at h
      exact low k hk a (by omega)
    · exact supp hi hk lo hs
    · change a < (os i).placed.externalBase+([] : List Bool).length at he
      change (os i).placed.externalBase ≤ a at lo
      simp only [List.length_nil,Nat.add_zero] at he
      omega
  · intro i hi k hik hk a source
    obtain ⟨lo,_⟩ | ⟨_,hd⟩ | ⟨lo,he⟩ | ⟨u,member,lo,hu⟩ := source
    · exact table k hk a (by omega)
    · have prefixEnd := ends i hi
      rw [CellPacket.descriptors_length] at prefixEnd
      change a < (os i).placed.descriptorBase+3*(prefixChunks (os i).placed++tailChunks (os i).layout
        (chunkPlacement (os i).placed) (os i).geometry (os i).extra).length at hd
      rw [List.length_append,show (tailChunks (os i).layout (chunkPlacement (os i).placed) (os i).geometry (os i).extra).length=4 from rfl,
        Nat.mul_add] at hd
      have next := separate hik hk
      have nextPrefix := ends k hk
      have stop := (bounds i hi).2.2.1
      have mrg := (bounds k hk).1
      change a≠(os k).layout.merged ∧ (a<(os k).layout.tail ∨ (os k).layout.tail+12≤a)
      omega
    · change a<(os i).placed.externalBase+([] : List Bool).length at he
      change (os i).placed.externalBase≤a at lo
      simp only [List.length_nil,Nat.add_zero] at he
      omega
    · change u ∈ prefixChunks (os i).placed++tailChunks (os i).layout (chunkPlacement (os i).placed) (os i).geometry (os i).extra at member
      obtain before | after := List.mem_append.mp member
      · exact chunk hi hk u before lo hu
      · simp only [tailChunks,List.mem_cons,List.not_mem_nil,or_false] at after
        rcases after with rfl|rfl|rfl|rfl <;> simp only [Chunk.base,Chunk.endSource,List.length_cons,List.length_nil] at lo hu
        · have first := (bounds i hi).1
          have last := (bounds k hk).1
          have separated := global_strict l.toLayout raw hik hk
          have stop := (bounds k hk).2.2.1
          change a≠(os k).layout.merged ∧ (a<(os k).layout.tail ∨ (os k).layout.tail+12≤a)
          omega
        · have h := geomEnd i hi
          change a < (os i).geometry+1+((os i).placed.rows.flatMap record).length at hu
          exact low k hk a (by omega)
        · exact supp hi hk lo hu
        · exact low k hk a (hu.trans_le (geomEnd i hi))
  · intro i _ k hk j _
    exact table k hk _ (by omega)

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockMergeRangesGeometry
section
/-! # Public and original chunk intervals in the supplemental allocation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open CellPacket CellSparse CellSparse.Packet CellSparse.Packet.Source CellPacket.Supplement
open DiagonalTallyCellReports CellPacketGeometry

theorem chunk_intervals {Site : Type} (slot : Site → ℕ) (width : ℕ) (fs : Site → List Factor)
    (parts : List (Source.Part Site)) (base lo hi stop : ℕ)
    (publicEnd : base+(parts.flatMap Part.publicBuffer).length ≤ lo)
    (original : ∀ j, Part.original j ∈ parts → hi ≤ slot j ∧ slot j+width+(boxBody (fs j)).length ≤ stop) :
    ∀ c ∈ chunks slot width fs base parts, c.endSource ≤ lo ∨ hi ≤ c.base ∧ c.endSource ≤ stop := by
  induction parts generalizing base with
  | nil => simp [chunks]
  | cons h ps ih =>
    cases h with
    | publicWords xs =>
      simp only [List.flatMap_cons,Part.publicBuffer,List.length_append] at publicEnd
      intro c member
      obtain rfl | rest := List.mem_cons.mp member
      · exact .inl (by change base+xs.length ≤ lo; omega)
      · exact ih (base+xs.length) (by omega) (fun j h => original j (List.mem_cons_of_mem _ h)) c rest
    | original j =>
      simp only [List.flatMap_cons,Part.publicBuffer,List.nil_append] at publicEnd
      intro c member
      obtain rfl | rest := List.mem_cons.mp member
      · exact .inr (original j List.mem_cons_self)
      · exact ih base publicEnd (fun j h => original j (List.mem_cons_of_mem _ h)) c rest

/-- The actual fixed-width public section, private site slots, and reserved
supplemental stride determine every chunk interval needed by the merge. -/
theorem MergeSections.of_public_private {Site : Type} (l : CellControlRows.Layout) (p : ℕ → Placed Site)
    (geom : ℕ → ℕ) (extra : ℕ → List Record) (description : ℕ)
    (publicEnd : ∀ c < l.cells, (p c).publicBase+((p c).parts.flatMap Part.publicBuffer).length ≤ l.sorted)
    (geometryBase : ∀ c < l.cells, geom c=(p c).publicBase+((prefixParts (p c)).flatMap Part.publicBuffer).length)
    (slots : ∀ c < l.cells, ∀ j, Sum.inr j ∈ (p c).boxes → l.sorted+l.padded ≤ (p c).slot j ∧
      (p c).slot j+description ≤ l.supplemental ∧ (p c).headerWidth+(boxBody ((p c).factors j)).length ≤ description)
    (supplement : ∀ c < l.cells, ((extra c).flatMap record).length ≤ l.stride) :
    MergeSections l p geom extra := by
  have whole (c : ℕ) : (p c).parts=prefixParts (p c)++[.publicWords (fieldList record (p c).rows++fieldList vector (p c).reports)] := rfl
  have endAt (c : ℕ) (hc : c<l.cells) := publicEnd c hc
  simp only [whole,List.flatMap_append,List.flatMap_singleton,Part.publicBuffer,List.length_append,fieldList,List.length_cons] at endAt
  constructor
  · intro c hc
    apply chunk_intervals _ _ _ _ _ _ _ _ (by have h := endAt c hc; omega)
    intro j member
    have site : Sum.inr j ∈ (p c).boxes := by
      obtain h | h := List.mem_cons.mp member
      · contradiction
      · obtain ⟨b,hb,eq⟩ := List.mem_map.mp h
        cases b with
        | inl fs => contradiction
        | inr k => cases eq; exact hb
    obtain ⟨lo,hi,fit⟩ := slots c hc j site
    exact ⟨lo,by omega⟩
  · intro c hc
    rw [geometryBase c hc]
    simp only [fieldList,List.length_cons]
    have h := endAt c hc
    omega
  · exact supplement

/-- The actual public inverse ranks put the complete ordinary words of
every cell before the descriptor bank, including its report-address suffix. -/
theorem publicSection_end {C p d H dest : ℕ} {S Orig E : Type} {D : SiteWords.Directory S Orig C}
    {pin : Orig → E} {arg : E → ℕ} {mem : ℕ → ℕ} {fit : C+D.words.length+C ≤ 2^p}
    {space : C+(Schema.coords (D.referenceRows pin).length).length+C ≤ 2^d} {π : Equiv.Perm (Fin (2^p))}
    (buf : Schema.Buffers D fit space dest H (fun i => ((D.referenceRows pin).get i).2)
      (fun i => ((D.referenceRows pin).get i).1) arg mem π) (c : Fin C) :
    let r := sectionRange mem dest (Markers.start fit c) (Markers.stop fit c)
    r.1+((plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c) (D.reports c)).flatMap Part.publicBuffer).length ≤
      descriptorBank dest p := by
  intro r
  rw [←(buf.publicWords c).1]
  change dest+mem (dest+(2^p+(Markers.start fit c).val))+1+
    (mem (dest+(2^p+(Markers.stop fit c).val))-mem (dest+(2^p+(Markers.start fit c).val))-1) ≤ dest+(2^p+2^p)
  rw [buf.positions,buf.positions]
  have a := (π.symm (Markers.start fit c)).isLt
  have b := (π.symm (Markers.stop fit c)).isLt
  omega

/-- Obtain the public and opaque source intervals directly from the reconstructed
cell buffers, the actual received site slots, and the report stride. -/
theorem MergeSections.of_buffers {C bits d H dest description : ℕ} {S Orig E : Type}
    {D : SiteWords.Directory S Orig C} {pin : Orig → E} {arg : E → ℕ} {mem : ℕ → ℕ}
    {fit : C+D.words.length+C ≤ 2^bits} {space : C+(Schema.coords (D.referenceRows pin).length).length+C ≤ 2^d}
    {π : Equiv.Perm (Fin (2^bits))}
    (buf : Schema.Buffers D fit space dest H (fun i => ((D.referenceRows pin).get i).2)
      (fun i => ((D.referenceRows pin).get i).1) arg mem π)
    (l : CellControlRows.Layout) (p : ℕ → Placed Orig) (geom : ℕ → ℕ) (extra : ℕ → List Record)
    (cells : l.cells=C) (sorted : l.sorted=descriptorBank dest bits)
    (bases : ∀ c : Fin C, (p c.val).publicBase=(sectionRange mem dest (Markers.start fit c) (Markers.stop fit c)).1)
    (parts : ∀ c : Fin C, (p c.val).parts=plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c) (D.reports c))
    (geometry : ∀ c < l.cells, geom c=(p c).publicBase+((prefixParts (p c)).flatMap Part.publicBuffer).length)
    (slots : ∀ c < l.cells, ∀ j, Sum.inr j ∈ (p c).boxes → l.sorted+l.padded ≤ (p c).slot j ∧
      (p c).slot j+description ≤ l.supplemental ∧ (p c).headerWidth+(boxBody ((p c).factors j)).length ≤ description)
    (supplement : ∀ c < l.cells, ((extra c).flatMap record).length ≤ l.stride) : MergeSections l p geom extra := by
  apply MergeSections.of_public_private l p geom extra description _ geometry slots supplement
  intro c hc
  let i : Fin C := ⟨c,hc.trans_eq cells⟩
  rw [bases i,parts i,sorted]
  exact publicSection_end buf i

/-- The signed arena locates the typed task table above the report partition,
and the actual descriptor bank ends before the receiving cube cells. -/
theorem MergeArena.of_signed_layout (l : CellControlRows.Layout) (a : SignedTaskArena.Layout) (team frame offsets ctl : ℕ)
    (tasks : l.toLayout=a.tasks team frame offsets ctl) (cells : l.cells≤a.before.bound.cells)
    (sort : l.sorted+l.padded ≤ a.cube.cellBank) (supplement : l.supplemental=a.before.supplement)
    (stride : l.stride=a.before.bound.supplementStride) (counters : l.counters=a.before.counters)
    (merged : l.merged=a.before.merged) (four : l.four=a.before.four) : MergeArena l := by
  apply MergeArena.of_before l a.before cells supplement stride counters merged four
  · apply sort.trans
    apply (show a.cube.cellBank ≤ a.cube.stop from Nat.le_add_right ..).trans
    apply le_trans _ a.constants_le_before
    simp only [CubeConstants.arenaEnd,CubeConstants.idBase]
    omega
  · rw [tasks]
    exact Nat.le_add_right ..

/-- The allocation for this emitted report bounds the actual supplemental
records in its cell's reservation for every choice of the local cursor. -/
theorem allocated_binding_stride {pre : DiagonalTallyAllocation.BeforeTasks} {post : DiagonalTallyAllocation.AfterTasks}
    {banks : CellBanks.Layout} {rl : ReportLayout} {cs : List (ReportCell rl)} {q : ReportCursor}
    (allocation : ReportAllocation pre post banks rl cs q) (c : ReportCell rl) (hc : c∈cs) (cursor : LocalReportCursor) :
    ((bindingRows c.bundles cursor).flatMap record).length ≤ pre.bound.supplementStride := by
  rw [binding_words]
  exact allocation.supplements c hc

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentRowsSparsePatch
section
/-! # The sparse reader after the native task and supplemental writers

The task producer replaces the owned count and emits the true seven-word
rows. The supplemental loop changes only the four descriptor triples and
the merged counter belonging to each of those rows. The sparse reader can
therefore read its controller, its dense pointers, and its physical inputs
from the chronological output of both programs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM CellPacket.Supplement.Batch TypedTaskBuilder DiagonalTallyAllocation

/-- The true typed producer image and the geometry of its supplemental patch. -/
structure SparsePatch {w : ℕ} (Site : Type) (rows : CellControlRows.Layout) (src : ℕ → ℕ) where
  /-- Word memory returned by the typed-task producer. -/
  built : Memory w
  /-- Descriptor geometry of each globally numbered cell. -/
  placed : ℕ → CellPacket.Placed Site
  /-- Address of the original public geometry records. -/
  geometry : ℕ → ℕ
  /-- Supplemental records of each cell. -/
  extra : ℕ → List CellSparse.Record
  room : rows.toLayout.Room src w
  image : readings built = rows.toLayout.published src
  span : ∀ c < rows.cells, src (rows.sorted+rows.padded+(rows.stops+c))-src (rows.sorted+rows.padded+c)-1 =
    3*((placed c).parts.length+3)

variable {w : ℕ} {Site : Type} {rows : CellControlRows.Layout} {src : ℕ → ℕ}

/-- Actual contents after all merged-count and descriptor stores. -/
noncomputable def SparsePatch.memory (x : SparsePatch (w:=w) Site rows src) : Memory w :=
  written x.built (fun i => (produced rows src x.placed x.geometry x.extra i).cell) (rows.before src rows.cells)

/-- Outside the actual sorted descriptor bank and the merged-count column,
any word retains the value emitted by the native seven-word writer. -/
theorem SparsePatch.preserved (x : SparsePatch (w:=w) Site rows src) (addr : ℕ)
    (sorted : addr < rows.sorted ∨ rows.sorted+rows.padded ≤ addr)
    (merged : addr < rows.merged ∨ rows.merged+rows.cells ≤ addr) :
    readings x.memory addr=readings x.built addr := by
  apply congrArg Fin.val (preserve x.built _ (i:=0) (Nat.zero_le _) addr ?_)
  intro j _ hj
  have bound := (global_spec rows.toLayout src hj).1
  obtain ⟨mrg,_,stop,start⟩ := produced_addresses rows src x.placed x.geometry x.extra x.room hj x.span
  let o := produced rows src x.placed x.geometry x.extra j
  change addr ≠ o.layout.merged ∧ (addr < o.layout.tail ∨ o.layout.tail+12 ≤ addr)
  change o.layout.merged=rows.merged+globalCell rows.toLayout src j at mrg
  rw [mrg]
  change globalCell rows.toLayout src j < rows.cells at bound
  exact ⟨by omega,by rcases sorted with h|h; exact .inl (h.trans_le start); exact .inr (stop.le.trans h)⟩

/-- The previous value survives both writers outside their explicit store intervals. -/
theorem SparsePatch.original (x : SparsePatch (w:=w) Site rows src) (addr : ℕ)
    (sorted : addr < rows.sorted ∨ rows.sorted+rows.padded ≤ addr)
    (merged : addr < rows.merged ∨ rows.merged+rows.cells ≤ addr)
    (clear : ¬ rows.outputAt addr) : readings x.memory addr=src addr := by
  rw [x.preserved addr sorted merged,x.image,task_published_outside _ _ addr clear]

/-- The addressed dense-bank start and full raw extent come from the two
words of the true owned seven-word row. -/
theorem SparsePatch.dense_task (x : SparsePatch (w:=w) Site rows src)
    (sorted : rows.sorted+rows.padded ≤ rows.tasks) (merged : rows.merged+rows.cells ≤ rows.tasks)
    {i : ℕ} (owned : i < rows.before src rows.cells) :
    let c := globalCell rows.toLayout src i
    readings x.memory (rows.tasks+7*i+2)=src (rows.banks+2*c+1) ∧
      readings x.memory (rows.tasks+7*i+3)=src (rows.offsets+2*rows.cables+c)+src (rows.tails+c) := by
  intro c
  obtain ⟨hc,ho,rank⟩ := global_spec rows.toLayout src owned
  have field (k : Fin 7) : readings x.memory (rows.tasks+7*i+k.val) =
      (rows.row src c)[k.val]'(by exact k.isLt) := by
    have above := x.room.outputs.2
    change rows.frame+112≤rows.tasks at above
    rw [x.preserved _ (.inr (by omega)) (.inr (by omega)),x.image,TypedTaskBuilder.Layout.published,
      Function.update_of_ne (by omega : rows.tasks+7*i+k.val ≠ rows.frame+90),←rank]
    exact rows.toLayout.image_word src x.room hc le_rfl ho k
  exact ⟨field 2,field 3⟩

variable (a : Layout) {team frame offsets ctl live ports : ℕ}
local notation "R" => a.controlRows team frame offsets ctl live ports

/-- Absolute address order of the geometry and the count reservations. -/
structure Layout.SparsePlacement (a : Layout) (frame ctl : ℕ) : Prop where
  beforeControl : frame+112 ≤ ctl
  primary : frame+112 ≤ a.p.sorted
  controller : ctl+37 ≤ a.p.sorted ∨ a.p.sorted+a.p.padded ≤ ctl
  beforeBank : ctl+37 ≤ a.cube.cellBank
  sortedBank : a.p.sorted+a.p.padded ≤ a.cube.cellBank
  cells : a.cube.cells ≤ a.p.report.cells

/-- Order of the occupied native bank, fragment arrays, merged counters,
six-word headers and typed tables in the single signed reservation. -/
theorem Layout.sparse_order (cells : a.cube.cells ≤ a.p.report.cells) :
    a.cube.cellBank ≤ a.cube.stop ∧ a.cube.stop ≤ a.fragments.start ∧ a.fragments.limit ≤ a.before.merged ∧
    a.before.merged+a.cube.cells ≤ a.before.six ∧ a.before.six+6*a.cube.cells ≤ a.before.limit ∧
    a.before.limit ≤ (a.tasks 0 0 0 0).tasks := by
  have below : a.cube.stop ≤ a.fragments.start := by
    change a.cube.stop ≤ CubeConstants.arenaEnd a.cube.stop a.id
    unfold CubeConstants.arenaEnd CubeConstants.idBase; omega
  have bounds : a.before.bound.cells=a.p.report.cells := rfl
  refine ⟨Nat.le_add_right ..,below,?_,?_,?_,Nat.le_add_right ..⟩
  · change a.before.start ≤ a.before.merged
    unfold BeforeTasks.merged BeforeTasks.counters BeforeTasks.supplement BeforeTasks.tailWidths; omega
  · unfold BeforeTasks.six BeforeTasks.four; omega
  · unfold BeforeTasks.limit BeforeTasks.bundleTable BeforeTasks.ranges; omega

/-- The three frame words and six indirect controls are physically present
after the two writers, including the newly published count in slot 90. -/
theorem SparsePatch.loaded_in_arena (x : SparsePatch (w:=w) Site (R) src)
    (place : a.SparsePlacement frame ctl) (fields : (R).toLayout.Fields src)
    (controls : ∀ k : Fin 37, k.val ≠ 29 → src (ctl+k.val)=a.controls k.val) :
    (SparseExterior.batchLayout a frame ctl ((R).before src (R).cells)).Loaded (readings x.memory) := by
  have order := a.sparse_order place.cells
  have extent : a.fragments.start ≤ a.fragments.limit := by rw [a.fragments.footprint]; omega
  have below : a.cube.cellBank ≤ (R).merged := order.1.trans (order.2.1.trans (extent.trans order.2.2.1))
  have primary (k : ℕ) (hk : k<112) : readings x.memory (frame+k)=readings x.built (frame+k) :=
    x.preserved _ (.inl (lt_of_lt_of_le (by omega : frame+k<frame+112) place.primary))
      (.inl (by have := place.beforeControl; have := place.beforeBank; omega))
  have scalars (k : ℕ) (hk : k<37) (ne : k≠29) : readings x.memory (ctl+k)=a.controls k := by
    have address : ctl+k < a.cube.cellBank := lt_of_lt_of_le (show ctl+k < ctl+37 by omega) place.beforeBank
    have sorted : ctl+k < (R).sorted ∨ (R).sorted+(R).padded ≤ ctl+k := by
      change ctl+k<a.p.sorted ∨ a.p.sorted+a.p.padded≤ctl+k
      rcases place.controller with h|h <;> omega
    apply (x.original _ sorted (.inl (address.trans_le below)) ?_).trans (controls ⟨k,hk⟩ ne)
    have call : (R).merged ≤ (R).calls := (a.task_bounds team frame offsets ctl).1
    have tasks : (R).merged ≤ (R).tasks := (a.task_bounds team frame offsets ctl).2.1
    have head := place.beforeControl
    change ¬(((R).tasks ≤ ctl+k ∧ _) ∨ (∃ c < (R).cells,ctl+k=(R).calls+3*c) ∨ ctl+k=frame+90)
    rintro (⟨_,_⟩|⟨c,_,_⟩|_) <;> omega
  have base (k : ℕ) (small : k<112) (other : k≠90) : readings x.memory (frame+k)=src (frame+k) := by
    rw [primary k small,x.image]; exact (R).toLayout.published_field src x.room other small
  refine ⟨?_,(base 89 (by decide) (by decide)).trans fields.outer.2.2.2.2.2.2.1,
    (base 92 (by decide) (by decide)).trans fields.outer.2.2.2.2.2.2.2,scalars 17 (by decide) (by decide),
    scalars 31 (by decide) (by decide),scalars 32 (by decide) (by decide),scalars 34 (by decide) (by decide),
    scalars 35 (by decide) (by decide),scalars 36 (by decide) (by decide)⟩
  change readings x.memory (frame+90)=(R).before src (R).cells
  rw [primary 90 (by decide),x.image]
  exact Function.update_self ..

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end
end
end
