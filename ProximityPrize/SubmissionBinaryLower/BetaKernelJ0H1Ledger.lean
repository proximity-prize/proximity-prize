import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0H1Palette
import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0H1_6414
import ProximityPrize.SubmissionBinaryLower.BetaKernelPositivePaletteAssignment
import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveRootLedger
import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveThree6407
import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveScalar
import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0PaletteValues
import ProximityPrize.SubmissionBinaryLower.BetaKernelTableEndpoints
import ProximityPrize.SubmissionBinaryLower.BetaKernel6410_Common
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.J0H1

open Polynomial B6407NativePlace B6407Table4Common B6407Table4K B6407IntFarkas
open B6401Params hiding A
open BetaKernel BetaKernel6410 BetaKernel.NativeTypes BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 6400000

local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index

/-! ### Level-zero (`F.j = 0`, `F.modeledOrder = 1`) bounded palette & ledger -/

def boundedOriginalPalette1 : NodePole.Kind → List LevelOneRootColumn
  | .H => rootBoxPaletteH1Uniform
  | .T => rootBoxPaletteT1Uniform
  | .B => rootBoxPaletteB1Uniform

def boundedExteriorPalette1 : List LevelOneRootColumn :=
  rootBoxPaletteExterior1Uniform

theorem zero_of_nonflat {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (F : NativeRootLevel data)
    (diff : (data.d * data.e).derivative ≠ 0) : F.j = 0 := by
  by_contra hne
  have h2 : 2 ^ F.j = 2 * 2 ^ (F.j - 1) := by
    cases hj : F.j with
    | zero => exact (hne hj).elim
    | succ k => simp [pow_succ']
  have hsq : data.d * data.e = ((F.d0 * F.e0) ^ (2 ^ (F.j - 1))) ^ 2 := by
    rw [F.numerator, F.denominator, ← mul_pow, h2, mul_comm 2, pow_mul]
  apply diff
  rw [hsq, Polynomial.derivative_pow]
  simp [CharTwo.two_eq_zero]

theorem modeledOrder_eq_one_of_zero {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (F : NativeRootLevel data) (hj : F.j = 0) :
    F.modeledOrder = 1 := by
  unfold NativeRootLevel.modeledOrder
  rw [hj]
  rfl

theorem native_bounded_original_column1 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (F : NativeRootLevel data) (G : PlaceInputs D p q r)
    (cap : ∀ i, D.k i ≤ 4) (eq1 : F.modeledOrder = 1)
    (kind : NodePole.Kind) (i : I) (hi : i ∈ boundedOriginalSites F kind) :
    ∃ c ∈ boundedOriginalPalette1 kind,
      dominatesRoot (nodeLeading D i) (nodeMiddle D i) (nodeROrder data i) c := by
  obtain ⟨m, rows⟩ := native_positive_node_box F G cap i (Finset.mem_filter.mp hi).1
  rw [(Finset.mem_filter.mp hi).2, eq1] at rows
  change LevelOneNodeBox kind 18 4 1 _ _ _ _ _ at rows
  cases kind
  · exact rootBoxDominatesH1Uniform _ _ _ m _ rows
  · exact rootBoxDominatesT1Uniform _ _ _ m _ rows
  · exact rootBoxDominatesB1Uniform _ _ _ m _ rows

theorem native_bounded_exterior_column1 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (F : NativeRootLevel data) (G : PlaceInputs D p q r)
    (eq1 : F.modeledOrder = 1) (x : L) (hx : x ∈ boundedPositiveExterior F) :
    ∃ c ∈ boundedExteriorPalette1,
      dominatesRoot (leadingOrder D x) (middleExteriorOrder D x) (ROrder data x) c := by
  obtain ⟨m, rows⟩ := native_positive_exterior_box F G x hx
  rw [eq1] at rows
  change PositiveExteriorRootBox 18 4 1 _ _ _ _ _ at rows
  exact rootBoxDominatesExterior1Uniform _ _ _ m _ rows

noncomputable def nativeBoundedOriginal1 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (F : NativeRootLevel data) (G : PlaceInputs D p q r)
    (cap : ∀ i, D.k i ≤ 4) (eq1 : F.modeledOrder = 1) (kind : NodePole.Kind) :
    PositiveColumnAssignment (boundedOriginalPalette1 kind) (boundedOriginalSites F kind)
      (nodeLeading D) (nodeMiddle D) (nodeROrder data)
      LevelOneRootColumn.leading LevelOneRootColumn.middle LevelOneRootColumn.order :=
  positiveColumnAssignment _ _ _ _ _ _ _ _ (native_bounded_original_column1 F G cap eq1 kind)
    (by cases kind <;> exact ⟨⟨0, by decide +kernel⟩⟩)

noncomputable def nativeBoundedExterior1 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (F : NativeRootLevel data) (G : PlaceInputs D p q r)
    (eq1 : F.modeledOrder = 1) :
    PositiveColumnAssignment boundedExteriorPalette1 (boundedPositiveExterior F)
      (leadingOrder D) (middleExteriorOrder D) (ROrder data)
      LevelOneRootColumn.leading LevelOneRootColumn.middle LevelOneRootColumn.order :=
  positiveColumnAssignment _ _ _ _ _ _ _ _ (native_bounded_exterior_column1 F G eq1)
    ⟨⟨0, by decide +kernel⟩⟩

def boundedOriginalPalette1At : Bool → NodePole.Kind → List LevelOneRootColumn
  | true, k => boundedOriginalPalette1 k
  | false, k => boundedOriginalPalette1 k

structure J0H1Ledger {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    (data : NativeFlatBetaData S p q r) where
  level : NativeRootLevel data
  mode : Bool
  mode_eq : mode = true
  j_eq : level.j = 0
  order_eq : level.modeledOrder = 1
  base : J0Ledger data
  boundedNodeRaw : ∀ kind, PositiveColumnAssignment
    (boundedOriginalPalette1At mode kind) (boundedOriginalSites level kind)
    (nodeLeading D) (nodeMiddle D) (nodeROrder data)
    LevelOneRootColumn.leading LevelOneRootColumn.middle LevelOneRootColumn.order
  boundedExterior : PositiveColumnAssignment
    boundedExteriorPalette1 (boundedPositiveExterior level)
    (leadingOrder D) (middleExteriorOrder D) (ROrder data)
    LevelOneRootColumn.leading LevelOneRootColumn.middle LevelOneRootColumn.order

noncomputable def J0H1Ledger.native {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    (data : NativeFlatBetaData S p q r) (G : PlaceInputs D p q r) (cap : ∀ i, D.k i ≤ 4)
    (F : NativeRootLevel data) (hj : F.j = 0) : J0H1Ledger data :=
  have eq1 : F.modeledOrder = 1 := modeledOrder_eq_one_of_zero F hj
  ⟨F, true, rfl, hj, eq1, J0Ledger.native data G cap, nativeBoundedOriginal1 F G cap eq1, nativeBoundedExterior1 F G eq1⟩

namespace J0H1Ledger

variable {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
variable {data : NativeFlatBetaData S p q r} (A : J0H1Ledger data)

noncomputable def boundedNode (kind : NodePole.Kind) : PositiveColumnAssignment
    (boundedOriginalPalette1 kind) (boundedOriginalSites A.level kind)
    (nodeLeading D) (nodeMiddle D) (nodeROrder data)
    LevelOneRootColumn.leading LevelOneRootColumn.middle LevelOneRootColumn.order := by
  have h := A.boundedNodeRaw kind
  rw [A.mode_eq] at h
  exact h

noncomputable def originalBucket (bucket : PositiveRootBucket) (k : Fin 3) (shape : Fin 7) : NodeRootTotals :=
  (A.base.node.positivePart A.level bucket).totals k shape

noncomputable def exteriorBucket (bucket : PositiveRootBucket) (shape : Fin 3) : ExteriorRootTotals :=
  (A.base.exterior.positivePart A.level bucket).totals shape

theorem original_sizes (bucket : PositiveRootBucket) (k : Fin 3) (shape : Fin 7) :
    let n := A.originalBucket bucket k shape
    bucketTotals bucket 1 n.count n.tau n.leading (n.middle - nodeShift k * n.count) n.ROrder := by
  have h := A.base.node.positivePart_sizes A.level bucket k shape
  rw [A.order_eq] at h
  exact h

theorem exterior_sizes (bucket : PositiveRootBucket) (shape : Fin 3) :
    let n := A.exteriorBucket bucket shape
    bucketTotals bucket 1 n.count n.tau n.leading n.middle n.ROrder := by
  have h := A.base.exterior.positivePart_sizes A.level bucket shape
  rw [A.order_eq] at h
  exact h

theorem original_geometry (bucket : PositiveRootBucket) (k : Fin 3) (shape : Fin 7) :
    let t := A.originalBucket bucket k shape
    t.count ≤ t.tau ∧ 0 ≤ t.count ∧ 0 ≤ t.tau ∧ 0 ≤ t.leading ∧ 0 ≤ t.middle ∧ 0 ≤ t.planePole ∧
    -nodeDetAllowance k * t.count ≤ t.leading + 2 * t.ROrder ∧ t.geometry k shape ∧
    (shape ≠ 0 → t.planePole ≤ 2 * t.leading + 4 * t.ROrder + (2 - nodeContact k) * t.count ∧
      5 * t.planePole + (nodeWronskian k + 1 + nodeShift k) * t.count ≤ t.leading + t.middle + 8 * t.tau) :=
  (A.base.node.positivePart A.level bucket).budgets k shape

theorem exterior_geometry (bucket : PositiveRootBucket) (shape : Fin 3) :
    let t := A.exteriorBucket bucket shape
    t.count ≤ t.tau ∧ 0 ≤ t.leading + 2 * t.ROrder ∧ t.planePole ≤ 2 * t.leading + 4 * t.ROrder ∧
      5 * t.planePole ≤ t.leading + t.middle + 8 * t.tau ∧
      exteriorRootClass shape t.leading t.middle t.ROrder t.tau t.planePole :=
  (A.base.exterior.positivePart A.level bucket).satisfies shape

theorem exterior_nonnegative (bucket : PositiveRootBucket) (shape : Fin 3) :
    let t := A.exteriorBucket bucket shape
    0 ≤ t.count ∧ 0 ≤ t.tau ∧ 0 ≤ t.leading ∧ 0 ≤ t.middle ∧ 0 ≤ t.planePole := by
  let B := A.base.exterior.positivePart A.level bucket
  have h (x : L) (hx : x ∈ B.group shape) := B.shape x (Finset.mem_filter.mp hx).1
  have tau (x : L) (hx : x ∈ B.group shape) : 0 ≤ tauOrder data x :=
    (B.positive x (Finset.mem_filter.mp hx).1).le
  exact ⟨Int.natCast_nonneg _, Finset.sum_nonneg tau,
    Finset.sum_nonneg (fun x hx => (h x hx).1), Finset.sum_nonneg (fun x hx => (h x hx).2.1),
    Finset.sum_nonneg (fun x hx => (h x hx).2.2.1)⟩

private theorem kind_index (n : ℕ) : nodeKindOfIndex (nodeKindIndex n) = nodeKind n := by
  rcases n with _ | (_ | _) <;> rfl

private theorem kind_injective : Function.Injective nodeKindOfIndex := by
  intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | nomatch h

theorem sum_bounded_original (w : I → ℤ) :
    (∑ k, ∑ i ∈ boundedOriginalSites A.level (nodeKindOfIndex k), w i) =
      ∑ i ∈ boundedPositiveNodes A.level, w i := by
  have eq (k : Fin 3) : boundedOriginalSites A.level (nodeKindOfIndex k) =
      (boundedPositiveNodes A.level).filter (fun i => nodeKindIndex (D.k i) = k) := by
    ext i
    simp only [boundedOriginalSites, Finset.mem_filter, ← kind_index]
    exact and_congr_right (fun _ => kind_injective.eq_iff)
  simp only [eq]
  exact sum_palette (fun i => nodeKindIndex (D.k i)) (fun _ => w)

noncomputable def exteriorFold (explicit : LevelOneRootColumn → ℤ) (aggregate : L → ℤ) : ℤ :=
  (∑ i, explicit (boundedExteriorPalette1.get i) * A.boundedExterior.tally i) +
  (∑ b : Fin 3, ∑ x ∈ positiveExteriorGroup A.level (positiveRootBucketAt b.succ), aggregate x)

noncomputable def originalFold (explicit : LevelOneRootColumn → ℤ) (aggregate : I → ℤ) : ℤ :=
  (∑ k, ∑ i, explicit ((boundedOriginalPalette1 (nodeKindOfIndex k)).get i) *
    (A.boundedNode (nodeKindOfIndex k)).tally i) +
  (∑ b : Fin 3, ∑ i ∈ positiveNodeGroup A.level (positiveRootBucketAt b.succ), aggregate i)

theorem exterior_fold_le (explicit : LevelOneRootColumn → ℤ) (aggregate truth : L → ℤ)
    (es : ∀ x ∈ boundedPositiveExterior A.level,
      explicit (boundedExteriorPalette1.get (A.boundedExterior.tag x)) ≤ truth x)
    (as : ∀ b : Fin 3, ∀ x ∈ positiveExteriorGroup A.level (positiveRootBucketAt b.succ),
      aggregate x ≤ truth x) :
    A.exteriorFold explicit aggregate ≤ ∑ x ∈ exteriorRoots data, truth x := by
  unfold exteriorFold PositiveColumnAssignment.tally
  rw [sum_by_palette]
  have all := sum_positive_exterior A.level truth
  rw [Fin.sum_univ_succ] at all
  change (∑ x ∈ positiveExteriorGroup A.level .bounded, truth x) + _ = _ at all
  rw [bounded_positive_exterior_group] at all
  rw [← all]
  exact add_le_add (Finset.sum_le_sum es) (Finset.sum_le_sum fun b _ => Finset.sum_le_sum (as b))

theorem original_fold_le (explicit : LevelOneRootColumn → ℤ) (aggregate truth : I → ℤ)
    (es : ∀ k : Fin 3, ∀ i ∈ boundedOriginalSites A.level (nodeKindOfIndex k),
      explicit ((boundedOriginalPalette1 (nodeKindOfIndex k)).get
        ((A.boundedNode (nodeKindOfIndex k)).tag i)) ≤ truth i)
    (as : ∀ b : Fin 3, ∀ i ∈ positiveNodeGroup A.level (positiveRootBucketAt b.succ),
      aggregate i ≤ truth i) :
    A.originalFold explicit aggregate ≤ ∑ i ∈ nodeRoots data, truth i := by
  have explicitBound (k : Fin 3) :
      (∑ i, explicit ((boundedOriginalPalette1 (nodeKindOfIndex k)).get i) *
          (A.boundedNode (nodeKindOfIndex k)).tally i) ≤
      ∑ i ∈ boundedOriginalSites A.level (nodeKindOfIndex k), truth i := by
    unfold PositiveColumnAssignment.tally
    rw [sum_by_palette]
    exact Finset.sum_le_sum (es k)
  have b := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) fun k _ => explicitBound k
  rw [A.sum_bounded_original] at b
  have all := sum_positive_nodes A.level truth
  rw [Fin.sum_univ_succ] at all
  change (∑ i ∈ positiveNodeGroup A.level .bounded, truth i) + _ = _ at all
  rw [bounded_positive_node_group] at all
  unfold originalFold
  rw [← all]
  exact add_le_add b (Finset.sum_le_sum fun j _ => Finset.sum_le_sum (as j))

theorem exterior_fold_exact (explicit : LevelOneRootColumn → ℤ) (truth : L → ℤ)
    (es : ∀ x ∈ boundedPositiveExterior A.level,
      explicit (boundedExteriorPalette1.get (A.boundedExterior.tag x)) = truth x) :
    A.exteriorFold explicit truth = ∑ x ∈ exteriorRoots data, truth x := by
  unfold exteriorFold PositiveColumnAssignment.tally
  rw [sum_by_palette, Finset.sum_congr rfl es]
  have all := sum_positive_exterior A.level truth
  rw [Fin.sum_univ_succ] at all
  change (∑ x ∈ positiveExteriorGroup A.level .bounded, truth x) + _ = _ at all
  rw [bounded_positive_exterior_group] at all
  exact all

theorem original_fold_exact (explicit : LevelOneRootColumn → ℤ) (truth : I → ℤ)
    (es : ∀ k : Fin 3, ∀ i ∈ boundedOriginalSites A.level (nodeKindOfIndex k),
      explicit ((boundedOriginalPalette1 (nodeKindOfIndex k)).get
        ((A.boundedNode (nodeKindOfIndex k)).tag i)) = truth i) :
    A.originalFold explicit truth = ∑ i ∈ nodeRoots data, truth i := by
  have bounded (k : Fin 3) :
      (∑ i, explicit ((boundedOriginalPalette1 (nodeKindOfIndex k)).get i) *
          (A.boundedNode (nodeKindOfIndex k)).tally i) =
      ∑ i ∈ boundedOriginalSites A.level (nodeKindOfIndex k), truth i := by
    unfold PositiveColumnAssignment.tally
    rw [sum_by_palette, Finset.sum_congr rfl (es k)]
  unfold originalFold
  simp only [bounded, A.sum_bounded_original]
  have all := sum_positive_nodes A.level truth
  rw [Fin.sum_univ_succ] at all
  change (∑ i ∈ positiveNodeGroup A.level .bounded, truth i) + _ = _ at all
  rw [bounded_positive_node_group] at all
  exact all

noncomputable def originalRootCount (k : Fin 3) : ℤ :=
  (∑ i, (A.boundedNode (nodeKindOfIndex k)).tally i) +
  ((∑ c, (A.originalBucket .remainder k c).count) +
    (∑ c, (A.originalBucket .highPole k c).count) +
    (∑ c, (A.originalBucket .largeOrder k c).count))

theorem original_root_count_exact (k : Fin 3) :
    A.originalRootCount k = ∑ c, (A.base.node.totals k c).count := by
  have h (b : PositiveRootBucket) : (∑ c, (A.originalBucket b k c).count) =
      ∑ i ∈ positiveNodeGroup A.level b, if nodeKindIndex (D.k i) = k then (1 : ℤ) else 0 :=
    (A.base.node.positivePart A.level b).sum_counts_for_kind k
  have bnd : (∑ i, (A.boundedNode (nodeKindOfIndex k)).tally i) =
      ∑ i ∈ positiveNodeGroup A.level .bounded, if nodeKindIndex (D.k i) = k then (1 : ℤ) else 0 := by
    rw [(A.boundedNode (nodeKindOfIndex k)).total_count, bounded_positive_node_group]
    have matchSets : boundedOriginalSites A.level (nodeKindOfIndex k) =
        (boundedPositiveNodes A.level).filter (fun i => nodeKindIndex (D.k i) = k) := by
      ext i
      simp only [boundedOriginalSites, Finset.mem_filter, ← kind_index]
      exact and_congr_right (fun _ => kind_injective.eq_iff)
    rw [matchSets, ← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have all := sum_positive_nodes A.level (fun i => if nodeKindIndex (D.k i) = k then (1 : ℤ) else 0)
  rw [← A.base.node.sum_counts_for_kind] at all
  unfold originalRootCount
  rw [bnd, h .remainder, h .highPole, h .largeOrder]
  simpa only [Fin.sum_univ_four, positiveRootBucketAt, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).val = 3 from rfl, add_assoc, add_zero] using all

theorem original_count_budget (k : Fin 3) :
    A.originalRootCount k +
      (∑ i, (if (nodePalette.get i).kind = nodeKindOfIndex k then (1 : ℤ) else 0) *
        (count (nodePoles data true) A.base.nodeSmall.tag i : ℤ)) +
      (nodeBigTotals data k).count ≤
      ((Finset.univ : Finset I).filter fun i => nodeKindIndex (D.k i) = k).card := by
  rw [A.original_root_count_exact]
  exact original_count_total data A.base.node A.base.nodeSmall k

theorem source_count_budget :
    (∑ i, (exteriorPalette i).sourceOrder * (count (exteriorPoles data true) A.base.exteriorSmall.tag i : ℤ)) +
      (∑ k, A.originalRootCount k) ≤ data.source.natDegree := by
  simp only [A.original_root_count_exact]
  exact source_count_totals_le data A.base.inputs A.base.cap A.base.exteriorSmall A.base.node

theorem tau_fold_exact :
    A.exteriorFold (fun _ => 1) (tauOrder data) +
      A.originalFold (fun _ => 1) (nodeTau data) = data.d.natDegree := by
  have ex := A.exterior_fold_exact (fun _ => (1 : ℤ)) (tauOrder data)
    (fun x hx => by
      have h := (show positiveRootBucket .bounded A.level.modeledOrder
        (tauOrder data x) (leadingOrder D x) (middleExteriorOrder D x) (ROrder data x) from
          (Finset.mem_filter.mp hx).2).1
      rw [A.order_eq] at h; exact h.symm)
  have no := A.original_fold_exact (fun _ => (1 : ℤ)) (nodeTau data)
    (fun k i hi => by
      have h := (show positiveRootBucket .bounded A.level.modeledOrder (nodeTau data i)
        (nodeLeading D i) (nodeMiddle D i) (nodeROrder data i) from
          (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2).1
      rw [A.order_eq] at h; exact h.symm)
  rw [ex, no, ← tau_exact_degree data, sum_beta_roots_split]
  simp only [node_tau_mapped]

theorem R_fold_exact :
    A.exteriorFold LevelOneRootColumn.order (ROrder data) +
      A.originalFold LevelOneRootColumn.order (nodeROrder data) =
      ∑ x ∈ betaRoots data, ROrder data x := by
  rw [A.exterior_fold_exact _ _ (fun x hx => (A.boundedExterior.fits x hx).1),
      A.original_fold_exact _ _ (fun k i hi => ((A.boundedNode (nodeKindOfIndex k)).fits i hi).1),
      sum_beta_roots_split]
  simp only [node_rOrder_mapped]

theorem phi_fold_bound :
    A.exteriorFold (fun c => c.leading + c.middle) (fun x => leadingOrder D x + middleExteriorOrder D x) +
      A.originalFold (fun c => c.leading + c.middle - 1) (fun i => nodeLeading D i + nodeMiddle D i - 1) ≤
      2 * betaFirstDegree data := by
  have ex := A.exterior_fold_le (fun c => c.leading + c.middle)
    (fun x => leadingOrder D x + middleExteriorOrder D x) (fun x => leadingOrder D x + middleExteriorOrder D x)
    (fun x hx => add_le_add (A.boundedExterior.fits x hx).2.1 (A.boundedExterior.fits x hx).2.2)
    (fun _ _ _ => le_rfl)
  have no := A.original_fold_le (fun c => c.leading + c.middle - 1)
    (fun i => nodeLeading D i + nodeMiddle D i - 1) (fun i => nodeLeading D i + nodeMiddle D i - 1)
    (fun k i hi => sub_le_sub_right (add_le_add ((A.boundedNode (nodeKindOfIndex k)).fits i hi).2.1
      ((A.boundedNode (nodeKindOfIndex k)).fits i hi).2.2) 1)
    (fun _ _ _ => le_rfl)
  have h := beta_level_zero_first_budget data A.base.inputs A.base.cap
  rw [sum_beta_roots_split] at h
  have exterior (x : L) (hx : x ∈ exteriorRoots data) :
      leadingOrder D x + middleOrder D x - sourceOrder data x = leadingOrder D x + middleExteriorOrder D x := by
    rw [exterior_middle_eq D A.base.inputs.middle x (exteriorRoots_outside data x hx),
      exterior_root_source_order data A.base.inputs x hx, sub_zero]
  have original (i : I) (hi : i ∈ nodeRoots data) :
      leadingOrder D (nativeDomainEmbedding i) + middleOrder D (nativeDomainEmbedding i) -
      sourceOrder data (nativeDomainEmbedding i) = nodeLeading D i + nodeMiddle D i - 1 := by
    rw [node_leading_mapped, node_middle_mapped D A.base.inputs.middle,
      original_root_source_order data A.base.inputs A.base.cap i hi]
  rw [Finset.sum_congr rfl exterior, Finset.sum_congr rfl original] at h
  exact (add_le_add ex no).trans h

noncomputable def poleLeading : ℤ :=
  (∑ i, (exteriorPalette i).leading * (count (exteriorPoles data true) A.base.exteriorSmall.tag i : ℤ)) +
  (exteriorBigTotals data).leading +
  (∑ i, (nodePalette.get i).leading * (count (nodePoles data true) A.base.nodeSmall.tag i : ℤ)) +
  (∑ k, (nodeBigTotals data k).leading)

theorem leading_fold_budget :
    A.exteriorFold LevelOneRootColumn.leading (leadingOrder D) +
      A.originalFold LevelOneRootColumn.leading (nodeLeading D) + A.poleLeading ≤ (D.gj 2).natDegree := by
  have e := A.exterior_fold_le LevelOneRootColumn.leading (leadingOrder D) (leadingOrder D)
    (fun x hx => (A.boundedExterior.fits x hx).2.1) (fun _ _ _ => le_rfl)
  have n := A.original_fold_le LevelOneRootColumn.leading (nodeLeading D) (nodeLeading D)
    (fun k i hi => ((A.boundedNode (nodeKindOfIndex k)).fits i hi).2.1) (fun _ _ _ => le_rfl)
  have pay := A.base.representedLeading_le
  unfold J0Ledger.representedLeading at pay
  simp only [ExteriorRootAssignment.totals, NodeRootAssignment.totals] at pay
  rw [A.base.exterior.sum_groups (fun _ => leadingOrder D), A.base.node.sum_groups (fun _ _ => nodeLeading D)] at pay
  unfold poleLeading
  linarith only [e, n, pay]

noncomputable def foldedLeadingResidual : ℤ :=
  ((D.gj 2).natDegree : ℤ) -
    (A.exteriorFold LevelOneRootColumn.leading (leadingOrder D) +
      A.originalFold LevelOneRootColumn.leading (nodeLeading D) + A.poleLeading)

theorem folded_leading_residual_nonnegative : 0 ≤ A.foldedLeadingResidual :=
  sub_nonneg.mpr A.leading_fold_budget

theorem signed_R_fold :
    spatialDegree data.R =
      A.exteriorFold LevelOneRootColumn.order (ROrder data) +
      A.originalFold LevelOneRootColumn.order (nodeROrder data) +
      (∑ x ∈ offRootZeros data, ROrder data x) -
      (∑ i, (exteriorPalette i).order * (count (exteriorPoles data true) A.base.exteriorSmall.tag i : ℤ)) -
      (exteriorBigTotals data).pole +
      (∑ i, NodePole.rho (nodePalette.get i).pole * (count (nodePoles data true) A.base.nodeSmall.tag i : ℤ)) -
      (∑ k, (nodeBigTotals data k).pole) := by
  have h := rho_totals data A.base.exterior A.base.node A.base.exteriorSmall A.base.nodeSmall
  have root := (root_totals_exact data A.base.exterior A.base.node).2
  have new := A.R_fold_exact
  linarith only [h, root, new]

private theorem high_kind (n : ℕ) : nodeKind n = NodePole.Kind.H ↔ 2 ≤ n := by
  rcases n with _ | (_ | n)
  · simp [nodeKind]
  · simp [nodeKind]
  · constructor <;> intro <;> first | omega | rfl

private theorem high_index (n : ℕ) : nodeKindIndex n = 0 ↔ 2 ≤ n := by
  rcases n with _ | (_ | n)
  · decide
  · decide
  · constructor <;> intro <;> first | omega | rfl

noncomputable def eligibleBoundedColumns : ℤ :=
  ∑ i, if ((boundedOriginalPalette1 .H).get i).leading ≤ 1 ∧
    0 < ((boundedOriginalPalette1 .H).get i).order then (A.boundedNode .H).tally i else 0

noncomputable def highAggregateCount : ℤ :=
  (∑ c, (A.originalBucket .remainder 0 c).count) +
    (∑ c, (A.originalBucket .highPole 0 c).count) +
    (∑ c, (A.originalBucket .largeOrder 0 c).count)

theorem eligible_high_budget (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.k i = 3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0) :
    (D.n3 : ℤ) ≤ (∑ x ∈ offRootZeros data, ROrder data x) + A.eligibleBoundedColumns + A.highAggregateCount := by
  let bounded := boundedOriginalSites A.level .H
  let high := (nodeRoots data).filter fun i => 2 ≤ D.k i
  let agg := high \ bounded
  let T := A.boundedNode .H
  let lead : I → ℤ := fun i => ((boundedOriginalPalette1 .H).get (T.tag i)).leading
  let rho : I → ℤ := fun i => ((boundedOriginalPalette1 .H).get (T.tag i)).order
  have subset : bounded ⊆ high := by
    intro i hi
    obtain ⟨h, k⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, (high_kind _).mp k⟩
  have cover : eligibleThreeRoots data ⊆ bounded ∪ agg := by
    intro i hi
    by_cases b : i ∈ bounded
    · exact Finset.mem_union_left _ b
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2.1⟩, b⟩)
  have col (i : I) (hi : i ∈ bounded) : lead i ≤ nodeLeading D i ∧ rho i = nodeROrder data i :=
    ⟨(T.fits i hi).2.1, (T.fits i hi).1⟩
  have tally := native_three_packed_tally data A.base.inputs cap primitive bounded agg lead rho cover col
  have eligible : A.eligibleBoundedColumns = (bounded.filter fun i => lead i ≤ 1 ∧ 0 < rho i).card := by
    have h := sum_by_palette bounded T.tag (fun i =>
      if ((boundedOriginalPalette1 .H).get i).leading ≤ 1 ∧
        0 < ((boundedOriginalPalette1 .H).get i).order then (1 : ℤ) else 0)
    unfold eligibleBoundedColumns
    simp only [PositiveColumnAssignment.tally]
    have one : (∑ i ∈ bounded.filter (fun i => lead i ≤ 1 ∧ 0 < rho i), (1 : ℤ)) =
        ((bounded.filter fun i => lead i ≤ 1 ∧ 0 < rho i).card : ℤ) := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [← one, Finset.sum_filter]
    simpa only [ite_mul, one_mul, zero_mul, lead, rho] using h
  have count : A.originalRootCount 0 = high.card := by
    rw [A.original_root_count_exact, A.base.node.sum_counts_for_kind]
    unfold high
    simp only [high_index, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have decomp : A.originalRootCount 0 = (bounded.card : ℤ) + A.highAggregateCount := by
    unfold originalRootCount highAggregateCount
    rw [show nodeKindOfIndex (0 : Fin 3) = NodePole.Kind.H by rfl, (A.boundedNode .H).total_count]
  have card : (agg.card : ℤ) = (high.card : ℤ) - bounded.card := by
    unfold agg
    rw [Finset.card_sdiff_of_subset subset, Nat.cast_sub (Finset.card_le_card subset)]
  linarith only [tally, eligible, count, decomp, card]

end J0H1Ledger

/-! ### Closed-form slot assignment `j0h1Point` matching `BetaKernel6410.J0H1.rows` -/

def bktOfFin3 : Fin 3 → PositiveRootBucket
  | ⟨0, _⟩ => .remainder
  | ⟨1, _⟩ => .highPole
  | ⟨_, _⟩ => .largeOrder

def extBktSlot (b sh : Fin 3) (fld : Fin 6) : ℕ := 41 + 18 * sh.val + 6 * b.val + fld.val
def origBase (k : Fin 3) : ℕ := match k.val with | 0 => 156 | 1 => 335 | _ => 513
def origBktSlot (k b : Fin 3) (sh : Fin 7) (fld : Fin 6) : ℕ :=
  origBase k + 18 * sh.val + 6 * b.val + fld.val
def nodePoleSlot (i : Fin 66) : ℕ :=
  if i.val < 22 then 282 + i.val else if i.val < 45 then 461 + (i.val - 22) else 639 + (i.val - 45)
def nodeColBase : NodePole.Kind → ℕ | .H => 131 | .T => 308 | .B => 489

def extBktField (t : ExteriorRootTotals) (fld : Fin 6) : ℤ :=
  match fld.val with | 0 => t.tau | 1 => t.count | 2 => t.leading | 3 => t.middle | 4 => t.planePole | _ => t.ROrder

def origBktField (t : NodeRootTotals) (fld : Fin 6) : ℤ :=
  match fld.val with | 0 => t.count | 1 => t.tau | 2 => t.leading | 3 => t.middle | 4 => t.planePole | _ => t.ROrder

noncomputable def j0h1Point {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : J0H1Ledger data) (kd : KerD45KData S) (idx : ℕ) : ℚ :=
  if idx = 0 then 1
  else if idx = 1 then (j0Weight D : ℚ)
  else if idx = 2 then (D.gj 2).natDegree
  else if idx = 3 then ((D.gj 1).natDegree : ℚ) - 2097152
  else if idx = 4 then data.e.natDegree
  else if idx = 5 then (data.source.natDegree : ℚ) - 8 * data.e.natDegree
  else if idx = 6 then betaFirstDegree data
  else if idx = 7 then 0
  else if idx = 8 then ((∑ z ∈ offRootZeros data, ROrder data z : ℤ) : ℚ)
  else if idx = 9 then B.foldedLeadingResidual
  else if idx = 10 then (D.n0 : ℚ) + D.n1
  else if idx = 11 then spatialDegree data.R
  else if idx = 12 then 0
  else if idx = 13 then largeRootExcess B.level
  else if h : 14 ≤ idx ∧ idx < 36 then
    (B.boundedExterior.tally ⟨idx - 14, by change idx - 14 < 22; omega⟩ : ℚ)
  else if h : 41 ≤ idx ∧ idx < 95 then
    let off := idx - 41
    (extBktField (B.exteriorBucket (bktOfFin3 ⟨(off % 18) / 6, by omega⟩) ⟨off / 18, by omega⟩) ⟨off % 6, by omega⟩ : ℚ)
  else if h : 95 ≤ idx ∧ idx < 127 then
    (count (exteriorPoles data true) B.base.exteriorSmall.tag ⟨idx - 95, by omega⟩ : ℚ)
  else if idx = 127 then (exteriorBigTotals data).leading
  else if idx = 128 then (exteriorBigTotals data).middle
  else if idx = 129 then (exteriorBigTotals data).pole
  else if idx = 130 then (exteriorBigTotals data).count
  else if h : 131 ≤ idx ∧ idx < 155 then
    ((B.boundedNode .H).tally ⟨idx - 131, by change idx - 131 < 24; omega⟩ : ℚ)
  else if h : 156 ≤ idx ∧ idx < 282 then
    let off := idx - 156
    (origBktField (B.originalBucket (bktOfFin3 ⟨(off % 18) / 6, by omega⟩) 0 ⟨off / 18, by omega⟩) ⟨off % 6, by omega⟩ : ℚ)
  else if h : 282 ≤ idx ∧ idx < 304 then
    (count (nodePoles data true) B.base.nodeSmall.tag (nodePaletteIndex ⟨idx - 282, by omega⟩) : ℚ)
  else if idx = 304 then (nodeBigTotals data 0).count
  else if idx = 305 then (nodeBigTotals data 0).leading
  else if idx = 306 then (nodeBigTotals data 0).middle
  else if idx = 307 then (nodeBigTotals data 0).pole
  else if h : 308 ≤ idx ∧ idx < 331 then
    ((B.boundedNode .T).tally ⟨idx - 308, by change idx - 308 < 23; omega⟩ : ℚ)
  else if h : 335 ≤ idx ∧ idx < 461 then
    let off := idx - 335
    (origBktField (B.originalBucket (bktOfFin3 ⟨(off % 18) / 6, by omega⟩) 1 ⟨off / 18, by omega⟩) ⟨off % 6, by omega⟩ : ℚ)
  else if h : 461 ≤ idx ∧ idx < 484 then
    (count (nodePoles data true) B.base.nodeSmall.tag (nodePaletteIndex ⟨idx - 461 + 22, by omega⟩) : ℚ)
  else if idx = 484 then (nodeBigTotals data 1).count
  else if idx = 485 then (nodeBigTotals data 1).leading
  else if idx = 486 then (nodeBigTotals data 1).middle
  else if idx = 487 then (nodeBigTotals data 1).pole
  else if idx = 488 then 0
  else if h : 489 ≤ idx ∧ idx < 511 then
    ((B.boundedNode .B).tally ⟨idx - 489, by change idx - 489 < 22; omega⟩ : ℚ)
  else if h : 513 ≤ idx ∧ idx < 639 then
    let off := idx - 513
    (origBktField (B.originalBucket (bktOfFin3 ⟨(off % 18) / 6, by omega⟩) 2 ⟨off / 18, by omega⟩) ⟨off % 6, by omega⟩ : ℚ)
  else if h : 639 ≤ idx ∧ idx < 660 then
    (count (nodePoles data true) B.base.nodeSmall.tag (nodePaletteIndex ⟨idx - 639 + 45, by omega⟩) : ℚ)
  else if idx = 660 then (nodeBigTotals data 2).count
  else if idx = 661 then (nodeBigTotals data 2).leading
  else if idx = 662 then (nodeBigTotals data 2).middle
  else if idx = 663 then (nodeBigTotals data 2).pole
  else if idx = 664 then 0
  else if idx = 665 then D.n0
  else if idx = 666 then D.n3
  else if idx = 667 then J0Ledger.finiteOneCount D
  else if idx = 668 then J0Ledger.exceptionalCount D
  else if idx = 669 then D.W_F
  else if idx = 671 then D.n1
  else if idx = 674 then J0Ledger.taxDegree D
  else if h : 676 ≤ idx ∧ idx < 725 then
    pointB S kd ⟨idx - 676, by omega⟩
  else 0

/-! ### Slot evaluation lemmas for `j0h1Point` -/

section PointEval

private theorem eval_nil (x : ℕ → ℚ) : BetaKernel6410.eval x [] = 0 := rfl
private theorem eval_cons (x : ℕ → ℚ) (i : ℕ) (c : ℤ) (l : LinearForm) :
    BetaKernel6410.eval x ((i, c) :: l) = (c : ℚ) * x i + BetaKernel6410.eval x l := rfl
private theorem extBktField_0 (t : ExteriorRootTotals) : extBktField t 0 = t.tau := rfl
private theorem extBktField_1 (t : ExteriorRootTotals) : extBktField t 1 = t.count := rfl
private theorem extBktField_2 (t : ExteriorRootTotals) : extBktField t 2 = t.leading := rfl
private theorem extBktField_3 (t : ExteriorRootTotals) : extBktField t 3 = t.middle := rfl
private theorem extBktField_4 (t : ExteriorRootTotals) : extBktField t 4 = t.planePole := rfl
private theorem extBktField_5 (t : ExteriorRootTotals) : extBktField t 5 = t.ROrder := rfl
private theorem origBktField_0 (t : NodeRootTotals) : origBktField t 0 = t.count := rfl
private theorem origBktField_1 (t : NodeRootTotals) : origBktField t 1 = t.tau := rfl
private theorem origBktField_2 (t : NodeRootTotals) : origBktField t 2 = t.leading := rfl
private theorem origBktField_3 (t : NodeRootTotals) : origBktField t 3 = t.middle := rfl
private theorem origBktField_4 (t : NodeRootTotals) : origBktField t 4 = t.planePole := rfl
private theorem origBktField_5 (t : NodeRootTotals) : origBktField t 5 = t.ROrder := rfl
private theorem bktOfFin3_0 : bktOfFin3 0 = .remainder := rfl
private theorem bktOfFin3_1 : bktOfFin3 1 = .highPole := rfl
private theorem bktOfFin3_2 : bktOfFin3 2 = .largeOrder := rfl

variable {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
variable {data : NativeFlatBetaData S p q r} (B : J0H1Ledger data) (kd : KerD45KData S)

theorem pt_0 : j0h1Point B kd 0 = 1 := rfl
theorem pt_1 : j0h1Point B kd 1 = (j0Weight D : ℚ) := rfl
theorem pt_2 : j0h1Point B kd 2 = (D.gj 2).natDegree := rfl
theorem pt_3 : j0h1Point B kd 3 = ((D.gj 1).natDegree : ℚ) - 2097152 := rfl
theorem pt_4 : j0h1Point B kd 4 = data.e.natDegree := rfl
theorem pt_5 : j0h1Point B kd 5 = (data.source.natDegree : ℚ) - 8 * data.e.natDegree := rfl
theorem pt_6 : j0h1Point B kd 6 = betaFirstDegree data := rfl
theorem pt_7 : j0h1Point B kd 7 = 0 := rfl
theorem pt_8 : j0h1Point B kd 8 = ((∑ z ∈ offRootZeros data, ROrder data z : ℤ) : ℚ) := rfl
theorem pt_9 : j0h1Point B kd 9 = B.foldedLeadingResidual := rfl
theorem pt_10 : j0h1Point B kd 10 = (D.n0 : ℚ) + D.n1 := rfl
theorem pt_11 : j0h1Point B kd 11 = spatialDegree data.R := rfl
theorem pt_12 : j0h1Point B kd 12 = 0 := rfl
theorem pt_13 : j0h1Point B kd 13 = largeRootExcess B.level := rfl
theorem pt_127 : j0h1Point B kd 127 = (exteriorBigTotals data).leading := rfl
theorem pt_129 : j0h1Point B kd 129 = (exteriorBigTotals data).pole := rfl
theorem pt_130 : j0h1Point B kd 130 = (exteriorBigTotals data).count := rfl
theorem pt_304 : j0h1Point B kd 304 = (nodeBigTotals data 0).count := rfl
theorem pt_305 : j0h1Point B kd 305 = (nodeBigTotals data 0).leading := rfl
theorem pt_307 : j0h1Point B kd 307 = (nodeBigTotals data 0).pole := rfl
theorem pt_484 : j0h1Point B kd 484 = (nodeBigTotals data 1).count := rfl
theorem pt_485 : j0h1Point B kd 485 = (nodeBigTotals data 1).leading := rfl
theorem pt_487 : j0h1Point B kd 487 = (nodeBigTotals data 1).pole := rfl
theorem pt_488 : j0h1Point B kd 488 = 0 := rfl
theorem pt_660 : j0h1Point B kd 660 = (nodeBigTotals data 2).count := rfl
theorem pt_661 : j0h1Point B kd 661 = (nodeBigTotals data 2).leading := rfl
theorem pt_663 : j0h1Point B kd 663 = (nodeBigTotals data 2).pole := rfl
theorem pt_664 : j0h1Point B kd 664 = 0 := rfl
theorem pt_665 : j0h1Point B kd 665 = D.n0 := rfl
theorem pt_666 : j0h1Point B kd 666 = D.n3 := rfl
theorem pt_667 : j0h1Point B kd 667 = J0Ledger.finiteOneCount D := rfl
theorem pt_668 : j0h1Point B kd 668 = J0Ledger.exceptionalCount D := rfl
theorem pt_669 : j0h1Point B kd 669 = D.W_F := rfl
theorem pt_671 : j0h1Point B kd 671 = D.n1 := rfl
theorem pt_674 : j0h1Point B kd 674 = J0Ledger.taxDegree D := rfl

theorem pt_extCol (i : Fin 22) :
    j0h1Point B kd (14 + i.val) = (B.boundedExterior.tally ⟨i.val, i.isLt⟩ : ℚ) := by
  have hi := i.isLt
  dsimp only [j0h1Point]
  repeat (first | rw [ite_eq_right (by omega)] | rw [dite_eq_left (by omega)])
  congr 2; ext; dsimp only; omega

theorem pt_nodeColH (i : Fin 24) :
    j0h1Point B kd (131 + i.val) = ((B.boundedNode .H).tally ⟨i.val, i.isLt⟩ : ℚ) := by
  have hi := i.isLt
  dsimp only [j0h1Point]
  repeat (first | rw [ite_eq_right (by omega)] | rw [dite_eq_right (by omega)] | rw [dite_eq_left (by omega)])
  congr 2; ext; dsimp only; omega

theorem pt_nodeColT (i : Fin 23) :
    j0h1Point B kd (308 + i.val) = ((B.boundedNode .T).tally ⟨i.val, i.isLt⟩ : ℚ) := by
  have hi := i.isLt
  dsimp only [j0h1Point]
  repeat (first | rw [ite_eq_right (by omega)] | rw [dite_eq_right (by omega)] | rw [dite_eq_left (by omega)])
  congr 2; ext; dsimp only; omega

theorem pt_nodeColB (i : Fin 22) :
    j0h1Point B kd (489 + i.val) = ((B.boundedNode .B).tally ⟨i.val, i.isLt⟩ : ℚ) := by
  have hi := i.isLt
  dsimp only [j0h1Point]
  repeat (first | rw [ite_eq_right (by omega)] | rw [dite_eq_right (by omega)] | rw [dite_eq_left (by omega)])
  congr 2; ext; dsimp only; omega

theorem pt_extPole (i : Fin 32) :
    j0h1Point B kd (95 + i.val) = (count (exteriorPoles data true) B.base.exteriorSmall.tag i : ℚ) := by
  have hi := i.isLt
  dsimp only [j0h1Point]
  repeat (first | rw [ite_eq_right (by omega)] | rw [dite_eq_right (by omega)] | rw [dite_eq_left (by omega)])
  congr 2; ext; dsimp only; omega

theorem pt_nodePole (i : Fin 66) :
    j0h1Point B kd (nodePoleSlot i) = (count (nodePoles data true) B.base.nodeSmall.tag (nodePaletteIndex i) : ℚ) := by
  have hi := i.isLt
  unfold nodePoleSlot
  split_ifs <;> (
    dsimp only [j0h1Point]
    repeat (first | rw [ite_eq_right (by omega)] | rw [dite_eq_right (by omega)] | rw [dite_eq_left (by omega)])
    congr 3; ext; dsimp only; omega)

theorem pt_extBkt (b sh : Fin 3) (fld : Fin 6) :
    j0h1Point B kd (extBktSlot b sh fld) = (extBktField (B.exteriorBucket (bktOfFin3 b) sh) fld : ℚ) := by
  have hb := b.isLt; have hs := sh.isLt; have hf := fld.isLt
  unfold extBktSlot
  dsimp only [j0h1Point]
  repeat (first | rw [ite_eq_right (by omega)] | rw [dite_eq_right (by omega)] | rw [dite_eq_left (by omega)])
  congr 1; congr 1
  · congr 1
    · congr 1; ext; dsimp only; omega
    · ext; dsimp only; omega
  · ext; dsimp only; omega

private theorem pt_origBkt0 (b : Fin 3) (sh : Fin 7) (fld : Fin 6) :
    j0h1Point B kd (origBktSlot 0 b sh fld) = (origBktField (B.originalBucket (bktOfFin3 b) 0 sh) fld : ℚ) := by
  have hb := b.isLt; have hs := sh.isLt; have hf := fld.isLt
  change j0h1Point B kd (156 + 18 * sh.val + 6 * b.val + fld.val) = _
  dsimp only [j0h1Point]
  repeat (first | rw [ite_eq_right (by omega)] | rw [dite_eq_right (by omega)] | rw [dite_eq_left (by omega)])
  have h1 : (⟨((156 + 18 * sh.val + 6 * b.val + fld.val - 156) % 18) / 6, by omega⟩ : Fin 3) = b := by ext; dsimp only; omega
  have h2 : (⟨(156 + 18 * sh.val + 6 * b.val + fld.val - 156) / 18, by omega⟩ : Fin 7) = sh := by ext; dsimp only; omega
  have h3 : (⟨(156 + 18 * sh.val + 6 * b.val + fld.val - 156) % 6, by omega⟩ : Fin 6) = fld := by ext; dsimp only; omega
  rw [h1, h2, h3]

private theorem pt_origBkt1 (b : Fin 3) (sh : Fin 7) (fld : Fin 6) :
    j0h1Point B kd (origBktSlot 1 b sh fld) = (origBktField (B.originalBucket (bktOfFin3 b) 1 sh) fld : ℚ) := by
  have hb := b.isLt; have hs := sh.isLt; have hf := fld.isLt
  change j0h1Point B kd (335 + 18 * sh.val + 6 * b.val + fld.val) = _
  dsimp only [j0h1Point]
  repeat (first | rw [ite_eq_right (by omega)] | rw [dite_eq_right (by omega)] | rw [dite_eq_left (by omega)])
  have h1 : (⟨((335 + 18 * sh.val + 6 * b.val + fld.val - 335) % 18) / 6, by omega⟩ : Fin 3) = b := by ext; dsimp only; omega
  have h2 : (⟨(335 + 18 * sh.val + 6 * b.val + fld.val - 335) / 18, by omega⟩ : Fin 7) = sh := by ext; dsimp only; omega
  have h3 : (⟨(335 + 18 * sh.val + 6 * b.val + fld.val - 335) % 6, by omega⟩ : Fin 6) = fld := by ext; dsimp only; omega
  rw [h1, h2, h3]

private theorem pt_origBkt2 (b : Fin 3) (sh : Fin 7) (fld : Fin 6) :
    j0h1Point B kd (origBktSlot 2 b sh fld) = (origBktField (B.originalBucket (bktOfFin3 b) 2 sh) fld : ℚ) := by
  have hb := b.isLt; have hs := sh.isLt; have hf := fld.isLt
  change j0h1Point B kd (513 + 18 * sh.val + 6 * b.val + fld.val) = _
  dsimp only [j0h1Point]
  repeat (first | rw [ite_eq_right (by omega)] | rw [dite_eq_right (by omega)] | rw [dite_eq_left (by omega)])
  have h1 : (⟨((513 + 18 * sh.val + 6 * b.val + fld.val - 513) % 18) / 6, by omega⟩ : Fin 3) = b := by ext; dsimp only; omega
  have h2 : (⟨(513 + 18 * sh.val + 6 * b.val + fld.val - 513) / 18, by omega⟩ : Fin 7) = sh := by ext; dsimp only; omega
  have h3 : (⟨(513 + 18 * sh.val + 6 * b.val + fld.val - 513) % 6, by omega⟩ : Fin 6) = fld := by ext; dsimp only; omega
  rw [h1, h2, h3]

theorem pt_origBkt (k b : Fin 3) (sh : Fin 7) (fld : Fin 6) :
    j0h1Point B kd (origBktSlot k b sh fld) = (origBktField (B.originalBucket (bktOfFin3 b) k sh) fld : ℚ) := by
  fin_cases k
  · exact pt_origBkt0 B kd b sh fld
  · exact pt_origBkt1 B kd b sh fld
  · exact pt_origBkt2 B kd b sh fld

theorem pt_table (i : Fin 49) : j0h1Point B kd (676 + i.val) = pointB S kd i := by
  have hi := i.isLt
  dsimp only [j0h1Point]
  repeat (first | rw [ite_eq_right (by omega)] | rw [dite_eq_right (by omega)] | rw [dite_eq_left (by omega)])
  congr 1; ext; dsimp only; omega

/-! ### Generic computable `LinearForm` builders + exact evaluation proofs -/

theorem eval_finRange {n : ℕ} (x : ℕ → ℚ) (slot : Fin n → ℕ) (coeff : Fin n → ℤ) :
    BetaKernel6410.eval x ((List.finRange n).map fun i => (slot i, coeff i)) =
      ∑ i : Fin n, (coeff i : ℚ) * x (slot i) := by
  unfold BetaKernel6410.eval
  rw [List.map_map, ← Fin.sum_univ_def]
  rfl

theorem eval_extBktLinear (b : Fin 3) (c_cnt c_tau c_a c_H c_r : ℤ) :
    BetaKernel6410.eval (j0h1Point B kd)
      ((List.finRange 3).flatMap fun sh =>
        [(extBktSlot b sh 1, c_cnt), (extBktSlot b sh 0, c_tau),
         (extBktSlot b sh 2, c_a), (extBktSlot b sh 3, c_H), (extBktSlot b sh 5, c_r)]) =
    ((∑ x ∈ positiveExteriorGroup B.level (bktOfFin3 b),
      (c_cnt + c_tau * tauOrder data x + c_a * leadingOrder D x +
       c_H * middleExteriorOrder D x + c_r * ROrder data x) : ℤ) : ℚ) := by
  have hflat : ∀ (l : List (Fin 3)) (f : Fin 3 → LinearForm),
      BetaKernel6410.eval (j0h1Point B kd) (l.flatMap f) = (l.map fun i => BetaKernel6410.eval (j0h1Point B kd) (f i)).sum := by
    intro l f; induction l with
    | nil => simp [BetaKernel6410.eval]
    | cons a t ih => rw [List.flatMap_cons, BetaKernel6410.eval_append, List.map_cons, List.sum_cons, ih]
  rw [hflat, ← Fin.sum_univ_def]
  have hterm (sh : Fin 3) :
      BetaKernel6410.eval (j0h1Point B kd)
        [(extBktSlot b sh 1, c_cnt), (extBktSlot b sh 0, c_tau),
         (extBktSlot b sh 2, c_a), (extBktSlot b sh 3, c_H), (extBktSlot b sh 5, c_r)] =
      ((c_cnt * (B.exteriorBucket (bktOfFin3 b) sh).count +
        c_tau * (B.exteriorBucket (bktOfFin3 b) sh).tau +
        c_a * (B.exteriorBucket (bktOfFin3 b) sh).leading +
        c_H * (B.exteriorBucket (bktOfFin3 b) sh).middle +
        c_r * (B.exteriorBucket (bktOfFin3 b) sh).ROrder : ℤ) : ℚ) := by
    simp only [eval_cons, eval_nil, pt_extBkt, extBktField_0, extBktField_1, extBktField_2, extBktField_3, extBktField_5]
    push_cast; ring
  simp only [hterm, ← Int.cast_sum]
  apply congrArg (fun z : ℤ => (z : ℚ))
  have hpart := (B.base.exterior.positivePart B.level (bktOfFin3 b)).sum_groups
    (fun _ x => c_cnt + c_tau * tauOrder data x + c_a * leadingOrder D x +
      c_H * middleExteriorOrder D x + c_r * ROrder data x)
  rw [← hpart]
  apply Finset.sum_congr rfl; intro sh _
  simp only [J0H1Ledger.exteriorBucket, ExteriorRootAssignment.totals, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, mul_comm _ c_cnt, ← Finset.mul_sum]

theorem eval_origBktLinear (k b : Fin 3) (c_cnt c_tau c_a c_H c_r : ℤ) :
    BetaKernel6410.eval (j0h1Point B kd)
      ((List.finRange 7).flatMap fun sh =>
        [(origBktSlot k b sh 0, c_cnt - c_H * nodeShift k), (origBktSlot k b sh 1, c_tau),
         (origBktSlot k b sh 2, c_a), (origBktSlot k b sh 3, c_H), (origBktSlot k b sh 5, c_r)]) =
    ((∑ i ∈ (positiveNodeGroup B.level (bktOfFin3 b)).filter (fun i => nodeKindIndex (D.k i) = k),
      (c_cnt + c_tau * nodeTau data i + c_a * nodeLeading D i +
       c_H * nodeMiddle D i + c_r * nodeROrder data i) : ℤ) : ℚ) := by
  have hflat : ∀ (l : List (Fin 7)) (f : Fin 7 → LinearForm),
      BetaKernel6410.eval (j0h1Point B kd) (l.flatMap f) = (l.map fun i => BetaKernel6410.eval (j0h1Point B kd) (f i)).sum := by
    intro l f; induction l with
    | nil => simp [BetaKernel6410.eval]
    | cons a t ih => rw [List.flatMap_cons, BetaKernel6410.eval_append, List.map_cons, List.sum_cons, ih]
  rw [hflat, ← Fin.sum_univ_def]
  have hterm (sh : Fin 7) :
      BetaKernel6410.eval (j0h1Point B kd)
        [(origBktSlot k b sh 0, c_cnt - c_H * nodeShift k), (origBktSlot k b sh 1, c_tau),
         (origBktSlot k b sh 2, c_a), (origBktSlot k b sh 3, c_H), (origBktSlot k b sh 5, c_r)] =
      (((c_cnt - c_H * nodeShift k) * (B.originalBucket (bktOfFin3 b) k sh).count +
        c_tau * (B.originalBucket (bktOfFin3 b) k sh).tau +
        c_a * (B.originalBucket (bktOfFin3 b) k sh).leading +
        c_H * (B.originalBucket (bktOfFin3 b) k sh).middle +
        c_r * (B.originalBucket (bktOfFin3 b) k sh).ROrder : ℤ) : ℚ) := by
    simp only [eval_cons, eval_nil, pt_origBkt, origBktField_0, origBktField_1, origBktField_2, origBktField_3, origBktField_5]
    push_cast; ring
  simp only [hterm, ← Int.cast_sum]
  apply congrArg (fun z : ℤ => (z : ℚ))
  let g : I → ℤ := fun i => c_cnt + c_tau * nodeTau data i + c_a * nodeLeading D i + c_H * nodeMiddle D i + c_r * nodeROrder data i
  have htot (sh : Fin 7) :
      (c_cnt - c_H * nodeShift k) * ((B.base.node.positivePart B.level (bktOfFin3 b)).totals k sh).count +
      c_tau * ((B.base.node.positivePart B.level (bktOfFin3 b)).totals k sh).tau +
      c_a * ((B.base.node.positivePart B.level (bktOfFin3 b)).totals k sh).leading +
      c_H * ((B.base.node.positivePart B.level (bktOfFin3 b)).totals k sh).middle +
      c_r * ((B.base.node.positivePart B.level (bktOfFin3 b)).totals k sh).ROrder =
      ∑ i ∈ (B.base.node.positivePart B.level (bktOfFin3 b)).group k sh, g i := by
    simp only [g, NodeRootAssignment.totals, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
  simp only [J0H1Ledger.originalBucket, htot]
  have hsum := sum_palette (s := (positiveNodeGroup B.level (bktOfFin3 b)).filter (fun i => nodeKindIndex (D.k i) = k))
    (B.base.node.positivePart B.level (bktOfFin3 b)).tag (fun _ => g)
  rw [← hsum]
  apply Finset.sum_congr rfl; intro sh _
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext i; simp only [NodeRootAssignment.group, Finset.mem_filter, and_assoc]

def extFoldForm (f : LevelOneRootColumn → ℤ) (c_cnt c_tau c_a c_H c_r : ℤ) : LinearForm :=
  ((List.finRange 22).map fun i => (14 + i.val, f (boundedExteriorPalette1.get ⟨i.val, i.isLt⟩))) ++
  ((List.finRange 3).flatMap fun b =>
    (List.finRange 3).flatMap fun sh =>
      [(extBktSlot b sh 1, c_cnt), (extBktSlot b sh 0, c_tau),
       (extBktSlot b sh 2, c_a), (extBktSlot b sh 3, c_H), (extBktSlot b sh 5, c_r)])

theorem eval_extFoldForm (f : LevelOneRootColumn → ℤ) (c_cnt c_tau c_a c_H c_r : ℤ) :
    BetaKernel6410.eval (j0h1Point B kd) (extFoldForm f c_cnt c_tau c_a c_H c_r) =
      (B.exteriorFold f (fun x => c_cnt + c_tau * tauOrder data x + c_a * leadingOrder D x +
        c_H * middleExteriorOrder D x + c_r * ROrder data x) : ℚ) := by
  unfold extFoldForm J0H1Ledger.exteriorFold
  rw [BetaKernel6410.eval_append, eval_finRange]
  have h1 : (∑ i : Fin 22, (f (boundedExteriorPalette1.get ⟨i.val, i.isLt⟩) : ℚ) * j0h1Point B kd (14 + i.val)) =
      ((∑ i : Fin boundedExteriorPalette1.length, f (boundedExteriorPalette1.get i) * B.boundedExterior.tally i : ℤ) : ℚ) := by
    simp only [pt_extCol, ← Int.cast_mul, ← Int.cast_sum]
    congr 1
  have hflat : ∀ (l : List (Fin 3)) (g : Fin 3 → LinearForm),
      BetaKernel6410.eval (j0h1Point B kd) (l.flatMap g) = (l.map fun i => BetaKernel6410.eval (j0h1Point B kd) (g i)).sum := by
    intro l g; induction l with
    | nil => simp [BetaKernel6410.eval]
    | cons a t ih => rw [List.flatMap_cons, BetaKernel6410.eval_append, List.map_cons, List.sum_cons, ih]
  rw [h1, hflat, ← Fin.sum_univ_def]
  simp only [eval_extBktLinear, ← Int.cast_sum, ← Int.cast_add]
  have hsum : (∑ b : Fin 3, ∑ x ∈ positiveExteriorGroup B.level (bktOfFin3 b),
      (c_cnt + c_tau * tauOrder data x + c_a * leadingOrder D x + c_H * middleExteriorOrder D x + c_r * ROrder data x)) =
      ∑ b : Fin 3, ∑ x ∈ positiveExteriorGroup B.level (positiveRootBucketAt b.succ),
      (c_cnt + c_tau * tauOrder data x + c_a * leadingOrder D x + c_H * middleExteriorOrder D x + c_r * ROrder data x) :=
    Finset.sum_congr rfl fun b _ => by rw [show bktOfFin3 b = positiveRootBucketAt b.succ by fin_cases b <;> rfl]
  rw [hsum]

def origFoldForm (f : LevelOneRootColumn → ℤ) (c_cnt c_tau c_a c_H c_r : ℤ) : LinearForm :=
  ((List.finRange 24).map fun i => (131 + i.val, f ((boundedOriginalPalette1 .H).get ⟨i.val, i.isLt⟩))) ++
  ((List.finRange 23).map fun i => (308 + i.val, f ((boundedOriginalPalette1 .T).get ⟨i.val, i.isLt⟩))) ++
  ((List.finRange 22).map fun i => (489 + i.val, f ((boundedOriginalPalette1 .B).get ⟨i.val, i.isLt⟩))) ++
  ((List.finRange 3).flatMap fun b =>
    (List.finRange 3).flatMap fun k =>
      (List.finRange 7).flatMap fun sh =>
        [(origBktSlot k b sh 0, c_cnt - c_H * nodeShift k), (origBktSlot k b sh 1, c_tau),
         (origBktSlot k b sh 2, c_a), (origBktSlot k b sh 3, c_H), (origBktSlot k b sh 5, c_r)])

theorem eval_origFoldForm (f : LevelOneRootColumn → ℤ) (c_cnt c_tau c_a c_H c_r : ℤ) :
    BetaKernel6410.eval (j0h1Point B kd) (origFoldForm f c_cnt c_tau c_a c_H c_r) =
      (B.originalFold f (fun i => c_cnt + c_tau * nodeTau data i + c_a * nodeLeading D i +
        c_H * nodeMiddle D i + c_r * nodeROrder data i) : ℚ) := by
  unfold origFoldForm J0H1Ledger.originalFold
  rw [BetaKernel6410.eval_append, BetaKernel6410.eval_append, BetaKernel6410.eval_append,
      eval_finRange, eval_finRange, eval_finRange]
  have hH : (∑ i : Fin 24, (f ((boundedOriginalPalette1 .H).get ⟨i.val, i.isLt⟩) : ℚ) * j0h1Point B kd (131 + i.val)) =
      ((∑ i : Fin (boundedOriginalPalette1 .H).length, f ((boundedOriginalPalette1 .H).get i) * (B.boundedNode .H).tally i : ℤ) : ℚ) := by
    simp only [pt_nodeColH, ← Int.cast_mul, ← Int.cast_sum]; rfl
  have hT : (∑ i : Fin 23, (f ((boundedOriginalPalette1 .T).get ⟨i.val, i.isLt⟩) : ℚ) * j0h1Point B kd (308 + i.val)) =
      ((∑ i : Fin (boundedOriginalPalette1 .T).length, f ((boundedOriginalPalette1 .T).get i) * (B.boundedNode .T).tally i : ℤ) : ℚ) := by
    simp only [pt_nodeColT, ← Int.cast_mul, ← Int.cast_sum]; rfl
  have hB : (∑ i : Fin 22, (f ((boundedOriginalPalette1 .B).get ⟨i.val, i.isLt⟩) : ℚ) * j0h1Point B kd (489 + i.val)) =
      ((∑ i : Fin (boundedOriginalPalette1 .B).length, f ((boundedOriginalPalette1 .B).get i) * (B.boundedNode .B).tally i : ℤ) : ℚ) := by
    simp only [pt_nodeColB, ← Int.cast_mul, ← Int.cast_sum]; rfl
  have hflat : ∀ (l : List (Fin 3)) (g : Fin 3 → LinearForm),
      BetaKernel6410.eval (j0h1Point B kd) (l.flatMap g) = (l.map fun i => BetaKernel6410.eval (j0h1Point B kd) (g i)).sum := by
    intro l g; induction l with
    | nil => simp [BetaKernel6410.eval]
    | cons a t ih => rw [List.flatMap_cons, BetaKernel6410.eval_append, List.map_cons, List.sum_cons, ih]
  rw [hH, hT, hB, hflat, ← Fin.sum_univ_def]
  have hinner (b : Fin 3) :
      BetaKernel6410.eval (j0h1Point B kd)
        ((List.finRange 3).flatMap fun k =>
          (List.finRange 7).flatMap fun sh =>
            [(origBktSlot k b sh 0, c_cnt - c_H * nodeShift k), (origBktSlot k b sh 1, c_tau),
             (origBktSlot k b sh 2, c_a), (origBktSlot k b sh 3, c_H), (origBktSlot k b sh 5, c_r)]) =
      ((∑ i ∈ positiveNodeGroup B.level (positiveRootBucketAt b.succ),
        (c_cnt + c_tau * nodeTau data i + c_a * nodeLeading D i +
         c_H * nodeMiddle D i + c_r * nodeROrder data i) : ℤ) : ℚ) := by
    rw [hflat, ← Fin.sum_univ_def]
    simp only [eval_origBktLinear, ← Int.cast_sum]
    apply congrArg (fun z : ℤ => (z : ℚ))
    have hb : bktOfFin3 b = positiveRootBucketAt b.succ := by fin_cases b <;> rfl
    rw [hb]
    exact sum_palette (fun i => nodeKindIndex (D.k i)) (fun _ i => c_cnt + c_tau * nodeTau data i + c_a * nodeLeading D i + c_H * nodeMiddle D i + c_r * nodeROrder data i)
  simp only [hinner, ← Int.cast_sum, ← Int.cast_add]
  apply congrArg (fun z : ℤ => (z : ℚ))
  simp only [Fin.sum_univ_three, nodeKindOfIndex, add_assoc]
  rfl

def origRootCountForm (k : Fin 3) : LinearForm :=
  (match k.val with
   | 0 => (List.finRange 24).map fun i => (131 + i.val, 1)
   | 1 => (List.finRange 23).map fun i => (308 + i.val, 1)
   | _ => (List.finRange 22).map fun i => (489 + i.val, 1)) ++
  ((List.finRange 3).flatMap fun b => (List.finRange 7).map fun sh => (origBktSlot k b sh 0, 1))

theorem eval_origRootCountForm (k : Fin 3) :
    BetaKernel6410.eval (j0h1Point B kd) (origRootCountForm k) = (B.originalRootCount k : ℚ) := by
  have hflat : ∀ (l : List (Fin 3)) (g : Fin 3 → LinearForm),
      BetaKernel6410.eval (j0h1Point B kd) (l.flatMap g) = (l.map fun i => BetaKernel6410.eval (j0h1Point B kd) (g i)).sum := by
    intro l g; induction l with
    | nil => simp [BetaKernel6410.eval]
    | cons a t ih => rw [List.flatMap_cons, BetaKernel6410.eval_append, List.map_cons, List.sum_cons, ih]
  unfold origRootCountForm J0H1Ledger.originalRootCount
  rw [BetaKernel6410.eval_append, hflat, ← Fin.sum_univ_def]
  have hb (b : Fin 3) : BetaKernel6410.eval (j0h1Point B kd)
      ((List.finRange 7).map fun sh => (origBktSlot k b sh 0, (1 : ℤ))) =
      ((∑ c : Fin 7, (B.originalBucket (bktOfFin3 b) k c).count : ℤ) : ℚ) := by
    rw [eval_finRange]
    simp only [pt_origBkt, origBktField_0, Int.cast_one, one_mul, Int.cast_sum]
  have hhead : BetaKernel6410.eval (j0h1Point B kd)
      (match k.val with
       | 0 => (List.finRange 24).map fun i => (131 + i.val, 1)
       | 1 => (List.finRange 23).map fun i => (308 + i.val, 1)
       | _ => (List.finRange 22).map fun i => (489 + i.val, 1)) =
      ((∑ i, (B.boundedNode (nodeKindOfIndex k)).tally i : ℤ) : ℚ) := by
    fin_cases k
    · change BetaKernel6410.eval (j0h1Point B kd) ((List.finRange 24).map fun i => (131 + i.val, (1 : ℤ))) = _
      rw [eval_finRange]; simp only [pt_nodeColH, Int.cast_one, one_mul, ← Int.cast_sum]; rfl
    · change BetaKernel6410.eval (j0h1Point B kd) ((List.finRange 23).map fun i => (308 + i.val, (1 : ℤ))) = _
      rw [eval_finRange]; simp only [pt_nodeColT, Int.cast_one, one_mul, ← Int.cast_sum]; rfl
    · change BetaKernel6410.eval (j0h1Point B kd) ((List.finRange 22).map fun i => (489 + i.val, (1 : ℤ))) = _
      rw [eval_finRange]; simp only [pt_nodeColB, Int.cast_one, one_mul, ← Int.cast_sum]; rfl
  rw [hhead]
  simp only [hb, Fin.sum_univ_three, bktOfFin3_0, bktOfFin3_1, bktOfFin3_2]
  push_cast; ring

def kindEq : NodePole.Kind → NodePole.Kind → Bool
  | .H, .H => true
  | .T, .T => true
  | .B, .B => true
  | _, _ => false

theorem kindEq_iff (a b : NodePole.Kind) : kindEq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [kindEq]

private theorem rationalPaletteSum6416 (f : Fin nodePalette.length → ℤ) (g : Fin 66 → ℚ)
    (each : ∀ i, g i = (f (nodePaletteIndex i) : ℚ)) :
    (∑ i, g i) = ((∑ i, f i : ℤ) : ℚ) := by
  rw [sum_nodePalette f, Int.cast_sum]
  exact Finset.sum_congr rfl (fun i _ => each i)

def origCostForm (k : Fin 3) : LinearForm :=
  origRootCountForm k ++
  ((List.finRange 66).map fun i =>
    (nodePoleSlot i, if kindEq (nodePalette.get (nodePaletteIndex i)).kind (nodeKindOfIndex k) then 1 else 0)) ++
  [(match k.val with | 0 => 304 | 1 => 484 | _ => 660, 1)]

theorem eval_origCostForm (k : Fin 3) :
    BetaKernel6410.eval (j0h1Point B kd) (origCostForm k) =
      ((B.originalRootCount k +
        (∑ i, (if (nodePalette.get i).kind = nodeKindOfIndex k then (1 : ℤ) else 0) *
          (count (nodePoles data true) B.base.nodeSmall.tag i : ℤ)) +
        (nodeBigTotals data k).count : ℤ) : ℚ) := by
  unfold origCostForm
  rw [BetaKernel6410.eval_append, BetaKernel6410.eval_append, eval_origRootCountForm, eval_finRange]
  have hiff (a b : NodePole.Kind) : (if kindEq a b = true then (1 : ℤ) else 0) = if a = b then 1 else 0 := by
    by_cases h : a = b
    · rw [ite_eq_left h, ite_eq_left ((kindEq_iff a b).mpr h)]
    · rw [ite_eq_right h, ite_eq_right (fun hk => h ((kindEq_iff a b).mp hk))]
  have hp : (∑ i : Fin 66, (((if kindEq (nodePalette.get (nodePaletteIndex i)).kind (nodeKindOfIndex k) = true then (1 : ℤ) else 0) : ℤ) : ℚ) *
      j0h1Point B kd (nodePoleSlot i)) =
      ((∑ i, (if (nodePalette.get i).kind = nodeKindOfIndex k then (1 : ℤ) else 0) *
        (count (nodePoles data true) B.base.nodeSmall.tag i : ℤ) : ℤ) : ℚ) := by
    have hstep : ∀ i : Fin 66,
        (((if kindEq (nodePalette.get (nodePaletteIndex i)).kind (nodeKindOfIndex k) = true then (1 : ℤ) else 0) : ℤ) : ℚ) *
          j0h1Point B kd (nodePoleSlot i) =
        (((if (nodePalette.get (nodePaletteIndex i)).kind = nodeKindOfIndex k then (1 : ℤ) else 0) *
          (count (nodePoles data true) B.base.nodeSmall.tag (nodePaletteIndex i) : ℤ) : ℤ) : ℚ) := by
      intro i; rw [hiff, pt_nodePole]; push_cast; rfl
    exact rationalPaletteSum6416 (fun i => (if (nodePalette.get i).kind = nodeKindOfIndex k then (1 : ℤ) else 0) *
        (count (nodePoles data true) B.base.nodeSmall.tag i : ℤ)) _ hstep
  have hbig : BetaKernel6410.eval (j0h1Point B kd) [(match k.val with | 0 => 304 | 1 => 484 | _ => 660, 1)] =
      ((nodeBigTotals data k).count : ℚ) := by
    rw [eval_cons, eval_nil, Int.cast_one, one_mul, add_zero]
    fin_cases k
    · exact pt_304 B kd
    · exact pt_484 B kd
    · exact pt_660 B kd
  rw [hp, hbig]; simp only [Int.cast_add]

def poleLeadForm : LinearForm :=
  ((List.finRange 32).map fun i => (95 + i.val, (exteriorPalette i).leading)) ++
  [(127, 1)] ++
  ((List.finRange 66).map fun i => (nodePoleSlot i, (nodePalette.get (nodePaletteIndex i)).leading)) ++
  [(305, 1), (485, 1), (661, 1)]

private theorem evalThreeBig6416 (x : ℕ → ℚ) (a b c : ℕ) (v : Fin 3 → ℤ)
    (ha : x a = (v 0 : ℚ)) (hb : x b = (v 1 : ℚ)) (hc : x c = (v 2 : ℚ)) :
    BetaKernel6410.eval x [(a, 1), (b, 1), (c, 1)] = ((∑ k, v k : ℤ) : ℚ) ∧
    BetaKernel6410.eval x [(a, -1), (b, -1), (c, -1)] = -((∑ k, v k : ℤ) : ℚ) := by
  simp only [eval_cons, eval_nil, ha, hb, hc, Fin.sum_univ_three]
  push_cast
  constructor <;> ring

theorem eval_poleLeadForm :
    BetaKernel6410.eval (j0h1Point B kd) poleLeadForm = (B.poleLeading : ℚ) := by
  unfold poleLeadForm J0H1Ledger.poleLeading
  rw [BetaKernel6410.eval_append, BetaKernel6410.eval_append, BetaKernel6410.eval_append,
      eval_finRange, eval_finRange]
  have hn : (∑ i : Fin 66, ((nodePalette.get (nodePaletteIndex i)).leading : ℚ) * j0h1Point B kd (nodePoleSlot i)) =
      ((∑ i, (nodePalette.get i).leading * (count (nodePoles data true) B.base.nodeSmall.tag i : ℤ) : ℤ) : ℚ) := by
    have hstep : ∀ i : Fin 66, ((nodePalette.get (nodePaletteIndex i)).leading : ℚ) * j0h1Point B kd (nodePoleSlot i) =
        (((nodePalette.get (nodePaletteIndex i)).leading * (count (nodePoles data true) B.base.nodeSmall.tag (nodePaletteIndex i) : ℤ) : ℤ) : ℚ) := by
      intro i; rw [pt_nodePole]; push_cast; rfl
    exact rationalPaletteSum6416 (fun i => (nodePalette.get i).leading * (count (nodePoles data true) B.base.nodeSmall.tag i : ℤ)) _ hstep
  have he : (∑ i : Fin 32, ((exteriorPalette i).leading : ℚ) * j0h1Point B kd (95 + i.val)) =
      ((∑ i, (exteriorPalette i).leading * (count (exteriorPoles data true) B.base.exteriorSmall.tag i : ℤ) : ℤ) : ℚ) := by
    have hstep : ∀ i : Fin 32, ((exteriorPalette i).leading : ℚ) * j0h1Point B kd (95 + i.val) =
        (((exteriorPalette i).leading * (count (exteriorPoles data true) B.base.exteriorSmall.tag i : ℤ) : ℤ) : ℚ) := by
      intro i; rw [pt_extPole]; push_cast; rfl
    simp only [hstep, ← Int.cast_sum]
  have h1 : BetaKernel6410.eval (j0h1Point B kd) [(127, 1)] = ((exteriorBigTotals data).leading : ℚ) := by
    simp only [eval_cons, eval_nil, pt_127]; norm_num
  have h2 : BetaKernel6410.eval (j0h1Point B kd) [(305, 1), (485, 1), (661, 1)] =
      ((∑ k, (nodeBigTotals data k).leading : ℤ) : ℚ) := by
    exact (evalThreeBig6416 (j0h1Point B kd) 305 485 661 (fun k => (nodeBigTotals data k).leading)
      (pt_305 B kd) (pt_485 B kd) (pt_661 B kd)).1
  rw [he, hn, h1, h2]
  simp only [Int.cast_add, Int.cast_sub, Int.cast_neg, sub_eq_add_neg]

def poleRForm : LinearForm :=
  ((List.finRange 32).map fun i => (95 + i.val, -(exteriorPalette i).order)) ++
  [(129, -1)] ++
  ((List.finRange 66).map fun i => (nodePoleSlot i, NodePole.rho (nodePalette.get (nodePaletteIndex i)).pole)) ++
  [(307, -1), (487, -1), (663, -1)]

theorem eval_poleRForm :
    BetaKernel6410.eval (j0h1Point B kd) poleRForm =
      ((-(∑ i, (exteriorPalette i).order * (count (exteriorPoles data true) B.base.exteriorSmall.tag i : ℤ)) -
        (exteriorBigTotals data).pole +
        (∑ i, NodePole.rho (nodePalette.get i).pole * (count (nodePoles data true) B.base.nodeSmall.tag i : ℤ)) -
        (∑ k, (nodeBigTotals data k).pole) : ℤ) : ℚ) := by
  unfold poleRForm
  rw [BetaKernel6410.eval_append, BetaKernel6410.eval_append, BetaKernel6410.eval_append,
      eval_finRange, eval_finRange]
  have hn : (∑ i : Fin 66, ((NodePole.rho (nodePalette.get (nodePaletteIndex i)).pole) : ℚ) * j0h1Point B kd (nodePoleSlot i)) =
      ((∑ i, NodePole.rho (nodePalette.get i).pole * (count (nodePoles data true) B.base.nodeSmall.tag i : ℤ) : ℤ) : ℚ) := by
    have hstep : ∀ i : Fin 66, ((NodePole.rho (nodePalette.get (nodePaletteIndex i)).pole) : ℚ) * j0h1Point B kd (nodePoleSlot i) =
        ((NodePole.rho (nodePalette.get (nodePaletteIndex i)).pole * (count (nodePoles data true) B.base.nodeSmall.tag (nodePaletteIndex i) : ℤ) : ℤ) : ℚ) := by
      intro i; rw [pt_nodePole]; push_cast; rfl
    exact rationalPaletteSum6416 (fun i => NodePole.rho (nodePalette.get i).pole * (count (nodePoles data true) B.base.nodeSmall.tag i : ℤ)) _ hstep
  have he : (∑ i : Fin 32, ((-(exteriorPalette i).order : ℤ) : ℚ) * j0h1Point B kd (95 + i.val)) =
      -((∑ i, (exteriorPalette i).order * (count (exteriorPoles data true) B.base.exteriorSmall.tag i : ℤ) : ℤ) : ℚ) := by
    have hstep : ∀ i : Fin 32, ((-(exteriorPalette i).order : ℤ) : ℚ) * j0h1Point B kd (95 + i.val) =
        -(((exteriorPalette i).order * (count (exteriorPoles data true) B.base.exteriorSmall.tag i : ℤ) : ℤ) : ℚ) := by
      intro i; rw [pt_extPole]; push_cast; ring
    simp only [hstep, Finset.sum_neg_distrib, ← Int.cast_sum]
  have h1 : BetaKernel6410.eval (j0h1Point B kd) [(129, -1)] = -((exteriorBigTotals data).pole : ℚ) := by
    simp only [eval_cons, eval_nil, pt_129]; norm_num
  have h2 : BetaKernel6410.eval (j0h1Point B kd) [(307, -1), (487, -1), (663, -1)] =
      -((∑ k, (nodeBigTotals data k).pole : ℤ) : ℚ) := by
    exact (evalThreeBig6416 (j0h1Point B kd) 307 487 663 (fun k => (nodeBigTotals data k).pole)
      (pt_307 B kd) (pt_487 B kd) (pt_663 B kd)).2
  rw [he, hn, h1, h2]
  simp only [Int.cast_add, Int.cast_sub, Int.cast_neg, sub_eq_add_neg]

def scaleForm (c : ℤ) (l : LinearForm) : LinearForm := l.map fun p => (p.1, c * p.2)

theorem eval_scaleForm (x : ℕ → ℚ) (c : ℤ) (l : LinearForm) :
    BetaKernel6410.eval x (scaleForm c l) = (c : ℚ) * BetaKernel6410.eval x l := by
  induction l with
  | nil => simp [scaleForm, BetaKernel6410.eval]
  | cons p t ih =>
    simp only [scaleForm, List.map_cons, BetaKernel6410.eval, List.sum_cons, Int.cast_mul] at ih ⊢
    linarith [ih]

/-! ### Wide row canonical forms (9 rows) -/

def wide108Form : LinearForm :=
  [(13, -1)] ++
  ((List.finRange 3).flatMap fun sh => [(extBktSlot 2 sh 1, -1), (extBktSlot 2 sh 0, 1), (extBktSlot 2 sh 2, 0), (extBktSlot 2 sh 3, 0), (extBktSlot 2 sh 5, 0)]) ++
  ((List.finRange 3).flatMap fun k =>
    (List.finRange 7).flatMap fun sh => [(origBktSlot k 2 sh 0, -1 - 0 * nodeShift k), (origBktSlot k 2 sh 1, 1), (origBktSlot k 2 sh 2, 0), (origBktSlot k 2 sh 3, 0), (origBktSlot k 2 sh 5, 0)])

def wide111Form : LinearForm :=
  [(6, -2)] ++ extFoldForm (fun c => c.leading + c.middle) 0 0 1 1 0 ++
    origFoldForm (fun c => c.leading + c.middle - 1) (-1) 0 1 1 0

def wide125Form : LinearForm := [(665, -1), (664, 1)] ++ origCostForm 2

def wide126Form : LinearForm := [(10, -1), (488, 1), (664, 1)] ++ origCostForm 1 ++ origCostForm 2

def wide128Form : LinearForm :=
  [(4, -8), (5, -1)] ++
  ((List.finRange 32).map fun i => (95 + i.val, (exteriorPalette i).sourceOrder)) ++
  origRootCountForm 0 ++ origRootCountForm 1 ++ origRootCountForm 2

def wide240Form : LinearForm :=
  [(0, -262144), (4, -1)] ++ extFoldForm (fun _ => 1) 0 1 0 0 0 ++ origFoldForm (fun _ => 1) 0 1 0 0 0

def wide266Form : LinearForm :=
  [(2, 1), (9, -1), (488, -1), (664, -1)] ++ scaleForm (-1) (extFoldForm LevelOneRootColumn.leading 0 0 1 0 0 ++
    origFoldForm LevelOneRootColumn.leading 0 0 1 0 0 ++ poleLeadForm)

def wide269Form : LinearForm :=
  [(11, 1), (8, -1)] ++ scaleForm (-1) (extFoldForm LevelOneRootColumn.order 0 0 0 0 1 ++
    origFoldForm LevelOneRootColumn.order 0 0 0 0 1 ++ poleRForm)

def wide645Form : LinearForm :=
  [(666, 1), (8, -1)] ++
  ((List.finRange 24).map fun i =>
    (131 + i.val, if ((boundedOriginalPalette1 .H).get ⟨i.val, i.isLt⟩).leading ≤ 1 ∧
      0 < ((boundedOriginalPalette1 .H).get ⟨i.val, i.isLt⟩).order then -1 else 0)) ++
  ((List.finRange 3).flatMap fun b => (List.finRange 7).map fun sh => (origBktSlot 0 b sh 0, -1))

end PointEval

/-! ### Complete `J0H1RowTag` classifier (covers all 629 active rows via `decide +kernel`) -/

inductive J0H1RowTag
  | nonnegExtCol (i : Fin 22)
  | nonnegNodeColH (i : Fin 24)
  | nonnegNodeColT (i : Fin 23)
  | nonnegNodeColB (i : Fin 22)
  | nonnegExtPole (i : Fin 32)
  | nonnegNodePole (i : Fin 66)
  | nonnegExtBkt (b sh : Fin 3) (fld : Fin 5)
  | nonnegOrigBkt (k b : Fin 3) (sh : Fin 7) (fld : Fin 5)
  | nonnegScalarZero (idx : ℕ)
  | nonnegE | nonnegOffRoot | nonnegFoldLeadRes | nonnegN0 | nonnegExc
  | nonnegExtBigLead | nonnegOrigBigCount (k : Fin 3)
  | extTauEq (b sh : Fin 3) | extTauLo (sh : Fin 3) | extRemBox (sh : Fin 3) | extHpPole (sh : Fin 3)
  | extDet (b sh : Fin 3) | extPlane (b sh : Fin 3) | ext5m (b sh : Fin 3)
  | extCls0 (b : Fin 3) | extCls1 (b : Fin 3) | extCls2 (b : Fin 3)
  | origCntLeTau (k b : Fin 3) (sh : Fin 7)
  | origTauEq (k b : Fin 3) (sh : Fin 7) | origTauLo (k : Fin 3) (sh : Fin 7)
  | origRemBox (k : Fin 3) (sh : Fin 7) | origHpPole (k : Fin 3) (sh : Fin 7)
  | origDet (k b : Fin 3) (sh : Fin 7) | origPlane (k b : Fin 3) (sh : Fin 7) | orig5m (k b : Fin 3) (sh : Fin 7)
  | origCapLeA (k b : Fin 3) (sh : Fin 7) | orig2uLeMr (k b : Fin 3) (sh : Fin 7)
  | origCapLeB (k b : Fin 3) (sh : Fin 7) | origBEqA4m (k b : Fin 3) | origBEqA (k b : Fin 3)
  | origCapLeC (k b : Fin 3) | origMrnEq2u (k b : Fin 3) (sh : Fin 7)
  | extBig13 | extBig20 | origBig2 (k : Fin 3) | origBig20 (k : Fin 3)
  | sc112 | sc113 | sc124 | sc127 | sc129 | sc225 | sc241 | sc242 | sc243 | sc265 | sc267 | sc268 | sc298 | sc299 | sc647 | scTaxCap
  | wide108 | wide111 | wide125 | wide126 | wide128 | wide240 | wide266 | wide269 | wide645

def J0H1RowTag.row : J0H1RowTag → BetaKernel6410.Row
  | .nonnegExtCol i => ⟨[(14 + i.val, -1)], false⟩
  | .nonnegNodeColH i => ⟨[(131 + i.val, -1)], false⟩
  | .nonnegNodeColT i => ⟨[(308 + i.val, -1)], false⟩
  | .nonnegNodeColB i => ⟨[(489 + i.val, -1)], false⟩
  | .nonnegExtPole i => ⟨[(95 + i.val, -1)], false⟩
  | .nonnegNodePole i => ⟨[(nodePoleSlot i, -1)], false⟩
  | .nonnegExtBkt b sh fld => ⟨[(extBktSlot b sh ⟨fld.val, by omega⟩, -1)], false⟩
  | .nonnegOrigBkt k b sh fld => ⟨[(origBktSlot k b sh ⟨fld.val, by omega⟩, -1)], false⟩
  | .nonnegScalarZero idx => ⟨[(idx, -1)], false⟩
  | .nonnegE => ⟨[(4, -1)], false⟩
  | .nonnegOffRoot => ⟨[(8, -1)], false⟩
  | .nonnegFoldLeadRes => ⟨[(9, -1)], false⟩
  | .nonnegN0 => ⟨[(665, -1)], false⟩
  | .nonnegExc => ⟨[(668, -1)], false⟩
  | .nonnegExtBigLead => ⟨[(127, -1)], false⟩
  | .nonnegOrigBigCount k => ⟨[(match k.val with | 0 => 304 | 1 => 484 | _ => 660, -1)], false⟩
  | .extTauEq b sh => ⟨[(extBktSlot b sh 0, 1), (extBktSlot b sh 1, -1)], true⟩
  | .extTauLo sh => ⟨[(extBktSlot 2 sh 0, -1), (extBktSlot 2 sh 1, 2)], false⟩
  | .extRemBox sh => ⟨[(extBktSlot 0 sh 1, 19), (extBktSlot 0 sh 2, -1), (extBktSlot 0 sh 3, -1)], false⟩
  | .extHpPole sh => ⟨[(extBktSlot 1 sh 1, 5), (extBktSlot 1 sh 5, -1)], false⟩
  | .extDet b sh => ⟨[(extBktSlot b sh 2, -1), (extBktSlot b sh 5, -2)], false⟩
  | .extPlane b sh => ⟨[(extBktSlot b sh 2, -2), (extBktSlot b sh 4, 1), (extBktSlot b sh 5, -4)], false⟩
  | .ext5m b sh => ⟨[(extBktSlot b sh 0, -8), (extBktSlot b sh 2, -1), (extBktSlot b sh 3, -1), (extBktSlot b sh 4, 5)], false⟩
  | .extCls0 b => ⟨[(extBktSlot b 0 0, 2), (extBktSlot b 0 4, -1), (extBktSlot b 0 5, -1)], false⟩
  | .extCls1 b => ⟨[(extBktSlot b 1 0, 8), (extBktSlot b 1 2, -1), (extBktSlot b 1 3, 1), (extBktSlot b 1 4, -2), (extBktSlot b 1 5, -4)], false⟩
  | .extCls2 b => ⟨[(extBktSlot b 2 0, 8), (extBktSlot b 2 2, -1), (extBktSlot b 2 5, -4)], false⟩
  | .origCntLeTau k b sh => ⟨[(origBktSlot k b sh 0, 1), (origBktSlot k b sh 1, -1)], false⟩
  | .origTauEq k b sh => ⟨[(origBktSlot k b sh 0, -1), (origBktSlot k b sh 1, 1)], true⟩
  | .origTauLo k sh => ⟨[(origBktSlot k 2 sh 0, 2), (origBktSlot k 2 sh 1, -1)], false⟩
  | .origRemBox k sh => ⟨[(origBktSlot k 0 sh 0, 19 + nodeShift k), (origBktSlot k 0 sh 2, -1), (origBktSlot k 0 sh 3, -1)], false⟩
  | .origHpPole k sh => ⟨[(origBktSlot k 1 sh 0, 5), (origBktSlot k 1 sh 5, -1)], false⟩
  | .origDet k b sh => ⟨[(origBktSlot k b sh 0, -nodeDetAllowance k), (origBktSlot k b sh 2, -1), (origBktSlot k b sh 5, -2)], false⟩
  | .origPlane k b sh => ⟨[(origBktSlot k b sh 0, nodeContact k - 2), (origBktSlot k b sh 2, -2), (origBktSlot k b sh 4, 1), (origBktSlot k b sh 5, -4)], false⟩
  | .orig5m k b sh => ⟨[(origBktSlot k b sh 0, nodeWronskian k + 1 + nodeShift k), (origBktSlot k b sh 1, -8), (origBktSlot k b sh 2, -1), (origBktSlot k b sh 3, -1), (origBktSlot k b sh 4, 5)], false⟩
  | .origCapLeA k b sh => ⟨[(origBktSlot k b sh 0, nodeContact k - 4), (origBktSlot k b sh 1, 8), (origBktSlot k b sh 2, -1), (origBktSlot k b sh 5, -4)], false⟩
  | .orig2uLeMr k b sh => ⟨[(origBktSlot k b sh 1, 2), (origBktSlot k b sh 4, -1), (origBktSlot k b sh 5, -1)], false⟩
  | .origCapLeB k b sh => ⟨[(origBktSlot k b sh 0, nodeContact k - 1 + nodeShift k), (origBktSlot k b sh 3, -1), (origBktSlot k b sh 4, 2)], false⟩
  | .origBEqA4m k b => ⟨[(origBktSlot k b 2 0, 1 - nodeShift k), (origBktSlot k b 2 2, -1), (origBktSlot k b 2 3, 1), (origBktSlot k b 2 4, 2)], true⟩
  | .origBEqA k b => ⟨[(origBktSlot k b 4 0, -3 - nodeShift k), (origBktSlot k b 4 1, 8), (origBktSlot k b 4 2, -1), (origBktSlot k b 4 3, 1), (origBktSlot k b 4 4, -2), (origBktSlot k b 4 5, -4)], true⟩
  | .origCapLeC k b => ⟨[(origBktSlot k b 5 0, nodeContact k - 3), (origBktSlot k b 5 2, -1), (origBktSlot k b 5 5, -4)], false⟩
  | .origMrnEq2u k b sh => ⟨[(origBktSlot k b sh 0, 1), (origBktSlot k b sh 1, -2), (origBktSlot k b sh 4, 1), (origBktSlot k b sh 5, 1)], true⟩
  | .extBig13 => ⟨[(129, -1), (130, 13)], false⟩
  | .extBig20 => ⟨[(127, -7), (129, 20), (130, -3)], false⟩
  | .origBig2 k =>
    let (nc, nl, np_) := match k.val with | 0 => (304, 305, 307) | 1 => (484, 485, 487) | _ => (660, 661, 663)
    ⟨[(nc, -nodeDetAllowance k), (nl, -1), (np_, 2)], false⟩
  | .origBig20 k =>
    let (nc, nl, np_) := match k.val with | 0 => (304, 305, 307) | 1 => (484, 485, 487) | _ => (660, 661, 663)
    ⟨[(nc, -nodeBigAllowance k), (nl, -7), (np_, 20)], false⟩
  | .sc112 => ⟨[(0, 5), (1, -2), (2, 2), (7, 1), (11, 4)], false⟩
  | .sc113 => ⟨[(0, -46760), (10, 3), (665, 3), (667, -3)], false⟩
  | .sc124 => ⟨[(0, 10485745), (686, -2097152), (687, -1048576), (688, 1048576), (689, 10485760), (692, 8388608), (693, 4194304), (724, -4194304)], false⟩
  | .sc127 => ⟨[(0, 2), (1, -1), (3, 1)], false⟩
  | .sc129 => ⟨[(0, -134541), (666, 6), (667, 1), (668, 2)], false⟩
  | .sc225 => ⟨[(4, -16), (5, -1), (13, 8)], false⟩
  | .sc241 => ⟨[(2, -1), (3, -1), (4, 8), (5, 1), (6, 2)], true⟩
  | .sc242 => ⟨[(0, 1048576), (4, 4), (6, 1), (685, -5242880), (686, -2097152), (692, -2097152), (693, 4194304)], true⟩
  | .sc243 => ⟨[(0, 2097152), (2, 1), (11, 2), (685, -1048576), (689, -2097152), (692, -2097152)], true⟩
  | .sc265 => ⟨[(2, 1), (687, -2097152)], true⟩
  | .sc267 => ⟨[(0, 2097152), (3, 1), (688, -2097152)], true⟩
  | .sc268 => ⟨[(10, -1), (665, 1), (671, 1)], true⟩
  | .sc298 => ⟨[(669, 1), (724, -1048575)], true⟩
  | .sc299 => ⟨[(0, -5242874), (1, -1), (669, 1)], true⟩
  | .sc647 => ⟨[(0, -248150662168350), (1, 1000000000), (665, 1778882475), (666, -902054894), (668, -14747651), (671, 881850084), (674, -197991362)], false⟩
  | .scTaxCap => ⟨[(0, 3984642), (1, -18), (2, -7), (665, -42), (666, 16), (667, -16), (668, -16), (671, -16), (674, 27)], false⟩
  | .wide108 => ⟨wide108Form, false⟩
  | .wide111 => ⟨wide111Form, false⟩
  | .wide125 => ⟨wide125Form, false⟩
  | .wide126 => ⟨wide126Form, false⟩
  | .wide128 => ⟨wide128Form, false⟩
  | .wide240 => ⟨wide240Form, true⟩
  | .wide266 => ⟨wide266Form, true⟩
  | .wide269 => ⟨wide269Form, true⟩
  | .wide645 => ⟨wide645Form, false⟩

def J0H1RowTag.valid : J0H1RowTag → Bool
  | .nonnegScalarZero idx => idx == 7 || idx == 488 || idx == 664
  | .extTauEq b _ => b.val == 0 || b.val == 1
  | .origTauEq _ b _ => b.val == 0 || b.val == 1
  | .origPlane _ _ sh => sh.val != 0
  | .orig5m _ _ sh => sh.val != 0
  | .origCapLeA _ _ sh => sh.val == 0 || sh.val == 3
  | .orig2uLeMr _ _ sh => sh.val == 1 || sh.val == 2
  | .origCapLeB _ _ sh => sh.val == 1 || sh.val == 3 || sh.val == 5
  | .origMrnEq2u _ _ sh => sh.val == 5 || sh.val == 6
  | _ => true

def rowTags : Array J0H1RowTag := #[
  .origDet 2 1 2,
  .origDet 2 0 2,
  .origDet 2 2 3,
  .origDet 2 2 5,
  .origDet 2 2 6,
  .origDet 2 2 0,
  .origDet 2 0 0,
  .extBig13,
  .origBig2 2,
  .origBig2 0,
  .origBig2 1,
  .orig2uLeMr 2 2 1,
  .orig2uLeMr 2 1 1,
  .orig2uLeMr 2 0 1,
  .orig2uLeMr 2 2 2,
  .orig2uLeMr 2 1 2,
  .orig2uLeMr 2 0 2,
  .orig2uLeMr 0 2 1,
  .orig2uLeMr 0 1 1,
  .orig2uLeMr 0 0 1,
  .orig2uLeMr 0 2 2,
  .orig2uLeMr 0 0 2,
  .orig2uLeMr 1 2 1,
  .orig2uLeMr 1 1 1,
  .orig2uLeMr 1 0 1,
  .orig2uLeMr 1 2 2,
  .orig2uLeMr 1 1 2,
  .orig2uLeMr 1 0 2,
  .extCls0 2,
  .extCls0 0,
  .origBig20 2,
  .origBig20 0,
  .origBig20 1,
  .extBig20,
  .origRemBox 2 6,
  .origRemBox 0 5,
  .origRemBox 0 6,
  .origRemBox 1 6,
  .extRemBox 0,
  .origCapLeB 0 1 1,
  .origCapLeB 0 0 1,
  .origCapLeA 0 2 0,
  .origCapLeA 0 0 0,
  .origCapLeA 0 2 3,
  .origCapLeA 0 0 3,
  .origCapLeB 0 2 5,
  .origTauLo 2 1,
  .origTauLo 2 2,
  .origTauLo 2 3,
  .origTauLo 2 4,
  .origTauLo 2 5,
  .origTauLo 2 6,
  .origTauLo 2 0,
  .origTauLo 0 1,
  .origTauLo 0 2,
  .origTauLo 0 4,
  .origTauLo 0 5,
  .origTauLo 0 6,
  .origTauLo 1 1,
  .origTauLo 1 0,
  .origTauLo 1 3,
  .origTauLo 1 4,
  .origTauLo 1 6,
  .extTauLo 0,
  .extTauLo 1,
  .extTauLo 2,
  .ext5m 2 1,
  .ext5m 0 1,
  .origHpPole 2 5,
  .origHpPole 2 6,
  .origHpPole 0 2,
  .origHpPole 0 0,
  .origHpPole 0 3,
  .origHpPole 0 5,
  .origHpPole 0 6,
  .origHpPole 1 4,
  .origHpPole 1 6,
  .extHpPole 0,
  .extHpPole 1,
  .extHpPole 2,
  .extCls2 2,
  .extCls2 0,
  .wide108,
  .wide111,
  .sc112,
  .sc113,
  .orig5m 2 2 4,
  .orig5m 2 0 4,
  .orig5m 0 2 4,
  .orig5m 0 0 4,
  .orig5m 0 2 6,
  .orig5m 1 2 4,
  .orig5m 1 0 4,
  .extCls1 2,
  .extCls1 0,
  .sc124,
  .wide125,
  .wide126,
  .sc127,
  .wide128,
  .sc129,
  .origCapLeB 2 0 5,
  .origCapLeA 2 2 3,
  .origCapLeA 2 1 3,
  .origCapLeA 2 0 3,
  .origCapLeA 2 2 0,
  .origCapLeA 2 1 0,
  .origCapLeA 2 0 0,
  .origDet 0 1 0,
  .origDet 0 1 3,
  .origDet 1 2 0,
  .origDet 1 2 3,
  .origDet 1 2 5,
  .origDet 1 2 6,
  .extDet 2 2,
  .extDet 1 2,
  .origPlane 2 2 1,
  .origPlane 2 1 1,
  .origPlane 2 0 1,
  .origPlane 2 2 2,
  .origPlane 2 1 2,
  .origPlane 2 0 2,
  .origPlane 2 1 4,
  .origPlane 2 2 5,
  .origPlane 2 1 5,
  .origPlane 2 0 5,
  .origPlane 2 2 6,
  .origPlane 2 1 6,
  .origPlane 2 0 6,
  .origPlane 0 2 1,
  .origPlane 0 1 1,
  .origPlane 0 0 1,
  .origPlane 0 2 2,
  .origPlane 0 1 2,
  .origPlane 0 0 2,
  .origPlane 0 1 4,
  .origPlane 0 2 5,
  .origPlane 0 1 5,
  .origPlane 0 2 6,
  .origPlane 0 1 6,
  .origPlane 0 0 6,
  .origPlane 1 2 1,
  .origPlane 1 1 1,
  .origPlane 1 0 1,
  .origPlane 1 2 2,
  .origPlane 1 1 2,
  .origPlane 1 0 2,
  .origPlane 1 1 4,
  .origPlane 1 1 5,
  .origPlane 1 0 5,
  .origPlane 1 2 6,
  .origPlane 1 1 6,
  .origPlane 1 0 6,
  .extPlane 2 0,
  .extPlane 1 0,
  .extPlane 1 1,
  .extPlane 0 0,
  .origCapLeA 1 2 0,
  .origCapLeA 1 1 0,
  .origCapLeA 1 0 0,
  .origCapLeA 1 2 3,
  .origCapLeA 1 1 3,
  .origCapLeA 1 0 3,
  .origCapLeB 1 2 5,
  .origCapLeC 1 2,
  .origCapLeB 1 1 5,
  .origCapLeB 1 0 5,
  .sc225,
  .origBEqA4m 2 2,
  .origBEqA4m 2 1,
  .origBEqA4m 2 0,
  .origBEqA4m 0 1,
  .origBEqA4m 0 0,
  .origBEqA 2 2,
  .origBEqA 2 1,
  .origBEqA 2 0,
  .origBEqA 1 2,
  .origBEqA 1 1,
  .origBEqA 1 0,
  .wide240,
  .sc241,
  .sc242,
  .sc243,
  .origMrnEq2u 2 2 5,
  .origMrnEq2u 2 1 5,
  .origMrnEq2u 2 0 5,
  .origMrnEq2u 2 2 6,
  .origMrnEq2u 2 1 6,
  .origMrnEq2u 2 0 6,
  .origMrnEq2u 0 2 5,
  .origMrnEq2u 0 1 5,
  .origMrnEq2u 0 2 6,
  .origMrnEq2u 0 1 6,
  .origMrnEq2u 0 0 6,
  .origMrnEq2u 1 2 5,
  .origMrnEq2u 1 1 5,
  .origMrnEq2u 1 0 5,
  .origMrnEq2u 1 2 6,
  .origMrnEq2u 1 1 6,
  .origMrnEq2u 1 0 6,
  .origBEqA 0 2,
  .origBEqA 0 1,
  .origBEqA 0 0,
  .sc265,
  .wide266,
  .sc267,
  .sc268,
  .wide269,
  .origTauEq 2 1 1,
  .origTauEq 2 0 1,
  .origTauEq 2 1 2,
  .origTauEq 2 0 2,
  .origTauEq 2 0 3,
  .origTauEq 2 0 4,
  .origTauEq 2 1 6,
  .origTauEq 2 0 6,
  .origTauEq 2 0 0,
  .origTauEq 0 0 0,
  .origTauEq 0 0 3,
  .origTauEq 0 0 4,
  .origTauEq 0 0 5,
  .origTauEq 0 1 6,
  .origTauEq 0 0 6,
  .origTauEq 1 1 1,
  .origTauEq 1 0 1,
  .origTauEq 1 1 2,
  .origTauEq 1 0 2,
  .origTauEq 1 0 4,
  .origTauEq 1 1 5,
  .origTauEq 1 0 5,
  .origTauEq 1 1 6,
  .origTauEq 1 0 6,
  .extTauEq 1 0,
  .extTauEq 0 0,
  .sc298,
  .sc299,
  .nonnegScalarZero 664,
  .nonnegScalarZero 488,
  .nonnegNodeColB 0,
  .nonnegNodeColB 1,
  .nonnegNodeColB 10,
  .nonnegNodeColB 11,
  .nonnegNodeColB 12,
  .nonnegNodeColB 13,
  .nonnegNodeColB 14,
  .nonnegNodeColB 15,
  .nonnegNodeColB 16,
  .nonnegNodeColB 17,
  .nonnegNodeColB 18,
  .nonnegNodeColB 19,
  .nonnegNodeColB 2,
  .nonnegNodeColB 20,
  .nonnegNodeColB 21,
  .nonnegNodeColB 3,
  .nonnegNodeColB 4,
  .nonnegNodeColB 5,
  .nonnegNodeColB 6,
  .nonnegNodeColB 7,
  .nonnegNodeColB 8,
  .nonnegNodeColB 9,
  .nonnegNodeColH 0,
  .nonnegNodeColH 1,
  .nonnegNodeColH 10,
  .nonnegNodeColH 11,
  .nonnegNodeColH 12,
  .nonnegNodeColH 13,
  .nonnegNodeColH 15,
  .nonnegNodeColH 17,
  .nonnegNodeColH 18,
  .nonnegNodeColH 19,
  .nonnegNodeColH 2,
  .nonnegNodeColH 20,
  .nonnegNodeColH 21,
  .nonnegNodeColH 22,
  .nonnegNodeColH 23,
  .nonnegNodeColH 3,
  .nonnegNodeColH 4,
  .nonnegNodeColH 5,
  .nonnegNodeColH 6,
  .nonnegNodeColH 7,
  .nonnegNodeColH 8,
  .nonnegNodeColH 9,
  .nonnegNodeColT 0,
  .nonnegNodeColT 1,
  .nonnegNodeColT 10,
  .nonnegNodeColT 11,
  .nonnegNodeColT 12,
  .nonnegNodeColT 13,
  .nonnegNodeColT 14,
  .nonnegNodeColT 15,
  .nonnegNodeColT 16,
  .nonnegNodeColT 17,
  .nonnegNodeColT 18,
  .nonnegNodeColT 2,
  .nonnegNodeColT 20,
  .nonnegNodeColT 21,
  .nonnegNodeColT 22,
  .nonnegNodeColT 3,
  .nonnegNodeColT 4,
  .nonnegNodeColT 5,
  .nonnegNodeColT 6,
  .nonnegNodeColT 7,
  .nonnegNodeColT 8,
  .nonnegNodeColT 9,
  .nonnegNodePole 46,
  .nonnegNodePole 55,
  .nonnegNodePole 56,
  .nonnegNodePole 57,
  .nonnegNodePole 58,
  .nonnegNodePole 59,
  .nonnegNodePole 60,
  .nonnegNodePole 61,
  .nonnegNodePole 62,
  .nonnegNodePole 63,
  .nonnegNodePole 64,
  .nonnegNodePole 47,
  .nonnegNodePole 65,
  .nonnegNodePole 48,
  .nonnegNodePole 49,
  .nonnegNodePole 50,
  .nonnegNodePole 51,
  .nonnegNodePole 52,
  .nonnegNodePole 53,
  .nonnegNodePole 54,
  .nonnegNodePole 0,
  .nonnegNodePole 1,
  .nonnegNodePole 10,
  .nonnegNodePole 11,
  .nonnegNodePole 12,
  .nonnegNodePole 13,
  .nonnegNodePole 14,
  .nonnegNodePole 15,
  .nonnegNodePole 16,
  .nonnegNodePole 17,
  .nonnegNodePole 18,
  .nonnegNodePole 19,
  .nonnegNodePole 2,
  .nonnegNodePole 20,
  .nonnegNodePole 21,
  .nonnegNodePole 3,
  .nonnegNodePole 4,
  .nonnegNodePole 5,
  .nonnegNodePole 6,
  .nonnegNodePole 7,
  .nonnegNodePole 8,
  .nonnegNodePole 9,
  .nonnegNodePole 22,
  .nonnegNodePole 23,
  .nonnegNodePole 32,
  .nonnegNodePole 33,
  .nonnegNodePole 34,
  .nonnegNodePole 35,
  .nonnegNodePole 36,
  .nonnegNodePole 37,
  .nonnegNodePole 38,
  .nonnegNodePole 39,
  .nonnegNodePole 40,
  .nonnegNodePole 41,
  .nonnegNodePole 24,
  .nonnegNodePole 42,
  .nonnegNodePole 43,
  .nonnegNodePole 44,
  .nonnegNodePole 25,
  .nonnegNodePole 26,
  .nonnegNodePole 27,
  .nonnegNodePole 28,
  .nonnegNodePole 29,
  .nonnegNodePole 30,
  .nonnegNodePole 31,
  .nonnegOffRoot,
  .nonnegFoldLeadRes,
  .nonnegExtCol 0,
  .nonnegExtCol 1,
  .nonnegExtCol 10,
  .nonnegExtCol 11,
  .nonnegExtCol 12,
  .nonnegExtCol 13,
  .nonnegExtCol 14,
  .nonnegExtCol 15,
  .nonnegExtCol 16,
  .nonnegExtCol 17,
  .nonnegExtCol 18,
  .nonnegExtCol 19,
  .nonnegExtCol 2,
  .nonnegExtCol 20,
  .nonnegExtCol 21,
  .nonnegExtCol 3,
  .nonnegExtCol 4,
  .nonnegExtCol 5,
  .nonnegExtCol 6,
  .nonnegExtCol 7,
  .nonnegExtCol 8,
  .nonnegExtCol 9,
  .nonnegScalarZero 7,
  .nonnegOrigBkt 2 2 1 3,
  .nonnegOrigBkt 2 1 1 3,
  .nonnegOrigBkt 2 0 1 3,
  .nonnegOrigBkt 2 2 2 3,
  .nonnegOrigBkt 2 1 2 3,
  .nonnegOrigBkt 2 0 2 3,
  .nonnegOrigBkt 2 2 3 3,
  .nonnegOrigBkt 2 1 3 3,
  .nonnegOrigBkt 2 0 3 3,
  .nonnegOrigBkt 2 2 4 3,
  .nonnegOrigBkt 2 1 4 3,
  .nonnegOrigBkt 2 0 4 3,
  .nonnegOrigBkt 2 2 5 3,
  .nonnegOrigBkt 2 1 5 3,
  .nonnegOrigBkt 2 2 6 3,
  .nonnegOrigBkt 2 1 6 3,
  .nonnegOrigBkt 2 2 0 3,
  .nonnegOrigBkt 2 1 0 3,
  .nonnegOrigBkt 2 0 0 3,
  .nonnegOrigBkt 0 2 1 3,
  .nonnegOrigBkt 0 2 2 3,
  .nonnegOrigBkt 0 1 2 3,
  .nonnegOrigBkt 0 0 2 3,
  .nonnegOrigBkt 0 2 0 3,
  .nonnegOrigBkt 0 1 0 3,
  .nonnegOrigBkt 0 0 0 3,
  .nonnegOrigBkt 0 2 3 3,
  .nonnegOrigBkt 0 1 3 3,
  .nonnegOrigBkt 0 0 3 3,
  .nonnegOrigBkt 0 2 4 3,
  .nonnegOrigBkt 0 1 4 3,
  .nonnegOrigBkt 0 0 4 3,
  .nonnegOrigBkt 0 1 5 3,
  .nonnegOrigBkt 0 1 6 3,
  .nonnegOrigBkt 1 1 1 3,
  .nonnegOrigBkt 1 0 1 3,
  .nonnegOrigBkt 1 1 2 3,
  .nonnegOrigBkt 1 0 2 3,
  .nonnegOrigBkt 1 2 0 3,
  .nonnegOrigBkt 1 1 0 3,
  .nonnegOrigBkt 1 0 0 3,
  .nonnegOrigBkt 1 2 3 3,
  .nonnegOrigBkt 1 1 3 3,
  .nonnegOrigBkt 1 0 3 3,
  .nonnegOrigBkt 1 2 4 3,
  .nonnegOrigBkt 1 1 4 3,
  .nonnegOrigBkt 1 0 4 3,
  .nonnegOrigBkt 1 2 6 3,
  .nonnegOrigBkt 1 1 6 3,
  .nonnegOrigBkt 1 0 6 3,
  .nonnegExtBkt 2 0 3,
  .nonnegExtBkt 2 1 3,
  .nonnegExtBkt 2 2 3,
  .nonnegExtBkt 1 0 3,
  .nonnegExtBkt 1 1 3,
  .nonnegExtBkt 1 2 3,
  .nonnegExtBkt 0 0 3,
  .nonnegExtBkt 0 1 3,
  .nonnegExtBkt 0 2 3,
  .nonnegOrigBkt 0 2 2 4,
  .nonnegOrigBkt 1 1 0 0,
  .nonnegOrigBkt 1 0 0 0,
  .nonnegOrigBkt 1 1 3 0,
  .nonnegOrigBkt 1 0 3 0,
  .nonnegExtPole 0,
  .nonnegExtPole 1,
  .nonnegExtPole 11,
  .nonnegExtPole 12,
  .nonnegExtPole 13,
  .nonnegExtPole 14,
  .nonnegExtPole 15,
  .nonnegExtPole 16,
  .nonnegExtPole 17,
  .nonnegExtPole 18,
  .nonnegExtPole 19,
  .nonnegExtPole 2,
  .nonnegExtPole 20,
  .nonnegExtPole 21,
  .nonnegExtPole 22,
  .nonnegExtPole 23,
  .nonnegExtPole 24,
  .nonnegExtPole 25,
  .nonnegExtPole 26,
  .nonnegExtPole 27,
  .nonnegExtPole 28,
  .nonnegExtPole 29,
  .nonnegExtPole 3,
  .nonnegExtPole 30,
  .nonnegExtPole 31,
  .nonnegExtPole 4,
  .nonnegExtPole 5,
  .nonnegExtPole 6,
  .nonnegExtPole 7,
  .nonnegExtPole 8,
  .nonnegExtPole 9,
  .nonnegExc,
  .nonnegN0,
  .nonnegOrigBkt 2 1 5 2,
  .nonnegOrigBkt 2 0 5 2,
  .nonnegOrigBkt 2 1 6 2,
  .nonnegOrigBkt 2 0 6 2,
  .nonnegOrigBkt 0 2 1 2,
  .nonnegOrigBkt 0 1 1 2,
  .nonnegOrigBkt 0 0 1 2,
  .nonnegOrigBkt 0 2 5 2,
  .nonnegOrigBkt 0 1 5 2,
  .nonnegOrigBkt 0 2 6 2,
  .nonnegOrigBkt 0 1 6 2,
  .nonnegOrigBkt 1 1 5 2,
  .nonnegOrigBkt 1 0 5 2,
  .nonnegOrigBkt 1 1 6 2,
  .nonnegOrigBkt 1 0 6 2,
  .nonnegExtBigLead,
  .nonnegExtBkt 2 0 2,
  .nonnegExtBkt 1 0 2,
  .nonnegExtBkt 0 0 2,
  .nonnegOrigBkt 2 1 3 1,
  .nonnegOrigBkt 2 0 3 1,
  .nonnegOrigBkt 2 1 0 1,
  .nonnegOrigBkt 0 0 0 1,
  .nonnegOrigBkt 0 0 3 1,
  .nonnegOrigBkt 0 2 4 1,
  .nonnegOrigBkt 0 0 4 1,
  .nonnegOrigBkt 1 2 0 1,
  .nonnegOrigBkt 1 2 3 1,
  .nonnegExtBkt 0 2 0,
  .wide645,
  .sc647,
  .nonnegNodeColH 16,
  .origTauEq 0 1 1,
  .origTauEq 0 1 2,
  .origBEqA4m 0 2,
  .nonnegOrigBkt 1 2 1 3,
  .origTauEq 0 0 1,
  .origTauEq 0 0 2,
  .nonnegOrigBkt 2 0 5 0,
  .origTauEq 0 1 0,
  .origDet 0 1 1,
  .origTauEq 0 1 3,
  .origTauEq 0 1 4,
  .orig5m 0 1 4,
  .origTauEq 0 1 5,
  .origTauEq 1 1 0,
  .origTauEq 1 1 3,
  .origTauEq 1 1 4,
  .origTauEq 2 1 0,
  .origTauEq 2 1 3,
  .origTauEq 2 1 4,
  .origTauEq 2 1 5,
  .origCntLeTau 0 2 0,
  .origCntLeTau 0 2 1,
  .origCntLeTau 0 2 3,
  .origCntLeTau 1 2 2,
  .origCntLeTau 1 2 5,
  .nonnegOrigBkt 2 2 5 2,
  .nonnegOrigBkt 2 2 6 2,
  .origDet 0 0 1,
  .origCapLeC 0 0,
  .nonnegOrigBkt 0 0 6 3,
  .origTauEq 1 0 0,
  .origTauEq 1 0 3,
  .origTauEq 2 0 5,
  .orig5m 2 0 6,
  .extTauEq 1 1,
  .extTauEq 1 2,
  .scTaxCap,
  .nonnegE,
  .nonnegExtBkt 1 0 4,
  .nonnegExtBkt 0 1 2,
  .nonnegExtBkt 0 1 4,
  .nonnegExtBkt 1 1 2,
  .nonnegExtBkt 1 1 4,
  .nonnegExtBkt 2 1 1,
  .nonnegExtBkt 2 1 2,
  .nonnegExtBkt 0 2 2,
  .nonnegExtBkt 1 2 2,
  .nonnegExtBkt 2 2 2,
  .nonnegOrigBkt 0 0 0 2,
  .nonnegOrigBkt 0 1 0 2,
  .nonnegOrigBkt 0 2 0 0,
  .nonnegOrigBkt 0 2 0 2,
  .nonnegOrigBkt 0 0 2 4,
  .nonnegOrigBkt 0 1 2 4,
  .nonnegOrigBkt 0 0 3 2,
  .nonnegOrigBkt 0 1 3 2,
  .nonnegOrigBkt 0 2 3 0,
  .nonnegOrigBkt 0 2 3 2,
  .nonnegOrigBkt 0 0 4 2,
  .nonnegOrigBkt 0 1 4 2,
  .nonnegOrigBkt 0 2 4 2,
  .nonnegOrigBkt 0 0 5 2,
  .nonnegOrigBkt 0 0 5 3,
  .nonnegOrigBkt 0 2 5 4,
  .nonnegOrigBkt 0 0 6 2,
  .nonnegNodeColT 19,
  .nonnegOrigBkt 1 0 0 2,
  .nonnegOrigBkt 1 1 0 2,
  .nonnegOrigBkt 1 0 1 2,
  .nonnegOrigBkt 1 1 1 2,
  .nonnegOrigBkt 1 2 1 0,
  .nonnegOrigBkt 1 2 1 2,
  .nonnegOrigBkt 1 0 2 2,
  .nonnegOrigBkt 1 1 2 2,
  .nonnegOrigBkt 1 2 2 2,
  .nonnegOrigBkt 1 2 2 3,
  .nonnegOrigBkt 1 0 3 2,
  .nonnegOrigBkt 1 1 3 2,
  .nonnegOrigBkt 1 0 4 2,
  .nonnegOrigBkt 1 0 4 4,
  .nonnegOrigBkt 1 1 4 2,
  .nonnegOrigBkt 1 2 4 0,
  .nonnegOrigBkt 1 2 4 2,
  .nonnegOrigBkt 1 0 5 0,
  .nonnegOrigBkt 1 1 5 0,
  .nonnegOrigBkt 1 2 5 2,
  .nonnegOrigBkt 1 2 6 2,
  .nonnegOrigBigCount 1,
  .nonnegOrigBkt 2 0 0 2,
  .nonnegOrigBkt 2 1 0 2,
  .nonnegOrigBkt 2 2 0 2,
  .nonnegOrigBkt 2 0 1 2,
  .nonnegOrigBkt 2 1 1 2,
  .nonnegOrigBkt 2 2 1 2,
  .nonnegOrigBkt 2 2 1 4,
  .nonnegOrigBkt 2 2 2 2,
  .nonnegOrigBkt 2 0 3 2,
  .nonnegOrigBkt 2 1 3 2,
  .nonnegOrigBkt 2 2 3 2,
  .nonnegOrigBkt 2 0 4 2,
  .nonnegOrigBkt 2 0 4 4,
  .nonnegOrigBkt 2 1 4 2,
  .nonnegOrigBkt 2 2 4 0,
  .nonnegOrigBkt 2 2 4 2,
  .nonnegNodePole 45,
  .nonnegOrigBigCount 2
]

def sameSparseRow (a b : BetaKernel6410.Row) : Bool :=
  (a.equality == b.equality) && (BetaKernel6410.normalize a.form == BetaKernel6410.normalize b.form)

theorem holds_of_sameSparseRow {x : ℕ → ℚ} {a b : BetaKernel6410.Row}
    (hc : sameSparseRow a b = true) (ha : a.Holds x) : b.Holds x := by
  unfold sameSparseRow at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  have hev : BetaKernel6410.eval x b.form = BetaKernel6410.eval x a.form := by
    rw [← BetaKernel6410.eval_normalize x b.form, ← hc.2, BetaKernel6410.eval_normalize]
  unfold BetaKernel6410.Row.Holds at ha ⊢
  rw [← hc.1, hev]
  exact ha

def checkRowTags : Bool :=
  (rowTags.size == BetaKernel6410.J0H1.rows.size) &&
  (List.range BetaKernel6410.J0H1.rows.size).all fun i =>
    match rowTags[i]?, BetaKernel6410.J0H1.rows[i]? with
    | some t, some r => t.valid && sameSparseRow t.row r
    | _, _ => false

theorem rowTags_ok : checkRowTags = true := by decide +kernel

private theorem nonnegN0Point6416 (x : ℕ → ℚ) {n : ℕ} (hx : x 665 = (n : ℚ)) :
    J0H1RowTag.nonnegN0.row.Holds x := by
  simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, hx]
  have pos : (0:ℚ) ≤ n := Nat.cast_nonneg _
  push_cast
  linarith only [pos]

private theorem nonnegExcPoint6416 (x : ℕ → ℚ) {n : ℕ} (hx : x 668 = (n : ℚ)) :
    J0H1RowTag.nonnegExc.row.Holds x := by
  simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, hx]
  have pos : (0:ℚ) ≤ n := Nat.cast_nonneg _
  push_cast
  linarith only [pos]

private theorem nonnegOrigBigCount6416 (x : ℕ → ℚ) (v : Fin 3 → BigPoleTotals)
    (h304 : x 304 = ((v 0).count : ℚ))
    (h484 : x 484 = ((v 1).count : ℚ))
    (h660 : x 660 = ((v 2).count : ℚ))
    (bound : ∀ k, 0 ≤ (v k).count)
    (k : Fin 3) : (J0H1RowTag.nonnegOrigBigCount k).row.Holds x := by
  fin_cases k
  · have h := (Int.cast_le (R:=ℚ)).mpr (bound 0)
    simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, h304]
    push_cast at h ⊢
    linarith only [h]
  · have h := (Int.cast_le (R:=ℚ)).mpr (bound 1)
    simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, h484]
    push_cast at h ⊢
    linarith only [h]
  · have h := (Int.cast_le (R:=ℚ)).mpr (bound 2)
    simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, h660]
    push_cast at h ⊢
    linarith only [h]
private theorem origBig26416 (x : ℕ → ℚ) (v : Fin 3 → BigPoleTotals)
    (h304 : x 304 = ((v 0).count : ℚ))
    (h305 : x 305 = ((v 0).leading : ℚ))
    (h307 : x 307 = ((v 0).pole : ℚ))
    (h484 : x 484 = ((v 1).count : ℚ))
    (h485 : x 485 = ((v 1).leading : ℚ))
    (h487 : x 487 = ((v 1).pole : ℚ))
    (h660 : x 660 = ((v 2).count : ℚ))
    (h661 : x 661 = ((v 2).leading : ℚ))
    (h663 : x 663 = ((v 2).pole : ℚ))
    (bound : ∀ k, 2 * (v k).pole ≤ (v k).leading + nodeDetAllowance k * (v k).count)
    (k : Fin 3) : (J0H1RowTag.origBig2 k).row.Holds x := by
  fin_cases k
  · have h := (Int.cast_le (R:=ℚ)).mpr (bound 0)
    simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, h304, h305, h307]
    simp only [nodeDetAllowance] at h ⊢
    push_cast at h ⊢
    linarith only [h]
  · have h := (Int.cast_le (R:=ℚ)).mpr (bound 1)
    simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, h484, h485, h487]
    simp only [nodeDetAllowance] at h ⊢
    push_cast at h ⊢
    linarith only [h]
  · have h := (Int.cast_le (R:=ℚ)).mpr (bound 2)
    simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, h660, h661, h663]
    simp only [nodeDetAllowance] at h ⊢
    push_cast at h ⊢
    linarith only [h]
private theorem origBig206416 (x : ℕ → ℚ) (v : Fin 3 → BigPoleTotals)
    (h304 : x 304 = ((v 0).count : ℚ))
    (h305 : x 305 = ((v 0).leading : ℚ))
    (h307 : x 307 = ((v 0).pole : ℚ))
    (h484 : x 484 = ((v 1).count : ℚ))
    (h485 : x 485 = ((v 1).leading : ℚ))
    (h487 : x 487 = ((v 1).pole : ℚ))
    (h660 : x 660 = ((v 2).count : ℚ))
    (h661 : x 661 = ((v 2).leading : ℚ))
    (h663 : x 663 = ((v 2).pole : ℚ))
    (bound : ∀ k, 20 * (v k).pole ≤ 7 * (v k).leading + nodeBigAllowance k * (v k).count)
    (k : Fin 3) : (J0H1RowTag.origBig20 k).row.Holds x := by
  fin_cases k
  · have h := (Int.cast_le (R:=ℚ)).mpr (bound 0)
    simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, h304, h305, h307]
    simp only [nodeBigAllowance] at h ⊢
    push_cast at h ⊢
    linarith only [h]
  · have h := (Int.cast_le (R:=ℚ)).mpr (bound 1)
    simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, h484, h485, h487]
    simp only [nodeBigAllowance] at h ⊢
    push_cast at h ⊢
    linarith only [h]
  · have h := (Int.cast_le (R:=ℚ)).mpr (bound 2)
    simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, h660, h661, h663]
    simp only [nodeBigAllowance] at h ⊢
    push_cast at h ⊢
    linarith only [h]
private theorem splitScalar6416 (x : ℕ → ℚ) {n m : ℕ}
    (a : x 10 = (n : ℚ) + m) (b : x 665 = n) (c : x 671 = m) :
    J0H1RowTag.sc268.row.Holds x := by
  simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, ↓reduceIte, eval_cons, eval_nil, a, b, c]
  push_cast
  ring

private theorem wide125_6416 (x : ℕ → ℚ) {n : ℕ} (h : x 665 = (n:ℚ))
    (hz : x 664 = 0) (h2 : BetaKernel6410.eval x (origCostForm 2) ≤ (n : ℚ)) :
    J0H1RowTag.wide125.row.Holds x := by
  simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, wide125Form, BetaKernel6410.eval_append,eval_cons,eval_nil,h,hz]
  push_cast
  linarith only [h2]

private theorem wide126_6416 (x : ℕ → ℚ) {n m : ℕ} (h : x 10 = (n:ℚ)+m)
    (hz : x 664 = 0) (hw : x 488 = 0)
    (h1 : BetaKernel6410.eval x (origCostForm 1) ≤ (m:ℚ))
    (h2 : BetaKernel6410.eval x (origCostForm 2) ≤ (n : ℚ)) :
    J0H1RowTag.wide126.row.Holds x := by
  simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, wide126Form, BetaKernel6410.eval_append,eval_cons,eval_nil,h,hz,hw]
  push_cast
  linarith only [h1,h2]

private theorem orig_bound_6416 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : J0H1Ledger data) (kd : KerD45KData S)
    (k : Fin 3) :
    BetaKernel6410.eval (j0h1Point B kd) (origCostForm k) ≤
      (((Finset.univ : Finset I).filter fun i => nodeKindIndex (D.k i) = k).card : ℚ) := by
  rw [eval_origCostForm]
  have lift {x : ℤ} {n : ℕ} (h : x ≤ n) : (x : ℚ) ≤ n := by exact_mod_cast h
  exact lift (B.original_count_budget k)

private theorem count0_6416 (D : KerD45Data) :
    (((Finset.univ : Finset I).filter fun i => nodeKindIndex (D.k i) = 2).card : ℚ) = (D.n0 : ℚ) := by
  apply congrArg (fun c : ℕ => (c : ℚ))
  unfold KerD45Data.n0
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  unfold nodeKindIndex
  split_ifs <;> omega

private theorem count1_6416 (D : KerD45Data) :
    (((Finset.univ : Finset I).filter fun i => nodeKindIndex (D.k i) = 1).card : ℚ) = (D.n1 : ℚ) := by
  apply congrArg (fun c : ℕ => (c : ℚ))
  unfold KerD45Data.n1
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  unfold nodeKindIndex
  split_ifs <;> omega

private theorem finish645_6416 (x : ℕ → ℚ) {n : ℕ} {R C amt : ℤ}
    (h666 : x 666 = n) (h8 : x 8 = R)
    (helig : (∑ i : Fin 24, (((if ((boundedOriginalPalette1 .H).get ⟨i.val, i.isLt⟩).leading ≤ 1 ∧ 0 < ((boundedOriginalPalette1 .H).get ⟨i.val, i.isLt⟩).order then (-1 : ℤ) else 0) : ℤ) : ℚ) * x (131 + i.val)) =
          -(C : ℚ))
    (hagg : BetaKernel6410.eval x
          ((List.finRange 3).flatMap fun b => (List.finRange 7).map fun sh => (origBktSlot 0 b sh 0, -1)) =
          -(amt : ℚ))
    (bound : (n : ℤ) ≤ R + C + amt) : J0H1RowTag.wide645.row.Holds x := by
  simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, wide645Form, BetaKernel6410.eval_append, eval_finRange]
  rw [helig,hagg]
  simp only [eval_cons,eval_nil,h666,h8]
  have h := (Int.cast_le (R:=ℚ)).mpr bound
  push_cast at h ⊢
  linarith only [h]

private theorem bucket645_6416 (x : ℕ → ℚ) {n : ℕ} {R : ℤ}
    (counts : Fin (boundedOriginalPalette1 .H).length → ℤ) (v : PositiveRootBucket → Fin 7 → ℤ)
    (h666 : x 666 = n) (h8 : x 8 = R)
    (column : ∀ i : Fin 24, x (131 + i.val) = (counts ⟨i.val,i.isLt⟩ : ℚ))
    (bucket : ∀ b sh, x (origBktSlot 0 b sh 0) = (v (bktOfFin3 b) sh : ℚ)) :
    let eligible : ℤ := ∑ i, if ((boundedOriginalPalette1 .H).get i).leading ≤ 1 ∧
        0 < ((boundedOriginalPalette1 .H).get i).order then counts i else 0
    let high : ℤ := (∑ c, v .remainder c) + (∑ c, v .highPole c) + (∑ c, v .largeOrder c)
    (n:ℤ) ≤ R + eligible + high → J0H1RowTag.wide645.row.Holds x := by
  intro eligible high hbudget
  have helig : (∑ i : Fin 24, (((if ((boundedOriginalPalette1 .H).get ⟨i.val, i.isLt⟩).leading ≤ 1 ∧ 0 < ((boundedOriginalPalette1 .H).get ⟨i.val, i.isLt⟩).order then (-1 : ℤ) else 0) : ℤ) : ℚ) * x (131 + i.val)) =
      -(eligible : ℚ) := by
    unfold eligible
    have hstep : ∀ i : Fin 24,
        (((if ((boundedOriginalPalette1 .H).get ⟨i.val, i.isLt⟩).leading ≤ 1 ∧ 0 < ((boundedOriginalPalette1 .H).get ⟨i.val, i.isLt⟩).order then (-1 : ℤ) else 0) : ℤ) : ℚ) *
          x (131 + i.val) =
        -((if ((boundedOriginalPalette1 .H).get ⟨i.val, i.isLt⟩).leading ≤ 1 ∧ 0 < ((boundedOriginalPalette1 .H).get ⟨i.val, i.isLt⟩).order then (counts ⟨i.val, i.isLt⟩ : ℤ) else 0 : ℤ) : ℚ) := by
      intro i; rw [column]; split_ifs <;> push_cast <;> ring
    simp only [hstep, Finset.sum_neg_distrib, ← Int.cast_sum]; rfl
  have hflat : ∀ (l : List (Fin 3)) (g : Fin 3 → LinearForm),
      BetaKernel6410.eval x (l.flatMap g) = (l.map fun i => BetaKernel6410.eval x (g i)).sum := by
    intro l g; induction l with
    | nil => simp [BetaKernel6410.eval]
    | cons a t ih => rw [List.flatMap_cons, BetaKernel6410.eval_append, List.map_cons, List.sum_cons, ih]
  have hagg : BetaKernel6410.eval x
      ((List.finRange 3).flatMap fun b => (List.finRange 7).map fun sh => (origBktSlot 0 b sh 0, -1)) =
      -(high : ℚ) := by
    rw [hflat, ← Fin.sum_univ_def]
    have hb (b : Fin 3) : BetaKernel6410.eval x
        ((List.finRange 7).map fun sh => (origBktSlot 0 b sh 0, (-1 : ℤ))) =
        -((∑ c : Fin 7, v (bktOfFin3 b) c : ℤ) : ℚ) := by
      rw [eval_finRange]
      simp only [bucket, Int.cast_neg, Int.cast_one, neg_mul, one_mul, Finset.sum_neg_distrib, Int.cast_sum]
    simp only [hb, Fin.sum_univ_three, bktOfFin3_0, bktOfFin3_1, bktOfFin3_2, high]; push_cast; ring
  exact finish645_6416 x h666 h8 helig hagg hbudget

theorem J0H1RowTag.holds {u₀ u₁ : I → Fld} {seed : ℕ} (hq : seed = 1 ∨ seed = 2)
    {f : B6402HardFactor.Model u₀ u₁ seed} {z : Fld} {P : Fld[X]} {Az : Finset I}
    (d : B6407NativeLabelAssembly.NativeAt f z P Az) (low : B6407NativeLabelAssembly.LowRepresentative d)
    (geom : B6407SmallGateOrdinary.Geometry f) (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (B : J0H1Ledger data) (p0 : S.P0 = 0) (m21 : S.M21 ≠ 0)
    (tangent : 6 * d.D.n0 + 3 * (d.D.n1 - (B6407NativePlace.nativeFiniteOneSites d.D).card) ≤ 46760)
    (alphabet : (B6407NativePlace.nativeFiniteOneSites d.D).card + 2 * B6407H16Total.nativeExceptional d.D + 6 * d.D.n3 ≤ 134541)
    (unpaid : ¬B6412ThirdMarked.Long.AffinePass seed (j0Weight d.D) d.D.n0 d.D.n1 d.D.n3
      (J0Ledger.exceptionalCount d.D) (J0Ledger.finiteOneCount d.D) (J0Ledger.taxDegree d.D))
    (t : J0H1RowTag) (hv : t.valid = true) :
    t.row.Holds (j0h1Point B (mkKerD45KData S p0 m21)) := by
  let kd := mkKerD45KData S p0 m21
  let x := j0h1Point B kd
  have hx0 : x 0 = 1 := rfl
  have sub := BetaKernel6410Models.finiteOne_le_n1 d.D
  have ta : 6 * (d.D.n0 : ℤ) + 3 * ((d.D.n1 : ℤ) - J0Ledger.finiteOneCount d.D) ≤ 46760 := by
    change 6 * d.D.n0 + 3 * (d.D.n1 - J0Ledger.finiteOneCount d.D) ≤ 46760 at tangent
    have h := Int.ofNat_le.mpr tangent
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub sub] at h
    exact h
  have al : (J0Ledger.finiteOneCount d.D : ℤ) + 2 * J0Ledger.exceptionalCount d.D + 6 * d.D.n3 ≤ 134541 := by
    exact_mod_cast alphabet
  cases t with
  | nonnegExtCol i =>
    as_aux_lemma =>
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, pt_extCol]
      have h : (0 : ℚ) ≤ (B.boundedExterior.tally ⟨i.val, i.isLt⟩ : ℚ) := Nat.cast_nonneg _
      push_cast; linarith only [h]
  | nonnegNodeColH i =>
    as_aux_lemma =>
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, pt_nodeColH]
      have h : (0 : ℚ) ≤ ((B.boundedNode .H).tally ⟨i.val, i.isLt⟩ : ℚ) := Nat.cast_nonneg _
      push_cast; linarith only [h]
  | nonnegNodeColT i =>
    as_aux_lemma =>
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, pt_nodeColT]
      have h : (0 : ℚ) ≤ ((B.boundedNode .T).tally ⟨i.val, i.isLt⟩ : ℚ) := Nat.cast_nonneg _
      push_cast; linarith only [h]
  | nonnegNodeColB i =>
    as_aux_lemma =>
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, pt_nodeColB]
      have h : (0 : ℚ) ≤ ((B.boundedNode .B).tally ⟨i.val, i.isLt⟩ : ℚ) := Nat.cast_nonneg _
      push_cast; linarith only [h]
  | nonnegExtPole i =>
    as_aux_lemma =>
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, pt_extPole]
      have h : (0 : ℚ) ≤ (count (exteriorPoles data true) B.base.exteriorSmall.tag i : ℚ) := Nat.cast_nonneg _
      push_cast; linarith only [h]
  | nonnegNodePole i =>
    as_aux_lemma =>
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, pt_nodePole]
      have h : (0 : ℚ) ≤ (count (nodePoles data true) B.base.nodeSmall.tag (nodePaletteIndex i) : ℚ) := Nat.cast_nonneg _
      push_cast; linarith only [h]
  | nonnegExtBkt b sh fld =>
    as_aux_lemma =>
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, pt_extBkt]
      have hnn := B.exterior_nonnegative (bktOfFin3 b) sh
      fin_cases fld
      · have h : (0 : ℚ) ≤ (B.exteriorBucket (bktOfFin3 b) sh).tau := by exact_mod_cast hnn.2.1
        change ((-1 : ℤ) : ℚ) * ((B.exteriorBucket (bktOfFin3 b) sh).tau : ℚ) + 0 ≤ 0
        push_cast; linarith only [h]
      · have h : (0 : ℚ) ≤ (B.exteriorBucket (bktOfFin3 b) sh).count := by exact_mod_cast hnn.1
        change ((-1 : ℤ) : ℚ) * ((B.exteriorBucket (bktOfFin3 b) sh).count : ℚ) + 0 ≤ 0
        push_cast; linarith only [h]
      · have h : (0 : ℚ) ≤ (B.exteriorBucket (bktOfFin3 b) sh).leading := by exact_mod_cast hnn.2.2.1
        change ((-1 : ℤ) : ℚ) * ((B.exteriorBucket (bktOfFin3 b) sh).leading : ℚ) + 0 ≤ 0
        push_cast; linarith only [h]
      · have h : (0 : ℚ) ≤ (B.exteriorBucket (bktOfFin3 b) sh).middle := by exact_mod_cast hnn.2.2.2.1
        change ((-1 : ℤ) : ℚ) * ((B.exteriorBucket (bktOfFin3 b) sh).middle : ℚ) + 0 ≤ 0
        push_cast; linarith only [h]
      · have h : (0 : ℚ) ≤ (B.exteriorBucket (bktOfFin3 b) sh).planePole := by exact_mod_cast hnn.2.2.2.2
        change ((-1 : ℤ) : ℚ) * ((B.exteriorBucket (bktOfFin3 b) sh).planePole : ℚ) + 0 ≤ 0
        push_cast; linarith only [h]
  | nonnegOrigBkt k b sh fld =>
    as_aux_lemma =>
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, pt_origBkt]
      have hnn := B.original_geometry (bktOfFin3 b) k sh
      fin_cases fld
      · have h : (0 : ℚ) ≤ (B.originalBucket (bktOfFin3 b) k sh).count := by exact_mod_cast hnn.2.1
        change ((-1 : ℤ) : ℚ) * ((B.originalBucket (bktOfFin3 b) k sh).count : ℚ) + 0 ≤ 0
        push_cast; linarith only [h]
      · have h : (0 : ℚ) ≤ (B.originalBucket (bktOfFin3 b) k sh).tau := by exact_mod_cast hnn.2.2.1
        change ((-1 : ℤ) : ℚ) * ((B.originalBucket (bktOfFin3 b) k sh).tau : ℚ) + 0 ≤ 0
        push_cast; linarith only [h]
      · have h : (0 : ℚ) ≤ (B.originalBucket (bktOfFin3 b) k sh).leading := by exact_mod_cast hnn.2.2.2.1
        change ((-1 : ℤ) : ℚ) * ((B.originalBucket (bktOfFin3 b) k sh).leading : ℚ) + 0 ≤ 0
        push_cast; linarith only [h]
      · have h : (0 : ℚ) ≤ (B.originalBucket (bktOfFin3 b) k sh).middle := by exact_mod_cast hnn.2.2.2.2.1
        change ((-1 : ℤ) : ℚ) * ((B.originalBucket (bktOfFin3 b) k sh).middle : ℚ) + 0 ≤ 0
        push_cast; linarith only [h]
      · have h : (0 : ℚ) ≤ (B.originalBucket (bktOfFin3 b) k sh).planePole := by exact_mod_cast hnn.2.2.2.2.2.1
        change ((-1 : ℤ) : ℚ) * ((B.originalBucket (bktOfFin3 b) k sh).planePole : ℚ) + 0 ≤ 0
        push_cast; linarith only [h]
  | nonnegScalarZero idx =>
    as_aux_lemma =>
      simp only [J0H1RowTag.valid, Bool.or_eq_true, beq_iff_eq] at hv
      rcases hv with (rfl | rfl) | rfl
      · simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, pt_7]; norm_num
      · simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, pt_488]; norm_num
      · simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, pt_664]; norm_num
  | nonnegE =>
    as_aux_lemma =>
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, pt_4]
      have h : (0 : ℚ) ≤ (data.e.natDegree : ℚ) := Nat.cast_nonneg _; push_cast; linarith only [h]
  | nonnegOffRoot =>
    as_aux_lemma =>
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, pt_8]
      have h : (0 : ℚ) ≤ ((∑ z ∈ offRootZeros data, ROrder data z : ℤ) : ℚ) := by exact_mod_cast off_root_zeros_nonnegative data
      push_cast at h ⊢; linarith only [h]
  | nonnegFoldLeadRes =>
    as_aux_lemma =>
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, pt_9]
      have h : (0 : ℚ) ≤ (B.foldedLeadingResidual : ℚ) := by exact_mod_cast B.folded_leading_residual_nonnegative
      push_cast; linarith only [h]
  | nonnegN0 =>
    exact nonnegN0Point6416 (j0h1Point B kd) (pt_665 B kd)
  | nonnegExc =>
    exact nonnegExcPoint6416 (j0h1Point B kd) (pt_668 B kd)
  | nonnegExtBigLead =>
    as_aux_lemma =>
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, pt_127]
      have h : (0 : ℚ) ≤ ((exteriorBigTotals data).leading : ℚ) := by exact_mod_cast (exterior_big_budgets data B.base.inputs).2.1
      push_cast; linarith only [h]
  | nonnegOrigBigCount k =>
    exact nonnegOrigBigCount6416 (j0h1Point B kd) (nodeBigTotals data)
      (pt_304 B kd)
      (pt_484 B kd)
      (pt_660 B kd)
      (fun i => (node_big_budgets data B.base.inputs B.base.cap i).1) k
  | extTauEq b sh =>
    as_aux_lemma =>
      simp only [J0H1RowTag.valid, Bool.or_eq_true, beq_iff_eq] at hv
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, ↓reduceIte, eval_cons, eval_nil, pt_extBkt, extBktField_0, extBktField_1]
      fin_cases b
      · have h : (B.exteriorBucket .remainder sh).tau = (B.exteriorBucket .remainder sh).count := by simpa [bucketTotals] using (B.exterior_sizes .remainder sh).1
        have hq : ((B.exteriorBucket .remainder sh).tau : ℚ) = (B.exteriorBucket .remainder sh).count := by exact_mod_cast h
        simp only [bktOfFin3]; push_cast; linarith only [hq]
      · have h : (B.exteriorBucket .highPole sh).tau = (B.exteriorBucket .highPole sh).count := by simpa [bucketTotals] using (B.exterior_sizes .highPole sh).1
        have hq : ((B.exteriorBucket .highPole sh).tau : ℚ) = (B.exteriorBucket .highPole sh).count := by exact_mod_cast h
        simp only [bktOfFin3]; push_cast; linarith only [hq]
      · simp at hv
  | extTauLo sh =>
    as_aux_lemma =>
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, pt_extBkt, extBktField_0, extBktField_1]
      have hs : 2 * (B.exteriorBucket .largeOrder sh).count ≤ (B.exteriorBucket .largeOrder sh).tau := by
        simpa [bucketTotals] using B.exterior_sizes .largeOrder sh
      have hq : 2 * ((B.exteriorBucket .largeOrder sh).count : ℚ) ≤ (B.exteriorBucket .largeOrder sh).tau := by exact_mod_cast hs
      simp only [bktOfFin3_2]; push_cast; linarith only [hq]
  | extRemBox sh =>
    as_aux_lemma =>
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, pt_extBkt, extBktField_1, extBktField_2, extBktField_3]
      have hs : 19 * (B.exteriorBucket .remainder sh).count ≤ (B.exteriorBucket .remainder sh).leading + (B.exteriorBucket .remainder sh).middle := by
        simpa [bucketTotals] using (B.exterior_sizes .remainder sh).2
      have hq : 19 * ((B.exteriorBucket .remainder sh).count : ℚ) ≤ (B.exteriorBucket .remainder sh).leading + (B.exteriorBucket .remainder sh).middle := by exact_mod_cast hs
      simp only [bktOfFin3_0]; push_cast; linarith only [hq]
  | extHpPole sh =>
    as_aux_lemma =>
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, pt_extBkt, extBktField_1, extBktField_5]
      have hs : 5 * (B.exteriorBucket .highPole sh).count ≤ (B.exteriorBucket .highPole sh).ROrder := by
        simpa [bucketTotals] using (B.exterior_sizes .highPole sh).2
      have hq : 5 * ((B.exteriorBucket .highPole sh).count : ℚ) ≤ (B.exteriorBucket .highPole sh).ROrder := by exact_mod_cast hs
      simp only [bktOfFin3_1]; push_cast; linarith only [hq]
  | extDet b sh =>
    as_aux_lemma =>
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, pt_extBkt, extBktField_2, extBktField_5]
      have hg : (0 : ℚ) ≤ (B.exteriorBucket (bktOfFin3 b) sh).leading + 2 * (B.exteriorBucket (bktOfFin3 b) sh).ROrder := by
        exact_mod_cast (B.exterior_geometry (bktOfFin3 b) sh).2.1
      push_cast; linarith only [hg]
  | extPlane b sh =>
    as_aux_lemma =>
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, pt_extBkt, extBktField_2, extBktField_4, extBktField_5]
      have hg : ((B.exteriorBucket (bktOfFin3 b) sh).planePole : ℚ) ≤ 2 * (B.exteriorBucket (bktOfFin3 b) sh).leading + 4 * (B.exteriorBucket (bktOfFin3 b) sh).ROrder := by
        exact_mod_cast (B.exterior_geometry (bktOfFin3 b) sh).2.2.1
      push_cast; linarith only [hg]
  | ext5m b sh =>
    as_aux_lemma =>
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, pt_extBkt, extBktField_0, extBktField_2, extBktField_3, extBktField_4]
      have hg : 5 * ((B.exteriorBucket (bktOfFin3 b) sh).planePole : ℚ) ≤ (B.exteriorBucket (bktOfFin3 b) sh).leading + (B.exteriorBucket (bktOfFin3 b) sh).middle + 8 * (B.exteriorBucket (bktOfFin3 b) sh).tau := by
        exact_mod_cast (B.exterior_geometry (bktOfFin3 b) sh).2.2.2.1
      push_cast; linarith only [hg]
  | extCls0 b =>
    as_aux_lemma =>
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, pt_extBkt, extBktField_0, extBktField_4, extBktField_5]
      have hg : 2 * ((B.exteriorBucket (bktOfFin3 b) 0).tau : ℚ) ≤ (B.exteriorBucket (bktOfFin3 b) 0).planePole + (B.exteriorBucket (bktOfFin3 b) 0).ROrder := by
        exact_mod_cast (B.exterior_geometry (bktOfFin3 b) 0).2.2.2.2
      push_cast; linarith only [hg]
  | extCls1 b =>
    as_aux_lemma =>
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, pt_extBkt, extBktField_0, extBktField_2, extBktField_3, extBktField_4, extBktField_5]
      have hg : 8 * ((B.exteriorBucket (bktOfFin3 b) 1).tau : ℚ) + (B.exteriorBucket (bktOfFin3 b) 1).middle ≤ 2 * (B.exteriorBucket (bktOfFin3 b) 1).planePole + 4 * (B.exteriorBucket (bktOfFin3 b) 1).ROrder + (B.exteriorBucket (bktOfFin3 b) 1).leading := by
        exact_mod_cast (B.exterior_geometry (bktOfFin3 b) 1).2.2.2.2
      push_cast; linarith only [hg]
  | extCls2 b =>
    as_aux_lemma =>
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, pt_extBkt, extBktField_0, extBktField_2, extBktField_5]
      have hg : 8 * ((B.exteriorBucket (bktOfFin3 b) 2).tau : ℚ) ≤ 4 * (B.exteriorBucket (bktOfFin3 b) 2).ROrder + (B.exteriorBucket (bktOfFin3 b) 2).leading := by
        exact_mod_cast (B.exterior_geometry (bktOfFin3 b) 2).2.2.2.2
      push_cast; linarith only [hg]
  | origCntLeTau k b sh =>
    as_aux_lemma =>
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, pt_origBkt, origBktField_0, origBktField_1]
      have hg : ((B.originalBucket (bktOfFin3 b) k sh).count : ℚ) ≤ (B.originalBucket (bktOfFin3 b) k sh).tau := by
        exact_mod_cast (B.original_geometry (bktOfFin3 b) k sh).1
      push_cast; linarith only [hg]
  | origTauEq k b sh =>
    as_aux_lemma =>
      simp only [J0H1RowTag.valid, Bool.or_eq_true, beq_iff_eq] at hv
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, ↓reduceIte, eval_cons, eval_nil, pt_origBkt, origBktField_0, origBktField_1]
      fin_cases b
      · have h : (B.originalBucket .remainder k sh).tau = (B.originalBucket .remainder k sh).count := by simpa [bucketTotals] using (B.original_sizes .remainder k sh).1
        have hq : ((B.originalBucket .remainder k sh).tau : ℚ) = (B.originalBucket .remainder k sh).count := by exact_mod_cast h
        simp only [bktOfFin3]; push_cast; linarith only [hq]
      · have h : (B.originalBucket .highPole k sh).tau = (B.originalBucket .highPole k sh).count := by simpa [bucketTotals] using (B.original_sizes .highPole k sh).1
        have hq : ((B.originalBucket .highPole k sh).tau : ℚ) = (B.originalBucket .highPole k sh).count := by exact_mod_cast h
        simp only [bktOfFin3]; push_cast; linarith only [hq]
      · simp at hv
  | origTauLo k sh =>
    as_aux_lemma =>
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, pt_origBkt, origBktField_0, origBktField_1]
      have hs : 2 * (B.originalBucket .largeOrder k sh).count ≤ (B.originalBucket .largeOrder k sh).tau := by
        simpa [bucketTotals] using B.original_sizes .largeOrder k sh
      have hq : 2 * ((B.originalBucket .largeOrder k sh).count : ℚ) ≤ (B.originalBucket .largeOrder k sh).tau := by exact_mod_cast hs
      simp only [bktOfFin3_2]; push_cast; linarith only [hq]
  | origRemBox k sh =>
    as_aux_lemma =>
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, pt_origBkt, origBktField_0, origBktField_2, origBktField_3]
      have hs : 19 * (B.originalBucket .remainder k sh).count ≤ (B.originalBucket .remainder k sh).leading + ((B.originalBucket .remainder k sh).middle - nodeShift k * (B.originalBucket .remainder k sh).count) := by
        simpa [bucketTotals] using (B.original_sizes .remainder k sh).2
      have hq : (19 + (nodeShift k : ℚ)) * (B.originalBucket .remainder k sh).count ≤ (B.originalBucket .remainder k sh).leading + (B.originalBucket .remainder k sh).middle := by
        have : (19 + nodeShift k) * (B.originalBucket .remainder k sh).count ≤ (B.originalBucket .remainder k sh).leading + (B.originalBucket .remainder k sh).middle := by linarith only [hs]
        exact_mod_cast this
      simp only [bktOfFin3_0]; push_cast; linarith only [hq]
  | origHpPole k sh =>
    as_aux_lemma =>
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, pt_origBkt, origBktField_0, origBktField_5]
      have hs : 5 * (B.originalBucket .highPole k sh).count ≤ (B.originalBucket .highPole k sh).ROrder := by
        simpa [bucketTotals] using (B.original_sizes .highPole k sh).2
      have hq : 5 * ((B.originalBucket .highPole k sh).count : ℚ) ≤ (B.originalBucket .highPole k sh).ROrder := by exact_mod_cast hs
      simp only [bktOfFin3_1]; push_cast; linarith only [hq]
  | origDet k b sh =>
    as_aux_lemma =>
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, pt_origBkt, origBktField_0, origBktField_2, origBktField_5]
      have hg : (-(nodeDetAllowance k : ℚ)) * (B.originalBucket (bktOfFin3 b) k sh).count ≤ (B.originalBucket (bktOfFin3 b) k sh).leading + 2 * (B.originalBucket (bktOfFin3 b) k sh).ROrder := by
        exact_mod_cast (B.original_geometry (bktOfFin3 b) k sh).2.2.2.2.2.2.1
      push_cast; linarith only [hg]
  | origPlane k b sh =>
    as_aux_lemma =>
      simp only [J0H1RowTag.valid, bne_iff_ne] at hv
      have hne : sh ≠ 0 := fun h0 => hv (by rw [h0]; rfl)
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, pt_origBkt, origBktField_0, origBktField_2, origBktField_4, origBktField_5]
      have hg : ((B.originalBucket (bktOfFin3 b) k sh).planePole : ℚ) ≤ 2 * (B.originalBucket (bktOfFin3 b) k sh).leading + 4 * (B.originalBucket (bktOfFin3 b) k sh).ROrder + (2 - (nodeContact k : ℚ)) * (B.originalBucket (bktOfFin3 b) k sh).count := by
        exact_mod_cast ((B.original_geometry (bktOfFin3 b) k sh).2.2.2.2.2.2.2.2 hne).1
      push_cast; linarith only [hg]
  | orig5m k b sh =>
    as_aux_lemma =>
      simp only [J0H1RowTag.valid, bne_iff_ne] at hv
      have hne : sh ≠ 0 := fun h0 => hv (by rw [h0]; rfl)
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, pt_origBkt, origBktField_0, origBktField_1, origBktField_2, origBktField_3, origBktField_4]
      have hg : 5 * ((B.originalBucket (bktOfFin3 b) k sh).planePole : ℚ) + ((nodeWronskian k : ℚ) + 1 + nodeShift k) * (B.originalBucket (bktOfFin3 b) k sh).count ≤ (B.originalBucket (bktOfFin3 b) k sh).leading + (B.originalBucket (bktOfFin3 b) k sh).middle + 8 * (B.originalBucket (bktOfFin3 b) k sh).tau := by
        exact_mod_cast ((B.original_geometry (bktOfFin3 b) k sh).2.2.2.2.2.2.2.2 hne).2
      push_cast; linarith only [hg]
  | origCapLeA k b sh =>
    as_aux_lemma =>
      simp only [J0H1RowTag.valid, Bool.or_eq_true, beq_iff_eq] at hv
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, pt_origBkt, origBktField_0, origBktField_1, origBktField_2, origBktField_5]
      have hg := (B.original_geometry (bktOfFin3 b) k sh).2.2.2.2.2.2.2.1
      have hA : nodeContact k * (B.originalBucket (bktOfFin3 b) k sh).count ≤ (B.originalBucket (bktOfFin3 b) k sh).leading + 4 * (B.originalBucket (bktOfFin3 b) k sh).count + 4 * (B.originalBucket (bktOfFin3 b) k sh).ROrder - 8 * (B.originalBucket (bktOfFin3 b) k sh).tau := by
        rcases hv with h0 | h3
        · have : sh = 0 := Fin.ext h0; subst this; exact hg.2
        · have : sh = 3 := Fin.ext h3; subst this; exact hg.2.1
      have hq : ((nodeContact k : ℚ) - 4) * (B.originalBucket (bktOfFin3 b) k sh).count + 8 * (B.originalBucket (bktOfFin3 b) k sh).tau - (B.originalBucket (bktOfFin3 b) k sh).leading - 4 * (B.originalBucket (bktOfFin3 b) k sh).ROrder ≤ 0 := by
        have : (nodeContact k - 4) * (B.originalBucket (bktOfFin3 b) k sh).count + 8 * (B.originalBucket (bktOfFin3 b) k sh).tau - (B.originalBucket (bktOfFin3 b) k sh).leading - 4 * (B.originalBucket (bktOfFin3 b) k sh).ROrder ≤ 0 := by linarith only [hA]
        exact_mod_cast this
      push_cast; linarith only [hq]
  | orig2uLeMr k b sh =>
    as_aux_lemma =>
      simp only [J0H1RowTag.valid, Bool.or_eq_true, beq_iff_eq] at hv
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, pt_origBkt, origBktField_1, origBktField_4, origBktField_5]
      have hg := (B.original_geometry (bktOfFin3 b) k sh).2.2.2.2.2.2.2.1
      have hU : 2 * (B.originalBucket (bktOfFin3 b) k sh).tau ≤ (B.originalBucket (bktOfFin3 b) k sh).planePole + (B.originalBucket (bktOfFin3 b) k sh).ROrder := by
        rcases hv with h1 | h2
        · have : sh = 1 := Fin.ext h1; subst this; exact hg.1
        · have : sh = 2 := Fin.ext h2; subst this; exact hg.1
      have hq : 2 * ((B.originalBucket (bktOfFin3 b) k sh).tau : ℚ) ≤ (B.originalBucket (bktOfFin3 b) k sh).planePole + (B.originalBucket (bktOfFin3 b) k sh).ROrder := by exact_mod_cast hU
      push_cast; linarith only [hq]
  | origCapLeB k b sh =>
    as_aux_lemma =>
      simp only [J0H1RowTag.valid, Bool.or_eq_true, beq_iff_eq] at hv
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, pt_origBkt, origBktField_0, origBktField_3, origBktField_4]
      have hg := (B.original_geometry (bktOfFin3 b) k sh).2.2.2.2.2.2.2.1
      have hB : nodeContact k * (B.originalBucket (bktOfFin3 b) k sh).count ≤ (B.originalBucket (bktOfFin3 b) k sh).count + ((B.originalBucket (bktOfFin3 b) k sh).middle - nodeShift k * (B.originalBucket (bktOfFin3 b) k sh).count) - 2 * (B.originalBucket (bktOfFin3 b) k sh).planePole := by
        rcases hv with (h1 | h3) | h5
        · have : sh = 1 := Fin.ext h1; subst this; exact hg.2.2
        · have : sh = 3 := Fin.ext h3; subst this; exact hg.2.2
        · have : sh = 5 := Fin.ext h5; subst this; exact hg.2.2
      have hq : ((nodeContact k : ℚ) - 1 + nodeShift k) * (B.originalBucket (bktOfFin3 b) k sh).count - (B.originalBucket (bktOfFin3 b) k sh).middle + 2 * (B.originalBucket (bktOfFin3 b) k sh).planePole ≤ 0 := by
        have : (nodeContact k - 1 + nodeShift k) * (B.originalBucket (bktOfFin3 b) k sh).count - (B.originalBucket (bktOfFin3 b) k sh).middle + 2 * (B.originalBucket (bktOfFin3 b) k sh).planePole ≤ 0 := by linarith only [hB]
        exact_mod_cast this
      push_cast; linarith only [hq]
  | origBEqA4m k b =>
    as_aux_lemma =>
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, ↓reduceIte, eval_cons, eval_nil, pt_origBkt, origBktField_0, origBktField_2, origBktField_3, origBktField_4]
      have hE := ((B.original_geometry (bktOfFin3 b) k 2).2.2.2.2.2.2.2.1).2
      have hq : ((1 - nodeShift k) * (B.originalBucket (bktOfFin3 b) k 2).count - (B.originalBucket (bktOfFin3 b) k 2).leading + (B.originalBucket (bktOfFin3 b) k 2).middle + 2 * (B.originalBucket (bktOfFin3 b) k 2).planePole : ℤ) = 0 := by
        linarith only [hE]
      have hq' : (((1 - (nodeShift k : ℚ)) * (B.originalBucket (bktOfFin3 b) k 2).count - (B.originalBucket (bktOfFin3 b) k 2).leading + (B.originalBucket (bktOfFin3 b) k 2).middle + 2 * (B.originalBucket (bktOfFin3 b) k 2).planePole)) = 0 := by exact_mod_cast hq
      push_cast; linarith only [hq']
  | origBEqA k b =>
    as_aux_lemma =>
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, ↓reduceIte, eval_cons, eval_nil, pt_origBkt, origBktField_0, origBktField_1, origBktField_2, origBktField_3, origBktField_4, origBktField_5]
      have hE := ((B.original_geometry (bktOfFin3 b) k 4).2.2.2.2.2.2.2.1).2
      have hq : ((-3 - nodeShift k) * (B.originalBucket (bktOfFin3 b) k 4).count + 8 * (B.originalBucket (bktOfFin3 b) k 4).tau - (B.originalBucket (bktOfFin3 b) k 4).leading + (B.originalBucket (bktOfFin3 b) k 4).middle - 2 * (B.originalBucket (bktOfFin3 b) k 4).planePole - 4 * (B.originalBucket (bktOfFin3 b) k 4).ROrder : ℤ) = 0 := by
        linarith only [hE]
      have hq' : (((-3 - (nodeShift k : ℚ)) * (B.originalBucket (bktOfFin3 b) k 4).count + 8 * (B.originalBucket (bktOfFin3 b) k 4).tau - (B.originalBucket (bktOfFin3 b) k 4).leading + (B.originalBucket (bktOfFin3 b) k 4).middle - 2 * (B.originalBucket (bktOfFin3 b) k 4).planePole - 4 * (B.originalBucket (bktOfFin3 b) k 4).ROrder)) = 0 := by exact_mod_cast hq
      push_cast; linarith only [hq']
  | origCapLeC k b =>
    as_aux_lemma =>
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, pt_origBkt, origBktField_0, origBktField_2, origBktField_5]
      have hC := ((B.original_geometry (bktOfFin3 b) k 5).2.2.2.2.2.2.2.1).2.1
      have hq : ((nodeContact k - 3) * (B.originalBucket (bktOfFin3 b) k 5).count - (B.originalBucket (bktOfFin3 b) k 5).leading - 4 * (B.originalBucket (bktOfFin3 b) k 5).ROrder : ℤ) ≤ 0 := by
        linarith only [hC]
      have hq' : (((nodeContact k : ℚ) - 3) * (B.originalBucket (bktOfFin3 b) k 5).count - (B.originalBucket (bktOfFin3 b) k 5).leading - 4 * (B.originalBucket (bktOfFin3 b) k 5).ROrder) ≤ 0 := by exact_mod_cast hq
      push_cast; linarith only [hq']
  | origMrnEq2u k b sh =>
    as_aux_lemma =>
      simp only [J0H1RowTag.valid, Bool.or_eq_true, beq_iff_eq] at hv
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, ↓reduceIte, eval_cons, eval_nil, pt_origBkt, origBktField_0, origBktField_1, origBktField_4, origBktField_5]
      have hg := (B.original_geometry (bktOfFin3 b) k sh).2.2.2.2.2.2.2.1
      have hE : (B.originalBucket (bktOfFin3 b) k sh).planePole + (B.originalBucket (bktOfFin3 b) k sh).ROrder + (B.originalBucket (bktOfFin3 b) k sh).count = 2 * (B.originalBucket (bktOfFin3 b) k sh).tau := by
        rcases hv with h5 | h6
        · have : sh = 5 := Fin.ext h5; subst this; exact hg.1
        · have : sh = 6 := Fin.ext h6; subst this; exact hg.1
      have hq : ((B.originalBucket (bktOfFin3 b) k sh).planePole : ℚ) + (B.originalBucket (bktOfFin3 b) k sh).ROrder + (B.originalBucket (bktOfFin3 b) k sh).count = 2 * (B.originalBucket (bktOfFin3 b) k sh).tau := by exact_mod_cast hE
      push_cast; linarith only [hq]
  | extBig13 =>
    as_aux_lemma =>
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, pt_129, pt_130]
      have h : 13 * ((exteriorBigTotals data).count : ℚ) ≤ (exteriorBigTotals data).pole := by exact_mod_cast (exterior_big_budgets data B.base.inputs).2.2.2.2.1
      push_cast; linarith only [h]
  | extBig20 =>
    as_aux_lemma =>
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, pt_127, pt_129, pt_130]
      have h : 20 * ((exteriorBigTotals data).pole : ℚ) ≤ 7 * (exteriorBigTotals data).leading + 3 * (exteriorBigTotals data).count := by exact_mod_cast (exterior_big_budgets data B.base.inputs).2.2.2.2.2
      push_cast; linarith only [h]
  | origBig2 k =>
    exact origBig26416 (j0h1Point B kd) (nodeBigTotals data)
      (pt_304 B kd) (pt_305 B kd) (pt_307 B kd)
      (pt_484 B kd) (pt_485 B kd) (pt_487 B kd)
      (pt_660 B kd) (pt_661 B kd) (pt_663 B kd)
      (fun i => (node_big_budgets data B.base.inputs B.base.cap i).2.2.2.2.2.2) k
  | origBig20 k =>
    exact origBig206416 (j0h1Point B kd) (nodeBigTotals data)
      (pt_304 B kd) (pt_305 B kd) (pt_307 B kd)
      (pt_484 B kd) (pt_485 B kd) (pt_487 B kd)
      (pt_660 B kd) (pt_661 B kd) (pt_663 B kd)
      (fun i => (node_big_budgets data B.base.inputs B.base.cap i).2.2.2.2.2.1) k
  | sc112 =>
    as_aux_lemma =>
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, pt_0, pt_1, pt_2, pt_7, pt_11]
      have h := (Int.cast_le (R := ℚ)).2 (positive_root_infinity_slack data B.base.inputs)
      push_cast at h; push_cast; linarith only [h]
  | sc113 =>
    as_aux_lemma =>
      exact BetaKernel6410Models.row_tan10 hx0 (by rfl) (by rfl) (by rfl) ta
  | sc124 =>
    as_aux_lemma =>
      have hsat := (realizeB_at S kd (nativeWindow low)).2 bRow22 (by simp [bRows])
      have h686 : x 686 = pointB S kd 10 := pt_table B kd 10
      have h687 : x 687 = pointB S kd 11 := pt_table B kd 11
      have h688 : x 688 = pointB S kd 12 := pt_table B kd 12
      have h689 : x 689 = pointB S kd 13 := pt_table B kd 13
      have h692 : x 692 = pointB S kd 16 := pt_table B kd 16
      have h693 : x 693 = pointB S kd 17 := pt_table B kd 17
      have h724 : x 724 = pointB S kd 48 := pt_table B kd 48
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil]
      change (10485745 : ℚ) * x 0 + ((-2097152 : ℚ) * x 686 + ((-1048576 : ℚ) * x 687 +
        ((1048576 : ℚ) * x 688 + ((10485760 : ℚ) * x 689 + ((8388608 : ℚ) * x 692 +
        ((4194304 : ℚ) * x 693 + ((-4194304 : ℚ) * x 724 + 0))))))) ≤ 0
      rw [hx0, h686, h687, h688, h689, h692, h693, h724]
      norm_num [bRow22, RowSatLe, evalRow, BASE_DEN, N] at hsat
      linarith only [hsat]
  | sc127 =>
    as_aux_lemma =>
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, pt_0, pt_1, pt_3]
      have h := j0_middle_slack d.D
      unfold j0Weight; push_cast; linarith only [h]
  | sc129 =>
    as_aux_lemma =>
      exact BetaKernel6410Models.row_al hx0 (by rfl) (by rfl) (by rfl) alphabet
  | sc225 =>
    as_aux_lemma =>
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, pt_4, pt_5, pt_13]
      have h := large_root_excess_degree_budget B.level (by rw [B.j_eq]; omega : B.level.j ≤ 4)
      rw [B.order_eq] at h; push_cast at h ⊢; linarith only [h]
  | sc241 =>
    as_aux_lemma =>
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, ↓reduceIte, eval_cons, eval_nil, pt_2, pt_3, pt_4, pt_5, pt_6]
      have hInt : ((d.D.gj 2).natDegree : ℤ) + (d.D.gj 1).natDegree - 2097152 = 2 * betaFirstDegree data + data.source.natDegree :=
        data.degree_coefficient_source B.base.inputs.middle
      have h := congrArg (fun z : ℤ => (z : ℚ)) hInt
      push_cast at h; push_cast; linarith only [h]
  | sc242 =>
    as_aux_lemma =>
      have h685 : x 685 = pointB S kd 9 := pt_table B kd 9
      have h686 : x 686 = pointB S kd 10 := pt_table B kd 10
      have h692 : x 692 = pointB S kd 16 := pt_table B kd 16
      have h693 : x 693 = pointB S kd 17 := pt_table B kd 17
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, ↓reduceIte, eval_cons, eval_nil]
      change (1048576 : ℚ) * x 0 + ((4 : ℚ) * x 4 + ((1 : ℚ) * x 6 + ((-5242880 : ℚ) * x 685 +
        ((-2097152 : ℚ) * x 686 + ((-2097152 : ℚ) * x 692 + ((4194304 : ℚ) * x 693 + 0)))))) = 0
      rw [hx0, h685, h686, h692, h693]
      rcases coordinatesB S kd with ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c48⟩
      rw [c9, c10, c16, c17]
      have h := (j0_signed_degree_links data B.base.inputs p0 m21).1
      simp only [x, pt_4, pt_6, show N = 2097152 by rfl, Nat.cast_ofNat, Nat.cast_mul] at h ⊢
      linarith only [h]
  | sc243 =>
    as_aux_lemma =>
      have h685 : x 685 = pointB S kd 9 := pt_table B kd 9
      have h689 : x 689 = pointB S kd 13 := pt_table B kd 13
      have h692 : x 692 = pointB S kd 16 := pt_table B kd 16
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, ↓reduceIte, eval_cons, eval_nil]
      change (2097152 : ℚ) * x 0 + ((1 : ℚ) * x 2 + ((2 : ℚ) * x 11 + ((-1048576 : ℚ) * x 685 +
        ((-2097152 : ℚ) * x 689 + ((-2097152 : ℚ) * x 692 + 0))))) = 0
      rw [hx0, h685, h689, h692]
      rcases coordinatesB S kd with ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c48⟩
      rw [c9, c13, c16]
      have h := (j0_signed_degree_links data B.base.inputs p0 m21).2
      simp only [x, pt_2, pt_11, show N = 2097152 by rfl, Nat.cast_ofNat, Nat.cast_mul] at h ⊢
      linarith only [h]
  | sc265 =>
    as_aux_lemma =>
      have h687 : x 687 = pointB S kd 11 := pt_table B kd 11
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, ↓reduceIte, eval_cons, eval_nil]
      change (1 : ℚ) * x 2 + ((-2097152 : ℚ) * x 687 + 0) = 0
      rw [h687]
      rcases coordinatesB S kd with ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c48⟩
      rw [c11]; simp only [x, pt_2, show N = 2097152 by rfl, Nat.cast_ofNat]; ring
  | sc267 =>
    as_aux_lemma =>
      have h688 : x 688 = pointB S kd 12 := pt_table B kd 12
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, ↓reduceIte, eval_cons, eval_nil]
      change (2097152 : ℚ) * x 0 + ((1 : ℚ) * x 3 + ((-2097152 : ℚ) * x 688 + 0)) = 0
      rw [hx0, h688]
      rcases coordinatesB S kd with ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c48⟩
      rw [c12]; simp only [x, pt_3, show N = 2097152 by rfl, Nat.cast_ofNat]; ring
  | sc268 =>
    exact splitScalar6416 (j0h1Point B kd) (pt_10 B kd) (pt_665 B kd) (pt_671 B kd)
  | sc298 =>
    as_aux_lemma =>
      have h724 : x 724 = pointB S kd 48 := pt_table B kd 48
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, ↓reduceIte, eval_cons, eval_nil]
      change (1 : ℚ) * x 669 + ((-1048575 : ℚ) * x 724 + 0) = 0
      rw [h724]
      rcases coordinatesB S kd with ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c48⟩
      rw [c48]; simp only [x, pt_669, show wY = 1048575 by rfl, Nat.cast_ofNat]; ring
  | sc299 =>
    as_aux_lemma =>
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, ↓reduceIte, eval_cons, eval_nil, pt_0, pt_1, pt_669, j0Weight]
      push_cast; ring
  | sc647 =>
    as_aux_lemma =>
      have tax := j0_native_tax d low geom S p0 B.base.inputs.middle
      exact BetaKernel6410Models.row_bm hq hx0 (by rfl) (by rfl) (by rfl)
        (by rfl) (by rfl) (by rfl)
        (BetaKernel6410Models.j0Weight_nonneg d.D) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) ta al
        (BetaKernel6410Models.deriv_int d low deriv) tax (Int.ofNat_le.mpr sub) unpaid
  | scTaxCap =>
    as_aux_lemma =>
      have taxT := BetaKernel6410Models.j0_native_tax_tight d low geom S p0 B.base.inputs.middle
      exact BetaKernel6410Models.row_taxCap_7x2_at hx0 (by rfl) (by rfl)
        (by rfl) (by rfl) (by rfl) (by rfl)
        (by rfl) (by rfl) taxT
  | wide108 =>
    as_aux_lemma =>
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, wide108Form, BetaKernel6410.eval_append]
      have h1 : BetaKernel6410.eval (j0h1Point B kd) [(13, -1)] = -(largeRootExcess B.level : ℚ) := by
        simp only [eval_cons, eval_nil, pt_13]; push_cast; ring
      have h2 := eval_extBktLinear B kd 2 (-1) 1 0 0 0
      have hflat : ∀ (l : List (Fin 3)) (g : Fin 3 → LinearForm),
          BetaKernel6410.eval (j0h1Point B kd) (l.flatMap g) = (l.map fun i => BetaKernel6410.eval (j0h1Point B kd) (g i)).sum := by
        intro l g; induction l with
        | nil => simp [BetaKernel6410.eval]
        | cons a t ih => rw [List.flatMap_cons, BetaKernel6410.eval_append, List.map_cons, List.sum_cons, ih]
      have h3 : BetaKernel6410.eval (j0h1Point B kd)
          ((List.finRange 3).flatMap fun k =>
            (List.finRange 7).flatMap fun sh => [(origBktSlot k 2 sh 0, -1 - 0 * nodeShift k), (origBktSlot k 2 sh 1, 1), (origBktSlot k 2 sh 2, 0), (origBktSlot k 2 sh 3, 0), (origBktSlot k 2 sh 5, 0)]) =
          ((∑ i ∈ positiveNodeGroup B.level .largeOrder, (-1 + 1 * nodeTau data i + 0 * nodeLeading d.D i + 0 * nodeMiddle d.D i + 0 * nodeROrder data i) : ℤ) : ℚ) := by
        rw [hflat, ← Fin.sum_univ_def]; simp only [eval_origBktLinear, ← Int.cast_sum]
        apply congrArg (fun z : ℤ => (z : ℚ))
        rw [bktOfFin3_2]
        exact sum_palette (fun i => nodeKindIndex (d.D.k i)) (fun _ i => -1 + 1 * nodeTau data i + 0 * nodeLeading d.D i + 0 * nodeMiddle d.D i + 0 * nodeROrder data i)
      rw [h1, h2, h3]
      unfold largeRootExcess
      rw [B.order_eq]
      have e1 : (∑ x ∈ positiveExteriorGroup B.level .largeOrder, (-1 + 1 * tauOrder data x + 0 * leadingOrder d.D x + 0 * middleExteriorOrder d.D x + 0 * ROrder data x)) =
          ∑ x ∈ positiveExteriorGroup B.level .largeOrder, (tauOrder data x - 1) := Finset.sum_congr rfl fun _ _ => by ring
      have e2 : (∑ i ∈ positiveNodeGroup B.level .largeOrder, (-1 + 1 * nodeTau data i + 0 * nodeLeading d.D i + 0 * nodeMiddle d.D i + 0 * nodeROrder data i)) =
          ∑ i ∈ positiveNodeGroup B.level .largeOrder, (nodeTau data i - 1) := Finset.sum_congr rfl fun _ _ => by ring
      rw [bktOfFin3_2, e1, e2]; push_cast; linarith
  | wide111 =>
    as_aux_lemma =>
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, wide111Form, BetaKernel6410.eval_append,
        eval_extFoldForm, eval_origFoldForm]
      have h6 : BetaKernel6410.eval (j0h1Point B kd) [(6, -2)] = -2 * (betaFirstDegree data : ℚ) := by
        simp only [eval_cons, eval_nil, pt_6]; norm_num
      have hphi := (Int.cast_le (R := ℚ)).2 B.phi_fold_bound
      have he1 : (fun x => (0 : ℤ) + 0 * tauOrder data x + 1 * leadingOrder d.D x + 1 * middleExteriorOrder d.D x + 0 * ROrder data x) =
          fun x => leadingOrder d.D x + middleExteriorOrder d.D x := funext fun _ => by ring
      have he2 : (fun i => (-1 : ℤ) + 0 * nodeTau data i + 1 * nodeLeading d.D i + 1 * nodeMiddle d.D i + 0 * nodeROrder data i) =
          fun i => nodeLeading d.D i + nodeMiddle d.D i - 1 := funext fun _ => by ring
      rw [h6, he1, he2]; push_cast at hphi; linarith only [hphi]
  | wide125 =>
    exact wide125_6416 (j0h1Point B kd) (pt_665 B kd) (pt_664 B kd)
      ((orig_bound_6416 B kd 2).trans_eq (count0_6416 d.D))
  | wide126 =>
    exact wide126_6416 (j0h1Point B kd) (pt_10 B kd) (pt_664 B kd) (pt_488 B kd)
      ((orig_bound_6416 B kd 1).trans_eq (count1_6416 d.D))
      ((orig_bound_6416 B kd 2).trans_eq (count0_6416 d.D))
  | wide128 =>
    as_aux_lemma =>
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, wide128Form, BetaKernel6410.eval_append,
        eval_finRange, eval_origRootCountForm, pt_extPole]
      have h45 : BetaKernel6410.eval (j0h1Point B kd) [(4, -8), (5, -1)] = -(data.source.natDegree : ℚ) := by
        simp only [eval_cons, eval_nil, pt_4, pt_5]; push_cast; ring
      have hb := (Int.cast_le (R := ℚ)).2 B.source_count_budget
      rw [h45]; simp only [Fin.sum_univ_three] at hb; push_cast at hb ⊢; linarith only [hb]
  | wide240 =>
    as_aux_lemma =>
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, ↓reduceIte, wide240Form, BetaKernel6410.eval_append, eval_extFoldForm, eval_origFoldForm]
      have h04 : BetaKernel6410.eval (j0h1Point B kd) [(0, -262144), (4, -1)] = -262144 - (data.e.natDegree : ℚ) := by
        simp only [eval_cons, eval_nil, pt_0, pt_4]; push_cast; ring
      have he1 : (fun x => (0 : ℤ) + 1 * tauOrder data x + 0 * leadingOrder d.D x + 0 * middleExteriorOrder d.D x + 0 * ROrder data x) = tauOrder data := funext fun _ => by ring
      have he2 : (fun i => (0 : ℤ) + 1 * nodeTau data i + 0 * nodeLeading d.D i + 0 * nodeMiddle d.D i + 0 * nodeROrder data i) = nodeTau data := funext fun _ => by ring
      have htau := congrArg (fun a : ℤ => (a : ℚ)) B.tau_fold_exact
      have hd : (data.d.natDegree : ℚ) = 262144 + data.e.natDegree := by exact_mod_cast data.degree_d
      rw [h04, he1, he2]; push_cast at htau; linarith only [htau, hd]
  | wide266 =>
    as_aux_lemma =>
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, ↓reduceIte, wide266Form, BetaKernel6410.eval_append, eval_scaleForm,
        eval_extFoldForm, eval_origFoldForm, eval_poleLeadForm]
      have h29 : BetaKernel6410.eval (j0h1Point B kd) [(2, 1), (9, -1), (488, -1), (664, -1)] = ((d.D.gj 2).natDegree : ℚ) - B.foldedLeadingResidual := by
        simp only [eval_cons, eval_nil, pt_2, pt_9, pt_488, pt_664]; push_cast; ring
      have he1 : (fun x => (0 : ℤ) + 0 * tauOrder data x + 1 * leadingOrder d.D x + 0 * middleExteriorOrder d.D x + 0 * ROrder data x) = leadingOrder d.D := funext fun _ => by ring
      have he2 : (fun i => (0 : ℤ) + 0 * nodeTau data i + 1 * nodeLeading d.D i + 0 * nodeMiddle d.D i + 0 * nodeROrder data i) = nodeLeading d.D := funext fun _ => by ring
      rw [h29, he1, he2]; unfold J0H1Ledger.foldedLeadingResidual; push_cast; ring
  | wide269 =>
    as_aux_lemma =>
      simp only [J0H1RowTag.row, BetaKernel6410.Row.Holds, ↓reduceIte, wide269Form, BetaKernel6410.eval_append, eval_scaleForm,
        eval_extFoldForm, eval_origFoldForm, eval_poleRForm]
      have h118 : BetaKernel6410.eval (j0h1Point B kd) [(11, 1), (8, -1)] = (spatialDegree data.R : ℚ) - ((∑ z ∈ offRootZeros data, ROrder data z : ℤ) : ℚ) := by
        simp only [eval_cons, eval_nil, pt_8, pt_11]; push_cast; ring
      have he1 : (fun x => (0 : ℤ) + 0 * tauOrder data x + 0 * leadingOrder d.D x + 0 * middleExteriorOrder d.D x + 1 * ROrder data x) = ROrder data := funext fun _ => by ring
      have he2 : (fun i => (0 : ℤ) + 0 * nodeTau data i + 0 * nodeLeading d.D i + 0 * nodeMiddle d.D i + 1 * nodeROrder data i) = nodeROrder data := funext fun _ => by ring
      have hR := congrArg (fun a : ℤ => (a : ℚ)) B.signed_R_fold
      rw [h118, he1, he2]; push_cast at hR ⊢; linarith only [hR]
  | wide645 =>
    exact bucket645_6416 (j0h1Point B kd) (B.boundedNode .H).tally
      (fun b c => (B.originalBucket b 0 c).count) (pt_666 B kd) (pt_8 B kd)
      (pt_nodeColH B kd) (fun b sh => pt_origBkt B kd 0 b sh 0)
      (B.eligible_high_budget low.orderCap (fun i _ => d.primitiveFibre i))

theorem j0h1_satisfies_all {u₀ u₁ : I → Fld} {seed : ℕ} (hq : seed = 1 ∨ seed = 2)
    {f : B6402HardFactor.Model u₀ u₁ seed} {z : Fld} {P : Fld[X]} {Az : Finset I}
    (d : B6407NativeLabelAssembly.NativeAt f z P Az) (low : B6407NativeLabelAssembly.LowRepresentative d)
    (geom : B6407SmallGateOrdinary.Geometry f) (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (B : J0H1Ledger data) (p0 : S.P0 = 0) (m21 : S.M21 ≠ 0)
    (tangent : 6 * d.D.n0 + 3 * (d.D.n1 - (B6407NativePlace.nativeFiniteOneSites d.D).card) ≤ 46760)
    (alphabet : (B6407NativePlace.nativeFiniteOneSites d.D).card + 2 * B6407H16Total.nativeExceptional d.D + 6 * d.D.n3 ≤ 134541)
    (unpaid : ¬B6412ThirdMarked.Long.AffinePass seed (j0Weight d.D) d.D.n0 d.D.n1 d.D.n3
      (J0Ledger.exceptionalCount d.D) (J0Ledger.finiteOneCount d.D) (J0Ledger.taxDegree d.D)) :
    BetaKernel6410.Satisfies BetaKernel6410.J0H1.rows (j0h1Point B (mkKerD45KData S p0 m21)) := by
  intro i hi
  have hc := rowTags_ok
  unfold checkRowTags at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  have hmem : i ∈ List.range BetaKernel6410.J0H1.rows.size := List.mem_range.mpr hi
  have hall := List.all_eq_true.mp hc.2 i hmem
  have hit : i < rowTags.size := hc.1 ▸ hi
  simp only [Array.getElem?_eq_getElem hit, Array.getElem?_eq_getElem hi, Bool.and_eq_true] at hall
  exact holds_of_sameSparseRow hall.2
    (J0H1RowTag.holds hq d low geom deriv B p0 m21 tangent alphabet unpaid rowTags[i] hall.1)

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.J0H1
