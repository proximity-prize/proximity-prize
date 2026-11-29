import ProximityPrize.SubmissionBinaryLower.BetaKernelPositivePaletteAssignment
import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveRootLedger
import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0PaletteValues
set_option Elab.async false

-- merged module BetaKernelPositiveAssignment
section Merged_BetaKernelPositiveAssignment
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

open Polynomial B6407NativePlace B6407Table4Common
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option maxRecDepth 6900
set_option maxHeartbeats 3800000

local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index

variable {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}

/-- The finite column and bucket assignment on the actual places of a
positive-level flat beta witness. -/
structure PositiveLedger (data : NativeFlatBetaData S p q r) where
  level : NativeRootLevel data
  mode : Fin 4
  order_eq : level.modeledOrder=positiveModeOrder mode
  base : J0Ledger data
  boundedNode : ∀ kind, PositiveColumnAssignment
    (boundedOriginalPalette mode kind) (boundedOriginalSites level kind)
    (nodeLeading D) (nodeMiddle D) (nodeROrder data)
    LevelOneRootColumn.leading LevelOneRootColumn.middle LevelOneRootColumn.order
  boundedExterior : PositiveColumnAssignment
    (boundedExteriorPalette mode) (boundedPositiveExterior level)
    (leadingOrder D) (middleExteriorOrder D) (ROrder data)
    LevelOneRootColumn.leading LevelOneRootColumn.middle LevelOneRootColumn.order

noncomputable def PositiveLedger.native (data : NativeFlatBetaData S p q r)
    (G : PlaceInputs D p q r) (cap : ∀ i,D.k i≤4)
    (F : NativeRootLevel data) (v : Fin 4) (eq : F.modeledOrder=positiveModeOrder v) :
    PositiveLedger data :=
  ⟨F,v,eq,J0Ledger.native data G cap,nativeBoundedOriginal F G cap v eq,nativeBoundedExterior F G v eq⟩

namespace PositiveLedger

variable {data : NativeFlatBetaData S p q r} (A : PositiveLedger data)

noncomputable def originalBucket (bucket : PositiveRootBucket) (k : Fin 3) (shape : Fin 7) :
    NodeRootTotals := (A.base.node.positivePart A.level bucket).totals k shape

noncomputable def exteriorBucket (bucket : PositiveRootBucket) (shape : Fin 3) :
    ExteriorRootTotals := (A.base.exterior.positivePart A.level bucket).totals shape

theorem original_sizes (bucket : PositiveRootBucket) (k : Fin 3) (shape : Fin 7) :
    let n := A.originalBucket bucket k shape
    bucketTotals bucket A.level.modeledOrder n.count n.tau n.leading
      (n.middle-nodeShift k*n.count) n.ROrder :=
  A.base.node.positivePart_sizes A.level bucket k shape

theorem exterior_sizes (bucket : PositiveRootBucket) (shape : Fin 3) :
    let n := A.exteriorBucket bucket shape
    bucketTotals bucket A.level.modeledOrder n.count n.tau n.leading n.middle n.ROrder :=
  A.base.exterior.positivePart_sizes A.level bucket shape

theorem original_geometry (bucket : PositiveRootBucket) (k : Fin 3) (shape : Fin 7) :
    let t := A.originalBucket bucket k shape
    t.count≤t.tau ∧ 0≤t.count ∧ 0≤t.tau ∧ 0≤t.leading ∧ 0≤t.middle ∧ 0≤t.planePole ∧
    -nodeDetAllowance k*t.count≤t.leading+2*t.ROrder ∧ t.geometry k shape ∧
    (shape≠0 → t.planePole≤2*t.leading+4*t.ROrder+(2-nodeContact k)*t.count ∧
      5*t.planePole+(nodeWronskian k+1+nodeShift k)*t.count≤t.leading+t.middle+8*t.tau) :=
  (A.base.node.positivePart A.level bucket).budgets k shape

theorem exterior_geometry (bucket : PositiveRootBucket) (shape : Fin 3) :
    let t := A.exteriorBucket bucket shape
    t.count≤t.tau ∧ 0≤t.leading+2*t.ROrder ∧ t.planePole≤2*t.leading+4*t.ROrder ∧
      5*t.planePole≤t.leading+t.middle+8*t.tau ∧
      exteriorRootClass shape t.leading t.middle t.ROrder t.tau t.planePole :=
  (A.base.exterior.positivePart A.level bucket).satisfies shape

theorem exterior_nonnegative (bucket : PositiveRootBucket) (shape : Fin 3) :
    let t := A.exteriorBucket bucket shape
    0≤t.count ∧ 0≤t.tau ∧ 0≤t.leading ∧ 0≤t.middle ∧ 0≤t.planePole := by
  let B := A.base.exterior.positivePart A.level bucket
  have h (x : L) (hx : x∈B.group shape) := B.shape x (Finset.mem_filter.mp hx).1
  have tau (x : L) (hx : x∈B.group shape) : 0≤tauOrder data x :=
    (B.positive x (Finset.mem_filter.mp hx).1).le
  exact ⟨Int.natCast_nonneg _,Finset.sum_nonneg tau,
    Finset.sum_nonneg (fun x hx => (h x hx).1),Finset.sum_nonneg (fun x hx => (h x hx).2.1),
    Finset.sum_nonneg (fun x hx => (h x hx).2.2.1)⟩

theorem derivative_excess (small : A.level.j≤4) :
    (largeRootExcess A.level:ℚ)/(A.level.modeledOrder:ℚ)≤
      (data.e.natDegree:ℚ)/(A.level.modeledOrder:ℚ)+
        (data.source.natDegree:ℚ)/(8*(A.level.modeledOrder:ℚ)) :=
  large_root_excess_degree_budget A.level small

private theorem kind_index (n : ℕ) : nodeKindOfIndex (nodeKindIndex n)=nodeKind n := by
  rcases n with _ | (_ | _) <;> rfl

private theorem kind_injective : Function.Injective nodeKindOfIndex := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | nomatch h

theorem sum_bounded_original (w : I → ℤ) :
    (∑ k,∑ i∈boundedOriginalSites A.level (nodeKindOfIndex k),w i)=
      ∑ i∈boundedPositiveNodes A.level,w i := by
  have eq (k : Fin 3) : boundedOriginalSites A.level (nodeKindOfIndex k)=
      (boundedPositiveNodes A.level).filter (fun i => nodeKindIndex (D.k i)=k) := by
    ext i
    simp only [boundedOriginalSites,Finset.mem_filter,←kind_index]
    exact and_congr_right (fun _ => kind_injective.eq_iff)
  simp only [eq]
  exact sum_palette (fun i => nodeKindIndex (D.k i)) (fun _ => w)

noncomputable def boundedLeadingEstimate : ℤ :=
  (∑ i,((boundedExteriorPalette A.mode).get i).leading * A.boundedExterior.tally i)+
  (∑ k,∑ i,((boundedOriginalPalette A.mode (nodeKindOfIndex k)).get i).leading *
    (A.boundedNode (nodeKindOfIndex k)).tally i)




noncomputable def boundedLeadingExact : ℤ :=
  (∑ x∈boundedPositiveExterior A.level,leadingOrder D x)+
  (∑ i∈boundedPositiveNodes A.level,nodeLeading D i)

noncomputable def representedLeading : ℤ :=
  A.base.representedLeading-A.boundedLeadingExact+A.boundedLeadingEstimate



noncomputable def originalRootCount (k : Fin 3) : ℤ :=
  (∑ i,(A.boundedNode (nodeKindOfIndex k)).tally i)+
  ((∑ c,(A.originalBucket .remainder k c).count)+
    (∑ c,(A.originalBucket .highPole k c).count)+
    (∑ c,(A.originalBucket .largeOrder k c).count))

theorem original_root_count_exact (k : Fin 3) :
    A.originalRootCount k=∑ c,(A.base.node.totals k c).count := by
  have h (b : PositiveRootBucket) : (∑ c,(A.originalBucket b k c).count)=
      ∑ i∈positiveNodeGroup A.level b, if nodeKindIndex (D.k i)=k then (1:ℤ) else 0 :=
    (A.base.node.positivePart A.level b).sum_counts_for_kind k
  have bnd : (∑ i,(A.boundedNode (nodeKindOfIndex k)).tally i)=
      ∑ i∈positiveNodeGroup A.level .bounded, if nodeKindIndex (D.k i)=k then (1:ℤ) else 0 := by
    rw [(A.boundedNode (nodeKindOfIndex k)).total_count, bounded_positive_node_group]
    have matchSets : boundedOriginalSites A.level (nodeKindOfIndex k)=
        (boundedPositiveNodes A.level).filter (fun i => nodeKindIndex (D.k i)=k) := by
      ext i
      simp only [boundedOriginalSites,Finset.mem_filter,←kind_index]
      exact and_congr_right (fun _ => kind_injective.eq_iff)
    rw [matchSets,←Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
  have all := sum_positive_nodes A.level (fun i => if nodeKindIndex (D.k i)=k then (1:ℤ) else 0)
  rw [←A.base.node.sum_counts_for_kind] at all
  unfold originalRootCount
  rw [bnd,h .remainder,h .highPole,h .largeOrder]
  simpa only [Fin.sum_univ_four,positiveRootBucketAt,Fin.val_zero,Fin.val_one,Fin.val_two,
    show (3:Fin 4).val=3 from rfl,add_assoc,add_zero] using all

theorem original_count_budget (k : Fin 3) :
    A.originalRootCount k+
      (∑ i, (if (nodePalette.get i).kind=nodeKindOfIndex k then (1:ℤ) else 0)*
        (count (nodePoles data true) A.base.nodeSmall.tag i:ℤ))+
      (nodeBigTotals data k).count≤
      ((Finset.univ : Finset I).filter fun i => nodeKindIndex (D.k i)=k).card := by
  rw [A.original_root_count_exact]
  exact original_count_total data A.base.node A.base.nodeSmall k

theorem source_count_budget :
    (∑ i,(exteriorPalette i).sourceOrder*(count (exteriorPoles data true) A.base.exteriorSmall.tag i:ℤ))+
      (∑ k,A.originalRootCount k)≤data.source.natDegree := by
  simp only [A.original_root_count_exact]
  exact source_count_totals_le data A.base.inputs A.base.cap A.base.exteriorSmall A.base.node

end PositiveLedger


end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelPositiveAssignment

-- merged module BetaKernelPositiveRootFold
section Merged_BetaKernelPositiveRootFold
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositiveLedger

open Polynomial B6407NativePlace B6407Table4Common
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index

set_option maxRecDepth 6600

variable {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
variable {data : NativeFlatBetaData S p q r} (A : PositiveLedger data)

noncomputable def exteriorFold (explicit : LevelOneRootColumn → ℤ) (aggregate : L → ℤ) : ℤ :=
  (∑ i,explicit ((boundedExteriorPalette A.mode).get i)*A.boundedExterior.tally i)+
  (∑ b : Fin 3, ∑ x∈positiveExteriorGroup A.level (positiveRootBucketAt b.succ),aggregate x)

noncomputable def originalFold (explicit : LevelOneRootColumn → ℤ) (aggregate : I → ℤ) : ℤ :=
  (∑ k,∑ i,explicit ((boundedOriginalPalette A.mode (nodeKindOfIndex k)).get i)*
    (A.boundedNode (nodeKindOfIndex k)).tally i)+
  (∑ b : Fin 3, ∑ x∈positiveNodeGroup A.level (positiveRootBucketAt b.succ),aggregate x)

theorem exterior_fold_le (explicit : LevelOneRootColumn → ℤ) (aggregate truth : L → ℤ)
    (es : ∀ x∈boundedPositiveExterior A.level,
      explicit ((boundedExteriorPalette A.mode).get (A.boundedExterior.tag x))≤truth x)
    (as : ∀ b : Fin 3,∀ x∈positiveExteriorGroup A.level (positiveRootBucketAt b.succ),
      aggregate x≤truth x) :
    A.exteriorFold explicit aggregate≤∑ x∈exteriorRoots data,truth x := by
  unfold exteriorFold PositiveColumnAssignment.tally
  rw [sum_by_palette]
  have all := sum_positive_exterior A.level truth
  rw [Fin.sum_univ_succ] at all
  change (∑ x∈positiveExteriorGroup A.level .bounded,truth x)+_=_ at all
  rw [bounded_positive_exterior_group] at all
  rw [←all]
  exact add_le_add (Finset.sum_le_sum es) (Finset.sum_le_sum fun b _ => Finset.sum_le_sum (as b))

theorem original_fold_le (explicit : LevelOneRootColumn → ℤ) (aggregate truth : I → ℤ)
    (es : ∀ k : Fin 3,∀ i∈boundedOriginalSites A.level (nodeKindOfIndex k),
      explicit ((boundedOriginalPalette A.mode (nodeKindOfIndex k)).get
        ((A.boundedNode (nodeKindOfIndex k)).tag i))≤truth i)
    (as : ∀ b : Fin 3,∀ i∈positiveNodeGroup A.level (positiveRootBucketAt b.succ),
      aggregate i≤truth i) :
    A.originalFold explicit aggregate≤∑ i∈nodeRoots data,truth i := by
  have explicitBound (k : Fin 3) :
      (∑ i,explicit ((boundedOriginalPalette A.mode (nodeKindOfIndex k)).get i)*
          (A.boundedNode (nodeKindOfIndex k)).tally i)≤
      ∑ i∈boundedOriginalSites A.level (nodeKindOfIndex k),truth i := by
    unfold PositiveColumnAssignment.tally
    rw [sum_by_palette]
    exact Finset.sum_le_sum (es k)
  have b := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 3))) fun k _ => explicitBound k
  rw [A.sum_bounded_original] at b
  have all := sum_positive_nodes A.level truth
  rw [Fin.sum_univ_succ] at all
  change (∑ i∈positiveNodeGroup A.level .bounded,truth i)+_=_ at all
  rw [bounded_positive_node_group] at all
  unfold originalFold
  rw [←all]
  exact add_le_add b (Finset.sum_le_sum fun j _ => Finset.sum_le_sum (as j))

theorem exterior_fold_exact (explicit : LevelOneRootColumn → ℤ) (truth : L → ℤ)
    (es : ∀ x∈boundedPositiveExterior A.level,
      explicit ((boundedExteriorPalette A.mode).get (A.boundedExterior.tag x))=truth x) :
    A.exteriorFold explicit truth=∑ x∈exteriorRoots data,truth x := by
  unfold exteriorFold PositiveColumnAssignment.tally
  rw [sum_by_palette,Finset.sum_congr rfl es]
  have all := sum_positive_exterior A.level truth
  rw [Fin.sum_univ_succ] at all
  change (∑ x∈positiveExteriorGroup A.level .bounded,truth x)+_=_ at all
  rw [bounded_positive_exterior_group] at all
  exact all

theorem original_fold_exact (explicit : LevelOneRootColumn → ℤ) (truth : I → ℤ)
    (es : ∀ k : Fin 3,∀ i∈boundedOriginalSites A.level (nodeKindOfIndex k),
      explicit ((boundedOriginalPalette A.mode (nodeKindOfIndex k)).get
        ((A.boundedNode (nodeKindOfIndex k)).tag i))=truth i) :
    A.originalFold explicit truth=∑ i∈nodeRoots data,truth i := by
  have bounded (k : Fin 3) :
      (∑ i,explicit ((boundedOriginalPalette A.mode (nodeKindOfIndex k)).get i)*
          (A.boundedNode (nodeKindOfIndex k)).tally i)=
      ∑ i∈boundedOriginalSites A.level (nodeKindOfIndex k),truth i := by
    unfold PositiveColumnAssignment.tally
    rw [sum_by_palette,Finset.sum_congr rfl (es k)]
  unfold originalFold
  simp only [bounded,A.sum_bounded_original]
  have all := sum_positive_nodes A.level truth
  rw [Fin.sum_univ_succ] at all
  change (∑ i∈positiveNodeGroup A.level .bounded,truth i)+_=_ at all
  rw [bounded_positive_node_group] at all
  exact all

theorem tau_fold_exact :
    A.exteriorFold (fun _ => A.level.modeledOrder) (tauOrder data)+
      A.originalFold (fun _ => A.level.modeledOrder) (nodeTau data)=data.d.natDegree := by
  have ex := A.exterior_fold_exact (fun _ => (A.level.modeledOrder:ℤ)) (tauOrder data)
    (fun x hx => ((show positiveRootBucket .bounded A.level.modeledOrder
      (tauOrder data x) (leadingOrder D x) (middleExteriorOrder D x) (ROrder data x) from
        (Finset.mem_filter.mp hx).2).1).symm)
  have no := A.original_fold_exact (fun _ => (A.level.modeledOrder:ℤ)) (nodeTau data)
    (fun k i hi => ((show positiveRootBucket .bounded A.level.modeledOrder (nodeTau data i)
      (nodeLeading D i) (nodeMiddle D i) (nodeROrder data i) from
        (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2).1).symm)
  rw [ex,no,←tau_exact_degree data,sum_beta_roots_split]
  simp only [node_tau_mapped]

theorem R_fold_exact :
    A.exteriorFold LevelOneRootColumn.order (ROrder data)+
      A.originalFold LevelOneRootColumn.order (nodeROrder data) =
      ∑ x∈betaRoots data,ROrder data x := by
  rw [A.exterior_fold_exact _ _ (fun x hx => (A.boundedExterior.fits x hx).1),
      A.original_fold_exact _ _ (fun k i hi => ((A.boundedNode (nodeKindOfIndex k)).fits i hi).1),
      sum_beta_roots_split]
  simp only [node_rOrder_mapped]

theorem phi_fold_bound :
    A.exteriorFold (fun c => c.leading+c.middle) (fun x => leadingOrder D x+middleExteriorOrder D x)+
      A.originalFold (fun c => c.leading+c.middle-1) (fun i => nodeLeading D i+nodeMiddle D i-1)≤
      2*betaFirstDegree data := by
  have ex := A.exterior_fold_le (fun c => c.leading+c.middle)
    (fun x => leadingOrder D x+middleExteriorOrder D x) (fun x => leadingOrder D x+middleExteriorOrder D x)
    (fun x hx => add_le_add (A.boundedExterior.fits x hx).2.1 (A.boundedExterior.fits x hx).2.2)
    (fun _ _ _ => le_rfl)
  have no := A.original_fold_le (fun c => c.leading+c.middle-1)
    (fun i => nodeLeading D i+nodeMiddle D i-1) (fun i => nodeLeading D i+nodeMiddle D i-1)
    (fun k i hi => sub_le_sub_right (add_le_add ((A.boundedNode (nodeKindOfIndex k)).fits i hi).2.1
      ((A.boundedNode (nodeKindOfIndex k)).fits i hi).2.2) 1)
    (fun _ _ _ => le_rfl)
  have h := beta_level_zero_first_budget data A.base.inputs A.base.cap
  rw [sum_beta_roots_split] at h
  have exterior (x : L) (hx : x∈exteriorRoots data) :
      leadingOrder D x+middleOrder D x-sourceOrder data x=leadingOrder D x+middleExteriorOrder D x := by
    rw [exterior_middle_eq D A.base.inputs.middle x (exteriorRoots_outside data x hx),
      exterior_root_source_order data A.base.inputs x hx,sub_zero]
  have original (i : I) (hi : i∈nodeRoots data) :
      leadingOrder D (nativeDomainEmbedding i)+middleOrder D (nativeDomainEmbedding i)-
      sourceOrder data (nativeDomainEmbedding i)=nodeLeading D i+nodeMiddle D i-1 := by
    rw [node_leading_mapped,node_middle_mapped D A.base.inputs.middle,
      original_root_source_order data A.base.inputs A.base.cap i hi]
  rw [Finset.sum_congr rfl exterior,Finset.sum_congr rfl original] at h
  exact (add_le_add ex no).trans h

noncomputable def poleLeading : ℤ :=
  (∑ i,(exteriorPalette i).leading*(count (exteriorPoles data true) A.base.exteriorSmall.tag i:ℤ))+
  (exteriorBigTotals data).leading+
  (∑ i,(nodePalette.get i).leading*(count (nodePoles data true) A.base.nodeSmall.tag i:ℤ))+
  (∑ k,(nodeBigTotals data k).leading)

theorem leading_fold_budget :
    A.exteriorFold LevelOneRootColumn.leading (leadingOrder D)+
      A.originalFold LevelOneRootColumn.leading (nodeLeading D)+A.poleLeading≤(D.gj 2).natDegree := by
  have e := A.exterior_fold_le LevelOneRootColumn.leading (leadingOrder D) (leadingOrder D)
    (fun x hx => (A.boundedExterior.fits x hx).2.1) (fun _ _ _ => le_rfl)
  have n := A.original_fold_le LevelOneRootColumn.leading (nodeLeading D) (nodeLeading D)
    (fun k i hi => ((A.boundedNode (nodeKindOfIndex k)).fits i hi).2.1) (fun _ _ _ => le_rfl)
  have pay := A.base.representedLeading_le
  unfold J0Ledger.representedLeading at pay
  simp only [ExteriorRootAssignment.totals,NodeRootAssignment.totals] at pay
  rw [A.base.exterior.sum_groups (fun _ => leadingOrder D), A.base.node.sum_groups (fun _ _ => nodeLeading D)] at pay
  unfold poleLeading
  linarith only [e,n,pay]

noncomputable def foldedLeadingResidual : ℤ :=
  ((D.gj 2).natDegree:ℤ)-
    (A.exteriorFold LevelOneRootColumn.leading (leadingOrder D)+
      A.originalFold LevelOneRootColumn.leading (nodeLeading D)+A.poleLeading)

theorem folded_leading_residual_nonnegative : 0≤A.foldedLeadingResidual :=
  sub_nonneg.mpr A.leading_fold_budget

theorem signed_R_fold :
    spatialDegree data.R =
      A.exteriorFold LevelOneRootColumn.order (ROrder data)+
      A.originalFold LevelOneRootColumn.order (nodeROrder data)+
      (∑ x∈offRootZeros data,ROrder data x)-
      (∑ i,(exteriorPalette i).order*(count (exteriorPoles data true) A.base.exteriorSmall.tag i:ℤ))-
      (exteriorBigTotals data).pole+
      (∑ i,NodePole.rho (nodePalette.get i).pole*(count (nodePoles data true) A.base.nodeSmall.tag i:ℤ))-
      (∑ k,(nodeBigTotals data k).pole) := by
  have h := rho_totals data A.base.exterior A.base.node A.base.exteriorSmall A.base.nodeSmall
  have root := (root_totals_exact data A.base.exterior A.base.node).2
  have new := A.R_fold_exact
  linarith only [h,root,new]


end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositiveLedger

end Merged_BetaKernelPositiveRootFold
