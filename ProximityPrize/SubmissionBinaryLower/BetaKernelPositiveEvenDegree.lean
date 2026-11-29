import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveRootFold
import ProximityPrize.SubmissionBinaryLower.NativePlaceOddDegree6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositiveLedger

open Polynomial B6407NativePlace B6407Table4Common
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => algebraMap Fld L

set_option maxRecDepth 6600
set_option maxHeartbeats 3400000

variable {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
variable {data : NativeFlatBetaData S p q r} (A : PositiveLedger data)

def evenOrder (a : ℤ) : ℤ := a-a%2

private theorem even_mono {a b : ℤ} (h : a≤b) : evenOrder a≤evenOrder b := by
  unfold evenOrder
  omega

private theorem one_below_even (a : ℤ) : a-1≤evenOrder a := by
  unfold evenOrder
  omega

noncomputable def evenPoleCost : ℤ :=
  (∑ i,evenOrder (exteriorPalette i).leading*(count (exteriorPoles data true) A.base.exteriorSmall.tag i:ℤ))+
  ((exteriorBigTotals data).leading-(exteriorBigTotals data).count)+
  (∑ i,evenOrder (nodePalette.get i).leading*(count (nodePoles data true) A.base.nodeSmall.tag i:ℤ))+
  (∑ k,((nodeBigTotals data k).leading-(nodeBigTotals data k).count))

theorem even_pole_bound :
    A.evenPoleCost≤∑ x∈offRootPoles data,evenOrder (leadingOrder D x) := by
  have ext : (∑ i,evenOrder (exteriorPalette i).leading*(count (exteriorPoles data true) A.base.exteriorSmall.tag i:ℤ))≤
      ∑ x∈exteriorPoles data true,evenOrder (leadingOrder D x) := by
    rw [sum_by_palette]
    exact Finset.sum_le_sum fun x hx => even_mono (A.base.exteriorSmall.fits x hx).2.2.1
  have orig : (∑ i,evenOrder (nodePalette.get i).leading*(count (nodePoles data true) A.base.nodeSmall.tag i:ℤ))≤
      ∑ i∈nodePoles data true,evenOrder (nodeLeading D i) := by
    rw [sum_by_palette]
    exact Finset.sum_le_sum fun i hi => even_mono (A.base.nodeSmall.fits i hi).2.2.1
  have eb : (exteriorBigTotals data).leading-(exteriorBigTotals data).count≤
      ∑ x∈exteriorPoles data false,evenOrder (leadingOrder D x) := by
    have h := Finset.sum_le_sum (s:=exteriorPoles data false) fun x _ => one_below_even (leadingOrder D x)
    simpa only [exteriorBigTotals,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one] using h
  have nb : (∑ k,((nodeBigTotals data k).leading-(nodeBigTotals data k).count))≤
      ∑ i∈nodePoles data false,evenOrder (nodeLeading D i) := by
    have h := Finset.sum_le_sum (s:=nodePoles data false) fun i _ => one_below_even (nodeLeading D i)
    rw [←sum_big_node data (fun i => nodeLeading D i-1)] at h
    simpa only [nodeBigTotals,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one] using h
  rw [sum_off_root_poles]
  simp only [node_leading_mapped]
  unfold evenPoleCost
  linarith only [ext,orig,eb,nb]

/-- The bounded palette supplies the even part of the leading order at
each represented root, and an aggregate can spend all but one per site. -/
theorem even_total_degree_budget :
    (J0Ledger.taxDegree D:ℤ)+
    A.exteriorFold (fun c => evenOrder c.leading) (fun x => leadingOrder D x-1)+
    A.originalFold (fun c => evenOrder c.leading) (fun i => nodeLeading D i-1)+A.evenPoleCost≤
      (D.gj 2).natDegree := by
  have e := A.exterior_fold_le (fun c => evenOrder c.leading) (fun x => leadingOrder D x-1)
    (fun x => evenOrder (leadingOrder D x))
    (fun x hx => even_mono (A.boundedExterior.fits x hx).2.1)
    (fun _ x _ => one_below_even (leadingOrder D x))
  have n := A.original_fold_le (fun c => evenOrder c.leading) (fun i => nodeLeading D i-1)
    (fun i => evenOrder (nodeLeading D i))
    (fun k i hi => even_mono ((A.boundedNode (nodeKindOfIndex k)).fits i hi).2.1)
    (fun _ i _ => one_below_even (nodeLeading D i))
  have p := A.even_pole_bound
  let all := betaRoots data∪offRootPoles data
  have d : Disjoint (betaRoots data) (offRootPoles data) := by
    apply Finset.disjoint_left.mpr
    intro x hx ho
    exact (Finset.mem_sdiff.mp ho).2 hx
  have h := reduced_leading_degree_even_budgets jK (D.gj 2) D.g2_ne_zero
    all ∅ (Finset.disjoint_empty_right all) (fun x => ((D.gj 2).map jK).rootMultiplicity x)
    (fun _ _ => le_rfl) 0 (by simp)
  have w (x : L) :
      ((((D.gj 2).map jK).rootMultiplicity x:ℤ)-
        (((D.gj 2).map jK).rootMultiplicity x%2:ℕ))=evenOrder (leadingOrder D x) := by
    unfold evenOrder leadingOrder
    push_cast <;> rfl
  rw [Finset.sum_congr rfl (fun x _ => w x)] at h
  simp only [Finset.card_empty,Nat.cast_zero,sub_zero,add_zero] at h
  change (J0Ledger.taxDegree D:ℤ)+(∑ x∈all,evenOrder (leadingOrder D x))≤(D.gj 2).natDegree at h
  rw [show all=betaRoots data∪offRootPoles data by rfl,Finset.sum_union d,sum_beta_roots_split] at h
  simp only [node_leading_mapped] at h
  linarith only [e,n,p,h]


end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositiveLedger
