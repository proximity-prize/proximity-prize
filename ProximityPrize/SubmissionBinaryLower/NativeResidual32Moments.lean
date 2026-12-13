-- Serialize the memory-intensive kernel checks after CrossCompanionPayer6432.
import ProximityPrize.SubmissionBinaryLower.CrossCompanionPayer6432
import ProximityPrize.SubmissionBinaryLower.GradedShearAffineMoments6407
import ProximityPrize.SubmissionBinaryLower.B6410AffineMomentRanges
import ProximityPrize.SubmissionBinaryLower.MixedGradedPricedCapture6407
import ProximityPrize.SubmissionBinaryLower.H16TotalNativeFailure6407
import ProximityPrize.SubmissionBinaryLower.NativeLabelPayments6407
import ProximityPrize.SubmissionBinaryLower.GradedShearNativeFactor6407
import ProximityPrize.SubmissionBinaryLower.TotalDegreeBudgetBridge6407
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6438Residual32Shear

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem B6402ExceptionalSupport B6402LocalMoments
open B6407NativeLabelAssembly B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407MixedGradedShear B6407Table4Common B6407IntFarkas
open B6407TotalDegree (seeds_exact feeRows diagonalTop)
open B6407HomogeneousShear (cut)
open B6407MixedTotal (regular three)
open B6407LabelFibre (exceptional)
open B6407GateOrdinary (count same_counts)
open B6407HybridP64 (A linePow)
open B6401FactorBound (G_val)
open B6407H16Total (exceptionalCount nativeExceptional)
open P64LineOrder (evalXAt lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 14000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem sourcePrefix2369 : affineMoments 1048575 2368 18850 2369 = ![2807265, 4431735680, 0, 4647005024788160, 8254242675279969200, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem sourcePrefix18851 : affineMoments 1048575 2368 18850 18851 = ![41844882, 418601337362, 0, 438934848897710126, 5542493201874175179308, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2368 18850 2369 8241 0 2368 0 2369 0 0 (by decide) _ _ sourcePrefix2369
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem source_moments : affineMoments 1048575 2368 18850 21219 = ![44648594, 473665774546, 2214465984, 496674036691795854, 6677397091999784787516, 46520200207093635408, 44365166191936, 2622482393536] := by
  apply extendPairReceipt 1048575 2368 18850 18851 1184 1 2367 2 2367 2 (-2) (by decide) _ _ sourcePrefix18851
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix2368 : affineMoments 1048575 2367 18846 2368 = ![2804896, 4426125888, 0, 4641122739946656, 8240313424775287728, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactorPrefix18846 : affineMoments 1048575 2367 18846 18846 = ![41816561, 418203354830, 0, 438517534417249635, 5535747085696510343610, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2367 18846 2368 8239 0 2367 0 2368 0 0 (by decide) _ _ cofactorPrefix2368
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix18847 : affineMoments 1048575 2367 18846 18847 = ![41818928, 418247963312, 0, 438564309753462624, 5536628613682780334304, 0, 0, 0] := by
  rw [show (18847 : ℕ) = 18846 + 1 by decide, momentsNext, cofactorPrefix18846]
  decide +kernel

private theorem cofactorPrefix21213 : affineMoments 1048575 2367 18846 21213 = ![44620272, 473253752241, 2211659905, 496242000459167967, 6670073185625007099798, 46450812902503871316, 44298993232221, 2618050662591] := by
  apply extendPairReceipt 1048575 2367 18846 18847 1183 1 2367 2 2365 2 (-2) (by decide) _ _ cofactorPrefix18847
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem cofactor_moments : affineMoments 1048575 2367 18846 21214 = ![44620273, 473253773454, 2211662272, 496242022702587075, 6670073657474656637802, 46450865552676899952, 44299043443392, 2618056265280] := by
  rw [show (21214 : ℕ) = 21213 + 1 by decide, momentsNext, cofactorPrefix21213]
  decide +kernel

def priceWitness (q : ℕ) : CapWitness :=
  ⟨true, 818, 9951742945, 194, 159, 431129, 8337907019, 9951858020 * q, 0, 0⟩

theorem priced (q : ℕ) (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance 6493 28322 30166307698 142373866 q (599097088 * q)
      (4995819731208610088 * q) (priceWitness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem local_6493_2368 : rankKerD 6493 2368 = 83869959443 ∧ localMoment 6493 2368 = 433560644111560 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6493_2367 : rankKerD 6493 2367 = 83840366797 ∧ localMoment 6493 2367 = 433375926009944 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6494_2368 : rankKerD 6494 2368 = 83897916625 ∧ localMoment 6494 2368 = 433760385088910 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6492_2367 : rankKerD 6492 2367 = 83812424970 ∧ localMoment 6492 2367 = 433176330854756 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7508_2368 : rankKerD 7508 2368 = 114684183058 ∧ localMoment 7508 2368 = 669604623603860 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7506_2367 : rankKerD 7506 2367 = 114577290933 ∧ localMoment 7506 2367 = 668786556690078 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8239_2368 : rankKerD 8239 2368 = 139899473960 ∧ localMoment 8239 2368 = 884423489056240 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8236_2367 : rankKerD 8236 2367 = 139739678818 ∧ localMoment 8236 2367 = 883084502256468 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.B6438Residual32Shear
