import ProximityPrize.SubmissionBinaryLower.GradedShearAffineMoments6407
import ProximityPrize.SubmissionBinaryLower.B6410AffineMomentRanges
import ProximityPrize.SubmissionBinaryLower.MixedGradedPricedCapture6407
import ProximityPrize.SubmissionBinaryLower.H16TotalNativeFailure6407
import ProximityPrize.SubmissionBinaryLower.NativeLabelPayments6407

import ProximityPrize.SubmissionBinaryLower.GradedShearNativeFactor6407
import ProximityPrize.SubmissionBinaryLower.TotalDegreeBudgetBridge6407
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430CrossDirectShear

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
set_option maxRecDepth 6000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem sourcePrefix1019 : affineMoments 1048575 1018 8595 1019 = ![519690, 352696280, 0, 369828325452860, 282456383564621825, 0, 0, 0] := 
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem sourcePrefix8595 : affineMoments 1048575 1018 8595 8595 = ![8235846, 37440401988, 0, 39259065412623648, 225902533555347026205, 0, 0, 0] := by
  apply extendPairReceipt 1048575 1018 8595 1019 3788 0 1018 0 1019 0 0 (by decide) _ _ sourcePrefix1019
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix8596 : affineMoments 1048575 1018 8595 8596 = ![8236864, 37449151698, 0, 39268240139269245, 225981390330865932420, 0, 0, 0] := by
  rw [show (8596 : ℕ) = 8595 + 1 by decide, momentsNext, sourcePrefix8595]
  decide +kernel

theorem source_moments : affineMoments 1048575 1018 8595 9614 = ![8755026, 42078842638, 176088550, 44122817965020298, 269387513936420676650, 1681027193224443695, 1603154116440, 89673029190] := by
  apply extendPairReceipt 1048575 1018 8595 8596 509 1 1018 2 1016 2 (-2) (by decide) _ _ sourcePrefix8596
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix1018 : affineMoments 1048575 1017 8591 1018 = ![518671, 351658938, 0, 368740595083881, 281349074049001203, 0, 0, 0] := 
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactorPrefix8592 : affineMoments 1048575 1017 8591 8592 = ![8225216, 37377756284, 0, 39193376702813388, 225444665922844762170, 0, 0, 0] := by
  apply extendPairReceipt 1048575 1017 8591 1018 3787 0 1017 0 1018 0 0 (by decide) _ _ cofactorPrefix1018
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix9608 : affineMoments 1048575 1017 8591 9608 = ![8742360, 41996110776, 175570388, 44036067413638656, 268723473941520917088, 1675252121976277530, 1597646573560, 89321370252] := by
  apply extendPairReceipt 1048575 1017 8591 8592 508 1 1016 2 1016 2 (-2) (by decide) _ _ cofactorPrefix8592
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem cofactor_moments : affineMoments 1048575 1017 8591 9609 = ![8742360, 41996110776, 175570388, 44036067413638656, 268723473941520917088, 1675252121976277530, 1597646573560, 89321370252] := by
  rw [show (9609 : ℕ) = 9608 + 1 by decide, momentsNext, cofactorPrefix9608]
  decide +kernel

def priceWitness (q : ℕ) : CapWitness :=
  ⟨true,399,2174704681,400,400,431529,5034453026,if q = 1 then 3354903916 else 5032355874,0,0⟩

theorem priced (q : ℕ) (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance 3000 12667 13591975667 85860000 q (850041738 * q)
      (4279656311044818220 * q) (priceWitness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem local_3000_1018 : rankKerD 3000 1018 = 7789371969 ∧ localMoment 3000 1018 = 18379214661126 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_3000_1017 : rankKerD 3000 1017 = 7782905316 ∧ localMoment 3000 1017 = 18361036297310 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_2999_1017 : rankKerD 2999 1017 = 7777317969 ∧ localMoment 2999 1017 = 18342726884657 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_3105_1018 : rankKerD 3105 1018 = 8387902419 ∧ localMoment 3105 1018 = 20372393852661 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_3103_1017 : rankKerD 3103 1017 = 8369301517 ∧ localMoment 3103 1017 = 20313043723849 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_3450_1018 : rankKerD 3450 1018 = 10512624594 ∧ localMoment 3450 1018 = 27928649132526 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_3448_1017 : rankKerD 3448 1017 = 10490708932 ∧ localMoment 3448 1017 = 27852678429534 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_3945_1018 : rankKerD 3945 1018 = 13984631319 ∧ localMoment 3945 1018 = 41734678894941 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_3942_1017 : rankKerD 3942 1017 = 13950037545 ∧ localMoment 3942 1017 = 41598627229806 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.B6430CrossDirectShear
