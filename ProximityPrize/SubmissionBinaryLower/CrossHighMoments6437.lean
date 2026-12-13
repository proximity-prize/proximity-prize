import ProximityPrize.SubmissionBinaryLower.GradedShearAffineMoments6407
import ProximityPrize.SubmissionBinaryLower.B6410AffineMomentRanges
import ProximityPrize.SubmissionBinaryLower.MixedGradedPricedCapture6407
import ProximityPrize.SubmissionBinaryLower.H16TotalNativeFailure6407
import ProximityPrize.SubmissionBinaryLower.NativeLabelPayments6407

import ProximityPrize.SubmissionBinaryLower.GradedShearNativeFactor6407
import ProximityPrize.SubmissionBinaryLower.TotalDegreeBudgetBridge6407
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6437CrossHighShear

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
set_option maxRecDepth 13628

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem sourcePrefix2269 : affineMoments 1048575 2268 20015 2269 = ![2575315, 3893876280, 0, 4083019373362860, 6946236708933565575, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem sourcePrefix20015 : affineMoments 1048575 2268 20015 20015 = ![42832116, 452415029058, 0, 474391041506403858, 6354675735177334394385, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2268 20015 2269 8873 0 2268 0 2269 0 0 (by decide) _ _ sourcePrefix2269
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix20016 : affineMoments 1048575 2268 20015 20016 = ![42834384, 452460423078, 0, 474438640538354580, 6355628429801828095215, 0, 0, 0] := by
  rw [show (20016 : ℕ) = 20015 + 1 by decide, momentsNext, sourcePrefix20015]
  decide +kernel

theorem source_moments : affineMoments 1048575 2268 20015 22284 = ![45406296, 505882892808, 1945651050, 530456102846758008, 7519965810339315214080, 43147872434792507445, 41149060147440, 2206854381690] := by
  apply extendPairReceipt 1048575 2268 20015 20016 1134 1 2268 2 2266 2 (-2) (by decide) _ _ sourcePrefix20016
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix2268 : affineMoments 1048575 2267 20011 2268 = ![2573046, 3888730188, 0, 4077623312517006, 6933998442935168703, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactorPrefix20012 : affineMoments 1048575 2267 20011 20012 = ![42807566, 452081170164, 0, 474040965464579198, 6349020638929273779975, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2267 20011 2268 8872 0 2267 0 2268 0 0 (by decide) _ _ cofactorPrefix2268
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix22278 : affineMoments 1048575 2267 20011 22278 = ![45377210, 505445395386, 1943079138, 529997354043149216, 7511845598428429951578, 43081667653391541405, 41085922282020, 2202965651502] := by
  apply extendPairReceipt 1048575 2267 20011 20012 1133 1 2266 2 2266 2 (-2) (by decide) _ _ cofactorPrefix20012
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem cofactor_moments : affineMoments 1048575 2267 20011 22279 = ![45377210, 505445395386, 1943079138, 529997354043149216, 7511845598428429951578, 43081667653391541405, 41085922282020, 2202965651502] := by
  rw [show (22279 : ℕ) = 22278 + 1 by decide, momentsNext, cofactorPrefix22278]
  decide +kernel

def priceWitness (q : ℕ) : CapWitness :=
  ⟨true, 636, 8927614195, 220, 201, 431167, 7986541475, 8927731263 * q, 0, 0⟩

theorem priced (q : ℕ) (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance 6814 29087 30688733468 136366414 q (625492988 * q)
      (4996109100239172119 * q) (priceWitness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem local_6814_2268 : rankKerD 6814 2268 = 89754894235 ∧ localMoment 6814 2268 = 479588123306265 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6814_2267 : rankKerD 6814 2267 = 89721340199 ∧ localMoment 6814 2267 = 479375247341577 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6815_2268 : rankKerD 6815 2268 = 89783240844 ∧ localMoment 6815 2268 = 479798812408481 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6813_2267 : rankKerD 6813 2267 = 89693009487 ∧ localMoment 6813 2267 = 479164712919429 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7839_2268 : rankKerD 7839 2268 = 121191186060 ∧ localMoment 7839 2268 = 729621576968865 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7837_2267 : rankKerD 7837 2267 = 121078982735 ∧ localMoment 7837 2267 = 728741266379141 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8882_2268 : rankKerD 8882 2268 = 158072511933 ∧ localMoment 8882 2268 = 1060816751067717 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8879_2267 : rankKerD 8879 2267 = 157898073054 ∧ localMoment 8879 2267 = 1059274712952497 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.B6437CrossHighShear
