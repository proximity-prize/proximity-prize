import ProximityPrize.SubmissionBinaryLower.GradedShearAffineMoments6407
import ProximityPrize.SubmissionBinaryLower.B6410AffineMomentRanges
import ProximityPrize.SubmissionBinaryLower.MixedGradedPricedCapture6407
import ProximityPrize.SubmissionBinaryLower.H16TotalNativeFailure6407
import ProximityPrize.SubmissionBinaryLower.NativeLabelPayments6407

import ProximityPrize.SubmissionBinaryLower.GradedShearNativeFactor6407
import ProximityPrize.SubmissionBinaryLower.TotalDegreeBudgetBridge6407
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6437CrossSharpShear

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
set_option maxRecDepth 12308

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem sourcePrefix2447 : affineMoments 1048575 2446 18053 2447 = ![2995128, 4884055392, 0, 5121295940638704, 9396297727086862164, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem sourcePrefix18053 : affineMoments 1048575 2446 18053 18053 = ![41175207, 396210779004, 0, 415456668467398056, 5027656634212608069519, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2446 18053 2447 7803 0 2446 0 2447 0 0 (by decide) _ _ sourcePrefix2447
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix18054 : affineMoments 1048575 2446 18053 18054 = ![41177653, 396254936642, 0, 415502971059673671, 5028492534910959747114, 0, 0, 0] := by
  rw [show (18054 : ℕ) = 18053 + 1 by decide, momentsNext, sourcePrefix18053]
  decide +kernel

theorem source_moments : affineMoments 1048575 2446 18053 20500 = ![44169111, 452700258660, 2440530744, 474690119716626768, 6146327581437325633011, 49329451822391625756, 47044280379792, 2985378858360] := by
  apply extendPairReceipt 1048575 2446 18053 18054 1223 1 2446 2 2444 2 (-2) (by decide) _ _ sourcePrefix18054
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix2446 : affineMoments 1048575 2445 18049 2446 = ![2992681, 4878070030, 0, 5115019842672235, 9380946391460878990, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactorPrefix18050 : affineMoments 1048575 2445 18049 18050 = ![41152263, 395918390476, 0, 415150077213785635, 5023098791193939578170, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2445 18049 2446 7802 0 2445 0 2446 0 0 (by decide) _ _ cofactorPrefix2446
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix20494 : affineMoments 1048575 2445 18049 20494 = ![44141275, 452304607350, 2437539286, 474275249700350625, 6139506514366339207375, 49257484962388124695, 46975647361344, 2980500788330] := by
  apply extendPairReceipt 1048575 2445 18049 18050 1222 1 2444 2 2444 2 (-2) (by decide) _ _ cofactorPrefix18050
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem cofactor_moments : affineMoments 1048575 2445 18049 20495 = ![44141275, 452304607350, 2437539286, 474275249700350625, 6139506514366339207375, 49257484962388124695, 46975647361344, 2980500788330] := by
  rw [show (20495 : ℕ) = 20494 + 1 by decide, momentsNext, cofactorPrefix20494]
  decide +kernel

def priceWitness (q : ℕ) : CapWitness :=
  ⟨true, 561, 8584672647, 220, 224, 431144, 7039857727, 8584785218 * q, 0, 0⟩

theorem priced (q : ℕ) (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance 6154 27837 29509846952 120140414 q (709700286 * q)
      (4996723637652864357 * q) (priceWitness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem local_6154_2446 : rankKerD 6154 2446 = 76690285096 ∧ localMoment 6154 2446 = 381633660486449 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6154_2445 : rankKerD 6154 2445 = 76664469675 ∧ localMoment 6154 2445 = 381475834366245 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6155_2446 : rankKerD 6155 2446 = 76717408830 ∧ localMoment 6155 2446 = 381818999897040 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6153_2445 : rankKerD 6153 2445 = 76637360696 ∧ localMoment 6153 2445 = 381290630912268 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7177_2446 : rankKerD 7177 2446 = 106995695407 ∧ localMoment 7177 2446 = 604463800014038 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7175_2445 : rankKerD 7175 2445 = 106894523555 ∧ localMoment 7175 2445 = 603711161613910 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7850_2446 : rankKerD 7850 2446 = 129725140440 ∧ localMoment 7850 2446 = 790488165511665 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7847_2445 : rankKerD 7847 2445 = 129573523283 ∧ localMoment 7847 2445 = 789259368784502 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.B6437CrossSharpShear
