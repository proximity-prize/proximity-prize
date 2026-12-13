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
set_option maxRecDepth 14140

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem sourcePrefix2413 : affineMoments 1048575 2412 20283 2413 = ![2912491, 4683285528, 0, 4910773780879836, 8884817463056843283, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem sourcePrefix20283 : affineMoments 1048575 2412 20283 20283 = ![46023866, 493889617808, 0, 517880251669838196, 7032788303806010767773, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2412 20283 2413 8935 0 2412 0 2413 0 0 (by decide) _ _ sourcePrefix2413
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix20284 : affineMoments 1048575 2412 20283 20284 = ![46026278, 493938540404, 0, 517931550678031230, 7033828801589190076395, 0, 0, 0] := by
  rw [show (20284 : ℕ) = 20283 + 1 by decide, momentsNext, sourcePrefix20283]
  decide +kernel

theorem source_moments : affineMoments 1048575 2412 20283 22696 = ![48935150, 555279378302, 2340187122, 582252015099460002, 8391172424617137869208, 52731643168108010337, 50288865747528, 2822850352002] := by
  apply extendPairReceipt 1048575 2412 20283 20284 1206 1 2412 2 2410 2 (-2) (by decide) _ _ sourcePrefix20284
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix2412 : affineMoments 1048575 2411 20279 2412 = ![2910078, 4677465372, 0, 4904670913712214, 8870097347448539019, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactorPrefix20280 : affineMoments 1048575 2411 20279 20280 = ![45998760, 493540111470, 0, 517513768113286350, 7026756601479697537245, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2411 20279 2412 8934 0 2411 0 2412 0 0 (by decide) _ _ cofactorPrefix2412
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix22690 : affineMoments 1048575 2411 20279 22690 = ![48905220, 554817492060, 2337278250, 581767692793795560, 8382417008724062697900, 52655068648318891065, 50215838518380, 2818172886630] := by
  apply extendPairReceipt 1048575 2411 20279 20280 1205 1 2410 2 2410 2 (-2) (by decide) _ _ cofactorPrefix20280
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem cofactor_moments : affineMoments 1048575 2411 20279 22691 = ![48905220, 554817492060, 2337278250, 581767692793795560, 8382417008724062697900, 52655068648318891065, 50215838518380, 2818172886630] := by
  rw [show (22691 : ℕ) = 22690 + 1 by decide, momentsNext, cofactorPrefix22690]
  decide +kernel

def priceWitness (q : ℕ) : CapWitness :=
  ⟨true, 678, 8766273842, 235, 192, 431256, 8488649002, 8766396632 * q, 0, 0⟩

theorem priced (q : ℕ) (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance 7070 29931 32188632380 144998974 q (588498892 * q)
      (4996166874323653313 * q) (priceWitness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem local_7070_2412 : rankKerD 7070 2412 = 102370108851 ∧ localMoment 7070 2412 = 569803781815525 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7070_2411 : rankKerD 7070 2411 = 102334262055 ∧ localMoment 7070 2411 = 569565833447045 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7071_2412 : rankKerD 7071 2412 = 102401316348 ∧ localMoment 7071 2412 = 570044995980853 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7069_2411 : rankKerD 7069 2411 = 102303071111 ∧ localMoment 7069 2411 = 569324787465289 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8041_2412 : rankKerD 8041 2412 = 134944849813 ∧ localMoment 8041 2412 = 837624937562513 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8039_2411 : rankKerD 8039 2411 = 134824927986 ∧ localMoment 8039 2411 = 836652435383749 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_10114_2412 : rankKerD 10114 2412 = 219712456669 ∧ localMoment 10114 2412 = 1665406275855457 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_10111_2411 : rankKerD 10111 2411 = 219494038862 ∧ localMoment 10111 2411 = 1663234540965541 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.B6430CrossDirectShear
