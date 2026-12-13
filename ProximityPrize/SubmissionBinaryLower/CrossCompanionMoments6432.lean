import ProximityPrize.SubmissionBinaryLower.GradedShearAffineMoments6407
import ProximityPrize.SubmissionBinaryLower.B6410AffineMomentRanges
import ProximityPrize.SubmissionBinaryLower.MixedGradedPricedCapture6407
import ProximityPrize.SubmissionBinaryLower.H16TotalNativeFailure6407
import ProximityPrize.SubmissionBinaryLower.NativeLabelPayments6407

import ProximityPrize.SubmissionBinaryLower.GradedShearNativeFactor6407
import ProximityPrize.SubmissionBinaryLower.TotalDegreeBudgetBridge6407
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6432CrossCompanionShear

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
set_option maxRecDepth 12776

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem sourcePrefix2369 : affineMoments 1048575 2368 18647 2369 = ![2807265, 4431735680, 0, 4647005024788160, 8254242675279969200, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem sourcePrefix18647 : affineMoments 1048575 2368 18647 18647 = ![41361708, 409542549572, 0, 429436031062768124, 5364402857693359886504, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2368 18647 2369 8139 0 2368 0 2369 0 0 (by decide) _ _ sourcePrefix2369
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix18648 : affineMoments 1048575 2368 18647 18648 = ![41364076, 409586705668, 0, 429482332038328796, 5365266231984639737288, 0, 0, 0] := by
  rw [show (18648 : ℕ) = 18647 + 1 by decide, momentsNext, sourcePrefix18647]
  decide +kernel

theorem source_moments : affineMoments 1048575 2368 18647 21016 = ![44167788, 464081988132, 2214464800, 486624718421890524, 6476849112159536635224, 46048801280621355920, 43915604714240, 2622479588640] := by
  apply extendPairReceipt 1048575 2368 18647 18648 1184 1 2368 2 2366 2 (-2) (by decide) _ _ sourcePrefix18648
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix2368 : affineMoments 1048575 2367 18643 2368 = ![2804896, 4426125888, 0, 4641122739946656, 8240313424775287728, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactorPrefix18644 : affineMoments 1048575 2367 18643 18644 = ![41338326, 409239078822, 0, 429117819268032624, 5359552418982166247754, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2367 18643 2368 8138 0 2367 0 2368 0 0 (by decide) _ _ cofactorPrefix2368
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix21010 : affineMoments 1048575 2367 18643 21010 = ![44139670, 463676196102, 2211661088, 486199215099387792, 6469700944899943352058, 45980063433822707280, 43850051126336, 2618053462752] := by
  apply extendPairReceipt 1048575 2367 18643 18644 1183 1 2366 2 2366 2 (-2) (by decide) _ _ cofactorPrefix18644
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem cofactor_moments : affineMoments 1048575 2367 18643 21011 = ![44139670, 463676196102, 2211661088, 486199215099387792, 6469700944899943352058, 45980063433822707280, 43850051126336, 2618053462752] := by
  rw [show (21011 : ℕ) = 21010 + 1 by decide, momentsNext, cofactorPrefix21010]
  decide +kernel

def priceWitness (q : ℕ) : CapWitness :=
  ⟨true, 663, 19119650898, 100, 179, 430788, 6760854071, 19119764860 * q, 0, 0⟩

theorem priced (q : ℕ) (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance 6388 28119 29874680815 142403788 q (739295088 * q)
      (4999098987018692892 * q) (priceWitness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem local_6388_2368 : rankKerD 6388 2368 = 80960816738 ∧ localMoment 6388 2368 = 412928342971060 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6388_2367 : rankKerD 6388 2367 = 80932328062 ∧ localMoment 6388 2367 = 412752336119404 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6389_2368 : rankKerD 6389 2368 = 80988276535 ∧ localMoment 6389 2368 = 413121676634840 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6387_2367 : rankKerD 6387 2367 = 80904883410 ∧ localMoment 6387 2367 = 412559144578216 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7428_2368 : rankKerD 7428 2368 = 112078311978 ∧ localMoment 7428 2368 = 648469209971460 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7426_2367 : rankKerD 7426 2367 = 111973182973 ∧ localMoment 7426 2367 = 647671380694638 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8185_2368 : rankKerD 8185 2368 = 137950197269 ∧ localMoment 8185 2368 = 867173040116896 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8182_2367 : rankKerD 8182 2367 = 137791928275 ∧ localMoment 8182 2367 = 865853932717626 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.B6432CrossCompanionShear
