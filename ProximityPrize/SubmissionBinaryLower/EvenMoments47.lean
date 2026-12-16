import ProximityPrize.SubmissionBinaryLower.GroupOfCrossCompanionPayer6432
import ProximityPrize.SubmissionBinaryLower.GroupOfCrossCompanionPayer6432
import ProximityPrize.SubmissionBinaryLower.GroupOfCrossCompanionPayer6432
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNormalized6432
import ProximityPrize.SubmissionBinaryLower.GroupOfExactP0Weight6407

import ProximityPrize.SubmissionBinaryLower.GroupOfZeroMiddleLabels6407
import ProximityPrize.SubmissionBinaryLower.GroupOfCrossCompanionPayer6432
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6447Even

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
set_option maxRecDepth 12272

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem sourcePrefix2733 : affineMoments 1048575 2732 18091 2733 = ![3736011, 6804521368, 0, 7135047591189916, 14621496276245935363, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem sourcePrefix18091 : affineMoments 1048575 2732 18091 18091 = ![45701746, 443730775160, 0, 465284936846431820, 5649581999498191486445, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2732 18091 2733 7679 0 2732 0 2733 0 0 (by decide) _ _ sourcePrefix2733
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix18092 : affineMoments 1048575 2732 18091 18092 = ![45704478, 443780199772, 0, 465336762255229174, 5650519572968744417659, 0, 0, 0] := by
  rw [show (18092 : ℕ) = 18091 + 1 by decide, momentsNext, sourcePrefix18091]
  decide +kernel

theorem source_moments : affineMoments 1048575 2732 18091 20824 = ![49436390, 514694613126, 3400393362, 539695836440843546, 7065125714251285818328, 69376130190591796817, 66162303275944, 4645786964002] := by
  apply extendPairReceipt 1048575 2732 18091 18092 1366 1 2732 2 2730 2 (-2) (by decide) _ _ sourcePrefix18092
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix2732 : affineMoments 1048575 2731 18087 2732 = ![3733278, 6797054812, 0, 7127218350965494, 14600106791952814459, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactorPrefix18088 : affineMoments 1048575 2731 18087 18088 = ![45678192, 443422640934, 0, 464961835053545886, 5644708204457914370149, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2731 18087 2732 7678 0 2731 0 2732 0 0 (by decide) _ _ cofactorPrefix2732
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix20818 : affineMoments 1048575 2731 18087 20818 = ![49407372, 514268981044, 3396661450, 539249529344795416, 7057633693952147794404, 69283962848403175145, 66074405555340, 4638989909190] := by
  apply extendPairReceipt 1048575 2731 18087 18088 1365 1 2730 2 2730 2 (-2) (by decide) _ _ cofactorPrefix18088
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem cofactor_moments : affineMoments 1048575 2731 18087 20819 = ![49407372, 514268981044, 3396661450, 539249529344795416, 7057633693952147794404, 69283962848403175145, 66074405555340, 4638989909190] := by
  rw [show (20819 : ℕ) = 20818 + 1 by decide, momentsNext, cofactorPrefix20818]
  decide +kernel

def priceWitness (q : ℕ) : CapWitness :=
  ⟨true, 796, 19727824978, 100, 151, 430335, 8127198138, 19727942565 * q, 0, 0⟩

theorem priced (q : ℕ) (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance 6136 29019 30824749075 170844034 q (693742682 * q)
      (5639094279219746074 * q) (priceWitness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem local_6136_2732 : rankKerD 6136 2732 = 83387880538 ∧ localMoment 6136 2732 = 423190097333003 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6136_2731 : rankKerD 6136 2731 = 83363256912 ∧ localMoment 6136 2731 = 423032670147711 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6137_2732 : rankKerD 6137 2732 = 83417685965 ∧ localMoment 6137 2732 = 423395894560161 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6135_2731 : rankKerD 6135 2731 = 83333466490 ∧ localMoment 6135 2731 = 422827015278485 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7315_2732 : rankKerD 7315 2732 = 122323544386 ∧ localMoment 7315 2732 = 715383522384965 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7313_2731 : rankKerD 7313 2731 = 122213824745 ∧ localMoment 7313 2731 = 714534671537497 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7864_2732 : rankKerD 7864 2732 = 143046137914 ∧ localMoment 7864 2732 = 888278875258187 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7861_2731 : rankKerD 7861 2731 = 142884366387 ∧ localMoment 7861 2731 = 886938078136761 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.B6447Even
