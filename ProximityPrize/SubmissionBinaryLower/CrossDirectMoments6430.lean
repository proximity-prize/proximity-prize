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
set_option maxRecDepth 14436

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem sourcePrefix2375 : affineMoments 1048575 2374 21173 2375 = ![2821500, 4465494000, 0, 4682403138303000, 8338189388533067250, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem sourcePrefix21173 : affineMoments 1048575 2374 21173 21173 = ![47457351, 529985690448, 0, 555729690157166076, 7874335104245560916373, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2374 21173 2375 9399 0 2374 0 2375 0 0 (by decide) _ _ sourcePrefix2375
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix21174 : affineMoments 1048575 2374 21173 21174 = ![47459725, 530035955150, 0, 555782396464248975, 7875451054885427136900, 0, 0, 0] := by
  rw [show (21174 : ℕ) = 21173 + 1 by decide, momentsNext, sourcePrefix21173]
  decide +kernel

theorem source_moments : affineMoments 1048575 2374 21173 23548 = ![50277663, 591931493268, 2231336844, 620684505886473888, 9301940227608494555343, 52316809926299335494, 49893249313512, 2649154315500] := by
  apply extendPairReceipt 1048575 2374 21173 21174 1187 1 2374 2 2372 2 (-2) (by decide) _ _ sourcePrefix21174
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix2374 : affineMoments 1048575 2373 21169 2374 = ![2819125, 4459855750, 0, 4676491013128375, 8324154003368507500, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactorPrefix21170 : affineMoments 1048575 2373 21169 21170 = ![47431431, 529613620528, 0, 555339546993869383, 7867675885045704825520, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2373 21169 2374 9398 0 2373 0 2374 0 0 (by decide) _ _ cofactorPrefix2374
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix23542 : affineMoments 1048575 2373 21169 23542 = ![50246995, 591444813750, 2228518906, 620174185972405785, 9292400581555388254195, 52240223973046334737, 49820211180864, 2644694459750] := by
  apply extendPairReceipt 1048575 2373 21169 21170 1186 1 2372 2 2372 2 (-2) (by decide) _ _ cofactorPrefix21170
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem cofactor_moments : affineMoments 1048575 2373 21169 23543 = ![50246995, 591444813750, 2228518906, 620174185972405785, 9292400581555388254195, 52240223973046334737, 49820211180864, 2644694459750] := by
  rw [show (23543 : ℕ) = 23542 + 1 by decide, momentsNext, cofactorPrefix23542]
  decide +kernel

def priceWitness (q : ℕ) : CapWitness :=
  ⟨true, 668, 9964053111, 208, 191, 431097, 8359541228, 9964176643 * q, 0, 0⟩

theorem priced (q : ℕ) (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance 7218 30669 32383301594 142733866 q (597097334 * q)
      (4992113829137559788 * q) (priceWitness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem local_7218_2374 : rankKerD 7218 2374 = 105608942504 ∧ localMoment 7218 2374 = 596636742827287 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7218_2373 : rankKerD 7218 2373 = 105571154543 ∧ localMoment 7218 2373 = 596383795675955 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7219_2374 : rankKerD 7219 2374 = 105640406410 ∧ localMoment 7219 2374 = 596884200564170 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7217_2373 : rankKerD 7217 2373 = 105539707448 ∧ localMoment 7217 2373 = 596136510682622 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8381_2374 : rankKerD 8381 2374 = 145410378729 ∧ localMoment 8381 2374 = 933244083699180 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8379_2373 : rankKerD 8379 2373 = 145283277965 ∧ localMoment 8379 2373 = 932182659829820 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_9412_2374 : rankKerD 9412 2374 = 186065521297 ∧ localMoment 9412 2374 = 1321205228597003 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_9409_2373 : rankKerD 9409 2373 = 185870881680 ∧ localMoment 9409 2373 = 1319385977173390 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.B6430CrossDirectShear


namespace ProximityPrize.SubmissionBinaryLower.B6437ExtraCrossShear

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
set_option maxRecDepth 14968

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem sourcePrefix2467 : affineMoments 1048575 2466 21445 2467 = ![3044278, 5004793032, 0, 5247898351132884, 9707299975008052179, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem sourcePrefix21445 : affineMoments 1048575 2466 21445 21445 = ![49853515, 564632630730, 0, 592059600561223950, 8498497312375809077730, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2466 21445 2467 9489 0 2466 0 2467 0 0 (by decide) _ _ sourcePrefix2467
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix21446 : affineMoments 1048575 2466 21445 21446 = ![49855981, 564685514100, 0, 592115052737882355, 8499686484304248572955, 0, 0, 0] := by
  rw [show (21446 : ℕ) = 21445 + 1 by decide, momentsNext, sourcePrefix21445]
  decide +kernel

theorem source_moments : affineMoments 1048575 2466 21445 23912 = ![52896559, 632391584304, 2500874994, 663109940303331012, 10081642265328322112601, 59470417183027090281, 56715467952300, 3084203705970] := by
  apply extendPairReceipt 1048575 2466 21445 21446 1233 1 2466 2 2464 2 (-2) (by decide) _ _ sourcePrefix21446
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix2466 : affineMoments 1048575 2465 21441 2466 = ![3041811, 4998709410, 0, 5241519220236045, 9691569038216447205, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactorPrefix21442 : affineMoments 1048575 2465 21441 21442 = ![49827139, 564247132402, 0, 591655376707849645, 8491489542017536792645, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2465 21441 2466 9488 0 2465 0 2466 0 0 (by decide) _ _ cofactorPrefix2466
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix23906 : affineMoments 1048575 2465 21441 23906 = ![52865251, 631885126210, 2497834416, 662578881072442525, 10071546725563118422765, 59386326464345690040, 56635272710016, 3079204996560] := by
  apply extendPairReceipt 1048575 2465 21441 21442 1232 1 2464 2 2464 2 (-2) (by decide) _ _ cofactorPrefix21442
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem cofactor_moments : affineMoments 1048575 2465 21441 23907 = ![52865251, 631885126210, 2497834416, 662578881072442525, 10071546725563118422765, 59386326464345690040, 56635272710016, 3079204996560] := by
  rw [show (23907 : ℕ) = 23906 + 1 by decide, momentsNext, cofactorPrefix23906]
  decide +kernel

def priceWitness (q : ℕ) : CapWitness :=
  ⟨true, 1020, 10002186012, 215, 135, 431153, 12780113879, 10002314190 * q, 0, 0⟩

theorem priced (q : ℕ) (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance 7484 31309 33601172497 218487840 q (391101106 * q)
      (4999095222391126486 * q) (priceWitness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem local_7484_2466 : rankKerD 7484 2466 = 117902196891 ∧ localMoment 7484 2466 = 690835244730424 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7484_2465 : rankKerD 7484 2465 = 117861595350 ∧ localMoment 7484 2465 = 690553276127240 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7485_2466 : rankKerD 7485 2466 = 117936078585 ∧ localMoment 7485 2466 = 691111583283655 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7483_2465 : rankKerD 7483 2465 = 117827731091 ∧ localMoment 7483 2465 = 690277123419163 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8513_2466 : rankKerD 8513 2466 = 155375553315 ∧ localMoment 8513 2466 = 1016032101887547 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8511_2465 : rankKerD 8511 2465 = 155243155761 ∧ localMoment 8511 2465 = 1014903737696855 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_9799_2466 : rankKerD 9799 2466 = 209551137016 ∧ localMoment 9799 2466 = 1548729054779869 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_9796_2465 : rankKerD 9796 2465 = 209340408026 ∧ localMoment 9796 2465 = 1546679260954120 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem local_7724_2466 : rankKerD 7724 2466 = 126175281891 ∧ localMoment 7724 2466 = 759296877665144 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7722_2465 : rankKerD 7722 2465 = 126061531563 ∧ localMoment 7722 2465 = 758398929778512 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.B6437ExtraCrossShear
