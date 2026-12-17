import ProximityPrize.SubmissionBinaryLower.GroupOfCrossCompanionPayer6432
import ProximityPrize.SubmissionBinaryLower.GroupOfCrossCompanionPayer6432
import ProximityPrize.SubmissionBinaryLower.GroupOfCrossCompanionPayer6432
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNormalized6432
import ProximityPrize.SubmissionBinaryLower.GroupOfExactP0Weight6407

import ProximityPrize.SubmissionBinaryLower.GroupOfZeroMiddleLabels6407
import ProximityPrize.SubmissionBinaryLower.GroupOfCrossCompanionPayer6432
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6447Tail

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
set_option maxRecDepth 10484

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem sourcePrefix2301:affineMoments 1048575 2300 15441 2301 = ![2648451,4060958200,0,4258217214085900,7346489248601698975,0,0,0]:=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem sourcePrefix15449:affineMoments 1048575 2300 15441 15441 = ![32877021,272203491670,0,285425739492091150,2957507857676261011975,0,0,0]:=by
  apply extendPairReceipt 1048575 2300 15441 2301 6570 0 2300 0 2301 0 0 (by decide) _ _ sourcePrefix2301
  · intro j hj;constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · intro j hj;constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix15450:affineMoments 1048575 2300 15441 15442 = ![32879321,272239005970,0,285462978896569800,2958082871320815846625,0,0,0]:=by
  rw [show (15442:ℕ)=15441+1 by decide,momentsNext,sourcePrefix15449]
  decide +kernel

theorem source_moments:affineMoments 1048575 2300 15441 17742 = ![35524321,315109606420,2029155450,330416014707761500,3687504255691066031550,35301558409639145225,33666225028900,2334035725450]:=by
  apply extendPairReceipt 1048575 2300 15441 15442 1150 1 2300 2 2298 2 (-2) (by decide) _ _ sourcePrefix15450
  · intro j hj;constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · intro j hj;constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix2300:affineMoments 1048575 2299 15437 2300 = ![2646150,4055665900,0,4252667843259550,7333725695701093975,0,0,0]:=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactorPrefix15446:affineMoments 1048575 2299 15437 15438 = ![32856981,271980423908,0,285191836251698981,2954501230237286123933,0,0,0]:=by
  apply extendPairReceipt 1048575 2299 15437 2300 6569 0 2299 0 2300 0 0 (by decide) _ _ cofactorPrefix2300
  · intro j hj;constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · intro j hj;constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix17744:affineMoments 1048575 2299 15437 17736 = ![35499681,314802294258,2026510450,330093774903572031,3682898437841129317008,35245980634878920225,33613221876200,2329980059550]:=by
  apply extendPairReceipt 1048575 2299 15437 15438 1149 1 2298 2 2298 2 (-2) (by decide) _ _ cofactorPrefix15446
  · intro j hj;constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · intro j hj;constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem cofactor_moments:affineMoments 1048575 2299 15437 17737 = ![35499681,314802294258,2026510450,330093774903572031,3682898437841129317008,35245980634878920225,33613221876200,2329980059550]:=by
  rw [show (17737:ℕ)=17736+1 by decide,momentsNext,cofactorPrefix17744]
  decide +kernel

def priceWitness (q:ℕ):CapWitness:=
  ⟨true,1209,10150012320,165,112,430054,12355782919,10150112143*q,0,0⟩

theorem priced (q:ℕ) (hq:q=1∨q=2):
    Binary6407NativeCaps.allowance 5242 24641 26168161020 259551840 q (456821603*q)
      (5644999988505556718*q) (priceWitness q)=true:=by
  rcases hq with rfl | rfl <;> decide +kernel

theorem local_5242_2300:rankKerD 5242 2300=51383210353∧localMoment 5242 2300=222092237134357:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5242_2299:rankKerD 5242 2299=51365139297∧localMoment 5242 2299=221994171470493:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5243_2300:rankKerD 5243 2300=51404687246∧localMoment 5243 2300=222218692771913:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5241_2299:rankKerD 5241 2299=51343675189∧localMoment 5241 2299=221867819018765:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6211_2300:rankKerD 6215 2300=74455938920∧localMoment 6215 2300=369356495824745:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6209_2299:rankKerD 6213 2299=74377083859∧localMoment 6213 2299=368839240036397:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6418_2300:rankKerD 6418 2300=79818867421∧localMoment 6418 2300=406625252702013:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6415_2299:rankKerD 6415 2299=79709184030∧localMoment 6415 2299=405878920638105:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem local_5504_2300:rankKerD 5522 2300=57576455453∧localMoment 5522 2300=259417614960317:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5502_2299:rankKerD 5520 2299=57510515140∧localMoment 5520 2299=259022950494515:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.B6447Tail
