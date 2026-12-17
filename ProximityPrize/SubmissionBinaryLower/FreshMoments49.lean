import ProximityPrize.SubmissionBinaryLower.GroupOfCrossCompanionPayer6432
import ProximityPrize.SubmissionBinaryLower.GroupOfCrossCompanionPayer6432
import ProximityPrize.SubmissionBinaryLower.GroupOfCrossCompanionPayer6432
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNormalized6432
import ProximityPrize.SubmissionBinaryLower.GroupOfExactP0Weight6407

import ProximityPrize.SubmissionBinaryLower.GroupOfZeroMiddleLabels6407
import ProximityPrize.SubmissionBinaryLower.GroupOfCrossCompanionPayer6432
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6449Fresh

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
set_option maxRecDepth 11898

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem sourcePrefix2301:affineMoments 1048575 1924 17091 1925 = ![1853775,2377775400,0,2493274651167300,3598418640297205725,0,0,0]:=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem sourcePrefix15449:affineMoments 1048575 1924 17091 17091 = ![31040742,279872867944,0,293467663244924692,3356647266057055999819,0,0,0]:=by
  apply extendPairReceipt 1048575 1924 17091 1925 7583 0 1924 0 1925 0 0 (by decide) _ _ sourcePrefix2301
  · intro j hj;constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · intro j hj;constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix15450:affineMoments 1048575 1924 17091 17092 = ![31042666,279905751028,0,293502143622880066,3357236570196691296853,0,0,0]:=by
  rw [show (17092:ℕ)=17091+1 by decide,momentsNext,sourcePrefix15449]
  decide +kernel

theorem source_moments:affineMoments 1048575 1924 17091 19016 = ![32893554,312727239130,1187961294,327917933135362054,3967925155788861377680,22488327034340423919,21446561999304,1143115523550]:=by
  apply extendPairReceipt 1048575 1924 17091 17092 962 1 1924 2 1922 2 (-2) (by decide) _ _ sourcePrefix15450
  · intro j hj;constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · intro j hj;constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix2300:affineMoments 1048575 1923 17087 1924 = ![1851850,2374071700,0,2489391045791650,3590946583554455125,0,0,0]:=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactorPrefix15446:affineMoments 1048575 1923 17087 17088 = ![31019804,279630062238,0,293213063286477322,3353137924931773509703,0,0,0]:=by
  apply extendPairReceipt 1048575 1923 17087 1924 7582 0 1923 0 1924 0 0 (by decide) _ _ cofactorPrefix2300
  · intro j hj;constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · intro j hj;constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix17744:affineMoments 1048575 1923 17087 19010 = ![32868768,312409420512,1186110406,327584676518265024,3962893372840749168864,22447692617419195087,21407809959172,1140741451850]:=by
  apply extendPairReceipt 1048575 1923 17087 17088 961 1 1922 2 1922 2 (-2) (by decide) _ _ cofactorPrefix15446
  · intro j hj;constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · intro j hj;constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem cofactor_moments:affineMoments 1048575 1923 17087 19011 = ![32868768,312409420512,1186110406,327584676518265024,3962893372840749168864,22447692617419195087,21407809959172,1140741451850]:=by
  rw [show (19011:ℕ)=19010+1 by decide,momentsNext,cofactorPrefix17744]
  decide +kernel

def priceWitness (q:ℕ):CapWitness:=
  ⟨true,1531,17212752528,100,85,430241,15642113872,17212855124*q,0,0⟩

theorem priced (q:ℕ) (hq:q=1∨q=2):
    Binary6407NativeCaps.allowance 5949 24787 26894908141 328926624 q (360452462*q)
      (5639098762556984586*q) (priceWitness q)=true:=by
  rcases hq with rfl | rfl <;> decide +kernel

theorem local_5242_2300:rankKerD 5949 1924=58291040675∧localMoment 5949 1924=270702513051775:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5242_2299:rankKerD 5949 1923=58265240075∧localMoment 5949 1923=270560957300375:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5243_2300:rankKerD 5950 1924=58312090375∧localMoment 5950 1924=270838756224575:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5241_2299:rankKerD 5948 1923=58244204198∧localMoment 5948 1923=270424830694205:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6211_2300:rankKerD 6663 1924=74300254784∧localMoment 6663 1924=380103949678747:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6209_2299:rankKerD 6661 1923=74219260815∧localMoment 6661 1923=379564065874967:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6418_2300:rankKerD 8358 1924=120163546139∧localMoment 8358 1924=749675419172407:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6415_2299:rankKerD 8355 1923=120017014124∧localMoment 8355 1923=748479053175211:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem local_5504_2300:rankKerD 6485 1924=70125549495∧localMoment 6485 1924=350492567735295:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5502_2299:rankKerD 6483 1923=70047923108∧localMoment 6483 1923=349986074502955:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.B6449Fresh
