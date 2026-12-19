import ProximityPrize.SubmissionBinaryLower.GroupOfCrossCompanionPayer6432
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.SplitPayer54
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
set_option maxHeartbeats 2800000
set_option maxRecDepth 17312
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem sourcePrefix2733:affineMoments 1048575 3288 25735 3289 = ![5410405,11859607760,0,12435682277138120,30669501415991888450,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem sourcePrefix18091:affineMoments 1048575 3288 25735 25735 = ![79224076,1083006700088,0,1135613623283746208,19579289234608187002550,0,0,0]:=by
 apply extendPairReceipt 1048575 3288 25735 3289 11223 0 3288 0 3289 0 0 (by decide) _ _ sourcePrefix2733
 ·intro j hj;constructor<;>simp only [diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only [diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem sourcePrefix18092:affineMoments 1048575 3288 25735 25736 = ![79227364,1083091316768,0,1135702350213573380,19581572622147289273970,0,0,0]:=by
 rw [show (25736:ℕ)=25735+1 by decide,momentsNext,sourcePrefix18091]
 decide +kernel
theorem source_moments:affineMoments 1048575 3288 25735 29024 = ![84632836,1228128238188,5927099500,1287784428242754708,23665567152495437208440,170162252267166458390,162279538309280,9745632676780]:=by
 apply extendPairReceipt 1048575 3288 25735 25736 1644 1 3288 2 3286 2 (-2) (by decide) _ _ sourcePrefix18092
 ·intro j hj;constructor<;>simp only [diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only [diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix2732:affineMoments 1048575 3287 25731 3288 = ![5407116,11848793528,0,12424342749225836,30632217048216298658,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofactorPrefix18088:affineMoments 1048575 3287 25731 25732 = ![79191766,1082427178314,0,1135005951329576868,19566496621756984649880,0,0,0]:=by
 apply extendPairReceipt 1048575 3287 25731 3288 11222 0 3287 0 3288 0 0 (by decide) _ _ cofactorPrefix2732
 ·intro j hj;constructor<;>simp only [diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only [diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix20818:affineMoments 1048575 3287 25731 29018 = ![84593950,1227352468846,5921694028,1286970976011182896,23646687795332871276938,169979123493481920590,162104892917720,9733783883252]:=by
 apply extendPairReceipt 1048575 3287 25731 25732 1643 1 3286 2 3286 2 (-2) (by decide) _ _ cofactorPrefix18088
 ·intro j hj;constructor<;>simp only [diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only [diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem cofactor_moments:affineMoments 1048575 3287 25731 29019 = ![84593950,1227352468846,5921694028,1286970976011182896,23646687795332871276938,169979123493481920590,162104892917720,9733783883252]:=by
 rw [show (29019:ℕ)=29018+1 by decide,momentsNext,cofactorPrefix20818]
 decide +kernel
def witness27200 (q:ℕ):CapWitness:=
 ⟨true,420,(if q=1 then 3521098504 else 2641710358),(if q=1 then 745 else 993),(if q=1 then 355 else 386),(if q=1 then 429651 else 429620),4290591279,(if q=1 then 3525076176 else 5287995802),0,0⟩
theorem priced27200 (q:ℕ) (hq:q=1∨q=2):
  Binary6407NativeCaps.allowance 8656 38887 40987871808 89844358 q (1315538778*q)
   (5644999994757819252*q) (witness27200 q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
def witness31000 (q:ℕ):CapWitness:=
 ⟨true,478,(if q=1 then 4011037286 else 3008277965),(if q=1 then 654 else 872),(if q=1 then 312 else 339),(if q=1 then 429694 else 429667),4883807713,(if q=1 then 4012561851 else 6019220996),0,0⟩
theorem priced31000 (q:ℕ) (hq:q=1∨q=2):
  Binary6407NativeCaps.allowance 8656 38887 40987871808 102338758 q (1155743369*q)
   (5644999994757819252*q) (witness31000 q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem local_8656_3288:rankKerD 8656 3288=205544121860∧localMoment 8656 3288=1426778567215562:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8656_3287:rankKerD 8656 3287=205492243968∧localMoment 8656 3287=1426340244857858:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8657_3288:rankKerD 8657 3288=205595651833∧localMoment 8657 3288=1427271420065062:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8655_3287:rankKerD 8655 3287=205440734596∧localMoment 8655 3287=1425847655708030:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_10200_3288:rankKerD 10200 3288=292940896264∧localMoment 10200 3288=2331443694163026:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_10198_3287:rankKerD 10198 3287=292741664067∧localMoment 10198 3287=2329362401078484:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_11224_3288:rankKerD 11224 3288=359551068680∧localMoment 11224 3288=3104840955107410:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_11221_3287:rankKerD 11221 3287=359251417773∧localMoment 11221 3287=3101408074913678:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
