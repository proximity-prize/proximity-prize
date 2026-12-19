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
set_option maxHeartbeats 2800000
set_option maxRecDepth 10484
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem sourcePrefix2301:affineMoments 1048575 2300 15451 2301 = ![2648451,4060958200,0,4258217214085900,7346489248601698975,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem sourcePrefix15449:affineMoments 1048575 2300 15451 15451 = ![32900026,272558815400,0,285798323045825900,2963262597194970860225,0,0,0]:=by
 apply extendPairReceipt 1048575 2300 15451 2301 6575 0 2300 0 2301 0 0 (by decide) _ _ sourcePrefix2301
 ·intro j hj;constructor<;>simp only [diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only [diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem sourcePrefix15450:affineMoments 1048575 2300 15451 15452 = ![32902326,272594352700,0,285835586567529550,2963838355868813956375,0,0,0]:=by
 rw [show (15452:ℕ)=15451+1 by decide,momentsNext,sourcePrefix15449]
 decide +kernel
theorem source_moments:affineMoments 1048575 2300 15451 17752 = ![35547326,315491403150,2029155450,330816357187471250,3694159078343932145800,35322835626398982725,33686516583400,2334035725450]:=by
 apply extendPairReceipt 1048575 2300 15451 15452 1150 1 2300 2 2298 2 (-2) (by decide) _ _ sourcePrefix15450
 ·intro j hj;constructor<;>simp only [diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only [diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix2300:affineMoments 1048575 2299 15447 2300 = ![2646150,4055665900,0,4252667843259550,7333725695701093975,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofactorPrefix15446:affineMoments 1048575 2299 15447 15448 = ![32879976,272335524198,0,285564185511858726,2960251233926708381473,0,0,0]:=by
 apply extendPairReceipt 1048575 2299 15447 2300 6574 0 2299 0 2300 0 0 (by decide) _ _ cofactorPrefix2300
 ·intro j hj;constructor<;>simp only [diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only [diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix17744:affineMoments 1048575 2299 15447 17746 = ![35522676,315183821548,2026510450,330493834855256776,3689546757451008067548,35267230116830007725,33633486980700,2329980059550]:=by
 apply extendPairReceipt 1048575 2299 15447 15448 1149 1 2298 2 2298 2 (-2) (by decide) _ _ cofactorPrefix15446
 ·intro j hj;constructor<;>simp only [diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only [diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem cofactor_moments:affineMoments 1048575 2299 15447 17747 = ![35522676,315183821548,2026510450,330493834855256776,3689546757451008067548,35267230116830007725,33633486980700,2329980059550]:=by
 rw [show (17747:ℕ)=17746+1 by decide,momentsNext,cofactorPrefix17744]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1553,(if q=1 then 13002082289 else 9751561717),(if q=1 then 129 else 172),(if q=1 then 87 else 93),(if q=1 then 429919 else 429913),15878767480,(if q=1 then 13031436569 else 19547427660),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  Binary6407NativeCaps.allowance 5242 24651 26207409459 333502762 q (355458509*q)
   (5644999988505556718*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem local_5242_2300:rankKerD 5242 2300=51383210353∧localMoment 5242 2300=222092237134357:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5242_2299:rankKerD 5242 2299=51365139297∧localMoment 5242 2299=221994171470493:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5243_2300:rankKerD 5243 2300=51404687246∧localMoment 5243 2300=222218692771913:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5241_2299:rankKerD 5241 2299=51343675189∧localMoment 5241 2299=221867819018765:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6211_2300:rankKerD 6218 2300=74533813721∧localMoment 6218 2300=369889918940613:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6209_2299:rankKerD 6216 2299=74454900664∧localMoment 6216 2299=369372088255115:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6418_2300:rankKerD 6600 2300=84788206250∧localMoment 6600 2300=442105476497575:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6415_2299:rankKerD 6597 2299=84674060947∧localMoment 6597 2299=441311040025133:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5504_2300:rankKerD 5681 2300=61253911121∧localMoment 5681 2300=282373558743445:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5502_2299:rankKerD 5679 2299=61185092590∧localMoment 5679 2299=281952534158105:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
