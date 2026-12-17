import ProximityPrize.SubmissionBinaryLower.GroupOfCrossCompanionPayer6432
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNormalized6432
import ProximityPrize.SubmissionBinaryLower.GroupOfExactP0Weight6407
import ProximityPrize.SubmissionBinaryLower.GroupOfZeroMiddleLabels6407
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
private theorem sourcePrefix2301:affineMoments 1048575 2300 15433 2301 = ![2648451,4060958200,0,4258217214085900,7346489248601698975,0,0,0]:=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem sourcePrefix15449:affineMoments 1048575 2300 15433 15433 = ![32858617,271919398322,0,285127846330872050,2952909429759415358375,0,0,0]:=by
  apply extendPairReceipt 1048575 2300 15433 2301 6566 0 2300 0 2301 0 0 (by decide) _ _ sourcePrefix2301
  · intro j hj;constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · intro j hj;constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · decide +kernel
private theorem sourcePrefix15450:affineMoments 1048575 2300 15433 15434 = ![32860917,271954894222,0,285165066441570700,2953483847727827623825,0,0,0]:=by
  rw [show (15434:ℕ)=15433+1 by decide,momentsNext,sourcePrefix15449]
  decide +kernel
theorem source_moments:affineMoments 1048575 2300 15433 17734 = ![35505917,314804334672,2029155450,330095914405762400,3682186160995429405150,35284536636231275225,33649991785300,2334035725450]:=by
  apply extendPairReceipt 1048575 2300 15433 15434 1150 1 2300 2 2298 2 (-2) (by decide) _ _ sourcePrefix15450
  · intro j hj;constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · intro j hj;constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · decide +kernel
private theorem cofactorPrefix2300:affineMoments 1048575 2299 15429 2300 = ![2646150,4055665900,0,4252667843259550,7333725695701093975,0,0,0]:=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofactorPrefix15446:affineMoments 1048575 2299 15429 15430 = ![32838585,271696509240,0,284894130449842485,2949906587610697208065,0,0,0]:=by
  apply extendPairReceipt 1048575 2299 15429 2300 6565 0 2299 0 2300 0 0 (by decide) _ _ cofactorPrefix2300
  · intro j hj;constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · intro j hj;constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · decide +kernel
private theorem cofactorPrefix17744:affineMoments 1048575 2299 15429 17728 = ![35481285,314497237990,2026510450,329773900548495535,3677585541512133166740,35228981049318050225,33597009792600,2329980059550]:=by
  apply extendPairReceipt 1048575 2299 15429 15430 1149 1 2298 2 2298 2 (-2) (by decide) _ _ cofactorPrefix15446
  · intro j hj;constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · intro j hj;constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · decide +kernel
theorem cofactor_moments:affineMoments 1048575 2299 15429 17729 = ![35481285,314497237990,2026510450,329773900548495535,3677585541512133166740,35228981049318050225,33597009792600,2329980059550]:=by
  rw [show (17729:ℕ)=17728+1 by decide,momentsNext,cofactorPrefix17744]
  decide +kernel
def priceWitness (q:ℕ):CapWitness:=
  ⟨true,1166,16806072812,100,108,430138,11913932422,16806172984*q,0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
    Binary6407NativeCaps.allowance 5242 24639 26259568183 250507956 q (473255333*q)
      (5639098762556984586*q) (priceWitness q)=true:=by
  rcases hq with rfl | rfl <;> decide +kernel
theorem local_5242_2300:rankKerD 5242 2300=51383210353∧localMoment 5242 2300=222092237134357:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5242_2299:rankKerD 5242 2299=51365139297∧localMoment 5242 2299=221994171470493:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5243_2300:rankKerD 5243 2300=51404687246∧localMoment 5243 2300=222218692771913:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5241_2299:rankKerD 5241 2299=51343675189∧localMoment 5241 2299=221867819018765:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6211_2300:rankKerD 6211 2300=74352170266∧localMoment 6211 2300=368646065626665:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6209_2299:rankKerD 6209 2299=74273392505∧localMoment 6209 2299=368129575762285:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6418_2300:rankKerD 6418 2300=79818867421∧localMoment 6418 2300=406625252702013:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6415_2299:rankKerD 6415 2299=79709184030∧localMoment 6415 2299=405878920638105:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5504_2300:rankKerD 5504 2300=57167469110∧localMoment 5504 2300=256900463650895:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5502_2299:rankKerD 5502 2299=57101851447∧localMoment 5502 2299=256508718559073:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.B6447Tail
