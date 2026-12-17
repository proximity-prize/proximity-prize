import ProximityPrize.SubmissionBinaryLower.GroupOfCrossCompanionPayer6432
import ProximityPrize.SubmissionBinaryLower.GroupOfCrossCompanionPayer6432
import ProximityPrize.SubmissionBinaryLower.GroupOfCrossCompanionPayer6432
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNormalized6432
import ProximityPrize.SubmissionBinaryLower.GroupOfExactP0Weight6407

import ProximityPrize.SubmissionBinaryLower.GroupOfZeroMiddleLabels6407
import ProximityPrize.SubmissionBinaryLower.GroupOfCrossCompanionPayer6432
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6449Plain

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
set_option maxRecDepth 9838

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem sourcePrefix2301:affineMoments 1048575 2708 14407 2709 = ![3670695,6626828040,0,6948722898628980,14114593387840115625,0,0,0]:=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem sourcePrefix15449:affineMoments 1048575 2708 14407 14407 = ![35354728,277762943362,0,291255232130133994,2825930351683839844159,0,0,0]:=by
  apply extendPairReceipt 1048575 2708 14407 2709 5849 0 2708 0 2709 0 0 (by decide) _ _ sourcePrefix2301
  · intro j hj;constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · intro j hj;constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix15450:affineMoments 1048575 2708 14407 14408 = ![35357436,277801957518,0,291296141395096416,2826519731464153457913,0,0,0]:=by
  rw [show (14408:ℕ)=14407+1 by decide,momentsNext,sourcePrefix15449]
  decide +kernel

theorem source_moments:affineMoments 1048575 2708 14407 17116 = ![39024068,333938704092,3311579350,350159723814435044,3729297340357117713744,54729976977552642235,52194629571520,4484705876070]:=by
  apply extendPairReceipt 1048575 2708 14407 14408 1354 1 2708 2 2706 2 (-2) (by decide) _ _ sourcePrefix15450
  · intro j hj;constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · intro j hj;constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix2300:affineMoments 1048575 2707 14403 2708 = ![3667986,6619492068,0,6941030585457066,14093762603770572513,0,0,0]:=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactorPrefix15446:affineMoments 1048575 2707 14403 14404 = ![35334906,277545829052,0,291027571535193914,2823124873179518257209,0,0,0]:=by
  apply extendPairReceipt 1048575 2707 14403 2708 5848 0 2707 0 2708 0 0 (by decide) _ _ cofactorPrefix2300
  · intro j hj;constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · intro j hj;constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix17744:affineMoments 1048575 2707 14403 17110 = ![38998830,333625239142,3307912718,349831032358154152,3724724889838164397198,54653770425549832075,52121953261356,4478086384002]:=by
  apply extendPairReceipt 1048575 2707 14403 14404 1353 1 2706 2 2706 2 (-2) (by decide) _ _ cofactorPrefix15446
  · intro j hj;constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · intro j hj;constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem cofactor_moments:affineMoments 1048575 2707 14403 17111 = ![38998830,333625239142,3307912718,349831032358154152,3724724889838164397198,54653770425549832075,52121953261356,4478086384002]:=by
  rw [show (17111:ℕ)=17110+1 by decide,momentsNext,cofactorPrefix17744]
  decide +kernel

def priceWitness (q:ℕ):CapWitness:=
  ⟨true,817,6903256232,251,166,430080,8346397103,6903359510*q,0,0⟩

theorem priced (q:ℕ) (hq:q=1∨q=2):
    Binary6407NativeCaps.allowance 4919 25239 27073760804 175325856 q (675670267*q)
      (5639884086714206877*q) (priceWitness q)=true:=by
  rcases hq with rfl | rfl <;> decide +kernel

theorem local_5242_2300:rankKerD 4919 2708=50816631480∧localMoment 4919 2708=217172730546095:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5242_2299:rankKerD 4919 2707=50802085374∧localMoment 4919 2707=217090062558927:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5243_2300:rankKerD 4920 2708=50839615134∧localMoment 4920 2708=217303833631241:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5241_2299:rankKerD 4918 2707=50779114267∧localMoment 4918 2707=216959061152219:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6211_2300:rankKerD 6028 2708=79633632728∧localMoment 6028 2708=397771000133045:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6209_2299:rankKerD 6026 2707=79552001193∧localMoment 6026 2707=397228248164223:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6418_2300:rankKerD 6126 2708=82500508215∧localMoment 6126 2708=417376627976987:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6415_2299:rankKerD 6123 2707=82387393352∧localMoment 6123 2707=416610688631359:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem local_5504_2300:rankKerD 4920 2708=50839615134∧localMoment 4920 2708=217303833631241:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5502_2299:rankKerD 4918 2707=50779114267∧localMoment 4918 2707=216959061152219:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.B6449Plain
