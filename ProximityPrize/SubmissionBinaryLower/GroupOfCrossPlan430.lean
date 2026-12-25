import ProximityPrize.SubmissionBinaryLower.GroupOfCrossCompanionPayer6432
set_option linter.all false
set_option Elab.async false
section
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
set_option maxHeartbeats 1950000
set_option maxRecDepth 14000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem sourcePrefix3201:affineMoments 1048575 3200 23637 3201 = ![5124801,10932908800,0,11463969378505600,27516392500758066400,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem sourcePrefix23659:affineMoments 1048575 3200 23637 23637 = ![70530219,888575515342,0,931737960900963250,14763055537831531606300,0,0,0]:=by
 apply extendPairReceipt 1048575 3200 23637 3201 10218 0 3200 0 3201 0 0 (by decide) _ _ sourcePrefix3201
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem sourcePrefix23660:affineMoments 1048575 3200 23637 23638 = ![70533419,888651153742,0,931817273431124850,14764930248106961345500,0,0,0]:=by
 rw[show (23638:ℕ)=23637+1 by decide,momentsNext,sourcePrefix23659]
 decide +kernel
theorem source_moments:affineMoments 1048575 3200 23637 26838 = ![75653419,1015136486542,5463892800,1064446620349217650,18044481919000185685500,144591797790264826400,137893627926400,8743593812800]:=by
 apply extendPairReceipt 1048575 3200 23637 23638 1600 1 3200 2 3198 2 (-2) (by decide) _ _ sourcePrefix23660
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix3200:affineMoments 1048575 3199 23633 3200 = ![5121600,10922665600,0,11453228620187200,27482022074139186400,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofactorPrefix23656:affineMoments 1048575 3199 23633 23634 = ![70500183,888074429528,0,931212534924288383,14752829085085777780328,0,0,0]:=by
 apply extendPairReceipt 1048575 3199 23633 3200 10217 0 3199 0 3200 0 0 (by decide) _ _ cofactorPrefix3200
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix26854:affineMoments 1048575 3199 23633 26832 = ![75616983,1014458536728,5458772800,1063735739219099583,18029180520970412576328,144430548785361706400,137739848729600,8732671147200]:=by
 apply extendPairReceipt 1048575 3199 23633 23634 1599 1 3198 2 3198 2 (-2) (by decide) _ _ cofactorPrefix23656
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem cofactor_moments:affineMoments 1048575 3199 23633 26833 = ![75616983,1014458536728,5458772800,1063735739219099583,18029180520970412576328,144430548785361706400,137739848729600,8732671147200]:=by
 rw[show (26833:ℕ)=26832+1 by decide,momentsNext,cofactorPrefix26854]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,900,12390728991,200,147,428898,9238786583,(if q=1 then 21627418422 else 38636565982),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  Binary6407NativeCaps.allowance 8000 36437 38721042403 235696798 q (642395727*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem local_8000_3200:rankKerD 8000 3200=169346136800∧localMoment 8000 3200=1096844624637600:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8000_3199:rankKerD 8000 3199=169302610400∧localMoment 8000 3199=1096497809495200:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8001_3200:rankKerD 8001 3200=169392229601∧localMoment 8001 3200=1097254344967200:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7999_3199:rankKerD 7999 3199=169256536800∧localMoment 7999 3199=1096088319568800:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_9480_3200:rankKerD 9480 3200=244569120740∧localMoment 9480 3200=1822237828178440:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_9478_3199:rankKerD 9478 3199=244393376619∧localMoment 9478 3199=1820514431727642:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_10200_3200:rankKerD 10200 3200=286233677900∧localMoment 10200 3200=2268682690130200:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_10197_3199:rankKerD 10197 3199=285976714297∧localMoment 10197 3199=2265973045424408:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.B6430CrossDirectShear
namespace ProximityPrize.SubmissionBinaryLower.B6438LowerCrossShear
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
set_option maxHeartbeats 1950000
set_option maxRecDepth 14000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem sourcePrefix2699:affineMoments 1048575 2698 10255 2699 = ![3643650,6553711800,0,6872055073829100,13907321455661641125,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem sourcePrefix10269:affineMoments 1048575 2698 10255 10255 = ![24033516,138608680838,0,145341566732017238,1012427507190214288935,0,0,0]:=by
 apply extendPairReceipt 1048575 2698 10255 2699 3778 0 2698 0 2699 0 0 (by decide) _ _ sourcePrefix2699
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem sourcePrefix10270:affineMoments 1048575 2698 10255 10256 = ![24036214,138636348828,0,145370578690993235,1012725024829513138170,0,0,0]:=by
 rw[show (10256:ℕ)=10255+1 by decide,momentsNext,sourcePrefix10269]
 decide +kernel
theorem source_moments:affineMoments 1048575 2698 10255 12954 = ![27675816,179235502088,3275034750,187941829274166488,1489143574394653262760,39850374834698415075,38004321542400,4418840181150]:=by
 apply extendPairReceipt 1048575 2698 10255 10256 1349 1 2698 2 2696 2 (-2) (by decide) _ _ sourcePrefix10270
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix2698:affineMoments 1048575 2697 10251 2698 = ![3640951,6546429898,0,6864419457080401,13886720561673651223,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofactorPrefix10266:affineMoments 1048575 2697 10251 10252 = ![24017866,138476767954,0,145203246210974008,1011165428471387100610,0,0,0]:=by
 apply extendPairReceipt 1048575 2697 10251 2698 3777 0 2697 0 2698 0 0 (by decide) _ _ cofactorPrefix2698
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix12962:affineMoments 1048575 2697 10251 12948 = ![27654770,179030066006,3271395148,187726414176696516,1486861075359558596588,39790652071550066470,37947365413400,4412293751252]:=by
 apply extendPairReceipt 1048575 2697 10251 10252 1348 1 2696 2 2696 2 (-2) (by decide) _ _ cofactorPrefix10266
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem cofactor_moments:affineMoments 1048575 2697 10251 12949 = ![27654770,179030066006,3271395148,187726414176696516,1486861075359558596588,39790652071550066470,37947365413400,4412293751252]:=by
 rw[show (12949:ℕ)=12948+1 by decide,momentsNext,cofactorPrefix12962]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,759,12087564698,120,160,428885,7795660491,(if q=1 then 19881128037 else 35865517633),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  Binary6407NativeCaps.allowance 3440 21047 22664188943 198799798 q (761389703*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem local_3440_2698:rankKerD 3440 2698=22690595949∧localMoment 3440 2698=75451609174506:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_3440_2697:rankKerD 3440 2697=22684401776∧localMoment 3440 2697=75421191929650:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_3441_2698:rankKerD 3441 2698=22705526075∧localMoment 3441 2698=75515497320337:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_3439_2697:rankKerD 3439 2697=22669481229∧localMoment 3439 2697=75357364578197:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_4586_2698:rankKerD 4586 2698=43341411090∧localMoment 4586 2698=175736353745442:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_4584_2697:rankKerD 4584 2697=43286908844∧localMoment 4584 2697=175441934726482:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_3994_2698:rankKerD 3994 2698=31788603610∧localMoment 3994 2698=116839346428130:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_3991_2697:rankKerD 3991 2697=31726073193∧localMoment 3991 2697=116535590391853:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.B6438LowerCrossShear
namespace ProximityPrize.SubmissionBinaryLower.B6440Quotient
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
set_option maxHeartbeats 1950000
set_option maxRecDepth 14000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem sourcePrefix3401:affineMoments 1048575 3400 15505 3401 = ![5785101,13112895600,0,13749847947322200,35065549727658440550,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem sourcePrefix15505:affineMoments 1048575 3400 15505 15505 = ![46944753,402174509156,0,421710059420684900,4418233229131638801150,0,0,0]:=by
 apply extendPairReceipt 1048575 3400 15505 3401 6052 0 3400 0 3401 0 0 (by decide) _ _ sourcePrefix3401
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem sourcePrefix15506:affineMoments 1048575 3400 15505 15506 = ![46948153,402227226156,0,421765337143181600,4419090310218950134650,0,0,0]:=by
 rw[show (15506:ℕ)=15505+1 by decide,momentsNext,sourcePrefix15505]
 decide +kernel
theorem source_moments:affineMoments 1048575 3400 15505 18906 = ![52728153,498399682256,6553556100,522609357196905200,6100909496638342925700,118232655486408373050,112755570366600,11142683036100]:=by
 apply extendPairReceipt 1048575 3400 15505 15506 1700 1 3400 2 3398 2 (-2) (by decide) _ _ sourcePrefix15506
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix3400:affineMoments 1048575 3399 15501 3400 = ![5781700,13101332200,0,13737722860948900,35024324433989220550,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofactorPrefix15502:affineMoments 1048575 3399 15501 15502 = ![46922449,401901983650,0,421424296046713399,4414374031777135082800,0,0,0]:=by
 apply extendPairReceipt 1048575 3399 15501 3400 6051 0 3399 0 3400 0 0 (by decide) _ _ cofactorPrefix3400
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix18900:affineMoments 1048575 3399 15501 18900 = ![52699049,497992836350,6547776100,522182748826840299,6094328290623164297750,118097482301282138050,112626659030000,11129581703900]:=by
 apply extendPairReceipt 1048575 3399 15501 15502 1699 1 3398 2 3398 2 (-2) (by decide) _ _ cofactorPrefix15502
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem cofactor_moments:affineMoments 1048575 3399 15501 18901 = ![52699049,497992836350,6547776100,522182748826840299,6094328290623164297750,118097482301282138050,112626659030000,11129581703900]:=by
 rw[show (18901:ℕ)=18900+1 by decide,momentsNext,cofactorPrefix18900]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,954,9989406065,200,140,428905,9813618169,(if q=1 then 19800927082 else 34696153197),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  Binary6407NativeCaps.allowance 5200 29105 31217007403 250396798 q (604797164*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem local_5200_3400:rankKerD 5200 3400=68453028700∧localMoment 5200 3400=324353179903550:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5200_3399:rankKerD 5200 3399=68437885200∧localMoment 5200 3399=324252878672550:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5201_3400:rankKerD 5201 3400=68482619001∧localMoment 5201 3400=324537120090450:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5199_3399:rankKerD 5199 3399=68408308700∧localMoment 5199 3399=324069063289050:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6760_3400:rankKerD 6760 3400=122884050280∧localMoment 6760 3400=705915924011030:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6758_3399:rankKerD 6758 3399=122775192539∧localMoment 6758 3399=705082188603032:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6500_3400:rankKerD 6500 3400=112662844350∧localMoment 6500 3400=628177232166450:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6497_3399:rankKerD 6497 3399=112521684347∧localMoment 6497 3399=627126188951858:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.B6440Quotient
namespace ProximityPrize.SubmissionBinaryLower.B6439Fourth3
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
set_option maxHeartbeats 1950000
set_option maxRecDepth 14000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem sourcePrefix3601:affineMoments 1048575 3600 16487 3601 = ![6485401,15564962400,0,16321022666098800,44070841454133284700,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem sourcePrefix16487:affineMoments 1048575 3600 16487 16487 = ![52881444,481543623492,0,504934513719362700,5624647048148392243500,0,0,0]:=by
 apply extendPairReceipt 1048575 3600 16487 3601 6443 0 3600 0 3601 0 0 (by decide) _ _ sourcePrefix3601
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem sourcePrefix16488:affineMoments 1048575 3600 16487 16488 = ![52885044,481602976692,0,504996749994574500,5625673137617809190100,0,0,0]:=by
 rw[show (16488:ℕ)=16487+1 by decide,momentsNext,sourcePrefix16487]
 decide +kernel
theorem source_moments:affineMoments 1048575 3600 16487 20088 = ![59365044,596217976092,7779239400,625179157438428900,7756291686018979542600,149171196874342859700,142260894907200,14004574919400]:=by
 apply extendPairReceipt 1048575 3600 16487 16488 1800 1 3600 2 3598 2 (-2) (by decide) _ _ sourcePrefix16488
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix3600:affineMoments 1048575 3599 16483 3600 = ![6481800,15551998800,0,16307429365710600,44021905572735764700,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofactorPrefix16484:affineMoments 1048575 3599 16483 16484 = ![52857758,481236184278,0,504612140711360408,5620019989012293994278,0,0,0]:=by
 apply extendPairReceipt 1048575 3599 16483 3600 6442 0 3599 0 3600 0 0 (by decide) _ _ cofactorPrefix3600
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix20082:affineMoments 1048575 3599 16483 20082 = ![59334158,595759444878,7772759400,624698353155963008,7748411291605411139778,149010262868732489700,142107416110800,13989022920600]:=by
 apply extendPairReceipt 1048575 3599 16483 16484 1799 1 3598 2 3598 2 (-2) (by decide) _ _ cofactorPrefix16484
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem cofactor_moments:affineMoments 1048575 3599 16483 20083 = ![59334158,595759444878,7772759400,624698353155963008,7748411291605411139778,149010262868732489700,142107416110800,13989022920600]:=by
 rw[show (20083:ℕ)=20082+1 by decide,momentsNext,cofactorPrefix20082]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1008,10667289478,200,134,428911,10388491914,(if q=1 then 21053684240 else 36914234681),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  Binary6407NativeCaps.allowance 5600 30887 33335338403 265096798 q (571318589*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem local_5600_3600:rankKerD 5600 3600=84409762200∧localMoment 5600 3600=428567734765100:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5600_3599:rankKerD 5600 3599=84392078400∧localMoment 5600 3599=428442867754300:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5601_3600:rankKerD 5601 3600=84443613201∧localMoment 5601 3600=428793604932500:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5599_3599:rankKerD 5599 3599=84358242200∧localMoment 5599 3599=428217140950500:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7220_3600:rankKerD 7220 3600=148691703210∧localMoment 7220 3600=910447663608560:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7218_3599:rankKerD 7218 3599=148568091429∧localMoment 7218 3599=909438606967962:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7000_3600:rankKerD 7000 3600=138853102900∧localMoment 7000 3600=830354200591300:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6997_3599:rankKerD 6997 3599=138691094897∧localMoment 6997 3599=829059920252908:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.B6439Fourth3
namespace ProximityPrize.SubmissionBinaryLower.B6439Fourth4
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
set_option maxHeartbeats 1950000
set_option maxRecDepth 14000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem sourcePrefix2801:affineMoments 1048575 2800 12959 2801 = ![3924201,7325175200,0,7680991922752400,16132003285760728100,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem sourcePrefix12959:affineMoments 1048575 2800 12959 12959 = ![32371680,231477088520,0,242721044612911400,2124624852336854301500,0,0,0]:=by
 apply extendPairReceipt 1048575 2800 12959 2801 5079 0 2800 0 2801 0 0 (by decide) _ _ sourcePrefix2801
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem sourcePrefix12960:affineMoments 1048575 2800 12959 12960 = ![32374480,231513373720,0,242759092362582800,2125117913124845974100,0,0,0]:=by
 rw[show (12960:ℕ)=12959+1 by decide,momentsNext,sourcePrefix12959]
 decide +kernel
theorem source_moments:affineMoments 1048575 2800 12959 15760 = ![36294480,285973279920,3660626200,299864381188914000,2920262478443076708000,55117127417804713100,52563846272000,5125791346200]:=by
 apply extendPairReceipt 1048575 2800 12959 12960 1400 1 2800 2 2798 2 (-2) (by decide) _ _ sourcePrefix12960
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix2800:affineMoments 1048575 2799 12955 2800 = ![3921400,7317332400,0,7672768162663800,16108976757512648100,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofactorPrefix12956:affineMoments 1048575 2799 12955 12956 = ![32353122,231288224994,0,242523007081329072,2122393479625653944994,0,0,0]:=by
 apply extendPairReceipt 1048575 2799 12955 2800 5078 0 2799 0 2800 0 0 (by decide) _ _ cofactorPrefix2800
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix15754:affineMoments 1048575 2799 12955 15754 = ![36270322,285692257194,3656706200,299569707835948872,2916474338380870217094,55040850479116763100,52491102834800,5118474013800]:=by
 apply extendPairReceipt 1048575 2799 12955 12956 1399 1 2798 2 2798 2 (-2) (by decide) _ _ cofactorPrefix12956
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem cofactor_moments:affineMoments 1048575 2799 12955 15755 = ![36270322,285692257194,3656706200,299569707835948872,2916474338380870217094,55040850479116763100,52491102834800,5118474013800]:=by
 rw[show (15755:ℕ)=15754+1 by decide,momentsNext,cofactorPrefix15754]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,782,11119155829,150,159,428886,8088923856,(if q=1 then 19205982533 else 34368601421),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  Binary6407NativeCaps.allowance 4400 24159 26060670203 206296798 q (733774975*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem local_4400_2800:rankKerD 4400 2800=40634508400∧localMoment 4400 2800=161615010952100:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_4400_2799:rankKerD 4400 2799=40623545400∧localMoment 4400 2799=161554554554100:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_4401_2800:rankKerD 4401 2800=40655237001∧localMoment 4401 2800=161723474877900:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_4399_2799:rankKerD 4399 2799=40602828400∧localMoment 4399 2799=161446178631100:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5660_2800:rankKerD 5660 2800=71195090830∧localMoment 5660 2800=341108654595680:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5658_2799:rankKerD 5658 2799=71119441089∧localMoment 5658 2799=340625487270682:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5500_2800:rankKerD 5500 2800=66821493950∧localMoment 5500 2800=313202919438400:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5497_2799:rankKerD 5497 2799=66722108947∧localMoment 5497 2799=312580488727708:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.B6439Fourth4
namespace ProximityPrize.SubmissionBinaryLower.B6440Product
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
set_option maxHeartbeats 1950000
set_option maxRecDepth 14000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem sourcePrefix3001:affineMoments 1048575 3000 14235 3001 = ![4504501,9009002000,0,9446609767649000,21257233629652162250,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem sourcePrefix14235:affineMoments 1048575 3000 14235 14235 = ![38212118,299484394306,0,314031793701912950,3017739406123035547250,0,0,0]:=by
 apply extendPairReceipt 1048575 3000 14235 3001 5617 0 3000 0 3001 0 0 (by decide) _ _ sourcePrefix3001
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem sourcePrefix14236:affineMoments 1048575 3000 14235 14236 = ![38215118,299527099306,0,314076573092789450,3018376840752162524750,0,0,0]:=by
 rw[show (14236:ℕ)=14235+1 by decide,momentsNext,sourcePrefix14235]
 decide +kernel
theorem source_moments:affineMoments 1048575 3000 14235 17236 = ![42715118,368086848806,4502249500,385966603424751450,4116016681594485869500,74285259066844274750,70844020882000,6754499249500]:=by
 apply extendPairReceipt 1048575 3000 14235 14236 1500 1 3000 2 2998 2 (-2) (by decide) _ _ sourcePrefix14236
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix3000:affineMoments 1048575 2999 14231 3000 = ![4501500,8999999000,0,9437169451425500,21228912680981662250,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofactorPrefix14232:affineMoments 1048575 2999 14231 14232 = ![38191884,299259505160,0,313795980612837884,3014829283210265532410,0,0,0]:=by
 apply extendPairReceipt 1048575 2999 14231 3000 5616 0 2999 0 3000 0 0 (by decide) _ _ cofactorPrefix3000
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix17230:affineMoments 1048575 2999 14231 17230 = ![42688884,367754061660,4497749500,385617651203823384,4111113265293180432660,74189787902600249750,70752972385000,6745499250500]:=by
 apply extendPairReceipt 1048575 2999 14231 14232 1499 1 2998 2 2998 2 (-2) (by decide) _ _ cofactorPrefix14232
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem cofactor_moments:affineMoments 1048575 2999 14231 17231 = ![42688884,367754061660,4497749500,385617651203823384,4111113265293180432660,74189787902600249750,70752972385000,6745499250500]:=by
 rw[show (17231:ℕ)=17230+1 by decide,momentsNext,cofactorPrefix17230]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,836,12023000379,150,150,428895,8663786609,(if q=1 then 20684689836 else 37038588691),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  Binary6407NativeCaps.allowance 4800 26235 28179001203 220996798 q (685074401*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem local_4800_3000:rankKerD 4800 3000=52038721900∧localMoment 4800 3000=224615211223650:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_4800_2999:rankKerD 4800 2999=52025578600∧localMoment 4800 2999=224536973325850:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_4801_3000:rankKerD 4801 3000=52063031201∧localMoment 4801 3000=224753507569950:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_4799_2999:rankKerD 4799 2999=52001281900∧localMoment 4799 2999=224398780662550:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6180_3000:rankKerD 6180 3000=91295568790∧localMoment 6180 3000=475537296877190:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6178_2999:rankKerD 6178 2999=91206267069∧localMoment 6178 2999=474917337023392:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6000_3000:rankKerD 6000 3000=85527002500∧localMoment 6000 3000=435471746623250:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5997_2999:rankKerD 5997 2999=85410029497∧localMoment 5997 2999=434675651528758:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.B6440Product
namespace ProximityPrize.SubmissionBinaryLower.B6443XX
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
set_option maxHeartbeats 1950000
set_option maxRecDepth 14000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem sourcePrefix2601:affineMoments 1048575 2600 17917 2601 = ![3383901,5865428400,0,6150338651815800,11994697955703763950,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem sourcePrefix17917:affineMoments 1048575 2600 17917 17917 = ![43213159,414453875422,0,434585917719829450,5223516516011503863250,0,0,0]:=by
 apply extendPairReceipt 1048575 2600 17917 2601 7658 0 2600 0 2601 0 0 (by decide) _ _ sourcePrefix2601
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem sourcePrefix17918:affineMoments 1048575 2600 17917 17918 = ![43215759,414500459622,0,434634764743965750,5224391708142953950350,0,0,0]:=by
 rw[show (17918:ℕ)=17917+1 by decide,momentsNext,sourcePrefix17917]
 decide +kernel
theorem source_moments:affineMoments 1048575 2600 17917 20518 = ![46595759,477990942522,2931022900,501209291992166150,6476269751671993893600,59062238823033376450,56326199402200,3811062102900]:=by
 apply extendPairReceipt 1048575 2600 17917 17918 1300 1 2600 2 2598 2 (-2) (by decide) _ _ sourcePrefix17918
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix2600:affineMoments 1048575 2599 17913 2600 = ![3381300,5858665800,0,6143247561902100,11976261121928143950,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofactorPrefix17914:affineMoments 1048575 2599 17913 17914 = ![43190043,414157042208,0,434274665882409443,5218887974050611682458,0,0,0]:=by
 apply extendPairReceipt 1048575 2599 17913 2600 7657 0 2599 0 2600 0 0 (by decide) _ _ cofactorPrefix2600
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix20512:affineMoments 1048575 2599 17913 20512 = ![46567443,477584051308,2927642900,500782636097533543,6469225559547073167208,58980315032943481450,56248070704800,3805203437100]:=by
 apply extendPairReceipt 1048575 2599 17913 17914 1299 1 2598 2 2598 2 (-2) (by decide) _ _ cofactorPrefix17914
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem cofactor_moments:affineMoments 1048575 2599 17913 20513 = ![46567443,477584051308,2927642900,500782636097533543,6469225559547073167208,58980315032943481450,56248070704800,3805203437100]:=by
 rw[show (20513:ℕ)=20512+1 by decide,momentsNext,cofactorPrefix20512]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1393,9771134485,200,104,428941,14294469986,(if q=1 then 24063507319 else 40980886462),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  Binary6407NativeCaps.allowance 6200 28317 30534947499 364979300 q (415199283*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem local_6200_2600:rankKerD 6200 2600=81944616000∧localMoment 6200 2600=415104864363150:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6200_2599:rankKerD 6200 2599=81918911100∧localMoment 6200 2599=414943036959750:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6199_2599:rankKerD 6199 2599=81890056000∧localMoment 6199 2599=414743216254850:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6550_2600:rankKerD 6550 2600=92366802425∧localMoment 6550 2600=489104791669700:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6548_2599:rankKerD 6548 2599=92276200374∧localMoment 6548 2599=488468537024202:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7300_2600:rankKerD 7300 2600=116845471550∧localMoment 7300 2600=676353078219450:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7298_2599:rankKerD 7298 2599=116738632749∧localMoment 7298 2599=675536824246452:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7750_2600:rankKerD 7750 2600=132936943025∧localMoment 7750 2600=808923538149300:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7747_2599:rankKerD 7747 2599=132782919022∧localMoment 7747 2599=807673826773658:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.B6443XX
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
set_option maxHeartbeats 1950000
set_option maxRecDepth 14000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem charge_gap (wf:ℕ) (k:I→ℕ) (Az:Finset I):
  (wf:ℤ)-(wY-1:ℕ) - ∑ i∈Az,B6402ResidualGap.charge (k i)=G_val wf k Az:=by
 classical
 have hsum:(∑ i∈Az,B6402ResidualGap.charge (k i)) =
   (((Az.filter fun i=> k i=1).card+3*(Az.filter fun i=> k i=2).card +
    5*(Az.filter fun i=> 3≤k i).card:ℕ):ℤ) -
   ((Az.filter fun i=> k i=0).card:ℤ):=by
  have term (i:I):B6402ResidualGap.charge (k i)=(if k i=1 then (1:ℤ) else 0) +
    (if k i=2 then 3 else 0)+(if 3≤k i then 5 else 0) -
    (if k i=0 then 1 else 0):=by
   unfold B6402ResidualGap.charge;split_ifs<;>omega
  simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,sub_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast;ring
 unfold G_val
 rw[hsum]
 ring
noncomputable def excTwo {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i:I=> f.k i=2∧exceptional f i
private theorem excTwo_eq_exceptions {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):
  (excTwo f).card=(B6407LabelAlphabet.exceptions f).card:=rfl
private theorem excTwo_card_eq {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):
  (excTwo f).card=exceptionalCount f:=by
 classical
 let B:=Finset.univ.filter (fun i:I=> f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (exceptional f)
 have s:B.filter (fun i=> ¬exceptional f i)=regular f:=by unfold B regular;rw[Finset.filter_filter]
 have e:B.filter (exceptional f)=excTwo f:=by unfold B excTwo;rw[Finset.filter_filter]
 rw[s,e] at eq
 have hec:exceptionalCount f=B.card-(regular f).card:=rfl
 omega
private theorem tail_col_sum:(∑ i∈Finset.range 1,((3200:ℤ)+3*i+1))=3201:=by
 decide +kernel
private theorem tail_spec_sum:
  (∑ i∈Finset.range 1,((3200:ℤ)+3*i+1)*(2*(i:ℤ)+26837+5*i+1))=85908438:=by
 decide +kernel
private theorem tail_debt (n T H:ℕ) (ht:H≤T):
  (Fintype.card (ExceptionalRows (Fin n) 3200 26837 T H (fun _=> 1)):ℤ) -
   Fintype.card (ExceptionalColumns (Fin n) 3200 26837 T H (fun _=> 1) (fun _=> 2)) ≤
   n*(6402*((T:ℤ)+1)+85908438*H):=by
 have single:
   (∑ i:Fin 1,(((testBox 3200 26837 T H i.val).card:ℤ)-(auxBox 3200 26837 T H 2 i.val).card)) ≤
    6402*((T:ℤ)+1)+85908438*H:=by
  have hsum:(∑ i∈Finset.range 1,((3200:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+(26837+5*(i:ℤ)+1)*H)) =
    6402*((T:ℤ)+1)+85908438*H:=by
   have hsplit:(∑ i∈Finset.range 1,((3200:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+(26837+5*(i:ℤ)+1)*H)) =
     (2*((T:ℤ)+1))*(∑ i∈Finset.range 1,((3200:ℤ)+3*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 1,((3200:ℤ)+3*i+1)*(2*(i:ℤ)+26837+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,tail_col_sum,tail_spec_sum];ring
  rw[← hsum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold testBox auxBox;rw[card_box,card_box]
  have h1:H≤T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:2≤26837+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0≤((3200:ℤ)+3*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ExceptionalRows (Fin n) 3200 26837 T H (fun _=> 1)):ℤ) =
   (n:ℤ)*(∑ i:Fin 1,((testBox 3200 26837 T H i.val).card:ℤ)):=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ExceptionalColumns (Fin n) 3200 26837 T H (fun _=> 1) (fun _=> 2)):ℤ) =
   (n:ℤ)*(∑ i:Fin 1,((auxBox 3200 26837 T H 2 i.val).card:ℤ)):=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
noncomputable def weight {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(8000*A+1480*(regular f).card+2200*(three f).card+1*(excTwo f).card)-1
noncomputable def primaryDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 8000+(if i∈regular f then 1480 else 0)+(if i∈three f then 2200 else 0)+(if i∈excTwo f then 1 else 0)
noncomputable def missDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then 1480 else 0)+(if i∈excTwo f then 1 else 0)
def affineWeight (n₀ n₁ n₃ E:ℤ):ℤ:=
 (29849489919:ℤ)-2960*(n₀+n₁)+1440*n₃-2958*E
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 3200:ℤ)*(T+1)-q*(localMoment m 3200) -
  ((rankKerD (m-k) 3199:ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) 3199))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=642261327*q
 (W+1)*((T+1)*75653419-q*1015136486542-h*5463892800) -
  (T+1)*1064446620349217650+q*18044481919000185685500+h*144591797790264826400 -
  tau*((T+1)*5463892800-q*137893627926400-h*8743593812800)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=642261327*q
 (W-WF+2)*((T-H+1)*75616983-q*1014458536728-h*5458772800) -
  (T-H+1)*1063735739219099583+q*18029180520970412576328+h*144430548785361706400 -
  tau*((T-H+1)*5458772800-q*137739848729600-h*8732671147200)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℤ):ℤ:=
 let T:ℕ:=642261327*q
 n₀*localCost q T H 8000 0 +
 n₁*localCost q T H 8000 1 +
 nₑ*localCost q T H 8001 2 +
 nᵣ*localCost q T H 9480 2 +
 n₃*localCost q T H 10200 3 +
 nᵣ*(feeRows 9480 3200 1480 23637)*((T:ℤ)+3200*H+1) +
 nₑ*(6402*((T:ℤ)+1)+85908438*H)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E
def AffinePassH41 (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 1048575*(23637+3200)+3200*tau≤affineWeight n₀ n₁ n₃ E ∧
 1048575*(23637+3200-5)+3199*tau≤affineWeight n₀ n₁ n₃ E-(t+5242874) ∧
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau ∧
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau ∧
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤506020) (ec:E+3*n₃≤248399)
  (tight42:1000*t+1317*(n₀+n₁)≤314300000+1145*n₃) (upper:t≤404076) (ht:tau≤t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<288776*1000000)
  (row:291672*1000000≤1000000*t+2436490*n₀+1218181*n₁-1087331*n₃-67688*tau):
  AffinePassH41 q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 ·unfold affineWeight
  linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 all_goals
  rcases hq with rfl | rfl <;>
   norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,groupedDebt,
    localCost,feeRows,B6402InterpolationPrice.regularCost,
    local_8000_3200.1,local_8000_3200.2,
    local_8000_3199.1,local_8000_3199.2,
    local_8001_3200.1,local_8001_3200.2,
    local_7999_3199.1,local_7999_3199.2,
    local_9480_3200.1,local_9480_3200.2,
    local_9478_3199.1,local_9478_3199.2,
    local_10200_3200.1,local_10200_3200.2,
    local_10197_3199.1,local_10197_3199.2] <;>
   linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
theorem raw_margin_positive_H41 (q H h:ℕ) (hq:q=1∨q=2)
  (hlo:5*q≤H) (hhi:H≤42*q) (hseed:h+5*q≤H)
  (t n₀ n₁ n₃ E tau:ℤ) (pass:AffinePassH41 q t n₀ n₁ n₃ E tau):
  0 < rawMargin q H h t n₀ n₁ n₃ E tau:=by
 obtain ⟨_,_,c0,c1,c2⟩:=pass
 have p0:0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau:=c0
 have p1:0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau:=c1
 have p2:0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau:=c2
 have eq:37*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E tau =
   (42*(q:ℤ)-H)*rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau +
   ((H:ℤ)-5*q-h)*rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau +
   (h:ℤ)*rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau:=by
  unfold rawMargin sourcePart cofactorPart groupedDebt localCost;push_cast;ring
 have qp:0<q:=by rcases hq with rfl | rfl<;>decide
 have a:0≤42*(q:ℤ)-H:=by omega
 have b:0≤(H:ℤ)-5*q-h:=by omega
 have c:0≤(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0≤37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H∨0<(H:ℤ)-5*q-h∨0<(h:ℤ) by omega) with e | e | e
 ·have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega
private theorem weight_affine (nr n₀ n₁ n₃ E:ℕ) (part:n₀+n₁+n₃+nr+E=2097152):
  ((2*(8000*1477620+1480*nr+2200*n₃+1*E)-1:ℕ):ℤ) =
   affineWeight n₀ n₁ n₃ E:=by
 have pos:1≤2*(8000*1477620+1480*nr+2200*n₃+1*E):=by omega
 zify [pos];unfold affineWeight;omega
private theorem uniform_load {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (Az:Finset I) (many:A≤Az.card) (forced:three f ⊆ Az):
  weight f < ∑ i:I,if i∈Az then 2*primaryDepth f i else 2*missDepth f i:=by
 classical
 have split (i:I):
   (if i∈Az then 2*primaryDepth f i else 2*missDepth f i) =
    (if i∈Az then 2*8000 else 0) +
    (if i∈regular f then 2*1480 else 0) +
    (if i∈three f then 2*2200 else 0) +
    (if i∈excTwo f then 2*1 else 0):=by
  by_cases hA:i∈Az
  ·by_cases hR:i∈regular f<;>by_cases hT:i∈three f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,hT,hE,ite_true,ite_false,primaryDepth]
  ·have nt:i ∉ three f:=fun ht=> hA (forced ht)
   by_cases hR:i∈regular f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,nt,hE,ite_true,ite_false,missDepth]
 have hsum (S:Finset I) (c:ℕ):(∑ i:I,if i∈S then c else 0)=S.card*c:=by
  rw[Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
 simp only[split,Finset.sum_add_distrib,hsum]
 unfold weight;have hA:A=1477620:=rfl;rw[hA] at many ⊢
 exact (fun a r t e (ha:1477620≤a)=>
  (by omega:2*(8000*1477620+1480*r+2200*t+1*e)-1 <
   a*(2*8000)+r*(2*1480)+t*(2*2200)+e*(2*1)))
  Az.card (regular f).card (three f).card (excTwo f).card many
private theorem order_at (k r t e l:ℕ) (hk:k≤3)
  (eq:resultantOrder (8000+r+t+e) k 3200≤l+2*r):
  (2*8000:ℤ)+2*(t:ℤ)+2*(e:ℤ)+3200*(2*(k:ℤ)-1)≤(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
private theorem cleaned_weight_numeric (w wf nr nt ne:ℕ) (h1:wf≤5646950) (h2:ne+3*nt≤248399)
  (h3:w+2*1480*nr≤2*(8000*1477620+1480*nr+2200*nt+1*ne)-1+3200*(wf-1048574)):
  w≤38721042403:=by
 omega
private theorem cleaned_weight {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  (hi:f.WF≤5646950) (charge:(excTwo f).card+3*(three f).card≤248399)
  (wt:weightedSupportDegree Q wY+2*1480*(regular f).card≤weight f+3200*(f.WF-(wY-1))):
  weightedSupportDegree Q wY≤38721042403:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1477620:=rfl
 rw[hA] at wt
 exact cleaned_weight_numeric _ _ _ _ _ hi charge wt
private theorem cleaned_deficit {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  {Az:Finset I} (kcap: ∀ i,f.k i≤3) (forced:three f ⊆ Az) (hexc:(excTwo f).card≤248399)
  (wt:weightedSupportDegree Q wY+2*1480*(regular f).card≤weight f+3200*(f.WF-(wY-1)))
  (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 3200≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2960 else 0))
  (gapHi:G_val f.WF f.k Az<73501):
  (weightedSupportDegree Q wY:ℤ) -
   (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(8000:ℤ)*((Az.card:ℤ)-(A:ℤ))≤235696798:=by
 classical
 have site (i:I):
   (16000:ℤ)+(if i∈three f then (4400:ℤ) else 0)+(if i∈excTwo f then (2:ℤ) else 0)+3200*(2*(f.k i:ℤ)-1) ≤
    lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_at (f.k i) (if i∈regular f then 1480 else 0) (if i∈three f then 2200 else 0)
   (if i∈excTwo f then 1 else 0)
   (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) (kcap i)
   (by simpa only [primaryDepth,mul_ite,mul_zero] using ordQ i)
  push_cast at h;norm_num[mul_ite,mul_zero] at h ⊢;exact h
 have sumL:=Finset.sum_le_sum (s:=Az) (fun i _=> site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr forced,
  Finset.sum_const,Finset.sum_const,Finset.sum_const,← Finset.mul_sum] at sumL
 simp only[nsmul_eq_mul] at sumL
 have cg:G_val f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ) - ∑ i∈Az,B6402ResidualGap.charge (f.k i):=
  (charge_gap f.WF f.k Az).symm
 have chEq:(∑ i∈Az,B6402ResidualGap.charge (f.k i)) = ∑ i∈Az,(2*(f.k i:ℤ)-1):=by
  apply Finset.sum_congr rfl;intro i _;unfold B6402ResidualGap.charge;rw[min_eq_left (kcap i)]
 rw[chEq] at cg
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at cg
 have wI:(weightedSupportDegree Q wY:ℤ)+2960*((regular f).card:ℤ) ≤
   2*(8000*1477620+1480*((regular f).card:ℤ)+2200*((three f).card:ℤ)+1*((excTwo f).card:ℤ))-1+3200*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have hpos:1≤2*(8000*1477620+1480*(regular f).card+2200*(three f).card+1*(excTwo f).card):=
   (fun r t e=> (by omega:1≤2*(8000*1477620+1480*r+2200*t+1*e))) _ _ _
  have hW:(weight f:ℤ)=2*(8000*1477620+1480*((regular f).card:ℤ)+2200*((three f).card:ℤ)+1*((excTwo f).card:ℤ))-1:=by
   unfold weight;have hA:A=1477620:=rfl;rw[hA];zify [hpos]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))≤73500:=by omega
 have hEC:((excTwo f).card:ℤ)≤248399:=by exact_mod_cast hexc
 have hFitExc:(0:ℤ)≤((Az ∩ excTwo f).card:ℤ):=by positivity
 change _-_+2*(8000:ℤ)*((Az.card:ℤ)-(1477620:ℕ))≤(235696798:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,hEC,hFitExc]
private theorem local_cost_grouped {u₀ u₁:I→K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i≤3):
  (∑ i:I,localCost q T H (primaryDepth f i) (f.k i)) =
   (count f.k 0:ℤ)*localCost q T H 8000 0 +
   (count f.k 1:ℤ)*localCost q T H 8000 1 +
   (exceptionalCount f:ℤ)*localCost q T H 8001 2 +
   ((regular f).card:ℤ)*localCost q T H 9480 2 +
   (count f.k 3:ℤ)*localCost q T H 10200 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let s2e:=excTwo f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have hpart: ∀ i:I,
   localCost q T H (primaryDepth f i) (f.k i) =
   (if i∈s0 then localCost q T H 8000 0 else 0) +
   (if i∈s1 then localCost q T H 8000 1 else 0) +
   (if i∈s2e then localCost q T H 8001 2 else 0) +
   (if i∈s2r then localCost q T H 9480 2 else 0) +
   (if i∈s3 then localCost q T H 10200 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  have notexc (h:f.k i≠2):i ∉ excTwo f:=fun he=> h (Finset.mem_filter.mp he).2.1
  have notthree (h:f.k i≠3):i ∉ three f:=fun ht=> h (Finset.mem_filter.mp ht).2
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,nt,primaryDepth]
  ·have nt:=notthree (by decide)
   by_cases hex:exceptional f i
   ·have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 hex
    have he:i∈excTwo f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    simp[s0,s1,s2e,s2r,s3,hki,nr,he,nt,primaryDepth]
   ·have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    have he:i ∉ excTwo f:=fun h=> hex (Finset.mem_filter.mp h).2.2
    simp[s0,s1,s2e,s2r,s3,hki,hr,he,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide)
   have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,ht,primaryDepth]
 simp only[hpart,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 dsimp only[s0,s1,s2e,s2r,s3]
 rw[excTwo_card_eq];rfl
private theorem sum_int_sub {α:Type*} (s:Finset α) (f g:α→ℕ):
  (∑ i∈s,((f i:ℤ)-(g i:ℤ)))=((∑ i∈s,f i:ℕ):ℤ)-((∑ i∈s,g i:ℕ):ℤ):=by
 rw[Finset.sum_sub_distrib,Nat.cast_sum,Nat.cast_sum]
private theorem enum_finset (S:Finset I):
  ∃ r:Fin S.card→I,(∀ j,r j∈S)∧(∀ i∈S,∃ j,r j=i):=by
 classical
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=> (e r).val,fun r=> (e r).property, ?_⟩
 intro i hi;exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem regular_site {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈regular f):f.k i=2 ∧
  evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0∧primaryDepth f i=9480∧missDepth f i=1480:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=> (by decide:(2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ excTwo f:=fun he=> fibre.2 (Finset.mem_filter.mp he).2.2
 refine ⟨fibre.1,fibre.2, ?_, ?_⟩
 ·simp[primaryDepth,h,nt,ne]
 ·simp[missDepth,h,ne]
private theorem exc_site {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈excTwo f):f.k i=2∧exceptional f i∧missDepth f i=1:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 fibre.2
 exact ⟨fibre.1,fibre.2,by simp[missDepth,nr,h]⟩
private theorem exc_tail {u₀ u₁:I→K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F≤H) (i:I) (hi:i∈excTwo f):
  ∃ L:Fibre K,L≠0∧Bounds L 0 2 H ∧
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=(Polynomial.X:Fibre K)^(2+1)*L:=by
 obtain ⟨k,ex,_⟩:=exc_site f i hi
 obtain ⟨L,n,b,e⟩:=exceptional_fibre f height i ex
 rw[k] at b e;exact ⟨L,n,b,e⟩
private theorem depth_le {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):
  primaryDepth f i≤11681:=by
 unfold primaryDepth;split_ifs<;>omega
private theorem partition_counts {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (kcap: ∀ i,f.k i≤3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152 ∧
  (three f).card=count f.k 3:=by
 classical
 have sumk:=B6407GateOrdinary.sum_by_k (Finset.univ:Finset I) f.k kcap (fun _=> 1)
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,mul_one] at sumk
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at sumk
 have regs:(regular f).card≤count f.k 2:=by
  unfold regular count;apply Finset.card_le_card;intro i hi'
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,(Finset.mem_filter.mp hi').2.1⟩
 have h3:(three f).card=count f.k 3:=by unfold three count;congr 1
 refine ⟨?_,h3⟩
 have hec:exceptionalCount f=count f.k 2-(regular f).card:=rfl
 exact (fun a b c d r e (h1:2097152=a+b+c+d) (h2:r≤c) (h3:e=c-r)=>
  (by omega:a+b+d+r+e=2097152)) _ _ _ _ _ _ sumk regs hec
private theorem three_mem {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) {i:I} (hi:i∈three f):
  f.k i=3:=(Finset.mem_filter.mp hi).2
attribute [local irreducible] excTwo regular three count exceptionalCount
private theorem hT_aux {q H:ℕ} (hq:q=1∨q=2) (hH:H≤42*q):H≤642261327*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem wf_le_weight_aux {wf r t e:ℕ} (h:wf≤5646950):
  wf≤2*(8000*1477620+1480*r+2200*t+1*e)-1:=by omega
private theorem sr_bound_aux {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(23637+3200)+h*3200≤642261327*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem cr_bound_aux {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(23637+3200-5)+h*3199≤642261327*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
  (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
private theorem r1_bound_aux {q pd:ℕ} (hq:q=1∨q=2) (hd:pd≤11681):
  q*(3200+2*pd)≤642261327*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem r2_bound_aux {q H pd k:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hd:pd≤11681):
  q*(3199+2*(pd-k))≤642261327*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem upper_bound_aux {q H d:ℕ} (hq:q=1∨q=2) (hH:H≤42*q)
  (h1:d≤642261327*q+3200*H):d≤642395727*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem card_graded_congr {W₁ W₂:ℕ} (h:W₁=W₂) (w s q T J d h₀:ℕ):
  Fintype.card (GradedSlots w W₁ s q T J d h₀) =
  Fintype.card (GradedSlots w W₂ s q T J d h₀):=by cases h;rfl
private theorem sum_test_card48 {n b:ℕ} (a:Fin n→ℕ) (s v J T:ℕ)
  (same: ∀j,a j=b):
  (∑j,Fintype.card (B6402RegularSystem.Tests (a j) s v J T)) =
  n*Fintype.card (B6402RegularSystem.Tests b s v J T):=by
 simp only[same,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]
theorem payment_of_affine_H41 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5646950) (n3:(three f).card≤82800)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<73501)
  (pass:AffinePassH41 q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=642261327*q
 have height:H≤42*q:=window.height
 have hT:H≤T:=hT_aux hq height
 have hseed:h+5*q≤H:=
  (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q≤H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 have hexc:(excTwo f).card≤248399:=by
  have hc:=window.charge
  unfold B6407LabelAlphabet.charge at hc
  rw[excTwo_eq_exceptions]
  exact Nat.lt_succ_iff.mp (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hc)
 obtain ⟨part,h3⟩:=partition_counts f kcap
 have hW_eq:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f):=by
  unfold weight;have hA:A=1477620:=rfl
  rw[hA,h3,excTwo_card_eq];exact weight_affine (regular f).card _ _ _ _ part
 have roomS:1048575*(23637+3200)+3200*d.natDegree≤weight f:=by
  have:=pass.1;rw[← hW_eq] at this;exact_mod_cast this
 have hWF_le:f.WF≤weight f:=by
  unfold weight;have hA:A=1477620:=rfl;rw[hA]
  exact wf_le_weight_aux hi
 have roomC:1048575*(23637+3200-5)+3199*d.natDegree≤weight f-f.WF:=by
  have:=pass.2.1;rw[← hW_eq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[this]
 have sr:q*(23637+3200)+h*3200≤T+1:=sr_bound_aux hq height hseed
 have cr:q*(23637+3200-5)+h*3199≤T-H+1:=cr_bound_aux hq height hseed
 have lowG:rectangleDimension 1048575 (weight f) 3200 q T 23637 d.natDegree h 1 ≤
   2*(Fintype.card (GradedSlots wY (weight f) 3200 q T 23637 d.natDegree h):ℤ):=by
  rw[gradedCount_card _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (rectangle_bounds 1048575 (weight f) 3200 q T 23637 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have highG:2*(Fintype.card (GradedSlots wY (weight f-f.WF) 3199 q (T-H) 23633 d.natDegree h):ℤ) ≤
   rectangleDimension 1048575 (weight f-f.WF) 3199 q (T-H) 23633 d.natDegree h 2:=by
  rw[gradedCount_card _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (rectangle_bounds 1048575 (weight f-f.WF) 3199 q (T-H) 23633 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:rectangleDimension 1048575 (weight f) 3200 q T 23637 d.natDegree h 1=sourcePart q h (weight f) d.natDegree:=by
  rw[rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide),source_moments]
  dsimp only[sourcePart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:rectangleDimension 1048575 (weight f-f.WF) 3199 q (T-H) 23633 d.natDegree h 2=cofactorPart q H h (weight f) f.WF d.natDegree:=by
  rw[rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide),cofactor_moments,
   Nat.cast_sub hWF_le,Nat.cast_sub hT]
  dsimp only[cofactorPart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=raw_margin_positive_H41 q H h hq hlo height hseed _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i) =
   (Fintype.card (Seeds (primaryDepth f i) 3200 q T):ℤ) -
    Fintype.card (Seeds (primaryDepth f i-f.k i) 3199 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(3200+2*primaryDepth f i)≤T+1:=r1_bound_aux hq hd
  have r2:q*(3199+2*(primaryDepth f i-f.k i))≤T-H+1:=r2_bound_aux hq height hd
  have a:=seeds_exact (primaryDepth f i) 3200 q T r1
  have b:=seeds_exact (primaryDepth f i-f.k i) 3199 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:rectangleDimension 1048575 (weight f-f.WF) 3199 q (T-H) 23633 d.natDegree h 2 +
   2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
    ((regular f).card:ℤ)*(feeRows 9480 3200 1480 23637)*((T:ℤ)+3200*H+1) +
    (exceptionalCount f:ℤ)*(6402*((T:ℤ)+1)+85908438*H)) <
   rectangleDimension 1048575 (weight f) 3200 q T 23637 d.natDegree h 1:=by
  rw[se,ce,local_cost_grouped f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[← hW_eq,← hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[sum_int_sub] at budget
 have rr:(Fintype.card (B6402RegularSystem.Tests 9480 3200 1480 23637 (T+3200*H)):ℤ) =
   (feeRows 9480 3200 1480 23637:ℤ)*((T:ℤ)+3200*H+1):=by
  rw[B6402RegularSystem.card_tests 9480 3200 1480 23637 _ (by decide) (by decide)]
  norm_num[B6402InterpolationPrice.regularCost,feeRows]
 have td:=(tail_debt (excTwo f).card T H hT).trans_eq (by rw[excTwo_card_eq])
 have num_surp:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 3200 q T)) +
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 9480 3200 1480 23637 (T+3200*H)) +
    Fintype.card (ExceptionalRows (Fin (excTwo f).card) 3200 26837 T H (fun _=> 1)) +
    Fintype.card (GradedSlots wY (weight f-f.WF) 3199 q (T-H) 23633 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 3200 q T 23637 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 3199 q (T-H))) +
    Fintype.card (ExceptionalColumns (Fin (excTwo f).card) 3200 26837 T H (fun _=> 1) (fun _=> 2)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,highG,budget,td]
 obtain ⟨r,rmem,ronto⟩:=enum_finset (regular f)
 obtain ⟨e,emem,eonto⟩:=enum_finset (excTwo f)
 choose L Ln Lb Lf using fun i=> exc_tail f le_rfl (e i) (emem i)
 have facts (j:Fin (regular f).card):=regular_site f (r j) (rmem j)
 have num_full:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 3200 q T)) +
    (∑ j,Fintype.card (B6402RegularSystem.Tests (primaryDepth f (r j)) 3200 1480 23637 (T+3200*H))) +
    Fintype.card (ExceptionalRows (Fin (excTwo f).card) 3200 26837 T H (fun _=> 1)) +
    Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 3199 q (T-mixed q f.F) 23633 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 3200 q T 23637 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 3199 q (T-H))) +
    Fintype.card (ExceptionalColumns (Fin (excTwo f).card) 3200 26837 T H (fun _=> 1) (fun _=> 2)):=by
  have tc:(∑ j,Fintype.card (B6402RegularSystem.Tests (primaryDepth f (r j)) 3200 1480 23637 (T+3200*H))) =
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 9480 3200 1480 23637 (T+3200*H)):=by
   exact sum_test_card48 (fun j=> primaryDepth f (r j)) _ _ _ _ (fun j=> (facts j).2.2.1)
  have gc:Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 3199 q (T-mixed q f.F) 23633 d.natDegree h) =
    Fintype.card (GradedSlots wY (weight f-f.WF) 3199 q (T-H) 23633 d.natDegree h):=
   card_graded_congr (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i∧(1480:ℕ)=1480:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
   (∃ j,r j=i∧1480=missDepth f i)∨(∃ j,e j=i∧1=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(regular_site f i hr).2.2.2.symm⟩
  by_cases he:i∈excTwo f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  ·simp[missDepth,hr,he] at non
 have cd:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=interpolate_cleared
  (J:=23637) (JB:=26837) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 1480 f.k (primaryDepth f) (missDepth f)
  (fun _=> 1480) (fun _=> 1) (fun _=> 3) cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=> (facts j).1) (fun j=> (facts j).2.1)
  L (fun _=> 2) (fun _=> by decide) Ln (fun _=> by decide) Lb Lf num_full
 have rcard:(regular f).card≤2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card≤2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree≤642395727*q:=fun j a=>
  upper_bound_aux hq height (sc j a)
 have hcharge:(excTwo f).card+3*(three f).card≤248399:=by
  rw[excTwo_eq_exceptions,h3]
  have he:count f.k 3=(B6407LabelAlphabet.forced f).card:=by unfold count B6407LabelAlphabet.forced;rfl
  rw[he]
  have ch:=window.charge
  unfold B6407LabelAlphabet.charge at ch
  omega
 have qw:weightedSupportDegree Q wY≤38721042403:=cleaned_weight hi hcharge wt
 have forced (z:K) (hz:z∈S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz;intro i hi';rw[← dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact three_mem f hi'
 have roots: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z hzS
  have pd:(P z).natDegree≤wY:=dz.message ▸ dz.D.hPdeg
  have root:evalContact (evalZContact f.F z) (P z)=0:=by
   rw[← dz.message,← dz.contact];unfold B6407Table4Common.KerD45Data.F;exact dz.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[B6407HybridP64.eval_linePow,← dz.fitSet,dz.fullFits,dz.message,dz.received]
  have many:A≤(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  exact capQ z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root fit
   (uniform_load f (Az z) many (forced z hzS))
 have deficit (z:K) (hz:z∈S \ E):
   (weightedSupportDegree Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(8000:ℤ)*((Az z).card-(A:ℤ))≤235696798:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact cleaned_deficit kcap (forced z hzS) hexc wt ordQ (gap z hzS)
 let cost:=5936200000000000000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 8000 36437 (642395727*q) 38721042403 235696798
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset, ?_,fun _=> ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
