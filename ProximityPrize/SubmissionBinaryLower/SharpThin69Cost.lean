import ProximityPrize.SubmissionBinaryLower.GateShort41B
import ProximityPrize.SubmissionBinaryLower.ThinGraded69
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B64SharpThin69
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem B6402ExceptionalSupport B6402LocalMoments
open B6407NativeLabelAssembly B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407MixedGradedShear B6407Table4Common B6407IntFarkas
open B6407TotalDegree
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
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
open B6430StrongFourthGates (moments_eq_affineMoments)
private theorem source_prefix0:affineMoments 1048575 2820 16493 2821 = ![3980431,7483210280,0,7846703477745860,16597739531301930365,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem source_prefix1:affineMoments 1048575 2820 16493 16493 = ![42542307,379855969292,0,398307414896147360,4416936521771957041805,0,0,0]:=by
 apply extendPairReceipt 1048575 2820 16493 2821 6836 0 2820 0 2821 0 0 (by decide) _ _ source_prefix0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem source_prefix2:affineMoments 1048575 2820 16493 16494 = ![42545127,379902479552,0,398356184388052070,4417740877001941423835,0,0,0]:=by
 rw[show (16494:ℕ)=16493+1 by decide,momentsNext,source_prefix1]
 decide +kernel
theorem source_moments:affineMoments 1048575 2820 16493 19314 = ![46521327,449221561782,3739615630,471042433562117850,5686758607838861130690,70203423209052797315,66951273030420,5273792444830]:=by
 apply extendPairReceipt 1048575 2820 16493 16494 1410 1 2820 2 2818 2 (-2) (by decide) _ _ source_prefix2
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactor_prefix0:affineMoments 1048575 2819 16489 2820 = ![3977610,7475255060,0,7838361836911970,16574216104150360565,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofactor_prefix1:affineMoments 1048575 2819 16489 16490 = ![42520175,379584452270,0,398022708985276285,4412964329492258364425,0,0,0]:=by
 apply extendPairReceipt 1048575 2819 16489 2820 6835 0 2819 0 2820 0 0 (by decide) _ _ cofactor_prefix0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactor_prefix2:affineMoments 1048575 2819 16489 19308 = ![46493555,448837154520,3735639430,470639353779764555,5680451336981613258170,70111151473037809715,66863275751040,5266317189770]:=by
 apply extendPairReceipt 1048575 2819 16489 16490 1409 1 2818 2 2818 2 (-2) (by decide) _ _ cofactor_prefix1
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem cofactor_moments:affineMoments 1048575 2819 16489 19309 = ![46493555,448837154520,3735639430,470639353779764555,5680451336981613258170,70111151473037809715,66863275751040,5266317189770]:=by
 rw[show (19309:ℕ)=19308+1 by decide,momentsNext,cofactor_prefix2]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1183,7993714279,240,123,428442,12150660680,(if q=1 then 20142277807 else 34210331025),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  Binary6407NativeCaps.allowance 5552 27783 29976501000 309808000 q (488470012*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem local_5552_2820:rankKerD 5552 2820=68610673858∧localMoment 5552 2820=324453140521237:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5551_2819:rankKerD 5551 2819=68564192514∧localMoment 5551 2819=324161505538235:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5552_2819:rankKerD 5552 2819=68591525452∧localMoment 5552 2819=324335298711153:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5550_2819:rankKerD 5550 2819=68536865215∧localMoment 5550 2819=323987774969495:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6903_2820:rankKerD 6903 2820=110700454696∧localMoment 6903 2820=621173080443643:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6901_2819:rankKerD 6901 2819=110598391239∧localMoment 6901 2819=620412770697335:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6840_2820:rankKerD 6840 2820=108508852150∧localMoment 6840 2820=604392411273805:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6838_2819:rankKerD 6838 2819=108408187419∧localMoment 6838 2819=603647814326207:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8246_2820:rankKerD 8246 2820=162745686691∧localMoment 8246 2820=1056967471578375:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8243_2819:rankKerD 8243 2819=162569404564∧localMoment 8243 2819=1055440024625547:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.B64SharpThin69
