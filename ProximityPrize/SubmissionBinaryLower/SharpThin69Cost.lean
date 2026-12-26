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
private theorem sourcePrefix2821:affineMoments 1048575 2820 16525 2821 = ![3980431,7483210280,0,7846703477745860,16597739531301930365,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem sourcePrefix16525:affineMoments 1048575 2820 16525 16525 = ![42632563,381345960476,0,399869782274671760,4442728871846886068045,0,0,0]:=by
 apply extendPairReceipt 1048575 2820 16525 2821 6852 0 2820 0 2821 0 0 (by decide) _ _ sourcePrefix2821
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem sourcePrefix16526:affineMoments 1048575 2820 16525 16526 = ![42635383,381392560976,0,399918646389984470,4443536351352428600795,0,0,0]:=by
 rw[show (16526:ℕ)=16525+1 by decide,momentsNext,sourcePrefix16525]
 decide +kernel
theorem source_moments:affineMoments 1048575 2820 16525 19346 = ![46611583,450838881606,3739615630,472738314569330250,5717210271783865684610,70328903767748069315,67070940730580,5273792444830]:=by
 apply extendPairReceipt 1048575 2820 16525 16526 1410 1 2820 2 2818 2 (-2) (by decide) _ _ sourcePrefix16526
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix2820:affineMoments 1048575 2819 16521 2820 = ![3977610,7475255060,0,7838361836911970,16574216104150360565,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofactorPrefix16522:affineMoments 1048575 2819 16521 16522 = ![42610399,381073644510,0,399584238611186109,4438738164936386254905,0,0,0]:=by
 apply extendPairReceipt 1048575 2819 16521 2820 6851 0 2819 0 2820 0 0 (by decide) _ _ cofactorPrefix2820
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix19340:affineMoments 1048575 2819 16521 19340 = ![46583779,450453494920,3735639430,472334207787546379,5710876904311762077290,70236498612727801715,66982816212800,5266317189770]:=by
 apply extendPairReceipt 1048575 2819 16521 16522 1409 1 2818 2 2818 2 (-2) (by decide) _ _ cofactorPrefix16522
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem cofactor_moments:affineMoments 1048575 2819 16521 19341 = ![46583779,450453494920,3735639430,472334207787546379,5710876904311762077290,70236498612727801715,66982816212800,5266317189770]:=by
 rw[show (19341:ℕ)=19340+1 by decide,momentsNext,cofactorPrefix19340]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1046,9572743906,200,130,428675,10735708139,(if q=1 then 20306354893 else 35245961350),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  Binary6407NativeCaps.allowance 5552 27805 29914882960 273823000 q (552852064*q)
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
