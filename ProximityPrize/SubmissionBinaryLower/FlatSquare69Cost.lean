import ProximityPrize.SubmissionBinaryLower.GateShort41B
import ProximityPrize.SubmissionBinaryLower.ThinGraded69
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B64FlatSquare69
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
private theorem source_prefix0:affineMoments 1048575 3288 20230 3289 = ![5410405,11859607760,0,12435682277138120,30669501415991888450,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem source_prefix1:affineMoments 1048575 3288 20230 20231 = ![61124172,667025655032,0,699426328715868896,9506701925108514143798,0,0,0]:=by
 apply extendPairReceipt 1048575 3288 20230 3289 8471 0 3288 0 3289 0 0 (by decide) _ _ source_prefix0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem source_moments:affineMoments 1048575 3288 20230 23519 = ![66529644,782305454736,5927101144,820305832841695524,12088042965372587907356,135948671798601079118,129650894227016,9745638083896]:=by
 apply extendPairReceipt 1048575 3288 20230 20231 1644 1 3287 2 3287 2 (-2) (by decide) _ _ source_prefix1
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactor_prefix0:affineMoments 1048575 3287 20226 3288 = ![5407116,11848793528,0,12424342749225836,30632217048216298658,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofactor_prefix1:affineMoments 1048575 3287 20226 20226 = ![61090791,666493922900,0,698868767778269675,9496767873626719557410,0,0,0]:=by
 apply extendPairReceipt 1048575 3287 20226 3288 8469 0 3287 0 3288 0 0 (by decide) _ _ cofactor_prefix0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactor_prefix2:affineMoments 1048575 3287 20226 20227 = ![61094078,666560405762,0,698938480039890784,9498177873830268108044,0,0,0]:=by
 rw[show (20227:ℕ)=20226+1 by decide,momentsNext,cofactor_prefix1]
 decide +kernel
private theorem cofactor_prefix3:affineMoments 1048575 3287 20226 23513 = ![66496262,781746671731,5921692385,819719907040349087,12076899680890290914228,135796664548753169706,129505928661721,9733778482711]:=by
 apply extendPairReceipt 1048575 3287 20226 20227 1643 1 3287 2 3285 2 (-2) (by decide) _ _ cofactor_prefix2
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem cofactor_moments:affineMoments 1048575 3287 20226 23514 = ![66496263,781746695244,5921695672,819719931695489775,12076900260606613911172,135796745590200611162,129506005948952,9733789287080]:=by
 rw[show (23514:ℕ)=23513+1 by decide,momentsNext,cofactor_prefix3]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,995,9615721541,240,141,428424,10216737711,(if q=1 then 19830362100 else 34553472697),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  Binary6407NativeCaps.allowance 6991 33393 36059137128 260409600 q (580919026*q)
   (5939900000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem local_6991_3288:rankKerD 6991 3288=128868654080∧localMoment 6991 3288=753978281657102:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6990_3287:rankKerD 6990 3287=128796793591∧localMoment 6990 3287=753423247361660:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6991_3287:rankKerD 6991 3287=128837355588∧localMoment 6991 3287=753744553882238:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6989_3287:rankKerD 6989 3287=128756238169∧localMoment 6989 3287=753102032759582:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8376_3288:rankKerD 8376 3288=191374468600∧localMoment 8376 3288=1293210936552242:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8374_3287:rankKerD 8374 3287=191227109139∧localMoment 8374 3287=1291890871210612:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8343_3288:rankKerD 8343 3288=189738440668∧localMoment 8343 3288=1278043644228190:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8340_3287:rankKerD 8340 3287=189542520166∧localMoment 8340 3287=1276278057195710:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.B64FlatSquare69
