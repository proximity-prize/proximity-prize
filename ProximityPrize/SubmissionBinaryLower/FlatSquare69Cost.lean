import ProximityPrize.SubmissionBinaryLower.GateShort41B
import ProximityPrize.SubmissionBinaryLower.ThinGraded69
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
set_option Elab.async false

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
private theorem sourcePrefix3289:affineMoments 1048575 3288 20241 3289 = ![5410405,11859607760,0,12435682277138120,30669501415991888450,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem sourcePrefix20241:affineMoments 1048575 3288 20241 20241 = ![61157057,667691099452,0,700124097044515676,9520821616460371859018,0,0,0]:=by
 apply extendPairReceipt 1048575 3288 20241 3289 8476 0 3288 0 3289 0 0 (by decide) _ _ sourcePrefix3289
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem sourcePrefix20242:affineMoments 1048575 3288 20241 20242 = ![61160345,667757651860,0,700193882230330448,9522234138406448659070,0,0,0]:=by
 rw[show (20242:ℕ)=20241+1 by decide,momentsNext,sourcePrefix20241]
 decide +kernel
theorem source_moments:affineMoments 1048575 3288 20241 23530 = ![66565817,783096910112,5927099500,821135733103126176,12106235138269853972908,136016996347146983390,129716053656280,9745632676780]:=by
 apply extendPairReceipt 1048575 3288 20241 20242 1644 1 3288 2 3286 2 (-2) (by decide) _ _ sourcePrefix20242
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix3288:affineMoments 1048575 3287 20237 3288 = ![5407116,11848793528,0,12424342749225836,30632217048216298658,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofactorPrefix20238:affineMoments 1048575 3287 20237 20238 = ![61130241,667292055578,0,699705669686277311,9513699655135166985308,0,0,0]:=by
 apply extendPairReceipt 1048575 3287 20237 3288 8475 0 3287 0 3288 0 0 (by decide) _ _ cofactorPrefix3288
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix23524:affineMoments 1048575 3287 20237 23524 = ![66532425,782537747214,5921694028,820549408955510139,12095079414527250556734,135865007800618831190,129571105927888,9733783883252]:=by
 apply extendPairReceipt 1048575 3287 20237 20238 1643 1 3286 2 3286 2 (-2) (by decide) _ _ cofactorPrefix20238
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem cofactor_moments:affineMoments 1048575 3287 20237 23525 = ![66532425,782537747214,5921694028,820549408955510139,12095079414527250556734,135865007800618831190,129571105927888,9733783883252]:=by
 rw[show (23525:ℕ)=23524+1 by decide,momentsNext,cofactorPrefix23524]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,999,10990514528,210,136,428429,10255245794,(if q=1 then 21243663170 else 37360820802),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  Binary6407NativeCaps.allowance 6991 33393 36062850520 261396000 q (579093789*q)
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
