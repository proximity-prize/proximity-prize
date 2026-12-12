import ProximityPrize.SubmissionBinaryLower.GradedShearAffineMoments6407
import ProximityPrize.SubmissionBinaryLower.BetaMarkedProfile6407
import ProximityPrize.SubmissionBinaryLower.BetaMarkedRows6407
import ProximityPrize.SubmissionBinaryLower.BetaMarkedCapture6407
import ProximityPrize.SubmissionBinaryLower.NativeDenominatorProtocol6407
import ProximityPrize.SubmissionBinaryLower.H16TotalNativeFailure6407
import ProximityPrize.SubmissionBinaryLower.B6410AffineMomentRanges

set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6412TiltCapture
open B6407GradedShear
open scoped BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 2500000

open B6407HomogeneousShear (cut)
open B6407TotalDegree (diagonalTop)
private theorem sourcePrefix897 : affineMoments 1048575 896 5990 897 = ![402753,240577792,0,252263737957504,169584297841932064,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem sourcePrefix5991 : affineMoments 1048575 896 5990 5991 = ![4969524,15966255004,0,16741813675758052,67306240825150767496,0,0,0] := by
  apply extendPairReceipt 1048575 896 5990 897 2547 0 896 0 897 0 0 (by decide) _ _ sourcePrefix897
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix6887 : affineMoments 1048575 896 5990 6887 = ![5370932,18490777116,120088192,19388964209573924,83973386542481384424,810714019773543648,773157952896,53829682816] := by
  apply extendPairReceipt 1048575 896 5990 5991 448 1 895 2 895 2 (-2) (by decide) _ _ sourcePrefix5991
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem source_moments : affineMoments 1048575 896 5990 6887 = ![5370932,18490777116,120088192,19388964209573924,83973386542481384424,810714019773543648,773157952896,53829682816] := sourcePrefix6887

private theorem cofactorPrefix896 : affineMoments 1048575 895 5986 896 = ![401856,239774080,0,251420986048960,168829192131876640,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactorPrefix5986 : affineMoments 1048575 895 5986 5986 = ![4959951,15921901200,0,16695305392294335,67063007652554519440,0,0,0] := by
  apply extendPairReceipt 1048575 895 5986 896 2545 0 895 0 896 0 0 (by decide) _ _ cofactorPrefix896
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix5987 : affineMoments 1048575 895 5986 5987 = ![4960846,15927258670,0,16700923100999520,67096635256863756850,0,0,0] := by
  rw [show 5987=5986+1 by decide, momentsNext, cofactorPrefix5986]
  decide +kernel

private theorem cofactorPrefix6881 : affineMoments 1048575 895 5986 6881 = ![5361358,18444409391,119685889,19340344179299935,83703642740438698000,807432908868656960,770028838369,53589106815] := by
  apply extendPairReceipt 1048575 895 5986 5987 447 1 895 2 893 2 (-2) (by decide) _ _ cofactorPrefix5987
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix6882 : affineMoments 1048575 895 5986 6882 = ![5361359,18444416272,119686784,19340351394543615,83703692388530460080,807439366511750560,770034996864,53589907840] := by
  rw [show 6882=6881+1 by decide, momentsNext, cofactorPrefix6881]
  decide +kernel

theorem cofactor_moments : affineMoments 1048575 895 5986 6882 = ![5361359,18444416272,119686784,19340351394543615,83703692388530460080,807439366511750560,770034996864,53589907840] := cofactorPrefix6882

end ProximityPrize.SubmissionBinaryLower.B6412TiltCapture
