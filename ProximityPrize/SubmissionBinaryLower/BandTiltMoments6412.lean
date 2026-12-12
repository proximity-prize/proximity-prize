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
private theorem sourcePrefix897 : affineMoments 1048575 896 5984 897 = ![402753,240577792,0,252263737957504,169584297841932064,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem sourcePrefix5991 : affineMoments 1048575 896 5984 5985 = ![4964145,15934048240,0,16708042470605200,67104035708429722240,0,0,0] := by
  apply extendPairReceipt 1048575 896 5984 897 2544 0 896 0 897 0 0 (by decide) _ _ sourcePrefix897
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix6887 : affineMoments 1048575 896 5984 6881 = ![5365553,18456161904,120088192,19352667566059472,83739430770546071136,809958490917985248,772437423744,53829682816] := by
  apply extendPairReceipt 1048575 896 5984 5985 448 1 895 2 895 2 (-2) (by decide) _ _ sourcePrefix5991
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem source_moments : affineMoments 1048575 896 5984 6881 = ![5365553,18456161904,120088192,19352667566059472,83739430770546071136,809958490917985248,772437423744,53829682816] := sourcePrefix6887

private theorem cofactorPrefix896 : affineMoments 1048575 895 5980 896 = ![401856,239774080,0,251420986048960,168829192131876640,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactorPrefix5986 : affineMoments 1048575 895 5980 5980 = ![4954578,15889757226,0,16661600027160360,66861365279798384470,0,0,0] := by
  apply extendPairReceipt 1048575 895 5980 896 2542 0 895 0 896 0 0 (by decide) _ _ cofactorPrefix896
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix5987 : affineMoments 1048575 895 5980 5981 = ![4955473,15895109326,0,16667212105017795,66894925505385845770,0,0,0] := by
  rw [show 5981=5980+1 by decide, momentsNext, cofactorPrefix5986]
  decide +kernel

private theorem cofactorPrefix6881 : affineMoments 1048575 895 5980 6875 = ![5355985,18409856975,119685889,19304113382095810,83470275053394683380,806679911082307910,769310723035,53589106815] := by
  apply extendPairReceipt 1048575 895 5980 5981 447 1 895 2 893 2 (-2) (by decide) _ _ cofactorPrefix5987
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix6882 : affineMoments 1048575 895 5980 6876 = ![5355986,18409863850,119686784,19304120591048040,83470324614941264630,806686363094553760,769316876160,53589907840] := by
  rw [show 6876=6875+1 by decide, momentsNext, cofactorPrefix6881]
  decide +kernel

theorem cofactor_moments : affineMoments 1048575 895 5980 6876 = ![5355986,18409863850,119686784,19304120591048040,83470324614941264630,806686363094553760,769316876160,53589907840] := cofactorPrefix6882

end ProximityPrize.SubmissionBinaryLower.B6412TiltCapture
