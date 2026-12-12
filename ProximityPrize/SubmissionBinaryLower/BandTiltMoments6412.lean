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
private theorem sourcePrefix921 : affineMoments 1048575 920 6052 921 = ![424581,260409680,0,273058950001160,188478940238300690,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem sourcePrefix6053 : affineMoments 1048575 920 6052 6053 = ![5148587,16730657882,0,17543347286550910,71273156885646254030,0,0,0] := by
  apply extendPairReceipt 1048575 920 6052 921 2566 0 920 0 921 0 0 (by decide) _ _ sourcePrefix921
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix6973 : affineMoments 1048575 920 6052 6973 = ![5571787,19421857522,129993240,20365271689501090,89239113018741053580,887669646440310190,846548636120,59829547640] := by
  apply extendPairReceipt 1048575 920 6052 6053 460 1 919 2 919 2 (-2) (by decide) _ _ sourcePrefix6053
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem source_moments : affineMoments 1048575 920 6052 6973 = ![5571787,19421857522,129993240,20365271689501090,89239113018741053580,887669646440310190,846548636120,59829547640] := sourcePrefix6973

private theorem cofactorPrefix920 : affineMoments 1048575 919 6048 920 = ![423660,259562360,0,272170471855820,187661540344587890,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactorPrefix6048 : affineMoments 1048575 919 6048 6048 = ![5138856,16684948908,0,17495418005970516,71019477381371013198,0,0,0] := by
  apply extendPairReceipt 1048575 919 6048 920 2564 0 919 0 920 0 0 (by decide) _ _ cofactorPrefix920
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix6049 : affineMoments 1048575 919 6048 6049 = ![5139775,16690507020,0,17501246102839095,71054725711232178990,0,0,0] := by
  rw [show 6049=6048+1 by decide, momentsNext, cofactorPrefix6048]
  decide +kernel

private theorem cofactorPrefix6967 : affineMoments 1048575 919 6048 6967 = ![5562055,19374025581,129569121,20315116319222790,88957174468882234986,884161688961468636,843203183607,59569139799] := by
  apply extendPairReceipt 1048575 919 6048 6049 459 1 919 2 917 2 (-2) (by decide) _ _ cofactorPrefix6049
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix6968 : affineMoments 1048575 919 6048 6968 = ![5562056,19374032548,129570040,20315123624643896,88957225365751080488,884168402643465050,843209586280,59569984360] := by
  rw [show 6968=6967+1 by decide, momentsNext, cofactorPrefix6967]
  decide +kernel

theorem cofactor_moments : affineMoments 1048575 919 6048 6968 = ![5562056,19374032548,129570040,20315123624643896,88957225365751080488,884168402643465050,843209586280,59569984360] := cofactorPrefix6968

end ProximityPrize.SubmissionBinaryLower.B6412TiltCapture
