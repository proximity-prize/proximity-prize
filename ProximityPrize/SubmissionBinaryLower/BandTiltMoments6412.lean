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
private theorem sourcePrefix721 : affineMoments 1048575 720 6014 721 = ![260281,124934880,0,131003529328560,70774656719754540,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem sourcePrefix6015 : affineMoments 1048575 720 6014 6015 = ![4074608,12969682376,0,13599683262741960,54767787648070921620,0,0,0] := by
  apply extendPairReceipt 1048575 720 6014 721 2647 0 720 0 721 0 0 (by decide) _ _ sourcePrefix721
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix6735 : affineMoments 1048575 720 6014 6735 = ![4333808,14590849016,62337840,15299597947863840,65407733224608735480,416658660214827540,397357074000,22457304240] := by
  apply extendPairReceipt 1048575 720 6014 6015 360 1 719 2 719 2 (-2) (by decide) _ _ sourcePrefix6015
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem source_moments : affineMoments 1048575 720 6014 6735 = ![4333808,14590849016,62337840,15299597947863840,65407733224608735480,416658660214827540,397357074000,22457304240] := sourcePrefix6735

private theorem cofactorPrefix720 : affineMoments 1048575 719 6010 720 = ![259560,124415760,0,130459193334120,70382734803757740,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactorPrefix6010 : affineMoments 1048575 719 6010 6010 = ![4065715,12930225580,0,13558309857978775,54555526787079028360,0,0,0] := by
  apply extendPairReceipt 1048575 719 6010 720 2645 0 719 0 720 0 0 (by decide) _ _ cofactorPrefix720
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix6011 : affineMoments 1048575 719 6010 6011 = ![4066434,12934546770,0,13562840949524904,54582758647271263650,0,0,0] := by
  rw [show 6011=6010+1 by decide, momentsNext, cofactorPrefix6010]
  decide +kernel

private theorem cofactorPrefix6729 : affineMoments 1048575 719 6010 6729 = ![4324914,14550089491,62077921,15256858534299399,65178432533644405036,414628201878426436,395420676009,22332370799] := by
  apply extendPairReceipt 1048575 719 6010 6011 359 1 719 2 717 2 (-2) (by decide) _ _ cofactorPrefix6011
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix6730 : affineMoments 1048575 719 6010 6730 = ![4324915,14550096220,62078640,15256865590159855,65178480012529413460,414633275042094300,395425514160,22332887760] := by
  rw [show 6730=6729+1 by decide, momentsNext, cofactorPrefix6729]
  decide +kernel

theorem cofactor_moments : affineMoments 1048575 719 6010 6730 = ![4324915,14550096220,62078640,15256865590159855,65178480012529413460,414633275042094300,395425514160,22332887760] := cofactorPrefix6730
end ProximityPrize.SubmissionBinaryLower.B6412TiltCapture
