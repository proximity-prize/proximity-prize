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
private theorem sourcePrefix721 : affineMoments 1048575 720 5950 721 = ![260281,124934880,0,131003529328560,70774656719754540,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem sourcePrefix5951 : affineMoments 1048575 720 5950 5951 = ![4028496,12693817320,0,13310418078235560,53037242081309197140,0,0,0] := by
  apply extendPairReceipt 1048575 720 5950 721 2615 0 720 0 721 0 0 (by decide) _ _ sourcePrefix721
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix6671 : affineMoments 1048575 720 5950 6671 = ![4287696,14298395160,62337840,14992938162397440,63460711824650218680,412475242577835540,393367452240,22457304240] := by
  apply extendPairReceipt 1048575 720 5950 5951 360 1 719 2 719 2 (-2) (by decide) _ _ sourcePrefix5951
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem source_moments : affineMoments 1048575 720 5950 6671 = ![4287696,14298395160,62337840,14992938162397440,63460711824650218680,412475242577835540,393367452240,22457304240] := sourcePrefix6671

private theorem cofactorPrefix720 : affineMoments 1048575 719 5946 720 = ![259560,124415760,0,130459193334120,70382734803757740,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactorPrefix5946 : affineMoments 1048575 719 5946 5946 = ![4019667,12654973644,0,13269687575730327,52830270517471507944,0,0,0] := by
  apply extendPairReceipt 1048575 719 5946 720 2613 0 719 0 720 0 0 (by decide) _ _ cofactorPrefix720
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix5947 : affineMoments 1048575 719 5946 5947 = ![4020386,12659248818,0,13274170416049256,52856925486007859778,0,0,0] := by
  rw [show 5947=5946+1 by decide, momentsNext, cofactorPrefix5946]
  decide +kernel

private theorem cofactorPrefix6665 : affineMoments 1048575 719 5946 6665 = ![4278866,14258248819,62077921,14950841718199751,63236875275688324684,410462227093621636,391447689065,22332370799] := by
  apply extendPairReceipt 1048575 719 5946 5947 359 1 719 2 717 2 (-2) (by decide) _ _ cofactorPrefix5947
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix6666 : affineMoments 1048575 719 5946 6666 = ![4278867,14258255484,62078640,14950848706951407,63236921855718111924,410467252006062300,391452481200,22332887760] := by
  rw [show 6666=6665+1 by decide, momentsNext, cofactorPrefix6665]
  decide +kernel

theorem cofactor_moments : affineMoments 1048575 719 5946 6666 = ![4278867,14258255484,62078640,14950848706951407,63236921855718111924,410467252006062300,391452481200,22332887760] := cofactorPrefix6666
end ProximityPrize.SubmissionBinaryLower.B6412TiltCapture
