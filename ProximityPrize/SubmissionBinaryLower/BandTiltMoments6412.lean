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
private theorem sourcePrefix897 : affineMoments 1048575 896 6000 897 = ![402753,240577792,0,252263737957504,169584297841932064,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem sourcePrefix6001 : affineMoments 1048575 896 6000 6001 = ![4978489,16020004664,0,16798174221478472,67644150570288289616,0,0,0] := by
  apply extendPairReceipt 1048575 896 6000 897 2552 0 896 0 897 0 0 (by decide) _ _ sourcePrefix897
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix6897 : affineMoments 1048575 896 6000 6897 = ![5379897,18548540856,120088192,19449533819230344,84364281391332329264,811973234532807648,774358834816,53829682816] := by
  apply extendPairReceipt 1048575 896 6000 6001 448 1 895 2 895 2 (-2) (by decide) _ _ sourcePrefix6001
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem source_moments : affineMoments 1048575 896 6000 6897 = ![5379897,18548540856,120088192,19449533819230344,84364281391332329264,811973234532807648,774358834816,53829682816] := sourcePrefix6897
#print axioms source_moments

private theorem cofactorPrefix896 : affineMoments 1048575 895 5996 896 = ![401856,239774080,0,251420986048960,168829192131876640,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactorPrefix5996 : affineMoments 1048575 895 5996 5996 = ![4968906,15975546130,0,16751556120763960,67399977734622937390,0,0,0] := by
  apply extendPairReceipt 1048575 895 5996 896 2550 0 895 0 896 0 0 (by decide) _ _ cofactorPrefix896
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix5997 : affineMoments 1048575 895 5996 5997 = ![4969801,15980912550,0,16757183214215395,67433717786957741650,0,0,0] := by
  rw [show 5997=5996+1 by decide, momentsNext, cofactorPrefix5996]
  decide +kernel

private theorem cofactorPrefix6891 : affineMoments 1048575 895 5996 6891 = ![5370313,18502068391,119685889,19400803961219810,84093555691175452700,808687905179238710,771225697259,53589106815] := by
  apply extendPairReceipt 1048575 895 5996 5997 447 1 895 2 893 2 (-2) (by decide) _ _ cofactorPrefix5997
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix6892 : affineMoments 1048575 895 5996 6892 = ![5370314,18502075282,119686784,19400811186949240,84093605483676954830,808694372207078560,771231864704,53589907840] := by
  rw [show 6892=6891+1 by decide, momentsNext, cofactorPrefix6891]
  decide +kernel

theorem cofactor_moments : affineMoments 1048575 895 5996 6892 = ![5370314,18502075282,119686784,19400811186949240,84093605483676954830,808694372207078560,771231864704,53589907840] := cofactorPrefix6892
#print axioms cofactor_moments

end ProximityPrize.SubmissionBinaryLower.B6412TiltCapture
