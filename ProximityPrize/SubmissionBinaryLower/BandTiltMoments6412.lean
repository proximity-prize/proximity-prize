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
private theorem sourcePrefix897 : affineMoments 1048575 896 5988 897 = ![402753,240577792,0,252263737957504,169584297841932064,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem sourcePrefix5989 : affineMoments 1048575 896 5988 5989 = ![4967731,15955515830,0,16730552847183818,67238794088795149676,0,0,0] := by
  apply extendPairReceipt 1048575 896 5988 897 2546 0 896 0 897 0 0 (by decide) _ _ sourcePrefix897
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix6885 : affineMoments 1048575 896 5988 6885 = ![5369139,18479235126,120088192,19376861568212490,83895352887136528460,810462176821690848,772917776512,53829682816] := by
  apply extendPairReceipt 1048575 896 5988 5989 448 1 895 2 895 2 (-2) (by decide) _ _ sourcePrefix5989
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem source_moments : affineMoments 1048575 896 5988 6885 = ![5369139,18479235126,120088192,19376861568212490,83895352887136528460,810462176821690848,772917776512,53829682816] := sourcePrefix6885

private theorem cofactorPrefix896 : affineMoments 1048575 895 5984 896 = ![401856,239774080,0,251420986048960,168829192131876640,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactorPrefix5984 : affineMoments 1048575 895 5984 5984 = ![4958160,15911182960,0,16684066514587360,66995748585310030000,0,0,0] := by
  apply extendPairReceipt 1048575 895 5984 896 2544 0 895 0 896 0 0 (by decide) _ _ cofactorPrefix896
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix5985 : affineMoments 1048575 895 5984 5985 = ![4959055,15916538640,0,16689682346343295,67029353722537545040,0,0,0] := by
  rw [show 5985=5984+1 by decide, momentsNext, cofactorPrefix5984]
  decide +kernel

private theorem cofactorPrefix6879 : affineMoments 1048575 895 5984 6879 = ![5359567,18432888337,119685889,19328263490902910,83625805201188821810,807181909606540610,769789466591,53589106815] := by
  apply extendPairReceipt 1048575 895 5984 5985 447 1 895 2 893 2 (-2) (by decide) _ _ cofactorPrefix5985
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix6880 : affineMoments 1048575 895 5984 6880 = ![5359568,18432895216,119686784,19328270704049440,83625854820423801680,807188365372684960,769795623296,53589907840] := by
  rw [show 6880=6879+1 by decide, momentsNext, cofactorPrefix6879]
  decide +kernel

theorem cofactor_moments : affineMoments 1048575 895 5984 6880 = ![5359568,18432895216,119686784,19328270704049440,83625854820423801680,807188365372684960,769795623296,53589907840] := cofactorPrefix6880

end ProximityPrize.SubmissionBinaryLower.B6412TiltCapture
