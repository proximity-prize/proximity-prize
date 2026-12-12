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
private theorem sourcePrefix1856 : affineMoments 1048575 1855 14138 1856 = ![1723296,2131142720,0,2234661912052640,3109532050621248560,0,0,0] := 
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem sourcePrefix14138 : affineMoments 1048575 1855 14138 14138 = ![24512547,184365391412,0,193320918102932015,1831521508939601825420,0,0,0] := by
  apply extendPairReceipt 1048575 1855 14138 1856 6141 0 1855 0 1856 0 0 (by decide) _ _ sourcePrefix1856
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix14139 : affineMoments 1048575 1855 14138 14139 = ![24514402,184391617402,0,193348418018676680,1831910302748399899190,0,0,0] := by
  rw [show 14139=14138+1 by decide, momentsNext, sourcePrefix14138]
  decide +kernel

private theorem sourcePrefix15993 : affineMoments 1048575 1855 14138 15993 = ![26234914,209780925307,1064709249,219971009427462215,2225120315097570078260,16819815011760285240,16040642293497,987782931135] := by
  apply extendPairReceipt 1048575 1855 14138 14139 927 1 1855 2 1853 2 (-2) (by decide) _ _ sourcePrefix14139
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix15994 : affineMoments 1048575 1855 14138 15994 = ![26234915,209780941300,1064711104,219971026197320335,2225120583297910991420,16819846119847097840,16040671960512,987786372160] := by
  rw [show 15994=15993+1 by decide, momentsNext, sourcePrefix15993]
  decide +kernel

theorem source_moments : affineMoments 1048575 1855 14138 15994 = ![26234915,209780941300,1064711104,219971026197320335,2225120583297910991420,16819846119847097840,16040671960512,987786372160] := sourcePrefix15994

private theorem cofactorPrefix1855 : affineMoments 1048575 1854 14134 1855 = ![1721440,2127699840,0,2231051795878080,3102835285117439760,0,0,0] := 
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactorPrefix14135 : affineMoments 1048575 1854 14134 14135 = ![24494700,184188529980,0,193135465654808340,1829370365242739997300,0,0,0] := by
  apply extendPairReceipt 1048575 1854 14134 1855 6140 0 1854 0 1855 0 0 (by decide) _ _ cofactorPrefix1855
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix15989 : affineMoments 1048575 1854 14134 15989 = ![26213358,209543032743,1062990591,219721561265259468,2221925890986792896103,16787650385936655651,16009967683659,985658670465] := by
  apply extendPairReceipt 1048575 1854 14134 14135 927 1 1853 2 1853 2 (-2) (by decide) _ _ cofactorPrefix14135
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem cofactor_moments : affineMoments 1048575 1854 14134 15989 = ![26213358,209543032743,1062990591,219721561265259468,2221925890986792896103,16787650385936655651,16009967683659,985658670465] := cofactorPrefix15989

end ProximityPrize.SubmissionBinaryLower.B6412TiltCapture
