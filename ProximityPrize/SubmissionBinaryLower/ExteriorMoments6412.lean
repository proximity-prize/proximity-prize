import ProximityPrize.SubmissionBinaryLower.GradedShearAffineMoments6407
import ProximityPrize.SubmissionBinaryLower.LocalMoments
import ProximityPrize.SubmissionBinaryLower.OrderProfile
import ProximityPrize.SubmissionBinaryLower.B6410AffineMomentRanges
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid

open B6407GradedShear B6402LocalMoments B6401ContactKerD
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

open B6407HomogeneousShear (cut)
open B6407TotalDegree (diagonalTop)

private theorem sourcePrefix3555 : affineMoments 1048575 3554 14200 3555 = ![6320790,14976058440,0,15703512990693780,41861639754941944035,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem sourcePrefix14201 : affineMoments 1048575 3554 14200 14201 = ![44161997,350911376244,0,367956821622657212,3543752934242807182644,0,0,0] := by
  apply extendPairReceipt 1048575 3554 14200 3555 5323 0 3554 0 3555 0 0 (by decide) _ _ sourcePrefix3555
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel
private theorem sourcePrefix17755 : affineMoments 1048575 3554 14200 17755 = ![50477455,448075751335,7484871491,469840941270276790,5115904049534523875770,125396616295518685526,119587665398765,13302490226565] := by
  apply extendPairReceipt 1048575 3554 14200 14201 1777 1 3553 2 3553 2 (-2) (by decide) _ _ sourcePrefix14201
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel
theorem source6412 : affineMoments 1048575 3554 14200 17755 = ![50477455,448075751335,7484871491,469840941270276790,5115904049534523875770,125396616295518685526,119587665398765,13302490226565] := sourcePrefix17755

private theorem cofactorPrefix3554 : affineMoments 1048575 3553 14196 3554 = ![6317235,14963423970,0,15690264807630765,41814555712335988725,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofactorPrefix14196 : affineMoments 1048575 3553 14196 14196 = ![44133582,350564598082,0,367593198780833476,3539012108292032687788,0,0,0] := by
  apply extendPairReceipt 1048575 3553 14196 3554 5321 0 3553 0 3554 0 0 (by decide) _ _ cofactorPrefix3554
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel
private theorem cofactorPrefix14197 : affineMoments 1048575 3553 14196 14197 = ![44137135,350615036470,0,367646087207220448,3539762912393022142300,0,0,0] := by
  rw [show 14197=14196+1 by decide, momentsNext, cofactorPrefix14196]
  decide +kernel
private theorem cofactorPrefix17749 : affineMoments 1048575 3553 14196 17749 = ![50449039,447697378134,7478552480,469444188666752640,5110144217635998651572,125255456923457511640,119453045181312,13287514175232] := by
  apply extendPairReceipt 1048575 3553 14196 14197 1776 1 3553 2 3551 2 (-2) (by decide) _ _ cofactorPrefix14197
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel
private theorem cofactorPrefix17750 : affineMoments 1048575 3553 14196 17750 = ![50449040,447697395883,7478556033,469444207277906762,5110144547965373162950,125255523048888107106,119453108243509,13287526799041] := by
  rw [show 17750=17749+1 by decide, momentsNext, cofactorPrefix17749]
  decide +kernel
theorem cofactor6412 : affineMoments 1048575 3553 14196 17750 = ![50449040,447697395883,7478556033,469444207277906762,5110144547965373162950,125255523048888107106,119453108243509,13287526799041] := cofactorPrefix17750

theorem local_4734_3553 : rankKerD 4734 3553 = 57239876165 ∧ localMoment 4734 3553 = 257999339878960 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_4735_3553 : rankKerD 4735 3553 = 57267214129 ∧ localMoment 4735 3553 = 258158653080071 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_4735_3554 : rankKerD 4735 3554 = 57279124580 ∧ localMoment 4735 3554 = 258236918480325 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5167_3553 : rankKerD 5167 3553 = 69741918073 ∧ localMoment 5167 3553 = 333467689538327 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5169_3554 : rankKerD 5169 3554 = 69817422555 ∧ localMoment 5169 3554 = 333946898788315 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5934_3553 : rankKerD 5934 3553 = 95158208765 ∧ localMoment 5934 3553 = 501676571643760 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5935_3553 : rankKerD 5935 3553 = 95194075129 ∧ localMoment 5935 3553 = 501926874344471 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5937_3554 : rankKerD 5937 3554 = 95286296667 ∧ localMoment 5937 3554 = 502574740796123 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
