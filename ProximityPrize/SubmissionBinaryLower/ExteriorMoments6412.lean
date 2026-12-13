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

private theorem sourcePrefix3201 : affineMoments 1048575 3200 18100 3201 = ![5124801,10932908800,0,11463969378505600,27516392500758066400,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem sourcePrefix18101 : affineMoments 1048575 3200 18100 18101 = ![52812251,518828098750,0,544030091892326850,6624725143506722443900,0,0,0] := by
  apply extendPairReceipt 1048575 3200 18100 3201 7450 0 3200 0 3201 0 0 (by decide) _ _ sourcePrefix3201
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel
private theorem sourcePrefix21301 : affineMoments 1048575 3200 18100 21301 = ![57932251,616963993150,5463894400,646932926440139650,8600135140537795430300,112868691715661306400,107640087574400,8743598934400] := by
  apply extendPairReceipt 1048575 3200 18100 18101 1600 1 3199 2 3199 2 (-2) (by decide) _ _ sourcePrefix18101
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel
theorem source6412 : affineMoments 1048575 3200 18100 21301 = ![57932251,616963993150,5463894400,646932926440139650,8600135140537795430300,112868691715661306400,107640087574400,8743598934400] := sourcePrefix21301

private theorem cofactorPrefix3200 : affineMoments 1048575 3199 18096 3200 = ![5121600,10922665600,0,11453228620187200,27482022074139186400,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofactorPrefix18096 : affineMoments 1048575 3199 18096 18096 = ![52781352,518379878744,0,543560099672796752,6617169517138043516744,0,0,0] := by
  apply extendPairReceipt 1048575 3199 18096 3200 7448 0 3199 0 3200 0 0 (by decide) _ _ cofactorPrefix3200
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel
private theorem cofactorPrefix18097 : affineMoments 1048575 3199 18096 18097 = ![52784551,518437767848,0,543620800734908351,6618267963558015012248,0,0,0] := by
  rw [show 18097=18096+1 by decide, momentsNext, cofactorPrefix18096]
  decide +kernel
private theorem cofactorPrefix21295 : affineMoments 1048575 3199 18096 21295 = ![57901351,616490151849,5458771201,646436068376328126,8591550144580131966874,112737097782984706226,107514589685295,8732666031999] := by
  apply extendPairReceipt 1048575 3199 18096 18097 1599 1 3199 2 3197 2 (-2) (by decide) _ _ cofactorPrefix18097
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel
private theorem cofactorPrefix21296 : affineMoments 1048575 3199 18096 21296 = ![57901352,616490173144,5458774400,646436090705729552,8591550620084735333544,112737169214739868000,107514657808000,8732676265600] := by
  rw [show 21296=21295+1 by decide, momentsNext, cofactorPrefix21295]
  decide +kernel
theorem cofactor6412 : affineMoments 1048575 3199 18096 21296 = ![57901352,616490173144,5458774400,646436090705729552,8591550620084735333544,112737169214739868000,107514657808000,8732676265600] := cofactorPrefix21296

theorem local_6139_3199 : rankKerD 6139 3199 = 94634582070 ∧ localMoment 6139 3199 = 497888423021640 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6140_3199 : rankKerD 6140 3199 = 94668753530 ∧ localMoment 6140 3199 = 498129628590580 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6140_3200 : rankKerD 6140 3200 = 94691929670 ∧ localMoment 6140 3200 = 498289421478220 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6688_3199 : rankKerD 6688 3199 = 114357289584 ∧ localMoment 6688 3199 = 642481732702272 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6690_3200 : rankKerD 6690 3200 = 114461138195 ∧ localMoment 6690 3200 = 643259450106370 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7397_3199 : rankKerD 7397 3199 = 142681667297 ∧ localMoment 7397 3199 = 867690714782008 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7398_3199 : rankKerD 7398 3199 = 142723888699 ∧ localMoment 7398 3199 = 868040892415802 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7400_3200 : rankKerD 7400 3200 = 142844556500 ∧ localMoment 7400 3200 = 869017160957800 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
