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

private theorem sourcePrefix3951 : affineMoments 1048575 3950 17850 3951 = ![7807176,20558896800,0,21557534932611600,63869586621595017900,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem sourcePrefix17851 : affineMoments 1048575 3950 17850 17851 = ![62719126,619126611250,0,649200567674645350,7832567180032501189150,0,0,0] := by
  apply extendPairReceipt 1048575 3950 17850 3951 6950 0 3950 0 3951 0 0 (by decide) _ _ sourcePrefix3951
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel
private theorem sourcePrefix21801 : affineMoments 1048575 3950 17850 21801 = ![70520376,768654471525,10275547775,805991723219211150,10844900053526690986425,213610747023690267275,203715306452775,20296778669025] := by
  apply extendPairReceipt 1048575 3950 17850 17851 1975 1 3949 2 3949 2 (-2) (by decide) _ _ sourcePrefix17851
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel
theorem source6412 : affineMoments 1048575 3950 17850 21801 = ![70520376,768654471525,10275547775,805991723219211150,10844900053526690986425,213610747023690267275,203715306452775,20296778669025] := sourcePrefix21801

private theorem cofactorPrefix3950 : affineMoments 1048575 3949 17846 3950 = ![7803225,20543290350,0,21541170407106075,63804946745848194150,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofactorPrefix17846 : affineMoments 1048575 3949 17846 17846 = ![62685477,618622634994,0,648672110865900627,7824004493227101475494,0,0,0] := by
  apply extendPairReceipt 1048575 3949 17846 3950 6948 0 3949 0 3950 0 0 (by decide) _ _ cofactorPrefix3950
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel
private theorem cofactorPrefix17847 : affineMoments 1048575 3949 17846 17847 = ![62689426,618693108848,0,648746007979563351,7825323261117526447998,0,0,0] := by
  rw [show 17847=17846+1 by decide, momentsNext, cofactorPrefix17846]
  decide +kernel
private theorem cofactorPrefix21795 : affineMoments 1048575 3949 17846 21795 = ![70486726,768111467224,10267742576,805422342585985751,10834769161621377179999,213400033117636581601,203514353791420,20276219780124] := by
  apply extendPairReceipt 1048575 3949 17846 17847 1974 1 3949 2 3947 2 (-2) (by decide) _ _ cofactorPrefix17847
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel
private theorem cofactorPrefix21796 : affineMoments 1048575 3949 17846 21796 = ![70486727,768111489019,10267746525,805422365439673927,10834769659717510975919,213400123366851188625,203514439859875,20276235374725] := by
  rw [show 21796=21795+1 by decide, momentsNext, cofactorPrefix21795]
  decide +kernel
theorem cofactor6412 : affineMoments 1048575 3949 17846 21796 = ![70486727,768111489019,10267746525,805422365439673927,10834769659717510975919,213400123366851188625,203514439859875,20276235374725] := cofactorPrefix21796

theorem local_5998_3949 : rankKerD 5998 3949 = 105594711349 ∧ localMoment 5998 3949 = 578334075755477 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5999_3949 : rankKerD 5999 3949 = 105634298175 ∧ localMoment 5999 3949 = 578618305388550 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6000_3949 : rankKerD 6000 3949 = 105673892900 ∧ localMoment 6000 3949 = 578902629793825 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6000_3950 : rankKerD 6000 3950 = 105693998175 ∧ localMoment 6000 3950 = 579056917335725 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6198_3949 : rankKerD 6348 3949 = 119932531874 ∧ localMoment 6348 3949 = 683714583658777 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6200_3950 : rankKerD 6350 3950 = 120040288350 ∧ localMoment 6350 3950 = 684532401001025 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7497_3949 : rankKerD 7507 3949 = 174318603397 ∧ localMoment 7507 3949 = 1124096389368938 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7498_3949 : rankKerD 7508 3949 = 174370109814 ∧ localMoment 7508 3949 = 1124541604998057 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7500_3950 : rankKerD 7510 3950 = 174507688730 ∧ localMoment 7510 3950 = 1125725062112305 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
