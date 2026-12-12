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

private theorem sourcePrefix3701 : affineMoments 1048575 3700 16980 3701 = ![6850551,16898025800,0,17718838954222100,49174207807704883025,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem sourcePrefix16981 : affineMoments 1048575 3700 16980 16981 = ![55993191,525057498040,0,550562066656680100,6316348232072517931025,0,0,0] := by
  apply extendPairReceipt 1048575 3700 16980 3701 6640 0 3700 0 3701 0 0 (by decide) _ _ sourcePrefix3701
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel
private theorem sourcePrefix20681 : affineMoments 1048575 3700 16980 20681 = ![62838191,649731188440,8445590400,681291764683526150,8702896069961967764300,166757565393603904275,159032581197400,15626456205400] := by
  apply extendPairReceipt 1048575 3700 16980 16981 1850 1 3699 2 3699 2 (-2) (by decide) _ _ sourcePrefix16981
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel
theorem source6412 : affineMoments 1048575 3700 16980 20681 = ![62838191,649731188440,8445590400,681291764683526150,8702896069961967764300,166757565393603904275,159032581197400,15626456205400] := sourcePrefix20681

private theorem cofactorPrefix3700 : affineMoments 1048575 3699 16976 3700 = ![6846850,16884332100,0,17704480089591450,49121080008571478025,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofactorPrefix16976 : affineMoments 1048575 3699 16976 16976 = ![55961412,524606120094,0,550088763110294562,6309063659550957048219,0,0,0] := by
  apply extendPairReceipt 1048575 3699 16976 3700 6638 0 3699 0 3700 0 0 (by decide) _ _ cofactorPrefix3700
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel
private theorem cofactorPrefix16977 : affineMoments 1048575 3699 16976 16977 = ![55965111,524668914318,0,550154607556885911,6310181434876291788843,0,0,0] := by
  rw [show 16977=16976+1 by decide, momentsNext, cofactorPrefix16976]
  decide +kernel
private theorem cofactorPrefix20675 : affineMoments 1048575 3699 16976 20675 = ![62806411,649245564819,8438741701,680782551985326186,8694303931718547584094,166582512225053686851,158865637303175,15609558186999] := by
  apply extendPairReceipt 1048575 3699 16976 16977 1849 1 3699 2 3697 2 (-2) (by decide) _ _ cofactorPrefix16977
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel
private theorem cofactorPrefix20676 : affineMoments 1048575 3699 16976 20676 = ![62806412,649245585494,8438745400,680782573664610612,8694304379937753091644,166582592416726778625,158865713780000,15609571869600] := by
  rw [show 20676=20675+1 by decide, momentsNext, cofactorPrefix20675]
  decide +kernel
theorem cofactor6412 : affineMoments 1048575 3699 16976 20676 = ![62806412,649245585494,8438745400,680782573664610612,8694304379937753091644,166582592416726778625,158865713780000,15609571869600] := cofactorPrefix20676

theorem local_5709_3699 : rankKerD 5709 3699 = 89965523355 ∧ localMoment 5709 3699 = 466750029159635 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5710_3699 : rankKerD 5710 3699 = 90000928495 ∧ localMoment 5710 3699 = 466991231490395 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5710_3700 : rankKerD 5710 3700 = 90019254455 ∧ localMoment 5710 3700 = 467123800877155 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6078_3699 : rankKerD 6078 3699 = 103532382519 ∧ localMoment 6078 3699 = 561613580365067 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6080_3700 : rankKerD 6080 3700 = 103629980290 ∧ localMoment 6080 3700 = 562318737865865 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7147_3699 : rankKerD 7147 3699 = 148522783672 ∧ localMoment 7147 3699 = 908219597191383 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7148_3699 : rankKerD 7148 3699 = 148568828574 ∧ localMoment 7148 3699 = 908597594942177 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7150_3700 : rankKerD 7150 3700 = 148692458375 ∧ localMoment 7150 3700 = 909606053476675 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
