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

private theorem sourcePrefix2914 : affineMoments 1048575 2913 12395 2914 = ![4247155,8247975010,0,8648616272123245,18897226554589290325,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem sourcePrefix12396 : affineMoments 1048575 2913 12395 12396 = ![31872962,219709717062,0,230382072214216516,1933192657182747529228,0,0,0] := by
  apply extendPairReceipt 1048575 2913 12395 2914 4741 0 2913 0 2914 0 0 (by decide) _ _ sourcePrefix2914
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel
private theorem sourcePrefix15308 : affineMoments 1048575 2913 12395 15308 = ![36115746,276420889398,4121864656,289847981506951188,2730141023561323729380,59868420695129940712,57095038218400,6004525807280] := by
  apply extendPairReceipt 1048575 2913 12395 12396 1456 1 2912 2 2912 2 (-2) (by decide) _ _ sourcePrefix12396
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel
private theorem sourcePrefix15309 : affineMoments 1048575 2913 12395 15309 = ![36115746,276420889398,4121864656,289847981506951188,2730141023561323729380,59868420695129940712,57095038218400,6004525807280] := by
  rw [show 15309=15308+1 by decide, momentsNext, sourcePrefix15308]
  decide +kernel
theorem source6412Wide : affineMoments 1048575 2913 12395 15309 = ![36115746,276420889398,4121864656,289847981506951188,2730141023561323729380,59868420695129940712,57095038218400,6004525807280] := sourcePrefix15309

private theorem cofactorPrefix2913 : affineMoments 1048575 2912 12391 2913 = ![4244241,8239486528,0,8639715466354336,18871298507384458408,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofactorPrefix12391 : affineMoments 1048575 2912 12391 12391 = ![31848916,219456659660,0,230116722597734420,1930190355295017704000,0,0,0] := by
  apply extendPairReceipt 1048575 2912 12391 2913 4739 0 2912 0 2913 0 0 (by decide) _ _ cofactorPrefix2913
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel
private theorem cofactorPrefix12392 : affineMoments 1048575 2912 12391 12392 = ![31851828,219492742252,0,230154557897402404,1930659172493203693744,0,0,0] := by
  rw [show 12392=12391+1 by decide, momentsNext, cofactorPrefix12391]
  decide +kernel
private theorem cofactorPrefix15304 : affineMoments 1048575 2912 12391 15304 = ![36091700,276146618076,4117621872,289560387508547876,2726544173818089903208,59787366613182665912,57017738936704,5996286320752] := by
  apply extendPairReceipt 1048575 2912 12391 12392 1456 1 2912 2 2910 2 (-2) (by decide) _ _ cofactorPrefix12392
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel
theorem cofactor6412Wide : affineMoments 1048575 2912 12391 15304 = ![36091700,276146618076,4117621872,289560387508547876,2726544173818089903208,59787366613182665912,57017738936704,5996286320752] := cofactorPrefix15304

theorem local_4146_2912Wide : rankKerD 4146 2912 = 36606914123 ∧ localMoment 4146 2912 = 141388176351578 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_4147_2912Wide : rankKerD 4147 2912 = 36626829070 ∧ localMoment 4147 2912 = 141488332509056 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_4147_2913Wide : rankKerD 4147 2913 = 36636191943 ∧ localMoment 4147 2913 = 141540005744787 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_4642_2912Wide : rankKerD 4642 2912 = 47199804835 ∧ localMoment 4642 2912 = 197231977790666 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_4644_2913Wide : rankKerD 4644 2913 = 47257703690 ∧ localMoment 4644 2913 = 197554030195640 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5154_2912Wide : rankKerD 5154 2912 = 59637531299 ∧ localMoment 5154 2912 = 268848280768202 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5155_2912Wide : rankKerD 5155 2912 = 59663317846 ∧ localMoment 5155 2912 = 269003048677280 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5157_2913Wide : rankKerD 5157 2913 = 59730727208 ∧ localMoment 5157 2913 = 269408327598437 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
