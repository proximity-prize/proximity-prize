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

private theorem sourcePrefix3951 : affineMoments 1048575 3950 17900 3951 = ![7807176,20558896800,0,21557534932611600,63869586621595017900,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem sourcePrefix17901 : affineMoments 1048575 3950 17900 17901 = ![62916651,622657469400,0,652902936869219100,7898748923937095272275,0,0,0] := by
  apply extendPairReceipt 1048575 3950 17900 3951 6975 0 3950 0 3951 0 0 (by decide) _ _ sourcePrefix3951
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel
private theorem sourcePrefix21851 : affineMoments 1048575 3950 17900 21851 = ![70717901,772575392175,10275547775,810103102199722400,10926781364502203140800,214149481149098798525,204229083841525,20296778669025] := by
  apply extendPairReceipt 1048575 3950 17900 17901 1975 1 3949 2 3949 2 (-2) (by decide) _ _ sourcePrefix17901
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel
theorem source6412 : affineMoments 1048575 3950 17900 21851 = ![70717901,772575392175,10275547775,810103102199722400,10926781364502203140800,214149481149098798525,204229083841525,20296778669025] := sourcePrefix21851

private theorem cofactorPrefix3950 : affineMoments 1048575 3949 17896 3950 = ![7803225,20543290350,0,21541170407106075,63804946745848194150,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofactorPrefix17896 : affineMoments 1048575 3949 17896 17896 = ![62882952,622151611994,0,652372507533810602,7890132475236993875619,0,0,0] := by
  apply extendPairReceipt 1048575 3949 17896 3950 6973 0 3949 0 3950 0 0 (by decide) _ _ cofactorPrefix3950
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel
private theorem cofactorPrefix17897 : affineMoments 1048575 3949 17896 17897 = ![62886901,622222283298,0,652446611688607076,7891458643191231574323,0,0,0] := by
  rw [show 17897=17896+1 by decide, momentsNext, cofactorPrefix17896]
  decide +kernel
private theorem cofactorPrefix21845 : affineMoments 1048575 3949 17896 21845 = ![70684201,772030506674,10267742576,809531748987404476,10916592618316727886324,213938358026218041601,204027740920220,20276219780124] := by
  apply extendPairReceipt 1048575 3949 17896 17897 1974 1 3949 2 3947 2 (-2) (by decide) _ _ cofactorPrefix17897
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel
private theorem cofactorPrefix21846 : affineMoments 1048575 3949 17896 21846 = ![70684202,772030528519,10267746525,809531771893521402,10916593118700852134794,213938448482473782375,204027827186125,20276235374725] := by
  rw [show 21846=21845+1 by decide, momentsNext, cofactorPrefix21845]
  decide +kernel
theorem cofactor6412 : affineMoments 1048575 3949 17896 21846 = ![70684202,772030528519,10267746525,809531771893521402,10916593118700852134794,213938448482473782375,204027827186125,20276235374725] := cofactorPrefix21846

theorem local_5998_3949 : rankKerD 5998 3949 = 105594711349 ∧ localMoment 5998 3949 = 578334075755477 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5999_3949 : rankKerD 5999 3949 = 105634298175 ∧ localMoment 5999 3949 = 578618305388550 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6000_3949 : rankKerD 6000 3949 = 105673892900 ∧ localMoment 6000 3949 = 578902629793825 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6000_3950 : rankKerD 6000 3950 = 105693998175 ∧ localMoment 6000 3950 = 579056917335725 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6248_3949 : rankKerD 6248 3949 = 115737274224 ∧ localMoment 6248 3949 = 652381917064977 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6250_3950 : rankKerD 6250 3950 = 115842585800 ∧ localMoment 6250 3950 = 653171893525225 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7467_3949 : rankKerD 7467 3949 = 172264823897 ∧ localMoment 7467 3949 = 1106384844178018 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7468_3949 : rankKerD 7468 3949 = 172316014354 ∧ localMoment 7468 3949 = 1106825328306137 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7470_3950 : rankKerD 7470 3950 = 172452520110 ∧ localMoment 7470 3950 = 1107994832345985 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
