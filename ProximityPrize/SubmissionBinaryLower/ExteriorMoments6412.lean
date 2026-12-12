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

private theorem sourcePrefix3601 : affineMoments 1048575 3600 18070 3601 = ![6485401,15564962400,0,16321022666098800,44070841454133284700,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem sourcePrefix18071 : affineMoments 1048575 3600 18070 18071 = ![58584636,580086226860,0,608263813781643300,7411272759141807284700,0,0,0] := by
  apply extendPairReceipt 1048575 3600 18070 3601 7235 0 3600 0 3601 0 0 (by decide) _ _ sourcePrefix3601
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel
private theorem sourcePrefix21671 : affineMoments 1048575 3600 18070 21671 = ![65064636,704959068060,7779241200,739202337690932700,9939415838514559472400,162083952331892729700,154575469885200,14004581401200] := by
  apply extendPairReceipt 1048575 3600 18070 18071 1800 1 3599 2 3599 2 (-2) (by decide) _ _ sourcePrefix18071
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel
theorem source6412 : affineMoments 1048575 3600 18070 21671 = ![65064636,704959068060,7779241200,739202337690932700,9939415838514559472400,162083952331892729700,154575469885200,14004581401200] := sourcePrefix21671

private theorem cofactorPrefix3600 : affineMoments 1048575 3599 18066 3600 = ![6481800,15551998800,0,16307429365710600,44021905572735764700,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofactorPrefix18066 : affineMoments 1048575 3599 18066 18066 = ![58552167,579604252944,0,607758428067145767,7403065853467618797444,0,0,0] := by
  apply extendPairReceipt 1048575 3599 18066 3600 7233 0 3599 0 3600 0 0 (by decide) _ _ cofactorPrefix3600
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel
private theorem cofactorPrefix18067 : affineMoments 1048575 3599 18066 18067 = ![58555766,579669272478,0,607826605918535216,7404297554530820583078,0,0,0] := by
  rw [show 18067=18066+1 by decide, momentsNext, cofactorPrefix18066]
  decide +kernel
private theorem cofactorPrefix21665 : affineMoments 1048575 3599 18066 21665 = ![65032166,704444672479,7772757601,738662955435541391,9929899225345605672304,161912180440551531676,154411655265665,13989016445999] := by
  apply extendPairReceipt 1048575 3599 18066 18067 1799 1 3599 2 3597 2 (-2) (by decide) _ _ cofactorPrefix18067
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel
private theorem cofactorPrefix21666 : affineMoments 1048575 3599 18066 21666 = ![65032167,704444694144,7772761200,738662978152915167,9929899717517508529344,161912262200379751500,154411733238000,13989029398800] := by
  rw [show 21666=21665+1 by decide, momentsNext, cofactorPrefix21665]
  decide +kernel
theorem cofactor6412 : affineMoments 1048575 3599 18066 21666 = ![65032167,704444694144,7772761200,738662978152915167,9929899717517508529344,161912262200379751500,154411733238000,13989029398800] := cofactorPrefix21666

theorem local_6088_3599 : rankKerD 6088 3599 = 101763099884 ∧ localMoment 6088 3599 = 548496728253172 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6089_3599 : rankKerD 6089 3599 = 101800456395 ∧ localMoment 6089 3599 = 548763600451940 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6090_3599 : rankKerD 6090 3599 = 101837820105 ∧ localMoment 6090 3599 = 549030560320130 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6090_3600 : rankKerD 6090 3600 = 101859468495 ∧ localMoment 6090 3600 = 549188929447270 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6388_3599 : rankKerD 6388 3599 = 113292928334 ∧ localMoment 6388 3599 = 632554505990072 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6390_3600 : rankKerD 6390 3600 = 113396280645 ∧ localMoment 6390 3600 = 633323972797170 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7467_3599 : rankKerD 7467 3599 = 160117721622 ∧ localMoment 7467 3599 = 1006090039585868 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7468_3599 : rankKerD 7468 3599 = 160165005554 ∧ localMoment 7468 3599 = 1006491487903712 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7470_3600 : rankKerD 7470 3600 = 160294989585 ∧ localMoment 7470 3600 = 1007580392016810 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
