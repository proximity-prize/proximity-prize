import ProximityPrize.SubmissionBinaryLower.MixedTotalRegularCapture6407
import ProximityPrize.SubmissionBinaryLower.B6410AffineMomentRanges
import ProximityPrize.SubmissionBinaryLower.StrongFourthRegularData6430

namespace ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates

open B6401ContactKerD B6402PrimarySystem B6402LocalMoments B6407TotalDegree B6407MixedGradedShear B6407GradedShear
open B6407HomogeneousShear (cut)
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

theorem g2_src_early :
    affineMoments 1048575 1892 11464 1893 =
      ![1792671, 2261155688, 0, 2370990194966756, 3365027834206568453, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

theorem g2_src_8607 :
    affineMoments 1048575 1892 11464 11463 =
      ![19903896, 123198863018, 0, 129183229529829266, 995094337706835554243, 0, 0, 0] := by
  apply extendPairReceipt 1048575 1892 11464 1893 4785 0 1892 0 1893 0 0 (by decide) _ _ g2_src_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem g2_src_full :
    affineMoments 1048575 1892 11464 11464 =
      ![19905788, 123220551014, 0, 129205971018446080, 995355023390850093125, 0, 0, 0] := by
  rw [show (11464 : ℕ) = 11463 + 1 by decide, momentsNext, g2_src_8607]
  decide +kernel

theorem g2_src_moments :
    moments 1048575 1892 11464 =
      (19905788, 123220551014, 129205971018446080, 995355023390850093125) := by
  rw [Regular37.moments_eq_affineMoments, g2_src_full]; rfl

theorem g2_cof_early :
    affineMoments 1048575 1891 11459 1892 =
      ![1790778, 2257574132, 0, 2367234666674834, 3357922374678252029, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

theorem g2_cof_8602 :
    affineMoments 1048575 1891 11459 11458 =
      ![19884867, 123026573554, 0, 129002571132159661, 993267898779211797989, 0, 0, 0] := by
  apply extendPairReceipt 1048575 1891 11459 1892 4783 0 1891 0 1892 0 0 (by decide) _ _ g2_cof_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem g2_cof_full :
    affineMoments 1048575 1891 11459 11459 =
      ![19886758, 123048240632, 0, 129025290686686516, 993528219434980502579, 0, 0, 0] := by
  rw [show (11459 : ℕ) = 11458 + 1 by decide, momentsNext, g2_cof_8602]
  decide +kernel

theorem g2_cof_moments :
    moments 1048575 1891 11459 =
      (19886758, 123048240632, 129025290686686516, 993528219434980502579) := by
  rw [Regular37.moments_eq_affineMoments, g2_cof_full]; rfl

theorem g2_loc_4192_1550 :
    rankKerD 5280 1892 = 44443343626 ∧ localMoment 5280 1892 = 186257549974925 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem g2_loc_4192_1549 :
    rankKerD 5280 1891 = 44423660820 ∧ localMoment 5280 1891 = 186158281022505 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem g2_loc_3596_1550 :
    rankKerD 4640 1892 = 33573126346 ∧ localMoment 4640 1892 = 126578804257805 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem g2_loc_3595_1549 :
    rankKerD 4639 1891 = 33542817866 ∧ localMoment 4639 1891 = 126429639541939 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem g2_loc_3060_1550 :
    rankKerD 4074 1892 = 25251590869 ∧ localMoment 4074 1892 = 85852166942507 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem g2_loc_3058_1549 :
    rankKerD 4072 1891 = 25213666112 ∧ localMoment 4072 1891 = 85680435053233 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem g2_loc_3000_1550 :
    rankKerD 4000 1892 = 24253245066 ∧ localMoment 4000 1892 = 81287176620685 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem g2_loc_2998_1549 :
    rankKerD 3998 1891 = 24216337735 ∧ localMoment 3998 1891 = 81122376333167 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem g2_loc_3850_1550 :
    rankKerD 4664 1892 = 33952780774 ∧ localMoment 4664 1892 = 128544729453877 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem g2_loc_3847_1549 :
    rankKerD 4661 1891 = 33890504887 ∧ localMoment 4661 1891 = 128229236411471 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
