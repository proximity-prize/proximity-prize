import ProximityPrize.SubmissionBinaryLower.StrongFourthRegularData6430

namespace ProximityPrize.SubmissionBinaryLower.B6439Gate2Deriv

open B6401ContactKerD B6402PrimarySystem B6402LocalMoments B6407TotalDegree B6407MixedGradedShear B6407GradedShear
open B6407HomogeneousShear (cut)
open B6430StrongFourthGates.Regular37 (moments_eq_affineMoments)
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

theorem g2_src_early :
    affineMoments 1048575 450 10418 451 =
      ![101926, 30577800, 0, 32063101346100, 10829312479645275, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

theorem g2_src_prev :
    affineMoments 1048575 450 10418 10417 =
      ![4591609, 24425272872, 0, 25611729477411000, 177963051552556993800, 0, 0, 0] := by
  apply extendPairReceipt 1048575 450 10418 451 4983 0 450 0 451 0 0 (by decide) _ _ g2_src_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem g2_src_full :
    affineMoments 1048575 450 10418 10418 =
      ![4592059, 24429960522, 0, 25616644829908725, 178014254779525795125, 0, 0, 0] := by
  rw [show (10418 : ℕ) = 10417 + 1 by decide, momentsNext, g2_src_prev]
  decide +kernel

theorem g2_src_moments :
    moments 1048575 450 10418 =
      (4592059, 24429960522, 25616644829908725, 178014254779525795125) := by
  rw [moments_eq_affineMoments, g2_src_full]; rfl

theorem g2_cof_early :
    affineMoments 1048575 449 10413 450 =
      ![101475, 30374850, 0, 31850293151325, 10733548791996525, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

theorem g2_cof_prev :
    affineMoments 1048575 449 10413 10412 =
      ![4579394, 24347716470, 0, 25530405778168244, 177312456398288958420, 0, 0, 0] := by
  apply extendPairReceipt 1048575 449 10413 450 4981 0 449 0 450 0 0 (by decide) _ _ g2_cof_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem g2_cof_full :
    affineMoments 1048575 449 10413 10413 =
      ![4579843, 24352391458, 0, 25535307853609768, 177363496807786106308, 0, 0, 0] := by
  rw [show (10413 : ℕ) = 10412 + 1 by decide, momentsNext, g2_cof_prev]
  decide +kernel

theorem g2_cof_moments :
    moments 1048575 449 10413 =
      (4579843, 24352391458, 25535307853609768, 177363496807786106308) := by
  rw [moments_eq_affineMoments, g2_cof_full]; rfl

theorem loc_0_s :
    rankKerD 3616 450 = 5540375761 ∧ localMoment 3616 450 = 14202081790960 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem loc_0_c :
    rankKerD 3616 449 = 5528822864 ∧ localMoment 3616 449 = 14170544513840 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem loc_1_s :
    rankKerD 3608 450 = 5515148661 ∧ localMoment 3608 450 = 14108041453968 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem loc_1_c :
    rankKerD 3607 449 = 5500507397 ∧ localMoment 3607 449 = 14065013187863 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem loc_r_s :
    rankKerD 3680 450 = 5744268465 ∧ localMoment 3680 450 = 14969494925040 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem loc_r_c :
    rankKerD 3678 449 = 5725863669 ∧ localMoment 3678 449 = 14911917957992 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem loc_e_s :
    rankKerD 3600 450 = 5489979225 ∧ localMoment 3600 450 = 14014417220400 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem loc_e_c :
    rankKerD 3598 449 = 5472264749 ∧ localMoment 3598 449 = 13960007178152 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem loc_3_s :
    rankKerD 5000 450 = 10772564925 ∧ localMoment 5000 450 = 37543873531600 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem loc_3_c :
    rankKerD 4997 449 = 10736529672 ∧ localMoment 4997 449 = 37393138009933 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

attribute [local irreducible] rankKerD localMoment

end ProximityPrize.SubmissionBinaryLower.B6439Gate2Deriv
