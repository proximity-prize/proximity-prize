import ProximityPrize.SubmissionBinaryLower.StrongFourthRegularData6430

namespace ProximityPrize.SubmissionBinaryLower.B6439Gate2Fourth

open B6401ContactKerD B6402PrimarySystem B6402LocalMoments B6407TotalDegree B6407MixedGradedShear B6407GradedShear
open B6407HomogeneousShear (cut)
open B6430StrongFourthGates.Regular37 (moments_eq_affineMoments)
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

theorem g2_src_early :
    affineMoments 1048575 950 8160 951 =
      ![452676, 286694800, 0, 300620856562600, 214267515514993150, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

theorem g2_src_prev :
    affineMoments 1048575 950 8160 8159 =
      ![7303880, 31490505220, 0, 33020153115104100, 180339275252946480250, 0, 0, 0] := by
  apply extendPairReceipt 1048575 950 8160 951 3604 0 950 0 951 0 0 (by decide) _ _ g2_src_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem g2_src_full :
    affineMoments 1048575 950 8160 8160 =
      ![7304830, 31498256270, 0, 33028280671907075, 180405587988901953275, 0, 0, 0] := by
  rw [show (8160 : ℕ) = 8159 + 1 by decide, momentsNext, g2_src_prev]
  decide +kernel

theorem g2_src_moments :
    moments 1048575 950 8160 =
      (7304830, 31498256270, 33028280671907075, 180405587988901953275) := by
  rw [moments_eq_affineMoments, g2_src_full]; rfl

theorem g2_cof_early :
    affineMoments 1048575 949 8155 950 =
      ![451725, 285791350, 0, 299673521930575, 213367547614569400, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

theorem g2_cof_prev :
    affineMoments 1048575 949 8155 8154 =
      ![7291923, 31418954348, 0, 32945126668593623, 179818622785736167148, 0, 0, 0] := by
  apply extendPairReceipt 1048575 949 8155 950 3602 0 949 0 950 0 0 (by decide) _ _ g2_cof_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem g2_cof_full :
    affineMoments 1048575 949 8155 8155 =
      ![7292872, 31426692494, 0, 32953240694585747, 179884784553675946244, 0, 0, 0] := by
  rw [show (8155 : ℕ) = 8154 + 1 by decide, momentsNext, g2_cof_prev]
  decide +kernel

theorem g2_cof_moments :
    moments 1048575 949 8155 =
      (7292872, 31426692494, 32953240694585747, 179884784553675946244) := by
  rw [moments_eq_affineMoments, g2_cof_full]; rfl

theorem loc_0_s :
    rankKerD 2816 950 = 6410842811 ∧ localMoment 2816 950 = 14185213887135 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem loc_0_c :
    rankKerD 2816 949 = 6405134564 ∧ localMoment 2816 949 = 14170181785915 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem loc_1_s :
    rankKerD 2808 950 = 6371684111 ∧ localMoment 2808 950 = 14064955309743 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem loc_1_c :
    rankKerD 2807 949 = 6361131647 ∧ localMoment 2807 949 = 14035081258588 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem loc_r_s :
    rankKerD 2880 950 = 6728492315 ∧ localMoment 2880 950 = 15172113642015 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem loc_r_c :
    rankKerD 2878 949 = 6712445469 ∧ localMoment 2878 949 = 15124562054967 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem loc_e_s :
    rankKerD 2800 950 = 6332647075 ∧ localMoment 2800 950 = 13945379997375 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem loc_e_c :
    rankKerD 2798 949 = 6317282549 ∧ localMoment 2798 949 = 13900844271127 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem loc_3_s :
    rankKerD 3808 950 = 12209417611 ∧ localMoment 3808 950 = 35026207531743 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem loc_3_c :
    rankKerD 3805 949 = 12177743610 ∧ localMoment 3805 949 = 34906700904510 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

attribute [local irreducible] rankKerD localMoment

end ProximityPrize.SubmissionBinaryLower.B6439Gate2Fourth
