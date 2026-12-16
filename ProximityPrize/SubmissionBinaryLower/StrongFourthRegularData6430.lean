import ProximityPrize.SubmissionBinaryLower.MixedTotalRegularCapture6407
import ProximityPrize.SubmissionBinaryLower.B6410AffineMomentRanges

namespace ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates.Regular37

open B6401ContactKerD B6402PrimarySystem B6402LocalMoments B6407TotalDegree B6407MixedGradedShear B6407GradedShear
open B6407HomogeneousShear (cut)
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

theorem moments_eq_affineMoments (w s n : ℕ) :
    moments w s n =
      (affineMoments w s n n 0, affineMoments w s n n 1,
        affineMoments w s n n 3, affineMoments w s n n 4) := by
  have hterm : ∀ d ∈ Finset.range n,
      momentsAt w s d =
        (affineMomentAt w s n d 0, affineMomentAt w s n d 1,
          affineMomentAt w s n d 3, affineMomentAt w s n d 4) := by
    intro d hd
    have hlt : d < n := Finset.mem_range.mp hd
    have hcut : cut n d = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)
    have hdw : diagonalWidth s n d = gradeCount s d := by
      simp [diagonalWidth, gradeCount, hcut]
    have hch : diagonalChargeSum w s n d = gradeCharge w s d := by
      simp [diagonalChargeSum, diagonalIndexSum, gradeCharge, hcut, hdw, gradeCount,
        Nat.mul_comm]
    simp [momentsAt, affineMomentAt, hdw, hch]
  have h1 : (moments w s n).1 = affineMoments w s n n 0 := by
    unfold moments affineMoments
    change (AddMonoidHom.fst ℕ (ℕ × ℕ × ℕ)) (∑ d ∈ Finset.range n, momentsAt w s d) = _
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl (fun d hd => by rw [hterm d hd]; rfl)
  have h2 : (moments w s n).2.1 = affineMoments w s n n 1 := by
    unfold moments affineMoments
    change ((AddMonoidHom.fst ℕ (ℕ × ℕ)).comp (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))
      (∑ d ∈ Finset.range n, momentsAt w s d) = _
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl (fun d hd => by rw [hterm d hd]; rfl)
  have h3 : (moments w s n).2.2.1 = affineMoments w s n n 3 := by
    unfold moments affineMoments
    change ((AddMonoidHom.fst ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
      (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) (∑ d ∈ Finset.range n, momentsAt w s d) = _
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl (fun d hd => by rw [hterm d hd]; rfl)
  have h4 : (moments w s n).2.2.2 = affineMoments w s n n 4 := by
    unfold moments affineMoments
    change ((AddMonoidHom.snd ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
      (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) (∑ d ∈ Finset.range n, momentsAt w s d) = _
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl (fun d hd => by rw [hterm d hd]; rfl)
  ext <;> assumption

theorem g2_src_early :
    affineMoments 1048575 750 8720 751 =
      ![282376, 141188000, 0, 148046136506000, 83312963318751500, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

theorem g2_src_8607 :
    affineMoments 1048575 750 8720 8719 =
      ![6262360, 28453424240, 0, 29835547010864000, 173814253120495125500, 0, 0, 0] := by
  apply extendPairReceipt 1048575 750 8720 751 3984 0 750 0 751 0 0 (by decide) _ _ g2_src_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem g2_src_full :
    affineMoments 1048575 750 8720 8720 =
      ![6263110, 28459963490, 0, 29842403904651875, 173874038377431607625, 0, 0, 0] := by
  rw [show (8720 : ℕ) = 8719 + 1 by decide, momentsNext, g2_src_8607]
  decide +kernel

theorem g2_src_moments :
    moments 1048575 750 8720 =
      (6263110, 28459963490, 29842403904651875, 173874038377431607625) := by
  rw [moments_eq_affineMoments, g2_src_full]; rfl

theorem g2_cof_early :
    affineMoments 1048575 749 8715 750 =
      ![281625, 140624750, 0, 147455526918875, 82870006128407750, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

theorem g2_cof_8602 :
    affineMoments 1048575 749 8715 8714 =
      ![6250643, 28383035408, 0, 29761739048725243, 173284243850827253858, 0, 0, 0] := by
  apply extendPairReceipt 1048575 749 8715 750 3982 0 749 0 750 0 0 (by decide) _ _ g2_cof_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem g2_cof_full :
    affineMoments 1048575 749 8715 8715 =
      ![6251392, 28389562194, 0, 29768582873075067, 173343880936211620194, 0, 0, 0] := by
  rw [show (8715 : ℕ) = 8714 + 1 by decide, momentsNext, g2_cof_8602]
  decide +kernel

theorem g2_cof_moments :
    moments 1048575 749 8715 =
      (6251392, 28389562194, 29768582873075067, 173343880936211620194) := by
  rw [moments_eq_affineMoments, g2_cof_full]; rfl

theorem g2_loc_4192_1550 :
    rankKerD 3016 750 = 6049935011 ∧ localMoment 3016 750 = 13740295103485 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem g2_loc_4192_1549 :
    rankKerD 3016 749 = 6042816864 ∧ localMoment 3016 749 = 13721933273265 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem g2_loc_3596_1550 :
    rankKerD 3008 750 = 6016013911 ∧ localMoment 3008 750 = 13631354485293 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem g2_loc_3595_1549 :
    rankKerD 3007 749 = 6004709847 ∧ localMoment 3007 749 = 13599578995638 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem g2_loc_3060_1550 :
    rankKerD 3080 750 = 6324762115 ∧ localMoment 3080 750 = 14632809648765 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem g2_loc_3058_1549 :
    rankKerD 3078 749 = 6308631169 ∧ localMoment 3078 749 = 14584836243717 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem g2_loc_3000_1550 :
    rankKerD 3000 750 = 5982188875 ∧ localMoment 3000 750 = 13522991788125 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem g2_loc_2998_1549 :
    rankKerD 2998 749 = 5966724249 ∧ localMoment 2998 749 = 13477954931877 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem g2_loc_3850_1550 :
    rankKerD 4008 750 = 11000647411 ∧ localMoment 4008 750 = 32228121007293 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem g2_loc_3847_1549 :
    rankKerD 4005 749 = 10970127610 ∧ localMoment 4005 749 = 32112937914960 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

attribute [local irreducible] rankKerD localMoment

end ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates.Regular37
