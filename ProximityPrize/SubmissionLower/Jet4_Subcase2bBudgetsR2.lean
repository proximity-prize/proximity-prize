import ProximityPrize.SubmissionLower.Jet4_Subcase2bBudgets

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 25000

namespace Koala6978.Jet4.Subcase2bBudgets

private def treeR2_zeroAnc_c0 : RungNoAncTree :=
  (.splitB 49 (.splitJ 9 (.splitB 25 (.leaf 0 1 1 1) (.leaf 0 1 1 1)) (.leaf 0 1 1 1)) (.splitJ 9 (.leaf 0 1 1 1) (.leaf 0 1 1 1)))

private theorem treeR2_zeroAnc_c0_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 1 98 3 16 1 10 treeR2_zeroAnc_c0 = true := by
  decide +kernel

private def treeR2_zeroAnc_c1 : RungNoAncTree :=
  (.splitB 51 (.splitJ 23 (.leaf 0 1 1 1) (.leaf 0 1 1 1)) (.splitJ 23 (.leaf 0 1 1 1) (.leaf 0 1 1 1)))

private theorem treeR2_zeroAnc_c1_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 1 98 17 30 1 10 treeR2_zeroAnc_c1 = true := by
  decide +kernel

private def treeR2_zeroAnc_n2 : RungNoAncTree :=
  .splitJ 16 treeR2_zeroAnc_c0 treeR2_zeroAnc_c1

private theorem treeR2_zeroAnc_n2_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 1 98 3 30 1 10 treeR2_zeroAnc_n2 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n2; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 98 (800 - 7 * 3) = 98 by rfl,
      show min 30 ((800 - max 1 1) / 7) = 30 by rfl, show min 10 (30 / 3) = 10 by rfl,
      show max 1 (max 1 ((3 - 10 + 1) / 2)) = 1 by rfl]
  rw [treeR2_zeroAnc_c0_ok, treeR2_zeroAnc_c1_ok]; rfl

private def treeR2_zeroAnc_c3 : RungNoAncTree :=
  (.splitJ 16 (.splitB 147 (.leaf 1 1 1 46) (.leaf 1 1 2 50)) (.splitB 147 (.leaf 1 1 1 54) (.leaf 1 1 2 58)))

private theorem treeR2_zeroAnc_c3_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 99 195 3 30 1 10 treeR2_zeroAnc_c3 = true := by
  decide +kernel

private def treeR2_zeroAnc_n4 : RungNoAncTree :=
  .splitB 98 treeR2_zeroAnc_n2 treeR2_zeroAnc_c3

private theorem treeR2_zeroAnc_n4_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 1 195 3 30 1 19 treeR2_zeroAnc_n4 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n4; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 195 (800 - 7 * 3) = 195 by rfl,
      show min 30 ((800 - max 1 1) / 7) = 30 by rfl, show min 19 (30 / 3) = 10 by rfl,
      show max 1 (max 1 ((3 - 10 + 1) / 2)) = 1 by rfl]
  rw [treeR2_zeroAnc_n2_ok, treeR2_zeroAnc_c3_ok]; rfl

private def treeR2_zeroAnc_c5 : RungNoAncTree :=
  (.splitB 54 (.leaf 1 1 1 49) (.leaf 1 1 1 55))

private theorem treeR2_zeroAnc_c5_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 6 100 31 44 1 19 treeR2_zeroAnc_c5 = true := by
  decide +kernel

private def treeR2_zeroAnc_c6 : RungNoAncTree :=
  (.splitT 10 (.splitJ 51 (.leaf 1 1 2 54) (.leaf 1 1 2 61)) (.splitJ 51 (.leaf 1 1 2 53) (.leaf 1 1 2 61)))

private theorem treeR2_zeroAnc_c6_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 6 100 45 58 1 19 treeR2_zeroAnc_c6 = true := by
  decide +kernel

private def treeR2_zeroAnc_n7 : RungNoAncTree :=
  .splitJ 44 treeR2_zeroAnc_c5 treeR2_zeroAnc_c6

private theorem treeR2_zeroAnc_n7_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 6 100 31 58 1 19 treeR2_zeroAnc_n7 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n7; dsimp only
  rw [show max 31 (3 * 1) = 31 by rfl, show min 100 (800 - 7 * 31) = 100 by rfl,
      show min 58 ((800 - max 6 1) / 7) = 58 by rfl, show min 19 (58 / 3) = 19 by rfl,
      show max 6 (max 1 ((31 - 19 + 1) / 2)) = 6 by rfl]
  rw [treeR2_zeroAnc_c5_ok, treeR2_zeroAnc_c6_ok]; rfl

private def treeR2_zeroAnc_c8 : RungNoAncTree :=
  (.splitB 148 (.leaf 1 1 2 53) (.leaf 1 1 2 64))

private theorem treeR2_zeroAnc_c8_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 101 195 31 44 1 19 treeR2_zeroAnc_c8 = true := by
  decide +kernel

private def treeR2_zeroAnc_c9 : RungNoAncTree :=
  (.splitT 10 (.splitB 148 (.leaf 1 1 2 64) (.leaf 1 1 2 68)) (.splitB 148 (.leaf 1 1 2 64) (.leaf 1 1 2 68)))

private theorem treeR2_zeroAnc_c9_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 101 195 45 58 1 19 treeR2_zeroAnc_c9 = true := by
  decide +kernel

private def treeR2_zeroAnc_n10 : RungNoAncTree :=
  .splitJ 44 treeR2_zeroAnc_c8 treeR2_zeroAnc_c9

private theorem treeR2_zeroAnc_n10_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 101 195 31 58 1 19 treeR2_zeroAnc_n10 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n10; dsimp only
  rw [show max 31 (3 * 1) = 31 by rfl, show min 195 (800 - 7 * 31) = 195 by rfl,
      show min 58 ((800 - max 101 1) / 7) = 58 by rfl, show min 19 (58 / 3) = 19 by rfl,
      show max 101 (max 1 ((31 - 19 + 1) / 2)) = 101 by rfl]
  rw [treeR2_zeroAnc_c8_ok, treeR2_zeroAnc_c9_ok]; rfl

private def treeR2_zeroAnc_n11 : RungNoAncTree :=
  .splitB 100 treeR2_zeroAnc_n7 treeR2_zeroAnc_n10

private theorem treeR2_zeroAnc_n11_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 1 195 31 58 1 19 treeR2_zeroAnc_n11 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n11; dsimp only
  rw [show max 31 (3 * 1) = 31 by rfl, show min 195 (800 - 7 * 31) = 195 by rfl,
      show min 58 ((800 - max 1 1) / 7) = 58 by rfl, show min 19 (58 / 3) = 19 by rfl,
      show max 1 (max 1 ((31 - 19 + 1) / 2)) = 6 by rfl]
  rw [treeR2_zeroAnc_n7_ok, treeR2_zeroAnc_n10_ok]; rfl

private def treeR2_zeroAnc_n12 : RungNoAncTree :=
  .splitJ 30 treeR2_zeroAnc_n4 treeR2_zeroAnc_n11

private theorem treeR2_zeroAnc_n12_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 1 195 3 58 1 19 treeR2_zeroAnc_n12 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n12; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 195 (800 - 7 * 3) = 195 by rfl,
      show min 58 ((800 - max 1 1) / 7) = 58 by rfl, show min 19 (58 / 3) = 19 by rfl,
      show max 1 (max 1 ((3 - 19 + 1) / 2)) = 1 by rfl]
  rw [treeR2_zeroAnc_n4_ok, treeR2_zeroAnc_n11_ok]; rfl

private def treeR2_zeroAnc_c13 : RungNoAncTree :=
  (.splitB 293 (.splitJ 16 (.leaf 1 1 3 50) (.leaf 1 1 3 57)) (.leaf 1 1 3 72))

private theorem treeR2_zeroAnc_c13_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 196 390 3 30 1 19 treeR2_zeroAnc_c13 = true := by
  decide +kernel

private def treeR2_zeroAnc_c14 : RungNoAncTree :=
  (.splitB 244 (.leaf 1 1 3 63) (.leaf 1 1 4 62))

private theorem treeR2_zeroAnc_c14_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 196 293 31 44 1 19 treeR2_zeroAnc_c14 = true := by
  decide +kernel

private def treeR2_zeroAnc_c15 : RungNoAncTree :=
  (.splitT 10 (.splitB 244 (.leaf 1 1 3 68) (.leaf 1 1 3 73)) (.splitB 244 (.leaf 1 1 3 68) (.leaf 1 1 3 73)))

private theorem treeR2_zeroAnc_c15_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 196 293 45 58 1 19 treeR2_zeroAnc_c15 = true := by
  decide +kernel

private def treeR2_zeroAnc_n16 : RungNoAncTree :=
  .splitJ 44 treeR2_zeroAnc_c14 treeR2_zeroAnc_c15

private theorem treeR2_zeroAnc_n16_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 196 293 31 58 1 19 treeR2_zeroAnc_n16 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n16; dsimp only
  rw [show max 31 (3 * 1) = 31 by rfl, show min 293 (800 - 7 * 31) = 293 by rfl,
      show min 58 ((800 - max 196 1) / 7) = 58 by rfl, show min 19 (58 / 3) = 19 by rfl,
      show max 196 (max 1 ((31 - 19 + 1) / 2)) = 196 by rfl]
  rw [treeR2_zeroAnc_c14_ok, treeR2_zeroAnc_c15_ok]; rfl

private def treeR2_zeroAnc_c17 : RungNoAncTree :=
  (.splitJ 44 (.leaf 1 1 4 70) (.splitT 10 (.splitB 342 (.leaf 1 1 4 72) (.leaf 1 1 4 76)) (.splitB 342 (.leaf 1 1 4 72) (.leaf 1 1 4 76))))

private theorem treeR2_zeroAnc_c17_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 294 390 31 58 1 19 treeR2_zeroAnc_c17 = true := by
  decide +kernel

private def treeR2_zeroAnc_n18 : RungNoAncTree :=
  .splitB 293 treeR2_zeroAnc_n16 treeR2_zeroAnc_c17

private theorem treeR2_zeroAnc_n18_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 196 390 31 58 1 19 treeR2_zeroAnc_n18 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n18; dsimp only
  rw [show max 31 (3 * 1) = 31 by rfl, show min 390 (800 - 7 * 31) = 390 by rfl,
      show min 58 ((800 - max 196 1) / 7) = 58 by rfl, show min 19 (58 / 3) = 19 by rfl,
      show max 196 (max 1 ((31 - 19 + 1) / 2)) = 196 by rfl]
  rw [treeR2_zeroAnc_n16_ok, treeR2_zeroAnc_c17_ok]; rfl

private def treeR2_zeroAnc_n19 : RungNoAncTree :=
  .splitJ 30 treeR2_zeroAnc_c13 treeR2_zeroAnc_n18

private theorem treeR2_zeroAnc_n19_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 196 390 3 58 1 19 treeR2_zeroAnc_n19 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n19; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 390 (800 - 7 * 3) = 390 by rfl,
      show min 58 ((800 - max 196 1) / 7) = 58 by rfl, show min 19 (58 / 3) = 19 by rfl,
      show max 196 (max 1 ((3 - 19 + 1) / 2)) = 196 by rfl]
  rw [treeR2_zeroAnc_c13_ok, treeR2_zeroAnc_n18_ok]; rfl

private def treeR2_zeroAnc_n20 : RungNoAncTree :=
  .splitB 195 treeR2_zeroAnc_n12 treeR2_zeroAnc_n19

private theorem treeR2_zeroAnc_n20_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 1 390 3 58 1 38 treeR2_zeroAnc_n20 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n20; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 390 (800 - 7 * 3) = 390 by rfl,
      show min 58 ((800 - max 1 1) / 7) = 58 by rfl, show min 38 (58 / 3) = 19 by rfl,
      show max 1 (max 1 ((3 - 19 + 1) / 2)) = 1 by rfl]
  rw [treeR2_zeroAnc_n12_ok, treeR2_zeroAnc_n19_ok]; rfl

private def treeR2_zeroAnc_c21 : RungNoAncTree :=
  (.splitT 12 (.leaf 1 1 2 66) (.splitB 63 (.leaf 1 1 3 53) (.leaf 1 1 3 59)))

private theorem treeR2_zeroAnc_c21_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 18 109 59 72 1 24 treeR2_zeroAnc_c21 = true := by
  decide +kernel

private def treeR2_zeroAnc_c22 : RungNoAncTree :=
  (.splitB 155 (.leaf 1 1 3 63) (.splitJ 65 (.leaf 1 1 4 58) (.leaf 1 1 4 62)))

private theorem treeR2_zeroAnc_c22_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 110 201 59 72 1 12 treeR2_zeroAnc_c22 = true := by
  decide +kernel

private def treeR2_zeroAnc_c23 : RungNoAncTree :=
  (.splitB 155 (.leaf 1 1 3 63) (.splitJ 65 (.leaf 1 1 4 58) (.leaf 1 1 4 62)))

private theorem treeR2_zeroAnc_c23_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 110 201 59 72 13 24 treeR2_zeroAnc_c23 = true := by
  decide +kernel

private def treeR2_zeroAnc_n24 : RungNoAncTree :=
  .splitT 12 treeR2_zeroAnc_c22 treeR2_zeroAnc_c23

private theorem treeR2_zeroAnc_n24_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 110 201 59 72 1 24 treeR2_zeroAnc_n24 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n24; dsimp only
  rw [show max 59 (3 * 1) = 59 by rfl, show min 201 (800 - 7 * 59) = 201 by rfl,
      show min 72 ((800 - max 110 1) / 7) = 72 by rfl, show min 24 (72 / 3) = 24 by rfl,
      show max 110 (max 1 ((59 - 24 + 1) / 2)) = 110 by rfl]
  rw [treeR2_zeroAnc_c22_ok, treeR2_zeroAnc_c23_ok]; rfl

private def treeR2_zeroAnc_n25 : RungNoAncTree :=
  .splitB 109 treeR2_zeroAnc_c21 treeR2_zeroAnc_n24

private theorem treeR2_zeroAnc_n25_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 16 201 59 72 1 28 treeR2_zeroAnc_n25 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n25; dsimp only
  rw [show max 59 (3 * 1) = 59 by rfl, show min 201 (800 - 7 * 59) = 201 by rfl,
      show min 72 ((800 - max 16 1) / 7) = 72 by rfl, show min 28 (72 / 3) = 24 by rfl,
      show max 16 (max 1 ((59 - 24 + 1) / 2)) = 18 by rfl]
  rw [treeR2_zeroAnc_c21_ok, treeR2_zeroAnc_n24_ok]; rfl

private def treeR2_zeroAnc_c26 : RungNoAncTree :=
  (.splitT 14 (.splitJ 79 (.leaf 1 1 3 66) (.leaf 1 1 4 60)) (.splitJ 79 (.leaf 1 1 3 66) (.leaf 1 1 4 60)))

private theorem treeR2_zeroAnc_c26_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 23 112 73 86 1 28 treeR2_zeroAnc_c26 = true := by
  decide +kernel

private def treeR2_zeroAnc_c27 : RungNoAncTree :=
  (.splitJ 79 (.splitB 157 (.leaf 1 1 4 62) (.leaf 1 1 4 66)) (.splitB 157 (.leaf 1 1 4 66) (.leaf 1 1 4 69)))

private theorem treeR2_zeroAnc_c27_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 113 201 73 86 1 14 treeR2_zeroAnc_c27 = true := by
  decide +kernel

private def treeR2_zeroAnc_c28 : RungNoAncTree :=
  (.splitJ 79 (.splitB 157 (.leaf 1 1 4 62) (.leaf 1 1 4 66)) (.splitB 157 (.leaf 1 1 4 66) (.leaf 1 1 4 69)))

private theorem treeR2_zeroAnc_c28_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 113 201 73 86 15 28 treeR2_zeroAnc_c28 = true := by
  decide +kernel

private def treeR2_zeroAnc_n29 : RungNoAncTree :=
  .splitT 14 treeR2_zeroAnc_c27 treeR2_zeroAnc_c28

private theorem treeR2_zeroAnc_n29_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 113 201 73 86 1 28 treeR2_zeroAnc_n29 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n29; dsimp only
  rw [show max 73 (3 * 1) = 73 by rfl, show min 201 (800 - 7 * 73) = 201 by rfl,
      show min 86 ((800 - max 113 1) / 7) = 86 by rfl, show min 28 (86 / 3) = 28 by rfl,
      show max 113 (max 1 ((73 - 28 + 1) / 2)) = 113 by rfl]
  rw [treeR2_zeroAnc_c27_ok, treeR2_zeroAnc_c28_ok]; rfl

private def treeR2_zeroAnc_n30 : RungNoAncTree :=
  .splitB 112 treeR2_zeroAnc_c26 treeR2_zeroAnc_n29

private theorem treeR2_zeroAnc_n30_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 16 201 73 86 1 28 treeR2_zeroAnc_n30 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n30; dsimp only
  rw [show max 73 (3 * 1) = 73 by rfl, show min 201 (800 - 7 * 73) = 201 by rfl,
      show min 86 ((800 - max 16 1) / 7) = 86 by rfl, show min 28 (86 / 3) = 28 by rfl,
      show max 16 (max 1 ((73 - 28 + 1) / 2)) = 23 by rfl]
  rw [treeR2_zeroAnc_c26_ok, treeR2_zeroAnc_n29_ok]; rfl

private def treeR2_zeroAnc_n31 : RungNoAncTree :=
  .splitJ 72 treeR2_zeroAnc_n25 treeR2_zeroAnc_n30

private theorem treeR2_zeroAnc_n31_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 16 201 59 86 1 28 treeR2_zeroAnc_n31 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n31; dsimp only
  rw [show max 59 (3 * 1) = 59 by rfl, show min 201 (800 - 7 * 59) = 201 by rfl,
      show min 86 ((800 - max 16 1) / 7) = 86 by rfl, show min 28 (86 / 3) = 28 by rfl,
      show max 16 (max 1 ((59 - 28 + 1) / 2)) = 16 by rfl]
  rw [treeR2_zeroAnc_n25_ok, treeR2_zeroAnc_n30_ok]; rfl

private def treeR2_zeroAnc_c32 : RungNoAncTree :=
  (.splitB 248 (.splitJ 65 (.leaf 1 1 4 65) (.leaf 1 1 4 68)) (.splitJ 65 (.leaf 1 1 4 71) (.leaf 1 1 4 72)))

private theorem treeR2_zeroAnc_c32_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 202 294 59 72 1 12 treeR2_zeroAnc_c32 = true := by
  decide +kernel

private def treeR2_zeroAnc_c33 : RungNoAncTree :=
  (.splitB 248 (.splitJ 65 (.leaf 1 1 4 65) (.leaf 1 1 4 68)) (.splitJ 65 (.leaf 1 1 4 71) (.leaf 1 1 4 72)))

private theorem treeR2_zeroAnc_c33_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 202 294 59 72 13 24 treeR2_zeroAnc_c33 = true := by
  decide +kernel

private def treeR2_zeroAnc_n34 : RungNoAncTree :=
  .splitT 12 treeR2_zeroAnc_c32 treeR2_zeroAnc_c33

private theorem treeR2_zeroAnc_n34_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 202 294 59 72 1 28 treeR2_zeroAnc_n34 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n34; dsimp only
  rw [show max 59 (3 * 1) = 59 by rfl, show min 294 (800 - 7 * 59) = 294 by rfl,
      show min 72 ((800 - max 202 1) / 7) = 72 by rfl, show min 28 (72 / 3) = 24 by rfl,
      show max 202 (max 1 ((59 - 24 + 1) / 2)) = 202 by rfl]
  rw [treeR2_zeroAnc_c32_ok, treeR2_zeroAnc_c33_ok]; rfl

private def treeR2_zeroAnc_c35 : RungNoAncTree :=
  (.splitJ 79 (.leaf 1 1 4 70) (.leaf 1 1 4 72))

private theorem treeR2_zeroAnc_c35_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 202 245 73 85 1 14 treeR2_zeroAnc_c35 = true := by
  decide +kernel

private def treeR2_zeroAnc_c36 : RungNoAncTree :=
  (.splitT 7 (.splitB 267 (.leaf 1 1 4 73) (.leaf 1 1 4 74)) (.splitB 267 (.leaf 1 1 4 73) (.leaf 1 1 4 74)))

private theorem treeR2_zeroAnc_c36_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 246 289 73 85 1 14 treeR2_zeroAnc_c36 = true := by
  decide +kernel

private def treeR2_zeroAnc_n37 : RungNoAncTree :=
  .splitB 245 treeR2_zeroAnc_c35 treeR2_zeroAnc_c36

private theorem treeR2_zeroAnc_n37_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 202 289 73 85 1 14 treeR2_zeroAnc_n37 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n37; dsimp only
  rw [show max 73 (3 * 1) = 73 by rfl, show min 289 (800 - 7 * 73) = 289 by rfl,
      show min 85 ((800 - max 202 1) / 7) = 85 by rfl, show min 14 (85 / 3) = 14 by rfl,
      show max 202 (max 1 ((73 - 14 + 1) / 2)) = 202 by rfl]
  rw [treeR2_zeroAnc_c35_ok, treeR2_zeroAnc_c36_ok]; rfl

private def treeR2_zeroAnc_c38 : RungNoAncTree :=
  (.splitJ 79 (.leaf 1 1 4 70) (.leaf 1 1 4 72))

private theorem treeR2_zeroAnc_c38_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 202 245 73 85 15 28 treeR2_zeroAnc_c38 = true := by
  decide +kernel

private def treeR2_zeroAnc_c39 : RungNoAncTree :=
  (.splitT 20 (.splitB 267 (.leaf 1 1 4 73) (.leaf 1 1 4 74)) (.splitB 267 (.leaf 1 1 4 73) (.leaf 1 1 4 74)))

private theorem treeR2_zeroAnc_c39_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 246 289 73 85 15 28 treeR2_zeroAnc_c39 = true := by
  decide +kernel

private def treeR2_zeroAnc_n40 : RungNoAncTree :=
  .splitB 245 treeR2_zeroAnc_c38 treeR2_zeroAnc_c39

private theorem treeR2_zeroAnc_n40_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 202 289 73 85 15 28 treeR2_zeroAnc_n40 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n40; dsimp only
  rw [show max 73 (3 * 15) = 73 by rfl, show min 289 (800 - 7 * 73) = 289 by rfl,
      show min 85 ((800 - max 202 1) / 7) = 85 by rfl, show min 28 (85 / 3) = 28 by rfl,
      show max 202 (max 1 ((73 - 28 + 1) / 2)) = 202 by rfl]
  rw [treeR2_zeroAnc_c38_ok, treeR2_zeroAnc_c39_ok]; rfl

private def treeR2_zeroAnc_n41 : RungNoAncTree :=
  .splitT 14 treeR2_zeroAnc_n37 treeR2_zeroAnc_n40

private theorem treeR2_zeroAnc_n41_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 202 294 73 85 1 28 treeR2_zeroAnc_n41 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n41; dsimp only
  rw [show max 73 (3 * 1) = 73 by rfl, show min 294 (800 - 7 * 73) = 289 by rfl,
      show min 85 ((800 - max 202 1) / 7) = 85 by rfl, show min 28 (85 / 3) = 28 by rfl,
      show max 202 (max 1 ((73 - 28 + 1) / 2)) = 202 by rfl]
  rw [treeR2_zeroAnc_n37_ok, treeR2_zeroAnc_n40_ok]; rfl

private def treeR2_zeroAnc_n42 : RungNoAncTree :=
  .splitJ 72 treeR2_zeroAnc_n34 treeR2_zeroAnc_n41

private theorem treeR2_zeroAnc_n42_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 202 294 59 85 1 28 treeR2_zeroAnc_n42 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n42; dsimp only
  rw [show max 59 (3 * 1) = 59 by rfl, show min 294 (800 - 7 * 59) = 294 by rfl,
      show min 85 ((800 - max 202 1) / 7) = 85 by rfl, show min 28 (85 / 3) = 28 by rfl,
      show max 202 (max 1 ((59 - 28 + 1) / 2)) = 202 by rfl]
  rw [treeR2_zeroAnc_n34_ok, treeR2_zeroAnc_n41_ok]; rfl

private def treeR2_zeroAnc_c43 : RungNoAncTree :=
  (.splitB 341 (.splitJ 65 (.leaf 1 1 4 74) (.leaf 1 1 4 75)) (.leaf 1 1 4 77))

private theorem treeR2_zeroAnc_c43_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 295 387 59 72 1 12 treeR2_zeroAnc_c43 = true := by
  decide +kernel

private def treeR2_zeroAnc_c44 : RungNoAncTree :=
  (.splitB 341 (.splitJ 65 (.leaf 1 1 4 74) (.leaf 1 1 4 75)) (.leaf 1 1 4 77))

private theorem treeR2_zeroAnc_c44_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 295 387 59 72 13 24 treeR2_zeroAnc_c44 = true := by
  decide +kernel

private def treeR2_zeroAnc_n45 : RungNoAncTree :=
  .splitT 12 treeR2_zeroAnc_c43 treeR2_zeroAnc_c44

private theorem treeR2_zeroAnc_n45_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 295 387 59 85 1 28 treeR2_zeroAnc_n45 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n45; dsimp only
  rw [show max 59 (3 * 1) = 59 by rfl, show min 387 (800 - 7 * 59) = 387 by rfl,
      show min 85 ((800 - max 295 1) / 7) = 72 by rfl, show min 28 (72 / 3) = 24 by rfl,
      show max 295 (max 1 ((59 - 24 + 1) / 2)) = 295 by rfl]
  rw [treeR2_zeroAnc_c43_ok, treeR2_zeroAnc_c44_ok]; rfl

private def treeR2_zeroAnc_n46 : RungNoAncTree :=
  .splitB 294 treeR2_zeroAnc_n42 treeR2_zeroAnc_n45

private theorem treeR2_zeroAnc_n46_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 202 387 59 86 1 28 treeR2_zeroAnc_n46 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n46; dsimp only
  rw [show max 59 (3 * 1) = 59 by rfl, show min 387 (800 - 7 * 59) = 387 by rfl,
      show min 86 ((800 - max 202 1) / 7) = 85 by rfl, show min 28 (85 / 3) = 28 by rfl,
      show max 202 (max 1 ((59 - 28 + 1) / 2)) = 202 by rfl]
  rw [treeR2_zeroAnc_n42_ok, treeR2_zeroAnc_n45_ok]; rfl

private def treeR2_zeroAnc_n47 : RungNoAncTree :=
  .splitB 201 treeR2_zeroAnc_n31 treeR2_zeroAnc_n46

private theorem treeR2_zeroAnc_n47_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 11 387 59 86 1 38 treeR2_zeroAnc_n47 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n47; dsimp only
  rw [show max 59 (3 * 1) = 59 by rfl, show min 387 (800 - 7 * 59) = 387 by rfl,
      show min 86 ((800 - max 11 1) / 7) = 86 by rfl, show min 38 (86 / 3) = 28 by rfl,
      show max 11 (max 1 ((59 - 28 + 1) / 2)) = 16 by rfl]
  rw [treeR2_zeroAnc_n31_ok, treeR2_zeroAnc_n46_ok]; rfl

private def treeR2_zeroAnc_c48 : RungNoAncTree :=
  (.splitB 112 (.leaf 1 1 3 72) (.splitT 10 (.splitB 152 (.leaf 1 1 3 74) (.leaf 1 1 4 71)) (.splitB 152 (.leaf 1 1 3 74) (.leaf 1 1 4 71))))

private theorem treeR2_zeroAnc_c48_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 34 191 87 98 1 19 treeR2_zeroAnc_c48 = true := by
  decide +kernel

private def treeR2_zeroAnc_c49 : RungNoAncTree :=
  (.leaf 1 1 4 71)

private theorem treeR2_zeroAnc_c49_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 34 191 99 110 1 19 treeR2_zeroAnc_c49 = true := by
  decide +kernel

private def treeR2_zeroAnc_n50 : RungNoAncTree :=
  .splitJ 98 treeR2_zeroAnc_c48 treeR2_zeroAnc_c49

private theorem treeR2_zeroAnc_n50_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 25 191 87 112 1 19 treeR2_zeroAnc_n50 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n50; dsimp only
  rw [show max 87 (3 * 1) = 87 by rfl, show min 191 (800 - 7 * 87) = 191 by rfl,
      show min 112 ((800 - max 25 1) / 7) = 110 by rfl, show min 19 (110 / 3) = 19 by rfl,
      show max 25 (max 1 ((87 - 19 + 1) / 2)) = 34 by rfl]
  rw [treeR2_zeroAnc_c48_ok, treeR2_zeroAnc_c49_ok]; rfl

private def treeR2_zeroAnc_c51 : RungNoAncTree :=
  (.splitB 108 (.splitJ 98 (.leaf 1 1 3 72) (.leaf 1 1 4 71)) (.splitB 150 (.leaf 1 1 3 74) (.leaf 1 1 4 71)))

private theorem treeR2_zeroAnc_c51_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 25 191 87 112 20 37 treeR2_zeroAnc_c51 = true := by
  decide +kernel

private def treeR2_zeroAnc_n52 : RungNoAncTree :=
  .splitT 19 treeR2_zeroAnc_n50 treeR2_zeroAnc_c51

private theorem treeR2_zeroAnc_n52_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 11 387 87 114 1 38 treeR2_zeroAnc_n52 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n52; dsimp only
  rw [show max 87 (3 * 1) = 87 by rfl, show min 387 (800 - 7 * 87) = 191 by rfl,
      show min 114 ((800 - max 11 1) / 7) = 112 by rfl, show min 38 (112 / 3) = 37 by rfl,
      show max 11 (max 1 ((87 - 37 + 1) / 2)) = 25 by rfl]
  rw [treeR2_zeroAnc_n50_ok, treeR2_zeroAnc_c51_ok]; rfl

private def treeR2_zeroAnc_n53 : RungNoAncTree :=
  .splitJ 86 treeR2_zeroAnc_n47 treeR2_zeroAnc_n52

private theorem treeR2_zeroAnc_n53_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 1 390 59 114 1 38 treeR2_zeroAnc_n53 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n53; dsimp only
  rw [show max 59 (3 * 1) = 59 by rfl, show min 390 (800 - 7 * 59) = 387 by rfl,
      show min 114 ((800 - max 1 1) / 7) = 114 by rfl, show min 38 (114 / 3) = 38 by rfl,
      show max 1 (max 1 ((59 - 38 + 1) / 2)) = 11 by rfl]
  rw [treeR2_zeroAnc_n47_ok, treeR2_zeroAnc_n52_ok]; rfl

private def treeR2_zeroAnc_n54 : RungNoAncTree :=
  .splitJ 58 treeR2_zeroAnc_n20 treeR2_zeroAnc_n53

private theorem treeR2_zeroAnc_n54_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 1 390 3 114 1 38 treeR2_zeroAnc_n54 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n54; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 390 (800 - 7 * 3) = 390 by rfl,
      show min 114 ((800 - max 1 1) / 7) = 114 by rfl, show min 38 (114 / 3) = 38 by rfl,
      show max 1 (max 1 ((3 - 38 + 1) / 2)) = 1 by rfl]
  rw [treeR2_zeroAnc_n20_ok, treeR2_zeroAnc_n53_ok]; rfl

private def treeR2_zeroAnc_c55 : RungNoAncTree :=
  (.splitB 488 (.leaf 1 1 4 76) (.leaf 1 1 4 79))

private theorem treeR2_zeroAnc_c55_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 391 585 3 30 1 19 treeR2_zeroAnc_c55 = true := by
  decide +kernel

private def treeR2_zeroAnc_c56 : RungNoAncTree :=
  (.splitJ 44 (.leaf 1 1 4 78) (.splitT 10 (.splitB 438 (.leaf 1 1 4 78) (.leaf 1 1 4 79)) (.splitB 438 (.leaf 1 1 4 78) (.leaf 1 1 4 79))))

private theorem treeR2_zeroAnc_c56_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 391 487 31 58 1 19 treeR2_zeroAnc_c56 = true := by
  decide +kernel

private def treeR2_zeroAnc_c57 : RungNoAncTree :=
  (.leaf 1 1 4 80)

private theorem treeR2_zeroAnc_c57_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 488 583 31 58 1 19 treeR2_zeroAnc_c57 = true := by
  decide +kernel

private def treeR2_zeroAnc_n58 : RungNoAncTree :=
  .splitB 487 treeR2_zeroAnc_c56 treeR2_zeroAnc_c57

private theorem treeR2_zeroAnc_n58_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 391 585 31 58 1 19 treeR2_zeroAnc_n58 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n58; dsimp only
  rw [show max 31 (3 * 1) = 31 by rfl, show min 585 (800 - 7 * 31) = 583 by rfl,
      show min 58 ((800 - max 391 1) / 7) = 58 by rfl, show min 19 (58 / 3) = 19 by rfl,
      show max 391 (max 1 ((31 - 19 + 1) / 2)) = 391 by rfl]
  rw [treeR2_zeroAnc_c56_ok, treeR2_zeroAnc_c57_ok]; rfl

private def treeR2_zeroAnc_n59 : RungNoAncTree :=
  .splitJ 30 treeR2_zeroAnc_c55 treeR2_zeroAnc_n58

private theorem treeR2_zeroAnc_n59_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 391 585 3 58 1 19 treeR2_zeroAnc_n59 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n59; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 585 (800 - 7 * 3) = 585 by rfl,
      show min 58 ((800 - max 391 1) / 7) = 58 by rfl, show min 19 (58 / 3) = 19 by rfl,
      show max 391 (max 1 ((3 - 19 + 1) / 2)) = 391 by rfl]
  rw [treeR2_zeroAnc_c55_ok, treeR2_zeroAnc_n58_ok]; rfl

private def treeR2_zeroAnc_c60 : RungNoAncTree :=
  (.leaf 1 1 4 81)

private theorem treeR2_zeroAnc_c60_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 586 779 3 58 1 19 treeR2_zeroAnc_c60 = true := by
  decide +kernel

private def treeR2_zeroAnc_n61 : RungNoAncTree :=
  .splitB 585 treeR2_zeroAnc_n59 treeR2_zeroAnc_c60

private theorem treeR2_zeroAnc_n61_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 391 779 3 114 1 38 treeR2_zeroAnc_n61 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n61; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 779 (800 - 7 * 3) = 779 by rfl,
      show min 114 ((800 - max 391 1) / 7) = 58 by rfl, show min 38 (58 / 3) = 19 by rfl,
      show max 391 (max 1 ((3 - 19 + 1) / 2)) = 391 by rfl]
  rw [treeR2_zeroAnc_n59_ok, treeR2_zeroAnc_c60_ok]; rfl

private def treeR2_zeroAnc_n62 : RungNoAncTree :=
  .splitB 390 treeR2_zeroAnc_n54 treeR2_zeroAnc_n61

private theorem treeR2_zeroAnc_n62_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 1 779 3 114 1 38 treeR2_zeroAnc_n62 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n62; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 779 (800 - 7 * 3) = 779 by rfl,
      show min 114 ((800 - max 1 1) / 7) = 114 by rfl, show min 38 (114 / 3) = 38 by rfl,
      show max 1 (max 1 ((3 - 38 + 1) / 2)) = 1 by rfl]
  rw [treeR2_zeroAnc_n54_ok, treeR2_zeroAnc_n61_ok]; rfl

def treeR2_zeroAnc : RungNoAncTree := treeR2_zeroAnc_n62

theorem treeR2_zeroAnc_ok :
    checkRungZeroAncTree 800 765000000000 1 25 (32160, 13920, 0) 8 false 1 779 3 114 1 38 treeR2_zeroAnc = true :=
  treeR2_zeroAnc_n62_ok

end Koala6978.Jet4.Subcase2bBudgets
