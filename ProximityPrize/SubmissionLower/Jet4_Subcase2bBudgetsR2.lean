import ProximityPrize.SubmissionLower.Jet4_Subcase2bBudgets

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 25000

namespace Koala6978.Jet4.Subcase2bBudgets

private def treeR2_zeroAnc_c0 : RungNoAncTree :=
  (.splitB 47 (.splitJ 9 (.splitB 24 (.leaf 0 1 1 1) (.leaf 0 1 1 1)) (.leaf 0 1 1 1)) (.splitJ 9 (.leaf 0 1 1 1) (.leaf 0 1 1 1)))

private theorem treeR2_zeroAnc_c0_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 1 94 3 16 1 9 treeR2_zeroAnc_c0 = true := by
  decide +kernel

private def treeR2_zeroAnc_c1 : RungNoAncTree :=
  (.splitB 49 (.splitJ 23 (.leaf 0 1 1 1) (.leaf 0 1 1 1)) (.splitJ 23 (.leaf 0 1 1 1) (.leaf 1 1 1 51)))

private theorem treeR2_zeroAnc_c1_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 1 94 17 29 1 9 treeR2_zeroAnc_c1 = true := by
  decide +kernel

private def treeR2_zeroAnc_n2 : RungNoAncTree :=
  .splitJ 16 treeR2_zeroAnc_c0 treeR2_zeroAnc_c1

private theorem treeR2_zeroAnc_n2_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 1 94 3 29 1 9 treeR2_zeroAnc_n2 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n2; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 94 (766 - 7 * 3) = 94 by rfl,
      show min 29 ((766 - max 1 1) / 7) = 29 by rfl, show min 9 (29 / 3) = 9 by rfl,
      show max 1 (max 1 ((3 - 9 + 1) / 2)) = 1 by rfl]
  rw [treeR2_zeroAnc_c0_ok, treeR2_zeroAnc_c1_ok]; rfl

private def treeR2_zeroAnc_c3 : RungNoAncTree :=
  (.splitJ 16 (.splitB 141 (.splitJ 9 (.leaf 0 1 1 1) (.leaf 0 1 1 1)) (.leaf 1 1 2 52)) (.splitB 141 (.splitJ 23 (.leaf 1 1 1 56) (.leaf 1 1 2 48)) (.leaf 1 1 2 60)))

private theorem treeR2_zeroAnc_c3_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 95 187 3 29 1 9 treeR2_zeroAnc_c3 = true := by
  decide +kernel

private def treeR2_zeroAnc_n4 : RungNoAncTree :=
  .splitB 94 treeR2_zeroAnc_n2 treeR2_zeroAnc_c3

private theorem treeR2_zeroAnc_n4_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 1 187 3 29 1 18 treeR2_zeroAnc_n4 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n4; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 187 (766 - 7 * 3) = 187 by rfl,
      show min 29 ((766 - max 1 1) / 7) = 29 by rfl, show min 18 (29 / 3) = 9 by rfl,
      show max 1 (max 1 ((3 - 9 + 1) / 2)) = 1 by rfl]
  rw [treeR2_zeroAnc_n2_ok, treeR2_zeroAnc_c3_ok]; rfl

private def treeR2_zeroAnc_c5 : RungNoAncTree :=
  (.splitT 7 (.splitJ 36 (.splitB 54 (.leaf 0 1 1 1) (.leaf 1 1 1 58)) (.splitB 56 (.leaf 1 1 2 44) (.leaf 1 1 2 54))) (.splitJ 36 (.splitB 53 (.leaf 0 1 1 1) (.leaf 1 1 1 58)) (.splitB 54 (.leaf 1 1 2 44) (.leaf 1 1 2 54))))

private theorem treeR2_zeroAnc_c5_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 8 97 30 43 1 14 treeR2_zeroAnc_c5 = true := by
  decide +kernel

private def treeR2_zeroAnc_c6 : RungNoAncTree :=
  (.splitT 7 (.splitJ 36 (.splitB 142 (.leaf 1 1 2 56) (.leaf 1 1 3 51)) (.splitB 142 (.leaf 1 1 2 62) (.leaf 1 1 3 57))) (.splitJ 36 (.splitB 142 (.leaf 1 1 2 56) (.leaf 1 1 3 51)) (.splitB 142 (.leaf 1 1 2 62) (.leaf 1 1 3 58))))

private theorem treeR2_zeroAnc_c6_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 98 187 30 43 1 14 treeR2_zeroAnc_c6 = true := by
  decide +kernel

private def treeR2_zeroAnc_n7 : RungNoAncTree :=
  .splitB 97 treeR2_zeroAnc_c5 treeR2_zeroAnc_c6

private theorem treeR2_zeroAnc_n7_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 6 187 30 43 1 18 treeR2_zeroAnc_n7 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n7; dsimp only
  rw [show max 30 (3 * 1) = 30 by rfl, show min 187 (766 - 7 * 30) = 187 by rfl,
      show min 43 ((766 - max 6 1) / 7) = 43 by rfl, show min 18 (43 / 3) = 14 by rfl,
      show max 6 (max 1 ((30 - 14 + 1) / 2)) = 8 by rfl]
  rw [treeR2_zeroAnc_c5_ok, treeR2_zeroAnc_c6_ok]; rfl

private def treeR2_zeroAnc_c8 : RungNoAncTree :=
  (.splitT 9 (.splitJ 50 (.splitB 59 (.leaf 1 1 2 56) (.leaf 1 1 2 62)) (.leaf 1 1 2 64)) (.splitB 56 (.leaf 1 1 2 56) (.leaf 1 1 2 62)))

private theorem treeR2_zeroAnc_c8_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 13 100 44 56 1 18 treeR2_zeroAnc_c8 = true := by
  decide +kernel

private def treeR2_zeroAnc_c9 : RungNoAncTree :=
  (.splitT 9 (.splitB 144 (.splitJ 50 (.leaf 1 1 2 67) (.leaf 1 1 3 60)) (.splitJ 50 (.leaf 1 1 3 63) (.leaf 1 1 3 67))) (.splitB 144 (.splitJ 50 (.leaf 1 1 2 67) (.leaf 1 1 3 60)) (.splitJ 50 (.leaf 1 1 3 63) (.leaf 1 1 3 67))))

private theorem treeR2_zeroAnc_c9_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 101 187 44 56 1 18 treeR2_zeroAnc_c9 = true := by
  decide +kernel

private def treeR2_zeroAnc_n10 : RungNoAncTree :=
  .splitB 100 treeR2_zeroAnc_c8 treeR2_zeroAnc_c9

private theorem treeR2_zeroAnc_n10_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 6 187 44 56 1 18 treeR2_zeroAnc_n10 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n10; dsimp only
  rw [show max 44 (3 * 1) = 44 by rfl, show min 187 (766 - 7 * 44) = 187 by rfl,
      show min 56 ((766 - max 6 1) / 7) = 56 by rfl, show min 18 (56 / 3) = 18 by rfl,
      show max 6 (max 1 ((44 - 18 + 1) / 2)) = 13 by rfl]
  rw [treeR2_zeroAnc_c8_ok, treeR2_zeroAnc_c9_ok]; rfl

private def treeR2_zeroAnc_n11 : RungNoAncTree :=
  .splitJ 43 treeR2_zeroAnc_n7 treeR2_zeroAnc_n10

private theorem treeR2_zeroAnc_n11_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 1 187 30 56 1 18 treeR2_zeroAnc_n11 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n11; dsimp only
  rw [show max 30 (3 * 1) = 30 by rfl, show min 187 (766 - 7 * 30) = 187 by rfl,
      show min 56 ((766 - max 1 1) / 7) = 56 by rfl, show min 18 (56 / 3) = 18 by rfl,
      show max 1 (max 1 ((30 - 18 + 1) / 2)) = 6 by rfl]
  rw [treeR2_zeroAnc_n7_ok, treeR2_zeroAnc_n10_ok]; rfl

private def treeR2_zeroAnc_n12 : RungNoAncTree :=
  .splitJ 29 treeR2_zeroAnc_n4 treeR2_zeroAnc_n11

private theorem treeR2_zeroAnc_n12_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 1 187 3 56 1 18 treeR2_zeroAnc_n12 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n12; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 187 (766 - 7 * 3) = 187 by rfl,
      show min 56 ((766 - max 1 1) / 7) = 56 by rfl, show min 18 (56 / 3) = 18 by rfl,
      show max 1 (max 1 ((3 - 18 + 1) / 2)) = 1 by rfl]
  rw [treeR2_zeroAnc_n4_ok, treeR2_zeroAnc_n11_ok]; rfl

private def treeR2_zeroAnc_c13 : RungNoAncTree :=
  (.splitB 280 (.splitJ 16 (.leaf 1 1 3 51) (.leaf 1 1 2 70)) (.splitJ 16 (.leaf 1 1 4 67) (.leaf 1 1 4 70)))

private theorem treeR2_zeroAnc_c13_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 188 373 3 29 1 18 treeR2_zeroAnc_c13 = true := by
  decide +kernel

private def treeR2_zeroAnc_c14 : RungNoAncTree :=
  (.splitT 7 (.splitB 234 (.splitJ 36 (.leaf 1 1 3 65) (.leaf 1 1 3 68)) (.leaf 1 1 3 73)) (.splitB 234 (.splitJ 36 (.leaf 1 1 3 66) (.leaf 1 1 3 68)) (.leaf 1 1 3 73)))

private theorem treeR2_zeroAnc_c14_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 188 280 30 43 1 18 treeR2_zeroAnc_c14 = true := by
  decide +kernel

private def treeR2_zeroAnc_c15 : RungNoAncTree :=
  (.splitT 9 (.splitB 234 (.splitJ 50 (.leaf 1 1 3 70) (.leaf 1 1 3 72)) (.splitJ 50 (.leaf 1 1 4 69) (.leaf 1 1 3 76))) (.splitB 234 (.splitJ 50 (.leaf 1 1 3 70) (.leaf 1 1 3 72)) (.splitJ 50 (.leaf 1 1 4 69) (.leaf 1 1 3 76))))

private theorem treeR2_zeroAnc_c15_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 188 280 44 56 1 18 treeR2_zeroAnc_c15 = true := by
  decide +kernel

private def treeR2_zeroAnc_n16 : RungNoAncTree :=
  .splitJ 43 treeR2_zeroAnc_c14 treeR2_zeroAnc_c15

private theorem treeR2_zeroAnc_n16_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 188 280 30 56 1 18 treeR2_zeroAnc_n16 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n16; dsimp only
  rw [show max 30 (3 * 1) = 30 by rfl, show min 280 (766 - 7 * 30) = 280 by rfl,
      show min 56 ((766 - max 188 1) / 7) = 56 by rfl, show min 18 (56 / 3) = 18 by rfl,
      show max 188 (max 1 ((30 - 18 + 1) / 2)) = 188 by rfl]
  rw [treeR2_zeroAnc_c14_ok, treeR2_zeroAnc_c15_ok]; rfl

private def treeR2_zeroAnc_c17 : RungNoAncTree :=
  (.splitT 7 (.splitB 327 (.leaf 1 1 4 72) (.leaf 1 1 4 77)) (.splitB 327 (.leaf 1 1 4 72) (.leaf 1 1 4 77)))

private theorem treeR2_zeroAnc_c17_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 281 373 30 43 1 18 treeR2_zeroAnc_c17 = true := by
  decide +kernel

private def treeR2_zeroAnc_c18 : RungNoAncTree :=
  (.splitB 327 (.splitJ 50 (.leaf 1 1 4 75) (.leaf 1 1 3 79)) (.splitJ 50 (.leaf 1 1 4 79) (.splitT 5 (.splitB 350 (.leaf 1 1 4 79) (.leaf 1 1 4 80)) (.splitB 350 (.leaf 1 1 4 79) (.leaf 1 1 4 80)))))

private theorem treeR2_zeroAnc_c18_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 281 373 44 56 1 9 treeR2_zeroAnc_c18 = true := by
  decide +kernel

private def treeR2_zeroAnc_c19 : RungNoAncTree :=
  (.splitB 327 (.splitJ 50 (.leaf 1 1 4 75) (.leaf 1 1 3 79)) (.splitJ 50 (.leaf 1 1 4 79) (.splitT 14 (.splitB 350 (.leaf 1 1 4 79) (.leaf 1 1 4 80)) (.splitB 350 (.leaf 1 1 4 79) (.leaf 1 1 4 80)))))

private theorem treeR2_zeroAnc_c19_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 281 373 44 56 10 18 treeR2_zeroAnc_c19 = true := by
  decide +kernel

private def treeR2_zeroAnc_n20 : RungNoAncTree :=
  .splitT 9 treeR2_zeroAnc_c18 treeR2_zeroAnc_c19

private theorem treeR2_zeroAnc_n20_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 281 373 44 56 1 18 treeR2_zeroAnc_n20 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n20; dsimp only
  rw [show max 44 (3 * 1) = 44 by rfl, show min 373 (766 - 7 * 44) = 373 by rfl,
      show min 56 ((766 - max 281 1) / 7) = 56 by rfl, show min 18 (56 / 3) = 18 by rfl,
      show max 281 (max 1 ((44 - 18 + 1) / 2)) = 281 by rfl]
  rw [treeR2_zeroAnc_c18_ok, treeR2_zeroAnc_c19_ok]; rfl

private def treeR2_zeroAnc_n21 : RungNoAncTree :=
  .splitJ 43 treeR2_zeroAnc_c17 treeR2_zeroAnc_n20

private theorem treeR2_zeroAnc_n21_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 281 373 30 56 1 18 treeR2_zeroAnc_n21 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n21; dsimp only
  rw [show max 30 (3 * 1) = 30 by rfl, show min 373 (766 - 7 * 30) = 373 by rfl,
      show min 56 ((766 - max 281 1) / 7) = 56 by rfl, show min 18 (56 / 3) = 18 by rfl,
      show max 281 (max 1 ((30 - 18 + 1) / 2)) = 281 by rfl]
  rw [treeR2_zeroAnc_c17_ok, treeR2_zeroAnc_n20_ok]; rfl

private def treeR2_zeroAnc_n22 : RungNoAncTree :=
  .splitB 280 treeR2_zeroAnc_n16 treeR2_zeroAnc_n21

private theorem treeR2_zeroAnc_n22_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 188 373 30 56 1 18 treeR2_zeroAnc_n22 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n22; dsimp only
  rw [show max 30 (3 * 1) = 30 by rfl, show min 373 (766 - 7 * 30) = 373 by rfl,
      show min 56 ((766 - max 188 1) / 7) = 56 by rfl, show min 18 (56 / 3) = 18 by rfl,
      show max 188 (max 1 ((30 - 18 + 1) / 2)) = 188 by rfl]
  rw [treeR2_zeroAnc_n16_ok, treeR2_zeroAnc_n21_ok]; rfl

private def treeR2_zeroAnc_n23 : RungNoAncTree :=
  .splitJ 29 treeR2_zeroAnc_c13 treeR2_zeroAnc_n22

private theorem treeR2_zeroAnc_n23_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 188 373 3 56 1 18 treeR2_zeroAnc_n23 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n23; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 373 (766 - 7 * 3) = 373 by rfl,
      show min 56 ((766 - max 188 1) / 7) = 56 by rfl, show min 18 (56 / 3) = 18 by rfl,
      show max 188 (max 1 ((3 - 18 + 1) / 2)) = 188 by rfl]
  rw [treeR2_zeroAnc_c13_ok, treeR2_zeroAnc_n22_ok]; rfl

private def treeR2_zeroAnc_n24 : RungNoAncTree :=
  .splitB 187 treeR2_zeroAnc_n12 treeR2_zeroAnc_n23

private theorem treeR2_zeroAnc_n24_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 1 373 3 56 1 36 treeR2_zeroAnc_n24 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n24; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 373 (766 - 7 * 3) = 373 by rfl,
      show min 56 ((766 - max 1 1) / 7) = 56 by rfl, show min 36 (56 / 3) = 18 by rfl,
      show max 1 (max 1 ((3 - 18 + 1) / 2)) = 1 by rfl]
  rw [treeR2_zeroAnc_n12_ok, treeR2_zeroAnc_n23_ok]; rfl

private def treeR2_zeroAnc_c25 : RungNoAncTree :=
  (.splitT 7 (.splitJ 63 (.leaf 1 1 2 68) (.leaf 1 1 2 72)) (.splitJ 63 (.leaf 1 1 2 68) (.leaf 1 1 2 71)))

private theorem treeR2_zeroAnc_c25_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 22 106 57 70 1 14 treeR2_zeroAnc_c25 = true := by
  decide +kernel

private def treeR2_zeroAnc_c26 : RungNoAncTree :=
  (.splitB 149 (.leaf 1 1 3 66) (.splitT 4 (.splitJ 60 (.leaf 1 1 3 70) (.leaf 1 1 3 72)) (.splitJ 60 (.leaf 1 1 3 70) (.leaf 1 1 3 72))))

private theorem treeR2_zeroAnc_c26_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 107 191 57 63 1 7 treeR2_zeroAnc_c26 = true := by
  decide +kernel

private def treeR2_zeroAnc_c27 : RungNoAncTree :=
  (.splitB 149 (.leaf 1 1 3 70) (.splitT 4 (.splitJ 67 (.leaf 1 1 3 73) (.leaf 1 1 3 74)) (.splitJ 67 (.leaf 1 1 3 73) (.leaf 1 1 3 74))))

private theorem treeR2_zeroAnc_c27_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 107 191 64 70 1 7 treeR2_zeroAnc_c27 = true := by
  decide +kernel

private def treeR2_zeroAnc_n28 : RungNoAncTree :=
  .splitJ 63 treeR2_zeroAnc_c26 treeR2_zeroAnc_c27

private theorem treeR2_zeroAnc_n28_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 107 191 57 70 1 7 treeR2_zeroAnc_n28 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n28; dsimp only
  rw [show max 57 (3 * 1) = 57 by rfl, show min 191 (766 - 7 * 57) = 191 by rfl,
      show min 70 ((766 - max 107 1) / 7) = 70 by rfl, show min 7 (70 / 3) = 7 by rfl,
      show max 107 (max 1 ((57 - 7 + 1) / 2)) = 107 by rfl]
  rw [treeR2_zeroAnc_c26_ok, treeR2_zeroAnc_c27_ok]; rfl

private def treeR2_zeroAnc_c29 : RungNoAncTree :=
  (.splitB 149 (.leaf 1 1 3 66) (.splitT 11 (.splitJ 60 (.leaf 1 1 3 70) (.leaf 1 1 3 72)) (.splitJ 60 (.leaf 1 1 3 70) (.leaf 1 1 3 72))))

private theorem treeR2_zeroAnc_c29_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 107 191 57 63 8 14 treeR2_zeroAnc_c29 = true := by
  decide +kernel

private def treeR2_zeroAnc_c30 : RungNoAncTree :=
  (.splitB 149 (.leaf 1 1 3 70) (.splitT 11 (.splitJ 67 (.leaf 1 1 3 73) (.leaf 1 1 3 74)) (.splitJ 67 (.leaf 1 1 3 73) (.leaf 1 1 3 74))))

private theorem treeR2_zeroAnc_c30_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 107 191 64 70 8 14 treeR2_zeroAnc_c30 = true := by
  decide +kernel

private def treeR2_zeroAnc_n31 : RungNoAncTree :=
  .splitJ 63 treeR2_zeroAnc_c29 treeR2_zeroAnc_c30

private theorem treeR2_zeroAnc_n31_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 107 191 57 70 8 14 treeR2_zeroAnc_n31 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n31; dsimp only
  rw [show max 57 (3 * 8) = 57 by rfl, show min 191 (766 - 7 * 57) = 191 by rfl,
      show min 70 ((766 - max 107 1) / 7) = 70 by rfl, show min 14 (70 / 3) = 14 by rfl,
      show max 107 (max 1 ((57 - 14 + 1) / 2)) = 107 by rfl]
  rw [treeR2_zeroAnc_c29_ok, treeR2_zeroAnc_c30_ok]; rfl

private def treeR2_zeroAnc_n32 : RungNoAncTree :=
  .splitT 7 treeR2_zeroAnc_n28 treeR2_zeroAnc_n31

private theorem treeR2_zeroAnc_n32_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 107 191 57 70 1 14 treeR2_zeroAnc_n32 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n32; dsimp only
  rw [show max 57 (3 * 1) = 57 by rfl, show min 191 (766 - 7 * 57) = 191 by rfl,
      show min 70 ((766 - max 107 1) / 7) = 70 by rfl, show min 14 (70 / 3) = 14 by rfl,
      show max 107 (max 1 ((57 - 14 + 1) / 2)) = 107 by rfl]
  rw [treeR2_zeroAnc_n28_ok, treeR2_zeroAnc_n31_ok]; rfl

private def treeR2_zeroAnc_n33 : RungNoAncTree :=
  .splitB 106 treeR2_zeroAnc_c25 treeR2_zeroAnc_n32

private theorem treeR2_zeroAnc_n33_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 22 191 57 70 1 14 treeR2_zeroAnc_n33 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n33; dsimp only
  rw [show max 57 (3 * 1) = 57 by rfl, show min 191 (766 - 7 * 57) = 191 by rfl,
      show min 70 ((766 - max 22 1) / 7) = 70 by rfl, show min 14 (70 / 3) = 14 by rfl,
      show max 22 (max 1 ((57 - 14 + 1) / 2)) = 22 by rfl]
  rw [treeR2_zeroAnc_c25_ok, treeR2_zeroAnc_n32_ok]; rfl

private def treeR2_zeroAnc_c34 : RungNoAncTree :=
  (.splitT 7 (.splitJ 77 (.splitB 71 (.leaf 1 1 3 69) (.leaf 1 1 3 71)) (.leaf 1 1 3 72)) (.splitJ 77 (.splitB 69 (.leaf 1 1 3 69) (.leaf 1 1 3 71)) (.leaf 1 1 3 72)))

private theorem treeR2_zeroAnc_c34_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 29 110 71 83 1 14 treeR2_zeroAnc_c34 = true := by
  decide +kernel

private def treeR2_zeroAnc_c35 : RungNoAncTree :=
  (.splitB 151 (.leaf 1 1 3 73) (.splitT 4 (.splitJ 74 (.leaf 1 1 3 75) (.leaf 1 1 3 76)) (.splitJ 74 (.leaf 1 1 3 75) (.leaf 1 1 3 76))))

private theorem treeR2_zeroAnc_c35_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 111 191 71 77 1 7 treeR2_zeroAnc_c35 = true := by
  decide +kernel

private def treeR2_zeroAnc_c36 : RungNoAncTree :=
  (.splitT 4 (.splitB 131 (.leaf 1 1 4 69) (.leaf 1 1 4 71)) (.splitB 131 (.leaf 1 1 4 69) (.leaf 1 1 4 71)))

private theorem treeR2_zeroAnc_c36_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 111 151 78 83 1 7 treeR2_zeroAnc_c36 = true := by
  decide +kernel

private def treeR2_zeroAnc_c37 : RungNoAncTree :=
  (.splitT 4 (.splitB 171 (.leaf 1 1 3 77) (.splitJ 80 (.leaf 1 1 4 73) (.leaf 1 1 3 78))) (.splitB 171 (.leaf 1 1 3 77) (.splitJ 80 (.leaf 1 1 4 73) (.leaf 1 1 3 78))))

private theorem treeR2_zeroAnc_c37_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 152 191 78 83 1 7 treeR2_zeroAnc_c37 = true := by
  decide +kernel

private def treeR2_zeroAnc_n38 : RungNoAncTree :=
  .splitB 151 treeR2_zeroAnc_c36 treeR2_zeroAnc_c37

private theorem treeR2_zeroAnc_n38_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 111 191 78 83 1 7 treeR2_zeroAnc_n38 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n38; dsimp only
  rw [show max 78 (3 * 1) = 78 by rfl, show min 191 (766 - 7 * 78) = 191 by rfl,
      show min 83 ((766 - max 111 1) / 7) = 83 by rfl, show min 7 (83 / 3) = 7 by rfl,
      show max 111 (max 1 ((78 - 7 + 1) / 2)) = 111 by rfl]
  rw [treeR2_zeroAnc_c36_ok, treeR2_zeroAnc_c37_ok]; rfl

private def treeR2_zeroAnc_n39 : RungNoAncTree :=
  .splitJ 77 treeR2_zeroAnc_c35 treeR2_zeroAnc_n38

private theorem treeR2_zeroAnc_n39_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 111 191 71 83 1 7 treeR2_zeroAnc_n39 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n39; dsimp only
  rw [show max 71 (3 * 1) = 71 by rfl, show min 191 (766 - 7 * 71) = 191 by rfl,
      show min 83 ((766 - max 111 1) / 7) = 83 by rfl, show min 7 (83 / 3) = 7 by rfl,
      show max 111 (max 1 ((71 - 7 + 1) / 2)) = 111 by rfl]
  rw [treeR2_zeroAnc_c35_ok, treeR2_zeroAnc_n38_ok]; rfl

private def treeR2_zeroAnc_c40 : RungNoAncTree :=
  (.splitB 151 (.leaf 1 1 3 73) (.splitT 11 (.splitJ 74 (.leaf 1 1 3 75) (.leaf 1 1 3 76)) (.splitJ 74 (.leaf 1 1 3 75) (.leaf 1 1 3 76))))

private theorem treeR2_zeroAnc_c40_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 111 191 71 77 8 14 treeR2_zeroAnc_c40 = true := by
  decide +kernel

private def treeR2_zeroAnc_c41 : RungNoAncTree :=
  (.splitT 11 (.splitB 131 (.leaf 1 1 4 69) (.leaf 1 1 4 71)) (.splitB 131 (.leaf 1 1 4 69) (.leaf 1 1 4 71)))

private theorem treeR2_zeroAnc_c41_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 111 151 78 83 8 14 treeR2_zeroAnc_c41 = true := by
  decide +kernel

private def treeR2_zeroAnc_c42 : RungNoAncTree :=
  (.splitT 11 (.splitB 171 (.leaf 1 1 3 77) (.splitJ 80 (.leaf 1 1 4 73) (.leaf 1 1 3 78))) (.splitB 171 (.leaf 1 1 3 77) (.splitJ 80 (.leaf 1 1 4 73) (.leaf 1 1 3 78))))

private theorem treeR2_zeroAnc_c42_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 152 191 78 83 8 14 treeR2_zeroAnc_c42 = true := by
  decide +kernel

private def treeR2_zeroAnc_n43 : RungNoAncTree :=
  .splitB 151 treeR2_zeroAnc_c41 treeR2_zeroAnc_c42

private theorem treeR2_zeroAnc_n43_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 111 191 78 83 8 14 treeR2_zeroAnc_n43 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n43; dsimp only
  rw [show max 78 (3 * 8) = 78 by rfl, show min 191 (766 - 7 * 78) = 191 by rfl,
      show min 83 ((766 - max 111 1) / 7) = 83 by rfl, show min 14 (83 / 3) = 14 by rfl,
      show max 111 (max 1 ((78 - 14 + 1) / 2)) = 111 by rfl]
  rw [treeR2_zeroAnc_c41_ok, treeR2_zeroAnc_c42_ok]; rfl

private def treeR2_zeroAnc_n44 : RungNoAncTree :=
  .splitJ 77 treeR2_zeroAnc_c40 treeR2_zeroAnc_n43

private theorem treeR2_zeroAnc_n44_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 111 191 71 83 8 14 treeR2_zeroAnc_n44 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n44; dsimp only
  rw [show max 71 (3 * 8) = 71 by rfl, show min 191 (766 - 7 * 71) = 191 by rfl,
      show min 83 ((766 - max 111 1) / 7) = 83 by rfl, show min 14 (83 / 3) = 14 by rfl,
      show max 111 (max 1 ((71 - 14 + 1) / 2)) = 111 by rfl]
  rw [treeR2_zeroAnc_c40_ok, treeR2_zeroAnc_n43_ok]; rfl

private def treeR2_zeroAnc_n45 : RungNoAncTree :=
  .splitT 7 treeR2_zeroAnc_n39 treeR2_zeroAnc_n44

private theorem treeR2_zeroAnc_n45_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 111 191 71 83 1 14 treeR2_zeroAnc_n45 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n45; dsimp only
  rw [show max 71 (3 * 1) = 71 by rfl, show min 191 (766 - 7 * 71) = 191 by rfl,
      show min 83 ((766 - max 111 1) / 7) = 83 by rfl, show min 14 (83 / 3) = 14 by rfl,
      show max 111 (max 1 ((71 - 14 + 1) / 2)) = 111 by rfl]
  rw [treeR2_zeroAnc_n39_ok, treeR2_zeroAnc_n44_ok]; rfl

private def treeR2_zeroAnc_n46 : RungNoAncTree :=
  .splitB 110 treeR2_zeroAnc_c34 treeR2_zeroAnc_n45

private theorem treeR2_zeroAnc_n46_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 22 191 71 83 1 14 treeR2_zeroAnc_n46 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n46; dsimp only
  rw [show max 71 (3 * 1) = 71 by rfl, show min 191 (766 - 7 * 71) = 191 by rfl,
      show min 83 ((766 - max 22 1) / 7) = 83 by rfl, show min 14 (83 / 3) = 14 by rfl,
      show max 22 (max 1 ((71 - 14 + 1) / 2)) = 29 by rfl]
  rw [treeR2_zeroAnc_c34_ok, treeR2_zeroAnc_n45_ok]; rfl

private def treeR2_zeroAnc_n47 : RungNoAncTree :=
  .splitJ 70 treeR2_zeroAnc_n33 treeR2_zeroAnc_n46

private theorem treeR2_zeroAnc_n47_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 15 191 57 83 1 14 treeR2_zeroAnc_n47 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n47; dsimp only
  rw [show max 57 (3 * 1) = 57 by rfl, show min 191 (766 - 7 * 57) = 191 by rfl,
      show min 83 ((766 - max 15 1) / 7) = 83 by rfl, show min 14 (83 / 3) = 14 by rfl,
      show max 15 (max 1 ((57 - 14 + 1) / 2)) = 22 by rfl]
  rw [treeR2_zeroAnc_n33_ok, treeR2_zeroAnc_n46_ok]; rfl

private def treeR2_zeroAnc_c48 : RungNoAncTree :=
  (.splitJ 63 (.leaf 1 1 2 68) (.leaf 1 1 2 71))

private theorem treeR2_zeroAnc_c48_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 17 104 57 70 15 23 treeR2_zeroAnc_c48 = true := by
  decide +kernel

private def treeR2_zeroAnc_c49 : RungNoAncTree :=
  (.splitB 148 (.leaf 1 1 3 66) (.splitT 18 (.splitJ 60 (.leaf 1 1 3 70) (.leaf 1 1 3 72)) (.splitJ 60 (.leaf 1 1 3 70) (.leaf 1 1 3 72))))

private theorem treeR2_zeroAnc_c49_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 105 191 57 63 15 23 treeR2_zeroAnc_c49 = true := by
  decide +kernel

private def treeR2_zeroAnc_c50 : RungNoAncTree :=
  (.splitB 148 (.leaf 1 1 3 70) (.splitT 19 (.splitJ 67 (.leaf 1 1 3 73) (.leaf 1 1 3 74)) (.splitJ 67 (.leaf 1 1 3 73) (.leaf 1 1 3 74))))

private theorem treeR2_zeroAnc_c50_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 105 191 64 70 15 23 treeR2_zeroAnc_c50 = true := by
  decide +kernel

private def treeR2_zeroAnc_n51 : RungNoAncTree :=
  .splitJ 63 treeR2_zeroAnc_c49 treeR2_zeroAnc_c50

private theorem treeR2_zeroAnc_n51_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 105 191 57 70 15 23 treeR2_zeroAnc_n51 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n51; dsimp only
  rw [show max 57 (3 * 15) = 57 by rfl, show min 191 (766 - 7 * 57) = 191 by rfl,
      show min 70 ((766 - max 105 1) / 7) = 70 by rfl, show min 23 (70 / 3) = 23 by rfl,
      show max 105 (max 1 ((57 - 23 + 1) / 2)) = 105 by rfl]
  rw [treeR2_zeroAnc_c49_ok, treeR2_zeroAnc_c50_ok]; rfl

private def treeR2_zeroAnc_n52 : RungNoAncTree :=
  .splitB 104 treeR2_zeroAnc_c48 treeR2_zeroAnc_n51

private theorem treeR2_zeroAnc_n52_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 15 191 57 70 15 27 treeR2_zeroAnc_n52 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n52; dsimp only
  rw [show max 57 (3 * 15) = 57 by rfl, show min 191 (766 - 7 * 57) = 191 by rfl,
      show min 70 ((766 - max 15 1) / 7) = 70 by rfl, show min 27 (70 / 3) = 23 by rfl,
      show max 15 (max 1 ((57 - 23 + 1) / 2)) = 17 by rfl]
  rw [treeR2_zeroAnc_c48_ok, treeR2_zeroAnc_n51_ok]; rfl

private def treeR2_zeroAnc_c53 : RungNoAncTree :=
  (.splitT 21 (.splitJ 77 (.leaf 1 1 3 69) (.leaf 1 1 3 72)) (.splitJ 77 (.leaf 1 1 3 69) (.leaf 1 1 3 72)))

private theorem treeR2_zeroAnc_c53_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 22 106 71 83 15 27 treeR2_zeroAnc_c53 = true := by
  decide +kernel

private def treeR2_zeroAnc_c54 : RungNoAncTree :=
  (.leaf 1 1 3 73)

private theorem treeR2_zeroAnc_c54_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 107 149 71 77 15 21 treeR2_zeroAnc_c54 = true := by
  decide +kernel

private def treeR2_zeroAnc_c55 : RungNoAncTree :=
  (.splitT 18 (.splitJ 74 (.splitB 170 (.leaf 1 1 4 69) (.leaf 1 1 4 71)) (.splitB 170 (.leaf 1 1 4 71) (.leaf 1 1 4 72))) (.splitJ 74 (.splitB 170 (.leaf 1 1 4 69) (.leaf 1 1 4 71)) (.splitB 170 (.leaf 1 1 4 71) (.leaf 1 1 4 72))))

private theorem treeR2_zeroAnc_c55_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 150 191 71 77 15 21 treeR2_zeroAnc_c55 = true := by
  decide +kernel

private def treeR2_zeroAnc_n56 : RungNoAncTree :=
  .splitB 149 treeR2_zeroAnc_c54 treeR2_zeroAnc_c55

private theorem treeR2_zeroAnc_n56_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 107 191 71 77 15 21 treeR2_zeroAnc_n56 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n56; dsimp only
  rw [show max 71 (3 * 15) = 71 by rfl, show min 191 (766 - 7 * 71) = 191 by rfl,
      show min 77 ((766 - max 107 1) / 7) = 77 by rfl, show min 21 (77 / 3) = 21 by rfl,
      show max 107 (max 1 ((71 - 21 + 1) / 2)) = 107 by rfl]
  rw [treeR2_zeroAnc_c54_ok, treeR2_zeroAnc_c55_ok]; rfl

private def treeR2_zeroAnc_c57 : RungNoAncTree :=
  (.splitT 18 (.splitB 128 (.leaf 1 1 4 69) (.leaf 1 1 4 70)) (.splitB 128 (.leaf 1 1 4 69) (.leaf 1 1 4 70)))

private theorem treeR2_zeroAnc_c57_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 107 149 78 83 15 21 treeR2_zeroAnc_c57 = true := by
  decide +kernel

private def treeR2_zeroAnc_c58 : RungNoAncTree :=
  (.splitT 18 (.splitB 170 (.leaf 1 1 3 77) (.splitJ 80 (.leaf 1 1 4 73) (.leaf 1 1 3 78))) (.splitB 170 (.leaf 1 1 3 77) (.splitJ 80 (.leaf 1 1 4 73) (.leaf 1 1 3 78))))

private theorem treeR2_zeroAnc_c58_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 150 191 78 83 15 21 treeR2_zeroAnc_c58 = true := by
  decide +kernel

private def treeR2_zeroAnc_n59 : RungNoAncTree :=
  .splitB 149 treeR2_zeroAnc_c57 treeR2_zeroAnc_c58

private theorem treeR2_zeroAnc_n59_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 107 191 78 83 15 21 treeR2_zeroAnc_n59 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n59; dsimp only
  rw [show max 78 (3 * 15) = 78 by rfl, show min 191 (766 - 7 * 78) = 191 by rfl,
      show min 83 ((766 - max 107 1) / 7) = 83 by rfl, show min 21 (83 / 3) = 21 by rfl,
      show max 107 (max 1 ((78 - 21 + 1) / 2)) = 107 by rfl]
  rw [treeR2_zeroAnc_c57_ok, treeR2_zeroAnc_c58_ok]; rfl

private def treeR2_zeroAnc_n60 : RungNoAncTree :=
  .splitJ 77 treeR2_zeroAnc_n56 treeR2_zeroAnc_n59

private theorem treeR2_zeroAnc_n60_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 107 191 71 83 15 21 treeR2_zeroAnc_n60 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n60; dsimp only
  rw [show max 71 (3 * 15) = 71 by rfl, show min 191 (766 - 7 * 71) = 191 by rfl,
      show min 83 ((766 - max 107 1) / 7) = 83 by rfl, show min 21 (83 / 3) = 21 by rfl,
      show max 107 (max 1 ((71 - 21 + 1) / 2)) = 107 by rfl]
  rw [treeR2_zeroAnc_n56_ok, treeR2_zeroAnc_n59_ok]; rfl

private def treeR2_zeroAnc_c61 : RungNoAncTree :=
  (.splitB 149 (.leaf 1 1 3 73) (.splitJ 74 (.splitB 170 (.leaf 1 1 4 69) (.leaf 1 1 4 71)) (.splitB 170 (.leaf 1 1 4 71) (.leaf 1 1 4 72))))

private theorem treeR2_zeroAnc_c61_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 107 191 71 77 22 27 treeR2_zeroAnc_c61 = true := by
  decide +kernel

private def treeR2_zeroAnc_c62 : RungNoAncTree :=
  (.splitT 24 (.splitB 128 (.leaf 1 1 4 69) (.leaf 1 1 4 70)) (.splitB 128 (.leaf 1 1 4 69) (.leaf 1 1 4 71)))

private theorem treeR2_zeroAnc_c62_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 107 149 78 83 22 27 treeR2_zeroAnc_c62 = true := by
  decide +kernel

private def treeR2_zeroAnc_c63 : RungNoAncTree :=
  (.splitT 24 (.splitB 170 (.leaf 1 1 3 77) (.splitJ 80 (.leaf 1 1 4 73) (.leaf 1 1 3 78))) (.splitB 170 (.leaf 1 1 3 77) (.splitJ 80 (.leaf 1 1 4 73) (.leaf 1 1 3 78))))

private theorem treeR2_zeroAnc_c63_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 150 191 78 83 22 27 treeR2_zeroAnc_c63 = true := by
  decide +kernel

private def treeR2_zeroAnc_n64 : RungNoAncTree :=
  .splitB 149 treeR2_zeroAnc_c62 treeR2_zeroAnc_c63

private theorem treeR2_zeroAnc_n64_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 107 191 78 83 22 27 treeR2_zeroAnc_n64 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n64; dsimp only
  rw [show max 78 (3 * 22) = 78 by rfl, show min 191 (766 - 7 * 78) = 191 by rfl,
      show min 83 ((766 - max 107 1) / 7) = 83 by rfl, show min 27 (83 / 3) = 27 by rfl,
      show max 107 (max 1 ((78 - 27 + 1) / 2)) = 107 by rfl]
  rw [treeR2_zeroAnc_c62_ok, treeR2_zeroAnc_c63_ok]; rfl

private def treeR2_zeroAnc_n65 : RungNoAncTree :=
  .splitJ 77 treeR2_zeroAnc_c61 treeR2_zeroAnc_n64

private theorem treeR2_zeroAnc_n65_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 107 191 71 83 22 27 treeR2_zeroAnc_n65 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n65; dsimp only
  rw [show max 71 (3 * 22) = 71 by rfl, show min 191 (766 - 7 * 71) = 191 by rfl,
      show min 83 ((766 - max 107 1) / 7) = 83 by rfl, show min 27 (83 / 3) = 27 by rfl,
      show max 107 (max 1 ((71 - 27 + 1) / 2)) = 107 by rfl]
  rw [treeR2_zeroAnc_c61_ok, treeR2_zeroAnc_n64_ok]; rfl

private def treeR2_zeroAnc_n66 : RungNoAncTree :=
  .splitT 21 treeR2_zeroAnc_n60 treeR2_zeroAnc_n65

private theorem treeR2_zeroAnc_n66_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 107 191 71 83 15 27 treeR2_zeroAnc_n66 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n66; dsimp only
  rw [show max 71 (3 * 15) = 71 by rfl, show min 191 (766 - 7 * 71) = 191 by rfl,
      show min 83 ((766 - max 107 1) / 7) = 83 by rfl, show min 27 (83 / 3) = 27 by rfl,
      show max 107 (max 1 ((71 - 27 + 1) / 2)) = 107 by rfl]
  rw [treeR2_zeroAnc_n60_ok, treeR2_zeroAnc_n65_ok]; rfl

private def treeR2_zeroAnc_n67 : RungNoAncTree :=
  .splitB 106 treeR2_zeroAnc_c53 treeR2_zeroAnc_n66

private theorem treeR2_zeroAnc_n67_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 15 191 71 83 15 27 treeR2_zeroAnc_n67 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n67; dsimp only
  rw [show max 71 (3 * 15) = 71 by rfl, show min 191 (766 - 7 * 71) = 191 by rfl,
      show min 83 ((766 - max 15 1) / 7) = 83 by rfl, show min 27 (83 / 3) = 27 by rfl,
      show max 15 (max 1 ((71 - 27 + 1) / 2)) = 22 by rfl]
  rw [treeR2_zeroAnc_c53_ok, treeR2_zeroAnc_n66_ok]; rfl

private def treeR2_zeroAnc_n68 : RungNoAncTree :=
  .splitJ 70 treeR2_zeroAnc_n52 treeR2_zeroAnc_n67

private theorem treeR2_zeroAnc_n68_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 15 191 57 83 15 27 treeR2_zeroAnc_n68 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n68; dsimp only
  rw [show max 57 (3 * 15) = 57 by rfl, show min 191 (766 - 7 * 57) = 191 by rfl,
      show min 83 ((766 - max 15 1) / 7) = 83 by rfl, show min 27 (83 / 3) = 27 by rfl,
      show max 15 (max 1 ((57 - 27 + 1) / 2)) = 15 by rfl]
  rw [treeR2_zeroAnc_n52_ok, treeR2_zeroAnc_n67_ok]; rfl

private def treeR2_zeroAnc_n69 : RungNoAncTree :=
  .splitT 14 treeR2_zeroAnc_n47 treeR2_zeroAnc_n68

private theorem treeR2_zeroAnc_n69_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 15 191 57 83 1 27 treeR2_zeroAnc_n69 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n69; dsimp only
  rw [show max 57 (3 * 1) = 57 by rfl, show min 191 (766 - 7 * 57) = 191 by rfl,
      show min 83 ((766 - max 15 1) / 7) = 83 by rfl, show min 27 (83 / 3) = 27 by rfl,
      show max 15 (max 1 ((57 - 27 + 1) / 2)) = 15 by rfl]
  rw [treeR2_zeroAnc_n47_ok, treeR2_zeroAnc_n68_ok]; rfl

private def treeR2_zeroAnc_c70 : RungNoAncTree :=
  (.splitT 4 (.splitB 213 (.leaf 1 1 3 74) (.leaf 1 1 3 76)) (.splitB 213 (.leaf 1 1 3 74) (.leaf 1 1 3 76)))

private theorem treeR2_zeroAnc_c70_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 235 57 63 1 7 treeR2_zeroAnc_c70 = true := by
  decide +kernel

private def treeR2_zeroAnc_c71 : RungNoAncTree :=
  (.splitT 4 (.splitB 213 (.leaf 1 1 3 76) (.splitJ 66 (.leaf 1 1 4 72) (.leaf 1 1 4 73))) (.splitB 213 (.leaf 1 1 3 76) (.splitJ 66 (.leaf 1 1 4 72) (.leaf 1 1 4 73))))

private theorem treeR2_zeroAnc_c71_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 235 64 69 1 7 treeR2_zeroAnc_c71 = true := by
  decide +kernel

private def treeR2_zeroAnc_n72 : RungNoAncTree :=
  .splitJ 63 treeR2_zeroAnc_c70 treeR2_zeroAnc_c71

private theorem treeR2_zeroAnc_n72_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 235 57 69 1 7 treeR2_zeroAnc_n72 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n72; dsimp only
  rw [show max 57 (3 * 1) = 57 by rfl, show min 235 (766 - 7 * 57) = 235 by rfl,
      show min 69 ((766 - max 192 1) / 7) = 69 by rfl, show min 7 (69 / 3) = 7 by rfl,
      show max 192 (max 1 ((57 - 7 + 1) / 2)) = 192 by rfl]
  rw [treeR2_zeroAnc_c70_ok, treeR2_zeroAnc_c71_ok]; rfl

private def treeR2_zeroAnc_c73 : RungNoAncTree :=
  (.splitT 4 (.splitB 257 (.leaf 1 1 3 77) (.splitJ 60 (.leaf 1 1 4 75) (.leaf 1 1 4 76))) (.splitB 257 (.leaf 1 1 3 77) (.splitJ 60 (.leaf 1 1 4 75) (.leaf 1 1 4 76))))

private theorem treeR2_zeroAnc_c73_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 236 279 57 63 1 7 treeR2_zeroAnc_c73 = true := by
  decide +kernel

private def treeR2_zeroAnc_c74 : RungNoAncTree :=
  (.splitT 4 (.splitB 257 (.splitJ 66 (.leaf 1 1 4 74) (.leaf 1 1 4 75)) (.splitJ 66 (.leaf 1 1 4 76) (.leaf 1 1 4 77))) (.splitB 257 (.splitJ 66 (.leaf 1 1 4 74) (.leaf 1 1 4 75)) (.splitJ 66 (.leaf 1 1 4 76) (.leaf 1 1 4 77))))

private theorem treeR2_zeroAnc_c74_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 236 279 64 69 1 7 treeR2_zeroAnc_c74 = true := by
  decide +kernel

private def treeR2_zeroAnc_n75 : RungNoAncTree :=
  .splitJ 63 treeR2_zeroAnc_c73 treeR2_zeroAnc_c74

private theorem treeR2_zeroAnc_n75_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 236 279 57 69 1 7 treeR2_zeroAnc_n75 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n75; dsimp only
  rw [show max 57 (3 * 1) = 57 by rfl, show min 279 (766 - 7 * 57) = 279 by rfl,
      show min 69 ((766 - max 236 1) / 7) = 69 by rfl, show min 7 (69 / 3) = 7 by rfl,
      show max 236 (max 1 ((57 - 7 + 1) / 2)) = 236 by rfl]
  rw [treeR2_zeroAnc_c73_ok, treeR2_zeroAnc_c74_ok]; rfl

private def treeR2_zeroAnc_n76 : RungNoAncTree :=
  .splitB 235 treeR2_zeroAnc_n72 treeR2_zeroAnc_n75

private theorem treeR2_zeroAnc_n76_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 279 57 69 1 7 treeR2_zeroAnc_n76 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n76; dsimp only
  rw [show max 57 (3 * 1) = 57 by rfl, show min 279 (766 - 7 * 57) = 279 by rfl,
      show min 69 ((766 - max 192 1) / 7) = 69 by rfl, show min 7 (69 / 3) = 7 by rfl,
      show max 192 (max 1 ((57 - 7 + 1) / 2)) = 192 by rfl]
  rw [treeR2_zeroAnc_n72_ok, treeR2_zeroAnc_n75_ok]; rfl

private def treeR2_zeroAnc_c77 : RungNoAncTree :=
  (.splitT 11 (.splitB 213 (.leaf 1 1 3 74) (.leaf 1 1 3 76)) (.splitB 213 (.leaf 1 1 3 74) (.leaf 1 1 3 76)))

private theorem treeR2_zeroAnc_c77_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 235 57 63 8 14 treeR2_zeroAnc_c77 = true := by
  decide +kernel

private def treeR2_zeroAnc_c78 : RungNoAncTree :=
  (.splitT 11 (.splitB 213 (.leaf 1 1 3 76) (.splitJ 66 (.leaf 1 1 4 72) (.leaf 1 1 4 73))) (.splitB 213 (.leaf 1 1 3 76) (.splitJ 66 (.leaf 1 1 4 72) (.leaf 1 1 4 73))))

private theorem treeR2_zeroAnc_c78_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 235 64 69 8 14 treeR2_zeroAnc_c78 = true := by
  decide +kernel

private def treeR2_zeroAnc_n79 : RungNoAncTree :=
  .splitJ 63 treeR2_zeroAnc_c77 treeR2_zeroAnc_c78

private theorem treeR2_zeroAnc_n79_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 235 57 69 8 14 treeR2_zeroAnc_n79 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n79; dsimp only
  rw [show max 57 (3 * 8) = 57 by rfl, show min 235 (766 - 7 * 57) = 235 by rfl,
      show min 69 ((766 - max 192 1) / 7) = 69 by rfl, show min 14 (69 / 3) = 14 by rfl,
      show max 192 (max 1 ((57 - 14 + 1) / 2)) = 192 by rfl]
  rw [treeR2_zeroAnc_c77_ok, treeR2_zeroAnc_c78_ok]; rfl

private def treeR2_zeroAnc_c80 : RungNoAncTree :=
  (.splitT 11 (.splitB 257 (.leaf 1 1 3 77) (.splitJ 60 (.leaf 1 1 4 75) (.leaf 1 1 4 76))) (.splitB 257 (.leaf 1 1 3 77) (.splitJ 60 (.leaf 1 1 4 75) (.leaf 1 1 4 76))))

private theorem treeR2_zeroAnc_c80_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 236 279 57 63 8 14 treeR2_zeroAnc_c80 = true := by
  decide +kernel

private def treeR2_zeroAnc_c81 : RungNoAncTree :=
  (.splitT 11 (.splitB 257 (.splitJ 66 (.leaf 1 1 4 74) (.leaf 1 1 4 75)) (.splitJ 66 (.leaf 1 1 4 76) (.leaf 1 1 4 77))) (.splitB 257 (.splitJ 66 (.leaf 1 1 4 74) (.leaf 1 1 4 75)) (.splitJ 66 (.leaf 1 1 4 76) (.leaf 1 1 4 77))))

private theorem treeR2_zeroAnc_c81_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 236 279 64 69 8 14 treeR2_zeroAnc_c81 = true := by
  decide +kernel

private def treeR2_zeroAnc_n82 : RungNoAncTree :=
  .splitJ 63 treeR2_zeroAnc_c80 treeR2_zeroAnc_c81

private theorem treeR2_zeroAnc_n82_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 236 279 57 69 8 14 treeR2_zeroAnc_n82 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n82; dsimp only
  rw [show max 57 (3 * 8) = 57 by rfl, show min 279 (766 - 7 * 57) = 279 by rfl,
      show min 69 ((766 - max 236 1) / 7) = 69 by rfl, show min 14 (69 / 3) = 14 by rfl,
      show max 236 (max 1 ((57 - 14 + 1) / 2)) = 236 by rfl]
  rw [treeR2_zeroAnc_c80_ok, treeR2_zeroAnc_c81_ok]; rfl

private def treeR2_zeroAnc_n83 : RungNoAncTree :=
  .splitB 235 treeR2_zeroAnc_n79 treeR2_zeroAnc_n82

private theorem treeR2_zeroAnc_n83_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 279 57 69 8 14 treeR2_zeroAnc_n83 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n83; dsimp only
  rw [show max 57 (3 * 8) = 57 by rfl, show min 279 (766 - 7 * 57) = 279 by rfl,
      show min 69 ((766 - max 192 1) / 7) = 69 by rfl, show min 14 (69 / 3) = 14 by rfl,
      show max 192 (max 1 ((57 - 14 + 1) / 2)) = 192 by rfl]
  rw [treeR2_zeroAnc_n79_ok, treeR2_zeroAnc_n82_ok]; rfl

private def treeR2_zeroAnc_n84 : RungNoAncTree :=
  .splitT 7 treeR2_zeroAnc_n76 treeR2_zeroAnc_n83

private theorem treeR2_zeroAnc_n84_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 279 57 69 1 14 treeR2_zeroAnc_n84 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n84; dsimp only
  rw [show max 57 (3 * 1) = 57 by rfl, show min 279 (766 - 7 * 57) = 279 by rfl,
      show min 69 ((766 - max 192 1) / 7) = 69 by rfl, show min 14 (69 / 3) = 14 by rfl,
      show max 192 (max 1 ((57 - 14 + 1) / 2)) = 192 by rfl]
  rw [treeR2_zeroAnc_n76_ok, treeR2_zeroAnc_n83_ok]; rfl

private def treeR2_zeroAnc_c85 : RungNoAncTree :=
  (.splitT 4 (.splitB 301 (.splitJ 60 (.leaf 1 1 4 77) (.leaf 1 1 4 77)) (.splitJ 60 (.leaf 1 1 4 78) (.leaf 1 1 4 79))) (.splitB 301 (.splitJ 60 (.leaf 1 1 4 77) (.leaf 1 1 4 77)) (.splitJ 60 (.leaf 1 1 4 78) (.leaf 1 1 4 79))))

private theorem treeR2_zeroAnc_c85_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 280 323 57 63 1 7 treeR2_zeroAnc_c85 = true := by
  decide +kernel

private def treeR2_zeroAnc_c86 : RungNoAncTree :=
  (.splitB 299 (.splitJ 66 (.leaf 1 1 4 78) (.splitT 2 (.leaf 1 1 4 78) (.splitB 288 (.leaf 1 1 4 78) (.leaf 1 1 4 79)))) (.leaf 1 1 4 79))

private theorem treeR2_zeroAnc_c86_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 280 318 64 69 1 4 treeR2_zeroAnc_c86 = true := by
  decide +kernel

private def treeR2_zeroAnc_c87 : RungNoAncTree :=
  (.splitB 299 (.splitJ 66 (.leaf 1 1 4 78) (.splitT 6 (.splitB 288 (.leaf 1 1 4 78) (.leaf 1 1 4 79)) (.splitB 288 (.leaf 1 1 4 78) (.leaf 1 1 4 79)))) (.leaf 1 1 4 79))

private theorem treeR2_zeroAnc_c87_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 280 318 64 69 5 7 treeR2_zeroAnc_c87 = true := by
  decide +kernel

private def treeR2_zeroAnc_n88 : RungNoAncTree :=
  .splitT 4 treeR2_zeroAnc_c86 treeR2_zeroAnc_c87

private theorem treeR2_zeroAnc_n88_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 280 323 64 69 1 7 treeR2_zeroAnc_n88 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n88; dsimp only
  rw [show max 64 (3 * 1) = 64 by rfl, show min 323 (766 - 7 * 64) = 318 by rfl,
      show min 69 ((766 - max 280 1) / 7) = 69 by rfl, show min 7 (69 / 3) = 7 by rfl,
      show max 280 (max 1 ((64 - 7 + 1) / 2)) = 280 by rfl]
  rw [treeR2_zeroAnc_c86_ok, treeR2_zeroAnc_c87_ok]; rfl

private def treeR2_zeroAnc_n89 : RungNoAncTree :=
  .splitJ 63 treeR2_zeroAnc_c85 treeR2_zeroAnc_n88

private theorem treeR2_zeroAnc_n89_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 280 323 57 69 1 7 treeR2_zeroAnc_n89 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n89; dsimp only
  rw [show max 57 (3 * 1) = 57 by rfl, show min 323 (766 - 7 * 57) = 323 by rfl,
      show min 69 ((766 - max 280 1) / 7) = 69 by rfl, show min 7 (69 / 3) = 7 by rfl,
      show max 280 (max 1 ((57 - 7 + 1) / 2)) = 280 by rfl]
  rw [treeR2_zeroAnc_c85_ok, treeR2_zeroAnc_n88_ok]; rfl

private def treeR2_zeroAnc_c90 : RungNoAncTree :=
  (.splitT 4 (.splitB 345 (.splitJ 60 (.leaf 1 1 4 80) (.leaf 1 1 4 80)) (.leaf 1 1 4 80)) (.splitB 345 (.splitJ 60 (.leaf 1 1 4 80) (.leaf 1 1 4 80)) (.leaf 1 1 4 80)))

private theorem treeR2_zeroAnc_c90_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 324 367 57 69 1 7 treeR2_zeroAnc_c90 = true := by
  decide +kernel

private def treeR2_zeroAnc_n91 : RungNoAncTree :=
  .splitB 323 treeR2_zeroAnc_n89 treeR2_zeroAnc_c90

private theorem treeR2_zeroAnc_n91_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 280 367 57 69 1 7 treeR2_zeroAnc_n91 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n91; dsimp only
  rw [show max 57 (3 * 1) = 57 by rfl, show min 367 (766 - 7 * 57) = 367 by rfl,
      show min 69 ((766 - max 280 1) / 7) = 69 by rfl, show min 7 (69 / 3) = 7 by rfl,
      show max 280 (max 1 ((57 - 7 + 1) / 2)) = 280 by rfl]
  rw [treeR2_zeroAnc_n89_ok, treeR2_zeroAnc_c90_ok]; rfl

private def treeR2_zeroAnc_c92 : RungNoAncTree :=
  (.splitT 11 (.splitB 301 (.splitJ 60 (.leaf 1 1 4 77) (.leaf 1 1 4 77)) (.splitJ 60 (.leaf 1 1 4 78) (.leaf 1 1 4 79))) (.splitB 301 (.splitJ 60 (.leaf 1 1 4 77) (.leaf 1 1 4 77)) (.splitJ 60 (.leaf 1 1 4 78) (.leaf 1 1 4 79))))

private theorem treeR2_zeroAnc_c92_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 280 323 57 63 8 14 treeR2_zeroAnc_c92 = true := by
  decide +kernel

private def treeR2_zeroAnc_c93 : RungNoAncTree :=
  (.splitB 299 (.splitJ 66 (.leaf 1 1 4 78) (.splitT 9 (.splitB 288 (.leaf 1 1 4 78) (.leaf 1 1 4 79)) (.splitB 288 (.leaf 1 1 4 78) (.leaf 1 1 4 79)))) (.leaf 1 1 4 79))

private theorem treeR2_zeroAnc_c93_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 280 318 64 69 8 11 treeR2_zeroAnc_c93 = true := by
  decide +kernel

private def treeR2_zeroAnc_c94 : RungNoAncTree :=
  (.splitB 299 (.splitJ 66 (.leaf 1 1 4 78) (.splitT 13 (.splitB 288 (.leaf 1 1 4 78) (.leaf 1 1 4 79)) (.splitB 288 (.leaf 1 1 4 78) (.leaf 1 1 4 79)))) (.leaf 1 1 4 79))

private theorem treeR2_zeroAnc_c94_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 280 318 64 69 12 14 treeR2_zeroAnc_c94 = true := by
  decide +kernel

private def treeR2_zeroAnc_n95 : RungNoAncTree :=
  .splitT 11 treeR2_zeroAnc_c93 treeR2_zeroAnc_c94

private theorem treeR2_zeroAnc_n95_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 280 323 64 69 8 14 treeR2_zeroAnc_n95 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n95; dsimp only
  rw [show max 64 (3 * 8) = 64 by rfl, show min 323 (766 - 7 * 64) = 318 by rfl,
      show min 69 ((766 - max 280 1) / 7) = 69 by rfl, show min 14 (69 / 3) = 14 by rfl,
      show max 280 (max 1 ((64 - 14 + 1) / 2)) = 280 by rfl]
  rw [treeR2_zeroAnc_c93_ok, treeR2_zeroAnc_c94_ok]; rfl

private def treeR2_zeroAnc_n96 : RungNoAncTree :=
  .splitJ 63 treeR2_zeroAnc_c92 treeR2_zeroAnc_n95

private theorem treeR2_zeroAnc_n96_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 280 323 57 69 8 14 treeR2_zeroAnc_n96 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n96; dsimp only
  rw [show max 57 (3 * 8) = 57 by rfl, show min 323 (766 - 7 * 57) = 323 by rfl,
      show min 69 ((766 - max 280 1) / 7) = 69 by rfl, show min 14 (69 / 3) = 14 by rfl,
      show max 280 (max 1 ((57 - 14 + 1) / 2)) = 280 by rfl]
  rw [treeR2_zeroAnc_c92_ok, treeR2_zeroAnc_n95_ok]; rfl

private def treeR2_zeroAnc_c97 : RungNoAncTree :=
  (.splitT 11 (.splitB 345 (.splitJ 60 (.leaf 1 1 4 80) (.leaf 1 1 4 80)) (.leaf 1 1 4 80)) (.splitB 345 (.splitJ 60 (.leaf 1 1 4 80) (.leaf 1 1 4 80)) (.leaf 1 1 4 80)))

private theorem treeR2_zeroAnc_c97_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 324 367 57 69 8 14 treeR2_zeroAnc_c97 = true := by
  decide +kernel

private def treeR2_zeroAnc_n98 : RungNoAncTree :=
  .splitB 323 treeR2_zeroAnc_n96 treeR2_zeroAnc_c97

private theorem treeR2_zeroAnc_n98_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 280 367 57 69 8 14 treeR2_zeroAnc_n98 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n98; dsimp only
  rw [show max 57 (3 * 8) = 57 by rfl, show min 367 (766 - 7 * 57) = 367 by rfl,
      show min 69 ((766 - max 280 1) / 7) = 69 by rfl, show min 14 (69 / 3) = 14 by rfl,
      show max 280 (max 1 ((57 - 14 + 1) / 2)) = 280 by rfl]
  rw [treeR2_zeroAnc_n96_ok, treeR2_zeroAnc_c97_ok]; rfl

private def treeR2_zeroAnc_n99 : RungNoAncTree :=
  .splitT 7 treeR2_zeroAnc_n91 treeR2_zeroAnc_n98

private theorem treeR2_zeroAnc_n99_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 280 367 57 69 1 14 treeR2_zeroAnc_n99 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n99; dsimp only
  rw [show max 57 (3 * 1) = 57 by rfl, show min 367 (766 - 7 * 57) = 367 by rfl,
      show min 69 ((766 - max 280 1) / 7) = 69 by rfl, show min 14 (69 / 3) = 14 by rfl,
      show max 280 (max 1 ((57 - 14 + 1) / 2)) = 280 by rfl]
  rw [treeR2_zeroAnc_n91_ok, treeR2_zeroAnc_n98_ok]; rfl

private def treeR2_zeroAnc_n100 : RungNoAncTree :=
  .splitB 279 treeR2_zeroAnc_n84 treeR2_zeroAnc_n99

private theorem treeR2_zeroAnc_n100_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 367 57 69 1 14 treeR2_zeroAnc_n100 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n100; dsimp only
  rw [show max 57 (3 * 1) = 57 by rfl, show min 367 (766 - 7 * 57) = 367 by rfl,
      show min 69 ((766 - max 192 1) / 7) = 69 by rfl, show min 14 (69 / 3) = 14 by rfl,
      show max 192 (max 1 ((57 - 14 + 1) / 2)) = 192 by rfl]
  rw [treeR2_zeroAnc_n84_ok, treeR2_zeroAnc_n99_ok]; rfl

private def treeR2_zeroAnc_c101 : RungNoAncTree :=
  (.splitJ 73 (.splitB 213 (.leaf 1 1 3 77) (.splitT 2 (.leaf 1 1 4 74) (.splitJ 71 (.leaf 1 1 4 74) (.leaf 1 1 4 74)))) (.splitB 213 (.leaf 1 1 3 78) (.splitT 2 (.leaf 1 1 3 78) (.splitB 224 (.leaf 1 1 4 75) (.leaf 1 1 4 76)))))

private theorem treeR2_zeroAnc_c101_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 234 70 76 1 4 treeR2_zeroAnc_c101 = true := by
  decide +kernel

private def treeR2_zeroAnc_c102 : RungNoAncTree :=
  (.splitJ 73 (.splitB 213 (.leaf 1 1 3 77) (.splitJ 71 (.leaf 1 1 4 74) (.leaf 1 1 4 74))) (.splitB 213 (.leaf 1 1 3 78) (.splitT 6 (.splitB 224 (.leaf 1 1 4 75) (.leaf 1 1 4 76)) (.splitB 224 (.leaf 1 1 4 75) (.leaf 1 1 4 76)))))

private theorem treeR2_zeroAnc_c102_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 234 70 76 5 7 treeR2_zeroAnc_c102 = true := by
  decide +kernel

private def treeR2_zeroAnc_n103 : RungNoAncTree :=
  .splitT 4 treeR2_zeroAnc_c101 treeR2_zeroAnc_c102

private theorem treeR2_zeroAnc_n103_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 234 70 76 1 7 treeR2_zeroAnc_n103 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n103; dsimp only
  rw [show max 70 (3 * 1) = 70 by rfl, show min 234 (766 - 7 * 70) = 234 by rfl,
      show min 76 ((766 - max 192 1) / 7) = 76 by rfl, show min 7 (76 / 3) = 7 by rfl,
      show max 192 (max 1 ((70 - 7 + 1) / 2)) = 192 by rfl]
  rw [treeR2_zeroAnc_c101_ok, treeR2_zeroAnc_c102_ok]; rfl

private def treeR2_zeroAnc_c104 : RungNoAncTree :=
  (.splitJ 72 (.splitT 2 (.leaf 1 1 4 76) (.splitB 245 (.leaf 1 1 4 76) (.leaf 1 1 4 76))) (.splitT 2 (.splitB 245 (.leaf 1 1 4 76) (.leaf 1 1 4 77)) (.splitB 245 (.leaf 1 1 4 76) (.leaf 1 1 4 77))))

private theorem treeR2_zeroAnc_c104_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 235 255 70 75 1 4 treeR2_zeroAnc_c104 = true := by
  decide +kernel

private def treeR2_zeroAnc_c105 : RungNoAncTree :=
  (.splitT 2 (.splitB 266 (.leaf 1 1 4 77) (.leaf 1 1 4 78)) (.splitB 266 (.leaf 1 1 4 77) (.leaf 1 1 4 78)))

private theorem treeR2_zeroAnc_c105_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 256 276 70 75 1 4 treeR2_zeroAnc_c105 = true := by
  decide +kernel

private def treeR2_zeroAnc_n106 : RungNoAncTree :=
  .splitB 255 treeR2_zeroAnc_c104 treeR2_zeroAnc_c105

private theorem treeR2_zeroAnc_n106_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 235 276 70 75 1 4 treeR2_zeroAnc_n106 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n106; dsimp only
  rw [show max 70 (3 * 1) = 70 by rfl, show min 276 (766 - 7 * 70) = 276 by rfl,
      show min 75 ((766 - max 235 1) / 7) = 75 by rfl, show min 4 (75 / 3) = 4 by rfl,
      show max 235 (max 1 ((70 - 4 + 1) / 2)) = 235 by rfl]
  rw [treeR2_zeroAnc_c104_ok, treeR2_zeroAnc_c105_ok]; rfl

private def treeR2_zeroAnc_c107 : RungNoAncTree :=
  (.splitJ 72 (.splitT 6 (.splitB 245 (.leaf 1 1 4 76) (.leaf 1 1 4 76)) (.splitB 245 (.leaf 1 1 4 76) (.leaf 1 1 4 76))) (.splitT 6 (.splitB 245 (.leaf 1 1 4 76) (.leaf 1 1 4 77)) (.splitB 245 (.leaf 1 1 4 76) (.leaf 1 1 4 77))))

private theorem treeR2_zeroAnc_c107_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 235 255 70 75 5 7 treeR2_zeroAnc_c107 = true := by
  decide +kernel

private def treeR2_zeroAnc_c108 : RungNoAncTree :=
  (.splitT 6 (.splitB 266 (.leaf 1 1 4 77) (.leaf 1 1 4 78)) (.splitB 266 (.leaf 1 1 4 77) (.leaf 1 1 4 78)))

private theorem treeR2_zeroAnc_c108_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 256 276 70 75 5 7 treeR2_zeroAnc_c108 = true := by
  decide +kernel

private def treeR2_zeroAnc_n109 : RungNoAncTree :=
  .splitB 255 treeR2_zeroAnc_c107 treeR2_zeroAnc_c108

private theorem treeR2_zeroAnc_n109_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 235 276 70 75 5 7 treeR2_zeroAnc_n109 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n109; dsimp only
  rw [show max 70 (3 * 5) = 70 by rfl, show min 276 (766 - 7 * 70) = 276 by rfl,
      show min 75 ((766 - max 235 1) / 7) = 75 by rfl, show min 7 (75 / 3) = 7 by rfl,
      show max 235 (max 1 ((70 - 7 + 1) / 2)) = 235 by rfl]
  rw [treeR2_zeroAnc_c107_ok, treeR2_zeroAnc_c108_ok]; rfl

private def treeR2_zeroAnc_n110 : RungNoAncTree :=
  .splitT 4 treeR2_zeroAnc_n106 treeR2_zeroAnc_n109

private theorem treeR2_zeroAnc_n110_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 235 276 70 76 1 7 treeR2_zeroAnc_n110 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n110; dsimp only
  rw [show max 70 (3 * 1) = 70 by rfl, show min 276 (766 - 7 * 70) = 276 by rfl,
      show min 76 ((766 - max 235 1) / 7) = 75 by rfl, show min 7 (75 / 3) = 7 by rfl,
      show max 235 (max 1 ((70 - 7 + 1) / 2)) = 235 by rfl]
  rw [treeR2_zeroAnc_n106_ok, treeR2_zeroAnc_n109_ok]; rfl

private def treeR2_zeroAnc_n111 : RungNoAncTree :=
  .splitB 234 treeR2_zeroAnc_n103 treeR2_zeroAnc_n110

private theorem treeR2_zeroAnc_n111_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 276 70 76 1 7 treeR2_zeroAnc_n111 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n111; dsimp only
  rw [show max 70 (3 * 1) = 70 by rfl, show min 276 (766 - 7 * 70) = 276 by rfl,
      show min 76 ((766 - max 192 1) / 7) = 76 by rfl, show min 7 (76 / 3) = 7 by rfl,
      show max 192 (max 1 ((70 - 7 + 1) / 2)) = 192 by rfl]
  rw [treeR2_zeroAnc_n103_ok, treeR2_zeroAnc_n110_ok]; rfl

private def treeR2_zeroAnc_c112 : RungNoAncTree :=
  (.splitJ 79 (.splitB 209 (.leaf 1 1 3 78) (.splitT 2 (.leaf 1 1 3 79) (.splitB 218 (.leaf 1 1 4 75) (.leaf 1 1 4 76)))) (.splitT 2 (.leaf 1 1 4 75) (.splitJ 81 (.leaf 1 1 4 75) (.leaf 1 1 4 76))))

private theorem treeR2_zeroAnc_c112_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 227 77 82 1 4 treeR2_zeroAnc_c112 = true := by
  decide +kernel

private def treeR2_zeroAnc_c113 : RungNoAncTree :=
  (.splitB 209 (.leaf 1 1 3 78) (.splitT 6 (.splitB 218 (.leaf 1 1 4 75) (.leaf 1 1 4 76)) (.splitB 218 (.leaf 1 1 4 75) (.leaf 1 1 4 76))))

private theorem treeR2_zeroAnc_c113_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 227 77 79 5 7 treeR2_zeroAnc_c113 = true := by
  decide +kernel

private def treeR2_zeroAnc_c114 : RungNoAncTree :=
  (.splitT 6 (.splitJ 81 (.leaf 1 1 4 75) (.leaf 1 1 4 76)) (.splitJ 81 (.leaf 1 1 4 75) (.leaf 1 1 4 76)))

private theorem treeR2_zeroAnc_c114_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 227 80 82 5 7 treeR2_zeroAnc_c114 = true := by
  decide +kernel

private def treeR2_zeroAnc_n115 : RungNoAncTree :=
  .splitJ 79 treeR2_zeroAnc_c113 treeR2_zeroAnc_c114

private theorem treeR2_zeroAnc_n115_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 227 77 82 5 7 treeR2_zeroAnc_n115 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n115; dsimp only
  rw [show max 77 (3 * 5) = 77 by rfl, show min 227 (766 - 7 * 77) = 227 by rfl,
      show min 82 ((766 - max 192 1) / 7) = 82 by rfl, show min 7 (82 / 3) = 7 by rfl,
      show max 192 (max 1 ((77 - 7 + 1) / 2)) = 192 by rfl]
  rw [treeR2_zeroAnc_c113_ok, treeR2_zeroAnc_c114_ok]; rfl

private def treeR2_zeroAnc_n116 : RungNoAncTree :=
  .splitT 4 treeR2_zeroAnc_c112 treeR2_zeroAnc_n115

private theorem treeR2_zeroAnc_n116_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 276 77 82 1 7 treeR2_zeroAnc_n116 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n116; dsimp only
  rw [show max 77 (3 * 1) = 77 by rfl, show min 276 (766 - 7 * 77) = 227 by rfl,
      show min 82 ((766 - max 192 1) / 7) = 82 by rfl, show min 7 (82 / 3) = 7 by rfl,
      show max 192 (max 1 ((77 - 7 + 1) / 2)) = 192 by rfl]
  rw [treeR2_zeroAnc_c112_ok, treeR2_zeroAnc_n115_ok]; rfl

private def treeR2_zeroAnc_n117 : RungNoAncTree :=
  .splitJ 76 treeR2_zeroAnc_n111 treeR2_zeroAnc_n116

private theorem treeR2_zeroAnc_n117_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 276 70 82 1 7 treeR2_zeroAnc_n117 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n117; dsimp only
  rw [show max 70 (3 * 1) = 70 by rfl, show min 276 (766 - 7 * 70) = 276 by rfl,
      show min 82 ((766 - max 192 1) / 7) = 82 by rfl, show min 7 (82 / 3) = 7 by rfl,
      show max 192 (max 1 ((70 - 7 + 1) / 2)) = 192 by rfl]
  rw [treeR2_zeroAnc_n111_ok, treeR2_zeroAnc_n116_ok]; rfl

private def treeR2_zeroAnc_c118 : RungNoAncTree :=
  (.splitB 213 (.leaf 1 1 3 77) (.splitT 9 (.splitJ 71 (.leaf 1 1 4 74) (.leaf 1 1 4 74)) (.splitJ 71 (.leaf 1 1 4 74) (.leaf 1 1 4 74))))

private theorem treeR2_zeroAnc_c118_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 234 70 73 8 11 treeR2_zeroAnc_c118 = true := by
  decide +kernel

private def treeR2_zeroAnc_c119 : RungNoAncTree :=
  (.splitB 213 (.leaf 1 1 3 78) (.splitT 9 (.splitB 224 (.leaf 1 1 4 75) (.leaf 1 1 4 76)) (.splitB 224 (.leaf 1 1 4 75) (.leaf 1 1 4 76))))

private theorem treeR2_zeroAnc_c119_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 234 74 76 8 11 treeR2_zeroAnc_c119 = true := by
  decide +kernel

private def treeR2_zeroAnc_n120 : RungNoAncTree :=
  .splitJ 73 treeR2_zeroAnc_c118 treeR2_zeroAnc_c119

private theorem treeR2_zeroAnc_n120_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 234 70 76 8 11 treeR2_zeroAnc_n120 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n120; dsimp only
  rw [show max 70 (3 * 8) = 70 by rfl, show min 234 (766 - 7 * 70) = 234 by rfl,
      show min 76 ((766 - max 192 1) / 7) = 76 by rfl, show min 11 (76 / 3) = 11 by rfl,
      show max 192 (max 1 ((70 - 11 + 1) / 2)) = 192 by rfl]
  rw [treeR2_zeroAnc_c118_ok, treeR2_zeroAnc_c119_ok]; rfl

private def treeR2_zeroAnc_c121 : RungNoAncTree :=
  (.splitJ 73 (.splitB 213 (.leaf 1 1 3 77) (.splitJ 71 (.leaf 1 1 4 74) (.leaf 1 1 4 74))) (.splitB 213 (.leaf 1 1 3 78) (.splitT 13 (.splitB 224 (.leaf 1 1 4 75) (.leaf 1 1 4 76)) (.splitB 224 (.leaf 1 1 4 75) (.leaf 1 1 4 76)))))

private theorem treeR2_zeroAnc_c121_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 234 70 76 12 14 treeR2_zeroAnc_c121 = true := by
  decide +kernel

private def treeR2_zeroAnc_n122 : RungNoAncTree :=
  .splitT 11 treeR2_zeroAnc_n120 treeR2_zeroAnc_c121

private theorem treeR2_zeroAnc_n122_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 234 70 76 8 14 treeR2_zeroAnc_n122 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n122; dsimp only
  rw [show max 70 (3 * 8) = 70 by rfl, show min 234 (766 - 7 * 70) = 234 by rfl,
      show min 76 ((766 - max 192 1) / 7) = 76 by rfl, show min 14 (76 / 3) = 14 by rfl,
      show max 192 (max 1 ((70 - 14 + 1) / 2)) = 192 by rfl]
  rw [treeR2_zeroAnc_n120_ok, treeR2_zeroAnc_c121_ok]; rfl

private def treeR2_zeroAnc_c123 : RungNoAncTree :=
  (.splitJ 72 (.splitT 9 (.splitB 245 (.leaf 1 1 4 76) (.leaf 1 1 4 76)) (.splitB 245 (.leaf 1 1 4 76) (.leaf 1 1 4 76))) (.splitT 9 (.splitB 245 (.leaf 1 1 4 76) (.leaf 1 1 4 77)) (.splitB 245 (.leaf 1 1 4 76) (.leaf 1 1 4 77))))

private theorem treeR2_zeroAnc_c123_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 235 255 70 75 8 11 treeR2_zeroAnc_c123 = true := by
  decide +kernel

private def treeR2_zeroAnc_c124 : RungNoAncTree :=
  (.splitT 9 (.splitB 266 (.leaf 1 1 4 77) (.leaf 1 1 4 78)) (.splitB 266 (.leaf 1 1 4 77) (.leaf 1 1 4 78)))

private theorem treeR2_zeroAnc_c124_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 256 276 70 75 8 11 treeR2_zeroAnc_c124 = true := by
  decide +kernel

private def treeR2_zeroAnc_n125 : RungNoAncTree :=
  .splitB 255 treeR2_zeroAnc_c123 treeR2_zeroAnc_c124

private theorem treeR2_zeroAnc_n125_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 235 276 70 75 8 11 treeR2_zeroAnc_n125 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n125; dsimp only
  rw [show max 70 (3 * 8) = 70 by rfl, show min 276 (766 - 7 * 70) = 276 by rfl,
      show min 75 ((766 - max 235 1) / 7) = 75 by rfl, show min 11 (75 / 3) = 11 by rfl,
      show max 235 (max 1 ((70 - 11 + 1) / 2)) = 235 by rfl]
  rw [treeR2_zeroAnc_c123_ok, treeR2_zeroAnc_c124_ok]; rfl

private def treeR2_zeroAnc_c126 : RungNoAncTree :=
  (.splitJ 72 (.splitT 13 (.splitB 245 (.leaf 1 1 4 76) (.leaf 1 1 4 76)) (.splitB 245 (.leaf 1 1 4 76) (.leaf 1 1 4 76))) (.splitT 13 (.splitB 245 (.leaf 1 1 4 76) (.leaf 1 1 4 77)) (.splitB 245 (.leaf 1 1 4 76) (.leaf 1 1 4 77))))

private theorem treeR2_zeroAnc_c126_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 235 255 70 75 12 14 treeR2_zeroAnc_c126 = true := by
  decide +kernel

private def treeR2_zeroAnc_c127 : RungNoAncTree :=
  (.splitT 13 (.splitB 266 (.leaf 1 1 4 77) (.leaf 1 1 4 78)) (.splitB 266 (.leaf 1 1 4 77) (.leaf 1 1 4 78)))

private theorem treeR2_zeroAnc_c127_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 256 276 70 75 12 14 treeR2_zeroAnc_c127 = true := by
  decide +kernel

private def treeR2_zeroAnc_n128 : RungNoAncTree :=
  .splitB 255 treeR2_zeroAnc_c126 treeR2_zeroAnc_c127

private theorem treeR2_zeroAnc_n128_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 235 276 70 75 12 14 treeR2_zeroAnc_n128 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n128; dsimp only
  rw [show max 70 (3 * 12) = 70 by rfl, show min 276 (766 - 7 * 70) = 276 by rfl,
      show min 75 ((766 - max 235 1) / 7) = 75 by rfl, show min 14 (75 / 3) = 14 by rfl,
      show max 235 (max 1 ((70 - 14 + 1) / 2)) = 235 by rfl]
  rw [treeR2_zeroAnc_c126_ok, treeR2_zeroAnc_c127_ok]; rfl

private def treeR2_zeroAnc_n129 : RungNoAncTree :=
  .splitT 11 treeR2_zeroAnc_n125 treeR2_zeroAnc_n128

private theorem treeR2_zeroAnc_n129_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 235 276 70 76 8 14 treeR2_zeroAnc_n129 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n129; dsimp only
  rw [show max 70 (3 * 8) = 70 by rfl, show min 276 (766 - 7 * 70) = 276 by rfl,
      show min 76 ((766 - max 235 1) / 7) = 75 by rfl, show min 14 (75 / 3) = 14 by rfl,
      show max 235 (max 1 ((70 - 14 + 1) / 2)) = 235 by rfl]
  rw [treeR2_zeroAnc_n125_ok, treeR2_zeroAnc_n128_ok]; rfl

private def treeR2_zeroAnc_n130 : RungNoAncTree :=
  .splitB 234 treeR2_zeroAnc_n122 treeR2_zeroAnc_n129

private theorem treeR2_zeroAnc_n130_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 276 70 76 8 14 treeR2_zeroAnc_n130 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n130; dsimp only
  rw [show max 70 (3 * 8) = 70 by rfl, show min 276 (766 - 7 * 70) = 276 by rfl,
      show min 76 ((766 - max 192 1) / 7) = 76 by rfl, show min 14 (76 / 3) = 14 by rfl,
      show max 192 (max 1 ((70 - 14 + 1) / 2)) = 192 by rfl]
  rw [treeR2_zeroAnc_n122_ok, treeR2_zeroAnc_n129_ok]; rfl

private def treeR2_zeroAnc_c131 : RungNoAncTree :=
  (.splitB 209 (.leaf 1 1 3 78) (.splitT 9 (.splitB 218 (.leaf 1 1 4 75) (.leaf 1 1 4 76)) (.splitB 218 (.leaf 1 1 4 75) (.leaf 1 1 4 76))))

private theorem treeR2_zeroAnc_c131_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 227 77 79 8 11 treeR2_zeroAnc_c131 = true := by
  decide +kernel

private def treeR2_zeroAnc_c132 : RungNoAncTree :=
  (.splitT 9 (.splitJ 81 (.leaf 1 1 4 75) (.leaf 1 1 4 76)) (.splitJ 81 (.leaf 1 1 4 75) (.leaf 1 1 4 76)))

private theorem treeR2_zeroAnc_c132_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 227 80 82 8 11 treeR2_zeroAnc_c132 = true := by
  decide +kernel

private def treeR2_zeroAnc_n133 : RungNoAncTree :=
  .splitJ 79 treeR2_zeroAnc_c131 treeR2_zeroAnc_c132

private theorem treeR2_zeroAnc_n133_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 227 77 82 8 11 treeR2_zeroAnc_n133 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n133; dsimp only
  rw [show max 77 (3 * 8) = 77 by rfl, show min 227 (766 - 7 * 77) = 227 by rfl,
      show min 82 ((766 - max 192 1) / 7) = 82 by rfl, show min 11 (82 / 3) = 11 by rfl,
      show max 192 (max 1 ((77 - 11 + 1) / 2)) = 192 by rfl]
  rw [treeR2_zeroAnc_c131_ok, treeR2_zeroAnc_c132_ok]; rfl

private def treeR2_zeroAnc_c134 : RungNoAncTree :=
  (.splitB 209 (.leaf 1 1 3 78) (.splitT 13 (.splitB 218 (.leaf 1 1 4 75) (.leaf 1 1 4 76)) (.splitB 218 (.leaf 1 1 4 75) (.leaf 1 1 4 76))))

private theorem treeR2_zeroAnc_c134_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 227 77 79 12 14 treeR2_zeroAnc_c134 = true := by
  decide +kernel

private def treeR2_zeroAnc_c135 : RungNoAncTree :=
  (.splitT 13 (.splitJ 81 (.leaf 1 1 4 75) (.leaf 1 1 4 76)) (.splitJ 81 (.leaf 1 1 4 75) (.leaf 1 1 4 76)))

private theorem treeR2_zeroAnc_c135_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 227 80 82 12 14 treeR2_zeroAnc_c135 = true := by
  decide +kernel

private def treeR2_zeroAnc_n136 : RungNoAncTree :=
  .splitJ 79 treeR2_zeroAnc_c134 treeR2_zeroAnc_c135

private theorem treeR2_zeroAnc_n136_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 227 77 82 12 14 treeR2_zeroAnc_n136 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n136; dsimp only
  rw [show max 77 (3 * 12) = 77 by rfl, show min 227 (766 - 7 * 77) = 227 by rfl,
      show min 82 ((766 - max 192 1) / 7) = 82 by rfl, show min 14 (82 / 3) = 14 by rfl,
      show max 192 (max 1 ((77 - 14 + 1) / 2)) = 192 by rfl]
  rw [treeR2_zeroAnc_c134_ok, treeR2_zeroAnc_c135_ok]; rfl

private def treeR2_zeroAnc_n137 : RungNoAncTree :=
  .splitT 11 treeR2_zeroAnc_n133 treeR2_zeroAnc_n136

private theorem treeR2_zeroAnc_n137_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 276 77 82 8 14 treeR2_zeroAnc_n137 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n137; dsimp only
  rw [show max 77 (3 * 8) = 77 by rfl, show min 276 (766 - 7 * 77) = 227 by rfl,
      show min 82 ((766 - max 192 1) / 7) = 82 by rfl, show min 14 (82 / 3) = 14 by rfl,
      show max 192 (max 1 ((77 - 14 + 1) / 2)) = 192 by rfl]
  rw [treeR2_zeroAnc_n133_ok, treeR2_zeroAnc_n136_ok]; rfl

private def treeR2_zeroAnc_n138 : RungNoAncTree :=
  .splitJ 76 treeR2_zeroAnc_n130 treeR2_zeroAnc_n137

private theorem treeR2_zeroAnc_n138_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 276 70 82 8 14 treeR2_zeroAnc_n138 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n138; dsimp only
  rw [show max 70 (3 * 8) = 70 by rfl, show min 276 (766 - 7 * 70) = 276 by rfl,
      show min 82 ((766 - max 192 1) / 7) = 82 by rfl, show min 14 (82 / 3) = 14 by rfl,
      show max 192 (max 1 ((70 - 14 + 1) / 2)) = 192 by rfl]
  rw [treeR2_zeroAnc_n130_ok, treeR2_zeroAnc_n137_ok]; rfl

private def treeR2_zeroAnc_n139 : RungNoAncTree :=
  .splitT 7 treeR2_zeroAnc_n117 treeR2_zeroAnc_n138

private theorem treeR2_zeroAnc_n139_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 367 70 82 1 14 treeR2_zeroAnc_n139 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n139; dsimp only
  rw [show max 70 (3 * 1) = 70 by rfl, show min 367 (766 - 7 * 70) = 276 by rfl,
      show min 82 ((766 - max 192 1) / 7) = 82 by rfl, show min 14 (82 / 3) = 14 by rfl,
      show max 192 (max 1 ((70 - 14 + 1) / 2)) = 192 by rfl]
  rw [treeR2_zeroAnc_n117_ok, treeR2_zeroAnc_n138_ok]; rfl

private def treeR2_zeroAnc_n140 : RungNoAncTree :=
  .splitJ 69 treeR2_zeroAnc_n100 treeR2_zeroAnc_n139

private theorem treeR2_zeroAnc_n140_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 367 57 82 1 14 treeR2_zeroAnc_n140 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n140; dsimp only
  rw [show max 57 (3 * 1) = 57 by rfl, show min 367 (766 - 7 * 57) = 367 by rfl,
      show min 82 ((766 - max 192 1) / 7) = 82 by rfl, show min 14 (82 / 3) = 14 by rfl,
      show max 192 (max 1 ((57 - 14 + 1) / 2)) = 192 by rfl]
  rw [treeR2_zeroAnc_n100_ok, treeR2_zeroAnc_n139_ok]; rfl

private def treeR2_zeroAnc_c141 : RungNoAncTree :=
  (.splitT 18 (.splitB 213 (.leaf 1 1 3 74) (.leaf 1 1 3 76)) (.splitB 213 (.leaf 1 1 3 74) (.leaf 1 1 3 76)))

private theorem treeR2_zeroAnc_c141_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 235 57 63 15 23 treeR2_zeroAnc_c141 = true := by
  decide +kernel

private def treeR2_zeroAnc_c142 : RungNoAncTree :=
  (.splitT 19 (.splitB 213 (.leaf 1 1 3 76) (.splitT 17 (.splitJ 66 (.leaf 1 1 4 72) (.leaf 1 1 4 73)) (.splitJ 66 (.leaf 1 1 4 72) (.leaf 1 1 4 73)))) (.splitB 213 (.leaf 1 1 3 76) (.splitJ 66 (.leaf 1 1 4 72) (.leaf 1 1 4 73))))

private theorem treeR2_zeroAnc_c142_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 235 64 69 15 23 treeR2_zeroAnc_c142 = true := by
  decide +kernel

private def treeR2_zeroAnc_n143 : RungNoAncTree :=
  .splitJ 63 treeR2_zeroAnc_c141 treeR2_zeroAnc_c142

private theorem treeR2_zeroAnc_n143_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 235 57 69 15 23 treeR2_zeroAnc_n143 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n143; dsimp only
  rw [show max 57 (3 * 15) = 57 by rfl, show min 235 (766 - 7 * 57) = 235 by rfl,
      show min 69 ((766 - max 192 1) / 7) = 69 by rfl, show min 23 (69 / 3) = 23 by rfl,
      show max 192 (max 1 ((57 - 23 + 1) / 2)) = 192 by rfl]
  rw [treeR2_zeroAnc_c141_ok, treeR2_zeroAnc_c142_ok]; rfl

private def treeR2_zeroAnc_c144 : RungNoAncTree :=
  (.splitT 18 (.splitB 257 (.leaf 1 1 3 77) (.splitJ 60 (.leaf 1 1 4 75) (.leaf 1 1 4 76))) (.splitB 257 (.leaf 1 1 3 77) (.splitJ 60 (.leaf 1 1 4 75) (.leaf 1 1 4 76))))

private theorem treeR2_zeroAnc_c144_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 236 279 57 63 15 23 treeR2_zeroAnc_c144 = true := by
  decide +kernel

private def treeR2_zeroAnc_c145 : RungNoAncTree :=
  (.splitB 257 (.splitT 17 (.splitJ 66 (.leaf 1 1 4 74) (.leaf 1 1 4 75)) (.splitJ 66 (.leaf 1 1 4 74) (.leaf 1 1 4 75))) (.splitT 17 (.splitJ 66 (.leaf 1 1 4 76) (.leaf 1 1 4 77)) (.splitJ 66 (.leaf 1 1 4 76) (.leaf 1 1 4 77))))

private theorem treeR2_zeroAnc_c145_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 236 279 64 69 15 19 treeR2_zeroAnc_c145 = true := by
  decide +kernel

private def treeR2_zeroAnc_c146 : RungNoAncTree :=
  (.splitB 257 (.splitJ 66 (.leaf 1 1 4 74) (.leaf 1 1 4 75)) (.splitJ 66 (.leaf 1 1 4 76) (.leaf 1 1 4 77)))

private theorem treeR2_zeroAnc_c146_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 236 279 64 69 20 23 treeR2_zeroAnc_c146 = true := by
  decide +kernel

private def treeR2_zeroAnc_n147 : RungNoAncTree :=
  .splitT 19 treeR2_zeroAnc_c145 treeR2_zeroAnc_c146

private theorem treeR2_zeroAnc_n147_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 236 279 64 69 15 23 treeR2_zeroAnc_n147 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n147; dsimp only
  rw [show max 64 (3 * 15) = 64 by rfl, show min 279 (766 - 7 * 64) = 279 by rfl,
      show min 69 ((766 - max 236 1) / 7) = 69 by rfl, show min 23 (69 / 3) = 23 by rfl,
      show max 236 (max 1 ((64 - 23 + 1) / 2)) = 236 by rfl]
  rw [treeR2_zeroAnc_c145_ok, treeR2_zeroAnc_c146_ok]; rfl

private def treeR2_zeroAnc_n148 : RungNoAncTree :=
  .splitJ 63 treeR2_zeroAnc_c144 treeR2_zeroAnc_n147

private theorem treeR2_zeroAnc_n148_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 236 279 57 69 15 23 treeR2_zeroAnc_n148 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n148; dsimp only
  rw [show max 57 (3 * 15) = 57 by rfl, show min 279 (766 - 7 * 57) = 279 by rfl,
      show min 69 ((766 - max 236 1) / 7) = 69 by rfl, show min 23 (69 / 3) = 23 by rfl,
      show max 236 (max 1 ((57 - 23 + 1) / 2)) = 236 by rfl]
  rw [treeR2_zeroAnc_c144_ok, treeR2_zeroAnc_n147_ok]; rfl

private def treeR2_zeroAnc_n149 : RungNoAncTree :=
  .splitB 235 treeR2_zeroAnc_n143 treeR2_zeroAnc_n148

private theorem treeR2_zeroAnc_n149_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 279 57 69 15 23 treeR2_zeroAnc_n149 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n149; dsimp only
  rw [show max 57 (3 * 15) = 57 by rfl, show min 279 (766 - 7 * 57) = 279 by rfl,
      show min 69 ((766 - max 192 1) / 7) = 69 by rfl, show min 23 (69 / 3) = 23 by rfl,
      show max 192 (max 1 ((57 - 23 + 1) / 2)) = 192 by rfl]
  rw [treeR2_zeroAnc_n143_ok, treeR2_zeroAnc_n148_ok]; rfl

private def treeR2_zeroAnc_c150 : RungNoAncTree :=
  (.splitT 18 (.splitB 301 (.splitJ 60 (.leaf 1 1 4 77) (.leaf 1 1 4 77)) (.splitJ 60 (.leaf 1 1 4 78) (.leaf 1 1 4 79))) (.splitB 301 (.splitJ 60 (.leaf 1 1 4 77) (.leaf 1 1 4 77)) (.splitJ 60 (.leaf 1 1 4 78) (.leaf 1 1 4 79))))

private theorem treeR2_zeroAnc_c150_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 280 323 57 63 15 23 treeR2_zeroAnc_c150 = true := by
  decide +kernel

private def treeR2_zeroAnc_c151 : RungNoAncTree :=
  (.splitB 299 (.splitJ 66 (.leaf 1 1 4 78) (.splitT 16 (.splitB 288 (.leaf 1 1 4 78) (.leaf 1 1 4 79)) (.splitB 288 (.leaf 1 1 4 78) (.leaf 1 1 4 79)))) (.leaf 1 1 4 79))

private theorem treeR2_zeroAnc_c151_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 280 318 64 69 15 17 treeR2_zeroAnc_c151 = true := by
  decide +kernel

private def treeR2_zeroAnc_c152 : RungNoAncTree :=
  (.splitB 299 (.splitJ 66 (.leaf 1 1 4 78) (.splitB 288 (.leaf 1 1 4 78) (.leaf 1 1 4 79))) (.leaf 1 1 4 79))

private theorem treeR2_zeroAnc_c152_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 280 318 64 69 18 19 treeR2_zeroAnc_c152 = true := by
  decide +kernel

private def treeR2_zeroAnc_n153 : RungNoAncTree :=
  .splitT 17 treeR2_zeroAnc_c151 treeR2_zeroAnc_c152

private theorem treeR2_zeroAnc_n153_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 280 318 64 69 15 19 treeR2_zeroAnc_n153 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n153; dsimp only
  rw [show max 64 (3 * 15) = 64 by rfl, show min 318 (766 - 7 * 64) = 318 by rfl,
      show min 69 ((766 - max 280 1) / 7) = 69 by rfl, show min 19 (69 / 3) = 19 by rfl,
      show max 280 (max 1 ((64 - 19 + 1) / 2)) = 280 by rfl]
  rw [treeR2_zeroAnc_c151_ok, treeR2_zeroAnc_c152_ok]; rfl

private def treeR2_zeroAnc_c154 : RungNoAncTree :=
  (.splitB 299 (.splitJ 66 (.leaf 1 1 4 78) (.splitT 21 (.splitB 288 (.leaf 1 1 4 78) (.leaf 1 1 4 79)) (.splitB 288 (.leaf 1 1 4 78) (.leaf 1 1 4 79)))) (.leaf 1 1 4 79))

private theorem treeR2_zeroAnc_c154_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 280 318 64 69 20 23 treeR2_zeroAnc_c154 = true := by
  decide +kernel

private def treeR2_zeroAnc_n155 : RungNoAncTree :=
  .splitT 19 treeR2_zeroAnc_n153 treeR2_zeroAnc_c154

private theorem treeR2_zeroAnc_n155_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 280 323 64 69 15 23 treeR2_zeroAnc_n155 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n155; dsimp only
  rw [show max 64 (3 * 15) = 64 by rfl, show min 323 (766 - 7 * 64) = 318 by rfl,
      show min 69 ((766 - max 280 1) / 7) = 69 by rfl, show min 23 (69 / 3) = 23 by rfl,
      show max 280 (max 1 ((64 - 23 + 1) / 2)) = 280 by rfl]
  rw [treeR2_zeroAnc_n153_ok, treeR2_zeroAnc_c154_ok]; rfl

private def treeR2_zeroAnc_n156 : RungNoAncTree :=
  .splitJ 63 treeR2_zeroAnc_c150 treeR2_zeroAnc_n155

private theorem treeR2_zeroAnc_n156_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 280 323 57 69 15 23 treeR2_zeroAnc_n156 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n156; dsimp only
  rw [show max 57 (3 * 15) = 57 by rfl, show min 323 (766 - 7 * 57) = 323 by rfl,
      show min 69 ((766 - max 280 1) / 7) = 69 by rfl, show min 23 (69 / 3) = 23 by rfl,
      show max 280 (max 1 ((57 - 23 + 1) / 2)) = 280 by rfl]
  rw [treeR2_zeroAnc_c150_ok, treeR2_zeroAnc_n155_ok]; rfl

private def treeR2_zeroAnc_c157 : RungNoAncTree :=
  (.splitT 18 (.splitB 345 (.splitJ 60 (.leaf 1 1 4 80) (.leaf 1 1 4 80)) (.leaf 1 1 4 80)) (.splitB 345 (.splitJ 60 (.leaf 1 1 4 80) (.leaf 1 1 4 80)) (.leaf 1 1 4 80)))

private theorem treeR2_zeroAnc_c157_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 324 367 57 69 15 23 treeR2_zeroAnc_c157 = true := by
  decide +kernel

private def treeR2_zeroAnc_n158 : RungNoAncTree :=
  .splitB 323 treeR2_zeroAnc_n156 treeR2_zeroAnc_c157

private theorem treeR2_zeroAnc_n158_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 280 367 57 69 15 23 treeR2_zeroAnc_n158 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n158; dsimp only
  rw [show max 57 (3 * 15) = 57 by rfl, show min 367 (766 - 7 * 57) = 367 by rfl,
      show min 69 ((766 - max 280 1) / 7) = 69 by rfl, show min 23 (69 / 3) = 23 by rfl,
      show max 280 (max 1 ((57 - 23 + 1) / 2)) = 280 by rfl]
  rw [treeR2_zeroAnc_n156_ok, treeR2_zeroAnc_c157_ok]; rfl

private def treeR2_zeroAnc_n159 : RungNoAncTree :=
  .splitB 279 treeR2_zeroAnc_n149 treeR2_zeroAnc_n158

private theorem treeR2_zeroAnc_n159_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 367 57 69 15 27 treeR2_zeroAnc_n159 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n159; dsimp only
  rw [show max 57 (3 * 15) = 57 by rfl, show min 367 (766 - 7 * 57) = 367 by rfl,
      show min 69 ((766 - max 192 1) / 7) = 69 by rfl, show min 27 (69 / 3) = 23 by rfl,
      show max 192 (max 1 ((57 - 23 + 1) / 2)) = 192 by rfl]
  rw [treeR2_zeroAnc_n149_ok, treeR2_zeroAnc_n158_ok]; rfl

private def treeR2_zeroAnc_c160 : RungNoAncTree :=
  (.splitB 213 (.leaf 1 1 3 77) (.splitT 16 (.splitJ 71 (.leaf 1 1 4 74) (.leaf 1 1 4 74)) (.splitJ 71 (.leaf 1 1 4 74) (.leaf 1 1 4 74))))

private theorem treeR2_zeroAnc_c160_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 234 70 73 15 18 treeR2_zeroAnc_c160 = true := by
  decide +kernel

private def treeR2_zeroAnc_c161 : RungNoAncTree :=
  (.splitB 213 (.leaf 1 1 3 78) (.splitT 16 (.splitB 224 (.leaf 1 1 4 75) (.leaf 1 1 4 76)) (.splitB 224 (.leaf 1 1 4 75) (.leaf 1 1 4 76))))

private theorem treeR2_zeroAnc_c161_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 234 74 76 15 18 treeR2_zeroAnc_c161 = true := by
  decide +kernel

private def treeR2_zeroAnc_n162 : RungNoAncTree :=
  .splitJ 73 treeR2_zeroAnc_c160 treeR2_zeroAnc_c161

private theorem treeR2_zeroAnc_n162_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 234 70 76 15 18 treeR2_zeroAnc_n162 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n162; dsimp only
  rw [show max 70 (3 * 15) = 70 by rfl, show min 234 (766 - 7 * 70) = 234 by rfl,
      show min 76 ((766 - max 192 1) / 7) = 76 by rfl, show min 18 (76 / 3) = 18 by rfl,
      show max 192 (max 1 ((70 - 18 + 1) / 2)) = 192 by rfl]
  rw [treeR2_zeroAnc_c160_ok, treeR2_zeroAnc_c161_ok]; rfl

private def treeR2_zeroAnc_c163 : RungNoAncTree :=
  (.splitJ 73 (.splitB 213 (.leaf 1 1 3 77) (.splitJ 71 (.leaf 1 1 4 74) (.leaf 1 1 4 74))) (.splitB 213 (.leaf 1 1 3 78) (.splitT 20 (.splitB 224 (.leaf 1 1 4 75) (.leaf 1 1 4 76)) (.splitB 224 (.leaf 1 1 4 75) (.leaf 1 1 4 76)))))

private theorem treeR2_zeroAnc_c163_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 234 70 76 19 21 treeR2_zeroAnc_c163 = true := by
  decide +kernel

private def treeR2_zeroAnc_n164 : RungNoAncTree :=
  .splitT 18 treeR2_zeroAnc_n162 treeR2_zeroAnc_c163

private theorem treeR2_zeroAnc_n164_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 234 70 76 15 21 treeR2_zeroAnc_n164 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n164; dsimp only
  rw [show max 70 (3 * 15) = 70 by rfl, show min 234 (766 - 7 * 70) = 234 by rfl,
      show min 76 ((766 - max 192 1) / 7) = 76 by rfl, show min 21 (76 / 3) = 21 by rfl,
      show max 192 (max 1 ((70 - 21 + 1) / 2)) = 192 by rfl]
  rw [treeR2_zeroAnc_n162_ok, treeR2_zeroAnc_c163_ok]; rfl

private def treeR2_zeroAnc_c165 : RungNoAncTree :=
  (.splitJ 72 (.splitT 16 (.splitB 245 (.leaf 1 1 4 76) (.leaf 1 1 4 76)) (.splitB 245 (.leaf 1 1 4 76) (.leaf 1 1 4 76))) (.splitT 16 (.splitB 245 (.leaf 1 1 4 76) (.leaf 1 1 4 77)) (.splitB 245 (.leaf 1 1 4 76) (.leaf 1 1 4 77))))

private theorem treeR2_zeroAnc_c165_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 235 255 70 75 15 18 treeR2_zeroAnc_c165 = true := by
  decide +kernel

private def treeR2_zeroAnc_c166 : RungNoAncTree :=
  (.splitT 16 (.splitB 266 (.leaf 1 1 4 77) (.leaf 1 1 4 78)) (.splitB 266 (.leaf 1 1 4 77) (.leaf 1 1 4 78)))

private theorem treeR2_zeroAnc_c166_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 256 276 70 75 15 18 treeR2_zeroAnc_c166 = true := by
  decide +kernel

private def treeR2_zeroAnc_n167 : RungNoAncTree :=
  .splitB 255 treeR2_zeroAnc_c165 treeR2_zeroAnc_c166

private theorem treeR2_zeroAnc_n167_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 235 276 70 75 15 18 treeR2_zeroAnc_n167 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n167; dsimp only
  rw [show max 70 (3 * 15) = 70 by rfl, show min 276 (766 - 7 * 70) = 276 by rfl,
      show min 75 ((766 - max 235 1) / 7) = 75 by rfl, show min 18 (75 / 3) = 18 by rfl,
      show max 235 (max 1 ((70 - 18 + 1) / 2)) = 235 by rfl]
  rw [treeR2_zeroAnc_c165_ok, treeR2_zeroAnc_c166_ok]; rfl

private def treeR2_zeroAnc_c168 : RungNoAncTree :=
  (.splitJ 72 (.splitT 20 (.splitB 245 (.leaf 1 1 4 76) (.leaf 1 1 4 76)) (.splitB 245 (.leaf 1 1 4 76) (.leaf 1 1 4 76))) (.splitT 20 (.splitB 245 (.leaf 1 1 4 76) (.leaf 1 1 4 77)) (.splitB 245 (.leaf 1 1 4 76) (.leaf 1 1 4 77))))

private theorem treeR2_zeroAnc_c168_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 235 255 70 75 19 21 treeR2_zeroAnc_c168 = true := by
  decide +kernel

private def treeR2_zeroAnc_c169 : RungNoAncTree :=
  (.splitT 20 (.splitB 266 (.leaf 1 1 4 77) (.leaf 1 1 4 78)) (.splitB 266 (.leaf 1 1 4 77) (.leaf 1 1 4 78)))

private theorem treeR2_zeroAnc_c169_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 256 276 70 75 19 21 treeR2_zeroAnc_c169 = true := by
  decide +kernel

private def treeR2_zeroAnc_n170 : RungNoAncTree :=
  .splitB 255 treeR2_zeroAnc_c168 treeR2_zeroAnc_c169

private theorem treeR2_zeroAnc_n170_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 235 276 70 75 19 21 treeR2_zeroAnc_n170 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n170; dsimp only
  rw [show max 70 (3 * 19) = 70 by rfl, show min 276 (766 - 7 * 70) = 276 by rfl,
      show min 75 ((766 - max 235 1) / 7) = 75 by rfl, show min 21 (75 / 3) = 21 by rfl,
      show max 235 (max 1 ((70 - 21 + 1) / 2)) = 235 by rfl]
  rw [treeR2_zeroAnc_c168_ok, treeR2_zeroAnc_c169_ok]; rfl

private def treeR2_zeroAnc_n171 : RungNoAncTree :=
  .splitT 18 treeR2_zeroAnc_n167 treeR2_zeroAnc_n170

private theorem treeR2_zeroAnc_n171_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 235 276 70 76 15 21 treeR2_zeroAnc_n171 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n171; dsimp only
  rw [show max 70 (3 * 15) = 70 by rfl, show min 276 (766 - 7 * 70) = 276 by rfl,
      show min 76 ((766 - max 235 1) / 7) = 75 by rfl, show min 21 (75 / 3) = 21 by rfl,
      show max 235 (max 1 ((70 - 21 + 1) / 2)) = 235 by rfl]
  rw [treeR2_zeroAnc_n167_ok, treeR2_zeroAnc_n170_ok]; rfl

private def treeR2_zeroAnc_n172 : RungNoAncTree :=
  .splitB 234 treeR2_zeroAnc_n164 treeR2_zeroAnc_n171

private theorem treeR2_zeroAnc_n172_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 276 70 76 15 21 treeR2_zeroAnc_n172 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n172; dsimp only
  rw [show max 70 (3 * 15) = 70 by rfl, show min 276 (766 - 7 * 70) = 276 by rfl,
      show min 76 ((766 - max 192 1) / 7) = 76 by rfl, show min 21 (76 / 3) = 21 by rfl,
      show max 192 (max 1 ((70 - 21 + 1) / 2)) = 192 by rfl]
  rw [treeR2_zeroAnc_n164_ok, treeR2_zeroAnc_n171_ok]; rfl

private def treeR2_zeroAnc_c173 : RungNoAncTree :=
  (.splitB 209 (.leaf 1 1 3 78) (.splitT 16 (.splitB 218 (.leaf 1 1 4 75) (.leaf 1 1 4 76)) (.splitB 218 (.leaf 1 1 4 75) (.leaf 1 1 4 76))))

private theorem treeR2_zeroAnc_c173_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 227 77 79 15 18 treeR2_zeroAnc_c173 = true := by
  decide +kernel

private def treeR2_zeroAnc_c174 : RungNoAncTree :=
  (.splitT 16 (.splitJ 81 (.leaf 1 1 4 75) (.leaf 1 1 4 76)) (.splitJ 81 (.leaf 1 1 4 75) (.leaf 1 1 4 76)))

private theorem treeR2_zeroAnc_c174_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 227 80 82 15 18 treeR2_zeroAnc_c174 = true := by
  decide +kernel

private def treeR2_zeroAnc_n175 : RungNoAncTree :=
  .splitJ 79 treeR2_zeroAnc_c173 treeR2_zeroAnc_c174

private theorem treeR2_zeroAnc_n175_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 227 77 82 15 18 treeR2_zeroAnc_n175 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n175; dsimp only
  rw [show max 77 (3 * 15) = 77 by rfl, show min 227 (766 - 7 * 77) = 227 by rfl,
      show min 82 ((766 - max 192 1) / 7) = 82 by rfl, show min 18 (82 / 3) = 18 by rfl,
      show max 192 (max 1 ((77 - 18 + 1) / 2)) = 192 by rfl]
  rw [treeR2_zeroAnc_c173_ok, treeR2_zeroAnc_c174_ok]; rfl

private def treeR2_zeroAnc_c176 : RungNoAncTree :=
  (.splitB 209 (.leaf 1 1 3 78) (.splitT 20 (.splitB 218 (.leaf 1 1 4 75) (.leaf 1 1 4 76)) (.splitB 218 (.leaf 1 1 4 75) (.leaf 1 1 4 76))))

private theorem treeR2_zeroAnc_c176_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 227 77 79 19 21 treeR2_zeroAnc_c176 = true := by
  decide +kernel

private def treeR2_zeroAnc_c177 : RungNoAncTree :=
  (.splitT 20 (.splitJ 81 (.leaf 1 1 4 75) (.leaf 1 1 4 76)) (.splitJ 81 (.leaf 1 1 4 75) (.leaf 1 1 4 76)))

private theorem treeR2_zeroAnc_c177_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 227 80 82 19 21 treeR2_zeroAnc_c177 = true := by
  decide +kernel

private def treeR2_zeroAnc_n178 : RungNoAncTree :=
  .splitJ 79 treeR2_zeroAnc_c176 treeR2_zeroAnc_c177

private theorem treeR2_zeroAnc_n178_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 227 77 82 19 21 treeR2_zeroAnc_n178 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n178; dsimp only
  rw [show max 77 (3 * 19) = 77 by rfl, show min 227 (766 - 7 * 77) = 227 by rfl,
      show min 82 ((766 - max 192 1) / 7) = 82 by rfl, show min 21 (82 / 3) = 21 by rfl,
      show max 192 (max 1 ((77 - 21 + 1) / 2)) = 192 by rfl]
  rw [treeR2_zeroAnc_c176_ok, treeR2_zeroAnc_c177_ok]; rfl

private def treeR2_zeroAnc_n179 : RungNoAncTree :=
  .splitT 18 treeR2_zeroAnc_n175 treeR2_zeroAnc_n178

private theorem treeR2_zeroAnc_n179_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 276 77 82 15 21 treeR2_zeroAnc_n179 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n179; dsimp only
  rw [show max 77 (3 * 15) = 77 by rfl, show min 276 (766 - 7 * 77) = 227 by rfl,
      show min 82 ((766 - max 192 1) / 7) = 82 by rfl, show min 21 (82 / 3) = 21 by rfl,
      show max 192 (max 1 ((77 - 21 + 1) / 2)) = 192 by rfl]
  rw [treeR2_zeroAnc_n175_ok, treeR2_zeroAnc_n178_ok]; rfl

private def treeR2_zeroAnc_n180 : RungNoAncTree :=
  .splitJ 76 treeR2_zeroAnc_n172 treeR2_zeroAnc_n179

private theorem treeR2_zeroAnc_n180_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 276 70 82 15 21 treeR2_zeroAnc_n180 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n180; dsimp only
  rw [show max 70 (3 * 15) = 70 by rfl, show min 276 (766 - 7 * 70) = 276 by rfl,
      show min 82 ((766 - max 192 1) / 7) = 82 by rfl, show min 21 (82 / 3) = 21 by rfl,
      show max 192 (max 1 ((70 - 21 + 1) / 2)) = 192 by rfl]
  rw [treeR2_zeroAnc_n172_ok, treeR2_zeroAnc_n179_ok]; rfl

private def treeR2_zeroAnc_c181 : RungNoAncTree :=
  (.splitJ 73 (.splitB 213 (.leaf 1 1 3 77) (.splitJ 71 (.leaf 1 1 4 74) (.leaf 1 1 4 74))) (.splitB 213 (.leaf 1 1 3 78) (.splitT 23 (.splitB 224 (.leaf 1 1 4 75) (.leaf 1 1 4 76)) (.splitB 224 (.leaf 1 1 4 75) (.leaf 1 1 4 76)))))

private theorem treeR2_zeroAnc_c181_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 234 70 76 22 25 treeR2_zeroAnc_c181 = true := by
  decide +kernel

private def treeR2_zeroAnc_c182 : RungNoAncTree :=
  (.splitJ 72 (.splitT 23 (.splitB 245 (.leaf 1 1 4 76) (.leaf 1 1 4 76)) (.leaf 1 1 4 76)) (.splitT 23 (.splitB 245 (.leaf 1 1 4 76) (.leaf 1 1 4 77)) (.splitB 245 (.leaf 1 1 4 76) (.leaf 1 1 4 77))))

private theorem treeR2_zeroAnc_c182_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 235 255 70 75 22 25 treeR2_zeroAnc_c182 = true := by
  decide +kernel

private def treeR2_zeroAnc_c183 : RungNoAncTree :=
  (.splitT 23 (.splitB 266 (.leaf 1 1 4 77) (.leaf 1 1 4 78)) (.leaf 1 1 4 77))

private theorem treeR2_zeroAnc_c183_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 256 276 70 75 22 25 treeR2_zeroAnc_c183 = true := by
  decide +kernel

private def treeR2_zeroAnc_n184 : RungNoAncTree :=
  .splitB 255 treeR2_zeroAnc_c182 treeR2_zeroAnc_c183

private theorem treeR2_zeroAnc_n184_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 235 276 70 76 22 25 treeR2_zeroAnc_n184 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n184; dsimp only
  rw [show max 70 (3 * 22) = 70 by rfl, show min 276 (766 - 7 * 70) = 276 by rfl,
      show min 76 ((766 - max 235 1) / 7) = 75 by rfl, show min 25 (75 / 3) = 25 by rfl,
      show max 235 (max 1 ((70 - 25 + 1) / 2)) = 235 by rfl]
  rw [treeR2_zeroAnc_c182_ok, treeR2_zeroAnc_c183_ok]; rfl

private def treeR2_zeroAnc_n185 : RungNoAncTree :=
  .splitB 234 treeR2_zeroAnc_c181 treeR2_zeroAnc_n184

private theorem treeR2_zeroAnc_n185_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 276 70 76 22 27 treeR2_zeroAnc_n185 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n185; dsimp only
  rw [show max 70 (3 * 22) = 70 by rfl, show min 276 (766 - 7 * 70) = 276 by rfl,
      show min 76 ((766 - max 192 1) / 7) = 76 by rfl, show min 27 (76 / 3) = 25 by rfl,
      show max 192 (max 1 ((70 - 25 + 1) / 2)) = 192 by rfl]
  rw [treeR2_zeroAnc_c181_ok, treeR2_zeroAnc_n184_ok]; rfl

private def treeR2_zeroAnc_c186 : RungNoAncTree :=
  (.splitB 209 (.leaf 1 1 3 78) (.splitT 23 (.splitB 218 (.leaf 1 1 4 75) (.leaf 1 1 4 76)) (.splitB 218 (.leaf 1 1 4 75) (.leaf 1 1 4 76))))

private theorem treeR2_zeroAnc_c186_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 227 77 79 22 24 treeR2_zeroAnc_c186 = true := by
  decide +kernel

private def treeR2_zeroAnc_c187 : RungNoAncTree :=
  (.splitT 23 (.splitJ 81 (.leaf 1 1 4 75) (.leaf 1 1 4 76)) (.splitJ 81 (.leaf 1 1 4 75) (.leaf 1 1 4 76)))

private theorem treeR2_zeroAnc_c187_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 227 80 82 22 24 treeR2_zeroAnc_c187 = true := by
  decide +kernel

private def treeR2_zeroAnc_n188 : RungNoAncTree :=
  .splitJ 79 treeR2_zeroAnc_c186 treeR2_zeroAnc_c187

private theorem treeR2_zeroAnc_n188_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 227 77 82 22 24 treeR2_zeroAnc_n188 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n188; dsimp only
  rw [show max 77 (3 * 22) = 77 by rfl, show min 227 (766 - 7 * 77) = 227 by rfl,
      show min 82 ((766 - max 192 1) / 7) = 82 by rfl, show min 24 (82 / 3) = 24 by rfl,
      show max 192 (max 1 ((77 - 24 + 1) / 2)) = 192 by rfl]
  rw [treeR2_zeroAnc_c186_ok, treeR2_zeroAnc_c187_ok]; rfl

private def treeR2_zeroAnc_c189 : RungNoAncTree :=
  (.splitJ 79 (.splitB 209 (.leaf 1 1 3 78) (.splitB 218 (.leaf 1 1 4 76) (.leaf 1 1 4 76))) (.splitT 26 (.splitJ 81 (.leaf 1 1 4 75) (.leaf 1 1 4 76)) (.leaf 1 1 4 76)))

private theorem treeR2_zeroAnc_c189_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 227 77 82 25 27 treeR2_zeroAnc_c189 = true := by
  decide +kernel

private def treeR2_zeroAnc_n190 : RungNoAncTree :=
  .splitT 24 treeR2_zeroAnc_n188 treeR2_zeroAnc_c189

private theorem treeR2_zeroAnc_n190_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 276 77 82 22 27 treeR2_zeroAnc_n190 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n190; dsimp only
  rw [show max 77 (3 * 22) = 77 by rfl, show min 276 (766 - 7 * 77) = 227 by rfl,
      show min 82 ((766 - max 192 1) / 7) = 82 by rfl, show min 27 (82 / 3) = 27 by rfl,
      show max 192 (max 1 ((77 - 27 + 1) / 2)) = 192 by rfl]
  rw [treeR2_zeroAnc_n188_ok, treeR2_zeroAnc_c189_ok]; rfl

private def treeR2_zeroAnc_n191 : RungNoAncTree :=
  .splitJ 76 treeR2_zeroAnc_n185 treeR2_zeroAnc_n190

private theorem treeR2_zeroAnc_n191_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 276 70 82 22 27 treeR2_zeroAnc_n191 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n191; dsimp only
  rw [show max 70 (3 * 22) = 70 by rfl, show min 276 (766 - 7 * 70) = 276 by rfl,
      show min 82 ((766 - max 192 1) / 7) = 82 by rfl, show min 27 (82 / 3) = 27 by rfl,
      show max 192 (max 1 ((70 - 27 + 1) / 2)) = 192 by rfl]
  rw [treeR2_zeroAnc_n185_ok, treeR2_zeroAnc_n190_ok]; rfl

private def treeR2_zeroAnc_n192 : RungNoAncTree :=
  .splitT 21 treeR2_zeroAnc_n180 treeR2_zeroAnc_n191

private theorem treeR2_zeroAnc_n192_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 367 70 82 15 27 treeR2_zeroAnc_n192 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n192; dsimp only
  rw [show max 70 (3 * 15) = 70 by rfl, show min 367 (766 - 7 * 70) = 276 by rfl,
      show min 82 ((766 - max 192 1) / 7) = 82 by rfl, show min 27 (82 / 3) = 27 by rfl,
      show max 192 (max 1 ((70 - 27 + 1) / 2)) = 192 by rfl]
  rw [treeR2_zeroAnc_n180_ok, treeR2_zeroAnc_n191_ok]; rfl

private def treeR2_zeroAnc_n193 : RungNoAncTree :=
  .splitJ 69 treeR2_zeroAnc_n159 treeR2_zeroAnc_n192

private theorem treeR2_zeroAnc_n193_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 367 57 82 15 27 treeR2_zeroAnc_n193 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n193; dsimp only
  rw [show max 57 (3 * 15) = 57 by rfl, show min 367 (766 - 7 * 57) = 367 by rfl,
      show min 82 ((766 - max 192 1) / 7) = 82 by rfl, show min 27 (82 / 3) = 27 by rfl,
      show max 192 (max 1 ((57 - 27 + 1) / 2)) = 192 by rfl]
  rw [treeR2_zeroAnc_n159_ok, treeR2_zeroAnc_n192_ok]; rfl

private def treeR2_zeroAnc_n194 : RungNoAncTree :=
  .splitT 14 treeR2_zeroAnc_n140 treeR2_zeroAnc_n193

private theorem treeR2_zeroAnc_n194_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 192 367 57 83 1 27 treeR2_zeroAnc_n194 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n194; dsimp only
  rw [show max 57 (3 * 1) = 57 by rfl, show min 367 (766 - 7 * 57) = 367 by rfl,
      show min 83 ((766 - max 192 1) / 7) = 82 by rfl, show min 27 (82 / 3) = 27 by rfl,
      show max 192 (max 1 ((57 - 27 + 1) / 2)) = 192 by rfl]
  rw [treeR2_zeroAnc_n140_ok, treeR2_zeroAnc_n193_ok]; rfl

private def treeR2_zeroAnc_n195 : RungNoAncTree :=
  .splitB 191 treeR2_zeroAnc_n69 treeR2_zeroAnc_n194

private theorem treeR2_zeroAnc_n195_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 11 367 57 83 1 36 treeR2_zeroAnc_n195 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n195; dsimp only
  rw [show max 57 (3 * 1) = 57 by rfl, show min 367 (766 - 7 * 57) = 367 by rfl,
      show min 83 ((766 - max 11 1) / 7) = 83 by rfl, show min 36 (83 / 3) = 27 by rfl,
      show max 11 (max 1 ((57 - 27 + 1) / 2)) = 15 by rfl]
  rw [treeR2_zeroAnc_n69_ok, treeR2_zeroAnc_n194_ok]; rfl

private def treeR2_zeroAnc_c196 : RungNoAncTree :=
  (.splitT 5 (.splitJ 89 (.leaf 1 1 3 75) (.leaf 1 1 3 76)) (.splitJ 89 (.leaf 1 1 3 75) (.leaf 1 1 3 76)))

private theorem treeR2_zeroAnc_c196_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 38 108 84 94 1 9 treeR2_zeroAnc_c196 = true := by
  decide +kernel

private def treeR2_zeroAnc_c197 : RungNoAncTree :=
  (.splitB 143 (.splitJ 88 (.splitB 126 (.leaf 1 1 4 72) (.leaf 1 1 4 72)) (.splitB 126 (.leaf 1 1 3 78) (.leaf 1 1 3 78))) (.splitT 3 (.splitB 161 (.splitB 152 (.leaf 1 1 4 74) (.leaf 1 1 4 74)) (.splitB 170 (.leaf 1 1 4 75) (.leaf 1 1 4 75))) (.splitB 161 (.splitB 152 (.leaf 1 1 4 74) (.leaf 1 1 4 74)) (.splitB 170 (.leaf 1 1 4 75) (.leaf 1 1 4 75)))))

private theorem treeR2_zeroAnc_c197_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 109 178 84 93 1 5 treeR2_zeroAnc_c197 = true := by
  decide +kernel

private def treeR2_zeroAnc_c198 : RungNoAncTree :=
  (.splitB 143 (.splitJ 88 (.splitB 126 (.leaf 1 1 4 72) (.leaf 1 1 4 72)) (.splitB 126 (.leaf 1 1 3 78) (.leaf 1 1 3 78))) (.splitB 161 (.splitB 152 (.leaf 1 1 4 74) (.leaf 1 1 4 74)) (.splitB 170 (.leaf 1 1 4 75) (.leaf 1 1 4 75))))

private theorem treeR2_zeroAnc_c198_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 109 178 84 93 6 9 treeR2_zeroAnc_c198 = true := by
  decide +kernel

private def treeR2_zeroAnc_n199 : RungNoAncTree :=
  .splitT 5 treeR2_zeroAnc_c197 treeR2_zeroAnc_c198

private theorem treeR2_zeroAnc_n199_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 109 178 84 94 1 9 treeR2_zeroAnc_n199 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n199; dsimp only
  rw [show max 84 (3 * 1) = 84 by rfl, show min 178 (766 - 7 * 84) = 178 by rfl,
      show min 94 ((766 - max 109 1) / 7) = 93 by rfl, show min 9 (93 / 3) = 9 by rfl,
      show max 109 (max 1 ((84 - 9 + 1) / 2)) = 109 by rfl]
  rw [treeR2_zeroAnc_c197_ok, treeR2_zeroAnc_c198_ok]; rfl

private def treeR2_zeroAnc_n200 : RungNoAncTree :=
  .splitB 108 treeR2_zeroAnc_c196 treeR2_zeroAnc_n199

private theorem treeR2_zeroAnc_n200_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 38 178 84 94 1 9 treeR2_zeroAnc_n200 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n200; dsimp only
  rw [show max 84 (3 * 1) = 84 by rfl, show min 178 (766 - 7 * 84) = 178 by rfl,
      show min 94 ((766 - max 38 1) / 7) = 94 by rfl, show min 9 (94 / 3) = 9 by rfl,
      show max 38 (max 1 ((84 - 9 + 1) / 2)) = 38 by rfl]
  rw [treeR2_zeroAnc_c196_ok, treeR2_zeroAnc_n199_ok]; rfl

private def treeR2_zeroAnc_c201 : RungNoAncTree :=
  (.splitT 5 (.splitJ 99 (.leaf 1 1 4 73) (.leaf 1 1 4 75)) (.splitB 72 (.splitJ 99 (.leaf 1 1 4 73) (.leaf 1 1 4 75)) (.leaf 1 1 4 74)))

private theorem treeR2_zeroAnc_c201_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 38 178 95 104 1 9 treeR2_zeroAnc_c201 = true := by
  decide +kernel

private def treeR2_zeroAnc_n202 : RungNoAncTree :=
  .splitJ 94 treeR2_zeroAnc_n200 treeR2_zeroAnc_c201

private theorem treeR2_zeroAnc_n202_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 33 178 84 105 1 9 treeR2_zeroAnc_n202 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n202; dsimp only
  rw [show max 84 (3 * 1) = 84 by rfl, show min 178 (766 - 7 * 84) = 178 by rfl,
      show min 105 ((766 - max 33 1) / 7) = 104 by rfl, show min 9 (104 / 3) = 9 by rfl,
      show max 33 (max 1 ((84 - 9 + 1) / 2)) = 38 by rfl]
  rw [treeR2_zeroAnc_n200_ok, treeR2_zeroAnc_c201_ok]; rfl

private def treeR2_zeroAnc_c203 : RungNoAncTree :=
  (.splitT 14 (.splitJ 89 (.leaf 1 1 3 75) (.leaf 1 1 4 71)) (.splitB 69 (.splitJ 89 (.leaf 1 1 4 68) (.leaf 1 1 4 71)) (.leaf 1 1 3 76)))

private theorem treeR2_zeroAnc_c203_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 33 105 84 94 10 18 treeR2_zeroAnc_c203 = true := by
  decide +kernel

private def treeR2_zeroAnc_c204 : RungNoAncTree :=
  (.splitT 14 (.splitB 71 (.splitJ 99 (.leaf 1 1 4 73) (.leaf 1 1 4 75)) (.leaf 1 1 4 74)) (.splitB 70 (.splitJ 99 (.leaf 1 1 4 73) (.leaf 1 1 4 75)) (.leaf 1 1 4 74)))

private theorem treeR2_zeroAnc_c204_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 33 105 95 104 10 18 treeR2_zeroAnc_c204 = true := by
  decide +kernel

private def treeR2_zeroAnc_n205 : RungNoAncTree :=
  .splitJ 94 treeR2_zeroAnc_c203 treeR2_zeroAnc_c204

private theorem treeR2_zeroAnc_n205_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 33 105 84 104 10 18 treeR2_zeroAnc_n205 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n205; dsimp only
  rw [show max 84 (3 * 10) = 84 by rfl, show min 105 (766 - 7 * 84) = 105 by rfl,
      show min 104 ((766 - max 33 1) / 7) = 104 by rfl, show min 18 (104 / 3) = 18 by rfl,
      show max 33 (max 1 ((84 - 18 + 1) / 2)) = 33 by rfl]
  rw [treeR2_zeroAnc_c203_ok, treeR2_zeroAnc_c204_ok]; rfl

private def treeR2_zeroAnc_c206 : RungNoAncTree :=
  (.splitB 142 (.splitJ 89 (.leaf 1 1 3 77) (.leaf 1 1 4 74)) (.splitT 12 (.splitJ 86 (.splitB 160 (.leaf 1 1 4 74) (.leaf 1 1 4 75)) (.leaf 1 1 4 75)) (.splitJ 86 (.splitB 160 (.leaf 1 1 4 74) (.leaf 1 1 4 75)) (.leaf 1 1 4 75))))

private theorem treeR2_zeroAnc_c206_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 106 178 84 94 10 14 treeR2_zeroAnc_c206 = true := by
  decide +kernel

private def treeR2_zeroAnc_c207 : RungNoAncTree :=
  (.splitB 142 (.splitJ 89 (.leaf 1 1 3 77) (.leaf 1 1 4 74)) (.splitJ 86 (.splitB 160 (.leaf 1 1 4 74) (.leaf 1 1 4 75)) (.leaf 1 1 4 75)))

private theorem treeR2_zeroAnc_c207_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 106 178 84 94 15 18 treeR2_zeroAnc_c207 = true := by
  decide +kernel

private def treeR2_zeroAnc_n208 : RungNoAncTree :=
  .splitT 14 treeR2_zeroAnc_c206 treeR2_zeroAnc_c207

private theorem treeR2_zeroAnc_n208_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 106 178 84 104 10 18 treeR2_zeroAnc_n208 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n208; dsimp only
  rw [show max 84 (3 * 10) = 84 by rfl, show min 178 (766 - 7 * 84) = 178 by rfl,
      show min 104 ((766 - max 106 1) / 7) = 94 by rfl, show min 18 (94 / 3) = 18 by rfl,
      show max 106 (max 1 ((84 - 18 + 1) / 2)) = 106 by rfl]
  rw [treeR2_zeroAnc_c206_ok, treeR2_zeroAnc_c207_ok]; rfl

private def treeR2_zeroAnc_n209 : RungNoAncTree :=
  .splitB 105 treeR2_zeroAnc_n205 treeR2_zeroAnc_n208

private theorem treeR2_zeroAnc_n209_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 33 178 84 105 10 18 treeR2_zeroAnc_n209 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n209; dsimp only
  rw [show max 84 (3 * 10) = 84 by rfl, show min 178 (766 - 7 * 84) = 178 by rfl,
      show min 105 ((766 - max 33 1) / 7) = 104 by rfl, show min 18 (104 / 3) = 18 by rfl,
      show max 33 (max 1 ((84 - 18 + 1) / 2)) = 33 by rfl]
  rw [treeR2_zeroAnc_n205_ok, treeR2_zeroAnc_n208_ok]; rfl

private def treeR2_zeroAnc_n210 : RungNoAncTree :=
  .splitT 9 treeR2_zeroAnc_n202 treeR2_zeroAnc_n209

private theorem treeR2_zeroAnc_n210_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 25 178 84 107 1 18 treeR2_zeroAnc_n210 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n210; dsimp only
  rw [show max 84 (3 * 1) = 84 by rfl, show min 178 (766 - 7 * 84) = 178 by rfl,
      show min 107 ((766 - max 25 1) / 7) = 105 by rfl, show min 18 (105 / 3) = 18 by rfl,
      show max 25 (max 1 ((84 - 18 + 1) / 2)) = 33 by rfl]
  rw [treeR2_zeroAnc_n202_ok, treeR2_zeroAnc_n209_ok]; rfl

private def treeR2_zeroAnc_c211 : RungNoAncTree :=
  (.splitT 23 (.splitB 67 (.splitJ 89 (.leaf 1 1 4 68) (.leaf 1 1 4 71)) (.leaf 1 1 3 76)) (.splitB 66 (.splitJ 89 (.leaf 1 1 4 67) (.leaf 1 1 4 71)) (.leaf 1 1 3 76)))

private theorem treeR2_zeroAnc_c211_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 29 103 84 94 19 27 treeR2_zeroAnc_c211 = true := by
  decide +kernel

private def treeR2_zeroAnc_c212 : RungNoAncTree :=
  (.splitB 68 (.splitJ 99 (.leaf 1 1 4 73) (.splitT 21 (.leaf 1 1 4 75) (.leaf 1 1 4 75))) (.leaf 1 1 4 74))

private theorem treeR2_zeroAnc_c212_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 34 101 95 105 19 23 treeR2_zeroAnc_c212 = true := by
  decide +kernel

private def treeR2_zeroAnc_c213 : RungNoAncTree :=
  (.splitB 67 (.splitJ 99 (.leaf 1 1 4 73) (.splitT 25 (.splitJ 102 (.leaf 1 1 4 75) (.leaf 1 1 4 76)) (.splitB 51 (.splitJ 102 (.leaf 1 1 4 75) (.leaf 1 1 4 76)) (.leaf 1 1 4 75)))) (.leaf 1 1 4 74))

private theorem treeR2_zeroAnc_c213_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 34 101 95 105 24 27 treeR2_zeroAnc_c213 = true := by
  decide +kernel

private def treeR2_zeroAnc_n214 : RungNoAncTree :=
  .splitT 23 treeR2_zeroAnc_c212 treeR2_zeroAnc_c213

private theorem treeR2_zeroAnc_n214_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 29 103 95 105 19 27 treeR2_zeroAnc_n214 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n214; dsimp only
  rw [show max 95 (3 * 19) = 95 by rfl, show min 103 (766 - 7 * 95) = 101 by rfl,
      show min 105 ((766 - max 29 1) / 7) = 105 by rfl, show min 27 (105 / 3) = 27 by rfl,
      show max 29 (max 1 ((95 - 27 + 1) / 2)) = 34 by rfl]
  rw [treeR2_zeroAnc_c212_ok, treeR2_zeroAnc_c213_ok]; rfl

private def treeR2_zeroAnc_n215 : RungNoAncTree :=
  .splitJ 94 treeR2_zeroAnc_c211 treeR2_zeroAnc_n214

private theorem treeR2_zeroAnc_n215_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 29 103 84 105 19 27 treeR2_zeroAnc_n215 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n215; dsimp only
  rw [show max 84 (3 * 19) = 84 by rfl, show min 103 (766 - 7 * 84) = 103 by rfl,
      show min 105 ((766 - max 29 1) / 7) = 105 by rfl, show min 27 (105 / 3) = 27 by rfl,
      show max 29 (max 1 ((84 - 27 + 1) / 2)) = 29 by rfl]
  rw [treeR2_zeroAnc_c211_ok, treeR2_zeroAnc_n214_ok]; rfl

private def treeR2_zeroAnc_c216 : RungNoAncTree :=
  (.splitB 141 (.splitJ 89 (.leaf 1 1 3 77) (.leaf 1 1 4 74)) (.splitT 21 (.splitB 160 (.splitJ 86 (.leaf 1 1 4 74) (.leaf 1 1 4 75)) (.leaf 1 1 4 75)) (.splitB 160 (.splitJ 86 (.leaf 1 1 4 74) (.leaf 1 1 4 75)) (.leaf 1 1 4 75))))

private theorem treeR2_zeroAnc_c216_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 104 178 84 94 19 23 treeR2_zeroAnc_c216 = true := by
  decide +kernel

private def treeR2_zeroAnc_c217 : RungNoAncTree :=
  (.splitB 141 (.splitJ 89 (.leaf 1 1 3 77) (.leaf 1 1 4 74)) (.splitB 160 (.splitJ 86 (.leaf 1 1 4 74) (.leaf 1 1 4 75)) (.leaf 1 1 4 75)))

private theorem treeR2_zeroAnc_c217_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 104 178 84 94 24 27 treeR2_zeroAnc_c217 = true := by
  decide +kernel

private def treeR2_zeroAnc_n218 : RungNoAncTree :=
  .splitT 23 treeR2_zeroAnc_c216 treeR2_zeroAnc_c217

private theorem treeR2_zeroAnc_n218_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 104 178 84 105 19 27 treeR2_zeroAnc_n218 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n218; dsimp only
  rw [show max 84 (3 * 19) = 84 by rfl, show min 178 (766 - 7 * 84) = 178 by rfl,
      show min 105 ((766 - max 104 1) / 7) = 94 by rfl, show min 27 (94 / 3) = 27 by rfl,
      show max 104 (max 1 ((84 - 27 + 1) / 2)) = 104 by rfl]
  rw [treeR2_zeroAnc_c216_ok, treeR2_zeroAnc_c217_ok]; rfl

private def treeR2_zeroAnc_n219 : RungNoAncTree :=
  .splitB 103 treeR2_zeroAnc_n215 treeR2_zeroAnc_n218

private theorem treeR2_zeroAnc_n219_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 25 178 84 105 19 27 treeR2_zeroAnc_n219 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n219; dsimp only
  rw [show max 84 (3 * 19) = 84 by rfl, show min 178 (766 - 7 * 84) = 178 by rfl,
      show min 105 ((766 - max 25 1) / 7) = 105 by rfl, show min 27 (105 / 3) = 27 by rfl,
      show max 25 (max 1 ((84 - 27 + 1) / 2)) = 29 by rfl]
  rw [treeR2_zeroAnc_n215_ok, treeR2_zeroAnc_n218_ok]; rfl

private def treeR2_zeroAnc_c220 : RungNoAncTree :=
  (.splitB 64 (.splitJ 89 (.leaf 1 1 4 68) (.leaf 1 1 4 71)) (.leaf 1 1 3 76))

private theorem treeR2_zeroAnc_c220_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 25 101 84 94 28 35 treeR2_zeroAnc_c220 = true := by
  decide +kernel

private def treeR2_zeroAnc_c221 : RungNoAncTree :=
  (.splitB 65 (.splitT 31 (.splitJ 100 (.leaf 1 1 3 77) (.leaf 1 1 3 79)) (.splitJ 100 (.leaf 1 1 4 74) (.splitT 33 (.leaf 1 1 3 79) (.leaf 1 1 4 76)))) (.leaf 1 1 4 74))

private theorem treeR2_zeroAnc_c221_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 25 101 95 105 28 35 treeR2_zeroAnc_c221 = true := by
  decide +kernel

private def treeR2_zeroAnc_n222 : RungNoAncTree :=
  .splitJ 94 treeR2_zeroAnc_c220 treeR2_zeroAnc_c221

private theorem treeR2_zeroAnc_n222_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 25 101 84 105 28 35 treeR2_zeroAnc_n222 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n222; dsimp only
  rw [show max 84 (3 * 28) = 84 by rfl, show min 101 (766 - 7 * 84) = 101 by rfl,
      show min 105 ((766 - max 25 1) / 7) = 105 by rfl, show min 35 (105 / 3) = 35 by rfl,
      show max 25 (max 1 ((84 - 35 + 1) / 2)) = 25 by rfl]
  rw [treeR2_zeroAnc_c220_ok, treeR2_zeroAnc_c221_ok]; rfl

private def treeR2_zeroAnc_c223 : RungNoAncTree :=
  (.splitB 140 (.splitJ 89 (.leaf 1 1 3 77) (.leaf 1 1 4 74)) (.splitB 159 (.leaf 1 1 3 78) (.leaf 1 1 4 75)))

private theorem treeR2_zeroAnc_c223_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 102 178 84 105 28 35 treeR2_zeroAnc_c223 = true := by
  decide +kernel

private def treeR2_zeroAnc_n224 : RungNoAncTree :=
  .splitB 101 treeR2_zeroAnc_n222 treeR2_zeroAnc_c223

private theorem treeR2_zeroAnc_n224_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 25 178 84 105 28 35 treeR2_zeroAnc_n224 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n224; dsimp only
  rw [show max 84 (3 * 28) = 84 by rfl, show min 178 (766 - 7 * 84) = 178 by rfl,
      show min 105 ((766 - max 25 1) / 7) = 105 by rfl, show min 35 (105 / 3) = 35 by rfl,
      show max 25 (max 1 ((84 - 35 + 1) / 2)) = 25 by rfl]
  rw [treeR2_zeroAnc_n222_ok, treeR2_zeroAnc_c223_ok]; rfl

private def treeR2_zeroAnc_n225 : RungNoAncTree :=
  .splitT 27 treeR2_zeroAnc_n219 treeR2_zeroAnc_n224

private theorem treeR2_zeroAnc_n225_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 25 178 84 107 19 35 treeR2_zeroAnc_n225 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n225; dsimp only
  rw [show max 84 (3 * 19) = 84 by rfl, show min 178 (766 - 7 * 84) = 178 by rfl,
      show min 107 ((766 - max 25 1) / 7) = 105 by rfl, show min 35 (105 / 3) = 35 by rfl,
      show max 25 (max 1 ((84 - 35 + 1) / 2)) = 25 by rfl]
  rw [treeR2_zeroAnc_n219_ok, treeR2_zeroAnc_n224_ok]; rfl

private def treeR2_zeroAnc_n226 : RungNoAncTree :=
  .splitT 18 treeR2_zeroAnc_n210 treeR2_zeroAnc_n225

private theorem treeR2_zeroAnc_n226_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 11 367 84 109 1 36 treeR2_zeroAnc_n226 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n226; dsimp only
  rw [show max 84 (3 * 1) = 84 by rfl, show min 367 (766 - 7 * 84) = 178 by rfl,
      show min 109 ((766 - max 11 1) / 7) = 107 by rfl, show min 36 (107 / 3) = 35 by rfl,
      show max 11 (max 1 ((84 - 35 + 1) / 2)) = 25 by rfl]
  rw [treeR2_zeroAnc_n210_ok, treeR2_zeroAnc_n225_ok]; rfl

private def treeR2_zeroAnc_n227 : RungNoAncTree :=
  .splitJ 83 treeR2_zeroAnc_n195 treeR2_zeroAnc_n226

private theorem treeR2_zeroAnc_n227_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 1 373 57 109 1 36 treeR2_zeroAnc_n227 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n227; dsimp only
  rw [show max 57 (3 * 1) = 57 by rfl, show min 373 (766 - 7 * 57) = 367 by rfl,
      show min 109 ((766 - max 1 1) / 7) = 109 by rfl, show min 36 (109 / 3) = 36 by rfl,
      show max 1 (max 1 ((57 - 36 + 1) / 2)) = 11 by rfl]
  rw [treeR2_zeroAnc_n195_ok, treeR2_zeroAnc_n226_ok]; rfl

private def treeR2_zeroAnc_n228 : RungNoAncTree :=
  .splitJ 56 treeR2_zeroAnc_n24 treeR2_zeroAnc_n227

private theorem treeR2_zeroAnc_n228_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 1 373 3 109 1 36 treeR2_zeroAnc_n228 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n228; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 373 (766 - 7 * 3) = 373 by rfl,
      show min 109 ((766 - max 1 1) / 7) = 109 by rfl, show min 36 (109 / 3) = 36 by rfl,
      show max 1 (max 1 ((3 - 36 + 1) / 2)) = 1 by rfl]
  rw [treeR2_zeroAnc_n24_ok, treeR2_zeroAnc_n227_ok]; rfl

private def treeR2_zeroAnc_c229 : RungNoAncTree :=
  (.splitB 559 (.splitB 466 (.leaf 1 1 4 79) (.leaf 1 1 4 82)) (.leaf 1 1 4 83))

private theorem treeR2_zeroAnc_c229_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 374 745 3 29 1 18 treeR2_zeroAnc_c229 = true := by
  decide +kernel

private def treeR2_zeroAnc_c230 : RungNoAncTree :=
  (.splitB 465 (.splitT 7 (.splitJ 36 (.leaf 1 1 4 80) (.leaf 1 1 4 81)) (.splitJ 36 (.leaf 1 1 4 80) (.leaf 1 1 4 81))) (.leaf 1 1 4 83))

private theorem treeR2_zeroAnc_c230_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 374 556 30 43 1 18 treeR2_zeroAnc_c230 = true := by
  decide +kernel

private def treeR2_zeroAnc_c231 : RungNoAncTree :=
  (.splitT 9 (.splitJ 50 (.splitB 416 (.leaf 1 1 4 81) (.leaf 1 1 4 82)) (.leaf 1 1 4 81)) (.splitJ 50 (.splitB 416 (.leaf 1 1 4 81) (.leaf 1 1 4 82)) (.leaf 1 1 4 81)))

private theorem treeR2_zeroAnc_c231_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 374 556 44 56 1 18 treeR2_zeroAnc_c231 = true := by
  decide +kernel

private def treeR2_zeroAnc_n232 : RungNoAncTree :=
  .splitJ 43 treeR2_zeroAnc_c230 treeR2_zeroAnc_c231

private theorem treeR2_zeroAnc_n232_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 374 745 30 56 1 18 treeR2_zeroAnc_n232 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n232; dsimp only
  rw [show max 30 (3 * 1) = 30 by rfl, show min 745 (766 - 7 * 30) = 556 by rfl,
      show min 56 ((766 - max 374 1) / 7) = 56 by rfl, show min 18 (56 / 3) = 18 by rfl,
      show max 374 (max 1 ((30 - 18 + 1) / 2)) = 374 by rfl]
  rw [treeR2_zeroAnc_c230_ok, treeR2_zeroAnc_c231_ok]; rfl

private def treeR2_zeroAnc_n233 : RungNoAncTree :=
  .splitJ 29 treeR2_zeroAnc_c229 treeR2_zeroAnc_n232

private theorem treeR2_zeroAnc_n233_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 374 745 3 109 1 36 treeR2_zeroAnc_n233 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n233; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 745 (766 - 7 * 3) = 745 by rfl,
      show min 109 ((766 - max 374 1) / 7) = 56 by rfl, show min 36 (56 / 3) = 18 by rfl,
      show max 374 (max 1 ((3 - 18 + 1) / 2)) = 374 by rfl]
  rw [treeR2_zeroAnc_c229_ok, treeR2_zeroAnc_n232_ok]; rfl

private def treeR2_zeroAnc_n234 : RungNoAncTree :=
  .splitB 373 treeR2_zeroAnc_n228 treeR2_zeroAnc_n233

private theorem treeR2_zeroAnc_n234_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 1 745 3 109 1 36 treeR2_zeroAnc_n234 = true := by
  unfold checkRungZeroAncTree treeR2_zeroAnc_n234; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 745 (766 - 7 * 3) = 745 by rfl,
      show min 109 ((766 - max 1 1) / 7) = 109 by rfl, show min 36 (109 / 3) = 36 by rfl,
      show max 1 (max 1 ((3 - 36 + 1) / 2)) = 1 by rfl]
  rw [treeR2_zeroAnc_n228_ok, treeR2_zeroAnc_n233_ok]; rfl

def treeR2_zeroAnc : RungNoAncTree := treeR2_zeroAnc_n234

theorem treeR2_zeroAnc_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 1 745 3 109 1 36 treeR2_zeroAnc = true :=
  treeR2_zeroAnc_n234_ok

end Koala6978.Jet4.Subcase2bBudgets
