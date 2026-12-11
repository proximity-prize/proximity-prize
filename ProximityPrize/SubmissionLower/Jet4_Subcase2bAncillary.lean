import ProximityPrize.SubmissionLower.Jet4_PrimaryRow4_24000_6976
import ProximityPrize.SubmissionLower.Jet4_Subcase2bAncLead
import ProximityPrize.SubmissionLower.Jet4_Subcase2bAncRow3
import ProximityPrize.SubmissionLower.Jet4_Subcase2bAncillaryCore2
import ProximityPrize.SubmissionLower.Jet4_Subcase2bBank230
import ProximityPrize.SubmissionLower.Jet4_Subcase2bBudgets
import ProximityPrize.SubmissionLower.Jet4_Subcase2bBudgetsR3_76
import ProximityPrize.SubmissionLower.Jet4_Subcase2bCase2C24B
import ProximityPrize.SubmissionLower.Jet4_Subcase2bGood2bDispatch
import ProximityPrize.SubmissionLower.Jet4_Subcase2bSound24k_V4

set_option Elab.async true
-- merged module: Jet4_Subcase2bBudgetsR2
section
set_option autoImplicit false
set_option Elab.async true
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
  (.splitB 143 (.splitJ 88 (.leaf 1 1 4 72) (.leaf 1 1 3 78)) (.splitT 3 (.splitB 161 (.leaf 1 1 4 74) (.leaf 1 1 4 75)) (.splitB 161 (.leaf 1 1 4 74) (.leaf 1 1 4 75))))

private theorem treeR2_zeroAnc_c197_ok :
    checkRungZeroAncTree 766 219000000000 1 30 (32160, 13920, 0) 23 false 109 178 84 93 1 5 treeR2_zeroAnc_c197 = true := by
  decide +kernel

private def treeR2_zeroAnc_c198 : RungNoAncTree :=
  (.splitB 143 (.splitJ 88 (.leaf 1 1 4 72) (.leaf 1 1 3 78)) (.splitB 161 (.leaf 1 1 4 74) (.leaf 1 1 4 75)))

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

end

-- merged module: Jet4_Subcase2bBudgetsR1
section
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 25000

namespace Koala6978.Jet4.Subcase2bBudgets

private def treeR1_zeroAnc_c0 : RungNoAncTree :=
  (.splitB 141 (.splitJ 13 (.splitB 71 (.splitJ 8 (.leaf 0 1 1 1) (.leaf 0 1 1 1)) (.leaf 0 1 1 1)) (.leaf 0 1 1 1)) (.splitJ 13 (.leaf 0 1 1 1) (.leaf 0 1 1 1)))

private theorem treeR1_zeroAnc_c0_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 1 281 3 23 1 14 treeR1_zeroAnc_c0 = true := by
  decide +kernel

private def treeR1_zeroAnc_c1 : RungNoAncTree :=
  (.splitB 143 (.splitB 74 (.leaf 0 1 1 1) (.leaf 0 1 1 1)) (.splitB 212 (.leaf 0 1 1 1) (.leaf 0 1 1 1)))

private theorem treeR1_zeroAnc_c1_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 1 281 24 43 1 14 treeR1_zeroAnc_c1 = true := by
  decide +kernel

private def treeR1_zeroAnc_n2 : RungNoAncTree :=
  .splitJ 23 treeR1_zeroAnc_c0 treeR1_zeroAnc_c1

private theorem treeR1_zeroAnc_n2_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 1 281 3 43 1 14 treeR1_zeroAnc_n2 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n2; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 281 (1143 - 7 * 3) = 281 by rfl,
      show min 43 ((1143 - max 1 1) / 7) = 43 by rfl, show min 14 (43 / 3) = 14 by rfl,
      show max 1 (max 1 ((3 - 14 + 1) / 2)) = 1 by rfl]
  rw [treeR1_zeroAnc_c0_ok, treeR1_zeroAnc_c1_ok]; rfl

private def treeR1_zeroAnc_c3 : RungNoAncTree :=
  (.splitJ 23 (.leaf 1 1 2 45) (.splitB 421 (.leaf 1 1 2 47) (.leaf 1 1 4 47)))

private theorem treeR1_zeroAnc_c3_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 282 561 3 43 1 14 treeR1_zeroAnc_c3 = true := by
  decide +kernel

private def treeR1_zeroAnc_n4 : RungNoAncTree :=
  .splitB 281 treeR1_zeroAnc_n2 treeR1_zeroAnc_c3

private theorem treeR1_zeroAnc_n4_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 1 561 3 43 1 27 treeR1_zeroAnc_n4 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n4; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 561 (1143 - 7 * 3) = 561 by rfl,
      show min 43 ((1143 - max 1 1) / 7) = 43 by rfl, show min 27 (43 / 3) = 14 by rfl,
      show max 1 (max 1 ((3 - 14 + 1) / 2)) = 1 by rfl]
  rw [treeR1_zeroAnc_n2_ok, treeR1_zeroAnc_c3_ok]; rfl

private def treeR1_zeroAnc_c5 : RungNoAncTree :=
  (.splitJ 63 (.splitT 11 (.splitJ 53 (.leaf 0 1 1 1) (.leaf 0 1 1 1)) (.splitB 79 (.leaf 0 1 1 1) (.leaf 0 1 1 1))) (.splitT 14 (.splitJ 73 (.leaf 0 1 1 1) (.leaf 0 1 1 1)) (.splitJ 73 (.leaf 0 1 1 1) (.leaf 0 1 1 1))))

private theorem treeR1_zeroAnc_c5_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 9 147 44 83 1 27 treeR1_zeroAnc_c5 = true := by
  decide +kernel

private def treeR1_zeroAnc_c6 : RungNoAncTree :=
  (.splitT 11 (.splitB 216 (.splitJ 53 (.leaf 0 1 1 1) (.leaf 0 1 1 1)) (.leaf 1 1 2 45)) (.splitB 216 (.splitJ 53 (.leaf 0 1 1 1) (.leaf 0 1 1 1)) (.leaf 1 1 2 45)))

private theorem treeR1_zeroAnc_c6_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 148 285 44 63 1 27 treeR1_zeroAnc_c6 = true := by
  decide +kernel

private def treeR1_zeroAnc_c7 : RungNoAncTree :=
  (.splitT 14 (.splitB 216 (.splitJ 73 (.leaf 0 1 1 1) (.leaf 1 1 3 40)) (.splitJ 73 (.leaf 1 1 3 42) (.leaf 1 1 3 45))) (.splitB 216 (.splitJ 73 (.leaf 0 1 1 1) (.leaf 1 1 3 40)) (.splitJ 73 (.leaf 1 1 3 42) (.leaf 1 1 3 45))))

private theorem treeR1_zeroAnc_c7_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 148 285 64 83 1 27 treeR1_zeroAnc_c7 = true := by
  decide +kernel

private def treeR1_zeroAnc_n8 : RungNoAncTree :=
  .splitJ 63 treeR1_zeroAnc_c6 treeR1_zeroAnc_c7

private theorem treeR1_zeroAnc_n8_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 148 285 44 83 1 27 treeR1_zeroAnc_n8 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n8; dsimp only
  rw [show max 44 (3 * 1) = 44 by rfl, show min 285 (1143 - 7 * 44) = 285 by rfl,
      show min 83 ((1143 - max 148 1) / 7) = 83 by rfl, show min 27 (83 / 3) = 27 by rfl,
      show max 148 (max 1 ((44 - 27 + 1) / 2)) = 148 by rfl]
  rw [treeR1_zeroAnc_c6_ok, treeR1_zeroAnc_c7_ok]; rfl

private def treeR1_zeroAnc_n9 : RungNoAncTree :=
  .splitB 147 treeR1_zeroAnc_c5 treeR1_zeroAnc_n8

private theorem treeR1_zeroAnc_n9_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 9 285 44 83 1 27 treeR1_zeroAnc_n9 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n9; dsimp only
  rw [show max 44 (3 * 1) = 44 by rfl, show min 285 (1143 - 7 * 44) = 285 by rfl,
      show min 83 ((1143 - max 9 1) / 7) = 83 by rfl, show min 27 (83 / 3) = 27 by rfl,
      show max 9 (max 1 ((44 - 27 + 1) / 2)) = 9 by rfl]
  rw [treeR1_zeroAnc_c5_ok, treeR1_zeroAnc_n8_ok]; rfl

private def treeR1_zeroAnc_c10 : RungNoAncTree :=
  (.splitT 11 (.splitB 354 (.leaf 1 1 3 45) (.leaf 1 1 3 49)) (.splitB 354 (.leaf 1 1 3 45) (.leaf 1 1 3 49)))

private theorem treeR1_zeroAnc_c10_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 286 423 44 63 1 27 treeR1_zeroAnc_c10 = true := by
  decide +kernel

private def treeR1_zeroAnc_c11 : RungNoAncTree :=
  (.splitT 14 (.splitB 354 (.splitJ 73 (.leaf 1 1 3 47) (.leaf 1 1 3 49)) (.splitJ 73 (.leaf 1 1 4 47) (.leaf 1 1 4 48))) (.splitB 354 (.splitJ 73 (.leaf 1 1 3 47) (.leaf 1 1 3 49)) (.splitJ 73 (.leaf 1 1 4 47) (.leaf 1 1 4 48))))

private theorem treeR1_zeroAnc_c11_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 286 423 64 83 1 27 treeR1_zeroAnc_c11 = true := by
  decide +kernel

private def treeR1_zeroAnc_n12 : RungNoAncTree :=
  .splitJ 63 treeR1_zeroAnc_c10 treeR1_zeroAnc_c11

private theorem treeR1_zeroAnc_n12_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 286 423 44 83 1 27 treeR1_zeroAnc_n12 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n12; dsimp only
  rw [show max 44 (3 * 1) = 44 by rfl, show min 423 (1143 - 7 * 44) = 423 by rfl,
      show min 83 ((1143 - max 286 1) / 7) = 83 by rfl, show min 27 (83 / 3) = 27 by rfl,
      show max 286 (max 1 ((44 - 27 + 1) / 2)) = 286 by rfl]
  rw [treeR1_zeroAnc_c10_ok, treeR1_zeroAnc_c11_ok]; rfl

private def treeR1_zeroAnc_c13 : RungNoAncTree :=
  (.splitT 11 (.splitB 492 (.leaf 1 1 4 49) (.leaf 1 1 4 52)) (.splitB 492 (.leaf 1 1 4 49) (.leaf 1 1 4 52)))

private theorem treeR1_zeroAnc_c13_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 424 561 44 63 1 27 treeR1_zeroAnc_c13 = true := by
  decide +kernel

private def treeR1_zeroAnc_c14 : RungNoAncTree :=
  (.splitT 14 (.splitB 492 (.splitJ 73 (.leaf 1 1 4 51) (.leaf 1 1 4 51)) (.splitJ 73 (.leaf 1 1 4 53) (.leaf 1 1 4 53))) (.splitB 492 (.splitJ 73 (.leaf 1 1 4 51) (.leaf 1 1 4 51)) (.splitJ 73 (.leaf 1 1 4 53) (.leaf 1 1 4 53))))

private theorem treeR1_zeroAnc_c14_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 424 561 64 83 1 27 treeR1_zeroAnc_c14 = true := by
  decide +kernel

private def treeR1_zeroAnc_n15 : RungNoAncTree :=
  .splitJ 63 treeR1_zeroAnc_c13 treeR1_zeroAnc_c14

private theorem treeR1_zeroAnc_n15_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 424 561 44 83 1 27 treeR1_zeroAnc_n15 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n15; dsimp only
  rw [show max 44 (3 * 1) = 44 by rfl, show min 561 (1143 - 7 * 44) = 561 by rfl,
      show min 83 ((1143 - max 424 1) / 7) = 83 by rfl, show min 27 (83 / 3) = 27 by rfl,
      show max 424 (max 1 ((44 - 27 + 1) / 2)) = 424 by rfl]
  rw [treeR1_zeroAnc_c13_ok, treeR1_zeroAnc_c14_ok]; rfl

private def treeR1_zeroAnc_n16 : RungNoAncTree :=
  .splitB 423 treeR1_zeroAnc_n12 treeR1_zeroAnc_n15

private theorem treeR1_zeroAnc_n16_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 286 561 44 83 1 27 treeR1_zeroAnc_n16 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n16; dsimp only
  rw [show max 44 (3 * 1) = 44 by rfl, show min 561 (1143 - 7 * 44) = 561 by rfl,
      show min 83 ((1143 - max 286 1) / 7) = 83 by rfl, show min 27 (83 / 3) = 27 by rfl,
      show max 286 (max 1 ((44 - 27 + 1) / 2)) = 286 by rfl]
  rw [treeR1_zeroAnc_n12_ok, treeR1_zeroAnc_n15_ok]; rfl

private def treeR1_zeroAnc_n17 : RungNoAncTree :=
  .splitB 285 treeR1_zeroAnc_n9 treeR1_zeroAnc_n16

private theorem treeR1_zeroAnc_n17_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 1 561 44 83 1 27 treeR1_zeroAnc_n17 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n17; dsimp only
  rw [show max 44 (3 * 1) = 44 by rfl, show min 561 (1143 - 7 * 44) = 561 by rfl,
      show min 83 ((1143 - max 1 1) / 7) = 83 by rfl, show min 27 (83 / 3) = 27 by rfl,
      show max 1 (max 1 ((44 - 27 + 1) / 2)) = 9 by rfl]
  rw [treeR1_zeroAnc_n9_ok, treeR1_zeroAnc_n16_ok]; rfl

private def treeR1_zeroAnc_n18 : RungNoAncTree :=
  .splitJ 43 treeR1_zeroAnc_n4 treeR1_zeroAnc_n17

private theorem treeR1_zeroAnc_n18_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 1 561 3 83 1 54 treeR1_zeroAnc_n18 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n18; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 561 (1143 - 7 * 3) = 561 by rfl,
      show min 83 ((1143 - max 1 1) / 7) = 83 by rfl, show min 54 (83 / 3) = 27 by rfl,
      show max 1 (max 1 ((3 - 27 + 1) / 2)) = 1 by rfl]
  rw [treeR1_zeroAnc_n4_ok, treeR1_zeroAnc_n17_ok]; rfl

private def treeR1_zeroAnc_c19 : RungNoAncTree :=
  (.splitT 11 (.splitJ 93 (.leaf 1 1 2 46) (.leaf 1 1 2 48)) (.splitJ 93 (.leaf 1 1 2 45) (.leaf 1 1 2 48)))

private theorem treeR1_zeroAnc_c19_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 32 160 84 103 1 21 treeR1_zeroAnc_c19 = true := by
  decide +kernel

private def treeR1_zeroAnc_c20 : RungNoAncTree :=
  (.splitT 11 (.splitJ 93 (.splitB 224 (.leaf 1 1 3 44) (.leaf 1 1 3 47)) (.splitB 224 (.leaf 1 1 3 47) (.leaf 1 1 3 49))) (.splitJ 93 (.splitB 224 (.leaf 1 1 3 44) (.leaf 1 1 3 47)) (.splitB 224 (.leaf 1 1 3 47) (.leaf 1 1 3 49))))

private theorem treeR1_zeroAnc_c20_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 161 288 84 103 1 21 treeR1_zeroAnc_c20 = true := by
  decide +kernel

private def treeR1_zeroAnc_n21 : RungNoAncTree :=
  .splitB 160 treeR1_zeroAnc_c19 treeR1_zeroAnc_c20

private theorem treeR1_zeroAnc_n21_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 32 288 84 103 1 21 treeR1_zeroAnc_n21 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n21; dsimp only
  rw [show max 84 (3 * 1) = 84 by rfl, show min 288 (1143 - 7 * 84) = 288 by rfl,
      show min 103 ((1143 - max 32 1) / 7) = 103 by rfl, show min 21 (103 / 3) = 21 by rfl,
      show max 32 (max 1 ((84 - 21 + 1) / 2)) = 32 by rfl]
  rw [treeR1_zeroAnc_c19_ok, treeR1_zeroAnc_c20_ok]; rfl

private def treeR1_zeroAnc_c22 : RungNoAncTree :=
  (.splitT 11 (.splitJ 113 (.leaf 1 1 3 46) (.leaf 1 1 3 48)) (.splitJ 113 (.leaf 1 1 3 46) (.leaf 1 1 3 48)))

private theorem treeR1_zeroAnc_c22_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 42 165 104 123 1 21 treeR1_zeroAnc_c22 = true := by
  decide +kernel

private def treeR1_zeroAnc_c23 : RungNoAncTree :=
  (.splitB 227 (.leaf 1 1 3 49) (.splitT 6 (.splitJ 108 (.leaf 1 1 3 50) (.leaf 1 1 3 51)) (.splitJ 108 (.leaf 1 1 3 50) (.leaf 1 1 3 51))))

private theorem treeR1_zeroAnc_c23_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 166 288 104 113 1 11 treeR1_zeroAnc_c23 = true := by
  decide +kernel

private def treeR1_zeroAnc_c24 : RungNoAncTree :=
  (.leaf 1 1 3 50)

private theorem treeR1_zeroAnc_c24_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 166 227 114 123 1 11 treeR1_zeroAnc_c24 = true := by
  decide +kernel

private def treeR1_zeroAnc_c25 : RungNoAncTree :=
  (.splitT 6 (.splitJ 118 (.splitB 258 (.leaf 1 1 4 48) (.leaf 1 1 4 49)) (.splitB 258 (.leaf 1 1 4 49) (.leaf 1 1 4 50))) (.splitJ 118 (.splitB 258 (.leaf 1 1 4 48) (.leaf 1 1 4 49)) (.splitB 258 (.leaf 1 1 4 49) (.leaf 1 1 4 50))))

private theorem treeR1_zeroAnc_c25_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 228 288 114 123 1 11 treeR1_zeroAnc_c25 = true := by
  decide +kernel

private def treeR1_zeroAnc_n26 : RungNoAncTree :=
  .splitB 227 treeR1_zeroAnc_c24 treeR1_zeroAnc_c25

private theorem treeR1_zeroAnc_n26_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 166 288 114 123 1 11 treeR1_zeroAnc_n26 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n26; dsimp only
  rw [show max 114 (3 * 1) = 114 by rfl, show min 288 (1143 - 7 * 114) = 288 by rfl,
      show min 123 ((1143 - max 166 1) / 7) = 123 by rfl, show min 11 (123 / 3) = 11 by rfl,
      show max 166 (max 1 ((114 - 11 + 1) / 2)) = 166 by rfl]
  rw [treeR1_zeroAnc_c24_ok, treeR1_zeroAnc_c25_ok]; rfl

private def treeR1_zeroAnc_n27 : RungNoAncTree :=
  .splitJ 113 treeR1_zeroAnc_c23 treeR1_zeroAnc_n26

private theorem treeR1_zeroAnc_n27_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 166 288 104 123 1 11 treeR1_zeroAnc_n27 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n27; dsimp only
  rw [show max 104 (3 * 1) = 104 by rfl, show min 288 (1143 - 7 * 104) = 288 by rfl,
      show min 123 ((1143 - max 166 1) / 7) = 123 by rfl, show min 11 (123 / 3) = 11 by rfl,
      show max 166 (max 1 ((104 - 11 + 1) / 2)) = 166 by rfl]
  rw [treeR1_zeroAnc_c23_ok, treeR1_zeroAnc_n26_ok]; rfl

private def treeR1_zeroAnc_c28 : RungNoAncTree :=
  (.splitB 227 (.leaf 1 1 3 49) (.splitT 16 (.splitJ 108 (.leaf 1 1 3 50) (.leaf 1 1 3 51)) (.splitJ 108 (.leaf 1 1 3 50) (.leaf 1 1 3 51))))

private theorem treeR1_zeroAnc_c28_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 166 288 104 113 12 21 treeR1_zeroAnc_c28 = true := by
  decide +kernel

private def treeR1_zeroAnc_c29 : RungNoAncTree :=
  (.leaf 1 1 3 50)

private theorem treeR1_zeroAnc_c29_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 166 227 114 123 12 21 treeR1_zeroAnc_c29 = true := by
  decide +kernel

private def treeR1_zeroAnc_c30 : RungNoAncTree :=
  (.splitT 16 (.splitJ 118 (.splitB 258 (.leaf 1 1 4 48) (.leaf 1 1 4 49)) (.splitB 258 (.leaf 1 1 4 49) (.leaf 1 1 4 50))) (.splitJ 118 (.splitB 258 (.leaf 1 1 4 48) (.leaf 1 1 4 49)) (.splitB 258 (.leaf 1 1 4 49) (.leaf 1 1 4 50))))

private theorem treeR1_zeroAnc_c30_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 228 288 114 123 12 21 treeR1_zeroAnc_c30 = true := by
  decide +kernel

private def treeR1_zeroAnc_n31 : RungNoAncTree :=
  .splitB 227 treeR1_zeroAnc_c29 treeR1_zeroAnc_c30

private theorem treeR1_zeroAnc_n31_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 166 288 114 123 12 21 treeR1_zeroAnc_n31 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n31; dsimp only
  rw [show max 114 (3 * 12) = 114 by rfl, show min 288 (1143 - 7 * 114) = 288 by rfl,
      show min 123 ((1143 - max 166 1) / 7) = 123 by rfl, show min 21 (123 / 3) = 21 by rfl,
      show max 166 (max 1 ((114 - 21 + 1) / 2)) = 166 by rfl]
  rw [treeR1_zeroAnc_c29_ok, treeR1_zeroAnc_c30_ok]; rfl

private def treeR1_zeroAnc_n32 : RungNoAncTree :=
  .splitJ 113 treeR1_zeroAnc_c28 treeR1_zeroAnc_n31

private theorem treeR1_zeroAnc_n32_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 166 288 104 123 12 21 treeR1_zeroAnc_n32 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n32; dsimp only
  rw [show max 104 (3 * 12) = 104 by rfl, show min 288 (1143 - 7 * 104) = 288 by rfl,
      show min 123 ((1143 - max 166 1) / 7) = 123 by rfl, show min 21 (123 / 3) = 21 by rfl,
      show max 166 (max 1 ((104 - 21 + 1) / 2)) = 166 by rfl]
  rw [treeR1_zeroAnc_c28_ok, treeR1_zeroAnc_n31_ok]; rfl

private def treeR1_zeroAnc_n33 : RungNoAncTree :=
  .splitT 11 treeR1_zeroAnc_n27 treeR1_zeroAnc_n32

private theorem treeR1_zeroAnc_n33_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 166 288 104 123 1 21 treeR1_zeroAnc_n33 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n33; dsimp only
  rw [show max 104 (3 * 1) = 104 by rfl, show min 288 (1143 - 7 * 104) = 288 by rfl,
      show min 123 ((1143 - max 166 1) / 7) = 123 by rfl, show min 21 (123 / 3) = 21 by rfl,
      show max 166 (max 1 ((104 - 21 + 1) / 2)) = 166 by rfl]
  rw [treeR1_zeroAnc_n27_ok, treeR1_zeroAnc_n32_ok]; rfl

private def treeR1_zeroAnc_n34 : RungNoAncTree :=
  .splitB 165 treeR1_zeroAnc_c22 treeR1_zeroAnc_n33

private theorem treeR1_zeroAnc_n34_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 32 288 104 123 1 21 treeR1_zeroAnc_n34 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n34; dsimp only
  rw [show max 104 (3 * 1) = 104 by rfl, show min 288 (1143 - 7 * 104) = 288 by rfl,
      show min 123 ((1143 - max 32 1) / 7) = 123 by rfl, show min 21 (123 / 3) = 21 by rfl,
      show max 32 (max 1 ((104 - 21 + 1) / 2)) = 42 by rfl]
  rw [treeR1_zeroAnc_c22_ok, treeR1_zeroAnc_n33_ok]; rfl

private def treeR1_zeroAnc_n35 : RungNoAncTree :=
  .splitJ 103 treeR1_zeroAnc_n21 treeR1_zeroAnc_n34

private theorem treeR1_zeroAnc_n35_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 22 288 84 123 1 21 treeR1_zeroAnc_n35 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n35; dsimp only
  rw [show max 84 (3 * 1) = 84 by rfl, show min 288 (1143 - 7 * 84) = 288 by rfl,
      show min 123 ((1143 - max 22 1) / 7) = 123 by rfl, show min 21 (123 / 3) = 21 by rfl,
      show max 22 (max 1 ((84 - 21 + 1) / 2)) = 32 by rfl]
  rw [treeR1_zeroAnc_n21_ok, treeR1_zeroAnc_n34_ok]; rfl

private def treeR1_zeroAnc_c36 : RungNoAncTree :=
  (.splitB 156 (.splitJ 93 (.leaf 1 1 2 45) (.leaf 1 1 2 48)) (.splitJ 93 (.splitB 222 (.leaf 1 1 3 44) (.leaf 1 1 3 47)) (.splitB 222 (.leaf 1 1 3 47) (.leaf 1 1 3 49))))

private theorem treeR1_zeroAnc_c36_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 22 288 84 103 22 41 treeR1_zeroAnc_c36 = true := by
  decide +kernel

private def treeR1_zeroAnc_c37 : RungNoAncTree :=
  (.splitT 31 (.splitJ 113 (.leaf 1 1 3 45) (.leaf 1 1 3 48)) (.splitJ 113 (.leaf 1 1 3 45) (.leaf 1 1 3 48)))

private theorem treeR1_zeroAnc_c37_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 32 160 104 123 22 41 treeR1_zeroAnc_c37 = true := by
  decide +kernel

private def treeR1_zeroAnc_c38 : RungNoAncTree :=
  (.splitB 224 (.leaf 1 1 3 49) (.splitT 26 (.splitJ 108 (.leaf 1 1 3 50) (.leaf 1 1 3 51)) (.splitJ 108 (.leaf 1 1 3 50) (.leaf 1 1 3 51))))

private theorem treeR1_zeroAnc_c38_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 161 288 104 113 22 31 treeR1_zeroAnc_c38 = true := by
  decide +kernel

private def treeR1_zeroAnc_c39 : RungNoAncTree :=
  (.leaf 1 1 3 50)

private theorem treeR1_zeroAnc_c39_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 161 224 114 123 22 31 treeR1_zeroAnc_c39 = true := by
  decide +kernel

private def treeR1_zeroAnc_c40 : RungNoAncTree :=
  (.splitT 26 (.splitJ 118 (.splitB 256 (.leaf 1 1 4 48) (.leaf 1 1 4 49)) (.splitB 256 (.leaf 1 1 4 49) (.leaf 1 1 4 50))) (.splitJ 118 (.splitB 256 (.leaf 1 1 4 48) (.leaf 1 1 4 49)) (.splitB 256 (.leaf 1 1 4 49) (.leaf 1 1 4 50))))

private theorem treeR1_zeroAnc_c40_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 225 288 114 123 22 31 treeR1_zeroAnc_c40 = true := by
  decide +kernel

private def treeR1_zeroAnc_n41 : RungNoAncTree :=
  .splitB 224 treeR1_zeroAnc_c39 treeR1_zeroAnc_c40

private theorem treeR1_zeroAnc_n41_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 161 288 114 123 22 31 treeR1_zeroAnc_n41 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n41; dsimp only
  rw [show max 114 (3 * 22) = 114 by rfl, show min 288 (1143 - 7 * 114) = 288 by rfl,
      show min 123 ((1143 - max 161 1) / 7) = 123 by rfl, show min 31 (123 / 3) = 31 by rfl,
      show max 161 (max 1 ((114 - 31 + 1) / 2)) = 161 by rfl]
  rw [treeR1_zeroAnc_c39_ok, treeR1_zeroAnc_c40_ok]; rfl

private def treeR1_zeroAnc_n42 : RungNoAncTree :=
  .splitJ 113 treeR1_zeroAnc_c38 treeR1_zeroAnc_n41

private theorem treeR1_zeroAnc_n42_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 161 288 104 123 22 31 treeR1_zeroAnc_n42 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n42; dsimp only
  rw [show max 104 (3 * 22) = 104 by rfl, show min 288 (1143 - 7 * 104) = 288 by rfl,
      show min 123 ((1143 - max 161 1) / 7) = 123 by rfl, show min 31 (123 / 3) = 31 by rfl,
      show max 161 (max 1 ((104 - 31 + 1) / 2)) = 161 by rfl]
  rw [treeR1_zeroAnc_c38_ok, treeR1_zeroAnc_n41_ok]; rfl

private def treeR1_zeroAnc_c43 : RungNoAncTree :=
  (.splitB 224 (.leaf 1 1 3 49) (.splitJ 108 (.leaf 1 1 3 50) (.leaf 1 1 3 51)))

private theorem treeR1_zeroAnc_c43_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 161 288 104 113 32 41 treeR1_zeroAnc_c43 = true := by
  decide +kernel

private def treeR1_zeroAnc_c44 : RungNoAncTree :=
  (.leaf 1 1 3 50)

private theorem treeR1_zeroAnc_c44_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 161 224 114 123 32 41 treeR1_zeroAnc_c44 = true := by
  decide +kernel

private def treeR1_zeroAnc_c45 : RungNoAncTree :=
  (.splitT 36 (.splitJ 118 (.splitB 256 (.leaf 1 1 4 48) (.leaf 1 1 4 49)) (.splitB 256 (.leaf 1 1 4 49) (.leaf 1 1 4 50))) (.splitJ 118 (.splitB 256 (.leaf 1 1 4 48) (.leaf 1 1 4 49)) (.splitB 256 (.leaf 1 1 4 49) (.leaf 1 1 4 50))))

private theorem treeR1_zeroAnc_c45_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 225 288 114 123 32 41 treeR1_zeroAnc_c45 = true := by
  decide +kernel

private def treeR1_zeroAnc_n46 : RungNoAncTree :=
  .splitB 224 treeR1_zeroAnc_c44 treeR1_zeroAnc_c45

private theorem treeR1_zeroAnc_n46_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 161 288 114 123 32 41 treeR1_zeroAnc_n46 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n46; dsimp only
  rw [show max 114 (3 * 32) = 114 by rfl, show min 288 (1143 - 7 * 114) = 288 by rfl,
      show min 123 ((1143 - max 161 1) / 7) = 123 by rfl, show min 41 (123 / 3) = 41 by rfl,
      show max 161 (max 1 ((114 - 41 + 1) / 2)) = 161 by rfl]
  rw [treeR1_zeroAnc_c44_ok, treeR1_zeroAnc_c45_ok]; rfl

private def treeR1_zeroAnc_n47 : RungNoAncTree :=
  .splitJ 113 treeR1_zeroAnc_c43 treeR1_zeroAnc_n46

private theorem treeR1_zeroAnc_n47_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 161 288 104 123 32 41 treeR1_zeroAnc_n47 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n47; dsimp only
  rw [show max 104 (3 * 32) = 104 by rfl, show min 288 (1143 - 7 * 104) = 288 by rfl,
      show min 123 ((1143 - max 161 1) / 7) = 123 by rfl, show min 41 (123 / 3) = 41 by rfl,
      show max 161 (max 1 ((104 - 41 + 1) / 2)) = 161 by rfl]
  rw [treeR1_zeroAnc_c43_ok, treeR1_zeroAnc_n46_ok]; rfl

private def treeR1_zeroAnc_n48 : RungNoAncTree :=
  .splitT 31 treeR1_zeroAnc_n42 treeR1_zeroAnc_n47

private theorem treeR1_zeroAnc_n48_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 161 288 104 123 22 41 treeR1_zeroAnc_n48 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n48; dsimp only
  rw [show max 104 (3 * 22) = 104 by rfl, show min 288 (1143 - 7 * 104) = 288 by rfl,
      show min 123 ((1143 - max 161 1) / 7) = 123 by rfl, show min 41 (123 / 3) = 41 by rfl,
      show max 161 (max 1 ((104 - 41 + 1) / 2)) = 161 by rfl]
  rw [treeR1_zeroAnc_n42_ok, treeR1_zeroAnc_n47_ok]; rfl

private def treeR1_zeroAnc_n49 : RungNoAncTree :=
  .splitB 160 treeR1_zeroAnc_c37 treeR1_zeroAnc_n48

private theorem treeR1_zeroAnc_n49_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 22 288 104 123 22 41 treeR1_zeroAnc_n49 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n49; dsimp only
  rw [show max 104 (3 * 22) = 104 by rfl, show min 288 (1143 - 7 * 104) = 288 by rfl,
      show min 123 ((1143 - max 22 1) / 7) = 123 by rfl, show min 41 (123 / 3) = 41 by rfl,
      show max 22 (max 1 ((104 - 41 + 1) / 2)) = 32 by rfl]
  rw [treeR1_zeroAnc_c37_ok, treeR1_zeroAnc_n48_ok]; rfl

private def treeR1_zeroAnc_n50 : RungNoAncTree :=
  .splitJ 103 treeR1_zeroAnc_c36 treeR1_zeroAnc_n49

private theorem treeR1_zeroAnc_n50_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 22 288 84 123 22 41 treeR1_zeroAnc_n50 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n50; dsimp only
  rw [show max 84 (3 * 22) = 84 by rfl, show min 288 (1143 - 7 * 84) = 288 by rfl,
      show min 123 ((1143 - max 22 1) / 7) = 123 by rfl, show min 41 (123 / 3) = 41 by rfl,
      show max 22 (max 1 ((84 - 41 + 1) / 2)) = 22 by rfl]
  rw [treeR1_zeroAnc_c36_ok, treeR1_zeroAnc_n49_ok]; rfl

private def treeR1_zeroAnc_n51 : RungNoAncTree :=
  .splitT 21 treeR1_zeroAnc_n35 treeR1_zeroAnc_n50

private theorem treeR1_zeroAnc_n51_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 22 288 84 123 1 41 treeR1_zeroAnc_n51 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n51; dsimp only
  rw [show max 84 (3 * 1) = 84 by rfl, show min 288 (1143 - 7 * 84) = 288 by rfl,
      show min 123 ((1143 - max 22 1) / 7) = 123 by rfl, show min 41 (123 / 3) = 41 by rfl,
      show max 22 (max 1 ((84 - 41 + 1) / 2)) = 22 by rfl]
  rw [treeR1_zeroAnc_n35_ok, treeR1_zeroAnc_n50_ok]; rfl

private def treeR1_zeroAnc_c52 : RungNoAncTree :=
  (.splitB 355 (.leaf 1 1 3 50) (.splitT 5 (.splitB 389 (.leaf 1 1 4 49) (.leaf 1 1 4 51)) (.splitB 389 (.leaf 1 1 4 49) (.leaf 1 1 4 51))))

private theorem treeR1_zeroAnc_c52_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 289 422 84 93 1 10 treeR1_zeroAnc_c52 = true := by
  decide +kernel

private def treeR1_zeroAnc_c53 : RungNoAncTree :=
  (.splitT 5 (.splitB 322 (.leaf 1 1 3 51) (.leaf 1 1 3 52)) (.splitB 322 (.leaf 1 1 3 51) (.leaf 1 1 3 52)))

private theorem treeR1_zeroAnc_c53_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 289 355 94 103 1 10 treeR1_zeroAnc_c53 = true := by
  decide +kernel

private def treeR1_zeroAnc_c54 : RungNoAncTree :=
  (.splitT 5 (.splitB 389 (.splitJ 98 (.leaf 1 1 4 50) (.leaf 1 1 4 50)) (.splitJ 98 (.leaf 1 1 4 51) (.leaf 1 1 4 52))) (.splitB 389 (.splitJ 98 (.leaf 1 1 4 50) (.leaf 1 1 4 50)) (.splitJ 98 (.leaf 1 1 4 51) (.leaf 1 1 4 52))))

private theorem treeR1_zeroAnc_c54_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 356 422 94 103 1 10 treeR1_zeroAnc_c54 = true := by
  decide +kernel

private def treeR1_zeroAnc_n55 : RungNoAncTree :=
  .splitB 355 treeR1_zeroAnc_c53 treeR1_zeroAnc_c54

private theorem treeR1_zeroAnc_n55_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 289 422 94 103 1 10 treeR1_zeroAnc_n55 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n55; dsimp only
  rw [show max 94 (3 * 1) = 94 by rfl, show min 422 (1143 - 7 * 94) = 422 by rfl,
      show min 103 ((1143 - max 289 1) / 7) = 103 by rfl, show min 10 (103 / 3) = 10 by rfl,
      show max 289 (max 1 ((94 - 10 + 1) / 2)) = 289 by rfl]
  rw [treeR1_zeroAnc_c53_ok, treeR1_zeroAnc_c54_ok]; rfl

private def treeR1_zeroAnc_n56 : RungNoAncTree :=
  .splitJ 93 treeR1_zeroAnc_c52 treeR1_zeroAnc_n55

private theorem treeR1_zeroAnc_n56_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 289 422 84 103 1 10 treeR1_zeroAnc_n56 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n56; dsimp only
  rw [show max 84 (3 * 1) = 84 by rfl, show min 422 (1143 - 7 * 84) = 422 by rfl,
      show min 103 ((1143 - max 289 1) / 7) = 103 by rfl, show min 10 (103 / 3) = 10 by rfl,
      show max 289 (max 1 ((84 - 10 + 1) / 2)) = 289 by rfl]
  rw [treeR1_zeroAnc_c52_ok, treeR1_zeroAnc_n55_ok]; rfl

private def treeR1_zeroAnc_c57 : RungNoAncTree :=
  (.splitB 355 (.leaf 1 1 3 50) (.splitT 15 (.splitB 389 (.leaf 1 1 4 49) (.leaf 1 1 4 51)) (.splitB 389 (.leaf 1 1 4 49) (.leaf 1 1 4 51))))

private theorem treeR1_zeroAnc_c57_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 289 422 84 93 11 20 treeR1_zeroAnc_c57 = true := by
  decide +kernel

private def treeR1_zeroAnc_c58 : RungNoAncTree :=
  (.splitT 15 (.splitB 322 (.leaf 1 1 3 51) (.leaf 1 1 3 52)) (.splitB 322 (.leaf 1 1 3 51) (.leaf 1 1 3 52)))

private theorem treeR1_zeroAnc_c58_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 289 355 94 103 11 20 treeR1_zeroAnc_c58 = true := by
  decide +kernel

private def treeR1_zeroAnc_c59 : RungNoAncTree :=
  (.splitT 15 (.splitB 389 (.splitJ 98 (.leaf 1 1 4 50) (.leaf 1 1 4 50)) (.splitJ 98 (.leaf 1 1 4 51) (.leaf 1 1 4 52))) (.splitB 389 (.splitJ 98 (.leaf 1 1 4 50) (.leaf 1 1 4 50)) (.splitJ 98 (.leaf 1 1 4 51) (.leaf 1 1 4 52))))

private theorem treeR1_zeroAnc_c59_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 356 422 94 103 11 20 treeR1_zeroAnc_c59 = true := by
  decide +kernel

private def treeR1_zeroAnc_n60 : RungNoAncTree :=
  .splitB 355 treeR1_zeroAnc_c58 treeR1_zeroAnc_c59

private theorem treeR1_zeroAnc_n60_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 289 422 94 103 11 20 treeR1_zeroAnc_n60 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n60; dsimp only
  rw [show max 94 (3 * 11) = 94 by rfl, show min 422 (1143 - 7 * 94) = 422 by rfl,
      show min 103 ((1143 - max 289 1) / 7) = 103 by rfl, show min 20 (103 / 3) = 20 by rfl,
      show max 289 (max 1 ((94 - 20 + 1) / 2)) = 289 by rfl]
  rw [treeR1_zeroAnc_c58_ok, treeR1_zeroAnc_c59_ok]; rfl

private def treeR1_zeroAnc_n61 : RungNoAncTree :=
  .splitJ 93 treeR1_zeroAnc_c57 treeR1_zeroAnc_n60

private theorem treeR1_zeroAnc_n61_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 289 422 84 103 11 20 treeR1_zeroAnc_n61 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n61; dsimp only
  rw [show max 84 (3 * 11) = 84 by rfl, show min 422 (1143 - 7 * 84) = 422 by rfl,
      show min 103 ((1143 - max 289 1) / 7) = 103 by rfl, show min 20 (103 / 3) = 20 by rfl,
      show max 289 (max 1 ((84 - 20 + 1) / 2)) = 289 by rfl]
  rw [treeR1_zeroAnc_c57_ok, treeR1_zeroAnc_n60_ok]; rfl

private def treeR1_zeroAnc_n62 : RungNoAncTree :=
  .splitT 10 treeR1_zeroAnc_n56 treeR1_zeroAnc_n61

private theorem treeR1_zeroAnc_n62_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 289 422 84 103 1 20 treeR1_zeroAnc_n62 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n62; dsimp only
  rw [show max 84 (3 * 1) = 84 by rfl, show min 422 (1143 - 7 * 84) = 422 by rfl,
      show min 103 ((1143 - max 289 1) / 7) = 103 by rfl, show min 20 (103 / 3) = 20 by rfl,
      show max 289 (max 1 ((84 - 20 + 1) / 2)) = 289 by rfl]
  rw [treeR1_zeroAnc_n56_ok, treeR1_zeroAnc_n61_ok]; rfl

private def treeR1_zeroAnc_c63 : RungNoAncTree :=
  (.splitT 5 (.splitB 456 (.leaf 1 1 4 52) (.leaf 1 1 4 53)) (.splitB 456 (.leaf 1 1 4 52) (.leaf 1 1 4 53)))

private theorem treeR1_zeroAnc_c63_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 423 489 84 93 1 10 treeR1_zeroAnc_c63 = true := by
  decide +kernel

private def treeR1_zeroAnc_c64 : RungNoAncTree :=
  (.splitT 5 (.splitB 454 (.splitJ 98 (.leaf 1 1 4 52) (.leaf 1 1 4 52)) (.leaf 1 1 4 53)) (.splitB 454 (.splitJ 98 (.leaf 1 1 4 52) (.leaf 1 1 4 52)) (.leaf 1 1 4 53)))

private theorem treeR1_zeroAnc_c64_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 423 489 94 102 1 10 treeR1_zeroAnc_c64 = true := by
  decide +kernel

private def treeR1_zeroAnc_n65 : RungNoAncTree :=
  .splitJ 93 treeR1_zeroAnc_c63 treeR1_zeroAnc_c64

private theorem treeR1_zeroAnc_n65_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 423 489 84 102 1 10 treeR1_zeroAnc_n65 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n65; dsimp only
  rw [show max 84 (3 * 1) = 84 by rfl, show min 489 (1143 - 7 * 84) = 489 by rfl,
      show min 102 ((1143 - max 423 1) / 7) = 102 by rfl, show min 10 (102 / 3) = 10 by rfl,
      show max 423 (max 1 ((84 - 10 + 1) / 2)) = 423 by rfl]
  rw [treeR1_zeroAnc_c63_ok, treeR1_zeroAnc_c64_ok]; rfl

private def treeR1_zeroAnc_c66 : RungNoAncTree :=
  (.splitT 5 (.splitB 522 (.splitJ 88 (.leaf 1 1 4 53) (.leaf 1 1 4 54)) (.leaf 1 1 4 54)) (.splitB 522 (.splitJ 88 (.leaf 1 1 4 53) (.leaf 1 1 4 54)) (.leaf 1 1 4 54)))

private theorem treeR1_zeroAnc_c66_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 490 555 84 102 1 10 treeR1_zeroAnc_c66 = true := by
  decide +kernel

private def treeR1_zeroAnc_n67 : RungNoAncTree :=
  .splitB 489 treeR1_zeroAnc_n65 treeR1_zeroAnc_c66

private theorem treeR1_zeroAnc_n67_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 423 555 84 102 1 10 treeR1_zeroAnc_n67 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n67; dsimp only
  rw [show max 84 (3 * 1) = 84 by rfl, show min 555 (1143 - 7 * 84) = 555 by rfl,
      show min 102 ((1143 - max 423 1) / 7) = 102 by rfl, show min 10 (102 / 3) = 10 by rfl,
      show max 423 (max 1 ((84 - 10 + 1) / 2)) = 423 by rfl]
  rw [treeR1_zeroAnc_n65_ok, treeR1_zeroAnc_c66_ok]; rfl

private def treeR1_zeroAnc_c68 : RungNoAncTree :=
  (.splitT 15 (.splitB 456 (.leaf 1 1 4 52) (.leaf 1 1 4 53)) (.splitB 456 (.leaf 1 1 4 52) (.leaf 1 1 4 53)))

private theorem treeR1_zeroAnc_c68_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 423 489 84 93 11 20 treeR1_zeroAnc_c68 = true := by
  decide +kernel

private def treeR1_zeroAnc_c69 : RungNoAncTree :=
  (.splitT 15 (.splitB 454 (.splitJ 98 (.leaf 1 1 4 52) (.leaf 1 1 4 52)) (.leaf 1 1 4 53)) (.splitB 454 (.splitJ 98 (.leaf 1 1 4 52) (.leaf 1 1 4 52)) (.leaf 1 1 4 53)))

private theorem treeR1_zeroAnc_c69_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 423 489 94 102 11 20 treeR1_zeroAnc_c69 = true := by
  decide +kernel

private def treeR1_zeroAnc_n70 : RungNoAncTree :=
  .splitJ 93 treeR1_zeroAnc_c68 treeR1_zeroAnc_c69

private theorem treeR1_zeroAnc_n70_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 423 489 84 102 11 20 treeR1_zeroAnc_n70 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n70; dsimp only
  rw [show max 84 (3 * 11) = 84 by rfl, show min 489 (1143 - 7 * 84) = 489 by rfl,
      show min 102 ((1143 - max 423 1) / 7) = 102 by rfl, show min 20 (102 / 3) = 20 by rfl,
      show max 423 (max 1 ((84 - 20 + 1) / 2)) = 423 by rfl]
  rw [treeR1_zeroAnc_c68_ok, treeR1_zeroAnc_c69_ok]; rfl

private def treeR1_zeroAnc_c71 : RungNoAncTree :=
  (.splitT 15 (.splitB 522 (.splitJ 88 (.leaf 1 1 4 53) (.leaf 1 1 4 54)) (.leaf 1 1 4 54)) (.splitB 522 (.splitJ 88 (.leaf 1 1 4 53) (.leaf 1 1 4 54)) (.leaf 1 1 4 54)))

private theorem treeR1_zeroAnc_c71_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 490 555 84 102 11 20 treeR1_zeroAnc_c71 = true := by
  decide +kernel

private def treeR1_zeroAnc_n72 : RungNoAncTree :=
  .splitB 489 treeR1_zeroAnc_n70 treeR1_zeroAnc_c71

private theorem treeR1_zeroAnc_n72_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 423 555 84 102 11 20 treeR1_zeroAnc_n72 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n72; dsimp only
  rw [show max 84 (3 * 11) = 84 by rfl, show min 555 (1143 - 7 * 84) = 555 by rfl,
      show min 102 ((1143 - max 423 1) / 7) = 102 by rfl, show min 20 (102 / 3) = 20 by rfl,
      show max 423 (max 1 ((84 - 20 + 1) / 2)) = 423 by rfl]
  rw [treeR1_zeroAnc_n70_ok, treeR1_zeroAnc_c71_ok]; rfl

private def treeR1_zeroAnc_n73 : RungNoAncTree :=
  .splitT 10 treeR1_zeroAnc_n67 treeR1_zeroAnc_n72

private theorem treeR1_zeroAnc_n73_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 423 555 84 103 1 20 treeR1_zeroAnc_n73 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n73; dsimp only
  rw [show max 84 (3 * 1) = 84 by rfl, show min 555 (1143 - 7 * 84) = 555 by rfl,
      show min 103 ((1143 - max 423 1) / 7) = 102 by rfl, show min 20 (102 / 3) = 20 by rfl,
      show max 423 (max 1 ((84 - 20 + 1) / 2)) = 423 by rfl]
  rw [treeR1_zeroAnc_n67_ok, treeR1_zeroAnc_n72_ok]; rfl

private def treeR1_zeroAnc_n74 : RungNoAncTree :=
  .splitB 422 treeR1_zeroAnc_n62 treeR1_zeroAnc_n73

private theorem treeR1_zeroAnc_n74_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 289 555 84 103 1 20 treeR1_zeroAnc_n74 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n74; dsimp only
  rw [show max 84 (3 * 1) = 84 by rfl, show min 555 (1143 - 7 * 84) = 555 by rfl,
      show min 103 ((1143 - max 289 1) / 7) = 103 by rfl, show min 20 (103 / 3) = 20 by rfl,
      show max 289 (max 1 ((84 - 20 + 1) / 2)) = 289 by rfl]
  rw [treeR1_zeroAnc_n62_ok, treeR1_zeroAnc_n73_ok]; rfl

private def treeR1_zeroAnc_c75 : RungNoAncTree :=
  (.splitT 5 (.splitJ 108 (.splitB 320 (.leaf 1 1 4 48) (.leaf 1 1 4 50)) (.splitB 320 (.leaf 1 1 4 49) (.leaf 1 1 3 53))) (.splitJ 108 (.splitB 320 (.leaf 1 1 4 48) (.leaf 1 1 4 50)) (.splitB 320 (.leaf 1 1 4 49) (.leaf 1 1 3 53))))

private theorem treeR1_zeroAnc_c75_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 289 352 104 113 1 10 treeR1_zeroAnc_c75 = true := by
  decide +kernel

private def treeR1_zeroAnc_c76 : RungNoAncTree :=
  (.splitJ 108 (.leaf 1 1 4 51) (.splitT 3 (.splitB 366 (.leaf 1 1 4 51) (.leaf 1 1 4 52)) (.splitB 366 (.leaf 1 1 4 51) (.leaf 1 1 4 52))))

private theorem treeR1_zeroAnc_c76_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 353 384 104 112 1 5 treeR1_zeroAnc_c76 = true := by
  decide +kernel

private def treeR1_zeroAnc_c77 : RungNoAncTree :=
  (.splitT 3 (.splitB 400 (.leaf 1 1 4 52) (.leaf 1 1 4 52)) (.splitB 400 (.leaf 1 1 4 52) (.leaf 1 1 4 52)))

private theorem treeR1_zeroAnc_c77_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 385 415 104 112 1 5 treeR1_zeroAnc_c77 = true := by
  decide +kernel

private def treeR1_zeroAnc_n78 : RungNoAncTree :=
  .splitB 384 treeR1_zeroAnc_c76 treeR1_zeroAnc_c77

private theorem treeR1_zeroAnc_n78_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 353 415 104 112 1 5 treeR1_zeroAnc_n78 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n78; dsimp only
  rw [show max 104 (3 * 1) = 104 by rfl, show min 415 (1143 - 7 * 104) = 415 by rfl,
      show min 112 ((1143 - max 353 1) / 7) = 112 by rfl, show min 5 (112 / 3) = 5 by rfl,
      show max 353 (max 1 ((104 - 5 + 1) / 2)) = 353 by rfl]
  rw [treeR1_zeroAnc_c76_ok, treeR1_zeroAnc_c77_ok]; rfl

private def treeR1_zeroAnc_c79 : RungNoAncTree :=
  (.splitJ 108 (.leaf 1 1 4 51) (.splitT 8 (.splitB 366 (.leaf 1 1 4 51) (.leaf 1 1 4 52)) (.splitB 366 (.leaf 1 1 4 51) (.leaf 1 1 4 52))))

private theorem treeR1_zeroAnc_c79_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 353 384 104 112 6 10 treeR1_zeroAnc_c79 = true := by
  decide +kernel

private def treeR1_zeroAnc_c80 : RungNoAncTree :=
  (.splitT 8 (.splitB 400 (.leaf 1 1 4 52) (.leaf 1 1 4 52)) (.splitB 400 (.leaf 1 1 4 52) (.leaf 1 1 4 52)))

private theorem treeR1_zeroAnc_c80_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 385 415 104 112 6 10 treeR1_zeroAnc_c80 = true := by
  decide +kernel

private def treeR1_zeroAnc_n81 : RungNoAncTree :=
  .splitB 384 treeR1_zeroAnc_c79 treeR1_zeroAnc_c80

private theorem treeR1_zeroAnc_n81_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 353 415 104 112 6 10 treeR1_zeroAnc_n81 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n81; dsimp only
  rw [show max 104 (3 * 6) = 104 by rfl, show min 415 (1143 - 7 * 104) = 415 by rfl,
      show min 112 ((1143 - max 353 1) / 7) = 112 by rfl, show min 10 (112 / 3) = 10 by rfl,
      show max 353 (max 1 ((104 - 10 + 1) / 2)) = 353 by rfl]
  rw [treeR1_zeroAnc_c79_ok, treeR1_zeroAnc_c80_ok]; rfl

private def treeR1_zeroAnc_n82 : RungNoAncTree :=
  .splitT 5 treeR1_zeroAnc_n78 treeR1_zeroAnc_n81

private theorem treeR1_zeroAnc_n82_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 353 415 104 113 1 10 treeR1_zeroAnc_n82 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n82; dsimp only
  rw [show max 104 (3 * 1) = 104 by rfl, show min 415 (1143 - 7 * 104) = 415 by rfl,
      show min 113 ((1143 - max 353 1) / 7) = 112 by rfl, show min 10 (112 / 3) = 10 by rfl,
      show max 353 (max 1 ((104 - 10 + 1) / 2)) = 353 by rfl]
  rw [treeR1_zeroAnc_n78_ok, treeR1_zeroAnc_n81_ok]; rfl

private def treeR1_zeroAnc_n83 : RungNoAncTree :=
  .splitB 352 treeR1_zeroAnc_c75 treeR1_zeroAnc_n82

private theorem treeR1_zeroAnc_n83_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 289 415 104 113 1 10 treeR1_zeroAnc_n83 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n83; dsimp only
  rw [show max 104 (3 * 1) = 104 by rfl, show min 415 (1143 - 7 * 104) = 415 by rfl,
      show min 113 ((1143 - max 289 1) / 7) = 113 by rfl, show min 10 (113 / 3) = 10 by rfl,
      show max 289 (max 1 ((104 - 10 + 1) / 2)) = 289 by rfl]
  rw [treeR1_zeroAnc_c75_ok, treeR1_zeroAnc_n82_ok]; rfl

private def treeR1_zeroAnc_c84 : RungNoAncTree :=
  (.splitT 5 (.splitJ 118 (.splitB 317 (.leaf 1 1 4 50) (.leaf 1 1 4 51)) (.leaf 1 1 4 51)) (.splitJ 118 (.splitB 317 (.leaf 1 1 4 50) (.leaf 1 1 4 51)) (.leaf 1 1 4 51)))

private theorem treeR1_zeroAnc_c84_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 289 415 114 122 1 10 treeR1_zeroAnc_c84 = true := by
  decide +kernel

private def treeR1_zeroAnc_n85 : RungNoAncTree :=
  .splitJ 113 treeR1_zeroAnc_n83 treeR1_zeroAnc_c84

private theorem treeR1_zeroAnc_n85_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 289 415 104 122 1 10 treeR1_zeroAnc_n85 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n85; dsimp only
  rw [show max 104 (3 * 1) = 104 by rfl, show min 415 (1143 - 7 * 104) = 415 by rfl,
      show min 122 ((1143 - max 289 1) / 7) = 122 by rfl, show min 10 (122 / 3) = 10 by rfl,
      show max 289 (max 1 ((104 - 10 + 1) / 2)) = 289 by rfl]
  rw [treeR1_zeroAnc_n83_ok, treeR1_zeroAnc_c84_ok]; rfl

private def treeR1_zeroAnc_c86 : RungNoAncTree :=
  (.splitT 15 (.splitJ 108 (.splitB 320 (.leaf 1 1 4 48) (.leaf 1 1 4 50)) (.splitB 320 (.leaf 1 1 4 49) (.leaf 1 1 3 53))) (.splitJ 108 (.splitB 320 (.leaf 1 1 4 48) (.leaf 1 1 4 50)) (.splitB 320 (.leaf 1 1 4 49) (.leaf 1 1 3 53))))

private theorem treeR1_zeroAnc_c86_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 289 352 104 113 11 20 treeR1_zeroAnc_c86 = true := by
  decide +kernel

private def treeR1_zeroAnc_c87 : RungNoAncTree :=
  (.splitJ 108 (.leaf 1 1 4 51) (.splitT 13 (.splitB 366 (.leaf 1 1 4 51) (.leaf 1 1 4 52)) (.splitB 366 (.leaf 1 1 4 51) (.leaf 1 1 4 52))))

private theorem treeR1_zeroAnc_c87_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 353 384 104 112 11 15 treeR1_zeroAnc_c87 = true := by
  decide +kernel

private def treeR1_zeroAnc_c88 : RungNoAncTree :=
  (.splitT 13 (.splitB 400 (.leaf 1 1 4 52) (.leaf 1 1 4 52)) (.splitB 400 (.leaf 1 1 4 52) (.leaf 1 1 4 52)))

private theorem treeR1_zeroAnc_c88_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 385 415 104 112 11 15 treeR1_zeroAnc_c88 = true := by
  decide +kernel

private def treeR1_zeroAnc_n89 : RungNoAncTree :=
  .splitB 384 treeR1_zeroAnc_c87 treeR1_zeroAnc_c88

private theorem treeR1_zeroAnc_n89_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 353 415 104 112 11 15 treeR1_zeroAnc_n89 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n89; dsimp only
  rw [show max 104 (3 * 11) = 104 by rfl, show min 415 (1143 - 7 * 104) = 415 by rfl,
      show min 112 ((1143 - max 353 1) / 7) = 112 by rfl, show min 15 (112 / 3) = 15 by rfl,
      show max 353 (max 1 ((104 - 15 + 1) / 2)) = 353 by rfl]
  rw [treeR1_zeroAnc_c87_ok, treeR1_zeroAnc_c88_ok]; rfl

private def treeR1_zeroAnc_c90 : RungNoAncTree :=
  (.splitJ 108 (.leaf 1 1 4 51) (.splitT 18 (.splitB 366 (.leaf 1 1 4 51) (.leaf 1 1 4 52)) (.splitB 366 (.leaf 1 1 4 51) (.leaf 1 1 4 52))))

private theorem treeR1_zeroAnc_c90_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 353 384 104 112 16 20 treeR1_zeroAnc_c90 = true := by
  decide +kernel

private def treeR1_zeroAnc_c91 : RungNoAncTree :=
  (.splitT 18 (.splitB 400 (.leaf 1 1 4 52) (.leaf 1 1 4 52)) (.splitB 400 (.leaf 1 1 4 52) (.leaf 1 1 4 52)))

private theorem treeR1_zeroAnc_c91_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 385 415 104 112 16 20 treeR1_zeroAnc_c91 = true := by
  decide +kernel

private def treeR1_zeroAnc_n92 : RungNoAncTree :=
  .splitB 384 treeR1_zeroAnc_c90 treeR1_zeroAnc_c91

private theorem treeR1_zeroAnc_n92_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 353 415 104 112 16 20 treeR1_zeroAnc_n92 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n92; dsimp only
  rw [show max 104 (3 * 16) = 104 by rfl, show min 415 (1143 - 7 * 104) = 415 by rfl,
      show min 112 ((1143 - max 353 1) / 7) = 112 by rfl, show min 20 (112 / 3) = 20 by rfl,
      show max 353 (max 1 ((104 - 20 + 1) / 2)) = 353 by rfl]
  rw [treeR1_zeroAnc_c90_ok, treeR1_zeroAnc_c91_ok]; rfl

private def treeR1_zeroAnc_n93 : RungNoAncTree :=
  .splitT 15 treeR1_zeroAnc_n89 treeR1_zeroAnc_n92

private theorem treeR1_zeroAnc_n93_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 353 415 104 113 11 20 treeR1_zeroAnc_n93 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n93; dsimp only
  rw [show max 104 (3 * 11) = 104 by rfl, show min 415 (1143 - 7 * 104) = 415 by rfl,
      show min 113 ((1143 - max 353 1) / 7) = 112 by rfl, show min 20 (112 / 3) = 20 by rfl,
      show max 353 (max 1 ((104 - 20 + 1) / 2)) = 353 by rfl]
  rw [treeR1_zeroAnc_n89_ok, treeR1_zeroAnc_n92_ok]; rfl

private def treeR1_zeroAnc_n94 : RungNoAncTree :=
  .splitB 352 treeR1_zeroAnc_c86 treeR1_zeroAnc_n93

private theorem treeR1_zeroAnc_n94_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 289 415 104 113 11 20 treeR1_zeroAnc_n94 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n94; dsimp only
  rw [show max 104 (3 * 11) = 104 by rfl, show min 415 (1143 - 7 * 104) = 415 by rfl,
      show min 113 ((1143 - max 289 1) / 7) = 113 by rfl, show min 20 (113 / 3) = 20 by rfl,
      show max 289 (max 1 ((104 - 20 + 1) / 2)) = 289 by rfl]
  rw [treeR1_zeroAnc_c86_ok, treeR1_zeroAnc_n93_ok]; rfl

private def treeR1_zeroAnc_c95 : RungNoAncTree :=
  (.splitT 15 (.splitJ 118 (.splitB 317 (.leaf 1 1 4 50) (.leaf 1 1 4 51)) (.leaf 1 1 4 51)) (.splitJ 118 (.splitB 317 (.leaf 1 1 4 50) (.leaf 1 1 4 51)) (.leaf 1 1 4 51)))

private theorem treeR1_zeroAnc_c95_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 289 415 114 122 11 20 treeR1_zeroAnc_c95 = true := by
  decide +kernel

private def treeR1_zeroAnc_n96 : RungNoAncTree :=
  .splitJ 113 treeR1_zeroAnc_n94 treeR1_zeroAnc_c95

private theorem treeR1_zeroAnc_n96_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 289 415 104 122 11 20 treeR1_zeroAnc_n96 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n96; dsimp only
  rw [show max 104 (3 * 11) = 104 by rfl, show min 415 (1143 - 7 * 104) = 415 by rfl,
      show min 122 ((1143 - max 289 1) / 7) = 122 by rfl, show min 20 (122 / 3) = 20 by rfl,
      show max 289 (max 1 ((104 - 20 + 1) / 2)) = 289 by rfl]
  rw [treeR1_zeroAnc_n94_ok, treeR1_zeroAnc_c95_ok]; rfl

private def treeR1_zeroAnc_n97 : RungNoAncTree :=
  .splitT 10 treeR1_zeroAnc_n85 treeR1_zeroAnc_n96

private theorem treeR1_zeroAnc_n97_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 289 555 104 122 1 20 treeR1_zeroAnc_n97 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n97; dsimp only
  rw [show max 104 (3 * 1) = 104 by rfl, show min 555 (1143 - 7 * 104) = 415 by rfl,
      show min 122 ((1143 - max 289 1) / 7) = 122 by rfl, show min 20 (122 / 3) = 20 by rfl,
      show max 289 (max 1 ((104 - 20 + 1) / 2)) = 289 by rfl]
  rw [treeR1_zeroAnc_n85_ok, treeR1_zeroAnc_n96_ok]; rfl

private def treeR1_zeroAnc_n98 : RungNoAncTree :=
  .splitJ 103 treeR1_zeroAnc_n74 treeR1_zeroAnc_n97

private theorem treeR1_zeroAnc_n98_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 289 555 84 122 1 20 treeR1_zeroAnc_n98 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n98; dsimp only
  rw [show max 84 (3 * 1) = 84 by rfl, show min 555 (1143 - 7 * 84) = 555 by rfl,
      show min 122 ((1143 - max 289 1) / 7) = 122 by rfl, show min 20 (122 / 3) = 20 by rfl,
      show max 289 (max 1 ((84 - 20 + 1) / 2)) = 289 by rfl]
  rw [treeR1_zeroAnc_n74_ok, treeR1_zeroAnc_n97_ok]; rfl

private def treeR1_zeroAnc_c99 : RungNoAncTree :=
  (.splitB 355 (.leaf 1 1 3 50) (.splitT 26 (.splitB 389 (.leaf 1 1 4 49) (.leaf 1 1 4 51)) (.splitB 389 (.leaf 1 1 4 49) (.leaf 1 1 4 51))))

private theorem treeR1_zeroAnc_c99_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 289 422 84 93 21 34 treeR1_zeroAnc_c99 = true := by
  decide +kernel

private def treeR1_zeroAnc_c100 : RungNoAncTree :=
  (.splitT 27 (.splitB 322 (.leaf 1 1 3 51) (.leaf 1 1 3 52)) (.splitB 322 (.leaf 1 1 3 51) (.leaf 1 1 3 52)))

private theorem treeR1_zeroAnc_c100_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 289 355 94 103 21 34 treeR1_zeroAnc_c100 = true := by
  decide +kernel

private def treeR1_zeroAnc_c101 : RungNoAncTree :=
  (.splitT 27 (.splitB 389 (.splitJ 98 (.leaf 1 1 4 50) (.leaf 1 1 4 50)) (.splitJ 98 (.leaf 1 1 4 51) (.leaf 1 1 4 52))) (.splitB 389 (.splitJ 98 (.leaf 1 1 4 50) (.leaf 1 1 4 51)) (.splitJ 98 (.leaf 1 1 4 51) (.leaf 1 1 4 52))))

private theorem treeR1_zeroAnc_c101_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 356 422 94 103 21 34 treeR1_zeroAnc_c101 = true := by
  decide +kernel

private def treeR1_zeroAnc_n102 : RungNoAncTree :=
  .splitB 355 treeR1_zeroAnc_c100 treeR1_zeroAnc_c101

private theorem treeR1_zeroAnc_n102_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 289 422 94 103 21 34 treeR1_zeroAnc_n102 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n102; dsimp only
  rw [show max 94 (3 * 21) = 94 by rfl, show min 422 (1143 - 7 * 94) = 422 by rfl,
      show min 103 ((1143 - max 289 1) / 7) = 103 by rfl, show min 34 (103 / 3) = 34 by rfl,
      show max 289 (max 1 ((94 - 34 + 1) / 2)) = 289 by rfl]
  rw [treeR1_zeroAnc_c100_ok, treeR1_zeroAnc_c101_ok]; rfl

private def treeR1_zeroAnc_n103 : RungNoAncTree :=
  .splitJ 93 treeR1_zeroAnc_c99 treeR1_zeroAnc_n102

private theorem treeR1_zeroAnc_n103_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 289 422 84 103 21 34 treeR1_zeroAnc_n103 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n103; dsimp only
  rw [show max 84 (3 * 21) = 84 by rfl, show min 422 (1143 - 7 * 84) = 422 by rfl,
      show min 103 ((1143 - max 289 1) / 7) = 103 by rfl, show min 34 (103 / 3) = 34 by rfl,
      show max 289 (max 1 ((84 - 34 + 1) / 2)) = 289 by rfl]
  rw [treeR1_zeroAnc_c99_ok, treeR1_zeroAnc_n102_ok]; rfl

private def treeR1_zeroAnc_c104 : RungNoAncTree :=
  (.splitJ 93 (.splitB 456 (.leaf 1 1 4 52) (.leaf 1 1 4 53)) (.splitB 454 (.splitT 24 (.splitJ 98 (.leaf 1 1 4 52) (.leaf 1 1 4 52)) (.splitJ 98 (.leaf 1 1 4 52) (.leaf 1 1 4 52))) (.leaf 1 1 4 53)))

private theorem treeR1_zeroAnc_c104_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 423 489 84 102 21 27 treeR1_zeroAnc_c104 = true := by
  decide +kernel

private def treeR1_zeroAnc_c105 : RungNoAncTree :=
  (.splitJ 93 (.splitB 456 (.leaf 1 1 4 52) (.leaf 1 1 4 53)) (.splitB 454 (.splitT 31 (.splitJ 98 (.leaf 1 1 4 52) (.leaf 1 1 4 52)) (.splitJ 99 (.leaf 1 1 4 52) (.leaf 1 1 4 53))) (.leaf 1 1 4 53)))

private theorem treeR1_zeroAnc_c105_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 423 489 84 102 28 34 treeR1_zeroAnc_c105 = true := by
  decide +kernel

private def treeR1_zeroAnc_n106 : RungNoAncTree :=
  .splitT 27 treeR1_zeroAnc_c104 treeR1_zeroAnc_c105

private theorem treeR1_zeroAnc_n106_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 423 489 84 102 21 34 treeR1_zeroAnc_n106 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n106; dsimp only
  rw [show max 84 (3 * 21) = 84 by rfl, show min 489 (1143 - 7 * 84) = 489 by rfl,
      show min 102 ((1143 - max 423 1) / 7) = 102 by rfl, show min 34 (102 / 3) = 34 by rfl,
      show max 423 (max 1 ((84 - 34 + 1) / 2)) = 423 by rfl]
  rw [treeR1_zeroAnc_c104_ok, treeR1_zeroAnc_c105_ok]; rfl

private def treeR1_zeroAnc_c107 : RungNoAncTree :=
  (.splitT 26 (.splitB 522 (.leaf 1 1 4 54) (.leaf 1 1 4 54)) (.splitB 522 (.leaf 1 1 4 54) (.leaf 1 1 4 54)))

private theorem treeR1_zeroAnc_c107_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 490 555 84 102 21 34 treeR1_zeroAnc_c107 = true := by
  decide +kernel

private def treeR1_zeroAnc_n108 : RungNoAncTree :=
  .splitB 489 treeR1_zeroAnc_n106 treeR1_zeroAnc_c107

private theorem treeR1_zeroAnc_n108_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 423 555 84 103 21 34 treeR1_zeroAnc_n108 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n108; dsimp only
  rw [show max 84 (3 * 21) = 84 by rfl, show min 555 (1143 - 7 * 84) = 555 by rfl,
      show min 103 ((1143 - max 423 1) / 7) = 102 by rfl, show min 34 (102 / 3) = 34 by rfl,
      show max 423 (max 1 ((84 - 34 + 1) / 2)) = 423 by rfl]
  rw [treeR1_zeroAnc_n106_ok, treeR1_zeroAnc_c107_ok]; rfl

private def treeR1_zeroAnc_n109 : RungNoAncTree :=
  .splitB 422 treeR1_zeroAnc_n103 treeR1_zeroAnc_n108

private theorem treeR1_zeroAnc_n109_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 289 555 84 103 21 40 treeR1_zeroAnc_n109 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n109; dsimp only
  rw [show max 84 (3 * 21) = 84 by rfl, show min 555 (1143 - 7 * 84) = 555 by rfl,
      show min 103 ((1143 - max 289 1) / 7) = 103 by rfl, show min 40 (103 / 3) = 34 by rfl,
      show max 289 (max 1 ((84 - 34 + 1) / 2)) = 289 by rfl]
  rw [treeR1_zeroAnc_n103_ok, treeR1_zeroAnc_n108_ok]; rfl

private def treeR1_zeroAnc_c110 : RungNoAncTree :=
  (.splitT 25 (.splitJ 108 (.splitB 320 (.leaf 1 1 4 48) (.leaf 1 1 4 50)) (.splitB 320 (.leaf 1 1 4 49) (.leaf 1 1 3 53))) (.splitJ 108 (.splitB 320 (.leaf 1 1 4 48) (.leaf 1 1 4 50)) (.splitB 320 (.leaf 1 1 4 49) (.leaf 1 1 3 53))))

private theorem treeR1_zeroAnc_c110_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 289 352 104 113 21 30 treeR1_zeroAnc_c110 = true := by
  decide +kernel

private def treeR1_zeroAnc_c111 : RungNoAncTree :=
  (.splitJ 108 (.leaf 1 1 4 51) (.splitT 23 (.splitB 366 (.leaf 1 1 4 51) (.leaf 1 1 4 52)) (.splitB 366 (.leaf 1 1 4 51) (.leaf 1 1 4 52))))

private theorem treeR1_zeroAnc_c111_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 353 384 104 112 21 25 treeR1_zeroAnc_c111 = true := by
  decide +kernel

private def treeR1_zeroAnc_c112 : RungNoAncTree :=
  (.splitT 23 (.splitB 400 (.leaf 1 1 4 52) (.leaf 1 1 4 52)) (.splitB 400 (.leaf 1 1 4 52) (.leaf 1 1 4 52)))

private theorem treeR1_zeroAnc_c112_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 385 415 104 112 21 25 treeR1_zeroAnc_c112 = true := by
  decide +kernel

private def treeR1_zeroAnc_n113 : RungNoAncTree :=
  .splitB 384 treeR1_zeroAnc_c111 treeR1_zeroAnc_c112

private theorem treeR1_zeroAnc_n113_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 353 415 104 112 21 25 treeR1_zeroAnc_n113 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n113; dsimp only
  rw [show max 104 (3 * 21) = 104 by rfl, show min 415 (1143 - 7 * 104) = 415 by rfl,
      show min 112 ((1143 - max 353 1) / 7) = 112 by rfl, show min 25 (112 / 3) = 25 by rfl,
      show max 353 (max 1 ((104 - 25 + 1) / 2)) = 353 by rfl]
  rw [treeR1_zeroAnc_c111_ok, treeR1_zeroAnc_c112_ok]; rfl

private def treeR1_zeroAnc_c114 : RungNoAncTree :=
  (.splitJ 108 (.leaf 1 1 4 51) (.splitT 28 (.splitB 366 (.leaf 1 1 4 51) (.leaf 1 1 4 52)) (.splitB 366 (.leaf 1 1 4 51) (.leaf 1 1 4 52))))

private theorem treeR1_zeroAnc_c114_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 353 384 104 112 26 30 treeR1_zeroAnc_c114 = true := by
  decide +kernel

private def treeR1_zeroAnc_c115 : RungNoAncTree :=
  (.splitT 28 (.splitB 400 (.leaf 1 1 4 52) (.leaf 1 1 4 52)) (.splitB 400 (.leaf 1 1 4 52) (.leaf 1 1 4 52)))

private theorem treeR1_zeroAnc_c115_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 385 415 104 112 26 30 treeR1_zeroAnc_c115 = true := by
  decide +kernel

private def treeR1_zeroAnc_n116 : RungNoAncTree :=
  .splitB 384 treeR1_zeroAnc_c114 treeR1_zeroAnc_c115

private theorem treeR1_zeroAnc_n116_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 353 415 104 112 26 30 treeR1_zeroAnc_n116 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n116; dsimp only
  rw [show max 104 (3 * 26) = 104 by rfl, show min 415 (1143 - 7 * 104) = 415 by rfl,
      show min 112 ((1143 - max 353 1) / 7) = 112 by rfl, show min 30 (112 / 3) = 30 by rfl,
      show max 353 (max 1 ((104 - 30 + 1) / 2)) = 353 by rfl]
  rw [treeR1_zeroAnc_c114_ok, treeR1_zeroAnc_c115_ok]; rfl

private def treeR1_zeroAnc_n117 : RungNoAncTree :=
  .splitT 25 treeR1_zeroAnc_n113 treeR1_zeroAnc_n116

private theorem treeR1_zeroAnc_n117_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 353 415 104 113 21 30 treeR1_zeroAnc_n117 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n117; dsimp only
  rw [show max 104 (3 * 21) = 104 by rfl, show min 415 (1143 - 7 * 104) = 415 by rfl,
      show min 113 ((1143 - max 353 1) / 7) = 112 by rfl, show min 30 (112 / 3) = 30 by rfl,
      show max 353 (max 1 ((104 - 30 + 1) / 2)) = 353 by rfl]
  rw [treeR1_zeroAnc_n113_ok, treeR1_zeroAnc_n116_ok]; rfl

private def treeR1_zeroAnc_n118 : RungNoAncTree :=
  .splitB 352 treeR1_zeroAnc_c110 treeR1_zeroAnc_n117

private theorem treeR1_zeroAnc_n118_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 289 415 104 113 21 30 treeR1_zeroAnc_n118 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n118; dsimp only
  rw [show max 104 (3 * 21) = 104 by rfl, show min 415 (1143 - 7 * 104) = 415 by rfl,
      show min 113 ((1143 - max 289 1) / 7) = 113 by rfl, show min 30 (113 / 3) = 30 by rfl,
      show max 289 (max 1 ((104 - 30 + 1) / 2)) = 289 by rfl]
  rw [treeR1_zeroAnc_c110_ok, treeR1_zeroAnc_n117_ok]; rfl

private def treeR1_zeroAnc_c119 : RungNoAncTree :=
  (.splitT 25 (.splitJ 118 (.splitB 317 (.leaf 1 1 4 50) (.leaf 1 1 4 51)) (.leaf 1 1 4 51)) (.splitJ 118 (.splitB 317 (.leaf 1 1 4 50) (.leaf 1 1 4 51)) (.leaf 1 1 4 51)))

private theorem treeR1_zeroAnc_c119_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 289 415 114 122 21 30 treeR1_zeroAnc_c119 = true := by
  decide +kernel

private def treeR1_zeroAnc_n120 : RungNoAncTree :=
  .splitJ 113 treeR1_zeroAnc_n118 treeR1_zeroAnc_c119

private theorem treeR1_zeroAnc_n120_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 289 415 104 122 21 30 treeR1_zeroAnc_n120 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n120; dsimp only
  rw [show max 104 (3 * 21) = 104 by rfl, show min 415 (1143 - 7 * 104) = 415 by rfl,
      show min 122 ((1143 - max 289 1) / 7) = 122 by rfl, show min 30 (122 / 3) = 30 by rfl,
      show max 289 (max 1 ((104 - 30 + 1) / 2)) = 289 by rfl]
  rw [treeR1_zeroAnc_n118_ok, treeR1_zeroAnc_c119_ok]; rfl

private def treeR1_zeroAnc_c121 : RungNoAncTree :=
  (.splitJ 108 (.splitB 320 (.leaf 1 1 4 48) (.leaf 1 1 4 50)) (.splitB 320 (.leaf 1 1 4 49) (.leaf 1 1 3 53)))

private theorem treeR1_zeroAnc_c121_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 289 352 104 113 31 37 treeR1_zeroAnc_c121 = true := by
  decide +kernel

private def treeR1_zeroAnc_c122 : RungNoAncTree :=
  (.splitT 34 (.splitJ 108 (.leaf 1 1 4 51) (.splitT 32 (.splitB 366 (.leaf 1 1 4 51) (.leaf 1 1 4 52)) (.splitB 366 (.leaf 1 1 4 51) (.leaf 1 1 4 52)))) (.splitJ 108 (.leaf 1 1 4 51) (.splitB 366 (.leaf 1 1 4 51) (.leaf 1 1 4 52))))

private theorem treeR1_zeroAnc_c122_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 353 384 104 112 31 37 treeR1_zeroAnc_c122 = true := by
  decide +kernel

private def treeR1_zeroAnc_c123 : RungNoAncTree :=
  (.splitT 33 (.splitB 400 (.leaf 1 1 4 52) (.leaf 1 1 4 52)) (.splitB 400 (.leaf 1 1 4 52) (.leaf 1 1 4 52)))

private theorem treeR1_zeroAnc_c123_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 385 415 104 112 31 37 treeR1_zeroAnc_c123 = true := by
  decide +kernel

private def treeR1_zeroAnc_n124 : RungNoAncTree :=
  .splitB 384 treeR1_zeroAnc_c122 treeR1_zeroAnc_c123

private theorem treeR1_zeroAnc_n124_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 353 415 104 113 31 37 treeR1_zeroAnc_n124 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n124; dsimp only
  rw [show max 104 (3 * 31) = 104 by rfl, show min 415 (1143 - 7 * 104) = 415 by rfl,
      show min 113 ((1143 - max 353 1) / 7) = 112 by rfl, show min 37 (112 / 3) = 37 by rfl,
      show max 353 (max 1 ((104 - 37 + 1) / 2)) = 353 by rfl]
  rw [treeR1_zeroAnc_c122_ok, treeR1_zeroAnc_c123_ok]; rfl

private def treeR1_zeroAnc_n125 : RungNoAncTree :=
  .splitB 352 treeR1_zeroAnc_c121 treeR1_zeroAnc_n124

private theorem treeR1_zeroAnc_n125_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 289 415 104 113 31 40 treeR1_zeroAnc_n125 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n125; dsimp only
  rw [show max 104 (3 * 31) = 104 by rfl, show min 415 (1143 - 7 * 104) = 415 by rfl,
      show min 113 ((1143 - max 289 1) / 7) = 113 by rfl, show min 40 (113 / 3) = 37 by rfl,
      show max 289 (max 1 ((104 - 37 + 1) / 2)) = 289 by rfl]
  rw [treeR1_zeroAnc_c121_ok, treeR1_zeroAnc_n124_ok]; rfl

private def treeR1_zeroAnc_c126 : RungNoAncTree :=
  (.splitT 35 (.splitJ 118 (.splitB 317 (.leaf 1 1 4 50) (.leaf 1 1 4 51)) (.leaf 1 1 4 51)) (.splitJ 118 (.splitB 317 (.leaf 1 1 4 50) (.leaf 1 1 4 51)) (.leaf 1 1 4 51)))

private theorem treeR1_zeroAnc_c126_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 289 415 114 122 31 40 treeR1_zeroAnc_c126 = true := by
  decide +kernel

private def treeR1_zeroAnc_n127 : RungNoAncTree :=
  .splitJ 113 treeR1_zeroAnc_n125 treeR1_zeroAnc_c126

private theorem treeR1_zeroAnc_n127_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 289 415 104 122 31 40 treeR1_zeroAnc_n127 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n127; dsimp only
  rw [show max 104 (3 * 31) = 104 by rfl, show min 415 (1143 - 7 * 104) = 415 by rfl,
      show min 122 ((1143 - max 289 1) / 7) = 122 by rfl, show min 40 (122 / 3) = 40 by rfl,
      show max 289 (max 1 ((104 - 40 + 1) / 2)) = 289 by rfl]
  rw [treeR1_zeroAnc_n125_ok, treeR1_zeroAnc_c126_ok]; rfl

private def treeR1_zeroAnc_n128 : RungNoAncTree :=
  .splitT 30 treeR1_zeroAnc_n120 treeR1_zeroAnc_n127

private theorem treeR1_zeroAnc_n128_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 289 555 104 122 21 40 treeR1_zeroAnc_n128 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n128; dsimp only
  rw [show max 104 (3 * 21) = 104 by rfl, show min 555 (1143 - 7 * 104) = 415 by rfl,
      show min 122 ((1143 - max 289 1) / 7) = 122 by rfl, show min 40 (122 / 3) = 40 by rfl,
      show max 289 (max 1 ((104 - 40 + 1) / 2)) = 289 by rfl]
  rw [treeR1_zeroAnc_n120_ok, treeR1_zeroAnc_n127_ok]; rfl

private def treeR1_zeroAnc_n129 : RungNoAncTree :=
  .splitJ 103 treeR1_zeroAnc_n109 treeR1_zeroAnc_n128

private theorem treeR1_zeroAnc_n129_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 289 555 84 122 21 40 treeR1_zeroAnc_n129 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n129; dsimp only
  rw [show max 84 (3 * 21) = 84 by rfl, show min 555 (1143 - 7 * 84) = 555 by rfl,
      show min 122 ((1143 - max 289 1) / 7) = 122 by rfl, show min 40 (122 / 3) = 40 by rfl,
      show max 289 (max 1 ((84 - 40 + 1) / 2)) = 289 by rfl]
  rw [treeR1_zeroAnc_n109_ok, treeR1_zeroAnc_n128_ok]; rfl

private def treeR1_zeroAnc_n130 : RungNoAncTree :=
  .splitT 20 treeR1_zeroAnc_n98 treeR1_zeroAnc_n129

private theorem treeR1_zeroAnc_n130_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 289 555 84 123 1 41 treeR1_zeroAnc_n130 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n130; dsimp only
  rw [show max 84 (3 * 1) = 84 by rfl, show min 555 (1143 - 7 * 84) = 555 by rfl,
      show min 123 ((1143 - max 289 1) / 7) = 122 by rfl, show min 41 (122 / 3) = 40 by rfl,
      show max 289 (max 1 ((84 - 40 + 1) / 2)) = 289 by rfl]
  rw [treeR1_zeroAnc_n98_ok, treeR1_zeroAnc_n129_ok]; rfl

private def treeR1_zeroAnc_n131 : RungNoAncTree :=
  .splitB 288 treeR1_zeroAnc_n51 treeR1_zeroAnc_n130

private theorem treeR1_zeroAnc_n131_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 15 555 84 123 1 54 treeR1_zeroAnc_n131 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n131; dsimp only
  rw [show max 84 (3 * 1) = 84 by rfl, show min 555 (1143 - 7 * 84) = 555 by rfl,
      show min 123 ((1143 - max 15 1) / 7) = 123 by rfl, show min 54 (123 / 3) = 41 by rfl,
      show max 15 (max 1 ((84 - 41 + 1) / 2)) = 22 by rfl]
  rw [treeR1_zeroAnc_n51_ok, treeR1_zeroAnc_n130_ok]; rfl

private def treeR1_zeroAnc_c132 : RungNoAncTree :=
  (.splitT 7 (.splitJ 132 (.leaf 1 1 3 50) (.leaf 1 1 4 48)) (.splitJ 132 (.leaf 1 1 3 50) (.leaf 1 1 4 48)))

private theorem treeR1_zeroAnc_c132_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 55 165 124 140 1 14 treeR1_zeroAnc_c132 = true := by
  decide +kernel

private def treeR1_zeroAnc_c133 : RungNoAncTree :=
  (.splitB 220 (.splitJ 131 (.leaf 1 1 4 48) (.leaf 1 1 4 50)) (.splitT 4 (.splitB 248 (.leaf 1 1 4 49) (.leaf 1 1 4 50)) (.splitB 248 (.leaf 1 1 4 49) (.leaf 1 1 4 50))))

private theorem treeR1_zeroAnc_c133_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 166 275 124 139 1 7 treeR1_zeroAnc_c133 = true := by
  decide +kernel

private def treeR1_zeroAnc_c134 : RungNoAncTree :=
  (.splitB 220 (.splitJ 131 (.leaf 1 1 4 48) (.leaf 1 1 4 50)) (.splitT 11 (.splitB 248 (.leaf 1 1 4 49) (.leaf 1 1 4 50)) (.splitB 248 (.leaf 1 1 4 50) (.leaf 1 1 4 50))))

private theorem treeR1_zeroAnc_c134_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 166 275 124 139 8 14 treeR1_zeroAnc_c134 = true := by
  decide +kernel

private def treeR1_zeroAnc_n135 : RungNoAncTree :=
  .splitT 7 treeR1_zeroAnc_c133 treeR1_zeroAnc_c134

private theorem treeR1_zeroAnc_n135_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 166 275 124 140 1 14 treeR1_zeroAnc_n135 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n135; dsimp only
  rw [show max 124 (3 * 1) = 124 by rfl, show min 275 (1143 - 7 * 124) = 275 by rfl,
      show min 140 ((1143 - max 166 1) / 7) = 139 by rfl, show min 14 (139 / 3) = 14 by rfl,
      show max 166 (max 1 ((124 - 14 + 1) / 2)) = 166 by rfl]
  rw [treeR1_zeroAnc_c133_ok, treeR1_zeroAnc_c134_ok]; rfl

private def treeR1_zeroAnc_n136 : RungNoAncTree :=
  .splitB 165 treeR1_zeroAnc_c132 treeR1_zeroAnc_n135

private theorem treeR1_zeroAnc_n136_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 55 275 124 140 1 14 treeR1_zeroAnc_n136 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n136; dsimp only
  rw [show max 124 (3 * 1) = 124 by rfl, show min 275 (1143 - 7 * 124) = 275 by rfl,
      show min 140 ((1143 - max 55 1) / 7) = 140 by rfl, show min 14 (140 / 3) = 14 by rfl,
      show max 55 (max 1 ((124 - 14 + 1) / 2)) = 55 by rfl]
  rw [treeR1_zeroAnc_c132_ok, treeR1_zeroAnc_n135_ok]; rfl

private def treeR1_zeroAnc_c137 : RungNoAncTree :=
  (.splitT 7 (.splitJ 147 (.leaf 1 1 4 49) (.leaf 1 1 4 50)) (.splitB 110 (.splitJ 147 (.leaf 1 1 4 49) (.leaf 1 1 4 50)) (.leaf 1 1 4 50)))

private theorem treeR1_zeroAnc_c137_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 55 275 141 156 1 14 treeR1_zeroAnc_c137 = true := by
  decide +kernel

private def treeR1_zeroAnc_n138 : RungNoAncTree :=
  .splitJ 140 treeR1_zeroAnc_n136 treeR1_zeroAnc_c137

private theorem treeR1_zeroAnc_n138_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 49 275 124 158 1 14 treeR1_zeroAnc_n138 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n138; dsimp only
  rw [show max 124 (3 * 1) = 124 by rfl, show min 275 (1143 - 7 * 124) = 275 by rfl,
      show min 158 ((1143 - max 49 1) / 7) = 156 by rfl, show min 14 (156 / 3) = 14 by rfl,
      show max 49 (max 1 ((124 - 14 + 1) / 2)) = 55 by rfl]
  rw [treeR1_zeroAnc_n136_ok, treeR1_zeroAnc_c137_ok]; rfl

private def treeR1_zeroAnc_c139 : RungNoAncTree :=
  (.splitT 21 (.splitJ 132 (.leaf 1 1 3 50) (.leaf 1 1 4 48)) (.splitB 105 (.leaf 1 1 3 50) (.leaf 1 1 3 51)))

private theorem treeR1_zeroAnc_c139_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 49 162 124 140 15 27 treeR1_zeroAnc_c139 = true := by
  decide +kernel

private def treeR1_zeroAnc_c140 : RungNoAncTree :=
  (.splitT 21 (.splitJ 148 (.leaf 1 1 4 49) (.leaf 1 1 4 51)) (.splitB 106 (.splitJ 148 (.leaf 1 1 4 49) (.leaf 1 1 4 50)) (.leaf 1 1 4 50)))

private theorem treeR1_zeroAnc_c140_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 49 162 141 156 15 27 treeR1_zeroAnc_c140 = true := by
  decide +kernel

private def treeR1_zeroAnc_n141 : RungNoAncTree :=
  .splitJ 140 treeR1_zeroAnc_c139 treeR1_zeroAnc_c140

private theorem treeR1_zeroAnc_n141_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 49 162 124 156 15 27 treeR1_zeroAnc_n141 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n141; dsimp only
  rw [show max 124 (3 * 15) = 124 by rfl, show min 162 (1143 - 7 * 124) = 162 by rfl,
      show min 156 ((1143 - max 49 1) / 7) = 156 by rfl, show min 27 (156 / 3) = 27 by rfl,
      show max 49 (max 1 ((124 - 27 + 1) / 2)) = 49 by rfl]
  rw [treeR1_zeroAnc_c139_ok, treeR1_zeroAnc_c140_ok]; rfl

private def treeR1_zeroAnc_c142 : RungNoAncTree :=
  (.splitJ 132 (.splitB 219 (.leaf 1 1 3 51) (.splitT 18 (.splitB 247 (.leaf 1 1 4 49) (.leaf 1 1 4 50)) (.splitB 247 (.leaf 1 1 4 49) (.leaf 1 1 4 50)))) (.leaf 1 1 4 50))

private theorem treeR1_zeroAnc_c142_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 163 275 124 140 15 21 treeR1_zeroAnc_c142 = true := by
  decide +kernel

private def treeR1_zeroAnc_c143 : RungNoAncTree :=
  (.splitJ 132 (.splitB 219 (.leaf 1 1 3 51) (.splitB 247 (.leaf 1 1 4 49) (.leaf 1 1 4 50))) (.leaf 1 1 4 50))

private theorem treeR1_zeroAnc_c143_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 163 275 124 140 22 27 treeR1_zeroAnc_c143 = true := by
  decide +kernel

private def treeR1_zeroAnc_n144 : RungNoAncTree :=
  .splitT 21 treeR1_zeroAnc_c142 treeR1_zeroAnc_c143

private theorem treeR1_zeroAnc_n144_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 163 275 124 156 15 27 treeR1_zeroAnc_n144 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n144; dsimp only
  rw [show max 124 (3 * 15) = 124 by rfl, show min 275 (1143 - 7 * 124) = 275 by rfl,
      show min 156 ((1143 - max 163 1) / 7) = 140 by rfl, show min 27 (140 / 3) = 27 by rfl,
      show max 163 (max 1 ((124 - 27 + 1) / 2)) = 163 by rfl]
  rw [treeR1_zeroAnc_c142_ok, treeR1_zeroAnc_c143_ok]; rfl

private def treeR1_zeroAnc_n145 : RungNoAncTree :=
  .splitB 162 treeR1_zeroAnc_n141 treeR1_zeroAnc_n144

private theorem treeR1_zeroAnc_n145_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 49 275 124 158 15 27 treeR1_zeroAnc_n145 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n145; dsimp only
  rw [show max 124 (3 * 15) = 124 by rfl, show min 275 (1143 - 7 * 124) = 275 by rfl,
      show min 158 ((1143 - max 49 1) / 7) = 156 by rfl, show min 27 (156 / 3) = 27 by rfl,
      show max 49 (max 1 ((124 - 27 + 1) / 2)) = 49 by rfl]
  rw [treeR1_zeroAnc_n141_ok, treeR1_zeroAnc_n144_ok]; rfl

private def treeR1_zeroAnc_n146 : RungNoAncTree :=
  .splitT 14 treeR1_zeroAnc_n138 treeR1_zeroAnc_n145

private theorem treeR1_zeroAnc_n146_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 36 275 124 161 1 27 treeR1_zeroAnc_n146 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n146; dsimp only
  rw [show max 124 (3 * 1) = 124 by rfl, show min 275 (1143 - 7 * 124) = 275 by rfl,
      show min 161 ((1143 - max 36 1) / 7) = 158 by rfl, show min 27 (158 / 3) = 27 by rfl,
      show max 36 (max 1 ((124 - 27 + 1) / 2)) = 49 by rfl]
  rw [treeR1_zeroAnc_n138_ok, treeR1_zeroAnc_n145_ok]; rfl

private def treeR1_zeroAnc_c147 : RungNoAncTree :=
  (.splitT 34 (.splitJ 132 (.leaf 1 1 3 50) (.leaf 1 1 4 48)) (.splitJ 132 (.leaf 1 1 3 50) (.leaf 1 1 4 48)))

private theorem treeR1_zeroAnc_c147_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 42 158 124 141 28 40 treeR1_zeroAnc_c147 = true := by
  decide +kernel

private def treeR1_zeroAnc_c148 : RungNoAncTree :=
  (.splitB 217 (.splitJ 132 (.leaf 1 1 3 51) (.leaf 1 1 4 50)) (.splitT 31 (.splitB 246 (.leaf 1 1 3 52) (.leaf 1 1 4 50)) (.splitB 246 (.leaf 1 1 3 52) (.leaf 1 1 4 50))))

private theorem treeR1_zeroAnc_c148_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 159 275 124 140 28 34 treeR1_zeroAnc_c148 = true := by
  decide +kernel

private def treeR1_zeroAnc_c149 : RungNoAncTree :=
  (.splitB 217 (.splitJ 132 (.leaf 1 1 3 51) (.leaf 1 1 4 50)) (.splitB 246 (.leaf 1 1 3 52) (.leaf 1 1 4 50)))

private theorem treeR1_zeroAnc_c149_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 159 275 124 140 35 40 treeR1_zeroAnc_c149 = true := by
  decide +kernel

private def treeR1_zeroAnc_n150 : RungNoAncTree :=
  .splitT 34 treeR1_zeroAnc_c148 treeR1_zeroAnc_c149

private theorem treeR1_zeroAnc_n150_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 159 275 124 141 28 40 treeR1_zeroAnc_n150 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n150; dsimp only
  rw [show max 124 (3 * 28) = 124 by rfl, show min 275 (1143 - 7 * 124) = 275 by rfl,
      show min 141 ((1143 - max 159 1) / 7) = 140 by rfl, show min 40 (140 / 3) = 40 by rfl,
      show max 159 (max 1 ((124 - 40 + 1) / 2)) = 159 by rfl]
  rw [treeR1_zeroAnc_c148_ok, treeR1_zeroAnc_c149_ok]; rfl

private def treeR1_zeroAnc_n151 : RungNoAncTree :=
  .splitB 158 treeR1_zeroAnc_c147 treeR1_zeroAnc_n150

private theorem treeR1_zeroAnc_n151_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 42 275 124 141 28 40 treeR1_zeroAnc_n151 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n151; dsimp only
  rw [show max 124 (3 * 28) = 124 by rfl, show min 275 (1143 - 7 * 124) = 275 by rfl,
      show min 141 ((1143 - max 42 1) / 7) = 141 by rfl, show min 40 (141 / 3) = 40 by rfl,
      show max 42 (max 1 ((124 - 40 + 1) / 2)) = 42 by rfl]
  rw [treeR1_zeroAnc_c147_ok, treeR1_zeroAnc_n150_ok]; rfl

private def treeR1_zeroAnc_c152 : RungNoAncTree :=
  (.splitT 34 (.splitJ 149 (.leaf 1 1 4 49) (.leaf 1 1 4 51)) (.splitJ 149 (.leaf 1 1 4 49) (.leaf 1 1 4 51)))

private theorem treeR1_zeroAnc_c152_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 42 275 142 158 28 40 treeR1_zeroAnc_c152 = true := by
  decide +kernel

private def treeR1_zeroAnc_n153 : RungNoAncTree :=
  .splitJ 141 treeR1_zeroAnc_n151 treeR1_zeroAnc_c152

private theorem treeR1_zeroAnc_n153_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 36 275 124 158 28 40 treeR1_zeroAnc_n153 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n153; dsimp only
  rw [show max 124 (3 * 28) = 124 by rfl, show min 275 (1143 - 7 * 124) = 275 by rfl,
      show min 158 ((1143 - max 36 1) / 7) = 158 by rfl, show min 40 (158 / 3) = 40 by rfl,
      show max 36 (max 1 ((124 - 40 + 1) / 2)) = 42 by rfl]
  rw [treeR1_zeroAnc_n151_ok, treeR1_zeroAnc_c152_ok]; rfl

private def treeR1_zeroAnc_c154 : RungNoAncTree :=
  (.splitB 155 (.splitJ 141 (.splitJ 132 (.leaf 1 1 3 50) (.leaf 1 1 3 51)) (.splitJ 150 (.leaf 1 1 4 49) (.leaf 1 1 4 51))) (.splitJ 132 (.splitB 215 (.leaf 1 1 3 51) (.splitB 245 (.leaf 1 1 3 52) (.leaf 1 1 4 50))) (.leaf 1 1 4 50)))

private theorem treeR1_zeroAnc_c154_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 36 275 124 158 41 52 treeR1_zeroAnc_c154 = true := by
  decide +kernel

private def treeR1_zeroAnc_n155 : RungNoAncTree :=
  .splitT 40 treeR1_zeroAnc_n153 treeR1_zeroAnc_c154

private theorem treeR1_zeroAnc_n155_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 36 275 124 161 28 53 treeR1_zeroAnc_n155 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n155; dsimp only
  rw [show max 124 (3 * 28) = 124 by rfl, show min 275 (1143 - 7 * 124) = 275 by rfl,
      show min 161 ((1143 - max 36 1) / 7) = 158 by rfl, show min 53 (158 / 3) = 52 by rfl,
      show max 36 (max 1 ((124 - 52 + 1) / 2)) = 36 by rfl]
  rw [treeR1_zeroAnc_n153_ok, treeR1_zeroAnc_c154_ok]; rfl

private def treeR1_zeroAnc_n156 : RungNoAncTree :=
  .splitT 27 treeR1_zeroAnc_n146 treeR1_zeroAnc_n155

private theorem treeR1_zeroAnc_n156_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 15 555 124 163 1 54 treeR1_zeroAnc_n156 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n156; dsimp only
  rw [show max 124 (3 * 1) = 124 by rfl, show min 555 (1143 - 7 * 124) = 275 by rfl,
      show min 163 ((1143 - max 15 1) / 7) = 161 by rfl, show min 54 (161 / 3) = 53 by rfl,
      show max 15 (max 1 ((124 - 53 + 1) / 2)) = 36 by rfl]
  rw [treeR1_zeroAnc_n146_ok, treeR1_zeroAnc_n155_ok]; rfl

private def treeR1_zeroAnc_n157 : RungNoAncTree :=
  .splitJ 123 treeR1_zeroAnc_n131 treeR1_zeroAnc_n156

private theorem treeR1_zeroAnc_n157_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 1 561 84 163 1 54 treeR1_zeroAnc_n157 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n157; dsimp only
  rw [show max 84 (3 * 1) = 84 by rfl, show min 561 (1143 - 7 * 84) = 555 by rfl,
      show min 163 ((1143 - max 1 1) / 7) = 163 by rfl, show min 54 (163 / 3) = 54 by rfl,
      show max 1 (max 1 ((84 - 54 + 1) / 2)) = 15 by rfl]
  rw [treeR1_zeroAnc_n131_ok, treeR1_zeroAnc_n156_ok]; rfl

private def treeR1_zeroAnc_n158 : RungNoAncTree :=
  .splitJ 83 treeR1_zeroAnc_n18 treeR1_zeroAnc_n157

private theorem treeR1_zeroAnc_n158_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 1 561 3 163 1 54 treeR1_zeroAnc_n158 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n158; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 561 (1143 - 7 * 3) = 561 by rfl,
      show min 163 ((1143 - max 1 1) / 7) = 163 by rfl, show min 54 (163 / 3) = 54 by rfl,
      show max 1 (max 1 ((3 - 54 + 1) / 2)) = 1 by rfl]
  rw [treeR1_zeroAnc_n18_ok, treeR1_zeroAnc_n157_ok]; rfl

private def treeR1_zeroAnc_c159 : RungNoAncTree :=
  (.splitB 842 (.splitJ 23 (.leaf 0 1 1 1) (.leaf 1 1 4 54)) (.leaf 1 1 4 56))

private theorem treeR1_zeroAnc_c159_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 562 1122 3 43 1 27 treeR1_zeroAnc_c159 = true := by
  decide +kernel

private def treeR1_zeroAnc_c160 : RungNoAncTree :=
  (.splitJ 63 (.splitB 698 (.leaf 1 1 4 54) (.leaf 1 1 4 55)) (.splitT 14 (.splitJ 73 (.leaf 1 1 4 54) (.leaf 1 1 4 55)) (.splitJ 73 (.leaf 1 1 4 54) (.leaf 1 1 4 55))))

private theorem treeR1_zeroAnc_c160_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 562 1122 44 83 1 27 treeR1_zeroAnc_c160 = true := by
  decide +kernel

private def treeR1_zeroAnc_n161 : RungNoAncTree :=
  .splitJ 43 treeR1_zeroAnc_c159 treeR1_zeroAnc_c160

private theorem treeR1_zeroAnc_n161_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 562 1122 3 163 1 54 treeR1_zeroAnc_n161 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n161; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 1122 (1143 - 7 * 3) = 1122 by rfl,
      show min 163 ((1143 - max 562 1) / 7) = 83 by rfl, show min 54 (83 / 3) = 27 by rfl,
      show max 562 (max 1 ((3 - 27 + 1) / 2)) = 562 by rfl]
  rw [treeR1_zeroAnc_c159_ok, treeR1_zeroAnc_c160_ok]; rfl

private def treeR1_zeroAnc_n162 : RungNoAncTree :=
  .splitB 561 treeR1_zeroAnc_n158 treeR1_zeroAnc_n161

private theorem treeR1_zeroAnc_n162_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 1 1122 3 163 1 54 treeR1_zeroAnc_n162 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n162; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 1122 (1143 - 7 * 3) = 1122 by rfl,
      show min 163 ((1143 - max 1 1) / 7) = 163 by rfl, show min 54 (163 / 3) = 54 by rfl,
      show max 1 (max 1 ((3 - 54 + 1) / 2)) = 1 by rfl]
  rw [treeR1_zeroAnc_n158_ok, treeR1_zeroAnc_n161_ok]; rfl

def treeR1_zeroAnc : RungNoAncTree := treeR1_zeroAnc_n162

theorem treeR1_zeroAnc_ok :
    checkRungZeroAncTree 1143 124000000000 1 60 (10667, 4667, 0) 31 false 1 1122 3 163 1 54 treeR1_zeroAnc = true :=
  treeR1_zeroAnc_n162_ok

end Koala6978.Jet4.Subcase2bBudgets

end

-- merged module: Jet4_Subcase2bAncRungs
section
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 1600000
set_option maxRecDepth 30000

/-!
# Rung 1 / Rung 2 / Rung 3 Dispatchers for Operation Mog-6976 (`Jet4_Subcase2bAncRungs`)

Exports the three self-contained rung bounds called by `Jet4_Subcase2bAncillary`:
1. `rung1_dispatch_76` (`T_8K60 → T_8K30`):
   `Γ_R1.card + 248 B * W17(K_fac) ≤ 141.732 T + 33 B * W17(G230_np)`
2. `rung2_dispatch_76` (`T_8K30 → T_24K22`):
   `Γ_R2.card + 438 B * W17(P8k30_rem) ≤ 167.754 T + 121 B * W17(P60_G230)`
3. `rung3_dispatch_76` (`T_24K22 → T_24K1`):
   Returns pairwise-disjoint `(Γ_bad, S_keep, Γ₂)` with `S_keep.card ≤ 20,000,000`,
   `GoodSurface2b hm W (Γ₂ W)` on EVERY `W ∈ S_keep` with `2 ≤ (Γ₂ W).card`, and
   `Γ_bad.card + 1,180 B * W17(K_200) ≤ 684.400 T + 290 B * W17(G230_p_30) + 155 B * W17(P30_G230_np) + 280 B * W17(P30_nonG230)`.
-/

namespace Koala6978.Jet4.Subcase2bAncRungs

noncomputable section

open Finset MvPolynomial
open K1 (I K)
open K1_13 (Geom Row Shape shape InBox extend atJet OrderAt indexDegree)
open K1_13_6 (GenericField GeoField GeoJets toGeneric separant Invariant intersectionIdeal divisorIdeal markIdeal)
open Koala6978.Jet4 (polyToGeneric polyToGeneric_injective)
open Koala6978.Jet4.Descent (Messages6977 pr714LayerNeed77)
open Koala6978.Jet4.Row4Bank8000 (symCount8000 layerNeed8000 jetColumns8000)
open Koala6978.Jet4.Row4Bank24000 (symCount24000 layerNeed24000 jetColumns24000)
open Koala6978.Jet4.Row4Bank24000_6976 (layerNeed24000_6976)
open Koala6978.Jet4.Case2C (BJHCap Chamber3)
open Koala6978.Jet4.Subcase2bCore (shape4 shape4_mul_eq linWeight)
open Koala6978.Jet4.Subcase2bSound (shape4_three_t_le_j shape4_j_le_two_b_add_t)
open Koala6978.Jet4.Subcase2b (GenJets genToGeo toGen toGen_injective shape4_toGen GoodSurface2b
  orderAtPrimeGen orderAtPrimeGen_zero_of_not_mem orderAtPrimeGen_ge_of_mem_symPow
  orderAtPrimeGen_mul orderAtPrimeGen_pderiv_ge height_comap_genToGeo_eq)
open Koala6978.Jet4.Subcase2bRow4 (Bank4Data IsKeptFactor IsKeptSurface genToGeo_toGen
  inBox_of_support_subset_cols)
open Koala6978.Jet4.Subcase2bCase2aCut (IsGeoKeptSurface)
open Koala6978.Jet4.Subcase2b5D (GlobalDim2Cont)
open Koala6978.Jet4.Subcase2bBudgets (RungNoAncTree checkRungZeroAncTree checkRungZeroAncLeaf_sound
  checkBankWeff bankCap rungZeroAncLeafCost
  treeR1_zeroAnc treeR1_zeroAnc_ok treeR2_zeroAnc treeR2_zeroAnc_ok)
open Koala6978.Jet4.Subcase2bBudgetsR3_76 (treeR3_zeroAnc_76 treeR3_zeroAnc_76_ok checkRungR3Tree76_sound)
open Koala6978.Jet4.Subcase2bSing (exists_bank_cut_of_not_kept separant_ne_zero_of_t_pos)
open Koala6978.Jet4.Subcase2bSingRung (treeNoMode3
  w17_extract_8K60_with_factors w17_extract_8K30_with_factors rung_zeroAnc_factor_bound_77 rung_mode2_split_77)
open Koala6978.Jet4.Subcase2bAncLeadDefs (isPers24BShape2b)
open Koala6978.Jet4.Subcase2bAncLead (dvd_row4_of_toGen_dvd)
open Koala6978.Jet4.Subcase2bAncRow3 (isKeptSurface_of_geoKept_univ row2_factor_bound_77
  row3_R1_bound_77 row3_R2_bound_77 row3_R3_bound_77)
open Koala6978.Jet4.Subcase2bAncillaryCore (w17_extract_24K22_with_200_6976 minPrimes_card_le_mul_b
  exists_cut_of_not_kept_bank g230_dispatch_pnp_R1 g230_dispatch_np_R1
  g230_dispatch_pnp_R2 g230_dispatch_np_R2)
open Koala6978.Jet4.Subcase2bAncillaryCore2 (isPers24B_of_kept_24K22 g230_dispatch_p60_R2
  shrunk_m0_R1_bound_76 shrunk_m0_R2_bound_76)
open Koala6978.Jet4.Subcase2bGood2b (desc_of_minPrime_pair goodSurface2b_of_witness_le500)
open Koala6978.Jet4.Subcase2bGood2bDispatch (partition_surfaces_disj m0_dispatch_R3_good2b
  g230_dispatch_pnp_R3_good2b g230_dispatch_p30_R3_np_good2b g230_dispatch_not30_R3_good2b)
open scoped BigOperators Classical

/-! ### Section 1: Pure-Tree Mode-0 Box Check & Generic Helpers -/

private def checkTreeMode0InBox (Wmax bcap jcap : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → RungNoAncTree → Bool
  | _, _, _, _, _, _, .empty => true
  | b0, b1, j0, j1, t0, t1, .leaf mode _ _ _ =>
    if mode == 0 then
      let tj0 := max j0 (3 * t0)
      let tb1 := min b1 (Wmax - 7 * tj0)
      let tj1 := min j1 ((Wmax - max b0 1) / 7)
      let tt1 := min t1 (tj1 / 3)
      let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
      decide (308 < tb0 ∨ 129 < tj0 ∨ 43 < t0 ∨ (tb1 ≤ bcap ∧ tj1 ≤ jcap))
    else true
  | b0, b1, j0, j1, t0, t1, .splitB mid lo hi =>
    let tj0 := max j0 (3 * t0); let tb1 := min b1 (Wmax - 7 * tj0)
    let tj1 := min j1 ((Wmax - max b0 1) / 7); let tt1 := min t1 (tj1 / 3)
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    checkTreeMode0InBox Wmax bcap jcap tb0 mid tj0 tj1 t0 tt1 lo &&
    checkTreeMode0InBox Wmax bcap jcap (mid + 1) tb1 tj0 tj1 t0 tt1 hi
  | b0, b1, j0, j1, t0, t1, .splitJ mid lo hi =>
    let tj0 := max j0 (3 * t0); let tb1 := min b1 (Wmax - 7 * tj0)
    let tj1 := min j1 ((Wmax - max b0 1) / 7); let tt1 := min t1 (tj1 / 3)
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    checkTreeMode0InBox Wmax bcap jcap tb0 tb1 tj0 mid t0 tt1 lo &&
    checkTreeMode0InBox Wmax bcap jcap tb0 tb1 (mid + 1) tj1 t0 tt1 hi
  | b0, b1, j0, j1, t0, t1, .splitT mid lo hi =>
    let tj0 := max j0 (3 * t0); let tb1 := min b1 (Wmax - 7 * tj0)
    let tj1 := min j1 ((Wmax - max b0 1) / 7); let tt1 := min t1 (tj1 / 3)
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    checkTreeMode0InBox Wmax bcap jcap tb0 tb1 tj0 tj1 t0 mid lo &&
    checkTreeMode0InBox Wmax bcap jcap tb0 tb1 tj0 tj1 (mid + 1) tt1 hi

private theorem treeR1_noMode3 : treeNoMode3 treeR1_zeroAnc = true := by decide +kernel
private theorem treeR2_noMode3 : treeNoMode3 treeR2_zeroAnc = true := by decide +kernel

private theorem treeR1_mode0_inBox :
    checkTreeMode0InBox 1143 281 83 1 1122 3 163 1 54 treeR1_zeroAnc = true := by decide +kernel
private theorem treeR2_mode0_inBox :
    checkTreeMode0InBox 766 141 36 1 745 3 109 1 36 treeR2_zeroAnc = true := by decide +kernel

private theorem checkRungZeroAncTree_sound_full {Wmax rate bk_in sh_in bcap jcap : ℕ}
    {c_out : BJHCap} {lZ_out : ℕ} {mode0Only : Bool} (tr : RungNoAncTree)
    (hnm3 : treeNoMode3 tr = true) :
    ∀ b0 b1 j0 j1 t0 t1,
      checkRungZeroAncTree Wmax rate bk_in sh_in c_out lZ_out mode0Only b0 b1 j0 j1 t0 t1 tr = true →
      checkTreeMode0InBox Wmax bcap jcap b0 b1 j0 j1 t0 t1 tr = true →
      ∀ b j t, 1 ≤ t → 3 * t ≤ j → j - t ≤ 2 * b → b + 7 * j ≤ Wmax →
        b0 ≤ b → b ≤ b1 → j0 ≤ j → j ≤ j1 → t0 ≤ t → t ≤ t1 →
        ∃ (tb0 tb1 tj0 tj1 tt0 tt1 mode bk M we : ℕ),
          tb0 ≤ b ∧ b ≤ tb1 ∧ tj0 ≤ j ∧ j ≤ tj1 ∧ tt0 ≤ t ∧ t ≤ tt1 ∧
          tb1 ≤ Wmax ∧ tj1 ≤ Wmax / 7 ∧ 3 * tt1 ≤ tj1 ∧
          mode ≤ 2 ∧
          (mode = 0 → b ≤ 308 → j ≤ 129 → t ≤ 43 → b ≤ bcap ∧ j ≤ jcap) ∧
          (mode ≠ 0 → bk = bk_in ∧ 1 ≤ M ∧ 1 ≤ we ∧ checkBankWeff bk_in sh_in M we tb0 tj0 tt0 = true) ∧
          rungZeroAncLeafCost tb1 tj1 tt1 mode bk M we c_out lZ_out ≤ rate * (b + 7 * j) := by
  induction tr with
  | empty =>
    intro b0 b1 j0 j1 t0 t1 hchk _ b j t ht1 h3t h2b hW hb0 hb1 hj0 hj1 ht0 ht1'
    unfold checkRungZeroAncTree at hchk; simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk; omega
  | leaf mode bk M we =>
    intro b0 b1 j0 j1 t0 t1 hchk hm0 b j t ht1 h3t h2b hW hb0 hb1 hj0 hj1 ht0 ht1'
    unfold checkRungZeroAncTree at hchk
    have hm2 : mode ≤ 2 := by simpa [treeNoMode3] using hnm3
    set tj0 := max j0 (3 * t0)
    set tb1 := min b1 (Wmax - 7 * tj0)
    set tj1 := min j1 ((Wmax - max b0 1) / 7)
    set tt1 := min t1 (tj1 / 3)
    set tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    have hbox : tb0 ≤ b ∧ b ≤ tb1 ∧ tj0 ≤ j ∧ j ≤ tj1 ∧ t0 ≤ t ∧ t ≤ tt1 :=
      ⟨by omega, by omega, by omega, by omega, ht0, by omega⟩
    have hl := checkRungZeroAncLeaf_sound hchk hbox.1 hbox.2.2.1
    have hm0_imp : mode = 0 → b ≤ 308 → j ≤ 129 → t ≤ 43 → b ≤ bcap ∧ j ≤ jcap := by
      intro hm_eq hb308 hj129 ht43
      unfold checkTreeMode0InBox at hm0
      simp only [hm_eq, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hm0
      rcases hm0 with h | h | h | h <;> omega
    exact ⟨tb0, tb1, tj0, tj1, t0, tt1, mode, bk, M, we,
      hbox.1, hbox.2.1, hbox.2.2.1, hbox.2.2.2.1, ht0, hbox.2.2.2.2.2,
      by omega, by omega, by omega,
      hm2, hm0_imp, fun h0 => hl.2.2.1 h0 (by omega), hl.2.2.2⟩
  | splitB mid lo hi ihlo ihhi =>
    intro b0 b1 j0 j1 t0 t1 hchk hm0 b j t ht1 h3t h2b hW hb0 hb1 hj0 hj1 ht0 ht1'
    unfold treeNoMode3 at hnm3; simp only [Bool.and_eq_true] at hnm3
    unfold checkRungZeroAncTree at hchk; simp only [Bool.and_eq_true] at hchk
    unfold checkTreeMode0InBox at hm0; simp only [Bool.and_eq_true] at hm0
    by_cases hle : b ≤ mid
    · exact ihlo hnm3.1 _ _ _ _ _ _ hchk.1 hm0.1 b j t ht1 h3t h2b hW (by omega) hle (by omega) (by omega) ht0 (by omega)
    · exact ihhi hnm3.2 _ _ _ _ _ _ hchk.2 hm0.2 b j t ht1 h3t h2b hW (by omega) (by omega) (by omega) (by omega) ht0 (by omega)
  | splitJ mid lo hi ihlo ihhi =>
    intro b0 b1 j0 j1 t0 t1 hchk hm0 b j t ht1 h3t h2b hW hb0 hb1 hj0 hj1 ht0 ht1'
    unfold treeNoMode3 at hnm3; simp only [Bool.and_eq_true] at hnm3
    unfold checkRungZeroAncTree at hchk; simp only [Bool.and_eq_true] at hchk
    unfold checkTreeMode0InBox at hm0; simp only [Bool.and_eq_true] at hm0
    by_cases hle : j ≤ mid
    · exact ihlo hnm3.1 _ _ _ _ _ _ hchk.1 hm0.1 b j t ht1 h3t h2b hW (by omega) (by omega) (by omega) hle ht0 (by omega)
    · exact ihhi hnm3.2 _ _ _ _ _ _ hchk.2 hm0.2 b j t ht1 h3t h2b hW (by omega) (by omega) (by omega) (by omega) ht0 (by omega)
  | splitT mid lo hi ihlo ihhi =>
    intro b0 b1 j0 j1 t0 t1 hchk hm0 b j t ht1 h3t h2b hW hb0 hb1 hj0 hj1 ht0 ht1'
    unfold treeNoMode3 at hnm3; simp only [Bool.and_eq_true] at hnm3
    unfold checkRungZeroAncTree at hchk; simp only [Bool.and_eq_true] at hchk
    unfold checkTreeMode0InBox at hm0; simp only [Bool.and_eq_true] at hm0
    by_cases hle : t ≤ mid
    · exact ihlo hnm3.1 _ _ _ _ _ _ hchk.1 hm0.1 b j t ht1 h3t h2b hW (by omega) (by omega) (by omega) (by omega) ht0 hle
    · exact ihhi hnm3.2 _ _ _ _ _ _ hchk.2 hm0.2 b j t ht1 h3t h2b hW (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem shape_eq_of_associated_toGen_r {F G : Row 4}
    (hF0 : F ≠ 0) (hass : Associated (toGen F) (toGen G)) : shape F = shape G := by
  obtain ⟨u, hu⟩ := hass
  have h1sh : shape4 (1 : GenJets) = ⟨0, 0, 0⟩ := by
    have h1 : (1 : GenJets) = toGen 1 := (map_one toGen).symm
    rw [h1, shape4_toGen]; simp [shape, K1_13.indexDegree]
  have hu_sh : shape4 (u : GenJets) = ⟨0, 0, 0⟩ := by
    have hinv := shape4_mul_eq (k := GenericField) u.ne_zero u⁻¹.ne_zero
    rw [Units.mul_inv, h1sh] at hinv
    rcases ha : shape4 (u : GenJets) with ⟨ub, uj, ut⟩
    rw [ha] at hinv; dsimp only at hinv
    have h1 : ub = 0 := by omega
    have h2 : uj = 0 := by omega
    have h3 : ut = 0 := by omega
    subst h1 h2 h3; rfl
  have hm := shape4_mul_eq (k := GenericField)
    (fun h => hF0 (toGen_injective (h.trans (map_zero _).symm))) u.ne_zero
  rw [hu, shape4_toGen, shape4_toGen, hu_sh] at hm
  rcases h1 : shape F with ⟨fb, fj, ft⟩; rcases h2 : shape G with ⟨gb, gj, gt⟩
  rw [h1, h2] at hm; dsimp only at hm
  have h1' : fb = gb := by omega
  have h2' : fj = gj := by omega
  have h3' : ft = gt := by omega
  subst h1' h2' h3'; rfl

private theorem mem_ideal_iff_of_associated_toGen {F G : Row 4}
    (hass : Associated (toGen F) (toGen G)) (W : Ideal GeoJets) :
    toGeneric F ∈ W ↔ toGeneric G ∈ W := by
  obtain ⟨u, hu⟩ := hass
  constructor
  · intro hF
    have h1 : toGeneric G = toGeneric F * genToGeo (u : GenJets) := by
      rw [← genToGeo_toGen, ← genToGeo_toGen, ← hu, map_mul]
    rw [h1]; exact W.mul_mem_right _ hF
  · intro hG
    have h1 : toGeneric F = toGeneric G * genToGeo (u⁻¹ : GenJetsˣ) := by
      rw [← genToGeo_toGen, ← genToGeo_toGen, ← hu, ← map_mul, mul_assoc, Units.mul_inv, mul_one]
    rw [h1]; exact W.mul_mem_right _ hG

private theorem atJet_zero_of_orderAt_pos {P : Row 4} {S : Polynomial Geom} {r : ℕ}
    (hr : 1 ≤ r) (hord : OrderAt P S r) : atJet P S = 0 := by
  have hev : ∀ Q : Row 4, atJet Q S = (K1_13.shiftJet Q S).coeff 0 := fun Q => by
    rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
    induction Q using MvPolynomial.induction_on with
    | C c => simp [K1_13.shiftJet, atJet]
    | add p q ihp ihq => simp only [K1_13.shiftJet, atJet, MvPolynomial.eval₂_add, map_add] at ihp ihq ⊢; rw [ihp, ihq]
    | mul_X p i ih =>
      simp only [K1_13.shiftJet, atJet, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
        map_mul, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C, Pi.zero_apply, zero_add] at ih ⊢; rw [ih]
  rw [hev P]; by_contra hne
  have hm := hord 0 (MvPolynomial.mem_support_iff.mpr hne)
  simp at hm; omega

private theorem list_toFinset_sum_le {α : Type*} [DecidableEq α] (ls : List α) (f : α → ℕ) :
    (∑ x ∈ ls.toFinset, f x) ≤ (ls.map f).sum := by
  induction ls with
  | nil => simp
  | cons a tl ih =>
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases ha : a ∈ tl.toFinset
    · rw [Finset.insert_eq_of_mem ha]; omega
    · rw [Finset.sum_insert ha]; omega

private theorem dedup_used_w17_le {Gset : Finset (Row 4)} {ls : List (Row 4)}
    (hG_pw : ∀ G₁ ∈ Gset, ∀ G₂ ∈ Gset, G₁ ≠ G₂ → ¬ Associated (toGen G₁) (toGen G₂))
    (hls_irr : ∀ F ∈ ls, Irreducible F)
    (w17 : Row 4 → ℕ) (hw17_eq : ∀ F G, shape F = shape G → w17 F = w17 G) :
    let Used := Gset.filter fun G => ∃ F ∈ ls, Associated (toGen F) (toGen G)
    (∑ G ∈ Used, w17 G) ≤ (ls.map w17).sum := by
  intro Used
  have hex : ∀ G ∈ Used, ∃ F ∈ ls.toFinset, Associated (toGen F) (toGen G) ∧ w17 F = w17 G := fun G hG => by
    obtain ⟨F, hF, hass⟩ := (Finset.mem_filter.mp hG).2
    exact ⟨F, List.mem_toFinset.mpr hF, hass, hw17_eq F G (shape_eq_of_associated_toGen_r (hls_irr F hF).ne_zero hass)⟩
  let φ : Row 4 → Row 4 := fun G => if h : G ∈ Used then Classical.choose (hex G h) else G
  have hφ_mem : ∀ G ∈ Used, φ G ∈ ls.toFinset := fun G hG => by
    dsimp only [φ]; rw [dite_eq_left hG]; exact (Classical.choose_spec (hex G hG)).1
  have hφ_w : ∀ G ∈ Used, w17 (φ G) = w17 G := fun G hG => by
    dsimp only [φ]; rw [dite_eq_left hG]; exact (Classical.choose_spec (hex G hG)).2.2
  have hφ_inj : Set.InjOn φ Used := fun G₁ h1 G₂ h2 heq => by
    have h1' := Finset.mem_coe.mp h1; have h2' := Finset.mem_coe.mp h2
    by_contra hne
    have ha1 : Associated (toGen (φ G₁)) (toGen G₁) := by
      dsimp only [φ]; rw [dite_eq_left h1']; exact (Classical.choose_spec (hex G₁ h1')).2.1
    have ha2 : Associated (toGen (φ G₂)) (toGen G₂) := by
      dsimp only [φ]; rw [dite_eq_left h2']; exact (Classical.choose_spec (hex G₂ h2')).2.1
    rw [heq] at ha1
    exact hG_pw G₁ (Finset.mem_filter.mp h1').1 G₂ (Finset.mem_filter.mp h2').1 hne (ha1.symm.trans ha2)
  have hsum_img : ∑ G ∈ Used, w17 G = ∑ F ∈ Used.image φ, w17 F := by
    rw [Finset.sum_image hφ_inj]; exact Finset.sum_congr rfl fun G hG => (hφ_w G hG).symm
  have hsub_img : Used.image φ ⊆ ls.toFinset := fun F hF => by
    obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hF; exact hφ_mem G hG
  exact hsum_img.le.trans ((Finset.sum_le_sum_of_subset hsub_img).trans (list_toFinset_sum_le ls w17))

private noncomputable def dedupAssoc : List (Row 4) → List (Row 4)
  | [] => []
  | F :: tl =>
    let rest := dedupAssoc tl
    if ∃ G ∈ rest, Associated (toGen F) (toGen G) then rest else F :: rest

private theorem dedupAssoc_subset (ls : List (Row 4)) : ∀ F ∈ dedupAssoc ls, F ∈ ls := by
  induction ls with
  | nil => simp [dedupAssoc]
  | cons a tl ih =>
    intro F hF; unfold dedupAssoc at hF; dsimp only at hF
    split_ifs at hF
    · exact List.mem_cons_of_mem a (ih F hF)
    · rcases List.mem_cons.mp hF with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (ih F h)

private theorem dedupAssoc_pairwise (ls : List (Row 4)) :
    (dedupAssoc ls).Pairwise fun A B => ¬ Associated (toGen A) (toGen B) := by
  induction ls with
  | nil => simp [dedupAssoc]
  | cons a tl ih =>
    unfold dedupAssoc; dsimp only
    split_ifs with h
    · exact ih
    · push Not at h
      exact List.pairwise_cons.mpr ⟨fun B hB => h B hB, ih⟩

private theorem dedupAssoc_exists (ls : List (Row 4)) :
    ∀ F ∈ ls, ∃ G ∈ dedupAssoc ls, Associated (toGen F) (toGen G) := by
  induction ls with
  | nil => simp
  | cons a tl ih =>
    intro F hF; unfold dedupAssoc; dsimp only
    rcases List.mem_cons.mp hF with rfl | htl
    · split_ifs with h
      · exact h
      · exact ⟨F, List.mem_cons_self, Associated.refl _⟩
    · obtain ⟨G, hG, hass⟩ := ih F htl
      split_ifs
      · exact ⟨G, hG, hass⟩
      · exact ⟨G, List.mem_cons_of_mem a hG, hass⟩

private theorem dedupAssoc_sum_le (ls : List (Row 4)) (f : Row 4 → ℕ) :
    ((dedupAssoc ls).map f).sum ≤ (ls.map f).sum := by
  induction ls with
  | nil => simp [dedupAssoc]
  | cons a tl ih =>
    unfold dedupAssoc; dsimp only
    rw [List.map_cons, List.sum_cons]
    split_ifs
    · omega
    · rw [List.map_cons, List.sum_cons]; omega

private theorem list_pw_map_w17_le_finset {ls : List (Row 4)} {Gset : Finset (Row 4)}
    (hpw : ls.Pairwise fun A B => ¬ Associated (toGen A) (toGen B))
    (hirr : ∀ F ∈ ls, Irreducible F)
    (hcov : ∀ F ∈ ls, ∃ G ∈ Gset, Associated (toGen F) (toGen G)) :
    (ls.map fun F => linWeight 1 7 0 (shape F)).sum ≤ ∑ G ∈ Gset, linWeight 1 7 0 (shape G) := by
  have hnodup : ls.Nodup :=
    hpw.imp fun hne heq => hne (by rw [heq])
  let φ : Row 4 → Row 4 := fun F => if h : F ∈ ls then Classical.choose (hcov F h) else F
  have hφ_mem : ∀ F ∈ ls.toFinset, φ F ∈ Gset := fun F hF => by
    have hFl := List.mem_toFinset.mp hF
    dsimp only [φ]; rw [dite_eq_left hFl]; exact (Classical.choose_spec (hcov F hFl)).1
  have hφ_ass : ∀ F ∈ ls.toFinset, Associated (toGen F) (toGen (φ F)) := fun F hF => by
    have hFl := List.mem_toFinset.mp hF
    dsimp only [φ]; rw [dite_eq_left hFl]; exact (Classical.choose_spec (hcov F hFl)).2
  have hφ_inj : Set.InjOn φ ls.toFinset := fun F₁ h1 F₂ h2 heq => by
    have h1' := List.mem_toFinset.mp (Finset.mem_coe.mp h1)
    have h2' := List.mem_toFinset.mp (Finset.mem_coe.mp h2)
    have hass : Associated (toGen F₁) (toGen F₂) :=
      (hφ_ass F₁ (Finset.mem_coe.mp h1)).trans (heq ▸ (hφ_ass F₂ (Finset.mem_coe.mp h2)).symm)
    by_contra hne
    rcases (List.pairwise_iff_forall_sublist.mp hpw) with _
    have hnot : ¬ Associated (toGen F₁) (toGen F₂) := by
      have aux : ∀ l : List (Row 4), l.Pairwise (fun A B => ¬ Associated (toGen A) (toGen B)) →
          ∀ x ∈ l, ∀ y ∈ l, x ≠ y → ¬ Associated (toGen x) (toGen y) := by
        intro l; induction l with
        | nil => simp
        | cons a tl ih =>
          intro hp x hx y hy hxy
          rw [List.pairwise_cons] at hp
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · exact hp.1 y hy'
          · exact fun h => hp.1 x hx' h.symm
          · exact ih hp.2 x hx' y hy' hxy
      exact aux ls hpw F₁ h1' F₂ h2' hne
    exact hnot hass
  have hsum_eq : (ls.map fun F => linWeight 1 7 0 (shape F)).sum =
      ∑ F ∈ ls.toFinset, linWeight 1 7 0 (shape F) := by
    rw [List.sum_toFinset _ hnodup]
  rw [hsum_eq]
  have hsum_img : ∑ F ∈ ls.toFinset, linWeight 1 7 0 (shape F) =
      ∑ G ∈ ls.toFinset.image φ, linWeight 1 7 0 (shape G) := by
    rw [Finset.sum_image hφ_inj]
    refine Finset.sum_congr rfl fun F hF => ?_
    rw [shape_eq_of_associated_toGen_r (hirr F (List.mem_toFinset.mp hF)).ne_zero (hφ_ass F hF)]
  rw [hsum_img]
  exact Finset.sum_le_sum_of_subset fun G hG => by
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hG; exact hφ_mem F hF

private theorem list_filter_split_sum {α : Type*} (ls : List α) (p : α → Bool) (f : α → ℕ) :
    ((ls.filter p).map f).sum + ((ls.filter fun x => !p x).map f).sum = (ls.map f).sum := by
  induction ls with
  | nil => simp
  | cons a tl ih =>
    cases hp : p a <;> simp only [List.filter_cons, hp, Bool.not_false, Bool.not_true,
      ↓reduceIte, Bool.false_eq_true, List.map_cons, List.sum_cons] <;> omega

/-! ### Section 2: Unified `¬ IsKeptFactor B_230` Rung Factor Bound & `24K@1` Surface Finiteness -/

private theorem isMinimalPrime_intersection_of_height_two {F Q : Row 4}
    (hF : Irreducible F) (hndvd : ¬ F ∣ Q) {W : Ideal GeoJets}
    (hWp : W.IsPrime) (hWht : W.height = 2) (hFW : toGeneric F ∈ W) (hQW : toGeneric Q ∈ W) :
    (intersectionIdeal F Q).IsMinimalPrime W := by
  haveI : W.IsPrime := hWp
  have hle : intersectionIdeal F Q ≤ W := by
    rw [intersectionIdeal, Ideal.span_le]; intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx'
    · exact hFW
    · rw [Set.mem_singleton_iff.mp hx']; exact hQW
  obtain ⟨P, hPmin, hPle⟩ := Ideal.exists_minimalPrimes_le hle
  have hrel : IsRelPrime (toGeneric F) (toGeneric Q) := by
    apply (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors (fun hz => hF.ne_zero
      (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz)))).mpr
    intro r hrf hrq hr
    obtain ⟨a, ha, he⟩ := K1_13_7_2_1.comap_span_prime hr hF.ne_zero hrf
    have had {x : Row 4} (h : r ∣ toGeneric x) : a ∣ x := by
      apply Ideal.mem_span_singleton.mp; rw [← he]; exact Ideal.mem_span_singleton.mpr h
    rcases hF.dvd_iff.mp (had hrf) with hu | hass
    · exact ha.not_isUnit hu
    · exact hndvd (hass.dvd.trans (had hrq))
  have hPht : P.height = 2 :=
    K1_13_6_1_2.pair_height
      (fun hz0 => hF.ne_zero (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz0)))
      hrel hPmin
  have hPeq : P = W := by
    by_contra hne
    have hlt : P < W := lt_of_le_of_ne hPle hne
    haveI : P.IsPrime := hPmin.isPrime
    have hht_lt : P.height < W.height := Ideal.height_strict_mono_of_isPrime hlt
    rw [hPht, hWht] at hht_lt; exact lt_irrefl _ hht_lt
  exact hPeq ▸ hPmin

/-- For ANY irreducible `F : Row 4` with `1 ≤ (shape F).t` and `¬ IsKeptFactor B_24K1 (toGen F)`,
    ALL height-2 `B_24K1`-kept primes containing `F` lie in a finite set `S_F` of card `≤ b * 32160 + b * b`! -/
theorem kept_24K1_surfaces_on_factor_card_le {Γ : Finset K} {s : K → Polynomial K}
    (B_24K1 : Bank4Data Γ s) (h1_box : B_24K1.box = ⟨32160, 13920, 4320⟩) (h1_sh : B_24K1.shift = 1)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (ht1 : 1 ≤ (shape F).t) (ht_lt : (shape F).t < K1.p)
    (hnot1 : ¬ IsKeptFactor B_24K1 (toGen F)) :
    ∃ S_F : Finset (Ideal GeoJets),
      S_F.card ≤ (shape F).b * 32160 + (shape F).b * (shape F).b ∧
      (∀ W ∈ S_F, W.IsPrime ∧ W.height = 2 ∧ IsKeptSurface B_24K1 W) ∧
      ∀ W : Ideal GeoJets, W.IsPrime → W.height = 2 → IsKeptSurface B_24K1 W →
        toGeneric F ∈ W → W ∈ S_F := by
  classical
  obtain ⟨r, k, Q_F, hr, hk, hQ0, hQbox, hndvd, _, _, ⟨u, hu0, huU⟩⟩ :=
    Koala6978.Jet4.Subcase2bSing.exists_bank_cut_of_not_kept B_24K1 F hF_gen hnot1
  have hndvd_row : ¬ F ∣ Q_F := fun ⟨R, hR⟩ => hndvd ⟨toGen R, by rw [hR, map_mul]⟩
  have hsep_ne : separant F ≠ 0 := separant_ne_zero_of_t_pos ht1 ht_lt
  have hndvd_sep : ¬ F ∣ separant F := by
    intro ⟨R, hR⟩
    have hR0 : R ≠ 0 := fun h0 => hsep_ne (by rw [hR, h0, mul_zero])
    have hdeg := MvPolynomial.degreeOf_mul_eq (n := (3 : Fin 4)) hF.ne_zero hR0
    rw [← hR] at hdeg
    have h1 := (Koala6978.Jet4.Subcase2bSing.shape_separant_le (⟨le_rfl, le_rfl, le_rfl⟩ : InBox (shape F) (shape F))).2.2
    dsimp only [shape] at h1 hdeg ht1 ⊢; omega
  let S_F := ((intersectionIdeal F Q_F).minimalPrimesFinset ∪ (intersectionIdeal F (separant F)).minimalPrimesFinset).filter
    fun W => W.IsPrime ∧ W.height = 2 ∧ IsKeptSurface B_24K1 W
  have hS_card : S_F.card ≤ (shape F).b * 32160 + (shape F).b * (shape F).b := by
    have h1 := minPrimes_card_le_mul_b hF ht1 hndvd_row
    have h2 := minPrimes_card_le_mul_b hF ht1 hndvd_sep
    have hQb : (shape Q_F).b ≤ 32160 := by rw [h1_box] at hQbox; exact hQbox.1
    have hsb : (shape (separant F)).b ≤ (shape F).b :=
      (Koala6978.Jet4.Subcase2bSing.shape_separant_le (⟨le_rfl, le_rfl, le_rfl⟩ : InBox (shape F) (shape F))).1.trans (Nat.sub_le _ _)
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add (h1.trans (Nat.mul_le_mul_left _ hQb)) (h2.trans (Nat.mul_le_mul_left _ hsb))))
  refine ⟨S_F, hS_card, fun W hW => (Finset.mem_filter.mp hW).2, fun W hWp hWht hWk hFW => ?_⟩
  refine Finset.mem_filter.mpr ⟨?_, hWp, hWht, hWk⟩
  by_cases hsepW : toGeneric (separant F) ∈ W
  · exact Finset.mem_union_right _ (Ideal.mem_minimalPrimesFinset.mpr
      (isMinimalPrime_intersection_of_height_two hF hndvd_sep hWp hWht hFW hsepW))
  · refine Finset.mem_union_left _ ?_
    haveI : W.IsPrime := hWp
    haveI : (W.comap genToGeo).IsPrime := Ideal.comap_isPrime genToGeo W
    have hht2 : (W.comap genToGeo).height = 2 := by rw [height_comap_genToGeo_eq hWp, hWht]
    have hQgen0 : toGen Q_F ≠ 0 := fun h => hQ0 (toGen_injective (h.trans (map_zero _).symm))
    have hCu : u • toGen (F ^ k * Q_F) = MvPolynomial.C u * (toGen F ^ k * toGen Q_F) := by
      rw [← MvPolynomial.C_mul', map_mul, map_pow]
    have hprod_ne0 : u • toGen (F ^ k * Q_F) ≠ 0 := by
      rw [hCu]
      exact mul_ne_zero (MvPolynomial.C_ne_zero.mpr hu0) (mul_ne_zero (pow_ne_zero k hF_gen.ne_zero) hQgen0)
    have hord_prod : r - B_24K1.shift ≤ orderAtPrimeGen (W.comap genToGeo) (u • toGen (F ^ k * Q_F)) :=
      orderAtPrimeGen_ge_of_mem_symPow _ (r - B_24K1.shift) _ hprod_ne0 (hWk r hr _ huU inferInstance)
    have hord_Cu : orderAtPrimeGen (W.comap genToGeo) (MvPolynomial.C u) = 0 :=
      orderAtPrimeGen_zero_of_not_mem _ (fun h =>
        (Ideal.comap_isPrime genToGeo W).ne_top
          ((W.comap genToGeo).eq_top_of_isUnit_mem h ((isUnit_iff_ne_zero.mpr hu0).map MvPolynomial.C)))
    rw [hCu, orderAtPrimeGen_mul _ hht2 (MvPolynomial.C_ne_zero.mpr hu0) (mul_ne_zero (pow_ne_zero k hF_gen.ne_zero) hQgen0),
      hord_Cu, zero_add, orderAtPrimeGen_mul _ hht2 (pow_ne_zero k hF_gen.ne_zero) hQgen0] at hord_prod
    have hord_pow : ∀ m : ℕ, orderAtPrimeGen (W.comap genToGeo) (toGen F ^ m) = m * orderAtPrimeGen (W.comap genToGeo) (toGen F) := by
      intro m; induction m with
      | zero =>
        simp only [pow_zero, zero_mul]
        exact orderAtPrimeGen_zero_of_not_mem _ (Ideal.comap_isPrime genToGeo W).one_notMem
      | succ m ih =>
        rw [pow_succ, orderAtPrimeGen_mul _ hht2 (pow_ne_zero m hF_gen.ne_zero) hF_gen.ne_zero, ih]; ring
    have hordF1 : orderAtPrimeGen (W.comap genToGeo) (toGen F) ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hpd_eq : MvPolynomial.pderiv (3 : Fin 4) (toGen F) = toGen (separant F) := by
        ext m; simp [toGen, separant, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_map]
      have hsep_gen0 : toGen (separant F) ≠ 0 := fun h => hsep_ne (toGen_injective (h.trans (map_zero _).symm))
      have h1 := orderAtPrimeGen_pderiv_ge (W.comap genToGeo) 3 hF_gen.ne_zero (hpd_eq ▸ hsep_gen0)
      rw [hpd_eq] at h1
      have h0 := orderAtPrimeGen_zero_of_not_mem (W.comap genToGeo) (show toGen (separant F) ∉ W.comap genToGeo by
        simpa only [Ideal.mem_comap, genToGeo_toGen] using hsepW)
      omega
    have hordQ_pos : 1 ≤ orderAtPrimeGen (W.comap genToGeo) (toGen Q_F) := by
      rw [hord_pow k] at hord_prod
      have hkm : k * orderAtPrimeGen (W.comap genToGeo) (toGen F) ≤ k * 1 := Nat.mul_le_mul_left k hordF1
      omega
    have hQW : toGeneric Q_F ∈ W := by
      by_contra hnot
      have h0 := orderAtPrimeGen_zero_of_not_mem (W.comap genToGeo) (show toGen Q_F ∉ W.comap genToGeo by
        simpa only [Ideal.mem_comap, genToGeo_toGen] using hnot)
      omega
    exact Ideal.mem_minimalPrimesFinset.mpr
      (isMinimalPrime_intersection_of_height_two hF hndvd_row hWp hWht hFW hQW)

/-- Unified handler for ANY `1 ≤ t`, `¬ IsKeptFactor B_230` factor `F` on `R1`, `R2`, or `R3`! -/
private theorem nonG230_rung_factor_bound {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_230 B_in B_out : Bank4Data Γ s) (bk_in sh_in Wmax rate bcap jcap : ℕ) {c_out : BJHCap}
    (h230_box : B_230.box = ⟨308, 129, 43⟩) (h230_sh : B_230.shift = 0)
    (hBin_b : B_in.box.b = (bankCap bk_in).1) (hBin_j : B_in.box.j = (bankCap bk_in).2.1)
    (hBin_ch : B_in.box.j ≤ B_in.box.b) (hBin_pos : 1 ≤ B_in.box.b ∧ 1 ≤ B_in.box.j)
    (hBin_cap : B_in.box.b ≤ 35000 ∧ B_in.box.j ≤ 15000)
    (hBin_sym_pos : 0 < B_in.symCount) (hBin_sh : B_in.shift = sh_in)
    (hBin_need_lt : B_in.layerNeed - B_in.shift * B_in.symCount ≤ 400 * B_in.symCount)
    (hBin_weff : ∀ M we b0 j0 t0, checkBankWeff bk_in sh_in M we b0 j0 t0 = true →
      Koala6978.Jet4.Subcase2bBoxUb.checkFactorFailBox4Weff B_in.box.b B_in.box.j B_in.box.t b0 j0 t0 B_in.symCount
        (B_in.layerNeed - B_in.shift * B_in.symCount) M we = true)
    (hBout_b : B_out.box.b = c_out.1) (hBout_j : B_out.box.j = c_out.2.1)
    (hch_out : Chamber3 c_out) (hc_out_t0 : c_out.2.2 = 0)
    (hc_out_pos : 1 ≤ c_out.1 ∧ 1 ≤ c_out.2.1)
    (hc_out_b : c_out.1 ≤ 35000) (hc_out_j : c_out.2.1 ≤ 15000) (hBout_sh : B_out.shift ≤ 100)
    (hWmax_cap : Wmax ≤ 1143)
    (tr : RungNoAncTree) (hnm3 : treeNoMode3 tr = true)
    (htr_ok : checkRungZeroAncTree Wmax rate bk_in sh_in c_out (B_out.shift + 1) false 1 (Wmax - 21) 3 (Wmax / 7) 1 (Wmax / 21) tr = true)
    (hm0_ok : checkTreeMode0InBox Wmax bcap jcap 1 (Wmax - 21) 3 (Wmax / 7) 1 (Wmax / 21) tr = true)
    (hshrunk : ∀ {F₀ : Row 4}, Irreducible F₀ → Irreducible (toGen F₀) → 1 ≤ (shape F₀).t →
      (shape F₀).b ≤ bcap → (shape F₀).j ≤ jcap →
      (∀ r ∈ Finset.Icc 1 B_230.maxOrder, ∀ P ∈ B_230.U r, toGen F₀ ∣ P) →
      ¬ IsKeptFactor B_230 (toGen F₀) →
      (∀ γ ∈ Γ_F, atJet F₀ (extend (s γ)) = 0) →
      (∀ γ ∈ Γ_F, ∀ W : Ideal GeoJets, W.IsPrime → W.height = 2 → IsGeoKeptSurface B_out W → ¬ W ≤ markIdeal (extend (s γ))) →
      Γ_F.card ≤ rate * ((shape F₀).b + 7 * (shape F₀).j))
    {Q_230 : Row 4} (hQ230_ne0 : Q_230 ≠ 0) (hQ230_box : InBox (shape Q_230) ⟨308, 129, 43⟩)
    (hQ230_on : ∀ γ ∈ Γ, atJet Q_230 (extend (s γ)) = 0)
    (BadPairs : Finset (Row 4 × Row 4)) (facs : Finset (Row 4))
    (hBad : ∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000)
    (hfacs_spec : ∀ F₀ ∈ facs, Irreducible F₀ ∧ 1 ≤ (shape F₀).b ∧ F₀ ∣ Q_230)
    (hfacs_cov : ∀ F : Row 4, Irreducible F → Irreducible (toGen F) → 1 ≤ (shape F).t → F ∣ Q_230 →
      ∃ F₀ ∈ facs, Associated (toGen F) (toGen F₀) ∧ (F₀, separant F₀) ∈ BadPairs)
    (hnot_g2 : ∀ γ ∈ Γ_F, γ ∉ GlobalDim2Cont Γ s BadPairs)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (ht1 : 1 ≤ (shape F).t) (hnot230 : ¬ IsKeptFactor B_230 (toGen F))
    (hWle : (shape F).b + 7 * (shape F).j ≤ Wmax)
    (T_in : Finset (Ideal GeoJets))
    (hT_in : ∀ ZP ∈ T_in, ZP.IsPrime ∧ ZP.height = 2 ∧ IsKeptSurface B_in ZP ∧ ¬ IsKeptSurface B_out ZP ∧
      (toGeneric Q_230 ∈ ZP → ∀ g : Row 4, toGeneric g ∈ ZP → toGeneric (separant g) ∉ ZP → Invariant g ZP →
        ∃ pq ∈ BadPairs, intersectionIdeal pq.1 pq.2 ≤ ZP))
    (hcov : ∀ γ ∈ Γ_F, ∃ ZP ∈ T_in, toGeneric F ∈ ZP ∧ ZP ≤ markIdeal (extend (s γ)))
    (hnot_out : ∀ γ ∈ Γ_F, ∀ W : Ideal GeoJets, W.IsPrime → W.height = 2 →
      IsKeptSurface B_out W → ¬ (W ≤ markIdeal (extend (s γ))))
    (hnot_out_geo : ∀ γ ∈ Γ_F, ∀ W : Ideal GeoJets, W.IsPrime → W.height = 2 →
      IsGeoKeptSurface B_out W → ¬ (W ≤ markIdeal (extend (s γ)))) :
    Γ_F.card ≤ rate * ((shape F).b + 7 * (shape F).j) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  have hb1 : 1 ≤ (shape F).b := by omega
  obtain ⟨tb0, tb1, tj0, tj1, tt0, tt1, mode, bk, M, we,
    hb0', hb1', hj0', hj1', ht0', ht1'', htb1_cap, htj1_cap, h3tt1, hmd, hm0_imp, hfail, hcost⟩ :=
    checkRungZeroAncTree_sound_full tr hnm3 1 (Wmax - 21) 3 (Wmax / 7) 1 (Wmax / 21) htr_ok hm0_ok
      (shape F).b (shape F).j (shape F).t ht1 h3t hjt hWle hb1 (by omega) (by omega) (by omega) ht1 (by omega)
  have hfail_run : mode ≠ 0 → 1 ≤ M ∧ 1 ≤ we ∧
      Koala6978.Jet4.Subcase2bBoxUb.checkFactorFailBox4Weff B_in.box.b B_in.box.j B_in.box.t tb0 tj0 tt0 B_in.symCount
        (B_in.layerNeed - B_in.shift * B_in.symCount) M we = true := fun h0 => by
    obtain ⟨_, hM, hwe, hchk⟩ := hfail h0
    exact ⟨hM, hwe, hBin_weff M we tb0 tj0 tt0 hchk⟩
  have hcost_bk : rungZeroAncLeafCost tb1 tj1 tt1 mode bk_in M we c_out (B_out.shift + 1) ≤
      rate * ((shape F).b + 7 * (shape F).j) := by
    by_cases h0 : mode = 0
    · subst h0; exact hcost
    · rw [(hfail h0).1] at hcost; exact hcost
  by_cases hdvd230 : F ∣ Q_230
  · -- Replace `F` with its associated representative `F₀ ∈ facs` (so `(F₀, separant F₀) ∈ BadPairs`)!
    obtain ⟨F₀, hF₀_mem, hass, hsep_bad⟩ := hfacs_cov F hF hF_gen ht1 hdvd230
    have hF₀_sp := hfacs_spec F₀ hF₀_mem
    have hF₀_gen : Irreducible (toGen F₀) := hass.irreducible hF_gen
    have hsh_eq : shape F = shape F₀ := shape_eq_of_associated_toGen_r hF.ne_zero hass
    have hnot230_0 : ¬ IsKeptFactor B_230 (toGen F₀) := fun hk => hnot230 fun r hr P hP =>
      (pow_dvd_pow_of_dvd hass.dvd _).trans (hk r hr P hP)
    have hF₀_box230 : (shape F₀).b ≤ 308 ∧ (shape F₀).j ≤ 129 ∧ (shape F₀).t ≤ 43 := by
      obtain ⟨R, hR⟩ := hF₀_sp.2.2
      by_cases hR0 : R = 0
      · subst hR0; simp at hR; exact absurd hR hQ230_ne0
      · have hmul := shape4_mul_eq (k := GenericField) hF₀_gen.ne_zero
          (fun h => hR0 (toGen_injective (h.trans (map_zero _).symm)))
        rw [← map_mul, ← hR, shape4_toGen, shape4_toGen, shape4_toGen] at hmul
        have h1 := hQ230_box.1; have h2 := hQ230_box.2.1; have h3 := hQ230_box.2.2; dsimp only at h1 h2 h3
        exact ⟨by omega, by omega, by omega⟩
    let T_F := T_in.filter fun ZP => toGeneric F₀ ∈ ZP
    have hTF_q230 : ∀ ZP ∈ T_F, toGeneric Q_230 ∈ ZP := fun ZP hZP => by
      obtain ⟨R, hR⟩ := hF₀_sp.2.2
      rw [hR, ← genToGeo_toGen, map_mul, map_mul, genToGeo_toGen, genToGeo_toGen]
      exact ZP.mul_mem_right _ (Finset.mem_filter.mp hZP).2
    have hcov₀ : ∀ γ ∈ Γ_F, ∃ ZP ∈ T_F, toGeneric F₀ ∈ ZP ∧ ZP ≤ markIdeal (extend (s γ)) := fun γ hγ => by
      obtain ⟨ZP, hZin, hFZ, hZle⟩ := hcov γ hγ
      have hF₀Z : toGeneric F₀ ∈ ZP := (mem_ideal_iff_of_associated_toGen hass ZP).mp hFZ
      exact ⟨ZP, Finset.mem_filter.mpr ⟨hZin, hF₀Z⟩, hF₀Z, hZle⟩
    by_cases hex_ndvd : ∃ r ∈ Finset.Icc 1 B_230.maxOrder, ∃ P ∈ B_230.U r, ¬ toGen F₀ ∣ P
    · -- Branch B1: `∃ P ∈ B_230.U r, ¬ toGen F₀ ∣ P` → `Q_F` vanishes on ALL `γ ∈ Γ`!
      obtain ⟨r, hr, P, hPU, hndvdP⟩ := hex_ndvd
      have hP0 : P ≠ 0 := fun h0 => hndvdP (h0 ▸ dvd_zero _)
      obtain ⟨Q_F, _, hQsupp, ⟨c, hc0, hQgen⟩, hQord⟩ := B_230.hclear r hr P hPU hP0
      have hQF_box : InBox (shape Q_F) ⟨308, 129, 43⟩ := h230_box ▸ inBox_of_support_subset_cols B_230 (hQsupp ▸ B_230.hsupp r hr P hPU)
      have hQF_ndvd : ¬ F₀ ∣ Q_F := fun ⟨R, hR⟩ => by
        have h1 : toGen F₀ ∣ toGen Q_F := ⟨toGen R, by rw [hR, map_mul]⟩
        rw [hQgen] at h1
        have hCu : IsUnit (MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) : GenJets) :=
          (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff (algebraMap (Polynomial Geom) GenericField)
            (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr hc0)).map MvPolynomial.C
        exact hndvdP (hCu.dvd_mul_left.mp h1)
      have hQF_on : ∀ γ ∈ Γ, atJet Q_F (extend (s γ)) = 0 := fun γ hγ =>
        atJet_zero_of_orderAt_pos (Finset.mem_Icc.mp hr).1 (hQord γ hγ)
      have hrun := rung_zeroAnc_factor_bound_77 hm hsub B_in B_out bk_in hBin_b hBin_j hBin_ch hBin_pos hBin_cap
        hBin_sym_pos hBin_need_lt hBout_b hBout_j hch_out hc_out_t0 hc_out_pos hc_out_b hc_out_j hBout_sh
        hQF_box BadPairs hBad hnot_g2 hF₀_sp.1 hF₀_gen hQF_ndvd
        (b0 := tb0) (b1 := tb1) (j0 := tj0) (j1 := tj1) (t0 := tt0) (t1 := tt1)
        ⟨hsh_eq ▸ hb1', hsh_eq ▸ hj1', hsh_eq ▸ ht1''⟩ ⟨hsh_eq ▸ hb0', hsh_eq ▸ hj0', hsh_eq ▸ ht0'⟩
        (hsh_eq ▸ ht1) (by omega) (by omega) (by omega) h3tt1 (by omega) (by omega)
        T_F (fun ZP hZP => let h := hT_in ZP (Finset.mem_filter.mp hZP).1;
          ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun _ => h.2.2.2.2 (hTF_q230 ZP hZP)⟩)
        hcov₀ hnot_out hmd ⟨fun _ => hQF_on, fun _ => Or.inl hQF_on⟩ hfail_run
      exact hrun.trans hcost_bk
    · -- Branch B2: `∀ r ∈ Icc 1 B_230.maxOrder, ∀ P ∈ B_230.U r, toGen F₀ ∣ P`!
      push Not at hex_ndvd
      by_cases hm0 : mode = 0
      · have hcap_0 := hm0_imp hm0 (hsh_eq ▸ hF₀_box230.1) (hsh_eq ▸ hF₀_box230.2.1) (hsh_eq ▸ hF₀_box230.2.2)
        have hon₀ : ∀ γ ∈ Γ_F, atJet F₀ (extend (s γ)) = 0 := fun γ hγ => by
          obtain ⟨ZP, _, hF₀Z, hZle⟩ := hcov₀ γ hγ; exact K1_13_6_1.mem_markIdeal.mp (hZle hF₀Z)
        have hres := hshrunk hF₀_sp.1 hF₀_gen (hsh_eq ▸ ht1) (hsh_eq ▸ hcap_0.1) (hsh_eq ▸ hcap_0.2)
          hex_ndvd hnot230_0 hon₀ hnot_out_geo
        rwa [← hsh_eq] at hres
      · obtain ⟨Q_F, hQF_ndvd, hQF_b, hQF_j, hQF_ord⟩ := exists_cut_of_not_kept_bank B_230 hF₀_gen hnot230_0
        rw [h230_box] at hQF_b hQF_j; dsimp only at hQF_b hQF_j; rw [h230_sh] at hQF_ord
        have hQF_t : (shape Q_F).t ≤ 43 := by
          have h3 := shape4_three_t_le_j (toGen Q_F); rw [shape4_toGen] at h3; omega
        have hQF_reg : ∀ γ ∈ Γ, atJet (separant F₀) (extend (s γ)) ≠ 0 → atJet Q_F (extend (s γ)) = 0 :=
          fun γ hγ hs => atJet_zero_of_orderAt_pos le_rfl (hQF_ord γ hγ hs)
        have hrun := rung_zeroAnc_factor_bound_77 hm hsub B_in B_out bk_in hBin_b hBin_j hBin_ch hBin_pos hBin_cap
          hBin_sym_pos hBin_need_lt hBout_b hBout_j hch_out hc_out_t0 hc_out_pos hc_out_b hc_out_j hBout_sh
          (⟨hQF_b, hQF_j, hQF_t⟩ : InBox (shape Q_F) ⟨308, 129, 43⟩)
          BadPairs hBad hnot_g2 hF₀_sp.1 hF₀_gen hQF_ndvd
          (b0 := tb0) (b1 := tb1) (j0 := tj0) (j1 := tj1) (t0 := tt0) (t1 := tt1)
          ⟨hsh_eq ▸ hb1', hsh_eq ▸ hj1', hsh_eq ▸ ht1''⟩ ⟨hsh_eq ▸ hb0', hsh_eq ▸ hj0', hsh_eq ▸ ht0'⟩
          (hsh_eq ▸ ht1) (by omega) (by omega) (by omega) h3tt1 (by omega) (by omega)
          T_F (fun ZP hZP => let h := hT_in ZP (Finset.mem_filter.mp hZP).1;
            ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun _ => h.2.2.2.2 (hTF_q230 ZP hZP)⟩)
          hcov₀ hnot_out hmd ⟨fun h0 => absurd h0 hm0, fun _ => Or.inr ⟨hsep_bad, hQF_reg⟩⟩ hfail_run
        exact hrun.trans hcost_bk
  · -- Branch A: `¬ F ∣ Q_230` — call `rung_zeroAnc_factor_bound_77` directly with `Q_230`!
    have hrun := rung_zeroAnc_factor_bound_77 hm hsub B_in B_out bk_in hBin_b hBin_j hBin_ch hBin_pos hBin_cap
      hBin_sym_pos hBin_need_lt hBout_b hBout_j hch_out hc_out_t0 hc_out_pos hc_out_b hc_out_j hBout_sh
      hQ230_box BadPairs hBad hnot_g2 hF hF_gen hdvd230
      (b0 := tb0) (b1 := tb1) (j0 := tj0) (j1 := tj1) (t0 := tt0) (t1 := tt1)
      ⟨hb1', hj1', ht1''⟩ ⟨hb0', hj0', ht0'⟩ ht1 (by omega) (by omega) (by omega) h3tt1 (by omega) (by omega)
      T_in hT_in hcov hnot_out hmd ⟨fun _ => hQ230_on, fun _ => Or.inl hQ230_on⟩ hfail_run
    exact hrun.trans hcost_bk

/-! ### Section 3: Rung 1 Dispatcher (`T_8K60 → T_8K30`) -/

private theorem card_le_list_sum_biUnion {α β : Type*} [DecidableEq β]
    (ls : List α) (S : Finset β) (f : α → Finset β)
    (hcov : ∀ x ∈ S, ∃ a ∈ ls, x ∈ f a) :
    S.card ≤ (ls.map fun a => (f a).card).sum := by
  have hsub : S ⊆ ls.toFinset.biUnion f := fun x hx => by
    obtain ⟨a, ha, hfa⟩ := hcov x hx
    exact Finset.mem_biUnion.mpr ⟨a, List.mem_toFinset.mpr ha, hfa⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans (list_toFinset_sum_le ls fun a => (f a).card))

private theorem list_sum_le_of_forall {α : Type*} (ls : List α) (f g : α → ℕ)
    (h : ∀ x ∈ ls, f x ≤ g x) : (ls.map f).sum ≤ (ls.map g).sum := by
  induction ls with
  | nil => simp
  | cons a tl ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem a hx))

private theorem list_map_mul_sum {α : Type*} (ls : List α) (c : ℕ) (f : α → ℕ) :
    (ls.map fun x => c * f x).sum = c * (ls.map f).sum := by
  induction ls with
  | nil => simp
  | cons a tl ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, mul_add]

private theorem list_map_add_sum {α : Type*} (ls : List α) (f g : α → ℕ) :
    (ls.map fun x => f x + g x).sum = (ls.map f).sum + (ls.map g).sum := by
  induction ls with
  | nil => simp
  | cons a tl ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]; omega

private theorem list_sum_filter_ite {α : Type*} (ls : List α) (p : α → Bool) (f : α → ℕ) :
    (ls.map fun x => if p x then f x else 0).sum = ((ls.filter p).map f).sum := by
  induction ls with
  | nil => simp
  | cons a tl ih =>
    cases hp : p a <;> simp only [List.map_cons, List.sum_cons, List.filter_cons, hp,
      ↓reduceIte, Bool.false_eq_true, zero_add, ih]

theorem rung1_dispatch_76 {w_msg : I → K} {Γ Γ_R1 : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_R1 ⊆ Γ)
    (B_230 B_PR0 B_8K60 B_8K30 : Bank4Data Γ s)
    (h230_box : B_230.box = ⟨308, 129, 43⟩) (h230_sym : B_230.symCount = 16136054)
    (h230_need : B_230.layerNeed = 10544360) (h230_sh : B_230.shift = 0)
    (hPR_box : B_PR0.box = ⟨4024, 1679, 500⟩) (hPR_sym : B_PR0.symCount = 427286700047)
    (hPR_need : B_PR0.layerNeed = pr714LayerNeed77) (hPR_sh : B_PR0.shift = 0)
    (h60_box : B_8K60.box = ⟨10667, 4667, 1390⟩) (h60_cols : B_8K60.cols = jetColumns8000)
    (h60_sym : B_8K60.symCount = symCount8000) (h60_need : B_8K60.layerNeed = layerNeed8000) (h60_sh : B_8K60.shift = 60)
    (h30_box : B_8K30.box = ⟨10667, 4667, 1390⟩) (h30_sym : B_8K30.symCount = symCount8000)
    (h30_need : B_8K30.layerNeed = layerNeed8000) (h30_sh : B_8K30.shift = 30)
    {Q_230 : Row 4} (hQ230_ne0 : Q_230 ≠ 0) (hQ230_box : InBox (shape Q_230) ⟨308, 129, 43⟩)
    (hQ230_on : ∀ γ ∈ Γ, atJet Q_230 (extend (s γ)) = 0)
    (BadPairs : Finset (Row 4 × Row 4)) (facs : Finset (Row 4))
    (hBad : ∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000)
    (hfacs_spec : ∀ F₀ ∈ facs, Irreducible F₀ ∧ 1 ≤ (shape F₀).b ∧ F₀ ∣ Q_230)
    (hfacs_cov : ∀ F : Row 4, Irreducible F → Irreducible (toGen F) → 1 ≤ (shape F).t → F ∣ Q_230 →
      ∃ F₀ ∈ facs, Associated (toGen F) (toGen F₀) ∧ (F₀, separant F₀) ∈ BadPairs)
    (hnot_g2 : ∀ γ ∈ Γ_R1, γ ∉ GlobalDim2Cont Γ s BadPairs)
    (K_fac : List (Row 4))
    (hK_irr : ∀ F ∈ K_fac, Irreducible F ∧ Irreducible (toGen F))
    (hK_pw : K_fac.Pairwise fun A B => ¬ Associated (toGen A) (toGen B))
    (hK_kept : ∀ F ∈ K_fac, IsKeptFactor B_8K60 (toGen F))
    (hnot_K : ∀ γ ∈ Γ_R1, ∀ F ∈ K_fac, atJet F (extend (s γ)) ≠ 0)
    (hnot_PR : ∀ γ ∈ Γ_R1, ∀ F : Row 4, Irreducible F → Irreducible (toGen F) →
      1 ≤ (shape F).t → IsKeptFactor B_PR0 (toGen F) → atJet F (extend (s γ)) ≠ 0)
    (G230_np : Finset (Row 4))
    (hG230_np_cov : ∀ F : Row 4, Irreducible F → Irreducible (toGen F) → 1 ≤ (shape F).t →
      IsKeptFactor B_230 (toGen F) → isPers24BShape2b (shape F).b (shape F).j (shape F).t = false →
      ∃ G ∈ G230_np, Associated (toGen F) (toGen G))
    (T_R1 : Finset (Ideal GeoJets))
    (hT_R1 : ∀ ZP ∈ T_R1, ZP.IsPrime ∧ ZP.height = 2 ∧ IsKeptSurface B_8K60 ZP ∧ ¬ IsKeptSurface B_8K30 ZP ∧
      (toGeneric Q_230 ∈ ZP → ∀ g : Row 4, toGeneric g ∈ ZP → toGeneric (separant g) ∉ ZP → Invariant g ZP →
        ∃ pq ∈ BadPairs, intersectionIdeal pq.1 pq.2 ≤ ZP))
    (hcov_R1 : ∀ γ ∈ Γ_R1, ∃ ZP ∈ T_R1, ZP ≤ markIdeal (extend (s γ)))
    (hnot_30 : ∀ γ ∈ Γ_R1, ∀ W : Ideal GeoJets, W.IsPrime → W.height = 2 →
      IsKeptSurface B_8K30 W → ¬ W ≤ markIdeal (extend (s γ))) :
    Γ_R1.card + 248000000000 * (K_fac.map fun F => linWeight 1 7 0 (shape F)).sum ≤
      141732000000000 + 33000000000 * ∑ G ∈ G230_np, linWeight 1 7 0 (shape G) := by
  classical
  have hnot_30_geo : ∀ γ ∈ Γ_R1, ∀ W : Ideal GeoJets, W.IsPrime → W.height = 2 →
      IsGeoKeptSurface B_8K30 W → ¬ W ≤ markIdeal (extend (s γ)) := fun γ hγ W hWp hWht hgeo =>
    hnot_30 γ hγ W hWp hWht (isKeptSurface_of_geoKept_univ B_8K30
      (by rw [h30_box]; decide) (by rw [h30_sh, h30_sym, h30_need]; decide) hWp hWht hgeo)
  obtain ⟨fs, hfs_irr, hfs_sum, hfs_cov⟩ := w17_extract_8K60_with_factors B_8K60
    h60_box h60_cols h60_sym h60_need h60_sh T_R1 (fun ZP hZ => let h := hT_R1 ZP hZ; ⟨h.1, h.2.1, h.2.2.1⟩)
    K_fac hK_irr hK_pw hK_kept
  let fs_nd := dedupAssoc fs
  have hnd_sub := dedupAssoc_subset fs
  have hnd_pw := dedupAssoc_pairwise fs
  have hnd_irr : ∀ F ∈ fs_nd, Irreducible F ∧ Irreducible (toGen F) := fun F hF => hfs_irr F (hnd_sub F hF)
  have hnd_sum : (fs_nd.map fun F => linWeight 1 7 0 (shape F)).sum +
      2 * (K_fac.map fun F => linWeight 1 7 0 (shape F)).sum ≤ 1143 := by
    have h1 : (fs_nd.map fun F => linWeight 1 7 0 (shape F)).sum ≤ (fs.map fun F => linWeight 1 7 0 (shape F)).sum :=
      dedupAssoc_sum_le fs (fun F => linWeight 1 7 0 (shape F))
    change (fs.map fun F => linWeight 1 7 0 (shape F)).sum +
      2 * (K_fac.map fun F => linWeight 1 7 0 (shape F)).sum ≤ 1143 at hfs_sum
    omega
  let Γ_of : Row 4 → Finset K := fun F =>
    Γ_R1.filter fun γ => ∃ ZP ∈ T_R1, toGeneric F ∈ ZP ∧ ZP ≤ markIdeal (extend (s γ))
  have hcov_nd : ∀ γ ∈ Γ_R1, ∃ F ∈ fs_nd, γ ∈ Γ_of F := fun γ hγ => by
    obtain ⟨ZP, hZT, hZle⟩ := hcov_R1 γ hγ
    rcases hfs_cov ZP hZT with ⟨F, hFK, hFZ⟩ | ⟨F, hFfs, hFZ⟩
    · exfalso; exact hnot_K γ hγ F hFK (K1_13_6_1.mem_markIdeal.mp (hZle hFZ))
    · obtain ⟨F', hF'nd, hass⟩ := dedupAssoc_exists fs F hFfs
      exact ⟨F', hF'nd, Finset.mem_filter.mpr ⟨hγ, ZP, hZT, (mem_ideal_iff_of_associated_toGen hass ZP).mp hFZ, hZle⟩⟩
  let isNp : Row 4 → Bool := fun F =>
    decide (1 ≤ (shape F).t ∧ IsKeptFactor B_230 (toGen F) ∧ isPers24BShape2b (shape F).b (shape F).j (shape F).t = false)
  have hper_F : ∀ F ∈ fs_nd, (Γ_of F).card ≤
      124000000000 * linWeight 1 7 0 (shape F) +
      if isNp F then 33000000000 * linWeight 1 7 0 (shape F) else 0 := by
    intro F hFnd
    have hF_ir := hnd_irr F hFnd
    have hFsub : Γ_of F ⊆ Γ := (Finset.filter_subset _ _).trans hsub
    have hFon : ∀ γ ∈ Γ_of F, atJet F (extend (s γ)) = 0 := fun γ hγ => by
      obtain ⟨_, ZP, _, hFZ, hZle⟩ := Finset.mem_filter.mp hγ
      exact K1_13_6_1.mem_markIdeal.mp (hZle hFZ)
    have hw_eq : linWeight 1 7 0 (shape F) = (shape F).b + 7 * (shape F).j := by
      unfold linWeight; simp
    have hFW : (shape F).b + 7 * (shape F).j ≤ 1143 := by
      have h1 : linWeight 1 7 0 (shape F) ≤ (fs_nd.map fun G => linWeight 1 7 0 (shape G)).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨F, hFnd, rfl⟩)
      rw [hw_eq] at h1; omega
    by_cases ht0 : (shape F).t = 0
    · by_cases hd2 : F.degreeOf 2 = 0
      · have h1 := row2_factor_bound_77 hm hFsub hF_ir.1 hF_ir.2 ht0 hd2 hFW hFon
        rw [hw_eq]; omega
      · obtain ⟨Γ_k, hksub, hcard, hcovk⟩ := row3_R1_bound_77 hm hFsub B_8K30
          (by rw [h30_box]) (by rw [h30_box]) h30_sh hF_ir.1 hF_ir.2 ht0 (by omega) hFW hFon
        have hemp : Γ_k = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro γ hγ
          obtain ⟨W, hWp, hWht, hWgeo, hWle⟩ := hcovk γ hγ
          exact hnot_30_geo γ (Finset.mem_filter.mp (hksub hγ)).1 W hWp hWht hWgeo hWle
        rw [hemp, Finset.sdiff_empty] at hcard
        rw [hw_eq]; omega
    · have ht1 : 1 ≤ (shape F).t := by omega
      by_cases hPR : IsKeptFactor B_PR0 (toGen F)
      · have hemp : Γ_of F = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro γ hγ
          exact hnot_PR γ (Finset.mem_filter.mp hγ).1 F hF_ir.1 hF_ir.2 ht1 hPR (hFon γ hγ)
        rw [hemp, Finset.card_empty]; exact Nat.zero_le _
      · by_cases h230 : IsKeptFactor B_230 (toGen F)
        · by_cases hpers : isPers24BShape2b (shape F).b (shape F).j (shape F).t = true
          · obtain ⟨Γ_k, S_k, hksub, hcard, hS, hcovk⟩ := g230_dispatch_pnp_R1 hm hFsub B_PR0 B_8K30
              hPR_box hPR_sym hPR_need hPR_sh h30_box h30_sh hF_ir.1 hF_ir.2 ht1 hpers hPR hFon
            have hemp : Γ_k = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]; intro γ hγ
              obtain ⟨W, hWS, hWle⟩ := hcovk γ hγ
              have hW := hS W hWS
              exact hnot_30_geo γ (Finset.mem_filter.mp (hksub hγ)).1 W hW.1 hW.2.1 hW.2.2 hWle
            rw [hemp, Finset.sdiff_empty] at hcard
            rw [hw_eq]; omega
          · have hnp : isPers24BShape2b (shape F).b (shape F).j (shape F).t = false := by
              cases h : isPers24BShape2b (shape F).b (shape F).j (shape F).t <;> simp_all
            have hisNp : isNp F = true := by simp [isNp, ht1, h230, hnp]
            obtain ⟨Γ_k, S_k, hksub, hcard, hS, hcovk⟩ := g230_dispatch_np_R1 hm hFsub B_230 B_PR0 B_8K30
              h230_box h230_sym h230_need h230_sh hPR_box hPR_sym hPR_need hPR_sh h30_box h30_sh
              hF_ir.1 hF_ir.2 ht1 h230 hnp hPR hFon
            have hemp : Γ_k = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]; intro γ hγ
              obtain ⟨W, hWS, hWle⟩ := hcovk γ hγ
              have hW := hS W hWS
              exact hnot_30_geo γ (Finset.mem_filter.mp (hksub hγ)).1 W hW.1 hW.2.1 hW.2.2 hWle
            rw [hemp, Finset.sdiff_empty] at hcard
            rw [hisNp, ite_eq_left rfl, hw_eq]; omega
        · have hng := nonG230_rung_factor_bound hm hFsub B_230 B_8K60 B_8K30 1 60 1143 124000000000 281 83
            (c_out := (10667, 4667, 0)) h230_box h230_sh
            (by rw [h60_box]; rfl) (by rw [h60_box]; rfl) (by rw [h60_box]; decide)
            (by rw [h60_box]; decide) (by rw [h60_box]; decide)
            (by rw [h60_sym]; decide) h60_sh (by rw [h60_need, h60_sh, h60_sym]; decide)
            (fun M we b0 j0 t0 h => by rw [h60_box, h60_sym, h60_need, h60_sh]; exact h)
            (by rw [h30_box]) (by rw [h30_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩
            (by decide) (by decide) (by rw [h30_sh]; decide) le_rfl
            treeR1_zeroAnc treeR1_noMode3 (by rw [h30_sh]; exact treeR1_zeroAnc_ok) treeR1_mode0_inBox
            (fun {F₀} hF₀ hF₀g ht1' hb' hj' hall' hnot' hon' hno' =>
              shrunk_m0_R1_bound_76 hm hFsub B_230 B_8K30 h230_box h230_sh h30_box h30_sh
                hF₀ hF₀g ht1' hb' hj' hall' hnot' hon' hno')
            hQ230_ne0 hQ230_box hQ230_on BadPairs facs hBad hfacs_spec hfacs_cov
            (fun γ hγ => hnot_g2 γ (Finset.mem_filter.mp hγ).1)
            hF_ir.1 hF_ir.2 ht1 h230 hFW T_R1 hT_R1
            (fun γ hγ => (Finset.mem_filter.mp hγ).2)
            (fun γ hγ => hnot_30 γ (Finset.mem_filter.mp hγ).1)
            (fun γ hγ => hnot_30_geo γ (Finset.mem_filter.mp hγ).1)
          rw [hw_eq]; omega
  have hcard_le : Γ_R1.card ≤
      124000000000 * (fs_nd.map fun F => linWeight 1 7 0 (shape F)).sum +
      33000000000 * ((fs_nd.filter isNp).map fun F => linWeight 1 7 0 (shape F)).sum := by
    calc Γ_R1.card ≤ (fs_nd.map fun F => (Γ_of F).card).sum := card_le_list_sum_biUnion fs_nd Γ_R1 Γ_of hcov_nd
      _ ≤ (fs_nd.map fun F => 124000000000 * linWeight 1 7 0 (shape F) +
            if isNp F then 33000000000 * linWeight 1 7 0 (shape F) else 0).sum := list_sum_le_of_forall fs_nd _ _ hper_F
      _ = 124000000000 * (fs_nd.map fun F => linWeight 1 7 0 (shape F)).sum +
          33000000000 * ((fs_nd.filter isNp).map fun F => linWeight 1 7 0 (shape F)).sum := by
        rw [list_map_add_sum, list_map_mul_sum, list_sum_filter_ite, list_map_mul_sum]
  have hnp_le : ((fs_nd.filter isNp).map fun F => linWeight 1 7 0 (shape F)).sum ≤
      ∑ G ∈ G230_np, linWeight 1 7 0 (shape G) :=
    list_pw_map_w17_le_finset (hnd_pw.filter isNp)
      (fun F hF => (hnd_irr F (List.mem_filter.mp hF).1).1)
      (fun F hF => by
        have hf := List.mem_filter.mp hF
        have hsp : 1 ≤ (shape F).t ∧ IsKeptFactor B_230 (toGen F) ∧ isPers24BShape2b (shape F).b (shape F).j (shape F).t = false := by
          simpa [isNp] using hf.2
        exact hG230_np_cov F (hnd_irr F hf.1).1 (hnd_irr F hf.1).2 hsp.1 hsp.2.1 hsp.2.2)
  have h124 : 124000000000 * (fs_nd.map fun F => linWeight 1 7 0 (shape F)).sum +
      248000000000 * (K_fac.map fun F => linWeight 1 7 0 (shape F)).sum ≤ 141732000000000 := by
    have hmul := Nat.mul_le_mul_left 124000000000 hnd_sum
    have : 124000000000 * 1143 = 141732000000000 := by norm_num
    omega
  have h33 := Nat.mul_le_mul_left 33000000000 hnp_le
  omega

/-! ### Section 4: Rung 2 Dispatcher (`T_8K30 → T_24K22`) -/

theorem rung2_dispatch_76 {w_msg : I → K} {Γ Γ_R2 : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_R2 ⊆ Γ)
    (B_230 B_PR0 B_8K0 B_8K60 B_8K30 B_24K22 : Bank4Data Γ s)
    (h230_box : B_230.box = ⟨308, 129, 43⟩) (h230_sym : B_230.symCount = 16136054)
    (h230_need : B_230.layerNeed = 10544360) (h230_sh : B_230.shift = 0)
    (hPR_box : B_PR0.box = ⟨4024, 1679, 500⟩) (hPR_sym : B_PR0.symCount = 427286700047)
    (hPR_need : B_PR0.layerNeed = pr714LayerNeed77) (hPR_sh : B_PR0.shift = 0)
    (h80_box : B_8K0.box = ⟨10667, 4667, 1390⟩) (h80_sym : B_8K0.symCount = symCount8000)
    (h80_need : B_8K0.layerNeed = layerNeed8000) (h80_sh : B_8K0.shift = 0)
    (h60_box : B_8K60.box = ⟨10667, 4667, 1390⟩) (h60_sym : B_8K60.symCount = symCount8000)
    (h60_need : B_8K60.layerNeed = layerNeed8000) (h60_sh : B_8K60.shift = 60)
    (h30_box : B_8K30.box = ⟨10667, 4667, 1390⟩) (h30_cols : B_8K30.cols = jetColumns8000)
    (h30_sym : B_8K30.symCount = symCount8000) (h30_need : B_8K30.layerNeed = layerNeed8000) (h30_sh : B_8K30.shift = 30)
    (h22_box : B_24K22.box = ⟨32160, 13920, 4320⟩) (h22_sym : B_24K22.symCount = symCount24000)
    (h22_need : B_24K22.layerNeed = layerNeed24000_6976) (h22_sh : B_24K22.shift = 22)
    {Q_230 : Row 4} (hQ230_ne0 : Q_230 ≠ 0) (hQ230_box : InBox (shape Q_230) ⟨308, 129, 43⟩)
    (hQ230_on : ∀ γ ∈ Γ, atJet Q_230 (extend (s γ)) = 0)
    (BadPairs : Finset (Row 4 × Row 4)) (facs : Finset (Row 4))
    (hBad : ∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000)
    (hfacs_spec : ∀ F₀ ∈ facs, Irreducible F₀ ∧ 1 ≤ (shape F₀).b ∧ F₀ ∣ Q_230)
    (hfacs_cov : ∀ F : Row 4, Irreducible F → Irreducible (toGen F) → 1 ≤ (shape F).t → F ∣ Q_230 →
      ∃ F₀ ∈ facs, Associated (toGen F) (toGen F₀) ∧ (F₀, separant F₀) ∈ BadPairs)
    (hPR_pair : ∀ F : Row 4, Irreducible F → Irreducible (toGen F) → 1 ≤ (shape F).t →
      IsKeptFactor B_230 (toGen F) → ¬ IsKeptFactor B_PR0 (toGen F) →
      ∃ F₀ Q_PR : Row 4, Associated (toGen F) (toGen F₀) ∧ Irreducible F₀ ∧
        (F₀, Q_PR) ∈ BadPairs ∧ (shape Q_PR).b ≤ 4024 ∧ (shape Q_PR).j ≤ 1679 ∧
        ∀ γ ∈ Γ, atJet (separant F₀) (extend (s γ)) ≠ 0 → OrderAt Q_PR (extend (s γ)) 1)
    (hnot_g2 : ∀ γ ∈ Γ_R2, γ ∉ GlobalDim2Cont Γ s BadPairs)
    (P8k30_rem : List (Row 4))
    (hP30_irr : ∀ F ∈ P8k30_rem, Irreducible F ∧ Irreducible (toGen F))
    (hP30_pw : P8k30_rem.Pairwise fun A B => ¬ Associated (toGen A) (toGen B))
    (hP30_kept : ∀ F ∈ P8k30_rem, IsKeptFactor B_8K30 (toGen F))
    (hnot_P30 : ∀ γ ∈ Γ_R2, ∀ F ∈ P8k30_rem, atJet F (extend (s γ)) ≠ 0)
    (hnot_PR : ∀ γ ∈ Γ_R2, ∀ F : Row 4, Irreducible F → Irreducible (toGen F) →
      1 ≤ (shape F).t → IsKeptFactor B_PR0 (toGen F) → atJet F (extend (s γ)) ≠ 0)
    (hnot_30_fac : ∀ γ ∈ Γ_R2, ∀ F : Row 4, Irreducible F → Irreducible (toGen F) →
      1 ≤ (shape F).t → IsKeptFactor B_8K30 (toGen F) → atJet F (extend (s γ)) ≠ 0)
    (P60_G230 : Finset (Row 4))
    (hP60_cov : ∀ F : Row 4, Irreducible F → Irreducible (toGen F) → 1 ≤ (shape F).t →
      IsKeptFactor B_230 (toGen F) → IsKeptFactor B_8K60 (toGen F) →
      ¬ IsKeptFactor B_PR0 (toGen F) → ¬ IsKeptFactor B_8K30 (toGen F) →
      ∃ G ∈ P60_G230, Associated (toGen F) (toGen G))
    (T_R2 : Finset (Ideal GeoJets))
    (hT_R2 : ∀ ZP ∈ T_R2, ZP.IsPrime ∧ ZP.height = 2 ∧ IsKeptSurface B_8K30 ZP ∧ ¬ IsKeptSurface B_24K22 ZP ∧
      (toGeneric Q_230 ∈ ZP → ∀ g : Row 4, toGeneric g ∈ ZP → toGeneric (separant g) ∉ ZP → Invariant g ZP →
        ∃ pq ∈ BadPairs, intersectionIdeal pq.1 pq.2 ≤ ZP))
    (hcov_R2 : ∀ γ ∈ Γ_R2, ∃ ZP ∈ T_R2, ZP ≤ markIdeal (extend (s γ)))
    (hnot_22 : ∀ γ ∈ Γ_R2, ∀ W : Ideal GeoJets, W.IsPrime → W.height = 2 →
      IsKeptSurface B_24K22 W → ¬ W ≤ markIdeal (extend (s γ))) :
    Γ_R2.card + 438000000000 * (P8k30_rem.map fun F => linWeight 1 7 0 (shape F)).sum ≤
      167754000000000 + 121000000000 * ∑ G ∈ P60_G230, linWeight 1 7 0 (shape G) := by
  classical
  have hnot_22_geo : ∀ γ ∈ Γ_R2, ∀ W : Ideal GeoJets, W.IsPrime → W.height = 2 →
      IsGeoKeptSurface B_24K22 W → ¬ W ≤ markIdeal (extend (s γ)) := fun γ hγ W hWp hWht hgeo =>
    hnot_22 γ hγ W hWp hWht (isKeptSurface_of_geoKept_univ B_24K22
      (by rw [h22_box]; decide) (by rw [h22_sh, h22_sym, h22_need]; decide) hWp hWht hgeo)
  obtain ⟨fs, hfs_irr, hfs_sum, hfs_cov⟩ := w17_extract_8K30_with_factors B_8K30
    h30_box h30_cols h30_sym h30_need h30_sh T_R2 (fun ZP hZ => let h := hT_R2 ZP hZ; ⟨h.1, h.2.1, h.2.2.1⟩)
    P8k30_rem hP30_irr hP30_pw hP30_kept
  let fs_nd := dedupAssoc fs
  have hnd_sub := dedupAssoc_subset fs
  have hnd_pw := dedupAssoc_pairwise fs
  have hnd_irr : ∀ F ∈ fs_nd, Irreducible F ∧ Irreducible (toGen F) := fun F hF => hfs_irr F (hnd_sub F hF)
  have hnd_sum : (fs_nd.map fun F => linWeight 1 7 0 (shape F)).sum +
      2 * (P8k30_rem.map fun F => linWeight 1 7 0 (shape F)).sum ≤ 766 := by
    have h1 : (fs_nd.map fun F => linWeight 1 7 0 (shape F)).sum ≤ (fs.map fun F => linWeight 1 7 0 (shape F)).sum :=
      dedupAssoc_sum_le fs (fun F => linWeight 1 7 0 (shape F))
    change (fs.map fun F => linWeight 1 7 0 (shape F)).sum +
      2 * (P8k30_rem.map fun F => linWeight 1 7 0 (shape F)).sum ≤ 766 at hfs_sum
    omega
  let Γ_of : Row 4 → Finset K := fun F =>
    Γ_R2.filter fun γ => ∃ ZP ∈ T_R2, toGeneric F ∈ ZP ∧ ZP ≤ markIdeal (extend (s γ))
  have hcov_nd : ∀ γ ∈ Γ_R2, ∃ F ∈ fs_nd, γ ∈ Γ_of F := fun γ hγ => by
    obtain ⟨ZP, hZT, hZle⟩ := hcov_R2 γ hγ
    rcases hfs_cov ZP hZT with ⟨F, hFK, hFZ⟩ | ⟨F, hFfs, hFZ⟩
    · exfalso; exact hnot_P30 γ hγ F hFK (K1_13_6_1.mem_markIdeal.mp (hZle hFZ))
    · obtain ⟨F', hF'nd, hass⟩ := dedupAssoc_exists fs F hFfs
      exact ⟨F', hF'nd, Finset.mem_filter.mpr ⟨hγ, ZP, hZT, (mem_ideal_iff_of_associated_toGen hass ZP).mp hFZ, hZle⟩⟩
  let isP60g : Row 4 → Bool := fun F =>
    decide (1 ≤ (shape F).t ∧ IsKeptFactor B_230 (toGen F) ∧ IsKeptFactor B_8K60 (toGen F) ∧
      ¬ IsKeptFactor B_PR0 (toGen F) ∧ ¬ IsKeptFactor B_8K30 (toGen F))
  have hper_F : ∀ F ∈ fs_nd, (Γ_of F).card ≤
      219000000000 * linWeight 1 7 0 (shape F) +
      if isP60g F then 121000000000 * linWeight 1 7 0 (shape F) else 0 := by
    intro F hFnd
    have hF_ir := hnd_irr F hFnd
    have hFsub : Γ_of F ⊆ Γ := (Finset.filter_subset _ _).trans hsub
    have hFon : ∀ γ ∈ Γ_of F, atJet F (extend (s γ)) = 0 := fun γ hγ => by
      obtain ⟨_, ZP, _, hFZ, hZle⟩ := Finset.mem_filter.mp hγ
      exact K1_13_6_1.mem_markIdeal.mp (hZle hFZ)
    have hw_eq : linWeight 1 7 0 (shape F) = (shape F).b + 7 * (shape F).j := by
      unfold linWeight; simp
    have hFW : (shape F).b + 7 * (shape F).j ≤ 766 := by
      have h1 : linWeight 1 7 0 (shape F) ≤ (fs_nd.map fun G => linWeight 1 7 0 (shape G)).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨F, hFnd, rfl⟩)
      rw [hw_eq] at h1; omega
    by_cases ht0 : (shape F).t = 0
    · by_cases hd2 : F.degreeOf 2 = 0
      · have h1 := row2_factor_bound_77 hm hFsub hF_ir.1 hF_ir.2 ht0 hd2 (by omega) hFon
        rw [hw_eq]; omega
      · obtain ⟨Γ_k, hksub, hcard, hcovk⟩ := row3_R2_bound_77 hm hFsub B_24K22 B_8K30
          (by rw [h22_box]) (by rw [h22_box]) h22_sh (by rw [h30_box]) (by rw [h30_box]) h30_sh
          hF_ir.1 hF_ir.2 ht0 (by omega) hFW hFon
        have hemp : Γ_k = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro γ hγ
          obtain ⟨W, hWp, hWht, hW22, _, hWle⟩ := hcovk γ hγ
          exact hnot_22_geo γ (Finset.mem_filter.mp (hksub hγ)).1 W hWp hWht hW22 hWle
        rw [hemp, Finset.sdiff_empty] at hcard
        rw [hw_eq]; omega
    · have ht1 : 1 ≤ (shape F).t := by omega
      by_cases hPR : IsKeptFactor B_PR0 (toGen F)
      · have hemp : Γ_of F = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro γ hγ
          exact hnot_PR γ (Finset.mem_filter.mp hγ).1 F hF_ir.1 hF_ir.2 ht1 hPR (hFon γ hγ)
        rw [hemp, Finset.card_empty]; exact Nat.zero_le _
      · by_cases h30 : IsKeptFactor B_8K30 (toGen F)
        · have hemp : Γ_of F = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro γ hγ
            exact hnot_30_fac γ (Finset.mem_filter.mp hγ).1 F hF_ir.1 hF_ir.2 ht1 h30 (hFon γ hγ)
          rw [hemp, Finset.card_empty]; exact Nat.zero_le _
        · by_cases h230 : IsKeptFactor B_230 (toGen F)
          · obtain ⟨F₀, Q_PR, hass, hF₀_ir, hQpair, hQb, hQj, hQord⟩ := hPR_pair F hF_ir.1 hF_ir.2 ht1 h230 hPR
            have hF₀_gen : Irreducible (toGen F₀) := hass.irreducible hF_ir.2
            have hsh_eq : shape F = shape F₀ := shape_eq_of_associated_toGen_r hF_ir.1.ne_zero hass
            have hF₀on : ∀ γ ∈ Γ_of F, atJet F₀ (extend (s γ)) = 0 := fun γ hγ => by
              obtain ⟨_, ZP, _, hFZ, hZle⟩ := Finset.mem_filter.mp hγ
              exact K1_13_6_1.mem_markIdeal.mp (hZle ((mem_ideal_iff_of_associated_toGen hass ZP).mp hFZ))
            have hnotPR₀ : ¬ IsKeptFactor B_PR0 (toGen F₀) := fun hk => hPR fun r hr P hP =>
              (pow_dvd_pow_of_dvd hass.dvd _).trans (hk r hr P hP)
            have hnot30₀ : ¬ IsKeptFactor B_8K30 (toGen F₀) := fun hk => h30 fun r hr P hP =>
              (pow_dvd_pow_of_dvd hass.dvd _).trans (hk r hr P hP)
            have h230₀ : IsKeptFactor B_230 (toGen F₀) := fun r hr P hP =>
              (pow_dvd_pow_of_dvd hass.symm.dvd _).trans (h230 r hr P hP)
            by_cases h60 : IsKeptFactor B_8K60 (toGen F)
            · have h60₀ : IsKeptFactor B_8K60 (toGen F₀) := fun r hr P hP =>
                (pow_dvd_pow_of_dvd hass.symm.dvd _).trans (h60 r hr P hP)
              have his60 : isP60g F = true := by simp [isP60g, ht1, h230, h60, hPR, h30]
              obtain ⟨Γ_k, S_k, hksub, hcard, hS, hcovk⟩ := g230_dispatch_p60_R2 hm hFsub B_PR0 B_8K0 B_8K60 B_8K30 B_24K22
                hPR_box hPR_sym hPR_need hPR_sh h80_box h80_sym h80_need h80_sh h60_box h60_sym h60_need h60_sh
                h30_box h30_sh h22_box h22_sh BadPairs hBad (fun γ hγ => hnot_g2 γ (Finset.mem_filter.mp hγ).1)
                hF₀_ir hF₀_gen hQpair ⟨hQb, hQj⟩ (fun γ hγ hs => hQord γ (hFsub hγ) hs)
                (hsh_eq ▸ ht1) h60₀ hnotPR₀ hnot30₀ hF₀on
              have hemp : Γ_k = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]; intro γ hγ
                obtain ⟨W, hWS, hWle⟩ := hcovk γ hγ
                have hW := hS W hWS
                exact hnot_22_geo γ (Finset.mem_filter.mp (hksub hγ)).1 W hW.1 hW.2.1 hW.2.2 hWle
              rw [hemp, Finset.sdiff_empty, ← hsh_eq] at hcard
              rw [his60, ite_eq_left rfl, hw_eq]; omega
            · have hnot60₀ : ¬ IsKeptFactor B_8K60 (toGen F₀) := fun hk => h60 fun r hr P hP =>
                (pow_dvd_pow_of_dvd hass.dvd _).trans (hk r hr P hP)
              by_cases hpers : isPers24BShape2b (shape F₀).b (shape F₀).j (shape F₀).t = true
              · obtain ⟨Γ_k, S_k, hksub, hcard, hS, hcovk⟩ := g230_dispatch_pnp_R2 hm hFsub B_PR0 B_8K0 B_8K60 B_24K22
                  hPR_box hPR_sym hPR_need hPR_sh h80_box h80_sym h80_need h80_sh h60_box h60_sh h22_box h22_sh
                  BadPairs hBad (fun γ hγ => hnot_g2 γ (Finset.mem_filter.mp hγ).1)
                  hF₀_ir hF₀_gen hQpair ⟨hQb, hQj⟩ (fun γ hγ hs => hQord γ (hFsub hγ) hs)
                  (hsh_eq ▸ ht1) hpers hnotPR₀ hnot60₀ hF₀on
                have hemp : Γ_k = ∅ := by
                  rw [Finset.eq_empty_iff_forall_notMem]; intro γ hγ
                  obtain ⟨W, hWS, hWle⟩ := hcovk γ hγ
                  have hW := hS W hWS
                  exact hnot_22_geo γ (Finset.mem_filter.mp (hksub hγ)).1 W hW.1 hW.2.1 hW.2.2 hWle
                rw [hemp, Finset.sdiff_empty, ← hsh_eq] at hcard
                rw [hw_eq]; omega
              · have hnp : isPers24BShape2b (shape F₀).b (shape F₀).j (shape F₀).t = false := by
                  cases h : isPers24BShape2b (shape F₀).b (shape F₀).j (shape F₀).t <;> simp_all
                obtain ⟨Γ_k, S_k, hksub, hcard, hS, hcovk⟩ := g230_dispatch_np_R2 hm hFsub B_230 B_PR0 B_8K0 B_8K60 B_24K22
                  h230_box h230_sym h230_need h230_sh hPR_box hPR_sym hPR_need hPR_sh
                  h80_box h80_sym h80_need h80_sh h60_box h60_sh h22_box h22_sh
                  BadPairs hBad (fun γ hγ => hnot_g2 γ (Finset.mem_filter.mp hγ).1)
                  hF₀_ir hF₀_gen hQpair ⟨hQb, hQj⟩ (fun γ hγ hs => hQord γ (hFsub hγ) hs)
                  (hsh_eq ▸ ht1) h230₀ hnp hnotPR₀ hnot60₀ hF₀on
                have hemp : Γ_k = ∅ := by
                  rw [Finset.eq_empty_iff_forall_notMem]; intro γ hγ
                  obtain ⟨W, hWS, hWle⟩ := hcovk γ hγ
                  have hW := hS W hWS
                  exact hnot_22_geo γ (Finset.mem_filter.mp (hksub hγ)).1 W hW.1 hW.2.1 hW.2.2 hWle
                rw [hemp, Finset.sdiff_empty, ← hsh_eq] at hcard
                rw [hw_eq]; omega
          · have hng := nonG230_rung_factor_bound hm hFsub B_230 B_8K30 B_24K22 1 30 766 219000000000 141 36
              (c_out := (32160, 13920, 0)) h230_box h230_sh
              (by rw [h30_box]; rfl) (by rw [h30_box]; rfl) (by rw [h30_box]; decide)
              (by rw [h30_box]; decide) (by rw [h30_box]; decide)
              (by rw [h30_sym]; decide) h30_sh (by rw [h30_need, h30_sh, h30_sym]; decide)
              (fun M we b0 j0 t0 h => by rw [h30_box, h30_sym, h30_need, h30_sh]; exact h)
              (by rw [h22_box]) (by rw [h22_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩
              (by decide) (by decide) (by rw [h22_sh]; decide) (by decide)
              treeR2_zeroAnc treeR2_noMode3 (by rw [h22_sh]; exact treeR2_zeroAnc_ok) treeR2_mode0_inBox
              (fun {F₀} hF₀ hF₀g ht1' hb' hj' hall' hnot' hon' hno' =>
                shrunk_m0_R2_bound_76 hm hFsub B_230 B_24K22 h230_box h230_sh h22_box h22_sh
                  hF₀ hF₀g ht1' hb' hj' hall' hnot' hon' hno')
              hQ230_ne0 hQ230_box hQ230_on BadPairs facs hBad hfacs_spec hfacs_cov
              (fun γ hγ => hnot_g2 γ (Finset.mem_filter.mp hγ).1)
              hF_ir.1 hF_ir.2 ht1 h230 hFW T_R2 hT_R2
              (fun γ hγ => (Finset.mem_filter.mp hγ).2)
              (fun γ hγ => hnot_22 γ (Finset.mem_filter.mp hγ).1)
              (fun γ hγ => hnot_22_geo γ (Finset.mem_filter.mp hγ).1)
            rw [hw_eq]; omega
  have hcard_le : Γ_R2.card ≤
      219000000000 * (fs_nd.map fun F => linWeight 1 7 0 (shape F)).sum +
      121000000000 * ((fs_nd.filter isP60g).map fun F => linWeight 1 7 0 (shape F)).sum := by
    calc Γ_R2.card ≤ (fs_nd.map fun F => (Γ_of F).card).sum := card_le_list_sum_biUnion fs_nd Γ_R2 Γ_of hcov_nd
      _ ≤ (fs_nd.map fun F => 219000000000 * linWeight 1 7 0 (shape F) +
            if isP60g F then 121000000000 * linWeight 1 7 0 (shape F) else 0).sum := list_sum_le_of_forall fs_nd _ _ hper_F
      _ = 219000000000 * (fs_nd.map fun F => linWeight 1 7 0 (shape F)).sum +
          121000000000 * ((fs_nd.filter isP60g).map fun F => linWeight 1 7 0 (shape F)).sum := by
        rw [list_map_add_sum, list_map_mul_sum, list_sum_filter_ite, list_map_mul_sum]
  have hp60_le : ((fs_nd.filter isP60g).map fun F => linWeight 1 7 0 (shape F)).sum ≤
      ∑ G ∈ P60_G230, linWeight 1 7 0 (shape G) :=
    list_pw_map_w17_le_finset (hnd_pw.filter isP60g)
      (fun F hF => (hnd_irr F (List.mem_filter.mp hF).1).1)
      (fun F hF => by
        have hf := List.mem_filter.mp hF
        have hsp : 1 ≤ (shape F).t ∧ IsKeptFactor B_230 (toGen F) ∧ IsKeptFactor B_8K60 (toGen F) ∧
            ¬ IsKeptFactor B_PR0 (toGen F) ∧ ¬ IsKeptFactor B_8K30 (toGen F) := by
          simpa [isP60g] using hf.2
        exact hP60_cov F (hnd_irr F hf.1).1 (hnd_irr F hf.1).2 hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2)
  have h219 : 219000000000 * (fs_nd.map fun F => linWeight 1 7 0 (shape F)).sum +
      438000000000 * (P8k30_rem.map fun F => linWeight 1 7 0 (shape F)).sum ≤ 167754000000000 := by
    have hmul := Nat.mul_le_mul_left 219000000000 hnd_sum
    have : 219000000000 * 766 = 167754000000000 := by norm_num
    omega
  have h121 := Nat.mul_le_mul_left 121000000000 hp60_le
  omega

/-! ### Section 5: Sequential `GoodSurface2b` Peeling & Rung 3 Dispatcher (`T_24K22 → T_24K1`) -/

private theorem maxPersistentB24B_antitone :
    ∀ j tj1 : ℕ, 3 ≤ j → j ≤ tj1 → tj1 ≤ 10 →
      Koala6978.Jet4.Subcase2bPers24BDefs.maxPersistentB24B tj1 ≤
      Koala6978.Jet4.Subcase2bPers24BDefs.maxPersistentB24B j := by
  intro j tj1 hj1 hle hj2
  have h : (List.range 8).all (fun a => (List.range 8).all fun b =>
      decide (a ≤ b → Koala6978.Jet4.Subcase2bPers24BDefs.maxPersistentB24B (b + 3) ≤
        Koala6978.Jet4.Subcase2bPers24BDefs.maxPersistentB24B (a + 3))) = true := by decide +kernel
  have h1 := List.all_eq_true.mp h (j - 3) (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 (tj1 - 3) (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq, show j - 3 + 3 = j by omega, show tj1 - 3 + 3 = tj1 by omega] at h2
  exact h2 (by omega)

private theorem list_sum_filter_add_not {α : Type*} (l : List α) (p : α → Bool) (f : α → ℕ) :
    ((l.filter p).map f).sum + ((l.filter fun x => !p x).map f).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    cases hp : p a
    · simp only [List.filter_cons, hp, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
        List.map_cons, List.sum_cons]
      omega
    · simp only [List.filter_cons, hp, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
        List.map_cons, List.sum_cons]
      omega

/-- Sequential factor-by-factor `GoodSurface2b` peeler on `Γ_in`: guarantees automatic pairwise disjointness
    of `S_keep` and `Γ₂` across ALL peeled factors (reused in `PR0_fast`, `K_200`, and `R3` Phase 1)! -/
theorem seq_peel_good2b {w_msg : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (B_24K1 : Bank4Data Γ s)
    (fs : List (Row 4)) (Γ_in : Finset K) (hsub : Γ_in ⊆ Γ)
    (cost scard : Row 4 → ℕ)
    (hstep : ∀ F ∈ fs, ∀ Γ_cur : Finset K, Γ_cur ⊆ Γ_in →
      (∀ γ ∈ Γ_cur, atJet F (extend (s γ)) = 0) →
      ∃ (Γ_k : Finset K) (S_k : Finset (Ideal GeoJets)) (Γ₂ : Ideal GeoJets → Finset K),
        Γ_k ⊆ Γ_cur ∧ S_k.card ≤ scard F ∧ (Γ_cur \ Γ_k).card ≤ cost F ∧
        (S_k : Set (Ideal GeoJets)).PairwiseDisjoint Γ₂ ∧ Γ_k = S_k.biUnion Γ₂ ∧
        ∀ W ∈ S_k, W.IsPrime ∧ W.height = 2 ∧ IsKeptSurface B_24K1 W ∧ toGeneric F ∈ W ∧
          Γ₂ W ⊆ Γ_k ∧ (∀ γ ∈ Γ₂ W, W ≤ markIdeal (extend (s γ))) ∧
          (2 ≤ (Γ₂ W).card → Nonempty (GoodSurface2b hm W (Γ₂ W)))) :
    ∃ (Γ_rem Γ_bad : Finset K) (S_keep : Finset (Ideal GeoJets)) (Γ₂ : Ideal GeoJets → Finset K),
      Γ_rem ⊆ Γ_in ∧ Γ_bad ⊆ Γ_in ∧ Disjoint Γ_rem Γ_bad ∧
      (∀ γ ∈ Γ_rem, ∀ F ∈ fs, atJet F (extend (s γ)) ≠ 0) ∧
      S_keep.card ≤ (fs.map scard).sum ∧
      Γ_bad.card ≤ (fs.map cost).sum ∧
      (S_keep : Set (Ideal GeoJets)).PairwiseDisjoint Γ₂ ∧
      Γ_in \ (Γ_rem ∪ Γ_bad) = S_keep.biUnion Γ₂ ∧
      ∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsKeptSurface B_24K1 W ∧
        (∃ F ∈ fs, toGeneric F ∈ W) ∧ (Γ₂ W).Nonempty ∧
        Γ₂ W ⊆ Γ_in \ (Γ_rem ∪ Γ_bad) ∧ (∀ γ ∈ Γ₂ W, W ≤ markIdeal (extend (s γ))) ∧
        (2 ≤ (Γ₂ W).card → Nonempty (GoodSurface2b hm W (Γ₂ W))) := by
  classical
  induction fs generalizing Γ_in with
  | nil =>
    refine ⟨Γ_in, ∅, ∅, fun _ => ∅, Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _,
      fun _ _ _ h => absurd h List.not_mem_nil, Nat.zero_le _, Nat.zero_le _, by simp, by simp,
      fun _ h => absurd h (Finset.notMem_empty _)⟩
  | cons F tl ih =>
    let Γ_F := Γ_in.filter fun γ => atJet F (extend (s γ)) = 0
    let Γ_next := Γ_in \ Γ_F
    obtain ⟨Γ_k1, S_k1, Γ₂_1, hk1_sub, hS1_card, hbad1_card, hdisj1, hcov1, hS1_spec⟩ :=
      hstep F List.mem_cons_self Γ_F (Finset.filter_subset _ _) (fun γ hγ => (Finset.mem_filter.mp hγ).2)
    let S_1 := S_k1.filter fun W => (Γ₂_1 W).Nonempty
    have hcov1' : Γ_k1 = S_1.biUnion Γ₂_1 := by
      ext γ; rw [hcov1]; simp only [Finset.mem_biUnion, S_1, Finset.mem_filter]
      exact ⟨fun ⟨W, hW, hγ⟩ => ⟨W, ⟨hW, ⟨γ, hγ⟩⟩, hγ⟩, fun ⟨W, ⟨hW, _⟩, hγ⟩ => ⟨W, hW, hγ⟩⟩
    obtain ⟨Γ_rem, Γ_bad2, S_2, Γ₂_2, hrem_sub, hbad2_sub, hdisj_rb2, hrem_ne, hS2_card, hbad2_card,
        hdisj2, hcov2, hS2_spec⟩ :=
      ih Γ_next (Finset.sdiff_subset.trans hsub)
        (fun G hG Γ_cur hcur hon => hstep G (List.mem_cons_of_mem F hG) Γ_cur (hcur.trans Finset.sdiff_subset) hon)
    have hdisj_S : Disjoint S_1 S_2 := by
      rw [Finset.disjoint_left]; intro W hW1 hW2
      have hFW : toGeneric F ∈ W := (hS1_spec W (Finset.mem_filter.mp hW1).1).2.2.2.1
      obtain ⟨γ, hγ⟩ := (hS2_spec W hW2).2.2.2.2.1
      have hγ_next : γ ∈ Γ_next := Finset.sdiff_subset ((hS2_spec W hW2).2.2.2.2.2.1 hγ)
      have hF0 : atJet F (extend (s γ)) = 0 :=
        K1_13_6_1.mem_markIdeal.mp ((hS2_spec W hW2).2.2.2.2.2.2.1 γ hγ hFW)
      exact (Finset.mem_sdiff.mp hγ_next).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hγ_next).1, hF0⟩)
    let Γ_bad := (Γ_F \ Γ_k1) ∪ Γ_bad2
    let S_keep := S_1 ∪ S_2
    let Γ₂ : Ideal GeoJets → Finset K := fun W => if W ∈ S_1 then Γ₂_1 W else Γ₂_2 W
    have hΓk1_sub : Γ_k1 ⊆ Γ_in \ (Γ_rem ∪ Γ_bad) := fun γ hγ => by
      refine Finset.mem_sdiff.mpr ⟨Finset.filter_subset _ _ (hk1_sub hγ), fun hu => ?_⟩
      rcases Finset.mem_union.mp hu with hr | hb
      · exact (Finset.mem_sdiff.mp (hrem_sub hr)).2 (hk1_sub hγ)
      · rcases Finset.mem_union.mp hb with hb1 | hb2
        · exact (Finset.mem_sdiff.mp hb1).2 hγ
        · exact (Finset.mem_sdiff.mp (hbad2_sub hb2)).2 (hk1_sub hγ)
    have hΓ2_sub : Γ_next \ (Γ_rem ∪ Γ_bad2) ⊆ Γ_in \ (Γ_rem ∪ Γ_bad) := fun γ hγ => by
      have hd := Finset.mem_sdiff.mp hγ
      have hdn := Finset.mem_sdiff.mp hd.1
      refine Finset.mem_sdiff.mpr ⟨hdn.1, fun hu => ?_⟩
      rcases Finset.mem_union.mp hu with hr | hb
      · exact hd.2 (Finset.mem_union_left _ hr)
      · rcases Finset.mem_union.mp hb with hb1 | hb2
        · exact hdn.2 (Finset.sdiff_subset hb1)
        · exact hd.2 (Finset.mem_union_right _ hb2)
    have hdisj_k : Disjoint Γ_k1 (Γ_next \ (Γ_rem ∪ Γ_bad2)) := by
      rw [Finset.disjoint_left]; intro γ h1 h2
      exact (Finset.mem_sdiff.mp (Finset.sdiff_subset h2)).2 (hk1_sub h1)
    have hcov_eq : Γ_in \ (Γ_rem ∪ Γ_bad) = S_keep.biUnion Γ₂ := by
      have hpart : Γ_in \ (Γ_rem ∪ Γ_bad) = Γ_k1 ∪ (Γ_next \ (Γ_rem ∪ Γ_bad2)) := by
        ext γ; constructor
        · intro hγ
          have hd := Finset.mem_sdiff.mp hγ
          by_cases hFγ : γ ∈ Γ_F
          · refine Finset.mem_union_left _ ?_
            by_contra hnk
            exact hd.2 (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hFγ, hnk⟩)))
          · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hd.1, hFγ⟩, fun hu => ?_⟩)
            rcases Finset.mem_union.mp hu with hr | hb2
            · exact hd.2 (Finset.mem_union_left _ hr)
            · exact hd.2 (Finset.mem_union_right _ (Finset.mem_union_right _ hb2))
        · intro hγ
          rcases Finset.mem_union.mp hγ with h1 | h2
          · exact hΓk1_sub h1
          · exact hΓ2_sub h2
      rw [hpart, hcov1', hcov2, show S_keep = S_1 ∪ S_2 from rfl, Finset.union_biUnion]
      congr 1
      · exact Finset.biUnion_congr rfl fun W hW => (ite_eq_left hW).symm
      · exact Finset.biUnion_congr rfl fun W hW => (ite_eq_right (Finset.disjoint_right.mp hdisj_S hW)).symm
    refine ⟨Γ_rem, Γ_bad, S_keep, Γ₂, hrem_sub.trans Finset.sdiff_subset,
      Finset.union_subset (Finset.sdiff_subset.trans (Finset.filter_subset _ _)) (hbad2_sub.trans Finset.sdiff_subset),
      ?_, ?_, ?_, ?_, ?_, hcov_eq, ?_⟩
    · rw [Finset.disjoint_left]; intro γ hr hb
      rcases Finset.mem_union.mp hb with hb1 | hb2
      · exact (Finset.mem_sdiff.mp (hrem_sub hr)).2 (Finset.sdiff_subset hb1)
      · exact Finset.disjoint_left.mp hdisj_rb2 hr hb2
    · intro γ hγ G hG
      rcases List.mem_cons.mp hG with rfl | hGtl
      · intro h0; exact (Finset.mem_sdiff.mp (hrem_sub hγ)).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hrem_sub hγ)).1, h0⟩)
      · exact hrem_ne γ hγ G hGtl
    · rw [List.map_cons, List.sum_cons]
      exact (Finset.card_union_le _ _).trans
        (Nat.add_le_add ((Finset.card_le_card (Finset.filter_subset _ _)).trans hS1_card) hS2_card)
    · rw [List.map_cons, List.sum_cons]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add hbad1_card hbad2_card)
    · intro W₁ h1 W₂ h2 hne
      change Disjoint (Γ₂ W₁) (Γ₂ W₂)
      rcases Finset.mem_union.mp h1 with h1a | h1b <;> rcases Finset.mem_union.mp h2 with h2a | h2b
      · dsimp only [Γ₂]; rw [ite_eq_left h1a, ite_eq_left h2a]
        exact hdisj1 (Finset.mem_filter.mp h1a).1 (Finset.mem_filter.mp h2a).1 hne
      · dsimp only [Γ₂]; rw [ite_eq_left h1a, ite_eq_right (Finset.disjoint_right.mp hdisj_S h2b)]
        exact hdisj_k.mono (hS1_spec W₁ (Finset.mem_filter.mp h1a).1).2.2.2.2.1
          (hS2_spec W₂ h2b).2.2.2.2.2.1
      · dsimp only [Γ₂]; rw [ite_eq_right (Finset.disjoint_right.mp hdisj_S h1b), ite_eq_left h2a]
        exact hdisj_k.symm.mono (hS2_spec W₁ h1b).2.2.2.2.2.1
          (hS1_spec W₂ (Finset.mem_filter.mp h2a).1).2.2.2.2.1
      · dsimp only [Γ₂]; rw [ite_eq_right (Finset.disjoint_right.mp hdisj_S h1b),
          ite_eq_right (Finset.disjoint_right.mp hdisj_S h2b)]
        exact hdisj2 h1b h2b hne
    · intro W hW
      rcases Finset.mem_union.mp hW with hW1 | hW2
      · have hWf := Finset.mem_filter.mp hW1
        have hsp := hS1_spec W hWf.1
        have hG2 : Γ₂ W = Γ₂_1 W := if_pos hW1
        rw [hG2]
        exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, ⟨F, List.mem_cons_self, hsp.2.2.2.1⟩, hWf.2,
          hsp.2.2.2.2.1.trans hΓk1_sub, hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2⟩
      · have hsp := hS2_spec W hW2
        have hG2 : Γ₂ W = Γ₂_2 W := if_neg (Finset.disjoint_right.mp hdisj_S hW2)
        rw [hG2]
        obtain ⟨G, hG, hGW⟩ := hsp.2.2.2.1
        exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, ⟨G, List.mem_cons_of_mem F hG, hGW⟩, hsp.2.2.2.2.1,
          hsp.2.2.2.2.2.1.trans hΓ2_sub, hsp.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2⟩

private theorem seq_peel_mode2 {w_msg : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (B_24K1 : Bank4Data Γ s)
    (fs : List (Row 4)) (Γ_in : Finset K) (hsub : Γ_in ⊆ Γ)
    (T_in : Finset (Ideal GeoJets))
    (hcov_in : ∀ γ ∈ Γ_in, ∃ ZP ∈ T_in, (∃ F ∈ fs, toGeneric F ∈ ZP) ∧ ZP ≤ markIdeal (extend (s γ)))
    (cost scard : Row 4 → ℕ)
    (hstep : ∀ F ∈ fs, ∀ (Γ_cur : Finset K) (T_cur : Finset (Ideal GeoJets)),
      Γ_cur ⊆ Γ_in → T_cur ⊆ T_in →
      (∀ ZP ∈ T_cur, toGeneric F ∈ ZP) →
      (∀ γ ∈ Γ_cur, ∃ ZP ∈ T_cur, ZP ≤ markIdeal (extend (s γ))) →
      ∃ (Γ_k : Finset K) (S_k : Finset (Ideal GeoJets)) (Γ₂ : Ideal GeoJets → Finset K),
        Γ_k ⊆ Γ_cur ∧ S_k ⊆ T_cur ∧ S_k.card ≤ scard F ∧ (Γ_cur \ Γ_k).card ≤ cost F ∧
        (S_k : Set (Ideal GeoJets)).PairwiseDisjoint Γ₂ ∧ Γ_k = S_k.biUnion Γ₂ ∧
        ∀ W ∈ S_k, W.IsPrime ∧ W.height = 2 ∧ IsKeptSurface B_24K1 W ∧
          Γ₂ W ⊆ Γ_k ∧ (∀ γ ∈ Γ₂ W, W ≤ markIdeal (extend (s γ))) ∧
          (2 ≤ (Γ₂ W).card → Nonempty (GoodSurface2b hm W (Γ₂ W)))) :
    ∃ (Γ_bad : Finset K) (S_keep : Finset (Ideal GeoJets)) (Γ₂ : Ideal GeoJets → Finset K),
      Γ_bad ⊆ Γ_in ∧ S_keep ⊆ T_in ∧
      S_keep.card ≤ (fs.map scard).sum ∧
      Γ_bad.card ≤ (fs.map cost).sum ∧
      (S_keep : Set (Ideal GeoJets)).PairwiseDisjoint Γ₂ ∧
      Γ_in \ Γ_bad = S_keep.biUnion Γ₂ ∧
      ∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsKeptSurface B_24K1 W ∧
        (Γ₂ W).Nonempty ∧ Γ₂ W ⊆ Γ_in \ Γ_bad ∧ (∀ γ ∈ Γ₂ W, W ≤ markIdeal (extend (s γ))) ∧
        (2 ≤ (Γ₂ W).card → Nonempty (GoodSurface2b hm W (Γ₂ W))) := by
  classical
  induction fs generalizing Γ_in T_in with
  | nil =>
    have hemp : Γ_in = ∅ := Finset.eq_empty_of_forall_notMem fun γ hγ => by
      obtain ⟨_, _, ⟨_, hF, _⟩, _⟩ := hcov_in γ hγ; exact List.not_mem_nil hF
    subst hemp
    refine ⟨∅, ∅, fun _ => ∅, Subset.refl _, Finset.empty_subset _, Nat.zero_le _, Nat.zero_le _,
      by simp, by simp, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | cons F tl ih =>
    let T_F := T_in.filter fun ZP => toGeneric F ∈ ZP
    let T_next := T_in \ T_F
    let Γ_F := Γ_in.filter fun γ => ∃ ZP ∈ T_F, ZP ≤ markIdeal (extend (s γ))
    let Γ_next := Γ_in \ Γ_F
    obtain ⟨Γ_k1, S_k1, Γ₂_1, hk1_sub, hS1_sub, hS1_card, hbad1_card, hdisj1, hcov1, hS1_spec⟩ :=
      hstep F List.mem_cons_self Γ_F T_F (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (fun ZP hZP => (Finset.mem_filter.mp hZP).2) (fun γ hγ => (Finset.mem_filter.mp hγ).2)
    let S_1 := S_k1.filter fun W => (Γ₂_1 W).Nonempty
    have hcov1' : Γ_k1 = S_1.biUnion Γ₂_1 := by
      ext γ; rw [hcov1]; simp only [Finset.mem_biUnion, S_1, Finset.mem_filter]
      exact ⟨fun ⟨W, hW, hγ⟩ => ⟨W, ⟨hW, ⟨γ, hγ⟩⟩, hγ⟩, fun ⟨W, ⟨hW, _⟩, hγ⟩ => ⟨W, hW, hγ⟩⟩
    have hcov_next : ∀ γ ∈ Γ_next, ∃ ZP ∈ T_next, (∃ G ∈ tl, toGeneric G ∈ ZP) ∧ ZP ≤ markIdeal (extend (s γ)) := by
      intro γ hγ
      have hd := Finset.mem_sdiff.mp hγ
      obtain ⟨ZP, hZin, ⟨G, hG, hGZ⟩, hZle⟩ := hcov_in γ hd.1
      have hZnot : ZP ∉ T_F := fun hZF => hd.2 (Finset.mem_filter.mpr ⟨hd.1, ZP, hZF, hZle⟩)
      have hGtl : G ∈ tl := by
        rcases List.mem_cons.mp hG with rfl | htl
        · exact absurd (Finset.mem_filter.mpr ⟨hZin, hGZ⟩) hZnot
        · exact htl
      exact ⟨ZP, Finset.mem_sdiff.mpr ⟨hZin, hZnot⟩, ⟨G, hGtl, hGZ⟩, hZle⟩
    obtain ⟨Γ_bad2, S_2, Γ₂_2, hbad2_sub, hS2_sub, hS2_card, hbad2_card, hdisj2, hcov2, hS2_spec⟩ :=
      ih Γ_next (Finset.sdiff_subset.trans hsub) T_next hcov_next
        (fun G hG Γ_cur T_cur hGc hTc hTG hcovc =>
          hstep G (List.mem_cons_of_mem F hG) Γ_cur T_cur
            (hGc.trans Finset.sdiff_subset) (hTc.trans Finset.sdiff_subset) hTG hcovc)
    have hdisj_S : Disjoint S_1 S_2 :=
      Finset.sdiff_disjoint.symm.mono ((Finset.filter_subset _ _).trans hS1_sub) hS2_sub
    let Γ_bad := (Γ_F \ Γ_k1) ∪ Γ_bad2
    let S_keep := S_1 ∪ S_2
    let Γ₂ : Ideal GeoJets → Finset K := fun W => if W ∈ S_1 then Γ₂_1 W else Γ₂_2 W
    have hΓk1_sub : Γ_k1 ⊆ Γ_in \ Γ_bad := fun γ hγ => by
      refine Finset.mem_sdiff.mpr ⟨Finset.filter_subset _ _ (hk1_sub hγ), fun hb => ?_⟩
      rcases Finset.mem_union.mp hb with hb1 | hb2
      · exact (Finset.mem_sdiff.mp hb1).2 hγ
      · exact (Finset.mem_sdiff.mp (hbad2_sub hb2)).2 (hk1_sub hγ)
    have hΓ2_sub : Γ_next \ Γ_bad2 ⊆ Γ_in \ Γ_bad := fun γ hγ => by
      have hd := Finset.mem_sdiff.mp hγ
      have hdn := Finset.mem_sdiff.mp hd.1
      refine Finset.mem_sdiff.mpr ⟨hdn.1, fun hb => ?_⟩
      rcases Finset.mem_union.mp hb with hb1 | hb2
      · exact hdn.2 (Finset.sdiff_subset hb1)
      · exact hd.2 hb2
    have hdisj_k : Disjoint Γ_k1 (Γ_next \ Γ_bad2) := by
      rw [Finset.disjoint_left]; intro γ h1 h2
      exact (Finset.mem_sdiff.mp (Finset.sdiff_subset h2)).2 (hk1_sub h1)
    have hcov_eq : Γ_in \ Γ_bad = S_keep.biUnion Γ₂ := by
      have hpart : Γ_in \ Γ_bad = Γ_k1 ∪ (Γ_next \ Γ_bad2) := by
        ext γ; constructor
        · intro hγ
          have hd := Finset.mem_sdiff.mp hγ
          by_cases hFγ : γ ∈ Γ_F
          · refine Finset.mem_union_left _ ?_
            by_contra hnk; exact hd.2 (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hFγ, hnk⟩))
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
              ⟨Finset.mem_sdiff.mpr ⟨hd.1, hFγ⟩, fun hb2 => hd.2 (Finset.mem_union_right _ hb2)⟩)
        · intro hγ; rcases Finset.mem_union.mp hγ with h1 | h2; exact hΓk1_sub h1; exact hΓ2_sub h2
      rw [hpart, hcov1', hcov2, show S_keep = S_1 ∪ S_2 from rfl, Finset.union_biUnion]
      congr 1
      · exact Finset.biUnion_congr rfl fun W hW => (ite_eq_left hW).symm
      · exact Finset.biUnion_congr rfl fun W hW => (ite_eq_right (Finset.disjoint_right.mp hdisj_S hW)).symm
    refine ⟨Γ_bad, S_keep, Γ₂,
      Finset.union_subset (Finset.sdiff_subset.trans (Finset.filter_subset _ _)) (hbad2_sub.trans Finset.sdiff_subset),
      Finset.union_subset ((Finset.filter_subset _ _).trans (hS1_sub.trans (Finset.filter_subset _ _)))
        (hS2_sub.trans Finset.sdiff_subset),
      ?_, ?_, ?_, hcov_eq, ?_⟩
    · rw [List.map_cons, List.sum_cons]
      exact (Finset.card_union_le _ _).trans
        (Nat.add_le_add ((Finset.card_le_card (Finset.filter_subset _ _)).trans hS1_card) hS2_card)
    · rw [List.map_cons, List.sum_cons]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add hbad1_card hbad2_card)
    · intro W₁ h1 W₂ h2 hne
      change Disjoint (Γ₂ W₁) (Γ₂ W₂)
      rcases Finset.mem_union.mp h1 with h1a | h1b <;> rcases Finset.mem_union.mp h2 with h2a | h2b
      · dsimp only [Γ₂]; rw [ite_eq_left h1a, ite_eq_left h2a]
        exact hdisj1 (Finset.mem_filter.mp h1a).1 (Finset.mem_filter.mp h2a).1 hne
      · dsimp only [Γ₂]; rw [ite_eq_left h1a, ite_eq_right (Finset.disjoint_right.mp hdisj_S h2b)]
        exact hdisj_k.mono (hS1_spec W₁ (Finset.mem_filter.mp h1a).1).2.2.2.1 (hS2_spec W₂ h2b).2.2.2.2.1
      · dsimp only [Γ₂]; rw [ite_eq_right (Finset.disjoint_right.mp hdisj_S h1b), ite_eq_left h2a]
        exact hdisj_k.symm.mono (hS2_spec W₁ h1b).2.2.2.2.1 (hS1_spec W₂ (Finset.mem_filter.mp h2a).1).2.2.2.1
      · dsimp only [Γ₂]; rw [ite_eq_right (Finset.disjoint_right.mp hdisj_S h1b),
          ite_eq_right (Finset.disjoint_right.mp hdisj_S h2b)]
        exact hdisj2 h1b h2b hne
    · intro W hW
      rcases Finset.mem_union.mp hW with hW1 | hW2
      · have hWf := Finset.mem_filter.mp hW1
        have hsp := hS1_spec W hWf.1
        have hG2 : Γ₂ W = Γ₂_1 W := if_pos hW1
        rw [hG2]
        exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, hWf.2, hsp.2.2.2.1.trans hΓk1_sub, hsp.2.2.2.2.1, hsp.2.2.2.2.2⟩
      · have hsp := hS2_spec W hW2
        have hG2 : Γ₂ W = Γ₂_2 W := if_neg (Finset.disjoint_right.mp hdisj_S hW2)
        rw [hG2]
        exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1.trans hΓ2_sub, hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2⟩

/-- Final `R3` (`T_24K22 → T_24K1`) `GoodSurface2b`-exporting dispatcher at `1,180 B/W17` (`W ≤ 580`)!
    Returns pairwise-disjoint `(Γ_bad, S_keep, Γ₂)` with `S_keep.card ≤ 20,000,000` and `GoodSurface2b`
    on EVERY `W ∈ S_keep` with `2 ≤ (Γ₂ W).card`! -/
theorem rung3_dispatch_76 {w_msg : I → K} {Γ Γ_24K22 : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_24K22 ⊆ Γ)
    (B_230 B_PR0 B_8K0 B_8K30 B_24K0 B_24K22_76 B_24K60 B_24K200 B_24K1 : Bank4Data Γ s)
    (h230_box : B_230.box = ⟨308, 129, 43⟩) (h230_sym : B_230.symCount = 16136054)
    (h230_need : B_230.layerNeed = 10544360) (h230_sh : B_230.shift = 0)
    (hPR_box : B_PR0.box = ⟨4024, 1679, 500⟩) (hPR_sym : B_PR0.symCount = 427286700047)
    (hPR_need : B_PR0.layerNeed = pr714LayerNeed77) (hPR_sh : B_PR0.shift = 0)
    (h80_box : B_8K0.box = ⟨10667, 4667, 1390⟩) (h80_sym : B_8K0.symCount = symCount8000)
    (h80_need : B_8K0.layerNeed = layerNeed8000) (h80_sh : B_8K0.shift = 0)
    (h30_box : B_8K30.box = ⟨10667, 4667, 1390⟩) (h30_sym : B_8K30.symCount = symCount8000)
    (h30_need : B_8K30.layerNeed = layerNeed8000) (h30_sh : B_8K30.shift = 30)
    (h0_box : B_24K0.box = ⟨32160, 13920, 4320⟩) (h0_sym : B_24K0.symCount = symCount24000)
    (h0_need : B_24K0.layerNeed = layerNeed24000_6976) (h0_sh : B_24K0.shift = 0)
    (h22_box : B_24K22_76.box = ⟨32160, 13920, 4320⟩) (h22_cols : B_24K22_76.cols = jetColumns24000)
    (h22_sym : B_24K22_76.symCount = symCount24000) (h22_need : B_24K22_76.layerNeed = layerNeed24000_6976) (h22_sh : B_24K22_76.shift = 22)
    (h60_box : B_24K60.box = ⟨32160, 13920, 4320⟩) (h60_sh : B_24K60.shift = 60)
    (h60_same_U : ∀ r, B_24K60.U r = B_24K22_76.U r) (h60_same_max : B_24K60.maxOrder = B_24K22_76.maxOrder)
    (h200_sh : B_24K200.shift = 200)
    (h200_same_U : ∀ r, B_24K22_76.U r = B_24K200.U r) (h200_same_max : B_24K22_76.maxOrder = B_24K200.maxOrder)
    (h1_box : B_24K1.box = ⟨32160, 13920, 4320⟩) (h1_sym : B_24K1.symCount = symCount24000)
    (h1_need : B_24K1.layerNeed = layerNeed24000_6976) (h1_sh : B_24K1.shift = 1)
    (h1_same_U : ∀ r, B_24K1.U r = B_24K22_76.U r) (h1_same_max : B_24K1.maxOrder = B_24K22_76.maxOrder)
    {Q_230 : Row 4} (hQ230_box : InBox (shape Q_230) ⟨308, 129, 43⟩)
    (hQ230_on : ∀ γ ∈ Γ, atJet Q_230 (extend (s γ)) = 0)
    (BadPairs : Finset (Row 4 × Row 4)) (facs : Finset (Row 4))
    (hBad : ∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000)
    (BadPairs_24 : Finset (Row 4 × Row 4))
    (hBad_24 : ∀ pq ∈ BadPairs_24, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 5000000000)
    (hfacs_spec : ∀ F₀ ∈ facs, Irreducible F₀ ∧ 1 ≤ (shape F₀).b ∧ F₀ ∣ Q_230)
    (hfacs_cov : ∀ F : Row 4, Irreducible F → Irreducible (toGen F) → 1 ≤ (shape F).t → F ∣ Q_230 →
      ∃ F₀ ∈ facs, Associated (toGen F) (toGen F₀) ∧ (F₀, separant F₀) ∈ BadPairs ∧
        (F₀, separant F₀) ∈ BadPairs_24 ∧ K1_13.TrueWeightLE (separant F₀) 2000000000)
    (hPR_pair : ∀ F : Row 4, Irreducible F → Irreducible (toGen F) → 1 ≤ (shape F).t →
      IsKeptFactor B_230 (toGen F) → ¬ IsKeptFactor B_PR0 (toGen F) →
      ∃ F₀ Q_PR : Row 4, Associated (toGen F) (toGen F₀) ∧ Irreducible F₀ ∧ ¬ F₀ ∣ Q_PR ∧
        (F₀, separant F₀) ∈ BadPairs ∧ (F₀, Q_PR) ∈ BadPairs ∧ (shape Q_PR).b ≤ 4024 ∧ (shape Q_PR).j ≤ 1679 ∧
        ∀ γ ∈ Γ, atJet (separant F₀) (extend (s γ)) ≠ 0 → OrderAt Q_PR (extend (s γ)) 1)
    (hnot_g2 : ∀ γ ∈ Γ_24K22, γ ∉ GlobalDim2Cont Γ s BadPairs)
    (hnot_g2_24 : ∀ γ ∈ Γ_24K22, γ ∉ GlobalDim2Cont Γ s BadPairs_24)
    (hBad_Q230_sep : ∀ W : Ideal GeoJets, W.IsPrime → W.height = 2 →
      IsKeptSurface B_8K30 W → IsKeptSurface B_PR0 W → toGeneric Q_230 ∈ W →
      (∃ γ ∈ Γ_24K22, W ≤ markIdeal (extend (s γ))) →
      ∀ g : Row 4, toGeneric g ∈ W → toGeneric (separant g) ∉ W → Invariant g W →
        ∃ pq ∈ BadPairs, intersectionIdeal pq.1 pq.2 ≤ W)
    (hBad_Q230_24 : ∀ W : Ideal GeoJets, W.IsPrime → W.height = 2 →
      IsKeptSurface B_24K22_76 W → toGeneric Q_230 ∈ W →
      (∃ γ ∈ Γ_24K22, W ≤ markIdeal (extend (s γ))) →
      ∀ g : Row 4, toGeneric g ∈ W → toGeneric (separant g) ∉ W → Invariant g W →
        ∃ pq ∈ BadPairs_24, intersectionIdeal pq.1 pq.2 ≤ W ∧
          (K1_13.TrueWeightLE pq.2 2000000000 ∨ toGen pq.2 ∈ (W.comap genToGeo) ^ 3))
    (K_200 : List (Row 4))
    (hK200_irr : ∀ F ∈ K_200, Irreducible F ∧ Irreducible (toGen F))
    (hK200_pw : K_200.Pairwise fun A B => ¬ Associated (toGen A) (toGen B))
    (hK200_kept : ∀ F ∈ K_200, IsKeptFactor B_24K200 (toGen F))
    (hK200_w : (K_200.map fun F => linWeight 1 7 0 (shape F)).sum ≤ 80)
    (hnot_K200 : ∀ γ ∈ Γ_24K22, ∀ F ∈ K_200, atJet F (extend (s γ)) ≠ 0)
    (hnot_T1 : ∀ γ ∈ Γ_24K22, ∀ F : Row 4, Irreducible F → Irreducible (toGen F) →
      1 ≤ (shape F).t → isPers24BShape2b (shape F).b (shape F).j (shape F).t = true →
      IsKeptFactor B_24K60 (toGen F) → atJet F (extend (s γ)) ≠ 0)
    (hnot_PR : ∀ γ ∈ Γ_24K22, ∀ F : Row 4, Irreducible F → Irreducible (toGen F) →
      1 ≤ (shape F).t → IsKeptFactor B_PR0 (toGen F) → atJet F (extend (s γ)) ≠ 0)
    (G230_p_30 P30_G230_np P30_nonG230 : Finset (Row 4))
    (hG230_p30_cov : ∀ F : Row 4, Irreducible F → Irreducible (toGen F) → 1 ≤ (shape F).t →
      IsKeptFactor B_230 (toGen F) → IsKeptFactor B_8K30 (toGen F) →
      isPers24BShape2b (shape F).b (shape F).j (shape F).t = true →
      ∃ G ∈ G230_p_30, Associated (toGen F) (toGen G))
    (hP30_np_cov : ∀ F : Row 4, Irreducible F → Irreducible (toGen F) → 1 ≤ (shape F).t →
      IsKeptFactor B_230 (toGen F) → IsKeptFactor B_8K30 (toGen F) →
      isPers24BShape2b (shape F).b (shape F).j (shape F).t = false →
      ∃ G ∈ P30_G230_np, Associated (toGen F) (toGen G))
    (hP30_ng_cov : ∀ F : Row 4, Irreducible F → Irreducible (toGen F) → 1 ≤ (shape F).t →
      ¬ IsKeptFactor B_230 (toGen F) → IsKeptFactor B_8K30 (toGen F) →
      isPers24BShape2b (shape F).b (shape F).j (shape F).t = true →
      ∃ G ∈ P30_nonG230, Associated (toGen F) (toGen G))
    (hcov_22 : ∀ γ ∈ Γ_24K22, ∃ ZP : Ideal GeoJets, ZP.IsPrime ∧ ZP.height = 2 ∧
      IsKeptSurface B_24K22_76 ZP ∧ ZP ≤ markIdeal (extend (s γ))) :
    ∃ (Γ_bad : Finset K) (S_keep : Finset (Ideal GeoJets)) (Γ₂ : Ideal GeoJets → Finset K),
      Γ_bad ⊆ Γ_24K22 ∧
      S_keep.card ≤ 20000000 ∧
      Γ_bad.card + 1180000000000 * (K_200.map fun F => linWeight 1 7 0 (shape F)).sum ≤
        684400000000000 +
        290000000000 * (∑ G ∈ G230_p_30, linWeight 1 7 0 (shape G)) +
        155000000000 * (∑ G ∈ P30_G230_np, linWeight 1 7 0 (shape G)) +
        290000000000 * (∑ G ∈ P30_nonG230, linWeight 1 7 0 (shape G)) ∧
      (S_keep : Set (Ideal GeoJets)).PairwiseDisjoint Γ₂ ∧
      Γ_24K22 \ Γ_bad = S_keep.biUnion Γ₂ ∧
      ∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsKeptSurface B_24K1 W ∧
        (Γ₂ W).Nonempty ∧ Γ₂ W ⊆ Γ_24K22 \ Γ_bad ∧ (∀ γ ∈ Γ₂ W, W ≤ markIdeal (extend (s γ))) ∧
        (2 ≤ (Γ₂ W).card → Nonempty (GoodSurface2b hm W (Γ₂ W))) := by
  classical
  have hnot_1_of_not_22 : ∀ F_gen : GenJets, ¬ IsKeptFactor B_24K22_76 F_gen → ¬ IsKeptFactor B_24K1 F_gen := by
    intro F_gen hnot h1
    apply hnot; intro r hr P hP
    have hr' : r ∈ Finset.Icc (B_24K1.shift + 1) B_24K1.maxOrder := by
      rw [h1_same_max, h1_sh]; rw [h22_sh] at hr; simp only [Finset.mem_Icc] at hr ⊢; omega
    have h2 := h1 r hr' P (by rw [h1_same_U]; exact hP)
    rw [h22_sh]; rw [h1_sh] at h2
    exact (pow_dvd_pow F_gen (by omega : r - 22 ≤ r - 1)).trans h2
  have hkept22_of_kept1 : ∀ W : Ideal GeoJets, IsKeptSurface B_24K1 W → IsKeptSurface B_24K22_76 W := by
    intro W h1 r hr P hP hPp
    have hr' : r ∈ Finset.Icc (B_24K1.shift + 1) B_24K1.maxOrder := by
      rw [h1_same_max, h1_sh]; rw [h22_sh] at hr; simp only [Finset.mem_Icc] at hr ⊢; omega
    have hmem := h1 r hr' P (by rw [h1_same_U]; exact hP) hPp
    rw [h22_sh]; rw [h1_sh] at hmem
    exact Ideal.pow_le_pow_right (by omega : r - 22 ≤ r - 1) hmem
  have hgeo_to_kept : ∀ W : Ideal GeoJets, W.IsPrime → W.height = 2 → IsGeoKeptSurface B_24K1 W →
      IsKeptSurface B_24K1 W := fun W hWp hWht hgeo =>
    isKeptSurface_of_geoKept_univ B_24K1 (by rw [h1_box]; decide) (by rw [h1_sh, h1_sym, h1_need]; decide) hWp hWht hgeo
  let ZP_of : K → Ideal GeoJets := fun γ => if h : γ ∈ Γ_24K22 then Classical.choose (hcov_22 γ h) else ⊥
  have hZP_in : ∀ γ ∈ Γ_24K22, (ZP_of γ).IsPrime ∧ (ZP_of γ).height = 2 ∧
      IsKeptSurface B_24K22_76 (ZP_of γ) ∧ ZP_of γ ≤ markIdeal (extend (s γ)) := fun γ hγ => by
    dsimp only [ZP_of]; rw [dite_eq_left hγ]; exact Classical.choose_spec (hcov_22 γ hγ)
  let T_R3_all : Finset (Ideal GeoJets) := Γ_24K22.image ZP_of
  have hT_all_spec : ∀ ZP ∈ T_R3_all, ZP.IsPrime ∧ ZP.height = 2 ∧ IsKeptSurface B_24K22_76 ZP := fun ZP hZP => by
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hZP
    have h := hZP_in γ hγ; exact ⟨h.1, h.2.1, h.2.2.1⟩
  have hK200_disj : ∀ F ∈ K_200, ∀ ZP ∈ T_R3_all, toGeneric F ∉ ZP := fun F hF ZP hZP hFZ => by
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hZP
    exact hnot_K200 γ hγ F hF (K1_13_6_1.mem_markIdeal.mp ((hZP_in γ hγ).2.2.2 hFZ))
  obtain ⟨fs, hfs_irr, hfs_sum, hfs_cov⟩ := w17_extract_24K22_with_200_6976 B_24K22_76 B_24K200
    h22_cols h22_need h22_sh h200_sh h200_same_U h200_same_max T_R3_all hT_all_spec
    K_200 hK200_irr hK200_pw hK200_kept hK200_disj hK200_w
  let fs_nd := dedupAssoc fs
  have hnd_sub := dedupAssoc_subset fs
  have hnd_pw := dedupAssoc_pairwise fs
  have hnd_irr : ∀ F ∈ fs_nd, Irreducible F ∧ Irreducible (toGen F) := fun F hF => hfs_irr F (hnd_sub F hF)
  have hnd_sum : (fs_nd.map fun F => linWeight 1 7 0 (shape F)).sum +
      (K_200.map fun F => linWeight 1 7 0 (shape F)).sum ≤ 580 := by
    have h1 : (fs_nd.map fun F => linWeight 1 7 0 (shape F)).sum ≤
        (fs.map fun F => linWeight 1 7 0 (shape F)).sum :=
      dedupAssoc_sum_le fs (fun F => linWeight 1 7 0 (shape F))
    change (fs.map fun F => linWeight 1 7 0 (shape F)).sum +
      (K_200.map fun F => linWeight 1 7 0 (shape F)).sum ≤ 580 at hfs_sum
    omega
  -- Split `fs_nd` into Phase 1 (`t = 0`, `G230`, `isPers24BShape2b`) and Phase 2 (strictly `mode = 2`)!
  let isP1 : Row 4 → Bool := fun F =>
    decide ((shape F).t = 0 ∨ IsKeptFactor B_230 (toGen F) ∨
      isPers24BShape2b (shape F).b (shape F).j (shape F).t = true)
  let fs_p1 := fs_nd.filter isP1
  let fs_p2 := fs_nd.filter fun F => !isP1 F
  let isG230p30 : Row 4 → Bool := fun F =>
    decide (1 ≤ (shape F).t ∧ IsKeptFactor B_230 (toGen F) ∧ IsKeptFactor B_8K30 (toGen F) ∧
      isPers24BShape2b (shape F).b (shape F).j (shape F).t = true)
  let isP30np : Row 4 → Bool := fun F =>
    decide (1 ≤ (shape F).t ∧ IsKeptFactor B_230 (toGen F) ∧ IsKeptFactor B_8K30 (toGen F) ∧
      isPers24BShape2b (shape F).b (shape F).j (shape F).t = false)
  let isP30ng : Row 4 → Bool := fun F =>
    decide (1 ≤ (shape F).t ∧ ¬ IsKeptFactor B_230 (toGen F) ∧ IsKeptFactor B_8K30 (toGen F) ∧
      isPers24BShape2b (shape F).b (shape F).j (shape F).t = true)
  let costP1 : Row 4 → ℕ := fun F =>
    1180000000000 * linWeight 1 7 0 (shape F) +
    (if isG230p30 F then 290000000000 * linWeight 1 7 0 (shape F) else 0) +
    (if isP30np F then 155000000000 * linWeight 1 7 0 (shape F) else 0) +
    (if isP30ng F then 290000000000 * linWeight 1 7 0 (shape F) else 0)
  let scardF : Row 4 → ℕ := fun F => 32740 * linWeight 1 7 0 (shape F)
  -- Phase 1: peel `fs_p1` sequentially on `Γ_24K22`!
  obtain ⟨Γ_rem, Γ_bad1, S_p1, Γ₂_p1, hrem_sub, hbad1_sub, hdisj_rb1, hrem_ne, hSp1_card, hbad1_card,
      hdisj_p1, hcov_p1, hSp1_spec⟩ :=
    seq_peel_good2b hm B_24K1 fs_p1 Γ_24K22 hsub costP1 scardF (by
      intro F hFp1 Γ_cur hcur_sub hon
      have hFnd : F ∈ fs_nd := (List.mem_filter.mp hFp1).1
      have hF_ir := hnd_irr F hFnd
      have hcur_Γ : Γ_cur ⊆ Γ := hcur_sub.trans hsub
      have hw_eq : linWeight 1 7 0 (shape F) = (shape F).b + 7 * (shape F).j := by unfold linWeight; simp
      have hFW : (shape F).b + 7 * (shape F).j ≤ 580 := by
        have h1 : linWeight 1 7 0 (shape F) ≤ (fs_nd.map fun G => linWeight 1 7 0 (shape G)).sum :=
          List.le_sum_of_mem (List.mem_map.mpr ⟨F, hFnd, rfl⟩)
        rw [hw_eq] at h1; omega
      have hsc_of_bb : (shape F).b * (shape F).b + (shape F).b * 32160 ≤ scardF F := by
        have hbb : (shape F).b * (shape F).b ≤ (shape F).b * 580 := Nat.mul_le_mul_left _ (by omega)
        dsimp only [scardF]; rw [hw_eq]; omega
      by_cases ht0 : (shape F).t = 0
      · by_cases hd2 : F.degreeOf 2 = 0
        · have h1 := row2_factor_bound_77 hm hcur_Γ hF_ir.1 hF_ir.2 ht0 hd2 (by omega) hon
          refine ⟨∅, ∅, fun _ => ∅, Finset.empty_subset _, Nat.zero_le _, ?_, by simp, by simp,
            fun _ h => absurd h (Finset.notMem_empty _)⟩
          rw [Finset.sdiff_empty]; dsimp only [costP1]; rw [hw_eq]; omega
        · obtain ⟨Γ_k, S_k, H, hksub, hSc, hcard, hH_irr, hHt1, hH_ndvd, hH_box, hSspec, hcovk⟩ :=
            row3_R3_bound_77 hm hcur_Γ B_8K30 B_PR0 B_24K1
              (by rw [h30_box]) (by rw [h30_box]) h30_sh (by rw [h30_sh, h30_sym, h30_need]; decide)
              (by rw [hPR_box]) (by rw [hPR_box]) hPR_sh (by rw [hPR_sh, hPR_sym, hPR_need]; decide)
              (by rw [h1_box]) (by rw [h1_box]) h1_sh hQ230_box hQ230_on BadPairs hBad
              (fun γ hγ => hnot_g2 γ (hcur_sub hγ))
              (fun W hWp hWht h30k hPRk hWQ ⟨γ, hγ, hWle⟩ => hBad_Q230_sep W hWp hWht h30k hPRk hWQ ⟨γ, hcur_sub hγ, hWle⟩)
              hF_ir.1 hF_ir.2 ht0 (by omega) hFW hon
          have hj2 : 2 ≤ (shape F).j := by
            have hne : F.support.Nonempty := MvPolynomial.support_nonempty.mpr hF_ir.1.ne_zero
            obtain ⟨m, hm, hm_eq⟩ := Finset.exists_mem_eq_sup F.support hne (fun u : Fin 4 →₀ ℕ => u 2)
            rw [← MvPolynomial.degreeOf_eq_sup] at hm_eq
            have hle := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun i c => i.val * c) hm
            rw [Finsupp.sum_fintype _ _ (fun _ => Nat.mul_zero _), Fin.sum_univ_four] at hle
            dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hle
            change _ ≤ (shape F).j at hle; omega
          have hFb1 : 1 ≤ (shape F).b := by
            have h := shape4_j_le_two_b_add_t (toGen F); rw [shape4_toGen] at h; omega
          let pickW : K → Ideal GeoJets := fun γ => if h : γ ∈ Γ_k then Classical.choose (hcovk γ h) else ⊥
          let Γ₂ : Ideal GeoJets → Finset K := fun W => Γ_k.filter fun γ => pickW γ = W
          have hpick_sp : ∀ γ (h : γ ∈ Γ_k), pickW γ ∈ S_k ∧ pickW γ ≤ markIdeal (extend (s γ)) ∧
              toGeneric (separant H) ∉ pickW γ ∧ Invariant H (pickW γ) ∧
              toGeneric (K1_13_6.membershipTest H) ∉ pickW γ ∧ atJet (separant H) (extend (s γ)) ≠ 0 ∧
              ∀ C : K1_13_6_3.JetIdeal,
                (divisorIdeal (pickW γ) (K1_13_6.membershipTest H)).IsMinimalPrime C →
                Invariant H C → ¬ C ≤ markIdeal (extend (s γ)) := fun γ h => by
            dsimp only [pickW]; rw [dite_eq_left h]; exact Classical.choose_spec (hcovk γ h)
          refine ⟨Γ_k, S_k, Γ₂, hksub, ?_, ?_, ?_, ?_, ?_⟩
          · dsimp only [scardF]; rw [hw_eq]; omega
          · dsimp only [costP1]; rw [hw_eq]; omega
          · intro W₁ _ W₂ _ hne; change Disjoint (Γ₂ W₁) (Γ₂ W₂)
            rw [Finset.disjoint_left]; intro γ h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          · ext γ; simp only [Finset.mem_biUnion, Γ₂, Finset.mem_filter]
            exact ⟨fun hγ => ⟨pickW γ, (hpick_sp γ hγ).1, hγ, rfl⟩, fun ⟨_, _, hγ, _⟩ => hγ⟩
          · intro W hW
            have hWs := hSspec W hW
            refine ⟨hWs.1, hWs.2.1, hgeo_to_kept W hWs.1 hWs.2.1 hWs.2.2.1, hWs.2.2.2.1,
              Finset.filter_subset _ _, fun γ hγ => by
                have hf := Finset.mem_filter.mp hγ; rw [← hf.2]; exact (hpick_sp γ hf.1).2.1,
              fun hcard2 => ?_⟩
            obtain ⟨γ₀, hγ₀⟩ := Finset.card_pos.mp (by omega : 0 < (Γ₂ W).card)
            have hf₀ := Finset.mem_filter.mp hγ₀
            have hsp₀ := hpick_sp γ₀ hf₀.1; rw [hf₀.2] at hsp₀
            have hprod_lt : (shape H).b * (shape F).b < K1.p :=
              (Nat.mul_le_mul hH_box.1 (by omega : (shape F).b ≤ 580)).trans_lt (by decide)
            exact ⟨goodSurface2b_of_witness_le500 hm hWs.1 hWs.2.1
              ((Finset.filter_subset _ _).trans (hksub.trans hcur_Γ))
              (fun γ hγ => by have hf := Finset.mem_filter.mp hγ; rw [← hf.2]; exact (hpick_sp γ hf.1).2.1)
              (desc_of_minPrime_pair hH_irr hHt1 hH_ndvd hprod_lt hWs.2.2.2.2)
              ⟨hH_box.1.trans (by decide), hH_box.2.1.trans (by decide), hH_box.2.2.trans (by decide)⟩
              (hWs.2.2.2.2.le (Ideal.subset_span (Or.inl rfl))) hsp₀.2.2.1 hsp₀.2.2.2.1 hsp₀.2.2.2.2.1
              (fun γ hγ => by have hf := Finset.mem_filter.mp hγ; exact (hpick_sp γ hf.1).2.2.2.2.2.1)
              (fun γ hγ C hCm hCinv => by
                have hf := Finset.mem_filter.mp hγ; rw [← hf.2] at hCm; exact (hpick_sp γ hf.1).2.2.2.2.2.2 C hCm hCinv)⟩
      · have ht1 : 1 ≤ (shape F).t := by omega
        by_cases hPR : IsKeptFactor B_PR0 (toGen F)
        · have hemp : Γ_cur = ∅ := Finset.eq_empty_of_forall_notMem fun γ hγ =>
            hnot_PR γ (hcur_sub hγ) F hF_ir.1 hF_ir.2 ht1 hPR (hon γ hγ)
          subst hemp
          exact ⟨∅, ∅, fun _ => ∅, Subset.refl _, Nat.zero_le _, Nat.zero_le _, by simp, by simp,
            fun _ h => absurd h (Finset.notMem_empty _)⟩
        · by_cases h230 : IsKeptFactor B_230 (toGen F)
          · obtain ⟨F₀, Q_PR, hass, hF₀_ir, hprop_pr, hFsep_bp, hQPR_bp, hQb, hQj, hQord⟩ :=
              hPR_pair F hF_ir.1 hF_ir.2 ht1 h230 hPR
            have hF₀_gen : Irreducible (toGen F₀) := hass.irreducible hF_ir.2
            have hsh_eq : shape F = shape F₀ := shape_eq_of_associated_toGen_r hF_ir.1.ne_zero hass
            have hF₀on : ∀ γ ∈ Γ_cur, atJet F₀ (extend (s γ)) = 0 := fun γ hγ => by
              have hmem : toGeneric F ∈ markIdeal (extend (s γ)) := K1_13_6_1.mem_markIdeal.mpr (hon γ hγ)
              exact K1_13_6_1.mem_markIdeal.mp ((mem_ideal_iff_of_associated_toGen hass _).mp hmem)
            have h230₀ : IsKeptFactor B_230 (toGen F₀) := fun r hr P hP =>
              (pow_dvd_pow_of_dvd hass.symm.dvd _).trans (h230 r hr P hP)
            by_cases h30 : IsKeptFactor B_8K30 (toGen F)
            · have h30₀ : IsKeptFactor B_8K30 (toGen F₀) := fun r hr P hP =>
                (pow_dvd_pow_of_dvd hass.symm.dvd _).trans (h30 r hr P hP)
              by_cases hpers : isPers24BShape2b (shape F).b (shape F).j (shape F).t = true
              · by_cases hk60 : IsKeptFactor B_24K60 (toGen F)
                · have hemp : Γ_cur = ∅ := Finset.eq_empty_of_forall_notMem fun γ hγ =>
                    hnot_T1 γ (hcur_sub hγ) F hF_ir.1 hF_ir.2 ht1 hpers hk60 (hon γ hγ)
                  subst hemp
                  exact ⟨∅, ∅, fun _ => ∅, Subset.refl _, Nat.zero_le _, Nat.zero_le _, by simp, by simp,
                    fun _ h => absurd h (Finset.notMem_empty _)⟩
                · have hnot60₀ : ¬ IsKeptFactor B_24K60 (toGen F₀) := fun hk => hk60 fun r hr P hP =>
                    (pow_dvd_pow_of_dvd hass.dvd _).trans (hk r hr P hP)
                  have hisp : isG230p30 F = true := by simp [isG230p30, ht1, h230, h30, hpers]
                  obtain ⟨Γ_k, S_k, Γ₂, hksub, hSc, hcard, hdisj, hcov, hSspec⟩ :=
                    g230_dispatch_pnp_R3_good2b hm hcur_Γ B_230 B_PR0 B_24K0 B_24K60 B_24K1
                      h230_box h230_sym h230_need h230_sh hPR_box hPR_sym hPR_need hPR_sh
                      h0_box h0_sym h0_need h0_sh h60_box h60_sh h1_box h1_sh
                      BadPairs hBad (fun γ hγ => hnot_g2 γ (hcur_sub hγ))
                      hF₀_ir hF₀_gen (hsh_eq ▸ ht1) h230₀ (hsh_eq ▸ hpers) hnot60₀
                      hprop_pr hFsep_bp hQPR_bp ⟨hQb, hQj⟩ (fun γ hγ hs => hQord γ (hcur_Γ hγ) hs) hF₀on
                  rw [← hsh_eq] at hSc hcard
                  refine ⟨Γ_k, S_k, Γ₂, hksub, hSc.trans hsc_of_bb, ?_, hdisj, hcov, fun W hW => ?_⟩
                  · dsimp only [costP1]; rw [hisp, ite_eq_left rfl, hw_eq]; omega
                  · have h := hSspec W hW
                    exact ⟨h.1, h.2.1, hgeo_to_kept W h.1 h.2.1 h.2.2.1,
                      (mem_ideal_iff_of_associated_toGen hass W).mpr h.2.2.2.1, h.2.2.2.2⟩
              · have hnp : isPers24BShape2b (shape F).b (shape F).j (shape F).t = false := by
                  cases h : isPers24BShape2b (shape F).b (shape F).j (shape F).t <;> simp_all
                have hnot22 : ¬ IsKeptFactor B_24K22_76 (toGen F) := fun hk => by
                  have := (isPers24B_of_kept_24K22 B_24K22_76 B_24K60 h22_box h22_sym h22_need h22_sh h60_sh
                    h60_same_U h60_same_max hF_ir.2 ht1 hk).1
                  rw [this] at hnp; exact Bool.noConfusion hnp
                have hnot22₀ : ¬ IsKeptFactor B_24K22_76 (toGen F₀) := fun hk => hnot22 fun r hr P hP =>
                  (pow_dvd_pow_of_dvd hass.dvd _).trans (hk r hr P hP)
                have his30 : isP30np F = true := by simp [isP30np, ht1, h230, h30, hnp]
                obtain ⟨Γ_k, S_k, Γ₂, hksub, hSc, hcard, hdisj, hcov, hSspec⟩ :=
                  g230_dispatch_p30_R3_np_good2b hm hcur_Γ B_230 B_PR0 B_8K30 B_24K0 B_24K22_76 B_24K1
                    h230_box h230_sym h230_need h230_sh hPR_box hPR_sym hPR_need hPR_sh
                    h30_box h30_sym h30_need h30_sh h0_box h0_sym h0_need h0_sh h22_box h22_sh h1_box h1_sh
                    BadPairs hBad (fun γ hγ => hnot_g2 γ (hcur_sub hγ))
                    hF₀_ir hF₀_gen (hsh_eq ▸ ht1) h230₀ h30₀ (hsh_eq ▸ hnp) hnot22₀
                    hprop_pr hFsep_bp hQPR_bp ⟨hQb, hQj⟩ (fun γ hγ hs => hQord γ (hcur_Γ hγ) hs) hF₀on
                rw [← hsh_eq] at hSc hcard
                refine ⟨Γ_k, S_k, Γ₂, hksub, hSc.trans hsc_of_bb, ?_, hdisj, hcov, fun W hW => ?_⟩
                · dsimp only [costP1]; rw [his30, ite_eq_left rfl, hw_eq]; omega
                · have h := hSspec W hW
                  exact ⟨h.1, h.2.1, hgeo_to_kept W h.1 h.2.1 h.2.2.1,
                    (mem_ideal_iff_of_associated_toGen hass W).mpr h.2.2.2.1, h.2.2.2.2⟩
            · have hnot30₀ : ¬ IsKeptFactor B_8K30 (toGen F₀) := fun hk => h30 fun r hr P hP =>
                (pow_dvd_pow_of_dvd hass.dvd _).trans (hk r hr P hP)
              obtain ⟨Γ_k, S_k, Γ₂, hksub, hSc, hcard, hdisj, hcov, hSspec⟩ :=
                g230_dispatch_not30_R3_good2b hm hcur_Γ B_230 B_8K0 B_8K30 B_24K1
                  h230_box h230_sym h230_need h230_sh h80_box h80_sym h80_need h80_sh
                  h30_box h30_sh h1_box h1_sh
                  BadPairs hBad (fun γ hγ => hnot_g2 γ (hcur_sub hγ))
                  hF₀_ir hF₀_gen (hsh_eq ▸ ht1) h230₀ hnot30₀
                  hprop_pr hFsep_bp hQPR_bp ⟨hQb, hQj⟩ (fun γ hγ hs => hQord γ (hcur_Γ hγ) hs) hF₀on
              rw [← hsh_eq] at hSc hcard
              refine ⟨Γ_k, S_k, Γ₂, hksub, hSc.trans hsc_of_bb, ?_, hdisj, hcov, fun W hW => ?_⟩
              · dsimp only [costP1]; rw [hw_eq]; omega
              · have h := hSspec W hW
                exact ⟨h.1, h.2.1, hgeo_to_kept W h.1 h.2.1 h.2.2.1,
                  (mem_ideal_iff_of_associated_toGen hass W).mpr h.2.2.2.1, h.2.2.2.2⟩
          · -- `1 ≤ t`, `¬ G230`, `isPers24BShape2b = true` (`m0`!)
            have hpers : isPers24BShape2b (shape F).b (shape F).j (shape F).t = true := by
              have h1 := (List.mem_filter.mp hFp1).2
              simp only [isP1, decide_eq_true_eq] at h1
              rcases h1 with h0 | h2 | hp
              · exact absurd h0 (by omega)
              · exact absurd h2 h230
              · exact hp
            by_cases hk60 : IsKeptFactor B_24K60 (toGen F)
            · have hemp : Γ_cur = ∅ := Finset.eq_empty_of_forall_notMem fun γ hγ =>
                hnot_T1 γ (hcur_sub hγ) F hF_ir.1 hF_ir.2 ht1 hpers hk60 (hon γ hγ)
              subst hemp
              exact ⟨∅, ∅, fun _ => ∅, Subset.refl _, Nat.zero_le _, Nat.zero_le _, by simp, by simp,
                fun _ h => absurd h (Finset.notMem_empty _)⟩
            · have hpers_sp : (shape F).j ≤ 10 ∧ (shape F).t ≤ 3 ∧
                  (shape F).b ≤ Koala6978.Jet4.Subcase2bPers24BDefs.maxPersistentB24B (shape F).j := by
                unfold isPers24BShape2b at hpers; simp only [Bool.and_eq_true, decide_eq_true_eq] at hpers
                exact ⟨hpers.1.2, hpers.1.1.1.2, hpers.2⟩
              by_cases hdvd230 : F ∣ Q_230
              · obtain ⟨F₀, hF₀_mem, hass, hsep_bp, _, _⟩ := hfacs_cov F hF_ir.1 hF_ir.2 ht1 hdvd230
                have hF₀_sp := hfacs_spec F₀ hF₀_mem
                have hF₀_gen : Irreducible (toGen F₀) := hass.irreducible hF_ir.2
                have hsh_eq : shape F = shape F₀ := shape_eq_of_associated_toGen_r hF_ir.1.ne_zero hass
                have hF₀on : ∀ γ ∈ Γ_cur, atJet F₀ (extend (s γ)) = 0 := fun γ hγ =>
                  K1_13_6_1.mem_markIdeal.mp ((mem_ideal_iff_of_associated_toGen hass _).mp
                    (K1_13_6_1.mem_markIdeal.mpr (hon γ hγ)))
                have hnot230₀ : ¬ IsKeptFactor B_230 (toGen F₀) := fun hk => h230 fun r hr P hP =>
                  (pow_dvd_pow_of_dvd hass.dvd _).trans (hk r hr P hP)
                have hnot60₀ : ¬ IsKeptFactor B_24K60 (toGen F₀) := fun hk => hk60 fun r hr P hP =>
                  (pow_dvd_pow_of_dvd hass.dvd _).trans (hk r hr P hP)
                obtain ⟨Q_F, hQF_ndvd, hQF_b, hQF_j, hQF_ord⟩ := exists_cut_of_not_kept_bank B_230 hF₀_gen hnot230₀
                rw [h230_box] at hQF_b hQF_j; dsimp only at hQF_b hQF_j; rw [h230_sh] at hQF_ord
                have hQF_t : (shape Q_F).t ≤ 43 := by
                  have h3 := shape4_three_t_le_j (toGen Q_F); rw [shape4_toGen] at h3; omega
                obtain ⟨Γ_k, S_k, Γ₂, hksub, hSc, hcard, hdisj, hcov, hSspec⟩ :=
                  m0_dispatch_R3_good2b hm hcur_Γ B_PR0 B_8K30 B_24K60 B_24K1
                    hPR_box hPR_sym hPR_need hPR_sh h30_box h30_sym h30_need h30_sh
                    h60_box h60_sh h1_box h1_sym h1_need h1_sh
                    BadPairs hBad (fun γ hγ => hnot_g2 γ (hcur_sub hγ))
                    BadPairs_24 hBad_24 (fun γ hγ => hnot_g2_24 γ (hcur_sub hγ))
                    (⟨hQF_b, hQF_j, hQF_t⟩ : InBox (shape Q_F) ⟨308, 129, 43⟩)
                    hF₀_sp.1 hF₀_gen (fun γ hγ hs => hQF_ord γ (hcur_Γ hγ) hs) (Or.inr hsep_bp)
                    (fun W hWp hWht h30k hPRk hF₀W _ ⟨γ, hγ, hWle⟩ => by
                      have hQ230W : toGeneric Q_230 ∈ W := by
                        obtain ⟨R, hR⟩ := hF₀_sp.2.2
                        rw [hR, ← genToGeo_toGen, map_mul, map_mul, genToGeo_toGen, genToGeo_toGen]
                        exact W.mul_mem_right _ hF₀W
                      exact hBad_Q230_sep W hWp hWht h30k hPRk hQ230W ⟨γ, hcur_sub hγ, hWle⟩)
                    (fun W hWp hWht hk1 hF₀W _ ⟨γ, hγ, hWle⟩ => by
                      have hQ230W : toGeneric Q_230 ∈ W := by
                        obtain ⟨R, hR⟩ := hF₀_sp.2.2
                        rw [hR, ← genToGeo_toGen, map_mul, map_mul, genToGeo_toGen, genToGeo_toGen]
                        exact W.mul_mem_right _ hF₀W
                      exact hBad_Q230_24 W hWp hWht (hkept22_of_kept1 W hk1) hQ230W ⟨γ, hcur_sub hγ, hWle⟩)
                    (hsh_eq ▸ ht1) (hsh_eq ▸ hpers_sp) hQF_ndvd hnot60₀ hF₀on
                rw [← hsh_eq] at hSc hcard
                have hk30_iff : IsKeptFactor B_8K30 (toGen F₀) ↔ IsKeptFactor B_8K30 (toGen F) :=
                  ⟨fun hk r hr P hP => (pow_dvd_pow_of_dvd hass.dvd _).trans (hk r hr P hP),
                   fun hk r hr P hP => (pow_dvd_pow_of_dvd hass.symm.dvd _).trans (hk r hr P hP)⟩
                refine ⟨Γ_k, S_k, Γ₂, hksub, hSc.trans hsc_of_bb, ?_, hdisj, hcov, fun W hW => ?_⟩
                · dsimp only [costP1]; rw [hw_eq]
                  by_cases hk30 : IsKeptFactor B_8K30 (toGen F)
                  · have hisng : isP30ng F = true := by simp [isP30ng, ht1, h230, hk30, hpers]
                    rw [ite_eq_left (hk30_iff.mpr hk30)] at hcard
                    rw [hisng, ite_eq_left rfl]; omega
                  · rw [ite_eq_right (mt hk30_iff.mp hk30)] at hcard; omega
                · have h := hSspec W hW
                  exact ⟨h.1, h.2.1, hgeo_to_kept W h.1 h.2.1 h.2.2.1,
                    (mem_ideal_iff_of_associated_toGen hass W).mpr h.2.2.2.1, h.2.2.2.2⟩
              · obtain ⟨Γ_k, S_k, Γ₂, hksub, hSc, hcard, hdisj, hcov, hSspec⟩ :=
                  m0_dispatch_R3_good2b hm hcur_Γ B_PR0 B_8K30 B_24K60 B_24K1
                    hPR_box hPR_sym hPR_need hPR_sh h30_box h30_sym h30_need h30_sh
                    h60_box h60_sh h1_box h1_sym h1_need h1_sh
                    BadPairs hBad (fun γ hγ => hnot_g2 γ (hcur_sub hγ))
                    BadPairs_24 hBad_24 (fun γ hγ => hnot_g2_24 γ (hcur_sub hγ))
                    hQ230_box hF_ir.1 hF_ir.2
                    (fun γ hγ _ => Koala6978.Jet4.Subcase2bAncillaryCore.orderAt_one_of_atJet_zero_core (hQ230_on γ (hcur_Γ hγ)))
                    (Or.inl fun γ hγ => hQ230_on γ (hcur_Γ hγ))
                    (fun W hWp hWht h30k hPRk _ hQW ⟨γ, hγ, hWle⟩ => hBad_Q230_sep W hWp hWht h30k hPRk hQW ⟨γ, hcur_sub hγ, hWle⟩)
                    (fun W hWp hWht hk1 _ hQW ⟨γ, hγ, hWle⟩ => hBad_Q230_24 W hWp hWht (hkept22_of_kept1 W hk1) hQW ⟨γ, hcur_sub hγ, hWle⟩)
                    ht1 hpers_sp hdvd230 hk60 hon
                refine ⟨Γ_k, S_k, Γ₂, hksub, hSc.trans hsc_of_bb, ?_, hdisj, hcov, fun W hW => ?_⟩
                · dsimp only [costP1]; rw [hw_eq]
                  by_cases hk30 : IsKeptFactor B_8K30 (toGen F)
                  · have hisng : isP30ng F = true := by simp [isP30ng, ht1, h230, hk30, hpers]
                    rw [ite_eq_left hk30] at hcard; rw [hisng, ite_eq_left rfl]; omega
                  · rw [ite_eq_right hk30] at hcard; omega
                · have h := hSspec W hW
                  exact ⟨h.1, h.2.1, hgeo_to_kept W h.1 h.2.1 h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)
  -- Phase 2: peel `fs_p2` (`1 ≤ t`, `¬ G230`, `¬ isPers24BShape2b`) via `seq_peel_mode2` + `rung_mode2_split_77`!
  let T_p2 := Γ_rem.image ZP_of
  have hcov_p2 : ∀ γ ∈ Γ_rem, ∃ ZP ∈ T_p2, (∃ F ∈ fs_p2, toGeneric F ∈ ZP) ∧ ZP ≤ markIdeal (extend (s γ)) := by
    intro γ hγ
    obtain ⟨F, hFfs, hFZ⟩ := hfs_cov (ZP_of γ) (Finset.mem_image_of_mem ZP_of (hrem_sub hγ))
    obtain ⟨F', hF'nd, hass⟩ := dedupAssoc_exists fs F hFfs
    have hF'Z : toGeneric F' ∈ ZP_of γ := (mem_ideal_iff_of_associated_toGen hass (ZP_of γ)).mp hFZ
    have hnotp1 : isP1 F' = false := by
      cases hp : isP1 F'
      · rfl
      · exfalso
        exact hrem_ne γ hγ F' (List.mem_filter.mpr ⟨hF'nd, hp⟩)
          (K1_13_6_1.mem_markIdeal.mp ((hZP_in γ (hrem_sub hγ)).2.2.2 hF'Z))
    exact ⟨ZP_of γ, Finset.mem_image_of_mem ZP_of hγ,
      ⟨F', List.mem_filter.mpr ⟨hF'nd, by rw [hnotp1]; rfl⟩, hF'Z⟩, (hZP_in γ (hrem_sub hγ)).2.2.2⟩
  let costP2 : Row 4 → ℕ := fun F => 1180000000000 * linWeight 1 7 0 (shape F)
  obtain ⟨Γ_bad2, S_p2, Γ₂_p2, hbad2_sub, hSp2_sub, hSp2_card, hbad2_card, hdisj_p2, hcov_p2_eq, hSp2_spec⟩ :=
    seq_peel_mode2 hm B_24K1 fs_p2 Γ_rem (hrem_sub.trans hsub) T_p2 hcov_p2 costP2 scardF (by
      intro F hFp2 Γ_cur T_cur hcur_sub hTcur_sub hTF hcov_cur
      have hFp2f := List.mem_filter.mp hFp2
      have hFnd : F ∈ fs_nd := hFp2f.1
      have hF_ir := hnd_irr F hFnd
      have hnotp1 : ¬ ((shape F).t = 0 ∨ IsKeptFactor B_230 (toGen F) ∨
          isPers24BShape2b (shape F).b (shape F).j (shape F).t = true) := by
        have h1 : isP1 F = false := by simpa using hFp2f.2
        simpa [isP1] using h1
      have ht1 : 1 ≤ (shape F).t := by omega
      have hnot230 : ¬ IsKeptFactor B_230 (toGen F) := fun h => hnotp1 (Or.inr (Or.inl h))
      have hnp : isPers24BShape2b (shape F).b (shape F).j (shape F).t = false := by
        cases h : isPers24BShape2b (shape F).b (shape F).j (shape F).t
        · rfl
        · exact absurd (Or.inr (Or.inr h)) hnotp1
      have hsh := shape4_toGen F
      have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
      have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
        have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
      have hb1 : 1 ≤ (shape F).b := by omega
      have hw_eq : linWeight 1 7 0 (shape F) = (shape F).b + 7 * (shape F).j := by unfold linWeight; simp
      have hFW : (shape F).b + 7 * (shape F).j ≤ 580 := by
        have h1 : linWeight 1 7 0 (shape F) ≤ (fs_nd.map fun G => linWeight 1 7 0 (shape G)).sum :=
          List.le_sum_of_mem (List.mem_map.mpr ⟨F, hFnd, rfl⟩)
        rw [hw_eq] at h1; omega
      have hcur_22 : Γ_cur ⊆ Γ_24K22 := hcur_sub.trans hrem_sub
      have hcur_Γ : Γ_cur ⊆ Γ := hcur_22.trans hsub
      obtain ⟨tb0, tb1, tj0, tj1, tt0, tt1, mode, M, we,
        hb0', hb1', hj0', hj1', ht0', ht1'', htb1_580, htj1_82, h3tt1, htb0_1, htj0_3, htt0_1, hleaf⟩ :=
        checkRungR3Tree76_sound treeR3_zeroAnc_76 1 559 3 82 1 27
          (shape F).b (shape F).j (shape F).t treeR3_zeroAnc_76_ok
          hb1 (by omega) (by omega) (by omega) ht1 (by omega) hb1 le_rfl h3t hjt hFW
      -- Since `isPers24BShape2b = false`, `mode = 0` is impossible by `maxPersistentB24B_antitone`!
      have hmode2 : mode = 2 ∧ 1 ≤ M ∧ 1 ≤ we ∧
          Koala6978.Jet4.Subcase2bBoxUb.checkFactorFailBox4Weff 32160 13920 4320 tb0 tj0 tt0 1911342284634230
            (layerNeed24000_6976 - 22 * 1911342284634230) M we = true ∧
          rungZeroAncLeafCost tb1 tj1 tt1 2 2 M we (32160, 13920, 0) 2 ≤ 1180000000000 * ((shape F).b + 7 * (shape F).j) := by
        rcases hleaf with ⟨_, hj10, htt3, hmb⟩ | h2
        · exfalso
          have hmb' := hmb.trans (maxPersistentB24B_antitone (shape F).j tj1 (by omega) hj1' hj10)
          have htrue : isPers24BShape2b (shape F).b (shape F).j (shape F).t = true := by
            unfold isPers24BShape2b; simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨⟨⟨⟨ht1, by omega⟩, h3t⟩, by omega⟩, hb1'.trans hmb'⟩
          rw [htrue] at hnp; exact Bool.noConfusion hnp
        · exact h2
      have hnot22 : ¬ IsKeptFactor B_24K22_76 (toGen F) := fun hk => by
        have := (isPers24B_of_kept_24K22 B_24K22_76 B_24K60 h22_box h22_sym h22_need h22_sh h60_sh
          h60_same_U h60_same_max hF_ir.2 ht1 hk).1
        rw [this] at hnp; exact Bool.noConfusion hnp
      have hnot1 : ¬ IsKeptFactor B_24K1 (toGen F) := hnot_1_of_not_22 _ hnot22
      have ht_lt : (shape F).t < K1.p := lt_of_le_of_lt (by omega : (shape F).t ≤ 27) (by decide)
      obtain ⟨S_F, hSF_card, _, hSF_cov⟩ := kept_24K1_surfaces_on_factor_card_le B_24K1 h1_box h1_sh
        hF_ir.1 hF_ir.2 ht1 ht_lt hnot1
      have hSF_scard : S_F.card ≤ scardF F := by
        have hbb : (shape F).b * (shape F).b ≤ (shape F).b * 580 := Nat.mul_le_mul_left _ (by omega)
        dsimp only [scardF]; rw [hw_eq]; omega
      have hTcur_all : ∀ ZP ∈ T_cur, ZP.IsPrime ∧ ZP.height = 2 ∧ IsKeptSurface B_24K22_76 ZP ∧
          ∃ γ ∈ Γ_24K22, ZP ≤ markIdeal (extend (s γ)) := fun ZP hZP => by
        obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp (hTcur_sub hZP)
        have h := hZP_in γ (hrem_sub hγ)
        exact ⟨h.1, h.2.1, h.2.2.1, γ, hrem_sub hγ, h.2.2.2⟩
      -- Helper converting `(Γ_k, S_k, gOf)` from `rung_mode2_split_77` into pairwise-disjoint `(Γ_k, S_k, Γ₂)` with `GoodSurface2b`!
      have hwrap : ∀ {F' : Row 4} (hF'_irr : Irreducible F') (hF'_t1 : 1 ≤ (shape F').t)
          (hass : Associated (toGen F) (toGen F'))
          (Γ_k : Finset K) (S_k : Finset (Ideal GeoJets)) (gOf : Ideal GeoJets → Row 4),
          Γ_k ⊆ Γ_cur → S_k ⊆ T_cur →
          (Γ_cur \ Γ_k).card ≤ rungZeroAncLeafCost tb1 tj1 tt1 2 2 M we (32160, 13920, 0) 2 →
          (∀ W ∈ S_k, toGeneric F' ∈ W ∧ IsKeptSurface B_24K1 W ∧
            (∃ Q_d : Row 4, ¬ F' ∣ Q_d ∧ (shape F').b * (shape Q_d).b < K1.p ∧ (intersectionIdeal F' Q_d).IsMinimalPrime W) ∧
            InBox (shape (gOf W)) ⟨tb1, tj1, tt1⟩ ∧ toGeneric (gOf W) ∈ W ∧ toGeneric (separant (gOf W)) ∉ W ∧
            Invariant (gOf W) W ∧ toGeneric (K1_13_6.membershipTest (gOf W)) ∉ W) →
          (∀ γ ∈ Γ_k, ∃ W ∈ S_k, W ≤ markIdeal (extend (s γ)) ∧
            atJet (separant (gOf W)) (extend (s γ)) ≠ 0 ∧
            ∀ C : K1_13_6_3.JetIdeal,
              (divisorIdeal W (K1_13_6.membershipTest (gOf W))).IsMinimalPrime C →
              Invariant (gOf W) C → ¬ C ≤ markIdeal (extend (s γ))) →
          ∃ (Γ_k' : Finset K) (S_k' : Finset (Ideal GeoJets)) (Γ₂ : Ideal GeoJets → Finset K),
            Γ_k' ⊆ Γ_cur ∧ S_k' ⊆ T_cur ∧ S_k'.card ≤ scardF F ∧ (Γ_cur \ Γ_k').card ≤ costP2 F ∧
            (S_k' : Set (Ideal GeoJets)).PairwiseDisjoint Γ₂ ∧ Γ_k' = S_k'.biUnion Γ₂ ∧
            ∀ W ∈ S_k', W.IsPrime ∧ W.height = 2 ∧ IsKeptSurface B_24K1 W ∧
              Γ₂ W ⊆ Γ_k' ∧ (∀ γ ∈ Γ₂ W, W ≤ markIdeal (extend (s γ))) ∧
              (2 ≤ (Γ₂ W).card → Nonempty (GoodSurface2b hm W (Γ₂ W))) := by
        intro F' hF'_irr hF'_t1 hass Γ_k S_k gOf hksub hSsub hcard hSsp hcovk
        let pickW : K → Ideal GeoJets := fun γ => if h : γ ∈ Γ_k then Classical.choose (hcovk γ h) else ⊥
        let Γ₂ : Ideal GeoJets → Finset K := fun W => Γ_k.filter fun γ => pickW γ = W
        have hpick_sp : ∀ γ (h : γ ∈ Γ_k), pickW γ ∈ S_k ∧ pickW γ ≤ markIdeal (extend (s γ)) ∧
            atJet (separant (gOf (pickW γ))) (extend (s γ)) ≠ 0 ∧
            ∀ C : K1_13_6_3.JetIdeal,
              (divisorIdeal (pickW γ) (K1_13_6.membershipTest (gOf (pickW γ)))).IsMinimalPrime C →
              Invariant (gOf (pickW γ)) C → ¬ C ≤ markIdeal (extend (s γ)) := fun γ h => by
          dsimp only [pickW]; rw [dite_eq_left h]; exact Classical.choose_spec (hcovk γ h)
        have hSk_sub_SF : S_k ⊆ S_F := fun W hW => by
          have hT := hTcur_all W (hSsub hW)
          have hS := hSsp W hW
          exact hSF_cov W hT.1 hT.2.1 hS.2.1 ((mem_ideal_iff_of_associated_toGen hass W).mpr hS.1)
        refine ⟨Γ_k, S_k, Γ₂, hksub, hSsub, (Finset.card_le_card hSk_sub_SF).trans hSF_scard,
          hcard.trans (by dsimp only [costP2]; rw [hw_eq]; exact hmode2.2.2.2.2), ?_, ?_, ?_⟩
        · intro W₁ _ W₂ _ hne; change Disjoint (Γ₂ W₁) (Γ₂ W₂)
          rw [Finset.disjoint_left]; intro γ h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        · ext γ; simp only [Finset.mem_biUnion, Γ₂, Finset.mem_filter]
          exact ⟨fun hγ => ⟨pickW γ, (hpick_sp γ hγ).1, hγ, rfl⟩, fun ⟨_, _, hγ, _⟩ => hγ⟩
        · intro W hW
          have hT := hTcur_all W (hSsub hW)
          have hS := hSsp W hW
          obtain ⟨Q_d, hndvd_d, hprod_d, hmin_d⟩ := hS.2.2.1
          have hg_box := hS.2.2.2.1
          refine ⟨hT.1, hT.2.1, hS.2.1, Finset.filter_subset _ _,
            fun γ hγ => by have hf := Finset.mem_filter.mp hγ; rw [← hf.2]; exact (hpick_sp γ hf.1).2.1,
            fun _ => ⟨goodSurface2b_of_witness_le500 hm hT.1 hT.2.1
              ((Finset.filter_subset _ _).trans (hksub.trans hcur_Γ))
              (fun γ hγ => by have hf := Finset.mem_filter.mp hγ; rw [← hf.2]; exact (hpick_sp γ hf.1).2.1)
              (desc_of_minPrime_pair hF'_irr hF'_t1 hndvd_d hprod_d hmin_d)
              ⟨hg_box.1.trans (by dsimp only; omega), hg_box.2.1.trans (by dsimp only; omega),
                hg_box.2.2.trans (by dsimp only; omega)⟩
              hS.2.2.2.2.1 hS.2.2.2.2.2.1 hS.2.2.2.2.2.2.1 hS.2.2.2.2.2.2.2
              (fun γ hγ => by have hf := Finset.mem_filter.mp hγ; rw [← hf.2]; exact (hpick_sp γ hf.1).2.2.1)
              (fun γ hγ C hCm hCinv => by
                have hf := Finset.mem_filter.mp hγ
                have hCm' : (divisorIdeal (pickW γ) (K1_13_6.membershipTest (gOf (pickW γ)))).IsMinimalPrime C := by
                  simpa only [hf.2] using hCm
                have hCinv' : Invariant (gOf (pickW γ)) C := by simpa only [hf.2] using hCinv
                exact (hpick_sp γ hf.1).2.2.2 C hCm' hCinv')⟩⟩
      by_cases hdvd230 : F ∣ Q_230
      · obtain ⟨F₀, hF₀_mem, hass, _, hsep_bp24, hsep_tw2⟩ := hfacs_cov F hF_ir.1 hF_ir.2 ht1 hdvd230
        have hF₀_sp := hfacs_spec F₀ hF₀_mem
        have hF₀_gen : Irreducible (toGen F₀) := hass.irreducible hF_ir.2
        have hsh_eq : shape F = shape F₀ := shape_eq_of_associated_toGen_r hF_ir.1.ne_zero hass
        have hnot230₀ : ¬ IsKeptFactor B_230 (toGen F₀) := fun hk => hnot230 fun r hr P hP =>
          (pow_dvd_pow_of_dvd hass.dvd _).trans (hk r hr P hP)
        obtain ⟨Q_F, hQF_ndvd, hQF_b, hQF_j, hQF_ord⟩ := exists_cut_of_not_kept_bank B_230 hF₀_gen hnot230₀
        rw [h230_box] at hQF_b hQF_j; dsimp only at hQF_b hQF_j; rw [h230_sh] at hQF_ord
        have hQF_t : (shape Q_F).t ≤ 43 := by
          have h3 := shape4_three_t_le_j (toGen Q_F); rw [shape4_toGen] at h3; omega
        obtain ⟨Γ_k, S_k, gOf, hksub, hSsub, hcard, hSsp, hcovk⟩ := rung_mode2_split_77 hm hcur_Γ
          B_24K22_76 B_24K1 2
          (by rw [h22_box]; rfl) (by rw [h22_box]; rfl) (by rw [h22_box]; decide)
          (by rw [h22_box]; decide) (by rw [h22_box]; decide)
          (by rw [h22_sym]; decide) (by rw [h22_need, h22_sh, h22_sym]; decide)
          (c_out := (32160, 13920, 0)) (by rw [h1_box]) (by rw [h1_box])
          ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by decide) (by decide) h1_sh
          (⟨hQF_b, hQF_j, hQF_t⟩ : InBox (shape Q_F) ⟨308, 129, 43⟩) true
          BadPairs_24 hBad_24 (fun γ hγ => hnot_g2_24 γ (hcur_22 hγ))
          hF₀_sp.1 hF₀_gen hQF_ndvd
          ⟨hsep_bp24, hsep_tw2, fun γ hγ hs => atJet_zero_of_orderAt_pos le_rfl (hQF_ord γ hγ hs)⟩
          (b0 := tb0) (b1 := tb1) (j0 := tj0) (j1 := tj1) (t0 := tt0) (t1 := tt1)
          ⟨hsh_eq ▸ hb1', hsh_eq ▸ hj1', hsh_eq ▸ ht1''⟩
          ⟨hsh_eq ▸ hb0', hsh_eq ▸ hj0', hsh_eq ▸ ht0'⟩
          (hsh_eq ▸ ht1) (by omega) (by omega) (by omega) h3tt1 (by omega) (by omega)
          T_cur (fun ZP hZP => by
            have hT := hTcur_all ZP hZP
            refine ⟨hT.1, hT.2.1, hT.2.2.1, fun _ => ?_⟩
            have hF₀Z : toGeneric F₀ ∈ ZP := (mem_ideal_iff_of_associated_toGen hass ZP).mp (hTF ZP hZP)
            have hQ230Z : toGeneric Q_230 ∈ ZP := by
              obtain ⟨R, hR⟩ := hF₀_sp.2.2
              rw [hR, ← genToGeo_toGen, map_mul, map_mul, genToGeo_toGen, genToGeo_toGen]
              exact ZP.mul_mem_right _ hF₀Z
            exact hBad_Q230_24 ZP hT.1 hT.2.1 hT.2.2.1 hQ230Z hT.2.2.2)
          (fun γ hγ => by
            obtain ⟨ZP, hZP, hZle⟩ := hcov_cur γ hγ
            exact ⟨ZP, hZP, (mem_ideal_iff_of_associated_toGen hass ZP).mp (hTF ZP hZP), hZle⟩)
          hmode2.2.1 hmode2.2.2.1
          (by rw [h22_box, h22_sym, h22_need, h22_sh]; exact hmode2.2.2.2.1)
        rw [h1_sh] at hcard
        exact hwrap hF₀_sp.1 (hsh_eq ▸ ht1) hass Γ_k S_k gOf hksub hSsub hcard hSsp hcovk
      · obtain ⟨Γ_k, S_k, gOf, hksub, hSsub, hcard, hSsp, hcovk⟩ := rung_mode2_split_77 hm hcur_Γ
          B_24K22_76 B_24K1 2
          (by rw [h22_box]; rfl) (by rw [h22_box]; rfl) (by rw [h22_box]; decide)
          (by rw [h22_box]; decide) (by rw [h22_box]; decide)
          (by rw [h22_sym]; decide) (by rw [h22_need, h22_sh, h22_sym]; decide)
          (c_out := (32160, 13920, 0)) (by rw [h1_box]) (by rw [h1_box])
          ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by decide) (by decide) h1_sh
          hQ230_box false
          BadPairs_24 hBad_24 (fun γ hγ => hnot_g2_24 γ (hcur_22 hγ))
          hF_ir.1 hF_ir.2 hdvd230 hQ230_on
          (b0 := tb0) (b1 := tb1) (j0 := tj0) (j1 := tj1) (t0 := tt0) (t1 := tt1)
          ⟨hb1', hj1', ht1''⟩ ⟨hb0', hj0', ht0'⟩
          ht1 (by omega) (by omega) (by omega) h3tt1 (by omega) (by omega)
          T_cur (fun ZP hZP => by
            have hT := hTcur_all ZP hZP
            exact ⟨hT.1, hT.2.1, hT.2.2.1, fun hQ => hBad_Q230_24 ZP hT.1 hT.2.1 hT.2.2.1 hQ hT.2.2.2⟩)
          (fun γ hγ => by
            obtain ⟨ZP, hZP, hZle⟩ := hcov_cur γ hγ
            exact ⟨ZP, hZP, hTF ZP hZP, hZle⟩)
          hmode2.2.1 hmode2.2.2.1
          (by rw [h22_box, h22_sym, h22_need, h22_sh]; exact hmode2.2.2.2.1)
        rw [h1_sh] at hcard
        exact hwrap hF_ir.1 ht1 (Associated.refl _) Γ_k S_k gOf hksub hSsub hcard hSsp hcovk)
  -- Combine Phase 1 (`S_p1`, `Γ₂_p1`) and Phase 2 (`S_p2`, `Γ₂_p2`)!
  have hdisj_S : Disjoint S_p1 S_p2 := by
    rw [Finset.disjoint_left]; intro W h1 h2
    obtain ⟨F, hFp1, hFW⟩ := (hSp1_spec W h1).2.2.2.1
    obtain ⟨γ, hγ⟩ := (hSp2_spec W h2).2.2.2.1
    have hγ_rem : γ ∈ Γ_rem := Finset.sdiff_subset ((hSp2_spec W h2).2.2.2.2.1 hγ)
    exact hrem_ne γ hγ_rem F hFp1 (K1_13_6_1.mem_markIdeal.mp ((hSp2_spec W h2).2.2.2.2.2.1 γ hγ hFW))
  let Γ_bad := Γ_bad1 ∪ Γ_bad2
  let S_keep := S_p1 ∪ S_p2
  let Γ₂ : Ideal GeoJets → Finset K := fun W => if W ∈ S_p1 then Γ₂_p1 W else Γ₂_p2 W
  have h1_sub : Γ_24K22 \ (Γ_rem ∪ Γ_bad1) ⊆ Γ_24K22 \ Γ_bad := fun γ hγ => by
    have hd := Finset.mem_sdiff.mp hγ
    refine Finset.mem_sdiff.mpr ⟨hd.1, fun hb => ?_⟩
    rcases Finset.mem_union.mp hb with hb1 | hb2
    · exact hd.2 (Finset.mem_union_right _ hb1)
    · exact hd.2 (Finset.mem_union_left _ (hbad2_sub hb2))
  have h2_sub : Γ_rem \ Γ_bad2 ⊆ Γ_24K22 \ Γ_bad := fun γ hγ => by
    have hd := Finset.mem_sdiff.mp hγ
    refine Finset.mem_sdiff.mpr ⟨hrem_sub hd.1, fun hb => ?_⟩
    rcases Finset.mem_union.mp hb with hb1 | hb2
    · exact Finset.disjoint_left.mp hdisj_rb1 hd.1 hb1
    · exact hd.2 hb2
  have hdisj_k : Disjoint (Γ_24K22 \ (Γ_rem ∪ Γ_bad1)) (Γ_rem \ Γ_bad2) := by
    rw [Finset.disjoint_left]; intro γ h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_left _ (Finset.sdiff_subset h2))
  have hcov_all : Γ_24K22 \ Γ_bad = S_keep.biUnion Γ₂ := by
    have hpart : Γ_24K22 \ Γ_bad = (Γ_24K22 \ (Γ_rem ∪ Γ_bad1)) ∪ (Γ_rem \ Γ_bad2) := by
      ext γ; constructor
      · intro hγ
        have hd := Finset.mem_sdiff.mp hγ
        by_cases hr : γ ∈ Γ_rem
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hr, fun hb2 => hd.2 (Finset.mem_union_right _ hb2)⟩)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hd.1, fun hu => by
            rcases Finset.mem_union.mp hu with hr' | hb1; exact hr hr'; exact hd.2 (Finset.mem_union_left _ hb1)⟩)
      · intro hγ; rcases Finset.mem_union.mp hγ with h1 | h2; exact h1_sub h1; exact h2_sub h2
    rw [hpart, hcov_p1, hcov_p2_eq, show S_keep = S_p1 ∪ S_p2 from rfl, Finset.union_biUnion]
    congr 1
    · exact Finset.biUnion_congr rfl fun W hW => (ite_eq_left hW).symm
    · exact Finset.biUnion_congr rfl fun W hW => (ite_eq_right (Finset.disjoint_right.mp hdisj_S hW)).symm
  have hw_split : (fs_p1.map fun F => linWeight 1 7 0 (shape F)).sum +
      (fs_p2.map fun F => linWeight 1 7 0 (shape F)).sum =
      (fs_nd.map fun F => linWeight 1 7 0 (shape F)).sum :=
    list_sum_filter_add_not fs_nd isP1 (fun F => linWeight 1 7 0 (shape F))
  have hS_card : S_keep.card ≤ 20000000 := by
    have h1 : S_keep.card ≤ (fs_p1.map scardF).sum + (fs_p2.map scardF).sum :=
      (Finset.card_union_le S_p1 S_p2).trans (Nat.add_le_add hSp1_card hSp2_card)
    have h2 : (fs_p1.map scardF).sum + (fs_p2.map scardF).sum =
        32740 * (fs_nd.map fun F => linWeight 1 7 0 (shape F)).sum := by
      dsimp only [scardF]; rw [list_map_mul_sum, list_map_mul_sum, ← Nat.mul_add, hw_split]
    have h3 : 32740 * 580 ≤ 20000000 := by norm_num
    omega
  have hbad_card : Γ_bad.card + 1180000000000 * (K_200.map fun F => linWeight 1 7 0 (shape F)).sum ≤
      684400000000000 +
      290000000000 * (∑ G ∈ G230_p_30, linWeight 1 7 0 (shape G)) +
      155000000000 * (∑ G ∈ P30_G230_np, linWeight 1 7 0 (shape G)) +
      290000000000 * (∑ G ∈ P30_nonG230, linWeight 1 7 0 (shape G)) := by
    have h1 : Γ_bad.card ≤ (fs_p1.map costP1).sum + (fs_p2.map costP2).sum :=
      (Finset.card_union_le Γ_bad1 Γ_bad2).trans (Nat.add_le_add hbad1_card hbad2_card)
    have hp1_eq : (fs_p1.map costP1).sum =
        1180000000000 * (fs_p1.map fun F => linWeight 1 7 0 (shape F)).sum +
        290000000000 * ((fs_p1.filter isG230p30).map fun F => linWeight 1 7 0 (shape F)).sum +
        155000000000 * ((fs_p1.filter isP30np).map fun F => linWeight 1 7 0 (shape F)).sum +
        290000000000 * ((fs_p1.filter isP30ng).map fun F => linWeight 1 7 0 (shape F)).sum := by
      dsimp only [costP1]
      rw [list_map_add_sum, list_map_add_sum, list_map_add_sum, list_map_mul_sum,
        list_sum_filter_ite, list_sum_filter_ite, list_sum_filter_ite,
        list_map_mul_sum, list_map_mul_sum, list_map_mul_sum]
    have hp2_eq : (fs_p2.map costP2).sum =
        1180000000000 * (fs_p2.map fun F => linWeight 1 7 0 (shape F)).sum := by
      dsimp only [costP2]; rw [list_map_mul_sum]
    have hpw_p1 : fs_p1.Pairwise fun A B => ¬ Associated (toGen A) (toGen B) := hnd_pw.filter isP1
    have h1_le : ((fs_p1.filter isG230p30).map fun F => linWeight 1 7 0 (shape F)).sum ≤
        ∑ G ∈ G230_p_30, linWeight 1 7 0 (shape G) :=
      list_pw_map_w17_le_finset (hpw_p1.filter isG230p30)
        (fun F hF => (hnd_irr F (List.mem_filter.mp (List.mem_filter.mp hF).1).1).1)
        (fun F hF => by
          have hf := List.mem_filter.mp hF
          have hsp : 1 ≤ (shape F).t ∧ IsKeptFactor B_230 (toGen F) ∧ IsKeptFactor B_8K30 (toGen F) ∧
              isPers24BShape2b (shape F).b (shape F).j (shape F).t = true := by
            simpa [isG230p30] using hf.2
          have hir := hnd_irr F (List.mem_filter.mp hf.1).1
          exact hG230_p30_cov F hir.1 hir.2 hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2)
    have h2_le : ((fs_p1.filter isP30np).map fun F => linWeight 1 7 0 (shape F)).sum ≤
        ∑ G ∈ P30_G230_np, linWeight 1 7 0 (shape G) :=
      list_pw_map_w17_le_finset (hpw_p1.filter isP30np)
        (fun F hF => (hnd_irr F (List.mem_filter.mp (List.mem_filter.mp hF).1).1).1)
        (fun F hF => by
          have hf := List.mem_filter.mp hF
          have hsp : 1 ≤ (shape F).t ∧ IsKeptFactor B_230 (toGen F) ∧ IsKeptFactor B_8K30 (toGen F) ∧
              isPers24BShape2b (shape F).b (shape F).j (shape F).t = false := by
            simpa [isP30np] using hf.2
          have hir := hnd_irr F (List.mem_filter.mp hf.1).1
          exact hP30_np_cov F hir.1 hir.2 hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2)
    have h3_le : ((fs_p1.filter isP30ng).map fun F => linWeight 1 7 0 (shape F)).sum ≤
        ∑ G ∈ P30_nonG230, linWeight 1 7 0 (shape G) :=
      list_pw_map_w17_le_finset (hpw_p1.filter isP30ng)
        (fun F hF => (hnd_irr F (List.mem_filter.mp (List.mem_filter.mp hF).1).1).1)
        (fun F hF => by
          have hf := List.mem_filter.mp hF
          have hsp : 1 ≤ (shape F).t ∧ ¬ IsKeptFactor B_230 (toGen F) ∧ IsKeptFactor B_8K30 (toGen F) ∧
              isPers24BShape2b (shape F).b (shape F).j (shape F).t = true := by
            simpa [isP30ng] using hf.2
          have hir := hnd_irr F (List.mem_filter.mp hf.1).1
          exact hP30_ng_cov F hir.1 hir.2 hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2)
    have h1180 : 1180000000000 * (fs_nd.map fun F => linWeight 1 7 0 (shape F)).sum +
        1180000000000 * (K_200.map fun F => linWeight 1 7 0 (shape F)).sum ≤ 684400000000000 := by
      have hmul := Nat.mul_le_mul_left 1180000000000 hnd_sum
      have : 1180000000000 * 580 = 684400000000000 := by norm_num
      omega
    have hm1 := Nat.mul_le_mul_left 290000000000 h1_le
    have hm2 := Nat.mul_le_mul_left 155000000000 h2_le
    have hm3 := Nat.mul_le_mul_left 290000000000 h3_le
    omega
  refine ⟨Γ_bad, S_keep, Γ₂, Finset.union_subset hbad1_sub (hbad2_sub.trans hrem_sub),
    hS_card, hbad_card, ?_, hcov_all, ?_⟩
  · intro W₁ h1 W₂ h2 hne
    change Disjoint (Γ₂ W₁) (Γ₂ W₂)
    rcases Finset.mem_union.mp h1 with h1a | h1b <;> rcases Finset.mem_union.mp h2 with h2a | h2b
    · dsimp only [Γ₂]; rw [ite_eq_left h1a, ite_eq_left h2a]; exact hdisj_p1 h1a h2a hne
    · dsimp only [Γ₂]; rw [ite_eq_left h1a, ite_eq_right (Finset.disjoint_right.mp hdisj_S h2b)]
      exact hdisj_k.mono (hSp1_spec W₁ h1a).2.2.2.2.2.1 (hSp2_spec W₂ h2b).2.2.2.2.1
    · dsimp only [Γ₂]; rw [ite_eq_right (Finset.disjoint_right.mp hdisj_S h1b), ite_eq_left h2a]
      exact hdisj_k.symm.mono (hSp2_spec W₁ h1b).2.2.2.2.1 (hSp1_spec W₂ h2a).2.2.2.2.2.1
    · dsimp only [Γ₂]; rw [ite_eq_right (Finset.disjoint_right.mp hdisj_S h1b),
        ite_eq_right (Finset.disjoint_right.mp hdisj_S h2b)]
      exact hdisj_p2 h1b h2b hne
  · intro W hW
    rcases Finset.mem_union.mp hW with h1 | h2
    · have h := hSp1_spec W h1
      have hG2 : Γ₂ W = Γ₂_p1 W := ite_eq_left h1
      rw [hG2]
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1.trans h1_sub, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
    · have h := hSp2_spec W h2
      have hG2 : Γ₂ W = Γ₂_p2 W := ite_eq_right (Finset.disjoint_right.mp hdisj_S h2)
      rw [hG2]
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.trans h2_sub, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

end
end Koala6978.Jet4.Subcase2bAncRungs

end

-- merged module: Jet4_Subcase2bAncAnchor
section
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 1200000
set_option maxRecDepth 30000

/-!
# `Anchor66` (`m = 66` Row-5 Anchor) Bound for Operation Mog-6976 (`Jet4_Subcase2bAncAnchor`)

Factors `P_anc : Row 5` from `anchor66_exists_xdeg` (`B ≤ 88, J ≤ 41, H ≤ 8`) in `GeoJets5`:
- `h ≥ 1` factors `f`:
  - Regular marks (`atJet (leadRow4 f) ≠ 0`): `case2a_factor_bound_77` (`≤ case2aRegCost60 88 j_f h_f`),
  - Lead marks (`atJet (leadRow4 f) = 0`): factor `leadRow4 f` (`b ≤ b_f - h_f, j ≤ j_f - 4*h_f`) in `GenJets`.
- `h = 0` factors `f`: lower directly to `Row 4`.
- Every resulting `Row 4` factor `F`:
  - `t = 0`: `row2_factor_bound_30` or `row3_oneshot_bound_77` + `row3_anchor66_ok_a/b/c` (`≤ 30 B * W17(F)`),
  - `t ≥ 1, ¬ G_230`: `anchor66_row4_ng_bound_76` (`≤ 32 B * W17(F)`),
  - `t ≥ 1, G_230 ∩ Pers24B`: `anchor66_row4_g230_pers_bound_76` (`≤ 56 B * W17(F) = 30 B + 26 B` deduped via `G230_p`),
  - `t ≥ 1, G_230 \ Pers24B`: `anchor66_row4_g230_np_bound_76` (`≤ 155 B * W17(F) = 30 B + 125 B` deduped via `G230_np`).

Final bound (`anchor66_bound_76`):
`Γ_in.card ≤ 79,750,000,000,000 + 26,000,000,000 * W17(G230_p) + 125,000,000,000 * W17(G230_np)`.
-/

namespace Koala6978.Jet4.Subcase2bAncAnchor

noncomputable section

open Finset MvPolynomial
open K1 (I K)
open K1_13 (Geom Row Shape shape InBox extend atJet OrderAt indexDegree)
open K1_13_6 (GenericField GeoField GeoJets toGeneric markIdeal)
open Koala6978.Jet4 (Row5 GeoJets5 toGenericField5 evalGeneric5 polyToGeneric polyToGeneric_injective
  toGenericField5_injective support_toGenericField5 totalDegree_toGenericField5
  evalGeneric5_toGenericField5 atJet_eq_zero_iff_evalGeneric5)
open Koala6978.Jet4.Descent (Messages6977 pr714LayerNeed77 liftRow4To5)
open Koala6978.Jet4.Subcase2bCore (shape4 shape4_mul_eq linWeight)
open Koala6978.Jet4.Subcase2b (GenJets genToGeo toGen toGen_injective shape4_toGen
  clearDenom_irred_genToRow4)
open Koala6978.Jet4.Subcase2bRow4 (Bank4Data IsKeptFactor genToGeo_toGen)
open Koala6978.Jet4.Subcase2bCase2aCut (IsGeoKeptSurface leadRow4 leadRow4_ne_zero leadRow4_bounds
  case2a_factor_bound_77 anchor66_exists_xdeg)
open Koala6978.Jet4.Subcase2bBudgets (case2aRegCost60 case2a60_and_lead_bound_chk anchor66_total_bound60)
open Koala6978.Jet4.Subcase2bAncLeadDefs (isPers24BShape2b)
open Koala6978.Jet4.Subcase2bAncRow3 (row2_factor_bound_30 row3_oneshot_bound_77)
open Koala6978.Jet4.Subcase2bAncillaryDefs (row3_anchor66_ok_a row3_anchor66_ok_b row3_anchor66_ok_c)
open Koala6978.Jet4.Subcase2bAncillaryCore2 (anchor66_row4_ng_bound_76 anchor66_row4_g230_pers_bound_76
  anchor66_row4_g230_np_bound_76)
open scoped BigOperators Classical

/-! ### Section 1: `GeoJets5` Clearing Denominators & Additive Degree/Index Lemmas -/

private def idxDeg5 (g : GeoJets5) : ℕ :=
  g.weightedTotalDegree (fun i : Fin 5 => i.val)

private theorem idxDeg5_toGenericField5 (f : Row 5) :
    idxDeg5 (toGenericField5 f) = indexDegree f := by
  unfold idxDeg5 MvPolynomial.weightedTotalDegree indexDegree
  rw [support_toGenericField5]
  refine Finset.sup_congr rfl fun m _ => ?_
  rw [Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [smul_eq_mul, Nat.mul_comm]

private theorem degreeOf4_toGenericField5 (f : Row 5) :
    (toGenericField5 f).degreeOf 4 = f.degreeOf 4 := by
  simp only [MvPolynomial.degreeOf_eq_sup, support_toGenericField5]

private theorem idxDeg5_mul_eq {g₁ g₂ : GeoJets5} (h1 : g₁ ≠ 0) (h2 : g₂ ≠ 0) :
    idxDeg5 (g₁ * g₂) = idxDeg5 g₁ + idxDeg5 g₂ :=
  MvPolynomial.weightedTotalDegree_mul (fun i : Fin 5 => i.val) g₁ g₂ h1 h2

private theorem totalDegree_mul_eq_gen5 {g₁ g₂ : GeoJets5} (h1 : g₁ ≠ 0) (h2 : g₂ ≠ 0) :
    (g₁ * g₂).totalDegree = g₁.totalDegree + g₂.totalDegree := by
  rw [← MvPolynomial.weightedTotalDegree_one g₁, ← MvPolynomial.weightedTotalDegree_one g₂,
    ← MvPolynomial.weightedTotalDegree_one (g₁ * g₂)]
  exact MvPolynomial.weightedTotalDegree_mul (1 : Fin 5 → ℕ) g₁ g₂ h1 h2

private theorem clearDenom_gen5ToRow5 {g : GeoJets5} (hg : Irreducible g) :
    ∃ (f : Row 5) (c : Polynomial Geom), c ≠ 0 ∧
      toGenericField5 f = MvPolynomial.C (polyToGeneric c) * g ∧
      Irreducible (toGenericField5 f) ∧
      f.totalDegree = g.totalDegree ∧ indexDegree f = idxDeg5 g ∧ f.degreeOf 4 = g.degreeOf 4 := by
  classical
  let denM (m : Fin 5 →₀ ℕ) : Polynomial Geom :=
    (Classical.choose (IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (g.coeff m))).2.1
  have hden0 (m : Fin 5 →₀ ℕ) : denM m ≠ 0 :=
    mem_nonZeroDivisors_iff_ne_zero.mp
      (Classical.choose (IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (g.coeff m))).2.2
  let c : Polynomial Geom := ∏ m ∈ g.support, denM m
  have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ => hden0 m
  have hnum (m : Fin 5 →₀ ℕ) : ∃ a : Polynomial Geom, polyToGeneric a = polyToGeneric c * g.coeff m := by
    by_cases hm : m ∈ g.support
    · let pr := Classical.choose (IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (g.coeff m))
      have hpr := Classical.choose_spec (IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (g.coeff m))
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem denM hm
      refine ⟨q * pr.1, ?_⟩
      dsimp only [c]; rw [map_mul, hq, map_mul, mul_comm (polyToGeneric (denM m)), mul_assoc]
      have hsp : polyToGeneric (denM m) * g.coeff m = polyToGeneric pr.1 := by
        rw [← hpr]; exact IsLocalization.mk'_spec' GenericField pr.1 pr.2
      rw [hsp]
    · refine ⟨0, ?_⟩; rw [map_zero, MvPolynomial.notMem_support_iff.mp hm, mul_zero]
  choose a ha using hnum
  let f : Row 5 := ∑ m ∈ g.support, MvPolynomial.monomial m (a m)
  have hf_eq : toGenericField5 f = MvPolynomial.C (polyToGeneric c) * g := by
    apply MvPolynomial.ext; intro m
    simp only [toGenericField5, MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul, f, MvPolynomial.coeff_sum]
    rw [map_sum]
    by_cases hm : m ∈ g.support
    · rw [Finset.sum_eq_single m]
      · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl]; exact ha m
      · intro u _ hum; rw [MvPolynomial.coeff_monomial, ite_eq_right hum, map_zero]
      · intro h; exact (h hm).elim
    · rw [Finset.sum_eq_zero (fun u hu => by
            rw [MvPolynomial.coeff_monomial, ite_eq_right (by rintro rfl; exact hm hu), map_zero]),
        MvPolynomial.notMem_support_iff.mp hm, mul_zero]
  have hc_ne : polyToGeneric c ≠ 0 := fun h => hc0 (polyToGeneric_injective (h.trans (map_zero _).symm))
  have hCu : IsUnit (MvPolynomial.C (polyToGeneric c) : GeoJets5) := (isUnit_iff_ne_zero.mpr hc_ne).map MvPolynomial.C
  have hf_irr : Irreducible (toGenericField5 f) := by
    have hass : Associated g (toGenericField5 f) := ⟨hCu.unit, by rw [hf_eq, mul_comm]; rfl⟩
    exact hass.irreducible hg
  have hsupp_eq : (toGenericField5 f).support = g.support := by
    ext m; simp only [MvPolynomial.mem_support_iff, hf_eq, MvPolynomial.coeff_C_mul, mul_ne_zero_iff, and_iff_right_iff_imp]
    intro _; exact hc_ne
  refine ⟨f, c, hc0, hf_eq, hf_irr, ?_, ?_, ?_⟩
  · rw [← totalDegree_toGenericField5, MvPolynomial.totalDegree, MvPolynomial.totalDegree, hsupp_eq]
  · rw [← idxDeg5_toGenericField5]; unfold idxDeg5 MvPolynomial.weightedTotalDegree; rw [hsupp_eq]
  · rw [← degreeOf4_toGenericField5, MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup, hsupp_eq]

private theorem coeff4_of_deg4_zero (f : Row 5) (h4 : f.degreeOf 4 = 0) :
    ∃ f4 : Row 4, liftRow4To5 f4 = f ∧
      (shape f4).b = f.totalDegree ∧ (shape f4).j = indexDegree f := by
  classical
  let f4 : Row 4 := ∑ m ∈ f.support,
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i : Fin 4 => m i.castSucc) (f.coeff m)
  have hlift : liftRow4To5 f4 = f := by
    unfold liftRow4To5 f4
    rw [map_sum]; conv_rhs => rw [f.as_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm4 : m 4 = 0 := by
      rw [MvPolynomial.degreeOf_eq_sup] at h4
      exact Nat.eq_zero_of_le_zero ((Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 4) hm).trans_eq h4)
    rw [MvPolynomial.rename_monomial]
    apply congrArg (fun u => MvPolynomial.monomial u (f.coeff m))
    ext i; refine Fin.lastCases ?_ (fun j => ?_) i
    · exact (Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨j, hj⟩; exact Fin.castSucc_ne_last j hj)).trans hm4.symm
    · rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Fin.castSucc_injective 4 |>.ne hkj]
      · intro h; exact (h (Finset.mem_univ j)).elim
  refine ⟨f4, hlift, ?_, ?_⟩
  · rw [← hlift]; unfold liftRow4To5 shape; dsimp only
    rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree, MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 4),
      Finset.sup_image]
    refine Finset.sup_congr rfl fun u _ => ?_
    dsimp only [Function.comp_apply]
    rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
  · rw [← hlift]; unfold liftRow4To5 shape indexDegree; dsimp only
    rw [MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 4), Finset.sup_image]
    refine Finset.sup_congr rfl fun u _ => ?_
    dsimp only [Function.comp_apply]
    rw [Finsupp.sum_mapDomain_index (fun _ => Nat.mul_zero _) (fun _ _ _ => Nat.mul_add _ _ _)]; rfl

private theorem atJet_liftRow4To5_eq (f4 : Row 4) (S : Polynomial Geom) :
    atJet (liftRow4To5 f4) S = atJet f4 S := by
  unfold atJet liftRow4To5
  rw [MvPolynomial.eval_rename]
  rfl

private theorem eval_toGen_eq_polyToGeneric_atJet (P : Row 4) (S : Polynomial Geom) :
    MvPolynomial.eval (fun i : Fin 4 => polyToGeneric (K1_13.jet S i)) (toGen P) =
      polyToGeneric (atJet P S) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [toGen, atJet, polyToGeneric]
  | add p q ihp ihq => simp only [atJet, map_add, ihp, ihq]
  | mul_X p i ih =>
    have h1 : atJet (p * MvPolynomial.X i) S = atJet p S * K1_13.jet S i := by simp [atJet]
    rw [h1, map_mul, map_mul, map_mul, ← ih]; simp [toGen]

private theorem shape_eq_of_associated_toGen {F G : Row 4}
    (hF0 : F ≠ 0) (_hG0 : G ≠ 0) (hass : Associated (toGen F) (toGen G)) :
    shape F = shape G := by
  obtain ⟨u, hu⟩ := hass
  have hu0 : (u : GenJets) ≠ 0 := u.ne_zero
  have hu_sh : shape4 (u : GenJets) = ⟨0, 0, 0⟩ := by
    have hinv := shape4_mul_eq (k := GenericField) hu0 u⁻¹.ne_zero
    rw [Units.mul_inv] at hinv
    have h1sh : shape4 (1 : GenJets) = ⟨0, 0, 0⟩ := by
      have h1 : (1 : GenJets) = toGen 1 := (map_one toGen).symm
      rw [h1, shape4_toGen]; simp [shape, K1_13.indexDegree]
    rw [h1sh] at hinv
    rcases ha : shape4 (u : GenJets) with ⟨ub, uj, ut⟩
    rw [ha] at hinv; dsimp only at hinv
    have hb0 : ub = 0 := by omega
    have hj0 : uj = 0 := by omega
    have ht0 : ut = 0 := by omega
    subst hb0 hj0 ht0; rfl
  have hm := shape4_mul_eq (k := GenericField)
    (fun h => hF0 (toGen_injective (h.trans (map_zero _).symm))) hu0
  rw [hu, shape4_toGen, shape4_toGen, hu_sh] at hm
  rcases h1 : shape F with ⟨fb, fj, ft⟩
  rcases h2 : shape G with ⟨gb, gj, gt⟩
  rw [h1, h2] at hm; dsimp only at hm
  have hbeq : fb = gb := by omega
  have hjeq : fj = gj := by omega
  have hteq : ft = gt := by omega
  subst hbeq hjeq hteq; rfl

private theorem atJet_eq_zero_iff_of_associated_toGen {F G : Row 4}
    (hass : Associated (toGen F) (toGen G)) (S : Polynomial Geom) :
    atJet F S = 0 ↔ atJet G S = 0 := by
  have hev : ∀ P : Row 4, atJet P S = 0 ↔
      MvPolynomial.eval (fun i : Fin 4 => polyToGeneric (K1_13.jet S i)) (toGen P) = 0 := fun P => by
    rw [eval_toGen_eq_polyToGeneric_atJet]
    exact ⟨fun h => by rw [h, map_zero], fun h => polyToGeneric_injective (h.trans (map_zero _).symm)⟩
  rw [hev F, hev G]
  obtain ⟨u, hu⟩ := hass
  constructor
  · intro hF; rw [← hu, map_mul, hF, zero_mul]
  · intro hG
    have h1 : toGen F = toGen G * (u⁻¹ : GenJetsˣ) := by rw [← hu, mul_assoc, Units.mul_inv, mul_one]
    rw [h1, map_mul, hG, zero_mul]

/-! ### Section 2: Factoring any nonzero `Row 4` polynomial into irreducible `Row 4` factors -/

private theorem factor_row4_gen {Q : Row 4} (hQ0 : Q ≠ 0) :
    ∃ fs : List (Row 4),
      (∀ F ∈ fs, Irreducible F ∧ Irreducible (toGen F) ∧ 1 ≤ (shape F).b) ∧
      (fs.map fun F => (shape F).b).sum ≤ (shape Q).b ∧
      (fs.map fun F => (shape F).j).sum ≤ (shape Q).j ∧
      ∀ S : Polynomial Geom, atJet Q S = 0 → ∃ F ∈ fs, atJet F S = 0 := by
  classical
  have hQg0 : toGen Q ≠ 0 := fun h => hQ0 (toGen_injective (h.trans (map_zero _).symm))
  let gs : List GenJets := (UniqueFactorizationMonoid.factors (toGen Q)).toList
  have hgs_irr : ∀ g ∈ gs, Irreducible g := fun g hg =>
    UniqueFactorizationMonoid.irreducible_of_factor g (Multiset.mem_toList.mp hg)
  have hgs_prod : Associated gs.prod (toGen Q) := by
    rw [Multiset.prod_toList]; exact UniqueFactorizationMonoid.factors_prod hQg0
  have hclear (g : GenJets) : ∃ F : Row 4, Irreducible g →
      Irreducible F ∧ Irreducible (toGen F) ∧ Associated (toGen F) g := by
    by_cases hg : Irreducible g
    · obtain ⟨F, u, hF_irr, hu0, hFeq, _, _⟩ := clearDenom_irred_genToRow4 hg
      have hCu : IsUnit (MvPolynomial.C u : GenJets) := (isUnit_iff_ne_zero.mpr hu0).map MvPolynomial.C
      have hass : Associated g (toGen F) := ⟨hCu.unit, by rw [hFeq, mul_comm]; rfl⟩
      exact ⟨F, fun _ => ⟨hF_irr, hass.irreducible hg, hass.symm⟩⟩
    · exact ⟨1, fun h => (hg h).elim⟩
  choose mkF hmkF using hclear
  let fs : List (Row 4) := gs.map mkF
  have hfs_spec : ∀ F ∈ fs, Irreducible F ∧ Irreducible (toGen F) ∧ 1 ≤ (shape F).b := by
    intro F hF
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hF
    have hsp := hmkF g (hgs_irr g hg)
    have hb1 : 1 ≤ (shape (mkF g)).b := by
      by_contra h0; push Not at h0
      have htd : (toGen (mkF g)).totalDegree = 0 := by
        change (shape4 (toGen (mkF g))).b = 0; rw [shape4_toGen]; omega
      have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd
      have hc0 : (toGen (mkF g)).coeff 0 ≠ 0 := fun h => hsp.2.1.ne_zero (by rw [hC, h, map_zero])
      exact hsp.2.1.not_isUnit (by rw [hC]; exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
    exact ⟨hsp.1, hsp.2.1, hb1⟩
  have hshape_one : shape4 (1 : GenJets) = ⟨0, 0, 0⟩ := by
    have h1 : (1 : GenJets) = toGen 1 := (map_one toGen).symm
    rw [h1, shape4_toGen]; simp [shape, K1_13.indexDegree]
  have hprod_shape : ∀ ls : List GenJets, (∀ g ∈ ls, Irreducible g) →
      ls.prod ≠ 0 ∧
      (ls.map fun g => (shape4 g).b).sum = (shape4 ls.prod).b ∧
      (ls.map fun g => (shape4 g).j).sum = (shape4 ls.prod).j := by
    intro ls; induction ls with
    | nil => intro _; simp [hshape_one]
    | cons a tl ih =>
      intro hi
      have ha := hi a List.mem_cons_self
      obtain ⟨ht0, htb, htj⟩ := ih (fun x hx => hi x (List.mem_cons_of_mem _ hx))
      rw [List.prod_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
      have hm := shape4_mul_eq (k := GenericField) ha.ne_zero ht0
      exact ⟨mul_ne_zero ha.ne_zero ht0, by omega, by omega⟩
  have hshape_ass : ∀ {a b : GenJets}, a ≠ 0 → b ≠ 0 → Associated a b → shape4 a = shape4 b := by
    intro a b ha hb ⟨u, hu⟩
    have hu_sh : shape4 (u : GenJets) = ⟨0, 0, 0⟩ := by
      have hinv := shape4_mul_eq (k := GenericField) u.ne_zero u⁻¹.ne_zero
      rw [Units.mul_inv, hshape_one] at hinv
      rcases hx : shape4 (u : GenJets) with ⟨ub, uj, ut⟩
      rw [hx] at hinv; dsimp only at hinv
      have h1 : ub = 0 := by omega
      have h2 : uj = 0 := by omega
      have h3 : ut = 0 := by omega
      subst h1 h2 h3; rfl
    have hm := shape4_mul_eq (k := GenericField) ha u.ne_zero
    rw [hu, hu_sh] at hm
    rcases h1 : shape4 a with ⟨ab, aj, at_⟩; rcases h2 : shape4 b with ⟨bb, bj, bt⟩
    rw [h1, h2] at hm; dsimp only at hm
    have hb_eq : ab = bb := by omega
    have hj_eq : aj = bj := by omega
    have ht_eq : at_ = bt := by omega
    subst hb_eq hj_eq ht_eq; rfl
  obtain ⟨hgs_ne0, hgs_b, hgs_j⟩ := hprod_shape gs hgs_irr
  have hsh_prod := hshape_ass hgs_ne0 hQg0 hgs_prod
  rw [shape4_toGen] at hsh_prod
  have hfs_b : (fs.map fun F => (shape F).b).sum = (shape Q).b := by
    dsimp only [fs]; rw [List.map_map, ← hsh_prod, ← hgs_b]
    congr 1; refine List.map_congr_left fun g hg => ?_
    have hsp := hmkF g (hgs_irr g hg)
    have heq := hshape_ass hsp.2.1.ne_zero (hgs_irr g hg).ne_zero hsp.2.2
    rw [shape4_toGen] at heq; exact congrArg Shape.b heq
  have hfs_j : (fs.map fun F => (shape F).j).sum = (shape Q).j := by
    dsimp only [fs]; rw [List.map_map, ← hsh_prod, ← hgs_j]
    congr 1; refine List.map_congr_left fun g hg => ?_
    have hsp := hmkF g (hgs_irr g hg)
    have heq := hshape_ass hsp.2.1.ne_zero (hgs_irr g hg).ne_zero hsp.2.2
    rw [shape4_toGen] at heq; exact congrArg Shape.j heq
  refine ⟨fs, hfs_spec, le_of_eq hfs_b, le_of_eq hfs_j, fun S hQS => ?_⟩
  have hevQ : MvPolynomial.eval (fun i : Fin 4 => polyToGeneric (K1_13.jet S i)) (toGen Q) = 0 := by
    rw [eval_toGen_eq_polyToGeneric_atJet, hQS, map_zero]
  obtain ⟨u, hu⟩ := hgs_prod
  have hev_prod : MvPolynomial.eval (fun i : Fin 4 => polyToGeneric (K1_13.jet S i)) gs.prod = 0 := by
    have h1 : gs.prod = toGen Q * (u⁻¹ : GenJetsˣ) := by rw [← hu, mul_assoc, Units.mul_inv, mul_one]
    rw [h1, map_mul, hevQ, zero_mul]
  rw [map_list_prod] at hev_prod
  have h0mem : (0 : GenericField) ∈ gs.map (MvPolynomial.eval (fun i : Fin 4 => polyToGeneric (K1_13.jet S i))) :=
    List.prod_eq_zero_iff.mp hev_prod
  obtain ⟨g, hg, hg0⟩ := List.mem_map.mp h0mem
  have hsp := hmkF g (hgs_irr g hg)
  obtain ⟨v, hv⟩ := hsp.2.2.symm
  refine ⟨mkF g, List.mem_map_of_mem hg, ?_⟩
  have hevF : MvPolynomial.eval (fun i : Fin 4 => polyToGeneric (K1_13.jet S i)) (toGen (mkF g)) = 0 := by
    rw [← hv, map_mul, hg0, zero_mul]
  rw [eval_toGen_eq_polyToGeneric_atJet] at hevF
  exact polyToGeneric_injective (hevF.trans (map_zero _).symm)

/-! ### Section 3: Main `Anchor66` Theorem (`anchor66_bound_76`) -/

theorem anchor66_bound_76 {w : I → K} {Γ Γ_in : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w Γ s) (hsub : Γ_in ⊆ Γ)
    (B_230 B_PR0 B_8K60 : Bank4Data Γ s)
    (h230_box : B_230.box = ⟨308, 129, 43⟩) (h230_sym : B_230.symCount = 16136054)
    (h230_need : B_230.layerNeed = 10544360) (h230_sh : B_230.shift = 0)
    (hPR_box : B_PR0.box = ⟨4024, 1679, 500⟩) (hPR_sym : B_PR0.symCount = 427286700047)
    (hPR_need : B_PR0.layerNeed = pr714LayerNeed77) (hPR_sh : B_PR0.shift = 0)
    (h60_box : B_8K60.box = ⟨10667, 4667, 1390⟩) (h60_sh : B_8K60.shift = 60)
    (Q_PR43 : Row 4) (hQPR0 : Q_PR43 ≠ 0)
    (hQPRbox : InBox (shape Q_PR43) ExpandedPrimary6970.primaryBox)
    (hQPRord : ∀ γ ∈ Γ, OrderAt Q_PR43 (extend (s γ)) 43)
    (G230_p G230_np : Finset (Row 4))
    (hGp_pw : ∀ G₁ ∈ G230_p, ∀ G₂ ∈ G230_p, G₁ ≠ G₂ → ¬ Associated (toGen G₁) (toGen G₂))
    (hGnp_pw : ∀ G₁ ∈ G230_np, ∀ G₂ ∈ G230_np, G₁ ≠ G₂ → ¬ Associated (toGen G₁) (toGen G₂))
    (hGp_spec : ∀ G ∈ G230_p, Irreducible G ∧ Irreducible (toGen G) ∧ 1 ≤ (shape G).t ∧
      isPers24BShape2b (shape G).b (shape G).j (shape G).t = true)
    (hGnp_spec : ∀ G ∈ G230_np, Irreducible G ∧ Irreducible (toGen G) ∧ 1 ≤ (shape G).t ∧
      isPers24BShape2b (shape G).b (shape G).j (shape G).t = false ∧ IsKeptFactor B_230 (toGen G))
    (hG230_cov : ∀ F : Row 4, Irreducible F → Irreducible (toGen F) → 1 ≤ (shape F).t →
      IsKeptFactor B_230 (toGen F) →
      (∃ G ∈ G230_p, Associated (toGen F) (toGen G)) ∨ (∃ G ∈ G230_np, Associated (toGen F) (toGen G)))
    (havoid_pers : ∀ F_gen : GenJets, Irreducible F_gen → IsKeptFactor B_8K60 F_gen →
      ∀ γ ∈ Γ_in, genToGeo F_gen ∉ markIdeal (extend (s γ)))
    (havoid_PR : ∀ F_gen : GenJets, Irreducible F_gen → 1 ≤ (shape4 F_gen).t → IsKeptFactor B_PR0 F_gen →
      ∀ γ ∈ Γ_in, genToGeo F_gen ∉ markIdeal (extend (s γ)))
    (havoid_T60 : ∀ ZP : Ideal GeoJets, ZP.IsPrime → ZP.height ≤ 2 → IsGeoKeptSurface B_8K60 ZP →
      ∀ γ ∈ Γ_in, ¬ ZP ≤ markIdeal (extend (s γ))) :
    Γ_in.card ≤ 79750000000000 +
      26000000000 * (∑ G ∈ G230_p, ((shape G).b + 7 * (shape G).j)) +
      125000000000 * (∑ G ∈ G230_np, ((shape G).b + 7 * (shape G).j)) := by
  classical
  -- Step 1: Obtain `P_anc : Row 5` (`B ≤ 88, J ≤ 41, H ≤ 8`) vanishing on all `γ ∈ Γ`.
  obtain ⟨P_anc, hP0, hPb88, hPj41, hPh8, _, hPon⟩ := anchor66_exists_xdeg hm
  have hPg0 : toGenericField5 P_anc ≠ 0 := fun h => hP0 (toGenericField5_injective (h.trans (map_zero _).symm))
  -- Step 2: Factor `toGenericField5 P_anc` in UFD `GeoJets5` and clear denominators to `fs5 : List (Row 5)`.
  let gs5 : List GeoJets5 := (UniqueFactorizationMonoid.factors (toGenericField5 P_anc)).toList
  have hgs5_irr : ∀ g ∈ gs5, Irreducible g := fun g hg =>
    UniqueFactorizationMonoid.irreducible_of_factor g (Multiset.mem_toList.mp hg)
  have hgs5_prod : Associated gs5.prod (toGenericField5 P_anc) := by
    rw [Multiset.prod_toList]; exact UniqueFactorizationMonoid.factors_prod hPg0
  have hmk5 (g : GeoJets5) : ∃ f : Row 5, Irreducible g →
      Irreducible (toGenericField5 f) ∧ Associated (toGenericField5 f) g ∧
      f.totalDegree = g.totalDegree ∧ indexDegree f = idxDeg5 g ∧ f.degreeOf 4 = g.degreeOf 4 := by
    by_cases hg : Irreducible g
    · obtain ⟨f, c, hc0, hfeq, hfirr, hfb, hfj, hfh⟩ := clearDenom_gen5ToRow5 hg
      have hc_ne : polyToGeneric c ≠ 0 := fun h => hc0 (polyToGeneric_injective (h.trans (map_zero _).symm))
      have hu : IsUnit (MvPolynomial.C (polyToGeneric c) : GeoJets5) := (isUnit_iff_ne_zero.mpr hc_ne).map MvPolynomial.C
      have hass : Associated g (toGenericField5 f) := ⟨hu.unit, by rw [hfeq, mul_comm]; rfl⟩
      exact ⟨f, fun _ => ⟨hfirr, hass.symm, hfb, hfj, hfh⟩⟩
    · exact ⟨1, fun h => (hg h).elim⟩
  choose mk5 hmk5_spec using hmk5
  let fs5 : List (Row 5) := gs5.map mk5
  -- Degree/index sums over `fs5`!
  have hdeg_one5 : (1 : GeoJets5).totalDegree = 0 ∧ idxDeg5 1 = 0 ∧ (1 : GeoJets5).degreeOf 4 = 0 := by
    refine ⟨MvPolynomial.totalDegree_one, ?_, MvPolynomial.degreeOf_one (4 : Fin 5)⟩
    have h1 : (1 : GeoJets5) = toGenericField5 1 := (map_one _).symm
    rw [h1, idxDeg5_toGenericField5]; simp [indexDegree]
  have hdeg_ass5 : ∀ {a b : GeoJets5}, a ≠ 0 → b ≠ 0 → Associated a b →
      a.totalDegree = b.totalDegree ∧ idxDeg5 a = idxDeg5 b ∧ a.degreeOf 4 = b.degreeOf 4 := by
    intro a b ha hb ⟨u, hu⟩
    have hu_deg : (u : GeoJets5).totalDegree = 0 ∧ idxDeg5 (u : GeoJets5) = 0 ∧ (u : GeoJets5).degreeOf 4 = 0 := by
      have h1 := totalDegree_mul_eq_gen5 u.ne_zero u⁻¹.ne_zero
      have h2 := idxDeg5_mul_eq u.ne_zero u⁻¹.ne_zero
      have h3 := MvPolynomial.degreeOf_mul_eq (n := (4 : Fin 5)) u.ne_zero u⁻¹.ne_zero
      rw [Units.mul_inv] at h1 h2 h3
      rw [hdeg_one5.1] at h1; rw [hdeg_one5.2.1] at h2; rw [hdeg_one5.2.2] at h3
      exact ⟨by omega, by omega, by omega⟩
    have h1 := totalDegree_mul_eq_gen5 ha u.ne_zero
    have h2 := idxDeg5_mul_eq ha u.ne_zero
    have h3 := MvPolynomial.degreeOf_mul_eq (n := (4 : Fin 5)) ha u.ne_zero
    rw [hu, hu_deg.1] at h1; rw [hu, hu_deg.2.1] at h2; rw [hu, hu_deg.2.2] at h3
    exact ⟨by omega, by omega, by omega⟩
  have hprod_sum5 : ∀ ls : List GeoJets5, (∀ g ∈ ls, Irreducible g) →
      ls.prod ≠ 0 ∧
      (ls.map fun g => g.totalDegree).sum = ls.prod.totalDegree ∧
      (ls.map fun g => idxDeg5 g).sum = idxDeg5 ls.prod ∧
      (ls.map fun g => g.degreeOf 4).sum = ls.prod.degreeOf 4 := by
    intro ls; induction ls with
    | nil => intro _; simp [hdeg_one5]
    | cons a tl ih =>
      intro hi
      have ha := hi a List.mem_cons_self
      obtain ⟨ht0, htb, htj, hth⟩ := ih (fun x hx => hi x (List.mem_cons_of_mem _ hx))
      rw [List.prod_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
        totalDegree_mul_eq_gen5 ha.ne_zero ht0, idxDeg5_mul_eq ha.ne_zero ht0,
        MvPolynomial.degreeOf_mul_eq (n := (4 : Fin 5)) ha.ne_zero ht0]
      exact ⟨mul_ne_zero ha.ne_zero ht0, by omega, by omega, by omega⟩
  obtain ⟨hgs5_ne0, hgs5_b, hgs5_j, hgs5_h⟩ := hprod_sum5 gs5 hgs5_irr
  have hsh5_eq := hdeg_ass5 hgs5_ne0 hPg0 hgs5_prod
  rw [totalDegree_toGenericField5, idxDeg5_toGenericField5, degreeOf4_toGenericField5] at hsh5_eq
  have hfs5_sum_b : (fs5.map fun f => f.totalDegree).sum ≤ 88 := by
    dsimp only [fs5]; rw [List.map_map]
    have heq : (gs5.map ((fun f : Row 5 => f.totalDegree) ∘ mk5)) = gs5.map (fun g => g.totalDegree) :=
      List.map_congr_left fun g hg => (hmk5_spec g (hgs5_irr g hg)).2.2.1
    rw [heq, hgs5_b, hsh5_eq.1]; exact hPb88
  have hfs5_sum_j : (fs5.map fun f => indexDegree f).sum ≤ 41 := by
    dsimp only [fs5]; rw [List.map_map]
    have heq : (gs5.map ((fun f : Row 5 => indexDegree f) ∘ mk5)) = gs5.map idxDeg5 :=
      List.map_congr_left fun g hg => (hmk5_spec g (hgs5_irr g hg)).2.2.2.1
    rw [heq, hgs5_j, hsh5_eq.2.1]; exact hPj41
  have hfs5_sum_h : (fs5.map fun f => f.degreeOf 4).sum ≤ 8 := by
    dsimp only [fs5]; rw [List.map_map]
    have heq : (gs5.map ((fun f : Row 5 => f.degreeOf 4) ∘ mk5)) = gs5.map (fun g => g.degreeOf 4) :=
      List.map_congr_left fun g hg => (hmk5_spec g (hgs5_irr g hg)).2.2.2.2
    rw [heq, hgs5_h, hsh5_eq.2.2]; exact hPh8
  have hfs5_irr : ∀ f ∈ fs5, Irreducible (toGenericField5 f) := by
    intro f hf; obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf; exact (hmk5_spec g (hgs5_irr g hg)).1
  have hfs5_cov : ∀ γ ∈ Γ_in, ∃ f ∈ fs5, atJet f (extend (s γ)) = 0 := by
    intro γ hγ
    have hP0_γ : evalGeneric5 (extend (s γ)) (toGenericField5 P_anc) = 0 :=
      (atJet_eq_zero_iff_evalGeneric5 P_anc (extend (s γ))).mp (hPon γ (hsub hγ))
    obtain ⟨u, hu⟩ := hgs5_prod
    have hprod0 : evalGeneric5 (extend (s γ)) gs5.prod = 0 := by
      have h1 : gs5.prod = toGenericField5 P_anc * (u⁻¹ : GeoJets5ˣ) := by
        rw [← hu, mul_assoc, Units.mul_inv, mul_one]
      rw [h1, map_mul, hP0_γ, zero_mul]
    rw [map_list_prod] at hprod0
    have h0mem : (0 : GenericField) ∈ gs5.map (evalGeneric5 (extend (s γ))) :=
      List.prod_eq_zero_iff.mp hprod0
    obtain ⟨g, hg, hg0⟩ := List.mem_map.mp h0mem
    refine ⟨mk5 g, List.mem_map_of_mem hg, (atJet_eq_zero_iff_evalGeneric5 _ _).mpr ?_⟩
    obtain ⟨v, hv⟩ := (hmk5_spec g (hgs5_irr g hg)).2.1.symm
    rw [← hv, map_mul, hg0, zero_mul]
  -- Step 3: For every `f ∈ fs5`, build its associated `Row 4` factor list (`leadRow4 f` if `h ≥ 1`, else `f4`)!
  have hrow4_of_f (f : Row 5) : ∃ r4 : List (Row 4),
      f ∈ fs5 →
        (∀ F ∈ r4, Irreducible F ∧ Irreducible (toGen F) ∧ 1 ≤ (shape F).b) ∧
        (r4.map fun F => (shape F).b).sum ≤ f.totalDegree - f.degreeOf 4 ∧
        (r4.map fun F => (shape F).j).sum ≤ indexDegree f - 4 * f.degreeOf 4 ∧
        ((f.degreeOf 4 = 0 → ∀ γ ∈ Γ_in, atJet f (extend (s γ)) = 0 → ∃ F ∈ r4, atJet F (extend (s γ)) = 0) ∧
         (1 ≤ f.degreeOf 4 → ∀ γ ∈ Γ_in, atJet (leadRow4 f) (extend (s γ)) = 0 → ∃ F ∈ r4, atJet F (extend (s γ)) = 0)) := by
    by_cases hf : f ∈ fs5
    · have hf0 : f ≠ 0 := fun h0 => (hfs5_irr f hf).ne_zero (by rw [h0, map_zero])
      by_cases hh0 : f.degreeOf 4 = 0
      · obtain ⟨f4, hlift, hb4, hj4⟩ := coeff4_of_deg4_zero f hh0
        have hf40 : f4 ≠ 0 := fun h0 => hf0 (by rw [← hlift, h0]; exact map_zero _)
        obtain ⟨r4, hr4_spec, hr4_b, hr4_j, hr4_cov⟩ := factor_row4_gen hf40
        refine ⟨r4, fun _ => ⟨hr4_spec, ?_, ?_, ?_, fun hh1 => by omega⟩⟩
        · rw [hh0, Nat.sub_zero, ← hb4]; exact hr4_b
        · rw [hh0, Nat.mul_zero, Nat.sub_zero, ← hj4]; exact hr4_j
        · intro _ γ _ hfat
          rw [← hlift, atJet_liftRow4To5_eq] at hfat
          exact hr4_cov (extend (s γ)) hfat
      · have hL0 : leadRow4 f ≠ 0 := leadRow4_ne_zero hf0
        have hLb := leadRow4_bounds f
        obtain ⟨r4, hr4_spec, hr4_b, hr4_j, hr4_cov⟩ := factor_row4_gen hL0
        refine ⟨r4, fun _ => ⟨hr4_spec, hr4_b.trans hLb.1, hr4_j.trans hLb.2, fun h0 => (hh0 h0).elim,
          fun _ γ _ hLat => hr4_cov (extend (s γ)) hLat⟩⟩
    · exact ⟨[], fun h => (hf h).elim⟩
  choose r4Of hr4Of_spec using hrow4_of_f
  let Row4Facs : List (Row 4) := (fs5.map r4Of).flatten
  have hRow4_spec : ∀ F ∈ Row4Facs, Irreducible F ∧ Irreducible (toGen F) ∧ 1 ≤ (shape F).b ∧
      (shape F).b ≤ 88 ∧ (shape F).j ≤ 41 := by
    intro F hF
    obtain ⟨ls, hls, hFls⟩ := List.mem_flatten.mp hF
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hls
    have hsp := hr4Of_spec f hf
    have hF1 := hsp.1 F hFls
    have hFb_le : (shape F).b ≤ (r4Of f |>.map fun x => (shape x).b).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hFls)
    have hFj_le : (shape F).j ≤ (r4Of f |>.map fun x => (shape x).j).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hFls)
    have hfb_le : f.totalDegree ≤ 88 := (List.le_sum_of_mem (List.mem_map_of_mem hf)).trans hfs5_sum_b
    have hfj_le : indexDegree f ≤ 41 := (List.le_sum_of_mem (List.mem_map_of_mem hf)).trans hfs5_sum_j
    exact ⟨hF1.1, hF1.2.1, hF1.2.2, (hFb_le.trans hsp.2.1).trans (by omega), (hFj_le.trans hsp.2.2.1).trans (by omega)⟩
  -- Step 4: Partition `Row4Facs` into `NonG`, `InG_p`, `InG_np` and collect `Used_p ⊆ G230_p`, `Used_np ⊆ G230_np`!
  let w17 (F : Row 4) : ℕ := (shape F).b + 7 * (shape F).j
  let NonG : List (Row 4) := Row4Facs.filter fun F => decide ((shape F).t = 0 ∨ ¬ IsKeptFactor B_230 (toGen F))
  let InG_p : List (Row 4) := Row4Facs.filter fun F =>
    decide (1 ≤ (shape F).t ∧ IsKeptFactor B_230 (toGen F) ∧ isPers24BShape2b (shape F).b (shape F).j (shape F).t = true)
  let InG_np : List (Row 4) := Row4Facs.filter fun F =>
    decide (1 ≤ (shape F).t ∧ IsKeptFactor B_230 (toGen F) ∧ isPers24BShape2b (shape F).b (shape F).j (shape F).t = false)
  have hpart_w17 : (NonG.map w17).sum + (InG_p.map w17).sum + (InG_np.map w17).sum = (Row4Facs.map w17).sum := by
    have haux : ∀ ls : List (Row 4),
        ((ls.filter fun F => decide ((shape F).t = 0 ∨ ¬ IsKeptFactor B_230 (toGen F))).map w17).sum +
        ((ls.filter fun F => decide (1 ≤ (shape F).t ∧ IsKeptFactor B_230 (toGen F) ∧
            isPers24BShape2b (shape F).b (shape F).j (shape F).t = true)).map w17).sum +
        ((ls.filter fun F => decide (1 ≤ (shape F).t ∧ IsKeptFactor B_230 (toGen F) ∧
            isPers24BShape2b (shape F).b (shape F).j (shape F).t = false)).map w17).sum =
        (ls.map w17).sum := by
      intro ls; induction ls with
      | nil => simp
      | cons F tl ih =>
        by_cases h1 : (shape F).t = 0 ∨ ¬ IsKeptFactor B_230 (toGen F)
        · have hc1 : decide ((shape F).t = 0 ∨ ¬ IsKeptFactor B_230 (toGen F)) = true := decide_eq_true h1
          have hc2 : decide (1 ≤ (shape F).t ∧ IsKeptFactor B_230 (toGen F) ∧
              isPers24BShape2b (shape F).b (shape F).j (shape F).t = true) = false :=
            decide_eq_false (by intro hc; rcases h1 with h | h; omega; exact h hc.2.1)
          have hc3 : decide (1 ≤ (shape F).t ∧ IsKeptFactor B_230 (toGen F) ∧
              isPers24BShape2b (shape F).b (shape F).j (shape F).t = false) = false :=
            decide_eq_false (by intro hc; rcases h1 with h | h; omega; exact h hc.2.1)
          simp only [List.filter_cons, hc1, hc2, hc3, ↓reduceIte, Bool.false_eq_true,
            List.map_cons, List.sum_cons]
          omega
        · push Not at h1
          have hc1 : decide ((shape F).t = 0 ∨ ¬ IsKeptFactor B_230 (toGen F)) = false :=
            decide_eq_false (by intro h; rcases h with h | h; exact h1.1 h; exact h h1.2)
          cases hp : isPers24BShape2b (shape F).b (shape F).j (shape F).t
          · have hc2 : decide (1 ≤ (shape F).t ∧ IsKeptFactor B_230 (toGen F) ∧
                isPers24BShape2b (shape F).b (shape F).j (shape F).t = true) = false :=
              decide_eq_false (by simp [hp])
            have hc3 : decide (1 ≤ (shape F).t ∧ IsKeptFactor B_230 (toGen F) ∧
                isPers24BShape2b (shape F).b (shape F).j (shape F).t = false) = true :=
              decide_eq_true ⟨by omega, h1.2, hp⟩
            simp only [List.filter_cons, hc1, hc2, hc3, ↓reduceIte, Bool.false_eq_true,
              List.map_cons, List.sum_cons]
            omega
          · have hc2 : decide (1 ≤ (shape F).t ∧ IsKeptFactor B_230 (toGen F) ∧
                isPers24BShape2b (shape F).b (shape F).j (shape F).t = true) = true :=
              decide_eq_true ⟨by omega, h1.2, hp⟩
            have hc3 : decide (1 ≤ (shape F).t ∧ IsKeptFactor B_230 (toGen F) ∧
                isPers24BShape2b (shape F).b (shape F).j (shape F).t = false) = false :=
              decide_eq_false (by simp [hp])
            simp only [List.filter_cons, hc1, hc2, hc3, ↓reduceIte, Bool.false_eq_true,
              List.map_cons, List.sum_cons]
            omega
    exact haux Row4Facs
  let Used_p : Finset (Row 4) := G230_p.filter fun G => ∃ F ∈ InG_p, Associated (toGen F) (toGen G)
  let Used_np : Finset (Row 4) := G230_np.filter fun G => ∃ F ∈ InG_np, Associated (toGen F) (toGen G)
  -- Injection `Used_p → InG_p.toFinset` preserving `w17`!
  have hUsed_p_le : (∑ G ∈ Used_p, w17 G) ≤ (InG_p.map w17).sum := by
    have hex : ∀ G ∈ Used_p, ∃ F ∈ InG_p.toFinset, Associated (toGen F) (toGen G) ∧ w17 F = w17 G := fun G hG => by
      obtain ⟨F, hF, hass⟩ := (Finset.mem_filter.mp hG).2
      have hFsp := hRow4_spec F (List.mem_of_mem_filter hF)
      have hGsp := hGp_spec G (Finset.mem_filter.mp hG).1
      have hsh := shape_eq_of_associated_toGen hFsp.1.ne_zero hGsp.1.ne_zero hass
      exact ⟨F, List.mem_toFinset.mpr hF, hass, by unfold w17; rw [hsh]⟩
    let φ : Row 4 → Row 4 := fun G => if h : G ∈ Used_p then Classical.choose (hex G h) else G
    have hφ_mem : ∀ G ∈ Used_p, φ G ∈ InG_p.toFinset := fun G hG => by
      dsimp only [φ]; rw [dite_eq_left hG]; exact (Classical.choose_spec (hex G hG)).1
    have hφ_w : ∀ G ∈ Used_p, w17 (φ G) = w17 G := fun G hG => by
      dsimp only [φ]; rw [dite_eq_left hG]; exact (Classical.choose_spec (hex G hG)).2.2
    have hφ_inj : Set.InjOn φ Used_p := fun G₁ h1 G₂ h2 heq => by
      have h1' : G₁ ∈ Used_p := Finset.mem_coe.mp h1
      have h2' : G₂ ∈ Used_p := Finset.mem_coe.mp h2
      by_contra hne
      have ha1 : Associated (toGen (φ G₁)) (toGen G₁) := by
        dsimp only [φ]; rw [dite_eq_left h1']; exact (Classical.choose_spec (hex G₁ h1')).2.1
      have ha2 : Associated (toGen (φ G₂)) (toGen G₂) := by
        dsimp only [φ]; rw [dite_eq_left h2']; exact (Classical.choose_spec (hex G₂ h2')).2.1
      rw [heq] at ha1
      exact hGp_pw G₁ (Finset.mem_filter.mp h1').1 G₂ (Finset.mem_filter.mp h2').1 hne (ha1.symm.trans ha2)
    have hsum_img : ∑ G ∈ Used_p, w17 G = ∑ F ∈ Used_p.image φ, w17 F := by
      rw [Finset.sum_image hφ_inj]; exact Finset.sum_congr rfl fun G hG => (hφ_w G hG).symm
    have hsub_img : Used_p.image φ ⊆ InG_p.toFinset := fun F hF => by
      obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hF; exact hφ_mem G hG
    have htoFin_le : ∀ ls : List (Row 4), (∑ F ∈ ls.toFinset, w17 F) ≤ (ls.map w17).sum := fun ls => by
      induction ls with
      | nil => simp
      | cons a tl ih =>
        rw [List.toFinset_cons, List.map_cons, List.sum_cons]
        by_cases ha : a ∈ tl.toFinset
        · rw [Finset.insert_eq_of_mem ha]; omega
        · rw [Finset.sum_insert ha]; omega
    exact hsum_img.le.trans ((Finset.sum_le_sum_of_subset hsub_img).trans (htoFin_le InG_p))
  have hUsed_np_le : (∑ G ∈ Used_np, w17 G) ≤ (InG_np.map w17).sum := by
    have hex : ∀ G ∈ Used_np, ∃ F ∈ InG_np.toFinset, Associated (toGen F) (toGen G) ∧ w17 F = w17 G := fun G hG => by
      obtain ⟨F, hF, hass⟩ := (Finset.mem_filter.mp hG).2
      have hFsp := hRow4_spec F (List.mem_of_mem_filter hF)
      have hGsp := hGnp_spec G (Finset.mem_filter.mp hG).1
      have hsh := shape_eq_of_associated_toGen hFsp.1.ne_zero hGsp.1.ne_zero hass
      exact ⟨F, List.mem_toFinset.mpr hF, hass, by unfold w17; rw [hsh]⟩
    let φ : Row 4 → Row 4 := fun G => if h : G ∈ Used_np then Classical.choose (hex G h) else G
    have hφ_mem : ∀ G ∈ Used_np, φ G ∈ InG_np.toFinset := fun G hG => by
      dsimp only [φ]; rw [dite_eq_left hG]; exact (Classical.choose_spec (hex G hG)).1
    have hφ_w : ∀ G ∈ Used_np, w17 (φ G) = w17 G := fun G hG => by
      dsimp only [φ]; rw [dite_eq_left hG]; exact (Classical.choose_spec (hex G hG)).2.2
    have hφ_inj : Set.InjOn φ Used_np := fun G₁ h1 G₂ h2 heq => by
      have h1' : G₁ ∈ Used_np := Finset.mem_coe.mp h1
      have h2' : G₂ ∈ Used_np := Finset.mem_coe.mp h2
      by_contra hne
      have ha1 : Associated (toGen (φ G₁)) (toGen G₁) := by
        dsimp only [φ]; rw [dite_eq_left h1']; exact (Classical.choose_spec (hex G₁ h1')).2.1
      have ha2 : Associated (toGen (φ G₂)) (toGen G₂) := by
        dsimp only [φ]; rw [dite_eq_left h2']; exact (Classical.choose_spec (hex G₂ h2')).2.1
      rw [heq] at ha1
      exact hGnp_pw G₁ (Finset.mem_filter.mp h1').1 G₂ (Finset.mem_filter.mp h2').1 hne (ha1.symm.trans ha2)
    have hsum_img : ∑ G ∈ Used_np, w17 G = ∑ F ∈ Used_np.image φ, w17 F := by
      rw [Finset.sum_image hφ_inj]; exact Finset.sum_congr rfl fun G hG => (hφ_w G hG).symm
    have hsub_img : Used_np.image φ ⊆ InG_np.toFinset := fun F hF => by
      obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hF; exact hφ_mem G hG
    have htoFin_le : ∀ ls : List (Row 4), (∑ F ∈ ls.toFinset, w17 F) ≤ (ls.map w17).sum := fun ls => by
      induction ls with
      | nil => simp
      | cons a tl ih =>
        rw [List.toFinset_cons, List.map_cons, List.sum_cons]
        by_cases ha : a ∈ tl.toFinset
        · rw [Finset.insert_eq_of_mem ha]; omega
        · rw [Finset.sum_insert ha]; omega
    exact hsum_img.le.trans ((Finset.sum_le_sum_of_subset hsub_img).trans (htoFin_le InG_np))
  -- Step 5: Define the 4 covering mark sets for `Γ_in`!
  let Γ_reg5 (f : Row 5) : Finset K :=
    if 1 ≤ f.degreeOf 4 then Γ_in.filter fun γ => atJet f (extend (s γ)) = 0 ∧ atJet (leadRow4 f) (extend (s γ)) ≠ 0
    else ∅
  let Γ_on (F : Row 4) : Finset K := Γ_in.filter fun γ => atJet F (extend (s γ)) = 0
  have hcov_in : Γ_in ⊆ fs5.toFinset.biUnion Γ_reg5 ∪ NonG.toFinset.biUnion Γ_on ∪
      Used_p.biUnion Γ_on ∪ Used_np.biUnion Γ_on := by
    intro γ hγ
    obtain ⟨f, hf, hfat⟩ := hfs5_cov γ hγ
    by_cases hh0 : f.degreeOf 4 = 0
    · obtain ⟨F, hFr4, hFat⟩ := (hr4Of_spec f hf).2.2.2.1 hh0 γ hγ hfat
      have hFrow4 : F ∈ Row4Facs := List.mem_flatten.mpr ⟨r4Of f, List.mem_map_of_mem hf, hFr4⟩
      by_cases hng : (shape F).t = 0 ∨ ¬ IsKeptFactor B_230 (toGen F)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨F, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hFrow4, decide_eq_true hng⟩),
            Finset.mem_filter.mpr ⟨hγ, hFat⟩⟩)))
      · push Not at hng
        have hFsp := hRow4_spec F hFrow4
        rcases hG230_cov F hFsp.1 hFsp.2.1 (by omega) hng.2 with ⟨G, hGp, hass⟩ | ⟨G, hGnp, hass⟩
        · have hsh := shape_eq_of_associated_toGen hFsp.1.ne_zero (hGp_spec G hGp).1.ne_zero hass
          have hpers : isPers24BShape2b (shape F).b (shape F).j (shape F).t = true := by
            rw [hsh]; exact (hGp_spec G hGp).2.2.2
          have hFin : F ∈ InG_p := List.mem_filter.mpr ⟨hFrow4, decide_eq_true ⟨by omega, hng.2, hpers⟩⟩
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨G, Finset.mem_filter.mpr ⟨hGp, F, hFin, hass⟩,
              Finset.mem_filter.mpr ⟨hγ, (atJet_eq_zero_iff_of_associated_toGen hass _).mp hFat⟩⟩))
        · have hsh := shape_eq_of_associated_toGen hFsp.1.ne_zero (hGnp_spec G hGnp).1.ne_zero hass
          have hnp : isPers24BShape2b (shape F).b (shape F).j (shape F).t = false := by
            rw [hsh]; exact (hGnp_spec G hGnp).2.2.2.1
          have hFin : F ∈ InG_np := List.mem_filter.mpr ⟨hFrow4, decide_eq_true ⟨by omega, hng.2, hnp⟩⟩
          exact Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨G, Finset.mem_filter.mpr ⟨hGnp, F, hFin, hass⟩,
              Finset.mem_filter.mpr ⟨hγ, (atJet_eq_zero_iff_of_associated_toGen hass _).mp hFat⟩⟩)
    · have hh1 : 1 ≤ f.degreeOf 4 := by omega
      by_cases hlead0 : atJet (leadRow4 f) (extend (s γ)) = 0
      · obtain ⟨F, hFr4, hFat⟩ := (hr4Of_spec f hf).2.2.2.2 hh1 γ hγ hlead0
        have hFrow4 : F ∈ Row4Facs := List.mem_flatten.mpr ⟨r4Of f, List.mem_map_of_mem hf, hFr4⟩
        by_cases hng : (shape F).t = 0 ∨ ¬ IsKeptFactor B_230 (toGen F)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨F, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hFrow4, decide_eq_true hng⟩),
              Finset.mem_filter.mpr ⟨hγ, hFat⟩⟩)))
        · push Not at hng
          have hFsp := hRow4_spec F hFrow4
          rcases hG230_cov F hFsp.1 hFsp.2.1 (by omega) hng.2 with ⟨G, hGp, hass⟩ | ⟨G, hGnp, hass⟩
          · have hsh := shape_eq_of_associated_toGen hFsp.1.ne_zero (hGp_spec G hGp).1.ne_zero hass
            have hpers : isPers24BShape2b (shape F).b (shape F).j (shape F).t = true := by
              rw [hsh]; exact (hGp_spec G hGp).2.2.2
            have hFin : F ∈ InG_p := List.mem_filter.mpr ⟨hFrow4, decide_eq_true ⟨by omega, hng.2, hpers⟩⟩
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨G, Finset.mem_filter.mpr ⟨hGp, F, hFin, hass⟩,
                Finset.mem_filter.mpr ⟨hγ, (atJet_eq_zero_iff_of_associated_toGen hass _).mp hFat⟩⟩))
          · have hsh := shape_eq_of_associated_toGen hFsp.1.ne_zero (hGnp_spec G hGnp).1.ne_zero hass
            have hnp : isPers24BShape2b (shape F).b (shape F).j (shape F).t = false := by
              rw [hsh]; exact (hGnp_spec G hGnp).2.2.2.1
            have hFin : F ∈ InG_np := List.mem_filter.mpr ⟨hFrow4, decide_eq_true ⟨by omega, hng.2, hnp⟩⟩
            exact Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨G, Finset.mem_filter.mpr ⟨hGnp, F, hFin, hass⟩,
                Finset.mem_filter.mpr ⟨hγ, (atJet_eq_zero_iff_of_associated_toGen hass _).mp hFat⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨f, List.mem_toFinset.mpr hf,
            by dsimp only [Γ_reg5]; rw [ite_eq_left hh1]; exact Finset.mem_filter.mpr ⟨hγ, hfat, hlead0⟩⟩)))
  -- Step 6: Per-factor bounds!
  have h4h_of_f : ∀ f ∈ fs5, 4 * f.degreeOf 4 ≤ indexDegree f := fun f hf => by
    have hne : f.support.Nonempty := MvPolynomial.support_nonempty.mpr
      (fun h0 => (hfs5_irr f hf).ne_zero (by rw [h0, map_zero]))
    obtain ⟨m, hm, hmeq⟩ := Finset.exists_mem_eq_sup f.support hne (fun u : Fin 5 →₀ ℕ => u 4)
    rw [← MvPolynomial.degreeOf_eq_sup] at hmeq
    have hle := Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u.sum fun i c => i.val * c) hm
    rw [Finsupp.sum_fintype _ _ (fun _ => Nat.mul_zero _), Fin.sum_univ_five] at hle
    have h0v : (0 : Fin 5).val = 0 := rfl
    have h1v : (1 : Fin 5).val = 1 := rfl
    have h2v : (2 : Fin 5).val = 2 := rfl
    have h3v : (3 : Fin 5).val = 3 := rfl
    have h4v : (4 : Fin 5).val = 4 := rfl
    rw [h0v, h1v, h2v, h3v, h4v] at hle
    change 0 * m 0 + 1 * m 1 + 2 * m 2 + 3 * m 3 + 4 * m 4 ≤ indexDegree f at hle
    omega
  -- 6a: `Γ_reg5 f` via `case2a_factor_bound_77`!
  have hreg5_bound : ∀ f ∈ fs5, (Γ_reg5 f).card ≤
      if 1 ≤ f.degreeOf 4 then case2aRegCost60 88 (indexDegree f) (f.degreeOf 4) else 0 := by
    intro f hf
    dsimp only [Γ_reg5]
    split_ifs with hh1
    · have hf_sub : (Γ_in.filter fun γ => atJet f (extend (s γ)) = 0 ∧ atJet (leadRow4 f) (extend (s γ)) ≠ 0) ⊆ Γ_in :=
        Finset.filter_subset _ _
      have hfb : f.totalDegree ≤ 88 := (List.le_sum_of_mem (List.mem_map_of_mem hf)).trans hfs5_sum_b
      have hfj : indexDegree f ≤ 41 := (List.le_sum_of_mem (List.mem_map_of_mem hf)).trans hfs5_sum_j
      have hfh : f.degreeOf 4 ≤ 8 := (List.le_sum_of_mem (List.mem_map_of_mem hf)).trans hfs5_sum_h
      let B_sub : Bank4Data (Γ_in.filter fun γ => atJet f (extend (s γ)) = 0 ∧ atJet (leadRow4 f) (extend (s γ)) ≠ 0) s :=
        { box := B_8K60.box, box_ch := B_8K60.box_ch, cols := B_8K60.cols, maxOrder := B_8K60.maxOrder,
          symCount := B_8K60.symCount, layerNeed := B_8K60.layerNeed, shift := B_8K60.shift,
          hshift_lt := B_8K60.hshift_lt, d := B_8K60.d, U := B_8K60.U, hcols_box := B_8K60.hcols_box,
          hsum := B_8K60.hsum, hd_le := B_8K60.hd_le, hfin := B_8K60.hfin,
          hsupp := B_8K60.hsupp,
          hclear := fun r hr P hPU hP0 => by
            obtain ⟨Q, hQ0, hQs, hQc, hQo⟩ := B_8K60.hclear r hr P hPU hP0
            exact ⟨Q, hQ0, hQs, hQc, fun γ hγ => hQo γ (hsub (hf_sub hγ))⟩ }
      exact case2a_factor_bound_77 (hm.mono (hf_sub.trans hsub)) B_sub h60_box h60_sh
        Q_PR43 hQPR0 hQPRbox (fun γ hγ => hQPRord γ (hsub (hf_sub hγ)))
        f (hfs5_irr f hf) hh1 (by omega) hfb le_rfl (h4h_of_f f hf)
        (fun γ hγ => (Finset.mem_filter.mp hγ).2.1)
        (fun γ hγ => (Finset.mem_filter.mp hγ).2.2)
        (fun F_gen hFg hk γ hγ => havoid_pers F_gen hFg hk γ (hf_sub hγ))
        (fun ZP hZp hZht hgeo γ hγ => havoid_T60 ZP hZp hZht hgeo γ (hf_sub hγ))
    · simp
  -- 6b: `NonG` factors (`≤ 32 B * w17 F`)!
  have hNonG_bound : ∀ F ∈ NonG, (Γ_on F).card ≤ 32000000000 * w17 F := by
    intro F hF
    have hFrow := List.mem_of_mem_filter hF
    have hFsp := hRow4_spec F hFrow
    have hFcond : (shape F).t = 0 ∨ ¬ IsKeptFactor B_230 (toGen F) := of_decide_eq_true (List.mem_filter.mp hF).2
    have hΓF_sub : Γ_on F ⊆ Γ := (Finset.filter_subset _ _).trans hsub
    have hΓF_on : ∀ γ ∈ Γ_on F, atJet F (extend (s γ)) = 0 := fun γ hγ => (Finset.mem_filter.mp hγ).2
    by_cases ht0 : (shape F).t = 0
    · by_cases hd2 : F.degreeOf 2 = 0
      · have h30 := row2_factor_bound_30 hm hΓF_sub hFsp.1 hFsp.2.1 ht0 hd2 hFsp.2.2.2.1 hFsp.2.2.2.2 hΓF_on
        exact h30.trans (Nat.mul_le_mul_right _ (by decide))
      · have hj2 : 2 ≤ (shape F).j := by
          have hne : F.support.Nonempty := MvPolynomial.support_nonempty.mpr hFsp.1.ne_zero
          obtain ⟨m, hm, hmeq⟩ := Finset.exists_mem_eq_sup F.support hne (fun u : Fin 4 →₀ ℕ => u 2)
          rw [← MvPolynomial.degreeOf_eq_sup] at hmeq
          have hle := Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u.sum fun i c => i.val * c) hm
          rw [Finsupp.sum_fintype _ _ (fun _ => Nat.mul_zero _), Fin.sum_univ_four] at hle
          have h0v : (0 : Fin 4).val = 0 := rfl
          have h1v : (1 : Fin 4).val = 1 := rfl
          have h2v : (2 : Fin 4).val = 2 := rfl
          have h3v : (3 : Fin 4).val = 3 := rfl
          rw [h0v, h1v, h2v, h3v] at hle
          change 0 * m 0 + 1 * m 1 + 2 * m 2 + 3 * m 3 ≤ (shape F).j at hle; omega
        have hrun : ∀ j1 : ℕ, (shape F).j ≤ j1 → j1 ≤ 41 → 2 ≤ j1 →
            (Γ_on F).card ≤ Koala6978.Jet4.Subcase2bAncAuxDefs.row3OneShotCost 88 j1 (10667, 4667, 0) 61 := fun j1 hj1 hj1_41 hj1_2 => by
          obtain ⟨Γ_k, hks, hcard, hcov⟩ := row3_oneshot_bound_77 hm hΓF_sub B_8K60 B_8K60
            (c_out := (10667, 4667, 0)) ⟨by decide, by decide⟩ rfl
            (by rw [h60_box]) (by rw [h60_box]) (by rw [h60_box]) (by rw [h60_box])
            (lZ := 61) (by decide) (by rw [h60_sh]) (by rw [h60_sh])
            hFsp.1 hFsp.2.1 ht0 (by omega) hFsp.2.2.2.1 hj1 (by decide) (by omega) hj1_2 hΓF_on
          have hemp : Γ_k = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro γ hγ
            obtain ⟨W, hWp, hWht, hW60, _, hWle⟩ := hcov γ hγ
            exact havoid_T60 W hWp (le_of_eq hWht) hW60 γ (Finset.filter_subset _ _ (hks hγ)) hWle
          rw [hemp, Finset.sdiff_empty] at hcard; exact hcard
        have h30 : (Γ_on F).card ≤ 30000000000 * w17 F := by
          unfold w17
          by_cases hj5 : (shape F).j ≤ 5
          · exact (hrun 5 hj5 (by decide) (by decide)).trans (row3_anchor66_ok_a.trans (Nat.mul_le_mul_left _ (by omega)))
          · by_cases hj15 : (shape F).j ≤ 15
            · exact (hrun 15 hj15 (by decide) (by decide)).trans (row3_anchor66_ok_b.trans (Nat.mul_le_mul_left _ (by omega)))
            · exact (hrun 41 hFsp.2.2.2.2 (by decide) (by decide)).trans (row3_anchor66_ok_c.trans (Nat.mul_le_mul_left _ (by omega)))
        exact h30.trans (Nat.mul_le_mul_right _ (by decide))
    · have hnot230 : ¬ IsKeptFactor B_230 (toGen F) := hFcond.resolve_left ht0
      exact anchor66_row4_ng_bound_76 hm hΓF_sub B_230 B_8K60 h230_box h230_sh h60_box h60_sh
        hFsp.1 hFsp.2.1 hnot230 (by omega) hFsp.2.2.2.1 hFsp.2.2.2.2 hΓF_on
        (fun γ hγ W hWp hWht hW60 => havoid_T60 W hWp (le_of_eq hWht) hW60 γ (Finset.filter_subset _ _ hγ))
  -- 6c: `Used_p` factors (`≤ 56 B * w17 G`)!
  have hUsed_p_bound : ∀ G ∈ Used_p, (Γ_on G).card ≤ 56000000000 * w17 G := by
    intro G hG
    have hGm := Finset.mem_filter.mp hG
    have hGsp := hGp_spec G hGm.1
    by_cases hne : (Γ_on G).Nonempty
    · obtain ⟨γ₀, hγ₀⟩ := hne
      have hnotPR : ¬ IsKeptFactor B_PR0 (toGen G) := fun hkPR => by
        have hmem : genToGeo (toGen G) ∈ markIdeal (extend (s γ₀)) := by
          rw [genToGeo_toGen, K1_13_6_1.mem_markIdeal]; exact (Finset.mem_filter.mp hγ₀).2
        exact havoid_PR (toGen G) hGsp.2.1 (by rw [shape4_toGen]; exact hGsp.2.2.1) hkPR γ₀ (Finset.filter_subset _ _ hγ₀) hmem
      exact anchor66_row4_g230_pers_bound_76 hm ((Finset.filter_subset _ _).trans hsub)
        B_PR0 B_8K60 hPR_box hPR_sym hPR_need hPR_sh h60_box h60_sh
        hGsp.1 hGsp.2.1 hGsp.2.2.1 hGsp.2.2.2 hnotPR
        (fun γ hγ => (Finset.mem_filter.mp hγ).2)
        (fun γ hγ W hWp hWht hW60 => havoid_T60 W hWp (le_of_eq hWht) hW60 γ (Finset.filter_subset _ _ hγ))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
  -- 6d: `Used_np` factors (`≤ 155 B * w17 G`)!
  have hUsed_np_bound : ∀ G ∈ Used_np, (Γ_on G).card ≤ 155000000000 * w17 G := by
    intro G hG
    have hGm := Finset.mem_filter.mp hG
    have hGsp := hGnp_spec G hGm.1
    obtain ⟨F, hFin, hass⟩ := hGm.2
    have hFsp := hRow4_spec F (List.mem_of_mem_filter hFin)
    have hsh := shape_eq_of_associated_toGen hFsp.1.ne_zero hGsp.1.ne_zero hass
    have hGb88 : (shape G).b ≤ 88 := hsh ▸ hFsp.2.2.2.1
    by_cases hne : (Γ_on G).Nonempty
    · obtain ⟨γ₀, hγ₀⟩ := hne
      have hnotPR : ¬ IsKeptFactor B_PR0 (toGen G) := fun hkPR => by
        have hmem : genToGeo (toGen G) ∈ markIdeal (extend (s γ₀)) := by
          rw [genToGeo_toGen, K1_13_6_1.mem_markIdeal]; exact (Finset.mem_filter.mp hγ₀).2
        exact havoid_PR (toGen G) hGsp.2.1 (by rw [shape4_toGen]; exact hGsp.2.2.1) hkPR γ₀ (Finset.filter_subset _ _ hγ₀) hmem
      exact anchor66_row4_g230_np_bound_76 hm ((Finset.filter_subset _ _).trans hsub)
        B_230 B_PR0 B_8K60 h230_box h230_sym h230_need h230_sh hPR_box hPR_sym hPR_need hPR_sh h60_box h60_sh
        hGsp.1 hGsp.2.1 hGsp.2.2.1 hGb88 hGsp.2.2.2.2 hGsp.2.2.2.1 hnotPR
        (fun γ hγ => (Finset.mem_filter.mp hγ).2)
        (fun γ hγ W hWp hWht hW60 => havoid_T60 W hWp (le_of_eq hWht) hW60 γ (Finset.filter_subset _ _ hγ))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
  -- Step 7: Combine ALL 4 sums via `case2a60_and_lead_bound_chk` + `anchor66_total_bound60`!
  have h1_card : (fs5.toFinset.biUnion Γ_reg5).card ≤
      (fs5.map fun f => if 1 ≤ f.degreeOf 4 then case2aRegCost60 88 (indexDegree f) (f.degreeOf 4) else 0).sum := by
    have htoFin : ∀ ls : List (Row 5), (∑ f ∈ ls.toFinset,
        (if 1 ≤ f.degreeOf 4 then case2aRegCost60 88 (indexDegree f) (f.degreeOf 4) else 0)) ≤
        (ls.map fun f => if 1 ≤ f.degreeOf 4 then case2aRegCost60 88 (indexDegree f) (f.degreeOf 4) else 0).sum := by
      intro ls; induction ls with
      | nil => simp
      | cons a tl ih =>
        rw [List.toFinset_cons, List.map_cons, List.sum_cons]
        by_cases ha : a ∈ tl.toFinset
        · rw [Finset.insert_eq_of_mem ha]; omega
        · rw [Finset.sum_insert ha]; omega
    calc (fs5.toFinset.biUnion Γ_reg5).card
        ≤ ∑ f ∈ fs5.toFinset, (Γ_reg5 f).card := Finset.card_biUnion_le
      _ ≤ ∑ f ∈ fs5.toFinset, (if 1 ≤ f.degreeOf 4 then case2aRegCost60 88 (indexDegree f) (f.degreeOf 4) else 0) :=
            Finset.sum_le_sum fun f hf => hreg5_bound f (List.mem_toFinset.mp hf)
      _ ≤ _ := htoFin fs5
  have h2_card : (NonG.toFinset.biUnion Γ_on).card ≤ 32000000000 * (NonG.map w17).sum := by
    have htoFin : ∀ ls : List (Row 4), (∑ F ∈ ls.toFinset, w17 F) ≤ (ls.map w17).sum := by
      intro ls; induction ls with
      | nil => simp
      | cons a tl ih =>
        rw [List.toFinset_cons, List.map_cons, List.sum_cons]
        by_cases ha : a ∈ tl.toFinset
        · rw [Finset.insert_eq_of_mem ha]; omega
        · rw [Finset.sum_insert ha]; omega
    calc (NonG.toFinset.biUnion Γ_on).card
        ≤ ∑ F ∈ NonG.toFinset, (Γ_on F).card := Finset.card_biUnion_le
      _ ≤ ∑ F ∈ NonG.toFinset, 32000000000 * w17 F :=
            Finset.sum_le_sum fun F hF => hNonG_bound F (List.mem_toFinset.mp hF)
      _ = 32000000000 * ∑ F ∈ NonG.toFinset, w17 F := (Finset.mul_sum _ _ _).symm
      _ ≤ 32000000000 * (NonG.map w17).sum := Nat.mul_le_mul_left _ (htoFin NonG)
  have h3_card : (Used_p.biUnion Γ_on).card ≤ 56000000000 * ∑ G ∈ Used_p, w17 G := by
    calc (Used_p.biUnion Γ_on).card
        ≤ ∑ G ∈ Used_p, (Γ_on G).card := Finset.card_biUnion_le
      _ ≤ ∑ G ∈ Used_p, 56000000000 * w17 G := Finset.sum_le_sum hUsed_p_bound
      _ = 56000000000 * ∑ G ∈ Used_p, w17 G := (Finset.mul_sum _ _ _).symm
  have h4_card : (Used_np.biUnion Γ_on).card ≤ 155000000000 * ∑ G ∈ Used_np, w17 G := by
    calc (Used_np.biUnion Γ_on).card
        ≤ ∑ G ∈ Used_np, (Γ_on G).card := Finset.card_biUnion_le
      _ ≤ ∑ G ∈ Used_np, 155000000000 * w17 G := Finset.sum_le_sum hUsed_np_bound
      _ = 155000000000 * ∑ G ∈ Used_np, w17 G := (Finset.mul_sum _ _ _).symm
  -- Base `case2a + 30 B * W17(Row4Facs) ≤ 79.000 T`!
  have hRow4_w17_eq : (Row4Facs.map w17).sum = (fs5.map fun f => ((r4Of f).map w17).sum).sum := by
    dsimp only [Row4Facs]; rw [List.map_flatten, List.sum_flatten, List.map_map, List.map_map]; rfl
  have hw17_split : ∀ rs : List (Row 4), (rs.map w17).sum =
      (rs.map fun F => (shape F).b).sum + 7 * (rs.map fun F => (shape F).j).sum := fun rs => by
    induction rs with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      dsimp only [w17]; ring
  have hbase_per : ∀ f ∈ fs5,
      (if 1 ≤ f.degreeOf 4 then case2aRegCost60 88 (indexDegree f) (f.degreeOf 4) else 0) +
      30000000000 * ((r4Of f).map w17).sum ≤
      30000000000 * f.totalDegree + 1860000000000 * indexDegree f := by
    intro f hf
    have hsp := hr4Of_spec f hf
    have hfb : f.totalDegree ≤ 88 := (List.le_sum_of_mem (List.mem_map_of_mem hf)).trans hfs5_sum_b
    have hfj : indexDegree f ≤ 41 := (List.le_sum_of_mem (List.mem_map_of_mem hf)).trans hfs5_sum_j
    have hfh : f.degreeOf 4 ≤ 8 := (List.le_sum_of_mem (List.mem_map_of_mem hf)).trans hfs5_sum_h
    have hw_r4 : ((r4Of f).map w17).sum ≤ (f.totalDegree - f.degreeOf 4) + 7 * (indexDegree f - 4 * f.degreeOf 4) := by
      rw [hw17_split]; omega
    split_ifs with hh1
    · have hbh : f.degreeOf 4 ≤ f.totalDegree := f.degreeOf_le_totalDegree 4
      have hchk := case2a60_and_lead_bound_chk (f.degreeOf 4) hh1 hfh (indexDegree f) (h4h_of_f f hf) hfj f.totalDegree hbh hfb
      exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ hw_r4) _).trans hchk
    · omega
  have hbase_sum : (fs5.map fun f => if 1 ≤ f.degreeOf 4 then case2aRegCost60 88 (indexDegree f) (f.degreeOf 4) else 0).sum +
      30000000000 * (Row4Facs.map w17).sum ≤ 79000000000000 := by
    rw [hRow4_w17_eq]
    have haux : ∀ ls : List (Row 5), (∀ f ∈ ls, f ∈ fs5) →
        (ls.map fun f => if 1 ≤ f.degreeOf 4 then case2aRegCost60 88 (indexDegree f) (f.degreeOf 4) else 0).sum +
        30000000000 * (ls.map fun f => ((r4Of f).map w17).sum).sum ≤
        30000000000 * (ls.map fun f => f.totalDegree).sum + 1860000000000 * (ls.map fun f => indexDegree f).sum := by
      intro ls; induction ls with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hmem
        have h1 := hbase_per a (hmem a List.mem_cons_self)
        have h2 := ih (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
        simp only [List.map_cons, List.sum_cons] at h2 ⊢
        omega
    have h1 := haux fs5 (fun _ h => h)
    have h2 : 30000000000 * (fs5.map fun f => f.totalDegree).sum + 1860000000000 * (fs5.map fun f => indexDegree f).sum ≤
        30000000000 * 88 + 1860000000000 * 41 :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hfs5_sum_b) (Nat.mul_le_mul_left _ hfs5_sum_j)
    exact (h1.trans h2).trans anchor66_total_bound60
  have hRow4_w17_375 : (Row4Facs.map w17).sum ≤ 375 := by
    rw [hRow4_w17_eq]
    have haux : ∀ ls : List (Row 5), (∀ f ∈ ls, f ∈ fs5) →
        (ls.map fun f => ((r4Of f).map w17).sum).sum ≤
        (ls.map fun f => f.totalDegree).sum + 7 * (ls.map fun f => indexDegree f).sum := by
      intro ls; induction ls with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hmem
        have hsp := hr4Of_spec a (hmem a List.mem_cons_self)
        have ha : ((r4Of a).map w17).sum ≤ a.totalDegree + 7 * indexDegree a := by
          rw [hw17_split]; omega
        have h2 := ih (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
        simp only [List.map_cons, List.sum_cons] at h2 ⊢; omega
    exact (haux fs5 (fun _ h => h)).trans (by omega)
  have hNonG_375 : (NonG.map w17).sum ≤ 375 := by omega
  have hUp_sub : ∑ G ∈ Used_p, w17 G ≤ ∑ G ∈ G230_p, w17 G :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hUnp_sub : ∑ G ∈ Used_np, w17 G ≤ ∑ G ∈ G230_np, w17 G :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have htot1 := (Finset.card_le_card hcov_in).trans (Finset.card_union_le _ _)
  have htot2 := Finset.card_union_le (fs5.toFinset.biUnion Γ_reg5 ∪ NonG.toFinset.biUnion Γ_on) (Used_p.biUnion Γ_on)
  have htot3 := Finset.card_union_le (fs5.toFinset.biUnion Γ_reg5) (NonG.toFinset.biUnion Γ_on)
  change Γ_in.card ≤ 79750000000000 + 26000000000 * (∑ G ∈ G230_p, w17 G) + 125000000000 * (∑ G ∈ G230_np, w17 G)
  omega

end
end Koala6978.Jet4.Subcase2bAncAnchor

end

-- merged module: Jet4_PrimaryRow4_24000_6976_Tw
section
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 400000
set_option maxRecDepth 25000

/-!
# `m_p = 24000` `Row 4` Generic-Field Layer Filtration with Explicit `TrueWeightLE ≤ 5e9` Basis (`69.76`, `h ≤ 2350`)

Exports `row4_24000_generic_layers_76_2350_tw` with explicit `rg` basis (`K1_13.TrueWeightLE (rg r hr i) 5000000000`)
without touching `Jet4_PrimaryRow4_24000_6976.lean`.
-/

namespace Koala6978.Jet4.Row4Bank24000_6976_Tw

noncomputable section

open Polynomial Finset ProximityPrize.Benchmark
open P3 (I K node)
open K1_13 (Geom Row Shape shape InBox extend embed OrderAt atJet)
open K1_13_2 (SourcePolynomial SourceExponent Local topWeight toRow)
open K1_13_2_2 (JetExp gradeWeight oldWeight)
open K1_13_6 (GenericField)
open PolynomialDifferential ReedSolomon.HiddenDerivative
open MvPolynomial (mem_support_iff monomial)
open P0_9_2 (weight_eq_sum map_independent_family pointContact)
open Koala6978.Jet4.Row4Bank24000
open Koala6978.Jet4.Row4Bank24000_6976
open scoped BigOperators

private def bankSub24000_6976 (w : I → K) (T : ℕ) : Submodule Geom (Row 4) where
  carrier := { P | BankRow24000_6976 w T P }
  zero_mem' := by
    refine ⟨⟨by simp [shape], by simp [shape, K1_13.indexDegree], by simp [shape]⟩,
      fun m hm => by simp at hm, fun m hm => by simp at hm,
      fun i S _ => by simp [atJet]⟩
  add_mem' := by
    intro P Q hP hQ
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · exact (MvPolynomial.totalDegree_add P Q).trans (max_le hP.1.1 hQ.1.1)
    · exact Finset.sup_le fun m hm =>
        (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim
          (fun hp => (Finset.le_sup (f := fun m : JetExp => m.sum (fun i a => i.val * a)) hp).trans hP.1.2.1)
          (fun hq => (Finset.le_sup (f := fun m : JetExp => m.sum (fun i a => i.val * a)) hq).trans hQ.1.2.1)
    · exact (MvPolynomial.degreeOf_add_le 3 P Q).trans (max_le hP.1.2.2 hQ.1.2.2)
    · intro m hm
      change (P.coeff m + Q.coeff m).natDegree + _ ≤ T
      have hsub : (P + Q).support ⊆ P.support ∪ Q.support := MvPolynomial.support_add
      have hdeg := Polynomial.natDegree_add_le (P.coeff m) (Q.coeff m)
      have hP' : (P.coeff m).natDegree + m.sum (fun i a => (bankDegree6976_2350 - i.val) * a) ≤ T := by
        by_cases hp : m ∈ P.support
        · exact hP.2.1 m hp
        · rw [MvPolynomial.notMem_support_iff.mp hp, Polynomial.natDegree_zero, zero_add]
          rcases Finset.mem_union.mp (hsub hm) with h1 | h2
          · exact (hp h1).elim
          · exact (Nat.le_add_left _ _).trans (hQ.2.1 m h2)
      have hQ' : (Q.coeff m).natDegree + m.sum (fun i a => (bankDegree6976_2350 - i.val) * a) ≤ T := by
        by_cases hq : m ∈ Q.support
        · exact hQ.2.1 m hq
        · rw [MvPolynomial.notMem_support_iff.mp hq, Polynomial.natDegree_zero, zero_add]
          rcases Finset.mem_union.mp (hsub hm) with h1 | h2
          · exact (Nat.le_add_left _ _).trans (hP.2.1 m h1)
          · exact (hq h2).elim
      omega
    · intro m hm
      exact (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim (hP.2.2.1 m) (hQ.2.2.1 m)
    · intro i S hS; rw [atJet, map_add]; exact dvd_add (hP.2.2.2 i S hS) (hQ.2.2.2 i S hS)
  smul_mem' := by
    intro c P hP
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · exact (MvPolynomial.totalDegree_smul_le c P).trans hP.1.1
    · exact Finset.sup_le fun m hm =>
        (Finset.le_sup (f := fun m : JetExp => m.sum (fun i a => i.val * a)) (MvPolynomial.support_smul hm)).trans hP.1.2.1
    · exact MvPolynomial.degreeOf_le_iff.mpr fun m hm =>
        (MvPolynomial.le_degreeOf_of_mem_support 3 (MvPolynomial.support_smul hm)).trans hP.1.2.2
    · intro m hm
      have hmP : m ∈ P.support := MvPolynomial.support_smul hm
      rw [MvPolynomial.coeff_smul]
      exact (Nat.add_le_add_right (Polynomial.natDegree_smul_le c (P.coeff m)) _).trans (hP.2.1 m hmP)
    · intro m hm; exact hP.2.2.1 m (MvPolynomial.support_smul hm)
    · intro i S hS
      have hsmul : c • P = MvPolynomial.C (Polynomial.C c) * P := by
        ext m; simp [MvPolynomial.coeff_C_mul, Polynomial.smul_eq_C_mul]
      rw [atJet, hsmul, map_mul, MvPolynomial.eval_C]
      exact dvd_mul_of_dvd_right (hP.2.2.2 i S hS) _

private instance bankSub24000_6976_finite (w : I → K) (T : ℕ) : Module.Finite Geom (bankSub24000_6976 w T) := by
  let idx := (Fin 4 → Fin 32161) × Fin (T + 1)
  let phi : bankSub24000_6976 w T →ₗ[Geom] (idx → Geom) :=
    { toFun := fun P p => (P.val.coeff (Finsupp.equivFunOnFinite.symm (fun i => (p.1 i).val))).coeff p.2.val
      map_add' := fun P Q => by ext p; simp
      map_smul' := fun c P => by ext p; simp }
  apply Module.Finite.of_injective phi
  intro P Q hPQ
  have hz : phi (P - Q) = 0 := by
    ext p; have hp := congrFun hPQ p
    change ((P.val - Q.val).coeff _).coeff _ = 0
    rw [MvPolynomial.coeff_sub, Polynomial.coeff_sub, sub_eq_zero]; exact hp
  apply Subtype.ext; apply sub_eq_zero.mp; apply MvPolynomial.ext; intro m
  change ((P - Q).val).coeff m = 0
  by_contra hnz
  have hm := MvPolynomial.mem_support_iff.mpr hnz
  have hT : (((P - Q).val).coeff m).natDegree ≤ T := (Nat.le_add_right _ _).trans ((P - Q).property.2.1 m hm)
  let u : Fin 4 → Fin 32161 := fun i => ⟨m i, Nat.lt_succ_of_le <|
    (MvPolynomial.le_degreeOf_of_mem_support i hm).trans <|
      (((P - Q).val).degreeOf_le_totalDegree i).trans (P - Q).property.1.1⟩
  apply hnz; ext k; rw [Polynomial.coeff_zero]
  by_cases hk : k < T + 1
  · have hval := congrFun hz (u, ⟨k, hk⟩)
    change (((P - Q).val).coeff (Finsupp.equivFunOnFinite.symm (fun i => (u i).val))).coeff k = 0 at hval
    have hum : (fun i => (u i).val) = Finsupp.equivFunOnFinite m := rfl
    rw [hum, Finsupp.equivFunOnFinite.symm_apply_apply m] at hval; exact hval
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private def RequiredOrder24000_6976 (T : ℕ) : ℕ := (cutoff24000_6976 - T) / layerWidth24000_6976 + 1

private theorem order_of_contact_24000_6976 (w : I → K) (P : Row 4) {T : ℕ} (hT : T ≤ cutoff24000_6976)
    (hw : TrueWeightLE24000 bankDegree6976_2350 P T) (hc : Contact24000 w P) {S : Polynomial Geom}
    (hS : S.natDegree ≤ bankDegree6976_2350)
    {H : Finset I} (hH : agreement6976 ≤ H.card)
    (hits : ∀ i ∈ H, S.eval (embed (node i)) = embed (w i)) :
    OrderAt P S (RequiredOrder24000_6976 T) := by
  classical
  obtain ⟨A, hAH, hA⟩ := Finset.exists_subset_card_eq hH
  let x (i : I) := embed (node i)
  let L : Polynomial Geom := ∏ i ∈ A, (Polynomial.X - Polynomial.C (x i))
  have hLmonic : L.Monic := Polynomial.monic_prod_of_monic A _ fun i _ => Polynomial.monic_X_sub_C (x i)
  have hLdeg : L.natDegree = A.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (x i)]
    simp
  apply K1_13_3_1.order_of_locator_lines P S L hLmonic.ne_zero
  intro V hV j hj
  let U := L * V
  have hU : U.natDegree ≤ agreement6976 + 3 :=
    Polynomial.natDegree_mul_le.trans (by rw [hLdeg, hA]; exact Nat.add_le_add_left hV _)
  let Q := K1_13_3_1.line P S U
  have hcontact (i : I) (hi : i ∈ A) (c : Geom) :
      (Polynomial.X - Polynomial.C (x i)) ^ 24000 ∣ Q.eval (Polynomial.C c) := by
    rw [show Q = K1_13_3_1.line P S U from rfl, K1_13_3_1.eval_line]
    apply hc
    have hL0 : L.eval (x i) = 0 := by rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero hi (by simp)
    have hU0 : U.eval (x i) = 0 := by simp [U, hL0]
    simpa [x, Polynomial.eval_smul, hU0] using hits i (hAH hi)
  have hx : Function.Injective x :=
    (RingHom.injective embed).comp ProximityPrize.Benchmark.IRSProfile.domain.injective
  have hj' : j ≤ (cutoff24000_6976 - T) / layerWidth24000_6976 := Nat.lt_succ_iff.mp hj
  have hq := Nat.div_mul_le_self (cutoff24000_6976 - T) layerWidth24000_6976
  rw [Nat.mul_comm _ layerWidth24000_6976] at hq
  have hjle : T + layerWidth24000_6976 * j ≤ cutoff24000_6976 := by
    calc T + layerWidth24000_6976 * j ≤ T + layerWidth24000_6976 * ((cutoff24000_6976 - T) / layerWidth24000_6976) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left layerWidth24000_6976 hj') T
      _ ≤ T + (cutoff24000_6976 - T) := Nat.add_le_add_left hq T
      _ = cutoff24000_6976 := Nat.add_sub_of_le hT
  have hline : (Q.coeff j).natDegree ≤ T + layerWidth24000_6976 * j := by
    dsimp only [Q]; unfold K1_13_3_1.line
    rw [MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro m hm
    rw [Polynomial.coeff_C_mul]
    have hprod_deg : ((∏ i : Fin 4, (Polynomial.C (Polynomial.hasseDeriv i.val S) +
        Polynomial.C (Polynomial.hasseDeriv i.val U) * Polynomial.X) ^ m i).coeff j).natDegree ≤
        m.sum (fun i a => (bankDegree6976_2350 - i.val) * a) + layerWidth24000_6976 * j := by
      have hgen : ∀ (s : Finset (Fin 4)) (k : ℕ),
          ((∏ i ∈ s, (Polynomial.C (Polynomial.hasseDeriv i.val S) +
            Polynomial.C (Polynomial.hasseDeriv i.val U) * Polynomial.X) ^ m i).coeff k).natDegree ≤
            (∑ i ∈ s, (bankDegree6976_2350 - i.val) * m i) + layerWidth24000_6976 * k := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro k; by_cases hk : k = 0
          · subst hk; simp
          · simp [Polynomial.coeff_one, hk]
        | insert a s ha ih =>
          intro k
          rw [Finset.prod_insert ha, Finset.sum_insert ha, Polynomial.coeff_mul]
          apply Polynomial.natDegree_sum_le_of_forall_le
          intro p hp
          have hp_eq : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
          have hpow : ∀ (e r : ℕ),
              (((Polynomial.C (Polynomial.hasseDeriv a.val S) +
                Polynomial.C (Polynomial.hasseDeriv a.val U) * Polynomial.X) ^ e).coeff r).natDegree ≤
                (bankDegree6976_2350 - a.val) * e + layerWidth24000_6976 * r := by
            intro e
            induction e with
            | zero =>
              intro r; by_cases hr : r = 0
              · subst hr; simp
              · simp [Polynomial.coeff_one, hr]
            | succ e ihe =>
              intro r
              set base := Polynomial.C (Polynomial.hasseDeriv a.val S) +
                Polynomial.C (Polynomial.hasseDeriv a.val U) * Polynomial.X
              have hS' : (Polynomial.hasseDeriv a.val S).natDegree ≤ bankDegree6976_2350 - a.val :=
                (Polynomial.natDegree_hasseDeriv_le S a.val).trans (Nat.sub_le_sub_right hS a.val)
              have hU' : (Polynomial.hasseDeriv a.val U).natDegree ≤ agreement6976 + 3 - a.val :=
                (Polynomial.natDegree_hasseDeriv_le U a.val).trans (Nat.sub_le_sub_right hU a.val)
              have hsplit : base ^ (e + 1) =
                  base ^ e * Polynomial.C (Polynomial.hasseDeriv a.val S) +
                  (base ^ e * Polynomial.X) * Polynomial.C (Polynomial.hasseDeriv a.val U) := by
                rw [pow_succ]; dsimp only [base]; ring
              rw [hsplit, Polynomial.coeff_add, Polynomial.coeff_mul_C, Polynomial.coeff_mul_C]
              refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
              · refine Polynomial.natDegree_mul_le.trans ?_
                have := ihe r; rw [Nat.mul_succ]; omega
              · cases r with
                | zero => simp
                | succ r' =>
                  rw [Polynomial.coeff_mul_X]
                  refine Polynomial.natDegree_mul_le.trans ?_
                  have := ihe r'
                  have hwa : agreement6976 + 3 - a.val ≤ (bankDegree6976_2350 - a.val) + layerWidth24000_6976 := by
                    have : a.val < 4 := a.isLt; unfold layerWidth24000_6976 agreement6976 bankDegree6976_2350; omega
                  rw [Nat.mul_succ, Nat.mul_succ]; omega
          refine Polynomial.natDegree_mul_le.trans ?_
          have h1 := hpow (m a) p.1; have h2 := ih p.2
          calc _ ≤ ((bankDegree6976_2350 - a.val) * m a + layerWidth24000_6976 * p.1) +
                ((∑ i ∈ s, (bankDegree6976_2350 - i.val) * m i) + layerWidth24000_6976 * p.2) := Nat.add_le_add h1 h2
            _ = ((bankDegree6976_2350 - a.val) * m a + ∑ i ∈ s, (bankDegree6976_2350 - i.val) * m i) +
                layerWidth24000_6976 * (p.1 + p.2) := by ring
            _ = _ := by rw [hp_eq]
      have hfin := hgen Finset.univ j
      have hsum_eq : ∑ i : Fin 4, (bankDegree6976_2350 - i.val) * m i =
          m.sum (fun i a => (bankDegree6976_2350 - i.val) * a) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      rwa [hsum_eq] at hfin
    refine Polynomial.natDegree_mul_le.trans ?_
    have hwm : (P.coeff m).natDegree + m.sum (fun i a => (bankDegree6976_2350 - i.val) * a) ≤ T := hw m hm
    exact (Nat.add_le_add_left hprod_deg (P.coeff m).natDegree).trans (by omega)
  have hdegree : (Q.coeff j).natDegree < 24000 * A.card := by
    rw [hA]
    exact (hline.trans hjle).trans_lt (Nat.sub_lt (Nat.mul_pos (by norm_num) (by norm_num)) (by norm_num))
  exact K1_13_3_1.line_contacts_zero Q A x hx 24000 hcontact j hdegree

private theorem orderAt_C_mul_6976 {n : ℕ} (c : Polynomial Geom) (P : Row n) (S : Polynomial Geom) {r : ℕ}
    (h : OrderAt P S r) : OrderAt (MvPolynomial.C c * P) S r := by
  intro m hm
  have hsh : K1_13.shiftJet (MvPolynomial.C c * P) S = MvPolynomial.C c * K1_13.shiftJet P S := by
    simp [K1_13.shiftJet, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]
  rw [hsh] at hm
  have hm' : m ∈ (K1_13.shiftJet P S).support := by
    apply MvPolynomial.mem_support_iff.mpr; intro h0
    exact (MvPolynomial.mem_support_iff.mp hm) (by rw [MvPolynomial.coeff_C_mul, h0, mul_zero])
  exact h m hm'

private theorem orderAt_add_6976 {n : ℕ} {P Q : Row n} {S : Polynomial Geom} {r : ℕ}
    (hP : OrderAt P S r) (hQ : OrderAt Q S r) : OrderAt (P + Q) S r := by
  intro m hm
  have hsh : K1_13.shiftJet (P + Q) S = K1_13.shiftJet P S + K1_13.shiftJet Q S := by
    simp [K1_13.shiftJet, MvPolynomial.eval₂_add]
  rw [hsh] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
  · exact hP m h1
  · exact hQ m h2

private theorem orderAt_sum_6976 {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Row n) (S : Polynomial Geom) {r : ℕ}
    (h : ∀ i ∈ s, OrderAt (f i) S r) : OrderAt (∑ i ∈ s, f i) S r := by
  classical
  induction s using Finset.induction_on with
  | empty => intro m hm; simp [K1_13.shiftJet] at hm
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact orderAt_add_6976 (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem linearIndependent_generic_of_symbolAt_6976 {r : ℕ} (x : Geom) (e : Fin r → Row 4)
    (hli : LinearIndependent Geom (fun i => K1_13_3.symbolAt x (e i))) :
    LinearIndependent GenericField
      (fun i => MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) (e i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  obtain ⟨i₁, hi₁⟩ := hne
  have hex_frac (i : Fin r) : ∃ num : Polynomial Geom, ∃ den : nonZeroDivisors (Polynomial Geom),
      c i = IsLocalization.mk' GenericField num den := by
    obtain ⟨⟨num, den⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (c i)
    exact ⟨num, den, h.symm⟩
  choose num den hden using hex_frac
  let D : Polynomial Geom := ∏ i : Fin r, (den i).1
  have hDne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => nonZeroDivisors.ne_zero (den i).2
  let p (i : Fin r) : Polynomial Geom := num i * ∏ j ∈ Finset.univ.erase i, (den j).1
  have hp_eq (i : Fin r) : algebraMap (Polynomial Geom) GenericField (p i) =
      algebraMap (Polynomial Geom) GenericField D * c i := by
    rw [hden i]
    have hD_split : D = (den i).1 * ∏ j ∈ Finset.univ.erase i, (den j).1 :=
      (Finset.mul_prod_erase Finset.univ (fun j => (den j).1) (Finset.mem_univ i)).symm
    have hden_ne : algebraMap (Polynomial Geom) GenericField (den i).1 ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr
        (nonZeroDivisors.ne_zero (den i).2)
    apply mul_right_cancel₀ hden_ne
    calc algebraMap (Polynomial Geom) GenericField (p i) * algebraMap (Polynomial Geom) GenericField (den i).1
        = algebraMap (Polynomial Geom) GenericField (num i) *
            (algebraMap (Polynomial Geom) GenericField (den i).1 *
              algebraMap (Polynomial Geom) GenericField (∏ j ∈ Finset.univ.erase i, (den j).1)) := by
          simp only [p, map_mul]; ring
      _ = algebraMap (Polynomial Geom) GenericField (num i) * algebraMap (Polynomial Geom) GenericField D := by
          rw [← map_mul, ← hD_split]
      _ = algebraMap (Polynomial Geom) GenericField D * (algebraMap (Polynomial Geom) GenericField (den i).1 *
            IsLocalization.mk' GenericField (num i) (den i)) := by
          rw [IsLocalization.mk'_spec' GenericField (num i) (den i)]; ring
      _ = _ := by ring
  have hp1_ne : p i₁ ≠ 0 := by
    intro hp0
    have hDgen_ne : algebraMap (Polynomial Geom) GenericField D ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr hDne
    have : algebraMap (Polynomial Geom) GenericField D * c i₁ = 0 := by rw [← hp_eq i₁, hp0, map_zero]
    exact hi₁ ((mul_eq_zero.mp this).resolve_left hDgen_ne)
  have hsum_row : ∑ i : Fin r, MvPolynomial.C (p i) * e i = 0 := by
    apply MvPolynomial.map_injective (algebraMap (Polynomial Geom) GenericField)
      (IsFractionRing.injective (Polynomial Geom) GenericField)
    rw [map_zero, map_sum]
    calc ∑ i : Fin r, MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) (MvPolynomial.C (p i) * e i)
        = ∑ i : Fin r, MvPolynomial.C (algebraMap (Polynomial Geom) GenericField D) *
            (c i • MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) (e i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul, MvPolynomial.map_C, hp_eq i, MvPolynomial.smul_eq_C_mul, MvPolynomial.C_mul, mul_assoc]
      _ = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField D) *
            ∑ i : Fin r, c i • MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) (e i) := by
          rw [Finset.mul_sum]
      _ = 0 := by rw [hc, mul_zero]
  let S : Finset (Fin r) := Finset.univ.filter (fun i => p i ≠ 0)
  have hS : S.Nonempty := ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1_ne⟩⟩
  let mult (i : Fin r) : ℕ := (p i).rootMultiplicity x
  obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image S mult hS
  let k := mult i₀
  let linF : Polynomial Geom := Polynomial.X - Polynomial.C x
  have hlinNe : linF ≠ 0 := (Polynomial.monic_X_sub_C x).ne_zero
  have hdvd (i : Fin r) : linF ^ k ∣ p i := by
    by_cases h0 : p i = 0
    · rw [h0]; exact dvd_zero _
    · have hk : k ≤ (p i).rootMultiplicity x := hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
      exact (pow_dvd_pow linF hk).trans (Polynomial.pow_rootMultiplicity_dvd (p i) x)
  choose q hq using hdvd
  have hsum_q : ∑ i : Fin r, MvPolynomial.C (q i) * e i = 0 := by
    have hpow_ne : (MvPolynomial.C (linF ^ k) : Row 4) ≠ 0 := by
      simpa [MvPolynomial.C_eq_zero] using pow_ne_zero k hlinNe
    apply mul_left_cancel₀ hpow_ne
    rw [mul_zero, Finset.mul_sum]
    convert hsum_row using 2 with i
    rw [← mul_assoc, ← MvPolynomial.C_mul, ← hq i]
  have hqi0 : (q i₀).eval x ≠ 0 := by
    intro hroot
    have hlin_dvd : linF ∣ q i₀ := Polynomial.dvd_iff_isRoot.mpr hroot
    have hpow1 : linF ^ (k + 1) ∣ p i₀ := by rw [hq i₀, pow_succ]; exact mul_dvd_mul_left (linF ^ k) hlin_dvd
    have hp0 : p i₀ ≠ 0 := (Finset.mem_filter.mp hi₀).2
    have hle := (Polynomial.le_rootMultiplicity_iff hp0).mpr hpow1
    dsimp [k, mult] at hle; omega
  have hsym0 : ∑ i : Fin r, ((q i).eval x) • K1_13_3.symbolAt x (e i) = 0 := by
    have h0 := congrArg (K1_13_3.symbolAt x) hsum_q
    rw [map_zero, map_sum] at h0
    convert h0 using 2 with i
    rw [map_mul, MvPolynomial.smul_eq_C_mul]
    congr 1; simp [K1_13_3.symbolAt, MvPolynomial.map_C]
  exact hqi0 (Fintype.linearIndependent_iff.mp hli (fun i => (q i).eval x) hsym0 i₀)

private theorem symbol_families_24000_6976 (w : I → K) (x : Geom) (hx : ∀ i : I, x ≠ embed (node i)) :
    ∃ r : ℕ → ℕ, sourceRank24000_6976 ≤ ∑ T ∈ Finset.range (cutoff24000_6976 + 1), r T ∧
      ∀ T ≤ cutoff24000_6976, ∃ e : Fin (r T) → Row 4,
        (∀ i, BankRow24000_6976 w T (e i)) ∧
        LinearIndependent Geom (fun i => K1_13_3.symbolAt x (e i)) := by
  classical
  let symLin : Row 4 →ₗ[Geom] K1_13_3.Symbol :=
    { toFun := K1_13_3.symbolAt x
      map_add' := map_add (K1_13_3.symbolAt x)
      map_smul' := fun c P => by
        change MvPolynomial.map (Polynomial.evalRingHom x) (c • P) =
          c • MvPolynomial.map (Polynomial.evalRingHom x) P
        ext m; simp [MvPolynomial.coeff_map, Polynomial.eval_smul] }
  let bankEval (T : ℕ) : bankSub24000_6976 w T →ₗ[Geom] K1_13_3.Symbol := symLin.comp (bankSub24000_6976 w T).subtype
  let linF : Polynomial Geom := Polynomial.X - Polynomial.C x
  have hlinNe : linF ≠ 0 := (Polynomial.monic_X_sub_C x).ne_zero
  have hlinDeg : linF.natDegree = 1 := Polynomial.natDegree_X_sub_C x
  have hsupp (P : Row 4) : (MvPolynomial.C linF * P).support = P.support := by
    ext m; simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul, ne_eq, mul_eq_zero, hlinNe, false_or]
  have hdiv (P : Row 4) (h0 : K1_13_3.symbolAt x P = 0) : ∃ Q : Row 4, MvPolynomial.C linF * Q = P := by
    have hdvd (m : JetExp) : linF ∣ P.coeff m := by
      rw [show linF = Polynomial.X - Polynomial.C x from rfl, Polynomial.dvd_iff_isRoot]
      simpa [K1_13_3.symbolAt, MvPolynomial.coeff_map] using congrArg (fun R : K1_13_3.Symbol => R.coeff m) h0
    choose q hq using hdvd
    refine ⟨∑ m ∈ P.support, MvPolynomial.monomial m (q m), ?_⟩
    apply MvPolynomial.ext; intro m
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
    by_cases hm : m ∈ P.support
    · rw [Finset.sum_eq_single m]
      · simp [hq m]
      · intro n _ hnm; simp [MvPolynomial.coeff_monomial, hnm]
      · intro h'; exact (h' hm).elim
    · rw [Finset.sum_eq_zero (fun n hn => by
        have hnm : n ≠ m := fun e => hm (e ▸ hn); simp [MvPolynomial.coeff_monomial, hnm]), mul_zero]
      exact (MvPolynomial.notMem_support_iff.mp hm).symm
  have hmul_iff (T : ℕ) (P : Row 4) :
      BankRow24000_6976 w (T + 1) (MvPolynomial.C linF * P) ↔ BankRow24000_6976 w T P := by
    have hshape : shape (MvPolynomial.C linF * P) = shape P := by
      unfold shape K1_13.indexDegree
      simp only [MvPolynomial.totalDegree_eq, MvPolynomial.degreeOf_eq_sup, hsupp]
    constructor
    · rintro ⟨hb, hw, hj, hc⟩
      refine ⟨hshape ▸ hb, ?_, fun m hm => hj m ((hsupp P).symm ▸ hm), ?_⟩
      · intro m hm
        have h := hw m ((hsupp P).symm ▸ hm)
        rw [MvPolynomial.coeff_C_mul, Polynomial.natDegree_mul hlinNe (MvPolynomial.mem_support_iff.mp hm), hlinDeg] at h
        omega
      · intro i S hS
        have hci := hc i S hS
        rw [atJet, map_mul, MvPolynomial.eval_C] at hci
        have hcop : IsCoprime ((Polynomial.X - Polynomial.C (embed (node i))) ^ 24000) linF := by
          apply IsCoprime.pow_left
          have hne : x - embed (node i) ≠ 0 := sub_ne_zero.mpr (hx i)
          refine ⟨Polynomial.C (x - embed (node i))⁻¹, -Polynomial.C (x - embed (node i))⁻¹, ?_⟩
          have h1 : (Polynomial.X - Polynomial.C (embed (node i))) - linF =
              Polynomial.C (x - embed (node i)) := by dsimp [linF]; rw [map_sub]; ring
          calc Polynomial.C (x - embed (node i))⁻¹ * (Polynomial.X - Polynomial.C (embed (node i))) +
                -Polynomial.C (x - embed (node i))⁻¹ * linF
              = Polynomial.C (x - embed (node i))⁻¹ * ((Polynomial.X - Polynomial.C (embed (node i))) - linF) := by ring
            _ = Polynomial.C (x - embed (node i))⁻¹ * Polynomial.C (x - embed (node i)) := by rw [h1]
            _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hne, map_one]
        exact hcop.dvd_of_dvd_mul_left hci
    · rintro ⟨hb, hw, hj, hc⟩
      refine ⟨hshape.symm ▸ hb, ?_, fun m hm => hj m ((hsupp P) ▸ hm), ?_⟩
      · intro m hm
        have hm' : m ∈ P.support := (hsupp P) ▸ hm
        have h := hw m hm'
        rw [MvPolynomial.coeff_C_mul, Polynomial.natDegree_mul hlinNe (MvPolynomial.mem_support_iff.mp hm'), hlinDeg]
        omega
      · intro i S hS
        rw [atJet, map_mul, MvPolynomial.eval_C]
        exact dvd_mul_of_dvd_right (hc i S hS) _
  have hker0 : LinearMap.ker (bankEval 0) = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro P hP
    obtain ⟨Q, hQ⟩ := hdiv P.val hP
    apply Subtype.ext; change P.val = 0; rw [← hQ]
    suffices Q = 0 by simp [this]
    apply MvPolynomial.ext; intro m; by_contra hnz
    have hm : m ∈ P.val.support := by rw [← hQ, hsupp]; exact MvPolynomial.mem_support_iff.mpr hnz
    have h := P.property.2.1 m hm
    rw [← hQ, MvPolynomial.coeff_C_mul, Polynomial.natDegree_mul hlinNe hnz, hlinDeg] at h; omega
  have hkerS (T : ℕ) : Module.finrank Geom (LinearMap.ker (bankEval (T + 1))) =
      Module.finrank Geom (bankSub24000_6976 w T) := by
    have h0 : K1_13_3.symbolAt x (MvPolynomial.C linF) = 0 := by
      simp only [K1_13_3.symbolAt, linF, MvPolynomial.map_C, Polynomial.coe_evalRingHom,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, map_zero]
    let mulR : Row 4 →ₗ[Geom] Row 4 :=
      { toFun := fun P => MvPolynomial.C linF * P
        map_add' := fun P Q => mul_add _ _ _
        map_smul' := fun c P => by
          simp only [RingHom.id_apply]; apply MvPolynomial.ext; intro m
          simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_smul, Polynomial.smul_eq_C_mul]; ring }
    have hker_mem (P : bankSub24000_6976 w T) :
        (⟨mulR P.val, (hmul_iff T P.val).mpr P.property⟩ : bankSub24000_6976 w (T + 1)) ∈
          LinearMap.ker (bankEval (T + 1)) := by
      rw [LinearMap.mem_ker]
      dsimp only [bankEval, symLin, mulR, LinearMap.comp_apply, Submodule.subtype_apply,
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_mul, h0, zero_mul]
    let L : bankSub24000_6976 w T →ₗ[Geom] LinearMap.ker (bankEval (T + 1)) :=
      { toFun := fun P => ⟨⟨mulR P.val, (hmul_iff T P.val).mpr P.property⟩, hker_mem P⟩
        map_add' := fun P Q => Subtype.ext (Subtype.ext (mulR.map_add P.val Q.val))
        map_smul' := fun c P => Subtype.ext (Subtype.ext (mulR.map_smul c P.val)) }
    have hL : Function.Bijective L := by
      have hnz : (MvPolynomial.C linF : Row 4) ≠ 0 := by simpa [MvPolynomial.C_eq_zero] using hlinNe
      constructor
      · intro P Q h; apply Subtype.ext
        have heq := congrArg (fun V : LinearMap.ker (bankEval (T + 1)) => V.val.val) h
        change MvPolynomial.C linF * P.val = MvPolynomial.C linF * Q.val at heq
        exact mul_left_cancel₀ hnz heq
      · intro P
        obtain ⟨Q, hQ⟩ := hdiv P.val.val (LinearMap.mem_ker.mp P.property)
        have hmem : BankRow24000_6976 w (T + 1) (MvPolynomial.C linF * Q) := by rw [hQ]; exact P.val.property
        refine ⟨⟨Q, (hmul_iff T Q).mp hmem⟩, Subtype.ext (Subtype.ext hQ)⟩
    exact (LinearEquiv.ofBijective L hL).finrank_eq.symm
  let r (T : ℕ) := Module.finrank Geom (LinearMap.range (bankEval T))
  refine ⟨r, ?_, fun T _ => ?_⟩
  · have heq (T : ℕ) : Module.finrank Geom (bankSub24000_6976 w T) = ∑ V ∈ Finset.range (T + 1), r V := by
      induction T with
      | zero =>
        have h := LinearMap.finrank_range_add_finrank_ker
          (K := Geom) (V := bankSub24000_6976 w 0) (V₂ := K1_13_3.Symbol) (bankEval 0)
        rw [hker0, finrank_bot, Nat.add_zero] at h
        simpa only [Nat.zero_add, Finset.sum_range_one] using h.symm
      | succ T ih =>
        have h := LinearMap.finrank_range_add_finrank_ker
          (K := Geom) (V := bankSub24000_6976 w (T + 1)) (V₂ := K1_13_3.Symbol) (bankEval (T + 1))
        rw [hkerS, ih, Nat.add_comm] at h
        rw [Finset.sum_range_succ]; exact h.symm
    obtain ⟨e, he, hmem⟩ := row4_24000_primary_rank_76_2350 w
    have hi : LinearIndependent Geom (fun i => (⟨e i, hmem i⟩ : bankSub24000_6976 w cutoff24000_6976)) :=
      LinearIndependent.of_comp (bankSub24000_6976 w cutoff24000_6976).subtype he
    rw [← heq]
    simpa only [Fintype.card_fin] using hi.fintype_card_le_finrank
  · let b := Module.finBasis Geom (LinearMap.range (bankEval T))
    choose e he using fun i : Fin (r T) => LinearMap.mem_range.mp (b i).property
    refine ⟨fun i => (e i).val, fun i => (e i).property, ?_⟩
    have h : LinearIndependent Geom (fun i => (b i).val) :=
      b.linearIndependent.map' (LinearMap.range (bankEval T)).subtype
        (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    have heq : (fun i => K1_13_3.symbolAt x (e i).val) = fun i => (b i).val := funext he
    rwa [heq]

/-- `m_p = 24000` `Row 4` Generic-Field layer filtration at `69.76` (`A = 179,672`, `h ≤ 2350`, `D = 133,421`). -/
theorem row4_24000_generic_layers_76_2350_tw {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hhits : ∀ γ ∈ Γ, ∃ H : Finset I, agreement6976 ≤ H.card ∧ ∀ j ∈ H, (s γ).eval (node j) = w j)
    (hdeg : ∀ γ ∈ Γ, (s γ).natDegree ≤ bankDegree6976_2350) :
    ∃ (d : ℕ → ℕ) (U : ℕ → Submodule GenericField (MvPolynomial (Fin 4) GenericField))
      (r₀ : ℕ) (Q_24K : Row 4)
      (rg : ∀ r ∈ Finset.Icc 1 maxOrder24000_6976, Fin (d r) → Row 4),
      layerNeed24000_6976 ≤ ∑ r ∈ Finset.Icc 1 maxOrder24000_6976, d r ∧
      (∀ r, d r ≤ symCount24000) ∧
      (367 ≤ r₀ ∧ r₀ ≤ maxOrder24000_6976 ∧ Q_24K ≠ 0 ∧ BankRow24000 w cutoff24000 Q_24K ∧
        MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) Q_24K ∈ U r₀) ∧
      (∀ r (hr : r ∈ Finset.Icc 1 maxOrder24000_6976),
        Submodule.span GenericField (Set.range (fun i =>
          MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) (rg r hr i))) = U r) ∧
      (∀ r (hr : r ∈ Finset.Icc 1 maxOrder24000_6976) (i : Fin (d r)),
        rg r hr i ≠ 0 ∧ InBox (shape (rg r hr i)) primaryBox24000 ∧
        K1_13.TrueWeightLE (rg r hr i) 5000000000 ∧
        ∀ γ ∈ Γ, OrderAt (rg r hr i) (extend (s γ)) r) ∧
      ∀ r ∈ Finset.Icc 1 maxOrder24000_6976,
        Module.finrank GenericField (U r) = d r ∧
        (∀ P ∈ U r, P.support ⊆ jetColumns24000) ∧
        ∀ P ∈ U r, P ≠ 0 →
          ∃ Q : Row 4, Q ≠ 0 ∧ Q.support = P.support ∧
            (∃ c : Polynomial Geom, c ≠ 0 ∧
              MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) Q =
                MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * P) ∧
            (∀ γ ∈ Γ, OrderAt Q (extend (s γ)) r) := by
  classical
  let used : Finset Geom := Finset.univ.image fun i : I => embed (node i)
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset used
  have hx' : ∀ i : I, x ≠ embed (node i) := fun i h =>
    hx (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩)
  obtain ⟨rT, hsumT, heT⟩ := symbol_families_24000_6976 w x hx'
  have hpart_gen : ∀ (N W R : ℕ), 0 < W → N / W + 1 ≤ R →
      ∑ T ∈ Finset.range (N + 1), rT T ≤
      ∑ u ∈ Finset.range W, ∑ r ∈ Finset.Icc 1 R,
        (if (r - 1) * W + u ≤ N then rT (N - ((r - 1) * W + u)) else 0) := by
    intro N W R hW hR
    let phi (T : ℕ) : ℕ × ℕ := ((N - T) % W, (N - T) / W + 1)
    let valG (u r : ℕ) : ℕ := if (r - 1) * W + u ≤ N then rT (N - ((r - 1) * W + u)) else 0
    have hmaps : ∀ T ∈ Finset.range (N + 1), phi T ∈ (Finset.range W) ×ˢ (Finset.Icc 1 R) := by
      intro T hT
      have hTle : T ≤ N := by have := Finset.mem_range.mp hT; omega
      dsimp only [phi]
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hW),
        Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le _), ?_⟩⟩
      have : (N - T) / W ≤ N / W := Nat.div_le_div_right (by omega); omega
    have hinj : Set.InjOn phi (Finset.range (N + 1) : Set ℕ) := by
      intro T1 h1 T2 h2 heq
      have h1le : T1 ≤ N := by have := Finset.mem_range.mp (Finset.mem_coe.mp h1); omega
      have h2le : T2 ≤ N := by have := Finset.mem_range.mp (Finset.mem_coe.mp h2); omega
      have hmod : (N - T1) % W = (N - T2) % W := congrArg Prod.fst heq
      have hdiv : (N - T1) / W = (N - T2) / W := by
        have := congrArg Prod.snd heq; dsimp only [phi] at this; omega
      have h1' := Nat.div_add_mod (N - T1) W
      have h2' := Nat.div_add_mod (N - T2) W
      rw [hdiv, hmod] at h1'; omega
    have hval_phi (T : ℕ) (hT : T ∈ Finset.range (N + 1)) : valG (phi T).1 (phi T).2 = rT T := by
      have hTle : T ≤ N := by have := Finset.mem_range.mp hT; omega
      dsimp only [valG, phi]
      have hdm : ((N - T) / W) * W + (N - T) % W = N - T := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod (N - T) W
      have hsub1 : (N - T) / W + 1 - 1 = (N - T) / W := rfl
      have hle' : N - T ≤ N := Nat.sub_le N T
      rw [hsub1, hdm]; simp only [hle', ite_true]; congr 1; omega
    rw [← Finset.sum_product']
    calc ∑ T ∈ Finset.range (N + 1), rT T
        = ∑ T ∈ Finset.range (N + 1), valG (phi T).1 (phi T).2 :=
            Finset.sum_congr rfl fun T hT => (hval_phi T hT).symm
      _ = ∑ p ∈ (Finset.range (N + 1)).image phi, valG p.1 p.2 :=
            (Finset.sum_image (f := fun p : ℕ × ℕ => valG p.1 p.2) hinj).symm
      _ ≤ ∑ p ∈ (Finset.range W) ×ˢ (Finset.Icc 1 R), valG p.1 p.2 :=
            Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hmaps)
  let Tof (u r : ℕ) : ℕ := cutoff24000_6976 - ((r - 1) * layerWidth24000_6976 + u)
  let val (u r : ℕ) : ℕ :=
    if (r - 1) * layerWidth24000_6976 + u ≤ cutoff24000_6976 then rT (Tof u r) else 0
  have hpart : ∑ T ∈ Finset.range (cutoff24000_6976 + 1), rT T ≤
      ∑ u ∈ Finset.range layerWidth24000_6976, ∑ r ∈ Finset.Icc 1 maxOrder24000_6976, val u r :=
    hpart_gen cutoff24000_6976 layerWidth24000_6976 maxOrder24000_6976 (by norm_num) (by norm_num)
  have hex_u : ∃ u ∈ Finset.range layerWidth24000_6976,
      layerNeed24000_6976 ≤ ∑ r ∈ Finset.Icc 1 maxOrder24000_6976, val u r := by
    by_contra hno; push Not at hno
    have hlt : ∑ u ∈ Finset.range layerWidth24000_6976, ∑ r ∈ Finset.Icc 1 maxOrder24000_6976, val u r ≤
        layerWidth24000_6976 * (layerNeed24000_6976 - 1) := by
      calc _ ≤ ∑ _ ∈ Finset.range layerWidth24000_6976, (layerNeed24000_6976 - 1) :=
            Finset.sum_le_sum fun u hu => by have := hno u hu; omega
        _ = layerWidth24000_6976 * (layerNeed24000_6976 - 1) := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hgt : layerWidth24000_6976 * (layerNeed24000_6976 - 1) < sourceRank24000_6976 := by norm_num
    exact not_lt_of_ge ((hsumT.trans hpart).trans hlt) hgt
  obtain ⟨u₀, hu₀, hsum_u₀⟩ := hex_u
  have hu₀_lt : u₀ < layerWidth24000_6976 := Finset.mem_range.mp hu₀
  let d (r : ℕ) : ℕ := if r ∈ Finset.Icc 1 maxOrder24000_6976 then val u₀ r else 0
  have hd_eq (r : ℕ) (hr : r ∈ Finset.Icc 1 maxOrder24000_6976)
      (hle : (r - 1) * layerWidth24000_6976 + u₀ ≤ cutoff24000_6976) : d r = rT (Tof u₀ r) := by
    dsimp only [d, val]; simp only [hr, hle, ite_true]
  let rowGen (r : ℕ) : Fin (d r) → Row 4 := fun i =>
    if hr : r ∈ Finset.Icc 1 maxOrder24000_6976 then
      if hle : (r - 1) * layerWidth24000_6976 + u₀ ≤ cutoff24000_6976 then
        Classical.choose (heT (Tof u₀ r) (by dsimp [Tof]; omega)) (i.cast (hd_eq r hr hle))
      else (by exfalso; have hi := i.isLt; have h0 : d r = 0 := (by dsimp only [d, val]; simp only [hr, hle, ite_true, ite_false]); omega)
    else (by exfalso; have hi := i.isLt; have h0 : d r = 0 := (by dsimp only [d]; simp only [hr, ite_false]); omega)
  let toG : Row 4 →+* MvPolynomial (Fin 4) GenericField :=
    MvPolynomial.map (algebraMap (Polynomial Geom) GenericField)
  let U (r : ℕ) : Submodule GenericField (MvPolynomial (Fin 4) GenericField) :=
    Submodule.span GenericField (Set.range (fun i : Fin (d r) => toG (rowGen r i)))
  have hrow_props (r : ℕ) (hr : r ∈ Finset.Icc 1 maxOrder24000_6976) (i : Fin (d r)) :
      BankRow24000_6976 w (Tof u₀ r) (rowGen r i) ∧ (r - 1) * layerWidth24000_6976 + u₀ ≤ cutoff24000_6976 := by
    have hle : (r - 1) * layerWidth24000_6976 + u₀ ≤ cutoff24000_6976 := by
      by_contra h; have hi := i.isLt; have h0 : d r = 0 := (by dsimp only [d, val]; simp only [hr, h, ite_true, ite_false]); omega
    refine ⟨?_, hle⟩
    dsimp only [rowGen]; simp only [hr, hle, dite_true]
    exact (Classical.choose_spec (heT (Tof u₀ r) (by dsimp [Tof]; omega))).1 _
  have hrow_li (r : ℕ) (hr : r ∈ Finset.Icc 1 maxOrder24000_6976) :
      LinearIndependent GenericField (fun i : Fin (d r) => toG (rowGen r i)) := by
    by_cases hle : (r - 1) * layerWidth24000_6976 + u₀ ≤ cutoff24000_6976
    · apply linearIndependent_generic_of_symbolAt_6976 x
      have hspec := (Classical.choose_spec (heT (Tof u₀ r) (by dsimp [Tof]; omega))).2
      have heq : (fun i : Fin (d r) => K1_13_3.symbolAt x (rowGen r i)) =
          (fun j => K1_13_3.symbolAt x (Classical.choose (heT (Tof u₀ r) (by dsimp [Tof]; omega)) j)) ∘
            (Fin.cast (hd_eq r hr hle)) := by
        funext i; dsimp only [rowGen, Function.comp]; simp only [hr, hle, dite_true]
      rw [heq]; exact hspec.comp _ (Fin.cast_injective _)
    · have hd0 : d r = 0 := by dsimp only [d, val]; simp only [hr, hle, ite_true, ite_false]
      rw [Fintype.linearIndependent_iff]; intro g _ i; exfalso; have := i.isLt; omega
  have hsupp_gen (r : ℕ) (hr : r ∈ Finset.Icc 1 maxOrder24000_6976) (P : MvPolynomial (Fin 4) GenericField)
      (hP : P ∈ U r) : P.support ⊆ jetColumns24000 := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
    · rintro _ ⟨i, rfl⟩ m hm
      have hm' : m ∈ (rowGen r i).support := MvPolynomial.support_map_subset _ _ hm
      exact jetExponents24000_finite.mem_toFinset.mpr ((hrow_props r hr i).1.2.2.1 m hm')
    · intro m hm; simp at hm
    · intro a b _ _ ha hb m hm
      exact (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim (ha ·) (hb ·)
    · intro c a _ ha m hm
      exact ha (MvPolynomial.support_smul hm)
  have hd_sum : layerNeed24000_6976 ≤ ∑ r ∈ Finset.Icc 1 maxOrder24000_6976, d r :=
    hsum_u₀.trans (le_of_eq (Finset.sum_congr rfl fun r hr => by dsimp only [d]; simp only [hr, ite_true]))
  have hd_le : ∀ r, d r ≤ symCount24000 := by
    intro r
    by_cases hr : r ∈ Finset.Icc 1 maxOrder24000_6976
    · let W := MvPolynomial.restrictSupport GenericField (jetColumns24000 : Set JetExp)
      have hleW : U r ≤ W := fun P hP => (MvPolynomial.mem_restrictSupport_iff GenericField).mpr
        fun m hm => hsupp_gen r hr P hP hm
      let : Module.Finite GenericField W := MvPolynomial.restrictSupport_finite jetColumns24000.finite_toSet
      have hfin : Module.finrank GenericField (U r) ≤ Module.finrank GenericField W := Submodule.finrank_mono hleW
      rw [MvPolynomial.finrank_restrictSupport_finset, jetColumns24000_card] at hfin
      have hdim : Module.finrank GenericField (U r) = d r := by
        rw [finrank_span_eq_card (hrow_li r hr), Fintype.card_fin]
      exact hdim ▸ hfin
    · dsimp only [d]; simp only [hr, ite_false]; exact Nat.zero_le _
  have hex_r₀ : ∃ r₀ ∈ Finset.Icc 367 maxOrder24000_6976, 0 < d r₀ := by
    by_contra hno; push Not at hno
    have hsplit : Finset.Icc 1 maxOrder24000_6976 ⊆ Finset.Icc 1 366 ∪ Finset.Icc 367 maxOrder24000_6976 := by
      intro r hr; simp only [Finset.mem_Icc, Finset.mem_union] at hr ⊢; omega
    have hle1 : ∑ r ∈ Finset.Icc 1 maxOrder24000_6976, d r ≤
        (∑ r ∈ Finset.Icc 1 366, d r) + ∑ r ∈ Finset.Icc 367 maxOrder24000_6976, d r := by
      calc _ ≤ ∑ r ∈ Finset.Icc 1 366 ∪ Finset.Icc 367 maxOrder24000_6976, d r := Finset.sum_le_sum_of_subset hsplit
        _ ≤ _ := by have := Finset.sum_union_inter (s₁ := Finset.Icc 1 366) (s₂ := Finset.Icc 367 maxOrder24000_6976) (f := d); omega
    have hhi0 : ∑ r ∈ Finset.Icc 367 maxOrder24000_6976, d r = 0 :=
      Finset.sum_eq_zero fun r hr => Nat.eq_zero_of_le_zero (hno r hr)
    have hlo : ∑ r ∈ Finset.Icc 1 366, d r ≤ 366 * symCount24000 := by
      calc _ ≤ ∑ _ ∈ Finset.Icc 1 366, symCount24000 := Finset.sum_le_sum fun r _ => hd_le r
        _ = 366 * symCount24000 := by rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
    have hlt : 366 * symCount24000 < layerNeed24000_6976 := by norm_num
    omega
  obtain ⟨r₀, hr₀_mem, hr₀_pos⟩ := hex_r₀
  have hr₀_1 : r₀ ∈ Finset.Icc 1 maxOrder24000_6976 :=
    Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hr₀_mem).1; omega, (Finset.mem_Icc.mp hr₀_mem).2⟩
  let Q_24K : Row 4 := rowGen r₀ ⟨0, hr₀_pos⟩
  have hQ24K_ne : Q_24K ≠ 0 := fun h0 => by
    have hli := hrow_li r₀ hr₀_1
    have hnz := hli.ne_zero ⟨0, hr₀_pos⟩
    exact hnz (by change toG Q_24K = 0; rw [h0, map_zero])
  have hQ24K_bank : BankRow24000 w cutoff24000 Q_24K := by
    have hp := (hrow_props r₀ hr₀_1 ⟨0, hr₀_pos⟩).1
    refine ⟨hp.1, fun m hm => ?_, hp.2.2.1, hp.2.2.2⟩
    have hw0 := hp.2.1 m hm
    have htot : m.sum (fun _ a => a) ≤ 32160 := (MvPolynomial.le_totalDegree hm).trans hp.1.1
    have hdiff : m.sum (fun i a => (Koala6978.Jet4.Descent.bankDegree6977 - i.val) * a) ≤
        m.sum (fun i a => (bankDegree6976_2350 - i.val) * a) + 20 * m.sum (fun _ a => a) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Finsupp.sum_fintype _ _ (fun _ => by simp),
        Finsupp.sum_fintype _ _ (fun _ => rfl), Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hi : i.val < 4 := i.isLt
      have h1 : Koala6978.Jet4.Descent.bankDegree6977 - i.val = (bankDegree6976_2350 - i.val) + 20 := by
        change 133441 - i.val = (133421 - i.val) + 20; omega
      rw [h1, add_mul]
    have hTle : Tof u₀ r₀ ≤ cutoff24000_6976 - 365 * layerWidth24000_6976 := by
      dsimp only [Tof]
      have h1 : 365 ≤ r₀ - 1 := by have := (Finset.mem_Icc.mp hr₀_mem).1; omega
      have h2 : 365 * layerWidth24000_6976 ≤ (r₀ - 1) * layerWidth24000_6976 + u₀ :=
        (Nat.mul_le_mul_right _ h1).trans (Nat.le_add_right _ _)
      exact Nat.sub_le_sub_left h2 _
    have hnum : cutoff24000_6976 - 365 * layerWidth24000_6976 + 20 * 32160 ≤ cutoff24000 := by norm_num
    have hmul : 20 * m.sum (fun _ a => a) ≤ 20 * 32160 := Nat.mul_le_mul_left 20 htot
    change (Q_24K.coeff m).natDegree + m.sum (fun i a => (bankDegree6976_2350 - i.val) * a) ≤ Tof u₀ r₀ at hw0
    omega
  have hrg_ord (r : ℕ) (hr : r ∈ Finset.Icc 1 maxOrder24000_6976) (i : Fin (d r)) :
      ∀ γ ∈ Γ, OrderAt (rowGen r i) (extend (s γ)) r := by
    intro γ hγ
    obtain ⟨hbank, hle⟩ := hrow_props r hr i
    obtain ⟨Tγ, hTγ_card, hTγ_hits⟩ := hhits γ hγ
    have hSdeg : (extend (s γ)).natDegree ≤ bankDegree6976_2350 :=
      Polynomial.natDegree_map_le.trans (hdeg γ hγ)
    have hhits' : ∀ j ∈ Tγ, (extend (s γ)).eval (embed (node j)) = embed (w j) := fun j hj => by
      rw [extend, Polynomial.eval_map_apply, hTγ_hits j hj]
    have hord := order_of_contact_24000_6976 w (rowGen r i) (by dsimp [Tof]; omega)
      hbank.2.1 hbank.2.2.2 hSdeg hTγ_card hhits'
    have hreq : RequiredOrder24000_6976 (Tof u₀ r) = r := by
      unfold RequiredOrder24000_6976; dsimp only [Tof]
      have hsub : cutoff24000_6976 - (cutoff24000_6976 - ((r - 1) * layerWidth24000_6976 + u₀)) =
          (r - 1) * layerWidth24000_6976 + u₀ := by omega
      rw [hsub, Nat.add_div_of_dvd_right (dvd_mul_left layerWidth24000_6976 (r - 1)),
        Nat.mul_div_cancel _ (by norm_num : 0 < layerWidth24000_6976), Nat.div_eq_of_lt hu₀_lt, add_zero]
      have hr1 := (Finset.mem_Icc.mp hr).1; omega
    rwa [hreq] at hord
  have hrg_props (r : ℕ) (hr : r ∈ Finset.Icc 1 maxOrder24000_6976) (i : Fin (d r)) :
      rowGen r i ≠ 0 ∧ InBox (shape (rowGen r i)) primaryBox24000 ∧
      K1_13.TrueWeightLE (rowGen r i) 5000000000 ∧
      ∀ γ ∈ Γ, OrderAt (rowGen r i) (extend (s γ)) r := by
    have hne : rowGen r i ≠ 0 := fun h0 =>
      (hrow_li r hr).ne_zero i (by change toG (rowGen r i) = 0; rw [h0, map_zero])
    have hp := (hrow_props r hr i).1
    refine ⟨hne, hp.1, fun m hm => ?_, hrg_ord r hr i⟩
    have hw0 := hp.2.1 m hm
    have htot : m.sum (fun _ a => a) ≤ 32160 := (MvPolynomial.le_totalDegree hm).trans hp.1.1
    have hdiff : m.sum (fun i a => (133671 - i.val) * a) ≤
        m.sum (fun i a => (bankDegree6976_2350 - i.val) * a) + 250 * m.sum (fun _ a => a) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Finsupp.sum_fintype _ _ (fun _ => by simp),
        Finsupp.sum_fintype _ _ (fun _ => rfl), Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      have hk : k.val < 4 := k.isLt
      have h1 : 133671 - k.val = (bankDegree6976_2350 - k.val) + 250 := by
        change 133671 - k.val = (133421 - k.val) + 250; omega
      rw [h1, add_mul]
    have hTle : Tof u₀ r ≤ cutoff24000_6976 := Nat.sub_le _ _
    have hmul : 250 * m.sum (fun _ a => a) ≤ 250 * 32160 := Nat.mul_le_mul_left 250 htot
    have hnum : cutoff24000_6976 + 250 * 32160 ≤ 5000000000 := by norm_num
    change ((rowGen r i).coeff m).natDegree + m.sum (fun k a => (bankDegree6976_2350 - k.val) * a) ≤ Tof u₀ r at hw0
    omega
  refine ⟨d, U, r₀, Q_24K, fun r _ => rowGen r, hd_sum, hd_le,
    ⟨(Finset.mem_Icc.mp hr₀_mem).1, (Finset.mem_Icc.mp hr₀_mem).2, hQ24K_ne, hQ24K_bank,
      Submodule.subset_span ⟨⟨0, hr₀_pos⟩, rfl⟩⟩,
    fun r _ => rfl, hrg_props, ?_⟩
  · intro r hr
    refine ⟨by rw [finrank_span_eq_card (hrow_li r hr), Fintype.card_fin], hsupp_gen r hr, ?_⟩
    intro P hP hPne
    rw [Submodule.mem_span_range_iff_exists_fun] at hP
    obtain ⟨c, hc⟩ := hP
    have hex_frac (i : Fin (d r)) : ∃ num : Polynomial Geom, ∃ den : nonZeroDivisors (Polynomial Geom),
        c i = IsLocalization.mk' GenericField num den := by
      obtain ⟨⟨num, den⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (c i)
      exact ⟨num, den, h.symm⟩
    choose num den hden using hex_frac
    let D : Polynomial Geom := ∏ i : Fin (d r), (den i).1
    have hDne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => nonZeroDivisors.ne_zero (den i).2
    let p (i : Fin (d r)) : Polynomial Geom := num i * ∏ j ∈ Finset.univ.erase i, (den j).1
    have hp_eq (i : Fin (d r)) : algebraMap (Polynomial Geom) GenericField (p i) =
        algebraMap (Polynomial Geom) GenericField D * c i := by
      rw [hden i]
      have hD_split : D = (den i).1 * ∏ j ∈ Finset.univ.erase i, (den j).1 :=
        (Finset.mul_prod_erase Finset.univ (fun j => (den j).1) (Finset.mem_univ i)).symm
      have hden_ne : algebraMap (Polynomial Geom) GenericField (den i).1 ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr
          (nonZeroDivisors.ne_zero (den i).2)
      apply mul_right_cancel₀ hden_ne
      calc algebraMap (Polynomial Geom) GenericField (p i) * algebraMap (Polynomial Geom) GenericField (den i).1
          = algebraMap (Polynomial Geom) GenericField (num i) *
              (algebraMap (Polynomial Geom) GenericField (den i).1 *
                algebraMap (Polynomial Geom) GenericField (∏ j ∈ Finset.univ.erase i, (den j).1)) := by
            simp only [p, map_mul]; ring
        _ = algebraMap (Polynomial Geom) GenericField (num i) * algebraMap (Polynomial Geom) GenericField D := by
            rw [← map_mul, ← hD_split]
        _ = algebraMap (Polynomial Geom) GenericField D * (algebraMap (Polynomial Geom) GenericField (den i).1 *
              IsLocalization.mk' GenericField (num i) (den i)) := by
            rw [IsLocalization.mk'_spec' GenericField (num i) (den i)]; ring
        _ = _ := by ring
    let Q : Row 4 := ∑ i : Fin (d r), MvPolynomial.C (p i) * rowGen r i
    have hQmap : toG Q = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField D) * P := by
      simp only [Q, toG, map_sum, map_mul, MvPolynomial.map_C]
      rw [← hc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hp_eq i, MvPolynomial.smul_eq_C_mul, MvPolynomial.C_mul, mul_assoc]
    have hDgen_ne : algebraMap (Polynomial Geom) GenericField D ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr hDne
    have hQne : Q ≠ 0 := by
      intro h0; dsimp only [toG] at hQmap; rw [h0, map_zero] at hQmap
      exact mul_ne_zero (by simpa [MvPolynomial.C_eq_zero] using hDgen_ne) hPne hQmap.symm
    have hQsupp : Q.support = P.support := by
      ext m
      have hinj := IsFractionRing.injective (Polynomial Geom) GenericField
      simp only [MvPolynomial.mem_support_iff, ne_eq]
      have hc' := congrArg (fun R => R.coeff m) hQmap
      simp only [toG, MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul] at hc'
      constructor
      · intro hqm hpm; apply hqm
        have : algebraMap (Polynomial Geom) GenericField (Q.coeff m) = 0 := by rw [hc', hpm, mul_zero]
        exact hinj (this.trans (map_zero _).symm)
      · intro hpm hqm; apply hpm
        rw [hqm, map_zero] at hc'
        exact (mul_eq_zero.mp hc'.symm).resolve_left hDgen_ne
    refine ⟨Q, hQne, hQsupp, ⟨D, hDne, hQmap⟩, ?_⟩
    intro γ hγ
    apply orderAt_sum_6976
    intro i _
    apply orderAt_C_mul_6976
    obtain ⟨hbank, hle⟩ := hrow_props r hr i
    obtain ⟨Tγ, hTγ_card, hTγ_hits⟩ := hhits γ hγ
    have hSdeg : (extend (s γ)).natDegree ≤ bankDegree6976_2350 :=
      Polynomial.natDegree_map_le.trans (hdeg γ hγ)
    have hhits' : ∀ j ∈ Tγ, (extend (s γ)).eval (embed (node j)) = embed (w j) := fun j hj => by
      rw [extend, Polynomial.eval_map_apply, hTγ_hits j hj]
    have hord := order_of_contact_24000_6976 w (rowGen r i) (by dsimp [Tof]; omega)
      hbank.2.1 hbank.2.2.2 hSdeg hTγ_card hhits'
    have hreq : RequiredOrder24000_6976 (Tof u₀ r) = r := by
      unfold RequiredOrder24000_6976; dsimp only [Tof]
      have hsub : cutoff24000_6976 - (cutoff24000_6976 - ((r - 1) * layerWidth24000_6976 + u₀)) =
          (r - 1) * layerWidth24000_6976 + u₀ := by omega
      rw [hsub, Nat.add_div_of_dvd_right (dvd_mul_left layerWidth24000_6976 (r - 1)),
        Nat.mul_div_cancel _ (by norm_num : 0 < layerWidth24000_6976), Nat.div_eq_of_lt hu₀_lt, add_zero]
      have hr1 := (Finset.mem_Icc.mp hr).1; omega
    rwa [hreq] at hord


end

end Koala6978.Jet4.Row4Bank24000_6976_Tw

end

-- merged module: Jet4_Subcase2bAncillary
section
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 2500000
set_option maxRecDepth 30000

/-!
# Complete Ancillary + Peeling + Ladder Assembly for Operation Mog-6976 (`Jet4_Subcase2bAncillary`)

Closes the full `h ≤ 2350`, `A = 179,672` ancillary descent bound:
- **`Γ_anc.card ≤ 1,238,000,000,000,000`** (`1,233.695 T` exact sound sum, `+4.305 T` slack!),
- Exports `(T1, Γ₁, T2, Γ₂, V)` satisfying ALL preconditions of
  `Jet4_Subcase2bPool24k.subcase2b_global_pool_bound_24k_caseA/B`!
-/

namespace Koala6978.Jet4.Subcase2bAncillary

noncomputable section

open Finset MvPolynomial
open K1 (I K node)
open K1_13 (Geom Row Shape InBox extend shape atJet OrderAt)
open K1_13_6 (GenericField GeoField GeoJets toGeneric separant Invariant intersectionIdeal markIdeal)
open Koala6978.Jet4.Descent (Messages6977 pr714LayerNeed77)
open Koala6978.Jet4.Row4Bank8000 (primaryBox8000 jetColumns8000 maxOrder8000 symCount8000 layerNeed8000)
open Koala6978.Jet4.Row4Bank24000 (primaryBox24000 jetColumns24000 maxOrder24000 symCount24000
  layerNeed24000 cutoff24000 BankRow24000)
open Koala6978.Jet4.Row4Bank24000_6976 (agreement6976 bankDegree6976_2350 maxOrder24000_6976
  layerNeed24000_6976)
open Koala6978.Jet4.Row4Bank24000_6976_Tw (row4_24000_generic_layers_76_2350_tw)
open Koala6978.Jet4.Subcase2bCore (shape4 shape4_mul_eq linWeight MemSymbolicPower)
open Koala6978.Jet4.Subcase2bSound (shape4_three_t_le_j shape4_j_le_two_b_add_t
  symPowSubmodule)
open Koala6978.Jet4.Subcase2bSound24k (jetSubmodule24000)
open Koala6978.Jet4.Subcase2bSound24k_V4 (NEED_SHIFT1_6976)
open Koala6978.Jet4.Subcase2bCertBase (CAP_UNIT capW8000)
open Koala6978.Jet4.Subcase2b (GenJets genToGeo toGen toGen_injective shape4_toGen GoodSurface2b
  clearDenom_irred_genToRow4 isPersPR714Shape2b height_comap_genToGeo_eq)
open Koala6978.Jet4.Subcase2bRow4 (Bank4Data IsKeptFactor IsKeptSurface GenBankRow77
  generic_basis_layers_77 pr714_basis_layers_77 row4_8000_basis_layers_77
  trueWeight_of_genBankRow exists_pr43_row genToGeo_toGen)
open Koala6978.Jet4.Subcase2bBank230 (primaryBox230 maxOrder230 symCount230
  layerNeed230 sourceRank230 row4_230_primary_rank_77 bank230_77)
open Koala6978.Jet4.Subcase2bCase2a (orderAt_C_mul_row orderAt_finset_sum_row)
open Koala6978.Jet4.Subcase2bCase2aCut (IsGeoKeptSurface)
open Koala6978.Jet4.Subcase2bBoxUb (checkFactorFailBox4 not_isKeptFactor_of_box4Ub_lt)
open Koala6978.Jet4.Subcase2b5D (GlobalDim2Cont globalDim2Cont_card_le atJet_eq_zero_of_orderAt_5d)
open Koala6978.Jet4.Subcase2bPers24BDefs (maxPersistentB24B)
open Koala6978.Jet4.Subcase2bAncLeadDefs (isPers24BShape2b needL24K)
open Koala6978.Jet4.Subcase2bAncLead (isPersPR714_imp_24B dvd_row4_of_toGen_dvd
  bad_pers_pow_24k_dvd gamma_lead_24k_bound_77)
open Koala6978.Jet4.Subcase2bAncAux (isKeptSurface_of_geoKept_of_box exists_liftChain_t1
  isPers24B_of_kept_PR0 trueWeight_of_dvd_row4 trueWeight_separant_of_le
  exists_basis_cut_of_not_kept_tw badPairs_of_Q230)
open Koala6978.Jet4.Subcase2bAncillaryCore (kept_g230_prod_w17_le kept_pr0_prod_w17_le
  kept_p8k60_factor_shape kept_p8k60_prod_w17_le g230_dispatch_p8k60)
open Koala6978.Jet4.Subcase2bAncillaryCore2 (kept_p8k30_prod_w17_le g230_dispatch_p30_to22)
open Koala6978.Jet4.Subcase2bAncRow3 (isKeptSurface_of_geoKept_univ row2_factor_bound_77
  row2_factor_bound_30 row3_R1_bound_77)
open Koala6978.Jet4.Subcase2bAncAnchor (anchor66_bound_76)
open Koala6978.Jet4.Subcase2bGood2bDispatch (mem_pow3_of_pow_mul_mem_U_of_kept
  g230_dispatch_pr0_good2b g230_dispatch_k200_good2b)
open Koala6978.Jet4.Subcase2bAncRungs (rung1_dispatch_76 rung2_dispatch_76
  seq_peel_good2b rung3_dispatch_76)
open Koala6978.Jet4.Case2C (totalPrice78)
open Koala6978.Jet4.Subcase2bCase2C24B (case2C_tw_totalPrice78)
open scoped BigOperators Classical

/-! ### Section 1: `24K@28 → Pers24B`, Factor Extraction, Bank Builders, & Simple Sequential Peeler -/

private theorem sum_toFinset_le_list_map_sum {α : Type*} [DecidableEq α] (l : List α) (f : α → ℕ) :
    ∑ x ∈ l.toFinset, f x ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases ha : a ∈ tl.toFinset
    · rw [Finset.insert_eq_of_mem ha]; omega
    · rw [Finset.sum_insert ha]; omega

private theorem sum_toFinset_eq_list_map_sum_of_nodup {α : Type*} [DecidableEq α] {l : List α}
    (hnd : l.Nodup) (f : α → ℕ) :
    ∑ x ∈ l.toFinset, f x = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    rw [List.toFinset_cons, List.map_cons, List.sum_cons,
      Finset.sum_insert (by rw [List.mem_toFinset]; exact hnd.1), ih hnd.2]

private theorem sum_image_le_nat {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) (g : β → ℕ) :
    ∑ y ∈ s.image f, g y ≤ ∑ x ∈ s, g (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases hmem : f a ∈ t.image f
    · rw [Finset.insert_eq_of_mem hmem]; omega
    · rw [Finset.sum_insert hmem]; omega

private theorem sum_biUnion_le_nat {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β) (g : β → ℕ) :
    ∑ y ∈ s.biUnion t, g y ≤ ∑ x ∈ s, ∑ y ∈ t x, g y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ y ∈ t a ∪ u.biUnion t, g y ≤ (∑ y ∈ t a, g y) + ∑ y ∈ u.biUnion t, g y := by
      have := Finset.sum_union_inter (s₁ := t a) (s₂ := u.biUnion t) (f := g); omega
    omega

private theorem list_map_b_le_w17 (l : List (Row 4)) :
    (l.map fun F => (shape F).b).sum ≤ (l.map fun F => linWeight 1 7 0 (shape F)).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha : (shape a).b ≤ linWeight 1 7 0 (shape a) := by unfold linWeight; omega
    omega

private theorem shape_eq_of_associated_toGen_anc {A B : Row 4} (hA0 : A ≠ 0) (_hB0 : B ≠ 0)
    (hass : Associated (toGen A) (toGen B)) : shape A = shape B := by
  obtain ⟨u, hu⟩ := hass
  have h1 : shape4 (1 : GenJets) = ⟨0, 0, 0⟩ := by
    have : (1 : GenJets) = toGen 1 := (map_one toGen).symm
    rw [this, shape4_toGen]; simp [shape, K1_13.indexDegree]
  have hu_sh : shape4 (u : GenJets) = ⟨0, 0, 0⟩ := by
    have hm := shape4_mul_eq (k := GenericField) u.ne_zero u⁻¹.ne_zero
    rw [Units.mul_inv, h1] at hm
    rcases ha : shape4 (u : GenJets) with ⟨ub, uj, ut⟩; rw [ha] at hm; dsimp only at hm
    have h1' : ub = 0 := by omega
    have h2' : uj = 0 := by omega
    have h3' : ut = 0 := by omega
    subst h1' h2' h3'; rfl
  have hm := shape4_mul_eq (k := GenericField)
    (fun h => hA0 (toGen_injective (h.trans (map_zero _).symm))) u.ne_zero
  rw [hu, hu_sh, shape4_toGen, shape4_toGen] at hm
  rcases ha : shape A with ⟨ab, aj, at_⟩; rcases hb : shape B with ⟨bb, bj, bt⟩
  rw [ha, hb] at hm; dsimp only at hm
  have h1' : ab = bb := by omega
  have h2' : aj = bj := by omega
  have h3' : at_ = bt := by omega
  subst h1' h2' h3'; rfl

private theorem pairwise_not_assoc_forall {l : List (Row 4)}
    (hpw : l.Pairwise fun A B => ¬ Associated (toGen A) (toGen B)) :
    ∀ G₁ ∈ l.toFinset, ∀ G₂ ∈ l.toFinset, G₁ ≠ G₂ → ¬ Associated (toGen G₁) (toGen G₂) := by
  induction l with
  | nil => intro _ h; simp at h
  | cons a tl ih =>
    rw [List.pairwise_cons] at hpw
    intro G₁ h1 G₂ h2 hne
    rw [List.toFinset_cons, Finset.mem_insert] at h1 h2
    rcases h1 with rfl | h1' <;> rcases h2 with rfl | h2'
    · exact absurd rfl hne
    · exact hpw.1 G₂ (List.mem_toFinset.mp h2')
    · exact fun ha => hpw.1 G₁ (List.mem_toFinset.mp h1') ha.symm
    · exact ih hpw.2 G₁ h1' G₂ h2' hne

private theorem k24_28_j11_kill :
    checkFactorFailBox4 32160 13920 4320 1 11 1 symCount24000 layerNeed24000_6976 28 = true := by decide +kernel

private theorem k24_28_maxB_ok :
    (List.range 8).all (fun k =>
      let j := k + 3
      checkFactorFailBox4 32160 13920 4320 (maxPersistentB24B j + 1) j 1 symCount24000
        layerNeed24000_6976 28) = true := by decide +kernel

private theorem isPers24B_of_kept_24K28 {Γ : Finset K} {s : K → Polynomial K}
    (B_24K28 B_24K60 : Bank4Data Γ s)
    (h28_box : B_24K28.box = ⟨32160, 13920, 4320⟩) (h28_sym : B_24K28.symCount = symCount24000)
    (h28_need : B_24K28.layerNeed = layerNeed24000_6976) (h28_sh : B_24K28.shift = 28)
    (h60_sh : B_24K60.shift = 60) (h_same_U : ∀ r, B_24K60.U r = B_24K28.U r)
    (h_same_max : B_24K60.maxOrder = B_24K28.maxOrder)
    {F : Row 4} (hF : Irreducible (toGen F)) (ht1 : 1 ≤ (shape F).t)
    (hkept28 : IsKeptFactor B_24K28 (toGen F)) :
    isPers24BShape2b (shape F).b (shape F).j (shape F).t = true ∧ IsKeptFactor B_24K60 (toGen F) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  have hb1 : 1 ≤ (shape F).b := by omega
  have hj10 : (shape F).j ≤ 10 := by
    by_contra hgt; push Not at hgt
    exact not_isKeptFactor_of_box4Ub_lt B_24K28 (toGen F) hF.ne_zero (b := 1) (j := 11) (t := 1)
      (by rw [hsh]; exact hb1) (by rw [hsh]; omega) (by rw [hsh]; exact ht1)
      (by simp only [h28_box, h28_sym, h28_need, h28_sh]; exact k24_28_j11_kill) hkept28
  have hb_le : (shape F).b ≤ maxPersistentB24B (shape F).j := by
    by_contra hgt; push Not at hgt
    have hchk := List.all_eq_true.mp k24_28_maxB_ok ((shape F).j - 3) (List.mem_range.mpr (by omega))
    simp only [show (shape F).j - 3 + 3 = (shape F).j by omega] at hchk
    exact not_isKeptFactor_of_box4Ub_lt B_24K28 (toGen F) hF.ne_zero
      (b := maxPersistentB24B (shape F).j + 1) (j := (shape F).j) (t := 1)
      (by rw [hsh]; omega) (by rw [hsh]) (by rw [hsh]; exact ht1)
      (by simp only [h28_box, h28_sym, h28_need, h28_sh]; exact hchk) hkept28
  refine ⟨?_, ?_⟩
  · unfold isPers24BShape2b; simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨ht1, by omega⟩, h3t⟩, hj10⟩, hb_le⟩
  · intro r hr P hPU
    have hr28 : r ∈ Finset.Icc (B_24K28.shift + 1) B_24K28.maxOrder :=
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hr).1; omega, h_same_max ▸ (Finset.mem_Icc.mp hr).2⟩
    have hd := hkept28 r hr28 P (h_same_U r ▸ hPU)
    exact (pow_dvd_pow (toGen F) (by omega : r - B_24K60.shift ≤ r - B_24K28.shift)).trans hd

private theorem irred_toGen_of_irred_row4 {F : Row 4} (hF : Irreducible F) (hb1 : 1 ≤ (shape F).b) :
    Irreducible (toGen F) := by
  have hFg0 : toGen F ≠ 0 := fun h => hF.ne_zero (toGen_injective (h.trans (map_zero _).symm))
  have hnu : ¬ IsUnit (toGen F) := by
    intro hu; obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
    have hv0 : v ≠ 0 := fun h => one_ne_zero (by rw [← hv, h, mul_zero])
    have hm := shape4_mul_eq (k := GenericField) hFg0 hv0
    rw [hv, shape4_toGen] at hm
    have h1b : (shape4 (1 : GenJets)).b = 0 := by simp [shape4]
    omega
  obtain ⟨g, hg_irr, hg_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hFg0
  obtain ⟨G, u, hG_irr, hu0, hGeq, _, _⟩ := clearDenom_irred_genToRow4 hg_irr
  have hCu : IsUnit (MvPolynomial.C u : GenJets) := (isUnit_iff_ne_zero.mpr hu0).map MvPolynomial.C
  have hass_gG : Associated g (toGen G) := ⟨hCu.unit, by rw [hGeq, mul_comm]; rfl⟩
  have hG_dvd_F_gen : toGen G ∣ toGen F := hass_gG.symm.dvd.trans hg_dvd
  -- Clear denominator of quotient in `GenericField` to get `C c * F = G * H` in UFD `Row 4`:
  obtain ⟨q, hq⟩ := hG_dvd_F_gen
  let denOf (e : K1_13_2_2.JetExp) : Polynomial Geom :=
    (Classical.choose (IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (q.coeff e))).2.1
  have hden0 (e : K1_13_2_2.JetExp) : denOf e ≠ 0 :=
    mem_nonZeroDivisors_iff_ne_zero.mp (Classical.choose (IsLocalization.mk'_surjective
      (nonZeroDivisors (Polynomial Geom)) (q.coeff e))).2.2
  let c : Polynomial Geom := ∏ e ∈ q.support, denOf e
  have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun e _ => hden0 e
  have hnum (e : K1_13_2_2.JetExp) (he : e ∈ q.support) :
      ∃ a : Polynomial Geom, algebraMap (Polynomial Geom) GenericField a =
        algebraMap (Polynomial Geom) GenericField c * q.coeff e := by
    let pr := Classical.choose (IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (q.coeff e))
    have hpr := Classical.choose_spec (IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (q.coeff e))
    have hd : algebraMap (Polynomial Geom) GenericField (denOf e) * q.coeff e =
        algebraMap (Polynomial Geom) GenericField pr.1 := by
      rw [← hpr]; exact IsLocalization.mk'_spec' GenericField pr.1 pr.2
    obtain ⟨w, hw⟩ := Finset.dvd_prod_of_mem denOf he
    refine ⟨w * pr.1, ?_⟩
    have hc_eq : c = denOf e * w := hw
    rw [map_mul, hc_eq, map_mul, mul_comm (algebraMap (Polynomial Geom) GenericField (denOf e)), mul_assoc, hd]
  choose a ha using hnum
  let H : Row 4 := ∑ e ∈ q.support, MvPolynomial.monomial e (if h : e ∈ q.support then a e h else 0)
  have hHq : MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * q = toGen H := by
    apply MvPolynomial.ext; intro e; rw [MvPolynomial.coeff_C_mul]
    change algebraMap (Polynomial Geom) GenericField c * q.coeff e =
      algebraMap (Polynomial Geom) GenericField (H.coeff e)
    by_cases he : e ∈ q.support
    · have hHe : H.coeff e = a e he := by
        dsimp only [H]; rw [MvPolynomial.coeff_sum, Finset.sum_eq_single e]
        · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl, dite_eq_left he]
        · intro b _ hbe; rw [MvPolynomial.coeff_monomial, ite_eq_right hbe]
        · intro h; exact (h he).elim
      rw [hHe, ha e he]
    · have hHe : H.coeff e = 0 := by
        dsimp only [H]; rw [MvPolynomial.coeff_sum]
        exact Finset.sum_eq_zero fun b hb => by rw [MvPolynomial.coeff_monomial, ite_eq_right (fun h : b = e => he (h ▸ hb))]
      rw [hHe, map_zero, MvPolynomial.notMem_support_iff.mp he, mul_zero]
  have hrow_eq : MvPolynomial.C c * F = G * H := by
    apply toGen_injective
    rw [map_mul, map_mul, ← hHq,
      show toGen (MvPolynomial.C c) = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) from MvPolynomial.map_C _ _,
      hq]
    ring
  have hGb1 : 1 ≤ (shape G).b := by
    have hG_irr_gen : Irreducible (toGen G) := hass_gG.irreducible hg_irr
    by_contra h0; push Not at h0
    have htd : (toGen G).totalDegree = 0 := by change (shape4 (toGen G)).b = 0; rw [shape4_toGen]; omega
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd
    have hcoeff0 : (toGen G).coeff 0 ≠ 0 := fun h => hG_irr_gen.ne_zero (by rw [hC, h, map_zero])
    exact hG_irr_gen.not_isUnit (by rw [hC]; exact (isUnit_iff_ne_zero.mpr hcoeff0).map MvPolynomial.C)
  have hG_ndvd_C : ¬ G ∣ MvPolynomial.C c := by
    rintro ⟨K_r, hKr⟩
    have hKr0 : K_r ≠ 0 := fun h => hc0 (MvPolynomial.C_injective (σ := Fin 4) (R := Polynomial Geom)
      (by rw [hKr, h, mul_zero, map_zero]))
    have hm := shape4_mul_eq (k := GenericField)
      (fun h => hG_irr.ne_zero (toGen_injective (h.trans (map_zero _).symm)))
      (fun h => hKr0 (toGen_injective (h.trans (map_zero _).symm)))
    rw [← map_mul, ← hKr, shape4_toGen] at hm
    have hCb : (shape (MvPolynomial.C c : Row 4)).b = 0 := by simp [shape]
    have hGb_eq : (shape4 (toGen G)).b = (shape G).b := by rw [shape4_toGen]
    rw [hCb, hGb_eq] at hm
    omega
  have hG_dvd_F : G ∣ F := (hG_irr.prime.dvd_mul.mp ⟨H, hrow_eq⟩).resolve_left hG_ndvd_C
  have hass_GF : Associated G F := hG_irr.associated_of_dvd hF hG_dvd_F
  exact (hass_gG.trans (hass_GF.map toGen)).irreducible hg_irr

private def dedupAssocAnc : List (Row 4) → List (Row 4)
  | [] => []
  | a :: tl =>
    let rest := dedupAssocAnc tl
    if ∃ b ∈ rest, Associated (toGen a) (toGen b) then rest else a :: rest

private theorem dedupAssocAnc_subset (l : List (Row 4)) : ∀ x ∈ dedupAssocAnc l, x ∈ l := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a tl ih =>
    intro x hx; unfold dedupAssocAnc at hx; dsimp only at hx
    split_ifs at hx
    · exact List.mem_cons_of_mem a (ih x hx)
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (ih x hx')

private theorem dedupAssocAnc_pairwise (l : List (Row 4)) :
    (dedupAssocAnc l).Pairwise (fun A B => ¬ Associated (toGen A) (toGen B)) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a tl ih =>
    unfold dedupAssocAnc; dsimp only
    split_ifs with h
    · exact ih
    · push Not at h; exact List.pairwise_cons.mpr ⟨h, ih⟩

private theorem dedupAssocAnc_covers (l : List (Row 4)) :
    ∀ x ∈ l, ∃ y ∈ dedupAssocAnc l, Associated (toGen x) (toGen y) := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a tl ih =>
    intro x hx; unfold dedupAssocAnc; dsimp only
    split_ifs with h
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact h
      · exact ih x hx'
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨x, List.mem_cons_self, Associated.refl _⟩
      · obtain ⟨y, hy, hass⟩ := ih x hx'
        exact ⟨y, List.mem_cons_of_mem a hy, hass⟩

private theorem extract_kept_factors {Γ : Finset K} {s : K → Polynomial K}
    (B : Bank4Data Γ s) (hpos : B.shift * B.symCount < B.layerNeed) :
    ∃ ls : List (Row 4),
      (∀ F ∈ ls, Irreducible F ∧ Irreducible (toGen F) ∧ 1 ≤ (shape F).b ∧ IsKeptFactor B (toGen F)) ∧
      ls.Pairwise (fun A B => ¬ Associated (toGen A) (toGen B)) ∧
      ∀ F_gen : GenJets, Irreducible F_gen → IsKeptFactor B F_gen →
        ∃ F ∈ ls, Associated F_gen (toGen F) := by
  classical
  have hex_r : ∃ r₀ ∈ Finset.Icc (B.shift + 1) B.maxOrder, 0 < B.d r₀ := by
    by_contra hno; push Not at hno
    have hsplit : Finset.Icc 1 B.maxOrder ⊆ Finset.Icc 1 B.shift ∪ Finset.Icc (B.shift + 1) B.maxOrder := by
      intro r hr; simp only [Finset.mem_Icc, Finset.mem_union] at hr ⊢; omega
    have hle1 : ∑ r ∈ Finset.Icc 1 B.maxOrder, B.d r ≤
        (∑ r ∈ Finset.Icc 1 B.shift, B.d r) + ∑ r ∈ Finset.Icc (B.shift + 1) B.maxOrder, B.d r := by
      have h1 : ∑ r ∈ Finset.Icc 1 B.maxOrder, B.d r ≤
          ∑ r ∈ Finset.Icc 1 B.shift ∪ Finset.Icc (B.shift + 1) B.maxOrder, B.d r :=
        Finset.sum_le_sum_of_subset hsplit
      have h2 := Finset.sum_union_inter (s₁ := Finset.Icc 1 B.shift)
        (s₂ := Finset.Icc (B.shift + 1) B.maxOrder) (f := B.d)
      omega
    have hhi0 : ∑ r ∈ Finset.Icc (B.shift + 1) B.maxOrder, B.d r = 0 :=
      Finset.sum_eq_zero fun r hr => Nat.eq_zero_of_le_zero (hno r hr)
    have hlo : ∑ r ∈ Finset.Icc 1 B.shift, B.d r ≤ B.shift * B.symCount := by
      calc _ ≤ ∑ _ ∈ Finset.Icc 1 B.shift, B.symCount := Finset.sum_le_sum fun r _ => B.hd_le r
        _ = B.shift * B.symCount := by rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; simp
    have hsum := B.hsum; omega
  obtain ⟨r₀, hr₀, hd₀⟩ := hex_r
  have hr₀_1 : r₀ ∈ Finset.Icc 1 B.maxOrder := by
    simp only [Finset.mem_Icc] at hr₀ ⊢; omega
  have hU_ne : B.U r₀ ≠ ⊥ := fun hb => by
    have := B.hfin r₀ hr₀_1; rw [hb, finrank_bot] at this; omega
  obtain ⟨P₀, hP₀U, hP₀_ne⟩ : ∃ P₀ ∈ B.U r₀, P₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hU_ne (eq_bot_iff.mpr fun x hx => hall x hx)
  let gs : List GenJets := (UniqueFactorizationMonoid.factors P₀).toList
  have hgs_irr : ∀ g ∈ gs, Irreducible g := fun g hg =>
    UniqueFactorizationMonoid.irreducible_of_factor g (Multiset.mem_toList.mp hg)
  have hgs_prod : Associated gs.prod P₀ := by
    rw [Multiset.prod_toList]; exact UniqueFactorizationMonoid.factors_prod hP₀_ne
  have hmk (g : GenJets) : ∃ F : Row 4, Irreducible g →
      Irreducible F ∧ Irreducible (toGen F) ∧ 1 ≤ (shape F).b ∧ Associated (toGen F) g := by
    by_cases hg : Irreducible g
    · obtain ⟨F, u, hF_irr, hu0, hFeq, _, _⟩ := clearDenom_irred_genToRow4 hg
      have hCu : IsUnit (MvPolynomial.C u : GenJets) := (isUnit_iff_ne_zero.mpr hu0).map MvPolynomial.C
      have hass : Associated g (toGen F) := ⟨hCu.unit, by rw [hFeq, mul_comm]; rfl⟩
      have hFg : Irreducible (toGen F) := hass.irreducible hg
      have hb1 : 1 ≤ (shape F).b := by
        by_contra h0; push Not at h0
        have htd : (toGen F).totalDegree = 0 := by change (shape4 (toGen F)).b = 0; rw [shape4_toGen]; omega
        have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd
        have hc0 : (toGen F).coeff 0 ≠ 0 := fun h => hFg.ne_zero (by rw [hC, h, map_zero])
        exact hFg.not_isUnit (by rw [hC]; exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
      exact ⟨F, fun _ => ⟨hF_irr, hFg, hb1, hass.symm⟩⟩
    · exact ⟨1, fun h => (hg h).elim⟩
  choose mkF hmkF using hmk
  let fs_raw : List (Row 4) := (gs.map mkF).filter fun F => decide (IsKeptFactor B (toGen F))
  let ls := dedupAssocAnc fs_raw
  refine ⟨ls, ?_, dedupAssocAnc_pairwise fs_raw, ?_⟩
  · intro F hF
    have hFraw := dedupAssocAnc_subset fs_raw F hF
    have hFf := List.mem_filter.mp hFraw
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hFf.1
    have hsp := hmkF g (hgs_irr g hg)
    exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, of_decide_eq_true hFf.2⟩
  · intro F_gen hF_irr hF_kept
    have hdvd : F_gen ∣ P₀ := (dvd_pow_self F_gen (by have := (Finset.mem_Icc.mp hr₀).1; omega)).trans
      (hF_kept r₀ hr₀ P₀ hP₀U)
    have hdvd_prod : F_gen ∣ gs.prod := hdvd.trans hgs_prod.symm.dvd
    have hex_g : ∃ g ∈ gs, Associated F_gen g := by
      have haux : ∀ l : List GenJets, (∀ g ∈ l, Irreducible g) → F_gen ∣ l.prod → ∃ g ∈ l, Associated F_gen g := by
        intro l; induction l with
        | nil => intro _ hd; exact absurd (isUnit_of_dvd_one hd) hF_irr.not_isUnit
        | cons a tl ih =>
          intro hi hd; rw [List.prod_cons] at hd
          rcases hF_irr.prime.dvd_mul.mp hd with ha | htl
          · exact ⟨a, List.mem_cons_self, hF_irr.associated_of_dvd (hi a List.mem_cons_self) ha⟩
          · obtain ⟨g, hg, hass⟩ := ih (fun x hx => hi x (List.mem_cons_of_mem _ hx)) htl
            exact ⟨g, List.mem_cons_of_mem _ hg, hass⟩
      exact haux gs hgs_irr hdvd_prod
    obtain ⟨g, hg, hass_g⟩ := hex_g
    have hmk_sp := hmkF g (hgs_irr g hg)
    have hass_mk : Associated F_gen (toGen (mkF g)) := hass_g.trans hmk_sp.2.2.2.symm
    have hkept_mk : IsKeptFactor B (toGen (mkF g)) := fun r hr P hP =>
      (pow_dvd_pow_of_dvd hass_mk.symm.dvd _).trans (hF_kept r hr P hP)
    have hmem_raw : mkF g ∈ fs_raw :=
      List.mem_filter.mpr ⟨List.mem_map_of_mem hg, decide_eq_true hkept_mk⟩
    obtain ⟨F, hF_ls, hass_F⟩ := dedupAssocAnc_covers fs_raw (mkF g) hmem_raw
    exact ⟨F, hF_ls, hass_mk.trans hass_F⟩

private def bankOfGenBasis {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (m : ℕ) (box : Shape) (hch : box.j ≤ box.b ∧ 3 * box.t ≤ box.j)
    (cols : Finset K1_13_2_2.JetExp)
    (hcols : ∀ e ∈ cols, e.sum (fun _ a => a) ≤ box.b ∧ e.sum (fun i a => i.val * a) ≤ box.j ∧ e 3 ≤ box.t)
    (maxOrd symCnt need sh : ℕ) (hsh : sh < maxOrd)
    (d : ℕ → ℕ) (rg : ∀ r, Fin (d r) → Row 4)
    (hsum : need ≤ ∑ r ∈ Finset.Icc 1 maxOrd, d r)
    (hd_le : ∀ r, d r ≤ symCnt)
    (hrest : ∀ r ∈ Finset.Icc 1 maxOrd,
      LinearIndependent GenericField (fun i => toGen (rg r i)) ∧
      (∀ i, GenBankRow77 w m box cols (m * Koala6978.Jet4.Descent.agreement6977 - 1 -
        (r - 1) * Koala6978.Jet4.Descent.pr714Width77) (rg r i)) ∧
      (∀ i, ∀ γ ∈ Γ, OrderAt (rg r i) (extend (s γ)) r)) :
    Bank4Data Γ s :=
  let U : ℕ → Submodule GenericField GenJets := fun r =>
    Submodule.span GenericField (Set.range fun i : Fin (d r) => toGen (rg r i))
  { box := box
    box_ch := hch.1
    cols := cols
    maxOrder := maxOrd
    symCount := symCnt
    layerNeed := need
    shift := sh
    hshift_lt := hsh
    d := d
    U := U
    hcols_box := hcols
    hsum := hsum
    hd_le := hd_le
    hfin := fun r hr => by rw [finrank_span_eq_card (hrest r hr).1, Fintype.card_fin]
    hsupp := fun r hr P hP => by
      refine Submodule.span_induction (p := fun g _ => g.support ⊆ cols)
        (fun g hg => ?_) (by simp)
        (fun _ _ _ _ hx hy => MvPolynomial.support_add.trans (Finset.union_subset hx hy))
        (fun _ _ _ hx => MvPolynomial.support_smul.trans hx) hP
      obtain ⟨i, rfl⟩ := hg
      intro e he
      exact ((hrest r hr).2.1 i).2.2.1 (MvPolynomial.support_map_subset _ _ he)
    hclear := fun r hr P hP hP0 => by
      rw [Submodule.mem_span_range_iff_exists_fun] at hP
      obtain ⟨a, rfl⟩ := hP
      have hex_f (i : Fin (d r)) : ∃ num : Polynomial Geom, ∃ den : nonZeroDivisors (Polynomial Geom),
          a i = IsLocalization.mk' GenericField num den := by
        obtain ⟨⟨num, den⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (a i)
        exact ⟨num, den, h.symm⟩
      choose num den hfrac using hex_f
      let c : Polynomial Geom := ∏ i : Fin (d r), (den i).1
      have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => mem_nonZeroDivisors_iff_ne_zero.mp (den i).2
      let b (i : Fin (d r)) : Polynomial Geom := num i * ∏ j ∈ Finset.univ.erase i, (den j).1
      have hcb (i : Fin (d r)) :
          algebraMap (Polynomial Geom) GenericField c * a i = algebraMap (Polynomial Geom) GenericField (b i) := by
        rw [hfrac i]
        have hc_eq : c = (den i).1 * ∏ j ∈ Finset.univ.erase i, (den j).1 :=
          (Finset.mul_prod_erase Finset.univ (fun j => (den j).1) (Finset.mem_univ i)).symm
        rw [hc_eq, map_mul, mul_comm (algebraMap _ _ (den i).1), mul_assoc,
          IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mul_cancel_left]
        simp [b, mul_comm]
      let Q : Row 4 := ∑ i : Fin (d r), MvPolynomial.C (b i) * rg r i
      have hQgen : toGen Q = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) *
          ∑ i : Fin (d r), a i • toGen (rg r i) := by
        unfold toGen Q; rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, MvPolynomial.map_C, MvPolynomial.smul_eq_C_mul, ← mul_assoc, ← MvPolynomial.C_mul, hcb i]
      have hcalg0 : algebraMap (Polynomial Geom) GenericField c ≠ 0 := fun hz =>
        hc0 (IsFractionRing.injective (Polynomial Geom) GenericField (hz.trans (map_zero _).symm))
      have hQ0 : Q ≠ 0 := fun hz => by
        rw [hz, map_zero] at hQgen
        exact (mul_eq_zero.mp hQgen.symm).elim (fun h => hcalg0 (MvPolynomial.C_eq_zero.mp h)) hP0
      have hQsupp : Q.support = (∑ i : Fin (d r), a i • toGen (rg r i)).support := by
        ext e; rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff]
        have hcm : (toGen Q).coeff e = algebraMap (Polynomial Geom) GenericField (Q.coeff e) :=
          MvPolynomial.coeff_map _ _ e
        have hcm2 : (toGen Q).coeff e = algebraMap (Polynomial Geom) GenericField c *
            (∑ i : Fin (d r), a i • toGen (rg r i)).coeff e := by rw [hQgen, MvPolynomial.coeff_C_mul]
        constructor
        · intro hq hp
          have : algebraMap (Polynomial Geom) GenericField (Q.coeff e) = 0 := by rw [← hcm, hcm2, hp, mul_zero]
          exact hq (IsFractionRing.injective (Polynomial Geom) GenericField (this.trans (map_zero _).symm))
        · intro hp hq
          have : algebraMap (Polynomial Geom) GenericField c *
              (∑ i : Fin (d r), a i • toGen (rg r i)).coeff e = 0 := by rw [← hcm2, hcm, hq, map_zero]
          exact (mul_eq_zero.mp this).elim hcalg0 hp
      exact ⟨Q, hQ0, hQsupp, ⟨c, hc0, hQgen⟩, fun γ hγ =>
        orderAt_finset_sum_row Finset.univ _ fun i _ => orderAt_C_mul_row (b i) ((hrest r hr).2.2 i γ hγ)⟩ }

private theorem seq_peel_simple {Γ_in : Finset K} {s : K → Polynomial K}
    (fs : List (Row 4)) (P : K → Prop) (cost : Row 4 → ℕ)
    (hstep : ∀ F ∈ fs, ∀ Γ_cur : Finset K, Γ_cur ⊆ Γ_in →
      (∀ γ ∈ Γ_cur, atJet F (extend (s γ)) = 0) →
      ∃ Γ_k : Finset K, Γ_k ⊆ Γ_cur ∧ (Γ_cur \ Γ_k).card ≤ cost F ∧ ∀ γ ∈ Γ_k, P γ) :
    ∃ (Γ_rem Γ_bad Γ_keep : Finset K),
      Γ_rem ⊆ Γ_in ∧ Γ_bad ⊆ Γ_in ∧ Γ_keep ⊆ Γ_in ∧
      Γ_in ⊆ Γ_rem ∪ Γ_bad ∪ Γ_keep ∧
      (∀ γ ∈ Γ_rem, ∀ F ∈ fs, atJet F (extend (s γ)) ≠ 0) ∧
      Γ_bad.card ≤ (fs.map cost).sum ∧
      ∀ γ ∈ Γ_keep, P γ := by
  classical
  induction fs generalizing Γ_in with
  | nil =>
    exact ⟨Γ_in, ∅, ∅, Subset.refl _, Finset.empty_subset _, Finset.empty_subset _,
      by simp, fun _ _ _ h => absurd h List.not_mem_nil, Nat.zero_le _, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | cons F tl ih =>
    let Γ_F := Γ_in.filter fun γ => atJet F (extend (s γ)) = 0
    let Γ_next := Γ_in \ Γ_F
    obtain ⟨Γ_k1, hk1_sub, hbad1, hP1⟩ := hstep F List.mem_cons_self Γ_F
      (Finset.filter_subset _ _) (fun γ hγ => (Finset.mem_filter.mp hγ).2)
    obtain ⟨Γ_rem, Γ_bad2, Γ_k2, hrem_sub, hbad2_sub, hk2_sub, hcov2, hrem_ne, hbad2, hP2⟩ :=
      ih (Γ_in := Γ_next) (fun G hG Γ_cur hcur hon =>
        hstep G (List.mem_cons_of_mem F hG) Γ_cur (hcur.trans Finset.sdiff_subset) hon)
    refine ⟨Γ_rem, (Γ_F \ Γ_k1) ∪ Γ_bad2, Γ_k1 ∪ Γ_k2,
      hrem_sub.trans Finset.sdiff_subset,
      Finset.union_subset (Finset.sdiff_subset.trans (Finset.filter_subset _ _)) (hbad2_sub.trans Finset.sdiff_subset),
      Finset.union_subset (hk1_sub.trans (Finset.filter_subset _ _)) (hk2_sub.trans Finset.sdiff_subset),
      ?_, ?_, ?_, ?_⟩
    · intro γ hγ
      by_cases hF0 : atJet F (extend (s γ)) = 0
      · have hγF : γ ∈ Γ_F := Finset.mem_filter.mpr ⟨hγ, hF0⟩
        by_cases hk : γ ∈ Γ_k1
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ hk)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hγF, hk⟩)))
      · have hγn : γ ∈ Γ_next := Finset.mem_sdiff.mpr ⟨hγ, fun h => hF0 (Finset.mem_filter.mp h).2⟩
        rcases Finset.mem_union.mp (hcov2 hγn) with hrb | hk2
        · rcases Finset.mem_union.mp hrb with hr | hb2
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hr)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ hb2))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ hk2)
    · intro γ hγ G hG
      rcases List.mem_cons.mp hG with rfl | hG'
      · intro h0; exact (Finset.mem_sdiff.mp (hrem_sub hγ)).2 (Finset.mem_filter.mpr ⟨Finset.sdiff_subset (hrem_sub hγ), h0⟩)
      · exact hrem_ne γ hγ G hG'
    · rw [List.map_cons, List.sum_cons]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add hbad1 hbad2)
    · intro γ hγ; rcases Finset.mem_union.mp hγ with h1 | h2
      · exact hP1 γ h1
      · exact hP2 γ h2

private theorem globalDim2Cont_union_subset {Γ : Finset K} {s : K → Polynomial K}
    (A B : Finset (Row 4 × Row 4)) :
    GlobalDim2Cont Γ s (A ∪ B) ⊆ GlobalDim2Cont Γ s A ∪ GlobalDim2Cont Γ s B := by
  intro γ hγ
  obtain ⟨hγΓ, C, h1, h2, h3, h4, ⟨pq, hpq, hmin⟩, hH, hmark⟩ := Finset.mem_filter.mp hγ
  rcases Finset.mem_union.mp hpq with hA | hB
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγΓ, C, h1, h2, h3, h4, ⟨pq, hA, hmin⟩, hH, hmark⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγΓ, C, h1, h2, h3, h4, ⟨pq, hB, hmin⟩, hH, hmark⟩)

private theorem globalDim2Cont_mono {Γ : Finset K} {s : K → Polynomial K}
    {A B : Finset (Row 4 × Row 4)} (hAB : A ⊆ B) :
    GlobalDim2Cont Γ s A ⊆ GlobalDim2Cont Γ s B := by
  intro γ hγ
  obtain ⟨hγΓ, C, h1, h2, h3, h4, ⟨pq, hpq, hmin⟩, hH, hmark⟩ := Finset.mem_filter.mp hγ
  exact Finset.mem_filter.mpr ⟨hγΓ, C, h1, h2, h3, h4, ⟨pq, hAB hpq, hmin⟩, hH, hmark⟩

/-! ### Section 2: `BadPairs` + `BadPairs_24` Construction (`≤ 4.000 T`) -/

private theorem build_BadPairs_24 {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w Γ s)
    (Q_230 : Row 4) (hQ0 : Q_230 ≠ 0) (hQbox : InBox (shape Q_230) ⟨308, 129, 43⟩)
    (hQxdeg : ∀ m ∈ Q_230.support, (Q_230.coeff m).natDegree ≤ 41393099)
    (B_8K60 B_8K30 B_PR0 B_24K22_76 B_24K28 B_24K60 : Bank4Data Γ s)
    (h8K60_b : B_8K60.box.b = 10667) (h8K60_sh : B_8K60.shift = 60)
    (h8K30_b : B_8K30.box.b = 10667) (h8K30_sh : B_8K30.shift = 30)
    (h8K_same_U : ∀ r, B_8K30.U r = B_8K60.U r) (h8K_same_max : B_8K30.maxOrder = B_8K60.maxOrder)
    (h8K_same_box : B_8K30.box = B_8K60.box) (h8K_same_d : ∀ r, B_8K30.d r = B_8K60.d r)
    (rg8 : ∀ r ∈ Finset.Icc 1 B_8K60.maxOrder, Fin (B_8K60.d r) → Row 4)
    (hspan8 : ∀ r (hr : r ∈ Finset.Icc 1 B_8K60.maxOrder),
      Submodule.span GenericField (Set.range (fun i => toGen (rg8 r hr i))) = B_8K60.U r)
    (hrg8_props : ∀ r (hr : r ∈ Finset.Icc 1 B_8K60.maxOrder) (i : Fin (B_8K60.d r)),
      rg8 r hr i ≠ 0 ∧ InBox (shape (rg8 r hr i)) B_8K60.box ∧ K1_13.TrueWeightLE (rg8 r hr i) 2000000000 ∧
      ∀ γ ∈ Γ, OrderAt (rg8 r hr i) (extend (s γ)) r)
    (hPR0_b : B_PR0.box.b = 4024) (hPR0_sh : B_PR0.shift = 0)
    (rgPR : ∀ r ∈ Finset.Icc 1 B_PR0.maxOrder, Fin (B_PR0.d r) → Row 4)
    (hspanPR : ∀ r (hr : r ∈ Finset.Icc 1 B_PR0.maxOrder),
      Submodule.span GenericField (Set.range (fun i => toGen (rgPR r hr i))) = B_PR0.U r)
    (hrgPR_props : ∀ r (hr : r ∈ Finset.Icc 1 B_PR0.maxOrder) (i : Fin (B_PR0.d r)),
      rgPR r hr i ≠ 0 ∧ InBox (shape (rgPR r hr i)) B_PR0.box ∧ K1_13.TrueWeightLE (rgPR r hr i) 2000000000 ∧
      ∀ γ ∈ Γ, OrderAt (rgPR r hr i) (extend (s γ)) r)
    (h22_sh : B_24K22_76.shift = 22)
    (h28_box : B_24K28.box = ⟨32160, 13920, 4320⟩) (h28_sym : B_24K28.symCount = symCount24000)
    (h28_need : B_24K28.layerNeed = layerNeed24000_6976) (h28_sh : B_24K28.shift = 28)
    (h60_sh : B_24K60.shift = 60)
    (h22_same_U : ∀ r, B_24K22_76.U r = B_24K28.U r) (h22_same_max : B_24K22_76.maxOrder = B_24K28.maxOrder)
    (h60_same_U : ∀ r, B_24K60.U r = B_24K28.U r) (h60_same_max : B_24K60.maxOrder = B_24K28.maxOrder)
    (rg24 : ∀ r ∈ Finset.Icc 1 B_24K28.maxOrder, Fin (B_24K28.d r) → Row 4)
    (hspan24 : ∀ r (hr : r ∈ Finset.Icc 1 B_24K28.maxOrder),
      Submodule.span GenericField (Set.range (fun i => toGen (rg24 r hr i))) = B_24K28.U r)
    (hrg24_props : ∀ r (hr : r ∈ Finset.Icc 1 B_24K28.maxOrder) (i : Fin (B_24K28.d r)),
      rg24 r hr i ≠ 0 ∧ InBox (shape (rg24 r hr i)) B_24K28.box ∧ K1_13.TrueWeightLE (rg24 r hr i) 5000000000 ∧
      ∀ γ ∈ Γ, OrderAt (rg24 r hr i) (extend (s γ)) r)
    (PR0_rem : List (Row 4))
    (hPR_spec : ∀ F ∈ PR0_rem, Irreducible F ∧ Irreducible (toGen F) ∧ 1 ≤ (shape F).t ∧
      (shape F).b ≤ 75 ∧ (shape F).j ≤ 10 ∧ K1_13.TrueWeightLE F 2000000000)
    (hPR_sum_b : (PR0_rem.map fun F => (shape F).b).sum ≤ 75) :
    ∃ (BadPairs BadPairs_24 : Finset (Row 4 × Row 4)) (facs : Finset (Row 4)),
      BadPairs ⊆ BadPairs_24 ∧
      (∀ F ∈ facs, Irreducible F ∧ 1 ≤ (shape F).b ∧ F ∣ Q_230) ∧
      (∀ F ∈ PR0_rem, (F, separant F) ∈ BadPairs) ∧
      (∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
        Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
        t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
        K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000) ∧
      (∀ pq ∈ BadPairs_24, ∃ b_a j_a t_a : ℕ,
        Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
        t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
        K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 5000000000) ∧
      (GlobalDim2Cont Γ s BadPairs_24).card ≤ 4010000000000 ∧
      (∀ F : Row 4, Irreducible F → Irreducible (toGen F) → 1 ≤ (shape F).b → F ∣ Q_230 →
        ∃ F₀ ∈ facs, Associated (toGen F) (toGen F₀)) ∧
      (∀ F ∈ facs, 1 ≤ (shape F).t → (F, separant F) ∈ BadPairs ∧ K1_13.TrueWeightLE (separant F) 2000000000) ∧
      (∀ F ∈ facs, 1 ≤ (shape F).t → ¬ IsKeptFactor B_PR0 (toGen F) →
        (F, separant F) ∈ BadPairs ∧
        ∃ Q₁ : Row 4, ¬ F ∣ Q₁ ∧ InBox (shape Q₁) B_PR0.box ∧ (F, Q₁) ∈ BadPairs ∧
          ∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) 1) ∧
      (∀ ZP : Ideal GeoJets, ZP.IsPrime → ZP.height = 2 → toGeneric Q_230 ∈ ZP →
        ∀ g : Row 4, toGeneric g ∈ ZP → toGeneric (separant g) ∉ ZP → Invariant g ZP →
          (IsKeptSurface B_8K60 ZP → (∀ F ∈ facs, 1 ≤ (shape F).t → IsKeptFactor B_8K60 (toGen F) → toGeneric F ∉ ZP) →
            ∃ pq ∈ BadPairs, intersectionIdeal pq.1 pq.2 ≤ ZP) ∧
          (IsKeptSurface B_8K30 ZP → (∀ F ∈ facs, 1 ≤ (shape F).t → IsKeptFactor B_8K30 (toGen F) → toGeneric F ∉ ZP) →
            ∃ pq ∈ BadPairs, intersectionIdeal pq.1 pq.2 ≤ ZP) ∧
          (IsKeptSurface B_8K30 ZP → IsKeptSurface B_PR0 ZP →
            (∀ F ∈ facs, 1 ≤ (shape F).t → IsKeptFactor B_8K30 (toGen F) → IsKeptFactor B_PR0 (toGen F) → toGeneric F ∉ ZP) →
            ∃ pq ∈ BadPairs, intersectionIdeal pq.1 pq.2 ≤ ZP) ∧
          (IsKeptSurface B_24K22_76 ZP →
            (∀ F ∈ facs, 1 ≤ (shape F).t → isPers24BShape2b (shape F).b (shape F).j (shape F).t = true →
              IsKeptFactor B_24K60 (toGen F) → toGeneric F ∉ ZP) →
            ∃ pq ∈ BadPairs_24, intersectionIdeal pq.1 pq.2 ≤ ZP ∧
              (K1_13.TrueWeightLE pq.2 2000000000 ∨ toGen pq.2 ∈ (ZP.comap genToGeo) ^ 3))) := by
  classical
  have hK1p_big : 10000 < K1.p := by decide
  obtain ⟨BP0, facs, hfacs_sp, hQ_mem_fac, hBP0_ok, hBP0_card, _, hBP0_PR, hBP0_univ⟩ :=
    badPairs_of_Q230 hm Q_230 hQ0 hQbox hQxdeg B_8K60 B_8K30 B_PR0
      h8K60_b h8K60_sh h8K30_b h8K30_sh h8K_same_U h8K_same_max
      rg8 hspan8 hrg8_props h8K_same_box h8K_same_d hPR0_b hPR0_sh rgPR hspanPR hrgPR_props
  -- Helper: `x`-deg & `TrueWeightLE ≤ 2B` for every `F ∈ facs` (`F ∣ Q_230`)
  have hQ_tw : K1_13.TrueWeightLE Q_230 2000000000 := by
    intro m hm_s
    have h1 := hQxdeg m hm_s
    have htot : m.sum (fun _ c => c) ≤ 308 := (MvPolynomial.le_totalDegree hm_s).trans hQbox.1
    have h2 : m.sum (fun i c => (133671 - i.val) * c) ≤ 133671 * 308 := by
      calc m.sum (fun i c => (133671 - i.val) * c)
          ≤ m.sum (fun _ c => 133671 * c) := Finsupp.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        _ = 133671 * m.sum (fun _ c => c) := by
            rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Finsupp.sum_fintype _ _ (fun _ => rfl), Finset.mul_sum]
        _ ≤ 133671 * 308 := Nat.mul_le_mul_left _ htot
    omega
  have hfac_box : ∀ F ∈ facs, InBox (shape F) ⟨308, 129, 43⟩ := fun F hF => by
    obtain ⟨R, hR⟩ := (hfacs_sp F hF).2.2
    have hF0 := (hfacs_sp F hF).1.ne_zero
    have hR0 : R ≠ 0 := fun h => hQ0 (by rw [hR, h, mul_zero])
    have hm := shape4_mul_eq (k := GenericField)
      (fun h => hF0 (toGen_injective (h.trans (map_zero _).symm)))
      (fun h => hR0 (toGen_injective (h.trans (map_zero _).symm)))
    rw [← map_mul, ← hR, shape4_toGen, shape4_toGen, shape4_toGen] at hm
    have hQ1 : (shape Q_230).b ≤ 308 := hQbox.1
    have hQ2 : (shape Q_230).j ≤ 129 := hQbox.2.1
    have hQ3 : (shape Q_230).t ≤ 43 := hQbox.2.2
    exact ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
  have hfac_tw : ∀ F ∈ facs, K1_13.TrueWeightLE F 2000000000 := fun F hF =>
    trueWeight_of_dvd_row4 hQ0 (hfacs_sp F hF).2.2 hQ_tw
  have hfac_xdeg : ∀ F ∈ facs, ∀ m ∈ F.support, (F.coeff m).natDegree ≤ 41393099 := fun F hF m hm_s => by
    have h1 := Koala6978.Jet4.Subcase2bAncLead.natDegree_pow_dvd_row4 (k := 1) (by omega) hQ0
      (by simpa using (hfacs_sp F hF).2.2) hQxdeg m hm_s
    simpa using h1
  -- Deduplicate `facs` up to `Associated (toGen ·)` for degree sum `≤ 308`!
  let facs_nd : List (Row 4) := dedupAssocAnc facs.toList
  have hfacs_nd_sub : ∀ F ∈ facs_nd, F ∈ facs := fun F hF => Finset.mem_toList.mp (dedupAssocAnc_subset _ F hF)
  have hfacs_nd_pw : facs_nd.Pairwise (fun A B => ¬ Associated (toGen A) (toGen B)) := dedupAssocAnc_pairwise _
  have hfacs_nd_sum_b : (facs_nd.map fun F => (shape F).b).sum ≤ 308 := by
    have hprod_dvd : (facs_nd.map toGen).prod ∣ toGen Q_230 := by
      have haux : ∀ l : List (Row 4), (∀ F ∈ l, F ∈ facs) →
          l.Pairwise (fun A B => ¬ Associated (toGen A) (toGen B)) → (l.map toGen).prod ∣ toGen Q_230 := by
        intro l; induction l with
        | nil => intro _ _; simp
        | cons a tl ih =>
          intro hmem hpw; rw [List.pairwise_cons] at hpw; rw [List.map_cons, List.prod_cons]
          have ha_irr : Irreducible (toGen a) :=
            irred_toGen_of_irred_row4 (hfacs_sp a (hmem a List.mem_cons_self)).1 (hfacs_sp a (hmem a List.mem_cons_self)).2.1
          have hda : toGen a ∣ toGen Q_230 := map_dvd toGen (hfacs_sp a (hmem a List.mem_cons_self)).2.2
          have hdtl : (tl.map toGen).prod ∣ toGen Q_230 :=
            ih (fun x hx => hmem x (List.mem_cons_of_mem _ hx)) hpw.2
          have hrel : IsRelPrime (toGen a) (tl.map toGen).prod := by
            have hrel_l : ∀ ls : List (Row 4), (∀ x ∈ ls, IsRelPrime (toGen a) (toGen x)) →
                IsRelPrime (toGen a) (ls.map toGen).prod := by
              intro ls; induction ls with
              | nil => intro _; exact isRelPrime_one_right
              | cons x xs ihx =>
                intro hr; rw [List.map_cons, List.prod_cons]
                exact (hr x List.mem_cons_self).mul_right (ihx fun y hy => hr y (List.mem_cons_of_mem _ hy))
            exact hrel_l tl fun x hx => ha_irr.isRelPrime_iff_not_dvd.mpr fun hd =>
              hpw.1 x hx (ha_irr.associated_of_dvd
                (irred_toGen_of_irred_row4 (hfacs_sp x (hmem x (List.mem_cons_of_mem _ hx))).1
                  (hfacs_sp x (hmem x (List.mem_cons_of_mem _ hx))).2.1) hd)
          exact hrel.mul_dvd hda hdtl
      exact haux facs_nd hfacs_nd_sub hfacs_nd_pw
    have hprod_b : (facs_nd.map toGen).prod ≠ 0 ∧ (shape4 (facs_nd.map toGen).prod).b =
        (facs_nd.map fun F => (shape F).b).sum := by
      have haux : ∀ l : List (Row 4), (∀ F ∈ l, F ∈ facs) →
          (l.map toGen).prod ≠ 0 ∧ (shape4 (l.map toGen).prod).b = (l.map fun F => (shape F).b).sum := by
        intro l; induction l with
        | nil => intro _; simp [shape4]
        | cons a tl ih =>
          intro hm'; obtain ⟨htl0, htlb⟩ := ih (fun x hx => hm' x (List.mem_cons_of_mem _ hx))
          have ha0 : toGen a ≠ 0 := fun h => (hfacs_sp a (hm' a List.mem_cons_self)).1.ne_zero
            (toGen_injective (h.trans (map_zero _).symm))
          rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons]
          have hmul := shape4_mul_eq (k := GenericField) ha0 htl0
          rw [shape4_toGen] at hmul; exact ⟨mul_ne_zero ha0 htl0, by omega⟩
      exact haux facs_nd hfacs_nd_sub
    obtain ⟨R, hR⟩ := hprod_dvd
    have hR0 : R ≠ 0 := fun h => hQ0 (toGen_injective (by rw [hR, h, mul_zero, map_zero]))
    have hmul := shape4_mul_eq (k := GenericField) hprod_b.1 hR0
    rw [← hR, shape4_toGen] at hmul
    have hQb : (shape Q_230).b ≤ 308 := hQbox.1; omega
  -- 1. `BP_PR0_sep`: `(F, separant F)` for `F ∈ PR0_rem` (`≤ 0.002 T`)
  let BP_PR0_sep : Finset (Row 4 × Row 4) := PR0_rem.toFinset.image fun F => (F, separant F)
  -- Helper: `¬ F ∣ separant F` for irreducible `F` with `1 ≤ t < K1.p`
  have hndvd_sep : ∀ {F : Row 4}, Irreducible F → 1 ≤ (shape F).t → (shape F).t < K1.p → ¬ F ∣ separant F :=
    fun {F} hF ht1 htp hdiv => by
      obtain ⟨q, hq⟩ := hdiv
      have hsep0 : separant F ≠ 0 := by
        have ht_ne : (shape F).t ≠ 0 := by omega
        have he := MvPolynomial.degreeOf_eq_sup (3 : Fin 4) F
        have hne_s : F.support.Nonempty := MvPolynomial.support_nonempty.mpr hF.ne_zero
        obtain ⟨m, hm_s, hm_eq⟩ := Finset.exists_mem_eq_sup F.support hne_s (fun u : Fin 4 →₀ ℕ => u 3)
        have hm3 : m 3 = (shape F).t := by change m 3 = F.degreeOf 3; rw [he]; exact hm_eq.symm
        intro hz
        have hcf := congrArg (fun P : Row 4 => P.coeff (m - Finsupp.single (3 : Fin 4) 1)) hz
        rw [AddMonoidAlgebra.coeff_zero] at hcf
        change (MvPolynomial.pderiv (3 : Fin 4) F).coeff (m - Finsupp.single (3 : Fin 4) 1) = 0 at hcf
        rw [MvPolynomial.coeff_pderiv] at hcf
        have hadd : m - Finsupp.single (3 : Fin 4) 1 + Finsupp.single (3 : Fin 4) 1 = m := by
          ext i; by_cases hi : i = 3
          · subst hi; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same, hm3]; omega
          · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, ite_eq_right (Ne.symm hi)]
            omega
        rw [hadd] at hcf
        have hm3_nat : (m - Finsupp.single (3 : Fin 4) 1 : Fin 4 →₀ ℕ) 3 + 1 = (shape F).t := by
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, hm3]; omega
        have hcast : (((m - Finsupp.single (3 : Fin 4) 1 : Fin 4 →₀ ℕ) 3 : ℕ) : Polynomial Geom) + 1 =
            ((shape F).t : Polynomial Geom) := by rw [← hm3_nat, Nat.cast_add, Nat.cast_one]
        rw [hcast] at hcf
        have hnat_ne : ((shape F).t : Polynomial Geom) ≠ 0 := by
          have _ : CharP Geom K1.p := charP_of_injective_ringHom K1_13.embed.injective K1.p
          have _ : CharP (Polynomial Geom) K1.p := charP_of_injective_ringHom (Polynomial.C_injective (R := Geom)) K1.p
          intro h0; exact absurd (Nat.le_of_dvd (by omega) ((CharP.cast_eq_zero_iff (Polynomial Geom) K1.p _).mp h0)) (by omega)
        exact (mul_eq_zero.mp hcf).elim (MvPolynomial.mem_support_iff.mp hm_s) hnat_ne
      have hq0 : q ≠ 0 := fun h => hsep0 (by rw [hq, h, mul_zero])
      have hm := shape4_mul_eq (k := GenericField)
        (fun h => hF.ne_zero (toGen_injective (h.trans (map_zero _).symm)))
        (fun h => hq0 (toGen_injective (h.trans (map_zero _).symm)))
      rw [← map_mul, ← hq, shape4_toGen, shape4_toGen] at hm
      have hsep_t : (shape (separant F)).t ≤ (shape F).t - 1 := by
        change (MvPolynomial.pderiv (3 : Fin 4) F).degreeOf 3 ≤ F.degreeOf 3 - 1
        rw [MvPolynomial.degreeOf_le_iff]; intro m hm_s
        have hm' : m + Finsupp.single (3 : Fin 4) 1 ∈ F.support := by
          rw [MvPolynomial.mem_support_iff] at hm_s ⊢
          rw [MvPolynomial.coeff_pderiv] at hm_s
          intro hc; exact hm_s (by rw [hc, zero_mul])
        have hle := MvPolynomial.le_degreeOf_of_mem_support 3 hm'
        simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
      omega
  have hsep_b_le : ∀ F : Row 4, (shape (separant F)).b ≤ (shape F).b := fun F => by
    change (MvPolynomial.pderiv (3 : Fin 4) F).totalDegree ≤ F.totalDegree
    rw [MvPolynomial.totalDegree]; refine Finset.sup_le fun m hm_s => ?_
    have hm' : m + Finsupp.single (3 : Fin 4) 1 ∈ F.support := by
      rw [MvPolynomial.mem_support_iff] at hm_s ⊢
      rw [MvPolynomial.coeff_pderiv] at hm_s; intro hc; exact hm_s (by rw [hc, zero_mul])
    have hle := MvPolynomial.le_totalDegree hm'
    have hsub : m.sum (fun _ c => c) ≤ (m + Finsupp.single (3 : Fin 4) 1).sum (fun _ c => c) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
      exact Finset.sum_le_sum fun i _ => Nat.le_add_right _ _
    exact hsub.trans hle
  have hBP_PR0_ok : ∀ pq ∈ BP_PR0_sep, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000 := by
    intro pq hpq; obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hpq
    have hsp := hPR_spec F (List.mem_toFinset.mp hF)
    have h3t : 3 * (shape F).t ≤ (shape F).j := by
      have := shape4_three_t_le_j (toGen F); rwa [shape4_toGen] at this
    have hF_t1 : 1 ≤ (shape F).t := hsp.2.2.1
    have hF_j10 : (shape F).j ≤ 10 := hsp.2.2.2.2.1
    refine ⟨(shape F).b, max (shape F).j 4, (shape F).t, hsp.1, ⟨le_rfl, le_max_left _ _, le_rfl⟩,
      hF_t1, by omega, by omega, by omega, hndvd_sep hsp.1 hF_t1 (by dsimp only; omega),
      hsp.2.2.2.2.2, trueWeight_separant_of_le hsp.2.2.2.2.2⟩
  have hBP_PR0_card : (GlobalDim2Cont Γ s BP_PR0_sep).card ≤ 2000000000 := by
    have hg := globalDim2Cont_card_le hm BP_PR0_sep fun pq hpq => by
      obtain ⟨_, _, _, h1, _, h2, _, _, _, h3, _, _⟩ := hBP_PR0_ok pq hpq; exact ⟨h1, by omega, h3⟩
    have hsum : ∑ pq ∈ BP_PR0_sep, (shape pq.1).b * (shape pq.2).b ≤ 75 * 75 := by
      have h1 : ∑ pq ∈ BP_PR0_sep, (shape pq.1).b * (shape pq.2).b ≤
          ∑ F ∈ PR0_rem.toFinset, (shape F).b * (shape (separant F)).b :=
        sum_image_le_nat PR0_rem.toFinset (fun F => (F, separant F)) (fun pq => (shape pq.1).b * (shape pq.2).b)
      have h2 : ∑ F ∈ PR0_rem.toFinset, (shape F).b * (shape (separant F)).b ≤
          (∑ F ∈ PR0_rem.toFinset, (shape F).b) * 75 := by
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun F hF => Nat.mul_le_mul_left _ <|
          (hsep_b_le F).trans (hPR_spec F (List.mem_toFinset.mp hF)).2.2.2.1
      have h3 : ∑ F ∈ PR0_rem.toFinset, (shape F).b ≤ (PR0_rem.map fun F => (shape F).b).sum :=
        sum_toFinset_le_list_map_sum PR0_rem (fun F => (shape F).b)
      exact h1.trans (h2.trans (Nat.mul_le_mul_right _ (h3.trans hPR_sum_b)))
    exact hg.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsum)).trans (by norm_num))
  let BP_facs_sep_nd : Finset (Row 4 × Row 4) :=
    (facs_nd.toFinset.filter fun F => 1 ≤ (shape F).t).image fun F => (F, separant F)
  have hBP_fsep_ok : ∀ pq ∈ BP_facs_sep_nd, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000 := by
    intro pq hpq; obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hpq
    obtain ⟨hFl, ht1⟩ := Finset.mem_filter.mp hF
    have hFm := hfacs_nd_sub F (List.mem_toFinset.mp hFl)
    have hFb := hfac_box F hFm
    have hFb1 : (shape F).b ≤ 308 := hFb.1
    have hFj1 : (shape F).j ≤ 129 := hFb.2.1
    have hFt1 : (shape F).t ≤ 43 := hFb.2.2
    refine ⟨(shape F).b, max (shape F).j 4, (shape F).t, (hfacs_sp F hFm).1, ⟨le_rfl, le_max_left _ _, le_rfl⟩,
      ht1, by omega, by omega, by omega, hndvd_sep (hfacs_sp F hFm).1 ht1 (by dsimp only; omega),
      hfac_tw F hFm, trueWeight_separant_of_le (hfac_tw F hFm)⟩
  have hBP_fsep_card : (GlobalDim2Cont Γ s BP_facs_sep_nd).card ≤ 26000000000 := by
    have hg := globalDim2Cont_card_le hm BP_facs_sep_nd fun pq hpq => by
      obtain ⟨_, _, _, h1, _, h2, _, _, _, h3, _, _⟩ := hBP_fsep_ok pq hpq; exact ⟨h1, by omega, h3⟩
    have hsum : ∑ pq ∈ BP_facs_sep_nd, (shape pq.1).b * (shape pq.2).b ≤ 308 * 308 := by
      have h1 := sum_image_le_nat (facs_nd.toFinset.filter fun F => 1 ≤ (shape F).t)
        (fun F => (F, separant F)) (fun pq => (shape pq.1).b * (shape pq.2).b)
      have h2 : ∑ F ∈ facs_nd.toFinset.filter (fun F => 1 ≤ (shape F).t), (shape F).b * (shape (separant F)).b ≤
          (∑ F ∈ facs_nd.toFinset, (shape F).b) * 308 := by
        rw [Finset.sum_mul]
        refine (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans (Finset.sum_le_sum fun F hF => ?_)
        exact Nat.mul_le_mul_left _ ((hsep_b_le F).trans (hfac_box F (hfacs_nd_sub F (List.mem_toFinset.mp hF))).1)
      have h3 : ∑ F ∈ facs_nd.toFinset, (shape F).b ≤ (facs_nd.map fun F => (shape F).b).sum :=
        sum_toFinset_le_list_map_sum facs_nd (fun F => (shape F).b)
      exact h1.trans (h2.trans (Nat.mul_le_mul_right _ (h3.trans hfacs_nd_sum_b)))
    exact hg.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsum)).trans (by norm_num))
  -- 2. `BP_t0_lift`: lift chain for `t = 0` factors in `facs_nd` (`≤ 0.030 T`)
  have hex_lift (F : Row 4) : ∃ S : Finset (Row 4),
      (F ∈ facs_nd ∧ (shape F).t = 0) →
        (∀ H ∈ S, Irreducible H ∧ 1 ≤ (shape H).t ∧ (shape H).b ≤ (shape F).b ∧
          (shape H).j ≤ 3 * (shape H).b ∧ K1_13.TrueWeightLE H 2000000000) ∧
        (∑ H ∈ S, (shape H).b) ≤ (shape F).b ∧
        ∀ ZP : Ideal GeoJets, ZP.IsPrime → toGeneric F ∈ ZP →
          ∀ g : Row 4, toGeneric g ∈ ZP → toGeneric (separant g) ∉ ZP → Invariant g ZP →
            ∃ H ∈ S, toGeneric H ∈ ZP := by
    by_cases hcond : F ∈ facs_nd ∧ (shape F).t = 0
    · have hFm := hfacs_nd_sub F hcond.1
      obtain ⟨S, hS1, hS2, hS3⟩ := exists_liftChain_t1 308 F (hfacs_sp F hFm).1 (hfacs_sp F hFm).2.1
        (hfac_box F hFm).1 le_rfl (hfac_xdeg F hFm)
      exact ⟨S, fun _ => ⟨hS1, hS2, hS3⟩⟩
    · exact ⟨∅, fun h => (hcond h).elim⟩
  choose liftOf hliftOf using hex_lift
  let BP_t0_lift : Finset (Row 4 × Row 4) :=
    (facs_nd.toFinset.filter fun F => (shape F).t = 0).biUnion fun F => (liftOf F).image fun H => (H, F)
  have hBP_t0_ok : ∀ pq ∈ BP_t0_lift, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000 := by
    intro pq hpq
    obtain ⟨F, hF, hpair⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hFl, ht0⟩ := Finset.mem_filter.mp hF
    obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hpair
    have hFm := hfacs_nd_sub F (List.mem_toFinset.mp hFl)
    have hFb := hfac_box F hFm
    have hHsp := (hliftOf F ⟨List.mem_toFinset.mp hFl, ht0⟩).1 H hH
    have hndvd : ¬ H ∣ F := by
      rintro ⟨q, hq⟩
      have hq0 : q ≠ 0 := fun h => (hfacs_sp F hFm).1.ne_zero (by rw [hq, h, mul_zero])
      have hm := shape4_mul_eq (k := GenericField)
        (fun h => hHsp.1.ne_zero (toGen_injective (h.trans (map_zero _).symm)))
        (fun h => hq0 (toGen_injective (h.trans (map_zero _).symm)))
      rw [← map_mul, ← hq, shape4_toGen, shape4_toGen] at hm; omega
    have hFb1 : (shape F).b ≤ 308 := hFb.1
    have hHb1 : (shape H).b ≤ (shape F).b := hHsp.2.2.1
    have hHj1 : (shape H).j ≤ 3 * (shape H).b := hHsp.2.2.2.1
    have hHt_le : (shape H).t ≤ (shape H).b := by
      have := shape4_three_t_le_j (toGen H); rw [shape4_toGen] at this; omega
    refine ⟨(shape H).b, max (shape H).j 4, (shape H).t, hHsp.1, ⟨le_rfl, le_max_left _ _, le_rfl⟩,
      hHsp.2.1, by omega, by omega, by omega, hndvd, hHsp.2.2.2.2, hfac_tw F hFm⟩
  have hBP_t0_card : (GlobalDim2Cont Γ s BP_t0_lift).card ≤ 26000000000 := by
    have hg := globalDim2Cont_card_le hm BP_t0_lift fun pq hpq => by
      obtain ⟨_, _, _, h1, _, h2, _, _, _, h3, _, _⟩ := hBP_t0_ok pq hpq; exact ⟨h1, by omega, h3⟩
    have hsum : ∑ pq ∈ BP_t0_lift, (shape pq.1).b * (shape pq.2).b ≤ 308 * 308 := by
      have hbi : ∑ pq ∈ BP_t0_lift, (shape pq.1).b * (shape pq.2).b ≤
          ∑ F ∈ facs_nd.toFinset.filter (fun F => (shape F).t = 0),
            ∑ pq ∈ (liftOf F).image (fun H => (H, F)), (shape pq.1).b * (shape pq.2).b :=
        sum_biUnion_le_nat _ _ _
      have hper : ∀ F ∈ facs_nd.toFinset.filter (fun F => (shape F).t = 0),
          ∑ pq ∈ (liftOf F).image (fun H => (H, F)), (shape pq.1).b * (shape pq.2).b ≤ (shape F).b * 308 := fun F hF => by
        obtain ⟨hFl, ht0⟩ := Finset.mem_filter.mp hF
        have h1 := sum_image_le_nat (liftOf F) (fun H => (H, F)) (fun pq => (shape pq.1).b * (shape pq.2).b)
        have h2 : ∑ H ∈ liftOf F, (shape H).b * (shape F).b = (∑ H ∈ liftOf F, (shape H).b) * (shape F).b :=
          (Finset.sum_mul ..).symm
        have h3 := (hliftOf F ⟨List.mem_toFinset.mp hFl, ht0⟩).2.1
        have h4 := (hfac_box F (hfacs_nd_sub F (List.mem_toFinset.mp hFl))).1
        exact h1.trans (by rw [h2]; exact (Nat.mul_le_mul_right _ h3).trans (Nat.mul_le_mul_left _ h4))
      have h3 : ∑ F ∈ facs_nd.toFinset, (shape F).b ≤ 308 :=
        (sum_toFinset_le_list_map_sum facs_nd (fun F => (shape F).b)).trans hfacs_nd_sum_b
      calc _ ≤ ∑ F ∈ facs_nd.toFinset.filter (fun F => (shape F).t = 0), (shape F).b * 308 :=
            hbi.trans (Finset.sum_le_sum hper)
        _ ≤ ∑ F ∈ facs_nd.toFinset, (shape F).b * 308 := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = (∑ F ∈ facs_nd.toFinset, (shape F).b) * 308 := (Finset.sum_mul ..).symm
        _ ≤ 308 * 308 := Nat.mul_le_mul_right _ h3
    exact hg.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsum)).trans (by norm_num))
  -- 3. `BP_24_cut`: `(F, Q_24 F)` for `F ∈ facs_nd` with `1 ≤ t ∧ ¬ IsKeptFactor B_24K28` (`≤ 2.650 T`)
  have hex_cut28 (F : Row 4) : ∃ r k : ℕ, ∃ Q₁ : Row 4,
      (F ∈ facs_nd ∧ 1 ≤ (shape F).t ∧ ¬ IsKeptFactor B_24K28 (toGen F)) →
        r ∈ Finset.Icc (B_24K28.shift + 1) B_24K28.maxOrder ∧ k < r - B_24K28.shift ∧
        Q₁ ≠ 0 ∧ ¬ F ∣ Q₁ ∧ InBox (shape Q₁) B_24K28.box ∧ K1_13.TrueWeightLE Q₁ 5000000000 ∧
        toGen (F ^ k * Q₁) ∈ B_24K28.U r := by
    by_cases hcond : F ∈ facs_nd ∧ 1 ≤ (shape F).t ∧ ¬ IsKeptFactor B_24K28 (toGen F)
    · have hFm := hfacs_nd_sub F hcond.1
      have hFg := irred_toGen_of_irred_row4 (hfacs_sp F hFm).1 (hfacs_sp F hFm).2.1
      obtain ⟨r, k, Q₁, hr, hk, hQ₁0, hndvd, hQ₁box, hQ₁tw, _, hQ₁U⟩ :=
        exists_basis_cut_of_not_kept_tw B_24K28 rg24 hspan24 hrg24_props (hfacs_sp F hFm).1 hcond.2.1 hFg hcond.2.2
      exact ⟨r, k, Q₁, fun _ => ⟨hr, hk, hQ₁0, hndvd, hQ₁box, hQ₁tw, hQ₁U⟩⟩
    · exact ⟨0, 0, 1, fun h => (hcond h).elim⟩
  choose r28 k28 Q28 hcut28 using hex_cut28
  let BP_24_cut : Finset (Row 4 × Row 4) :=
    (facs_nd.toFinset.filter fun F => 1 ≤ (shape F).t ∧ ¬ IsKeptFactor B_24K28 (toGen F)).image fun F => (F, Q28 F)
  have hBP_24cut_ok : ∀ pq ∈ BP_24_cut, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 5000000000 := by
    intro pq hpq; obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hpq
    obtain ⟨hFl, ht1, hnk⟩ := Finset.mem_filter.mp hF
    have hFm := hfacs_nd_sub F (List.mem_toFinset.mp hFl)
    have hFb := hfac_box F hFm
    have hFb1 : (shape F).b ≤ 308 := hFb.1
    have hFj1 : (shape F).j ≤ 129 := hFb.2.1
    have hFt1 : (shape F).t ≤ 43 := hFb.2.2
    have hsp := hcut28 F ⟨List.mem_toFinset.mp hFl, ht1, hnk⟩
    exact ⟨(shape F).b, max (shape F).j 4, (shape F).t, (hfacs_sp F hFm).1, ⟨le_rfl, le_max_left _ _, le_rfl⟩,
      ht1, by omega, by omega, by omega, hsp.2.2.2.1, hfac_tw F hFm, hsp.2.2.2.2.2.1⟩
  have hBP_24cut_card : (GlobalDim2Cont Γ s BP_24_cut).card ≤ 2649000000000 := by
    have hg := globalDim2Cont_card_le hm BP_24_cut fun pq hpq => by
      obtain ⟨_, _, _, h1, _, h2, _, _, _, h3, _, _⟩ := hBP_24cut_ok pq hpq; exact ⟨h1, by omega, h3⟩
    have hsum : ∑ pq ∈ BP_24_cut, (shape pq.1).b * (shape pq.2).b ≤ 308 * 32160 := by
      have h1 := sum_image_le_nat
        (facs_nd.toFinset.filter fun F => 1 ≤ (shape F).t ∧ ¬ IsKeptFactor B_24K28 (toGen F))
        (fun F => (F, Q28 F)) (fun pq => (shape pq.1).b * (shape pq.2).b)
      have h2 : ∑ F ∈ facs_nd.toFinset.filter (fun F => 1 ≤ (shape F).t ∧ ¬ IsKeptFactor B_24K28 (toGen F)),
            (shape F).b * (shape (Q28 F)).b ≤ (∑ F ∈ facs_nd.toFinset, (shape F).b) * 32160 := by
        rw [Finset.sum_mul]
        refine (Finset.sum_le_sum fun F hF => Nat.mul_le_mul_left _ <| by
          obtain ⟨hFl, ht1, hnk⟩ := Finset.mem_filter.mp hF
          have hb := (hcut28 F ⟨List.mem_toFinset.mp hFl, ht1, hnk⟩).2.2.2.2.1.1
          rwa [h28_box] at hb).trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
      have h3 : ∑ F ∈ facs_nd.toFinset, (shape F).b ≤ 308 :=
        (sum_toFinset_le_list_map_sum facs_nd (fun F => (shape F).b)).trans hfacs_nd_sum_b
      exact h1.trans (h2.trans (Nat.mul_le_mul_right _ h3))
    exact hg.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsum)).trans (by norm_num))
  -- Combine `BadPairs := BP0 ∪ BP_PR0_sep ∪ BP_facs_sep_nd` and `BadPairs_24 := BadPairs ∪ BP_t0_lift ∪ BP_24_cut`!
  let BadPairs : Finset (Row 4 × Row 4) := BP0 ∪ BP_PR0_sep ∪ BP_facs_sep_nd
  let BadPairs_24 : Finset (Row 4 × Row 4) := BadPairs ∪ BP_t0_lift ∪ BP_24_cut
  have hBP_sub : BadPairs ⊆ BadPairs_24 := Finset.subset_union_left.trans Finset.subset_union_left
  have hBad_ok : ∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000 := fun pq hpq => by
    rcases Finset.mem_union.mp hpq with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · exact hBP0_ok pq h1
      · exact hBP_PR0_ok pq h2
    · exact hBP_fsep_ok pq h3
  have hBad24_ok : ∀ pq ∈ BadPairs_24, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 5000000000 := fun pq hpq => by
    have htw5 : ∀ {Q : Row 4}, K1_13.TrueWeightLE Q 2000000000 → K1_13.TrueWeightLE Q 5000000000 :=
      fun h m hm => (h m hm).trans (by norm_num)
    rcases Finset.mem_union.mp hpq with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · obtain ⟨b, j, t, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hBad_ok pq h1
        exact ⟨b, j, t, a1, a2, a3, a4, a5, a6, a7, a8, htw5 a9⟩
      · obtain ⟨b, j, t, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hBP_t0_ok pq h2
        exact ⟨b, j, t, a1, a2, a3, a4, a5, a6, a7, a8, htw5 a9⟩
    · exact hBP_24cut_ok pq h3
  have htot_card : (GlobalDim2Cont Γ s BadPairs_24).card ≤ 4010000000000 := by
    have h1 : (GlobalDim2Cont Γ s BadPairs_24).card ≤
        (GlobalDim2Cont Γ s (BadPairs ∪ BP_t0_lift)).card + (GlobalDim2Cont Γ s BP_24_cut).card :=
      (Finset.card_le_card (globalDim2Cont_union_subset (Γ := Γ) (s := s) (BadPairs ∪ BP_t0_lift) BP_24_cut)).trans
        (Finset.card_union_le _ _)
    have h2 : (GlobalDim2Cont Γ s (BadPairs ∪ BP_t0_lift)).card ≤
        (GlobalDim2Cont Γ s BadPairs).card + (GlobalDim2Cont Γ s BP_t0_lift).card :=
      (Finset.card_le_card (globalDim2Cont_union_subset (Γ := Γ) (s := s) BadPairs BP_t0_lift)).trans
        (Finset.card_union_le _ _)
    have h3 : (GlobalDim2Cont Γ s BadPairs).card ≤
        (GlobalDim2Cont Γ s (BP0 ∪ BP_PR0_sep)).card + (GlobalDim2Cont Γ s BP_facs_sep_nd).card :=
      (Finset.card_le_card (globalDim2Cont_union_subset (Γ := Γ) (s := s) (BP0 ∪ BP_PR0_sep) BP_facs_sep_nd)).trans
        (Finset.card_union_le _ _)
    have h4 : (GlobalDim2Cont Γ s (BP0 ∪ BP_PR0_sep)).card ≤
        (GlobalDim2Cont Γ s BP0).card + (GlobalDim2Cont Γ s BP_PR0_sep).card :=
      (Finset.card_le_card (globalDim2Cont_union_subset (Γ := Γ) (s := s) BP0 BP_PR0_sep)).trans
        (Finset.card_union_le _ _)
    omega
  have hinter_le : ∀ {A B : Row 4} {ZP : Ideal GeoJets}, toGeneric A ∈ ZP → toGeneric B ∈ ZP →
      intersectionIdeal A B ≤ ZP := fun hA hB => by
    rw [intersectionIdeal, Ideal.span_le]; intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx'
    · exact hA
    · rw [Set.mem_singleton_iff.mp hx']; exact hB
  refine ⟨BadPairs, BadPairs_24, facs_nd.toFinset, hBP_sub,
    fun F hF => hfacs_sp F (hfacs_nd_sub F (List.mem_toFinset.mp hF)),
    fun F hF => Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨F, List.mem_toFinset.mpr hF, rfl⟩)),
    hBad_ok, hBad24_ok, htot_card, ?_, ?_, ?_, ?_⟩
  · -- `F ∣ Q_230 → ∃ F₀ ∈ facs_nd.toFinset, Associated (toGen F) (toGen F₀)` via Krull height-1 minimal prime!
    intro F hF hFg hb1 hdvd
    have hFgeo_nu : ¬ IsUnit (toGeneric F) := by
      intro hu
      have htd : (toGeneric F).totalDegree = 0 := by
        obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
        have hF0 : toGeneric F ≠ 0 := K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero
        have hv0 : v ≠ 0 := fun h => one_ne_zero (by rw [← hv, h, mul_zero])
        have hm := shape4_mul_eq (k := GeoField) hF0 hv0
        rw [hv] at hm; have h1 : (shape4 (1 : GeoJets)).b = 0 := by simp [shape4]
        change (shape4 (toGeneric F)).b = 0; omega
      have h2 := K1_13_6_3_6.totalDegree_toGeneric F
      rw [htd] at h2; change 0 = (shape F).b at h2; omega
    have hne_top : Ideal.span ({toGeneric F} : Set GeoJets) ≠ ⊤ := by
      rwa [ne_eq, Ideal.span_singleton_eq_top]
    have hex_mp : ∃ P : Ideal GeoJets, (Ideal.span ({toGeneric F} : Set GeoJets)).IsMinimalPrime P := by
      obtain ⟨M, hMmax, hle⟩ := Ideal.exists_le_maximal (Ideal.span ({toGeneric F} : Set GeoJets)) hne_top
      obtain ⟨P, hPmin, _⟩ := Ideal.exists_minimalPrimes_le hle
      exact ⟨P, hPmin⟩
    obtain ⟨P, hPmin⟩ := hex_mp
    have _ : P.IsPrime := hPmin.isPrime
    have hFP : toGeneric F ∈ P := hPmin.le (Ideal.subset_span (Set.mem_singleton _))
    have hQP : toGeneric Q_230 ∈ P := by
      obtain ⟨R, hR⟩ := hdvd
      rw [← genToGeo_toGen, hR, map_mul, map_mul, genToGeo_toGen]
      exact P.mul_mem_right _ hFP
    obtain ⟨F₁, hF₁, hF₁P⟩ := hQ_mem_fac P hPmin.isPrime hQP
    have hP_ht : P.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ P hPmin
    have hcom_ht : (P.comap genToGeo).height ≤ 1 := by
      rw [height_comap_genToGeo_eq hPmin.isPrime]; exact hP_ht
    have _ : (P.comap genToGeo).IsPrime := Ideal.comap_isPrime genToGeo P
    have hspan_p : (Ideal.span ({toGen F} : Set GenJets)).IsPrime :=
      (Ideal.span_singleton_prime hFg.ne_zero).mpr hFg.prime
    have _ : (Ideal.span ({toGen F} : Set GenJets)).IsPrime := hspan_p
    have hspan_le : Ideal.span ({toGen F} : Set GenJets) ≤ P.comap genToGeo := by
      rw [Ideal.span_le]; intro x hx; rw [Set.mem_singleton_iff.mp hx]
      change toGen F ∈ Ideal.comap genToGeo P; rw [Ideal.mem_comap, genToGeo_toGen]; exact hFP
    have hcom_eq : P.comap genToGeo = Ideal.span ({toGen F} : Set GenJets) := by
      by_contra hne
      have hlt : Ideal.span ({toGen F} : Set GenJets) < P.comap genToGeo := lt_of_le_of_ne hspan_le (Ne.symm hne)
      have hbot_lt : (⊥ : Ideal GenJets) < Ideal.span ({toGen F} : Set GenJets) :=
        bot_lt_iff_ne_bot.mpr (by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hFg.ne_zero)
      have h1 : (⊥ : Ideal GenJets).height < (Ideal.span ({toGen F} : Set GenJets)).height :=
        Ideal.height_strict_mono_of_isPrime hbot_lt
      have h2 : (Ideal.span ({toGen F} : Set GenJets)).height < (P.comap genToGeo).height :=
        Ideal.height_strict_mono_of_isPrime hlt
      have h0 : (⊥ : Ideal GenJets).height = 0 := Ideal.height_eq_zero_iff_eq_bot.mpr rfl
      rw [h0] at h1
      have hge1 : (1 : ℕ∞) ≤ (Ideal.span ({toGen F} : Set GenJets)).height := Order.one_le_iff_pos.mpr h1
      have hge2 : (2 : ℕ∞) ≤ (P.comap genToGeo).height := Order.add_one_le_of_lt (lt_of_le_of_lt hge1 h2)
      exact not_lt_of_ge hge2 (lt_of_le_of_lt hcom_ht (by decide : (1 : ℕ∞) < 2))
    have hF₁_mem : toGen F₁ ∈ Ideal.span ({toGen F} : Set GenJets) := by
      rw [← hcom_eq, Ideal.mem_comap, genToGeo_toGen]; exact hF₁P
    have hdvd_g : toGen F ∣ toGen F₁ := Ideal.mem_span_singleton.mp hF₁_mem
    have hF₁_irr : Irreducible (toGen F₁) := irred_toGen_of_irred_row4 (hfacs_sp F₁ hF₁).1 (hfacs_sp F₁ hF₁).2.1
    have hass1 : Associated (toGen F) (toGen F₁) := hFg.associated_of_dvd hF₁_irr hdvd_g
    obtain ⟨F₀, hF₀, hass2⟩ := dedupAssocAnc_covers facs.toList F₁ (Finset.mem_toList.mpr hF₁)
    exact ⟨F₀, List.mem_toFinset.mpr hF₀, hass1.trans hass2⟩
  · intro F hF ht1
    refine ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨F, Finset.mem_filter.mpr ⟨hF, ht1⟩, rfl⟩),
      trueWeight_separant_of_le (hfac_tw F (hfacs_nd_sub F (List.mem_toFinset.mp hF)))⟩
  · intro F hF ht1 hnkPR
    obtain ⟨hsep, Q₁, hnd, hQb, hQmem, hQord⟩ := hBP0_PR F (hfacs_nd_sub F (List.mem_toFinset.mp hF)) ht1 hnkPR
    exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hsep),
      Q₁, hnd, hQb, Finset.mem_union_left _ (Finset.mem_union_left _ hQmem), hQord⟩
  · intro ZP hZp hZht hQZ g hgZ hsep_g hinv_g
    have hfac_transfer : ∀ {F : Row 4}, F ∈ facs → ∃ G ∈ facs_nd.toFinset, Associated (toGen F) (toGen G) := fun {F} hF => by
      obtain ⟨G, hG, hass⟩ := dedupAssocAnc_covers facs.toList F (Finset.mem_toList.mpr hF)
      exact ⟨G, List.mem_toFinset.mpr hG, hass⟩
    have hmem_iff : ∀ {A B : Row 4}, Associated (toGen A) (toGen B) → (toGeneric A ∈ ZP ↔ toGeneric B ∈ ZP) := by
      intro A B ⟨u, hu⟩
      have h1 : toGeneric B = genToGeo (u : GenJets) * toGeneric A := by
        rw [← genToGeo_toGen, ← genToGeo_toGen, ← hu, map_mul, mul_comm]
      have h2 : toGeneric A = genToGeo (u⁻¹ : GenJetsˣ) * toGeneric B := by
        rw [← genToGeo_toGen, ← genToGeo_toGen, ← hu, map_mul, mul_comm (genToGeo (toGen A)),
          ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
      exact ⟨fun h => h1 ▸ ZP.mul_mem_left _ h, fun h => h2 ▸ ZP.mul_mem_left _ h⟩
    have hsh_eq_ass : ∀ {A B : Row 4}, A ≠ 0 → B ≠ 0 → Associated (toGen A) (toGen B) → shape A = shape B := by
      intro A B hA0 hB0 ⟨u, hu⟩
      have hu_sh : shape4 (u : GenJets) = ⟨0, 0, 0⟩ := by
        have hm := shape4_mul_eq (k := GenericField) u.ne_zero u⁻¹.ne_zero
        rw [Units.mul_inv] at hm
        have h1 : shape4 (1 : GenJets) = ⟨0, 0, 0⟩ := by
          have : (1 : GenJets) = toGen 1 := (map_one toGen).symm
          rw [this, shape4_toGen]; simp [shape, K1_13.indexDegree]
        rw [h1] at hm
        rcases ha : shape4 (u : GenJets) with ⟨ub, uj, ut⟩; rw [ha] at hm; dsimp only at hm
        have h1' : ub = 0 := by omega
        have h2' : uj = 0 := by omega
        have h3' : ut = 0 := by omega
        subst h1' h2' h3'; rfl
      have hm := shape4_mul_eq (k := GenericField)
        (fun h => hA0 (toGen_injective (h.trans (map_zero _).symm))) u.ne_zero
      rw [hu, hu_sh, shape4_toGen, shape4_toGen] at hm
      rcases ha : shape A with ⟨ab, aj, at_⟩; rcases hb : shape B with ⟨bb, bj, bt⟩
      rw [ha, hb] at hm; dsimp only at hm
      have h1' : ab = bb := by omega
      have h2' : aj = bj := by omega
      have h3' : at_ = bt := by omega
      subst h1' h2' h3'; rfl
    have hkept_ass : ∀ {B : Bank4Data Γ s} {A C : Row 4}, Associated (toGen A) (toGen C) →
        IsKeptFactor B (toGen A) → IsKeptFactor B (toGen C) := fun hass hk r hr P hP =>
      (pow_dvd_pow_of_dvd hass.symm.dvd _).trans (hk r hr P hP)
    have hu := hBP0_univ ZP hZp hZht hQZ g hgZ hsep_g hinv_g
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hk60 hno
      obtain ⟨pq, hpq, hle⟩ := hu.1 hk60 fun F hF ht1 hkF => by
        obtain ⟨G, hG, hass⟩ := hfac_transfer hF
        have hsh := hsh_eq_ass (hfacs_sp F hF).1.ne_zero (hfacs_sp G (hfacs_nd_sub G (List.mem_toFinset.mp hG))).1.ne_zero hass
        exact fun hFZ => hno G hG (hsh ▸ ht1) (hkept_ass hass hkF) ((hmem_iff hass).mp hFZ)
      exact ⟨pq, Finset.mem_union_left _ (Finset.mem_union_left _ hpq), hle⟩
    · intro hk30 hno
      obtain ⟨pq, hpq, hle⟩ := hu.2.1 hk30 fun F hF ht1 hkF => by
        obtain ⟨G, hG, hass⟩ := hfac_transfer hF
        have hsh := hsh_eq_ass (hfacs_sp F hF).1.ne_zero (hfacs_sp G (hfacs_nd_sub G (List.mem_toFinset.mp hG))).1.ne_zero hass
        exact fun hFZ => hno G hG (hsh ▸ ht1) (hkept_ass hass hkF) ((hmem_iff hass).mp hFZ)
      exact ⟨pq, Finset.mem_union_left _ (Finset.mem_union_left _ hpq), hle⟩
    · intro hk30 hkPR hno
      obtain ⟨pq, hpq, hle⟩ := hu.2.2 hk30 hkPR fun F hF ht1 hkF30 hkFPR => by
        obtain ⟨G, hG, hass⟩ := hfac_transfer hF
        have hsh := hsh_eq_ass (hfacs_sp F hF).1.ne_zero (hfacs_sp G (hfacs_nd_sub G (List.mem_toFinset.mp hG))).1.ne_zero hass
        exact fun hFZ => hno G hG (hsh ▸ ht1) (hkept_ass hass hkF30) (hkept_ass hass hkFPR) ((hmem_iff hass).mp hFZ)
      exact ⟨pq, Finset.mem_union_left _ (Finset.mem_union_left _ hpq), hle⟩
    · -- Clause 4 (`IsKeptSurface B_24K22_76 ZP`, ZERO `B_8K30`/`B_PR0` needed!):
      intro hk22 hnoT1
      obtain ⟨F₀, hF₀, hF₀Z⟩ := hQ_mem_fac ZP hZp hQZ
      obtain ⟨F, hF_to, hass⟩ := hfac_transfer hF₀
      have hFl : F ∈ facs_nd := List.mem_toFinset.mp hF_to
      have hFm := hfacs_nd_sub F hFl
      have hFZ : toGeneric F ∈ ZP := (hmem_iff hass).mp hF₀Z
      by_cases ht0 : (shape F).t = 0
      · obtain ⟨H, hH, hHZ⟩ := (hliftOf F ⟨hFl, ht0⟩).2.2 ZP hZp hFZ g hgZ hsep_g hinv_g
        refine ⟨(H, F), Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨F, Finset.mem_filter.mpr ⟨hF_to, ht0⟩, Finset.mem_image.mpr ⟨H, hH, rfl⟩⟩)),
          hinter_le hHZ hFZ, Or.inl (hfac_tw F hFm)⟩
      · have ht1 : 1 ≤ (shape F).t := by omega
        by_cases hsepF : toGeneric (separant F) ∈ ZP
        · refine ⟨(F, separant F), hBP_sub (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨F, Finset.mem_filter.mpr ⟨hF_to, ht1⟩, rfl⟩)),
            hinter_le hFZ hsepF, Or.inl (trueWeight_separant_of_le (hfac_tw F hFm))⟩
        · have hFg := irred_toGen_of_irred_row4 (hfacs_sp F hFm).1 (hfacs_sp F hFm).2.1
          have hnk28 : ¬ IsKeptFactor B_24K28 (toGen F) := fun hk28 => by
            obtain ⟨hp, hk60⟩ := isPers24B_of_kept_24K28 B_24K28 B_24K60 h28_box h28_sym h28_need h28_sh
              h60_sh h60_same_U h60_same_max hFg ht1 hk28
            exact hnoT1 F hF_to ht1 hp hk60 hFZ
          have hsp := hcut28 F ⟨hFl, ht1, hnk28⟩
          have hr22 : r28 F ∈ Finset.Icc (B_24K22_76.shift + 1) B_24K22_76.maxOrder := by
            rw [h22_sh, h22_same_max]; have := Finset.mem_Icc.mp hsp.1; exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
          have hk6 : k28 F + 6 ≤ r28 F - B_24K22_76.shift := by
            have := (Finset.mem_Icc.mp hsp.1).1; have := hsp.2.1; omega
          have hpow3 := mem_pow3_of_pow_mul_mem_U_of_kept hZp hZht hk22 (hfacs_sp F hFm).1.ne_zero
            hsp.2.2.1 hsepF hr22 hk6 (by rw [h22_same_U]; exact hsp.2.2.2.2.2.2)
          have hQ28Z : toGeneric (Q28 F) ∈ ZP := by
            have h1 : toGen (Q28 F) ∈ ZP.comap genToGeo := Ideal.pow_le_self (by decide) hpow3
            rwa [← genToGeo_toGen]
          exact ⟨(F, Q28 F), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨F,
            Finset.mem_filter.mpr ⟨hF_to, ht1, hnk28⟩, rfl⟩), hinter_le hFZ hQ28Z, Or.inr hpow3⟩

/-! ### Section 3: Main Ancillary Descent Bound (`ancillary_bound_76`, `≤ 1,238.000 T`) -/

theorem ancillary_bound_76 {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w Γ s)
    (hhits : ∀ γ ∈ Γ, ∃ H : Finset I, agreement6976 ≤ H.card ∧ ∀ j ∈ H, (s γ).eval (node j) = w j)
    (hdeg : ∀ γ ∈ Γ, (s γ).natDegree ≤ bankDegree6976_2350)
    (E : Low6969Fat.FatEquations)
    (hE : ∀ γ ∈ Γ, atJet E.common (extend (s γ)) = 0 ∨ OrderAt E.residual (extend (s γ)) 18873) :
    ∃ (Γ_anc : Finset K) (T1 : List GenJets) (Γ₁ : GenJets → Finset K)
      (T2 : Finset (Ideal GeoJets)) (Γ₂ : Ideal GeoJets → Finset K)
      (V : ℕ → Submodule GenericField GenJets),
      Γ_anc.card ≤ 1238000000000000 ∧
      Γ ⊆ Γ_anc ∪ T1.toFinset.biUnion Γ₁ ∪ T2.biUnion Γ₂ ∧
      (∀ F ∈ T1, Irreducible F) ∧
      T1.Pairwise (fun F₁ F₂ => ¬ Associated F₁ F₂) ∧
      (∀ F ∈ T1, let sh := shape4 F;
        1 ≤ sh.t ∧ sh.t ≤ 3 ∧ 3 * sh.t ≤ sh.j ∧ sh.j ≤ 10 ∧ 1 ≤ sh.b ∧ sh.b ≤ maxPersistentB24B sh.j) ∧
      (∀ F ∈ T1,
        (Γ₁ F).card ≤ capW8000 (linWeight 1 5 9 (shape4 F)) * CAP_UNIT ∨
          ∃ kf : Fin 4, (Γ₁ F).card ≤ totalPrice78 kf (shape4 F).b (shape4 F).j (shape4 F).t) ∧
      ∃ (hgood : ∀ ZP ∈ T2, GoodSurface2b hm ZP (Γ₂ ZP)),
        (∀ ZP ∈ T2, 2 ≤ (Γ₂ ZP).card) ∧
        (∀ F ∈ T1, ∀ ZP ∈ T2, F ∉ ZP.comap genToGeo) ∧
        (T2 : Set (Ideal GeoJets)).PairwiseDisjoint Γ₂ ∧
        (∀ R_row : Row 4, Irreducible R_row →
          isPersPR714Shape2b (shape R_row).b (shape R_row).j (shape R_row).t = true →
          capW8000 (linWeight 1 5 9 (shape R_row)) * CAP_UNIT <
            ∑ ZP ∈ T2.filter (fun ZP => toGen R_row ∈ ZP.comap genToGeo), (Γ₂ ZP).card →
          (∀ m ∈ R_row.support, (R_row.coeff m).natDegree ≤ 538956000) ∧
            ∀ ZP ∈ T2, toGen R_row ∈ ZP.comap genToGeo →
              ∀ γ ∈ Γ₂ ZP, K1_13.OnFactor R_row (extend (s γ))) ∧
        (∀ r ∈ Finset.Icc 1 (maxOrder24000 - 1), V r ≤ jetSubmodule24000 GenericField) ∧
        (∀ r ∈ Finset.Icc 1 (maxOrder24000 - 1), ∀ F ∈ T1, ∀ f ∈ V r, F ^ (r - 59) ∣ f) ∧
        (∀ r ∈ Finset.Icc 1 (maxOrder24000 - 1), V r ≤ symPowSubmodule T2 (fun ZP => ZP.comap genToGeo)
          (fun ZP hZP => by have := (hgood ZP hZP).hZ_prime; exact Ideal.comap_isPrime genToGeo ZP) r) ∧
        (NEED_SHIFT1_6976 ≤ ∑ r ∈ Finset.Icc 1 (maxOrder24000 - 1),
          Module.finrank GenericField ↥(V r)) := by
  classical
  -- Helper: column-to-box bounds for `PR`, `8K`, `24K`
  have hcolsPR : ∀ e ∈ ExpandedColumns6970.jetColumns,
      e.sum (fun _ a => a) ≤ 4024 ∧ e.sum (fun i a => i.val * a) ≤ 1679 ∧ e 3 ≤ 500 := by
    intro e he
    have hm := ExpandedColumns6970.jetExponents_finite.mem_toFinset.mp he
    have h1 : e.sum (fun _ a => a) = e.weight K1_13_2_2.gradeWeight := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => by simp)]
      simp [K1_13_2_2.gradeWeight]
    have h2 : e.sum (fun i a => i.val * a) = e.weight K1_13_2_2.oldWeight := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Finsupp.sum_fintype _ _ (fun _ => by simp)]
      simp [K1_13_2_2.oldWeight, mul_comm]
    exact ⟨h1 ▸ hm.1, h2 ▸ hm.2.1, hm.2.2.1⟩
  have hcols8K : ∀ e ∈ jetColumns8000, e.sum (fun _ a => a) ≤ 10667 ∧ e.sum (fun i a => i.val * a) ≤ 4667 ∧ e 3 ≤ 1390 := by
    intro e he
    have hm := Koala6978.Jet4.Row4Bank8000.jetExponents8000_finite.mem_toFinset.mp he
    have h1 : e.sum (fun _ a => a) = e.weight K1_13_2_2.gradeWeight := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => by simp)]
      simp [K1_13_2_2.gradeWeight]
    have h2 : e.sum (fun i a => i.val * a) = e.weight K1_13_2_2.oldWeight := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Finsupp.sum_fintype _ _ (fun _ => by simp)]
      simp [K1_13_2_2.oldWeight, mul_comm]
    exact ⟨h1 ▸ hm.1, h2 ▸ hm.2.1, hm.2.2.1⟩
  have hcols24K : ∀ e ∈ jetColumns24000, e.sum (fun _ a => a) ≤ 32160 ∧ e.sum (fun i a => i.val * a) ≤ 13920 ∧ e 3 ≤ 4320 := by
    intro e he
    have hm := Koala6978.Jet4.Row4Bank24000.jetExponents24000_finite.mem_toFinset.mp he
    have h1 : e.sum (fun _ a => a) = e.weight K1_13_2_2.gradeWeight := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => by simp)]
      simp [K1_13_2_2.gradeWeight]
    have h2 : e.sum (fun i a => i.val * a) = e.weight K1_13_2_2.oldWeight := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Finsupp.sum_fintype _ _ (fun _ => by simp)]
      simp [K1_13_2_2.oldWeight, mul_comm]
    exact ⟨h1 ▸ hm.1, h2 ▸ hm.2.1, hm.2.2.1⟩
  -- Step 1: Instantiate all 4 primary banks (`230`, `PR`, `8K`, `24K@6976`)!
  let B_230 : Bank4Data Γ s := bank230_77 hm 0 (by decide)
  have h230_gen := generic_basis_layers_77 hm 230 (by decide) primaryBox230 B_230.cols
    sourceRank230 maxOrder230 layerNeed230 (by decide) (by decide) (row4_230_primary_rank_77 w)
  let d230 := h230_gen.choose
  let rg230 := h230_gen.choose_spec.choose
  have hspec230 := h230_gen.choose_spec.choose_spec
  have hex_r230 : ∃ r ∈ Finset.Icc 1 maxOrder230, 0 < d230 r := by
    by_contra hno; push Not at hno
    have h0 : ∑ r ∈ Finset.Icc 1 maxOrder230, d230 r = 0 :=
      Finset.sum_eq_zero fun r hr => Nat.eq_zero_of_le_zero (hno r hr)
    have hpos : 0 < layerNeed230 := by decide
    have hge : layerNeed230 ≤ ∑ r ∈ Finset.Icc 1 maxOrder230, d230 r := hspec230.1
    omega
  obtain ⟨r230, hr230, hdr230⟩ := hex_r230
  let Q_230 : Row 4 := rg230 r230 ⟨0, hdr230⟩
  have hQ230_ne0 : Q_230 ≠ 0 := fun h0 =>
    (hspec230.2.2 r230 hr230).1.ne_zero ⟨0, hdr230⟩ (by change toGen Q_230 = 0; rw [h0, map_zero])
  have hQ230_bank := (hspec230.2.2 r230 hr230).2.1 ⟨0, hdr230⟩
  have hQ230_box : InBox (shape Q_230) ⟨308, 129, 43⟩ := hQ230_bank.1
  have hQ230_xdeg : ∀ m ∈ Q_230.support, (Q_230.coeff m).natDegree ≤ 41393099 := fun m hm_s => by
    have h1 := (Nat.le_add_right _ _).trans (hQ230_bank.2.1 m hm_s)
    exact h1.trans ((Nat.sub_le _ _).trans (by decide))
  have hQ230_on : ∀ γ ∈ Γ, atJet Q_230 (extend (s γ)) = 0 := fun γ hγ =>
    atJet_eq_zero_of_orderAt_5d ((hspec230.2.2 r230 hr230).2.2 ⟨0, hdr230⟩ γ hγ) (Finset.mem_Icc.mp hr230).1
  -- PR bank + `Q_PR43`
  obtain ⟨dPR, rgPR_raw, hsumPR, hdPR_le, hrestPR⟩ := pr714_basis_layers_77 hm
  let B_PR0 : Bank4Data Γ s := bankOfGenBasis 3000 ExpandedPrimary6970.primaryBox (by decide)
    ExpandedColumns6970.jetColumns hcolsPR 11662 427286700047 pr714LayerNeed77 0 (by decide)
    dPR rgPR_raw hsumPR hdPR_le hrestPR
  obtain ⟨Q_PR43, hQPR0, hQPRbox, _, hQPR_tw, hQPRord⟩ := exists_pr43_row hm
  -- `8K` banks (`sh = 0, 30, 60`)
  obtain ⟨d8, rg8_raw, hsum8, hd8_le, hrest8⟩ := row4_8000_basis_layers_77 hm
  let mkB8 (sh : ℕ) (hsh : sh < maxOrder8000) : Bank4Data Γ s :=
    bankOfGenBasis 8000 primaryBox8000 (by decide) jetColumns8000 hcols8K maxOrder8000 symCount8000
      layerNeed8000 sh hsh d8 rg8_raw hsum8 hd8_le hrest8
  let B_8K0 := mkB8 0 (by decide)
  let B_8K30 := mkB8 30 (by decide)
  let B_8K60 := mkB8 60 (by decide)
  -- `24K@6976` banks (`sh = 0, 1, 22, 28, 60, 200`), extended cleanly to `maxOrder24000 = 93283`!
  obtain ⟨d24_0, U24_0, r₀, Q_24K, rg24_0, hsum24_0, hd24_0, ⟨hr₀_367, hr₀_le, hQ24K_ne, hQ24K_bank, hQ24K_mem⟩,
    hspan24_0, hrg24_0, hU24_0⟩ := row4_24000_generic_layers_76_2350_tw hhits hdeg
  let d24 (r : ℕ) : ℕ := if r ≤ maxOrder24000_6976 then d24_0 r else 0
  let U24 (r : ℕ) : Submodule GenericField GenJets := if r ≤ maxOrder24000_6976 then U24_0 r else ⊥
  have hmax24_le : maxOrder24000_6976 ≤ maxOrder24000 := by decide
  have hsum24 : layerNeed24000_6976 ≤ ∑ r ∈ Finset.Icc 1 maxOrder24000, d24 r := by
    refine hsum24_0.trans ?_
    have hsub_icc : Finset.Icc 1 maxOrder24000_6976 ⊆ Finset.Icc 1 maxOrder24000 :=
      Finset.Icc_subset_Icc_right hmax24_le
    calc ∑ r ∈ Finset.Icc 1 maxOrder24000_6976, d24_0 r
        = ∑ r ∈ Finset.Icc 1 maxOrder24000_6976, d24 r :=
            Finset.sum_congr rfl fun r hr => by dsimp only [d24]; rw [ite_eq_left (Finset.mem_Icc.mp hr).2]
      _ ≤ ∑ r ∈ Finset.Icc 1 maxOrder24000, d24 r := Finset.sum_le_sum_of_subset hsub_icc
  have hd24_le : ∀ r, d24 r ≤ symCount24000 := fun r => by
    dsimp only [d24]; split_ifs; exact hd24_0 r; exact Nat.zero_le _
  let mkB24 (sh : ℕ) (hsh : sh < maxOrder24000) : Bank4Data Γ s :=
    { box := primaryBox24000, box_ch := by decide, cols := jetColumns24000,
      maxOrder := maxOrder24000, symCount := symCount24000, layerNeed := layerNeed24000_6976,
      shift := sh, hshift_lt := hsh, d := d24, U := U24, hcols_box := hcols24K,
      hsum := hsum24, hd_le := hd24_le,
      hfin := fun r hr => by
        dsimp only [d24, U24]; by_cases h : r ≤ maxOrder24000_6976
        · refine (congrArg (fun S : Submodule GenericField GenJets => Module.finrank GenericField ↥S) (ite_eq_left h)).trans ?_
          rw [ite_eq_left h]
          exact (hU24_0 r (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1, h⟩)).1
        · refine (congrArg (fun S : Submodule GenericField GenJets => Module.finrank GenericField ↥S) (ite_eq_right h)).trans ?_
          rw [ite_eq_right h]
          exact finrank_bot GenericField GenJets
      hsupp := fun r hr P hP => by
        dsimp only [U24] at hP; by_cases h : r ≤ maxOrder24000_6976
        · rw [ite_eq_left h] at hP
          exact (hU24_0 r (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1, h⟩)).2.1 P hP
        · rw [ite_eq_right h] at hP
          have hP0 : P = 0 := by simpa using hP
          rw [hP0, MvPolynomial.support_zero]; exact Finset.empty_subset _
      hclear := fun r hr P hP hP0 => by
        dsimp only [U24] at hP; by_cases h : r ≤ maxOrder24000_6976
        · rw [ite_eq_left h] at hP
          exact (hU24_0 r (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1, h⟩)).2.2 P hP hP0
        · rw [ite_eq_right h] at hP
          exact absurd (by simpa using hP : P = 0) hP0 }
  let B_24K0 := mkB24 0 (by decide)
  let B_24K1 := mkB24 1 (by decide)
  let B_24K22_76 := mkB24 22 (by decide)
  let B_24K28 := mkB24 28 (by decide)
  let B_24K60 := mkB24 60 (by decide)
  let B_24K200 := mkB24 200 (by decide)
  let rg24 : ∀ r ∈ Finset.Icc 1 maxOrder24000, Fin (d24 r) → Row 4 := fun r hr i =>
    if h : r ≤ maxOrder24000_6976 then
      rg24_0 r (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1, h⟩) (i.cast (by dsimp only [d24]; rw [ite_eq_left h]))
    else (by exfalso; have := i.isLt; have h0 : d24 r = 0 := (by dsimp only [d24]; rw [ite_eq_right h]); omega)
  have hspan24 : ∀ r (hr : r ∈ Finset.Icc 1 maxOrder24000),
      Submodule.span GenericField (Set.range fun i => toGen (rg24 r hr i)) = U24 r := fun r hr => by
    by_cases h : r ≤ maxOrder24000_6976
    · have hdeq : d24 r = d24_0 r := by dsimp only [d24]; rw [ite_eq_left h]
      have hrg_eq : Set.range (fun i : Fin (d24 r) => toGen (rg24 r hr i)) =
          Set.range (fun j : Fin (d24_0 r) => toGen (rg24_0 r (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1, h⟩) j)) := by
        ext x; constructor
        · rintro ⟨i, rfl⟩; refine ⟨i.cast hdeq, ?_⟩
          dsimp only [rg24]; rw [dite_eq_left h]
        · rintro ⟨j, rfl⟩; refine ⟨j.cast hdeq.symm, ?_⟩
          dsimp only [rg24]; rw [dite_eq_left h]; simp
      rw [hrg_eq]; dsimp only [U24]; rw [ite_eq_left h]
      exact hspan24_0 r (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1, h⟩)
    · have hd0 : d24 r = 0 := by dsimp only [d24]; rw [ite_eq_right h]
      have hemp : Set.range (fun i : Fin (d24 r) => toGen (rg24 r hr i)) = ∅ := by
        ext x; simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
        intro i; have := i.isLt; omega
      rw [hemp, Submodule.span_empty]; dsimp only [U24]; rw [ite_eq_right h]
  have hrg24_props : ∀ r (hr : r ∈ Finset.Icc 1 maxOrder24000) (i : Fin (d24 r)),
      rg24 r hr i ≠ 0 ∧ InBox (shape (rg24 r hr i)) primaryBox24000 ∧
      K1_13.TrueWeightLE (rg24 r hr i) 5000000000 ∧ ∀ γ ∈ Γ, OrderAt (rg24 r hr i) (extend (s γ)) r := fun r hr i => by
    have h : r ≤ maxOrder24000_6976 := by
      by_contra h'; have := i.isLt; have h0 : d24 r = 0 := (by dsimp only [d24]; rw [ite_eq_right h']); omega
    dsimp only [rg24]; rw [dite_eq_left h]
    exact hrg24_0 r (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1, h⟩) _
  -- Step 2: Shifted filtration `V r := U24 (r + 1)` & `Γ_lead` (`≤ 20.000 T`)!
  let d_sh (r : ℕ) : ℕ := d24 (r + 1)
  let V : ℕ → Submodule GenericField GenJets := fun r => U24 (r + 1)
  have hsum_V : NEED_SHIFT1_6976 ≤ ∑ r ∈ Finset.Icc 1 (maxOrder24000 - 1), d_sh r := by
    have hshift_eq : ∑ r ∈ Finset.Icc 1 (maxOrder24000 - 1), d24 (r + 1) =
        ∑ k ∈ Finset.Icc 2 maxOrder24000, d24 k := by
      have hmax : maxOrder24000 = 93283 := rfl
      refine Finset.sum_nbij (· + 1) (fun r hr => by simp only [Finset.mem_Icc] at hr ⊢; omega)
        (fun _ _ _ _ h => Nat.succ.inj h) (fun k hk => ⟨k - 1, by simp only [Finset.mem_coe, Finset.mem_Icc] at hk ⊢; omega, by
          simp only [Finset.mem_coe, Finset.mem_Icc] at hk; exact Nat.sub_add_cancel (by omega)⟩) (fun _ _ => rfl)
    have hsplit : ∑ k ∈ Finset.Icc 1 maxOrder24000, d24 k = d24 1 + ∑ k ∈ Finset.Icc 2 maxOrder24000, d24 k := by
      have hu : Finset.Icc 1 maxOrder24000 = insert 1 (Finset.Icc 2 maxOrder24000) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hu, Finset.sum_insert (by simp)]
    have hd1 : d24 1 ≤ symCount24000 := hd24_le 1
    have hneed_eq : NEED_SHIFT1_6976 = layerNeed24000_6976 - symCount24000 := rfl
    change NEED_SHIFT1_6976 ≤ ∑ r ∈ Finset.Icc 1 (maxOrder24000 - 1), d24 (r + 1)
    rw [hshift_eq, hneed_eq]; omega
  have hsum_dsh : layerNeed24000 ≤ ∑ r ∈ Finset.Icc 1 maxOrder24000, d_sh r := by
    have hsub : Finset.Icc 1 (maxOrder24000 - 1) ⊆ Finset.Icc 1 maxOrder24000 :=
      Finset.Icc_subset_Icc_right (Nat.sub_le _ _)
    have hlt : layerNeed24000 ≤ NEED_SHIFT1_6976 := by
      change 699449443392357312 ≤ 724709925348046239 - 1911342284634230; norm_num
    exact hlt.trans (hsum_V.trans (Finset.sum_le_sum_of_subset hsub))
  have hV_dim : ∀ r ∈ Finset.Icc 1 maxOrder24000, Module.finrank GenericField (V r) = d_sh r := fun r hr => by
    dsimp only [V, d_sh, U24, d24]; by_cases h : r + 1 ≤ maxOrder24000_6976
    · refine (congrArg (fun S : Submodule GenericField GenJets => Module.finrank GenericField ↥S) (ite_eq_left h)).trans ?_
      rw [ite_eq_left h]
      exact (hU24_0 (r + 1) (Finset.mem_Icc.mpr ⟨by omega, h⟩)).1
    · refine (congrArg (fun S : Submodule GenericField GenJets => Module.finrank GenericField ↥S) (ite_eq_right h)).trans ?_
      rw [ite_eq_right h]
      exact finrank_bot GenericField GenJets
  have hV_supp : ∀ r ∈ Finset.Icc 1 maxOrder24000, ∀ P ∈ V r, P.support ⊆ jetColumns24000 := fun r hr P hP => by
    dsimp only [V, U24] at hP; by_cases h : r + 1 ≤ maxOrder24000_6976
    · rw [ite_eq_left h] at hP
      exact (hU24_0 (r + 1) (Finset.mem_Icc.mpr ⟨by omega, h⟩)).2.1 P hP
    · rw [ite_eq_right h] at hP
      have hP0 : P = 0 := by simpa using hP
      rw [hP0, MvPolynomial.support_zero]; exact Finset.empty_subset _
  have hV_clear : ∀ r ∈ Finset.Icc 1 maxOrder24000, ∀ P ∈ V r, P ≠ 0 →
      ∃ Q : Row 4, ∃ c : Polynomial Geom, c ≠ 0 ∧
        toGen Q = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * P := fun r hr P hP hP0 => by
    dsimp only [V, U24] at hP; by_cases h : r + 1 ≤ maxOrder24000_6976
    · rw [ite_eq_left h] at hP
      obtain ⟨Q, _, _, ⟨c, hc0, hc⟩, _⟩ := (hU24_0 (r + 1) (Finset.mem_Icc.mpr ⟨by omega, h⟩)).2.2 P hP hP0
      exact ⟨Q, c, hc0, hc⟩
    · rw [ite_eq_right h] at hP
      exact absurd (by simpa using hP : P = 0) hP0
  have hQ24K_V : toGen Q_24K ∈ V (r₀ - 1) := by
    dsimp only [V, U24]; rw [show r₀ - 1 + 1 = r₀ by omega, ite_eq_left hr₀_le]; exact hQ24K_mem
  obtain ⟨Γ_lead, hlead_sub, hlead_card, hlead_spec⟩ := gamma_lead_24k_bound_77 hm d_sh V (r₀ - 1) Q_24K
    hsum_dsh (fun r => hd24_le (r + 1)) hV_dim hV_supp hV_clear (by omega) (by omega)
    hQ24K_ne hQ24K_bank hQ24K_V
  -- Step 3: Extract complete kept factor lists for `B_230`, `B_PR0`, `B_8K60`, `B_8K30`, `B_24K60`!
  obtain ⟨All_230, h230_sp, h230_pw, h230_cov⟩ := extract_kept_factors B_230 (by change 0 * symCount230 < layerNeed230; norm_num)
  obtain ⟨All_PR0, hPR0_sp, hPR0_pw, hPR0_cov⟩ := extract_kept_factors B_PR0 (by change 0 * 427286700047 < pr714LayerNeed77; norm_num [pr714LayerNeed77])
  obtain ⟨All_8K60, h8K60_sp, h8K60_pw, h8K60_cov⟩ := extract_kept_factors B_8K60 (by change 60 * symCount8000 < layerNeed8000; norm_num)
  obtain ⟨All_8K30, h8K30_sp, h8K30_pw, h8K30_cov⟩ := extract_kept_factors B_8K30 (by change 30 * symCount8000 < layerNeed8000; norm_num)
  obtain ⟨All_24K60, h24K60_sp, h24K60_pw, h24K60_cov⟩ := extract_kept_factors B_24K60 (by change 60 * symCount24000 < layerNeed24000_6976; norm_num)
  -- Partition lists:
  let T1_row : List (Row 4) := All_24K60.filter fun F =>
    decide (isPers24BShape2b (shape F).b (shape F).j (shape F).t = true)
  let PR0_t1_rem : List (Row 4) := All_PR0.filter fun F =>
    decide (1 ≤ (shape F).t ∧ ¬ IsKeptFactor B_24K60 (toGen F))
  let PR0_fast : List (Row 4) := PR0_t1_rem.filter fun F => decide (¬ IsKeptFactor B_24K200 (toGen F))
  let K_200 : List (Row 4) := PR0_t1_rem.filter fun F => decide (IsKeptFactor B_24K200 (toGen F))
  let P8k30_t1_rem : List (Row 4) := All_8K30.filter fun F =>
    decide (1 ≤ (shape F).t ∧ ¬ IsKeptFactor B_PR0 (toGen F))
  let P8k60_t1_only : List (Row 4) := All_8K60.filter fun F =>
    decide (1 ≤ (shape F).t ∧ ¬ IsKeptFactor B_8K30 (toGen F))
  let P8k60_t0 : List (Row 4) := All_8K60.filter fun F => decide ((shape F).t = 0)
  -- Check `W17` totals on `PR0_t1_rem`, `P8k30_t1_rem`, `All_230`, `All_8K30`:
  have hPR0_rem_w17 : (PR0_t1_rem.map fun F => linWeight 1 7 0 (shape F)).sum ≤ 75 :=
    kept_pr0_prod_w17_le B_PR0 rfl rfl rfl rfl PR0_t1_rem
      (fun F hF => (hPR0_sp F (List.mem_of_mem_filter hF)).2.1)
      (hPR0_pw.filter _)
      (fun F hF => (of_decide_eq_true (List.mem_filter.mp hF).2).1)
      (fun F hF => (hPR0_sp F (List.mem_of_mem_filter hF)).2.2.2)
  have hPR0_split : (PR0_fast.map fun F => linWeight 1 7 0 (shape F)).sum +
      (K_200.map fun F => linWeight 1 7 0 (shape F)).sum =
      (PR0_t1_rem.map fun F => linWeight 1 7 0 (shape F)).sum := by
    have haux : ∀ l : List (Row 4),
        ((l.filter fun F => decide (¬ IsKeptFactor B_24K200 (toGen F))).map fun F => linWeight 1 7 0 (shape F)).sum +
        ((l.filter fun F => decide (IsKeptFactor B_24K200 (toGen F))).map fun F => linWeight 1 7 0 (shape F)).sum =
        (l.map fun F => linWeight 1 7 0 (shape F)).sum := by
      intro l; induction l with
      | nil => simp
      | cons a tl ih =>
        by_cases h : IsKeptFactor B_24K200 (toGen a)
        · simp [h, ← ih]; omega
        · simp [h, ← ih]; omega
    exact haux PR0_t1_rem
  have hP30_rem_w17 : (P8k30_t1_rem.map fun F => linWeight 1 7 0 (shape F)).sum ≤ 97 :=
    kept_p8k30_prod_w17_le B_8K30 rfl rfl rfl rfl P8k30_t1_rem
      (fun F hF => (h8K30_sp F (List.mem_of_mem_filter hF)).2.1)
      (h8K30_pw.filter _)
      (fun F hF => (h8K30_sp F (List.mem_of_mem_filter hF)).2.2.2)
  -- `TrueWeightLE ≤ 2B` for every `F ∈ PR0_t1_rem` (since `F ∣ Q_PR43`!)
  have hPR0_tw : ∀ F ∈ PR0_t1_rem, K1_13.TrueWeightLE F 2000000000 := fun F hF => by
    have hFm := List.mem_of_mem_filter hF
    have hsp := hPR0_sp F hFm
    have ht1 : 1 ≤ (shape F).t := (of_decide_eq_true (List.mem_filter.mp hF).2).1
    -- Pick a layer `r ≥ 1` where `Q_PR_r` exists in `B_PR0.U r` (`rgPR_raw` has `TrueWeightLE ≤ 540M`)!
    have hex_rPR : ∃ r ∈ Finset.Icc 1 11662, 0 < dPR r := by
      by_contra hno; push Not at hno
      have h0 : ∑ r ∈ Finset.Icc 1 11662, dPR r = 0 :=
        Finset.sum_eq_zero fun r hr => Nat.eq_zero_of_le_zero (hno r hr)
      have : 0 < pr714LayerNeed77 := by norm_num [pr714LayerNeed77]
      omega
    obtain ⟨rPR, hrPR, hdPR⟩ := hex_rPR
    let Qp := rgPR_raw rPR ⟨0, hdPR⟩
    have hQp0 : Qp ≠ 0 := fun h0 => (hrestPR rPR hrPR).1.ne_zero ⟨0, hdPR⟩ (by change toGen Qp = 0; rw [h0, map_zero])
    have hQp_tw : K1_13.TrueWeightLE Qp 2000000000 := by
      have h1 := trueWeight_of_genBankRow ((hrestPR rPR hrPR).2.1 ⟨0, hdPR⟩)
      intro m hm_s; exact (h1 m hm_s).trans ((Nat.add_le_add_right (Nat.sub_le _ _) _).trans (by norm_num [Koala6978.Jet4.Descent.pr714Cutoff77, Koala6978.Jet4.Descent.agreement6977, ExpandedPrimary6970.primaryBox]))
    have hdvd_gen : toGen F ∣ toGen Qp := (dvd_pow_self _ (by change rPR - 0 ≠ 0; have := (Finset.mem_Icc.mp hrPR).1; omega)).trans
      (hsp.2.2.2 rPR hrPR (toGen Qp) (Submodule.subset_span ⟨⟨0, hdPR⟩, rfl⟩))
    exact trueWeight_of_dvd_row4 hQp0 (dvd_row4_of_toGen_dvd hsp.1 ht1 hdvd_gen) hQp_tw
  have hPR0_rem_spec : ∀ F ∈ PR0_t1_rem, Irreducible F ∧ Irreducible (toGen F) ∧ 1 ≤ (shape F).t ∧
      (shape F).b ≤ 75 ∧ (shape F).j ≤ 10 ∧ K1_13.TrueWeightLE F 2000000000 := fun F hF => by
    have hFm := List.mem_of_mem_filter hF
    have hsp := hPR0_sp F hFm
    have ht1 : 1 ≤ (shape F).t := (of_decide_eq_true (List.mem_filter.mp hF).2).1
    have hp := isPers24B_of_kept_PR0 B_PR0 rfl rfl rfl rfl hsp.2.1 ht1 hsp.2.2.2
    unfold isPers24BShape2b at hp; simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    have hb_le : (shape F).b ≤ 75 := by
      have hw : linWeight 1 7 0 (shape F) ≤ 75 :=
        (List.le_sum_of_mem (List.mem_map_of_mem hF)).trans hPR0_rem_w17
      unfold linWeight at hw; omega
    exact ⟨hsp.1, hsp.2.1, ht1, hb_le, hp.1.2, hPR0_tw F hF⟩
  have hPR0_rem_sum_b : (PR0_t1_rem.map fun F => (shape F).b).sum ≤ 75 :=
    (list_map_b_le_w17 PR0_t1_rem).trans hPR0_rem_w17
  -- Step 4: Build `BadPairs` & `BadPairs_24` (`GlobalDim2Cont Γ s BadPairs_24 ≤ 4.000 T`)!
  obtain ⟨BadPairs, BadPairs_24, facs, hBP_sub, hfacs_sp, hPR_sep_bp, hBad_ok, hBad24_ok,
    hBP24_card, hfacs_dvd_cov, hfacs_sep, hBP_PR, hBP_univ⟩ :=
    build_BadPairs_24 hm Q_230 hQ230_ne0 hQ230_box hQ230_xdeg
      B_8K60 B_8K30 B_PR0 B_24K22_76 B_24K28 B_24K60
      rfl rfl rfl rfl (fun _ => rfl) rfl rfl (fun _ => rfl)
      (fun r _ i => rg8_raw r i) (fun _ _ => rfl)
      (fun r hr i => ⟨fun h0 => (hrest8 r hr).1.ne_zero i (by change toGen (rg8_raw r i) = 0; rw [h0, map_zero]),
        ((hrest8 r hr).2.1 i).1,
        fun m hm_s => (trueWeight_of_genBankRow ((hrest8 r hr).2.1 i) m hm_s).trans
          ((Nat.add_le_add_right (Nat.sub_le _ _) _).trans (by norm_num [Koala6978.Jet4.Row4Bank8000.cutoff8000, Koala6978.Jet4.Descent.agreement6977, primaryBox8000])),
        (hrest8 r hr).2.2 i⟩)
      rfl rfl (fun r _ i => rgPR_raw r i) (fun _ _ => rfl)
      (fun r hr i => ⟨fun h0 => (hrestPR r hr).1.ne_zero i (by change toGen (rgPR_raw r i) = 0; rw [h0, map_zero]),
        ((hrestPR r hr).2.1 i).1,
        fun m hm_s => (trueWeight_of_genBankRow ((hrestPR r hr).2.1 i) m hm_s).trans
          ((Nat.add_le_add_right (Nat.sub_le _ _) _).trans (by norm_num [Koala6978.Jet4.Descent.pr714Cutoff77, Koala6978.Jet4.Descent.agreement6977, ExpandedPrimary6970.primaryBox])),
        (hrestPR r hr).2.2 i⟩)
      rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl (fun _ => rfl) rfl
      rg24 hspan24 hrg24_props PR0_t1_rem hPR0_rem_spec hPR0_rem_sum_b
  -- Step 5: Remove `Γ_lead ∪ GlobalDim2Cont Γ s BadPairs_24` → `Γ_clean`!
  let Γ_g2 := GlobalDim2Cont Γ s BadPairs_24
  let Γ_clean := Γ \ (Γ_lead ∪ Γ_g2)
  have hclean_sub : Γ_clean ⊆ Γ := Finset.sdiff_subset
  have hclean_nlead : ∀ γ ∈ Γ_clean, γ ∈ Γ \ Γ_lead := fun γ hγ =>
    Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hγ).1, fun h => (Finset.mem_sdiff.mp hγ).2 (Finset.mem_union_left _ h)⟩
  have hclean_ng2_24 : ∀ γ ∈ Γ_clean, γ ∉ GlobalDim2Cont Γ s BadPairs_24 := fun γ hγ h =>
    (Finset.mem_sdiff.mp hγ).2 (Finset.mem_union_right _ h)
  have hclean_ng2 : ∀ γ ∈ Γ_clean, γ ∉ GlobalDim2Cont Γ s BadPairs := fun γ hγ h =>
    hclean_ng2_24 γ hγ (globalDim2Cont_mono hBP_sub h)
  -- Step 6: Peel `T1_row` (`T1 := T1_row.map toGen`) → `Γ₁` + `Γ_after_T1`!
  let T1 : List GenJets := T1_row.map toGen
  let Γ₁_row : Row 4 → Finset K := fun R => Γ_clean.filter fun γ => atJet R (extend (s γ)) = 0
  let Γ₁ : GenJets → Finset K := fun F =>
    if h : ∃ R ∈ T1_row, toGen R = F then Γ₁_row (Classical.choose h) else ∅
  have hT1_row_sp : ∀ R ∈ T1_row, Irreducible R ∧ Irreducible (toGen R) ∧
      isPers24BShape2b (shape R).b (shape R).j (shape R).t = true ∧ IsKeptFactor B_24K60 (toGen R) := fun R hR => by
    have hf := List.mem_filter.mp hR
    have hsp := h24K60_sp R hf.1
    exact ⟨hsp.1, hsp.2.1, of_decide_eq_true hf.2, hsp.2.2.2⟩
  have hT1_pw : T1.Pairwise (fun F₁ F₂ => ¬ Associated F₁ F₂) := List.pairwise_map.mpr (h24K60_pw.filter _)
  have hT1_ub : ∀ F ∈ T1,
      (Γ₁ F).card ≤ capW8000 (linWeight 1 5 9 (shape4 F)) * CAP_UNIT ∨
        ∃ kf : Fin 4, (Γ₁ F).card ≤ totalPrice78 kf (shape4 F).b (shape4 F).j (shape4 F).t := by
    intro F hF
    have hex : ∃ R ∈ T1_row, toGen R = F := List.mem_map.mp hF
    let R := Classical.choose hex
    have hR_sp := Classical.choose_spec hex
    have hΓ1_eq : Γ₁ F = Γ₁_row R := by dsimp only [Γ₁]; rw [dite_eq_left hex]
    rw [hΓ1_eq, ← hR_sp.2, shape4_toGen]
    have hsp := hT1_row_sp R hR_sp.1
    have hp := hsp.2.2.1
    unfold isPers24BShape2b at hp; simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    have hdvdV : ∀ r ∈ Finset.Icc 1 maxOrder24000, ∀ P ∈ V r,
        (toGen R) ^ (r - needL24K (shape R).b (shape R).j (shape R).t) ∣ P := fun r hr P hP => by
      by_cases hr60 : r + 1 ≤ 60
      · have h68 : 68 ≤ needL24K (shape R).b (shape R).j (shape R).t := by unfold needL24K; split_ifs <;> omega
        have h0 : r - needL24K (shape R).b (shape R).j (shape R).t = 0 := by omega
        rw [h0, pow_zero]; exact one_dvd P
      · by_cases hrmax : r + 1 ≤ maxOrder24000
        · have hr' : r + 1 ∈ Finset.Icc (B_24K60.shift + 1) B_24K60.maxOrder :=
            Finset.mem_Icc.mpr ⟨by change 60 + 1 ≤ r + 1; omega, hrmax⟩
          have hd := hsp.2.2.2 (r + 1) hr' P hP
          have h68 : 68 ≤ needL24K (shape R).b (shape R).j (shape R).t := by unfold needL24K; split_ifs <;> omega
          exact (pow_dvd_pow _ (by change r - needL24K _ _ _ ≤ r + 1 - 60; omega)).trans hd
        · have hbot : V r = ⊥ := by
            dsimp only [V, U24]; rw [ite_eq_right (by omega)]
          have hP0 : P = 0 := by simpa using (hbot ▸ hP : P ∈ (⊥ : Submodule GenericField GenJets))
          rw [hP0]; exact dvd_zero _
    obtain ⟨_, hR_tw, hR_on⟩ := hlead_spec R hsp.1 hsp.2.2.1 hdvdV
    have hsubR : Γ₁_row R ⊆ Γ := (Finset.filter_subset _ _).trans hclean_sub
    exact Or.inr (case2C_tw_totalPrice78 (hm.mono hsubR).to6978 R hsp.1 hp.1.1.1.1 hp.1.1.1.2 hR_tw
      (fun γ hγ => hR_on γ (hclean_nlead γ (Finset.mem_filter.mp hγ).1) (Finset.mem_filter.mp hγ).2)
      E (fun γ hγ => hE γ (hsubR hγ)))
  let Γ_after_T1 := Γ_clean \ T1.toFinset.biUnion Γ₁
  have haT1_sub : Γ_after_T1 ⊆ Γ_clean := Finset.sdiff_subset
  have hnot_T1_aT1 : ∀ γ ∈ Γ_after_T1, ∀ F : Row 4, Irreducible F → Irreducible (toGen F) →
      1 ≤ (shape F).t → isPers24BShape2b (shape F).b (shape F).j (shape F).t = true →
      IsKeptFactor B_24K60 (toGen F) → atJet F (extend (s γ)) ≠ 0 := by
    intro γ hγ F hF hFg ht1 hp hk60 h0
    obtain ⟨R, hR24, hass⟩ := h24K60_cov (toGen F) hFg hk60
    have hsh_eq : shape F = shape R := shape_eq_of_associated_toGen_anc hF.ne_zero (h24K60_sp R hR24).1.ne_zero hass
    have hRT1 : R ∈ T1_row := List.mem_filter.mpr ⟨hR24, decide_eq_true (hsh_eq ▸ hp)⟩
    have htoT1 : toGen R ∈ T1.toFinset := List.mem_toFinset.mpr (List.mem_map_of_mem hRT1)
    have hR0 : atJet R (extend (s γ)) = 0 := by
      have h1 : toGeneric F ∈ markIdeal (extend (s γ)) := K1_13_6_1.mem_markIdeal.mpr h0
      obtain ⟨u, hu⟩ := hass
      have h2 : toGeneric R = genToGeo (u : GenJets) * toGeneric F := by
        rw [← genToGeo_toGen, ← genToGeo_toGen, ← hu, map_mul, mul_comm]
      exact K1_13_6_1.mem_markIdeal.mp (h2 ▸ (markIdeal (extend (s γ))).mul_mem_left _ h1)
    have hγ_in : γ ∈ Γ₁ (toGen R) := by
      have hex : ∃ R' ∈ T1_row, toGen R' = toGen R := ⟨R, hRT1, rfl⟩
      dsimp only [Γ₁]; rw [dite_eq_left hex]
      have hch_eq : Classical.choose hex = R := toGen_injective (Classical.choose_spec hex).2
      rw [hch_eq]; exact Finset.mem_filter.mpr ⟨haT1_sub hγ, hR0⟩
    exact (Finset.mem_sdiff.mp hγ).2 (Finset.mem_biUnion.mpr ⟨toGen R, htoT1, hγ_in⟩)
  -- Step 7: Peel `PR0_fast` and `K_200` via `seq_peel_good2b`!
  let scard24 (F : Row 4) : ℕ := (shape F).b * (shape F).b + (shape F).b * 32160
  obtain ⟨Γ_after_pr0, Γ_bad_pr0, S_pr0, Γ₂_pr0, h_apr0_sub, h_bpr0_sub, _, h_apr0_ne,
      hSpr0_card, hbpr0_card, hdisj_pr0, hcov_pr0, hSpr0_sp⟩ :=
    seq_peel_good2b hm B_24K1 PR0_fast Γ_after_T1 (haT1_sub.trans hclean_sub)
      (fun F => 560000000000 * linWeight 1 7 0 (shape F)) scard24
      (fun F hF Γ_cur hcur hon => by
        have hFm := List.mem_of_mem_filter hF
        have hsp := hPR0_rem_spec F hFm
        have hnk200 : ¬ IsKeptFactor B_24K200 (toGen F) := of_decide_eq_true (List.mem_filter.mp hF).2
        have hkPR := (hPR0_sp F (List.mem_of_mem_filter hFm)).2.2.2
        obtain ⟨Γ_k, S_k, Γ₂_k, hksub, hSc, hcard, hd, hc, hSsp⟩ :=
          g230_dispatch_pr0_good2b hm (hcur.trans (haT1_sub.trans hclean_sub))
            B_PR0 B_24K200 B_24K1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
            rg24 hspan24 hrg24_props BadPairs hBad_ok (fun γ hγ => hclean_ng2 γ (haT1_sub (hcur hγ)))
            hsp.1 hsp.2.1 hsp.2.2.2.2.2 (hPR_sep_bp F hFm) hsp.2.2.1 hkPR hnk200 hon
        have hwl : linWeight 1 7 0 (shape F) = (shape F).b + 7 * (shape F).j := by unfold linWeight; simp
        refine ⟨Γ_k, S_k, Γ₂_k, hksub, hSc, hwl.symm ▸ hcard, hd, hc, fun W hW => ?_⟩
        have hWsp := hSsp W hW
        exact ⟨hWsp.1, hWsp.2.1, isKeptSurface_of_geoKept_univ B_24K1 (by change 32160 ^ 2 < K1.p; decide)
          (by change 1 * symCount24000 < layerNeed24000_6976; norm_num) hWsp.1 hWsp.2.1 hWsp.2.2.1,
          hWsp.2.2.2.1, hWsp.2.2.2.2.1, hWsp.2.2.2.2.2.1, hWsp.2.2.2.2.2.2⟩)
  obtain ⟨Γ_after_PR, Γ_bad_k200, S_k200, Γ₂_k200, h_aPR_sub, h_bk200_sub, _, h_aPR_ne,
      hSk200_card, hbk200_card, hdisj_k200, hcov_k200, hSk200_sp⟩ :=
    seq_peel_good2b hm B_24K1 K_200 Γ_after_pr0 (h_apr0_sub.trans (haT1_sub.trans hclean_sub))
      (fun F => 1430000000000 * linWeight 1 7 0 (shape F)) scard24
      (fun F hF Γ_cur hcur hon => by
        have hFm := List.mem_of_mem_filter hF
        have hsp := hPR0_rem_spec F hFm
        have hnk60 : ¬ IsKeptFactor B_24K60 (toGen F) := (of_decide_eq_true (List.mem_filter.mp hFm).2).2
        have hkPR := (hPR0_sp F (List.mem_of_mem_filter hFm)).2.2.2
        obtain ⟨Γ_k, S_k, Γ₂_k, hksub, hSc, hcard, hd, hc, hSsp⟩ :=
          g230_dispatch_k200_good2b hm (hcur.trans (h_apr0_sub.trans (haT1_sub.trans hclean_sub)))
            B_PR0 B_24K60 B_24K1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
            rg24 hspan24 hrg24_props BadPairs hBad_ok (fun γ hγ => hclean_ng2 γ (haT1_sub (h_apr0_sub (hcur hγ))))
            hsp.1 hsp.2.1 hsp.2.2.2.2.2 (hPR_sep_bp F hFm) hsp.2.2.1 hkPR hnk60 hon
        have hwl : linWeight 1 7 0 (shape F) = (shape F).b + 7 * (shape F).j := by unfold linWeight; simp
        refine ⟨Γ_k, S_k, Γ₂_k, hksub, hSc, hwl.symm ▸ hcard, hd, hc, fun W hW => ?_⟩
        have hWsp := hSsp W hW
        exact ⟨hWsp.1, hWsp.2.1, isKeptSurface_of_geoKept_univ B_24K1 (by change 32160 ^ 2 < K1.p; decide)
          (by change 1 * symCount24000 < layerNeed24000_6976; norm_num) hWsp.1 hWsp.2.1 hWsp.2.2.1,
          hWsp.2.2.2.1, hWsp.2.2.2.2.1, hWsp.2.2.2.2.2.1, hWsp.2.2.2.2.2.2⟩)
  -- Helper: `Γ_after_PR` avoids ALL `t ≥ 1` `IsKeptFactor B_PR0` factors!
  have hnot_PR_gen : ∀ γ ∈ Γ_after_PR, ∀ F_gen : GenJets, Irreducible F_gen → 1 ≤ (shape4 F_gen).t →
      IsKeptFactor B_PR0 F_gen → genToGeo F_gen ∉ markIdeal (extend (s γ)) := by
    intro γ hγ F_gen hFg ht1 hkPR hmem
    obtain ⟨F, hFPR, hass⟩ := hPR0_cov F_gen hFg hkPR
    have hFsp := hPR0_sp F hFPR
    have hF_t1 : 1 ≤ (shape F).t := by
      obtain ⟨u, hu⟩ := hass
      have hm := shape4_mul_eq (k := GenericField) hFg.ne_zero u.ne_zero
      rw [hu, shape4_toGen] at hm; omega
    have hF0 : atJet F (extend (s γ)) = 0 := by
      obtain ⟨u, hu⟩ := hass
      have h1 : toGeneric F = genToGeo (u : GenJets) * genToGeo F_gen := by
        rw [← genToGeo_toGen, ← hu, map_mul, mul_comm]
      exact K1_13_6_1.mem_markIdeal.mp (h1 ▸ (markIdeal (extend (s γ))).mul_mem_left _ hmem)
    by_cases hk60 : IsKeptFactor B_24K60 (toGen F)
    · exact hnot_T1_aT1 γ (h_apr0_sub (h_aPR_sub hγ)) F hFsp.1 hFsp.2.1 hF_t1
        (isPers24B_of_kept_PR0 B_PR0 rfl rfl rfl rfl hFsp.2.1 hF_t1 hFsp.2.2.2) hk60 hF0
    · have hFrem : F ∈ PR0_t1_rem := List.mem_filter.mpr ⟨hFPR, decide_eq_true ⟨hF_t1, hk60⟩⟩
      by_cases hk200 : IsKeptFactor B_24K200 (toGen F)
      · exact h_aPR_ne γ hγ F (List.mem_filter.mpr ⟨hFrem, decide_eq_true hk200⟩) hF0
      · exact h_apr0_ne γ (h_aPR_sub hγ) F (List.mem_filter.mpr ⟨hFrem, decide_eq_true hk200⟩) hF0
  have hnot_PR_row : ∀ γ ∈ Γ_after_PR, ∀ F : Row 4, Irreducible F → Irreducible (toGen F) →
      1 ≤ (shape F).t → IsKeptFactor B_PR0 (toGen F) → atJet F (extend (s γ)) ≠ 0 :=
    fun γ hγ F _ hFg ht1 hk h0 => hnot_PR_gen γ hγ (toGen F) hFg (by rwa [shape4_toGen]) hk
      (by rw [genToGeo_toGen]; exact K1_13_6_1.mem_markIdeal.mpr h0)
  -- Step 8: Peel `P8k30_t1_rem`, `P8k60_t1_only`, `P8k60_t0` via `seq_peel_simple`!
  obtain ⟨Γ_after_30, Γ_bad_p30, Γ_keep_p30, h_a30_sub, h_bp30_sub, h_kp30_sub, hcov_p30, h_a30_ne, hbp30_card, hkp30_spec⟩ :=
    seq_peel_simple (Γ_in := Γ_after_PR) (s := s) P8k30_t1_rem
      (fun γ => ∃ W : Ideal GeoJets, W.IsPrime ∧ W.height = 2 ∧ IsKeptSurface B_24K22_76 W ∧ W ≤ markIdeal (extend (s γ)))
      (fun F => 459000000000 * linWeight 1 7 0 (shape F))
      (fun F hF Γ_cur hcur hon => by
        have hFm := List.mem_of_mem_filter hF
        have hsp := h8K30_sp F hFm
        have hfc := of_decide_eq_true (List.mem_filter.mp hF).2
        obtain ⟨Γ_k, S_k, hksub, hcard, hSsp, hcovk⟩ := g230_dispatch_p30_to22 hm
          (hcur.trans (h_aPR_sub.trans (h_apr0_sub.trans (haT1_sub.trans hclean_sub))))
          B_PR0 B_8K30 B_24K22_76 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          hsp.1 hsp.2.1 hfc.1 hsp.2.2.2 hfc.2 hon
        have hwl : linWeight 1 7 0 (shape F) = (shape F).b + 7 * (shape F).j := by unfold linWeight; simp
        refine ⟨Γ_k, hksub, hwl.symm ▸ hcard, fun γ hγ => ?_⟩
        obtain ⟨W, hW, hWle⟩ := hcovk γ hγ
        have hWs := hSsp W hW
        exact ⟨W, hWs.1, hWs.2.1, isKeptSurface_of_geoKept_univ B_24K22_76 (by change 32160 ^ 2 < K1.p; decide)
          (by change 22 * symCount24000 < layerNeed24000_6976; norm_num) hWs.1 hWs.2.1 hWs.2.2, hWle⟩)
  obtain ⟨Γ_after_60t1, Γ_bad_p60t1, Γ_keep_p60t1, h_a60t1_sub, h_bp60t1_sub, h_kp60t1_sub, hcov_p60t1,
      h_a60t1_ne, hbp60t1_card, hkp60t1_spec⟩ :=
    seq_peel_simple (Γ_in := Γ_after_30) (s := s) P8k60_t1_only
      (fun γ => ∃ W : Ideal GeoJets, W.IsPrime ∧ W.height = 2 ∧ IsKeptSurface B_8K30 W ∧ W ≤ markIdeal (extend (s γ)))
      (fun F => 248000000000 * linWeight 1 7 0 (shape F))
      (fun F hF Γ_cur hcur hon => by
        have hFm := List.mem_of_mem_filter hF
        have hsp := h8K60_sp F hFm
        have hfc := of_decide_eq_true (List.mem_filter.mp hF).2
        by_cases hkPR : IsKeptFactor B_PR0 (toGen F)
        · have hemp : Γ_cur = ∅ := Finset.eq_empty_of_forall_notMem fun γ hγ =>
            hnot_PR_row γ (h_a30_sub (hcur hγ)) F hsp.1 hsp.2.1 hfc.1 hkPR (hon γ hγ)
          refine ⟨∅, Finset.empty_subset _, by simp [hemp], fun _ h => absurd h (Finset.notMem_empty _)⟩
        · obtain ⟨Γ_k, S_k, hksub, hcard, hSsp, hcovk⟩ := g230_dispatch_p8k60 hm
            (hcur.trans (h_a30_sub.trans (h_aPR_sub.trans (h_apr0_sub.trans (haT1_sub.trans hclean_sub)))))
            B_PR0 B_8K60 B_8K30 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
            hsp.1 hsp.2.1 hfc.1 hsp.2.2.2 hkPR hon
          have hwl : linWeight 1 7 0 (shape F) = (shape F).b + 7 * (shape F).j := by unfold linWeight; simp
          refine ⟨Γ_k, hksub, hcard.trans (by rw [hwl]; exact Nat.mul_le_mul_right _ (by decide)), fun γ hγ => ?_⟩
          obtain ⟨W, hW, hWle⟩ := hcovk γ hγ
          have hWs := hSsp W hW
          exact ⟨W, hWs.1, hWs.2.1, isKeptSurface_of_geoKept_univ B_8K30 (by change 10667 ^ 2 < K1.p; decide)
            (by change 30 * symCount8000 < layerNeed8000; norm_num) hWs.1 hWs.2.1 hWs.2.2, hWle⟩)
  obtain ⟨Γ_after_peel, Γ_bad_p60t0, Γ_keep_p60t0, h_apeel_sub, h_bp60t0_sub, h_kp60t0_sub, hcov_p60t0,
      h_apeel_ne, hbp60t0_card, hkp60t0_spec⟩ :=
    seq_peel_simple (Γ_in := Γ_after_60t1) (s := s) P8k60_t0
      (fun γ => ∃ W : Ideal GeoJets, W.IsPrime ∧ W.height = 2 ∧ IsKeptSurface B_8K30 W ∧ W ≤ markIdeal (extend (s γ)))
      (fun F => 248000000000 * linWeight 1 7 0 (shape F))
      (fun F hF Γ_cur hcur hon => by
        have hFm := List.mem_of_mem_filter hF
        have hsp := h8K60_sp F hFm
        have ht0 : (shape F).t = 0 := of_decide_eq_true (List.mem_filter.mp hF).2
        have hcur_Γ : Γ_cur ⊆ Γ := hcur.trans (h_a60t1_sub.trans (h_a30_sub.trans
          (h_aPR_sub.trans (h_apr0_sub.trans (haT1_sub.trans hclean_sub)))))
        have hw146 : linWeight 1 7 0 (shape F) ≤ 146 := by
          have h1 := (kept_p8k60_factor_shape B_8K60 rfl rfl rfl rfl hsp.2.1.ne_zero
            (by rw [shape4_toGen]; exact hsp.2.2.1) hsp.2.2.2).1
          rwa [shape4_toGen] at h1
        have hwl : linWeight 1 7 0 (shape F) = (shape F).b + 7 * (shape F).j := by unfold linWeight; simp
        have hFb_le : (shape F).b ≤ 146 := by rw [hwl] at hw146; omega
        have hFj_le : (shape F).j ≤ 20 := by rw [hwl] at hw146; omega
        by_cases hd2 : F.degreeOf 2 = 0
        · have h30 := row2_factor_bound_77 hm hcur_Γ hsp.1 hsp.2.1 ht0 hd2 (by rw [hwl] at hw146; omega) hon
          refine ⟨∅, Finset.empty_subset _, ?_, fun _ h => absurd h (Finset.notMem_empty _)⟩
          rw [Finset.sdiff_empty]
          exact h30.trans (by rw [hwl]; exact Nat.mul_le_mul_right _ (by decide))
        · obtain ⟨Γ_k, hksub, hcard, hcovk⟩ := row3_R1_bound_77 hm hcur_Γ B_8K30 rfl rfl rfl
            hsp.1 hsp.2.1 ht0 (by omega) (by rw [hwl] at hw146; omega) hon
          refine ⟨Γ_k, hksub, hcard.trans (by rw [hwl]; exact Nat.mul_le_mul_right _ (by decide)), fun γ hγ => ?_⟩
          obtain ⟨W, hW1, hW2, hW3, hWle⟩ := hcovk γ hγ
          exact ⟨W, hW1, hW2, isKeptSurface_of_geoKept_univ B_8K30 (by change 10667 ^ 2 < K1.p; decide)
            (by change 30 * symCount8000 < layerNeed8000; norm_num) hW1 hW2 hW3, hWle⟩)
  -- Helper: `Γ_after_30` avoids ALL `t ≥ 1` `IsKeptFactor B_8K30` factors; `Γ_after_peel` avoids ALL `IsKeptFactor B_8K60` factors!
  have hnot_30_a30 : ∀ γ ∈ Γ_after_30, ∀ F : Row 4, Irreducible F → Irreducible (toGen F) →
      1 ≤ (shape F).t → IsKeptFactor B_8K30 (toGen F) → atJet F (extend (s γ)) ≠ 0 := by
    intro γ hγ F hF hFg ht1 hk30 h0
    by_cases hkPR : IsKeptFactor B_PR0 (toGen F)
    · exact hnot_PR_row γ (h_a30_sub hγ) F hF hFg ht1 hkPR h0
    · obtain ⟨G, hG30, hass⟩ := h8K30_cov (toGen F) hFg hk30
      have hG_t1 : 1 ≤ (shape G).t := by
        obtain ⟨u, hu⟩ := hass
        have hm := shape4_mul_eq (k := GenericField) hFg.ne_zero u.ne_zero
        rw [hu, shape4_toGen, shape4_toGen] at hm; omega
      have hG_nkPR : ¬ IsKeptFactor B_PR0 (toGen G) := fun hk => hkPR fun r hr P hP =>
        (pow_dvd_pow_of_dvd hass.dvd _).trans (hk r hr P hP)
      have hG0 : atJet G (extend (s γ)) = 0 := by
        obtain ⟨u, hu⟩ := hass
        have h1 : toGeneric G = genToGeo (u : GenJets) * toGeneric F := by
          rw [← genToGeo_toGen, ← genToGeo_toGen, ← hu, map_mul, mul_comm]
        exact K1_13_6_1.mem_markIdeal.mp (h1 ▸ (markIdeal (extend (s γ))).mul_mem_left _ (K1_13_6_1.mem_markIdeal.mpr h0))
      exact h_a30_ne γ hγ G (List.mem_filter.mpr ⟨hG30, decide_eq_true ⟨hG_t1, hG_nkPR⟩⟩) hG0
  have hnot_60_apeel : ∀ F_gen : GenJets, Irreducible F_gen → IsKeptFactor B_8K60 F_gen →
      ∀ γ ∈ Γ_after_peel, genToGeo F_gen ∉ markIdeal (extend (s γ)) := by
    intro F_gen hFg hk60 γ hγ hmem
    obtain ⟨G, hG60, hass⟩ := h8K60_cov F_gen hFg hk60
    have hGsp := h8K60_sp G hG60
    have hG0 : atJet G (extend (s γ)) = 0 := by
      obtain ⟨u, hu⟩ := hass
      have h1 : toGeneric G = genToGeo (u : GenJets) * genToGeo F_gen := by
        rw [← genToGeo_toGen, ← hu, map_mul, mul_comm]
      exact K1_13_6_1.mem_markIdeal.mp (h1 ▸ (markIdeal (extend (s γ))).mul_mem_left _ hmem)
    by_cases ht0 : (shape G).t = 0
    · exact h_apeel_ne γ hγ G (List.mem_filter.mpr ⟨hG60, decide_eq_true ht0⟩) hG0
    · have ht1 : 1 ≤ (shape G).t := by omega
      by_cases hk30 : IsKeptFactor B_8K30 (toGen G)
      · exact hnot_30_a30 γ (h_a60t1_sub (h_apeel_sub hγ)) G hGsp.1 hGsp.2.1 ht1 hk30 hG0
      · exact h_a60t1_ne γ (h_apeel_sub hγ) G (List.mem_filter.mpr ⟨hG60, decide_eq_true ⟨ht1, hk30⟩⟩) hG0
  -- Step 9: Build `G230` & `P8k30` Finset partitions for `Anchor66`, `R1`, `R2`, `R3`!
  let G230_t1 : List (Row 4) := All_230.filter fun F => decide (1 ≤ (shape F).t)
  let G230_p : Finset (Row 4) := (G230_t1.filter fun F =>
    decide (isPers24BShape2b (shape F).b (shape F).j (shape F).t = true)).toFinset
  let G230_np : Finset (Row 4) := (G230_t1.filter fun F =>
    decide (isPers24BShape2b (shape F).b (shape F).j (shape F).t = false)).toFinset
  let P60_G230 : Finset (Row 4) := (G230_t1.filter fun F =>
    decide (IsKeptFactor B_8K60 (toGen F) ∧ ¬ IsKeptFactor B_8K30 (toGen F))).toFinset
  let G230_p_30 : Finset (Row 4) := (G230_t1.filter fun F =>
    decide (IsKeptFactor B_8K30 (toGen F) ∧ isPers24BShape2b (shape F).b (shape F).j (shape F).t = true)).toFinset
  let P30_G230_np : Finset (Row 4) := (G230_t1.filter fun F =>
    decide (IsKeptFactor B_8K30 (toGen F) ∧ isPers24BShape2b (shape F).b (shape F).j (shape F).t = false)).toFinset
  let P30_nonG230_l : List (Row 4) := All_8K30.filter fun F =>
    decide (1 ≤ (shape F).t ∧ ¬ IsKeptFactor B_230 (toGen F) ∧
      isPers24BShape2b (shape F).b (shape F).j (shape F).t = true)
  let P30_nonG230 : Finset (Row 4) := P30_nonG230_l.toFinset
  have hsh_eq_ass_anc : ∀ {A B : Row 4}, A ≠ 0 → B ≠ 0 → Associated (toGen A) (toGen B) → shape A = shape B :=
    fun hA0 hB0 hass => shape_eq_of_associated_toGen_anc hA0 hB0 hass
  have hkept_ass_anc : ∀ {B : Bank4Data Γ s} {A C : Row 4}, Associated (toGen A) (toGen C) →
      IsKeptFactor B (toGen A) → IsKeptFactor B (toGen C) := fun hass hk r hr P hP =>
    (pow_dvd_pow_of_dvd hass.symm.dvd _).trans (hk r hr P hP)
  -- Step 10: Split `Γ_after_peel` into `Γ_anc66` + `Γ_60`, then `Γ_R1` + `Γ_30`, then `Γ_R2` + `Γ_24K22`!
  let Γ_anc66 := Γ_after_peel.filter fun γ =>
    ¬ ∃ ZP : Ideal GeoJets, ZP.IsPrime ∧ ZP.height ≤ 2 ∧ IsGeoKeptSurface B_8K60 ZP ∧ ZP ≤ markIdeal (extend (s γ))
  let Γ_60 := Γ_after_peel \ Γ_anc66
  have hanc66_sub_Γ : Γ_anc66 ⊆ Γ := (Finset.filter_subset _ _).trans (h_apeel_sub.trans
    (h_a60t1_sub.trans (h_a30_sub.trans (h_aPR_sub.trans (h_apr0_sub.trans (haT1_sub.trans hclean_sub))))))
  have hanc66_card : Γ_anc66.card ≤ 79750000000000 +
      26000000000 * (∑ G ∈ G230_p, linWeight 1 7 0 (shape G)) +
      125000000000 * (∑ G ∈ G230_np, linWeight 1 7 0 (shape G)) := by
    have h := anchor66_bound_76 hm hanc66_sub_Γ B_230 B_PR0 B_8K60 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      Q_PR43 hQPR0 hQPRbox hQPRord G230_p G230_np
      (pairwise_not_assoc_forall ((h230_pw.filter _).filter _))
      (pairwise_not_assoc_forall ((h230_pw.filter _).filter _))
      (fun G hG => by
        have hf1 := List.mem_filter.mp (List.mem_toFinset.mp hG)
        have hf2 := List.mem_filter.mp hf1.1
        have hsp := h230_sp G hf2.1
        exact ⟨hsp.1, hsp.2.1, of_decide_eq_true hf2.2, of_decide_eq_true hf1.2⟩)
      (fun G hG => by
        have hf1 := List.mem_filter.mp (List.mem_toFinset.mp hG)
        have hf2 := List.mem_filter.mp hf1.1
        have hsp := h230_sp G hf2.1
        exact ⟨hsp.1, hsp.2.1, of_decide_eq_true hf2.2, of_decide_eq_true hf1.2, hsp.2.2.2⟩)
      (fun F hF hFg ht1 hk230 => by
        obtain ⟨G, hG230, hass⟩ := h230_cov (toGen F) hFg hk230
        have hsh := hsh_eq_ass_anc hF.ne_zero (h230_sp G hG230).1.ne_zero hass
        have hGt1 : G ∈ G230_t1 := List.mem_filter.mpr ⟨hG230, decide_eq_true (hsh ▸ ht1)⟩
        cases hp : isPers24BShape2b (shape G).b (shape G).j (shape G).t
        · exact Or.inr ⟨G, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hGt1, decide_eq_true hp⟩), hass⟩
        · exact Or.inl ⟨G, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hGt1, decide_eq_true hp⟩), hass⟩)
      (fun F_gen hFg hk60 γ hγ => hnot_60_apeel F_gen hFg hk60 γ (Finset.filter_subset _ _ hγ))
      (fun F_gen hFg ht1 hkPR γ hγ => hnot_PR_gen γ (h_a30_sub (h_a60t1_sub (h_apeel_sub (Finset.filter_subset _ _ hγ)))) F_gen hFg ht1 hkPR)
      (fun ZP hZp hZht hgeo γ hγ hle => (Finset.mem_filter.mp hγ).2 ⟨ZP, hZp, hZht, hgeo, hle⟩)
    simpa only [linWeight, one_mul, zero_mul, add_zero] using h
  -- `R1`: split `Γ_60` into `Γ_R1` + `Γ_30_from60`!
  let Γ_R1 := Γ_60.filter fun γ =>
    ¬ ∃ W : Ideal GeoJets, W.IsPrime ∧ W.height = 2 ∧ IsKeptSurface B_8K30 W ∧ W ≤ markIdeal (extend (s γ))
  let Γ_30_from60 := Γ_60 \ Γ_R1
  have hR1_sub_apeel : Γ_R1 ⊆ Γ_after_peel := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hR1_sub_Γ : Γ_R1 ⊆ Γ := hR1_sub_apeel.trans (h_apeel_sub.trans
    (h_a60t1_sub.trans (h_a30_sub.trans (h_aPR_sub.trans (h_apr0_sub.trans (haT1_sub.trans hclean_sub))))))
  have hR1_ZP : ∀ γ ∈ Γ_R1, ∃ ZP : Ideal GeoJets, ZP.IsPrime ∧ ZP.height = 2 ∧
      IsKeptSurface B_8K60 ZP ∧ ¬ IsKeptSurface B_8K30 ZP ∧ ZP ≤ markIdeal (extend (s γ)) := by
    intro γ hγ
    have h60 := Finset.mem_sdiff.mp (Finset.filter_subset _ _ hγ)
    have hex : ∃ ZP : Ideal GeoJets, ZP.IsPrime ∧ ZP.height ≤ 2 ∧ IsGeoKeptSurface B_8K60 ZP ∧ ZP ≤ markIdeal (extend (s γ)) := by
      by_contra hno; exact h60.2 (Finset.mem_filter.mpr ⟨h60.1, hno⟩)
    obtain ⟨ZP, hZp, hZht, hgeo, hZle⟩ := hex
    have hex_r60 : ∃ r₀ ∈ Finset.Icc (B_8K60.shift + 1) B_8K60.maxOrder, 0 < B_8K60.d r₀ := by
      by_contra hno; push Not at hno
      have hsplit : Finset.Icc 1 B_8K60.maxOrder ⊆ Finset.Icc 1 60 ∪ Finset.Icc 61 B_8K60.maxOrder := by
        intro r hr; simp only [Finset.mem_Icc, Finset.mem_union] at hr ⊢; omega
      have hle1 : ∑ r ∈ Finset.Icc 1 B_8K60.maxOrder, B_8K60.d r ≤
          (∑ r ∈ Finset.Icc 1 60, B_8K60.d r) + ∑ r ∈ Finset.Icc 61 B_8K60.maxOrder, B_8K60.d r := by
        calc _ ≤ ∑ r ∈ Finset.Icc 1 60 ∪ Finset.Icc 61 B_8K60.maxOrder, B_8K60.d r := Finset.sum_le_sum_of_subset hsplit
          _ ≤ _ := by have := Finset.sum_union_inter (s₁ := Finset.Icc 1 60) (s₂ := Finset.Icc 61 B_8K60.maxOrder) (f := B_8K60.d); omega
      have hhi0 : ∑ r ∈ Finset.Icc 61 B_8K60.maxOrder, B_8K60.d r = 0 :=
        Finset.sum_eq_zero fun r hr => Nat.eq_zero_of_le_zero (hno r hr)
      have hlo : ∑ r ∈ Finset.Icc 1 60, B_8K60.d r ≤ 60 * symCount8000 := by
        calc _ ≤ ∑ _ ∈ Finset.Icc 1 60, symCount8000 := Finset.sum_le_sum fun r _ => B_8K60.hd_le r
          _ = 60 * symCount8000 := by rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
      have hsum : layerNeed8000 ≤ ∑ r ∈ Finset.Icc 1 B_8K60.maxOrder, B_8K60.d r := B_8K60.hsum
      have hlt : 60 * symCount8000 < layerNeed8000 := by norm_num
      omega
    rcases isKeptSurface_of_geoKept_of_box B_8K60 (by change 10667 ^ 2 < K1.p; decide) hex_r60 hZp hZht hgeo with
      ⟨F_gen, hFg, hkF, hFZ⟩ | ⟨hht2, hk60⟩
    · exact absurd (hZle hFZ) (hnot_60_apeel F_gen hFg hkF γ h60.1)
    · exact ⟨ZP, hZp, hht2, hk60, fun hk30 => (Finset.mem_filter.mp hγ).2 ⟨ZP, hZp, hht2, hk30, hZle⟩, hZle⟩
  let pickR1 (γ : K) : Ideal GeoJets := if h : γ ∈ Γ_R1 then Classical.choose (hR1_ZP γ h) else ⊥
  let T_R1 : Finset (Ideal GeoJets) := Γ_R1.image pickR1
  let K_fac : List (Row 4) := P8k60_t0 ++ P8k60_t1_only
  have hK_pw : K_fac.Pairwise (fun A B => ¬ Associated (toGen A) (toGen B)) := by
    refine List.pairwise_append.mpr ⟨h8K60_pw.filter _, h8K60_pw.filter _, fun a ha b hb hass => ?_⟩
    have h1 := of_decide_eq_true (List.mem_filter.mp ha).2
    have h2 := (of_decide_eq_true (List.mem_filter.mp hb).2).1
    have hsh := hsh_eq_ass_anc (h8K60_sp a (List.mem_of_mem_filter ha)).1.ne_zero
      (h8K60_sp b (List.mem_of_mem_filter hb)).1.ne_zero hass
    rw [hsh] at h1; omega
  have hfacs_cov_R1 : ∀ F : Row 4, Irreducible F → Irreducible (toGen F) → 1 ≤ (shape F).t → F ∣ Q_230 →
      ∃ F₀ ∈ facs, Associated (toGen F) (toGen F₀) ∧ (F₀, separant F₀) ∈ BadPairs ∧
        (F₀, separant F₀) ∈ BadPairs_24 ∧ K1_13.TrueWeightLE (separant F₀) 2000000000 := by
    intro F hF hFg ht1 hdvd
    have hb1 : 1 ≤ (shape F).b := by
      have h3 := shape4_three_t_le_j (toGen F); have hj := shape4_j_le_two_b_add_t (toGen F)
      rw [shape4_toGen] at h3 hj; omega
    obtain ⟨F₀, hF₀, hass⟩ := hfacs_dvd_cov F hF hFg hb1 hdvd
    have hsh := hsh_eq_ass_anc hF.ne_zero (hfacs_sp F₀ hF₀).1.ne_zero hass
    obtain ⟨hbp, htw⟩ := hfacs_sep F₀ hF₀ (hsh ▸ ht1)
    exact ⟨F₀, hF₀, hass, hbp, hBP_sub hbp, htw⟩
  have hPR_pair_anc : ∀ F : Row 4, Irreducible F → Irreducible (toGen F) → 1 ≤ (shape F).t →
      IsKeptFactor B_230 (toGen F) → ¬ IsKeptFactor B_PR0 (toGen F) →
      ∃ F₀ Q_PR : Row 4, Associated (toGen F) (toGen F₀) ∧ Irreducible F₀ ∧ ¬ F₀ ∣ Q_PR ∧
        (F₀, separant F₀) ∈ BadPairs ∧ (F₀, Q_PR) ∈ BadPairs ∧ (shape Q_PR).b ≤ 4024 ∧ (shape Q_PR).j ≤ 1679 ∧
        ∀ γ ∈ Γ, atJet (separant F₀) (extend (s γ)) ≠ 0 → OrderAt Q_PR (extend (s γ)) 1 := by
    intro F hF hFg ht1 hk230 hnkPR
    have hb1 : 1 ≤ (shape F).b := by
      have h3 := shape4_three_t_le_j (toGen F); have hj := shape4_j_le_two_b_add_t (toGen F)
      rw [shape4_toGen] at h3 hj; omega
    have hFdvd : F ∣ Q_230 := dvd_row4_of_toGen_dvd hF ht1
      ((dvd_pow_self _ (by change r230 - 0 ≠ 0; have := (Finset.mem_Icc.mp hr230).1; omega)).trans
        (hk230 r230 hr230 (toGen Q_230) (Submodule.subset_span ⟨⟨0, hdr230⟩, rfl⟩)))
    obtain ⟨F₀, hF₀, hass⟩ := hfacs_dvd_cov F hF hFg hb1 hFdvd
    have hF₀_sp := hfacs_sp F₀ hF₀
    have hsh := hsh_eq_ass_anc hF.ne_zero hF₀_sp.1.ne_zero hass
    have hnkPR₀ : ¬ IsKeptFactor B_PR0 (toGen F₀) := fun hk => hnkPR (hkept_ass_anc hass.symm hk)
    obtain ⟨hsep, Q₁, hndvd, hQbox, hQmem, hQord⟩ := hBP_PR F₀ hF₀ (hsh ▸ ht1) hnkPR₀
    exact ⟨F₀, Q₁, hass, hF₀_sp.1, hndvd, hsep, hQmem, hQbox.1, hQbox.2.1, hQord⟩
  have hR1_card : Γ_R1.card + 248000000000 * (K_fac.map fun F => linWeight 1 7 0 (shape F)).sum ≤
      141732000000000 + 33000000000 * ∑ G ∈ G230_np, linWeight 1 7 0 (shape G) := by
    refine rung1_dispatch_76 hm hR1_sub_Γ B_230 B_PR0 B_8K60 B_8K30
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hQ230_ne0 hQ230_box hQ230_on BadPairs facs hBad_ok hfacs_sp
      (fun F hF hFg ht1 hd => by obtain ⟨F₀, h1, h2, h3, _, _⟩ := hfacs_cov_R1 F hF hFg ht1 hd; exact ⟨F₀, h1, h2, h3⟩)
      (fun γ hγ => hclean_ng2 γ (haT1_sub (h_apr0_sub (h_aPR_sub (h_a30_sub (h_a60t1_sub (h_apeel_sub (hR1_sub_apeel hγ))))))))
      K_fac
      (fun F hF => by
        rcases List.mem_append.mp hF with h1 | h2
        · have h := h8K60_sp F (List.mem_of_mem_filter h1); exact ⟨h.1, h.2.1⟩
        · have h := h8K60_sp F (List.mem_of_mem_filter h2); exact ⟨h.1, h.2.1⟩)
      hK_pw
      (fun F hF => by
        rcases List.mem_append.mp hF with h1 | h2
        · exact (h8K60_sp F (List.mem_of_mem_filter h1)).2.2.2
        · exact (h8K60_sp F (List.mem_of_mem_filter h2)).2.2.2)
      (fun γ hγ F hF => by
        rcases List.mem_append.mp hF with h1 | h2
        · exact h_apeel_ne γ (hR1_sub_apeel hγ) F h1
        · exact h_a60t1_ne γ (h_apeel_sub (hR1_sub_apeel hγ)) F h2)
      (fun γ hγ => hnot_PR_row γ (h_a30_sub (h_a60t1_sub (h_apeel_sub (hR1_sub_apeel hγ)))))
      G230_np
      (fun F hF hFg ht1 hk230 hnp => by
        obtain ⟨G, hG230, hass⟩ := h230_cov (toGen F) hFg hk230
        have hsh := hsh_eq_ass_anc hF.ne_zero (h230_sp G hG230).1.ne_zero hass
        exact ⟨G, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hG230, decide_eq_true (hsh ▸ ht1)⟩,
          decide_eq_true (hsh ▸ hnp)⟩), hass⟩)
      T_R1
      (fun ZP hZP => by
        obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hZP
        have hsp : (pickR1 γ).IsPrime ∧ (pickR1 γ).height = 2 ∧ IsKeptSurface B_8K60 (pickR1 γ) ∧
            ¬ IsKeptSurface B_8K30 (pickR1 γ) ∧ pickR1 γ ≤ markIdeal (extend (s γ)) := by
          dsimp only [pickR1]; rw [dite_eq_left hγ]; exact Classical.choose_spec (hR1_ZP γ hγ)
        refine ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, fun hQZ g hg hsep hinv => ?_⟩
        exact (hBP_univ _ hsp.1 hsp.2.1 hQZ g hg hsep hinv).1 hsp.2.2.1 fun F hF ht1 hk60 hFZ =>
          hnot_60_apeel (toGen F) (irred_toGen_of_irred_row4 (hfacs_sp F hF).1 (hfacs_sp F hF).2.1) hk60
            γ (hR1_sub_apeel hγ) (by rw [genToGeo_toGen]; exact hsp.2.2.2.2 hFZ))
      (fun γ hγ => ⟨pickR1 γ, Finset.mem_image_of_mem _ hγ, by dsimp only [pickR1]; rw [dite_eq_left hγ]; exact (Classical.choose_spec (hR1_ZP γ hγ)).2.2.2.2⟩)
      (fun γ hγ W hWp hWht hk30 hWle => (Finset.mem_filter.mp hγ).2 ⟨W, hWp, hWht, hk30, hWle⟩)
  -- `R2`: combine `Γ_30 := Γ_30_from60 ∪ Γ_keep_p60t1 ∪ Γ_keep_p60t0`, split into `Γ_R2` + `Γ_22_from30`!
  let Γ_30 : Finset K := Γ_30_from60 ∪ Γ_keep_p60t1 ∪ Γ_keep_p60t0
  have h30_sub_a30 : Γ_30 ⊆ Γ_after_30 := Finset.union_subset
    (Finset.union_subset (Finset.sdiff_subset.trans (Finset.sdiff_subset.trans (h_apeel_sub.trans h_a60t1_sub))) h_kp60t1_sub)
    (h_kp60t0_sub.trans h_a60t1_sub)
  have h30_cov_W : ∀ γ ∈ Γ_30, ∃ ZP : Ideal GeoJets, ZP.IsPrime ∧ ZP.height = 2 ∧
      IsKeptSurface B_8K30 ZP ∧ ZP ≤ markIdeal (extend (s γ)) := by
    intro γ hγ
    rcases Finset.mem_union.mp hγ with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · have hd := Finset.mem_sdiff.mp h1
        by_contra hno; exact hd.2 (Finset.mem_filter.mpr ⟨hd.1, hno⟩)
      · exact hkp60t1_spec γ h2
    · exact hkp60t0_spec γ h3
  let Γ_R2 := Γ_30.filter fun γ =>
    ¬ ∃ W : Ideal GeoJets, W.IsPrime ∧ W.height = 2 ∧ IsKeptSurface B_24K22_76 W ∧ W ≤ markIdeal (extend (s γ))
  let Γ_22_from30 := Γ_30 \ Γ_R2
  have hR2_sub_a30 : Γ_R2 ⊆ Γ_after_30 := (Finset.filter_subset _ _).trans h30_sub_a30
  have hR2_sub_Γ : Γ_R2 ⊆ Γ := hR2_sub_a30.trans (h_a30_sub.trans (h_aPR_sub.trans (h_apr0_sub.trans (haT1_sub.trans hclean_sub))))
  let pickR2 (γ : K) : Ideal GeoJets := if h : γ ∈ Γ_R2 then Classical.choose (h30_cov_W γ (Finset.filter_subset _ _ h)) else ⊥
  let T_R2 : Finset (Ideal GeoJets) := Γ_R2.image pickR2
  have hR2_card : Γ_R2.card + 438000000000 * (P8k30_t1_rem.map fun F => linWeight 1 7 0 (shape F)).sum ≤
      167754000000000 + 121000000000 * ∑ G ∈ P60_G230, linWeight 1 7 0 (shape G) := by
    refine rung2_dispatch_76 hm hR2_sub_Γ B_230 B_PR0 B_8K0 B_8K60 B_8K30 B_24K22_76
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hQ230_ne0 hQ230_box hQ230_on BadPairs facs hBad_ok hfacs_sp
      (fun F hF hFg ht1 hd => by obtain ⟨F₀, h1, h2, h3, _, _⟩ := hfacs_cov_R1 F hF hFg ht1 hd; exact ⟨F₀, h1, h2, h3⟩)
      (fun F hF hFg ht1 hk230 hnkPR => by
        obtain ⟨F₀, Q₁, h1, h2, _, _, h3, h4, h5, h6⟩ := hPR_pair_anc F hF hFg ht1 hk230 hnkPR
        exact ⟨F₀, Q₁, h1, h2, h3, h4, h5, h6⟩)
      (fun γ hγ => hclean_ng2 γ (haT1_sub (h_apr0_sub (h_aPR_sub (h_a30_sub (hR2_sub_a30 hγ))))))
      P8k30_t1_rem
      (fun F hF => let h := h8K30_sp F (List.mem_of_mem_filter hF); ⟨h.1, h.2.1⟩)
      (h8K30_pw.filter _)
      (fun F hF => (h8K30_sp F (List.mem_of_mem_filter hF)).2.2.2)
      (fun γ hγ => h_a30_ne γ (hR2_sub_a30 hγ))
      (fun γ hγ => hnot_PR_row γ (h_a30_sub (hR2_sub_a30 hγ)))
      (fun γ hγ => hnot_30_a30 γ (hR2_sub_a30 hγ))
      P60_G230
      (fun F hF hFg ht1 hk230 hk60 _ hnk30 => by
        obtain ⟨G, hG230, hass⟩ := h230_cov (toGen F) hFg hk230
        have hsh := hsh_eq_ass_anc hF.ne_zero (h230_sp G hG230).1.ne_zero hass
        have hG60 : IsKeptFactor B_8K60 (toGen G) := hkept_ass_anc hass hk60
        have hGnk30 : ¬ IsKeptFactor B_8K30 (toGen G) := fun h => hnk30 (hkept_ass_anc hass.symm h)
        exact ⟨G, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hG230, decide_eq_true (hsh ▸ ht1)⟩,
          decide_eq_true ⟨hG60, hGnk30⟩⟩), hass⟩)
      T_R2
      (fun ZP hZP => by
        obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hZP
        have hsp : (pickR2 γ).IsPrime ∧ (pickR2 γ).height = 2 ∧ IsKeptSurface B_8K30 (pickR2 γ) ∧
            pickR2 γ ≤ markIdeal (extend (s γ)) := by
          dsimp only [pickR2]; rw [dite_eq_left hγ]; exact Classical.choose_spec (h30_cov_W γ (Finset.filter_subset _ _ hγ))
        have hnk22 : ¬ IsKeptSurface B_24K22_76 (pickR2 γ) := fun hk22 =>
          (Finset.mem_filter.mp hγ).2 ⟨pickR2 γ, hsp.1, hsp.2.1, hk22, hsp.2.2.2⟩
        refine ⟨hsp.1, hsp.2.1, hsp.2.2.1, hnk22, fun hQZ g hg hsep hinv => ?_⟩
        exact (hBP_univ _ hsp.1 hsp.2.1 hQZ g hg hsep hinv).2.1 hsp.2.2.1 fun F hF ht1 hk30 hFZ =>
          hnot_30_a30 γ (hR2_sub_a30 hγ) F (hfacs_sp F hF).1 (irred_toGen_of_irred_row4 (hfacs_sp F hF).1 (hfacs_sp F hF).2.1)
            ht1 hk30 (K1_13_6_1.mem_markIdeal.mp (hsp.2.2.2 hFZ)))
      (fun γ hγ => ⟨pickR2 γ, Finset.mem_image_of_mem _ hγ, by
        dsimp only [pickR2]; rw [dite_eq_left hγ]; exact (Classical.choose_spec (h30_cov_W γ (Finset.filter_subset _ _ hγ))).2.2.2⟩)
      (fun γ hγ W hWp hWht hk22 hWle => (Finset.mem_filter.mp hγ).2 ⟨W, hWp, hWht, hk22, hWle⟩)
  -- `R3`: combine `Γ_24K22 := Γ_22_from30 ∪ Γ_keep_p30` and run `rung3_dispatch_76`!
  let Γ_24K22 : Finset K := Γ_22_from30 ∪ Γ_keep_p30
  have h22_sub_aPR : Γ_24K22 ⊆ Γ_after_PR :=
    Finset.union_subset (Finset.sdiff_subset.trans (h30_sub_a30.trans h_a30_sub)) h_kp30_sub
  have h22_sub_Γ : Γ_24K22 ⊆ Γ := h22_sub_aPR.trans (h_aPR_sub.trans (h_apr0_sub.trans (haT1_sub.trans hclean_sub)))
  have hK200_w80 : (K_200.map fun F => linWeight 1 7 0 (shape F)).sum ≤ 80 := by omega
  obtain ⟨Γ_bad_r3, S_r3_raw, Γ₂_r3, hbr3_sub, hSr3_card, hbr3_card, hdisj_r3, hcov_r3, hSr3_sp⟩ :=
    rung3_dispatch_76 hm h22_sub_Γ
      B_230 B_PR0 B_8K0 B_8K30 B_24K0 B_24K22_76 B_24K60 B_24K200 B_24K1
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl rfl (fun _ => rfl) rfl rfl rfl rfl rfl (fun _ => rfl) rfl
      hQ230_box hQ230_on BadPairs facs hBad_ok BadPairs_24 hBad24_ok hfacs_sp hfacs_cov_R1 hPR_pair_anc
      (fun γ hγ => hclean_ng2 γ (haT1_sub (h_apr0_sub (h_aPR_sub (h22_sub_aPR hγ)))))
      (fun γ hγ => hclean_ng2_24 γ (haT1_sub (h_apr0_sub (h_aPR_sub (h22_sub_aPR hγ)))))
      (fun W hWp hWht hk30 hkPR hQZ ⟨γ, hγ, hWle⟩ g hg hsep hinv =>
        (hBP_univ W hWp hWht hQZ g hg hsep hinv).2.2.1 hk30 hkPR fun F hF ht1 _ hkFPR hFZ =>
          hnot_PR_row γ (h22_sub_aPR hγ) F (hfacs_sp F hF).1 (irred_toGen_of_irred_row4 (hfacs_sp F hF).1 (hfacs_sp F hF).2.1)
            ht1 hkFPR (K1_13_6_1.mem_markIdeal.mp (hWle hFZ)))
      (fun W hWp hWht hk22 hQZ ⟨γ, hγ, hWle⟩ g hg hsep hinv =>
        (hBP_univ W hWp hWht hQZ g hg hsep hinv).2.2.2 hk22 fun F hF ht1 hp hk60 hFZ =>
          hnot_T1_aT1 γ (h_apr0_sub (h_aPR_sub (h22_sub_aPR hγ))) F (hfacs_sp F hF).1
            (irred_toGen_of_irred_row4 (hfacs_sp F hF).1 (hfacs_sp F hF).2.1) ht1 hp hk60
            (K1_13_6_1.mem_markIdeal.mp (hWle hFZ)))
      K_200
      (fun F hF => let h := hPR0_rem_spec F (List.mem_of_mem_filter hF); ⟨h.1, h.2.1⟩)
      ((hPR0_pw.filter _).filter _)
      (fun F hF => of_decide_eq_true (List.mem_filter.mp hF).2)
      hK200_w80
      (fun γ hγ => h_aPR_ne γ (h22_sub_aPR hγ))
      (fun γ hγ => hnot_T1_aT1 γ (h_apr0_sub (h_aPR_sub (h22_sub_aPR hγ))))
      (fun γ hγ => hnot_PR_row γ (h22_sub_aPR hγ))
      G230_p_30 P30_G230_np P30_nonG230
      (fun F hF hFg ht1 hk230 hk30 hp => by
        obtain ⟨G, hG230, hass⟩ := h230_cov (toGen F) hFg hk230
        have hsh := hsh_eq_ass_anc hF.ne_zero (h230_sp G hG230).1.ne_zero hass
        exact ⟨G, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hG230, decide_eq_true (hsh ▸ ht1)⟩,
          decide_eq_true ⟨hkept_ass_anc hass hk30, hsh ▸ hp⟩⟩), hass⟩)
      (fun F hF hFg ht1 hk230 hk30 hnp => by
        obtain ⟨G, hG230, hass⟩ := h230_cov (toGen F) hFg hk230
        have hsh := hsh_eq_ass_anc hF.ne_zero (h230_sp G hG230).1.ne_zero hass
        exact ⟨G, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hG230, decide_eq_true (hsh ▸ ht1)⟩,
          decide_eq_true ⟨hkept_ass_anc hass hk30, hsh ▸ hnp⟩⟩), hass⟩)
      (fun F hF hFg ht1 hnk230 hk30 hp => by
        obtain ⟨G, hG30, hass⟩ := h8K30_cov (toGen F) hFg hk30
        have hsh := hsh_eq_ass_anc hF.ne_zero (h8K30_sp G hG30).1.ne_zero hass
        have hnk230G : ¬ IsKeptFactor B_230 (toGen G) := fun h => hnk230 (hkept_ass_anc hass.symm h)
        exact ⟨G, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hG30, decide_eq_true ⟨hsh ▸ ht1, hnk230G, hsh ▸ hp⟩⟩), hass⟩)
      (fun γ hγ => by
        rcases Finset.mem_union.mp hγ with h1 | h2
        · have hd := Finset.mem_sdiff.mp h1
          by_contra hno; exact hd.2 (Finset.mem_filter.mpr ⟨hd.1, hno⟩)
        · exact hkp30_spec γ h2)
  -- Step 11: Assemble pairwise-disjoint `(S_all, Γ₂_all)` & filter `T2 := S_all.filter (2 ≤ (Γ₂_all ·).card)`!
  let S_r3 := S_r3_raw.filter fun W => (Γ₂_r3 W).Nonempty
  have hdisj_Spr0_k200 : Disjoint S_pr0 S_k200 := by
    rw [Finset.disjoint_left]; intro W hW1 hW2
    obtain ⟨F, hF, hFW⟩ := (hSpr0_sp W hW1).2.2.2.1
    obtain ⟨γ, hγ⟩ := (hSk200_sp W hW2).2.2.2.2.1
    have hγ_apr0 : γ ∈ Γ_after_pr0 := Finset.sdiff_subset ((hSk200_sp W hW2).2.2.2.2.2.1 hγ)
    exact h_apr0_ne γ hγ_apr0 F hF (K1_13_6_1.mem_markIdeal.mp ((hSk200_sp W hW2).2.2.2.2.2.2.1 γ hγ hFW))
  have hdisj_Spr0_r3 : Disjoint S_pr0 S_r3 := by
    rw [Finset.disjoint_left]; intro W hW1 hW2
    obtain ⟨F, hF, hFW⟩ := (hSpr0_sp W hW1).2.2.2.1
    obtain ⟨γ, hγ⟩ := (Finset.mem_filter.mp hW2).2
    have hWraw := (Finset.mem_filter.mp hW2).1
    have hγ_apr0 : γ ∈ Γ_after_pr0 := h_aPR_sub (h22_sub_aPR (Finset.sdiff_subset ((hSr3_sp W hWraw).2.2.2.2.1 hγ)))
    exact h_apr0_ne γ hγ_apr0 F hF (K1_13_6_1.mem_markIdeal.mp ((hSr3_sp W hWraw).2.2.2.2.2.1 γ hγ hFW))
  have hdisj_Sk200_r3 : Disjoint S_k200 S_r3 := by
    rw [Finset.disjoint_left]; intro W hW1 hW2
    obtain ⟨F, hF, hFW⟩ := (hSk200_sp W hW1).2.2.2.1
    obtain ⟨γ, hγ⟩ := (Finset.mem_filter.mp hW2).2
    have hWraw := (Finset.mem_filter.mp hW2).1
    have hγ_aPR : γ ∈ Γ_after_PR := h22_sub_aPR (Finset.sdiff_subset ((hSr3_sp W hWraw).2.2.2.2.1 hγ))
    exact h_aPR_ne γ hγ_aPR F hF (K1_13_6_1.mem_markIdeal.mp ((hSr3_sp W hWraw).2.2.2.2.2.1 γ hγ hFW))
  let S_all : Finset (Ideal GeoJets) := S_pr0 ∪ S_k200 ∪ S_r3
  let Γ₂_all : Ideal GeoJets → Finset K := fun W =>
    if W ∈ S_pr0 then Γ₂_pr0 W else if W ∈ S_k200 then Γ₂_k200 W else Γ₂_r3 W
  have hdisj_all : (S_all : Set (Ideal GeoJets)).PairwiseDisjoint Γ₂_all := by
    have hD12 : Disjoint (Γ_after_T1 \ (Γ_after_pr0 ∪ Γ_bad_pr0)) (Γ_after_pr0 \ (Γ_after_PR ∪ Γ_bad_k200)) :=
      Finset.disjoint_left.mpr fun γ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_left _ (Finset.sdiff_subset h2))
    have hD13 : Disjoint (Γ_after_T1 \ (Γ_after_pr0 ∪ Γ_bad_pr0)) (Γ_24K22 \ Γ_bad_r3) :=
      Finset.disjoint_left.mpr fun γ h1 h2 =>
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_left _ (h_aPR_sub (h22_sub_aPR (Finset.sdiff_subset h2))))
    have hD23 : Disjoint (Γ_after_pr0 \ (Γ_after_PR ∪ Γ_bad_k200)) (Γ_24K22 \ Γ_bad_r3) :=
      Finset.disjoint_left.mpr fun γ h1 h2 =>
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_left _ (h22_sub_aPR (Finset.sdiff_subset h2)))
    intro W₁ h1 W₂ h2 hne
    change Disjoint (Γ₂_all W₁) (Γ₂_all W₂)
    dsimp only [Γ₂_all]
    by_cases a1 : W₁ ∈ S_pr0 <;> by_cases a2 : W₂ ∈ S_pr0
    · rw [ite_eq_left a1, ite_eq_left a2]; exact hdisj_pr0 a1 a2 hne
    · rw [ite_eq_left a1, ite_eq_right a2]
      by_cases b2 : W₂ ∈ S_k200
      · rw [ite_eq_left b2]; exact hD12.mono (hSpr0_sp W₁ a1).2.2.2.2.2.1 (hSk200_sp W₂ b2).2.2.2.2.2.1
      · rw [ite_eq_right b2]
        have c2 : W₂ ∈ S_r3 := by
          rcases Finset.mem_union.mp h2 with h2' | h2'
          · rcases Finset.mem_union.mp h2' with h | h; exact (a2 h).elim; exact (b2 h).elim
          · exact h2'
        exact hD13.mono (hSpr0_sp W₁ a1).2.2.2.2.2.1 (hSr3_sp W₂ (Finset.mem_filter.mp c2).1).2.2.2.2.1
    · rw [ite_eq_right a1, ite_eq_left a2]
      by_cases b1 : W₁ ∈ S_k200
      · rw [ite_eq_left b1]; exact hD12.symm.mono (hSk200_sp W₁ b1).2.2.2.2.2.1 (hSpr0_sp W₂ a2).2.2.2.2.2.1
      · rw [ite_eq_right b1]
        have c1 : W₁ ∈ S_r3 := by
          rcases Finset.mem_union.mp h1 with h1' | h1'
          · rcases Finset.mem_union.mp h1' with h | h; exact (a1 h).elim; exact (b1 h).elim
          · exact h1'
        exact hD13.symm.mono (hSr3_sp W₁ (Finset.mem_filter.mp c1).1).2.2.2.2.1 (hSpr0_sp W₂ a2).2.2.2.2.2.1
    · rw [ite_eq_right a1, ite_eq_right a2]
      by_cases b1 : W₁ ∈ S_k200 <;> by_cases b2 : W₂ ∈ S_k200
      · rw [ite_eq_left b1, ite_eq_left b2]; exact hdisj_k200 b1 b2 hne
      · rw [ite_eq_left b1, ite_eq_right b2]
        have c2 : W₂ ∈ S_r3 := by
          rcases Finset.mem_union.mp h2 with h2' | h2'
          · rcases Finset.mem_union.mp h2' with h | h; exact (a2 h).elim; exact (b2 h).elim
          · exact h2'
        exact hD23.mono (hSk200_sp W₁ b1).2.2.2.2.2.1 (hSr3_sp W₂ (Finset.mem_filter.mp c2).1).2.2.2.2.1
      · rw [ite_eq_right b1, ite_eq_left b2]
        have c1 : W₁ ∈ S_r3 := by
          rcases Finset.mem_union.mp h1 with h1' | h1'
          · rcases Finset.mem_union.mp h1' with h | h; exact (a1 h).elim; exact (b1 h).elim
          · exact h1'
        exact hD23.symm.mono (hSr3_sp W₁ (Finset.mem_filter.mp c1).1).2.2.2.2.1 (hSk200_sp W₂ b2).2.2.2.2.2.1
      · rw [ite_eq_right b1, ite_eq_right b2]
        have c1 : W₁ ∈ S_r3 := by
          rcases Finset.mem_union.mp h1 with h1' | h1'
          · rcases Finset.mem_union.mp h1' with h | h; exact (a1 h).elim; exact (b1 h).elim
          · exact h1'
        have c2 : W₂ ∈ S_r3 := by
          rcases Finset.mem_union.mp h2 with h2' | h2'
          · rcases Finset.mem_union.mp h2' with h | h; exact (a2 h).elim; exact (b2 h).elim
          · exact h2'
        exact hdisj_r3 (Finset.mem_filter.mp c1).1 (Finset.mem_filter.mp c2).1 hne
  have hSall_sp : ∀ W ∈ S_all, W.IsPrime ∧ W.height = 2 ∧ IsKeptSurface B_24K1 W ∧
      Γ₂_all W ⊆ Γ_after_T1 ∧ (∀ γ ∈ Γ₂_all W, W ≤ markIdeal (extend (s γ))) ∧
      (2 ≤ (Γ₂_all W).card → Nonempty (GoodSurface2b hm W (Γ₂_all W))) := by
    intro W hW
    by_cases h1 : W ∈ S_pr0
    · have h := hSpr0_sp W h1; dsimp only [Γ₂_all]; rw [ite_eq_left h1]
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.1.trans Finset.sdiff_subset, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
    · by_cases h2 : W ∈ S_k200
      · have h := hSk200_sp W h2; dsimp only [Γ₂_all]; rw [ite_eq_right h1, ite_eq_left h2]
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.1.trans (Finset.sdiff_subset.trans h_apr0_sub), h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
      · have h3 : W ∈ S_r3 := by
          rcases Finset.mem_union.mp hW with h' | h'
          · rcases Finset.mem_union.mp h' with h | h; exact (h1 h).elim; exact (h2 h).elim
          · exact h'
        have h := hSr3_sp W (Finset.mem_filter.mp h3).1; dsimp only [Γ₂_all]; rw [ite_eq_right h1, ite_eq_right h2]
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1.trans (Finset.sdiff_subset.trans (h22_sub_aPR.trans (h_aPR_sub.trans h_apr0_sub))),
          h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  let T2 : Finset (Ideal GeoJets) := S_all.filter fun W => 2 ≤ (Γ₂_all W).card
  let Γ_one : Finset K := (S_all \ T2).biUnion Γ₂_all
  have hSall_card : S_all.card ≤ 1000000000 := by
    have h1 := (Finset.card_union_le (S_pr0 ∪ S_k200) S_r3).trans (Nat.add_le_add
      ((Finset.card_union_le S_pr0 S_k200).trans (Nat.add_le_add hSpr0_card hSk200_card))
      ((Finset.card_le_card (Finset.filter_subset _ _)).trans hSr3_card))
    have hsc_le : ∀ l : List (Row 4), (∀ F ∈ l, (shape F).b ≤ 75) →
        (l.map scard24).sum ≤ 32235 * (l.map fun F => (shape F).b).sum := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hb; rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.mul_add]
        have ha := hb a List.mem_cons_self
        have h1a : scard24 a ≤ 32235 * (shape a).b := by
          dsimp only [scard24]; have : (shape a).b * (shape a).b ≤ (shape a).b * 75 := Nat.mul_le_mul_left _ ha; omega
        exact Nat.add_le_add h1a (ih fun x hx => hb x (List.mem_cons_of_mem _ hx))
    have hb_pr0 : (PR0_fast.map fun F => (shape F).b).sum ≤ 75 := by
      have hle := list_map_b_le_w17 PR0_fast; omega
    have hb_k200 : (K_200.map fun F => (shape F).b).sum ≤ 75 := by
      have hle := list_map_b_le_w17 K_200; omega
    have hsc1 := (hsc_le PR0_fast fun F hF => (hPR0_rem_spec F (List.mem_of_mem_filter hF)).2.2.2.1).trans
      (Nat.mul_le_mul_left _ hb_pr0)
    have hsc2 := (hsc_le K_200 fun F hF => (hPR0_rem_spec F (List.mem_of_mem_filter hF)).2.2.2.1).trans
      (Nat.mul_le_mul_left _ hb_k200)
    change S_all.card ≤ _ at h1; omega
  have hΓone_card : Γ_one.card ≤ 1000000000 := by
    calc Γ_one.card ≤ ∑ W ∈ S_all \ T2, (Γ₂_all W).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ S_all \ T2, 1 := Finset.sum_le_sum fun W hW => by
          have h := (Finset.mem_sdiff.mp hW).2; by_contra hgt; exact h (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hW).1, by omega⟩)
      _ = (S_all \ T2).card := by simp
      _ ≤ S_all.card := Finset.card_le_card Finset.sdiff_subset
      _ ≤ 1000000000 := hSall_card
  -- Step 12: Assemble `Γ_anc` and prove `Γ_anc.card ≤ 1,238,000,000,000,000`!
  let Γ_anc : Finset K :=
    Γ_lead ∪ Γ_g2 ∪ Γ_bad_pr0 ∪ Γ_bad_k200 ∪ Γ_bad_p30 ∪ Γ_bad_p60t1 ∪ Γ_bad_p60t0 ∪
    Γ_anc66 ∪ Γ_R1 ∪ Γ_R2 ∪ Γ_bad_r3 ∪ Γ_one
  -- Linear combination bound on `G230` + `P8k30` Finsets (`≤ 92.021 T`):
  have hG230_P30_bound :
      26000000000 * (∑ G ∈ G230_p, linWeight 1 7 0 (shape G)) +
      158000000000 * (∑ G ∈ G230_np, linWeight 1 7 0 (shape G)) +
      121000000000 * (∑ G ∈ P60_G230, linWeight 1 7 0 (shape G)) +
      290000000000 * (∑ G ∈ G230_p_30, linWeight 1 7 0 (shape G)) +
      155000000000 * (∑ G ∈ P30_G230_np, linWeight 1 7 0 (shape G)) +
      290000000000 * (∑ G ∈ P30_nonG230, linWeight 1 7 0 (shape G)) ≤ 92021000000000 := by
    let wF : Row 4 → ℕ := fun G => linWeight 1 7 0 (shape G)
    let G_all : Finset (Row 4) := G230_t1.toFinset
    let G_30 : Finset (Row 4) := G_all.filter fun G => IsKeptFactor B_8K30 (toGen G)
    have hnd230 : G230_t1.Nodup := (h230_pw.filter _).imp (by intro a b h he; exact h (he ▸ Associated.refl _))
    have hGall_le : ∑ G ∈ G_all, wF G ≤ 229 := by
      rw [sum_toFinset_eq_list_map_sum_of_nodup hnd230]
      exact kept_g230_prod_w17_le B_230 rfl rfl rfl rfl G230_t1
        (fun F hF => (h230_sp F (List.mem_of_mem_filter hF)).2.1) (h230_pw.filter _)
        (fun F hF => of_decide_eq_true (List.mem_filter.mp hF).2)
        (fun F hF => (h230_sp F (List.mem_of_mem_filter hF)).2.2.2)
    have hG30_P30_le : (∑ G ∈ G_30, wF G) + (∑ G ∈ P30_nonG230, wF G) ≤ 97 := by
      let l1 : List (Row 4) := G230_t1.filter fun F => decide (IsKeptFactor B_8K30 (toGen F))
      have hpw_comb : (l1 ++ P30_nonG230_l).Pairwise (fun A B => ¬ Associated (toGen A) (toGen B)) := by
        refine List.pairwise_append.mpr ⟨(h230_pw.filter _).filter _, h8K30_pw.filter _, fun a ha b hb hass => ?_⟩
        have ha230 := (h230_sp a (List.mem_of_mem_filter (List.mem_of_mem_filter ha))).2.2.2
        have hbn230 := (of_decide_eq_true (List.mem_filter.mp hb).2).2.1
        exact hbn230 (hkept_ass_anc hass ha230)
      have h97 := kept_p8k30_prod_w17_le B_8K30 rfl rfl rfl rfl (l1 ++ P30_nonG230_l)
        (fun F hF => by rcases List.mem_append.mp hF with h | h
                        · exact (h230_sp F (List.mem_of_mem_filter (List.mem_of_mem_filter h))).2.1
                        · exact (h8K30_sp F (List.mem_of_mem_filter h)).2.1)
        hpw_comb
        (fun F hF => by rcases List.mem_append.mp hF with h | h
                        · exact of_decide_eq_true (List.mem_filter.mp h).2
                        · exact (h8K30_sp F (List.mem_of_mem_filter h)).2.2.2)
      rw [List.map_append, List.sum_append] at h97
      have hnd1 : l1.Nodup := ((h230_pw.filter _).filter _).imp (by intro a b h he; exact h (he ▸ Associated.refl _))
      have hnd2 : P30_nonG230_l.Nodup := (h8K30_pw.filter _).imp (by intro a b h he; exact h (he ▸ Associated.refl _))
      have heq1 : l1.toFinset = G_30 := by ext x; simp [l1, G_30, G_all]
      rw [← sum_toFinset_eq_list_map_sum_of_nodup hnd1, heq1] at h97
      rw [← sum_toFinset_eq_list_map_sum_of_nodup hnd2] at h97
      exact h97
    have hEq_p : G230_p = G_all.filter (fun G => isPers24BShape2b (shape G).b (shape G).j (shape G).t = true) := by
      ext x; simp [G230_p, G_all]
    have hEq_np : G230_np = G_all.filter (fun G => isPers24BShape2b (shape G).b (shape G).j (shape G).t = false) := by
      ext x; simp [G230_np, G_all]
    have hEq_p60 : P60_G230 = G_all.filter (fun G => IsKeptFactor B_8K60 (toGen G) ∧ ¬ IsKeptFactor B_8K30 (toGen G)) := by
      ext x; simp [P60_G230, G_all]
    have hEq_p30 : G230_p_30 = G_all.filter (fun G => IsKeptFactor B_8K30 (toGen G) ∧ isPers24BShape2b (shape G).b (shape G).j (shape G).t = true) := by
      ext x; simp [G230_p_30, G_all]
    have hEq_np30 : P30_G230_np = G_all.filter (fun G => IsKeptFactor B_8K30 (toGen G) ∧ isPers24BShape2b (shape G).b (shape G).j (shape G).t = false) := by
      ext x; simp [P30_G230_np, G_all]
    have hpt :
        26000000000 * (∑ G ∈ G230_p, wF G) + 158000000000 * (∑ G ∈ G230_np, wF G) +
        121000000000 * (∑ G ∈ P60_G230, wF G) + 290000000000 * (∑ G ∈ G230_p_30, wF G) +
        155000000000 * (∑ G ∈ P30_G230_np, wF G) ≤
        290000000000 * (∑ G ∈ G_30, wF G) + 279000000000 * (∑ G ∈ G_all, wF G) := by
      rw [hEq_p, hEq_np, hEq_p60, hEq_p30, hEq_np30,
        Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
        Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun G _ => ?_
      by_cases h30 : IsKeptFactor B_8K30 (toGen G) <;>
        cases hp : isPers24BShape2b (shape G).b (shape G).j (shape G).t <;>
        by_cases h60 : IsKeptFactor B_8K60 (toGen G) <;>
        simp only [h30, h60, not_true_eq_false, not_false_eq_true, and_self, and_false, false_and,
          Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mul_zero, add_zero, zero_add] <;> omega
    have hmul97 := Nat.mul_le_mul_left 290000000000 hG30_P30_le
    have hmul229 := Nat.mul_le_mul_left 279000000000 hGall_le
    have hnum : 290000000000 * 97 + 279000000000 * 229 = 92021000000000 := by norm_num
    change 26000000000 * (∑ G ∈ G230_p, wF G) + 158000000000 * (∑ G ∈ G230_np, wF G) +
      121000000000 * (∑ G ∈ P60_G230, wF G) + 290000000000 * (∑ G ∈ G230_p_30, wF G) +
      155000000000 * (∑ G ∈ P30_G230_np, wF G) + 290000000000 * (∑ G ∈ P30_nonG230, wF G) ≤ 92021000000000
    omega
  have hAnc_card : Γ_anc.card ≤ 1238000000000000 := by
    have hu1 : Γ_anc.card ≤ Γ_lead.card + Γ_g2.card + Γ_bad_pr0.card + Γ_bad_k200.card +
        Γ_bad_p30.card + Γ_bad_p60t1.card + Γ_bad_p60t0.card + Γ_anc66.card +
        Γ_R1.card + Γ_R2.card + Γ_bad_r3.card + Γ_one.card := by
      have c1 := Finset.card_union_le (Γ_lead ∪ Γ_g2 ∪ Γ_bad_pr0 ∪ Γ_bad_k200 ∪ Γ_bad_p30 ∪ Γ_bad_p60t1 ∪ Γ_bad_p60t0 ∪ Γ_anc66 ∪ Γ_R1 ∪ Γ_R2 ∪ Γ_bad_r3) Γ_one
      have c2 := Finset.card_union_le (Γ_lead ∪ Γ_g2 ∪ Γ_bad_pr0 ∪ Γ_bad_k200 ∪ Γ_bad_p30 ∪ Γ_bad_p60t1 ∪ Γ_bad_p60t0 ∪ Γ_anc66 ∪ Γ_R1 ∪ Γ_R2) Γ_bad_r3
      have c3 := Finset.card_union_le (Γ_lead ∪ Γ_g2 ∪ Γ_bad_pr0 ∪ Γ_bad_k200 ∪ Γ_bad_p30 ∪ Γ_bad_p60t1 ∪ Γ_bad_p60t0 ∪ Γ_anc66 ∪ Γ_R1) Γ_R2
      have c4 := Finset.card_union_le (Γ_lead ∪ Γ_g2 ∪ Γ_bad_pr0 ∪ Γ_bad_k200 ∪ Γ_bad_p30 ∪ Γ_bad_p60t1 ∪ Γ_bad_p60t0 ∪ Γ_anc66) Γ_R1
      have c5 := Finset.card_union_le (Γ_lead ∪ Γ_g2 ∪ Γ_bad_pr0 ∪ Γ_bad_k200 ∪ Γ_bad_p30 ∪ Γ_bad_p60t1 ∪ Γ_bad_p60t0) Γ_anc66
      have c6 := Finset.card_union_le (Γ_lead ∪ Γ_g2 ∪ Γ_bad_pr0 ∪ Γ_bad_k200 ∪ Γ_bad_p30 ∪ Γ_bad_p60t1) Γ_bad_p60t0
      have c7 := Finset.card_union_le (Γ_lead ∪ Γ_g2 ∪ Γ_bad_pr0 ∪ Γ_bad_k200 ∪ Γ_bad_p30) Γ_bad_p60t1
      have c8 := Finset.card_union_le (Γ_lead ∪ Γ_g2 ∪ Γ_bad_pr0 ∪ Γ_bad_k200) Γ_bad_p30
      have c9 := Finset.card_union_le (Γ_lead ∪ Γ_g2 ∪ Γ_bad_pr0) Γ_bad_k200
      have c10 := Finset.card_union_le (Γ_lead ∪ Γ_g2) Γ_bad_pr0
      have c11 := Finset.card_union_le Γ_lead Γ_g2
      change (Γ_lead ∪ Γ_g2 ∪ Γ_bad_pr0 ∪ Γ_bad_k200 ∪ Γ_bad_p30 ∪ Γ_bad_p60t1 ∪ Γ_bad_p60t0 ∪ Γ_anc66 ∪ Γ_R1 ∪ Γ_R2 ∪ Γ_bad_r3 ∪ Γ_one).card ≤ _
      omega
    have hmul_sum : ∀ (c : ℕ) (l : List (Row 4)),
        (l.map fun F => c * linWeight 1 7 0 (shape F)).sum = c * (l.map fun F => linWeight 1 7 0 (shape F)).sum := by
      intro c l; induction l with
      | nil => simp
      | cons a tl ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]
    rw [hmul_sum] at hbpr0_card hbk200_card hbp30_card hbp60t1_card hbp60t0_card
    have hKfac_eq : (K_fac.map fun F => linWeight 1 7 0 (shape F)).sum =
        (P8k60_t0.map fun F => linWeight 1 7 0 (shape F)).sum +
        (P8k60_t1_only.map fun F => linWeight 1 7 0 (shape F)).sum := by
      dsimp only [K_fac]; rw [List.map_append, List.sum_append]
    have hpr_net : 560000000000 * (PR0_fast.map fun F => linWeight 1 7 0 (shape F)).sum +
        250000000000 * (K_200.map fun F => linWeight 1 7 0 (shape F)).sum ≤ 42000000000000 := by
      have : 560000000000 * 75 = 42000000000000 := by norm_num
      omega
    have hp30_net : 21000000000 * (P8k30_t1_rem.map fun F => linWeight 1 7 0 (shape F)).sum ≤ 2037000000000 := by
      have : 21000000000 * 97 = 2037000000000 := by norm_num
      omega
    have hg2_c : Γ_g2.card ≤ 4010000000000 := hBP24_card
    omega
  -- Coverage: `Γ ⊆ Γ_anc ∪ T1.toFinset.biUnion Γ₁ ∪ T2.biUnion Γ₂_all`!
  have hcov_all : Γ ⊆ Γ_anc ∪ T1.toFinset.biUnion Γ₁ ∪ T2.biUnion Γ₂_all := by
    intro γ hγ
    have hmem_T2_or_one : ∀ γ' ∈ S_all.biUnion Γ₂_all, γ' ∈ Γ_anc ∪ T1.toFinset.biUnion Γ₁ ∪ T2.biUnion Γ₂_all := by
      intro γ' hγ'
      obtain ⟨W, hW, hγW⟩ := Finset.mem_biUnion.mp hγ'
      by_cases hWT2 : W ∈ T2
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨W, hWT2, hγW⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨W, Finset.mem_sdiff.mpr ⟨hW, hWT2⟩, hγW⟩)))
    by_cases hL : γ ∈ Γ_lead ∪ Γ_g2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by
        rcases Finset.mem_union.mp hL with h1 | h2
        · simp [Γ_anc, h1]
        · simp [Γ_anc, h2]))
    have hcl : γ ∈ Γ_clean := Finset.mem_sdiff.mpr ⟨hγ, hL⟩
    by_cases hT1 : γ ∈ T1.toFinset.biUnion Γ₁
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hT1)
    have haT1 : γ ∈ Γ_after_T1 := Finset.mem_sdiff.mpr ⟨hcl, hT1⟩
    by_cases hbpr0 : γ ∈ Γ_bad_pr0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [Γ_anc, hbpr0]))
    by_cases hapr0 : γ ∈ Γ_after_pr0
    · by_cases hbk200 : γ ∈ Γ_bad_k200
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [Γ_anc, hbk200]))
      by_cases haPR : γ ∈ Γ_after_PR
      · have hfrom_22 : γ ∈ Γ_24K22 → γ ∈ Γ_anc ∪ T1.toFinset.biUnion Γ₁ ∪ T2.biUnion Γ₂_all := fun h22 => by
          by_cases hbr3 : γ ∈ Γ_bad_r3
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [Γ_anc, hbr3]))
          · have hm : γ ∈ S_r3_raw.biUnion Γ₂_r3 := hcov_r3 ▸ Finset.mem_sdiff.mpr ⟨h22, hbr3⟩
            obtain ⟨W, hW, hγW⟩ := Finset.mem_biUnion.mp hm
            have hW3 : W ∈ S_r3 := Finset.mem_filter.mpr ⟨hW, ⟨γ, hγW⟩⟩
            have hW_all : W ∈ S_all := Finset.mem_union_right _ hW3
            have hG2 : Γ₂_all W = Γ₂_r3 W := by
              dsimp only [Γ₂_all]
              rw [ite_eq_right (Finset.disjoint_right.mp hdisj_Spr0_r3 hW3),
                ite_eq_right (Finset.disjoint_right.mp hdisj_Sk200_r3 hW3)]
            exact hmem_T2_or_one γ (Finset.mem_biUnion.mpr ⟨W, hW_all, hG2 ▸ hγW⟩)
        have hfrom_30 : γ ∈ Γ_30 → γ ∈ Γ_anc ∪ T1.toFinset.biUnion Γ₁ ∪ T2.biUnion Γ₂_all := fun h30 => by
          by_cases hR2 : γ ∈ Γ_R2
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [Γ_anc, hR2]))
          · exact hfrom_22 (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h30, hR2⟩))
        rcases Finset.mem_union.mp (hcov_p30 haPR) with h12 | hk30
        · rcases Finset.mem_union.mp h12 with ha30 | hbp30
          · rcases Finset.mem_union.mp (hcov_p60t1 ha30) with h12' | hk60t1
            · rcases Finset.mem_union.mp h12' with ha60t1 | hbp60t1
              · rcases Finset.mem_union.mp (hcov_p60t0 ha60t1) with h12'' | hk60t0
                · rcases Finset.mem_union.mp h12'' with hapeel | hbp60t0
                  · by_cases ha66 : γ ∈ Γ_anc66
                    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [Γ_anc, ha66]))
                    · have h60 : γ ∈ Γ_60 := Finset.mem_sdiff.mpr ⟨hapeel, ha66⟩
                      by_cases hR1 : γ ∈ Γ_R1
                      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [Γ_anc, hR1]))
                      · exact hfrom_30 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h60, hR1⟩)))
                  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [Γ_anc, hbp60t0]))
                · exact hfrom_30 (Finset.mem_union_right _ hk60t0)
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [Γ_anc, hbp60t1]))
            · exact hfrom_30 (Finset.mem_union_left _ (Finset.mem_union_right _ hk60t1))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [Γ_anc, hbp30]))
        · exact hfrom_22 (Finset.mem_union_right _ hk30)
      · have hm : γ ∈ S_k200.biUnion Γ₂_k200 := hcov_k200 ▸ Finset.mem_sdiff.mpr ⟨hapr0, fun h => by
          rcases Finset.mem_union.mp h with h1 | h2; exact haPR h1; exact hbk200 h2⟩
        obtain ⟨W, hW, hγW⟩ := Finset.mem_biUnion.mp hm
        have hW_all : W ∈ S_all := Finset.mem_union_left _ (Finset.mem_union_right _ hW)
        have hG2 : Γ₂_all W = Γ₂_k200 W := by
          dsimp only [Γ₂_all]; rw [ite_eq_right (Finset.disjoint_right.mp hdisj_Spr0_k200 hW), ite_eq_left hW]
        exact hmem_T2_or_one γ (Finset.mem_biUnion.mpr ⟨W, hW_all, hG2 ▸ hγW⟩)
    · have hm : γ ∈ S_pr0.biUnion Γ₂_pr0 := hcov_pr0 ▸ Finset.mem_sdiff.mpr ⟨haT1, fun h => by
        rcases Finset.mem_union.mp h with h1 | h2; exact hapr0 h1; exact hbpr0 h2⟩
      obtain ⟨W, hW, hγW⟩ := Finset.mem_biUnion.mp hm
      have hW_all : W ∈ S_all := Finset.mem_union_left _ (Finset.mem_union_left _ hW)
      have hG2 : Γ₂_all W = Γ₂_pr0 W := by dsimp only [Γ₂_all]; rw [ite_eq_left hW]
      exact hmem_T2_or_one γ (Finset.mem_biUnion.mpr ⟨W, hW_all, hG2 ▸ hγW⟩)
  -- Step 13: Final export bundle!
  have hgood : ∀ ZP ∈ T2, GoodSurface2b hm ZP (Γ₂_all ZP) := fun ZP hZP =>
    Classical.choice ((hSall_sp ZP (Finset.mem_filter.mp hZP).1).2.2.2.2.2 (Finset.mem_filter.mp hZP).2)
  have hV_T2 : ∀ r ∈ Finset.Icc 1 (maxOrder24000 - 1), V r ≤ symPowSubmodule T2 (fun ZP => ZP.comap genToGeo)
      (fun ZP hZP => by have := (hgood ZP hZP).hZ_prime; exact Ideal.comap_isPrime genToGeo ZP) r := by
    intro r hr f hf ZP hZP
    have hk1 := (hSall_sp ZP (Finset.mem_filter.mp hZP).1).2.2.1
    have hr' : r + 1 ∈ Finset.Icc (B_24K1.shift + 1) B_24K1.maxOrder := by
      simp only [Finset.mem_Icc] at hr ⊢; change 1 + 1 ≤ r + 1 ∧ r + 1 ≤ maxOrder24000; omega
    have hmem := hk1 (r + 1) hr' f hf (by have := (hgood ZP hZP).hZ_prime; exact Ideal.comap_isPrime genToGeo ZP)
    simpa only [show r + 1 - B_24K1.shift = r by change r + 1 - 1 = r; omega] using hmem
  refine ⟨Γ_anc, T1, Γ₁, T2, Γ₂_all, V, hAnc_card, hcov_all, ?_, hT1_pw, ?_, hT1_ub, hgood, ?_, ?_, ?_, ?_, ?_, ?_, hV_T2, ?_⟩
  · intro F hF; obtain ⟨R, hR, rfl⟩ := List.mem_map.mp hF; exact (hT1_row_sp R hR).2.1
  · intro F hF; obtain ⟨R, hR, rfl⟩ := List.mem_map.mp hF
    have hp := (hT1_row_sp R hR).2.2.1
    unfold isPers24BShape2b at hp; simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    have hb1 : 1 ≤ (shape R).b := by
      have hjt := shape4_j_le_two_b_add_t (toGen R); rw [shape4_toGen] at hjt; omega
    rw [shape4_toGen]; exact ⟨hp.1.1.1.1, hp.1.1.1.2, hp.1.1.2, hp.1.2, hb1, hp.2⟩
  · intro ZP hZP; exact (Finset.mem_filter.mp hZP).2
  · intro F hF ZP hZP hFZ
    obtain ⟨R, hR, rfl⟩ := List.mem_map.mp hF
    have hsp := hT1_row_sp R hR
    have hp := hsp.2.2.1; unfold isPers24BShape2b at hp; simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    have hcard := (Finset.mem_filter.mp hZP).2
    obtain ⟨γ, hγ⟩ := Finset.card_pos.mp (by omega : 0 < (Γ₂_all ZP).card)
    have hWsp := hSall_sp ZP (Finset.mem_filter.mp hZP).1
    have hR0 : atJet R (extend (s γ)) = 0 := by
      apply K1_13_6_1.mem_markIdeal.mp; rw [← genToGeo_toGen]
      exact hWsp.2.2.2.2.1 γ hγ hFZ
    exact hnot_T1_aT1 γ (hWsp.2.2.2.1 hγ) R hsp.1 hsp.2.1 hp.1.1.1.1 hsp.2.2.1 hsp.2.2.2 hR0
  · exact hdisj_all.subset (Finset.filter_subset _ _)
  · -- `hbad2_pers_on` via `bad_pers_pow_24k_dvd` + `Γ_lead`!
    intro R_row hR_irr hpers hgt
    have hp24 := isPersPR714_imp_24B hpers
    have hp_parts : 1 ≤ (shape R_row).t ∧ (shape R_row).t ≤ 3 ∧ 3 * (shape R_row).t ≤ (shape R_row).j := by
      unfold isPers24BShape2b at hp24; simp only [Bool.and_eq_true, decide_eq_true_eq] at hp24
      exact ⟨hp24.1.1.1.1, hp24.1.1.1.2, hp24.1.1.2⟩
    have hb1 : 1 ≤ (shape R_row).b := by
      have hjt := shape4_j_le_two_b_add_t (toGen R_row); rw [shape4_toGen] at hjt; omega
    have hR_gen : Irreducible (toGen R_row) := irred_toGen_of_irred_row4 hR_irr hb1
    have hdvdV : ∀ r ∈ Finset.Icc 1 maxOrder24000, ∀ P ∈ V r,
        (toGen R_row) ^ (r - needL24K (shape R_row).b (shape R_row).j (shape R_row).t) ∣ P := by
      intro r hr P hP
      by_cases hP0 : P = 0
      · rw [hP0]; exact dvd_zero _
      by_cases hrmax : r = maxOrder24000
      · have hbot : V r = ⊥ := by dsimp only [V, U24]; rw [ite_eq_right (by omega)]
        have hP0' : P = 0 := by simpa using (hbot ▸ hP : P ∈ (⊥ : Submodule GenericField GenJets))
        rw [hP0']; exact dvd_zero _
      have hr' : r ∈ Finset.Icc 1 (maxOrder24000 - 1) := by simp only [Finset.mem_Icc] at hr ⊢; omega
      obtain ⟨Q, c, hc0, hQeq⟩ := hV_clear r hr P hP hP0
      have hQ0 : Q ≠ 0 := fun h0 => by
        rw [h0, map_zero] at hQeq
        have hc_ne : MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) ≠ (0 : GenJets) := fun h =>
          hc0 (IsFractionRing.injective (Polynomial Geom) GenericField ((MvPolynomial.C_eq_zero.mp h).trans (map_zero _).symm))
        exact mul_ne_zero hc_ne hP0 hQeq.symm
      have hQbox : InBox (shape Q) primaryBox24000 := by
        have hsuppP := hV_supp r hr P hP
        have hQsupp : Q.support ⊆ jetColumns24000 := fun e he => by
          apply hsuppP; rw [MvPolynomial.mem_support_iff] at he ⊢
          intro hp0; apply he
          have hcf := congrArg (fun g : GenJets => g.coeff e) hQeq
          simp only [toGen, MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul, hp0, mul_zero] at hcf
          exact IsFractionRing.injective (Polynomial Geom) GenericField (hcf.trans (map_zero _).symm)
        refine ⟨?_, ?_, ?_⟩
        · change Q.totalDegree ≤ 32160; rw [MvPolynomial.totalDegree]
          exact Finset.sup_le fun e he => (hcols24K e (hQsupp he)).1
        · change K1_13.indexDegree Q ≤ 13920; unfold K1_13.indexDegree
          exact Finset.sup_le fun e he => (hcols24K e (hQsupp he)).2.1
        · change Q.degreeOf 3 ≤ 4320; rw [MvPolynomial.degreeOf_le_iff]
          exact fun e he => (hcols24K e (hQsupp he)).2.2
      have hQ_T2 : ∀ ZP (hZP : ZP ∈ T2),
          letI : (ZP.comap genToGeo).IsPrime := by have := (hgood ZP hZP).hZ_prime; exact Ideal.comap_isPrime genToGeo ZP
          MemSymbolicPower (ZP.comap genToGeo) r (toGen Q) := fun ZP hZP => by
        have hmemP := hV_T2 r hr' hP ZP hZP
        have _ : (ZP.comap genToGeo).IsPrime := by have := (hgood ZP hZP).hZ_prime; exact Ideal.comap_isPrime genToGeo ZP
        unfold MemSymbolicPower at hmemP ⊢
        rw [hQeq, map_mul]
        exact Ideal.mul_mem_left _ _ hmemP
      have hdQ := bad_pers_pow_24k_dvd hm T2 Γ₂_all hgood Q hQ0 hQbox hQ_T2 hR_irr hR_gen hpers hgt
      have hd_gen : (toGen R_row) ^ (r - needL24K (shape R_row).b (shape R_row).j (shape R_row).t) ∣ toGen Q := by
        simpa only [map_pow] using map_dvd toGen hdQ
      rw [hQeq] at hd_gen
      have hc_u : IsUnit (MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) : GenJets) :=
        (isUnit_iff_ne_zero.mpr fun h => hc0 (IsFractionRing.injective (Polynomial Geom) GenericField
          (h.trans (map_zero _).symm))).map MvPolynomial.C
      obtain ⟨u, hu⟩ := hd_gen
      let cinv : GenJets := ((hc_u.unit⁻¹ : GenJetsˣ) : GenJets)
      have hcinv : cinv * MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) = 1 := hc_u.unit.inv_val
      refine ⟨cinv * u, ?_⟩
      calc P = 1 * P := (one_mul P).symm
        _ = cinv * (MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * P) := by rw [← mul_assoc, hcinv]
        _ = cinv * ((toGen R_row) ^ (r - needL24K (shape R_row).b (shape R_row).j (shape R_row).t) * u) := by rw [hu]
        _ = (toGen R_row) ^ (r - needL24K (shape R_row).b (shape R_row).j (shape R_row).t) * (cinv * u) := by ring
    obtain ⟨hxdeg, _, hon⟩ := hlead_spec R_row hR_irr hp24 hdvdV
    refine ⟨fun m hm_s => (hxdeg m hm_s).trans (by decide), fun ZP hZP hRZP γ hγ => ?_⟩
    have hWsp := hSall_sp ZP (Finset.mem_filter.mp hZP).1
    have hR0 : atJet R_row (extend (s γ)) = 0 := by
      apply K1_13_6_1.mem_markIdeal.mp; rw [← genToGeo_toGen]
      exact hWsp.2.2.2.2.1 γ hγ hRZP
    exact hon γ (hclean_nlead γ (haT1_sub (hWsp.2.2.2.1 hγ))) hR0
  · intro r hr P hP
    exact (MvPolynomial.mem_restrictSupport_iff GenericField).mpr fun e he =>
      Koala6978.Jet4.Row4Bank24000.jetExponents24000_finite.mem_toFinset.mp
        (hV_supp r (by simp only [Finset.mem_Icc] at hr ⊢; omega) P hP he)
  · intro r hr F hF f hf
    obtain ⟨R, hR, rfl⟩ := List.mem_map.mp hF
    by_cases hr60 : r + 1 ≤ 60
    · have h0 : r - 59 = 0 := by omega
      rw [h0, pow_zero]; exact one_dvd f
    · have hr' : r + 1 ∈ Finset.Icc (B_24K60.shift + 1) B_24K60.maxOrder := by
        simp only [Finset.mem_Icc] at hr ⊢; change 60 + 1 ≤ r + 1 ∧ r + 1 ≤ maxOrder24000; omega
      have hd := (hT1_row_sp R hR).2.2.2 (r + 1) hr' f hf
      simpa only [show r + 1 - B_24K60.shift = r - 59 by change r + 1 - 60 = r - 59; omega] using hd
  · refine hsum_V.trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun r hr => (hV_dim r (by simp only [Finset.mem_Icc] at hr ⊢; omega)).symm

end
end Koala6978.Jet4.Subcase2bAncillary

end
