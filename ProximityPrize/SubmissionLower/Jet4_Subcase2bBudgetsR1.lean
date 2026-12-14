import ProximityPrize.SubmissionLower.Jet4_Subcase2bBudgets

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 25000

namespace Koala6978.Jet4.Subcase2bBudgets

private def treeR1_zeroAnc_c0 : RungNoAncTree :=
  (.splitB 75 (.splitJ 13 (.splitB 38 (.leaf 0 1 1 1) (.leaf 0 1 1 1)) (.leaf 0 1 1 1)) (.leaf 0 1 1 1))

private theorem treeR1_zeroAnc_c0_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 1 150 3 24 1 15 treeR1_zeroAnc_c0 = true := by
  decide +kernel

private def treeR1_zeroAnc_c1 : RungNoAncTree :=
  (.splitB 77 (.leaf 0 1 1 1) (.leaf 0 1 1 1))

private theorem treeR1_zeroAnc_c1_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 1 150 25 45 1 15 treeR1_zeroAnc_c1 = true := by
  decide +kernel

private def treeR1_zeroAnc_n2 : RungNoAncTree :=
  .splitJ 24 treeR1_zeroAnc_c0 treeR1_zeroAnc_c1

private theorem treeR1_zeroAnc_n2_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 1 150 3 45 1 15 treeR1_zeroAnc_n2 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n2; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 150 (1220 - 7 * 3) = 150 by rfl,
      show min 45 ((1220 - max 1 1) / 7) = 45 by rfl, show min 15 (45 / 3) = 15 by rfl,
      show max 1 (max 1 ((3 - 15 + 1) / 2)) = 1 by rfl]
  rw [treeR1_zeroAnc_c0_ok, treeR1_zeroAnc_c1_ok]; rfl

private def treeR1_zeroAnc_c3 : RungNoAncTree :=
  (.splitJ 24 (.splitB 225 (.leaf 0 1 1 1) (.leaf 1 1 2 33)) (.splitB 225 (.leaf 0 1 1 1) (.leaf 1 1 2 38)))

private theorem treeR1_zeroAnc_c3_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 151 300 3 45 1 15 treeR1_zeroAnc_c3 = true := by
  decide +kernel

private def treeR1_zeroAnc_n4 : RungNoAncTree :=
  .splitB 150 treeR1_zeroAnc_n2 treeR1_zeroAnc_c3

private theorem treeR1_zeroAnc_n4_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 1 300 3 45 1 29 treeR1_zeroAnc_n4 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n4; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 300 (1220 - 7 * 3) = 300 by rfl,
      show min 45 ((1220 - max 1 1) / 7) = 45 by rfl, show min 29 (45 / 3) = 15 by rfl,
      show max 1 (max 1 ((3 - 15 + 1) / 2)) = 1 by rfl]
  rw [treeR1_zeroAnc_n2_ok, treeR1_zeroAnc_c3_ok]; rfl

private def treeR1_zeroAnc_c5 : RungNoAncTree :=
  (.splitB 156 (.splitJ 56 (.leaf 0 1 1 1) (.leaf 0 1 1 1)) (.splitJ 56 (.leaf 1 1 2 35) (.leaf 1 1 2 39)))

private theorem treeR1_zeroAnc_c5_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 9 300 46 67 1 29 treeR1_zeroAnc_c5 = true := by
  decide +kernel

private def treeR1_zeroAnc_c6 : RungNoAncTree :=
  (.splitT 15 (.splitJ 78 (.leaf 0 1 1 1) (.leaf 1 1 2 40)) (.splitB 90 (.leaf 1 1 2 35) (.leaf 1 1 2 39)))

private theorem treeR1_zeroAnc_c6_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 20 160 68 88 1 29 treeR1_zeroAnc_c6 = true := by
  decide +kernel

private def treeR1_zeroAnc_c7 : RungNoAncTree :=
  (.splitT 15 (.splitJ 78 (.leaf 1 1 2 42) (.leaf 1 1 2 44)) (.splitJ 78 (.leaf 1 1 2 42) (.leaf 1 1 2 44)))

private theorem treeR1_zeroAnc_c7_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 161 300 68 88 1 29 treeR1_zeroAnc_c7 = true := by
  decide +kernel

private def treeR1_zeroAnc_n8 : RungNoAncTree :=
  .splitB 160 treeR1_zeroAnc_c6 treeR1_zeroAnc_c7

private theorem treeR1_zeroAnc_n8_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 9 300 68 88 1 29 treeR1_zeroAnc_n8 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n8; dsimp only
  rw [show max 68 (3 * 1) = 68 by rfl, show min 300 (1220 - 7 * 68) = 300 by rfl,
      show min 88 ((1220 - max 9 1) / 7) = 88 by rfl, show min 29 (88 / 3) = 29 by rfl,
      show max 9 (max 1 ((68 - 29 + 1) / 2)) = 20 by rfl]
  rw [treeR1_zeroAnc_c6_ok, treeR1_zeroAnc_c7_ok]; rfl

private def treeR1_zeroAnc_n9 : RungNoAncTree :=
  .splitJ 67 treeR1_zeroAnc_c5 treeR1_zeroAnc_n8

private theorem treeR1_zeroAnc_n9_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 1 300 46 88 1 29 treeR1_zeroAnc_n9 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n9; dsimp only
  rw [show max 46 (3 * 1) = 46 by rfl, show min 300 (1220 - 7 * 46) = 300 by rfl,
      show min 88 ((1220 - max 1 1) / 7) = 88 by rfl, show min 29 (88 / 3) = 29 by rfl,
      show max 1 (max 1 ((46 - 29 + 1) / 2)) = 9 by rfl]
  rw [treeR1_zeroAnc_c5_ok, treeR1_zeroAnc_n8_ok]; rfl

private def treeR1_zeroAnc_n10 : RungNoAncTree :=
  .splitJ 45 treeR1_zeroAnc_n4 treeR1_zeroAnc_n9

private theorem treeR1_zeroAnc_n10_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 1 300 3 88 1 29 treeR1_zeroAnc_n10 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n10; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 300 (1220 - 7 * 3) = 300 by rfl,
      show min 88 ((1220 - max 1 1) / 7) = 88 by rfl, show min 29 (88 / 3) = 29 by rfl,
      show max 1 (max 1 ((3 - 29 + 1) / 2)) = 1 by rfl]
  rw [treeR1_zeroAnc_n4_ok, treeR1_zeroAnc_n9_ok]; rfl

private def treeR1_zeroAnc_c11 : RungNoAncTree :=
  (.splitB 450 (.splitJ 24 (.leaf 1 1 3 33) (.leaf 1 1 3 39)) (.splitJ 24 (.leaf 1 1 4 44) (.leaf 1 1 4 45)))

private theorem treeR1_zeroAnc_c11_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 301 600 3 45 1 29 treeR1_zeroAnc_c11 = true := by
  decide +kernel

private def treeR1_zeroAnc_c12 : RungNoAncTree :=
  (.splitB 375 (.leaf 1 1 3 42) (.leaf 1 1 4 41))

private theorem treeR1_zeroAnc_c12_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 301 450 46 67 1 29 treeR1_zeroAnc_c12 = true := by
  decide +kernel

private def treeR1_zeroAnc_c13 : RungNoAncTree :=
  (.splitT 15 (.splitB 375 (.leaf 1 1 3 45) (.leaf 1 1 3 48)) (.splitB 375 (.leaf 1 1 3 45) (.leaf 1 1 3 48)))

private theorem treeR1_zeroAnc_c13_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 301 450 68 88 1 29 treeR1_zeroAnc_c13 = true := by
  decide +kernel

private def treeR1_zeroAnc_n14 : RungNoAncTree :=
  .splitJ 67 treeR1_zeroAnc_c12 treeR1_zeroAnc_c13

private theorem treeR1_zeroAnc_n14_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 301 450 46 88 1 29 treeR1_zeroAnc_n14 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n14; dsimp only
  rw [show max 46 (3 * 1) = 46 by rfl, show min 450 (1220 - 7 * 46) = 450 by rfl,
      show min 88 ((1220 - max 301 1) / 7) = 88 by rfl, show min 29 (88 / 3) = 29 by rfl,
      show max 301 (max 1 ((46 - 29 + 1) / 2)) = 301 by rfl]
  rw [treeR1_zeroAnc_c12_ok, treeR1_zeroAnc_c13_ok]; rfl

private def treeR1_zeroAnc_c15 : RungNoAncTree :=
  (.splitJ 67 (.leaf 1 1 4 47) (.splitT 15 (.splitB 525 (.leaf 1 1 4 48) (.leaf 1 1 4 50)) (.splitB 525 (.leaf 1 1 4 48) (.leaf 1 1 4 50))))

private theorem treeR1_zeroAnc_c15_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 451 600 46 88 1 29 treeR1_zeroAnc_c15 = true := by
  decide +kernel

private def treeR1_zeroAnc_n16 : RungNoAncTree :=
  .splitB 450 treeR1_zeroAnc_n14 treeR1_zeroAnc_c15

private theorem treeR1_zeroAnc_n16_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 301 600 46 88 1 29 treeR1_zeroAnc_n16 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n16; dsimp only
  rw [show max 46 (3 * 1) = 46 by rfl, show min 600 (1220 - 7 * 46) = 600 by rfl,
      show min 88 ((1220 - max 301 1) / 7) = 88 by rfl, show min 29 (88 / 3) = 29 by rfl,
      show max 301 (max 1 ((46 - 29 + 1) / 2)) = 301 by rfl]
  rw [treeR1_zeroAnc_n14_ok, treeR1_zeroAnc_c15_ok]; rfl

private def treeR1_zeroAnc_n17 : RungNoAncTree :=
  .splitJ 45 treeR1_zeroAnc_c11 treeR1_zeroAnc_n16

private theorem treeR1_zeroAnc_n17_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 301 600 3 88 1 29 treeR1_zeroAnc_n17 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n17; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 600 (1220 - 7 * 3) = 600 by rfl,
      show min 88 ((1220 - max 301 1) / 7) = 88 by rfl, show min 29 (88 / 3) = 29 by rfl,
      show max 301 (max 1 ((3 - 29 + 1) / 2)) = 301 by rfl]
  rw [treeR1_zeroAnc_c11_ok, treeR1_zeroAnc_n16_ok]; rfl

private def treeR1_zeroAnc_n18 : RungNoAncTree :=
  .splitB 300 treeR1_zeroAnc_n10 treeR1_zeroAnc_n17

private theorem treeR1_zeroAnc_n18_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 1 600 3 88 1 58 treeR1_zeroAnc_n18 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n18; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 600 (1220 - 7 * 3) = 600 by rfl,
      show min 88 ((1220 - max 1 1) / 7) = 88 by rfl, show min 58 (88 / 3) = 29 by rfl,
      show max 1 (max 1 ((3 - 29 + 1) / 2)) = 1 by rfl]
  rw [treeR1_zeroAnc_n10_ok, treeR1_zeroAnc_n17_ok]; rfl

private def treeR1_zeroAnc_c19 : RungNoAncTree :=
  (.splitT 18 (.splitJ 99 (.leaf 1 1 3 36) (.leaf 1 1 3 40)) (.splitJ 99 (.leaf 1 1 2 43) (.leaf 1 1 3 40)))

private theorem treeR1_zeroAnc_c19_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 27 168 89 110 1 36 treeR1_zeroAnc_c19 = true := by
  decide +kernel

private def treeR1_zeroAnc_c20 : RungNoAncTree :=
  (.splitJ 99 (.splitB 239 (.leaf 1 1 3 42) (.leaf 1 1 3 45)) (.splitB 239 (.leaf 1 1 3 45) (.leaf 1 1 3 46)))

private theorem treeR1_zeroAnc_c20_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 169 310 89 110 1 18 treeR1_zeroAnc_c20 = true := by
  decide +kernel

private def treeR1_zeroAnc_c21 : RungNoAncTree :=
  (.splitJ 99 (.splitB 239 (.leaf 1 1 3 42) (.leaf 1 1 3 45)) (.splitB 239 (.leaf 1 1 3 45) (.leaf 1 1 3 46)))

private theorem treeR1_zeroAnc_c21_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 169 310 89 110 19 36 treeR1_zeroAnc_c21 = true := by
  decide +kernel

private def treeR1_zeroAnc_n22 : RungNoAncTree :=
  .splitT 18 treeR1_zeroAnc_c20 treeR1_zeroAnc_c21

private theorem treeR1_zeroAnc_n22_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 169 310 89 110 1 36 treeR1_zeroAnc_n22 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n22; dsimp only
  rw [show max 89 (3 * 1) = 89 by rfl, show min 310 (1220 - 7 * 89) = 310 by rfl,
      show min 110 ((1220 - max 169 1) / 7) = 110 by rfl, show min 36 (110 / 3) = 36 by rfl,
      show max 169 (max 1 ((89 - 36 + 1) / 2)) = 169 by rfl]
  rw [treeR1_zeroAnc_c20_ok, treeR1_zeroAnc_c21_ok]; rfl

private def treeR1_zeroAnc_n23 : RungNoAncTree :=
  .splitB 168 treeR1_zeroAnc_c19 treeR1_zeroAnc_n22

private theorem treeR1_zeroAnc_n23_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 23 310 89 110 1 43 treeR1_zeroAnc_n23 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n23; dsimp only
  rw [show max 89 (3 * 1) = 89 by rfl, show min 310 (1220 - 7 * 89) = 310 by rfl,
      show min 110 ((1220 - max 23 1) / 7) = 110 by rfl, show min 43 (110 / 3) = 36 by rfl,
      show max 23 (max 1 ((89 - 36 + 1) / 2)) = 27 by rfl]
  rw [treeR1_zeroAnc_c19_ok, treeR1_zeroAnc_n22_ok]; rfl

private def treeR1_zeroAnc_c24 : RungNoAncTree :=
  (.splitT 22 (.splitJ 121 (.leaf 1 1 3 44) (.leaf 1 1 4 40)) (.splitJ 121 (.leaf 1 1 3 43) (.leaf 1 1 4 40)))

private theorem treeR1_zeroAnc_c24_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 34 172 111 131 1 43 treeR1_zeroAnc_c24 = true := by
  decide +kernel

private def treeR1_zeroAnc_c25 : RungNoAncTree :=
  (.splitJ 121 (.splitB 241 (.leaf 1 1 4 41) (.leaf 1 1 4 44)) (.splitB 241 (.leaf 1 1 4 44) (.leaf 1 1 4 46)))

private theorem treeR1_zeroAnc_c25_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 173 310 111 131 1 22 treeR1_zeroAnc_c25 = true := by
  decide +kernel

private def treeR1_zeroAnc_c26 : RungNoAncTree :=
  (.splitJ 121 (.splitB 241 (.leaf 1 1 4 41) (.leaf 1 1 4 44)) (.splitB 241 (.leaf 1 1 4 44) (.leaf 1 1 4 46)))

private theorem treeR1_zeroAnc_c26_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 173 310 111 131 23 43 treeR1_zeroAnc_c26 = true := by
  decide +kernel

private def treeR1_zeroAnc_n27 : RungNoAncTree :=
  .splitT 22 treeR1_zeroAnc_c25 treeR1_zeroAnc_c26

private theorem treeR1_zeroAnc_n27_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 173 310 111 131 1 43 treeR1_zeroAnc_n27 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n27; dsimp only
  rw [show max 111 (3 * 1) = 111 by rfl, show min 310 (1220 - 7 * 111) = 310 by rfl,
      show min 131 ((1220 - max 173 1) / 7) = 131 by rfl, show min 43 (131 / 3) = 43 by rfl,
      show max 173 (max 1 ((111 - 43 + 1) / 2)) = 173 by rfl]
  rw [treeR1_zeroAnc_c25_ok, treeR1_zeroAnc_c26_ok]; rfl

private def treeR1_zeroAnc_n28 : RungNoAncTree :=
  .splitB 172 treeR1_zeroAnc_c24 treeR1_zeroAnc_n27

private theorem treeR1_zeroAnc_n28_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 23 310 111 131 1 43 treeR1_zeroAnc_n28 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n28; dsimp only
  rw [show max 111 (3 * 1) = 111 by rfl, show min 310 (1220 - 7 * 111) = 310 by rfl,
      show min 131 ((1220 - max 23 1) / 7) = 131 by rfl, show min 43 (131 / 3) = 43 by rfl,
      show max 23 (max 1 ((111 - 43 + 1) / 2)) = 34 by rfl]
  rw [treeR1_zeroAnc_c24_ok, treeR1_zeroAnc_n27_ok]; rfl

private def treeR1_zeroAnc_n29 : RungNoAncTree :=
  .splitJ 110 treeR1_zeroAnc_n23 treeR1_zeroAnc_n28

private theorem treeR1_zeroAnc_n29_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 23 310 89 131 1 43 treeR1_zeroAnc_n29 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n29; dsimp only
  rw [show max 89 (3 * 1) = 89 by rfl, show min 310 (1220 - 7 * 89) = 310 by rfl,
      show min 131 ((1220 - max 23 1) / 7) = 131 by rfl, show min 43 (131 / 3) = 43 by rfl,
      show max 23 (max 1 ((89 - 43 + 1) / 2)) = 23 by rfl]
  rw [treeR1_zeroAnc_n23_ok, treeR1_zeroAnc_n28_ok]; rfl

private def treeR1_zeroAnc_c30 : RungNoAncTree :=
  (.splitB 382 (.splitJ 99 (.leaf 1 1 4 43) (.leaf 1 1 4 45)) (.splitJ 99 (.leaf 1 1 4 47) (.leaf 1 1 4 48)))

private theorem treeR1_zeroAnc_c30_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 311 454 89 109 1 18 treeR1_zeroAnc_c30 = true := by
  decide +kernel

private def treeR1_zeroAnc_c31 : RungNoAncTree :=
  (.splitB 382 (.splitJ 99 (.leaf 1 1 4 43) (.leaf 1 1 4 45)) (.splitJ 99 (.leaf 1 1 4 47) (.leaf 1 1 4 48)))

private theorem treeR1_zeroAnc_c31_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 311 454 89 109 19 36 treeR1_zeroAnc_c31 = true := by
  decide +kernel

private def treeR1_zeroAnc_n32 : RungNoAncTree :=
  .splitT 18 treeR1_zeroAnc_c30 treeR1_zeroAnc_c31

private theorem treeR1_zeroAnc_n32_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 311 454 89 109 1 43 treeR1_zeroAnc_n32 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n32; dsimp only
  rw [show max 89 (3 * 1) = 89 by rfl, show min 454 (1220 - 7 * 89) = 454 by rfl,
      show min 109 ((1220 - max 311 1) / 7) = 109 by rfl, show min 43 (109 / 3) = 36 by rfl,
      show max 311 (max 1 ((89 - 36 + 1) / 2)) = 311 by rfl]
  rw [treeR1_zeroAnc_c30_ok, treeR1_zeroAnc_c31_ok]; rfl

private def treeR1_zeroAnc_c33 : RungNoAncTree :=
  (.splitJ 119 (.leaf 1 1 3 49) (.splitT 11 (.splitB 345 (.leaf 1 1 4 48) (.leaf 1 1 4 48)) (.splitB 345 (.leaf 1 1 4 48) (.leaf 1 1 4 48))))

private theorem treeR1_zeroAnc_c33_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 311 380 110 129 1 22 treeR1_zeroAnc_c33 = true := by
  decide +kernel

private def treeR1_zeroAnc_c34 : RungNoAncTree :=
  (.splitT 11 (.splitB 415 (.leaf 1 1 4 48) (.leaf 1 1 4 49)) (.splitB 415 (.leaf 1 1 4 48) (.leaf 1 1 4 49)))

private theorem treeR1_zeroAnc_c34_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 381 450 110 129 1 22 treeR1_zeroAnc_c34 = true := by
  decide +kernel

private def treeR1_zeroAnc_n35 : RungNoAncTree :=
  .splitB 380 treeR1_zeroAnc_c33 treeR1_zeroAnc_c34

private theorem treeR1_zeroAnc_n35_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 311 450 110 129 1 22 treeR1_zeroAnc_n35 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n35; dsimp only
  rw [show max 110 (3 * 1) = 110 by rfl, show min 450 (1220 - 7 * 110) = 450 by rfl,
      show min 129 ((1220 - max 311 1) / 7) = 129 by rfl, show min 22 (129 / 3) = 22 by rfl,
      show max 311 (max 1 ((110 - 22 + 1) / 2)) = 311 by rfl]
  rw [treeR1_zeroAnc_c33_ok, treeR1_zeroAnc_c34_ok]; rfl

private def treeR1_zeroAnc_c36 : RungNoAncTree :=
  (.splitJ 119 (.leaf 1 1 3 49) (.splitT 33 (.splitB 345 (.leaf 1 1 4 48) (.leaf 1 1 4 48)) (.splitB 345 (.leaf 1 1 4 48) (.leaf 1 1 4 48))))

private theorem treeR1_zeroAnc_c36_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 311 380 110 129 23 43 treeR1_zeroAnc_c36 = true := by
  decide +kernel

private def treeR1_zeroAnc_c37 : RungNoAncTree :=
  (.splitT 31 (.splitB 415 (.leaf 1 1 4 48) (.leaf 1 1 4 49)) (.splitB 415 (.leaf 1 1 4 48) (.leaf 1 1 4 49)))

private theorem treeR1_zeroAnc_c37_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 381 450 110 129 23 43 treeR1_zeroAnc_c37 = true := by
  decide +kernel

private def treeR1_zeroAnc_n38 : RungNoAncTree :=
  .splitB 380 treeR1_zeroAnc_c36 treeR1_zeroAnc_c37

private theorem treeR1_zeroAnc_n38_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 311 450 110 129 23 43 treeR1_zeroAnc_n38 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n38; dsimp only
  rw [show max 110 (3 * 23) = 110 by rfl, show min 450 (1220 - 7 * 110) = 450 by rfl,
      show min 129 ((1220 - max 311 1) / 7) = 129 by rfl, show min 43 (129 / 3) = 43 by rfl,
      show max 311 (max 1 ((110 - 43 + 1) / 2)) = 311 by rfl]
  rw [treeR1_zeroAnc_c36_ok, treeR1_zeroAnc_c37_ok]; rfl

private def treeR1_zeroAnc_n39 : RungNoAncTree :=
  .splitT 22 treeR1_zeroAnc_n35 treeR1_zeroAnc_n38

private theorem treeR1_zeroAnc_n39_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 311 454 110 129 1 43 treeR1_zeroAnc_n39 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n39; dsimp only
  rw [show max 110 (3 * 1) = 110 by rfl, show min 454 (1220 - 7 * 110) = 450 by rfl,
      show min 129 ((1220 - max 311 1) / 7) = 129 by rfl, show min 43 (129 / 3) = 43 by rfl,
      show max 311 (max 1 ((110 - 43 + 1) / 2)) = 311 by rfl]
  rw [treeR1_zeroAnc_n35_ok, treeR1_zeroAnc_n38_ok]; rfl

private def treeR1_zeroAnc_n40 : RungNoAncTree :=
  .splitJ 109 treeR1_zeroAnc_n32 treeR1_zeroAnc_n39

private theorem treeR1_zeroAnc_n40_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 311 454 89 129 1 43 treeR1_zeroAnc_n40 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n40; dsimp only
  rw [show max 89 (3 * 1) = 89 by rfl, show min 454 (1220 - 7 * 89) = 454 by rfl,
      show min 129 ((1220 - max 311 1) / 7) = 129 by rfl, show min 43 (129 / 3) = 43 by rfl,
      show max 311 (max 1 ((89 - 43 + 1) / 2)) = 311 by rfl]
  rw [treeR1_zeroAnc_n32_ok, treeR1_zeroAnc_n39_ok]; rfl

private def treeR1_zeroAnc_c41 : RungNoAncTree :=
  (.splitB 526 (.splitJ 99 (.leaf 1 1 4 49) (.leaf 1 1 4 50)) (.leaf 1 1 4 51))

private theorem treeR1_zeroAnc_c41_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 455 597 89 109 1 18 treeR1_zeroAnc_c41 = true := by
  decide +kernel

private def treeR1_zeroAnc_c42 : RungNoAncTree :=
  (.splitB 526 (.splitJ 99 (.leaf 1 1 4 49) (.leaf 1 1 4 50)) (.leaf 1 1 4 51))

private theorem treeR1_zeroAnc_c42_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 455 597 89 109 19 36 treeR1_zeroAnc_c42 = true := by
  decide +kernel

private def treeR1_zeroAnc_n43 : RungNoAncTree :=
  .splitT 18 treeR1_zeroAnc_c41 treeR1_zeroAnc_c42

private theorem treeR1_zeroAnc_n43_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 455 597 89 129 1 43 treeR1_zeroAnc_n43 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n43; dsimp only
  rw [show max 89 (3 * 1) = 89 by rfl, show min 597 (1220 - 7 * 89) = 597 by rfl,
      show min 129 ((1220 - max 455 1) / 7) = 109 by rfl, show min 43 (109 / 3) = 36 by rfl,
      show max 455 (max 1 ((89 - 36 + 1) / 2)) = 455 by rfl]
  rw [treeR1_zeroAnc_c41_ok, treeR1_zeroAnc_c42_ok]; rfl

private def treeR1_zeroAnc_n44 : RungNoAncTree :=
  .splitB 454 treeR1_zeroAnc_n40 treeR1_zeroAnc_n43

private theorem treeR1_zeroAnc_n44_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 311 597 89 131 1 43 treeR1_zeroAnc_n44 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n44; dsimp only
  rw [show max 89 (3 * 1) = 89 by rfl, show min 597 (1220 - 7 * 89) = 597 by rfl,
      show min 131 ((1220 - max 311 1) / 7) = 129 by rfl, show min 43 (129 / 3) = 43 by rfl,
      show max 311 (max 1 ((89 - 43 + 1) / 2)) = 311 by rfl]
  rw [treeR1_zeroAnc_n40_ok, treeR1_zeroAnc_n43_ok]; rfl

private def treeR1_zeroAnc_n45 : RungNoAncTree :=
  .splitB 310 treeR1_zeroAnc_n29 treeR1_zeroAnc_n44

private theorem treeR1_zeroAnc_n45_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 16 597 89 131 1 58 treeR1_zeroAnc_n45 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n45; dsimp only
  rw [show max 89 (3 * 1) = 89 by rfl, show min 597 (1220 - 7 * 89) = 597 by rfl,
      show min 131 ((1220 - max 16 1) / 7) = 131 by rfl, show min 58 (131 / 3) = 43 by rfl,
      show max 16 (max 1 ((89 - 43 + 1) / 2)) = 23 by rfl]
  rw [treeR1_zeroAnc_n29_ok, treeR1_zeroAnc_n44_ok]; rfl

private def treeR1_zeroAnc_c46 : RungNoAncTree :=
  (.splitB 174 (.leaf 1 1 3 47) (.splitT 15 (.splitB 235 (.leaf 1 1 3 49) (.leaf 1 1 4 47)) (.splitB 235 (.leaf 1 1 3 49) (.leaf 1 1 4 47))))

private theorem treeR1_zeroAnc_c46_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 52 296 132 150 1 29 treeR1_zeroAnc_c46 = true := by
  decide +kernel

private def treeR1_zeroAnc_c47 : RungNoAncTree :=
  (.leaf 1 1 4 47)

private theorem treeR1_zeroAnc_c47_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 52 296 151 168 1 29 treeR1_zeroAnc_c47 = true := by
  decide +kernel

private def treeR1_zeroAnc_n48 : RungNoAncTree :=
  .splitJ 150 treeR1_zeroAnc_c46 treeR1_zeroAnc_c47

private theorem treeR1_zeroAnc_n48_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 38 296 132 172 1 29 treeR1_zeroAnc_n48 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n48; dsimp only
  rw [show max 132 (3 * 1) = 132 by rfl, show min 296 (1220 - 7 * 132) = 296 by rfl,
      show min 172 ((1220 - max 38 1) / 7) = 168 by rfl, show min 29 (168 / 3) = 29 by rfl,
      show max 38 (max 1 ((132 - 29 + 1) / 2)) = 52 by rfl]
  rw [treeR1_zeroAnc_c46_ok, treeR1_zeroAnc_c47_ok]; rfl

private def treeR1_zeroAnc_c49 : RungNoAncTree :=
  (.splitJ 150 (.leaf 1 1 3 47) (.splitT 43 (.leaf 1 1 4 47) (.leaf 1 1 4 47)))

private theorem treeR1_zeroAnc_c49_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 38 167 132 168 30 56 treeR1_zeroAnc_c49 = true := by
  decide +kernel

private def treeR1_zeroAnc_c50 : RungNoAncTree :=
  (.splitB 232 (.splitJ 141 (.leaf 1 1 4 46) (.leaf 1 1 4 47)) (.leaf 1 1 4 47))

private theorem treeR1_zeroAnc_c50_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 168 296 132 168 30 56 treeR1_zeroAnc_c50 = true := by
  decide +kernel

private def treeR1_zeroAnc_n51 : RungNoAncTree :=
  .splitB 167 treeR1_zeroAnc_c49 treeR1_zeroAnc_c50

private theorem treeR1_zeroAnc_n51_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 38 296 132 172 30 57 treeR1_zeroAnc_n51 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n51; dsimp only
  rw [show max 132 (3 * 30) = 132 by rfl, show min 296 (1220 - 7 * 132) = 296 by rfl,
      show min 172 ((1220 - max 38 1) / 7) = 168 by rfl, show min 57 (168 / 3) = 56 by rfl,
      show max 38 (max 1 ((132 - 56 + 1) / 2)) = 38 by rfl]
  rw [treeR1_zeroAnc_c49_ok, treeR1_zeroAnc_c50_ok]; rfl

private def treeR1_zeroAnc_n52 : RungNoAncTree :=
  .splitT 29 treeR1_zeroAnc_n48 treeR1_zeroAnc_n51

private theorem treeR1_zeroAnc_n52_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 16 597 132 174 1 58 treeR1_zeroAnc_n52 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n52; dsimp only
  rw [show max 132 (3 * 1) = 132 by rfl, show min 597 (1220 - 7 * 132) = 296 by rfl,
      show min 174 ((1220 - max 16 1) / 7) = 172 by rfl, show min 58 (172 / 3) = 57 by rfl,
      show max 16 (max 1 ((132 - 57 + 1) / 2)) = 38 by rfl]
  rw [treeR1_zeroAnc_n48_ok, treeR1_zeroAnc_n51_ok]; rfl

private def treeR1_zeroAnc_n53 : RungNoAncTree :=
  .splitJ 131 treeR1_zeroAnc_n45 treeR1_zeroAnc_n52

private theorem treeR1_zeroAnc_n53_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 1 600 89 174 1 58 treeR1_zeroAnc_n53 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n53; dsimp only
  rw [show max 89 (3 * 1) = 89 by rfl, show min 600 (1220 - 7 * 89) = 597 by rfl,
      show min 174 ((1220 - max 1 1) / 7) = 174 by rfl, show min 58 (174 / 3) = 58 by rfl,
      show max 1 (max 1 ((89 - 58 + 1) / 2)) = 16 by rfl]
  rw [treeR1_zeroAnc_n45_ok, treeR1_zeroAnc_n52_ok]; rfl

private def treeR1_zeroAnc_n54 : RungNoAncTree :=
  .splitJ 88 treeR1_zeroAnc_n18 treeR1_zeroAnc_n53

private theorem treeR1_zeroAnc_n54_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 1 600 3 174 1 58 treeR1_zeroAnc_n54 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n54; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 600 (1220 - 7 * 3) = 600 by rfl,
      show min 174 ((1220 - max 1 1) / 7) = 174 by rfl, show min 58 (174 / 3) = 58 by rfl,
      show max 1 (max 1 ((3 - 58 + 1) / 2)) = 1 by rfl]
  rw [treeR1_zeroAnc_n18_ok, treeR1_zeroAnc_n53_ok]; rfl

private def treeR1_zeroAnc_c55 : RungNoAncTree :=
  (.splitB 750 (.leaf 1 1 4 50) (.leaf 1 1 4 52))

private theorem treeR1_zeroAnc_c55_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 601 900 3 45 1 29 treeR1_zeroAnc_c55 = true := by
  decide +kernel

private def treeR1_zeroAnc_c56 : RungNoAncTree :=
  (.splitJ 67 (.leaf 1 1 4 51) (.splitT 15 (.splitB 672 (.leaf 1 1 4 52) (.leaf 1 1 4 52)) (.splitB 672 (.leaf 1 1 4 52) (.leaf 1 1 4 52))))

private theorem treeR1_zeroAnc_c56_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 601 749 46 88 1 29 treeR1_zeroAnc_c56 = true := by
  decide +kernel

private def treeR1_zeroAnc_c57 : RungNoAncTree :=
  (.leaf 1 1 4 53)

private theorem treeR1_zeroAnc_c57_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 750 898 46 88 1 29 treeR1_zeroAnc_c57 = true := by
  decide +kernel

private def treeR1_zeroAnc_n58 : RungNoAncTree :=
  .splitB 749 treeR1_zeroAnc_c56 treeR1_zeroAnc_c57

private theorem treeR1_zeroAnc_n58_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 601 900 46 88 1 29 treeR1_zeroAnc_n58 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n58; dsimp only
  rw [show max 46 (3 * 1) = 46 by rfl, show min 900 (1220 - 7 * 46) = 898 by rfl,
      show min 88 ((1220 - max 601 1) / 7) = 88 by rfl, show min 29 (88 / 3) = 29 by rfl,
      show max 601 (max 1 ((46 - 29 + 1) / 2)) = 601 by rfl]
  rw [treeR1_zeroAnc_c56_ok, treeR1_zeroAnc_c57_ok]; rfl

private def treeR1_zeroAnc_n59 : RungNoAncTree :=
  .splitJ 45 treeR1_zeroAnc_c55 treeR1_zeroAnc_n58

private theorem treeR1_zeroAnc_n59_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 601 900 3 88 1 29 treeR1_zeroAnc_n59 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n59; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 900 (1220 - 7 * 3) = 900 by rfl,
      show min 88 ((1220 - max 601 1) / 7) = 88 by rfl, show min 29 (88 / 3) = 29 by rfl,
      show max 601 (max 1 ((3 - 29 + 1) / 2)) = 601 by rfl]
  rw [treeR1_zeroAnc_c55_ok, treeR1_zeroAnc_n58_ok]; rfl

private def treeR1_zeroAnc_c60 : RungNoAncTree :=
  (.leaf 1 1 4 53)

private theorem treeR1_zeroAnc_c60_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 901 1199 3 88 1 29 treeR1_zeroAnc_c60 = true := by
  decide +kernel

private def treeR1_zeroAnc_n61 : RungNoAncTree :=
  .splitB 900 treeR1_zeroAnc_n59 treeR1_zeroAnc_c60

private theorem treeR1_zeroAnc_n61_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 601 1199 3 174 1 58 treeR1_zeroAnc_n61 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n61; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 1199 (1220 - 7 * 3) = 1199 by rfl,
      show min 174 ((1220 - max 601 1) / 7) = 88 by rfl, show min 58 (88 / 3) = 29 by rfl,
      show max 601 (max 1 ((3 - 29 + 1) / 2)) = 601 by rfl]
  rw [treeR1_zeroAnc_n59_ok, treeR1_zeroAnc_c60_ok]; rfl

private def treeR1_zeroAnc_n62 : RungNoAncTree :=
  .splitB 600 treeR1_zeroAnc_n54 treeR1_zeroAnc_n61

private theorem treeR1_zeroAnc_n62_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 1 1199 3 174 1 58 treeR1_zeroAnc_n62 = true := by
  unfold checkRungZeroAncTree treeR1_zeroAnc_n62; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 1199 (1220 - 7 * 3) = 1199 by rfl,
      show min 174 ((1220 - max 1 1) / 7) = 174 by rfl, show min 58 (174 / 3) = 58 by rfl,
      show max 1 (max 1 ((3 - 58 + 1) / 2)) = 1 by rfl]
  rw [treeR1_zeroAnc_n54_ok, treeR1_zeroAnc_n61_ok]; rfl

def treeR1_zeroAnc : RungNoAncTree := treeR1_zeroAnc_n62

theorem treeR1_zeroAnc_ok :
    checkRungZeroAncTree 1220 180000000000 1 55 (10667, 4667, 0) 26 false 1 1199 3 174 1 58 treeR1_zeroAnc = true :=
  treeR1_zeroAnc_n62_ok

end Koala6978.Jet4.Subcase2bBudgets
