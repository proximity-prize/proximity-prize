import ProximityPrize.SubmissionLower.Jet4_Subcase2bBudgets

set_option autoImplicit false
set_option Elab.async false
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
