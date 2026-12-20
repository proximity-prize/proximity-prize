import ProximityPrize.SubmissionLower.Anchor25QCertBanks
import ProximityPrize.SubmissionLower.AnchorRankGroup15
import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup23
import ProximityPrize.SubmissionLower.AnchorRankGroup27
import ProximityPrize.SubmissionLower.AnchorRankGroup3
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank2
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank3
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank6
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank9

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

private def ivs_g7_2_10 : List AQInterval := [⟨8, 249, 5, 1295715, 1600982, 0, 0, 0⟩, ⟨8, 241, 4, 1600983, 1615193, 82646676740, 82104936892, 0⟩, ⟨8, 242, 4, 1615194, 2636991, 58333526390, 57547345806, 0⟩, ⟨8, 243, 4, 2636992, 2668796, 0, 0, 0⟩, ⟨8, 186, 0, 2668797, 4486000, 452886000000, 452796102129, 0⟩, ⟨8, 186, 0, 4486001, 4550000, 452886000000, 452796102129, 0⟩]
private def mask_g7_2_10 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_2_10 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_41, tailRank_81_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_2_10 : Nat → Nat × Nat × Nat × Nat
  | 8 => (403809, 63251930, 21244314, 11815878970)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g7_2_10 : checkProfileCanon true 10 7 2 ivs_g7_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2_10) (ySt := yStLit)
    (pSt := pSt_g7_2_10) (mask := mask_g7_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_2_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_41.symm)
    (by
      intro i hi
      simp only [mask_g7_2_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_274_81_41.symm)
    (by decide +kernel)

private def ivs_g8_2_10 : List AQInterval := [⟨8, 249, 4, 1291967, 2667048, 30709909022, 29929211726, 0⟩, ⟨8, 249, 4, 2667049, 2681478, 0, 0, 0⟩, ⟨8, 202, 1, 2681479, 4486000, 314741708544, 314563524225, 0⟩, ⟨8, 202, 1, 4486001, 4550000, 314741708544, 314563524225, 0⟩]
private def mask_g8_2_10 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_2_10 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_41, tailRank_80_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_2_10 : Nat → Nat × Nat × Nat × Nat
  | 8 => (395035, 61785155, 20533620, 11536576925)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g8_2_10 : checkProfileCanon true 10 8 2 ivs_g8_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2_10) (ySt := yStLit)
    (pSt := pSt_g8_2_10) (mask := mask_g8_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_2_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_41.symm)
    (by
      intro i hi
      simp only [mask_g8_2_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_274_80_41.symm)
    (by decide +kernel)

private def ivs_g7_2_11 : List AQInterval := [⟨13, 273, 5, 1426786, 2515600, 2818406058, 1684496518, 0⟩, ⟨13, 273, 5, 2515601, 2520070, 0, 0, 0⟩, ⟨13, 273, 4, 2520071, 2523928, 0, 0, 0⟩, ⟨13, 257, 3, 2523929, 4176492, 251321409845, 250616288307, 0⟩, ⟨13, 257, 3, 4176493, 4185043, 0, 0, 0⟩, ⟨13, 186, 0, 4185044, 4486000, 0, 0, 0⟩, ⟨13, 186, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_2_11 (i : Nat) : Bool := (i == 13)
private def pTbl_g7_2_11 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_86_41, tailRank_86_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_2_11 : Nat → Nat × Nat × Nat × Nat
  | 13 => (477204, 78903685, 26629869, 15549403345)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g7_2_11 : checkProfileCanon true 11 7 2 ivs_g7_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2_11) (ySt := yStLit)
    (pSt := pSt_g7_2_11) (mask := mask_g7_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_2_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_41.symm)
    (by
      intro i hi
      simp only [mask_g7_2_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_289_86_41.symm)
    (by decide +kernel)

private def ivs_g8_2_11 : List AQInterval := [⟨8, 252, 4, 1423038, 2812503, 12575921262, 11798823562, 0⟩, ⟨8, 252, 4, 2812504, 2825178, 0, 0, 0⟩, ⟨8, 203, 1, 2825179, 4486000, 308017708544, 307840858939, 0⟩, ⟨8, 203, 1, 4486001, 4550000, 308017708544, 307840858939, 0⟩]
private def mask_g8_2_11 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_2_11 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_41, tailRank_80_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_2_11 : Nat → Nat × Nat × Nat × Nat
  | 8 => (393354, 61324561, 20444240, 11410374169)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g8_2_11 : checkProfileCanon true 11 8 2 ivs_g8_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2_11) (ySt := yStLit)
    (pSt := pSt_g8_2_11) (mask := mask_g8_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_2_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_41.symm)
    (by
      intro i hi
      simp only [mask_g8_2_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_273_80_41.symm)
    (by decide +kernel)

private def ivs_g7_2_12 : List AQInterval := [⟨13, 274, 5, 1557857, 2412982, 0, 0, 0⟩, ⟨13, 274, 4, 2412983, 2430918, 0, 0, 0⟩, ⟨13, 276, 4, 2430919, 3772247, 0, 0, 0⟩, ⟨13, 276, 3, 3772248, 3774462, 0, 0, 0⟩, ⟨13, 186, 0, 3774463, 4486000, 0, 0, 0⟩, ⟨13, 186, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_2_12 (i : Nat) : Bool := (i == 13)
private def pTbl_g7_2_12 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_86_41, tailRank_86_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_2_12 : Nat → Nat × Nat × Nat × Nat
  | 13 => (475272, 78345337, 26519528, 15388040773)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g7_2_12 : checkProfileCanon true 12 7 2 ivs_g7_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2_12) (ySt := yStLit)
    (pSt := pSt_g7_2_12) (mask := mask_g7_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_2_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_41.symm)
    (by
      intro i hi
      simp only [mask_g7_2_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_288_86_41.symm)
    (by decide +kernel)

private def ivs_g8_2_12 : List AQInterval := [⟨8, 256, 4, 1554109, 2920000, 2788081941, 2012927127, 0⟩, ⟨8, 256, 4, 2920001, 2936743, 496434852, 0, 0⟩, ⟨8, 256, 3, 2936744, 2941251, 496434852, 0, 0⟩, ⟨8, 205, 1, 2941252, 4486000, 303969706520, 303792856915, 0⟩, ⟨8, 205, 1, 4486001, 4550000, 303969706520, 303792856915, 0⟩]
private def mask_g8_2_12 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_2_12 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_41, tailRank_80_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_2_12 : Nat → Nat × Nat × Nat × Nat
  | 8 => (391673, 60865648, 20354860, 11285090920)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g8_2_12 : checkProfileCanon true 12 8 2 ivs_g8_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2_12) (ySt := yStLit)
    (pSt := pSt_g8_2_12) (mask := mask_g8_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_2_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_41.symm)
    (by
      intro i hi
      simp only [mask_g8_2_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_272_80_41.symm)
    (by decide +kernel)

private def ivs_g7_2_13 : List AQInterval := [⟨13, 262, 5, 1688928, 1807962, 0, 0, 0⟩, ⟨13, 263, 5, 1807963, 1853422, 0, 0, 0⟩, ⟨13, 264, 5, 1853423, 1893863, 0, 0, 0⟩, ⟨13, 265, 5, 1893864, 1929302, 0, 0, 0⟩, ⟨13, 266, 5, 1929303, 1959756, 0, 0, 0⟩, ⟨13, 258, 4, 1959757, 2658906, 195414474339, 194789391884, 0⟩, ⟨8, 250, 3, 2658907, 4361807, 79648162829, 79051401634, 0⟩, ⟨8, 250, 3, 4361808, 4375670, 0, 0, 0⟩, ⟨8, 174, 0, 4375671, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_2_13 (i : Nat) : Bool := (i == 8) || (i == 13)
private def pTbl_g7_2_13 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_41, tailRank_81_41)
  | 13 => (baseRank_86_41, tailRank_86_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_2_13 : Nat → Nat × Nat × Nat × Nat
  | 8 => (398643, 61841612, 20966211, 11430858712)
  | 13 => (473340, 77788921, 26409187, 15227792965)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g7_2_13 : checkProfileCanon true 13 7 2 ivs_g7_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2_13) (ySt := yStLit)
    (pSt := pSt_g7_2_13) (mask := mask_g7_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_2_13, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_81_41.symm
      · exact rank_eq_86_41.symm)
    (by
      intro i hi
      simp only [mask_g7_2_13, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_271_81_41.symm
      · exact groupStats_287_86_41.symm)
    (by decide +kernel)

private def ivs_g8_2_13 : List AQInterval := [⟨8, 258, 4, 1685180, 2849919, 0, 0, 0⟩, ⟨8, 258, 3, 2849920, 2863704, 65926980720, 65509239852, 0⟩, ⟨8, 222, 2, 2863705, 4486000, 123874689861, 123462800046, 0⟩, ⟨8, 222, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_2_13 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_2_13 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_41, tailRank_80_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_2_13 : Nat → Nat × Nat × Nat × Nat
  | 8 => (389992, 60408416, 20265480, 11160723816)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g8_2_13 : checkProfileCanon true 13 8 2 ivs_g8_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2_13) (ySt := yStLit)
    (pSt := pSt_g8_2_13) (mask := mask_g8_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_2_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_41.symm)
    (by
      intro i hi
      simp only [mask_g8_2_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_271_80_41.symm)
    (by decide +kernel)

private def ivs_g7_2_14 : List AQInterval := [⟨8, 255, 4, 1819999, 2947132, 51102289320, 50317544136, 0⟩, ⟨8, 255, 4, 2947133, 2975314, 0, 0, 0⟩, ⟨8, 221, 2, 2975315, 4486000, 142504166548, 142088578782, 0⟩, ⟨8, 221, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_2_14 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_2_14 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_41, tailRank_81_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_2_14 : Nat → Nat × Nat × Nat × Nat
  | 8 => (396921, 61374950, 20873510, 11304393310)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g7_2_14 : checkProfileCanon true 14 7 2 ivs_g7_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2_14) (ySt := yStLit)
    (pSt := pSt_g7_2_14) (mask := mask_g7_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_2_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_41.symm)
    (by
      intro i hi
      simp only [mask_g7_2_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_270_81_41.symm)
    (by decide +kernel)

private def ivs_g8_2_14 : List AQInterval := [⟨8, 253, 4, 1816251, 2408489, 0, 0, 0⟩, ⟨8, 246, 3, 2408490, 2436263, 83911016556, 83503932756, 0⟩, ⟨8, 247, 3, 2436264, 3964849, 64903897200, 64310062742, 0⟩, ⟨8, 247, 3, 3964850, 3978698, 0, 0, 0⟩, ⟨8, 174, 0, 3978699, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_2_14 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_2_14 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_41, tailRank_80_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_2_14 : Nat → Nat × Nat × Nat × Nat
  | 8 => (388311, 59952865, 20176100, 11037269495)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g8_2_14 : checkProfileCanon true 14 8 2 ivs_g8_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2_14) (ySt := yStLit)
    (pSt := pSt_g8_2_14) (mask := mask_g8_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_2_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_41.symm)
    (by
      intro i hi
      simp only [mask_g8_2_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_270_80_41.symm)
    (by decide +kernel)

private def ivs_g7_2_15 : List AQInterval := [⟨8, 259, 4, 1951070, 3152299, 30015995801, 29235436247, 0⟩, ⟨8, 259, 4, 3152300, 3173257, 0, 0, 0⟩, ⟨8, 221, 2, 3173258, 4486000, 119329823584, 118918835924, 0⟩, ⟨8, 221, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_2_15 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_2_15 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_41, tailRank_81_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_2_15 : Nat → Nat × Nat × Nat × Nat
  | 8 => (395199, 60910010, 20780809, 11178859510)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g7_2_15 : checkProfileCanon true 15 7 2 ivs_g7_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2_15) (ySt := yStLit)
    (pSt := pSt_g7_2_15) (mask := mask_g7_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_2_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_41.symm)
    (by
      intro i hi
      simp only [mask_g7_2_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_269_81_41.symm)
    (by decide +kernel)

private def ivs_g8_2_15 : List AQInterval := [⟨13, 275, 4, 1947322, 3270875, 24291665692, 23382350893, 0⟩, ⟨13, 275, 4, 3270876, 3288687, 0, 0, 0⟩, ⟨13, 235, 2, 3288688, 4486000, 294814377929, 294331665677, 0⟩, ⟨13, 235, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_2_15 (i : Nat) : Bool := (i == 13)
private def pTbl_g8_2_15 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_85_41, tailRank_85_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_2_15 : Nat → Nat × Nat × Nat × Nat
  | 13 => (460215, 75061980, 25392059, 14589076320)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g8_2_15 : checkProfileCanon true 15 8 2 ivs_g8_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2_15) (ySt := yStLit)
    (pSt := pSt_g8_2_15) (mask := mask_g8_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_2_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_41.symm)
    (by
      intro i hi
      simp only [mask_g8_2_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_285_85_41.symm)
    (by decide +kernel)

private def ivs_g7_2_16 : List AQInterval := [⟨8, 263, 4, 2082141, 3315122, 14240277136, 13462849062, 0⟩, ⟨8, 263, 4, 3315123, 3333630, 0, 0, 0⟩, ⟨8, 222, 2, 3333631, 4486000, 114424569880, 114014555913, 0⟩, ⟨8, 222, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_2_16 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_2_16 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_41, tailRank_81_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_2_16 : Nat → Nat × Nat × Nat × Nat
  | 8 => (393477, 60446792, 20688108, 11054253868)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g7_2_16 : checkProfileCanon true 16 7 2 ivs_g7_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2_16) (ySt := yStLit)
    (pSt := pSt_g7_2_16) (mask := mask_g7_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_2_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_41.symm)
    (by
      intro i hi
      simp only [mask_g7_2_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_268_81_41.symm)
    (by decide +kernel)

private def ivs_g8_2_16 : List AQInterval := [⟨13, 279, 4, 2078393, 3363830, 5731311205, 4823838522, 0⟩, ⟨13, 279, 4, 3363831, 3382045, 229560328, 0, 0⟩, ⟨13, 279, 3, 3382046, 3387481, 152894806039, 152405628594, 0⟩, ⟨13, 236, 2, 3387482, 4486000, 299490036144, 299006859833, 0⟩, ⟨13, 236, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_2_16 (i : Nat) : Bool := (i == 13)
private def pTbl_g8_2_16 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_85_41, tailRank_85_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_2_16 : Nat → Nat × Nat × Nat × Nat
  | 13 => (458325, 74523330, 25285330, 14435561070)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g8_2_16 : checkProfileCanon true 16 8 2 ivs_g8_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2_16) (ySt := yStLit)
    (pSt := pSt_g8_2_16) (mask := mask_g8_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_2_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_41.symm)
    (by
      intro i hi
      simp only [mask_g8_2_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_284_85_41.symm)
    (by decide +kernel)

private def ivs_g7_2_17 : List AQInterval := [⟨8, 267, 4, 2213212, 3445290, 2072834782, 1297821945, 0⟩, ⟨8, 267, 4, 3445291, 3454273, 158280357, 0, 0⟩, ⟨8, 267, 3, 3454274, 3458875, 158280357, 0, 0⟩, ⟨8, 223, 2, 3458876, 4486000, 113530519321, 113120682823, 0⟩, ⟨8, 223, 2, 4486001, 4550000, 113530519321, 113120682823, 0⟩]
private def mask_g7_2_17 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_2_17 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_41, tailRank_81_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_2_17 : Nat → Nat × Nat × Nat × Nat
  | 8 => (391755, 59985296, 20595407, 10930572940)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g7_2_17 : checkProfileCanon true 17 7 2 ivs_g7_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2_17) (ySt := yStLit)
    (pSt := pSt_g7_2_17) (mask := mask_g7_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_2_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_41.symm)
    (by
      intro i hi
      simp only [mask_g7_2_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_267_81_41.symm)
    (by decide +kernel)

private def ivs_g8_2_17 : List AQInterval := [⟨13, 280, 4, 2209464, 3273874, 0, 0, 0⟩, ⟨13, 277, 3, 3273875, 3289842, 145246819214, 144763631308, 0⟩, ⟨13, 264, 3, 3289843, 4486000, 0, 0, 0⟩, ⟨13, 282, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_2_17 (i : Nat) : Bool := (i == 13)
private def pTbl_g8_2_17 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_85_41, tailRank_85_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_2_17 : Nat → Nat × Nat × Nat × Nat
  | 13 => (456435, 73986570, 25178601, 14283121230)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g8_2_17 : checkProfileCanon true 17 8 2 ivs_g8_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2_17) (ySt := yStLit)
    (pSt := pSt_g8_2_17) (mask := mask_g8_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_2_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_41.symm)
    (by
      intro i hi
      simp only [mask_g8_2_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_283_85_41.symm)
    (by decide +kernel)

private def ivs_g7_2_18 : List AQInterval := [⟨8, 269, 4, 2344283, 3357278, 0, 0, 0⟩, ⟨8, 266, 3, 3357279, 3373741, 66986986656, 66571391970, 0⟩, ⟨8, 225, 2, 3373742, 4486000, 150896895591, 150479641868, 0⟩, ⟨8, 225, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_2_18 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_2_18 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_41, tailRank_81_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_2_18 : Nat → Nat × Nat × Nat × Nat
  | 8 => (390033, 59525522, 20502706, 10807813282)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g7_2_18 : checkProfileCanon true 18 7 2 ivs_g7_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2_18) (ySt := yStLit)
    (pSt := pSt_g7_2_18) (mask := mask_g7_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_2_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_41.symm)
    (by
      intro i hi
      simp only [mask_g7_2_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_266_81_41.symm)
    (by decide +kernel)

private def ivs_g8_2_18 : List AQInterval := [⟨13, 275, 4, 2340535, 2865805, 0, 0, 0⟩, ⟨13, 264, 3, 2865806, 2895199, 221142845748, 220662659162, 0⟩, ⟨13, 265, 3, 2895200, 4306228, 148306977980, 147612080625, 0⟩, ⟨13, 265, 3, 4306229, 4324177, 0, 0, 0⟩, ⟨13, 192, 0, 4324178, 4486000, 948780000000, 948685833585, 0⟩, ⟨13, 192, 0, 4486001, 4550000, 948780000000, 948685833585, 0⟩]
private def mask_g8_2_18 (i : Nat) : Bool := (i == 13)
private def pTbl_g8_2_18 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_85_41, tailRank_85_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_2_18 : Nat → Nat × Nat × Nat × Nat
  | 13 => (454545, 73451700, 25071872, 14131753020)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g8_2_18 : checkProfileCanon true 18 8 2 ivs_g8_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2_18) (ySt := yStLit)
    (pSt := pSt_g8_2_18) (mask := mask_g8_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_2_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_41.symm)
    (by
      intro i hi
      simp only [mask_g8_2_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_282_85_41.symm)
    (by decide +kernel)

private def ivs_g7_2_19 : List AQInterval := [⟨13, 284, 4, 2475354, 2866117, 97389715608, 96473145828, 0⟩, ⟨8, 249, 3, 2866118, 4079924, 72407965963, 71812641948, 0⟩, ⟨8, 249, 3, 4079925, 4098020, 0, 0, 0⟩, ⟨8, 186, 0, 4098021, 4486000, 425334000000, 425249571201, 0⟩, ⟨8, 186, 0, 4486001, 4550000, 425334000000, 425249571201, 0⟩]
private def mask_g7_2_19 (i : Nat) : Bool := (i == 8) || (i == 13)
private def pTbl_g7_2_19 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_41, tailRank_81_41)
  | 13 => (baseRank_86_41, tailRank_86_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_2_19 : Nat → Nat × Nat × Nat × Nat
  | 8 => (388311, 59067470, 20410005, 10685971450)
  | 13 => (461748, 74490997, 25747141, 14289499777)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g7_2_19 : checkProfileCanon true 19 7 2 ivs_g7_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2_19) (ySt := yStLit)
    (pSt := pSt_g7_2_19) (mask := mask_g7_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_2_19, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_81_41.symm
      · exact rank_eq_86_41.symm)
    (by
      intro i hi
      simp only [mask_g7_2_19, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_265_81_41.symm
      · exact groupStats_281_86_41.symm)
    (by decide +kernel)

private def ivs_g8_2_19 : List AQInterval := [⟨12, 291, 4, 2471606, 3727445, 1011433850, 0, 0⟩, ⟨12, 292, 4, 3727446, 3733935, 0, 0, 0⟩, ⟨12, 243, 2, 3733936, 4486000, 430367574606, 429798000205, 0⟩, ⟨12, 243, 2, 4486001, 4550000, 251135261280, 250817064192, 0⟩]
private def mask_g8_2_19 (i : Nat) : Bool := (i == 12)
private def pTbl_g8_2_19 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_92_45, tailRank_92_45)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_2_19 : Nat → Nat × Nat × Nat × Nat
  | 12 => (532128, 87926792, 31730041, 17201831192)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g8_2_19 : checkProfileCanon true 19 8 2 ivs_g8_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2_19) (ySt := yStLit)
    (pSt := pSt_g8_2_19) (mask := mask_g8_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_2_19, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_92_45.symm)
    (by
      intro i hi
      simp only [mask_g8_2_19, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_286_92_45.symm)
    (by decide +kernel)

private def ivs_g7_2_20 : List AQInterval := [⟨13, 286, 4, 2606425, 3800265, 9346612612, 8438781110, 0⟩, ⟨13, 286, 4, 3800266, 3818219, 0, 0, 0⟩, ⟨13, 240, 2, 3818220, 4486000, 372719322312, 372413287716, 0⟩, ⟨13, 240, 2, 4486001, 4550000, 372719322312, 372413287716, 0⟩]
private def mask_g7_2_20 (i : Nat) : Bool := (i == 13)
private def pTbl_g7_2_20 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_86_41, tailRank_86_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_2_20 : Nat → Nat × Nat × Nat × Nat
  | 13 => (459816, 73948105, 25636800, 14136947125)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g7_2_20 : checkProfileCanon true 20 7 2 ivs_g7_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2_20) (ySt := yStLit)
    (pSt := pSt_g7_2_20) (mask := mask_g7_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_2_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_41.symm)
    (by
      intro i hi
      simp only [mask_g7_2_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_280_86_41.symm)
    (by decide +kernel)

private def ivs_g8_2_20 : List AQInterval := [⟨12, 290, 4, 2602677, 3554536, 0, 0, 0⟩, ⟨12, 285, 3, 3554537, 3574399, 204838625672, 204272687086, 0⟩, ⟨12, 268, 3, 3574400, 4486000, 0, 0, 0⟩, ⟨12, 284, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_2_20 (i : Nat) : Bool := (i == 12)
private def pTbl_g8_2_20 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_92_45, tailRank_92_45)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_2_20 : Nat → Nat × Nat × Nat × Nat
  | 12 => (529920, 87295304, 31595008, 17021225624)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g8_2_20 : checkProfileCanon true 20 8 2 ivs_g8_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2_20) (ySt := yStLit)
    (pSt := pSt_g8_2_20) (mask := mask_g8_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_2_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_92_45.symm)
    (by
      intro i hi
      simp only [mask_g8_2_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_285_92_45.symm)
    (by decide +kernel)

private def ivs_g7_2_21 : List AQInterval := [⟨13, 291, 4, 2737496, 3874268, 4968812039, 4061415033, 0⟩, ⟨13, 291, 4, 3874269, 3893545, 0, 0, 0⟩, ⟨13, 292, 4, 3893546, 3899891, 0, 0, 0⟩, ⟨13, 241, 2, 3899892, 4486000, 377951317824, 377642982216, 0⟩, ⟨13, 241, 2, 4486001, 4550000, 377951317824, 377642982216, 0⟩]
private def mask_g7_2_21 (i : Nat) : Bool := (i == 13)
private def pTbl_g7_2_21 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_86_41, tailRank_86_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_2_21 : Nat → Nat × Nat × Nat × Nat
  | 13 => (457884, 73407145, 25526459, 13985478325)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g7_2_21 : checkProfileCanon true 21 7 2 ivs_g7_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2_21) (ySt := yStLit)
    (pSt := pSt_g7_2_21) (mask := mask_g7_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_2_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_41.symm)
    (by
      intro i hi
      simp only [mask_g7_2_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_279_86_41.symm)
    (by decide +kernel)

private def ivs_g8_2_21 : List AQInterval := [⟨9, 277, 4, 2733748, 2779647, 0, 0, 0⟩, ⟨9, 278, 4, 2779648, 3068139, 0, 0, 0⟩, ⟨9, 279, 4, 3068140, 3266847, 0, 0, 0⟩, ⟨9, 270, 3, 3266848, 3986497, 227730631769, 227164841661, 0⟩, ⟨8, 227, 2, 3986498, 4486000, 62749323962, 62349567532, 0⟩, ⟨8, 227, 2, 4486001, 4550000, 62749323962, 62349567532, 0⟩]
private def mask_g8_2_21 (i : Nat) : Bool := (i == 8) || (i == 9)
private def pTbl_g8_2_21 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_41, tailRank_80_41)
  | 9 => (baseRank_96_47, tailRank_96_47)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_2_21 : Nat → Nat × Nat × Nat × Nat
  | 8 => (376544, 56811076, 19550440, 10198364764)
  | 9 => (561600, 91903000, 34882784, 17713951400)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g8_2_21 : checkProfileCanon true 21 8 2 ivs_g8_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2_21) (ySt := yStLit)
    (pSt := pSt_g8_2_21) (mask := mask_g8_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_2_21, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_80_41.symm
      · exact rank_eq_96_47.symm)
    (by
      intro i hi
      simp only [mask_g8_2_21, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_263_80_41.symm
      · exact groupStats_281_96_47.symm)
    (by decide +kernel)

private def ivs_g7_2_22 : List AQInterval := [⟨13, 288, 4, 2868567, 3655910, 0, 0, 0⟩, ⟨13, 282, 3, 3655911, 3680379, 171174825826, 170691689530, 0⟩, ⟨13, 265, 3, 3680380, 4486000, 0, 0, 0⟩, ⟨13, 265, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_2_22 (i : Nat) : Bool := (i == 13)
private def pTbl_g7_2_22 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_86_41, tailRank_86_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_2_22 : Nat → Nat × Nat × Nat × Nat
  | 13 => (455952, 72868117, 25416118, 13835089513)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g7_2_22 : checkProfileCanon true 22 7 2 ivs_g7_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2_22) (ySt := yStLit)
    (pSt := pSt_g7_2_22) (mask := mask_g7_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_2_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_41.symm)
    (by
      intro i hi
      simp only [mask_g7_2_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_278_86_41.symm)
    (by decide +kernel)

private def ivs_g8_2_22 : List AQInterval := [⟨8, 260, 3, 2864819, 4294223, 47493983441, 46903604851, 0⟩, ⟨8, 260, 3, 4294224, 4329626, 0, 0, 0⟩, ⟨8, 228, 2, 4329627, 4486000, 48815459592, 48591227640, 0⟩, ⟨8, 228, 2, 4486001, 4550000, 48815459592, 48591227640, 0⟩]
private def mask_g8_2_22 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_2_22 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_41, tailRank_80_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_2_22 : Nat → Nat × Nat × Nat × Nat
  | 8 => (374863, 56368973, 19461060, 10082091675)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g8_2_22 : checkProfileCanon true 22 8 2 ivs_g8_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2_22) (ySt := yStLit)
    (pSt := pSt_g8_2_22) (mask := mask_g8_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_2_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_41.symm)
    (by
      intro i hi
      simp only [mask_g8_2_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_262_80_41.symm)
    (by decide +kernel)

private def ivs_g7_2_23 : List AQInterval := [⟨12, 302, 4, 2999638, 4238267, 15869745120, 14814449209, 0⟩, ⟨12, 302, 4, 4238268, 4267151, 0, 0, 0⟩, ⟨12, 246, 2, 4267152, 4486000, 402683224992, 402335580429, 0⟩, ⟨12, 246, 2, 4486001, 4550000, 402683224992, 402335580429, 0⟩]
private def mask_g7_2_23 (i : Nat) : Bool := (i == 12)
private def pTbl_g7_2_23 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_93_45, tailRank_93_45)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_2_23 : Nat → Nat × Nat × Nat × Nat
  | 12 => (533071, 87132878, 32098984, 16826822264)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g7_2_23 : checkProfileCanon true 23 7 2 ivs_g7_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2_23) (ySt := yStLit)
    (pSt := pSt_g7_2_23) (mask := mask_g7_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_2_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_93_45.symm)
    (by
      intro i hi
      simp only [mask_g7_2_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_282_93_45.symm)
    (by decide +kernel)

private def ivs_g8_2_23 : List AQInterval := [⟨8, 262, 3, 2995890, 4486000, 26530751404, 25944534015, 0⟩, ⟨8, 262, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_2_23 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_2_23 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_41, tailRank_80_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_2_23 : Nat → Nat × Nat × Nat × Nat
  | 8 => (373182, 55928551, 19371680, 9966701111)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g8_2_23 : checkProfileCanon true 23 8 2 ivs_g8_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2_23) (ySt := yStLit)
    (pSt := pSt_g8_2_23) (mask := mask_g8_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_2_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_41.symm)
    (by
      intro i hi
      simp only [mask_g8_2_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_261_80_41.symm)
    (by decide +kernel)

private def ivs_g7_2_24 : List AQInterval := [⟨12, 305, 4, 3130709, 4223108, 0, 0, 0⟩, ⟨12, 298, 3, 4223109, 4239884, 166022618172, 165457554574, 0⟩, ⟨12, 248, 2, 4239885, 4486000, 415307214624, 414954201033, 0⟩, ⟨12, 248, 2, 4486001, 4550000, 415307214624, 414954201033, 0⟩]
private def mask_g7_2_24 (i : Nat) : Bool := (i == 12)
private def pTbl_g7_2_24 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_93_45, tailRank_93_45)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_2_24 : Nat → Nat × Nat × Nat × Nat
  | 12 => (530817, 86497250, 31959673, 16647575168)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g7_2_24 : checkProfileCanon true 24 7 2 ivs_g7_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2_24) (ySt := yStLit)
    (pSt := pSt_g7_2_24) (mask := mask_g7_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_2_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_93_45.symm)
    (by
      intro i hi
      simp only [mask_g7_2_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_281_93_45.symm)
    (by decide +kernel)

private def ivs_g8_2_24 : List AQInterval := [⟨8, 260, 3, 3126961, 4486000, 0, 0, 0⟩, ⟨8, 270, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_2_24 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_2_24 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_41, tailRank_80_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_2_24 : Nat → Nat × Nat × Nat × Nat
  | 8 => (371501, 55489810, 19282300, 9852189710)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g8_2_24 : checkProfileCanon true 24 8 2 ivs_g8_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2_24) (ySt := yStLit)
    (pSt := pSt_g8_2_24) (mask := mask_g8_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_2_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_41.symm)
    (by
      intro i hi
      simp only [mask_g8_2_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_260_80_41.symm)
    (by decide +kernel)

private def ivs_g7_2_25 : List AQInterval := [⟨12, 298, 4, 3261780, 3813905, 0, 0, 0⟩, ⟨12, 288, 3, 3813906, 3851320, 215202648306, 214644666791, 0⟩, ⟨12, 269, 3, 3851321, 4486000, 0, 0, 0⟩, ⟨12, 283, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_2_25 (i : Nat) : Bool := (i == 12)
private def pTbl_g7_2_25 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_93_45, tailRank_93_45)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_2_25 : Nat → Nat × Nat × Nat × Nat
  | 12 => (528563, 85863876, 31820362, 16469597074)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g7_2_25 : checkProfileCanon true 25 7 2 ivs_g7_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2_25) (ySt := yStLit)
    (pSt := pSt_g7_2_25) (mask := mask_g7_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_2_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_93_45.symm)
    (by
      intro i hi
      simp only [mask_g7_2_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_280_93_45.symm)
    (by decide +kernel)

private def ivs_g8_2_25 : List AQInterval := [⟨8, 262, 3, 3258032, 4486000, 0, 0, 0⟩, ⟨8, 270, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_2_25 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_2_25 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_41, tailRank_80_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_2_25 : Nat → Nat × Nat × Nat × Nat
  | 8 => (369820, 55052750, 19192920, 9738554110)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g8_2_25 : checkProfileCanon true 25 8 2 ivs_g8_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2_25) (ySt := yStLit)
    (pSt := pSt_g8_2_25) (mask := mask_g8_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_2_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_41.symm)
    (by
      intro i hi
      simp only [mask_g8_2_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_259_80_41.symm)
    (by decide +kernel)

private def ivs_g7_2_26 : List AQInterval := [⟨8, 260, 3, 3392851, 4486000, 40065748038, 39476843952, 0⟩, ⟨8, 260, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_2_26 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_2_26 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_41, tailRank_81_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_2_26 : Nat → Nat × Nat × Nat × Nat
  | 8 => (376257, 55909322, 19761098, 9858488458)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g7_2_26 : checkProfileCanon true 26 7 2 ivs_g7_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2_26) (ySt := yStLit)
    (pSt := pSt_g7_2_26) (mask := mask_g7_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_2_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_41.symm)
    (by
      intro i hi
      simp only [mask_g7_2_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_258_81_41.symm)
    (by decide +kernel)

private def ivs_g8_2_26 : List AQInterval := [⟨8, 263, 3, 3389103, 4486000, 0, 0, 0⟩, ⟨8, 270, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_2_26 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_2_26 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_41, tailRank_80_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_2_26 : Nat → Nat × Nat × Nat × Nat
  | 8 => (368139, 54617371, 19103540, 9625790949)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g8_2_26 : checkProfileCanon true 26 8 2 ivs_g8_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2_26) (ySt := yStLit)
    (pSt := pSt_g8_2_26) (mask := mask_g8_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_2_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_41.symm)
    (by
      intro i hi
      simp only [mask_g8_2_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_258_80_41.symm)
    (by decide +kernel)

private def ivs_g7_2_27 : List AQInterval := [⟨8, 260, 3, 3523922, 4486000, 26895015852, 26308726157, 0⟩, ⟨8, 260, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_2_27 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_2_27 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_41, tailRank_81_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_2_27 : Nat → Nat × Nat × Nat × Nat
  | 8 => (374535, 55465046, 19668397, 9743865250)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g7_2_27 : checkProfileCanon true 27 7 2 ivs_g7_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2_27) (ySt := yStLit)
    (pSt := pSt_g7_2_27) (mask := mask_g7_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_2_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_41.symm)
    (by
      intro i hi
      simp only [mask_g7_2_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_257_81_41.symm)
    (by decide +kernel)

private def ivs_g8_2_27 : List AQInterval := [⟨8, 265, 3, 3520174, 4486000, 0, 0, 0⟩, ⟨8, 270, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_2_27 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_2_27 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_41, tailRank_80_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_2_27 : Nat → Nat × Nat × Nat × Nat
  | 8 => (366458, 54183673, 19014160, 9513896865)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g8_2_27 : checkProfileCanon true 27 8 2 ivs_g8_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2_27) (ySt := yStLit)
    (pSt := pSt_g8_2_27) (mask := mask_g8_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_2_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_41.symm)
    (by
      intro i hi
      simp only [mask_g8_2_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_257_80_41.symm)
    (by decide +kernel)

private def ivs_g7_2_28 : List AQInterval := [⟨8, 260, 3, 3654993, 4486000, 13382788872, 12799181354, 0⟩, ⟨8, 260, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_2_28 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_2_28 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_41, tailRank_81_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_2_28 : Nat → Nat × Nat × Nat × Nat
  | 8 => (372813, 55022492, 19575696, 9630128872)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g7_2_28 : checkProfileCanon true 28 7 2 ivs_g7_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2_28) (ySt := yStLit)
    (pSt := pSt_g7_2_28) (mask := mask_g7_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_2_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_41.symm)
    (by
      intro i hi
      simp only [mask_g7_2_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_256_81_41.symm)
    (by decide +kernel)

private def ivs_g8_2_28 : List AQInterval := [⟨8, 269, 3, 3651245, 4486000, 0, 0, 0⟩, ⟨8, 270, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_2_28 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_2_28 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_41, tailRank_80_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_2_28 : Nat → Nat × Nat × Nat × Nat
  | 8 => (364777, 53751656, 18924780, 9402868496)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g8_2_28 : checkProfileCanon true 28 8 2 ivs_g8_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2_28) (ySt := yStLit)
    (pSt := pSt_g8_2_28) (mask := mask_g8_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_2_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_41.symm)
    (by
      intro i hi
      simp only [mask_g8_2_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_256_80_41.symm)
    (by decide +kernel)

private def ivs_g7_2_29 : List AQInterval := [⟨8, 261, 3, 3786064, 4486000, 0, 0, 0⟩, ⟨8, 269, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_2_29 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_2_29 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_41, tailRank_81_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_2_29 : Nat → Nat × Nat × Nat × Nat
  | 8 => (371091, 54581660, 19482995, 9517275880)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g7_2_29 : checkProfileCanon true 29 7 2 ivs_g7_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2_29) (ySt := yStLit)
    (pSt := pSt_g7_2_29) (mask := mask_g7_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_2_29, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_41.symm)
    (by
      intro i hi
      simp only [mask_g7_2_29, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_255_81_41.symm)
    (by decide +kernel)

private def ivs_g8_2_29 : List AQInterval := [⟨2, 192, 2, 3782316, 4486000, 19139701030, 19019110295, 0⟩, ⟨2, 192, 2, 4486001, 4550000, 19139701030, 19019110295, 0⟩]
private def mask_g8_2_29 (i : Nat) : Bool := (i == 2)
private def pTbl_g8_2_29 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_63_29, tailRank_63_29)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_2_29 : Nat → Nat × Nat × Nat × Nat
  | 2 => (158025, 16697275, 6406890, 2076457775)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g8_2_29 : checkProfileCanon true 29 8 2 ivs_g8_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2_29) (ySt := yStLit)
    (pSt := pSt_g8_2_29) (mask := mask_g8_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_2_29, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_63_29.symm)
    (by
      intro i hi
      simp only [mask_g8_2_29, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_181_63_29.symm)
    (by decide +kernel)

private def ivs_g7_2_30 : List AQInterval := [⟨8, 263, 3, 3917135, 4486000, 0, 0, 0⟩, ⟨8, 263, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_2_30 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_2_30 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_41, tailRank_81_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_2_30 : Nat → Nat × Nat × Nat × Nat
  | 8 => (369369, 54142550, 19390294, 9405302830)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g7_2_30 : checkProfileCanon true 30 7 2 ivs_g7_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2_30) (ySt := yStLit)
    (pSt := pSt_g7_2_30) (mask := mask_g7_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_2_30, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_41.symm)
    (by
      intro i hi
      simp only [mask_g7_2_30, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_254_81_41.symm)
    (by decide +kernel)

private def ivs_g8_2_30 : List AQInterval := [⟨2, 192, 2, 3913387, 4486000, 14486833482, 14302572354, 0⟩, ⟨2, 192, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_2_30 (i : Nat) : Bool := (i == 2)
private def pTbl_g8_2_30 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_63_29, tailRank_63_29)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_2_30 : Nat → Nat × Nat × Nat × Nat
  | 2 => (156975, 16507225, 6363085, 2042058725)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g8_2_30 : checkProfileCanon true 30 8 2 ivs_g8_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2_30) (ySt := yStLit)
    (pSt := pSt_g8_2_30) (mask := mask_g8_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_2_30, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_63_29.symm)
    (by
      intro i hi
      simp only [mask_g8_2_30, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_180_63_29.symm)
    (by decide +kernel)

private def ivs_g7_2_31 : List AQInterval := [⟨8, 265, 3, 4048206, 4486000, 0, 0, 0⟩, ⟨8, 265, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_2_31 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_2_31 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_41, tailRank_81_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_2_31 : Nat → Nat × Nat × Nat × Nat
  | 8 => (367647, 53705162, 19297593, 9294206278)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g7_2_31 : checkProfileCanon true 31 7 2 ivs_g7_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2_31) (ySt := yStLit)
    (pSt := pSt_g7_2_31) (mask := mask_g7_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_2_31, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_41.symm)
    (by
      intro i hi
      simp only [mask_g7_2_31, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_253_81_41.symm)
    (by decide +kernel)

private def ivs_g8_2_31 : List AQInterval := [⟨2, 193, 2, 4044458, 4486000, 0, 0, 0⟩, ⟨2, 193, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_2_31 (i : Nat) : Bool := (i == 2)
private def pTbl_g8_2_31 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_63_29, tailRank_63_29)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_2_31 : Nat → Nat × Nat × Nat × Nat
  | 2 => (155925, 16318225, 6319280, 2008038725)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g8_2_31 : checkProfileCanon true 31 8 2 ivs_g8_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2_31) (ySt := yStLit)
    (pSt := pSt_g8_2_31) (mask := mask_g8_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_2_31, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_63_29.symm)
    (by
      intro i hi
      simp only [mask_g8_2_31, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_179_63_29.symm)
    (by decide +kernel)

private def ivs_g7_2_32 : List AQInterval := [⟨8, 268, 3, 4179277, 4486000, 0, 0, 0⟩, ⟨8, 268, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_2_32 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_2_32 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_41, tailRank_81_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_2_32 : Nat → Nat × Nat × Nat × Nat
  | 8 => (365925, 53269496, 19204892, 9183982780)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g7_2_32 : checkProfileCanon true 32 7 2 ivs_g7_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2_32) (ySt := yStLit)
    (pSt := pSt_g7_2_32) (mask := mask_g7_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_2_32, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_41.symm)
    (by
      intro i hi
      simp only [mask_g7_2_32, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_252_81_41.symm)
    (by decide +kernel)

private def ivs_g8_2_32 : List AQInterval := [⟨2, 194, 2, 4175529, 4486000, 0, 0, 0⟩, ⟨2, 194, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_2_32 (i : Nat) : Bool := (i == 2)
private def pTbl_g8_2_32 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_63_29, tailRank_63_29)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_2_32 : Nat → Nat × Nat × Nat × Nat
  | 2 => (154875, 16130275, 6275475, 1974395675)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g8_2_32 : checkProfileCanon true 32 8 2 ivs_g8_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2_32) (ySt := yStLit)
    (pSt := pSt_g8_2_32) (mask := mask_g8_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_2_32, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_63_29.symm)
    (by
      intro i hi
      simp only [mask_g8_2_32, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_178_63_29.symm)
    (by decide +kernel)

private def ivs_g7_2_5 : List AQInterval := [⟨8, 238, 5, 640360, 1736212, 57373457051, 56393816696, 0⟩, ⟨8, 238, 5, 1736213, 1757434, 0, 0, 0⟩, ⟨8, 199, 1, 1757435, 4486000, 373311704496, 373120286976, 0⟩, ⟨8, 199, 1, 4486001, 4550000, 373311704496, 373120286976, 0⟩]
private def mask_g7_2_5 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_2_5 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_41, tailRank_81_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_2_5 : Nat → Nat × Nat × Nat × Nat
  | 8 => (412419, 65636900, 21707819, 12476532880)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g7_2_5 : checkProfileCanon true 5 7 2 ivs_g7_2_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2_5) (ySt := yStLit)
    (pSt := pSt_g7_2_5) (mask := mask_g7_2_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_2_5, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_41.symm)
    (by
      intro i hi
      simp only [mask_g7_2_5, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_279_81_41.symm)
    (by decide +kernel)

private def ivs_g7_2_6 : List AQInterval := [⟨8, 243, 5, 771431, 1912118, 36560820242, 35585311195, 0⟩, ⟨8, 243, 5, 1912119, 1930016, 0, 0, 0⟩, ⟨8, 199, 1, 1930017, 4486000, 363583706520, 363395023536, 0⟩, ⟨8, 199, 1, 4486001, 4550000, 363583706520, 363395023536, 0⟩]
private def mask_g7_2_6 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_2_6 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_41, tailRank_81_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_2_6 : Nat → Nat × Nat × Nat × Nat
  | 8 => (410697, 65156462, 21615118, 12342490678)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g7_2_6 : checkProfileCanon true 6 7 2 ivs_g7_2_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2_6) (ySt := yStLit)
    (pSt := pSt_g7_2_6) (mask := mask_g7_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_2_6, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_41.symm)
    (by
      intro i hi
      simp only [mask_g7_2_6, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_278_81_41.symm)
    (by decide +kernel)

private def ivs_g8_2_6 : List AQInterval := [⟨8, 236, 5, 767683, 1048882, 0, 0, 0⟩, ⟨8, 235, 4, 1048883, 1056818, 81596629138, 81036199721, 0⟩, ⟨8, 235, 4, 1056819, 2238174, 60626915049, 59840279227, 0⟩, ⟨8, 235, 4, 2238175, 2250821, 0, 0, 0⟩, ⟨8, 184, 0, 2250822, 4486000, 443784000000, 443695908876, 0⟩, ⟨8, 184, 0, 4486001, 4550000, 443784000000, 443695908876, 0⟩]
private def mask_g8_2_6 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_2_6 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_41, tailRank_80_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_2_6 : Nat → Nat × Nat × Nat × Nat
  | 8 => (401759, 63644341, 20891140, 12050650259)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g8_2_6 : checkProfileCanon true 6 8 2 ivs_g8_2_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2_6) (ySt := yStLit)
    (pSt := pSt_g8_2_6) (mask := mask_g8_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_2_6, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_41.symm)
    (by
      intro i hi
      simp only [mask_g8_2_6, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_278_80_41.symm)
    (by decide +kernel)

private def ivs_g7_2_7 : List AQInterval := [⟨8, 247, 5, 902502, 2058829, 15281685961, 14310400822, 0⟩, ⟨8, 247, 5, 2058830, 2074825, 0, 0, 0⟩, ⟨8, 200, 1, 2074826, 4486000, 356695706520, 356508390804, 0⟩, ⟨8, 200, 1, 4486001, 4550000, 356695706520, 356508390804, 0⟩]
private def mask_g7_2_7 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_2_7 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_41, tailRank_81_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_2_7 : Nat → Nat × Nat × Nat × Nat
  | 8 => (408975, 64677746, 21522417, 12209407630)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g7_2_7 : checkProfileCanon true 7 7 2 ivs_g7_2_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2_7) (ySt := yStLit)
    (pSt := pSt_g7_2_7) (mask := mask_g7_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_2_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_41.symm)
    (by
      intro i hi
      simp only [mask_g7_2_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_277_81_41.symm)
    (by decide +kernel)

private def ivs_g8_2_7 : List AQInterval := [⟨8, 233, 5, 898754, 996581, 0, 0, 0⟩, ⟨8, 233, 4, 996582, 2001745, 77274978648, 76485038186, 0⟩, ⟨8, 218, 2, 2001746, 4112474, 210796682585, 210367538754, 0⟩, ⟨8, 218, 2, 4112475, 4126493, 0, 0, 0⟩, ⟨8, 174, 0, 4126494, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_2_7 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_2_7 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_41, tailRank_80_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_2_7 : Nat → Nat × Nat × Nat × Nat
  | 8 => (400078, 63177023, 20801760, 11920735855)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g8_2_7 : checkProfileCanon true 7 8 2 ivs_g8_2_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2_7) (ySt := yStLit)
    (pSt := pSt_g8_2_7) (mask := mask_g8_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_2_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_41.symm)
    (by
      intro i hi
      simp only [mask_g8_2_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_277_80_41.symm)
    (by decide +kernel)

private def ivs_g7_2_8 : List AQInterval := [⟨8, 251, 5, 1033573, 2154201, 0, 0, 0⟩, ⟨8, 251, 4, 2154202, 2157993, 0, 0, 0⟩, ⟨8, 218, 2, 2157994, 4486000, 196911964739, 196485577024, 0⟩, ⟨8, 218, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_2_8 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_2_8 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_41, tailRank_81_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_2_8 : Nat → Nat × Nat × Nat × Nat
  | 8 => (407253, 64200752, 21429716, 12077280292)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g7_2_8 : checkProfileCanon true 8 7 2 ivs_g7_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2_8) (ySt := yStLit)
    (pSt := pSt_g7_2_8) (mask := mask_g7_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_2_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_41.symm)
    (by
      intro i hi
      simp only [mask_g7_2_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_276_81_41.symm)
    (by decide +kernel)

private def ivs_g8_2_8 : List AQInterval := [⟨8, 241, 4, 1029825, 2268313, 69847317675, 69058851603, 0⟩, ⟨8, 241, 4, 2268314, 2315716, 0, 0, 0⟩, ⟨8, 203, 1, 2315717, 4486000, 336217702472, 336032844583, 0⟩, ⟨8, 203, 1, 4486001, 4550000, 336217702472, 336032844583, 0⟩]
private def mask_g8_2_8 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_2_8 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_41, tailRank_80_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_2_8 : Nat → Nat × Nat × Nat × Nat
  | 8 => (398397, 62711386, 20712380, 11791754406)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g8_2_8 : checkProfileCanon true 8 8 2 ivs_g8_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2_8) (ySt := yStLit)
    (pSt := pSt_g8_2_8) (mask := mask_g8_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_2_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_41.symm)
    (by
      intro i hi
      simp only [mask_g8_2_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_276_80_41.symm)
    (by decide +kernel)

private def ivs_g7_2_9 : List AQInterval := [⟨8, 248, 5, 1164644, 1933968, 0, 0, 0⟩, ⟨8, 247, 5, 1933969, 1937351, 0, 0, 0⟩, ⟨8, 248, 4, 1937352, 1959786, 0, 0, 0⟩, ⟨8, 254, 4, 1959787, 3318404, 11162003295, 10385186258, 0⟩, ⟨8, 254, 4, 3318405, 3325406, 0, 0, 0⟩, ⟨8, 174, 0, 3325407, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_2_9 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_2_9 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_41, tailRank_81_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_2_9 : Nat → Nat × Nat × Nat × Nat
  | 8 => (405531, 63725480, 21337015, 11946105220)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g7_2_9 : checkProfileCanon true 9 7 2 ivs_g7_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2_9) (ySt := yStLit)
    (pSt := pSt_g7_2_9) (mask := mask_g7_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_2_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_41.symm)
    (by
      intro i hi
      simp only [mask_g7_2_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_275_81_41.symm)
    (by decide +kernel)

private def ivs_g8_2_9 : List AQInterval := [⟨8, 245, 4, 1160896, 2500170, 46722511962, 45938636164, 0⟩, ⟨8, 245, 4, 2500171, 2515954, 0, 0, 0⟩, ⟨8, 202, 1, 2515955, 4486000, 311179848554, 311068919032, 0⟩, ⟨8, 202, 1, 4486001, 4550000, 311179848554, 311068919032, 0⟩]
private def mask_g8_2_9 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_2_9 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_41, tailRank_80_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_2_9 : Nat → Nat × Nat × Nat × Nat
  | 8 => (396716, 62247430, 20623000, 11663702550)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g8_2_9 : checkProfileCanon true 9 8 2 ivs_g8_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2_9) (ySt := yStLit)
    (pSt := pSt_g8_2_9) (mask := mask_g8_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_2_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_41.symm)
    (by
      intro i hi
      simp only [mask_g8_2_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_275_80_41.symm)
    (by decide +kernel)

private def ivs_g7_2_33 : List AQInterval := [⟨8, 280, 3, 4310348, 4550000, 0, 0, 0⟩]
private def mask_g7_2_33 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_2_33 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_41, tailRank_81_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_2_33 : Nat → Nat × Nat × Nat × Nat
  | 8 => (364203, 52835552, 19112191, 9074628892)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g7_2_33 : checkProfileCanon true 33 7 2 ivs_g7_2_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2_33) (ySt := yStLit)
    (pSt := pSt_g7_2_33) (mask := mask_g7_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_2_33, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_41.symm)
    (by
      intro i hi
      simp only [mask_g7_2_33, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_251_81_41.symm)
    (by decide +kernel)

private def ivs_g8_2_33 : List AQInterval := [⟨2, 202, 2, 4306600, 4550000, 0, 0, 0⟩]
private def mask_g8_2_33 (i : Nat) : Bool := (i == 2)
private def pTbl_g8_2_33 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_63_29, tailRank_63_29)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_2_33 : Nat → Nat × Nat × Nat × Nat
  | 2 => (153825, 15943375, 6231670, 1941127475)
  | _ => (0, 0, 0, 0)
theorem standard_H6_g8_2_33 : checkProfileCanon true 33 8 2 ivs_g8_2_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2_33) (ySt := yStLit)
    (pSt := pSt_g8_2_33) (mask := mask_g8_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_2_33, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_63_29.symm)
    (by
      intro i hi
      simp only [mask_g8_2_33, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_177_63_29.symm)
    (by decide +kernel)

theorem groupHi_7_2_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 33) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 7 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact ⟨ivs_g7_2_5, standard_H6_g7_2_5⟩
  | 6 => exact ⟨ivs_g7_2_6, standard_H6_g7_2_6⟩
  | 7 => exact ⟨ivs_g7_2_7, standard_H6_g7_2_7⟩
  | 8 => exact ⟨ivs_g7_2_8, standard_H6_g7_2_8⟩
  | 9 => exact ⟨ivs_g7_2_9, standard_H6_g7_2_9⟩
  | 10 => exact ⟨ivs_g7_2_10, standard_H6_g7_2_10⟩
  | 11 => exact ⟨ivs_g7_2_11, standard_H6_g7_2_11⟩
  | 12 => exact ⟨ivs_g7_2_12, standard_H6_g7_2_12⟩
  | 13 => exact ⟨ivs_g7_2_13, standard_H6_g7_2_13⟩
  | 14 => exact ⟨ivs_g7_2_14, standard_H6_g7_2_14⟩
  | 15 => exact ⟨ivs_g7_2_15, standard_H6_g7_2_15⟩
  | 16 => exact ⟨ivs_g7_2_16, standard_H6_g7_2_16⟩
  | 17 => exact ⟨ivs_g7_2_17, standard_H6_g7_2_17⟩
  | 18 => exact ⟨ivs_g7_2_18, standard_H6_g7_2_18⟩
  | 19 => exact ⟨ivs_g7_2_19, standard_H6_g7_2_19⟩
  | 20 => exact ⟨ivs_g7_2_20, standard_H6_g7_2_20⟩
  | 21 => exact ⟨ivs_g7_2_21, standard_H6_g7_2_21⟩
  | 22 => exact ⟨ivs_g7_2_22, standard_H6_g7_2_22⟩
  | 23 => exact ⟨ivs_g7_2_23, standard_H6_g7_2_23⟩
  | 24 => exact ⟨ivs_g7_2_24, standard_H6_g7_2_24⟩
  | 25 => exact ⟨ivs_g7_2_25, standard_H6_g7_2_25⟩
  | 26 => exact ⟨ivs_g7_2_26, standard_H6_g7_2_26⟩
  | 27 => exact ⟨ivs_g7_2_27, standard_H6_g7_2_27⟩
  | 28 => exact ⟨ivs_g7_2_28, standard_H6_g7_2_28⟩
  | 29 => exact ⟨ivs_g7_2_29, standard_H6_g7_2_29⟩
  | 30 => exact ⟨ivs_g7_2_30, standard_H6_g7_2_30⟩
  | 31 => exact ⟨ivs_g7_2_31, standard_H6_g7_2_31⟩
  | 32 => exact ⟨ivs_g7_2_32, standard_H6_g7_2_32⟩
  | 33 => exact ⟨ivs_g7_2_33, standard_H6_g7_2_33⟩
  | _ + 34 => omega

theorem groupHi_8_2_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 33) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 8 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => exact ⟨ivs_g8_2_6, standard_H6_g8_2_6⟩
  | 7 => exact ⟨ivs_g8_2_7, standard_H6_g8_2_7⟩
  | 8 => exact ⟨ivs_g8_2_8, standard_H6_g8_2_8⟩
  | 9 => exact ⟨ivs_g8_2_9, standard_H6_g8_2_9⟩
  | 10 => exact ⟨ivs_g8_2_10, standard_H6_g8_2_10⟩
  | 11 => exact ⟨ivs_g8_2_11, standard_H6_g8_2_11⟩
  | 12 => exact ⟨ivs_g8_2_12, standard_H6_g8_2_12⟩
  | 13 => exact ⟨ivs_g8_2_13, standard_H6_g8_2_13⟩
  | 14 => exact ⟨ivs_g8_2_14, standard_H6_g8_2_14⟩
  | 15 => exact ⟨ivs_g8_2_15, standard_H6_g8_2_15⟩
  | 16 => exact ⟨ivs_g8_2_16, standard_H6_g8_2_16⟩
  | 17 => exact ⟨ivs_g8_2_17, standard_H6_g8_2_17⟩
  | 18 => exact ⟨ivs_g8_2_18, standard_H6_g8_2_18⟩
  | 19 => exact ⟨ivs_g8_2_19, standard_H6_g8_2_19⟩
  | 20 => exact ⟨ivs_g8_2_20, standard_H6_g8_2_20⟩
  | 21 => exact ⟨ivs_g8_2_21, standard_H6_g8_2_21⟩
  | 22 => exact ⟨ivs_g8_2_22, standard_H6_g8_2_22⟩
  | 23 => exact ⟨ivs_g8_2_23, standard_H6_g8_2_23⟩
  | 24 => exact ⟨ivs_g8_2_24, standard_H6_g8_2_24⟩
  | 25 => exact ⟨ivs_g8_2_25, standard_H6_g8_2_25⟩
  | 26 => exact ⟨ivs_g8_2_26, standard_H6_g8_2_26⟩
  | 27 => exact ⟨ivs_g8_2_27, standard_H6_g8_2_27⟩
  | 28 => exact ⟨ivs_g8_2_28, standard_H6_g8_2_28⟩
  | 29 => exact ⟨ivs_g8_2_29, standard_H6_g8_2_29⟩
  | 30 => exact ⟨ivs_g8_2_30, standard_H6_g8_2_30⟩
  | 31 => exact ⟨ivs_g8_2_31, standard_H6_g8_2_31⟩
  | 32 => exact ⟨ivs_g8_2_32, standard_H6_g8_2_32⟩
  | 33 => exact ⟨ivs_g8_2_33, standard_H6_g8_2_33⟩
  | _ + 34 => omega

end Koala7000.Anchor25QCert
