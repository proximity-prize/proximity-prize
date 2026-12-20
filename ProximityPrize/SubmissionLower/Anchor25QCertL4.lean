import ProximityPrize.SubmissionLower.Anchor25QCertBanks
import ProximityPrize.SubmissionLower.AnchorRankGroup10
import ProximityPrize.SubmissionLower.AnchorRankGroup2
import ProximityPrize.SubmissionLower.AnchorRankGroup3
import ProximityPrize.SubmissionLower.AnchorRankGroup5
import ProximityPrize.SubmissionLower.AnchorRankGroup9
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank6

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

private def ivs_g4_2_10 : List AQInterval := [⟨8, 264, 7, 1308106, 1636120, 41164797698, 39801074072, 0⟩, ⟨8, 265, 7, 1636121, 1662999, 0, 0, 0⟩, ⟨8, 263, 6, 1663000, 1980075, 58701243148, 57527688883, 0⟩, ⟨8, 263, 6, 1980076, 1996550, 0, 0, 0⟩, ⟨8, 277, 6, 1996551, 2438755, 3758818373, 2596170178, 0⟩, ⟨8, 277, 6, 2438756, 2441347, 0, 0, 0⟩, ⟨8, 277, 5, 2441348, 2454854, 1689057519, 479539693, 0⟩, ⟨8, 196, 0, 2454855, 3930000, 442458214513, 442558849979, 0⟩]
private def mask_g4_2_10 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_2_10 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_10 : Nat → Nat × Nat × Nat × Nat
  | 8 => (430584, 67747526, 23466555, 12673427074)
  | _ => (0, 0, 0, 0)
theorem standard_L4_g4_2_10 : checkProfileCanon false 10 4 2 ivs_g4_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2_10) (ySt := yStLit)
    (pSt := pSt_g4_2_10) (mask := mask_g4_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_2_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_41.symm)
    (by
      intro i hi
      simp only [mask_g4_2_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_274_84_41.symm)
    (by decide +kernel)

private def ivs_g9_1_10 : List AQInterval := [⟨8, 244, 4, 1295101, 1782514, 0, 0, 0⟩, ⟨8, 237, 3, 1782515, 1794397, 96272998575, 95856322461, 0⟩, ⟨8, 237, 3, 1794398, 2431303, 73018465837, 72423020637, 0⟩, ⟨8, 237, 3, 2431304, 2469807, 31249070985, 30874048905, 0⟩, ⟨8, 253, 3, 2469808, 3539939, 2628581769, 2047108961, 0⟩, ⟨8, 253, 3, 3539940, 3546704, 0, 0, 0⟩, ⟨8, 253, 2, 3546705, 3571650, 1331870272, 732402811, 0⟩, ⟨8, 185, 0, 3571651, 3930000, 0, 0, 0⟩]
private def mask_g9_1_10 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_1_10 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_42, tailRank_79_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_1_10 : Nat → Nat × Nat × Nat × Nat
  | 8 => (386220, 60315920, 19828420, 11257121540)
  | _ => (0, 0, 0, 0)
theorem standard_L4_g9_1_10 : checkProfileCanon false 10 9 1 ivs_g9_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1_10) (ySt := yStLit)
    (pSt := pSt_g9_1_10) (mask := mask_g9_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_1_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_42.symm)
    (by
      intro i hi
      simp only [mask_g9_1_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_274_79_42.symm)
    (by decide +kernel)

private def ivs_g4_2_11 : List AQInterval := [⟨8, 271, 7, 1439177, 1813266, 12377396923, 11019387596, 0⟩, ⟨8, 272, 7, 1813267, 1838065, 0, 0, 0⟩, ⟨8, 271, 6, 1838066, 2217594, 39743160604, 38573369518, 0⟩, ⟨8, 271, 6, 2217595, 2233887, 0, 0, 0⟩, ⟨8, 270, 5, 2233888, 2744601, 45353052246, 44375797941, 0⟩, ⟨8, 270, 5, 2744602, 2764394, 0, 0, 0⟩, ⟨8, 188, 0, 2764395, 3930000, 0, 0, 0⟩]
private def mask_g4_2_11 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_2_11 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_11 : Nat → Nat × Nat × Nat × Nat
  | 8 => (428736, 67241174, 23363396, 12534686626)
  | _ => (0, 0, 0, 0)
theorem standard_L4_g4_2_11 : checkProfileCanon false 11 4 2 ivs_g4_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2_11) (ySt := yStLit)
    (pSt := pSt_g4_2_11) (mask := mask_g4_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_2_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_41.symm)
    (by
      intro i hi
      simp only [mask_g4_2_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_273_84_41.symm)
    (by decide +kernel)

private def ivs_g9_1_11 : List AQInterval := [⟨13, 269, 4, 1426172, 2456744, 5459629465, 4552183746, 0⟩, ⟨13, 269, 4, 2456745, 2468253, 0, 0, 0⟩, ⟨13, 270, 4, 2468254, 2481486, 2143728370, 1231162605, 0⟩, ⟨13, 263, 3, 2481487, 3415442, 122632653038, 121940303859, 0⟩, ⟨13, 263, 3, 3415443, 3447082, 0, 0, 0⟩, ⟨13, 208, 0, 3447083, 3930000, 1021134469014, 1021094677772, 0⟩]
private def mask_g9_1_11 (i : Nat) : Bool := (i == 13)
private def pTbl_g9_1_11 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_1_11 : Nat → Nat × Nat × Nat × Nat
  | 13 => (458552, 75605610, 25034772, 14886413638)
  | _ => (0, 0, 0, 0)
theorem standard_L4_g9_1_11 : checkProfileCanon false 11 9 1 ivs_g9_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1_11) (ySt := yStLit)
    (pSt := pSt_g9_1_11) (mask := mask_g9_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_1_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_42.symm)
    (by
      intro i hi
      simp only [mask_g9_1_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_289_84_42.symm)
    (by decide +kernel)

private def ivs_g4_2_12 : List AQInterval := [⟨8, 277, 7, 1570248, 1893349, 0, 0, 0⟩, ⟨8, 273, 6, 1893350, 1909898, 44563979295, 43752913059, 0⟩, ⟨8, 273, 6, 1909899, 2287799, 13137751189, 11973241277, 0⟩, ⟨8, 273, 6, 2287800, 2298798, 0, 0, 0⟩, ⟨8, 273, 5, 2298799, 2307587, 91706311111, 91017618140, 0⟩, ⟨8, 273, 5, 2307588, 2822500, 54901442504, 53922292844, 0⟩, ⟨8, 273, 5, 2822501, 2842693, 0, 0, 0⟩, ⟨8, 194, 0, 2842694, 3930000, 395882926999, 396477765927, 0⟩]
private def mask_g4_2_12 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_2_12 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_12 : Nat → Nat × Nat × Nat × Nat
  | 8 => (426888, 66736670, 23260237, 12396957034)
  | _ => (0, 0, 0, 0)
theorem standard_L4_g4_2_12 : checkProfileCanon false 12 4 2 ivs_g4_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2_12) (ySt := yStLit)
    (pSt := pSt_g4_2_12) (mask := mask_g4_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_2_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_41.symm)
    (by
      intro i hi
      simp only [mask_g4_2_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_272_84_41.symm)
    (by decide +kernel)

private def ivs_g9_1_12 : List AQInterval := [⟨13, 272, 4, 1557243, 2458453, 0, 0, 0⟩, ⟨13, 271, 4, 2458454, 2460987, 0, 0, 0⟩, ⟨13, 263, 3, 2460988, 2479400, 205542812618, 205051021722, 0⟩, ⟨13, 263, 3, 2479401, 3359555, 145359532142, 144664927321, 0⟩, ⟨13, 263, 3, 3359556, 3396554, 14770912783, 14337821513, 0⟩, ⟨13, 232, 1, 3396555, 3930000, 767199624157, 766974269886, 0⟩]
private def mask_g9_1_12 (i : Nat) : Bool := (i == 13)
private def pTbl_g9_1_12 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_1_12 : Nat → Nat × Nat × Nat × Nat
  | 13 => (456703, 75071249, 24931529, 14731983309)
  | _ => (0, 0, 0, 0)
theorem standard_L4_g9_1_12 : checkProfileCanon false 12 9 1 ivs_g9_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1_12) (ySt := yStLit)
    (pSt := pSt_g9_1_12) (mask := mask_g9_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_1_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_42.symm)
    (by
      intro i hi
      simp only [mask_g9_1_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_288_84_42.symm)
    (by decide +kernel)

private def ivs_g4_2_13 : List AQInterval := [⟨8, 277, 7, 1701319, 1750255, 0, 0, 0⟩, ⟨8, 264, 6, 1750256, 1761979, 64864015131, 64063146237, 0⟩, ⟨8, 265, 6, 1761980, 1964463, 57201979979, 56028723317, 0⟩, ⟨8, 266, 6, 1964464, 2009603, 0, 0, 0⟩, ⟨8, 277, 6, 2009604, 2387953, 5288904658, 4125952741, 0⟩, ⟨8, 277, 6, 2387954, 2392568, 0, 0, 0⟩, ⟨8, 278, 6, 2392569, 2403982, 2805984197, 1591860263, 0⟩, ⟨8, 276, 5, 2403983, 2929479, 40297547378, 39321296591, 0⟩, ⟨8, 276, 5, 2929480, 2952739, 0, 0, 0⟩, ⟨8, 196, 0, 2952740, 3930000, 484154529385, 484166628961, 0⟩]
private def mask_g4_2_13 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_2_13 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_13 : Nat → Nat × Nat × Nat × Nat
  | 8 => (425040, 66234014, 23157078, 12260234602)
  | _ => (0, 0, 0, 0)
theorem standard_L4_g4_2_13 : checkProfileCanon false 13 4 2 ivs_g4_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2_13) (ySt := yStLit)
    (pSt := pSt_g4_2_13) (mask := mask_g4_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_2_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_41.symm)
    (by
      intro i hi
      simp only [mask_g4_2_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_271_84_41.symm)
    (by decide +kernel)

private def ivs_g9_1_13 : List AQInterval := [⟨13, 270, 4, 1688314, 2403231, 0, 0, 0⟩, ⟨13, 261, 3, 2403232, 2420282, 199302825826, 198816897826, 0⟩, ⟨13, 261, 3, 2420283, 3211088, 156987592606, 156291833699, 0⟩, ⟨13, 261, 3, 3211089, 3245204, 9454926246, 9027707400, 0⟩, ⟨13, 260, 3, 3245205, 3277644, 6798932978, 6374650344, 0⟩, ⟨13, 249, 2, 3277645, 3930000, 380254630191, 379299279740, 0⟩]
private def mask_g9_1_13 (i : Nat) : Bool := (i == 13)
private def pTbl_g9_1_13 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_1_13 : Nat → Nat × Nat × Nat × Nat
  | 13 => (454854, 74538737, 24828286, 14578619853)
  | _ => (0, 0, 0, 0)
theorem standard_L4_g9_1_13 : checkProfileCanon false 13 9 1 ivs_g9_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1_13) (ySt := yStLit)
    (pSt := pSt_g9_1_13) (mask := mask_g9_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_1_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_42.symm)
    (by
      intro i hi
      simp only [mask_g9_1_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_287_84_42.symm)
    (by decide +kernel)

private def ivs_g4_2_14 : List AQInterval := [⟨8, 271, 6, 1832390, 2152507, 38210517655, 37041030799, 0⟩, ⟨8, 272, 6, 2152508, 2188623, 0, 0, 0⟩, ⟨8, 283, 6, 2188624, 2529258, 0, 0, 0⟩, ⟨8, 284, 6, 2529259, 2553738, 0, 0, 0⟩, ⟨8, 285, 6, 2553739, 2566848, 0, 0, 0⟩, ⟨8, 281, 5, 2566849, 3122939, 10048265649, 9078019345, 0⟩, ⟨8, 281, 5, 3122940, 3131700, 0, 0, 0⟩, ⟨8, 281, 4, 3131701, 3141595, 98380644921, 97823149731, 0⟩, ⟨8, 195, 0, 3141596, 3930000, 489224375211, 489282774945, 0⟩]
private def mask_g4_2_14 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_2_14 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_14 : Nat → Nat × Nat × Nat × Nat
  | 8 => (423192, 65733206, 23053919, 12124515634)
  | _ => (0, 0, 0, 0)
theorem standard_L4_g4_2_14 : checkProfileCanon false 14 4 2 ivs_g4_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2_14) (ySt := yStLit)
    (pSt := pSt_g4_2_14) (mask := mask_g4_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_2_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_41.symm)
    (by
      intro i hi
      simp only [mask_g4_2_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_270_84_41.symm)
    (by decide +kernel)

private def ivs_g9_1_14 : List AQInterval := [⟨13, 268, 4, 1819385, 2336620, 0, 0, 0⟩, ⟨13, 258, 3, 2336621, 2350053, 190350845748, 189873715268, 0⟩, ⟨13, 258, 3, 2350054, 2983795, 172092892439, 171395634331, 0⟩, ⟨13, 258, 3, 2983796, 3025282, 76606906054, 76165006148, 0⟩, ⟨13, 271, 3, 3025283, 3930000, 0, 0, 0⟩]
private def mask_g9_1_14 (i : Nat) : Bool := (i == 13)
private def pTbl_g9_1_14 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_1_14 : Nat → Nat × Nat × Nat × Nat
  | 13 => (453005, 74008074, 24725043, 14426319572)
  | _ => (0, 0, 0, 0)
theorem standard_L4_g9_1_14 : checkProfileCanon false 14 9 1 ivs_g9_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1_14) (ySt := yStLit)
    (pSt := pSt_g9_1_14) (mask := mask_g9_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_1_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_42.symm)
    (by
      intro i hi
      simp only [mask_g9_1_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_286_84_42.symm)
    (by decide +kernel)

private def ivs_g4_2_15 : List AQInterval := [⟨8, 278, 6, 1963461, 2356860, 15514287849, 14349306194, 0⟩, ⟨8, 278, 6, 2356861, 2371964, 0, 0, 0⟩, ⟨8, 274, 5, 2371965, 2804888, 53467924872, 52489059765, 0⟩, ⟨8, 274, 5, 2804889, 2826048, 0, 0, 0⟩, ⟨8, 269, 4, 2826049, 3433098, 76061978253, 75272278571, 0⟩, ⟨8, 269, 4, 3433099, 3463457, 0, 0, 0⟩, ⟨8, 188, 0, 3463458, 3930000, 0, 0, 0⟩]
private def mask_g4_2_15 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_2_15 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_15 : Nat → Nat × Nat × Nat × Nat
  | 8 => (421344, 65234246, 22950760, 11989796434)
  | _ => (0, 0, 0, 0)
theorem standard_L4_g4_2_15 : checkProfileCanon false 15 4 2 ivs_g4_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2_15) (ySt := yStLit)
    (pSt := pSt_g4_2_15) (mask := mask_g4_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_2_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_41.symm)
    (by
      intro i hi
      simp only [mask_g4_2_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_269_84_41.symm)
    (by decide +kernel)

private def ivs_g9_1_15 : List AQInterval := [⟨8, 245, 3, 1950456, 2701014, 76028763183, 75432720439, 0⟩, ⟨8, 245, 3, 2701015, 2768805, 6979058850, 6604036770, 0⟩, ⟨8, 259, 3, 2768806, 3736928, 0, 0, 0⟩, ⟨8, 260, 3, 3736929, 3761985, 0, 0, 0⟩, ⟨8, 237, 2, 3761986, 3930000, 95191390776, 94930633236, 0⟩]
private def mask_g9_1_15 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_1_15 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_42, tailRank_79_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_1_15 : Nat → Nat × Nat × Nat × Nat
  | 8 => (378020, 58085520, 19397920, 10650436340)
  | _ => (0, 0, 0, 0)
theorem standard_L4_g9_1_15 : checkProfileCanon false 15 9 1 ivs_g9_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1_15) (ySt := yStLit)
    (pSt := pSt_g9_1_15) (mask := mask_g9_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_1_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_42.symm)
    (by
      intro i hi
      simp only [mask_g9_1_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_269_79_42.symm)
    (by decide +kernel)

private def ivs_g4_2_16 : List AQInterval := [⟨8, 284, 6, 2094532, 2485688, 6196873928, 5033741779, 0⟩, ⟨8, 284, 6, 2485689, 2500985, 0, 0, 0⟩, ⟨8, 285, 6, 2500986, 2513212, 0, 0, 0⟩, ⟨8, 279, 5, 2513213, 2987854, 33970700088, 32995705180, 0⟩, ⟨8, 279, 5, 2987855, 3007213, 0, 0, 0⟩, ⟨8, 274, 4, 3007214, 3683800, 50144582999, 49360027920, 0⟩, ⟨8, 274, 4, 3683801, 3709756, 0, 0, 0⟩, ⟨8, 185, 0, 3709757, 3930000, 0, 0, 0⟩]
private def mask_g4_2_16 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_2_16 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_16 : Nat → Nat × Nat × Nat × Nat
  | 8 => (419496, 64737134, 22847601, 11856073306)
  | _ => (0, 0, 0, 0)
theorem standard_L4_g4_2_16 : checkProfileCanon false 16 4 2 ivs_g4_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2_16) (ySt := yStLit)
    (pSt := pSt_g4_2_16) (mask := mask_g4_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_2_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_41.symm)
    (by
      intro i hi
      simp only [mask_g4_2_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_268_84_41.symm)
    (by decide +kernel)

private def ivs_g9_1_16 : List AQInterval := [⟨8, 250, 3, 2081527, 3016945, 59238426032, 58645716170, 0⟩, ⟨8, 250, 3, 3016946, 3052911, 0, 0, 0⟩, ⟨8, 264, 3, 3052912, 3922468, 0, 0, 0⟩, ⟨8, 265, 3, 3922469, 3930000, 0, 0, 0⟩]
private def mask_g9_1_16 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_1_16 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_42, tailRank_79_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_1_16 : Nat → Nat × Nat × Nat × Nat
  | 8 => (376380, 57644360, 19311820, 10531764300)
  | _ => (0, 0, 0, 0)
theorem standard_L4_g9_1_16 : checkProfileCanon false 16 9 1 ivs_g9_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1_16) (ySt := yStLit)
    (pSt := pSt_g9_1_16) (mask := mask_g9_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_1_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_42.symm)
    (by
      intro i hi
      simp only [mask_g9_1_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_268_79_42.symm)
    (by decide +kernel)

private def ivs_g4_2_17 : List AQInterval := [⟨8, 287, 6, 2225603, 2463694, 0, 0, 0⟩, ⟨8, 286, 6, 2463695, 2485738, 0, 0, 0⟩, ⟨8, 278, 5, 2485739, 2512667, 68046311111, 67362314650, 0⟩, ⟨8, 278, 5, 2512668, 2946362, 25270612254, 24297344314, 0⟩, ⟨8, 279, 5, 2946363, 2980531, 0, 0, 0⟩, ⟨8, 273, 4, 2980532, 3591047, 66756118887, 65968266418, 0⟩, ⟨8, 273, 4, 3591048, 3618109, 0, 0, 0⟩, ⟨8, 196, 0, 3618110, 3930000, 483525805437, 483499582756, 0⟩]
private def mask_g4_2_17 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_2_17 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_17 : Nat → Nat × Nat × Nat × Nat
  | 8 => (417648, 64241870, 22744442, 11723342554)
  | _ => (0, 0, 0, 0)
theorem standard_L4_g4_2_17 : checkProfileCanon false 17 4 2 ivs_g4_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2_17) (ySt := yStLit)
    (pSt := pSt_g4_2_17) (mask := mask_g4_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_2_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_41.symm)
    (by
      intro i hi
      simp only [mask_g4_2_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_267_84_41.symm)
    (by decide +kernel)

private def ivs_g9_1_17 : List AQInterval := [⟨8, 254, 3, 2212598, 3232806, 47677773007, 47087357935, 0⟩, ⟨8, 254, 3, 3232807, 3266842, 0, 0, 0⟩, ⟨8, 265, 3, 3266843, 3930000, 0, 0, 0⟩]
private def mask_g9_1_17 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_1_17 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_42, tailRank_79_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_1_17 : Nat → Nat × Nat × Nat × Nat
  | 8 => (374740, 57204840, 19225720, 10413972940)
  | _ => (0, 0, 0, 0)
theorem standard_L4_g9_1_17 : checkProfileCanon false 17 9 1 ivs_g9_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1_17) (ySt := yStLit)
    (pSt := pSt_g9_1_17) (mask := mask_g9_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_1_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_42.symm)
    (by
      intro i hi
      simp only [mask_g9_1_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_267_79_42.symm)
    (by decide +kernel)

private def ivs_g4_2_18 : List AQInterval := [⟨4, 279, 6, 2356674, 2381870, 0, 0, 0⟩, ⟨8, 269, 5, 2381871, 2527839, 49682141153, 48704027524, 0⟩, ⟨8, 271, 5, 2527840, 2633657, 22878431421, 22251163878, 0⟩, ⟨8, 283, 5, 2633658, 3090740, 25960594513, 24987189611, 0⟩, ⟨8, 283, 5, 3090741, 3122307, 0, 0, 0⟩, ⟨8, 277, 4, 3122308, 3781774, 49942873167, 49158358128, 0⟩, ⟨8, 277, 4, 3781775, 3807289, 0, 0, 0⟩, ⟨8, 195, 0, 3807290, 3930000, 479416512413, 479417841455, 0⟩]
private def mask_g4_2_18 (i : Nat) : Bool := (i == 4) || (i == 8)
private def pTbl_g4_2_18 : Nat → BTree Nat × BTree Nat
  | 4 => (baseRank_87_40, tailRank_87_40)
  | 8 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_18 : Nat → Nat × Nat × Nat × Nat
  | 4 => (420168, 62593552, 23576476, 10990187432)
  | 8 => (415800, 63748454, 22641283, 11591600482)
  | _ => (0, 0, 0, 0)
theorem standard_L4_g4_2_18 : checkProfileCanon false 18 4 2 ivs_g4_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2_18) (ySt := yStLit)
    (pSt := pSt_g4_2_18) (mask := mask_g4_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_2_18, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_87_40.symm
      · exact rank_eq_84_41.symm)
    (by
      intro i hi
      simp only [mask_g4_2_18, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_256_87_40.symm
      · exact groupStats_266_84_41.symm)
    (by decide +kernel)

private def ivs_g9_1_18 : List AQInterval := [⟨8, 257, 3, 2343669, 3407613, 34483681340, 33895885294, 0⟩, ⟨8, 257, 3, 3407614, 3440224, 0, 0, 0⟩, ⟨8, 266, 3, 3440225, 3930000, 0, 0, 0⟩]
private def mask_g9_1_18 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_1_18 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_42, tailRank_79_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_1_18 : Nat → Nat × Nat × Nat × Nat
  | 8 => (373100, 56766960, 19139620, 10297058980)
  | _ => (0, 0, 0, 0)
theorem standard_L4_g9_1_18 : checkProfileCanon false 18 9 1 ivs_g9_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1_18) (ySt := yStLit)
    (pSt := pSt_g9_1_18) (mask := mask_g9_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_1_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_42.symm)
    (by
      intro i hi
      simp only [mask_g9_1_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_266_79_42.symm)
    (by decide +kernel)

private def ivs_g4_2_19 : List AQInterval := [⟨8, 277, 5, 2487745, 2816723, 49340596833, 48362551000, 0⟩, ⟨8, 277, 5, 2816724, 2869871, 2638421319, 2011160922, 0⟩, ⟨8, 290, 5, 2869872, 3337421, 0, 0, 0⟩, ⟨8, 291, 5, 3337422, 3368009, 0, 0, 0⟩, ⟨8, 292, 5, 3368010, 3383401, 0, 0, 0⟩, ⟨8, 280, 4, 3383402, 3930000, 0, 0, 0⟩]
private def mask_g4_2_19 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_2_19 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_19 : Nat → Nat × Nat × Nat × Nat
  | 8 => (413952, 63256886, 22538124, 11460843394)
  | _ => (0, 0, 0, 0)
theorem standard_L4_g4_2_19 : checkProfileCanon false 19 4 2 ivs_g4_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2_19) (ySt := yStLit)
    (pSt := pSt_g4_2_19) (mask := mask_g4_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_2_19, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_41.symm)
    (by
      intro i hi
      simp only [mask_g4_2_19, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_265_84_41.symm)
    (by decide +kernel)

private def ivs_g9_1_19 : List AQInterval := [⟨8, 260, 3, 2474740, 3563355, 23381279895, 22795687676, 0⟩, ⟨8, 260, 3, 3563356, 3596929, 0, 0, 0⟩, ⟨8, 267, 3, 3596930, 3930000, 0, 0, 0⟩]
private def mask_g9_1_19 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_1_19 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_42, tailRank_79_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_1_19 : Nat → Nat × Nat × Nat × Nat
  | 8 => (371460, 56330720, 19053520, 10181019140)
  | _ => (0, 0, 0, 0)
theorem standard_L4_g9_1_19 : checkProfileCanon false 19 9 1 ivs_g9_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1_19) (ySt := yStLit)
    (pSt := pSt_g9_1_19) (mask := mask_g9_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_1_19, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_42.symm)
    (by
      intro i hi
      simp only [mask_g9_1_19, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_265_79_42.symm)
    (by decide +kernel)

private def ivs_g4_2_2 : List AQInterval := [⟨8, 236, 10, 259538, 624959, 32012425993, 30069568078, 0⟩, ⟨8, 236, 10, 624960, 635456, 0, 0, 0⟩, ⟨8, 243, 9, 635457, 900078, 24693685335, 22945930535, 0⟩, ⟨8, 243, 9, 900079, 909947, 0, 0, 0⟩, ⟨8, 230, 5, 909948, 1330329, 224239380001, 223226616760, 0⟩, ⟨8, 230, 5, 1330330, 1354124, 0, 0, 0⟩, ⟨8, 181, 0, 1354125, 3930000, 0, 0, 0⟩]
private def mask_g4_2_2 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_2_2 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_2 : Nat → Nat × Nat × Nat × Nat
  | 8 => (445368, 71864870, 24291827, 13820184994)
  | _ => (0, 0, 0, 0)
theorem standard_L4_g4_2_2 : checkProfileCanon false 2 4 2 ivs_g4_2_2 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2_2) (ySt := yStLit)
    (pSt := pSt_g4_2_2) (mask := mask_g4_2_2) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_2_2, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_41.symm)
    (by
      intro i hi
      simp only [mask_g4_2_2, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_282_84_41.symm)
    (by decide +kernel)

private def ivs_g4_2_20 : List AQInterval := [⟨8, 283, 5, 2618816, 3044390, 25212804830, 24239548365, 0⟩, ⟨8, 283, 5, 3044391, 3074586, 0, 0, 0⟩, ⟨8, 274, 4, 3074587, 3594632, 56819211186, 56033331194, 0⟩, ⟨8, 274, 4, 3594633, 3624039, 0, 0, 0⟩, ⟨8, 259, 3, 3624040, 3930000, 115104650650, 114500851342, 0⟩]
private def mask_g4_2_20 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_2_20 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_20 : Nat → Nat × Nat × Nat × Nat
  | 8 => (412104, 62767166, 22434965, 11331067594)
  | _ => (0, 0, 0, 0)
theorem standard_L4_g4_2_20 : checkProfileCanon false 20 4 2 ivs_g4_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2_20) (ySt := yStLit)
    (pSt := pSt_g4_2_20) (mask := mask_g4_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_2_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_41.symm)
    (by
      intro i hi
      simp only [mask_g4_2_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_264_84_41.symm)
    (by decide +kernel)

private def ivs_g9_1_20 : List AQInterval := [⟨8, 262, 3, 2605811, 3705152, 7944526778, 7361998755, 0⟩, ⟨8, 262, 3, 3705153, 3735288, 0, 0, 0⟩, ⟨8, 268, 3, 3735289, 3930000, 0, 0, 0⟩]
private def mask_g9_1_20 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_1_20 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_42, tailRank_79_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_1_20 : Nat → Nat × Nat × Nat × Nat
  | 8 => (369820, 55896120, 18967420, 10065850140)
  | _ => (0, 0, 0, 0)
theorem standard_L4_g9_1_20 : checkProfileCanon false 20 9 1 ivs_g9_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1_20) (ySt := yStLit)
    (pSt := pSt_g9_1_20) (mask := mask_g9_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_1_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_42.symm)
    (by
      intro i hi
      simp only [mask_g9_1_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_264_79_42.symm)
    (by decide +kernel)

private def ivs_g4_2_21 : List AQInterval := [⟨8, 290, 5, 2749887, 3229731, 23733561180, 22760598344, 0⟩, ⟨8, 290, 5, 3229732, 3255448, 0, 0, 0⟩, ⟨8, 280, 4, 3255449, 3868160, 44049215773, 43265870624, 0⟩, ⟨8, 280, 4, 3868161, 3896919, 0, 0, 0⟩, ⟨8, 260, 3, 3896920, 3930000, 103879703299, 97081623937, 0⟩]
private def mask_g4_2_21 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_2_21 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_21 : Nat → Nat × Nat × Nat × Nat
  | 8 => (410256, 62279294, 22331806, 11202269386)
  | _ => (0, 0, 0, 0)
theorem standard_L4_g4_2_21 : checkProfileCanon false 21 4 2 ivs_g4_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2_21) (ySt := yStLit)
    (pSt := pSt_g4_2_21) (mask := mask_g4_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_2_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_41.symm)
    (by
      intro i hi
      simp only [mask_g4_2_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_263_84_41.symm)
    (by decide +kernel)

private def ivs_g9_1_21 : List AQInterval := [⟨8, 265, 3, 2736882, 3822668, 728923019, 147827293, 0⟩, ⟨8, 265, 3, 3822669, 3823724, 0, 0, 0⟩, ⟨8, 266, 3, 3823725, 3845746, 0, 0, 0⟩, ⟨8, 243, 2, 3845747, 3930000, 105689366505, 105416889525, 0⟩]
private def mask_g9_1_21 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_1_21 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_42, tailRank_79_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_1_21 : Nat → Nat × Nat × Nat × Nat
  | 8 => (368180, 55463160, 18881320, 9951548700)
  | _ => (0, 0, 0, 0)
theorem standard_L4_g9_1_21 : checkProfileCanon false 21 9 1 ivs_g9_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1_21) (ySt := yStLit)
    (pSt := pSt_g9_1_21) (mask := mask_g9_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_1_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_42.symm)
    (by
      intro i hi
      simp only [mask_g9_1_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_263_79_42.symm)
    (by decide +kernel)

private def ivs_g4_2_22 : List AQInterval := [⟨8, 294, 5, 2880958, 3378129, 0, 0, 0⟩, ⟨8, 295, 5, 3378130, 3392713, 0, 0, 0⟩, ⟨8, 281, 4, 3392714, 3930000, 0, 0, 0⟩]
private def mask_g4_2_22 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_2_22 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_22 : Nat → Nat × Nat × Nat × Nat
  | 8 => (408408, 61793270, 22228647, 11074445074)
  | _ => (0, 0, 0, 0)
theorem standard_L4_g4_2_22 : checkProfileCanon false 22 4 2 ivs_g4_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2_22) (ySt := yStLit)
    (pSt := pSt_g4_2_22) (mask := mask_g4_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_2_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_41.symm)
    (by
      intro i hi
      simp only [mask_g4_2_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_262_84_41.symm)
    (by decide +kernel)

private def ivs_g9_1_22 : List AQInterval := [⟨13, 274, 3, 2867953, 3842472, 68773543993, 68086540331, 0⟩, ⟨13, 274, 3, 3842473, 3901434, 13617883422, 12818418528, 0⟩, ⟨8, 244, 2, 3901435, 3930000, 107457362469, 107182932249, 0⟩]
private def mask_g9_1_22 (i : Nat) : Bool := (i == 8) || (i == 13)
private def pTbl_g9_1_22 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_42, tailRank_79_42)
  | 13 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_1_22 : Nat → Nat × Nat × Nat × Nat
  | 8 => (366540, 55031840, 18795220, 9838111540)
  | 13 => (438213, 69829334, 23899099, 13245747864)
  | _ => (0, 0, 0, 0)
theorem standard_L4_g9_1_22 : checkProfileCanon false 22 9 1 ivs_g9_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1_22) (ySt := yStLit)
    (pSt := pSt_g9_1_22) (mask := mask_g9_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_1_22, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_79_42.symm
      · exact rank_eq_84_42.symm)
    (by
      intro i hi
      simp only [mask_g9_1_22, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_262_79_42.symm
      · exact groupStats_278_84_42.symm)
    (by decide +kernel)

private def ivs_g4_2_23 : List AQInterval := [⟨8, 298, 5, 3012029, 3397454, 0, 0, 0⟩, ⟨8, 284, 4, 3397455, 3420027, 75388652846, 74838867793, 0⟩, ⟨8, 281, 4, 3420028, 3930000, 0, 0, 0⟩]
private def mask_g4_2_23 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_2_23 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_23 : Nat → Nat × Nat × Nat × Nat
  | 8 => (406560, 61309094, 22125488, 10947590962)
  | _ => (0, 0, 0, 0)
theorem standard_L4_g4_2_23 : checkProfileCanon false 23 4 2 ivs_g4_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2_23) (ySt := yStLit)
    (pSt := pSt_g4_2_23) (mask := mask_g4_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_2_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_41.symm)
    (by
      intro i hi
      simp only [mask_g4_2_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_261_84_41.symm)
    (by decide +kernel)

private def ivs_g9_1_23 : List AQInterval := [⟨13, 275, 3, 2999024, 3930000, 30702037196, 30018812131, 0⟩]
private def mask_g9_1_23 (i : Nat) : Bool := (i == 13)
private def pTbl_g9_1_23 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_1_23 : Nat → Nat × Nat × Nat × Nat
  | 13 => (436364, 69315312, 23795856, 13102849748)
  | _ => (0, 0, 0, 0)
theorem standard_L4_g9_1_23 : checkProfileCanon false 23 9 1 ivs_g9_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1_23) (ySt := yStLit)
    (pSt := pSt_g9_1_23) (mask := mask_g9_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_1_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_42.symm)
    (by
      intro i hi
      simp only [mask_g9_1_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_277_84_42.symm)
    (by decide +kernel)

private def ivs_g4_2_24 : List AQInterval := [⟨4, 289, 5, 3143100, 3280780, 0, 0, 0⟩, ⟨8, 280, 4, 3280781, 3754513, 64180255141, 63392913981, 0⟩, ⟨8, 280, 4, 3754514, 3783900, 0, 0, 0⟩, ⟨8, 282, 4, 3783901, 3930000, 0, 0, 0⟩]
private def mask_g4_2_24 (i : Nat) : Bool := (i == 4) || (i == 8)
private def pTbl_g4_2_24 : Nat → BTree Nat × BTree Nat
  | 4 => (baseRank_87_40, tailRank_87_40)
  | 8 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_24 : Nat → Nat × Nat × Nat × Nat
  | 4 => (408360, 59600224, 22895548, 10231344344)
  | 8 => (404712, 60826766, 22022329, 10821703354)
  | _ => (0, 0, 0, 0)
theorem standard_L4_g4_2_24 : checkProfileCanon false 24 4 2 ivs_g4_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2_24) (ySt := yStLit)
    (pSt := pSt_g4_2_24) (mask := mask_g4_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_2_24, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_87_40.symm
      · exact rank_eq_84_41.symm)
    (by
      intro i hi
      simp only [mask_g4_2_24, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_250_87_40.symm
      · exact groupStats_260_84_41.symm)
    (by decide +kernel)

private def ivs_g9_1_24 : List AQInterval := [⟨13, 275, 3, 3130095, 3930000, 0, 0, 0⟩]
private def mask_g9_1_24 (i : Nat) : Bool := (i == 13)
private def pTbl_g9_1_24 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_1_24 : Nat → Nat × Nat × Nat × Nat
  | 13 => (434515, 68803139, 23692613, 12960977827)
  | _ => (0, 0, 0, 0)
theorem standard_L4_g9_1_24 : checkProfileCanon false 24 9 1 ivs_g9_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1_24) (ySt := yStLit)
    (pSt := pSt_g9_1_24) (mask := mask_g9_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_1_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_42.symm)
    (by
      intro i hi
      simp only [mask_g9_1_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_276_84_42.symm)
    (by decide +kernel)

private def ivs_g4_2_25 : List AQInterval := [⟨8, 278, 4, 3274171, 3646839, 58719870711, 57933613437, 0⟩, ⟨8, 279, 4, 3646840, 3703656, 9314757268, 8819543438, 0⟩, ⟨8, 282, 4, 3703657, 3930000, 0, 0, 0⟩]
private def mask_g4_2_25 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_2_25 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_25 : Nat → Nat × Nat × Nat × Nat
  | 8 => (402864, 60346286, 21919170, 10696778554)
  | _ => (0, 0, 0, 0)
theorem standard_L4_g4_2_25 : checkProfileCanon false 25 4 2 ivs_g4_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2_25) (ySt := yStLit)
    (pSt := pSt_g4_2_25) (mask := mask_g4_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_2_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_41.symm)
    (by
      intro i hi
      simp only [mask_g4_2_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_259_84_41.symm)
    (by decide +kernel)

private def ivs_g9_1_25 : List AQInterval := [⟨13, 275, 3, 3261166, 3930000, 0, 0, 0⟩]
private def mask_g9_1_25 (i : Nat) : Bool := (i == 13)
private def pTbl_g9_1_25 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_1_25 : Nat → Nat × Nat × Nat × Nat
  | 13 => (432666, 68292815, 23589370, 12820128403)
  | _ => (0, 0, 0, 0)
theorem standard_L4_g9_1_25 : checkProfileCanon false 25 9 1 ivs_g9_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1_25) (ySt := yStLit)
    (pSt := pSt_g9_1_25) (mask := mask_g9_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_1_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_42.symm)
    (by
      intro i hi
      simp only [mask_g9_1_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_275_84_42.symm)
    (by decide +kernel)

private def ivs_g4_2_26 : List AQInterval := [⟨8, 284, 4, 3405242, 3924892, 45200153419, 44416579809, 0⟩, ⟨8, 284, 4, 3924893, 3930000, 42377612318, 41320701093, 0⟩]
private def mask_g4_2_26 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_2_26 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_26 : Nat → Nat × Nat × Nat × Nat
  | 8 => (401016, 59867654, 21816011, 10572812866)
  | _ => (0, 0, 0, 0)
theorem standard_L4_g4_2_26 : checkProfileCanon false 26 4 2 ivs_g4_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2_26) (ySt := yStLit)
    (pSt := pSt_g4_2_26) (mask := mask_g4_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_2_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_41.symm)
    (by
      intro i hi
      simp only [mask_g4_2_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_258_84_41.symm)
    (by decide +kernel)

private def ivs_g9_1_26 : List AQInterval := [⟨2, 193, 2, 3392237, 3930000, 28676990350, 28491320849, 0⟩]
private def mask_g9_1_26 (i : Nat) : Bool := (i == 2)
private def pTbl_g9_1_26 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_62_30, tailRank_62_30)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_1_26 : Nat → Nat × Nat × Nat × Nat
  | 2 => (157542, 16848469, 6308500, 2126612059)
  | _ => (0, 0, 0, 0)
theorem standard_L4_g9_1_26 : checkProfileCanon false 26 9 1 ivs_g9_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1_26) (ySt := yStLit)
    (pSt := pSt_g9_1_26) (mask := mask_g9_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_1_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_62_30.symm)
    (by
      intro i hi
      simp only [mask_g9_1_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_184_62_30.symm)
    (by decide +kernel)

private def ivs_g4_2_27 : List AQInterval := [⟨8, 283, 4, 3536313, 3930000, 0, 0, 0⟩]
private def mask_g4_2_27 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_2_27 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_27 : Nat → Nat × Nat × Nat × Nat
  | 8 => (399168, 59390870, 21712852, 10449802594)
  | _ => (0, 0, 0, 0)
theorem standard_L4_g4_2_27 : checkProfileCanon false 27 4 2 ivs_g4_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2_27) (ySt := yStLit)
    (pSt := pSt_g4_2_27) (mask := mask_g4_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_2_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_41.symm)
    (by
      intro i hi
      simp only [mask_g4_2_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_257_84_41.symm)
    (by decide +kernel)

private def ivs_g9_1_27 : List AQInterval := [⟨2, 192, 2, 3523308, 3930000, 6927784538, 6744273646, 0⟩]
private def mask_g9_1_27 (i : Nat) : Bool := (i == 2)
private def pTbl_g9_1_27 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_62_30, tailRank_62_30)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_1_27 : Nat → Nat × Nat × Nat × Nat
  | 2 => (156519, 16660237, 6266402, 2091977371)
  | _ => (0, 0, 0, 0)
theorem standard_L4_g9_1_27 : checkProfileCanon false 27 9 1 ivs_g9_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1_27) (ySt := yStLit)
    (pSt := pSt_g9_1_27) (mask := mask_g9_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_1_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_62_30.symm)
    (by
      intro i hi
      simp only [mask_g9_1_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_183_62_30.symm)
    (by decide +kernel)

private def ivs_g4_2_28 : List AQInterval := [⟨8, 284, 4, 3667384, 3930000, 0, 0, 0⟩]
private def mask_g4_2_28 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_2_28 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_28 : Nat → Nat × Nat × Nat × Nat
  | 8 => (397320, 58915934, 21609693, 10327744042)
  | _ => (0, 0, 0, 0)
theorem standard_L4_g4_2_28 : checkProfileCanon false 28 4 2 ivs_g4_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2_28) (ySt := yStLit)
    (pSt := pSt_g4_2_28) (mask := mask_g4_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_2_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_41.symm)
    (by
      intro i hi
      simp only [mask_g4_2_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_256_84_41.symm)
    (by decide +kernel)

private def ivs_g9_1_28 : List AQInterval := [⟨2, 193, 2, 3654379, 3930000, 0, 0, 0⟩]
private def mask_g9_1_28 (i : Nat) : Bool := (i == 2)
private def pTbl_g9_1_28 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_62_30, tailRank_62_30)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_1_28 : Nat → Nat × Nat × Nat × Nat
  | 2 => (155496, 16473028, 6224304, 2057718124)
  | _ => (0, 0, 0, 0)
theorem standard_L4_g9_1_28 : checkProfileCanon false 28 9 1 ivs_g9_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1_28) (ySt := yStLit)
    (pSt := pSt_g9_1_28) (mask := mask_g9_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_1_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_62_30.symm)
    (by
      intro i hi
      simp only [mask_g9_1_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_182_62_30.symm)
    (by decide +kernel)

private def ivs_g4_2_3 : List AQInterval := [⟨8, 245, 10, 390609, 747412, 1755122160, 0, 0⟩, ⟨8, 245, 9, 747413, 757837, 0, 0, 0⟩, ⟨8, 249, 9, 757838, 1012700, 0, 0, 0⟩, ⟨8, 250, 9, 1012701, 1030401, 0, 0, 0⟩, ⟨8, 250, 8, 1030402, 1038635, 0, 0, 0⟩, ⟨8, 241, 6, 1038636, 1378882, 143446957344, 142256581054, 0⟩, ⟨8, 241, 6, 1378883, 1403168, 0, 0, 0⟩, ⟨8, 186, 0, 1403169, 3930000, 0, 0, 0⟩]
private def mask_g4_2_3 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_2_3 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_3 : Nat → Nat × Nat × Nat × Nat
  | 8 => (443520, 71343734, 24188668, 13673224642)
  | _ => (0, 0, 0, 0)
theorem standard_L4_g4_2_3 : checkProfileCanon false 3 4 2 ivs_g4_2_3 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2_3) (ySt := yStLit)
    (pSt := pSt_g4_2_3) (mask := mask_g4_2_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_2_3, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_41.symm)
    (by
      intro i hi
      simp only [mask_g4_2_3, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_281_84_41.symm)
    (by decide +kernel)

private def ivs_g4_2_4 : List AQInterval := [⟨8, 245, 9, 521680, 889878, 36217270637, 34467228406, 0⟩, ⟨8, 245, 9, 889879, 898722, 0, 0, 0⟩, ⟨8, 250, 8, 898723, 1187288, 27177064678, 25622467272, 0⟩, ⟨8, 250, 8, 1187289, 1197640, 0, 0, 0⟩, ⟨8, 247, 6, 1197641, 1554211, 123537644673, 122351220382, 0⟩, ⟨8, 247, 6, 1554212, 1575127, 0, 0, 0⟩, ⟨8, 186, 0, 1575128, 3930000, 0, 0, 0⟩]
private def mask_g4_2_4 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_2_4 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_4 : Nat → Nat × Nat × Nat × Nat
  | 8 => (441672, 70824446, 24085509, 13527304714)
  | _ => (0, 0, 0, 0)
theorem standard_L4_g4_2_4 : checkProfileCanon false 4 4 2 ivs_g4_2_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2_4) (ySt := yStLit)
    (pSt := pSt_g4_2_4) (mask := mask_g4_2_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_2_4, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_41.symm)
    (by
      intro i hi
      simp only [mask_g4_2_4, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_280_84_41.symm)
    (by decide +kernel)

private def ivs_g4_2_5 : List AQInterval := [⟨8, 253, 9, 652751, 1041029, 2651939027, 908559514, 0⟩, ⟨8, 253, 9, 1041030, 1042762, 0, 0, 0⟩, ⟨8, 253, 8, 1042763, 1050331, 0, 0, 0⟩, ⟨8, 257, 8, 1050332, 1338088, 0, 0, 0⟩, ⟨8, 257, 7, 1338089, 1347667, 0, 0, 0⟩, ⟨8, 252, 6, 1347668, 1723227, 80485458024, 79307579592, 0⟩, ⟨8, 252, 6, 1723228, 1739498, 0, 0, 0⟩, ⟨8, 187, 0, 1739499, 3930000, 0, 0, 0⟩]
private def mask_g4_2_5 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_2_5 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_5 : Nat → Nat × Nat × Nat × Nat
  | 8 => (439824, 70307006, 23982350, 13382421514)
  | _ => (0, 0, 0, 0)
theorem standard_L4_g4_2_5 : checkProfileCanon false 5 4 2 ivs_g4_2_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2_5) (ySt := yStLit)
    (pSt := pSt_g4_2_5) (mask := mask_g4_2_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_2_5, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_41.symm)
    (by
      intro i hi
      simp only [mask_g4_2_5, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_279_84_41.symm)
    (by decide +kernel)

private def ivs_g4_2_6 : List AQInterval := [⟨8, 247, 9, 783822, 909317, 0, 0, 0⟩, ⟨8, 247, 8, 909318, 1047962, 24365417697, 23335406358, 0⟩, ⟨8, 258, 8, 1047963, 1328227, 14788593660, 13236455366, 0⟩, ⟨8, 258, 8, 1328228, 1343117, 0, 0, 0⟩, ⟨8, 258, 7, 1343118, 1348365, 5228549650, 3379510216, 0⟩, ⟨8, 262, 7, 1348366, 1704305, 5312991615, 3956384572, 0⟩, ⟨8, 262, 7, 1704306, 1706249, 0, 0, 0⟩, ⟨8, 262, 6, 1706250, 1717730, 3518529093, 2164579830, 0⟩, ⟨8, 198, 0, 1717731, 3930000, 543312000000, 543204152568, 0⟩]
private def mask_g4_2_6 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_2_6 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_6 : Nat → Nat × Nat × Nat × Nat
  | 8 => (437976, 69791414, 23879191, 13238571346)
  | _ => (0, 0, 0, 0)
theorem standard_L4_g4_2_6 : checkProfileCanon false 6 4 2 ivs_g4_2_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2_6) (ySt := yStLit)
    (pSt := pSt_g4_2_6) (mask := mask_g4_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_2_6, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_41.symm)
    (by
      intro i hi
      simp only [mask_g4_2_6, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_278_84_41.symm)
    (by decide +kernel)

private def ivs_g4_2_7 : List AQInterval := [⟨8, 258, 8, 914893, 1282353, 32597227299, 31041553990, 0⟩, ⟨8, 259, 8, 1282354, 1302279, 0, 0, 0⟩, ⟨8, 260, 7, 1302280, 1620118, 28909280961, 27547990054, 0⟩, ⟨8, 260, 7, 1620119, 1633033, 0, 0, 0⟩, ⟨8, 263, 6, 1633034, 2042700, 46751838944, 45580656635, 0⟩, ⟨8, 263, 6, 2042701, 2059285, 0, 0, 0⟩, ⟨8, 189, 0, 2059286, 3930000, 0, 0, 0⟩]
private def mask_g4_2_7 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_2_7 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_7 : Nat → Nat × Nat × Nat × Nat
  | 8 => (436128, 69277670, 23776032, 13095750514)
  | _ => (0, 0, 0, 0)
theorem standard_L4_g4_2_7 : checkProfileCanon false 7 4 2 ivs_g4_2_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2_7) (ySt := yStLit)
    (pSt := pSt_g4_2_7) (mask := mask_g4_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_2_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_41.symm)
    (by
      intro i hi
      simp only [mask_g4_2_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_277_84_41.symm)
    (by decide +kernel)

private def ivs_g4_2_8 : List AQInterval := [⟨8, 265, 8, 1045964, 1434021, 0, 0, 0⟩, ⟨8, 265, 7, 1434022, 1443132, 0, 0, 0⟩, ⟨8, 266, 7, 1443133, 1773692, 1231028089, 0, 0⟩, ⟨8, 266, 6, 1773693, 1785021, 0, 0, 0⟩, ⟨8, 269, 6, 1785022, 2225320, 23640537422, 22473942707, 0⟩, ⟨8, 269, 6, 2225321, 2241544, 0, 0, 0⟩, ⟨8, 188, 0, 2241545, 3930000, 0, 0, 0⟩]
private def mask_g4_2_8 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_2_8 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_8 : Nat → Nat × Nat × Nat × Nat
  | 8 => (434280, 68765774, 23672873, 12953955322)
  | _ => (0, 0, 0, 0)
theorem standard_L4_g4_2_8 : checkProfileCanon false 8 4 2 ivs_g4_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2_8) (ySt := yStLit)
    (pSt := pSt_g4_2_8) (mask := mask_g4_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_2_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_41.symm)
    (by
      intro i hi
      simp only [mask_g4_2_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_276_84_41.symm)
    (by decide +kernel)

private def ivs_g9_1_8 : List AQInterval := [⟨8, 247, 4, 1032959, 1913503, 0, 0, 0⟩, ⟨8, 242, 3, 1913504, 1930151, 85588986656, 85169699473, 0⟩, ⟨8, 242, 3, 1930152, 2839014, 53984538166, 53392871201, 0⟩, ⟨8, 242, 3, 2839015, 2873693, 4031077056, 3663867936, 0⟩, ⟨8, 197, 0, 2873694, 3930000, 464120000000, 464027872180, 0⟩]
private def mask_g9_1_8 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_1_8 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_42, tailRank_79_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_1_8 : Nat → Nat × Nat × Nat × Nat
  | 8 => (389500, 61219560, 20000620, 11506075180)
  | _ => (0, 0, 0, 0)
theorem standard_L4_g9_1_8 : checkProfileCanon false 8 9 1 ivs_g9_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1_8) (ySt := yStLit)
    (pSt := pSt_g9_1_8) (mask := mask_g9_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_1_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_42.symm)
    (by
      intro i hi
      simp only [mask_g9_1_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_276_79_42.symm)
    (by decide +kernel)

private def ivs_g4_2_9 : List AQInterval := [⟨8, 265, 8, 1177035, 1360253, 0, 0, 0⟩, ⟨8, 263, 7, 1360254, 1373419, 44075635593, 43128216531, 0⟩, ⟨8, 263, 7, 1373420, 1669394, 16504846048, 15146017422, 0⟩, ⟨8, 263, 7, 1669395, 1683338, 0, 0, 0⟩, ⟨8, 263, 6, 1683339, 1685808, 64100027129, 63304073095, 0⟩, ⟨8, 264, 6, 1685809, 2053241, 34869030970, 33700207398, 0⟩, ⟨8, 264, 6, 2053242, 2070025, 0, 0, 0⟩, ⟨8, 264, 5, 2070026, 2071141, 32069631159, 30244453361, 0⟩, ⟨8, 244, 4, 2071142, 2139260, 177954749178, 177422848578, 0⟩, ⟨8, 237, 3, 2139261, 2837771, 257021569576, 256389599760, 0⟩, ⟨8, 175, 0, 2837772, 3930000, 0, 0, 0⟩]
private def mask_g4_2_9 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_2_9 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_9 : Nat → Nat × Nat × Nat × Nat
  | 8 => (432432, 68255726, 23569714, 12813182074)
  | _ => (0, 0, 0, 0)
theorem standard_L4_g4_2_9 : checkProfileCanon false 9 4 2 ivs_g4_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2_9) (ySt := yStLit)
    (pSt := pSt_g4_2_9) (mask := mask_g4_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_2_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_41.symm)
    (by
      intro i hi
      simp only [mask_g4_2_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_275_84_41.symm)
    (by decide +kernel)

private def ivs_g9_1_9 : List AQInterval := [⟨8, 246, 4, 1164030, 1850839, 0, 0, 0⟩, ⟨8, 240, 3, 1850840, 1865991, 83208998575, 82794915665, 0⟩, ⟨8, 240, 3, 1865992, 2672142, 63402216658, 62808680283, 0⟩, ⟨8, 240, 3, 2672143, 2704937, 2079089200, 1717088720, 0⟩, ⟨8, 233, 2, 2704938, 3930000, 135615323467, 135201103135, 0⟩]
private def mask_g9_1_9 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_1_9 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_42, tailRank_79_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_1_9 : Nat → Nat × Nat × Nat × Nat
  | 8 => (387860, 60766920, 19914520, 11381146540)
  | _ => (0, 0, 0, 0)
theorem standard_L4_g9_1_9 : checkProfileCanon false 9 9 1 ivs_g9_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1_9) (ySt := yStLit)
    (pSt := pSt_g9_1_9) (mask := mask_g9_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_1_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_42.symm)
    (by
      intro i hi
      simp only [mask_g9_1_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_275_79_42.symm)
    (by decide +kernel)

theorem groupLo_9_1_ok (d : Nat) (hd1 : 8 ≤ d) (hd2 : d ≤ 28) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 9 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => exact ⟨ivs_g9_1_8, standard_L4_g9_1_8⟩
  | 9 => exact ⟨ivs_g9_1_9, standard_L4_g9_1_9⟩
  | 10 => exact ⟨ivs_g9_1_10, standard_L4_g9_1_10⟩
  | 11 => exact ⟨ivs_g9_1_11, standard_L4_g9_1_11⟩
  | 12 => exact ⟨ivs_g9_1_12, standard_L4_g9_1_12⟩
  | 13 => exact ⟨ivs_g9_1_13, standard_L4_g9_1_13⟩
  | 14 => exact ⟨ivs_g9_1_14, standard_L4_g9_1_14⟩
  | 15 => exact ⟨ivs_g9_1_15, standard_L4_g9_1_15⟩
  | 16 => exact ⟨ivs_g9_1_16, standard_L4_g9_1_16⟩
  | 17 => exact ⟨ivs_g9_1_17, standard_L4_g9_1_17⟩
  | 18 => exact ⟨ivs_g9_1_18, standard_L4_g9_1_18⟩
  | 19 => exact ⟨ivs_g9_1_19, standard_L4_g9_1_19⟩
  | 20 => exact ⟨ivs_g9_1_20, standard_L4_g9_1_20⟩
  | 21 => exact ⟨ivs_g9_1_21, standard_L4_g9_1_21⟩
  | 22 => exact ⟨ivs_g9_1_22, standard_L4_g9_1_22⟩
  | 23 => exact ⟨ivs_g9_1_23, standard_L4_g9_1_23⟩
  | 24 => exact ⟨ivs_g9_1_24, standard_L4_g9_1_24⟩
  | 25 => exact ⟨ivs_g9_1_25, standard_L4_g9_1_25⟩
  | 26 => exact ⟨ivs_g9_1_26, standard_L4_g9_1_26⟩
  | 27 => exact ⟨ivs_g9_1_27, standard_L4_g9_1_27⟩
  | 28 => exact ⟨ivs_g9_1_28, standard_L4_g9_1_28⟩
  | _ + 29 => omega

theorem groupLo_4_2_ok (d : Nat) (hd1 : 2 ≤ d) (hd2 : d ≤ 28) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 4 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => exact ⟨ivs_g4_2_2, standard_L4_g4_2_2⟩
  | 3 => exact ⟨ivs_g4_2_3, standard_L4_g4_2_3⟩
  | 4 => exact ⟨ivs_g4_2_4, standard_L4_g4_2_4⟩
  | 5 => exact ⟨ivs_g4_2_5, standard_L4_g4_2_5⟩
  | 6 => exact ⟨ivs_g4_2_6, standard_L4_g4_2_6⟩
  | 7 => exact ⟨ivs_g4_2_7, standard_L4_g4_2_7⟩
  | 8 => exact ⟨ivs_g4_2_8, standard_L4_g4_2_8⟩
  | 9 => exact ⟨ivs_g4_2_9, standard_L4_g4_2_9⟩
  | 10 => exact ⟨ivs_g4_2_10, standard_L4_g4_2_10⟩
  | 11 => exact ⟨ivs_g4_2_11, standard_L4_g4_2_11⟩
  | 12 => exact ⟨ivs_g4_2_12, standard_L4_g4_2_12⟩
  | 13 => exact ⟨ivs_g4_2_13, standard_L4_g4_2_13⟩
  | 14 => exact ⟨ivs_g4_2_14, standard_L4_g4_2_14⟩
  | 15 => exact ⟨ivs_g4_2_15, standard_L4_g4_2_15⟩
  | 16 => exact ⟨ivs_g4_2_16, standard_L4_g4_2_16⟩
  | 17 => exact ⟨ivs_g4_2_17, standard_L4_g4_2_17⟩
  | 18 => exact ⟨ivs_g4_2_18, standard_L4_g4_2_18⟩
  | 19 => exact ⟨ivs_g4_2_19, standard_L4_g4_2_19⟩
  | 20 => exact ⟨ivs_g4_2_20, standard_L4_g4_2_20⟩
  | 21 => exact ⟨ivs_g4_2_21, standard_L4_g4_2_21⟩
  | 22 => exact ⟨ivs_g4_2_22, standard_L4_g4_2_22⟩
  | 23 => exact ⟨ivs_g4_2_23, standard_L4_g4_2_23⟩
  | 24 => exact ⟨ivs_g4_2_24, standard_L4_g4_2_24⟩
  | 25 => exact ⟨ivs_g4_2_25, standard_L4_g4_2_25⟩
  | 26 => exact ⟨ivs_g4_2_26, standard_L4_g4_2_26⟩
  | 27 => exact ⟨ivs_g4_2_27, standard_L4_g4_2_27⟩
  | 28 => exact ⟨ivs_g4_2_28, standard_L4_g4_2_28⟩
  | _ + 29 => omega

end Koala7000.Anchor25QCert
