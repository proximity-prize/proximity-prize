import ProximityPrize.SubmissionLower.Anchor25QCertBanks
import ProximityPrize.SubmissionLower.AnchorRankGroup10
import ProximityPrize.SubmissionLower.AnchorRankGroup14
import ProximityPrize.SubmissionLower.AnchorRankGroup2
import ProximityPrize.SubmissionLower.AnchorRankGroup28
import ProximityPrize.SubmissionLower.AnchorRankGroup29
import ProximityPrize.SubmissionLower.AnchorRankGroup3
import ProximityPrize.SubmissionLower.AnchorRankGroup5
import ProximityPrize.SubmissionLower.AnchorRankGroup9
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank10
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank2
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank5
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank7

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

private def ivs_g4_2_10 : List AQInterval := [⟨13, 281, 8, 1306959, 1497410, 0, 0, 0⟩, ⟨13, 277, 7, 1497411, 1556747, 91665306792, 90587005167, 0⟩, ⟨13, 280, 7, 1556748, 2137178, 50714389854, 49122274712, 0⟩, ⟨13, 280, 7, 2137179, 2149319, 0, 0, 0⟩, ⟨13, 228, 2, 2149320, 4486000, 766092708203, 765563221577, 0⟩, ⟨13, 228, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g4_2_10 (i : Nat) : Bool := (i == 13)
private def pTbl_g4_2_10 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_89_41, tailRank_89_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_10 : Nat → Nat × Nat × Nat × Nat
  | 13 => (507297, 84488446, 29218294, 16727649694)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g4_2_10 : checkProfileCanon true 10 4 2 ivs_g4_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2_10) (ySt := yStLit)
    (pSt := pSt_g4_2_10) (mask := mask_g4_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_2_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_89_41.symm)
    (by
      intro i hi
      simp only [mask_g4_2_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_290_89_41.symm)
    (by decide +kernel)

private def ivs_g9_1_10 : List AQInterval := [⟨13, 266, 4, 1288219, 1736838, 70449715608, 69535819623, 0⟩, ⟨8, 231, 3, 1736839, 2870611, 81065871413, 80468828803, 0⟩, ⟨8, 232, 3, 2870612, 2933352, 0, 0, 0⟩, ⟨8, 188, 0, 2933353, 4486000, 434600000000, 434513731900, 0⟩, ⟨8, 188, 0, 4486001, 4550000, 434600000000, 434513731900, 0⟩]
private def mask_g9_1_10 (i : Nat) : Bool := (i == 8) || (i == 13)
private def pTbl_g9_1_10 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_42, tailRank_79_42)
  | 13 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_1_10 : Nat → Nat × Nat × Nat × Nat
  | 8 => (386220, 60315920, 19828420, 11257121540)
  | 13 => (460401, 76141820, 25138015, 15041914538)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g9_1_10 : checkProfileCanon true 10 9 1 ivs_g9_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1_10) (ySt := yStLit)
    (pSt := pSt_g9_1_10) (mask := mask_g9_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_1_10, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_79_42.symm
      · exact rank_eq_84_42.symm)
    (by
      intro i hi
      simp only [mask_g9_1_10, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_274_79_42.symm
      · exact groupStats_290_84_42.symm)
    (by decide +kernel)

private def ivs_g4_2_11 : List AQInterval := [⟨12, 292, 8, 1438030, 1945282, 0, 0, 0⟩, ⟨12, 294, 8, 1945283, 1986128, 0, 0, 0⟩, ⟨12, 294, 7, 1986129, 1989018, 0, 0, 0⟩, ⟨12, 289, 6, 1989019, 2795201, 135391031685, 133797012866, 0⟩, ⟨12, 289, 6, 2795202, 2800042, 0, 0, 0⟩, ⟨12, 189, 0, 2800043, 4486000, 0, 0, 0⟩, ⟨12, 189, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g4_2_11 (i : Nat) : Bool := (i == 12)
private def pTbl_g4_2_11 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_96_45, tailRank_96_45)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_11 : Nat → Nat × Nat × Nat × Nat
  | 12 => (590824, 100550710, 36687599, 20234415370)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g4_2_11 : checkProfileCanon true 11 4 2 ivs_g4_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2_11) (ySt := yStLit)
    (pSt := pSt_g4_2_11) (mask := mask_g4_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_2_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_96_45.symm)
    (by
      intro i hi
      simp only [mask_g4_2_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_294_96_45.symm)
    (by decide +kernel)

private def ivs_g9_1_11 : List AQInterval := [⟨13, 268, 4, 1419290, 2856349, 9415431963, 8507593631, 0⟩, ⟨13, 268, 4, 2856350, 2874133, 0, 0, 0⟩, ⟨13, 233, 2, 2874134, 4486000, 245402646829, 244924838691, 0⟩, ⟨13, 233, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_1_11 (i : Nat) : Bool := (i == 13)
private def pTbl_g9_1_11 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_1_11 : Nat → Nat × Nat × Nat × Nat
  | 13 => (458552, 75605610, 25034772, 14886413638)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g9_1_11 : checkProfileCanon true 11 9 1 ivs_g9_1_11 = true :=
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

private def ivs_g4_2_12 : List AQInterval := [⟨9, 290, 8, 1569101, 1579304, 24320188314, 22804534815, 0⟩, ⟨9, 291, 8, 1579305, 1604358, 27724166821, 26199642754, 0⟩, ⟨9, 292, 8, 1604359, 1663636, 0, 0, 0⟩, ⟨9, 293, 8, 1663637, 1717934, 0, 0, 0⟩, ⟨9, 288, 7, 1717935, 2031394, 151448674164, 150113285661, 0⟩, ⟨8, 259, 5, 2031395, 2887916, 68326120842, 67344306383, 0⟩, ⟨8, 259, 5, 2887917, 2895867, 0, 0, 0⟩, ⟨8, 174, 0, 2895868, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g4_2_12 (i : Nat) : Bool := (i == 8) || (i == 9)
private def pTbl_g4_2_12 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_41, tailRank_84_41)
  | 9 => (baseRank_100_47, tailRank_100_47)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_12 : Nat → Nat × Nat × Nat × Nat
  | 8 => (426888, 66736670, 23260237, 12396957034)
  | 9 => (624672, 105630696, 40346120, 21020642424)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g4_2_12 : checkProfileCanon true 12 4 2 ivs_g4_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2_12) (ySt := yStLit)
    (pSt := pSt_g4_2_12) (mask := mask_g4_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_2_12, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_84_41.symm
      · exact rank_eq_100_47.symm)
    (by
      intro i hi
      simp only [mask_g4_2_12, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_272_84_41.symm
      · exact groupStats_290_100_47.symm)
    (by decide +kernel)

private def ivs_g9_1_12 : List AQInterval := [⟨13, 270, 4, 1550361, 2815735, 0, 0, 0⟩, ⟨13, 270, 3, 2815736, 2827145, 149738806039, 149249941827, 0⟩, ⟨13, 235, 2, 2827146, 4486000, 316186233614, 315701400205, 0⟩, ⟨13, 235, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_1_12 (i : Nat) : Bool := (i == 13)
private def pTbl_g9_1_12 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_1_12 : Nat → Nat × Nat × Nat × Nat
  | 13 => (456703, 75071249, 24931529, 14731983309)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g9_1_12 : checkProfileCanon true 12 9 1 ivs_g9_1_12 = true :=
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

private def ivs_g4_2_13 : List AQInterval := [⟨13, 290, 7, 1700172, 2219354, 36858473832, 35267733890, 0⟩, ⟨13, 290, 7, 2219355, 2244725, 0, 0, 0⟩, ⟨13, 278, 5, 2244726, 3112272, 183992143424, 182840252390, 0⟩, ⟨13, 278, 5, 3112273, 3123223, 0, 0, 0⟩, ⟨13, 186, 0, 3123224, 4486000, 0, 0, 0⟩, ⟨13, 186, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g4_2_13 (i : Nat) : Bool := (i == 13)
private def pTbl_g4_2_13 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_89_41, tailRank_89_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_13 : Nat → Nat × Nat × Nat × Nat
  | 13 => (501123, 82704160, 28854007, 16211986924)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g4_2_13 : checkProfileCanon true 13 4 2 ivs_g4_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2_13) (ySt := yStLit)
    (pSt := pSt_g4_2_13) (mask := mask_g4_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_2_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_89_41.symm)
    (by
      intro i hi
      simp only [mask_g4_2_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_287_89_41.symm)
    (by decide +kernel)

private def ivs_g9_1_13 : List AQInterval := [⟨13, 265, 4, 1681432, 2573614, 0, 0, 0⟩, ⟨13, 264, 4, 2573615, 2577961, 0, 0, 0⟩, ⟨13, 265, 3, 2577962, 2599214, 172854819214, 172368891214, 0⟩, ⟨13, 264, 3, 2599215, 4321935, 87745640797, 87056754154, 0⟩, ⟨13, 264, 3, 4321936, 4330799, 0, 0, 0⟩, ⟨13, 186, 0, 4330800, 4486000, 0, 0, 0⟩, ⟨13, 186, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_1_13 (i : Nat) : Bool := (i == 13)
private def pTbl_g9_1_13 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_1_13 : Nat → Nat × Nat × Nat × Nat
  | 13 => (454854, 74538737, 24828286, 14578619853)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g9_1_13 : checkProfileCanon true 13 9 1 ivs_g9_1_13 = true :=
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

private def ivs_g4_2_14 : List AQInterval := [⟨12, 301, 7, 1831243, 2464283, 51371551117, 49522441022, 0⟩, ⟨12, 302, 7, 2464284, 2481071, 0, 0, 0⟩, ⟨12, 290, 5, 2481072, 3489796, 141090889971, 139759735651, 0⟩, ⟨12, 290, 5, 3489797, 3495079, 0, 0, 0⟩, ⟨12, 189, 0, 3495080, 4486000, 0, 0, 0⟩, ⟨12, 189, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g4_2_14 (i : Nat) : Bool := (i == 12)
private def pTbl_g4_2_14 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_96_45, tailRank_96_45)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_14 : Nat → Nat × Nat × Nat × Nat
  | 12 => (583648, 98448142, 36230336, 19618358162)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g4_2_14 : checkProfileCanon true 14 4 2 ivs_g4_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2_14) (ySt := yStLit)
    (pSt := pSt_g4_2_14) (mask := mask_g4_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_2_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_96_45.symm)
    (by
      intro i hi
      simp only [mask_g4_2_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_291_96_45.symm)
    (by decide +kernel)

private def ivs_g9_1_14 : List AQInterval := [⟨13, 265, 4, 1812503, 2288431, 0, 0, 0⟩, ⟨13, 254, 3, 2288432, 2305882, 217014852414, 216537721934, 0⟩, ⟨13, 255, 3, 2305883, 3506741, 214311665180, 213610216859, 0⟩, ⟨13, 255, 3, 3506742, 3603339, 0, 0, 0⟩, ⟨13, 200, 0, 3603340, 4486000, 1020648000000, 1020546700686, 0⟩, ⟨13, 200, 0, 4486001, 4550000, 1020648000000, 1020546700686, 0⟩]
private def mask_g9_1_14 (i : Nat) : Bool := (i == 13)
private def pTbl_g9_1_14 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_1_14 : Nat → Nat × Nat × Nat × Nat
  | 13 => (453005, 74008074, 24725043, 14426319572)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g9_1_14 : checkProfileCanon true 14 9 1 ivs_g9_1_14 = true :=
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

private def ivs_g4_2_15 : List AQInterval := [⟨4, 270, 6, 1962314, 2455891, 11101575885, 9924033284, 0⟩, ⟨4, 270, 6, 2455892, 2462307, 0, 0, 0⟩, ⟨4, 271, 5, 2462308, 3167474, 28283354829, 27298291468, 0⟩, ⟨4, 271, 5, 3167475, 3172286, 0, 0, 0⟩, ⟨4, 185, 0, 3172287, 4486000, 490032000000, 489934728648, 0⟩, ⟨4, 185, 0, 4486001, 4550000, 490032000000, 489934728648, 0⟩]
private def mask_g4_2_15 (i : Nat) : Bool := (i == 4)
private def pTbl_g4_2_15 : Nat → BTree Nat × BTree Nat
  | 4 => (baseRank_87_40, tailRank_87_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_15 : Nat → Nat × Nat × Nat × Nat
  | 4 => (426072, 64116784, 23916940, 11383185224)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g4_2_15 : checkProfileCanon true 15 4 2 ivs_g4_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2_15) (ySt := yStLit)
    (pSt := pSt_g4_2_15) (mask := mask_g4_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_2_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_87_40.symm)
    (by
      intro i hi
      simp only [mask_g4_2_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_259_87_40.symm)
    (by decide +kernel)

private def ivs_g9_1_15 : List AQInterval := [⟨12, 281, 4, 1943574, 3138018, 0, 0, 0⟩, ⟨12, 279, 3, 3138019, 3150888, 174414625672, 173851706668, 0⟩, ⟨12, 243, 2, 3150889, 4486000, 488231178345, 487856524284, 0⟩, ⟨12, 243, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_1_15 (i : Nat) : Bool := (i == 12)
private def pTbl_g9_1_15 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_91_46, tailRank_91_46)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_1_15 : Nat → Nat × Nat × Nat × Nat
  | 12 => (530771, 88647405, 31332785, 17566644565)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g9_1_15 : checkProfileCanon true 15 9 1 ivs_g9_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1_15) (ySt := yStLit)
    (pSt := pSt_g9_1_15) (mask := mask_g9_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_1_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_91_46.symm)
    (by
      intro i hi
      simp only [mask_g9_1_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_290_91_46.symm)
    (by decide +kernel)

private def ivs_g4_2_16 : List AQInterval := [⟨8, 279, 6, 2093385, 2677674, 10623255722, 9459244937, 0⟩, ⟨8, 279, 6, 2677675, 2713856, 0, 0, 0⟩, ⟨8, 263, 4, 2713857, 3885214, 87991748451, 87199680710, 0⟩, ⟨8, 263, 4, 3885215, 3895036, 0, 0, 0⟩, ⟨8, 174, 0, 3895037, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g4_2_16 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_2_16 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_16 : Nat → Nat × Nat × Nat × Nat
  | 8 => (419496, 64737134, 22847601, 11856073306)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g4_2_16 : checkProfileCanon true 16 4 2 ivs_g4_2_16 = true :=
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

private def ivs_g9_1_16 : List AQInterval := [⟨8, 248, 3, 2074645, 3476692, 68493346160, 67898799196, 0⟩, ⟨8, 248, 3, 3476693, 3568302, 0, 0, 0⟩, ⟨8, 224, 2, 3568303, 4486000, 25947983978, 25555532613, 0⟩, ⟨8, 224, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_1_16 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_1_16 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_42, tailRank_79_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_1_16 : Nat → Nat × Nat × Nat × Nat
  | 8 => (376380, 57644360, 19311820, 10531764300)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g9_1_16 : checkProfileCanon true 16 9 1 ivs_g9_1_16 = true :=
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

private def ivs_g4_2_17 : List AQInterval := [⟨2, 203, 4, 2224456, 2756952, 35610980782, 35241799772, 0⟩, ⟨2, 204, 4, 2756953, 2794495, 0, 0, 0⟩, ⟨2, 199, 3, 2794496, 3850301, 52133601871, 51854192646, 0⟩, ⟨2, 199, 3, 3850302, 3857134, 0, 0, 0⟩, ⟨2, 129, 0, 3857135, 4486000, 0, 0, 0⟩, ⟨2, 129, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g4_2_17 (i : Nat) : Bool := (i == 2)
private def pTbl_g4_2_17 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_67_29, tailRank_67_29)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_17 : Nat → Nat × Nat × Nat × Nat
  | 2 => (187785, 21148725, 8056380, 2803765185)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g4_2_17 : checkProfileCanon true 17 4 2 ivs_g4_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2_17) (ySt := yStLit)
    (pSt := pSt_g4_2_17) (mask := mask_g4_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_2_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_67_29.symm)
    (by
      intro i hi
      simp only [mask_g4_2_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_193_67_29.symm)
    (by decide +kernel)

private def ivs_g9_1_17 : List AQInterval := [⟨8, 252, 3, 2205716, 3787165, 47733820115, 47143393917, 0⟩, ⟨8, 252, 3, 3787166, 3815399, 0, 0, 0⟩, ⟨8, 208, 1, 3815400, 4486000, 247695710568, 247531638408, 0⟩, ⟨8, 208, 1, 4486001, 4550000, 247695710568, 247531638408, 0⟩]
private def mask_g9_1_17 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_1_17 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_42, tailRank_79_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_1_17 : Nat → Nat × Nat × Nat × Nat
  | 8 => (374740, 57204840, 19225720, 10413972940)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g9_1_17 : checkProfileCanon true 17 9 1 ivs_g9_1_17 = true :=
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

private def ivs_g4_2_18 : List AQInterval := [⟨2, 209, 4, 2355527, 3019509, 13193115031, 12826158995, 0⟩, ⟨2, 210, 4, 3019510, 3044533, 0, 0, 0⟩, ⟨2, 205, 3, 3044534, 4234528, 20241215151, 19964971245, 0⟩, ⟨2, 205, 3, 4234529, 4239591, 0, 0, 0⟩, ⟨2, 124, 0, 4239592, 4486000, 0, 0, 0⟩, ⟨2, 124, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g4_2_18 (i : Nat) : Bool := (i == 2)
private def pTbl_g4_2_18 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_67_29, tailRank_67_29)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_18 : Nat → Nat × Nat × Nat × Nat
  | 2 => (186615, 20922915, 8004715, 2760183855)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g4_2_18 : checkProfileCanon true 18 4 2 ivs_g4_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2_18) (ySt := yStLit)
    (pSt := pSt_g4_2_18) (mask := mask_g4_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_2_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_67_29.symm)
    (by
      intro i hi
      simp only [mask_g4_2_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_192_67_29.symm)
    (by decide +kernel)

private def ivs_g9_1_18 : List AQInterval := [⟨8, 255, 3, 2336787, 3982628, 32499447742, 31912045567, 0⟩, ⟨8, 255, 3, 3982629, 4002633, 0, 0, 0⟩, ⟨8, 207, 1, 4002634, 4486000, 236111714616, 235951548936, 0⟩, ⟨8, 207, 1, 4486001, 4550000, 236111714616, 235951548936, 0⟩]
private def mask_g9_1_18 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_1_18 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_42, tailRank_79_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_1_18 : Nat → Nat × Nat × Nat × Nat
  | 8 => (373100, 56766960, 19139620, 10297058980)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g9_1_18 : checkProfileCanon true 18 9 1 ivs_g9_1_18 = true :=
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

private def ivs_g4_2_19 : List AQInterval := [⟨2, 214, 4, 2486598, 3195415, 0, 0, 0⟩, ⟨2, 215, 4, 3195416, 3198554, 0, 0, 0⟩, ⟨2, 182, 2, 3198555, 4424369, 152603195351, 152405226174, 0⟩, ⟨2, 182, 2, 4424370, 4439251, 0, 0, 0⟩, ⟨2, 123, 0, 4439252, 4486000, 0, 0, 0⟩, ⟨2, 123, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g4_2_19 (i : Nat) : Bool := (i == 2)
private def pTbl_g4_2_19 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_67_29, tailRank_67_29)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_19 : Nat → Nat × Nat × Nat × Nat
  | 2 => (185445, 20698275, 7953050, 2717052975)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g4_2_19 : checkProfileCanon true 19 4 2 ivs_g4_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2_19) (ySt := yStLit)
    (pSt := pSt_g4_2_19) (mask := mask_g4_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_2_19, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_67_29.symm)
    (by
      intro i hi
      simp only [mask_g4_2_19, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_191_67_29.symm)
    (by decide +kernel)

private def ivs_g9_1_19 : List AQInterval := [⟨8, 258, 3, 2467858, 4144817, 20395372100, 19810372585, 0⟩, ⟨8, 258, 3, 4144818, 4163044, 0, 0, 0⟩, ⟨8, 208, 1, 4163045, 4486000, 229551714616, 229392851096, 0⟩, ⟨8, 208, 1, 4486001, 4550000, 229551714616, 229392851096, 0⟩]
private def mask_g9_1_19 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_1_19 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_42, tailRank_79_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_1_19 : Nat → Nat × Nat × Nat × Nat
  | 8 => (371460, 56330720, 19053520, 10181019140)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g9_1_19 : checkProfileCanon true 19 9 1 ivs_g9_1_19 = true :=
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

private def ivs_g4_2_2 : List AQInterval := [⟨8, 231, 10, 258391, 714575, 41603304753, 39658543048, 0⟩, ⟨8, 231, 10, 714576, 730826, 0, 0, 0⟩, ⟨8, 239, 8, 730827, 1301159, 50336262488, 48777067981, 0⟩, ⟨8, 239, 8, 1301160, 1303449, 0, 0, 0⟩, ⟨8, 174, 0, 1303450, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g4_2_2 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_2_2 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_2 : Nat → Nat × Nat × Nat × Nat
  | 8 => (445368, 71864870, 24291827, 13820184994)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g4_2_2 : checkProfileCanon true 2 4 2 ivs_g4_2_2 = true :=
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

private def ivs_g4_2_20 : List AQInterval := [⟨8, 280, 5, 2617669, 3347775, 37615276425, 36639558069, 0⟩, ⟨8, 281, 5, 3347776, 3376214, 0, 0, 0⟩, ⟨8, 247, 3, 3376215, 4486000, 59899759245, 59306918108, 0⟩, ⟨8, 247, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g4_2_20 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_2_20 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_20 : Nat → Nat × Nat × Nat × Nat
  | 8 => (412104, 62767166, 22434965, 11331067594)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g4_2_20 : checkProfileCanon true 20 4 2 ivs_g4_2_20 = true :=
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

private def ivs_g9_1_20 : List AQInterval := [⟨8, 261, 3, 2598929, 4274624, 11111795469, 10528638743, 0⟩, ⟨8, 261, 3, 4274625, 4303772, 0, 0, 0⟩, ⟨8, 208, 1, 4303773, 4486000, 220479716640, 220323457440, 0⟩, ⟨8, 208, 1, 4486001, 4550000, 220479716640, 220323457440, 0⟩]
private def mask_g9_1_20 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_1_20 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_42, tailRank_79_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_1_20 : Nat → Nat × Nat × Nat × Nat
  | 8 => (369820, 55896120, 18967420, 10065850140)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g9_1_20 : checkProfileCanon true 20 9 1 ivs_g9_1_20 = true :=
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

private def ivs_g4_2_21 : List AQInterval := [⟨8, 286, 5, 2748740, 3561949, 14954829344, 13983609086, 0⟩, ⟨8, 287, 5, 3561950, 3584465, 0, 0, 0⟩, ⟨8, 247, 3, 3584466, 4486000, 13546526772, 12962886752, 0⟩, ⟨8, 266, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g4_2_21 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_2_21 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_21 : Nat → Nat × Nat × Nat × Nat
  | 8 => (410256, 62279294, 22331806, 11202269386)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g4_2_21 : checkProfileCanon true 21 4 2 ivs_g4_2_21 = true :=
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

private def ivs_g9_1_21 : List AQInterval := [⟨8, 264, 3, 2730000, 4384570, 3031710850, 2450158021, 0⟩, ⟨8, 264, 3, 4384571, 4410099, 0, 0, 0⟩, ⟨8, 265, 3, 4410100, 4412832, 871393782, 271150635, 0⟩, ⟨8, 210, 1, 4412833, 4486000, 225503712592, 225344849072, 0⟩, ⟨8, 210, 1, 4486001, 4550000, 225503712592, 225344849072, 0⟩]
private def mask_g9_1_21 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_1_21 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_42, tailRank_79_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_1_21 : Nat → Nat × Nat × Nat × Nat
  | 8 => (368180, 55463160, 18881320, 9951548700)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g9_1_21 : checkProfileCanon true 21 9 1 ivs_g9_1_21 = true :=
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

private def ivs_g4_2_22 : List AQInterval := [⟨8, 291, 5, 2879811, 3703523, 0, 0, 0⟩, ⟨8, 292, 5, 3703524, 3733243, 0, 0, 0⟩, ⟨8, 292, 4, 3733244, 3736700, 0, 0, 0⟩, ⟨8, 228, 2, 3736701, 4486000, 224223419112, 223948298112, 0⟩, ⟨8, 228, 2, 4486001, 4550000, 224223419112, 223948298112, 0⟩]
private def mask_g4_2_22 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_2_22 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_22 : Nat → Nat × Nat × Nat × Nat
  | 8 => (408408, 61793270, 22228647, 11074445074)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g4_2_22 : checkProfileCanon true 22 4 2 ivs_g4_2_22 = true :=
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

private def ivs_g9_1_22 : List AQInterval := [⟨8, 268, 3, 2861071, 4312357, 4777774879, 4195875456, 0⟩, ⟨8, 268, 3, 4312358, 4422951, 0, 0, 0⟩, ⟨8, 269, 3, 4422952, 4425425, 992569201, 408668527, 0⟩, ⟨8, 215, 1, 4425426, 4486000, 225870978847, 225578216907, 0⟩, ⟨8, 215, 1, 4486001, 4550000, 225870978847, 225578216907, 0⟩]
private def mask_g9_1_22 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_1_22 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_42, tailRank_79_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_1_22 : Nat → Nat × Nat × Nat × Nat
  | 8 => (366540, 55031840, 18795220, 9838111540)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g9_1_22 : checkProfileCanon true 22 9 1 ivs_g9_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1_22) (ySt := yStLit)
    (pSt := pSt_g9_1_22) (mask := mask_g9_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_1_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_42.symm)
    (by
      intro i hi
      simp only [mask_g9_1_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_262_79_42.symm)
    (by decide +kernel)

private def ivs_g4_2_23 : List AQInterval := [⟨8, 295, 5, 3010882, 3684892, 0, 0, 0⟩, ⟨8, 292, 4, 3684893, 3699032, 39182652846, 38640054684, 0⟩, ⟨8, 248, 3, 3699033, 4486000, 7449190717, 6866761018, 0⟩, ⟨8, 264, 3, 4486001, 4550000, 32735125632, 32381503440, 0⟩]
private def mask_g4_2_23 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_2_23 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_23 : Nat → Nat × Nat × Nat × Nat
  | 8 => (406560, 61309094, 22125488, 10947590962)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g4_2_23 : checkProfileCanon true 23 4 2 ivs_g4_2_23 = true :=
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

private def ivs_g9_1_23 : List AQInterval := [⟨8, 265, 3, 2992142, 4111437, 0, 0, 0⟩, ⟨8, 264, 3, 4111438, 4142971, 0, 0, 0⟩, ⟨8, 253, 2, 4142972, 4167294, 96769342366, 96489052823, 0⟩, ⟨8, 229, 2, 4167295, 4486000, 27927455544, 27705762804, 0⟩, ⟨8, 229, 2, 4486001, 4550000, 27927455544, 27705762804, 0⟩]
private def mask_g9_1_23 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_1_23 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_42, tailRank_79_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_1_23 : Nat → Nat × Nat × Nat × Nat
  | 8 => (364900, 54602160, 18709120, 9725535380)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g9_1_23 : checkProfileCanon true 23 9 1 ivs_g9_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1_23) (ySt := yStLit)
    (pSt := pSt_g9_1_23) (mask := mask_g9_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_1_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_42.symm)
    (by
      intro i hi
      simp only [mask_g9_1_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_261_79_42.symm)
    (by decide +kernel)

private def ivs_g4_2_24 : List AQInterval := [⟨2, 208, 3, 3141953, 4144455, 38750389126, 38472308185, 0⟩, ⟨2, 208, 3, 4144456, 4153939, 0, 0, 0⟩, ⟨2, 180, 2, 4153940, 4240973, 45451742848, 45345142393, 0⟩, ⟨2, 166, 1, 4240974, 4486000, 239483828266, 239314032067, 0⟩, ⟨2, 166, 1, 4486001, 4550000, 239483828266, 239314032067, 0⟩]
private def mask_g4_2_24 (i : Nat) : Bool := (i == 2)
private def pTbl_g4_2_24 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_67_29, tailRank_67_29)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_24 : Nat → Nat × Nat × Nat × Nat
  | 2 => (179595, 19592625, 7694725, 2508073425)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g4_2_24 : checkProfileCanon true 24 4 2 ivs_g4_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2_24) (ySt := yStLit)
    (pSt := pSt_g4_2_24) (mask := mask_g4_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_2_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_67_29.symm)
    (by
      intro i hi
      simp only [mask_g4_2_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_186_67_29.symm)
    (by decide +kernel)

private def ivs_g9_1_24 : List AQInterval := [⟨13, 273, 3, 3123213, 4486000, 0, 0, 0⟩, ⟨13, 283, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_1_24 (i : Nat) : Bool := (i == 13)
private def pTbl_g9_1_24 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_1_24 : Nat → Nat × Nat × Nat × Nat
  | 13 => (434515, 68803139, 23692613, 12960977827)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g9_1_24 : checkProfileCanon true 24 9 1 ivs_g9_1_24 = true :=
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

private def ivs_g4_2_25 : List AQInterval := [⟨2, 208, 3, 3273024, 4107792, 36933490700, 36598078916, 0⟩, ⟨8, 231, 2, 4107793, 4486000, 199055423160, 198786905064, 0⟩, ⟨8, 231, 2, 4486001, 4550000, 199055423160, 198786905064, 0⟩]
private def mask_g4_2_25 (i : Nat) : Bool := (i == 2) || (i == 8)
private def pTbl_g4_2_25 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_67_29, tailRank_67_29)
  | 8 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_25 : Nat → Nat × Nat × Nat × Nat
  | 2 => (178425, 19375005, 7643060, 2467596105)
  | 8 => (402864, 60346286, 21919170, 10696778554)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g4_2_25 : checkProfileCanon true 25 4 2 ivs_g4_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2_25) (ySt := yStLit)
    (pSt := pSt_g4_2_25) (mask := mask_g4_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_2_25, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_67_29.symm
      · exact rank_eq_84_41.symm)
    (by
      intro i hi
      simp only [mask_g4_2_25, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_185_67_29.symm
      · exact groupStats_259_84_41.symm)
    (by decide +kernel)

private def ivs_g9_1_25 : List AQInterval := [⟨13, 274, 3, 3254284, 4486000, 0, 0, 0⟩, ⟨13, 283, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_1_25 (i : Nat) : Bool := (i == 13)
private def pTbl_g9_1_25 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_1_25 : Nat → Nat × Nat × Nat × Nat
  | 13 => (432666, 68292815, 23589370, 12820128403)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g9_1_25 : checkProfileCanon true 25 9 1 ivs_g9_1_25 = true :=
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

private def ivs_g4_2_26 : List AQInterval := [⟨8, 281, 4, 3404095, 4398786, 40841436505, 40058728100, 0⟩, ⟨8, 281, 4, 4398787, 4412130, 0, 0, 0⟩, ⟨8, 229, 2, 4412131, 4486000, 158927447448, 158676537096, 0⟩, ⟨8, 229, 2, 4486001, 4550000, 158927447448, 158676537096, 0⟩]
private def mask_g4_2_26 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_2_26 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_26 : Nat → Nat × Nat × Nat × Nat
  | 8 => (401016, 59867654, 21816011, 10572812866)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g4_2_26 : checkProfileCanon true 26 4 2 ivs_g4_2_26 = true :=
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

private def ivs_g9_1_26 : List AQInterval := [⟨13, 276, 3, 3385355, 4486000, 0, 0, 0⟩, ⟨13, 283, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_1_26 (i : Nat) : Bool := (i == 13)
private def pTbl_g9_1_26 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_1_26 : Nat → Nat × Nat × Nat × Nat
  | 13 => (430817, 67784340, 23486127, 12680297778)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g9_1_26 : checkProfileCanon true 26 9 1 ivs_g9_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1_26) (ySt := yStLit)
    (pSt := pSt_g9_1_26) (mask := mask_g9_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_1_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_42.symm)
    (by
      intro i hi
      simp only [mask_g9_1_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_274_84_42.symm)
    (by decide +kernel)

private def ivs_g4_2_27 : List AQInterval := [⟨8, 282, 4, 3535166, 4486000, 10985622316, 10208840291, 0⟩, ⟨8, 292, 4, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g4_2_27 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_2_27 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_27 : Nat → Nat × Nat × Nat × Nat
  | 8 => (399168, 59390870, 21712852, 10449802594)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g4_2_27 : checkProfileCanon true 27 4 2 ivs_g4_2_27 = true :=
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

private def ivs_g9_1_27 : List AQInterval := [⟨2, 193, 2, 3516426, 4486000, 12930785276, 12746678586, 0⟩, ⟨2, 193, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_1_27 (i : Nat) : Bool := (i == 2)
private def pTbl_g9_1_27 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_62_30, tailRank_62_30)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_1_27 : Nat → Nat × Nat × Nat × Nat
  | 2 => (156519, 16660237, 6266402, 2091977371)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g9_1_27 : checkProfileCanon true 27 9 1 ivs_g9_1_27 = true :=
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

private def ivs_g4_2_28 : List AQInterval := [⟨8, 283, 4, 3666237, 4486000, 0, 0, 0⟩, ⟨8, 292, 4, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g4_2_28 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_2_28 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_28 : Nat → Nat × Nat × Nat × Nat
  | 8 => (397320, 58915934, 21609693, 10327744042)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g4_2_28 : checkProfileCanon true 28 4 2 ivs_g4_2_28 = true :=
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

private def ivs_g9_1_28 : List AQInterval := [⟨2, 193, 2, 3647497, 4486000, 0, 0, 0⟩, ⟨2, 198, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_1_28 (i : Nat) : Bool := (i == 2)
private def pTbl_g9_1_28 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_62_30, tailRank_62_30)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_1_28 : Nat → Nat × Nat × Nat × Nat
  | 2 => (155496, 16473028, 6224304, 2057718124)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g9_1_28 : checkProfileCanon true 28 9 1 ivs_g9_1_28 = true :=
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

private def ivs_g4_2_29 : List AQInterval := [⟨8, 284, 4, 3797308, 4486000, 0, 0, 0⟩, ⟨8, 292, 4, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g4_2_29 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_2_29 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_29 : Nat → Nat × Nat × Nat × Nat
  | 8 => (395472, 58442846, 21506534, 10206633514)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g4_2_29 : checkProfileCanon true 29 4 2 ivs_g4_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2_29) (ySt := yStLit)
    (pSt := pSt_g4_2_29) (mask := mask_g4_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_2_29, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_41.symm)
    (by
      intro i hi
      simp only [mask_g4_2_29, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_255_84_41.symm)
    (by decide +kernel)

private def ivs_g9_1_29 : List AQInterval := [⟨2, 194, 2, 3778568, 4486000, 0, 0, 0⟩, ⟨2, 198, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_1_29 (i : Nat) : Bool := (i == 2)
private def pTbl_g9_1_29 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_62_30, tailRank_62_30)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_1_29 : Nat → Nat × Nat × Nat × Nat
  | 2 => (154473, 16286842, 6182206, 2023832272)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g9_1_29 : checkProfileCanon true 29 9 1 ivs_g9_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1_29) (ySt := yStLit)
    (pSt := pSt_g9_1_29) (mask := mask_g9_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_1_29, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_62_30.symm)
    (by
      intro i hi
      simp only [mask_g9_1_29, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_181_62_30.symm)
    (by decide +kernel)

private def ivs_g4_2_3 : List AQInterval := [⟨8, 241, 10, 389462, 520326, 13868514381, 12481970046, 0⟩, ⟨8, 240, 10, 520327, 868691, 1333508965, 0, 0⟩, ⟨8, 241, 9, 868692, 880693, 1333508965, 0, 0⟩, ⟨8, 247, 8, 880694, 1483956, 16126634761, 14574230866, 0⟩, ⟨8, 247, 8, 1483957, 1486033, 0, 0, 0⟩, ⟨8, 174, 0, 1486034, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g4_2_3 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_2_3 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_3 : Nat → Nat × Nat × Nat × Nat
  | 8 => (443520, 71343734, 24188668, 13673224642)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g4_2_3 : checkProfileCanon true 3 4 2 ivs_g4_2_3 = true :=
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

private def ivs_g4_2_30 : List AQInterval := [⟨8, 286, 4, 3928379, 4486000, 0, 0, 0⟩, ⟨8, 294, 4, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g4_2_30 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_2_30 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_30 : Nat → Nat × Nat × Nat × Nat
  | 8 => (393624, 57971606, 21403375, 10086467314)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g4_2_30 : checkProfileCanon true 30 4 2 ivs_g4_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2_30) (ySt := yStLit)
    (pSt := pSt_g4_2_30) (mask := mask_g4_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_2_30, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_41.symm)
    (by
      intro i hi
      simp only [mask_g4_2_30, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_254_84_41.symm)
    (by decide +kernel)

private def ivs_g9_1_30 : List AQInterval := [⟨2, 196, 2, 3909639, 4486000, 0, 0, 0⟩, ⟨2, 196, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_1_30 (i : Nat) : Bool := (i == 2)
private def pTbl_g9_1_30 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_62_30, tailRank_62_30)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_1_30 : Nat → Nat × Nat × Nat × Nat
  | 2 => (153450, 16101679, 6140108, 1990317769)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g9_1_30 : checkProfileCanon true 30 9 1 ivs_g9_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1_30) (ySt := yStLit)
    (pSt := pSt_g9_1_30) (mask := mask_g9_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_1_30, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_62_30.symm)
    (by
      intro i hi
      simp only [mask_g9_1_30, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_180_62_30.symm)
    (by decide +kernel)

private def ivs_g4_2_31 : List AQInterval := [⟨8, 287, 4, 4059450, 4486000, 0, 0, 0⟩, ⟨8, 294, 4, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g4_2_31 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_2_31 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_31 : Nat → Nat × Nat × Nat × Nat
  | 8 => (391776, 57502214, 21300216, 9967241746)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g4_2_31 : checkProfileCanon true 31 4 2 ivs_g4_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2_31) (ySt := yStLit)
    (pSt := pSt_g4_2_31) (mask := mask_g4_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_2_31, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_41.symm)
    (by
      intro i hi
      simp only [mask_g4_2_31, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_253_84_41.symm)
    (by decide +kernel)

private def ivs_g9_1_31 : List AQInterval := [⟨12, 283, 3, 4040710, 4486000, 0, 0, 0⟩, ⟨12, 295, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_1_31 (i : Nat) : Bool := (i == 12)
private def pTbl_g9_1_31 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_91_46, tailRank_91_46)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_1_31 : Nat → Nat × Nat × Nat × Nat
  | 12 => (496179, 78875165, 29239969, 14805251685)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g9_1_31 : checkProfileCanon true 31 9 1 ivs_g9_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1_31) (ySt := yStLit)
    (pSt := pSt_g9_1_31) (mask := mask_g9_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_1_31, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_91_46.symm)
    (by
      intro i hi
      simp only [mask_g9_1_31, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_274_91_46.symm)
    (by decide +kernel)

private def ivs_g4_2_32 : List AQInterval := [⟨8, 291, 4, 4190521, 4486000, 0, 0, 0⟩, ⟨8, 300, 4, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g4_2_32 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_2_32 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_32 : Nat → Nat × Nat × Nat × Nat
  | 8 => (389928, 57034670, 21197057, 9848953114)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g4_2_32 : checkProfileCanon true 32 4 2 ivs_g4_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2_32) (ySt := yStLit)
    (pSt := pSt_g4_2_32) (mask := mask_g4_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_2_32, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_41.symm)
    (by
      intro i hi
      simp only [mask_g4_2_32, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_252_84_41.symm)
    (by decide +kernel)

private def ivs_g9_1_32 : List AQInterval := [⟨12, 288, 3, 4171781, 4486000, 0, 0, 0⟩, ⟨12, 297, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_1_32 (i : Nat) : Bool := (i == 12)
private def pTbl_g9_1_32 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_91_46, tailRank_91_46)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_1_32 : Nat → Nat × Nat × Nat × Nat
  | 12 => (494017, 78282777, 29109168, 14642937373)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g9_1_32 : checkProfileCanon true 32 9 1 ivs_g9_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1_32) (ySt := yStLit)
    (pSt := pSt_g9_1_32) (mask := mask_g9_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_1_32, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_91_46.symm)
    (by
      intro i hi
      simp only [mask_g9_1_32, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_273_91_46.symm)
    (by decide +kernel)

private def ivs_g4_2_4 : List AQInterval := [⟨13, 261, 10, 520533, 536995, 114215752531, 112518171003, 0⟩, ⟨13, 260, 10, 536996, 1027431, 6406302591, 4138407139, 0⟩, ⟨13, 261, 10, 1027432, 1036606, 0, 0, 0⟩, ⟨13, 266, 8, 1036607, 1624325, 44889217950, 43070954994, 0⟩, ⟨13, 266, 8, 1624326, 1626416, 0, 0, 0⟩, ⟨13, 186, 0, 1626417, 4486000, 0, 0, 0⟩, ⟨13, 186, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g4_2_4 (i : Nat) : Bool := (i == 13)
private def pTbl_g4_2_4 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_89_41, tailRank_89_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_4 : Nat → Nat × Nat × Nat × Nat
  | 13 => (519645, 88112584, 29946868, 17791370212)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g4_2_4 : checkProfileCanon true 4 4 2 ivs_g4_2_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2_4) (ySt := yStLit)
    (pSt := pSt_g4_2_4) (mask := mask_g4_2_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_2_4, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_89_41.symm)
    (by
      intro i hi
      simp only [mask_g4_2_4, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_296_89_41.symm)
    (by decide +kernel)

private def ivs_g4_2_5 : List AQInterval := [⟨8, 248, 9, 651604, 1127065, 15809211110, 14063219878, 0⟩, ⟨8, 248, 9, 1127066, 1156706, 0, 0, 0⟩, ⟨8, 252, 7, 1156707, 1829831, 48387858513, 47022701110, 0⟩, ⟨8, 252, 7, 1829832, 1834805, 0, 0, 0⟩, ⟨8, 174, 0, 1834806, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g4_2_5 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_2_5 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_5 : Nat → Nat × Nat × Nat × Nat
  | 8 => (439824, 70307006, 23982350, 13382421514)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g4_2_5 : checkProfileCanon true 5 4 2 ivs_g4_2_5 = true :=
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

private def ivs_g4_2_6 : List AQInterval := [⟨13, 267, 9, 782675, 895686, 75716359431, 74263538328, 0⟩, ⟨13, 266, 9, 895687, 1266647, 41803992208, 39759309498, 0⟩, ⟨13, 267, 7, 1266648, 1886623, 130281727228, 128681715028, 0⟩, ⟨13, 267, 7, 1886624, 1889811, 0, 0, 0⟩, ⟨13, 187, 0, 1889812, 4486000, 0, 0, 0⟩, ⟨13, 187, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g4_2_6 (i : Nat) : Bool := (i == 13)
private def pTbl_g4_2_6 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_89_41, tailRank_89_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_6 : Nat → Nat × Nat × Nat × Nat
  | 13 => (515529, 86896306, 29704010, 17431959034)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g4_2_6 : checkProfileCanon true 6 4 2 ivs_g4_2_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2_6) (ySt := yStLit)
    (pSt := pSt_g4_2_6) (mask := mask_g4_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_2_6, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_89_41.symm)
    (by
      intro i hi
      simp only [mask_g4_2_6, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_294_89_41.symm)
    (by decide +kernel)

private def ivs_g4_2_7 : List AQInterval := [⟨13, 270, 9, 913746, 1056100, 0, 0, 0⟩, ⟨13, 262, 8, 1056101, 1089221, 134264913195, 133026125511, 0⟩, ⟨13, 267, 8, 1089222, 1558518, 51476780096, 49657863324, 0⟩, ⟨13, 267, 8, 1558519, 1561817, 0, 0, 0⟩, ⟨13, 255, 5, 1561818, 2339481, 355132405434, 353963528729, 0⟩, ⟨13, 255, 5, 2339482, 2343257, 0, 0, 0⟩, ⟨13, 186, 0, 2343258, 4486000, 0, 0, 0⟩, ⟨13, 186, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g4_2_7 (i : Nat) : Bool := (i == 13)
private def pTbl_g4_2_7 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_89_41, tailRank_89_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_7 : Nat → Nat × Nat × Nat × Nat
  | 13 => (513471, 86291254, 29582581, 17254073746)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g4_2_7 : checkProfileCanon true 7 4 2 ivs_g4_2_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2_7) (ySt := yStLit)
    (pSt := pSt_g4_2_7) (mask := mask_g4_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_2_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_89_41.symm)
    (by
      intro i hi
      simp only [mask_g4_2_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_293_89_41.symm)
    (by decide +kernel)

private def ivs_g4_2_8 : List AQInterval := [⟨14, 272, 8, 1044817, 1553690, 32792012947, 31155328427, 0⟩, ⟨8, 257, 6, 1553691, 2326199, 49527996346, 48356262970, 0⟩, ⟨8, 257, 6, 2326200, 2329175, 0, 0, 0⟩, ⟨8, 174, 0, 2329176, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g4_2_8 (i : Nat) : Bool := (i == 8) || (i == 14)
private def pTbl_g4_2_8 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_41, tailRank_84_41)
  | 14 => (baseRank_84_38, tailRank_84_38)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_8 : Nat → Nat × Nat × Nat × Nat
  | 8 => (434280, 68765774, 23672873, 12953955322)
  | 14 => (458250, 76013899, 24913798, 15066769367)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g4_2_8 : checkProfileCanon true 8 4 2 ivs_g4_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2_8) (ySt := yStLit)
    (pSt := pSt_g4_2_8) (mask := mask_g4_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_2_8, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_84_41.symm
      · exact rank_eq_84_38.symm)
    (by
      intro i hi
      simp only [mask_g4_2_8, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_276_84_41.symm
      · exact groupStats_291_84_38.symm)
    (by decide +kernel)

private def ivs_g9_1_8 : List AQInterval := [⟨8, 245, 4, 1026077, 2245674, 0, 0, 0⟩, ⟨8, 244, 4, 2245675, 2246367, 0, 0, 0⟩, ⟨8, 245, 3, 2246368, 2259093, 0, 0, 0⟩, ⟨8, 222, 2, 2259094, 4486000, 145663810096, 145247595140, 0⟩, ⟨8, 222, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_1_8 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_1_8 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_42, tailRank_79_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_1_8 : Nat → Nat × Nat × Nat × Nat
  | 8 => (389500, 61219560, 20000620, 11506075180)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g9_1_8 : checkProfileCanon true 8 9 1 ivs_g9_1_8 = true :=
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

private def ivs_g4_2_9 : List AQInterval := [⟨13, 277, 8, 1175888, 1628254, 60521512928, 58701698467, 0⟩, ⟨13, 277, 8, 1628255, 1661890, 0, 0, 0⟩, ⟨13, 272, 6, 1661891, 2351612, 197809078625, 196429090298, 0⟩, ⟨13, 272, 6, 2351613, 2357337, 0, 0, 0⟩, ⟨13, 189, 0, 2357338, 4486000, 0, 0, 0⟩, ⟨13, 189, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g4_2_9 (i : Nat) : Bool := (i == 13)
private def pTbl_g4_2_9 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_89_41, tailRank_89_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_9 : Nat → Nat × Nat × Nat × Nat
  | 13 => (509355, 85087324, 29339723, 16901923192)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g4_2_9 : checkProfileCanon true 9 4 2 ivs_g4_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2_9) (ySt := yStLit)
    (pSt := pSt_g4_2_9) (mask := mask_g4_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_2_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_89_41.symm)
    (by
      intro i hi
      simp only [mask_g4_2_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_291_89_41.symm)
    (by decide +kernel)

private def ivs_g9_1_9 : List AQInterval := [⟨8, 239, 4, 1157148, 1930058, 0, 0, 0⟩, ⟨8, 239, 3, 1930059, 1951652, 82063004556, 81651523584, 0⟩, ⟨8, 241, 3, 1951653, 3649406, 48249733782, 47659205175, 0⟩, ⟨8, 241, 3, 3649407, 3658645, 0, 0, 0⟩, ⟨8, 174, 0, 3658646, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_1_9 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_1_9 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_42, tailRank_79_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_1_9 : Nat → Nat × Nat × Nat × Nat
  | 8 => (387860, 60766920, 19914520, 11381146540)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g9_1_9 : checkProfileCanon true 9 9 1 ivs_g9_1_9 = true :=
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

private def ivs_g4_2_33 : List AQInterval := [⟨8, 264, 3, 4321592, 4550000, 55439107416, 55073746728, 0⟩]
private def mask_g4_2_33 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_2_33 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_2_33 : Nat → Nat × Nat × Nat × Nat
  | 8 => (388080, 56568974, 21093898, 9731597722)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g4_2_33 : checkProfileCanon true 33 4 2 ivs_g4_2_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2_33) (ySt := yStLit)
    (pSt := pSt_g4_2_33) (mask := mask_g4_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_2_33, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_41.symm)
    (by
      intro i hi
      simp only [mask_g4_2_33, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_251_84_41.symm)
    (by decide +kernel)

private def ivs_g9_1_33 : List AQInterval := [⟨12, 299, 3, 4302852, 4550000, 0, 0, 0⟩]
private def mask_g9_1_33 (i : Nat) : Bool := (i == 12)
private def pTbl_g9_1_33 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_91_46, tailRank_91_46)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_1_33 : Nat → Nat × Nat × Nat × Nat
  | 12 => (491855, 77692551, 28978367, 14481805675)
  | _ => (0, 0, 0, 0)
theorem standard_H4_g9_1_33 : checkProfileCanon true 33 9 1 ivs_g9_1_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1_33) (ySt := yStLit)
    (pSt := pSt_g9_1_33) (mask := mask_g9_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_1_33, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_91_46.symm)
    (by
      intro i hi
      simp only [mask_g9_1_33, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_272_91_46.symm)
    (by decide +kernel)

theorem groupHi_9_1_ok (d : Nat) (hd1 : 8 ≤ d) (hd2 : d ≤ 33) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 9 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => exact ⟨ivs_g9_1_8, standard_H4_g9_1_8⟩
  | 9 => exact ⟨ivs_g9_1_9, standard_H4_g9_1_9⟩
  | 10 => exact ⟨ivs_g9_1_10, standard_H4_g9_1_10⟩
  | 11 => exact ⟨ivs_g9_1_11, standard_H4_g9_1_11⟩
  | 12 => exact ⟨ivs_g9_1_12, standard_H4_g9_1_12⟩
  | 13 => exact ⟨ivs_g9_1_13, standard_H4_g9_1_13⟩
  | 14 => exact ⟨ivs_g9_1_14, standard_H4_g9_1_14⟩
  | 15 => exact ⟨ivs_g9_1_15, standard_H4_g9_1_15⟩
  | 16 => exact ⟨ivs_g9_1_16, standard_H4_g9_1_16⟩
  | 17 => exact ⟨ivs_g9_1_17, standard_H4_g9_1_17⟩
  | 18 => exact ⟨ivs_g9_1_18, standard_H4_g9_1_18⟩
  | 19 => exact ⟨ivs_g9_1_19, standard_H4_g9_1_19⟩
  | 20 => exact ⟨ivs_g9_1_20, standard_H4_g9_1_20⟩
  | 21 => exact ⟨ivs_g9_1_21, standard_H4_g9_1_21⟩
  | 22 => exact ⟨ivs_g9_1_22, standard_H4_g9_1_22⟩
  | 23 => exact ⟨ivs_g9_1_23, standard_H4_g9_1_23⟩
  | 24 => exact ⟨ivs_g9_1_24, standard_H4_g9_1_24⟩
  | 25 => exact ⟨ivs_g9_1_25, standard_H4_g9_1_25⟩
  | 26 => exact ⟨ivs_g9_1_26, standard_H4_g9_1_26⟩
  | 27 => exact ⟨ivs_g9_1_27, standard_H4_g9_1_27⟩
  | 28 => exact ⟨ivs_g9_1_28, standard_H4_g9_1_28⟩
  | 29 => exact ⟨ivs_g9_1_29, standard_H4_g9_1_29⟩
  | 30 => exact ⟨ivs_g9_1_30, standard_H4_g9_1_30⟩
  | 31 => exact ⟨ivs_g9_1_31, standard_H4_g9_1_31⟩
  | 32 => exact ⟨ivs_g9_1_32, standard_H4_g9_1_32⟩
  | 33 => exact ⟨ivs_g9_1_33, standard_H4_g9_1_33⟩
  | _ + 34 => omega

theorem groupHi_4_2_ok (d : Nat) (hd1 : 2 ≤ d) (hd2 : d ≤ 33) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 4 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => exact ⟨ivs_g4_2_2, standard_H4_g4_2_2⟩
  | 3 => exact ⟨ivs_g4_2_3, standard_H4_g4_2_3⟩
  | 4 => exact ⟨ivs_g4_2_4, standard_H4_g4_2_4⟩
  | 5 => exact ⟨ivs_g4_2_5, standard_H4_g4_2_5⟩
  | 6 => exact ⟨ivs_g4_2_6, standard_H4_g4_2_6⟩
  | 7 => exact ⟨ivs_g4_2_7, standard_H4_g4_2_7⟩
  | 8 => exact ⟨ivs_g4_2_8, standard_H4_g4_2_8⟩
  | 9 => exact ⟨ivs_g4_2_9, standard_H4_g4_2_9⟩
  | 10 => exact ⟨ivs_g4_2_10, standard_H4_g4_2_10⟩
  | 11 => exact ⟨ivs_g4_2_11, standard_H4_g4_2_11⟩
  | 12 => exact ⟨ivs_g4_2_12, standard_H4_g4_2_12⟩
  | 13 => exact ⟨ivs_g4_2_13, standard_H4_g4_2_13⟩
  | 14 => exact ⟨ivs_g4_2_14, standard_H4_g4_2_14⟩
  | 15 => exact ⟨ivs_g4_2_15, standard_H4_g4_2_15⟩
  | 16 => exact ⟨ivs_g4_2_16, standard_H4_g4_2_16⟩
  | 17 => exact ⟨ivs_g4_2_17, standard_H4_g4_2_17⟩
  | 18 => exact ⟨ivs_g4_2_18, standard_H4_g4_2_18⟩
  | 19 => exact ⟨ivs_g4_2_19, standard_H4_g4_2_19⟩
  | 20 => exact ⟨ivs_g4_2_20, standard_H4_g4_2_20⟩
  | 21 => exact ⟨ivs_g4_2_21, standard_H4_g4_2_21⟩
  | 22 => exact ⟨ivs_g4_2_22, standard_H4_g4_2_22⟩
  | 23 => exact ⟨ivs_g4_2_23, standard_H4_g4_2_23⟩
  | 24 => exact ⟨ivs_g4_2_24, standard_H4_g4_2_24⟩
  | 25 => exact ⟨ivs_g4_2_25, standard_H4_g4_2_25⟩
  | 26 => exact ⟨ivs_g4_2_26, standard_H4_g4_2_26⟩
  | 27 => exact ⟨ivs_g4_2_27, standard_H4_g4_2_27⟩
  | 28 => exact ⟨ivs_g4_2_28, standard_H4_g4_2_28⟩
  | 29 => exact ⟨ivs_g4_2_29, standard_H4_g4_2_29⟩
  | 30 => exact ⟨ivs_g4_2_30, standard_H4_g4_2_30⟩
  | 31 => exact ⟨ivs_g4_2_31, standard_H4_g4_2_31⟩
  | 32 => exact ⟨ivs_g4_2_32, standard_H4_g4_2_32⟩
  | 33 => exact ⟨ivs_g4_2_33, standard_H4_g4_2_33⟩
  | _ + 34 => omega

end Koala7000.Anchor25QCert
