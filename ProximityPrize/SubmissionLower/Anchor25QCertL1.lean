import ProximityPrize.SubmissionLower.Anchor25QCertBanks
import ProximityPrize.SubmissionLower.AnchorRankGroup14
import ProximityPrize.SubmissionLower.AnchorRankGroup20
import ProximityPrize.SubmissionLower.AnchorRankGroup3
import ProximityPrize.SubmissionLower.AnchorRankGroup7
import ProximityPrize.SubmissionLower.AnchorRankGroup9
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank5
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank6
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank7

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

private def ivs_g3_1_10 : List AQInterval := [⟨8, 279, 9, 1310707, 1552948, 7131317178, 5387048508, 0⟩, ⟨8, 280, 9, 1552949, 1571623, 0, 0, 0⟩, ⟨8, 279, 8, 1571624, 1817317, 22576026191, 21022342091, 0⟩, ⟨8, 279, 8, 1817318, 1832917, 0, 0, 0⟩, ⟨8, 280, 7, 1832918, 2169332, 26833483667, 25472604807, 0⟩, ⟨8, 280, 7, 2169333, 2183061, 0, 0, 0⟩, ⟨8, 225, 2, 2183062, 3930000, 366614269451, 366154195829, 0⟩]
private def mask_g3_1_10 (i : Nat) : Bool := (i == 8)
private def pTbl_g3_1_10 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_85_42, tailRank_85_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_10 : Nat → Nat × Nat × Nat × Nat
  | 8 => (439890, 69314366, 24257332, 12972672064)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g3_1_10 : checkProfileCanon false 10 3 1 ivs_g3_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_10) (ySt := yStLit)
    (pSt := pSt_g3_1_10) (mask := mask_g3_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_42.symm)
    (by
      intro i hi
      simp only [mask_g3_1_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_274_85_42.symm)
    (by decide +kernel)

private def ivs_g4_1_10 : List AQInterval := [⟨8, 264, 7, 1308106, 1632156, 46456874294, 45092100191, 0⟩, ⟨8, 264, 7, 1632157, 1646518, 0, 0, 0⟩, ⟨8, 262, 6, 1646519, 1948912, 61984522285, 60810316288, 0⟩, ⟨8, 262, 6, 1948913, 1965306, 28532111647, 27776771507, 0⟩, ⟨8, 276, 6, 1965307, 2405377, 14012197822, 12847514331, 0⟩, ⟨8, 276, 6, 2405378, 2417262, 0, 0, 0⟩, ⟨8, 276, 5, 2417263, 2421019, 12299258589, 11099898115, 0⟩, ⟨8, 197, 0, 2421020, 3930000, 511011478562, 510994658696, 0⟩]
private def mask_g4_1_10 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_1_10 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_10 : Nat → Nat × Nat × Nat × Nat
  | 8 => (430817, 67784340, 23486127, 12680297778)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g4_1_10 : checkProfileCanon false 10 4 1 ivs_g4_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_10) (ySt := yStLit)
    (pSt := pSt_g4_1_10) (mask := mask_g4_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_42.symm)
    (by
      intro i hi
      simp only [mask_g4_1_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_274_84_42.symm)
    (by decide +kernel)

private def ivs_g3_1_11 : List AQInterval := [⟨13, 295, 9, 1441778, 1667170, 11707637928, 9665942280, 0⟩, ⟨13, 296, 9, 1667171, 1686666, 0, 0, 0⟩, ⟨13, 296, 8, 1686667, 1691934, 97748877789, 96499658136, 0⟩, ⟨13, 296, 8, 1691935, 1934811, 85334952881, 83512675686, 0⟩, ⟨13, 296, 8, 1934812, 1946364, 0, 0, 0⟩, ⟨13, 295, 7, 1946365, 2252087, 73754128004, 72159726168, 0⟩, ⟨13, 295, 7, 2252088, 2265247, 0, 0, 0⟩, ⟨13, 295, 6, 2265248, 2265297, 247881658308, 246927404097, 0⟩, ⟨13, 265, 4, 2265298, 2743200, 559200497684, 558238093184, 0⟩, ⟨13, 266, 4, 2743201, 2830822, 0, 0, 0⟩, ⟨13, 191, 0, 2830823, 3930000, 0, 0, 0⟩]
private def mask_g3_1_11 (i : Nat) : Bool := (i == 13)
private def pTbl_g3_1_11 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_90_42, tailRank_90_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_11 : Nat → Nat × Nat × Nat × Nat
  | 13 => (516215, 85834966, 30079532, 16945635994)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g3_1_11 : checkProfileCanon false 11 3 1 ivs_g3_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_11) (ySt := yStLit)
    (pSt := pSt_g3_1_11) (mask := mask_g3_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_90_42.symm)
    (by
      intro i hi
      simp only [mask_g3_1_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_289_90_42.symm)
    (by decide +kernel)

private def ivs_g4_1_11 : List AQInterval := [⟨8, 271, 7, 1439177, 1813399, 16033408264, 14674673219, 0⟩, ⟨8, 272, 7, 1813400, 1838187, 0, 0, 0⟩, ⟨8, 270, 6, 1838188, 2208192, 24876238883, 23709398881, 0⟩, ⟨8, 271, 6, 2208193, 2231853, 0, 0, 0⟩, ⟨8, 270, 5, 2231854, 2742285, 50058128973, 49079940710, 0⟩, ⟨8, 270, 5, 2742286, 2762001, 0, 0, 0⟩, ⟨8, 189, 0, 2762002, 3930000, 0, 0, 0⟩]
private def mask_g4_1_11 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_1_11 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_11 : Nat → Nat × Nat × Nat × Nat
  | 8 => (428968, 67277714, 23382884, 12541482254)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g4_1_11 : checkProfileCanon false 11 4 1 ivs_g4_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_11) (ySt := yStLit)
    (pSt := pSt_g4_1_11) (mask := mask_g4_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_42.symm)
    (by
      intro i hi
      simp only [mask_g4_1_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_273_84_42.symm)
    (by decide +kernel)

private def ivs_g3_1_12 : List AQInterval := [⟨8, 281, 8, 1572849, 1777015, 40379657890, 38822439769, 0⟩, ⟨8, 281, 8, 1777016, 1803788, 0, 0, 0⟩, ⟨8, 277, 7, 1803789, 2056547, 30723238136, 29361587160, 0⟩, ⟨8, 277, 7, 2056548, 2069555, 0, 0, 0⟩, ⟨8, 278, 7, 2069556, 2069719, 28987600292, 27618959111, 0⟩, ⟨8, 275, 6, 2069720, 2402193, 50313520755, 49141631452, 0⟩, ⟨8, 275, 6, 2402194, 2415281, 13242172328, 12513957610, 0⟩, ⟨8, 275, 5, 2415282, 2418741, 132446340941, 131761403590, 0⟩, ⟨8, 259, 4, 2418742, 3058944, 185093411102, 184282068681, 0⟩, ⟨8, 259, 4, 3058945, 3091789, 0, 0, 0⟩, ⟨8, 177, 0, 3091790, 3930000, 0, 0, 0⟩]
private def mask_g3_1_12 (i : Nat) : Bool := (i == 8)
private def pTbl_g3_1_12 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_85_42, tailRank_85_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_12 : Nat → Nat × Nat × Nat × Nat
  | 8 => (436106, 68279442, 24043536, 12689619404)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g3_1_12 : checkProfileCanon false 12 3 1 ivs_g3_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_12) (ySt := yStLit)
    (pSt := pSt_g3_1_12) (mask := mask_g3_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_42.symm)
    (by
      intro i hi
      simp only [mask_g3_1_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_272_85_42.symm)
    (by decide +kernel)

private def ivs_g4_1_12 : List AQInterval := [⟨8, 277, 7, 1570248, 1916371, 0, 0, 0⟩, ⟨8, 278, 7, 1916372, 1927476, 0, 0, 0⟩, ⟨8, 274, 6, 1927477, 1928070, 48457967409, 47641409472, 0⟩, ⟨8, 274, 6, 1928071, 2304844, 23617638968, 22451048797, 0⟩, ⟨8, 274, 6, 2304845, 2329667, 0, 0, 0⟩, ⟨8, 274, 5, 2329668, 2330047, 63132350930, 62465138041, 0⟩, ⟨8, 273, 5, 2330048, 2851859, 34309012709, 33333950646, 0⟩, ⟨8, 273, 5, 2851860, 2872732, 0, 0, 0⟩, ⟨8, 193, 0, 2872733, 3930000, 0, 0, 0⟩]
private def mask_g4_1_12 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_1_12 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_12 : Nat → Nat × Nat × Nat × Nat
  | 8 => (427119, 66772937, 23279641, 12403678133)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g4_1_12 : checkProfileCanon false 12 4 1 ivs_g4_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_12) (ySt := yStLit)
    (pSt := pSt_g4_1_12) (mask := mask_g4_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_42.symm)
    (by
      intro i hi
      simp only [mask_g4_1_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_272_84_42.symm)
    (by decide +kernel)

private def ivs_g3_1_13 : List AQInterval := [⟨8, 289, 8, 1703920, 1945631, 8559546690, 7008644861, 0⟩, ⟨8, 289, 8, 1945632, 1961924, 0, 0, 0⟩, ⟨8, 290, 8, 1961925, 1965649, 0, 0, 0⟩, ⟨8, 285, 7, 1965650, 2265293, 3840693280, 2484378489, 0⟩, ⟨8, 285, 7, 2265294, 2266469, 0, 0, 0⟩, ⟨8, 286, 7, 2266470, 2277794, 2180775141, 809330237, 0⟩, ⟨8, 284, 6, 2277795, 2684861, 22905248403, 21738799642, 0⟩, ⟨8, 284, 6, 2684862, 2699220, 0, 0, 0⟩, ⟨8, 284, 5, 2699221, 2700947, 84546350930, 83874887362, 0⟩, ⟨8, 215, 1, 2700948, 3930000, 443179684262, 442966365046, 0⟩]
private def mask_g3_1_13 (i : Nat) : Bool := (i == 8)
private def pTbl_g3_1_13 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_85_42, tailRank_85_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_13 : Nat → Nat × Nat × Nat × Nat
  | 8 => (434214, 67764818, 23936638, 12549641676)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g3_1_13 : checkProfileCanon false 13 3 1 ivs_g3_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_13) (ySt := yStLit)
    (pSt := pSt_g3_1_13) (mask := mask_g3_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_42.symm)
    (by
      intro i hi
      simp only [mask_g3_1_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_271_85_42.symm)
    (by decide +kernel)

private def ivs_g4_1_13 : List AQInterval := [⟨8, 277, 7, 1701319, 1770532, 0, 0, 0⟩, ⟨8, 266, 6, 1770533, 1783865, 70177991212, 69366571646, 0⟩, ⟨8, 266, 6, 1783866, 2038277, 34044357274, 32875697400, 0⟩, ⟨8, 267, 6, 2038278, 2081392, 1006123773, 261061566, 0⟩, ⟨8, 280, 6, 2081393, 2465365, 9291670673, 8127924207, 0⟩, ⟨8, 280, 6, 2465366, 2477292, 0, 0, 0⟩, ⟨8, 281, 6, 2477293, 2486026, 4163581388, 2878854777, 0⟩, ⟨8, 279, 5, 2486027, 3038009, 36307389466, 35331930725, 0⟩, ⟨8, 279, 5, 3038010, 3057670, 0, 0, 0⟩, ⟨8, 192, 0, 3057671, 3930000, 0, 0, 0⟩]
private def mask_g4_1_13 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_1_13 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_13 : Nat → Nat × Nat × Nat × Nat
  | 8 => (425270, 66270009, 23176398, 12266881717)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g4_1_13 : checkProfileCanon false 13 4 1 ivs_g4_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_13) (ySt := yStLit)
    (pSt := pSt_g4_1_13) (mask := mask_g4_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_42.symm)
    (by
      intro i hi
      simp only [mask_g4_1_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_271_84_42.symm)
    (by decide +kernel)

private def ivs_g3_1_14 : List AQInterval := [⟨13, 296, 8, 1834991, 1892349, 0, 0, 0⟩, ⟨13, 297, 8, 1892350, 1921242, 0, 0, 0⟩, ⟨13, 298, 8, 1921243, 1947787, 0, 0, 0⟩, ⟨13, 299, 8, 1947788, 1973838, 164966547, 0, 0⟩, ⟨13, 294, 7, 1973839, 2017214, 94905369137, 93851496907, 0⟩, ⟨8, 288, 7, 2017215, 2313112, 11158005438, 9800238161, 0⟩, ⟨8, 288, 7, 2313113, 2320556, 0, 0, 0⟩, ⟨8, 289, 7, 2320557, 2325982, 8739781774, 7333784509, 0⟩, ⟨8, 286, 6, 2325983, 2726249, 25910037555, 24742992343, 0⟩, ⟨8, 286, 6, 2726250, 2742164, 0, 0, 0⟩, ⟨8, 258, 4, 2742165, 2842499, 151140765361, 150620611991, 0⟩, ⟨8, 249, 3, 2842500, 3585442, 238908172170, 238279797864, 0⟩, ⟨8, 174, 0, 3585443, 3930000, 0, 0, 0⟩]
private def mask_g3_1_14 (i : Nat) : Bool := (i == 8) || (i == 13)
private def pTbl_g3_1_14 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_85_42, tailRank_85_42)
  | 13 => (baseRank_90_42, tailRank_90_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_14 : Nat → Nat × Nat × Nat × Nat
  | 8 => (432322, 67252086, 23829740, 12410691304)
  | 13 => (509894, 84014518, 29702078, 16421342756)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g3_1_14 : checkProfileCanon false 14 3 1 ivs_g3_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_14) (ySt := yStLit)
    (pSt := pSt_g3_1_14) (mask := mask_g3_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_14, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_85_42.symm
      · exact rank_eq_90_42.symm)
    (by
      intro i hi
      simp only [mask_g3_1_14, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_270_85_42.symm
      · exact groupStats_286_90_42.symm)
    (by decide +kernel)

private def ivs_g4_1_14 : List AQInterval := [⟨8, 271, 6, 1832390, 2149868, 42570115346, 41399763109, 0⟩, ⟨8, 271, 6, 2149869, 2165542, 0, 0, 0⟩, ⟨8, 283, 6, 2165543, 2535463, 0, 0, 0⟩, ⟨8, 284, 6, 2535464, 2548149, 0, 0, 0⟩, ⟨8, 280, 5, 2548150, 3093896, 8386516037, 7416599590, 0⟩, ⟨8, 280, 5, 3093897, 3100300, 0, 0, 0⟩, ⟨8, 280, 4, 3100301, 3112630, 97382652846, 96828501984, 0⟩, ⟨8, 196, 0, 3112631, 3930000, 506626000000, 506525434739, 0⟩]
private def mask_g4_1_14 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_1_14 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_14 : Nat → Nat × Nat × Nat × Nat
  | 8 => (423421, 65768930, 23073155, 12131089308)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g4_1_14 : checkProfileCanon false 14 4 1 ivs_g4_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_14) (ySt := yStLit)
    (pSt := pSt_g4_1_14) (mask := mask_g4_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_42.symm)
    (by
      intro i hi
      simp only [mask_g4_1_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_270_84_42.symm)
    (by decide +kernel)

private def ivs_g3_1_15 : List AQInterval := [⟨8, 285, 7, 1966062, 2221875, 8552070165, 7194820165, 0⟩, ⟨8, 285, 7, 2221876, 2225231, 0, 0, 0⟩, ⟨8, 286, 7, 2225232, 2234096, 6766940783, 5394558613, 0⟩, ⟨8, 282, 6, 2234097, 2544765, 66959373810, 65784180305, 0⟩, ⟨8, 282, 6, 2544766, 2562439, 0, 0, 0⟩, ⟨8, 277, 5, 2562440, 2988710, 72195425626, 71212843110, 0⟩, ⟨8, 277, 5, 2988711, 3012469, 31502471880, 30889554696, 0⟩, ⟨8, 232, 2, 3012470, 3930000, 336045370545, 335728771779, 0⟩]
private def mask_g3_1_15 (i : Nat) : Bool := (i == 8)
private def pTbl_g3_1_15 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_85_42, tailRank_85_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_15 : Nat → Nat × Nat × Nat × Nat
  | 8 => (430430, 66741246, 23722842, 12272764504)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g3_1_15 : checkProfileCanon false 15 3 1 ivs_g3_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_15) (ySt := yStLit)
    (pSt := pSt_g3_1_15) (mask := mask_g3_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_42.symm)
    (by
      intro i hi
      simp only [mask_g3_1_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_269_85_42.symm)
    (by decide +kernel)

private def ivs_g4_1_15 : List AQInterval := [⟨8, 278, 6, 1963461, 2341130, 24488364198, 23321601189, 0⟩, ⟨8, 278, 6, 2341131, 2372086, 0, 0, 0⟩, ⟨8, 274, 5, 2372087, 2803057, 56984452720, 56004889582, 0⟩, ⟨8, 274, 5, 2803058, 2824094, 0, 0, 0⟩, ⟨8, 269, 4, 2824095, 3426982, 81032655425, 80241969064, 0⟩, ⟨8, 269, 4, 3426983, 3457342, 0, 0, 0⟩, ⟨8, 189, 0, 3457343, 3930000, 0, 0, 0⟩]
private def mask_g4_1_15 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_1_15 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_15 : Nat → Nat × Nat × Nat × Nat
  | 8 => (421572, 65269700, 22969912, 11996297208)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g4_1_15 : checkProfileCanon false 15 4 1 ivs_g4_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_15) (ySt := yStLit)
    (pSt := pSt_g4_1_15) (mask := mask_g4_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_42.symm)
    (by
      intro i hi
      simp only [mask_g4_1_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_269_84_42.symm)
    (by decide +kernel)

private def ivs_g3_1_16 : List AQInterval := [⟨8, 293, 7, 2097133, 2366072, 12780516143, 11422426797, 0⟩, ⟨8, 293, 7, 2366073, 2387888, 0, 0, 0⟩, ⟨8, 294, 7, 2387889, 2389980, 6169767877, 4655472631, 0⟩, ⟨8, 288, 6, 2389981, 2753096, 22981012852, 21814549052, 0⟩, ⟨8, 289, 6, 2753097, 2774124, 0, 0, 0⟩, ⟨8, 285, 5, 2774125, 3293762, 49056047354, 48078058005, 0⟩, ⟨8, 285, 5, 3293763, 3313528, 0, 0, 0⟩, ⟨8, 195, 0, 3313529, 3930000, 483538155199, 483585259437, 0⟩]
private def mask_g3_1_16 (i : Nat) : Bool := (i == 8)
private def pTbl_g3_1_16 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_85_42, tailRank_85_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_16 : Nat → Nat × Nat × Nat × Nat
  | 8 => (428538, 66232298, 23615944, 12135857492)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g3_1_16 : checkProfileCanon false 16 3 1 ivs_g3_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_16) (ySt := yStLit)
    (pSt := pSt_g3_1_16) (mask := mask_g3_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_42.symm)
    (by
      intro i hi
      simp only [mask_g3_1_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_268_85_42.symm)
    (by decide +kernel)

private def ivs_g4_1_16 : List AQInterval := [⟨8, 284, 6, 2094532, 2486433, 9146977899, 7983260155, 0⟩, ⟨8, 284, 6, 2486434, 2509572, 0, 0, 0⟩, ⟨8, 285, 6, 2509573, 2519140, 2142962448, 855454564, 0⟩, ⟨8, 279, 5, 2519141, 2992076, 33094914712, 32120093647, 0⟩, ⟨8, 279, 5, 2992077, 3011710, 0, 0, 0⟩, ⟨8, 275, 4, 3011711, 3688029, 74105534165, 73316222837, 0⟩, ⟨8, 275, 4, 3688030, 3715241, 0, 0, 0⟩, ⟨8, 185, 0, 3715242, 3930000, 0, 0, 0⟩]
private def mask_g4_1_16 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_1_16 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_16 : Nat → Nat × Nat × Nat × Nat
  | 8 => (419723, 64772319, 22866669, 11862501719)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g4_1_16 : checkProfileCanon false 16 4 1 ivs_g4_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_16) (ySt := yStLit)
    (pSt := pSt_g4_1_16) (mask := mask_g4_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_42.symm)
    (by
      intro i hi
      simp only [mask_g4_1_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_268_84_42.symm)
    (by decide +kernel)

private def ivs_g3_1_17 : List AQInterval := [⟨8, 297, 7, 2228204, 2323913, 0, 0, 0⟩, ⟨8, 296, 7, 2323914, 2391360, 0, 0, 0⟩, ⟨8, 288, 6, 2391361, 2414865, 41392015131, 40595805429, 0⟩, ⟨8, 289, 6, 2414866, 2757342, 27214876190, 26047571968, 0⟩, ⟨8, 290, 6, 2757343, 2776949, 0, 0, 0⟩, ⟨8, 285, 5, 2776950, 3247716, 68269579739, 67287776503, 0⟩, ⟨8, 285, 5, 3247717, 3272178, 0, 0, 0⟩, ⟨8, 254, 3, 3272179, 3930000, 158455846390, 157843441870, 0⟩]
private def mask_g3_1_17 (i : Nat) : Bool := (i == 8)
private def pTbl_g3_1_17 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_85_42, tailRank_85_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_17 : Nat → Nat × Nat × Nat × Nat
  | 8 => (426646, 65725242, 23509046, 11999966484)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g3_1_17 : checkProfileCanon false 17 3 1 ivs_g3_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_17) (ySt := yStLit)
    (pSt := pSt_g3_1_17) (mask := mask_g3_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_42.symm)
    (by
      intro i hi
      simp only [mask_g3_1_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_267_85_42.symm)
    (by decide +kernel)

private def ivs_g4_1_17 : List AQInterval := [⟨8, 288, 6, 2225603, 2537534, 0, 0, 0⟩, ⟨8, 279, 5, 2537535, 2556860, 40340350930, 39677662253, 0⟩, ⟨8, 280, 5, 2556861, 3011213, 29356126615, 28382047700, 0⟩, ⟨8, 280, 5, 3011214, 3032422, 0, 0, 0⟩, ⟨8, 275, 4, 3032423, 3676789, 70513235224, 69724636967, 0⟩, ⟨8, 275, 4, 3676790, 3704323, 1484789648, 1003984933, 0⟩, ⟨8, 193, 0, 3704324, 3930000, 464569199313, 464810782783, 0⟩]
private def mask_g4_1_17 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_1_17 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_17 : Nat → Nat × Nat × Nat × Nat
  | 8 => (417874, 64276787, 22763426, 11729699143)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g4_1_17 : checkProfileCanon false 17 4 1 ivs_g4_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_17) (ySt := yStLit)
    (pSt := pSt_g4_1_17) (mask := mask_g4_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_42.symm)
    (by
      intro i hi
      simp only [mask_g4_1_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_267_84_42.symm)
    (by decide +kernel)

private def ivs_g3_1_18 : List AQInterval := [⟨8, 286, 6, 2359275, 2639868, 34633210206, 33464433445, 0⟩, ⟨8, 287, 6, 2639869, 2680017, 0, 0, 0⟩, ⟨8, 280, 5, 2680018, 3043540, 72803133827, 71820430680, 0⟩, ⟨8, 280, 5, 3043541, 3064094, 3870492120, 3271095168, 0⟩, ⟨8, 295, 5, 3064095, 3631636, 25534349647, 24561029354, 0⟩, ⟨8, 295, 5, 3631637, 3652600, 0, 0, 0⟩, ⟨8, 195, 0, 3652601, 3930000, 462406188190, 462432400806, 0⟩]
private def mask_g3_1_18 (i : Nat) : Bool := (i == 8)
private def pTbl_g3_1_18 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_85_42, tailRank_85_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_18 : Nat → Nat × Nat × Nat × Nat
  | 8 => (424754, 65220078, 23402148, 11865087696)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g3_1_18 : checkProfileCanon false 18 3 1 ivs_g3_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_18) (ySt := yStLit)
    (pSt := pSt_g3_1_18) (mask := mask_g3_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_42.symm)
    (by
      intro i hi
      simp only [mask_g3_1_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_266_85_42.symm)
    (by decide +kernel)

private def ivs_g4_1_18 : List AQInterval := [⟨14, 297, 6, 2356674, 2407164, 0, 0, 0⟩, ⟨8, 273, 5, 2407165, 2689258, 59022418315, 58042450641, 0⟩, ⟨8, 273, 5, 2689259, 2712422, 0, 0, 0⟩, ⟨8, 285, 5, 2712423, 3196099, 4576440392, 3607280244, 0⟩, ⟨8, 286, 5, 3196100, 3219980, 0, 0, 0⟩, ⟨8, 280, 4, 3219981, 3930000, 40840247568, 40057539400, 0⟩]
private def mask_g4_1_18 (i : Nat) : Bool := (i == 8) || (i == 14)
private def pTbl_g4_1_18 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_42, tailRank_84_42)
  | 14 => (baseRank_84_39, tailRank_84_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_18 : Nat → Nat × Nat × Nat × Nat
  | 8 => (416025, 63783104, 22660183, 11597885782)
  | 14 => (441600, 71033660, 24030520, 13613931380)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g4_1_18 : checkProfileCanon false 18 4 1 ivs_g4_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_18) (ySt := yStLit)
    (pSt := pSt_g4_1_18) (mask := mask_g4_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_18, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_84_42.symm
      · exact rank_eq_84_39.symm)
    (by
      intro i hi
      simp only [mask_g4_1_18, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_266_84_42.symm
      · exact groupStats_281_84_39.symm)
    (by decide +kernel)

private def ivs_g3_1_19 : List AQInterval := [⟨8, 293, 6, 2490346, 2804953, 34559339933, 33390577835, 0⟩, ⟨8, 293, 6, 2804954, 2860451, 0, 0, 0⟩, ⟨8, 294, 6, 2860452, 2861399, 12970250802, 11270503319, 0⟩, ⟨8, 287, 5, 2861400, 3310711, 49679285445, 48701172382, 0⟩, ⟨8, 287, 5, 3310712, 3330654, 0, 0, 0⟩, ⟨8, 279, 4, 3330655, 3930000, 58886776932, 58100486528, 0⟩]
private def mask_g3_1_19 (i : Nat) : Bool := (i == 8)
private def pTbl_g3_1_19 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_85_42, tailRank_85_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_19 : Nat → Nat × Nat × Nat × Nat
  | 8 => (422862, 64716806, 23295250, 11731217344)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g3_1_19 : checkProfileCanon false 19 3 1 ivs_g3_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_19) (ySt := yStLit)
    (pSt := pSt_g3_1_19) (mask := mask_g3_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_19, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_42.symm)
    (by
      intro i hi
      simp only [mask_g3_1_19, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_265_85_42.symm)
    (by decide +kernel)

private def ivs_g4_1_19 : List AQInterval := [⟨8, 277, 5, 2487745, 2778262, 65776348097, 64795039768, 0⟩, ⟨8, 277, 5, 2778263, 2846775, 4348421319, 3720821487, 0⟩, ⟨8, 290, 5, 2846776, 3343340, 0, 0, 0⟩, ⟨8, 291, 5, 3343341, 3358768, 0, 0, 0⟩, ⟨8, 280, 4, 3358769, 3930000, 0, 0, 0⟩]
private def mask_g4_1_19 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_1_19 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_19 : Nat → Nat × Nat × Nat × Nat
  | 8 => (414176, 63291270, 22556940, 11467057938)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g4_1_19 : checkProfileCanon false 19 4 1 ivs_g4_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_19) (ySt := yStLit)
    (pSt := pSt_g4_1_19) (mask := mask_g4_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_19, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_42.symm)
    (by
      intro i hi
      simp only [mask_g4_1_19, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_265_84_42.symm)
    (by decide +kernel)

private def ivs_g3_1_2 : List AQInterval := [⟨8, 237, 13, 262139, 355100, 65253431147, 63426642793, 0⟩, ⟨8, 236, 13, 355101, 481205, 42011029813, 39485236141, 0⟩, ⟨8, 242, 12, 481206, 638808, 54383357287, 52048758053, 0⟩, ⟨8, 242, 12, 638809, 645961, 0, 0, 0⟩, ⟨8, 249, 11, 645962, 834842, 54137309937, 51996409888, 0⟩, ⟨8, 249, 11, 834843, 843010, 1350526975, 0, 0⟩, ⟨8, 201, 0, 843011, 3930000, 566225051519, 566089315140, 0⟩]
private def mask_g3_1_2 (i : Nat) : Bool := (i == 8)
private def pTbl_g3_1_2 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_85_42, tailRank_85_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_2 : Nat → Nat × Nat × Nat × Nat
  | 8 => (455026, 73529742, 25112516, 14146733744)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g3_1_2 : checkProfileCanon false 2 3 1 ivs_g3_1_2 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_2) (ySt := yStLit)
    (pSt := pSt_g3_1_2) (mask := mask_g3_1_2) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_2, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_42.symm)
    (by
      intro i hi
      simp only [mask_g3_1_2, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_282_85_42.symm)
    (by decide +kernel)

private def ivs_g3_1_20 : List AQInterval := [⟨8, 299, 6, 2621417, 2980150, 10690427149, 9526403031, 0⟩, ⟨8, 299, 6, 2980151, 2999151, 0, 0, 0⟩, ⟨8, 300, 6, 2999152, 3004804, 4606445174, 3317655146, 0⟩, ⟨8, 292, 5, 3004805, 3499272, 27024052199, 26050436200, 0⟩, ⟨8, 292, 5, 3499273, 3518518, 0, 0, 0⟩, ⟨8, 279, 4, 3518519, 3930000, 0, 0, 0⟩]
private def mask_g3_1_20 (i : Nat) : Bool := (i == 8)
private def pTbl_g3_1_20 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_85_42, tailRank_85_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_20 : Nat → Nat × Nat × Nat × Nat
  | 8 => (420970, 64215426, 23188352, 11598351644)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g3_1_20 : checkProfileCanon false 20 3 1 ivs_g3_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_20) (ySt := yStLit)
    (pSt := pSt_g3_1_20) (mask := mask_g3_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_42.symm)
    (by
      intro i hi
      simp only [mask_g3_1_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_264_85_42.symm)
    (by decide +kernel)

private def ivs_g4_1_20 : List AQInterval := [⟨8, 283, 5, 2618816, 3038408, 29901267080, 28927079954, 0⟩, ⟨8, 283, 5, 3038409, 3068599, 0, 0, 0⟩, ⟨8, 274, 4, 3068600, 3578092, 66496553955, 65708753010, 0⟩, ⟨8, 274, 4, 3578093, 3607256, 0, 0, 0⟩, ⟨8, 259, 3, 3607257, 3930000, 120631698464, 120026802037, 0⟩]
private def mask_g4_1_20 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_1_20 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_20 : Nat → Nat × Nat × Nat × Nat
  | 8 => (412327, 62801285, 22453697, 11337211913)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g4_1_20 : checkProfileCanon false 20 4 1 ivs_g4_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_20) (ySt := yStLit)
    (pSt := pSt_g4_1_20) (mask := mask_g4_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_42.symm)
    (by
      intro i hi
      simp only [mask_g4_1_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_264_84_42.symm)
    (by decide +kernel)

private def ivs_g3_1_21 : List AQInterval := [⟨8, 305, 6, 2752488, 3109636, 0, 0, 0⟩, ⟨8, 306, 6, 3109637, 3123163, 0, 0, 0⟩, ⟨8, 296, 5, 3123164, 3634965, 13501793404, 12530861574, 0⟩, ⟨8, 296, 5, 3634966, 3651177, 0, 0, 0⟩, ⟨8, 297, 5, 3651178, 3658473, 9475685906, 7903948006, 0⟩, ⟨8, 275, 4, 3658474, 3688022, 48354789648, 47864681238, 0⟩, ⟨8, 261, 3, 3688023, 3930000, 175182965229, 173725809675, 0⟩]
private def mask_g3_1_21 (i : Nat) : Bool := (i == 8)
private def pTbl_g3_1_21 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_85_42, tailRank_85_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_21 : Nat → Nat × Nat × Nat × Nat
  | 8 => (419078, 63715938, 23081454, 11466486812)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g3_1_21 : checkProfileCanon false 21 3 1 ivs_g3_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_21) (ySt := yStLit)
    (pSt := pSt_g3_1_21) (mask := mask_g3_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_42.symm)
    (by
      intro i hi
      simp only [mask_g3_1_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_263_85_42.symm)
    (by decide +kernel)

private def ivs_g4_1_21 : List AQInterval := [⟨8, 290, 5, 2749887, 3230009, 26308451491, 25334977539, 0⟩, ⟨8, 290, 5, 3230010, 3255712, 0, 0, 0⟩, ⟨8, 280, 4, 3255713, 3864629, 47354823867, 46570822555, 0⟩, ⟨8, 280, 4, 3864630, 3893175, 0, 0, 0⟩, ⟨8, 260, 3, 3893176, 3930000, 114051077056, 113662028966, 0⟩]
private def mask_g4_1_21 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_1_21 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_21 : Nat → Nat × Nat × Nat × Nat
  | 8 => (410478, 62313149, 22350454, 11208344009)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g4_1_21 : checkProfileCanon false 21 4 1 ivs_g4_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_21) (ySt := yStLit)
    (pSt := pSt_g4_1_21) (mask := mask_g4_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_42.symm)
    (by
      intro i hi
      simp only [mask_g4_1_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_263_84_42.symm)
    (by decide +kernel)

private def ivs_g3_1_22 : List AQInterval := [⟨8, 285, 5, 2883559, 3168954, 48845809297, 47867861680, 0⟩, ⟨8, 285, 5, 3168955, 3188825, 16132441530, 15510526341, 0⟩, ⟨8, 298, 5, 3188826, 3694216, 5382180071, 4412859984, 0⟩, ⟨8, 298, 5, 3694217, 3699672, 0, 0, 0⟩, ⟨8, 299, 5, 3699673, 3712922, 3421803137, 2427489458, 0⟩, ⟨8, 280, 4, 3712923, 3930000, 0, 0, 0⟩]
private def mask_g3_1_22 (i : Nat) : Bool := (i == 8)
private def pTbl_g3_1_22 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_85_42, tailRank_85_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_22 : Nat → Nat × Nat × Nat × Nat
  | 8 => (417186, 63218342, 22974556, 11335619064)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g3_1_22 : checkProfileCanon false 22 3 1 ivs_g3_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_22) (ySt := yStLit)
    (pSt := pSt_g3_1_22) (mask := mask_g3_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_42.symm)
    (by
      intro i hi
      simp only [mask_g3_1_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_262_85_42.symm)
    (by decide +kernel)

private def ivs_g4_1_22 : List AQInterval := [⟨8, 294, 5, 2880958, 3384918, 944445271, 0, 0⟩, ⟨8, 295, 5, 3384919, 3399785, 0, 0, 0⟩, ⟨8, 281, 4, 3399786, 3930000, 0, 0, 0⟩]
private def mask_g4_1_22 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_1_22 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_22 : Nat → Nat × Nat × Nat × Nat
  | 8 => (408629, 61826862, 22247211, 11080450528)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g4_1_22 : checkProfileCanon false 22 4 1 ivs_g4_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_22) (ySt := yStLit)
    (pSt := pSt_g4_1_22) (mask := mask_g4_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_42.symm)
    (by
      intro i hi
      simp only [mask_g4_1_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_262_84_42.symm)
    (by decide +kernel)

private def ivs_g3_1_23 : List AQInterval := [⟨8, 292, 5, 3014630, 3421219, 37867522362, 36891753935, 0⟩, ⟨8, 292, 5, 3421220, 3449794, 0, 0, 0⟩, ⟨8, 281, 4, 3449795, 3930000, 66918143515, 66130258884, 0⟩]
private def mask_g3_1_23 (i : Nat) : Bool := (i == 8)
private def pTbl_g3_1_23 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_85_42, tailRank_85_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_23 : Nat → Nat × Nat × Nat × Nat
  | 8 => (415294, 62722638, 22867658, 11205744616)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g3_1_23 : checkProfileCanon false 23 3 1 ivs_g3_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_23) (ySt := yStLit)
    (pSt := pSt_g3_1_23) (mask := mask_g3_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_42.symm)
    (by
      intro i hi
      simp only [mask_g3_1_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_261_85_42.symm)
    (by decide +kernel)

private def ivs_g4_1_23 : List AQInterval := [⟨8, 298, 5, 3012029, 3422362, 0, 0, 0⟩, ⟨8, 285, 4, 3422363, 3440297, 52038676740, 51503012580, 0⟩, ⟨8, 281, 4, 3440298, 3930000, 0, 0, 0⟩]
private def mask_g4_1_23 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_1_23 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_23 : Nat → Nat × Nat × Nat × Nat
  | 8 => (406780, 61342424, 22143968, 10953527772)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g4_1_23 : checkProfileCanon false 23 4 1 ivs_g4_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_23) (ySt := yStLit)
    (pSt := pSt_g4_1_23) (mask := mask_g4_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_42.symm)
    (by
      intro i hi
      simp only [mask_g4_1_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_261_84_42.symm)
    (by decide +kernel)

private def ivs_g3_1_24 : List AQInterval := [⟨8, 297, 5, 3145701, 3601177, 17604403223, 16632657025, 0⟩, ⟨8, 297, 5, 3601178, 3627148, 0, 0, 0⟩, ⟨8, 298, 5, 3627149, 3628214, 11978960586, 10226549011, 0⟩, ⟨8, 281, 4, 3628215, 3930000, 0, 0, 0⟩]
private def mask_g3_1_24 (i : Nat) : Bool := (i == 8)
private def pTbl_g3_1_24 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_85_42, tailRank_85_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_24 : Nat → Nat × Nat × Nat × Nat
  | 8 => (413402, 62228826, 22760760, 11076859684)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g3_1_24 : checkProfileCanon false 24 3 1 ivs_g3_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_24) (ySt := yStLit)
    (pSt := pSt_g3_1_24) (mask := mask_g3_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_42.symm)
    (by
      intro i hi
      simp only [mask_g3_1_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_260_85_42.symm)
    (by decide +kernel)

private def ivs_g4_1_24 : List AQInterval := [⟨14, 305, 5, 3143100, 3305412, 0, 0, 0⟩, ⟨8, 280, 4, 3305413, 3795619, 48299329672, 47515140876, 0⟩, ⟨8, 280, 4, 3795620, 3828532, 0, 0, 0⟩, ⟨8, 264, 3, 3828533, 3930000, 124663052788, 124262263820, 0⟩]
private def mask_g4_1_24 (i : Nat) : Bool := (i == 8) || (i == 14)
private def pTbl_g4_1_24 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_42, tailRank_84_42)
  | 14 => (baseRank_84_39, tailRank_84_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_24 : Nat → Nat × Nat × Nat × Nat
  | 8 => (404931, 60859835, 22040725, 10827572043)
  | 14 => (430560, 67959020, 23415520, 12757611940)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g4_1_24 : checkProfileCanon false 24 4 1 ivs_g4_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_24) (ySt := yStLit)
    (pSt := pSt_g4_1_24) (mask := mask_g4_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_24, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_84_42.symm
      · exact rank_eq_84_39.symm)
    (by
      intro i hi
      simp only [mask_g4_1_24, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_260_84_42.symm
      · exact groupStats_275_84_39.symm)
    (by decide +kernel)

private def ivs_g3_1_25 : List AQInterval := [⟨8, 303, 5, 3276772, 3772880, 14084063857, 13113016447, 0⟩, ⟨8, 304, 5, 3772881, 3797006, 0, 0, 0⟩, ⟨8, 281, 4, 3797007, 3930000, 34888773456, 34394909823, 0⟩]
private def mask_g3_1_25 (i : Nat) : Bool := (i == 8)
private def pTbl_g3_1_25 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_85_42, tailRank_85_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_25 : Nat → Nat × Nat × Nat × Nat
  | 8 => (411510, 61736906, 22653862, 10948960484)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g3_1_25 : checkProfileCanon false 25 3 1 ivs_g3_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_25) (ySt := yStLit)
    (pSt := pSt_g3_1_25) (mask := mask_g3_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_42.symm)
    (by
      intro i hi
      simp only [mask_g3_1_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_259_85_42.symm)
    (by decide +kernel)

private def ivs_g4_1_25 : List AQInterval := [⟨8, 278, 4, 3274171, 3641863, 62449573934, 61662576314, 0⟩, ⟨8, 278, 4, 3641864, 3671339, 8372765361, 7880951439, 0⟩, ⟨8, 282, 4, 3671340, 3930000, 0, 0, 0⟩]
private def mask_g4_1_25 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_1_25 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_25 : Nat → Nat × Nat × Nat × Nat
  | 8 => (403082, 60379095, 21937482, 10702579643)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g4_1_25 : checkProfileCanon false 25 4 1 ivs_g4_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_25) (ySt := yStLit)
    (pSt := pSt_g4_1_25) (mask := mask_g4_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_42.symm)
    (by
      intro i hi
      simp only [mask_g4_1_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_259_84_42.symm)
    (by decide +kernel)

private def ivs_g3_1_26 : List AQInterval := [⟨8, 308, 5, 3407843, 3927347, 0, 0, 0⟩, ⟨8, 309, 5, 3927348, 3930000, 0, 0, 0⟩]
private def mask_g3_1_26 (i : Nat) : Bool := (i == 8)
private def pTbl_g3_1_26 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_85_42, tailRank_85_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_26 : Nat → Nat × Nat × Nat × Nat
  | 8 => (409618, 61246878, 22546964, 10822043232)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g3_1_26 : checkProfileCanon false 26 3 1 ivs_g3_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_26) (ySt := yStLit)
    (pSt := pSt_g3_1_26) (mask := mask_g3_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_42.symm)
    (by
      intro i hi
      simp only [mask_g3_1_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_258_85_42.symm)
    (by decide +kernel)

private def ivs_g4_1_26 : List AQInterval := [⟨8, 284, 4, 3405242, 3923009, 47910983415, 47126871706, 0⟩, ⟨8, 284, 4, 3923010, 3930000, 0, 0, 0⟩]
private def mask_g4_1_26 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_1_26 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_26 : Nat → Nat × Nat × Nat × Nat
  | 8 => (401233, 59900204, 21834239, 10578546874)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g4_1_26 : checkProfileCanon false 26 4 1 ivs_g4_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_26) (ySt := yStLit)
    (pSt := pSt_g4_1_26) (mask := mask_g4_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_42.symm)
    (by
      intro i hi
      simp only [mask_g4_1_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_258_84_42.symm)
    (by decide +kernel)

private def ivs_g3_1_27 : List AQInterval := [⟨8, 310, 5, 3538914, 3930000, 0, 0, 0⟩]
private def mask_g3_1_27 (i : Nat) : Bool := (i == 8)
private def pTbl_g3_1_27 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_85_42, tailRank_85_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_27 : Nat → Nat × Nat × Nat × Nat
  | 8 => (407726, 60758742, 22440066, 10696104144)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g3_1_27 : checkProfileCanon false 27 3 1 ivs_g3_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_27) (ySt := yStLit)
    (pSt := pSt_g3_1_27) (mask := mask_g3_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_42.symm)
    (by
      intro i hi
      simp only [mask_g3_1_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_257_85_42.symm)
    (by decide +kernel)

private def ivs_g4_1_27 : List AQInterval := [⟨8, 283, 4, 3536313, 3930000, 0, 0, 0⟩]
private def mask_g4_1_27 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_1_27 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_27 : Nat → Nat × Nat × Nat × Nat
  | 8 => (399384, 59423162, 21730996, 10455470038)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g4_1_27 : checkProfileCanon false 27 4 1 ivs_g4_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_27) (ySt := yStLit)
    (pSt := pSt_g4_1_27) (mask := mask_g4_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_42.symm)
    (by
      intro i hi
      simp only [mask_g4_1_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_257_84_42.symm)
    (by decide +kernel)

private def ivs_g3_1_28 : List AQInterval := [⟨8, 283, 4, 3669985, 3930000, 40224757268, 39723407803, 0⟩]
private def mask_g3_1_28 (i : Nat) : Bool := (i == 8)
private def pTbl_g3_1_28 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_85_42, tailRank_85_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_28 : Nat → Nat × Nat × Nat × Nat
  | 8 => (405834, 60272498, 22333168, 10571139436)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g3_1_28 : checkProfileCanon false 28 3 1 ivs_g3_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_28) (ySt := yStLit)
    (pSt := pSt_g3_1_28) (mask := mask_g3_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_42.symm)
    (by
      intro i hi
      simp only [mask_g3_1_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_256_85_42.symm)
    (by decide +kernel)

private def ivs_g4_1_28 : List AQInterval := [⟨8, 284, 4, 3667384, 3930000, 0, 0, 0⟩]
private def mask_g4_1_28 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_1_28 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_28 : Nat → Nat × Nat × Nat × Nat
  | 8 => (397535, 58947969, 21627753, 10333345437)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g4_1_28 : checkProfileCanon false 28 4 1 ivs_g4_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_28) (ySt := yStLit)
    (pSt := pSt_g4_1_28) (mask := mask_g4_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_42.symm)
    (by
      intro i hi
      simp only [mask_g4_1_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_256_84_42.symm)
    (by decide +kernel)

private def ivs_g3_1_3 : List AQInterval := [⟨8, 249, 13, 393210, 535632, 11613456334, 9807314759, 0⟩, ⟨8, 248, 13, 535633, 633631, 0, 0, 0⟩, ⟨8, 249, 13, 633632, 639741, 0, 0, 0⟩, ⟨8, 249, 12, 639742, 643641, 4242756155, 1668550570, 0⟩, ⟨8, 254, 12, 643642, 815485, 8487541028, 6162052113, 0⟩, ⟨8, 254, 12, 815486, 817753, 0, 0, 0⟩, ⟨8, 254, 11, 817754, 822432, 6069574573, 3637225862, 0⟩, ⟨8, 254, 10, 822433, 1022644, 43782424616, 41837230356, 0⟩, ⟨8, 254, 10, 1022645, 1031996, 11594852785, 10343106227, 0⟩, ⟨8, 199, 0, 1031997, 3930000, 573276000000, 573162204714, 0⟩]
private def mask_g3_1_3 (i : Nat) : Bool := (i == 8)
private def pTbl_g3_1_3 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_85_42, tailRank_85_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_3 : Nat → Nat × Nat × Nat × Nat
  | 8 => (453134, 72996198, 25005618, 13996274336)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g3_1_3 : checkProfileCanon false 3 3 1 ivs_g3_1_3 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_3) (ySt := yStLit)
    (pSt := pSt_g3_1_3) (mask := mask_g3_1_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_3, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_42.symm)
    (by
      intro i hi
      simp only [mask_g3_1_3, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_281_85_42.symm)
    (by decide +kernel)

private def ivs_g4_1_3 : List AQInterval := [⟨8, 245, 10, 390609, 756424, 5181568085, 3244036095, 0⟩, ⟨8, 245, 10, 756425, 765785, 0, 0, 0⟩, ⟨8, 245, 9, 765786, 768661, 3711449446, 1748935064, 0⟩, ⟨8, 250, 9, 768662, 1035857, 0, 0, 0⟩, ⟨8, 250, 8, 1035858, 1044141, 0, 0, 0⟩, ⟨8, 241, 6, 1044142, 1392662, 133708094563, 132519651437, 0⟩, ⟨8, 241, 6, 1392663, 1409967, 0, 0, 0⟩, ⟨8, 186, 0, 1409968, 3930000, 0, 0, 0⟩]
private def mask_g4_1_3 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_1_3 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_3 : Nat → Nat × Nat × Nat × Nat
  | 8 => (443760, 71382494, 24208828, 13680636362)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g4_1_3 : checkProfileCanon false 3 4 1 ivs_g4_1_3 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_3) (ySt := yStLit)
    (pSt := pSt_g4_1_3) (mask := mask_g4_1_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_3, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_42.symm)
    (by
      intro i hi
      simp only [mask_g4_1_3, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_281_84_42.symm)
    (by decide +kernel)

private def ivs_g3_1_4 : List AQInterval := [⟨8, 252, 12, 524281, 537080, 62837679057, 61109790549, 0⟩, ⟨8, 251, 12, 537081, 760920, 3545501253, 1220993334, 0⟩, ⟨8, 252, 12, 760921, 770371, 0, 0, 0⟩, ⟨8, 257, 11, 770372, 957010, 4861757942, 2730639090, 0⟩, ⟨8, 257, 11, 957011, 957652, 0, 0, 0⟩, ⟨8, 257, 10, 957653, 964257, 3361282516, 1196419666, 0⟩, ⟨8, 263, 10, 964258, 1184016, 10683695190, 8745071029, 0⟩, ⟨8, 263, 10, 1184017, 1186926, 0, 0, 0⟩, ⟨8, 263, 9, 1186927, 1192816, 8939799623, 6952064335, 0⟩, ⟨8, 200, 0, 1192817, 3930000, 566970965230, 566868282251, 0⟩]
private def mask_g3_1_4 (i : Nat) : Bool := (i == 8)
private def pTbl_g3_1_4 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_85_42, tailRank_85_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_4 : Nat → Nat × Nat × Nat × Nat
  | 8 => (451242, 72464546, 24898720, 13846880124)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g3_1_4 : checkProfileCanon false 4 3 1 ivs_g3_1_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_4) (ySt := yStLit)
    (pSt := pSt_g3_1_4) (mask := mask_g3_1_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_4, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_42.symm)
    (by
      intro i hi
      simp only [mask_g3_1_4, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_280_85_42.symm)
    (by decide +kernel)

private def ivs_g4_1_4 : List AQInterval := [⟨8, 245, 9, 521680, 874110, 47647932822, 45895621604, 0⟩, ⟨8, 245, 9, 874111, 898804, 0, 0, 0⟩, ⟨8, 249, 8, 898805, 1169675, 20298291858, 18745059889, 0⟩, ⟨8, 250, 8, 1169676, 1197773, 0, 0, 0⟩, ⟨8, 247, 6, 1197774, 1550482, 129162608339, 127975067492, 0⟩, ⟨8, 247, 6, 1550483, 1571507, 0, 0, 0⟩, ⟨8, 187, 0, 1571508, 3930000, 0, 0, 0⟩]
private def mask_g4_1_4 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_1_4 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_4 : Nat → Nat × Nat × Nat × Nat
  | 8 => (441911, 70862925, 24105585, 13534637473)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g4_1_4 : checkProfileCanon false 4 4 1 ivs_g4_1_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_4) (ySt := yStLit)
    (pSt := pSt_g4_1_4) (mask := mask_g4_1_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_4, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_42.symm)
    (by
      intro i hi
      simp only [mask_g4_1_4, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_280_84_42.symm)
    (by decide +kernel)

private def ivs_g3_1_5 : List AQInterval := [⟨8, 253, 11, 655352, 709681, 60848198075, 59326754728, 0⟩, ⟨8, 252, 11, 709682, 834643, 34638371221, 32501341712, 0⟩, ⟨8, 253, 11, 834644, 835602, 5110438354, 3695449763, 0⟩, ⟨8, 262, 11, 835603, 1007133, 14517317522, 12384282041, 0⟩, ⟨8, 262, 11, 1007134, 1014178, 0, 0, 0⟩, ⟨8, 262, 10, 1014179, 1015967, 11157831552, 8889175234, 0⟩, ⟨8, 266, 10, 1015968, 1221071, 10097100873, 8158593150, 0⟩, ⟨8, 266, 10, 1221072, 1225236, 0, 0, 0⟩, ⟨8, 266, 9, 1225237, 1230848, 6619617540, 4548982027, 0⟩, ⟨8, 271, 9, 1230849, 1500146, 0, 0, 0⟩, ⟨8, 271, 8, 1500147, 1509644, 0, 0, 0⟩, ⟨8, 190, 0, 1509645, 3930000, 0, 0, 0⟩]
private def mask_g3_1_5 (i : Nat) : Bool := (i == 8)
private def pTbl_g3_1_5 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_85_42, tailRank_85_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_5 : Nat → Nat × Nat × Nat × Nat
  | 8 => (449350, 71934786, 24791822, 13698547324)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g3_1_5 : checkProfileCanon false 5 3 1 ivs_g3_1_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_5) (ySt := yStLit)
    (pSt := pSt_g3_1_5) (mask := mask_g3_1_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_5, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_42.symm)
    (by
      intro i hi
      simp only [mask_g3_1_5, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_279_85_42.symm)
    (by decide +kernel)

private def ivs_g4_1_5 : List AQInterval := [⟨8, 253, 9, 652751, 1033581, 10264426098, 8519535506, 0⟩, ⟨8, 253, 9, 1033582, 1049284, 0, 0, 0⟩, ⟨8, 257, 8, 1049285, 1342026, 0, 0, 0⟩, ⟨8, 257, 7, 1342027, 1351743, 0, 0, 0⟩, ⟨8, 252, 6, 1351744, 1724899, 80051127284, 78873335067, 0⟩, ⟨8, 252, 6, 1724900, 1741401, 0, 0, 0⟩, ⟨8, 187, 0, 1741402, 3930000, 0, 0, 0⟩]
private def mask_g4_1_5 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_1_5 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_5 : Nat → Nat × Nat × Nat × Nat
  | 8 => (440062, 70345205, 24002342, 13389675873)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g4_1_5 : checkProfileCanon false 5 4 1 ivs_g4_1_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_5) (ySt := yStLit)
    (pSt := pSt_g4_1_5) (mask := mask_g4_1_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_5, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_42.symm)
    (by
      intro i hi
      simp only [mask_g4_1_5, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_279_84_42.symm)
    (by decide +kernel)

private def ivs_g3_1_6 : List AQInterval := [⟨8, 264, 11, 786423, 1001847, 6662246713, 4530770464, 0⟩, ⟨8, 264, 11, 1001848, 1010721, 0, 0, 0⟩, ⟨8, 264, 10, 1010722, 1014559, 4712093030, 2504958759, 0⟩, ⟨8, 266, 10, 1014560, 1201389, 17458818931, 15518849907, 0⟩, ⟨8, 266, 10, 1201390, 1209804, 0, 0, 0⟩, ⟨8, 266, 9, 1209805, 1211020, 13888403824, 11819434768, 0⟩, ⟨8, 270, 9, 1211021, 1451664, 26530612416, 24782492986, 0⟩, ⟨8, 270, 9, 1451665, 1464098, 0, 0, 0⟩, ⟨8, 236, 4, 1464099, 2056020, 296715017439, 295881518129, 0⟩, ⟨8, 236, 4, 2056021, 2095023, 0, 0, 0⟩, ⟨8, 175, 0, 2095024, 3930000, 0, 0, 0⟩]
private def mask_g3_1_6 (i : Nat) : Bool := (i == 8)
private def pTbl_g3_1_6 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_85_42, tailRank_85_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_6 : Nat → Nat × Nat × Nat × Nat
  | 8 => (447458, 71406918, 24684924, 13551272152)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g3_1_6 : checkProfileCanon false 6 3 1 ivs_g3_1_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_6) (ySt := yStLit)
    (pSt := pSt_g3_1_6) (mask := mask_g3_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_6, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_42.symm)
    (by
      intro i hi
      simp only [mask_g3_1_6, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_278_85_42.symm)
    (by decide +kernel)

private def ivs_g4_1_6 : List AQInterval := [⟨8, 255, 9, 783822, 1039437, 0, 0, 0⟩, ⟨8, 255, 8, 1039438, 1047904, 0, 0, 0⟩, ⟨8, 258, 8, 1047905, 1328468, 18831026546, 17278085828, 0⟩, ⟨8, 258, 8, 1328469, 1347665, 0, 0, 0⟩, ⟨8, 258, 7, 1347666, 1348528, 9328512817, 7479298763, 0⟩, ⟨8, 262, 7, 1348529, 1701918, 10957096541, 9599369143, 0⟩, ⟨8, 262, 7, 1701919, 1707548, 0, 0, 0⟩, ⟨8, 262, 6, 1707549, 1716817, 7880009333, 5634447262, 0⟩, ⟨8, 198, 0, 1716818, 3930000, 543606000000, 543498094209, 0⟩]
private def mask_g4_1_6 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_1_6 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_6 : Nat → Nat × Nat × Nat × Nat
  | 8 => (438213, 69829334, 23899099, 13245747864)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g4_1_6 : checkProfileCanon false 6 4 1 ivs_g4_1_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_6) (ySt := yStLit)
    (pSt := pSt_g4_1_6) (mask := mask_g4_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_6, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_42.symm)
    (by
      intro i hi
      simp only [mask_g4_1_6, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_278_84_42.symm)
    (by decide +kernel)

private def ivs_g3_1_7 : List AQInterval := [⟨14, 281, 11, 917494, 922806, 0, 0, 0⟩, ⟨14, 276, 11, 922807, 991686, 0, 0, 0⟩, ⟨14, 276, 10, 991687, 1120393, 88848435009, 87424315021, 0⟩, ⟨8, 264, 9, 1120394, 1314679, 38794584605, 37044030777, 0⟩, ⟨8, 264, 9, 1314680, 1323864, 0, 0, 0⟩, ⟨8, 276, 9, 1323865, 1567396, 0, 0, 0⟩, ⟨8, 276, 8, 1567397, 1576305, 0, 0, 0⟩, ⟨8, 247, 5, 1576306, 1888307, 225637879591, 224624838748, 0⟩, ⟨8, 247, 5, 1888308, 1952618, 0, 0, 0⟩, ⟨8, 185, 0, 1952619, 3930000, 0, 0, 0⟩]
private def mask_g3_1_7 (i : Nat) : Bool := (i == 8) || (i == 14)
private def pTbl_g3_1_7 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_85_42, tailRank_85_42)
  | 14 => (baseRank_85_39, tailRank_85_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_7 : Nat → Nat × Nat × Nat × Nat
  | 8 => (445566, 70880942, 24578026, 13405050824)
  | 14 => (470940, 78466500, 25931520, 15610942840)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g3_1_7 : checkProfileCanon false 7 3 1 ivs_g3_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_7) (ySt := yStLit)
    (pSt := pSt_g3_1_7) (mask := mask_g3_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_7, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_85_42.symm
      · exact rank_eq_85_39.symm)
    (by
      intro i hi
      simp only [mask_g3_1_7, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_277_85_42.symm
      · exact groupStats_292_85_39.symm)
    (by decide +kernel)

private def ivs_g4_1_7 : List AQInterval := [⟨8, 258, 8, 914893, 1282522, 36782959853, 35226455676, 0⟩, ⟨8, 258, 8, 1282523, 1293514, 0, 0, 0⟩, ⟨8, 260, 7, 1293515, 1612587, 41502370990, 40138580355, 0⟩, ⟨8, 260, 7, 1612588, 1625564, 0, 0, 0⟩, ⟨8, 263, 6, 1625565, 2032821, 60140656300, 58966816311, 0⟩, ⟨8, 263, 6, 2032822, 2049419, 0, 0, 0⟩, ⟨8, 189, 0, 2049420, 3930000, 0, 0, 0⟩]
private def mask_g4_1_7 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_1_7 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_7 : Nat → Nat × Nat × Nat × Nat
  | 8 => (436364, 69315312, 23795856, 13102849748)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g4_1_7 : checkProfileCanon false 7 4 1 ivs_g4_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_7) (ySt := yStLit)
    (pSt := pSt_g4_1_7) (mask := mask_g4_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_42.symm)
    (by
      intro i hi
      simp only [mask_g4_1_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_277_84_42.symm)
    (by decide +kernel)

private def ivs_g3_1_8 : List AQInterval := [⟨8, 271, 10, 1048565, 1069424, 30390514381, 29000690429, 0⟩, ⟨8, 270, 10, 1069425, 1221327, 1291243409, 0, 0⟩, ⟨8, 271, 10, 1221328, 1234331, 1291243409, 0, 0⟩, ⟨8, 271, 9, 1234332, 1244167, 49496924565, 48266151120, 0⟩, ⟨8, 271, 9, 1244168, 1458621, 0, 0, 0⟩, ⟨8, 271, 8, 1458622, 1467360, 0, 0, 0⟩, ⟨8, 274, 8, 1467361, 1739794, 27729835403, 26175128272, 0⟩, ⟨8, 274, 8, 1739795, 1751148, 0, 0, 0⟩, ⟨8, 253, 5, 1751149, 2164897, 177417250089, 176413781041, 0⟩, ⟨8, 253, 5, 2164898, 2189956, 0, 0, 0⟩, ⟨8, 183, 0, 2189957, 3930000, 0, 0, 0⟩]
private def mask_g3_1_8 (i : Nat) : Bool := (i == 8)
private def pTbl_g3_1_8 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_85_42, tailRank_85_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_8 : Nat → Nat × Nat × Nat × Nat
  | 8 => (443674, 70356858, 24471128, 13259879556)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g3_1_8 : checkProfileCanon false 8 3 1 ivs_g3_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_8) (ySt := yStLit)
    (pSt := pSt_g3_1_8) (mask := mask_g3_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_42.symm)
    (by
      intro i hi
      simp only [mask_g3_1_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_276_85_42.symm)
    (by decide +kernel)

private def ivs_g4_1_8 : List AQInterval := [⟨8, 265, 8, 1045964, 1431367, 5856817343, 4306452006, 0⟩, ⟨8, 265, 8, 1431368, 1439919, 0, 0, 0⟩, ⟨8, 265, 7, 1439920, 1447038, 2822049643, 1232345791, 0⟩, ⟨8, 266, 7, 1447039, 1776022, 1220703406, 0, 0⟩, ⟨8, 267, 7, 1776023, 1799823, 0, 0, 0⟩, ⟨8, 267, 6, 1799824, 1802578, 13387051641, 11989750170, 0⟩, ⟨8, 270, 6, 1802579, 2247139, 32941405296, 31772964358, 0⟩, ⟨8, 270, 6, 2247140, 2263424, 0, 0, 0⟩, ⟨8, 187, 0, 2263425, 3930000, 0, 0, 0⟩]
private def mask_g4_1_8 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_1_8 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_8 : Nat → Nat × Nat × Nat × Nat
  | 8 => (434515, 68803139, 23692613, 12960977827)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g4_1_8 : checkProfileCanon false 8 4 1 ivs_g4_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_8) (ySt := yStLit)
    (pSt := pSt_g4_1_8) (mask := mask_g4_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_42.symm)
    (by
      intro i hi
      simp only [mask_g4_1_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_276_84_42.symm)
    (by decide +kernel)

private def ivs_g3_1_9 : List AQInterval := [⟨8, 270, 9, 1179636, 1372111, 46075160015, 44323160993, 0⟩, ⟨8, 271, 9, 1372112, 1396244, 0, 0, 0⟩, ⟨8, 279, 9, 1396245, 1585150, 0, 0, 0⟩, ⟨8, 280, 9, 1585151, 1601518, 0, 0, 0⟩, ⟨8, 280, 8, 1601519, 1604538, 7756354103, 5786070412, 0⟩, ⟨8, 281, 8, 1604539, 1895144, 0, 0, 0⟩, ⟨8, 281, 7, 1895145, 1905471, 0, 0, 0⟩, ⟨8, 258, 5, 1905472, 2344636, 159035614982, 158035794689, 0⟩, ⟨8, 258, 5, 2344637, 2368020, 0, 0, 0⟩, ⟨8, 183, 0, 2368021, 3930000, 0, 0, 0⟩]
private def mask_g3_1_9 (i : Nat) : Bool := (i == 8)
private def pTbl_g3_1_9 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_85_42, tailRank_85_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_9 : Nat → Nat × Nat × Nat × Nat
  | 8 => (441782, 69834666, 24364230, 13115754564)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g3_1_9 : checkProfileCanon false 9 3 1 ivs_g3_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_9) (ySt := yStLit)
    (pSt := pSt_g3_1_9) (mask := mask_g3_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_42.symm)
    (by
      intro i hi
      simp only [mask_g3_1_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_275_85_42.symm)
    (by decide +kernel)

private def ivs_g4_1_9 : List AQInterval := [⟨8, 265, 8, 1177035, 1395036, 0, 0, 0⟩, ⟨8, 265, 7, 1395037, 1404802, 49373607939, 48414158586, 0⟩, ⟨8, 265, 7, 1404803, 1699749, 32980994278, 31618895137, 0⟩, ⟨8, 265, 7, 1699750, 1724690, 0, 0, 0⟩, ⟨8, 266, 6, 1724691, 2118469, 34317056099, 33148342094, 0⟩, ⟨8, 266, 6, 2118470, 2133524, 0, 0, 0⟩, ⟨8, 234, 3, 2133525, 2603741, 247472281416, 246842207134, 0⟩, ⟨8, 227, 2, 2603742, 3930000, 0, 0, 0⟩]
private def mask_g4_1_9 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_1_9 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_9 : Nat → Nat × Nat × Nat × Nat
  | 8 => (432666, 68292815, 23589370, 12820128403)
  | _ => (0, 0, 0, 0)
theorem standard_L1_g4_1_9 : checkProfileCanon false 9 4 1 ivs_g4_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_9) (ySt := yStLit)
    (pSt := pSt_g4_1_9) (mask := mask_g4_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_42.symm)
    (by
      intro i hi
      simp only [mask_g4_1_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_275_84_42.symm)
    (by decide +kernel)

theorem groupLo_3_1_ok (d : Nat) (hd1 : 2 ≤ d) (hd2 : d ≤ 28) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 3 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => exact ⟨ivs_g3_1_2, standard_L1_g3_1_2⟩
  | 3 => exact ⟨ivs_g3_1_3, standard_L1_g3_1_3⟩
  | 4 => exact ⟨ivs_g3_1_4, standard_L1_g3_1_4⟩
  | 5 => exact ⟨ivs_g3_1_5, standard_L1_g3_1_5⟩
  | 6 => exact ⟨ivs_g3_1_6, standard_L1_g3_1_6⟩
  | 7 => exact ⟨ivs_g3_1_7, standard_L1_g3_1_7⟩
  | 8 => exact ⟨ivs_g3_1_8, standard_L1_g3_1_8⟩
  | 9 => exact ⟨ivs_g3_1_9, standard_L1_g3_1_9⟩
  | 10 => exact ⟨ivs_g3_1_10, standard_L1_g3_1_10⟩
  | 11 => exact ⟨ivs_g3_1_11, standard_L1_g3_1_11⟩
  | 12 => exact ⟨ivs_g3_1_12, standard_L1_g3_1_12⟩
  | 13 => exact ⟨ivs_g3_1_13, standard_L1_g3_1_13⟩
  | 14 => exact ⟨ivs_g3_1_14, standard_L1_g3_1_14⟩
  | 15 => exact ⟨ivs_g3_1_15, standard_L1_g3_1_15⟩
  | 16 => exact ⟨ivs_g3_1_16, standard_L1_g3_1_16⟩
  | 17 => exact ⟨ivs_g3_1_17, standard_L1_g3_1_17⟩
  | 18 => exact ⟨ivs_g3_1_18, standard_L1_g3_1_18⟩
  | 19 => exact ⟨ivs_g3_1_19, standard_L1_g3_1_19⟩
  | 20 => exact ⟨ivs_g3_1_20, standard_L1_g3_1_20⟩
  | 21 => exact ⟨ivs_g3_1_21, standard_L1_g3_1_21⟩
  | 22 => exact ⟨ivs_g3_1_22, standard_L1_g3_1_22⟩
  | 23 => exact ⟨ivs_g3_1_23, standard_L1_g3_1_23⟩
  | 24 => exact ⟨ivs_g3_1_24, standard_L1_g3_1_24⟩
  | 25 => exact ⟨ivs_g3_1_25, standard_L1_g3_1_25⟩
  | 26 => exact ⟨ivs_g3_1_26, standard_L1_g3_1_26⟩
  | 27 => exact ⟨ivs_g3_1_27, standard_L1_g3_1_27⟩
  | 28 => exact ⟨ivs_g3_1_28, standard_L1_g3_1_28⟩
  | _ + 29 => omega

theorem groupLo_4_1_ok (d : Nat) (hd1 : 3 ≤ d) (hd2 : d ≤ 28) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 4 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => exact ⟨ivs_g4_1_3, standard_L1_g4_1_3⟩
  | 4 => exact ⟨ivs_g4_1_4, standard_L1_g4_1_4⟩
  | 5 => exact ⟨ivs_g4_1_5, standard_L1_g4_1_5⟩
  | 6 => exact ⟨ivs_g4_1_6, standard_L1_g4_1_6⟩
  | 7 => exact ⟨ivs_g4_1_7, standard_L1_g4_1_7⟩
  | 8 => exact ⟨ivs_g4_1_8, standard_L1_g4_1_8⟩
  | 9 => exact ⟨ivs_g4_1_9, standard_L1_g4_1_9⟩
  | 10 => exact ⟨ivs_g4_1_10, standard_L1_g4_1_10⟩
  | 11 => exact ⟨ivs_g4_1_11, standard_L1_g4_1_11⟩
  | 12 => exact ⟨ivs_g4_1_12, standard_L1_g4_1_12⟩
  | 13 => exact ⟨ivs_g4_1_13, standard_L1_g4_1_13⟩
  | 14 => exact ⟨ivs_g4_1_14, standard_L1_g4_1_14⟩
  | 15 => exact ⟨ivs_g4_1_15, standard_L1_g4_1_15⟩
  | 16 => exact ⟨ivs_g4_1_16, standard_L1_g4_1_16⟩
  | 17 => exact ⟨ivs_g4_1_17, standard_L1_g4_1_17⟩
  | 18 => exact ⟨ivs_g4_1_18, standard_L1_g4_1_18⟩
  | 19 => exact ⟨ivs_g4_1_19, standard_L1_g4_1_19⟩
  | 20 => exact ⟨ivs_g4_1_20, standard_L1_g4_1_20⟩
  | 21 => exact ⟨ivs_g4_1_21, standard_L1_g4_1_21⟩
  | 22 => exact ⟨ivs_g4_1_22, standard_L1_g4_1_22⟩
  | 23 => exact ⟨ivs_g4_1_23, standard_L1_g4_1_23⟩
  | 24 => exact ⟨ivs_g4_1_24, standard_L1_g4_1_24⟩
  | 25 => exact ⟨ivs_g4_1_25, standard_L1_g4_1_25⟩
  | 26 => exact ⟨ivs_g4_1_26, standard_L1_g4_1_26⟩
  | 27 => exact ⟨ivs_g4_1_27, standard_L1_g4_1_27⟩
  | 28 => exact ⟨ivs_g4_1_28, standard_L1_g4_1_28⟩
  | _ + 29 => omega

end Koala7000.Anchor25QCert
