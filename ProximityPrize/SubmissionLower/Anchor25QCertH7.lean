import ProximityPrize.SubmissionLower.Anchor25QCertBanks
import ProximityPrize.SubmissionLower.AnchorRankGroup1
import ProximityPrize.SubmissionLower.AnchorRankGroup12
import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup4
import ProximityPrize.SubmissionLower.AnchorRankGroup5
import ProximityPrize.SubmissionLower.AnchorRankGroup9
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank1
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank4
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank5
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank7

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

private def ivs_g6_3_10 : List AQInterval := [⟨8, 249, 5, 1299463, 2147000, 59488122344, 58508062227, 0⟩, ⟨8, 250, 5, 2147001, 2177610, 0, 0, 0⟩, ⟨8, 235, 3, 2177611, 3599499, 146879721482, 146269614823, 0⟩, ⟨8, 235, 3, 3599500, 3606828, 0, 0, 0⟩, ⟨8, 174, 0, 3606829, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_3_10 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_3_10 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_40, tailRank_82_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_10 : Nat → Nat × Nat × Nat × Nat
  | 8 => (412542, 64716204, 21960420, 12095022714)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g6_3_10 : checkProfileCanon true 10 6 3 ivs_g6_3_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3_10) (ySt := yStLit)
    (pSt := pSt_g6_3_10) (mask := mask_g6_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_3_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_40.symm)
    (by
      intro i hi
      simp only [mask_g6_3_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_274_82_40.symm)
    (by decide +kernel)

private def ivs_g9_2_10 : List AQInterval := [⟨13, 266, 4, 1288219, 1736838, 65469715608, 64556313888, 0⟩, ⟨8, 231, 3, 1736839, 2870611, 81065871413, 80468828803, 0⟩, ⟨8, 232, 3, 2870612, 2933352, 0, 0, 0⟩, ⟨8, 188, 0, 2933353, 4486000, 434600000000, 434513731900, 0⟩, ⟨8, 188, 0, 4486001, 4550000, 434600000000, 434513731900, 0⟩]
private def mask_g9_2_10 (i : Nat) : Bool := (i == 8) || (i == 13)
private def pTbl_g9_2_10 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_41, tailRank_79_41)
  | 13 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_2_10 : Nat → Nat × Nat × Nat × Nat
  | 8 => (386220, 60315920, 19828420, 11257121540)
  | 13 => (460152, 76100486, 25117099, 15033766594)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g9_2_10 : checkProfileCanon true 10 9 2 ivs_g9_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2_10) (ySt := yStLit)
    (pSt := pSt_g9_2_10) (mask := mask_g9_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_2_10, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_79_41.symm
      · exact rank_eq_84_41.symm)
    (by
      intro i hi
      simp only [mask_g9_2_10, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_274_79_41.symm
      · exact groupStats_290_84_41.symm)
    (by decide +kernel)

private def ivs_g6_3_11 : List AQInterval := [⟨8, 256, 5, 1430534, 2382586, 39041598546, 38065597065, 0⟩, ⟨8, 256, 5, 2382587, 2399594, 0, 0, 0⟩, ⟨8, 224, 3, 2399595, 2692914, 88369228005, 87770735679, 0⟩, ⟨8, 219, 2, 2692915, 4243757, 222161241663, 221729841967, 0⟩, ⟨8, 174, 0, 4243758, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_3_11 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_3_11 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_40, tailRank_82_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_11 : Nat → Nat × Nat × Nat × Nat
  | 8 => (410779, 64233142, 21864357, 11962663726)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g6_3_11 : checkProfileCanon true 11 6 3 ivs_g6_3_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3_11) (ySt := yStLit)
    (pSt := pSt_g6_3_11) (mask := mask_g6_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_3_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_40.symm)
    (by
      intro i hi
      simp only [mask_g6_3_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_273_82_40.symm)
    (by decide +kernel)

private def ivs_g9_2_11 : List AQInterval := [⟨13, 268, 4, 1419290, 2855769, 4578119532, 3670761302, 0⟩, ⟨13, 268, 4, 2855770, 2869078, 0, 0, 0⟩, ⟨13, 268, 3, 2869079, 2873646, 1006331983, 88805917, 0⟩, ⟨13, 233, 2, 2873647, 4486000, 242919725291, 242442163583, 0⟩, ⟨13, 233, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_2_11 (i : Nat) : Bool := (i == 13)
private def pTbl_g9_2_11 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_2_11 : Nat → Nat × Nat × Nat × Nat
  | 13 => (458304, 75564566, 25013940, 14878349794)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g9_2_11 : checkProfileCanon true 11 9 2 ivs_g9_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2_11) (ySt := yStLit)
    (pSt := pSt_g9_2_11) (mask := mask_g9_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_2_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_41.symm)
    (by
      intro i hi
      simp only [mask_g9_2_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_289_84_41.symm)
    (by decide +kernel)

private def ivs_g6_3_12 : List AQInterval := [⟨8, 261, 5, 1561605, 2551249, 18728861351, 17756891948, 0⟩, ⟨8, 261, 5, 2551250, 2566170, 0, 0, 0⟩, ⟨8, 220, 2, 2566171, 4486000, 222067522671, 221636141578, 0⟩, ⟨8, 220, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_3_12 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_3_12 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_40, tailRank_82_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_12 : Nat → Nat × Nat × Nat × Nat
  | 8 => (409016, 63751843, 21768294, 11831269099)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g6_3_12 : checkProfileCanon true 12 6 3 ivs_g6_3_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3_12) (ySt := yStLit)
    (pSt := pSt_g6_3_12) (mask := mask_g6_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_3_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_40.symm)
    (by
      intro i hi
      simp only [mask_g6_3_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_272_82_40.symm)
    (by decide +kernel)

private def ivs_g9_2_12 : List AQInterval := [⟨13, 269, 4, 1550361, 2774883, 0, 0, 0⟩, ⟨13, 269, 3, 2774884, 2786610, 143890812618, 143405140683, 0⟩, ⟨13, 236, 2, 2786611, 4486000, 353308740327, 352820222510, 0⟩, ⟨13, 236, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_2_12 (i : Nat) : Bool := (i == 13)
private def pTbl_g9_2_12 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_2_12 : Nat → Nat × Nat × Nat × Nat
  | 13 => (456456, 75030494, 24910781, 14724002986)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g9_2_12 : checkProfileCanon true 12 9 2 ivs_g9_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2_12) (ySt := yStLit)
    (pSt := pSt_g9_2_12) (mask := mask_g9_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_2_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_41.symm)
    (by
      intro i hi
      simp only [mask_g9_2_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_288_84_41.symm)
    (by decide +kernel)

private def ivs_g6_3_13 : List AQInterval := [⟨8, 265, 5, 1692676, 2668157, 0, 0, 0⟩, ⟨8, 265, 4, 2668158, 2672669, 0, 0, 0⟩, ⟨8, 221, 2, 2672670, 4319996, 243099909711, 242664353689, 0⟩, ⟨8, 221, 2, 4319997, 4434225, 0, 0, 0⟩, ⟨8, 174, 0, 4434226, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_3_13 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_3_13 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_40, tailRank_82_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_13 : Nat → Nat × Nat × Nat × Nat
  | 8 => (407253, 63272307, 21672231, 11700835307)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g6_3_13 : checkProfileCanon true 13 6 3 ivs_g6_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3_13) (ySt := yStLit)
    (pSt := pSt_g6_3_13) (mask := mask_g6_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_3_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_40.symm)
    (by
      intro i hi
      simp only [mask_g6_3_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_271_82_40.symm)
    (by decide +kernel)

private def ivs_g9_2_13 : List AQInterval := [⟨13, 264, 4, 1681432, 2512089, 0, 0, 0⟩, ⟨13, 263, 4, 2512090, 2523052, 0, 0, 0⟩, ⟨13, 263, 3, 2523053, 2541160, 164138832453, 163659025399, 0⟩, ⟨13, 263, 3, 2541161, 4219134, 109198479124, 108507463286, 0⟩, ⟨13, 263, 3, 4219135, 4230731, 0, 0, 0⟩, ⟨13, 186, 0, 4230732, 4486000, 0, 0, 0⟩, ⟨13, 186, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_2_13 (i : Nat) : Bool := (i == 13)
private def pTbl_g9_2_13 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_2_13 : Nat → Nat × Nat × Nat × Nat
  | 13 => (454608, 74498270, 24807622, 14570722474)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g9_2_13 : checkProfileCanon true 13 9 2 ivs_g9_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2_13) (ySt := yStLit)
    (pSt := pSt_g9_2_13) (mask := mask_g9_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_2_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_41.symm)
    (by
      intro i hi
      simp only [mask_g9_2_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_287_84_41.symm)
    (by decide +kernel)

private def ivs_g6_3_14 : List AQInterval := [⟨8, 262, 5, 1823747, 2229050, 0, 0, 0⟩, ⟨8, 257, 4, 2229051, 2266457, 68200676740, 67661804423, 0⟩, ⟨8, 258, 4, 2266458, 3420180, 49612908235, 48828458694, 0⟩, ⟨8, 258, 4, 3420181, 3438997, 0, 0, 0⟩, ⟨8, 178, 0, 3438998, 4486000, 409288070310, 409860804365, 0⟩, ⟨8, 178, 0, 4486001, 4550000, 409288070310, 409860804365, 0⟩]
private def mask_g6_3_14 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_3_14 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_40, tailRank_82_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_14 : Nat → Nat × Nat × Nat × Nat
  | 8 => (405490, 62794534, 21576168, 11571358824)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g6_3_14 : checkProfileCanon true 14 6 3 ivs_g6_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3_14) (ySt := yStLit)
    (pSt := pSt_g6_3_14) (mask := mask_g6_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_3_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_40.symm)
    (by
      intro i hi
      simp only [mask_g6_3_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_270_82_40.symm)
    (by decide +kernel)

private def ivs_g9_2_14 : List AQInterval := [⟨13, 265, 4, 1812503, 2258738, 0, 0, 0⟩, ⟨13, 252, 3, 2258739, 2275192, 208770865778, 208299859023, 0⟩, ⟨13, 253, 3, 2275193, 3454046, 187235218964, 186536457981, 0⟩, ⟨13, 253, 3, 3454047, 3497427, 0, 0, 0⟩, ⟨13, 217, 1, 3497428, 4486000, 658151660034, 657951371946, 0⟩, ⟨13, 217, 1, 4486001, 4550000, 658151660034, 657951371946, 0⟩]
private def mask_g9_2_14 (i : Nat) : Bool := (i == 13)
private def pTbl_g9_2_14 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_2_14 : Nat → Nat × Nat × Nat × Nat
  | 13 => (452760, 73967894, 24704463, 14418504562)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g9_2_14 : checkProfileCanon true 14 9 2 ivs_g9_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2_14) (ySt := yStLit)
    (pSt := pSt_g9_2_14) (mask := mask_g9_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_2_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_41.symm)
    (by
      intro i hi
      simp only [mask_g9_2_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_286_84_41.symm)
    (by decide +kernel)

private def ivs_g6_3_15 : List AQInterval := [⟨13, 284, 5, 1954818, 2901408, 9535049672, 8400473505, 0⟩, ⟨13, 284, 5, 2901409, 2921597, 0, 0, 0⟩, ⟨13, 262, 3, 2921598, 4451910, 264867653329, 264161187326, 0⟩, ⟨13, 262, 3, 4451911, 4461325, 0, 0, 0⟩, ⟨13, 186, 0, 4461326, 4486000, 0, 0, 0⟩, ⟨13, 186, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_3_15 (i : Nat) : Bool := (i == 13)
private def pTbl_g6_3_15 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_87_40, tailRank_87_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_15 : Nat → Nat × Nat × Nat × Nat
  | 13 => (477240, 78060064, 26867628, 15185607224)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g6_3_15 : checkProfileCanon true 15 6 3 ivs_g6_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3_15) (ySt := yStLit)
    (pSt := pSt_g6_3_15) (mask := mask_g6_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_3_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_87_40.symm)
    (by
      intro i hi
      simp only [mask_g6_3_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_285_87_40.symm)
    (by decide +kernel)

private def ivs_g9_2_15 : List AQInterval := [⟨12, 281, 4, 1943574, 3138018, 0, 0, 0⟩, ⟨12, 279, 3, 3138019, 3150888, 174414625672, 173851706668, 0⟩, ⟨12, 243, 2, 3150889, 4486000, 488231178345, 487856524284, 0⟩, ⟨12, 243, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_2_15 (i : Nat) : Bool := (i == 12)
private def pTbl_g9_2_15 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_91_45, tailRank_91_45)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_2_15 : Nat → Nat × Nat × Nat × Nat
  | 12 => (530771, 88647405, 31332785, 17566644565)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g9_2_15 : checkProfileCanon true 15 9 2 ivs_g9_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2_15) (ySt := yStLit)
    (pSt := pSt_g9_2_15) (mask := mask_g9_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_2_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_91_45.symm)
    (by
      intro i hi
      simp only [mask_g9_2_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_290_91_45.symm)
    (by decide +kernel)

private def ivs_g6_3_16 : List AQInterval := [⟨13, 283, 5, 2085889, 2765164, 0, 0, 0⟩, ⟨13, 283, 4, 2765165, 2784419, 114974430030, 114339740572, 0⟩, ⟨13, 283, 4, 2784420, 4062872, 35163193257, 34252799460, 0⟩, ⟨13, 283, 4, 4062873, 4071133, 0, 0, 0⟩, ⟨13, 186, 0, 4071134, 4486000, 0, 0, 0⟩, ⟨13, 186, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_3_16 (i : Nat) : Bool := (i == 13)
private def pTbl_g6_3_16 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_87_40, tailRank_87_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_16 : Nat → Nat × Nat × Nat × Nat
  | 13 => (475272, 77499184, 26754140, 15025756424)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g6_3_16 : checkProfileCanon true 16 6 3 ivs_g6_3_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3_16) (ySt := yStLit)
    (pSt := pSt_g6_3_16) (mask := mask_g6_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_3_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_87_40.symm)
    (by
      intro i hi
      simp only [mask_g6_3_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_284_87_40.symm)
    (by decide +kernel)

private def ivs_g9_2_16 : List AQInterval := [⟨8, 248, 3, 2074645, 3476692, 68493346160, 67898799196, 0⟩, ⟨8, 248, 3, 3476693, 3568302, 0, 0, 0⟩, ⟨8, 224, 2, 3568303, 4486000, 25947983978, 25555532613, 0⟩, ⟨8, 224, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_2_16 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_2_16 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_41, tailRank_79_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_2_16 : Nat → Nat × Nat × Nat × Nat
  | 8 => (376380, 57644360, 19311820, 10531764300)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g9_2_16 : checkProfileCanon true 16 9 2 ivs_g9_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2_16) (ySt := yStLit)
    (pSt := pSt_g9_2_16) (mask := mask_g9_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_2_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_41.symm)
    (by
      intro i hi
      simp only [mask_g9_2_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_268_79_41.symm)
    (by decide +kernel)

private def ivs_g6_3_17 : List AQInterval := [⟨12, 295, 5, 2216960, 3204491, 16181070578, 14862313557, 0⟩, ⟨12, 295, 5, 3204492, 3234078, 0, 0, 0⟩, ⟨12, 263, 3, 3234079, 4486000, 86650953369, 85852062632, 0⟩, ⟨12, 263, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_3_17 (i : Nat) : Bool := (i == 12)
private def pTbl_g6_3_17 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_94_44, tailRank_94_44)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_17 : Nat → Nat × Nat × Nat × Nat
  | 12 => (555390, 92585655, 33764010, 18251480925)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g6_3_17 : checkProfileCanon true 17 6 3 ivs_g6_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3_17) (ySt := yStLit)
    (pSt := pSt_g6_3_17) (mask := mask_g6_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_3_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_94_44.symm)
    (by
      intro i hi
      simp only [mask_g6_3_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_288_94_44.symm)
    (by decide +kernel)

private def ivs_g9_2_17 : List AQInterval := [⟨8, 252, 3, 2205716, 3787165, 47733820115, 47143393917, 0⟩, ⟨8, 252, 3, 3787166, 3815399, 0, 0, 0⟩, ⟨8, 208, 1, 3815400, 4486000, 247695710568, 247531638408, 0⟩, ⟨8, 208, 1, 4486001, 4550000, 247695710568, 247531638408, 0⟩]
private def mask_g9_2_17 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_2_17 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_41, tailRank_79_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_2_17 : Nat → Nat × Nat × Nat × Nat
  | 8 => (374740, 57204840, 19225720, 10413972940)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g9_2_17 : checkProfileCanon true 17 9 2 ivs_g9_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2_17) (ySt := yStLit)
    (pSt := pSt_g9_2_17) (mask := mask_g9_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_2_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_41.symm)
    (by
      intro i hi
      simp only [mask_g9_2_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_267_79_41.symm)
    (by decide +kernel)

private def ivs_g6_3_18 : List AQInterval := [⟨12, 301, 5, 2348031, 2432792, 16833622885, 15888237257, 0⟩, ⟨12, 300, 5, 2432793, 3248861, 440919181, 0, 0⟩, ⟨12, 300, 4, 3248862, 3262002, 75626172583, 74893181955, 0⟩, ⟨12, 264, 3, 3262003, 4486000, 119632318801, 118830154663, 0⟩, ⟨12, 264, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_3_18 (i : Nat) : Bool := (i == 12)
private def pTbl_g6_3_18 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_94_44, tailRank_94_44)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_18 : Nat → Nat × Nat × Nat × Nat
  | 12 => (553095, 91924695, 33620835, 18061124445)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g6_3_18 : checkProfileCanon true 18 6 3 ivs_g6_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3_18) (ySt := yStLit)
    (pSt := pSt_g6_3_18) (mask := mask_g6_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_3_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_94_44.symm)
    (by
      intro i hi
      simp only [mask_g6_3_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_287_94_44.symm)
    (by decide +kernel)

private def ivs_g9_2_18 : List AQInterval := [⟨8, 255, 3, 2336787, 3982628, 32499447742, 31912045567, 0⟩, ⟨8, 255, 3, 3982629, 4002633, 0, 0, 0⟩, ⟨8, 207, 1, 4002634, 4486000, 236111714616, 235951548936, 0⟩, ⟨8, 207, 1, 4486001, 4550000, 236111714616, 235951548936, 0⟩]
private def mask_g9_2_18 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_2_18 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_41, tailRank_79_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_2_18 : Nat → Nat × Nat × Nat × Nat
  | 8 => (373100, 56766960, 19139620, 10297058980)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g9_2_18 : checkProfileCanon true 18 9 2 ivs_g9_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2_18) (ySt := yStLit)
    (pSt := pSt_g9_2_18) (mask := mask_g9_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_2_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_41.symm)
    (by
      intro i hi
      simp only [mask_g9_2_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_266_79_41.symm)
    (by decide +kernel)

private def ivs_g6_3_19 : List AQInterval := [⟨8, 266, 4, 2479102, 3422314, 52522885238, 51737858066, 0⟩, ⟨8, 266, 4, 3422315, 3553597, 0, 0, 0⟩, ⟨8, 224, 2, 3553598, 4486000, 160126836532, 159707750665, 0⟩, ⟨8, 224, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_3_19 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_3_19 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_40, tailRank_82_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_19 : Nat → Nat × Nat × Nat × Nat
  | 8 => (396675, 60432114, 21095853, 10938212634)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g6_3_19 : checkProfileCanon true 19 6 3 ivs_g6_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3_19) (ySt := yStLit)
    (pSt := pSt_g6_3_19) (mask := mask_g6_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_3_19, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_40.symm)
    (by
      intro i hi
      simp only [mask_g6_3_19, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_265_82_40.symm)
    (by decide +kernel)

private def ivs_g9_2_19 : List AQInterval := [⟨8, 258, 3, 2467858, 4144817, 20395372100, 19810372585, 0⟩, ⟨8, 258, 3, 4144818, 4163044, 0, 0, 0⟩, ⟨8, 208, 1, 4163045, 4486000, 229551714616, 229392851096, 0⟩, ⟨8, 208, 1, 4486001, 4550000, 229551714616, 229392851096, 0⟩]
private def mask_g9_2_19 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_2_19 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_41, tailRank_79_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_2_19 : Nat → Nat × Nat × Nat × Nat
  | 8 => (371460, 56330720, 19053520, 10181019140)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g9_2_19 : checkProfileCanon true 19 9 2 ivs_g9_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2_19) (ySt := yStLit)
    (pSt := pSt_g9_2_19) (mask := mask_g9_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_2_19, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_41.symm)
    (by
      intro i hi
      simp only [mask_g9_2_19, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_265_79_41.symm)
    (by decide +kernel)

private def ivs_g6_3_20 : List AQInterval := [⟨8, 271, 4, 2610173, 3698117, 27125165840, 26345180115, 0⟩, ⟨8, 271, 4, 3698118, 3748704, 0, 0, 0⟩, ⟨8, 225, 2, 3748705, 4486000, 150998883234, 150581609266, 0⟩, ⟨8, 225, 2, 4486001, 4550000, 150998883234, 150581609266, 0⟩]
private def mask_g6_3_20 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_3_20 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_40, tailRank_82_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_20 : Nat → Nat × Nat × Nat × Nat
  | 8 => (394912, 59964919, 20999790, 10814405959)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g6_3_20 : checkProfileCanon true 20 6 3 ivs_g6_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3_20) (ySt := yStLit)
    (pSt := pSt_g6_3_20) (mask := mask_g6_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_3_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_40.symm)
    (by
      intro i hi
      simp only [mask_g6_3_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_264_82_40.symm)
    (by decide +kernel)

private def ivs_g9_2_20 : List AQInterval := [⟨8, 261, 3, 2598929, 4274624, 11111795469, 10528638743, 0⟩, ⟨8, 261, 3, 4274625, 4303772, 0, 0, 0⟩, ⟨8, 208, 1, 4303773, 4486000, 220479716640, 220323457440, 0⟩, ⟨8, 208, 1, 4486001, 4550000, 220479716640, 220323457440, 0⟩]
private def mask_g9_2_20 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_2_20 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_41, tailRank_79_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_2_20 : Nat → Nat × Nat × Nat × Nat
  | 8 => (369820, 55896120, 18967420, 10065850140)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g9_2_20 : checkProfileCanon true 20 9 2 ivs_g9_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2_20) (ySt := yStLit)
    (pSt := pSt_g9_2_20) (mask := mask_g9_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_2_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_41.symm)
    (by
      intro i hi
      simp only [mask_g9_2_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_264_79_41.symm)
    (by decide +kernel)

private def ivs_g6_3_21 : List AQInterval := [⟨8, 275, 4, 2741244, 3869162, 9957562413, 9180984458, 0⟩, ⟨8, 275, 4, 3869163, 3902647, 0, 0, 0⟩, ⟨8, 225, 2, 3902648, 4486000, 132436911731, 132023322315, 0⟩, ⟨8, 225, 2, 4486001, 4550000, 85895471736, 85668700572, 0⟩]
private def mask_g6_3_21 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_3_21 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_40, tailRank_82_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_21 : Nat → Nat × Nat × Nat × Nat
  | 8 => (393149, 59499487, 20903727, 10691531911)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g6_3_21 : checkProfileCanon true 21 6 3 ivs_g6_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3_21) (ySt := yStLit)
    (pSt := pSt_g6_3_21) (mask := mask_g6_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_3_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_40.symm)
    (by
      intro i hi
      simp only [mask_g6_3_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_263_82_40.symm)
    (by decide +kernel)

private def ivs_g9_2_21 : List AQInterval := [⟨8, 264, 3, 2730000, 4384570, 3031710850, 2450158021, 0⟩, ⟨8, 264, 3, 4384571, 4410099, 0, 0, 0⟩, ⟨8, 265, 3, 4410100, 4412832, 871393782, 271150635, 0⟩, ⟨8, 210, 1, 4412833, 4486000, 225503712592, 225344849072, 0⟩, ⟨8, 210, 1, 4486001, 4550000, 225503712592, 225344849072, 0⟩]
private def mask_g9_2_21 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_2_21 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_41, tailRank_79_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_2_21 : Nat → Nat × Nat × Nat × Nat
  | 8 => (368180, 55463160, 18881320, 9951548700)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g9_2_21 : checkProfileCanon true 21 9 2 ivs_g9_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2_21) (ySt := yStLit)
    (pSt := pSt_g9_2_21) (mask := mask_g9_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_2_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_41.symm)
    (by
      intro i hi
      simp only [mask_g9_2_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_263_79_41.symm)
    (by decide +kernel)

private def ivs_g6_3_22 : List AQInterval := [⟨8, 279, 4, 2872315, 3972604, 746843015, 0, 0⟩, ⟨8, 280, 4, 3972605, 3978446, 0, 0, 0⟩, ⟨8, 227, 2, 3978447, 4486000, 137485439352, 137235571125, 0⟩, ⟨8, 227, 2, 4486001, 4550000, 137485439352, 137235571125, 0⟩]
private def mask_g6_3_22 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_3_22 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_40, tailRank_82_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_22 : Nat → Nat × Nat × Nat × Nat
  | 8 => (391386, 59035818, 20807664, 10569586964)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g6_3_22 : checkProfileCanon true 22 6 3 ivs_g6_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3_22) (ySt := yStLit)
    (pSt := pSt_g6_3_22) (mask := mask_g6_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_3_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_40.symm)
    (by
      intro i hi
      simp only [mask_g6_3_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_262_82_40.symm)
    (by decide +kernel)

private def ivs_g9_2_22 : List AQInterval := [⟨8, 268, 3, 2861071, 4312357, 4777774879, 4195875456, 0⟩, ⟨8, 268, 3, 4312358, 4422951, 0, 0, 0⟩, ⟨8, 269, 3, 4422952, 4425425, 992569201, 408668527, 0⟩, ⟨8, 215, 1, 4425426, 4486000, 225870978847, 225578216907, 0⟩, ⟨8, 215, 1, 4486001, 4550000, 225870978847, 225578216907, 0⟩]
private def mask_g9_2_22 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_2_22 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_41, tailRank_79_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_2_22 : Nat → Nat × Nat × Nat × Nat
  | 8 => (366540, 55031840, 18795220, 9838111540)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g9_2_22 : checkProfileCanon true 22 9 2 ivs_g9_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2_22) (ySt := yStLit)
    (pSt := pSt_g9_2_22) (mask := mask_g9_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_2_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_41.symm)
    (by
      intro i hi
      simp only [mask_g9_2_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_262_79_41.symm)
    (by decide +kernel)

private def ivs_g6_3_23 : List AQInterval := [⟨8, 277, 4, 3003386, 3699568, 0, 0, 0⟩, ⟨8, 276, 4, 3699569, 3724160, 0, 0, 0⟩, ⟨8, 271, 3, 3724161, 3760461, 78978992608, 78563380454, 0⟩, ⟨8, 252, 3, 3760462, 4486000, 0, 0, 0⟩, ⟨8, 268, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_3_23 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_3_23 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_40, tailRank_82_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_23 : Nat → Nat × Nat × Nat × Nat
  | 8 => (389623, 58573912, 20711601, 10448567592)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g6_3_23 : checkProfileCanon true 23 6 3 ivs_g6_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3_23) (ySt := yStLit)
    (pSt := pSt_g6_3_23) (mask := mask_g6_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_3_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_40.symm)
    (by
      intro i hi
      simp only [mask_g6_3_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_261_82_40.symm)
    (by decide +kernel)

private def ivs_g9_2_23 : List AQInterval := [⟨8, 265, 3, 2992142, 4111437, 0, 0, 0⟩, ⟨8, 264, 3, 4111438, 4142971, 0, 0, 0⟩, ⟨8, 253, 2, 4142972, 4167294, 96769342366, 96489052823, 0⟩, ⟨8, 229, 2, 4167295, 4486000, 27927455544, 27705762804, 0⟩, ⟨8, 229, 2, 4486001, 4550000, 27927455544, 27705762804, 0⟩]
private def mask_g9_2_23 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_2_23 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_41, tailRank_79_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_2_23 : Nat → Nat × Nat × Nat × Nat
  | 8 => (364900, 54602160, 18709120, 9725535380)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g9_2_23 : checkProfileCanon true 23 9 2 ivs_g9_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2_23) (ySt := yStLit)
    (pSt := pSt_g9_2_23) (mask := mask_g9_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_2_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_41.symm)
    (by
      intro i hi
      simp only [mask_g9_2_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_261_79_41.symm)
    (by decide +kernel)

private def ivs_g6_3_24 : List AQInterval := [⟨13, 297, 4, 3134457, 4247844, 16854204774, 15945628144, 0⟩, ⟨13, 297, 4, 4247845, 4297637, 867223705, 0, 0⟩, ⟨13, 298, 4, 4297638, 4302101, 867223705, 0, 0⟩, ⟨13, 243, 2, 4302102, 4486000, 330527335776, 330230833944, 0⟩, ⟨13, 243, 2, 4486001, 4550000, 330527335776, 330230833944, 0⟩]
private def mask_g6_3_24 (i : Nat) : Bool := (i == 13)
private def pTbl_g6_3_24 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_87_40, tailRank_87_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_24 : Nat → Nat × Nat × Nat × Nat
  | 13 => (459528, 73082992, 25846236, 13786931912)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g6_3_24 : checkProfileCanon true 24 6 3 ivs_g6_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3_24) (ySt := yStLit)
    (pSt := pSt_g6_3_24) (mask := mask_g6_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_3_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_87_40.symm)
    (by
      intro i hi
      simp only [mask_g6_3_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_276_87_40.symm)
    (by decide +kernel)

private def ivs_g9_2_24 : List AQInterval := [⟨13, 273, 3, 3123213, 4486000, 0, 0, 0⟩, ⟨13, 283, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_2_24 (i : Nat) : Bool := (i == 13)
private def pTbl_g9_2_24 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_2_24 : Nat → Nat × Nat × Nat × Nat
  | 13 => (434280, 68765774, 23672873, 12953955322)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g9_2_24 : checkProfileCanon true 24 9 2 ivs_g9_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2_24) (ySt := yStLit)
    (pSt := pSt_g9_2_24) (mask := mask_g9_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_2_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_41.symm)
    (by
      intro i hi
      simp only [mask_g9_2_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_276_84_41.symm)
    (by decide +kernel)

private def ivs_g6_3_25 : List AQInterval := [⟨13, 301, 4, 3265528, 4286049, 6057292847, 5149787810, 0⟩, ⟨13, 301, 4, 4286050, 4314572, 0, 0, 0⟩, ⟨13, 302, 4, 4314573, 4323279, 0, 0, 0⟩, ⟨13, 245, 2, 4323280, 4486000, 341855326800, 341554137192, 0⟩, ⟨13, 245, 2, 4486001, 4550000, 341855326800, 341554137192, 0⟩]
private def mask_g6_3_25 (i : Nat) : Bool := (i == 13)
private def pTbl_g6_3_25 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_87_40, tailRank_87_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_25 : Nat → Nat × Nat × Nat × Nat
  | 13 => (457560, 72539824, 25732748, 13637017544)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g6_3_25 : checkProfileCanon true 25 6 3 ivs_g6_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3_25) (ySt := yStLit)
    (pSt := pSt_g6_3_25) (mask := mask_g6_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_3_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_87_40.symm)
    (by
      intro i hi
      simp only [mask_g6_3_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_275_87_40.symm)
    (by decide +kernel)

private def ivs_g9_2_25 : List AQInterval := [⟨13, 274, 3, 3254284, 4486000, 0, 0, 0⟩, ⟨13, 283, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_2_25 (i : Nat) : Bool := (i == 13)
private def pTbl_g9_2_25 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_2_25 : Nat → Nat × Nat × Nat × Nat
  | 13 => (432432, 68255726, 23569714, 12813182074)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g9_2_25 : checkProfileCanon true 25 9 2 ivs_g9_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2_25) (ySt := yStLit)
    (pSt := pSt_g9_2_25) (mask := mask_g9_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_2_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_41.symm)
    (by
      intro i hi
      simp only [mask_g9_2_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_275_84_41.symm)
    (by decide +kernel)

private def ivs_g6_3_26 : List AQInterval := [⟨0, 169, 2, 3396599, 4317067, 11218583743, 11110782080, 0⟩, ⟨0, 170, 2, 4317068, 4413780, 0, 0, 0⟩, ⟨0, 144, 1, 4413781, 4486000, 74651919556, 74612574077, 0⟩, ⟨0, 144, 1, 4486001, 4550000, 74651919556, 74612574077, 0⟩]
private def mask_g6_3_26 (i : Nat) : Bool := (i == 0)
private def pTbl_g6_3_26 : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_52_22, tailRank_52_22)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_26 : Nat → Nat × Nat × Nat × Nat
  | 0 => (91977, 8233724, 3053641, 870300634)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g6_3_26 : checkProfileCanon true 26 6 3 ivs_g6_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3_26) (ySt := yStLit)
    (pSt := pSt_g6_3_26) (mask := mask_g6_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_3_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_52_22.symm)
    (by
      intro i hi
      simp only [mask_g6_3_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_154_52_22.symm)
    (by decide +kernel)

private def ivs_g9_2_26 : List AQInterval := [⟨13, 276, 3, 3385355, 4477046, 0, 0, 0⟩, ⟨2, 192, 2, 4477047, 4486000, 0, 0, 0⟩, ⟨2, 198, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_2_26 (i : Nat) : Bool := (i == 2) || (i == 13)
private def pTbl_g9_2_26 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_62_29, tailRank_62_29)
  | 13 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_2_26 : Nat → Nat × Nat × Nat × Nat
  | 2 => (157080, 16798805, 6280320, 2120360105)
  | 13 => (430584, 67747526, 23466555, 12673427074)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g9_2_26 : checkProfileCanon true 26 9 2 ivs_g9_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2_26) (ySt := yStLit)
    (pSt := pSt_g9_2_26) (mask := mask_g9_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_2_26, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_62_29.symm
      · exact rank_eq_84_41.symm)
    (by
      intro i hi
      simp only [mask_g9_2_26, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_184_62_29.symm
      · exact groupStats_274_84_41.symm)
    (by decide +kernel)

private def ivs_g6_3_27 : List AQInterval := [⟨0, 171, 2, 3527670, 4486000, 0, 0, 0⟩, ⟨0, 176, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_3_27 (i : Nat) : Bool := (i == 0)
private def pTbl_g6_3_27 : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_52_22, tailRank_52_22)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_27 : Nat → Nat × Nat × Nat × Nat
  | 0 => (91264, 8123922, 3029284, 853391126)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g6_3_27 : checkProfileCanon true 27 6 3 ivs_g6_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3_27) (ySt := yStLit)
    (pSt := pSt_g6_3_27) (mask := mask_g6_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_3_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_52_22.symm)
    (by
      intro i hi
      simp only [mask_g6_3_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_153_52_22.symm)
    (by decide +kernel)

private def ivs_g9_2_27 : List AQInterval := [⟨2, 193, 2, 3516426, 4486000, 7490963441, 7307396653, 0⟩, ⟨2, 193, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_2_27 (i : Nat) : Bool := (i == 2)
private def pTbl_g9_2_27 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_62_29, tailRank_62_29)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_2_27 : Nat → Nat × Nat × Nat × Nat
  | 2 => (156060, 16611125, 6238405, 2085826985)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g9_2_27 : checkProfileCanon true 27 9 2 ivs_g9_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2_27) (ySt := yStLit)
    (pSt := pSt_g9_2_27) (mask := mask_g9_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_2_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_62_29.symm)
    (by
      intro i hi
      simp only [mask_g9_2_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_183_62_29.symm)
    (by decide +kernel)

private def ivs_g6_3_28 : List AQInterval := [⟨0, 172, 2, 3658741, 4486000, 0, 0, 0⟩, ⟨0, 176, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_3_28 (i : Nat) : Bool := (i == 0)
private def pTbl_g6_3_28 : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_52_22, tailRank_52_22)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_28 : Nat → Nat × Nat × Nat × Nat
  | 0 => (90551, 8014833, 3004927, 836700509)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g6_3_28 : checkProfileCanon true 28 6 3 ivs_g6_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3_28) (ySt := yStLit)
    (pSt := pSt_g6_3_28) (mask := mask_g6_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_3_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_52_22.symm)
    (by
      intro i hi
      simp only [mask_g6_3_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_152_52_22.symm)
    (by decide +kernel)

private def ivs_g9_2_28 : List AQInterval := [⟨2, 194, 2, 3647497, 4486000, 0, 0, 0⟩, ⟨2, 198, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_2_28 (i : Nat) : Bool := (i == 2)
private def pTbl_g9_2_28 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_62_29, tailRank_62_29)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_2_28 : Nat → Nat × Nat × Nat × Nat
  | 2 => (155040, 16424465, 6196490, 2051668205)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g9_2_28 : checkProfileCanon true 28 9 2 ivs_g9_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2_28) (ySt := yStLit)
    (pSt := pSt_g9_2_28) (mask := mask_g9_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_2_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_62_29.symm)
    (by
      intro i hi
      simp only [mask_g9_2_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_182_62_29.symm)
    (by decide +kernel)

private def ivs_g6_3_29 : List AQInterval := [⟨0, 174, 2, 3789812, 4486000, 0, 0, 0⟩, ⟨0, 177, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_3_29 (i : Nat) : Bool := (i == 0)
private def pTbl_g6_3_29 : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_52_22, tailRank_52_22)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_29 : Nat → Nat × Nat × Nat × Nat
  | 0 => (89838, 7906457, 2980570, 820227357)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g6_3_29 : checkProfileCanon true 29 6 3 ivs_g6_3_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3_29) (ySt := yStLit)
    (pSt := pSt_g6_3_29) (mask := mask_g6_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_3_29, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_52_22.symm)
    (by
      intro i hi
      simp only [mask_g6_3_29, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_151_52_22.symm)
    (by decide +kernel)

private def ivs_g9_2_29 : List AQInterval := [⟨2, 195, 2, 3778568, 4486000, 0, 0, 0⟩, ⟨2, 198, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_2_29 (i : Nat) : Bool := (i == 2)
private def pTbl_g9_2_29 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_62_29, tailRank_62_29)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_2_29 : Nat → Nat × Nat × Nat × Nat
  | 2 => (154020, 16238825, 6154575, 2017881725)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g9_2_29 : checkProfileCanon true 29 9 2 ivs_g9_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2_29) (ySt := yStLit)
    (pSt := pSt_g9_2_29) (mask := mask_g9_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_2_29, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_62_29.symm)
    (by
      intro i hi
      simp only [mask_g9_2_29, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_181_62_29.symm)
    (by decide +kernel)

private def ivs_g6_3_3 : List AQInterval := [⟨8, 230, 7, 381966, 731019, 0, 0, 0⟩, ⟨8, 230, 6, 731020, 741697, 0, 0, 0⟩, ⟨8, 237, 6, 741698, 1581354, 20668600130, 19502595344, 0⟩, ⟨8, 238, 6, 1581355, 1589235, 0, 0, 0⟩, ⟨8, 180, 0, 1589236, 4486000, 461906000000, 461814311659, 0⟩, ⟨8, 180, 0, 4486001, 4550000, 461906000000, 461814311659, 0⟩]
private def mask_g6_3_3 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_3_3 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_40, tailRank_82_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_3 : Nat → Nat × Nat × Nat × Nat
  | 8 => (424883, 68147002, 22632861, 13048833922)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g6_3_3 : checkProfileCanon true 3 6 3 ivs_g6_3_3 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3_3) (ySt := yStLit)
    (pSt := pSt_g6_3_3) (mask := mask_g6_3_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_3_3, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_40.symm)
    (by
      intro i hi
      simp only [mask_g6_3_3, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_281_82_40.symm)
    (by decide +kernel)

private def ivs_g6_3_30 : List AQInterval := [⟨8, 263, 3, 3920883, 4486000, 42771058850, 42388932058, 0⟩, ⟨8, 263, 3, 4486001, 4550000, 42771058850, 42388932058, 0⟩]
private def mask_g6_3_30 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_3_30 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_40, tailRank_82_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_30 : Nat → Nat × Nat × Nat × Nat
  | 8 => (377282, 55389934, 20039160, 9627051904)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g6_3_30 : checkProfileCanon true 30 6 3 ivs_g6_3_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3_30) (ySt := yStLit)
    (pSt := pSt_g6_3_30) (mask := mask_g6_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_3_30, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_40.symm)
    (by
      intro i hi
      simp only [mask_g6_3_30, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_254_82_40.symm)
    (by decide +kernel)

private def ivs_g9_2_30 : List AQInterval := [⟨2, 197, 2, 3909639, 4486000, 0, 0, 0⟩, ⟨2, 200, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_2_30 (i : Nat) : Bool := (i == 2)
private def pTbl_g9_2_30 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_62_29, tailRank_62_29)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_2_30 : Nat → Nat × Nat × Nat × Nat
  | 2 => (153000, 16054205, 6112660, 1984465505)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g9_2_30 : checkProfileCanon true 30 9 2 ivs_g9_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2_30) (ySt := yStLit)
    (pSt := pSt_g9_2_30) (mask := mask_g9_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_2_30, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_62_29.symm)
    (by
      intro i hi
      simp only [mask_g9_2_30, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_180_62_29.symm)
    (by decide +kernel)

private def ivs_g6_3_31 : List AQInterval := [⟨8, 263, 3, 4051954, 4486000, 15336551344, 14555198822, 0⟩, ⟨8, 263, 3, 4486001, 4550000, 15336551344, 14555198822, 0⟩]
private def mask_g6_3_31 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_3_31 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_40, tailRank_82_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_31 : Nat → Nat × Nat × Nat × Nat
  | 8 => (375519, 54942132, 19943097, 9513310196)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g6_3_31 : checkProfileCanon true 31 6 3 ivs_g6_3_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3_31) (ySt := yStLit)
    (pSt := pSt_g6_3_31) (mask := mask_g6_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_3_31, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_40.symm)
    (by
      intro i hi
      simp only [mask_g6_3_31, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_253_82_40.symm)
    (by decide +kernel)

private def ivs_g9_2_31 : List AQInterval := [⟨12, 283, 3, 4040710, 4486000, 0, 0, 0⟩, ⟨12, 295, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_2_31 (i : Nat) : Bool := (i == 12)
private def pTbl_g9_2_31 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_91_45, tailRank_91_45)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_2_31 : Nat → Nat × Nat × Nat × Nat
  | 12 => (496179, 78875165, 29239969, 14805251685)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g9_2_31 : checkProfileCanon true 31 9 2 ivs_g9_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2_31) (ySt := yStLit)
    (pSt := pSt_g9_2_31) (mask := mask_g9_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_2_31, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_91_45.symm)
    (by
      intro i hi
      simp only [mask_g9_2_31, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_274_91_45.symm)
    (by decide +kernel)

private def ivs_g6_3_32 : List AQInterval := [⟨8, 264, 3, 4183025, 4486000, 1029884965, 644974391, 0⟩, ⟨8, 264, 3, 4486001, 4550000, 1029884965, 644974391, 0⟩]
private def mask_g6_3_32 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_3_32 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_40, tailRank_82_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_32 : Nat → Nat × Nat × Nat × Nat
  | 8 => (373756, 54496093, 19847034, 9400462329)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g6_3_32 : checkProfileCanon true 32 6 3 ivs_g6_3_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3_32) (ySt := yStLit)
    (pSt := pSt_g6_3_32) (mask := mask_g6_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_3_32, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_40.symm)
    (by
      intro i hi
      simp only [mask_g6_3_32, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_252_82_40.symm)
    (by decide +kernel)

private def ivs_g9_2_32 : List AQInterval := [⟨12, 288, 3, 4171781, 4486000, 0, 0, 0⟩, ⟨12, 297, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_2_32 (i : Nat) : Bool := (i == 12)
private def pTbl_g9_2_32 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_91_45, tailRank_91_45)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_2_32 : Nat → Nat × Nat × Nat × Nat
  | 12 => (494017, 78282777, 29109168, 14642937373)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g9_2_32 : checkProfileCanon true 32 9 2 ivs_g9_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2_32) (ySt := yStLit)
    (pSt := pSt_g9_2_32) (mask := mask_g9_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_2_32, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_91_45.symm)
    (by
      intro i hi
      simp only [mask_g9_2_32, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_273_91_45.symm)
    (by decide +kernel)

private def ivs_g6_3_4 : List AQInterval := [⟨8, 237, 6, 513037, 1349010, 67523803836, 66348498292, 0⟩, ⟨8, 237, 6, 1349011, 1419537, 0, 0, 0⟩, ⟨8, 211, 2, 1419538, 3856693, 306866158492, 306417944870, 0⟩, ⟨8, 211, 2, 3856694, 3873732, 0, 0, 0⟩, ⟨8, 174, 0, 3873733, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_3_4 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_3_4 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_40, tailRank_82_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_4 : Nat → Nat × Nat × Nat × Nat
  | 8 => (423120, 67651599, 22536798, 12909625679)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g6_3_4 : checkProfileCanon true 4 6 3 ivs_g6_3_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3_4) (ySt := yStLit)
    (pSt := pSt_g6_3_4) (mask := mask_g6_3_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_3_4, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_40.symm)
    (by
      intro i hi
      simp only [mask_g6_3_4, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_280_82_40.symm)
    (by decide +kernel)

private def ivs_g6_3_5 : List AQInterval := [⟨8, 243, 6, 644108, 1573104, 36952609827, 35783372665, 0⟩, ⟨8, 243, 6, 1573105, 1594828, 0, 0, 0⟩, ⟨8, 214, 2, 1594829, 4188700, 288724034365, 288279421955, 0⟩, ⟨8, 214, 2, 4188701, 4198469, 0, 0, 0⟩, ⟨8, 174, 0, 4198470, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_3_5 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_3_5 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_40, tailRank_82_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_5 : Nat → Nat × Nat × Nat × Nat
  | 8 => (421357, 67157959, 22440735, 12771406479)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g6_3_5 : checkProfileCanon true 5 6 3 ivs_g6_3_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3_5) (ySt := yStLit)
    (pSt := pSt_g6_3_5) (mask := mask_g6_3_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_3_5, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_40.symm)
    (by
      intro i hi
      simp only [mask_g6_3_5, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_279_82_40.symm)
    (by decide +kernel)

private def ivs_g6_3_6 : List AQInterval := [⟨8, 247, 6, 775179, 1725811, 7050592639, 5887291027, 0⟩, ⟨8, 247, 6, 1725812, 1733024, 0, 0, 0⟩, ⟨8, 215, 2, 1733025, 4216714, 283174986608, 282731475684, 0⟩, ⟨8, 215, 2, 4216715, 4231514, 0, 0, 0⟩, ⟨8, 174, 0, 4231515, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_3_6 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_3_6 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_40, tailRank_82_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_6 : Nat → Nat × Nat × Nat × Nat
  | 8 => (419594, 66666082, 22344672, 12634172796)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g6_3_6 : checkProfileCanon true 6 6 3 ivs_g6_3_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3_6) (ySt := yStLit)
    (pSt := pSt_g6_3_6) (mask := mask_g6_3_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_3_6, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_40.symm)
    (by
      intro i hi
      simp only [mask_g6_3_6, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_278_82_40.symm)
    (by decide +kernel)

private def ivs_g6_3_7 : List AQInterval := [⟨8, 250, 6, 906250, 1678100, 0, 0, 0⟩, ⟨8, 249, 6, 1678101, 1688044, 0, 0, 0⟩, ⟨8, 250, 5, 1688045, 1700101, 0, 0, 0⟩, ⟨8, 242, 4, 1700102, 2895328, 84885395074, 84093943944, 0⟩, ⟨8, 242, 4, 2895329, 2901098, 0, 0, 0⟩, ⟨8, 174, 0, 2901099, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_3_7 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_3_7 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_40, tailRank_82_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_7 : Nat → Nat × Nat × Nat × Nat
  | 8 => (417831, 66175968, 22248609, 12497921104)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g6_3_7 : checkProfileCanon true 7 6 3 ivs_g6_3_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3_7) (ySt := yStLit)
    (pSt := pSt_g6_3_7) (mask := mask_g6_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_3_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_40.symm)
    (by
      intro i hi
      simp only [mask_g6_3_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_277_82_40.symm)
    (by decide +kernel)

private def ivs_g9_2_7 : List AQInterval := [⟨8, 246, 4, 895006, 2378019, 2945534681, 2170348613, 0⟩, ⟨8, 246, 4, 2378020, 2398925, 0, 0, 0⟩, ⟨8, 192, 0, 2398926, 4486000, 457560000000, 457469174340, 0⟩, ⟨8, 192, 0, 4486001, 4550000, 457560000000, 457469174340, 0⟩]
private def mask_g9_2_7 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_2_7 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_41, tailRank_79_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_2_7 : Nat → Nat × Nat × Nat × Nat
  | 8 => (391140, 61673840, 20086720, 11631910740)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g9_2_7 : checkProfileCanon true 7 9 2 ivs_g9_2_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2_7) (ySt := yStLit)
    (pSt := pSt_g9_2_7) (mask := mask_g9_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_2_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_41.symm)
    (by
      intro i hi
      simp only [mask_g9_2_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_277_79_41.symm)
    (by decide +kernel)

private def ivs_g6_3_8 : List AQInterval := [⟨8, 248, 6, 1037321, 1299128, 0, 0, 0⟩, ⟨8, 245, 5, 1299129, 1312947, 55952340941, 55282587649, 0⟩, ⟨8, 245, 5, 1312948, 2181957, 47502217036, 46524536122, 0⟩, ⟨8, 246, 5, 2181958, 2197025, 0, 0, 0⟩, ⟨8, 187, 0, 2197026, 4486000, 472484000000, 472390211926, 0⟩, ⟨8, 187, 0, 4486001, 4550000, 472484000000, 472390211926, 0⟩]
private def mask_g6_3_8 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_3_8 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_40, tailRank_82_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_8 : Nat → Nat × Nat × Nat × Nat
  | 8 => (416068, 65687617, 22152546, 12362647877)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g6_3_8 : checkProfileCanon true 8 6 3 ivs_g6_3_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3_8) (ySt := yStLit)
    (pSt := pSt_g6_3_8) (mask := mask_g6_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_3_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_40.symm)
    (by
      intro i hi
      simp only [mask_g6_3_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_276_82_40.symm)
    (by decide +kernel)

private def ivs_g9_2_8 : List AQInterval := [⟨8, 245, 4, 1026077, 2245674, 0, 0, 0⟩, ⟨8, 244, 4, 2245675, 2246367, 0, 0, 0⟩, ⟨8, 245, 3, 2246368, 2259093, 0, 0, 0⟩, ⟨8, 222, 2, 2259094, 4486000, 145663810096, 145247595140, 0⟩, ⟨8, 222, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_2_8 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_2_8 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_41, tailRank_79_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_2_8 : Nat → Nat × Nat × Nat × Nat
  | 8 => (389500, 61219560, 20000620, 11506075180)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g9_2_8 : checkProfileCanon true 8 9 2 ivs_g9_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2_8) (ySt := yStLit)
    (pSt := pSt_g9_2_8) (mask := mask_g9_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_2_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_41.symm)
    (by
      intro i hi
      simp only [mask_g9_2_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_276_79_41.symm)
    (by decide +kernel)

private def ivs_g6_3_9 : List AQInterval := [⟨13, 269, 6, 1168392, 1893853, 0, 0, 0⟩, ⟨13, 269, 5, 1893854, 1904250, 0, 0, 0⟩, ⟨13, 257, 4, 1904251, 2941615, 239940283146, 239009565222, 0⟩, ⟨13, 257, 4, 2941616, 2952875, 0, 0, 0⟩, ⟨13, 186, 0, 2952876, 4486000, 0, 0, 0⟩, ⟨13, 186, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_3_9 (i : Nat) : Bool := (i == 13)
private def pTbl_g6_3_9 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_87_40, tailRank_87_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_9 : Nat → Nat × Nat × Nat × Nat
  | 13 => (489048, 81466672, 27548556, 16168448072)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g6_3_9 : checkProfileCanon true 9 6 3 ivs_g6_3_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3_9) (ySt := yStLit)
    (pSt := pSt_g6_3_9) (mask := mask_g6_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_3_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_87_40.symm)
    (by
      intro i hi
      simp only [mask_g6_3_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_291_87_40.symm)
    (by decide +kernel)

private def ivs_g9_2_9 : List AQInterval := [⟨8, 239, 4, 1157148, 1930058, 0, 0, 0⟩, ⟨8, 239, 3, 1930059, 1951652, 82063004556, 81651523584, 0⟩, ⟨8, 241, 3, 1951653, 3649406, 48249733782, 47659205175, 0⟩, ⟨8, 241, 3, 3649407, 3658645, 0, 0, 0⟩, ⟨8, 174, 0, 3658646, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_2_9 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_2_9 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_41, tailRank_79_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_2_9 : Nat → Nat × Nat × Nat × Nat
  | 8 => (387860, 60766920, 19914520, 11381146540)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g9_2_9 : checkProfileCanon true 9 9 2 ivs_g9_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2_9) (ySt := yStLit)
    (pSt := pSt_g9_2_9) (mask := mask_g9_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_2_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_41.symm)
    (by
      intro i hi
      simp only [mask_g9_2_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_275_79_41.symm)
    (by decide +kernel)

private def ivs_g6_3_33 : List AQInterval := [⟨8, 275, 3, 4314096, 4550000, 6171040680, 5788965498, 0⟩]
private def mask_g6_3_33 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_3_33 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_40, tailRank_82_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_33 : Nat → Nat × Nat × Nat × Nat
  | 8 => (371993, 54051817, 19750971, 9288504777)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g6_3_33 : checkProfileCanon true 33 6 3 ivs_g6_3_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3_33) (ySt := yStLit)
    (pSt := pSt_g6_3_33) (mask := mask_g6_3_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_3_33, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_40.symm)
    (by
      intro i hi
      simp only [mask_g6_3_33, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_251_82_40.symm)
    (by decide +kernel)

private def ivs_g9_2_33 : List AQInterval := [⟨12, 299, 3, 4302852, 4550000, 0, 0, 0⟩]
private def mask_g9_2_33 (i : Nat) : Bool := (i == 12)
private def pTbl_g9_2_33 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_91_45, tailRank_91_45)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_2_33 : Nat → Nat × Nat × Nat × Nat
  | 12 => (491855, 77692551, 28978367, 14481805675)
  | _ => (0, 0, 0, 0)
theorem standard_H7_g9_2_33 : checkProfileCanon true 33 9 2 ivs_g9_2_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2_33) (ySt := yStLit)
    (pSt := pSt_g9_2_33) (mask := mask_g9_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_2_33, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_91_45.symm)
    (by
      intro i hi
      simp only [mask_g9_2_33, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_272_91_45.symm)
    (by decide +kernel)

theorem groupHi_9_2_ok (d : Nat) (hd1 : 7 ≤ d) (hd2 : d ≤ 33) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 9 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => exact ⟨ivs_g9_2_7, standard_H7_g9_2_7⟩
  | 8 => exact ⟨ivs_g9_2_8, standard_H7_g9_2_8⟩
  | 9 => exact ⟨ivs_g9_2_9, standard_H7_g9_2_9⟩
  | 10 => exact ⟨ivs_g9_2_10, standard_H7_g9_2_10⟩
  | 11 => exact ⟨ivs_g9_2_11, standard_H7_g9_2_11⟩
  | 12 => exact ⟨ivs_g9_2_12, standard_H7_g9_2_12⟩
  | 13 => exact ⟨ivs_g9_2_13, standard_H7_g9_2_13⟩
  | 14 => exact ⟨ivs_g9_2_14, standard_H7_g9_2_14⟩
  | 15 => exact ⟨ivs_g9_2_15, standard_H7_g9_2_15⟩
  | 16 => exact ⟨ivs_g9_2_16, standard_H7_g9_2_16⟩
  | 17 => exact ⟨ivs_g9_2_17, standard_H7_g9_2_17⟩
  | 18 => exact ⟨ivs_g9_2_18, standard_H7_g9_2_18⟩
  | 19 => exact ⟨ivs_g9_2_19, standard_H7_g9_2_19⟩
  | 20 => exact ⟨ivs_g9_2_20, standard_H7_g9_2_20⟩
  | 21 => exact ⟨ivs_g9_2_21, standard_H7_g9_2_21⟩
  | 22 => exact ⟨ivs_g9_2_22, standard_H7_g9_2_22⟩
  | 23 => exact ⟨ivs_g9_2_23, standard_H7_g9_2_23⟩
  | 24 => exact ⟨ivs_g9_2_24, standard_H7_g9_2_24⟩
  | 25 => exact ⟨ivs_g9_2_25, standard_H7_g9_2_25⟩
  | 26 => exact ⟨ivs_g9_2_26, standard_H7_g9_2_26⟩
  | 27 => exact ⟨ivs_g9_2_27, standard_H7_g9_2_27⟩
  | 28 => exact ⟨ivs_g9_2_28, standard_H7_g9_2_28⟩
  | 29 => exact ⟨ivs_g9_2_29, standard_H7_g9_2_29⟩
  | 30 => exact ⟨ivs_g9_2_30, standard_H7_g9_2_30⟩
  | 31 => exact ⟨ivs_g9_2_31, standard_H7_g9_2_31⟩
  | 32 => exact ⟨ivs_g9_2_32, standard_H7_g9_2_32⟩
  | 33 => exact ⟨ivs_g9_2_33, standard_H7_g9_2_33⟩
  | _ + 34 => omega

theorem groupHi_6_3_ok (d : Nat) (hd1 : 3 ≤ d) (hd2 : d ≤ 33) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 6 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => exact ⟨ivs_g6_3_3, standard_H7_g6_3_3⟩
  | 4 => exact ⟨ivs_g6_3_4, standard_H7_g6_3_4⟩
  | 5 => exact ⟨ivs_g6_3_5, standard_H7_g6_3_5⟩
  | 6 => exact ⟨ivs_g6_3_6, standard_H7_g6_3_6⟩
  | 7 => exact ⟨ivs_g6_3_7, standard_H7_g6_3_7⟩
  | 8 => exact ⟨ivs_g6_3_8, standard_H7_g6_3_8⟩
  | 9 => exact ⟨ivs_g6_3_9, standard_H7_g6_3_9⟩
  | 10 => exact ⟨ivs_g6_3_10, standard_H7_g6_3_10⟩
  | 11 => exact ⟨ivs_g6_3_11, standard_H7_g6_3_11⟩
  | 12 => exact ⟨ivs_g6_3_12, standard_H7_g6_3_12⟩
  | 13 => exact ⟨ivs_g6_3_13, standard_H7_g6_3_13⟩
  | 14 => exact ⟨ivs_g6_3_14, standard_H7_g6_3_14⟩
  | 15 => exact ⟨ivs_g6_3_15, standard_H7_g6_3_15⟩
  | 16 => exact ⟨ivs_g6_3_16, standard_H7_g6_3_16⟩
  | 17 => exact ⟨ivs_g6_3_17, standard_H7_g6_3_17⟩
  | 18 => exact ⟨ivs_g6_3_18, standard_H7_g6_3_18⟩
  | 19 => exact ⟨ivs_g6_3_19, standard_H7_g6_3_19⟩
  | 20 => exact ⟨ivs_g6_3_20, standard_H7_g6_3_20⟩
  | 21 => exact ⟨ivs_g6_3_21, standard_H7_g6_3_21⟩
  | 22 => exact ⟨ivs_g6_3_22, standard_H7_g6_3_22⟩
  | 23 => exact ⟨ivs_g6_3_23, standard_H7_g6_3_23⟩
  | 24 => exact ⟨ivs_g6_3_24, standard_H7_g6_3_24⟩
  | 25 => exact ⟨ivs_g6_3_25, standard_H7_g6_3_25⟩
  | 26 => exact ⟨ivs_g6_3_26, standard_H7_g6_3_26⟩
  | 27 => exact ⟨ivs_g6_3_27, standard_H7_g6_3_27⟩
  | 28 => exact ⟨ivs_g6_3_28, standard_H7_g6_3_28⟩
  | 29 => exact ⟨ivs_g6_3_29, standard_H7_g6_3_29⟩
  | 30 => exact ⟨ivs_g6_3_30, standard_H7_g6_3_30⟩
  | 31 => exact ⟨ivs_g6_3_31, standard_H7_g6_3_31⟩
  | 32 => exact ⟨ivs_g6_3_32, standard_H7_g6_3_32⟩
  | 33 => exact ⟨ivs_g6_3_33, standard_H7_g6_3_33⟩
  | _ + 34 => omega

end Koala7000.Anchor25QCert
