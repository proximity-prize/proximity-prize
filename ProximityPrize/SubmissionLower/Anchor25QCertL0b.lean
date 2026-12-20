import ProximityPrize.SubmissionLower.Anchor25QCertBanks
import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup9

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

private def ivs_g2_1_b_10 : List AQInterval := [⟨8, 286, 11, 1313308, 1405752, 3686438354, 2271732427, 0⟩, ⟨8, 287, 11, 1405753, 1422015, 5518416272, 4094580139, 0⟩, ⟨8, 288, 11, 1422016, 1429458, 5486080658, 3514619649, 0⟩, ⟨8, 285, 10, 1429459, 1552640, 24860111159, 22918672979, 0⟩, ⟨8, 285, 10, 1552641, 1563155, 7806832599, 6547824117, 0⟩, ⟨8, 286, 10, 1563156, 1571878, 7803213388, 6113081936, 0⟩, ⟨8, 296, 10, 1571879, 1748198, 24034421838, 22093147557, 0⟩, ⟨8, 296, 10, 1748199, 1759487, 0, 0, 0⟩, ⟨8, 285, 8, 1759488, 2008775, 64471958450, 62909958008, 0⟩, ⟨8, 285, 8, 2008776, 2025747, 0, 0, 0⟩, ⟨8, 224, 2, 2025748, 3852991, 428751529015, 428279121147, 0⟩, ⟨8, 224, 2, 3852992, 3930000, 416392695534, 415912850735, 0⟩]
private def mask_g2_1_b_10 (i : Nat) : Bool := (i == 8)
private def pTbl_g2_1_b_10 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_86_42, tailRank_86_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_b_10 : Nat → Nat × Nat × Nat × Nat
  | 8 => (448920, 70841640, 25033912, 13264863600)
  | _ => (0, 0, 0, 0)
theorem standard_L0b_g2_1_b_10 : checkProfileCanon false 10 2 1 ivs_g2_1_b_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b_10) (ySt := yStLit)
    (pSt := pSt_g2_1_b_10) (mask := mask_g2_1_b_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_b_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_42.symm)
    (by
      intro i hi
      simp only [mask_g2_1_b_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_274_86_42.symm)
    (by decide +kernel)

private def ivs_g2_1_b_11 : List AQInterval := [⟨2, 221, 8, 1444379, 1604618, 0, 0, 0⟩, ⟨2, 222, 8, 1604619, 1623608, 0, 0, 0⟩, ⟨2, 223, 8, 1623609, 1629475, 0, 0, 0⟩, ⟨2, 219, 7, 1629476, 1859301, 0, 0, 0⟩, ⟨2, 220, 7, 1859302, 1865938, 0, 0, 0⟩, ⟨2, 218, 6, 1865939, 2174341, 35353166463, 34801187732, 0⟩, ⟨2, 218, 6, 2174342, 2184253, 0, 0, 0⟩, ⟨2, 176, 2, 2184254, 3599462, 313764617763, 313550653315, 0⟩, ⟨2, 176, 2, 3599463, 3653958, 0, 0, 0⟩, ⟨2, 123, 0, 3653959, 3930000, 0, 0, 0⟩]
private def mask_g2_1_b_11 (i : Nat) : Bool := (i == 2)
private def pTbl_g2_1_b_11 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_69_30, tailRank_69_30)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_b_11 : Nat → Nat × Nat × Nat × Nat
  | 2 => (205220, 23827220, 9073080, 3256675240)
  | _ => (0, 0, 0, 0)
theorem standard_L0b_g2_1_b_11 : checkProfileCanon false 11 2 1 ivs_g2_1_b_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b_11) (ySt := yStLit)
    (pSt := pSt_g2_1_b_11) (mask := mask_g2_1_b_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_b_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_69_30.symm)
    (by
      intro i hi
      simp only [mask_g2_1_b_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_199_69_30.symm)
    (by decide +kernel)

private def ivs_g2_1_b_12 : List AQInterval := [⟨8, 293, 10, 1575450, 1650259, 20573181484, 18632594260, 0⟩, ⟨8, 294, 10, 1650260, 1675287, 0, 0, 0⟩, ⟨8, 290, 9, 1675288, 1832034, 31263747620, 29514688663, 0⟩, ⟨8, 290, 9, 1832035, 1838511, 0, 0, 0⟩, ⟨8, 291, 9, 1838512, 1841860, 29103604223, 27344428559, 0⟩, ⟨8, 301, 9, 1841861, 2069911, 0, 0, 0⟩, ⟨8, 301, 8, 2069912, 2078699, 39551321661, 38480169609, 0⟩, ⟨8, 287, 7, 2078700, 2377564, 50439500504, 49073935849, 0⟩, ⟨8, 287, 7, 2377565, 2387044, 3973888968, 3135020028, 0⟩, ⟨8, 287, 6, 2387045, 2391882, 49432465271, 47818738005, 0⟩, ⟨8, 212, 1, 2391883, 3930000, 475515686283, 475296750708, 0⟩]
private def mask_g2_1_b_12 (i : Nat) : Bool := (i == 8)
private def pTbl_g2_1_b_12 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_86_42, tailRank_86_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_b_12 : Nat → Nat × Nat × Nat × Nat
  | 8 => (445050, 69783195, 24812720, 12975377925)
  | _ => (0, 0, 0, 0)
theorem standard_L0b_g2_1_b_12 : checkProfileCanon false 12 2 1 ivs_g2_1_b_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b_12) (ySt := yStLit)
    (pSt := pSt_g2_1_b_12) (mask := mask_g2_1_b_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_b_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_42.symm)
    (by
      intro i hi
      simp only [mask_g2_1_b_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_272_86_42.symm)
    (by decide +kernel)

private def ivs_g2_1_b_13 : List AQInterval := [⟨8, 290, 9, 1706521, 1804810, 32866466855, 31117089758, 0⟩, ⟨8, 291, 9, 1804811, 1834939, 0, 0, 0⟩, ⟨8, 300, 9, 1834940, 2033817, 227608195, 0, 0⟩, ⟨8, 301, 9, 2033818, 2053551, 227608195, 0, 0⟩, ⟨8, 302, 9, 2053552, 2062392, 227608195, 0, 0⟩, ⟨8, 301, 8, 2062393, 2335018, 38335840121, 36779027698, 0⟩, ⟨8, 301, 8, 2335019, 2347485, 0, 0, 0⟩, ⟨8, 300, 7, 2347486, 2722317, 13171881829, 11813714797, 0⟩, ⟨8, 301, 7, 2722318, 2742197, 0, 0, 0⟩, ⟨8, 189, 0, 2742198, 3930000, 0, 0, 0⟩]
private def mask_g2_1_b_13 (i : Nat) : Bool := (i == 8)
private def pTbl_g2_1_b_13 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_86_42, tailRank_86_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_b_13 : Nat → Nat × Nat × Nat × Nat
  | 8 => (443115, 69256875, 24702124, 12832218885)
  | _ => (0, 0, 0, 0)
theorem standard_L0b_g2_1_b_13 : checkProfileCanon false 13 2 1 ivs_g2_1_b_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b_13) (ySt := yStLit)
    (pSt := pSt_g2_1_b_13) (mask := mask_g2_1_b_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_b_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_42.symm)
    (by
      intro i hi
      simp only [mask_g2_1_b_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_271_86_42.symm)
    (by decide +kernel)

private def ivs_g2_1_b_14 : List AQInterval := [⟨8, 301, 9, 1837592, 2032806, 0, 0, 0⟩, ⟨8, 302, 9, 2032807, 2041247, 0, 0, 0⟩, ⟨8, 299, 8, 2041248, 2284785, 27216658267, 25662053002, 0⟩, ⟨8, 299, 8, 2284786, 2296626, 0, 0, 0⟩, ⟨8, 297, 7, 2296627, 2628877, 21287796911, 19928018869, 0⟩, ⟨8, 297, 7, 2628878, 2636990, 0, 0, 0⟩, ⟨8, 297, 6, 2636991, 2642212, 101557979295, 100735599750, 0⟩, ⟨8, 246, 3, 2642213, 3488613, 304420332701, 303778954231, 0⟩, ⟨8, 247, 3, 3488614, 3623076, 0, 0, 0⟩, ⟨8, 174, 0, 3623077, 3930000, 0, 0, 0⟩]
private def mask_g2_1_b_14 (i : Nat) : Bool := (i == 8)
private def pTbl_g2_1_b_14 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_86_42, tailRank_86_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_b_14 : Nat → Nat × Nat × Nat × Nat
  | 8 => (441180, 68732490, 24591528, 12690110550)
  | _ => (0, 0, 0, 0)
theorem standard_L0b_g2_1_b_14 : checkProfileCanon false 14 2 1 ivs_g2_1_b_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b_14) (ySt := yStLit)
    (pSt := pSt_g2_1_b_14) (mask := mask_g2_1_b_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_b_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_42.symm)
    (by
      intro i hi
      simp only [mask_g2_1_b_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_270_86_42.symm)
    (by decide +kernel)

private def ivs_g2_1_b_15 : List AQInterval := [⟨8, 290, 8, 1968663, 2049185, 12057498375, 11061959340, 0⟩, ⟨8, 291, 8, 2049186, 2079200, 14449482210, 13447050858, 0⟩, ⟨8, 292, 8, 2079201, 2092312, 14446772347, 13069320370, 0⟩, ⟨8, 301, 8, 2092313, 2314807, 17998432056, 16445656609, 0⟩, ⟨8, 302, 8, 2314808, 2330374, 0, 0, 0⟩, ⟨8, 299, 7, 2330375, 2657984, 34357763612, 32995391182, 0⟩, ⟨8, 299, 7, 2657985, 2670962, 0, 0, 0⟩, ⟨8, 280, 5, 2670963, 3094890, 154400163674, 153401263517, 0⟩, ⟨8, 280, 5, 3094891, 3147330, 0, 0, 0⟩, ⟨8, 186, 0, 3147331, 3930000, 0, 0, 0⟩]
private def mask_g2_1_b_15 (i : Nat) : Bool := (i == 8)
private def pTbl_g2_1_b_15 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_86_42, tailRank_86_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_b_15 : Nat → Nat × Nat × Nat × Nat
  | 8 => (439245, 68210040, 24480932, 12549049050)
  | _ => (0, 0, 0, 0)
theorem standard_L0b_g2_1_b_15 : checkProfileCanon false 15 2 1 ivs_g2_1_b_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b_15) (ySt := yStLit)
    (pSt := pSt_g2_1_b_15) (mask := mask_g2_1_b_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_b_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_42.symm)
    (by
      intro i hi
      simp only [mask_g2_1_b_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_269_86_42.symm)
    (by decide +kernel)

private def ivs_g2_1_b_16 : List AQInterval := [⟨8, 302, 8, 2099734, 2293694, 37168491314, 35611910610, 0⟩, ⟨8, 302, 8, 2293695, 2310358, 0, 0, 0⟩, ⟨8, 297, 7, 2310359, 2594107, 30020325563, 28658814115, 0⟩, ⟨8, 297, 7, 2594108, 2604804, 0, 0, 0⟩, ⟨8, 298, 7, 2604805, 2606931, 28478421214, 27120305378, 0⟩, ⟨8, 294, 6, 2606932, 3004935, 47174795489, 46003529223, 0⟩, ⟨8, 294, 6, 3004936, 3020981, 4608160185, 3876838545, 0⟩, ⟨8, 232, 2, 3020982, 3930000, 360312087243, 359228374448, 0⟩]
private def mask_g2_1_b_16 (i : Nat) : Bool := (i == 8)
private def pTbl_g2_1_b_16 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_86_42, tailRank_86_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_b_16 : Nat → Nat × Nat × Nat × Nat
  | 8 => (437310, 67689525, 24370336, 12409030515)
  | _ => (0, 0, 0, 0)
theorem standard_L0b_g2_1_b_16 : checkProfileCanon false 16 2 1 ivs_g2_1_b_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b_16) (ySt := yStLit)
    (pSt := pSt_g2_1_b_16) (mask := mask_g2_1_b_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_b_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_42.symm)
    (by
      intro i hi
      simp only [mask_g2_1_b_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_268_86_42.symm)
    (by decide +kernel)

private def ivs_g2_1_b_17 : List AQInterval := [⟨8, 310, 8, 2230805, 2475525, 2821441059, 1271678244, 0⟩, ⟨8, 310, 8, 2475526, 2476876, 0, 0, 0⟩, ⟨8, 311, 8, 2476877, 2486413, 0, 0, 0⟩, ⟨8, 306, 7, 2486414, 2794896, 30510854539, 29149245720, 0⟩, ⟨8, 306, 7, 2794897, 2823897, 0, 0, 0⟩, ⟨8, 303, 6, 2823898, 3276516, 20897196040, 19731145877, 0⟩, ⟨8, 303, 6, 3276517, 3291514, 0, 0, 0⟩, ⟨8, 304, 6, 3291515, 3292488, 19448365975, 18269765473, 0⟩, ⟨8, 196, 0, 3292489, 3930000, 498590816388, 498582026525, 0⟩]
private def mask_g2_1_b_17 (i : Nat) : Bool := (i == 8)
private def pTbl_g2_1_b_17 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_86_42, tailRank_86_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_b_17 : Nat → Nat × Nat × Nat × Nat
  | 8 => (435375, 67170945, 24259740, 12270051075)
  | _ => (0, 0, 0, 0)
theorem standard_L0b_g2_1_b_17 : checkProfileCanon false 17 2 1 ivs_g2_1_b_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b_17) (ySt := yStLit)
    (pSt := pSt_g2_1_b_17) (mask := mask_g2_1_b_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_b_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_42.symm)
    (by
      intro i hi
      simp only [mask_g2_1_b_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_267_86_42.symm)
    (by decide +kernel)

private def ivs_g2_1_b_18 : List AQInterval := [⟨8, 298, 7, 2361876, 2579958, 27651214725, 26290173545, 0⟩, ⟨8, 299, 7, 2579959, 2615606, 0, 0, 0⟩, ⟨8, 293, 6, 2615607, 2930985, 55068238298, 53895405183, 0⟩, ⟨8, 293, 6, 2930986, 2951608, 1804172328, 1078228053, 0⟩, ⟨8, 308, 6, 2951609, 3424755, 1615333604, 453110892, 0⟩, ⟨8, 308, 6, 3424756, 3425316, 0, 0, 0⟩, ⟨8, 309, 6, 3425317, 3439895, 0, 0, 0⟩, ⟨8, 197, 0, 3439896, 3930000, 503872956639, 503824449811, 0⟩]
private def mask_g2_1_b_18 (i : Nat) : Bool := (i == 8)
private def pTbl_g2_1_b_18 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_86_42, tailRank_86_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_b_18 : Nat → Nat × Nat × Nat × Nat
  | 8 => (433440, 66654300, 24149144, 12132106860)
  | _ => (0, 0, 0, 0)
theorem standard_L0b_g2_1_b_18 : checkProfileCanon false 18 2 1 ivs_g2_1_b_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b_18) (ySt := yStLit)
    (pSt := pSt_g2_1_b_18) (mask := mask_g2_1_b_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_b_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_42.symm)
    (by
      intro i hi
      simp only [mask_g2_1_b_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_266_86_42.symm)
    (by decide +kernel)

private def ivs_g2_1_b_19 : List AQInterval := [⟨8, 306, 7, 2492947, 2768525, 19309267482, 17949882178, 0⟩, ⟨8, 306, 7, 2768526, 2791343, 0, 0, 0⟩, ⟨8, 307, 7, 2791344, 2801864, 2928366005, 1557594778, 0⟩, ⟨8, 301, 6, 2801865, 3189080, 21354824545, 20188683544, 0⟩, ⟨8, 301, 6, 3189081, 3200810, 0, 0, 0⟩, ⟨8, 302, 6, 3200811, 3204490, 19945754397, 18782408963, 0⟩, ⟨8, 297, 5, 3204491, 3766120, 51716882304, 50738364779, 0⟩, ⟨8, 297, 5, 3766121, 3786852, 0, 0, 0⟩, ⟨8, 189, 0, 3786853, 3930000, 0, 0, 0⟩]
private def mask_g2_1_b_19 (i : Nat) : Bool := (i == 8)
private def pTbl_g2_1_b_19 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_86_42, tailRank_86_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_b_19 : Nat → Nat × Nat × Nat × Nat
  | 8 => (431505, 66139590, 24038548, 11995194000)
  | _ => (0, 0, 0, 0)
theorem standard_L0b_g2_1_b_19 : checkProfileCanon false 19 2 1 ivs_g2_1_b_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b_19) (ySt := yStLit)
    (pSt := pSt_g2_1_b_19) (mask := mask_g2_1_b_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_b_19, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_42.symm)
    (by
      intro i hi
      simp only [mask_g2_1_b_19, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_265_86_42.symm)
    (by decide +kernel)

private def ivs_g2_1_b_20 : List AQInterval := [⟨8, 313, 7, 2624018, 2911062, 13099314487, 11741161859, 0⟩, ⟨8, 313, 7, 2911063, 2927957, 0, 0, 0⟩, ⟨8, 314, 7, 2927958, 2930595, 7314213378, 5825306314, 0⟩, ⟨8, 307, 6, 2930596, 3340858, 24389100864, 23222357558, 0⟩, ⟨8, 307, 6, 3340859, 3358159, 0, 0, 0⟩, ⟨8, 279, 4, 3358160, 3886486, 145018923150, 144215535514, 0⟩, ⟨8, 279, 4, 3886487, 3930000, 75444789648, 74949303873, 0⟩]
private def mask_g2_1_b_20 (i : Nat) : Bool := (i == 8)
private def pTbl_g2_1_b_20 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_86_42, tailRank_86_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_b_20 : Nat → Nat × Nat × Nat × Nat
  | 8 => (429570, 65626815, 23927952, 11859308625)
  | _ => (0, 0, 0, 0)
theorem standard_L0b_g2_1_b_20 : checkProfileCanon false 20 2 1 ivs_g2_1_b_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b_20) (ySt := yStLit)
    (pSt := pSt_g2_1_b_20) (mask := mask_g2_1_b_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_b_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_42.symm)
    (by
      intro i hi
      simp only [mask_g2_1_b_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_264_86_42.symm)
    (by decide +kernel)

private def ivs_g2_1_b_21 : List AQInterval := [⟨8, 298, 6, 2755089, 3025823, 51884703102, 50712501920, 0⟩, ⟨8, 299, 6, 3025824, 3060243, 0, 0, 0⟩, ⟨8, 312, 6, 3060244, 3486986, 3090003671, 1927488236, 0⟩, ⟨8, 312, 6, 3486987, 3488853, 805732064, 0, 0⟩, ⟨8, 313, 6, 3488854, 3502390, 805732064, 0, 0⟩, ⟨8, 279, 4, 3502391, 3930000, 76149093421, 75359376447, 0⟩]
private def mask_g2_1_b_21 (i : Nat) : Bool := (i == 8)
private def pTbl_g2_1_b_21 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_86_42, tailRank_86_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_b_21 : Nat → Nat × Nat × Nat × Nat
  | 8 => (427635, 65115975, 23817356, 11724446865)
  | _ => (0, 0, 0, 0)
theorem standard_L0b_g2_1_b_21 : checkProfileCanon false 21 2 1 ivs_g2_1_b_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b_21) (ySt := yStLit)
    (pSt := pSt_g2_1_b_21) (mask := mask_g2_1_b_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_b_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_42.symm)
    (by
      intro i hi
      simp only [mask_g2_1_b_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_263_86_42.symm)
    (by decide +kernel)

private def ivs_g2_1_b_22 : List AQInterval := [⟨8, 305, 6, 2886160, 3240863, 31275594414, 30107484139, 0⟩, ⟨8, 305, 6, 3240864, 3256447, 0, 0, 0⟩, ⟨8, 298, 5, 3256448, 3739493, 62455374948, 61474725832, 0⟩, ⟨8, 298, 5, 3739494, 3760711, 168461761, 0, 0⟩, ⟨8, 280, 4, 3760712, 3930000, 78602781552, 78103454802, 0⟩]
private def mask_g2_1_b_22 (i : Nat) : Bool := (i == 8)
private def pTbl_g2_1_b_22 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_86_42, tailRank_86_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_b_22 : Nat → Nat × Nat × Nat × Nat
  | 8 => (425700, 64607070, 23706760, 11590604850)
  | _ => (0, 0, 0, 0)
theorem standard_L0b_g2_1_b_22 : checkProfileCanon false 22 2 1 ivs_g2_1_b_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b_22) (ySt := yStLit)
    (pSt := pSt_g2_1_b_22) (mask := mask_g2_1_b_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_b_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_42.symm)
    (by
      intro i hi
      simp only [mask_g2_1_b_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_262_86_42.symm)
    (by decide +kernel)

private def ivs_g2_1_b_23 : List AQInterval := [⟨8, 311, 6, 3017231, 3406109, 15685969443, 14520953709, 0⟩, ⟨8, 311, 6, 3406110, 3426990, 0, 0, 0⟩, ⟨8, 312, 6, 3426991, 3435278, 5970282762, 4780883671, 0⟩, ⟨8, 302, 5, 3435279, 3930000, 0, 0, 0⟩]
private def mask_g2_1_b_23 (i : Nat) : Bool := (i == 8)
private def pTbl_g2_1_b_23 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_86_42, tailRank_86_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_b_23 : Nat → Nat × Nat × Nat × Nat
  | 8 => (423765, 64100100, 23596164, 11457778710)
  | _ => (0, 0, 0, 0)
theorem standard_L0b_g2_1_b_23 : checkProfileCanon false 23 2 1 ivs_g2_1_b_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b_23) (ySt := yStLit)
    (pSt := pSt_g2_1_b_23) (mask := mask_g2_1_b_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_b_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_42.symm)
    (by
      intro i hi
      simp only [mask_g2_1_b_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_261_86_42.symm)
    (by decide +kernel)

private def ivs_g2_1_b_24 : List AQInterval := [⟨8, 317, 6, 3148302, 3541400, 11866200221, 10701942711, 0⟩, ⟨8, 317, 6, 3541401, 3560665, 0, 0, 0⟩, ⟨8, 318, 6, 3560666, 3563987, 6373786528, 5102086978, 0⟩, ⟨8, 281, 4, 3563988, 3930000, 105665286594, 104869710655, 0⟩]
private def mask_g2_1_b_24 (i : Nat) : Bool := (i == 8)
private def pTbl_g2_1_b_24 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_86_42, tailRank_86_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_b_24 : Nat → Nat × Nat × Nat × Nat
  | 8 => (421830, 63595065, 23485568, 11325964575)
  | _ => (0, 0, 0, 0)
theorem standard_L0b_g2_1_b_24 : checkProfileCanon false 24 2 1 ivs_g2_1_b_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b_24) (ySt := yStLit)
    (pSt := pSt_g2_1_b_24) (mask := mask_g2_1_b_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_b_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_42.symm)
    (by
      intro i hi
      simp only [mask_g2_1_b_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_260_86_42.symm)
    (by decide +kernel)

private def ivs_g2_1_b_25 : List AQInterval := [⟨8, 322, 6, 3279373, 3651651, 0, 0, 0⟩, ⟨8, 323, 6, 3651652, 3664417, 0, 0, 0⟩, ⟨8, 281, 4, 3664418, 3930000, 81752773456, 81249607319, 0⟩]
private def mask_g2_1_b_25 (i : Nat) : Bool := (i == 8)
private def pTbl_g2_1_b_25 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_86_42, tailRank_86_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_b_25 : Nat → Nat × Nat × Nat × Nat
  | 8 => (419895, 63091965, 23374972, 11195158575)
  | _ => (0, 0, 0, 0)
theorem standard_L0b_g2_1_b_25 : checkProfileCanon false 25 2 1 ivs_g2_1_b_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b_25) (ySt := yStLit)
    (pSt := pSt_g2_1_b_25) (mask := mask_g2_1_b_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_b_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_42.symm)
    (by
      intro i hi
      simp only [mask_g2_1_b_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_259_86_42.symm)
    (by decide +kernel)

private def ivs_g2_1_b_26 : List AQInterval := [⟨8, 303, 5, 3410444, 3856701, 49773977808, 48795845950, 0⟩, ⟨8, 303, 5, 3856702, 3875863, 0, 0, 0⟩, ⟨8, 282, 4, 3875864, 3930000, 70947778659, 64783462363, 0⟩]
private def mask_g2_1_b_26 (i : Nat) : Bool := (i == 8)
private def pTbl_g2_1_b_26 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_86_42, tailRank_86_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_b_26 : Nat → Nat × Nat × Nat × Nat
  | 8 => (417960, 62590800, 23264376, 11065356840)
  | _ => (0, 0, 0, 0)
theorem standard_L0b_g2_1_b_26 : checkProfileCanon false 26 2 1 ivs_g2_1_b_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b_26) (ySt := yStLit)
    (pSt := pSt_g2_1_b_26) (mask := mask_g2_1_b_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_b_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_42.symm)
    (by
      intro i hi
      simp only [mask_g2_1_b_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_258_86_42.symm)
    (by decide +kernel)

private def ivs_g2_1_b_27 : List AQInterval := [⟨8, 304, 5, 3541515, 3930000, 0, 0, 0⟩]
private def mask_g2_1_b_27 (i : Nat) : Bool := (i == 8)
private def pTbl_g2_1_b_27 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_86_42, tailRank_86_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_b_27 : Nat → Nat × Nat × Nat × Nat
  | 8 => (416025, 62091570, 23153780, 10936555500)
  | _ => (0, 0, 0, 0)
theorem standard_L0b_g2_1_b_27 : checkProfileCanon false 27 2 1 ivs_g2_1_b_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b_27) (ySt := yStLit)
    (pSt := pSt_g2_1_b_27) (mask := mask_g2_1_b_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_b_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_42.symm)
    (by
      intro i hi
      simp only [mask_g2_1_b_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_257_86_42.symm)
    (by decide +kernel)

private def ivs_g2_1_b_28 : List AQInterval := [⟨8, 305, 5, 3672586, 3930000, 0, 0, 0⟩]
private def mask_g2_1_b_28 (i : Nat) : Bool := (i == 8)
private def pTbl_g2_1_b_28 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_86_42, tailRank_86_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_b_28 : Nat → Nat × Nat × Nat × Nat
  | 8 => (414090, 61594275, 23043184, 10808750685)
  | _ => (0, 0, 0, 0)
theorem standard_L0b_g2_1_b_28 : checkProfileCanon false 28 2 1 ivs_g2_1_b_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b_28) (ySt := yStLit)
    (pSt := pSt_g2_1_b_28) (mask := mask_g2_1_b_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_b_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_42.symm)
    (by
      intro i hi
      simp only [mask_g2_1_b_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_256_86_42.symm)
    (by decide +kernel)

private def ivs_g2_1_b_8 : List AQInterval := [⟨10, 308, 14, 1051166, 1204590, 128681389921, 124566813267, 0⟩, ⟨10, 308, 14, 1204591, 1224823, 0, 0, 0⟩, ⟨15, 295, 12, 1224824, 1437067, 22114244090, 18574182867, 0⟩, ⟨15, 295, 12, 1437068, 1439637, 2495895052, 0, 0⟩, ⟨15, 295, 11, 1439638, 1443729, 2495895052, 0, 0⟩, ⟨15, 293, 10, 1443730, 1718432, 165907001865, 162942313608, 0⟩, ⟨15, 293, 10, 1718433, 1723936, 0, 0, 0⟩, ⟨2, 149, 0, 1723937, 3930000, 516749844740, 516728508562, 0⟩]
private def mask_g2_1_b_8 (i : Nat) : Bool := (i == 2) || (i == 10) || (i == 15)
private def pTbl_g2_1_b_8 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_69_30, tailRank_69_30)
  | 10 => (baseRank_106_48, tailRank_106_48)
  | 15 => (baseRank_111_48, tailRank_111_48)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_b_8 : Nat → Nat × Nat × Nat × Nat
  | 2 => (208940, 24574940, 9242340, 3406969440)
  | 10 => (690949, 118134933, 47102083, 23655581481)
  | 15 => (694624, 114285248, 49183848, 21830020576)
  | _ => (0, 0, 0, 0)
theorem standard_L0b_g2_1_b_8 : checkProfileCanon false 8 2 1 ivs_g2_1_b_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b_8) (ySt := yStLit)
    (pSt := pSt_g2_1_b_8) (mask := mask_g2_1_b_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_b_8, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with (rfl | rfl) | rfl
      · exact rank_eq_69_30.symm
      · exact rank_eq_106_48.symm
      · exact rank_eq_111_48.symm)
    (by
      intro i hi
      simp only [mask_g2_1_b_8, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with (rfl | rfl) | rfl
      · exact groupStats_202_69_30.symm
      · exact groupStats_291_106_48.symm
      · exact groupStats_276_111_48.symm)
    (by decide +kernel)

private def ivs_g2_1_b_9 : List AQInterval := [⟨8, 286, 12, 1182237, 1265072, 7579846961, 5254538223, 0⟩, ⟨8, 287, 12, 1265073, 1278495, 0, 0, 0⟩, ⟨8, 288, 12, 1278496, 1283814, 8445298660, 6043667895, 0⟩, ⟨8, 285, 11, 1283815, 1412496, 2144460469, 738840284, 0⟩, ⟨8, 286, 11, 1412497, 1428493, 4054438354, 2639659379, 0⟩, ⟨8, 286, 10, 1428494, 1435806, 73222612495, 71863237649, 0⟩, ⟨8, 287, 10, 1435807, 1616968, 9824535942, 7886082323, 0⟩, ⟨8, 287, 10, 1616969, 1617106, 0, 0, 0⟩, ⟨8, 287, 9, 1617107, 1625510, 8588695157, 6678268181, 0⟩, ⟨8, 289, 9, 1625511, 1861875, 24362799922, 22615110803, 0⟩, ⟨8, 289, 9, 1861876, 1867070, 0, 0, 0⟩, ⟨8, 289, 8, 1867071, 1872262, 23055541215, 21311761550, 0⟩, ⟨8, 212, 1, 1872263, 3930000, 509833680226, 509605527899, 0⟩]
private def mask_g2_1_b_9 (i : Nat) : Bool := (i == 8)
private def pTbl_g2_1_b_9 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_86_42, tailRank_86_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_b_9 : Nat → Nat × Nat × Nat × Nat
  | 8 => (450855, 71373765, 25144508, 13411197975)
  | _ => (0, 0, 0, 0)
theorem standard_L0b_g2_1_b_9 : checkProfileCanon false 9 2 1 ivs_g2_1_b_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b_9) (ySt := yStLit)
    (pSt := pSt_g2_1_b_9) (mask := mask_g2_1_b_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_b_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_42.symm)
    (by
      intro i hi
      simp only [mask_g2_1_b_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_275_86_42.symm)
    (by decide +kernel)

theorem groupLo_2_1_b_ok (d : Nat) (hd1 : 8 ≤ d) (hd2 : d ≤ 28) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 2 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => exact ⟨ivs_g2_1_b_8, standard_L0b_g2_1_b_8⟩
  | 9 => exact ⟨ivs_g2_1_b_9, standard_L0b_g2_1_b_9⟩
  | 10 => exact ⟨ivs_g2_1_b_10, standard_L0b_g2_1_b_10⟩
  | 11 => exact ⟨ivs_g2_1_b_11, standard_L0b_g2_1_b_11⟩
  | 12 => exact ⟨ivs_g2_1_b_12, standard_L0b_g2_1_b_12⟩
  | 13 => exact ⟨ivs_g2_1_b_13, standard_L0b_g2_1_b_13⟩
  | 14 => exact ⟨ivs_g2_1_b_14, standard_L0b_g2_1_b_14⟩
  | 15 => exact ⟨ivs_g2_1_b_15, standard_L0b_g2_1_b_15⟩
  | 16 => exact ⟨ivs_g2_1_b_16, standard_L0b_g2_1_b_16⟩
  | 17 => exact ⟨ivs_g2_1_b_17, standard_L0b_g2_1_b_17⟩
  | 18 => exact ⟨ivs_g2_1_b_18, standard_L0b_g2_1_b_18⟩
  | 19 => exact ⟨ivs_g2_1_b_19, standard_L0b_g2_1_b_19⟩
  | 20 => exact ⟨ivs_g2_1_b_20, standard_L0b_g2_1_b_20⟩
  | 21 => exact ⟨ivs_g2_1_b_21, standard_L0b_g2_1_b_21⟩
  | 22 => exact ⟨ivs_g2_1_b_22, standard_L0b_g2_1_b_22⟩
  | 23 => exact ⟨ivs_g2_1_b_23, standard_L0b_g2_1_b_23⟩
  | 24 => exact ⟨ivs_g2_1_b_24, standard_L0b_g2_1_b_24⟩
  | 25 => exact ⟨ivs_g2_1_b_25, standard_L0b_g2_1_b_25⟩
  | 26 => exact ⟨ivs_g2_1_b_26, standard_L0b_g2_1_b_26⟩
  | 27 => exact ⟨ivs_g2_1_b_27, standard_L0b_g2_1_b_27⟩
  | 28 => exact ⟨ivs_g2_1_b_28, standard_L0b_g2_1_b_28⟩
  | _ + 29 => omega

end Koala7000.Anchor25QCert
