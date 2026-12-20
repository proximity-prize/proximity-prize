import ProximityPrize.SubmissionLower.Anchor25QCertBanks
import ProximityPrize.SubmissionLower.AnchorRankGroup1
import ProximityPrize.SubmissionLower.AnchorRankGroup14
import ProximityPrize.SubmissionLower.AnchorRankGroup21
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank3
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank8

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

private def ivs_g7_1_10 : List AQInterval := [⟨8, 251, 5, 1300303, 1679798, 0, 0, 0⟩, ⟨8, 247, 4, 1679799, 1692547, 67874660792, 67329521830, 0⟩, ⟨8, 247, 4, 1692548, 2277345, 45094245469, 44310692882, 0⟩, ⟨8, 247, 4, 2277346, 2299710, 2824757268, 2330831703, 0⟩, ⟨8, 264, 4, 2299711, 3038009, 0, 0, 0⟩, ⟨8, 264, 3, 3038010, 3058119, 0, 0, 0⟩, ⟨8, 192, 0, 3058120, 3930000, 0, 0, 0⟩]
private def mask_g7_1_10 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_1_10 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_42, tailRank_81_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_1_10 : Nat → Nat × Nat × Nat × Nat
  | 8 => (403809, 63251930, 21244314, 11815878970)
  | _ => (0, 0, 0, 0)
theorem standard_L3_g7_1_10 : checkProfileCanon false 10 7 1 ivs_g7_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1_10) (ySt := yStLit)
    (pSt := pSt_g7_1_10) (mask := mask_g7_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_1_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_42.symm)
    (by
      intro i hi
      simp only [mask_g7_1_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_274_81_42.symm)
    (by decide +kernel)

private def ivs_g8_1_10 : List AQInterval := [⟨8, 251, 4, 1297702, 2229172, 32710560730, 31929466304, 0⟩, ⟨8, 251, 4, 2229173, 2253732, 0, 0, 0⟩, ⟨8, 245, 3, 2253733, 3047827, 71299896598, 70704792534, 0⟩, ⟨8, 245, 3, 3047828, 3084993, 12747095272, 12385387778, 0⟩, ⟨8, 196, 0, 3084994, 3930000, 467318000000, 467225237377, 0⟩]
private def mask_g8_1_10 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_1_10 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_42, tailRank_80_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_1_10 : Nat → Nat × Nat × Nat × Nat
  | 8 => (395035, 61785155, 20533620, 11536576925)
  | _ => (0, 0, 0, 0)
theorem standard_L3_g8_1_10 : checkProfileCanon false 10 8 1 ivs_g8_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1_10) (ySt := yStLit)
    (pSt := pSt_g8_1_10) (mask := mask_g8_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_1_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_42.symm)
    (by
      intro i hi
      simp only [mask_g8_1_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_274_80_42.symm)
    (by decide +kernel)

private def ivs_g7_1_11 : List AQInterval := [⟨8, 253, 5, 1431374, 1618343, 0, 0, 0⟩, ⟨8, 245, 4, 1618344, 1626417, 65426676740, 64888355062, 0⟩, ⟨8, 245, 4, 1626418, 2119823, 62511251717, 61724241855, 0⟩, ⟨8, 246, 4, 2119824, 2171480, 1790765361, 1300257966, 0⟩, ⟨8, 261, 4, 2171481, 2876529, 14326712614, 13549267383, 0⟩, ⟨8, 261, 4, 2876530, 2903606, 0, 0, 0⟩, ⟨8, 231, 2, 2903607, 3930000, 178231482601, 177808802962, 0⟩]
private def mask_g7_1_11 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_1_11 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_42, tailRank_81_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_1_11 : Nat → Nat × Nat × Nat × Nat
  | 8 => (402087, 62780102, 21151613, 11686598098)
  | _ => (0, 0, 0, 0)
theorem standard_L3_g7_1_11 : checkProfileCanon false 11 7 1 ivs_g7_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1_11) (ySt := yStLit)
    (pSt := pSt_g7_1_11) (mask := mask_g7_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_1_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_42.symm)
    (by
      intro i hi
      simp only [mask_g7_1_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_273_81_42.symm)
    (by decide +kernel)

private def ivs_g8_1_11 : List AQInterval := [⟨8, 254, 4, 1428773, 2373715, 14576839240, 13799344359, 0⟩, ⟨8, 254, 4, 2373716, 2396124, 0, 0, 0⟩, ⟨8, 248, 3, 2396125, 3259084, 53812318765, 53220685985, 0⟩, ⟨8, 248, 3, 3259085, 3294319, 0, 0, 0⟩, ⟨8, 195, 0, 3294320, 3930000, 450014310503, 450043055417, 0⟩]
private def mask_g8_1_11 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_1_11 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_42, tailRank_80_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_1_11 : Nat → Nat × Nat × Nat × Nat
  | 8 => (393354, 61324561, 20444240, 11410374169)
  | _ => (0, 0, 0, 0)
theorem standard_L3_g8_1_11 : checkProfileCanon false 11 8 1 ivs_g8_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1_11) (ySt := yStLit)
    (pSt := pSt_g8_1_11) (mask := mask_g8_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_1_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_42.symm)
    (by
      intro i hi
      simp only [mask_g8_1_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_273_80_42.symm)
    (by decide +kernel)

private def ivs_g7_1_12 : List AQInterval := [⟨8, 257, 5, 1562445, 1624382, 0, 0, 0⟩, ⟨8, 246, 4, 1624383, 1630426, 66462668757, 65920972182, 0⟩, ⟨8, 246, 4, 1630427, 2127345, 64587892878, 63800470802, 0⟩, ⟨8, 247, 4, 2127346, 2184909, 2824757268, 2330831703, 0⟩, ⟨8, 261, 4, 2184910, 2887996, 3271762776, 2496511952, 0⟩, ⟨8, 261, 4, 2887997, 2894854, 102713742, 0, 0⟩, ⟨8, 262, 4, 2894855, 2913845, 102713742, 0, 0⟩, ⟨8, 244, 3, 2913846, 2980088, 67343083128, 66965717160, 0⟩, ⟨8, 234, 2, 2980089, 3930000, 209405900429, 208655187110, 0⟩]
private def mask_g7_1_12 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_1_12 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_42, tailRank_81_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_1_12 : Nat → Nat × Nat × Nat × Nat
  | 8 => (400365, 62309996, 21058912, 11558259160)
  | _ => (0, 0, 0, 0)
theorem standard_L3_g7_1_12 : checkProfileCanon false 12 7 1 ivs_g7_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1_12) (ySt := yStLit)
    (pSt := pSt_g7_1_12) (mask := mask_g7_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_1_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_42.symm)
    (by
      intro i hi
      simp only [mask_g7_1_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_272_81_42.symm)
    (by decide +kernel)

private def ivs_g8_1_12 : List AQInterval := [⟨8, 257, 4, 1559844, 2488962, 0, 0, 0⟩, ⟨8, 258, 4, 2488963, 2505630, 0, 0, 0⟩, ⟨8, 251, 3, 2505631, 3403738, 55286116424, 54694191095, 0⟩, ⟨8, 251, 3, 3403739, 3436424, 0, 0, 0⟩, ⟨8, 196, 0, 3436425, 3930000, 442274803956, 442255592313, 0⟩]
private def mask_g8_1_12 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_1_12 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_42, tailRank_80_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_1_12 : Nat → Nat × Nat × Nat × Nat
  | 8 => (391673, 60865648, 20354860, 11285090920)
  | _ => (0, 0, 0, 0)
theorem standard_L3_g8_1_12 : checkProfileCanon false 12 8 1 ivs_g8_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1_12) (ySt := yStLit)
    (pSt := pSt_g8_1_12) (mask := mask_g8_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_1_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_42.symm)
    (by
      intro i hi
      simp only [mask_g8_1_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_272_80_42.symm)
    (by decide +kernel)

private def ivs_g7_1_13 : List AQInterval := [⟨8, 252, 4, 1693516, 2330749, 63972703029, 63185403069, 0⟩, ⟨8, 252, 4, 2330750, 2370361, 0, 0, 0⟩, ⟨8, 265, 4, 2370362, 3015936, 0, 0, 0⟩, ⟨8, 266, 4, 3015937, 3047863, 0, 0, 0⟩, ⟨8, 267, 4, 3047864, 3066462, 813856602, 0, 0⟩, ⟨8, 246, 3, 3066463, 3119755, 51935089200, 51563192304, 0⟩, ⟨8, 235, 2, 3119756, 3930000, 197542430209, 196861281567, 0⟩]
private def mask_g7_1_13 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_1_13 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_42, tailRank_81_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_1_13 : Nat → Nat × Nat × Nat × Nat
  | 8 => (398643, 61841612, 20966211, 11430858712)
  | _ => (0, 0, 0, 0)
theorem standard_L3_g7_1_13 : checkProfileCanon false 13 7 1 ivs_g7_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1_13) (ySt := yStLit)
    (pSt := pSt_g7_1_13) (mask := mask_g7_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_1_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_42.symm)
    (by
      intro i hi
      simp only [mask_g7_1_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_271_81_42.symm)
    (by decide +kernel)

private def ivs_g8_1_13 : List AQInterval := [⟨8, 260, 4, 1690915, 2488926, 0, 0, 0⟩, ⟨8, 250, 3, 2488927, 2509051, 89702992608, 89285251740, 0⟩, ⟨8, 251, 3, 2509052, 3342239, 65530124303, 64936165539, 0⟩, ⟨8, 251, 3, 3342240, 3381374, 3211077056, 2844030706, 0⟩, ⟨8, 233, 2, 3381375, 3612402, 141430940518, 141015565787, 0⟩, ⟨8, 220, 1, 3612403, 3930000, 308417839659, 308105390896, 0⟩]
private def mask_g8_1_13 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_1_13 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_42, tailRank_80_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_1_13 : Nat → Nat × Nat × Nat × Nat
  | 8 => (389992, 60408416, 20265480, 11160723816)
  | _ => (0, 0, 0, 0)
theorem standard_L3_g8_1_13 : checkProfileCanon false 13 8 1 ivs_g8_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1_13) (ySt := yStLit)
    (pSt := pSt_g8_1_13) (mask := mask_g8_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_1_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_42.symm)
    (by
      intro i hi
      simp only [mask_g8_1_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_271_80_42.symm)
    (by decide +kernel)

private def ivs_g7_1_14 : List AQInterval := [⟨8, 257, 4, 1824587, 2558258, 45247069820, 44463486897, 0⟩, ⟨8, 257, 4, 2558259, 2590399, 0, 0, 0⟩, ⟨8, 270, 4, 2590400, 3142849, 0, 0, 0⟩, ⟨8, 271, 4, 3142850, 3162077, 0, 0, 0⟩, ⟨8, 257, 3, 3162078, 3930000, 0, 0, 0⟩]
private def mask_g7_1_14 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_1_14 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_42, tailRank_81_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_1_14 : Nat → Nat × Nat × Nat × Nat
  | 8 => (396921, 61374950, 20873510, 11304393310)
  | _ => (0, 0, 0, 0)
theorem standard_L3_g7_1_14 : checkProfileCanon false 14 7 1 ivs_g7_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1_14) (ySt := yStLit)
    (pSt := pSt_g7_1_14) (mask := mask_g7_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_1_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_42.symm)
    (by
      intro i hi
      simp only [mask_g7_1_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_270_81_42.symm)
    (by decide +kernel)

private def ivs_g8_1_14 : List AQInterval := [⟨8, 258, 4, 1821986, 2410864, 0, 0, 0⟩, ⟨8, 247, 3, 2410865, 2428028, 85325010550, 84915261689, 0⟩, ⟨8, 248, 3, 2428029, 3133941, 70326878911, 69731967991, 0⟩, ⟨8, 248, 3, 3133942, 3173075, 16659077056, 16289361278, 0⟩, ⟨8, 259, 3, 3173076, 3930000, 0, 0, 0⟩]
private def mask_g8_1_14 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_1_14 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_42, tailRank_80_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_1_14 : Nat → Nat × Nat × Nat × Nat
  | 8 => (388311, 59952865, 20176100, 11037269495)
  | _ => (0, 0, 0, 0)
theorem standard_L3_g8_1_14 : checkProfileCanon false 14 8 1 ivs_g8_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1_14) (ySt := yStLit)
    (pSt := pSt_g8_1_14) (mask := mask_g8_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_1_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_42.symm)
    (by
      intro i hi
      simp only [mask_g8_1_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_270_80_42.symm)
    (by decide +kernel)

private def ivs_g7_1_15 : List AQInterval := [⟨8, 261, 4, 1955658, 2737316, 27540920933, 26760852681, 0⟩, ⟨8, 261, 4, 2737317, 2765810, 0, 0, 0⟩, ⟨8, 252, 3, 2765811, 3468634, 73340810603, 72745301418, 0⟩, ⟨8, 252, 3, 3468635, 3508205, 24383089200, 24016661376, 0⟩, ⟨8, 236, 2, 3508206, 3930000, 158774537216, 158340930483, 0⟩]
private def mask_g7_1_15 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_1_15 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_42, tailRank_81_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_1_15 : Nat → Nat × Nat × Nat × Nat
  | 8 => (395199, 60910010, 20780809, 11178859510)
  | _ => (0, 0, 0, 0)
theorem standard_L3_g7_1_15 : checkProfileCanon false 15 7 1 ivs_g7_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1_15) (ySt := yStLit)
    (pSt := pSt_g7_1_15) (mask := mask_g7_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_1_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_42.symm)
    (by
      intro i hi
      simp only [mask_g7_1_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_269_81_42.symm)
    (by decide +kernel)

private def ivs_g8_1_15 : List AQInterval := [⟨13, 277, 4, 1953057, 2855498, 41360420139, 40449411267, 0⟩, ⟨13, 277, 4, 2855499, 2888168, 0, 0, 0⟩, ⟨13, 268, 3, 2888169, 3713683, 153301437451, 152606044395, 0⟩, ⟨13, 268, 3, 3713684, 3747278, 37222919514, 36790272090, 0⟩, ⟨8, 220, 1, 3747279, 3930000, 308417839659, 308105390896, 0⟩]
private def mask_g8_1_15 (i : Nat) : Bool := (i == 8) || (i == 13)
private def pTbl_g8_1_15 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_42, tailRank_80_42)
  | 13 => (baseRank_85_42, tailRank_85_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_1_15 : Nat → Nat × Nat × Nat × Nat
  | 8 => (386630, 59498995, 20086720, 10914724595)
  | 13 => (460702, 75141726, 25433210, 14604540984)
  | _ => (0, 0, 0, 0)
theorem standard_L3_g8_1_15 : checkProfileCanon false 15 8 1 ivs_g8_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1_15) (ySt := yStLit)
    (pSt := pSt_g8_1_15) (mask := mask_g8_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_1_15, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_80_42.symm
      · exact rank_eq_85_42.symm)
    (by
      intro i hi
      simp only [mask_g8_1_15, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_269_80_42.symm
      · exact groupStats_285_85_42.symm)
    (by decide +kernel)

private def ivs_g7_1_16 : List AQInterval := [⟨8, 265, 4, 2086729, 2887935, 14249209814, 13471779966, 0⟩, ⟨8, 265, 4, 2887936, 2914899, 0, 0, 0⟩, ⟨8, 256, 3, 2914900, 3713614, 65580942180, 64986973328, 0⟩, ⟨8, 256, 3, 3713615, 3748353, 12239083128, 11872655304, 0⟩, ⟨8, 222, 1, 3748354, 3930000, 331659680226, 331466895438, 0⟩]
private def mask_g7_1_16 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_1_16 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_42, tailRank_81_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_1_16 : Nat → Nat × Nat × Nat × Nat
  | 8 => (393477, 60446792, 20688108, 11054253868)
  | _ => (0, 0, 0, 0)
theorem standard_L3_g7_1_16 : checkProfileCanon false 16 7 1 ivs_g7_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1_16) (ySt := yStLit)
    (pSt := pSt_g7_1_16) (mask := mask_g7_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_1_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_42.symm)
    (by
      intro i hi
      simp only [mask_g7_1_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_268_81_42.symm)
    (by decide +kernel)

private def ivs_g8_1_16 : List AQInterval := [⟨13, 280, 4, 2084128, 2983761, 5241153223, 4333729188, 0⟩, ⟨13, 280, 4, 2983762, 2994484, 103328825, 0, 0⟩, ⟨13, 281, 4, 2994485, 3011343, 103328825, 0, 0⟩, ⟨13, 271, 3, 3011344, 3874296, 144411780332, 143717269575, 0⟩, ⟨13, 271, 3, 3874297, 3911712, 6950919514, 6521276586, 0⟩, ⟨8, 221, 1, 3911713, 3930000, 308417839659, 308105390896, 0⟩]
private def mask_g8_1_16 (i : Nat) : Bool := (i == 8) || (i == 13)
private def pTbl_g8_1_16 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_42, tailRank_80_42)
  | 13 => (baseRank_85_42, tailRank_85_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_1_16 : Nat → Nat × Nat × Nat × Nat
  | 8 => (384949, 59046806, 19997340, 10793085754)
  | 13 => (458810, 74602506, 25326312, 14450863284)
  | _ => (0, 0, 0, 0)
theorem standard_L3_g8_1_16 : checkProfileCanon false 16 8 1 ivs_g8_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1_16) (ySt := yStLit)
    (pSt := pSt_g8_1_16) (mask := mask_g8_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_1_16, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_80_42.symm
      · exact rank_eq_85_42.symm)
    (by
      intro i hi
      simp only [mask_g8_1_16, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_268_80_42.symm
      · exact groupStats_284_85_42.symm)
    (by decide +kernel)

private def ivs_g7_1_17 : List AQInterval := [⟨8, 269, 4, 2217800, 3012656, 3876553408, 3101182533, 0⟩, ⟨8, 269, 4, 3012657, 3028225, 0, 0, 0⟩, ⟨8, 270, 4, 3028226, 3039301, 2095583616, 1299725267, 0⟩, ⟨8, 259, 3, 3039302, 3884841, 58875957985, 58283320073, 0⟩, ⟨8, 259, 3, 3884842, 3923975, 0, 0, 0⟩, ⟨8, 222, 1, 3923976, 3930000, 321917682243, 321727631991, 0⟩]
private def mask_g7_1_17 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_1_17 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_42, tailRank_81_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_1_17 : Nat → Nat × Nat × Nat × Nat
  | 8 => (391755, 59985296, 20595407, 10930572940)
  | _ => (0, 0, 0, 0)
theorem standard_L3_g7_1_17 : checkProfileCanon false 17 7 1 ivs_g7_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1_17) (ySt := yStLit)
    (pSt := pSt_g7_1_17) (mask := mask_g7_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_1_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_42.symm)
    (by
      intro i hi
      simp only [mask_g7_1_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_267_81_42.symm)
    (by decide +kernel)

private def ivs_g8_1_17 : List AQInterval := [⟨13, 284, 4, 2215199, 3015869, 0, 0, 0⟩, ⟨13, 271, 3, 3015870, 3037867, 210638819214, 210149141152, 0⟩, ⟨13, 271, 3, 3037868, 3880311, 128852272734, 128159306258, 0⟩, ⟨13, 271, 3, 3880312, 3912566, 6950919514, 6521276586, 0⟩, ⟨13, 253, 2, 3912567, 3930000, 329529574480, 328874170466, 0⟩]
private def mask_g8_1_17 (i : Nat) : Bool := (i == 13)
private def pTbl_g8_1_17 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_85_42, tailRank_85_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_1_17 : Nat → Nat × Nat × Nat × Nat
  | 13 => (456918, 74065178, 25219414, 14298262132)
  | _ => (0, 0, 0, 0)
theorem standard_L3_g8_1_17 : checkProfileCanon false 17 8 1 ivs_g8_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1_17) (ySt := yStLit)
    (pSt := pSt_g8_1_17) (mask := mask_g8_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_1_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_42.symm)
    (by
      intro i hi
      simp only [mask_g8_1_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_283_85_42.symm)
    (by decide +kernel)

private def ivs_g7_1_18 : List AQInterval := [⟨8, 271, 4, 2348871, 3010209, 0, 0, 0⟩, ⟨8, 258, 3, 3010210, 3030707, 90824998575, 90409403889, 0⟩, ⟨8, 258, 3, 3030708, 3808804, 57764366550, 57171949289, 0⟩, ⟨8, 258, 3, 3808805, 3847517, 0, 0, 0⟩, ⟨8, 241, 2, 3847518, 3930000, 159493374588, 159213426465, 0⟩]
private def mask_g7_1_18 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_1_18 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_42, tailRank_81_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_1_18 : Nat → Nat × Nat × Nat × Nat
  | 8 => (390033, 59525522, 20502706, 10807813282)
  | _ => (0, 0, 0, 0)
theorem standard_L3_g7_1_18 : checkProfileCanon false 18 7 1 ivs_g7_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1_18) (ySt := yStLit)
    (pSt := pSt_g7_1_18) (mask := mask_g7_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_1_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_42.symm)
    (by
      intro i hi
      simp only [mask_g7_1_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_266_81_42.symm)
    (by decide +kernel)

private def ivs_g8_1_18 : List AQInterval := [⟨13, 282, 4, 2346270, 2940936, 0, 0, 0⟩, ⟨13, 268, 3, 2940937, 2960083, 199646839094, 199166144348, 0⟩, ⟨13, 268, 3, 2960084, 3658533, 143892697837, 143198238599, 0⟩, ⟨13, 268, 3, 3658534, 3694196, 37222919514, 36790272090, 0⟩, ⟨13, 271, 3, 3694197, 3930000, 0, 0, 0⟩]
private def mask_g8_1_18 (i : Nat) : Bool := (i == 13)
private def pTbl_g8_1_18 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_85_42, tailRank_85_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_1_18 : Nat → Nat × Nat × Nat × Nat
  | 13 => (455026, 73529742, 25112516, 14146733744)
  | _ => (0, 0, 0, 0)
theorem standard_L3_g8_1_18 : checkProfileCanon false 18 8 1 ivs_g8_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1_18) (ySt := yStLit)
    (pSt := pSt_g8_1_18) (mask := mask_g8_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_1_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_42.symm)
    (by
      intro i hi
      simp only [mask_g8_1_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_282_85_42.symm)
    (by decide +kernel)

private def ivs_g7_1_19 : List AQInterval := [⟨13, 286, 4, 2479942, 2932764, 111729715608, 110811722583, 0⟩, ⟨8, 254, 3, 2932765, 3490269, 70890005480, 70294982780, 0⟩, ⟨8, 254, 3, 3490270, 3539549, 27647077056, 27275180160, 0⟩, ⟨8, 259, 3, 3539550, 3930000, 0, 0, 0⟩]
private def mask_g7_1_19 (i : Nat) : Bool := (i == 8) || (i == 13)
private def pTbl_g7_1_19 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_42, tailRank_81_42)
  | 13 => (baseRank_86_42, tailRank_86_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_1_19 : Nat → Nat × Nat × Nat × Nat
  | 8 => (388311, 59067470, 20410005, 10685971450)
  | 13 => (462465, 74607150, 25808084, 14311729560)
  | _ => (0, 0, 0, 0)
theorem standard_L3_g7_1_19 : checkProfileCanon false 19 7 1 ivs_g7_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1_19) (ySt := yStLit)
    (pSt := pSt_g7_1_19) (mask := mask_g7_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_1_19, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_81_42.symm
      · exact rank_eq_86_42.symm)
    (by
      intro i hi
      simp only [mask_g7_1_19, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_265_81_42.symm
      · exact groupStats_281_86_42.symm)
    (by decide +kernel)

private def ivs_g8_1_19 : List AQInterval := [⟨12, 293, 4, 2477341, 2867056, 30545345792, 29488593327, 0⟩, ⟨13, 263, 3, 2867057, 3237633, 175041001269, 174343450562, 0⟩, ⟨13, 264, 3, 3237634, 3340534, 104470906054, 104026240646, 0⟩, ⟨13, 271, 3, 3340535, 3930000, 0, 0, 0⟩]
private def mask_g8_1_19 (i : Nat) : Bool := (i == 12) || (i == 13)
private def pTbl_g8_1_19 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_92_46, tailRank_92_46)
  | 13 => (baseRank_85_42, tailRank_85_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_1_19 : Nat → Nat × Nat × Nat × Nat
  | 12 => (532369, 87966798, 31752213, 17209638628)
  | 13 => (453134, 72996198, 25005618, 13996274336)
  | _ => (0, 0, 0, 0)
theorem standard_L3_g8_1_19 : checkProfileCanon false 19 8 1 ivs_g8_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1_19) (ySt := yStLit)
    (pSt := pSt_g8_1_19) (mask := mask_g8_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_1_19, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_92_46.symm
      · exact rank_eq_85_42.symm)
    (by
      intro i hi
      simp only [mask_g8_1_19, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_286_92_46.symm
      · exact groupStats_281_85_42.symm)
    (by decide +kernel)

private def ivs_g7_1_20 : List AQInterval := [⟨13, 288, 4, 2611013, 3400035, 24188557921, 23279253356, 0⟩, ⟨13, 288, 4, 3400036, 3426008, 0, 0, 0⟩, ⟨13, 271, 3, 3426009, 3930000, 89854919514, 89417048364, 0⟩]
private def mask_g7_1_20 (i : Nat) : Bool := (i == 13)
private def pTbl_g7_1_20 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_86_42, tailRank_86_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_1_20 : Nat → Nat × Nat × Nat × Nat
  | 13 => (460530, 74063415, 25697488, 14158940025)
  | _ => (0, 0, 0, 0)
theorem standard_L3_g7_1_20 : checkProfileCanon false 20 7 1 ivs_g7_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1_20) (ySt := yStLit)
    (pSt := pSt_g7_1_20) (mask := mask_g7_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_1_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_42.symm)
    (by
      intro i hi
      simp only [mask_g7_1_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_280_86_42.symm)
    (by decide +kernel)

private def ivs_g8_1_20 : List AQInterval := [⟨12, 294, 4, 2608412, 3348884, 0, 0, 6720⟩, ⟨12, 275, 3, 3348885, 3930000, 66258312217, 65461445450, 0⟩]
private def mask_g8_1_20 (i : Nat) : Bool := (i == 12)
private def pTbl_g8_1_20 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_92_46, tailRank_92_46)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_1_20 : Nat → Nat × Nat × Nat × Nat
  | 12 => (530160, 87335024, 31617088, 17028951264)
  | _ => (0, 0, 0, 0)
theorem standard_L3_g8_1_20 : checkProfileCanon false 20 8 1 ivs_g8_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1_20) (ySt := yStLit)
    (pSt := pSt_g8_1_20) (mask := mask_g8_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_1_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_92_46.symm)
    (by
      intro i hi
      simp only [mask_g8_1_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_285_92_46.symm)
    (by decide +kernel)

private def ivs_g7_1_21 : List AQInterval := [⟨13, 292, 4, 2742084, 3532202, 0, 0, 0⟩, ⟨13, 293, 4, 3532203, 3549708, 0, 0, 0⟩, ⟨13, 272, 3, 3549709, 3930000, 35529709360, 34804720478, 0⟩]
private def mask_g7_1_21 (i : Nat) : Bool := (i == 13)
private def pTbl_g7_1_21 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_86_42, tailRank_86_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_1_21 : Nat → Nat × Nat × Nat × Nat
  | 13 => (458595, 73521615, 25586892, 14007236025)
  | _ => (0, 0, 0, 0)
theorem standard_L3_g7_1_21 : checkProfileCanon false 21 7 1 ivs_g7_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1_21) (ySt := yStLit)
    (pSt := pSt_g7_1_21) (mask := mask_g7_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_1_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_42.symm)
    (by
      intro i hi
      simp only [mask_g7_1_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_279_86_42.symm)
    (by decide +kernel)

private def ivs_g8_1_21 : List AQInterval := [⟨8, 258, 3, 2739483, 3506255, 60015204301, 59422340249, 0⟩, ⟨8, 258, 3, 3506256, 3558348, 0, 0, 0⟩, ⟨8, 262, 3, 3558349, 3930000, 0, 0, 0⟩]
private def mask_g8_1_21 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_1_21 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_42, tailRank_80_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_1_21 : Nat → Nat × Nat × Nat × Nat
  | 8 => (376544, 56811076, 19550440, 10198364764)
  | _ => (0, 0, 0, 0)
theorem standard_L3_g8_1_21 : checkProfileCanon false 21 8 1 ivs_g8_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1_21) (ySt := yStLit)
    (pSt := pSt_g8_1_21) (mask := mask_g8_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_1_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_42.symm)
    (by
      intro i hi
      simp only [mask_g8_1_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_263_80_42.symm)
    (by decide +kernel)

private def ivs_g7_1_22 : List AQInterval := [⟨12, 300, 4, 2873155, 3549200, 84538093414, 83772788177, 0⟩, ⟨13, 272, 3, 3549201, 3930000, 93890912783, 93449968853, 0⟩]
private def mask_g7_1_22 (i : Nat) : Bool := (i == 12) || (i == 13)
private def pTbl_g7_1_22 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_93_46, tailRank_93_46)
  | 13 => (baseRank_86_42, tailRank_86_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_1_22 : Nat → Nat × Nat × Nat × Nat
  | 12 => (535800, 87849016, 32282232, 17022468272)
  | 13 => (456660, 72981750, 25476296, 13856613690)
  | _ => (0, 0, 0, 0)
theorem standard_L3_g7_1_22 : checkProfileCanon false 22 7 1 ivs_g7_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1_22) (ySt := yStLit)
    (pSt := pSt_g7_1_22) (mask := mask_g7_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_1_22, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_93_46.symm
      · exact rank_eq_86_42.symm)
    (by
      intro i hi
      simp only [mask_g7_1_22, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_283_93_46.symm
      · exact groupStats_278_86_42.symm)
    (by decide +kernel)

private def ivs_g8_1_22 : List AQInterval := [⟨8, 262, 3, 2870554, 3754285, 44493014316, 43903231418, 0⟩, ⟨8, 262, 3, 3754286, 3798120, 0, 0, 0⟩, ⟨8, 262, 3, 3798121, 3930000, 0, 0, 0⟩]
private def mask_g8_1_22 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_1_22 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_42, tailRank_80_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_1_22 : Nat → Nat × Nat × Nat × Nat
  | 8 => (374863, 56368973, 19461060, 10082091675)
  | _ => (0, 0, 0, 0)
theorem standard_L3_g8_1_22 : checkProfileCanon false 22 8 1 ivs_g8_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1_22) (ySt := yStLit)
    (pSt := pSt_g8_1_22) (mask := mask_g8_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_1_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_42.symm)
    (by
      intro i hi
      simp only [mask_g8_1_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_262_80_42.symm)
    (by decide +kernel)

private def ivs_g7_1_23 : List AQInterval := [⟨12, 304, 4, 3004226, 3464440, 54045345792, 52986260952, 0⟩, ⟨13, 273, 3, 3464441, 3930000, 133954081559, 133260608729, 0⟩]
private def mask_g7_1_23 (i : Nat) : Bool := (i == 12) || (i == 13)
private def pTbl_g7_1_23 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_93_46, tailRank_93_46)
  | 13 => (baseRank_86_42, tailRank_86_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_1_23 : Nat → Nat × Nat × Nat × Nat
  | 12 => (533544, 87210568, 32142736, 16841787488)
  | 13 => (454725, 72443820, 25365700, 13707069150)
  | _ => (0, 0, 0, 0)
theorem standard_L3_g7_1_23 : checkProfileCanon false 23 7 1 ivs_g7_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1_23) (ySt := yStLit)
    (pSt := pSt_g7_1_23) (mask := mask_g7_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_1_23, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_93_46.symm
      · exact rank_eq_86_42.symm)
    (by
      intro i hi
      simp only [mask_g7_1_23, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_282_93_46.symm
      · exact groupStats_277_86_42.symm)
    (by decide +kernel)

private def ivs_g8_1_23 : List AQInterval := [⟨8, 264, 3, 3001625, 3930000, 23568613102, 22982983698, 0⟩]
private def mask_g8_1_23 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_1_23 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_42, tailRank_80_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_1_23 : Nat → Nat × Nat × Nat × Nat
  | 8 => (373182, 55928551, 19371680, 9966701111)
  | _ => (0, 0, 0, 0)
theorem standard_L3_g8_1_23 : checkProfileCanon false 23 8 1 ivs_g8_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1_23) (ySt := yStLit)
    (pSt := pSt_g8_1_23) (mask := mask_g8_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_1_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_42.symm)
    (by
      intro i hi
      simp only [mask_g8_1_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_261_80_42.symm)
    (by decide +kernel)

private def ivs_g7_1_24 : List AQInterval := [⟨12, 306, 4, 3135297, 3911743, 0, 0, 0⟩, ⟨12, 307, 4, 3911744, 3924069, 0, 0, 0⟩, ⟨12, 308, 4, 3924070, 3926413, 0, 0, 0⟩, ⟨12, 292, 3, 3926414, 3930000, 241442618172, 240870069139, 0⟩]
private def mask_g7_1_24 (i : Nat) : Bool := (i == 12)
private def pTbl_g7_1_24 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_93_46, tailRank_93_46)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_1_24 : Nat → Nat × Nat × Nat × Nat
  | 12 => (531288, 86574376, 32003240, 16662381344)
  | _ => (0, 0, 0, 0)
theorem standard_L3_g7_1_24 : checkProfileCanon false 24 7 1 ivs_g7_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1_24) (ySt := yStLit)
    (pSt := pSt_g7_1_24) (mask := mask_g7_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_1_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_93_46.symm)
    (by
      intro i hi
      simp only [mask_g7_1_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_281_93_46.symm)
    (by decide +kernel)

private def ivs_g8_1_24 : List AQInterval := [⟨8, 263, 3, 3132696, 3930000, 0, 0, 0⟩]
private def mask_g8_1_24 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_1_24 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_42, tailRank_80_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_1_24 : Nat → Nat × Nat × Nat × Nat
  | 8 => (371501, 55489810, 19282300, 9852189710)
  | _ => (0, 0, 0, 0)
theorem standard_L3_g8_1_24 : checkProfileCanon false 24 8 1 ivs_g8_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1_24) (ySt := yStLit)
    (pSt := pSt_g8_1_24) (mask := mask_g8_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_1_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_42.symm)
    (by
      intro i hi
      simp only [mask_g8_1_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_260_80_42.symm)
    (by decide +kernel)

private def ivs_g7_1_25 : List AQInterval := [⟨8, 263, 3, 3266368, 3876727, 60756040464, 60163029356, 0⟩, ⟨8, 263, 3, 3876728, 3922191, 5011058850, 4636427418, 0⟩, ⟨8, 261, 3, 3922192, 3930000, 0, 0, 0⟩]
private def mask_g7_1_25 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_1_25 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_42, tailRank_81_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_1_25 : Nat → Nat × Nat × Nat × Nat
  | 8 => (377979, 56355320, 19853799, 9974001940)
  | _ => (0, 0, 0, 0)
theorem standard_L3_g7_1_25 : checkProfileCanon false 25 7 1 ivs_g7_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1_25) (ySt := yStLit)
    (pSt := pSt_g7_1_25) (mask := mask_g7_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_1_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_42.symm)
    (by
      intro i hi
      simp only [mask_g7_1_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_259_81_42.symm)
    (by decide +kernel)

private def ivs_g8_1_25 : List AQInterval := [⟨8, 264, 3, 3263767, 3930000, 0, 0, 0⟩]
private def mask_g8_1_25 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_1_25 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_42, tailRank_80_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_1_25 : Nat → Nat × Nat × Nat × Nat
  | 8 => (369820, 55052750, 19192920, 9738554110)
  | _ => (0, 0, 0, 0)
theorem standard_L3_g8_1_25 : checkProfileCanon false 25 8 1 ivs_g8_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1_25) (ySt := yStLit)
    (pSt := pSt_g8_1_25) (mask := mask_g8_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_1_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_42.symm)
    (by
      intro i hi
      simp only [mask_g8_1_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_259_80_42.symm)
    (by decide +kernel)

private def ivs_g7_1_26 : List AQInterval := [⟨8, 262, 3, 3397439, 3930000, 23301040571, 22715464280, 0⟩]
private def mask_g7_1_26 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_1_26 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_42, tailRank_81_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_1_26 : Nat → Nat × Nat × Nat × Nat
  | 8 => (376257, 55909322, 19761098, 9858488458)
  | _ => (0, 0, 0, 0)
theorem standard_L3_g7_1_26 : checkProfileCanon false 26 7 1 ivs_g7_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1_26) (ySt := yStLit)
    (pSt := pSt_g7_1_26) (mask := mask_g7_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_1_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_42.symm)
    (by
      intro i hi
      simp only [mask_g7_1_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_258_81_42.symm)
    (by decide +kernel)

private def ivs_g8_1_26 : List AQInterval := [⟨8, 264, 3, 3394838, 3930000, 0, 0, 0⟩]
private def mask_g8_1_26 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_1_26 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_42, tailRank_80_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_1_26 : Nat → Nat × Nat × Nat × Nat
  | 8 => (368139, 54617371, 19103540, 9625790949)
  | _ => (0, 0, 0, 0)
theorem standard_L3_g8_1_26 : checkProfileCanon false 26 8 1 ivs_g8_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1_26) (ySt := yStLit)
    (pSt := pSt_g8_1_26) (mask := mask_g8_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_1_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_42.symm)
    (by
      intro i hi
      simp only [mask_g8_1_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_258_80_42.symm)
    (by decide +kernel)

private def ivs_g7_1_27 : List AQInterval := [⟨8, 263, 3, 3528510, 3930000, 18490380928, 17905759553, 0⟩]
private def mask_g7_1_27 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_1_27 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_42, tailRank_81_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_1_27 : Nat → Nat × Nat × Nat × Nat
  | 8 => (374535, 55465046, 19668397, 9743865250)
  | _ => (0, 0, 0, 0)
theorem standard_L3_g7_1_27 : checkProfileCanon false 27 7 1 ivs_g7_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1_27) (ySt := yStLit)
    (pSt := pSt_g7_1_27) (mask := mask_g7_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_1_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_42.symm)
    (by
      intro i hi
      simp only [mask_g7_1_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_257_81_42.symm)
    (by decide +kernel)

private def ivs_g8_1_27 : List AQInterval := [⟨8, 265, 3, 3525909, 3930000, 0, 0, 0⟩]
private def mask_g8_1_27 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_1_27 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_42, tailRank_80_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_1_27 : Nat → Nat × Nat × Nat × Nat
  | 8 => (366458, 54183673, 19014160, 9513896865)
  | _ => (0, 0, 0, 0)
theorem standard_L3_g8_1_27 : checkProfileCanon false 27 8 1 ivs_g8_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1_27) (ySt := yStLit)
    (pSt := pSt_g8_1_27) (mask := mask_g8_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_1_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_42.symm)
    (by
      intro i hi
      simp only [mask_g8_1_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_257_80_42.symm)
    (by decide +kernel)

private def ivs_g7_1_28 : List AQInterval := [⟨8, 263, 3, 3659581, 3930000, 0, 0, 0⟩]
private def mask_g7_1_28 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_1_28 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_42, tailRank_81_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_1_28 : Nat → Nat × Nat × Nat × Nat
  | 8 => (372813, 55022492, 19575696, 9630128872)
  | _ => (0, 0, 0, 0)
theorem standard_L3_g7_1_28 : checkProfileCanon false 28 7 1 ivs_g7_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1_28) (ySt := yStLit)
    (pSt := pSt_g7_1_28) (mask := mask_g7_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_1_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_42.symm)
    (by
      intro i hi
      simp only [mask_g7_1_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_256_81_42.symm)
    (by decide +kernel)

private def ivs_g8_1_28 : List AQInterval := [⟨8, 266, 3, 3656980, 3930000, 0, 0, 0⟩]
private def mask_g8_1_28 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_1_28 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_42, tailRank_80_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_1_28 : Nat → Nat × Nat × Nat × Nat
  | 8 => (364777, 53751656, 18924780, 9402868496)
  | _ => (0, 0, 0, 0)
theorem standard_L3_g8_1_28 : checkProfileCanon false 28 8 1 ivs_g8_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1_28) (ySt := yStLit)
    (pSt := pSt_g8_1_28) (mask := mask_g8_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_1_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_42.symm)
    (by
      intro i hi
      simp only [mask_g8_1_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_256_80_42.symm)
    (by decide +kernel)

private def ivs_g7_1_6 : List AQInterval := [⟨8, 245, 5, 776019, 1572018, 35903432796, 34928054240, 0⟩, ⟨8, 245, 5, 1572019, 1590228, 0, 0, 0⟩, ⟨8, 245, 4, 1590229, 2252316, 53007762920, 52222639499, 0⟩, ⟨8, 245, 4, 2252317, 2277945, 760773456, 273684231, 0⟩, ⟨8, 195, 0, 2277946, 3930000, 490770000000, 490672582155, 0⟩]
private def mask_g7_1_6 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_1_6 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_42, tailRank_81_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_1_6 : Nat → Nat × Nat × Nat × Nat
  | 8 => (410697, 65156462, 21615118, 12342490678)
  | _ => (0, 0, 0, 0)
theorem standard_L3_g7_1_6 : checkProfileCanon false 6 7 1 ivs_g7_1_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1_6) (ySt := yStLit)
    (pSt := pSt_g7_1_6) (mask := mask_g7_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_1_6, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_42.symm)
    (by
      intro i hi
      simp only [mask_g7_1_6, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_278_81_42.symm)
    (by decide +kernel)

private def ivs_g7_1_7 : List AQInterval := [⟨8, 249, 5, 907090, 1712143, 15610730965, 14639380511, 0⟩, ⟨8, 249, 5, 1712144, 1732191, 0, 0, 0⟩, ⟨8, 249, 4, 1732192, 2430218, 39261406573, 38479011804, 0⟩, ⟨8, 249, 4, 2430219, 2454379, 0, 0, 0⟩, ⟨8, 195, 0, 2454380, 3930000, 460535121643, 460684215973, 0⟩]
private def mask_g7_1_7 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_1_7 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_42, tailRank_81_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_1_7 : Nat → Nat × Nat × Nat × Nat
  | 8 => (408975, 64677746, 21522417, 12209407630)
  | _ => (0, 0, 0, 0)
theorem standard_L3_g7_1_7 : checkProfileCanon false 7 7 1 ivs_g7_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1_7) (ySt := yStLit)
    (pSt := pSt_g7_1_7) (mask := mask_g7_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_1_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_42.symm)
    (by
      intro i hi
      simp only [mask_g7_1_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_277_81_42.symm)
    (by decide +kernel)

private def ivs_g8_1_7 : List AQInterval := [⟨8, 237, 4, 904489, 1653764, 78534465389, 77744274918, 0⟩, ⟨8, 238, 4, 1653765, 1685493, 4336733014, 3832878479, 0⟩, ⟨8, 251, 4, 1685494, 2420653, 0, 0, 0⟩, ⟨8, 251, 3, 2420654, 2439425, 91368986656, 90948552143, 0⟩, ⟨8, 213, 1, 2439426, 3930000, 337103621141, 336862884327, 0⟩]
private def mask_g8_1_7 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_1_7 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_42, tailRank_80_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_1_7 : Nat → Nat × Nat × Nat × Nat
  | 8 => (400078, 63177023, 20801760, 11920735855)
  | _ => (0, 0, 0, 0)
theorem standard_L3_g8_1_7 : checkProfileCanon false 7 8 1 ivs_g8_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1_7) (ySt := yStLit)
    (pSt := pSt_g8_1_7) (mask := mask_g8_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_1_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_42.symm)
    (by
      intro i hi
      simp only [mask_g8_1_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_277_80_42.symm)
    (by decide +kernel)

private def ivs_g7_1_8 : List AQInterval := [⟨8, 253, 5, 1038161, 1816010, 891970085, 0, 0⟩, ⟨8, 254, 5, 1816011, 1829684, 0, 0, 0⟩, ⟨8, 252, 4, 1829685, 1829983, 52150652846, 51605480536, 0⟩, ⟨8, 252, 4, 1829984, 2531616, 39205652303, 38423268601, 0⟩, ⟨8, 252, 4, 2531617, 2559395, 0, 0, 0⟩, ⟨8, 197, 0, 2559396, 3930000, 490770000000, 490672582155, 0⟩]
private def mask_g7_1_8 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_1_8 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_42, tailRank_81_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_1_8 : Nat → Nat × Nat × Nat × Nat
  | 8 => (407253, 64200752, 21429716, 12077280292)
  | _ => (0, 0, 0, 0)
theorem standard_L3_g7_1_8 : checkProfileCanon false 8 7 1 ivs_g7_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1_8) (ySt := yStLit)
    (pSt := pSt_g7_1_8) (mask := mask_g7_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_1_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_42.symm)
    (by
      intro i hi
      simp only [mask_g7_1_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_276_81_42.symm)
    (by decide +kernel)

private def ivs_g8_1_8 : List AQInterval := [⟨8, 242, 4, 1035560, 1885894, 59482874963, 58696466233, 0⟩, ⟨8, 242, 4, 1885895, 1911727, 0, 0, 0⟩, ⟨8, 256, 4, 1911728, 2561740, 0, 0, 0⟩, ⟨8, 257, 4, 2561741, 2580378, 0, 0, 0⟩, ⟨8, 215, 1, 2580379, 3930000, 349551682243, 349356146642, 0⟩]
private def mask_g8_1_8 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_1_8 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_42, tailRank_80_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_1_8 : Nat → Nat × Nat × Nat × Nat
  | 8 => (398397, 62711386, 20712380, 11791754406)
  | _ => (0, 0, 0, 0)
theorem standard_L3_g8_1_8 : checkProfileCanon false 8 8 1 ivs_g8_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1_8) (ySt := yStLit)
    (pSt := pSt_g8_1_8) (mask := mask_g8_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_1_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_42.symm)
    (by
      intro i hi
      simp only [mask_g8_1_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_276_80_42.symm)
    (by decide +kernel)

private def ivs_g7_1_9 : List AQInterval := [⟨8, 253, 5, 1169232, 1766470, 0, 0, 0⟩, ⟨8, 250, 4, 1766471, 1781439, 71712637018, 71157297935, 0⟩, ⟨8, 250, 4, 1781440, 2440722, 36476905444, 35695063399, 0⟩, ⟨8, 250, 4, 2440723, 2465689, 0, 0, 0⟩, ⟨8, 238, 3, 2465690, 2603363, 94895083128, 94512248088, 0⟩, ⟨8, 231, 2, 2603364, 3899121, 222067121414, 221635740400, 0⟩, ⟨8, 174, 0, 3899122, 3930000, 0, 0, 0⟩]
private def mask_g7_1_9 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_1_9 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_42, tailRank_81_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_1_9 : Nat → Nat × Nat × Nat × Nat
  | 8 => (405531, 63725480, 21337015, 11946105220)
  | _ => (0, 0, 0, 0)
theorem standard_L3_g7_1_9 : checkProfileCanon false 9 7 1 ivs_g7_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1_9) (ySt := yStLit)
    (pSt := pSt_g7_1_9) (mask := mask_g7_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_1_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_42.symm)
    (by
      intro i hi
      simp only [mask_g7_1_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_275_81_42.symm)
    (by decide +kernel)

private def ivs_g8_1_9 : List AQInterval := [⟨8, 247, 4, 1166631, 2070431, 47444537450, 46660518330, 0⟩, ⟨8, 247, 4, 2070432, 2095187, 0, 0, 0⟩, ⟨8, 241, 3, 2095188, 2782876, 84716580563, 84118813287, 0⟩, ⟨8, 241, 3, 2782877, 2825957, 42251083128, 41878697922, 0⟩, ⟨8, 201, 0, 2825958, 3930000, 490852000000, 490754565878, 0⟩]
private def mask_g8_1_9 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_1_9 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_42, tailRank_80_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_1_9 : Nat → Nat × Nat × Nat × Nat
  | 8 => (396716, 62247430, 20623000, 11663702550)
  | _ => (0, 0, 0, 0)
theorem standard_L3_g8_1_9 : checkProfileCanon false 9 8 1 ivs_g8_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1_9) (ySt := yStLit)
    (pSt := pSt_g8_1_9) (mask := mask_g8_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_1_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_42.symm)
    (by
      intro i hi
      simp only [mask_g8_1_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_275_80_42.symm)
    (by decide +kernel)

theorem groupLo_7_1_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 28) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 7 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => exact ⟨ivs_g7_1_6, standard_L3_g7_1_6⟩
  | 7 => exact ⟨ivs_g7_1_7, standard_L3_g7_1_7⟩
  | 8 => exact ⟨ivs_g7_1_8, standard_L3_g7_1_8⟩
  | 9 => exact ⟨ivs_g7_1_9, standard_L3_g7_1_9⟩
  | 10 => exact ⟨ivs_g7_1_10, standard_L3_g7_1_10⟩
  | 11 => exact ⟨ivs_g7_1_11, standard_L3_g7_1_11⟩
  | 12 => exact ⟨ivs_g7_1_12, standard_L3_g7_1_12⟩
  | 13 => exact ⟨ivs_g7_1_13, standard_L3_g7_1_13⟩
  | 14 => exact ⟨ivs_g7_1_14, standard_L3_g7_1_14⟩
  | 15 => exact ⟨ivs_g7_1_15, standard_L3_g7_1_15⟩
  | 16 => exact ⟨ivs_g7_1_16, standard_L3_g7_1_16⟩
  | 17 => exact ⟨ivs_g7_1_17, standard_L3_g7_1_17⟩
  | 18 => exact ⟨ivs_g7_1_18, standard_L3_g7_1_18⟩
  | 19 => exact ⟨ivs_g7_1_19, standard_L3_g7_1_19⟩
  | 20 => exact ⟨ivs_g7_1_20, standard_L3_g7_1_20⟩
  | 21 => exact ⟨ivs_g7_1_21, standard_L3_g7_1_21⟩
  | 22 => exact ⟨ivs_g7_1_22, standard_L3_g7_1_22⟩
  | 23 => exact ⟨ivs_g7_1_23, standard_L3_g7_1_23⟩
  | 24 => exact ⟨ivs_g7_1_24, standard_L3_g7_1_24⟩
  | 25 => exact ⟨ivs_g7_1_25, standard_L3_g7_1_25⟩
  | 26 => exact ⟨ivs_g7_1_26, standard_L3_g7_1_26⟩
  | 27 => exact ⟨ivs_g7_1_27, standard_L3_g7_1_27⟩
  | 28 => exact ⟨ivs_g7_1_28, standard_L3_g7_1_28⟩
  | _ + 29 => omega

theorem groupLo_8_1_ok (d : Nat) (hd1 : 7 ≤ d) (hd2 : d ≤ 28) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 8 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => exact ⟨ivs_g8_1_7, standard_L3_g8_1_7⟩
  | 8 => exact ⟨ivs_g8_1_8, standard_L3_g8_1_8⟩
  | 9 => exact ⟨ivs_g8_1_9, standard_L3_g8_1_9⟩
  | 10 => exact ⟨ivs_g8_1_10, standard_L3_g8_1_10⟩
  | 11 => exact ⟨ivs_g8_1_11, standard_L3_g8_1_11⟩
  | 12 => exact ⟨ivs_g8_1_12, standard_L3_g8_1_12⟩
  | 13 => exact ⟨ivs_g8_1_13, standard_L3_g8_1_13⟩
  | 14 => exact ⟨ivs_g8_1_14, standard_L3_g8_1_14⟩
  | 15 => exact ⟨ivs_g8_1_15, standard_L3_g8_1_15⟩
  | 16 => exact ⟨ivs_g8_1_16, standard_L3_g8_1_16⟩
  | 17 => exact ⟨ivs_g8_1_17, standard_L3_g8_1_17⟩
  | 18 => exact ⟨ivs_g8_1_18, standard_L3_g8_1_18⟩
  | 19 => exact ⟨ivs_g8_1_19, standard_L3_g8_1_19⟩
  | 20 => exact ⟨ivs_g8_1_20, standard_L3_g8_1_20⟩
  | 21 => exact ⟨ivs_g8_1_21, standard_L3_g8_1_21⟩
  | 22 => exact ⟨ivs_g8_1_22, standard_L3_g8_1_22⟩
  | 23 => exact ⟨ivs_g8_1_23, standard_L3_g8_1_23⟩
  | 24 => exact ⟨ivs_g8_1_24, standard_L3_g8_1_24⟩
  | 25 => exact ⟨ivs_g8_1_25, standard_L3_g8_1_25⟩
  | 26 => exact ⟨ivs_g8_1_26, standard_L3_g8_1_26⟩
  | 27 => exact ⟨ivs_g8_1_27, standard_L3_g8_1_27⟩
  | 28 => exact ⟨ivs_g8_1_28, standard_L3_g8_1_28⟩
  | _ + 29 => omega

end Koala7000.Anchor25QCert
