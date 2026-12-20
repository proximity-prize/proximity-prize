import ProximityPrize.SubmissionLower.Anchor25QCertBanks
import ProximityPrize.SubmissionLower.AnchorRankGroup18
import ProximityPrize.SubmissionLower.AnchorRankGroup21
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup29
import ProximityPrize.SubmissionLower.AnchorRankGroup5
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank2
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank6
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank7
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank8

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

private def ivs_g7_3_10 : List AQInterval := [⟨8, 251, 5, 1300303, 1679798, 0, 0, 0⟩, ⟨8, 247, 4, 1679799, 1692547, 67874660792, 67329521830, 0⟩, ⟨8, 247, 4, 1692548, 2277345, 45094245469, 44310692882, 0⟩, ⟨8, 247, 4, 2277346, 2299710, 2824757268, 2330831703, 0⟩, ⟨8, 264, 4, 2299711, 3038009, 0, 0, 0⟩, ⟨8, 264, 3, 3038010, 3058119, 0, 0, 0⟩, ⟨8, 192, 0, 3058120, 3930000, 0, 0, 0⟩]
private def mask_g7_3_10 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_3_10 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_40, tailRank_81_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_10 : Nat → Nat × Nat × Nat × Nat
  | 8 => (403809, 63251930, 21244314, 11815878970)
  | _ => (0, 0, 0, 0)
theorem standard_L8_g7_3_10 : checkProfileCanon false 10 7 3 ivs_g7_3_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_10) (ySt := yStLit)
    (pSt := pSt_g7_3_10) (mask := mask_g7_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_40.symm)
    (by
      intro i hi
      simp only [mask_g7_3_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_274_81_40.symm)
    (by decide +kernel)

private def ivs_g8_3_10 : List AQInterval := [⟨8, 251, 4, 1297702, 2229172, 32710560730, 31929466304, 0⟩, ⟨8, 251, 4, 2229173, 2253732, 0, 0, 0⟩, ⟨8, 245, 3, 2253733, 3047827, 71299896598, 70704792534, 0⟩, ⟨8, 245, 3, 3047828, 3084993, 12747095272, 12385387778, 0⟩, ⟨8, 196, 0, 3084994, 3930000, 467318000000, 467225237377, 0⟩]
private def mask_g8_3_10 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_3_10 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_40, tailRank_80_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_10 : Nat → Nat × Nat × Nat × Nat
  | 8 => (395035, 61785155, 20533620, 11536576925)
  | _ => (0, 0, 0, 0)
theorem standard_L8_g8_3_10 : checkProfileCanon false 10 8 3 ivs_g8_3_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_10) (ySt := yStLit)
    (pSt := pSt_g8_3_10) (mask := mask_g8_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_40.symm)
    (by
      intro i hi
      simp only [mask_g8_3_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_274_80_40.symm)
    (by decide +kernel)

private def ivs_g7_3_11 : List AQInterval := [⟨8, 253, 5, 1431374, 1618343, 0, 0, 0⟩, ⟨8, 245, 4, 1618344, 1626417, 65426676740, 64888355062, 0⟩, ⟨8, 245, 4, 1626418, 2119823, 62511251717, 61724241855, 0⟩, ⟨8, 246, 4, 2119824, 2171480, 1790765361, 1300257966, 0⟩, ⟨8, 261, 4, 2171481, 2876529, 14326712614, 13549267383, 0⟩, ⟨8, 261, 4, 2876530, 2903606, 0, 0, 0⟩, ⟨8, 231, 2, 2903607, 3930000, 178231482601, 177808802962, 0⟩]
private def mask_g7_3_11 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_3_11 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_40, tailRank_81_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_11 : Nat → Nat × Nat × Nat × Nat
  | 8 => (402087, 62780102, 21151613, 11686598098)
  | _ => (0, 0, 0, 0)
theorem standard_L8_g7_3_11 : checkProfileCanon false 11 7 3 ivs_g7_3_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_11) (ySt := yStLit)
    (pSt := pSt_g7_3_11) (mask := mask_g7_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_40.symm)
    (by
      intro i hi
      simp only [mask_g7_3_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_273_81_40.symm)
    (by decide +kernel)

private def ivs_g8_3_11 : List AQInterval := [⟨8, 254, 4, 1428773, 2373715, 14576839240, 13799344359, 0⟩, ⟨8, 254, 4, 2373716, 2396124, 0, 0, 0⟩, ⟨8, 248, 3, 2396125, 3259084, 53812318765, 53220685985, 0⟩, ⟨8, 248, 3, 3259085, 3294319, 0, 0, 0⟩, ⟨8, 195, 0, 3294320, 3930000, 450014310503, 450043055417, 0⟩]
private def mask_g8_3_11 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_3_11 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_40, tailRank_80_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_11 : Nat → Nat × Nat × Nat × Nat
  | 8 => (393354, 61324561, 20444240, 11410374169)
  | _ => (0, 0, 0, 0)
theorem standard_L8_g8_3_11 : checkProfileCanon false 11 8 3 ivs_g8_3_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_11) (ySt := yStLit)
    (pSt := pSt_g8_3_11) (mask := mask_g8_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_40.symm)
    (by
      intro i hi
      simp only [mask_g8_3_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_273_80_40.symm)
    (by decide +kernel)

private def ivs_g7_3_12 : List AQInterval := [⟨8, 257, 5, 1562445, 1624382, 0, 0, 0⟩, ⟨8, 246, 4, 1624383, 1630426, 66462668757, 65920972182, 0⟩, ⟨8, 246, 4, 1630427, 2127345, 64587892878, 63800470802, 0⟩, ⟨8, 247, 4, 2127346, 2184909, 2824757268, 2330831703, 0⟩, ⟨8, 261, 4, 2184910, 2887996, 3271762776, 2496511952, 0⟩, ⟨8, 261, 4, 2887997, 2894854, 102713742, 0, 0⟩, ⟨8, 262, 4, 2894855, 2913845, 102713742, 0, 0⟩, ⟨8, 244, 3, 2913846, 2980088, 67343083128, 66965717160, 0⟩, ⟨8, 234, 2, 2980089, 3930000, 209405900429, 208655187110, 0⟩]
private def mask_g7_3_12 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_3_12 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_40, tailRank_81_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_12 : Nat → Nat × Nat × Nat × Nat
  | 8 => (400365, 62309996, 21058912, 11558259160)
  | _ => (0, 0, 0, 0)
theorem standard_L8_g7_3_12 : checkProfileCanon false 12 7 3 ivs_g7_3_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_12) (ySt := yStLit)
    (pSt := pSt_g7_3_12) (mask := mask_g7_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_40.symm)
    (by
      intro i hi
      simp only [mask_g7_3_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_272_81_40.symm)
    (by decide +kernel)

private def ivs_g8_3_12 : List AQInterval := [⟨8, 257, 4, 1559844, 2488962, 0, 0, 0⟩, ⟨8, 258, 4, 2488963, 2505630, 0, 0, 0⟩, ⟨8, 251, 3, 2505631, 3403738, 55286116424, 54694191095, 0⟩, ⟨8, 251, 3, 3403739, 3436424, 0, 0, 0⟩, ⟨8, 196, 0, 3436425, 3930000, 442274803956, 442255592313, 0⟩]
private def mask_g8_3_12 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_3_12 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_40, tailRank_80_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_12 : Nat → Nat × Nat × Nat × Nat
  | 8 => (391673, 60865648, 20354860, 11285090920)
  | _ => (0, 0, 0, 0)
theorem standard_L8_g8_3_12 : checkProfileCanon false 12 8 3 ivs_g8_3_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_12) (ySt := yStLit)
    (pSt := pSt_g8_3_12) (mask := mask_g8_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_40.symm)
    (by
      intro i hi
      simp only [mask_g8_3_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_272_80_40.symm)
    (by decide +kernel)

private def ivs_g7_3_13 : List AQInterval := [⟨8, 252, 4, 1693516, 2330749, 63972703029, 63185403069, 0⟩, ⟨8, 252, 4, 2330750, 2370361, 0, 0, 0⟩, ⟨8, 265, 4, 2370362, 3015936, 0, 0, 0⟩, ⟨8, 266, 4, 3015937, 3047863, 0, 0, 0⟩, ⟨8, 267, 4, 3047864, 3066462, 813856602, 0, 0⟩, ⟨8, 246, 3, 3066463, 3119755, 51935089200, 51563192304, 0⟩, ⟨8, 235, 2, 3119756, 3930000, 197542430209, 196861281567, 0⟩]
private def mask_g7_3_13 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_3_13 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_40, tailRank_81_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_13 : Nat → Nat × Nat × Nat × Nat
  | 8 => (398643, 61841612, 20966211, 11430858712)
  | _ => (0, 0, 0, 0)
theorem standard_L8_g7_3_13 : checkProfileCanon false 13 7 3 ivs_g7_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_13) (ySt := yStLit)
    (pSt := pSt_g7_3_13) (mask := mask_g7_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_40.symm)
    (by
      intro i hi
      simp only [mask_g7_3_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_271_81_40.symm)
    (by decide +kernel)

private def ivs_g8_3_13 : List AQInterval := [⟨8, 260, 4, 1690915, 2488926, 0, 0, 0⟩, ⟨8, 250, 3, 2488927, 2509051, 89702992608, 89285251740, 0⟩, ⟨8, 251, 3, 2509052, 3342239, 65530124303, 64936165539, 0⟩, ⟨8, 251, 3, 3342240, 3381374, 3211077056, 2844030706, 0⟩, ⟨8, 233, 2, 3381375, 3612402, 141430940518, 141015565787, 0⟩, ⟨8, 220, 1, 3612403, 3930000, 308417839659, 308105390896, 0⟩]
private def mask_g8_3_13 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_3_13 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_40, tailRank_80_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_13 : Nat → Nat × Nat × Nat × Nat
  | 8 => (389992, 60408416, 20265480, 11160723816)
  | _ => (0, 0, 0, 0)
theorem standard_L8_g8_3_13 : checkProfileCanon false 13 8 3 ivs_g8_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_13) (ySt := yStLit)
    (pSt := pSt_g8_3_13) (mask := mask_g8_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_40.symm)
    (by
      intro i hi
      simp only [mask_g8_3_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_271_80_40.symm)
    (by decide +kernel)

private def ivs_g7_3_14 : List AQInterval := [⟨8, 257, 4, 1824587, 2558258, 45247069820, 44463486897, 0⟩, ⟨8, 257, 4, 2558259, 2590399, 0, 0, 0⟩, ⟨8, 270, 4, 2590400, 3142849, 0, 0, 0⟩, ⟨8, 271, 4, 3142850, 3162077, 0, 0, 0⟩, ⟨8, 257, 3, 3162078, 3930000, 0, 0, 0⟩]
private def mask_g7_3_14 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_3_14 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_40, tailRank_81_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_14 : Nat → Nat × Nat × Nat × Nat
  | 8 => (396921, 61374950, 20873510, 11304393310)
  | _ => (0, 0, 0, 0)
theorem standard_L8_g7_3_14 : checkProfileCanon false 14 7 3 ivs_g7_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_14) (ySt := yStLit)
    (pSt := pSt_g7_3_14) (mask := mask_g7_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_40.symm)
    (by
      intro i hi
      simp only [mask_g7_3_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_270_81_40.symm)
    (by decide +kernel)

private def ivs_g8_3_14 : List AQInterval := [⟨8, 258, 4, 1821986, 2410864, 0, 0, 0⟩, ⟨8, 247, 3, 2410865, 2428028, 85325010550, 84915261689, 0⟩, ⟨8, 248, 3, 2428029, 3133941, 70326878911, 69731967991, 0⟩, ⟨8, 248, 3, 3133942, 3173075, 16659077056, 16289361278, 0⟩, ⟨8, 259, 3, 3173076, 3930000, 0, 0, 0⟩]
private def mask_g8_3_14 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_3_14 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_40, tailRank_80_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_14 : Nat → Nat × Nat × Nat × Nat
  | 8 => (388311, 59952865, 20176100, 11037269495)
  | _ => (0, 0, 0, 0)
theorem standard_L8_g8_3_14 : checkProfileCanon false 14 8 3 ivs_g8_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_14) (ySt := yStLit)
    (pSt := pSt_g8_3_14) (mask := mask_g8_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_40.symm)
    (by
      intro i hi
      simp only [mask_g8_3_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_270_80_40.symm)
    (by decide +kernel)

private def ivs_g7_3_15 : List AQInterval := [⟨8, 261, 4, 1955658, 2737316, 27540920933, 26760852681, 0⟩, ⟨8, 261, 4, 2737317, 2765810, 0, 0, 0⟩, ⟨8, 252, 3, 2765811, 3468634, 73340810603, 72745301418, 0⟩, ⟨8, 252, 3, 3468635, 3508205, 24383089200, 24016661376, 0⟩, ⟨8, 236, 2, 3508206, 3930000, 158774537216, 158340930483, 0⟩]
private def mask_g7_3_15 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_3_15 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_40, tailRank_81_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_15 : Nat → Nat × Nat × Nat × Nat
  | 8 => (395199, 60910010, 20780809, 11178859510)
  | _ => (0, 0, 0, 0)
theorem standard_L8_g7_3_15 : checkProfileCanon false 15 7 3 ivs_g7_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_15) (ySt := yStLit)
    (pSt := pSt_g7_3_15) (mask := mask_g7_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_40.symm)
    (by
      intro i hi
      simp only [mask_g7_3_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_269_81_40.symm)
    (by decide +kernel)

private def ivs_g8_3_15 : List AQInterval := [⟨13, 277, 4, 1953057, 2870658, 7799785226, 6892107247, 0⟩, ⟨13, 277, 4, 2870659, 2883423, 0, 0, 0⟩, ⟨13, 278, 4, 2883424, 2892988, 4500434746, 3570843860, 0⟩, ⟨13, 269, 3, 2892989, 3747817, 152649331323, 151954002989, 0⟩, ⟨13, 269, 3, 3747818, 3787136, 0, 0, 0⟩, ⟨13, 232, 1, 3787137, 3930000, 741407630868, 741187500720, 0⟩]
private def mask_g8_3_15 (i : Nat) : Bool := (i == 13)
private def pTbl_g8_3_15 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_85_40, tailRank_85_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_15 : Nat → Nat × Nat × Nat × Nat
  | 13 => (459241, 74902490, 25310735, 14558147160)
  | _ => (0, 0, 0, 0)
theorem standard_L8_g8_3_15 : checkProfileCanon false 15 8 3 ivs_g8_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_15) (ySt := yStLit)
    (pSt := pSt_g8_3_15) (mask := mask_g8_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_40.symm)
    (by
      intro i hi
      simp only [mask_g8_3_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_285_85_40.symm)
    (by decide +kernel)

private def ivs_g7_3_16 : List AQInterval := [⟨8, 265, 4, 2086729, 2887935, 14249209814, 13471779966, 0⟩, ⟨8, 265, 4, 2887936, 2914899, 0, 0, 0⟩, ⟨8, 256, 3, 2914900, 3713614, 65580942180, 64986973328, 0⟩, ⟨8, 256, 3, 3713615, 3748353, 12239083128, 11872655304, 0⟩, ⟨8, 222, 1, 3748354, 3930000, 331659680226, 331466895438, 0⟩]
private def mask_g7_3_16 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_3_16 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_40, tailRank_81_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_16 : Nat → Nat × Nat × Nat × Nat
  | 8 => (393477, 60446792, 20688108, 11054253868)
  | _ => (0, 0, 0, 0)
theorem standard_L8_g7_3_16 : checkProfileCanon false 16 7 3 ivs_g7_3_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_16) (ySt := yStLit)
    (pSt := pSt_g7_3_16) (mask := mask_g7_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_40.symm)
    (by
      intro i hi
      simp only [mask_g7_3_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_268_81_40.symm)
    (by decide +kernel)

private def ivs_g8_3_16 : List AQInterval := [⟨13, 281, 4, 2084128, 2926640, 0, 0, 0⟩, ⟨13, 282, 4, 2926641, 2926789, 0, 0, 0⟩, ⟨13, 269, 3, 2926790, 2946296, 187994832453, 187512657691, 0⟩, ⟨13, 270, 3, 2946297, 3791548, 147242461996, 146547670293, 0⟩, ⟨13, 270, 3, 3791549, 3825687, 0, 0, 0⟩, ⟨13, 251, 2, 3825688, 3930000, 335934492668, 335143543566, 0⟩]
private def mask_g8_3_16 (i : Nat) : Bool := (i == 13)
private def pTbl_g8_3_16 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_85_40, tailRank_85_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_16 : Nat → Nat × Nat × Nat × Nat
  | 13 => (457355, 74364980, 25204340, 14404956810)
  | _ => (0, 0, 0, 0)
theorem standard_L8_g8_3_16 : checkProfileCanon false 16 8 3 ivs_g8_3_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_16) (ySt := yStLit)
    (pSt := pSt_g8_3_16) (mask := mask_g8_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_40.symm)
    (by
      intro i hi
      simp only [mask_g8_3_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_284_85_40.symm)
    (by decide +kernel)

private def ivs_g7_3_17 : List AQInterval := [⟨8, 269, 4, 2217800, 3012656, 3876553408, 3101182533, 0⟩, ⟨8, 269, 4, 3012657, 3028225, 0, 0, 0⟩, ⟨8, 270, 4, 3028226, 3039301, 2095583616, 1299725267, 0⟩, ⟨8, 259, 3, 3039302, 3884841, 58875957985, 58283320073, 0⟩, ⟨8, 259, 3, 3884842, 3923975, 0, 0, 0⟩, ⟨8, 222, 1, 3923976, 3930000, 321917682243, 321727631991, 0⟩]
private def mask_g7_3_17 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_3_17 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_40, tailRank_81_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_17 : Nat → Nat × Nat × Nat × Nat
  | 8 => (391755, 59985296, 20595407, 10930572940)
  | _ => (0, 0, 0, 0)
theorem standard_L8_g7_3_17 : checkProfileCanon false 17 7 3 ivs_g7_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_17) (ySt := yStLit)
    (pSt := pSt_g7_3_17) (mask := mask_g7_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_40.symm)
    (by
      intro i hi
      simp only [mask_g7_3_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_267_81_40.symm)
    (by decide +kernel)

private def ivs_g8_3_17 : List AQInterval := [⟨13, 280, 4, 2215199, 2860595, 0, 0, 0⟩, ⟨13, 267, 3, 2860596, 2880622, 221438825826, 220950700828, 0⟩, ⟨13, 267, 3, 2880623, 3611747, 138636329741, 137942392197, 0⟩, ⟨13, 267, 3, 3611748, 3644949, 20150926246, 19722645822, 0⟩, ⟨13, 271, 3, 3644950, 3930000, 0, 0, 0⟩]
private def mask_g8_3_17 (i : Nat) : Bool := (i == 13)
private def pTbl_g8_3_17 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_85_40, tailRank_85_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_17 : Nat → Nat × Nat × Nat × Nat
  | 13 => (455469, 73829356, 25097945, 14252839594)
  | _ => (0, 0, 0, 0)
theorem standard_L8_g8_3_17 : checkProfileCanon false 17 8 3 ivs_g8_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_17) (ySt := yStLit)
    (pSt := pSt_g8_3_17) (mask := mask_g8_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_40.symm)
    (by
      intro i hi
      simp only [mask_g8_3_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_283_85_40.symm)
    (by decide +kernel)

private def ivs_g7_3_18 : List AQInterval := [⟨8, 271, 4, 2348871, 3010209, 0, 0, 0⟩, ⟨8, 258, 3, 3010210, 3030707, 90824998575, 90409403889, 0⟩, ⟨8, 258, 3, 3030708, 3808804, 57764366550, 57171949289, 0⟩, ⟨8, 258, 3, 3808805, 3847517, 0, 0, 0⟩, ⟨8, 241, 2, 3847518, 3930000, 159493374588, 159213426465, 0⟩]
private def mask_g7_3_18 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_3_18 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_40, tailRank_81_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_18 : Nat → Nat × Nat × Nat × Nat
  | 8 => (390033, 59525522, 20502706, 10807813282)
  | _ => (0, 0, 0, 0)
theorem standard_L8_g7_3_18 : checkProfileCanon false 18 7 3 ivs_g7_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_18) (ySt := yStLit)
    (pSt := pSt_g7_3_18) (mask := mask_g7_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_40.symm)
    (by
      intro i hi
      simp only [mask_g7_3_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_266_81_40.symm)
    (by decide +kernel)

private def ivs_g8_3_18 : List AQInterval := [⟨12, 290, 4, 2346270, 2799218, 55365345792, 54306129942, 0⟩, ⟨13, 264, 3, 2799219, 3294443, 198662691177, 197962796017, 0⟩, ⟨13, 264, 3, 3294444, 3360967, 90262906054, 89819650790, 0⟩, ⟨13, 271, 3, 3360968, 3930000, 0, 0, 0⟩]
private def mask_g8_3_18 (i : Nat) : Bool := (i == 12) || (i == 13)
private def pTbl_g8_3_18 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_92_44, tailRank_92_44)
  | 13 => (baseRank_85_40, tailRank_85_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_18 : Nat → Nat × Nat × Nat × Nat
  | 12 => (533610, 88439610, 31799010, 17360032620)
  | 13 => (453583, 73295618, 24991550, 14101791740)
  | _ => (0, 0, 0, 0)
theorem standard_L8_g8_3_18 : checkProfileCanon false 18 8 3 ivs_g8_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_18) (ySt := yStLit)
    (pSt := pSt_g8_3_18) (mask := mask_g8_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_18, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_92_44.symm
      · exact rank_eq_85_40.symm)
    (by
      intro i hi
      simp only [mask_g8_3_18, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_287_92_44.symm
      · exact groupStats_282_85_40.symm)
    (by decide +kernel)

private def ivs_g7_3_19 : List AQInterval := [⟨13, 287, 4, 2479942, 2932764, 73489715608, 72575517903, 0⟩, ⟨8, 254, 3, 2932765, 3490269, 70890005480, 70294982780, 0⟩, ⟨8, 254, 3, 3490270, 3539549, 27647077056, 27275180160, 0⟩, ⟨8, 259, 3, 3539550, 3930000, 0, 0, 0⟩]
private def mask_g7_3_19 (i : Nat) : Bool := (i == 8) || (i == 13)
private def pTbl_g7_3_19 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_40, tailRank_81_40)
  | 13 => (baseRank_86_40, tailRank_86_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_19 : Nat → Nat × Nat × Nat × Nat
  | 8 => (388311, 59067470, 20410005, 10685971450)
  | 13 => (460553, 74297412, 25646771, 14252450422)
  | _ => (0, 0, 0, 0)
theorem standard_L8_g7_3_19 : checkProfileCanon false 19 7 3 ivs_g7_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_19) (ySt := yStLit)
    (pSt := pSt_g7_3_19) (mask := mask_g7_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_19, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_81_40.symm
      · exact rank_eq_86_40.symm)
    (by
      intro i hi
      simp only [mask_g7_3_19, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_265_81_40.symm
      · exact groupStats_281_86_40.symm)
    (by decide +kernel)

private def ivs_g8_3_19 : List AQInterval := [⟨12, 293, 4, 2477341, 3304161, 0, 0, 0⟩, ⟨12, 294, 4, 3304162, 3310528, 0, 0, 0⟩, ⟨12, 280, 3, 3310529, 3323888, 223202640740, 222640861523, 0⟩, ⟨12, 275, 3, 3323889, 3930000, 65250608383, 64453841631, 0⟩]
private def mask_g8_3_19 (i : Nat) : Bool := (i == 12)
private def pTbl_g8_3_19 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_92_44, tailRank_92_44)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_19 : Nat → Nat × Nat × Nat × Nat
  | 12 => (531405, 87806775, 31664250, 17178408975)
  | _ => (0, 0, 0, 0)
theorem standard_L8_g8_3_19 : checkProfileCanon false 19 8 3 ivs_g8_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_19) (ySt := yStLit)
    (pSt := pSt_g8_3_19) (mask := mask_g8_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_19, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_92_44.symm)
    (by
      intro i hi
      simp only [mask_g8_3_19, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_286_92_44.symm)
    (by decide +kernel)

private def ivs_g7_3_20 : List AQInterval := [⟨13, 289, 4, 2611013, 3399530, 0, 0, 0⟩, ⟨13, 290, 4, 3399531, 3416902, 0, 0, 0⟩, ⟨13, 271, 3, 3416903, 3930000, 71614919514, 71178858684, 0⟩]
private def mask_g7_3_20 (i : Nat) : Bool := (i == 13)
private def pTbl_g7_3_20 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_86_40, tailRank_86_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_20 : Nat → Nat × Nat × Nat × Nat
  | 13 => (458626, 73755925, 25536850, 14100292575)
  | _ => (0, 0, 0, 0)
theorem standard_L8_g7_3_20 : checkProfileCanon false 20 7 3 ivs_g7_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_20) (ySt := yStLit)
    (pSt := pSt_g7_3_20) (mask := mask_g7_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_40.symm)
    (by
      intro i hi
      simp only [mask_g7_3_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_280_86_40.symm)
    (by decide +kernel)

private def ivs_g8_3_20 : List AQInterval := [⟨3, 253, 3, 2608412, 3249284, 12234268615, 11782118288, 0⟩, ⟨12, 275, 3, 3249285, 3930000, 104971549372, 104170840316, 0⟩]
private def mask_g8_3_20 (i : Nat) : Bool := (i == 3) || (i == 12)
private def pTbl_g8_3_20 : Nat → BTree Nat × BTree Nat
  | 3 => (baseRank_70_39, tailRank_70_39)
  | 12 => (baseRank_92_44, tailRank_92_44)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_20 : Nat → Nat × Nat × Nat × Nat
  | 3 => (285120, 41059980, 12979680, 7093686780)
  | 12 => (529200, 87176145, 31529490, 16998048795)
  | _ => (0, 0, 0, 0)
theorem standard_L8_g8_3_20 : checkProfileCanon false 20 8 3 ivs_g8_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_20) (ySt := yStLit)
    (pSt := pSt_g8_3_20) (mask := mask_g8_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_20, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_70_39.symm
      · exact rank_eq_92_44.symm)
    (by
      intro i hi
      simp only [mask_g8_3_20, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_254_70_39.symm
      · exact groupStats_285_92_44.symm)
    (by decide +kernel)

private def ivs_g7_3_21 : List AQInterval := [⟨12, 297, 4, 2742084, 3424229, 112146083687, 111374176737, 0⟩, ⟨13, 272, 3, 3424230, 3930000, 82241508123, 81553167765, 0⟩]
private def mask_g7_3_21 (i : Nat) : Bool := (i == 12) || (i == 13)
private def pTbl_g7_3_21 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_93_44, tailRank_93_44)
  | 13 => (baseRank_86_40, tailRank_86_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_21 : Nat → Nat × Nat × Nat × Nat
  | 12 => (536625, 88253250, 32290320, 17158568250)
  | 13 => (456699, 73216365, 25426929, 13949215775)
  | _ => (0, 0, 0, 0)
theorem standard_L8_g7_3_21 : checkProfileCanon false 21 7 3 ivs_g7_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_21) (ySt := yStLit)
    (pSt := pSt_g7_3_21) (mask := mask_g7_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_21, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_93_44.symm
      · exact rank_eq_86_40.symm)
    (by
      intro i hi
      simp only [mask_g7_3_21, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_284_93_44.symm
      · exact groupStats_279_86_40.symm)
    (by decide +kernel)

private def ivs_g8_3_21 : List AQInterval := [⟨8, 258, 3, 2739483, 3506255, 60015204301, 59422340249, 0⟩, ⟨8, 258, 3, 3506256, 3558348, 0, 0, 0⟩, ⟨8, 262, 3, 3558349, 3930000, 0, 0, 0⟩]
private def mask_g8_3_21 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_3_21 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_40, tailRank_80_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_21 : Nat → Nat × Nat × Nat × Nat
  | 8 => (376544, 56811076, 19550440, 10198364764)
  | _ => (0, 0, 0, 0)
theorem standard_L8_g8_3_21 : checkProfileCanon false 21 8 3 ivs_g8_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_21) (ySt := yStLit)
    (pSt := pSt_g8_3_21) (mask := mask_g8_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_40.symm)
    (by
      intro i hi
      simp only [mask_g8_3_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_263_80_40.symm)
    (by decide +kernel)

private def ivs_g7_3_22 : List AQInterval := [⟨12, 295, 4, 2873155, 3335012, 0, 0, 0⟩, ⟨13, 273, 3, 3335013, 3930000, 165417539617, 164720944038, 0⟩]
private def mask_g7_3_22 (i : Nat) : Bool := (i == 12) || (i == 13)
private def pTbl_g7_3_22 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_93_44, tailRank_93_44)
  | 13 => (baseRank_86_40, tailRank_86_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_22 : Nat → Nat × Nat × Nat × Nat
  | 12 => (534375, 87614250, 32151375, 16977092250)
  | 13 => (454772, 72678732, 25317008, 13799216168)
  | _ => (0, 0, 0, 0)
theorem standard_L8_g7_3_22 : checkProfileCanon false 22 7 3 ivs_g7_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_22) (ySt := yStLit)
    (pSt := pSt_g7_3_22) (mask := mask_g7_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_22, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_93_44.symm
      · exact rank_eq_86_40.symm)
    (by
      intro i hi
      simp only [mask_g7_3_22, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_283_93_44.symm
      · exact groupStats_278_86_40.symm)
    (by decide +kernel)

private def ivs_g8_3_22 : List AQInterval := [⟨8, 262, 3, 2870554, 3754285, 44493014316, 43903231418, 0⟩, ⟨8, 262, 3, 3754286, 3798120, 0, 0, 0⟩, ⟨8, 262, 3, 3798121, 3930000, 0, 0, 0⟩]
private def mask_g8_3_22 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_3_22 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_40, tailRank_80_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_22 : Nat → Nat × Nat × Nat × Nat
  | 8 => (374863, 56368973, 19461060, 10082091675)
  | _ => (0, 0, 0, 0)
theorem standard_L8_g8_3_22 : checkProfileCanon false 22 8 3 ivs_g8_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_22) (ySt := yStLit)
    (pSt := pSt_g8_3_22) (mask := mask_g8_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_40.symm)
    (by
      intro i hi
      simp only [mask_g8_3_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_262_80_40.symm)
    (by decide +kernel)

private def ivs_g7_3_23 : List AQInterval := [⟨0, 166, 2, 3004226, 3369937, 16304956307, 16196649822, 0⟩, ⟨0, 166, 2, 3369938, 3482757, 0, 0, 0⟩, ⟨0, 172, 2, 3482758, 3925014, 0, 0, 0⟩, ⟨0, 173, 2, 3925015, 3930000, 0, 0, 0⟩]
private def mask_g7_3_23 (i : Nat) : Bool := (i == 0)
private def pTbl_g7_3_23 : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_51_22, tailRank_51_22)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_23 : Nat → Nat × Nat × Nat × Nat
  | 0 => (91425, 8301505, 2986780, 892953725)
  | _ => (0, 0, 0, 0)
theorem standard_L8_g7_3_23 : checkProfileCanon false 23 7 3 ivs_g7_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_23) (ySt := yStLit)
    (pSt := pSt_g7_3_23) (mask := mask_g7_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_51_22.symm)
    (by
      intro i hi
      simp only [mask_g7_3_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_157_51_22.symm)
    (by decide +kernel)

private def ivs_g8_3_23 : List AQInterval := [⟨8, 264, 3, 3001625, 3930000, 23568613102, 22982983698, 0⟩]
private def mask_g8_3_23 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_3_23 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_40, tailRank_80_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_23 : Nat → Nat × Nat × Nat × Nat
  | 8 => (373182, 55928551, 19371680, 9966701111)
  | _ => (0, 0, 0, 0)
theorem standard_L8_g8_3_23 : checkProfileCanon false 23 8 3 ivs_g8_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_23) (ySt := yStLit)
    (pSt := pSt_g8_3_23) (mask := mask_g8_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_40.symm)
    (by
      intro i hi
      simp only [mask_g8_3_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_261_80_40.symm)
    (by decide +kernel)

private def ivs_g7_3_24 : List AQInterval := [⟨0, 169, 2, 3135297, 3669750, 4647018542, 4539869107, 0⟩, ⟨0, 169, 2, 3669751, 3725358, 0, 0, 0⟩, ⟨0, 170, 2, 3725359, 3733126, 1342978928, 1166791462, 0⟩, ⟨0, 174, 2, 3733127, 3930000, 0, 0, 0⟩]
private def mask_g7_3_24 (i : Nat) : Bool := (i == 0)
private def pTbl_g7_3_24 : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_51_22, tailRank_51_22)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_24 : Nat → Nat × Nat × Nat × Nat
  | 0 => (90735, 8193175, 2963619, 875945915)
  | _ => (0, 0, 0, 0)
theorem standard_L8_g7_3_24 : checkProfileCanon false 24 7 3 ivs_g7_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_24) (ySt := yStLit)
    (pSt := pSt_g7_3_24) (mask := mask_g7_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_51_22.symm)
    (by
      intro i hi
      simp only [mask_g7_3_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_156_51_22.symm)
    (by decide +kernel)

private def ivs_g8_3_24 : List AQInterval := [⟨8, 263, 3, 3132696, 3930000, 0, 0, 0⟩]
private def mask_g8_3_24 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_3_24 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_40, tailRank_80_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_24 : Nat → Nat × Nat × Nat × Nat
  | 8 => (371501, 55489810, 19282300, 9852189710)
  | _ => (0, 0, 0, 0)
theorem standard_L8_g8_3_24 : checkProfileCanon false 24 8 3 ivs_g8_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_24) (ySt := yStLit)
    (pSt := pSt_g8_3_24) (mask := mask_g8_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_40.symm)
    (by
      intro i hi
      simp only [mask_g8_3_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_260_80_40.symm)
    (by decide +kernel)

private def ivs_g7_3_25 : List AQInterval := [⟨8, 263, 3, 3266368, 3876727, 60756040464, 60163029356, 0⟩, ⟨8, 263, 3, 3876728, 3922191, 5011058850, 4636427418, 0⟩, ⟨8, 261, 3, 3922192, 3930000, 0, 0, 0⟩]
private def mask_g7_3_25 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_3_25 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_40, tailRank_81_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_25 : Nat → Nat × Nat × Nat × Nat
  | 8 => (377979, 56355320, 19853799, 9974001940)
  | _ => (0, 0, 0, 0)
theorem standard_L8_g7_3_25 : checkProfileCanon false 25 7 3 ivs_g7_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_25) (ySt := yStLit)
    (pSt := pSt_g7_3_25) (mask := mask_g7_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_40.symm)
    (by
      intro i hi
      simp only [mask_g7_3_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_259_81_40.symm)
    (by decide +kernel)

private def ivs_g8_3_25 : List AQInterval := [⟨8, 264, 3, 3263767, 3930000, 0, 0, 0⟩]
private def mask_g8_3_25 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_3_25 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_40, tailRank_80_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_25 : Nat → Nat × Nat × Nat × Nat
  | 8 => (369820, 55052750, 19192920, 9738554110)
  | _ => (0, 0, 0, 0)
theorem standard_L8_g8_3_25 : checkProfileCanon false 25 8 3 ivs_g8_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_25) (ySt := yStLit)
    (pSt := pSt_g8_3_25) (mask := mask_g8_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_40.symm)
    (by
      intro i hi
      simp only [mask_g8_3_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_259_80_40.symm)
    (by decide +kernel)

private def ivs_g7_3_26 : List AQInterval := [⟨8, 262, 3, 3397439, 3930000, 23301040571, 22715464280, 0⟩]
private def mask_g7_3_26 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_3_26 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_40, tailRank_81_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_26 : Nat → Nat × Nat × Nat × Nat
  | 8 => (376257, 55909322, 19761098, 9858488458)
  | _ => (0, 0, 0, 0)
theorem standard_L8_g7_3_26 : checkProfileCanon false 26 7 3 ivs_g7_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_26) (ySt := yStLit)
    (pSt := pSt_g7_3_26) (mask := mask_g7_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_40.symm)
    (by
      intro i hi
      simp only [mask_g7_3_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_258_81_40.symm)
    (by decide +kernel)

private def ivs_g8_3_26 : List AQInterval := [⟨8, 264, 3, 3394838, 3930000, 0, 0, 0⟩]
private def mask_g8_3_26 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_3_26 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_40, tailRank_80_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_26 : Nat → Nat × Nat × Nat × Nat
  | 8 => (368139, 54617371, 19103540, 9625790949)
  | _ => (0, 0, 0, 0)
theorem standard_L8_g8_3_26 : checkProfileCanon false 26 8 3 ivs_g8_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_26) (ySt := yStLit)
    (pSt := pSt_g8_3_26) (mask := mask_g8_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_40.symm)
    (by
      intro i hi
      simp only [mask_g8_3_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_258_80_40.symm)
    (by decide +kernel)

private def ivs_g7_3_27 : List AQInterval := [⟨8, 263, 3, 3528510, 3930000, 18490380928, 17905759553, 0⟩]
private def mask_g7_3_27 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_3_27 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_40, tailRank_81_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_27 : Nat → Nat × Nat × Nat × Nat
  | 8 => (374535, 55465046, 19668397, 9743865250)
  | _ => (0, 0, 0, 0)
theorem standard_L8_g7_3_27 : checkProfileCanon false 27 7 3 ivs_g7_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_27) (ySt := yStLit)
    (pSt := pSt_g7_3_27) (mask := mask_g7_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_40.symm)
    (by
      intro i hi
      simp only [mask_g7_3_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_257_81_40.symm)
    (by decide +kernel)

private def ivs_g8_3_27 : List AQInterval := [⟨8, 265, 3, 3525909, 3930000, 0, 0, 0⟩]
private def mask_g8_3_27 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_3_27 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_40, tailRank_80_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_27 : Nat → Nat × Nat × Nat × Nat
  | 8 => (366458, 54183673, 19014160, 9513896865)
  | _ => (0, 0, 0, 0)
theorem standard_L8_g8_3_27 : checkProfileCanon false 27 8 3 ivs_g8_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_27) (ySt := yStLit)
    (pSt := pSt_g8_3_27) (mask := mask_g8_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_40.symm)
    (by
      intro i hi
      simp only [mask_g8_3_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_257_80_40.symm)
    (by decide +kernel)

private def ivs_g7_3_28 : List AQInterval := [⟨8, 263, 3, 3659581, 3930000, 0, 0, 0⟩]
private def mask_g7_3_28 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_3_28 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_40, tailRank_81_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_28 : Nat → Nat × Nat × Nat × Nat
  | 8 => (372813, 55022492, 19575696, 9630128872)
  | _ => (0, 0, 0, 0)
theorem standard_L8_g7_3_28 : checkProfileCanon false 28 7 3 ivs_g7_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_28) (ySt := yStLit)
    (pSt := pSt_g7_3_28) (mask := mask_g7_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_40.symm)
    (by
      intro i hi
      simp only [mask_g7_3_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_256_81_40.symm)
    (by decide +kernel)

private def ivs_g8_3_28 : List AQInterval := [⟨8, 266, 3, 3656980, 3930000, 0, 0, 0⟩]
private def mask_g8_3_28 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_3_28 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_40, tailRank_80_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_28 : Nat → Nat × Nat × Nat × Nat
  | 8 => (364777, 53751656, 18924780, 9402868496)
  | _ => (0, 0, 0, 0)
theorem standard_L8_g8_3_28 : checkProfileCanon false 28 8 3 ivs_g8_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_28) (ySt := yStLit)
    (pSt := pSt_g8_3_28) (mask := mask_g8_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_40.symm)
    (by
      intro i hi
      simp only [mask_g8_3_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_256_80_40.symm)
    (by decide +kernel)

private def ivs_g7_3_4 : List AQInterval := [⟨8, 235, 5, 513877, 1120058, 90095815858, 89109680115, 0⟩, ⟨8, 235, 5, 1120059, 1231074, 5720391069, 5080509645, 0⟩, ⟨8, 248, 5, 1231075, 1794717, 0, 0, 0⟩, ⟨8, 248, 4, 1794718, 1809728, 0, 0, 0⟩, ⟨8, 201, 0, 1809729, 3930000, 518322000000, 518219113083, 0⟩]
private def mask_g7_3_4 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_3_4 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_40, tailRank_81_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_4 : Nat → Nat × Nat × Nat × Nat
  | 8 => (414141, 66119060, 21800520, 12611537680)
  | _ => (0, 0, 0, 0)
theorem standard_L8_g7_3_4 : checkProfileCanon false 4 7 3 ivs_g7_3_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_4) (ySt := yStLit)
    (pSt := pSt_g7_3_4) (mask := mask_g7_3_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_4, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_40.symm)
    (by
      intro i hi
      simp only [mask_g7_3_4, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_280_81_40.symm)
    (by decide +kernel)

private def ivs_g7_3_5 : List AQInterval := [⟨8, 240, 5, 644948, 1407999, 54587412028, 53608324703, 0⟩, ⟨8, 240, 5, 1408000, 1426135, 0, 0, 0⟩, ⟨8, 240, 4, 1426136, 2014346, 70674792170, 69886161844, 0⟩, ⟨8, 240, 4, 2014347, 2040838, 16952781552, 16465692327, 0⟩, ⟨8, 197, 0, 2040839, 3930000, 501102000000, 501002531253, 0⟩]
private def mask_g7_3_5 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_3_5 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_40, tailRank_81_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_5 : Nat → Nat × Nat × Nat × Nat
  | 8 => (412419, 65636900, 21707819, 12476532880)
  | _ => (0, 0, 0, 0)
theorem standard_L8_g7_3_5 : checkProfileCanon false 5 7 3 ivs_g7_3_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_5) (ySt := yStLit)
    (pSt := pSt_g7_3_5) (mask := mask_g7_3_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_5, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_40.symm)
    (by
      intro i hi
      simp only [mask_g7_3_5, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_279_81_40.symm)
    (by decide +kernel)

private def ivs_g8_3_5 : List AQInterval := [⟨8, 236, 5, 642347, 1161353, 0, 0, 0⟩, ⟨8, 236, 4, 1161354, 1171318, 62400652846, 61853445911, 0⟩, ⟨8, 239, 4, 1171319, 1891874, 48278607316, 47494422634, 0⟩, ⟨8, 239, 4, 1891875, 1922600, 0, 0, 0⟩, ⟨8, 229, 3, 1922601, 1999467, 96043083128, 95660020210, 0⟩, ⟨8, 225, 2, 1999468, 3311292, 230067417793, 229634448721, 0⟩, ⟨8, 174, 0, 3311293, 3930000, 0, 0, 0⟩]
private def mask_g8_3_5 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_3_5 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_40, tailRank_80_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_5 : Nat → Nat × Nat × Nat × Nat
  | 8 => (403440, 64113340, 20980520, 12181500980)
  | _ => (0, 0, 0, 0)
theorem standard_L8_g8_3_5 : checkProfileCanon false 5 8 3 ivs_g8_3_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_5) (ySt := yStLit)
    (pSt := pSt_g8_3_5) (mask := mask_g8_3_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_5, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_40.symm)
    (by
      intro i hi
      simp only [mask_g8_3_5, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_279_80_40.symm)
    (by decide +kernel)

private def ivs_g7_3_6 : List AQInterval := [⟨8, 245, 5, 776019, 1572018, 35903432796, 34928054240, 0⟩, ⟨8, 245, 5, 1572019, 1590228, 0, 0, 0⟩, ⟨8, 245, 4, 1590229, 2252316, 53007762920, 52222639499, 0⟩, ⟨8, 245, 4, 2252317, 2277945, 760773456, 273684231, 0⟩, ⟨8, 195, 0, 2277946, 3930000, 490770000000, 490672582155, 0⟩]
private def mask_g7_3_6 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_3_6 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_40, tailRank_81_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_6 : Nat → Nat × Nat × Nat × Nat
  | 8 => (410697, 65156462, 21615118, 12342490678)
  | _ => (0, 0, 0, 0)
theorem standard_L8_g7_3_6 : checkProfileCanon false 6 7 3 ivs_g7_3_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_6) (ySt := yStLit)
    (pSt := pSt_g7_3_6) (mask := mask_g7_3_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_6, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_40.symm)
    (by
      intro i hi
      simp only [mask_g7_3_6, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_278_81_40.symm)
    (by decide +kernel)

private def ivs_g8_3_6 : List AQInterval := [⟨8, 236, 5, 773418, 1097570, 0, 0, 0⟩, ⟨8, 236, 4, 1097571, 1104615, 62328652846, 61781460203, 0⟩, ⟨8, 238, 4, 1104616, 1807262, 56367874682, 55582084280, 0⟩, ⟨8, 238, 4, 1807263, 1833768, 0, 0, 0⟩, ⟨8, 237, 3, 1833769, 2602439, 102025521661, 101424318560, 0⟩, ⟨8, 237, 3, 2602440, 2642897, 0, 0, 0⟩, ⟨8, 187, 0, 2642898, 3930000, 0, 0, 0⟩]
private def mask_g8_3_6 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_3_6 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_40, tailRank_80_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_6 : Nat → Nat × Nat × Nat × Nat
  | 8 => (401759, 63644341, 20891140, 12050650259)
  | _ => (0, 0, 0, 0)
theorem standard_L8_g8_3_6 : checkProfileCanon false 6 8 3 ivs_g8_3_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_6) (ySt := yStLit)
    (pSt := pSt_g8_3_6) (mask := mask_g8_3_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_6, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_40.symm)
    (by
      intro i hi
      simp only [mask_g8_3_6, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_278_80_40.symm)
    (by decide +kernel)

private def ivs_g7_3_7 : List AQInterval := [⟨8, 249, 5, 907090, 1712143, 15610730965, 14639380511, 0⟩, ⟨8, 249, 5, 1712144, 1732191, 0, 0, 0⟩, ⟨8, 249, 4, 1732192, 2430218, 39261406573, 38479011804, 0⟩, ⟨8, 249, 4, 2430219, 2454379, 0, 0, 0⟩, ⟨8, 195, 0, 2454380, 3930000, 460535121643, 460684215973, 0⟩]
private def mask_g7_3_7 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_3_7 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_40, tailRank_81_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_7 : Nat → Nat × Nat × Nat × Nat
  | 8 => (408975, 64677746, 21522417, 12209407630)
  | _ => (0, 0, 0, 0)
theorem standard_L8_g7_3_7 : checkProfileCanon false 7 7 3 ivs_g7_3_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_7) (ySt := yStLit)
    (pSt := pSt_g7_3_7) (mask := mask_g7_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_40.symm)
    (by
      intro i hi
      simp only [mask_g7_3_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_277_81_40.symm)
    (by decide +kernel)

private def ivs_g8_3_7 : List AQInterval := [⟨8, 237, 4, 904489, 1653764, 78534465389, 77744274918, 0⟩, ⟨8, 238, 4, 1653765, 1685493, 4336733014, 3832878479, 0⟩, ⟨8, 251, 4, 1685494, 2420653, 0, 0, 0⟩, ⟨8, 251, 3, 2420654, 2439425, 91368986656, 90948552143, 0⟩, ⟨8, 213, 1, 2439426, 3930000, 337103621141, 336862884327, 0⟩]
private def mask_g8_3_7 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_3_7 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_40, tailRank_80_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_7 : Nat → Nat × Nat × Nat × Nat
  | 8 => (400078, 63177023, 20801760, 11920735855)
  | _ => (0, 0, 0, 0)
theorem standard_L8_g8_3_7 : checkProfileCanon false 7 8 3 ivs_g8_3_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_7) (ySt := yStLit)
    (pSt := pSt_g8_3_7) (mask := mask_g8_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_40.symm)
    (by
      intro i hi
      simp only [mask_g8_3_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_277_80_40.symm)
    (by decide +kernel)

private def ivs_g7_3_8 : List AQInterval := [⟨8, 253, 5, 1038161, 1816010, 891970085, 0, 0⟩, ⟨8, 254, 5, 1816011, 1829684, 0, 0, 0⟩, ⟨8, 252, 4, 1829685, 1829983, 52150652846, 51605480536, 0⟩, ⟨8, 252, 4, 1829984, 2531616, 39205652303, 38423268601, 0⟩, ⟨8, 252, 4, 2531617, 2559395, 0, 0, 0⟩, ⟨8, 197, 0, 2559396, 3930000, 490770000000, 490672582155, 0⟩]
private def mask_g7_3_8 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_3_8 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_40, tailRank_81_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_8 : Nat → Nat × Nat × Nat × Nat
  | 8 => (407253, 64200752, 21429716, 12077280292)
  | _ => (0, 0, 0, 0)
theorem standard_L8_g7_3_8 : checkProfileCanon false 8 7 3 ivs_g7_3_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_8) (ySt := yStLit)
    (pSt := pSt_g7_3_8) (mask := mask_g7_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_40.symm)
    (by
      intro i hi
      simp only [mask_g7_3_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_276_81_40.symm)
    (by decide +kernel)

private def ivs_g8_3_8 : List AQInterval := [⟨8, 242, 4, 1035560, 1885894, 59482874963, 58696466233, 0⟩, ⟨8, 242, 4, 1885895, 1911727, 0, 0, 0⟩, ⟨8, 256, 4, 1911728, 2561740, 0, 0, 0⟩, ⟨8, 257, 4, 2561741, 2580378, 0, 0, 0⟩, ⟨8, 215, 1, 2580379, 3930000, 349551682243, 349356146642, 0⟩]
private def mask_g8_3_8 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_3_8 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_40, tailRank_80_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_8 : Nat → Nat × Nat × Nat × Nat
  | 8 => (398397, 62711386, 20712380, 11791754406)
  | _ => (0, 0, 0, 0)
theorem standard_L8_g8_3_8 : checkProfileCanon false 8 8 3 ivs_g8_3_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_8) (ySt := yStLit)
    (pSt := pSt_g8_3_8) (mask := mask_g8_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_40.symm)
    (by
      intro i hi
      simp only [mask_g8_3_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_276_80_40.symm)
    (by decide +kernel)

private def ivs_g7_3_9 : List AQInterval := [⟨8, 253, 5, 1169232, 1766470, 0, 0, 0⟩, ⟨8, 250, 4, 1766471, 1781439, 71712637018, 71157297935, 0⟩, ⟨8, 250, 4, 1781440, 2440722, 36476905444, 35695063399, 0⟩, ⟨8, 250, 4, 2440723, 2465689, 0, 0, 0⟩, ⟨8, 238, 3, 2465690, 2603363, 94895083128, 94512248088, 0⟩, ⟨8, 231, 2, 2603364, 3899121, 222067121414, 221635740400, 0⟩, ⟨8, 174, 0, 3899122, 3930000, 0, 0, 0⟩]
private def mask_g7_3_9 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_3_9 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_40, tailRank_81_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_9 : Nat → Nat × Nat × Nat × Nat
  | 8 => (405531, 63725480, 21337015, 11946105220)
  | _ => (0, 0, 0, 0)
theorem standard_L8_g7_3_9 : checkProfileCanon false 9 7 3 ivs_g7_3_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_9) (ySt := yStLit)
    (pSt := pSt_g7_3_9) (mask := mask_g7_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_40.symm)
    (by
      intro i hi
      simp only [mask_g7_3_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_275_81_40.symm)
    (by decide +kernel)

private def ivs_g8_3_9 : List AQInterval := [⟨8, 247, 4, 1166631, 2070431, 47444537450, 46660518330, 0⟩, ⟨8, 247, 4, 2070432, 2095187, 0, 0, 0⟩, ⟨8, 241, 3, 2095188, 2782876, 84716580563, 84118813287, 0⟩, ⟨8, 241, 3, 2782877, 2825957, 42251083128, 41878697922, 0⟩, ⟨8, 201, 0, 2825958, 3930000, 490852000000, 490754565878, 0⟩]
private def mask_g8_3_9 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_3_9 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_40, tailRank_80_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_9 : Nat → Nat × Nat × Nat × Nat
  | 8 => (396716, 62247430, 20623000, 11663702550)
  | _ => (0, 0, 0, 0)
theorem standard_L8_g8_3_9 : checkProfileCanon false 9 8 3 ivs_g8_3_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_9) (ySt := yStLit)
    (pSt := pSt_g8_3_9) (mask := mask_g8_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_40.symm)
    (by
      intro i hi
      simp only [mask_g8_3_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_275_80_40.symm)
    (by decide +kernel)

theorem groupLo_7_3_ok (d : Nat) (hd1 : 4 ≤ d) (hd2 : d ≤ 28) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 7 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => exact ⟨ivs_g7_3_4, standard_L8_g7_3_4⟩
  | 5 => exact ⟨ivs_g7_3_5, standard_L8_g7_3_5⟩
  | 6 => exact ⟨ivs_g7_3_6, standard_L8_g7_3_6⟩
  | 7 => exact ⟨ivs_g7_3_7, standard_L8_g7_3_7⟩
  | 8 => exact ⟨ivs_g7_3_8, standard_L8_g7_3_8⟩
  | 9 => exact ⟨ivs_g7_3_9, standard_L8_g7_3_9⟩
  | 10 => exact ⟨ivs_g7_3_10, standard_L8_g7_3_10⟩
  | 11 => exact ⟨ivs_g7_3_11, standard_L8_g7_3_11⟩
  | 12 => exact ⟨ivs_g7_3_12, standard_L8_g7_3_12⟩
  | 13 => exact ⟨ivs_g7_3_13, standard_L8_g7_3_13⟩
  | 14 => exact ⟨ivs_g7_3_14, standard_L8_g7_3_14⟩
  | 15 => exact ⟨ivs_g7_3_15, standard_L8_g7_3_15⟩
  | 16 => exact ⟨ivs_g7_3_16, standard_L8_g7_3_16⟩
  | 17 => exact ⟨ivs_g7_3_17, standard_L8_g7_3_17⟩
  | 18 => exact ⟨ivs_g7_3_18, standard_L8_g7_3_18⟩
  | 19 => exact ⟨ivs_g7_3_19, standard_L8_g7_3_19⟩
  | 20 => exact ⟨ivs_g7_3_20, standard_L8_g7_3_20⟩
  | 21 => exact ⟨ivs_g7_3_21, standard_L8_g7_3_21⟩
  | 22 => exact ⟨ivs_g7_3_22, standard_L8_g7_3_22⟩
  | 23 => exact ⟨ivs_g7_3_23, standard_L8_g7_3_23⟩
  | 24 => exact ⟨ivs_g7_3_24, standard_L8_g7_3_24⟩
  | 25 => exact ⟨ivs_g7_3_25, standard_L8_g7_3_25⟩
  | 26 => exact ⟨ivs_g7_3_26, standard_L8_g7_3_26⟩
  | 27 => exact ⟨ivs_g7_3_27, standard_L8_g7_3_27⟩
  | 28 => exact ⟨ivs_g7_3_28, standard_L8_g7_3_28⟩
  | _ + 29 => omega

theorem groupLo_8_3_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 28) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 8 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact ⟨ivs_g8_3_5, standard_L8_g8_3_5⟩
  | 6 => exact ⟨ivs_g8_3_6, standard_L8_g8_3_6⟩
  | 7 => exact ⟨ivs_g8_3_7, standard_L8_g8_3_7⟩
  | 8 => exact ⟨ivs_g8_3_8, standard_L8_g8_3_8⟩
  | 9 => exact ⟨ivs_g8_3_9, standard_L8_g8_3_9⟩
  | 10 => exact ⟨ivs_g8_3_10, standard_L8_g8_3_10⟩
  | 11 => exact ⟨ivs_g8_3_11, standard_L8_g8_3_11⟩
  | 12 => exact ⟨ivs_g8_3_12, standard_L8_g8_3_12⟩
  | 13 => exact ⟨ivs_g8_3_13, standard_L8_g8_3_13⟩
  | 14 => exact ⟨ivs_g8_3_14, standard_L8_g8_3_14⟩
  | 15 => exact ⟨ivs_g8_3_15, standard_L8_g8_3_15⟩
  | 16 => exact ⟨ivs_g8_3_16, standard_L8_g8_3_16⟩
  | 17 => exact ⟨ivs_g8_3_17, standard_L8_g8_3_17⟩
  | 18 => exact ⟨ivs_g8_3_18, standard_L8_g8_3_18⟩
  | 19 => exact ⟨ivs_g8_3_19, standard_L8_g8_3_19⟩
  | 20 => exact ⟨ivs_g8_3_20, standard_L8_g8_3_20⟩
  | 21 => exact ⟨ivs_g8_3_21, standard_L8_g8_3_21⟩
  | 22 => exact ⟨ivs_g8_3_22, standard_L8_g8_3_22⟩
  | 23 => exact ⟨ivs_g8_3_23, standard_L8_g8_3_23⟩
  | 24 => exact ⟨ivs_g8_3_24, standard_L8_g8_3_24⟩
  | 25 => exact ⟨ivs_g8_3_25, standard_L8_g8_3_25⟩
  | 26 => exact ⟨ivs_g8_3_26, standard_L8_g8_3_26⟩
  | 27 => exact ⟨ivs_g8_3_27, standard_L8_g8_3_27⟩
  | 28 => exact ⟨ivs_g8_3_28, standard_L8_g8_3_28⟩
  | _ + 29 => omega

end Koala7000.Anchor25QCert
