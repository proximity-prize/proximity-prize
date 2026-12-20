import ProximityPrize.SubmissionLower.Anchor25QCertBanks
import ProximityPrize.SubmissionLower.AnchorRankGroup1
import ProximityPrize.SubmissionLower.AnchorRankGroup12
import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup4
import ProximityPrize.SubmissionLower.AnchorRankGroup5
import ProximityPrize.SubmissionLower.AnchorRankGroup9
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank1
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank4

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

private def ivs_g6_3_10 : List AQInterval := [⟨8, 253, 5, 1302904, 1872944, 57969787197, 56990028470, 0⟩, ⟨8, 253, 5, 1872945, 1898352, 0, 0, 0⟩, ⟨8, 265, 5, 1898353, 2372052, 0, 0, 0⟩, ⟨8, 266, 5, 2372053, 2387026, 0, 0, 0⟩, ⟨8, 245, 3, 2387027, 3172394, 148491499026, 147881072429, 0⟩, ⟨8, 245, 3, 3172395, 3221669, 0, 0, 0⟩, ⟨8, 179, 0, 3221670, 3930000, 0, 0, 0⟩]
private def mask_g6_3_10 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_3_10 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_40, tailRank_82_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_10 : Nat → Nat × Nat × Nat × Nat
  | 8 => (412542, 64716204, 21960420, 12095022714)
  | _ => (0, 0, 0, 0)
theorem standard_L7_g6_3_10 : checkProfileCanon false 10 6 3 ivs_g6_3_10 = true :=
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

private def ivs_g9_2_10 : List AQInterval := [⟨8, 244, 4, 1295101, 1782514, 0, 0, 0⟩, ⟨8, 237, 3, 1782515, 1794397, 96272998575, 95856322461, 0⟩, ⟨8, 237, 3, 1794398, 2431303, 73018465837, 72423020637, 0⟩, ⟨8, 237, 3, 2431304, 2469807, 31249070985, 30874048905, 0⟩, ⟨8, 253, 3, 2469808, 3539939, 2628581769, 2047108961, 0⟩, ⟨8, 253, 3, 3539940, 3546704, 0, 0, 0⟩, ⟨8, 253, 2, 3546705, 3571650, 1331870272, 732402811, 0⟩, ⟨8, 185, 0, 3571651, 3930000, 0, 0, 0⟩]
private def mask_g9_2_10 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_2_10 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_41, tailRank_79_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_2_10 : Nat → Nat × Nat × Nat × Nat
  | 8 => (386220, 60315920, 19828420, 11257121540)
  | _ => (0, 0, 0, 0)
theorem standard_L7_g9_2_10 : checkProfileCanon false 10 9 2 ivs_g9_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2_10) (ySt := yStLit)
    (pSt := pSt_g9_2_10) (mask := mask_g9_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_2_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_41.symm)
    (by
      intro i hi
      simp only [mask_g9_2_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_274_79_41.symm)
    (by decide +kernel)

private def ivs_g6_3_11 : List AQInterval := [⟨8, 258, 5, 1433975, 2062967, 34112927243, 33137904103, 0⟩, ⟨8, 258, 5, 2062968, 2084826, 0, 0, 0⟩, ⟨8, 254, 4, 2084827, 2650571, 58288496741, 57502325096, 0⟩, ⟨8, 254, 4, 2650572, 2675975, 16550765361, 16057328106, 0⟩, ⟨8, 241, 3, 2675976, 2730216, 119659083128, 119271332434, 0⟩, ⟨8, 232, 2, 2730217, 3930000, 256993053629, 256439498647, 0⟩]
private def mask_g6_3_11 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_3_11 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_40, tailRank_82_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_11 : Nat → Nat × Nat × Nat × Nat
  | 8 => (410779, 64233142, 21864357, 11962663726)
  | _ => (0, 0, 0, 0)
theorem standard_L7_g6_3_11 : checkProfileCanon false 11 6 3 ivs_g6_3_11 = true :=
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

private def ivs_g9_2_11 : List AQInterval := [⟨13, 269, 4, 1426172, 2455584, 854694955, 0, 0⟩, ⟨13, 270, 4, 2455585, 2471774, 0, 0, 0⟩, ⟨13, 263, 3, 2471775, 3406071, 126702352261, 126009599164, 0⟩, ⟨13, 263, 3, 3406072, 3438575, 0, 0, 0⟩, ⟨13, 208, 0, 3438576, 3930000, 1058651041172, 1058603904239, 0⟩]
private def mask_g9_2_11 (i : Nat) : Bool := (i == 13)
private def pTbl_g9_2_11 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_2_11 : Nat → Nat × Nat × Nat × Nat
  | 13 => (458304, 75564566, 25013940, 14878349794)
  | _ => (0, 0, 0, 0)
theorem standard_L7_g9_2_11 : checkProfileCanon false 11 9 2 ivs_g9_2_11 = true :=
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

private def ivs_g6_3_12 : List AQInterval := [⟨8, 263, 5, 1565046, 2219574, 16708419689, 15736851344, 0⟩, ⟨8, 263, 5, 2219575, 2240228, 0, 0, 0⟩, ⟨8, 259, 4, 2240229, 2875599, 46299864877, 45516072974, 0⟩, ⟨8, 259, 4, 2875600, 2899427, 0, 0, 0⟩, ⟨8, 232, 2, 2899428, 3930000, 238523230088, 238088582537, 0⟩]
private def mask_g6_3_12 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_3_12 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_40, tailRank_82_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_12 : Nat → Nat × Nat × Nat × Nat
  | 8 => (409016, 63751843, 21768294, 11831269099)
  | _ => (0, 0, 0, 0)
theorem standard_L7_g6_3_12 : checkProfileCanon false 12 6 3 ivs_g6_3_12 = true :=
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

private def ivs_g9_2_12 : List AQInterval := [⟨13, 271, 4, 1557243, 2438097, 0, 0, 0⟩, ⟨13, 262, 3, 2438098, 2457290, 199774819214, 199286219404, 0⟩, ⟨13, 262, 3, 2457291, 3337361, 123327699012, 122635280849, 0⟩, ⟨13, 262, 3, 3337362, 3368702, 9766919514, 9336997098, 0⟩, ⟨13, 247, 2, 3368703, 3930000, 274568422491, 274134690181, 0⟩]
private def mask_g9_2_12 (i : Nat) : Bool := (i == 13)
private def pTbl_g9_2_12 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_2_12 : Nat → Nat × Nat × Nat × Nat
  | 13 => (456456, 75030494, 24910781, 14724002986)
  | _ => (0, 0, 0, 0)
theorem standard_L7_g9_2_12 : checkProfileCanon false 12 9 2 ivs_g9_2_12 = true :=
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

private def ivs_g6_3_13 : List AQInterval := [⟨8, 268, 5, 1696117, 2311886, 6668438909, 5698863500, 0⟩, ⟨8, 268, 5, 2311887, 2355848, 0, 0, 0⟩, ⟨8, 269, 5, 2355849, 2363303, 0, 0, 0⟩, ⟨8, 262, 4, 2363304, 3021051, 27188087049, 26408088834, 0⟩, ⟨8, 262, 4, 3021052, 3044325, 0, 0, 0⟩, ⟨8, 233, 2, 3044326, 3930000, 235412805371, 234978775240, 0⟩]
private def mask_g6_3_13 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_3_13 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_40, tailRank_82_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_13 : Nat → Nat × Nat × Nat × Nat
  | 8 => (407253, 63272307, 21672231, 11700835307)
  | _ => (0, 0, 0, 0)
theorem standard_L7_g6_3_13 : checkProfileCanon false 13 6 3 ivs_g6_3_13 = true :=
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

private def ivs_g9_2_13 : List AQInterval := [⟨13, 270, 4, 1688314, 2375822, 0, 0, 0⟩, ⟨13, 269, 4, 2375823, 2377955, 0, 0, 0⟩, ⟨13, 260, 3, 2377956, 2394510, 193662832453, 193180095142, 0⟩, ⟨13, 260, 3, 2394511, 3166724, 146419451447, 145724741428, 0⟩, ⟨13, 260, 3, 3166725, 3200272, 41978912783, 41543121119, 0⟩, ⟨13, 271, 3, 3200273, 3930000, 0, 0, 0⟩]
private def mask_g9_2_13 (i : Nat) : Bool := (i == 13)
private def pTbl_g9_2_13 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_2_13 : Nat → Nat × Nat × Nat × Nat
  | 13 => (454608, 74498270, 24807622, 14570722474)
  | _ => (0, 0, 0, 0)
theorem standard_L7_g9_2_13 : checkProfileCanon false 13 9 2 ivs_g9_2_13 = true :=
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

private def ivs_g6_3_14 : List AQInterval := [⟨8, 268, 5, 1827188, 2268915, 0, 0, 0⟩, ⟨8, 267, 5, 2268916, 2281399, 0, 0, 0⟩, ⟨8, 260, 4, 2281400, 2299093, 72842652846, 72293373174, 0⟩, ⟨8, 260, 4, 2299094, 2883763, 42609986863, 41826927401, 0⟩, ⟨8, 260, 4, 2883764, 2908374, 0, 0, 0⟩, ⟨8, 255, 3, 2908375, 3703041, 114729651838, 114125926968, 0⟩, ⟨8, 255, 3, 3703042, 3760147, 0, 0, 0⟩, ⟨8, 184, 0, 3760148, 3930000, 0, 0, 0⟩]
private def mask_g6_3_14 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_3_14 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_40, tailRank_82_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_14 : Nat → Nat × Nat × Nat × Nat
  | 8 => (405490, 62794534, 21576168, 11571358824)
  | _ => (0, 0, 0, 0)
theorem standard_L7_g6_3_14 : checkProfileCanon false 14 6 3 ivs_g6_3_14 = true :=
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

private def ivs_g9_2_14 : List AQInterval := [⟨13, 268, 4, 1819385, 2314055, 0, 0, 0⟩, ⟨13, 257, 3, 2314056, 2327850, 223066832453, 222581176795, 0⟩, ⟨13, 257, 3, 2327851, 2930490, 163905493813, 163209048305, 0⟩, ⟨13, 258, 3, 2930491, 2988698, 74198906054, 73757245142, 0⟩, ⟨13, 271, 3, 2988699, 3930000, 0, 0, 0⟩]
private def mask_g9_2_14 (i : Nat) : Bool := (i == 13)
private def pTbl_g9_2_14 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_2_14 : Nat → Nat × Nat × Nat × Nat
  | 13 => (452760, 73967894, 24704463, 14418504562)
  | _ => (0, 0, 0, 0)
theorem standard_L7_g9_2_14 : checkProfileCanon false 14 9 2 ivs_g9_2_14 = true :=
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

private def ivs_g6_3_15 : List AQInterval := [⟨8, 267, 5, 1958259, 2161597, 0, 0, 0⟩, ⟨8, 253, 4, 2161598, 2174780, 62072708826, 61547791059, 0⟩, ⟨8, 254, 4, 2174781, 2546370, 59245980164, 58459618458, 0⟩, ⟨8, 255, 4, 2546371, 2607559, 17994757268, 17497820458, 0⟩, ⟨8, 269, 4, 2607560, 3292031, 13716306724, 12938982658, 0⟩, ⟨8, 269, 4, 3292032, 3315688, 0, 0, 0⟩, ⟨8, 237, 2, 3315689, 3930000, 224507366505, 224211304152, 0⟩]
private def mask_g6_3_15 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_3_15 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_40, tailRank_82_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_15 : Nat → Nat × Nat × Nat × Nat
  | 8 => (403727, 62318524, 21480105, 11442836124)
  | _ => (0, 0, 0, 0)
theorem standard_L7_g6_3_15 : checkProfileCanon false 15 6 3 ivs_g6_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3_15) (ySt := yStLit)
    (pSt := pSt_g6_3_15) (mask := mask_g6_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_3_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_40.symm)
    (by
      intro i hi
      simp only [mask_g6_3_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_269_82_40.symm)
    (by decide +kernel)

private def ivs_g9_2_15 : List AQInterval := [⟨8, 245, 3, 1950456, 2701014, 76028763183, 75432720439, 0⟩, ⟨8, 245, 3, 2701015, 2768805, 6979058850, 6604036770, 0⟩, ⟨8, 259, 3, 2768806, 3736928, 0, 0, 0⟩, ⟨8, 260, 3, 3736929, 3761985, 0, 0, 0⟩, ⟨8, 237, 2, 3761986, 3930000, 95191390776, 94930633236, 0⟩]
private def mask_g9_2_15 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_2_15 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_41, tailRank_79_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_2_15 : Nat → Nat × Nat × Nat × Nat
  | 8 => (378020, 58085520, 19397920, 10650436340)
  | _ => (0, 0, 0, 0)
theorem standard_L7_g9_2_15 : checkProfileCanon false 15 9 2 ivs_g9_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2_15) (ySt := yStLit)
    (pSt := pSt_g9_2_15) (mask := mask_g9_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_2_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_41.symm)
    (by
      intro i hi
      simp only [mask_g9_2_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_269_79_41.symm)
    (by decide +kernel)

private def ivs_g6_3_16 : List AQInterval := [⟨13, 288, 5, 2089330, 2587078, 0, 0, 0⟩, ⟨13, 279, 4, 2587079, 2604922, 153962430030, 153323871013, 0⟩, ⟨13, 279, 4, 2604923, 3212137, 98162312024, 97245665563, 0⟩, ⟨13, 279, 4, 3212138, 3235311, 0, 0, 0⟩, ⟨13, 270, 3, 3235312, 3930000, 220063810866, 219361791645, 0⟩]
private def mask_g6_3_16 (i : Nat) : Bool := (i == 13)
private def pTbl_g6_3_16 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_87_40, tailRank_87_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_16 : Nat → Nat × Nat × Nat × Nat
  | 13 => (475272, 77499184, 26754140, 15025756424)
  | _ => (0, 0, 0, 0)
theorem standard_L7_g6_3_16 : checkProfileCanon false 16 6 3 ivs_g6_3_16 = true :=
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

private def ivs_g9_2_16 : List AQInterval := [⟨8, 250, 3, 2081527, 3016945, 59238426032, 58645716170, 0⟩, ⟨8, 250, 3, 3016946, 3052911, 0, 0, 0⟩, ⟨8, 264, 3, 3052912, 3922468, 0, 0, 0⟩, ⟨8, 265, 3, 3922469, 3930000, 0, 0, 0⟩]
private def mask_g9_2_16 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_2_16 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_41, tailRank_79_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_2_16 : Nat → Nat × Nat × Nat × Nat
  | 8 => (376380, 57644360, 19311820, 10531764300)
  | _ => (0, 0, 0, 0)
theorem standard_L7_g9_2_16 : checkProfileCanon false 16 9 2 ivs_g9_2_16 = true :=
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

private def ivs_g6_3_17 : List AQInterval := [⟨13, 285, 5, 2220401, 2484096, 0, 0, 0⟩, ⟨13, 274, 4, 2484097, 2501580, 188822438856, 188183923906, 0⟩, ⟨13, 275, 4, 2501581, 2979085, 134369341261, 133449101253, 0⟩, ⟨13, 275, 4, 2979086, 3004210, 32006536922, 31422518162, 0⟩, ⟨13, 290, 4, 3004211, 3714496, 10121575546, 9213667129, 0⟩, ⟨13, 290, 4, 3714497, 3723563, 0, 0, 0⟩, ⟨13, 291, 4, 3723564, 3739340, 4971162499, 4015022687, 0⟩, ⟨13, 251, 2, 3739341, 3930000, 469441544035, 468882136583, 0⟩]
private def mask_g6_3_17 (i : Nat) : Bool := (i == 13)
private def pTbl_g6_3_17 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_87_40, tailRank_87_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_17 : Nat → Nat × Nat × Nat × Nat
  | 13 => (473304, 76940272, 26640652, 14867025416)
  | _ => (0, 0, 0, 0)
theorem standard_L7_g6_3_17 : checkProfileCanon false 17 6 3 ivs_g6_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3_17) (ySt := yStLit)
    (pSt := pSt_g6_3_17) (mask := mask_g6_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_3_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_87_40.symm)
    (by
      intro i hi
      simp only [mask_g6_3_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_283_87_40.symm)
    (by decide +kernel)

private def ivs_g9_2_17 : List AQInterval := [⟨8, 254, 3, 2212598, 3232806, 47677773007, 47087357935, 0⟩, ⟨8, 254, 3, 3232807, 3266842, 0, 0, 0⟩, ⟨8, 265, 3, 3266843, 3930000, 0, 0, 0⟩]
private def mask_g9_2_17 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_2_17 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_41, tailRank_79_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_2_17 : Nat → Nat × Nat × Nat × Nat
  | 8 => (374740, 57204840, 19225720, 10413972940)
  | _ => (0, 0, 0, 0)
theorem standard_L7_g9_2_17 : checkProfileCanon false 17 9 2 ivs_g9_2_17 = true :=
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

private def ivs_g6_3_18 : List AQInterval := [⟨8, 263, 4, 2351472, 2886633, 49288614320, 48504229151, 0⟩, ⟨8, 264, 4, 2886634, 2936059, 0, 0, 0⟩, ⟨8, 277, 4, 2936060, 3554893, 0, 0, 0⟩, ⟨8, 278, 4, 3554894, 3574036, 0, 0, 0⟩, ⟨8, 258, 3, 3574037, 3930000, 0, 0, 0⟩]
private def mask_g6_3_18 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_3_18 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_40, tailRank_82_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_18 : Nat → Nat × Nat × Nat × Nat
  | 8 => (398438, 60901072, 21191916, 11062955462)
  | _ => (0, 0, 0, 0)
theorem standard_L7_g6_3_18 : checkProfileCanon false 18 6 3 ivs_g6_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3_18) (ySt := yStLit)
    (pSt := pSt_g6_3_18) (mask := mask_g6_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_3_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_40.symm)
    (by
      intro i hi
      simp only [mask_g6_3_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_266_82_40.symm)
    (by decide +kernel)

private def ivs_g9_2_18 : List AQInterval := [⟨8, 257, 3, 2343669, 3407613, 34483681340, 33895885294, 0⟩, ⟨8, 257, 3, 3407614, 3440224, 0, 0, 0⟩, ⟨8, 266, 3, 3440225, 3930000, 0, 0, 0⟩]
private def mask_g9_2_18 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_2_18 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_41, tailRank_79_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_2_18 : Nat → Nat × Nat × Nat × Nat
  | 8 => (373100, 56766960, 19139620, 10297058980)
  | _ => (0, 0, 0, 0)
theorem standard_L7_g9_2_18 : checkProfileCanon false 18 9 2 ivs_g9_2_18 = true :=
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

private def ivs_g6_3_19 : List AQInterval := [⟨8, 269, 4, 2482543, 3129595, 36899163040, 36117237177, 0⟩, ⟨8, 269, 4, 3129596, 3155754, 0, 0, 0⟩, ⟨8, 257, 3, 3155755, 3704642, 99335093505, 98734424455, 0⟩, ⟨8, 257, 3, 3704643, 3777453, 51099077056, 50722524938, 0⟩, ⟨8, 259, 3, 3777454, 3930000, 0, 0, 0⟩]
private def mask_g6_3_19 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_3_19 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_40, tailRank_82_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_19 : Nat → Nat × Nat × Nat × Nat
  | 8 => (396675, 60432114, 21095853, 10938212634)
  | _ => (0, 0, 0, 0)
theorem standard_L7_g6_3_19 : checkProfileCanon false 19 6 3 ivs_g6_3_19 = true :=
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

private def ivs_g9_2_19 : List AQInterval := [⟨8, 260, 3, 2474740, 3563355, 23381279895, 22795687676, 0⟩, ⟨8, 260, 3, 3563356, 3596929, 0, 0, 0⟩, ⟨8, 267, 3, 3596930, 3930000, 0, 0, 0⟩]
private def mask_g9_2_19 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_2_19 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_41, tailRank_79_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_2_19 : Nat → Nat × Nat × Nat × Nat
  | 8 => (371460, 56330720, 19053520, 10181019140)
  | _ => (0, 0, 0, 0)
theorem standard_L7_g9_2_19 : checkProfileCanon false 19 9 2 ivs_g9_2_19 = true :=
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

private def ivs_g6_3_20 : List AQInterval := [⟨8, 274, 4, 2613614, 3284145, 30643810390, 29863126214, 0⟩, ⟨8, 274, 4, 3284146, 3339902, 0, 0, 0⟩, ⟨8, 259, 3, 3339903, 3930000, 49979161745, 49388289847, 0⟩]
private def mask_g6_3_20 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_3_20 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_40, tailRank_82_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_20 : Nat → Nat × Nat × Nat × Nat
  | 8 => (394912, 59964919, 20999790, 10814405959)
  | _ => (0, 0, 0, 0)
theorem standard_L7_g6_3_20 : checkProfileCanon false 20 6 3 ivs_g6_3_20 = true :=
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

private def ivs_g9_2_20 : List AQInterval := [⟨8, 262, 3, 2605811, 3705152, 7944526778, 7361998755, 0⟩, ⟨8, 262, 3, 3705153, 3735288, 0, 0, 0⟩, ⟨8, 268, 3, 3735289, 3930000, 0, 0, 0⟩]
private def mask_g9_2_20 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_2_20 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_41, tailRank_79_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_2_20 : Nat → Nat × Nat × Nat × Nat
  | 8 => (369820, 55896120, 18967420, 10065850140)
  | _ => (0, 0, 0, 0)
theorem standard_L7_g9_2_20 : checkProfileCanon false 20 9 2 ivs_g9_2_20 = true :=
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

private def ivs_g6_3_21 : List AQInterval := [⟨8, 277, 4, 2744685, 3452464, 7404576006, 6628504818, 0⟩, ⟨8, 277, 4, 3452465, 3480612, 0, 0, 0⟩, ⟨8, 278, 4, 3480613, 3490327, 3090990046, 2210625576, 0⟩, ⟨8, 259, 3, 3490328, 3930000, 35035083128, 34664130298, 0⟩]
private def mask_g6_3_21 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_3_21 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_40, tailRank_82_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_21 : Nat → Nat × Nat × Nat × Nat
  | 8 => (393149, 59499487, 20903727, 10691531911)
  | _ => (0, 0, 0, 0)
theorem standard_L7_g6_3_21 : checkProfileCanon false 21 6 3 ivs_g6_3_21 = true :=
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

private def ivs_g9_2_21 : List AQInterval := [⟨8, 265, 3, 2736882, 3822668, 728923019, 147827293, 0⟩, ⟨8, 265, 3, 3822669, 3823724, 0, 0, 0⟩, ⟨8, 266, 3, 3823725, 3845746, 0, 0, 0⟩, ⟨8, 243, 2, 3845747, 3930000, 105689366505, 105416889525, 0⟩]
private def mask_g9_2_21 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_2_21 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_41, tailRank_79_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_2_21 : Nat → Nat × Nat × Nat × Nat
  | 8 => (368180, 55463160, 18881320, 9951548700)
  | _ => (0, 0, 0, 0)
theorem standard_L7_g9_2_21 : checkProfileCanon false 21 9 2 ivs_g9_2_21 = true :=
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

private def ivs_g6_3_22 : List AQInterval := [⟨8, 281, 4, 2875756, 3555895, 748030622, 0, 0⟩, ⟨8, 282, 4, 3555896, 3574250, 0, 0, 0⟩, ⟨8, 260, 3, 3574251, 3930000, 36995077056, 36621324582, 0⟩]
private def mask_g6_3_22 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_3_22 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_40, tailRank_82_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_22 : Nat → Nat × Nat × Nat × Nat
  | 8 => (391386, 59035818, 20807664, 10569586964)
  | _ => (0, 0, 0, 0)
theorem standard_L7_g6_3_22 : checkProfileCanon false 22 6 3 ivs_g6_3_22 = true :=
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

private def ivs_g9_2_22 : List AQInterval := [⟨13, 274, 3, 2867953, 3846310, 63872764206, 63186246947, 0⟩, ⟨13, 274, 3, 3846311, 3901434, 9406943120, 8607896216, 0⟩, ⟨8, 244, 2, 3901435, 3930000, 107457362469, 107182932249, 0⟩]
private def mask_g9_2_22 (i : Nat) : Bool := (i == 8) || (i == 13)
private def pTbl_g9_2_22 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_41, tailRank_79_41)
  | 13 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_2_22 : Nat → Nat × Nat × Nat × Nat
  | 8 => (366540, 55031840, 18795220, 9838111540)
  | 13 => (437976, 69791414, 23879191, 13238571346)
  | _ => (0, 0, 0, 0)
theorem standard_L7_g9_2_22 : checkProfileCanon false 22 9 2 ivs_g9_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2_22) (ySt := yStLit)
    (pSt := pSt_g9_2_22) (mask := mask_g9_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_2_22, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_79_41.symm
      · exact rank_eq_84_41.symm)
    (by
      intro i hi
      simp only [mask_g9_2_22, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_262_79_41.symm
      · exact groupStats_278_84_41.symm)
    (by decide +kernel)

private def ivs_g6_3_23 : List AQInterval := [⟨14, 293, 4, 3006827, 3526095, 15329053285, 14510816921, 0⟩, ⟨8, 260, 3, 3526096, 3930000, 36995077056, 36621324582, 0⟩]
private def mask_g6_3_23 (i : Nat) : Bool := (i == 8) || (i == 14)
private def pTbl_g6_3_23 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_40, tailRank_82_40)
  | 14 => (baseRank_82_37, tailRank_82_37)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_23 : Nat → Nat × Nat × Nat × Nat
  | 8 => (389623, 58573912, 20711601, 10448567592)
  | 14 => (412528, 65126547, 21870330, 12257286707)
  | _ => (0, 0, 0, 0)
theorem standard_L7_g6_3_23 : checkProfileCanon false 23 6 3 ivs_g6_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3_23) (ySt := yStLit)
    (pSt := pSt_g6_3_23) (mask := mask_g6_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_3_23, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_82_40.symm
      · exact rank_eq_82_37.symm)
    (by
      intro i hi
      simp only [mask_g6_3_23, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_261_82_40.symm
      · exact groupStats_276_82_37.symm)
    (by decide +kernel)

private def ivs_g9_2_23 : List AQInterval := [⟨13, 275, 3, 2999024, 3930000, 26979008667, 26296153112, 0⟩]
private def mask_g9_2_23 (i : Nat) : Bool := (i == 13)
private def pTbl_g9_2_23 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_2_23 : Nat → Nat × Nat × Nat × Nat
  | 13 => (436128, 69277670, 23776032, 13095750514)
  | _ => (0, 0, 0, 0)
theorem standard_L7_g9_2_23 : checkProfileCanon false 23 9 2 ivs_g9_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2_23) (ySt := yStLit)
    (pSt := pSt_g9_2_23) (mask := mask_g9_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_2_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_41.symm)
    (by
      intro i hi
      simp only [mask_g9_2_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_277_84_41.symm)
    (by decide +kernel)

private def ivs_g6_3_24 : List AQInterval := [⟨14, 294, 4, 3137898, 3391417, 0, 0, 0⟩, ⟨0, 169, 2, 3391418, 3640603, 19219350514, 19066249937, 0⟩, ⟨8, 261, 3, 3640604, 3930000, 38957070985, 38580518867, 0⟩]
private def mask_g6_3_24 (i : Nat) : Bool := (i == 0) || (i == 8) || (i == 14)
private def pTbl_g6_3_24 : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_52_22, tailRank_52_22)
  | 8 => (baseRank_82_40, tailRank_82_40)
  | 14 => (baseRank_82_37, tailRank_82_37)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_24 : Nat → Nat × Nat × Nat × Nat
  | 0 => (93403, 8455467, 3102355, 904782027)
  | 8 => (387860, 58113769, 20615538, 10328470269)
  | 14 => (410780, 64644099, 21775463, 12124131059)
  | _ => (0, 0, 0, 0)
theorem standard_L7_g6_3_24 : checkProfileCanon false 24 6 3 ivs_g6_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3_24) (ySt := yStLit)
    (pSt := pSt_g6_3_24) (mask := mask_g6_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_3_24, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with (rfl | rfl) | rfl
      · exact rank_eq_52_22.symm
      · exact rank_eq_82_40.symm
      · exact rank_eq_82_37.symm)
    (by
      intro i hi
      simp only [mask_g6_3_24, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with (rfl | rfl) | rfl
      · exact groupStats_156_52_22.symm
      · exact groupStats_260_82_40.symm
      · exact groupStats_275_82_37.symm)
    (by decide +kernel)

private def ivs_g9_2_24 : List AQInterval := [⟨13, 275, 3, 3130095, 3930000, 0, 0, 0⟩]
private def mask_g9_2_24 (i : Nat) : Bool := (i == 13)
private def pTbl_g9_2_24 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_84_41, tailRank_84_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_2_24 : Nat → Nat × Nat × Nat × Nat
  | 13 => (434280, 68765774, 23672873, 12953955322)
  | _ => (0, 0, 0, 0)
theorem standard_L7_g9_2_24 : checkProfileCanon false 24 9 2 ivs_g9_2_24 = true :=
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

private def ivs_g6_3_25 : List AQInterval := [⟨0, 168, 2, 3268969, 3731303, 17586513080, 17478079399, 0⟩, ⟨0, 169, 2, 3731304, 3812798, 0, 0, 0⟩, ⟨0, 169, 2, 3812799, 3930000, 0, 0, 0⟩]
private def mask_g6_3_25 (i : Nat) : Bool := (i == 0)
private def pTbl_g6_3_25 : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_52_22, tailRank_52_22)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_25 : Nat → Nat × Nat × Nat × Nat
  | 0 => (92690, 8344239, 3077998, 887430459)
  | _ => (0, 0, 0, 0)
theorem standard_L7_g6_3_25 : checkProfileCanon false 25 6 3 ivs_g6_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3_25) (ySt := yStLit)
    (pSt := pSt_g6_3_25) (mask := mask_g6_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_3_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_52_22.symm)
    (by
      intro i hi
      simp only [mask_g6_3_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_155_52_22.symm)
    (by decide +kernel)

private def ivs_g9_2_25 : List AQInterval := [⟨2, 191, 2, 3261166, 3747456, 36276784424, 36090360643, 0⟩, ⟨2, 193, 2, 3747457, 3899167, 0, 0, 0⟩, ⟨2, 191, 2, 3899168, 3930000, 0, 0, 0⟩]
private def mask_g9_2_25 (i : Nat) : Bool := (i == 2)
private def pTbl_g9_2_25 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_62_29, tailRank_62_29)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_2_25 : Nat → Nat × Nat × Nat × Nat
  | 2 => (158100, 16987505, 6322235, 2155269605)
  | _ => (0, 0, 0, 0)
theorem standard_L7_g9_2_25 : checkProfileCanon false 25 9 2 ivs_g9_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2_25) (ySt := yStLit)
    (pSt := pSt_g9_2_25) (mask := mask_g9_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_2_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_62_29.symm)
    (by
      intro i hi
      simp only [mask_g9_2_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_185_62_29.symm)
    (by decide +kernel)

private def ivs_g6_3_26 : List AQInterval := [⟨0, 170, 2, 3400040, 3930000, 7334473629, 7227057464, 0⟩]
private def mask_g6_3_26 (i : Nat) : Bool := (i == 0)
private def pTbl_g6_3_26 : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_52_22, tailRank_52_22)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_26 : Nat → Nat × Nat × Nat × Nat
  | 0 => (91977, 8233724, 3053641, 870300634)
  | _ => (0, 0, 0, 0)
theorem standard_L7_g6_3_26 : checkProfileCanon false 26 6 3 ivs_g6_3_26 = true :=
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

private def ivs_g9_2_26 : List AQInterval := [⟨2, 192, 2, 3392237, 3930000, 13751598622, 13567410466, 0⟩]
private def mask_g9_2_26 (i : Nat) : Bool := (i == 2)
private def pTbl_g9_2_26 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_62_29, tailRank_62_29)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_2_26 : Nat → Nat × Nat × Nat × Nat
  | 2 => (157080, 16798805, 6280320, 2120360105)
  | _ => (0, 0, 0, 0)
theorem standard_L7_g9_2_26 : checkProfileCanon false 26 9 2 ivs_g9_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2_26) (ySt := yStLit)
    (pSt := pSt_g9_2_26) (mask := mask_g9_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_2_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_62_29.symm)
    (by
      intro i hi
      simp only [mask_g9_2_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_184_62_29.symm)
    (by decide +kernel)

private def ivs_g6_3_27 : List AQInterval := [⟨0, 170, 2, 3531111, 3930000, 0, 0, 0⟩]
private def mask_g6_3_27 (i : Nat) : Bool := (i == 0)
private def pTbl_g6_3_27 : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_52_22, tailRank_52_22)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_27 : Nat → Nat × Nat × Nat × Nat
  | 0 => (91264, 8123922, 3029284, 853391126)
  | _ => (0, 0, 0, 0)
theorem standard_L7_g6_3_27 : checkProfileCanon false 27 6 3 ivs_g6_3_27 = true :=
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

private def ivs_g9_2_27 : List AQInterval := [⟨2, 192, 2, 3523308, 3930000, 0, 0, 0⟩]
private def mask_g9_2_27 (i : Nat) : Bool := (i == 2)
private def pTbl_g9_2_27 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_62_29, tailRank_62_29)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_2_27 : Nat → Nat × Nat × Nat × Nat
  | 2 => (156060, 16611125, 6238405, 2085826985)
  | _ => (0, 0, 0, 0)
theorem standard_L7_g9_2_27 : checkProfileCanon false 27 9 2 ivs_g9_2_27 = true :=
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

private def ivs_g6_3_28 : List AQInterval := [⟨0, 171, 2, 3662182, 3930000, 0, 0, 0⟩]
private def mask_g6_3_28 (i : Nat) : Bool := (i == 0)
private def pTbl_g6_3_28 : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_52_22, tailRank_52_22)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_28 : Nat → Nat × Nat × Nat × Nat
  | 0 => (90551, 8014833, 3004927, 836700509)
  | _ => (0, 0, 0, 0)
theorem standard_L7_g6_3_28 : checkProfileCanon false 28 6 3 ivs_g6_3_28 = true :=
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

private def ivs_g9_2_28 : List AQInterval := [⟨2, 193, 2, 3654379, 3930000, 0, 0, 0⟩]
private def mask_g9_2_28 (i : Nat) : Bool := (i == 2)
private def pTbl_g9_2_28 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_62_29, tailRank_62_29)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_2_28 : Nat → Nat × Nat × Nat × Nat
  | 2 => (155040, 16424465, 6196490, 2051668205)
  | _ => (0, 0, 0, 0)
theorem standard_L7_g9_2_28 : checkProfileCanon false 28 9 2 ivs_g9_2_28 = true :=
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

private def ivs_g6_3_3 : List AQInterval := [⟨8, 232, 6, 385407, 929411, 81586296353, 80408199404, 0⟩, ⟨8, 233, 6, 929412, 949701, 86099530, 0, 0⟩, ⟨8, 245, 6, 949702, 1418185, 0, 0, 0⟩, ⟨8, 245, 5, 1418186, 1430503, 0, 0, 0⟩, ⟨8, 221, 2, 1430504, 3424071, 318647217053, 318196664891, 0⟩, ⟨8, 221, 2, 3424072, 3508906, 0, 0, 0⟩, ⟨8, 174, 0, 3508907, 3930000, 0, 0, 0⟩]
private def mask_g6_3_3 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_3_3 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_40, tailRank_82_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_3 : Nat → Nat × Nat × Nat × Nat
  | 8 => (424883, 68147002, 22632861, 13048833922)
  | _ => (0, 0, 0, 0)
theorem standard_L7_g6_3_3 : checkProfileCanon false 3 6 3 ivs_g6_3_3 = true :=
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

private def ivs_g6_3_4 : List AQInterval := [⟨8, 239, 6, 516478, 1139709, 55650468104, 54477519418, 0⟩, ⟨8, 239, 6, 1139710, 1155490, 0, 0, 0⟩, ⟨8, 241, 5, 1155491, 1640739, 49543810849, 48565724679, 0⟩, ⟨8, 241, 5, 1640740, 1658790, 0, 0, 0⟩, ⟨8, 201, 0, 1658791, 3930000, 532426000000, 532320313439, 0⟩]
private def mask_g6_3_4 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_3_4 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_40, tailRank_82_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_4 : Nat → Nat × Nat × Nat × Nat
  | 8 => (423120, 67651599, 22536798, 12909625679)
  | _ => (0, 0, 0, 0)
theorem standard_L7_g6_3_4 : checkProfileCanon false 4 6 3 ivs_g6_3_4 = true :=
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

private def ivs_g6_3_5 : List AQInterval := [⟨8, 245, 6, 647549, 1303784, 33555070791, 32386508040, 0⟩, ⟨8, 245, 6, 1303785, 1319060, 0, 0, 0⟩, ⟨8, 247, 5, 1319061, 1857478, 32068392513, 31093775213, 0⟩, ⟨8, 247, 5, 1857479, 1875463, 0, 0, 0⟩, ⟨8, 198, 0, 1875464, 3930000, 489667379952, 489621733698, 0⟩]
private def mask_g6_3_5 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_3_5 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_40, tailRank_82_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_5 : Nat → Nat × Nat × Nat × Nat
  | 8 => (421357, 67157959, 22440735, 12771406479)
  | _ => (0, 0, 0, 0)
theorem standard_L7_g6_3_5 : checkProfileCanon false 5 6 3 ivs_g6_3_5 = true :=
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

private def ivs_g6_3_6 : List AQInterval := [⟨8, 250, 6, 778620, 1440424, 11078951755, 9914850514, 0⟩, ⟨8, 250, 6, 1440425, 1457447, 0, 0, 0⟩, ⟨8, 252, 5, 1457448, 2008433, 28193087804, 27219239752, 0⟩, ⟨8, 252, 5, 2008434, 2027809, 0, 0, 0⟩, ⟨8, 199, 0, 2027810, 3930000, 495593165299, 495516550794, 0⟩]
private def mask_g6_3_6 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_3_6 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_40, tailRank_82_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_6 : Nat → Nat × Nat × Nat × Nat
  | 8 => (419594, 66666082, 22344672, 12634172796)
  | _ => (0, 0, 0, 0)
theorem standard_L7_g6_3_6 : checkProfileCanon false 6 6 3 ivs_g6_3_6 = true :=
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

private def ivs_g6_3_7 : List AQInterval := [⟨8, 253, 6, 909691, 1468317, 0, 0, 0⟩, ⟨8, 252, 5, 1468318, 1482167, 37286321030, 36612368272, 0⟩, ⟨8, 252, 5, 1482168, 2022465, 9684299733, 8714125675, 0⟩, ⟨8, 252, 5, 2022466, 2031360, 0, 0, 0⟩, ⟨8, 252, 4, 2031361, 2039771, 8541521451, 7557801299, 0⟩, ⟨8, 241, 3, 2039772, 3066852, 168969286034, 168354794597, 0⟩, ⟨8, 241, 3, 3066853, 3107336, 0, 0, 0⟩, ⟨8, 174, 0, 3107337, 3930000, 0, 0, 0⟩]
private def mask_g6_3_7 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_3_7 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_40, tailRank_82_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_7 : Nat → Nat × Nat × Nat × Nat
  | 8 => (417831, 66175968, 22248609, 12497921104)
  | _ => (0, 0, 0, 0)
theorem standard_L7_g6_3_7 : checkProfileCanon false 7 6 3 ivs_g6_3_7 = true :=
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

private def ivs_g9_2_7 : List AQInterval := [⟨8, 247, 4, 901888, 1950079, 2005233516, 1230234098, 0⟩, ⟨8, 247, 4, 1950080, 1959590, 638281033, 0, 0⟩, ⟨8, 248, 4, 1959591, 1968182, 638281033, 0, 0⟩, ⟨8, 244, 3, 1968183, 1977200, 88084974801, 87660485727, 0⟩, ⟨8, 243, 3, 1977201, 2952266, 41722093539, 41132860669, 0⟩, ⟨8, 243, 3, 2952267, 2985249, 0, 0, 0⟩, ⟨8, 187, 0, 2985250, 3930000, 0, 0, 0⟩]
private def mask_g9_2_7 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_2_7 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_41, tailRank_79_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_2_7 : Nat → Nat × Nat × Nat × Nat
  | 8 => (391140, 61673840, 20086720, 11631910740)
  | _ => (0, 0, 0, 0)
theorem standard_L7_g9_2_7 : checkProfileCanon false 7 9 2 ivs_g9_2_7 = true :=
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

private def ivs_g6_3_8 : List AQInterval := [⟨8, 250, 6, 1040762, 1385152, 0, 0, 0⟩, ⟨8, 250, 5, 1385153, 1396483, 61520291355, 60829747173, 0⟩, ⟨8, 250, 5, 1396484, 1904164, 31816162608, 30841595376, 0⟩, ⟨8, 250, 5, 1904165, 1921451, 0, 0, 0⟩, ⟨8, 251, 4, 1921452, 2531592, 82784844606, 81993810435, 0⟩, ⟨8, 251, 4, 2531593, 2557283, 0, 0, 0⟩, ⟨8, 190, 0, 2557284, 3930000, 0, 0, 0⟩]
private def mask_g6_3_8 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_3_8 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_40, tailRank_82_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_8 : Nat → Nat × Nat × Nat × Nat
  | 8 => (416068, 65687617, 22152546, 12362647877)
  | _ => (0, 0, 0, 0)
theorem standard_L7_g6_3_8 : checkProfileCanon false 8 6 3 ivs_g6_3_8 = true :=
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

private def ivs_g9_2_8 : List AQInterval := [⟨8, 247, 4, 1032959, 1913503, 0, 0, 0⟩, ⟨8, 242, 3, 1913504, 1930151, 85588986656, 85169699473, 0⟩, ⟨8, 242, 3, 1930152, 2839014, 53984538166, 53392871201, 0⟩, ⟨8, 242, 3, 2839015, 2873693, 4031077056, 3663867936, 0⟩, ⟨8, 197, 0, 2873694, 3930000, 464120000000, 464027872180, 0⟩]
private def mask_g9_2_8 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_2_8 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_41, tailRank_79_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_2_8 : Nat → Nat × Nat × Nat × Nat
  | 8 => (389500, 61219560, 20000620, 11506075180)
  | _ => (0, 0, 0, 0)
theorem standard_L7_g9_2_8 : checkProfileCanon false 8 9 2 ivs_g9_2_8 = true :=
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

private def ivs_g6_3_9 : List AQInterval := [⟨8, 245, 5, 1171833, 1588675, 80263876326, 79279692223, 0⟩, ⟨8, 246, 5, 1588676, 1631554, 4506431421, 3882810720, 0⟩, ⟨8, 258, 5, 1631555, 2168548, 13188275678, 12217406081, 0⟩, ⟨8, 258, 5, 2168549, 2187666, 0, 0, 0⟩, ⟨8, 258, 4, 2187667, 2902714, 36901459292, 36119532973, 0⟩, ⟨8, 258, 4, 2902715, 2927565, 0, 0, 0⟩, ⟨8, 182, 0, 2927566, 3930000, 0, 0, 0⟩]
private def mask_g6_3_9 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_3_9 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_40, tailRank_82_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_3_9 : Nat → Nat × Nat × Nat × Nat
  | 8 => (414305, 65201029, 22056483, 12228349589)
  | _ => (0, 0, 0, 0)
theorem standard_L7_g6_3_9 : checkProfileCanon false 9 6 3 ivs_g6_3_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3_9) (ySt := yStLit)
    (pSt := pSt_g6_3_9) (mask := mask_g6_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_3_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_40.symm)
    (by
      intro i hi
      simp only [mask_g6_3_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_275_82_40.symm)
    (by decide +kernel)

private def ivs_g9_2_9 : List AQInterval := [⟨8, 246, 4, 1164030, 1850839, 0, 0, 0⟩, ⟨8, 240, 3, 1850840, 1865991, 83208998575, 82794915665, 0⟩, ⟨8, 240, 3, 1865992, 2672142, 63402216658, 62808680283, 0⟩, ⟨8, 240, 3, 2672143, 2704937, 2079089200, 1717088720, 0⟩, ⟨8, 233, 2, 2704938, 3930000, 135615323467, 135201103135, 0⟩]
private def mask_g9_2_9 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_2_9 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_41, tailRank_79_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_2_9 : Nat → Nat × Nat × Nat × Nat
  | 8 => (387860, 60766920, 19914520, 11381146540)
  | _ => (0, 0, 0, 0)
theorem standard_L7_g9_2_9 : checkProfileCanon false 9 9 2 ivs_g9_2_9 = true :=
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

theorem groupLo_9_2_ok (d : Nat) (hd1 : 7 ≤ d) (hd2 : d ≤ 28) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 9 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => exact ⟨ivs_g9_2_7, standard_L7_g9_2_7⟩
  | 8 => exact ⟨ivs_g9_2_8, standard_L7_g9_2_8⟩
  | 9 => exact ⟨ivs_g9_2_9, standard_L7_g9_2_9⟩
  | 10 => exact ⟨ivs_g9_2_10, standard_L7_g9_2_10⟩
  | 11 => exact ⟨ivs_g9_2_11, standard_L7_g9_2_11⟩
  | 12 => exact ⟨ivs_g9_2_12, standard_L7_g9_2_12⟩
  | 13 => exact ⟨ivs_g9_2_13, standard_L7_g9_2_13⟩
  | 14 => exact ⟨ivs_g9_2_14, standard_L7_g9_2_14⟩
  | 15 => exact ⟨ivs_g9_2_15, standard_L7_g9_2_15⟩
  | 16 => exact ⟨ivs_g9_2_16, standard_L7_g9_2_16⟩
  | 17 => exact ⟨ivs_g9_2_17, standard_L7_g9_2_17⟩
  | 18 => exact ⟨ivs_g9_2_18, standard_L7_g9_2_18⟩
  | 19 => exact ⟨ivs_g9_2_19, standard_L7_g9_2_19⟩
  | 20 => exact ⟨ivs_g9_2_20, standard_L7_g9_2_20⟩
  | 21 => exact ⟨ivs_g9_2_21, standard_L7_g9_2_21⟩
  | 22 => exact ⟨ivs_g9_2_22, standard_L7_g9_2_22⟩
  | 23 => exact ⟨ivs_g9_2_23, standard_L7_g9_2_23⟩
  | 24 => exact ⟨ivs_g9_2_24, standard_L7_g9_2_24⟩
  | 25 => exact ⟨ivs_g9_2_25, standard_L7_g9_2_25⟩
  | 26 => exact ⟨ivs_g9_2_26, standard_L7_g9_2_26⟩
  | 27 => exact ⟨ivs_g9_2_27, standard_L7_g9_2_27⟩
  | 28 => exact ⟨ivs_g9_2_28, standard_L7_g9_2_28⟩
  | _ + 29 => omega

theorem groupLo_6_3_ok (d : Nat) (hd1 : 3 ≤ d) (hd2 : d ≤ 28) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 6 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => exact ⟨ivs_g6_3_3, standard_L7_g6_3_3⟩
  | 4 => exact ⟨ivs_g6_3_4, standard_L7_g6_3_4⟩
  | 5 => exact ⟨ivs_g6_3_5, standard_L7_g6_3_5⟩
  | 6 => exact ⟨ivs_g6_3_6, standard_L7_g6_3_6⟩
  | 7 => exact ⟨ivs_g6_3_7, standard_L7_g6_3_7⟩
  | 8 => exact ⟨ivs_g6_3_8, standard_L7_g6_3_8⟩
  | 9 => exact ⟨ivs_g6_3_9, standard_L7_g6_3_9⟩
  | 10 => exact ⟨ivs_g6_3_10, standard_L7_g6_3_10⟩
  | 11 => exact ⟨ivs_g6_3_11, standard_L7_g6_3_11⟩
  | 12 => exact ⟨ivs_g6_3_12, standard_L7_g6_3_12⟩
  | 13 => exact ⟨ivs_g6_3_13, standard_L7_g6_3_13⟩
  | 14 => exact ⟨ivs_g6_3_14, standard_L7_g6_3_14⟩
  | 15 => exact ⟨ivs_g6_3_15, standard_L7_g6_3_15⟩
  | 16 => exact ⟨ivs_g6_3_16, standard_L7_g6_3_16⟩
  | 17 => exact ⟨ivs_g6_3_17, standard_L7_g6_3_17⟩
  | 18 => exact ⟨ivs_g6_3_18, standard_L7_g6_3_18⟩
  | 19 => exact ⟨ivs_g6_3_19, standard_L7_g6_3_19⟩
  | 20 => exact ⟨ivs_g6_3_20, standard_L7_g6_3_20⟩
  | 21 => exact ⟨ivs_g6_3_21, standard_L7_g6_3_21⟩
  | 22 => exact ⟨ivs_g6_3_22, standard_L7_g6_3_22⟩
  | 23 => exact ⟨ivs_g6_3_23, standard_L7_g6_3_23⟩
  | 24 => exact ⟨ivs_g6_3_24, standard_L7_g6_3_24⟩
  | 25 => exact ⟨ivs_g6_3_25, standard_L7_g6_3_25⟩
  | 26 => exact ⟨ivs_g6_3_26, standard_L7_g6_3_26⟩
  | 27 => exact ⟨ivs_g6_3_27, standard_L7_g6_3_27⟩
  | 28 => exact ⟨ivs_g6_3_28, standard_L7_g6_3_28⟩
  | _ + 29 => omega

end Koala7000.Anchor25QCert
