import ProximityPrize.SubmissionLower.Anchor25QCertBanks
import ProximityPrize.SubmissionLower.AnchorRankGroup14
import ProximityPrize.SubmissionLower.AnchorRankGroup6
import ProximityPrize.SubmissionLower.AnchorRankGroup7
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank5

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

private def ivs_g9_3_10 : List AQInterval := [⟨8, 244, 4, 1295101, 1782514, 0, 0, 0⟩, ⟨8, 237, 3, 1782515, 1794397, 96272998575, 95856322461, 0⟩, ⟨8, 237, 3, 1794398, 2431303, 73018465837, 72423020637, 0⟩, ⟨8, 237, 3, 2431304, 2469807, 31249070985, 30874048905, 0⟩, ⟨8, 253, 3, 2469808, 3539939, 2628581769, 2047108961, 0⟩, ⟨8, 253, 3, 3539940, 3546704, 0, 0, 0⟩, ⟨8, 253, 2, 3546705, 3571650, 1331870272, 732402811, 0⟩, ⟨8, 185, 0, 3571651, 3930000, 0, 0, 0⟩]
private def mask_g9_3_10 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_3_10 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_40, tailRank_79_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_3_10 : Nat → Nat × Nat × Nat × Nat
  | 8 => (386220, 60315920, 19828420, 11257121540)
  | _ => (0, 0, 0, 0)
theorem standard_L9_g9_3_10 : checkProfileCanon false 10 9 3 ivs_g9_3_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3_10) (ySt := yStLit)
    (pSt := pSt_g9_3_10) (mask := mask_g9_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_3_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_40.symm)
    (by
      intro i hi
      simp only [mask_g9_3_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_274_79_40.symm)
    (by decide +kernel)

private def ivs_g9_3_11 : List AQInterval := [⟨13, 270, 4, 1426172, 2424170, 919895548, 12900398, 0⟩, ⟨13, 270, 4, 2424171, 2424217, 0, 0, 0⟩, ⟨13, 271, 4, 2424218, 2424427, 0, 0, 0⟩, ⟨13, 262, 3, 2424428, 2442703, 191850819214, 191363005861, 0⟩, ⟨13, 262, 3, 2442704, 3367920, 106408106968, 105717368076, 0⟩, ⟨13, 262, 3, 3367921, 3399158, 2734919514, 2305695024, 0⟩, ⟨13, 209, 0, 3399159, 3930000, 1099620000000, 1099510862715, 0⟩]
private def mask_g9_3_11 (i : Nat) : Bool := (i == 13)
private def pTbl_g9_3_11 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_84_40, tailRank_84_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_3_11 : Nat → Nat × Nat × Nat × Nat
  | 13 => (457560, 75441435, 24952190, 14854158345)
  | _ => (0, 0, 0, 0)
theorem standard_L9_g9_3_11 : checkProfileCanon false 11 9 3 ivs_g9_3_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3_11) (ySt := yStLit)
    (pSt := pSt_g9_3_11) (mask := mask_g9_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_3_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_40.symm)
    (by
      intro i hi
      simp only [mask_g9_3_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_289_84_40.symm)
    (by decide +kernel)

private def ivs_g9_3_12 : List AQInterval := [⟨13, 269, 4, 1557243, 2372539, 0, 0, 0⟩, ⟨13, 261, 3, 2372540, 2388840, 188778825826, 188293942333, 0⟩, ⟨13, 261, 3, 2388841, 3235721, 145701703341, 145007064559, 0⟩, ⟨13, 261, 3, 3235722, 3268414, 142926246, 0, 0⟩, ⟨13, 247, 2, 3268415, 3930000, 306508074150, 306061634110, 0⟩]
private def mask_g9_3_12 (i : Nat) : Bool := (i == 13)
private def pTbl_g9_3_12 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_84_40, tailRank_84_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_3_12 : Nat → Nat × Nat × Nat × Nat
  | 13 => (455715, 74908230, 24849280, 14700062100)
  | _ => (0, 0, 0, 0)
theorem standard_L9_g9_3_12 : checkProfileCanon false 12 9 3 ivs_g9_3_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3_12) (ySt := yStLit)
    (pSt := pSt_g9_3_12) (mask := mask_g9_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_3_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_40.symm)
    (by
      intro i hi
      simp only [mask_g9_3_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_288_84_40.symm)
    (by decide +kernel)

private def ivs_g9_3_13 : List AQInterval := [⟨13, 268, 4, 1688314, 2314326, 0, 0, 0⟩, ⟨13, 258, 3, 2314327, 2329418, 218134825826, 217647028750, 0⟩, ⟨13, 259, 3, 2329419, 3056239, 170903261060, 170206121023, 0⟩, ⟨13, 259, 3, 3056240, 3095334, 32254919514, 31822765164, 0⟩, ⟨13, 271, 3, 3095335, 3930000, 0, 0, 0⟩]
private def mask_g9_3_13 (i : Nat) : Bool := (i == 13)
private def pTbl_g9_3_13 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_84_40, tailRank_84_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_3_13 : Nat → Nat × Nat × Nat × Nat
  | 13 => (453870, 74376870, 24746370, 14547030420)
  | _ => (0, 0, 0, 0)
theorem standard_L9_g9_3_13 : checkProfileCanon false 13 9 3 ivs_g9_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3_13) (ySt := yStLit)
    (pSt := pSt_g9_3_13) (mask := mask_g9_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_3_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_40.symm)
    (by
      intro i hi
      simp only [mask_g9_3_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_287_84_40.symm)
    (by decide +kernel)

private def ivs_g9_3_14 : List AQInterval := [⟨13, 266, 4, 1819385, 2247230, 0, 0, 0⟩, ⟨13, 255, 3, 2247231, 2259510, 209426845748, 208947821975, 0⟩, ⟨13, 255, 3, 2259511, 2779954, 171398719860, 170701530649, 0⟩, ⟨13, 255, 3, 2779955, 2816261, 96494906054, 96051032264, 0⟩, ⟨13, 270, 3, 2816262, 3817101, 50840745939, 50155522107, 0⟩, ⟨13, 270, 3, 3817102, 3847802, 0, 0, 0⟩, ⟨13, 214, 0, 3847803, 3930000, 1114380000000, 1114269397785, 0⟩]
private def mask_g9_3_14 (i : Nat) : Bool := (i == 13)
private def pTbl_g9_3_14 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_84_40, tailRank_84_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_3_14 : Nat → Nat × Nat × Nat × Nat
  | 13 => (452025, 73847355, 24643460, 14395059615)
  | _ => (0, 0, 0, 0)
theorem standard_L9_g9_3_14 : checkProfileCanon false 14 9 3 ivs_g9_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3_14) (ySt := yStLit)
    (pSt := pSt_g9_3_14) (mask := mask_g9_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_3_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_40.symm)
    (by
      intro i hi
      simp only [mask_g9_3_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_286_84_40.symm)
    (by decide +kernel)

private def ivs_g9_3_15 : List AQInterval := [⟨8, 245, 3, 1950456, 2701014, 76028763183, 75432720439, 0⟩, ⟨8, 245, 3, 2701015, 2768805, 6979058850, 6604036770, 0⟩, ⟨8, 259, 3, 2768806, 3736928, 0, 0, 0⟩, ⟨8, 260, 3, 3736929, 3761985, 0, 0, 0⟩, ⟨8, 237, 2, 3761986, 3930000, 95191390776, 94930633236, 0⟩]
private def mask_g9_3_15 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_3_15 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_40, tailRank_79_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_3_15 : Nat → Nat × Nat × Nat × Nat
  | 8 => (378020, 58085520, 19397920, 10650436340)
  | _ => (0, 0, 0, 0)
theorem standard_L9_g9_3_15 : checkProfileCanon false 15 9 3 ivs_g9_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3_15) (ySt := yStLit)
    (pSt := pSt_g9_3_15) (mask := mask_g9_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_3_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_40.symm)
    (by
      intro i hi
      simp only [mask_g9_3_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_269_79_40.symm)
    (by decide +kernel)

private def ivs_g9_3_16 : List AQInterval := [⟨8, 250, 3, 2081527, 3016945, 59238426032, 58645716170, 0⟩, ⟨8, 250, 3, 3016946, 3052911, 0, 0, 0⟩, ⟨8, 264, 3, 3052912, 3922468, 0, 0, 0⟩, ⟨8, 265, 3, 3922469, 3930000, 0, 0, 0⟩]
private def mask_g9_3_16 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_3_16 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_40, tailRank_79_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_3_16 : Nat → Nat × Nat × Nat × Nat
  | 8 => (376380, 57644360, 19311820, 10531764300)
  | _ => (0, 0, 0, 0)
theorem standard_L9_g9_3_16 : checkProfileCanon false 16 9 3 ivs_g9_3_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3_16) (ySt := yStLit)
    (pSt := pSt_g9_3_16) (mask := mask_g9_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_3_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_40.symm)
    (by
      intro i hi
      simp only [mask_g9_3_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_268_79_40.symm)
    (by decide +kernel)

private def ivs_g9_3_17 : List AQInterval := [⟨8, 254, 3, 2212598, 3232806, 47677773007, 47087357935, 0⟩, ⟨8, 254, 3, 3232807, 3266842, 0, 0, 0⟩, ⟨8, 265, 3, 3266843, 3930000, 0, 0, 0⟩]
private def mask_g9_3_17 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_3_17 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_40, tailRank_79_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_3_17 : Nat → Nat × Nat × Nat × Nat
  | 8 => (374740, 57204840, 19225720, 10413972940)
  | _ => (0, 0, 0, 0)
theorem standard_L9_g9_3_17 : checkProfileCanon false 17 9 3 ivs_g9_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3_17) (ySt := yStLit)
    (pSt := pSt_g9_3_17) (mask := mask_g9_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_3_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_40.symm)
    (by
      intro i hi
      simp only [mask_g9_3_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_267_79_40.symm)
    (by decide +kernel)

private def ivs_g9_3_18 : List AQInterval := [⟨8, 257, 3, 2343669, 3407613, 34483681340, 33895885294, 0⟩, ⟨8, 257, 3, 3407614, 3440224, 0, 0, 0⟩, ⟨8, 266, 3, 3440225, 3930000, 0, 0, 0⟩]
private def mask_g9_3_18 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_3_18 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_40, tailRank_79_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_3_18 : Nat → Nat × Nat × Nat × Nat
  | 8 => (373100, 56766960, 19139620, 10297058980)
  | _ => (0, 0, 0, 0)
theorem standard_L9_g9_3_18 : checkProfileCanon false 18 9 3 ivs_g9_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3_18) (ySt := yStLit)
    (pSt := pSt_g9_3_18) (mask := mask_g9_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_3_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_40.symm)
    (by
      intro i hi
      simp only [mask_g9_3_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_266_79_40.symm)
    (by decide +kernel)

private def ivs_g9_3_19 : List AQInterval := [⟨8, 260, 3, 2474740, 3563355, 23381279895, 22795687676, 0⟩, ⟨8, 260, 3, 3563356, 3596929, 0, 0, 0⟩, ⟨8, 267, 3, 3596930, 3930000, 0, 0, 0⟩]
private def mask_g9_3_19 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_3_19 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_40, tailRank_79_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_3_19 : Nat → Nat × Nat × Nat × Nat
  | 8 => (371460, 56330720, 19053520, 10181019140)
  | _ => (0, 0, 0, 0)
theorem standard_L9_g9_3_19 : checkProfileCanon false 19 9 3 ivs_g9_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3_19) (ySt := yStLit)
    (pSt := pSt_g9_3_19) (mask := mask_g9_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_3_19, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_40.symm)
    (by
      intro i hi
      simp only [mask_g9_3_19, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_265_79_40.symm)
    (by decide +kernel)

private def ivs_g9_3_20 : List AQInterval := [⟨8, 262, 3, 2605811, 3705152, 7944526778, 7361998755, 0⟩, ⟨8, 262, 3, 3705153, 3735288, 0, 0, 0⟩, ⟨8, 268, 3, 3735289, 3930000, 0, 0, 0⟩]
private def mask_g9_3_20 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_3_20 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_40, tailRank_79_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_3_20 : Nat → Nat × Nat × Nat × Nat
  | 8 => (369820, 55896120, 18967420, 10065850140)
  | _ => (0, 0, 0, 0)
theorem standard_L9_g9_3_20 : checkProfileCanon false 20 9 3 ivs_g9_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3_20) (ySt := yStLit)
    (pSt := pSt_g9_3_20) (mask := mask_g9_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_3_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_40.symm)
    (by
      intro i hi
      simp only [mask_g9_3_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_264_79_40.symm)
    (by decide +kernel)

private def ivs_g9_3_21 : List AQInterval := [⟨8, 265, 3, 2736882, 3822668, 728923019, 147827293, 0⟩, ⟨8, 265, 3, 3822669, 3823724, 0, 0, 0⟩, ⟨8, 266, 3, 3823725, 3845746, 0, 0, 0⟩, ⟨8, 243, 2, 3845747, 3930000, 105689366505, 105416889525, 0⟩]
private def mask_g9_3_21 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_3_21 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_40, tailRank_79_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_3_21 : Nat → Nat × Nat × Nat × Nat
  | 8 => (368180, 55463160, 18881320, 9951548700)
  | _ => (0, 0, 0, 0)
theorem standard_L9_g9_3_21 : checkProfileCanon false 21 9 3 ivs_g9_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3_21) (ySt := yStLit)
    (pSt := pSt_g9_3_21) (mask := mask_g9_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_3_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_40.symm)
    (by
      intro i hi
      simp only [mask_g9_3_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_263_79_40.symm)
    (by decide +kernel)

private def ivs_g9_3_22 : List AQInterval := [⟨13, 276, 3, 2867953, 3901434, 70206272827, 69519126966, 0⟩, ⟨8, 244, 2, 3901435, 3930000, 107457362469, 107182932249, 0⟩]
private def mask_g9_3_22 (i : Nat) : Bool := (i == 8) || (i == 13)
private def pTbl_g9_3_22 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_40, tailRank_79_40)
  | 13 => (baseRank_84_40, tailRank_84_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_3_22 : Nat → Nat × Nat × Nat × Nat
  | 8 => (366540, 55031840, 18795220, 9838111540)
  | 13 => (437265, 69677655, 23820180, 13217041875)
  | _ => (0, 0, 0, 0)
theorem standard_L9_g9_3_22 : checkProfileCanon false 22 9 3 ivs_g9_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3_22) (ySt := yStLit)
    (pSt := pSt_g9_3_22) (mask := mask_g9_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_3_22, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_79_40.symm
      · exact rank_eq_84_40.symm)
    (by
      intro i hi
      simp only [mask_g9_3_22, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_262_79_40.symm
      · exact groupStats_278_84_40.symm)
    (by decide +kernel)

private def ivs_g9_3_23 : List AQInterval := [⟨13, 275, 3, 2999024, 3930000, 15809923079, 15128176056, 0⟩]
private def mask_g9_3_23 (i : Nat) : Bool := (i == 13)
private def pTbl_g9_3_23 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_84_40, tailRank_84_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_3_23 : Nat → Nat × Nat × Nat × Nat
  | 13 => (435420, 69164745, 23717270, 13074452895)
  | _ => (0, 0, 0, 0)
theorem standard_L9_g9_3_23 : checkProfileCanon false 23 9 3 ivs_g9_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3_23) (ySt := yStLit)
    (pSt := pSt_g9_3_23) (mask := mask_g9_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_3_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_40.symm)
    (by
      intro i hi
      simp only [mask_g9_3_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_277_84_40.symm)
    (by decide +kernel)

private def ivs_g9_3_24 : List AQInterval := [⟨13, 275, 3, 3130095, 3930000, 0, 0, 0⟩]
private def mask_g9_3_24 (i : Nat) : Bool := (i == 13)
private def pTbl_g9_3_24 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_84_40, tailRank_84_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_3_24 : Nat → Nat × Nat × Nat × Nat
  | 13 => (433575, 68653680, 23614360, 12932887890)
  | _ => (0, 0, 0, 0)
theorem standard_L9_g9_3_24 : checkProfileCanon false 24 9 3 ivs_g9_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3_24) (ySt := yStLit)
    (pSt := pSt_g9_3_24) (mask := mask_g9_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_3_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_40.symm)
    (by
      intro i hi
      simp only [mask_g9_3_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_276_84_40.symm)
    (by decide +kernel)

private def ivs_g9_3_25 : List AQInterval := [⟨2, 193, 2, 3261166, 3930000, 24677166295, 24491893777, 0⟩]
private def mask_g9_3_25 (i : Nat) : Bool := (i == 2)
private def pTbl_g9_3_25 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_62_28, tailRank_62_28)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_3_25 : Nat → Nat × Nat × Nat × Nat
  | 2 => (157325, 16903810, 6275745, 2144678760)
  | _ => (0, 0, 0, 0)
theorem standard_L9_g9_3_25 : checkProfileCanon false 25 9 3 ivs_g9_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3_25) (ySt := yStLit)
    (pSt := pSt_g9_3_25) (mask := mask_g9_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_3_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_62_28.symm)
    (by
      intro i hi
      simp only [mask_g9_3_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_185_62_28.symm)
    (by decide +kernel)

private def ivs_g9_3_26 : List AQInterval := [⟨2, 192, 2, 3392237, 3930000, 4654539508, 4471254236, 0⟩]
private def mask_g9_3_26 (i : Nat) : Bool := (i == 2)
private def pTbl_g9_3_26 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_62_28, tailRank_62_28)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_3_26 : Nat → Nat × Nat × Nat × Nat
  | 2 => (156310, 16716035, 6234130, 2109940385)
  | _ => (0, 0, 0, 0)
theorem standard_L9_g9_3_26 : checkProfileCanon false 26 9 3 ivs_g9_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3_26) (ySt := yStLit)
    (pSt := pSt_g9_3_26) (mask := mask_g9_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_3_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_62_28.symm)
    (by
      intro i hi
      simp only [mask_g9_3_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_184_62_28.symm)
    (by decide +kernel)

private def ivs_g9_3_27 : List AQInterval := [⟨2, 193, 2, 3523308, 3930000, 0, 0, 0⟩]
private def mask_g9_3_27 (i : Nat) : Bool := (i == 2)
private def pTbl_g9_3_27 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_62_28, tailRank_62_28)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_3_27 : Nat → Nat × Nat × Nat × Nat
  | 2 => (155295, 16529275, 6192515, 2075576545)
  | _ => (0, 0, 0, 0)
theorem standard_L9_g9_3_27 : checkProfileCanon false 27 9 3 ivs_g9_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3_27) (ySt := yStLit)
    (pSt := pSt_g9_3_27) (mask := mask_g9_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_3_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_62_28.symm)
    (by
      intro i hi
      simp only [mask_g9_3_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_183_62_28.symm)
    (by decide +kernel)

private def ivs_g9_3_28 : List AQInterval := [⟨2, 193, 2, 3654379, 3930000, 0, 0, 0⟩]
private def mask_g9_3_28 (i : Nat) : Bool := (i == 2)
private def pTbl_g9_3_28 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_62_28, tailRank_62_28)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_3_28 : Nat → Nat × Nat × Nat × Nat
  | 2 => (154280, 16343530, 6150900, 2041585210)
  | _ => (0, 0, 0, 0)
theorem standard_L9_g9_3_28 : checkProfileCanon false 28 9 3 ivs_g9_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3_28) (ySt := yStLit)
    (pSt := pSt_g9_3_28) (mask := mask_g9_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_3_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_62_28.symm)
    (by
      intro i hi
      simp only [mask_g9_3_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_182_62_28.symm)
    (by decide +kernel)

private def ivs_g9_3_6 : List AQInterval := [⟨8, 243, 4, 770817, 1874421, 8119556752, 7343343641, 0⟩, ⟨8, 243, 4, 1874422, 1897440, 0, 0, 0⟩, ⟨8, 242, 3, 1897441, 2877964, 54561522613, 53969741117, 0⟩, ⟨8, 242, 3, 2877965, 2913341, 0, 0, 0⟩, ⟨8, 184, 0, 2913342, 3930000, 0, 0, 0⟩]
private def mask_g9_3_6 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_3_6 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_40, tailRank_79_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_3_6 : Nat → Nat × Nat × Nat × Nat
  | 8 => (392780, 62129760, 20172820, 11758656500)
  | _ => (0, 0, 0, 0)
theorem standard_L9_g9_3_6 : checkProfileCanon false 6 9 3 ivs_g9_3_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3_6) (ySt := yStLit)
    (pSt := pSt_g9_3_6) (mask := mask_g9_3_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_3_6, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_40.symm)
    (by
      intro i hi
      simp only [mask_g9_3_6, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_278_79_40.symm)
    (by decide +kernel)

private def ivs_g9_3_7 : List AQInterval := [⟨8, 247, 4, 901888, 1950079, 2005233516, 1230234098, 0⟩, ⟨8, 247, 4, 1950080, 1959590, 638281033, 0, 0⟩, ⟨8, 248, 4, 1959591, 1968182, 638281033, 0, 0⟩, ⟨8, 244, 3, 1968183, 1977200, 88084974801, 87660485727, 0⟩, ⟨8, 243, 3, 1977201, 2952266, 41722093539, 41132860669, 0⟩, ⟨8, 243, 3, 2952267, 2985249, 0, 0, 0⟩, ⟨8, 187, 0, 2985250, 3930000, 0, 0, 0⟩]
private def mask_g9_3_7 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_3_7 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_40, tailRank_79_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_3_7 : Nat → Nat × Nat × Nat × Nat
  | 8 => (391140, 61673840, 20086720, 11631910740)
  | _ => (0, 0, 0, 0)
theorem standard_L9_g9_3_7 : checkProfileCanon false 7 9 3 ivs_g9_3_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3_7) (ySt := yStLit)
    (pSt := pSt_g9_3_7) (mask := mask_g9_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_3_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_40.symm)
    (by
      intro i hi
      simp only [mask_g9_3_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_277_79_40.symm)
    (by decide +kernel)

private def ivs_g9_3_8 : List AQInterval := [⟨8, 247, 4, 1032959, 1913503, 0, 0, 0⟩, ⟨8, 242, 3, 1913504, 1930151, 85588986656, 85169699473, 0⟩, ⟨8, 242, 3, 1930152, 2839014, 53984538166, 53392871201, 0⟩, ⟨8, 242, 3, 2839015, 2873693, 4031077056, 3663867936, 0⟩, ⟨8, 197, 0, 2873694, 3930000, 464120000000, 464027872180, 0⟩]
private def mask_g9_3_8 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_3_8 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_40, tailRank_79_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_3_8 : Nat → Nat × Nat × Nat × Nat
  | 8 => (389500, 61219560, 20000620, 11506075180)
  | _ => (0, 0, 0, 0)
theorem standard_L9_g9_3_8 : checkProfileCanon false 8 9 3 ivs_g9_3_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3_8) (ySt := yStLit)
    (pSt := pSt_g9_3_8) (mask := mask_g9_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_3_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_40.symm)
    (by
      intro i hi
      simp only [mask_g9_3_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_276_79_40.symm)
    (by decide +kernel)

private def ivs_g9_3_9 : List AQInterval := [⟨8, 246, 4, 1164030, 1850839, 0, 0, 0⟩, ⟨8, 240, 3, 1850840, 1865991, 83208998575, 82794915665, 0⟩, ⟨8, 240, 3, 1865992, 2672142, 63402216658, 62808680283, 0⟩, ⟨8, 240, 3, 2672143, 2704937, 2079089200, 1717088720, 0⟩, ⟨8, 233, 2, 2704938, 3930000, 135615323467, 135201103135, 0⟩]
private def mask_g9_3_9 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_3_9 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_40, tailRank_79_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_3_9 : Nat → Nat × Nat × Nat × Nat
  | 8 => (387860, 60766920, 19914520, 11381146540)
  | _ => (0, 0, 0, 0)
theorem standard_L9_g9_3_9 : checkProfileCanon false 9 9 3 ivs_g9_3_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3_9) (ySt := yStLit)
    (pSt := pSt_g9_3_9) (mask := mask_g9_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_3_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_40.symm)
    (by
      intro i hi
      simp only [mask_g9_3_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_275_79_40.symm)
    (by decide +kernel)

theorem groupLo_9_3_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 28) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 9 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => exact ⟨ivs_g9_3_6, standard_L9_g9_3_6⟩
  | 7 => exact ⟨ivs_g9_3_7, standard_L9_g9_3_7⟩
  | 8 => exact ⟨ivs_g9_3_8, standard_L9_g9_3_8⟩
  | 9 => exact ⟨ivs_g9_3_9, standard_L9_g9_3_9⟩
  | 10 => exact ⟨ivs_g9_3_10, standard_L9_g9_3_10⟩
  | 11 => exact ⟨ivs_g9_3_11, standard_L9_g9_3_11⟩
  | 12 => exact ⟨ivs_g9_3_12, standard_L9_g9_3_12⟩
  | 13 => exact ⟨ivs_g9_3_13, standard_L9_g9_3_13⟩
  | 14 => exact ⟨ivs_g9_3_14, standard_L9_g9_3_14⟩
  | 15 => exact ⟨ivs_g9_3_15, standard_L9_g9_3_15⟩
  | 16 => exact ⟨ivs_g9_3_16, standard_L9_g9_3_16⟩
  | 17 => exact ⟨ivs_g9_3_17, standard_L9_g9_3_17⟩
  | 18 => exact ⟨ivs_g9_3_18, standard_L9_g9_3_18⟩
  | 19 => exact ⟨ivs_g9_3_19, standard_L9_g9_3_19⟩
  | 20 => exact ⟨ivs_g9_3_20, standard_L9_g9_3_20⟩
  | 21 => exact ⟨ivs_g9_3_21, standard_L9_g9_3_21⟩
  | 22 => exact ⟨ivs_g9_3_22, standard_L9_g9_3_22⟩
  | 23 => exact ⟨ivs_g9_3_23, standard_L9_g9_3_23⟩
  | 24 => exact ⟨ivs_g9_3_24, standard_L9_g9_3_24⟩
  | 25 => exact ⟨ivs_g9_3_25, standard_L9_g9_3_25⟩
  | 26 => exact ⟨ivs_g9_3_26, standard_L9_g9_3_26⟩
  | 27 => exact ⟨ivs_g9_3_27, standard_L9_g9_3_27⟩
  | 28 => exact ⟨ivs_g9_3_28, standard_L9_g9_3_28⟩
  | _ + 29 => omega

end Koala7000.Anchor25QCert
