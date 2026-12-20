import ProximityPrize.SubmissionLower.Anchor25QCertBanks
import ProximityPrize.SubmissionLower.AnchorRankGroup10
import ProximityPrize.SubmissionLower.AnchorRankGroup14
import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup18
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup30
import ProximityPrize.SubmissionLower.AnchorRankGroup7
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank1
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank4
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank5
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank8

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

private def ivs_g5_2_10 : List AQInterval := [⟨8, 257, 6, 1303211, 2018254, 40400556580, 39230635000, 0⟩, ⟨8, 258, 6, 2018255, 2039171, 0, 0, 0⟩, ⟨8, 247, 4, 2039172, 3165022, 101169135417, 100374451964, 0⟩, ⟨8, 247, 4, 3165023, 3170032, 0, 0, 0⟩, ⟨8, 174, 0, 3170033, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g5_2_10 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_2_10 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_41, tailRank_83_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_2_10 : Nat → Nat × Nat × Nat × Nat
  | 8 => (421701, 66251605, 22720383, 12387746203)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g5_2_10 : checkProfileCanon true 10 5 2 ivs_g5_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2_10) (ySt := yStLit)
    (pSt := pSt_g5_2_10) (mask := mask_g5_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_2_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_41.symm)
    (by
      intro i hi
      simp only [mask_g5_2_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_274_83_41.symm)
    (by decide +kernel)

private def ivs_g6_2_10 : List AQInterval := [⟨8, 255, 6, 1299463, 1302286, 0, 0, 0⟩, ⟨8, 256, 6, 1302287, 1305024, 0, 0, 0⟩, ⟨8, 247, 5, 1305025, 2097553, 59453875022, 58473821704, 0⟩, ⟨8, 249, 5, 2097554, 2153712, 0, 0, 0⟩, ⟨8, 256, 4, 2153713, 3497425, 46313538754, 45529744138, 0⟩, ⟨8, 256, 4, 3497426, 3505823, 0, 0, 0⟩, ⟨8, 174, 0, 3505824, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_2_10 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_2_10 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_41, tailRank_82_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_2_10 : Nat → Nat × Nat × Nat × Nat
  | 8 => (412776, 64753059, 21979608, 12101895099)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g6_2_10 : checkProfileCanon true 10 6 2 ivs_g6_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2_10) (ySt := yStLit)
    (pSt := pSt_g6_2_10) (mask := mask_g6_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_2_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_41.symm)
    (by
      intro i hi
      simp only [mask_g6_2_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_274_82_41.symm)
    (by decide +kernel)

private def ivs_g5_2_11 : List AQInterval := [⟨8, 263, 6, 1434282, 2199987, 13928842990, 12764176046, 0⟩, ⟨8, 264, 6, 2199988, 2217326, 0, 0, 0⟩, ⟨8, 253, 4, 2217327, 3439003, 84235080136, 83443758093, 0⟩, ⟨8, 253, 4, 3439004, 3444299, 0, 0, 0⟩, ⟨8, 174, 0, 3444300, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g5_2_11 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_2_11 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_41, tailRank_83_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_2_11 : Nat → Nat × Nat × Nat × Nat
  | 8 => (419895, 65756761, 22620752, 12252158947)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g5_2_11 : checkProfileCanon true 11 5 2 ivs_g5_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2_11) (ySt := yStLit)
    (pSt := pSt_g5_2_11) (mask := mask_g5_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_2_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_41.symm)
    (by
      intro i hi
      simp only [mask_g5_2_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_273_83_41.symm)
    (by decide +kernel)

private def ivs_g6_2_11 : List AQInterval := [⟨8, 256, 5, 1430534, 2368064, 43904781815, 42927814992, 0⟩, ⟨8, 256, 5, 2368065, 2394422, 0, 0, 0⟩, ⟨8, 241, 3, 2394423, 4019940, 122926809408, 122321457402, 0⟩, ⟨8, 241, 3, 4019941, 4028234, 0, 0, 0⟩, ⟨8, 174, 0, 4028235, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_2_11 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_2_11 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_41, tailRank_82_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_2_11 : Nat → Nat × Nat × Nat × Nat
  | 8 => (411012, 64269723, 21883463, 11969461035)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g6_2_11 : checkProfileCanon true 11 6 2 ivs_g6_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2_11) (ySt := yStLit)
    (pSt := pSt_g6_2_11) (mask := mask_g6_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_2_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_41.symm)
    (by
      intro i hi
      simp only [mask_g6_2_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_273_82_41.symm)
    (by decide +kernel)

private def ivs_g5_2_12 : List AQInterval := [⟨8, 268, 6, 1565353, 1954403, 0, 0, 0⟩, ⟨8, 267, 6, 1954404, 2224736, 0, 0, 0⟩, ⟨8, 268, 5, 2224737, 2244517, 0, 0, 0⟩, ⟨8, 253, 4, 2244518, 3387542, 90008763767, 89216295648, 0⟩, ⟨8, 253, 4, 3387543, 3393499, 0, 0, 0⟩, ⟨8, 174, 0, 3393500, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g5_2_12 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_2_12 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_41, tailRank_83_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_2_12 : Nat → Nat × Nat × Nat × Nat
  | 8 => (418089, 65263723, 22521121, 12117559573)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g5_2_12 : checkProfileCanon true 12 5 2 ivs_g5_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2_12) (ySt := yStLit)
    (pSt := pSt_g5_2_12) (mask := mask_g5_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_2_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_41.symm)
    (by
      intro i hi
      simp only [mask_g5_2_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_272_83_41.symm)
    (by decide +kernel)

private def ivs_g6_2_12 : List AQInterval := [⟨8, 261, 5, 1561605, 2551325, 21495784424, 20523265786, 0⟩, ⟨8, 261, 5, 2551326, 2566353, 0, 0, 0⟩, ⟨8, 220, 2, 2566354, 4486000, 223278449076, 222846827614, 0⟩, ⟨8, 220, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_2_12 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_2_12 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_41, tailRank_82_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_2_12 : Nat → Nat × Nat × Nat × Nat
  | 8 => (409248, 63788151, 21787318, 11837991879)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g6_2_12 : checkProfileCanon true 12 6 2 ivs_g6_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2_12) (ySt := yStLit)
    (pSt := pSt_g6_2_12) (mask := mask_g6_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_2_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_41.symm)
    (by
      intro i hi
      simp only [mask_g6_2_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_272_82_41.symm)
    (by decide +kernel)

private def ivs_g5_2_13 : List AQInterval := [⟨13, 283, 6, 1696424, 2431827, 33769982397, 32406274950, 0⟩, ⟨13, 283, 6, 2431828, 2453761, 0, 0, 0⟩, ⟨13, 269, 4, 2453762, 3565523, 219040431990, 218111788376, 0⟩, ⟨13, 269, 4, 3565524, 3572384, 0, 0, 0⟩, ⟨13, 186, 0, 3572385, 4486000, 0, 0, 0⟩, ⟨13, 186, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g5_2_13 (i : Nat) : Bool := (i == 13)
private def pTbl_g5_2_13 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_88_41, tailRank_88_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_2_13 : Nat → Nat × Nat × Nat × Nat
  | 13 => (491904, 81068568, 28033516, 15884117928)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g5_2_13 : checkProfileCanon true 13 5 2 ivs_g5_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2_13) (ySt := yStLit)
    (pSt := pSt_g5_2_13) (mask := mask_g5_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_2_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_88_41.symm)
    (by
      intro i hi
      simp only [mask_g5_2_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_287_88_41.symm)
    (by decide +kernel)

private def ivs_g6_2_13 : List AQInterval := [⟨8, 265, 5, 1692676, 2681238, 2007439347, 1038789146, 0⟩, ⟨8, 265, 5, 2681239, 2688073, 0, 0, 0⟩, ⟨8, 265, 4, 2688074, 2692036, 0, 0, 0⟩, ⟨8, 221, 2, 2692037, 4486000, 222304492221, 221873064090, 0⟩, ⟨8, 221, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_2_13 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_2_13 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_41, tailRank_82_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_2_13 : Nat → Nat × Nat × Nat × Nat
  | 8 => (407484, 63308343, 21691173, 11707484103)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g6_2_13 : checkProfileCanon true 13 6 2 ivs_g6_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2_13) (ySt := yStLit)
    (pSt := pSt_g6_2_13) (mask := mask_g6_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_2_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_41.symm)
    (by
      intro i hi
      simp only [mask_g6_2_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_271_82_41.symm)
    (by decide +kernel)

private def ivs_g5_2_14 : List AQInterval := [⟨13, 289, 6, 1827495, 2543401, 1229088909, 0, 0⟩, ⟨13, 289, 5, 2543402, 2548741, 0, 0, 0⟩, ⟨13, 272, 4, 2548742, 3666543, 217687742394, 216759233035, 0⟩, ⟨13, 272, 4, 3666544, 3678205, 0, 0, 0⟩, ⟨13, 186, 0, 3678206, 4486000, 0, 0, 0⟩, ⟨13, 186, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g5_2_14 (i : Nat) : Bool := (i == 13)
private def pTbl_g5_2_14 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_88_41, tailRank_88_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_2_14 : Nat → Nat × Nat × Nat × Nat
  | 13 => (489888, 80489976, 27915825, 15718062024)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g5_2_14 : checkProfileCanon true 14 5 2 ivs_g5_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2_14) (ySt := yStLit)
    (pSt := pSt_g5_2_14) (mask := mask_g5_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_2_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_88_41.symm)
    (by
      intro i hi
      simp only [mask_g5_2_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_286_88_41.symm)
    (by decide +kernel)

private def ivs_g6_2_14 : List AQInterval := [⟨8, 262, 5, 1823747, 2349065, 0, 0, 0⟩, ⟨8, 261, 4, 2349066, 2396507, 52196676740, 51660981217, 0⟩, ⟨8, 262, 4, 2396508, 3652369, 30092116102, 29311541438, 0⟩, ⟨8, 262, 4, 3652370, 3659853, 0, 0, 0⟩, ⟨8, 174, 0, 3659854, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_2_14 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_2_14 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_41, tailRank_82_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_2_14 : Nat → Nat × Nat × Nat × Nat
  | 8 => (405720, 62830299, 21595028, 11577934179)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g6_2_14 : checkProfileCanon true 14 6 2 ivs_g6_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2_14) (ySt := yStLit)
    (pSt := pSt_g6_2_14) (mask := mask_g6_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_2_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_41.symm)
    (by
      intro i hi
      simp only [mask_g6_2_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_270_82_41.symm)
    (by decide +kernel)

private def ivs_g5_2_15 : List AQInterval := [⟨12, 291, 6, 1958566, 2120829, 0, 0, 0⟩, ⟨13, 274, 5, 2120830, 2751486, 142739028415, 141591231753, 0⟩, ⟨13, 274, 5, 2751487, 2798061, 0, 0, 0⟩, ⟨13, 280, 4, 2798062, 4078179, 133425924211, 132505777837, 0⟩, ⟨13, 280, 4, 4078180, 4085399, 0, 0, 0⟩, ⟨13, 186, 0, 4085400, 4486000, 0, 0, 0⟩, ⟨13, 186, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g5_2_15 (i : Nat) : Bool := (i == 12) || (i == 13)
private def pTbl_g5_2_15 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_95_45, tailRank_95_45)
  | 13 => (baseRank_88_41, tailRank_88_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_2_15 : Nat → Nat × Nat × Nat × Nat
  | 12 => (571251, 95937715, 35117435, 19046456515)
  | 13 => (487872, 79913400, 27798134, 15553161288)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g5_2_15 : checkProfileCanon true 15 5 2 ivs_g5_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2_15) (ySt := yStLit)
    (pSt := pSt_g5_2_15) (mask := mask_g5_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_2_15, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_95_45.symm
      · exact rank_eq_88_41.symm)
    (by
      intro i hi
      simp only [mask_g5_2_15, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_290_95_45.symm
      · exact groupStats_285_88_41.symm)
    (by decide +kernel)

private def ivs_g6_2_15 : List AQInterval := [⟨13, 283, 5, 1954818, 2900903, 34094004086, 32956990442, 0⟩, ⟨13, 283, 5, 2900904, 2918153, 0, 0, 0⟩, ⟨13, 261, 3, 2918154, 4422756, 264896081583, 264189612759, 0⟩, ⟨13, 261, 3, 4422757, 4432017, 0, 0, 0⟩, ⟨13, 186, 0, 4432018, 4486000, 0, 0, 0⟩, ⟨13, 186, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_2_15 (i : Nat) : Bool := (i == 13)
private def pTbl_g6_2_15 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_87_41, tailRank_87_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_2_15 : Nat → Nat × Nat × Nat × Nat
  | 13 => (478695, 78299039, 26990558, 15231989689)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g6_2_15 : checkProfileCanon true 15 6 2 ivs_g6_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2_15) (ySt := yStLit)
    (pSt := pSt_g6_2_15) (mask := mask_g6_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_2_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_87_41.symm)
    (by
      intro i hi
      simp only [mask_g6_2_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_285_87_41.symm)
    (by decide +kernel)

private def ivs_g5_2_16 : List AQInterval := [⟨8, 268, 5, 2089637, 2843124, 37897855726, 36922081277, 0⟩, ⟨8, 268, 5, 2843125, 2884638, 0, 0, 0⟩, ⟨8, 246, 3, 2884639, 4296192, 123664070587, 123058572234, 0⟩, ⟨8, 246, 3, 4296193, 4303677, 0, 0, 0⟩, ⟨8, 174, 0, 4303678, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g5_2_16 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_2_16 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_41, tailRank_83_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_2_16 : Nat → Nat × Nat × Nat × Nat
  | 8 => (410865, 63309631, 22122597, 11588968657)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g5_2_16 : checkProfileCanon true 16 5 2 ivs_g5_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2_16) (ySt := yStLit)
    (pSt := pSt_g5_2_16) (mask := mask_g5_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_2_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_41.symm)
    (by
      intro i hi
      simp only [mask_g5_2_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_268_83_41.symm)
    (by decide +kernel)

private def ivs_g6_2_16 : List AQInterval := [⟨13, 288, 5, 2085889, 3029246, 0, 0, 0⟩, ⟨13, 288, 4, 3029247, 3034303, 0, 0, 0⟩, ⟨13, 261, 3, 3034304, 4486000, 187234324003, 186535563108, 0⟩, ⟨13, 261, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_2_16 (i : Nat) : Bool := (i == 13)
private def pTbl_g6_2_16 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_87_41, tailRank_87_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_2_16 : Nat → Nat × Nat × Nat × Nat
  | 13 => (476721, 77736449, 26876563, 15071651539)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g6_2_16 : checkProfileCanon true 16 6 2 ivs_g6_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2_16) (ySt := yStLit)
    (pSt := pSt_g6_2_16) (mask := mask_g6_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_2_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_87_41.symm)
    (by
      intro i hi
      simp only [mask_g6_2_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_284_87_41.symm)
    (by decide +kernel)

private def ivs_g5_2_17 : List AQInterval := [⟨8, 274, 5, 2220708, 3065320, 13873613364, 12902607728, 0⟩, ⟨8, 274, 5, 3065321, 3089866, 0, 0, 0⟩, ⟨8, 247, 3, 3089867, 4486000, 61477667679, 60884513328, 0⟩, ⟨8, 247, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g5_2_17 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_2_17 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_41, tailRank_83_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_2_17 : Nat → Nat × Nat × Nat × Nat
  | 8 => (409059, 62825623, 22022966, 11459254513)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g5_2_17 : checkProfileCanon true 17 5 2 ivs_g5_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2_17) (ySt := yStLit)
    (pSt := pSt_g5_2_17) (mask := mask_g5_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_2_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_41.symm)
    (by
      intro i hi
      simp only [mask_g5_2_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_267_83_41.symm)
    (by decide +kernel)

private def ivs_g6_2_17 : List AQInterval := [⟨13, 284, 5, 2216960, 2642788, 0, 0, 0⟩, ⟨13, 278, 4, 2642789, 2684474, 169406438856, 168769850944, 0⟩, ⟨13, 279, 4, 2684475, 3831813, 88587353486, 87671657340, 0⟩, ⟨13, 279, 4, 3831814, 3843797, 0, 0, 0⟩, ⟨13, 192, 0, 3843798, 4486000, 1006740000000, 1006640081055, 0⟩, ⟨13, 192, 0, 4486001, 4550000, 1006740000000, 1006640081055, 0⟩]
private def mask_g6_2_17 (i : Nat) : Bool := (i == 13)
private def pTbl_g6_2_17 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_87_41, tailRank_87_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_2_17 : Nat → Nat × Nat × Nat × Nat
  | 13 => (474747, 77175833, 26762568, 14912436595)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g6_2_17 : checkProfileCanon true 17 6 2 ivs_g6_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2_17) (ySt := yStLit)
    (pSt := pSt_g6_2_17) (mask := mask_g6_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_2_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_87_41.symm)
    (by
      intro i hi
      simp only [mask_g6_2_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_283_87_41.symm)
    (by decide +kernel)

private def ivs_g5_2_18 : List AQInterval := [⟨8, 280, 5, 2351779, 3196648, 3225633247, 2256741235, 0⟩, ⟨8, 280, 5, 3196649, 3212246, 3150928, 0, 0⟩, ⟨8, 280, 4, 3212247, 3217717, 3150928, 0, 0⟩, ⟨8, 247, 3, 3217718, 4486000, 33791968834, 33204310094, 0⟩, ⟨8, 247, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g5_2_18 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_2_18 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_41, tailRank_83_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_2_18 : Nat → Nat × Nat × Nat × Nat
  | 8 => (407253, 62343421, 21923335, 11330506579)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g5_2_18 : checkProfileCanon true 18 5 2 ivs_g5_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2_18) (ySt := yStLit)
    (pSt := pSt_g5_2_18) (mask := mask_g5_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_2_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_41.symm)
    (by
      intro i hi
      simp only [mask_g5_2_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_266_83_41.symm)
    (by decide +kernel)

private def ivs_g6_2_18 : List AQInterval := [⟨12, 300, 5, 2348031, 3293363, 18847059800, 17528038180, 0⟩, ⟨12, 300, 5, 3293364, 3325522, 0, 0, 0⟩, ⟨12, 264, 3, 3325523, 4486000, 102234154957, 101433717587, 0⟩, ⟨12, 264, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_2_18 (i : Nat) : Bool := (i == 12)
private def pTbl_g6_2_18 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_94_45, tailRank_94_45)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_2_18 : Nat → Nat × Nat × Nat × Nat
  | 12 => (554300, 92125925, 33731685, 18100562425)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g6_2_18 : checkProfileCanon true 18 6 2 ivs_g6_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2_18) (ySt := yStLit)
    (pSt := pSt_g6_2_18) (mask := mask_g6_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_2_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_94_45.symm)
    (by
      intro i hi
      simp only [mask_g6_2_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_287_94_45.symm)
    (by decide +kernel)

private def ivs_g5_2_19 : List AQInterval := [⟨14, 288, 5, 2482850, 2710031, 25829428480, 24805971214, 0⟩, ⟨8, 264, 4, 2710032, 3677426, 60965361297, 60178658293, 0⟩, ⟨8, 264, 4, 3677427, 3690344, 0, 0, 0⟩, ⟨8, 205, 1, 3690345, 4486000, 317783714616, 317607337044, 0⟩, ⟨8, 205, 1, 4486001, 4550000, 317783714616, 317607337044, 0⟩]
private def mask_g5_2_19 (i : Nat) : Bool := (i == 8) || (i == 14)
private def pTbl_g5_2_19 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_41, tailRank_83_41)
  | 14 => (baseRank_83_38, tailRank_83_38)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_2_19 : Nat → Nat × Nat × Nat × Nat
  | 8 => (405447, 61863025, 21823704, 11202721243)
  | 14 => (429663, 68796611, 23084919, 13134215159)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g5_2_19 : checkProfileCanon true 19 5 2 ivs_g5_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2_19) (ySt := yStLit)
    (pSt := pSt_g5_2_19) (mask := mask_g5_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_2_19, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_83_41.symm
      · exact rank_eq_83_38.symm)
    (by
      intro i hi
      simp only [mask_g5_2_19, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_265_83_41.symm
      · exact groupStats_280_83_38.symm)
    (by decide +kernel)

private def ivs_g6_2_19 : List AQInterval := [⟨8, 265, 4, 2479102, 3440845, 47084896206, 46300948475, 0⟩, ⟨8, 265, 4, 3440846, 3528565, 0, 0, 0⟩, ⟨8, 225, 2, 3528566, 4486000, 161291842879, 160839523086, 0⟩, ⟨8, 225, 2, 4486001, 4550000, 161291842879, 160839523086, 0⟩]
private def mask_g6_2_19 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_2_19 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_41, tailRank_82_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_2_19 : Nat → Nat × Nat × Nat × Nat
  | 8 => (396900, 60466539, 21114303, 10944428859)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g6_2_19 : checkProfileCanon true 19 6 2 ivs_g6_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2_19) (ySt := yStLit)
    (pSt := pSt_g6_2_19) (mask := mask_g6_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_2_19, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_41.symm)
    (by
      intro i hi
      simp only [mask_g6_2_19, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_265_82_41.symm)
    (by decide +kernel)

private def ivs_g5_2_20 : List AQInterval := [⟨13, 298, 5, 2613921, 3460444, 6888381147, 5754067662, 0⟩, ⟨13, 298, 5, 3460445, 3473439, 0, 0, 0⟩, ⟨13, 298, 4, 3473440, 3477596, 0, 0, 0⟩, ⟨13, 261, 3, 3477597, 4486000, 109023683537, 108332685048, 0⟩, ⟨13, 261, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g5_2_20 (i : Nat) : Bool := (i == 13)
private def pTbl_g5_2_20 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_88_41, tailRank_88_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_2_20 : Nat → Nat × Nat × Nat × Nat
  | 13 => (477792, 77060760, 27209679, 14745844008)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g5_2_20 : checkProfileCanon true 20 5 2 ivs_g5_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2_20) (ySt := yStLit)
    (pSt := pSt_g5_2_20) (mask := mask_g5_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_2_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_88_41.symm)
    (by
      intro i hi
      simp only [mask_g5_2_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_280_88_41.symm)
    (by decide +kernel)

private def ivs_g6_2_20 : List AQInterval := [⟨8, 270, 4, 2610173, 3714103, 20936969288, 20158211920, 0⟩, ⟨8, 270, 4, 3714104, 3741584, 0, 0, 0⟩, ⟨8, 225, 2, 3741585, 4486000, 153028716697, 152611039807, 0⟩, ⟨8, 225, 2, 4486001, 4550000, 153028716697, 152611039807, 0⟩]
private def mask_g6_2_20 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_2_20 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_41, tailRank_82_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_2_20 : Nat → Nat × Nat × Nat × Nat
  | 8 => (395136, 59999079, 21018158, 10820551959)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g6_2_20 : checkProfileCanon true 20 6 2 ivs_g6_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2_20) (ySt := yStLit)
    (pSt := pSt_g6_2_20) (mask := mask_g6_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_2_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_41.symm)
    (by
      intro i hi
      simp only [mask_g6_2_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_264_82_41.symm)
    (by decide +kernel)

private def ivs_g5_2_21 : List AQInterval := [⟨13, 302, 5, 2744992, 3393767, 0, 0, 0⟩, ⟨13, 301, 5, 3393768, 3433712, 0, 0, 0⟩, ⟨13, 298, 4, 3433713, 3460907, 84146438856, 83518312999, 0⟩, ⟨13, 262, 3, 3460908, 4486000, 159619803104, 158923782951, 0⟩, ⟨13, 262, 3, 4486001, 4550000, 1367060886, 994096854, 0⟩]
private def mask_g5_2_21 (i : Nat) : Bool := (i == 13)
private def pTbl_g5_2_21 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_88_41, tailRank_88_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_2_21 : Nat → Nat × Nat × Nat × Nat
  | 13 => (475776, 76496280, 27091988, 14587789608)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g5_2_21 : checkProfileCanon true 21 5 2 ivs_g5_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2_21) (ySt := yStLit)
    (pSt := pSt_g5_2_21) (mask := mask_g5_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_2_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_88_41.symm)
    (by
      intro i hi
      simp only [mask_g5_2_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_279_88_41.symm)
    (by decide +kernel)

private def ivs_g6_2_21 : List AQInterval := [⟨8, 274, 4, 2741244, 3880841, 4653678873, 3878153739, 0⟩, ⟨8, 274, 4, 3880842, 3903000, 141719966, 0, 0⟩, ⟨8, 274, 3, 3903001, 3906781, 66458992608, 66045865674, 0⟩, ⟨8, 225, 2, 3906782, 4486000, 133146924311, 132733193957, 0⟩, ⟨8, 225, 2, 4486001, 4550000, 86543471736, 86316571944, 0⟩]
private def mask_g6_2_21 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_2_21 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_41, tailRank_82_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_2_21 : Nat → Nat × Nat × Nat × Nat
  | 8 => (393372, 59533383, 20922013, 10697608215)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g6_2_21 : checkProfileCanon true 21 6 2 ivs_g6_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2_21) (ySt := yStLit)
    (pSt := pSt_g6_2_21) (mask := mask_g6_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_2_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_41.symm)
    (by
      intro i hi
      simp only [mask_g6_2_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_263_82_41.symm)
    (by decide +kernel)

private def ivs_g5_2_22 : List AQInterval := [⟨2, 203, 3, 2876063, 3712248, 39004525063, 38726418899, 0⟩, ⟨2, 203, 3, 3712249, 3728197, 0, 0, 0⟩, ⟨2, 182, 2, 3728198, 4486000, 16482815574, 16298356344, 0⟩, ⟨2, 182, 2, 4486001, 4550000, 16482815574, 16298356344, 0⟩]
private def mask_g5_2_22 (i : Nat) : Bool := (i == 2)
private def pTbl_g5_2_22 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_66_29, tailRank_66_29)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_2_22 : Nat → Nat × Nat × Nat × Nat
  | 2 => (177840, 19540075, 7523690, 2524884635)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g5_2_22 : checkProfileCanon true 22 5 2 ivs_g5_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2_22) (ySt := yStLit)
    (pSt := pSt_g5_2_22) (mask := mask_g5_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_2_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_66_29.symm)
    (by
      intro i hi
      simp only [mask_g5_2_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_188_66_29.symm)
    (by decide +kernel)

private def ivs_g6_2_22 : List AQInterval := [⟨8, 279, 4, 2872315, 3977553, 2391222576, 1616146539, 0⟩, ⟨8, 279, 4, 3977554, 3990027, 0, 0, 0⟩, ⟨8, 280, 4, 3990028, 3995230, 0, 0, 0⟩, ⟨8, 227, 2, 3995231, 4486000, 138199439352, 137949429396, 0⟩, ⟨8, 227, 2, 4486001, 4550000, 138199439352, 137949429396, 0⟩]
private def mask_g6_2_22 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_2_22 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_41, tailRank_82_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_2_22 : Nat → Nat × Nat × Nat × Nat
  | 8 => (391608, 59069451, 20825868, 10575594099)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g6_2_22 : checkProfileCanon true 22 6 2 ivs_g6_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2_22) (ySt := yStLit)
    (pSt := pSt_g6_2_22) (mask := mask_g6_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_2_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_41.symm)
    (by
      intro i hi
      simp only [mask_g6_2_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_262_82_41.symm)
    (by decide +kernel)

private def ivs_g5_2_23 : List AQInterval := [⟨8, 274, 4, 3007134, 3933616, 46253309382, 45469526721, 0⟩, ⟨8, 274, 4, 3933617, 4007037, 0, 0, 0⟩, ⟨8, 228, 2, 4007038, 4486000, 165509435304, 165252397257, 0⟩, ⟨8, 228, 2, 4486001, 4550000, 165509435304, 165252397257, 0⟩]
private def mask_g5_2_23 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_2_23 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_41, tailRank_83_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_2_23 : Nat → Nat × Nat × Nat × Nat
  | 8 => (398223, 59959501, 21425180, 10701133639)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g5_2_23 : checkProfileCanon true 23 5 2 ivs_g5_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2_23) (ySt := yStLit)
    (pSt := pSt_g5_2_23) (mask := mask_g5_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_2_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_41.symm)
    (by
      intro i hi
      simp only [mask_g5_2_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_261_83_41.symm)
    (by decide +kernel)

private def ivs_g6_2_23 : List AQInterval := [⟨8, 279, 4, 3003386, 3774896, 0, 0, 0⟩, ⟨8, 278, 4, 3774897, 3811290, 0, 0, 0⟩, ⟨8, 273, 3, 3811291, 3839049, 64172998575, 63762694311, 0⟩, ⟨8, 252, 3, 3839050, 4486000, 0, 0, 0⟩, ⟨8, 268, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_2_23 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_2_23 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_41, tailRank_82_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_2_23 : Nat → Nat × Nat × Nat × Nat
  | 8 => (389844, 58607283, 20729723, 10454506083)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g6_2_23 : checkProfileCanon true 23 6 2 ivs_g6_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2_23) (ySt := yStLit)
    (pSt := pSt_g6_2_23) (mask := mask_g6_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_2_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_41.symm)
    (by
      intro i hi
      simp only [mask_g6_2_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_261_82_41.symm)
    (by decide +kernel)

private def ivs_g5_2_24 : List AQInterval := [⟨8, 279, 4, 3138205, 4188557, 21656306518, 20877406362, 0⟩, ⟨8, 279, 4, 4188558, 4223193, 0, 0, 0⟩, ⟨8, 228, 2, 4223194, 4486000, 149193443400, 148942858191, 0⟩, ⟨8, 228, 2, 4486001, 4550000, 149193443400, 148942858191, 0⟩]
private def mask_g5_2_24 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_2_24 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_41, tailRank_83_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_2_24 : Nat → Nat × Nat × Nat × Nat
  | 8 => (396417, 59488135, 21325549, 10578107113)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g5_2_24 : checkProfileCanon true 24 5 2 ivs_g5_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2_24) (ySt := yStLit)
    (pSt := pSt_g5_2_24) (mask := mask_g5_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_2_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_41.symm)
    (by
      intro i hi
      simp only [mask_g5_2_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_260_83_41.symm)
    (by decide +kernel)

private def ivs_g6_2_24 : List AQInterval := [⟨13, 296, 4, 3134457, 4239065, 35526125628, 34615695809, 0⟩, ⟨13, 296, 4, 4239066, 4288530, 0, 0, 0⟩, ⟨13, 243, 2, 4288531, 4486000, 374795326800, 374490867897, 0⟩, ⟨13, 243, 2, 4486001, 4550000, 374795326800, 374490867897, 0⟩]
private def mask_g6_2_24 (i : Nat) : Bool := (i == 13)
private def pTbl_g6_2_24 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_87_41, tailRank_87_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_2_24 : Nat → Nat × Nat × Nat × Nat
  | 13 => (460929, 73306793, 25964603, 13829050123)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g6_2_24 : checkProfileCanon true 24 6 2 ivs_g6_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2_24) (ySt := yStLit)
    (pSt := pSt_g6_2_24) (mask := mask_g6_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_2_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_87_41.symm)
    (by
      intro i hi
      simp only [mask_g6_2_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_276_87_41.symm)
    (by decide +kernel)

private def ivs_g5_2_25 : List AQInterval := [⟨8, 284, 4, 3269276, 4369673, 10523352548, 9746662283, 0⟩, ⟨8, 284, 4, 4369674, 4394950, 0, 0, 0⟩, ⟨8, 229, 2, 4394951, 4486000, 135617447448, 135371164131, 0⟩, ⟨8, 229, 2, 4486001, 4550000, 135617447448, 135371164131, 0⟩]
private def mask_g5_2_25 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_2_25 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_41, tailRank_83_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_2_25 : Nat → Nat × Nat × Nat × Nat
  | 8 => (394611, 59018575, 21225918, 10456021513)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g5_2_25 : checkProfileCanon true 25 5 2 ivs_g5_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2_25) (ySt := yStLit)
    (pSt := pSt_g5_2_25) (mask := mask_g5_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_2_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_41.symm)
    (by
      intro i hi
      simp only [mask_g5_2_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_259_83_41.symm)
    (by decide +kernel)

private def ivs_g6_2_25 : List AQInterval := [⟨13, 300, 4, 3265528, 4350554, 13599707634, 12691454012, 0⟩, ⟨13, 300, 4, 4350555, 4390562, 0, 0, 0⟩, ⟨13, 245, 2, 4390563, 4486000, 328841971395, 327692750120, 0⟩, ⟨13, 245, 2, 4486001, 4550000, 328841971395, 327692750120, 0⟩]
private def mask_g6_2_25 (i : Nat) : Bool := (i == 13)
private def pTbl_g6_2_25 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_87_41, tailRank_87_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_2_25 : Nat → Nat × Nat × Nat × Nat
  | 13 => (458955, 72761969, 25850608, 13678678699)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g6_2_25 : checkProfileCanon true 25 6 2 ivs_g6_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2_25) (ySt := yStLit)
    (pSt := pSt_g6_2_25) (mask := mask_g6_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_2_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_87_41.symm)
    (by
      intro i hi
      simp only [mask_g6_2_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_275_87_41.symm)
    (by decide +kernel)

private def ivs_g5_2_26 : List AQInterval := [⟨8, 288, 4, 3400347, 4486000, 0, 0, 0⟩, ⟨8, 295, 4, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g5_2_26 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_2_26 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_41, tailRank_83_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_2_26 : Nat → Nat × Nat × Nat × Nat
  | 8 => (392805, 58550821, 21126287, 10334873227)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g5_2_26 : checkProfileCanon true 26 5 2 ivs_g5_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2_26) (ySt := yStLit)
    (pSt := pSt_g5_2_26) (mask := mask_g5_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_2_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_41.symm)
    (by
      intro i hi
      simp only [mask_g5_2_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_258_83_41.symm)
    (by decide +kernel)

private def ivs_g6_2_26 : List AQInterval := [⟨13, 303, 4, 3396599, 4349342, 0, 0, 0⟩, ⟨13, 295, 3, 4349343, 4370010, 139430819214, 138948208546, 0⟩, ⟨13, 247, 2, 4370011, 4486000, 362579317824, 362272507887, 0⟩, ⟨13, 247, 2, 4486001, 4550000, 362579317824, 362272507887, 0⟩]
private def mask_g6_2_26 (i : Nat) : Bool := (i == 13)
private def pTbl_g6_2_26 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_87_41, tailRank_87_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_2_26 : Nat → Nat × Nat × Nat × Nat
  | 13 => (456981, 72219119, 25736613, 13529394949)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g6_2_26 : checkProfileCanon true 26 6 2 ivs_g6_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2_26) (ySt := yStLit)
    (pSt := pSt_g6_2_26) (mask := mask_g6_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_2_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_87_41.symm)
    (by
      intro i hi
      simp only [mask_g6_2_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_274_87_41.symm)
    (by decide +kernel)

private def ivs_g5_2_27 : List AQInterval := [⟨8, 291, 4, 3531418, 4486000, 0, 0, 0⟩, ⟨8, 295, 4, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g5_2_27 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_2_27 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_41, tailRank_83_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_2_27 : Nat → Nat × Nat × Nat × Nat
  | 8 => (390999, 58084873, 21026656, 10214658643)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g5_2_27 : checkProfileCanon true 27 5 2 ivs_g5_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2_27) (ySt := yStLit)
    (pSt := pSt_g5_2_27) (mask := mask_g5_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_2_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_41.symm)
    (by
      intro i hi
      simp only [mask_g5_2_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_257_83_41.symm)
    (by decide +kernel)

private def ivs_g6_2_27 : List AQInterval := [⟨0, 170, 2, 3527670, 4408923, 13472195003, 13364169669, 0⟩, ⟨0, 170, 2, 4408924, 4486000, 0, 0, 0⟩, ⟨0, 170, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_2_27 (i : Nat) : Bool := (i == 0)
private def pTbl_g6_2_27 : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_52_23, tailRank_52_23)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_2_27 : Nat → Nat × Nat × Nat × Nat
  | 0 => (92160, 8204100, 3073160, 861790860)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g6_2_27 : checkProfileCanon true 27 6 2 ivs_g6_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2_27) (ySt := yStLit)
    (pSt := pSt_g6_2_27) (mask := mask_g6_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_2_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_52_23.symm)
    (by
      intro i hi
      simp only [mask_g6_2_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_153_52_23.symm)
    (by decide +kernel)

private def ivs_g5_2_28 : List AQInterval := [⟨0, 168, 2, 3662489, 4054616, 21747825881, 21676542149, 0⟩, ⟨8, 254, 3, 4054617, 4486000, 0, 0, 0⟩, ⟨8, 254, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g5_2_28 (i : Nat) : Bool := (i == 0) || (i == 8)
private def pTbl_g5_2_28 : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_53_23, tailRank_53_23)
  | 8 => (baseRank_83_41, tailRank_83_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_2_28 : Nat → Nat × Nat × Nat × Nat
  | 0 => (94116, 8352268, 3190288, 872710264)
  | 8 => (389193, 57620731, 20927025, 10095374149)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g5_2_28 : checkProfileCanon true 28 5 2 ivs_g5_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2_28) (ySt := yStLit)
    (pSt := pSt_g5_2_28) (mask := mask_g5_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_2_28, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_53_23.symm
      · exact rank_eq_83_41.symm)
    (by
      intro i hi
      simp only [mask_g5_2_28, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_152_53_23.symm
      · exact groupStats_256_83_41.symm)
    (by decide +kernel)

private def ivs_g6_2_28 : List AQInterval := [⟨0, 170, 2, 3658741, 4486000, 0, 0, 0⟩, ⟨0, 176, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_2_28 (i : Nat) : Bool := (i == 0)
private def pTbl_g6_2_28 : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_52_23, tailRank_52_23)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_2_28 : Nat → Nat × Nat × Nat × Nat
  | 0 => (91440, 8093940, 3048460, 844936380)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g6_2_28 : checkProfileCanon true 28 6 2 ivs_g6_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2_28) (ySt := yStLit)
    (pSt := pSt_g6_2_28) (mask := mask_g6_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_2_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_52_23.symm)
    (by
      intro i hi
      simp only [mask_g6_2_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_152_52_23.symm)
    (by decide +kernel)

private def ivs_g5_2_29 : List AQInterval := [⟨0, 168, 2, 3793560, 4486000, 0, 0, 0⟩, ⟨0, 168, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g5_2_29 (i : Nat) : Bool := (i == 0)
private def pTbl_g5_2_29 : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_53_23, tailRank_53_23)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_2_29 : Nat → Nat × Nat × Nat × Nat
  | 0 => (93372, 8239180, 3164316, 855520888)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g5_2_29 : checkProfileCanon true 29 5 2 ivs_g5_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2_29) (ySt := yStLit)
    (pSt := pSt_g5_2_29) (mask := mask_g5_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_2_29, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_53_23.symm)
    (by
      intro i hi
      simp only [mask_g5_2_29, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_151_53_23.symm)
    (by decide +kernel)

private def ivs_g6_2_29 : List AQInterval := [⟨0, 171, 2, 3789812, 4486000, 0, 0, 0⟩, ⟨0, 176, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_2_29 (i : Nat) : Bool := (i == 0)
private def pTbl_g6_2_29 : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_52_23, tailRank_52_23)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_2_29 : Nat → Nat × Nat × Nat × Nat
  | 0 => (90720, 7984500, 3023760, 828301500)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g6_2_29 : checkProfileCanon true 29 6 2 ivs_g6_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2_29) (ySt := yStLit)
    (pSt := pSt_g6_2_29) (mask := mask_g6_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_2_29, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_52_23.symm)
    (by
      intro i hi
      simp only [mask_g6_2_29, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_151_52_23.symm)
    (by decide +kernel)

private def ivs_g5_2_3 : List AQInterval := [⟨8, 239, 8, 385714, 1099300, 5929921710, 4379541862, 0⟩, ⟨8, 239, 8, 1099301, 1109159, 0, 0, 0⟩, ⟨8, 213, 3, 1109160, 2427968, 280095697180, 279459147150, 0⟩, ⟨8, 213, 3, 2427969, 2438849, 0, 0, 0⟩, ⟨8, 174, 0, 2438850, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g5_2_3 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_2_3 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_41, tailRank_83_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_2_3 : Nat → Nat × Nat × Nat × Nat
  | 8 => (434343, 69766081, 23417800, 13364821099)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g5_2_3 : checkProfileCanon true 3 5 2 ivs_g5_2_3 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2_3) (ySt := yStLit)
    (pSt := pSt_g5_2_3) (mask := mask_g5_2_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_2_3, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_41.symm)
    (by
      intro i hi
      simp only [mask_g5_2_3, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_281_83_41.symm)
    (by decide +kernel)

private def ivs_g5_2_30 : List AQInterval := [⟨0, 168, 2, 3924631, 4486000, 0, 0, 0⟩, ⟨0, 175, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g5_2_30 (i : Nat) : Bool := (i == 0)
private def pTbl_g5_2_30 : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_53_23, tailRank_53_23)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_2_30 : Nat → Nat × Nat × Nat × Nat
  | 0 => (92628, 8126836, 3138344, 838556944)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g5_2_30 : checkProfileCanon true 30 5 2 ivs_g5_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2_30) (ySt := yStLit)
    (pSt := pSt_g5_2_30) (mask := mask_g5_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_2_30, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_53_23.symm)
    (by
      intro i hi
      simp only [mask_g5_2_30, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_150_53_23.symm)
    (by decide +kernel)

private def ivs_g6_2_30 : List AQInterval := [⟨8, 263, 3, 3920883, 4486000, 43863058850, 43480715296, 0⟩, ⟨8, 263, 3, 4486001, 4550000, 43863058850, 43480715296, 0⟩]
private def mask_g6_2_30 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_2_30 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_41, tailRank_82_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_2_30 : Nat → Nat × Nat × Nat × Nat
  | 8 => (377496, 55421499, 20056708, 9632524419)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g6_2_30 : checkProfileCanon true 30 6 2 ivs_g6_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2_30) (ySt := yStLit)
    (pSt := pSt_g6_2_30) (mask := mask_g6_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_2_30, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_41.symm)
    (by
      intro i hi
      simp only [mask_g6_2_30, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_254_82_41.symm)
    (by decide +kernel)

private def ivs_g5_2_31 : List AQInterval := [⟨2, 188, 2, 4055702, 4486000, 69859716625, 69740283145, 0⟩, ⟨2, 188, 2, 4486001, 4550000, 10127732352, 10020470892, 0⟩]
private def mask_g5_2_31 (i : Nat) : Bool := (i == 2)
private def pTbl_g5_2_31 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_66_29, tailRank_66_29)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_2_31 : Nat → Nat × Nat × Nat × Nat
  | 2 => (167580, 17652235, 7076795, 2177453675)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g5_2_31 : checkProfileCanon true 31 5 2 ivs_g5_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2_31) (ySt := yStLit)
    (pSt := pSt_g5_2_31) (mask := mask_g5_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_2_31, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_66_29.symm)
    (by
      intro i hi
      simp only [mask_g5_2_31, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_179_66_29.symm)
    (by decide +kernel)

private def ivs_g6_2_31 : List AQInterval := [⟨8, 263, 3, 4051954, 4486000, 17160383004, 16378667645, 0⟩, ⟨8, 263, 3, 4486001, 4550000, 17160383004, 16378667645, 0⟩]
private def mask_g6_2_31 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_2_31 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_41, tailRank_82_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_2_31 : Nat → Nat × Nat × Nat × Nat
  | 8 => (375732, 54973443, 19960563, 9518718195)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g6_2_31 : checkProfileCanon true 31 6 2 ivs_g6_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2_31) (ySt := yStLit)
    (pSt := pSt_g6_2_31) (mask := mask_g6_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_2_31, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_41.symm)
    (by
      intro i hi
      simp only [mask_g6_2_31, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_253_82_41.symm)
    (by decide +kernel)

private def ivs_g5_2_32 : List AQInterval := [⟨8, 262, 3, 4186773, 4486000, 37583101344, 37218874488, 0⟩, ⟨8, 262, 3, 4486001, 4550000, 37583101344, 37218874488, 0⟩]
private def mask_g5_2_32 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_2_32 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_41, tailRank_83_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_2_32 : Nat → Nat × Nat × Nat × Nat
  | 8 => (381969, 55782223, 20528501, 9627464833)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g5_2_32 : checkProfileCanon true 32 5 2 ivs_g5_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2_32) (ySt := yStLit)
    (pSt := pSt_g5_2_32) (mask := mask_g5_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_2_32, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_41.symm)
    (by
      intro i hi
      simp only [mask_g5_2_32, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_252_83_41.symm)
    (by decide +kernel)

private def ivs_g6_2_32 : List AQInterval := [⟨8, 264, 3, 4183025, 4486000, 1889412658, 1504330998, 0⟩, ⟨8, 264, 3, 4486001, 4550000, 1889412658, 1504330998, 0⟩]
private def mask_g6_2_32 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_2_32 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_41, tailRank_82_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_2_32 : Nat → Nat × Nat × Nat × Nat
  | 8 => (373968, 54527151, 19864418, 9405806319)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g6_2_32 : checkProfileCanon true 32 6 2 ivs_g6_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2_32) (ySt := yStLit)
    (pSt := pSt_g6_2_32) (mask := mask_g6_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_2_32, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_41.symm)
    (by
      intro i hi
      simp only [mask_g6_2_32, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_252_82_41.symm)
    (by decide +kernel)

private def ivs_g5_2_4 : List AQInterval := [⟨8, 237, 8, 516785, 799586, 0, 0, 0⟩, ⟨8, 237, 7, 799587, 815119, 0, 0, 0⟩, ⟨8, 242, 7, 815120, 1482603, 15764032557, 14405350982, 0⟩, ⟨8, 242, 7, 1482604, 1490553, 0, 0, 0⟩, ⟨8, 183, 0, 1490554, 4486000, 482202000000, 482106282903, 0⟩, ⟨8, 183, 0, 4486001, 4550000, 482202000000, 482106282903, 0⟩]
private def mask_g5_2_4 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_2_4 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_41, tailRank_83_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_2_4 : Nat → Nat × Nat × Nat × Nat
  | 8 => (432537, 69258595, 23318169, 13222217533)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g5_2_4 : checkProfileCanon true 4 5 2 ivs_g5_2_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2_4) (ySt := yStLit)
    (pSt := pSt_g5_2_4) (mask := mask_g5_2_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_2_4, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_41.symm)
    (by
      intro i hi
      simp only [mask_g5_2_4, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_280_83_41.symm)
    (by decide +kernel)

private def ivs_g6_2_4 : List AQInterval := [⟨8, 236, 6, 513037, 1386210, 62574536190, 61400213076, 0⟩, ⟨8, 236, 6, 1386211, 1405657, 0, 0, 0⟩, ⟨8, 210, 2, 1405658, 3715115, 312484506905, 312035178040, 0⟩, ⟨8, 210, 2, 3715116, 3731131, 0, 0, 0⟩, ⟨8, 174, 0, 3731132, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_2_4 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_2_4 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_41, tailRank_82_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_2_4 : Nat → Nat × Nat × Nat × Nat
  | 8 => (423360, 67690119, 22556478, 12916960119)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g6_2_4 : checkProfileCanon true 4 6 2 ivs_g6_2_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2_4) (ySt := yStLit)
    (pSt := pSt_g6_2_4) (mask := mask_g6_2_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_2_4, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_41.symm)
    (by
      intro i hi
      simp only [mask_g6_2_4, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_280_82_41.symm)
    (by decide +kernel)

private def ivs_g5_2_5 : List AQInterval := [⟨8, 241, 7, 647856, 1282467, 59585657324, 58218277157, 0⟩, ⟨8, 241, 7, 1282468, 1313271, 0, 0, 0⟩, ⟨8, 240, 5, 1313272, 2212950, 98368879547, 97381101600, 0⟩, ⟨8, 240, 5, 2212951, 2220054, 0, 0, 0⟩, ⟨8, 174, 0, 2220055, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g5_2_5 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_2_5 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_41, tailRank_83_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_2_5 : Nat → Nat × Nat × Nat × Nat
  | 8 => (430731, 68752915, 23218538, 13080627133)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g5_2_5 : checkProfileCanon true 5 5 2 ivs_g5_2_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2_5) (ySt := yStLit)
    (pSt := pSt_g5_2_5) (mask := mask_g5_2_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_2_5, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_41.symm)
    (by
      intro i hi
      simp only [mask_g5_2_5, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_279_83_41.symm)
    (by decide +kernel)

private def ivs_g6_2_5 : List AQInterval := [⟨8, 242, 6, 644108, 1579670, 34736301319, 33567504094, 0⟩, ⟨8, 242, 6, 1579671, 1587743, 0, 0, 0⟩, ⟨8, 214, 2, 1587744, 4134129, 297244573286, 296798269549, 0⟩, ⟨8, 214, 2, 4134130, 4150958, 0, 0, 0⟩, ⟨8, 174, 0, 4150959, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_2_5 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_2_5 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_41, tailRank_82_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_2_5 : Nat → Nat × Nat × Nat × Nat
  | 8 => (421596, 67196199, 22460333, 12778662519)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g6_2_5 : checkProfileCanon true 5 6 2 ivs_g6_2_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2_5) (ySt := yStLit)
    (pSt := pSt_g6_2_5) (mask := mask_g6_2_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_2_5, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_41.symm)
    (by
      intro i hi
      simp only [mask_g6_2_5, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_279_82_41.symm)
    (by decide +kernel)

private def ivs_g5_2_6 : List AQInterval := [⟨8, 248, 7, 778927, 1496725, 24293518983, 22933144306, 0⟩, ⟨8, 248, 7, 1496726, 1510861, 0, 0, 0⟩, ⟨8, 233, 4, 1510862, 2563156, 155953037698, 155147479640, 0⟩, ⟨8, 233, 4, 2563157, 2567686, 0, 0, 0⟩, ⟨8, 174, 0, 2567687, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g5_2_6 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_2_6 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_41, tailRank_83_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_2_6 : Nat → Nat × Nat × Nat × Nat
  | 8 => (428925, 68249041, 23118907, 12940046287)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g5_2_6 : checkProfileCanon true 6 5 2 ivs_g5_2_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2_6) (ySt := yStLit)
    (pSt := pSt_g5_2_6) (mask := mask_g5_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_2_6, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_41.symm)
    (by
      intro i hi
      simp only [mask_g5_2_6, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_278_83_41.symm)
    (by decide +kernel)

private def ivs_g6_2_6 : List AQInterval := [⟨8, 247, 6, 775179, 1725963, 10349313603, 9185357195, 0⟩, ⟨8, 247, 6, 1725964, 1733137, 0, 0, 0⟩, ⟨8, 215, 2, 1733138, 4218375, 284229795417, 283786075113, 0⟩, ⟨8, 215, 2, 4218376, 4233162, 0, 0, 0⟩, ⟨8, 174, 0, 4233163, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_2_6 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_2_6 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_41, tailRank_82_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_2_6 : Nat → Nat × Nat × Nat × Nat
  | 8 => (419832, 66704043, 22364188, 12641350995)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g6_2_6 : checkProfileCanon true 6 6 2 ivs_g6_2_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2_6) (ySt := yStLit)
    (pSt := pSt_g6_2_6) (mask := mask_g6_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_2_6, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_41.symm)
    (by
      intro i hi
      simp only [mask_g6_2_6, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_278_82_41.symm)
    (by decide +kernel)

private def ivs_g5_2_7 : List AQInterval := [⟨8, 255, 7, 909998, 1609269, 3949206925, 2592870593, 0⟩, ⟨8, 255, 7, 1609270, 1630620, 0, 0, 0⟩, ⟨8, 255, 6, 1630621, 1632677, 1741177867, 348555632, 0⟩, ⟨8, 236, 4, 1632678, 2654559, 154138590940, 153333393051, 0⟩, ⟨8, 236, 4, 2654560, 2662449, 0, 0, 0⟩, ⟨8, 174, 0, 2662450, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g5_2_7 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_2_7 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_41, tailRank_83_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_2_7 : Nat → Nat × Nat × Nat × Nat
  | 8 => (427119, 67746973, 23019276, 12800471383)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g5_2_7 : checkProfileCanon true 7 5 2 ivs_g5_2_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2_7) (ySt := yStLit)
    (pSt := pSt_g5_2_7) (mask := mask_g5_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_2_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_41.symm)
    (by
      intro i hi
      simp only [mask_g5_2_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_277_83_41.symm)
    (by decide +kernel)

private def ivs_g6_2_7 : List AQInterval := [⟨8, 251, 6, 906250, 1742011, 0, 0, 0⟩, ⟨8, 251, 5, 1742012, 1750274, 0, 0, 0⟩, ⟨8, 226, 3, 1750275, 3045266, 189603669811, 188985082448, 0⟩, ⟨8, 226, 3, 3045267, 3054752, 0, 0, 0⟩, ⟨8, 174, 0, 3054753, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_2_7 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_2_7 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_41, tailRank_82_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_2_7 : Nat → Nat × Nat × Nat × Nat
  | 8 => (418068, 66213651, 22268043, 12505022019)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g6_2_7 : checkProfileCanon true 7 6 2 ivs_g6_2_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2_7) (ySt := yStLit)
    (pSt := pSt_g6_2_7) (mask := mask_g6_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_2_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_41.symm)
    (by
      intro i hi
      simp only [mask_g6_2_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_277_82_41.symm)
    (by decide +kernel)

private def ivs_g5_2_8 : List AQInterval := [⟨8, 253, 7, 1041069, 1199554, 0, 0, 0⟩, ⟨8, 246, 6, 1199555, 1214196, 62428015131, 61627629783, 0⟩, ⟨8, 247, 6, 1214197, 1833646, 52457097307, 51284782504, 0⟩, ⟨8, 247, 6, 1833647, 1857931, 0, 0, 0⟩, ⟨8, 228, 3, 1857932, 3271542, 222743509697, 222118344076, 0⟩, ⟨8, 228, 3, 3271543, 3287595, 0, 0, 0⟩, ⟨8, 174, 0, 3287596, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g5_2_8 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_2_8 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_41, tailRank_83_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_2_8 : Nat → Nat × Nat × Nat × Nat
  | 8 => (425313, 67246711, 22919645, 12661898809)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g5_2_8 : checkProfileCanon true 8 5 2 ivs_g5_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2_8) (ySt := yStLit)
    (pSt := pSt_g5_2_8) (mask := mask_g5_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_2_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_41.symm)
    (by
      intro i hi
      simp only [mask_g5_2_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_276_83_41.symm)
    (by decide +kernel)

private def ivs_g6_2_8 : List AQInterval := [⟨8, 248, 6, 1037321, 1327791, 0, 0, 0⟩, ⟨8, 246, 5, 1327792, 1343301, 58968330974, 58294022107, 0⟩, ⟨8, 246, 5, 1343302, 2230866, 44368335739, 43391276900, 0⟩, ⟨8, 246, 5, 2230867, 2245699, 0, 0, 0⟩, ⟨8, 184, 0, 2245700, 4486000, 462168000000, 462076259652, 0⟩, ⟨8, 184, 0, 4486001, 4550000, 462168000000, 462076259652, 0⟩]
private def mask_g6_2_8 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_2_8 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_41, tailRank_82_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_2_8 : Nat → Nat × Nat × Nat × Nat
  | 8 => (416304, 65725023, 22171898, 12369672063)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g6_2_8 : checkProfileCanon true 8 6 2 ivs_g6_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2_8) (ySt := yStLit)
    (pSt := pSt_g6_2_8) (mask := mask_g6_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_2_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_41.symm)
    (by
      intro i hi
      simp only [mask_g6_2_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_276_82_41.symm)
    (by decide +kernel)

private def ivs_g5_2_9 : List AQInterval := [⟨13, 277, 7, 1172140, 1242791, 57689093092, 56529324685, 0⟩, ⟨13, 276, 7, 1242792, 1844362, 702067541, 0, 0⟩, ⟨13, 277, 7, 1844363, 1855740, 0, 0, 0⟩, ⟨13, 269, 5, 1855741, 2797779, 139838759748, 138691250938, 0⟩, ⟨13, 269, 5, 2797780, 2801631, 0, 0, 0⟩, ⟨13, 186, 0, 2801632, 4486000, 0, 0, 0⟩, ⟨13, 186, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g5_2_9 (i : Nat) : Bool := (i == 13)
private def pTbl_g5_2_9 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_88_41, tailRank_88_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_2_9 : Nat → Nat × Nat × Nat × Nat
  | 13 => (499968, 83403096, 28504280, 16559973864)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g5_2_9 : checkProfileCanon true 9 5 2 ivs_g5_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2_9) (ySt := yStLit)
    (pSt := pSt_g5_2_9) (mask := mask_g5_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_2_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_88_41.symm)
    (by
      intro i hi
      simp only [mask_g5_2_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_291_88_41.symm)
    (by decide +kernel)

private def ivs_g6_2_9 : List AQInterval := [⟨14, 265, 6, 1168392, 1287538, 0, 0, 0⟩, ⟨14, 255, 6, 1287539, 1413697, 0, 0, 0⟩, ⟨14, 255, 5, 1413698, 2018290, 148530252319, 147821681161, 0⟩, ⟨8, 231, 3, 2018291, 3325636, 166974149542, 166360054139, 0⟩, ⟨8, 231, 3, 3325637, 3341918, 0, 0, 0⟩, ⟨8, 174, 0, 3341919, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_2_9 (i : Nat) : Bool := (i == 8) || (i == 14)
private def pTbl_g6_2_9 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_41, tailRank_82_41)
  | 14 => (baseRank_82_38, tailRank_82_38)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_2_9 : Nat → Nat × Nat × Nat × Nat
  | 8 => (414540, 65238159, 22075753, 12235297599)
  | 14 => (438750, 72353970, 23336690, 14281600320)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g6_2_9 : checkProfileCanon true 9 6 2 ivs_g6_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2_9) (ySt := yStLit)
    (pSt := pSt_g6_2_9) (mask := mask_g6_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_2_9, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_82_41.symm
      · exact rank_eq_82_38.symm)
    (by
      intro i hi
      simp only [mask_g6_2_9, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_275_82_41.symm
      · exact groupStats_290_82_38.symm)
    (by decide +kernel)

private def ivs_g5_2_33 : List AQInterval := [⟨8, 262, 3, 4317844, 4550000, 37583101344, 37218874488, 0⟩]
private def mask_g5_2_33 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_2_33 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_41, tailRank_83_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_2_33 : Nat → Nat × Nat × Nat × Nat
  | 8 => (380163, 55327111, 20428870, 9512776609)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g5_2_33 : checkProfileCanon true 33 5 2 ivs_g5_2_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2_33) (ySt := yStLit)
    (pSt := pSt_g5_2_33) (mask := mask_g5_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_2_33, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_41.symm)
    (by
      intro i hi
      simp only [mask_g5_2_33, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_251_83_41.symm)
    (by decide +kernel)

private def ivs_g6_2_33 : List AQInterval := [⟨8, 275, 3, 4314096, 4550000, 7263040680, 6880748736, 0⟩]
private def mask_g6_2_33 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_2_33 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_41, tailRank_82_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_2_33 : Nat → Nat × Nat × Nat × Nat
  | 8 => (372204, 54082623, 19768273, 9293785263)
  | _ => (0, 0, 0, 0)
theorem standard_H5_g6_2_33 : checkProfileCanon true 33 6 2 ivs_g6_2_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2_33) (ySt := yStLit)
    (pSt := pSt_g6_2_33) (mask := mask_g6_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_2_33, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_41.symm)
    (by
      intro i hi
      simp only [mask_g6_2_33, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_251_82_41.symm)
    (by decide +kernel)

theorem groupHi_5_2_ok (d : Nat) (hd1 : 3 ≤ d) (hd2 : d ≤ 33) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 5 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => exact ⟨ivs_g5_2_3, standard_H5_g5_2_3⟩
  | 4 => exact ⟨ivs_g5_2_4, standard_H5_g5_2_4⟩
  | 5 => exact ⟨ivs_g5_2_5, standard_H5_g5_2_5⟩
  | 6 => exact ⟨ivs_g5_2_6, standard_H5_g5_2_6⟩
  | 7 => exact ⟨ivs_g5_2_7, standard_H5_g5_2_7⟩
  | 8 => exact ⟨ivs_g5_2_8, standard_H5_g5_2_8⟩
  | 9 => exact ⟨ivs_g5_2_9, standard_H5_g5_2_9⟩
  | 10 => exact ⟨ivs_g5_2_10, standard_H5_g5_2_10⟩
  | 11 => exact ⟨ivs_g5_2_11, standard_H5_g5_2_11⟩
  | 12 => exact ⟨ivs_g5_2_12, standard_H5_g5_2_12⟩
  | 13 => exact ⟨ivs_g5_2_13, standard_H5_g5_2_13⟩
  | 14 => exact ⟨ivs_g5_2_14, standard_H5_g5_2_14⟩
  | 15 => exact ⟨ivs_g5_2_15, standard_H5_g5_2_15⟩
  | 16 => exact ⟨ivs_g5_2_16, standard_H5_g5_2_16⟩
  | 17 => exact ⟨ivs_g5_2_17, standard_H5_g5_2_17⟩
  | 18 => exact ⟨ivs_g5_2_18, standard_H5_g5_2_18⟩
  | 19 => exact ⟨ivs_g5_2_19, standard_H5_g5_2_19⟩
  | 20 => exact ⟨ivs_g5_2_20, standard_H5_g5_2_20⟩
  | 21 => exact ⟨ivs_g5_2_21, standard_H5_g5_2_21⟩
  | 22 => exact ⟨ivs_g5_2_22, standard_H5_g5_2_22⟩
  | 23 => exact ⟨ivs_g5_2_23, standard_H5_g5_2_23⟩
  | 24 => exact ⟨ivs_g5_2_24, standard_H5_g5_2_24⟩
  | 25 => exact ⟨ivs_g5_2_25, standard_H5_g5_2_25⟩
  | 26 => exact ⟨ivs_g5_2_26, standard_H5_g5_2_26⟩
  | 27 => exact ⟨ivs_g5_2_27, standard_H5_g5_2_27⟩
  | 28 => exact ⟨ivs_g5_2_28, standard_H5_g5_2_28⟩
  | 29 => exact ⟨ivs_g5_2_29, standard_H5_g5_2_29⟩
  | 30 => exact ⟨ivs_g5_2_30, standard_H5_g5_2_30⟩
  | 31 => exact ⟨ivs_g5_2_31, standard_H5_g5_2_31⟩
  | 32 => exact ⟨ivs_g5_2_32, standard_H5_g5_2_32⟩
  | 33 => exact ⟨ivs_g5_2_33, standard_H5_g5_2_33⟩
  | _ + 34 => omega

theorem groupHi_6_2_ok (d : Nat) (hd1 : 4 ≤ d) (hd2 : d ≤ 33) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 6 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => exact ⟨ivs_g6_2_4, standard_H5_g6_2_4⟩
  | 5 => exact ⟨ivs_g6_2_5, standard_H5_g6_2_5⟩
  | 6 => exact ⟨ivs_g6_2_6, standard_H5_g6_2_6⟩
  | 7 => exact ⟨ivs_g6_2_7, standard_H5_g6_2_7⟩
  | 8 => exact ⟨ivs_g6_2_8, standard_H5_g6_2_8⟩
  | 9 => exact ⟨ivs_g6_2_9, standard_H5_g6_2_9⟩
  | 10 => exact ⟨ivs_g6_2_10, standard_H5_g6_2_10⟩
  | 11 => exact ⟨ivs_g6_2_11, standard_H5_g6_2_11⟩
  | 12 => exact ⟨ivs_g6_2_12, standard_H5_g6_2_12⟩
  | 13 => exact ⟨ivs_g6_2_13, standard_H5_g6_2_13⟩
  | 14 => exact ⟨ivs_g6_2_14, standard_H5_g6_2_14⟩
  | 15 => exact ⟨ivs_g6_2_15, standard_H5_g6_2_15⟩
  | 16 => exact ⟨ivs_g6_2_16, standard_H5_g6_2_16⟩
  | 17 => exact ⟨ivs_g6_2_17, standard_H5_g6_2_17⟩
  | 18 => exact ⟨ivs_g6_2_18, standard_H5_g6_2_18⟩
  | 19 => exact ⟨ivs_g6_2_19, standard_H5_g6_2_19⟩
  | 20 => exact ⟨ivs_g6_2_20, standard_H5_g6_2_20⟩
  | 21 => exact ⟨ivs_g6_2_21, standard_H5_g6_2_21⟩
  | 22 => exact ⟨ivs_g6_2_22, standard_H5_g6_2_22⟩
  | 23 => exact ⟨ivs_g6_2_23, standard_H5_g6_2_23⟩
  | 24 => exact ⟨ivs_g6_2_24, standard_H5_g6_2_24⟩
  | 25 => exact ⟨ivs_g6_2_25, standard_H5_g6_2_25⟩
  | 26 => exact ⟨ivs_g6_2_26, standard_H5_g6_2_26⟩
  | 27 => exact ⟨ivs_g6_2_27, standard_H5_g6_2_27⟩
  | 28 => exact ⟨ivs_g6_2_28, standard_H5_g6_2_28⟩
  | 29 => exact ⟨ivs_g6_2_29, standard_H5_g6_2_29⟩
  | 30 => exact ⟨ivs_g6_2_30, standard_H5_g6_2_30⟩
  | 31 => exact ⟨ivs_g6_2_31, standard_H5_g6_2_31⟩
  | 32 => exact ⟨ivs_g6_2_32, standard_H5_g6_2_32⟩
  | 33 => exact ⟨ivs_g6_2_33, standard_H5_g6_2_33⟩
  | _ + 34 => omega

end Koala7000.Anchor25QCert
