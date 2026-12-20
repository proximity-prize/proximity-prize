import ProximityPrize.SubmissionLower.Anchor25QCertBanks
import ProximityPrize.SubmissionLower.AnchorRankGroup12
import ProximityPrize.SubmissionLower.AnchorRankGroup15
import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup23
import ProximityPrize.SubmissionLower.AnchorRankGroup27
import ProximityPrize.SubmissionLower.AnchorRankGroup28
import ProximityPrize.SubmissionLower.AnchorRankGroup4
import ProximityPrize.SubmissionLower.AnchorRankGroup5
import ProximityPrize.SubmissionLower.AnchorRankGroup8
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank1
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank2
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank4
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank5
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank6
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank8

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

private def ivs_g5_1_10 : List AQInterval := [⟨8, 257, 6, 1303211, 2018254, 40400556580, 39230635000, 0⟩, ⟨8, 258, 6, 2018255, 2039171, 0, 0, 0⟩, ⟨8, 247, 4, 2039172, 3165022, 101169135417, 100374451964, 0⟩, ⟨8, 247, 4, 3165023, 3170032, 0, 0, 0⟩, ⟨8, 174, 0, 3170033, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g5_1_10 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_1_10 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_42, tailRank_83_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_10 : Nat → Nat × Nat × Nat × Nat
  | 8 => (421701, 66251605, 22720383, 12387746203)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g5_1_10 : checkProfileCanon true 10 5 1 ivs_g5_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_10) (ySt := yStLit)
    (pSt := pSt_g5_1_10) (mask := mask_g5_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_42.symm)
    (by
      intro i hi
      simp only [mask_g5_1_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_274_83_42.symm)
    (by decide +kernel)

private def ivs_g6_1_10 : List AQInterval := [⟨8, 255, 6, 1299463, 1302286, 0, 0, 0⟩, ⟨8, 256, 6, 1302287, 1305024, 0, 0, 0⟩, ⟨8, 247, 5, 1305025, 2097553, 59453875022, 58473821704, 0⟩, ⟨8, 249, 5, 2097554, 2153712, 0, 0, 0⟩, ⟨8, 256, 4, 2153713, 3497425, 46313538754, 45529744138, 0⟩, ⟨8, 256, 4, 3497426, 3505823, 0, 0, 0⟩, ⟨8, 174, 0, 3505824, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_1_10 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_1_10 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_42, tailRank_82_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_10 : Nat → Nat × Nat × Nat × Nat
  | 8 => (412776, 64753059, 21979608, 12101895099)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g6_1_10 : checkProfileCanon true 10 6 1 ivs_g6_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_10) (ySt := yStLit)
    (pSt := pSt_g6_1_10) (mask := mask_g6_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_42.symm)
    (by
      intro i hi
      simp only [mask_g6_1_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_274_82_42.symm)
    (by decide +kernel)

private def ivs_g5_1_11 : List AQInterval := [⟨8, 263, 6, 1434282, 2199987, 13928842990, 12764176046, 0⟩, ⟨8, 264, 6, 2199988, 2217326, 0, 0, 0⟩, ⟨8, 253, 4, 2217327, 3439003, 84235080136, 83443758093, 0⟩, ⟨8, 253, 4, 3439004, 3444299, 0, 0, 0⟩, ⟨8, 174, 0, 3444300, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g5_1_11 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_1_11 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_42, tailRank_83_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_11 : Nat → Nat × Nat × Nat × Nat
  | 8 => (419895, 65756761, 22620752, 12252158947)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g5_1_11 : checkProfileCanon true 11 5 1 ivs_g5_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_11) (ySt := yStLit)
    (pSt := pSt_g5_1_11) (mask := mask_g5_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_42.symm)
    (by
      intro i hi
      simp only [mask_g5_1_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_273_83_42.symm)
    (by decide +kernel)

private def ivs_g6_1_11 : List AQInterval := [⟨8, 256, 5, 1430534, 2368064, 43904781815, 42927814992, 0⟩, ⟨8, 256, 5, 2368065, 2394422, 0, 0, 0⟩, ⟨8, 241, 3, 2394423, 4019940, 122926809408, 122321457402, 0⟩, ⟨8, 241, 3, 4019941, 4028234, 0, 0, 0⟩, ⟨8, 174, 0, 4028235, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_1_11 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_1_11 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_42, tailRank_82_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_11 : Nat → Nat × Nat × Nat × Nat
  | 8 => (411012, 64269723, 21883463, 11969461035)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g6_1_11 : checkProfileCanon true 11 6 1 ivs_g6_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_11) (ySt := yStLit)
    (pSt := pSt_g6_1_11) (mask := mask_g6_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_42.symm)
    (by
      intro i hi
      simp only [mask_g6_1_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_273_82_42.symm)
    (by decide +kernel)

private def ivs_g5_1_12 : List AQInterval := [⟨8, 268, 6, 1565353, 1954403, 0, 0, 0⟩, ⟨8, 267, 6, 1954404, 2224736, 0, 0, 0⟩, ⟨8, 268, 5, 2224737, 2244517, 0, 0, 0⟩, ⟨8, 253, 4, 2244518, 3387542, 90008763767, 89216295648, 0⟩, ⟨8, 253, 4, 3387543, 3393499, 0, 0, 0⟩, ⟨8, 174, 0, 3393500, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g5_1_12 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_1_12 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_42, tailRank_83_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_12 : Nat → Nat × Nat × Nat × Nat
  | 8 => (418089, 65263723, 22521121, 12117559573)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g5_1_12 : checkProfileCanon true 12 5 1 ivs_g5_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_12) (ySt := yStLit)
    (pSt := pSt_g5_1_12) (mask := mask_g5_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_42.symm)
    (by
      intro i hi
      simp only [mask_g5_1_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_272_83_42.symm)
    (by decide +kernel)

private def ivs_g6_1_12 : List AQInterval := [⟨8, 261, 5, 1561605, 2551325, 21495784424, 20523265786, 0⟩, ⟨8, 261, 5, 2551326, 2566353, 0, 0, 0⟩, ⟨8, 220, 2, 2566354, 4486000, 223278449076, 222846827614, 0⟩, ⟨8, 220, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_1_12 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_1_12 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_42, tailRank_82_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_12 : Nat → Nat × Nat × Nat × Nat
  | 8 => (409248, 63788151, 21787318, 11837991879)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g6_1_12 : checkProfileCanon true 12 6 1 ivs_g6_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_12) (ySt := yStLit)
    (pSt := pSt_g6_1_12) (mask := mask_g6_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_42.symm)
    (by
      intro i hi
      simp only [mask_g6_1_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_272_82_42.symm)
    (by decide +kernel)

private def ivs_g5_1_13 : List AQInterval := [⟨13, 282, 6, 1696424, 2384616, 76599285445, 75231327190, 0⟩, ⟨13, 282, 6, 2384617, 2408062, 0, 0, 0⟩, ⟨13, 288, 5, 2408063, 3443112, 25888993309, 24752794013, 0⟩, ⟨13, 288, 5, 3443113, 3447939, 0, 0, 0⟩, ⟨13, 186, 0, 3447940, 4486000, 0, 0, 0⟩, ⟨13, 186, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g5_1_13 (i : Nat) : Bool := (i == 13)
private def pTbl_g5_1_13 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_88_42, tailRank_88_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_13 : Nat → Nat × Nat × Nat × Nat
  | 13 => (493124, 81270473, 28138426, 15923586323)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g5_1_13 : checkProfileCanon true 13 5 1 ivs_g5_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_13) (ySt := yStLit)
    (pSt := pSt_g5_1_13) (mask := mask_g5_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_88_42.symm)
    (by
      intro i hi
      simp only [mask_g5_1_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_287_88_42.symm)
    (by decide +kernel)

private def ivs_g6_1_13 : List AQInterval := [⟨8, 265, 5, 1692676, 2681238, 2007439347, 1038789146, 0⟩, ⟨8, 265, 5, 2681239, 2688073, 0, 0, 0⟩, ⟨8, 265, 4, 2688074, 2692036, 0, 0, 0⟩, ⟨8, 221, 2, 2692037, 4486000, 222304492221, 221873064090, 0⟩, ⟨8, 221, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_1_13 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_1_13 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_42, tailRank_82_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_13 : Nat → Nat × Nat × Nat × Nat
  | 8 => (407484, 63308343, 21691173, 11707484103)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g6_1_13 : checkProfileCanon true 13 6 1 ivs_g6_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_13) (ySt := yStLit)
    (pSt := pSt_g6_1_13) (mask := mask_g6_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_42.symm)
    (by
      intro i hi
      simp only [mask_g6_1_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_271_82_42.symm)
    (by decide +kernel)

private def ivs_g5_1_14 : List AQInterval := [⟨13, 288, 6, 1827495, 2551055, 23646210208, 22283507545, 0⟩, ⟨13, 288, 6, 2551056, 2569244, 0, 0, 0⟩, ⟨13, 272, 4, 2569245, 3696992, 211166998520, 210239136344, 0⟩, ⟨13, 272, 4, 3696993, 3702733, 0, 0, 0⟩, ⟨13, 186, 0, 3702734, 4486000, 0, 0, 0⟩, ⟨13, 186, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g5_1_14 (i : Nat) : Bool := (i == 13)
private def pTbl_g5_1_14 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_88_42, tailRank_88_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_14 : Nat → Nat × Nat × Nat × Nat
  | 13 => (491103, 80690446, 28020305, 15757118574)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g5_1_14 : checkProfileCanon true 14 5 1 ivs_g5_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_14) (ySt := yStLit)
    (pSt := pSt_g5_1_14) (mask := mask_g5_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_88_42.symm)
    (by
      intro i hi
      simp only [mask_g5_1_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_286_88_42.symm)
    (by decide +kernel)

private def ivs_g6_1_14 : List AQInterval := [⟨8, 262, 5, 1823747, 2349065, 0, 0, 0⟩, ⟨8, 261, 4, 2349066, 2396507, 52196676740, 51660981217, 0⟩, ⟨8, 262, 4, 2396508, 3652369, 30092116102, 29311541438, 0⟩, ⟨8, 262, 4, 3652370, 3659853, 0, 0, 0⟩, ⟨8, 174, 0, 3659854, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_1_14 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_1_14 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_42, tailRank_82_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_14 : Nat → Nat × Nat × Nat × Nat
  | 8 => (405720, 62830299, 21595028, 11577934179)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g6_1_14 : checkProfileCanon true 14 6 1 ivs_g6_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_14) (ySt := yStLit)
    (pSt := pSt_g6_1_14) (mask := mask_g6_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_42.symm)
    (by
      intro i hi
      simp only [mask_g6_1_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_270_82_42.symm)
    (by decide +kernel)

private def ivs_g5_1_15 : List AQInterval := [⟨13, 287, 6, 1958566, 2392688, 0, 0, 0⟩, ⟨13, 286, 6, 2392689, 2393319, 0, 0, 0⟩, ⟨13, 287, 5, 2393320, 2456673, 96690054104, 95907936711, 0⟩, ⟨13, 289, 5, 2456674, 3419807, 22182997907, 21047166431, 0⟩, ⟨13, 289, 5, 3419808, 3425961, 0, 0, 0⟩, ⟨13, 191, 0, 3425962, 4486000, 1034752000000, 1034649300864, 0⟩, ⟨13, 191, 0, 4486001, 4550000, 1034752000000, 1034649300864, 0⟩]
private def mask_g5_1_15 (i : Nat) : Bool := (i == 13)
private def pTbl_g5_1_15 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_88_42, tailRank_88_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_15 : Nat → Nat × Nat × Nat × Nat
  | 13 => (489082, 80112440, 27902184, 15591808858)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g5_1_15 : checkProfileCanon true 15 5 1 ivs_g5_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_15) (ySt := yStLit)
    (pSt := pSt_g5_1_15) (mask := mask_g5_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_88_42.symm)
    (by
      intro i hi
      simp only [mask_g5_1_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_285_88_42.symm)
    (by decide +kernel)

private def ivs_g6_1_15 : List AQInterval := [⟨13, 283, 5, 1954818, 2894219, 59614507284, 58474960731, 0⟩, ⟨13, 283, 5, 2894220, 2911536, 0, 0, 0⟩, ⟨13, 261, 3, 2911537, 4389849, 297003950355, 296294294824, 0⟩, ⟨13, 261, 3, 4389850, 4398895, 0, 0, 0⟩, ⟨13, 186, 0, 4398896, 4486000, 0, 0, 0⟩, ⟨13, 186, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_1_15 (i : Nat) : Bool := (i == 13)
private def pTbl_g6_1_15 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_87_42, tailRank_87_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_15 : Nat → Nat × Nat × Nat × Nat
  | 13 => (479665, 78458359, 27073488, 15262911619)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g6_1_15 : checkProfileCanon true 15 6 1 ivs_g6_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_15) (ySt := yStLit)
    (pSt := pSt_g6_1_15) (mask := mask_g6_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_87_42.symm)
    (by
      intro i hi
      simp only [mask_g6_1_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_285_87_42.symm)
    (by decide +kernel)

private def ivs_g5_1_16 : List AQInterval := [⟨8, 268, 5, 2089637, 2843124, 37897855726, 36922081277, 0⟩, ⟨8, 268, 5, 2843125, 2884638, 0, 0, 0⟩, ⟨8, 246, 3, 2884639, 4296192, 123664070587, 123058572234, 0⟩, ⟨8, 246, 3, 4296193, 4303677, 0, 0, 0⟩, ⟨8, 174, 0, 4303678, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g5_1_16 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_1_16 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_42, tailRank_83_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_16 : Nat → Nat × Nat × Nat × Nat
  | 8 => (410865, 63309631, 22122597, 11588968657)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g5_1_16 : checkProfileCanon true 16 5 1 ivs_g5_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_16) (ySt := yStLit)
    (pSt := pSt_g5_1_16) (mask := mask_g5_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_42.symm)
    (by
      intro i hi
      simp only [mask_g5_1_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_268_83_42.symm)
    (by decide +kernel)

private def ivs_g6_1_16 : List AQInterval := [⟨13, 287, 5, 2085889, 3039008, 11340847699, 10206092306, 0⟩, ⟨13, 287, 5, 3039009, 3053188, 0, 0, 0⟩, ⟨13, 261, 3, 3053189, 4486000, 193746409282, 193047002063, 0⟩, ⟨13, 261, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_1_16 (i : Nat) : Bool := (i == 13)
private def pTbl_g6_1_16 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_87_42, tailRank_87_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_16 : Nat → Nat × Nat × Nat × Nat
  | 13 => (477687, 77894629, 26959151, 15102248569)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g6_1_16 : checkProfileCanon true 16 6 1 ivs_g6_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_16) (ySt := yStLit)
    (pSt := pSt_g6_1_16) (mask := mask_g6_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_87_42.symm)
    (by
      intro i hi
      simp only [mask_g6_1_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_284_87_42.symm)
    (by decide +kernel)

private def ivs_g5_1_17 : List AQInterval := [⟨8, 274, 5, 2220708, 3065320, 13873613364, 12902607728, 0⟩, ⟨8, 274, 5, 3065321, 3089866, 0, 0, 0⟩, ⟨8, 247, 3, 3089867, 4486000, 61477667679, 60884513328, 0⟩, ⟨8, 247, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g5_1_17 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_1_17 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_42, tailRank_83_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_17 : Nat → Nat × Nat × Nat × Nat
  | 8 => (409059, 62825623, 22022966, 11459254513)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g5_1_17 : checkProfileCanon true 17 5 1 ivs_g5_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_17) (ySt := yStLit)
    (pSt := pSt_g5_1_17) (mask := mask_g5_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_42.symm)
    (by
      intro i hi
      simp only [mask_g5_1_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_267_83_42.symm)
    (by decide +kernel)

private def ivs_g6_1_17 : List AQInterval := [⟨13, 290, 5, 2216960, 2962602, 0, 0, 0⟩, ⟨13, 289, 5, 2962603, 2995100, 0, 0, 0⟩, ⟨13, 289, 4, 2995101, 3013963, 115866412442, 115224652017, 0⟩, ⟨13, 289, 4, 3013964, 4330095, 29145133295, 28235336790, 0⟩, ⟨13, 289, 4, 4330096, 4340235, 0, 0, 0⟩, ⟨13, 186, 0, 4340236, 4486000, 0, 0, 0⟩, ⟨13, 186, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_1_17 (i : Nat) : Bool := (i == 13)
private def pTbl_g6_1_17 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_87_42, tailRank_87_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_17 : Nat → Nat × Nat × Nat × Nat
  | 13 => (475709, 77332877, 26844814, 14942711001)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g6_1_17 : checkProfileCanon true 17 6 1 ivs_g6_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_17) (ySt := yStLit)
    (pSt := pSt_g6_1_17) (mask := mask_g6_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_87_42.symm)
    (by
      intro i hi
      simp only [mask_g6_1_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_283_87_42.symm)
    (by decide +kernel)

private def ivs_g5_1_18 : List AQInterval := [⟨8, 280, 5, 2351779, 3196648, 3225633247, 2256741235, 0⟩, ⟨8, 280, 5, 3196649, 3212246, 3150928, 0, 0⟩, ⟨8, 280, 4, 3212247, 3217717, 3150928, 0, 0⟩, ⟨8, 247, 3, 3217718, 4486000, 33791968834, 33204310094, 0⟩, ⟨8, 247, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g5_1_18 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_1_18 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_42, tailRank_83_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_18 : Nat → Nat × Nat × Nat × Nat
  | 8 => (407253, 62343421, 21923335, 11330506579)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g5_1_18 : checkProfileCanon true 18 5 1 ivs_g5_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_18) (ySt := yStLit)
    (pSt := pSt_g5_1_18) (mask := mask_g5_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_42.symm)
    (by
      intro i hi
      simp only [mask_g5_1_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_266_83_42.symm)
    (by decide +kernel)

private def ivs_g6_1_18 : List AQInterval := [⟨12, 292, 5, 2348031, 2573980, 0, 0, 0⟩, ⟨13, 272, 4, 2573981, 3427108, 148707822276, 147786159174, 0⟩, ⟨13, 273, 4, 3427109, 3461838, 0, 0, 0⟩, ⟨13, 238, 2, 3461839, 4486000, 493307313336, 492985746909, 0⟩, ⟨13, 238, 2, 4486001, 4550000, 493307313336, 492985746909, 0⟩]
private def mask_g6_1_18 (i : Nat) : Bool := (i == 12) || (i == 13)
private def pTbl_g6_1_18 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_94_46, tailRank_94_46)
  | 13 => (baseRank_87_42, tailRank_87_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_18 : Nat → Nat × Nat × Nat × Nat
  | 12 => (555023, 92246665, 33798922, 18124225399)
  | 13 => (473731, 76773103, 26730477, 14784294959)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g6_1_18 : checkProfileCanon true 18 6 1 ivs_g6_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_18) (ySt := yStLit)
    (pSt := pSt_g6_1_18) (mask := mask_g6_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_18, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_94_46.symm
      · exact rank_eq_87_42.symm)
    (by
      intro i hi
      simp only [mask_g6_1_18, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_287_94_46.symm
      · exact groupStats_282_87_42.symm)
    (by decide +kernel)

private def ivs_g5_1_19 : List AQInterval := [⟨4, 268, 5, 2482850, 2710031, 0, 0, 0⟩, ⟨8, 264, 4, 2710032, 3677426, 60965361297, 60178658293, 0⟩, ⟨8, 264, 4, 3677427, 3690344, 0, 0, 0⟩, ⟨8, 205, 1, 3690345, 4486000, 317783714616, 317607337044, 0⟩, ⟨8, 205, 1, 4486001, 4550000, 317783714616, 317607337044, 0⟩]
private def mask_g5_1_19 (i : Nat) : Bool := (i == 4) || (i == 8)
private def pTbl_g5_1_19 : Nat → BTree Nat × BTree Nat
  | 4 => (baseRank_86_41, tailRank_86_41)
  | 8 => (baseRank_83_42, tailRank_83_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_19 : Nat → Nat × Nat × Nat × Nat
  | 4 => (411516, 61003705, 22878275, 10665336325)
  | 8 => (405447, 61863025, 21823704, 11202721243)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g5_1_19 : checkProfileCanon true 19 5 1 ivs_g5_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_19) (ySt := yStLit)
    (pSt := pSt_g5_1_19) (mask := mask_g5_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_19, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_86_41.symm
      · exact rank_eq_83_42.symm)
    (by
      intro i hi
      simp only [mask_g5_1_19, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_255_86_41.symm
      · exact groupStats_265_83_42.symm)
    (by decide +kernel)

private def ivs_g6_1_19 : List AQInterval := [⟨8, 265, 4, 2479102, 3440845, 47084896206, 46300948475, 0⟩, ⟨8, 265, 4, 3440846, 3528565, 0, 0, 0⟩, ⟨8, 225, 2, 3528566, 4486000, 161291842879, 160839523086, 0⟩, ⟨8, 225, 2, 4486001, 4550000, 161291842879, 160839523086, 0⟩]
private def mask_g6_1_19 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_1_19 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_42, tailRank_82_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_19 : Nat → Nat × Nat × Nat × Nat
  | 8 => (396900, 60466539, 21114303, 10944428859)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g6_1_19 : checkProfileCanon true 19 6 1 ivs_g6_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_19) (ySt := yStLit)
    (pSt := pSt_g6_1_19) (mask := mask_g6_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_19, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_42.symm)
    (by
      intro i hi
      simp only [mask_g6_1_19, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_265_82_42.symm)
    (by decide +kernel)

private def ivs_g5_1_20 : List AQInterval := [⟨13, 297, 5, 2613921, 3470885, 16054071466, 14918848286, 0⟩, ⟨13, 297, 5, 3470886, 3498475, 0, 0, 0⟩, ⟨13, 297, 4, 3498476, 3501687, 0, 0, 0⟩, ⟨13, 260, 3, 3501688, 4486000, 71353156114, 70665896425, 0⟩, ⟨13, 278, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g5_1_20 (i : Nat) : Bool := (i == 13)
private def pTbl_g5_1_20 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_88_42, tailRank_88_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_20 : Nat → Nat × Nat × Nat × Nat
  | 13 => (478977, 77252725, 27311579, 14782489303)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g5_1_20 : checkProfileCanon true 20 5 1 ivs_g5_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_20) (ySt := yStLit)
    (pSt := pSt_g5_1_20) (mask := mask_g5_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_88_42.symm)
    (by
      intro i hi
      simp only [mask_g5_1_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_280_88_42.symm)
    (by decide +kernel)

private def ivs_g6_1_20 : List AQInterval := [⟨8, 270, 4, 2610173, 3714103, 20936969288, 20158211920, 0⟩, ⟨8, 270, 4, 3714104, 3741584, 0, 0, 0⟩, ⟨8, 225, 2, 3741585, 4486000, 153028716697, 152611039807, 0⟩, ⟨8, 225, 2, 4486001, 4550000, 153028716697, 152611039807, 0⟩]
private def mask_g6_1_20 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_1_20 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_42, tailRank_82_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_20 : Nat → Nat × Nat × Nat × Nat
  | 8 => (395136, 59999079, 21018158, 10820551959)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g6_1_20 : checkProfileCanon true 20 6 1 ivs_g6_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_20) (ySt := yStLit)
    (pSt := pSt_g6_1_20) (mask := mask_g6_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_42.symm)
    (by
      intro i hi
      simp only [mask_g6_1_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_264_82_42.symm)
    (by decide +kernel)

private def ivs_g5_1_21 : List AQInterval := [⟨13, 303, 5, 2744992, 3549060, 14005328036, 12870308194, 0⟩, ⟨13, 303, 5, 3549061, 3588336, 0, 0, 0⟩, ⟨13, 261, 3, 3588337, 4486000, 71998916381, 71311592601, 0⟩, ⟨13, 278, 3, 4486001, 4550000, 97214953174, 96789714564, 0⟩]
private def mask_g5_1_21 (i : Nat) : Bool := (i == 13)
private def pTbl_g5_1_21 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_88_42, tailRank_88_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_21 : Nat → Nat × Nat × Nat × Nat
  | 13 => (476956, 76686845, 27193458, 14624042903)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g5_1_21 : checkProfileCanon true 21 5 1 ivs_g5_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_21) (ySt := yStLit)
    (pSt := pSt_g5_1_21) (mask := mask_g5_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_88_42.symm)
    (by
      intro i hi
      simp only [mask_g5_1_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_279_88_42.symm)
    (by decide +kernel)

private def ivs_g6_1_21 : List AQInterval := [⟨8, 274, 4, 2741244, 3880841, 4653678873, 3878153739, 0⟩, ⟨8, 274, 4, 3880842, 3903000, 141719966, 0, 0⟩, ⟨8, 274, 3, 3903001, 3906781, 66458992608, 66045865674, 0⟩, ⟨8, 225, 2, 3906782, 4486000, 133146924311, 132733193957, 0⟩, ⟨8, 225, 2, 4486001, 4550000, 86543471736, 86316571944, 0⟩]
private def mask_g6_1_21 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_1_21 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_42, tailRank_82_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_21 : Nat → Nat × Nat × Nat × Nat
  | 8 => (393372, 59533383, 20922013, 10697608215)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g6_1_21 : checkProfileCanon true 21 6 1 ivs_g6_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_21) (ySt := yStLit)
    (pSt := pSt_g6_1_21) (mask := mask_g6_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_42.symm)
    (by
      intro i hi
      simp only [mask_g6_1_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_263_82_42.symm)
    (by decide +kernel)

private def ivs_g5_1_22 : List AQInterval := [⟨13, 299, 5, 2876063, 3187260, 0, 0, 0⟩, ⟨13, 289, 4, 3187261, 3238833, 174678447701, 174044848008, 0⟩, ⟨13, 290, 4, 3238834, 4378410, 65865434945, 64951993950, 0⟩, ⟨13, 290, 4, 4378411, 4387722, 0, 0, 0⟩, ⟨13, 195, 0, 4387723, 4486000, 1026668000000, 1026566103201, 0⟩, ⟨13, 195, 0, 4486001, 4550000, 1026668000000, 1026566103201, 0⟩]
private def mask_g5_1_22 (i : Nat) : Bool := (i == 13)
private def pTbl_g5_1_22 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_88_42, tailRank_88_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_22 : Nat → Nat × Nat × Nat × Nat
  | 13 => (474935, 76122986, 27075337, 14466726242)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g5_1_22 : checkProfileCanon true 22 5 1 ivs_g5_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_22) (ySt := yStLit)
    (pSt := pSt_g5_1_22) (mask := mask_g5_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_88_42.symm)
    (by
      intro i hi
      simp only [mask_g5_1_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_278_88_42.symm)
    (by decide +kernel)

private def ivs_g6_1_22 : List AQInterval := [⟨8, 279, 4, 2872315, 3977553, 2391222576, 1616146539, 0⟩, ⟨8, 279, 4, 3977554, 3990027, 0, 0, 0⟩, ⟨8, 280, 4, 3990028, 3995230, 0, 0, 0⟩, ⟨8, 227, 2, 3995231, 4486000, 138199439352, 137949429396, 0⟩, ⟨8, 227, 2, 4486001, 4550000, 138199439352, 137949429396, 0⟩]
private def mask_g6_1_22 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_1_22 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_42, tailRank_82_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_22 : Nat → Nat × Nat × Nat × Nat
  | 8 => (391608, 59069451, 20825868, 10575594099)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g6_1_22 : checkProfileCanon true 22 6 1 ivs_g6_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_22) (ySt := yStLit)
    (pSt := pSt_g6_1_22) (mask := mask_g6_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_42.symm)
    (by
      intro i hi
      simp only [mask_g6_1_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_262_82_42.symm)
    (by decide +kernel)

private def ivs_g5_1_23 : List AQInterval := [⟨8, 274, 4, 3007134, 3933616, 46253309382, 45469526721, 0⟩, ⟨8, 274, 4, 3933617, 4007037, 0, 0, 0⟩, ⟨8, 228, 2, 4007038, 4486000, 165509435304, 165252397257, 0⟩, ⟨8, 228, 2, 4486001, 4550000, 165509435304, 165252397257, 0⟩]
private def mask_g5_1_23 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_1_23 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_42, tailRank_83_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_23 : Nat → Nat × Nat × Nat × Nat
  | 8 => (398223, 59959501, 21425180, 10701133639)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g5_1_23 : checkProfileCanon true 23 5 1 ivs_g5_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_23) (ySt := yStLit)
    (pSt := pSt_g5_1_23) (mask := mask_g5_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_42.symm)
    (by
      intro i hi
      simp only [mask_g5_1_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_261_83_42.symm)
    (by decide +kernel)

private def ivs_g6_1_23 : List AQInterval := [⟨8, 279, 4, 3003386, 3774896, 0, 0, 0⟩, ⟨8, 278, 4, 3774897, 3811290, 0, 0, 0⟩, ⟨8, 273, 3, 3811291, 3839049, 64172998575, 63762694311, 0⟩, ⟨8, 252, 3, 3839050, 4486000, 0, 0, 0⟩, ⟨8, 268, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_1_23 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_1_23 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_42, tailRank_82_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_23 : Nat → Nat × Nat × Nat × Nat
  | 8 => (389844, 58607283, 20729723, 10454506083)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g6_1_23 : checkProfileCanon true 23 6 1 ivs_g6_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_23) (ySt := yStLit)
    (pSt := pSt_g6_1_23) (mask := mask_g6_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_42.symm)
    (by
      intro i hi
      simp only [mask_g6_1_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_261_82_42.symm)
    (by decide +kernel)

private def ivs_g5_1_24 : List AQInterval := [⟨8, 279, 4, 3138205, 4188557, 21656306518, 20877406362, 0⟩, ⟨8, 279, 4, 4188558, 4223193, 0, 0, 0⟩, ⟨8, 228, 2, 4223194, 4486000, 149193443400, 148942858191, 0⟩, ⟨8, 228, 2, 4486001, 4550000, 149193443400, 148942858191, 0⟩]
private def mask_g5_1_24 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_1_24 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_42, tailRank_83_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_24 : Nat → Nat × Nat × Nat × Nat
  | 8 => (396417, 59488135, 21325549, 10578107113)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g5_1_24 : checkProfileCanon true 24 5 1 ivs_g5_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_24) (ySt := yStLit)
    (pSt := pSt_g5_1_24) (mask := mask_g5_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_42.symm)
    (by
      intro i hi
      simp only [mask_g5_1_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_260_83_42.symm)
    (by decide +kernel)

private def ivs_g6_1_24 : List AQInterval := [⟨13, 296, 4, 3134457, 3784697, 81770386238, 81121606853, 0⟩, ⟨2, 184, 2, 3784698, 4486000, 0, 0, 0⟩, ⟨2, 184, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_1_24 (i : Nat) : Bool := (i == 2) || (i == 13)
private def pTbl_g6_1_24 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_65_30, tailRank_65_30)
  | 13 => (baseRank_87_42, tailRank_87_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_24 : Nat → Nat × Nat × Nat × Nat
  | 2 => (172422, 18732246, 7214010, 2394207996)
  | 13 => (461863, 73455997, 26044455, 13857129217)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g6_1_24 : checkProfileCanon true 24 6 1 ivs_g6_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_24) (ySt := yStLit)
    (pSt := pSt_g6_1_24) (mask := mask_g6_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_24, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_65_30.symm
      · exact rank_eq_87_42.symm)
    (by
      intro i hi
      simp only [mask_g6_1_24, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_186_65_30.symm
      · exact groupStats_276_87_42.symm)
    (by decide +kernel)

private def ivs_g5_1_25 : List AQInterval := [⟨8, 284, 4, 3269276, 4369673, 10523352548, 9746662283, 0⟩, ⟨8, 284, 4, 4369674, 4394950, 0, 0, 0⟩, ⟨8, 229, 2, 4394951, 4486000, 135617447448, 135371164131, 0⟩, ⟨8, 229, 2, 4486001, 4550000, 135617447448, 135371164131, 0⟩]
private def mask_g5_1_25 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_1_25 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_42, tailRank_83_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_25 : Nat → Nat × Nat × Nat × Nat
  | 8 => (394611, 59018575, 21225918, 10456021513)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g5_1_25 : checkProfileCanon true 25 5 1 ivs_g5_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_25) (ySt := yStLit)
    (pSt := pSt_g5_1_25) (mask := mask_g5_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_42.symm)
    (by
      intro i hi
      simp only [mask_g5_1_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_259_83_42.symm)
    (by decide +kernel)

private def ivs_g6_1_25 : List AQInterval := [⟨13, 299, 4, 3265528, 4382013, 11762829102, 10854757791, 0⟩, ⟨13, 299, 4, 4382014, 4411395, 0, 0, 0⟩, ⟨13, 300, 4, 4411396, 4414945, 1266429527, 285837821, 0⟩, ⟨13, 244, 2, 4414946, 4486000, 351491331288, 351190967043, 0⟩, ⟨13, 244, 2, 4486001, 4550000, 351491331288, 351190967043, 0⟩]
private def mask_g6_1_25 (i : Nat) : Bool := (i == 13)
private def pTbl_g6_1_25 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_87_42, tailRank_87_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_25 : Nat → Nat × Nat × Nat × Nat
  | 13 => (459885, 72910069, 25930118, 13706453089)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g6_1_25 : checkProfileCanon true 25 6 1 ivs_g6_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_25) (ySt := yStLit)
    (pSt := pSt_g6_1_25) (mask := mask_g6_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_87_42.symm)
    (by
      intro i hi
      simp only [mask_g6_1_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_275_87_42.symm)
    (by decide +kernel)

private def ivs_g5_1_26 : List AQInterval := [⟨8, 288, 4, 3400347, 4486000, 0, 0, 0⟩, ⟨8, 295, 4, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g5_1_26 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_1_26 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_42, tailRank_83_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_26 : Nat → Nat × Nat × Nat × Nat
  | 8 => (392805, 58550821, 21126287, 10334873227)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g5_1_26 : checkProfileCanon true 26 5 1 ivs_g5_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_26) (ySt := yStLit)
    (pSt := pSt_g5_1_26) (mask := mask_g5_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_42.symm)
    (by
      intro i hi
      simp only [mask_g5_1_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_258_83_42.symm)
    (by decide +kernel)

private def ivs_g6_1_26 : List AQInterval := [⟨13, 303, 4, 3396599, 4457423, 83620063, 0, 0⟩, ⟨13, 304, 4, 4457424, 4481676, 83620063, 0, 0⟩, ⟨13, 305, 4, 4481677, 4486000, 83620063, 0, 0⟩, ⟨13, 278, 3, 4486001, 4550000, 21878953174, 21461191662, 0⟩]
private def mask_g6_1_26 (i : Nat) : Bool := (i == 13)
private def pTbl_g6_1_26 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_87_42, tailRank_87_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_26 : Nat → Nat × Nat × Nat × Nat
  | 13 => (457907, 72366119, 25815781, 13556866839)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g6_1_26 : checkProfileCanon true 26 6 1 ivs_g6_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_26) (ySt := yStLit)
    (pSt := pSt_g6_1_26) (mask := mask_g6_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_87_42.symm)
    (by
      intro i hi
      simp only [mask_g6_1_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_274_87_42.symm)
    (by decide +kernel)

private def ivs_g5_1_27 : List AQInterval := [⟨8, 291, 4, 3531418, 4486000, 0, 0, 0⟩, ⟨8, 295, 4, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g5_1_27 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_1_27 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_42, tailRank_83_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_27 : Nat → Nat × Nat × Nat × Nat
  | 8 => (390999, 58084873, 21026656, 10214658643)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g5_1_27 : checkProfileCanon true 27 5 1 ivs_g5_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_27) (ySt := yStLit)
    (pSt := pSt_g5_1_27) (mask := mask_g5_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_42.symm)
    (by
      intro i hi
      simp only [mask_g5_1_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_257_83_42.symm)
    (by decide +kernel)

private def ivs_g6_1_27 : List AQInterval := [⟨13, 300, 4, 3527670, 4148273, 0, 0, 0⟩, ⟨13, 299, 4, 4148274, 4162937, 0, 0, 0⟩, ⟨13, 289, 3, 4162938, 4217256, 165834839094, 165357500189, 0⟩, ⟨13, 267, 3, 4217257, 4486000, 0, 0, 0⟩, ⟨13, 267, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_1_27 (i : Nat) : Bool := (i == 13)
private def pTbl_g6_1_27 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_87_42, tailRank_87_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_27 : Nat → Nat × Nat × Nat × Nat
  | 13 => (455929, 71824147, 25701444, 13408366511)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g6_1_27 : checkProfileCanon true 27 6 1 ivs_g6_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_27) (ySt := yStLit)
    (pSt := pSt_g6_1_27) (mask := mask_g6_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_87_42.symm)
    (by
      intro i hi
      simp only [mask_g6_1_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_273_87_42.symm)
    (by decide +kernel)

private def ivs_g5_1_28 : List AQInterval := [⟨2, 217, 3, 3662489, 4054616, 0, 0, 0⟩, ⟨8, 254, 3, 4054617, 4486000, 0, 0, 0⟩, ⟨8, 254, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g5_1_28 (i : Nat) : Bool := (i == 2) || (i == 8)
private def pTbl_g5_1_28 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_66_30, tailRank_66_30)
  | 8 => (baseRank_83_42, tailRank_83_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_28 : Nat → Nat × Nat × Nat × Nat
  | 2 => (172050, 18384116, 7291882, 2303600390)
  | 8 => (389193, 57620731, 20927025, 10095374149)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g5_1_28 : checkProfileCanon true 28 5 1 ivs_g5_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_28) (ySt := yStLit)
    (pSt := pSt_g5_1_28) (mask := mask_g5_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_28, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_66_30.symm
      · exact rank_eq_83_42.symm)
    (by
      intro i hi
      simp only [mask_g5_1_28, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_182_66_30.symm
      · exact groupStats_256_83_42.symm)
    (by decide +kernel)

private def ivs_g6_1_28 : List AQInterval := [⟨0, 170, 2, 3658741, 4486000, 7925926813, 7818451946, 0⟩, ⟨0, 170, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_1_28 (i : Nat) : Bool := (i == 0)
private def pTbl_g6_1_28 : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_52_24, tailRank_52_24)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_28 : Nat → Nat × Nat × Nat × Nat
  | 0 => (92075, 8150450, 3080200, 850819400)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g6_1_28 : checkProfileCanon true 28 6 1 ivs_g6_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_28) (ySt := yStLit)
    (pSt := pSt_g6_1_28) (mask := mask_g6_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_52_24.symm)
    (by
      intro i hi
      simp only [mask_g6_1_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_152_52_24.symm)
    (by decide +kernel)

private def ivs_g5_1_29 : List AQInterval := [⟨5, 274, 4, 3793560, 3989110, 0, 0, 0⟩, ⟨2, 186, 2, 3989111, 4486000, 59574166392, 59385430347, 0⟩, ⟨2, 186, 2, 4486001, 4550000, 10227737600, 10122549671, 0⟩]
private def mask_g5_1_29 (i : Nat) : Bool := (i == 2) || (i == 5)
private def pTbl_g5_1_29 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_66_30, tailRank_66_30)
  | 5 => (baseRank_87_38, tailRank_87_38)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_29 : Nat → Nat × Nat × Nat × Nat
  | 2 => (170903, 18175362, 7241786, 2265607162)
  | 5 => (377325, 52404625, 21017945, 8518391375)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g5_1_29 : checkProfileCanon true 29 5 1 ivs_g5_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_29) (ySt := yStLit)
    (pSt := pSt_g5_1_29) (mask := mask_g5_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_29, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_66_30.symm
      · exact rank_eq_87_38.symm)
    (by
      intro i hi
      simp only [mask_g5_1_29, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_181_66_30.symm
      · exact groupStats_236_87_38.symm)
    (by decide +kernel)

private def ivs_g6_1_29 : List AQInterval := [⟨0, 170, 2, 3789812, 4486000, 1016944598, 921363638, 0⟩, ⟨0, 176, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_1_29 (i : Nat) : Bool := (i == 0)
private def pTbl_g6_1_29 : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_52_24, tailRank_52_24)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_29 : Nat → Nat × Nat × Nat × Nat
  | 0 => (91350, 8040250, 3055250, 834069000)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g6_1_29 : checkProfileCanon true 29 6 1 ivs_g6_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_29) (ySt := yStLit)
    (pSt := pSt_g6_1_29) (mask := mask_g6_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_29, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_52_24.symm)
    (by
      intro i hi
      simp only [mask_g6_1_29, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_151_52_24.symm)
    (by decide +kernel)

private def ivs_g5_1_30 : List AQInterval := [⟨0, 168, 2, 3924631, 4486000, 0, 0, 0⟩, ⟨0, 168, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g5_1_30 (i : Nat) : Bool := (i == 0)
private def pTbl_g5_1_30 : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_53_24, tailRank_53_24)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_30 : Nat → Nat × Nat × Nat × Nat
  | 0 => (93375, 8192750, 3176050, 845339000)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g5_1_30 : checkProfileCanon true 30 5 1 ivs_g5_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_30) (ySt := yStLit)
    (pSt := pSt_g5_1_30) (mask := mask_g5_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_30, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_53_24.symm)
    (by
      intro i hi
      simp only [mask_g5_1_30, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_150_53_24.symm)
    (by decide +kernel)

private def ivs_g6_1_30 : List AQInterval := [⟨8, 263, 3, 3920883, 4486000, 43863058850, 43480715296, 0⟩, ⟨8, 263, 3, 4486001, 4550000, 43863058850, 43480715296, 0⟩]
private def mask_g6_1_30 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_1_30 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_42, tailRank_82_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_30 : Nat → Nat × Nat × Nat × Nat
  | 8 => (377496, 55421499, 20056708, 9632524419)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g6_1_30 : checkProfileCanon true 30 6 1 ivs_g6_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_30) (ySt := yStLit)
    (pSt := pSt_g6_1_30) (mask := mask_g6_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_30, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_42.symm)
    (by
      intro i hi
      simp only [mask_g6_1_30, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_254_82_42.symm)
    (by decide +kernel)

private def ivs_g5_1_31 : List AQInterval := [⟨2, 189, 2, 4055702, 4486000, 75829537224, 75380482097, 0⟩, ⟨2, 189, 2, 4486001, 4550000, 75829537224, 75380482097, 0⟩]
private def mask_g5_1_31 (i : Nat) : Bool := (i == 2)
private def pTbl_g5_1_31 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_66_30, tailRank_66_30)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_31 : Nat → Nat × Nat × Nat × Nat
  | 2 => (168609, 17761295, 7141594, 2190867495)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g5_1_31 : checkProfileCanon true 31 5 1 ivs_g5_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_31) (ySt := yStLit)
    (pSt := pSt_g5_1_31) (mask := mask_g5_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_31, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_66_30.symm)
    (by
      intro i hi
      simp only [mask_g5_1_31, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_179_66_30.symm)
    (by decide +kernel)

private def ivs_g6_1_31 : List AQInterval := [⟨8, 263, 3, 4051954, 4486000, 17160383004, 16378667645, 0⟩, ⟨8, 263, 3, 4486001, 4550000, 17160383004, 16378667645, 0⟩]
private def mask_g6_1_31 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_1_31 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_42, tailRank_82_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_31 : Nat → Nat × Nat × Nat × Nat
  | 8 => (375732, 54973443, 19960563, 9518718195)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g6_1_31 : checkProfileCanon true 31 6 1 ivs_g6_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_31) (ySt := yStLit)
    (pSt := pSt_g6_1_31) (mask := mask_g6_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_31, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_42.symm)
    (by
      intro i hi
      simp only [mask_g6_1_31, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_253_82_42.symm)
    (by decide +kernel)

private def ivs_g5_1_32 : List AQInterval := [⟨8, 262, 3, 4186773, 4486000, 37583101344, 37218874488, 0⟩, ⟨8, 262, 3, 4486001, 4550000, 37583101344, 37218874488, 0⟩]
private def mask_g5_1_32 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_1_32 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_42, tailRank_83_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_32 : Nat → Nat × Nat × Nat × Nat
  | 8 => (381969, 55782223, 20528501, 9627464833)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g5_1_32 : checkProfileCanon true 32 5 1 ivs_g5_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_32) (ySt := yStLit)
    (pSt := pSt_g5_1_32) (mask := mask_g5_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_32, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_42.symm)
    (by
      intro i hi
      simp only [mask_g5_1_32, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_252_83_42.symm)
    (by decide +kernel)

private def ivs_g6_1_32 : List AQInterval := [⟨8, 264, 3, 4183025, 4486000, 1889412658, 1504330998, 0⟩, ⟨8, 264, 3, 4486001, 4550000, 1889412658, 1504330998, 0⟩]
private def mask_g6_1_32 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_1_32 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_42, tailRank_82_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_32 : Nat → Nat × Nat × Nat × Nat
  | 8 => (373968, 54527151, 19864418, 9405806319)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g6_1_32 : checkProfileCanon true 32 6 1 ivs_g6_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_32) (ySt := yStLit)
    (pSt := pSt_g6_1_32) (mask := mask_g6_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_32, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_42.symm)
    (by
      intro i hi
      simp only [mask_g6_1_32, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_252_82_42.symm)
    (by decide +kernel)

private def ivs_g5_1_4 : List AQInterval := [⟨8, 237, 8, 516785, 799586, 0, 0, 0⟩, ⟨8, 237, 7, 799587, 815119, 0, 0, 0⟩, ⟨8, 242, 7, 815120, 1482603, 15764032557, 14405350982, 0⟩, ⟨8, 242, 7, 1482604, 1490553, 0, 0, 0⟩, ⟨8, 183, 0, 1490554, 4486000, 482202000000, 482106282903, 0⟩, ⟨8, 183, 0, 4486001, 4550000, 482202000000, 482106282903, 0⟩]
private def mask_g5_1_4 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_1_4 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_42, tailRank_83_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_4 : Nat → Nat × Nat × Nat × Nat
  | 8 => (432537, 69258595, 23318169, 13222217533)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g5_1_4 : checkProfileCanon true 4 5 1 ivs_g5_1_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_4) (ySt := yStLit)
    (pSt := pSt_g5_1_4) (mask := mask_g5_1_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_4, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_42.symm)
    (by
      intro i hi
      simp only [mask_g5_1_4, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_280_83_42.symm)
    (by decide +kernel)

private def ivs_g5_1_5 : List AQInterval := [⟨8, 241, 7, 647856, 1282467, 59585657324, 58218277157, 0⟩, ⟨8, 241, 7, 1282468, 1313271, 0, 0, 0⟩, ⟨8, 240, 5, 1313272, 2212950, 98368879547, 97381101600, 0⟩, ⟨8, 240, 5, 2212951, 2220054, 0, 0, 0⟩, ⟨8, 174, 0, 2220055, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g5_1_5 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_1_5 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_42, tailRank_83_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_5 : Nat → Nat × Nat × Nat × Nat
  | 8 => (430731, 68752915, 23218538, 13080627133)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g5_1_5 : checkProfileCanon true 5 5 1 ivs_g5_1_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_5) (ySt := yStLit)
    (pSt := pSt_g5_1_5) (mask := mask_g5_1_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_5, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_42.symm)
    (by
      intro i hi
      simp only [mask_g5_1_5, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_279_83_42.symm)
    (by decide +kernel)

private def ivs_g6_1_5 : List AQInterval := [⟨8, 242, 6, 644108, 1579670, 34736301319, 33567504094, 0⟩, ⟨8, 242, 6, 1579671, 1587743, 0, 0, 0⟩, ⟨8, 214, 2, 1587744, 4134129, 297244573286, 296798269549, 0⟩, ⟨8, 214, 2, 4134130, 4150958, 0, 0, 0⟩, ⟨8, 174, 0, 4150959, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_1_5 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_1_5 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_42, tailRank_82_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_5 : Nat → Nat × Nat × Nat × Nat
  | 8 => (421596, 67196199, 22460333, 12778662519)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g6_1_5 : checkProfileCanon true 5 6 1 ivs_g6_1_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_5) (ySt := yStLit)
    (pSt := pSt_g6_1_5) (mask := mask_g6_1_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_5, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_42.symm)
    (by
      intro i hi
      simp only [mask_g6_1_5, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_279_82_42.symm)
    (by decide +kernel)

private def ivs_g5_1_6 : List AQInterval := [⟨8, 248, 7, 778927, 1496725, 24293518983, 22933144306, 0⟩, ⟨8, 248, 7, 1496726, 1510861, 0, 0, 0⟩, ⟨8, 233, 4, 1510862, 2563156, 155953037698, 155147479640, 0⟩, ⟨8, 233, 4, 2563157, 2567686, 0, 0, 0⟩, ⟨8, 174, 0, 2567687, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g5_1_6 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_1_6 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_42, tailRank_83_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_6 : Nat → Nat × Nat × Nat × Nat
  | 8 => (428925, 68249041, 23118907, 12940046287)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g5_1_6 : checkProfileCanon true 6 5 1 ivs_g5_1_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_6) (ySt := yStLit)
    (pSt := pSt_g5_1_6) (mask := mask_g5_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_6, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_42.symm)
    (by
      intro i hi
      simp only [mask_g5_1_6, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_278_83_42.symm)
    (by decide +kernel)

private def ivs_g6_1_6 : List AQInterval := [⟨8, 247, 6, 775179, 1725963, 10349313603, 9185357195, 0⟩, ⟨8, 247, 6, 1725964, 1733137, 0, 0, 0⟩, ⟨8, 215, 2, 1733138, 4218375, 284229795417, 283786075113, 0⟩, ⟨8, 215, 2, 4218376, 4233162, 0, 0, 0⟩, ⟨8, 174, 0, 4233163, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_1_6 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_1_6 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_42, tailRank_82_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_6 : Nat → Nat × Nat × Nat × Nat
  | 8 => (419832, 66704043, 22364188, 12641350995)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g6_1_6 : checkProfileCanon true 6 6 1 ivs_g6_1_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_6) (ySt := yStLit)
    (pSt := pSt_g6_1_6) (mask := mask_g6_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_6, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_42.symm)
    (by
      intro i hi
      simp only [mask_g6_1_6, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_278_82_42.symm)
    (by decide +kernel)

private def ivs_g5_1_7 : List AQInterval := [⟨8, 255, 7, 909998, 1609269, 3949206925, 2592870593, 0⟩, ⟨8, 255, 7, 1609270, 1630620, 0, 0, 0⟩, ⟨8, 255, 6, 1630621, 1632677, 1741177867, 348555632, 0⟩, ⟨8, 236, 4, 1632678, 2654559, 154138590940, 153333393051, 0⟩, ⟨8, 236, 4, 2654560, 2662449, 0, 0, 0⟩, ⟨8, 174, 0, 2662450, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g5_1_7 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_1_7 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_42, tailRank_83_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_7 : Nat → Nat × Nat × Nat × Nat
  | 8 => (427119, 67746973, 23019276, 12800471383)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g5_1_7 : checkProfileCanon true 7 5 1 ivs_g5_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_7) (ySt := yStLit)
    (pSt := pSt_g5_1_7) (mask := mask_g5_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_42.symm)
    (by
      intro i hi
      simp only [mask_g5_1_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_277_83_42.symm)
    (by decide +kernel)

private def ivs_g6_1_7 : List AQInterval := [⟨8, 251, 6, 906250, 1742011, 0, 0, 0⟩, ⟨8, 251, 5, 1742012, 1750274, 0, 0, 0⟩, ⟨8, 226, 3, 1750275, 3045266, 189603669811, 188985082448, 0⟩, ⟨8, 226, 3, 3045267, 3054752, 0, 0, 0⟩, ⟨8, 174, 0, 3054753, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_1_7 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_1_7 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_42, tailRank_82_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_7 : Nat → Nat × Nat × Nat × Nat
  | 8 => (418068, 66213651, 22268043, 12505022019)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g6_1_7 : checkProfileCanon true 7 6 1 ivs_g6_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_7) (ySt := yStLit)
    (pSt := pSt_g6_1_7) (mask := mask_g6_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_42.symm)
    (by
      intro i hi
      simp only [mask_g6_1_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_277_82_42.symm)
    (by decide +kernel)

private def ivs_g5_1_8 : List AQInterval := [⟨8, 253, 7, 1041069, 1199554, 0, 0, 0⟩, ⟨8, 246, 6, 1199555, 1214196, 62428015131, 61627629783, 0⟩, ⟨8, 247, 6, 1214197, 1833646, 52457097307, 51284782504, 0⟩, ⟨8, 247, 6, 1833647, 1857931, 0, 0, 0⟩, ⟨8, 228, 3, 1857932, 3271542, 222743509697, 222118344076, 0⟩, ⟨8, 228, 3, 3271543, 3287595, 0, 0, 0⟩, ⟨8, 174, 0, 3287596, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g5_1_8 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_1_8 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_42, tailRank_83_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_8 : Nat → Nat × Nat × Nat × Nat
  | 8 => (425313, 67246711, 22919645, 12661898809)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g5_1_8 : checkProfileCanon true 8 5 1 ivs_g5_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_8) (ySt := yStLit)
    (pSt := pSt_g5_1_8) (mask := mask_g5_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_42.symm)
    (by
      intro i hi
      simp only [mask_g5_1_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_276_83_42.symm)
    (by decide +kernel)

private def ivs_g6_1_8 : List AQInterval := [⟨8, 248, 6, 1037321, 1327791, 0, 0, 0⟩, ⟨8, 246, 5, 1327792, 1343301, 58968330974, 58294022107, 0⟩, ⟨8, 246, 5, 1343302, 2230866, 44368335739, 43391276900, 0⟩, ⟨8, 246, 5, 2230867, 2245699, 0, 0, 0⟩, ⟨8, 184, 0, 2245700, 4486000, 462168000000, 462076259652, 0⟩, ⟨8, 184, 0, 4486001, 4550000, 462168000000, 462076259652, 0⟩]
private def mask_g6_1_8 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_1_8 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_42, tailRank_82_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_8 : Nat → Nat × Nat × Nat × Nat
  | 8 => (416304, 65725023, 22171898, 12369672063)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g6_1_8 : checkProfileCanon true 8 6 1 ivs_g6_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_8) (ySt := yStLit)
    (pSt := pSt_g6_1_8) (mask := mask_g6_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_42.symm)
    (by
      intro i hi
      simp only [mask_g6_1_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_276_82_42.symm)
    (by decide +kernel)

private def ivs_g5_1_9 : List AQInterval := [⟨13, 275, 7, 1172140, 1864638, 23325683866, 21736287054, 0⟩, ⟨13, 275, 7, 1864639, 1885482, 0, 0, 0⟩, ⟨13, 270, 5, 1885483, 2832446, 163897315959, 162747419337, 0⟩, ⟨13, 270, 5, 2832447, 2836664, 0, 0, 0⟩, ⟨13, 186, 0, 2836665, 4486000, 0, 0, 0⟩, ⟨13, 186, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g5_1_9 (i : Nat) : Bool := (i == 13)
private def pTbl_g5_1_9 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_88_42, tailRank_88_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_9 : Nat → Nat × Nat × Nat × Nat
  | 13 => (501208, 83610791, 28610910, 16601118489)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g5_1_9 : checkProfileCanon true 9 5 1 ivs_g5_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_9) (ySt := yStLit)
    (pSt := pSt_g5_1_9) (mask := mask_g5_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_88_42.symm)
    (by
      intro i hi
      simp only [mask_g5_1_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_291_88_42.symm)
    (by decide +kernel)

private def ivs_g6_1_9 : List AQInterval := [⟨14, 265, 6, 1168392, 1287538, 0, 0, 0⟩, ⟨14, 255, 6, 1287539, 1589594, 0, 0, 0⟩, ⟨14, 255, 5, 1589595, 2018290, 54394452460, 52683791351, 0⟩, ⟨8, 231, 3, 2018291, 3325636, 166974149542, 166360054139, 0⟩, ⟨8, 231, 3, 3325637, 3341918, 0, 0, 0⟩, ⟨8, 174, 0, 3341919, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g6_1_9 (i : Nat) : Bool := (i == 8) || (i == 14)
private def pTbl_g6_1_9 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_42, tailRank_82_42)
  | 14 => (baseRank_82_39, tailRank_82_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_9 : Nat → Nat × Nat × Nat × Nat
  | 8 => (414540, 65238159, 22075753, 12235297599)
  | 14 => (440000, 72560840, 23436680, 14322348040)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g6_1_9 : checkProfileCanon true 9 6 1 ivs_g6_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_9) (ySt := yStLit)
    (pSt := pSt_g6_1_9) (mask := mask_g6_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_9, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_82_42.symm
      · exact rank_eq_82_39.symm)
    (by
      intro i hi
      simp only [mask_g6_1_9, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_275_82_42.symm
      · exact groupStats_290_82_39.symm)
    (by decide +kernel)

private def ivs_g5_1_33 : List AQInterval := [⟨8, 262, 3, 4317844, 4550000, 37583101344, 37218874488, 0⟩]
private def mask_g5_1_33 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_1_33 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_42, tailRank_83_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_33 : Nat → Nat × Nat × Nat × Nat
  | 8 => (380163, 55327111, 20428870, 9512776609)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g5_1_33 : checkProfileCanon true 33 5 1 ivs_g5_1_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_33) (ySt := yStLit)
    (pSt := pSt_g5_1_33) (mask := mask_g5_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_33, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_42.symm)
    (by
      intro i hi
      simp only [mask_g5_1_33, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_251_83_42.symm)
    (by decide +kernel)

private def ivs_g6_1_33 : List AQInterval := [⟨8, 275, 3, 4314096, 4550000, 7263040680, 6880748736, 0⟩]
private def mask_g6_1_33 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_1_33 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_42, tailRank_82_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_33 : Nat → Nat × Nat × Nat × Nat
  | 8 => (372204, 54082623, 19768273, 9293785263)
  | _ => (0, 0, 0, 0)
theorem standard_H2_g6_1_33 : checkProfileCanon true 33 6 1 ivs_g6_1_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_33) (ySt := yStLit)
    (pSt := pSt_g6_1_33) (mask := mask_g6_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_33, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_42.symm)
    (by
      intro i hi
      simp only [mask_g6_1_33, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_251_82_42.symm)
    (by decide +kernel)

theorem groupHi_5_1_ok (d : Nat) (hd1 : 4 ≤ d) (hd2 : d ≤ 33) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 5 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => exact ⟨ivs_g5_1_4, standard_H2_g5_1_4⟩
  | 5 => exact ⟨ivs_g5_1_5, standard_H2_g5_1_5⟩
  | 6 => exact ⟨ivs_g5_1_6, standard_H2_g5_1_6⟩
  | 7 => exact ⟨ivs_g5_1_7, standard_H2_g5_1_7⟩
  | 8 => exact ⟨ivs_g5_1_8, standard_H2_g5_1_8⟩
  | 9 => exact ⟨ivs_g5_1_9, standard_H2_g5_1_9⟩
  | 10 => exact ⟨ivs_g5_1_10, standard_H2_g5_1_10⟩
  | 11 => exact ⟨ivs_g5_1_11, standard_H2_g5_1_11⟩
  | 12 => exact ⟨ivs_g5_1_12, standard_H2_g5_1_12⟩
  | 13 => exact ⟨ivs_g5_1_13, standard_H2_g5_1_13⟩
  | 14 => exact ⟨ivs_g5_1_14, standard_H2_g5_1_14⟩
  | 15 => exact ⟨ivs_g5_1_15, standard_H2_g5_1_15⟩
  | 16 => exact ⟨ivs_g5_1_16, standard_H2_g5_1_16⟩
  | 17 => exact ⟨ivs_g5_1_17, standard_H2_g5_1_17⟩
  | 18 => exact ⟨ivs_g5_1_18, standard_H2_g5_1_18⟩
  | 19 => exact ⟨ivs_g5_1_19, standard_H2_g5_1_19⟩
  | 20 => exact ⟨ivs_g5_1_20, standard_H2_g5_1_20⟩
  | 21 => exact ⟨ivs_g5_1_21, standard_H2_g5_1_21⟩
  | 22 => exact ⟨ivs_g5_1_22, standard_H2_g5_1_22⟩
  | 23 => exact ⟨ivs_g5_1_23, standard_H2_g5_1_23⟩
  | 24 => exact ⟨ivs_g5_1_24, standard_H2_g5_1_24⟩
  | 25 => exact ⟨ivs_g5_1_25, standard_H2_g5_1_25⟩
  | 26 => exact ⟨ivs_g5_1_26, standard_H2_g5_1_26⟩
  | 27 => exact ⟨ivs_g5_1_27, standard_H2_g5_1_27⟩
  | 28 => exact ⟨ivs_g5_1_28, standard_H2_g5_1_28⟩
  | 29 => exact ⟨ivs_g5_1_29, standard_H2_g5_1_29⟩
  | 30 => exact ⟨ivs_g5_1_30, standard_H2_g5_1_30⟩
  | 31 => exact ⟨ivs_g5_1_31, standard_H2_g5_1_31⟩
  | 32 => exact ⟨ivs_g5_1_32, standard_H2_g5_1_32⟩
  | 33 => exact ⟨ivs_g5_1_33, standard_H2_g5_1_33⟩
  | _ + 34 => omega

theorem groupHi_6_1_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 33) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 6 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact ⟨ivs_g6_1_5, standard_H2_g6_1_5⟩
  | 6 => exact ⟨ivs_g6_1_6, standard_H2_g6_1_6⟩
  | 7 => exact ⟨ivs_g6_1_7, standard_H2_g6_1_7⟩
  | 8 => exact ⟨ivs_g6_1_8, standard_H2_g6_1_8⟩
  | 9 => exact ⟨ivs_g6_1_9, standard_H2_g6_1_9⟩
  | 10 => exact ⟨ivs_g6_1_10, standard_H2_g6_1_10⟩
  | 11 => exact ⟨ivs_g6_1_11, standard_H2_g6_1_11⟩
  | 12 => exact ⟨ivs_g6_1_12, standard_H2_g6_1_12⟩
  | 13 => exact ⟨ivs_g6_1_13, standard_H2_g6_1_13⟩
  | 14 => exact ⟨ivs_g6_1_14, standard_H2_g6_1_14⟩
  | 15 => exact ⟨ivs_g6_1_15, standard_H2_g6_1_15⟩
  | 16 => exact ⟨ivs_g6_1_16, standard_H2_g6_1_16⟩
  | 17 => exact ⟨ivs_g6_1_17, standard_H2_g6_1_17⟩
  | 18 => exact ⟨ivs_g6_1_18, standard_H2_g6_1_18⟩
  | 19 => exact ⟨ivs_g6_1_19, standard_H2_g6_1_19⟩
  | 20 => exact ⟨ivs_g6_1_20, standard_H2_g6_1_20⟩
  | 21 => exact ⟨ivs_g6_1_21, standard_H2_g6_1_21⟩
  | 22 => exact ⟨ivs_g6_1_22, standard_H2_g6_1_22⟩
  | 23 => exact ⟨ivs_g6_1_23, standard_H2_g6_1_23⟩
  | 24 => exact ⟨ivs_g6_1_24, standard_H2_g6_1_24⟩
  | 25 => exact ⟨ivs_g6_1_25, standard_H2_g6_1_25⟩
  | 26 => exact ⟨ivs_g6_1_26, standard_H2_g6_1_26⟩
  | 27 => exact ⟨ivs_g6_1_27, standard_H2_g6_1_27⟩
  | 28 => exact ⟨ivs_g6_1_28, standard_H2_g6_1_28⟩
  | 29 => exact ⟨ivs_g6_1_29, standard_H2_g6_1_29⟩
  | 30 => exact ⟨ivs_g6_1_30, standard_H2_g6_1_30⟩
  | 31 => exact ⟨ivs_g6_1_31, standard_H2_g6_1_31⟩
  | 32 => exact ⟨ivs_g6_1_32, standard_H2_g6_1_32⟩
  | 33 => exact ⟨ivs_g6_1_33, standard_H2_g6_1_33⟩
  | _ + 34 => omega

end Koala7000.Anchor25QCert
